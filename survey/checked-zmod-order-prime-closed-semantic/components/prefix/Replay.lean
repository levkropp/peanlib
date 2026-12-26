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
  peanis_table% "v n8
s 0
s 1
v n0
+ 2 3
v n6
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
z
= 12 13
imp 11 14
+ 6 3
= 16 1
imp 17 8
all 18
imp 19 8
v n9
s 21
v n3
+ 22 23
v n11
s 25
= 24 26
s 13
s 28
+ 29 3
* 28 12
s 31
= 30 32
imp 33 8
all 34
imp 35 8
v n2
* 3 32
+ 38 28
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
s 37
+ 47 3
v n16
s 49
= 48 50
imp 51 8
all 52
imp 53 8
s 12
+ 55 3
* 47 23
s 57
= 56 58
imp 59 8
all 60
imp 61 8
v n4
* 3 58
+ 64 12
= 63 65
imp 66 8
all 67
imp 68 8
imp 69 8
imp 62 70
imp 71 8
* 47 12
s 73
+ 74 3
s 47
* 76 23
s 77
= 75 78
imp 79 8
all 80
imp 81 8
* 3 78
+ 83 73
= 63 84
imp 85 8
all 86
imp 87 8
imp 88 8
imp 82 89
imp 90 8
imp 72 91
imp 54 92
all 93
all 94
v n5
s 96
+ 97 3
v n14
s 99
s 100
* 101 12
s 102
= 98 103
imp 104 8
all 105
imp 106 8
* 3 103
+ 108 96
= 37 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 107 114
imp 115 8
imp 116 8
imp 95 117
imp 118 8
imp 119 8
imp 46 120
imp 121 8
imp 122 8
all 123
imp 124 8
imp 125 8
all 126
imp 127 8
= 48 100
imp 129 8
all 130
imp 131 8
imp 132 92
all 133
all 134
s 63
+ 136 3
v n12
s 138
s 139
* 140 12
s 141
= 137 142
imp 143 8
all 144
imp 145 8
* 3 142
+ 147 63
= 37 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
imp 155 8
imp 135 156
imp 157 8
imp 158 8
imp 46 159
imp 160 8
imp 161 8
all 162
imp 163 8
imp 164 8
all 165
imp 166 8
= 48 0
imp 168 8
all 169
imp 170 8
imp 171 92
all 172
all 173
s 23
+ 175 3
* 6 12
s 177
= 176 178
imp 179 8
all 180
imp 181 8
* 3 178
+ 183 23
= 37 184
imp 185 8
all 186
imp 187 8
imp 188 8
imp 182 189
imp 190 8
imp 191 8
imp 174 192
imp 193 8
imp 194 8
imp 46 195
imp 196 8
imp 197 8
all 198
imp 199 8
imp 200 8
all 201
imp 202 8
* 12 3
* 204 96
= 205 37
imp 206 8
imp 203 207
imp 208 8
imp 209 8
imp 167 210
imp 211 8
imp 212 8
imp 128 213
imp 214 8
imp 215 8
imp 27 216
imp 217 8
imp 218 8
all 219
imp 220 8
imp 221 8
all 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 20 230
imp 231 8
imp 15 232
imp 233 8
v n10
s 235
= 48 236
imp 237 8
all 238
imp 239 8
* 12 25
s 241
+ 242 3
= 243 78
imp 244 8
all 245
imp 246 8
+ 83 241
= 63 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 247 253
imp 254 8
imp 72 255
imp 240 256
all 257
all 258
* 2 12
s 260
= 176 261
imp 262 8
all 263
imp 264 8
* 3 261
+ 266 23
= 37 267
imp 268 8
all 269
imp 270 8
imp 271 8
imp 265 272
imp 273 8
imp 274 8
imp 259 275
imp 276 8
imp 277 8
imp 46 278
imp 279 8
imp 280 8
all 281
imp 282 8
imp 283 8
all 284
imp 285 8
= 63 204
imp 287 8
imp 286 288
imp 289 8
imp 290 8
imp 234 291
imp 292 8
imp 293 8
all 294
imp 295 8
imp 296 8
all 297
imp 298 8
+ 1 3
= 300 6
imp 301 8
all 302
imp 303 8
imp 304 14
= 16 0
imp 306 8
all 307
imp 308 8
= 24 25
= 48 49
imp 311 8
all 312
imp 313 8
imp 314 92
all 315
all 316
* 100 12
s 318
= 98 319
imp 320 8
all 321
imp 322 8
* 3 319
+ 324 96
= 37 325
imp 326 8
all 327
imp 328 8
imp 329 8
imp 323 330
imp 331 8
imp 332 8
imp 317 333
imp 334 8
imp 335 8
imp 46 336
imp 337 8
imp 338 8
all 339
imp 340 8
imp 341 8
all 342
imp 343 8
imp 344 213
imp 345 8
imp 346 8
imp 310 347
imp 348 8
imp 349 8
all 350
imp 351 8
imp 352 8
all 353
imp 354 8
imp 355 8
all 356
imp 357 8
imp 358 8
all 359
imp 360 8
imp 309 361
imp 362 8
imp 305 363
imp 364 8
= 23 204
imp 366 8
imp 286 367
imp 368 8
imp 369 8
imp 365 370
imp 371 8
imp 372 8
all 373
imp 374 8
imp 375 8
all 376
imp 377 8
= 300 5
imp 379 8
all 380
imp 381 8
imp 382 14
+ 5 3
= 384 0
imp 385 8
all 386
imp 387 8
+ 21 23
= 389 25
= 48 99
imp 391 8
all 392
imp 393 8
imp 394 92
all 395
all 396
* 139 12
s 398
= 137 399
imp 400 8
all 401
imp 402 8
* 3 399
+ 404 63
= 37 405
imp 406 8
all 407
imp 408 8
imp 409 8
imp 403 410
imp 411 8
imp 412 8
imp 397 413
imp 414 8
imp 415 8
imp 46 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 210
imp 425 8
imp 426 8
imp 344 427
imp 428 8
imp 429 8
imp 390 430
imp 431 8
imp 432 8
all 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
imp 388 444
imp 445 8
imp 383 446
imp 447 8
= 48 235
imp 449 8
all 450
imp 451 8
imp 452 256
all 453
all 454
* 1 12
s 456
= 176 457
imp 458 8
all 459
imp 460 8
* 3 457
+ 462 23
= 37 463
imp 464 8
all 465
imp 466 8
imp 467 8
imp 461 468
imp 469 8
imp 470 8
imp 455 471
imp 472 8
imp 473 8
imp 46 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 479 8
all 480
imp 481 8
= 37 204
imp 483 8
imp 482 484
imp 485 8
imp 486 8
imp 448 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 492 8
all 493
imp 494 8
* 63 3
+ 12 496
= 37 497
imp 495 498
imp 378 499
imp 299 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 28 3
= 508 32
imp 509 8
all 510
imp 511 8
+ 38 13
= 37 513
imp 514 8
all 515
imp 516 8
imp 517 8
imp 512 518
imp 519 8
s 6
* 521 12
s 522
= 98 523
imp 524 8
all 525
imp 526 8
* 3 523
+ 528 96
= 37 529
imp 530 8
all 531
imp 532 8
imp 533 8
imp 527 534
imp 535 8
v n7
s 537
= 56 538
imp 539 8
all 540
imp 541 8
* 175 63
s 543
= 48 544
imp 545 8
all 546
imp 547 8
* 3 544
+ 549 37
= 96 550
imp 551 8
all 552
imp 553 8
imp 554 8
imp 548 555
imp 556 8
v n13
s 558
s 559
+ 560 3
= 561 96
imp 562 8
all 563
imp 564 8
imp 565 14
+ 96 3
= 567 559
imp 568 8
all 569
imp 570 8
+ 0 23
= 572 50
v n21
s 574
= 48 575
imp 576 8
all 577
imp 578 8
imp 579 92
all 580
all 581
v n19
s 583
s 584
* 585 12
s 586
= 98 587
imp 588 8
all 589
imp 590 8
* 3 587
+ 592 96
= 37 593
imp 594 8
all 595
imp 596 8
imp 597 8
imp 591 598
imp 599 8
imp 600 8
imp 582 601
imp 602 8
imp 603 8
imp 46 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
= 48 558
imp 613 8
all 614
imp 615 8
imp 616 92
all 617
all 618
* 26 12
s 620
= 137 621
imp 622 8
all 623
imp 624 8
* 3 621
+ 626 63
= 37 627
imp 628 8
all 629
imp 630 8
imp 631 8
imp 625 632
imp 633 8
imp 634 8
imp 619 635
imp 636 8
imp 637 8
imp 46 638
imp 639 8
imp 640 8
all 641
imp 642 8
imp 643 8
all 644
imp 645 8
imp 646 210
imp 647 8
imp 648 8
imp 612 649
imp 650 8
imp 651 8
imp 573 652
imp 653 8
imp 654 8
all 655
imp 656 8
imp 657 8
all 658
imp 659 8
imp 660 8
all 661
imp 662 8
imp 663 8
all 664
imp 665 8
imp 571 666
imp 667 8
imp 566 668
imp 669 8
= 48 21
imp 671 8
all 672
imp 673 8
* 12 49
s 675
+ 676 3
= 677 78
imp 678 8
all 679
imp 680 8
+ 83 675
= 63 682
imp 683 8
all 684
imp 685 8
imp 686 8
imp 681 687
imp 688 8
imp 72 689
imp 674 690
all 691
all 692
* 538 12
s 694
= 176 695
imp 696 8
all 697
imp 698 8
* 3 695
+ 700 23
= 37 701
imp 702 8
all 703
imp 704 8
imp 705 8
imp 699 706
imp 707 8
imp 708 8
imp 693 709
imp 710 8
imp 711 8
imp 46 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 720 484
imp 721 8
imp 722 8
imp 670 723
imp 724 8
imp 725 8
all 726
imp 727 8
imp 728 8
all 729
imp 730 8
+ 37 12
s 732
+ 733 3
s 175
* 735 63
s 736
= 734 737
imp 738 8
all 739
imp 740 8
* 3 737
+ 742 732
= 96 743
imp 744 8
all 745
imp 746 8
imp 747 8
imp 741 748
imp 749 8
imp 750 8
imp 731 751
imp 752 8
imp 753 8
imp 557 754
imp 755 8
imp 756 8
all 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 542 762
all 763
imp 764 8
imp 536 765
imp 766 8
imp 767 8
imp 520 768
imp 769 8
imp 770 8
all 771
imp 772 8
imp 773 8
all 774
imp 775 8
= 137 523
imp 777 8
all 778
imp 779 8
+ 528 63
= 37 781
imp 782 8
all 783
imp 784 8
imp 785 8
imp 780 786
imp 787 8
+ 559 3
= 789 96
imp 790 8
all 791
imp 792 8
imp 793 14
= 567 558
imp 795 8
all 796
imp 797 8
= 572 49
= 48 574
imp 800 8
all 801
imp 802 8
imp 803 92
all 804
all 805
* 584 12
s 807
= 98 808
imp 809 8
all 810
imp 811 8
* 3 808
+ 813 96
= 37 814
imp 815 8
all 816
imp 817 8
imp 818 8
imp 812 819
imp 820 8
imp 821 8
imp 806 822
imp 823 8
imp 824 8
imp 46 825
imp 826 8
imp 827 8
all 828
imp 829 8
imp 830 8
all 831
imp 832 8
imp 833 649
imp 834 8
imp 835 8
imp 799 836
imp 837 8
imp 838 8
all 839
imp 840 8
imp 841 8
all 842
imp 843 8
imp 844 8
all 845
imp 846 8
imp 847 8
all 848
imp 849 8
imp 798 850
imp 851 8
imp 794 852
imp 853 8
imp 854 723
imp 855 8
imp 856 8
all 857
imp 858 8
imp 859 8
all 860
imp 861 8
imp 862 751
imp 863 8
imp 864 8
imp 557 865
imp 866 8
imp 867 8
all 868
imp 869 8
imp 870 8
all 871
imp 872 8
imp 542 873
all 874
imp 875 8
imp 788 876
imp 877 8
imp 878 8
imp 520 879
imp 880 8
imp 881 8
all 882
imp 883 8
imp 884 8
all 885
imp 886 8
= 56 537
imp 888 8
all 889
imp 890 8
imp 891 873
all 892
imp 893 8
imp 191 894
imp 895 8
imp 896 8
imp 520 897
imp 898 8
imp 899 8
all 900
imp 901 8
imp 902 8
all 903
imp 904 8
imp 905 498
imp 887 906
imp 776 907
all 908
all 909
all 910
all 911
all 912
all 913
imp 507 914"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
s 238
* 373 5
s 374
= 372 375
imp 376 89
all 377
imp 378 89
* 1 375
+ 380 112
= 17 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 379 386
imp 387 89
= 7 241
imp 389 89
all 390
imp 391 89
v n11
s 393
+ 394 1
= 395 240
imp 396 89
all 397
imp 398 89
= 5 0
imp 399 400
+ 240 1
= 402 393
imp 403 89
all 404
imp 405 89
v n8
+ 407 112
v n14
= 408 409
s 51
+ 411 1
= 412 358
imp 413 89
all 414
imp 415 89
+ 363 51
= 17 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 416 422
imp 423 89
v n19
= 169 425
imp 426 89
all 427
imp 428 89
* 168 5
s 430
+ 431 1
s 168
* 433 112
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 430
= 127 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 307 448
imp 429 449
all 450
all 451
+ 241 1
v n17
s 454
* 455 5
s 456
= 453 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 240
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
imp 452 471
imp 472 89
imp 473 89
imp 424 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
v n13
= 169 483
imp 484 89
all 485
imp 486 89
imp 487 449
all 488
all 489
* 394 5
s 491
= 239 492
imp 493 89
all 494
imp 495 89
* 1 492
+ 497 127
= 17 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
imp 505 89
imp 490 506
imp 507 89
imp 508 89
imp 424 509
imp 510 89
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
= 169 407
imp 518 89
all 519
imp 520 89
imp 521 449
all 522
all 523
v n6
s 525
* 526 5
s 527
= 372 528
imp 529 89
all 530
imp 531 89
* 1 528
+ 533 112
= 17 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
imp 541 89
imp 524 542
imp 543 89
imp 544 89
imp 424 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
* 59 240
= 554 17
imp 555 89
imp 553 556
imp 557 89
imp 558 89
imp 517 559
imp 560 89
imp 561 89
imp 482 562
imp 563 89
imp 564 89
imp 410 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 406 579
imp 580 89
imp 401 581
imp 582 89
v n9
= 169 584
imp 585 89
all 586
imp 587 89
* 5 409
s 589
+ 590 1
= 591 435
imp 592 89
all 593
imp 594 89
+ 440 589
= 127 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 595 601
imp 602 89
imp 307 603
imp 588 604
all 605
all 606
v n7
s 608
* 609 5
s 610
= 372 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 112
= 17 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
imp 624 89
imp 607 625
imp 626 89
imp 627 89
imp 424 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
= 17 59
imp 637 89
imp 636 638
imp 639 89
imp 640 89
imp 583 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
s 18
+ 650 1
s 261
* 652 127
s 653
= 651 654
imp 655 89
all 656
imp 657 89
* 1 654
+ 659 18
= 240 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 658 665
imp 666 89
imp 667 89
imp 649 668
imp 669 89
imp 670 89
imp 336 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 392 679
all 680
imp 681 89
imp 388 682
imp 683 89
imp 684 89
imp 371 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 239 528
imp 694 89
all 695
imp 696 89
+ 533 127
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
= 7 608
imp 706 89
all 707
imp 708 89
s 483
+ 710 1
= 711 240
imp 712 89
all 713
imp 714 89
imp 715 400
= 402 483
imp 717 89
all 718
imp 719 89
v n16
= 408 721
v n21
= 169 723
imp 724 89
all 725
imp 726 89
imp 727 449
all 728
all 729
s 425
* 731 5
s 732
= 453 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 240
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
imp 746 89
imp 730 747
imp 748 89
imp 749 89
imp 424 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 562
imp 759 89
imp 760 89
imp 722 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 720 775
imp 776 89
imp 716 777
imp 778 89
* 5 721
s 780
+ 781 1
= 782 435
imp 783 89
all 784
imp 785 89
+ 440 780
= 127 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 786 792
imp 793 89
imp 307 794
imp 588 795
all 796
all 797
imp 798 625
imp 799 89
imp 800 89
imp 424 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 638
imp 810 89
imp 811 89
imp 779 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 668
imp 821 89
imp 822 89
imp 336 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 709 831
all 832
imp 833 89
imp 705 834
imp 835 89
imp 836 89
imp 371 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 407
+ 846 1
= 847 525
imp 848 89
all 849
imp 850 89
imp 851 400
+ 525 1
= 853 407
imp 854 89
all 855
imp 856 89
+ 584 112
= 858 393
= 169 721
imp 860 89
all 861
imp 862 89
imp 863 449
all 864
all 865
s 409
* 867 5
s 868
= 453 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 240
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 882 89
imp 866 883
imp 884 89
imp 885 89
imp 424 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
= 169 409
imp 895 89
all 896
imp 897 89
imp 898 449
all 899
all 900
v n12
s 902
* 903 5
s 904
= 239 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 127
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 424 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 559
imp 931 89
imp 932 89
imp 894 933
imp 934 89
imp 935 89
imp 859 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 857 950
imp 951 89
imp 852 952
imp 953 89
v n10
= 169 955
imp 956 89
all 957
imp 958 89
* 5 393
s 960
+ 961 1
= 962 435
imp 963 89
all 964
imp 965 89
+ 440 960
= 127 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
imp 307 974
imp 959 975
all 976
all 977
* 846 5
s 979
= 372 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
imp 978 994
imp 995 89
imp 996 89
imp 424 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 638
imp 1006 89
imp 1007 89
imp 954 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
= 17 8
imp 1017 89
imp 1016 1018
imp 1019 89
imp 1020 89
imp 845 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 693 1029
all 1030
all 1031
all 1032
all 1033
= 372 358
imp 1035 89
all 1036
imp 1037 89
+ 363 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
= 7 0
imp 1047 89
all 1048
imp 1049 89
s 955
+ 1051 1
= 1052 240
imp 1053 89
all 1054
imp 1055 89
imp 1056 400
= 402 955
imp 1058 89
all 1059
imp 1060 89
= 408 483
v n18
= 169 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 449
all 1068
all 1069
s 721
* 1071 5
s 1072
= 453 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 240
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1086 89
imp 1070 1087
imp 1088 89
imp 1089 89
imp 424 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 562
imp 1099 89
imp 1100 89
imp 1062 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1061 1115
imp 1116 89
imp 1057 1117
imp 1118 89
* 5 483
s 1120
+ 1121 1
= 1122 435
imp 1123 89
all 1124
imp 1125 89
+ 440 1120
= 127 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 307 1134
imp 588 1135
all 1136
all 1137
imp 1138 625
imp 1139 89
imp 1140 89
imp 424 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 638
imp 1150 89
imp 1151 89
imp 1119 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 668
imp 1161 89
imp 1162 89
imp 336 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1050 1171
all 1172
imp 1173 89
imp 1046 1174
imp 1175 89
imp 1176 89
imp 371 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 191
all 1186
all 1187
all 1188
imp 186 89
imp 1190 204
all 1191
all 1192
= 169 0
imp 1194 89
all 1195
imp 1196 89
imp 1197 449
all 1198
all 1199
imp 424 89
imp 1200 1201
imp 1202 89
imp 1203 89
imp 424 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
= 356 6
imp 1213 89
all 1214
imp 1215 89
all 1216
= 356 17
imp 1218 89
all 1219
imp 1220 89
= 356 5
imp 1222 89
all 1223
imp 1224 89
= 356 69
imp 1226 89
all 1227
imp 1228 89
imp 1225 1229
imp 1221 1230
all 1231
all 1232
* 112 1
= 1234 17
imp 1235 89
all 1236
imp 1237 89
= 1234 69
imp 1239 89
all 1240
imp 1241 89
imp 1238 1242
all 1243
all 1244
all 1245
imp 173 108
all 1247
all 1248
= 25 69
imp 1250 89
all 1251
imp 1252 89
imp 1225 1253
all 1254
all 1255
= 8 112
imp 1257 89
all 1258
imp 1259 89
= 59 17
imp 1261 89
all 1262
imp 1263 89
imp 1260 1264
imp 1225 1265
all 1266
imp 121 89
imp 1267 1268
imp 1269 89
imp 1270 89
imp 1225 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
all 1276
all 1277
= 279 17
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 278 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
all 1288
all 1289
imp 316 307
all 1291
all 1292
all 1293
all 1294
imp 307 89
all 1296
imp 1297 89
all 1298
all 1299
all 1300
imp 1225 197
all 1302
* 5 5
* 5 1304
s 1305
= 58 1306
imp 1307 89
all 1308
imp 1309 89
imp 1225 1310
all 1311
* 112 17
* 1313 59
* 148 70
= 1314 1315
all 1316
all 1317
all 1318
all 1319
= 356 127
imp 1321 89
all 1322
imp 1323 89
= 8 127
imp 1325 89
all 1326
imp 1327 89
= 59 240
imp 1329 89
all 1330
imp 1331 89
imp 1328 1332
imp 1225 1333
all 1334
= 25 112
imp 1336 89
all 1337
imp 1338 89
* 168 240
s 1340
* 1341 5
* 261 240
s 1343
* 1344 1
s 1345
= 1342 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 234 1353
imp 1339 1354
imp 1335 1355
imp 1324 1356
all 1357
all 1358
all 1359
all 1360
s 70
* 5 1362
+ 1363 1
* 17 1364
s 1365
s 69
* 1367 1362
= 1366 1368
all 1369
all 1370
all 1371
= 59 112
imp 1373 89
all 1374
imp 1375 89
imp 204 1376
imp 1225 1377
all 1378
= 7 112
imp 1380 89
all 1381
imp 1382 89
* 6 127
s 1384
* 1385 1
* 323 17
s 1387
= 1386 1388
imp 1389 89
all 1390
imp 1391 89
imp 1383 1392
all 1393
imp 1394 89
all 1395
imp 1396 89
imp 1379 1397
imp 1221 1398
all 1399
all 1400
s 266
+ 1313 5
* 1402 1403
+ 17 1404
* 1 1403
+ 1406 17
* 1407 261
+ 1408 5
= 1405 1409
all 1410
all 1411
all 1412
all 1413
* 323 1
= 1415 5
imp 1416 89
all 1417
imp 1418 89
+ 240 5
= 1420 329
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 327 1425
imp 1426 89
imp 1419 1427
imp 336 1428
all 1429
all 1430
all 1431
all 1432
all 1433
= 356 112
imp 1435 89
all 1436
imp 1437 89
= 59 127
imp 1439 89
all 1440
imp 1441 89
imp 1260 1442
imp 1225 1443
all 1444
= 5 329
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 327 1450
imp 1451 89
= 169 240
imp 1453 89
all 1454
imp 1455 89
* 168 525
s 1457
= 7 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 5
= 608 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
= 112 1464
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1462 1476
imp 1477 89
imp 1471 1478
imp 1456 1479
all 1480
all 1481
imp 1482 89
imp 1452 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1260 1488
imp 1445 1489
imp 1438 1490
all 1491
all 1492
all 1493
all 1494
imp 307 1328
all 1496
all 1497
all 1498
all 1499
= 128 5
imp 1501 89
all 1502
imp 1503 89
* 168 127
s 1505
= 7 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 5
= 112 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1471 1519
imp 1456 1520
all 1521
all 1522
imp 1523 89
all 1524
imp 1525 89
imp 1504 1526
imp 1267 1527
imp 1225 1528
all 1529
all 1530
all 1531
all 1532
s 246
= 372 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 112
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
= 169 525
imp 1548 89
all 1549
imp 1550 89
* 168 608
s 1552
= 7 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 5
= 407 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 307
imp 1551 1567
all 1568
all 1569
imp 1570 89
imp 1547 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
all 1579
all 1580
all 1581
all 1582
* 168 407
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 5
= 584 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
imp 1598 1471
imp 1456 1599
all 1600
all 1601
= 169 112
imp 1603 89
all 1604
imp 1605 89
= 240 1512
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1510 1611
imp 1612 89
imp 1613 1471
imp 1606 1614
imp 1602 1615
all 1616
all 1617
all 1618
all 1619
all 1620
all 1621
all 1622
imp 1551 449
all 1624
all 1625
imp 1547 89
imp 1626 1627
imp 1628 89
imp 1629 89
imp 424 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
= 169 526
imp 1639 89
all 1640
imp 1641 89
imp 1642 449
all 1643
all 1644
* 238 112
s 1646
+ 1647 1
= 1648 375
imp 1649 89
all 1650
imp 1651 89
+ 380 1646
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1645 1661
imp 1662 89
imp 1663 89
imp 424 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1638 1672
all 1673
all 1674
imp 1638 89
all 1676
imp 1677 89
all 1678
imp 1046 89
imp 1200 1680
imp 1681 89
imp 1682 89
imp 424 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
= 1 51
imp 1691 1692
all 1693
imp 388 89
imp 1645 1695
imp 1696 89
imp 1697 89
imp 424 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
= 169 608
imp 1707 89
all 1708
imp 1709 89
imp 1710 449
all 1711
all 1712
* 241 5
s 1714
= 372 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 112
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1713 1729
imp 1730 89
imp 1731 89
imp 424 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
* 168 1
= 5 1741
imp 1742 89
imp 1740 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1706 1748
all 1749
all 1750
imp 1638 1225
all 1752
all 1753
= 239 1715
imp 1755 89
all 1756
imp 1757 89
+ 1720 127
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1765 89
imp 1766 89
imp 1713 1767
imp 1768 89
imp 1769 89
imp 424 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1740 104
imp 1778 1779
all 1780
all 1781
all 1782
+ 609 1
= 1784 525
imp 1785 89
all 1786
imp 1787 89
= 127 0
imp 1788 1789
= 853 608
imp 1791 89
all 1792
imp 1793 89
= 858 955
v n15
= 169 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 449
all 1801
all 1802
* 710 5
s 1804
= 453 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 240
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
imp 1818 89
imp 1803 1819
imp 1820 89
imp 1821 89
imp 424 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
* 59 407
= 1831 17
imp 1832 89
imp 553 1833
imp 1834 89
imp 1835 89
imp 930 1836
imp 1837 89
imp 1838 89
imp 1830 1839
imp 1840 89
imp 1841 89
imp 1795 1842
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
imp 1853 89
all 1854
imp 1855 89
imp 1794 1856
imp 1857 89
imp 1790 1858
imp 1859 89
+ 240 112
= 1861 525
= 169 393
imp 1863 89
all 1864
imp 1865 89
imp 1866 449
all 1867
all 1868
s 584
* 1870 5
s 1871
= 453 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 240
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1885 89
imp 1869 1886
imp 1887 89
imp 1888 89
imp 424 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 959 449
all 1898
all 1899
= 239 980
imp 1901 89
all 1902
imp 1903 89
+ 985 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1900 1913
imp 1914 89
imp 1915 89
imp 424 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
* 59 127
= 1925 17
imp 553 1926
imp 1924 1927
imp 1897 1928
imp 1862 1929
imp 1860 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
all 1937
= 372 17
imp 1939 89
all 1940
imp 1941 89
imp 1942 191
imp 1926 89
imp 553 1944
imp 1945 89
imp 1946 89
imp 1924 1947
imp 1948 89
imp 1949 89
imp 1897 1950
imp 1951 89
imp 1952 89
imp 1862 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1339 1967
imp 1968 89
imp 1943 1969
imp 1970 89
imp 1971 191
imp 1942 1972
all 1973
all 1974
all 1975
= 239 112
imp 1977 89
all 1978
imp 1979 89
imp 1980 400
= 113 127
imp 1982 89
all 1983
imp 1984 89
+ 525 112
= 1986 608
= 169 902
imp 1988 89
all 1989
imp 1990 89
imp 1991 449
all 1992
all 1993
* 1051 5
s 1995
= 453 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 240
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 89
imp 1994 2010
imp 2011 89
imp 2012 89
imp 424 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
= 239 1872
imp 2022 89
all 2023
imp 2024 89
+ 1877 127
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 2033 89
imp 1869 2034
imp 2035 89
imp 2036 89
imp 424 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 559
imp 2046 89
imp 2047 89
imp 2021 2048
imp 2049 89
imp 2050 89
imp 1987 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 1985 2065
imp 2066 89
imp 1981 2067
imp 2068 89
imp 1980 191
imp 2045 1947
imp 2071 89
imp 2072 89
imp 2021 2073
imp 2074 89
imp 2075 89
imp 1987 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 1985 2090
imp 2091 89
imp 2070 2092
imp 2093 89
imp 2094 104
imp 2069 2095
all 2096
all 2097
all 2098
all 2099
imp 1926 1860
imp 553 2101
imp 1924 2102
imp 1897 2103
imp 1862 2104
all 2105
all 2106
all 2107
all 2108
all 2109
all 2110
all 2111
= 51 0
imp 1050 2113
+ 0 112
= 2115 127
imp 588 449
all 2117
all 2118
= 453 611
imp 2120 89
all 2121
imp 2122 89
+ 616 240
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2131 89
imp 2119 2132
imp 2133 89
imp 2134 89
imp 424 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 239 358
imp 2144 89
all 2145
imp 2146 89
+ 363 127
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 89
imp 1200 2156
imp 2157 89
imp 2158 89
imp 424 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
* 59 51
= 2168 17
imp 2169 89
imp 553 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 2143 2176
imp 2177 89
imp 2178 89
imp 2116 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 97 2193
imp 2194 89
imp 2114 2195
imp 2196 89
all 2197
* 5 525
s 2199
+ 2200 1
= 2201 435
imp 2202 89
all 2203
imp 2204 89
+ 440 2199
= 127 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 307 2213
imp 1197 2214
all 2215
all 2216
imp 2217 1680
imp 2218 89
imp 2219 89
imp 424 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 1692
all 2229
all 2230
= 453 0
imp 2232 89
all 2233
imp 2234 89
imp 2235 400
= 2 240
imp 2237 89
all 2238
imp 2239 89
= 2115 407
= 453 492
imp 2242 89
all 2243
imp 2244 89
+ 497 240
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2245 2251
imp 2252 89
imp 2253 89
imp 490 2254
imp 2255 89
imp 2256 89
imp 424 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2167 559
imp 2266 89
imp 2267 89
imp 2265 2268
imp 2269 89
imp 2270 89
imp 2241 2271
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
imp 2282 89
all 2283
imp 2284 89
imp 2240 2285
imp 2286 89
imp 2236 2287
imp 2288 89
* 5 407
s 2290
+ 2291 1
= 2292 435
imp 2293 89
all 2294
imp 2295 89
+ 440 2290
= 127 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 307 2304
imp 1197 2305
all 2306
all 2307
imp 2308 1680
imp 2309 89
imp 2310 89
imp 424 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 638
imp 2320 89
imp 2321 89
imp 2289 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 1692
all 2331
all 2332
all 2333
* 411 5
s 2335
= 372 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 112
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 7 51
imp 2350 89
all 2351
imp 2352 89
imp 2353 1171
all 2354
imp 2355 89
imp 2349 2356
imp 2357 89
imp 2358 89
imp 371 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 1692
all 2368
all 2369
all 2370
s 846
+ 2372 1
= 2373 526
imp 2374 89
all 2375
imp 2376 89
imp 2377 400
+ 526 1
= 2379 846
imp 2380 89
all 2381
imp 2382 89
+ 1870 112
= 2384 394
= 169 1071
imp 2386 89
all 2387
imp 2388 89
imp 2389 449
all 2390
all 2391
s 867
* 2393 5
s 2394
= 453 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 240
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 89
imp 2392 2409
imp 2410 89
imp 2411 89
imp 424 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
= 169 867
imp 2421 89
all 2422
imp 2423 89
imp 2424 449
all 2425
all 2426
s 903
* 2428 5
s 2429
= 239 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 127
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
imp 2443 89
imp 2427 2444
imp 2445 89
imp 2446 89
imp 424 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 559
imp 2456 89
imp 2457 89
imp 2420 2458
imp 2459 89
imp 2460 89
imp 2385 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2383 2475
imp 2476 89
imp 2378 2477
imp 2478 89
= 169 1051
imp 2480 89
all 2481
imp 2482 89
imp 2483 975
all 2484
all 2485
* 2372 5
s 2487
= 372 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 112
= 17 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 89
imp 2486 2502
imp 2503 89
imp 2504 89
imp 424 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
= 127 59
imp 2514 89
imp 2513 2515
imp 2516 89
imp 2517 89
imp 2479 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
= 847 526
imp 2527 89
all 2528
imp 2529 89
imp 2530 400
= 2379 407
imp 2532 89
all 2533
imp 2534 89
= 2384 393
imp 894 2458
imp 2537 89
imp 2538 89
imp 2536 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2535 2553
imp 2554 89
imp 2531 2555
imp 2556 89
= 112 59
imp 2558 89
imp 2513 2559
imp 2560 89
imp 2561 89
imp 2557 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
* 127 1
+ 5 2571
= 17 2572
imp 1016 2573
imp 2570 2574
imp 2526 2575
all 2576
all 2577
all 2578
all 2579
all 2580
all 2581
imp 2582 2576
all 2583
all 2584
all 2585
all 2586
all 2587
all 2588
s 526
* 2590 5
s 2591
= 453 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 240
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
= 7 609
imp 2606 89
all 2607
imp 2608 89
s 710
+ 2610 1
= 2611 240
imp 2612 89
all 2613
imp 2614 89
imp 2615 400
= 402 710
imp 2617 89
all 2618
imp 2619 89
= 408 1071
s 723
= 169 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 449
all 2627
all 2628
s 731
* 2630 5
s 2631
= 453 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 240
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
imp 2645 89
imp 2629 2646
imp 2647 89
imp 2648 89
imp 424 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 562
imp 2658 89
imp 2659 89
imp 2621 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2620 2674
imp 2675 89
imp 2616 2676
imp 2677 89
imp 2678 812
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 668
imp 2687 89
imp 2688 89
imp 336 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2609 2697
all 2698
imp 2699 89
imp 2605 2700
imp 2701 89
imp 2702 89
imp 371 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
= 239 2592
imp 2712 89
all 2713
imp 2714 89
+ 2597 127
= 17 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2715 2721
imp 2722 89
imp 2609 831
all 2724
imp 2725 89
imp 2723 2726
imp 2727 89
imp 2728 89
imp 371 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 541 834
imp 2738 89
imp 2739 89
imp 371 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 2573
imp 2737 2749
imp 2711 2750
all 2751
all 2752
all 2753
all 2754
imp 2582 2755
all 2756
all 2757
+ 2393 1
= 2759 240
imp 2760 89
all 2761
imp 2762 89
imp 2763 400
= 402 867
imp 2765 89
all 2766
imp 2767 89
= 408 455
v n22
s 2770
= 169 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 449
all 2776
all 2777
v n20
s 2779
s 2780
* 2781 5
s 2782
= 453 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 240
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
imp 2796 89
imp 2778 2797
imp 2798 89
imp 2799 89
imp 424 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 562
imp 2809 89
imp 2810 89
imp 2769 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2768 2825
imp 2826 89
imp 2764 2827
imp 2828 89
imp 2829 812
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 668
imp 2838 89
imp 2839 89
imp 336 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2609 2848
all 2849
imp 2850 89
imp 2605 2851
imp 2852 89
imp 2853 89
imp 371 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
+ 867 1
= 2863 240
imp 2864 89
all 2865
imp 2866 89
imp 2867 400
= 402 409
imp 2869 89
all 2870
imp 2871 89
= 408 454
= 169 2770
imp 2874 89
all 2875
imp 2876 89
imp 2877 449
all 2878
all 2879
* 2780 5
s 2881
= 453 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 240
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2880 2896
imp 2897 89
imp 2898 89
imp 424 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 562
imp 2908 89
imp 2909 89
imp 2873 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2872 2924
imp 2925 89
imp 2868 2926
imp 2927 89
imp 2928 812
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 668
imp 2937 89
imp 2938 89
imp 336 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2609 2947
all 2948
imp 2949 89
imp 2723 2950
imp 2951 89
imp 2952 89
imp 371 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 709 2947
all 2962
imp 2963 89
imp 541 2964
imp 2965 89
imp 2966 89
imp 371 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 2573
imp 2961 2976
imp 2862 2977
all 2978
all 2979
all 2980
all 2981
imp 2582 2982
hyp
spec 2757 5 2984
spec 2983 1 2985
mp 2582 2986 2984
gen 2987
gen 2988
intro 2989
intro 2990
s 2590
* 2992 5
s 2993
= 453 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 240
= 17 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
s 609
= 7 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 2697
all 3013
imp 3014 89
imp 3007 3015
imp 3016 89
imp 3017 89
imp 371 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
= 239 2994
imp 3027 89
all 3028
imp 3029 89
+ 2999 127
= 17 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
imp 3012 831
all 3039
imp 3040 89
imp 3038 3041
imp 3042 89
imp 3043 89
imp 371 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
= 372 2592
imp 3053 89
all 3054
imp 3055 89
+ 2597 112
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 2726
imp 3065 89
imp 3066 89
imp 371 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 2573
imp 3052 3076
imp 3026 3077
all 3078
all 3079
all 3080
imp 2754 3081
all 3082
= 453 2336
imp 3084 89
all 3085
imp 3086 89
+ 2341 240
= 17 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3087 3093
imp 3094 89
+ 2428 1
= 3096 240
imp 3097 89
all 3098
imp 3099 89
imp 3100 400
= 402 903
imp 3102 89
all 3103
imp 3104 89
s 1796
= 408 3106
= 169 2780
imp 3108 89
all 3109
imp 3110 89
imp 3111 449
all 3112
all 3113
s 1063
s 3115
* 3116 5
s 3117
= 453 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 240
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3114 3132
imp 3133 89
imp 3134 89
imp 424 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 562
imp 3144 89
imp 3145 89
imp 3107 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3105 3160
imp 3161 89
imp 3101 3162
imp 3163 89
* 5 1796
s 3165
+ 3166 1
= 3167 435
imp 3168 89
all 3169
imp 3170 89
+ 440 3165
= 127 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 307 3179
imp 588 3180
all 3181
all 3182
imp 3183 625
imp 3184 89
imp 3185 89
imp 424 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 638
imp 3195 89
imp 3196 89
imp 3164 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 668
imp 3206 89
imp 3207 89
imp 336 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 2353 3216
all 3217
imp 3218 89
imp 3095 3219
imp 3220 89
imp 3221 89
imp 371 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
= 239 2336
imp 3231 89
all 3232
imp 3233 89
+ 2341 127
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
+ 903 1
= 3243 240
imp 3244 89
all 3245
imp 3246 89
imp 3247 400
= 402 902
imp 3249 89
all 3250
imp 3251 89
= 408 1796
= 169 2779
imp 3254 89
all 3255
imp 3256 89
imp 3257 449
all 3258
all 3259
* 3115 5
s 3261
= 453 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 240
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 89
imp 3260 3276
imp 3277 89
imp 3278 89
imp 424 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 562
imp 3288 89
imp 3289 89
imp 3253 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3252 3304
imp 3305 89
imp 3248 3306
imp 3307 89
imp 3308 3197
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 668
imp 3317 89
imp 3318 89
imp 336 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 2353 3327
all 3328
imp 3329 89
imp 3242 3330
imp 3331 89
imp 3332 89
imp 371 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 1050 3327
all 3342
imp 3343 89
imp 1046 3344
imp 3345 89
imp 3346 89
imp 371 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
+ 5 1234
= 17 3356
imp 3355 3357
imp 3341 3358
imp 3230 3359
all 3360
all 3361
all 3362
ind 2754
= 112 1
= 51 1
* 112 0
+ 51 3367
* 127 0
+ 51 3369
= 3370 1
+ 5 3367
+ 17 3369
+ 17 2571
= 3373 3374
= 1 5
imp 1050 831
all 3377
imp 3378 89
imp 1046 3379
imp 3380 89
imp 3381 89
imp 371 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 191
imp 2928 1152
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 668
imp 3400 89
imp 3401 89
imp 336 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 1050 3410
all 3411
imp 3412 89
imp 1046 3413
imp 3414 89
imp 3415 89
imp 371 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 191
all 3425
spec 1188 127 2984
spec 3426 112 3427
spec 3391 1 3428
mp 3355 3429 2984
refl 1
law 3431
subst 3376 1 0 3430 3432
refl 3372
law 3434
subst 3375 0 1 3433 3435
+ 1 3369
= 3370 3437
= 1 17
imp 2353 831
all 3440
imp 3441 89
imp 2349 3442
imp 3443 89
imp 3444 89
imp 371 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 1692
imp 2353 3410
all 3455
imp 3456 89
imp 2349 3457
imp 3458 89
imp 3459 89
imp 371 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 1692
all 3469
spec 2370 127 2984
spec 3470 112 3471
spec 3454 5 3472
mp 3341 3473 2984
refl 5
law 3475
subst 3439 5 51 3474 3476
refl 3368
law 3478
subst 3438 51 5 3477 3479
subst 3371 3372 3356 3436 3480
= 1 3370
+ 51 0
add0 51
law 3484
= 3370 356
mul0 112
law 3487
subst 3486 3367 0 3488 3479
subst 3371 3483 51 3485 3489
subst 3482 3368 51 3490 3479
subst 3366 3368 3356 3481 3491
imp 2353 2697
all 3493
imp 3494 89
imp 2349 3495
imp 3496 89
imp 3497 89
imp 371 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 1692
imp 2829 1152
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 668
imp 3516 89
imp 3517 89
imp 336 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 2353 3526
all 3527
imp 3528 89
imp 2349 3529
imp 3530 89
imp 3531 89
imp 371 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 1692
all 3541
spec 2370 238 2984
spec 3542 112 3543
spec 3507 17 3544
mp 3230 3545 2984
subst 3365 51 3356 3492 3546
intro 3547
intro 3548
intro 3549
gen 3550
gen 3551
gen 3552
mp 3363 3364 3553
= 239 2488
imp 3555 89
all 3556
imp 3557 89
+ 2493 127
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
= 7 1870
imp 3567 89
all 3568
imp 3569 89
s 3106
+ 3571 1
= 3572 240
imp 3573 89
all 3574
imp 3575 89
imp 3576 400
= 402 3106
imp 3578 89
all 3579
imp 3580 89
= 408 3115
v n23
s 3583
= 169 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 449
all 3589
all 3590
s 2622
* 3592 5
s 3593
= 453 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 240
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 89
imp 3591 3608
imp 3609 89
imp 3610 89
imp 424 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 562
imp 3620 89
imp 3621 89
imp 3582 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3581 3636
imp 3637 89
imp 3577 3638
imp 3639 89
* 5 1063
s 3641
+ 3642 1
= 3643 435
imp 3644 89
all 3645
imp 3646 89
+ 440 3641
= 127 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3647 3653
imp 3654 89
imp 307 3655
imp 588 3656
all 3657
all 3658
imp 3659 625
imp 3660 89
imp 3661 89
imp 424 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 638
imp 3671 89
imp 3672 89
imp 3640 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 668
imp 3682 89
imp 3683 89
imp 336 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3570 3692
all 3693
imp 3694 89
imp 3566 3695
imp 3696 89
imp 3697 89
imp 371 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
s 1051
+ 3707 1
= 3708 846
imp 3709 89
all 3710
imp 3711 89
imp 3712 400
= 847 1051
imp 3714 89
all 3715
imp 3716 89
+ 394 112
= 3718 710
= 169 3115
imp 3720 89
all 3721
imp 3722 89
imp 3723 449
all 3724
all 3725
s 1071
* 3727 5
s 3728
= 453 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 240
= 17 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
imp 3742 89
imp 3726 3743
imp 3744 89
imp 3745 89
imp 424 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
= 239 2395
imp 3755 89
all 3756
imp 3757 89
+ 2400 127
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 2392 3767
imp 3768 89
imp 3769 89
imp 424 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 559
imp 3779 89
imp 3780 89
imp 3754 3781
imp 3782 89
imp 3783 89
imp 3719 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3717 3798
imp 3799 89
imp 3713 3800
imp 3801 89
= 169 903
imp 3803 89
all 3804
imp 3805 89
imp 3806 1135
all 3807
all 3808
* 3707 5
s 3810
= 372 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 112
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
imp 3824 89
imp 3809 3825
imp 3826 89
imp 3827 89
imp 424 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 638
imp 3837 89
imp 3838 89
imp 3802 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
= 127 8
imp 3848 89
imp 3847 3849
imp 3850 89
imp 3851 89
imp 3706 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
s 3008
* 3860 5
s 3861
= 372 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 112
= 17 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
= 7 2372
imp 3876 89
all 3877
imp 3878 89
* 5 454
s 3880
+ 3881 1
= 3882 435
imp 3883 89
all 3884
imp 3885 89
+ 440 3880
= 127 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3886 3892
imp 3893 89
imp 307 3894
imp 588 3895
all 3896
all 3897
imp 3898 625
imp 3899 89
imp 3900 89
imp 424 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 638
imp 3910 89
imp 3911 89
imp 2829 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 668
imp 3921 89
imp 3922 89
imp 336 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3879 3931
all 3932
imp 3933 89
imp 3875 3934
imp 3935 89
imp 3936 89
imp 371 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
s 1870
* 3946 5
s 3947
= 239 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 127
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
= 7 1051
imp 3962 89
all 3963
imp 3964 89
+ 3727 1
= 3966 240
imp 3967 89
all 3968
imp 3969 89
imp 3970 400
= 402 1071
imp 3972 89
all 3973
imp 3974 89
= 408 731
v n24
s 3977
= 169 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 449
all 3983
all 3984
s 2771
* 3986 5
s 3987
= 453 3988
imp 3989 89
all 3990
imp 3991 89
* 1 3988
+ 3993 240
= 17 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
imp 4001 89
imp 3985 4002
imp 4003 89
imp 4004 89
imp 424 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 562
imp 4014 89
imp 4015 89
imp 3976 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3975 4030
imp 4031 89
imp 3971 4032
imp 4033 89
* 5 425
s 4035
+ 4036 1
= 4037 435
imp 4038 89
all 4039
imp 4040 89
+ 440 4035
= 127 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 307 4049
imp 588 4050
all 4051
all 4052
imp 4053 625
imp 4054 89
imp 4055 89
imp 424 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 638
imp 4065 89
imp 4066 89
imp 4034 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 668
imp 4076 89
imp 4077 89
imp 336 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 3965 4086
all 4087
imp 4088 89
imp 3961 4089
imp 4090 89
imp 4091 89
imp 371 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
s 394
+ 4101 1
= 4102 1870
imp 4103 89
all 4104
imp 4105 89
imp 4106 400
+ 1870 1
= 4108 394
imp 4109 89
all 4110
imp 4111 89
+ 903 112
= 4113 867
= 169 731
imp 4115 89
all 4116
imp 4117 89
imp 4118 449
all 4119
all 4120
s 455
* 4122 5
s 4123
= 453 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 240
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4137 89
imp 4121 4138
imp 4139 89
imp 4140 89
imp 424 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
= 169 455
imp 4150 89
all 4151
imp 4152 89
imp 4153 449
all 4154
all 4155
* 3571 5
s 4157
= 239 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 127
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 4171 89
imp 4156 4172
imp 4173 89
imp 4174 89
imp 424 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 559
imp 4184 89
imp 4185 89
imp 4149 4186
imp 4187 89
imp 4188 89
imp 4114 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4112 4203
imp 4204 89
imp 4107 4205
imp 4206 89
= 169 710
imp 4208 89
all 4209
imp 4210 89
imp 4211 604
all 4212
all 4213
* 4101 5
s 4215
= 372 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 112
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
imp 4229 89
imp 4214 4230
imp 4231 89
imp 4232 89
imp 424 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 638
imp 4242 89
imp 4243 89
imp 4207 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 1018
imp 4253 89
imp 4254 89
imp 4100 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 3945 4263
imp 392 3692
all 4265
imp 4266 89
imp 388 4267
imp 4268 89
imp 4269 89
imp 371 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
+ 4122 1
= 4279 240
imp 4280 89
all 4281
imp 4282 89
imp 4283 400
= 402 455
imp 4285 89
all 4286
imp 4287 89
= 408 2780
v n25
s 4290
= 169 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 449
all 4296
all 4297
s 3584
* 4299 5
s 4300
= 453 4301
imp 4302 89
all 4303
imp 4304 89
* 1 4301
+ 4306 240
= 17 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4305 4312
imp 4313 89
imp 4314 89
imp 4298 4315
imp 4316 89
imp 4317 89
imp 424 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 562
imp 4327 89
imp 4328 89
imp 4289 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4288 4343
imp 4344 89
imp 4284 4345
imp 4346 89
* 5 2779
s 4348
+ 4349 1
= 4350 435
imp 4351 89
all 4352
imp 4353 89
+ 440 4348
= 127 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 307 4362
imp 588 4363
all 4364
all 4365
imp 4366 625
imp 4367 89
imp 4368 89
imp 424 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 638
imp 4378 89
imp 4379 89
imp 4347 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 668
imp 4389 89
imp 4390 89
imp 336 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 709 4399
all 4400
imp 4401 89
imp 705 4402
imp 4403 89
imp 4404 89
imp 371 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
= 3096 525
imp 4414 89
all 4415
imp 4416 89
imp 4417 400
= 853 903
imp 4419 89
all 4420
imp 4421 89
= 858 3106
imp 3143 933
imp 4424 89
imp 4425 89
imp 4423 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4422 4440
imp 4441 89
imp 4418 4442
imp 4443 89
imp 959 3180
all 4445
all 4446
imp 4447 994
imp 4448 89
imp 4449 89
imp 424 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 638
imp 4459 89
imp 4460 89
imp 4444 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 1018
imp 4470 89
imp 4471 89
imp 4413 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4278 4480
all 4481
imp 4034 641
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 668
imp 4491 89
imp 4492 89
imp 336 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 392 4501
all 4502
imp 4503 89
imp 388 4504
imp 4505 89
imp 4506 89
imp 371 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
+ 3116 1
= 4516 240
imp 4517 89
all 4518
imp 4519 89
imp 4520 400
= 402 3115
imp 4522 89
all 4523
imp 4524 89
= 408 2622
v n26
s 4527
= 169 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 449
all 4533
all 4534
s 3978
* 4536 5
s 4537
= 453 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 240
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
imp 4551 89
imp 4535 4552
imp 4553 89
imp 4554 89
imp 424 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 562
imp 4564 89
imp 4565 89
imp 4526 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4525 4580
imp 4581 89
imp 4521 4582
imp 4583 89
imp 4584 812
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 668
imp 4593 89
imp 4594 89
imp 336 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 709 4603
all 4604
imp 4605 89
imp 705 4606
imp 4607 89
imp 4608 89
imp 371 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
= 2611 525
imp 4618 89
all 4619
imp 4620 89
imp 4621 400
= 853 710
imp 4623 89
all 4624
imp 4625 89
= 858 1071
imp 2657 933
imp 4628 89
imp 4629 89
imp 4627 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4626 4644
imp 4645 89
imp 4622 4646
imp 4647 89
imp 4648 1008
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 1018
imp 4657 89
imp 4658 89
imp 4617 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4515 4667
all 4668
all 4669
spec 1033 241 2984
spec 4670 127 4671
spec 4482 261 4672
spec 4264 17 4673
mp 3026 4674 2984
* 240 5
+ 17 4676
= 112 4677
* 525 17
+ 112 4679
= 127 4680
= 239 3811
imp 4682 89
all 4683
imp 4684 89
+ 3816 127
= 17 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4685 4691
imp 4692 89
= 7 394
imp 4694 89
all 4695
imp 4696 89
+ 455 1
= 4698 240
imp 4699 89
all 4700
imp 4701 89
imp 4702 400
= 402 454
imp 4704 89
all 4705
imp 4706 89
= 408 2779
= 169 4290
imp 4709 89
all 4710
imp 4711 89
imp 4712 449
all 4713
all 4714
* 3584 5
s 4716
= 453 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 240
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
imp 4730 89
imp 4715 4731
imp 4732 89
imp 4733 89
imp 424 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 562
imp 4743 89
imp 4744 89
imp 4708 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4707 4759
imp 4760 89
imp 4703 4761
imp 4762 89
imp 4763 4380
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 668
imp 4772 89
imp 4773 89
imp 336 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4697 4782
all 4783
imp 4784 89
imp 4693 4785
imp 4786 89
imp 4787 89
imp 371 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
= 3243 1051
imp 4797 89
all 4798
imp 4799 89
imp 4800 400
= 1052 902
imp 4802 89
all 4803
imp 4804 89
+ 710 112
= 4806 1796
= 239 3729
imp 4808 89
all 4809
imp 4810 89
+ 3734 127
= 17 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4811 4817
imp 4818 89
imp 4819 89
imp 3726 4820
imp 4821 89
imp 4822 89
imp 424 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 559
imp 4832 89
imp 4833 89
imp 3287 4834
imp 4835 89
imp 4836 89
imp 4807 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4805 4851
imp 4852 89
imp 4801 4853
imp 4854 89
imp 2424 3180
all 4856
all 4857
= 372 2430
imp 4859 89
all 4860
imp 4861 89
+ 2435 112
= 17 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4862 4868
imp 4869 89
imp 4870 89
imp 4858 4871
imp 4872 89
imp 4873 89
imp 424 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 638
imp 4883 89
imp 4884 89
imp 4855 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
= 240 8
imp 4894 89
imp 4893 4895
imp 4896 89
imp 4897 89
imp 4796 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
s 2372
* 4906 5
s 4907
= 2379 4908
imp 4909 89
all 4910
imp 4911 89
* 1 4908
+ 4913 525
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4912 4919
imp 4920 89
= 7 3946
imp 4922 89
all 4923
imp 4924 89
+ 3106 1
= 4926 240
imp 4927 89
all 4928
imp 4929 89
imp 4930 400
= 402 1796
imp 4932 89
all 4933
imp 4934 89
= 408 1063
= 169 3583
imp 4937 89
all 4938
imp 4939 89
imp 4940 449
all 4941
all 4942
* 2622 5
s 4944
= 453 4945
imp 4946 89
all 4947
imp 4948 89
* 1 4945
+ 4950 240
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4949 4956
imp 4957 89
imp 4958 89
imp 4943 4959
imp 4960 89
imp 4961 89
imp 424 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 562
imp 4971 89
imp 4972 89
imp 4936 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4935 4987
imp 4988 89
imp 4931 4989
imp 4990 89
imp 4991 3673
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 668
imp 5000 89
imp 5001 89
imp 336 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 4925 5010
all 5011
imp 5012 89
imp 4921 5013
imp 5014 89
imp 5015 89
imp 371 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
s 3946
* 5025 5
s 5026
= 372 5027
imp 5028 89
all 5029
imp 5030 89
* 1 5027
+ 5032 112
= 17 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5031 5038
imp 5039 89
= 7 3707
imp 5041 89
all 5042
imp 5043 89
+ 1071 1
= 5045 240
imp 5046 89
all 5047
imp 5048 89
imp 5049 400
= 402 721
imp 5051 89
all 5052
imp 5053 89
= 408 425
= 169 3977
imp 5056 89
all 5057
imp 5058 89
imp 5059 449
all 5060
all 5061
* 2771 5
s 5063
= 453 5064
imp 5065 89
all 5066
imp 5067 89
* 1 5064
+ 5069 240
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5068 5075
imp 5076 89
imp 5077 89
imp 5062 5078
imp 5079 89
imp 5080 89
imp 424 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 562
imp 5090 89
imp 5091 89
imp 5055 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5054 5106
imp 5107 89
imp 5050 5108
imp 5109 89
imp 5110 4067
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 668
imp 5119 89
imp 5120 89
imp 336 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5044 5129
all 5130
imp 5131 89
imp 5040 5132
imp 5133 89
imp 5134 89
imp 371 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
= 239 4216
imp 5144 89
all 5145
imp 5146 89
+ 4221 127
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5147 5153
imp 5154 89
= 7 903
imp 5156 89
all 5157
imp 5158 89
+ 3115 1
= 5160 240
imp 5161 89
all 5162
imp 5163 89
imp 5164 400
= 402 1063
imp 5166 89
all 5167
imp 5168 89
= 408 723
= 169 4527
imp 5171 89
all 5172
imp 5173 89
imp 5174 449
all 5175
all 5176
* 3978 5
s 5178
= 453 5179
imp 5180 89
all 5181
imp 5182 89
* 1 5179
+ 5184 240
= 17 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
imp 5192 89
imp 5177 5193
imp 5194 89
imp 5195 89
imp 424 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 562
imp 5205 89
imp 5206 89
imp 5170 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5169 5221
imp 5222 89
imp 5165 5223
imp 5224 89
* 5 723
s 5226
+ 5227 1
= 5228 435
imp 5229 89
all 5230
imp 5231 89
+ 440 5226
= 127 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 307 5240
imp 588 5241
all 5242
all 5243
imp 5244 625
imp 5245 89
imp 5246 89
imp 424 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 638
imp 5256 89
imp 5257 89
imp 5225 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 668
imp 5267 89
imp 5268 89
imp 336 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5159 5277
all 5278
imp 5279 89
imp 5155 5280
imp 5281 89
imp 5282 89
imp 371 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
= 711 394
imp 5292 89
all 5293
imp 5294 89
imp 5295 400
= 395 483
imp 5297 89
all 5298
imp 5299 89
+ 867 112
= 5301 721
= 239 4124
imp 5303 89
all 5304
imp 5305 89
+ 4129 127
= 17 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 89
imp 4121 5315
imp 5316 89
imp 5317 89
imp 424 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 559
imp 5327 89
imp 5328 89
imp 758 5329
imp 5330 89
imp 5331 89
imp 5302 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5300 5346
imp 5347 89
imp 5296 5348
imp 5349 89
= 169 3106
imp 5351 89
all 5352
imp 5353 89
imp 5354 795
all 5355
all 5356
* 2610 5
s 5358
= 372 5359
imp 5360 89
all 5361
imp 5362 89
* 1 5359
+ 5364 112
= 17 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5363 5370
imp 5371 89
imp 5372 89
imp 5357 5373
imp 5374 89
imp 5375 89
imp 424 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 638
imp 5385 89
imp 5386 89
imp 5350 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 1018
imp 5396 89
imp 5397 89
imp 5291 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5143 5406
imp 392 4782
all 5408
imp 5409 89
imp 388 5410
imp 5411 89
imp 5412 89
imp 371 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
+ 731 1
= 5422 240
imp 5423 89
all 5424
imp 5425 89
imp 5426 400
= 402 425
imp 5428 89
all 5429
imp 5430 89
= 408 2770
v n27
= 169 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 449
all 5438
all 5439
* 4291 5
s 5441
= 453 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 240
= 17 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
imp 5455 89
imp 5440 5456
imp 5457 89
imp 5458 89
imp 424 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 562
imp 5468 89
imp 5469 89
imp 5432 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5431 5484
imp 5485 89
imp 5427 5486
imp 5487 89
* 5 2770
s 5489
+ 5490 1
= 5491 435
imp 5492 89
all 5493
imp 5494 89
+ 440 5489
= 127 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 307 5503
imp 588 5504
all 5505
all 5506
imp 5507 625
imp 5508 89
imp 5509 89
imp 424 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 638
imp 5519 89
imp 5520 89
imp 5488 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 668
imp 5530 89
imp 5531 89
imp 336 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 709 5540
all 5541
imp 5542 89
imp 705 5543
imp 5544 89
imp 5545 89
imp 371 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
= 2863 525
imp 5555 89
all 5556
imp 5557 89
imp 5558 400
= 853 409
imp 5560 89
all 5561
imp 5562 89
= 858 454
imp 2907 933
imp 5565 89
imp 5566 89
imp 5564 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5563 5581
imp 5582 89
imp 5559 5583
imp 5584 89
imp 959 3895
all 5586
all 5587
imp 5588 994
imp 5589 89
imp 5590 89
imp 424 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 638
imp 5600 89
imp 5601 89
imp 5585 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 1018
imp 5611 89
imp 5612 89
imp 5554 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5421 5621
all 5622
imp 5225 641
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 668
imp 5632 89
imp 5633 89
imp 336 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 392 5642
all 5643
imp 5644 89
imp 388 5645
imp 5646 89
imp 5647 89
imp 371 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
+ 2780 1
= 5657 240
imp 5658 89
all 5659
imp 5660 89
imp 5661 400
= 402 2779
imp 5663 89
all 5664
imp 5665 89
= 408 3583
v n28
= 169 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 449
all 5673
all 5674
* 4528 5
s 5676
= 453 5677
imp 5678 89
all 5679
imp 5680 89
* 1 5677
+ 5682 240
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 89
imp 5675 5691
imp 5692 89
imp 5693 89
imp 424 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 562
imp 5703 89
imp 5704 89
imp 5667 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5666 5719
imp 5720 89
imp 5662 5721
imp 5722 89
imp 5723 812
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 668
imp 5732 89
imp 5733 89
imp 336 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 709 5742
all 5743
imp 5744 89
imp 705 5745
imp 5746 89
imp 5747 89
imp 371 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
= 4926 525
imp 5757 89
all 5758
imp 5759 89
imp 5760 400
= 853 1796
imp 5762 89
all 5763
imp 5764 89
= 858 1063
imp 4970 933
imp 5767 89
imp 5768 89
imp 5766 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5765 5783
imp 5784 89
imp 5761 5785
imp 5786 89
imp 5787 1008
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 1018
imp 5796 89
imp 5797 89
imp 5756 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5656 5806
all 5807
all 5808
spec 1033 608 2984
spec 5809 525 5810
spec 5623 241 5811
spec 5407 112 5812
mp 5024 5813 2984
* 608 112
+ 127 5815
= 240 5816
* 407 127
+ 240 5818
= 525 5819
= 7 483
imp 5821 89
all 5822
imp 5823 89
imp 5824 5540
all 5825
imp 5826 89
imp 918 5827
imp 5828 89
imp 5829 89
imp 371 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
= 2863 902
imp 5839 89
all 5840
imp 5841 89
imp 5842 400
+ 902 1
= 5844 409
imp 5845 89
all 5846
imp 5847 89
+ 1796 112
= 5849 454
= 239 3262
imp 5851 89
all 5852
imp 5853 89
+ 3267 127
= 17 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5854 5860
imp 5861 89
imp 5862 89
imp 3260 5863
imp 5864 89
imp 5865 89
imp 424 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 559
imp 5875 89
imp 5876 89
imp 2907 5877
imp 5878 89
imp 5879 89
imp 5850 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5848 5894
imp 5895 89
imp 5843 5896
imp 5897 89
imp 863 3895
all 5899
all 5900
= 372 869
imp 5902 89
all 5903
imp 5904 89
+ 874 112
= 17 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 89
imp 5901 5914
imp 5915 89
imp 5916 89
imp 424 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 638
imp 5926 89
imp 5927 89
imp 5898 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
= 525 8
imp 5937 89
imp 5936 5938
imp 5939 89
imp 5940 89
imp 5838 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
= 1784 3811
imp 5949 89
all 5950
imp 5951 89
+ 3816 608
= 17 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
imp 5960 4785
imp 5961 89
imp 5962 89
imp 371 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 4229 5280
imp 5972 89
imp 5973 89
imp 371 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
= 239 1805
imp 5983 89
all 5984
imp 5985 89
+ 1810 127
= 17 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5986 5992
imp 5993 89
= 7 409
imp 5995 89
all 5996
imp 5997 89
* 5 3583
s 5999
+ 6000 1
= 6001 435
imp 6002 89
all 6003
imp 6004 89
+ 440 5999
= 127 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
imp 307 6013
imp 588 6014
all 6015
all 6016
imp 6017 625
imp 6018 89
imp 6019 89
imp 424 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 638
imp 6029 89
imp 6030 89
imp 5723 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 668
imp 6040 89
imp 6041 89
imp 336 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 5998 6050
all 6051
imp 6052 89
imp 5994 6053
imp 6054 89
imp 6055 89
imp 371 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
= 4926 483
imp 6065 89
all 6066
imp 6067 89
imp 6068 400
+ 483 1
= 6070 1796
imp 6071 89
all 6072
imp 6073 89
+ 721 112
= 6075 1063
= 239 733
imp 6077 89
all 6078
imp 6079 89
+ 738 127
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 6088 89
imp 730 6089
imp 6090 89
imp 6091 89
imp 424 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 559
imp 6101 89
imp 6102 89
imp 4970 6103
imp 6104 89
imp 6105 89
imp 6076 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6074 6120
imp 6121 89
imp 6069 6122
imp 6123 89
= 169 454
imp 6125 89
all 6126
imp 6127 89
imp 6128 3656
all 6129
all 6130
* 3106 5
s 6132
= 372 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 112
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 89
imp 6131 6147
imp 6148 89
imp 6149 89
imp 424 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 638
imp 6159 89
imp 6160 89
imp 6124 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 1018
imp 6170 89
imp 6171 89
imp 6064 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 5982 6180
imp 392 5540
all 6182
imp 6183 89
imp 388 6184
imp 6185 89
imp 6186 89
imp 371 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
+ 2622 1
= 6196 240
imp 6197 89
all 6198
imp 6199 89
imp 6200 400
= 402 723
imp 6202 89
all 6203
imp 6204 89
= 408 3977
v n29
= 169 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 449
all 6212
all 6213
s 5433
* 6215 5
s 6216
= 453 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 240
= 17 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
imp 6230 89
imp 6214 6231
imp 6232 89
imp 6233 89
imp 424 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 562
imp 6243 89
imp 6244 89
imp 6206 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6205 6259
imp 6260 89
imp 6201 6261
imp 6262 89
* 5 3977
s 6264
+ 6265 1
= 6266 435
imp 6267 89
all 6268
imp 6269 89
+ 440 6264
= 127 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
imp 307 6278
imp 588 6279
all 6280
all 6281
imp 6282 625
imp 6283 89
imp 6284 89
imp 424 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 638
imp 6294 89
imp 6295 89
imp 6263 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 668
imp 6305 89
imp 6306 89
imp 336 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 709 6315
all 6316
imp 6317 89
imp 705 6318
imp 6319 89
imp 6320 89
imp 371 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
= 5045 525
imp 6330 89
all 6331
imp 6332 89
imp 6333 400
= 853 721
imp 6335 89
all 6336
imp 6337 89
= 858 425
imp 5089 933
imp 6340 89
imp 6341 89
imp 6339 6342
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
imp 6353 89
all 6354
imp 6355 89
imp 6338 6356
imp 6357 89
imp 6334 6358
imp 6359 89
imp 959 4050
all 6361
all 6362
imp 6363 994
imp 6364 89
imp 6365 89
imp 424 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 638
imp 6375 89
imp 6376 89
imp 6360 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 1018
imp 6386 89
imp 6387 89
imp 6329 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6195 6396
all 6397
imp 5723 641
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 668
imp 6407 89
imp 6408 89
imp 336 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 392 6417
all 6418
imp 6419 89
imp 388 6420
imp 6421 89
imp 6422 89
imp 371 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
+ 2771 1
= 6432 240
imp 6433 89
all 6434
imp 6435 89
imp 6436 400
= 402 2770
imp 6438 89
all 6439
imp 6440 89
= 408 4290
v n30
= 169 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 449
all 6448
all 6449
s 5668
* 6451 5
s 6452
= 453 6453
imp 6454 89
all 6455
imp 6456 89
* 1 6453
+ 6458 240
= 17 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6457 6464
imp 6465 89
imp 6466 89
imp 6450 6467
imp 6468 89
imp 6469 89
imp 424 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 562
imp 6479 89
imp 6480 89
imp 6442 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6441 6495
imp 6496 89
imp 6437 6497
imp 6498 89
imp 6499 812
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 668
imp 6508 89
imp 6509 89
imp 336 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 709 6518
all 6519
imp 6520 89
imp 705 6521
imp 6522 89
imp 6523 89
imp 371 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
= 4698 525
imp 6533 89
all 6534
imp 6535 89
imp 6536 400
= 853 454
imp 6538 89
all 6539
imp 6540 89
= 858 2779
imp 4742 933
imp 6543 89
imp 6544 89
imp 6542 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6541 6559
imp 6560 89
imp 6537 6561
imp 6562 89
imp 6563 1008
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 1018
imp 6572 89
imp 6573 89
imp 6532 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6431 6582
all 6583
all 6584
spec 1033 584 2984
spec 6585 407 6586
spec 6398 608 6587
spec 6181 127 6588
mp 5971 6589 2984
* 584 240
+ 525 6591
= 608 6592
* 955 525
+ 608 6594
= 407 6595
= 584 1
+ 240 127
+ 525 240
= 6599 1
* 955 5
+ 112 6601
+ 6602 127
* 393 17
+ 127 6604
+ 6605 240
= 6606 1
* 955 1
+ 17 6608
+ 6602 6609
* 393 5
+ 112 6611
+ 6605 6612
= 6613 1
+ 112 17
* 955 8
+ 6615 6616
+ 127 112
* 393 18
+ 6618 6619
= 6620 1
+ 608 6616
+ 407 6619
* 393 1
+ 407 6624
= 6623 6625
= 1 608
refl 525
law 6628
subst 6627 525 8 2984 6629
refl 6622
law 6631
subst 6626 8 525 6630 6632
+ 1 6619
= 6620 6634
= 1 407
refl 608
law 6637
subst 6636 608 6615 2984 6638
refl 6617
law 6640
subst 6635 6615 608 6639 6641
subst 6621 6622 6595 6633 6642
* 1 955
* 5 955
+ 17 112
+ 6645 6646
+ 6644 6647
= 1 6620
+ 6644 6645
+ 6646 6650
+ 112 127
* 17 393
+ 960 6653
+ 6652 6654
= 6655 1
+ 6645 112
+ 6644 6657
+ 17 6658
+ 6653 127
+ 960 6660
+ 112 6661
= 6662 1
+ 17 6657
+ 6644 6664
+ 112 6660
+ 960 6666
+ 960 1
= 6667 6668
+ 6653 1
+ 112 6670
+ 6653 113
= 6671 6672
+ 127 8
+ 5 128
= 6674 6675
all 6676
spec 34 17 2984
spec 6677 6645 6678
spec 6673 112 6679
refl 6665
law 6681
subst 6669 6664 6647 6680 6682
+ 112 6668
+ 960 113
= 6684 6685
spec 6677 6644 6678
spec 6686 6657 6687
subst 6663 6665 6648 6683 6688
+ 112 6650
+ 17 6690
+ 127 6654
+ 112 6692
= 6693 113
= 6692 1
+ 112 6645
+ 6644 6696
+ 127 6653
+ 960 6698
= 6699 6668
+ 1 127
= 128 6701
spec 15 112 2984
spec 6702 6645 6703
refl 6697
law 6705
subst 6700 6696 6657 6704 6706
+ 127 6668
+ 960 128
= 6708 6709
+ 240 8
+ 5 402
= 6711 6712
all 6713
spec 34 112 2984
spec 6714 6644 6715
spec 6710 6645 6716
subst 6695 6697 6658 6707 6717
refl 6691
law 6719
subst 6694 6690 6658 6718 6720
+ 6652 1
+ 112 128
= 6722 6723
+ 127 5
+ 6725 1
= 6726 6674
all 6727
spec 23 17 2984
spec 6728 112 6729
spec 6724 6650 6730
subst 6656 6691 6659 6721 6731
subst 6656 6659 6648 6689 6732
+ 6646 6616
+ 6652 6619
= 6735 6722
= 6619 1
* 955 13
+ 5 17
* 393 6739
= 6740 1
+ 6608 6601
+ 6611 6604
= 6743 1
+ 6644 6601
+ 960 6604
= 6746 6668
* 1 393
= 6624 6748
spec 66 955 2984
spec 6749 5 6750
refl 6745
law 6752
subst 6747 6601 6645 6751 6753
+ 1 6604
= 6743 6755
spec 6749 1 6750
refl 6742
law 6758
subst 6756 6608 6644 6757 6759
subst 6744 6745 6650 6754 6760
* 393 8
+ 6611 6624
= 6762 6763
* 902 8
* 902 5
* 902 1
+ 6766 6767
= 6765 6768
all 6769
spec 74 955 2984
spec 6770 1 6771
spec 6764 5 6772
subst 6741 6742 6650 6761 6773
= 6619 6624
= 25 42
spec 15 5 2984
spec 6776 1 6777
refl 6616
law 6779
subst 6775 8 13 6778 6780
subst 6737 6738 6650 6774 6781
refl 6734
law 6783
subst 6736 6616 6650 6782 6784
spec 6702 17 6703
subst 6635 6615 6646 6786 6641
subst 6621 6734 6651 6785 6787
subst 6621 6651 6648 6733 6788
subst 6649 6617 6648 6789 6641
+ 6644 17
+ 6657 6791
+ 960 112
+ 6660 6793
= 6794 1
+ 6644 6646
+ 6645 6796
+ 6653 6668
+ 960 6670
= 6798 6799
* 112 902
+ 6801 8
+ 6801 1
+ 5 6803
= 6802 6804
all 6805
spec 34 6645 2984
spec 6806 6644 6807
spec 6800 6646 6808
+ 112 6791
+ 6645 6810
+ 127 6793
+ 6653 6812
= 6813 6670
= 6812 1
+ 6644 6615
+ 960 6618
= 6817 6668
refl 6816
law 6819
subst 6818 6615 6646 6786 6820
spec 6710 17 6716
subst 6815 6816 6796 6821 6822
refl 6811
law 6824
subst 6814 6810 6796 6823 6825
+ 6660 1
+ 6653 128
= 6827 6828
+ 6801 5
+ 6830 1
= 6831 6802
all 6832
spec 23 6645 2984
spec 6833 112 6834
spec 6829 6791 6835
subst 6795 6811 6797 6826 6836
subst 6795 6797 6648 6809 6837
+ 6657 6609
+ 6660 6612
= 6840 6827
= 6612 1
+ 17 6644
+ 1 112
= 113 6844
spec 15 17 2984
spec 6845 6644 6846
= 6612 113
refl 6609
law 6849
subst 6848 6608 6644 6757 6850
subst 6842 6843 6791 6847 6851
refl 6839
law 6853
subst 6841 6609 6791 6852 6854
+ 1 6612
= 6613 6856
= 6605 1
= 6605 128
refl 6602
law 6860
subst 6859 6601 6645 6751 6861
subst 6858 6696 6657 6704 6862
refl 6610
law 6864
subst 6857 6602 6657 6863 6865
subst 6614 6839 6792 6855 6866
subst 6614 6792 6648 6838 6867
subst 6614 6648 6617 6790 6868
subst 6614 6617 6595 6643 6869
+ 6605 1
= 6606 6871
= 2863 903
imp 6873 89
all 6874
imp 6875 89
imp 6876 400
= 3243 409
imp 6878 89
all 6879
imp 6880 89
+ 3106 112
= 6882 454
= 239 3118
imp 6884 89
all 6885
imp 6886 89
+ 3123 127
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 89
imp 3114 6896
imp 6897 89
imp 6898 89
imp 424 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 559
imp 6908 89
imp 6909 89
imp 2907 6910
imp 6911 89
imp 6912 89
imp 6883 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6881 6927
imp 6928 89
imp 6877 6929
imp 6930 89
imp 2389 3895
all 6932
all 6933
= 372 2395
imp 6935 89
all 6936
imp 6937 89
+ 2400 112
= 17 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6938 6944
imp 6945 89
imp 6946 89
imp 6934 6947
imp 6948 89
imp 6949 89
imp 424 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 2515
imp 6959 89
imp 6960 89
imp 6931 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
= 2759 903
imp 6970 89
all 6971
imp 6972 89
imp 6973 400
= 3243 867
imp 6975 89
all 6976
imp 6977 89
= 6882 455
imp 2808 6910
imp 6980 89
imp 6981 89
imp 6979 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6978 6996
imp 6997 89
imp 6974 6998
imp 6999 89
= 525 59
imp 7001 89
imp 6958 7002
imp 7003 89
imp 7004 89
imp 7000 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
= 3572 710
imp 7014 89
all 7015
imp 7016 89
imp 7017 400
= 711 3106
imp 7019 89
all 7020
imp 7021 89
+ 1071 112
= 7023 3115
= 239 2632
imp 7025 89
all 7026
imp 7027 89
+ 2637 127
= 17 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7028 7034
imp 7035 89
imp 7036 89
imp 2629 7037
imp 7038 89
imp 7039 89
imp 424 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 559
imp 7049 89
imp 7050 89
imp 3619 7051
imp 7052 89
imp 7053 89
imp 7024 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7022 7068
imp 7069 89
imp 7018 7070
imp 7071 89
imp 4153 3656
all 7073
all 7074
= 372 4158
imp 7076 89
all 7077
imp 7078 89
+ 4163 112
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7079 7085
imp 7086 89
imp 7087 89
imp 7075 7088
imp 7089 89
imp 7090 89
imp 424 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 608 59
imp 7100 89
imp 7099 7101
imp 7102 89
imp 7103 89
imp 7072 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
= 4926 710
imp 7113 89
all 7114
imp 7115 89
imp 7116 400
= 711 1796
imp 7118 89
all 7119
imp 7120 89
= 7023 1063
imp 4970 7051
imp 7123 89
imp 7124 89
imp 7122 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7121 7139
imp 7140 89
imp 7117 7141
imp 7142 89
= 240 59
imp 7144 89
imp 7099 7145
imp 7146 89
imp 7147 89
imp 7143 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
+ 112 6624
= 240 7157
imp 6169 7158
imp 7156 7159
imp 7112 7160
imp 2582 7161
= 3966 867
imp 7163 89
all 7164
imp 7165 89
imp 7166 400
= 2863 1071
imp 7168 89
all 7169
imp 7170 89
+ 455 112
= 7172 731
= 239 2783
imp 7174 89
all 7175
imp 7176 89
+ 2788 127
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
imp 7185 89
imp 2778 7186
imp 7187 89
imp 7188 89
imp 424 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 559
imp 7198 89
imp 7199 89
imp 4013 7200
imp 7201 89
imp 7202 89
imp 7173 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7171 7217
imp 7218 89
imp 7167 7219
imp 7220 89
imp 3723 4050
all 7222
all 7223
= 372 3729
imp 7225 89
all 7226
imp 7227 89
+ 3734 112
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
imp 7224 7237
imp 7238 89
imp 7239 89
imp 424 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
= 407 59
imp 7249 89
imp 7248 7250
imp 7251 89
imp 7252 89
imp 7221 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
= 5045 867
imp 7262 89
all 7263
imp 7264 89
imp 7265 400
= 2863 721
imp 7267 89
all 7268
imp 7269 89
= 7172 425
imp 5089 7200
imp 7272 89
imp 7273 89
imp 7271 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7270 7288
imp 7289 89
imp 7266 7290
imp 7291 89
imp 7248 2559
imp 7293 89
imp 7294 89
imp 7292 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
= 5045 409
imp 7304 89
all 7305
imp 7306 89
imp 7307 400
+ 409 1
= 7309 721
imp 7310 89
all 7311
imp 7312 89
+ 454 112
= 7314 425
= 239 2882
imp 7316 89
all 7317
imp 7318 89
+ 2887 127
= 17 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7319 7325
imp 7326 89
imp 7327 89
imp 2880 7328
imp 7329 89
imp 7330 89
imp 424 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 559
imp 7340 89
imp 7341 89
imp 5089 7342
imp 7343 89
imp 7344 89
imp 7315 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7313 7359
imp 7360 89
imp 7308 7361
imp 7362 89
imp 1067 4050
all 7364
all 7365
= 372 1073
imp 7367 89
all 7368
imp 7369 89
+ 1078 112
= 17 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7370 7376
imp 7377 89
imp 7378 89
imp 7366 7379
imp 7380 89
imp 7381 89
imp 424 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 638
imp 7391 89
imp 7392 89
imp 7363 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
+ 5 6767
= 525 7402
imp 7401 7403
imp 7303 7404
imp 7261 7405
imp 2582 7406
all 7407
= 4279 3106
imp 7409 89
all 7410
imp 7411 89
imp 7412 400
= 4926 455
imp 7414 89
all 7415
imp 7416 89
+ 3115 112
= 7418 2780
= 239 3594
imp 7420 89
all 7421
imp 7422 89
+ 3599 127
= 17 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 89
imp 3591 7432
imp 7433 89
imp 7434 89
imp 424 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 559
imp 7444 89
imp 7445 89
imp 4326 7446
imp 7447 89
imp 7448 89
imp 7419 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7417 7463
imp 7464 89
imp 7413 7465
imp 7466 89
imp 4118 4363
all 7468
all 7469
= 372 4124
imp 7471 89
all 7472
imp 7473 89
+ 4129 112
= 17 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7474 7480
imp 7481 89
imp 7482 89
imp 7470 7483
imp 7484 89
imp 7485 89
imp 424 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 2515
imp 7495 89
imp 7496 89
imp 7467 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
= 4698 3106
imp 7506 89
all 7507
imp 7508 89
imp 7509 400
= 4926 454
imp 7511 89
all 7512
imp 7513 89
= 7418 2779
imp 4742 7446
imp 7516 89
imp 7517 89
imp 7515 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7514 7532
imp 7533 89
imp 7510 7534
imp 7535 89
imp 7494 2559
imp 7537 89
imp 7538 89
imp 7536 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
= 4698 1796
imp 7548 89
all 7549
imp 7550 89
imp 7551 400
+ 1796 1
= 7553 454
imp 7554 89
all 7555
imp 7556 89
+ 1063 112
= 7558 2779
= 239 4945
imp 7560 89
all 7561
imp 7562 89
+ 4950 127
= 17 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
imp 7571 89
imp 4943 7572
imp 7573 89
imp 7574 89
imp 424 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 559
imp 7584 89
imp 7585 89
imp 4742 7586
imp 7587 89
imp 7588 89
imp 7559 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7557 7603
imp 7604 89
imp 7552 7605
imp 7606 89
imp 429 4363
all 7608
all 7609
= 372 457
imp 7611 89
all 7612
imp 7613 89
+ 462 112
= 17 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7614 7620
imp 7621 89
imp 7622 89
imp 7610 7623
imp 7624 89
imp 7625 89
imp 424 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 638
imp 7635 89
imp 7636 89
imp 7607 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
* 483 1
+ 5 7646
= 17 7647
imp 7645 7648
imp 7547 7649
imp 7505 7650
imp 2582 7651
all 7652
all 7653
= 4516 526
imp 7655 89
all 7656
imp 7657 89
imp 7658 400
= 2379 3115
imp 7660 89
all 7661
imp 7662 89
= 2384 2622
imp 4563 2458
imp 7665 89
imp 7666 89
imp 7664 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7663 7681
imp 7682 89
imp 7659 7683
imp 7684 89
imp 2483 5241
all 7686
all 7687
imp 7688 2502
imp 7689 89
imp 7690 89
imp 424 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 2515
imp 7700 89
imp 7701 89
imp 7685 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
= 5160 526
imp 7711 89
all 7712
imp 7713 89
imp 7714 400
= 2379 1063
imp 7716 89
all 7717
imp 7718 89
= 2384 723
imp 5204 2458
imp 7721 89
imp 7722 89
imp 7720 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7719 7737
imp 7738 89
imp 7715 7739
imp 7740 89
imp 7699 2559
imp 7742 89
imp 7743 89
imp 7741 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
= 5160 525
imp 7753 89
all 7754
imp 7755 89
imp 7756 400
= 853 1063
imp 7758 89
all 7759
imp 7760 89
= 858 723
imp 5204 933
imp 7763 89
imp 7764 89
imp 7762 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7761 7779
imp 7780 89
imp 7757 7781
imp 7782 89
imp 959 5241
all 7784
all 7785
imp 7786 994
imp 7787 89
imp 7788 89
imp 424 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 638
imp 7798 89
imp 7799 89
imp 7783 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
* 409 1
+ 5 7809
= 17 7810
imp 7808 7811
imp 7752 7812
imp 7710 7813
imp 2582 7814
all 7815
all 7816
all 7817
+ 2630 1
= 7819 526
imp 7820 89
all 7821
imp 7822 89
imp 7823 400
= 2379 731
imp 7825 89
all 7826
imp 7827 89
= 2384 2771
= 169 6215
imp 7830 89
all 7831
imp 7832 89
imp 7833 449
all 7834
all 7835
s 4291
* 7837 5
s 7838
= 453 7839
imp 7840 89
all 7841
imp 7842 89
* 1 7839
+ 7844 240
= 17 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 89
imp 7836 7853
imp 7854 89
imp 7855 89
imp 424 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 2458
imp 7865 89
imp 7866 89
imp 7829 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7828 7881
imp 7882 89
imp 7824 7883
imp 7884 89
imp 7885 2518
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
= 5422 526
imp 7894 89
all 7895
imp 7896 89
imp 7897 400
= 2379 425
imp 7899 89
all 7900
imp 7901 89
= 2384 2770
imp 5467 2458
imp 7904 89
imp 7905 89
imp 7903 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7902 7920
imp 7921 89
imp 7898 7922
imp 7923 89
imp 7924 2562
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
= 5422 525
imp 7933 89
all 7934
imp 7935 89
imp 7936 400
= 853 425
imp 7938 89
all 7939
imp 7940 89
= 858 2770
imp 5467 933
imp 7943 89
imp 7944 89
imp 7942 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7941 7959
imp 7960 89
imp 7937 7961
imp 7962 89
imp 7963 1008
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 2573
imp 7932 7972
imp 7893 7973
imp 2582 7974
all 7975
all 7976
all 7977
all 7978
spec 2588 393 2984
spec 7979 955 7980
spec 7818 584 7981
spec 7654 127 7982
spec 7408 17 7983
spec 7162 1 7984
mp 2582 7985 2984
mp 7013 7986 2984
mp 6969 7987 2984
mp 5936 7988 2984
refl 6603
law 7990
subst 6872 127 6609 7989 7991
subst 6607 6610 6595 6870 7992
+ 1 240
= 6599 7994
= 2379 2430
imp 7996 89
all 7997
imp 7998 89
+ 2435 525
= 17 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7999 8005
imp 8006 89
= 7 710
imp 8008 89
all 8009
imp 8010 89
imp 8011 5540
all 8012
imp 8013 89
imp 8007 8014
imp 8015 89
imp 8016 89
imp 371 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
= 847 2430
imp 8026 89
all 8027
imp 8028 89
+ 2435 407
= 17 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
= 7819 240
imp 8038 89
all 8039
imp 8040 89
imp 8041 400
= 402 731
imp 8043 89
all 8044
imp 8045 89
= 408 2771
imp 7864 562
imp 8048 89
imp 8049 89
imp 8047 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8046 8064
imp 8065 89
imp 8042 8066
imp 8067 89
imp 8068 5521
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 668
imp 8077 89
imp 8078 89
imp 336 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8011 8087
all 8088
imp 8089 89
imp 8037 8090
imp 8091 89
imp 8092 89
imp 371 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
= 4108 5359
imp 8102 89
all 8103
imp 8104 89
+ 5364 584
= 17 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
= 7 867
imp 8114 89
all 8115
imp 8116 89
+ 2781 1
= 8118 240
imp 8119 89
all 8120
imp 8121 89
imp 8122 400
= 402 2780
imp 8124 89
all 8125
imp 8126 89
= 408 3584
= 169 6451
imp 8129 89
all 8130
imp 8131 89
imp 8132 449
all 8133
all 8134
s 4528
* 8136 5
s 8137
= 453 8138
imp 8139 89
all 8140
imp 8141 89
* 1 8138
+ 8143 240
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8142 8149
imp 8150 89
imp 8151 89
imp 8135 8152
imp 8153 89
imp 8154 89
imp 424 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 562
imp 8164 89
imp 8165 89
imp 8128 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8127 8180
imp 8181 89
imp 8123 8182
imp 8183 89
imp 8184 6031
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 668
imp 8193 89
imp 8194 89
imp 336 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8117 8203
all 8204
imp 8205 89
imp 8113 8206
imp 8207 89
imp 8208 89
imp 371 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
= 1784 5359
imp 8218 89
all 8219
imp 8220 89
+ 5364 608
= 17 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 8117 6050
all 8230
imp 8231 89
imp 8229 8232
imp 8233 89
imp 8234 89
imp 371 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
= 372 1805
imp 8244 89
all 8245
imp 8246 89
+ 1810 112
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 6053
imp 8256 89
imp 8257 89
imp 371 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
+ 127 6624
= 525 8267
imp 8266 8268
imp 8243 8269
imp 8217 8270
= 1052 2395
imp 8272 89
all 8273
imp 8274 89
+ 2400 955
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
= 7 3106
imp 8284 89
all 8285
imp 8286 89
+ 3592 1
= 8288 240
imp 8289 89
all 8290
imp 8291 89
imp 8292 400
= 402 2622
imp 8294 89
all 8295
imp 8296 89
= 408 3978
s 6207
= 169 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 449
all 8304
all 8305
s 6215
* 8307 5
s 8308
= 453 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 240
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
imp 8322 89
imp 8306 8323
imp 8324 89
imp 8325 89
imp 424 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 562
imp 8335 89
imp 8336 89
imp 8298 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8297 8351
imp 8352 89
imp 8293 8353
imp 8354 89
imp 8355 6296
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 668
imp 8364 89
imp 8365 89
imp 336 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8287 8374
all 8375
imp 8376 89
imp 8283 8377
imp 8378 89
imp 8379 89
imp 371 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8287 6315
all 8389
imp 8390 89
imp 3766 8391
imp 8392 89
imp 8393 89
imp 371 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
= 7 1796
imp 8403 89
all 8404
imp 8405 89
imp 8406 6315
all 8407
imp 8408 89
imp 5913 8409
imp 8410 89
imp 8411 89
imp 371 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
= 608 7402
imp 8420 8421
imp 8402 8422
imp 8388 8423
all 8424
= 453 4158
imp 8426 89
all 8427
imp 8428 89
+ 4163 240
= 17 8430
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8429 8435
imp 8436 89
= 7 1071
imp 8438 89
all 8439
imp 8440 89
+ 3986 1
= 8442 240
imp 8443 89
all 8444
imp 8445 89
imp 8446 400
= 402 2771
imp 8448 89
all 8449
imp 8450 89
= 408 4291
s 6443
= 169 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 449
all 8458
all 8459
s 6451
* 8461 5
s 8462
= 453 8463
imp 8464 89
all 8465
imp 8466 89
* 1 8463
+ 8468 240
= 17 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8467 8474
imp 8475 89
imp 8476 89
imp 8460 8477
imp 8478 89
imp 8479 89
imp 424 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 562
imp 8489 89
imp 8490 89
imp 8452 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8451 8505
imp 8506 89
imp 8447 8507
imp 8508 89
* 5 4290
s 8510
+ 8511 1
= 8512 435
imp 8513 89
all 8514
imp 8515 89
+ 440 8510
= 127 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8516 8522
imp 8523 89
imp 307 8524
imp 588 8525
all 8526
all 8527
imp 8528 625
imp 8529 89
imp 8530 89
imp 424 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 638
imp 8540 89
imp 8541 89
imp 8509 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 668
imp 8551 89
imp 8552 89
imp 336 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8441 8561
all 8562
imp 8563 89
imp 8437 8564
imp 8565 89
imp 8566 89
imp 371 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 6499 8542
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 668
imp 8584 89
imp 8585 89
imp 336 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8441 8594
all 8595
imp 8596 89
imp 4171 8597
imp 8598 89
imp 8599 89
imp 371 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
= 7 721
imp 8609 89
all 8610
imp 8611 89
imp 8612 8594
all 8613
imp 8614 89
imp 6146 8615
imp 8616 89
imp 8617 89
imp 371 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 7648
imp 8608 8627
imp 8575 8628
all 8629
all 8630
spec 8631 240 2984
spec 8425 112 8632
spec 8271 5 8633
mp 8101 8634 2984
mp 8025 8635 2984
mp 5838 8636 2984
refl 6598
law 8638
subst 7995 240 6602 8637 8639
subst 6600 6603 6595 7993 8640
subst 6597 6598 6595 8641 2984
intro 8642
mp 5937 2984 2984
intro 8644
intro 8645
mp 5939 2984 8646
intro 8647
dne 8648
mp 5937 8643 8649
intro 8650
mp 5936 2984 2984
intro 8652
intro 8653
mp 5939 2984 8654
intro 8655
dne 8656
mp 5936 8651 8657
intro 8658
mp 5940 2984 2984
intro 8660
intro 8661
mp 5942 2984 8662
intro 8663
dne 8664
mp 5940 8659 8665
intro 8666
mp 5838 2984 2984
intro 8668
intro 8669
mp 5942 2984 8670
intro 8671
dne 8672
mp 5838 8667 8673
intro 8674
mp 5943 8675 2984
mp 6596 2984 8676
intro 8677
gen 8678
mp 5945 2984 8679
intro 8680
dne 8681
mp 6593 2984 8682
intro 8683
gen 8684
mp 5948 6590 8685
intro 8686
dne 8687
intro 8688
mp 4894 2984 2984
intro 8690
intro 8691
mp 4896 2984 8692
intro 8693
dne 8694
mp 4894 8689 8695
intro 8696
mp 4893 2984 2984
intro 8698
intro 8699
mp 4896 2984 8700
intro 8701
dne 8702
mp 4893 8697 8703
intro 8704
mp 4897 2984 2984
intro 8706
intro 8707
mp 4899 2984 8708
intro 8709
dne 8710
mp 4897 8705 8711
intro 8712
mp 4796 2984 2984
intro 8714
intro 8715
mp 4899 2984 8716
intro 8717
dne 8718
mp 4796 8713 8719
intro 8720
mp 4900 8721 2984
mp 5820 2984 8722
intro 8723
gen 8724
mp 4902 2984 8725
intro 8726
dne 8727
mp 5817 2984 8728
intro 8729
gen 8730
mp 4905 5814 8731
intro 8732
dne 8733
intro 8734
mp 3848 2984 2984
intro 8736
intro 8737
mp 3850 2984 8738
intro 8739
dne 8740
mp 3848 8735 8741
intro 8742
mp 3847 2984 2984
intro 8744
intro 8745
mp 3850 2984 8746
intro 8747
dne 8748
mp 3847 8743 8749
intro 8750
mp 3851 2984 2984
intro 8752
intro 8753
mp 3853 2984 8754
intro 8755
dne 8756
mp 3851 8751 8757
intro 8758
mp 3706 2984 2984
intro 8760
intro 8761
mp 3853 2984 8762
intro 8763
dne 8764
mp 3706 8759 8765
intro 8766
mp 3854 8767 2984
mp 4681 2984 8768
intro 8769
gen 8770
mp 3856 2984 8771
intro 8772
dne 8773
mp 4678 2984 8774
intro 8775
gen 8776
mp 3859 4675 8777
intro 8778
dne 8779
intro 8780
intro 8781
intro 8782
gen 8783
gen 8784
gen 8785
intro 8786
gen 8787
mp 3083 3554 8788
intro 8789
gen 8790
gen 8791
mp 2758 2991 8792
intro 8793
+ 3946 1
= 8795 609
imp 8796 89
all 8797
imp 8798 89
imp 8799 400
= 1784 1870
imp 8801 89
all 8802
imp 8803 89
+ 1051 112
= 8805 903
imp 8437 89
imp 4156 8807
imp 8808 89
imp 8809 89
imp 424 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 5354 449
all 8819
all 8820
= 239 5359
imp 8822 89
all 8823
imp 8824 89
+ 5364 127
= 17 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8825 8831
imp 8832 89
imp 8833 89
imp 8821 8834
imp 8835 89
imp 8836 89
imp 424 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 559
imp 8846 89
imp 8847 89
imp 8818 8848
imp 8849 89
imp 8850 89
imp 8806 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8804 8865
imp 8866 89
imp 8800 8867
imp 8868 89
= 169 394
imp 8870 89
all 8871
imp 8872 89
* 5 902
s 8874
+ 8875 1
= 8876 435
imp 8877 89
all 8878
imp 8879 89
+ 440 8874
= 127 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8880 8886
imp 8887 89
imp 307 8888
imp 8873 8889
all 8890
all 8891
= 372 3948
imp 8893 89
all 8894
imp 8895 89
+ 3953 112
= 17 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8896 8902
imp 8903 89
imp 8904 89
imp 8892 8905
imp 8906 89
imp 8907 89
imp 424 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 7145
imp 8917 89
imp 8918 89
imp 8869 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
= 4108 609
imp 8928 89
all 8929
imp 8930 89
imp 8931 400
= 1784 584
imp 8933 89
all 8934
imp 8935 89
= 8805 902
imp 6128 449
all 8938
all 8939
= 453 6133
imp 8941 89
all 8942
imp 8943 89
+ 6138 240
= 17 8945
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 8944 8950
imp 8951 89
imp 8952 89
imp 8940 8953
imp 8954 89
imp 8955 89
imp 424 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 8848
imp 8965 89
imp 8966 89
imp 8937 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8936 8981
imp 8982 89
imp 8932 8983
imp 8984 89
imp 8916 2515
imp 8986 89
imp 8987 89
imp 8985 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
= 4108 608
imp 8997 89
all 8998
imp 8999 89
imp 9000 400
+ 608 1
= 9002 584
imp 9003 89
all 9004
imp 9005 89
+ 955 112
= 9007 902
imp 5994 89
imp 1803 9009
imp 9010 89
imp 9011 89
imp 424 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 559
imp 9021 89
imp 9022 89
imp 8964 9023
imp 9024 89
imp 9025 89
imp 9008 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9006 9040
imp 9041 89
imp 9001 9042
imp 9043 89
imp 1866 8889
all 9045
all 9046
= 372 1872
imp 9048 89
all 9049
imp 9050 89
+ 1877 112
= 17 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
imp 9059 89
imp 9047 9060
imp 9061 89
imp 9062 89
imp 424 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 638
imp 9072 89
imp 9073 89
imp 9044 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
* 240 1
+ 17 9083
= 112 9084
imp 9082 9085
imp 8996 9086
imp 8927 9087
imp 3836 7002
imp 9089 89
imp 9090 89
imp 3802 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
= 1052 846
imp 9100 89
all 9101
imp 9102 89
imp 9103 400
= 847 955
imp 9105 89
all 9106
imp 9107 89
= 3718 483
imp 1098 3781
imp 9110 89
imp 9111 89
imp 9109 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9108 9126
imp 9127 89
imp 9104 9128
imp 9129 89
imp 3836 2559
imp 9131 89
imp 9132 89
imp 9130 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
= 1052 407
imp 9142 89
all 9143
imp 9144 89
imp 9145 400
+ 407 1
= 9147 955
imp 9148 89
all 9149
imp 9150 89
+ 393 112
= 9152 483
= 239 869
imp 9154 89
all 9155
imp 9156 89
+ 874 127
= 17 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9157 9163
imp 9164 89
imp 9165 89
imp 866 9166
imp 9167 89
imp 9168 89
imp 424 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 559
imp 9178 89
imp 9179 89
imp 1098 9180
imp 9181 89
imp 9182 89
imp 9153 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9151 9197
imp 9198 89
imp 9146 9199
imp 9200 89
imp 1991 1135
all 9202
all 9203
= 372 1996
imp 9205 89
all 9206
imp 9207 89
+ 2001 112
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
imp 424 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 638
imp 9229 89
imp 9230 89
imp 9201 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
* 525 1
+ 5 9240
= 127 9241
imp 9239 9242
imp 9141 9243
imp 9099 9244
all 9245
imp 4241 2515
imp 9247 89
imp 9248 89
imp 4207 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
= 395 1870
imp 9258 89
all 9259
imp 9260 89
imp 9261 400
= 4108 393
imp 9263 89
all 9264
imp 9265 89
= 4113 409
imp 482 4186
imp 9268 89
imp 9269 89
imp 9267 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9266 9284
imp 9285 89
imp 9262 9286
imp 9287 89
imp 4241 2559
imp 9289 89
imp 9290 89
imp 9288 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
= 395 584
imp 9300 89
all 9301
imp 9302 89
imp 9303 400
+ 584 1
= 9305 393
imp 9306 89
all 9307
imp 9308 89
+ 902 112
= 9310 409
= 239 6133
imp 9312 89
all 9313
imp 9314 89
+ 6138 127
= 17 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9315 9321
imp 9322 89
imp 9323 89
imp 8940 9324
imp 9325 89
imp 9326 89
imp 424 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 559
imp 9336 89
imp 9337 89
imp 482 9338
imp 9339 89
imp 9340 89
imp 9311 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9309 9355
imp 9356 89
imp 9304 9357
imp 9358 89
imp 487 604
all 9360
all 9361
= 372 492
imp 9363 89
all 9364
imp 9365 89
+ 497 112
= 17 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9366 9372
imp 9373 89
imp 9374 89
imp 9362 9375
imp 9376 89
imp 9377 89
imp 424 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 638
imp 9387 89
imp 9388 89
imp 9359 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
* 608 1
+ 5 9398
= 17 9399
imp 9397 9400
imp 9299 9401
imp 9257 9402
all 9403
all 9404
= 3096 526
imp 9406 89
all 9407
imp 9408 89
imp 9409 400
= 2379 903
imp 9411 89
all 9412
imp 9413 89
= 2384 3106
imp 3143 2458
imp 9416 89
imp 9417 89
imp 9415 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9414 9432
imp 9433 89
imp 9410 9434
imp 9435 89
imp 2483 3180
all 9437
all 9438
imp 9439 2502
imp 9440 89
imp 9441 89
imp 424 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 2515
imp 9451 89
imp 9452 89
imp 9436 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
= 3243 526
imp 9462 89
all 9463
imp 9464 89
imp 9465 400
= 2379 902
imp 9467 89
all 9468
imp 9469 89
= 2384 1796
imp 3287 2458
imp 9472 89
imp 9473 89
imp 9471 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9470 9488
imp 9489 89
imp 9466 9490
imp 9491 89
imp 9450 2559
imp 9493 89
imp 9494 89
imp 9492 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
= 3243 525
imp 9504 89
all 9505
imp 9506 89
imp 9507 400
= 853 902
imp 9509 89
all 9510
imp 9511 89
= 858 1796
imp 3287 933
imp 9514 89
imp 9515 89
imp 9513 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9512 9530
imp 9531 89
imp 9508 9532
imp 9533 89
imp 9534 4461
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
* 407 1
+ 5 9543
= 17 9544
imp 9542 9545
imp 9503 9546
imp 9461 9547
all 9548
all 9549
all 9550
= 2611 526
imp 9552 89
all 9553
imp 9554 89
imp 9555 400
= 2379 710
imp 9557 89
all 9558
imp 9559 89
= 2384 1071
imp 2657 2458
imp 9562 89
imp 9563 89
imp 9561 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9560 9578
imp 9579 89
imp 9556 9580
imp 9581 89
imp 9582 2518
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
= 711 526
imp 9591 89
all 9592
imp 9593 89
imp 9594 400
= 2379 483
imp 9596 89
all 9597
imp 9598 89
= 2384 721
imp 758 2458
imp 9601 89
imp 9602 89
imp 9600 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9599 9617
imp 9618 89
imp 9595 9619
imp 9620 89
imp 9621 2562
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
= 711 525
imp 9630 89
all 9631
imp 9632 89
imp 9633 400
= 853 483
imp 9635 89
all 9636
imp 9637 89
= 858 721
imp 758 933
imp 9640 89
imp 9641 89
imp 9639 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9638 9656
imp 9657 89
imp 9634 9658
imp 9659 89
imp 9660 1008
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 2573
imp 9629 9669
imp 9590 9670
all 9671
all 9672
all 9673
all 9674
spec 2581 240 2984
spec 9675 127 9676
spec 9551 112 9677
spec 9405 17 9678
spec 9246 5 9679
spec 9088 1 9680
intro 9681
gen 9682
gen 9683
gen 9684
gen 9685
gen 9686
gen 9687
mp 2589 8794 9688
intro 9689
imp 2155 3344
imp 9691 89
imp 9692 89
imp 371 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
= 1784 0
imp 9702 89
all 9703
imp 9704 89
imp 9705 400
= 2 608
imp 9707 89
all 9708
imp 9709 89
= 2115 955
imp 1830 2268
imp 9712 89
imp 9713 89
imp 9711 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9710 9728
imp 9729 89
imp 9706 9730
imp 9731 89
s 6645
+ 9733 1
= 9734 435
imp 9735 89
all 9736
imp 9737 89
+ 440 6645
= 127 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
imp 307 9746
imp 1197 9747
all 9748
all 9749
imp 9750 1680
imp 9751 89
imp 9752 89
imp 424 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 638
imp 9762 89
imp 9763 89
imp 9732 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 1018
imp 9773 89
imp 9774 89
imp 9701 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 2353 679
all 9783
imp 9784 89
imp 2349 9785
imp 9786 89
imp 9787 89
imp 371 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 2155 3379
imp 9797 89
imp 9798 89
imp 371 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
= 847 0
imp 9808 89
all 9809
imp 9810 89
imp 9811 400
= 2 407
imp 9813 89
all 9814
imp 9815 89
= 2115 393
imp 894 2268
imp 9818 89
imp 9819 89
imp 9817 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9816 9834
imp 9835 89
imp 9812 9836
imp 9837 89
imp 1197 975
all 9839
all 9840
imp 9841 1680
imp 9842 89
imp 9843 89
imp 424 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 638
imp 9853 89
imp 9854 89
imp 9838 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 1018
imp 9864 89
imp 9865 89
imp 9807 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9796 9874
imp 392 3327
all 9876
imp 9877 89
imp 388 9878
imp 9879 89
imp 9880 89
imp 371 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 2928 3912
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 668
imp 9898 89
imp 9899 89
imp 336 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 709 9908
all 9909
imp 9910 89
imp 705 9911
imp 9912 89
imp 9913 89
imp 371 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
= 4108 525
imp 9923 89
all 9924
imp 9925 89
imp 9926 400
= 853 584
imp 9928 89
all 9929
imp 9930 89
= 858 902
imp 8964 933
imp 9933 89
imp 9934 89
imp 9932 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9931 9949
imp 9950 89
imp 9927 9951
imp 9952 89
imp 959 8889
all 9954
all 9955
imp 9956 994
imp 9957 89
imp 9958 89
imp 424 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 638
imp 9968 89
imp 9969 89
imp 9953 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 1018
imp 9979 89
imp 9980 89
imp 9922 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9889 9989
all 9990
imp 779 641
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 668
imp 10000 89
imp 10001 89
imp 336 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 392 10010
all 10011
imp 10012 89
imp 388 10013
imp 10014 89
imp 10015 89
imp 371 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 4991 812
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 668
imp 10033 89
imp 10034 89
imp 336 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 709 10043
all 10044
imp 10045 89
imp 705 10046
imp 10047 89
imp 10048 89
imp 371 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
= 1052 525
imp 10058 89
all 10059
imp 10060 89
imp 10061 400
= 853 955
imp 10063 89
all 10064
imp 10065 89
= 858 483
imp 1098 933
imp 10068 89
imp 10069 89
imp 10067 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10066 10084
imp 10085 89
imp 10062 10086
imp 10087 89
imp 10088 1008
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 1018
imp 10097 89
imp 10098 89
imp 10057 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10024 10107
all 10108
all 10109
spec 1033 17 2984
spec 10110 5 10111
spec 9991 0 10112
spec 9875 1 10113
mp 2367 10114 2984
= 5 51
= 17 51
= 18 1
+ 0 5
= 10119 1
+ 0 51
spec 3 51 2984
= 10119 2
imp 9863 1692
= 4108 0
imp 10125 89
all 10126
imp 10127 89
imp 10128 400
= 2 584
imp 10130 89
all 10131
imp 10132 89
= 2115 902
imp 8964 2268
imp 10135 89
imp 10136 89
imp 10134 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10133 10151
imp 10152 89
imp 10129 10153
imp 10154 89
imp 10155 2322
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 1692
all 10164
spec 2333 127 2984
spec 10165 112 10166
spec 10124 1 10167
mp 9772 10168 2984
refl 2
law 10170
subst 10123 1 51 10169 10171
subst 10120 10121 51 10122 10172
= 18 13
spec 3391 5 3428
mp 9701 10175 2984
refl 8
law 10177
subst 10174 5 0 10176 10178
subst 10118 2 51 10173 10179
subst 3365 8 51 10180 2984
intro 10181
mp 1017 2984 2984
intro 10183
intro 10184
mp 9773 2984 10185
intro 10186
dne 10187
mp 1017 10182 10188
intro 10189
mp 9772 2984 2984
intro 10191
intro 10192
mp 9773 2984 10193
intro 10194
dne 10195
mp 9772 10190 10196
intro 10197
mp 9774 2984 2984
intro 10199
intro 10200
mp 9776 2984 10201
intro 10202
dne 10203
mp 9774 10198 10204
intro 10205
mp 9701 2984 2984
intro 10207
intro 10208
mp 9776 2984 10209
intro 10210
dne 10211
mp 9701 10206 10212
intro 10213
mp 9777 10214 2984
mp 10117 2984 10215
intro 10216
gen 10217
mp 9779 2984 10218
intro 10219
dne 10220
mp 10116 2984 10221
intro 10222
gen 10223
mp 9782 10115 10224
intro 10225
dne 10226
intro 10227
gen 10228
gen 10229
gen 10230
mp 2371 9690 10231
intro 10232
= 69 1
= 357 1
* 51 51
spec 56 51 2984
= 357 55
* 5 584
s 10239
+ 10240 1
= 10241 435
imp 10242 89
all 10243
imp 10244 89
+ 440 10239
= 127 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10245 10251
imp 10252 89
imp 307 10253
imp 1197 10254
all 10255
all 10256
imp 10257 1680
imp 10258 89
imp 10259 89
imp 424 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 1692
spec 2230 112 2984
spec 10269 1 10270
mp 2319 10271 2984
refl 55
law 10273
subst 10238 1 51 10272 10274
subst 10235 10236 51 10237 10275
= 69 64
imp 2235 2113
imp 2265 2176
imp 10279 89
imp 10280 89
imp 2241 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 2240 10295
imp 10296 89
imp 10278 10297
imp 10298 89
= 2379 0
imp 10300 89
all 10301
imp 10302 89
= 17 0
imp 10303 10304
= 2 525
imp 10306 89
all 10307
imp 10308 89
= 2115 584
= 453 905
imp 10311 89
all 10312
imp 10313 89
+ 910 240
= 17 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10314 10320
imp 10321 89
imp 10322 89
imp 901 10323
imp 10324 89
imp 10325 89
imp 424 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
* 59 525
= 10335 17
imp 10336 89
imp 553 10337
imp 10338 89
imp 10339 89
imp 2167 10340
imp 10341 89
imp 10342 89
imp 10334 10343
imp 10344 89
imp 10345 89
imp 10310 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10309 10360
imp 10361 89
imp 10305 10362
imp 10363 89
imp 10303 191
imp 2167 1947
imp 10366 89
imp 10367 89
imp 10334 10368
imp 10369 89
imp 10370 89
imp 10310 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10309 10385
imp 10386 89
imp 10365 10387
imp 10388 89
= 17 1
imp 10389 10390
imp 10364 10391
imp 9705 191
imp 1830 10368
imp 10394 89
imp 10395 89
imp 9711 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 9710 10410
imp 10411 89
imp 10393 10412
imp 10413 89
imp 10414 104
imp 9732 10415
all 10416
= 847 112
imp 10418 89
all 10419
imp 10420 89
imp 10421 400
= 113 407
imp 10423 89
all 10424
imp 10425 89
= 1986 393
imp 894 2048
imp 10428 89
imp 10429 89
imp 10427 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10426 10444
imp 10445 89
imp 10422 10446
imp 10447 89
imp 10421 191
imp 894 2073
imp 10450 89
imp 10451 89
imp 10427 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10426 10466
imp 10467 89
imp 10449 10468
imp 10469 89
imp 10470 104
imp 10448 10471
all 10472
all 10473
spec 2099 127 2984
spec 10474 0 10475
spec 10417 5 10476
spec 10392 51 10477
mp 2289 10478 2984
spec 2197 127 2984
mp 10299 10479 10480
refl 59
law 10482
subst 10277 5 51 10481 10483
subst 10234 55 51 10276 10484
subst 3365 59 51 10485 2984
intro 10486
mp 637 2984 2984
intro 10488
intro 10489
mp 2320 2984 10490
intro 10491
dne 10492
mp 637 10487 10493
intro 10494
mp 2319 2984 2984
intro 10496
intro 10497
mp 2320 2984 10498
intro 10499
dne 10500
mp 2319 10495 10501
intro 10502
mp 2321 2984 2984
intro 10504
intro 10505
mp 2323 2984 10506
intro 10507
dne 10508
mp 2321 10503 10509
intro 10510
mp 2289 2984 2984
intro 10512
intro 10513
mp 2323 2984 10514
intro 10515
dne 10516
mp 2289 10511 10517
intro 10518
mp 2324 10519 2984
mp 10117 2984 10520
intro 10521
gen 10522
mp 2326 2984 10523
intro 10524
dne 10525
mp 10116 2984 10526
intro 10527
gen 10528
mp 2329 2984 10529
intro 10530
dne 10531
intro 10532
gen 10533
gen 10534
gen 10535
mp 2334 10233 10536
intro 10537
* 51 17
s 10539
= 239 10540
imp 10541 89
all 10542
imp 10543 89
* 1 10540
+ 10545 127
= 112 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10544 10551
imp 10552 89
= 7 10540
imp 10554 89
all 10555
imp 10556 89
+ 10545 5
= 112 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
imp 10565 3365
imp 10553 10566
* 51 112
s 10568
= 169 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 17
= 127 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
= 7 10569
imp 10583 89
all 10584
imp 10585 89
+ 10574 5
= 127 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10586 10592
imp 10593 89
imp 10594 104
imp 10582 10595
all 10596
= 525 329
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 327 10602
imp 10603 89
= 525 341
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 340 10609
imp 10610 89
imp 10611 104
imp 10604 10612
all 10613
all 10614
all 10615
spec 354 5 2984
spec 10616 1 10617
spec 352 0 10618
spec 10597 17 10619
spec 10567 51 10620
mp 1046 10621 2984
mp 424 10622 2984
intro 10623
mp 1046 2984 2984
intro 10625
intro 10626
mp 2218 2984 10627
intro 10628
dne 10629
mp 1046 10624 10630
intro 10631
mp 2217 2984 2984
intro 10633
intro 10634
mp 2218 2984 10635
intro 10636
dne 10637
mp 2217 10632 10638
intro 10639
mp 2219 2984 2984
intro 10641
intro 10642
mp 2221 2984 10643
intro 10644
dne 10645
mp 2219 10640 10646
intro 10647
mp 424 2984 2984
intro 10649
intro 10650
mp 2221 2984 10651
intro 10652
dne 10653
mp 424 10648 10654
intro 10655
mp 2222 10656 2984
mp 10117 2984 10657
intro 10658
gen 10659
mp 2224 2984 10660
intro 10661
dne 10662
mp 10116 2984 10663
intro 10664
gen 10665
mp 2227 2984 10666
intro 10667
dne 10668
intro 10669
gen 10670
gen 10671
mp 2231 10538 10672
intro 10673
spec 1678 1 2984
imp 1197 2113
= 2 17
imp 10677 89
all 10678
imp 10679 89
= 2115 240
= 453 980
imp 10682 89
all 10683
imp 10684 89
+ 985 240
= 17 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 10685 10691
imp 10692 89
imp 10693 89
imp 1900 10694
imp 10695 89
imp 10696 89
imp 424 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 2176
imp 10706 89
imp 10707 89
imp 10681 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10680 10722
imp 10723 89
imp 10676 10724
imp 10725 89
* 55 51
= 10727 1
= 10119 5
+ 0 17
= 10730 17
= 10727 5
= 372 0
imp 10733 89
all 10734
imp 10735 89
imp 10736 2113
= 2 112
imp 10738 89
all 10739
imp 10740 89
= 2115 525
imp 1897 2176
imp 10743 89
imp 10744 89
imp 10742 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10741 10759
imp 10760 89
imp 10737 10761
imp 10762 89
imp 10732 10763
imp 1740 10764
imp 1212 10765
imp 1778 10766
imp 10731 10767
= 2115 112
= 453 528
imp 10770 89
all 10771
imp 10772 89
+ 533 240
= 17 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
imp 10781 89
imp 524 10782
imp 10783 89
imp 10784 89
imp 424 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
= 239 0
imp 10794 89
all 10795
imp 10796 89
imp 10797 2113
= 2 127
imp 10799 89
all 10800
imp 10801 89
= 2115 608
imp 2021 2176
imp 10804 89
imp 10805 89
imp 10803 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10802 10820
imp 10821 89
imp 10798 10822
imp 10823 89
imp 2169 10824
imp 553 10825
imp 2167 10826
imp 10793 10827
imp 10769 10828
all 10829
+ 0 127
= 10831 127
imp 2119 625
imp 10833 89
imp 10834 89
imp 424 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 2169 10299
imp 10843 10844
imp 2167 10845
imp 2143 10846
imp 10832 10847
all 10848
all 10849
imp 10303 2113
imp 10334 2176
imp 10852 89
imp 10853 89
imp 10310 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10309 10868
imp 10869 89
imp 10851 10870
imp 10871 89
imp 2169 10872
imp 553 10873
imp 2167 10874
imp 10705 10875
imp 10681 10876
all 10877
all 10878
all 10879
imp 9705 1789
imp 2167 1836
imp 10882 89
imp 10883 89
imp 1830 10884
imp 10885 89
imp 10886 89
imp 9711 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 9710 10901
imp 10902 89
imp 10881 10903
imp 10904 89
imp 1926 10905
imp 553 10906
imp 2167 10907
imp 1897 10908
imp 10742 10909
all 10910
all 10911
all 10912
all 10913
= 1861 608
imp 851 1789
imp 894 1839
imp 10917 89
imp 10918 89
imp 859 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 857 10933
imp 10934 89
imp 10916 10935
imp 10936 89
imp 1926 10937
imp 553 10938
imp 1924 10939
imp 2021 10940
imp 10915 10941
all 10942
all 10943
all 10944
all 10945
all 10946
spec 2111 5 2984
spec 10947 0 10948
spec 10914 51 10949
spec 10880 5 10950
spec 10850 1 10951
spec 10830 51 10952
spec 10768 1 10953
spec 3 5 2984
mp 10729 10954 10955
mp 1638 10956 2984
mp 1212 10957 2984
mp 1638 10958 2984
* 357 51
= 10960 1
spec 53 1 2984
= 10960 52
spec 56 1 2984
refl 10727
law 10965
subst 10963 55 1 10964 10966
subst 10961 52 1 10962 10967
mp 10728 10959 10968
mp 10726 2984 10969
intro 10970
gen 10971
mp 1677 10675 10972
intro 10973
dne 10974
gen 10975
mp 2198 10674 10976
intro 10977
= 1784 608
imp 10979 89
all 10980
imp 10981 89
spec 181 525 2984
= 847 608
imp 10984 89
all 10985
imp 10986 89
= 9002 5
imp 10988 89
all 10989
imp 10990 89
= 847 5
imp 10992 89
all 10993
imp 10994 89
imp 10991 10995
imp 10987 10996
= 4108 17
imp 10998 89
all 10999
imp 11000 89
= 4108 5
imp 11002 89
all 11003
imp 11004 89
imp 108 11005
imp 11001 11006
all 11007
spec 125 526 2984
spec 11008 240 11009
spec 10997 525 11010
mp 1788 11011 2984
spec 1792 112 2984
mp 1862 11013 2984
intro 11014
mp 1794 11012 11015
mp 10982 10983 11016
intro 11017
dne 11018
intro 11019
mp 1790 2984 11020
+ 407 525
= 11022 584
imp 1869 9060
imp 11024 89
imp 11025 89
imp 424 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
* 59 608
= 11035 17
imp 11036 89
imp 11034 11037
imp 11038 89
imp 11039 89
imp 517 11040
imp 11041 89
imp 11042 89
imp 10334 11043
imp 11044 89
imp 11045 89
imp 11023 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
spec 1854 112 2984
+ 608 240
= 11059 407
= 1784 492
imp 11061 89
all 11062
imp 11063 89
+ 497 608
= 17 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11064 11070
imp 11071 89
imp 11072 89
imp 490 11073
imp 11074 89
imp 11075 89
imp 424 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
= 239 1996
imp 11085 89
all 11086
imp 11087 89
+ 2001 127
= 17 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
imp 11096 89
imp 1994 11097
imp 11098 89
imp 11099 89
imp 424 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 1900 994
imp 11109 89
imp 11110 89
imp 424 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
= 10335 127
imp 11120 89
imp 11119 11121
imp 11122 89
imp 11123 89
imp 11108 11124
imp 11125 89
imp 11126 89
imp 11084 11127
imp 11128 89
imp 11129 89
imp 11060 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
spec 11055 17 2984
+ 525 127
= 11140 608
= 2379 1996
imp 11142 89
all 11143
imp 11144 89
+ 2001 525
= 17 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11145 11151
imp 11152 89
imp 11153 89
imp 1994 11154
imp 11155 89
imp 11156 89
imp 424 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
* 70 240
= 11166 112
imp 11167 89
imp 10843 11168
imp 11169 89
imp 11170 89
imp 1897 11171
imp 11172 89
imp 11173 89
imp 11165 11174
imp 11175 89
imp 11176 89
imp 11141 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
spec 11136 5 2984
spec 11180 1 2984
mp 1862 2984 2984
mp 1897 2984 2984
mp 1924 2984 2984
mp 553 2984 2984
mp 1926 11188 2984
intro 11189
mp 1946 11187 11190
intro 11191
mp 1949 11186 11192
intro 11193
mp 1952 11185 11194
intro 11195
mp 1955 11184 11196
intro 11197
mp 11182 11183 11198
intro 11199
mp 11138 11139 11200
intro 11201
mp 11057 11058 11202
intro 11203
intro 11204
mp 1857 11021 11205
intro 11206
intro 11207
intro 11208
intro 11209
intro 11210
intro 11211
gen 11212
gen 11213
gen 11214
gen 11215
gen 11216
gen 11217
gen 11218
mp 2112 10978 11219
intro 11220
imp 1980 89
= 453 5
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
= 8 240
imp 11228 89
all 11229
imp 11230 89
imp 11227 11231
spec 1192 112 2984
spec 11232 17 11233
mp 11222 11234 2984
imp 11119 89
all 11236
spec 1678 127 2984
= 112 17
= 127 112
imp 553 89
all 11241
spec 1678 17 2984
= 240 127
= 69 193
imp 11245 89
all 11246
= 59 0
imp 11248 89
spec 198 59 2984
= 0 59
= 0 1
imp 11252 89
imp 1225 11253
spec 189 0 2984
spec 11254 59 11255
= 356 148
imp 11257 89
all 11258
imp 11259 89
imp 1225 11260
imp 1438 11261
spec 1232 5 2984
spec 11262 1 11263
imp 1994 9217
imp 11265 89
imp 11266 89
imp 424 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 1225
spec 1753 525 2984
spec 11276 5 11277
mp 2045 11278 2984
mp 1221 11264 11279
imp 10843 1225
spec 1753 112 2984
spec 11281 1 11282
mp 553 11283 2984
mp 1225 11280 11284
mp 1229 11256 11285
= 1 69
subst 11287 59 0 2984 10483
mp 11251 11286 11288
intro 11289
mp 11249 11250 11290
= 525 240
* 525 193
* 240 193
= 11293 11294
* 608 193
= 11296 11293
= 608 525
imp 11297 11298
* 407 193
= 11300 221
= 407 5
imp 11301 11302
all 11303
spec 229 525 2984
spec 11304 240 11305
spec 11299 1 11306
= 9398 9240
* 608 1313
= 11309 1
* 69 525
* 240 69
* 1313 608
= 11313 1
= 127 1
* 69 240
* 1313 525
= 11317 1
* 17 240
* 5 11319
* 525 1313
= 1 11321
= 11321 1
* 5 17
* 240 11324
* 17 112
* 525 11326
= 11327 1
* 240 17
* 5 11329
* 525 112
* 17 11331
= 11332 70
* 1 525
= 9240 11334
spec 66 240 2984
spec 11335 17 11336
refl 11330
law 11338
subst 11333 11329 11319 11337 11339
* 5 240
* 11341 17
* 17 525
* 11343 1
* 17 9240
= 11344 11345
* 148 1
* 112 59
= 11347 11348
all 11349
spec 86 5 2984
spec 11350 240 11351
spec 11346 17 11352
* 4676 17
* 4679 112
* 1 112
= 11355 11356
spec 11335 5 11336
refl 11354
law 11359
subst 11357 4676 11341 11358 11360
= 1 11355
* 4679 1
* 525 70
= 11363 11364
* 608 5
* 11366 1
* 608 59
= 11367 11368
all 11369
spec 86 240 2984
spec 11370 5 11371
spec 11365 17 11372
subst 11362 11354 11325 11373 11360
subst 11328 11354 11342 11361 11374
subst 11328 11342 11330 11353 11375
subst 11328 11330 11320 11340 11376
= 11321 9240
= 1234 11356
spec 66 17 2984
spec 11379 5 11380
refl 11312
law 11382
subst 11378 69 11324 11381 11383
subst 11323 11325 11320 11377 11384
subst 11322 11312 11320 11385 11383
* 11324 240
* 11326 1
* 17 1234
= 11388 11389
spec 11350 17 11351
spec 11390 240 11391
= 11317 11334
refl 11316
law 11394
subst 11393 69 11324 11381 11395
subst 11318 11387 11320 11392 11396
subst 11318 11320 11312 11386 11397
= 1 11317
= 239 611
imp 11400 89
all 11401
imp 11402 89
+ 616 127
= 17 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11403 11409
imp 11410 89
imp 11411 89
imp 2119 11412
imp 11413 89
imp 11414 89
imp 424 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
= 2379 492
imp 11424 89
all 11425
imp 11426 89
+ 497 525
= 17 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 89
imp 490 11436
imp 11437 89
imp 11438 89
imp 424 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
+ 608 127
= 11448 407
= 4108 407
imp 11450 89
all 11451
imp 11452 89
= 240 0
imp 11453 11454
= 9147 584
imp 11456 89
all 11457
imp 11458 89
= 9152 902
* 59 584
= 11461 17
imp 11462 89
imp 553 11463
imp 11464 89
imp 11465 89
imp 9177 11466
imp 11467 89
imp 11468 89
imp 8964 11469
imp 11470 89
imp 11471 89
imp 11460 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11459 11486
imp 11487 89
imp 11455 11488
imp 11489 89
= 1052 584
imp 11491 89
all 11492
imp 11493 89
= 525 0
imp 11494 11495
= 9305 955
imp 11497 89
all 11498
imp 11499 89
= 9310 483
* 59 955
= 11502 17
imp 11503 89
imp 553 11504
imp 11505 89
imp 11506 89
imp 9335 11507
imp 11508 89
imp 11509 89
imp 1098 11510
imp 11511 89
imp 11512 89
imp 11501 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11500 11527
imp 11528 89
imp 11496 11529
imp 11530 89
+ 407 240
= 11532 584
= 1784 905
imp 11534 89
all 11535
imp 11536 89
+ 910 608
= 17 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11537 11543
imp 11544 89
imp 11545 89
imp 901 11546
imp 11547 89
imp 11548 89
imp 424 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
* 1234 525
= 11558 127
imp 11119 11559
imp 11447 11560
imp 11557 11561
imp 11533 11562
imp 11531 11563
= 395 955
imp 11565 89
all 11566
imp 11567 89
= 608 0
imp 11568 11569
+ 955 1
= 11571 393
imp 11572 89
all 11573
imp 11574 89
+ 483 112
= 11576 409
= 239 1073
imp 11578 89
all 11579
imp 11580 89
+ 1078 127
= 17 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11589 89
imp 1070 11590
imp 11591 89
imp 11592 89
imp 424 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
* 59 393
= 11602 17
imp 11603 89
imp 553 11604
imp 11605 89
imp 11606 89
imp 11601 11607
imp 11608 89
imp 11609 89
imp 482 11610
imp 11611 89
imp 11612 89
imp 11577 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11575 11627
imp 11628 89
imp 11570 11629
imp 11630 89
+ 584 525
= 11632 955
= 847 1805
imp 11634 89
all 11635
imp 11636 89
+ 1810 407
= 17 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11637 11643
imp 11644 89
imp 11645 89
imp 1803 11646
imp 11647 89
imp 11648 89
imp 424 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
= 11035 240
imp 11034 11658
imp 930 11659
imp 11657 11660
imp 11633 11661
imp 11631 11662
all 11663
= 3243 393
imp 11665 89
all 11666
imp 11667 89
= 407 0
imp 11668 11669
+ 393 1
= 11671 902
imp 11672 89
all 11673
imp 11674 89
+ 409 112
= 11676 1796
= 239 457
imp 11678 89
all 11679
imp 11680 89
+ 462 127
= 17 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11681 11687
imp 11688 89
imp 11689 89
imp 452 11690
imp 11691 89
imp 11692 89
imp 424 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
* 59 902
= 11702 17
imp 11703 89
imp 553 11704
imp 11705 89
imp 11706 89
imp 11701 11707
imp 11708 89
imp 11709 89
imp 3287 11710
imp 11711 89
imp 11712 89
imp 11677 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11675 11727
imp 11728 89
imp 11670 11729
imp 11730 89
+ 955 608
= 11732 393
imp 11275 1832
imp 9020 11734
imp 894 11735
imp 11733 11736
imp 11731 11737
all 11738
all 11739
= 711 902
imp 11741 89
all 11742
imp 11743 89
= 584 0
imp 11744 11745
= 5844 483
imp 11747 89
all 11748
imp 11749 89
= 5849 721
* 59 483
= 11752 17
imp 11753 89
imp 553 11754
imp 11755 89
imp 11756 89
imp 5874 11757
imp 11758 89
imp 11759 89
imp 758 11760
imp 11761 89
imp 11762 89
imp 11751 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11750 11777
imp 11778 89
imp 11746 11779
imp 11780 89
imp 553 11462
imp 9177 11782
imp 8964 11783
imp 11460 11784
imp 11781 11785
all 11786
all 11787
all 11788
= 2863 483
imp 11790 89
all 11791
imp 11792 89
imp 11793 1789
= 6070 409
imp 11795 89
all 11796
imp 11797 89
= 6075 454
imp 6100 1836
imp 11800 89
imp 11801 89
imp 2907 11802
imp 11803 89
imp 11804 89
imp 11799 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11798 11819
imp 11820 89
imp 11794 11821
imp 11822 89
imp 9335 1927
imp 1098 11824
imp 11501 11825
imp 11823 11826
all 11827
all 11828
all 11829
all 11830
imp 5760 1789
imp 4970 1839
imp 11833 89
imp 11834 89
imp 5766 11835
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
imp 11846 89
all 11847
imp 11848 89
imp 5765 11849
imp 11850 89
imp 11832 11851
imp 11852 89
= 1861 409
imp 482 1928
imp 11854 11855
imp 11853 11856
all 11857
all 11858
all 11859
all 11860
all 11861
spec 1937 407 2984
spec 11862 608 11863
spec 11831 240 11864
spec 11789 127 11865
spec 11740 112 11866
spec 11664 17 11867
spec 11564 5 11868
mp 11490 11869 2984
mp 11449 11870 2984
mp 11447 11871 2984
mp 2021 11872 2984
mp 11423 11873 2984
subst 11399 11316 112 11874 11395
subst 11315 11316 11312 11398 11875
imp 11453 11495
imp 9177 11507
imp 11878 89
imp 11879 89
imp 8964 11880
imp 11881 89
imp 11882 89
imp 11460 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11459 11897
imp 11898 89
imp 11877 11899
imp 11900 89
imp 11494 11569
imp 9335 11607
imp 11903 89
imp 11904 89
imp 1098 11905
imp 11906 89
imp 11907 89
imp 11501 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11500 11922
imp 11923 89
imp 11902 11924
imp 11925 89
* 1234 608
= 11927 127
imp 11119 11928
imp 11447 11929
imp 11557 11930
imp 11533 11931
imp 11926 11932
imp 11568 11669
imp 11601 11707
imp 11935 89
imp 11936 89
imp 482 11937
imp 11938 89
imp 11939 89
imp 11577 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11575 11954
imp 11955 89
imp 11934 11956
imp 11957 89
= 1831 240
imp 11034 11959
imp 930 11960
imp 11657 11961
imp 11633 11962
imp 11958 11963
all 11964
imp 11668 11745
imp 11701 11757
imp 11967 89
imp 11968 89
imp 3287 11969
imp 11970 89
imp 11971 89
imp 11677 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11675 11986
imp 11987 89
imp 11966 11988
imp 11989 89
imp 11275 11462
imp 9020 11991
imp 894 11992
imp 11733 11993
imp 11990 11994
all 11995
all 11996
= 955 0
imp 11744 11998
* 59 409
= 12000 17
imp 12001 89
imp 553 12002
imp 12003 89
imp 12004 89
imp 5874 12005
imp 12006 89
imp 12007 89
imp 758 12008
imp 12009 89
imp 12010 89
imp 11751 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 11750 12025
imp 12026 89
imp 11999 12027
imp 12028 89
imp 553 11503
imp 9177 12030
imp 8964 12031
imp 11460 12032
imp 12029 12033
all 12034
all 12035
all 12036
spec 11831 525 11864
spec 12037 127 12038
spec 11997 112 12039
spec 11965 17 12040
spec 11933 5 12041
mp 11901 12042 2984
mp 11449 12043 2984
mp 11447 12044 2984
mp 2021 12045 2984
mp 11423 12046 2984
subst 11314 112 11312 11876 12047
* 5 11343
= 1 11313
* 11324 525
spec 11390 525 11391
* 1 608
= 11313 12053
refl 11311
law 12055
subst 12054 69 11324 11381 12056
subst 11314 12051 12049 12052 12057
subst 12050 11311 12049 12058 12056
* 525 11324
* 608 11326
= 12061 1
* 5 4679
* 17 5815
= 12064 70
= 9398 12053
spec 66 525 2984
spec 12066 17 12067
refl 12063
law 12069
subst 12065 4679 11343 12068 12070
* 2199 17
* 17 608
* 12073 1
* 17 9398
= 12074 12075
spec 11350 525 11351
spec 12076 17 12077
* 525 5
* 12079 17
* 608 17
* 12081 112
= 12082 11356
spec 12066 5 12067
refl 12080
law 12085
subst 12083 12079 2199 12084 12086
= 1 12082
* 12081 1
* 608 70
= 12089 12090
* 407 5
* 12092 1
* 407 59
= 12093 12094
all 12095
spec 86 525 2984
spec 12096 5 12097
spec 12091 17 12098
subst 12088 12080 12060 12099 12086
subst 12062 12080 12072 12087 12100
subst 12062 12072 12063 12078 12101
subst 12062 12063 12049 12071 12102
= 11309 9398
* 525 69
refl 12105
law 12106
subst 12104 69 11324 11381 12107
subst 11310 12060 12049 12103 12108
subst 11310 12049 11311 12059 12109
subst 11310 11311 11312 12048 12110
subst 11308 69 193 2984 12111
mp 11295 11307 12112
mp 11292 2984 12113
intro 12114
gen 12115
mp 11247 11291 12116
intro 12117
dne 12118
mp 11244 2984 12119
intro 12120
gen 12121
mp 11242 11243 12122
intro 12123
dne 12124
mp 11240 2984 12125
intro 12126
gen 12127
mp 11237 11238 12128
intro 12129
dne 12130
mp 11239 2984 12131
intro 12132
gen 12133
mp 11237 11238 12134
intro 12135
dne 12136
mp 37 2984 12137
intro 12138
gen 12139
mp 1984 11235 12140
intro 12141
dne 12142
mp 104 2984 12143
intro 12144
= 453 127
imp 12146 89
all 12147
imp 12148 89
imp 12149 191
= 128 240
imp 12151 89
all 12152
imp 12153 89
+ 608 112
= 12155 407
imp 11108 1947
imp 12157 89
imp 12158 89
imp 2265 12159
imp 12160 89
imp 12161 89
imp 12156 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12154 12176
imp 12177 89
imp 12150 12178
imp 12179 89
imp 12180 191
imp 12149 12181
= 2379 17
imp 12183 89
all 12184
imp 12185 89
imp 12186 191
= 25 525
imp 12188 89
all 12189
imp 12190 89
= 1861 584
imp 10334 1950
imp 12193 89
imp 12194 89
imp 12192 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12191 12209
imp 12210 89
imp 12187 12211
imp 12212 89
imp 12213 191
imp 12186 12214
all 12215
spec 1975 112 2984
spec 12216 17 12217
spec 12182 1 12218
mp 1980 12219 2984
mp 2094 12220 2984
subst 3376 1 0 12221 3432
spec 12182 5 12218
mp 1980 12223 2984
mp 2069 12224 2984
subst 10390 0 1 12222 12225
mp 104 2984 12226
intro 12227
mp 11222 12145 12228
intro 12229
dne 12230
intro 12231
intro 12232
gen 12233
gen 12234
gen 12235
gen 12236
mp 2100 11221 12237
intro 12238
mp 1943 2984 2984
intro 12240
intro 12241
mp 1970 2984 12242
intro 12243
dne 12244
mp 1942 12245 2984
intro 12246
intro 12247
gen 12248
gen 12249
gen 12250
mp 1976 12239 12251
intro 12252
mp 1857 2984 2984
intro 12254
intro 12255
mp 1859 2984 12256
intro 12257
dne 12258
mp 1794 12259 11015
= 11316 112
= 11317 127
* 127 112
* 12263 608
= 12264 240
* 240 127
* 12266 407
= 12267 525
* 525 240
* 12269 584
= 12270 1
= 4108 1805
imp 12272 89
all 12273
imp 12274 89
+ 1810 584
= 17 12276
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 12275 12281
imp 12282 89
imp 12283 89
imp 1803 12284
imp 12285 89
imp 12286 89
imp 424 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
= 1052 869
imp 12296 89
all 12297
imp 12298 89
+ 874 955
= 17 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12299 12305
imp 12306 89
imp 12307 89
imp 866 12308
imp 12309 89
imp 12310 89
imp 424 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 866 5914
imp 12320 89
imp 12321 89
imp 424 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
= 608 1
imp 12330 12331
imp 12319 12332
imp 8940 6147
imp 12334 89
imp 12335 89
imp 424 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 104
imp 9335 12345
all 12346
spec 1782 955 2984
spec 12347 525 12348
spec 12333 17 12349
mp 12295 12350 2984
mp 1830 12351 2984
subst 6627 525 17 12352 6629
* 1 240
* 12354 584
= 12355 112
= 1 525
= 847 905
imp 12358 89
all 12359
imp 12360 89
+ 910 407
= 17 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12361 12367
imp 12368 89
imp 12369 89
imp 901 12370
imp 12371 89
imp 12372 89
imp 424 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 8255 89
imp 1803 12382
imp 12383 89
imp 12384 89
imp 424 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
= 525 1
imp 12393 12394
imp 12295 12395
imp 12330 104
imp 9177 12397
all 12398
spec 1782 584 2984
spec 12399 240 12400
spec 12396 5 12401
mp 12381 12402 2984
mp 930 12403 2984
refl 240
law 12405
subst 12357 240 5 12404 12406
* 70 584
= 12408 112
= 1 240
= 1784 1996
imp 12411 89
all 12412
imp 12413 89
+ 2001 608
= 17 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 12414 12420
imp 12421 89
imp 12422 89
imp 1994 12423
imp 12424 89
imp 12425 89
imp 424 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
= 847 492
imp 12435 89
all 12436
imp 12437 89
+ 497 407
= 17 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12438 12444
imp 12445 89
imp 12446 89
imp 490 12447
imp 12448 89
imp 12449 89
imp 424 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 490 9375
imp 12459 89
imp 12460 89
imp 424 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
= 240 1
imp 12469 12470
imp 12458 12471
= 372 905
imp 12473 89
all 12474
imp 12475 89
+ 910 112
= 17 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 89
imp 901 12485
imp 12486 89
imp 12487 89
imp 424 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 104
imp 930 12497
all 12498
spec 1782 608 2984
spec 12499 127 12500
spec 12472 1 12501
mp 12434 12502 2984
imp 1456 449
all 12504
all 12505
* 261 5
s 12507
= 239 12508
imp 12509 89
all 12510
imp 12511 89
* 1 12508
+ 12513 127
= 17 12514
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 12512 12519
imp 12520 89
imp 12521 89
imp 12506 12522
imp 12523 89
imp 12524 89
imp 424 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
+ 584 608
= 858 12534
+ 1 407
= 6701 12536
= 127 407
imp 12537 12538
= 7994 13
= 240 5
imp 12540 12541
all 12542
spec 46 112 2984
spec 12543 608 12544
spec 12539 584 12545
+ 955 127
= 12547 1
+ 955 407
= 1 12549
refl 12534
law 12551
subst 12550 12534 955 2984 12552
subst 12548 955 12534 12553 2984
mp 12535 12546 12554
subst 12533 112 608 12555 2984
mp 11275 12503 12556
refl 127
law 12558
subst 12410 127 1 12557 12559
subst 12409 1 127 12560 2984
subst 12356 5 240 12407 12561
subst 12271 17 525 12353 12562
intro 12563
mp 1832 2984 2984
intro 12565
intro 12566
mp 1834 2984 12567
intro 12568
dne 12569
mp 1832 12564 12570
intro 12571
intro 11188
intro 12573
mp 1834 2984 12574
intro 12575
dne 12576
mp 553 12572 12577
intro 12578
mp 1835 2984 2984
intro 12580
intro 12581
mp 1837 2984 12582
intro 12583
dne 12584
mp 1835 12579 12585
intro 12586
mp 930 2984 2984
intro 12588
intro 12589
mp 1837 2984 12590
intro 12591
dne 12592
mp 930 12587 12593
intro 12594
mp 1838 2984 2984
intro 12596
intro 12597
mp 1840 2984 12598
intro 12599
dne 12600
mp 1838 12595 12601
intro 12602
mp 1830 2984 2984
intro 12604
intro 12605
mp 1840 2984 12606
intro 12607
dne 12608
mp 1830 12603 12609
intro 12610
mp 1841 2984 2984
intro 12612
intro 12613
mp 1843 2984 12614
intro 12615
dne 12616
mp 1841 12611 12617
intro 12618
mp 1795 2984 2984
intro 12620
intro 12621
mp 1843 2984 12622
intro 12623
dne 12624
mp 1795 12619 12625
intro 12626
mp 1844 12627 2984
mp 12268 2984 12628
intro 12629
gen 12630
mp 1846 2984 12631
intro 12632
dne 12633
mp 12265 2984 12634
intro 12635
gen 12636
mp 1849 2984 12637
intro 12638
dne 12639
mp 12262 2984 12640
intro 12641
gen 12642
mp 1852 2984 12643
intro 12644
dne 12645
mp 12261 2984 12646
intro 12647
gen 12648
mp 1855 12260 12649
intro 12650
dne 12651
intro 12652
intro 12653
intro 12654
intro 12655
intro 12656
gen 12657
gen 12658
gen 12659
gen 12660
gen 12661
gen 12662
gen 12663
mp 1938 12253 12664
intro 12665
= 169 609
imp 12667 89
all 12668
imp 12669 89
imp 12670 449
all 12671
all 12672
s 241
* 12674 5
s 12675
= 239 12676
imp 12677 89
all 12678
imp 12679 89
* 1 12676
+ 12681 127
= 17 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12680 12687
imp 12688 89
imp 12689 89
imp 12673 12690
imp 12691 89
imp 12692 89
imp 424 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
= 372 12676
imp 12702 89
all 12703
imp 12704 89
+ 12681 112
= 17 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12705 12711
imp 12712 89
imp 12713 89
imp 12673 12714
imp 12715 89
imp 12716 89
imp 424 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12725 104
imp 12701 12726
all 12727
all 12728
imp 1782 12729
all 12730
imp 1691 104
imp 2167 12732
all 12733
all 12734
ind 1782
spec 1693 1 2984
mp 1691 12737 2984
subst 3376 1 51 12738 3432
spec 1693 5 2984
mp 2167 12740 2984
subst 10390 51 1 12739 12741
intro 12742
intro 12743
gen 12744
gen 12745
mp 12735 12736 12746
= 17 266
imp 12748 89
imp 553 12749
imp 12750 89
imp 12751 89
all 12752
= 169 846
imp 12754 89
all 12755
imp 12756 89
imp 12757 449
all 12758
all 12759
imp 3064 89
imp 12760 12761
imp 12762 89
imp 12763 89
imp 424 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
= 5 249
imp 12773 89
imp 10843 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12772 12779
spec 1750 17 2984
spec 12780 5 12781
mp 12701 12782 2984
= 17 249
imp 12784 89
imp 10843 12785
imp 12786 89
imp 12787 89
all 12788
imp 2723 89
imp 12760 12790
imp 12791 89
imp 12792 89
imp 424 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
= 169 1870
imp 12802 89
all 12803
imp 12804 89
imp 12805 449
all 12806
all 12807
* 3008 5
s 12809
= 372 12810
imp 12811 89
all 12812
imp 12813 89
* 1 12810
+ 12815 112
= 17 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 12814 12821
imp 12822 89
imp 12823 89
imp 12808 12824
imp 12825 89
imp 12826 89
imp 424 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
* 241 1
= 5 12836
imp 12837 89
imp 11119 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12835 12843
spec 1750 112 2984
spec 12844 5 12845
mp 12801 12846 2984
* 241 17
= 12848 1
= 1 112
mp 12784 2984 2984
intro 12851
intro 12852
mp 12786 2984 12853
intro 12854
dne 12855
refl 17
law 12857
subst 12850 17 249 12856 12858
= 12848 12836
imp 11119 10390
imp 10705 12861
imp 11034 104
imp 2045 12863
all 12864
spec 12865 5 2984
spec 12862 1 12866
= 112 246
imp 12868 89
imp 11423 12869
mp 11423 2984 2984
intro 12871
intro 12872
mp 12870 2984 12873
intro 12874
dne 12875
mp 11423 12867 12876
mp 10843 2984 2984
intro 12878
intro 12879
mp 12786 2984 12880
intro 12881
dne 12882
mp 10843 12877 12883
refl 246
law 12885
subst 12860 5 1 12884 12886
subst 12849 249 17 12859 12887
mp 12868 2984 2984
intro 12889
intro 12890
mp 12870 2984 12891
intro 12892
dne 12893
subst 11315 246 17 12888 12894
mp 11239 2984 12895
intro 12896
gen 12897
mp 12789 12847 12898
intro 12899
dne 12900
mp 37 2984 12901
intro 12902
gen 12903
mp 12753 12783 12904
intro 12905
dne 12906
intro 12907
intro 12908
gen 12909
gen 12910
intro 12911
gen 12912
mp 12731 12747 12913
mp 1783 12666 12914
intro 12915
imp 1706 1225
all 12917
imp 1753 12918
all 12919
imp 1691 1225
all 12921
ind 1753
spec 1216 0 2984
subst 1225 51 1 12739 12924
intro 12925
gen 12926
mp 12922 12923 12927
= 5 266
imp 12929 89
imp 553 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12725 12935
spec 1750 5 2984
spec 12936 1 12937
mp 1706 12938 2984
subst 3439 5 1741 2984 3476
= 356 261
imp 12941 89
all 12942
imp 12943 89
= 356 238
imp 12945 89
all 12946
imp 12947 89
= 356 246
imp 12949 89
all 12950
imp 12951 89
imp 1225 12952
imp 12948 12953
spec 1232 168 2984
spec 12954 1 12955
spec 1216 17 2984
mp 12944 12956 12957
imp 553 1225
spec 12959 1 2984
mp 1740 12960 2984
mp 1225 12958 12961
subst 1225 1741 5 12940 12962
intro 12963
mp 1742 2984 2984
intro 12965
intro 12966
mp 1744 2984 12967
intro 12968
dne 12969
mp 1742 12964 12970
intro 12971
mp 1740 2984 2984
intro 12973
intro 12974
mp 1744 2984 12975
intro 12976
dne 12977
mp 1740 12972 12978
intro 12979
mp 1745 12980 2984
mp 1221 2984 12981
intro 12982
gen 12983
mp 1747 12939 12984
intro 12985
dne 12986
intro 12987
gen 12988
intro 12989
gen 12990
mp 12920 12928 12991
mp 1754 12916 12992
intro 12993
imp 12753 89
= 112 249
imp 12996 89
imp 10843 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
s 12848
= 7 13003
imp 13004 89
all 13005
imp 13006 89
* 1 13003
+ 13008 5
= 112 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13007 13014
imp 13015 89
imp 13016 89
all 13017
= 240 300
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 298 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
all 13028
spec 1300 5 2984
spec 13029 1 13030
spec 1298 112 13031
= 127 12836
imp 13033 89
imp 11119 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
spec 13037 1 2984
= 127 417
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 416 13045
imp 13046 89
= 525 300
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 298 13052
imp 13053 89
= 525 441
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 439 13059
imp 13060 89
imp 13054 13061
imp 521 13062
all 13063
all 13064
= 169 528
imp 13066 89
all 13067
imp 13068 89
+ 533 17
= 127 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13069 13075
imp 13076 89
imp 13077 89
imp 13065 13078
imp 13079 89
imp 13080 89
imp 13047 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
spec 10841 17 2984
= 412 10540
imp 13088 89
all 13089
imp 13090 89
+ 10545 51
= 112 13092
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
imp 13091 13097
imp 13098 89
* 433 127
s 13100
= 432 13101
imp 13102 89
all 13103
imp 13104 89
* 1 13101
+ 13106 430
= 240 13107
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 13105 13112
imp 13113 89
imp 1613 13114
imp 1710 13115
all 13116
all 13117
imp 13118 13017
imp 13119 89
imp 13120 89
imp 13099 13121
imp 13122 89
spec 13084 5 2984
mp 13099 2984 2984
= 372 846
imp 13126 89
all 13127
imp 13128 89
= 7 1344
imp 13130 89
all 13131
imp 13132 89
* 1 1344
+ 13134 5
= 525 13135
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 13133 13140
imp 13141 89
+ 12508 1
* 652 240
s 13144
= 13143 13145
imp 13146 89
all 13147
imp 13148 89
* 1 13145
+ 13150 12507
= 525 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
imp 13142 13158
imp 13129 13159
* 433 525
s 13161
= 432 13162
imp 13163 89
all 13164
imp 13165 89
* 1 13162
+ 13167 430
= 608 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13166 13173
imp 13174 89
imp 1471 13175
imp 12805 13176
all 13177
spec 13178 5 2984
spec 13160 1 13179
= 9002 609
imp 13181 89
all 13182
imp 13183 89
= 372 407
imp 13185 89
all 13186
imp 13187 89
= 9147 5
imp 13189 89
all 13190
imp 13191 89
= 372 5
imp 13193 89
all 13194
imp 13195 89
imp 13192 13196
imp 13188 13197
= 239 17
imp 13199 89
all 13200
imp 13201 89
= 239 5
imp 13203 89
all 13204
imp 13205 89
imp 108 13206
imp 13202 13207
all 13208
spec 125 6 2984
spec 13209 525 13210
spec 13198 526 13211
mp 1710 13212 2984
spec 102 525 2984
mp 13184 13213 13214
mp 12670 13180 13215
mp 1613 13216 2984
intro 13217
intro 13218
gen 13219
gen 13220
mp 13118 2984 13221
mp 13016 13222 2984
intro 13223
mp 13120 13125 13224
intro 13225
mp 13123 13124 13226
intro 13227
mp 13086 13087 13228
intro 13229
mp 10843 2984 13230
+ 1715 1
* 12674 17
s 13233
= 13232 13234
imp 13235 89
all 13236
imp 13237 89
* 1 13234
+ 13239 1714
= 112 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 13238 13245
imp 13246 89
= 239 13234
imp 13248 89
all 13249
imp 13250 89
+ 13239 127
= 112 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13251 13257
imp 13258 89
* 2590 112
s 13260
= 453 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 240
= 127 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
= 7 13261
imp 13275 89
all 13276
imp 13277 89
+ 13266 5
= 127 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13278 13284
imp 13285 89
imp 13286 11315
imp 13274 13287
* 3008 127
s 13289
= 169 13290
imp 13291 89
all 13292
imp 13293 89
* 1 13290
+ 13295 17
= 240 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 13294 13301
imp 13302 89
= 7 13290
imp 13304 89
all 13305
imp 13306 89
+ 13295 5
= 240 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 13307 13313
imp 13314 89
imp 13315 104
imp 13303 13316
all 13317
= 169 1344
imp 13319 89
all 13320
imp 13321 89
+ 13134 17
= 525 13323
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 13322 13328
imp 13329 89
imp 13142 104
imp 13330 13331
all 13332
all 13333
= 608 329
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 327 13339
imp 13340 89
= 608 341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 340 13346
imp 13347 89
imp 13348 104
imp 13341 13349
all 13350
all 13351
all 13352
spec 354 17 2984
spec 13353 5 13354
spec 13334 238 13355
spec 13318 112 13356
spec 13288 249 13357
mp 13259 13358 2984
= 453 241
imp 13360 89
all 13361
imp 13362 89
= 2379 526
imp 13364 89
all 13365
imp 13366 89
* 526 112
s 13368
= 7 13369
imp 13370 89
all 13371
imp 13372 89
* 1 13369
+ 13374 5
= 127 13375
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 13373 13380
imp 13381 89
+ 528 1
= 13383 13261
imp 13384 89
all 13385
imp 13386 89
+ 13266 527
= 127 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13387 13393
imp 13394 89
imp 13382 13395
imp 13367 13396
imp 12670 13115
all 13398
spec 13399 127 2984
spec 13397 1 13400
spec 92 238 2984
mp 13363 13401 13402
mp 13016 13403 2984
mp 13247 13359 13404
mp 12996 13231 13405
intro 13406
mp 12999 13040 13407
intro 13408
mp 13039 2984 13409
intro 13410
gen 13411
mp 13018 13032 13412
intro 13413
dne 13414
intro 13415
mp 388 2984 2984
intro 13417
intro 13418
mp 1696 2984 13419
intro 13420
dne 13421
mp 388 13416 13422
intro 13423
mp 1645 2984 2984
intro 13425
intro 13426
mp 1696 2984 13427
intro 13428
dne 13429
mp 1645 13424 13430
intro 13431
mp 1697 2984 2984
intro 13433
intro 13434
mp 1699 2984 13435
intro 13436
dne 13437
mp 1697 13432 13438
intro 13439
mp 1699 2984 10651
intro 13441
dne 13442
mp 424 13440 13443
intro 13444
mp 1700 13445 2984
mp 13002 2984 13446
intro 13447
gen 13448
mp 1702 2984 13449
intro 13450
dne 13451
mp 12995 2984 13452
intro 13453
gen 13454
mp 1705 2984 13455
intro 13456
dne 13457
intro 13458
gen 13459
gen 13460
mp 1751 12994 13461
intro 13462
mp 1681 2984 10627
intro 13464
dne 13465
mp 1046 10624 13466
intro 13467
mp 1200 2984 2984
intro 13469
intro 13470
mp 1681 2984 13471
intro 13472
dne 13473
mp 1200 13468 13474
intro 13475
mp 1682 2984 2984
intro 13477
intro 13478
mp 1684 2984 13479
intro 13480
dne 13481
mp 1682 13476 13482
intro 13483
mp 1684 2984 10651
intro 13485
dne 13486
mp 424 13484 13487
intro 13488
mp 1685 13489 2984
mp 10117 2984 13490
intro 13491
gen 13492
mp 1687 2984 13493
intro 13494
dne 13495
mp 10116 2984 13496
intro 13497
gen 13498
mp 1690 2984 13499
intro 13500
dne 13501
intro 13502
gen 13503
mp 1694 13463 13504
intro 13505
imp 1706 89
all 13507
imp 13508 89
imp 1678 13509
all 13510
imp 1691 89
all 13512
imp 13513 89
ind 1678
spec 13512 51 2984
mp 1212 13516 2984
intro 13517
mp 13514 13515 13518
imp 12725 89
all 13520
imp 13521 89
spec 13520 58 2984
* 241 112
s 13524
+ 13525 1
= 13526 12676
imp 13527 89
all 13528
imp 13529 89
+ 12681 13524
= 17 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 13530 13536
imp 13537 89
imp 13538 89
imp 12673 13539
imp 13540 89
imp 13541 89
imp 424 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 1740 13550
spec 1674 5 2984
spec 13551 1 13552
mp 1638 13553 2984
mp 1672 13523 13554
intro 13555
mp 13522 2984 13556
intro 13557
gen 13558
mp 1677 2984 13559
intro 13560
dne 13561
intro 13562
gen 13563
mp 13511 13519 13564
mp 1679 13506 13565
intro 13566
* 241 127
s 13568
+ 13569 1
= 13570 12676
imp 13571 89
all 13572
imp 13573 89
+ 12681 13568
= 17 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13574 13580
imp 13581 89
imp 13582 89
imp 12673 13583
imp 13584 89
imp 13585 89
imp 424 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
* 526 240
s 13595
+ 13596 1
= 13597 2592
imp 13598 89
all 13599
imp 13600 89
+ 2597 13595
= 17 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13601 13607
imp 13608 89
imp 13609 89
imp 12760 13610
imp 13611 89
imp 13612 89
imp 424 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
= 7 1341
imp 13622 89
all 13623
imp 13624 89
* 1 1341
+ 13626 5
= 525 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13625 13632
imp 13633 89
imp 13634 307
imp 12757 13635
all 13636
all 13637
imp 13638 89
imp 13609 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 1471 307
imp 12805 13647
all 13648
all 13649
imp 13650 89
imp 12823 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
* 261 17
= 584 1559
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 1557 13665
imp 13666 89
imp 13667 307
imp 1551 13668
all 13669
all 13670
imp 13671 89
imp 1547 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
all 13680
all 13681
spec 1582 5 2984
spec 13682 1 13683
spec 1580 261 13684
spec 13659 13660 13685
* 609 525
s 13687
+ 13688 1
= 13689 12810
imp 13690 89
all 13691
imp 13692 89
+ 12815 13687
= 17 13694
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 13693 13699
imp 13700 89
imp 13701 89
imp 12808 13702
imp 13703 89
imp 13704 89
imp 424 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 2483 449
all 13714
all 13715
* 846 608
s 13717
+ 13718 1
= 13719 2488
imp 13720 89
all 13721
imp 13722 89
+ 2493 13717
= 17 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13723 13729
imp 13730 89
imp 13731 89
imp 13716 13732
imp 13733 89
imp 13734 89
imp 424 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
= 112 417
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 416 13748
imp 13749 89
= 240 441
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 439 13755
imp 13756 89
imp 13025 13757
imp 12805 13758
all 13759
all 13760
= 112 13694
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
imp 13693 13766
imp 13767 89
imp 13768 89
imp 13761 13769
imp 13770 89
imp 13771 89
imp 13750 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
spec 13741 5 2984
spec 13775 1 2984
= 412 10569
imp 13780 89
all 13781
imp 13782 89
+ 10574 51
= 127 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13783 13789
imp 13790 89
= 356 526
imp 13792 89
all 13793
imp 13794 89
= 356 609
imp 13796 89
all 13797
imp 13798 89
* 51 127
s 13800
= 7 13801
imp 13802 89
all 13803
imp 13804 89
* 1 13801
+ 13806 5
= 240 13807
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 13805 13812
imp 13813 89
imp 13814 10565
imp 13799 13815
spec 13637 0 2984
spec 13816 51 13817
spec 1216 240 2984
mp 13795 13818 13819
mp 13791 13820 2984
mp 424 2984 13821
= 5 608
imp 13823 89
* 433 240
s 13825
= 432 13826
imp 13827 89
all 13828
imp 13829 89
* 1 13826
+ 13831 430
= 525 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13830 13837
imp 13838 89
+ 433 1
= 13840 846
imp 13841 89
all 13842
imp 13843 89
+ 652 1
= 13845 1870
imp 13846 89
all 13847
imp 13848 89
* 652 525
s 13850
= 7 13851
imp 13852 89
all 13853
imp 13854 89
* 1 13851
+ 13856 5
= 608 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13855 13862
imp 13863 89
= 7 654
imp 13865 89
all 13866
imp 13867 89
+ 659 5
= 240 13869
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 13868 13874
imp 13875 89
imp 13864 13876
imp 13849 13877
imp 1566 13634
imp 2483 13879
all 13880
spec 13881 6 2984
spec 13878 58 13882
= 13845 6
imp 13884 89
all 13885
imp 13886 89
imp 13196 13887
spec 175 6 2984
spec 13888 608 13889
mp 521 13890 2984
mp 13844 13883 13891
= 372 584
imp 13893 89
all 13894
imp 13895 89
* 261 525
s 13897
= 7 13898
imp 13899 89
all 13900
imp 13901 89
* 1 13898
+ 13903 5
= 608 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13902 13909
imp 13910 89
= 13143 13851
imp 13912 89
all 13913
imp 13914 89
+ 13856 12507
= 608 13916
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
imp 13915 13921
imp 13922 89
imp 13911 13923
imp 13896 13924
* 433 608
s 13926
= 432 13927
imp 13928 89
all 13929
imp 13930 89
* 1 13927
+ 13932 430
= 407 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13931 13938
imp 13939 89
imp 1566 13940
imp 959 13941
all 13942
spec 13943 5 2984
spec 13925 1 13944
mp 521 13945 2984
all 13881
imp 8873 1599
all 13948
all 13949
= 372 1870
imp 13951 89
all 13952
imp 13953 89
imp 348 13911
imp 13954 13955
imp 13950 13956
* 168 584
s 13958
= 7 13959
imp 13960 89
all 13961
imp 13962 89
* 1 13959
+ 13964 5
= 955 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13963 13970
imp 13971 89
imp 13972 1566
imp 3806 13973
all 13974
all 13975
imp 13634 1566
imp 2483 13977
imp 13976 13978
all 13979
* 168 955
s 13981
= 7 13982
imp 13983 89
all 13984
imp 13985 89
* 1 13982
+ 13987 5
= 393 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13986 13993
imp 13994 89
imp 13995 1598
imp 1456 13996
all 13997
all 13998
imp 1471 1598
imp 1606 14000
imp 13999 14001
all 14002
all 14003
* 168 393
s 14005
= 7 14006
imp 14007 89
all 14008
imp 14009 89
* 1 14006
+ 14011 5
= 902 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14010 14017
imp 14018 89
= 955 1464
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 1462 14024
imp 14025 89
imp 14019 14026
imp 1456 14027
all 14028
all 14029
= 407 1512
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 1510 14035
imp 14036 89
imp 14037 13972
imp 1606 14038
imp 14030 14039
all 14040
all 14041
all 14042
* 168 902
s 14044
= 7 14045
imp 14046 89
all 14047
imp 14048 89
* 1 14045
+ 14050 5
= 483 14051
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 14049 14056
imp 14057 89
imp 14058 1471
imp 1456 14059
all 14060
all 14061
imp 1613 13995
imp 1606 14063
imp 14062 14064
all 14065
all 14066
all 14067
all 14068
= 409 1591
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 1589 14074
imp 14075 89
imp 14076 1471
imp 1456 14077
all 14078
all 14079
= 902 1464
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 1462 14085
imp 14086 89
imp 1613 14087
imp 1606 14088
imp 14080 14089
all 14090
all 14091
all 14092
all 14093
all 14094
spec 1622 240 2984
spec 14095 127 14096
spec 14069 112 14097
spec 14043 17 14098
spec 14004 609 14099
spec 13980 5 14100
spec 13957 1 14101
mp 13947 14102 2984
mp 12757 14103 2984
mp 307 14104 2984
mp 13634 13946 14105
mp 13839 13892 14106
intro 14107
= 25 407
imp 14109 89
all 14110
imp 14111 89
imp 10390 89
imp 14113 13196
imp 121 14114
spec 210 5 2984
spec 14115 608 14116
= 372 6
imp 14118 89
all 14119
imp 14120 89
imp 14121 121
spec 1248 5 2984
spec 14122 608 14123
mp 12757 14124 2984
mp 14112 14117 14125
mp 13824 14126 2984
mp 521 14108 14127
mp 448 2984 14128
intro 14129
* 6 17
s 14131
+ 14132 1
s 6
* 14134 127
s 14135
= 14133 14136
imp 14137 89
all 14138
imp 14139 89
* 1 14136
+ 14141 14131
= 240 14142
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 14140 14147
imp 14148 89
subst 3439 5 608 2984 3476
+ 1872 1
* 3946 127
s 14152
= 14151 14153
imp 14154 89
all 14155
imp 14156 89
* 1 14153
+ 14158 1871
= 240 14159
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 14157 14164
imp 14165 89
* 846 112
s 14167
= 7 14168
imp 14169 89
all 14170
imp 14171 89
* 1 14168
+ 14173 5
= 127 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 14172 14179
imp 14180 89
= 1784 14168
imp 14182 89
all 14183
imp 14184 89
+ 14173 608
= 127 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14185 14191
imp 14192 89
* 1870 127
s 14194
= 847 14195
imp 14196 89
all 14197
imp 14198 89
* 1 14195
+ 14200 407
= 240 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14199 14206
imp 14207 89
= 7 14195
imp 14209 89
all 14210
imp 14211 89
+ 14200 5
= 240 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 14212 14218
imp 14219 89
imp 14220 12331
imp 14208 14221
* 1051 240
s 14223
= 169 14224
imp 14225 89
all 14226
imp 14227 89
* 1 14224
+ 14229 17
= 525 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14228 14235
imp 14236 89
= 7 14224
imp 14238 89
all 14239
imp 14240 89
+ 14229 5
= 525 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
imp 14249 104
imp 14237 14250
all 14251
= 169 13898
imp 14253 89
all 14254
imp 14255 89
+ 13903 17
= 608 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14256 14262
imp 14263 89
imp 13911 104
imp 14264 14265
all 14266
all 14267
= 407 329
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 327 14273
imp 14274 89
= 407 341
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 340 14280
imp 14281 89
imp 14282 104
imp 14275 14283
all 14284
all 14285
all 14286
spec 354 112 2984
spec 14287 17 14288
spec 14268 608 14289
spec 14252 525 14290
spec 14222 1 14291
* 846 240
s 14293
= 1784 14294
imp 14295 89
all 14296
imp 14297 89
* 1 14294
+ 14299 608
= 525 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 14298 14305
imp 14306 89
= 847 846
imp 14308 89
all 14309
imp 14310 89
= 4108 1870
imp 14312 89
all 14313
imp 14314 89
* 1870 525
s 14316
= 7 14317
imp 14318 89
all 14319
imp 14320 89
* 1 14317
+ 14322 5
= 608 14323
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 14321 14328
imp 14329 89
imp 14330 14220
imp 14315 14331
spec 13881 608 2984
spec 14332 525 14333
spec 92 609 2984
mp 14311 14334 14335
mp 14307 14336 2984
mp 14193 14292 14337
= 169 1385
imp 14339 89
all 14340
imp 14341 89
* 1 1385
+ 14343 17
= 240 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14342 14349
imp 14350 89
subst 14351 5 608 2984 2984
mp 14181 14338 14352
subst 14166 525 1 14353 2984
subst 14149 608 5 14150 14354
mp 448 2984 14355
intro 14356
mp 13824 14130 14357
intro 14358
dne 14359
intro 14360
intro 14361
gen 14362
gen 14363
mp 12760 2984 14364
mp 13609 14365 2984
intro 14366
mp 13612 13822 14367
intro 14368
mp 13615 13779 14369
intro 14370
mp 13777 13778 14371
intro 14372
intro 14373
mp 13638 2984 2984
intro 14375
intro 14376
mp 13640 2984 14377
intro 14378
dne 14379
mp 13638 14374 14380
intro 14381
mp 13609 2984 2984
intro 14383
intro 14384
mp 13640 2984 14385
intro 14386
dne 14387
mp 13609 14382 14388
intro 14389
mp 13641 14390 2984
mp 13743 2984 14391
intro 14392
gen 14393
mp 13643 2984 14394
intro 14395
dne 14396
mp 13713 2984 14397
intro 14398
gen 14399
mp 13646 13686 14400
intro 14401
dne 14402
intro 14403
mp 1547 2984 2984
intro 14405
intro 14406
mp 1628 2984 14407
intro 14408
dne 14409
mp 1547 14404 14410
intro 14411
mp 1626 2984 2984
intro 14413
intro 14414
mp 1628 2984 14415
intro 14416
dne 14417
mp 1626 14412 14418
intro 14419
mp 1629 2984 2984
intro 14421
intro 14422
mp 1631 2984 14423
intro 14424
dne 14425
mp 1629 14420 14426
intro 14427
mp 1631 2984 10651
intro 14429
dne 14430
mp 424 14428 14431
intro 14432
mp 1632 14433 2984
mp 13621 2984 14434
intro 14435
gen 14436
mp 1634 2984 14437
intro 14438
dne 14439
mp 13594 2984 14440
intro 14441
gen 14442
mp 1637 2984 14443
intro 14444
dne 14445
intro 14446
gen 14447
gen 14448
mp 1675 13567 14449
intro 14450
* 261 608
s 14452
= 7 14453
imp 14454 89
all 14455
imp 14456 89
* 1 14453
+ 14458 5
= 407 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14457 14464
imp 14465 89
imp 14466 89
all 14467
imp 1598 89
all 14469
imp 14470 89
= 955 300
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 298 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
all 14481
spec 1300 525 2984
spec 14482 240 14483
spec 14471 5 14484
= 169 14453
imp 14486 89
all 14487
imp 14488 89
+ 14458 17
= 407 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14489 14495
imp 14496 89
* 238 407
s 14498
= 7 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 5
= 584 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
* 238 525
s 14513
= 169 14514
imp 14515 89
all 14516
imp 14517 89
* 1 14514
+ 14519 17
= 608 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14518 14525
imp 14526 89
= 7 14514
imp 14528 89
all 14529
imp 14530 89
+ 14519 5
= 608 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14531 14537
imp 14538 89
imp 14539 104
imp 14527 14540
* 241 608
s 14542
= 169 14543
imp 14544 89
all 14545
imp 14546 89
* 1 14543
+ 14548 17
= 407 14549
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 14547 14554
imp 14555 89
= 7 14543
imp 14557 89
all 14558
imp 14559 89
+ 14548 5
= 407 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14560 14566
imp 14567 89
imp 14568 104
imp 14556 14569
all 14570
* 261 407
s 14572
= 169 14573
imp 14574 89
all 14575
imp 14576 89
* 1 14573
+ 14578 17
= 584 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14577 14584
imp 14585 89
= 7 14573
imp 14587 89
all 14588
imp 14589 89
+ 14578 5
= 584 14591
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 14590 14596
imp 14597 89
imp 14598 104
imp 14586 14599
all 14600
all 14601
= 955 329
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 327 14607
imp 14608 89
= 955 341
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 340 14614
imp 14615 89
imp 14616 104
imp 14609 14617
all 14618
all 14619
all 14620
spec 354 240 2984
spec 14621 127 14622
spec 14602 17 14623
spec 14571 1 14624
spec 14541 5 14625
= 372 127
imp 14627 89
all 14628
imp 14629 89
= 239 240
imp 14631 89
all 14632
imp 14633 89
imp 14512 14539
imp 14634 14635
imp 1551 13973
all 14637
spec 14638 17 2984
spec 14636 1 14639
mp 14630 14640 2984
mp 14466 14641 2984
mp 13142 14626 14642
mp 13330 14643 2984
subst 14512 1 5 14644 2984
mp 14497 2984 14645
intro 14646
gen 14647
mp 14468 14485 14648
intro 14649
dne 14650
intro 14651
intro 14652
intro 14653
gen 14654
gen 14655
gen 14656
gen 14657
gen 14658
gen 14659
gen 14660
mp 1623 14451 14661
intro 14662
imp 1328 1264
imp 1225 14664
all 14665
+ 240 17
+ 14667 1
= 14668 5
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14666 14673
imp 14674 89
imp 14675 89
imp 1225 14676
imp 14677 89
imp 14678 89
all 14679
+ 1986 1
= 14681 5
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 1267 14686
imp 14687 89
imp 14688 89
imp 1225 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
spec 1277 113 2984
spec 14694 5 14695
imp 1598 307
imp 1710 14697
all 14698
all 14699
imp 14700 89
imp 1766 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 1566 1519
imp 1551 14710
all 14711
all 14712
imp 14713 89
all 14714
= 402 5
imp 14716 89
all 14717
imp 14718 89
imp 11231 1264
imp 1225 14720
all 14721
= 853 5
imp 14723 89
all 14724
imp 14725 89
imp 1598 1519
imp 1710 14727
all 14728
all 14729
imp 14730 89
all 14731
imp 14732 89
imp 14726 14733
imp 14722 14734
imp 1225 14735
imp 13972 1519
imp 1456 14737
all 14738
all 14739
imp 14740 89
all 14741
imp 14742 89
imp 10991 14743
imp 1267 14744
imp 1225 14745
all 14746
= 393 1464
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 1462 14752
imp 14753 89
imp 14754 1519
imp 1456 14755
all 14756
all 14757
imp 14758 89
all 14759
imp 14760 89
imp 13192 14761
imp 1267 14762
imp 1225 14763
all 14764
all 14765
spec 1532 127 2984
spec 14766 112 14767
spec 14747 17 14768
spec 14736 1 14769
mp 1225 14770 2984
mp 14666 14771 2984
= 402 14667
imp 14773 89
all 14774
imp 14775 89
= 853 1986
imp 14777 89
all 14778
imp 14779 89
imp 14685 14726
imp 14780 14781
= 9002 17
imp 14783 89
all 14784
imp 14785 89
imp 108 10991
imp 14786 14787
all 14788
spec 125 127 2984
spec 14789 6725 14790
spec 14782 1 14791
= 6725 6725
spec 14774 5 2984
refl 6725
law 14795
mp 14793 14794 14796
intro 14797
mp 14776 14792 14798
mp 14672 14799 2984
mp 14719 14772 14800
imp 13972 307
imp 521 14802
all 14803
all 14804
imp 14805 89
imp 10781 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
= 239 13525
imp 14815 89
all 14816
imp 14817 89
* 1 13525
+ 14819 127
= 5 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14818 14825
imp 14826 89
= 127 13627
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 13625 14832
imp 14833 89
= 112 13627
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
imp 13625 14839
imp 14840 89
imp 14834 14841
imp 1710 14842
all 14843
all 14844
imp 14845 89
imp 14827 14846
imp 14847 89
imp 14848 89
all 14849
imp 11231 1376
imp 1225 14851
all 14852
= 8 525
imp 14854 89
all 14855
imp 14856 89
imp 14857 1442
imp 1225 14858
all 14859
* 526 127
s 14861
= 169 14862
imp 14863 89
all 14864
imp 14865 89
* 1 14862
+ 14867 17
= 5 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14866 14873
imp 14874 89
= 240 1464
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 1462 14880
imp 14881 89
imp 14882 1478
imp 521 14883
all 14884
all 14885
imp 14886 89
imp 14875 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 1260 14892
imp 14860 14893
imp 1438 14894
imp 1260 1332
imp 1225 14896
all 14897
= 5 13323
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 13322 14903
imp 14904 89
= 525 1559
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
imp 1557 14910
imp 14911 89
= 112 1559
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 1557 14917
imp 14918 89
imp 14912 14919
imp 1456 14920
all 14921
all 14922
imp 14923 89
imp 14905 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 1328 14929
imp 14898 14930
imp 1324 14931
all 14932
spec 1494 1 2984
spec 1493 5 14934
spec 14933 112 14935
spec 14895 17 14936
mp 1221 14937 2984
mp 14853 14938 2984
= 14681 17
imp 14940 89
all 14941
imp 14942 89
= 113 1986
imp 14944 89
all 14945
imp 14946 89
= 128 11448
imp 14948 89
all 14949
imp 14950 89
+ 11448 1
= 14952 5
imp 14953 89
all 14954
imp 14955 89
imp 14956 1504
imp 14951 14957
= 402 17
imp 14959 89
all 14960
imp 14961 89
imp 108 14719
imp 14962 14963
all 14964
spec 125 17 2984
spec 14965 14667 14966
spec 14958 5 14967
+ 17 240
= 14969 14667
spec 14945 240 2984
spec 6845 240 6846
mp 14970 14971 14972
intro 14973
mp 14947 14968 14974
mp 14943 14975 2984
mp 117 14939 14976
= 2379 611
imp 14978 89
all 14979
imp 14980 89
+ 616 525
= 17 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14981 14987
imp 14988 89
imp 13995 307
imp 588 14990
all 14991
all 14992
imp 14993 89
imp 14989 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
spec 15000 1 2984
imp 1598 14841
imp 1710 15004
all 15005
all 15006
imp 15007 89
imp 14827 15008
imp 15009 89
spec 14809 17 2984
mp 14827 2984 2984
= 240 13904
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 13902 15017
imp 15018 89
= 127 13904
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 13902 15024
imp 15025 89
imp 15019 15026
imp 13188 15027
= 240 1559
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 1557 15033
imp 15034 89
imp 14912 15035
imp 588 15036
all 15037
spec 15038 5 2984
spec 15028 1 15039
mp 1710 15040 2984
* 261 584
s 15042
= 7 15043
imp 15044 89
all 15045
imp 15046 89
* 1 15043
+ 15048 5
= 955 15049
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 15047 15054
imp 15055 89
imp 15056 15019
imp 13188 15057
imp 13995 14912
imp 588 15059
all 15060
spec 15061 5 2984
spec 15058 1 15062
mp 1710 15063 2984
mp 1598 15064 2984
mp 14834 15041 15065
intro 15066
intro 15067
gen 15068
gen 15069
mp 15007 15012 15070
intro 15071
mp 15010 15011 15072
intro 15073
mp 14811 15003 15074
intro 15075
intro 15076
mp 14845 2984 2984
intro 15078
intro 15079
mp 14847 2984 15080
intro 15081
dne 15082
mp 14845 15077 15083
intro 15084
intro 15012
intro 15086
mp 14847 2984 15087
intro 15088
dne 15089
mp 14827 15085 15090
intro 15091
mp 14848 15092 2984
mp 15002 2984 15093
intro 15094
gen 15095
mp 14850 14977 15096
intro 15097
dne 15098
mp 14814 2984 15099
intro 15100
gen 15101
mp 14715 14801 15102
intro 15103
dne 15104
intro 15105
mp 14672 2984 2984
intro 15107
intro 15108
mp 14674 2984 15109
intro 15110
dne 15111
mp 14672 15106 15112
intro 15113
mp 14666 2984 2984
intro 15115
intro 15116
mp 14674 2984 15117
intro 15118
dne 15119
mp 14666 15114 15120
intro 15121
mp 14675 2984 2984
intro 15123
intro 15124
mp 14677 2984 15125
intro 15126
dne 15127
mp 14675 15122 15128
intro 15129
mp 1225 2984 2984
intro 15131
intro 15132
mp 14677 2984 15133
intro 15134
dne 15135
mp 1225 15130 15136
intro 15137
mp 14678 15138 2984
mp 14709 2984 15139
intro 15140
gen 15141
mp 14680 14696 15142
intro 15143
dne 15144
gen 15145
gen 15146
gen 15147
gen 15148
mp 1583 14663 15149
intro 15150
= 169 127
imp 15152 89
all 15153
imp 15154 89
imp 1566 14841
imp 15155 15156
all 15157
all 15158
imp 15159 89
all 15160
imp 15161 89
imp 1260 15162
all 15163
= 25 17
imp 15165 89
all 15166
imp 15167 89
spec 15163 5 2984
spec 92 5 2984
mp 15168 15169 15170
intro 15171
= 169 238
imp 15173 89
all 15174
imp 15175 89
imp 15176 15156
all 15177
all 15178
imp 15179 89
all 15180
imp 15181 89
imp 1383 15182
imp 15163 15183
all 15184
imp 1197 1520
all 15186
all 15187
imp 15188 89
all 15189
imp 15190 89
imp 10680 15191
ind 15163
= 0 300
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 298 15198
imp 15199 89
imp 13634 15200
imp 1197 15201
all 15202
all 15203
spec 15189 0 2984
= 169 17
imp 15206 89
all 15207
imp 15208 89
spec 181 5 2984
imp 97 13196
imp 10736 15211
spec 13209 0 13210
spec 15212 5 15213
mp 1197 15214 2984
spec 97 5 2984
mp 10680 15215 15216
mp 15209 15210 15217
intro 15218
dne 15219
intro 15220
intro 15221
gen 15222
gen 15223
mp 15204 15205 15224
intro 15225
intro 15226
mp 15192 15193 15227
mp 1260 2984 2984
= 169 241
imp 15230 89
all 15231
imp 15232 89
imp 1598 1478
imp 15233 15234
all 15235
all 15236
imp 15237 89
all 15238
imp 15239 89
imp 13911 89
all 15241
imp 1566 89
all 15243
imp 15244 89
= 584 300
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 298 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
all 15255
spec 1300 240 2984
spec 15256 127 15257
spec 15245 5 15258
imp 13972 14919
imp 1642 15260
all 15261
all 15262
imp 15263 89
all 15264
imp 15265 89
* 238 240
s 15267
= 169 15268
imp 15269 89
all 15270
imp 15271 89
* 1 15268
+ 15273 17
= 5 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 15272 15279
imp 15280 89
imp 15035 14919
imp 1551 15282
all 15283
all 15284
imp 15285 89
imp 15281 15286
imp 15287 89
imp 15288 89
all 15289
= 356 240
imp 15291 89
all 15292
imp 15293 89
= 59 525
imp 15295 89
all 15296
imp 15297 89
imp 11231 15298
imp 1225 15299
all 15300
* 241 525
s 15302
= 169 15303
imp 15304 89
all 15305
imp 15306 89
* 1 15303
+ 15308 17
= 5 15309
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 15307 15314
imp 15315 89
= 525 1591
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
imp 1589 15321
imp 15322 89
= 112 1591
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 1589 15328
imp 15329 89
imp 15323 15330
imp 1710 15331
all 15332
all 15333
imp 15334 89
imp 15316 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
imp 11231 15340
imp 15301 15341
imp 15294 15342
= 356 525
imp 15344 89
all 15345
imp 15346 89
= 59 608
imp 15348 89
all 15349
imp 15350 89
imp 1260 15351
imp 1225 15352
all 15353
= 5 14490
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 14489 15359
imp 15360 89
= 608 13965
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 13963 15366
imp 15367 89
= 112 13965
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
imp 13963 15373
imp 15374 89
imp 15368 15375
imp 1456 15376
all 15377
all 15378
imp 15379 89
imp 15361 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 14857 15385
imp 15354 15386
imp 15347 15387
all 15388
= 407 1464
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 1462 15394
imp 15395 89
imp 15396 1478
imp 1456 15397
all 15398
all 15399
imp 15400 89
imp 1452 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 1260 15406
imp 1445 15407
imp 1438 15408
all 15409
all 15410
spec 1494 5 2984
spec 15411 112 15412
spec 15389 17 15413
spec 15343 1 15414
mp 1324 15415 2984
= 8 608
imp 15417 89
all 15418
imp 15419 89
imp 15420 15298
imp 1225 15421
spec 15422 1 2984
mp 1225 15423 2984
= 128 525
imp 15425 89
all 15426
imp 15427 89
= 25 240
imp 15429 89
all 15430
imp 15431 89
imp 14719 108
imp 15432 15433
spec 125 1 2984
spec 124 112 15435
spec 15434 240 15436
mp 1328 15437 2984
mp 15428 15438 2984
mp 14857 15424 15439
intro 15440
intro 15441
gen 15442
mp 1335 15416 15443
= 9002 127
imp 15445 89
all 15446
imp 15447 89
imp 13192 108
imp 14112 15449
spec 124 525 15435
spec 15450 112 15451
* 238 608
s 15453
= 7 15454
imp 15455 89
all 15456
imp 15457 89
* 1 15454
+ 15459 5
= 407 15460
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15458 15465
imp 15466 89
= 8 407
imp 15468 89
all 15469
imp 15470 89
imp 15467 15471
= 8 584
imp 15473 89
all 15474
imp 15475 89
imp 1598 15476
all 15477
= 8 955
imp 15479 89
all 15480
imp 15481 89
imp 14478 15482
all 15483
all 15484
spec 1499 525 2984
spec 15485 240 15486
spec 15478 17 15487
spec 15472 1 15488
mp 13911 15489 2984
mp 15420 15452 15490
mp 15448 15491 2984
mp 1328 15444 15492
imp 13995 15330
imp 12670 15494
all 15495
all 15496
imp 15497 89
all 15498
imp 15499 89
spec 15498 1 2984
= 5 240
imp 15502 89
= 372 608
imp 15504 89
all 15505
imp 15506 89
= 525 14591
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 14590 15512
imp 15513 89
= 127 14591
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 14590 15519
imp 15520 89
imp 15514 15521
imp 15507 15522
= 240 13965
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 13963 15528
imp 15529 89
imp 15368 15530
imp 521 15531
all 15532
spec 15533 5 2984
spec 15523 1 15534
mp 1551 15535 2984
* 261 955
s 15537
= 7 15538
imp 15539 89
all 15540
imp 15541 89
* 1 15538
+ 15543 5
= 393 15544
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 15542 15549
imp 15550 89
imp 15551 15514
imp 15507 15552
imp 14019 15368
imp 521 15554
all 15555
spec 15556 5 2984
spec 15553 1 15557
mp 1551 15558 2984
mp 13972 15559 2984
mp 15035 15536 15560
intro 15561
spec 14115 240 14116
spec 14122 240 14123
mp 1642 15564 2984
mp 12191 15563 15565
mp 15503 15566 2984
mp 1551 15562 15567
mp 14919 2984 15568
intro 15569
* 6 407
s 15571
= 169 15572
imp 15573 89
all 15574
imp 15575 89
* 1 15572
+ 15577 17
= 127 15578
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
imp 15576 15583
imp 15584 89
subst 3439 5 240 2984 3476
* 526 584
s 15587
= 7 15588
imp 15589 89
all 15590
imp 15591 89
* 1 15588
+ 15593 5
= 955 15594
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 15592 15599
imp 15600 89
* 609 407
s 15602
= 7 15603
imp 15604 89
all 15605
imp 15606 89
* 1 15603
+ 15608 5
= 127 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 15607 15614
imp 15615 89
= 239 15588
imp 15617 89
all 15618
imp 15619 89
+ 15593 127
= 955 15621
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 15620 15626
imp 15627 89
* 609 955
s 15629
= 453 15630
imp 15631 89
all 15632
imp 15633 89
* 1 15630
+ 15635 240
= 393 15636
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15634 15641
imp 15642 89
= 7 15630
imp 15644 89
all 15645
imp 15646 89
+ 15635 5
= 393 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 15647 15653
imp 15654 89
imp 15655 11315
imp 15643 15656
* 846 393
s 15658
= 169 15659
imp 15660 89
all 15661
imp 15662 89
* 1 15659
+ 15664 17
= 902 15665
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 15663 15670
imp 15671 89
= 7 15659
imp 15673 89
all 15674
imp 15675 89
+ 15664 5
= 902 15677
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
imp 15676 15682
imp 15683 89
imp 15684 104
imp 15672 15685
all 15686
* 261 902
s 15688
= 169 15689
imp 15690 89
all 15691
imp 15692 89
* 1 15689
+ 15694 17
= 483 15695
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
imp 15693 15700
imp 15701 89
= 7 15689
imp 15703 89
all 15704
imp 15705 89
+ 15694 5
= 483 15707
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
imp 15706 15712
imp 15713 89
imp 15714 104
imp 15702 15715
all 15716
all 15717
= 409 329
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 327 15723
imp 15724 89
= 409 341
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 340 15730
imp 15731 89
imp 15732 104
imp 15725 15733
all 15734
all 15735
all 15736
spec 354 584 2984
spec 15737 407 15738
spec 15718 240 15739
spec 15687 112 15740
spec 15657 1 15741
mp 15628 15742 2984
mp 15601 15743 2984
subst 15616 112 1 15744 2984
intro 15745
* 6 955
s 15747
= 169 15748
imp 15749 89
all 15750
imp 15751 89
* 1 15748
+ 15753 17
= 393 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15752 15759
imp 15760 89
subst 12357 240 5 15586 12406
subst 15761 5 240 15762 2984
mp 15601 15746 15763
subst 15585 240 5 15586 15764
mp 14919 2984 15765
intro 15766
mp 15503 15570 15767
intro 15768
dne 15769
intro 15770
intro 15771
gen 15772
gen 15773
mp 15263 15501 15774
intro 15775
intro 15776
mp 15285 2984 2984
intro 15778
intro 15779
mp 15287 2984 15780
intro 15781
dne 15782
mp 15285 15777 15783
intro 15784
mp 15281 2984 2984
intro 15786
intro 15787
mp 15287 2984 15788
intro 15789
dne 15790
mp 15281 15785 15791
intro 15792
mp 15288 15793 2984
mp 15500 2984 15794
intro 15795
gen 15796
mp 15290 15493 15797
intro 15798
dne 15799
mp 15266 2984 15800
intro 15801
gen 15802
mp 15242 15259 15803
intro 15804
dne 15805
mp 15240 2984 15806
intro 15807
gen 15808
mp 15161 15229 15809
intro 15810
dne 15811
intro 15812
= 25 168
imp 15814 89
all 15815
imp 15816 89
imp 186 108
imp 15817 15818
spec 124 193 15435
spec 15819 17 15820
spec 102 1 2984
mp 102 15821 15822
mp 1383 15823 2984
mp 1260 15813 15824
intro 15825
intro 15826
gen 15827
mp 15185 15228 15828
mp 15164 15172 15829
intro 15830
intro 15831
intro 15832
gen 15833
gen 15834
gen 15835
gen 15836
mp 1533 15151 15837
intro 15838
mp 304 2984 2984
intro 15840
intro 15841
mp 306 2984 15842
intro 15843
dne 15844
+ 5 299
= 15846 127
spec 15430 299 2984
* 5 323
+ 17 15849
= 15850 1
subst 12410 127 300 2984 12559
spec 6776 299 6777
subst 15851 300 127 15852 15853
mp 15847 15848 15854
intro 15855
mp 15432 2984 15856
intro 15857
gen 15858
mp 303 15845 15859
intro 15860
dne 15861
intro 15862
gen 15863
gen 15864
gen 15865
gen 15866
mp 1500 15839 15867
intro 15868
= 7 127
imp 15870 89
all 15871
imp 15872 89
* 6 240
s 15874
* 15875 1
* 15268 17
s 15877
= 15876 15878
imp 15879 89
all 15880
imp 15881 89
imp 15873 15882
all 15883
imp 15884 89
all 15885
imp 204 1332
imp 1225 15887
all 15888
* 6 525
s 15890
* 15891 1
* 13898 17
s 15893
= 15892 15894
imp 15895 89
all 15896
imp 15897 89
imp 1383 15898
all 15899
imp 15900 89
all 15901
imp 15902 89
imp 15889 15903
imp 1324 15904
spec 1400 17 2984
spec 15905 5 15906
mp 1438 15907 2984
mp 1445 15908 2984
= 372 15268
imp 15910 89
all 15911
imp 15912 89
+ 15273 112
= 5 15914
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 15913 15919
imp 15920 89
imp 1566 14919
imp 1551 15922
all 15923
all 15924
imp 15925 89
imp 15921 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
* 323 5
s 15932
* 322 240
+ 15934 17
* 15933 15935
+ 240 15936
= 15937 329
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 327 15942
imp 15943 89
* 15303 112
s 15945
* 15302 608
+ 15947 127
* 15946 15948
+ 608 15949
= 15950 1464
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 1462 15955
imp 15956 89
imp 1471 15957
imp 1456 15958
all 15959
all 15960
imp 15961 89
imp 15944 15962
imp 15963 89
s 308
* 293 127
+ 15966 5
* 15965 15967
+ 127 15968
spec 15929 15969 2984
= 25 322
imp 15971 89
all 15972
imp 15973 89
imp 121 14121
spec 175 5 2984
spec 15975 293 15976
= 128 322
imp 15978 89
all 15979
imp 15980 89
= 25 127
imp 15982 89
all 15983
imp 15984 89
= 113 240
imp 15986 89
all 15987
imp 15988 89
imp 14719 121
imp 15989 15990
= 128 17
imp 15992 89
all 15993
imp 15994 89
imp 108 1504
imp 15995 15996
all 15997
spec 125 5 2984
spec 15998 112 15999
spec 15991 293 16000
mp 15985 16001 2984
+ 13800 1
= 16003 322
imp 16004 89
all 16005
imp 16006 89
= 128 13800
imp 16008 89
all 16009
imp 16010 89
* 51 240
= 402 16012
imp 16013 89
all 16014
imp 16015 89
+ 16012 1
= 16017 5
imp 16018 89
all 16019
imp 16020 89
imp 16021 14719
imp 16016 16022
= 853 17
imp 16024 89
all 16025
imp 16026 89
imp 108 14726
imp 16027 16028
all 16029
spec 125 112 2984
spec 16030 10568 16031
spec 16023 293 16032
= 112 10568
imp 11315 14719
spec 110 112 2984
spec 16035 10568 16036
= 1 13800
spec 56 112 2984
refl 10568
law 16040
subst 16038 10568 112 16039 16041
mp 16034 16037 16042
mp 16011 16033 16043
= 128 127
imp 16045 89
all 16046
imp 16047 89
= 16017 246
imp 16049 89
all 16050
imp 16051 89
imp 14719 16052
imp 12948 16053
= 356 241
imp 16055 89
all 16056
imp 16057 89
+ 10539 1
= 16059 1714
imp 16060 89
all 16061
imp 16062 89
imp 108 16063
imp 16058 16064
all 16065
= 16059 148
imp 16067 89
all 16068
imp 16069 89
imp 108 16070
imp 1438 16071
all 16072
all 16073
spec 157 51 2984
spec 16074 168 16075
spec 16066 112 16076
spec 16054 112 16077
mp 12944 16078 12957
spec 92 112 2984
mp 16048 16079 16080
mp 16007 16044 16081
mp 15981 16002 16082
mp 15974 15977 16083
mp 327 2984 16084
* 1 15967
+ 16086 127
* 16087 294
+ 16088 5
= 15969 16089
spec 15939 16087 2984
s 1415
* 16092 15935
+ 240 16093
* 1 15935
+ 16095 240
* 16096 323
+ 16097 17
= 16094 16098
* 15268 1
s 16100
* 15267 525
+ 16102 5
* 16101 16103
+ 525 16104
* 1 16103
+ 16106 525
* 16107 15268
+ 16108 5
= 16105 16109
all 16110
* 15303 1
s 16112
* 15302 17
+ 16114 5
* 16113 16115
+ 17 16116
* 1 16115
+ 16118 17
* 16119 15303
+ 16120 5
= 16117 16121
all 16122
all 16123
spec 1413 293 2984
spec 16124 127 16125
spec 16111 5 16126
spec 16099 1 16127
mp 16090 16091 16128
intro 16129
mp 15941 16085 16130
intro 16131
mp 15944 2984 16132
* 1458 1
= 16134 15949
imp 16135 89
all 16136
imp 16137 89
* 14453 1
= 16139 5
imp 16140 89
all 16141
imp 16142 89
+ 407 5
= 16144 14490
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 14489 16149
imp 16150 89
imp 16143 16151
imp 14497 16152
+ 16102 112
* 15878 16154
= 169 14499
imp 16156 89
all 16157
imp 16158 89
+ 14504 17
= 584 16160
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 16159 16165
imp 16166 89
* 14499 1
= 16168 5
imp 16169 89
all 16170
imp 16171 89
+ 584 5
= 16173 16160
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 16159 16178
imp 16179 89
imp 16172 16180
imp 16167 16181
all 16182
= 169 15043
imp 16184 89
all 16185
imp 16186 89
+ 15048 17
= 955 16188
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 16187 16193
imp 16194 89
* 15043 1
= 16196 5
imp 16197 89
all 16198
imp 16199 89
+ 955 5
= 16201 16188
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
imp 16187 16206
imp 16207 89
imp 16200 16208
imp 16195 16209
all 16210
all 16211
= 393 329
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 327 16217
imp 16218 89
+ 393 5
= 16220 329
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 327 16225
imp 16226 89
imp 1419 16227
imp 16219 16228
all 16229
all 16230
all 16231
spec 1433 525 2984
spec 16232 240 16233
spec 16212 5 16234
spec 16183 1 16235
spec 16153 16155 16236
mp 1471 16237 2984
= 16134 15946
imp 16239 89
all 16240
imp 16241 89
* 526 608
s 16243
* 16244 127
s 16245
= 16139 16246
imp 16247 89
all 16248
imp 16249 89
* 16246 5
= 16139 16251
imp 16252 89
all 16253
imp 16254 89
imp 16250 16255
= 16168 17
imp 16257 89
all 16258
imp 16259 89
= 16168 69
imp 16261 89
all 16262
imp 16263 89
imp 16260 16264
all 16265
spec 1245 15875 2984
spec 16266 15878 16267
spec 16256 16154 16268
= 7 525
imp 16270 89
all 16271
imp 16272 89
* 6 608
s 16274
* 16275 1
= 16276 16246
imp 16277 89
all 16278
imp 16279 89
imp 16273 16280
spec 16281 5 2984
mp 1456 16282 2984
mp 16242 16269 16283
mp 16138 16238 16284
intro 16285
intro 16286
gen 16287
gen 16288
mp 15961 16133 16289
intro 16290
mp 15964 15970 16291
intro 16292
mp 15931 2984 16293
intro 16294
gen 16295
mp 15886 15909 16296
intro 16297
dne 16298
intro 16299
intro 16300
intro 16301
gen 16302
gen 16303
gen 16304
gen 16305
mp 1495 15869 16306
intro 16307
mp 327 2984 2984
intro 16309
intro 16310
mp 335 2984 16311
intro 16312
dne 16313
mp 327 2984 16314
mp 333 2984 2984
intro 16316
intro 16317
mp 335 2984 16318
intro 16319
dne 16320
+ 525 17
= 16322 15914
imp 16323 89
all 16324
imp 16325 89
= 16100 17
imp 16327 89
all 16328
+ 15308 127
= 12155 16330
imp 16331 89
all 16332
imp 16333 89
* 8 15268
+ 16335 112
= 16322 16336
spec 16332 8 2984
* 18 15303
+ 16339 127
= 6844 16340
* 5 15268
+ 16342 112
subst 6627 525 16343 2984 6629
* 17 15303
+ 16345 127
+ 16346 1
= 16347 16340
* 15303 5
= 1 16349
refl 16100
law 16351
subst 16350 16100 17 2984 16352
subst 12850 17 16100 16353 12858
+ 16346 16349
= 16355 1
* 127 240
* 1 16357
* 5 16357
+ 11341 112
+ 16359 16360
+ 5 16361
+ 12354 16362
+ 16358 16363
+ 1 16364
= 1 16340
= 16340 1
+ 16359 11341
+ 5 16368
+ 12354 16369
+ 16358 16370
+ 1 16371
+ 16372 112
* 240 525
* 5 16374
* 17 16374
+ 16376 11343
+ 17 16377
+ 2199 16378
+ 16375 16379
+ 5 16380
+ 16381 127
= 16382 1
+ 16371 112
+ 1 16384
+ 16380 127
+ 5 16386
= 16387 8
= 16386 1
+ 16370 112
+ 16358 16390
+ 16379 127
+ 16375 16392
+ 16375 1
= 16393 16394
= 16392 1
+ 16369 112
+ 12354 16397
+ 16378 127
+ 2199 16399
+ 2199 1
= 16400 16401
= 16399 1
+ 16368 112
+ 5 16404
+ 16377 127
+ 17 16406
= 16407 25
+ 16377 1
+ 11343 1
+ 16376 16410
= 16409 16411
* 525 608
* 112 16413
+ 16414 5
+ 16415 1
+ 16414 8
= 16416 16417
all 16418
spec 23 16359 2984
spec 16419 11341 16420
spec 16412 112 16421
refl 16405
law 16423
subst 16408 16404 16361 16422 16424
+ 16378 1
+ 17 16409
= 16426 16427
+ 112 8
= 159 16429
all 16430
spec 23 5 2984
spec 16431 16368 16432
spec 16428 112 16433
subst 16403 16405 16362 16425 16434
refl 16398
law 16436
subst 16402 16397 16362 16435 16437
+ 16379 1
+ 2199 16426
= 16439 16440
+ 12073 5
+ 16442 1
+ 12073 8
= 16443 16444
all 16445
spec 23 12354 2984
spec 16446 16369 16447
spec 16441 112 16448
subst 16396 16398 16363 16438 16449
refl 16391
law 16451
subst 16395 16390 16363 16450 16452
+ 16380 1
+ 16375 16439
= 16454 16455
* 17 16413
+ 16457 5
+ 16458 1
+ 16457 8
= 16459 16460
all 16461
spec 23 16358 2984
spec 16462 16370 16463
spec 16456 112 16464
subst 16389 16391 16364 16453 16465
refl 16385
law 16467
subst 16388 16384 16364 16466 16468
+ 16381 1
+ 5 16454
= 16470 16471
spec 23 1 2984
spec 22 16371 16473
spec 16472 112 16474
subst 16383 16385 16365 16469 16475
= 16340 6701
= 16339 1
+ 16357 240
+ 51 16479
* 13 16480
+ 16374 525
+ 51 16482
* 6739 16483
= 16484 1
+ 16358 12354
+ 1 16486
+ 16487 16369
+ 16375 2199
+ 5 16489
+ 16490 16378
= 16491 1
+ 16486 16369
+ 1 16493
+ 16489 16378
+ 5 16495
= 16496 8
+ 16489 1
+ 16375 16401
= 16498 16499
spec 16462 12354 16463
spec 16500 16369 16501
refl 16494
law 16503
subst 16497 16493 16371 16502 16504
+ 16490 1
+ 5 16498
= 16506 16507
spec 22 16486 16473
spec 16508 16369 16509
subst 16492 16494 16372 16505 16510
* 1 16480
* 5 16480
+ 16512 16513
* 5 16483
* 17 16483
+ 16515 16516
= 16517 1
+ 16487 16513
+ 16490 16516
= 16520 16506
= 16516 1
* 5 51
* 5 16479
+ 16523 16524
* 17 51
* 17 16482
+ 16526 16527
= 16528 1
+ 5 16524
+ 17 16527
= 16531 25
+ 16374 1
* 17 16533
+ 16376 70
= 16534 16535
* 112 8
+ 148 1234
= 16537 16538
all 16539
spec 74 5 2984
spec 16540 16357 16541
spec 16536 240 16542
refl 16530
law 16544
subst 16532 16524 16368 16543 16545
+ 1 16527
= 16528 16547
spec 53 5 2984
refl 16525
law 16550
subst 16548 16523 5 16549 16551
subst 16529 16530 16369 16546 16552
* 17 356
+ 16526 70
= 16554 16555
spec 16540 51 16541
spec 16556 16479 16557
subst 16522 16525 16369 16553 16558
refl 16519
law 16560
subst 16521 16513 16369 16559 16561
+ 1 16516
= 16517 16563
= 16515 1
* 1 16479
+ 52 16566
* 5 16482
+ 16523 16568
= 16569 1
+ 1 16566
+ 5 16568
= 16572 8
* 5 16533
+ 16375 59
= 16574 16575
spec 74 1 2984
spec 73 16357 16577
spec 16576 240 16578
refl 16571
law 16580
subst 16573 16566 16486 16579 16581
+ 1 16568
= 16569 16583
refl 16567
law 16585
subst 16584 52 1 10962 16586
subst 16570 16571 16487 16582 16587
* 5 356
+ 16523 59
= 16589 16590
spec 73 51 16577
spec 16591 16479 16592
subst 16565 16567 16487 16588 16593
refl 16514
law 16595
subst 16564 16512 16487 16594 16596
subst 16518 16519 16488 16562 16597
* 6739 1
+ 59 70
= 16599 16600
spec 80 1 2984
spec 79 5 16602
spec 16601 16480 16603
subst 16485 16514 16488 16598 16604
subst 16485 16488 16372 16511 16605
* 13 15268
* 6739 15303
= 16608 16599
= 15303 1
+ 16479 51
+ 16482 51
= 16612 1
+ 51 240
+ 16357 16614
+ 16374 356
+ 51 16533
= 16616 16617
+ 16413 8
+ 16413 1
+ 5 16620
= 16619 16621
all 16622
spec 34 16357 2984
spec 16623 51 16624
spec 16618 240 16625
+ 240 51
+ 16357 16627
+ 525 51
+ 16374 16629
= 16630 16533
+ 1 525
= 853 16632
spec 15 240 2984
spec 16633 51 16634
refl 16628
law 16636
subst 16631 16627 16614 16635 16637
+ 16482 1
+ 16374 853
= 16639 16640
+ 16413 5
+ 16642 1
= 16643 16619
all 16644
spec 23 16357 2984
spec 16645 240 16646
spec 16641 51 16647
subst 16613 16628 16615 16638 16648
subst 16613 16615 16480 16626 16649
s 16479
= 1 16612
+ 16479 0
s 16653
+ 16482 0
s 16655
= 16656 193
add0 16479
law 16658
refl 16654
law 16660
subst 16657 16653 16479 16659 16661
addS 16479 0
law 16663
subst 16613 16654 16651 16662 16664
refl 16611
law 16666
subst 16652 16611 16651 16665 16667
= 15303 193
= 15302 1
+ 51 127
* 16671 240
* 16614 525
= 16673 1
+ 240 16357
spec 16633 16357 16634
+ 16012 16357
* 51 525
+ 16678 16374
+ 1 16374
= 16679 16680
spec 56 240 2984
refl 16677
law 16683
subst 16681 16012 240 16682 16684
* 16614 1
+ 55 9083
= 16686 16687
+ 51 5
* 16689 1
+ 55 59
= 16690 16691
all 16692
spec 80 51 2984
spec 16693 127 16694
spec 16688 240 16695
subst 16674 16677 16675 16685 16696
subst 16674 16675 16479 16676 16697
= 15302 11334
= 241 1
+ 127 51
= 402 7994
spec 15 127 2984
spec 16702 51 16703
= 1 16627
= 16627 1
+ 127 0
s 16707
+ 240 0
s 16709
= 16710 193
add0 127
law 16712
refl 16708
law 16714
subst 16711 16707 127 16713 16715
addS 127 0
law 16717
subst 16706 16708 238 16716 16718
refl 16701
law 16720
subst 16705 16701 238 16719 16721
subst 16700 16701 16671 16704 16722
refl 15267
law 16724
subst 16699 238 16671 16723 16725
subst 16670 16672 16479 16698 16726
refl 15268
law 16728
subst 16669 15267 16479 16727 16729
subst 16610 16651 16611 16668 16730
subst 16610 16611 16480 16650 16731
refl 16607
law 16733
subst 16609 15268 16480 16732 16734
= 16339 15308
refl 16335
law 16737
subst 16736 8 13 6778 16738
subst 16478 16607 16481 16735 16739
subst 16478 16481 16372 16606 16740
refl 16336
law 16742
subst 16477 16335 16372 16741 16743
subst 16367 16373 16365 16476 16744
subst 16366 16336 16365 16745 16743
+ 16362 16487
+ 11343 127
+ 16376 16748
+ 17 16749
+ 16750 16490
= 16751 1
+ 12354 16361
+ 16358 16753
+ 1 16754
+ 5 16755
+ 2199 16749
+ 16375 16757
+ 5 16758
+ 17 16759
= 16760 1
+ 5 16754
+ 1 16762
+ 17 16758
+ 5 16764
= 16765 8
= 16764 1
+ 5 16753
+ 16358 16768
+ 17 16757
+ 16375 16770
= 16771 16394
+ 17 16401
+ 2199 25
= 16773 16774
+ 5 113
= 16429 16776
all 16777
spec 34 5 2984
spec 16778 12354 16779
spec 16775 16361 16780
refl 16769
law 16782
subst 16772 16768 16363 16781 16783
+ 17 16394
+ 16375 25
= 16785 16786
spec 16778 16358 16779
spec 16787 16753 16788
subst 16767 16769 16364 16784 16789
refl 16763
law 16791
subst 16766 16762 16364 16790 16792
spec 16778 1 16779
spec 32 16754 16794
subst 16761 16763 16365 16793 16795
+ 16361 16487
+ 5 16797
+ 16749 16490
+ 17 16799
= 16800 25
= 16799 1
+ 12354 16360
+ 16358 16803
+ 1 16804
+ 16359 16805
+ 2199 16748
+ 16375 16807
+ 5 16808
+ 16376 16809
= 16810 1
+ 16359 16804
+ 1 16812
+ 16376 16808
+ 5 16814
= 16815 8
= 16814 1
+ 16359 16803
+ 16358 16818
+ 16376 16807
+ 16375 16820
= 16821 16394
+ 16376 16401
+ 16376 1
+ 2199 16824
= 16823 16825
+ 16414 1
+ 5 16827
= 16417 16828
all 16829
spec 34 16359 2984
spec 16830 12354 16831
spec 16826 16360 16832
refl 16819
law 16834
subst 16822 16818 16753 16833 16835
+ 16376 16394
+ 16375 16824
= 16837 16838
spec 16830 16358 16831
spec 16839 16803 16840
subst 16817 16819 16754 16836 16841
refl 16813
law 16843
subst 16816 16812 16754 16842 16844
+ 16376 8
+ 5 16824
= 16846 16847
spec 16830 1 16831
spec 16848 16804 16849
subst 16811 16813 16755 16845 16850
+ 16360 16487
+ 16359 16852
+ 16748 16490
+ 16376 16854
= 16855 16824
= 16854 1
+ 12354 112
+ 16358 16858
+ 1 16859
+ 11341 16860
+ 2199 127
+ 16375 16862
+ 5 16863
+ 11343 16864
= 16865 1
+ 11341 16859
+ 1 16867
+ 11343 16863
+ 5 16869
= 16870 8
= 16869 1
+ 11341 16858
+ 16358 16873
+ 11343 16862
+ 16375 16875
= 16876 16394
+ 11343 16401
+ 2199 16410
= 16878 16879
* 112 608
+ 16881 8
+ 16881 1
+ 5 16883
= 16882 16884
all 16885
spec 34 11341 2984
spec 16886 12354 16887
spec 16880 112 16888
refl 16874
law 16890
subst 16877 16873 16803 16889 16891
+ 11343 16394
+ 16375 16410
= 16893 16894
spec 16886 16358 16887
spec 16895 16858 16896
subst 16872 16874 16804 16892 16897
refl 16868
law 16899
subst 16871 16867 16804 16898 16900
+ 11343 8
+ 5 16410
= 16902 16903
spec 16886 1 16887
spec 16904 16859 16905
subst 16866 16868 16805 16901 16906
+ 112 16487
+ 11341 16908
+ 127 16490
+ 11343 16910
= 16911 16410
= 16910 1
+ 112 16486
+ 1 16914
+ 127 16489
+ 5 16916
= 16917 8
= 16916 1
+ 112 12354
+ 16358 16920
+ 127 2199
+ 16375 16922
= 16923 16394
spec 6702 12354 6703
refl 16921
law 16926
subst 16924 16920 16858 16925 16927
+ 127 16394
+ 16375 128
= 16929 16930
spec 6714 16358 6715
spec 16931 12354 16932
subst 16919 16921 16859 16928 16933
refl 16915
law 16935
subst 16918 16914 16859 16934 16936
spec 6714 1 6715
spec 6676 16486 16938
subst 16913 16915 16860 16937 16939
refl 16909
law 16941
subst 16912 16908 16860 16940 16942
+ 16748 1
+ 11343 128
= 16944 16945
+ 16881 5
+ 16947 1
= 16948 16882
all 16949
spec 23 11341 2984
spec 16950 112 16951
spec 16946 16487 16952
subst 16857 16909 16861 16943 16953
subst 16857 16861 16805 16907 16954
refl 16853
law 16956
subst 16856 16852 16805 16955 16957
+ 16749 1
+ 16376 16944
= 16959 16960
spec 16419 16360 16420
spec 16961 16487 16962
subst 16802 16853 16806 16958 16963
subst 16802 16806 16755 16851 16964
refl 16798
law 16966
subst 16801 16797 16755 16965 16967
+ 16750 1
+ 17 16959
= 16969 16970
spec 16431 16361 16432
spec 16971 16487 16972
subst 16752 16798 16756 16968 16973
subst 16752 16756 16365 16796 16974
+ 16362 16100
+ 16750 16349
= 16977 16969
= 16349 1
* 16480 1
* 16483 5
= 16981 1
* 16479 1
+ 55 16983
* 16482 5
+ 357 16985
= 16986 1
+ 1 16983
+ 5 16985
= 16989 8
= 16985 1
* 16357 1
+ 16992 9083
* 16374 5
+ 16994 12079
= 16995 1
+ 16358 9083
+ 16375 12079
= 16998 16394
spec 11335 1 11336
refl 16997
law 17001
subst 16999 9083 12354 17000 17002
+ 1 12079
= 16995 17004
= 16994 1
* 127 12354
* 240 2199
= 17008 1
* 1 127
* 17010 240
* 11341 1
* 5 9083
= 17012 17013
spec 86 1 2984
spec 85 127 17015
spec 17014 240 17016
* 2571 240
* 4676 525
= 17019 11334
= 9083 12354
spec 66 127 2984
spec 17021 1 17022
refl 17018
law 17024
subst 17020 2571 17010 17023 17025
= 1 17019
* 4676 1
* 240 59
= 17028 17029
* 12079 1
* 525 59
= 17031 17032
all 17033
spec 86 127 2984
spec 17034 1 17035
spec 17030 240 17036
subst 17027 17018 17007 17037 17025
subst 17009 17018 17011 17026 17038
subst 17009 17011 16358 17017 17039
* 127 9083
* 240 12079
= 17042 9083
refl 17041
law 17044
subst 17043 9083 12354 17000 17045
* 16374 1
* 240 9240
= 17047 17048
spec 17034 240 17035
spec 17049 1 17050
subst 17006 17041 17007 17046 17051
subst 17006 17007 16358 17040 17052
refl 16993
law 17054
subst 17005 16992 16358 17053 17055
subst 16996 16997 16486 17003 17056
* 16482 1
+ 17047 9240
= 17058 17059
* 16642 1
* 16413 1
+ 17062 59
= 17061 17063
all 17064
spec 80 16357 2984
spec 17065 240 17066
spec 17060 1 17067
subst 16991 16993 16486 17057 17068
refl 16988
law 17070
subst 16990 16983 16486 17069 17071
+ 1 16985
= 16986 17073
refl 16984
law 17075
subst 17074 55 1 10964 17076
subst 16987 16988 16487 17072 17077
* 16483 1
+ 55 17058
= 17079 17080
spec 16693 16479 16694
spec 17081 1 17082
subst 16982 16984 16487 17078 17083
= 16349 64
subst 17085 15268 16480 16732 16352
subst 16979 16980 16487 17084 17086
refl 16976
law 17088
subst 16978 16100 16487 17087 17089
+ 1 16349
= 16355 17091
= 16346 1
= 16346 6701
= 16345 1
= 16345 70
refl 16342
law 17097
subst 17096 15268 16480 16732 17098
subst 17095 16513 16369 16559 17099
refl 16343
law 17101
subst 17094 16342 16369 17100 17102
subst 17093 16397 16362 16435 17103
+ 16343 16100
refl 17105
law 17106
subst 17092 16343 16362 17104 17107
subst 16356 16976 16747 17090 17108
subst 16356 16747 16365 16975 17109
subst 16356 16365 16336 16746 17110
subst 16348 16100 17 16354 17111
subst 16341 16343 525 16344 17112
mp 16337 16338 17113
intro 17114
mp 16334 2984 17115
intro 17116
gen 17117
mp 16329 2984 17118
intro 17119
dne 17120
mp 16326 2984 17121
intro 17122
gen 17123
mp 332 16321 17124
intro 17125
dne 17126
mp 1424 16315 17127
intro 17128
intro 17129
intro 17130
gen 17131
gen 17132
gen 17133
gen 17134
gen 17135
mp 1434 16308 17136
intro 17137
+ 12263 17
* 1534 17139
+ 112 17140
= 17141 1
* 5 112
* 1 17143
* 1 11326
* 112 112
* 17 17146
* 1 17147
+ 17 11326
+ 5 17149
+ 17148 17150
+ 17145 17151
+ 17144 17152
+ 64 17153
* 5 17139
+ 17155 112
* 17156 238
+ 17157 17
= 1 17158
= 17158 1
+ 17148 17149
+ 17145 17161
+ 17144 17162
+ 64 17163
+ 17164 5
* 17 127
* 5 17166
* 112 127
* 5 17168
* 127 127
* 112 17170
* 5 17171
+ 112 17168
+ 17172 17173
+ 17169 17174
+ 17167 17175
+ 11324 17176
+ 17177 17
= 17178 1
+ 17163 5
+ 64 17180
+ 17176 17
+ 11324 17182
+ 11324 1
= 17183 17184
= 17182 1
+ 17162 5
+ 17144 17187
+ 17175 17
+ 17167 17189
+ 17167 1
= 17190 17191
= 17189 1
+ 17161 5
+ 17145 17194
+ 17174 17
+ 17169 17196
+ 17169 1
= 17197 17198
= 17196 1
+ 17149 5
+ 17148 17201
+ 17173 17
+ 17172 17203
+ 17172 1
= 17204 17205
= 17203 1
+ 5 11326
+ 17 17208
+ 112 25
+ 17 113
= 17210 17211
spec 6677 5 6678
spec 17212 11326 17213
+ 11326 5
+ 17 17215
+ 17168 17
+ 112 17217
= 17218 113
+ 17168 1
+ 1 17168
= 17220 17221
spec 15 11326 2984
spec 17222 5 17223
refl 17216
law 17225
subst 17219 17215 17208 17224 17226
+ 17173 1
+ 112 17220
= 17228 17229
spec 6728 11326 6729
spec 17230 5 17231
subst 17207 17216 17209 17227 17232
subst 17207 17209 17150 17214 17233
refl 17202
law 17235
subst 17206 17201 17150 17234 17236
+ 17174 1
+ 17172 17228
= 17238 17239
* 240 240
* 127 17241
* 17 17242
+ 17243 5
+ 17244 1
+ 17243 8
= 17245 17246
all 17247
spec 23 17148 2984
spec 17248 17149 17249
spec 17240 5 17250
subst 17200 17202 17151 17237 17251
refl 17195
law 17253
subst 17199 17194 17151 17252 17254
+ 17175 1
+ 17169 17238
= 17256 17257
* 17 16357
+ 17259 5
+ 17260 1
+ 17259 8
= 17261 17262
all 17263
spec 23 17145 2984
spec 17264 17161 17265
spec 17258 5 17266
subst 17193 17195 17152 17255 17267
refl 17188
law 17269
subst 17192 17187 17152 17268 17270
+ 17176 1
+ 17167 17256
= 17272 17273
* 112 240
* 17 17275
+ 17276 5
+ 17277 1
+ 17276 8
= 17278 17279
all 17280
spec 23 17144 2984
spec 17281 17162 17282
spec 17274 5 17283
subst 17186 17188 17153 17271 17284
refl 17181
law 17286
subst 17185 17180 17153 17285 17287
+ 17177 1
+ 11324 17272
= 17289 17290
+ 17215 1
+ 11326 8
= 17292 17293
all 17294
spec 23 64 2984
spec 17295 17163 17296
spec 17291 5 17297
subst 17179 17181 17154 17288 17298
= 17158 42
= 17157 1
+ 17145 17
+ 64 17302
+ 51 112
* 17303 17304
+ 17169 112
+ 11324 17306
* 17307 16671
= 17308 1
+ 64 17144
+ 17310 17162
+ 11324 17167
+ 17312 1
+ 11324 17191
= 17313 17314
spec 17295 17144 17296
spec 17315 17162 17316
* 64 17304
* 17302 17304
+ 17318 17319
* 11324 16671
* 17306 16671
+ 17321 17322
= 17323 1
+ 17310 17319
+ 17312 17322
= 17326 17313
= 17322 1
+ 17145 17148
+ 17329 17149
+ 17169 17172
+ 17331 1
+ 17169 17205
= 17332 17333
spec 17264 17148 17265
spec 17334 17149 17335
* 17145 17304
* 17 17304
+ 17337 17338
* 17169 16671
* 112 16671
+ 17340 17341
= 17342 1
+ 17329 17338
+ 17331 17341
= 17345 17332
= 17341 1
+ 16526 11326
* 112 51
+ 17349 17168
= 17350 17221
spec 53 17 2984
refl 17348
law 17353
subst 17351 16526 17 17352 17354
* 112 356
+ 17349 1234
= 17356 17357
* 127 8
* 127 5
+ 17360 2571
= 17359 17361
all 17362
spec 74 17 2984
spec 17363 51 17364
spec 17358 112 17365
subst 17347 17348 17149 17355 17366
refl 17344
law 17368
subst 17346 17338 17149 17367 17369
+ 1 17341
= 17342 17371
= 17340 1
* 17145 51
* 17145 112
+ 17374 17375
* 17169 51
* 17169 127
+ 17377 17378
= 17379 1
+ 17145 17375
+ 17169 17378
= 17382 17198
= 17378 1
* 11326 112
* 1 17385
* 17168 127
* 5 17387
= 17388 59
* 17168 1
* 112 2571
= 17390 17391
* 17360 1
* 127 59
= 17393 17394
all 17395
spec 86 17 2984
spec 17396 112 17397
spec 17392 112 17398
refl 17386
law 17400
subst 17389 17385 17147 17399 17401
* 17169 1
* 5 17390
= 17403 17404
spec 85 11326 17015
spec 17405 112 17406
subst 17384 17386 17148 17402 17407
refl 17381
law 17409
subst 17383 17375 17148 17408 17410
+ 1 17378
= 17379 17412
spec 53 17145 2984
refl 17376
law 17415
subst 17413 17374 17145 17414 17416
subst 17380 17381 17329 17411 17417
* 17169 356
+ 17377 17403
= 17419 17420
* 17259 8
* 17259 5
* 17259 1
+ 17423 17424
= 17422 17425
all 17426
spec 74 17145 2984
spec 17427 51 17428
spec 17421 112 17429
subst 17373 17376 17329 17418 17430
refl 17339
law 17432
subst 17372 17337 17329 17431 17433
subst 17343 17344 17330 17370 17434
* 17306 1
+ 17403 1234
= 17436 17437
* 17260 1
+ 17424 59
= 17439 17440
all 17441
spec 80 17145 2984
spec 17442 17 17443
spec 17438 17304 17444
subst 17328 17339 17330 17435 17445
subst 17328 17330 17162 17336 17446
refl 17325
law 17448
subst 17327 17319 17162 17447 17449
+ 1 17322
= 17323 17451
= 17321 1
* 64 51
* 64 112
+ 17454 17455
* 11324 51
* 11324 127
+ 17457 17458
= 17459 1
+ 64 17455
+ 11324 17458
= 17462 17184
* 11324 1
* 5 70
= 17464 17465
spec 85 5 17015
spec 17466 112 17467
refl 17461
law 17469
subst 17463 17455 17144 17468 17470
+ 1 17458
= 17459 17472
spec 53 64 2984
refl 17456
law 17475
subst 17473 17454 64 17474 17476
subst 17460 17461 17310 17471 17477
* 11324 356
+ 17457 17464
= 17479 17480
* 11326 8
* 11326 5
+ 17483 11388
= 17482 17484
all 17485
spec 74 64 2984
spec 17486 51 17487
spec 17481 112 17488
subst 17453 17456 17310 17478 17489
refl 17320
law 17491
subst 17452 17318 17310 17490 17492
subst 17324 17325 17311 17450 17493
* 17307 1
+ 17464 17436
= 17495 17496
* 17215 1
+ 11388 59
= 17498 17499
all 17500
spec 80 64 2984
spec 17501 17302 17502
spec 17497 17304 17503
subst 17309 17320 17311 17494 17504
subst 17309 17311 17164 17317 17505
* 17303 261
* 17307 238
= 17508 17495
= 238 1
+ 112 51
spec 6702 51 6703
= 1 16701
= 16701 1
+ 112 0
s 17515
= 16708 193
add0 112
law 17518
refl 17516
law 17520
subst 17517 17515 112 17519 17521
addS 112 0
law 17523
subst 17514 17516 261 17522 17524
refl 17511
law 17526
subst 17513 17511 261 17525 17527
subst 17510 17511 17304 17512 17528
refl 17507
law 17530
subst 17509 261 17304 17529 17531
* 1 238
= 17157 17533
= 17156 1
+ 64 17145
+ 17536 17
+ 11324 17169
+ 17538 1
+ 11324 17198
= 17539 17540
spec 17295 17145 17296
spec 17541 17 17542
= 17156 6844
= 17155 1
* 1 17208
* 5 25
+ 11324 59
= 17547 17548
spec 73 5 16577
spec 17549 11326 17550
= 17155 59
= 17139 1
= 17139 42
= 2571 17010
spec 66 112 2984
spec 17555 17 17556
refl 1403
law 17558
subst 17554 1313 11326 17557 17559
subst 17553 17215 17208 17224 17560
refl 1406
law 17562
subst 17552 1403 17208 17561 17563
subst 17545 17546 17536 17551 17564
refl 1407
law 17566
subst 17544 1406 17536 17565 17567
subst 17535 17537 17303 17543 17568
refl 1408
law 17570
subst 17534 1407 17303 17569 17571
subst 17301 17507 17305 17532 17572
subst 17301 17305 17164 17506 17573
refl 1409
law 17575
subst 17300 1408 17164 17574 17576
subst 17160 17165 17154 17299 17577
subst 17159 1409 17154 17578 17576
+ 17148 17208
+ 17145 17580
+ 17144 17581
+ 64 17582
+ 17 17583
+ 17 17168
+ 17172 17585
+ 17169 17586
+ 17167 17587
+ 11324 17588
+ 112 17589
= 17590 1
+ 17 17582
+ 64 17592
+ 112 17588
+ 11324 17594
= 17595 17184
= 17594 1
+ 17 17581
+ 17144 17598
+ 112 17587
+ 17167 17600
= 17601 17191
= 17600 1
+ 17 17580
+ 17145 17604
+ 112 17586
+ 17169 17606
= 17607 17198
= 17606 1
+ 17148 17209
+ 112 17585
+ 17172 17611
= 17612 17205
refl 17610
law 17614
subst 17613 17209 17150 17214 17615
+ 112 17205
+ 17172 113
= 17617 17618
spec 6677 17148 6678
spec 17619 17208 17620
subst 17609 17610 17151 17616 17621
refl 17605
law 17623
subst 17608 17604 17151 17622 17624
+ 112 17198
+ 17169 113
= 17626 17627
spec 6677 17145 6678
spec 17628 17580 17629
subst 17603 17605 17152 17625 17630
refl 17599
law 17632
subst 17602 17598 17152 17631 17633
+ 112 17191
+ 17167 113
= 17635 17636
spec 6677 17144 6678
spec 17637 17581 17638
subst 17597 17599 17153 17634 17639
refl 17593
law 17641
subst 17596 17592 17153 17640 17642
+ 112 17184
+ 11324 113
= 17644 17645
spec 6677 64 6678
spec 17646 17582 17647
subst 17591 17593 17154 17643 17648
= 17141 113
= 17140 1
+ 1 11356
+ 51 17652
* 17653 17208
* 5 127
+ 5 17655
+ 51 17656
* 17657 17585
= 17658 1
+ 17144 17329
+ 64 17660
+ 17208 17661
+ 17167 17331
+ 11324 17663
+ 17585 17664
= 17665 1
+ 17148 11326
+ 17145 17667
+ 17144 17668
+ 64 17669
+ 5 17670
+ 17172 17168
+ 17169 17672
+ 17167 17673
+ 11324 17674
+ 17 17675
= 17676 1
+ 5 17669
+ 64 17678
+ 17 17674
+ 11324 17680
= 17681 17184
= 17680 1
+ 5 17668
+ 17144 17684
+ 17 17673
+ 17167 17686
= 17687 17191
= 17686 1
+ 5 17667
+ 17145 17690
+ 17 17672
+ 17169 17692
= 17693 17198
+ 17 17205
+ 17172 25
= 17695 17696
spec 16778 17148 16779
spec 17697 11326 17698
refl 17691
law 17700
subst 17694 17690 17580 17699 17701
+ 17 17198
+ 17169 25
= 17703 17704
spec 16778 17145 16779
spec 17705 17667 17706
subst 17689 17691 17581 17702 17707
refl 17685
law 17709
subst 17688 17684 17581 17708 17710
+ 17 17191
+ 17167 25
= 17712 17713
spec 16778 17144 16779
spec 17714 17668 17715
subst 17683 17685 17582 17711 17716
refl 17679
law 17718
subst 17682 17678 17582 17717 17719
+ 17 17184
+ 11324 25
= 17721 17722
spec 16778 64 16779
spec 17723 17669 17724
subst 17677 17679 17583 17720 17725
+ 11326 17661
+ 5 17727
+ 17168 17664
+ 17 17729
= 17730 25
= 17729 1
+ 11326 17660
+ 64 17733
+ 17168 17663
+ 11324 17735
= 17736 17184
= 17735 1
+ 11326 17329
+ 17144 17739
+ 17168 17331
+ 17167 17741
= 17742 17191
= 17741 1
+ 11326 17148
+ 17145 17745
+ 17168 17172
+ 17169 17747
= 17748 17198
spec 17222 17148 17223
refl 17746
law 17751
subst 17749 17745 17667 17750 17752
+ 17168 17198
+ 17169 17220
= 17754 17755
+ 16357 8
+ 16357 1
+ 5 17758
= 17757 17759
all 17760
spec 34 11326 2984
spec 17761 17145 17762
spec 17756 17148 17763
subst 17744 17746 17668 17753 17764
refl 17740
law 17766
subst 17743 17739 17668 17765 17767
+ 17168 17191
+ 17167 17220
= 17769 17770
spec 17761 17144 17762
spec 17771 17329 17772
subst 17738 17740 17669 17768 17773
refl 17734
law 17775
subst 17737 17733 17669 17774 17776
+ 17168 17184
+ 11324 17220
= 17778 17779
spec 17761 64 17762
spec 17780 17660 17781
subst 17732 17734 17670 17777 17782
refl 17728
law 17784
subst 17731 17727 17670 17783 17785
+ 17585 1
+ 17 17220
= 17787 17788
spec 16431 11326 16432
spec 17789 17661 17790
subst 17666 17728 17671 17786 17791
subst 17666 17671 17583 17726 17792
* 51 17208
* 17652 17208
+ 17794 17795
* 51 17585
* 17656 17585
+ 17797 17798
= 17799 1
+ 17208 17795
+ 17585 17798
= 17802 17787
= 17798 1
+ 17144 17148
+ 17536 17805
+ 17167 17172
+ 17538 17807
= 17808 1
+ 17145 17805
+ 64 17810
+ 17169 17807
+ 11324 17812
= 17813 17184
+ 17169 17191
+ 17167 17198
= 17815 17816
+ 17259 1
+ 5 17818
= 17262 17819
all 17820
spec 34 17145 2984
spec 17821 17144 17822
spec 17817 17148 17823
refl 17811
law 17825
subst 17814 17810 17660 17824 17826
spec 17541 17805 17542
subst 17809 17811 17661 17827 17828
* 11356 17208
+ 17546 17830
* 5 17585
* 17655 17585
+ 17832 17833
= 17834 1
+ 17536 17830
+ 17538 17833
= 17837 17539
= 17833 1
* 11356 5
* 11356 11326
+ 17840 17841
* 17655 17
* 17655 17168
+ 17843 17844
= 17845 1
+ 17144 17841
+ 17167 17844
= 17848 17191
= 17844 1
* 112 11326
* 1 17851
* 127 17168
* 5 17853
= 17854 59
= 17853 1
* 1313 112
* 12263 127
= 17858 17010
refl 17857
law 17860
subst 17859 1313 11326 17557 17861
= 1 17858
* 12263 1
* 127 1234
= 17864 17865
all 17030
spec 86 112 2984
spec 17867 17 17868
spec 17866 112 17869
subst 17863 17857 17851 17870 17861
subst 17856 17857 17385 17862 17871
subst 17856 17385 17147 17399 17872
refl 17852
law 17874
subst 17855 17851 17147 17873 17875
* 17655 1
* 5 2571
= 17877 17878
spec 85 112 17015
spec 17879 11326 17880
subst 17850 17852 17148 17876 17881
refl 17847
law 17883
subst 17849 17841 17148 17882 17884
+ 1 17844
= 17845 17886
= 17843 1
* 1 148
* 5 146
= 17890 59
spec 17555 5 17556
refl 17889
law 17893
subst 17891 148 17143 17892 17894
spec 17879 5 17880
subst 17888 17889 17144 17895 17896
refl 17842
law 17898
subst 17887 17840 17144 17897 17899
subst 17846 17847 17805 17885 17900
* 17655 25
+ 17843 17877
= 17902 17903
* 11319 8
* 11319 5
* 11319 1
+ 17906 17907
= 17905 17908
all 17909
spec 74 11356 2984
spec 17910 5 17911
spec 17904 11326 17912
subst 17839 17842 17805 17901 17913
refl 17836
law 17915
subst 17838 17830 17805 17914 17916
+ 1 17833
= 17834 17918
refl 17831
law 17920
subst 17919 17546 17536 17551 17921
subst 17835 17836 17806 17917 17922
* 17656 1
+ 59 17877
= 17924 17925
spec 79 11356 16602
spec 17926 17208 17927
subst 17804 17831 17806 17923 17928
subst 17804 17806 17661 17829 17929
refl 17801
law 17931
subst 17803 17795 17661 17930 17932
+ 1 17798
= 17799 17934
= 17797 1
* 51 11326
+ 357 17937
* 51 17168
+ 10539 17939
= 17940 1
+ 5 17937
+ 17 17939
= 17943 25
spec 56 11326 2984
refl 17942
law 17946
subst 17944 17937 11326 17945 17947
+ 1 17939
= 17940 17949
spec 56 5 2984
refl 17938
law 17952
subst 17950 357 5 17951 17953
subst 17941 17942 17208 17948 17954
* 51 25
+ 10539 55
= 17956 17957
* 51 8
+ 357 55
= 17959 17960
all 17961
spec 74 51 2984
spec 17962 5 17963
spec 17958 11326 17964
subst 17936 17938 17208 17955 17965
refl 17796
law 17967
subst 17935 17794 17208 17966 17968
subst 17800 17801 17662 17933 17969
* 17657 1
+ 55 17924
= 17971 17972
spec 16693 17652 16694
spec 17973 17208 17974
subst 17659 17796 17662 17970 17975
subst 17659 17662 17583 17793 17976
* 17653 1403
* 17657 17139
= 17979 17971
refl 17978
law 17981
subst 17980 1403 17208 17561 17982
* 1 17139
= 17140 17984
= 1534 1
+ 17652 51
+ 17656 51
= 17988 1
+ 51 11356
+ 1 17990
+ 5 356
+ 51 8
= 17992 17993
spec 34 1 2984
spec 33 51 17995
spec 17994 11356 17996
+ 11356 51
+ 1 17998
+ 17655 51
+ 5 18000
= 18001 8
+ 17655 1
+ 1 17655
= 18003 18004
spec 15 11356 2984
spec 18005 51 18006
refl 17999
law 18008
subst 18002 17998 17990 18007 18009
+ 17656 1
+ 5 18003
= 18011 18012
spec 22 11356 16473
spec 18013 51 18014
subst 17989 17999 17991 18010 18015
subst 17989 17991 17653 17997 18016
s 17652
= 1 17988
+ 17652 0
s 18020
+ 17656 0
s 18022
= 18023 193
add0 17652
law 18025
refl 18021
law 18027
subst 18024 18020 17652 18026 18028
addS 17652 0
law 18030
subst 17989 18021 18018 18029 18031
refl 17987
law 18033
subst 18019 17987 18018 18032 18034
= 1534 193
= 246 1
* 17304 1
* 16671 5
= 18039 1
+ 55 1234
+ 357 17360
= 18042 1
+ 1 1234
+ 5 17360
= 18045 8
spec 17555 1 17556
refl 18044
law 18048
subst 18046 1234 11356 18047 18049
+ 1 17360
= 18042 18051
refl 18041
law 18053
subst 18052 55 1 10964 18054
subst 18043 18044 17652 18050 18055
* 16671 1
+ 55 2571
= 18057 18058
spec 16693 112 16694
spec 18059 1 18060
subst 18040 18041 17652 18056 18061
= 246 64
refl 266
law 18064
subst 18063 261 17304 17529 18065
subst 18037 18038 17652 18062 18066
refl 1402
law 18068
subst 18036 266 17652 18067 18069
subst 17986 18018 17987 18035 18070
subst 17986 17987 17653 18017 18071
refl 1404
law 18073
subst 17985 1402 17653 18072 18074
subst 17651 17978 17654 17983 18075
subst 17651 17654 17583 17977 18076
refl 1405
law 18078
subst 17650 1404 17583 18077 18079
subst 17142 17584 17154 17649 18080
subst 17142 17154 1409 17579 18081
gen 18082
gen 18083
gen 18084
gen 18085
mp 1414 17138 18086
intro 18087
imp 1383 15882
all 18089
imp 18090 89
all 18091
imp 18092 89
imp 204 18093
all 18094
spec 18094 1 2984
spec 92 1 2984
mp 92 18096 18097
intro 18098
imp 278 15882
all 18100
imp 18101 89
all 18102
imp 18103 89
imp 234 18104
imp 18094 18105
all 18106
imp 1050 1392
all 18108
imp 18109 89
all 18110
imp 18111 89
imp 97 18112
ind 18094
* 6 112
s 18115
* 18116 1
* 294 0
s 18118
= 18117 18119
imp 18120 89
all 18121
imp 18122 89
imp 1050 18123
all 18124
spec 18110 0 2984
spec 181 1 2984
imp 97 186
imp 1197 18128
imp 108 13196
imp 1942 18130
all 18131
spec 125 193 2984
spec 18132 0 18133
spec 18129 1 18134
mp 1050 18135 2984
spec 97 1 2984
mp 97 18136 18137
mp 180 18127 18138
intro 18139
dne 18140
intro 18141
gen 18142
mp 18125 18126 18143
intro 18144
intro 18145
mp 18113 18114 18146
spec 15819 5 15820
mp 102 18148 15822
mp 234 18149 2984
mp 204 2984 18150
= 7 238
imp 18152 89
all 18153
imp 18154 89
* 15303 17
s 18156
= 15892 18157
imp 18158 89
all 18159
imp 18160 89
imp 18155 18161
all 18162
imp 18163 89
all 18164
imp 18165 89
* 1344 5
= 18167 16101
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
all 18172
= 113 112
imp 18174 89
all 18175
imp 18176 89
* 1458 5
= 18178 16113
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 15873 18185
imp 16048 18186
imp 15301 18187
imp 15294 18188
imp 14857 15351
imp 1225 18190
all 18191
* 1553 5
s 16139
= 18193 18194
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 234 18201
imp 15432 18202
imp 18192 18203
imp 15347 18204
all 18205
= 356 608
imp 18207 89
all 18208
imp 18209 89
= 59 407
imp 18211 89
all 18212
imp 18213 89
imp 1328 18214
imp 1225 18215
all 18216
* 1585 5
* 14573 1
s 18219
= 18218 18220
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 234 18227
imp 1339 18228
imp 18217 18229
imp 18210 18230
all 18231
all 18232
spec 1360 112 2984
spec 18233 17 18234
spec 18206 17 18235
spec 18189 5 18236
mp 1324 18237 2984
mp 1335 18238 2984
spec 92 17 2984
mp 18177 18239 18240
mp 1606 18241 2984
* 16244 17
s 18243
= 16276 18244
imp 18245 89
all 18246
imp 18247 89
imp 392 18248
all 18249
imp 18250 89
all 18251
imp 18252 89
= 7 526
imp 18254 89
all 18255
imp 18256 89
* 15572 1
* 15603 17
s 18259
= 18258 18260
imp 18261 89
all 18262
imp 18263 89
imp 18257 18264
all 18265
imp 18266 89
all 18267
imp 18268 89
* 127 18244
+ 18270 17
* 16244 18271
s 18272
= 16276 18273
imp 18274 89
all 18275
imp 18276 89
imp 392 18277
all 18278
* 17 16101
+ 18280 1
spec 18267 18281 2984
* 1585 1
= 18283 5
imp 18284 89
all 18285
imp 18286 89
s 16349
* 15946 18288
* 112 18288
+ 18290 5
* 15303 18291
s 18292
= 1 18273
* 16244 1
s 18295
* 127 18296
+ 18297 1
* 16244 18298
s 18299
* 16246 18296
= 18300 18301
* 15603 1
s 18303
* 5 18304
+ 18305 1
* 15603 18306
s 18307
* 15603 5
s 18309
* 18310 18304
= 18308 18311
all 18312
spec 1371 15303 2984
spec 18313 112 18314
spec 18302 5 18315
refl 18293
law 18317
subst 18294 18293 18289 18316 18318
= 1 127
imp 18320 89
* 16246 18244
= 16276 18322
imp 18323 89
all 18324
imp 18325 89
* 15603 240
s 18327
= 18283 18328
imp 18329 89
all 18330
imp 18331 89
* 18328 5
= 18283 18333
imp 18334 89
all 18335
imp 18336 89
imp 18332 18337
= 16196 17
imp 18339 89
all 18340
imp 18341 89
= 16196 69
imp 18343 89
all 18344
imp 18345 89
imp 18342 18346
all 18347
* 193 525
s 18349
spec 1245 18350 2984
spec 18348 15946 18351
spec 18338 18288 18352
= 7 240
imp 18354 89
all 18355
imp 18356 89
= 18258 18328
imp 18358 89
all 18359
imp 18360 89
imp 16273 18361
spec 18362 1 2984
spec 210 1 2984
spec 209 127 18364
spec 1248 1 2984
spec 1247 127 18366
mp 392 18367 2984
mp 11231 18365 18368
mp 18321 18369 2984
mp 18357 18363 18370
mp 16280 18353 18371
mp 18326 2984 18372
intro 18373
* 15603 112
s 18375
* 18328 18376
= 18258 18377
imp 18378 89
all 18379
imp 18380 89
subst 3376 1 127 2984 3432
* 526 407
s 18383
* 18384 1
= 18385 5
imp 18386 89
all 18387
imp 18388 89
* 18288 15946
= 1 18322
* 16246 1
* 1 16246
= 18392 18393
spec 66 15946 2984
spec 18394 18288 18395
refl 18289
law 18397
subst 18391 18289 18390 18396 18398
* 14543 1
= 18400 18244
imp 18401 89
all 18402
imp 18403 89
= 18385 18376
imp 18405 89
all 18406
imp 18407 89
* 18376 5
= 18385 18409
imp 18410 89
all 18411
imp 18412 89
imp 18408 18413
* 609 584
s 18415
* 18416 1
= 18417 17
imp 18418 89
all 18419
imp 18420 89
= 18417 69
imp 18422 89
all 18423
imp 18424 89
imp 18421 18425
all 18426
spec 1245 14514 2984
spec 18427 18288 18428
spec 18414 15946 18429
* 14514 17
= 18431 18288
spec 18402 17 2984
mp 18432 18433 2984
intro 18434
mp 18404 18430 18435
subst 18389 18390 18289 18399 18436
subst 18381 127 1 18382 18437
mp 18326 2984 18438
intro 18439
mp 18321 18374 18440
intro 18441
dne 18442
subst 18287 18289 18293 18319 18443
intro 18444
gen 18445
mp 18279 18282 18446
intro 18447
mp 18269 2984 18448
intro 18449
gen 18450
mp 18170 2984 18451
intro 18452
dne 18453
mp 18253 2984 18454
intro 18455
gen 18456
mp 18173 18242 18457
intro 18458
dne 18459
mp 18166 2984 18460
intro 18461
gen 18462
mp 18092 18151 18463
intro 18464
dne 18465
intro 18466
intro 18467
gen 18468
mp 18107 18147 18469
mp 18095 18099 18470
intro 18471
intro 18472
gen 18473
gen 18474
mp 1401 18088 18475
intro 18476
s 148
* 17 18478
+ 18479 5
* 112 18480
s 18481
= 18482 1
* 17 17
* 5 18484
* 1 18485
* 1 17
+ 18487 11324
+ 18486 18488
+ 51 18489
s 1313
* 18491 18478
= 1 18492
= 18492 1
+ 51 11324
+ 51 18487
* 18495 18496
+ 51 11326
+ 51 17143
* 18498 18499
= 18500 1
+ 18486 11324
+ 18496 18502
* 5 17147
+ 18504 11326
+ 18499 18505
= 18506 1
+ 18487 18502
+ 51 18508
+ 17143 18505
+ 51 18510
= 18511 356
+ 18504 1
+ 17143 18513
+ 17143 1
+ 18504 18515
= 18514 18516
+ 17166 8
+ 17166 1
+ 5 18519
= 18518 18520
all 18521
spec 34 18487 2984
spec 18522 18486 18523
spec 18517 11324 18524
refl 18509
law 18526
subst 18512 18508 18489 18525 18527
+ 18499 1
+ 51 18515
= 18529 18530
+ 16689 1
= 18532 17993
all 18533
spec 23 51 2984
spec 18534 18487 18535
spec 18531 18502 18536
subst 18507 18509 18490 18528 18537
* 51 18496
* 11324 18496
+ 18539 18540
* 51 18499
* 11326 18499
+ 18542 18543
= 18544 1
+ 18496 18540
+ 18499 18543
= 18547 18529
= 18543 1
+ 11324 18486
+ 11326 1
+ 1 11326
= 18551 18552
spec 15 11324 2984
spec 18553 18486 18554
* 11324 18487
+ 17457 18556
* 11326 51
* 11326 17143
+ 18558 18559
= 18560 1
+ 11324 18556
+ 11326 18559
= 18563 18551
= 18559 1
* 1 18484
* 5 18566
* 5 17146
* 17 18568
= 18569 1
* 64 18484
spec 17466 18484 17467
* 59 18484
* 69 17146
* 1 17146
= 18574 18575
= 70 18487
spec 66 5 2984
spec 18577 1 18578
refl 18573
law 18580
subst 18576 59 64 18579 18581
= 1 18574
spec 11350 1 11351
spec 84 18484 18584
subst 18583 18573 18567 18585 18581
subst 18570 18573 18571 18582 18586
subst 18570 18571 18486 18572 18587
* 17 18487
* 5 18589
* 112 17143
* 17 18591
= 18592 70
= 18591 1
* 18487 17
* 17143 1
* 5 1234
= 18596 18597
spec 85 17 17015
spec 18598 17 18599
* 70 17
* 148 112
= 18602 11356
spec 11379 1 11380
refl 18601
law 18605
subst 18603 70 18487 18604 18606
= 1 18602
spec 17396 1 17397
spec 11349 17 18609
subst 18608 18601 18589 18610 18606
subst 18594 18601 18595 18607 18611
subst 18594 18595 18566 18600 18612
refl 18590
law 18614
subst 18593 18589 18566 18613 18615
spec 11390 18487 11391
subst 18565 18590 18567 18616 18617
subst 18565 18567 18486 18588 18618
refl 18562
law 18620
subst 18564 18556 18486 18619 18621
+ 1 18559
= 18560 18623
spec 53 11324 2984
refl 18557
law 18626
subst 18624 17457 11324 18625 18627
subst 18561 18562 18550 18622 18628
* 11326 356
+ 18558 11388
= 18630 18631
* 17168 8
* 17168 5
+ 18634 17390
= 18633 18635
all 18636
spec 74 11324 2984
spec 18637 51 18638
spec 18632 18487 18639
subst 18549 18557 18550 18629 18640
subst 18549 18550 18502 18555 18641
refl 18546
law 18643
subst 18548 18540 18502 18642 18644
+ 1 18543
= 18544 18646
= 18542 1
* 51 18487
+ 10236 18649
* 51 17143
+ 10236 18651
= 18652 1
+ 51 18649
+ 51 18651
= 18655 356
spec 56 18487 2984
refl 18654
law 18658
subst 18656 18649 18487 18657 18659
+ 1 18651
= 18652 18661
refl 18650
law 18663
subst 18662 10236 51 10237 18664
subst 18653 18654 18496 18660 18665
* 51 356
+ 10236 55
= 18667 18668
spec 17962 51 17963
spec 18669 18487 18670
subst 18648 18650 18496 18666 18671
refl 18541
law 18673
subst 18647 18539 18496 18672 18674
subst 18545 18546 18503 18645 18675
* 18498 1
+ 55 11388
= 18677 18678
spec 16693 11324 16694
spec 18679 18496 18680
subst 18501 18541 18503 18676 18681
subst 18501 18503 18490 18538 18682
* 18495 1362
* 18498 18478
= 18685 18677
= 18478 1
+ 18487 51
+ 1 17143
= 18515 18689
spec 15 18487 2984
spec 18690 51 18691
s 18487
+ 17143 51
= 1 18694
= 18694 1
+ 18487 0
s 18697
+ 17143 0
s 18699
= 18700 193
add0 18487
law 18702
refl 18698
law 18704
subst 18701 18697 18487 18703 18705
addS 18487 0
law 18707
subst 18696 18698 18693 18706 18708
refl 18688
law 18710
subst 18695 18688 18693 18709 18711
= 18478 193
refl 1362
law 18714
subst 18713 70 18487 18604 18715
subst 18687 18693 18688 18712 18716
subst 18687 18688 18496 18692 18717
refl 18684
law 18719
subst 18686 1362 18496 18718 18720
* 1 18478
= 18492 18722
= 18491 1
+ 11324 51
spec 18553 51 18554
s 11324
+ 11326 51
= 1 18728
= 18728 1
+ 11324 0
s 18731
+ 11326 0
s 18733
= 18734 193
add0 11324
law 18736
refl 18732
law 18738
subst 18735 18731 11324 18737 18739
addS 11324 0
law 18741
subst 18730 18732 18727 18740 18742
refl 18725
law 18744
subst 18729 18725 18727 18743 18745
= 18491 193
refl 1367
law 18748
subst 18747 69 11324 11381 18749
subst 18724 18727 18725 18746 18750
subst 18724 18725 18495 18726 18751
refl 1368
law 18753
subst 18723 1367 18495 18752 18754
subst 18494 18684 18497 18721 18755
subst 18494 18497 18490 18683 18756
subst 18493 1368 18490 18757 18754
+ 18489 51
+ 17143 11326
+ 18504 18760
+ 18761 51
= 18762 1
+ 51 18488
+ 18486 18764
+ 18504 356
+ 51 18513
= 18766 18767
* 17 17171
+ 18769 8
+ 18769 1
+ 5 18771
= 18770 18772
all 18773
spec 34 18486 2984
spec 18774 51 18775
spec 18768 18488 18776
+ 18488 51
+ 18486 18778
+ 18760 51
+ 18504 18780
= 18781 18513
= 18780 1
+ 18487 18495
+ 17143 356
= 18785 18530
spec 18522 51 18523
spec 18786 11324 18787
+ 18487 18725
+ 17143 18728
= 18790 18515
refl 18789
law 18792
subst 18791 18725 18495 18726 18793
+ 18760 1
+ 17143 18551
= 18795 18796
+ 17166 5
+ 18798 1
= 18799 18518
all 18800
spec 23 18487 2984
spec 18801 11324 18802
spec 18797 51 18803
subst 18783 18789 18784 18794 18804
subst 18783 18784 18764 18788 18805
refl 18779
law 18807
subst 18782 18778 18764 18806 18808
+ 18761 1
+ 18504 18795
= 18810 18811
+ 18769 5
+ 18813 1
= 18814 18770
all 18815
spec 23 18486 2984
spec 18816 18488 18817
spec 18812 51 18818
subst 18763 18779 18765 18809 18819
subst 18763 18765 18490 18777 18820
s 18489
= 1 18762
+ 18489 0
s 18824
+ 18761 0
s 18826
= 18827 193
add0 18489
law 18829
refl 18825
law 18831
subst 18828 18824 18489 18830 18832
addS 18489 0
law 18834
subst 18763 18825 18822 18833 18835
refl 18759
law 18837
subst 18823 18759 18822 18836 18838
= 18482 193
= 18481 1
* 1 11324
+ 18842 5
+ 1 18843
* 17 18844
* 5 11326
+ 18846 17
+ 5 18847
* 112 18848
= 18849 1
* 17 18843
+ 70 18851
* 112 18847
+ 148 18853
= 18854 1
+ 18487 18851
+ 17143 18853
= 18857 18515
= 18853 1
* 17 18842
+ 18860 69
* 112 18846
+ 18862 1313
= 18863 1
+ 18486 69
+ 18504 1313
= 18866 18513
refl 18865
law 18868
subst 18867 69 11324 11381 18869
+ 1 1313
= 18863 18871
= 18862 1
* 17 11324
* 1 18874
* 5 17851
= 18876 59
= 17851 1
* 11324 17
spec 11390 17 11391
* 69 17
= 17857 11356
refl 18881
law 18883
subst 18882 69 11324 11381 18884
= 1 17857
* 1313 1
* 112 70
= 18887 18888
spec 17396 5 17397
spec 18889 17 18890
subst 18886 18881 18874 18891 18884
subst 18878 18881 18879 18885 18892
subst 18878 18879 18485 18880 18893
refl 18875
law 18895
subst 18877 18874 18485 18894 18896
* 18487 11324
spec 18598 11324 18599
* 70 11324
* 148 11326
= 18901 17145
refl 18900
law 18903
subst 18902 70 18487 18604 18904
= 1 18901
spec 11349 11324 18609
subst 18906 18900 18860 18907 18904
subst 18873 18900 18898 18905 18908
subst 18873 18898 18875 18899 18909
subst 18873 18875 18486 18897 18910
refl 18861
law 18912
subst 18872 18860 18486 18911 18913
subst 18864 18865 18502 18870 18914
+ 18846 1
* 112 18916
+ 18862 1234
= 18917 18918
spec 17363 18842 17364
spec 18919 5 18920
subst 18859 18861 18502 18915 18921
refl 18856
law 18923
subst 18858 18851 18502 18922 18924
+ 1 18853
= 18854 18926
refl 18852
law 18928
subst 18927 70 18487 18604 18929
subst 18855 18856 18508 18925 18930
spec 17363 1 17364
spec 16539 18843 18932
subst 18850 18852 18508 18931 18933
subst 18850 18508 18489 18525 18934
= 18481 1234
= 18480 1
+ 18843 1
+ 18847 5
= 18939 1
+ 18842 13
+ 18846 8
+ 5 18916
= 18942 18943
* 17 17168
+ 18945 8
+ 18945 1
+ 5 18947
= 18946 18948
all 18949
spec 34 18842 2984
spec 18950 1 18951
spec 18944 5 18952
+ 18842 8
+ 18846 18
= 18955 18916
refl 18954
law 18957
subst 18956 8 13 6778 18958
+ 18847 1
+ 18846 25
= 18960 18961
+ 18945 5
+ 18963 1
= 18964 18946
all 18965
spec 23 18842 2984
spec 18966 5 18967
spec 18962 1 18968
subst 18940 18954 18941 18959 18969
subst 18940 18941 18844 18953 18970
= 18480 13
= 18479 1
* 5 18496
* 17 18499
= 18975 1
+ 5 18842
spec 6776 18842 6777
* 5 18487
+ 16523 18979
* 17 17143
+ 16526 18981
= 18982 1
+ 5 18979
+ 17 18981
= 18985 25
= 18981 1
* 64 17
spec 17466 17 17467
* 59 17
* 69 112
= 18991 11356
refl 18990
law 18993
subst 18992 59 64 18579 18994
= 1 18991
spec 84 17 18584
subst 18996 18990 18979 18997 18994
subst 18987 18990 18988 18995 18998
subst 18987 18988 18842 18989 18999
refl 18984
law 19001
subst 18986 18979 18842 19000 19002
+ 1 18981
= 18982 19004
refl 18980
law 19006
subst 19005 16523 5 16549 19007
subst 18983 18984 18977 19003 19008
spec 16556 18487 16557
subst 18976 18980 18977 19009 19010
subst 18976 18977 18843 18978 19011
= 18479 70
refl 1363
law 19014
subst 19013 1362 18496 18718 19015
subst 18973 18974 18843 19012 19016
refl 1364
law 19018
subst 18972 1363 18843 19017 19019
subst 18937 18938 18844 18971 19020
refl 1365
law 19022
subst 18936 1364 18844 19021 19023
subst 18841 18845 18489 18935 19024
refl 1366
law 19026
subst 18840 1365 18489 19025 19027
subst 18483 18822 18759 18839 19028
subst 18483 18759 18490 18821 19029
subst 18483 18490 1368 18758 19030
gen 19031
gen 19032
gen 19033
mp 1372 18477 19034
intro 19035
* 13898 5
* 14514 1
s 19038
= 19037 19039
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
= 58 240
imp 19047 89
all 19048
spec 15300 193 2984
spec 1216 1 2984
mp 1216 19050 19051
imp 1504 186
imp 15155 19053
spec 18132 17 18133
spec 19054 112 19055
+ 193 5
= 19057 17
spec 1381 5 2984
+ 6 17
= 19060 1
+ 51 13
+ 168 5
= 1 19063
= 19063 1
+ 51 17
+ 19066 5
= 19067 1
+ 51 18
= 19069 356
refl 17993
law 19071
subst 19070 8 13 6778 19072
+ 19066 1
+ 51 25
= 19074 19075
spec 18534 5 18535
spec 19076 1 19077
subst 19068 17993 19062 19073 19078
= 19063 13
= 168 1
+ 5 51
spec 6776 51 6777
+ 17 51
= 1 19084
= 19084 1
+ 5 0
s 19087
+ 17 0
s 19089
= 19090 193
add0 5
law 19092
refl 19088
law 19094
subst 19091 19087 5 19093 19095
addS 5 0
law 19097
subst 19086 19088 6 19096 19098
refl 19082
law 19100
subst 19085 19082 6 19099 19101
subst 19081 19082 16689 19083 19102
refl 7
law 19104
subst 19080 6 16689 19103 19105
subst 19065 18532 19062 19079 19106
subst 19064 7 19062 19107 19105
+ 356 5
spec 18534 1 18535
spec 18533 5 19110
= 19060 42
= 6 1
+ 1 51
spec 15 1 2984
spec 14 51 19115
= 1 19082
= 19082 1
+ 1 0
s 19119
= 19088 193
add0 1
law 19122
refl 19120
law 19124
subst 19121 19119 1 19123 19125
addS 1 0
law 19127
subst 19118 19120 193 19126 19128
refl 19114
law 19130
subst 19117 19114 193 19129 19131
subst 19113 19114 356 19116 19132
refl 19057
law 19134
subst 19112 193 356 19133 19135
subst 19061 19109 19062 19111 19136
subst 19061 19062 7 19108 19137
subst 19061 7 17 2984 19138
mp 19058 19059 19139
intro 19140
mp 1383 19056 19141
mp 1985 19142 2984
mp 15873 19052 19143
* 15454 5
s 18400
= 19145 19146
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
* 13898 1
* 13897 13897
* 13897 19155
s 19156
= 19154 19157
imp 19158 89
all 19159
= 356 13897
imp 19161 89
all 19162
imp 19163 89
spec 1311 1340 2984
spec 12954 240 12955
mp 12944 19166 12957
mp 15347 19167 2984
mp 19164 19165 19168
* 241 407
s 19170
* 19171 5
s 18385
= 19172 19173
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
* 238 17
* 238 15453
* 19181 19182
+ 19183 5
* 15454 19184
= 19185 19146
imp 19186 89
all 19187
imp 19188 89
* 261 13897
* 12507 19190
+ 19191 1
spec 19178 19192 2984
* 13898 19192
* 14514 19191
s 19195
= 19194 19196
spec 19187 19191 2984
= 19185 1
* 13898 19191
+ 19200 19154
* 15454 19183
+ 19202 19145
= 19203 1
+ 19200 19157
* 15453 15453
* 15453 19206
s 19207
+ 19202 19208
= 19209 1
* 1457 19191
s 19211
+ 19200 19212
* 14452 19183
s 19214
+ 19202 19215
= 19216 1
+ 13898 1457
* 19218 19191
s 19219
+ 15454 14452
* 19221 19183
s 19222
* 1 19183
s 19224
= 19223 19225
= 1 14543
= 14543 1
+ 261 168
* 19229 525
s 19230
+ 238 261
* 19232 608
s 19233
= 19234 1
+ 13897 1457
s 19236
= 1 19221
+ 15454 1
+ 15453 1
s 19240
= 19239 19241
spec 11 13897 2984
spec 19242 1457 19243
refl 19218
law 19245
subst 19238 19218 19237 19244 19246
= 19234 193
* 19232 1
+ 249 266
= 19249 19250
+ 241 5
* 19252 1
+ 12836 59
= 19253 19254
all 19255
spec 80 261 2984
spec 19256 168 19257
spec 19251 525 19258
refl 19231
law 19260
subst 19248 19230 19236 19259 19261
subst 19235 19237 19218 19247 19262
s 12053
= 14543 19264
+ 261 17
s 19266
= 1 19232
addS 261 17
law 19269
refl 19229
law 19271
subst 19268 19229 19267 19270 19272
= 241 193
+ 238 112
= 1 19275
refl 19266
law 19277
subst 19276 19266 127 2984 19278
refl 238
law 19280
subst 19274 127 19266 19279 19281
subst 16700 19267 19229 19273 19282
refl 14514
law 19284
subst 19265 238 19229 19283 19285
subst 19228 19231 19218 19263 19286
subst 19227 14514 19218 19287 19285
refl 19220
law 19289
subst 19226 19218 14514 19288 19290
+ 19200 19211
s 19292
+ 19202 19214
s 19294
= 19295 193
= 1 19222
* 19221 1
* 15454 1
* 14452 1
+ 19299 19300
= 19298 19301
+ 19171 5
* 19303 1
* 19171 1
+ 19305 59
= 19304 19306
all 19307
spec 80 13898 2984
spec 19308 1457 19309
spec 19302 19191 19310
refl 19219
law 19312
subst 19297 19219 19292 19311 19313
refl 19293
law 19315
subst 19296 19292 19219 19314 19316
addS 19200 19211
law 19318
subst 19217 19293 19220 19317 19319
subst 19217 19220 19196 19291 19320
+ 19202 193
= 19209 19322
= 1 19214
= 19214 1
* 168 12507
* 525 19190
* 19326 19327
* 608 19182
* 1 19329
= 19330 19207
* 261 19181
= 1 19332
= 19332 1
* 261 430
* 238 13660
= 19336 249
refl 19335
law 19338
subst 19337 430 525 2984 19339
+ 18846 17143
+ 11324 19341
+ 5 19342
= 1 19336
= 19336 1
+ 5 11324
* 17304 19346
* 16671 17149
= 19348 1
+ 19346 19341
+ 17149 1
+ 17 18551
= 19351 19352
spec 16431 11324 16432
spec 19353 19341 19354
* 51 19346
* 112 19346
+ 19356 19357
* 51 17149
* 127 17149
+ 19359 19360
= 19361 1
+ 19346 19357
+ 17149 19360
= 19364 19351
= 19360 1
+ 17143 18846
+ 1 17166
= 18519 19368
spec 15 17143 2984
spec 19369 18846 19370
* 112 11324
+ 148 19372
* 127 11326
+ 146 19374
= 19375 1
+ 17143 19372
+ 17166 19374
= 19378 18519
= 19374 1
* 5 1313
* 17 12263
= 19382 70
refl 19381
law 19384
subst 19383 1313 11326 17557 19385
* 17143 17
* 17166 1
* 17 2571
= 19388 19389
spec 11350 112 11351
spec 19390 17 19391
* 148 17
* 146 112
= 19394 11356
refl 19393
law 19396
subst 19395 148 17143 17892 19397
= 1 19394
* 146 1
* 127 70
= 19400 19401
spec 17867 5 17868
spec 19402 17 19403
subst 19399 19393 19372 19404 19397
subst 19380 19393 19387 19398 19405
subst 19380 19387 19381 19392 19406
subst 19380 19381 18846 19386 19407
refl 19377
law 19409
subst 19379 19372 18846 19408 19410
+ 1 19374
= 19375 19412
refl 19373
law 19414
subst 19413 148 17143 17892 19415
subst 19376 19377 19367 19411 19416
* 127 25
+ 146 2571
= 19418 19419
* 240 8
+ 4676 9083
= 19421 19422
all 19423
spec 74 112 2984
spec 19424 5 19425
spec 19420 11324 19426
subst 19366 19373 19367 19417 19427
subst 19366 19367 19341 19371 19428
refl 19363
law 19430
subst 19365 19357 19341 19429 19431
+ 1 19360
= 19361 19433
= 19359 1
* 51 11324
+ 357 19436
+ 10539 17937
= 19438 1
+ 5 19436
+ 17 17937
= 19441 25
spec 56 11324 2984
refl 19440
law 19444
subst 19442 19436 11324 19443 19445
+ 1 17937
= 19438 19447
refl 19437
law 19449
subst 19448 357 5 17951 19450
subst 19439 19440 19346 19446 19451
spec 17958 11324 17964
subst 19435 19437 19346 19452 19453
refl 19358
law 19455
subst 19434 19356 19346 19454 19456
subst 19362 19363 19350 19432 19457
spec 18059 19346 18060
subst 19349 19358 19350 19458 19459
subst 19349 19350 19343 19355 19460
* 17304 430
* 16671 13660
= 19463 18057
= 13660 1
* 19066 5
* 17304 17
= 19467 1
+ 357 69
+ 10539 1313
= 19470 1
+ 5 69
+ 17 1313
= 19473 25
refl 19472
law 19475
subst 19474 69 11324 11381 19476
= 19470 18871
refl 19469
law 19479
subst 19478 357 5 17951 19480
subst 19471 19472 19346 19477 19481
= 18038 18041
spec 16693 17 16694
spec 19483 5 19484
subst 19468 19469 19346 19482 19485
= 13660 18487
= 261 1
spec 6845 51 6846
= 1 17511
= 17511 1
= 17516 193
add0 17
law 19493
refl 19090
law 19495
subst 19492 19089 17 19494 19496
addS 17 0
law 19498
subst 19491 19090 168 19497 19499
refl 19084
law 19501
subst 19490 19084 168 19500 19502
subst 19488 19084 19066 19489 19503
refl 430
law 19505
subst 19487 168 19066 19504 19506
subst 19465 19466 19346 19486 19507
refl 19462
law 19509
subst 19464 430 19346 19508 19510
* 1 13660
= 19336 19512
subst 19513 261 17304 17529 19339
subst 19345 19462 19347 19511 19514
subst 19345 19347 19343 19461 19515
subst 19344 19335 19343 19516 19339
+ 5 17143
* 19066 19518
+ 17 17166
* 17304 19520
= 19521 1
+ 11324 18846
+ 19518 19523
+ 11326 18945
+ 19520 19525
= 19526 1
+ 17143 19523
+ 5 19528
+ 17166 19525
+ 17 19530
= 19531 25
= 19530 1
+ 11324 19367
+ 17166 18945
+ 11326 19535
= 19536 18551
refl 19534
law 19538
subst 19537 19367 19341 19371 19539
+ 17166 18551
+ 11326 18519
= 19541 19542
+ 17275 8
+ 17275 1
+ 5 19545
= 19544 19546
all 19547
spec 34 17143 2984
spec 19548 11324 19549
spec 19543 18846 19550
subst 19533 19534 19342 19540 19551
refl 19529
law 19553
subst 19532 19528 19342 19552 19554
+ 19520 1
+ 17 18519
= 19556 19557
spec 16431 17143 16432
spec 19558 19523 19559
subst 19527 19529 19343 19555 19560
* 51 19518
* 17 19518
+ 19562 19563
* 51 19520
* 112 19520
+ 19565 19566
= 19567 1
+ 19518 19563
+ 19520 19566
= 19570 19556
= 19566 1
+ 69 18981
* 112 17166
+ 1313 19574
= 19575 1
+ 11324 18981
+ 11326 19574
= 19578 18551
= 19574 1
* 11324 112
spec 11390 112 11391
* 1313 127
= 19583 17010
refl 18991
law 19585
subst 19584 69 11324 11381 19586
= 1 19583
spec 18889 112 18890
subst 19588 18991 18981 19589 19586
subst 19580 18991 19581 19587 19590
subst 19580 19581 18846 19582 19591
refl 19577
law 19593
subst 19579 18981 18846 19592 19594
+ 1 19574
= 19575 19596
refl 19573
law 19598
subst 19597 69 11324 11381 19599
subst 19576 19577 19523 19595 19600
* 112 25
+ 1313 1234
= 19602 19603
spec 17363 5 17364
spec 19604 17143 19605
subst 19572 19573 19523 19601 19606
refl 19569
law 19608
subst 19571 19563 19523 19607 19609
+ 1 19566
= 19567 19611
= 19565 1
+ 357 18651
* 51 17166
+ 10539 19615
= 19616 1
+ 5 18651
+ 17 19615
= 19619 25
spec 56 17143 2984
refl 19618
law 19622
subst 19620 18651 17143 19621 19623
+ 1 19615
= 19616 19625
refl 19614
law 19627
subst 19626 357 5 17951 19628
subst 19617 19618 19518 19624 19629
spec 17958 17143 17964
subst 19613 19614 19518 19630 19631
refl 19564
law 19633
subst 19612 19562 19518 19632 19634
subst 19568 19569 19524 19610 19635
spec 19483 19518 19484
subst 19522 19564 19524 19636 19637
subst 19522 19524 19343 19561 19638
* 19066 12507
* 17304 19181
= 19641 18038
= 19181 1
* 17304 5
* 16671 17
= 19645 1
+ 357 148
+ 10539 146
= 19648 1
+ 5 148
+ 17 146
= 19651 25
refl 19650
law 19653
subst 19652 148 17143 17892 19654
+ 1 146
= 19648 19656
refl 19647
law 19658
subst 19657 357 5 17951 19659
subst 19649 19650 19518 19655 19660
spec 18059 5 18060
subst 19646 19647 19518 19661 19662
= 19181 18487
refl 12507
law 19665
subst 19664 261 17304 17529 19666
subst 19643 19644 19518 19663 19667
refl 19640
law 19669
subst 19642 12507 19518 19668 19670
* 1 19181
= 19332 19672
refl 19326
law 19674
subst 19673 168 19066 19504 19675
subst 19334 19640 19519 19671 19676
subst 19334 19519 19343 19639 19677
subst 19334 19343 19335 19517 19678
subst 19334 19335 13897 19340 19679
subst 19333 19326 13897 19680 19675
* 15453 1
= 19682 19207
= 1 19329
= 19329 1
* 525 261
* 19686 13897
* 608 238
* 19688 15453
* 1 15453
= 19689 19690
spec 12066 261 12067
refl 19687
law 19693
subst 19691 19686 13897 19692 19694
= 1 19689
* 19688 1
* 608 249
= 19697 19698
spec 12096 261 12097
spec 19699 13897 19700
subst 19696 19687 19327 19701 19694
subst 19685 19687 19155 19695 19702
refl 19327
law 19704
subst 19684 19327 19155 19703 19705
refl 19156
law 19707
subst 19683 19155 19327 19706 19708
subst 19331 13897 19326 19681 19709
* 19181 1
* 14452 19711
* 19332 9398
= 19712 19713
* 14498 59
* 246 9543
= 19715 19716
all 19717
* 12848 59
* 1714 70
= 19719 19720
all 19721
all 19722
spec 1319 168 2984
spec 19723 525 19724
spec 19718 12507 19725
spec 19714 19190 19726
subst 19325 19328 19156 19710 19727
refl 19211
law 19729
subst 19324 19211 19156 19728 19730
refl 19205
law 19732
subst 19323 19156 19211 19731 19733
subst 19210 19213 19196 19321 19734
+ 19202 1
= 19203 19736
refl 19201
law 19738
subst 19737 19154 19157 2984 19739
subst 19204 19205 19196 19735 19740
+ 19183 1
* 15454 19742
+ 19202 19299
= 19743 19744
* 19171 8
+ 19172 19305
= 19746 19747
all 19748
spec 74 13898 2984
spec 19749 19191 19750
spec 19745 1 19751
subst 19199 19201 19196 19741 19752
mp 19197 19198 19753
intro 19754
mp 19189 19193 19755
intro 19756
mp 19180 2984 19757
intro 19758
gen 19759
mp 19160 19169 19760
intro 19761
dne 19762
mp 19153 2984 19763
intro 19764
gen 19765
mp 19049 19144 19766
intro 19767
dne 19768
mp 19046 2984 19769
intro 19770
gen 19771
mp 233 2984 19772
intro 19773
dne 19774
intro 19775
intro 19776
intro 19777
intro 19778
gen 19779
gen 19780
gen 19781
gen 19782
mp 1361 19036 19783
intro 19784
* 12263 69
= 19786 1
* 112 83
* 112 69
* 127 19789
= 19790 1
* 112 17465
* 146 148
= 1 19793
spec 19402 70 19403
refl 1315
law 19796
subst 19794 1315 19792 19795 19797
= 19790 2571
= 19789 1
* 17 148
= 1 19801
= 19801 1
= 19801 70
refl 17465
law 19805
subst 19804 70 18487 18604 19806
subst 19803 18979 18842 19000 19807
subst 19802 17465 18842 19808 19806
* 17 64
= 19372 1
* 1 69
= 19381 59
refl 19812
law 19814
subst 19813 69 11324 11381 19815
* 18487 5
spec 18598 5 18599
* 70 5
= 19393 18487
refl 19819
law 19821
subst 19820 70 18487 18604 19822
= 1 19393
spec 11349 5 18609
subst 19824 19819 19810 19825 19822
subst 19811 19819 19817 19823 19826
subst 19811 19817 19812 19818 19827
subst 19811 19812 18842 19816 19828
= 19789 1234
refl 83
law 19831
subst 19830 59 64 18579 19832
subst 19800 19810 18842 19829 19833
subst 19800 18842 17465 19809 19834
refl 19788
law 19836
subst 19799 83 17465 19835 19837
subst 19791 19792 1315 19798 19838
spec 17866 59 17869
subst 19787 19788 1315 19839 19840
gen 19841
gen 19842
gen 19843
gen 19844
mp 1320 19785 19845
intro 19846
spec 1302 1 2984
mp 1225 19848 2984
* 17 18484
s 19850
= 1741 19851
imp 19852 89
all 19853
imp 19854 89
s 59
* 6 19856
= 19857 1306
spec 19853 19856 2984
s 64
* 193 19860
* 1 1
* 1 19862
s 19863
= 19861 19864
subst 3439 5 193 2984 3476
* 6 5
s 19867
* 14134 19868
= 19869 1
+ 19862 19863
+ 19862 19871
+ 19862 19872
+ 1 19873
+ 1 19874
+ 1 19875
+ 51 19876
+ 51 19877
* 193 193
* 193 19879
s 19880
* 6 6
* 6 19882
s 19883
= 1 19884
= 19884 1
+ 19877 51
+ 1304 1305
+ 1304 19888
+ 1304 19889
+ 5 19890
+ 5 19891
+ 5 19892
+ 51 19893
+ 19894 51
= 19895 1
+ 19876 51
+ 51 19897
+ 19893 51
+ 51 19899
= 19900 356
= 19899 1
+ 51 19875
+ 1 19903
spec 17994 19875 17996
+ 19875 51
+ 1 19906
+ 19892 51
+ 5 19908
= 19909 8
= 19908 1
+ 51 19874
+ 1 19912
spec 17994 19874 17996
+ 19874 51
+ 1 19915
+ 19891 51
+ 5 19917
= 19918 8
= 19917 1
+ 51 19873
+ 1 19921
spec 17994 19873 17996
+ 19873 51
+ 1 19924
+ 19890 51
+ 5 19926
= 19927 8
= 19926 1
+ 51 19872
+ 19862 19930
+ 1304 356
+ 1304 1
+ 51 19933
= 19932 19934
+ 18484 8
+ 18484 1
+ 5 19937
= 19936 19938
all 19939
spec 34 19862 2984
spec 19940 51 19941
spec 19935 19872 19942
+ 19872 51
+ 19862 19944
+ 19889 51
+ 1304 19946
= 19947 19933
= 19946 1
+ 51 19871
+ 19862 19950
spec 19935 19871 19942
+ 19871 51
+ 19862 19953
+ 19888 51
+ 1304 19955
= 19956 19933
= 19955 1
+ 51 19863
+ 19862 19959
spec 19935 19863 19942
+ 19863 51
+ 19862 19962
+ 1305 51
+ 1304 19964
= 19965 19933
+ 1305 1
+ 1 1305
= 19967 19968
spec 15 19863 2984
spec 19969 51 19970
refl 19963
law 19972
subst 19966 19962 19959 19971 19973
+ 19888 1
+ 1304 19967
= 19975 19976
+ 18484 5
+ 19978 1
= 19979 19936
all 19980
spec 23 19862 2984
spec 19981 19863 19982
spec 19977 51 19983
subst 19958 19963 19960 19974 19984
subst 19958 19960 19950 19961 19985
refl 19954
law 19987
subst 19957 19953 19950 19986 19988
+ 19889 1
+ 1304 19975
= 19990 19991
spec 19981 19871 19982
spec 19992 51 19993
subst 19949 19954 19951 19989 19994
subst 19949 19951 19930 19952 19995
refl 19945
law 19997
subst 19948 19944 19930 19996 19998
+ 19890 1
+ 1304 19990
= 20000 20001
spec 19981 19872 19982
spec 20002 51 20003
subst 19929 19945 19931 19999 20004
subst 19929 19931 19921 19943 20005
refl 19925
law 20007
subst 19928 19924 19921 20006 20008
+ 19891 1
+ 5 20000
= 20010 20011
spec 22 19873 16473
spec 20012 51 20013
subst 19920 19925 19922 20009 20014
subst 19920 19922 19912 19923 20015
refl 19916
law 20017
subst 19919 19915 19912 20016 20018
+ 19892 1
+ 5 20010
= 20020 20021
spec 22 19874 16473
spec 20022 51 20023
subst 19911 19916 19913 20019 20024
subst 19911 19913 19903 19914 20025
refl 19907
law 20027
subst 19910 19906 19903 20026 20028
+ 19893 1
+ 5 20020
= 20030 20031
spec 22 19875 16473
spec 20032 51 20033
subst 19902 19907 19904 20029 20034
subst 19902 19904 19877 19905 20035
refl 19898
law 20037
subst 19901 19897 19877 20036 20038
+ 19894 1
+ 51 20030
= 20040 20041
spec 18534 19876 18535
spec 20042 51 20043
subst 19896 19898 19878 20039 20044
s 19877
= 1 19895
+ 19877 0
s 20048
+ 19894 0
s 20050
= 20051 193
add0 19877
law 20053
refl 20049
law 20055
subst 20052 20048 19877 20054 20056
addS 19877 0
law 20058
subst 19896 20049 20046 20057 20059
refl 19887
law 20061
subst 20047 19887 20046 20060 20062
= 19884 193
= 19883 1
+ 1 19862
+ 1 20066
+ 51 20067
* 356 20068
+ 5 1304
+ 5 20070
+ 51 20071
* 16689 20072
= 20073 1
+ 1 19872
+ 20068 20075
+ 5 19889
+ 20072 20077
= 20078 1
+ 20067 20075
+ 51 20080
+ 20071 20077
+ 51 20082
= 20083 356
= 20082 1
+ 20066 20075
+ 1 20086
+ 20070 20077
+ 5 20088
= 20089 8
= 20088 1
+ 19862 20075
+ 1 20092
+ 1304 20077
+ 5 20094
= 20095 8
+ 1304 8
+ 5 19933
= 20097 20098
spec 19940 1 19941
spec 20099 19872 20100
refl 20093
law 20102
subst 20096 20092 19874 20101 20103
+ 20070 1
= 20105 20098
spec 22 19862 16473
spec 20106 20075 20107
subst 20091 20093 19875 20104 20108
refl 20087
law 20110
subst 20090 20086 19875 20109 20111
+ 20071 1
+ 5 20105
= 20113 20114
spec 22 20066 16473
spec 20115 20075 20116
subst 20085 20087 19876 20112 20117
refl 20081
law 20119
subst 20084 20080 19876 20118 20120
+ 20072 1
+ 51 20113
= 20122 20123
spec 18534 20067 18535
spec 20124 20075 20125
subst 20079 20081 19877 20121 20126
* 51 20068
* 1 20068
+ 20128 20129
* 51 20072
* 5 20072
+ 20131 20132
= 20133 1
+ 20068 20129
+ 20072 20132
= 20136 20122
= 20132 1
* 1 20067
+ 52 20139
* 5 20071
+ 16523 20141
= 20142 1
+ 1 20139
+ 5 20141
= 20145 8
= 20141 1
* 1 20066
+ 19862 20148
* 5 20070
+ 1304 20150
= 20151 19933
* 5 8
+ 1304 59
= 20153 20154
spec 73 1 16577
spec 20155 19862 20156
refl 20149
law 20158
subst 20152 20148 19871 20157 20159
spec 20155 20066 20156
subst 20147 20149 19872 20160 20161
refl 20144
law 20163
subst 20146 20139 19872 20162 20164
+ 1 20141
= 20142 20166
refl 20140
law 20168
subst 20167 52 1 10962 20169
subst 20143 20144 20075 20165 20170
spec 16591 20067 16592
subst 20138 20140 20075 20171 20172
refl 20135
law 20174
subst 20137 20129 20075 20173 20175
+ 1 20132
= 20133 20177
= 20131 1
* 51 20067
+ 10236 20180
* 51 20071
+ 10236 20182
= 20183 1
+ 51 20180
+ 51 20182
= 20186 356
= 20182 1
* 51 20066
+ 55 20189
* 51 20070
+ 357 20191
= 20192 1
+ 1 20189
+ 5 20191
= 20195 8
= 20191 1
* 51 19862
+ 55 20198
* 51 1304
+ 357 20200
= 20201 1
+ 1 20198
+ 5 20200
= 20204 8
spec 56 19862 2984
refl 20203
law 20207
subst 20205 20198 19862 20206 20208
+ 1 20200
= 20201 20210
refl 20199
law 20212
subst 20211 55 1 10964 20213
subst 20202 20203 20066 20209 20214
spec 17962 1 17963
spec 17961 19862 20216
subst 20197 20199 20066 20215 20217
refl 20194
law 20219
subst 20196 20189 20066 20218 20220
+ 1 20191
= 20192 20222
refl 20190
law 20224
subst 20223 55 1 10964 20225
subst 20193 20194 20067 20221 20226
spec 17961 20066 20216
subst 20188 20190 20067 20227 20228
refl 20185
law 20230
subst 20187 20180 20067 20229 20231
+ 1 20182
= 20183 20233
refl 20181
law 20235
subst 20234 10236 51 10237 20236
subst 20184 20185 20068 20232 20237
spec 18669 20067 18670
subst 20179 20181 20068 20238 20239
refl 20130
law 20241
subst 20178 20128 20068 20240 20242
subst 20134 20135 20076 20176 20243
spec 16693 1 16694
spec 16692 20068 20245
subst 20074 20130 20076 20244 20246
subst 20074 20076 19877 20127 20247
* 356 19879
* 16689 19882
= 20250 16690
= 19882 1
* 356 356
* 16689 16689
= 20254 1
+ 356 20066
spec 18533 20066 19110
* 1 356
+ 18667 20258
* 51 16689
* 5 16689
+ 20260 20261
= 20262 1
+ 356 20258
+ 16689 20261
= 20265 18532
= 20261 1
+ 52 19862
+ 16523 1304
+ 1 1304
= 20269 20270
refl 20268
law 20272
subst 20271 52 1 10962 20273
spec 16591 1 16592
subst 20267 20268 20066 20274 20275
refl 20264
law 20277
subst 20266 20258 20066 20276 20278
+ 1 20261
= 20262 20280
= 20260 1
+ 10236 357
= 20283 1
+ 51 55
+ 51 357
= 20286 356
refl 20285
law 20288
subst 20287 55 1 10964 20289
+ 1 357
= 20283 20291
refl 18668
law 20293
subst 20292 10236 51 10237 20294
subst 20284 20285 356 20290 20295
spec 18669 1 18670
subst 20282 18668 356 20296 20297
refl 20259
law 20299
subst 20281 18667 356 20298 20300
subst 20263 20264 20256 20279 20301
spec 16692 356 20245
subst 20255 20259 20256 20302 20303
subst 20255 20256 20068 20257 20304
* 356 193
* 16689 6
= 20307 16690
refl 20306
law 20309
subst 20308 193 356 19133 20310
* 1 6
= 19882 20312
refl 19879
law 20314
subst 20313 193 356 19133 20315
subst 20252 20306 20253 20311 20316
subst 20252 20253 20068 20305 20317
refl 20249
law 20319
subst 20251 19879 20068 20318 20320
* 1 19882
= 19883 20322
refl 19880
law 20324
subst 20323 193 356 19133 20325
subst 20065 20249 20069 20321 20326
subst 20065 20069 19877 20248 20327
refl 19881
law 20329
subst 20064 19880 19877 20328 20330
subst 19886 20046 19887 20063 20331
subst 19886 19887 19878 20045 20332
subst 19885 19881 19878 20333 20330
+ 51 356
+ 51 20066
* 20335 20336
+ 51 16689
+ 51 20070
* 20338 20339
= 20340 1
+ 1 20075
+ 51 20342
+ 20336 20343
+ 5 20077
+ 51 20345
+ 20339 20346
= 20347 1
+ 20066 20343
+ 51 20349
+ 20070 20346
+ 51 20351
= 20352 356
= 20351 1
+ 19862 20343
+ 1 20355
+ 1304 20346
+ 5 20357
= 20358 8
= 20357 1
+ 19862 20342
+ 51 20361
+ 1304 20345
+ 51 20363
= 20364 356
= 20363 1
spec 20099 20075 20100
subst 20366 20093 19875 20104 20367
refl 20362
law 20369
subst 20365 20361 19875 20368 20370
spec 19935 20342 19942
subst 20360 20362 19903 20371 20372
refl 20356
law 20374
subst 20359 20355 19903 20373 20375
spec 20106 20343 20107
subst 20354 20356 19904 20376 20377
subst 20354 19904 19877 19905 20378
refl 20350
law 20380
subst 20353 20349 19877 20379 20381
+ 20339 1
+ 51 20105
= 20383 20384
spec 18534 20066 18535
spec 20385 20343 20386
subst 20348 20350 19878 20382 20387
* 51 20336
* 356 20336
+ 20389 20390
* 51 20339
* 16689 20339
+ 20392 20393
= 20394 1
+ 20336 20390
+ 20339 20393
= 20397 20383
= 20393 1
+ 1 19871
+ 20336 20400
+ 5 19888
+ 20339 20402
= 20403 1
+ 20066 20400
+ 51 20405
+ 20070 20402
+ 51 20407
= 20408 356
= 20407 1
+ 19862 20400
+ 1 20411
+ 1304 20402
+ 5 20413
= 20414 8
spec 20099 19871 20100
refl 20412
law 20417
subst 20415 20411 20075 20416 20418
spec 20106 20400 20107
subst 20410 20412 20342 20419 20420
refl 20406
law 20422
subst 20409 20405 20342 20421 20423
spec 20385 20400 20386
subst 20404 20406 20343 20424 20425
* 1 20336
+ 20389 20427
* 5 20339
+ 20392 20429
= 20430 1
+ 20336 20427
+ 20339 20429
= 20433 20383
= 20429 1
+ 52 20148
+ 16523 20150
= 20437 1
+ 1 20148
+ 5 20150
= 20440 8
refl 20439
law 20442
subst 20441 20148 19871 20157 20443
+ 1 20150
= 20437 20445
refl 20436
law 20447
subst 20446 52 1 10962 20448
subst 20438 20439 20400 20444 20449
spec 16591 20066 16592
subst 20435 20436 20400 20450 20451
refl 20432
law 20453
subst 20434 20427 20400 20452 20454
+ 1 20429
= 20430 20456
= 20392 1
+ 10236 20189
+ 10236 20191
= 20460 1
+ 51 20189
+ 51 20191
= 20463 356
refl 20462
law 20465
subst 20464 20189 20066 20218 20466
= 20460 20222
refl 20459
law 20469
subst 20468 10236 51 10237 20470
subst 20461 20462 20336 20467 20471
spec 18669 20066 18670
subst 20458 20459 20336 20472 20473
refl 20428
law 20475
subst 20457 20389 20336 20474 20476
subst 20431 20432 20401 20455 20477
spec 16692 20336 20245
subst 20399 20428 20401 20478 20479
subst 20399 20401 20343 20426 20480
refl 20396
law 20482
subst 20398 20390 20343 20481 20483
+ 1 20393
= 20394 20485
refl 20391
law 20487
subst 20486 20389 20336 20474 20488
subst 20395 20396 20344 20484 20489
* 20338 1
+ 55 16690
= 20491 20492
spec 16693 356 16694
spec 20493 20336 20494
subst 20341 20391 20344 20490 20495
subst 20341 20344 19878 20388 20496
* 193 1
s 20498
* 20335 20499
* 20338 19868
= 20501 20491
= 19868 1
+ 20066 51
+ 20070 51
= 20505 1
+ 51 19862
+ 1 20507
spec 17994 19862 17996
+ 19862 51
+ 1 20510
+ 1304 51
+ 5 20512
= 20513 8
= 19933 20270
spec 15 19862 2984
spec 20515 51 20516
refl 20511
law 20518
subst 20514 20510 20507 20517 20519
spec 20106 51 20107
subst 20506 20511 20508 20520 20521
subst 20506 20508 20336 20509 20522
s 20066
= 1 20505
+ 20066 0
s 20526
+ 20070 0
s 20528
= 20529 193
add0 20066
law 20531
refl 20527
law 20533
subst 20530 20526 20066 20532 20534
addS 20066 0
law 20536
subst 20506 20527 20524 20535 20537
refl 20504
law 20539
subst 20525 20504 20524 20538 20540
= 19868 193
= 19867 1
* 356 1
* 16689 5
= 20545 1
+ 55 19862
+ 357 1304
= 20548 20270
refl 20547
law 20550
subst 20549 55 1 10964 20551
spec 16692 1 20245
subst 20546 20547 20066 20552 20553
= 19867 64
refl 20498
law 20556
subst 20555 193 356 19133 20557
subst 20543 20544 20066 20554 20558
refl 20499
law 20560
subst 20542 20498 20066 20559 20561
subst 20503 20524 20504 20541 20562
subst 20503 20504 20336 20523 20563
refl 20500
law 20565
subst 20502 20499 20336 20564 20566
* 1 19868
= 19869 20568
s 193
= 14134 1
+ 356 51
+ 16689 51
= 20573 1
+ 51 19114
+ 51 19082
= 20576 356
refl 20575
law 20578
subst 20577 19114 356 19116 20579
spec 18533 51 19110
subst 20574 20575 20335 20580 20581
s 356
= 1 20573
+ 356 0
s 20585
+ 16689 0
s 20587
= 20588 193
add0 356
law 20590
refl 20586
law 20592
subst 20589 20585 356 20591 20593
addS 356 0
law 20595
subst 20574 20586 20583 20594 20596
refl 20572
law 20598
subst 20584 20572 20583 20597 20599
= 14134 193
refl 20570
law 20602
subst 20601 193 356 19133 20603
subst 20571 20583 20572 20600 20604
subst 20571 20572 20335 20582 20605
* 20570 20499
refl 20607
law 20608
subst 20569 20570 20335 20606 20609
subst 19870 20500 20337 20567 20610
subst 19870 20337 19878 20497 20611
subst 19870 19878 19881 20334 20612
subst 19865 193 5 19866 20613
mp 19858 19859 20614
intro 20615
mp 19855 2984 20616
intro 20617
gen 20618
mp 196 19849 20619
intro 20620
dne 20621
intro 20622
gen 20623
mp 1312 19847 20624
intro 20625
spec 198 1 2984
spec 11254 1 11255
mp 1225 20628 2984
subst 3376 1 0 2984 3432
mp 11252 20629 20630
intro 20631
mp 192 20627 20632
intro 20633
gen 20634
mp 1303 20626 20635
intro 20636
imp 316 89
all 20638
+ 1415 5
= 20640 17
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
imp 340 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
* 193 5
spec 1289 20651 2984
spec 20650 17 20652
imp 348 89
all 20654
imp 20655 89
spec 20654 1 2984
= 20640 240
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
imp 340 20662
imp 20663 89
imp 20664 348
* 1341 1
+ 20666 5
= 20667 525
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
imp 13625 20672
imp 20673 89
imp 20674 13634
all 20675
= 309 608
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
imp 298 20681
imp 20682 89
= 608 300
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
imp 298 20688
imp 20689 89
imp 20683 20690
all 20691
all 20692
spec 1294 112 2984
spec 20693 17 20694
spec 20676 5 20695
spec 20665 1 20696
mp 316 20697 2984
mp 307 20657 20698
intro 20699
mp 20656 2984 20700
intro 20701
gen 20702
mp 20639 20653 20703
intro 20704
dne 20705
gen 20706
gen 20707
gen 20708
mp 1301 20637 20709
intro 20710
mp 298 2984 2984
intro 20712
intro 20713
mp 315 2984 20714
intro 20715
dne 20716
mp 298 2984 20717
mp 313 2984 2984
intro 20719
intro 20720
mp 315 2984 20721
intro 20722
dne 20723
spec 331 1 2984
+ 15932 17
= 20726 42
= 1415 328
spec 66 294 2984
spec 20728 1 20729
refl 309
law 20731
subst 20727 308 299 20730 20732
= 1 20726
subst 20734 309 127 2984 20732
subst 12470 309 300 20733 20735
mp 301 20725 20736
intro 20737
mp 333 2984 20738
intro 20739
gen 20740
mp 312 20724 20741
intro 20742
dne 20743
mp 304 20718 20744
intro 20745
intro 20746
gen 20747
gen 20748
gen 20749
gen 20750
mp 1295 20711 20751
intro 20752
= 279 168
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
imp 278 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 1288 20763
all 20764
= 7 168
imp 20766 89
all 20767
imp 20768 89
+ 1741 5
= 20770 0
imp 20771 89
all 20772
imp 20773 89
imp 20774 89
imp 20769 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
ind 1288
+ 58 0
= 20782 0
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
imp 1216 20787
imp 20788 89
spec 20778 0 2984
mp 1216 2984 19051
* 193 0
+ 20792 0
= 20793 0
spec 20784 0 2984
* 6 0
+ 20796 0
= 20797 1
mul0 193
law 20799
add0 20792
law 20801
subst 20798 20792 0 20800 20802
mp 20794 20795 20803
intro 20804
mp 20786 20791 20805
intro 20806
mp 20789 20790 20807
intro 20808
mp 20780 20781 20809
+ 249 5
= 20811 261
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 18155 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
mp 1282 2984 2984
intro 20822
intro 20823
mp 1284 2984 20824
intro 20825
dne 20826
+ 12836 5
= 20828 238
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
imp 392 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
= 6 261
imp 20839 89
= 13840 238
imp 20841 89
all 20842
imp 20843 89
+ 249 168
= 20845 261
imp 20846 89
all 20847
imp 20848 89
imp 20849 89
imp 20844 20850
imp 20851 89
spec 20836 6 2984
imp 19081 89
= 13845 5
imp 20855 89
all 20856
imp 20857 89
imp 20854 20858
imp 13196 20859
spec 210 6 2984
spec 20860 261 20861
mp 15176 20862 2984
mp 20840 20863 2984
mp 20844 2984 20864
+ 266 6
= 20866 168
spec 20847 1 2984
+ 246 168
= 20869 1
s 279
+ 246 17
s 20872
= 20873 193
refl 20871
law 20875
subst 20874 279 17 2984 20876
addS 266 5
law 20878
subst 20870 20871 168 20877 20879
mp 20867 20868 20880
intro 20881
mp 20849 20865 20882
intro 20883
mp 20852 20853 20884
intro 20885
mp 20838 2984 20886
intro 20887
+ 249 0
= 20889 261
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
imp 12948 20894
imp 20895 89
spec 20836 0 2984
spec 1216 112 2984
mp 12948 2984 20898
* 261 193
+ 20900 0
= 20901 168
spec 20891 193 2984
* 238 6
+ 20904 0
= 20905 1
+ 266 261
+ 246 238
= 20908 1
+ 64 1
+ 64 168
= 20910 20911
= 1 238
= 1 168
refl 6
law 20915
subst 20914 6 261 2984 20916
refl 261
law 20918
subst 20913 261 6 20917 20919
+ 58 6
refl 20921
law 20922
subst 20912 6 261 20920 20923
subst 20909 20866 168 20880 20924
mulS 261 1
law 20926
add0 20900
law 20928
subst 20906 20900 20907 20927 20929
subst 20906 20907 168 20925 20930
mp 20902 20903 20931
intro 20932
mp 20893 20899 20933
intro 20934
mp 20896 20897 20935
intro 20936
mp 20838 2984 20937
intro 20938
mp 20840 20888 20939
intro 20940
dne 20941
mp 20838 2984 20942
intro 20943
gen 20944
mp 1281 20827 20945
intro 20946
dne 20947
intro 20948
mp 278 2984 2984
intro 20950
intro 20951
mp 1284 2984 20952
intro 20953
dne 20954
mp 278 20949 20955
mp 20821 2984 20956
intro 20957
gen 20958
mp 1287 2984 20959
intro 20960
dne 20961
intro 20962
gen 20963
mp 20765 20810 20964
gen 20965
mp 1290 20753 20966
intro 20967
= 8 261
imp 20969 89
all 20970
imp 20971 89
imp 20972 1264
imp 1225 20973
all 20974
imp 20975 1268
imp 20976 89
imp 20977 89
imp 1225 20978
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
imp 1276 20983
all 20984
imp 216 89
all 20986
imp 20987 89
imp 20988 1264
imp 1225 20989
all 20990
imp 20991 200
imp 20992 89
imp 20993 89
imp 1225 20994
imp 20995 89
imp 20996 89
all 20997
imp 20998 89
ind 1276
= 59 168
imp 21001 89
all 21002
imp 21003 89
imp 20988 21004
imp 1225 21005
all 21006
imp 102 89
imp 21007 21008
imp 21009 89
imp 21010 89
imp 1216 21011
imp 21012 89
spec 20997 193 2984
= 356 0
imp 21015 89
all 21016
imp 21017 89
spec 181 0 2984
imp 108 1225
imp 1221 21020
all 21021
spec 125 51 2984
spec 21022 1 21023
spec 21021 0 21024
mp 1225 21025 2984
mp 20988 21026 2984
mp 21018 21019 21027
intro 21028
dne 21029
intro 21030
intro 21031
gen 21032
mp 21007 2984 21033
mp 102 21034 15822
intro 21035
mp 21010 20791 21036
intro 21037
mp 21013 21014 21038
intro 21039
mp 20999 21000 21040
= 8 238
imp 21042 89
all 21043
imp 21044 89
imp 21045 1264
imp 1225 21046
all 21047
imp 1504 89
imp 21048 21049
imp 21050 89
imp 21051 89
imp 1225 21052
imp 21053 89
imp 21054 89
all 21055
imp 21056 89
* 5 168
= 356 21058
imp 21059 89
all 21060
imp 21061 89
* 17 261
= 59 21063
imp 21064 89
all 21065
imp 21066 89
imp 20972 21067
imp 1225 21068
all 21069
= 113 21058
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
imp 21070 21075
imp 21076 89
imp 21077 89
imp 21062 21078
imp 21079 89
spec 21055 20312 2984
= 356 168
imp 21082 89
all 21083
imp 21084 89
spec 1232 1 2984
spec 1231 6 21086
mp 1225 21087 2984
spec 1216 5 2984
mp 21085 21088 21089
mp 21062 2984 21090
imp 20914 89
= 70 112
imp 21093 89
all 21094
imp 21095 89
= 70 148
imp 21097 89
all 21098
imp 21099 89
imp 21096 21100
spec 1245 1 2984
spec 1244 5 21102
spec 21101 168 21103
imp 1328 1376
imp 1225 21105
spec 21106 1 2984
mp 1225 21107 2984
spec 1247 17 18366
spec 209 168 18364
mp 20972 21110 2984
mp 21092 21111 2984
mp 278 21109 21112
mp 1260 21108 21113
mp 1264 21104 21114
mp 21067 2984 21115
intro 21116
= 64 21058
spec 21065 5 2984
= 18487 21063
subst 3376 1 168 2984 3432
* 1 261
= 266 21122
spec 66 168 2984
spec 21123 5 21124
subst 21120 168 1 21121 21125
mp 21118 21119 21126
intro 21127
mp 21067 2984 21128
intro 21129
mp 21092 21117 21130
intro 21131
dne 21132
intro 21133
intro 21134
gen 21135
mp 21070 2984 21136
= 8 21058
imp 21138 89
all 21139
imp 21140 89
spec 14965 1 14966
spec 15997 20312 21142
mp 121 21143 2984
spec 1255 1 2984
spec 1254 6 21145
mp 21085 21146 21089
mp 21141 21144 21147
mp 21074 21137 21148
intro 21149
mp 21077 21091 21150
intro 21151
mp 21080 21081 21152
intro 21153
intro 21154
mp 121 2984 2984
intro 21156
intro 21157
mp 1269 2984 21158
intro 21159
dne 21160
mp 121 21155 21161
intro 21162
mp 1267 2984 2984
intro 21164
intro 21165
mp 1269 2984 21166
intro 21167
dne 21168
mp 1267 21163 21169
intro 21170
mp 1270 2984 2984
intro 21172
intro 21173
mp 1272 2984 21174
intro 21175
dne 21176
mp 1270 21171 21177
intro 21178
mp 1272 2984 15133
intro 21180
dne 21181
mp 1225 21179 21182
intro 21183
mp 1273 21184 2984
mp 21057 2984 21185
intro 21186
gen 21187
mp 1275 2984 21188
intro 21189
dne 21190
intro 21191
gen 21192
mp 20985 21041 21193
gen 21194
mp 1278 20968 21195
intro 21196
+ 16526 1
= 21198 69
imp 21199 89
all 21200
imp 21201 89
= 25 16526
imp 21203 89
all 21204
imp 21205 89
= 113 17349
imp 21207 89
all 21208
imp 21209 89
+ 17349 1
= 21211 5
imp 21212 89
all 21213
imp 21214 89
imp 21215 121
imp 21210 21216
spec 15998 16523 15999
spec 21217 59 21218
= 5 16523
imp 10390 121
spec 110 5 2984
spec 21221 16523 21222
= 1 16526
refl 16523
law 21225
subst 21224 16523 5 16549 21226
mp 21220 21223 21227
mp 21206 21219 21228
= 21211 148
imp 21230 89
all 21231
imp 21232 89
imp 1225 21233
imp 18177 21234
= 147 17360
imp 21236 89
all 21237
imp 21238 89
imp 108 21239
imp 16048 21240
all 21241
= 402 112
imp 21243 89
all 21244
imp 21245 89
+ 11329 1
= 21247 148
imp 21248 89
all 21249
imp 21250 89
imp 108 21251
imp 21246 21252
all 21253
all 21254
spec 157 5 2984
spec 21255 5 21256
spec 21242 51 21257
spec 21235 1 21258
mp 15168 21259 15170
mp 1225 21260 2984
mp 21202 21229 21261
intro 21262
gen 21263
gen 21264
mp 1256 21197 21265
intro 21266
+ 19084 1
= 21268 19082
imp 21269 89
all 21270
imp 21271 89
= 6726 18
imp 21273 89
all 21274
imp 21275 89
imp 21276 15995
all 21277
spec 166 5 2984
spec 21278 1 21279
spec 164 51 21280
= 169 19082
imp 21282 89
all 21283
imp 21284 89
= 21268 168
imp 21286 89
all 21287
imp 21288 89
+ 17511 1
= 21290 261
imp 21291 89
all 21292
imp 21293 89
= 21290 5
imp 21295 89
all 21296
imp 21297 89
imp 13196 21298
imp 21294 21299
+ 16701 1
= 21301 17
imp 21302 89
all 21303
imp 21304 89
= 21301 5
imp 21306 89
all 21307
imp 21308 89
imp 108 21309
imp 21305 21310
all 21311
spec 125 19082 2984
spec 21312 6 21313
spec 21300 19114 21314
= 19082 6
imp 19086 21298
spec 110 19082 2984
spec 21317 6 21318
subst 20914 6 16689 19103 20916
subst 19086 16689 6 21320 19083
mp 21316 21319 21321
mp 21289 21315 21322
= 7 19082
imp 21324 89
all 21325
imp 21326 89
= 372 168
imp 21328 89
all 21329
imp 21330 89
imp 186 13196
imp 21331 21332
spec 13209 193 13210
spec 21333 19114 21334
mp 173 21335 2984
= 193 19114
imp 19113 186
spec 110 193 2984
spec 21338 19114 21339
subst 19117 19114 356 19116 19131
subst 19113 356 19114 21341 19133
mp 21337 21340 21342
mp 21327 21336 21343
mp 21285 21323 21344
mp 21272 21281 21345
intro 21346
gen 21347
gen 21348
mp 1249 21267 21349
intro 21350
= 2571 1313
imp 21352 89
all 21353
imp 21354 89
* 112 64
= 21356 69
spec 21353 64 2984
* 127 11324
= 21359 1
* 1234 5
* 17360 17
= 21362 18487
refl 21361
law 21364
subst 21363 1234 17 2984 21365
= 1 21362
spec 17867 1 17868
spec 17395 5 21368
subst 21367 21361 21356 21369 21365
subst 21360 21361 69 21366 21370
mp 21357 21358 21371
intro 21372
mp 21355 2984 21373
intro 21374
gen 21375
mp 1237 2984 21376
intro 21377
dne 21378
intro 21379
gen 21380
gen 21381
gen 21382
mp 1246 21351 21383
intro 21384
+ 10236 1
= 21386 69
imp 21387 89
all 21388
imp 21389 89
= 356 10236
imp 21391 89
all 21392
imp 21393 89
= 21386 5
imp 21395 89
all 21396
imp 21397 89
imp 21398 1225
imp 21394 21399
spec 21022 10236 21023
spec 21400 59 21401
= 51 10236
imp 3366 1225
spec 110 51 2984
spec 21404 10236 21405
= 1 10236
refl 10236
law 21408
subst 21407 10236 51 10237 21409
mp 21403 21406 21410
mp 21394 21402 21411
= 21386 148
imp 21413 89
all 21414
imp 21415 89
imp 1225 21416
imp 1438 21417
= 16059 17360
imp 21419 89
all 21420
imp 21421 89
imp 108 21422
imp 1324 21423
all 21424
spec 16074 5 16075
spec 21425 51 21426
spec 21418 1 21427
mp 1221 21428 2984
mp 1225 21429 2984
mp 21390 21412 21430
intro 21431
intro 21432
gen 21433
gen 21434
mp 1233 21385 21435
intro 21436
imp 97 1216
spec 175 0 2984
spec 21438 1 21439
mp 97 21440 18137
gen 21441
mp 1217 21437 21442
intro 21443
= 51 417
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
imp 416 21449
imp 21450 89
= 51 300
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 298 21456
imp 21457 89
= 51 441
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 439 21463
imp 21464 89
imp 21458 21465
imp 1197 21466
all 21467
all 21468
imp 21451 89
imp 21469 21470
imp 21471 89
imp 21472 89
imp 21451 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
spec 1210 51 2984
s 10236
= 412 21480
imp 21481 89
all 21482
imp 21483 89
* 1 21480
+ 21485 51
= 51 21486
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
imp 21484 21491
imp 21492 89
* 168 51
s 21494
= 7 21495
imp 21496 89
all 21497
imp 21498 89
* 1 21495
+ 21500 5
= 51 21501
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
imp 21499 21506
imp 21507 89
* 433 51
s 21509
= 432 21510
imp 21511 89
all 21512
imp 21513 89
* 1 21510
+ 21515 430
= 51 21516
imp 21517 89
all 21518
imp 21519 89
imp 21520 89
imp 21514 21521
imp 21522 89
imp 21508 21523
imp 1197 21524
all 21525
all 21526
imp 21493 89
imp 21527 21528
imp 21529 89
imp 21530 89
imp 21493 21531
imp 21532 89
spec 21476 51 2984
+ 411 0
= 21535 21480
spec 21482 0 2984
= 21535 1
+ 51 51
= 1 21480
= 21480 1
= 1 21539
= 21539 1
s 3483
= 21544 193
refl 21544
law 21546
subst 21545 3483 51 3485 21547
addS 51 0
law 21549
subst 21543 21544 411 21548 21550
refl 21539
law 21552
subst 21542 21539 411 21551 21553
= 21480 193
refl 21480
law 21556
subst 21555 10236 51 10237 21557
subst 21541 411 21539 21554 21558
subst 21540 21480 21539 21559 21557
+ 21539 0
add0 21539
law 21562
= 21535 19119
refl 21535
law 21565
subst 21564 411 21539 21554 21566
subst 21538 21561 21539 21563 21567
subst 21538 21539 21480 21560 21568
mp 21536 21537 21569
intro 21570
mp 21484 2984 21571
* 0 21480
+ 21573 51
= 51 21574
spec 21488 0 2984
= 1 21574
= 21574 1
= 21574 19114
= 21573 1
* 0 21539
spec 49 21539 2984
= 21573 48
refl 21573
law 21584
subst 21583 21480 21539 21559 21585
subst 21580 21581 0 21582 21586
refl 21574
law 21588
subst 21579 21573 0 21587 21589
subst 21578 10121 51 10122 21590
subst 21577 21574 51 21591 21589
mp 21575 21576 21592
intro 21593
mp 21490 21572 21594
intro 21595
mp 21493 2984 21596
mp 21527 2984 15224
mp 21493 21598 21596
intro 21599
mp 21530 21597 21600
intro 21601
mp 21533 21534 21602
intro 21603
mp 21478 21479 21604
intro 21605
mp 1212 21444 21606
intro 21607
imp 204 89
spec 236 1 2984
spec 235 5 21610
mp 21609 21611 2984
mp 186 2984 21612
intro 21613
dne 21614
intro 21615
gen 21616
gen 21617
mp 1193 21608 21618
intro 21619
spec 10567 0 10620
mp 1046 21621 2984
mp 371 21622 2984
intro 21623
mp 1173 2984 2984
intro 21625
intro 21626
mp 1175 2984 21627
intro 21628
dne 21629
mp 1173 21624 21630
intro 21631
mp 1175 2984 10627
intro 21633
dne 21634
mp 1046 21632 21635
intro 21636
mp 1176 2984 2984
intro 21638
intro 21639
mp 1178 2984 21640
intro 21641
dne 21642
mp 1176 21637 21643
intro 21644
mp 371 2984 2984
intro 21646
intro 21647
mp 1178 2984 21648
intro 21649
dne 21650
mp 371 21645 21651
intro 21652
mp 1179 21653 2984
mp 10304 2984 21654
intro 21655
gen 21656
mp 1181 2984 21657
intro 21658
dne 21659
mp 400 2984 21660
intro 21661
gen 21662
mp 1184 2984 21663
intro 21664
dne 21665
intro 21666
gen 21667
gen 21668
gen 21669
mp 1189 21620 21670
intro 21671
= 7 407
imp 21673 89
all 21674
imp 21675 89
imp 21676 9908
all 21677
imp 21678 89
imp 11411 21679
imp 21680 89
imp 21681 89
imp 371 21682
imp 21683 89
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
all 21688
imp 21689 89
= 112 8
imp 21691 89
imp 9082 21692
imp 21693 89
imp 21694 89
imp 21690 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
= 7 584
imp 21704 89
all 21705
imp 21706 89
imp 21707 5010
all 21708
imp 21709 89
imp 1912 21710
imp 21711 89
imp 21712 89
imp 371 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 9239 3849
imp 21722 89
imp 21723 89
imp 21721 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
= 169 13369
imp 21733 89
all 21734
imp 21735 89
+ 13374 17
= 127 21737
imp 21738 89
all 21739
imp 21740 89
imp 21741 89
imp 21736 21742
imp 21743 89
= 651 13261
imp 21745 89
all 21746
imp 21747 89
+ 13266 18
= 127 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 21748 21754
imp 21755 89
imp 21756 89
imp 9239 21757
imp 21758 89
imp 21759 89
imp 21744 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
all 21766
= 239 238
imp 21768 89
all 21769
imp 21770 89
spec 680 112 2984
spec 92 261 2984
mp 21771 21772 21773
= 7 955
imp 21775 89
all 21776
imp 21777 89
imp 21778 5129
all 21779
imp 21780 89
imp 2033 21781
imp 21782 89
imp 21783 89
imp 371 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 9397 4895
imp 21793 89
imp 21794 89
imp 21792 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
all 21801
imp 21802 89
= 7 393
imp 21804 89
all 21805
imp 21806 89
imp 21807 4782
all 21808
imp 21809 89
imp 11096 21810
imp 21811 89
imp 21812 89
imp 371 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
imp 21818 89
all 21819
imp 21820 89
= 3243 955
imp 21822 89
all 21823
imp 21824 89
imp 21825 400
= 11571 902
imp 21827 89
all 21828
imp 21829 89
= 11576 1796
imp 11601 559
imp 21832 89
imp 21833 89
imp 3287 21834
imp 21835 89
imp 21836 89
imp 21831 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 21830 21851
imp 21852 89
imp 21826 21853
imp 21854 89
imp 898 3180
all 21856
all 21857
imp 21858 12485
imp 21859 89
imp 21860 89
imp 424 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 638
imp 21870 89
imp 21871 89
imp 21855 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 21880 5938
imp 21881 89
imp 21882 89
imp 21821 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 1885 21781
imp 21892 89
imp 21893 89
imp 371 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
= 240 25
imp 21903 89
imp 9397 21904
imp 21905 89
imp 21906 89
imp 21902 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
spec 21889 5 2984
spec 21910 1 2984
= 240 364
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
imp 362 21919
imp 21920 89
= 240 617
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 615 21926
imp 21927 89
= 407 660
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
imp 658 21933
imp 21934 89
imp 21935 89
imp 9897 21936
imp 21937 89
imp 21938 89
imp 14275 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 21676 21947
all 21948
imp 21949 89
imp 21928 21950
imp 21951 89
imp 21952 89
imp 21921 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
spec 21719 112 2984
= 356 10569
imp 21960 89
all 21961
imp 21962 89
+ 10574 0
= 127 21964
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
imp 21963 21969
imp 21970 89
= 651 13851
imp 21972 89
all 21973
imp 21974 89
+ 13856 18
= 608 21976
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
imp 21975 21981
imp 21982 89
imp 21983 89
imp 820 21984
imp 21985 89
imp 21986 89
imp 14264 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 709 21995
all 21996
imp 21997 89
imp 21744 21998
imp 21999 89
imp 22000 89
imp 21971 22001
imp 22002 89
spec 21956 17 2984
mp 21971 2984 2984
mp 21744 2984 2984
= 7 846
imp 22007 89
all 22008
imp 22009 89
* 652 608
s 22011
= 651 22012
imp 22013 89
all 22014
imp 22015 89
* 1 22012
+ 22017 18
= 407 22018
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
imp 22016 22023
imp 22024 89
imp 22025 89
imp 9897 22026
imp 22027 89
imp 22028 89
imp 14497 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
imp 22010 22037
spec 22038 1 2984
imp 13192 186
imp 521 22040
spec 18132 525 18133
spec 22041 526 22042
mp 709 22043 2984
mp 13184 22044 13214
mp 2609 22039 22045
intro 22046
gen 22047
mp 21997 22006 22048
intro 22049
mp 22000 22005 22050
intro 22051
mp 22003 22004 22052
intro 22053
mp 21958 21959 22054
intro 22055
mp 21721 2984 22056
mp 9239 2984 2984
= 2379 13290
imp 22059 89
all 22060
imp 22061 89
+ 13295 525
= 240 22063
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
imp 22062 22068
imp 22069 89
imp 13315 12470
imp 22070 22071
* 2372 240
s 22073
= 169 22074
imp 22075 89
all 22076
imp 22077 89
* 1 22074
+ 22079 17
= 525 22080
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
imp 22078 22085
imp 22086 89
= 7 22074
imp 22088 89
all 22089
imp 22090 89
+ 22079 5
= 525 22092
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
imp 22091 22097
imp 22098 89
imp 22099 104
imp 22087 22100
all 22101
spec 14268 241 14289
spec 22102 127 22103
spec 22072 8 22104
mp 13274 22105 2984
mp 21756 22106 2984
mp 3848 22058 22107
intro 22108
mp 21723 22057 22109
intro 22110
mp 21726 21914 22111
intro 22112
mp 21912 21913 22113
intro 22114
intro 22115
mp 21756 2984 2984
intro 22117
intro 22118
mp 21758 2984 22119
intro 22120
dne 22121
mp 21756 22116 22122
intro 22123
intro 22058
intro 22125
mp 21758 2984 22126
intro 22127
dne 22128
mp 9239 22124 22129
intro 22130
mp 21759 2984 2984
intro 22132
intro 22133
mp 21761 2984 22134
intro 22135
dne 22136
mp 21759 22131 22137
intro 22138
intro 22006
intro 22140
mp 21761 2984 22141
intro 22142
dne 22143
mp 21744 22139 22144
intro 22145
mp 21762 22146 2984
mp 21891 2984 22147
intro 22148
gen 22149
mp 21764 2984 22150
intro 22151
dne 22152
mp 21803 2984 22153
intro 22154
gen 22155
mp 21767 21774 22156
intro 22157
dne 22158
intro 22159
mp 681 2984 2984
intro 22161
intro 22162
mp 683 2984 22163
intro 22164
dne 22165
mp 681 22160 22166
intro 22167
mp 683 2984 13419
intro 22169
dne 22170
mp 388 22168 22171
intro 22172
mp 684 2984 2984
intro 22174
intro 22175
mp 686 2984 22176
intro 22177
dne 22178
mp 684 22173 22179
intro 22180
mp 686 2984 21648
intro 22182
dne 22183
mp 371 22181 22184
intro 22185
mp 687 22186 2984
mp 21732 2984 22187
intro 22188
gen 22189
mp 689 2984 22190
intro 22191
dne 22192
mp 21703 2984 22193
intro 22194
gen 22195
mp 692 2984 22196
intro 22197
dne 22198
intro 22199
gen 22200
gen 22201
gen 22202
gen 22203
mp 1034 21672 22204
intro 22205
+ 1415 17
= 22207 240
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
imp 327 22212
imp 22213 89
+ 16100 112
= 22215 525
imp 22216 89
all 22217
imp 22218 89
imp 22219 89
imp 15913 22220
imp 22221 89
= 7 15268
imp 22223 89
all 22224
imp 22225 89
+ 16100 5
= 22227 525
imp 22228 89
all 22229
imp 22230 89
imp 22231 89
imp 22226 22232
imp 22233 89
imp 22234 10390
imp 22222 22235
+ 16112 17
= 22237 608
imp 22238 89
all 22239
imp 22240 89
imp 22241 89
imp 15307 22242
imp 22243 89
= 7 15303
imp 22245 89
all 22246
imp 22247 89
+ 16112 5
= 22249 608
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
imp 22248 22254
imp 22255 89
imp 22256 104
imp 22244 22257
all 22258
= 267 407
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
imp 265 22264
imp 22265 89
= 279 407
imp 22267 89
all 22268
imp 22269 89
imp 22270 89
imp 278 22271
imp 22272 89
imp 22273 104
imp 22266 22274
all 22275
all 22276
spec 291 127 2984
spec 22277 293 22278
spec 22259 5 22279
spec 22236 1 22280
+ 15273 5
= 525 22282
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
imp 22226 22287
imp 22288 89
imp 22289 22234
+ 16134 5
= 22291 608
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
imp 1462 22296
imp 22297 89
imp 1471 22298
all 22299
= 407 300
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
imp 298 22305
imp 22306 89
= 309 407
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
imp 298 22312
imp 22313 89
imp 22307 22314
all 22315
all 22316
spec 320 127 2984
spec 22317 112 22318
spec 22300 17 22319
spec 22290 5 22320
mp 336 22321 2984
mp 22214 22281 22322
spec 22290 1 22320
mp 348 22324 2984
mp 20664 22323 22325
intro 22326
intro 22327
gen 22328
gen 22329
gen 22330
gen 22331
gen 22332
mp 355 22206 22333
intro 22334
mp 306 2984 20714
intro 22336
dne 22337
mp 298 2984 22338
spec 22209 1 2984
= 20726 1
subst 22341 300 127 15852 20733
mp 310 22340 22342
intro 22343
mp 22211 2984 22344
intro 22345
gen 22346
mp 303 15845 22347
intro 22348
dne 22349
mp 313 22339 22350
intro 22351
intro 22352
gen 22353
gen 22354
gen 22355
gen 22356
mp 321 22335 22357
intro 22358
imp 251 89
all 22360
= 247 20872
= 6701 6844
imp 22363 11240
spec 12543 17 12544
spec 22364 246 22365
+ 12848 127
= 22367 1
+ 12836 112
+ 12848 112
= 22369 22370
imp 1260 10390
imp 121 22372
spec 214 5 2984
spec 22373 1 22374
= 372 241
imp 22376 89
all 22377
imp 22378 89
= 239 526
imp 22380 89
all 22381
imp 22382 89
+ 1714 112
= 22384 525
+ 12836 127
= 22386 525
imp 22387 204
imp 22385 22388
imp 22383 22389
= 453 609
imp 22391 89
all 22392
imp 22393 89
+ 527 127
= 22395 608
* 526 1
+ 22397 240
= 22398 608
imp 22399 204
imp 22396 22400
imp 22394 22401
all 22402
+ 610 240
= 22404 407
* 609 1
+ 22406 17
= 22407 407
imp 22408 204
imp 22405 22409
imp 2383 22410
all 22411
all 22412
= 239 1870
imp 22414 89
all 22415
imp 22416 89
+ 979 112
= 22418 584
* 846 1
+ 22420 17
= 22421 584
imp 22422 204
imp 22419 22423
imp 22417 22424
all 22425
all 22426
all 22427
= 247 955
= 250 955
imp 22430 204
imp 22429 22431
imp 245 22432
all 22433
all 22434
all 22435
all 22436
spec 259 240 2984
spec 22437 127 22438
spec 22428 17 22439
spec 22413 112 22440
spec 22403 1 22441
spec 22390 5 22442
mp 22379 22443 2984
mp 251 22444 2984
mp 248 22445 2984
mp 108 22375 22446
= 453 526
imp 22448 89
all 22449
imp 22450 89
= 22367 525
= 22369 525
imp 22453 1260
imp 22452 22454
imp 22451 22455
= 2379 609
imp 22457 89
all 22458
imp 22459 89
+ 527 240
= 22461 608
+ 22397 127
= 22463 608
imp 22464 204
imp 22462 22465
imp 22460 22466
all 22467
= 1784 846
imp 22469 89
all 22470
imp 22471 89
+ 610 525
= 22473 407
imp 22474 22409
imp 22472 22475
all 22476
all 22477
spec 22428 112 22439
spec 22478 17 22479
spec 22468 5 22480
spec 22456 1 22481
mp 245 22482 2984
mp 248 22483 2984
mp 251 22484 2984
mp 204 22447 22485
subst 3439 5 1 22486 3476
subst 3376 1 5 22487 3432
refl 20872
law 22489
subst 22371 5 1 22488 22490
= 1 22384
refl 250
law 22493
subst 22492 250 240 2984 22494
subst 12394 250 20872 22491 22495
subst 22368 240 20872 22496 2984
mp 22362 22366 22497
mp 11239 2984 22498
intro 22499
gen 22500
mp 22361 2984 22501
intro 22502
dne 22503
mp 37 2984 22504
intro 22505
gen 22506
mp 270 2984 22507
intro 22508
dne 22509
intro 22510
mp 283 2984 2984
intro 22512
intro 22513
mp 285 2984 22514
intro 22515
dne 22516
mp 283 22511 22517
intro 22518
mp 285 2984 20952
intro 22520
dne 22521
mp 278 22519 22522
intro 22523
mp 286 22524 2984
intro 22525
mp 271 2984 2984
intro 22527
intro 22528
mp 273 2984 22529
intro 22530
dne 22531
mp 271 22526 22532
intro 22533
mp 265 2984 2984
intro 22535
intro 22536
mp 273 2984 22537
intro 22538
dne 22539
mp 265 22534 22540
intro 22541
mp 274 22542 2984
intro 22543
intro 22544
gen 22545
gen 22546
gen 22547
gen 22548
mp 292 22359 22549
intro 22550
s 22367
+ 22552 1
= 22553 22367
imp 22554 89
all 22555
imp 22556 89
spec 181 247 2984
+ 22384 1
= 22559 22367
imp 22560 89
all 22561
imp 22562 89
= 22553 22384
imp 22564 89
all 22565
imp 22566 89
+ 13368 240
s 22568
+ 22569 1
* 526 17
+ 22571 127
= 22570 22572
imp 22573 89
all 22574
imp 22575 89
+ 22572 1
= 22577 5
imp 22578 89
all 22579
imp 22580 89
= 22570 5
imp 22582 89
all 22583
imp 22584 89
imp 22581 22585
imp 22576 22586
* 609 127
+ 22588 525
s 22589
+ 22590 1
= 22591 17
imp 22592 89
all 22593
imp 22594 89
= 22591 5
imp 22596 89
all 22597
imp 22598 89
imp 108 22599
imp 22595 22600
all 22601
s 247
spec 125 22603 2984
spec 22602 250 22604
spec 22587 247 22605
+ 12848 241
+ 22607 1
= 22608 22384
imp 22609 89
all 22610
imp 22611 89
= 22553 22607
imp 22613 89
all 22614
imp 22615 89
+ 13368 526
= 22570 22617
imp 22618 89
all 22619
imp 22620 89
+ 22617 1
= 22622 5
imp 22623 89
all 22624
imp 22625 89
imp 22626 22585
imp 22621 22627
spec 22602 20908 22604
spec 22628 250 22629
+ 12848 238
+ 22631 1
= 22632 22607
imp 22633 89
all 22634
imp 22635 89
= 22553 22631
imp 22637 89
all 22638
imp 22639 89
+ 13368 241
= 22570 22641
imp 22642 89
all 22643
imp 22644 89
+ 22641 1
= 22646 5
imp 22647 89
all 22648
imp 22649 89
imp 22650 22585
imp 22645 22651
+ 246 261
spec 22602 22653 22604
spec 22652 20908 22654
= 22603 22653
= 22552 1
imp 22657 22585
spec 110 22603 2984
spec 22658 22653 22659
= 1 22631
addS 246 112
law 22662
refl 22653
law 22664
subst 22661 22653 22603 22663 22665
mp 22656 22660 22666
mp 22640 22655 22667
+ 12848 1
= 22669 12848
imp 22670 89
all 22671
imp 22672 89
+ 13368 1
= 22674 13368
imp 22675 89
all 22676
imp 22677 89
+ 13368 5
= 22646 22679
imp 22680 89
all 22681
imp 22682 89
imp 11226 22683
imp 22678 22684
+ 22588 1
= 22686 22588
imp 22687 89
all 22688
imp 22689 89
+ 22588 17
+ 22691 1
+ 22588 5
= 22692 22693
imp 22694 89
all 22695
imp 22696 89
imp 108 22697
imp 22690 22698
all 22699
+ 14293 1
= 22701 112
imp 22702 89
all 22703
imp 22704 89
+ 14293 17
+ 22706 1
= 22707 135
imp 22708 89
all 22709
imp 22710 89
imp 108 22711
imp 22705 22712
all 22713
all 22714
spec 144 246 2984
spec 22715 246 22716
spec 22700 261 22717
spec 22685 238 22718
spec 92 246 2984
mp 22673 22719 22720
mp 245 22721 2984
mp 22636 22668 22722
mp 22616 22630 22723
+ 1714 1
= 22725 22384
imp 22726 89
all 22727
imp 22728 89
= 22608 1714
imp 22730 89
all 22731
imp 22732 89
= 22622 22571
imp 22734 89
all 22735
imp 22736 89
+ 22571 1
= 22738 5
imp 22739 89
all 22740
imp 22741 89
imp 22742 22626
imp 22737 22743
+ 22588 609
+ 22745 1
= 22746 17
imp 22747 89
all 22748
imp 22749 89
= 22746 5
imp 22751 89
all 22752
imp 22753 89
imp 108 22754
imp 22750 22755
all 22756
spec 125 20908 2984
spec 22757 249 22758
spec 22744 250 22759
* 241 168
+ 22761 1
= 22762 1714
imp 22763 89
all 22764
imp 22765 89
= 22608 22761
imp 22767 89
all 22768
imp 22769 89
* 526 261
= 22622 22771
imp 22772 89
all 22773
imp 22774 89
+ 22771 1
= 22776 5
imp 22777 89
all 22778
imp 22779 89
imp 22780 22626
imp 22775 22781
spec 22757 20904 22758
spec 22782 249 22783
= 20908 20904
= 22607 1
imp 22786 22626
spec 110 20908 2984
spec 22787 20904 22788
= 1 22761
mulS 238 5
law 22791
refl 20904
law 22793
subst 22790 20904 20908 22792 22794
mp 22785 22789 22795
mp 22770 22784 22796
= 22776 527
imp 22798 89
all 22799
imp 22800 89
imp 13196 22801
imp 13367 22802
= 1784 609
imp 22804 89
all 22805
imp 22806 89
* 609 17
+ 22808 1
= 22809 610
imp 22810 89
all 22811
imp 22812 89
imp 108 22813
imp 22807 22814
all 22815
* 846 17
+ 22817 1
= 22818 148
imp 22819 89
all 22820
imp 22821 89
imp 108 22822
imp 10421 22823
all 22824
all 22825
spec 157 238 2984
spec 22826 238 22827
spec 22816 6 22828
spec 22803 1 22829
mp 13363 22830 13402
mp 186 22831 2984
mp 22766 22797 22832
mp 22733 22760 22833
= 250 250
spec 22727 17 2984
mp 22835 22836 22494
intro 22837
mp 22729 22834 22838
mp 22612 22724 22839
mp 22567 22606 22840
= 250 247
= 22384 1
imp 22843 22581
spec 110 250 2984
spec 22844 247 22845
= 1 22367
refl 247
law 22848
subst 22847 247 240 2984 22849
subst 22843 240 247 22850 2984
mp 22842 22846 22851
mp 22563 22841 22852
mp 22557 22558 22853
intro 22854
mp 186 22855 21612
intro 22856
dne 22857
intro 22858
intro 22859
intro 22860
gen 22861
gen 22862
gen 22863
gen 22864
gen 22865
gen 22866
mp 260 22551 22867
intro 22868
imp 3376 89
spec 209 5 18364
imp 1268 1260
spec 206 5 2984
spec 22872 1 22873
mp 200 22874 2984
mp 204 22871 22875
spec 21221 1 21222
subst 3376 1 5 2984 3432
mp 104 22877 22878
mp 108 2984 22879
intro 22880
mp 22870 22876 22881
intro 22882
gen 22883
gen 22884
mp 237 22869 22885
intro 22886
imp 117 89
= 221 220
* 112 193
= 220 22890
= 17 112
imp 22891 22892
imp 1985 22893
= 22890 221
= 112 5
imp 22895 22896
imp 15995 22897
all 22898
spec 226 5 2984
spec 22899 17 22900
spec 22894 1 22901
imp 21049 1328
spec 206 17 2984
spec 22903 5 22904
mp 22888 22905 2984
mp 1339 22902 22906
* 112 6
= 1 22908
refl 220
law 22910
subst 22909 220 221 2984 22911
mp 22889 22907 22912
subst 3439 5 17 22913 3476
mp 37 2984 22914
intro 22915
= 22890 220
imp 22917 11239
imp 132 22918
* 127 193
= 22920 221
= 127 5
imp 22921 22922
imp 14962 22923
all 22924
spec 226 17 2984
spec 22925 5 22926
spec 22919 1 22927
mp 117 22928 2984
mp 222 22929 2984
mp 37 2984 22930
intro 22931
mp 22888 22916 22932
intro 22933
dne 22934
intro 22935
gen 22936
gen 22937
gen 22938
mp 230 22887 22939
intro 22940
= 20312 0
= 127 128
= 1 16707
refl 17515
law 22945
subst 22944 17515 112 17519 22946
subst 22943 0 1 20630 22947
subst 11315 113 17 2984 22948
intro 22949
= 20910 0
= 17184 0
imp 22952 191
spec 218 64 2984
spec 22953 1 22954
+ 11324 5
= 22956 1
= 1 21058
mulS 1 5
law 22959
refl 20312
law 22961
subst 22958 20312 20910 22960 22962
subst 22957 20312 0 2984 22963
mp 22951 22955 22964
mp 191 22950 22965
intro 22966
+ 22908 20312
+ 22908 0
= 22968 22969
+ 1 21058
= 22971 19119
= 21058 0
imp 22972 22973
+ 1 21063
= 22975 13
= 21063 5
imp 22976 22977
all 22978
spec 46 20312 2984
spec 22979 0 22980
spec 22974 22908 22981
* 127 168
+ 22983 21058
= 22984 1
* 113 6
* 6725 168
= 22987 1
* 17 6
* 112 168
= 22990 1
+ 22983 0
= 1 22992
add0 22908
law 22994
refl 22969
law 22996
subst 22993 22969 22908 22995 22997
= 1 22983
refl 22908
law 23000
subst 22999 22908 22989 2984 23001
subst 22991 22908 22969 22998 23002
* 1 168
= 22987 23004
refl 22986
law 23006
subst 23005 113 17 2984 23007
subst 22988 22989 22969 23003 23008
+ 17143 112
+ 64 23010
+ 1 23011
= 1 22987
* 6844 16689
+ 5 127
* 23015 19066
= 23016 1
+ 1 64
+ 23018 23010
+ 19346 1
+ 5 17184
= 23020 23021
spec 22 64 16473
spec 23022 23010 23023
* 1 16689
* 112 16689
+ 23025 23026
* 5 19066
* 127 19066
+ 23028 23029
= 23030 1
+ 23018 23026
+ 19346 23029
= 23033 23020
= 23029 1
+ 112 17143
spec 6702 17143 6703
+ 17349 148
* 127 51
+ 23039 146
= 23040 1
+ 112 148
+ 127 146
= 23043 128
refl 23042
law 23045
subst 23044 148 17143 17892 23046
= 23040 19656
spec 53 112 2984
refl 23038
law 23050
subst 23048 17349 112 23049 23051
subst 23041 23042 23036 23047 23052
* 127 356
+ 23039 2571
= 23054 23055
spec 19424 51 19425
spec 23056 5 23057
subst 23035 23038 23036 23053 23058
subst 23035 23036 23010 23037 23059
refl 23032
law 23061
subst 23034 23026 23010 23060 23062
+ 1 23029
= 23030 23064
= 23028 1
+ 52 64
+ 16523 11324
+ 1 11324
= 23068 23069
refl 23067
law 23071
subst 23070 52 1 10962 23072
spec 16591 5 16592
subst 23066 23067 23018 23073 23074
refl 23027
law 23076
subst 23065 23025 23018 23075 23077
subst 23031 23032 23019 23063 23078
* 23015 1
+ 59 2571
= 23080 23081
spec 79 112 16602
spec 23082 16689 23083
subst 23017 23027 23019 23079 23084
subst 23017 23019 23012 23024 23085
* 6844 6
* 23015 168
= 23088 23080
refl 23087
law 23090
subst 23089 6 16689 19103 23091
spec 6702 1 6703
subst 23005 113 6844 23093 23007
subst 22988 23087 23014 23092 23094
subst 22988 23014 23012 23086 23095
subst 23013 22986 23012 23096 23007
+ 23010 23018
+ 17166 127
+ 23099 19346
= 23100 1
+ 64 112
+ 1 23102
+ 17143 23103
+ 11324 127
+ 5 23105
+ 17166 23106
= 23107 1
+ 17143 23102
+ 1 23109
+ 17166 23105
+ 5 23111
= 23112 8
+ 17166 17184
+ 11324 18519
= 23114 23115
spec 19548 64 19549
spec 23116 112 23117
refl 23110
law 23119
subst 23113 23109 23011 23118 23120
spec 19548 1 19549
spec 18521 23102 23122
subst 23108 23110 23012 23121 23123
+ 112 23018
+ 17143 23125
+ 127 19346
+ 17166 23127
= 23128 18519
= 23127 1
+ 112 64
+ 1 23131
+ 127 11324
+ 5 23133
= 23134 8
spec 6702 64 6703
refl 23132
law 23137
subst 23135 23131 23102 23136 23138
spec 6676 64 16938
subst 23130 23132 23103 23139 23140
refl 23126
law 23142
subst 23129 23125 23103 23141 23143
+ 23099 1
+ 17166 128
= 23145 23146
+ 17275 5
+ 23148 1
= 23149 19544
all 23150
spec 23 17143 2984
spec 23151 112 23152
spec 23147 23018 23153
subst 23101 23126 23104 23144 23154
subst 23101 23104 23012 23124 23155
+ 23010 20312
+ 23099 21058
= 23158 23145
= 21058 1
= 21058 59
subst 23161 6 16689 19103 22962
subst 23160 23025 23018 23075 23162
refl 23157
law 23164
subst 23159 20312 23018 23163 23165
= 22984 22971
= 22983 1
= 22983 2571
subst 23169 6 16689 19103 23001
subst 23168 23026 23010 23060 23170
refl 22968
law 23172
subst 23167 22908 23010 23171 23173
subst 22985 23157 23098 23166 23174
subst 22985 23098 23012 23156 23175
subst 22985 23012 22986 23097 23176
subst 22985 22986 22969 23009 23177
mp 22970 22982 23178
mp 22942 22967 23179
mp 11239 2984 23180
intro 23181
gen 23182
mp 116 2984 23183
intro 23184
dne 23185
intro 23186
intro 23187
gen 23188
gen 23189
gen 23190
mp 227 22941 23191
intro 23192
+ 5 193
= 23194 0
= 193 0
imp 23195 23196
imp 217 23197
all 23198
= 19119 0
= 0 0
imp 23200 23201
ind 217
refl 0
law 23204
intro 23205
mp 23202 23203 23206
= 9 0
nz 8
law 23209
= 650 1
+ 17 6
= 1 23212
addS 5 1
law 23214
refl 23194
law 23216
subst 23213 23194 9 23215 23217
subst 23211 23194 0 2984 23218
mp 23208 23210 23219
intro 23220
dne 23221
intro 23222
intro 23223
gen 23224
mp 23199 23207 23225
gen 23226
mp 219 23193 23227
intro 23228
spec 13209 1 13210
spec 18131 5 23230
spec 14115 1 14116
mp 108 23232 2984
mp 187 23233 2984
mp 186 23231 23234
mp 204 23235 2984
mp 15209 15210 23236
intro 23237
dne 23238
intro 23239
intro 23240
gen 23241
gen 23242
mp 215 23229 23243
intro 23244
mp 192 20627 2984
spec 1978 1 2984
+ 238 5
= 23248 1
= 1 133
refl 135
law 23251
subst 23250 135 17 2984 23252
subst 12850 17 135 23253 12858
= 23248 128
+ 51 6844
+ 112 193
+ 127 6
= 1 23258
= 23258 1
+ 112 356
+ 127 16689
= 23262 1
+ 51 113
+ 51 6725
= 23265 356
refl 23264
law 23267
subst 23266 113 6844 23093 23268
+ 127 356
+ 51 128
= 23270 23271
spec 6714 51 6715
spec 23272 1 23273
subst 23263 23264 23256 23269 23274
= 23258 128
refl 23257
law 23277
subst 23276 193 356 19133 23278
subst 23260 23261 23256 23275 23279
subst 23259 23257 23256 23280 23278
+ 17304 1
+ 16671 5
= 23283 1
+ 16671 1
= 23285 23271
spec 18534 112 18535
spec 23286 1 23287
subst 23284 23264 23256 23269 23288
= 23248 13
refl 372
law 23291
subst 23290 261 17304 17529 23292
subst 23249 23282 23256 23289 23293
subst 23249 23256 23257 23281 23294
subst 23255 193 5 19866 23295
subst 23249 135 17 23254 23296
mp 1939 23247 23297
intro 23298
mp 1980 2984 23299
intro 23300
gen 23301
mp 196 23246 23302
intro 23303
dne 23304
mp 1942 2984 23305
intro 23306
= 112 113
= 1 17515
refl 19089
law 23310
subst 23309 19089 17 19494 23311
subst 23308 0 1 20630 23312
subst 3365 25 5 2984 23313
mp 37 2984 23314
intro 23315
dne 23316
mp 1942 2984 23317
intro 23318
mp 192 23307 23319
intro 23320
dne 23321
mp 1942 2984 23322
intro 23323
gen 23324
mp 107 2984 23325
intro 23326
dne 23327
intro 23328
intro 23329
gen 23330
gen 23331
mp 211 23245 23332
intro 23333
= 8 168
imp 23335 89
all 23336
imp 23337 89
imp 1190 23338
all 23339
imp 206 23340
all 23341
imp 97 89
imp 23343 20988
all 23344
ind 206
mp 97 2984 18137
intro 23347
dne 23348
intro 23349
gen 23350
mp 23345 23346 23351
= 25 261
imp 23353 89
all 23354
imp 23355 89
spec 175 1 2984
spec 174 17 23357
spec 22903 1 2984
= 239 6
imp 23360 89
all 23361
imp 23362 89
imp 1504 23363
spec 175 17 2984
spec 23364 1 23365
mp 121 23366 2984
subst 13206 193 5 19866 23367
mp 1942 2984 23368
intro 23369
mp 1268 23359 23370
mp 1260 23358 23371
subst 21045 193 5 19866 23372
mp 23356 2984 23373
intro 23374
gen 23375
mp 196 23246 23376
intro 23377
dne 23378
mp 23338 2984 23379
intro 23380
spec 97 6 2984
subst 20972 0 1 20630 23382
mp 23338 2984 23383
intro 23384
mp 192 23381 23385
intro 23386
dne 23387
intro 23388
gen 23389
intro 23390
gen 23391
mp 23342 23352 23392
mp 207 23334 23393
intro 23394
imp 23196 89
= 6 193
imp 23397 89
all 23398
imp 23399 89
imp 23396 23400
imp 198 23401
all 23402
imp 23201 89
= 0 193
imp 23405 89
all 23406
imp 23407 89
imp 23404 23408
ind 198
mp 23201 2984 23205
intro 23411
dne 23412
intro 23413
mp 23409 23410 23414
= 193 193
spec 23398 1 2984
refl 193
law 23418
mp 23416 23417 23419
intro 23420
intro 23421
intro 23422
gen 23423
mp 23403 23415 23424
mp 199 23395 23425
intro 23426
mp 186 23231 2984
spec 110 1 2984
spec 109 5 23429
subst 3439 5 1 2984 3476
mp 3376 23430 23431
mp 204 23428 23432
mp 15209 15210 23433
intro 23434
intro 23435
gen 23436
gen 23437
mp 190 23427 23438
intro 23439
nz 1
law 23441
= 23194 19087
+ 1 6
= 23444 19119
= 6 0
imp 23445 23446
+ 1 168
= 23448 13
= 168 5
imp 23449 23450
all 23451
spec 46 193 2984
spec 23452 0 23453
spec 23447 5 23454
= 23212 1
= 1 19089
refl 19087
law 23458
subst 23457 19087 5 19093 23459
subst 19065 5 19087 23460 2984
+ 17 16689
= 23462 1
+ 17 356
= 23464 19075
spec 16778 51 16779
spec 23465 1 23466
subst 23463 17993 19062 19073 23467
= 23212 25
subst 23469 193 356 19133 23217
subst 23456 17992 19062 23468 23470
subst 23456 19062 7 19108 23471
subst 23456 7 19087 23461 23472
mp 23443 23455 23473
mp 23196 23442 23474
mp 89 2984 23475
intro 23476
gen 23477
mp 179 2984 23478
intro 23479
dne 23480
intro 23481
gen 23482
mp 182 23440 23483
intro 23484
spec 21329 1 2984
+ 261 5
= 23487 193
= 1 135
refl 25
law 23490
subst 23489 25 5 2984 23491
subst 3439 5 25 23492 3476
= 23487 1
+ 51 42
s 25
s 135
= 1 23497
= 23497 1
+ 42 51
+ 5 112
+ 23501 51
= 23502 1
+ 1 19066
spec 17994 17 17996
+ 1 19084
+ 5 17511
= 23507 8
refl 23506
law 23509
subst 23508 19084 19066 19489 23510
+ 23501 1
= 23512 16776
spec 22 17 16473
spec 23513 51 23514
subst 23503 23506 23504 23511 23515
subst 23503 23504 23495 23505 23516
s 42
= 1 23502
+ 42 0
s 23520
+ 23501 0
s 23522
= 23523 193
add0 42
law 23525
refl 23521
law 23527
subst 23524 23520 42 23526 23528
addS 42 0
law 23530
subst 23503 23521 23518 23529 23531
refl 23500
law 23533
subst 23519 23500 23518 23532 23534
= 23497 193
spec 6845 1 6846
refl 23496
law 23538
subst 23536 25 42 23537 23539
subst 23499 23518 23500 23535 23540
subst 23499 23500 23495 23517 23541
subst 23498 23496 23495 23542 23539
+ 17304 5
= 23544 1
+ 51 135
= 23546 356
refl 19075
law 23548
subst 23547 25 42 23537 23549
= 23282 23264
spec 18534 17 18535
spec 23551 1 23552
subst 23545 19075 23495 23550 23553
= 23487 13
refl 169
law 23556
subst 23555 168 19066 19504 23557
subst 23494 19074 23495 23554 23558
subst 23494 23495 23496 23543 23559
subst 23488 25 5 23493 23560
mp 170 23486 23561
intro 23562
mp 21331 2984 23563
intro 23564
gen 23565
mp 107 2984 23566
intro 23567
dne 23568
intro 23569
gen 23570
gen 23571
mp 176 23485 23572
intro 23573
spec 130 1 2984
+ 113 5
= 23576 18
= 6726 113
= 6725 112
imp 23578 23579
= 14668 8
= 14667 5
imp 23581 23582
all 23583
spec 40 113 2984
spec 23584 17 23585
spec 23580 5 23586
+ 6725 17
= 23588 1
+ 1 23501
+ 133 5
= 1 23591
= 23591 1
+ 17 127
+ 23594 5
= 23595 1
+ 5 6844
spec 32 112 16794
+ 17 6725
= 23599 25
refl 16776
law 23601
subst 23600 113 6844 23093 23602
+ 23594 1
+ 17 128
= 23604 23605
spec 16431 112 16432
spec 23606 1 23607
subst 23596 16776 23597 23603 23608
subst 23596 23597 23590 23598 23609
= 23591 13
spec 6702 5 6703
refl 159
law 23613
subst 23611 135 23501 23612 23614
subst 23593 23512 23590 23610 23615
subst 23592 159 23590 23616 23614
+ 6844 5
+ 23015 17
= 23619 1
+ 1 135
+ 5 133
= 23622 8
refl 23621
law 23624
subst 23623 135 23501 23612 23625
+ 23015 1
= 23627 6675
spec 22 112 16473
spec 23628 5 23629
subst 23620 23621 23590 23626 23630
= 23588 42
refl 23576
law 23633
subst 23632 113 6844 23093 23634
subst 23589 23618 23590 23631 23635
subst 23589 23590 159 23617 23636
subst 23589 159 18 2984 23637
mp 23577 23587 23638
mp 114 23575 23639
intro 23640
mp 132 2984 23641
intro 23642
gen 23643
mp 162 2984 23644
intro 23645
dne 23646
intro 23647
gen 23648
gen 23649
gen 23650
mp 167 23574 23651
intro 23652
* 240 112
+ 23654 1
= 23655 146
imp 23656 89
all 23657
imp 23658 89
* 525 127
+ 23660 1
= 23661 23654
imp 23662 89
all 23663
imp 23664 89
+ 17143 2571
+ 23654 23666
= 23667 146
spec 23663 23666 2984
+ 17166 64
+ 23660 23670
= 23671 11356
= 1 16322
refl 1420
law 23674
subst 23673 1420 127 2984 23675
subst 12410 127 1420 23676 12559
* 16322 5
+ 17166 23678
+ 23660 23679
* 16322 1
= 23680 23681
= 1 6725
refl 113
law 23684
subst 23683 113 17 2984 23685
subst 12850 17 113 23686 12858
= 23680 1
+ 17143 17275
+ 12354 23689
+ 64 23690
* 1420 113
* 16322 6725
= 1 23693
= 23693 1
+ 5 240
* 23696 6844
+ 17 525
* 23698 23015
= 23699 1
+ 64 17143
+ 12354 17275
+ 23701 23702
+ 11324 17166
* 127 525
+ 2199 23705
+ 23704 23706
= 23707 1
+ 17143 23702
+ 64 23709
+ 17166 23706
+ 11324 23711
= 23712 17184
+ 17166 16401
+ 2199 18519
= 23714 23715
spec 19548 12354 19549
spec 23716 17275 23717
refl 23710
law 23719
subst 23713 23709 23690 23718 23720
+ 23704 1
= 23722 23115
spec 17295 17143 17296
spec 23723 23702 23724
subst 23708 23710 23691 23721 23725
* 5 6844
* 240 6844
+ 23727 23728
* 17 23015
* 525 23015
+ 23730 23731
= 23732 1
+ 23701 23728
+ 23704 23731
= 23735 23722
= 23731 1
+ 9083 23654
+ 12079 23660
= 23739 1
+ 12354 23654
+ 2199 23660
= 23742 16401
spec 11335 112 11336
refl 23741
law 23745
subst 23743 23654 17275 23744 23746
+ 1 23660
= 23739 23748
refl 23738
law 23750
subst 23749 9083 12354 17000 23751
subst 23740 23741 23702 23747 23752
* 525 8
+ 12079 9240
= 23754 23755
* 608 8
+ 11366 9398
= 23757 23758
all 23759
spec 74 240 2984
spec 23760 1 23761
spec 23756 112 23762
subst 23737 23738 23702 23753 23763
refl 23734
law 23765
subst 23736 23728 23702 23764 23766
+ 1 23731
= 23732 23768
= 23730 1
+ 59 17143
+ 69 17166
= 23772 19368
refl 23771
law 23774
subst 23773 59 64 18579 23775
spec 16540 1 16541
spec 72 112 23777
subst 23770 23771 23701 23776 23778
refl 23729
law 23780
subst 23769 23727 23701 23779 23781
subst 23733 23734 23703 23767 23782
* 23698 1
+ 70 9240
= 23784 23785
* 135 1
+ 1234 59
= 23787 23788
all 23789
spec 80 5 2984
spec 23790 240 23791
spec 23786 6844 23792
subst 23700 23729 23703 23783 23793
subst 23700 23703 23691 23726 23794
* 23696 113
* 23698 6725
= 23797 23784
refl 23796
law 23799
subst 23798 113 6844 23093 23800
* 1 6725
= 23693 23802
spec 16633 5 16634
refl 23692
law 23805
subst 23803 1420 23696 23804 23806
subst 23695 23796 23697 23801 23807
subst 23695 23697 23691 23795 23808
subst 23694 23692 23691 23809 23806
+ 12354 17143
+ 64 23811
+ 17275 23812
+ 2199 17166
+ 11324 23814
+ 23705 23815
= 23816 1
+ 17275 23811
+ 64 23818
+ 23705 23814
+ 11324 23820
= 23821 17184
= 23820 1
+ 17275 17143
+ 12354 23824
+ 23705 17166
+ 2199 23826
= 23827 16401
+ 23705 1
+ 1 23705
= 23829 23830
spec 15 17275 2984
spec 23831 17143 23832
refl 23825
law 23834
subst 23828 23824 23689 23833 23835
+ 23705 16401
+ 2199 23829
= 23837 23838
* 240 608
+ 23840 8
+ 23840 1
+ 5 23842
= 23841 23843
all 23844
spec 34 17275 2984
spec 23845 12354 23846
spec 23839 17143 23847
subst 23823 23825 23690 23836 23848
refl 23819
law 23850
subst 23822 23818 23690 23849 23851
+ 23705 17184
+ 11324 23829
= 23853 23854
spec 23845 64 23846
spec 23855 23811 23856
subst 23817 23819 23691 23852 23857
* 1420 1
+ 17143 23859
+ 17275 23860
+ 23705 23679
= 23862 23829
= 23679 1
+ 64 12354
+ 17143 23865
+ 11324 2199
+ 17166 23867
= 23868 1
+ 17143 12354
+ 64 23870
+ 17166 2199
+ 11324 23872
= 23873 17184
spec 19369 12354 19370
refl 23871
law 23876
subst 23874 23870 23811 23875 23877
spec 23116 12354 23117
subst 23869 23871 23812 23878 23879
= 23679 18519
= 23678 1
* 23696 1
* 23698 5
= 23884 1
+ 59 9083
+ 69 12079
= 23887 1
+ 64 9083
+ 11324 12079
= 23890 17184
refl 23889
law 23892
subst 23891 9083 12354 17000 23893
= 23887 17004
refl 23886
law 23896
subst 23895 59 64 18579 23897
subst 23888 23889 23865 23894 23898
spec 23786 1 23792
subst 23885 23886 23865 23899 23900
= 23678 64
refl 23859
law 23903
subst 23902 1420 23696 23804 23904
subst 23882 23883 23865 23901 23905
refl 23860
law 23907
subst 23881 23859 23865 23906 23908
subst 23864 23866 23812 23880 23909
refl 23861
law 23911
subst 23863 23860 23812 23910 23912
+ 1 23679
= 23680 23914
+ 23654 23860
refl 23916
law 23917
subst 23915 23654 17275 23744 23918
subst 23688 23861 23813 23913 23919
subst 23688 23813 23691 23858 23920
subst 23688 23691 23692 23810 23921
subst 23682 113 17 23687 23922
subst 23672 1420 127 23677 23923
mp 23668 23669 23924
intro 23925
mp 23665 2984 23926
intro 23927
gen 23928
mp 116 2984 23929
intro 23930
dne 23931
mp 23659 2984 23932
intro 23933
gen 23934
mp 131 2984 23935
intro 23936
dne 23937
intro 23938
intro 23939
gen 23940
gen 23941
gen 23942
gen 23943
mp 158 23653 23944
intro 23945
+ 1861 1
= 23947 133
imp 23948 89
all 23949
imp 23950 89
+ 11140 1
= 23952 1861
imp 23953 89
all 23954
imp 23955 89
+ 1861 8
= 23957 133
spec 23954 8 2984
+ 11140 18
= 23960 6844
+ 16322 1
= 23960 23962
= 23960 1
+ 112 240
+ 5 23965
+ 1 23966
+ 1420 113
+ 16322 6725
= 1 23969
= 23969 1
+ 23696 6844
+ 23698 23015
= 23973 1
+ 1 23965
+ 5 23975
spec 32 23965 16794
+ 240 6844
+ 5 23978
+ 525 23015
+ 17 23980
= 23981 25
= 23980 1
+ 1 1861
+ 5 11140
= 23985 8
spec 16633 112 16634
refl 23984
law 23988
subst 23986 1861 23965 23987 23989
+ 525 8
+ 5 853
= 23991 23992
+ 608 8
+ 5 9002
= 23994 23995
all 23996
spec 34 240 2984
spec 23997 1 23998
spec 23993 112 23999
subst 23983 23984 23975 23990 24000
refl 23979
law 24002
subst 23982 23978 23975 24001 24003
+ 23698 1
+ 17 853
= 24005 24006
spec 16431 240 16432
spec 24007 6844 24008
subst 23974 23979 23976 24004 24009
subst 23974 23976 23967 23977 24010
+ 23696 113
+ 23698 6725
= 24013 24005
refl 24012
law 24015
subst 24014 113 6844 23093 24016
+ 1 6725
= 23969 24018
refl 23968
law 24020
subst 24019 1420 23696 23804 24021
subst 23971 24012 23972 24017 24022
subst 23971 23972 23967 24011 24023
subst 23970 23968 23967 24024 24021
+ 23965 13
+ 127 525
+ 24027 6739
= 24028 1
+ 1 23696
+ 112 24030
+ 5 23698
+ 127 24032
= 24033 1
+ 112 23696
+ 1 24035
+ 127 23698
+ 5 24037
= 24038 8
+ 127 25
= 24040 23605
spec 6714 5 6715
spec 24041 240 24042
refl 24036
law 24044
subst 24039 24035 23966 24043 24045
spec 6676 23696 16938
subst 24034 24036 23967 24046 24047
+ 240 13
+ 112 24049
+ 525 6739
+ 127 24051
= 24052 128
= 24051 1
+ 1 1420
+ 5 16322
= 24056 8
refl 24055
law 24058
subst 24057 1420 23696 23804 24059
spec 23993 5 23999
subst 24054 24055 24030 24060 24061
refl 24050
law 24063
subst 24053 24049 24030 24062 24064
+ 24027 1
+ 127 853
= 24066 24067
+ 1420 1
= 24069 6711
all 24070
spec 23 112 2984
spec 24071 240 24072
spec 24068 13 24073
subst 24029 24050 24031 24065 24074
subst 24029 24031 23967 24048 24075
+ 23965 8
+ 24027 18
= 24078 24066
refl 24077
law 24080
subst 24079 8 13 6778 24081
+ 1 18
= 23960 24083
refl 23957
law 24085
subst 24084 1861 23965 23987 24086
subst 23964 24077 24026 24082 24087
subst 23964 24026 23967 24076 24088
subst 23964 23967 23968 24025 24089
subst 23963 113 17 23687 24090
subst 23961 1420 127 23677 24091
mp 23958 23959 24092
intro 24093
mp 23956 2984 24094
intro 24095
gen 24096
mp 116 2984 24097
intro 24098
dne 24099
mp 23951 2984 24100
intro 24101
gen 24102
mp 131 2984 24103
intro 24104
dne 24105
intro 24106
intro 24107
gen 24108
gen 24109
gen 24110
gen 24111
mp 145 23946 24112
intro 24113
= 6674 17
spec 21244 8 2984
+ 240 18
= 24117 1
= 24117 13
= 1 14667
subst 24120 6725 112 2984 14796
refl 112
law 24122
subst 18320 112 6725 24121 24123
+ 1 23015
+ 14667 5
= 1 24126
= 24126 1
+ 14969 5
= 24129 1
+ 5 6701
spec 32 127 16794
+ 17 1420
= 24133 25
spec 16702 1 16703
refl 6675
law 24136
subst 24134 128 6701 24135 24137
+ 14969 1
+ 17 402
= 24139 24140
spec 16431 127 16432
spec 24141 1 24142
subst 24130 6675 24131 24138 24143
subst 24130 24131 24125 24132 24144
= 24126 13
spec 16702 5 16703
refl 6726
law 24148
subst 24146 6725 23015 24147 24149
subst 24128 23627 24125 24145 24150
subst 24127 6726 24125 24151 24149
+ 127 13
+ 240 6739
= 24154 1
+ 5 14667
= 24156 8
refl 24018
law 24158
subst 24157 6725 23015 24147 24159
all 23993
spec 34 127 2984
spec 24161 1 24162
spec 6713 5 24163
subst 24155 24018 24125 24160 24164
= 24117 402
refl 6674
law 24167
subst 24166 8 13 6778 24168
subst 24118 24153 24125 24165 24169
subst 24118 24125 6726 24152 24170
subst 24119 6725 112 24124 24171
subst 24118 113 17 23687 24172
mp 24115 24116 24173
intro 24174
mp 21246 2984 24175
intro 24176
gen 24177
mp 116 2984 24178
intro 24179
dne 24180
mp 15995 2984 24181
intro 24182
gen 24183
mp 116 2984 24184
intro 24185
dne 24186
intro 24187
intro 24188
gen 24189
gen 24190
gen 24191
mp 126 24114 24192
intro 24193
= 19087 1
spec 106 0 2984
= 19089 1
subst 24197 5 1 2984 19093
mp 24195 24196 24198
intro 24199
intro 24200
gen 24201
gen 24202
mp 111 24194 24203
intro 24204
= 19114 193
spec 100 51 2984
= 1 6
subst 24208 193 356 19133 23419
subst 19118 356 193 24209 19116
mp 24206 24207 24210
intro 24211
gen 24212
mp 103 24205 24213
intro 24214
spec 95 1 2984
spec 3 1 2984
mp 3 24216 24217
intro 24218
gen 24219
mp 98 24215 24220
intro 24221
= 19119 1
spec 90 0 2984
mp 24223 24224 19123
intro 24225
gen 24226
mp 93 24222 24227
intro 24228
* 69 193
* 17 221
= 24230 24231
imp 84 24232
all 24233
* 59 0
* 1 0
* 5 24236
= 24235 24237
ind 84
* 69 0
= 24240 1
* 5 0
* 17 0
= 24243 70
= 1 24242
mul0 1
law 24246
refl 24236
law 24248
subst 24245 24236 0 24247 24249
refl 24242
law 24251
subst 24244 0 24236 24250 24252
= 1 24243
mul0 5
law 24255
subst 24254 24242 0 24256 24252
subst 11252 24242 24237 24253 24257
mul0 59
law 24259
subst 24241 0 24237 24258 24260
mp 24238 24239 24261
* 1313 6
= 24263 1
+ 82 69
* 1313 5
+ 24266 1313
= 24267 1
+ 83 69
+ 19789 1313
= 24270 1
+ 59 5
* 17 24272
+ 69 17
* 112 24274
= 24275 1234
= 1 22989
mulS 5 1
law 24278
refl 221
law 24280
subst 24277 221 24272 24279 24281
refl 24273
law 24283
subst 24276 24272 221 24282 24284
= 1 24275
+ 69 1
* 112 24287
+ 19789 1234
= 24288 24289
spec 17363 59 17364
spec 24290 5 24291
subst 24286 24273 24269 24292 24284
subst 24271 24273 24231 24285 24293
= 24267 18871
refl 24265
law 24296
subst 24295 82 83 2984 24297
subst 24268 24269 24231 24294 24298
mulS 69 1
law 24300
subst 24264 24265 24231 24299 24301
intro 24302
gen 24303
mp 24234 24262 24304
gen 24305
gen 24306
mp 87 24229 24307
intro 24308
* 6615 5
= 24310 1
* 1 18
* 5 6615
= 24313 1
+ 18487 64
+ 17143 11324
= 24316 1
+ 70 64
+ 148 11324
+ 148 1
= 24319 24320
spec 66 1 2984
spec 65 5 24322
refl 24318
law 24324
subst 24321 64 59 24323 24325
= 24316 23069
spec 65 17 24322
refl 24315
law 24329
subst 24327 18487 70 24328 24330
subst 24317 24318 77 24326 24331
* 5 113
+ 17143 59
= 24333 24334
spec 73 17 16577
spec 24335 5 24336
subst 24314 24315 77 24332 24337
* 6615 1
* 1 6615
= 24339 24340
spec 66 18 2984
spec 24341 1 24342
subst 24311 24312 77 24338 24343
gen 24344
gen 24345
gen 24346
mp 81 24309 24347
intro 24348
* 17 23194
+ 69 220
= 24350 24351
imp 72 24352
all 24353
* 5 19119
+ 59 24242
= 24355 24356
ind 72
* 17 19087
= 24359 1
+ 59 0
+ 69 0
= 24362 24287
refl 24361
law 24364
subst 24363 0 24242 24257 24365
= 1 24362
add0 59
law 24368
subst 24367 24361 59 24369 24365
subst 10234 24361 24356 24366 24370
= 24359 70
refl 24355
law 24373
subst 24372 19119 1 19123 24374
subst 24360 59 24356 24371 24375
mp 24357 24358 24376
* 112 23212
= 24378 1
* 17 9
* 112 650
= 24381 1
+ 68 17
* 112 18
+ 24384 112
= 24385 1
+ 71 17
+ 1313 148
+ 24388 112
= 24389 1
+ 70 17
+ 69 24391
+ 148 112
+ 1313 24393
+ 1313 1
= 24394 24395
mulS 17 1
law 24397
subst 22909 220 24391 24398 22911
refl 24392
law 24400
subst 24396 24391 220 24399 24401
+ 24388 1
+ 1313 24320
= 24403 24404
+ 12263 5
+ 24406 1
+ 12263 8
= 24407 24408
all 24409
spec 23 69 2984
spec 24410 70 24411
spec 24405 17 24412
subst 24390 24392 24351 24402 24413
= 24385 6844
refl 24383
law 24416
subst 24415 68 71 2984 24417
subst 24386 24387 24351 24414 24418
mulS 17 8
law 24420
subst 24382 24383 24351 24419 24421
= 24378 1234
refl 24350
law 24424
subst 24423 23194 9 23215 24425
subst 24379 24380 24351 24422 24426
intro 24427
gen 24428
mp 24354 24377 24429
gen 24430
gen 24431
mp 75 24349 24432
intro 24433
= 221 20651
imp 65 24435
all 24436
= 24236 48
ind 65
= 24242 1
* 0 5
= 1 24441
spec 49 1 2984
refl 48
law 24444
subst 24442 48 0 24443 24445
subst 24440 0 48 24446 24247
mp 24438 24439 24447
= 22989 1
= 24274 1
+ 64 5
= 1 14131
spec 62 1 2984
spec 61 5 24453
refl 20651
law 24455
subst 24452 20651 24451 24454 24456
= 24274 42
refl 24272
law 24459
subst 24458 59 64 2984 24460
subst 24450 24451 20651 24457 24461
subst 24449 24272 20651 24462 24279
intro 24463
gen 24464
mp 24437 24448 24465
gen 24466
mp 67 24434 24467
intro 24468
* 6 193
+ 221 193
= 24470 24471
imp 61 24472
all 24473
+ 24236 0
= 20792 24475
ind 61
= 20796 1
+ 24242 0
= 1 24479
add0 24236
law 24481
refl 24475
law 24483
subst 24480 24475 24236 24482 24484
subst 11252 24236 24475 24485 24250
subst 24478 0 24475 24486 20800
mp 24476 24477 24487
* 168 6
= 24489 1
+ 430 168
= 24491 1
+ 60 6
+ 69 5
+ 24494 168
= 24495 1
+ 60 5
s 24497
+ 24494 17
s 24499
= 24500 1
+ 24272 1
s 24502
+ 24274 5
s 24504
= 24505 1
+ 24272 193
+ 24274 6
= 24508 23444
refl 24507
law 24510
subst 24509 24272 221 24282 24511
= 1 24508
addS 24272 1
law 24514
subst 24513 24507 24503 24515 24511
subst 24506 24507 24471 24512 24516
= 24500 193
+ 24494 1
+ 24287 5
= 24519 24520
+ 1403 1
+ 24395 5
= 24522 24523
all 24524
spec 29 59 2984
spec 24525 1 24526
spec 24521 5 24527
refl 24498
law 24529
subst 24518 24497 24502 24528 24530
subst 24501 24503 24471 24517 24531
addS 60 5
law 24533
subst 24496 24498 24471 24532 24534
= 24491 23448
subst 24536 58 60 2984 20923
subst 24492 24493 24471 24535 24537
mulS 6 1
law 24539
subst 24490 20921 24471 24538 24540
intro 24541
gen 24542
mp 24474 24488 24543
gen 24544
mp 63 24469 24545
intro 24546
* 51 193
= 24548 193
imp 56 24549
all 24550
* 51 0
= 24552 0
ind 56
mul0 51
law 24555
mp 24553 24554 24556
* 51 6
= 24558 1
+ 55 51
+ 357 51
= 24561 1
+ 55 0
s 24563
+ 357 0
s 24565
= 24566 1
s 55
= 358 193
refl 24568
law 24570
subst 24569 55 1 2984 24571
= 24566 193
add0 55
law 24574
refl 24564
law 24576
subst 24573 24563 55 24575 24577
subst 24567 24568 193 24572 24578
addS 55 0
law 24580
subst 24562 24564 193 24579 24581
mulS 51 1
law 24583
subst 24559 24560 193 24582 24584
intro 24585
gen 24586
mp 24551 24557 24587
mp 57 24547 24588
intro 24589
= 16523 1
+ 24236 1
+ 24242 5
= 24593 1
= 24593 13
refl 24592
law 24596
subst 24595 24236 0 24247 24597
subst 24594 2 1 24217 24598
mulS 1 0
law 24600
subst 24591 24592 1 24599 24601
gen 24602
mp 54 24590 24603
intro 24604
* 0 193
= 24606 0
imp 49 24607
all 24608
* 0 0
= 24610 0
ind 49
mul0 0
law 24613
mp 24611 24612 24614
* 0 6
= 24616 1
+ 48 0
+ 24441 0
= 24619 1
add0 48
law 24621
subst 24620 48 0 2984 24622
mulS 0 1
law 24624
subst 24617 24618 0 24623 24625
intro 24626
gen 24627
mp 24609 24615 24628
mp 50 24605 24629
intro 24630
= 113 25
imp 24632 11239
= 128 8
imp 24634 22922
all 24635
spec 40 17 2984
spec 24636 5 24637
spec 24633 1 24638
= 135 1
= 23501 1
spec 14 5 19115
subst 24641 13 8 24642 2984
subst 24640 42 8 24643 23537
mp 36 24639 24644
intro 24645
gen 24646
gen 24647
gen 24648
mp 47 24631 24649
intro 24650
+ 17 193
= 24652 23194
imp 24653 37
imp 38 24654
all 24655
= 19087 19119
imp 24657 104
ind 38
subst 24197 19119 1 19123 2984
subst 10390 19087 1 24660 23460
intro 24661
mp 24658 24659 24662
= 23496 9
inj 25 8
law 24665
+ 112 6
= 24667 1
subst 24668 23194 9 23215 2984
= 1 24667
addS 17 1
law 24671
refl 24652
law 24673
subst 24670 24652 23496 24672 24674
subst 23499 24652 9 24669 24675
mp 24664 24666 24676
mp 36 2984 24677
intro 24678
intro 24679
gen 24680
mp 24656 24663 24681
gen 24682
gen 24683
mp 41 24651 24684
intro 24685
+ 112 18
= 24687 1
+ 6615 5
= 24689 1
+ 6739 1
+ 6646 1
= 24692 17211
spec 16431 17 16432
spec 24693 1 24694
= 24689 13
spec 6845 5 6846
refl 19
law 24698
subst 24696 18 6739 24697 24699
subst 24690 24691 31 24695 24700
= 1 24689
+ 6615 1
= 24703 17210
spec 6728 5 6729
spec 24704 1 24705
subst 24702 19 20 24706 24699
subst 24688 19 31 24701 24707
gen 24708
gen 24709
gen 24710
mp 35 24686 24711
intro 24712
+ 17 13
+ 135 17
= 1 24715
spec 6728 1 6729
spec 16430 5 24717
refl 26
law 24719
subst 24716 26 24714 24718 24720
= 24687 113
refl 20
law 24723
subst 24722 8 13 6778 24724
subst 24688 24714 26 24721 24725
subst 24690 20 26 24726 24706
gen 24727
gen 24728
gen 24729
mp 30 24713 24730
intro 24731
+ 18 193
+ 17 23194
= 24733 24734
imp 21 24735
all 24736
+ 8 0
+ 5 19119
= 24738 24739
ind 21
+ 18 0
= 24742 1
= 18 25
= 1 19087
refl 19119
law 24746
subst 24745 19119 1 19123 24747
subst 24744 1 19119 24748 10178
add0 8
law 24750
subst 24743 8 24739 24749 24751
mp 24740 24741 24752
+ 6615 6
= 24754 1
s 19
s 24689
= 24757 1
s 20
s 24687
= 24760 1
+ 17 9
+ 112 650
= 24763 113
refl 24762
law 24765
subst 24764 9 23194 23218 24766
= 1 24763
addS 17 8
law 24769
subst 24768 24762 24759 24770 24766
subst 24761 24762 24734 24767 24771
= 24757 193
refl 24756
law 24774
subst 24773 19 20 2984 24775
subst 24758 24759 24734 24772 24776
addS 18 1
law 24778
subst 24755 24756 24734 24777 24779
intro 24780
gen 24781
mp 24737 24753 24782
gen 24783
gen 24784
mp 24 24732 24785
intro 24786
= 23194 19057
imp 14 24788
all 24789
= 19119 2
ind 14
= 1 10119
subst 24793 2 1 24217 10171
subst 24195 1 2 24794 19123
mp 24791 24792 24795
s 13
= 1 19060
spec 11 1 2984
spec 10 5 24799
subst 24798 19057 24797 24800 19135
= 650 193
refl 9
law 24803
subst 24802 8 13 2984 24804
subst 23211 24797 19057 24801 24805
subst 23456 9 19057 24806 23215
intro 24807
gen 24808
mp 24790 24796 24809
gen 24810
mp 16 24787 24811
intro 24812
+ 6 193
s 23194
= 24814 24815
imp 10 24816
all 24817
+ 193 0
= 24819 19120
ind 10
+ 6 0
= 24822 1
subst 23397 1 19119 24748 23419
add0 193
law 24825
subst 24823 193 19120 24824 24826
mp 24820 24821 24827
+ 168 6
= 24829 1
s 7
s 19063
= 24832 1
s 9
s 650
= 24835 193
refl 24834
law 24837
subst 24836 9 23194 23218 24838
= 24832 193
refl 24831
law 24841
subst 24840 7 9 2984 24842
subst 24833 24834 24815 24839 24843
addS 6 1
law 24845
subst 24830 24831 24815 24844 24846
intro 24847
gen 24848
mp 24818 24828 24849
gen 24850
mp 12 24813 24851
intro 24852
+ 0 193
= 24854 193
imp 3 24855
all 24856
+ 0 0
= 24858 0
ind 3
add0 0
law 24861
mp 24859 24860 24862
+ 0 6
= 24864 1
s 2
s 10119
= 24867 193
refl 24866
law 24869
subst 24868 2 1 2984 24870
addS 0 1
law 24872
subst 24865 24866 193 24871 24873
intro 24874
gen 24875
mp 24857 24863 24876
mp 4 24853 24877"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n0)) + n8) = (Nat.succ n2)) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((Nat.succ n2) + n8) = (Nat.succ n0)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = (Nat.succ n2)) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((Nat.succ n2) + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n2) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n4 + (n1 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ n0)) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ n0)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ n0)) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n0)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n4 + (n1 * n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ (Nat.succ n0)) + n8) = (Nat.succ n2))) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ n0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ n0)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n2))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)))))))) ∧ (n3 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = (Nat.succ n2))) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((Nat.succ n2) + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n2))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)))))))) ∧ (n4 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n2)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)))))))) ∧ (n5 = (n6 * n7)))))) → (n3 = (n4 + (n1 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ (Nat.succ n0)) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ n0))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ n0)) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n0))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n3 = (n4 + (n1 * n5))))))))))))) :=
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
