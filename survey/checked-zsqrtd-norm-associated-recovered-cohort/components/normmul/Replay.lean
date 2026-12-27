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
  peanis_table% "v n9
z
= 0 1
v n7
v n6
* 3 4
= 5 1
v n3
v n2
* 7 8
= 9 1
v n8
* 0 11
= 12 1
v n5
v n4
* 14 15
= 16 1
v n1
v n0
* 18 19
= 20 1
* 3 7
* 4 8
+ 22 23
* 0 14
* 11 15
+ 25 26
* 27 18
* 11 14
* 0 15
+ 29 30
* 31 19
+ 28 32
+ 24 33
* 34 34
* 4 7
* 3 8
+ 36 37
* 31 18
* 27 19
+ 39 40
+ 38 41
* 42 42
+ 35 43
* 3 18
* 4 19
+ 45 46
* 14 7
* 15 8
+ 48 49
+ 47 50
* 11 51
* 4 18
* 3 19
+ 53 54
* 15 7
* 14 8
+ 56 57
+ 55 58
* 0 59
+ 52 60
* 61 51
* 0 51
* 11 59
+ 63 64
* 65 59
+ 62 66
+ 44 67
* 4 3
+ 69 5
* 27 14
* 31 15
+ 71 72
+ 70 73
* 7 7
* 8 8
+ 75 76
* 11 18
* 0 19
+ 78 79
* 80 18
* 0 18
* 11 19
+ 82 83
* 84 19
+ 81 85
+ 77 86
* 74 87
* 3 3
* 4 4
+ 89 90
* 31 14
* 27 15
+ 92 93
+ 91 94
* 8 7
+ 96 9
* 84 18
* 80 19
+ 98 99
+ 97 100
* 95 101
+ 88 102
+ 68 103
* 42 34
* 34 42
+ 105 106
* 65 51
* 61 59
+ 108 109
+ 107 110
* 95 87
* 74 101
+ 112 113
+ 111 114
= 104 115
imp 21 116
imp 17 117
imp 13 118
imp 10 119
imp 6 120
imp 2 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128
all 129
all 130
all 131"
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
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 1
= 25 5
imp 92 86
all 93
imp 94 86
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 86
all 102
imp 103 86
= 100 5
imp 105 86
all 106
imp 107 86
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 86
all 117
imp 118 86
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 86
all 124
imp 125 86
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
= 7 5
imp 133 86
all 134
imp 135 86
imp 136 86
all 137
s 17
+ 139 1
= 140 5
imp 141 86
all 142
imp 143 86
imp 91 86
imp 144 145
all 146
all 147
= 1 0
imp 149 86
s 1
= 5 151
imp 152 86
all 153
imp 154 86
imp 150 155
all 156
imp 145 144
imp 95 158
all 159
all 160
+ 51 1
= 162 17
imp 163 86
all 164
imp 165 86
= 162 5
imp 167 86
all 168
imp 169 86
= 162 66
imp 171 86
all 172
imp 173 86
imp 170 174
imp 166 175
all 176
all 177
= 56 0
= 5 0
imp 180 86
imp 181 149
imp 179 182
all 183
all 184
v n9
= 186 0
v n7
v n6
* 188 189
= 190 0
* 99 17
= 192 0
v n8
* 186 194
= 195 0
v n5
* 197 114
= 198 0
* 188 99
* 189 17
+ 200 201
* 186 197
* 194 114
+ 203 204
* 205 5
* 194 197
* 186 114
+ 207 208
* 209 1
+ 206 210
+ 202 211
* 212 212
* 189 99
* 188 17
+ 214 215
* 209 5
* 205 1
+ 217 218
+ 216 219
* 220 220
+ 213 221
* 188 5
* 189 1
+ 223 224
* 197 99
+ 226 120
+ 225 227
* 194 228
* 189 5
* 188 1
+ 230 231
* 114 99
* 197 17
+ 233 234
+ 232 235
* 186 236
+ 229 237
* 238 228
* 186 228
* 194 236
+ 240 241
* 242 236
+ 239 243
+ 222 244
* 189 188
+ 246 190
* 205 197
* 209 114
+ 248 249
+ 247 250
* 99 99
* 17 17
+ 252 253
* 194 5
* 186 1
+ 255 256
* 257 5
* 186 5
* 194 1
+ 259 260
* 261 1
+ 258 262
+ 254 263
* 251 264
* 188 188
* 189 189
+ 266 267
* 209 197
* 205 114
+ 269 270
+ 268 271
* 17 99
+ 273 192
* 261 5
* 257 1
+ 275 276
+ 274 277
* 272 278
+ 265 279
+ 245 280
* 220 212
* 212 220
+ 282 283
* 242 228
* 238 236
+ 285 286
+ 284 287
* 272 264
* 251 278
+ 289 290
+ 288 291
= 281 292
imp 179 293
imp 199 294
imp 196 295
imp 193 296
imp 191 297
imp 187 298
all 299
all 300
all 301
all 302
all 303
all 304
all 305
all 306
all 307
all 308
hyp
intro 310
= 188 0
imp 312 86
= 189 0
imp 313 314
= 99 0
imp 316 86
= 17 0
imp 317 318
+ 204 200
* 1 189
+ 321 203
* 322 17
* 186 189
* 1 197
+ 324 325
* 326 5
+ 323 327
+ 320 328
* 329 329
* 188 114
* 194 99
+ 331 332
* 326 17
* 322 5
+ 334 335
+ 333 336
* 337 337
+ 330 338
* 194 17
+ 340 223
* 189 114
+ 342 226
+ 341 343
* 186 344
+ 215 255
+ 198 214
+ 346 347
* 1 348
+ 345 349
* 350 344
* 1 344
* 186 348
+ 352 353
* 354 348
+ 351 355
+ 339 356
* 188 194
* 194 188
+ 358 359
* 322 189
* 326 197
+ 361 362
+ 360 363
* 114 114
+ 365 252
* 186 17
+ 367 61
* 368 17
* 1 17
+ 370 259
* 371 5
+ 369 372
+ 366 373
* 364 374
* 194 194
+ 376 266
* 326 189
* 322 197
+ 378 379
+ 377 380
* 99 114
+ 382 233
* 371 17
* 368 5
+ 384 385
+ 383 386
* 381 387
+ 375 388
+ 357 389
* 337 329
* 329 337
+ 391 392
* 354 344
* 350 348
+ 394 395
+ 393 396
* 381 374
* 364 387
+ 398 399
+ 397 400
= 390 401
v n10
= 1 403
refl 186
law 405
subst 404 186 0 310 406
* 1 99
+ 204 408
* 0 189
+ 410 203
* 411 17
* 0 197
+ 324 413
* 414 5
+ 412 415
+ 409 416
* 417 417
* 1 114
+ 419 332
* 414 17
* 411 5
+ 421 422
+ 420 423
* 424 424
+ 418 425
+ 340 61
+ 427 343
* 186 428
+ 370 255
+ 430 347
* 0 431
+ 429 432
* 433 428
* 0 428
* 186 431
+ 435 436
* 437 431
+ 434 438
+ 426 439
* 1 194
+ 441 260
* 411 189
* 414 197
+ 443 444
+ 442 445
* 0 5
+ 367 447
* 448 17
* 0 17
+ 450 259
* 451 5
+ 449 452
+ 366 453
* 446 454
* 1 1
+ 376 456
* 414 189
* 411 197
+ 458 459
+ 457 460
* 451 17
* 448 5
+ 462 463
+ 383 464
* 461 465
+ 455 466
+ 440 467
* 424 417
* 417 424
+ 469 470
* 437 428
* 433 431
+ 472 473
+ 471 474
* 461 454
* 446 465
+ 476 477
+ 475 478
= 468 479
= 1 188
refl 189
law 482
subst 481 189 0 310 483
+ 204 48
+ 485 416
* 486 486
* 0 114
+ 488 260
+ 489 423
* 490 490
+ 487 491
+ 340 447
* 197 1
+ 342 494
+ 493 495
* 186 496
+ 450 255
+ 198 224
+ 498 499
* 0 500
+ 497 501
* 502 496
* 0 496
* 186 500
+ 504 505
* 506 500
+ 503 507
+ 492 508
* 0 194
* 194 0
+ 510 511
+ 512 445
+ 365 456
+ 514 453
* 513 515
* 0 0
+ 376 517
+ 518 460
* 114 1
+ 419 520
+ 521 464
* 519 522
+ 516 523
+ 509 524
* 490 486
* 486 490
+ 526 527
* 506 496
* 502 500
+ 529 530
+ 528 531
* 519 515
* 513 522
+ 533 534
+ 532 535
= 525 536
= 1 99
refl 17
law 539
subst 538 17 0 310 540
+ 204 517
+ 542 416
* 543 543
+ 488 511
+ 545 423
* 546 546
+ 544 547
* 197 0
+ 342 549
+ 493 550
* 186 551
* 189 0
+ 198 553
+ 498 554
* 0 555
+ 552 556
* 557 551
* 0 551
* 186 555
+ 559 560
* 561 555
+ 558 562
+ 548 563
+ 365 517
+ 565 453
* 513 566
* 114 0
+ 488 568
+ 569 464
* 519 570
+ 567 571
+ 564 572
= 573 1
* 114 376
* 114 575
* 1 576
* 1 577
* 197 376
* 114 579
* 1 580
* 1 581
* 197 579
* 1 583
* 1 584
* 188 358
* 1 586
* 1 587
* 5 576
* 1 589
* 5 580
* 1 591
* 5 583
* 1 593
* 5 586
* 1 595
* 114 358
* 99 597
* 1 598
* 197 358
* 99 600
* 1 601
* 5 589
* 5 591
* 5 593
* 5 595
* 5 598
* 5 601
* 114 194
* 114 609
* 99 610
* 99 611
* 197 194
* 114 613
* 99 614
* 99 615
* 197 613
* 99 617
* 99 618
* 99 266
* 99 620
+ 619 621
+ 616 622
+ 616 623
+ 612 624
+ 608 625
+ 608 626
+ 607 627
+ 607 628
+ 606 629
+ 605 630
+ 604 631
+ 604 632
+ 603 633
+ 602 634
+ 602 635
+ 599 636
+ 599 637
+ 596 638
+ 596 639
+ 594 640
+ 594 641
+ 592 642
+ 592 643
+ 592 644
+ 592 645
+ 590 646
+ 590 647
+ 588 648
+ 585 649
+ 582 650
+ 582 651
+ 578 652
* 0 99
* 188 0
+ 654 655
+ 207 488
* 657 5
+ 413 204
* 659 1
+ 658 660
+ 656 661
+ 200 517
* 659 5
* 657 1
+ 664 665
+ 663 666
* 662 667
* 667 662
+ 668 669
+ 223 48
+ 226 568
+ 671 672
* 0 673
+ 447 231
+ 233 549
+ 675 676
* 194 677
+ 674 678
* 679 673
* 194 673
* 0 677
+ 681 682
* 683 677
+ 680 684
+ 670 685
+ 266 517
* 657 197
* 659 114
+ 688 689
+ 687 690
+ 252 517
+ 255 48
* 693 5
+ 447 260
* 695 1
+ 694 696
+ 692 697
* 691 698
* 0 188
+ 700 655
* 659 197
* 657 114
+ 702 703
+ 701 704
* 99 0
+ 654 706
* 695 5
* 693 1
+ 708 709
+ 707 710
* 705 711
+ 699 712
+ 686 713
* 546 543
* 543 546
+ 715 716
* 561 551
* 557 555
+ 718 719
+ 717 720
* 519 566
* 513 570
+ 722 723
+ 721 724
= 1 725
= 725 1
+ 616 616
+ 608 728
+ 608 729
+ 607 730
+ 607 731
+ 604 732
+ 604 733
+ 602 734
+ 602 735
+ 599 736
+ 599 737
+ 596 738
+ 596 739
+ 594 740
+ 594 741
+ 590 742
+ 590 743
+ 582 744
+ 582 745
+ 612 622
+ 606 747
+ 605 748
+ 603 749
+ 592 750
+ 592 751
+ 592 752
+ 592 753
+ 588 754
+ 585 755
+ 578 756
+ 746 757
* 186 186
* 189 759
* 197 760
* 5 761
* 5 762
* 197 759
* 197 764
* 17 765
* 5 766
* 189 760
* 17 768
* 5 769
* 194 186
* 194 771
* 17 772
* 5 773
* 197 771
* 114 775
* 5 776
* 189 771
* 114 778
* 5 779
* 17 761
* 17 781
* 17 776
* 17 779
* 189 186
* 197 785
* 114 786
* 114 787
+ 788 788
+ 784 789
+ 784 790
+ 783 791
+ 783 792
+ 782 793
+ 782 794
+ 780 795
+ 780 796
+ 777 797
+ 777 798
+ 774 799
+ 774 800
+ 770 801
+ 770 802
+ 767 803
+ 767 804
+ 763 805
+ 763 806
* 5 765
* 5 808
* 5 768
* 5 810
* 5 772
* 5 812
* 5 781
* 17 766
* 17 769
* 17 773
* 197 186
* 197 818
* 114 819
* 114 820
* 189 785
* 114 822
* 114 823
+ 824 576
+ 821 825
+ 817 826
+ 816 827
+ 815 828
+ 814 829
+ 814 830
+ 814 831
+ 814 832
+ 813 833
+ 811 834
+ 809 835
+ 807 836
= 837 1
+ 578 651
+ 582 839
+ 809 1
+ 763 841
+ 763 1
+ 809 843
= 842 844
* 403 403
* 188 846
* 189 847
* 17 848
* 17 849
+ 850 8
+ 850 1
+ 5 852
= 851 853
all 854
spec 34 582 310
spec 855 578 856
spec 845 651 857
+ 745 757
+ 582 859
+ 806 836
+ 763 861
= 862 843
= 861 1
+ 578 650
+ 582 865
spec 845 650 857
+ 744 757
+ 582 868
+ 805 836
+ 763 870
= 871 843
= 870 1
+ 588 647
+ 585 874
+ 578 875
+ 590 876
+ 788 825
+ 788 878
+ 821 879
+ 784 880
+ 784 881
+ 783 882
+ 783 883
+ 817 884
+ 816 885
+ 782 886
+ 782 887
+ 815 888
+ 780 889
+ 780 890
+ 777 891
+ 777 892
+ 774 893
+ 774 894
+ 770 895
+ 770 896
+ 814 897
+ 814 898
+ 814 899
+ 814 900
+ 767 901
+ 813 902
+ 811 903
+ 809 904
+ 767 905
= 906 1
+ 590 875
+ 578 908
+ 767 904
+ 809 910
= 911 841
= 910 1
+ 590 874
+ 585 914
+ 767 903
+ 811 916
+ 811 1
= 917 918
+ 813 1
+ 767 920
+ 767 1
+ 813 922
= 921 923
* 189 846
* 189 925
* 99 926
* 17 927
+ 928 8
+ 928 1
+ 5 930
= 929 931
all 932
spec 34 590 310
spec 933 588 934
spec 924 647 935
refl 915
law 937
subst 919 914 649 936 938
+ 767 918
+ 811 922
= 940 941
spec 933 585 934
spec 942 874 943
subst 913 915 650 939 944
refl 909
law 946
subst 912 908 650 945 947
+ 767 841
+ 809 922
= 949 950
spec 933 578 934
spec 951 875 952
subst 907 909 865 948 953
+ 743 757
+ 590 955
+ 804 836
+ 767 957
= 958 922
= 957 1
+ 588 646
+ 585 961
+ 578 962
+ 590 963
+ 813 901
+ 811 965
+ 809 966
+ 767 967
= 968 1
+ 590 962
+ 578 970
+ 767 966
+ 809 972
= 973 841
= 972 1
+ 590 961
+ 585 976
+ 767 965
+ 811 978
= 979 918
spec 924 646 935
refl 977
law 982
subst 980 976 874 981 983
spec 942 961 943
subst 975 977 875 984 985
refl 971
law 987
subst 974 970 875 986 988
spec 951 962 952
subst 969 971 876 989 990
+ 742 757
+ 590 992
+ 803 836
+ 767 994
= 995 922
= 994 1
+ 592 641
+ 592 998
+ 592 999
+ 592 1000
+ 588 1001
+ 585 1002
+ 578 1003
+ 594 1004
+ 814 896
+ 814 1006
+ 814 1007
+ 814 1008
+ 813 1009
+ 811 1010
+ 809 1011
+ 770 1012
= 1013 1
+ 594 1003
+ 578 1015
+ 770 1011
+ 809 1017
= 1018 841
= 1017 1
+ 594 1002
+ 585 1021
+ 770 1010
+ 811 1023
= 1024 918
= 1023 1
+ 594 1001
+ 588 1027
+ 770 1009
+ 813 1029
= 1030 920
= 1029 1
+ 594 1000
+ 592 1033
+ 770 1008
+ 814 1035
+ 814 1
= 1036 1037
= 1035 1
+ 594 999
+ 592 1040
+ 770 1007
+ 814 1042
= 1043 1037
= 1042 1
+ 594 998
+ 592 1046
+ 770 1006
+ 814 1048
= 1049 1037
+ 770 1037
+ 770 1
+ 814 1052
= 1051 1053
* 188 847
* 99 1055
* 17 1056
+ 1057 8
+ 1057 1
+ 5 1059
= 1058 1060
all 1061
spec 34 594 310
spec 1062 592 1063
spec 1054 641 1064
refl 1047
law 1066
subst 1050 1046 643 1065 1067
spec 1054 998 1064
subst 1045 1047 644 1068 1069
refl 1041
law 1071
subst 1044 1040 644 1070 1072
spec 1054 999 1064
subst 1039 1041 645 1073 1074
refl 1034
law 1076
subst 1038 1033 645 1075 1077
spec 1054 1000 1064
subst 1032 1034 646 1078 1079
refl 1028
law 1081
subst 1031 1027 646 1080 1082
+ 770 920
+ 813 1052
= 1084 1085
spec 1062 588 1063
spec 1086 1001 1087
subst 1026 1028 961 1083 1088
refl 1022
law 1090
subst 1025 1021 961 1089 1091
+ 770 918
+ 811 1052
= 1093 1094
spec 1062 585 1063
spec 1095 1002 1096
subst 1020 1022 962 1092 1097
refl 1016
law 1099
subst 1019 1015 962 1098 1100
+ 770 841
+ 809 1052
= 1102 1103
spec 1062 578 1063
spec 1104 1003 1105
subst 1014 1016 963 1101 1106
+ 741 757
+ 594 1108
+ 802 836
+ 770 1110
= 1111 1052
= 1110 1
+ 592 640
+ 592 1114
+ 592 1115
+ 592 1116
+ 588 1117
+ 585 1118
+ 578 1119
+ 594 1120
+ 814 895
+ 814 1122
+ 814 1123
+ 814 1124
+ 813 1125
+ 811 1126
+ 809 1127
+ 770 1128
= 1129 1
+ 594 1119
+ 578 1131
+ 770 1127
+ 809 1133
= 1134 841
= 1133 1
+ 594 1118
+ 585 1137
+ 770 1126
+ 811 1139
= 1140 918
= 1139 1
+ 594 1117
+ 588 1143
+ 770 1125
+ 813 1145
= 1146 920
= 1145 1
+ 594 1116
+ 592 1149
+ 770 1124
+ 814 1151
= 1152 1037
= 1151 1
+ 594 1115
+ 592 1155
+ 770 1123
+ 814 1157
= 1158 1037
= 1157 1
+ 594 1114
+ 592 1161
+ 770 1122
+ 814 1163
= 1164 1037
spec 1054 640 1064
refl 1162
law 1167
subst 1165 1161 998 1166 1168
spec 1054 1114 1064
subst 1160 1162 999 1169 1170
refl 1156
law 1172
subst 1159 1155 999 1171 1173
spec 1054 1115 1064
subst 1154 1156 1000 1174 1175
refl 1150
law 1177
subst 1153 1149 1000 1176 1178
spec 1054 1116 1064
subst 1148 1150 1001 1179 1180
refl 1144
law 1182
subst 1147 1143 1001 1181 1183
spec 1086 1117 1087
subst 1142 1144 1002 1184 1185
refl 1138
law 1187
subst 1141 1137 1002 1186 1188
spec 1095 1118 1096
subst 1136 1138 1003 1189 1190
refl 1132
law 1192
subst 1135 1131 1003 1191 1193
spec 1104 1119 1105
subst 1130 1132 1004 1194 1195
+ 740 757
+ 594 1197
+ 801 836
+ 770 1199
= 1200 1052
= 1199 1
+ 592 639
+ 592 1203
+ 592 1204
+ 592 1205
+ 588 1206
+ 585 1207
+ 578 1208
+ 596 1209
+ 814 894
+ 814 1211
+ 814 1212
+ 814 1213
+ 813 1214
+ 811 1215
+ 809 1216
+ 774 1217
= 1218 1
+ 596 1208
+ 578 1220
+ 774 1216
+ 809 1222
= 1223 841
= 1222 1
+ 596 1207
+ 585 1226
+ 774 1215
+ 811 1228
= 1229 918
= 1228 1
+ 596 1206
+ 588 1232
+ 774 1214
+ 813 1234
= 1235 920
= 1234 1
+ 596 1205
+ 592 1238
+ 774 1213
+ 814 1240
= 1241 1037
= 1240 1
+ 596 1204
+ 592 1244
+ 774 1212
+ 814 1246
= 1247 1037
= 1246 1
+ 596 1203
+ 592 1250
+ 774 1211
+ 814 1252
= 1253 1037
+ 774 1037
+ 774 1
+ 814 1256
= 1255 1257
* 186 403
* 186 1259
* 99 1260
* 17 1261
+ 1262 8
+ 1262 1
+ 5 1264
= 1263 1265
all 1266
spec 34 596 310
spec 1267 592 1268
spec 1258 639 1269
refl 1251
law 1271
subst 1254 1250 1114 1270 1272
spec 1258 1203 1269
subst 1249 1251 1115 1273 1274
refl 1245
law 1276
subst 1248 1244 1115 1275 1277
spec 1258 1204 1269
subst 1243 1245 1116 1278 1279
refl 1239
law 1281
subst 1242 1238 1116 1280 1282
spec 1258 1205 1269
subst 1237 1239 1117 1283 1284
refl 1233
law 1286
subst 1236 1232 1117 1285 1287
+ 774 920
+ 813 1256
= 1289 1290
spec 1267 588 1268
spec 1291 1206 1292
subst 1231 1233 1118 1288 1293
refl 1227
law 1295
subst 1230 1226 1118 1294 1296
+ 774 918
+ 811 1256
= 1298 1299
spec 1267 585 1268
spec 1300 1207 1301
subst 1225 1227 1119 1297 1302
refl 1221
law 1304
subst 1224 1220 1119 1303 1305
+ 774 841
+ 809 1256
= 1307 1308
spec 1267 578 1268
spec 1309 1208 1310
subst 1219 1221 1120 1306 1311
+ 739 757
+ 596 1313
+ 800 836
+ 774 1315
= 1316 1256
= 1315 1
+ 592 638
+ 592 1319
+ 592 1320
+ 592 1321
+ 588 1322
+ 585 1323
+ 578 1324
+ 596 1325
+ 814 893
+ 814 1327
+ 814 1328
+ 814 1329
+ 813 1330
+ 811 1331
+ 809 1332
+ 774 1333
= 1334 1
+ 596 1324
+ 578 1336
+ 774 1332
+ 809 1338
= 1339 841
= 1338 1
+ 596 1323
+ 585 1342
+ 774 1331
+ 811 1344
= 1345 918
= 1344 1
+ 596 1322
+ 588 1348
+ 774 1330
+ 813 1350
= 1351 920
= 1350 1
+ 596 1321
+ 592 1354
+ 774 1329
+ 814 1356
= 1357 1037
= 1356 1
+ 596 1320
+ 592 1360
+ 774 1328
+ 814 1362
= 1363 1037
= 1362 1
+ 596 1319
+ 592 1366
+ 774 1327
+ 814 1368
= 1369 1037
spec 1258 638 1269
refl 1367
law 1372
subst 1370 1366 1203 1371 1373
spec 1258 1319 1269
subst 1365 1367 1204 1374 1375
refl 1361
law 1377
subst 1364 1360 1204 1376 1378
spec 1258 1320 1269
subst 1359 1361 1205 1379 1380
refl 1355
law 1382
subst 1358 1354 1205 1381 1383
spec 1258 1321 1269
subst 1353 1355 1206 1384 1385
refl 1349
law 1387
subst 1352 1348 1206 1386 1388
spec 1291 1322 1292
subst 1347 1349 1207 1389 1390
refl 1343
law 1392
subst 1346 1342 1207 1391 1393
spec 1300 1323 1301
subst 1341 1343 1208 1394 1395
refl 1337
law 1397
subst 1340 1336 1208 1396 1398
spec 1309 1324 1310
subst 1335 1337 1209 1399 1400
+ 738 757
+ 596 1402
+ 799 836
+ 774 1404
= 1405 1256
= 1404 1
+ 592 637
+ 592 1408
+ 592 1409
+ 592 1410
+ 588 1411
+ 585 1412
+ 578 1413
+ 599 1414
+ 814 892
+ 814 1416
+ 814 1417
+ 814 1418
+ 813 1419
+ 811 1420
+ 809 1421
+ 777 1422
= 1423 1
+ 599 1413
+ 578 1425
+ 777 1421
+ 809 1427
= 1428 841
= 1427 1
+ 599 1412
+ 585 1431
+ 777 1420
+ 811 1433
= 1434 918
= 1433 1
+ 599 1411
+ 588 1437
+ 777 1419
+ 813 1439
= 1440 920
= 1439 1
+ 599 1410
+ 592 1443
+ 777 1418
+ 814 1445
= 1446 1037
= 1445 1
+ 599 1409
+ 592 1449
+ 777 1417
+ 814 1451
= 1452 1037
= 1451 1
+ 599 1408
+ 592 1455
+ 777 1416
+ 814 1457
= 1458 1037
+ 777 1037
+ 777 1
+ 814 1461
= 1460 1462
* 189 1259
* 197 1464
* 17 1465
+ 1466 8
+ 1466 1
+ 5 1468
= 1467 1469
all 1470
spec 34 599 310
spec 1471 592 1472
spec 1463 637 1473
refl 1456
law 1475
subst 1459 1455 1319 1474 1476
spec 1463 1408 1473
subst 1454 1456 1320 1477 1478
refl 1450
law 1480
subst 1453 1449 1320 1479 1481
spec 1463 1409 1473
subst 1448 1450 1321 1482 1483
refl 1444
law 1485
subst 1447 1443 1321 1484 1486
spec 1463 1410 1473
subst 1442 1444 1322 1487 1488
refl 1438
law 1490
subst 1441 1437 1322 1489 1491
+ 777 920
+ 813 1461
= 1493 1494
spec 1471 588 1472
spec 1495 1411 1496
subst 1436 1438 1323 1492 1497
refl 1432
law 1499
subst 1435 1431 1323 1498 1500
+ 777 918
+ 811 1461
= 1502 1503
spec 1471 585 1472
spec 1504 1412 1505
subst 1430 1432 1324 1501 1506
refl 1426
law 1508
subst 1429 1425 1324 1507 1509
+ 777 841
+ 809 1461
= 1511 1512
spec 1471 578 1472
spec 1513 1413 1514
subst 1424 1426 1325 1510 1515
+ 737 757
+ 599 1517
+ 798 836
+ 777 1519
= 1520 1461
= 1519 1
+ 592 636
+ 592 1523
+ 592 1524
+ 592 1525
+ 588 1526
+ 585 1527
+ 578 1528
+ 599 1529
+ 814 891
+ 814 1531
+ 814 1532
+ 814 1533
+ 813 1534
+ 811 1535
+ 809 1536
+ 777 1537
= 1538 1
+ 599 1528
+ 578 1540
+ 777 1536
+ 809 1542
= 1543 841
= 1542 1
+ 599 1527
+ 585 1546
+ 777 1535
+ 811 1548
= 1549 918
= 1548 1
+ 599 1526
+ 588 1552
+ 777 1534
+ 813 1554
= 1555 920
= 1554 1
+ 599 1525
+ 592 1558
+ 777 1533
+ 814 1560
= 1561 1037
= 1560 1
+ 599 1524
+ 592 1564
+ 777 1532
+ 814 1566
= 1567 1037
= 1566 1
+ 599 1523
+ 592 1570
+ 777 1531
+ 814 1572
= 1573 1037
spec 1463 636 1473
refl 1571
law 1576
subst 1574 1570 1408 1575 1577
spec 1463 1523 1473
subst 1569 1571 1409 1578 1579
refl 1565
law 1581
subst 1568 1564 1409 1580 1582
spec 1463 1524 1473
subst 1563 1565 1410 1583 1584
refl 1559
law 1586
subst 1562 1558 1410 1585 1587
spec 1463 1525 1473
subst 1557 1559 1411 1588 1589
refl 1553
law 1591
subst 1556 1552 1411 1590 1592
spec 1495 1526 1496
subst 1551 1553 1412 1593 1594
refl 1547
law 1596
subst 1550 1546 1412 1595 1597
spec 1504 1527 1505
subst 1545 1547 1413 1598 1599
refl 1541
law 1601
subst 1544 1540 1413 1600 1602
spec 1513 1528 1514
subst 1539 1541 1414 1603 1604
+ 736 757
+ 599 1606
+ 797 836
+ 777 1608
= 1609 1461
= 1608 1
+ 592 635
+ 592 1612
+ 592 1613
+ 592 1614
+ 588 1615
+ 585 1616
+ 578 1617
+ 602 1618
+ 814 890
+ 814 1620
+ 814 1621
+ 814 1622
+ 813 1623
+ 811 1624
+ 809 1625
+ 780 1626
= 1627 1
+ 602 1617
+ 578 1629
+ 780 1625
+ 809 1631
= 1632 841
= 1631 1
+ 602 1616
+ 585 1635
+ 780 1624
+ 811 1637
= 1638 918
= 1637 1
+ 602 1615
+ 588 1641
+ 780 1623
+ 813 1643
= 1644 920
= 1643 1
+ 602 1614
+ 592 1647
+ 780 1622
+ 814 1649
= 1650 1037
= 1649 1
+ 602 1613
+ 592 1653
+ 780 1621
+ 814 1655
= 1656 1037
= 1655 1
+ 602 1612
+ 592 1659
+ 780 1620
+ 814 1661
= 1662 1037
+ 780 1037
+ 780 1
+ 814 1665
= 1664 1666
* 188 1259
* 197 1668
* 17 1669
+ 1670 8
+ 1670 1
+ 5 1672
= 1671 1673
all 1674
spec 34 602 310
spec 1675 592 1676
spec 1667 635 1677
refl 1660
law 1679
subst 1663 1659 1523 1678 1680
spec 1667 1612 1677
subst 1658 1660 1524 1681 1682
refl 1654
law 1684
subst 1657 1653 1524 1683 1685
spec 1667 1613 1677
subst 1652 1654 1525 1686 1687
refl 1648
law 1689
subst 1651 1647 1525 1688 1690
spec 1667 1614 1677
subst 1646 1648 1526 1691 1692
refl 1642
law 1694
subst 1645 1641 1526 1693 1695
+ 780 920
+ 813 1665
= 1697 1698
spec 1675 588 1676
spec 1699 1615 1700
subst 1640 1642 1527 1696 1701
refl 1636
law 1703
subst 1639 1635 1527 1702 1704
+ 780 918
+ 811 1665
= 1706 1707
spec 1675 585 1676
spec 1708 1616 1709
subst 1634 1636 1528 1705 1710
refl 1630
law 1712
subst 1633 1629 1528 1711 1713
+ 780 841
+ 809 1665
= 1715 1716
spec 1675 578 1676
spec 1717 1617 1718
subst 1628 1630 1529 1714 1719
+ 735 757
+ 602 1721
+ 796 836
+ 780 1723
= 1724 1665
= 1723 1
+ 592 634
+ 592 1727
+ 592 1728
+ 592 1729
+ 588 1730
+ 585 1731
+ 578 1732
+ 602 1733
+ 814 889
+ 814 1735
+ 814 1736
+ 814 1737
+ 813 1738
+ 811 1739
+ 809 1740
+ 780 1741
= 1742 1
+ 602 1732
+ 578 1744
+ 780 1740
+ 809 1746
= 1747 841
= 1746 1
+ 602 1731
+ 585 1750
+ 780 1739
+ 811 1752
= 1753 918
= 1752 1
+ 602 1730
+ 588 1756
+ 780 1738
+ 813 1758
= 1759 920
= 1758 1
+ 602 1729
+ 592 1762
+ 780 1737
+ 814 1764
= 1765 1037
= 1764 1
+ 602 1728
+ 592 1768
+ 780 1736
+ 814 1770
= 1771 1037
= 1770 1
+ 602 1727
+ 592 1774
+ 780 1735
+ 814 1776
= 1777 1037
spec 1667 634 1677
refl 1775
law 1780
subst 1778 1774 1612 1779 1781
spec 1667 1727 1677
subst 1773 1775 1613 1782 1783
refl 1769
law 1785
subst 1772 1768 1613 1784 1786
spec 1667 1728 1677
subst 1767 1769 1614 1787 1788
refl 1763
law 1790
subst 1766 1762 1614 1789 1791
spec 1667 1729 1677
subst 1761 1763 1615 1792 1793
refl 1757
law 1795
subst 1760 1756 1615 1794 1796
spec 1699 1730 1700
subst 1755 1757 1616 1797 1798
refl 1751
law 1800
subst 1754 1750 1616 1799 1801
spec 1708 1731 1709
subst 1749 1751 1617 1802 1803
refl 1745
law 1805
subst 1748 1744 1617 1804 1806
spec 1717 1732 1718
subst 1743 1745 1618 1807 1808
+ 734 757
+ 602 1810
+ 795 836
+ 780 1812
= 1813 1665
= 1812 1
+ 603 632
+ 592 1816
+ 592 1817
+ 592 1818
+ 592 1819
+ 588 1820
+ 585 1821
+ 578 1822
+ 604 1823
+ 815 887
+ 814 1825
+ 814 1826
+ 814 1827
+ 814 1828
+ 813 1829
+ 811 1830
+ 809 1831
+ 782 1832
= 1833 1
+ 604 1822
+ 578 1835
+ 782 1831
+ 809 1837
= 1838 841
= 1837 1
+ 604 1821
+ 585 1841
+ 782 1830
+ 811 1843
= 1844 918
= 1843 1
+ 604 1820
+ 588 1847
+ 782 1829
+ 813 1849
= 1850 920
= 1849 1
+ 604 1819
+ 592 1853
+ 782 1828
+ 814 1855
= 1856 1037
= 1855 1
+ 604 1818
+ 592 1859
+ 782 1827
+ 814 1861
= 1862 1037
= 1861 1
+ 604 1817
+ 592 1865
+ 782 1826
+ 814 1867
= 1868 1037
= 1867 1
+ 604 1816
+ 592 1871
+ 782 1825
+ 814 1873
= 1874 1037
+ 815 1
+ 782 1876
+ 782 1
+ 815 1878
= 1877 1879
* 99 848
* 99 1881
+ 1882 8
+ 1882 1
+ 5 1884
= 1883 1885
all 1886
spec 34 604 310
spec 1887 603 1888
spec 1880 632 1889
refl 1872
law 1891
subst 1875 1871 634 1890 1892
+ 782 1037
+ 814 1878
= 1894 1895
spec 1887 592 1888
spec 1896 1816 1897
subst 1870 1872 1727 1893 1898
refl 1866
law 1900
subst 1869 1865 1727 1899 1901
spec 1896 1817 1897
subst 1864 1866 1728 1902 1903
refl 1860
law 1905
subst 1863 1859 1728 1904 1906
spec 1896 1818 1897
subst 1858 1860 1729 1907 1908
refl 1854
law 1910
subst 1857 1853 1729 1909 1911
spec 1896 1819 1897
subst 1852 1854 1730 1912 1913
refl 1848
law 1915
subst 1851 1847 1730 1914 1916
+ 782 920
+ 813 1878
= 1918 1919
spec 1887 588 1888
spec 1920 1820 1921
subst 1846 1848 1731 1917 1922
refl 1842
law 1924
subst 1845 1841 1731 1923 1925
+ 782 918
+ 811 1878
= 1927 1928
spec 1887 585 1888
spec 1929 1821 1930
subst 1840 1842 1732 1926 1931
refl 1836
law 1933
subst 1839 1835 1732 1932 1934
+ 782 841
+ 809 1878
= 1936 1937
spec 1887 578 1888
spec 1938 1822 1939
subst 1834 1836 1733 1935 1940
+ 733 757
+ 604 1942
+ 794 836
+ 782 1944
= 1945 1878
= 1944 1
+ 603 631
+ 592 1948
+ 592 1949
+ 592 1950
+ 592 1951
+ 588 1952
+ 585 1953
+ 578 1954
+ 604 1955
+ 815 886
+ 814 1957
+ 814 1958
+ 814 1959
+ 814 1960
+ 813 1961
+ 811 1962
+ 809 1963
+ 782 1964
= 1965 1
+ 604 1954
+ 578 1967
+ 782 1963
+ 809 1969
= 1970 841
= 1969 1
+ 604 1953
+ 585 1973
+ 782 1962
+ 811 1975
= 1976 918
= 1975 1
+ 604 1952
+ 588 1979
+ 782 1961
+ 813 1981
= 1982 920
= 1981 1
+ 604 1951
+ 592 1985
+ 782 1960
+ 814 1987
= 1988 1037
= 1987 1
+ 604 1950
+ 592 1991
+ 782 1959
+ 814 1993
= 1994 1037
= 1993 1
+ 604 1949
+ 592 1997
+ 782 1958
+ 814 1999
= 2000 1037
= 1999 1
+ 604 1948
+ 592 2003
+ 782 1957
+ 814 2005
= 2006 1037
spec 1880 631 1889
refl 2004
law 2009
subst 2007 2003 1816 2008 2010
spec 1896 1948 1897
subst 2002 2004 1817 2011 2012
refl 1998
law 2014
subst 2001 1997 1817 2013 2015
spec 1896 1949 1897
subst 1996 1998 1818 2016 2017
refl 1992
law 2019
subst 1995 1991 1818 2018 2020
spec 1896 1950 1897
subst 1990 1992 1819 2021 2022
refl 1986
law 2024
subst 1989 1985 1819 2023 2025
spec 1896 1951 1897
subst 1984 1986 1820 2026 2027
refl 1980
law 2029
subst 1983 1979 1820 2028 2030
spec 1920 1952 1921
subst 1978 1980 1821 2031 2032
refl 1974
law 2034
subst 1977 1973 1821 2033 2035
spec 1929 1953 1930
subst 1972 1974 1822 2036 2037
refl 1968
law 2039
subst 1971 1967 1822 2038 2040
spec 1938 1954 1939
subst 1966 1968 1823 2041 2042
+ 732 757
+ 604 2044
+ 793 836
+ 782 2046
= 2047 1878
= 2046 1
+ 606 628
+ 605 2050
+ 603 2051
+ 592 2052
+ 592 2053
+ 592 2054
+ 592 2055
+ 588 2056
+ 585 2057
+ 578 2058
+ 607 2059
+ 817 883
+ 816 2061
+ 815 2062
+ 814 2063
+ 814 2064
+ 814 2065
+ 814 2066
+ 813 2067
+ 811 2068
+ 809 2069
+ 783 2070
= 2071 1
+ 607 2058
+ 578 2073
+ 783 2069
+ 809 2075
= 2076 841
= 2075 1
+ 607 2057
+ 585 2079
+ 783 2068
+ 811 2081
= 2082 918
= 2081 1
+ 607 2056
+ 588 2085
+ 783 2067
+ 813 2087
= 2088 920
= 2087 1
+ 607 2055
+ 592 2091
+ 783 2066
+ 814 2093
= 2094 1037
= 2093 1
+ 607 2054
+ 592 2097
+ 783 2065
+ 814 2099
= 2100 1037
= 2099 1
+ 607 2053
+ 592 2103
+ 783 2064
+ 814 2105
= 2106 1037
= 2105 1
+ 607 2052
+ 592 2109
+ 783 2063
+ 814 2111
= 2112 1037
= 2111 1
+ 607 2051
+ 603 2115
+ 783 2062
+ 815 2117
= 2118 1876
= 2117 1
+ 607 2050
+ 605 2121
+ 783 2061
+ 816 2123
+ 816 1
= 2124 2125
+ 817 1
+ 783 2127
+ 783 1
+ 817 2129
= 2128 2130
* 99 1465
+ 2132 8
+ 2132 1
+ 5 2134
= 2133 2135
all 2136
spec 34 607 310
spec 2137 606 2138
spec 2131 628 2139
refl 2122
law 2141
subst 2126 2121 630 2140 2142
+ 783 2125
+ 816 2129
= 2144 2145
spec 2137 605 2138
spec 2146 2050 2147
subst 2120 2122 631 2143 2148
refl 2116
law 2150
subst 2119 2115 631 2149 2151
+ 783 1876
+ 815 2129
= 2153 2154
spec 2137 603 2138
spec 2155 2051 2156
subst 2114 2116 1948 2152 2157
refl 2110
law 2159
subst 2113 2109 1948 2158 2160
+ 783 1037
+ 814 2129
= 2162 2163
spec 2137 592 2138
spec 2164 2052 2165
subst 2108 2110 1949 2161 2166
refl 2104
law 2168
subst 2107 2103 1949 2167 2169
spec 2164 2053 2165
subst 2102 2104 1950 2170 2171
refl 2098
law 2173
subst 2101 2097 1950 2172 2174
spec 2164 2054 2165
subst 2096 2098 1951 2175 2176
refl 2092
law 2178
subst 2095 2091 1951 2177 2179
spec 2164 2055 2165
subst 2090 2092 1952 2180 2181
refl 2086
law 2183
subst 2089 2085 1952 2182 2184
+ 783 920
+ 813 2129
= 2186 2187
spec 2137 588 2138
spec 2188 2056 2189
subst 2084 2086 1953 2185 2190
refl 2080
law 2192
subst 2083 2079 1953 2191 2193
+ 783 918
+ 811 2129
= 2195 2196
spec 2137 585 2138
spec 2197 2057 2198
subst 2078 2080 1954 2194 2199
refl 2074
law 2201
subst 2077 2073 1954 2200 2202
+ 783 841
+ 809 2129
= 2204 2205
spec 2137 578 2138
spec 2206 2058 2207
subst 2072 2074 1955 2203 2208
+ 731 757
+ 607 2210
+ 792 836
+ 783 2212
= 2213 2129
= 2212 1
+ 606 627
+ 605 2216
+ 603 2217
+ 592 2218
+ 592 2219
+ 592 2220
+ 592 2221
+ 588 2222
+ 585 2223
+ 578 2224
+ 607 2225
+ 817 882
+ 816 2227
+ 815 2228
+ 814 2229
+ 814 2230
+ 814 2231
+ 814 2232
+ 813 2233
+ 811 2234
+ 809 2235
+ 783 2236
= 2237 1
+ 607 2224
+ 578 2239
+ 783 2235
+ 809 2241
= 2242 841
= 2241 1
+ 607 2223
+ 585 2245
+ 783 2234
+ 811 2247
= 2248 918
= 2247 1
+ 607 2222
+ 588 2251
+ 783 2233
+ 813 2253
= 2254 920
= 2253 1
+ 607 2221
+ 592 2257
+ 783 2232
+ 814 2259
= 2260 1037
= 2259 1
+ 607 2220
+ 592 2263
+ 783 2231
+ 814 2265
= 2266 1037
= 2265 1
+ 607 2219
+ 592 2269
+ 783 2230
+ 814 2271
= 2272 1037
= 2271 1
+ 607 2218
+ 592 2275
+ 783 2229
+ 814 2277
= 2278 1037
= 2277 1
+ 607 2217
+ 603 2281
+ 783 2228
+ 815 2283
= 2284 1876
= 2283 1
+ 607 2216
+ 605 2287
+ 783 2227
+ 816 2289
= 2290 2125
spec 2131 627 2139
refl 2288
law 2293
subst 2291 2287 2050 2292 2294
spec 2146 2216 2147
subst 2286 2288 2051 2295 2296
refl 2282
law 2298
subst 2285 2281 2051 2297 2299
spec 2155 2217 2156
subst 2280 2282 2052 2300 2301
refl 2276
law 2303
subst 2279 2275 2052 2302 2304
spec 2164 2218 2165
subst 2274 2276 2053 2305 2306
refl 2270
law 2308
subst 2273 2269 2053 2307 2309
spec 2164 2219 2165
subst 2268 2270 2054 2310 2311
refl 2264
law 2313
subst 2267 2263 2054 2312 2314
spec 2164 2220 2165
subst 2262 2264 2055 2315 2316
refl 2258
law 2318
subst 2261 2257 2055 2317 2319
spec 2164 2221 2165
subst 2256 2258 2056 2320 2321
refl 2252
law 2323
subst 2255 2251 2056 2322 2324
spec 2188 2222 2189
subst 2250 2252 2057 2325 2326
refl 2246
law 2328
subst 2249 2245 2057 2327 2329
spec 2197 2223 2198
subst 2244 2246 2058 2330 2331
refl 2240
law 2333
subst 2243 2239 2058 2332 2334
spec 2206 2224 2207
subst 2238 2240 2059 2335 2336
+ 730 757
+ 607 2338
+ 791 836
+ 783 2340
= 2341 2129
= 2340 1
+ 606 626
+ 605 2344
+ 603 2345
+ 592 2346
+ 592 2347
+ 592 2348
+ 592 2349
+ 588 2350
+ 585 2351
+ 578 2352
+ 608 2353
+ 817 881
+ 816 2355
+ 815 2356
+ 814 2357
+ 814 2358
+ 814 2359
+ 814 2360
+ 813 2361
+ 811 2362
+ 809 2363
+ 784 2364
= 2365 1
+ 608 2352
+ 578 2367
+ 784 2363
+ 809 2369
= 2370 841
= 2369 1
+ 608 2351
+ 585 2373
+ 784 2362
+ 811 2375
= 2376 918
= 2375 1
+ 608 2350
+ 588 2379
+ 784 2361
+ 813 2381
= 2382 920
= 2381 1
+ 608 2349
+ 592 2385
+ 784 2360
+ 814 2387
= 2388 1037
= 2387 1
+ 608 2348
+ 592 2391
+ 784 2359
+ 814 2393
= 2394 1037
= 2393 1
+ 608 2347
+ 592 2397
+ 784 2358
+ 814 2399
= 2400 1037
= 2399 1
+ 608 2346
+ 592 2403
+ 784 2357
+ 814 2405
= 2406 1037
= 2405 1
+ 608 2345
+ 603 2409
+ 784 2356
+ 815 2411
= 2412 1876
= 2411 1
+ 608 2344
+ 605 2415
+ 784 2355
+ 816 2417
= 2418 2125
+ 784 2127
+ 784 1
+ 817 2421
= 2420 2422
* 99 1669
+ 2424 8
+ 2424 1
+ 5 2426
= 2425 2427
all 2428
spec 34 608 310
spec 2429 606 2430
spec 2423 626 2431
refl 2416
law 2433
subst 2419 2415 2216 2432 2434
+ 784 2125
+ 816 2421
= 2436 2437
spec 2429 605 2430
spec 2438 2344 2439
subst 2414 2416 2217 2435 2440
refl 2410
law 2442
subst 2413 2409 2217 2441 2443
+ 784 1876
+ 815 2421
= 2445 2446
spec 2429 603 2430
spec 2447 2345 2448
subst 2408 2410 2218 2444 2449
refl 2404
law 2451
subst 2407 2403 2218 2450 2452
+ 784 1037
+ 814 2421
= 2454 2455
spec 2429 592 2430
spec 2456 2346 2457
subst 2402 2404 2219 2453 2458
refl 2398
law 2460
subst 2401 2397 2219 2459 2461
spec 2456 2347 2457
subst 2396 2398 2220 2462 2463
refl 2392
law 2465
subst 2395 2391 2220 2464 2466
spec 2456 2348 2457
subst 2390 2392 2221 2467 2468
refl 2386
law 2470
subst 2389 2385 2221 2469 2471
spec 2456 2349 2457
subst 2384 2386 2222 2472 2473
refl 2380
law 2475
subst 2383 2379 2222 2474 2476
+ 784 920
+ 813 2421
= 2478 2479
spec 2429 588 2430
spec 2480 2350 2481
subst 2378 2380 2223 2477 2482
refl 2374
law 2484
subst 2377 2373 2223 2483 2485
+ 784 918
+ 811 2421
= 2487 2488
spec 2429 585 2430
spec 2489 2351 2490
subst 2372 2374 2224 2486 2491
refl 2368
law 2493
subst 2371 2367 2224 2492 2494
+ 784 841
+ 809 2421
= 2496 2497
spec 2429 578 2430
spec 2498 2352 2499
subst 2366 2368 2225 2495 2500
+ 729 757
+ 608 2502
+ 790 836
+ 784 2504
= 2505 2421
= 2504 1
+ 606 625
+ 605 2508
+ 603 2509
+ 592 2510
+ 592 2511
+ 592 2512
+ 592 2513
+ 588 2514
+ 585 2515
+ 578 2516
+ 608 2517
+ 817 880
+ 816 2519
+ 815 2520
+ 814 2521
+ 814 2522
+ 814 2523
+ 814 2524
+ 813 2525
+ 811 2526
+ 809 2527
+ 784 2528
= 2529 1
+ 608 2516
+ 578 2531
+ 784 2527
+ 809 2533
= 2534 841
= 2533 1
+ 608 2515
+ 585 2537
+ 784 2526
+ 811 2539
= 2540 918
= 2539 1
+ 608 2514
+ 588 2543
+ 784 2525
+ 813 2545
= 2546 920
= 2545 1
+ 608 2513
+ 592 2549
+ 784 2524
+ 814 2551
= 2552 1037
= 2551 1
+ 608 2512
+ 592 2555
+ 784 2523
+ 814 2557
= 2558 1037
= 2557 1
+ 608 2511
+ 592 2561
+ 784 2522
+ 814 2563
= 2564 1037
= 2563 1
+ 608 2510
+ 592 2567
+ 784 2521
+ 814 2569
= 2570 1037
= 2569 1
+ 608 2509
+ 603 2573
+ 784 2520
+ 815 2575
= 2576 1876
= 2575 1
+ 608 2508
+ 605 2579
+ 784 2519
+ 816 2581
= 2582 2125
spec 2423 625 2431
refl 2580
law 2585
subst 2583 2579 2344 2584 2586
spec 2438 2508 2439
subst 2578 2580 2345 2587 2588
refl 2574
law 2590
subst 2577 2573 2345 2589 2591
spec 2447 2509 2448
subst 2572 2574 2346 2592 2593
refl 2568
law 2595
subst 2571 2567 2346 2594 2596
spec 2456 2510 2457
subst 2566 2568 2347 2597 2598
refl 2562
law 2600
subst 2565 2561 2347 2599 2601
spec 2456 2511 2457
subst 2560 2562 2348 2602 2603
refl 2556
law 2605
subst 2559 2555 2348 2604 2606
spec 2456 2512 2457
subst 2554 2556 2349 2607 2608
refl 2550
law 2610
subst 2553 2549 2349 2609 2611
spec 2456 2513 2457
subst 2548 2550 2350 2612 2613
refl 2544
law 2615
subst 2547 2543 2350 2614 2616
spec 2480 2514 2481
subst 2542 2544 2351 2617 2618
refl 2538
law 2620
subst 2541 2537 2351 2619 2621
spec 2489 2515 2490
subst 2536 2538 2352 2622 2623
refl 2532
law 2625
subst 2535 2531 2352 2624 2626
spec 2498 2516 2499
subst 2530 2532 2353 2627 2628
+ 728 757
+ 608 2630
+ 789 836
+ 784 2632
= 2633 2421
= 2632 1
+ 612 623
+ 606 2636
+ 605 2637
+ 603 2638
+ 592 2639
+ 592 2640
+ 592 2641
+ 592 2642
+ 588 2643
+ 585 2644
+ 578 2645
+ 616 2646
+ 821 878
+ 817 2648
+ 816 2649
+ 815 2650
+ 814 2651
+ 814 2652
+ 814 2653
+ 814 2654
+ 813 2655
+ 811 2656
+ 809 2657
+ 788 2658
= 2659 1
+ 616 2645
+ 578 2661
+ 788 2657
+ 809 2663
= 2664 841
= 2663 1
+ 616 2644
+ 585 2667
+ 788 2656
+ 811 2669
= 2670 918
= 2669 1
+ 616 2643
+ 588 2673
+ 788 2655
+ 813 2675
= 2676 920
= 2675 1
+ 616 2642
+ 592 2679
+ 788 2654
+ 814 2681
= 2682 1037
= 2681 1
+ 616 2641
+ 592 2685
+ 788 2653
+ 814 2687
= 2688 1037
= 2687 1
+ 616 2640
+ 592 2691
+ 788 2652
+ 814 2693
= 2694 1037
= 2693 1
+ 616 2639
+ 592 2697
+ 788 2651
+ 814 2699
= 2700 1037
= 2699 1
+ 616 2638
+ 603 2703
+ 788 2650
+ 815 2705
= 2706 1876
= 2705 1
+ 616 2637
+ 605 2709
+ 788 2649
+ 816 2711
= 2712 2125
= 2711 1
+ 616 2636
+ 606 2715
+ 788 2648
+ 817 2717
= 2718 2127
+ 821 1
+ 788 2720
+ 788 1
+ 821 2722
= 2721 2723
* 188 403
* 189 2725
* 197 2726
* 197 2727
+ 2728 8
+ 2728 1
+ 5 2730
= 2729 2731
all 2732
spec 34 616 310
spec 2733 612 2734
spec 2724 623 2735
refl 2716
law 2737
subst 2719 2715 625 2736 2738
+ 788 2127
+ 817 2722
= 2740 2741
spec 2733 606 2734
spec 2742 2636 2743
subst 2714 2716 2508 2739 2744
refl 2710
law 2746
subst 2713 2709 2508 2745 2747
+ 788 2125
+ 816 2722
= 2749 2750
spec 2733 605 2734
spec 2751 2637 2752
subst 2708 2710 2509 2748 2753
refl 2704
law 2755
subst 2707 2703 2509 2754 2756
+ 788 1876
+ 815 2722
= 2758 2759
spec 2733 603 2734
spec 2760 2638 2761
subst 2702 2704 2510 2757 2762
refl 2698
law 2764
subst 2701 2697 2510 2763 2765
+ 788 1037
+ 814 2722
= 2767 2768
spec 2733 592 2734
spec 2769 2639 2770
subst 2696 2698 2511 2766 2771
refl 2692
law 2773
subst 2695 2691 2511 2772 2774
spec 2769 2640 2770
subst 2690 2692 2512 2775 2776
refl 2686
law 2778
subst 2689 2685 2512 2777 2779
spec 2769 2641 2770
subst 2684 2686 2513 2780 2781
refl 2680
law 2783
subst 2683 2679 2513 2782 2784
spec 2769 2642 2770
subst 2678 2680 2514 2785 2786
refl 2674
law 2788
subst 2677 2673 2514 2787 2789
+ 788 920
+ 813 2722
= 2791 2792
spec 2733 588 2734
spec 2793 2643 2794
subst 2672 2674 2515 2790 2795
refl 2668
law 2797
subst 2671 2667 2515 2796 2798
+ 788 918
+ 811 2722
= 2800 2801
spec 2733 585 2734
spec 2802 2644 2803
subst 2666 2668 2516 2799 2804
refl 2662
law 2806
subst 2665 2661 2516 2805 2807
+ 788 841
+ 809 2722
= 2809 2810
spec 2733 578 2734
spec 2811 2645 2812
subst 2660 2662 2517 2808 2813
+ 616 757
+ 616 2815
+ 788 836
+ 788 2817
= 2818 2722
= 2817 1
+ 616 756
+ 578 2821
+ 788 835
+ 809 2823
= 2824 841
= 2823 1
+ 616 755
+ 585 2827
+ 788 834
+ 811 2829
= 2830 918
= 2829 1
+ 616 754
+ 588 2833
+ 788 833
+ 813 2835
= 2836 920
= 2835 1
+ 616 753
+ 592 2839
+ 788 832
+ 814 2841
= 2842 1037
= 2841 1
+ 616 752
+ 592 2845
+ 788 831
+ 814 2847
= 2848 1037
= 2847 1
+ 616 751
+ 592 2851
+ 788 830
+ 814 2853
= 2854 1037
= 2853 1
+ 616 750
+ 592 2857
+ 788 829
+ 814 2859
= 2860 1037
= 2859 1
+ 616 749
+ 603 2863
+ 788 828
+ 815 2865
= 2866 1876
= 2865 1
+ 616 748
+ 605 2869
+ 788 827
+ 816 2871
= 2872 2125
= 2871 1
+ 616 747
+ 606 2875
+ 788 826
+ 817 2877
= 2878 2127
spec 2724 622 2735
refl 2876
law 2881
subst 2879 2875 2636 2880 2882
spec 2742 747 2743
subst 2874 2876 2637 2883 2884
refl 2870
law 2886
subst 2873 2869 2637 2885 2887
spec 2751 748 2752
subst 2868 2870 2638 2888 2889
refl 2864
law 2891
subst 2867 2863 2638 2890 2892
spec 2760 749 2761
subst 2862 2864 2639 2893 2894
refl 2858
law 2896
subst 2861 2857 2639 2895 2897
spec 2769 750 2770
subst 2856 2858 2640 2898 2899
refl 2852
law 2901
subst 2855 2851 2640 2900 2902
spec 2769 751 2770
subst 2850 2852 2641 2903 2904
refl 2846
law 2906
subst 2849 2845 2641 2905 2907
spec 2769 752 2770
subst 2844 2846 2642 2908 2909
refl 2840
law 2911
subst 2843 2839 2642 2910 2912
spec 2769 753 2770
subst 2838 2840 2643 2913 2914
refl 2834
law 2916
subst 2837 2833 2643 2915 2917
spec 2793 754 2794
subst 2832 2834 2644 2918 2919
refl 2828
law 2921
subst 2831 2827 2644 2920 2922
spec 2802 755 2803
subst 2826 2828 2645 2923 2924
refl 2822
law 2926
subst 2825 2821 2645 2925 2927
spec 2811 756 2812
subst 2820 2822 2646 2928 2929
refl 2816
law 2931
subst 2819 2815 2646 2930 2932
+ 789 1
+ 788 2722
= 2934 2935
+ 2728 5
+ 2937 1
= 2938 2729
all 2939
spec 23 616 310
spec 2940 616 2941
spec 2936 757 2942
subst 2635 2816 2647 2933 2943
subst 2635 2647 2517 2814 2944
refl 2631
law 2946
subst 2634 2630 2517 2945 2947
+ 790 1
+ 784 2934
= 2949 2950
+ 2424 5
+ 2952 1
= 2953 2425
all 2954
spec 23 608 310
spec 2955 728 2956
spec 2951 757 2957
subst 2507 2631 2518 2948 2958
subst 2507 2518 2353 2629 2959
refl 2503
law 2961
subst 2506 2502 2353 2960 2962
+ 791 1
+ 784 2949
= 2964 2965
spec 2955 729 2956
spec 2966 757 2967
subst 2343 2503 2354 2963 2968
subst 2343 2354 2225 2501 2969
refl 2339
law 2971
subst 2342 2338 2225 2970 2972
+ 792 1
+ 783 2964
= 2974 2975
+ 2132 5
+ 2977 1
= 2978 2133
all 2979
spec 23 607 310
spec 2980 730 2981
spec 2976 757 2982
subst 2215 2339 2226 2973 2983
subst 2215 2226 2059 2337 2984
refl 2211
law 2986
subst 2214 2210 2059 2985 2987
+ 793 1
+ 783 2974
= 2989 2990
spec 2980 731 2981
spec 2991 757 2992
subst 2049 2211 2060 2988 2993
subst 2049 2060 1955 2209 2994
refl 2045
law 2996
subst 2048 2044 1955 2995 2997
+ 794 1
+ 782 2989
= 2999 3000
+ 1882 5
+ 3002 1
= 3003 1883
all 3004
spec 23 604 310
spec 3005 732 3006
spec 3001 757 3007
subst 1947 2045 1956 2998 3008
subst 1947 1956 1823 2043 3009
refl 1943
law 3011
subst 1946 1942 1823 3010 3012
+ 795 1
+ 782 2999
= 3014 3015
spec 3005 733 3006
spec 3016 757 3017
subst 1815 1943 1824 3013 3018
subst 1815 1824 1733 1941 3019
refl 1811
law 3021
subst 1814 1810 1733 3020 3022
+ 796 1
+ 780 3014
= 3024 3025
+ 1670 5
+ 3027 1
= 3028 1671
all 3029
spec 23 602 310
spec 3030 734 3031
spec 3026 757 3032
subst 1726 1811 1734 3023 3033
subst 1726 1734 1618 1809 3034
refl 1722
law 3036
subst 1725 1721 1618 3035 3037
+ 797 1
+ 780 3024
= 3039 3040
spec 3030 735 3031
spec 3041 757 3042
subst 1611 1722 1619 3038 3043
subst 1611 1619 1529 1720 3044
refl 1607
law 3046
subst 1610 1606 1529 3045 3047
+ 798 1
+ 777 3039
= 3049 3050
+ 1466 5
+ 3052 1
= 3053 1467
all 3054
spec 23 599 310
spec 3055 736 3056
spec 3051 757 3057
subst 1522 1607 1530 3048 3058
subst 1522 1530 1414 1605 3059
refl 1518
law 3061
subst 1521 1517 1414 3060 3062
+ 799 1
+ 777 3049
= 3064 3065
spec 3055 737 3056
spec 3066 757 3067
subst 1407 1518 1415 3063 3068
subst 1407 1415 1325 1516 3069
refl 1403
law 3071
subst 1406 1402 1325 3070 3072
+ 800 1
+ 774 3064
= 3074 3075
+ 1262 5
+ 3077 1
= 3078 1263
all 3079
spec 23 596 310
spec 3080 738 3081
spec 3076 757 3082
subst 1318 1403 1326 3073 3083
subst 1318 1326 1209 1401 3084
refl 1314
law 3086
subst 1317 1313 1209 3085 3087
+ 801 1
+ 774 3074
= 3089 3090
spec 3080 739 3081
spec 3091 757 3092
subst 1202 1314 1210 3088 3093
subst 1202 1210 1120 1312 3094
refl 1198
law 3096
subst 1201 1197 1120 3095 3097
+ 802 1
+ 770 3089
= 3099 3100
+ 1057 5
+ 3102 1
= 3103 1058
all 3104
spec 23 594 310
spec 3105 740 3106
spec 3101 757 3107
subst 1113 1198 1121 3098 3108
subst 1113 1121 1004 1196 3109
refl 1109
law 3111
subst 1112 1108 1004 3110 3112
+ 803 1
+ 770 3099
= 3114 3115
spec 3105 741 3106
spec 3116 757 3117
subst 997 1109 1005 3113 3118
subst 997 1005 963 1107 3119
refl 993
law 3121
subst 996 992 963 3120 3122
+ 804 1
+ 767 3114
= 3124 3125
+ 928 5
+ 3127 1
= 3128 929
all 3129
spec 23 590 310
spec 3130 742 3131
spec 3126 757 3132
subst 960 993 964 3123 3133
subst 960 964 876 991 3134
refl 956
law 3136
subst 959 955 876 3135 3137
+ 805 1
+ 767 3124
= 3139 3140
spec 3130 743 3131
spec 3141 757 3142
subst 873 956 877 3138 3143
subst 873 877 865 954 3144
refl 869
law 3146
subst 872 868 865 3145 3147
+ 806 1
+ 763 3139
= 3149 3150
+ 850 5
+ 3152 1
= 3153 851
all 3154
spec 23 582 310
spec 3155 744 3156
spec 3151 757 3157
subst 864 869 866 3148 3158
subst 864 866 839 867 3159
refl 860
law 3161
subst 863 859 839 3160 3162
+ 807 1
+ 763 3149
= 3164 3165
spec 3155 745 3156
spec 3166 757 3167
subst 838 860 840 3163 3168
subst 838 840 653 858 3169
+ 746 713
+ 807 724
= 3172 3164
= 724 1
+ 588 750
+ 585 3175
+ 578 3176
+ 592 592
+ 592 3178
+ 592 3179
+ 3177 3180
+ 813 829
+ 811 3182
+ 809 3183
+ 814 814
+ 814 3185
+ 814 3186
+ 3184 3187
= 3188 1
+ 3176 3180
+ 578 3190
+ 3183 3187
+ 809 3192
= 3193 841
= 3192 1
+ 3175 3180
+ 585 3196
+ 3182 3187
+ 811 3198
= 3199 918
= 3198 1
+ 750 3180
+ 588 3202
+ 829 3187
+ 813 3204
= 3205 920
= 3204 1
+ 592 749
+ 592 3208
+ 592 3209
+ 592 3210
+ 603 3211
+ 814 828
+ 814 3213
+ 814 3214
+ 814 3215
+ 815 3216
= 3217 1
+ 603 3210
+ 592 3219
+ 815 3215
+ 814 3221
= 3222 1037
= 3221 1
+ 603 3209
+ 592 3225
+ 815 3214
+ 814 3227
= 3228 1037
= 3227 1
+ 603 3208
+ 592 3231
+ 815 3213
+ 814 3233
= 3234 1037
+ 815 1037
+ 814 1876
= 3236 3237
* 99 927
+ 3239 8
+ 3239 1
+ 5 3241
= 3240 3242
all 3243
spec 34 603 310
spec 3244 592 3245
spec 3238 749 3246
refl 3232
law 3248
subst 3235 3231 751 3247 3249
spec 3238 3208 3246
subst 3230 3232 752 3250 3251
refl 3226
law 3253
subst 3229 3225 752 3252 3254
spec 3238 3209 3246
subst 3224 3226 753 3255 3256
refl 3220
law 3258
subst 3223 3219 753 3257 3259
spec 3238 3210 3246
subst 3218 3220 754 3260 3261
+ 749 3180
+ 603 3263
+ 828 3187
+ 815 3265
= 3266 1876
= 3265 1
+ 592 748
+ 592 3269
+ 592 3270
+ 592 3271
+ 605 3272
+ 814 827
+ 814 3274
+ 814 3275
+ 814 3276
+ 816 3277
= 3278 1
+ 605 3271
+ 592 3280
+ 816 3276
+ 814 3282
= 3283 1037
= 3282 1
+ 605 3270
+ 592 3286
+ 816 3275
+ 814 3288
= 3289 1037
= 3288 1
+ 605 3269
+ 592 3292
+ 816 3274
+ 814 3294
= 3295 1037
+ 816 1037
+ 814 2125
= 3297 3298
* 99 1056
+ 3300 8
+ 3300 1
+ 5 3302
= 3301 3303
all 3304
spec 34 605 310
spec 3305 592 3306
spec 3299 748 3307
refl 3293
law 3309
subst 3296 3292 3208 3308 3310
spec 3299 3269 3307
subst 3291 3293 3209 3311 3312
refl 3287
law 3314
subst 3290 3286 3209 3313 3315
spec 3299 3270 3307
subst 3285 3287 3210 3316 3317
refl 3281
law 3319
subst 3284 3280 3210 3318 3320
spec 3299 3271 3307
subst 3279 3281 3211 3321 3322
+ 748 3180
+ 605 3324
+ 827 3187
+ 816 3326
= 3327 2125
= 3326 1
+ 592 747
+ 592 3330
+ 592 3331
+ 592 3332
+ 606 3333
+ 814 826
+ 814 3335
+ 814 3336
+ 814 3337
+ 817 3338
= 3339 1
+ 606 3332
+ 592 3341
+ 817 3337
+ 814 3343
= 3344 1037
= 3343 1
+ 606 3331
+ 592 3347
+ 817 3336
+ 814 3349
= 3350 1037
= 3349 1
+ 606 3330
+ 592 3353
+ 817 3335
+ 814 3355
= 3356 1037
+ 817 1037
+ 814 2127
= 3358 3359
* 99 1261
+ 3361 8
+ 3361 1
+ 5 3363
= 3362 3364
all 3365
spec 34 606 310
spec 3366 592 3367
spec 3360 747 3368
refl 3354
law 3370
subst 3357 3353 3269 3369 3371
spec 3360 3330 3368
subst 3352 3354 3270 3372 3373
refl 3348
law 3375
subst 3351 3347 3270 3374 3376
spec 3360 3331 3368
subst 3346 3348 3271 3377 3378
refl 3342
law 3380
subst 3345 3341 3271 3379 3381
spec 3360 3332 3368
subst 3340 3342 3272 3382 3383
+ 747 3180
+ 606 3385
+ 826 3187
+ 817 3387
= 3388 2127
= 3387 1
+ 592 622
+ 592 3391
+ 592 3392
+ 592 3393
+ 612 3394
+ 814 825
+ 814 3396
+ 814 3397
+ 814 3398
+ 821 3399
= 3400 1
+ 612 3393
+ 592 3402
+ 821 3398
+ 814 3404
= 3405 1037
= 3404 1
+ 612 3392
+ 592 3408
+ 821 3397
+ 814 3410
= 3411 1037
= 3410 1
+ 612 3391
+ 592 3414
+ 821 3396
+ 814 3416
= 3417 1037
+ 821 1037
+ 814 2720
= 3419 3420
* 189 403
* 189 3422
* 197 3423
* 197 3424
+ 3425 8
+ 3425 1
+ 5 3427
= 3426 3428
all 3429
spec 34 612 310
spec 3430 592 3431
spec 3421 622 3432
refl 3415
law 3434
subst 3418 3414 3330 3433 3435
spec 3421 3391 3432
subst 3413 3415 3331 3436 3437
refl 3409
law 3439
subst 3412 3408 3331 3438 3440
spec 3421 3392 3432
subst 3407 3409 3332 3441 3442
refl 3403
law 3444
subst 3406 3402 3332 3443 3445
spec 3421 3393 3432
subst 3401 3403 3333 3446 3447
+ 622 3180
+ 612 3449
+ 825 3187
+ 821 3451
= 3452 2720
= 3451 1
+ 592 621
+ 592 3455
+ 592 3456
+ 592 3457
+ 619 3458
+ 814 576
+ 814 3460
+ 814 3461
+ 814 3462
+ 824 3463
= 3464 1
+ 619 3457
+ 592 3466
+ 824 3462
+ 814 3468
= 3469 1037
= 3468 1
+ 619 3456
+ 592 3472
+ 824 3461
+ 814 3474
= 3475 1037
= 3474 1
+ 619 3455
+ 592 3478
+ 824 3460
+ 814 3480
= 3481 1037
+ 824 1037
+ 824 1
+ 814 3484
= 3483 3485
* 188 2725
* 197 3487
* 197 3488
+ 3489 8
+ 3489 1
+ 5 3491
= 3490 3492
all 3493
spec 34 619 310
spec 3494 592 3495
spec 3486 621 3496
refl 3479
law 3498
subst 3482 3478 3391 3497 3499
spec 3486 3455 3496
subst 3477 3479 3392 3500 3501
refl 3473
law 3503
subst 3476 3472 3392 3502 3504
spec 3486 3456 3496
subst 3471 3473 3393 3505 3506
refl 3467
law 3508
subst 3470 3466 3393 3507 3509
spec 3486 3457 3496
subst 3465 3467 3394 3510 3511
+ 621 3180
+ 619 3513
+ 576 3187
+ 824 3515
= 3516 3484
= 3515 1
+ 621 3179
+ 592 3519
+ 576 3186
+ 814 3521
= 3522 1037
= 3521 1
+ 621 3178
+ 592 3525
+ 576 3185
+ 814 3527
= 3528 1037
= 3527 1
+ 621 592
+ 592 3531
+ 576 814
+ 814 3533
= 3534 1037
+ 576 1
+ 1 576
= 3536 3537
spec 15 621 310
spec 3538 592 3539
refl 3532
law 3541
subst 3535 3531 3455 3540 3542
+ 576 1037
+ 814 3536
= 3544 3545
+ 765 8
+ 765 1
+ 5 3548
= 3547 3549
all 3550
spec 34 621 310
spec 3551 592 3552
spec 3546 592 3553
subst 3530 3532 3456 3543 3554
refl 3526
law 3556
subst 3529 3525 3456 3555 3557
spec 3546 3178 3553
subst 3524 3526 3457 3558 3559
refl 3520
law 3561
subst 3523 3519 3457 3560 3562
spec 3546 3179 3553
subst 3518 3520 3458 3563 3564
refl 3514
law 3566
subst 3517 3513 3458 3565 3567
+ 825 1
+ 824 3536
= 3569 3570
+ 3489 5
+ 3572 1
= 3573 3490
all 3574
spec 23 619 310
spec 3575 621 3576
spec 3571 3180 3577
subst 3454 3514 3459 3568 3578
subst 3454 3459 3394 3512 3579
refl 3450
law 3581
subst 3453 3449 3394 3580 3582
+ 826 1
+ 821 3569
= 3584 3585
+ 3425 5
+ 3587 1
= 3588 3426
all 3589
spec 23 612 310
spec 3590 622 3591
spec 3586 3180 3592
subst 3390 3450 3395 3583 3593
subst 3390 3395 3333 3448 3594
refl 3386
law 3596
subst 3389 3385 3333 3595 3597
+ 827 1
+ 817 3584
= 3599 3600
+ 3361 5
+ 3602 1
= 3603 3362
all 3604
spec 23 606 310
spec 3605 747 3606
spec 3601 3180 3607
subst 3329 3386 3334 3598 3608
subst 3329 3334 3272 3384 3609
refl 3325
law 3611
subst 3328 3324 3272 3610 3612
+ 828 1
+ 816 3599
= 3614 3615
+ 3300 5
+ 3617 1
= 3618 3301
all 3619
spec 23 605 310
spec 3620 748 3621
spec 3616 3180 3622
subst 3268 3325 3273 3613 3623
subst 3268 3273 3211 3323 3624
refl 3264
law 3626
subst 3267 3263 3211 3625 3627
+ 829 1
+ 815 3614
= 3629 3630
+ 3239 5
+ 3632 1
= 3633 3240
all 3634
spec 23 603 310
spec 3635 749 3636
spec 3631 3180 3637
subst 3207 3264 3212 3628 3638
subst 3207 3212 754 3262 3639
refl 3203
law 3641
subst 3206 3202 754 3640 3642
+ 3182 1
+ 813 3629
= 3644 3645
* 17 1260
* 17 3647
+ 3648 5
+ 3649 1
+ 3648 8
= 3650 3651
all 3652
spec 23 588 310
spec 3653 750 3654
spec 3646 3180 3655
subst 3201 3203 755 3643 3656
refl 3197
law 3658
subst 3200 3196 755 3657 3659
+ 3183 1
+ 811 3644
= 3661 3662
* 17 1055
* 17 3664
+ 3665 5
+ 3666 1
+ 3665 8
= 3667 3668
all 3669
spec 23 585 310
spec 3670 3175 3671
spec 3663 3180 3672
subst 3195 3197 756 3660 3673
refl 3191
law 3675
subst 3194 3190 756 3674 3676
+ 3184 1
+ 809 3661
= 3678 3679
* 17 926
* 17 3681
+ 3682 5
+ 3683 1
+ 3682 8
= 3684 3685
all 3686
spec 23 578 310
spec 3687 3176 3688
spec 3680 3180 3689
subst 3189 3191 757 3677 3690
+ 3177 712
+ 3184 723
= 3693 3678
= 723 1
+ 614 614
* 5 194
* 1 3697
+ 3698 3698
* 3696 3699
+ 786 786
* 17 186
* 5 3702
+ 3703 3703
* 3701 3704
= 3705 1
+ 3178 3178
+ 3185 1
+ 814 1037
= 3708 3709
* 17 1881
+ 3711 5
+ 3712 1
+ 3711 8
= 3713 3714
all 3715
spec 23 592 310
spec 3716 592 3717
spec 3710 3178 3718
* 614 3699
+ 3720 3720
* 786 3704
+ 3722 3722
= 3723 1
+ 3178 3720
+ 3185 3722
= 3726 3708
= 3722 1
* 614 3698
+ 3729 3729
* 786 3703
+ 3731 3731
= 3732 1
+ 592 3729
+ 814 3731
= 3735 1037
= 3731 1
* 5 579
* 1 3738
* 114 3739
* 17 760
* 5 3741
* 197 3742
= 3743 1
* 114 3738
* 1 3745
* 197 3741
* 5 3747
= 3748 56
= 3747 1
* 5 114
* 3751 579
* 17 197
* 3753 1
* 17 494
= 3754 3755
* 122 1
* 99 56
= 3757 3758
all 3759
spec 83 5 310
spec 3760 114 3761
spec 3756 579 3762
* 114 5
* 3764 579
* 234 760
* 1 760
= 3766 3767
= 494 325
spec 63 114 310
spec 3769 5 3770
refl 3765
law 3772
subst 3768 3764 3751 3771 3773
= 1 3766
* 234 1
* 197 67
= 3776 3777
* 230 1
* 189 56
= 3779 3780
all 3781
spec 83 114 310
spec 3782 5 3783
spec 3778 579 3784
subst 3775 3765 3745 3785 3773
subst 3750 3765 3752 3774 3786
subst 3750 3752 591 3763 3787
refl 3746
law 3789
subst 3749 3745 591 3788 3790
* 419 3738
* 5 197
* 3793 1
* 5 494
= 3794 3795
spec 83 1 310
spec 82 114 3797
spec 3796 3738 3798
* 520 3738
* 197 5
* 3801 3741
* 1 3741
= 3802 3803
spec 3769 1 3770
refl 3800
law 3806
subst 3804 520 419 3805 3807
= 1 3802
* 3801 1
* 197 56
= 3810 3811
spec 3782 1 3783
spec 3812 3738 3813
subst 3809 3800 3740 3814 3807
subst 3744 3800 3792 3808 3815
subst 3744 3792 3746 3799 3816
subst 3744 3746 592 3791 3817
* 613 3698
* 114 3819
* 785 3703
* 197 3821
= 3822 494
= 3821 1
* 5 376
* 1 3825
* 197 3826
* 17 759
* 5 3828
* 189 3829
= 3830 1
* 197 3825
* 1 3832
* 189 3828
* 5 3834
= 3835 56
= 3834 1
* 3793 376
* 17 189
* 3839 1
* 17 224
= 3840 3841
spec 3760 197 3761
spec 3842 376 3843
* 3801 376
* 201 759
* 1 759
= 3846 3847
= 224 321
spec 63 197 310
spec 3849 5 3850
refl 3845
law 3852
subst 3848 3801 3793 3851 3853
= 1 3846
* 201 1
* 189 67
= 3856 3857
* 223 1
* 188 56
= 3859 3860
all 3861
spec 83 197 310
spec 3862 5 3863
spec 3858 376 3864
subst 3855 3845 3832 3865 3853
subst 3837 3845 3838 3854 3866
subst 3837 3838 3738 3844 3867
refl 3833
law 3869
subst 3836 3832 3738 3868 3870
* 325 3825
* 5 189
* 3873 1
* 5 224
= 3874 3875
spec 82 197 3797
spec 3876 3825 3877
* 494 3825
* 230 3828
* 1 3828
= 3880 3881
spec 3849 1 3850
refl 3879
law 3884
subst 3882 494 325 3883 3885
= 1 3880
spec 3862 1 3863
spec 3781 3825 3888
subst 3887 3879 3827 3889 3885
subst 3831 3879 3872 3886 3890
subst 3831 3872 3833 3878 3891
subst 3831 3833 3739 3871 3892
* 194 3698
* 197 3894
* 186 3703
* 189 3896
= 3897 224
= 3896 1
* 194 3697
* 1 3900
* 186 3702
* 5 3902
= 3903 56
= 3902 1
* 3697 194
* 3702 1
* 17 256
= 3907 3908
spec 3760 194 3761
spec 3909 194 3910
* 255 194
* 367 186
* 1 186
= 3913 3914
= 256 3914
spec 63 194 310
spec 3916 5 3917
refl 3912
law 3919
subst 3915 255 3697 3918 3920
= 1 3913
* 367 1
* 186 67
= 3923 3924
* 403 5
* 3926 1
* 403 56
= 3927 3928
all 3929
spec 83 194 310
spec 3930 5 3931
spec 3925 194 3932
subst 3922 3912 3900 3933 3920
subst 3905 3912 3906 3921 3934
subst 3905 3906 3825 3911 3935
refl 3901
law 3937
subst 3904 3900 3825 3936 3938
* 441 3697
* 5 186
* 3941 1
* 5 256
= 3942 3943
spec 82 194 3797
spec 3944 3697 3945
* 260 3697
* 259 3702
* 1 3702
= 3948 3949
spec 3916 1 3917
refl 3947
law 3952
subst 3950 260 441 3951 3953
= 1 3948
* 259 1
* 186 56
= 3956 3957
spec 3930 1 3931
spec 3958 3697 3959
subst 3955 3947 3894 3960 3953
subst 3899 3947 3940 3954 3961
subst 3899 3940 3901 3946 3962
subst 3899 3901 3826 3939 3963
refl 3895
law 3965
subst 3898 3894 3826 3964 3966
* 785 1
* 189 256
= 3968 3969
spec 3862 194 3863
spec 3970 3698 3971
subst 3824 3895 3827 3967 3972
subst 3824 3827 3739 3893 3973
refl 3820
law 3975
subst 3823 3819 3739 3974 3976
* 786 1
* 197 3968
= 3978 3979
spec 3782 613 3783
spec 3980 3698 3981
subst 3737 3820 3740 3977 3982
subst 3737 3740 592 3818 3983
refl 3734
law 3985
subst 3736 3729 592 3984 3986
+ 1 3731
= 3732 3988
refl 3730
law 3990
subst 3989 3729 592 3984 3991
subst 3733 3734 3178 3987 3992
+ 3703 1
* 786 3994
+ 3731 3978
= 3995 3996
* 2726 8
* 2726 5
* 2726 1
+ 3999 4000
= 3998 4001
all 4002
spec 71 614 310
spec 4003 3698 4004
spec 3997 3698 4005
subst 3728 3730 3178 3993 4006
refl 3725
law 4008
subst 3727 3720 3178 4007 4009
+ 1 3722
= 3723 4011
refl 3721
law 4013
subst 4012 3720 3178 4007 4014
subst 3724 3725 3707 4010 4015
* 3701 1
+ 3978 3978
= 4017 4018
+ 2726 5
* 4020 1
+ 4000 56
= 4021 4022
all 4023
spec 77 614 310
spec 4024 614 4025
spec 4019 3699 4026
subst 3706 3721 3707 4016 4027
subst 3706 3707 3180 3719 4028
* 3696 711
* 3701 570
= 4031 4017
= 570 1
+ 0 3699
spec 3 3699 310
+ 0 710
+ 0 464
= 4037 2
= 464 1
+ 3698 709
+ 3703 463
= 4041 3994
= 463 1
* 3697 1
* 3702 5
= 4045 1
* 5 441
* 17 3941
= 4048 1
* 61 194
* 5 17
* 4051 1
* 5 67
= 4052 4053
spec 82 5 3797
spec 4054 194 4055
* 56 194
* 66 186
= 4058 3914
= 67 370
spec 63 5 310
spec 4060 1 4061
refl 4057
law 4063
subst 4059 56 61 4062 4064
= 1 4058
spec 3760 1 3761
spec 81 194 4067
subst 4066 4057 4047 4068 4064
subst 4049 4057 4050 4065 4069
subst 4049 4050 3698 4056 4070
* 5 260
* 17 259
= 4073 67
refl 4072
law 4075
subst 4074 260 441 3951 4076
spec 3909 1 3910
subst 4046 4072 4047 4077 4078
subst 4046 4047 3698 4071 4079
= 463 61
= 448 1
+ 3697 0
add0 3697
law 4084
+ 3697 48
+ 3702 447
+ 3702 1
= 4087 4088
spec 49 1 310
refl 4086
law 4091
subst 4089 48 0 4090 4092
+ 1 447
= 448 4094
refl 693
law 4096
subst 4095 255 3697 3918 4097
subst 4082 4086 4083 4093 4098
subst 4082 4083 3697 4085 4099
refl 709
law 4101
subst 4081 693 3697 4100 4102
subst 4043 4044 3698 4080 4103
refl 4040
law 4105
subst 4042 709 3698 4104 4106
+ 1 463
= 464 4108
= 462 1
* 441 5
* 3941 17
= 4112 1
* 1 255
* 5 367
= 4115 56
refl 4114
law 4117
subst 4116 255 3697 3918 4118
spec 3944 5 3945
subst 4113 4114 3698 4119 4120
= 462 370
= 451 1
+ 0 441
spec 3 441 310
+ 0 260
+ 0 259
= 4127 2
refl 4126
law 4129
subst 4128 260 441 3951 4130
+ 1 259
= 451 4132
spec 49 5 310
refl 695
law 4135
subst 4133 447 0 4134 4136
subst 4123 4126 4124 4131 4137
subst 4123 4124 441 4125 4138
refl 708
law 4140
subst 4122 695 441 4139 4141
subst 4110 4111 3698 4121 4142
refl 710
law 4144
subst 4109 708 3698 4143 4145
subst 4039 4040 3699 4107 4146
refl 4036
law 4148
subst 4038 710 3699 4147 4149
+ 1 464
= 570 4151
= 569 1
+ 0 0
add0 0
law 4155
+ 0 706
+ 0 568
= 4158 2
mul0 99
law 4160
refl 4157
law 4162
subst 4159 706 0 4161 4163
+ 1 568
= 569 4165
spec 49 99 310
refl 707
law 4168
subst 4166 654 0 4167 4169
subst 4153 4157 4154 4164 4170
subst 4153 4154 0 4156 4171
refl 711
law 4173
subst 4152 707 0 4172 4174
subst 4033 4036 4034 4150 4175
subst 4033 4034 3699 4035 4176
refl 4030
law 4178
subst 4032 711 3699 4177 4179
* 1 570
= 723 4181
= 513 1
+ 0 3696
spec 3 3696 310
+ 0 704
+ 0 445
= 4187 2
= 445 1
+ 614 703
+ 786 444
+ 786 1
= 4191 4192
= 444 1
* 613 114
* 785 197
= 4196 1
* 197 609
* 189 818
= 4199 1
* 114 197
* 4201 194
* 197 189
* 4203 1
* 197 224
= 4204 4205
spec 3782 197 3783
spec 4206 194 4207
* 198 194
* 189 197
* 4210 186
= 4211 3914
spec 3849 114 3850
refl 4209
law 4214
subst 4212 198 4201 4213 4215
= 1 4211
* 4210 1
* 189 494
= 4218 4219
spec 3862 114 3863
spec 4220 194 4221
subst 4217 4209 4198 4222 4215
subst 4200 4209 4202 4216 4223
subst 4200 4202 614 4208 4224
* 197 204
* 189 203
= 4227 224
spec 3916 114 3917
refl 4226
law 4230
subst 4228 204 609 4229 4231
spec 3970 114 3971
subst 4197 4226 4198 4232 4233
subst 4197 4198 614 4225 4234
= 444 325
= 414 1
+ 613 0
add0 613
law 4239
+ 613 488
+ 785 413
+ 785 1
= 4242 4243
spec 49 114 310
refl 4241
law 4246
subst 4244 488 0 4245 4247
+ 1 413
= 414 4249
spec 3916 197 3917
refl 657
law 4252
subst 4250 207 613 4251 4253
subst 4237 4241 4238 4248 4254
subst 4237 4238 613 4240 4255
refl 703
law 4257
subst 4236 657 613 4256 4258
subst 4194 4195 614 4235 4259
refl 4190
law 4261
subst 4193 703 614 4260 4262
+ 1 444
= 445 4264
= 443 1
* 609 197
* 818 189
= 4268 1
* 114 207
* 197 324
= 4271 494
refl 4270
law 4273
subst 4272 207 613 4251 4274
* 818 1
* 197 256
= 4276 4277
spec 3782 194 3783
spec 4278 197 4279
subst 4269 4270 614 4275 4280
= 443 321
= 411 1
+ 0 609
spec 3 609 310
+ 0 204
+ 0 203
= 4287 2
refl 4286
law 4289
subst 4288 204 609 4229 4290
+ 1 203
= 411 4292
spec 49 197 310
refl 659
law 4295
subst 4293 413 0 4294 4296
subst 4283 4286 4284 4291 4297
subst 4283 4284 609 4285 4298
refl 702
law 4300
subst 4282 659 609 4299 4301
subst 4266 4267 614 4281 4302
refl 704
law 4304
subst 4265 702 614 4303 4305
subst 4189 4190 3696 4263 4306
refl 4186
law 4308
subst 4188 704 3696 4307 4309
+ 1 445
= 513 4311
= 512 1
+ 0 655
+ 0 511
= 4315 2
mul0 188
law 4317
refl 4314
law 4319
subst 4316 655 0 4318 4320
+ 1 511
= 512 4322
spec 49 188 310
refl 701
law 4325
subst 4323 700 0 4324 4326
subst 4313 4314 4154 4321 4327
subst 4313 4154 0 4156 4328
refl 705
law 4330
subst 4312 701 0 4329 4331
subst 4183 4186 4184 4310 4332
subst 4183 4184 3696 4185 4333
refl 712
law 4335
subst 4182 705 3696 4334 4336
subst 3695 4030 3700 4180 4337
subst 3695 3700 3180 4029 4338
refl 3692
law 4340
subst 3694 712 3180 4339 4341
+ 1 723
= 724 4343
= 722 1
+ 617 266
+ 610 4346
* 1 441
* 5 3697
+ 4349 252
+ 4348 4350
* 4347 4351
+ 822 376
+ 819 4353
* 5 3941
* 17 3702
+ 4356 365
+ 4355 4357
* 4354 4358
= 4359 1
+ 603 612
+ 578 4361
+ 606 622
+ 605 4363
+ 588 4364
+ 585 4365
+ 4362 4366
+ 815 821
+ 809 4368
+ 817 825
+ 816 4370
+ 813 4371
+ 811 4372
+ 4369 4373
= 4374 1
+ 4361 4366
+ 578 4376
+ 4368 4373
+ 809 4378
= 4379 841
= 4378 1
+ 588 749
+ 585 4382
+ 603 4383
+ 813 828
+ 811 4385
+ 815 4386
= 4387 1
+ 603 4382
+ 585 4389
+ 815 4385
+ 811 4391
= 4392 918
+ 815 920
+ 813 1876
= 4394 4395
spec 3244 588 3245
spec 4396 749 4397
refl 4390
law 4399
subst 4393 4389 3175 4398 4400
+ 815 918
+ 811 1876
= 4402 4403
spec 3244 585 3245
spec 4404 4382 4405
subst 4388 4390 3176 4401 4406
+ 612 4366
+ 603 4408
+ 821 4373
+ 815 4410
= 4411 1876
= 4410 1
+ 612 4365
+ 585 4414
+ 821 4372
+ 811 4416
= 4417 918
= 4416 1
+ 612 4364
+ 588 4420
+ 821 4371
+ 813 4422
= 4423 920
= 4422 1
+ 612 4363
+ 605 4426
+ 821 4370
+ 816 4428
= 4429 2125
+ 821 2127
+ 817 2720
= 4431 4432
spec 3430 606 3431
spec 4433 622 4434
refl 4427
law 4436
subst 4430 4426 748 4435 4437
+ 821 2125
+ 816 2720
= 4439 4440
spec 3430 605 3431
spec 4441 4363 4442
subst 4425 4427 749 4438 4443
refl 4421
law 4445
subst 4424 4420 749 4444 4446
+ 821 920
+ 813 2720
= 4448 4449
spec 3430 588 3431
spec 4450 4364 4451
subst 4419 4421 4382 4447 4452
refl 4415
law 4454
subst 4418 4414 4382 4453 4455
+ 821 918
+ 811 2720
= 4457 4458
spec 3430 585 3431
spec 4459 4365 4460
subst 4413 4415 4383 4456 4461
refl 4409
law 4463
subst 4412 4408 4383 4462 4464
+ 4368 1
+ 815 2720
= 4466 4467
spec 3635 612 3636
spec 4468 4366 4469
subst 4381 4409 4384 4465 4470
subst 4381 4384 3176 4407 4471
refl 4377
law 4473
subst 4380 4376 3176 4472 4474
+ 4369 1
+ 809 4466
= 4476 4477
spec 3687 4361 3688
spec 4478 4366 4479
subst 4375 4377 3177 4475 4480
* 610 4351
* 4346 4351
+ 4482 4483
* 819 4358
* 4353 4358
+ 4485 4486
= 4487 1
+ 4362 4483
+ 4369 4486
= 4490 4476
= 4486 1
+ 605 619
+ 585 4493
+ 606 621
+ 588 4495
+ 4494 4496
+ 816 824
+ 811 4498
+ 817 576
+ 813 4500
+ 4499 4501
= 4502 1
+ 4493 4496
+ 585 4504
+ 4498 4501
+ 811 4506
= 4507 918
= 4506 1
+ 588 4363
+ 605 4510
+ 816 920
+ 813 2125
= 4512 4513
spec 3305 588 3306
spec 4514 4363 4515
+ 619 4496
+ 605 4517
+ 824 4501
+ 816 4519
= 4520 2125
= 4519 1
+ 619 4495
+ 588 4523
+ 824 4500
+ 813 4525
= 4526 920
+ 824 2127
+ 817 3484
= 4528 4529
spec 3494 606 3495
spec 4530 621 4531
refl 4524
law 4533
subst 4527 4523 4363 4532 4534
+ 824 920
+ 813 3484
= 4536 4537
spec 3494 588 3495
spec 4538 4495 4539
subst 4522 4524 4510 4535 4540
refl 4518
law 4542
subst 4521 4517 4510 4541 4543
+ 4498 1
+ 816 3484
= 4545 4546
spec 3620 619 3621
spec 4547 4496 4548
subst 4509 4518 4511 4544 4549
subst 4509 4511 4365 4516 4550
refl 4505
law 4552
subst 4508 4504 4365 4551 4553
+ 4499 1
+ 811 4545
= 4555 4556
spec 3670 4493 3671
spec 4557 4496 4558
subst 4503 4505 4366 4554 4559
* 617 4351
* 266 4351
+ 4561 4562
* 822 4358
* 376 4358
+ 4564 4565
= 4566 1
+ 4494 4562
+ 4499 4565
= 4569 4555
= 4565 1
* 266 4348
* 266 4350
+ 4572 4573
* 376 4355
* 376 4357
+ 4575 4576
= 4577 1
+ 588 4573
+ 813 4576
= 4580 920
= 4576 1
* 266 4349
* 266 252
+ 4583 4584
* 376 4356
* 376 365
+ 4586 4587
= 4588 1
+ 606 4584
+ 817 4587
= 4591 2127
= 4587 1
* 99 188
* 99 4594
* 188 4595
* 194 610
= 4597 1
* 188 4594
* 99 4599
* 194 609
* 114 4601
= 4602 520
= 4601 1
* 4594 188
* 609 1
* 114 260
= 4606 4607
all 3812
spec 83 99 310
spec 4609 188 4610
spec 4608 188 4611
* 200 188
* 204 194
= 4614 441
= 260 441
spec 63 188 310
spec 4616 99 4617
refl 4613
law 4619
subst 4615 200 4594 4618 4620
= 1 4614
* 204 1
* 194 520
= 4623 4624
all 3958
spec 83 188 310
spec 4626 99 4627
spec 4625 188 4628
subst 4622 4613 4599 4629 4620
subst 4604 4613 4605 4621 4630
subst 4604 4605 620 4612 4631
refl 4600
law 4633
subst 4603 4599 620 4632 4634
* 4594 4594
spec 4608 4594 4611
* 200 4594
* 204 609
* 1 609
= 4639 4640
refl 4638
law 4642
subst 4641 200 4594 4618 4643
= 1 4639
spec 4625 4594 4628
subst 4645 4638 4596 4646 4643
subst 4598 4638 4636 4644 4647
subst 4598 4636 4600 4637 4648
subst 4598 4600 621 4635 4649
* 188 252
* 188 4651
* 194 365
* 194 4653
= 4654 260
= 4653 1
* 99 200
* 114 204
= 4658 520
refl 4657
law 4660
subst 4659 200 4594 4618 4661
* 4594 99
spec 4608 99 4611
* 200 99
* 204 114
= 4666 419
refl 4665
law 4668
subst 4667 200 4594 4618 4669
= 1 4666
spec 4625 99 4628
subst 4671 4665 4651 4672 4669
subst 4656 4665 4663 4670 4673
subst 4656 4663 4657 4664 4674
subst 4656 4657 4595 4662 4675
refl 4652
law 4677
subst 4655 4651 4595 4676 4678
* 376 1
* 194 260
= 4680 4681
spec 4626 188 4627
spec 4682 252 4683
subst 4593 4652 4596 4679 4684
subst 4593 4596 621 4650 4685
refl 4590
law 4687
subst 4592 4584 621 4686 4688
+ 1 4587
= 4588 4690
= 4586 1
* 5 358
* 5 4693
* 188 4694
* 17 771
* 17 4696
* 194 4697
= 4698 1
* 188 4693
* 5 4700
* 194 4696
* 17 4702
= 4703 67
= 4702 1
* 5 188
* 4706 358
* 17 194
* 4708 1
* 17 260
= 4709 4710
spec 3760 188 3761
spec 4711 358 4712
* 223 358
* 340 771
* 1 771
= 4715 4716
spec 4616 5 4617
refl 4714
law 4719
subst 4717 223 4706 4718 4720
= 1 4715
* 340 1
* 194 67
= 4723 4724
spec 4626 5 4627
spec 4725 358 4726
subst 4722 4714 4700 4727 4720
subst 4705 4714 4707 4721 4728
subst 4705 4707 595 4713 4729
refl 4701
law 4731
subst 4704 4700 595 4730 4732
* 4706 4693
spec 4711 4693 4712
* 223 4693
* 340 4696
* 1 4696
= 4737 4738
refl 4736
law 4740
subst 4739 223 4706 4718 4741
= 1 4737
spec 4725 4693 4726
subst 4743 4736 4695 4744 4741
subst 4699 4736 4734 4742 4745
subst 4699 4734 4701 4735 4746
subst 4699 4701 606 4733 4747
* 188 4349
* 188 4749
* 194 4356
* 194 4751
= 4752 260
= 4751 1
* 188 3697
* 5 4755
* 194 3702
* 17 4757
= 4758 67
= 4757 1
* 4706 194
spec 4711 194 4712
* 223 194
* 340 186
= 4764 3914
refl 4763
law 4766
subst 4765 223 4706 4718 4767
= 1 4764
spec 4725 194 4726
subst 4769 4763 4755 4770 4767
subst 4760 4763 4761 4768 4771
subst 4760 4761 4693 4762 4772
refl 4756
law 4774
subst 4759 4755 4693 4773 4775
* 4706 3697
spec 4711 3697 4712
* 223 3697
* 340 3702
= 4780 3949
refl 4779
law 4782
subst 4781 223 4706 4718 4783
= 1 4780
spec 4725 3697 4726
subst 4785 4779 4749 4786 4783
subst 4754 4779 4777 4784 4787
subst 4754 4777 4756 4778 4788
subst 4754 4756 4694 4776 4789
refl 4750
law 4791
subst 4753 4749 4694 4790 4792
spec 4682 4349 4683
subst 4692 4750 4695 4793 4794
subst 4692 4695 606 4748 4795
refl 4585
law 4797
subst 4691 4583 606 4796 4798
subst 4589 4590 4495 4689 4799
+ 4356 1
* 376 4801
+ 4586 4680
= 4802 4803
* 759 8
* 759 5
* 759 1
+ 4806 4807
= 4805 4808
all 4809
spec 71 266 310
spec 4810 4349 4811
spec 4804 252 4812
subst 4582 4585 4495 4800 4813
refl 4579
law 4815
subst 4581 4573 4495 4814 4816
+ 1 4576
= 4577 4818
= 4575 1
* 1 358
* 1 4821
* 188 4822
* 5 771
* 5 4824
* 194 4825
= 4826 1
* 188 4821
* 1 4828
* 194 4824
* 5 4830
= 4831 56
= 4830 1
* 1 188
* 4834 358
= 4044 4072
spec 82 188 3797
spec 4836 358 4837
* 231 358
* 255 771
= 4840 4716
spec 4616 1 4617
refl 4839
law 4843
subst 4841 231 4834 4842 4844
= 1 4840
* 255 1
* 194 56
= 4847 4848
spec 4626 1 4627
spec 4849 358 4850
subst 4846 4839 4828 4851 4844
subst 4833 4839 4835 4845 4852
subst 4833 4835 587 4838 4853
refl 4829
law 4855
subst 4832 4828 587 4854 4856
* 4834 4821
spec 4836 4821 4837
* 231 4821
* 255 4824
* 1 4824
= 4861 4862
refl 4860
law 4864
subst 4863 231 4834 4842 4865
= 1 4861
spec 4849 4821 4850
subst 4867 4860 4823 4868 4865
subst 4827 4860 4858 4866 4869
subst 4827 4858 4829 4859 4870
subst 4827 4829 588 4857 4871
* 188 4348
* 188 4873
* 194 4355
* 194 4875
= 4876 260
= 4875 1
* 188 441
* 1 4879
* 194 3941
* 5 4881
= 4882 56
= 4881 1
* 4834 194
spec 4836 194 4837
* 231 194
* 255 186
= 4888 3914
refl 4887
law 4890
subst 4889 231 4834 4842 4891
= 1 4888
spec 4849 194 4850
subst 4893 4887 4879 4894 4891
subst 4884 4887 4885 4892 4895
subst 4884 4885 4821 4886 4896
refl 4880
law 4898
subst 4883 4879 4821 4897 4899
* 4834 441
spec 4836 441 4837
* 231 441
* 255 3941
* 1 3941
= 4904 4905
refl 4903
law 4907
subst 4906 231 4834 4842 4908
= 1 4904
spec 4849 441 4850
subst 4910 4903 4873 4911 4908
subst 4878 4903 4901 4909 4912
subst 4878 4901 4880 4902 4913
subst 4878 4880 4822 4900 4914
refl 4874
law 4916
subst 4877 4873 4822 4915 4917
spec 4682 4348 4683
subst 4820 4874 4823 4918 4919
subst 4820 4823 588 4872 4920
refl 4574
law 4922
subst 4819 4572 588 4921 4923
subst 4578 4579 4496 4817 4924
+ 4355 1
* 376 4926
+ 4575 4680
= 4927 4928
spec 4810 4348 4811
spec 4929 4350 4930
subst 4571 4574 4496 4925 4931
refl 4568
law 4933
subst 4570 4562 4496 4932 4934
+ 1 4565
= 4566 4936
= 4564 1
* 617 4348
* 617 4350
+ 4939 4940
* 822 4355
* 822 4357
+ 4942 4943
= 4944 1
+ 585 4940
+ 811 4943
= 4947 918
= 4943 1
* 617 4349
* 617 252
+ 4950 4951
* 822 4356
* 822 365
+ 4953 4954
= 4955 1
+ 605 4951
+ 816 4954
= 4958 2125
= 4954 1
* 99 613
* 99 4961
* 197 4962
* 114 785
* 114 4964
* 189 4965
= 4966 1
* 197 4961
* 99 4968
* 189 4964
* 114 4970
= 4971 520
= 4970 1
* 99 197
* 4974 613
* 114 189
* 4976 1
* 114 224
= 4977 4978
spec 4609 197 4610
spec 4979 613 4980
* 226 613
* 342 785
* 1 785
= 4983 4984
spec 3849 99 3850
refl 4982
law 4987
subst 4985 226 4974 4986 4988
= 1 4983
* 342 1
* 189 520
= 4991 4992
spec 3862 99 3863
spec 4993 613 4994
subst 4990 4982 4968 4995 4988
subst 4973 4982 4975 4989 4996
subst 4973 4975 618 4981 4997
refl 4969
law 4999
subst 4972 4968 618 4998 5000
* 4974 4961
spec 4979 4961 4980
* 226 4961
* 342 4964
* 1 4964
= 5005 5006
refl 5004
law 5008
subst 5007 226 4974 4986 5009
= 1 5005
spec 4993 4961 4994
subst 5011 5004 4963 5012 5009
subst 4967 5004 5002 5010 5013
subst 4967 5002 4969 5003 5014
subst 4967 4969 619 5001 5015
* 613 252
* 197 5017
* 785 365
* 189 5019
= 5020 224
= 5019 1
* 99 194
* 99 5023
* 197 5024
* 114 186
* 114 5026
* 189 5027
= 5028 1
* 197 5023
* 99 5030
* 189 5026
* 114 5032
= 5033 520
= 5032 1
* 4974 194
spec 4979 194 4980
* 226 194
* 342 186
= 5039 3914
refl 5038
law 5041
subst 5040 226 4974 4986 5042
= 1 5039
spec 4993 194 4994
subst 5044 5038 5030 5045 5042
subst 5035 5038 5036 5043 5046
subst 5035 5036 4961 5037 5047
refl 5031
law 5049
subst 5034 5030 4961 5048 5050
* 4974 5023
spec 4979 5023 4980
* 226 5023
* 342 5026
* 1 5026
= 5055 5056
refl 5054
law 5058
subst 5057 226 4974 4986 5059
= 1 5055
spec 4993 5023 4994
subst 5061 5054 5025 5062 5059
subst 5029 5054 5052 5060 5063
subst 5029 5052 5031 5053 5064
subst 5029 5031 4962 5051 5065
* 194 252
* 197 5067
* 186 365
* 189 5069
= 5070 224
= 5069 1
* 99 332
* 114 208
= 5074 520
spec 3916 99 3917
refl 5073
law 5077
subst 5075 332 5023 5076 5078
* 5023 99
* 5026 1
* 114 256
= 5081 5082
spec 4609 194 4610
spec 5083 99 5084
* 332 99
* 208 114
= 5087 419
refl 5086
law 5089
subst 5088 332 5023 5076 5090
= 1 5087
* 208 1
* 186 520
= 5093 5094
spec 3930 99 3931
spec 5095 99 5096
subst 5092 5086 5067 5097 5090
subst 5072 5086 5080 5091 5098
subst 5072 5080 5073 5085 5099
subst 5072 5073 5024 5079 5100
refl 5068
law 5102
subst 5071 5067 5024 5101 5103
spec 3970 252 3971
subst 5022 5068 5025 5104 5105
subst 5022 5025 4962 5066 5106
refl 5018
law 5108
subst 5021 5017 4962 5107 5109
* 822 1
* 189 3968
= 5111 5112
spec 3862 613 3863
spec 5113 252 5114
subst 4960 5018 4963 5110 5115
subst 4960 4963 619 5016 5116
refl 4957
law 5118
subst 4959 4951 619 5117 5119
+ 1 4954
= 4955 5121
= 4953 1
* 5 3738
* 197 5124
* 17 3741
* 189 5126
= 5127 1
* 197 3738
* 5 5129
* 189 3741
* 17 5131
= 5132 67
= 5131 1
* 3793 579
spec 3842 579 3843
* 3801 579
* 201 760
= 5138 3767
refl 5137
law 5140
subst 5139 3801 3793 3851 5141
= 1 5138
spec 3858 579 3864
subst 5143 5137 5129 5144 5141
subst 5134 5137 5135 5142 5145
subst 5134 5135 593 5136 5146
refl 5130
law 5148
subst 5133 5129 593 5147 5149
* 3793 3738
spec 3842 3738 3843
* 3801 3738
* 201 3741
= 5154 3803
refl 5153
law 5156
subst 5155 3801 3793 3851 5157
= 1 5154
spec 3858 3738 3864
subst 5159 5153 5125 5160 5157
subst 5128 5153 5151 5158 5161
subst 5128 5151 5130 5152 5162
subst 5128 5130 605 5150 5163
* 613 4349
* 197 5165
* 785 4356
* 189 5167
= 5168 224
= 5167 1
* 5 3825
* 197 5171
* 17 3828
* 189 5173
= 5174 1
* 5 3832
* 17 3834
= 5177 67
refl 5176
law 5179
subst 5178 3832 3738 3868 5180
* 3793 3825
spec 3842 3825 3843
* 3801 3825
* 201 3828
= 5185 3881
refl 5184
law 5187
subst 5186 3801 3793 3851 5188
= 1 5185
spec 3858 3825 3864
subst 5190 5184 5172 5191 5188
subst 5175 5184 5182 5189 5192
subst 5175 5182 5176 5183 5193
subst 5175 5176 5124 5181 5194
* 194 4349
* 197 5196
* 186 4356
* 189 5198
= 5199 224
= 5198 1
* 5 3900
* 17 3902
= 5203 67
refl 5202
law 5205
subst 5204 3900 3825 3936 5206
* 3697 3697
spec 3909 3697 3910
* 255 3697
* 367 3702
= 5211 3949
refl 5210
law 5213
subst 5212 255 3697 3918 5214
= 1 5211
spec 3925 3697 3932
subst 5216 5210 5196 5217 5214
subst 5201 5210 5208 5215 5218
subst 5201 5208 5202 5209 5219
subst 5201 5202 5171 5207 5220
refl 5197
law 5222
subst 5200 5196 5171 5221 5223
spec 3970 4349 3971
subst 5170 5197 5172 5224 5225
subst 5170 5172 5124 5195 5226
refl 5166
law 5228
subst 5169 5165 5124 5227 5229
spec 5113 4349 5114
subst 5123 5166 5125 5230 5231
subst 5123 5125 605 5164 5232
refl 4952
law 5234
subst 5122 4950 605 5233 5235
subst 4956 4957 4493 5120 5236
* 822 4801
+ 4953 5111
= 5238 5239
* 3487 8
* 3487 5
* 3487 1
+ 5242 5243
= 5241 5244
all 5245
spec 71 617 310
spec 5246 4349 5247
spec 5240 252 5248
subst 4949 4952 4493 5237 5249
refl 4946
law 5251
subst 4948 4940 4493 5250 5252
+ 1 4943
= 4944 5254
= 4942 1
* 1 579
* 1 5257
* 197 5258
* 5 760
* 5 5260
* 189 5261
= 5262 1
* 197 5257
* 1 5264
* 189 5260
* 5 5266
= 5267 56
= 5266 1
* 325 579
spec 3876 579 3877
* 494 579
* 230 760
= 5273 3767
refl 5272
law 5275
subst 5274 494 325 3883 5276
= 1 5273
spec 3781 579 3888
subst 5278 5272 5264 5279 5276
subst 5269 5272 5270 5277 5280
subst 5269 5270 584 5271 5281
refl 5265
law 5283
subst 5268 5264 584 5282 5284
* 325 5257
spec 3876 5257 3877
* 494 5257
* 230 5260
* 1 5260
= 5289 5290
refl 5288
law 5292
subst 5291 494 325 3883 5293
= 1 5289
spec 3781 5257 3888
subst 5295 5288 5259 5296 5293
subst 5263 5288 5286 5294 5297
subst 5263 5286 5265 5287 5298
subst 5263 5265 585 5285 5299
* 613 4348
* 197 5301
* 785 4355
* 189 5303
= 5304 224
= 5303 1
* 1 376
* 1 5307
* 197 5308
* 5 759
* 5 5310
* 189 5311
= 5312 1
* 197 5307
* 1 5314
* 189 5310
* 5 5316
= 5317 56
= 5316 1
* 325 376
spec 3876 376 3877
* 494 376
* 230 759
= 5323 3847
refl 5322
law 5325
subst 5324 494 325 3883 5326
= 1 5323
spec 3781 376 3888
subst 5328 5322 5314 5329 5326
subst 5319 5322 5320 5327 5330
subst 5319 5320 5257 5321 5331
refl 5315
law 5333
subst 5318 5314 5257 5332 5334
* 325 5307
spec 3876 5307 3877
* 494 5307
* 230 5310
* 1 5310
= 5339 5340
refl 5338
law 5342
subst 5341 494 325 3883 5343
= 1 5339
spec 3781 5307 3888
subst 5345 5338 5309 5346 5343
subst 5313 5338 5336 5344 5347
subst 5313 5336 5315 5337 5348
subst 5313 5315 5258 5335 5349
* 194 4348
* 197 5351
* 186 4355
* 189 5353
= 5354 224
= 5353 1
* 194 441
* 1 5357
* 186 3941
* 5 5359
= 5360 56
= 5359 1
* 441 194
spec 3944 194 3945
* 260 194
* 259 186
= 5366 3914
refl 5365
law 5368
subst 5367 260 441 3951 5369
= 1 5366
spec 3958 194 3959
subst 5371 5365 5357 5372 5369
subst 5362 5365 5363 5370 5373
subst 5362 5363 5307 5364 5374
refl 5358
law 5376
subst 5361 5357 5307 5375 5377
* 441 441
spec 3944 441 3945
* 260 441
* 259 3941
= 5382 4905
refl 5381
law 5384
subst 5383 260 441 3951 5385
= 1 5382
spec 3958 441 3959
subst 5387 5381 5351 5388 5385
subst 5356 5381 5379 5386 5389
subst 5356 5379 5358 5380 5390
subst 5356 5358 5308 5378 5391
refl 5352
law 5393
subst 5355 5351 5308 5392 5394
spec 3970 4348 3971
subst 5306 5352 5309 5395 5396
subst 5306 5309 5258 5350 5397
refl 5302
law 5399
subst 5305 5301 5258 5398 5400
spec 5113 4348 5114
subst 5256 5302 5259 5401 5402
subst 5256 5259 585 5300 5403
refl 4941
law 5405
subst 5255 4939 585 5404 5406
subst 4945 4946 4494 5253 5407
* 822 4926
+ 4942 5111
= 5409 5410
spec 5246 4348 5247
spec 5411 4350 5412
subst 4938 4941 4494 5408 5413
refl 4563
law 5415
subst 4937 4561 4494 5414 5416
subst 4567 4568 4497 4935 5417
* 4353 1
+ 5111 4680
= 5419 5420
+ 3487 5
* 5422 1
+ 5243 56
= 5423 5424
all 5425
spec 77 617 310
spec 5426 266 5427
spec 5421 4351 5428
subst 4492 4563 4497 5418 5429
subst 4492 4497 4366 4560 5430
refl 4489
law 5432
subst 4491 4483 4366 5431 5433
+ 1 4486
= 4487 5435
= 4485 1
* 610 4348
* 610 4350
+ 5438 5439
* 819 4355
* 819 4357
+ 5441 5442
= 5443 1
+ 578 5439
+ 809 5442
= 5446 841
= 5442 1
* 610 4349
* 610 252
+ 5449 5450
* 819 4356
* 819 365
+ 5452 5453
= 5454 1
+ 603 5450
+ 815 5453
= 5457 1876
= 5453 1
* 99 609
* 99 5460
* 114 5461
* 114 818
* 114 5463
* 197 5464
= 5465 1
* 114 5460
* 99 5467
* 197 5463
* 114 5469
= 5470 520
= 5469 1
* 382 609
* 4201 1
* 114 494
= 5474 5475
spec 4609 114 4610
spec 5476 609 5477
* 233 609
* 198 818
* 1 818
= 5480 5481
spec 3769 99 3770
refl 5479
law 5484
subst 5482 233 382 5483 5485
= 1 5480
* 198 1
* 197 520
= 5488 5489
spec 3782 99 3783
spec 5490 609 5491
subst 5487 5479 5467 5492 5485
subst 5472 5479 5473 5486 5493
subst 5472 5473 611 5478 5494
refl 5468
law 5496
subst 5471 5467 611 5495 5497
* 382 5460
spec 5476 5460 5477
* 233 5460
* 198 5463
* 1 5463
= 5502 5503
refl 5501
law 5505
subst 5504 233 382 5483 5506
= 1 5502
spec 5490 5460 5491
subst 5508 5501 5462 5509 5506
subst 5466 5501 5499 5507 5510
subst 5466 5499 5468 5500 5511
subst 5466 5468 612 5498 5512
* 609 252
* 114 5514
* 818 365
* 197 5516
= 5517 494
= 5516 1
* 114 5024
* 197 5027
= 5521 1
* 114 5023
* 99 5523
* 197 5026
* 114 5525
= 5526 520
= 5525 1
* 382 194
spec 5476 194 5477
* 233 194
* 198 186
= 5532 3914
refl 5531
law 5534
subst 5533 233 382 5483 5535
= 1 5532
spec 5490 194 5491
subst 5537 5531 5523 5538 5535
subst 5528 5531 5529 5536 5539
subst 5528 5529 5460 5530 5540
refl 5524
law 5542
subst 5527 5523 5460 5541 5543
* 382 5023
spec 5476 5023 5477
* 233 5023
* 198 5026
= 5548 5056
refl 5547
law 5550
subst 5549 233 382 5483 5551
= 1 5548
spec 5490 5023 5491
subst 5553 5547 5520 5554 5551
subst 5522 5547 5545 5552 5555
subst 5522 5545 5524 5546 5556
subst 5522 5524 5461 5544 5557
* 114 5067
* 197 5069
= 5560 494
refl 5559
law 5562
subst 5561 5067 5024 5101 5563
spec 4278 252 4279
subst 5519 5559 5520 5564 5565
subst 5519 5520 5461 5558 5566
refl 5515
law 5568
subst 5518 5514 5461 5567 5569
* 819 1
* 197 4276
= 5571 5572
spec 3782 609 3783
spec 5573 252 5574
subst 5459 5515 5462 5570 5575
subst 5459 5462 612 5513 5576
refl 5456
law 5578
subst 5458 5450 612 5577 5579
+ 1 5453
= 5454 5581
= 5452 1
* 5 575
* 5 5584
* 114 5585
* 17 764
* 17 5587
* 197 5588
= 5589 1
* 114 5584
* 5 5591
* 197 5587
* 17 5593
= 5594 67
= 5593 1
* 3751 575
spec 3756 575 3762
* 3764 575
* 234 764
* 1 764
= 5600 5601
refl 5599
law 5603
subst 5602 3764 3751 3771 5604
= 1 5600
spec 3778 575 3784
subst 5606 5599 5591 5607 5604
subst 5596 5599 5597 5605 5608
subst 5596 5597 589 5598 5609
refl 5592
law 5611
subst 5595 5591 589 5610 5612
* 3751 5584
spec 3756 5584 3762
* 3764 5584
* 234 5587
* 1 5587
= 5617 5618
refl 5616
law 5620
subst 5619 3764 3751 3771 5621
= 1 5617
spec 3778 5584 3784
subst 5623 5616 5586 5624 5621
subst 5590 5616 5614 5622 5625
subst 5590 5614 5592 5615 5626
subst 5590 5592 603 5613 5627
* 609 4349
* 114 5629
* 818 4356
* 197 5631
= 5632 494
= 5631 1
* 114 5171
* 197 5173
= 5636 1
* 114 3825
* 5 5638
* 197 3828
* 17 5640
= 5641 67
= 5640 1
* 3751 376
spec 3756 376 3762
* 3764 376
* 234 759
= 5647 3847
refl 5646
law 5649
subst 5648 3764 3751 3771 5650
= 1 5647
spec 3778 376 3784
subst 5652 5646 5638 5653 5650
subst 5643 5646 5644 5651 5654
subst 5643 5644 5584 5645 5655
refl 5639
law 5657
subst 5642 5638 5584 5656 5658
* 3751 3825
spec 3756 3825 3762
* 3764 3825
* 234 3828
= 5663 3881
refl 5662
law 5665
subst 5664 3764 3751 3771 5666
= 1 5663
spec 3778 3825 3784
subst 5668 5662 5635 5669 5666
subst 5637 5662 5660 5667 5670
subst 5637 5660 5639 5661 5671
subst 5637 5639 5585 5659 5672
* 114 5196
* 197 5198
= 5675 494
refl 5674
law 5677
subst 5676 5196 5171 5221 5678
spec 4278 4349 4279
subst 5634 5674 5635 5679 5680
subst 5634 5635 5585 5673 5681
refl 5630
law 5683
subst 5633 5629 5585 5682 5684
spec 5573 4349 5574
subst 5583 5630 5586 5685 5686
subst 5583 5586 603 5628 5687
refl 5451
law 5689
subst 5582 5449 603 5688 5690
subst 5455 5456 4361 5580 5691
* 819 4801
+ 5452 5571
= 5693 5694
* 3423 8
* 3423 5
* 3423 1
+ 5697 5698
= 5696 5699
all 5700
spec 71 610 310
spec 5701 4349 5702
spec 5695 252 5703
subst 5448 5451 4361 5692 5704
refl 5445
law 5706
subst 5447 5439 4361 5705 5707
+ 1 5442
= 5443 5709
= 5441 1
* 1 575
* 1 5712
* 114 5713
* 5 764
* 5 5715
* 197 5716
= 5717 1
* 114 5712
* 1 5719
* 197 5715
* 5 5721
= 5722 56
= 5721 1
* 419 575
spec 3796 575 3798
* 520 575
* 3801 764
= 5728 5601
refl 5727
law 5730
subst 5729 520 419 3805 5731
= 1 5728
spec 3812 575 3813
subst 5733 5727 5719 5734 5731
subst 5724 5727 5725 5732 5735
subst 5724 5725 577 5726 5736
refl 5720
law 5738
subst 5723 5719 577 5737 5739
* 419 5712
spec 3796 5712 3798
* 520 5712
* 3801 5715
* 1 5715
= 5744 5745
refl 5743
law 5747
subst 5746 520 419 3805 5748
= 1 5744
spec 3812 5712 3813
subst 5750 5743 5714 5751 5748
subst 5718 5743 5741 5749 5752
subst 5718 5741 5720 5742 5753
subst 5718 5720 578 5740 5754
* 609 4348
* 114 5756
* 818 4355
* 197 5758
= 5759 494
= 5758 1
* 114 5308
* 197 5311
= 5763 1
* 114 5307
* 1 5765
* 197 5310
* 5 5767
= 5768 56
= 5767 1
* 419 376
spec 3796 376 3798
* 520 376
* 3801 759
= 5774 3847
refl 5773
law 5776
subst 5775 520 419 3805 5777
= 1 5774
spec 3812 376 3813
subst 5779 5773 5765 5780 5777
subst 5770 5773 5771 5778 5781
subst 5770 5771 5712 5772 5782
refl 5766
law 5784
subst 5769 5765 5712 5783 5785
* 419 5307
spec 3796 5307 3798
* 520 5307
* 3801 5310
= 5790 5340
refl 5789
law 5792
subst 5791 520 419 3805 5793
= 1 5790
spec 3812 5307 3813
subst 5795 5789 5762 5796 5793
subst 5764 5789 5787 5794 5797
subst 5764 5787 5766 5788 5798
subst 5764 5766 5713 5786 5799
* 114 5351
* 197 5353
= 5802 494
refl 5801
law 5804
subst 5803 5351 5308 5392 5805
spec 4278 4348 4279
subst 5761 5801 5762 5806 5807
subst 5761 5762 5713 5800 5808
refl 5757
law 5810
subst 5760 5756 5713 5809 5811
spec 5573 4348 5574
subst 5711 5757 5714 5812 5813
subst 5711 5714 578 5755 5814
refl 5440
law 5816
subst 5710 5438 578 5815 5817
subst 5444 5445 4362 5708 5818
* 819 4926
+ 5441 5571
= 5820 5821
spec 5701 4348 5702
spec 5822 4350 5823
subst 5437 5440 4362 5819 5824
refl 4484
law 5826
subst 5436 4482 4362 5825 5827
subst 4488 4489 4367 5434 5828
* 4354 1
+ 5571 5419
= 5830 5831
+ 3423 5
* 5833 1
+ 5698 56
= 5834 5835
all 5836
spec 77 610 310
spec 5837 4346 5838
spec 5832 4351 5839
subst 4360 4484 4367 5829 5840
subst 4360 4367 3177 4481 5841
* 4347 698
* 4354 566
= 5844 5830
= 566 1
+ 4348 4349
+ 252 5847
+ 4355 4356
+ 365 5849
= 5850 1
+ 252 4349
+ 4348 5852
+ 365 4356
+ 4355 5854
= 5855 4926
+ 365 1
+ 1 365
= 5857 5858
spec 15 252 310
spec 5859 4349 5860
refl 5853
law 5862
subst 5856 5852 4350 5861 5863
+ 365 4926
+ 4355 5857
= 5865 5866
* 197 197
+ 5868 8
+ 5868 1
+ 5 5870
= 5869 5871
all 5872
spec 34 252 310
spec 5873 4348 5874
spec 5867 4349 5875
subst 5851 5853 4351 5864 5876
+ 252 697
+ 365 453
= 5879 5857
= 453 1
+ 4349 4348
+ 1 4356
= 4801 5883
spec 15 4349 310
spec 5884 4348 5885
+ 4349 696
+ 4356 452
= 5888 4801
= 452 1
* 441 1
* 3941 5
= 5892 1
* 1 260
* 5 259
= 5895 56
refl 5894
law 5897
subst 5896 260 441 3951 5898
spec 3944 1 3945
subst 5893 5894 4348 5899 5900
= 452 61
refl 696
law 5903
subst 5902 695 441 4139 5904
subst 5890 5891 4348 5901 5905
refl 5887
law 5907
subst 5889 696 4348 5906 5908
+ 1 452
= 453 5910
= 449 1
* 3697 5
* 3702 17
= 5914 1
* 5 255
* 17 367
= 5917 67
refl 5916
law 5919
subst 5918 255 3697 3918 5920
spec 3909 5 3910
subst 5915 5916 4349 5921 5922
= 449 370
refl 694
law 5925
subst 5924 693 3697 4100 5926
subst 5912 5913 4349 5923 5927
refl 697
law 5929
subst 5911 694 4349 5928 5930
subst 5881 5887 5882 5909 5931
subst 5881 5882 5847 5886 5932
refl 5878
law 5934
subst 5880 697 5847 5933 5935
+ 1 453
= 566 5937
= 565 1
+ 252 0
add0 252
law 5941
= 565 5857
mul0 0
law 5944
refl 692
law 5946
subst 5943 517 0 5945 5947
subst 5939 5940 252 5942 5948
refl 698
law 5950
subst 5938 692 252 5949 5951
subst 5846 5878 5848 5936 5952
subst 5846 5848 4351 5877 5953
refl 5843
law 5955
subst 5845 698 4351 5954 5956
* 1 566
= 722 5958
= 519 1
+ 610 617
+ 266 5961
+ 819 822
+ 376 5963
= 5964 1
+ 266 617
+ 610 5966
+ 376 822
+ 819 5968
+ 819 1
= 5969 5970
+ 376 1
+ 1 376
= 5972 5973
spec 15 266 310
spec 5974 617 5975
refl 5967
law 5977
subst 5971 5966 4346 5976 5978
+ 376 5970
+ 819 5972
= 5980 5981
+ 759 8
+ 759 1
+ 5 5984
= 5983 5985
all 5986
spec 34 266 310
spec 5987 610 5988
spec 5982 617 5989
subst 5965 5967 4347 5979 5990
+ 266 690
+ 376 460
= 5993 5972
= 460 1
+ 617 610
+ 822 1
+ 1 822
= 5997 5998
spec 15 617 310
spec 5999 610 6000
+ 617 689
+ 822 459
= 6003 5997
= 459 1
* 609 114
* 818 197
= 6007 1
* 197 203
= 6009 494
refl 4658
law 6011
subst 6010 204 609 4229 6012
spec 4278 114 4279
subst 6008 4658 610 6013 6014
= 459 325
refl 689
law 6017
subst 6016 659 609 4299 6018
subst 6005 6006 610 6015 6019
refl 6002
law 6021
subst 6004 689 610 6020 6022
+ 1 459
= 460 6024
= 458 1
* 613 197
* 785 189
= 6028 1
* 197 207
* 189 324
= 6031 224
refl 6030
law 6033
subst 6032 207 613 4251 6034
spec 3970 197 3971
subst 6029 6030 617 6035 6036
= 458 321
refl 688
law 6039
subst 6038 657 613 4256 6040
subst 6026 6027 617 6037 6041
refl 690
law 6043
subst 6025 688 617 6042 6044
subst 5995 6002 5996 6023 6045
subst 5995 5996 5961 6001 6046
refl 5992
law 6048
subst 5994 690 5961 6047 6049
+ 1 460
= 519 6051
= 518 1
+ 266 0
add0 266
law 6055
= 518 5972
refl 687
law 6058
subst 6057 517 0 5945 6059
subst 6053 6054 266 6056 6060
refl 691
law 6062
subst 6052 687 266 6061 6063
subst 5960 5992 5962 6050 6064
subst 5960 5962 4347 5991 6065
refl 699
law 6067
subst 5959 691 4347 6066 6068
subst 4345 5843 4352 5957 6069
subst 4345 4352 3177 5842 6070
refl 713
law 6072
subst 4344 699 3177 6071 6073
subst 3174 3692 3181 4342 6074
subst 3174 3181 757 3691 6075
refl 3171
law 6077
subst 3173 713 757 6076 6078
+ 1 724
= 725 6080
= 721 1
+ 608 608
+ 604 6083
+ 604 6084
+ 599 6085
+ 599 6086
+ 594 6087
+ 594 6088
+ 590 6089
+ 590 6090
+ 582 6091
+ 582 6092
+ 607 728
+ 607 6094
+ 602 6095
+ 602 6096
+ 596 6097
+ 596 6098
+ 6093 6099
+ 784 784
+ 782 6101
+ 782 6102
+ 777 6103
+ 777 6104
+ 770 6105
+ 770 6106
+ 767 6107
+ 767 6108
+ 763 6109
+ 763 6110
+ 783 789
+ 783 6112
+ 780 6113
+ 780 6114
+ 774 6115
+ 774 6116
+ 6111 6117
= 6118 1
+ 6092 6099
+ 582 6120
+ 6110 6117
+ 763 6122
= 6123 843
= 6122 1
+ 6091 6099
+ 582 6126
+ 6109 6117
+ 763 6128
= 6129 843
= 6128 1
+ 6090 6099
+ 590 6132
+ 6108 6117
+ 767 6134
= 6135 922
= 6134 1
+ 6089 6099
+ 590 6138
+ 6107 6117
+ 767 6140
= 6141 922
= 6140 1
+ 6088 6099
+ 594 6144
+ 6106 6117
+ 770 6146
= 6147 1052
= 6146 1
+ 6087 6099
+ 594 6150
+ 6105 6117
+ 770 6152
= 6153 1052
= 6152 1
+ 596 737
+ 596 6156
+ 599 6157
+ 774 798
+ 774 6159
+ 777 6160
= 6161 1
+ 599 6156
+ 596 6163
+ 777 6159
+ 774 6165
= 6166 1256
+ 777 1256
+ 774 1461
= 6168 6169
spec 1471 596 1472
spec 6170 737 6171
refl 6164
law 6173
subst 6167 6163 739 6172 6174
spec 6170 6156 6171
subst 6162 6164 740 6175 6176
+ 6086 6099
+ 599 6178
+ 6104 6117
+ 777 6180
= 6181 1461
= 6180 1
+ 596 736
+ 596 6184
+ 599 6185
+ 774 797
+ 774 6187
+ 777 6188
= 6189 1
+ 599 6184
+ 596 6191
+ 777 6187
+ 774 6193
= 6194 1256
spec 6170 736 6171
refl 6192
law 6197
subst 6195 6191 6156 6196 6198
spec 6170 6184 6171
subst 6190 6192 6157 6199 6200
+ 6085 6099
+ 599 6202
+ 6103 6117
+ 777 6204
= 6205 1461
= 6204 1
+ 602 733
+ 602 6208
+ 596 6209
+ 596 6210
+ 604 6211
+ 780 794
+ 780 6213
+ 774 6214
+ 774 6215
+ 782 6216
= 6217 1
+ 604 6210
+ 596 6219
+ 782 6215
+ 774 6221
= 6222 1256
= 6221 1
+ 604 6209
+ 596 6225
+ 782 6214
+ 774 6227
= 6228 1256
= 6227 1
+ 604 6208
+ 602 6231
+ 782 6213
+ 780 6233
= 6234 1665
+ 782 1665
+ 780 1878
= 6236 6237
spec 1887 602 1888
spec 6238 733 6239
refl 6232
law 6241
subst 6235 6231 735 6240 6242
spec 6238 6208 6239
subst 6230 6232 736 6243 6244
refl 6226
law 6246
subst 6229 6225 736 6245 6247
+ 782 1256
+ 774 1878
= 6249 6250
spec 1887 596 1888
spec 6251 6209 6252
subst 6224 6226 6184 6248 6253
refl 6220
law 6255
subst 6223 6219 6184 6254 6256
spec 6251 6210 6252
subst 6218 6220 6185 6257 6258
+ 6084 6099
+ 604 6260
+ 6102 6117
+ 782 6262
= 6263 1878
= 6262 1
+ 602 732
+ 602 6266
+ 596 6267
+ 596 6268
+ 604 6269
+ 780 793
+ 780 6271
+ 774 6272
+ 774 6273
+ 782 6274
= 6275 1
+ 604 6268
+ 596 6277
+ 782 6273
+ 774 6279
= 6280 1256
= 6279 1
+ 604 6267
+ 596 6283
+ 782 6272
+ 774 6285
= 6286 1256
= 6285 1
+ 604 6266
+ 602 6289
+ 782 6271
+ 780 6291
= 6292 1665
spec 6238 732 6239
refl 6290
law 6295
subst 6293 6289 6208 6294 6296
spec 6238 6266 6239
subst 6288 6290 6209 6297 6298
refl 6284
law 6300
subst 6287 6283 6209 6299 6301
spec 6251 6267 6252
subst 6282 6284 6210 6302 6303
refl 6278
law 6305
subst 6281 6277 6210 6304 6306
spec 6251 6268 6252
subst 6276 6278 6211 6307 6308
+ 6083 6099
+ 604 6310
+ 6101 6117
+ 782 6312
= 6313 1878
= 6312 1
+ 607 729
+ 607 6316
+ 602 6317
+ 602 6318
+ 596 6319
+ 596 6320
+ 608 6321
+ 783 790
+ 783 6323
+ 780 6324
+ 780 6325
+ 774 6326
+ 774 6327
+ 784 6328
= 6329 1
+ 608 6320
+ 596 6331
+ 784 6327
+ 774 6333
= 6334 1256
= 6333 1
+ 608 6319
+ 596 6337
+ 784 6326
+ 774 6339
= 6340 1256
= 6339 1
+ 608 6318
+ 602 6343
+ 784 6325
+ 780 6345
= 6346 1665
= 6345 1
+ 608 6317
+ 602 6349
+ 784 6324
+ 780 6351
= 6352 1665
= 6351 1
+ 608 6316
+ 607 6355
+ 784 6323
+ 783 6357
= 6358 2129
+ 784 2129
+ 783 2421
= 6360 6361
spec 2429 607 2430
spec 6362 729 6363
refl 6356
law 6365
subst 6359 6355 731 6364 6366
spec 6362 6316 6363
subst 6354 6356 732 6367 6368
refl 6350
law 6370
subst 6353 6349 732 6369 6371
+ 784 1665
+ 780 2421
= 6373 6374
spec 2429 602 2430
spec 6375 6317 6376
subst 6348 6350 6266 6372 6377
refl 6344
law 6379
subst 6347 6343 6266 6378 6380
spec 6375 6318 6376
subst 6342 6344 6267 6381 6382
refl 6338
law 6384
subst 6341 6337 6267 6383 6385
+ 784 1256
+ 774 2421
= 6387 6388
spec 2429 596 2430
spec 6389 6319 6390
subst 6336 6338 6268 6386 6391
refl 6332
law 6393
subst 6335 6331 6268 6392 6394
spec 6389 6320 6390
subst 6330 6332 6269 6395 6396
+ 608 6099
+ 608 6398
+ 784 6117
+ 784 6400
= 6401 2421
= 6400 1
+ 608 6098
+ 596 6404
+ 784 6116
+ 774 6406
= 6407 1256
= 6406 1
+ 608 6097
+ 596 6410
+ 784 6115
+ 774 6412
= 6413 1256
= 6412 1
+ 608 6096
+ 602 6416
+ 784 6114
+ 780 6418
= 6419 1665
= 6418 1
+ 608 6095
+ 602 6422
+ 784 6113
+ 780 6424
= 6425 1665
= 6424 1
+ 608 6094
+ 607 6428
+ 784 6112
+ 783 6430
= 6431 2129
spec 6362 728 6363
refl 6429
law 6434
subst 6432 6428 6316 6433 6435
spec 6362 6094 6363
subst 6427 6429 6317 6436 6437
refl 6423
law 6439
subst 6426 6422 6317 6438 6440
spec 6375 6095 6376
subst 6421 6423 6318 6441 6442
refl 6417
law 6444
subst 6420 6416 6318 6443 6445
spec 6375 6096 6376
subst 6415 6417 6319 6446 6447
refl 6411
law 6449
subst 6414 6410 6319 6448 6450
spec 6389 6097 6390
subst 6409 6411 6320 6451 6452
refl 6405
law 6454
subst 6408 6404 6320 6453 6455
spec 6389 6098 6390
subst 6403 6405 6321 6456 6457
refl 6399
law 6459
subst 6402 6398 6321 6458 6460
+ 6101 1
+ 784 2421
= 6462 6463
spec 2955 608 2956
spec 6464 6099 6465
subst 6315 6399 6322 6461 6466
subst 6315 6322 6269 6397 6467
refl 6311
law 6469
subst 6314 6310 6269 6468 6470
+ 6102 1
+ 782 6462
= 6472 6473
spec 3005 6083 3006
spec 6474 6099 6475
subst 6265 6311 6270 6471 6476
subst 6265 6270 6211 6309 6477
refl 6261
law 6479
subst 6264 6260 6211 6478 6480
+ 6103 1
+ 782 6472
= 6482 6483
spec 3005 6084 3006
spec 6484 6099 6485
subst 6207 6261 6212 6481 6486
subst 6207 6212 6185 6259 6487
refl 6203
law 6489
subst 6206 6202 6185 6488 6490
+ 6104 1
+ 777 6482
= 6492 6493
spec 3055 6085 3056
spec 6494 6099 6495
subst 6183 6203 6186 6491 6496
subst 6183 6186 6157 6201 6497
refl 6179
law 6499
subst 6182 6178 6157 6498 6500
+ 6105 1
+ 777 6492
= 6502 6503
spec 3055 6086 3056
spec 6504 6099 6505
subst 6155 6179 6158 6501 6506
subst 6155 6158 740 6177 6507
refl 6151
law 6509
subst 6154 6150 740 6508 6510
+ 6106 1
+ 770 6502
= 6512 6513
spec 3105 6087 3106
spec 6514 6099 6515
subst 6149 6151 741 6511 6516
refl 6145
law 6518
subst 6148 6144 741 6517 6519
+ 6107 1
+ 770 6512
= 6521 6522
spec 3105 6088 3106
spec 6523 6099 6524
subst 6143 6145 742 6520 6525
refl 6139
law 6527
subst 6142 6138 742 6526 6528
+ 6108 1
+ 767 6521
= 6530 6531
spec 3130 6089 3131
spec 6532 6099 6533
subst 6137 6139 743 6529 6534
refl 6133
law 6536
subst 6136 6132 743 6535 6537
+ 6109 1
+ 767 6530
= 6539 6540
spec 3130 6090 3131
spec 6541 6099 6542
subst 6131 6133 744 6538 6543
refl 6127
law 6545
subst 6130 6126 744 6544 6546
+ 6110 1
+ 763 6539
= 6548 6549
spec 3155 6091 3156
spec 6550 6099 6551
subst 6125 6127 745 6547 6552
refl 6121
law 6554
subst 6124 6120 745 6553 6555
+ 6111 1
+ 763 6548
= 6557 6558
spec 3155 6092 3156
spec 6559 6099 6560
subst 6119 6121 746 6556 6561
+ 6093 685
+ 6111 720
= 6564 6557
= 720 1
+ 607 616
+ 602 6567
+ 596 6568
+ 6569 6569
+ 783 788
+ 780 6571
+ 774 6572
+ 6573 6573
= 6574 1
+ 6568 6569
+ 596 6576
+ 6572 6573
+ 774 6578
= 6579 1256
= 6578 1
+ 596 6096
+ 602 6582
+ 780 1256
+ 774 1665
= 6584 6585
spec 1675 596 1676
spec 6586 6096 6587
+ 6567 6569
+ 602 6589
+ 6571 6573
+ 780 6591
= 6592 1665
= 6591 1
+ 602 6094
+ 596 6595
+ 607 6596
+ 780 6112
+ 774 6598
+ 783 6599
= 6600 1
+ 607 6595
+ 596 6602
+ 783 6598
+ 774 6604
= 6605 1256
+ 783 1665
+ 780 2129
= 6607 6608
spec 2137 602 2138
spec 6609 6094 6610
refl 6603
law 6612
subst 6606 6602 6096 6611 6613
+ 783 1256
+ 774 2129
= 6615 6616
spec 2137 596 2138
spec 6617 6595 6618
subst 6601 6603 6582 6614 6619
+ 616 6569
+ 607 6621
+ 788 6573
+ 783 6623
= 6624 2129
= 6623 1
+ 616 6568
+ 596 6627
+ 788 6572
+ 774 6629
= 6630 1256
= 6629 1
+ 616 6567
+ 602 6633
+ 788 6571
+ 780 6635
= 6636 1665
+ 788 2129
+ 783 2722
= 6638 6639
spec 2733 607 2734
spec 6640 616 6641
refl 6634
law 6643
subst 6637 6633 6094 6642 6644
+ 788 1665
+ 780 2722
= 6646 6647
spec 2733 602 2734
spec 6648 6567 6649
subst 6632 6634 6595 6645 6650
refl 6628
law 6652
subst 6631 6627 6595 6651 6653
+ 788 1256
+ 774 2722
= 6655 6656
spec 2733 596 2734
spec 6657 6568 6658
subst 6626 6628 6596 6654 6659
refl 6622
law 6661
subst 6625 6621 6596 6660 6662
+ 6571 1
= 6664 6639
spec 2980 616 2981
spec 6665 6569 6666
subst 6594 6622 6597 6663 6667
subst 6594 6597 6582 6620 6668
refl 6590
law 6670
subst 6593 6589 6582 6669 6671
+ 6572 1
+ 780 6664
= 6673 6674
spec 3030 6567 3031
spec 6675 6569 6676
subst 6581 6590 6583 6672 6677
subst 6581 6583 6098 6588 6678
refl 6577
law 6680
subst 6580 6576 6098 6679 6681
+ 6573 1
+ 774 6673
= 6683 6684
spec 3080 6568 3081
spec 6685 6569 6686
subst 6575 6577 6099 6682 6687
+ 6569 684
+ 6573 719
= 6690 6683
= 719 1
+ 4693 4961
+ 4834 382
* 6693 6694
+ 4696 4964
+ 3697 4201
* 6696 6697
= 6698 1
+ 596 607
+ 602 616
+ 6700 6701
+ 774 783
+ 780 788
+ 6703 6704
= 6705 1
+ 607 6701
+ 596 6707
+ 783 6704
+ 774 6709
= 6710 1256
spec 6609 616 6610
refl 6708
law 6713
subst 6711 6707 6568 6712 6714
+ 6703 1
= 6716 6616
spec 3080 607 3081
spec 6717 6701 6718
subst 6706 6708 6569 6715 6719
* 4693 6694
* 4961 6694
+ 6721 6722
* 4696 6697
* 4964 6697
+ 6724 6725
= 6726 1
+ 6700 6722
+ 6703 6725
= 6729 6716
= 6725 1
* 4961 4834
* 4961 382
+ 6732 6733
* 4964 3697
* 4964 4201
+ 6735 6736
= 6737 1
+ 602 6733
+ 780 6736
= 6740 1665
= 6736 1
* 613 382
* 99 6743
* 785 4201
* 114 6745
= 6746 520
= 6745 1
* 197 5460
* 189 5463
= 6750 1
* 99 4198
* 114 4199
= 6753 520
refl 6752
law 6755
subst 6754 4198 614 4225 6756
* 4974 609
spec 4979 609 4980
* 226 609
* 342 818
= 6761 5481
refl 6760
law 6763
subst 6762 226 4974 4986 6764
= 1 6761
spec 4993 609 4994
subst 6766 6760 6749 6767 6764
subst 6751 6760 6758 6765 6768
subst 6751 6758 6752 6759 6769
subst 6751 6752 615 6757 6770
* 194 382
* 197 6772
* 186 4201
* 189 6774
= 6775 224
= 6774 1
* 99 204
* 114 203
= 6779 520
refl 6778
law 6781
subst 6780 204 609 4229 6782
* 5023 114
spec 5083 114 5084
* 332 114
* 208 197
= 6787 325
refl 6786
law 6789
subst 6788 332 5023 5076 6790
= 1 6787
spec 5095 114 5096
subst 6792 6786 6772 6793 6790
subst 6777 6786 6784 6791 6794
subst 6777 6784 6778 6785 6795
subst 6777 6778 5460 6783 6796
refl 6773
law 6798
subst 6776 6772 5460 6797 6799
spec 3970 382 3971
subst 6748 6773 6749 6800 6801
subst 6748 6749 615 6771 6802
refl 6744
law 6804
subst 6747 6743 615 6803 6805
* 4964 1
* 114 3968
= 6807 6808
spec 4609 613 4610
spec 6809 382 6810
subst 6742 6744 616 6806 6811
refl 6739
law 6813
subst 6741 6733 616 6812 6814
+ 1 6736
= 6737 6816
= 6735 1
* 1 600
* 99 6819
* 5 778
* 114 6821
= 6822 1
* 408 600
* 3751 1
* 5 520
= 6825 6826
spec 82 99 3797
spec 6827 600 6828
* 99 1
* 6830 600
* 3764 778
* 1 778
= 6832 6833
= 520 419
spec 63 99 310
spec 6835 1 6836
refl 6831
law 6838
subst 6834 6830 408 6837 6839
= 1 6832
* 3764 1
* 114 56
= 6842 6843
spec 4609 1 4610
spec 6844 600 6845
subst 6841 6831 6820 6846 6839
subst 6823 6831 6824 6840 6847
subst 6823 6824 602 6829 6848
* 613 4834
* 99 6850
* 785 3697
* 114 6852
= 6853 520
= 6852 1
* 197 4821
* 189 4824
= 6857 1
* 325 358
spec 3876 358 3877
* 494 358
* 230 771
= 6862 4716
refl 6861
law 6864
subst 6863 494 325 3883 6865
= 1 6862
spec 3781 358 3888
subst 6867 6861 6856 6868 6865
subst 6858 6861 6859 6866 6869
subst 6858 6859 6819 6860 6870
* 194 4834
* 197 6872
* 186 3697
* 189 6874
= 6875 224
= 6874 1
* 1 359
* 5 195
= 6879 56
spec 3916 188 3917
refl 6878
law 6882
subst 6880 359 358 6881 6883
* 441 188
spec 3944 188 3945
* 260 188
* 259 194
= 6888 441
refl 6887
law 6890
subst 6889 260 441 3951 6891
= 1 6888
spec 3958 188 3959
subst 6893 6887 6872 6894 6891
subst 6877 6887 6885 6892 6895
subst 6877 6885 6878 6886 6896
subst 6877 6878 4821 6884 6897
refl 6873
law 6899
subst 6876 6872 4821 6898 6900
spec 3970 4834 3971
subst 6855 6873 6856 6901 6902
subst 6855 6856 6819 6871 6903
refl 6851
law 6905
subst 6854 6850 6819 6904 6906
spec 6809 4834 6810
subst 6818 6851 6820 6907 6908
subst 6818 6820 602 6849 6909
refl 6734
law 6911
subst 6817 6732 602 6910 6912
subst 6738 6739 6701 6815 6913
+ 3697 1
* 4964 6915
+ 6735 6807
= 6916 6917
* 197 2725
* 6919 8
* 6919 5
* 6919 1
+ 6921 6922
= 6920 6923
all 6924
spec 71 4961 310
spec 6925 4834 6926
spec 6918 382 6927
subst 6731 6734 6701 6914 6928
refl 6728
law 6930
subst 6730 6722 6701 6929 6931
+ 1 6725
= 6726 6933
= 6724 1
* 4693 4834
* 4693 382
+ 6936 6937
* 4696 3697
* 4696 4201
+ 6939 6940
= 6941 1
+ 596 6937
+ 774 6940
= 6944 1256
= 6940 1
* 358 382
* 5 6947
* 771 4201
* 17 6949
= 6950 67
= 6949 1
* 188 5460
* 194 5463
= 6954 1
* 188 609
* 99 6956
* 194 818
* 114 6958
= 6959 520
= 6958 1
* 114 188
* 6962 194
* 613 1
* 197 260
= 6964 6965
spec 3782 188 3783
spec 6966 194 6967
* 331 194
* 207 186
= 6970 3914
spec 4616 114 4617
refl 6969
law 6973
subst 6971 331 6962 6972 6974
= 1 6970
* 207 1
* 194 494
= 6977 6978
spec 4626 114 4627
spec 6979 194 6980
subst 6976 6969 6956 6981 6974
subst 6961 6969 6963 6975 6982
subst 6961 6963 597 6968 6983
refl 6957
law 6985
subst 6960 6956 597 6984 6986
* 4594 609
spec 4608 609 4611
* 200 609
* 204 818
= 6991 5481
refl 6990
law 6993
subst 6992 200 4594 4618 6994
= 1 6991
spec 4625 609 4628
subst 6996 6990 6953 6997 6994
subst 6955 6990 6988 6995 6998
subst 6955 6988 6957 6989 6999
subst 6955 6957 598 6987 7000
* 188 6772
* 194 6774
= 7003 260
refl 7002
law 7005
subst 7004 6772 5460 6797 7006
* 771 1
* 194 256
= 7008 7009
spec 4626 194 4627
spec 7010 382 7011
subst 6952 7002 6953 7007 7012
subst 6952 6953 598 7001 7013
refl 6948
law 7015
subst 6951 6947 598 7014 7016
* 4696 1
* 17 7008
= 7018 7019
spec 3760 358 3761
spec 7020 382 7021
subst 6946 6948 607 7017 7022
refl 6943
law 7024
subst 6945 6937 607 7023 7025
+ 1 6940
= 6941 7027
= 6939 1
* 5 587
* 17 812
= 7031 1
* 61 586
spec 4054 586 4055
* 56 586
* 66 772
* 1 772
= 7036 7037
refl 7035
law 7039
subst 7038 56 61 4062 7040
= 1 7036
spec 81 586 4067
subst 7042 7035 7030 7043 7040
subst 7032 7035 7033 7041 7044
subst 7032 7033 596 7034 7045
* 358 4834
* 5 7047
* 771 3697
* 17 7049
= 7050 67
= 7049 1
* 188 6872
* 194 6874
= 7054 260
refl 7053
law 7056
subst 7055 6872 4821 6898 7057
spec 7010 4834 7011
subst 7052 7053 4828 7058 7059
subst 7052 4828 587 4854 7060
refl 7048
law 7062
subst 7051 7047 587 7061 7063
spec 7020 4834 7021
subst 7029 7048 7030 7064 7065
subst 7029 7030 596 7046 7066
refl 6938
law 7068
subst 7028 6936 596 7067 7069
subst 6942 6943 6700 7026 7070
* 4696 6915
+ 6939 7018
= 7072 7073
* 99 1259
* 7075 8
* 7075 5
* 7075 1
+ 7077 7078
= 7076 7079
all 7080
spec 71 4693 310
spec 7081 4834 7082
spec 7074 382 7083
subst 6935 6938 6700 7071 7084
refl 6723
law 7086
subst 6934 6721 6700 7085 7087
subst 6727 6728 6702 6932 7088
* 6696 1
+ 7018 6807
= 7090 7091
+ 7075 5
* 7093 1
+ 7078 56
= 7094 7095
all 7096
spec 77 4693 310
spec 7097 4961 7098
spec 7092 6694 7099
subst 6699 6723 6702 7089 7100
subst 6699 6702 6569 6720 7101
* 6693 677
* 6696 555
= 7104 7090
= 555 1
+ 4834 676
+ 3697 554
= 7108 6915
= 554 1
+ 382 0
add0 382
law 7112
+ 382 549
+ 4201 553
+ 4201 1
= 7115 7116
mul0 197
law 7118
refl 7114
law 7120
subst 7117 549 0 7119 7121
+ 1 553
= 554 7123
refl 676
law 7125
subst 7124 233 382 5483 7126
subst 7110 7114 7111 7122 7127
subst 7110 7111 382 7113 7128
refl 7107
law 7130
subst 7109 676 382 7129 7131
+ 1 554
= 555 7133
= 498 1
+ 0 4834
spec 3 4834 310
+ 0 231
+ 0 255
= 7139 2
refl 7138
law 7141
subst 7140 231 4834 4842 7142
+ 1 255
= 498 7144
refl 675
law 7146
subst 7145 447 0 4134 7147
subst 7135 7138 7136 7143 7148
subst 7135 7136 4834 7137 7149
refl 677
law 7151
subst 7134 675 4834 7150 7152
subst 7106 7107 6694 7132 7153
refl 7103
law 7155
subst 7105 677 6694 7154 7156
* 1 555
= 719 7158
= 557 1
+ 6693 0
add0 6693
law 7162
+ 6693 682
+ 6696 556
+ 6696 1
= 7165 7166
= 556 1
* 0 6694
spec 49 6694 310
= 556 48
refl 682
law 7172
subst 7171 677 6694 7154 7173
subst 7168 7169 0 7170 7174
refl 7164
law 7176
subst 7167 682 0 7175 7177
+ 1 556
= 557 7179
= 552 1
+ 4706 4974
* 194 7182
+ 4708 4976
* 186 7184
= 7185 1
* 194 4706
* 194 4974
+ 7187 7188
* 186 4708
* 186 4976
+ 7190 7191
= 7192 1
+ 4693 7188
+ 4696 7191
+ 4696 1
= 7195 7196
= 7191 1
* 99 207
* 114 324
= 7200 520
refl 7199
law 7202
subst 7201 207 613 4251 7203
* 5023 197
spec 5083 197 5084
* 332 197
* 208 189
= 7208 321
refl 7207
law 7210
subst 7209 332 5023 5076 7211
= 1 7208
spec 5095 197 5096
subst 7213 7207 7188 7214 7211
subst 7198 7207 7205 7212 7215
subst 7198 7205 7199 7206 7216
subst 7198 7199 4961 7204 7217
refl 7194
law 7219
subst 7197 7188 4961 7218 7220
+ 1 7191
= 7192 7222
= 7190 1
* 5 359
* 17 195
= 7226 67
refl 7225
law 7228
subst 7227 359 358 6881 7229
* 3697 188
spec 3909 188 3910
* 255 188
* 367 194
= 7234 441
refl 7233
law 7236
subst 7235 255 3697 3918 7237
= 1 7234
spec 3925 188 3932
subst 7239 7233 7187 7240 7237
subst 7224 7233 7231 7238 7241
subst 7224 7231 7225 7232 7242
subst 7224 7225 4693 7230 7243
refl 7189
law 7245
subst 7223 7187 4693 7244 7246
subst 7193 7194 6693 7221 7247
+ 4708 1
* 186 7249
+ 7190 256
= 7250 7251
* 403 8
* 403 1
+ 3926 7254
= 7253 7255
all 7256
spec 71 194 310
spec 7257 4706 7258
spec 7252 4974 7259
subst 7186 7189 6693 7248 7260
= 552 256
= 551 1
+ 4706 672
+ 4708 550
= 7265 7249
= 550 1
+ 4974 0
add0 4974
law 7269
+ 4974 568
+ 4976 549
+ 4976 1
= 7272 7273
mul0 114
law 7275
refl 7271
law 7277
subst 7274 568 0 7276 7278
+ 1 549
= 550 7280
refl 672
law 7282
subst 7281 226 4974 4986 7283
subst 7267 7271 7268 7279 7284
subst 7267 7268 4974 7270 7285
refl 7264
law 7287
subst 7266 672 4974 7286 7288
+ 1 550
= 551 7290
= 493 1
+ 4706 0
add0 4706
law 7294
+ 4706 48
+ 4708 447
= 7297 7249
refl 7296
law 7299
subst 7298 48 0 4090 7300
= 493 4094
refl 671
law 7303
subst 7302 223 4706 4718 7304
subst 7292 7296 7293 7301 7305
subst 7292 7293 4706 7295 7306
refl 673
law 7308
subst 7291 671 4706 7307 7309
subst 7263 7264 7182 7289 7310
refl 681
law 7312
subst 7262 673 7182 7311 7313
subst 7181 7183 6693 7261 7314
refl 683
law 7316
subst 7180 681 6693 7315 7317
subst 7160 7164 7161 7178 7318
subst 7160 7161 6693 7163 7319
refl 684
law 7321
subst 7159 683 6693 7320 7322
subst 6692 7103 6695 7157 7323
subst 6692 6695 6569 7102 7324
refl 6689
law 7326
subst 6691 684 6569 7325 7327
+ 1 719
= 720 7329
= 718 1
+ 4821 5460
* 7332 7182
+ 4824 5463
* 7334 7184
= 7335 1
+ 596 602
+ 7337 6567
+ 774 780
+ 7339 1
= 7340 6585
spec 3080 602 3081
spec 7341 6567 7342
* 4821 7182
* 5460 7182
+ 7344 7345
* 4824 7184
* 5463 7184
+ 7347 7348
= 7349 1
+ 7337 7345
+ 7339 7348
= 7352 7340
= 7348 1
* 5460 4706
* 5460 4974
+ 7355 7356
* 5463 4708
* 5463 4976
+ 7358 7359
= 7360 1
+ 607 7356
+ 783 7359
= 7363 2129
= 7359 1
* 609 4974
* 99 7366
* 818 4976
* 114 7368
= 7369 520
= 7368 1
* 114 4961
* 197 4964
= 7373 1
* 382 613
spec 5476 613 5477
* 233 613
* 198 785
= 7378 4984
refl 7377
law 7380
subst 7379 233 382 5483 7381
= 1 7378
spec 5490 613 5491
subst 7383 7377 7372 7384 7381
subst 7374 7377 7375 7382 7385
subst 7374 7375 615 7376 7386
* 114 7188
* 197 7191
= 7389 494
refl 7388
law 7391
subst 7390 7188 4961 7218 7392
spec 4278 4974 4279
subst 7371 7388 7372 7393 7394
subst 7371 7372 615 7387 7395
refl 7367
law 7397
subst 7370 7366 615 7396 7398
* 5463 1
* 114 4276
= 7400 7401
spec 4609 609 4610
spec 7402 4974 7403
subst 7365 7367 616 7399 7404
refl 7362
law 7406
subst 7364 7356 616 7405 7407
+ 1 7359
= 7360 7409
= 7358 1
* 5 597
* 99 7412
* 17 775
* 114 7414
= 7415 1
* 5 99
* 7417 597
* 17 114
* 7419 1
* 17 520
= 7420 7421
spec 3760 99 3761
spec 7422 597 7423
* 122 597
* 120 775
* 1 775
= 7426 7427
spec 6835 5 6836
refl 7425
law 7430
subst 7428 122 7417 7429 7431
= 1 7426
* 120 1
* 114 67
= 7434 7435
spec 4609 5 4610
spec 7436 597 7437
subst 7433 7425 7413 7438 7431
subst 7416 7425 7418 7432 7439
subst 7416 7418 607 7424 7440
* 609 4706
* 99 7442
* 818 4708
* 114 7444
= 7445 520
= 7444 1
* 114 4693
* 197 4696
= 7449 1
* 3751 358
spec 3756 358 3762
* 3764 358
* 234 771
= 7454 4716
refl 7453
law 7456
subst 7455 3764 3751 3771 7457
= 1 7454
spec 3778 358 3784
subst 7459 7453 7448 7460 7457
subst 7450 7453 7451 7458 7461
subst 7450 7451 7412 7452 7462
* 114 7187
* 197 7190
= 7465 494
refl 7464
law 7467
subst 7466 7187 4693 7244 7468
spec 4278 4706 4279
subst 7447 7464 7448 7469 7470
subst 7447 7448 7412 7463 7471
refl 7443
law 7473
subst 7446 7442 7412 7472 7474
spec 7402 4706 7403
subst 7411 7443 7413 7475 7476
subst 7411 7413 607 7441 7477
refl 7357
law 7479
subst 7410 7355 607 7478 7480
subst 7361 7362 6567 7408 7481
* 5463 7249
+ 7358 7400
= 7483 7484
* 197 3422
* 7486 8
* 7486 5
* 7486 1
+ 7488 7489
= 7487 7490
all 7491
spec 71 5460 310
spec 7492 4706 7493
spec 7485 4974 7494
subst 7354 7357 6567 7482 7495
refl 7351
law 7497
subst 7353 7345 6567 7496 7498
+ 1 7348
= 7349 7500
= 7347 1
* 4821 4706
* 4821 4974
+ 7503 7504
* 4824 4708
* 4824 4976
+ 7506 7507
= 7508 1
+ 596 7504
+ 774 7507
= 7511 1256
= 7507 1
* 358 4974
* 1 7514
* 771 4976
* 5 7516
= 7517 56
= 7516 1
* 188 4961
* 194 4964
= 7521 1
* 188 613
* 99 7523
* 194 785
* 114 7525
= 7526 520
= 7525 1
* 197 188
* 7529 194
* 189 194
* 7531 1
* 189 260
= 7532 7533
spec 3862 188 3863
spec 7534 194 7535
* 188 197
* 7537 194
* 194 189
* 7539 186
= 7540 3914
spec 4616 197 4617
refl 7538
law 7543
subst 7541 7537 7529 7542 7544
= 1 7540
* 7539 1
* 194 224
= 7547 7548
spec 4626 197 4627
spec 7549 194 7550
subst 7546 7538 7523 7551 7544
subst 7528 7538 7530 7545 7552
subst 7528 7530 600 7536 7553
refl 7524
law 7555
subst 7527 7523 600 7554 7556
* 4594 613
spec 4608 613 4611
* 200 613
* 204 785
= 7561 4984
refl 7560
law 7563
subst 7562 200 4594 4618 7564
= 1 7561
spec 4625 613 4628
subst 7566 7560 7520 7567 7564
subst 7522 7560 7558 7565 7568
subst 7522 7558 7524 7559 7569
subst 7522 7524 601 7557 7570
* 188 7188
* 194 7191
= 7573 260
refl 7572
law 7575
subst 7574 7188 4961 7218 7576
spec 7010 4974 7011
subst 7519 7572 7520 7577 7578
subst 7519 7520 601 7571 7579
refl 7515
law 7581
subst 7518 7514 601 7580 7582
* 4824 1
* 5 7008
= 7584 7585
spec 82 358 3797
spec 7586 4974 7587
subst 7513 7515 602 7583 7588
refl 7510
law 7590
subst 7512 7504 602 7589 7591
+ 1 7507
= 7508 7593
= 7506 1
* 358 4706
* 1 7596
* 771 4708
* 5 7598
= 7599 56
= 7598 1
* 188 7187
* 194 7190
= 7603 260
refl 7602
law 7605
subst 7604 7187 4693 7244 7606
spec 7010 4706 7011
subst 7601 7602 4700 7607 7608
subst 7601 4700 595 4730 7609
refl 7597
law 7611
subst 7600 7596 595 7610 7612
spec 7586 4706 7587
subst 7595 7597 596 7613 7614
refl 7505
law 7616
subst 7594 7503 596 7615 7617
subst 7509 7510 7337 7592 7618
* 4824 7249
+ 7506 7584
= 7620 7621
* 17 1259
* 7623 8
* 7623 5
* 7623 1
+ 7625 7626
= 7624 7627
all 7628
spec 71 4821 310
spec 7629 4706 7630
spec 7622 4974 7631
subst 7502 7505 7337 7619 7632
refl 7346
law 7634
subst 7501 7344 7337 7633 7635
subst 7350 7351 7338 7499 7636
* 7334 1
+ 7584 7400
= 7638 7639
+ 7623 5
* 7641 1
+ 7626 56
= 7642 7643
all 7644
spec 77 4821 310
spec 7645 5460 7646
spec 7640 7182 7647
subst 7336 7346 7338 7637 7648
subst 7336 7338 6569 7343 7649
* 7332 673
* 7334 551
= 7652 7638
refl 7651
law 7654
subst 7653 673 7182 7311 7655
* 1 551
= 718 7657
= 561 1
+ 0 7332
spec 3 7332 310
+ 0 678
+ 0 560
= 7663 2
= 560 1
* 194 6694
* 186 6697
= 7667 1
+ 6872 6772
+ 6874 6774
= 7670 1
+ 4821 6772
+ 4824 6774
+ 4824 1
= 7673 7674
refl 7672
law 7676
subst 7675 6772 5460 6797 7677
+ 1 6774
= 7670 7679
refl 7669
law 7681
subst 7680 6872 4821 6898 7682
subst 7671 7672 7332 7678 7683
* 186 6915
+ 6874 256
= 7685 7686
spec 7257 4834 7258
spec 7687 382 7688
subst 7668 7669 7332 7684 7689
= 560 256
refl 678
law 7692
subst 7691 677 6694 7154 7693
subst 7665 7666 7332 7690 7694
refl 7662
law 7696
subst 7664 678 7332 7695 7697
+ 1 560
= 561 7699
= 559 1
* 0 7182
spec 49 7182 310
= 559 48
refl 674
law 7705
subst 7704 673 7182 7311 7706
subst 7701 7702 0 7703 7707
refl 679
law 7709
subst 7700 674 0 7708 7710
subst 7659 7662 7660 7698 7711
subst 7659 7660 7332 7661 7712
refl 680
law 7714
subst 7658 679 7332 7713 7715
subst 7331 7651 7333 7656 7716
subst 7331 7333 6569 7650 7717
refl 685
law 7719
subst 7330 680 6569 7718 7720
subst 6566 6689 6570 7328 7721
subst 6566 6570 6099 6688 7722
refl 6563
law 7724
subst 6565 685 6099 7723 7725
+ 1 720
= 721 7727
= 717 1
+ 604 608
+ 599 7730
+ 594 7731
+ 590 7732
+ 582 7733
+ 7734 7734
+ 782 784
+ 777 7736
+ 770 7737
+ 767 7738
+ 763 7739
+ 7740 7740
= 7741 1
+ 7733 7734
+ 582 7743
+ 7739 7740
+ 763 7745
= 7746 843
= 7745 1
+ 582 6090
+ 590 7749
+ 767 843
+ 763 922
= 7751 7752
spec 933 582 934
spec 7753 6090 7754
+ 7732 7734
+ 590 7756
+ 7738 7740
+ 767 7758
= 7759 922
= 7758 1
+ 590 6088
+ 582 7762
+ 594 7763
+ 767 6106
+ 763 7765
+ 770 7766
= 7767 1
+ 594 7762
+ 582 7769
+ 770 7765
+ 763 7771
= 7772 843
+ 770 922
+ 767 1052
= 7774 7775
spec 1062 590 1063
spec 7776 6088 7777
refl 7770
law 7779
subst 7773 7769 6090 7778 7780
+ 770 843
+ 763 1052
= 7782 7783
spec 1062 582 1063
spec 7784 7762 7785
subst 7768 7770 7749 7781 7786
+ 7731 7734
+ 594 7788
+ 7737 7740
+ 770 7790
= 7791 1052
= 7790 1
+ 594 6086
+ 590 7794
+ 582 7795
+ 599 7796
+ 770 6104
+ 767 7798
+ 763 7799
+ 777 7800
= 7801 1
+ 599 7795
+ 582 7803
+ 777 7799
+ 763 7805
= 7806 843
= 7805 1
+ 599 7794
+ 590 7809
+ 777 7798
+ 767 7811
= 7812 922
+ 777 1052
+ 770 1461
= 7814 7815
spec 1471 594 1472
spec 7816 6086 7817
refl 7810
law 7819
subst 7813 7809 6088 7818 7820
+ 777 922
+ 767 1461
= 7822 7823
spec 1471 590 1472
spec 7824 7794 7825
subst 7808 7810 7762 7821 7826
refl 7804
law 7828
subst 7807 7803 7762 7827 7829
+ 777 843
+ 763 1461
= 7831 7832
spec 1471 582 1472
spec 7833 7795 7834
subst 7802 7804 7763 7830 7835
+ 7730 7734
+ 599 7837
+ 7736 7740
+ 777 7839
= 7840 1461
= 7839 1
+ 599 6084
+ 594 7843
+ 590 7844
+ 582 7845
+ 604 7846
+ 777 6102
+ 770 7848
+ 767 7849
+ 763 7850
+ 782 7851
= 7852 1
+ 604 7845
+ 582 7854
+ 782 7850
+ 763 7856
= 7857 843
= 7856 1
+ 604 7844
+ 590 7860
+ 782 7849
+ 767 7862
= 7863 922
= 7862 1
+ 604 7843
+ 594 7866
+ 782 7848
+ 770 7868
= 7869 1052
+ 782 1461
+ 777 1878
= 7871 7872
spec 1887 599 1888
spec 7873 6084 7874
refl 7867
law 7876
subst 7870 7866 6086 7875 7877
+ 782 1052
+ 770 1878
= 7879 7880
spec 1887 594 1888
spec 7881 7843 7882
subst 7865 7867 7794 7878 7883
refl 7861
law 7885
subst 7864 7860 7794 7884 7886
+ 782 922
+ 767 1878
= 7888 7889
spec 1887 590 1888
spec 7890 7844 7891
subst 7859 7861 7795 7887 7892
refl 7855
law 7894
subst 7858 7854 7795 7893 7895
+ 782 843
+ 763 1878
= 7897 7898
spec 1887 582 1888
spec 7899 7845 7900
subst 7853 7855 7796 7896 7901
+ 608 7734
+ 604 7903
+ 784 7740
+ 782 7905
= 7906 1878
= 7905 1
+ 608 7733
+ 582 7909
+ 784 7739
+ 763 7911
= 7912 843
= 7911 1
+ 608 7732
+ 590 7915
+ 784 7738
+ 767 7917
= 7918 922
= 7917 1
+ 608 7731
+ 594 7921
+ 784 7737
+ 770 7923
= 7924 1052
= 7923 1
+ 608 7730
+ 599 7927
+ 784 7736
+ 777 7929
= 7930 1461
+ 784 1878
+ 782 2421
= 7932 7933
spec 2429 604 2430
spec 7934 608 7935
refl 7928
law 7937
subst 7931 7927 6084 7936 7938
+ 784 1461
+ 777 2421
= 7940 7941
spec 2429 599 2430
spec 7942 7730 7943
subst 7926 7928 7843 7939 7944
refl 7922
law 7946
subst 7925 7921 7843 7945 7947
+ 784 1052
+ 770 2421
= 7949 7950
spec 2429 594 2430
spec 7951 7731 7952
subst 7920 7922 7844 7948 7953
refl 7916
law 7955
subst 7919 7915 7844 7954 7956
+ 784 922
+ 767 2421
= 7958 7959
spec 2429 590 2430
spec 7960 7732 7961
subst 7914 7916 7845 7957 7962
refl 7910
law 7964
subst 7913 7909 7845 7963 7965
+ 784 843
+ 763 2421
= 7967 7968
spec 2429 582 2430
spec 7969 7733 7970
subst 7908 7910 7846 7966 7971
refl 7904
law 7973
subst 7907 7903 7846 7972 7974
+ 7736 1
= 7976 7933
spec 3005 608 3006
spec 7977 7734 7978
subst 7842 7904 7847 7975 7979
subst 7842 7847 7796 7902 7980
refl 7838
law 7982
subst 7841 7837 7796 7981 7983
+ 7737 1
+ 777 7976
= 7985 7986
spec 3055 7730 3056
spec 7987 7734 7988
subst 7793 7838 7797 7984 7989
subst 7793 7797 7763 7836 7990
refl 7789
law 7992
subst 7792 7788 7763 7991 7993
+ 7738 1
+ 770 7985
= 7995 7996
spec 3105 7731 3106
spec 7997 7734 7998
subst 7761 7789 7764 7994 7999
subst 7761 7764 7749 7787 8000
refl 7757
law 8002
subst 7760 7756 7749 8001 8003
+ 7739 1
+ 767 7995
= 8005 8006
spec 3130 7732 3131
spec 8007 7734 8008
subst 7748 7757 7750 8004 8009
subst 7748 7750 6092 7755 8010
refl 7744
law 8012
subst 7747 7743 6092 8011 8013
+ 7740 1
+ 763 8005
= 8015 8016
spec 3155 7733 3156
spec 8017 7734 8018
subst 7742 7744 6093 8014 8019
+ 7734 669
+ 7740 716
= 8022 8015
= 716 1
* 1 613
* 5 609
+ 8026 4594
+ 8025 8027
* 5 613
+ 4640 8029
* 8028 8030
* 5 785
* 17 818
+ 8033 609
+ 8032 8034
* 5 818
* 17 785
+ 8036 8037
* 8035 8038
= 8039 1
+ 582 594
+ 590 7731
+ 8041 8042
+ 763 770
+ 767 7737
+ 8044 8045
= 8046 1
+ 594 8042
+ 582 8048
+ 770 8045
+ 763 8050
= 8051 843
spec 7776 7731 7777
refl 8049
law 8054
subst 8052 8048 7733 8053 8055
+ 8044 1
= 8057 7783
spec 3155 594 3156
spec 8058 8042 8059
subst 8047 8049 7734 8056 8060
* 8025 8030
* 8027 8030
+ 8062 8063
* 8032 8038
* 8034 8038
+ 8065 8066
= 8067 1
+ 8041 8063
+ 8044 8066
= 8070 8057
= 8066 1
+ 590 604
+ 599 608
+ 8073 8074
+ 767 782
+ 777 784
+ 8076 8077
= 8078 1
+ 604 8074
+ 590 8080
+ 782 8077
+ 767 8082
= 8083 922
spec 7873 608 7874
refl 8081
law 8086
subst 8084 8080 7731 8085 8087
+ 8076 1
= 8089 7889
spec 3130 604 3131
spec 8090 8074 8091
subst 8079 8081 8042 8088 8092
* 8026 8030
* 4594 8030
+ 8094 8095
* 8033 8038
* 609 8038
+ 8097 8098
= 8099 1
+ 8073 8095
+ 8076 8098
= 8102 8089
= 8098 1
* 4594 4640
* 4594 8029
+ 8105 8106
* 609 8036
* 609 8037
+ 8108 8109
= 8110 1
+ 599 8106
+ 777 8109
= 8113 1461
= 8109 1
* 5 600
* 99 8116
* 17 778
* 114 8118
= 8119 1
* 7417 600
spec 7422 600 7423
* 122 600
* 120 778
= 8124 6833
refl 8123
law 8126
subst 8125 122 7417 7429 8127
= 1 8124
spec 7436 600 7437
subst 8129 8123 8117 8130 8127
subst 8120 8123 8121 8128 8131
subst 8120 8121 608 8122 8132
* 188 8029
* 99 8134
* 194 8037
* 114 8136
= 8137 520
= 8136 1
* 5 7523
* 17 7525
= 8141 67
refl 8140
law 8143
subst 8142 7523 600 7554 8144
* 4706 613
spec 4711 613 4712
* 223 613
* 340 785
= 8149 4984
refl 8148
law 8151
subst 8150 223 4706 4718 8152
= 1 8149
spec 4725 613 4726
subst 8154 8148 8134 8155 8152
subst 8139 8148 8146 8153 8156
subst 8139 8146 8140 8147 8157
subst 8139 8140 8116 8145 8158
refl 8135
law 8160
subst 8138 8134 8116 8159 8161
spec 4608 8029 4611
subst 8115 8135 8117 8162 8163
subst 8115 8117 608 8133 8164
refl 8112
law 8166
subst 8114 8106 608 8165 8167
+ 1 8109
= 8110 8169
= 8108 1
* 1 597
* 99 8172
* 5 775
* 114 8174
= 8175 1
* 408 597
spec 6827 597 6828
* 6830 597
* 3764 775
= 8180 7427
refl 8179
law 8182
subst 8181 6830 408 6837 8183
= 1 8180
spec 6844 597 6845
subst 8185 8179 8173 8186 8183
subst 8176 8179 8177 8184 8187
subst 8176 8177 599 8178 8188
* 188 4640
* 99 8190
* 194 8036
* 114 8192
= 8193 520
= 8192 1
* 1 6956
* 5 6958
= 8197 56
refl 8196
law 8199
subst 8198 6956 597 6984 8200
* 4834 609
spec 4836 609 4837
* 231 609
* 255 818
= 8205 5481
refl 8204
law 8207
subst 8206 231 4834 4842 8208
= 1 8205
spec 4849 609 4850
subst 8210 8204 8190 8211 8208
subst 8195 8204 8202 8209 8212
subst 8195 8202 8196 8203 8213
subst 8195 8196 8172 8201 8214
refl 8191
law 8216
subst 8194 8190 8172 8215 8217
spec 4608 4640 4611
subst 8171 8191 8173 8218 8219
subst 8171 8173 599 8189 8220
refl 8107
law 8222
subst 8170 8105 599 8221 8223
subst 8111 8112 8074 8168 8224
+ 8036 1
* 609 8226
+ 8108 4606
= 8227 8228
* 818 8
* 818 5
+ 8231 4276
= 8230 8232
all 8233
spec 71 4594 310
spec 8234 4640 8235
spec 8229 8029 8236
subst 8104 8107 8074 8225 8237
refl 8101
law 8239
subst 8103 8095 8074 8238 8240
+ 1 8098
= 8099 8242
= 8097 1
* 8026 4640
* 8026 8029
+ 8245 8246
* 8033 8036
* 8033 8037
+ 8248 8249
= 8250 1
+ 590 8246
+ 767 8249
= 8253 922
= 8249 1
* 609 8029
* 5 8256
* 818 8037
* 17 8258
= 8259 67
= 8258 1
* 194 8029
* 114 8262
* 186 8037
* 197 8264
= 8265 494
= 8264 1
* 194 613
* 5 8268
* 186 785
* 17 8270
= 8271 67
= 8270 1
* 613 194
spec 3970 194 3971
* 207 194
* 324 186
= 8277 3914
refl 8276
law 8279
subst 8278 207 613 4251 8280
= 1 8277
* 324 1
* 186 224
= 8283 8284
spec 3930 197 3931
spec 8285 194 8286
subst 8282 8276 8268 8287 8280
subst 8273 8276 8274 8281 8288
subst 8273 8274 579 8275 8289
refl 8269
law 8291
subst 8272 8268 579 8290 8292
* 3697 613
spec 3909 613 3910
* 255 613
* 367 785
= 8297 4984
refl 8296
law 8299
subst 8298 255 3697 3918 8300
= 1 8297
spec 3925 613 3932
subst 8302 8296 8262 8303 8300
subst 8267 8296 8294 8301 8304
subst 8267 8294 8269 8295 8305
subst 8267 8269 3738 8293 8306
refl 8263
law 8308
subst 8266 8262 3738 8307 8309
spec 4278 8029 4279
subst 8261 8263 3745 8310 8311
subst 8261 3745 591 3788 8312
refl 8257
law 8314
subst 8260 8256 591 8313 8315
* 8033 1
* 17 4276
= 8317 8318
spec 3760 609 3761
spec 8319 8029 8320
subst 8255 8257 604 8316 8321
refl 8252
law 8323
subst 8254 8246 604 8322 8324
+ 1 8249
= 8250 8326
= 8248 1
* 5 577
* 17 808
= 8330 1
* 61 576
spec 4054 576 4055
* 56 576
* 66 765
* 1 765
= 8335 8336
refl 8334
law 8338
subst 8337 56 61 4062 8339
= 1 8335
spec 81 576 4067
subst 8341 8334 8329 8342 8339
subst 8331 8334 8332 8340 8343
subst 8331 8332 590 8333 8344
* 609 4640
* 5 8346
* 818 8036
* 17 8348
= 8349 67
= 8348 1
* 194 4640
* 114 8352
* 186 8036
* 197 8354
= 8355 494
= 8354 1
* 1 4601
* 186 818
* 5 8359
= 8360 56
= 8359 1
* 609 194
spec 4278 194 4279
* 203 186
= 8365 3914
refl 4614
law 8367
subst 8366 204 609 4229 8368
= 1 8365
* 203 1
* 186 494
= 8371 8372
spec 3930 114 3931
spec 8373 194 8374
subst 8370 4614 4601 8375 8368
subst 8362 4614 8363 8369 8376
subst 8362 8363 575 8364 8377
refl 8358
law 8379
subst 8361 4601 575 8378 8380
* 441 609
spec 3944 609 3945
* 260 609
* 259 818
= 8385 5481
refl 8384
law 8387
subst 8386 260 441 3951 8388
= 1 8385
spec 3958 609 3959
subst 8390 8384 8352 8391 8388
subst 8357 8384 8382 8389 8392
subst 8357 8382 8358 8383 8393
subst 8357 8358 5712 8381 8394
refl 8353
law 8396
subst 8356 8352 5712 8395 8397
spec 4278 4640 4279
subst 8351 8353 5719 8398 8399
subst 8351 5719 577 5737 8400
refl 8347
law 8402
subst 8350 8346 577 8401 8403
spec 8319 4640 8320
subst 8328 8347 8329 8404 8405
subst 8328 8329 590 8345 8406
refl 8247
law 8408
subst 8327 8245 590 8407 8409
subst 8251 8252 8073 8325 8410
* 8033 8226
+ 8248 8317
= 8412 8413
* 99 3422
* 8415 8
* 8415 5
* 8415 1
+ 8417 8418
= 8416 8419
all 8420
spec 71 8026 310
spec 8421 4640 8422
spec 8414 8029 8423
subst 8244 8247 8073 8411 8424
refl 8096
law 8426
subst 8243 8094 8073 8425 8427
subst 8100 8101 8075 8241 8428
* 8034 1
+ 8317 4606
= 8430 8431
+ 8415 5
* 8433 1
+ 8418 56
= 8434 8435
all 8436
spec 77 8026 310
spec 8437 4594 8438
spec 8432 8030 8439
subst 8072 8096 8075 8429 8440
subst 8072 8075 8042 8093 8441
refl 8069
law 8443
subst 8071 8063 8042 8442 8444
+ 1 8066
= 8067 8446
= 8065 1
* 8025 4640
* 8025 8029
+ 8449 8450
* 8032 8036
* 8032 8037
+ 8452 8453
= 8454 1
+ 582 8450
+ 763 8453
= 8457 843
= 8453 1
* 613 8029
* 1 8460
* 785 8037
* 5 8462
= 8463 56
= 8462 1
* 197 8262
* 189 8264
= 8467 224
refl 8466
law 8469
subst 8468 8262 3738 8307 8470
spec 3970 8029 3971
subst 8465 8466 5129 8471 8472
subst 8465 5129 593 5147 8473
refl 8461
law 8475
subst 8464 8460 593 8474 8476
* 8032 1
* 5 3968
= 8478 8479
spec 82 613 3797
spec 8480 8029 8481
subst 8459 8461 594 8477 8482
refl 8456
law 8484
subst 8458 8450 594 8483 8485
+ 1 8453
= 8454 8487
= 8452 1
* 613 4640
* 1 8490
* 785 8036
* 5 8492
= 8493 56
= 8492 1
* 197 5712
* 189 5715
= 8497 1
* 197 575
* 1 8499
* 189 764
* 5 8501
= 8502 56
= 8501 1
* 4201 376
spec 4206 376 4207
* 198 376
* 4210 759
= 8508 3847
refl 8507
law 8510
subst 8509 198 4201 4213 8511
= 1 8508
spec 4220 376 4221
subst 8513 8507 8499 8514 8511
subst 8504 8507 8505 8512 8515
subst 8504 8505 580 8506 8516
refl 8500
law 8518
subst 8503 8499 580 8517 8519
* 325 575
spec 3876 575 3877
* 494 575
* 230 764
= 8524 5601
refl 8523
law 8526
subst 8525 494 325 3883 8527
= 1 8524
spec 3781 575 3888
subst 8529 8523 8496 8530 8527
subst 8498 8523 8521 8528 8531
subst 8498 8521 8500 8522 8532
subst 8498 8500 581 8520 8533
* 197 8352
* 189 8354
= 8536 224
refl 8535
law 8538
subst 8537 8352 5712 8395 8539
spec 3970 4640 3971
subst 8495 8535 8496 8540 8541
subst 8495 8496 581 8534 8542
refl 8491
law 8544
subst 8494 8490 581 8543 8545
spec 8480 4640 8481
subst 8489 8491 582 8546 8547
refl 8451
law 8549
subst 8488 8449 582 8548 8550
subst 8455 8456 8041 8486 8551
* 8032 8226
+ 8452 8478
= 8553 8554
* 17 2725
* 8556 8
* 8556 5
* 8556 1
+ 8558 8559
= 8557 8560
all 8561
spec 71 8025 310
spec 8562 4640 8563
spec 8555 8029 8564
subst 8448 8451 8041 8552 8565
refl 8064
law 8567
subst 8447 8062 8041 8566 8568
subst 8068 8069 8043 8445 8569
* 8035 1
+ 8478 8430
= 8571 8572
+ 8556 5
* 8574 1
+ 8559 56
= 8575 8576
all 8577
spec 77 8025 310
spec 8578 8027 8579
spec 8573 8030 8580
subst 8040 8064 8043 8570 8581
subst 8040 8043 7734 8061 8582
* 8028 662
* 8035 546
= 8585 8571
= 546 1
+ 0 8030
spec 3 8030 310
+ 0 661
+ 0 423
= 8591 2
= 423 1
+ 8029 4640
+ 8037 1
+ 1 8037
= 8595 8596
spec 15 8029 310
spec 8597 4640 8598
+ 8029 660
+ 8037 422
= 8601 8595
= 422 1
= 8231 1
* 114 441
* 197 3941
= 8606 1
* 419 194
spec 3796 194 3798
* 520 194
* 3801 186
= 8611 3914
refl 8610
law 8613
subst 8612 520 419 3805 8614
= 1 8611
spec 3812 194 3813
subst 8616 8610 8605 8617 8614
subst 8607 8610 8608 8615 8618
subst 8607 8608 4640 8609 8619
* 197 259
= 8621 494
refl 4607
law 8623
subst 8622 260 441 3951 8624
spec 4278 1 4279
subst 8604 4607 8605 8625 8626
subst 8604 8605 4640 8620 8627
= 422 61
refl 660
law 8630
subst 8629 659 609 4299 8631
subst 8603 4606 4640 8628 8632
refl 8600
law 8634
subst 8602 660 4640 8633 8635
+ 1 422
= 423 8637
= 421 1
* 613 5
* 785 17
= 8641 1
* 197 3697
* 189 3702
= 8644 1
* 3793 194
spec 3842 194 3843
* 3801 194
* 201 186
= 8649 3914
refl 8648
law 8651
subst 8650 3801 3793 3851 8652
= 1 8649
spec 3858 194 3864
subst 8654 8648 8643 8655 8652
subst 8645 8648 8646 8653 8656
subst 8645 8646 8029 8647 8657
* 197 255
* 189 367
= 8660 224
refl 8659
law 8662
subst 8661 255 3697 3918 8663
spec 3970 5 3971
subst 8642 8659 8643 8664 8665
subst 8642 8643 8029 8658 8666
= 421 370
refl 658
law 8669
subst 8668 657 613 4256 8670
subst 8639 8640 8029 8667 8671
refl 661
law 8673
subst 8638 658 8029 8672 8674
subst 8593 8600 8594 8636 8675
subst 8593 8594 8030 8599 8676
refl 8590
law 8678
subst 8592 661 8030 8677 8679
+ 1 423
= 546 8681
= 545 1
= 545 4322
refl 656
law 8685
subst 8684 654 0 4167 8686
subst 8683 4314 4154 4321 8687
subst 8683 4154 0 4156 8688
refl 662
law 8690
subst 8682 656 0 8689 8691
subst 8587 8590 8588 8680 8692
subst 8587 8588 8030 8589 8693
refl 8584
law 8695
subst 8586 662 8030 8694 8696
* 1 546
= 716 8698
= 543 1
+ 8025 8026
+ 4594 8701
+ 8032 8033
+ 609 8703
= 8704 1
+ 4594 8026
+ 8025 8706
+ 609 8033
+ 8032 8708
+ 8032 1
= 8709 8710
+ 609 1
+ 1 609
= 8712 8713
spec 15 4594 310
spec 8714 8026 8715
refl 8707
law 8717
subst 8711 8706 8027 8716 8718
+ 609 8710
+ 8032 8712
= 8720 8721
+ 818 8
+ 818 1
+ 5 8724
= 8723 8725
all 8726
spec 34 4594 310
spec 8727 8025 8728
spec 8722 8026 8729
subst 8705 8707 8028 8719 8730
+ 4594 666
+ 609 416
= 8733 8712
= 416 1
+ 8026 8025
+ 8033 1
+ 1 8033
= 8737 8738
spec 15 8026 310
spec 8739 8025 8740
+ 8026 665
+ 8033 415
= 8743 8737
= 415 1
* 785 5
= 8746 1
* 197 441
* 189 3941
= 8749 1
* 325 194
spec 3876 194 3877
* 494 194
* 230 186
= 8754 3914
refl 8753
law 8756
subst 8755 494 325 3883 8757
= 1 8754
spec 3781 194 3888
subst 8759 8753 8748 8760 8757
subst 8750 8753 8751 8758 8761
subst 8750 8751 8025 8752 8762
* 189 259
= 8764 224
refl 6965
law 8766
subst 8765 260 441 3951 8767
spec 3970 1 3971
subst 8747 6965 8748 8768 8769
subst 8747 8748 8025 8763 8770
= 415 61
refl 665
law 8773
subst 8772 657 613 4256 8774
subst 8745 6964 8025 8771 8775
refl 8742
law 8777
subst 8744 665 8025 8776 8778
+ 1 415
= 416 8780
= 412 1
* 609 5
* 818 17
= 8784 1
* 114 3697
* 197 3702
= 8787 1
* 3751 194
spec 3756 194 3762
* 3764 194
* 234 186
= 8792 3914
refl 8791
law 8794
subst 8793 3764 3751 3771 8795
= 1 8792
spec 3778 194 3784
subst 8797 8791 8786 8798 8795
subst 8788 8791 8789 8796 8799
subst 8788 8789 8026 8790 8800
* 114 255
* 197 367
= 8803 494
refl 8802
law 8805
subst 8804 255 3697 3918 8806
spec 4278 5 4279
subst 8785 8802 8786 8807 8808
subst 8785 8786 8026 8801 8809
= 412 370
refl 664
law 8812
subst 8811 659 609 4299 8813
subst 8782 8783 8026 8810 8814
refl 666
law 8816
subst 8781 664 8026 8815 8817
subst 8735 8742 8736 8779 8818
subst 8735 8736 8701 8741 8819
refl 8732
law 8821
subst 8734 666 8701 8820 8822
+ 1 416
= 543 8824
= 542 1
+ 4594 0
add0 4594
law 8828
+ 4594 517
+ 609 517
= 8831 8712
refl 8830
law 8833
subst 8832 517 0 5945 8834
+ 1 517
= 542 8836
refl 663
law 8838
subst 8837 200 4594 4618 8839
subst 8826 8830 8827 8835 8840
subst 8826 8827 4594 8829 8841
refl 667
law 8843
subst 8825 663 4594 8842 8844
subst 8700 8732 8702 8823 8845
subst 8700 8702 8028 8731 8846
refl 669
law 8848
subst 8699 667 8028 8847 8849
subst 8024 8584 8031 8697 8850
subst 8024 8031 7734 8583 8851
refl 8021
law 8853
subst 8023 669 7734 8852 8854
+ 1 716
= 717 8856
= 715 1
* 8030 8028
* 8038 8035
= 8860 1
+ 590 599
+ 582 8862
+ 594 7730
+ 8863 8864
+ 767 777
+ 763 8866
+ 770 7736
+ 8867 8868
= 8869 1
+ 8862 8864
+ 582 8871
+ 8866 8868
+ 763 8873
= 8874 843
= 8873 1
+ 599 8864
+ 590 8877
+ 777 8868
+ 767 8879
= 8880 922
spec 7816 7730 7817
refl 8878
law 8883
subst 8881 8877 7732 8882 8884
+ 8866 1
= 8886 7823
spec 3130 599 3131
spec 8887 8864 8888
subst 8876 8878 7733 8885 8889
refl 8872
law 8891
subst 8875 8871 7733 8890 8892
+ 8867 1
+ 763 8886
= 8894 8895
spec 3155 8862 3156
spec 8896 8864 8897
subst 8870 8872 7734 8893 8898
* 4640 8028
* 8029 8028
+ 8900 8901
* 8036 8035
* 8037 8035
+ 8903 8904
= 8905 1
+ 8863 8901
+ 8867 8904
= 8908 8894
= 8904 1
* 8029 8025
* 8029 8027
+ 8911 8912
* 8037 8032
* 8037 8034
+ 8914 8915
= 8916 1
+ 594 8912
+ 770 8915
= 8919 1052
= 8915 1
* 8029 8026
* 8029 4594
+ 8922 8923
* 8037 8033
* 8037 609
+ 8925 8926
= 8927 1
+ 604 8923
+ 782 8926
= 8930 1878
= 8926 1
* 613 4594
* 5 8933
* 785 609
* 17 8935
= 8936 67
= 8935 1
* 99 358
* 197 8939
* 114 771
* 189 8941
= 8942 1
* 4974 358
spec 4979 358 4980
* 226 358
* 342 771
= 8947 4716
refl 8946
law 8949
subst 8948 226 4974 4986 8950
= 1 8947
spec 4993 358 4994
subst 8952 8946 8940 8953 8950
subst 8943 8946 8944 8951 8954
subst 8943 8944 601 8945 8955
* 194 4594
* 197 8957
* 186 609
* 189 8959
= 8960 224
= 8959 1
* 99 359
* 114 195
= 8964 520
refl 8963
law 8966
subst 8965 359 358 6881 8967
* 5023 188
spec 5083 188 5084
* 332 188
* 208 194
= 8972 441
refl 8971
law 8974
subst 8973 332 5023 5076 8975
= 1 8972
spec 5095 188 5096
subst 8977 8971 8957 8978 8975
subst 8962 8971 8969 8976 8979
subst 8962 8969 8963 8970 8980
subst 8962 8963 8939 8968 8981
refl 8958
law 8983
subst 8961 8957 8939 8982 8984
spec 3970 4594 3971
subst 8938 8958 8940 8985 8986
subst 8938 8940 601 8956 8987
refl 8934
law 8989
subst 8937 8933 601 8988 8990
* 8037 1
* 17 3968
= 8992 8993
spec 3760 613 3761
spec 8994 4594 8995
subst 8932 8934 608 8991 8996
refl 8929
law 8998
subst 8931 8923 608 8997 8999
+ 1 8926
= 8927 9001
= 8925 1
* 613 8026
* 5 9004
* 785 8033
* 17 9006
= 9007 67
= 9006 1
* 197 5584
* 189 5587
= 9011 1
* 5 8499
* 17 8501
= 9014 67
refl 9013
law 9016
subst 9015 8499 580 8517 9017
* 3793 575
spec 3842 575 3843
* 3801 575
* 201 764
= 9022 5601
refl 9021
law 9024
subst 9023 3801 3793 3851 9025
= 1 9022
spec 3858 575 3864
subst 9027 9021 9010 9028 9025
subst 9012 9021 9019 9026 9029
subst 9012 9019 9013 9020 9030
subst 9012 9013 591 9018 9031
* 194 8026
* 197 9033
* 186 8033
* 189 9035
= 9036 224
= 9035 1
* 5 4601
* 17 8359
= 9040 67
refl 9039
law 9042
subst 9041 4601 575 8378 9043
* 3697 609
spec 3909 609 3910
* 255 609
* 367 818
= 9048 5481
refl 9047
law 9050
subst 9049 255 3697 3918 9051
= 1 9048
spec 3925 609 3932
subst 9053 9047 9033 9054 9051
subst 9038 9047 9045 9052 9055
subst 9038 9045 9039 9046 9056
subst 9038 9039 5584 9044 9057
refl 9034
law 9059
subst 9037 9033 5584 9058 9060
spec 3970 8026 3971
subst 9009 9034 9010 9061 9062
subst 9009 9010 591 9032 9063
refl 9005
law 9065
subst 9008 9004 591 9064 9066
spec 8994 8026 8995
subst 9003 9005 604 9067 9068
refl 8924
law 9070
subst 9002 8922 604 9069 9071
subst 8928 8929 7730 9000 9072
* 8037 8737
+ 8925 8992
= 9074 9075
* 99 2725
* 9077 8
* 9077 5
* 9077 1
+ 9079 9080
= 9078 9081
all 9082
spec 71 8029 310
spec 9083 8026 9084
spec 9076 4594 9085
subst 8921 8924 7730 9073 9086
refl 8918
law 9088
subst 8920 8912 7730 9087 9089
+ 1 8915
= 8916 9091
= 8914 1
* 5 584
* 17 810
= 9095 1
* 61 583
spec 4054 583 4055
* 56 583
* 66 768
* 1 768
= 9100 9101
refl 9099
law 9103
subst 9102 56 61 4062 9104
= 1 9100
spec 81 583 4067
subst 9106 9099 9094 9107 9104
subst 9096 9099 9097 9105 9108
subst 9096 9097 594 9098 9109
* 613 8025
* 5 9111
* 785 8032
* 17 9113
= 9114 67
= 9113 1
* 194 8025
* 197 9117
* 186 8032
* 189 9119
= 9120 224
= 9119 1
* 1 8268
* 5 8270
= 9124 56
refl 9123
law 9126
subst 9125 8268 579 8290 9127
* 441 613
spec 3944 613 3945
* 260 613
* 259 785
= 9132 4984
refl 9131
law 9134
subst 9133 260 441 3951 9135
= 1 9132
spec 3958 613 3959
subst 9137 9131 9117 9138 9135
subst 9122 9131 9129 9136 9139
subst 9122 9129 9123 9130 9140
subst 9122 9123 5257 9128 9141
refl 9118
law 9143
subst 9121 9117 5257 9142 9144
spec 3970 8025 3971
subst 9116 9118 5264 9145 9146
subst 9116 5264 584 5282 9147
refl 9112
law 9149
subst 9115 9111 584 9148 9150
spec 8994 8025 8995
subst 9093 9112 9094 9151 9152
subst 9093 9094 594 9110 9153
refl 8913
law 9155
subst 9092 8911 594 9154 9156
subst 8917 8918 8864 9090 9157
* 8037 8710
+ 8914 8992
= 9159 9160
spec 9083 8025 9084
spec 9161 8027 9162
subst 8910 8913 8864 9158 9163
refl 8907
law 9165
subst 8909 8901 8864 9164 9166
+ 1 8904
= 8905 9168
= 8903 1
* 4640 8025
* 4640 8027
+ 9171 9172
* 8036 8032
* 8036 8034
+ 9174 9175
= 9176 1
+ 582 9172
+ 763 9175
= 9179 843
= 9175 1
* 4640 8026
* 4640 4594
+ 9182 9183
* 8036 8033
* 8036 609
+ 9185 9186
= 9187 1
+ 590 9183
+ 767 9186
= 9190 922
= 9186 1
* 609 4594
* 1 9193
* 818 609
* 5 9195
= 9196 56
= 9195 1
* 114 8939
* 197 8941
= 9200 1
* 382 358
spec 5476 358 5477
* 233 358
* 198 771
= 9205 4716
refl 9204
law 9207
subst 9206 233 382 5483 9208
= 1 9205
spec 5490 358 5491
subst 9210 9204 9199 9211 9208
subst 9201 9204 9202 9209 9212
subst 9201 9202 598 9203 9213
* 114 8957
* 197 8959
= 9216 494
refl 9215
law 9218
subst 9217 8957 8939 8982 9219
spec 4278 4594 4279
subst 9198 9215 9199 9220 9221
subst 9198 9199 598 9214 9222
refl 9194
law 9224
subst 9197 9193 598 9223 9225
* 8036 1
* 5 4276
= 9227 9228
spec 82 609 3797
spec 9229 4594 9230
subst 9192 9194 599 9226 9231
refl 9189
law 9233
subst 9191 9183 599 9232 9234
+ 1 9186
= 9187 9236
= 9185 1
* 609 8026
* 1 9239
* 818 8033
* 5 9241
= 9242 56
= 9241 1
* 114 9033
* 197 9035
= 9246 494
refl 9245
law 9248
subst 9247 9033 5584 9058 9249
spec 4278 8026 4279
subst 9244 9245 5591 9250 9251
subst 9244 5591 589 5610 9252
refl 9240
law 9254
subst 9243 9239 589 9253 9255
spec 9229 8026 9230
subst 9238 9240 590 9256 9257
refl 9184
law 9259
subst 9237 9182 590 9258 9260
subst 9188 9189 8862 9235 9261
* 8036 8737
+ 9185 9227
= 9263 9264
* 17 3422
* 9266 8
* 9266 5
* 9266 1
+ 9268 9269
= 9267 9270
all 9271
spec 71 4640 310
spec 9272 8026 9273
spec 9265 4594 9274
subst 9181 9184 8862 9262 9275
refl 9178
law 9277
subst 9180 9172 8862 9276 9278
+ 1 9175
= 9176 9280
= 9174 1
* 609 8025
* 1 9283
* 818 8032
* 5 9285
= 9286 56
= 9285 1
* 114 5257
* 197 5260
= 9290 1
* 419 579
spec 3796 579 3798
* 520 579
* 3801 760
= 9295 3767
refl 9294
law 9297
subst 9296 520 419 3805 9298
= 1 9295
spec 3812 579 3813
subst 9300 9294 9289 9301 9298
subst 9291 9294 9292 9299 9302
subst 9291 9292 581 9293 9303
* 114 9117
* 197 9119
= 9306 494
refl 9305
law 9308
subst 9307 9117 5257 9142 9309
spec 4278 8025 4279
subst 9288 9305 9289 9310 9311
subst 9288 9289 581 9304 9312
refl 9284
law 9314
subst 9287 9283 581 9313 9315
spec 9229 8025 9230
subst 9282 9284 582 9316 9317
refl 9173
law 9319
subst 9281 9171 582 9318 9320
subst 9177 9178 8863 9279 9321
* 8036 8710
+ 9174 9227
= 9323 9324
spec 9272 8025 9273
spec 9325 8027 9326
subst 9170 9173 8863 9322 9327
refl 8902
law 9329
subst 9169 8900 8863 9328 9330
subst 8906 8907 8865 9167 9331
* 8038 1
+ 9227 8992
= 9333 9334
+ 9266 5
* 9336 1
+ 9269 56
= 9337 9338
all 9339
spec 77 4640 310
spec 9340 8029 9341
spec 9335 8028 9342
subst 8861 8902 8865 9332 9343
subst 8861 8865 7734 8899 9344
* 8030 667
* 8038 543
= 9347 9333
refl 9346
law 9349
subst 9348 667 8028 8847 9350
* 1 543
= 715 9352
refl 668
law 9354
subst 9353 662 8030 8694 9355
subst 8858 9346 8859 9351 9356
subst 8858 8859 7734 9345 9357
refl 670
law 9359
subst 8857 668 7734 9358 9360
subst 7729 8021 7735 8855 9361
subst 7729 7735 6093 8020 9362
refl 686
law 9364
subst 7728 670 6093 9363 9365
subst 6082 6563 6100 7726 9366
subst 6082 6100 746 6562 9367
refl 714
law 9369
subst 6081 686 746 9368 9370
subst 727 3171 758 6079 9371
subst 727 758 653 3170 9372
subst 726 714 653 9373 9370
+ 608 747
+ 608 9375
+ 607 9376
+ 607 9377
+ 606 9378
+ 605 9379
+ 603 9380
+ 602 9381
+ 602 9382
+ 599 9383
+ 599 9384
+ 592 9385
+ 592 9386
+ 592 9387
+ 592 9388
+ 588 9389
+ 585 9390
+ 578 9391
+ 604 728
+ 604 9393
+ 596 9394
+ 596 9395
+ 594 9396
+ 594 9397
+ 590 9398
+ 590 9399
+ 582 9400
+ 582 9401
+ 9392 9402
+ 784 826
+ 784 9404
+ 783 9405
+ 783 9406
+ 817 9407
+ 816 9408
+ 815 9409
+ 780 9410
+ 780 9411
+ 777 9412
+ 777 9413
+ 814 9414
+ 814 9415
+ 814 9416
+ 814 9417
+ 813 9418
+ 811 9419
+ 809 9420
+ 782 789
+ 782 9422
+ 774 9423
+ 774 9424
+ 770 9425
+ 770 9426
+ 767 9427
+ 767 9428
+ 763 9429
+ 763 9430
+ 9421 9431
= 9432 1
+ 9391 9402
+ 578 9434
+ 9420 9431
+ 809 9436
= 9437 841
= 9436 1
+ 582 649
+ 582 9440
+ 585 9441
+ 767 902
+ 813 9443
+ 763 9444
+ 763 9445
+ 811 9446
= 9447 1
+ 585 9440
+ 582 9449
+ 811 9445
+ 763 9451
= 9452 843
+ 811 843
+ 763 918
= 9454 9455
+ 3665 1
+ 5 9457
= 3668 9458
all 9459
spec 34 585 310
spec 9460 582 9461
spec 9456 649 9462
refl 9450
law 9464
subst 9453 9449 651 9463 9465
spec 9456 9440 9462
subst 9448 9450 652 9466 9467
+ 9390 9402
+ 585 9469
+ 9419 9431
+ 811 9471
= 9472 918
= 9471 1
+ 582 648
+ 582 9475
+ 588 9476
+ 763 9443
+ 763 9478
+ 813 9479
= 9480 1
+ 588 9475
+ 582 9482
+ 813 9478
+ 763 9484
= 9485 843
+ 813 843
+ 763 920
= 9487 9488
+ 3648 1
+ 5 9490
= 3651 9491
all 9492
spec 34 588 310
spec 9493 582 9494
spec 9489 648 9495
refl 9483
law 9497
subst 9486 9482 9440 9496 9498
spec 9489 9475 9495
subst 9481 9483 9441 9499 9500
+ 9389 9402
+ 588 9502
+ 9418 9431
+ 813 9504
= 9505 920
= 9504 1
+ 590 645
+ 590 9508
+ 582 9509
+ 582 9510
+ 592 9511
+ 767 900
+ 767 9513
+ 763 9514
+ 763 9515
+ 814 9516
= 9517 1
+ 592 9510
+ 582 9519
+ 814 9515
+ 763 9521
= 9522 843
= 9521 1
+ 592 9509
+ 582 9525
+ 814 9514
+ 763 9527
= 9528 843
= 9527 1
+ 592 9508
+ 590 9531
+ 814 9513
+ 767 9533
= 9534 922
+ 814 922
+ 767 1037
= 9536 9537
+ 3711 1
+ 5 9539
= 3714 9540
all 9541
spec 34 592 310
spec 9542 590 9543
spec 9538 645 9544
refl 9532
law 9546
subst 9535 9531 647 9545 9547
spec 9538 9508 9544
subst 9530 9532 648 9548 9549
refl 9526
law 9551
subst 9529 9525 648 9550 9552
+ 814 843
+ 763 1037
= 9554 9555
spec 9542 582 9543
spec 9556 9509 9557
subst 9524 9526 9475 9553 9558
refl 9520
law 9560
subst 9523 9519 9475 9559 9561
spec 9556 9510 9557
subst 9518 9520 9476 9562 9563
+ 9388 9402
+ 592 9565
+ 9417 9431
+ 814 9567
= 9568 1037
= 9567 1
+ 590 644
+ 590 9571
+ 582 9572
+ 582 9573
+ 592 9574
+ 767 899
+ 767 9576
+ 763 9577
+ 763 9578
+ 814 9579
= 9580 1
+ 592 9573
+ 582 9582
+ 814 9578
+ 763 9584
= 9585 843
= 9584 1
+ 592 9572
+ 582 9588
+ 814 9577
+ 763 9590
= 9591 843
= 9590 1
+ 592 9571
+ 590 9594
+ 814 9576
+ 767 9596
= 9597 922
spec 9538 644 9544
refl 9595
law 9600
subst 9598 9594 9508 9599 9601
spec 9538 9571 9544
subst 9593 9595 9509 9602 9603
refl 9589
law 9605
subst 9592 9588 9509 9604 9606
spec 9556 9572 9557
subst 9587 9589 9510 9607 9608
refl 9583
law 9610
subst 9586 9582 9510 9609 9611
spec 9556 9573 9557
subst 9581 9583 9511 9612 9613
+ 9387 9402
+ 592 9615
+ 9416 9431
+ 814 9617
= 9618 1037
= 9617 1
+ 590 643
+ 590 9621
+ 582 9622
+ 582 9623
+ 592 9624
+ 767 898
+ 767 9626
+ 763 9627
+ 763 9628
+ 814 9629
= 9630 1
+ 592 9623
+ 582 9632
+ 814 9628
+ 763 9634
= 9635 843
= 9634 1
+ 592 9622
+ 582 9638
+ 814 9627
+ 763 9640
= 9641 843
= 9640 1
+ 592 9621
+ 590 9644
+ 814 9626
+ 767 9646
= 9647 922
spec 9538 643 9544
refl 9645
law 9650
subst 9648 9644 9571 9649 9651
spec 9538 9621 9544
subst 9643 9645 9572 9652 9653
refl 9639
law 9655
subst 9642 9638 9572 9654 9656
spec 9556 9622 9557
subst 9637 9639 9573 9657 9658
refl 9633
law 9660
subst 9636 9632 9573 9659 9661
spec 9556 9623 9557
subst 9631 9633 9574 9662 9663
+ 9386 9402
+ 592 9665
+ 9415 9431
+ 814 9667
= 9668 1037
= 9667 1
+ 590 642
+ 590 9671
+ 582 9672
+ 582 9673
+ 592 9674
+ 767 897
+ 767 9676
+ 763 9677
+ 763 9678
+ 814 9679
= 9680 1
+ 592 9673
+ 582 9682
+ 814 9678
+ 763 9684
= 9685 843
= 9684 1
+ 592 9672
+ 582 9688
+ 814 9677
+ 763 9690
= 9691 843
= 9690 1
+ 592 9671
+ 590 9694
+ 814 9676
+ 767 9696
= 9697 922
spec 9538 642 9544
refl 9695
law 9700
subst 9698 9694 9621 9699 9701
spec 9538 9671 9544
subst 9693 9695 9622 9702 9703
refl 9689
law 9705
subst 9692 9688 9622 9704 9706
spec 9556 9672 9557
subst 9687 9689 9623 9707 9708
refl 9683
law 9710
subst 9686 9682 9623 9709 9711
spec 9556 9673 9557
subst 9681 9683 9624 9712 9713
+ 9385 9402
+ 592 9715
+ 9414 9431
+ 814 9717
= 9718 1037
= 9717 1
+ 596 637
+ 596 9721
+ 594 9722
+ 594 9723
+ 590 9724
+ 590 9725
+ 582 9726
+ 582 9727
+ 599 9728
+ 774 892
+ 774 9730
+ 770 9731
+ 770 9732
+ 767 9733
+ 767 9734
+ 763 9735
+ 763 9736
+ 777 9737
= 9738 1
+ 599 9727
+ 582 9740
+ 777 9736
+ 763 9742
= 9743 843
= 9742 1
+ 599 9726
+ 582 9746
+ 777 9735
+ 763 9748
= 9749 843
= 9748 1
+ 599 9725
+ 590 9752
+ 777 9734
+ 767 9754
= 9755 922
= 9754 1
+ 599 9724
+ 590 9758
+ 777 9733
+ 767 9760
= 9761 922
= 9760 1
+ 599 9723
+ 594 9764
+ 777 9732
+ 770 9766
= 9767 1052
= 9766 1
+ 599 9722
+ 594 9770
+ 777 9731
+ 770 9772
= 9773 1052
= 9772 1
+ 599 9721
+ 596 9776
+ 777 9730
+ 774 9778
= 9779 1256
spec 6170 637 6171
refl 9777
law 9782
subst 9780 9776 639 9781 9783
spec 6170 9721 6171
subst 9775 9777 640 9784 9785
refl 9771
law 9787
subst 9774 9770 640 9786 9788
spec 7816 9722 7817
subst 9769 9771 641 9789 9790
refl 9765
law 9792
subst 9768 9764 641 9791 9793
spec 7816 9723 7817
subst 9763 9765 642 9794 9795
refl 9759
law 9797
subst 9762 9758 642 9796 9798
spec 7824 9724 7825
subst 9757 9759 9671 9799 9800
refl 9753
law 9802
subst 9756 9752 9671 9801 9803
spec 7824 9725 7825
subst 9751 9753 9672 9804 9805
refl 9747
law 9807
subst 9750 9746 9672 9806 9808
spec 7833 9726 7834
subst 9745 9747 9673 9809 9810
refl 9741
law 9812
subst 9744 9740 9673 9811 9813
spec 7833 9727 7834
subst 9739 9741 9674 9814 9815
+ 9384 9402
+ 599 9817
+ 9413 9431
+ 777 9819
= 9820 1461
= 9819 1
+ 596 636
+ 596 9823
+ 594 9824
+ 594 9825
+ 590 9826
+ 590 9827
+ 582 9828
+ 582 9829
+ 599 9830
+ 774 891
+ 774 9832
+ 770 9833
+ 770 9834
+ 767 9835
+ 767 9836
+ 763 9837
+ 763 9838
+ 777 9839
= 9840 1
+ 599 9829
+ 582 9842
+ 777 9838
+ 763 9844
= 9845 843
= 9844 1
+ 599 9828
+ 582 9848
+ 777 9837
+ 763 9850
= 9851 843
= 9850 1
+ 599 9827
+ 590 9854
+ 777 9836
+ 767 9856
= 9857 922
= 9856 1
+ 599 9826
+ 590 9860
+ 777 9835
+ 767 9862
= 9863 922
= 9862 1
+ 599 9825
+ 594 9866
+ 777 9834
+ 770 9868
= 9869 1052
= 9868 1
+ 599 9824
+ 594 9872
+ 777 9833
+ 770 9874
= 9875 1052
= 9874 1
+ 599 9823
+ 596 9878
+ 777 9832
+ 774 9880
= 9881 1256
spec 6170 636 6171
refl 9879
law 9884
subst 9882 9878 9721 9883 9885
spec 6170 9823 6171
subst 9877 9879 9722 9886 9887
refl 9873
law 9889
subst 9876 9872 9722 9888 9890
spec 7816 9824 7817
subst 9871 9873 9723 9891 9892
refl 9867
law 9894
subst 9870 9866 9723 9893 9895
spec 7816 9825 7817
subst 9865 9867 9724 9896 9897
refl 9861
law 9899
subst 9864 9860 9724 9898 9900
spec 7824 9826 7825
subst 9859 9861 9725 9901 9902
refl 9855
law 9904
subst 9858 9854 9725 9903 9905
spec 7824 9827 7825
subst 9853 9855 9726 9906 9907
refl 9849
law 9909
subst 9852 9848 9726 9908 9910
spec 7833 9828 7834
subst 9847 9849 9727 9911 9912
refl 9843
law 9914
subst 9846 9842 9727 9913 9915
spec 7833 9829 7834
subst 9841 9843 9728 9916 9917
+ 9383 9402
+ 599 9919
+ 9412 9431
+ 777 9921
= 9922 1461
= 9921 1
+ 596 635
+ 596 9925
+ 594 9926
+ 594 9927
+ 590 9928
+ 590 9929
+ 582 9930
+ 582 9931
+ 602 9932
+ 774 890
+ 774 9934
+ 770 9935
+ 770 9936
+ 767 9937
+ 767 9938
+ 763 9939
+ 763 9940
+ 780 9941
= 9942 1
+ 602 9931
+ 582 9944
+ 780 9940
+ 763 9946
= 9947 843
= 9946 1
+ 602 9930
+ 582 9950
+ 780 9939
+ 763 9952
= 9953 843
= 9952 1
+ 602 9929
+ 590 9956
+ 780 9938
+ 767 9958
= 9959 922
= 9958 1
+ 602 9928
+ 590 9962
+ 780 9937
+ 767 9964
= 9965 922
= 9964 1
+ 602 9927
+ 594 9968
+ 780 9936
+ 770 9970
= 9971 1052
= 9970 1
+ 602 9926
+ 594 9974
+ 780 9935
+ 770 9976
= 9977 1052
= 9976 1
+ 602 9925
+ 596 9980
+ 780 9934
+ 774 9982
= 9983 1256
spec 6586 635 6587
refl 9981
law 9986
subst 9984 9980 9823 9985 9987
spec 6586 9925 6587
subst 9979 9981 9824 9988 9989
refl 9975
law 9991
subst 9978 9974 9824 9990 9992
+ 780 1052
+ 770 1665
= 9994 9995
spec 1675 594 1676
spec 9996 9926 9997
subst 9973 9975 9825 9993 9998
refl 9969
law 10000
subst 9972 9968 9825 9999 10001
spec 9996 9927 9997
subst 9967 9969 9826 10002 10003
refl 9963
law 10005
subst 9966 9962 9826 10004 10006
+ 780 922
+ 767 1665
= 10008 10009
spec 1675 590 1676
spec 10010 9928 10011
subst 9961 9963 9827 10007 10012
refl 9957
law 10014
subst 9960 9956 9827 10013 10015
spec 10010 9929 10011
subst 9955 9957 9828 10016 10017
refl 9951
law 10019
subst 9954 9950 9828 10018 10020
+ 780 843
+ 763 1665
= 10022 10023
spec 1675 582 1676
spec 10024 9930 10025
subst 9949 9951 9829 10021 10026
refl 9945
law 10028
subst 9948 9944 9829 10027 10029
spec 10024 9931 10025
subst 9943 9945 9830 10030 10031
+ 9382 9402
+ 602 10033
+ 9411 9431
+ 780 10035
= 10036 1665
= 10035 1
+ 596 634
+ 596 10039
+ 594 10040
+ 594 10041
+ 590 10042
+ 590 10043
+ 582 10044
+ 582 10045
+ 602 10046
+ 774 889
+ 774 10048
+ 770 10049
+ 770 10050
+ 767 10051
+ 767 10052
+ 763 10053
+ 763 10054
+ 780 10055
= 10056 1
+ 602 10045
+ 582 10058
+ 780 10054
+ 763 10060
= 10061 843
= 10060 1
+ 602 10044
+ 582 10064
+ 780 10053
+ 763 10066
= 10067 843
= 10066 1
+ 602 10043
+ 590 10070
+ 780 10052
+ 767 10072
= 10073 922
= 10072 1
+ 602 10042
+ 590 10076
+ 780 10051
+ 767 10078
= 10079 922
= 10078 1
+ 602 10041
+ 594 10082
+ 780 10050
+ 770 10084
= 10085 1052
= 10084 1
+ 602 10040
+ 594 10088
+ 780 10049
+ 770 10090
= 10091 1052
= 10090 1
+ 602 10039
+ 596 10094
+ 780 10048
+ 774 10096
= 10097 1256
spec 6586 634 6587
refl 10095
law 10100
subst 10098 10094 9925 10099 10101
spec 6586 10039 6587
subst 10093 10095 9926 10102 10103
refl 10089
law 10105
subst 10092 10088 9926 10104 10106
spec 9996 10040 9997
subst 10087 10089 9927 10107 10108
refl 10083
law 10110
subst 10086 10082 9927 10109 10111
spec 9996 10041 9997
subst 10081 10083 9928 10112 10113
refl 10077
law 10115
subst 10080 10076 9928 10114 10116
spec 10010 10042 10011
subst 10075 10077 9929 10117 10118
refl 10071
law 10120
subst 10074 10070 9929 10119 10121
spec 10010 10043 10011
subst 10069 10071 9930 10122 10123
refl 10065
law 10125
subst 10068 10064 9930 10124 10126
spec 10024 10044 10025
subst 10063 10065 9931 10127 10128
refl 10059
law 10130
subst 10062 10058 9931 10129 10131
spec 10024 10045 10025
subst 10057 10059 9932 10132 10133
+ 9381 9402
+ 602 10135
+ 9410 9431
+ 780 10137
= 10138 1665
= 10137 1
+ 596 633
+ 596 10141
+ 594 10142
+ 594 10143
+ 590 10144
+ 590 10145
+ 582 10146
+ 582 10147
+ 603 10148
+ 774 888
+ 774 10150
+ 770 10151
+ 770 10152
+ 767 10153
+ 767 10154
+ 763 10155
+ 763 10156
+ 815 10157
= 10158 1
+ 603 10147
+ 582 10160
+ 815 10156
+ 763 10162
= 10163 843
= 10162 1
+ 603 10146
+ 582 10166
+ 815 10155
+ 763 10168
= 10169 843
= 10168 1
+ 603 10145
+ 590 10172
+ 815 10154
+ 767 10174
= 10175 922
= 10174 1
+ 603 10144
+ 590 10178
+ 815 10153
+ 767 10180
= 10181 922
= 10180 1
+ 603 10143
+ 594 10184
+ 815 10152
+ 770 10186
= 10187 1052
= 10186 1
+ 603 10142
+ 594 10190
+ 815 10151
+ 770 10192
= 10193 1052
= 10192 1
+ 603 10141
+ 596 10196
+ 815 10150
+ 774 10198
= 10199 1256
+ 815 1256
+ 774 1876
= 10201 10202
spec 3244 596 3245
spec 10203 633 10204
refl 10197
law 10206
subst 10200 10196 10039 10205 10207
spec 10203 10141 10204
subst 10195 10197 10040 10208 10209
refl 10191
law 10211
subst 10194 10190 10040 10210 10212
+ 815 1052
+ 770 1876
= 10214 10215
spec 3244 594 3245
spec 10216 10142 10217
subst 10189 10191 10041 10213 10218
refl 10185
law 10220
subst 10188 10184 10041 10219 10221
spec 10216 10143 10217
subst 10183 10185 10042 10222 10223
refl 10179
law 10225
subst 10182 10178 10042 10224 10226
+ 815 922
+ 767 1876
= 10228 10229
spec 3244 590 3245
spec 10230 10144 10231
subst 10177 10179 10043 10227 10232
refl 10173
law 10234
subst 10176 10172 10043 10233 10235
spec 10230 10145 10231
subst 10171 10173 10044 10236 10237
refl 10167
law 10239
subst 10170 10166 10044 10238 10240
+ 815 843
+ 763 1876
= 10242 10243
spec 3244 582 3245
spec 10244 10146 10245
subst 10165 10167 10045 10241 10246
refl 10161
law 10248
subst 10164 10160 10045 10247 10249
spec 10244 10147 10245
subst 10159 10161 10046 10250 10251
+ 9380 9402
+ 603 10253
+ 9409 9431
+ 815 10255
= 10256 1876
= 10255 1
+ 604 630
+ 604 10259
+ 596 10260
+ 596 10261
+ 594 10262
+ 594 10263
+ 590 10264
+ 590 10265
+ 582 10266
+ 582 10267
+ 605 10268
+ 782 885
+ 782 10270
+ 774 10271
+ 774 10272
+ 770 10273
+ 770 10274
+ 767 10275
+ 767 10276
+ 763 10277
+ 763 10278
+ 816 10279
= 10280 1
+ 605 10267
+ 582 10282
+ 816 10278
+ 763 10284
= 10285 843
= 10284 1
+ 605 10266
+ 582 10288
+ 816 10277
+ 763 10290
= 10291 843
= 10290 1
+ 605 10265
+ 590 10294
+ 816 10276
+ 767 10296
= 10297 922
= 10296 1
+ 605 10264
+ 590 10300
+ 816 10275
+ 767 10302
= 10303 922
= 10302 1
+ 605 10263
+ 594 10306
+ 816 10274
+ 770 10308
= 10309 1052
= 10308 1
+ 605 10262
+ 594 10312
+ 816 10273
+ 770 10314
= 10315 1052
= 10314 1
+ 605 10261
+ 596 10318
+ 816 10272
+ 774 10320
= 10321 1256
= 10320 1
+ 605 10260
+ 596 10324
+ 816 10271
+ 774 10326
= 10327 1256
= 10326 1
+ 605 10259
+ 604 10330
+ 816 10270
+ 782 10332
= 10333 1878
+ 816 1878
+ 782 2125
= 10335 10336
spec 3305 604 3306
spec 10337 630 10338
refl 10331
law 10340
subst 10334 10330 632 10339 10341
spec 10337 10259 10338
subst 10329 10331 633 10342 10343
refl 10325
law 10345
subst 10328 10324 633 10344 10346
+ 816 1256
+ 774 2125
= 10348 10349
spec 3305 596 3306
spec 10350 10260 10351
subst 10323 10325 10141 10347 10352
refl 10319
law 10354
subst 10322 10318 10141 10353 10355
spec 10350 10261 10351
subst 10317 10319 10142 10356 10357
refl 10313
law 10359
subst 10316 10312 10142 10358 10360
+ 816 1052
+ 770 2125
= 10362 10363
spec 3305 594 3306
spec 10364 10262 10365
subst 10311 10313 10143 10361 10366
refl 10307
law 10368
subst 10310 10306 10143 10367 10369
spec 10364 10263 10365
subst 10305 10307 10144 10370 10371
refl 10301
law 10373
subst 10304 10300 10144 10372 10374
+ 816 922
+ 767 2125
= 10376 10377
spec 3305 590 3306
spec 10378 10264 10379
subst 10299 10301 10145 10375 10380
refl 10295
law 10382
subst 10298 10294 10145 10381 10383
spec 10378 10265 10379
subst 10293 10295 10146 10384 10385
refl 10289
law 10387
subst 10292 10288 10146 10386 10388
+ 816 843
+ 763 2125
= 10390 10391
spec 3305 582 3306
spec 10392 10266 10393
subst 10287 10289 10147 10389 10394
refl 10283
law 10396
subst 10286 10282 10147 10395 10397
spec 10392 10267 10393
subst 10281 10283 10148 10398 10399
+ 9379 9402
+ 605 10401
+ 9408 9431
+ 816 10403
= 10404 2125
= 10403 1
+ 604 629
+ 604 10407
+ 596 10408
+ 596 10409
+ 594 10410
+ 594 10411
+ 590 10412
+ 590 10413
+ 582 10414
+ 582 10415
+ 606 10416
+ 782 884
+ 782 10418
+ 774 10419
+ 774 10420
+ 770 10421
+ 770 10422
+ 767 10423
+ 767 10424
+ 763 10425
+ 763 10426
+ 817 10427
= 10428 1
+ 606 10415
+ 582 10430
+ 817 10426
+ 763 10432
= 10433 843
= 10432 1
+ 606 10414
+ 582 10436
+ 817 10425
+ 763 10438
= 10439 843
= 10438 1
+ 606 10413
+ 590 10442
+ 817 10424
+ 767 10444
= 10445 922
= 10444 1
+ 606 10412
+ 590 10448
+ 817 10423
+ 767 10450
= 10451 922
= 10450 1
+ 606 10411
+ 594 10454
+ 817 10422
+ 770 10456
= 10457 1052
= 10456 1
+ 606 10410
+ 594 10460
+ 817 10421
+ 770 10462
= 10463 1052
= 10462 1
+ 606 10409
+ 596 10466
+ 817 10420
+ 774 10468
= 10469 1256
= 10468 1
+ 606 10408
+ 596 10472
+ 817 10419
+ 774 10474
= 10475 1256
= 10474 1
+ 606 10407
+ 604 10478
+ 817 10418
+ 782 10480
= 10481 1878
+ 817 1878
+ 782 2127
= 10483 10484
spec 3366 604 3367
spec 10485 629 10486
refl 10479
law 10488
subst 10482 10478 10259 10487 10489
spec 10485 10407 10486
subst 10477 10479 10260 10490 10491
refl 10473
law 10493
subst 10476 10472 10260 10492 10494
+ 817 1256
+ 774 2127
= 10496 10497
spec 3366 596 3367
spec 10498 10408 10499
subst 10471 10473 10261 10495 10500
refl 10467
law 10502
subst 10470 10466 10261 10501 10503
spec 10498 10409 10499
subst 10465 10467 10262 10504 10505
refl 10461
law 10507
subst 10464 10460 10262 10506 10508
+ 817 1052
+ 770 2127
= 10510 10511
spec 3366 594 3367
spec 10512 10410 10513
subst 10459 10461 10263 10509 10514
refl 10455
law 10516
subst 10458 10454 10263 10515 10517
spec 10512 10411 10513
subst 10453 10455 10264 10518 10519
refl 10449
law 10521
subst 10452 10448 10264 10520 10522
+ 817 922
+ 767 2127
= 10524 10525
spec 3366 590 3367
spec 10526 10412 10527
subst 10447 10449 10265 10523 10528
refl 10443
law 10530
subst 10446 10442 10265 10529 10531
spec 10526 10413 10527
subst 10441 10443 10266 10532 10533
refl 10437
law 10535
subst 10440 10436 10266 10534 10536
+ 817 843
+ 763 2127
= 10538 10539
spec 3366 582 3367
spec 10540 10414 10541
subst 10435 10437 10267 10537 10542
refl 10431
law 10544
subst 10434 10430 10267 10543 10545
spec 10540 10415 10541
subst 10429 10431 10268 10546 10547
+ 9378 9402
+ 606 10549
+ 9407 9431
+ 817 10551
= 10552 2127
= 10551 1
+ 604 628
+ 604 10555
+ 596 10556
+ 596 10557
+ 594 10558
+ 594 10559
+ 590 10560
+ 590 10561
+ 582 10562
+ 582 10563
+ 607 10564
+ 782 883
+ 782 10566
+ 774 10567
+ 774 10568
+ 770 10569
+ 770 10570
+ 767 10571
+ 767 10572
+ 763 10573
+ 763 10574
+ 783 10575
= 10576 1
+ 607 10563
+ 582 10578
+ 783 10574
+ 763 10580
= 10581 843
= 10580 1
+ 607 10562
+ 582 10584
+ 783 10573
+ 763 10586
= 10587 843
= 10586 1
+ 607 10561
+ 590 10590
+ 783 10572
+ 767 10592
= 10593 922
= 10592 1
+ 607 10560
+ 590 10596
+ 783 10571
+ 767 10598
= 10599 922
= 10598 1
+ 607 10559
+ 594 10602
+ 783 10570
+ 770 10604
= 10605 1052
= 10604 1
+ 607 10558
+ 594 10608
+ 783 10569
+ 770 10610
= 10611 1052
= 10610 1
+ 607 10557
+ 596 10614
+ 783 10568
+ 774 10616
= 10617 1256
= 10616 1
+ 607 10556
+ 596 10620
+ 783 10567
+ 774 10622
= 10623 1256
= 10622 1
+ 607 10555
+ 604 10626
+ 783 10566
+ 782 10628
= 10629 1878
+ 783 1878
+ 782 2129
= 10631 10632
spec 2137 604 2138
spec 10633 628 10634
refl 10627
law 10636
subst 10630 10626 10407 10635 10637
spec 10633 10555 10634
subst 10625 10627 10408 10638 10639
refl 10621
law 10641
subst 10624 10620 10408 10640 10642
spec 6617 10556 6618
subst 10619 10621 10409 10643 10644
refl 10615
law 10646
subst 10618 10614 10409 10645 10647
spec 6617 10557 6618
subst 10613 10615 10410 10648 10649
refl 10609
law 10651
subst 10612 10608 10410 10650 10652
+ 783 1052
+ 770 2129
= 10654 10655
spec 2137 594 2138
spec 10656 10558 10657
subst 10607 10609 10411 10653 10658
refl 10603
law 10660
subst 10606 10602 10411 10659 10661
spec 10656 10559 10657
subst 10601 10603 10412 10662 10663
refl 10597
law 10665
subst 10600 10596 10412 10664 10666
+ 783 922
+ 767 2129
= 10668 10669
spec 2137 590 2138
spec 10670 10560 10671
subst 10595 10597 10413 10667 10672
refl 10591
law 10674
subst 10594 10590 10413 10673 10675
spec 10670 10561 10671
subst 10589 10591 10414 10676 10677
refl 10585
law 10679
subst 10588 10584 10414 10678 10680
+ 783 843
+ 763 2129
= 10682 10683
spec 2137 582 2138
spec 10684 10562 10685
subst 10583 10585 10415 10681 10686
refl 10579
law 10688
subst 10582 10578 10415 10687 10689
spec 10684 10563 10685
subst 10577 10579 10416 10690 10691
+ 9377 9402
+ 607 10693
+ 9406 9431
+ 783 10695
= 10696 2129
= 10695 1
+ 604 627
+ 604 10699
+ 596 10700
+ 596 10701
+ 594 10702
+ 594 10703
+ 590 10704
+ 590 10705
+ 582 10706
+ 582 10707
+ 607 10708
+ 782 882
+ 782 10710
+ 774 10711
+ 774 10712
+ 770 10713
+ 770 10714
+ 767 10715
+ 767 10716
+ 763 10717
+ 763 10718
+ 783 10719
= 10720 1
+ 607 10707
+ 582 10722
+ 783 10718
+ 763 10724
= 10725 843
= 10724 1
+ 607 10706
+ 582 10728
+ 783 10717
+ 763 10730
= 10731 843
= 10730 1
+ 607 10705
+ 590 10734
+ 783 10716
+ 767 10736
= 10737 922
= 10736 1
+ 607 10704
+ 590 10740
+ 783 10715
+ 767 10742
= 10743 922
= 10742 1
+ 607 10703
+ 594 10746
+ 783 10714
+ 770 10748
= 10749 1052
= 10748 1
+ 607 10702
+ 594 10752
+ 783 10713
+ 770 10754
= 10755 1052
= 10754 1
+ 607 10701
+ 596 10758
+ 783 10712
+ 774 10760
= 10761 1256
= 10760 1
+ 607 10700
+ 596 10764
+ 783 10711
+ 774 10766
= 10767 1256
= 10766 1
+ 607 10699
+ 604 10770
+ 783 10710
+ 782 10772
= 10773 1878
spec 10633 627 10634
refl 10771
law 10776
subst 10774 10770 10555 10775 10777
spec 10633 10699 10634
subst 10769 10771 10556 10778 10779
refl 10765
law 10781
subst 10768 10764 10556 10780 10782
spec 6617 10700 6618
subst 10763 10765 10557 10783 10784
refl 10759
law 10786
subst 10762 10758 10557 10785 10787
spec 6617 10701 6618
subst 10757 10759 10558 10788 10789
refl 10753
law 10791
subst 10756 10752 10558 10790 10792
spec 10656 10702 10657
subst 10751 10753 10559 10793 10794
refl 10747
law 10796
subst 10750 10746 10559 10795 10797
spec 10656 10703 10657
subst 10745 10747 10560 10798 10799
refl 10741
law 10801
subst 10744 10740 10560 10800 10802
spec 10670 10704 10671
subst 10739 10741 10561 10803 10804
refl 10735
law 10806
subst 10738 10734 10561 10805 10807
spec 10670 10705 10671
subst 10733 10735 10562 10808 10809
refl 10729
law 10811
subst 10732 10728 10562 10810 10812
spec 10684 10706 10685
subst 10727 10729 10563 10813 10814
refl 10723
law 10816
subst 10726 10722 10563 10815 10817
spec 10684 10707 10685
subst 10721 10723 10564 10818 10819
+ 9376 9402
+ 607 10821
+ 9405 9431
+ 783 10823
= 10824 2129
= 10823 1
+ 604 626
+ 604 10827
+ 596 10828
+ 596 10829
+ 594 10830
+ 594 10831
+ 590 10832
+ 590 10833
+ 582 10834
+ 582 10835
+ 608 10836
+ 782 881
+ 782 10838
+ 774 10839
+ 774 10840
+ 770 10841
+ 770 10842
+ 767 10843
+ 767 10844
+ 763 10845
+ 763 10846
+ 784 10847
= 10848 1
+ 608 10835
+ 582 10850
+ 784 10846
+ 763 10852
= 10853 843
= 10852 1
+ 608 10834
+ 582 10856
+ 784 10845
+ 763 10858
= 10859 843
= 10858 1
+ 608 10833
+ 590 10862
+ 784 10844
+ 767 10864
= 10865 922
= 10864 1
+ 608 10832
+ 590 10868
+ 784 10843
+ 767 10870
= 10871 922
= 10870 1
+ 608 10831
+ 594 10874
+ 784 10842
+ 770 10876
= 10877 1052
= 10876 1
+ 608 10830
+ 594 10880
+ 784 10841
+ 770 10882
= 10883 1052
= 10882 1
+ 608 10829
+ 596 10886
+ 784 10840
+ 774 10888
= 10889 1256
= 10888 1
+ 608 10828
+ 596 10892
+ 784 10839
+ 774 10894
= 10895 1256
= 10894 1
+ 608 10827
+ 604 10898
+ 784 10838
+ 782 10900
= 10901 1878
spec 7934 626 7935
refl 10899
law 10904
subst 10902 10898 10699 10903 10905
spec 7934 10827 7935
subst 10897 10899 10700 10906 10907
refl 10893
law 10909
subst 10896 10892 10700 10908 10910
spec 6389 10828 6390
subst 10891 10893 10701 10911 10912
refl 10887
law 10914
subst 10890 10886 10701 10913 10915
spec 6389 10829 6390
subst 10885 10887 10702 10916 10917
refl 10881
law 10919
subst 10884 10880 10702 10918 10920
spec 7951 10830 7952
subst 10879 10881 10703 10921 10922
refl 10875
law 10924
subst 10878 10874 10703 10923 10925
spec 7951 10831 7952
subst 10873 10875 10704 10926 10927
refl 10869
law 10929
subst 10872 10868 10704 10928 10930
spec 7960 10832 7961
subst 10867 10869 10705 10931 10932
refl 10863
law 10934
subst 10866 10862 10705 10933 10935
spec 7960 10833 7961
subst 10861 10863 10706 10936 10937
refl 10857
law 10939
subst 10860 10856 10706 10938 10940
spec 7969 10834 7970
subst 10855 10857 10707 10941 10942
refl 10851
law 10944
subst 10854 10850 10707 10943 10945
spec 7969 10835 7970
subst 10849 10851 10708 10946 10947
+ 9375 9402
+ 608 10949
+ 9404 9431
+ 784 10951
= 10952 2421
= 10951 1
+ 604 625
+ 604 10955
+ 596 10956
+ 596 10957
+ 594 10958
+ 594 10959
+ 590 10960
+ 590 10961
+ 582 10962
+ 582 10963
+ 608 10964
+ 782 880
+ 782 10966
+ 774 10967
+ 774 10968
+ 770 10969
+ 770 10970
+ 767 10971
+ 767 10972
+ 763 10973
+ 763 10974
+ 784 10975
= 10976 1
+ 608 10963
+ 582 10978
+ 784 10974
+ 763 10980
= 10981 843
= 10980 1
+ 608 10962
+ 582 10984
+ 784 10973
+ 763 10986
= 10987 843
= 10986 1
+ 608 10961
+ 590 10990
+ 784 10972
+ 767 10992
= 10993 922
= 10992 1
+ 608 10960
+ 590 10996
+ 784 10971
+ 767 10998
= 10999 922
= 10998 1
+ 608 10959
+ 594 11002
+ 784 10970
+ 770 11004
= 11005 1052
= 11004 1
+ 608 10958
+ 594 11008
+ 784 10969
+ 770 11010
= 11011 1052
= 11010 1
+ 608 10957
+ 596 11014
+ 784 10968
+ 774 11016
= 11017 1256
= 11016 1
+ 608 10956
+ 596 11020
+ 784 10967
+ 774 11022
= 11023 1256
= 11022 1
+ 608 10955
+ 604 11026
+ 784 10966
+ 782 11028
= 11029 1878
spec 7934 625 7935
refl 11027
law 11032
subst 11030 11026 10827 11031 11033
spec 7934 10955 7935
subst 11025 11027 10828 11034 11035
refl 11021
law 11037
subst 11024 11020 10828 11036 11038
spec 6389 10956 6390
subst 11019 11021 10829 11039 11040
refl 11015
law 11042
subst 11018 11014 10829 11041 11043
spec 6389 10957 6390
subst 11013 11015 10830 11044 11045
refl 11009
law 11047
subst 11012 11008 10830 11046 11048
spec 7951 10958 7952
subst 11007 11009 10831 11049 11050
refl 11003
law 11052
subst 11006 11002 10831 11051 11053
spec 7951 10959 7952
subst 11001 11003 10832 11054 11055
refl 10997
law 11057
subst 11000 10996 10832 11056 11058
spec 7960 10960 7961
subst 10995 10997 10833 11059 11060
refl 10991
law 11062
subst 10994 10990 10833 11061 11063
spec 7960 10961 7961
subst 10989 10991 10834 11064 11065
refl 10985
law 11067
subst 10988 10984 10834 11066 11068
spec 7969 10962 7970
subst 10983 10985 10835 11069 11070
refl 10979
law 11072
subst 10982 10978 10835 11071 11073
spec 7969 10963 7970
subst 10977 10979 10836 11074 11075
+ 747 9402
+ 608 11077
+ 826 9431
+ 784 11079
= 11080 2421
= 11079 1
+ 604 624
+ 604 11083
+ 596 11084
+ 596 11085
+ 594 11086
+ 594 11087
+ 590 11088
+ 590 11089
+ 582 11090
+ 582 11091
+ 612 11092
+ 782 879
+ 782 11094
+ 774 11095
+ 774 11096
+ 770 11097
+ 770 11098
+ 767 11099
+ 767 11100
+ 763 11101
+ 763 11102
+ 821 11103
= 11104 1
+ 612 11091
+ 582 11106
+ 821 11102
+ 763 11108
= 11109 843
= 11108 1
+ 612 11090
+ 582 11112
+ 821 11101
+ 763 11114
= 11115 843
= 11114 1
+ 612 11089
+ 590 11118
+ 821 11100
+ 767 11120
= 11121 922
= 11120 1
+ 612 11088
+ 590 11124
+ 821 11099
+ 767 11126
= 11127 922
= 11126 1
+ 612 11087
+ 594 11130
+ 821 11098
+ 770 11132
= 11133 1052
= 11132 1
+ 612 11086
+ 594 11136
+ 821 11097
+ 770 11138
= 11139 1052
= 11138 1
+ 612 11085
+ 596 11142
+ 821 11096
+ 774 11144
= 11145 1256
= 11144 1
+ 612 11084
+ 596 11148
+ 821 11095
+ 774 11150
= 11151 1256
= 11150 1
+ 612 11083
+ 604 11154
+ 821 11094
+ 782 11156
= 11157 1878
+ 821 1878
+ 782 2720
= 11159 11160
spec 3430 604 3431
spec 11161 624 11162
refl 11155
law 11164
subst 11158 11154 10955 11163 11165
spec 11161 11083 11162
subst 11153 11155 10956 11166 11167
refl 11149
law 11169
subst 11152 11148 10956 11168 11170
+ 821 1256
+ 774 2720
= 11172 11173
spec 3430 596 3431
spec 11174 11084 11175
subst 11147 11149 10957 11171 11176
refl 11143
law 11178
subst 11146 11142 10957 11177 11179
spec 11174 11085 11175
subst 11141 11143 10958 11180 11181
refl 11137
law 11183
subst 11140 11136 10958 11182 11184
+ 821 1052
+ 770 2720
= 11186 11187
spec 3430 594 3431
spec 11188 11086 11189
subst 11135 11137 10959 11185 11190
refl 11131
law 11192
subst 11134 11130 10959 11191 11193
spec 11188 11087 11189
subst 11129 11131 10960 11194 11195
refl 11125
law 11197
subst 11128 11124 10960 11196 11198
+ 821 922
+ 767 2720
= 11200 11201
spec 3430 590 3431
spec 11202 11088 11203
subst 11123 11125 10961 11199 11204
refl 11119
law 11206
subst 11122 11118 10961 11205 11207
spec 11202 11089 11203
subst 11117 11119 10962 11208 11209
refl 11113
law 11211
subst 11116 11112 10962 11210 11212
+ 821 843
+ 763 2720
= 11214 11215
spec 3430 582 3431
spec 11216 11090 11217
subst 11111 11113 10963 11213 11218
refl 11107
law 11220
subst 11110 11106 10963 11219 11221
spec 11216 11091 11217
subst 11105 11107 10964 11222 11223
+ 622 9402
+ 612 11225
+ 825 9431
+ 821 11227
= 11228 2720
= 11227 1
+ 616 621
+ 616 11231
+ 604 11232
+ 604 11233
+ 596 11234
+ 596 11235
+ 594 11236
+ 594 11237
+ 590 11238
+ 590 11239
+ 582 11240
+ 582 11241
+ 619 11242
+ 788 576
+ 788 11244
+ 782 11245
+ 782 11246
+ 774 11247
+ 774 11248
+ 770 11249
+ 770 11250
+ 767 11251
+ 767 11252
+ 763 11253
+ 763 11254
+ 824 11255
= 11256 1
+ 619 11241
+ 582 11258
+ 824 11254
+ 763 11260
= 11261 843
= 11260 1
+ 619 11240
+ 582 11264
+ 824 11253
+ 763 11266
= 11267 843
= 11266 1
+ 619 11239
+ 590 11270
+ 824 11252
+ 767 11272
= 11273 922
= 11272 1
+ 619 11238
+ 590 11276
+ 824 11251
+ 767 11278
= 11279 922
= 11278 1
+ 619 11237
+ 594 11282
+ 824 11250
+ 770 11284
= 11285 1052
= 11284 1
+ 619 11236
+ 594 11288
+ 824 11249
+ 770 11290
= 11291 1052
= 11290 1
+ 619 11235
+ 596 11294
+ 824 11248
+ 774 11296
= 11297 1256
= 11296 1
+ 619 11234
+ 596 11300
+ 824 11247
+ 774 11302
= 11303 1256
= 11302 1
+ 619 11233
+ 604 11306
+ 824 11246
+ 782 11308
= 11309 1878
= 11308 1
+ 619 11232
+ 604 11312
+ 824 11245
+ 782 11314
= 11315 1878
= 11314 1
+ 619 11231
+ 616 11318
+ 824 11244
+ 788 11320
= 11321 2722
+ 824 2722
+ 788 3484
= 11323 11324
spec 3494 616 3495
spec 11325 621 11326
refl 11319
law 11328
subst 11322 11318 623 11327 11329
spec 11325 11231 11326
subst 11317 11319 624 11330 11331
refl 11313
law 11333
subst 11316 11312 624 11332 11334
+ 824 1878
+ 782 3484
= 11336 11337
spec 3494 604 3495
spec 11338 11232 11339
subst 11311 11313 11083 11335 11340
refl 11307
law 11342
subst 11310 11306 11083 11341 11343
spec 11338 11233 11339
subst 11305 11307 11084 11344 11345
refl 11301
law 11347
subst 11304 11300 11084 11346 11348
+ 824 1256
+ 774 3484
= 11350 11351
spec 3494 596 3495
spec 11352 11234 11353
subst 11299 11301 11085 11349 11354
refl 11295
law 11356
subst 11298 11294 11085 11355 11357
spec 11352 11235 11353
subst 11293 11295 11086 11358 11359
refl 11289
law 11361
subst 11292 11288 11086 11360 11362
+ 824 1052
+ 770 3484
= 11364 11365
spec 3494 594 3495
spec 11366 11236 11367
subst 11287 11289 11087 11363 11368
refl 11283
law 11370
subst 11286 11282 11087 11369 11371
spec 11366 11237 11367
subst 11281 11283 11088 11372 11373
refl 11277
law 11375
subst 11280 11276 11088 11374 11376
+ 824 922
+ 767 3484
= 11378 11379
spec 3494 590 3495
spec 11380 11238 11381
subst 11275 11277 11089 11377 11382
refl 11271
law 11384
subst 11274 11270 11089 11383 11385
spec 11380 11239 11381
subst 11269 11271 11090 11386 11387
refl 11265
law 11389
subst 11268 11264 11090 11388 11390
+ 824 843
+ 763 3484
= 11392 11393
spec 3494 582 3495
spec 11394 11240 11395
subst 11263 11265 11091 11391 11396
refl 11259
law 11398
subst 11262 11258 11091 11397 11399
spec 11394 11241 11395
subst 11257 11259 11092 11400 11401
+ 621 9402
+ 619 11403
+ 576 9431
+ 824 11405
= 11406 3484
= 11405 1
+ 621 9401
+ 582 11409
+ 576 9430
+ 763 11411
= 11412 843
= 11411 1
+ 621 9400
+ 582 11415
+ 576 9429
+ 763 11417
= 11418 843
= 11417 1
+ 621 9399
+ 590 11421
+ 576 9428
+ 767 11423
= 11424 922
= 11423 1
+ 621 9398
+ 590 11427
+ 576 9427
+ 767 11429
= 11430 922
= 11429 1
+ 621 9397
+ 594 11433
+ 576 9426
+ 770 11435
= 11436 1052
= 11435 1
+ 621 9396
+ 594 11439
+ 576 9425
+ 770 11441
= 11442 1052
= 11441 1
+ 621 9395
+ 596 11445
+ 576 9424
+ 774 11447
= 11448 1256
= 11447 1
+ 621 9394
+ 596 11451
+ 576 9423
+ 774 11453
= 11454 1256
= 11453 1
+ 621 9393
+ 604 11457
+ 576 9422
+ 782 11459
= 11460 1878
= 11459 1
+ 621 728
+ 604 11463
+ 576 789
+ 782 11465
= 11466 1878
= 11465 1
+ 621 616
+ 616 11469
+ 576 788
+ 788 11471
= 11472 2722
spec 3538 616 3539
refl 11470
law 11475
subst 11473 11469 11231 11474 11476
+ 576 2722
+ 788 3536
= 11478 11479
spec 3551 616 3552
spec 11480 616 11481
subst 11468 11470 11232 11477 11482
refl 11464
law 11484
subst 11467 11463 11232 11483 11485
+ 576 1878
+ 782 3536
= 11487 11488
spec 3551 604 3552
spec 11489 728 11490
subst 11462 11464 11233 11486 11491
refl 11458
law 11493
subst 11461 11457 11233 11492 11494
spec 11489 9393 11490
subst 11456 11458 11234 11495 11496
refl 11452
law 11498
subst 11455 11451 11234 11497 11499
+ 576 1256
+ 774 3536
= 11501 11502
spec 3551 596 3552
spec 11503 9394 11504
subst 11450 11452 11235 11500 11505
refl 11446
law 11507
subst 11449 11445 11235 11506 11508
spec 11503 9395 11504
subst 11444 11446 11236 11509 11510
refl 11440
law 11512
subst 11443 11439 11236 11511 11513
+ 576 1052
+ 770 3536
= 11515 11516
spec 3551 594 3552
spec 11517 9396 11518
subst 11438 11440 11237 11514 11519
refl 11434
law 11521
subst 11437 11433 11237 11520 11522
spec 11517 9397 11518
subst 11432 11434 11238 11523 11524
refl 11428
law 11526
subst 11431 11427 11238 11525 11527
+ 576 922
+ 767 3536
= 11529 11530
spec 3551 590 3552
spec 11531 9398 11532
subst 11426 11428 11239 11528 11533
refl 11422
law 11535
subst 11425 11421 11239 11534 11536
spec 11531 9399 11532
subst 11420 11422 11240 11537 11538
refl 11416
law 11540
subst 11419 11415 11240 11539 11541
+ 576 843
+ 763 3536
= 11543 11544
spec 3551 582 3552
spec 11545 9400 11546
subst 11414 11416 11241 11542 11547
refl 11410
law 11549
subst 11413 11409 11241 11548 11550
spec 11545 9401 11546
subst 11408 11410 11242 11551 11552
refl 11404
law 11554
subst 11407 11403 11242 11553 11555
spec 3571 9402 3577
subst 11230 11404 11243 11556 11557
subst 11230 11243 11092 11402 11558
refl 11226
law 11560
subst 11229 11225 11092 11559 11561
spec 3586 9402 3592
subst 11082 11226 11093 11562 11563
subst 11082 11093 10964 11224 11564
refl 11078
law 11566
subst 11081 11077 10964 11565 11567
+ 9404 1
+ 784 3584
= 11569 11570
spec 2955 747 2956
spec 11571 9402 11572
subst 10954 11078 10965 11568 11573
subst 10954 10965 10836 11076 11574
refl 10950
law 11576
subst 10953 10949 10836 11575 11577
+ 9405 1
+ 784 11569
= 11579 11580
spec 2955 9375 2956
spec 11581 9402 11582
subst 10826 10950 10837 11578 11583
subst 10826 10837 10708 10948 11584
refl 10822
law 11586
subst 10825 10821 10708 11585 11587
+ 9406 1
+ 783 11579
= 11589 11590
spec 2980 9376 2981
spec 11591 9402 11592
subst 10698 10822 10709 11588 11593
subst 10698 10709 10564 10820 11594
refl 10694
law 11596
subst 10697 10693 10564 11595 11597
+ 9407 1
+ 783 11589
= 11599 11600
spec 2980 9377 2981
spec 11601 9402 11602
subst 10554 10694 10565 11598 11603
subst 10554 10565 10416 10692 11604
refl 10550
law 11606
subst 10553 10549 10416 11605 11607
+ 9408 1
+ 817 11599
= 11609 11610
spec 3605 9378 3606
spec 11611 9402 11612
subst 10406 10550 10417 11608 11613
subst 10406 10417 10268 10548 11614
refl 10402
law 11616
subst 10405 10401 10268 11615 11617
+ 9409 1
+ 816 11609
= 11619 11620
spec 3620 9379 3621
spec 11621 9402 11622
subst 10258 10402 10269 11618 11623
subst 10258 10269 10148 10400 11624
refl 10254
law 11626
subst 10257 10253 10148 11625 11627
+ 9410 1
+ 815 11619
= 11629 11630
spec 3635 9380 3636
spec 11631 9402 11632
subst 10140 10254 10149 11628 11633
subst 10140 10149 10046 10252 11634
refl 10136
law 11636
subst 10139 10135 10046 11635 11637
+ 9411 1
+ 780 11629
= 11639 11640
spec 3030 9381 3031
spec 11641 9402 11642
subst 10038 10136 10047 11638 11643
subst 10038 10047 9932 10134 11644
refl 10034
law 11646
subst 10037 10033 9932 11645 11647
+ 9412 1
+ 780 11639
= 11649 11650
spec 3030 9382 3031
spec 11651 9402 11652
subst 9924 10034 9933 11648 11653
subst 9924 9933 9830 10032 11654
refl 9920
law 11656
subst 9923 9919 9830 11655 11657
+ 9413 1
+ 777 11649
= 11659 11660
spec 3055 9383 3056
spec 11661 9402 11662
subst 9822 9920 9831 11658 11663
subst 9822 9831 9728 9918 11664
refl 9818
law 11666
subst 9821 9817 9728 11665 11667
+ 9414 1
+ 777 11659
= 11669 11670
spec 3055 9384 3056
spec 11671 9402 11672
subst 9720 9818 9729 11668 11673
subst 9720 9729 9674 9816 11674
refl 9716
law 11676
subst 9719 9715 9674 11675 11677
+ 9415 1
+ 814 11669
= 11679 11680
spec 3716 9385 3717
spec 11681 9402 11682
subst 9670 9716 9675 11678 11683
subst 9670 9675 9624 9714 11684
refl 9666
law 11686
subst 9669 9665 9624 11685 11687
+ 9416 1
+ 814 11679
= 11689 11690
spec 3716 9386 3717
spec 11691 9402 11692
subst 9620 9666 9625 11688 11693
subst 9620 9625 9574 9664 11694
refl 9616
law 11696
subst 9619 9615 9574 11695 11697
+ 9417 1
+ 814 11689
= 11699 11700
spec 3716 9387 3717
spec 11701 9402 11702
subst 9570 9616 9575 11698 11703
subst 9570 9575 9511 9614 11704
refl 9566
law 11706
subst 9569 9565 9511 11705 11707
+ 9418 1
+ 814 11699
= 11709 11710
spec 3716 9388 3717
spec 11711 9402 11712
subst 9507 9566 9512 11708 11713
subst 9507 9512 9476 9564 11714
refl 9503
law 11716
subst 9506 9502 9476 11715 11717
+ 9419 1
+ 813 11709
= 11719 11720
spec 3653 9389 3654
spec 11721 9402 11722
subst 9474 9503 9477 11718 11723
subst 9474 9477 9441 9501 11724
refl 9470
law 11726
subst 9473 9469 9441 11725 11727
+ 9420 1
+ 811 11719
= 11729 11730
spec 3670 9390 3671
spec 11731 9402 11732
subst 9439 9470 9442 11728 11733
subst 9439 9442 652 9468 11734
refl 9435
law 11736
subst 9438 9434 652 11735 11737
+ 9421 1
+ 809 11729
= 11739 11740
spec 3687 9391 3688
spec 11741 9402 11742
subst 9433 9435 653 11738 11743
* 705 698
* 691 711
+ 11745 11746
+ 9392 11747
+ 9421 572
= 11749 11739
= 572 1
+ 582 9394
+ 582 11752
+ 596 596
+ 594 11754
+ 594 11755
+ 590 11756
+ 590 11757
+ 11753 11758
+ 763 9423
+ 763 11760
+ 774 774
+ 770 11762
+ 770 11763
+ 767 11764
+ 767 11765
+ 11761 11766
= 11767 1
+ 11752 11758
+ 582 11769
+ 11760 11766
+ 763 11771
= 11772 843
= 11771 1
+ 9394 11758
+ 582 11775
+ 9423 11766
+ 763 11777
= 11778 843
= 11777 1
+ 596 9393
+ 596 11781
+ 594 11782
+ 594 11783
+ 590 11784
+ 590 11785
+ 604 11786
+ 774 9422
+ 774 11788
+ 770 11789
+ 770 11790
+ 767 11791
+ 767 11792
+ 782 11793
= 11794 1
+ 604 11785
+ 590 11796
+ 782 11792
+ 767 11798
= 11799 922
= 11798 1
+ 604 11784
+ 590 11802
+ 782 11791
+ 767 11804
= 11805 922
= 11804 1
+ 604 11783
+ 594 11808
+ 782 11790
+ 770 11810
= 11811 1052
= 11810 1
+ 604 11782
+ 594 11814
+ 782 11789
+ 770 11816
= 11817 1052
= 11816 1
+ 604 11781
+ 596 11820
+ 782 11788
+ 774 11822
= 11823 1256
spec 6251 9393 6252
refl 11821
law 11826
subst 11824 11820 9395 11825 11827
spec 6251 11781 6252
subst 11819 11821 9396 11828 11829
refl 11815
law 11831
subst 11818 11814 9396 11830 11832
spec 7881 11782 7882
subst 11813 11815 9397 11833 11834
refl 11809
law 11836
subst 11812 11808 9397 11835 11837
spec 7881 11783 7882
subst 11807 11809 9398 11838 11839
refl 11803
law 11841
subst 11806 11802 9398 11840 11842
spec 7890 11784 7891
subst 11801 11803 9399 11843 11844
refl 11797
law 11846
subst 11800 11796 9399 11845 11847
spec 7890 11785 7891
subst 11795 11797 9400 11848 11849
+ 9393 11758
+ 604 11851
+ 9422 11766
+ 782 11853
= 11854 1878
= 11853 1
+ 596 728
+ 596 11857
+ 594 11858
+ 594 11859
+ 590 11860
+ 590 11861
+ 604 11862
+ 774 789
+ 774 11864
+ 770 11865
+ 770 11866
+ 767 11867
+ 767 11868
+ 782 11869
= 11870 1
+ 604 11861
+ 590 11872
+ 782 11868
+ 767 11874
= 11875 922
= 11874 1
+ 604 11860
+ 590 11878
+ 782 11867
+ 767 11880
= 11881 922
= 11880 1
+ 604 11859
+ 594 11884
+ 782 11866
+ 770 11886
= 11887 1052
= 11886 1
+ 604 11858
+ 594 11890
+ 782 11865
+ 770 11892
= 11893 1052
= 11892 1
+ 604 11857
+ 596 11896
+ 782 11864
+ 774 11898
= 11899 1256
spec 6251 728 6252
refl 11897
law 11902
subst 11900 11896 11781 11901 11903
spec 6251 11857 6252
subst 11895 11897 11782 11904 11905
refl 11891
law 11907
subst 11894 11890 11782 11906 11908
spec 7881 11858 7882
subst 11889 11891 11783 11909 11910
refl 11885
law 11912
subst 11888 11884 11783 11911 11913
spec 7881 11859 7882
subst 11883 11885 11784 11914 11915
refl 11879
law 11917
subst 11882 11878 11784 11916 11918
spec 7890 11860 7891
subst 11877 11879 11785 11919 11920
refl 11873
law 11922
subst 11876 11872 11785 11921 11923
spec 7890 11861 7891
subst 11871 11873 11786 11924 11925
+ 728 11758
+ 604 11927
+ 789 11766
+ 782 11929
= 11930 1878
= 11929 1
+ 596 616
+ 596 11933
+ 594 11934
+ 594 11935
+ 590 11936
+ 590 11937
+ 616 11938
+ 774 788
+ 774 11940
+ 770 11941
+ 770 11942
+ 767 11943
+ 767 11944
+ 788 11945
= 11946 1
+ 616 11937
+ 590 11948
+ 788 11944
+ 767 11950
= 11951 922
= 11950 1
+ 616 11936
+ 590 11954
+ 788 11943
+ 767 11956
= 11957 922
= 11956 1
+ 616 11935
+ 594 11960
+ 788 11942
+ 770 11962
= 11963 1052
= 11962 1
+ 616 11934
+ 594 11966
+ 788 11941
+ 770 11968
= 11969 1052
= 11968 1
+ 616 11933
+ 596 11972
+ 788 11940
+ 774 11974
= 11975 1256
spec 6657 616 6658
refl 11973
law 11978
subst 11976 11972 11857 11977 11979
spec 6657 11933 6658
subst 11971 11973 11858 11980 11981
refl 11967
law 11983
subst 11970 11966 11858 11982 11984
+ 788 1052
+ 770 2722
= 11986 11987
spec 2733 594 2734
spec 11988 11934 11989
subst 11965 11967 11859 11985 11990
refl 11961
law 11992
subst 11964 11960 11859 11991 11993
spec 11988 11935 11989
subst 11959 11961 11860 11994 11995
refl 11955
law 11997
subst 11958 11954 11860 11996 11998
+ 788 922
+ 767 2722
= 12000 12001
spec 2733 590 2734
spec 12002 11936 12003
subst 11953 11955 11861 11999 12004
refl 11949
law 12006
subst 11952 11948 11861 12005 12007
spec 12002 11937 12003
subst 11947 11949 11862 12008 12009
+ 616 11758
+ 616 12011
+ 788 11766
+ 788 12013
= 12014 2722
= 12013 1
+ 616 11757
+ 590 12017
+ 788 11765
+ 767 12019
= 12020 922
= 12019 1
+ 616 11756
+ 590 12023
+ 788 11764
+ 767 12025
= 12026 922
= 12025 1
+ 616 11755
+ 594 12029
+ 788 11763
+ 770 12031
= 12032 1052
= 12031 1
+ 616 11754
+ 594 12035
+ 788 11762
+ 770 12037
= 12038 1052
= 12037 1
+ 616 596
+ 596 12041
+ 788 774
+ 774 12043
= 12044 1256
+ 1 788
= 2722 12046
spec 15 616 310
spec 12047 596 12048
refl 12042
law 12050
subst 12045 12041 11933 12049 12051
spec 6657 596 6658
subst 12040 12042 11934 12052 12053
refl 12036
law 12055
subst 12039 12035 11934 12054 12056
spec 11988 11754 11989
subst 12034 12036 11935 12057 12058
refl 12030
law 12060
subst 12033 12029 11935 12059 12061
spec 11988 11755 11989
subst 12028 12030 11936 12062 12063
refl 12024
law 12065
subst 12027 12023 11936 12064 12066
spec 12002 11756 12003
subst 12022 12024 11937 12067 12068
refl 12018
law 12070
subst 12021 12017 11937 12069 12071
spec 12002 11757 12003
subst 12016 12018 11938 12072 12073
refl 12012
law 12075
subst 12015 12011 11938 12074 12076
spec 2936 11758 2942
subst 11932 12012 11939 12077 12078
subst 11932 11939 11862 12010 12079
refl 11928
law 12081
subst 11931 11927 11862 12080 12082
+ 9422 1
+ 782 2934
= 12084 12085
spec 3005 728 3006
spec 12086 11758 12087
subst 11856 11928 11863 12083 12088
subst 11856 11863 11786 11926 12089
refl 11852
law 12091
subst 11855 11851 11786 12090 12092
+ 9423 1
+ 782 12084
= 12094 12095
spec 3005 9393 3006
spec 12096 11758 12097
subst 11780 11852 11787 12093 12098
subst 11780 11787 9400 11850 12099
refl 11776
law 12101
subst 11779 11775 9400 12100 12102
+ 11760 1
+ 763 12094
= 12104 12105
spec 3155 9394 3156
spec 12106 11758 12107
subst 11774 11776 9401 12103 12108
refl 11770
law 12110
subst 11773 11769 9401 12109 12111
+ 11761 1
+ 763 12104
= 12113 12114
spec 3155 11752 3156
spec 12115 11758 12116
subst 11768 11770 9402 12112 12117
+ 11753 11746
+ 11761 571
= 12120 12113
= 571 1
* 4347 3699
* 4354 3704
= 12124 1
+ 590 590
+ 12126 11756
+ 767 767
+ 12128 1
+ 767 922
= 12129 12130
spec 3130 590 3131
spec 12131 11756 12132
* 610 3699
* 4346 3699
+ 12134 12135
* 819 3704
* 4353 3704
+ 12137 12138
= 12139 1
+ 12126 12135
+ 12128 12138
= 12142 12129
= 12138 1
+ 594 594
+ 12145 11754
+ 770 770
+ 12147 1
+ 770 1052
= 12148 12149
spec 3105 594 3106
spec 12150 11754 12151
* 617 3699
* 266 3699
+ 12153 12154
* 822 3704
* 376 3704
+ 12156 12157
= 12158 1
+ 12145 12154
+ 12147 12157
= 12161 12148
= 12157 1
* 266 3698
+ 12164 12164
* 376 3703
+ 12166 12166
= 12167 1
+ 596 12164
+ 774 12166
= 12170 1256
= 12166 1
* 1 4693
* 188 12173
* 5 4696
* 194 12175
= 12176 1
* 1 4700
* 5 4702
= 12179 56
refl 12178
law 12181
subst 12180 4700 595 4730 12182
* 4834 4693
spec 4836 4693 4837
* 231 4693
* 255 4696
= 12187 4738
refl 12186
law 12189
subst 12188 231 4834 4842 12190
= 1 12187
spec 4849 4693 4850
subst 12192 12186 12174 12193 12190
subst 12177 12186 12184 12191 12194
subst 12177 12184 12178 12185 12195
subst 12177 12178 596 12183 12196
* 188 3698
* 188 12198
* 194 3703
* 194 12200
= 12201 260
= 12200 1
* 1 4755
* 5 4757
= 12205 56
refl 12204
law 12207
subst 12206 4755 4693 4773 12208
* 4834 3697
spec 4836 3697 4837
* 231 3697
* 255 3702
= 12213 3949
refl 12212
law 12215
subst 12214 231 4834 4842 12216
= 1 12213
spec 4849 3697 4850
subst 12218 12212 12198 12219 12216
subst 12203 12212 12210 12217 12220
subst 12203 12210 12204 12211 12221
subst 12203 12204 12173 12209 12222
refl 12199
law 12224
subst 12202 12198 12173 12223 12225
spec 4682 3698 4683
subst 12172 12199 12174 12226 12227
subst 12172 12174 596 12197 12228
refl 12169
law 12230
subst 12171 12164 596 12229 12231
+ 1 12166
= 12167 12233
refl 12165
law 12235
subst 12234 12164 596 12229 12236
subst 12168 12169 11754 12232 12237
* 376 3994
+ 12166 4680
= 12239 12240
spec 4810 3698 4811
spec 12241 3698 12242
subst 12163 12165 11754 12238 12243
refl 12160
law 12245
subst 12162 12154 11754 12244 12246
+ 1 12157
= 12158 12248
= 12156 1
* 617 3698
+ 12251 12251
* 822 3703
+ 12253 12253
= 12254 1
+ 594 12251
+ 770 12253
= 12257 1052
= 12253 1
* 197 3739
* 189 3742
= 12261 1
* 1 5129
* 5 5131
= 12264 56
refl 12263
law 12266
subst 12265 5129 593 5147 12267
* 325 3738
spec 3876 3738 3877
* 494 3738
* 230 3741
= 12272 3803
refl 12271
law 12274
subst 12273 494 325 3883 12275
= 1 12272
spec 3781 3738 3888
subst 12277 12271 12260 12278 12275
subst 12262 12271 12269 12276 12279
subst 12262 12269 12263 12270 12280
subst 12262 12263 594 12268 12281
* 197 3819
* 189 3821
= 12284 224
refl 12283
law 12286
subst 12285 3819 3739 3974 12287
spec 5113 3698 5114
subst 12259 12283 12260 12288 12289
subst 12259 12260 594 12282 12290
refl 12256
law 12292
subst 12258 12251 594 12291 12293
+ 1 12253
= 12254 12295
refl 12252
law 12297
subst 12296 12251 594 12291 12298
subst 12255 12256 12145 12294 12299
* 822 3994
+ 12253 5111
= 12301 12302
spec 5246 3698 5247
spec 12303 3698 12304
subst 12250 12252 12145 12300 12305
refl 12155
law 12307
subst 12249 12153 12145 12306 12308
subst 12159 12160 12146 12247 12309
spec 5421 3699 5428
subst 12144 12155 12146 12310 12311
subst 12144 12146 11756 12152 12312
refl 12141
law 12314
subst 12143 12135 11756 12313 12315
+ 1 12138
= 12139 12317
= 12137 1
* 610 3698
+ 12320 12320
* 819 3703
+ 12322 12322
= 12323 1
+ 590 12320
+ 767 12322
= 12326 922
= 12322 1
* 1 5584
* 114 12329
* 5 5587
* 197 12331
= 12332 1
* 1 5591
* 5 5593
= 12335 56
refl 12334
law 12337
subst 12336 5591 589 5610 12338
* 419 5584
spec 3796 5584 3798
* 520 5584
* 3801 5587
= 12343 5618
refl 12342
law 12345
subst 12344 520 419 3805 12346
= 1 12343
spec 3812 5584 3813
subst 12348 12342 12330 12349 12346
subst 12333 12342 12340 12347 12350
subst 12333 12340 12334 12341 12351
subst 12333 12334 590 12339 12352
* 609 3698
* 114 12354
* 818 3703
* 197 12356
= 12357 494
= 12356 1
* 114 3826
* 197 3829
= 12361 1
* 1 5638
* 5 5640
= 12364 56
refl 12363
law 12366
subst 12365 5638 5584 5656 12367
* 419 3825
spec 3796 3825 3798
* 520 3825
* 3801 3828
= 12372 3881
refl 12371
law 12374
subst 12373 520 419 3805 12375
= 1 12372
spec 3812 3825 3813
subst 12377 12371 12360 12378 12375
subst 12362 12371 12369 12376 12379
subst 12362 12369 12363 12370 12380
subst 12362 12363 12329 12368 12381
* 114 3894
* 197 3896
= 12384 494
refl 12383
law 12386
subst 12385 3894 3826 3964 12387
spec 4278 3698 4279
subst 12359 12383 12360 12388 12389
subst 12359 12360 12329 12382 12390
refl 12355
law 12392
subst 12358 12354 12329 12391 12393
spec 5573 3698 5574
subst 12328 12355 12330 12394 12395
subst 12328 12330 590 12353 12396
refl 12325
law 12398
subst 12327 12320 590 12397 12399
+ 1 12322
= 12323 12401
refl 12321
law 12403
subst 12402 12320 590 12397 12404
subst 12324 12325 12126 12400 12405
* 819 3994
+ 12322 5571
= 12407 12408
spec 5701 3698 5702
spec 12409 3698 12410
subst 12319 12321 12126 12406 12411
refl 12136
law 12413
subst 12318 12134 12126 12412 12414
subst 12140 12141 12127 12316 12415
spec 5832 3699 5839
subst 12125 12136 12127 12416 12417
subst 12125 12127 11758 12133 12418
* 4347 711
* 4354 570
= 12421 5830
refl 12420
law 12423
subst 12422 711 3699 4177 12424
= 571 4181
refl 11746
law 12427
subst 12426 691 4347 6066 12428
subst 12122 12420 12123 12425 12429
subst 12122 12123 11758 12419 12430
refl 12119
law 12432
subst 12121 11746 11758 12431 12433
+ 1 571
= 572 12435
= 567 1
* 3696 4351
* 3701 4358
= 12439 1
+ 604 616
+ 582 12441
+ 12442 12442
+ 782 788
+ 763 12444
+ 12445 12445
= 12446 1
+ 12441 12442
+ 582 12448
+ 12444 12445
+ 763 12450
= 12451 843
= 12450 1
+ 582 9393
+ 604 12454
spec 7899 9393 7900
+ 616 12442
+ 604 12457
+ 788 12445
+ 782 12459
= 12460 1878
= 12459 1
+ 616 12441
+ 582 12463
+ 788 12444
+ 763 12465
= 12466 843
+ 788 1878
+ 782 2722
= 12468 12469
spec 2733 604 2734
spec 12470 616 12471
refl 12464
law 12473
subst 12467 12463 9393 12472 12474
+ 788 843
+ 763 2722
= 12476 12477
spec 2733 582 2734
spec 12478 12441 12479
subst 12462 12464 12454 12475 12480
refl 12458
law 12482
subst 12461 12457 12454 12481 12483
+ 12444 1
= 12485 12469
spec 3005 616 3006
spec 12486 12442 12487
subst 12453 12458 12455 12484 12488
subst 12453 12455 11752 12456 12489
refl 12449
law 12491
subst 12452 12448 11752 12490 12492
+ 12445 1
+ 763 12485
= 12494 12495
spec 3155 12441 3156
spec 12496 12442 12497
subst 12447 12449 11753 12493 12498
* 614 4351
+ 12500 12500
* 786 4358
+ 12502 12502
= 12503 1
+ 12442 12500
+ 12445 12502
= 12506 12494
= 12502 1
* 614 4348
* 614 4350
+ 12509 12510
* 786 4355
* 786 4357
+ 12512 12513
= 12514 1
+ 582 12510
+ 763 12513
= 12517 843
= 12513 1
* 614 4349
* 614 252
+ 12520 12521
* 786 4356
* 786 365
+ 12523 12524
= 12525 1
+ 604 12521
+ 782 12524
= 12528 1878
= 12524 1
* 114 4962
* 197 4965
= 12532 1
* 99 7372
* 114 7373
= 12535 520
refl 12534
law 12537
subst 12536 7372 615 7387 12538
* 382 4961
spec 5476 4961 5477
* 233 4961
* 198 4964
= 12543 5006
refl 12542
law 12545
subst 12544 233 382 5483 12546
= 1 12543
spec 5490 4961 5491
subst 12548 12542 12531 12549 12546
subst 12533 12542 12540 12547 12550
subst 12533 12540 12534 12541 12551
subst 12533 12534 616 12539 12552
* 114 5017
* 197 5019
= 12555 494
refl 12554
law 12557
subst 12556 5017 4962 5107 12558
spec 3980 252 3981
subst 12530 12554 12531 12559 12560
subst 12530 12531 616 12553 12561
refl 12527
law 12563
subst 12529 12521 616 12562 12564
+ 1 12524
= 12525 12566
= 12523 1
* 114 5124
* 197 5126
= 12570 1
* 5 3745
* 17 3747
= 12573 67
refl 12572
law 12575
subst 12574 3745 591 3788 12576
* 3751 3738
spec 3756 3738 3762
* 3764 3738
* 234 3741
= 12581 3803
refl 12580
law 12583
subst 12582 3764 3751 3771 12584
= 1 12581
spec 3778 3738 3784
subst 12586 12580 12569 12587 12584
subst 12571 12580 12578 12585 12588
subst 12571 12578 12572 12579 12589
subst 12571 12572 604 12577 12590
* 114 5165
* 197 5167
= 12593 494
refl 12592
law 12595
subst 12594 5165 5124 5227 12596
spec 3980 4349 3981
subst 12568 12592 12569 12597 12598
subst 12568 12569 604 12591 12599
refl 12522
law 12601
subst 12567 12520 604 12600 12602
subst 12526 12527 12441 12565 12603
* 786 4801
+ 12523 3978
= 12605 12606
spec 4003 4349 4004
spec 12607 252 12608
subst 12519 12522 12441 12604 12609
refl 12516
law 12611
subst 12518 12510 12441 12610 12612
+ 1 12513
= 12514 12614
= 12512 1
* 114 5258
* 197 5261
= 12618 1
* 1 9289
* 5 9290
= 12621 56
refl 12620
law 12623
subst 12622 9289 581 9304 12624
* 419 5257
spec 3796 5257 3798
* 520 5257
* 3801 5260
= 12629 5290
refl 12628
law 12631
subst 12630 520 419 3805 12632
= 1 12629
spec 3812 5257 3813
subst 12634 12628 12617 12635 12632
subst 12619 12628 12626 12633 12636
subst 12619 12626 12620 12627 12637
subst 12619 12620 582 12625 12638
* 114 5301
* 197 5303
= 12641 494
refl 12640
law 12643
subst 12642 5301 5258 5398 12644
spec 3980 4348 3981
subst 12616 12640 12617 12645 12646
subst 12616 12617 582 12639 12647
refl 12511
law 12649
subst 12615 12509 582 12648 12650
subst 12515 12516 12442 12613 12651
* 786 4926
+ 12512 3978
= 12653 12654
spec 4003 4348 4004
spec 12655 4350 12656
subst 12508 12511 12442 12652 12657
refl 12505
law 12659
subst 12507 12500 12442 12658 12660
+ 1 12502
= 12503 12662
refl 12501
law 12664
subst 12663 12500 12442 12658 12665
subst 12504 12505 12443 12661 12666
spec 4019 4351 4026
subst 12440 12501 12443 12667 12668
subst 12440 12443 11753 12499 12669
* 3696 698
* 3701 566
= 12672 4017
refl 12671
law 12674
subst 12673 698 4351 5954 12675
= 567 5958
refl 11745
law 12678
subst 12677 705 3696 4334 12679
subst 12437 12671 12438 12676 12680
subst 12437 12438 11753 12670 12681
refl 11747
law 12683
subst 12436 11745 11753 12682 12684
subst 11751 12119 11759 12434 12685
subst 11751 11759 9402 12118 12686
refl 11748
law 12688
subst 11750 11747 9402 12687 12689
+ 1 572
= 573 12691
* 667 667
* 662 662
+ 12693 12694
* 683 673
* 679 677
+ 12696 12697
+ 12695 12698
= 564 1
+ 607 621
+ 607 12701
+ 605 12702
+ 603 12703
+ 602 12704
+ 602 12705
+ 592 12706
+ 592 12707
+ 592 12708
+ 592 12709
+ 585 12710
+ 578 12711
+ 612 619
+ 608 12713
+ 608 12714
+ 606 12715
+ 599 12716
+ 599 12717
+ 588 12718
+ 12712 12719
+ 783 576
+ 783 12721
+ 816 12722
+ 815 12723
+ 780 12724
+ 780 12725
+ 814 12726
+ 814 12727
+ 814 12728
+ 814 12729
+ 811 12730
+ 809 12731
+ 821 824
+ 784 12733
+ 784 12734
+ 817 12735
+ 777 12736
+ 777 12737
+ 813 12738
+ 12732 12739
= 12740 1
+ 12711 12719
+ 578 12742
+ 12731 12739
+ 809 12744
= 12745 841
= 12744 1
+ 12710 12719
+ 585 12748
+ 12730 12739
+ 811 12750
= 12751 918
= 12750 1
+ 588 9388
+ 592 12754
+ 814 920
+ 813 1037
= 12756 12757
spec 9542 588 9543
spec 12758 9388 12759
+ 12709 12719
+ 592 12761
+ 12729 12739
+ 814 12763
= 12764 1037
= 12763 1
+ 588 9387
+ 592 12767
spec 12758 9387 12759
+ 12708 12719
+ 592 12770
+ 12728 12739
+ 814 12772
= 12773 1037
= 12772 1
+ 588 9386
+ 592 12776
spec 12758 9386 12759
+ 12707 12719
+ 592 12779
+ 12727 12739
+ 814 12781
= 12782 1037
= 12781 1
+ 588 9385
+ 592 12785
spec 12758 9385 12759
+ 12706 12719
+ 592 12788
+ 12726 12739
+ 814 12790
= 12791 1037
= 12790 1
+ 599 9382
+ 599 12794
+ 588 12795
+ 602 12796
+ 777 9411
+ 777 12798
+ 813 12799
+ 780 12800
= 12801 1
+ 602 12795
+ 588 12803
+ 780 12799
+ 813 12805
= 12806 920
= 12805 1
+ 602 12794
+ 599 12809
+ 780 12798
+ 777 12811
= 12812 1461
+ 780 1461
+ 777 1665
= 12814 12815
spec 1675 599 1676
spec 12816 9382 12817
refl 12810
law 12819
subst 12813 12809 9384 12818 12820
spec 12816 12794 12817
subst 12808 12810 9385 12821 12822
refl 12804
law 12824
subst 12807 12803 9385 12823 12825
spec 1699 12795 1700
subst 12802 12804 12785 12826 12827
+ 12705 12719
+ 602 12829
+ 12725 12739
+ 780 12831
= 12832 1665
= 12831 1
+ 599 9381
+ 599 12835
+ 588 12836
+ 602 12837
+ 777 9410
+ 777 12839
+ 813 12840
+ 780 12841
= 12842 1
+ 602 12836
+ 588 12844
+ 780 12840
+ 813 12846
= 12847 920
= 12846 1
+ 602 12835
+ 599 12850
+ 780 12839
+ 777 12852
= 12853 1461
spec 12816 9381 12817
refl 12851
law 12856
subst 12854 12850 12794 12855 12857
spec 12816 12835 12817
subst 12849 12851 12795 12858 12859
refl 12845
law 12861
subst 12848 12844 12795 12860 12862
spec 1699 12836 1700
subst 12843 12845 12796 12863 12864
+ 12704 12719
+ 602 12866
+ 12724 12739
+ 780 12868
= 12869 1665
= 12868 1
+ 599 9380
+ 599 12872
+ 588 12873
+ 603 12874
+ 777 9409
+ 777 12876
+ 813 12877
+ 815 12878
= 12879 1
+ 603 12873
+ 588 12881
+ 815 12877
+ 813 12883
= 12884 920
= 12883 1
+ 603 12872
+ 599 12887
+ 815 12876
+ 777 12889
= 12890 1461
+ 815 1461
+ 777 1876
= 12892 12893
spec 3244 599 3245
spec 12894 9380 12895
refl 12888
law 12897
subst 12891 12887 12835 12896 12898
spec 12894 12872 12895
subst 12886 12888 12836 12899 12900
refl 12882
law 12902
subst 12885 12881 12836 12901 12903
spec 4396 12873 4397
subst 12880 12882 12837 12904 12905
+ 12703 12719
+ 603 12907
+ 12723 12739
+ 815 12909
= 12910 1876
= 12909 1
+ 599 9379
+ 599 12913
+ 588 12914
+ 605 12915
+ 777 9408
+ 777 12917
+ 813 12918
+ 816 12919
= 12920 1
+ 605 12914
+ 588 12922
+ 816 12918
+ 813 12924
= 12925 920
= 12924 1
+ 605 12913
+ 599 12928
+ 816 12917
+ 777 12930
= 12931 1461
+ 816 1461
+ 777 2125
= 12933 12934
spec 3305 599 3306
spec 12935 9379 12936
refl 12929
law 12938
subst 12932 12928 12872 12937 12939
spec 12935 12913 12936
subst 12927 12929 12873 12940 12941
refl 12923
law 12943
subst 12926 12922 12873 12942 12944
spec 4514 12914 4515
subst 12921 12923 12874 12945 12946
+ 12702 12719
+ 605 12948
+ 12722 12739
+ 816 12950
= 12951 2125
= 12950 1
+ 606 9377
+ 599 12954
+ 599 12955
+ 588 12956
+ 607 12957
+ 817 9406
+ 777 12959
+ 777 12960
+ 813 12961
+ 783 12962
= 12963 1
+ 607 12956
+ 588 12965
+ 783 12961
+ 813 12967
= 12968 920
= 12967 1
+ 607 12955
+ 599 12971
+ 783 12960
+ 777 12973
= 12974 1461
= 12973 1
+ 607 12954
+ 599 12977
+ 783 12959
+ 777 12979
= 12980 1461
spec 2131 9377 2139
refl 12978
law 12983
subst 12981 12977 9379 12982 12984
+ 783 1461
+ 777 2129
= 12986 12987
spec 2137 599 2138
spec 12988 12954 12989
subst 12976 12978 12913 12985 12990
refl 12972
law 12992
subst 12975 12971 12913 12991 12993
spec 12988 12955 12989
subst 12970 12972 12914 12994 12995
refl 12966
law 12997
subst 12969 12965 12914 12996 12998
spec 2188 12956 2189
subst 12964 12966 12915 12999 13000
+ 12701 12719
+ 607 13002
+ 12721 12739
+ 783 13004
= 13005 2129
= 13004 1
+ 606 9376
+ 599 13008
+ 599 13009
+ 588 13010
+ 607 13011
+ 817 9405
+ 777 13013
+ 777 13014
+ 813 13015
+ 783 13016
= 13017 1
+ 607 13010
+ 588 13019
+ 783 13015
+ 813 13021
= 13022 920
= 13021 1
+ 607 13009
+ 599 13025
+ 783 13014
+ 777 13027
= 13028 1461
= 13027 1
+ 607 13008
+ 599 13031
+ 783 13013
+ 777 13033
= 13034 1461
spec 2131 9376 2139
refl 13032
law 13037
subst 13035 13031 12954 13036 13038
spec 12988 13008 12989
subst 13030 13032 12955 13039 13040
refl 13026
law 13042
subst 13029 13025 12955 13041 13043
spec 12988 13009 12989
subst 13024 13026 12956 13044 13045
refl 13020
law 13047
subst 13023 13019 12956 13046 13048
spec 2188 13010 2189
subst 13018 13020 12957 13049 13050
+ 621 12719
+ 607 13052
+ 576 12739
+ 783 13054
= 13055 2129
= 13054 1
+ 621 12718
+ 588 13058
+ 576 12738
+ 813 13060
= 13061 920
= 13060 1
+ 621 12717
+ 599 13064
+ 576 12737
+ 777 13066
= 13067 1461
= 13066 1
+ 621 12716
+ 599 13070
+ 576 12736
+ 777 13072
= 13073 1461
= 13072 1
+ 621 12715
+ 606 13076
+ 576 12735
+ 817 13078
= 13079 2127
= 13078 1
+ 621 12714
+ 608 13082
+ 576 12734
+ 784 13084
= 13085 2421
= 13084 1
+ 621 12713
+ 608 13088
+ 576 12733
+ 784 13090
= 13091 2421
= 13090 1
+ 621 619
+ 612 13094
+ 576 824
+ 821 13096
= 13097 2720
spec 3538 619 3539
refl 13095
law 13100
subst 13098 13094 622 13099 13101
+ 576 2720
+ 821 3536
= 13103 13104
spec 3551 612 3552
spec 13105 619 13106
subst 13093 13095 747 13102 13107
refl 13089
law 13109
subst 13092 13088 747 13108 13110
+ 576 2421
+ 784 3536
= 13112 13113
spec 3551 608 3552
spec 13114 12713 13115
subst 13087 13089 9375 13111 13116
refl 13083
law 13118
subst 13086 13082 9375 13117 13119
spec 13114 12714 13115
subst 13081 13083 9376 13120 13121
refl 13077
law 13123
subst 13080 13076 9376 13122 13124
+ 576 2127
+ 817 3536
= 13126 13127
spec 3551 606 3552
spec 13128 12715 13129
subst 13075 13077 13008 13125 13130
refl 13071
law 13132
subst 13074 13070 13008 13131 13133
+ 576 1461
+ 777 3536
= 13135 13136
spec 3551 599 3552
spec 13137 12716 13138
subst 13069 13071 13009 13134 13139
refl 13065
law 13141
subst 13068 13064 13009 13140 13142
spec 13137 12717 13138
subst 13063 13065 13010 13143 13144
refl 13059
law 13146
subst 13062 13058 13010 13145 13147
+ 576 920
+ 813 3536
= 13149 13150
spec 3551 588 3552
spec 13151 12718 13152
subst 13057 13059 13011 13148 13153
refl 13053
law 13155
subst 13056 13052 13011 13154 13156
+ 12721 1
+ 783 3536
= 13158 13159
spec 2980 621 2981
spec 13160 12719 13161
subst 13007 13053 13012 13157 13162
subst 13007 13012 12957 13051 13163
refl 13003
law 13165
subst 13006 13002 12957 13164 13166
+ 12722 1
+ 783 13158
= 13168 13169
spec 2980 12701 2981
spec 13170 12719 13171
subst 12953 13003 12958 13167 13172
subst 12953 12958 12915 13001 13173
refl 12949
law 13175
subst 12952 12948 12915 13174 13176
+ 12723 1
+ 816 13168
= 13178 13179
spec 3620 12702 3621
spec 13180 12719 13181
subst 12912 12949 12916 13177 13182
subst 12912 12916 12874 12947 13183
refl 12908
law 13185
subst 12911 12907 12874 13184 13186
+ 12724 1
+ 815 13178
= 13188 13189
spec 3635 12703 3636
spec 13190 12719 13191
subst 12871 12908 12875 13187 13192
subst 12871 12875 12837 12906 13193
refl 12867
law 13195
subst 12870 12866 12837 13194 13196
+ 12725 1
+ 780 13188
= 13198 13199
spec 3030 12704 3031
spec 13200 12719 13201
subst 12834 12867 12838 13197 13202
subst 12834 12838 12796 12865 13203
refl 12830
law 13205
subst 12833 12829 12796 13204 13206
+ 12726 1
+ 780 13198
= 13208 13209
spec 3030 12705 3031
spec 13210 12719 13211
subst 12793 12830 12797 13207 13212
subst 12793 12797 12785 12828 13213
refl 12789
law 13215
subst 12792 12788 12785 13214 13216
+ 12727 1
+ 814 13208
= 13218 13219
spec 3716 12706 3717
spec 13220 12719 13221
subst 12784 12789 12786 13217 13222
subst 12784 12786 12776 12787 13223
refl 12780
law 13225
subst 12783 12779 12776 13224 13226
+ 12728 1
+ 814 13218
= 13228 13229
spec 3716 12707 3717
spec 13230 12719 13231
subst 12775 12780 12777 13227 13232
subst 12775 12777 12767 12778 13233
refl 12771
law 13235
subst 12774 12770 12767 13234 13236
+ 12729 1
+ 814 13228
= 13238 13239
spec 3716 12708 3717
spec 13240 12719 13241
subst 12766 12771 12768 13237 13242
subst 12766 12768 12754 12769 13243
refl 12762
law 13245
subst 12765 12761 12754 13244 13246
+ 12730 1
+ 814 13238
= 13248 13249
spec 3716 12709 3717
spec 13250 12719 13251
subst 12753 12762 12755 13247 13252
subst 12753 12755 9390 12760 13253
refl 12749
law 13255
subst 12752 12748 9390 13254 13256
+ 12731 1
+ 811 13248
= 13258 13259
spec 3670 12710 3671
spec 13260 12719 13261
subst 12747 12749 9391 13257 13262
refl 12743
law 13264
subst 12746 12742 9391 13263 13265
+ 12732 1
+ 809 13258
= 13267 13268
spec 3687 12711 3688
spec 13269 12719 13270
subst 12741 12743 9392 13266 13271
+ 12712 12698
+ 12732 563
= 13274 13267
= 563 1
+ 608 619
+ 608 13277
+ 606 13278
+ 599 612
+ 599 13280
+ 588 13281
+ 13279 13282
+ 784 824
+ 784 13284
+ 817 13285
+ 777 821
+ 777 13287
+ 813 13288
+ 13286 13289
= 13290 1
+ 599 12715
+ 599 13292
+ 588 13293
+ 606 13294
+ 777 12735
+ 777 13296
+ 813 13297
+ 817 13298
= 13299 1
+ 606 13293
+ 588 13301
+ 817 13297
+ 813 13303
= 13304 920
= 13303 1
+ 606 13292
+ 599 13307
+ 817 13296
+ 777 13309
= 13310 1461
+ 817 1461
+ 777 2127
= 13312 13313
spec 3366 599 3367
spec 13314 12715 13315
refl 13308
law 13317
subst 13311 13307 12717 13316 13318
spec 13314 13292 13315
subst 13306 13308 12718 13319 13320
refl 13302
law 13322
subst 13305 13301 12718 13321 13323
+ 817 920
+ 813 2127
= 13325 13326
spec 3366 588 3367
spec 13327 13293 13328
subst 13300 13302 12719 13324 13329
+ 13278 13282
+ 606 13331
+ 13285 13289
+ 817 13333
= 13334 2127
= 13333 1
+ 599 12714
+ 599 13337
+ 588 13338
+ 608 13339
+ 777 12734
+ 777 13341
+ 813 13342
+ 784 13343
= 13344 1
+ 608 13338
+ 588 13346
+ 784 13342
+ 813 13348
= 13349 920
= 13348 1
+ 608 13337
+ 599 13352
+ 784 13341
+ 777 13354
= 13355 1461
spec 7942 12714 7943
refl 13353
law 13358
subst 13356 13352 13292 13357 13359
spec 7942 13337 7943
subst 13351 13353 13293 13360 13361
refl 13347
law 13363
subst 13350 13346 13293 13362 13364
spec 2480 13338 2481
subst 13345 13347 13294 13365 13366
+ 13277 13282
+ 608 13368
+ 13284 13289
+ 784 13370
= 13371 2421
= 13370 1
+ 599 12713
+ 599 13374
+ 588 13375
+ 608 13376
+ 777 12733
+ 777 13378
+ 813 13379
+ 784 13380
= 13381 1
+ 608 13375
+ 588 13383
+ 784 13379
+ 813 13385
= 13386 920
= 13385 1
+ 608 13374
+ 599 13389
+ 784 13378
+ 777 13391
= 13392 1461
spec 7942 12713 7943
refl 13390
law 13395
subst 13393 13389 13337 13394 13396
spec 7942 13374 7943
subst 13388 13390 13338 13397 13398
refl 13384
law 13400
subst 13387 13383 13338 13399 13401
spec 2480 13375 2481
subst 13382 13384 13339 13402 13403
+ 619 13282
+ 608 13405
+ 824 13289
+ 784 13407
= 13408 2421
= 13407 1
+ 619 13281
+ 588 13411
+ 824 13288
+ 813 13413
= 13414 920
= 13413 1
+ 619 13280
+ 599 13417
+ 824 13287
+ 777 13419
= 13420 1461
= 13419 1
+ 619 612
+ 599 13423
+ 824 821
+ 777 13425
= 13426 1461
+ 1 824
= 3484 13428
spec 15 619 310
spec 13429 612 13430
refl 13424
law 13432
subst 13427 13423 12713 13431 13433
+ 824 1461
+ 777 3484
= 13435 13436
spec 3494 599 3495
spec 13437 612 13438
subst 13422 13424 13374 13434 13439
refl 13418
law 13441
subst 13421 13417 13374 13440 13442
spec 13437 13280 13438
subst 13416 13418 13375 13443 13444
refl 13412
law 13446
subst 13415 13411 13375 13445 13447
spec 4538 13281 4539
subst 13410 13412 13376 13448 13449
refl 13406
law 13451
subst 13409 13405 13376 13450 13452
+ 13284 1
+ 784 3484
= 13454 13455
spec 2955 619 2956
spec 13456 13282 13457
subst 13373 13406 13377 13453 13458
subst 13373 13377 13339 13404 13459
refl 13369
law 13461
subst 13372 13368 13339 13460 13462
+ 13285 1
+ 784 13454
= 13464 13465
spec 2955 13277 2956
spec 13466 13282 13467
subst 13336 13369 13340 13463 13468
subst 13336 13340 13294 13367 13469
refl 13332
law 13471
subst 13335 13331 13294 13470 13472
+ 13286 1
+ 817 13464
= 13474 13475
spec 3605 13278 3606
spec 13476 13282 13477
subst 13291 13332 13295 13473 13478
subst 13291 13295 12719 13330 13479
+ 13279 12697
+ 13286 562
= 13482 13474
= 562 1
* 7332 6694
* 7334 6697
= 13486 1
+ 588 599
+ 13488 13280
+ 813 777
+ 13490 1
= 13491 1494
spec 3653 599 3654
spec 13492 13280 13493
* 4821 6694
* 5460 6694
+ 13495 13496
* 4824 6697
* 5463 6697
+ 13498 13499
= 13500 1
+ 13488 13496
+ 13490 13499
= 13503 13491
= 13499 1
* 5460 4834
* 5460 382
+ 13506 13507
* 5463 3697
* 5463 4201
+ 13509 13510
= 13511 1
+ 599 13507
+ 777 13510
= 13514 1461
= 13510 1
* 609 382
* 99 13517
* 818 4201
* 114 13519
= 13520 520
= 13519 1
* 114 6772
* 197 6774
= 13524 494
refl 13523
law 13526
subst 13525 6772 5460 6797 13527
spec 4278 382 4279
subst 13522 13523 5467 13528 13529
subst 13522 5467 611 5495 13530
refl 13518
law 13532
subst 13521 13517 611 13531 13533
spec 7402 382 7403
subst 13516 13518 612 13534 13535
refl 13513
law 13537
subst 13515 13507 612 13536 13538
+ 1 13510
= 13511 13540
= 13509 1
* 609 4834
* 99 13543
* 818 3697
* 114 13545
= 13546 520
= 13545 1
* 114 4821
* 197 4824
= 13550 1
* 419 358
spec 3796 358 3798
* 520 358
* 3801 771
= 13555 4716
refl 13554
law 13557
subst 13556 520 419 3805 13558
= 1 13555
spec 3812 358 3813
subst 13560 13554 13549 13561 13558
subst 13551 13554 13552 13559 13562
subst 13551 13552 8172 13553 13563
* 114 6872
* 197 6874
= 13566 494
refl 13565
law 13568
subst 13567 6872 4821 6898 13569
spec 4278 4834 4279
subst 13548 13565 13549 13570 13571
subst 13548 13549 8172 13564 13572
refl 13544
law 13574
subst 13547 13543 8172 13573 13575
spec 7402 4834 7403
subst 13542 13544 8173 13576 13577
subst 13542 8173 599 8189 13578
refl 13508
law 13580
subst 13541 13506 599 13579 13581
subst 13512 13513 13280 13539 13582
* 5463 6915
+ 13509 7400
= 13584 13585
spec 7492 4834 7493
spec 13586 382 13587
subst 13505 13508 13280 13583 13588
refl 13502
law 13590
subst 13504 13496 13280 13589 13591
+ 1 13499
= 13500 13593
= 13498 1
* 4821 4834
* 4821 382
+ 13596 13597
* 4824 3697
* 4824 4201
+ 13599 13600
= 13601 1
+ 588 13597
+ 813 13600
= 13604 920
= 13600 1
* 1 6947
* 5 6949
= 13608 56
refl 13607
law 13610
subst 13609 6947 598 7014 13611
spec 7586 382 7587
subst 13606 13607 599 13612 13613
refl 13603
law 13615
subst 13605 13597 599 13614 13616
+ 1 13600
= 13601 13618
= 13599 1
* 1 7047
* 5 7049
= 13622 56
refl 13621
law 13624
subst 13623 7047 587 7061 13625
spec 7586 4834 7587
subst 13620 13621 588 13626 13627
refl 13598
law 13629
subst 13619 13596 588 13628 13630
subst 13602 13603 13488 13617 13631
* 4824 6915
+ 13599 7584
= 13633 13634
spec 7629 4834 7630
spec 13635 382 13636
subst 13595 13598 13488 13632 13637
refl 13497
law 13639
subst 13594 13495 13488 13638 13640
subst 13501 13502 13489 13592 13641
spec 7640 6694 7647
subst 13487 13497 13489 13642 13643
subst 13487 13489 13282 13494 13644
* 7332 677
* 7334 555
= 13647 7638
refl 13646
law 13649
subst 13648 677 6694 7154 13650
= 562 7158
refl 12697
law 13653
subst 13652 679 7332 7713 13654
subst 13484 13646 13485 13651 13655
subst 13484 13485 13282 13645 13656
refl 13481
law 13658
subst 13483 12697 13282 13657 13659
+ 1 562
= 563 13661
= 558 1
* 6693 7182
* 6696 7184
= 13665 1
+ 606 608
+ 13667 13277
+ 817 784
+ 13669 1
= 13670 2422
spec 3605 608 3606
spec 13671 13277 13672
* 4693 7182
* 4961 7182
+ 13674 13675
* 4696 7184
* 4964 7184
+ 13677 13678
= 13679 1
+ 13667 13675
+ 13669 13678
= 13682 13670
= 13678 1
* 4961 4706
* 4961 4974
+ 13685 13686
* 4964 4708
* 4964 4976
+ 13688 13689
= 13690 1
+ 608 13686
+ 784 13689
= 13693 2421
= 13689 1
* 613 4974
* 99 13696
* 785 4976
* 114 13698
= 13699 520
= 13698 1
* 197 7188
* 189 7191
= 13703 224
refl 13702
law 13705
subst 13704 7188 4961 7218 13706
spec 3970 4974 3971
subst 13701 13702 4968 13707 13708
subst 13701 4968 618 4998 13709
refl 13697
law 13711
subst 13700 13696 618 13710 13712
spec 6809 4974 6810
subst 13695 13697 619 13713 13714
refl 13692
law 13716
subst 13694 13686 619 13715 13717
+ 1 13689
= 13690 13719
= 13688 1
* 613 4706
* 99 13722
* 785 4708
* 114 13724
= 13725 520
= 13724 1
* 197 4693
* 189 4696
= 13729 1
* 3793 358
spec 3842 358 3843
* 3801 358
* 201 771
= 13734 4716
refl 13733
law 13736
subst 13735 3801 3793 3851 13737
= 1 13734
spec 3858 358 3864
subst 13739 13733 13728 13740 13737
subst 13730 13733 13731 13738 13741
subst 13730 13731 8116 13732 13742
* 197 7187
* 189 7190
= 13745 224
refl 13744
law 13747
subst 13746 7187 4693 7244 13748
spec 3970 4706 3971
subst 13727 13744 13728 13749 13750
subst 13727 13728 8116 13743 13751
refl 13723
law 13753
subst 13726 13722 8116 13752 13754
spec 6809 4706 6810
subst 13721 13723 8117 13755 13756
subst 13721 8117 608 8133 13757
refl 13687
law 13759
subst 13720 13685 608 13758 13760
subst 13691 13692 13277 13718 13761
* 4964 7249
+ 13688 6807
= 13763 13764
spec 6925 4706 6926
spec 13765 4974 13766
subst 13684 13687 13277 13762 13767
refl 13681
law 13769
subst 13683 13675 13277 13768 13770
+ 1 13678
= 13679 13772
= 13677 1
* 4693 4706
* 4693 4974
+ 13775 13776
* 4696 4708
* 4696 4976
+ 13778 13779
= 13780 1
+ 606 13776
+ 817 13779
= 13783 2127
= 13779 1
* 5 7514
* 17 7516
= 13787 67
refl 13786
law 13789
subst 13788 7514 601 7580 13790
spec 7020 4974 7021
subst 13785 13786 608 13791 13792
refl 13782
law 13794
subst 13784 13776 608 13793 13795
+ 1 13779
= 13780 13797
= 13778 1
* 5 7596
* 17 7598
= 13801 67
refl 13800
law 13803
subst 13802 7596 595 7610 13804
spec 7020 4706 7021
subst 13799 13800 606 13805 13806
refl 13777
law 13808
subst 13798 13775 606 13807 13809
subst 13781 13782 13667 13796 13810
* 4696 7249
+ 13778 7018
= 13812 13813
spec 7081 4706 7082
spec 13814 4974 13815
subst 13774 13777 13667 13811 13816
refl 13676
law 13818
subst 13773 13674 13667 13817 13819
subst 13680 13681 13668 13771 13820
spec 7092 7182 7099
subst 13666 13676 13668 13821 13822
subst 13666 13668 13279 13673 13823
* 6693 673
* 6696 551
= 13826 7090
refl 13825
law 13828
subst 13827 673 7182 7311 13829
= 558 7657
refl 12696
law 13832
subst 13831 683 6693 7320 13833
subst 13663 13825 13664 13830 13834
subst 13663 13664 13279 13824 13835
refl 12698
law 13837
subst 13662 12696 13279 13836 13838
subst 13276 13481 13283 13660 13839
subst 13276 13283 12719 13480 13840
refl 13273
law 13842
subst 13275 12698 12719 13841 13843
+ 1 563
= 564 13845
= 548 1
+ 603 12702
+ 602 13848
+ 602 13849
+ 592 13850
+ 592 13851
+ 585 13852
+ 592 605
+ 592 13854
+ 578 13855
+ 13853 13856
+ 815 12722
+ 780 13858
+ 780 13859
+ 814 13860
+ 814 13861
+ 811 13862
+ 814 816
+ 814 13864
+ 809 13865
+ 13863 13866
= 13867 1
+ 578 12710
+ 585 13869
+ 811 841
+ 809 918
= 13871 13872
spec 9460 578 9461
spec 13873 12710 13874
+ 13852 13856
+ 585 13876
+ 13862 13866
+ 811 13878
= 13879 918
= 13878 1
+ 578 12709
+ 592 13882
+ 814 841
+ 809 1037
= 13884 13885
spec 9542 578 9543
spec 13886 12709 13887
+ 13851 13856
+ 592 13889
+ 13861 13866
+ 814 13891
= 13892 1037
= 13891 1
+ 578 12708
+ 592 13895
spec 13886 12708 13887
+ 13850 13856
+ 592 13898
+ 13860 13866
+ 814 13900
= 13901 1037
= 13900 1
+ 592 12705
+ 592 13904
+ 578 13905
+ 602 13906
+ 814 12725
+ 814 13908
+ 809 13909
+ 780 13910
= 13911 1
+ 602 13905
+ 578 13913
+ 780 13909
+ 809 13915
= 13916 841
= 13915 1
+ 602 13904
+ 592 13919
+ 780 13908
+ 814 13921
= 13922 1037
spec 1667 12705 1677
refl 13920
law 13925
subst 13923 13919 12707 13924 13926
spec 1667 13904 1677
subst 13918 13920 12708 13927 13928
refl 13914
law 13930
subst 13917 13913 12708 13929 13931
spec 1717 13905 1718
subst 13912 13914 13895 13932 13933
+ 13849 13856
+ 602 13935
+ 13859 13866
+ 780 13937
= 13938 1665
= 13937 1
+ 592 12704
+ 592 13941
+ 578 13942
+ 602 13943
+ 814 12724
+ 814 13945
+ 809 13946
+ 780 13947
= 13948 1
+ 602 13942
+ 578 13950
+ 780 13946
+ 809 13952
= 13953 841
= 13952 1
+ 602 13941
+ 592 13956
+ 780 13945
+ 814 13958
= 13959 1037
spec 1667 12704 1677
refl 13957
law 13962
subst 13960 13956 13904 13961 13963
spec 1667 13941 1677
subst 13955 13957 13905 13964 13965
refl 13951
law 13967
subst 13954 13950 13905 13966 13968
spec 1717 13942 1718
subst 13949 13951 13906 13969 13970
+ 13848 13856
+ 602 13972
+ 13858 13866
+ 780 13974
= 13975 1665
= 13974 1
+ 592 12703
+ 592 13978
+ 578 13979
+ 603 13980
+ 814 12723
+ 814 13982
+ 809 13983
+ 815 13984
= 13985 1
+ 603 13979
+ 578 13987
+ 815 13983
+ 809 13989
= 13990 841
= 13989 1
+ 603 13978
+ 592 13993
+ 815 13982
+ 814 13995
= 13996 1037
spec 3238 12703 3246
refl 13994
law 13999
subst 13997 13993 13941 13998 14000
spec 3238 13978 3246
subst 13992 13994 13942 14001 14002
refl 13988
law 14004
subst 13991 13987 13942 14003 14005
+ 815 841
+ 809 1876
= 14007 14008
spec 3244 578 3245
spec 14009 13979 14010
subst 13986 13988 13943 14006 14011
+ 12702 13856
+ 603 14013
+ 12722 13866
+ 815 14015
= 14016 1876
= 14015 1
+ 605 12701
+ 592 14019
+ 592 14020
+ 578 14021
+ 607 14022
+ 816 12721
+ 814 14024
+ 814 14025
+ 809 14026
+ 783 14027
= 14028 1
+ 607 14021
+ 578 14030
+ 783 14026
+ 809 14032
= 14033 841
= 14032 1
+ 607 14020
+ 592 14036
+ 783 14025
+ 814 14038
= 14039 1037
= 14038 1
+ 607 14019
+ 592 14042
+ 783 14024
+ 814 14044
= 14045 1037
spec 2146 12701 2147
refl 14043
law 14048
subst 14046 14042 12703 14047 14049
spec 2164 14019 2165
subst 14041 14043 13978 14050 14051
refl 14037
law 14053
subst 14040 14036 13978 14052 14054
spec 2164 14020 2165
subst 14035 14037 13979 14055 14056
refl 14031
law 14058
subst 14034 14030 13979 14057 14059
spec 2206 14021 2207
subst 14029 14031 13980 14060 14061
+ 12701 13856
+ 607 14063
+ 12721 13866
+ 783 14065
= 14066 2129
= 14065 1
+ 605 621
+ 592 14069
+ 592 14070
+ 578 14071
+ 607 14072
+ 816 576
+ 814 14074
+ 814 14075
+ 809 14076
+ 783 14077
= 14078 1
+ 607 14071
+ 578 14080
+ 783 14076
+ 809 14082
= 14083 841
= 14082 1
+ 607 14070
+ 592 14086
+ 783 14075
+ 814 14088
= 14089 1037
= 14088 1
+ 607 14069
+ 592 14092
+ 783 14074
+ 814 14094
= 14095 1037
spec 2146 621 2147
refl 14093
law 14098
subst 14096 14092 14019 14097 14099
spec 2164 14069 2165
subst 14091 14093 14020 14100 14101
refl 14087
law 14103
subst 14090 14086 14020 14102 14104
spec 2164 14070 2165
subst 14085 14087 14021 14105 14106
refl 14081
law 14108
subst 14084 14080 14021 14107 14109
spec 2206 14071 2207
subst 14079 14081 14022 14110 14111
+ 621 13856
+ 607 14113
+ 576 13866
+ 783 14115
= 14116 2129
= 14115 1
+ 621 13855
+ 578 14119
+ 576 13865
+ 809 14121
= 14122 841
= 14121 1
+ 621 13854
+ 592 14125
+ 576 13864
+ 814 14127
= 14128 1037
= 14127 1
+ 621 605
+ 592 14131
+ 576 816
+ 814 14133
= 14134 1037
spec 3538 605 3539
refl 14132
law 14137
subst 14135 14131 14069 14136 14138
spec 3546 605 3553
subst 14130 14132 14070 14139 14140
refl 14126
law 14142
subst 14129 14125 14070 14141 14143
spec 3546 13854 3553
subst 14124 14126 14071 14144 14145
refl 14120
law 14147
subst 14123 14119 14071 14146 14148
+ 576 841
+ 809 3536
= 14150 14151
spec 3551 578 3552
spec 14152 13855 14153
subst 14118 14120 14072 14149 14154
refl 14114
law 14156
subst 14117 14113 14072 14155 14157
spec 13160 13856 13161
subst 14068 14114 14073 14158 14159
subst 14068 14073 14022 14112 14160
refl 14064
law 14162
subst 14067 14063 14022 14161 14163
spec 13170 13856 13171
subst 14018 14064 14023 14164 14165
subst 14018 14023 13980 14062 14166
refl 14014
law 14168
subst 14017 14013 13980 14167 14169
+ 13858 1
+ 815 13168
= 14171 14172
spec 3635 12702 3636
spec 14173 13856 14174
subst 13977 14014 13981 14170 14175
subst 13977 13981 13943 14012 14176
refl 13973
law 14178
subst 13976 13972 13943 14177 14179
+ 13859 1
+ 780 14171
= 14181 14182
spec 3030 13848 3031
spec 14183 13856 14184
subst 13940 13973 13944 14180 14185
subst 13940 13944 13906 13971 14186
refl 13936
law 14188
subst 13939 13935 13906 14187 14189
+ 13860 1
+ 780 14181
= 14191 14192
spec 3030 13849 3031
spec 14193 13856 14194
subst 13903 13936 13907 14190 14195
subst 13903 13907 13895 13934 14196
refl 13899
law 14198
subst 13902 13898 13895 14197 14199
+ 13861 1
+ 814 14191
= 14201 14202
spec 3716 13850 3717
spec 14203 13856 14204
subst 13894 13899 13896 14200 14205
subst 13894 13896 13882 13897 14206
refl 13890
law 14208
subst 13893 13889 13882 14207 14209
+ 13862 1
+ 814 14201
= 14211 14212
spec 3716 13851 3717
spec 14213 13856 14214
subst 13881 13890 13883 14210 14215
subst 13881 13883 13869 13888 14216
refl 13877
law 14218
subst 13880 13876 13869 14217 14219
+ 13863 1
+ 811 14211
= 14221 14222
spec 3670 13852 3671
spec 14223 13856 14224
subst 13868 13877 13870 14220 14225
subst 13868 13870 12712 13875 14226
+ 13853 12694
+ 13863 547
= 14229 14221
= 547 1
* 8030 8030
* 8038 8038
= 14233 1
+ 578 592
+ 14235 13854
+ 809 814
+ 14237 1
= 14238 13885
spec 3687 592 3688
spec 14239 13854 14240
* 4640 8030
* 8029 8030
+ 14242 14243
* 8036 8038
* 8037 8038
+ 14245 14246
= 14247 1
+ 14235 14243
+ 14237 14246
= 14250 14238
= 14246 1
* 8029 4640
* 8029 8029
+ 14253 14254
* 8037 8036
* 8037 8037
+ 14256 14257
= 14258 1
+ 592 14254
+ 814 14257
= 14261 1037
= 14257 1
* 5 8460
* 17 8462
= 14265 67
refl 14264
law 14267
subst 14266 8460 593 8474 14268
spec 8994 8029 8995
subst 14263 14264 605 14269 14270
refl 14260
law 14272
subst 14262 14254 605 14271 14273
+ 1 14257
= 14258 14275
= 14256 1
* 5 581
* 17 762
= 14279 1
* 61 580
spec 4054 580 4055
* 56 580
* 66 761
* 1 761
= 14284 14285
refl 14283
law 14287
subst 14286 56 61 4062 14288
= 1 14284
spec 81 580 4067
subst 14290 14283 14278 14291 14288
subst 14280 14283 14281 14289 14292
subst 14280 14281 592 14282 14293
* 5 8490
* 17 8492
= 14296 67
refl 14295
law 14298
subst 14297 8490 581 8543 14299
spec 8994 4640 8995
subst 14277 14295 14278 14300 14301
subst 14277 14278 592 14294 14302
refl 14255
law 14304
subst 14276 14253 592 14303 14305
subst 14259 14260 13854 14274 14306
* 8037 8226
+ 14256 8992
= 14308 14309
spec 9083 4640 9084
spec 14310 8029 14311
subst 14252 14255 13854 14307 14312
refl 14249
law 14314
subst 14251 14243 13854 14313 14315
+ 1 14246
= 14247 14317
= 14245 1
* 4640 4640
* 4640 8029
+ 14320 14321
* 8036 8036
* 8036 8037
+ 14323 14324
= 14325 1
+ 578 14321
+ 809 14324
= 14328 841
= 14324 1
* 1 8256
* 5 8258
= 14332 56
refl 14331
law 14334
subst 14333 8256 591 8313 14335
spec 9229 8029 9230
subst 14330 14331 592 14336 14337
refl 14327
law 14339
subst 14329 14321 592 14338 14340
+ 1 14324
= 14325 14342
= 14323 1
* 1 8346
* 5 8348
= 14346 56
refl 14345
law 14348
subst 14347 8346 577 8401 14349
spec 9229 4640 9230
subst 14344 14345 578 14350 14351
refl 14322
law 14353
subst 14343 14320 578 14352 14354
subst 14326 14327 14235 14341 14355
* 8036 8226
+ 14323 9227
= 14357 14358
spec 9272 4640 9273
spec 14359 8029 14360
subst 14319 14322 14235 14356 14361
refl 14244
law 14363
subst 14318 14242 14235 14362 14364
subst 14248 14249 14236 14316 14365
spec 9335 8030 9342
subst 14234 14244 14236 14366 14367
subst 14234 14236 13856 14241 14368
* 8030 662
* 8038 546
= 14371 9333
refl 14370
law 14373
subst 14372 662 8030 8694 14374
= 547 8698
refl 12694
law 14377
subst 14376 662 8030 8694 14378
subst 14231 14370 14232 14375 14379
subst 14231 14232 13856 14369 14380
refl 14228
law 14382
subst 14230 12694 13856 14381 14383
+ 1 547
= 548 14385
= 544 1
* 8028 8028
* 8035 8035
= 14389 1
+ 592 602
+ 585 14391
+ 592 13849
+ 14392 14393
+ 814 780
+ 811 14395
+ 814 13859
+ 14396 14397
= 14398 1
+ 14391 14393
+ 585 14400
+ 14395 14397
+ 811 14402
= 14403 918
= 14402 1
+ 602 14393
+ 592 14406
+ 780 14397
+ 814 14408
= 14409 1037
spec 1667 13849 1677
refl 14407
law 14412
subst 14410 14406 13851 14411 14413
+ 14395 1
= 14415 1666
spec 3716 602 3717
spec 14416 14393 14417
subst 14405 14407 13852 14414 14418
refl 14401
law 14420
subst 14404 14400 13852 14419 14421
+ 14396 1
+ 811 14415
= 14423 14424
spec 3670 14391 3671
spec 14425 14393 14426
subst 14399 14401 13853 14422 14427
* 8025 8028
* 8027 8028
+ 14429 14430
* 8032 8035
* 8034 8035
+ 14432 14433
= 14434 1
+ 14392 14430
+ 14396 14433
= 14437 14423
= 14433 1
+ 603 607
+ 592 14440
+ 602 12701
+ 14441 14442
+ 815 783
+ 814 14444
+ 780 12721
+ 14445 14446
= 14447 1
+ 14440 14442
+ 592 14449
+ 14444 14446
+ 814 14451
= 14452 1037
= 14451 1
+ 602 12702
+ 603 14455
+ 815 1665
+ 780 1876
= 14457 14458
spec 3244 602 3245
spec 14459 12702 14460
+ 607 14442
+ 603 14462
+ 783 14446
+ 815 14464
= 14465 1876
spec 6609 12701 6610
refl 14463
law 14468
subst 14466 14462 14455 14467 14469
+ 14444 1
= 14471 2154
spec 3635 607 3636
spec 14472 14442 14473
subst 14454 14463 14456 14470 14474
subst 14454 14456 13849 14461 14475
refl 14450
law 14477
subst 14453 14449 13849 14476 14478
+ 14445 1
+ 814 14471
= 14480 14481
spec 3716 14440 3717
spec 14482 14442 14483
subst 14448 14450 14393 14479 14484
* 8026 8028
* 4594 8028
+ 14486 14487
* 8033 8035
* 609 8035
+ 14489 14490
= 14491 1
+ 14441 14487
+ 14445 14490
= 14494 14480
= 14490 1
* 4594 8025
* 4594 8027
+ 14497 14498
* 609 8032
* 609 8034
+ 14500 14501
= 14502 1
+ 602 14498
+ 780 14501
= 14505 1665
= 14501 1
* 4594 8026
+ 14508 4636
* 609 8033
* 609 609
+ 14510 14511
= 14512 1
+ 607 4636
+ 783 14511
= 14515 2129
= 14511 1
subst 14517 4600 621 4635 4637
refl 14514
law 14519
subst 14516 4636 621 14518 14520
+ 1 14511
= 14512 14522
= 14510 1
* 188 8026
* 99 14525
* 194 8033
* 114 14527
= 14528 520
= 14527 1
* 5 6956
* 17 6958
= 14532 67
refl 14531
law 14534
subst 14533 6956 597 6984 14535
* 4706 609
spec 4711 609 4712
* 223 609
* 340 818
= 14540 5481
refl 14539
law 14542
subst 14541 223 4706 4718 14543
= 1 14540
spec 4725 609 4726
subst 14545 14539 14525 14546 14543
subst 14530 14539 14537 14544 14547
subst 14530 14537 14531 14538 14548
subst 14530 14531 7412 14536 14549
refl 14526
law 14551
subst 14529 14525 7412 14550 14552
spec 4608 8026 4611
subst 14524 14526 7413 14553 14554
subst 14524 7413 607 7441 14555
refl 14509
law 14557
subst 14523 14508 607 14556 14558
subst 14513 14514 12701 14521 14559
* 609 8737
+ 14510 4606
= 14561 14562
spec 8234 8026 8235
spec 14563 4594 14564
subst 14507 14509 12701 14560 14565
refl 14504
law 14567
subst 14506 14498 12701 14566 14568
+ 1 14501
= 14502 14570
= 14500 1
* 188 8025
* 99 14573
* 194 8032
* 114 14575
= 14576 520
= 14575 1
* 1 7523
* 5 7525
= 14580 56
refl 14579
law 14582
subst 14581 7523 600 7554 14583
* 4834 613
spec 4836 613 4837
* 231 613
* 255 785
= 14588 4984
refl 14587
law 14590
subst 14589 231 4834 4842 14591
= 1 14588
spec 4849 613 4850
subst 14593 14587 14573 14594 14591
subst 14578 14587 14585 14592 14595
subst 14578 14585 14579 14586 14596
subst 14578 14579 6819 14584 14597
refl 14574
law 14599
subst 14577 14573 6819 14598 14600
spec 4608 8025 4611
subst 14572 14574 6820 14601 14602
subst 14572 6820 602 6849 14603
refl 14499
law 14605
subst 14571 14497 602 14604 14606
subst 14503 14504 14442 14569 14607
* 609 8710
+ 14500 4606
= 14609 14610
spec 8234 8025 8235
spec 14611 8027 14612
subst 14496 14499 14442 14608 14613
refl 14493
law 14615
subst 14495 14487 14442 14614 14616
+ 1 14490
= 14491 14618
= 14489 1
* 8026 8025
* 8026 8027
+ 14621 14622
* 8033 8032
* 8033 8034
+ 14624 14625
= 14626 1
+ 592 14622
+ 814 14625
= 14629 1037
= 14625 1
* 8026 8026
* 8026 4594
+ 14632 14633
* 8033 8033
* 8033 609
+ 14635 14636
= 14637 1
+ 603 14633
+ 815 14636
= 14640 1876
= 14636 1
* 5 9193
* 17 9195
= 14644 67
refl 14643
law 14646
subst 14645 9193 598 9223 14647
spec 8319 4594 8320
subst 14642 14643 607 14648 14649
refl 14639
law 14651
subst 14641 14633 607 14650 14652
+ 1 14636
= 14637 14654
= 14635 1
* 5 9239
* 17 9241
= 14658 67
refl 14657
law 14660
subst 14659 9239 589 9253 14661
spec 8319 8026 8320
subst 14656 14657 603 14662 14663
refl 14634
law 14665
subst 14655 14632 603 14664 14666
subst 14638 14639 14440 14653 14667
* 8033 8737
+ 14635 8317
= 14669 14670
spec 8421 8026 8422
spec 14671 4594 14672
subst 14631 14634 14440 14668 14673
refl 14628
law 14675
subst 14630 14622 14440 14674 14676
+ 1 14625
= 14626 14678
= 14624 1
* 5 9283
* 17 9285
= 14682 67
refl 14681
law 14684
subst 14683 9283 581 9313 14685
spec 8319 8025 8320
subst 14680 14681 14278 14686 14687
subst 14680 14278 592 14294 14688
refl 14623
law 14690
subst 14679 14621 592 14689 14691
subst 14627 14628 14441 14677 14692
* 8033 8710
+ 14624 8317
= 14694 14695
spec 8421 8025 8422
spec 14696 8027 14697
subst 14620 14623 14441 14693 14698
refl 14488
law 14700
subst 14619 14486 14441 14699 14701
subst 14492 14493 14443 14617 14702
spec 8432 8028 8439
subst 14439 14488 14443 14703 14704
subst 14439 14443 14393 14485 14705
refl 14436
law 14707
subst 14438 14430 14393 14706 14708
+ 1 14433
= 14434 14710
= 14432 1
* 8025 8025
* 8025 8027
+ 14713 14714
* 8032 8032
* 8032 8034
+ 14716 14717
= 14718 1
+ 585 14714
+ 811 14717
= 14721 918
= 14717 1
* 8025 8026
* 8025 4594
+ 14724 14725
* 8032 8033
* 8032 609
+ 14727 14728
= 14729 1
+ 592 14725
+ 814 14728
= 14732 1037
= 14728 1
* 1 8933
* 5 8935
= 14736 56
refl 14735
law 14738
subst 14737 8933 601 8988 14739
spec 8480 4594 8481
subst 14734 14735 602 14740 14741
refl 14731
law 14743
subst 14733 14725 602 14742 14744
+ 1 14728
= 14729 14746
= 14727 1
* 1 9004
* 5 9006
= 14750 56
refl 14749
law 14752
subst 14751 9004 591 9064 14753
spec 8480 8026 8481
subst 14748 14749 592 14754 14755
refl 14726
law 14757
subst 14747 14724 592 14756 14758
subst 14730 14731 14391 14745 14759
* 8032 8737
+ 14727 8478
= 14761 14762
spec 8562 8026 8563
spec 14763 4594 14764
subst 14723 14726 14391 14760 14765
refl 14720
law 14767
subst 14722 14714 14391 14766 14768
+ 1 14717
= 14718 14770
= 14716 1
* 1 9111
* 5 9113
= 14774 56
refl 14773
law 14776
subst 14775 9111 584 9148 14777
spec 8480 8025 8481
subst 14772 14773 585 14778 14779
refl 14715
law 14781
subst 14771 14713 585 14780 14782
subst 14719 14720 14392 14769 14783
* 8032 8710
+ 14716 8478
= 14785 14786
spec 8562 8025 8563
spec 14787 8027 14788
subst 14712 14715 14392 14784 14789
refl 14431
law 14791
subst 14711 14429 14392 14790 14792
subst 14435 14436 14394 14709 14793
spec 8573 8028 8580
subst 14390 14431 14394 14794 14795
subst 14390 14394 13853 14428 14796
* 8028 667
* 8035 543
= 14799 8571
refl 14798
law 14801
subst 14800 667 8028 8847 14802
= 544 9352
refl 12693
law 14805
subst 14804 667 8028 8847 14806
subst 14387 14798 14388 14803 14807
subst 14387 14388 13853 14797 14808
refl 12695
law 14810
subst 14386 12693 13853 14809 14811
subst 13847 14228 13857 14384 14812
subst 13847 13857 12712 14227 14813
refl 12699
law 14815
subst 13846 12695 12712 14814 14816
subst 12700 13273 12720 13844 14817
subst 12700 12720 9392 13272 14818
+ 12699 11747
refl 14820
law 14821
subst 12692 12699 9392 14819 14822
subst 574 11748 9403 12690 14823
subst 574 9403 653 11744 14824
subst 574 653 714 9374 14825
subst 537 0 17 541 14826
subst 480 0 189 484 14827
subst 402 0 186 407 14828
intro 14829
mp 317 310 310
mp 318 14830 14831
mp 293 310 14832
intro 14833
+ 260 654
+ 14835 416
* 14836 14836
+ 48 332
+ 14838 423
* 14839 14839
+ 14837 14840
+ 224 226
+ 493 14842
* 186 14843
+ 494 214
+ 498 14845
* 0 14846
+ 14844 14847
* 14848 14843
* 0 14843
* 186 14846
+ 14850 14851
* 14852 14846
+ 14849 14853
+ 14841 14854
+ 456 252
+ 14856 453
* 513 14857
+ 6830 408
+ 14859 464
* 519 14860
+ 14858 14861
+ 14855 14862
* 14839 14836
* 14836 14839
+ 14864 14865
* 14852 14843
* 14848 14846
+ 14867 14868
+ 14866 14869
* 519 14857
* 513 14860
+ 14871 14872
+ 14870 14873
= 14863 14874
= 1 114
refl 99
law 14877
subst 14876 99 0 310 14878
+ 511 654
+ 14880 416
* 14881 14881
+ 517 332
+ 14883 423
* 14884 14884
+ 14882 14885
+ 553 226
+ 493 14887
* 186 14888
+ 549 214
+ 498 14890
* 0 14891
+ 14889 14892
* 14893 14888
* 0 14888
* 186 14891
+ 14895 14896
* 14897 14891
+ 14894 14898
+ 14886 14899
+ 517 252
+ 14901 453
* 513 14902
+ 706 654
+ 14904 464
* 519 14905
+ 14903 14906
+ 14900 14907
= 14908 1
* 17 597
* 1 14910
* 17 600
* 1 14912
* 5 14910
* 5 14912
* 17 610
* 17 14916
* 17 614
* 17 14918
* 17 617
* 17 14920
* 17 266
* 17 14922
+ 14921 14923
+ 14919 14924
+ 14919 14925
+ 14917 14926
+ 14915 14927
+ 14915 14928
+ 14914 14929
+ 14914 14930
+ 606 14931
+ 605 14932
+ 604 14933
+ 604 14934
+ 603 14935
+ 14913 14936
+ 14913 14937
+ 14911 14938
+ 14911 14939
+ 596 14940
+ 596 14941
+ 594 14942
+ 594 14943
+ 592 14944
+ 592 14945
+ 592 14946
+ 592 14947
+ 590 14948
+ 590 14949
+ 588 14950
+ 585 14951
+ 582 14952
+ 582 14953
+ 578 14954
+ 517 215
+ 14956 661
+ 655 450
+ 14958 666
* 14957 14959
* 14959 14957
+ 14960 14961
+ 549 120
+ 671 14963
* 0 14964
+ 568 234
+ 675 14966
* 194 14967
+ 14965 14968
* 14969 14964
* 194 14964
* 0 14967
+ 14971 14972
* 14973 14967
+ 14970 14974
+ 14962 14975
+ 517 253
+ 14977 697
* 691 14978
* 17 0
+ 14980 450
+ 14981 710
* 705 14982
+ 14979 14983
+ 14976 14984
* 14884 14881
* 14881 14884
+ 14986 14987
* 14897 14888
* 14893 14891
+ 14989 14990
+ 14988 14991
* 519 14902
* 513 14905
+ 14993 14994
+ 14992 14995
= 1 14996
= 14996 1
+ 14919 14919
+ 14915 14999
+ 14915 15000
+ 14914 15001
+ 14914 15002
+ 604 15003
+ 604 15004
+ 14913 15005
+ 14913 15006
+ 14911 15007
+ 14911 15008
+ 596 15009
+ 596 15010
+ 594 15011
+ 594 15012
+ 590 15013
+ 590 15014
+ 582 15015
+ 582 15016
+ 14917 14924
+ 606 15018
+ 605 15019
+ 603 15020
+ 592 15021
+ 592 15022
+ 592 15023
+ 592 15024
+ 588 15025
+ 585 15026
+ 578 15027
+ 15017 15028
* 99 775
* 5 15030
* 99 778
* 5 15032
* 17 15030
* 17 15032
* 99 786
* 99 15036
+ 15037 15037
+ 15035 15038
+ 15035 15039
+ 15034 15040
+ 15034 15041
+ 782 15042
+ 782 15043
+ 15033 15044
+ 15033 15045
+ 15031 15046
+ 15031 15047
+ 774 15048
+ 774 15049
+ 770 15050
+ 770 15051
+ 767 15052
+ 767 15053
+ 763 15054
+ 763 15055
* 99 819
* 99 15057
* 99 822
* 99 15059
* 99 376
* 99 15061
+ 15060 15062
+ 15058 15063
+ 817 15064
+ 816 15065
+ 815 15066
+ 814 15067
+ 814 15068
+ 814 15069
+ 814 15070
+ 813 15071
+ 811 15072
+ 809 15073
+ 15056 15074
= 15075 1
+ 578 14953
+ 582 15077
spec 845 14953 857
+ 15016 15028
+ 582 15080
+ 15055 15074
+ 763 15082
= 15083 843
= 15082 1
+ 578 14952
+ 582 15086
spec 845 14952 857
+ 15015 15028
+ 582 15089
+ 15054 15074
+ 763 15091
= 15092 843
= 15091 1
+ 588 14949
+ 585 15095
+ 578 15096
+ 590 15097
+ 15037 15063
+ 15037 15099
+ 15058 15100
+ 15035 15101
+ 15035 15102
+ 15034 15103
+ 15034 15104
+ 817 15105
+ 816 15106
+ 782 15107
+ 782 15108
+ 815 15109
+ 15033 15110
+ 15033 15111
+ 15031 15112
+ 15031 15113
+ 774 15114
+ 774 15115
+ 770 15116
+ 770 15117
+ 814 15118
+ 814 15119
+ 814 15120
+ 814 15121
+ 767 15122
+ 813 15123
+ 811 15124
+ 809 15125
+ 767 15126
= 15127 1
+ 590 15096
+ 578 15129
+ 767 15125
+ 809 15131
= 15132 841
= 15131 1
+ 590 15095
+ 585 15135
+ 767 15124
+ 811 15137
= 15138 918
spec 924 14949 935
refl 15136
law 15141
subst 15139 15135 14951 15140 15142
spec 942 15095 943
subst 15134 15136 14952 15143 15144
refl 15130
law 15146
subst 15133 15129 14952 15145 15147
spec 951 15096 952
subst 15128 15130 15086 15148 15149
+ 15014 15028
+ 590 15151
+ 15053 15074
+ 767 15153
= 15154 922
= 15153 1
+ 588 14948
+ 585 15157
+ 578 15158
+ 590 15159
+ 813 15122
+ 811 15161
+ 809 15162
+ 767 15163
= 15164 1
+ 590 15158
+ 578 15166
+ 767 15162
+ 809 15168
= 15169 841
= 15168 1
+ 590 15157
+ 585 15172
+ 767 15161
+ 811 15174
= 15175 918
spec 924 14948 935
refl 15173
law 15178
subst 15176 15172 15095 15177 15179
spec 942 15157 943
subst 15171 15173 15096 15180 15181
refl 15167
law 15183
subst 15170 15166 15096 15182 15184
spec 951 15158 952
subst 15165 15167 15097 15185 15186
+ 15013 15028
+ 590 15188
+ 15052 15074
+ 767 15190
= 15191 922
= 15190 1
+ 592 14943
+ 592 15194
+ 592 15195
+ 592 15196
+ 588 15197
+ 585 15198
+ 578 15199
+ 594 15200
+ 814 15117
+ 814 15202
+ 814 15203
+ 814 15204
+ 813 15205
+ 811 15206
+ 809 15207
+ 770 15208
= 15209 1
+ 594 15199
+ 578 15211
+ 770 15207
+ 809 15213
= 15214 841
= 15213 1
+ 594 15198
+ 585 15217
+ 770 15206
+ 811 15219
= 15220 918
= 15219 1
+ 594 15197
+ 588 15223
+ 770 15205
+ 813 15225
= 15226 920
= 15225 1
+ 594 15196
+ 592 15229
+ 770 15204
+ 814 15231
= 15232 1037
= 15231 1
+ 594 15195
+ 592 15235
+ 770 15203
+ 814 15237
= 15238 1037
= 15237 1
+ 594 15194
+ 592 15241
+ 770 15202
+ 814 15243
= 15244 1037
spec 1054 14943 1064
refl 15242
law 15247
subst 15245 15241 14945 15246 15248
spec 1054 15194 1064
subst 15240 15242 14946 15249 15250
refl 15236
law 15252
subst 15239 15235 14946 15251 15253
spec 1054 15195 1064
subst 15234 15236 14947 15254 15255
refl 15230
law 15257
subst 15233 15229 14947 15256 15258
spec 1054 15196 1064
subst 15228 15230 14948 15259 15260
refl 15224
law 15262
subst 15227 15223 14948 15261 15263
spec 1086 15197 1087
subst 15222 15224 15157 15264 15265
refl 15218
law 15267
subst 15221 15217 15157 15266 15268
spec 1095 15198 1096
subst 15216 15218 15158 15269 15270
refl 15212
law 15272
subst 15215 15211 15158 15271 15273
spec 1104 15199 1105
subst 15210 15212 15159 15274 15275
+ 15012 15028
+ 594 15277
+ 15051 15074
+ 770 15279
= 15280 1052
= 15279 1
+ 592 14942
+ 592 15283
+ 592 15284
+ 592 15285
+ 588 15286
+ 585 15287
+ 578 15288
+ 594 15289
+ 814 15116
+ 814 15291
+ 814 15292
+ 814 15293
+ 813 15294
+ 811 15295
+ 809 15296
+ 770 15297
= 15298 1
+ 594 15288
+ 578 15300
+ 770 15296
+ 809 15302
= 15303 841
= 15302 1
+ 594 15287
+ 585 15306
+ 770 15295
+ 811 15308
= 15309 918
= 15308 1
+ 594 15286
+ 588 15312
+ 770 15294
+ 813 15314
= 15315 920
= 15314 1
+ 594 15285
+ 592 15318
+ 770 15293
+ 814 15320
= 15321 1037
= 15320 1
+ 594 15284
+ 592 15324
+ 770 15292
+ 814 15326
= 15327 1037
= 15326 1
+ 594 15283
+ 592 15330
+ 770 15291
+ 814 15332
= 15333 1037
spec 1054 14942 1064
refl 15331
law 15336
subst 15334 15330 15194 15335 15337
spec 1054 15283 1064
subst 15329 15331 15195 15338 15339
refl 15325
law 15341
subst 15328 15324 15195 15340 15342
spec 1054 15284 1064
subst 15323 15325 15196 15343 15344
refl 15319
law 15346
subst 15322 15318 15196 15345 15347
spec 1054 15285 1064
subst 15317 15319 15197 15348 15349
refl 15313
law 15351
subst 15316 15312 15197 15350 15352
spec 1086 15286 1087
subst 15311 15313 15198 15353 15354
refl 15307
law 15356
subst 15310 15306 15198 15355 15357
spec 1095 15287 1096
subst 15305 15307 15199 15358 15359
refl 15301
law 15361
subst 15304 15300 15199 15360 15362
spec 1104 15288 1105
subst 15299 15301 15200 15363 15364
+ 15011 15028
+ 594 15366
+ 15050 15074
+ 770 15368
= 15369 1052
= 15368 1
+ 592 14941
+ 592 15372
+ 592 15373
+ 592 15374
+ 588 15375
+ 585 15376
+ 578 15377
+ 596 15378
+ 814 15115
+ 814 15380
+ 814 15381
+ 814 15382
+ 813 15383
+ 811 15384
+ 809 15385
+ 774 15386
= 15387 1
+ 596 15377
+ 578 15389
+ 774 15385
+ 809 15391
= 15392 841
= 15391 1
+ 596 15376
+ 585 15395
+ 774 15384
+ 811 15397
= 15398 918
= 15397 1
+ 596 15375
+ 588 15401
+ 774 15383
+ 813 15403
= 15404 920
= 15403 1
+ 596 15374
+ 592 15407
+ 774 15382
+ 814 15409
= 15410 1037
= 15409 1
+ 596 15373
+ 592 15413
+ 774 15381
+ 814 15415
= 15416 1037
= 15415 1
+ 596 15372
+ 592 15419
+ 774 15380
+ 814 15421
= 15422 1037
spec 1258 14941 1269
refl 15420
law 15425
subst 15423 15419 15283 15424 15426
spec 1258 15372 1269
subst 15418 15420 15284 15427 15428
refl 15414
law 15430
subst 15417 15413 15284 15429 15431
spec 1258 15373 1269
subst 15412 15414 15285 15432 15433
refl 15408
law 15435
subst 15411 15407 15285 15434 15436
spec 1258 15374 1269
subst 15406 15408 15286 15437 15438
refl 15402
law 15440
subst 15405 15401 15286 15439 15441
spec 1291 15375 1292
subst 15400 15402 15287 15442 15443
refl 15396
law 15445
subst 15399 15395 15287 15444 15446
spec 1300 15376 1301
subst 15394 15396 15288 15447 15448
refl 15390
law 15450
subst 15393 15389 15288 15449 15451
spec 1309 15377 1310
subst 15388 15390 15289 15452 15453
+ 15010 15028
+ 596 15455
+ 15049 15074
+ 774 15457
= 15458 1256
= 15457 1
+ 592 14940
+ 592 15461
+ 592 15462
+ 592 15463
+ 588 15464
+ 585 15465
+ 578 15466
+ 596 15467
+ 814 15114
+ 814 15469
+ 814 15470
+ 814 15471
+ 813 15472
+ 811 15473
+ 809 15474
+ 774 15475
= 15476 1
+ 596 15466
+ 578 15478
+ 774 15474
+ 809 15480
= 15481 841
= 15480 1
+ 596 15465
+ 585 15484
+ 774 15473
+ 811 15486
= 15487 918
= 15486 1
+ 596 15464
+ 588 15490
+ 774 15472
+ 813 15492
= 15493 920
= 15492 1
+ 596 15463
+ 592 15496
+ 774 15471
+ 814 15498
= 15499 1037
= 15498 1
+ 596 15462
+ 592 15502
+ 774 15470
+ 814 15504
= 15505 1037
= 15504 1
+ 596 15461
+ 592 15508
+ 774 15469
+ 814 15510
= 15511 1037
spec 1258 14940 1269
refl 15509
law 15514
subst 15512 15508 15372 15513 15515
spec 1258 15461 1269
subst 15507 15509 15373 15516 15517
refl 15503
law 15519
subst 15506 15502 15373 15518 15520
spec 1258 15462 1269
subst 15501 15503 15374 15521 15522
refl 15497
law 15524
subst 15500 15496 15374 15523 15525
spec 1258 15463 1269
subst 15495 15497 15375 15526 15527
refl 15491
law 15529
subst 15494 15490 15375 15528 15530
spec 1291 15464 1292
subst 15489 15491 15376 15531 15532
refl 15485
law 15534
subst 15488 15484 15376 15533 15535
spec 1300 15465 1301
subst 15483 15485 15377 15536 15537
refl 15479
law 15539
subst 15482 15478 15377 15538 15540
spec 1309 15466 1310
subst 15477 15479 15378 15541 15542
+ 15009 15028
+ 596 15544
+ 15048 15074
+ 774 15546
= 15547 1256
= 15546 1
+ 592 14939
+ 592 15550
+ 592 15551
+ 592 15552
+ 588 15553
+ 585 15554
+ 578 15555
+ 14911 15556
+ 814 15113
+ 814 15558
+ 814 15559
+ 814 15560
+ 813 15561
+ 811 15562
+ 809 15563
+ 15031 15564
= 15565 1
+ 14911 15555
+ 578 15567
+ 15031 15563
+ 809 15569
= 15570 841
= 15569 1
+ 14911 15554
+ 585 15573
+ 15031 15562
+ 811 15575
= 15576 918
= 15575 1
+ 14911 15553
+ 588 15579
+ 15031 15561
+ 813 15581
= 15582 920
= 15581 1
+ 14911 15552
+ 592 15585
+ 15031 15560
+ 814 15587
= 15588 1037
= 15587 1
+ 14911 15551
+ 592 15591
+ 15031 15559
+ 814 15593
= 15594 1037
= 15593 1
+ 14911 15550
+ 592 15597
+ 15031 15558
+ 814 15599
= 15600 1037
+ 15031 1037
+ 15031 1
+ 814 15603
= 15602 15604
* 114 1464
* 17 15606
+ 15607 8
+ 15607 1
+ 5 15609
= 15608 15610
all 15611
spec 34 14911 310
spec 15612 592 15613
spec 15605 14939 15614
refl 15598
law 15616
subst 15601 15597 15461 15615 15617
spec 15605 15550 15614
subst 15596 15598 15462 15618 15619
refl 15592
law 15621
subst 15595 15591 15462 15620 15622
spec 15605 15551 15614
subst 15590 15592 15463 15623 15624
refl 15586
law 15626
subst 15589 15585 15463 15625 15627
spec 15605 15552 15614
subst 15584 15586 15464 15628 15629
refl 15580
law 15631
subst 15583 15579 15464 15630 15632
+ 15031 920
+ 813 15603
= 15634 15635
spec 15612 588 15613
spec 15636 15553 15637
subst 15578 15580 15465 15633 15638
refl 15574
law 15640
subst 15577 15573 15465 15639 15641
+ 15031 918
+ 811 15603
= 15643 15644
spec 15612 585 15613
spec 15645 15554 15646
subst 15572 15574 15466 15642 15647
refl 15568
law 15649
subst 15571 15567 15466 15648 15650
+ 15031 841
+ 809 15603
= 15652 15653
spec 15612 578 15613
spec 15654 15555 15655
subst 15566 15568 15467 15651 15656
+ 15008 15028
+ 14911 15658
+ 15047 15074
+ 15031 15660
= 15661 15603
= 15660 1
+ 592 14938
+ 592 15664
+ 592 15665
+ 592 15666
+ 588 15667
+ 585 15668
+ 578 15669
+ 14911 15670
+ 814 15112
+ 814 15672
+ 814 15673
+ 814 15674
+ 813 15675
+ 811 15676
+ 809 15677
+ 15031 15678
= 15679 1
+ 14911 15669
+ 578 15681
+ 15031 15677
+ 809 15683
= 15684 841
= 15683 1
+ 14911 15668
+ 585 15687
+ 15031 15676
+ 811 15689
= 15690 918
= 15689 1
+ 14911 15667
+ 588 15693
+ 15031 15675
+ 813 15695
= 15696 920
= 15695 1
+ 14911 15666
+ 592 15699
+ 15031 15674
+ 814 15701
= 15702 1037
= 15701 1
+ 14911 15665
+ 592 15705
+ 15031 15673
+ 814 15707
= 15708 1037
= 15707 1
+ 14911 15664
+ 592 15711
+ 15031 15672
+ 814 15713
= 15714 1037
spec 15605 14938 15614
refl 15712
law 15717
subst 15715 15711 15550 15716 15718
spec 15605 15664 15614
subst 15710 15712 15551 15719 15720
refl 15706
law 15722
subst 15709 15705 15551 15721 15723
spec 15605 15665 15614
subst 15704 15706 15552 15724 15725
refl 15700
law 15727
subst 15703 15699 15552 15726 15728
spec 15605 15666 15614
subst 15698 15700 15553 15729 15730
refl 15694
law 15732
subst 15697 15693 15553 15731 15733
spec 15636 15667 15637
subst 15692 15694 15554 15734 15735
refl 15688
law 15737
subst 15691 15687 15554 15736 15738
spec 15645 15668 15646
subst 15686 15688 15555 15739 15740
refl 15682
law 15742
subst 15685 15681 15555 15741 15743
spec 15654 15669 15655
subst 15680 15682 15556 15744 15745
+ 15007 15028
+ 14911 15747
+ 15046 15074
+ 15031 15749
= 15750 15603
= 15749 1
+ 592 14937
+ 592 15753
+ 592 15754
+ 592 15755
+ 588 15756
+ 585 15757
+ 578 15758
+ 14913 15759
+ 814 15111
+ 814 15761
+ 814 15762
+ 814 15763
+ 813 15764
+ 811 15765
+ 809 15766
+ 15033 15767
= 15768 1
+ 14913 15758
+ 578 15770
+ 15033 15766
+ 809 15772
= 15773 841
= 15772 1
+ 14913 15757
+ 585 15776
+ 15033 15765
+ 811 15778
= 15779 918
= 15778 1
+ 14913 15756
+ 588 15782
+ 15033 15764
+ 813 15784
= 15785 920
= 15784 1
+ 14913 15755
+ 592 15788
+ 15033 15763
+ 814 15790
= 15791 1037
= 15790 1
+ 14913 15754
+ 592 15794
+ 15033 15762
+ 814 15796
= 15797 1037
= 15796 1
+ 14913 15753
+ 592 15800
+ 15033 15761
+ 814 15802
= 15803 1037
+ 15033 1037
+ 15033 1
+ 814 15806
= 15805 15807
* 114 1668
* 17 15809
+ 15810 8
+ 15810 1
+ 5 15812
= 15811 15813
all 15814
spec 34 14913 310
spec 15815 592 15816
spec 15808 14937 15817
refl 15801
law 15819
subst 15804 15800 15664 15818 15820
spec 15808 15753 15817
subst 15799 15801 15665 15821 15822
refl 15795
law 15824
subst 15798 15794 15665 15823 15825
spec 15808 15754 15817
subst 15793 15795 15666 15826 15827
refl 15789
law 15829
subst 15792 15788 15666 15828 15830
spec 15808 15755 15817
subst 15787 15789 15667 15831 15832
refl 15783
law 15834
subst 15786 15782 15667 15833 15835
+ 15033 920
+ 813 15806
= 15837 15838
spec 15815 588 15816
spec 15839 15756 15840
subst 15781 15783 15668 15836 15841
refl 15777
law 15843
subst 15780 15776 15668 15842 15844
+ 15033 918
+ 811 15806
= 15846 15847
spec 15815 585 15816
spec 15848 15757 15849
subst 15775 15777 15669 15845 15850
refl 15771
law 15852
subst 15774 15770 15669 15851 15853
+ 15033 841
+ 809 15806
= 15855 15856
spec 15815 578 15816
spec 15857 15758 15858
subst 15769 15771 15670 15854 15859
+ 15006 15028
+ 14913 15861
+ 15045 15074
+ 15033 15863
= 15864 15806
= 15863 1
+ 592 14936
+ 592 15867
+ 592 15868
+ 592 15869
+ 588 15870
+ 585 15871
+ 578 15872
+ 14913 15873
+ 814 15110
+ 814 15875
+ 814 15876
+ 814 15877
+ 813 15878
+ 811 15879
+ 809 15880
+ 15033 15881
= 15882 1
+ 14913 15872
+ 578 15884
+ 15033 15880
+ 809 15886
= 15887 841
= 15886 1
+ 14913 15871
+ 585 15890
+ 15033 15879
+ 811 15892
= 15893 918
= 15892 1
+ 14913 15870
+ 588 15896
+ 15033 15878
+ 813 15898
= 15899 920
= 15898 1
+ 14913 15869
+ 592 15902
+ 15033 15877
+ 814 15904
= 15905 1037
= 15904 1
+ 14913 15868
+ 592 15908
+ 15033 15876
+ 814 15910
= 15911 1037
= 15910 1
+ 14913 15867
+ 592 15914
+ 15033 15875
+ 814 15916
= 15917 1037
spec 15808 14936 15817
refl 15915
law 15920
subst 15918 15914 15753 15919 15921
spec 15808 15867 15817
subst 15913 15915 15754 15922 15923
refl 15909
law 15925
subst 15912 15908 15754 15924 15926
spec 15808 15868 15817
subst 15907 15909 15755 15927 15928
refl 15903
law 15930
subst 15906 15902 15755 15929 15931
spec 15808 15869 15817
subst 15901 15903 15756 15932 15933
refl 15897
law 15935
subst 15900 15896 15756 15934 15936
spec 15839 15870 15840
subst 15895 15897 15757 15937 15938
refl 15891
law 15940
subst 15894 15890 15757 15939 15941
spec 15848 15871 15849
subst 15889 15891 15758 15942 15943
refl 15885
law 15945
subst 15888 15884 15758 15944 15946
spec 15857 15872 15858
subst 15883 15885 15759 15947 15948
+ 15005 15028
+ 14913 15950
+ 15044 15074
+ 15033 15952
= 15953 15806
= 15952 1
+ 603 14934
+ 592 15956
+ 592 15957
+ 592 15958
+ 592 15959
+ 588 15960
+ 585 15961
+ 578 15962
+ 604 15963
+ 815 15108
+ 814 15965
+ 814 15966
+ 814 15967
+ 814 15968
+ 813 15969
+ 811 15970
+ 809 15971
+ 782 15972
= 15973 1
+ 604 15962
+ 578 15975
+ 782 15971
+ 809 15977
= 15978 841
= 15977 1
+ 604 15961
+ 585 15981
+ 782 15970
+ 811 15983
= 15984 918
= 15983 1
+ 604 15960
+ 588 15987
+ 782 15969
+ 813 15989
= 15990 920
= 15989 1
+ 604 15959
+ 592 15993
+ 782 15968
+ 814 15995
= 15996 1037
= 15995 1
+ 604 15958
+ 592 15999
+ 782 15967
+ 814 16001
= 16002 1037
= 16001 1
+ 604 15957
+ 592 16005
+ 782 15966
+ 814 16007
= 16008 1037
= 16007 1
+ 604 15956
+ 592 16011
+ 782 15965
+ 814 16013
= 16014 1037
spec 1880 14934 1889
refl 16012
law 16017
subst 16015 16011 14936 16016 16018
spec 1896 15956 1897
subst 16010 16012 15867 16019 16020
refl 16006
law 16022
subst 16009 16005 15867 16021 16023
spec 1896 15957 1897
subst 16004 16006 15868 16024 16025
refl 16000
law 16027
subst 16003 15999 15868 16026 16028
spec 1896 15958 1897
subst 15998 16000 15869 16029 16030
refl 15994
law 16032
subst 15997 15993 15869 16031 16033
spec 1896 15959 1897
subst 15992 15994 15870 16034 16035
refl 15988
law 16037
subst 15991 15987 15870 16036 16038
spec 1920 15960 1921
subst 15986 15988 15871 16039 16040
refl 15982
law 16042
subst 15985 15981 15871 16041 16043
spec 1929 15961 1930
subst 15980 15982 15872 16044 16045
refl 15976
law 16047
subst 15979 15975 15872 16046 16048
spec 1938 15962 1939
subst 15974 15976 15873 16049 16050
+ 15004 15028
+ 604 16052
+ 15043 15074
+ 782 16054
= 16055 1878
= 16054 1
+ 603 14933
+ 592 16058
+ 592 16059
+ 592 16060
+ 592 16061
+ 588 16062
+ 585 16063
+ 578 16064
+ 604 16065
+ 815 15107
+ 814 16067
+ 814 16068
+ 814 16069
+ 814 16070
+ 813 16071
+ 811 16072
+ 809 16073
+ 782 16074
= 16075 1
+ 604 16064
+ 578 16077
+ 782 16073
+ 809 16079
= 16080 841
= 16079 1
+ 604 16063
+ 585 16083
+ 782 16072
+ 811 16085
= 16086 918
= 16085 1
+ 604 16062
+ 588 16089
+ 782 16071
+ 813 16091
= 16092 920
= 16091 1
+ 604 16061
+ 592 16095
+ 782 16070
+ 814 16097
= 16098 1037
= 16097 1
+ 604 16060
+ 592 16101
+ 782 16069
+ 814 16103
= 16104 1037
= 16103 1
+ 604 16059
+ 592 16107
+ 782 16068
+ 814 16109
= 16110 1037
= 16109 1
+ 604 16058
+ 592 16113
+ 782 16067
+ 814 16115
= 16116 1037
spec 1880 14933 1889
refl 16114
law 16119
subst 16117 16113 15956 16118 16120
spec 1896 16058 1897
subst 16112 16114 15957 16121 16122
refl 16108
law 16124
subst 16111 16107 15957 16123 16125
spec 1896 16059 1897
subst 16106 16108 15958 16126 16127
refl 16102
law 16129
subst 16105 16101 15958 16128 16130
spec 1896 16060 1897
subst 16100 16102 15959 16131 16132
refl 16096
law 16134
subst 16099 16095 15959 16133 16135
spec 1896 16061 1897
subst 16094 16096 15960 16136 16137
refl 16090
law 16139
subst 16093 16089 15960 16138 16140
spec 1920 16062 1921
subst 16088 16090 15961 16141 16142
refl 16084
law 16144
subst 16087 16083 15961 16143 16145
spec 1929 16063 1930
subst 16082 16084 15962 16146 16147
refl 16078
law 16149
subst 16081 16077 15962 16148 16150
spec 1938 16064 1939
subst 16076 16078 15963 16151 16152
+ 15003 15028
+ 604 16154
+ 15042 15074
+ 782 16156
= 16157 1878
= 16156 1
+ 606 14930
+ 605 16160
+ 603 16161
+ 592 16162
+ 592 16163
+ 592 16164
+ 592 16165
+ 588 16166
+ 585 16167
+ 578 16168
+ 14914 16169
+ 817 15104
+ 816 16171
+ 815 16172
+ 814 16173
+ 814 16174
+ 814 16175
+ 814 16176
+ 813 16177
+ 811 16178
+ 809 16179
+ 15034 16180
= 16181 1
+ 14914 16168
+ 578 16183
+ 15034 16179
+ 809 16185
= 16186 841
= 16185 1
+ 14914 16167
+ 585 16189
+ 15034 16178
+ 811 16191
= 16192 918
= 16191 1
+ 14914 16166
+ 588 16195
+ 15034 16177
+ 813 16197
= 16198 920
= 16197 1
+ 14914 16165
+ 592 16201
+ 15034 16176
+ 814 16203
= 16204 1037
= 16203 1
+ 14914 16164
+ 592 16207
+ 15034 16175
+ 814 16209
= 16210 1037
= 16209 1
+ 14914 16163
+ 592 16213
+ 15034 16174
+ 814 16215
= 16216 1037
= 16215 1
+ 14914 16162
+ 592 16219
+ 15034 16173
+ 814 16221
= 16222 1037
= 16221 1
+ 14914 16161
+ 603 16225
+ 15034 16172
+ 815 16227
= 16228 1876
= 16227 1
+ 14914 16160
+ 605 16231
+ 15034 16171
+ 816 16233
= 16234 2125
+ 15034 2127
+ 15034 1
+ 817 16237
= 16236 16238
* 99 15606
+ 16240 8
+ 16240 1
+ 5 16242
= 16241 16243
all 16244
spec 34 14914 310
spec 16245 606 16246
spec 16239 14930 16247
refl 16232
law 16249
subst 16235 16231 14932 16248 16250
+ 15034 2125
+ 816 16237
= 16252 16253
spec 16245 605 16246
spec 16254 16160 16255
subst 16230 16232 14933 16251 16256
refl 16226
law 16258
subst 16229 16225 14933 16257 16259
+ 15034 1876
+ 815 16237
= 16261 16262
spec 16245 603 16246
spec 16263 16161 16264
subst 16224 16226 16058 16260 16265
refl 16220
law 16267
subst 16223 16219 16058 16266 16268
+ 15034 1037
+ 814 16237
= 16270 16271
spec 16245 592 16246
spec 16272 16162 16273
subst 16218 16220 16059 16269 16274
refl 16214
law 16276
subst 16217 16213 16059 16275 16277
spec 16272 16163 16273
subst 16212 16214 16060 16278 16279
refl 16208
law 16281
subst 16211 16207 16060 16280 16282
spec 16272 16164 16273
subst 16206 16208 16061 16283 16284
refl 16202
law 16286
subst 16205 16201 16061 16285 16287
spec 16272 16165 16273
subst 16200 16202 16062 16288 16289
refl 16196
law 16291
subst 16199 16195 16062 16290 16292
+ 15034 920
+ 813 16237
= 16294 16295
spec 16245 588 16246
spec 16296 16166 16297
subst 16194 16196 16063 16293 16298
refl 16190
law 16300
subst 16193 16189 16063 16299 16301
+ 15034 918
+ 811 16237
= 16303 16304
spec 16245 585 16246
spec 16305 16167 16306
subst 16188 16190 16064 16302 16307
refl 16184
law 16309
subst 16187 16183 16064 16308 16310
+ 15034 841
+ 809 16237
= 16312 16313
spec 16245 578 16246
spec 16314 16168 16315
subst 16182 16184 16065 16311 16316
+ 15002 15028
+ 14914 16318
+ 15041 15074
+ 15034 16320
= 16321 16237
= 16320 1
+ 606 14929
+ 605 16324
+ 603 16325
+ 592 16326
+ 592 16327
+ 592 16328
+ 592 16329
+ 588 16330
+ 585 16331
+ 578 16332
+ 14914 16333
+ 817 15103
+ 816 16335
+ 815 16336
+ 814 16337
+ 814 16338
+ 814 16339
+ 814 16340
+ 813 16341
+ 811 16342
+ 809 16343
+ 15034 16344
= 16345 1
+ 14914 16332
+ 578 16347
+ 15034 16343
+ 809 16349
= 16350 841
= 16349 1
+ 14914 16331
+ 585 16353
+ 15034 16342
+ 811 16355
= 16356 918
= 16355 1
+ 14914 16330
+ 588 16359
+ 15034 16341
+ 813 16361
= 16362 920
= 16361 1
+ 14914 16329
+ 592 16365
+ 15034 16340
+ 814 16367
= 16368 1037
= 16367 1
+ 14914 16328
+ 592 16371
+ 15034 16339
+ 814 16373
= 16374 1037
= 16373 1
+ 14914 16327
+ 592 16377
+ 15034 16338
+ 814 16379
= 16380 1037
= 16379 1
+ 14914 16326
+ 592 16383
+ 15034 16337
+ 814 16385
= 16386 1037
= 16385 1
+ 14914 16325
+ 603 16389
+ 15034 16336
+ 815 16391
= 16392 1876
= 16391 1
+ 14914 16324
+ 605 16395
+ 15034 16335
+ 816 16397
= 16398 2125
spec 16239 14929 16247
refl 16396
law 16401
subst 16399 16395 16160 16400 16402
spec 16254 16324 16255
subst 16394 16396 16161 16403 16404
refl 16390
law 16406
subst 16393 16389 16161 16405 16407
spec 16263 16325 16264
subst 16388 16390 16162 16408 16409
refl 16384
law 16411
subst 16387 16383 16162 16410 16412
spec 16272 16326 16273
subst 16382 16384 16163 16413 16414
refl 16378
law 16416
subst 16381 16377 16163 16415 16417
spec 16272 16327 16273
subst 16376 16378 16164 16418 16419
refl 16372
law 16421
subst 16375 16371 16164 16420 16422
spec 16272 16328 16273
subst 16370 16372 16165 16423 16424
refl 16366
law 16426
subst 16369 16365 16165 16425 16427
spec 16272 16329 16273
subst 16364 16366 16166 16428 16429
refl 16360
law 16431
subst 16363 16359 16166 16430 16432
spec 16296 16330 16297
subst 16358 16360 16167 16433 16434
refl 16354
law 16436
subst 16357 16353 16167 16435 16437
spec 16305 16331 16306
subst 16352 16354 16168 16438 16439
refl 16348
law 16441
subst 16351 16347 16168 16440 16442
spec 16314 16332 16315
subst 16346 16348 16169 16443 16444
+ 15001 15028
+ 14914 16446
+ 15040 15074
+ 15034 16448
= 16449 16237
= 16448 1
+ 606 14928
+ 605 16452
+ 603 16453
+ 592 16454
+ 592 16455
+ 592 16456
+ 592 16457
+ 588 16458
+ 585 16459
+ 578 16460
+ 14915 16461
+ 817 15102
+ 816 16463
+ 815 16464
+ 814 16465
+ 814 16466
+ 814 16467
+ 814 16468
+ 813 16469
+ 811 16470
+ 809 16471
+ 15035 16472
= 16473 1
+ 14915 16460
+ 578 16475
+ 15035 16471
+ 809 16477
= 16478 841
= 16477 1
+ 14915 16459
+ 585 16481
+ 15035 16470
+ 811 16483
= 16484 918
= 16483 1
+ 14915 16458
+ 588 16487
+ 15035 16469
+ 813 16489
= 16490 920
= 16489 1
+ 14915 16457
+ 592 16493
+ 15035 16468
+ 814 16495
= 16496 1037
= 16495 1
+ 14915 16456
+ 592 16499
+ 15035 16467
+ 814 16501
= 16502 1037
= 16501 1
+ 14915 16455
+ 592 16505
+ 15035 16466
+ 814 16507
= 16508 1037
= 16507 1
+ 14915 16454
+ 592 16511
+ 15035 16465
+ 814 16513
= 16514 1037
= 16513 1
+ 14915 16453
+ 603 16517
+ 15035 16464
+ 815 16519
= 16520 1876
= 16519 1
+ 14915 16452
+ 605 16523
+ 15035 16463
+ 816 16525
= 16526 2125
+ 15035 2127
+ 15035 1
+ 817 16529
= 16528 16530
* 99 15809
+ 16532 8
+ 16532 1
+ 5 16534
= 16533 16535
all 16536
spec 34 14915 310
spec 16537 606 16538
spec 16531 14928 16539
refl 16524
law 16541
subst 16527 16523 16324 16540 16542
+ 15035 2125
+ 816 16529
= 16544 16545
spec 16537 605 16538
spec 16546 16452 16547
subst 16522 16524 16325 16543 16548
refl 16518
law 16550
subst 16521 16517 16325 16549 16551
+ 15035 1876
+ 815 16529
= 16553 16554
spec 16537 603 16538
spec 16555 16453 16556
subst 16516 16518 16326 16552 16557
refl 16512
law 16559
subst 16515 16511 16326 16558 16560
+ 15035 1037
+ 814 16529
= 16562 16563
spec 16537 592 16538
spec 16564 16454 16565
subst 16510 16512 16327 16561 16566
refl 16506
law 16568
subst 16509 16505 16327 16567 16569
spec 16564 16455 16565
subst 16504 16506 16328 16570 16571
refl 16500
law 16573
subst 16503 16499 16328 16572 16574
spec 16564 16456 16565
subst 16498 16500 16329 16575 16576
refl 16494
law 16578
subst 16497 16493 16329 16577 16579
spec 16564 16457 16565
subst 16492 16494 16330 16580 16581
refl 16488
law 16583
subst 16491 16487 16330 16582 16584
+ 15035 920
+ 813 16529
= 16586 16587
spec 16537 588 16538
spec 16588 16458 16589
subst 16486 16488 16331 16585 16590
refl 16482
law 16592
subst 16485 16481 16331 16591 16593
+ 15035 918
+ 811 16529
= 16595 16596
spec 16537 585 16538
spec 16597 16459 16598
subst 16480 16482 16332 16594 16599
refl 16476
law 16601
subst 16479 16475 16332 16600 16602
+ 15035 841
+ 809 16529
= 16604 16605
spec 16537 578 16538
spec 16606 16460 16607
subst 16474 16476 16333 16603 16608
+ 15000 15028
+ 14915 16610
+ 15039 15074
+ 15035 16612
= 16613 16529
= 16612 1
+ 606 14927
+ 605 16616
+ 603 16617
+ 592 16618
+ 592 16619
+ 592 16620
+ 592 16621
+ 588 16622
+ 585 16623
+ 578 16624
+ 14915 16625
+ 817 15101
+ 816 16627
+ 815 16628
+ 814 16629
+ 814 16630
+ 814 16631
+ 814 16632
+ 813 16633
+ 811 16634
+ 809 16635
+ 15035 16636
= 16637 1
+ 14915 16624
+ 578 16639
+ 15035 16635
+ 809 16641
= 16642 841
= 16641 1
+ 14915 16623
+ 585 16645
+ 15035 16634
+ 811 16647
= 16648 918
= 16647 1
+ 14915 16622
+ 588 16651
+ 15035 16633
+ 813 16653
= 16654 920
= 16653 1
+ 14915 16621
+ 592 16657
+ 15035 16632
+ 814 16659
= 16660 1037
= 16659 1
+ 14915 16620
+ 592 16663
+ 15035 16631
+ 814 16665
= 16666 1037
= 16665 1
+ 14915 16619
+ 592 16669
+ 15035 16630
+ 814 16671
= 16672 1037
= 16671 1
+ 14915 16618
+ 592 16675
+ 15035 16629
+ 814 16677
= 16678 1037
= 16677 1
+ 14915 16617
+ 603 16681
+ 15035 16628
+ 815 16683
= 16684 1876
= 16683 1
+ 14915 16616
+ 605 16687
+ 15035 16627
+ 816 16689
= 16690 2125
spec 16531 14927 16539
refl 16688
law 16693
subst 16691 16687 16452 16692 16694
spec 16546 16616 16547
subst 16686 16688 16453 16695 16696
refl 16682
law 16698
subst 16685 16681 16453 16697 16699
spec 16555 16617 16556
subst 16680 16682 16454 16700 16701
refl 16676
law 16703
subst 16679 16675 16454 16702 16704
spec 16564 16618 16565
subst 16674 16676 16455 16705 16706
refl 16670
law 16708
subst 16673 16669 16455 16707 16709
spec 16564 16619 16565
subst 16668 16670 16456 16710 16711
refl 16664
law 16713
subst 16667 16663 16456 16712 16714
spec 16564 16620 16565
subst 16662 16664 16457 16715 16716
refl 16658
law 16718
subst 16661 16657 16457 16717 16719
spec 16564 16621 16565
subst 16656 16658 16458 16720 16721
refl 16652
law 16723
subst 16655 16651 16458 16722 16724
spec 16588 16622 16589
subst 16650 16652 16459 16725 16726
refl 16646
law 16728
subst 16649 16645 16459 16727 16729
spec 16597 16623 16598
subst 16644 16646 16460 16730 16731
refl 16640
law 16733
subst 16643 16639 16460 16732 16734
spec 16606 16624 16607
subst 16638 16640 16461 16735 16736
+ 14999 15028
+ 14915 16738
+ 15038 15074
+ 15035 16740
= 16741 16529
= 16740 1
+ 14917 14925
+ 606 16744
+ 605 16745
+ 603 16746
+ 592 16747
+ 592 16748
+ 592 16749
+ 592 16750
+ 588 16751
+ 585 16752
+ 578 16753
+ 14919 16754
+ 15058 15099
+ 817 16756
+ 816 16757
+ 815 16758
+ 814 16759
+ 814 16760
+ 814 16761
+ 814 16762
+ 813 16763
+ 811 16764
+ 809 16765
+ 15037 16766
= 16767 1
+ 14919 16753
+ 578 16769
+ 15037 16765
+ 809 16771
= 16772 841
= 16771 1
+ 14919 16752
+ 585 16775
+ 15037 16764
+ 811 16777
= 16778 918
= 16777 1
+ 14919 16751
+ 588 16781
+ 15037 16763
+ 813 16783
= 16784 920
= 16783 1
+ 14919 16750
+ 592 16787
+ 15037 16762
+ 814 16789
= 16790 1037
= 16789 1
+ 14919 16749
+ 592 16793
+ 15037 16761
+ 814 16795
= 16796 1037
= 16795 1
+ 14919 16748
+ 592 16799
+ 15037 16760
+ 814 16801
= 16802 1037
= 16801 1
+ 14919 16747
+ 592 16805
+ 15037 16759
+ 814 16807
= 16808 1037
= 16807 1
+ 14919 16746
+ 603 16811
+ 15037 16758
+ 815 16813
= 16814 1876
= 16813 1
+ 14919 16745
+ 605 16817
+ 15037 16757
+ 816 16819
= 16820 2125
= 16819 1
+ 14919 16744
+ 606 16823
+ 15037 16756
+ 817 16825
= 16826 2127
+ 15058 1
+ 15037 16828
+ 15037 1
+ 15058 16830
= 16829 16831
* 114 2726
* 114 16833
+ 16834 8
+ 16834 1
+ 5 16836
= 16835 16837
all 16838
spec 34 14919 310
spec 16839 14917 16840
spec 16832 14925 16841
refl 16824
law 16843
subst 16827 16823 14927 16842 16844
+ 15037 2127
+ 817 16830
= 16846 16847
spec 16839 606 16840
spec 16848 16744 16849
subst 16822 16824 16616 16845 16850
refl 16818
law 16852
subst 16821 16817 16616 16851 16853
+ 15037 2125
+ 816 16830
= 16855 16856
spec 16839 605 16840
spec 16857 16745 16858
subst 16816 16818 16617 16854 16859
refl 16812
law 16861
subst 16815 16811 16617 16860 16862
+ 15037 1876
+ 815 16830
= 16864 16865
spec 16839 603 16840
spec 16866 16746 16867
subst 16810 16812 16618 16863 16868
refl 16806
law 16870
subst 16809 16805 16618 16869 16871
+ 15037 1037
+ 814 16830
= 16873 16874
spec 16839 592 16840
spec 16875 16747 16876
subst 16804 16806 16619 16872 16877
refl 16800
law 16879
subst 16803 16799 16619 16878 16880
spec 16875 16748 16876
subst 16798 16800 16620 16881 16882
refl 16794
law 16884
subst 16797 16793 16620 16883 16885
spec 16875 16749 16876
subst 16792 16794 16621 16886 16887
refl 16788
law 16889
subst 16791 16787 16621 16888 16890
spec 16875 16750 16876
subst 16786 16788 16622 16891 16892
refl 16782
law 16894
subst 16785 16781 16622 16893 16895
+ 15037 920
+ 813 16830
= 16897 16898
spec 16839 588 16840
spec 16899 16751 16900
subst 16780 16782 16623 16896 16901
refl 16776
law 16903
subst 16779 16775 16623 16902 16904
+ 15037 918
+ 811 16830
= 16906 16907
spec 16839 585 16840
spec 16908 16752 16909
subst 16774 16776 16624 16905 16910
refl 16770
law 16912
subst 16773 16769 16624 16911 16913
+ 15037 841
+ 809 16830
= 16915 16916
spec 16839 578 16840
spec 16917 16753 16918
subst 16768 16770 16625 16914 16919
+ 14919 15028
+ 14919 16921
+ 15037 15074
+ 15037 16923
= 16924 16830
= 16923 1
+ 14919 15027
+ 578 16927
+ 15037 15073
+ 809 16929
= 16930 841
= 16929 1
+ 14919 15026
+ 585 16933
+ 15037 15072
+ 811 16935
= 16936 918
= 16935 1
+ 14919 15025
+ 588 16939
+ 15037 15071
+ 813 16941
= 16942 920
= 16941 1
+ 14919 15024
+ 592 16945
+ 15037 15070
+ 814 16947
= 16948 1037
= 16947 1
+ 14919 15023
+ 592 16951
+ 15037 15069
+ 814 16953
= 16954 1037
= 16953 1
+ 14919 15022
+ 592 16957
+ 15037 15068
+ 814 16959
= 16960 1037
= 16959 1
+ 14919 15021
+ 592 16963
+ 15037 15067
+ 814 16965
= 16966 1037
= 16965 1
+ 14919 15020
+ 603 16969
+ 15037 15066
+ 815 16971
= 16972 1876
= 16971 1
+ 14919 15019
+ 605 16975
+ 15037 15065
+ 816 16977
= 16978 2125
= 16977 1
+ 14919 15018
+ 606 16981
+ 15037 15064
+ 817 16983
= 16984 2127
spec 16832 14924 16841
refl 16982
law 16987
subst 16985 16981 16744 16986 16988
spec 16848 15018 16849
subst 16980 16982 16745 16989 16990
refl 16976
law 16992
subst 16979 16975 16745 16991 16993
spec 16857 15019 16858
subst 16974 16976 16746 16994 16995
refl 16970
law 16997
subst 16973 16969 16746 16996 16998
spec 16866 15020 16867
subst 16968 16970 16747 16999 17000
refl 16964
law 17002
subst 16967 16963 16747 17001 17003
spec 16875 15021 16876
subst 16962 16964 16748 17004 17005
refl 16958
law 17007
subst 16961 16957 16748 17006 17008
spec 16875 15022 16876
subst 16956 16958 16749 17009 17010
refl 16952
law 17012
subst 16955 16951 16749 17011 17013
spec 16875 15023 16876
subst 16950 16952 16750 17014 17015
refl 16946
law 17017
subst 16949 16945 16750 17016 17018
spec 16875 15024 16876
subst 16944 16946 16751 17019 17020
refl 16940
law 17022
subst 16943 16939 16751 17021 17023
spec 16899 15025 16900
subst 16938 16940 16752 17024 17025
refl 16934
law 17027
subst 16937 16933 16752 17026 17028
spec 16908 15026 16909
subst 16932 16934 16753 17029 17030
refl 16928
law 17032
subst 16931 16927 16753 17031 17033
spec 16917 15027 16918
subst 16926 16928 16754 17034 17035
refl 16922
law 17037
subst 16925 16921 16754 17036 17038
+ 15038 1
+ 15037 16830
= 17040 17041
+ 16834 5
+ 17043 1
= 17044 16835
all 17045
spec 23 14919 310
spec 17046 14919 17047
spec 17042 15028 17048
subst 16743 16922 16755 17039 17049
subst 16743 16755 16625 16920 17050
refl 16739
law 17052
subst 16742 16738 16625 17051 17053
+ 15039 1
+ 15035 17040
= 17055 17056
+ 16532 5
+ 17058 1
= 17059 16533
all 17060
spec 23 14915 310
spec 17061 14999 17062
spec 17057 15028 17063
subst 16615 16739 16626 17054 17064
subst 16615 16626 16461 16737 17065
refl 16611
law 17067
subst 16614 16610 16461 17066 17068
+ 15040 1
+ 15035 17055
= 17070 17071
spec 17061 15000 17062
spec 17072 15028 17073
subst 16451 16611 16462 17069 17074
subst 16451 16462 16333 16609 17075
refl 16447
law 17077
subst 16450 16446 16333 17076 17078
+ 15041 1
+ 15034 17070
= 17080 17081
+ 16240 5
+ 17083 1
= 17084 16241
all 17085
spec 23 14914 310
spec 17086 15001 17087
spec 17082 15028 17088
subst 16323 16447 16334 17079 17089
subst 16323 16334 16169 16445 17090
refl 16319
law 17092
subst 16322 16318 16169 17091 17093
+ 15042 1
+ 15034 17080
= 17095 17096
spec 17086 15002 17087
spec 17097 15028 17098
subst 16159 16319 16170 17094 17099
subst 16159 16170 16065 16317 17100
refl 16155
law 17102
subst 16158 16154 16065 17101 17103
+ 15043 1
+ 782 17095
= 17105 17106
spec 3005 15003 3006
spec 17107 15028 17108
subst 16057 16155 16066 17104 17109
subst 16057 16066 15963 16153 17110
refl 16053
law 17112
subst 16056 16052 15963 17111 17113
+ 15044 1
+ 782 17105
= 17115 17116
spec 3005 15004 3006
spec 17117 15028 17118
subst 15955 16053 15964 17114 17119
subst 15955 15964 15873 16051 17120
refl 15951
law 17122
subst 15954 15950 15873 17121 17123
+ 15045 1
+ 15033 17115
= 17125 17126
+ 15810 5
+ 17128 1
= 17129 15811
all 17130
spec 23 14913 310
spec 17131 15005 17132
spec 17127 15028 17133
subst 15866 15951 15874 17124 17134
subst 15866 15874 15759 15949 17135
refl 15862
law 17137
subst 15865 15861 15759 17136 17138
+ 15046 1
+ 15033 17125
= 17140 17141
spec 17131 15006 17132
spec 17142 15028 17143
subst 15752 15862 15760 17139 17144
subst 15752 15760 15670 15860 17145
refl 15748
law 17147
subst 15751 15747 15670 17146 17148
+ 15047 1
+ 15031 17140
= 17150 17151
+ 15607 5
+ 17153 1
= 17154 15608
all 17155
spec 23 14911 310
spec 17156 15007 17157
spec 17152 15028 17158
subst 15663 15748 15671 17149 17159
subst 15663 15671 15556 15746 17160
refl 15659
law 17162
subst 15662 15658 15556 17161 17163
+ 15048 1
+ 15031 17150
= 17165 17166
spec 17156 15008 17157
spec 17167 15028 17168
subst 15549 15659 15557 17164 17169
subst 15549 15557 15467 15657 17170
refl 15545
law 17172
subst 15548 15544 15467 17171 17173
+ 15049 1
+ 774 17165
= 17175 17176
spec 3080 15009 3081
spec 17177 15028 17178
subst 15460 15545 15468 17174 17179
subst 15460 15468 15378 15543 17180
refl 15456
law 17182
subst 15459 15455 15378 17181 17183
+ 15050 1
+ 774 17175
= 17185 17186
spec 3080 15010 3081
spec 17187 15028 17188
subst 15371 15456 15379 17184 17189
subst 15371 15379 15289 15454 17190
refl 15367
law 17192
subst 15370 15366 15289 17191 17193
+ 15051 1
+ 770 17185
= 17195 17196
spec 3105 15011 3106
spec 17197 15028 17198
subst 15282 15367 15290 17194 17199
subst 15282 15290 15200 15365 17200
refl 15278
law 17202
subst 15281 15277 15200 17201 17203
+ 15052 1
+ 770 17195
= 17205 17206
spec 3105 15012 3106
spec 17207 15028 17208
subst 15193 15278 15201 17204 17209
subst 15193 15201 15159 15276 17210
refl 15189
law 17212
subst 15192 15188 15159 17211 17213
+ 15053 1
+ 767 17205
= 17215 17216
spec 3130 15013 3131
spec 17217 15028 17218
subst 15156 15189 15160 17214 17219
subst 15156 15160 15097 15187 17220
refl 15152
law 17222
subst 15155 15151 15097 17221 17223
+ 15054 1
+ 767 17215
= 17225 17226
spec 3130 15014 3131
spec 17227 15028 17228
subst 15094 15152 15098 17224 17229
subst 15094 15098 15086 15150 17230
refl 15090
law 17232
subst 15093 15089 15086 17231 17233
+ 15055 1
+ 763 17225
= 17235 17236
spec 3155 15015 3156
spec 17237 15028 17238
subst 15085 15090 15087 17234 17239
subst 15085 15087 15077 15088 17240
refl 15081
law 17242
subst 15084 15080 15077 17241 17243
+ 15056 1
+ 763 17235
= 17245 17246
spec 3155 15016 3156
spec 17247 15028 17248
subst 15076 15081 15078 17244 17249
subst 15076 15078 14955 15079 17250
+ 15017 14984
+ 15056 14995
= 17253 17245
= 14995 1
+ 588 15021
+ 585 17256
+ 578 17257
+ 17258 3180
+ 813 15067
+ 811 17260
+ 809 17261
+ 17262 3187
= 17263 1
+ 17257 3180
+ 578 17265
+ 17261 3187
+ 809 17267
= 17268 841
= 17267 1
+ 17256 3180
+ 585 17271
+ 17260 3187
+ 811 17273
= 17274 918
= 17273 1
+ 15021 3180
+ 588 17277
+ 15067 3187
+ 813 17279
= 17280 920
= 17279 1
+ 592 15020
+ 592 17283
+ 592 17284
+ 592 17285
+ 603 17286
+ 814 15066
+ 814 17288
+ 814 17289
+ 814 17290
+ 815 17291
= 17292 1
+ 603 17285
+ 592 17294
+ 815 17290
+ 814 17296
= 17297 1037
= 17296 1
+ 603 17284
+ 592 17300
+ 815 17289
+ 814 17302
= 17303 1037
= 17302 1
+ 603 17283
+ 592 17306
+ 815 17288
+ 814 17308
= 17309 1037
spec 3238 15020 3246
refl 17307
law 17312
subst 17310 17306 15022 17311 17313
spec 3238 17283 3246
subst 17305 17307 15023 17314 17315
refl 17301
law 17317
subst 17304 17300 15023 17316 17318
spec 3238 17284 3246
subst 17299 17301 15024 17319 17320
refl 17295
law 17322
subst 17298 17294 15024 17321 17323
spec 3238 17285 3246
subst 17293 17295 15025 17324 17325
+ 15020 3180
+ 603 17327
+ 15066 3187
+ 815 17329
= 17330 1876
= 17329 1
+ 592 15019
+ 592 17333
+ 592 17334
+ 592 17335
+ 605 17336
+ 814 15065
+ 814 17338
+ 814 17339
+ 814 17340
+ 816 17341
= 17342 1
+ 605 17335
+ 592 17344
+ 816 17340
+ 814 17346
= 17347 1037
= 17346 1
+ 605 17334
+ 592 17350
+ 816 17339
+ 814 17352
= 17353 1037
= 17352 1
+ 605 17333
+ 592 17356
+ 816 17338
+ 814 17358
= 17359 1037
spec 3299 15019 3307
refl 17357
law 17362
subst 17360 17356 17283 17361 17363
spec 3299 17333 3307
subst 17355 17357 17284 17364 17365
refl 17351
law 17367
subst 17354 17350 17284 17366 17368
spec 3299 17334 3307
subst 17349 17351 17285 17369 17370
refl 17345
law 17372
subst 17348 17344 17285 17371 17373
spec 3299 17335 3307
subst 17343 17345 17286 17374 17375
+ 15019 3180
+ 605 17377
+ 15065 3187
+ 816 17379
= 17380 2125
= 17379 1
+ 592 15018
+ 592 17383
+ 592 17384
+ 592 17385
+ 606 17386
+ 814 15064
+ 814 17388
+ 814 17389
+ 814 17390
+ 817 17391
= 17392 1
+ 606 17385
+ 592 17394
+ 817 17390
+ 814 17396
= 17397 1037
= 17396 1
+ 606 17384
+ 592 17400
+ 817 17389
+ 814 17402
= 17403 1037
= 17402 1
+ 606 17383
+ 592 17406
+ 817 17388
+ 814 17408
= 17409 1037
spec 3360 15018 3368
refl 17407
law 17412
subst 17410 17406 17333 17411 17413
spec 3360 17383 3368
subst 17405 17407 17334 17414 17415
refl 17401
law 17417
subst 17404 17400 17334 17416 17418
spec 3360 17384 3368
subst 17399 17401 17335 17419 17420
refl 17395
law 17422
subst 17398 17394 17335 17421 17423
spec 3360 17385 3368
subst 17393 17395 17336 17424 17425
+ 15018 3180
+ 606 17427
+ 15064 3187
+ 817 17429
= 17430 2127
= 17429 1
+ 592 14924
+ 592 17433
+ 592 17434
+ 592 17435
+ 14917 17436
+ 814 15063
+ 814 17438
+ 814 17439
+ 814 17440
+ 15058 17441
= 17442 1
+ 14917 17435
+ 592 17444
+ 15058 17440
+ 814 17446
= 17447 1037
= 17446 1
+ 14917 17434
+ 592 17450
+ 15058 17439
+ 814 17452
= 17453 1037
= 17452 1
+ 14917 17433
+ 592 17456
+ 15058 17438
+ 814 17458
= 17459 1037
+ 15058 1037
+ 814 16828
= 17461 17462
* 114 3423
* 114 17464
+ 17465 8
+ 17465 1
+ 5 17467
= 17466 17468
all 17469
spec 34 14917 310
spec 17470 592 17471
spec 17463 14924 17472
refl 17457
law 17474
subst 17460 17456 17383 17473 17475
spec 17463 17433 17472
subst 17455 17457 17384 17476 17477
refl 17451
law 17479
subst 17454 17450 17384 17478 17480
spec 17463 17434 17472
subst 17449 17451 17385 17481 17482
refl 17445
law 17484
subst 17448 17444 17385 17483 17485
spec 17463 17435 17472
subst 17443 17445 17386 17486 17487
+ 14924 3180
+ 14917 17489
+ 15063 3187
+ 15058 17491
= 17492 16828
= 17491 1
+ 592 14923
+ 592 17495
+ 592 17496
+ 592 17497
+ 14921 17498
+ 814 15062
+ 814 17500
+ 814 17501
+ 814 17502
+ 15060 17503
= 17504 1
+ 14921 17497
+ 592 17506
+ 15060 17502
+ 814 17508
= 17509 1037
= 17508 1
+ 14921 17496
+ 592 17512
+ 15060 17501
+ 814 17514
= 17515 1037
= 17514 1
+ 14921 17495
+ 592 17518
+ 15060 17500
+ 814 17520
= 17521 1037
+ 15060 1037
+ 15060 1
+ 814 17524
= 17523 17525
* 114 3487
* 114 17527
+ 17528 8
+ 17528 1
+ 5 17530
= 17529 17531
all 17532
spec 34 14921 310
spec 17533 592 17534
spec 17526 14923 17535
refl 17519
law 17537
subst 17522 17518 17433 17536 17538
spec 17526 17495 17535
subst 17517 17519 17434 17539 17540
refl 17513
law 17542
subst 17516 17512 17434 17541 17543
spec 17526 17496 17535
subst 17511 17513 17435 17544 17545
refl 17507
law 17547
subst 17510 17506 17435 17546 17548
spec 17526 17497 17535
subst 17505 17507 17436 17549 17550
+ 14923 3180
+ 14921 17552
+ 15062 3187
+ 15060 17554
= 17555 17524
= 17554 1
+ 14923 3179
+ 592 17558
+ 15062 3186
+ 814 17560
= 17561 1037
= 17560 1
+ 14923 3178
+ 592 17564
+ 15062 3185
+ 814 17566
= 17567 1037
= 17566 1
+ 14923 592
+ 592 17570
+ 15062 814
+ 814 17572
= 17573 1037
+ 15062 1
+ 1 15062
= 17575 17576
spec 15 14923 310
spec 17577 592 17578
refl 17571
law 17580
subst 17574 17570 17495 17579 17581
+ 15062 1037
+ 814 17575
= 17583 17584
* 114 759
* 114 17586
+ 17587 8
+ 17587 1
+ 5 17589
= 17588 17590
all 17591
spec 34 14923 310
spec 17592 592 17593
spec 17585 592 17594
subst 17569 17571 17496 17582 17595
refl 17565
law 17597
subst 17568 17564 17496 17596 17598
spec 17585 3178 17594
subst 17563 17565 17497 17599 17600
refl 17559
law 17602
subst 17562 17558 17497 17601 17603
spec 17585 3179 17594
subst 17557 17559 17498 17604 17605
refl 17553
law 17607
subst 17556 17552 17498 17606 17608
+ 15063 1
+ 15060 17575
= 17610 17611
+ 17528 5
+ 17613 1
= 17614 17529
all 17615
spec 23 14921 310
spec 17616 14923 17617
spec 17612 3180 17618
subst 17494 17553 17499 17609 17619
subst 17494 17499 17436 17551 17620
refl 17490
law 17622
subst 17493 17489 17436 17621 17623
+ 15064 1
+ 15058 17610
= 17625 17626
+ 17465 5
+ 17628 1
= 17629 17466
all 17630
spec 23 14917 310
spec 17631 14924 17632
spec 17627 3180 17633
subst 17432 17490 17437 17624 17634
subst 17432 17437 17386 17488 17635
refl 17428
law 17637
subst 17431 17427 17386 17636 17638
+ 15065 1
+ 817 17625
= 17640 17641
spec 3605 15018 3606
spec 17642 3180 17643
subst 17382 17428 17387 17639 17644
subst 17382 17387 17336 17426 17645
refl 17378
law 17647
subst 17381 17377 17336 17646 17648
+ 15066 1
+ 816 17640
= 17650 17651
spec 3620 15019 3621
spec 17652 3180 17653
subst 17332 17378 17337 17649 17654
subst 17332 17337 17286 17376 17655
refl 17328
law 17657
subst 17331 17327 17286 17656 17658
+ 15067 1
+ 815 17650
= 17660 17661
spec 3635 15020 3636
spec 17662 3180 17663
subst 17282 17328 17287 17659 17664
subst 17282 17287 15025 17326 17665
refl 17278
law 17667
subst 17281 17277 15025 17666 17668
+ 17260 1
+ 813 17660
= 17670 17671
spec 3653 15021 3654
spec 17672 3180 17673
subst 17276 17278 15026 17669 17674
refl 17272
law 17676
subst 17275 17271 15026 17675 17677
+ 17261 1
+ 811 17670
= 17679 17680
spec 3670 17256 3671
spec 17681 3180 17682
subst 17270 17272 15027 17678 17683
refl 17266
law 17685
subst 17269 17265 15027 17684 17686
+ 17262 1
+ 809 17679
= 17688 17689
spec 3687 17257 3688
spec 17690 3180 17691
subst 17264 17266 15028 17687 17692
+ 17258 14983
+ 17262 14994
= 17695 17688
= 14994 1
* 3696 14982
* 3701 14905
= 17699 4017
= 14905 1
= 14905 4151
= 14904 1
+ 0 450
+ 0 654
= 17705 2
spec 49 17 310
refl 17704
law 17708
subst 17706 450 0 17707 17709
+ 1 654
= 14904 17711
mul0 17
law 17713
refl 14981
law 17715
subst 17712 14980 0 17714 17716
subst 17703 17704 4154 17710 17717
subst 17703 4154 0 4156 17718
refl 14982
law 17720
subst 17702 14981 0 17719 17721
subst 17701 4036 4034 4150 17722
subst 17701 4034 3699 4035 17723
refl 17698
law 17725
subst 17700 14982 3699 17724 17726
* 1 14905
= 14994 17728
refl 14983
law 17730
subst 17729 705 3696 4334 17731
subst 17697 17698 3700 17727 17732
subst 17697 3700 3180 4029 17733
refl 17694
law 17735
subst 17696 14983 3180 17734 17736
+ 1 14994
= 14995 17738
= 14993 1
+ 4349 253
+ 4348 17741
* 4347 17742
+ 4356 252
+ 4355 17744
* 4354 17745
= 17746 1
+ 603 14917
+ 578 17748
+ 606 14924
+ 605 17750
+ 588 17751
+ 585 17752
+ 17749 17753
+ 815 15058
+ 809 17755
+ 817 15063
+ 816 17757
+ 813 17758
+ 811 17759
+ 17756 17760
= 17761 1
+ 17748 17753
+ 578 17763
+ 17755 17760
+ 809 17765
= 17766 841
= 17765 1
+ 588 15020
+ 585 17769
+ 603 17770
+ 813 15066
+ 811 17772
+ 815 17773
= 17774 1
+ 603 17769
+ 585 17776
+ 815 17772
+ 811 17778
= 17779 918
spec 4396 15020 4397
refl 17777
law 17782
subst 17780 17776 17256 17781 17783
spec 4404 17769 4405
subst 17775 17777 17257 17784 17785
+ 14917 17753
+ 603 17787
+ 15058 17760
+ 815 17789
= 17790 1876
= 17789 1
+ 14917 17752
+ 585 17793
+ 15058 17759
+ 811 17795
= 17796 918
= 17795 1
+ 14917 17751
+ 588 17799
+ 15058 17758
+ 813 17801
= 17802 920
= 17801 1
+ 14917 17750
+ 605 17805
+ 15058 17757
+ 816 17807
= 17808 2125
+ 15058 2127
+ 817 16828
= 17810 17811
spec 17470 606 17471
spec 17812 14924 17813
refl 17806
law 17815
subst 17809 17805 15019 17814 17816
+ 15058 2125
+ 816 16828
= 17818 17819
spec 17470 605 17471
spec 17820 17750 17821
subst 17804 17806 15020 17817 17822
refl 17800
law 17824
subst 17803 17799 15020 17823 17825
+ 15058 920
+ 813 16828
= 17827 17828
spec 17470 588 17471
spec 17829 17751 17830
subst 17798 17800 17769 17826 17831
refl 17794
law 17833
subst 17797 17793 17769 17832 17834
+ 15058 918
+ 811 16828
= 17836 17837
spec 17470 585 17471
spec 17838 17752 17839
subst 17792 17794 17770 17835 17840
refl 17788
law 17842
subst 17791 17787 17770 17841 17843
+ 17755 1
+ 815 16828
= 17845 17846
spec 3635 14917 3636
spec 17847 17753 17848
subst 17768 17788 17771 17844 17849
subst 17768 17771 17257 17786 17850
refl 17764
law 17852
subst 17767 17763 17257 17851 17853
+ 17756 1
+ 809 17845
= 17855 17856
spec 3687 17748 3688
spec 17857 17753 17858
subst 17762 17764 17258 17854 17859
* 610 17742
* 4346 17742
+ 17861 17862
* 819 17745
* 4353 17745
+ 17864 17865
= 17866 1
+ 17749 17862
+ 17756 17865
= 17869 17855
= 17865 1
+ 605 14921
+ 585 17872
+ 606 14923
+ 588 17874
+ 17873 17875
+ 816 15060
+ 811 17877
+ 817 15062
+ 813 17879
+ 17878 17880
= 17881 1
+ 17872 17875
+ 585 17883
+ 17877 17880
+ 811 17885
= 17886 918
= 17885 1
+ 588 17750
+ 605 17889
spec 4514 17750 4515
+ 14921 17875
+ 605 17892
+ 15060 17880
+ 816 17894
= 17895 2125
= 17894 1
+ 14921 17874
+ 588 17898
+ 15060 17879
+ 813 17900
= 17901 920
+ 15060 2127
+ 817 17524
= 17903 17904
spec 17533 606 17534
spec 17905 14923 17906
refl 17899
law 17908
subst 17902 17898 17750 17907 17909
+ 15060 920
+ 813 17524
= 17911 17912
spec 17533 588 17534
spec 17913 17874 17914
subst 17897 17899 17889 17910 17915
refl 17893
law 17917
subst 17896 17892 17889 17916 17918
+ 17877 1
+ 816 17524
= 17920 17921
spec 3620 14921 3621
spec 17922 17875 17923
subst 17888 17893 17890 17919 17924
subst 17888 17890 17752 17891 17925
refl 17884
law 17927
subst 17887 17883 17752 17926 17928
+ 17878 1
+ 811 17920
= 17930 17931
spec 3670 17872 3671
spec 17932 17875 17933
subst 17882 17884 17753 17929 17934
* 617 17742
* 266 17742
+ 17936 17937
* 822 17745
* 376 17745
+ 17939 17940
= 17941 1
+ 17873 17937
+ 17878 17940
= 17944 17930
= 17940 1
* 266 17741
+ 4572 17947
* 376 17744
+ 4575 17949
= 17950 1
+ 588 17947
+ 813 17949
= 17953 920
= 17949 1
* 266 253
+ 4583 17956
* 376 252
+ 4586 17958
= 17959 1
+ 606 17956
+ 817 17958
= 17962 2127
= 17958 1
* 17 188
* 17 17965
* 188 17966
* 194 5024
= 17968 1
* 188 17965
* 17 17970
* 194 5023
* 99 17972
= 17973 6830
= 17972 1
* 17965 188
* 5023 1
* 99 260
= 17977 17978
all 6844
spec 83 17 310
spec 17980 188 17981
spec 17979 188 17982
* 215 188
* 332 194
= 17985 441
spec 4616 17 4617
refl 17984
law 17988
subst 17986 215 17965 17987 17989
= 1 17985
* 332 1
* 194 6830
= 17992 17993
spec 4626 17 4627
spec 17994 188 17995
subst 17991 17984 17970 17996 17989
subst 17975 17984 17976 17990 17997
subst 17975 17976 14922 17983 17998
refl 17971
law 18000
subst 17974 17970 14922 17999 18001
* 17965 17965
spec 17979 17965 17982
* 215 17965
* 332 5023
* 1 5023
= 18006 18007
refl 18005
law 18009
subst 18008 215 17965 17987 18010
= 1 18006
spec 17994 17965 17995
subst 18012 18005 17967 18013 18010
subst 17969 18005 18003 18011 18014
subst 17969 18003 17971 18004 18015
subst 17969 17971 14923 18002 18016
* 188 253
* 188 18018
* 194 5067
= 18020 260
= 5067 1
* 17 215
= 5073 6830
refl 18023
law 18025
subst 18024 215 17965 17987 18026
* 17965 17
spec 17979 17 17982
* 215 17
= 5086 408
refl 18030
law 18032
subst 18031 215 17965 17987 18033
= 1 5086
spec 17994 17 17995
subst 18035 18030 18018 18036 18033
subst 18022 18030 18028 18034 18037
subst 18022 18028 18023 18029 18038
subst 18022 18023 17966 18027 18039
refl 18019
law 18041
subst 18021 18018 17966 18040 18042
spec 4682 253 4683
subst 17964 18019 17967 18043 18044
subst 17964 17967 14923 18017 18045
refl 17961
law 18047
subst 17963 17956 14923 18046 18048
+ 1 17958
= 17959 18050
refl 17957
law 18052
subst 18051 4583 606 4796 18053
subst 17960 17961 17874 18049 18054
spec 4804 253 4812
subst 17955 17957 17874 18055 18056
refl 17952
law 18058
subst 17954 17947 17874 18057 18059
+ 1 17949
= 17950 18061
refl 17948
law 18063
subst 18062 4572 588 4921 18064
subst 17951 17952 17875 18060 18065
spec 4929 17741 4930
subst 17946 17948 17875 18066 18067
refl 17943
law 18069
subst 17945 17937 17875 18068 18070
+ 1 17940
= 17941 18072
= 17939 1
* 617 17741
+ 4939 18075
* 822 17744
+ 4942 18077
= 18078 1
+ 585 18075
+ 811 18077
= 18081 918
= 18077 1
* 617 253
+ 4950 18084
* 822 252
+ 4953 18086
= 18087 1
+ 605 18084
+ 816 18086
= 18090 2125
= 18086 1
* 17 613
* 17 18093
* 197 18094
* 99 785
* 99 18096
* 189 18097
= 18098 1
* 197 18093
* 17 18100
* 189 18096
* 99 18102
= 18103 6830
= 18102 1
* 3753 613
* 99 189
* 18107 1
* 99 224
= 18108 18109
spec 17980 197 17981
spec 18110 613 18111
* 234 613
* 214 785
= 18114 4984
spec 3849 17 3850
refl 18113
law 18117
subst 18115 234 3753 18116 18118
= 1 18114
* 214 1
* 189 6830
= 18121 18122
spec 3862 17 3863
spec 18123 613 18124
subst 18120 18113 18100 18125 18118
subst 18105 18113 18106 18119 18126
subst 18105 18106 14920 18112 18127
refl 18101
law 18129
subst 18104 18100 14920 18128 18130
* 3753 18093
spec 18110 18093 18111
* 234 18093
* 214 18096
* 1 18096
= 18135 18136
refl 18134
law 18138
subst 18137 234 3753 18116 18139
= 1 18135
spec 18123 18093 18124
subst 18141 18134 18095 18142 18139
subst 18099 18134 18132 18140 18143
subst 18099 18132 18101 18133 18144
subst 18099 18101 14921 18131 18145
* 613 253
* 197 18147
* 785 252
* 189 18149
= 18150 224
= 18149 1
* 17 4708
* 197 18153
* 99 186
* 99 18155
* 189 18156
= 18157 1
* 197 4708
* 17 18159
* 189 18155
* 99 18161
= 18162 6830
= 18161 1
* 3753 194
spec 18110 194 18111
* 234 194
* 214 186
= 18168 3914
refl 18167
law 18170
subst 18169 234 3753 18116 18171
= 1 18168
spec 18123 194 18124
subst 18173 18167 18159 18174 18171
subst 18164 18167 18165 18172 18175
subst 18164 18165 18093 18166 18176
refl 18160
law 18178
subst 18163 18159 18093 18177 18179
* 3753 4708
spec 18110 4708 18111
* 234 4708
* 214 18155
* 1 18155
= 18184 18185
refl 18183
law 18187
subst 18186 234 3753 18116 18188
= 1 18184
spec 18123 4708 18124
subst 18190 18183 18154 18191 18188
subst 18158 18183 18181 18189 18192
subst 18158 18181 18160 18182 18193
subst 18158 18160 18094 18180 18194
* 194 253
* 197 18196
* 186 252
* 189 18198
= 18199 224
= 18198 1
* 17 340
* 186 99
* 99 18203
= 18204 6830
spec 3916 17 3917
refl 18202
law 18207
subst 18205 340 4708 18206 18208
* 4708 17
* 18155 1
* 99 256
= 18211 18212
spec 17980 194 17981
spec 18213 17 18214
* 340 17
* 18203 99
= 18217 408
refl 18216
law 18219
subst 18218 340 4708 18206 18220
= 1 18217
* 18203 1
* 186 6830
= 18223 18224
spec 3930 17 3931
spec 18225 17 18226
subst 18222 18216 18196 18227 18220
subst 18201 18216 18210 18221 18228
subst 18201 18210 18202 18215 18229
subst 18201 18202 18153 18209 18230
refl 18197
law 18232
subst 18200 18196 18153 18231 18233
spec 3970 253 3971
subst 18152 18197 18154 18234 18235
subst 18152 18154 18094 18195 18236
refl 18148
law 18238
subst 18151 18147 18094 18237 18239
spec 5113 253 5114
subst 18092 18148 18095 18240 18241
subst 18092 18095 14921 18146 18242
refl 18089
law 18244
subst 18091 18084 14921 18243 18245
+ 1 18086
= 18087 18247
refl 18085
law 18249
subst 18248 4950 605 5233 18250
subst 18088 18089 17872 18246 18251
spec 5240 253 5248
subst 18083 18085 17872 18252 18253
refl 18080
law 18255
subst 18082 18075 17872 18254 18256
+ 1 18077
= 18078 18258
refl 18076
law 18260
subst 18259 4939 585 5404 18261
subst 18079 18080 17873 18257 18262
spec 5411 17741 5412
subst 18074 18076 17873 18263 18264
refl 17938
law 18266
subst 18073 17936 17873 18265 18267
subst 17942 17943 17876 18071 18268
spec 5421 17742 5428
subst 17871 17938 17876 18269 18270
subst 17871 17876 17753 17935 18271
refl 17868
law 18273
subst 17870 17862 17753 18272 18274
+ 1 17865
= 17866 18276
= 17864 1
* 610 17741
+ 5438 18279
* 819 17744
+ 5441 18281
= 18282 1
+ 578 18279
+ 809 18281
= 18285 841
= 18281 1
* 610 253
+ 5449 18288
* 819 252
+ 5452 18290
= 18291 1
+ 603 18288
+ 815 18290
= 18294 1876
= 18290 1
* 17 609
* 17 18297
* 114 18298
* 99 818
* 99 18300
* 197 18301
= 18302 1
* 114 18297
* 17 18304
* 197 18300
* 99 18306
= 18307 6830
= 18306 1
* 7419 609
* 4974 1
* 99 494
= 18311 18312
spec 17980 114 17981
spec 18313 609 18314
* 120 609
* 226 818
= 18317 5481
spec 3769 17 3770
refl 18316
law 18320
subst 18318 120 7419 18319 18321
= 1 18317
* 226 1
* 197 6830
= 18324 18325
spec 3782 17 3783
spec 18326 609 18327
subst 18323 18316 18304 18328 18321
subst 18309 18316 18310 18322 18329
subst 18309 18310 14916 18315 18330
refl 18305
law 18332
subst 18308 18304 14916 18331 18333
* 7419 18297
spec 18313 18297 18314
* 120 18297
* 226 18300
* 1 18300
= 18338 18339
refl 18337
law 18341
subst 18340 120 7419 18319 18342
= 1 18338
spec 18326 18297 18327
subst 18344 18337 18299 18345 18342
subst 18303 18337 18335 18343 18346
subst 18303 18335 18305 18336 18347
subst 18303 18305 14917 18334 18348
* 609 253
* 114 18350
* 818 252
* 197 18352
= 18353 494
= 18352 1
* 114 18153
* 197 18156
= 18357 1
* 114 4708
* 17 18359
* 197 18155
* 99 18361
= 18362 6830
= 18361 1
* 7419 194
spec 18313 194 18314
* 120 194
* 226 186
= 18368 3914
refl 18367
law 18370
subst 18369 120 7419 18319 18371
= 1 18368
spec 18326 194 18327
subst 18373 18367 18359 18374 18371
subst 18364 18367 18365 18372 18375
subst 18364 18365 18297 18366 18376
refl 18360
law 18378
subst 18363 18359 18297 18377 18379
* 7419 4708
spec 18313 4708 18314
* 120 4708
* 226 18155
= 18384 18185
refl 18383
law 18386
subst 18385 120 7419 18319 18387
= 1 18384
spec 18326 4708 18327
subst 18389 18383 18356 18390 18387
subst 18358 18383 18381 18388 18391
subst 18358 18381 18360 18382 18392
subst 18358 18360 18298 18380 18393
* 114 18196
* 197 18198
= 18396 494
refl 18395
law 18398
subst 18397 18196 18153 18231 18399
spec 4278 253 4279
subst 18355 18395 18356 18400 18401
subst 18355 18356 18298 18394 18402
refl 18351
law 18404
subst 18354 18350 18298 18403 18405
spec 5573 253 5574
subst 18296 18351 18299 18406 18407
subst 18296 18299 14917 18349 18408
refl 18293
law 18410
subst 18295 18288 14917 18409 18411
+ 1 18290
= 18291 18413
refl 18289
law 18415
subst 18414 5449 603 5688 18416
subst 18292 18293 17748 18412 18417
spec 5695 253 5703
subst 18287 18289 17748 18418 18419
refl 18284
law 18421
subst 18286 18279 17748 18420 18422
+ 1 18281
= 18282 18424
refl 18280
law 18426
subst 18425 5438 578 5815 18427
subst 18283 18284 17749 18423 18428
spec 5822 17741 5823
subst 18278 18280 17749 18429 18430
refl 17863
law 18432
subst 18277 17861 17749 18431 18433
subst 17867 17868 17754 18275 18434
spec 5832 17742 5839
subst 17747 17863 17754 18435 18436
subst 17747 17754 17258 17860 18437
* 4347 14978
* 4354 14902
= 18440 5830
= 14902 1
+ 253 5847
+ 252 5849
= 18444 1
+ 253 4349
+ 4348 18446
+ 252 4356
+ 4355 18448
= 18449 4926
+ 252 1
+ 1 252
= 18451 18452
spec 15 253 310
spec 18453 4349 18454
refl 18447
law 18456
subst 18450 18446 17741 18455 18457
+ 252 4926
+ 4355 18451
= 18459 18460
+ 365 8
+ 5 5857
= 18462 18463
all 18464
spec 34 253 310
spec 18465 4348 18466
spec 18461 4349 18467
subst 18445 18447 17742 18458 18468
+ 253 697
+ 252 453
= 18471 18451
refl 18470
law 18473
subst 18472 697 5847 5933 18474
= 14902 5937
= 14901 1
+ 0 253
spec 3 253 310
= 14901 18452
refl 14977
law 18481
subst 18480 517 0 5945 18482
subst 18477 18478 253 18479 18483
refl 14978
law 18485
subst 18476 14977 253 18484 18486
subst 18442 18470 18443 18475 18487
subst 18442 18443 17742 18469 18488
refl 18439
law 18490
subst 18441 14978 17742 18489 18491
* 1 14902
= 14993 18493
refl 14979
law 18495
subst 18494 691 4347 6066 18496
subst 17740 18439 17743 18492 18497
subst 17740 17743 17258 18438 18498
refl 14984
law 18500
subst 17739 14979 17258 18499 18501
subst 17255 17694 17259 17737 18502
subst 17255 17259 15028 17693 18503
refl 17252
law 18505
subst 17254 14984 15028 18504 18506
+ 1 14995
= 14996 18508
= 14992 1
+ 14914 14914
+ 604 18511
+ 604 18512
+ 14913 18513
+ 14913 18514
+ 594 18515
+ 594 18516
+ 590 18517
+ 590 18518
+ 582 18519
+ 582 18520
+ 14911 15001
+ 14911 18522
+ 596 18523
+ 596 18524
+ 18521 18525
+ 15034 15034
+ 782 18527
+ 782 18528
+ 15033 18529
+ 15033 18530
+ 770 18531
+ 770 18532
+ 767 18533
+ 767 18534
+ 763 18535
+ 763 18536
+ 15031 15040
+ 15031 18538
+ 774 18539
+ 774 18540
+ 18537 18541
= 18542 1
+ 18520 18525
+ 582 18544
+ 18536 18541
+ 763 18546
= 18547 843
= 18546 1
+ 18519 18525
+ 582 18550
+ 18535 18541
+ 763 18552
= 18553 843
= 18552 1
+ 18518 18525
+ 590 18556
+ 18534 18541
+ 767 18558
= 18559 922
= 18558 1
+ 18517 18525
+ 590 18562
+ 18533 18541
+ 767 18564
= 18565 922
= 18564 1
+ 18516 18525
+ 594 18568
+ 18532 18541
+ 770 18570
= 18571 1052
= 18570 1
+ 18515 18525
+ 594 18574
+ 18531 18541
+ 770 18576
= 18577 1052
= 18576 1
+ 14911 15006
+ 14911 18580
+ 596 18581
+ 596 18582
+ 14913 18583
+ 15031 15045
+ 15031 18585
+ 774 18586
+ 774 18587
+ 15033 18588
= 18589 1
+ 14913 18582
+ 596 18591
+ 15033 18587
+ 774 18593
= 18594 1256
= 18593 1
+ 14913 18581
+ 596 18597
+ 15033 18586
+ 774 18599
= 18600 1256
= 18599 1
+ 14913 18580
+ 14911 18603
+ 15033 18585
+ 15031 18605
= 18606 15603
+ 15033 15603
+ 15031 15806
= 18608 18609
spec 15815 14911 15816
spec 18610 15006 18611
refl 18604
law 18613
subst 18607 18603 15008 18612 18614
spec 18610 18580 18611
subst 18602 18604 15009 18615 18616
refl 18598
law 18618
subst 18601 18597 15009 18617 18619
+ 15033 1256
+ 774 15806
= 18621 18622
spec 15815 596 15816
spec 18623 18581 18624
subst 18596 18598 15010 18620 18625
refl 18592
law 18627
subst 18595 18591 15010 18626 18628
spec 18623 18582 18624
subst 18590 18592 15011 18629 18630
+ 18514 18525
+ 14913 18632
+ 18530 18541
+ 15033 18634
= 18635 15806
= 18634 1
+ 14911 15005
+ 14911 18638
+ 596 18639
+ 596 18640
+ 14913 18641
+ 15031 15044
+ 15031 18643
+ 774 18644
+ 774 18645
+ 15033 18646
= 18647 1
+ 14913 18640
+ 596 18649
+ 15033 18645
+ 774 18651
= 18652 1256
= 18651 1
+ 14913 18639
+ 596 18655
+ 15033 18644
+ 774 18657
= 18658 1256
= 18657 1
+ 14913 18638
+ 14911 18661
+ 15033 18643
+ 15031 18663
= 18664 15603
spec 18610 15005 18611
refl 18662
law 18667
subst 18665 18661 18580 18666 18668
spec 18610 18638 18611
subst 18660 18662 18581 18669 18670
refl 18656
law 18672
subst 18659 18655 18581 18671 18673
spec 18623 18639 18624
subst 18654 18656 18582 18674 18675
refl 18650
law 18677
subst 18653 18649 18582 18676 18678
spec 18623 18640 18624
subst 18648 18650 18583 18679 18680
+ 18513 18525
+ 14913 18682
+ 18529 18541
+ 15033 18684
= 18685 15806
= 18684 1
+ 14911 15004
+ 14911 18688
+ 596 18689
+ 596 18690
+ 604 18691
+ 15031 15043
+ 15031 18693
+ 774 18694
+ 774 18695
+ 782 18696
= 18697 1
+ 604 18690
+ 596 18699
+ 782 18695
+ 774 18701
= 18702 1256
= 18701 1
+ 604 18689
+ 596 18705
+ 782 18694
+ 774 18707
= 18708 1256
= 18707 1
+ 604 18688
+ 14911 18711
+ 782 18693
+ 15031 18713
= 18714 15603
+ 782 15603
+ 15031 1878
= 18716 18717
spec 1887 14911 1888
spec 18718 15004 18719
refl 18712
law 18721
subst 18715 18711 18638 18720 18722
spec 18718 18688 18719
subst 18710 18712 18639 18723 18724
refl 18706
law 18726
subst 18709 18705 18639 18725 18727
spec 6251 18689 6252
subst 18704 18706 18640 18728 18729
refl 18700
law 18731
subst 18703 18699 18640 18730 18732
spec 6251 18690 6252
subst 18698 18700 18641 18733 18734
+ 18512 18525
+ 604 18736
+ 18528 18541
+ 782 18738
= 18739 1878
= 18738 1
+ 14911 15003
+ 14911 18742
+ 596 18743
+ 596 18744
+ 604 18745
+ 15031 15042
+ 15031 18747
+ 774 18748
+ 774 18749
+ 782 18750
= 18751 1
+ 604 18744
+ 596 18753
+ 782 18749
+ 774 18755
= 18756 1256
= 18755 1
+ 604 18743
+ 596 18759
+ 782 18748
+ 774 18761
= 18762 1256
= 18761 1
+ 604 18742
+ 14911 18765
+ 782 18747
+ 15031 18767
= 18768 15603
spec 18718 15003 18719
refl 18766
law 18771
subst 18769 18765 18688 18770 18772
spec 18718 18742 18719
subst 18764 18766 18689 18773 18774
refl 18760
law 18776
subst 18763 18759 18689 18775 18777
spec 6251 18743 6252
subst 18758 18760 18690 18778 18779
refl 18754
law 18781
subst 18757 18753 18690 18780 18782
spec 6251 18744 6252
subst 18752 18754 18691 18783 18784
+ 18511 18525
+ 604 18786
+ 18527 18541
+ 782 18788
= 18789 1878
= 18788 1
+ 14911 15002
+ 14911 18792
+ 596 18793
+ 596 18794
+ 14914 18795
+ 15031 15041
+ 15031 18797
+ 774 18798
+ 774 18799
+ 15034 18800
= 18801 1
+ 14914 18794
+ 596 18803
+ 15034 18799
+ 774 18805
= 18806 1256
= 18805 1
+ 14914 18793
+ 596 18809
+ 15034 18798
+ 774 18811
= 18812 1256
= 18811 1
+ 14914 18792
+ 14911 18815
+ 15034 18797
+ 15031 18817
= 18818 15603
+ 15034 15603
+ 15031 16237
= 18820 18821
spec 16245 14911 16246
spec 18822 15002 18823
refl 18816
law 18825
subst 18819 18815 18742 18824 18826
spec 18822 18792 18823
subst 18814 18816 18743 18827 18828
refl 18810
law 18830
subst 18813 18809 18743 18829 18831
+ 15034 1256
+ 774 16237
= 18833 18834
spec 16245 596 16246
spec 18835 18793 18836
subst 18808 18810 18744 18832 18837
refl 18804
law 18839
subst 18807 18803 18744 18838 18840
spec 18835 18794 18836
subst 18802 18804 18745 18841 18842
+ 14914 18525
+ 14914 18844
+ 15034 18541
+ 15034 18846
= 18847 16237
= 18846 1
+ 14914 18524
+ 596 18850
+ 15034 18540
+ 774 18852
= 18853 1256
= 18852 1
+ 14914 18523
+ 596 18856
+ 15034 18539
+ 774 18858
= 18859 1256
= 18858 1
+ 14914 18522
+ 14911 18862
+ 15034 18538
+ 15031 18864
= 18865 15603
spec 18822 15001 18823
refl 18863
law 18868
subst 18866 18862 18792 18867 18869
spec 18822 18522 18823
subst 18861 18863 18793 18870 18871
refl 18857
law 18873
subst 18860 18856 18793 18872 18874
spec 18835 18523 18836
subst 18855 18857 18794 18875 18876
refl 18851
law 18878
subst 18854 18850 18794 18877 18879
spec 18835 18524 18836
subst 18849 18851 18795 18880 18881
refl 18845
law 18883
subst 18848 18844 18795 18882 18884
+ 18527 1
+ 15034 16237
= 18886 18887
spec 17086 14914 17087
spec 18888 18525 18889
subst 18791 18845 18796 18885 18890
subst 18791 18796 18745 18843 18891
refl 18787
law 18893
subst 18790 18786 18745 18892 18894
+ 18528 1
+ 782 18886
= 18896 18897
spec 3005 18511 3006
spec 18898 18525 18899
subst 18741 18787 18746 18895 18900
subst 18741 18746 18691 18785 18901
refl 18737
law 18903
subst 18740 18736 18691 18902 18904
+ 18529 1
+ 782 18896
= 18906 18907
spec 3005 18512 3006
spec 18908 18525 18909
subst 18687 18737 18692 18905 18910
subst 18687 18692 18641 18735 18911
refl 18683
law 18913
subst 18686 18682 18641 18912 18914
+ 18530 1
+ 15033 18906
= 18916 18917
spec 17131 18513 17132
spec 18918 18525 18919
subst 18637 18683 18642 18915 18920
subst 18637 18642 18583 18681 18921
refl 18633
law 18923
subst 18636 18632 18583 18922 18924
+ 18531 1
+ 15033 18916
= 18926 18927
spec 17131 18514 17132
spec 18928 18525 18929
subst 18579 18633 18584 18925 18930
subst 18579 18584 15011 18631 18931
refl 18575
law 18933
subst 18578 18574 15011 18932 18934
+ 18532 1
+ 770 18926
= 18936 18937
spec 3105 18515 3106
spec 18938 18525 18939
subst 18573 18575 15012 18935 18940
refl 18569
law 18942
subst 18572 18568 15012 18941 18943
+ 18533 1
+ 770 18936
= 18945 18946
spec 3105 18516 3106
spec 18947 18525 18948
subst 18567 18569 15013 18944 18949
refl 18563
law 18951
subst 18566 18562 15013 18950 18952
+ 18534 1
+ 767 18945
= 18954 18955
spec 3130 18517 3131
spec 18956 18525 18957
subst 18561 18563 15014 18953 18958
refl 18557
law 18960
subst 18560 18556 15014 18959 18961
+ 18535 1
+ 767 18954
= 18963 18964
spec 3130 18518 3131
spec 18965 18525 18966
subst 18555 18557 15015 18962 18967
refl 18551
law 18969
subst 18554 18550 15015 18968 18970
+ 18536 1
+ 763 18963
= 18972 18973
spec 3155 18519 3156
spec 18974 18525 18975
subst 18549 18551 15016 18971 18976
refl 18545
law 18978
subst 18548 18544 15016 18977 18979
+ 18537 1
+ 763 18972
= 18981 18982
spec 3155 18520 3156
spec 18983 18525 18984
subst 18543 18545 15017 18980 18985
+ 18521 14975
+ 18537 14991
= 18988 18981
= 14991 1
+ 14915 14919
+ 14911 18991
+ 596 18992
+ 18993 18993
+ 15035 15037
+ 15031 18995
+ 774 18996
+ 18997 18997
= 18998 1
+ 18992 18993
+ 596 19000
+ 18996 18997
+ 774 19002
= 19003 1256
= 19002 1
+ 596 18522
+ 14911 19006
+ 15031 1256
+ 774 15603
= 19008 19009
spec 15612 596 15613
spec 19010 18522 19011
+ 18991 18993
+ 14911 19013
+ 18995 18997
+ 15031 19015
= 19016 15603
= 19015 1
+ 14911 15000
+ 596 19019
+ 14915 19020
+ 15031 15039
+ 774 19022
+ 15035 19023
= 19024 1
+ 14915 19019
+ 596 19026
+ 15035 19022
+ 774 19028
= 19029 1256
+ 15035 15603
+ 15031 16529
= 19031 19032
spec 16537 14911 16538
spec 19033 15000 19034
refl 19027
law 19036
subst 19030 19026 18522 19035 19037
+ 15035 1256
+ 774 16529
= 19039 19040
spec 16537 596 16538
spec 19041 19019 19042
subst 19025 19027 19006 19038 19043
+ 14919 18993
+ 14915 19045
+ 15037 18997
+ 15035 19047
= 19048 16529
= 19047 1
+ 14919 18992
+ 596 19051
+ 15037 18996
+ 774 19053
= 19054 1256
= 19053 1
+ 14919 18991
+ 14911 19057
+ 15037 18995
+ 15031 19059
= 19060 15603
+ 15037 16529
+ 15035 16830
= 19062 19063
spec 16839 14915 16840
spec 19064 14919 19065
refl 19058
law 19067
subst 19061 19057 15000 19066 19068
+ 15037 15603
+ 15031 16830
= 19070 19071
spec 16839 14911 16840
spec 19072 18991 19073
subst 19056 19058 19019 19069 19074
refl 19052
law 19076
subst 19055 19051 19019 19075 19077
+ 15037 1256
+ 774 16830
= 19079 19080
spec 16839 596 16840
spec 19081 18992 19082
subst 19050 19052 19020 19078 19083
refl 19046
law 19085
subst 19049 19045 19020 19084 19086
+ 18995 1
= 19088 19063
spec 17061 14919 17062
spec 19089 18993 19090
subst 19018 19046 19021 19087 19091
subst 19018 19021 19006 19044 19092
refl 19014
law 19094
subst 19017 19013 19006 19093 19095
+ 18996 1
+ 15031 19088
= 19097 19098
spec 17156 18991 17157
spec 19099 18993 19100
subst 19005 19014 19007 19096 19101
subst 19005 19007 18524 19012 19102
refl 19001
law 19104
subst 19004 19000 18524 19103 19105
+ 18997 1
+ 774 19097
= 19107 19108
spec 3080 18992 3081
spec 19109 18993 19110
subst 18999 19001 18525 19106 19111
+ 18993 14974
+ 18997 14990
= 19114 19107
= 14990 1
+ 4693 18297
+ 4834 3753
* 19117 19118
+ 4696 18300
+ 3697 18107
* 19120 19121
= 19122 1
+ 596 14915
+ 14911 14919
+ 19124 19125
+ 774 15035
+ 15031 15037
+ 19127 19128
= 19129 1
+ 14915 19125
+ 596 19131
+ 15035 19128
+ 774 19133
= 19134 1256
spec 19033 14919 19034
refl 19132
law 19137
subst 19135 19131 18992 19136 19138
+ 19127 1
= 19140 19040
spec 3080 14915 3081
spec 19141 19125 19142
subst 19130 19132 18993 19139 19143
* 4693 19118
* 18297 19118
+ 19145 19146
* 4696 19121
* 18300 19121
+ 19148 19149
= 19150 1
+ 19124 19146
+ 19127 19149
= 19153 19140
= 19149 1
* 18297 4834
* 18297 3753
+ 19156 19157
* 18300 3697
* 18300 18107
+ 19159 19160
= 19161 1
+ 14911 19157
+ 15031 19160
= 19164 15603
= 19160 1
* 609 3753
* 17 19167
* 818 18107
* 99 19169
= 19170 6830
= 19169 1
* 114 18093
* 197 18096
= 19174 1
* 7419 613
spec 18313 613 18314
* 120 613
* 226 785
= 19179 4984
refl 19178
law 19181
subst 19180 120 7419 18319 19182
= 1 19179
spec 18326 613 18327
subst 19184 19178 19173 19185 19182
subst 19175 19178 19176 19183 19186
subst 19175 19176 14918 19177 19187
* 194 3753
* 114 19189
* 186 18107
* 197 19191
= 19192 494
= 19191 1
* 17 207
* 99 324
= 19196 6830
refl 19195
law 19198
subst 19197 207 613 4251 19199
* 4708 197
spec 18213 197 18214
* 340 197
* 18203 189
= 19204 321
refl 19203
law 19206
subst 19205 340 4708 18206 19207
= 1 19204
spec 18225 197 18226
subst 19209 19203 19189 19210 19207
subst 19194 19203 19201 19208 19211
subst 19194 19201 19195 19202 19212
subst 19194 19195 18093 19200 19213
refl 19190
law 19215
subst 19193 19189 18093 19214 19216
spec 4278 3753 4279
subst 19172 19190 19173 19217 19218
subst 19172 19173 14918 19188 19219
refl 19168
law 19221
subst 19171 19167 14918 19220 19222
* 18300 1
* 99 4276
= 19224 19225
spec 17980 609 17981
spec 19226 3753 19227
subst 19166 19168 14919 19223 19228
refl 19163
law 19230
subst 19165 19157 14919 19229 19231
+ 1 19160
= 19161 19233
= 19159 1
* 17 8172
* 99 8174
= 19237 1
* 370 597
* 7417 1
* 5 6830
= 19240 19241
spec 82 17 3797
spec 19242 597 19243
* 67 597
* 122 775
= 19246 7427
= 6830 408
spec 63 17 310
spec 19248 1 19249
refl 19245
law 19251
subst 19247 67 370 19250 19252
= 1 19246
spec 17980 1 17981
spec 3759 597 19255
subst 19254 19245 19236 19256 19252
subst 19238 19245 19239 19253 19257
subst 19238 19239 14911 19244 19258
* 17 13543
* 99 13545
= 19261 6830
refl 19260
law 19263
subst 19262 13543 8172 13573 19264
spec 19226 4834 19227
subst 19235 19260 19236 19265 19266
subst 19235 19236 14911 19259 19267
refl 19158
law 19269
subst 19234 19156 14911 19268 19270
subst 19162 19163 19125 19232 19271
* 18300 6915
+ 19159 19224
= 19273 19274
* 114 3422
* 19276 8
* 19276 5
* 19276 1
+ 19278 19279
= 19277 19280
all 19281
spec 71 18297 310
spec 19282 4834 19283
spec 19275 3753 19284
subst 19155 19158 19125 19272 19285
refl 19152
law 19287
subst 19154 19146 19125 19286 19288
+ 1 19149
= 19150 19290
= 19148 1
* 4693 3753
+ 6936 19293
* 4696 18107
+ 6939 19295
= 19296 1
+ 596 19293
+ 774 19295
= 19299 1256
= 19295 1
* 358 3753
* 5 19302
* 771 18107
* 17 19304
= 19305 67
= 19304 1
* 188 18093
* 194 18096
= 19309 1
* 17 7523
* 99 7525
= 19312 6830
refl 19311
law 19314
subst 19313 7523 600 7554 19315
* 17965 613
spec 17979 613 17982
* 215 613
* 332 785
= 19320 4984
refl 19319
law 19322
subst 19321 215 17965 17987 19323
= 1 19320
spec 17994 613 17995
subst 19325 19319 19308 19326 19323
subst 19310 19319 19317 19324 19327
subst 19310 19317 19311 19318 19328
subst 19310 19311 14912 19316 19329
* 188 19189
* 194 19191
= 19332 260
refl 19331
law 19334
subst 19333 19189 18093 19214 19335
spec 7010 3753 7011
subst 19307 19331 19308 19336 19337
subst 19307 19308 14912 19330 19338
refl 19303
law 19340
subst 19306 19302 14912 19339 19341
spec 7020 3753 7021
subst 19301 19303 14915 19342 19343
refl 19298
law 19345
subst 19300 19293 14915 19344 19346
+ 1 19295
= 19296 19348
refl 19294
law 19350
subst 19349 6936 596 7067 19351
subst 19297 19298 19124 19347 19352
spec 7074 3753 7083
subst 19292 19294 19124 19353 19354
refl 19147
law 19356
subst 19291 19145 19124 19355 19357
subst 19151 19152 19126 19289 19358
* 19120 1
+ 7018 19224
= 19360 19361
spec 7097 18297 7098
spec 19362 19118 19363
subst 19123 19147 19126 19359 19364
subst 19123 19126 18993 19144 19365
* 19117 14967
* 19120 14891
= 19368 19360
= 14891 1
+ 4834 14966
+ 3697 14890
= 19372 6915
= 14890 1
+ 0 3753
spec 3 3753 310
+ 0 234
+ 0 214
= 19378 2
refl 19377
law 19380
subst 19379 234 3753 18116 19381
+ 1 214
= 14890 19383
refl 14966
law 19385
subst 19384 568 0 7276 19386
subst 19374 19377 19375 19382 19387
subst 19374 19375 3753 19376 19388
refl 19371
law 19390
subst 19373 14966 3753 19389 19391
+ 1 14890
= 14891 19393
refl 14967
law 19395
subst 19394 675 4834 7150 19396
subst 19370 19371 19118 19392 19397
refl 19367
law 19399
subst 19369 14967 19118 19398 19400
* 1 14891
= 14990 19402
= 14893 1
+ 19117 0
add0 19117
law 19406
+ 19117 14972
+ 19120 14892
+ 19120 1
= 19409 19410
= 14892 1
* 0 19118
spec 49 19118 310
= 14892 48
refl 14972
law 19416
subst 19415 14967 19118 19398 19417
subst 19412 19413 0 19414 19418
refl 19408
law 19420
subst 19411 14972 0 19419 19421
+ 1 14892
= 14893 19423
= 14889 1
+ 4706 7419
* 194 19426
+ 4708 4974
* 186 19428
= 19429 1
* 194 7419
+ 7187 19431
* 186 4974
+ 7190 19433
= 19434 1
+ 4693 19431
+ 4696 19433
= 19437 7196
= 19433 1
* 17 204
* 99 203
= 19441 6830
refl 19440
law 19443
subst 19442 204 609 4229 19444
* 4708 114
spec 18213 114 18214
* 340 114
* 18203 197
= 19449 325
refl 19448
law 19451
subst 19450 340 4708 18206 19452
= 1 19449
spec 18225 114 18226
subst 19454 19448 19431 19455 19452
subst 19439 19448 19446 19453 19456
subst 19439 19446 19440 19447 19457
subst 19439 19440 18297 19445 19458
refl 19436
law 19460
subst 19438 19431 18297 19459 19461
+ 1 19433
= 19434 19463
refl 19432
law 19465
subst 19464 7187 4693 7244 19466
subst 19435 19436 19117 19462 19467
spec 7252 7419 7259
subst 19430 19432 19117 19468 19469
= 14889 256
= 14888 1
+ 4706 14963
+ 4708 14887
= 19474 7249
= 14887 1
+ 0 7419
spec 3 7419 310
+ 0 120
+ 0 226
= 19480 2
refl 19479
law 19482
subst 19481 120 7419 18319 19483
+ 1 226
= 14887 19485
refl 14963
law 19487
subst 19486 549 0 7119 19488
subst 19476 19479 19477 19484 19489
subst 19476 19477 7419 19478 19490
refl 19473
law 19492
subst 19475 14963 7419 19491 19493
+ 1 14887
= 14888 19495
refl 14964
law 19497
subst 19496 671 4706 7307 19498
subst 19472 19473 19426 19494 19499
refl 14971
law 19501
subst 19471 14964 19426 19500 19502
subst 19425 19427 19117 19470 19503
refl 14973
law 19505
subst 19424 14971 19117 19504 19506
subst 19404 19408 19405 19422 19507
subst 19404 19405 19117 19407 19508
refl 14974
law 19510
subst 19403 14973 19117 19509 19511
subst 19116 19367 19119 19401 19512
subst 19116 19119 18993 19366 19513
refl 19113
law 19515
subst 19115 14974 18993 19514 19516
+ 1 14990
= 14991 19518
= 14989 1
+ 4821 18093
* 19521 19426
+ 4824 18096
* 19523 19428
= 19524 1
+ 596 14911
+ 19526 18991
+ 774 15031
+ 19528 1
= 19529 19009
spec 3080 14911 3081
spec 19530 18991 19531
* 4821 19426
* 18093 19426
+ 19533 19534
* 4824 19428
* 18096 19428
+ 19536 19537
= 19538 1
+ 19526 19534
+ 19528 19537
= 19541 19529
= 19537 1
* 18093 4706
* 18093 7419
+ 19544 19545
* 18096 4708
* 18096 4974
+ 19547 19548
= 19549 1
+ 14915 19545
+ 15035 19548
= 19552 16529
= 19548 1
* 613 7419
* 17 19555
* 785 4974
* 99 19557
= 19558 6830
= 19557 1
* 197 18297
* 189 18300
= 19562 1
* 17 4198
* 99 4199
= 19565 6830
refl 19564
law 19567
subst 19566 4198 614 4225 19568
* 3753 609
spec 18110 609 18111
* 234 609
* 214 818
= 19573 5481
refl 19572
law 19575
subst 19574 234 3753 18116 19576
= 1 19573
spec 18123 609 18124
subst 19578 19572 19561 19579 19576
subst 19563 19572 19570 19577 19580
subst 19563 19570 19564 19571 19581
subst 19563 19564 14918 19569 19582
* 197 19431
* 189 19433
= 19585 224
refl 19584
law 19587
subst 19586 19431 18297 19459 19588
spec 3970 7419 3971
subst 19560 19584 19561 19589 19590
subst 19560 19561 14918 19583 19591
refl 19556
law 19593
subst 19559 19555 14918 19592 19594
* 18096 1
* 99 3968
= 19596 19597
spec 17980 613 17981
spec 19598 7419 19599
subst 19554 19556 14919 19595 19600
refl 19551
law 19602
subst 19553 19545 14919 19601 19603
+ 1 19548
= 19549 19605
= 19547 1
* 17 8116
* 99 8118
= 19609 1
* 4051 600
* 273 1
* 17 6830
= 19612 19613
spec 3760 17 3761
spec 19614 600 19615
* 66 600
* 192 778
= 19618 6833
spec 19248 5 19249
refl 19617
law 19621
subst 19619 66 4051 19620 19622
= 1 19618
* 192 1
* 99 67
= 19625 19626
spec 17980 5 17981
spec 19627 600 19628
subst 19624 19617 19608 19629 19622
subst 19610 19617 19611 19623 19630
subst 19610 19611 14915 19616 19631
* 17 13722
* 99 13724
= 19634 6830
refl 19633
law 19636
subst 19635 13722 8116 13752 19637
spec 19598 4706 19599
subst 19607 19633 19608 19638 19639
subst 19607 19608 14915 19632 19640
refl 19546
law 19642
subst 19606 19544 14915 19641 19643
subst 19550 19551 18991 19604 19644
* 18096 7249
+ 19547 19596
= 19646 19647
* 114 2725
* 19649 8
* 19649 5
* 19649 1
+ 19651 19652
= 19650 19653
all 19654
spec 71 18093 310
spec 19655 4706 19656
spec 19648 7419 19657
subst 19543 19546 18991 19645 19658
refl 19540
law 19660
subst 19542 19534 18991 19659 19661
+ 1 19537
= 19538 19663
= 19536 1
* 4821 7419
+ 7503 19666
* 4824 4974
+ 7506 19668
= 19669 1
+ 596 19666
+ 774 19668
= 19672 1256
= 19668 1
* 358 7419
* 1 19675
* 771 4974
* 5 19677
= 19678 56
= 19677 1
* 188 18297
* 194 18300
= 19682 1
* 17 6956
* 99 6958
= 19685 6830
refl 19684
law 19687
subst 19686 6956 597 6984 19688
* 17965 609
spec 17979 609 17982
* 215 609
* 332 818
= 19693 5481
refl 19692
law 19695
subst 19694 215 17965 17987 19696
= 1 19693
spec 17994 609 17995
subst 19698 19692 19681 19699 19696
subst 19683 19692 19690 19697 19700
subst 19683 19690 19684 19691 19701
subst 19683 19684 14910 19689 19702
* 188 19431
* 194 19433
= 19705 260
refl 19704
law 19707
subst 19706 19431 18297 19459 19708
spec 7010 7419 7011
subst 19680 19704 19681 19709 19710
subst 19680 19681 14910 19703 19711
refl 19676
law 19713
subst 19679 19675 14910 19712 19714
spec 7586 7419 7587
subst 19674 19676 14911 19715 19716
refl 19671
law 19718
subst 19673 19666 14911 19717 19719
+ 1 19668
= 19669 19721
refl 19667
law 19723
subst 19722 7503 596 7615 19724
subst 19670 19671 19526 19720 19725
spec 7622 7419 7631
subst 19665 19667 19526 19726 19727
refl 19535
law 19729
subst 19664 19533 19526 19728 19730
subst 19539 19540 19527 19662 19731
* 19523 1
+ 7584 19596
= 19733 19734
spec 7645 18093 7646
spec 19735 19426 19736
subst 19525 19535 19527 19732 19737
subst 19525 19527 18993 19532 19738
* 19521 14964
* 19523 14888
= 19741 19733
refl 19740
law 19743
subst 19742 14964 19426 19500 19744
* 1 14888
= 14989 19746
= 14897 1
+ 0 19521
spec 3 19521 310
+ 0 14968
+ 0 14896
= 19752 2
= 14896 1
* 194 19118
* 186 19121
= 19756 1
+ 6872 19189
+ 6874 19191
= 19759 1
+ 4821 19189
+ 4824 19191
= 19762 7674
refl 19761
law 19764
subst 19763 19189 18093 19214 19765
+ 1 19191
= 19759 19767
refl 19758
law 19769
subst 19768 6872 4821 6898 19770
subst 19760 19761 19521 19766 19771
spec 7687 3753 7688
subst 19757 19758 19521 19772 19773
= 14896 256
refl 14968
law 19776
subst 19775 14967 19118 19398 19777
subst 19754 19755 19521 19774 19778
refl 19751
law 19780
subst 19753 14968 19521 19779 19781
+ 1 14896
= 14897 19783
= 14895 1
* 0 19426
spec 49 19426 310
= 14895 48
refl 14965
law 19789
subst 19788 14964 19426 19500 19790
subst 19785 19786 0 19787 19791
refl 14969
law 19793
subst 19784 14965 0 19792 19794
subst 19748 19751 19749 19782 19795
subst 19748 19749 19521 19750 19796
refl 14970
law 19798
subst 19747 14969 19521 19797 19799
subst 19520 19740 19522 19745 19800
subst 19520 19522 18993 19739 19801
refl 14975
law 19803
subst 19519 14970 18993 19802 19804
subst 18990 19113 18994 19517 19805
subst 18990 18994 18525 19112 19806
refl 18987
law 19808
subst 18989 14975 18525 19807 19809
+ 1 14991
= 14992 19811
= 14988 1
+ 604 14914
+ 14913 19814
+ 594 19815
+ 590 19816
+ 582 19817
+ 19818 19818
+ 782 15034
+ 15033 19820
+ 770 19821
+ 767 19822
+ 763 19823
+ 19824 19824
= 19825 1
+ 19817 19818
+ 582 19827
+ 19823 19824
+ 763 19829
= 19830 843
= 19829 1
+ 582 18518
+ 590 19833
spec 7753 18518 7754
+ 19816 19818
+ 590 19836
+ 19822 19824
+ 767 19838
= 19839 922
= 19838 1
+ 590 18516
+ 582 19842
+ 594 19843
+ 767 18532
+ 763 19845
+ 770 19846
= 19847 1
+ 594 19842
+ 582 19849
+ 770 19845
+ 763 19851
= 19852 843
spec 7776 18516 7777
refl 19850
law 19855
subst 19853 19849 18518 19854 19856
spec 7784 19842 7785
subst 19848 19850 19833 19857 19858
+ 19815 19818
+ 594 19860
+ 19821 19824
+ 770 19862
= 19863 1052
= 19862 1
+ 594 18514
+ 590 19866
+ 582 19867
+ 14913 19868
+ 770 18530
+ 767 19870
+ 763 19871
+ 15033 19872
= 19873 1
+ 14913 19867
+ 582 19875
+ 15033 19871
+ 763 19877
= 19878 843
= 19877 1
+ 14913 19866
+ 590 19881
+ 15033 19870
+ 767 19883
= 19884 922
+ 15033 1052
+ 770 15806
= 19886 19887
spec 15815 594 15816
spec 19888 18514 19889
refl 19882
law 19891
subst 19885 19881 18516 19890 19892
+ 15033 922
+ 767 15806
= 19894 19895
spec 15815 590 15816
spec 19896 19866 19897
subst 19880 19882 19842 19893 19898
refl 19876
law 19900
subst 19879 19875 19842 19899 19901
+ 15033 843
+ 763 15806
= 19903 19904
spec 15815 582 15816
spec 19905 19867 19906
subst 19874 19876 19843 19902 19907
+ 19814 19818
+ 14913 19909
+ 19820 19824
+ 15033 19911
= 19912 15806
= 19911 1
+ 14913 18512
+ 594 19915
+ 590 19916
+ 582 19917
+ 604 19918
+ 15033 18528
+ 770 19920
+ 767 19921
+ 763 19922
+ 782 19923
= 19924 1
+ 604 19917
+ 582 19926
+ 782 19922
+ 763 19928
= 19929 843
= 19928 1
+ 604 19916
+ 590 19932
+ 782 19921
+ 767 19934
= 19935 922
= 19934 1
+ 604 19915
+ 594 19938
+ 782 19920
+ 770 19940
= 19941 1052
+ 782 15806
+ 15033 1878
= 19943 19944
spec 1887 14913 1888
spec 19945 18512 19946
refl 19939
law 19948
subst 19942 19938 18514 19947 19949
spec 7881 19915 7882
subst 19937 19939 19866 19950 19951
refl 19933
law 19953
subst 19936 19932 19866 19952 19954
spec 7890 19916 7891
subst 19931 19933 19867 19955 19956
refl 19927
law 19958
subst 19930 19926 19867 19957 19959
spec 7899 19917 7900
subst 19925 19927 19868 19960 19961
+ 14914 19818
+ 604 19963
+ 15034 19824
+ 782 19965
= 19966 1878
= 19965 1
+ 14914 19817
+ 582 19969
+ 15034 19823
+ 763 19971
= 19972 843
= 19971 1
+ 14914 19816
+ 590 19975
+ 15034 19822
+ 767 19977
= 19978 922
= 19977 1
+ 14914 19815
+ 594 19981
+ 15034 19821
+ 770 19983
= 19984 1052
= 19983 1
+ 14914 19814
+ 14913 19987
+ 15034 19820
+ 15033 19989
= 19990 15806
+ 15034 1878
+ 782 16237
= 19992 19993
spec 16245 604 16246
spec 19994 14914 19995
refl 19988
law 19997
subst 19991 19987 18512 19996 19998
+ 15034 15806
+ 15033 16237
= 20000 20001
spec 16245 14913 16246
spec 20002 19814 20003
subst 19986 19988 19915 19999 20004
refl 19982
law 20006
subst 19985 19981 19915 20005 20007
+ 15034 1052
+ 770 16237
= 20009 20010
spec 16245 594 16246
spec 20011 19815 20012
subst 19980 19982 19916 20008 20013
refl 19976
law 20015
subst 19979 19975 19916 20014 20016
+ 15034 922
+ 767 16237
= 20018 20019
spec 16245 590 16246
spec 20020 19816 20021
subst 19974 19976 19917 20017 20022
refl 19970
law 20024
subst 19973 19969 19917 20023 20025
+ 15034 843
+ 763 16237
= 20027 20028
spec 16245 582 16246
spec 20029 19817 20030
subst 19968 19970 19918 20026 20031
refl 19964
law 20033
subst 19967 19963 19918 20032 20034
+ 19820 1
= 20036 19993
spec 3005 14914 3006
spec 20037 19818 20038
subst 19914 19964 19919 20035 20039
subst 19914 19919 19868 19962 20040
refl 19910
law 20042
subst 19913 19909 19868 20041 20043
+ 19821 1
+ 15033 20036
= 20045 20046
spec 17131 19814 17132
spec 20047 19818 20048
subst 19865 19910 19869 20044 20049
subst 19865 19869 19843 19908 20050
refl 19861
law 20052
subst 19864 19860 19843 20051 20053
+ 19822 1
+ 770 20045
= 20055 20056
spec 3105 19815 3106
spec 20057 19818 20058
subst 19841 19861 19844 20054 20059
subst 19841 19844 19833 19859 20060
refl 19837
law 20062
subst 19840 19836 19833 20061 20063
+ 19823 1
+ 767 20055
= 20065 20066
spec 3130 19816 3131
spec 20067 19818 20068
subst 19832 19837 19834 20064 20069
subst 19832 19834 18520 19835 20070
refl 19828
law 20072
subst 19831 19827 18520 20071 20073
+ 19824 1
+ 763 20065
= 20075 20076
spec 3155 19817 3156
spec 20077 19818 20078
subst 19826 19828 18521 20074 20079
+ 19818 14961
+ 19824 14987
= 20082 20075
= 14987 1
+ 8029 17965
+ 4640 20085
* 8701 20086
+ 8037 5023
+ 8036 20088
* 8703 20089
= 20090 1
+ 594 14913
+ 582 20092
+ 590 19814
+ 20093 20094
+ 770 15033
+ 763 20096
+ 767 19820
+ 20097 20098
= 20099 1
+ 20092 20094
+ 582 20101
+ 20096 20098
+ 763 20103
= 20104 843
= 20103 1
+ 590 19815
+ 594 20107
spec 7776 19815 7777
+ 14913 20094
+ 594 20110
+ 15033 20098
+ 770 20112
= 20113 1052
spec 19896 19814 19897
refl 20111
law 20116
subst 20114 20110 20107 20115 20117
+ 20096 1
= 20119 19887
spec 3105 14913 3106
spec 20120 20094 20121
subst 20106 20111 20108 20118 20122
subst 20106 20108 19817 20109 20123
refl 20102
law 20125
subst 20105 20101 19817 20124 20126
+ 20097 1
+ 763 20119
= 20128 20129
spec 3155 20092 3156
spec 20130 20094 20131
subst 20100 20102 19818 20127 20132
* 8025 20086
* 8026 20086
+ 20134 20135
* 8032 20089
* 8033 20089
+ 20137 20138
= 20139 1
+ 20093 20135
+ 20097 20138
= 20142 20128
= 20138 1
* 8026 20085
+ 8245 20145
* 8033 20088
+ 8248 20147
= 20148 1
+ 590 20145
+ 767 20147
= 20151 922
= 20147 1
* 8026 17965
+ 8246 20154
* 8033 5023
+ 8249 20156
= 20157 1
+ 604 20154
+ 782 20156
= 20160 1878
= 20156 1
* 609 17965
* 5 20163
* 818 5023
* 17 20165
= 20166 67
= 20165 1
* 17 358
* 114 20169
* 99 771
* 197 20171
= 20172 1
* 7419 358
spec 18313 358 18314
* 120 358
* 226 771
= 20177 4716
refl 20176
law 20179
subst 20178 120 7419 18319 20180
= 1 20177
spec 18326 358 18327
subst 20182 20176 20170 20183 20180
subst 20173 20176 20174 20181 20184
subst 20173 20174 14910 20175 20185
* 194 17965
* 114 20187
* 186 5023
* 197 20189
= 20190 494
= 20189 1
* 17 359
* 99 195
= 20194 6830
refl 20193
law 20196
subst 20195 359 358 6881 20197
* 4708 188
spec 18213 188 18214
* 340 188
* 18203 194
= 20202 441
refl 20201
law 20204
subst 20203 340 4708 18206 20205
= 1 20202
spec 18225 188 18226
subst 20207 20201 20187 20208 20205
subst 20192 20201 20199 20206 20209
subst 20192 20199 20193 20200 20210
subst 20192 20193 20169 20198 20211
refl 20188
law 20213
subst 20191 20187 20169 20212 20214
spec 4278 17965 4279
subst 20168 20188 20170 20215 20216
subst 20168 20170 14910 20186 20217
refl 20164
law 20219
subst 20167 20163 14910 20218 20220
spec 8319 17965 8320
subst 20162 20164 14914 20221 20222
refl 20159
law 20224
subst 20161 20154 14914 20223 20225
+ 1 20156
= 20157 20227
refl 20155
law 20229
subst 20228 8246 604 8322 20230
subst 20158 20159 19814 20226 20231
* 8033 8595
+ 8249 8317
= 20233 20234
spec 8421 8029 8422
spec 20235 17965 20236
subst 20153 20155 19814 20232 20237
refl 20150
law 20239
subst 20152 20145 19814 20238 20240
+ 1 20147
= 20148 20242
refl 20146
law 20244
subst 20243 8245 590 8407 20245
subst 20149 20150 20094 20241 20246
spec 8414 20085 8423
subst 20144 20146 20094 20247 20248
refl 20141
law 20250
subst 20143 20135 20094 20249 20251
+ 1 20138
= 20139 20253
= 20137 1
* 8025 20085
+ 8449 20256
* 8032 20088
+ 8452 20258
= 20259 1
+ 582 20256
+ 763 20258
= 20262 843
= 20258 1
* 8025 17965
+ 8450 20265
* 8032 5023
+ 8453 20267
= 20268 1
+ 594 20265
+ 770 20267
= 20271 1052
= 20267 1
* 613 17965
* 1 20274
* 785 5023
* 5 20276
= 20277 56
= 20276 1
* 197 20169
* 189 20171
= 20281 1
* 3753 358
spec 18110 358 18111
* 234 358
* 214 771
= 20286 4716
refl 20285
law 20288
subst 20287 234 3753 18116 20289
= 1 20286
spec 18123 358 18124
subst 20291 20285 20280 20292 20289
subst 20282 20285 20283 20290 20293
subst 20282 20283 14912 20284 20294
* 197 20187
* 189 20189
= 20297 224
refl 20296
law 20299
subst 20298 20187 20169 20212 20300
spec 3970 17965 3971
subst 20279 20296 20280 20301 20302
subst 20279 20280 14912 20295 20303
refl 20275
law 20305
subst 20278 20274 14912 20304 20306
spec 8480 17965 8481
subst 20273 20275 14913 20307 20308
refl 20270
law 20310
subst 20272 20265 14913 20309 20311
+ 1 20267
= 20268 20313
refl 20266
law 20315
subst 20314 8450 594 8483 20316
subst 20269 20270 20092 20312 20317
* 8032 8595
+ 8453 8478
= 20319 20320
spec 8562 8029 8563
spec 20321 17965 20322
subst 20264 20266 20092 20318 20323
refl 20261
law 20325
subst 20263 20256 20092 20324 20326
+ 1 20258
= 20259 20328
refl 20257
law 20330
subst 20329 8449 582 8548 20331
subst 20260 20261 20093 20327 20332
spec 8555 20085 8564
subst 20255 20257 20093 20333 20334
refl 20136
law 20336
subst 20254 20134 20093 20335 20337
subst 20140 20141 20095 20252 20338
* 8703 1
+ 8478 8317
= 20340 20341
spec 8578 8026 8579
spec 20342 20086 20343
subst 20091 20136 20095 20339 20344
subst 20091 20095 19818 20133 20345
* 8701 14957
* 8703 14884
= 20348 20340
= 14884 1
+ 17965 8030
+ 5023 8038
= 20352 1
+ 17965 8029
+ 4640 20354
+ 5023 8037
+ 8036 20356
= 20357 8226
+ 5023 1
+ 1 5023
= 20359 20360
spec 15 17965 310
spec 20361 8029 20362
refl 20355
law 20364
subst 20358 20354 20085 20363 20365
+ 5023 8226
+ 8036 20359
= 20367 20368
+ 5026 8
+ 5026 1
+ 5 20371
= 20370 20372
all 20373
spec 34 17965 310
spec 20374 4640 20375
spec 20369 8029 20376
subst 20353 20355 20086 20366 20377
+ 17965 661
+ 5023 423
= 20380 20359
refl 20379
law 20382
subst 20381 661 8030 8677 20383
= 14884 8681
= 14883 1
+ 0 17965
spec 3 17965 310
+ 0 215
+ 0 332
= 20390 2
refl 20389
law 20392
subst 20391 215 17965 17987 20393
+ 1 332
= 14883 20395
refl 14956
law 20397
subst 20396 517 0 5945 20398
subst 20386 20389 20387 20394 20399
subst 20386 20387 17965 20388 20400
refl 14957
law 20402
subst 20385 14956 17965 20401 20403
subst 20350 20379 20351 20384 20404
subst 20350 20351 20086 20378 20405
refl 20347
law 20407
subst 20349 14957 20086 20406 20408
* 1 14884
= 14987 20410
= 14881 1
+ 0 8701
spec 3 8701 310
+ 0 666
+ 0 416
= 20416 2
refl 20415
law 20418
subst 20417 666 8701 8820 20419
= 14881 8824
= 14880 1
= 14880 17711
refl 14958
law 20424
subst 20423 655 0 4318 20425
subst 20422 17704 4154 17710 20426
subst 20422 4154 0 4156 20427
refl 14959
law 20429
subst 20421 14958 0 20428 20430
subst 20412 20415 20413 20420 20431
subst 20412 20413 8701 20414 20432
refl 14961
law 20434
subst 20411 14959 8701 20433 20435
subst 20084 20347 20087 20409 20436
subst 20084 20087 19818 20346 20437
refl 20081
law 20439
subst 20083 14961 19818 20438 20440
+ 1 14987
= 14988 20442
= 14986 1
* 20086 8701
* 20089 8703
= 20446 1
+ 582 590
+ 20448 19816
+ 763 767
+ 20450 1
= 20451 7752
spec 3155 590 3156
spec 20452 19816 20453
* 4640 8701
* 20085 8701
+ 20455 20456
* 8036 8703
* 20088 8703
+ 20458 20459
= 20460 1
+ 20448 20456
+ 20450 20459
= 20463 20451
= 20459 1
+ 594 604
+ 14913 14914
+ 20466 20467
+ 770 782
+ 15033 15034
+ 20469 20470
= 20471 1
+ 604 20467
+ 594 20473
+ 782 20470
+ 770 20475
= 20476 1052
spec 19945 14914 19946
refl 20474
law 20479
subst 20477 20473 19815 20478 20480
+ 20469 1
= 20482 7880
spec 3105 604 3106
spec 20483 20467 20484
subst 20472 20474 19816 20481 20485
* 8029 8701
* 17965 8701
+ 20487 20488
* 8037 8703
* 5023 8703
+ 20490 20491
= 20492 1
+ 20466 20488
+ 20469 20491
= 20495 20482
= 20491 1
* 17965 8025
* 17965 8026
+ 20498 20499
* 5023 8032
* 5023 8033
+ 20501 20502
= 20503 1
+ 14913 20499
+ 15033 20502
= 20506 15806
= 20502 1
* 17 7412
* 99 7414
= 20510 1
* 4051 597
spec 19614 597 19615
* 66 597
* 192 775
= 20515 7427
refl 20514
law 20517
subst 20516 66 4051 19620 20518
= 1 20515
spec 19627 597 19628
subst 20520 20514 20509 20521 20518
subst 20511 20514 20512 20519 20522
subst 20511 20512 14914 20513 20523
* 17 14525
* 99 14527
= 20526 6830
refl 20525
law 20528
subst 20527 14525 7412 14550 20529
spec 17979 8026 17982
subst 20508 20525 20509 20530 20531
subst 20508 20509 14914 20524 20532
refl 20505
law 20534
subst 20507 20499 14914 20533 20535
+ 1 20502
= 20503 20537
= 20501 1
* 17 6819
* 99 6821
= 20541 1
* 370 600
spec 19242 600 19243
* 67 600
* 122 778
= 20546 6833
refl 20545
law 20548
subst 20547 67 370 19250 20549
= 1 20546
spec 3759 600 19255
subst 20551 20545 20540 20552 20549
subst 20542 20545 20543 20550 20553
subst 20542 20543 14913 20544 20554
* 17 14573
* 99 14575
= 20557 6830
refl 20556
law 20559
subst 20558 14573 6819 14598 20560
spec 17979 8025 17982
subst 20539 20556 20540 20561 20562
subst 20539 20540 14913 20555 20563
refl 20500
law 20565
subst 20538 20498 14913 20564 20566
subst 20504 20505 20467 20536 20567
* 5023 8710
+ 20501 17977
= 20569 20570
* 5026 8
* 5026 5
+ 20573 5081
= 20572 20574
all 20575
spec 71 17965 310
spec 20576 8025 20577
spec 20571 8026 20578
subst 20497 20500 20467 20568 20579
refl 20494
law 20581
subst 20496 20488 20467 20580 20582
+ 1 20491
= 20492 20584
= 20490 1
+ 8911 8922
+ 8914 8925
= 20588 1
+ 594 8922
+ 770 8925
= 20591 1052
refl 20590
law 20593
subst 20592 8922 604 9069 20594
+ 1 8925
= 20588 20596
refl 20587
law 20598
subst 20597 8911 594 9154 20599
subst 20589 20590 20466 20595 20600
spec 9161 8026 9162
subst 20586 20587 20466 20601 20602
refl 20489
law 20604
subst 20585 20487 20466 20603 20605
subst 20493 20494 20468 20583 20606
* 20088 1
+ 8992 17977
= 20608 20609
+ 9077 5
* 20611 1
+ 9080 56
= 20612 20613
all 20614
spec 77 8029 310
spec 20615 17965 20616
spec 20610 8701 20617
subst 20465 20489 20468 20607 20618
subst 20465 20468 19816 20486 20619
refl 20462
law 20621
subst 20464 20456 19816 20620 20622
+ 1 20459
= 20460 20624
= 20458 1
+ 9171 9182
+ 9174 9185
= 20628 1
+ 582 9182
+ 763 9185
= 20631 843
refl 20630
law 20633
subst 20632 9182 590 9258 20634
+ 1 9185
= 20628 20636
refl 20627
law 20638
subst 20637 9171 582 9318 20639
subst 20629 20630 20448 20635 20640
spec 9325 8026 9326
subst 20626 20627 20448 20641 20642
refl 20457
law 20644
subst 20625 20455 20448 20643 20645
subst 20461 20462 20449 20623 20646
* 20089 1
+ 9227 20608
= 20648 20649
spec 9340 20085 9341
spec 20650 8701 20651
subst 20447 20457 20449 20647 20652
subst 20447 20449 19818 20454 20653
* 20086 14959
* 20089 14881
= 20656 20648
refl 20655
law 20658
subst 20657 14959 8701 20433 20659
* 1 14881
= 14986 20661
refl 14960
law 20663
subst 20662 14957 20086 20406 20664
subst 20444 20655 20445 20660 20665
subst 20444 20445 19818 20654 20666
refl 14962
law 20668
subst 20443 14960 19818 20667 20669
subst 19813 20081 19819 20441 20670
subst 19813 19819 18521 20080 20671
refl 14976
law 20673
subst 19812 14962 18521 20672 20674
subst 18510 18987 18526 19810 20675
subst 18510 18526 15017 18986 20676
refl 14985
law 20678
subst 18509 14976 15017 20677 20679
subst 14998 17252 15029 18507 20680
subst 14998 15029 14955 17251 20681
subst 14997 14985 14955 20682 20679
+ 14915 15018
+ 14915 20684
+ 14914 20685
+ 14914 20686
+ 606 20687
+ 605 20688
+ 603 20689
+ 14913 20690
+ 14913 20691
+ 14911 20692
+ 14911 20693
+ 592 20694
+ 592 20695
+ 592 20696
+ 592 20697
+ 588 20698
+ 585 20699
+ 578 20700
+ 604 14999
+ 604 20702
+ 596 20703
+ 596 20704
+ 594 20705
+ 594 20706
+ 590 20707
+ 590 20708
+ 582 20709
+ 582 20710
+ 20701 20711
+ 15035 15064
+ 15035 20713
+ 15034 20714
+ 15034 20715
+ 817 20716
+ 816 20717
+ 815 20718
+ 15033 20719
+ 15033 20720
+ 15031 20721
+ 15031 20722
+ 814 20723
+ 814 20724
+ 814 20725
+ 814 20726
+ 813 20727
+ 811 20728
+ 809 20729
+ 782 15038
+ 782 20731
+ 774 20732
+ 774 20733
+ 770 20734
+ 770 20735
+ 767 20736
+ 767 20737
+ 763 20738
+ 763 20739
+ 20730 20740
= 20741 1
+ 20700 20711
+ 578 20743
+ 20729 20740
+ 809 20745
= 20746 841
= 20745 1
+ 582 14951
+ 582 20749
+ 585 20750
+ 767 15123
+ 813 20752
+ 763 20753
+ 763 20754
+ 811 20755
= 20756 1
+ 585 20749
+ 582 20758
+ 811 20754
+ 763 20760
= 20761 843
spec 9456 14951 9462
refl 20759
law 20764
subst 20762 20758 14953 20763 20765
spec 9456 20749 9462
subst 20757 20759 14954 20766 20767
+ 20699 20711
+ 585 20769
+ 20728 20740
+ 811 20771
= 20772 918
= 20771 1
+ 582 14950
+ 582 20775
+ 588 20776
+ 763 20752
+ 763 20778
+ 813 20779
= 20780 1
+ 588 20775
+ 582 20782
+ 813 20778
+ 763 20784
= 20785 843
spec 9489 14950 9495
refl 20783
law 20788
subst 20786 20782 20749 20787 20789
spec 9489 20775 9495
subst 20781 20783 20750 20790 20791
+ 20698 20711
+ 588 20793
+ 20727 20740
+ 813 20795
= 20796 920
= 20795 1
+ 590 14947
+ 590 20799
+ 582 20800
+ 582 20801
+ 592 20802
+ 767 15121
+ 767 20804
+ 763 20805
+ 763 20806
+ 814 20807
= 20808 1
+ 592 20801
+ 582 20810
+ 814 20806
+ 763 20812
= 20813 843
= 20812 1
+ 592 20800
+ 582 20816
+ 814 20805
+ 763 20818
= 20819 843
= 20818 1
+ 592 20799
+ 590 20822
+ 814 20804
+ 767 20824
= 20825 922
spec 9538 14947 9544
refl 20823
law 20828
subst 20826 20822 14949 20827 20829
spec 9538 20799 9544
subst 20821 20823 14950 20830 20831
refl 20817
law 20833
subst 20820 20816 14950 20832 20834
spec 9556 20800 9557
subst 20815 20817 20775 20835 20836
refl 20811
law 20838
subst 20814 20810 20775 20837 20839
spec 9556 20801 9557
subst 20809 20811 20776 20840 20841
+ 20697 20711
+ 592 20843
+ 20726 20740
+ 814 20845
= 20846 1037
= 20845 1
+ 590 14946
+ 590 20849
+ 582 20850
+ 582 20851
+ 592 20852
+ 767 15120
+ 767 20854
+ 763 20855
+ 763 20856
+ 814 20857
= 20858 1
+ 592 20851
+ 582 20860
+ 814 20856
+ 763 20862
= 20863 843
= 20862 1
+ 592 20850
+ 582 20866
+ 814 20855
+ 763 20868
= 20869 843
= 20868 1
+ 592 20849
+ 590 20872
+ 814 20854
+ 767 20874
= 20875 922
spec 9538 14946 9544
refl 20873
law 20878
subst 20876 20872 20799 20877 20879
spec 9538 20849 9544
subst 20871 20873 20800 20880 20881
refl 20867
law 20883
subst 20870 20866 20800 20882 20884
spec 9556 20850 9557
subst 20865 20867 20801 20885 20886
refl 20861
law 20888
subst 20864 20860 20801 20887 20889
spec 9556 20851 9557
subst 20859 20861 20802 20890 20891
+ 20696 20711
+ 592 20893
+ 20725 20740
+ 814 20895
= 20896 1037
= 20895 1
+ 590 14945
+ 590 20899
+ 582 20900
+ 582 20901
+ 592 20902
+ 767 15119
+ 767 20904
+ 763 20905
+ 763 20906
+ 814 20907
= 20908 1
+ 592 20901
+ 582 20910
+ 814 20906
+ 763 20912
= 20913 843
= 20912 1
+ 592 20900
+ 582 20916
+ 814 20905
+ 763 20918
= 20919 843
= 20918 1
+ 592 20899
+ 590 20922
+ 814 20904
+ 767 20924
= 20925 922
spec 9538 14945 9544
refl 20923
law 20928
subst 20926 20922 20849 20927 20929
spec 9538 20899 9544
subst 20921 20923 20850 20930 20931
refl 20917
law 20933
subst 20920 20916 20850 20932 20934
spec 9556 20900 9557
subst 20915 20917 20851 20935 20936
refl 20911
law 20938
subst 20914 20910 20851 20937 20939
spec 9556 20901 9557
subst 20909 20911 20852 20940 20941
+ 20695 20711
+ 592 20943
+ 20724 20740
+ 814 20945
= 20946 1037
= 20945 1
+ 590 14944
+ 590 20949
+ 582 20950
+ 582 20951
+ 592 20952
+ 767 15118
+ 767 20954
+ 763 20955
+ 763 20956
+ 814 20957
= 20958 1
+ 592 20951
+ 582 20960
+ 814 20956
+ 763 20962
= 20963 843
= 20962 1
+ 592 20950
+ 582 20966
+ 814 20955
+ 763 20968
= 20969 843
= 20968 1
+ 592 20949
+ 590 20972
+ 814 20954
+ 767 20974
= 20975 922
spec 9538 14944 9544
refl 20973
law 20978
subst 20976 20972 20899 20977 20979
spec 9538 20949 9544
subst 20971 20973 20900 20980 20981
refl 20967
law 20983
subst 20970 20966 20900 20982 20984
spec 9556 20950 9557
subst 20965 20967 20901 20985 20986
refl 20961
law 20988
subst 20964 20960 20901 20987 20989
spec 9556 20951 9557
subst 20959 20961 20902 20990 20991
+ 20694 20711
+ 592 20993
+ 20723 20740
+ 814 20995
= 20996 1037
= 20995 1
+ 596 14939
+ 596 20999
+ 594 21000
+ 594 21001
+ 590 21002
+ 590 21003
+ 582 21004
+ 582 21005
+ 14911 21006
+ 774 15113
+ 774 21008
+ 770 21009
+ 770 21010
+ 767 21011
+ 767 21012
+ 763 21013
+ 763 21014
+ 15031 21015
= 21016 1
+ 14911 21005
+ 582 21018
+ 15031 21014
+ 763 21020
= 21021 843
= 21020 1
+ 14911 21004
+ 582 21024
+ 15031 21013
+ 763 21026
= 21027 843
= 21026 1
+ 14911 21003
+ 590 21030
+ 15031 21012
+ 767 21032
= 21033 922
= 21032 1
+ 14911 21002
+ 590 21036
+ 15031 21011
+ 767 21038
= 21039 922
= 21038 1
+ 14911 21001
+ 594 21042
+ 15031 21010
+ 770 21044
= 21045 1052
= 21044 1
+ 14911 21000
+ 594 21048
+ 15031 21009
+ 770 21050
= 21051 1052
= 21050 1
+ 14911 20999
+ 596 21054
+ 15031 21008
+ 774 21056
= 21057 1256
spec 19010 14939 19011
refl 21055
law 21060
subst 21058 21054 14941 21059 21061
spec 19010 20999 19011
subst 21053 21055 14942 21062 21063
refl 21049
law 21065
subst 21052 21048 14942 21064 21066
+ 15031 1052
+ 770 15603
= 21068 21069
spec 15612 594 15613
spec 21070 21000 21071
subst 21047 21049 14943 21067 21072
refl 21043
law 21074
subst 21046 21042 14943 21073 21075
spec 21070 21001 21071
subst 21041 21043 14944 21076 21077
refl 21037
law 21079
subst 21040 21036 14944 21078 21080
+ 15031 922
+ 767 15603
= 21082 21083
spec 15612 590 15613
spec 21084 21002 21085
subst 21035 21037 20949 21081 21086
refl 21031
law 21088
subst 21034 21030 20949 21087 21089
spec 21084 21003 21085
subst 21029 21031 20950 21090 21091
refl 21025
law 21093
subst 21028 21024 20950 21092 21094
+ 15031 843
+ 763 15603
= 21096 21097
spec 15612 582 15613
spec 21098 21004 21099
subst 21023 21025 20951 21095 21100
refl 21019
law 21102
subst 21022 21018 20951 21101 21103
spec 21098 21005 21099
subst 21017 21019 20952 21104 21105
+ 20693 20711
+ 14911 21107
+ 20722 20740
+ 15031 21109
= 21110 15603
= 21109 1
+ 596 14938
+ 596 21113
+ 594 21114
+ 594 21115
+ 590 21116
+ 590 21117
+ 582 21118
+ 582 21119
+ 14911 21120
+ 774 15112
+ 774 21122
+ 770 21123
+ 770 21124
+ 767 21125
+ 767 21126
+ 763 21127
+ 763 21128
+ 15031 21129
= 21130 1
+ 14911 21119
+ 582 21132
+ 15031 21128
+ 763 21134
= 21135 843
= 21134 1
+ 14911 21118
+ 582 21138
+ 15031 21127
+ 763 21140
= 21141 843
= 21140 1
+ 14911 21117
+ 590 21144
+ 15031 21126
+ 767 21146
= 21147 922
= 21146 1
+ 14911 21116
+ 590 21150
+ 15031 21125
+ 767 21152
= 21153 922
= 21152 1
+ 14911 21115
+ 594 21156
+ 15031 21124
+ 770 21158
= 21159 1052
= 21158 1
+ 14911 21114
+ 594 21162
+ 15031 21123
+ 770 21164
= 21165 1052
= 21164 1
+ 14911 21113
+ 596 21168
+ 15031 21122
+ 774 21170
= 21171 1256
spec 19010 14938 19011
refl 21169
law 21174
subst 21172 21168 20999 21173 21175
spec 19010 21113 19011
subst 21167 21169 21000 21176 21177
refl 21163
law 21179
subst 21166 21162 21000 21178 21180
spec 21070 21114 21071
subst 21161 21163 21001 21181 21182
refl 21157
law 21184
subst 21160 21156 21001 21183 21185
spec 21070 21115 21071
subst 21155 21157 21002 21186 21187
refl 21151
law 21189
subst 21154 21150 21002 21188 21190
spec 21084 21116 21085
subst 21149 21151 21003 21191 21192
refl 21145
law 21194
subst 21148 21144 21003 21193 21195
spec 21084 21117 21085
subst 21143 21145 21004 21196 21197
refl 21139
law 21199
subst 21142 21138 21004 21198 21200
spec 21098 21118 21099
subst 21137 21139 21005 21201 21202
refl 21133
law 21204
subst 21136 21132 21005 21203 21205
spec 21098 21119 21099
subst 21131 21133 21006 21206 21207
+ 20692 20711
+ 14911 21209
+ 20721 20740
+ 15031 21211
= 21212 15603
= 21211 1
+ 596 14937
+ 596 21215
+ 594 21216
+ 594 21217
+ 590 21218
+ 590 21219
+ 582 21220
+ 582 21221
+ 14913 21222
+ 774 15111
+ 774 21224
+ 770 21225
+ 770 21226
+ 767 21227
+ 767 21228
+ 763 21229
+ 763 21230
+ 15033 21231
= 21232 1
+ 14913 21221
+ 582 21234
+ 15033 21230
+ 763 21236
= 21237 843
= 21236 1
+ 14913 21220
+ 582 21240
+ 15033 21229
+ 763 21242
= 21243 843
= 21242 1
+ 14913 21219
+ 590 21246
+ 15033 21228
+ 767 21248
= 21249 922
= 21248 1
+ 14913 21218
+ 590 21252
+ 15033 21227
+ 767 21254
= 21255 922
= 21254 1
+ 14913 21217
+ 594 21258
+ 15033 21226
+ 770 21260
= 21261 1052
= 21260 1
+ 14913 21216
+ 594 21264
+ 15033 21225
+ 770 21266
= 21267 1052
= 21266 1
+ 14913 21215
+ 596 21270
+ 15033 21224
+ 774 21272
= 21273 1256
spec 18623 14937 18624
refl 21271
law 21276
subst 21274 21270 21113 21275 21277
spec 18623 21215 18624
subst 21269 21271 21114 21278 21279
refl 21265
law 21281
subst 21268 21264 21114 21280 21282
spec 19888 21216 19889
subst 21263 21265 21115 21283 21284
refl 21259
law 21286
subst 21262 21258 21115 21285 21287
spec 19888 21217 19889
subst 21257 21259 21116 21288 21289
refl 21253
law 21291
subst 21256 21252 21116 21290 21292
spec 19896 21218 19897
subst 21251 21253 21117 21293 21294
refl 21247
law 21296
subst 21250 21246 21117 21295 21297
spec 19896 21219 19897
subst 21245 21247 21118 21298 21299
refl 21241
law 21301
subst 21244 21240 21118 21300 21302
spec 19905 21220 19906
subst 21239 21241 21119 21303 21304
refl 21235
law 21306
subst 21238 21234 21119 21305 21307
spec 19905 21221 19906
subst 21233 21235 21120 21308 21309
+ 20691 20711
+ 14913 21311
+ 20720 20740
+ 15033 21313
= 21314 15806
= 21313 1
+ 596 14936
+ 596 21317
+ 594 21318
+ 594 21319
+ 590 21320
+ 590 21321
+ 582 21322
+ 582 21323
+ 14913 21324
+ 774 15110
+ 774 21326
+ 770 21327
+ 770 21328
+ 767 21329
+ 767 21330
+ 763 21331
+ 763 21332
+ 15033 21333
= 21334 1
+ 14913 21323
+ 582 21336
+ 15033 21332
+ 763 21338
= 21339 843
= 21338 1
+ 14913 21322
+ 582 21342
+ 15033 21331
+ 763 21344
= 21345 843
= 21344 1
+ 14913 21321
+ 590 21348
+ 15033 21330
+ 767 21350
= 21351 922
= 21350 1
+ 14913 21320
+ 590 21354
+ 15033 21329
+ 767 21356
= 21357 922
= 21356 1
+ 14913 21319
+ 594 21360
+ 15033 21328
+ 770 21362
= 21363 1052
= 21362 1
+ 14913 21318
+ 594 21366
+ 15033 21327
+ 770 21368
= 21369 1052
= 21368 1
+ 14913 21317
+ 596 21372
+ 15033 21326
+ 774 21374
= 21375 1256
spec 18623 14936 18624
refl 21373
law 21378
subst 21376 21372 21215 21377 21379
spec 18623 21317 18624
subst 21371 21373 21216 21380 21381
refl 21367
law 21383
subst 21370 21366 21216 21382 21384
spec 19888 21318 19889
subst 21365 21367 21217 21385 21386
refl 21361
law 21388
subst 21364 21360 21217 21387 21389
spec 19888 21319 19889
subst 21359 21361 21218 21390 21391
refl 21355
law 21393
subst 21358 21354 21218 21392 21394
spec 19896 21320 19897
subst 21353 21355 21219 21395 21396
refl 21349
law 21398
subst 21352 21348 21219 21397 21399
spec 19896 21321 19897
subst 21347 21349 21220 21400 21401
refl 21343
law 21403
subst 21346 21342 21220 21402 21404
spec 19905 21322 19906
subst 21341 21343 21221 21405 21406
refl 21337
law 21408
subst 21340 21336 21221 21407 21409
spec 19905 21323 19906
subst 21335 21337 21222 21410 21411
+ 20690 20711
+ 14913 21413
+ 20719 20740
+ 15033 21415
= 21416 15806
= 21415 1
+ 596 14935
+ 596 21419
+ 594 21420
+ 594 21421
+ 590 21422
+ 590 21423
+ 582 21424
+ 582 21425
+ 603 21426
+ 774 15109
+ 774 21428
+ 770 21429
+ 770 21430
+ 767 21431
+ 767 21432
+ 763 21433
+ 763 21434
+ 815 21435
= 21436 1
+ 603 21425
+ 582 21438
+ 815 21434
+ 763 21440
= 21441 843
= 21440 1
+ 603 21424
+ 582 21444
+ 815 21433
+ 763 21446
= 21447 843
= 21446 1
+ 603 21423
+ 590 21450
+ 815 21432
+ 767 21452
= 21453 922
= 21452 1
+ 603 21422
+ 590 21456
+ 815 21431
+ 767 21458
= 21459 922
= 21458 1
+ 603 21421
+ 594 21462
+ 815 21430
+ 770 21464
= 21465 1052
= 21464 1
+ 603 21420
+ 594 21468
+ 815 21429
+ 770 21470
= 21471 1052
= 21470 1
+ 603 21419
+ 596 21474
+ 815 21428
+ 774 21476
= 21477 1256
spec 10203 14935 10204
refl 21475
law 21480
subst 21478 21474 21317 21479 21481
spec 10203 21419 10204
subst 21473 21475 21318 21482 21483
refl 21469
law 21485
subst 21472 21468 21318 21484 21486
spec 10216 21420 10217
subst 21467 21469 21319 21487 21488
refl 21463
law 21490
subst 21466 21462 21319 21489 21491
spec 10216 21421 10217
subst 21461 21463 21320 21492 21493
refl 21457
law 21495
subst 21460 21456 21320 21494 21496
spec 10230 21422 10231
subst 21455 21457 21321 21497 21498
refl 21451
law 21500
subst 21454 21450 21321 21499 21501
spec 10230 21423 10231
subst 21449 21451 21322 21502 21503
refl 21445
law 21505
subst 21448 21444 21322 21504 21506
spec 10244 21424 10245
subst 21443 21445 21323 21507 21508
refl 21439
law 21510
subst 21442 21438 21323 21509 21511
spec 10244 21425 10245
subst 21437 21439 21324 21512 21513
+ 20689 20711
+ 603 21515
+ 20718 20740
+ 815 21517
= 21518 1876
= 21517 1
+ 604 14932
+ 604 21521
+ 596 21522
+ 596 21523
+ 594 21524
+ 594 21525
+ 590 21526
+ 590 21527
+ 582 21528
+ 582 21529
+ 605 21530
+ 782 15106
+ 782 21532
+ 774 21533
+ 774 21534
+ 770 21535
+ 770 21536
+ 767 21537
+ 767 21538
+ 763 21539
+ 763 21540
+ 816 21541
= 21542 1
+ 605 21529
+ 582 21544
+ 816 21540
+ 763 21546
= 21547 843
= 21546 1
+ 605 21528
+ 582 21550
+ 816 21539
+ 763 21552
= 21553 843
= 21552 1
+ 605 21527
+ 590 21556
+ 816 21538
+ 767 21558
= 21559 922
= 21558 1
+ 605 21526
+ 590 21562
+ 816 21537
+ 767 21564
= 21565 922
= 21564 1
+ 605 21525
+ 594 21568
+ 816 21536
+ 770 21570
= 21571 1052
= 21570 1
+ 605 21524
+ 594 21574
+ 816 21535
+ 770 21576
= 21577 1052
= 21576 1
+ 605 21523
+ 596 21580
+ 816 21534
+ 774 21582
= 21583 1256
= 21582 1
+ 605 21522
+ 596 21586
+ 816 21533
+ 774 21588
= 21589 1256
= 21588 1
+ 605 21521
+ 604 21592
+ 816 21532
+ 782 21594
= 21595 1878
spec 10337 14932 10338
refl 21593
law 21598
subst 21596 21592 14934 21597 21599
spec 10337 21521 10338
subst 21591 21593 14935 21600 21601
refl 21587
law 21603
subst 21590 21586 14935 21602 21604
spec 10350 21522 10351
subst 21585 21587 21419 21605 21606
refl 21581
law 21608
subst 21584 21580 21419 21607 21609
spec 10350 21523 10351
subst 21579 21581 21420 21610 21611
refl 21575
law 21613
subst 21578 21574 21420 21612 21614
spec 10364 21524 10365
subst 21573 21575 21421 21615 21616
refl 21569
law 21618
subst 21572 21568 21421 21617 21619
spec 10364 21525 10365
subst 21567 21569 21422 21620 21621
refl 21563
law 21623
subst 21566 21562 21422 21622 21624
spec 10378 21526 10379
subst 21561 21563 21423 21625 21626
refl 21557
law 21628
subst 21560 21556 21423 21627 21629
spec 10378 21527 10379
subst 21555 21557 21424 21630 21631
refl 21551
law 21633
subst 21554 21550 21424 21632 21634
spec 10392 21528 10393
subst 21549 21551 21425 21635 21636
refl 21545
law 21638
subst 21548 21544 21425 21637 21639
spec 10392 21529 10393
subst 21543 21545 21426 21640 21641
+ 20688 20711
+ 605 21643
+ 20717 20740
+ 816 21645
= 21646 2125
= 21645 1
+ 604 14931
+ 604 21649
+ 596 21650
+ 596 21651
+ 594 21652
+ 594 21653
+ 590 21654
+ 590 21655
+ 582 21656
+ 582 21657
+ 606 21658
+ 782 15105
+ 782 21660
+ 774 21661
+ 774 21662
+ 770 21663
+ 770 21664
+ 767 21665
+ 767 21666
+ 763 21667
+ 763 21668
+ 817 21669
= 21670 1
+ 606 21657
+ 582 21672
+ 817 21668
+ 763 21674
= 21675 843
= 21674 1
+ 606 21656
+ 582 21678
+ 817 21667
+ 763 21680
= 21681 843
= 21680 1
+ 606 21655
+ 590 21684
+ 817 21666
+ 767 21686
= 21687 922
= 21686 1
+ 606 21654
+ 590 21690
+ 817 21665
+ 767 21692
= 21693 922
= 21692 1
+ 606 21653
+ 594 21696
+ 817 21664
+ 770 21698
= 21699 1052
= 21698 1
+ 606 21652
+ 594 21702
+ 817 21663
+ 770 21704
= 21705 1052
= 21704 1
+ 606 21651
+ 596 21708
+ 817 21662
+ 774 21710
= 21711 1256
= 21710 1
+ 606 21650
+ 596 21714
+ 817 21661
+ 774 21716
= 21717 1256
= 21716 1
+ 606 21649
+ 604 21720
+ 817 21660
+ 782 21722
= 21723 1878
spec 10485 14931 10486
refl 21721
law 21726
subst 21724 21720 21521 21725 21727
spec 10485 21649 10486
subst 21719 21721 21522 21728 21729
refl 21715
law 21731
subst 21718 21714 21522 21730 21732
spec 10498 21650 10499
subst 21713 21715 21523 21733 21734
refl 21709
law 21736
subst 21712 21708 21523 21735 21737
spec 10498 21651 10499
subst 21707 21709 21524 21738 21739
refl 21703
law 21741
subst 21706 21702 21524 21740 21742
spec 10512 21652 10513
subst 21701 21703 21525 21743 21744
refl 21697
law 21746
subst 21700 21696 21525 21745 21747
spec 10512 21653 10513
subst 21695 21697 21526 21748 21749
refl 21691
law 21751
subst 21694 21690 21526 21750 21752
spec 10526 21654 10527
subst 21689 21691 21527 21753 21754
refl 21685
law 21756
subst 21688 21684 21527 21755 21757
spec 10526 21655 10527
subst 21683 21685 21528 21758 21759
refl 21679
law 21761
subst 21682 21678 21528 21760 21762
spec 10540 21656 10541
subst 21677 21679 21529 21763 21764
refl 21673
law 21766
subst 21676 21672 21529 21765 21767
spec 10540 21657 10541
subst 21671 21673 21530 21768 21769
+ 20687 20711
+ 606 21771
+ 20716 20740
+ 817 21773
= 21774 2127
= 21773 1
+ 604 14930
+ 604 21777
+ 596 21778
+ 596 21779
+ 594 21780
+ 594 21781
+ 590 21782
+ 590 21783
+ 582 21784
+ 582 21785
+ 14914 21786
+ 782 15104
+ 782 21788
+ 774 21789
+ 774 21790
+ 770 21791
+ 770 21792
+ 767 21793
+ 767 21794
+ 763 21795
+ 763 21796
+ 15034 21797
= 21798 1
+ 14914 21785
+ 582 21800
+ 15034 21796
+ 763 21802
= 21803 843
= 21802 1
+ 14914 21784
+ 582 21806
+ 15034 21795
+ 763 21808
= 21809 843
= 21808 1
+ 14914 21783
+ 590 21812
+ 15034 21794
+ 767 21814
= 21815 922
= 21814 1
+ 14914 21782
+ 590 21818
+ 15034 21793
+ 767 21820
= 21821 922
= 21820 1
+ 14914 21781
+ 594 21824
+ 15034 21792
+ 770 21826
= 21827 1052
= 21826 1
+ 14914 21780
+ 594 21830
+ 15034 21791
+ 770 21832
= 21833 1052
= 21832 1
+ 14914 21779
+ 596 21836
+ 15034 21790
+ 774 21838
= 21839 1256
= 21838 1
+ 14914 21778
+ 596 21842
+ 15034 21789
+ 774 21844
= 21845 1256
= 21844 1
+ 14914 21777
+ 604 21848
+ 15034 21788
+ 782 21850
= 21851 1878
spec 19994 14930 19995
refl 21849
law 21854
subst 21852 21848 21649 21853 21855
spec 19994 21777 19995
subst 21847 21849 21650 21856 21857
refl 21843
law 21859
subst 21846 21842 21650 21858 21860
spec 18835 21778 18836
subst 21841 21843 21651 21861 21862
refl 21837
law 21864
subst 21840 21836 21651 21863 21865
spec 18835 21779 18836
subst 21835 21837 21652 21866 21867
refl 21831
law 21869
subst 21834 21830 21652 21868 21870
spec 20011 21780 20012
subst 21829 21831 21653 21871 21872
refl 21825
law 21874
subst 21828 21824 21653 21873 21875
spec 20011 21781 20012
subst 21823 21825 21654 21876 21877
refl 21819
law 21879
subst 21822 21818 21654 21878 21880
spec 20020 21782 20021
subst 21817 21819 21655 21881 21882
refl 21813
law 21884
subst 21816 21812 21655 21883 21885
spec 20020 21783 20021
subst 21811 21813 21656 21886 21887
refl 21807
law 21889
subst 21810 21806 21656 21888 21890
spec 20029 21784 20030
subst 21805 21807 21657 21891 21892
refl 21801
law 21894
subst 21804 21800 21657 21893 21895
spec 20029 21785 20030
subst 21799 21801 21658 21896 21897
+ 20686 20711
+ 14914 21899
+ 20715 20740
+ 15034 21901
= 21902 16237
= 21901 1
+ 604 14929
+ 604 21905
+ 596 21906
+ 596 21907
+ 594 21908
+ 594 21909
+ 590 21910
+ 590 21911
+ 582 21912
+ 582 21913
+ 14914 21914
+ 782 15103
+ 782 21916
+ 774 21917
+ 774 21918
+ 770 21919
+ 770 21920
+ 767 21921
+ 767 21922
+ 763 21923
+ 763 21924
+ 15034 21925
= 21926 1
+ 14914 21913
+ 582 21928
+ 15034 21924
+ 763 21930
= 21931 843
= 21930 1
+ 14914 21912
+ 582 21934
+ 15034 21923
+ 763 21936
= 21937 843
= 21936 1
+ 14914 21911
+ 590 21940
+ 15034 21922
+ 767 21942
= 21943 922
= 21942 1
+ 14914 21910
+ 590 21946
+ 15034 21921
+ 767 21948
= 21949 922
= 21948 1
+ 14914 21909
+ 594 21952
+ 15034 21920
+ 770 21954
= 21955 1052
= 21954 1
+ 14914 21908
+ 594 21958
+ 15034 21919
+ 770 21960
= 21961 1052
= 21960 1
+ 14914 21907
+ 596 21964
+ 15034 21918
+ 774 21966
= 21967 1256
= 21966 1
+ 14914 21906
+ 596 21970
+ 15034 21917
+ 774 21972
= 21973 1256
= 21972 1
+ 14914 21905
+ 604 21976
+ 15034 21916
+ 782 21978
= 21979 1878
spec 19994 14929 19995
refl 21977
law 21982
subst 21980 21976 21777 21981 21983
spec 19994 21905 19995
subst 21975 21977 21778 21984 21985
refl 21971
law 21987
subst 21974 21970 21778 21986 21988
spec 18835 21906 18836
subst 21969 21971 21779 21989 21990
refl 21965
law 21992
subst 21968 21964 21779 21991 21993
spec 18835 21907 18836
subst 21963 21965 21780 21994 21995
refl 21959
law 21997
subst 21962 21958 21780 21996 21998
spec 20011 21908 20012
subst 21957 21959 21781 21999 22000
refl 21953
law 22002
subst 21956 21952 21781 22001 22003
spec 20011 21909 20012
subst 21951 21953 21782 22004 22005
refl 21947
law 22007
subst 21950 21946 21782 22006 22008
spec 20020 21910 20021
subst 21945 21947 21783 22009 22010
refl 21941
law 22012
subst 21944 21940 21783 22011 22013
spec 20020 21911 20021
subst 21939 21941 21784 22014 22015
refl 21935
law 22017
subst 21938 21934 21784 22016 22018
spec 20029 21912 20030
subst 21933 21935 21785 22019 22020
refl 21929
law 22022
subst 21932 21928 21785 22021 22023
spec 20029 21913 20030
subst 21927 21929 21786 22024 22025
+ 20685 20711
+ 14914 22027
+ 20714 20740
+ 15034 22029
= 22030 16237
= 22029 1
+ 604 14928
+ 604 22033
+ 596 22034
+ 596 22035
+ 594 22036
+ 594 22037
+ 590 22038
+ 590 22039
+ 582 22040
+ 582 22041
+ 14915 22042
+ 782 15102
+ 782 22044
+ 774 22045
+ 774 22046
+ 770 22047
+ 770 22048
+ 767 22049
+ 767 22050
+ 763 22051
+ 763 22052
+ 15035 22053
= 22054 1
+ 14915 22041
+ 582 22056
+ 15035 22052
+ 763 22058
= 22059 843
= 22058 1
+ 14915 22040
+ 582 22062
+ 15035 22051
+ 763 22064
= 22065 843
= 22064 1
+ 14915 22039
+ 590 22068
+ 15035 22050
+ 767 22070
= 22071 922
= 22070 1
+ 14915 22038
+ 590 22074
+ 15035 22049
+ 767 22076
= 22077 922
= 22076 1
+ 14915 22037
+ 594 22080
+ 15035 22048
+ 770 22082
= 22083 1052
= 22082 1
+ 14915 22036
+ 594 22086
+ 15035 22047
+ 770 22088
= 22089 1052
= 22088 1
+ 14915 22035
+ 596 22092
+ 15035 22046
+ 774 22094
= 22095 1256
= 22094 1
+ 14915 22034
+ 596 22098
+ 15035 22045
+ 774 22100
= 22101 1256
= 22100 1
+ 14915 22033
+ 604 22104
+ 15035 22044
+ 782 22106
= 22107 1878
+ 15035 1878
+ 782 16529
= 22109 22110
spec 16537 604 16538
spec 22111 14928 22112
refl 22105
law 22114
subst 22108 22104 21905 22113 22115
spec 22111 22033 22112
subst 22103 22105 21906 22116 22117
refl 22099
law 22119
subst 22102 22098 21906 22118 22120
spec 19041 22034 19042
subst 22097 22099 21907 22121 22122
refl 22093
law 22124
subst 22096 22092 21907 22123 22125
spec 19041 22035 19042
subst 22091 22093 21908 22126 22127
refl 22087
law 22129
subst 22090 22086 21908 22128 22130
+ 15035 1052
+ 770 16529
= 22132 22133
spec 16537 594 16538
spec 22134 22036 22135
subst 22085 22087 21909 22131 22136
refl 22081
law 22138
subst 22084 22080 21909 22137 22139
spec 22134 22037 22135
subst 22079 22081 21910 22140 22141
refl 22075
law 22143
subst 22078 22074 21910 22142 22144
+ 15035 922
+ 767 16529
= 22146 22147
spec 16537 590 16538
spec 22148 22038 22149
subst 22073 22075 21911 22145 22150
refl 22069
law 22152
subst 22072 22068 21911 22151 22153
spec 22148 22039 22149
subst 22067 22069 21912 22154 22155
refl 22063
law 22157
subst 22066 22062 21912 22156 22158
+ 15035 843
+ 763 16529
= 22160 22161
spec 16537 582 16538
spec 22162 22040 22163
subst 22061 22063 21913 22159 22164
refl 22057
law 22166
subst 22060 22056 21913 22165 22167
spec 22162 22041 22163
subst 22055 22057 21914 22168 22169
+ 20684 20711
+ 14915 22171
+ 20713 20740
+ 15035 22173
= 22174 16529
= 22173 1
+ 604 14927
+ 604 22177
+ 596 22178
+ 596 22179
+ 594 22180
+ 594 22181
+ 590 22182
+ 590 22183
+ 582 22184
+ 582 22185
+ 14915 22186
+ 782 15101
+ 782 22188
+ 774 22189
+ 774 22190
+ 770 22191
+ 770 22192
+ 767 22193
+ 767 22194
+ 763 22195
+ 763 22196
+ 15035 22197
= 22198 1
+ 14915 22185
+ 582 22200
+ 15035 22196
+ 763 22202
= 22203 843
= 22202 1
+ 14915 22184
+ 582 22206
+ 15035 22195
+ 763 22208
= 22209 843
= 22208 1
+ 14915 22183
+ 590 22212
+ 15035 22194
+ 767 22214
= 22215 922
= 22214 1
+ 14915 22182
+ 590 22218
+ 15035 22193
+ 767 22220
= 22221 922
= 22220 1
+ 14915 22181
+ 594 22224
+ 15035 22192
+ 770 22226
= 22227 1052
= 22226 1
+ 14915 22180
+ 594 22230
+ 15035 22191
+ 770 22232
= 22233 1052
= 22232 1
+ 14915 22179
+ 596 22236
+ 15035 22190
+ 774 22238
= 22239 1256
= 22238 1
+ 14915 22178
+ 596 22242
+ 15035 22189
+ 774 22244
= 22245 1256
= 22244 1
+ 14915 22177
+ 604 22248
+ 15035 22188
+ 782 22250
= 22251 1878
spec 22111 14927 22112
refl 22249
law 22254
subst 22252 22248 22033 22253 22255
spec 22111 22177 22112
subst 22247 22249 22034 22256 22257
refl 22243
law 22259
subst 22246 22242 22034 22258 22260
spec 19041 22178 19042
subst 22241 22243 22035 22261 22262
refl 22237
law 22264
subst 22240 22236 22035 22263 22265
spec 19041 22179 19042
subst 22235 22237 22036 22266 22267
refl 22231
law 22269
subst 22234 22230 22036 22268 22270
spec 22134 22180 22135
subst 22229 22231 22037 22271 22272
refl 22225
law 22274
subst 22228 22224 22037 22273 22275
spec 22134 22181 22135
subst 22223 22225 22038 22276 22277
refl 22219
law 22279
subst 22222 22218 22038 22278 22280
spec 22148 22182 22149
subst 22217 22219 22039 22281 22282
refl 22213
law 22284
subst 22216 22212 22039 22283 22285
spec 22148 22183 22149
subst 22211 22213 22040 22286 22287
refl 22207
law 22289
subst 22210 22206 22040 22288 22290
spec 22162 22184 22163
subst 22205 22207 22041 22291 22292
refl 22201
law 22294
subst 22204 22200 22041 22293 22295
spec 22162 22185 22163
subst 22199 22201 22042 22296 22297
+ 15018 20711
+ 14915 22299
+ 15064 20740
+ 15035 22301
= 22302 16529
= 22301 1
+ 604 14926
+ 604 22305
+ 596 22306
+ 596 22307
+ 594 22308
+ 594 22309
+ 590 22310
+ 590 22311
+ 582 22312
+ 582 22313
+ 14917 22314
+ 782 15100
+ 782 22316
+ 774 22317
+ 774 22318
+ 770 22319
+ 770 22320
+ 767 22321
+ 767 22322
+ 763 22323
+ 763 22324
+ 15058 22325
= 22326 1
+ 14917 22313
+ 582 22328
+ 15058 22324
+ 763 22330
= 22331 843
= 22330 1
+ 14917 22312
+ 582 22334
+ 15058 22323
+ 763 22336
= 22337 843
= 22336 1
+ 14917 22311
+ 590 22340
+ 15058 22322
+ 767 22342
= 22343 922
= 22342 1
+ 14917 22310
+ 590 22346
+ 15058 22321
+ 767 22348
= 22349 922
= 22348 1
+ 14917 22309
+ 594 22352
+ 15058 22320
+ 770 22354
= 22355 1052
= 22354 1
+ 14917 22308
+ 594 22358
+ 15058 22319
+ 770 22360
= 22361 1052
= 22360 1
+ 14917 22307
+ 596 22364
+ 15058 22318
+ 774 22366
= 22367 1256
= 22366 1
+ 14917 22306
+ 596 22370
+ 15058 22317
+ 774 22372
= 22373 1256
= 22372 1
+ 14917 22305
+ 604 22376
+ 15058 22316
+ 782 22378
= 22379 1878
+ 15058 1878
+ 782 16828
= 22381 22382
spec 17470 604 17471
spec 22383 14926 22384
refl 22377
law 22386
subst 22380 22376 22177 22385 22387
spec 22383 22305 22384
subst 22375 22377 22178 22388 22389
refl 22371
law 22391
subst 22374 22370 22178 22390 22392
+ 15058 1256
+ 774 16828
= 22394 22395
spec 17470 596 17471
spec 22396 22306 22397
subst 22369 22371 22179 22393 22398
refl 22365
law 22400
subst 22368 22364 22179 22399 22401
spec 22396 22307 22397
subst 22363 22365 22180 22402 22403
refl 22359
law 22405
subst 22362 22358 22180 22404 22406
+ 15058 1052
+ 770 16828
= 22408 22409
spec 17470 594 17471
spec 22410 22308 22411
subst 22357 22359 22181 22407 22412
refl 22353
law 22414
subst 22356 22352 22181 22413 22415
spec 22410 22309 22411
subst 22351 22353 22182 22416 22417
refl 22347
law 22419
subst 22350 22346 22182 22418 22420
+ 15058 922
+ 767 16828
= 22422 22423
spec 17470 590 17471
spec 22424 22310 22425
subst 22345 22347 22183 22421 22426
refl 22341
law 22428
subst 22344 22340 22183 22427 22429
spec 22424 22311 22425
subst 22339 22341 22184 22430 22431
refl 22335
law 22433
subst 22338 22334 22184 22432 22434
+ 15058 843
+ 763 16828
= 22436 22437
spec 17470 582 17471
spec 22438 22312 22439
subst 22333 22335 22185 22435 22440
refl 22329
law 22442
subst 22332 22328 22185 22441 22443
spec 22438 22313 22439
subst 22327 22329 22186 22444 22445
+ 14924 20711
+ 14917 22447
+ 15063 20740
+ 15058 22449
= 22450 16828
= 22449 1
+ 14919 14923
+ 14919 22453
+ 604 22454
+ 604 22455
+ 596 22456
+ 596 22457
+ 594 22458
+ 594 22459
+ 590 22460
+ 590 22461
+ 582 22462
+ 582 22463
+ 14921 22464
+ 15037 15062
+ 15037 22466
+ 782 22467
+ 782 22468
+ 774 22469
+ 774 22470
+ 770 22471
+ 770 22472
+ 767 22473
+ 767 22474
+ 763 22475
+ 763 22476
+ 15060 22477
= 22478 1
+ 14921 22463
+ 582 22480
+ 15060 22476
+ 763 22482
= 22483 843
= 22482 1
+ 14921 22462
+ 582 22486
+ 15060 22475
+ 763 22488
= 22489 843
= 22488 1
+ 14921 22461
+ 590 22492
+ 15060 22474
+ 767 22494
= 22495 922
= 22494 1
+ 14921 22460
+ 590 22498
+ 15060 22473
+ 767 22500
= 22501 922
= 22500 1
+ 14921 22459
+ 594 22504
+ 15060 22472
+ 770 22506
= 22507 1052
= 22506 1
+ 14921 22458
+ 594 22510
+ 15060 22471
+ 770 22512
= 22513 1052
= 22512 1
+ 14921 22457
+ 596 22516
+ 15060 22470
+ 774 22518
= 22519 1256
= 22518 1
+ 14921 22456
+ 596 22522
+ 15060 22469
+ 774 22524
= 22525 1256
= 22524 1
+ 14921 22455
+ 604 22528
+ 15060 22468
+ 782 22530
= 22531 1878
= 22530 1
+ 14921 22454
+ 604 22534
+ 15060 22467
+ 782 22536
= 22537 1878
= 22536 1
+ 14921 22453
+ 14919 22540
+ 15060 22466
+ 15037 22542
= 22543 16830
+ 15060 16830
+ 15037 17524
= 22545 22546
spec 17533 14919 17534
spec 22547 14923 22548
refl 22541
law 22550
subst 22544 22540 14925 22549 22551
spec 22547 22453 22548
subst 22539 22541 14926 22552 22553
refl 22535
law 22555
subst 22538 22534 14926 22554 22556
+ 15060 1878
+ 782 17524
= 22558 22559
spec 17533 604 17534
spec 22560 22454 22561
subst 22533 22535 22305 22557 22562
refl 22529
law 22564
subst 22532 22528 22305 22563 22565
spec 22560 22455 22561
subst 22527 22529 22306 22566 22567
refl 22523
law 22569
subst 22526 22522 22306 22568 22570
+ 15060 1256
+ 774 17524
= 22572 22573
spec 17533 596 17534
spec 22574 22456 22575
subst 22521 22523 22307 22571 22576
refl 22517
law 22578
subst 22520 22516 22307 22577 22579
spec 22574 22457 22575
subst 22515 22517 22308 22580 22581
refl 22511
law 22583
subst 22514 22510 22308 22582 22584
+ 15060 1052
+ 770 17524
= 22586 22587
spec 17533 594 17534
spec 22588 22458 22589
subst 22509 22511 22309 22585 22590
refl 22505
law 22592
subst 22508 22504 22309 22591 22593
spec 22588 22459 22589
subst 22503 22505 22310 22594 22595
refl 22499
law 22597
subst 22502 22498 22310 22596 22598
+ 15060 922
+ 767 17524
= 22600 22601
spec 17533 590 17534
spec 22602 22460 22603
subst 22497 22499 22311 22599 22604
refl 22493
law 22606
subst 22496 22492 22311 22605 22607
spec 22602 22461 22603
subst 22491 22493 22312 22608 22609
refl 22487
law 22611
subst 22490 22486 22312 22610 22612
+ 15060 843
+ 763 17524
= 22614 22615
spec 17533 582 17534
spec 22616 22462 22617
subst 22485 22487 22313 22613 22618
refl 22481
law 22620
subst 22484 22480 22313 22619 22621
spec 22616 22463 22617
subst 22479 22481 22314 22622 22623
+ 14923 20711
+ 14921 22625
+ 15062 20740
+ 15060 22627
= 22628 17524
= 22627 1
+ 14923 20710
+ 582 22631
+ 15062 20739
+ 763 22633
= 22634 843
= 22633 1
+ 14923 20709
+ 582 22637
+ 15062 20738
+ 763 22639
= 22640 843
= 22639 1
+ 14923 20708
+ 590 22643
+ 15062 20737
+ 767 22645
= 22646 922
= 22645 1
+ 14923 20707
+ 590 22649
+ 15062 20736
+ 767 22651
= 22652 922
= 22651 1
+ 14923 20706
+ 594 22655
+ 15062 20735
+ 770 22657
= 22658 1052
= 22657 1
+ 14923 20705
+ 594 22661
+ 15062 20734
+ 770 22663
= 22664 1052
= 22663 1
+ 14923 20704
+ 596 22667
+ 15062 20733
+ 774 22669
= 22670 1256
= 22669 1
+ 14923 20703
+ 596 22673
+ 15062 20732
+ 774 22675
= 22676 1256
= 22675 1
+ 14923 20702
+ 604 22679
+ 15062 20731
+ 782 22681
= 22682 1878
= 22681 1
+ 14923 14999
+ 604 22685
+ 15062 15038
+ 782 22687
= 22688 1878
= 22687 1
+ 14923 14919
+ 14919 22691
+ 15062 15037
+ 15037 22693
= 22694 16830
spec 17577 14919 17578
refl 22692
law 22697
subst 22695 22691 22453 22696 22698
+ 15062 16830
+ 15037 17575
= 22700 22701
spec 17592 14919 17593
spec 22702 14919 22703
subst 22690 22692 22454 22699 22704
refl 22686
law 22706
subst 22689 22685 22454 22705 22707
+ 15062 1878
+ 782 17575
= 22709 22710
spec 17592 604 17593
spec 22711 14999 22712
subst 22684 22686 22455 22708 22713
refl 22680
law 22715
subst 22683 22679 22455 22714 22716
spec 22711 20702 22712
subst 22678 22680 22456 22717 22718
refl 22674
law 22720
subst 22677 22673 22456 22719 22721
+ 15062 1256
+ 774 17575
= 22723 22724
spec 17592 596 17593
spec 22725 20703 22726
subst 22672 22674 22457 22722 22727
refl 22668
law 22729
subst 22671 22667 22457 22728 22730
spec 22725 20704 22726
subst 22666 22668 22458 22731 22732
refl 22662
law 22734
subst 22665 22661 22458 22733 22735
+ 15062 1052
+ 770 17575
= 22737 22738
spec 17592 594 17593
spec 22739 20705 22740
subst 22660 22662 22459 22736 22741
refl 22656
law 22743
subst 22659 22655 22459 22742 22744
spec 22739 20706 22740
subst 22654 22656 22460 22745 22746
refl 22650
law 22748
subst 22653 22649 22460 22747 22749
+ 15062 922
+ 767 17575
= 22751 22752
spec 17592 590 17593
spec 22753 20707 22754
subst 22648 22650 22461 22750 22755
refl 22644
law 22757
subst 22647 22643 22461 22756 22758
spec 22753 20708 22754
subst 22642 22644 22462 22759 22760
refl 22638
law 22762
subst 22641 22637 22462 22761 22763
+ 15062 843
+ 763 17575
= 22765 22766
spec 17592 582 17593
spec 22767 20709 22768
subst 22636 22638 22463 22764 22769
refl 22632
law 22771
subst 22635 22631 22463 22770 22772
spec 22767 20710 22768
subst 22630 22632 22464 22773 22774
refl 22626
law 22776
subst 22629 22625 22464 22775 22777
spec 17612 20711 17618
subst 22452 22626 22465 22778 22779
subst 22452 22465 22314 22624 22780
refl 22448
law 22782
subst 22451 22447 22314 22781 22783
spec 17627 20711 17633
subst 22304 22448 22315 22784 22785
subst 22304 22315 22186 22446 22786
refl 22300
law 22788
subst 22303 22299 22186 22787 22789
+ 20713 1
+ 15035 17625
= 22791 22792
spec 17061 15018 17062
spec 22793 20711 22794
subst 22176 22300 22187 22790 22795
subst 22176 22187 22042 22298 22796
refl 22172
law 22798
subst 22175 22171 22042 22797 22799
+ 20714 1
+ 15035 22791
= 22801 22802
spec 17061 20684 17062
spec 22803 20711 22804
subst 22032 22172 22043 22800 22805
subst 22032 22043 21914 22170 22806
refl 22028
law 22808
subst 22031 22027 21914 22807 22809
+ 20715 1
+ 15034 22801
= 22811 22812
spec 17086 20685 17087
spec 22813 20711 22814
subst 21904 22028 21915 22810 22815
subst 21904 21915 21786 22026 22816
refl 21900
law 22818
subst 21903 21899 21786 22817 22819
+ 20716 1
+ 15034 22811
= 22821 22822
spec 17086 20686 17087
spec 22823 20711 22824
subst 21776 21900 21787 22820 22825
subst 21776 21787 21658 21898 22826
refl 21772
law 22828
subst 21775 21771 21658 22827 22829
+ 20717 1
+ 817 22821
= 22831 22832
spec 3605 20687 3606
spec 22833 20711 22834
subst 21648 21772 21659 22830 22835
subst 21648 21659 21530 21770 22836
refl 21644
law 22838
subst 21647 21643 21530 22837 22839
+ 20718 1
+ 816 22831
= 22841 22842
spec 3620 20688 3621
spec 22843 20711 22844
subst 21520 21644 21531 22840 22845
subst 21520 21531 21426 21642 22846
refl 21516
law 22848
subst 21519 21515 21426 22847 22849
+ 20719 1
+ 815 22841
= 22851 22852
spec 3635 20689 3636
spec 22853 20711 22854
subst 21418 21516 21427 22850 22855
subst 21418 21427 21324 21514 22856
refl 21414
law 22858
subst 21417 21413 21324 22857 22859
+ 20720 1
+ 15033 22851
= 22861 22862
spec 17131 20690 17132
spec 22863 20711 22864
subst 21316 21414 21325 22860 22865
subst 21316 21325 21222 21412 22866
refl 21312
law 22868
subst 21315 21311 21222 22867 22869
+ 20721 1
+ 15033 22861
= 22871 22872
spec 17131 20691 17132
spec 22873 20711 22874
subst 21214 21312 21223 22870 22875
subst 21214 21223 21120 21310 22876
refl 21210
law 22878
subst 21213 21209 21120 22877 22879
+ 20722 1
+ 15031 22871
= 22881 22882
spec 17156 20692 17157
spec 22883 20711 22884
subst 21112 21210 21121 22880 22885
subst 21112 21121 21006 21208 22886
refl 21108
law 22888
subst 21111 21107 21006 22887 22889
+ 20723 1
+ 15031 22881
= 22891 22892
spec 17156 20693 17157
spec 22893 20711 22894
subst 20998 21108 21007 22890 22895
subst 20998 21007 20952 21106 22896
refl 20994
law 22898
subst 20997 20993 20952 22897 22899
+ 20724 1
+ 814 22891
= 22901 22902
spec 3716 20694 3717
spec 22903 20711 22904
subst 20948 20994 20953 22900 22905
subst 20948 20953 20902 20992 22906
refl 20944
law 22908
subst 20947 20943 20902 22907 22909
+ 20725 1
+ 814 22901
= 22911 22912
spec 3716 20695 3717
spec 22913 20711 22914
subst 20898 20944 20903 22910 22915
subst 20898 20903 20852 20942 22916
refl 20894
law 22918
subst 20897 20893 20852 22917 22919
+ 20726 1
+ 814 22911
= 22921 22922
spec 3716 20696 3717
spec 22923 20711 22924
subst 20848 20894 20853 22920 22925
subst 20848 20853 20802 20892 22926
refl 20844
law 22928
subst 20847 20843 20802 22927 22929
+ 20727 1
+ 814 22921
= 22931 22932
spec 3716 20697 3717
spec 22933 20711 22934
subst 20798 20844 20803 22930 22935
subst 20798 20803 20776 20842 22936
refl 20794
law 22938
subst 20797 20793 20776 22937 22939
+ 20728 1
+ 813 22931
= 22941 22942
spec 3653 20698 3654
spec 22943 20711 22944
subst 20774 20794 20777 22940 22945
subst 20774 20777 20750 20792 22946
refl 20770
law 22948
subst 20773 20769 20750 22947 22949
+ 20729 1
+ 811 22941
= 22951 22952
spec 3670 20699 3671
spec 22953 20711 22954
subst 20748 20770 20751 22950 22955
subst 20748 20751 14954 20768 22956
refl 20744
law 22958
subst 20747 20743 14954 22957 22959
+ 20730 1
+ 809 22951
= 22961 22962
spec 3687 20700 3688
spec 22963 20711 22964
subst 20742 20744 14955 22960 22965
* 705 14978
* 691 14982
+ 22967 22968
+ 20701 22969
+ 20730 14907
= 22971 22961
= 14907 1
+ 582 20703
+ 582 22974
+ 22975 11758
+ 763 20732
+ 763 22977
+ 22978 11766
= 22979 1
+ 22974 11758
+ 582 22981
+ 22977 11766
+ 763 22983
= 22984 843
= 22983 1
+ 20703 11758
+ 582 22987
+ 20732 11766
+ 763 22989
= 22990 843
= 22989 1
+ 596 20702
+ 596 22993
+ 594 22994
+ 594 22995
+ 590 22996
+ 590 22997
+ 604 22998
+ 774 20731
+ 774 23000
+ 770 23001
+ 770 23002
+ 767 23003
+ 767 23004
+ 782 23005
= 23006 1
+ 604 22997
+ 590 23008
+ 782 23004
+ 767 23010
= 23011 922
= 23010 1
+ 604 22996
+ 590 23014
+ 782 23003
+ 767 23016
= 23017 922
= 23016 1
+ 604 22995
+ 594 23020
+ 782 23002
+ 770 23022
= 23023 1052
= 23022 1
+ 604 22994
+ 594 23026
+ 782 23001
+ 770 23028
= 23029 1052
= 23028 1
+ 604 22993
+ 596 23032
+ 782 23000
+ 774 23034
= 23035 1256
spec 6251 20702 6252
refl 23033
law 23038
subst 23036 23032 20704 23037 23039
spec 6251 22993 6252
subst 23031 23033 20705 23040 23041
refl 23027
law 23043
subst 23030 23026 20705 23042 23044
spec 7881 22994 7882
subst 23025 23027 20706 23045 23046
refl 23021
law 23048
subst 23024 23020 20706 23047 23049
spec 7881 22995 7882
subst 23019 23021 20707 23050 23051
refl 23015
law 23053
subst 23018 23014 20707 23052 23054
spec 7890 22996 7891
subst 23013 23015 20708 23055 23056
refl 23009
law 23058
subst 23012 23008 20708 23057 23059
spec 7890 22997 7891
subst 23007 23009 20709 23060 23061
+ 20702 11758
+ 604 23063
+ 20731 11766
+ 782 23065
= 23066 1878
= 23065 1
+ 596 14999
+ 596 23069
+ 594 23070
+ 594 23071
+ 590 23072
+ 590 23073
+ 604 23074
+ 774 15038
+ 774 23076
+ 770 23077
+ 770 23078
+ 767 23079
+ 767 23080
+ 782 23081
= 23082 1
+ 604 23073
+ 590 23084
+ 782 23080
+ 767 23086
= 23087 922
= 23086 1
+ 604 23072
+ 590 23090
+ 782 23079
+ 767 23092
= 23093 922
= 23092 1
+ 604 23071
+ 594 23096
+ 782 23078
+ 770 23098
= 23099 1052
= 23098 1
+ 604 23070
+ 594 23102
+ 782 23077
+ 770 23104
= 23105 1052
= 23104 1
+ 604 23069
+ 596 23108
+ 782 23076
+ 774 23110
= 23111 1256
spec 6251 14999 6252
refl 23109
law 23114
subst 23112 23108 22993 23113 23115
spec 6251 23069 6252
subst 23107 23109 22994 23116 23117
refl 23103
law 23119
subst 23106 23102 22994 23118 23120
spec 7881 23070 7882
subst 23101 23103 22995 23121 23122
refl 23097
law 23124
subst 23100 23096 22995 23123 23125
spec 7881 23071 7882
subst 23095 23097 22996 23126 23127
refl 23091
law 23129
subst 23094 23090 22996 23128 23130
spec 7890 23072 7891
subst 23089 23091 22997 23131 23132
refl 23085
law 23134
subst 23088 23084 22997 23133 23135
spec 7890 23073 7891
subst 23083 23085 22998 23136 23137
+ 14999 11758
+ 604 23139
+ 15038 11766
+ 782 23141
= 23142 1878
= 23141 1
+ 596 14919
+ 596 23145
+ 594 23146
+ 594 23147
+ 590 23148
+ 590 23149
+ 14919 23150
+ 774 15037
+ 774 23152
+ 770 23153
+ 770 23154
+ 767 23155
+ 767 23156
+ 15037 23157
= 23158 1
+ 14919 23149
+ 590 23160
+ 15037 23156
+ 767 23162
= 23163 922
= 23162 1
+ 14919 23148
+ 590 23166
+ 15037 23155
+ 767 23168
= 23169 922
= 23168 1
+ 14919 23147
+ 594 23172
+ 15037 23154
+ 770 23174
= 23175 1052
= 23174 1
+ 14919 23146
+ 594 23178
+ 15037 23153
+ 770 23180
= 23181 1052
= 23180 1
+ 14919 23145
+ 596 23184
+ 15037 23152
+ 774 23186
= 23187 1256
spec 19081 14919 19082
refl 23185
law 23190
subst 23188 23184 23069 23189 23191
spec 19081 23145 19082
subst 23183 23185 23070 23192 23193
refl 23179
law 23195
subst 23182 23178 23070 23194 23196
+ 15037 1052
+ 770 16830
= 23198 23199
spec 16839 594 16840
spec 23200 23146 23201
subst 23177 23179 23071 23197 23202
refl 23173
law 23204
subst 23176 23172 23071 23203 23205
spec 23200 23147 23201
subst 23171 23173 23072 23206 23207
refl 23167
law 23209
subst 23170 23166 23072 23208 23210
+ 15037 922
+ 767 16830
= 23212 23213
spec 16839 590 16840
spec 23214 23148 23215
subst 23165 23167 23073 23211 23216
refl 23161
law 23218
subst 23164 23160 23073 23217 23219
spec 23214 23149 23215
subst 23159 23161 23074 23220 23221
+ 14919 11758
+ 14919 23223
+ 15037 11766
+ 15037 23225
= 23226 16830
= 23225 1
+ 14919 11757
+ 590 23229
+ 15037 11765
+ 767 23231
= 23232 922
= 23231 1
+ 14919 11756
+ 590 23235
+ 15037 11764
+ 767 23237
= 23238 922
= 23237 1
+ 14919 11755
+ 594 23241
+ 15037 11763
+ 770 23243
= 23244 1052
= 23243 1
+ 14919 11754
+ 594 23247
+ 15037 11762
+ 770 23249
= 23250 1052
= 23249 1
+ 14919 596
+ 596 23253
+ 15037 774
+ 774 23255
= 23256 1256
+ 1 15037
= 16830 23258
spec 15 14919 310
spec 23259 596 23260
refl 23254
law 23262
subst 23257 23253 23145 23261 23263
spec 19081 596 19082
subst 23252 23254 23146 23264 23265
refl 23248
law 23267
subst 23251 23247 23146 23266 23268
spec 23200 11754 23201
subst 23246 23248 23147 23269 23270
refl 23242
law 23272
subst 23245 23241 23147 23271 23273
spec 23200 11755 23201
subst 23240 23242 23148 23274 23275
refl 23236
law 23277
subst 23239 23235 23148 23276 23278
spec 23214 11756 23215
subst 23234 23236 23149 23279 23280
refl 23230
law 23282
subst 23233 23229 23149 23281 23283
spec 23214 11757 23215
subst 23228 23230 23150 23284 23285
refl 23224
law 23287
subst 23227 23223 23150 23286 23288
spec 17042 11758 17048
subst 23144 23224 23151 23289 23290
subst 23144 23151 23074 23222 23291
refl 23140
law 23293
subst 23143 23139 23074 23292 23294
+ 20731 1
+ 782 17040
= 23296 23297
spec 3005 14999 3006
spec 23298 11758 23299
subst 23068 23140 23075 23295 23300
subst 23068 23075 22998 23138 23301
refl 23064
law 23303
subst 23067 23063 22998 23302 23304
+ 20732 1
+ 782 23296
= 23306 23307
spec 3005 20702 3006
spec 23308 11758 23309
subst 22992 23064 22999 23305 23310
subst 22992 22999 20709 23062 23311
refl 22988
law 23313
subst 22991 22987 20709 23312 23314
+ 22977 1
+ 763 23306
= 23316 23317
spec 3155 20703 3156
spec 23318 11758 23319
subst 22986 22988 20710 23315 23320
refl 22982
law 23322
subst 22985 22981 20710 23321 23323
+ 22978 1
+ 763 23316
= 23325 23326
spec 3155 22974 3156
spec 23327 11758 23328
subst 22980 22982 20711 23324 23329
+ 22975 22968
+ 22978 14906
= 23332 23325
= 14906 1
* 4347 14982
* 4354 14905
= 23336 5830
refl 23335
law 23338
subst 23337 14982 3699 17724 23339
= 14906 17728
refl 22968
law 23342
subst 23341 691 4347 6066 23343
subst 23334 23335 12123 23340 23344
subst 23334 12123 11758 12419 23345
refl 23331
law 23347
subst 23333 22968 11758 23346 23348
+ 1 14906
= 14907 23350
= 14903 1
* 3696 17742
* 3701 17745
= 23354 1
+ 604 14919
+ 582 23356
+ 23357 23357
+ 782 15037
+ 763 23359
+ 23360 23360
= 23361 1
+ 23356 23357
+ 582 23363
+ 23359 23360
+ 763 23365
= 23366 843
= 23365 1
+ 582 20702
+ 604 23369
spec 7899 20702 7900
+ 14919 23357
+ 604 23372
+ 15037 23360
+ 782 23374
= 23375 1878
= 23374 1
+ 14919 23356
+ 582 23378
+ 15037 23359
+ 763 23380
= 23381 843
+ 15037 1878
+ 782 16830
= 23383 23384
spec 16839 604 16840
spec 23385 14919 23386
refl 23379
law 23388
subst 23382 23378 20702 23387 23389
+ 15037 843
+ 763 16830
= 23391 23392
spec 16839 582 16840
spec 23393 23356 23394
subst 23377 23379 23369 23390 23395
refl 23373
law 23397
subst 23376 23372 23369 23396 23398
+ 23359 1
= 23400 23384
spec 3005 14919 3006
spec 23401 23357 23402
subst 23368 23373 23370 23399 23403
subst 23368 23370 22974 23371 23404
refl 23364
law 23406
subst 23367 23363 22974 23405 23407
+ 23360 1
+ 763 23400
= 23409 23410
spec 3155 23356 3156
spec 23411 23357 23412
subst 23362 23364 22975 23408 23413
* 614 17742
+ 23415 23415
* 786 17745
+ 23417 23417
= 23418 1
+ 23357 23415
+ 23360 23417
= 23421 23409
= 23417 1
* 614 17741
+ 12509 23424
* 786 17744
+ 12512 23426
= 23427 1
+ 582 23424
+ 763 23426
= 23430 843
= 23426 1
* 614 253
+ 12520 23433
* 786 252
+ 12523 23435
= 23436 1
+ 604 23433
+ 782 23435
= 23439 1878
= 23435 1
* 114 18094
* 197 18097
= 23443 1
* 17 19173
* 99 19174
= 23446 6830
refl 23445
law 23448
subst 23447 19173 14918 19188 23449
* 7419 18093
spec 18313 18093 18314
* 120 18093
* 226 18096
= 23454 18136
refl 23453
law 23456
subst 23455 120 7419 18319 23457
= 1 23454
spec 18326 18093 18327
subst 23459 23453 23442 23460 23457
subst 23444 23453 23451 23458 23461
subst 23444 23451 23445 23452 23462
subst 23444 23445 14919 23450 23463
* 114 18147
* 197 18149
= 23466 494
refl 23465
law 23468
subst 23467 18147 18094 18237 23469
spec 3980 253 3981
subst 23441 23465 23442 23470 23471
subst 23441 23442 14919 23464 23472
refl 23438
law 23474
subst 23440 23433 14919 23473 23475
+ 1 23435
= 23436 23477
refl 23434
law 23479
subst 23478 12520 604 12600 23480
subst 23437 23438 23356 23476 23481
spec 12607 253 12608
subst 23432 23434 23356 23482 23483
refl 23429
law 23485
subst 23431 23424 23356 23484 23486
+ 1 23426
= 23427 23488
refl 23425
law 23490
subst 23489 12509 582 12648 23491
subst 23428 23429 23357 23487 23492
spec 12655 17741 12656
subst 23423 23425 23357 23493 23494
refl 23420
law 23496
subst 23422 23415 23357 23495 23497
+ 1 23417
= 23418 23499
refl 23416
law 23501
subst 23500 23415 23357 23495 23502
subst 23419 23420 23358 23498 23503
spec 4019 17742 4026
subst 23355 23416 23358 23504 23505
subst 23355 23358 22975 23414 23506
* 3696 14978
* 3701 14902
= 23509 4017
refl 23508
law 23511
subst 23510 14978 17742 18489 23512
= 14903 18493
refl 22967
law 23515
subst 23514 705 3696 4334 23516
subst 23352 23508 23353 23513 23517
subst 23352 23353 22975 23507 23518
refl 22969
law 23520
subst 23351 22967 22975 23519 23521
subst 22973 23331 22976 23349 23522
subst 22973 22976 20711 23330 23523
refl 22970
law 23525
subst 22972 22969 20711 23524 23526
+ 1 14907
= 14908 23528
* 14959 14959
* 14957 14957
+ 23530 23531
* 14973 14964
* 14969 14967
+ 23533 23534
+ 23532 23535
= 14900 1
+ 14915 14923
+ 14915 23538
+ 605 23539
+ 603 23540
+ 14911 23541
+ 14911 23542
+ 592 23543
+ 592 23544
+ 592 23545
+ 592 23546
+ 585 23547
+ 578 23548
+ 14917 14921
+ 14914 23550
+ 14914 23551
+ 606 23552
+ 14913 23553
+ 14913 23554
+ 588 23555
+ 23549 23556
+ 15035 15062
+ 15035 23558
+ 816 23559
+ 815 23560
+ 15031 23561
+ 15031 23562
+ 814 23563
+ 814 23564
+ 814 23565
+ 814 23566
+ 811 23567
+ 809 23568
+ 15058 15060
+ 15034 23570
+ 15034 23571
+ 817 23572
+ 15033 23573
+ 15033 23574
+ 813 23575
+ 23569 23576
= 23577 1
+ 23548 23556
+ 578 23579
+ 23568 23576
+ 809 23581
= 23582 841
= 23581 1
+ 23547 23556
+ 585 23585
+ 23567 23576
+ 811 23587
= 23588 918
= 23587 1
+ 588 20697
+ 592 23591
spec 12758 20697 12759
+ 23546 23556
+ 592 23594
+ 23566 23576
+ 814 23596
= 23597 1037
= 23596 1
+ 588 20696
+ 592 23600
spec 12758 20696 12759
+ 23545 23556
+ 592 23603
+ 23565 23576
+ 814 23605
= 23606 1037
= 23605 1
+ 588 20695
+ 592 23609
spec 12758 20695 12759
+ 23544 23556
+ 592 23612
+ 23564 23576
+ 814 23614
= 23615 1037
= 23614 1
+ 588 20694
+ 592 23618
spec 12758 20694 12759
+ 23543 23556
+ 592 23621
+ 23563 23576
+ 814 23623
= 23624 1037
= 23623 1
+ 588 20693
+ 14911 23627
spec 15636 20693 15637
+ 23542 23556
+ 14911 23630
+ 23562 23576
+ 15031 23632
= 23633 15603
= 23632 1
+ 588 20692
+ 14911 23636
spec 15636 20692 15637
+ 23541 23556
+ 14911 23639
+ 23561 23576
+ 15031 23641
= 23642 15603
= 23641 1
+ 14913 20689
+ 14913 23645
+ 588 23646
+ 603 23647
+ 15033 20718
+ 15033 23649
+ 813 23650
+ 815 23651
= 23652 1
+ 603 23646
+ 588 23654
+ 815 23650
+ 813 23656
= 23657 920
= 23656 1
+ 603 23645
+ 14913 23660
+ 815 23649
+ 15033 23662
= 23663 15806
+ 815 15806
+ 15033 1876
= 23665 23666
spec 3244 14913 3245
spec 23667 20689 23668
refl 23661
law 23670
subst 23664 23660 20691 23669 23671
spec 23667 23645 23668
subst 23659 23661 20692 23672 23673
refl 23655
law 23675
subst 23658 23654 20692 23674 23676
spec 4396 23646 4397
subst 23653 23655 23636 23677 23678
+ 23540 23556
+ 603 23680
+ 23560 23576
+ 815 23682
= 23683 1876
= 23682 1
+ 14913 20688
+ 14913 23686
+ 588 23687
+ 605 23688
+ 15033 20717
+ 15033 23690
+ 813 23691
+ 816 23692
= 23693 1
+ 605 23687
+ 588 23695
+ 816 23691
+ 813 23697
= 23698 920
= 23697 1
+ 605 23686
+ 14913 23701
+ 816 23690
+ 15033 23703
= 23704 15806
+ 816 15806
+ 15033 2125
= 23706 23707
spec 3305 14913 3306
spec 23708 20688 23709
refl 23702
law 23711
subst 23705 23701 23645 23710 23712
spec 23708 23686 23709
subst 23700 23702 23646 23713 23714
refl 23696
law 23716
subst 23699 23695 23646 23715 23717
spec 4514 23687 4515
subst 23694 23696 23647 23718 23719
+ 23539 23556
+ 605 23721
+ 23559 23576
+ 816 23723
= 23724 2125
= 23723 1
+ 14914 20684
+ 14914 23727
+ 606 23728
+ 14913 23729
+ 14913 23730
+ 588 23731
+ 14915 23732
+ 15034 20713
+ 15034 23734
+ 817 23735
+ 15033 23736
+ 15033 23737
+ 813 23738
+ 15035 23739
= 23740 1
+ 14915 23731
+ 588 23742
+ 15035 23738
+ 813 23744
= 23745 920
= 23744 1
+ 14915 23730
+ 14913 23748
+ 15035 23737
+ 15033 23750
= 23751 15806
= 23750 1
+ 14915 23729
+ 14913 23754
+ 15035 23736
+ 15033 23756
= 23757 15806
= 23756 1
+ 14915 23728
+ 606 23760
+ 15035 23735
+ 817 23762
= 23763 2127
= 23762 1
+ 14915 23727
+ 14914 23766
+ 15035 23734
+ 15034 23768
= 23769 16237
+ 15035 16237
+ 15034 16529
= 23771 23772
spec 16537 14914 16538
spec 23773 20684 23774
refl 23767
law 23776
subst 23770 23766 20686 23775 23777
spec 23773 23727 23774
subst 23765 23767 20687 23778 23779
refl 23761
law 23781
subst 23764 23760 20687 23780 23782
spec 16531 23728 16539
subst 23759 23761 20688 23783 23784
refl 23755
law 23786
subst 23758 23754 20688 23785 23787
+ 15035 15806
+ 15033 16529
= 23789 23790
spec 16537 14913 16538
spec 23791 23729 23792
subst 23753 23755 23686 23788 23793
refl 23749
law 23795
subst 23752 23748 23686 23794 23796
spec 23791 23730 23792
subst 23747 23749 23687 23797 23798
refl 23743
law 23800
subst 23746 23742 23687 23799 23801
spec 16588 23731 16589
subst 23741 23743 23688 23802 23803
+ 23538 23556
+ 14915 23805
+ 23558 23576
+ 15035 23807
= 23808 16529
= 23807 1
+ 14914 15018
+ 14914 23811
+ 606 23812
+ 14913 23813
+ 14913 23814
+ 588 23815
+ 14915 23816
+ 15034 15064
+ 15034 23818
+ 817 23819
+ 15033 23820
+ 15033 23821
+ 813 23822
+ 15035 23823
= 23824 1
+ 14915 23815
+ 588 23826
+ 15035 23822
+ 813 23828
= 23829 920
= 23828 1
+ 14915 23814
+ 14913 23832
+ 15035 23821
+ 15033 23834
= 23835 15806
= 23834 1
+ 14915 23813
+ 14913 23838
+ 15035 23820
+ 15033 23840
= 23841 15806
= 23840 1
+ 14915 23812
+ 606 23844
+ 15035 23819
+ 817 23846
= 23847 2127
= 23846 1
+ 14915 23811
+ 14914 23850
+ 15035 23818
+ 15034 23852
= 23853 16237
spec 23773 15018 23774
refl 23851
law 23856
subst 23854 23850 23727 23855 23857
spec 23773 23811 23774
subst 23849 23851 23728 23858 23859
refl 23845
law 23861
subst 23848 23844 23728 23860 23862
spec 16531 23812 16539
subst 23843 23845 23729 23863 23864
refl 23839
law 23866
subst 23842 23838 23729 23865 23867
spec 23791 23813 23792
subst 23837 23839 23730 23868 23869
refl 23833
law 23871
subst 23836 23832 23730 23870 23872
spec 23791 23814 23792
subst 23831 23833 23731 23873 23874
refl 23827
law 23876
subst 23830 23826 23731 23875 23877
spec 16588 23815 16589
subst 23825 23827 23732 23878 23879
+ 14923 23556
+ 14915 23881
+ 15062 23576
+ 15035 23883
= 23884 16529
= 23883 1
+ 14923 23555
+ 588 23887
+ 15062 23575
+ 813 23889
= 23890 920
= 23889 1
+ 14923 23554
+ 14913 23893
+ 15062 23574
+ 15033 23895
= 23896 15806
= 23895 1
+ 14923 23553
+ 14913 23899
+ 15062 23573
+ 15033 23901
= 23902 15806
= 23901 1
+ 14923 23552
+ 606 23905
+ 15062 23572
+ 817 23907
= 23908 2127
= 23907 1
+ 14923 23551
+ 14914 23911
+ 15062 23571
+ 15034 23913
= 23914 16237
= 23913 1
+ 14923 23550
+ 14914 23917
+ 15062 23570
+ 15034 23919
= 23920 16237
= 23919 1
+ 14923 14921
+ 14917 23923
+ 15062 15060
+ 15058 23925
= 23926 16828
spec 17577 14921 17578
refl 23924
law 23929
subst 23927 23923 14924 23928 23930
+ 15062 16828
+ 15058 17575
= 23932 23933
spec 17592 14917 17593
spec 23934 14921 23935
subst 23922 23924 15018 23931 23936
refl 23918
law 23938
subst 23921 23917 15018 23937 23939
+ 15062 16237
+ 15034 17575
= 23941 23942
spec 17592 14914 17593
spec 23943 23550 23944
subst 23916 23918 23811 23940 23945
refl 23912
law 23947
subst 23915 23911 23811 23946 23948
spec 23943 23551 23944
subst 23910 23912 23812 23949 23950
refl 23906
law 23952
subst 23909 23905 23812 23951 23953
+ 15062 2127
+ 817 17575
= 23955 23956
spec 17592 606 17593
spec 23957 23552 23958
subst 23904 23906 23813 23954 23959
refl 23900
law 23961
subst 23903 23899 23813 23960 23962
+ 15062 15806
+ 15033 17575
= 23964 23965
spec 17592 14913 17593
spec 23966 23553 23967
subst 23898 23900 23814 23963 23968
refl 23894
law 23970
subst 23897 23893 23814 23969 23971
spec 23966 23554 23967
subst 23892 23894 23815 23972 23973
refl 23888
law 23975
subst 23891 23887 23815 23974 23976
+ 15062 920
+ 813 17575
= 23978 23979
spec 17592 588 17593
spec 23980 23555 23981
subst 23886 23888 23816 23977 23982
refl 23882
law 23984
subst 23885 23881 23816 23983 23985
+ 23558 1
+ 15035 17575
= 23987 23988
spec 17061 14923 17062
spec 23989 23556 23990
subst 23810 23882 23817 23986 23991
subst 23810 23817 23732 23880 23992
refl 23806
law 23994
subst 23809 23805 23732 23993 23995
+ 23559 1
+ 15035 23987
= 23997 23998
spec 17061 23538 17062
spec 23999 23556 24000
subst 23726 23806 23733 23996 24001
subst 23726 23733 23688 23804 24002
refl 23722
law 24004
subst 23725 23721 23688 24003 24005
+ 23560 1
+ 816 23997
= 24007 24008
spec 3620 23539 3621
spec 24009 23556 24010
subst 23685 23722 23689 24006 24011
subst 23685 23689 23647 23720 24012
refl 23681
law 24014
subst 23684 23680 23647 24013 24015
+ 23561 1
+ 815 24007
= 24017 24018
spec 3635 23540 3636
spec 24019 23556 24020
subst 23644 23681 23648 24016 24021
subst 23644 23648 23636 23679 24022
refl 23640
law 24024
subst 23643 23639 23636 24023 24025
+ 23562 1
+ 15031 24017
= 24027 24028
spec 17156 23541 17157
spec 24029 23556 24030
subst 23635 23640 23637 24026 24031
subst 23635 23637 23627 23638 24032
refl 23631
law 24034
subst 23634 23630 23627 24033 24035
+ 23563 1
+ 15031 24027
= 24037 24038
spec 17156 23542 17157
spec 24039 23556 24040
subst 23626 23631 23628 24036 24041
subst 23626 23628 23618 23629 24042
refl 23622
law 24044
subst 23625 23621 23618 24043 24045
+ 23564 1
+ 814 24037
= 24047 24048
spec 3716 23543 3717
spec 24049 23556 24050
subst 23617 23622 23619 24046 24051
subst 23617 23619 23609 23620 24052
refl 23613
law 24054
subst 23616 23612 23609 24053 24055
+ 23565 1
+ 814 24047
= 24057 24058
spec 3716 23544 3717
spec 24059 23556 24060
subst 23608 23613 23610 24056 24061
subst 23608 23610 23600 23611 24062
refl 23604
law 24064
subst 23607 23603 23600 24063 24065
+ 23566 1
+ 814 24057
= 24067 24068
spec 3716 23545 3717
spec 24069 23556 24070
subst 23599 23604 23601 24066 24071
subst 23599 23601 23591 23602 24072
refl 23595
law 24074
subst 23598 23594 23591 24073 24075
+ 23567 1
+ 814 24067
= 24077 24078
spec 3716 23546 3717
spec 24079 23556 24080
subst 23590 23595 23592 24076 24081
subst 23590 23592 20699 23593 24082
refl 23586
law 24084
subst 23589 23585 20699 24083 24085
+ 23568 1
+ 811 24077
= 24087 24088
spec 3670 23547 3671
spec 24089 23556 24090
subst 23584 23586 20700 24086 24091
refl 23580
law 24093
subst 23583 23579 20700 24092 24094
+ 23569 1
+ 809 24087
= 24096 24097
spec 3687 23548 3688
spec 24098 23556 24099
subst 23578 23580 20701 24095 24100
+ 23549 23535
+ 23569 14899
= 24103 24096
= 14899 1
+ 14914 14917
+ 14914 24106
+ 606 24107
+ 14913 14921
+ 14913 24109
+ 588 24110
+ 24108 24111
+ 15034 15058
+ 15034 24113
+ 817 24114
+ 15033 15060
+ 15033 24116
+ 813 24117
+ 24115 24118
= 24119 1
+ 14913 23552
+ 14913 24121
+ 588 24122
+ 606 24123
+ 15033 23572
+ 15033 24125
+ 813 24126
+ 817 24127
= 24128 1
+ 606 24122
+ 588 24130
+ 817 24126
+ 813 24132
= 24133 920
= 24132 1
+ 606 24121
+ 14913 24136
+ 817 24125
+ 15033 24138
= 24139 15806
+ 817 15806
+ 15033 2127
= 24141 24142
spec 3366 14913 3367
spec 24143 23552 24144
refl 24137
law 24146
subst 24140 24136 23554 24145 24147
spec 24143 24121 24144
subst 24135 24137 23555 24148 24149
refl 24131
law 24151
subst 24134 24130 23555 24150 24152
spec 13327 24122 13328
subst 24129 24131 23556 24153 24154
+ 24107 24111
+ 606 24156
+ 24114 24118
+ 817 24158
= 24159 2127
= 24158 1
+ 14913 23551
+ 14913 24162
+ 588 24163
+ 14914 24164
+ 15033 23571
+ 15033 24166
+ 813 24167
+ 15034 24168
= 24169 1
+ 14914 24163
+ 588 24171
+ 15034 24167
+ 813 24173
= 24174 920
= 24173 1
+ 14914 24162
+ 14913 24177
+ 15034 24166
+ 15033 24179
= 24180 15806
spec 20002 23551 20003
refl 24178
law 24183
subst 24181 24177 24121 24182 24184
spec 20002 24162 20003
subst 24176 24178 24122 24185 24186
refl 24172
law 24188
subst 24175 24171 24122 24187 24189
spec 16296 24163 16297
subst 24170 24172 24123 24190 24191
+ 24106 24111
+ 14914 24193
+ 24113 24118
+ 15034 24195
= 24196 16237
= 24195 1
+ 14913 23550
+ 14913 24199
+ 588 24200
+ 14914 24201
+ 15033 23570
+ 15033 24203
+ 813 24204
+ 15034 24205
= 24206 1
+ 14914 24200
+ 588 24208
+ 15034 24204
+ 813 24210
= 24211 920
= 24210 1
+ 14914 24199
+ 14913 24214
+ 15034 24203
+ 15033 24216
= 24217 15806
spec 20002 23550 20003
refl 24215
law 24220
subst 24218 24214 24162 24219 24221
spec 20002 24199 20003
subst 24213 24215 24163 24222 24223
refl 24209
law 24225
subst 24212 24208 24163 24224 24226
spec 16296 24200 16297
subst 24207 24209 24164 24227 24228
+ 14917 24111
+ 14914 24230
+ 15058 24118
+ 15034 24232
= 24233 16237
= 24232 1
+ 14917 24110
+ 588 24236
+ 15058 24117
+ 813 24238
= 24239 920
= 24238 1
+ 14917 24109
+ 14913 24242
+ 15058 24116
+ 15033 24244
= 24245 15806
+ 15058 15806
+ 15033 16828
= 24247 24248
spec 17470 14913 17471
spec 24249 14921 24250
refl 24243
law 24252
subst 24246 24242 24199 24251 24253
spec 24249 24109 24250
subst 24241 24243 24200 24254 24255
refl 24237
law 24257
subst 24240 24236 24200 24256 24258
spec 17829 24110 17830
subst 24235 24237 24201 24259 24260
refl 24231
law 24262
subst 24234 24230 24201 24261 24263
+ 24113 1
+ 15034 16828
= 24265 24266
spec 17086 14917 17087
spec 24267 24111 24268
subst 24198 24231 24202 24264 24269
subst 24198 24202 24164 24229 24270
refl 24194
law 24272
subst 24197 24193 24164 24271 24273
+ 24114 1
+ 15034 24265
= 24275 24276
spec 17086 24106 17087
spec 24277 24111 24278
subst 24161 24194 24165 24274 24279
subst 24161 24165 24123 24192 24280
refl 24157
law 24282
subst 24160 24156 24123 24281 24283
+ 24115 1
+ 817 24275
= 24285 24286
spec 3605 24107 3606
spec 24287 24111 24288
subst 24120 24157 24124 24284 24289
subst 24120 24124 23556 24155 24290
+ 24108 23534
+ 24115 14898
= 24293 24285
= 14898 1
* 19521 19118
* 19523 19121
= 24297 1
+ 588 14913
+ 24299 24109
+ 813 15033
+ 24301 1
= 24302 15838
spec 3653 14913 3654
spec 24303 24109 24304
* 4821 19118
* 18093 19118
+ 24306 24307
* 4824 19121
* 18096 19121
+ 24309 24310
= 24311 1
+ 24299 24307
+ 24301 24310
= 24314 24302
= 24310 1
* 18093 4834
* 18093 3753
+ 24317 24318
* 18096 3697
* 18096 18107
+ 24320 24321
= 24322 1
+ 14913 24318
+ 15033 24321
= 24325 15806
= 24321 1
* 613 3753
* 17 24328
* 785 18107
* 99 24330
= 24331 6830
= 24330 1
* 197 19189
* 189 19191
= 24335 224
refl 24334
law 24337
subst 24336 19189 18093 19214 24338
spec 3970 3753 3971
subst 24333 24334 18100 24339 24340
subst 24333 18100 14920 18128 24341
refl 24329
law 24343
subst 24332 24328 14920 24342 24344
spec 19598 3753 19599
subst 24327 24329 14921 24345 24346
refl 24324
law 24348
subst 24326 24318 14921 24347 24349
+ 1 24321
= 24322 24351
= 24320 1
* 17 6850
* 99 6852
= 24355 6830
refl 24354
law 24357
subst 24356 6850 6819 6904 24358
spec 19598 4834 19599
subst 24353 24354 20540 24359 24360
subst 24353 20540 14913 20555 24361
refl 24319
law 24363
subst 24352 24317 14913 24362 24364
subst 24323 24324 24109 24350 24365
* 18096 6915
+ 24320 19596
= 24367 24368
spec 19655 4834 19656
spec 24369 3753 24370
subst 24316 24319 24109 24366 24371
refl 24313
law 24373
subst 24315 24307 24109 24372 24374
+ 1 24310
= 24311 24376
= 24309 1
* 4821 3753
+ 13596 24379
* 4824 18107
+ 13599 24381
= 24382 1
+ 588 24379
+ 813 24381
= 24385 920
= 24381 1
* 1 19302
* 5 19304
= 24389 56
refl 24388
law 24391
subst 24390 19302 14912 19339 24392
spec 7586 3753 7587
subst 24387 24388 14913 24393 24394
refl 24384
law 24396
subst 24386 24379 14913 24395 24397
+ 1 24381
= 24382 24399
refl 24380
law 24401
subst 24400 13596 588 13628 24402
subst 24383 24384 24299 24398 24403
spec 13635 3753 13636
subst 24378 24380 24299 24404 24405
refl 24308
law 24407
subst 24377 24306 24299 24406 24408
subst 24312 24313 24300 24375 24409
spec 19735 19118 19736
subst 24298 24308 24300 24410 24411
subst 24298 24300 24111 24305 24412
* 19521 14967
* 19523 14891
= 24415 19733
refl 24414
law 24417
subst 24416 14967 19118 19398 24418
= 14898 19402
refl 23534
law 24421
subst 24420 14969 19521 19797 24422
subst 24295 24414 24296 24419 24423
subst 24295 24296 24111 24413 24424
refl 24292
law 24426
subst 24294 23534 24111 24425 24427
+ 1 14898
= 14899 24429
= 14894 1
* 19117 19426
* 19120 19428
= 24433 1
+ 606 14914
+ 24435 24106
+ 817 15034
+ 24437 1
= 24438 16238
spec 3605 14914 3606
spec 24439 24106 24440
* 4693 19426
* 18297 19426
+ 24442 24443
* 4696 19428
* 18300 19428
+ 24445 24446
= 24447 1
+ 24435 24443
+ 24437 24446
= 24450 24438
= 24446 1
* 18297 4706
* 18297 7419
+ 24453 24454
* 18300 4708
* 18300 4974
+ 24456 24457
= 24458 1
+ 14914 24454
+ 15034 24457
= 24461 16237
= 24457 1
* 609 7419
* 17 24464
* 818 4974
* 99 24466
= 24467 6830
= 24466 1
* 114 19431
* 197 19433
= 24471 494
refl 24470
law 24473
subst 24472 19431 18297 19459 24474
spec 4278 7419 4279
subst 24469 24470 18304 24475 24476
subst 24469 18304 14916 18331 24477
refl 24465
law 24479
subst 24468 24464 14916 24478 24480
spec 19226 7419 19227
subst 24463 24465 14917 24481 24482
refl 24460
law 24484
subst 24462 24454 14917 24483 24485
+ 1 24457
= 24458 24487
= 24456 1
* 17 7442
* 99 7444
= 24491 6830
refl 24490
law 24493
subst 24492 7442 7412 7472 24494
spec 19226 4706 19227
subst 24489 24490 20509 24495 24496
subst 24489 20509 14914 20524 24497
refl 24455
law 24499
subst 24488 24453 14914 24498 24500
subst 24459 24460 24106 24486 24501
* 18300 7249
+ 24456 19224
= 24503 24504
spec 19282 4706 19283
spec 24505 7419 24506
subst 24452 24455 24106 24502 24507
refl 24449
law 24509
subst 24451 24443 24106 24508 24510
+ 1 24446
= 24447 24512
= 24445 1
* 4693 7419
+ 13775 24515
* 4696 4974
+ 13778 24517
= 24518 1
+ 606 24515
+ 817 24517
= 24521 2127
= 24517 1
* 5 19675
* 17 19677
= 24525 67
refl 24524
law 24527
subst 24526 19675 14910 19712 24528
spec 7020 7419 7021
subst 24523 24524 14914 24529 24530
refl 24520
law 24532
subst 24522 24515 14914 24531 24533
+ 1 24517
= 24518 24535
refl 24516
law 24537
subst 24536 13775 606 13807 24538
subst 24519 24520 24435 24534 24539
spec 13814 7419 13815
subst 24514 24516 24435 24540 24541
refl 24444
law 24543
subst 24513 24442 24435 24542 24544
subst 24448 24449 24436 24511 24545
spec 19362 19426 19363
subst 24434 24444 24436 24546 24547
subst 24434 24436 24108 24441 24548
* 19117 14964
* 19120 14888
= 24551 19360
refl 24550
law 24553
subst 24552 14964 19426 19500 24554
= 14894 19746
refl 23533
law 24557
subst 24556 14973 19117 19509 24558
subst 24431 24550 24432 24555 24559
subst 24431 24432 24108 24549 24560
refl 23535
law 24562
subst 24430 23533 24108 24561 24563
subst 24105 24292 24112 24428 24564
subst 24105 24112 23556 24291 24565
refl 24102
law 24567
subst 24104 23535 23556 24566 24568
+ 1 14899
= 14900 24570
= 14886 1
+ 592 603
+ 592 24573
+ 585 24574
+ 14911 23540
+ 14911 24576
+ 592 24577
+ 592 24578
+ 578 24579
+ 24575 24580
+ 814 815
+ 814 24582
+ 811 24583
+ 15031 23560
+ 15031 24585
+ 814 24586
+ 814 24587
+ 809 24588
+ 24584 24589
= 24590 1
+ 578 23547
+ 585 24592
spec 13873 23547 13874
+ 24574 24580
+ 585 24595
+ 24583 24589
+ 811 24597
= 24598 918
= 24597 1
+ 578 23546
+ 592 24601
spec 13886 23546 13887
+ 24573 24580
+ 592 24604
+ 24582 24589
+ 814 24606
= 24607 1037
= 24606 1
+ 578 23545
+ 592 24610
spec 13886 23545 13887
+ 603 24580
+ 592 24613
+ 815 24589
+ 814 24615
= 24616 1037
= 24615 1
+ 603 24579
+ 578 24619
+ 815 24588
+ 809 24621
= 24622 841
= 24621 1
+ 603 24578
+ 592 24625
+ 815 24587
+ 814 24627
= 24628 1037
= 24627 1
+ 603 24577
+ 592 24631
+ 815 24586
+ 814 24633
= 24634 1037
= 24633 1
+ 603 24576
+ 14911 24637
+ 815 24585
+ 15031 24639
= 24640 15603
+ 815 15603
+ 15031 1876
= 24642 24643
spec 3244 14911 3245
spec 24644 23540 24645
refl 24638
law 24647
subst 24641 24637 23542 24646 24648
spec 24644 24576 24645
subst 24636 24638 23543 24649 24650
refl 24632
law 24652
subst 24635 24631 23543 24651 24653
spec 3238 24577 3246
subst 24630 24632 23544 24654 24655
refl 24626
law 24657
subst 24629 24625 23544 24656 24658
spec 3238 24578 3246
subst 24624 24626 23545 24659 24660
refl 24620
law 24662
subst 24623 24619 23545 24661 24663
spec 14009 24579 14010
subst 24618 24620 24610 24664 24665
refl 24614
law 24667
subst 24617 24613 24610 24666 24668
+ 24582 1
= 24670 3237
spec 3716 603 3717
spec 24671 24580 24672
subst 24609 24614 24611 24669 24673
subst 24609 24611 24601 24612 24674
refl 24605
law 24676
subst 24608 24604 24601 24675 24677
+ 24583 1
+ 814 24670
= 24679 24680
spec 3716 24573 3717
spec 24681 24580 24682
subst 24600 24605 24602 24678 24683
subst 24600 24602 24592 24603 24684
refl 24596
law 24686
subst 24599 24595 24592 24685 24687
+ 24584 1
+ 811 24679
= 24689 24690
spec 3670 24574 3671
spec 24691 24580 24692
subst 24591 24596 24593 24688 24693
subst 24591 24593 23549 24594 24694
+ 24575 23531
+ 24584 14885
= 24697 24689
= 14885 1
* 20086 20086
* 20089 20089
= 24701 1
+ 592 14911
+ 578 24703
+ 592 24576
+ 24704 24705
+ 814 15031
+ 809 24707
+ 814 24585
+ 24708 24709
= 24710 1
+ 24703 24705
+ 578 24712
+ 24707 24709
+ 809 24714
= 24715 841
= 24714 1
+ 14911 24705
+ 592 24718
+ 15031 24709
+ 814 24720
= 24721 1037
spec 15605 24576 15614
refl 24719
law 24724
subst 24722 24718 24578 24723 24725
+ 24707 1
= 24727 15604
spec 3716 14911 3717
spec 24728 24705 24729
subst 24717 24719 24579 24726 24730
refl 24713
law 24732
subst 24716 24712 24579 24731 24733
+ 24708 1
+ 809 24727
= 24735 24736
spec 3687 24703 3688
spec 24737 24705 24738
subst 24711 24713 24580 24734 24739
* 4640 20086
* 20085 20086
+ 24741 24742
* 8036 20089
* 20088 20089
+ 24744 24745
= 24746 1
+ 24704 24742
+ 24708 24745
= 24749 24735
= 24745 1
+ 605 14915
+ 592 24752
+ 14911 23538
+ 24753 24754
+ 816 15035
+ 814 24756
+ 15031 23558
+ 24757 24758
= 24759 1
+ 24752 24754
+ 592 24761
+ 24756 24758
+ 814 24763
= 24764 1037
= 24763 1
+ 14911 23539
+ 605 24767
+ 816 15603
+ 15031 2125
= 24769 24770
spec 3305 14911 3306
spec 24771 23539 24772
+ 14915 24754
+ 605 24774
+ 15035 24758
+ 816 24776
= 24777 2125
spec 19033 23538 19034
refl 24775
law 24780
subst 24778 24774 24767 24779 24781
+ 24756 1
= 24783 16545
spec 3620 14915 3621
spec 24784 24754 24785
subst 24766 24775 24768 24782 24786
subst 24766 24768 24576 24773 24787
refl 24762
law 24789
subst 24765 24761 24576 24788 24790
+ 24757 1
+ 814 24783
= 24792 24793
spec 3716 24752 3717
spec 24794 24754 24795
subst 24760 24762 24705 24791 24796
* 8029 20086
* 17965 20086
+ 24798 24799
* 8037 20089
* 5023 20089
+ 24801 24802
= 24803 1
+ 24753 24799
+ 24757 24802
= 24806 24792
= 24802 1
* 17965 4640
* 17965 20085
+ 24809 24810
* 5023 8036
* 5023 20088
+ 24812 24813
= 24814 1
+ 14911 24810
+ 15031 24813
= 24817 15603
= 24813 1
* 17965 8029
+ 24820 18003
* 5023 8037
* 5023 5023
+ 24822 24823
= 24824 1
+ 14915 18003
+ 15035 24823
= 24827 16529
= 24823 1
subst 24829 17971 14923 18002 18004
refl 24826
law 24831
subst 24828 18003 14923 24830 24832
+ 1 24823
= 24824 24834
= 24822 1
* 17 8134
* 99 8136
= 24838 6830
refl 24837
law 24840
subst 24839 8134 8116 8159 24841
spec 17979 8029 17982
subst 24836 24837 19608 24842 24843
subst 24836 19608 14915 19632 24844
refl 24821
law 24846
subst 24835 24820 14915 24845 24847
subst 24825 24826 23538 24833 24848
* 5023 8595
+ 24822 17977
= 24850 24851
spec 20576 8029 20577
spec 24852 17965 24853
subst 24819 24821 23538 24849 24854
refl 24816
law 24856
subst 24818 24810 23538 24855 24857
+ 1 24813
= 24814 24859
= 24812 1
* 17 8190
* 99 8192
= 24863 6830
refl 24862
law 24865
subst 24864 8190 8172 8215 24866
spec 17979 4640 17982
subst 24861 24862 19236 24867 24868
subst 24861 19236 14911 19259 24869
refl 24811
law 24871
subst 24860 24809 14911 24870 24872
subst 24815 24816 24754 24858 24873
* 5023 8226
+ 24812 17977
= 24875 24876
spec 20576 4640 20577
spec 24877 20085 24878
subst 24808 24811 24754 24874 24879
refl 24805
law 24881
subst 24807 24799 24754 24880 24882
+ 1 24802
= 24803 24884
= 24801 1
* 8029 20085
+ 14253 24887
* 8037 20088
+ 14256 24889
= 24890 1
+ 592 24887
+ 814 24889
= 24893 1037
= 24889 1
* 8029 17965
+ 14254 24896
* 8037 5023
+ 14257 24898
= 24899 1
+ 605 24896
+ 816 24898
= 24902 2125
= 24898 1
* 5 20274
* 17 20276
= 24906 67
refl 24905
law 24908
subst 24907 20274 14912 20304 24909
spec 8994 17965 8995
subst 24904 24905 14915 24910 24911
refl 24901
law 24913
subst 24903 24896 14915 24912 24914
+ 1 24898
= 24899 24916
refl 24897
law 24918
subst 24917 14254 605 14271 24919
subst 24900 24901 24752 24915 24920
* 8037 8595
+ 14257 8992
= 24922 24923
spec 9083 8029 9084
spec 24924 17965 24925
subst 24895 24897 24752 24921 24926
refl 24892
law 24928
subst 24894 24887 24752 24927 24929
+ 1 24889
= 24890 24931
refl 24888
law 24933
subst 24932 14253 592 14303 24934
subst 24891 24892 24753 24930 24935
spec 14310 20085 14311
subst 24886 24888 24753 24936 24937
refl 24800
law 24939
subst 24885 24798 24753 24938 24940
subst 24804 24805 24755 24883 24941
spec 20610 20086 20617
subst 24751 24800 24755 24942 24943
subst 24751 24755 24705 24797 24944
refl 24748
law 24946
subst 24750 24742 24705 24945 24947
+ 1 24745
= 24746 24949
= 24744 1
* 4640 20085
+ 14320 24952
* 8036 20088
+ 14323 24954
= 24955 1
+ 578 24952
+ 809 24954
= 24958 841
= 24954 1
* 4640 17965
+ 14321 24961
* 8036 5023
+ 14324 24963
= 24964 1
+ 592 24961
+ 814 24963
= 24967 1037
= 24963 1
* 1 20163
* 5 20165
= 24971 56
refl 24970
law 24973
subst 24972 20163 14910 20218 24974
spec 9229 17965 9230
subst 24969 24970 14911 24975 24976
refl 24966
law 24978
subst 24968 24961 14911 24977 24979
+ 1 24963
= 24964 24981
refl 24962
law 24983
subst 24982 14321 592 14338 24984
subst 24965 24966 24703 24980 24985
* 8036 8595
+ 14324 9227
= 24987 24988
spec 9272 8029 9273
spec 24989 17965 24990
subst 24960 24962 24703 24986 24991
refl 24957
law 24993
subst 24959 24952 24703 24992 24994
+ 1 24954
= 24955 24996
refl 24953
law 24998
subst 24997 14320 578 14352 24999
subst 24956 24957 24704 24995 25000
spec 14359 20085 14360
subst 24951 24953 24704 25001 25002
refl 24743
law 25004
subst 24950 24741 24704 25003 25005
subst 24747 24748 24706 24948 25006
spec 20650 20086 20651
subst 24702 24743 24706 25007 25008
subst 24702 24706 24580 24740 25009
* 20086 14957
* 20089 14884
= 25012 20648
refl 25011
law 25014
subst 25013 14957 20086 20406 25015
= 14885 20410
refl 23531
law 25018
subst 25017 14957 20086 20406 25019
subst 24699 25011 24700 25016 25020
subst 24699 24700 24580 25010 25021
refl 24696
law 25023
subst 24698 23531 24580 25022 25024
+ 1 14885
= 14886 25026
= 14882 1
* 8701 8701
* 8703 8703
= 25030 1
+ 585 592
+ 25032 24573
+ 811 814
+ 25034 1
+ 811 1037
= 25035 25036
spec 3670 592 3671
spec 25037 24573 25038
* 8025 8701
* 8026 8701
+ 25040 25041
* 8032 8703
* 8033 8703
+ 25043 25044
= 25045 1
+ 25032 25041
+ 25034 25044
= 25048 25035
= 25044 1
+ 14621 14632
+ 14624 14635
= 25052 1
+ 592 14632
+ 814 14635
= 25055 1037
refl 25054
law 25057
subst 25056 14632 603 14664 25058
+ 1 14635
= 25052 25060
refl 25051
law 25062
subst 25061 14621 592 14689 25063
subst 25053 25054 24573 25059 25064
spec 14696 8026 14697
subst 25050 25051 24573 25065 25066
refl 25047
law 25068
subst 25049 25041 24573 25067 25069
+ 1 25044
= 25045 25071
= 25043 1
+ 14713 14724
+ 14716 14727
= 25075 1
+ 585 14724
+ 811 14727
= 25078 918
refl 25077
law 25080
subst 25079 14724 592 14756 25081
+ 1 14727
= 25075 25083
refl 25074
law 25085
subst 25084 14713 585 14780 25086
subst 25076 25077 25032 25082 25087
spec 14787 8026 14788
subst 25073 25074 25032 25088 25089
refl 25042
law 25091
subst 25072 25040 25032 25090 25092
subst 25046 25047 25033 25070 25093
spec 20342 8701 20343
subst 25031 25042 25033 25094 25095
subst 25031 25033 24575 25039 25096
* 8701 14959
* 8703 14881
= 25099 20340
refl 25098
law 25101
subst 25100 14959 8701 20433 25102
= 14882 20661
refl 23530
law 25105
subst 25104 14959 8701 20433 25106
subst 25028 25098 25029 25103 25107
subst 25028 25029 24575 25097 25108
refl 23532
law 25110
subst 25027 23530 24575 25109 25111
subst 24572 24696 24581 25025 25112
subst 24572 24581 23549 24695 25113
refl 23536
law 25115
subst 24571 23532 23549 25114 25116
subst 23537 24102 23557 24569 25117
subst 23537 23557 20701 24101 25118
+ 23536 22969
refl 25120
law 25121
subst 23529 23536 20701 25119 25122
subst 14909 22970 20712 23527 25123
subst 14909 20712 14955 22966 25124
subst 14909 14955 14985 20683 25125
subst 14875 0 99 14879 25126
subst 480 0 189 484 25127
subst 402 0 186 407 25128
mp 293 310 25129
intro 25130
mp 317 14834 25131
intro 25132
dne 25133
intro 25134
= 520 0
= 114 0
imp 25137 86
imp 25138 149
imp 25136 25139
spec 184 99 310
spec 25140 17 25141
mp 193 25142 310
mp 319 25135 25143
intro 25144
mp 313 310 310
mp 314 25145 25146
mp 293 310 25147
intro 25148
+ 419 200
+ 25150 416
* 25151 25151
+ 331 408
+ 25153 423
* 25154 25154
+ 25152 25155
+ 370 223
+ 25157 343
* 186 25158
+ 215 61
+ 25160 347
* 0 25161
+ 25159 25162
* 25163 25158
* 0 25158
* 186 25161
+ 25165 25166
* 25167 25161
+ 25164 25168
+ 25156 25169
+ 231 4834
+ 25171 445
* 25172 454
+ 456 266
+ 25174 460
* 25175 465
+ 25173 25176
+ 25170 25177
* 25154 25151
* 25151 25154
+ 25179 25180
* 25167 25158
* 25163 25161
+ 25182 25183
+ 25181 25184
* 25175 454
* 25172 465
+ 25186 25187
+ 25185 25188
= 25178 25189
= 1 194
refl 188
law 25192
subst 25191 188 0 310 25193
+ 488 231
+ 25195 416
* 25196 25196
+ 331 48
+ 25198 423
* 25199 25199
+ 25197 25200
+ 450 223
+ 25202 495
* 186 25203
+ 215 447
+ 25205 499
* 0 25206
+ 25204 25207
* 25208 25203
* 0 25203
* 186 25206
+ 25210 25211
* 25212 25206
+ 25209 25213
+ 25201 25214
+ 655 700
+ 25216 445
* 25217 515
+ 517 266
+ 25219 460
* 25220 522
+ 25218 25221
+ 25215 25222
* 25199 25196
* 25196 25199
+ 25224 25225
* 25212 25203
* 25208 25206
+ 25227 25228
+ 25226 25229
* 25220 515
* 25217 522
+ 25231 25232
+ 25230 25233
= 25223 25234
+ 488 655
+ 25236 416
* 25237 25237
+ 331 517
+ 25239 423
* 25240 25240
+ 25238 25241
+ 25202 550
* 186 25243
+ 25205 554
* 0 25245
+ 25244 25246
* 25247 25243
* 0 25243
* 186 25245
+ 25249 25250
* 25251 25245
+ 25248 25252
+ 25242 25253
* 25217 566
* 25220 570
+ 25255 25256
+ 25254 25257
= 25258 1
* 189 7531
* 1 25260
* 1 25261
* 5 25260
* 1 25263
* 114 7531
* 99 25265
* 1 25266
* 197 7531
* 99 25268
* 1 25269
* 5 25263
* 5 25266
* 5 25269
* 99 267
* 99 25274
+ 619 25275
+ 616 25276
+ 616 25277
+ 612 25278
+ 25273 25279
+ 25273 25280
+ 25272 25281
+ 25272 25282
+ 25271 25283
+ 605 25284
+ 604 25285
+ 604 25286
+ 603 25287
+ 25270 25288
+ 25270 25289
+ 25267 25290
+ 25267 25291
+ 25264 25292
+ 25264 25293
+ 594 25294
+ 594 25295
+ 592 25296
+ 592 25297
+ 592 25298
+ 592 25299
+ 590 25300
+ 590 25301
+ 25262 25302
+ 585 25303
+ 582 25304
+ 582 25305
+ 578 25306
+ 214 517
+ 25308 661
+ 654 553
+ 25310 666
* 25309 25311
* 25311 25309
+ 25312 25313
+ 447 224
+ 25315 672
* 0 25316
+ 230 48
+ 25318 676
* 194 25319
+ 25317 25320
* 25321 25316
* 194 25316
* 0 25319
+ 25323 25324
* 25325 25319
+ 25322 25326
+ 25314 25327
+ 517 267
+ 25329 690
* 25330 698
+ 553 410
+ 25332 704
* 25333 711
+ 25331 25334
+ 25328 25335
* 25240 25237
* 25237 25240
+ 25337 25338
* 25251 25243
* 25247 25245
+ 25340 25341
+ 25339 25342
* 25220 566
* 25217 570
+ 25344 25345
+ 25343 25346
= 1 25347
= 25347 1
+ 25273 728
+ 25273 25350
+ 25272 25351
+ 25272 25352
+ 604 25353
+ 604 25354
+ 25270 25355
+ 25270 25356
+ 25267 25357
+ 25267 25358
+ 25264 25359
+ 25264 25360
+ 594 25361
+ 594 25362
+ 590 25363
+ 590 25364
+ 582 25365
+ 582 25366
+ 612 25276
+ 25271 25368
+ 605 25369
+ 603 25370
+ 592 25371
+ 592 25372
+ 592 25373
+ 592 25374
+ 25262 25375
+ 585 25376
+ 578 25377
+ 25367 25378
* 188 186
* 188 25380
* 17 25381
* 5 25382
* 197 25380
* 114 25384
* 5 25385
* 189 25380
* 114 25387
* 5 25388
* 17 25385
* 17 25388
+ 25391 789
+ 25391 25392
+ 25390 25393
+ 25390 25394
+ 782 25395
+ 782 25396
+ 25389 25397
+ 25389 25398
+ 25386 25399
+ 25386 25400
+ 25383 25401
+ 25383 25402
+ 770 25403
+ 770 25404
+ 767 25405
+ 767 25406
+ 763 25407
+ 763 25408
* 5 25381
* 5 25410
* 17 25382
* 114 266
* 114 25413
+ 824 25414
+ 821 25415
+ 25412 25416
+ 816 25417
+ 815 25418
+ 814 25419
+ 814 25420
+ 814 25421
+ 814 25422
+ 25411 25423
+ 811 25424
+ 809 25425
+ 25409 25426
= 25427 1
+ 578 25305
+ 582 25429
spec 845 25305 857
+ 25366 25378
+ 582 25432
+ 25408 25426
+ 763 25434
= 25435 843
= 25434 1
+ 578 25304
+ 582 25438
spec 845 25304 857
+ 25365 25378
+ 582 25441
+ 25407 25426
+ 763 25443
= 25444 843
= 25443 1
+ 25262 25301
+ 585 25447
+ 578 25448
+ 590 25449
+ 788 25415
+ 788 25451
+ 821 25452
+ 25391 25453
+ 25391 25454
+ 25390 25455
+ 25390 25456
+ 25412 25457
+ 816 25458
+ 782 25459
+ 782 25460
+ 815 25461
+ 25389 25462
+ 25389 25463
+ 25386 25464
+ 25386 25465
+ 25383 25466
+ 25383 25467
+ 770 25468
+ 770 25469
+ 814 25470
+ 814 25471
+ 814 25472
+ 814 25473
+ 767 25474
+ 25411 25475
+ 811 25476
+ 809 25477
+ 767 25478
= 25479 1
+ 590 25448
+ 578 25481
+ 767 25477
+ 809 25483
= 25484 841
= 25483 1
+ 590 25447
+ 585 25487
+ 767 25476
+ 811 25489
= 25490 918
+ 25411 1
+ 767 25492
+ 25411 922
= 25493 25494
spec 933 25262 934
spec 25495 25301 25496
refl 25488
law 25498
subst 25491 25487 25303 25497 25499
spec 942 25447 943
subst 25486 25488 25304 25500 25501
refl 25482
law 25503
subst 25485 25481 25304 25502 25504
spec 951 25448 952
subst 25480 25482 25438 25505 25506
+ 25364 25378
+ 590 25508
+ 25406 25426
+ 767 25510
= 25511 922
= 25510 1
+ 25262 25300
+ 585 25514
+ 578 25515
+ 590 25516
+ 25411 25474
+ 811 25518
+ 809 25519
+ 767 25520
= 25521 1
+ 590 25515
+ 578 25523
+ 767 25519
+ 809 25525
= 25526 841
= 25525 1
+ 590 25514
+ 585 25529
+ 767 25518
+ 811 25531
= 25532 918
spec 25495 25300 25496
refl 25530
law 25535
subst 25533 25529 25447 25534 25536
spec 942 25514 943
subst 25528 25530 25448 25537 25538
refl 25524
law 25540
subst 25527 25523 25448 25539 25541
spec 951 25515 952
subst 25522 25524 25449 25542 25543
+ 25363 25378
+ 590 25545
+ 25405 25426
+ 767 25547
= 25548 922
= 25547 1
+ 592 25295
+ 592 25551
+ 592 25552
+ 592 25553
+ 25262 25554
+ 585 25555
+ 578 25556
+ 594 25557
+ 814 25469
+ 814 25559
+ 814 25560
+ 814 25561
+ 25411 25562
+ 811 25563
+ 809 25564
+ 770 25565
= 25566 1
+ 594 25556
+ 578 25568
+ 770 25564
+ 809 25570
= 25571 841
= 25570 1
+ 594 25555
+ 585 25574
+ 770 25563
+ 811 25576
= 25577 918
= 25576 1
+ 594 25554
+ 25262 25580
+ 770 25562
+ 25411 25582
= 25583 25492
= 25582 1
+ 594 25553
+ 592 25586
+ 770 25561
+ 814 25588
= 25589 1037
= 25588 1
+ 594 25552
+ 592 25592
+ 770 25560
+ 814 25594
= 25595 1037
= 25594 1
+ 594 25551
+ 592 25598
+ 770 25559
+ 814 25600
= 25601 1037
spec 1054 25295 1064
refl 25599
law 25604
subst 25602 25598 25297 25603 25605
spec 1054 25551 1064
subst 25597 25599 25298 25606 25607
refl 25593
law 25609
subst 25596 25592 25298 25608 25610
spec 1054 25552 1064
subst 25591 25593 25299 25611 25612
refl 25587
law 25614
subst 25590 25586 25299 25613 25615
spec 1054 25553 1064
subst 25585 25587 25300 25616 25617
refl 25581
law 25619
subst 25584 25580 25300 25618 25620
+ 770 25492
+ 25411 1052
= 25622 25623
spec 1062 25262 1063
spec 25624 25554 25625
subst 25579 25581 25514 25621 25626
refl 25575
law 25628
subst 25578 25574 25514 25627 25629
spec 1095 25555 1096
subst 25573 25575 25515 25630 25631
refl 25569
law 25633
subst 25572 25568 25515 25632 25634
spec 1104 25556 1105
subst 25567 25569 25516 25635 25636
+ 25362 25378
+ 594 25638
+ 25404 25426
+ 770 25640
= 25641 1052
= 25640 1
+ 592 25294
+ 592 25644
+ 592 25645
+ 592 25646
+ 25262 25647
+ 585 25648
+ 578 25649
+ 594 25650
+ 814 25468
+ 814 25652
+ 814 25653
+ 814 25654
+ 25411 25655
+ 811 25656
+ 809 25657
+ 770 25658
= 25659 1
+ 594 25649
+ 578 25661
+ 770 25657
+ 809 25663
= 25664 841
= 25663 1
+ 594 25648
+ 585 25667
+ 770 25656
+ 811 25669
= 25670 918
= 25669 1
+ 594 25647
+ 25262 25673
+ 770 25655
+ 25411 25675
= 25676 25492
= 25675 1
+ 594 25646
+ 592 25679
+ 770 25654
+ 814 25681
= 25682 1037
= 25681 1
+ 594 25645
+ 592 25685
+ 770 25653
+ 814 25687
= 25688 1037
= 25687 1
+ 594 25644
+ 592 25691
+ 770 25652
+ 814 25693
= 25694 1037
spec 1054 25294 1064
refl 25692
law 25697
subst 25695 25691 25551 25696 25698
spec 1054 25644 1064
subst 25690 25692 25552 25699 25700
refl 25686
law 25702
subst 25689 25685 25552 25701 25703
spec 1054 25645 1064
subst 25684 25686 25553 25704 25705
refl 25680
law 25707
subst 25683 25679 25553 25706 25708
spec 1054 25646 1064
subst 25678 25680 25554 25709 25710
refl 25674
law 25712
subst 25677 25673 25554 25711 25713
spec 25624 25647 25625
subst 25672 25674 25555 25714 25715
refl 25668
law 25717
subst 25671 25667 25555 25716 25718
spec 1095 25648 1096
subst 25666 25668 25556 25719 25720
refl 25662
law 25722
subst 25665 25661 25556 25721 25723
spec 1104 25649 1105
subst 25660 25662 25557 25724 25725
+ 25361 25378
+ 594 25727
+ 25403 25426
+ 770 25729
= 25730 1052
= 25729 1
+ 592 25293
+ 592 25733
+ 592 25734
+ 592 25735
+ 25262 25736
+ 585 25737
+ 578 25738
+ 25264 25739
+ 814 25467
+ 814 25741
+ 814 25742
+ 814 25743
+ 25411 25744
+ 811 25745
+ 809 25746
+ 25383 25747
= 25748 1
+ 25264 25738
+ 578 25750
+ 25383 25746
+ 809 25752
= 25753 841
= 25752 1
+ 25264 25737
+ 585 25756
+ 25383 25745
+ 811 25758
= 25759 918
= 25758 1
+ 25264 25736
+ 25262 25762
+ 25383 25744
+ 25411 25764
= 25765 25492
= 25764 1
+ 25264 25735
+ 592 25768
+ 25383 25743
+ 814 25770
= 25771 1037
= 25770 1
+ 25264 25734
+ 592 25774
+ 25383 25742
+ 814 25776
= 25777 1037
= 25776 1
+ 25264 25733
+ 592 25780
+ 25383 25741
+ 814 25782
= 25783 1037
+ 25383 1037
+ 25383 1
+ 814 25786
= 25785 25787
* 194 403
* 194 25789
* 99 25790
* 17 25791
+ 25792 8
+ 25792 1
+ 5 25794
= 25793 25795
all 25796
spec 34 25264 310
spec 25797 592 25798
spec 25788 25293 25799
refl 25781
law 25801
subst 25784 25780 25644 25800 25802
spec 25788 25733 25799
subst 25779 25781 25645 25803 25804
refl 25775
law 25806
subst 25778 25774 25645 25805 25807
spec 25788 25734 25799
subst 25773 25775 25646 25808 25809
refl 25769
law 25811
subst 25772 25768 25646 25810 25812
spec 25788 25735 25799
subst 25767 25769 25647 25813 25814
refl 25763
law 25816
subst 25766 25762 25647 25815 25817
+ 25383 25492
+ 25411 25786
= 25819 25820
spec 25797 25262 25798
spec 25821 25736 25822
subst 25761 25763 25648 25818 25823
refl 25757
law 25825
subst 25760 25756 25648 25824 25826
+ 25383 918
+ 811 25786
= 25828 25829
spec 25797 585 25798
spec 25830 25737 25831
subst 25755 25757 25649 25827 25832
refl 25751
law 25834
subst 25754 25750 25649 25833 25835
+ 25383 841
+ 809 25786
= 25837 25838
spec 25797 578 25798
spec 25839 25738 25840
subst 25749 25751 25650 25836 25841
+ 25360 25378
+ 25264 25843
+ 25402 25426
+ 25383 25845
= 25846 25786
= 25845 1
+ 592 25292
+ 592 25849
+ 592 25850
+ 592 25851
+ 25262 25852
+ 585 25853
+ 578 25854
+ 25264 25855
+ 814 25466
+ 814 25857
+ 814 25858
+ 814 25859
+ 25411 25860
+ 811 25861
+ 809 25862
+ 25383 25863
= 25864 1
+ 25264 25854
+ 578 25866
+ 25383 25862
+ 809 25868
= 25869 841
= 25868 1
+ 25264 25853
+ 585 25872
+ 25383 25861
+ 811 25874
= 25875 918
= 25874 1
+ 25264 25852
+ 25262 25878
+ 25383 25860
+ 25411 25880
= 25881 25492
= 25880 1
+ 25264 25851
+ 592 25884
+ 25383 25859
+ 814 25886
= 25887 1037
= 25886 1
+ 25264 25850
+ 592 25890
+ 25383 25858
+ 814 25892
= 25893 1037
= 25892 1
+ 25264 25849
+ 592 25896
+ 25383 25857
+ 814 25898
= 25899 1037
spec 25788 25292 25799
refl 25897
law 25902
subst 25900 25896 25733 25901 25903
spec 25788 25849 25799
subst 25895 25897 25734 25904 25905
refl 25891
law 25907
subst 25894 25890 25734 25906 25908
spec 25788 25850 25799
subst 25889 25891 25735 25909 25910
refl 25885
law 25912
subst 25888 25884 25735 25911 25913
spec 25788 25851 25799
subst 25883 25885 25736 25914 25915
refl 25879
law 25917
subst 25882 25878 25736 25916 25918
spec 25821 25852 25822
subst 25877 25879 25737 25919 25920
refl 25873
law 25922
subst 25876 25872 25737 25921 25923
spec 25830 25853 25831
subst 25871 25873 25738 25924 25925
refl 25867
law 25927
subst 25870 25866 25738 25926 25928
spec 25839 25854 25840
subst 25865 25867 25739 25929 25930
+ 25359 25378
+ 25264 25932
+ 25401 25426
+ 25383 25934
= 25935 25786
= 25934 1
+ 592 25291
+ 592 25938
+ 592 25939
+ 592 25940
+ 25262 25941
+ 585 25942
+ 578 25943
+ 25267 25944
+ 814 25465
+ 814 25946
+ 814 25947
+ 814 25948
+ 25411 25949
+ 811 25950
+ 809 25951
+ 25386 25952
= 25953 1
+ 25267 25943
+ 578 25955
+ 25386 25951
+ 809 25957
= 25958 841
= 25957 1
+ 25267 25942
+ 585 25961
+ 25386 25950
+ 811 25963
= 25964 918
= 25963 1
+ 25267 25941
+ 25262 25967
+ 25386 25949
+ 25411 25969
= 25970 25492
= 25969 1
+ 25267 25940
+ 592 25973
+ 25386 25948
+ 814 25975
= 25976 1037
= 25975 1
+ 25267 25939
+ 592 25979
+ 25386 25947
+ 814 25981
= 25982 1037
= 25981 1
+ 25267 25938
+ 592 25985
+ 25386 25946
+ 814 25987
= 25988 1037
+ 25386 1037
+ 25386 1
+ 814 25991
= 25990 25992
* 189 25789
* 197 25994
* 17 25995
+ 25996 8
+ 25996 1
+ 5 25998
= 25997 25999
all 26000
spec 34 25267 310
spec 26001 592 26002
spec 25993 25291 26003
refl 25986
law 26005
subst 25989 25985 25849 26004 26006
spec 25993 25938 26003
subst 25984 25986 25850 26007 26008
refl 25980
law 26010
subst 25983 25979 25850 26009 26011
spec 25993 25939 26003
subst 25978 25980 25851 26012 26013
refl 25974
law 26015
subst 25977 25973 25851 26014 26016
spec 25993 25940 26003
subst 25972 25974 25852 26017 26018
refl 25968
law 26020
subst 25971 25967 25852 26019 26021
+ 25386 25492
+ 25411 25991
= 26023 26024
spec 26001 25262 26002
spec 26025 25941 26026
subst 25966 25968 25853 26022 26027
refl 25962
law 26029
subst 25965 25961 25853 26028 26030
+ 25386 918
+ 811 25991
= 26032 26033
spec 26001 585 26002
spec 26034 25942 26035
subst 25960 25962 25854 26031 26036
refl 25956
law 26038
subst 25959 25955 25854 26037 26039
+ 25386 841
+ 809 25991
= 26041 26042
spec 26001 578 26002
spec 26043 25943 26044
subst 25954 25956 25855 26040 26045
+ 25358 25378
+ 25267 26047
+ 25400 25426
+ 25386 26049
= 26050 25991
= 26049 1
+ 592 25290
+ 592 26053
+ 592 26054
+ 592 26055
+ 25262 26056
+ 585 26057
+ 578 26058
+ 25267 26059
+ 814 25464
+ 814 26061
+ 814 26062
+ 814 26063
+ 25411 26064
+ 811 26065
+ 809 26066
+ 25386 26067
= 26068 1
+ 25267 26058
+ 578 26070
+ 25386 26066
+ 809 26072
= 26073 841
= 26072 1
+ 25267 26057
+ 585 26076
+ 25386 26065
+ 811 26078
= 26079 918
= 26078 1
+ 25267 26056
+ 25262 26082
+ 25386 26064
+ 25411 26084
= 26085 25492
= 26084 1
+ 25267 26055
+ 592 26088
+ 25386 26063
+ 814 26090
= 26091 1037
= 26090 1
+ 25267 26054
+ 592 26094
+ 25386 26062
+ 814 26096
= 26097 1037
= 26096 1
+ 25267 26053
+ 592 26100
+ 25386 26061
+ 814 26102
= 26103 1037
spec 25993 25290 26003
refl 26101
law 26106
subst 26104 26100 25938 26105 26107
spec 25993 26053 26003
subst 26099 26101 25939 26108 26109
refl 26095
law 26111
subst 26098 26094 25939 26110 26112
spec 25993 26054 26003
subst 26093 26095 25940 26113 26114
refl 26089
law 26116
subst 26092 26088 25940 26115 26117
spec 25993 26055 26003
subst 26087 26089 25941 26118 26119
refl 26083
law 26121
subst 26086 26082 25941 26120 26122
spec 26025 26056 26026
subst 26081 26083 25942 26123 26124
refl 26077
law 26126
subst 26080 26076 25942 26125 26127
spec 26034 26057 26035
subst 26075 26077 25943 26128 26129
refl 26071
law 26131
subst 26074 26070 25943 26130 26132
spec 26043 26058 26044
subst 26069 26071 25944 26133 26134
+ 25357 25378
+ 25267 26136
+ 25399 25426
+ 25386 26138
= 26139 25991
= 26138 1
+ 592 25289
+ 592 26142
+ 592 26143
+ 592 26144
+ 25262 26145
+ 585 26146
+ 578 26147
+ 25270 26148
+ 814 25463
+ 814 26150
+ 814 26151
+ 814 26152
+ 25411 26153
+ 811 26154
+ 809 26155
+ 25389 26156
= 26157 1
+ 25270 26147
+ 578 26159
+ 25389 26155
+ 809 26161
= 26162 841
= 26161 1
+ 25270 26146
+ 585 26165
+ 25389 26154
+ 811 26167
= 26168 918
= 26167 1
+ 25270 26145
+ 25262 26171
+ 25389 26153
+ 25411 26173
= 26174 25492
= 26173 1
+ 25270 26144
+ 592 26177
+ 25389 26152
+ 814 26179
= 26180 1037
= 26179 1
+ 25270 26143
+ 592 26183
+ 25389 26151
+ 814 26185
= 26186 1037
= 26185 1
+ 25270 26142
+ 592 26189
+ 25389 26150
+ 814 26191
= 26192 1037
+ 25389 1037
+ 25389 1
+ 814 26195
= 26194 26196
* 188 25789
* 197 26198
* 17 26199
+ 26200 8
+ 26200 1
+ 5 26202
= 26201 26203
all 26204
spec 34 25270 310
spec 26205 592 26206
spec 26197 25289 26207
refl 26190
law 26209
subst 26193 26189 26053 26208 26210
spec 26197 26142 26207
subst 26188 26190 26054 26211 26212
refl 26184
law 26214
subst 26187 26183 26054 26213 26215
spec 26197 26143 26207
subst 26182 26184 26055 26216 26217
refl 26178
law 26219
subst 26181 26177 26055 26218 26220
spec 26197 26144 26207
subst 26176 26178 26056 26221 26222
refl 26172
law 26224
subst 26175 26171 26056 26223 26225
+ 25389 25492
+ 25411 26195
= 26227 26228
spec 26205 25262 26206
spec 26229 26145 26230
subst 26170 26172 26057 26226 26231
refl 26166
law 26233
subst 26169 26165 26057 26232 26234
+ 25389 918
+ 811 26195
= 26236 26237
spec 26205 585 26206
spec 26238 26146 26239
subst 26164 26166 26058 26235 26240
refl 26160
law 26242
subst 26163 26159 26058 26241 26243
+ 25389 841
+ 809 26195
= 26245 26246
spec 26205 578 26206
spec 26247 26147 26248
subst 26158 26160 26059 26244 26249
+ 25356 25378
+ 25270 26251
+ 25398 25426
+ 25389 26253
= 26254 26195
= 26253 1
+ 592 25288
+ 592 26257
+ 592 26258
+ 592 26259
+ 25262 26260
+ 585 26261
+ 578 26262
+ 25270 26263
+ 814 25462
+ 814 26265
+ 814 26266
+ 814 26267
+ 25411 26268
+ 811 26269
+ 809 26270
+ 25389 26271
= 26272 1
+ 25270 26262
+ 578 26274
+ 25389 26270
+ 809 26276
= 26277 841
= 26276 1
+ 25270 26261
+ 585 26280
+ 25389 26269
+ 811 26282
= 26283 918
= 26282 1
+ 25270 26260
+ 25262 26286
+ 25389 26268
+ 25411 26288
= 26289 25492
= 26288 1
+ 25270 26259
+ 592 26292
+ 25389 26267
+ 814 26294
= 26295 1037
= 26294 1
+ 25270 26258
+ 592 26298
+ 25389 26266
+ 814 26300
= 26301 1037
= 26300 1
+ 25270 26257
+ 592 26304
+ 25389 26265
+ 814 26306
= 26307 1037
spec 26197 25288 26207
refl 26305
law 26310
subst 26308 26304 26142 26309 26311
spec 26197 26257 26207
subst 26303 26305 26143 26312 26313
refl 26299
law 26315
subst 26302 26298 26143 26314 26316
spec 26197 26258 26207
subst 26297 26299 26144 26317 26318
refl 26293
law 26320
subst 26296 26292 26144 26319 26321
spec 26197 26259 26207
subst 26291 26293 26145 26322 26323
refl 26287
law 26325
subst 26290 26286 26145 26324 26326
spec 26229 26260 26230
subst 26285 26287 26146 26327 26328
refl 26281
law 26330
subst 26284 26280 26146 26329 26331
spec 26238 26261 26239
subst 26279 26281 26147 26332 26333
refl 26275
law 26335
subst 26278 26274 26147 26334 26336
spec 26247 26262 26248
subst 26273 26275 26148 26337 26338
+ 25355 25378
+ 25270 26340
+ 25397 25426
+ 25389 26342
= 26343 26195
= 26342 1
+ 603 25286
+ 592 26346
+ 592 26347
+ 592 26348
+ 592 26349
+ 25262 26350
+ 585 26351
+ 578 26352
+ 604 26353
+ 815 25460
+ 814 26355
+ 814 26356
+ 814 26357
+ 814 26358
+ 25411 26359
+ 811 26360
+ 809 26361
+ 782 26362
= 26363 1
+ 604 26352
+ 578 26365
+ 782 26361
+ 809 26367
= 26368 841
= 26367 1
+ 604 26351
+ 585 26371
+ 782 26360
+ 811 26373
= 26374 918
= 26373 1
+ 604 26350
+ 25262 26377
+ 782 26359
+ 25411 26379
= 26380 25492
= 26379 1
+ 604 26349
+ 592 26383
+ 782 26358
+ 814 26385
= 26386 1037
= 26385 1
+ 604 26348
+ 592 26389
+ 782 26357
+ 814 26391
= 26392 1037
= 26391 1
+ 604 26347
+ 592 26395
+ 782 26356
+ 814 26397
= 26398 1037
= 26397 1
+ 604 26346
+ 592 26401
+ 782 26355
+ 814 26403
= 26404 1037
spec 1880 25286 1889
refl 26402
law 26407
subst 26405 26401 25288 26406 26408
spec 1896 26346 1897
subst 26400 26402 26257 26409 26410
refl 26396
law 26412
subst 26399 26395 26257 26411 26413
spec 1896 26347 1897
subst 26394 26396 26258 26414 26415
refl 26390
law 26417
subst 26393 26389 26258 26416 26418
spec 1896 26348 1897
subst 26388 26390 26259 26419 26420
refl 26384
law 26422
subst 26387 26383 26259 26421 26423
spec 1896 26349 1897
subst 26382 26384 26260 26424 26425
refl 26378
law 26427
subst 26381 26377 26260 26426 26428
+ 782 25492
+ 25411 1878
= 26430 26431
spec 1887 25262 1888
spec 26432 26350 26433
subst 26376 26378 26261 26429 26434
refl 26372
law 26436
subst 26375 26371 26261 26435 26437
spec 1929 26351 1930
subst 26370 26372 26262 26438 26439
refl 26366
law 26441
subst 26369 26365 26262 26440 26442
spec 1938 26352 1939
subst 26364 26366 26263 26443 26444
+ 25354 25378
+ 604 26446
+ 25396 25426
+ 782 26448
= 26449 1878
= 26448 1
+ 603 25285
+ 592 26452
+ 592 26453
+ 592 26454
+ 592 26455
+ 25262 26456
+ 585 26457
+ 578 26458
+ 604 26459
+ 815 25459
+ 814 26461
+ 814 26462
+ 814 26463
+ 814 26464
+ 25411 26465
+ 811 26466
+ 809 26467
+ 782 26468
= 26469 1
+ 604 26458
+ 578 26471
+ 782 26467
+ 809 26473
= 26474 841
= 26473 1
+ 604 26457
+ 585 26477
+ 782 26466
+ 811 26479
= 26480 918
= 26479 1
+ 604 26456
+ 25262 26483
+ 782 26465
+ 25411 26485
= 26486 25492
= 26485 1
+ 604 26455
+ 592 26489
+ 782 26464
+ 814 26491
= 26492 1037
= 26491 1
+ 604 26454
+ 592 26495
+ 782 26463
+ 814 26497
= 26498 1037
= 26497 1
+ 604 26453
+ 592 26501
+ 782 26462
+ 814 26503
= 26504 1037
= 26503 1
+ 604 26452
+ 592 26507
+ 782 26461
+ 814 26509
= 26510 1037
spec 1880 25285 1889
refl 26508
law 26513
subst 26511 26507 26346 26512 26514
spec 1896 26452 1897
subst 26506 26508 26347 26515 26516
refl 26502
law 26518
subst 26505 26501 26347 26517 26519
spec 1896 26453 1897
subst 26500 26502 26348 26520 26521
refl 26496
law 26523
subst 26499 26495 26348 26522 26524
spec 1896 26454 1897
subst 26494 26496 26349 26525 26526
refl 26490
law 26528
subst 26493 26489 26349 26527 26529
spec 1896 26455 1897
subst 26488 26490 26350 26530 26531
refl 26484
law 26533
subst 26487 26483 26350 26532 26534
spec 26432 26456 26433
subst 26482 26484 26351 26535 26536
refl 26478
law 26538
subst 26481 26477 26351 26537 26539
spec 1929 26457 1930
subst 26476 26478 26352 26540 26541
refl 26472
law 26543
subst 26475 26471 26352 26542 26544
spec 1938 26458 1939
subst 26470 26472 26353 26545 26546
+ 25353 25378
+ 604 26548
+ 25395 25426
+ 782 26550
= 26551 1878
= 26550 1
+ 25271 25282
+ 605 26554
+ 603 26555
+ 592 26556
+ 592 26557
+ 592 26558
+ 592 26559
+ 25262 26560
+ 585 26561
+ 578 26562
+ 25272 26563
+ 25412 25456
+ 816 26565
+ 815 26566
+ 814 26567
+ 814 26568
+ 814 26569
+ 814 26570
+ 25411 26571
+ 811 26572
+ 809 26573
+ 25390 26574
= 26575 1
+ 25272 26562
+ 578 26577
+ 25390 26573
+ 809 26579
= 26580 841
= 26579 1
+ 25272 26561
+ 585 26583
+ 25390 26572
+ 811 26585
= 26586 918
= 26585 1
+ 25272 26560
+ 25262 26589
+ 25390 26571
+ 25411 26591
= 26592 25492
= 26591 1
+ 25272 26559
+ 592 26595
+ 25390 26570
+ 814 26597
= 26598 1037
= 26597 1
+ 25272 26558
+ 592 26601
+ 25390 26569
+ 814 26603
= 26604 1037
= 26603 1
+ 25272 26557
+ 592 26607
+ 25390 26568
+ 814 26609
= 26610 1037
= 26609 1
+ 25272 26556
+ 592 26613
+ 25390 26567
+ 814 26615
= 26616 1037
= 26615 1
+ 25272 26555
+ 603 26619
+ 25390 26566
+ 815 26621
= 26622 1876
= 26621 1
+ 25272 26554
+ 605 26625
+ 25390 26565
+ 816 26627
= 26628 2125
+ 25412 1
+ 25390 26630
+ 25390 1
+ 25412 26632
= 26631 26633
* 99 25995
+ 26635 8
+ 26635 1
+ 5 26637
= 26636 26638
all 26639
spec 34 25272 310
spec 26640 25271 26641
spec 26634 25282 26642
refl 26626
law 26644
subst 26629 26625 25284 26643 26645
+ 25390 2125
+ 816 26632
= 26647 26648
spec 26640 605 26641
spec 26649 26554 26650
subst 26624 26626 25285 26646 26651
refl 26620
law 26653
subst 26623 26619 25285 26652 26654
+ 25390 1876
+ 815 26632
= 26656 26657
spec 26640 603 26641
spec 26658 26555 26659
subst 26618 26620 26452 26655 26660
refl 26614
law 26662
subst 26617 26613 26452 26661 26663
+ 25390 1037
+ 814 26632
= 26665 26666
spec 26640 592 26641
spec 26667 26556 26668
subst 26612 26614 26453 26664 26669
refl 26608
law 26671
subst 26611 26607 26453 26670 26672
spec 26667 26557 26668
subst 26606 26608 26454 26673 26674
refl 26602
law 26676
subst 26605 26601 26454 26675 26677
spec 26667 26558 26668
subst 26600 26602 26455 26678 26679
refl 26596
law 26681
subst 26599 26595 26455 26680 26682
spec 26667 26559 26668
subst 26594 26596 26456 26683 26684
refl 26590
law 26686
subst 26593 26589 26456 26685 26687
+ 25390 25492
+ 25411 26632
= 26689 26690
spec 26640 25262 26641
spec 26691 26560 26692
subst 26588 26590 26457 26688 26693
refl 26584
law 26695
subst 26587 26583 26457 26694 26696
+ 25390 918
+ 811 26632
= 26698 26699
spec 26640 585 26641
spec 26700 26561 26701
subst 26582 26584 26458 26697 26702
refl 26578
law 26704
subst 26581 26577 26458 26703 26705
+ 25390 841
+ 809 26632
= 26707 26708
spec 26640 578 26641
spec 26709 26562 26710
subst 26576 26578 26459 26706 26711
+ 25352 25378
+ 25272 26713
+ 25394 25426
+ 25390 26715
= 26716 26632
= 26715 1
+ 25271 25281
+ 605 26719
+ 603 26720
+ 592 26721
+ 592 26722
+ 592 26723
+ 592 26724
+ 25262 26725
+ 585 26726
+ 578 26727
+ 25272 26728
+ 25412 25455
+ 816 26730
+ 815 26731
+ 814 26732
+ 814 26733
+ 814 26734
+ 814 26735
+ 25411 26736
+ 811 26737
+ 809 26738
+ 25390 26739
= 26740 1
+ 25272 26727
+ 578 26742
+ 25390 26738
+ 809 26744
= 26745 841
= 26744 1
+ 25272 26726
+ 585 26748
+ 25390 26737
+ 811 26750
= 26751 918
= 26750 1
+ 25272 26725
+ 25262 26754
+ 25390 26736
+ 25411 26756
= 26757 25492
= 26756 1
+ 25272 26724
+ 592 26760
+ 25390 26735
+ 814 26762
= 26763 1037
= 26762 1
+ 25272 26723
+ 592 26766
+ 25390 26734
+ 814 26768
= 26769 1037
= 26768 1
+ 25272 26722
+ 592 26772
+ 25390 26733
+ 814 26774
= 26775 1037
= 26774 1
+ 25272 26721
+ 592 26778
+ 25390 26732
+ 814 26780
= 26781 1037
= 26780 1
+ 25272 26720
+ 603 26784
+ 25390 26731
+ 815 26786
= 26787 1876
= 26786 1
+ 25272 26719
+ 605 26790
+ 25390 26730
+ 816 26792
= 26793 2125
spec 26634 25281 26642
refl 26791
law 26796
subst 26794 26790 26554 26795 26797
spec 26649 26719 26650
subst 26789 26791 26555 26798 26799
refl 26785
law 26801
subst 26788 26784 26555 26800 26802
spec 26658 26720 26659
subst 26783 26785 26556 26803 26804
refl 26779
law 26806
subst 26782 26778 26556 26805 26807
spec 26667 26721 26668
subst 26777 26779 26557 26808 26809
refl 26773
law 26811
subst 26776 26772 26557 26810 26812
spec 26667 26722 26668
subst 26771 26773 26558 26813 26814
refl 26767
law 26816
subst 26770 26766 26558 26815 26817
spec 26667 26723 26668
subst 26765 26767 26559 26818 26819
refl 26761
law 26821
subst 26764 26760 26559 26820 26822
spec 26667 26724 26668
subst 26759 26761 26560 26823 26824
refl 26755
law 26826
subst 26758 26754 26560 26825 26827
spec 26691 26725 26692
subst 26753 26755 26561 26828 26829
refl 26749
law 26831
subst 26752 26748 26561 26830 26832
spec 26700 26726 26701
subst 26747 26749 26562 26833 26834
refl 26743
law 26836
subst 26746 26742 26562 26835 26837
spec 26709 26727 26710
subst 26741 26743 26563 26838 26839
+ 25351 25378
+ 25272 26841
+ 25393 25426
+ 25390 26843
= 26844 26632
= 26843 1
+ 25271 25280
+ 605 26847
+ 603 26848
+ 592 26849
+ 592 26850
+ 592 26851
+ 592 26852
+ 25262 26853
+ 585 26854
+ 578 26855
+ 25273 26856
+ 25412 25454
+ 816 26858
+ 815 26859
+ 814 26860
+ 814 26861
+ 814 26862
+ 814 26863
+ 25411 26864
+ 811 26865
+ 809 26866
+ 25391 26867
= 26868 1
+ 25273 26855
+ 578 26870
+ 25391 26866
+ 809 26872
= 26873 841
= 26872 1
+ 25273 26854
+ 585 26876
+ 25391 26865
+ 811 26878
= 26879 918
= 26878 1
+ 25273 26853
+ 25262 26882
+ 25391 26864
+ 25411 26884
= 26885 25492
= 26884 1
+ 25273 26852
+ 592 26888
+ 25391 26863
+ 814 26890
= 26891 1037
= 26890 1
+ 25273 26851
+ 592 26894
+ 25391 26862
+ 814 26896
= 26897 1037
= 26896 1
+ 25273 26850
+ 592 26900
+ 25391 26861
+ 814 26902
= 26903 1037
= 26902 1
+ 25273 26849
+ 592 26906
+ 25391 26860
+ 814 26908
= 26909 1037
= 26908 1
+ 25273 26848
+ 603 26912
+ 25391 26859
+ 815 26914
= 26915 1876
= 26914 1
+ 25273 26847
+ 605 26918
+ 25391 26858
+ 816 26920
= 26921 2125
+ 25391 26630
+ 25391 1
+ 25412 26924
= 26923 26925
* 99 26199
+ 26927 8
+ 26927 1
+ 5 26929
= 26928 26930
all 26931
spec 34 25273 310
spec 26932 25271 26933
spec 26926 25280 26934
refl 26919
law 26936
subst 26922 26918 26719 26935 26937
+ 25391 2125
+ 816 26924
= 26939 26940
spec 26932 605 26933
spec 26941 26847 26942
subst 26917 26919 26720 26938 26943
refl 26913
law 26945
subst 26916 26912 26720 26944 26946
+ 25391 1876
+ 815 26924
= 26948 26949
spec 26932 603 26933
spec 26950 26848 26951
subst 26911 26913 26721 26947 26952
refl 26907
law 26954
subst 26910 26906 26721 26953 26955
+ 25391 1037
+ 814 26924
= 26957 26958
spec 26932 592 26933
spec 26959 26849 26960
subst 26905 26907 26722 26956 26961
refl 26901
law 26963
subst 26904 26900 26722 26962 26964
spec 26959 26850 26960
subst 26899 26901 26723 26965 26966
refl 26895
law 26968
subst 26898 26894 26723 26967 26969
spec 26959 26851 26960
subst 26893 26895 26724 26970 26971
refl 26889
law 26973
subst 26892 26888 26724 26972 26974
spec 26959 26852 26960
subst 26887 26889 26725 26975 26976
refl 26883
law 26978
subst 26886 26882 26725 26977 26979
+ 25391 25492
+ 25411 26924
= 26981 26982
spec 26932 25262 26933
spec 26983 26853 26984
subst 26881 26883 26726 26980 26985
refl 26877
law 26987
subst 26880 26876 26726 26986 26988
+ 25391 918
+ 811 26924
= 26990 26991
spec 26932 585 26933
spec 26992 26854 26993
subst 26875 26877 26727 26989 26994
refl 26871
law 26996
subst 26874 26870 26727 26995 26997
+ 25391 841
+ 809 26924
= 26999 27000
spec 26932 578 26933
spec 27001 26855 27002
subst 26869 26871 26728 26998 27003
+ 25350 25378
+ 25273 27005
+ 25392 25426
+ 25391 27007
= 27008 26924
= 27007 1
+ 25271 25279
+ 605 27011
+ 603 27012
+ 592 27013
+ 592 27014
+ 592 27015
+ 592 27016
+ 25262 27017
+ 585 27018
+ 578 27019
+ 25273 27020
+ 25412 25453
+ 816 27022
+ 815 27023
+ 814 27024
+ 814 27025
+ 814 27026
+ 814 27027
+ 25411 27028
+ 811 27029
+ 809 27030
+ 25391 27031
= 27032 1
+ 25273 27019
+ 578 27034
+ 25391 27030
+ 809 27036
= 27037 841
= 27036 1
+ 25273 27018
+ 585 27040
+ 25391 27029
+ 811 27042
= 27043 918
= 27042 1
+ 25273 27017
+ 25262 27046
+ 25391 27028
+ 25411 27048
= 27049 25492
= 27048 1
+ 25273 27016
+ 592 27052
+ 25391 27027
+ 814 27054
= 27055 1037
= 27054 1
+ 25273 27015
+ 592 27058
+ 25391 27026
+ 814 27060
= 27061 1037
= 27060 1
+ 25273 27014
+ 592 27064
+ 25391 27025
+ 814 27066
= 27067 1037
= 27066 1
+ 25273 27013
+ 592 27070
+ 25391 27024
+ 814 27072
= 27073 1037
= 27072 1
+ 25273 27012
+ 603 27076
+ 25391 27023
+ 815 27078
= 27079 1876
= 27078 1
+ 25273 27011
+ 605 27082
+ 25391 27022
+ 816 27084
= 27085 2125
spec 26926 25279 26934
refl 27083
law 27088
subst 27086 27082 26847 27087 27089
spec 26941 27011 26942
subst 27081 27083 26848 27090 27091
refl 27077
law 27093
subst 27080 27076 26848 27092 27094
spec 26950 27012 26951
subst 27075 27077 26849 27095 27096
refl 27071
law 27098
subst 27074 27070 26849 27097 27099
spec 26959 27013 26960
subst 27069 27071 26850 27100 27101
refl 27065
law 27103
subst 27068 27064 26850 27102 27104
spec 26959 27014 26960
subst 27063 27065 26851 27105 27106
refl 27059
law 27108
subst 27062 27058 26851 27107 27109
spec 26959 27015 26960
subst 27057 27059 26852 27110 27111
refl 27053
law 27113
subst 27056 27052 26852 27112 27114
spec 26959 27016 26960
subst 27051 27053 26853 27115 27116
refl 27047
law 27118
subst 27050 27046 26853 27117 27119
spec 26983 27017 26984
subst 27045 27047 26854 27120 27121
refl 27041
law 27123
subst 27044 27040 26854 27122 27124
spec 26992 27018 26993
subst 27039 27041 26855 27125 27126
refl 27035
law 27128
subst 27038 27034 26855 27127 27129
spec 27001 27019 27002
subst 27033 27035 26856 27130 27131
+ 728 25378
+ 25273 27133
+ 789 25426
+ 25391 27135
= 27136 26924
= 27135 1
+ 612 25277
+ 25271 27139
+ 605 27140
+ 603 27141
+ 592 27142
+ 592 27143
+ 592 27144
+ 592 27145
+ 25262 27146
+ 585 27147
+ 578 27148
+ 616 27149
+ 821 25451
+ 25412 27151
+ 816 27152
+ 815 27153
+ 814 27154
+ 814 27155
+ 814 27156
+ 814 27157
+ 25411 27158
+ 811 27159
+ 809 27160
+ 788 27161
= 27162 1
+ 616 27148
+ 578 27164
+ 788 27160
+ 809 27166
= 27167 841
= 27166 1
+ 616 27147
+ 585 27170
+ 788 27159
+ 811 27172
= 27173 918
= 27172 1
+ 616 27146
+ 25262 27176
+ 788 27158
+ 25411 27178
= 27179 25492
= 27178 1
+ 616 27145
+ 592 27182
+ 788 27157
+ 814 27184
= 27185 1037
= 27184 1
+ 616 27144
+ 592 27188
+ 788 27156
+ 814 27190
= 27191 1037
= 27190 1
+ 616 27143
+ 592 27194
+ 788 27155
+ 814 27196
= 27197 1037
= 27196 1
+ 616 27142
+ 592 27200
+ 788 27154
+ 814 27202
= 27203 1037
= 27202 1
+ 616 27141
+ 603 27206
+ 788 27153
+ 815 27208
= 27209 1876
= 27208 1
+ 616 27140
+ 605 27212
+ 788 27152
+ 816 27214
= 27215 2125
= 27214 1
+ 616 27139
+ 25271 27218
+ 788 27151
+ 25412 27220
= 27221 26630
spec 2724 25277 2735
refl 27219
law 27224
subst 27222 27218 25279 27223 27225
+ 788 26630
+ 25412 2722
= 27227 27228
spec 2733 25271 2734
spec 27229 27139 27230
subst 27217 27219 27011 27226 27231
refl 27213
law 27233
subst 27216 27212 27011 27232 27234
spec 2751 27140 2752
subst 27211 27213 27012 27235 27236
refl 27207
law 27238
subst 27210 27206 27012 27237 27239
spec 2760 27141 2761
subst 27205 27207 27013 27240 27241
refl 27201
law 27243
subst 27204 27200 27013 27242 27244
spec 2769 27142 2770
subst 27199 27201 27014 27245 27246
refl 27195
law 27248
subst 27198 27194 27014 27247 27249
spec 2769 27143 2770
subst 27193 27195 27015 27250 27251
refl 27189
law 27253
subst 27192 27188 27015 27252 27254
spec 2769 27144 2770
subst 27187 27189 27016 27255 27256
refl 27183
law 27258
subst 27186 27182 27016 27257 27259
spec 2769 27145 2770
subst 27181 27183 27017 27260 27261
refl 27177
law 27263
subst 27180 27176 27017 27262 27264
+ 788 25492
+ 25411 2722
= 27266 27267
spec 2733 25262 2734
spec 27268 27146 27269
subst 27175 27177 27018 27265 27270
refl 27171
law 27272
subst 27174 27170 27018 27271 27273
spec 2802 27147 2803
subst 27169 27171 27019 27274 27275
refl 27165
law 27277
subst 27168 27164 27019 27276 27278
spec 2811 27148 2812
subst 27163 27165 27020 27279 27280
+ 616 25378
+ 616 27282
+ 788 25426
+ 788 27284
= 27285 2722
= 27284 1
+ 616 25377
+ 578 27288
+ 788 25425
+ 809 27290
= 27291 841
= 27290 1
+ 616 25376
+ 585 27294
+ 788 25424
+ 811 27296
= 27297 918
= 27296 1
+ 616 25375
+ 25262 27300
+ 788 25423
+ 25411 27302
= 27303 25492
= 27302 1
+ 616 25374
+ 592 27306
+ 788 25422
+ 814 27308
= 27309 1037
= 27308 1
+ 616 25373
+ 592 27312
+ 788 25421
+ 814 27314
= 27315 1037
= 27314 1
+ 616 25372
+ 592 27318
+ 788 25420
+ 814 27320
= 27321 1037
= 27320 1
+ 616 25371
+ 592 27324
+ 788 25419
+ 814 27326
= 27327 1037
= 27326 1
+ 616 25370
+ 603 27330
+ 788 25418
+ 815 27332
= 27333 1876
= 27332 1
+ 616 25369
+ 605 27336
+ 788 25417
+ 816 27338
= 27339 2125
= 27338 1
+ 616 25368
+ 25271 27342
+ 788 25416
+ 25412 27344
= 27345 26630
spec 2724 25276 2735
refl 27343
law 27348
subst 27346 27342 27139 27347 27349
spec 27229 25368 27230
subst 27341 27343 27140 27350 27351
refl 27337
law 27353
subst 27340 27336 27140 27352 27354
spec 2751 25369 2752
subst 27335 27337 27141 27355 27356
refl 27331
law 27358
subst 27334 27330 27141 27357 27359
spec 2760 25370 2761
subst 27329 27331 27142 27360 27361
refl 27325
law 27363
subst 27328 27324 27142 27362 27364
spec 2769 25371 2770
subst 27323 27325 27143 27365 27366
refl 27319
law 27368
subst 27322 27318 27143 27367 27369
spec 2769 25372 2770
subst 27317 27319 27144 27370 27371
refl 27313
law 27373
subst 27316 27312 27144 27372 27374
spec 2769 25373 2770
subst 27311 27313 27145 27375 27376
refl 27307
law 27378
subst 27310 27306 27145 27377 27379
spec 2769 25374 2770
subst 27305 27307 27146 27380 27381
refl 27301
law 27383
subst 27304 27300 27146 27382 27384
spec 27268 25375 27269
subst 27299 27301 27147 27385 27386
refl 27295
law 27388
subst 27298 27294 27147 27387 27389
spec 2802 25376 2803
subst 27293 27295 27148 27390 27391
refl 27289
law 27393
subst 27292 27288 27148 27392 27394
spec 2811 25377 2812
subst 27287 27289 27149 27395 27396
refl 27283
law 27398
subst 27286 27282 27149 27397 27399
spec 2936 25378 2942
subst 27138 27283 27150 27400 27401
subst 27138 27150 27020 27281 27402
refl 27134
law 27404
subst 27137 27133 27020 27403 27405
+ 25392 1
+ 25391 2934
= 27407 27408
+ 26927 5
+ 27410 1
= 27411 26928
all 27412
spec 23 25273 310
spec 27413 728 27414
spec 27409 25378 27415
subst 27010 27134 27021 27406 27416
subst 27010 27021 26856 27132 27417
refl 27006
law 27419
subst 27009 27005 26856 27418 27420
+ 25393 1
+ 25391 27407
= 27422 27423
spec 27413 25350 27414
spec 27424 25378 27425
subst 26846 27006 26857 27421 27426
subst 26846 26857 26728 27004 27427
refl 26842
law 27429
subst 26845 26841 26728 27428 27430
+ 25394 1
+ 25390 27422
= 27432 27433
+ 26635 5
+ 27435 1
= 27436 26636
all 27437
spec 23 25272 310
spec 27438 25351 27439
spec 27434 25378 27440
subst 26718 26842 26729 27431 27441
subst 26718 26729 26563 26840 27442
refl 26714
law 27444
subst 26717 26713 26563 27443 27445
+ 25395 1
+ 25390 27432
= 27447 27448
spec 27438 25352 27439
spec 27449 25378 27450
subst 26553 26714 26564 27446 27451
subst 26553 26564 26459 26712 27452
refl 26549
law 27454
subst 26552 26548 26459 27453 27455
+ 25396 1
+ 782 27447
= 27457 27458
spec 3005 25353 3006
spec 27459 25378 27460
subst 26451 26549 26460 27456 27461
subst 26451 26460 26353 26547 27462
refl 26447
law 27464
subst 26450 26446 26353 27463 27465
+ 25397 1
+ 782 27457
= 27467 27468
spec 3005 25354 3006
spec 27469 25378 27470
subst 26345 26447 26354 27466 27471
subst 26345 26354 26263 26445 27472
refl 26341
law 27474
subst 26344 26340 26263 27473 27475
+ 25398 1
+ 25389 27467
= 27477 27478
+ 26200 5
+ 27480 1
= 27481 26201
all 27482
spec 23 25270 310
spec 27483 25355 27484
spec 27479 25378 27485
subst 26256 26341 26264 27476 27486
subst 26256 26264 26148 26339 27487
refl 26252
law 27489
subst 26255 26251 26148 27488 27490
+ 25399 1
+ 25389 27477
= 27492 27493
spec 27483 25356 27484
spec 27494 25378 27495
subst 26141 26252 26149 27491 27496
subst 26141 26149 26059 26250 27497
refl 26137
law 27499
subst 26140 26136 26059 27498 27500
+ 25400 1
+ 25386 27492
= 27502 27503
+ 25996 5
+ 27505 1
= 27506 25997
all 27507
spec 23 25267 310
spec 27508 25357 27509
spec 27504 25378 27510
subst 26052 26137 26060 27501 27511
subst 26052 26060 25944 26135 27512
refl 26048
law 27514
subst 26051 26047 25944 27513 27515
+ 25401 1
+ 25386 27502
= 27517 27518
spec 27508 25358 27509
spec 27519 25378 27520
subst 25937 26048 25945 27516 27521
subst 25937 25945 25855 26046 27522
refl 25933
law 27524
subst 25936 25932 25855 27523 27525
+ 25402 1
+ 25383 27517
= 27527 27528
+ 25792 5
+ 27530 1
= 27531 25793
all 27532
spec 23 25264 310
spec 27533 25359 27534
spec 27529 25378 27535
subst 25848 25933 25856 27526 27536
subst 25848 25856 25739 25931 27537
refl 25844
law 27539
subst 25847 25843 25739 27538 27540
+ 25403 1
+ 25383 27527
= 27542 27543
spec 27533 25360 27534
spec 27544 25378 27545
subst 25732 25844 25740 27541 27546
subst 25732 25740 25650 25842 27547
refl 25728
law 27549
subst 25731 25727 25650 27548 27550
+ 25404 1
+ 770 27542
= 27552 27553
spec 3105 25361 3106
spec 27554 25378 27555
subst 25643 25728 25651 27551 27556
subst 25643 25651 25557 25726 27557
refl 25639
law 27559
subst 25642 25638 25557 27558 27560
+ 25405 1
+ 770 27552
= 27562 27563
spec 3105 25362 3106
spec 27564 25378 27565
subst 25550 25639 25558 27561 27566
subst 25550 25558 25516 25637 27567
refl 25546
law 27569
subst 25549 25545 25516 27568 27570
+ 25406 1
+ 767 27562
= 27572 27573
spec 3130 25363 3131
spec 27574 25378 27575
subst 25513 25546 25517 27571 27576
subst 25513 25517 25449 25544 27577
refl 25509
law 27579
subst 25512 25508 25449 27578 27580
+ 25407 1
+ 767 27572
= 27582 27583
spec 3130 25364 3131
spec 27584 25378 27585
subst 25446 25509 25450 27581 27586
subst 25446 25450 25438 25507 27587
refl 25442
law 27589
subst 25445 25441 25438 27588 27590
+ 25408 1
+ 763 27582
= 27592 27593
spec 3155 25365 3156
spec 27594 25378 27595
subst 25437 25442 25439 27591 27596
subst 25437 25439 25429 25440 27597
refl 25433
law 27599
subst 25436 25432 25429 27598 27600
+ 25409 1
+ 763 27592
= 27602 27603
spec 3155 25366 3156
spec 27604 25378 27605
subst 25428 25433 25430 27601 27606
subst 25428 25430 25307 25431 27607
+ 25367 25335
+ 25409 25346
= 27610 27602
= 25346 1
+ 25262 25371
+ 585 27613
+ 578 27614
+ 27615 3180
+ 25411 25419
+ 811 27617
+ 809 27618
+ 27619 3187
= 27620 1
+ 27614 3180
+ 578 27622
+ 27618 3187
+ 809 27624
= 27625 841
= 27624 1
+ 27613 3180
+ 585 27628
+ 27617 3187
+ 811 27630
= 27631 918
= 27630 1
+ 25371 3180
+ 25262 27634
+ 25419 3187
+ 25411 27636
= 27637 25492
= 27636 1
+ 592 25370
+ 592 27640
+ 592 27641
+ 592 27642
+ 603 27643
+ 814 25418
+ 814 27645
+ 814 27646
+ 814 27647
+ 815 27648
= 27649 1
+ 603 27642
+ 592 27651
+ 815 27647
+ 814 27653
= 27654 1037
= 27653 1
+ 603 27641
+ 592 27657
+ 815 27646
+ 814 27659
= 27660 1037
= 27659 1
+ 603 27640
+ 592 27663
+ 815 27645
+ 814 27665
= 27666 1037
spec 3238 25370 3246
refl 27664
law 27669
subst 27667 27663 25372 27668 27670
spec 3238 27640 3246
subst 27662 27664 25373 27671 27672
refl 27658
law 27674
subst 27661 27657 25373 27673 27675
spec 3238 27641 3246
subst 27656 27658 25374 27676 27677
refl 27652
law 27679
subst 27655 27651 25374 27678 27680
spec 3238 27642 3246
subst 27650 27652 25375 27681 27682
+ 25370 3180
+ 603 27684
+ 25418 3187
+ 815 27686
= 27687 1876
= 27686 1
+ 592 25369
+ 592 27690
+ 592 27691
+ 592 27692
+ 605 27693
+ 814 25417
+ 814 27695
+ 814 27696
+ 814 27697
+ 816 27698
= 27699 1
+ 605 27692
+ 592 27701
+ 816 27697
+ 814 27703
= 27704 1037
= 27703 1
+ 605 27691
+ 592 27707
+ 816 27696
+ 814 27709
= 27710 1037
= 27709 1
+ 605 27690
+ 592 27713
+ 816 27695
+ 814 27715
= 27716 1037
spec 3299 25369 3307
refl 27714
law 27719
subst 27717 27713 27640 27718 27720
spec 3299 27690 3307
subst 27712 27714 27641 27721 27722
refl 27708
law 27724
subst 27711 27707 27641 27723 27725
spec 3299 27691 3307
subst 27706 27708 27642 27726 27727
refl 27702
law 27729
subst 27705 27701 27642 27728 27730
spec 3299 27692 3307
subst 27700 27702 27643 27731 27732
+ 25369 3180
+ 605 27734
+ 25417 3187
+ 816 27736
= 27737 2125
= 27736 1
+ 592 25368
+ 592 27740
+ 592 27741
+ 592 27742
+ 25271 27743
+ 814 25416
+ 814 27745
+ 814 27746
+ 814 27747
+ 25412 27748
= 27749 1
+ 25271 27742
+ 592 27751
+ 25412 27747
+ 814 27753
= 27754 1037
= 27753 1
+ 25271 27741
+ 592 27757
+ 25412 27746
+ 814 27759
= 27760 1037
= 27759 1
+ 25271 27740
+ 592 27763
+ 25412 27745
+ 814 27765
= 27766 1037
+ 25412 1037
+ 814 26630
= 27768 27769
* 99 25791
+ 27771 8
+ 27771 1
+ 5 27773
= 27772 27774
all 27775
spec 34 25271 310
spec 27776 592 27777
spec 27770 25368 27778
refl 27764
law 27780
subst 27767 27763 27690 27779 27781
spec 27770 27740 27778
subst 27762 27764 27691 27782 27783
refl 27758
law 27785
subst 27761 27757 27691 27784 27786
spec 27770 27741 27778
subst 27756 27758 27692 27787 27788
refl 27752
law 27790
subst 27755 27751 27692 27789 27791
spec 27770 27742 27778
subst 27750 27752 27693 27792 27793
+ 25368 3180
+ 25271 27795
+ 25416 3187
+ 25412 27797
= 27798 26630
= 27797 1
+ 592 25276
+ 592 27801
+ 592 27802
+ 592 27803
+ 612 27804
+ 814 25415
+ 814 27806
+ 814 27807
+ 814 27808
+ 821 27809
= 27810 1
+ 612 27803
+ 592 27812
+ 821 27808
+ 814 27814
= 27815 1037
= 27814 1
+ 612 27802
+ 592 27818
+ 821 27807
+ 814 27820
= 27821 1037
= 27820 1
+ 612 27801
+ 592 27824
+ 821 27806
+ 814 27826
= 27827 1037
spec 3421 25276 3432
refl 27825
law 27830
subst 27828 27824 27740 27829 27831
spec 3421 27801 3432
subst 27823 27825 27741 27832 27833
refl 27819
law 27835
subst 27822 27818 27741 27834 27836
spec 3421 27802 3432
subst 27817 27819 27742 27837 27838
refl 27813
law 27840
subst 27816 27812 27742 27839 27841
spec 3421 27803 3432
subst 27811 27813 27743 27842 27843
+ 25276 3180
+ 612 27845
+ 25415 3187
+ 821 27847
= 27848 2720
= 27847 1
+ 592 25275
+ 592 27851
+ 592 27852
+ 592 27853
+ 619 27854
+ 814 25414
+ 814 27856
+ 814 27857
+ 814 27858
+ 824 27859
= 27860 1
+ 619 27853
+ 592 27862
+ 824 27858
+ 814 27864
= 27865 1037
= 27864 1
+ 619 27852
+ 592 27868
+ 824 27857
+ 814 27870
= 27871 1037
= 27870 1
+ 619 27851
+ 592 27874
+ 824 27856
+ 814 27876
= 27877 1037
spec 3486 25275 3496
refl 27875
law 27880
subst 27878 27874 27801 27879 27881
spec 3486 27851 3496
subst 27873 27875 27802 27882 27883
refl 27869
law 27885
subst 27872 27868 27802 27884 27886
spec 3486 27852 3496
subst 27867 27869 27803 27887 27888
refl 27863
law 27890
subst 27866 27862 27803 27889 27891
spec 3486 27853 3496
subst 27861 27863 27804 27892 27893
+ 25275 3180
+ 619 27895
+ 25414 3187
+ 824 27897
= 27898 3484
= 27897 1
+ 25275 3179
+ 592 27901
+ 25414 3186
+ 814 27903
= 27904 1037
= 27903 1
+ 25275 3178
+ 592 27907
+ 25414 3185
+ 814 27909
= 27910 1037
= 27909 1
+ 25275 592
+ 592 27913
+ 25414 814
+ 814 27915
= 27916 1037
+ 25414 1
+ 1 25414
= 27918 27919
spec 15 25275 310
spec 27920 592 27921
refl 27914
law 27923
subst 27917 27913 27851 27922 27924
+ 25414 1037
+ 814 27918
= 27926 27927
+ 583 8
+ 583 1
+ 5 27930
= 27929 27931
all 27932
spec 34 25275 310
spec 27933 592 27934
spec 27928 592 27935
subst 27912 27914 27852 27925 27936
refl 27908
law 27938
subst 27911 27907 27852 27937 27939
spec 27928 3178 27935
subst 27906 27908 27853 27940 27941
refl 27902
law 27943
subst 27905 27901 27853 27942 27944
spec 27928 3179 27935
subst 27900 27902 27854 27945 27946
refl 27896
law 27948
subst 27899 27895 27854 27947 27949
+ 25415 1
+ 824 27918
= 27951 27952
spec 3575 25275 3576
spec 27953 3180 27954
subst 27850 27896 27855 27950 27955
subst 27850 27855 27804 27894 27956
refl 27846
law 27958
subst 27849 27845 27804 27957 27959
+ 25416 1
+ 821 27951
= 27961 27962
spec 3590 25276 3591
spec 27963 3180 27964
subst 27800 27846 27805 27960 27965
subst 27800 27805 27743 27844 27966
refl 27796
law 27968
subst 27799 27795 27743 27967 27969
+ 25417 1
+ 25412 27961
= 27971 27972
+ 27771 5
+ 27974 1
= 27975 27772
all 27976
spec 23 25271 310
spec 27977 25368 27978
spec 27973 3180 27979
subst 27739 27796 27744 27970 27980
subst 27739 27744 27693 27794 27981
refl 27735
law 27983
subst 27738 27734 27693 27982 27984
+ 25418 1
+ 816 27971
= 27986 27987
spec 3620 25369 3621
spec 27988 3180 27989
subst 27689 27735 27694 27985 27990
subst 27689 27694 27643 27733 27991
refl 27685
law 27993
subst 27688 27684 27643 27992 27994
+ 25419 1
+ 815 27986
= 27996 27997
spec 3635 25370 3636
spec 27998 3180 27999
subst 27639 27685 27644 27995 28000
subst 27639 27644 25375 27683 28001
refl 27635
law 28003
subst 27638 27634 25375 28002 28004
+ 27617 1
+ 25411 27996
= 28006 28007
* 17 25790
* 17 28009
+ 28010 5
+ 28011 1
+ 28010 8
= 28012 28013
all 28014
spec 23 25262 310
spec 28015 25371 28016
spec 28008 3180 28017
subst 27633 27635 25376 28005 28018
refl 27629
law 28020
subst 27632 27628 25376 28019 28021
+ 27618 1
+ 811 28006
= 28023 28024
spec 3670 27613 3671
spec 28025 3180 28026
subst 27627 27629 25377 28022 28027
refl 27623
law 28029
subst 27626 27622 25377 28028 28030
+ 27619 1
+ 809 28023
= 28032 28033
spec 3687 27614 3688
spec 28034 3180 28035
subst 27621 27623 25378 28031 28036
+ 27615 25334
+ 27619 25345
= 28039 28032
= 25345 1
= 25345 4181
= 25217 1
= 25217 4311
= 25216 1
+ 0 410
+ 0 700
= 28047 2
spec 49 189 310
refl 28046
law 28050
subst 28048 410 0 28049 28051
+ 1 700
= 25216 28053
mul0 189
law 28055
refl 25332
law 28057
subst 28054 553 0 28056 28058
subst 28045 28046 4154 28052 28059
subst 28045 4154 0 4156 28060
refl 25333
law 28062
subst 28044 25332 0 28061 28063
subst 28043 4186 4184 4310 28064
subst 28043 4184 3696 4185 28065
refl 25334
law 28067
subst 28042 25333 3696 28066 28068
subst 28041 4030 3700 4180 28069
subst 28041 3700 3180 4029 28070
refl 28038
law 28072
subst 28040 25334 3180 28071 28073
+ 1 25345
= 25346 28075
= 25344 1
+ 617 267
+ 610 28078
* 28079 4351
+ 822 266
+ 819 28081
* 28082 4358
= 28083 1
+ 25271 25276
+ 605 28085
+ 25262 28086
+ 585 28087
+ 4362 28088
+ 25412 25415
+ 816 28090
+ 25411 28091
+ 811 28092
+ 4369 28093
= 28094 1
+ 4361 28088
+ 578 28096
+ 4368 28093
+ 809 28098
= 28099 841
= 28098 1
+ 25262 25370
+ 585 28102
+ 603 28103
+ 25411 25418
+ 811 28105
+ 815 28106
= 28107 1
+ 603 28102
+ 585 28109
+ 815 28105
+ 811 28111
= 28112 918
+ 815 25492
+ 25411 1876
= 28114 28115
spec 3244 25262 3245
spec 28116 25370 28117
refl 28110
law 28119
subst 28113 28109 27613 28118 28120
spec 4404 28102 4405
subst 28108 28110 27614 28121 28122
+ 612 28088
+ 603 28124
+ 821 28093
+ 815 28126
= 28127 1876
= 28126 1
+ 612 28087
+ 585 28130
+ 821 28092
+ 811 28132
= 28133 918
= 28132 1
+ 612 28086
+ 25262 28136
+ 821 28091
+ 25411 28138
= 28139 25492
= 28138 1
+ 612 28085
+ 605 28142
+ 821 28090
+ 816 28144
= 28145 2125
+ 821 26630
+ 25412 2720
= 28147 28148
spec 3430 25271 3431
spec 28149 25276 28150
refl 28143
law 28152
subst 28146 28142 25369 28151 28153
spec 4441 28085 4442
subst 28141 28143 25370 28154 28155
refl 28137
law 28157
subst 28140 28136 25370 28156 28158
+ 821 25492
+ 25411 2720
= 28160 28161
spec 3430 25262 3431
spec 28162 28086 28163
subst 28135 28137 28102 28159 28164
refl 28131
law 28166
subst 28134 28130 28102 28165 28167
spec 4459 28087 4460
subst 28129 28131 28103 28168 28169
refl 28125
law 28171
subst 28128 28124 28103 28170 28172
spec 4468 28088 4469
subst 28101 28125 28104 28173 28174
subst 28101 28104 27614 28123 28175
refl 28097
law 28177
subst 28100 28096 27614 28176 28178
spec 4478 28088 4479
subst 28095 28097 27615 28179 28180
* 28078 4351
+ 4482 28182
* 28081 4358
+ 4485 28184
= 28185 1
+ 4362 28182
+ 4369 28184
= 28188 4476
= 28184 1
+ 25271 25275
+ 25262 28191
+ 4494 28192
+ 25412 25414
+ 25411 28194
+ 4499 28195
= 28196 1
+ 4493 28192
+ 585 28198
+ 4498 28195
+ 811 28200
= 28201 918
= 28200 1
+ 25262 28085
+ 605 28204
+ 816 25492
+ 25411 2125
= 28206 28207
spec 3305 25262 3306
spec 28208 28085 28209
+ 619 28192
+ 605 28211
+ 824 28195
+ 816 28213
= 28214 2125
= 28213 1
+ 619 28191
+ 25262 28217
+ 824 28194
+ 25411 28219
= 28220 25492
+ 824 26630
+ 25412 3484
= 28222 28223
spec 3494 25271 3495
spec 28224 25275 28225
refl 28218
law 28227
subst 28221 28217 28085 28226 28228
+ 824 25492
+ 25411 3484
= 28230 28231
spec 3494 25262 3495
spec 28232 28191 28233
subst 28216 28218 28204 28229 28234
refl 28212
law 28236
subst 28215 28211 28204 28235 28237
spec 4547 28192 4548
subst 28203 28212 28205 28238 28239
subst 28203 28205 28087 28210 28240
refl 28199
law 28242
subst 28202 28198 28087 28241 28243
spec 4557 28192 4558
subst 28197 28199 28088 28244 28245
* 267 4351
+ 4561 28247
* 266 4358
+ 4564 28249
= 28250 1
+ 4494 28247
+ 4499 28249
= 28253 4555
= 28249 1
* 267 4348
* 267 4350
+ 28256 28257
* 266 4355
* 266 4357
+ 28259 28260
= 28261 1
+ 25262 28257
+ 25411 28260
= 28264 25492
= 28260 1
* 267 4349
* 267 252
+ 28267 28268
* 266 4356
* 266 365
+ 28270 28271
= 28272 1
+ 25271 28268
+ 25412 28271
= 28275 26630
= 28271 1
* 99 18107
* 189 28278
* 114 6962
* 188 28280
= 28281 1
* 189 18107
* 99 28283
* 188 6962
* 114 28285
= 28286 520
= 28285 1
* 18107 189
* 6962 1
* 114 231
= 28290 28291
spec 4609 189 4610
spec 28292 189 28293
* 214 189
* 331 188
= 28296 4834
= 231 4834
spec 63 189 310
spec 28298 99 28299
refl 28295
law 28301
subst 28297 214 18107 28300 28302
= 1 28296
* 331 1
* 188 520
= 28305 28306
all 4849
spec 83 189 310
spec 28308 99 28309
spec 28307 189 28310
subst 28304 28295 28283 28311 28302
subst 28288 28295 28289 28303 28312
subst 28288 28289 25274 28294 28313
refl 28284
law 28315
subst 28287 28283 25274 28314 28316
* 18107 18107
spec 28292 18107 28293
* 214 18107
* 331 6962
* 1 6962
= 28321 28322
refl 28320
law 28324
subst 28323 214 18107 28300 28325
= 1 28321
spec 28307 18107 28310
subst 28327 28320 28279 28328 28325
subst 28282 28320 28318 28326 28329
subst 28282 28318 28284 28319 28330
subst 28282 28284 25275 28317 28331
* 189 252
* 189 28333
* 188 365
* 188 28335
= 28336 231
= 28335 1
* 99 214
* 114 331
= 28340 520
refl 28339
law 28342
subst 28341 214 18107 28300 28343
* 18107 99
spec 28292 99 28293
* 214 99
* 331 114
= 28348 419
refl 28347
law 28350
subst 28349 214 18107 28300 28351
= 1 28348
spec 28307 99 28310
subst 28353 28347 28333 28354 28351
subst 28338 28347 28345 28352 28355
subst 28338 28345 28339 28346 28356
subst 28338 28339 28278 28344 28357
refl 28334
law 28359
subst 28337 28333 28278 28358 28360
* 266 1
* 188 231
= 28362 28363
spec 28308 189 28309
spec 28364 252 28365
subst 28277 28334 28279 28361 28366
subst 28277 28279 25275 28332 28367
refl 28274
law 28369
subst 28276 28268 25275 28368 28370
+ 1 28271
= 28272 28372
= 28270 1
* 5 7531
* 5 28375
* 189 28376
* 17 25380
* 17 28378
* 188 28379
= 28380 1
* 189 28375
* 5 28382
* 188 28378
* 17 28384
= 28385 67
= 28384 1
* 3873 7531
* 17965 1
* 17 231
= 28389 28390
spec 3760 189 3761
spec 28391 7531 28392
* 230 7531
* 215 25380
* 1 25380
= 28395 28396
spec 28298 5 28299
refl 28394
law 28399
subst 28397 230 3873 28398 28400
= 1 28395
* 215 1
* 188 67
= 28403 28404
spec 28308 5 28309
spec 28405 7531 28406
subst 28402 28394 28382 28407 28400
subst 28387 28394 28388 28401 28408
subst 28387 28388 25263 28393 28409
refl 28383
law 28411
subst 28386 28382 25263 28410 28412
* 3873 28375
spec 28391 28375 28392
* 230 28375
* 215 28378
* 1 28378
= 28417 28418
refl 28416
law 28420
subst 28419 230 3873 28398 28421
= 1 28417
spec 28405 28375 28406
subst 28423 28416 28377 28424 28421
subst 28381 28416 28414 28422 28425
subst 28381 28414 28383 28415 28426
subst 28381 28383 25271 28413 28427
* 189 4349
* 189 28429
* 188 4356
* 188 28431
= 28432 231
= 28431 1
* 189 3697
* 5 28435
* 188 3702
* 17 28437
= 28438 67
= 28437 1
* 3873 194
spec 28391 194 28392
* 230 194
* 215 186
= 28444 3914
refl 28443
law 28446
subst 28445 230 3873 28398 28447
= 1 28444
spec 28405 194 28406
subst 28449 28443 28435 28450 28447
subst 28440 28443 28441 28448 28451
subst 28440 28441 28375 28442 28452
refl 28436
law 28454
subst 28439 28435 28375 28453 28455
* 3873 3697
spec 28391 3697 28392
* 230 3697
* 215 3702
= 28460 3949
refl 28459
law 28462
subst 28461 230 3873 28398 28463
= 1 28460
spec 28405 3697 28406
subst 28465 28459 28429 28466 28463
subst 28434 28459 28457 28464 28467
subst 28434 28457 28436 28458 28468
subst 28434 28436 28376 28456 28469
refl 28430
law 28471
subst 28433 28429 28376 28470 28472
spec 28364 4349 28365
subst 28374 28430 28377 28473 28474
subst 28374 28377 25271 28428 28475
refl 28269
law 28477
subst 28373 28267 25271 28476 28478
subst 28273 28274 28191 28371 28479
* 266 4801
+ 28270 28362
= 28481 28482
* 376 8
* 376 5
+ 28485 4680
= 28484 28486
all 28487
spec 71 267 310
spec 28488 4349 28489
spec 28483 252 28490
subst 28266 28269 28191 28480 28491
refl 28263
law 28493
subst 28265 28257 28191 28492 28494
+ 1 28260
= 28261 28496
= 28259 1
* 1 7531
* 1 28499
* 189 28500
* 5 25380
* 5 28502
* 188 28503
= 28504 1
* 189 28499
* 1 28506
* 188 28502
* 5 28508
= 28509 56
= 28508 1
* 321 7531
* 4706 1
* 5 231
= 28513 28514
spec 82 189 3797
spec 28515 7531 28516
* 224 7531
* 223 25380
= 28519 28396
spec 28298 1 28299
refl 28518
law 28522
subst 28520 224 321 28521 28523
= 1 28519
spec 28308 1 28309
spec 3861 7531 28526
subst 28525 28518 28506 28527 28523
subst 28511 28518 28512 28524 28528
subst 28511 28512 25261 28517 28529
refl 28507
law 28531
subst 28510 28506 25261 28530 28532
* 321 28499
spec 28515 28499 28516
* 224 28499
* 223 28502
* 1 28502
= 28537 28538
refl 28536
law 28540
subst 28539 224 321 28521 28541
= 1 28537
spec 3861 28499 28526
subst 28543 28536 28501 28544 28541
subst 28505 28536 28534 28542 28545
subst 28505 28534 28507 28535 28546
subst 28505 28507 25262 28533 28547
* 189 4348
* 189 28549
* 188 4355
* 188 28551
= 28552 231
= 28551 1
* 189 441
* 1 28555
* 188 3941
* 5 28557
= 28558 56
= 28557 1
* 321 194
spec 28515 194 28516
* 224 194
* 223 186
= 28564 3914
refl 28563
law 28566
subst 28565 224 321 28521 28567
= 1 28564
spec 3861 194 28526
subst 28569 28563 28555 28570 28567
subst 28560 28563 28561 28568 28571
subst 28560 28561 28499 28562 28572
refl 28556
law 28574
subst 28559 28555 28499 28573 28575
* 321 441
spec 28515 441 28516
* 224 441
* 223 3941
= 28580 4905
refl 28579
law 28582
subst 28581 224 321 28521 28583
= 1 28580
spec 3861 441 28526
subst 28585 28579 28549 28586 28583
subst 28554 28579 28577 28584 28587
subst 28554 28577 28556 28578 28588
subst 28554 28556 28500 28576 28589
refl 28550
law 28591
subst 28553 28549 28500 28590 28592
spec 28364 4348 28365
subst 28498 28550 28501 28593 28594
subst 28498 28501 25262 28548 28595
refl 28258
law 28597
subst 28497 28256 25262 28596 28598
subst 28262 28263 28192 28495 28599
* 266 4926
+ 28259 28362
= 28601 28602
spec 28488 4348 28489
spec 28603 4350 28604
subst 28255 28258 28192 28600 28605
refl 28252
law 28607
subst 28254 28247 28192 28606 28608
+ 1 28249
= 28250 28610
refl 28248
law 28612
subst 28611 4561 4494 5414 28613
subst 28251 28252 28193 28609 28614
* 28081 1
+ 5111 28362
= 28616 28617
spec 5426 267 5427
spec 28618 4351 28619
subst 28190 28248 28193 28615 28620
subst 28190 28193 28088 28246 28621
refl 28187
law 28623
subst 28189 28182 28088 28622 28624
+ 1 28184
= 28185 28626
refl 28183
law 28628
subst 28627 4482 4362 5825 28629
subst 28186 28187 28089 28625 28630
* 28082 1
+ 5571 28616
= 28632 28633
spec 5837 28078 5838
spec 28634 4351 28635
subst 28084 28183 28089 28631 28636
subst 28084 28089 27615 28181 28637
* 28079 698
* 28082 566
= 28640 28632
refl 28639
law 28642
subst 28641 698 4351 5954 28643
= 25344 5958
= 25220 1
+ 267 5961
+ 266 5963
= 28648 1
+ 267 617
+ 610 28650
+ 266 822
+ 819 28652
= 28653 5970
+ 266 1
+ 1 266
= 28655 28656
spec 15 267 310
spec 28657 617 28658
refl 28651
law 28660
subst 28654 28650 28078 28659 28661
+ 266 5970
+ 819 28655
= 28663 28664
+ 376 8
+ 5 5972
= 28666 28667
all 28668
spec 34 267 310
spec 28669 610 28670
spec 28665 617 28671
subst 28649 28651 28079 28662 28672
+ 267 690
+ 266 460
= 28675 28655
refl 28674
law 28677
subst 28676 690 5961 6047 28678
= 25220 6051
= 25219 1
+ 0 267
spec 3 267 310
= 25219 28656
refl 25329
law 28685
subst 28684 517 0 5945 28686
subst 28681 28682 267 28683 28687
refl 25330
law 28689
subst 28680 25329 267 28688 28690
subst 28646 28674 28647 28679 28691
subst 28646 28647 28079 28673 28692
refl 25331
law 28694
subst 28645 25330 28079 28693 28695
subst 28077 28639 28080 28644 28696
subst 28077 28080 27615 28638 28697
refl 25335
law 28699
subst 28076 25331 27615 28698 28700
subst 27612 28038 27616 28074 28701
subst 27612 27616 25378 28037 28702
refl 27609
law 28704
subst 27611 25335 25378 28703 28705
+ 1 25346
= 25347 28707
= 25343 1
+ 25272 25272
+ 604 28710
+ 604 28711
+ 25270 28712
+ 25270 28713
+ 594 28714
+ 594 28715
+ 590 28716
+ 590 28717
+ 582 28718
+ 582 28719
+ 25267 25351
+ 25267 28721
+ 25264 28722
+ 25264 28723
+ 28720 28724
+ 25390 25390
+ 782 28726
+ 782 28727
+ 25389 28728
+ 25389 28729
+ 770 28730
+ 770 28731
+ 767 28732
+ 767 28733
+ 763 28734
+ 763 28735
+ 25386 25393
+ 25386 28737
+ 25383 28738
+ 25383 28739
+ 28736 28740
= 28741 1
+ 28719 28724
+ 582 28743
+ 28735 28740
+ 763 28745
= 28746 843
= 28745 1
+ 28718 28724
+ 582 28749
+ 28734 28740
+ 763 28751
= 28752 843
= 28751 1
+ 28717 28724
+ 590 28755
+ 28733 28740
+ 767 28757
= 28758 922
= 28757 1
+ 28716 28724
+ 590 28761
+ 28732 28740
+ 767 28763
= 28764 922
= 28763 1
+ 28715 28724
+ 594 28767
+ 28731 28740
+ 770 28769
= 28770 1052
= 28769 1
+ 28714 28724
+ 594 28773
+ 28730 28740
+ 770 28775
= 28776 1052
= 28775 1
+ 25267 25356
+ 25267 28779
+ 25264 28780
+ 25264 28781
+ 25270 28782
+ 25386 25398
+ 25386 28784
+ 25383 28785
+ 25383 28786
+ 25389 28787
= 28788 1
+ 25270 28781
+ 25264 28790
+ 25389 28786
+ 25383 28792
= 28793 25786
= 28792 1
+ 25270 28780
+ 25264 28796
+ 25389 28785
+ 25383 28798
= 28799 25786
= 28798 1
+ 25270 28779
+ 25267 28802
+ 25389 28784
+ 25386 28804
= 28805 25991
+ 25389 25991
+ 25386 26195
= 28807 28808
spec 26205 25267 26206
spec 28809 25356 28810
refl 28803
law 28812
subst 28806 28802 25358 28811 28813
spec 28809 28779 28810
subst 28801 28803 25359 28814 28815
refl 28797
law 28817
subst 28800 28796 25359 28816 28818
+ 25389 25786
+ 25383 26195
= 28820 28821
spec 26205 25264 26206
spec 28822 28780 28823
subst 28795 28797 25360 28819 28824
refl 28791
law 28826
subst 28794 28790 25360 28825 28827
spec 28822 28781 28823
subst 28789 28791 25361 28828 28829
+ 28713 28724
+ 25270 28831
+ 28729 28740
+ 25389 28833
= 28834 26195
= 28833 1
+ 25267 25355
+ 25267 28837
+ 25264 28838
+ 25264 28839
+ 25270 28840
+ 25386 25397
+ 25386 28842
+ 25383 28843
+ 25383 28844
+ 25389 28845
= 28846 1
+ 25270 28839
+ 25264 28848
+ 25389 28844
+ 25383 28850
= 28851 25786
= 28850 1
+ 25270 28838
+ 25264 28854
+ 25389 28843
+ 25383 28856
= 28857 25786
= 28856 1
+ 25270 28837
+ 25267 28860
+ 25389 28842
+ 25386 28862
= 28863 25991
spec 28809 25355 28810
refl 28861
law 28866
subst 28864 28860 28779 28865 28867
spec 28809 28837 28810
subst 28859 28861 28780 28868 28869
refl 28855
law 28871
subst 28858 28854 28780 28870 28872
spec 28822 28838 28823
subst 28853 28855 28781 28873 28874
refl 28849
law 28876
subst 28852 28848 28781 28875 28877
spec 28822 28839 28823
subst 28847 28849 28782 28878 28879
+ 28712 28724
+ 25270 28881
+ 28728 28740
+ 25389 28883
= 28884 26195
= 28883 1
+ 25267 25354
+ 25267 28887
+ 25264 28888
+ 25264 28889
+ 604 28890
+ 25386 25396
+ 25386 28892
+ 25383 28893
+ 25383 28894
+ 782 28895
= 28896 1
+ 604 28889
+ 25264 28898
+ 782 28894
+ 25383 28900
= 28901 25786
= 28900 1
+ 604 28888
+ 25264 28904
+ 782 28893
+ 25383 28906
= 28907 25786
= 28906 1
+ 604 28887
+ 25267 28910
+ 782 28892
+ 25386 28912
= 28913 25991
+ 782 25991
+ 25386 1878
= 28915 28916
spec 1887 25267 1888
spec 28917 25354 28918
refl 28911
law 28920
subst 28914 28910 28837 28919 28921
spec 28917 28887 28918
subst 28909 28911 28838 28922 28923
refl 28905
law 28925
subst 28908 28904 28838 28924 28926
+ 782 25786
+ 25383 1878
= 28928 28929
spec 1887 25264 1888
spec 28930 28888 28931
subst 28903 28905 28839 28927 28932
refl 28899
law 28934
subst 28902 28898 28839 28933 28935
spec 28930 28889 28931
subst 28897 28899 28840 28936 28937
+ 28711 28724
+ 604 28939
+ 28727 28740
+ 782 28941
= 28942 1878
= 28941 1
+ 25267 25353
+ 25267 28945
+ 25264 28946
+ 25264 28947
+ 604 28948
+ 25386 25395
+ 25386 28950
+ 25383 28951
+ 25383 28952
+ 782 28953
= 28954 1
+ 604 28947
+ 25264 28956
+ 782 28952
+ 25383 28958
= 28959 25786
= 28958 1
+ 604 28946
+ 25264 28962
+ 782 28951
+ 25383 28964
= 28965 25786
= 28964 1
+ 604 28945
+ 25267 28968
+ 782 28950
+ 25386 28970
= 28971 25991
spec 28917 25353 28918
refl 28969
law 28974
subst 28972 28968 28887 28973 28975
spec 28917 28945 28918
subst 28967 28969 28888 28976 28977
refl 28963
law 28979
subst 28966 28962 28888 28978 28980
spec 28930 28946 28931
subst 28961 28963 28889 28981 28982
refl 28957
law 28984
subst 28960 28956 28889 28983 28985
spec 28930 28947 28931
subst 28955 28957 28890 28986 28987
+ 28710 28724
+ 604 28989
+ 28726 28740
+ 782 28991
= 28992 1878
= 28991 1
+ 25267 25352
+ 25267 28995
+ 25264 28996
+ 25264 28997
+ 25272 28998
+ 25386 25394
+ 25386 29000
+ 25383 29001
+ 25383 29002
+ 25390 29003
= 29004 1
+ 25272 28997
+ 25264 29006
+ 25390 29002
+ 25383 29008
= 29009 25786
= 29008 1
+ 25272 28996
+ 25264 29012
+ 25390 29001
+ 25383 29014
= 29015 25786
= 29014 1
+ 25272 28995
+ 25267 29018
+ 25390 29000
+ 25386 29020
= 29021 25991
+ 25390 25991
+ 25386 26632
= 29023 29024
spec 26640 25267 26641
spec 29025 25352 29026
refl 29019
law 29028
subst 29022 29018 28945 29027 29029
spec 29025 28995 29026
subst 29017 29019 28946 29030 29031
refl 29013
law 29033
subst 29016 29012 28946 29032 29034
+ 25390 25786
+ 25383 26632
= 29036 29037
spec 26640 25264 26641
spec 29038 28996 29039
subst 29011 29013 28947 29035 29040
refl 29007
law 29042
subst 29010 29006 28947 29041 29043
spec 29038 28997 29039
subst 29005 29007 28948 29044 29045
+ 25272 28724
+ 25272 29047
+ 25390 28740
+ 25390 29049
= 29050 26632
= 29049 1
+ 25272 28723
+ 25264 29053
+ 25390 28739
+ 25383 29055
= 29056 25786
= 29055 1
+ 25272 28722
+ 25264 29059
+ 25390 28738
+ 25383 29061
= 29062 25786
= 29061 1
+ 25272 28721
+ 25267 29065
+ 25390 28737
+ 25386 29067
= 29068 25991
spec 29025 25351 29026
refl 29066
law 29071
subst 29069 29065 28995 29070 29072
spec 29025 28721 29026
subst 29064 29066 28996 29073 29074
refl 29060
law 29076
subst 29063 29059 28996 29075 29077
spec 29038 28722 29039
subst 29058 29060 28997 29078 29079
refl 29054
law 29081
subst 29057 29053 28997 29080 29082
spec 29038 28723 29039
subst 29052 29054 28998 29083 29084
refl 29048
law 29086
subst 29051 29047 28998 29085 29087
+ 28726 1
+ 25390 26632
= 29089 29090
spec 27438 25272 27439
spec 29091 28724 29092
subst 28994 29048 28999 29088 29093
subst 28994 28999 28948 29046 29094
refl 28990
law 29096
subst 28993 28989 28948 29095 29097
+ 28727 1
+ 782 29089
= 29099 29100
spec 3005 28710 3006
spec 29101 28724 29102
subst 28944 28990 28949 29098 29103
subst 28944 28949 28890 28988 29104
refl 28940
law 29106
subst 28943 28939 28890 29105 29107
+ 28728 1
+ 782 29099
= 29109 29110
spec 3005 28711 3006
spec 29111 28724 29112
subst 28886 28940 28891 29108 29113
subst 28886 28891 28840 28938 29114
refl 28882
law 29116
subst 28885 28881 28840 29115 29117
+ 28729 1
+ 25389 29109
= 29119 29120
spec 27483 28712 27484
spec 29121 28724 29122
subst 28836 28882 28841 29118 29123
subst 28836 28841 28782 28880 29124
refl 28832
law 29126
subst 28835 28831 28782 29125 29127
+ 28730 1
+ 25389 29119
= 29129 29130
spec 27483 28713 27484
spec 29131 28724 29132
subst 28778 28832 28783 29128 29133
subst 28778 28783 25361 28830 29134
refl 28774
law 29136
subst 28777 28773 25361 29135 29137
+ 28731 1
+ 770 29129
= 29139 29140
spec 3105 28714 3106
spec 29141 28724 29142
subst 28772 28774 25362 29138 29143
refl 28768
law 29145
subst 28771 28767 25362 29144 29146
+ 28732 1
+ 770 29139
= 29148 29149
spec 3105 28715 3106
spec 29150 28724 29151
subst 28766 28768 25363 29147 29152
refl 28762
law 29154
subst 28765 28761 25363 29153 29155
+ 28733 1
+ 767 29148
= 29157 29158
spec 3130 28716 3131
spec 29159 28724 29160
subst 28760 28762 25364 29156 29161
refl 28756
law 29163
subst 28759 28755 25364 29162 29164
+ 28734 1
+ 767 29157
= 29166 29167
spec 3130 28717 3131
spec 29168 28724 29169
subst 28754 28756 25365 29165 29170
refl 28750
law 29172
subst 28753 28749 25365 29171 29173
+ 28735 1
+ 763 29166
= 29175 29176
spec 3155 28718 3156
spec 29177 28724 29178
subst 28748 28750 25366 29174 29179
refl 28744
law 29181
subst 28747 28743 25366 29180 29182
+ 28736 1
+ 763 29175
= 29184 29185
spec 3155 28719 3156
spec 29186 28724 29187
subst 28742 28744 25367 29183 29188
+ 28720 25327
+ 28736 25342
= 29191 29184
= 25342 1
+ 25273 616
+ 25267 29194
+ 25264 29195
+ 29196 29196
+ 25391 788
+ 25386 29198
+ 25383 29199
+ 29200 29200
= 29201 1
+ 29195 29196
+ 25264 29203
+ 29199 29200
+ 25383 29205
= 29206 25786
= 29205 1
+ 25264 28721
+ 25267 29209
+ 25386 25786
+ 25383 25991
= 29211 29212
spec 26001 25264 26002
spec 29213 28721 29214
+ 29194 29196
+ 25267 29216
+ 29198 29200
+ 25386 29218
= 29219 25991
= 29218 1
+ 25267 25350
+ 25264 29222
+ 25273 29223
+ 25386 25392
+ 25383 29225
+ 25391 29226
= 29227 1
+ 25273 29222
+ 25264 29229
+ 25391 29225
+ 25383 29231
= 29232 25786
+ 25391 25991
+ 25386 26924
= 29234 29235
spec 26932 25267 26933
spec 29236 25350 29237
refl 29230
law 29239
subst 29233 29229 28721 29238 29240
+ 25391 25786
+ 25383 26924
= 29242 29243
spec 26932 25264 26933
spec 29244 29222 29245
subst 29228 29230 29209 29241 29246
+ 616 29196
+ 25273 29248
+ 788 29200
+ 25391 29250
= 29251 26924
= 29250 1
+ 616 29195
+ 25264 29254
+ 788 29199
+ 25383 29256
= 29257 25786
= 29256 1
+ 616 29194
+ 25267 29260
+ 788 29198
+ 25386 29262
= 29263 25991
+ 788 26924
+ 25391 2722
= 29265 29266
spec 2733 25273 2734
spec 29267 616 29268
refl 29261
law 29270
subst 29264 29260 25350 29269 29271
+ 788 25991
+ 25386 2722
= 29273 29274
spec 2733 25267 2734
spec 29275 29194 29276
subst 29259 29261 29222 29272 29277
refl 29255
law 29279
subst 29258 29254 29222 29278 29280
+ 788 25786
+ 25383 2722
= 29282 29283
spec 2733 25264 2734
spec 29284 29195 29285
subst 29253 29255 29223 29281 29286
refl 29249
law 29288
subst 29252 29248 29223 29287 29289
+ 29198 1
= 29291 29266
spec 27413 616 27414
spec 29292 29196 29293
subst 29221 29249 29224 29290 29294
subst 29221 29224 29209 29247 29295
refl 29217
law 29297
subst 29220 29216 29209 29296 29298
+ 29199 1
+ 25386 29291
= 29300 29301
spec 27508 29194 27509
spec 29302 29196 29303
subst 29208 29217 29210 29299 29304
subst 29208 29210 28723 29215 29305
refl 29204
law 29307
subst 29207 29203 28723 29306 29308
+ 29200 1
+ 25383 29300
= 29310 29311
spec 27533 29195 27534
spec 29312 29196 29313
subst 29202 29204 28724 29309 29314
+ 29196 25326
+ 29200 25341
= 29317 29310
= 25341 1
+ 28499 4961
+ 3873 382
* 29320 29321
+ 28502 4964
+ 17965 4201
* 29323 29324
= 29325 1
+ 25264 25267
+ 29327 29194
+ 25383 25386
+ 29329 1
= 29330 29212
spec 27533 25267 27534
spec 29331 29194 29332
* 28499 29321
* 4961 29321
+ 29334 29335
* 28502 29324
* 4964 29324
+ 29337 29338
= 29339 1
+ 29327 29335
+ 29329 29338
= 29342 29330
= 29338 1
* 4961 3873
+ 29345 6733
* 4964 17965
+ 29347 6736
= 29348 1
+ 25273 6733
+ 25391 6736
= 29351 26924
refl 29350
law 29353
subst 29352 6733 616 6812 29354
= 29348 6816
= 29347 1
* 5 25268
* 99 29358
* 17 25387
* 114 29360
= 29361 1
* 7417 25268
spec 7422 25268 7423
* 122 25268
* 120 25387
* 1 25387
= 29366 29367
refl 29365
law 29369
subst 29368 122 7417 7429 29370
= 1 29366
spec 7436 25268 7437
subst 29372 29365 29359 29373 29370
subst 29362 29365 29363 29371 29374
subst 29362 29363 25273 29364 29375
* 613 3873
* 99 29377
* 785 17965
* 114 29379
= 29380 520
= 29379 1
* 197 28375
* 189 28378
= 29384 1
* 3793 7531
spec 3842 7531 3843
* 3801 7531
* 201 25380
= 29389 28396
refl 29388
law 29391
subst 29390 3801 3793 3851 29392
= 1 29389
spec 3858 7531 3864
subst 29394 29388 29383 29395 29392
subst 29385 29388 29386 29393 29396
subst 29385 29386 29358 29387 29397
* 194 3873
* 197 29399
* 186 17965
* 189 29401
= 29402 224
= 29401 1
* 5 7539
* 186 188
* 17 29406
= 29407 67
spec 3916 189 3917
refl 29405
law 29410
subst 29408 7539 7531 29409 29411
* 3697 189
spec 3909 189 3910
* 255 189
* 367 188
= 29416 4834
refl 29415
law 29418
subst 29417 255 3697 3918 29419
= 1 29416
spec 3925 189 3932
subst 29421 29415 29399 29422 29419
subst 29404 29415 29413 29420 29423
subst 29404 29413 29405 29414 29424
subst 29404 29405 28375 29412 29425
refl 29400
law 29427
subst 29403 29399 28375 29426 29428
spec 3970 3873 3971
subst 29382 29400 29383 29429 29430
subst 29382 29383 29358 29398 29431
refl 29378
law 29433
subst 29381 29377 29358 29432 29434
spec 6809 3873 6810
subst 29357 29378 29359 29435 29436
subst 29357 29359 25273 29376 29437
refl 29346
law 29439
subst 29356 29345 25273 29438 29440
subst 29349 29350 29194 29355 29441
+ 17965 1
* 4964 29443
+ 29347 6807
= 29444 29445
spec 6925 3873 6926
spec 29446 382 29447
subst 29344 29346 29194 29442 29448
refl 29341
law 29450
subst 29343 29335 29194 29449 29451
+ 1 29338
= 29339 29453
= 29337 1
* 28499 3873
* 28499 382
+ 29456 29457
* 28502 17965
* 28502 4201
+ 29459 29460
= 29461 1
+ 25264 29457
+ 25383 29460
= 29464 25786
= 29460 1
* 7531 382
* 1 29467
* 25380 4201
* 5 29469
= 29470 56
= 29469 1
* 189 5460
* 188 5463
= 29474 1
* 189 609
* 99 29476
* 188 818
* 114 29478
= 29479 520
= 29478 1
* 4976 194
* 7529 1
* 197 231
= 29483 29484
spec 3782 189 3783
spec 29485 194 29486
* 342 194
* 7537 186
= 29489 3914
spec 28298 114 28299
refl 29488
law 29492
subst 29490 342 4976 29491 29493
= 1 29489
* 7537 1
* 188 494
= 29496 29497
spec 28308 114 28309
spec 29498 194 29499
subst 29495 29488 29476 29500 29493
subst 29481 29488 29482 29494 29501
subst 29481 29482 25265 29487 29502
refl 29477
law 29504
subst 29480 29476 25265 29503 29505
* 18107 609
spec 28292 609 28293
* 214 609
* 331 818
= 29510 5481
refl 29509
law 29512
subst 29511 214 18107 28300 29513
= 1 29510
spec 28307 609 28310
subst 29515 29509 29473 29516 29513
subst 29475 29509 29507 29514 29517
subst 29475 29507 29477 29508 29518
subst 29475 29477 25266 29506 29519
* 189 6772
* 188 6774
= 29522 231
refl 29521
law 29524
subst 29523 6772 5460 6797 29525
* 25380 1
* 188 256
= 29527 29528
spec 28308 194 28309
spec 29529 382 29530
subst 29472 29521 29473 29526 29531
subst 29472 29473 25266 29520 29532
refl 29468
law 29534
subst 29471 29467 25266 29533 29535
* 28502 1
* 5 29527
= 29537 29538
spec 82 7531 3797
spec 29539 382 29540
subst 29466 29468 25267 29536 29541
refl 29463
law 29543
subst 29465 29457 25267 29542 29544
+ 1 29460
= 29461 29546
= 29459 1
* 7531 3873
* 1 29549
* 25380 17965
* 5 29551
= 29552 56
= 29551 1
* 189 29399
* 188 29401
= 29556 231
refl 29555
law 29558
subst 29557 29399 28375 29426 29559
spec 29529 3873 29530
subst 29554 29555 28382 29560 29561
subst 29554 28382 25263 28410 29562
refl 29550
law 29564
subst 29553 29549 25263 29563 29565
spec 29539 3873 29540
subst 29548 29550 25264 29566 29567
refl 29458
law 29569
subst 29547 29456 25264 29568 29570
subst 29462 29463 29327 29545 29571
* 28502 29443
+ 29459 29537
= 29573 29574
* 17 25789
* 29576 8
* 29576 5
* 29576 1
+ 29578 29579
= 29577 29580
all 29581
spec 71 28499 310
spec 29582 3873 29583
spec 29575 382 29584
subst 29455 29458 29327 29572 29585
refl 29336
law 29587
subst 29454 29334 29327 29586 29588
subst 29340 29341 29328 29452 29589
* 29323 1
+ 29537 6807
= 29591 29592
+ 29576 5
* 29594 1
+ 29579 56
= 29595 29596
all 29597
spec 77 28499 310
spec 29598 4961 29599
spec 29593 29321 29600
subst 29326 29336 29328 29590 29601
subst 29326 29328 29196 29333 29602
* 29320 25319
* 29323 25245
= 29605 29591
= 25245 1
+ 3873 676
+ 17965 554
= 29609 29443
refl 29608
law 29611
subst 29610 676 382 7129 29612
= 25245 7133
= 25205 1
+ 3873 0
add0 3873
law 29617
+ 3873 48
+ 17965 447
= 29620 29443
refl 29619
law 29622
subst 29621 48 0 4090 29623
= 25205 4094
refl 25318
law 29626
subst 29625 230 3873 28398 29627
subst 29615 29619 29616 29624 29628
subst 29615 29616 3873 29618 29629
refl 25319
law 29631
subst 29614 25318 3873 29630 29632
subst 29607 29608 29321 29613 29633
refl 29604
law 29635
subst 29606 25319 29321 29634 29636
* 1 25245
= 25341 29638
= 25247 1
+ 29320 0
add0 29320
law 29642
+ 29320 25324
+ 29323 25246
+ 29323 1
= 29645 29646
= 25246 1
* 0 29321
spec 49 29321 310
= 25246 48
refl 25324
law 29652
subst 29651 25319 29321 29634 29653
subst 29648 29649 0 29650 29654
refl 29644
law 29656
subst 29647 25324 0 29655 29657
+ 1 25246
= 25247 29659
= 25244 1
+ 321 4974
* 194 29662
+ 4706 4976
* 186 29664
= 29665 1
* 194 321
+ 29667 7188
* 186 4706
+ 29669 7191
= 29670 1
+ 28499 7188
+ 28502 7191
+ 28502 1
= 29673 29674
refl 29672
law 29676
subst 29675 7188 4961 7218 29677
= 29670 7222
= 29669 1
* 1 7539
* 5 29406
= 29682 56
refl 29681
law 29684
subst 29683 7539 7531 29409 29685
* 441 189
spec 3944 189 3945
* 260 189
* 259 188
= 29690 4834
refl 29689
law 29692
subst 29691 260 441 3951 29693
= 1 29690
spec 3958 189 3959
subst 29695 29689 29667 29696 29693
subst 29680 29689 29687 29694 29697
subst 29680 29687 29681 29688 29698
subst 29680 29681 28499 29686 29699
refl 29668
law 29701
subst 29679 29667 28499 29700 29702
subst 29671 29672 29320 29678 29703
+ 4706 1
* 186 29705
+ 29669 256
= 29706 29707
spec 7257 321 7258
spec 29708 4974 29709
subst 29666 29668 29320 29704 29710
= 25244 256
= 25243 1
+ 321 672
+ 4706 550
= 29715 29705
refl 29714
law 29717
subst 29716 672 4974 7286 29718
= 25243 7290
= 25202 1
+ 0 321
spec 3 321 310
+ 0 224
+ 0 223
= 29725 2
refl 29724
law 29727
subst 29726 224 321 28521 29728
+ 1 223
= 25202 29730
refl 25315
law 29732
subst 29731 447 0 4134 29733
subst 29721 29724 29722 29729 29734
subst 29721 29722 321 29723 29735
refl 25316
law 29737
subst 29720 25315 321 29736 29738
subst 29713 29714 29662 29719 29739
refl 25323
law 29741
subst 29712 25316 29662 29740 29742
subst 29661 29663 29320 29711 29743
refl 25325
law 29745
subst 29660 25323 29320 29744 29746
subst 29640 29644 29641 29658 29747
subst 29640 29641 29320 29643 29748
refl 25326
law 29750
subst 29639 25325 29320 29749 29751
subst 29319 29604 29322 29637 29752
subst 29319 29322 29196 29603 29753
refl 29316
law 29755
subst 29318 25326 29196 29754 29756
+ 1 25341
= 25342 29758
= 25340 1
+ 28375 5460
* 29761 29662
+ 28378 5463
* 29763 29664
= 29764 1
+ 25264 25273
+ 25267 616
+ 29766 29767
+ 25383 25391
+ 25386 788
+ 29769 29770
= 29771 1
+ 25273 29767
+ 25264 29773
+ 25391 29770
+ 25383 29775
= 29776 25786
spec 29236 616 29237
refl 29774
law 29779
subst 29777 29773 29195 29778 29780
+ 29769 1
= 29782 29243
spec 27533 25273 27534
spec 29783 29767 29784
subst 29772 29774 29196 29781 29785
* 28375 29662
* 5460 29662
+ 29787 29788
* 28378 29664
* 5463 29664
+ 29790 29791
= 29792 1
+ 29766 29788
+ 29769 29791
= 29795 29782
= 29791 1
* 5460 321
+ 29798 7356
* 5463 4706
+ 29800 7359
= 29801 1
+ 25267 7356
+ 25386 7359
= 29804 25991
refl 29803
law 29806
subst 29805 7356 616 7405 29807
= 29801 7409
= 29800 1
* 1 25265
* 99 29811
* 5 25384
* 114 29813
= 29814 1
* 408 25265
spec 6827 25265 6828
* 6830 25265
* 3764 25384
* 1 25384
= 29819 29820
refl 29818
law 29822
subst 29821 6830 408 6837 29823
= 1 29819
spec 6844 25265 6845
subst 29825 29818 29812 29826 29823
subst 29815 29818 29816 29824 29827
subst 29815 29816 25267 29817 29828
* 609 321
* 99 29830
* 818 4706
* 114 29832
= 29833 520
= 29832 1
* 114 28499
* 197 28502
= 29837 1
* 419 7531
spec 3796 7531 3798
* 520 7531
* 3801 25380
= 29842 28396
refl 29841
law 29844
subst 29843 520 419 3805 29845
= 1 29842
spec 3812 7531 3813
subst 29847 29841 29836 29848 29845
subst 29838 29841 29839 29846 29849
subst 29838 29839 29811 29840 29850
* 114 29667
* 197 29669
= 29853 494
refl 29852
law 29855
subst 29854 29667 28499 29700 29856
spec 4278 321 4279
subst 29835 29852 29836 29857 29858
subst 29835 29836 29811 29851 29859
refl 29831
law 29861
subst 29834 29830 29811 29860 29862
spec 7402 321 7403
subst 29810 29831 29812 29863 29864
subst 29810 29812 25267 29829 29865
refl 29799
law 29867
subst 29809 29798 25267 29866 29868
subst 29802 29803 29767 29808 29869
* 5463 29705
+ 29800 7400
= 29871 29872
spec 7492 321 7493
spec 29873 4974 29874
subst 29797 29799 29767 29870 29875
refl 29794
law 29877
subst 29796 29788 29767 29876 29878
+ 1 29791
= 29792 29880
= 29790 1
* 28375 321
* 28375 4974
+ 29883 29884
* 28378 4706
* 28378 4976
+ 29886 29887
= 29888 1
+ 25264 29884
+ 25383 29887
= 29891 25786
= 29887 1
* 7531 4974
* 5 29894
* 25380 4976
* 17 29896
= 29897 67
= 29896 1
* 189 4961
* 188 4964
= 29901 1
* 189 613
* 99 29903
* 188 785
* 114 29905
= 29906 520
= 29905 1
* 4203 194
* 246 1
* 189 231
= 29910 29911
spec 3862 189 3863
spec 29912 194 29913
* 4210 194
* 190 186
= 29916 3914
spec 28298 197 28299
refl 29915
law 29919
subst 29917 4210 4203 29918 29920
= 1 29916
* 190 1
* 188 224
= 29923 29924
spec 28308 197 28309
spec 29925 194 29926
subst 29922 29915 29903 29927 29920
subst 29908 29915 29909 29921 29928
subst 29908 29909 25268 29914 29929
refl 29904
law 29931
subst 29907 29903 25268 29930 29932
* 18107 613
spec 28292 613 28293
* 214 613
* 331 785
= 29937 4984
refl 29936
law 29939
subst 29938 214 18107 28300 29940
= 1 29937
spec 28307 613 28310
subst 29942 29936 29900 29943 29940
subst 29902 29936 29934 29941 29944
subst 29902 29934 29904 29935 29945
subst 29902 29904 25269 29933 29946
* 189 7188
* 188 7191
= 29949 231
refl 29948
law 29951
subst 29950 7188 4961 7218 29952
spec 29529 4974 29530
subst 29899 29948 29900 29953 29954
subst 29899 29900 25269 29947 29955
refl 29895
law 29957
subst 29898 29894 25269 29956 29958
* 28378 1
* 17 29527
= 29960 29961
spec 3760 7531 3761
spec 29962 4974 29963
subst 29893 29895 25273 29959 29964
refl 29890
law 29966
subst 29892 29884 25273 29965 29967
+ 1 29887
= 29888 29969
= 29886 1
* 5 25261
* 17 25410
= 29973 1
* 61 25260
spec 4054 25260 4055
* 56 25260
* 66 25381
* 1 25381
= 29978 29979
refl 29977
law 29981
subst 29980 56 61 4062 29982
= 1 29978
spec 81 25260 4067
subst 29984 29977 29972 29985 29982
subst 29974 29977 29975 29983 29986
subst 29974 29975 25264 29976 29987
* 7531 321
* 5 29989
* 25380 4706
* 17 29991
= 29992 67
= 29991 1
* 189 29667
* 188 29669
= 29996 231
refl 29995
law 29998
subst 29997 29667 28499 29700 29999
spec 29529 321 29530
subst 29994 29995 28506 30000 30001
subst 29994 28506 25261 28530 30002
refl 29990
law 30004
subst 29993 29989 25261 30003 30005
spec 29962 321 29963
subst 29971 29990 29972 30006 30007
subst 29971 29972 25264 29988 30008
refl 29885
law 30010
subst 29970 29883 25264 30009 30011
subst 29889 29890 29766 29968 30012
* 28378 29705
+ 29886 29960
= 30014 30015
* 99 25789
* 30017 8
* 30017 5
* 30017 1
+ 30019 30020
= 30018 30021
all 30022
spec 71 28375 310
spec 30023 321 30024
spec 30016 4974 30025
subst 29882 29885 29766 30013 30026
refl 29789
law 30028
subst 29881 29787 29766 30027 30029
subst 29793 29794 29768 29879 30030
* 29763 1
+ 29960 7400
= 30032 30033
+ 30017 5
* 30035 1
+ 30020 56
= 30036 30037
all 30038
spec 77 28375 310
spec 30039 5460 30040
spec 30034 29662 30041
subst 29765 29789 29768 30031 30042
subst 29765 29768 29196 29786 30043
* 29761 25316
* 29763 25243
= 30046 30032
refl 30045
law 30048
subst 30047 25316 29662 29740 30049
* 1 25243
= 25340 30051
= 25251 1
+ 0 29761
spec 3 29761 310
+ 0 25320
+ 0 25250
= 30057 2
= 25250 1
* 194 29321
* 186 29324
= 30061 1
+ 29399 6772
+ 29401 6774
= 30064 1
+ 28375 6772
+ 28378 6774
+ 28378 1
= 30067 30068
refl 30066
law 30070
subst 30069 6772 5460 6797 30071
= 30064 7679
refl 30063
law 30074
subst 30073 29399 28375 29426 30075
subst 30065 30066 29761 30072 30076
* 186 29443
+ 29401 256
= 30078 30079
spec 7257 3873 7258
spec 30080 382 30081
subst 30062 30063 29761 30077 30082
= 25250 256
refl 25320
law 30085
subst 30084 25319 29321 29634 30086
subst 30059 30060 29761 30083 30087
refl 30056
law 30089
subst 30058 25320 29761 30088 30090
+ 1 25250
= 25251 30092
= 25249 1
* 0 29662
spec 49 29662 310
= 25249 48
refl 25317
law 30098
subst 30097 25316 29662 29740 30099
subst 30094 30095 0 30096 30100
refl 25321
law 30102
subst 30093 25317 0 30101 30103
subst 30053 30056 30054 30091 30104
subst 30053 30054 29761 30055 30105
refl 25322
law 30107
subst 30052 25321 29761 30106 30108
subst 29760 30045 29762 30050 30109
subst 29760 29762 29196 30044 30110
refl 25327
law 30112
subst 29759 25322 29196 30111 30113
subst 29193 29316 29197 29757 30114
subst 29193 29197 28724 29315 30115
refl 29190
law 30117
subst 29192 25327 28724 30116 30118
+ 1 25342
= 25343 30120
= 25339 1
+ 604 25272
+ 25270 30123
+ 594 30124
+ 590 30125
+ 582 30126
+ 30127 30127
+ 782 25390
+ 25389 30129
+ 770 30130
+ 767 30131
+ 763 30132
+ 30133 30133
= 30134 1
+ 30126 30127
+ 582 30136
+ 30132 30133
+ 763 30138
= 30139 843
= 30138 1
+ 582 28717
+ 590 30142
spec 7753 28717 7754
+ 30125 30127
+ 590 30145
+ 30131 30133
+ 767 30147
= 30148 922
= 30147 1
+ 590 28715
+ 582 30151
+ 594 30152
+ 767 28731
+ 763 30154
+ 770 30155
= 30156 1
+ 594 30151
+ 582 30158
+ 770 30154
+ 763 30160
= 30161 843
spec 7776 28715 7777
refl 30159
law 30164
subst 30162 30158 28717 30163 30165
spec 7784 30151 7785
subst 30157 30159 30142 30166 30167
+ 30124 30127
+ 594 30169
+ 30130 30133
+ 770 30171
= 30172 1052
= 30171 1
+ 594 28713
+ 590 30175
+ 582 30176
+ 25270 30177
+ 770 28729
+ 767 30179
+ 763 30180
+ 25389 30181
= 30182 1
+ 25270 30176
+ 582 30184
+ 25389 30180
+ 763 30186
= 30187 843
= 30186 1
+ 25270 30175
+ 590 30190
+ 25389 30179
+ 767 30192
= 30193 922
+ 25389 1052
+ 770 26195
= 30195 30196
spec 26205 594 26206
spec 30197 28713 30198
refl 30191
law 30200
subst 30194 30190 28715 30199 30201
+ 25389 922
+ 767 26195
= 30203 30204
spec 26205 590 26206
spec 30205 30175 30206
subst 30189 30191 30151 30202 30207
refl 30185
law 30209
subst 30188 30184 30151 30208 30210
+ 25389 843
+ 763 26195
= 30212 30213
spec 26205 582 26206
spec 30214 30176 30215
subst 30183 30185 30152 30211 30216
+ 30123 30127
+ 25270 30218
+ 30129 30133
+ 25389 30220
= 30221 26195
= 30220 1
+ 25270 28711
+ 594 30224
+ 590 30225
+ 582 30226
+ 604 30227
+ 25389 28727
+ 770 30229
+ 767 30230
+ 763 30231
+ 782 30232
= 30233 1
+ 604 30226
+ 582 30235
+ 782 30231
+ 763 30237
= 30238 843
= 30237 1
+ 604 30225
+ 590 30241
+ 782 30230
+ 767 30243
= 30244 922
= 30243 1
+ 604 30224
+ 594 30247
+ 782 30229
+ 770 30249
= 30250 1052
+ 782 26195
+ 25389 1878
= 30252 30253
spec 1887 25270 1888
spec 30254 28711 30255
refl 30248
law 30257
subst 30251 30247 28713 30256 30258
spec 7881 30224 7882
subst 30246 30248 30175 30259 30260
refl 30242
law 30262
subst 30245 30241 30175 30261 30263
spec 7890 30225 7891
subst 30240 30242 30176 30264 30265
refl 30236
law 30267
subst 30239 30235 30176 30266 30268
spec 7899 30226 7900
subst 30234 30236 30177 30269 30270
+ 25272 30127
+ 604 30272
+ 25390 30133
+ 782 30274
= 30275 1878
= 30274 1
+ 25272 30126
+ 582 30278
+ 25390 30132
+ 763 30280
= 30281 843
= 30280 1
+ 25272 30125
+ 590 30284
+ 25390 30131
+ 767 30286
= 30287 922
= 30286 1
+ 25272 30124
+ 594 30290
+ 25390 30130
+ 770 30292
= 30293 1052
= 30292 1
+ 25272 30123
+ 25270 30296
+ 25390 30129
+ 25389 30298
= 30299 26195
+ 25390 1878
+ 782 26632
= 30301 30302
spec 26640 604 26641
spec 30303 25272 30304
refl 30297
law 30306
subst 30300 30296 28711 30305 30307
+ 25390 26195
+ 25389 26632
= 30309 30310
spec 26640 25270 26641
spec 30311 30123 30312
subst 30295 30297 30224 30308 30313
refl 30291
law 30315
subst 30294 30290 30224 30314 30316
+ 25390 1052
+ 770 26632
= 30318 30319
spec 26640 594 26641
spec 30320 30124 30321
subst 30289 30291 30225 30317 30322
refl 30285
law 30324
subst 30288 30284 30225 30323 30325
+ 25390 922
+ 767 26632
= 30327 30328
spec 26640 590 26641
spec 30329 30125 30330
subst 30283 30285 30226 30326 30331
refl 30279
law 30333
subst 30282 30278 30226 30332 30334
+ 25390 843
+ 763 26632
= 30336 30337
spec 26640 582 26641
spec 30338 30126 30339
subst 30277 30279 30227 30335 30340
refl 30273
law 30342
subst 30276 30272 30227 30341 30343
+ 30129 1
= 30345 30302
spec 3005 25272 3006
spec 30346 30127 30347
subst 30223 30273 30228 30344 30348
subst 30223 30228 30177 30271 30349
refl 30219
law 30351
subst 30222 30218 30177 30350 30352
+ 30130 1
+ 25389 30345
= 30354 30355
spec 27483 30123 27484
spec 30356 30127 30357
subst 30174 30219 30178 30353 30358
subst 30174 30178 30152 30217 30359
refl 30170
law 30361
subst 30173 30169 30152 30360 30362
+ 30131 1
+ 770 30354
= 30364 30365
spec 3105 30124 3106
spec 30366 30127 30367
subst 30150 30170 30153 30363 30368
subst 30150 30153 30142 30168 30369
refl 30146
law 30371
subst 30149 30145 30142 30370 30372
+ 30132 1
+ 767 30364
= 30374 30375
spec 3130 30125 3131
spec 30376 30127 30377
subst 30141 30146 30143 30373 30378
subst 30141 30143 28719 30144 30379
refl 30137
law 30381
subst 30140 30136 28719 30380 30382
+ 30133 1
+ 763 30374
= 30384 30385
spec 3155 30126 3156
spec 30386 30127 30387
subst 30135 30137 28720 30383 30388
+ 30127 25313
+ 30133 25338
= 30391 30384
= 25338 1
+ 8029 18107
+ 4640 30394
* 8701 30395
+ 8037 6962
+ 8036 30397
* 8703 30398
= 30399 1
+ 594 25270
+ 582 30401
+ 590 30123
+ 30402 30403
+ 770 25389
+ 763 30405
+ 767 30129
+ 30406 30407
= 30408 1
+ 30401 30403
+ 582 30410
+ 30405 30407
+ 763 30412
= 30413 843
= 30412 1
+ 590 30124
+ 594 30416
spec 7776 30124 7777
+ 25270 30403
+ 594 30419
+ 25389 30407
+ 770 30421
= 30422 1052
spec 30205 30123 30206
refl 30420
law 30425
subst 30423 30419 30416 30424 30426
+ 30405 1
= 30428 30196
spec 3105 25270 3106
spec 30429 30403 30430
subst 30415 30420 30417 30427 30431
subst 30415 30417 30126 30418 30432
refl 30411
law 30434
subst 30414 30410 30126 30433 30435
+ 30406 1
+ 763 30428
= 30437 30438
spec 3155 30401 3156
spec 30439 30403 30440
subst 30409 30411 30127 30436 30441
* 8025 30395
* 8026 30395
+ 30443 30444
* 8032 30398
* 8033 30398
+ 30446 30447
= 30448 1
+ 30402 30444
+ 30406 30447
= 30451 30437
= 30447 1
* 8026 30394
+ 8245 30454
* 8033 30397
+ 8248 30456
= 30457 1
+ 590 30454
+ 767 30456
= 30460 922
= 30456 1
* 8026 18107
+ 8246 30463
* 8033 6962
+ 8249 30465
= 30466 1
+ 604 30463
+ 782 30465
= 30469 1878
= 30465 1
* 609 18107
* 5 30472
* 818 6962
* 17 30474
= 30475 67
= 30474 1
* 99 7531
* 114 30478
* 114 25380
* 197 30480
= 30481 1
* 382 7531
spec 5476 7531 5477
* 233 7531
* 198 25380
= 30486 28396
refl 30485
law 30488
subst 30487 233 382 5483 30489
= 1 30486
spec 5490 7531 5491
subst 30491 30485 30479 30492 30489
subst 30482 30485 30483 30490 30493
subst 30482 30483 25266 30484 30494
* 194 18107
* 114 30496
* 186 6962
* 197 30498
= 30499 494
= 30498 1
* 99 7539
* 114 29406
= 30503 520
refl 30502
law 30505
subst 30504 7539 7531 29409 30506
* 5023 189
spec 5083 189 5084
* 332 189
* 208 188
= 30511 4834
refl 30510
law 30513
subst 30512 332 5023 5076 30514
= 1 30511
spec 5095 189 5096
subst 30516 30510 30496 30517 30514
subst 30501 30510 30508 30515 30518
subst 30501 30508 30502 30509 30519
subst 30501 30502 30478 30507 30520
refl 30497
law 30522
subst 30500 30496 30478 30521 30523
spec 4278 18107 4279
subst 30477 30497 30479 30524 30525
subst 30477 30479 25266 30495 30526
refl 30473
law 30528
subst 30476 30472 25266 30527 30529
spec 8319 18107 8320
subst 30471 30473 25272 30530 30531
refl 30468
law 30533
subst 30470 30463 25272 30532 30534
+ 1 30465
= 30466 30536
refl 30464
law 30538
subst 30537 8246 604 8322 30539
subst 30467 30468 30123 30535 30540
spec 20235 18107 20236
subst 30462 30464 30123 30541 30542
refl 30459
law 30544
subst 30461 30454 30123 30543 30545
+ 1 30456
= 30457 30547
refl 30455
law 30549
subst 30548 8245 590 8407 30550
subst 30458 30459 30403 30546 30551
spec 8414 30394 8423
subst 30453 30455 30403 30552 30553
refl 30450
law 30555
subst 30452 30444 30403 30554 30556
+ 1 30447
= 30448 30558
= 30446 1
* 8025 30394
+ 8449 30561
* 8032 30397
+ 8452 30563
= 30564 1
+ 582 30561
+ 763 30563
= 30567 843
= 30563 1
* 8025 18107
+ 8450 30570
* 8032 6962
+ 8453 30572
= 30573 1
+ 594 30570
+ 770 30572
= 30576 1052
= 30572 1
* 613 18107
* 1 30579
* 785 6962
* 5 30581
= 30582 56
= 30581 1
* 197 30478
* 189 30480
= 30586 1
* 4974 7531
spec 4979 7531 4980
* 226 7531
* 342 25380
= 30591 28396
refl 30590
law 30593
subst 30592 226 4974 4986 30594
= 1 30591
spec 4993 7531 4994
subst 30596 30590 30585 30597 30594
subst 30587 30590 30588 30595 30598
subst 30587 30588 25269 30589 30599
* 197 30496
* 189 30498
= 30602 224
refl 30601
law 30604
subst 30603 30496 30478 30521 30605
spec 3970 18107 3971
subst 30584 30601 30585 30606 30607
subst 30584 30585 25269 30600 30608
refl 30580
law 30610
subst 30583 30579 25269 30609 30611
spec 8480 18107 8481
subst 30578 30580 25270 30612 30613
refl 30575
law 30615
subst 30577 30570 25270 30614 30616
+ 1 30572
= 30573 30618
refl 30571
law 30620
subst 30619 8450 594 8483 30621
subst 30574 30575 30401 30617 30622
spec 20321 18107 20322
subst 30569 30571 30401 30623 30624
refl 30566
law 30626
subst 30568 30561 30401 30625 30627
+ 1 30563
= 30564 30629
refl 30562
law 30631
subst 30630 8449 582 8548 30632
subst 30565 30566 30402 30628 30633
spec 8555 30394 8564
subst 30560 30562 30402 30634 30635
refl 30445
law 30637
subst 30559 30443 30402 30636 30638
subst 30449 30450 30404 30557 30639
spec 20342 30395 20343
subst 30400 30445 30404 30640 30641
subst 30400 30404 30127 30442 30642
* 8701 25309
* 8703 25240
= 30645 20340
= 25240 1
+ 18107 8030
+ 6962 8038
= 30649 1
+ 18107 8029
+ 4640 30651
+ 6962 8037
+ 8036 30653
= 30654 8226
+ 6962 1
+ 1 6962
= 30656 30657
spec 15 18107 310
spec 30658 8029 30659
refl 30652
law 30661
subst 30655 30651 30394 30660 30662
+ 6962 8226
+ 8036 30656
= 30664 30665
+ 613 8
+ 613 1
+ 5 30668
= 30667 30669
all 30670
spec 34 18107 310
spec 30671 4640 30672
spec 30666 8029 30673
subst 30650 30652 30395 30663 30674
+ 18107 661
+ 6962 423
= 30677 30656
refl 30676
law 30679
subst 30678 661 8030 8677 30680
= 25240 8681
= 25239 1
+ 18107 0
add0 18107
law 30685
+ 18107 517
+ 6962 517
= 30688 30656
refl 30687
law 30690
subst 30689 517 0 5945 30691
= 25239 8836
refl 25308
law 30694
subst 30693 214 18107 28300 30695
subst 30683 30687 30684 30692 30696
subst 30683 30684 18107 30686 30697
refl 25309
law 30699
subst 30682 25308 18107 30698 30700
subst 30647 30676 30648 30681 30701
subst 30647 30648 30395 30675 30702
refl 30644
law 30704
subst 30646 25309 30395 30703 30705
* 1 25240
= 25338 30707
= 25237 1
= 25237 8824
= 25236 1
+ 0 553
= 4314 2
refl 30712
law 30714
subst 30713 553 0 28056 30715
+ 1 655
= 25236 30717
refl 25310
law 30719
subst 30718 654 0 4167 30720
subst 30711 30712 4154 30716 30721
subst 30711 4154 0 4156 30722
refl 25311
law 30724
subst 30710 25310 0 30723 30725
subst 30709 20415 20413 20420 30726
subst 30709 20413 8701 20414 30727
refl 25313
law 30729
subst 30708 25311 8701 30728 30730
subst 30393 30644 30396 30706 30731
subst 30393 30396 30127 30643 30732
refl 30390
law 30734
subst 30392 25313 30127 30733 30735
+ 1 25338
= 25339 30737
= 25337 1
* 30395 8701
* 30398 8703
= 30741 1
+ 20448 30125
spec 20452 30125 20453
* 30394 8701
+ 20455 30745
* 30397 8703
+ 20458 30747
= 30748 1
+ 20448 30745
+ 20450 30747
= 30751 20451
= 30747 1
+ 25270 25272
+ 20466 30754
+ 25389 25390
+ 20469 30756
= 30757 1
+ 604 30754
+ 594 30759
+ 782 30756
+ 770 30761
= 30762 1052
spec 30254 25272 30255
refl 30760
law 30765
subst 30763 30759 30124 30764 30766
spec 20483 30754 20484
subst 30758 30760 30125 30767 30768
* 18107 8701
+ 20487 30770
* 6962 8703
+ 20490 30772
= 30773 1
+ 20466 30770
+ 20469 30772
= 30776 20482
= 30772 1
* 18107 8025
* 18107 8026
+ 30779 30780
* 6962 8032
* 6962 8033
+ 30782 30783
= 30784 1
+ 25270 30780
+ 25389 30783
= 30787 26195
= 30783 1
* 5 25265
* 99 30790
* 17 25384
* 114 30792
= 30793 1
* 7417 25265
spec 7422 25265 7423
* 122 25265
* 120 25384
= 30798 29820
refl 30797
law 30800
subst 30799 122 7417 7429 30801
= 1 30798
spec 7436 25265 7437
subst 30803 30797 30791 30804 30801
subst 30794 30797 30795 30802 30805
subst 30794 30795 25272 30796 30806
* 189 8026
* 99 30808
* 188 8033
* 114 30810
= 30811 520
= 30810 1
* 5 29476
* 17 29478
= 30815 67
refl 30814
law 30817
subst 30816 29476 25265 29503 30818
* 3873 609
spec 28391 609 28392
* 230 609
* 215 818
= 30823 5481
refl 30822
law 30825
subst 30824 230 3873 28398 30826
= 1 30823
spec 28405 609 28406
subst 30828 30822 30808 30829 30826
subst 30813 30822 30820 30827 30830
subst 30813 30820 30814 30821 30831
subst 30813 30814 30790 30819 30832
refl 30809
law 30834
subst 30812 30808 30790 30833 30835
spec 28292 8026 28293
subst 30789 30809 30791 30836 30837
subst 30789 30791 25272 30807 30838
refl 30786
law 30840
subst 30788 30780 25272 30839 30841
+ 1 30783
= 30784 30843
= 30782 1
* 1 25268
* 99 30846
* 5 25387
* 114 30848
= 30849 1
* 408 25268
spec 6827 25268 6828
* 6830 25268
* 3764 25387
= 30854 29367
refl 30853
law 30856
subst 30855 6830 408 6837 30857
= 1 30854
spec 6844 25268 6845
subst 30859 30853 30847 30860 30857
subst 30850 30853 30851 30858 30861
subst 30850 30851 25270 30852 30862
* 189 8025
* 99 30864
* 188 8032
* 114 30866
= 30867 520
= 30866 1
* 1 29903
* 5 29905
= 30871 56
refl 30870
law 30873
subst 30872 29903 25268 29930 30874
* 321 613
spec 28515 613 28516
* 224 613
* 223 785
= 30879 4984
refl 30878
law 30881
subst 30880 224 321 28521 30882
= 1 30879
spec 3861 613 28526
subst 30884 30878 30864 30885 30882
subst 30869 30878 30876 30883 30886
subst 30869 30876 30870 30877 30887
subst 30869 30870 30846 30875 30888
refl 30865
law 30890
subst 30868 30864 30846 30889 30891
spec 28292 8025 28293
subst 30845 30865 30847 30892 30893
subst 30845 30847 25270 30863 30894
refl 30781
law 30896
subst 30844 30779 25270 30895 30897
subst 30785 30786 30754 30842 30898
* 6962 8710
+ 30782 28290
= 30900 30901
* 613 8
+ 8640 6964
= 30903 30904
all 30905
spec 71 18107 310
spec 30906 8025 30907
spec 30902 8026 30908
subst 30778 30781 30754 30899 30909
refl 30775
law 30911
subst 30777 30770 30754 30910 30912
+ 1 30772
= 30773 30914
refl 30771
law 30916
subst 30915 20487 20466 20603 30917
subst 30774 30775 30755 30913 30918
* 30397 1
+ 8992 28290
= 30920 30921
spec 20615 18107 20616
spec 30922 8701 30923
subst 30753 30771 30755 30919 30924
subst 30753 30755 30125 30769 30925
refl 30750
law 30927
subst 30752 30745 30125 30926 30928
+ 1 30747
= 30748 30930
refl 30746
law 30932
subst 30931 20455 20448 20643 30933
subst 30749 30750 30743 30929 30934
* 30398 1
+ 9227 30920
= 30936 30937
spec 9340 30394 9341
spec 30938 8701 30939
subst 30742 30746 30743 30935 30940
subst 30742 30743 30127 30744 30941
* 30395 25311
* 30398 25237
= 30944 30936
refl 30943
law 30946
subst 30945 25311 8701 30728 30947
* 1 25237
= 25337 30949
refl 25312
law 30951
subst 30950 25309 30395 30703 30952
subst 30739 30943 30740 30948 30953
subst 30739 30740 30127 30942 30954
refl 25314
law 30956
subst 30738 25312 30127 30955 30957
subst 30122 30390 30128 30736 30958
subst 30122 30128 28720 30389 30959
refl 25328
law 30961
subst 30121 25314 28720 30960 30962
subst 28709 29190 28725 30119 30963
subst 28709 28725 25367 29189 30964
refl 25336
law 30966
subst 28708 25328 25367 30965 30967
subst 25349 27609 25379 28706 30968
subst 25349 25379 25307 27608 30969
subst 25348 25336 25307 30970 30967
+ 25273 25368
+ 25273 30972
+ 25272 30973
+ 25272 30974
+ 25271 30975
+ 605 30976
+ 603 30977
+ 25270 30978
+ 25270 30979
+ 25267 30980
+ 25267 30981
+ 592 30982
+ 592 30983
+ 592 30984
+ 592 30985
+ 25262 30986
+ 585 30987
+ 578 30988
+ 25264 9394
+ 25264 30990
+ 594 30991
+ 594 30992
+ 590 30993
+ 590 30994
+ 582 30995
+ 582 30996
+ 30989 30997
+ 25391 25416
+ 25391 30999
+ 25390 31000
+ 25390 31001
+ 25412 31002
+ 816 31003
+ 815 31004
+ 25389 31005
+ 25389 31006
+ 25386 31007
+ 25386 31008
+ 814 31009
+ 814 31010
+ 814 31011
+ 814 31012
+ 25411 31013
+ 811 31014
+ 809 31015
+ 25383 9423
+ 25383 31017
+ 770 31018
+ 770 31019
+ 767 31020
+ 767 31021
+ 763 31022
+ 763 31023
+ 31016 31024
= 31025 1
+ 30988 30997
+ 578 31027
+ 31015 31024
+ 809 31029
= 31030 841
= 31029 1
+ 582 25303
+ 582 31033
+ 585 31034
+ 767 25475
+ 25411 31036
+ 763 31037
+ 763 31038
+ 811 31039
= 31040 1
+ 585 31033
+ 582 31042
+ 811 31038
+ 763 31044
= 31045 843
spec 9456 25303 9462
refl 31043
law 31048
subst 31046 31042 25305 31047 31049
spec 9456 31033 9462
subst 31041 31043 25306 31050 31051
+ 30987 30997
+ 585 31053
+ 31014 31024
+ 811 31055
= 31056 918
= 31055 1
+ 582 25302
+ 582 31059
+ 25262 31060
+ 763 31036
+ 763 31062
+ 25411 31063
= 31064 1
+ 25262 31059
+ 582 31066
+ 25411 31062
+ 763 31068
= 31069 843
+ 25411 843
+ 763 25492
= 31071 31072
+ 28010 1
+ 5 31074
= 28013 31075
all 31076
spec 34 25262 310
spec 31077 582 31078
spec 31073 25302 31079
refl 31067
law 31081
subst 31070 31066 31033 31080 31082
spec 31073 31059 31079
subst 31065 31067 31034 31083 31084
+ 30986 30997
+ 25262 31086
+ 31013 31024
+ 25411 31088
= 31089 25492
= 31088 1
+ 590 25299
+ 590 31092
+ 582 31093
+ 582 31094
+ 592 31095
+ 767 25473
+ 767 31097
+ 763 31098
+ 763 31099
+ 814 31100
= 31101 1
+ 592 31094
+ 582 31103
+ 814 31099
+ 763 31105
= 31106 843
= 31105 1
+ 592 31093
+ 582 31109
+ 814 31098
+ 763 31111
= 31112 843
= 31111 1
+ 592 31092
+ 590 31115
+ 814 31097
+ 767 31117
= 31118 922
spec 9538 25299 9544
refl 31116
law 31121
subst 31119 31115 25301 31120 31122
spec 9538 31092 9544
subst 31114 31116 25302 31123 31124
refl 31110
law 31126
subst 31113 31109 25302 31125 31127
spec 9556 31093 9557
subst 31108 31110 31059 31128 31129
refl 31104
law 31131
subst 31107 31103 31059 31130 31132
spec 9556 31094 9557
subst 31102 31104 31060 31133 31134
+ 30985 30997
+ 592 31136
+ 31012 31024
+ 814 31138
= 31139 1037
= 31138 1
+ 590 25298
+ 590 31142
+ 582 31143
+ 582 31144
+ 592 31145
+ 767 25472
+ 767 31147
+ 763 31148
+ 763 31149
+ 814 31150
= 31151 1
+ 592 31144
+ 582 31153
+ 814 31149
+ 763 31155
= 31156 843
= 31155 1
+ 592 31143
+ 582 31159
+ 814 31148
+ 763 31161
= 31162 843
= 31161 1
+ 592 31142
+ 590 31165
+ 814 31147
+ 767 31167
= 31168 922
spec 9538 25298 9544
refl 31166
law 31171
subst 31169 31165 31092 31170 31172
spec 9538 31142 9544
subst 31164 31166 31093 31173 31174
refl 31160
law 31176
subst 31163 31159 31093 31175 31177
spec 9556 31143 9557
subst 31158 31160 31094 31178 31179
refl 31154
law 31181
subst 31157 31153 31094 31180 31182
spec 9556 31144 9557
subst 31152 31154 31095 31183 31184
+ 30984 30997
+ 592 31186
+ 31011 31024
+ 814 31188
= 31189 1037
= 31188 1
+ 590 25297
+ 590 31192
+ 582 31193
+ 582 31194
+ 592 31195
+ 767 25471
+ 767 31197
+ 763 31198
+ 763 31199
+ 814 31200
= 31201 1
+ 592 31194
+ 582 31203
+ 814 31199
+ 763 31205
= 31206 843
= 31205 1
+ 592 31193
+ 582 31209
+ 814 31198
+ 763 31211
= 31212 843
= 31211 1
+ 592 31192
+ 590 31215
+ 814 31197
+ 767 31217
= 31218 922
spec 9538 25297 9544
refl 31216
law 31221
subst 31219 31215 31142 31220 31222
spec 9538 31192 9544
subst 31214 31216 31143 31223 31224
refl 31210
law 31226
subst 31213 31209 31143 31225 31227
spec 9556 31193 9557
subst 31208 31210 31144 31228 31229
refl 31204
law 31231
subst 31207 31203 31144 31230 31232
spec 9556 31194 9557
subst 31202 31204 31145 31233 31234
+ 30983 30997
+ 592 31236
+ 31010 31024
+ 814 31238
= 31239 1037
= 31238 1
+ 590 25296
+ 590 31242
+ 582 31243
+ 582 31244
+ 592 31245
+ 767 25470
+ 767 31247
+ 763 31248
+ 763 31249
+ 814 31250
= 31251 1
+ 592 31244
+ 582 31253
+ 814 31249
+ 763 31255
= 31256 843
= 31255 1
+ 592 31243
+ 582 31259
+ 814 31248
+ 763 31261
= 31262 843
= 31261 1
+ 592 31242
+ 590 31265
+ 814 31247
+ 767 31267
= 31268 922
spec 9538 25296 9544
refl 31266
law 31271
subst 31269 31265 31192 31270 31272
spec 9538 31242 9544
subst 31264 31266 31193 31273 31274
refl 31260
law 31276
subst 31263 31259 31193 31275 31277
spec 9556 31243 9557
subst 31258 31260 31194 31278 31279
refl 31254
law 31281
subst 31257 31253 31194 31280 31282
spec 9556 31244 9557
subst 31252 31254 31195 31283 31284
+ 30982 30997
+ 592 31286
+ 31009 31024
+ 814 31288
= 31289 1037
= 31288 1
+ 25264 25291
+ 25264 31292
+ 594 31293
+ 594 31294
+ 590 31295
+ 590 31296
+ 582 31297
+ 582 31298
+ 25267 31299
+ 25383 25465
+ 25383 31301
+ 770 31302
+ 770 31303
+ 767 31304
+ 767 31305
+ 763 31306
+ 763 31307
+ 25386 31308
= 31309 1
+ 25267 31298
+ 582 31311
+ 25386 31307
+ 763 31313
= 31314 843
= 31313 1
+ 25267 31297
+ 582 31317
+ 25386 31306
+ 763 31319
= 31320 843
= 31319 1
+ 25267 31296
+ 590 31323
+ 25386 31305
+ 767 31325
= 31326 922
= 31325 1
+ 25267 31295
+ 590 31329
+ 25386 31304
+ 767 31331
= 31332 922
= 31331 1
+ 25267 31294
+ 594 31335
+ 25386 31303
+ 770 31337
= 31338 1052
= 31337 1
+ 25267 31293
+ 594 31341
+ 25386 31302
+ 770 31343
= 31344 1052
= 31343 1
+ 25267 31292
+ 25264 31347
+ 25386 31301
+ 25383 31349
= 31350 25786
spec 29213 25291 29214
refl 31348
law 31353
subst 31351 31347 25293 31352 31354
spec 29213 31292 29214
subst 31346 31348 25294 31355 31356
refl 31342
law 31358
subst 31345 31341 25294 31357 31359
+ 25386 1052
+ 770 25991
= 31361 31362
spec 26001 594 26002
spec 31363 31293 31364
subst 31340 31342 25295 31360 31365
refl 31336
law 31367
subst 31339 31335 25295 31366 31368
spec 31363 31294 31364
subst 31334 31336 25296 31369 31370
refl 31330
law 31372
subst 31333 31329 25296 31371 31373
+ 25386 922
+ 767 25991
= 31375 31376
spec 26001 590 26002
spec 31377 31295 31378
subst 31328 31330 31242 31374 31379
refl 31324
law 31381
subst 31327 31323 31242 31380 31382
spec 31377 31296 31378
subst 31322 31324 31243 31383 31384
refl 31318
law 31386
subst 31321 31317 31243 31385 31387
+ 25386 843
+ 763 25991
= 31389 31390
spec 26001 582 26002
spec 31391 31297 31392
subst 31316 31318 31244 31388 31393
refl 31312
law 31395
subst 31315 31311 31244 31394 31396
spec 31391 31298 31392
subst 31310 31312 31245 31397 31398
+ 30981 30997
+ 25267 31400
+ 31008 31024
+ 25386 31402
= 31403 25991
= 31402 1
+ 25264 25290
+ 25264 31406
+ 594 31407
+ 594 31408
+ 590 31409
+ 590 31410
+ 582 31411
+ 582 31412
+ 25267 31413
+ 25383 25464
+ 25383 31415
+ 770 31416
+ 770 31417
+ 767 31418
+ 767 31419
+ 763 31420
+ 763 31421
+ 25386 31422
= 31423 1
+ 25267 31412
+ 582 31425
+ 25386 31421
+ 763 31427
= 31428 843
= 31427 1
+ 25267 31411
+ 582 31431
+ 25386 31420
+ 763 31433
= 31434 843
= 31433 1
+ 25267 31410
+ 590 31437
+ 25386 31419
+ 767 31439
= 31440 922
= 31439 1
+ 25267 31409
+ 590 31443
+ 25386 31418
+ 767 31445
= 31446 922
= 31445 1
+ 25267 31408
+ 594 31449
+ 25386 31417
+ 770 31451
= 31452 1052
= 31451 1
+ 25267 31407
+ 594 31455
+ 25386 31416
+ 770 31457
= 31458 1052
= 31457 1
+ 25267 31406
+ 25264 31461
+ 25386 31415
+ 25383 31463
= 31464 25786
spec 29213 25290 29214
refl 31462
law 31467
subst 31465 31461 31292 31466 31468
spec 29213 31406 29214
subst 31460 31462 31293 31469 31470
refl 31456
law 31472
subst 31459 31455 31293 31471 31473
spec 31363 31407 31364
subst 31454 31456 31294 31474 31475
refl 31450
law 31477
subst 31453 31449 31294 31476 31478
spec 31363 31408 31364
subst 31448 31450 31295 31479 31480
refl 31444
law 31482
subst 31447 31443 31295 31481 31483
spec 31377 31409 31378
subst 31442 31444 31296 31484 31485
refl 31438
law 31487
subst 31441 31437 31296 31486 31488
spec 31377 31410 31378
subst 31436 31438 31297 31489 31490
refl 31432
law 31492
subst 31435 31431 31297 31491 31493
spec 31391 31411 31392
subst 31430 31432 31298 31494 31495
refl 31426
law 31497
subst 31429 31425 31298 31496 31498
spec 31391 31412 31392
subst 31424 31426 31299 31499 31500
+ 30980 30997
+ 25267 31502
+ 31007 31024
+ 25386 31504
= 31505 25991
= 31504 1
+ 25264 25289
+ 25264 31508
+ 594 31509
+ 594 31510
+ 590 31511
+ 590 31512
+ 582 31513
+ 582 31514
+ 25270 31515
+ 25383 25463
+ 25383 31517
+ 770 31518
+ 770 31519
+ 767 31520
+ 767 31521
+ 763 31522
+ 763 31523
+ 25389 31524
= 31525 1
+ 25270 31514
+ 582 31527
+ 25389 31523
+ 763 31529
= 31530 843
= 31529 1
+ 25270 31513
+ 582 31533
+ 25389 31522
+ 763 31535
= 31536 843
= 31535 1
+ 25270 31512
+ 590 31539
+ 25389 31521
+ 767 31541
= 31542 922
= 31541 1
+ 25270 31511
+ 590 31545
+ 25389 31520
+ 767 31547
= 31548 922
= 31547 1
+ 25270 31510
+ 594 31551
+ 25389 31519
+ 770 31553
= 31554 1052
= 31553 1
+ 25270 31509
+ 594 31557
+ 25389 31518
+ 770 31559
= 31560 1052
= 31559 1
+ 25270 31508
+ 25264 31563
+ 25389 31517
+ 25383 31565
= 31566 25786
spec 28822 25289 28823
refl 31564
law 31569
subst 31567 31563 31406 31568 31570
spec 28822 31508 28823
subst 31562 31564 31407 31571 31572
refl 31558
law 31574
subst 31561 31557 31407 31573 31575
spec 30197 31509 30198
subst 31556 31558 31408 31576 31577
refl 31552
law 31579
subst 31555 31551 31408 31578 31580
spec 30197 31510 30198
subst 31550 31552 31409 31581 31582
refl 31546
law 31584
subst 31549 31545 31409 31583 31585
spec 30205 31511 30206
subst 31544 31546 31410 31586 31587
refl 31540
law 31589
subst 31543 31539 31410 31588 31590
spec 30205 31512 30206
subst 31538 31540 31411 31591 31592
refl 31534
law 31594
subst 31537 31533 31411 31593 31595
spec 30214 31513 30215
subst 31532 31534 31412 31596 31597
refl 31528
law 31599
subst 31531 31527 31412 31598 31600
spec 30214 31514 30215
subst 31526 31528 31413 31601 31602
+ 30979 30997
+ 25270 31604
+ 31006 31024
+ 25389 31606
= 31607 26195
= 31606 1
+ 25264 25288
+ 25264 31610
+ 594 31611
+ 594 31612
+ 590 31613
+ 590 31614
+ 582 31615
+ 582 31616
+ 25270 31617
+ 25383 25462
+ 25383 31619
+ 770 31620
+ 770 31621
+ 767 31622
+ 767 31623
+ 763 31624
+ 763 31625
+ 25389 31626
= 31627 1
+ 25270 31616
+ 582 31629
+ 25389 31625
+ 763 31631
= 31632 843
= 31631 1
+ 25270 31615
+ 582 31635
+ 25389 31624
+ 763 31637
= 31638 843
= 31637 1
+ 25270 31614
+ 590 31641
+ 25389 31623
+ 767 31643
= 31644 922
= 31643 1
+ 25270 31613
+ 590 31647
+ 25389 31622
+ 767 31649
= 31650 922
= 31649 1
+ 25270 31612
+ 594 31653
+ 25389 31621
+ 770 31655
= 31656 1052
= 31655 1
+ 25270 31611
+ 594 31659
+ 25389 31620
+ 770 31661
= 31662 1052
= 31661 1
+ 25270 31610
+ 25264 31665
+ 25389 31619
+ 25383 31667
= 31668 25786
spec 28822 25288 28823
refl 31666
law 31671
subst 31669 31665 31508 31670 31672
spec 28822 31610 28823
subst 31664 31666 31509 31673 31674
refl 31660
law 31676
subst 31663 31659 31509 31675 31677
spec 30197 31611 30198
subst 31658 31660 31510 31678 31679
refl 31654
law 31681
subst 31657 31653 31510 31680 31682
spec 30197 31612 30198
subst 31652 31654 31511 31683 31684
refl 31648
law 31686
subst 31651 31647 31511 31685 31687
spec 30205 31613 30206
subst 31646 31648 31512 31688 31689
refl 31642
law 31691
subst 31645 31641 31512 31690 31692
spec 30205 31614 30206
subst 31640 31642 31513 31693 31694
refl 31636
law 31696
subst 31639 31635 31513 31695 31697
spec 30214 31615 30215
subst 31634 31636 31514 31698 31699
refl 31630
law 31701
subst 31633 31629 31514 31700 31702
spec 30214 31616 30215
subst 31628 31630 31515 31703 31704
+ 30978 30997
+ 25270 31706
+ 31005 31024
+ 25389 31708
= 31709 26195
= 31708 1
+ 25264 25287
+ 25264 31712
+ 594 31713
+ 594 31714
+ 590 31715
+ 590 31716
+ 582 31717
+ 582 31718
+ 603 31719
+ 25383 25461
+ 25383 31721
+ 770 31722
+ 770 31723
+ 767 31724
+ 767 31725
+ 763 31726
+ 763 31727
+ 815 31728
= 31729 1
+ 603 31718
+ 582 31731
+ 815 31727
+ 763 31733
= 31734 843
= 31733 1
+ 603 31717
+ 582 31737
+ 815 31726
+ 763 31739
= 31740 843
= 31739 1
+ 603 31716
+ 590 31743
+ 815 31725
+ 767 31745
= 31746 922
= 31745 1
+ 603 31715
+ 590 31749
+ 815 31724
+ 767 31751
= 31752 922
= 31751 1
+ 603 31714
+ 594 31755
+ 815 31723
+ 770 31757
= 31758 1052
= 31757 1
+ 603 31713
+ 594 31761
+ 815 31722
+ 770 31763
= 31764 1052
= 31763 1
+ 603 31712
+ 25264 31767
+ 815 31721
+ 25383 31769
= 31770 25786
+ 815 25786
+ 25383 1876
= 31772 31773
spec 3244 25264 3245
spec 31774 25287 31775
refl 31768
law 31777
subst 31771 31767 31610 31776 31778
spec 31774 31712 31775
subst 31766 31768 31611 31779 31780
refl 31762
law 31782
subst 31765 31761 31611 31781 31783
spec 10216 31713 10217
subst 31760 31762 31612 31784 31785
refl 31756
law 31787
subst 31759 31755 31612 31786 31788
spec 10216 31714 10217
subst 31754 31756 31613 31789 31790
refl 31750
law 31792
subst 31753 31749 31613 31791 31793
spec 10230 31715 10231
subst 31748 31750 31614 31794 31795
refl 31744
law 31797
subst 31747 31743 31614 31796 31798
spec 10230 31716 10231
subst 31742 31744 31615 31799 31800
refl 31738
law 31802
subst 31741 31737 31615 31801 31803
spec 10244 31717 10245
subst 31736 31738 31616 31804 31805
refl 31732
law 31807
subst 31735 31731 31616 31806 31808
spec 10244 31718 10245
subst 31730 31732 31617 31809 31810
+ 30977 30997
+ 603 31812
+ 31004 31024
+ 815 31814
= 31815 1876
= 31814 1
+ 604 25284
+ 604 31818
+ 25264 31819
+ 25264 31820
+ 594 31821
+ 594 31822
+ 590 31823
+ 590 31824
+ 582 31825
+ 582 31826
+ 605 31827
+ 782 25458
+ 782 31829
+ 25383 31830
+ 25383 31831
+ 770 31832
+ 770 31833
+ 767 31834
+ 767 31835
+ 763 31836
+ 763 31837
+ 816 31838
= 31839 1
+ 605 31826
+ 582 31841
+ 816 31837
+ 763 31843
= 31844 843
= 31843 1
+ 605 31825
+ 582 31847
+ 816 31836
+ 763 31849
= 31850 843
= 31849 1
+ 605 31824
+ 590 31853
+ 816 31835
+ 767 31855
= 31856 922
= 31855 1
+ 605 31823
+ 590 31859
+ 816 31834
+ 767 31861
= 31862 922
= 31861 1
+ 605 31822
+ 594 31865
+ 816 31833
+ 770 31867
= 31868 1052
= 31867 1
+ 605 31821
+ 594 31871
+ 816 31832
+ 770 31873
= 31874 1052
= 31873 1
+ 605 31820
+ 25264 31877
+ 816 31831
+ 25383 31879
= 31880 25786
= 31879 1
+ 605 31819
+ 25264 31883
+ 816 31830
+ 25383 31885
= 31886 25786
= 31885 1
+ 605 31818
+ 604 31889
+ 816 31829
+ 782 31891
= 31892 1878
spec 10337 25284 10338
refl 31890
law 31895
subst 31893 31889 25286 31894 31896
spec 10337 31818 10338
subst 31888 31890 25287 31897 31898
refl 31884
law 31900
subst 31887 31883 25287 31899 31901
+ 816 25786
+ 25383 2125
= 31903 31904
spec 3305 25264 3306
spec 31905 31819 31906
subst 31882 31884 31712 31902 31907
refl 31878
law 31909
subst 31881 31877 31712 31908 31910
spec 31905 31820 31906
subst 31876 31878 31713 31911 31912
refl 31872
law 31914
subst 31875 31871 31713 31913 31915
spec 10364 31821 10365
subst 31870 31872 31714 31916 31917
refl 31866
law 31919
subst 31869 31865 31714 31918 31920
spec 10364 31822 10365
subst 31864 31866 31715 31921 31922
refl 31860
law 31924
subst 31863 31859 31715 31923 31925
spec 10378 31823 10379
subst 31858 31860 31716 31926 31927
refl 31854
law 31929
subst 31857 31853 31716 31928 31930
spec 10378 31824 10379
subst 31852 31854 31717 31931 31932
refl 31848
law 31934
subst 31851 31847 31717 31933 31935
spec 10392 31825 10393
subst 31846 31848 31718 31936 31937
refl 31842
law 31939
subst 31845 31841 31718 31938 31940
spec 10392 31826 10393
subst 31840 31842 31719 31941 31942
+ 30976 30997
+ 605 31944
+ 31003 31024
+ 816 31946
= 31947 2125
= 31946 1
+ 604 25283
+ 604 31950
+ 25264 31951
+ 25264 31952
+ 594 31953
+ 594 31954
+ 590 31955
+ 590 31956
+ 582 31957
+ 582 31958
+ 25271 31959
+ 782 25457
+ 782 31961
+ 25383 31962
+ 25383 31963
+ 770 31964
+ 770 31965
+ 767 31966
+ 767 31967
+ 763 31968
+ 763 31969
+ 25412 31970
= 31971 1
+ 25271 31958
+ 582 31973
+ 25412 31969
+ 763 31975
= 31976 843
= 31975 1
+ 25271 31957
+ 582 31979
+ 25412 31968
+ 763 31981
= 31982 843
= 31981 1
+ 25271 31956
+ 590 31985
+ 25412 31967
+ 767 31987
= 31988 922
= 31987 1
+ 25271 31955
+ 590 31991
+ 25412 31966
+ 767 31993
= 31994 922
= 31993 1
+ 25271 31954
+ 594 31997
+ 25412 31965
+ 770 31999
= 32000 1052
= 31999 1
+ 25271 31953
+ 594 32003
+ 25412 31964
+ 770 32005
= 32006 1052
= 32005 1
+ 25271 31952
+ 25264 32009
+ 25412 31963
+ 25383 32011
= 32012 25786
= 32011 1
+ 25271 31951
+ 25264 32015
+ 25412 31962
+ 25383 32017
= 32018 25786
= 32017 1
+ 25271 31950
+ 604 32021
+ 25412 31961
+ 782 32023
= 32024 1878
+ 25412 1878
+ 782 26630
= 32026 32027
spec 27776 604 27777
spec 32028 25283 32029
refl 32022
law 32031
subst 32025 32021 31818 32030 32032
spec 32028 31950 32029
subst 32020 32022 31819 32033 32034
refl 32016
law 32036
subst 32019 32015 31819 32035 32037
+ 25412 25786
+ 25383 26630
= 32039 32040
spec 27776 25264 27777
spec 32041 31951 32042
subst 32014 32016 31820 32038 32043
refl 32010
law 32045
subst 32013 32009 31820 32044 32046
spec 32041 31952 32042
subst 32008 32010 31821 32047 32048
refl 32004
law 32050
subst 32007 32003 31821 32049 32051
+ 25412 1052
+ 770 26630
= 32053 32054
spec 27776 594 27777
spec 32055 31953 32056
subst 32002 32004 31822 32052 32057
refl 31998
law 32059
subst 32001 31997 31822 32058 32060
spec 32055 31954 32056
subst 31996 31998 31823 32061 32062
refl 31992
law 32064
subst 31995 31991 31823 32063 32065
+ 25412 922
+ 767 26630
= 32067 32068
spec 27776 590 27777
spec 32069 31955 32070
subst 31990 31992 31824 32066 32071
refl 31986
law 32073
subst 31989 31985 31824 32072 32074
spec 32069 31956 32070
subst 31984 31986 31825 32075 32076
refl 31980
law 32078
subst 31983 31979 31825 32077 32079
+ 25412 843
+ 763 26630
= 32081 32082
spec 27776 582 27777
spec 32083 31957 32084
subst 31978 31980 31826 32080 32085
refl 31974
law 32087
subst 31977 31973 31826 32086 32088
spec 32083 31958 32084
subst 31972 31974 31827 32089 32090
+ 30975 30997
+ 25271 32092
+ 31002 31024
+ 25412 32094
= 32095 26630
= 32094 1
+ 604 25282
+ 604 32098
+ 25264 32099
+ 25264 32100
+ 594 32101
+ 594 32102
+ 590 32103
+ 590 32104
+ 582 32105
+ 582 32106
+ 25272 32107
+ 782 25456
+ 782 32109
+ 25383 32110
+ 25383 32111
+ 770 32112
+ 770 32113
+ 767 32114
+ 767 32115
+ 763 32116
+ 763 32117
+ 25390 32118
= 32119 1
+ 25272 32106
+ 582 32121
+ 25390 32117
+ 763 32123
= 32124 843
= 32123 1
+ 25272 32105
+ 582 32127
+ 25390 32116
+ 763 32129
= 32130 843
= 32129 1
+ 25272 32104
+ 590 32133
+ 25390 32115
+ 767 32135
= 32136 922
= 32135 1
+ 25272 32103
+ 590 32139
+ 25390 32114
+ 767 32141
= 32142 922
= 32141 1
+ 25272 32102
+ 594 32145
+ 25390 32113
+ 770 32147
= 32148 1052
= 32147 1
+ 25272 32101
+ 594 32151
+ 25390 32112
+ 770 32153
= 32154 1052
= 32153 1
+ 25272 32100
+ 25264 32157
+ 25390 32111
+ 25383 32159
= 32160 25786
= 32159 1
+ 25272 32099
+ 25264 32163
+ 25390 32110
+ 25383 32165
= 32166 25786
= 32165 1
+ 25272 32098
+ 604 32169
+ 25390 32109
+ 782 32171
= 32172 1878
spec 30303 25282 30304
refl 32170
law 32175
subst 32173 32169 31950 32174 32176
spec 30303 32098 30304
subst 32168 32170 31951 32177 32178
refl 32164
law 32180
subst 32167 32163 31951 32179 32181
spec 29038 32099 29039
subst 32162 32164 31952 32182 32183
refl 32158
law 32185
subst 32161 32157 31952 32184 32186
spec 29038 32100 29039
subst 32156 32158 31953 32187 32188
refl 32152
law 32190
subst 32155 32151 31953 32189 32191
spec 30320 32101 30321
subst 32150 32152 31954 32192 32193
refl 32146
law 32195
subst 32149 32145 31954 32194 32196
spec 30320 32102 30321
subst 32144 32146 31955 32197 32198
refl 32140
law 32200
subst 32143 32139 31955 32199 32201
spec 30329 32103 30330
subst 32138 32140 31956 32202 32203
refl 32134
law 32205
subst 32137 32133 31956 32204 32206
spec 30329 32104 30330
subst 32132 32134 31957 32207 32208
refl 32128
law 32210
subst 32131 32127 31957 32209 32211
spec 30338 32105 30339
subst 32126 32128 31958 32212 32213
refl 32122
law 32215
subst 32125 32121 31958 32214 32216
spec 30338 32106 30339
subst 32120 32122 31959 32217 32218
+ 30974 30997
+ 25272 32220
+ 31001 31024
+ 25390 32222
= 32223 26632
= 32222 1
+ 604 25281
+ 604 32226
+ 25264 32227
+ 25264 32228
+ 594 32229
+ 594 32230
+ 590 32231
+ 590 32232
+ 582 32233
+ 582 32234
+ 25272 32235
+ 782 25455
+ 782 32237
+ 25383 32238
+ 25383 32239
+ 770 32240
+ 770 32241
+ 767 32242
+ 767 32243
+ 763 32244
+ 763 32245
+ 25390 32246
= 32247 1
+ 25272 32234
+ 582 32249
+ 25390 32245
+ 763 32251
= 32252 843
= 32251 1
+ 25272 32233
+ 582 32255
+ 25390 32244
+ 763 32257
= 32258 843
= 32257 1
+ 25272 32232
+ 590 32261
+ 25390 32243
+ 767 32263
= 32264 922
= 32263 1
+ 25272 32231
+ 590 32267
+ 25390 32242
+ 767 32269
= 32270 922
= 32269 1
+ 25272 32230
+ 594 32273
+ 25390 32241
+ 770 32275
= 32276 1052
= 32275 1
+ 25272 32229
+ 594 32279
+ 25390 32240
+ 770 32281
= 32282 1052
= 32281 1
+ 25272 32228
+ 25264 32285
+ 25390 32239
+ 25383 32287
= 32288 25786
= 32287 1
+ 25272 32227
+ 25264 32291
+ 25390 32238
+ 25383 32293
= 32294 25786
= 32293 1
+ 25272 32226
+ 604 32297
+ 25390 32237
+ 782 32299
= 32300 1878
spec 30303 25281 30304
refl 32298
law 32303
subst 32301 32297 32098 32302 32304
spec 30303 32226 30304
subst 32296 32298 32099 32305 32306
refl 32292
law 32308
subst 32295 32291 32099 32307 32309
spec 29038 32227 29039
subst 32290 32292 32100 32310 32311
refl 32286
law 32313
subst 32289 32285 32100 32312 32314
spec 29038 32228 29039
subst 32284 32286 32101 32315 32316
refl 32280
law 32318
subst 32283 32279 32101 32317 32319
spec 30320 32229 30321
subst 32278 32280 32102 32320 32321
refl 32274
law 32323
subst 32277 32273 32102 32322 32324
spec 30320 32230 30321
subst 32272 32274 32103 32325 32326
refl 32268
law 32328
subst 32271 32267 32103 32327 32329
spec 30329 32231 30330
subst 32266 32268 32104 32330 32331
refl 32262
law 32333
subst 32265 32261 32104 32332 32334
spec 30329 32232 30330
subst 32260 32262 32105 32335 32336
refl 32256
law 32338
subst 32259 32255 32105 32337 32339
spec 30338 32233 30339
subst 32254 32256 32106 32340 32341
refl 32250
law 32343
subst 32253 32249 32106 32342 32344
spec 30338 32234 30339
subst 32248 32250 32107 32345 32346
+ 30973 30997
+ 25272 32348
+ 31000 31024
+ 25390 32350
= 32351 26632
= 32350 1
+ 604 25280
+ 604 32354
+ 25264 32355
+ 25264 32356
+ 594 32357
+ 594 32358
+ 590 32359
+ 590 32360
+ 582 32361
+ 582 32362
+ 25273 32363
+ 782 25454
+ 782 32365
+ 25383 32366
+ 25383 32367
+ 770 32368
+ 770 32369
+ 767 32370
+ 767 32371
+ 763 32372
+ 763 32373
+ 25391 32374
= 32375 1
+ 25273 32362
+ 582 32377
+ 25391 32373
+ 763 32379
= 32380 843
= 32379 1
+ 25273 32361
+ 582 32383
+ 25391 32372
+ 763 32385
= 32386 843
= 32385 1
+ 25273 32360
+ 590 32389
+ 25391 32371
+ 767 32391
= 32392 922
= 32391 1
+ 25273 32359
+ 590 32395
+ 25391 32370
+ 767 32397
= 32398 922
= 32397 1
+ 25273 32358
+ 594 32401
+ 25391 32369
+ 770 32403
= 32404 1052
= 32403 1
+ 25273 32357
+ 594 32407
+ 25391 32368
+ 770 32409
= 32410 1052
= 32409 1
+ 25273 32356
+ 25264 32413
+ 25391 32367
+ 25383 32415
= 32416 25786
= 32415 1
+ 25273 32355
+ 25264 32419
+ 25391 32366
+ 25383 32421
= 32422 25786
= 32421 1
+ 25273 32354
+ 604 32425
+ 25391 32365
+ 782 32427
= 32428 1878
+ 25391 1878
+ 782 26924
= 32430 32431
spec 26932 604 26933
spec 32432 25280 32433
refl 32426
law 32435
subst 32429 32425 32226 32434 32436
spec 32432 32354 32433
subst 32424 32426 32227 32437 32438
refl 32420
law 32440
subst 32423 32419 32227 32439 32441
spec 29244 32355 29245
subst 32418 32420 32228 32442 32443
refl 32414
law 32445
subst 32417 32413 32228 32444 32446
spec 29244 32356 29245
subst 32412 32414 32229 32447 32448
refl 32408
law 32450
subst 32411 32407 32229 32449 32451
+ 25391 1052
+ 770 26924
= 32453 32454
spec 26932 594 26933
spec 32455 32357 32456
subst 32406 32408 32230 32452 32457
refl 32402
law 32459
subst 32405 32401 32230 32458 32460
spec 32455 32358 32456
subst 32400 32402 32231 32461 32462
refl 32396
law 32464
subst 32399 32395 32231 32463 32465
+ 25391 922
+ 767 26924
= 32467 32468
spec 26932 590 26933
spec 32469 32359 32470
subst 32394 32396 32232 32466 32471
refl 32390
law 32473
subst 32393 32389 32232 32472 32474
spec 32469 32360 32470
subst 32388 32390 32233 32475 32476
refl 32384
law 32478
subst 32387 32383 32233 32477 32479
+ 25391 843
+ 763 26924
= 32481 32482
spec 26932 582 26933
spec 32483 32361 32484
subst 32382 32384 32234 32480 32485
refl 32378
law 32487
subst 32381 32377 32234 32486 32488
spec 32483 32362 32484
subst 32376 32378 32235 32489 32490
+ 30972 30997
+ 25273 32492
+ 30999 31024
+ 25391 32494
= 32495 26924
= 32494 1
+ 604 25279
+ 604 32498
+ 25264 32499
+ 25264 32500
+ 594 32501
+ 594 32502
+ 590 32503
+ 590 32504
+ 582 32505
+ 582 32506
+ 25273 32507
+ 782 25453
+ 782 32509
+ 25383 32510
+ 25383 32511
+ 770 32512
+ 770 32513
+ 767 32514
+ 767 32515
+ 763 32516
+ 763 32517
+ 25391 32518
= 32519 1
+ 25273 32506
+ 582 32521
+ 25391 32517
+ 763 32523
= 32524 843
= 32523 1
+ 25273 32505
+ 582 32527
+ 25391 32516
+ 763 32529
= 32530 843
= 32529 1
+ 25273 32504
+ 590 32533
+ 25391 32515
+ 767 32535
= 32536 922
= 32535 1
+ 25273 32503
+ 590 32539
+ 25391 32514
+ 767 32541
= 32542 922
= 32541 1
+ 25273 32502
+ 594 32545
+ 25391 32513
+ 770 32547
= 32548 1052
= 32547 1
+ 25273 32501
+ 594 32551
+ 25391 32512
+ 770 32553
= 32554 1052
= 32553 1
+ 25273 32500
+ 25264 32557
+ 25391 32511
+ 25383 32559
= 32560 25786
= 32559 1
+ 25273 32499
+ 25264 32563
+ 25391 32510
+ 25383 32565
= 32566 25786
= 32565 1
+ 25273 32498
+ 604 32569
+ 25391 32509
+ 782 32571
= 32572 1878
spec 32432 25279 32433
refl 32570
law 32575
subst 32573 32569 32354 32574 32576
spec 32432 32498 32433
subst 32568 32570 32355 32577 32578
refl 32564
law 32580
subst 32567 32563 32355 32579 32581
spec 29244 32499 29245
subst 32562 32564 32356 32582 32583
refl 32558
law 32585
subst 32561 32557 32356 32584 32586
spec 29244 32500 29245
subst 32556 32558 32357 32587 32588
refl 32552
law 32590
subst 32555 32551 32357 32589 32591
spec 32455 32501 32456
subst 32550 32552 32358 32592 32593
refl 32546
law 32595
subst 32549 32545 32358 32594 32596
spec 32455 32502 32456
subst 32544 32546 32359 32597 32598
refl 32540
law 32600
subst 32543 32539 32359 32599 32601
spec 32469 32503 32470
subst 32538 32540 32360 32602 32603
refl 32534
law 32605
subst 32537 32533 32360 32604 32606
spec 32469 32504 32470
subst 32532 32534 32361 32607 32608
refl 32528
law 32610
subst 32531 32527 32361 32609 32611
spec 32483 32505 32484
subst 32526 32528 32362 32612 32613
refl 32522
law 32615
subst 32525 32521 32362 32614 32616
spec 32483 32506 32484
subst 32520 32522 32363 32617 32618
+ 25368 30997
+ 25273 32620
+ 25416 31024
+ 25391 32622
= 32623 26924
= 32622 1
+ 604 25278
+ 604 32626
+ 25264 32627
+ 25264 32628
+ 594 32629
+ 594 32630
+ 590 32631
+ 590 32632
+ 582 32633
+ 582 32634
+ 612 32635
+ 782 25452
+ 782 32637
+ 25383 32638
+ 25383 32639
+ 770 32640
+ 770 32641
+ 767 32642
+ 767 32643
+ 763 32644
+ 763 32645
+ 821 32646
= 32647 1
+ 612 32634
+ 582 32649
+ 821 32645
+ 763 32651
= 32652 843
= 32651 1
+ 612 32633
+ 582 32655
+ 821 32644
+ 763 32657
= 32658 843
= 32657 1
+ 612 32632
+ 590 32661
+ 821 32643
+ 767 32663
= 32664 922
= 32663 1
+ 612 32631
+ 590 32667
+ 821 32642
+ 767 32669
= 32670 922
= 32669 1
+ 612 32630
+ 594 32673
+ 821 32641
+ 770 32675
= 32676 1052
= 32675 1
+ 612 32629
+ 594 32679
+ 821 32640
+ 770 32681
= 32682 1052
= 32681 1
+ 612 32628
+ 25264 32685
+ 821 32639
+ 25383 32687
= 32688 25786
= 32687 1
+ 612 32627
+ 25264 32691
+ 821 32638
+ 25383 32693
= 32694 25786
= 32693 1
+ 612 32626
+ 604 32697
+ 821 32637
+ 782 32699
= 32700 1878
spec 11161 25278 11162
refl 32698
law 32703
subst 32701 32697 32498 32702 32704
spec 11161 32626 11162
subst 32696 32698 32499 32705 32706
refl 32692
law 32708
subst 32695 32691 32499 32707 32709
+ 821 25786
+ 25383 2720
= 32711 32712
spec 3430 25264 3431
spec 32713 32627 32714
subst 32690 32692 32500 32710 32715
refl 32686
law 32717
subst 32689 32685 32500 32716 32718
spec 32713 32628 32714
subst 32684 32686 32501 32719 32720
refl 32680
law 32722
subst 32683 32679 32501 32721 32723
spec 11188 32629 11189
subst 32678 32680 32502 32724 32725
refl 32674
law 32727
subst 32677 32673 32502 32726 32728
spec 11188 32630 11189
subst 32672 32674 32503 32729 32730
refl 32668
law 32732
subst 32671 32667 32503 32731 32733
spec 11202 32631 11203
subst 32666 32668 32504 32734 32735
refl 32662
law 32737
subst 32665 32661 32504 32736 32738
spec 11202 32632 11203
subst 32660 32662 32505 32739 32740
refl 32656
law 32742
subst 32659 32655 32505 32741 32743
spec 11216 32633 11217
subst 32654 32656 32506 32744 32745
refl 32650
law 32747
subst 32653 32649 32506 32746 32748
spec 11216 32634 11217
subst 32648 32650 32507 32749 32750
+ 25276 30997
+ 612 32752
+ 25415 31024
+ 821 32754
= 32755 2720
= 32754 1
+ 616 25275
+ 616 32758
+ 604 32759
+ 604 32760
+ 25264 32761
+ 25264 32762
+ 594 32763
+ 594 32764
+ 590 32765
+ 590 32766
+ 582 32767
+ 582 32768
+ 619 32769
+ 788 25414
+ 788 32771
+ 782 32772
+ 782 32773
+ 25383 32774
+ 25383 32775
+ 770 32776
+ 770 32777
+ 767 32778
+ 767 32779
+ 763 32780
+ 763 32781
+ 824 32782
= 32783 1
+ 619 32768
+ 582 32785
+ 824 32781
+ 763 32787
= 32788 843
= 32787 1
+ 619 32767
+ 582 32791
+ 824 32780
+ 763 32793
= 32794 843
= 32793 1
+ 619 32766
+ 590 32797
+ 824 32779
+ 767 32799
= 32800 922
= 32799 1
+ 619 32765
+ 590 32803
+ 824 32778
+ 767 32805
= 32806 922
= 32805 1
+ 619 32764
+ 594 32809
+ 824 32777
+ 770 32811
= 32812 1052
= 32811 1
+ 619 32763
+ 594 32815
+ 824 32776
+ 770 32817
= 32818 1052
= 32817 1
+ 619 32762
+ 25264 32821
+ 824 32775
+ 25383 32823
= 32824 25786
= 32823 1
+ 619 32761
+ 25264 32827
+ 824 32774
+ 25383 32829
= 32830 25786
= 32829 1
+ 619 32760
+ 604 32833
+ 824 32773
+ 782 32835
= 32836 1878
= 32835 1
+ 619 32759
+ 604 32839
+ 824 32772
+ 782 32841
= 32842 1878
= 32841 1
+ 619 32758
+ 616 32845
+ 824 32771
+ 788 32847
= 32848 2722
spec 11325 25275 11326
refl 32846
law 32851
subst 32849 32845 25277 32850 32852
spec 11325 32758 11326
subst 32844 32846 25278 32853 32854
refl 32840
law 32856
subst 32843 32839 25278 32855 32857
spec 11338 32759 11339
subst 32838 32840 32626 32858 32859
refl 32834
law 32861
subst 32837 32833 32626 32860 32862
spec 11338 32760 11339
subst 32832 32834 32627 32863 32864
refl 32828
law 32866
subst 32831 32827 32627 32865 32867
+ 824 25786
+ 25383 3484
= 32869 32870
spec 3494 25264 3495
spec 32871 32761 32872
subst 32826 32828 32628 32868 32873
refl 32822
law 32875
subst 32825 32821 32628 32874 32876
spec 32871 32762 32872
subst 32820 32822 32629 32877 32878
refl 32816
law 32880
subst 32819 32815 32629 32879 32881
spec 11366 32763 11367
subst 32814 32816 32630 32882 32883
refl 32810
law 32885
subst 32813 32809 32630 32884 32886
spec 11366 32764 11367
subst 32808 32810 32631 32887 32888
refl 32804
law 32890
subst 32807 32803 32631 32889 32891
spec 11380 32765 11381
subst 32802 32804 32632 32892 32893
refl 32798
law 32895
subst 32801 32797 32632 32894 32896
spec 11380 32766 11381
subst 32796 32798 32633 32897 32898
refl 32792
law 32900
subst 32795 32791 32633 32899 32901
spec 11394 32767 11395
subst 32790 32792 32634 32902 32903
refl 32786
law 32905
subst 32789 32785 32634 32904 32906
spec 11394 32768 11395
subst 32784 32786 32635 32907 32908
+ 25275 30997
+ 619 32910
+ 25414 31024
+ 824 32912
= 32913 3484
= 32912 1
+ 25275 30996
+ 582 32916
+ 25414 31023
+ 763 32918
= 32919 843
= 32918 1
+ 25275 30995
+ 582 32922
+ 25414 31022
+ 763 32924
= 32925 843
= 32924 1
+ 25275 30994
+ 590 32928
+ 25414 31021
+ 767 32930
= 32931 922
= 32930 1
+ 25275 30993
+ 590 32934
+ 25414 31020
+ 767 32936
= 32937 922
= 32936 1
+ 25275 30992
+ 594 32940
+ 25414 31019
+ 770 32942
= 32943 1052
= 32942 1
+ 25275 30991
+ 594 32946
+ 25414 31018
+ 770 32948
= 32949 1052
= 32948 1
+ 25275 30990
+ 25264 32952
+ 25414 31017
+ 25383 32954
= 32955 25786
= 32954 1
+ 25275 9394
+ 25264 32958
+ 25414 9423
+ 25383 32960
= 32961 25786
= 32960 1
+ 25275 9393
+ 604 32964
+ 25414 9422
+ 782 32966
= 32967 1878
= 32966 1
+ 25275 728
+ 604 32970
+ 25414 789
+ 782 32972
= 32973 1878
= 32972 1
+ 25275 616
+ 616 32976
+ 25414 788
+ 788 32978
= 32979 2722
spec 27920 616 27921
refl 32977
law 32982
subst 32980 32976 32758 32981 32983
+ 25414 2722
+ 788 27918
= 32985 32986
spec 27933 616 27934
spec 32987 616 32988
subst 32975 32977 32759 32984 32989
refl 32971
law 32991
subst 32974 32970 32759 32990 32992
+ 25414 1878
+ 782 27918
= 32994 32995
spec 27933 604 27934
spec 32996 728 32997
subst 32969 32971 32760 32993 32998
refl 32965
law 33000
subst 32968 32964 32760 32999 33001
spec 32996 9393 32997
subst 32963 32965 32761 33002 33003
refl 32959
law 33005
subst 32962 32958 32761 33004 33006
+ 25414 25786
+ 25383 27918
= 33008 33009
spec 27933 25264 27934
spec 33010 9394 33011
subst 32957 32959 32762 33007 33012
refl 32953
law 33014
subst 32956 32952 32762 33013 33015
spec 33010 30990 33011
subst 32951 32953 32763 33016 33017
refl 32947
law 33019
subst 32950 32946 32763 33018 33020
+ 25414 1052
+ 770 27918
= 33022 33023
spec 27933 594 27934
spec 33024 30991 33025
subst 32945 32947 32764 33021 33026
refl 32941
law 33028
subst 32944 32940 32764 33027 33029
spec 33024 30992 33025
subst 32939 32941 32765 33030 33031
refl 32935
law 33033
subst 32938 32934 32765 33032 33034
+ 25414 922
+ 767 27918
= 33036 33037
spec 27933 590 27934
spec 33038 30993 33039
subst 32933 32935 32766 33035 33040
refl 32929
law 33042
subst 32932 32928 32766 33041 33043
spec 33038 30994 33039
subst 32927 32929 32767 33044 33045
refl 32923
law 33047
subst 32926 32922 32767 33046 33048
+ 25414 843
+ 763 27918
= 33050 33051
spec 27933 582 27934
spec 33052 30995 33053
subst 32921 32923 32768 33049 33054
refl 32917
law 33056
subst 32920 32916 32768 33055 33057
spec 33052 30996 33053
subst 32915 32917 32769 33058 33059
refl 32911
law 33061
subst 32914 32910 32769 33060 33062
spec 27953 30997 27954
subst 32757 32911 32770 33063 33064
subst 32757 32770 32635 32909 33065
refl 32753
law 33067
subst 32756 32752 32635 33066 33068
spec 27963 30997 27964
subst 32625 32753 32636 33069 33070
subst 32625 32636 32507 32751 33071
refl 32621
law 33073
subst 32624 32620 32507 33072 33074
+ 30999 1
+ 25391 27961
= 33076 33077
spec 27413 25368 27414
spec 33078 30997 33079
subst 32497 32621 32508 33075 33080
subst 32497 32508 32363 32619 33081
refl 32493
law 33083
subst 32496 32492 32363 33082 33084
+ 31000 1
+ 25391 33076
= 33086 33087
spec 27413 30972 27414
spec 33088 30997 33089
subst 32353 32493 32364 33085 33090
subst 32353 32364 32235 32491 33091
refl 32349
law 33093
subst 32352 32348 32235 33092 33094
+ 31001 1
+ 25390 33086
= 33096 33097
spec 27438 30973 27439
spec 33098 30997 33099
subst 32225 32349 32236 33095 33100
subst 32225 32236 32107 32347 33101
refl 32221
law 33103
subst 32224 32220 32107 33102 33104
+ 31002 1
+ 25390 33096
= 33106 33107
spec 27438 30974 27439
spec 33108 30997 33109
subst 32097 32221 32108 33105 33110
subst 32097 32108 31959 32219 33111
refl 32093
law 33113
subst 32096 32092 31959 33112 33114
+ 31003 1
+ 25412 33106
= 33116 33117
spec 27977 30975 27978
spec 33118 30997 33119
subst 31949 32093 31960 33115 33120
subst 31949 31960 31827 32091 33121
refl 31945
law 33123
subst 31948 31944 31827 33122 33124
+ 31004 1
+ 816 33116
= 33126 33127
spec 3620 30976 3621
spec 33128 30997 33129
subst 31817 31945 31828 33125 33130
subst 31817 31828 31719 31943 33131
refl 31813
law 33133
subst 31816 31812 31719 33132 33134
+ 31005 1
+ 815 33126
= 33136 33137
spec 3635 30977 3636
spec 33138 30997 33139
subst 31711 31813 31720 33135 33140
subst 31711 31720 31617 31811 33141
refl 31707
law 33143
subst 31710 31706 31617 33142 33144
+ 31006 1
+ 25389 33136
= 33146 33147
spec 27483 30978 27484
spec 33148 30997 33149
subst 31609 31707 31618 33145 33150
subst 31609 31618 31515 31705 33151
refl 31605
law 33153
subst 31608 31604 31515 33152 33154
+ 31007 1
+ 25389 33146
= 33156 33157
spec 27483 30979 27484
spec 33158 30997 33159
subst 31507 31605 31516 33155 33160
subst 31507 31516 31413 31603 33161
refl 31503
law 33163
subst 31506 31502 31413 33162 33164
+ 31008 1
+ 25386 33156
= 33166 33167
spec 27508 30980 27509
spec 33168 30997 33169
subst 31405 31503 31414 33165 33170
subst 31405 31414 31299 31501 33171
refl 31401
law 33173
subst 31404 31400 31299 33172 33174
+ 31009 1
+ 25386 33166
= 33176 33177
spec 27508 30981 27509
spec 33178 30997 33179
subst 31291 31401 31300 33175 33180
subst 31291 31300 31245 31399 33181
refl 31287
law 33183
subst 31290 31286 31245 33182 33184
+ 31010 1
+ 814 33176
= 33186 33187
spec 3716 30982 3717
spec 33188 30997 33189
subst 31241 31287 31246 33185 33190
subst 31241 31246 31195 31285 33191
refl 31237
law 33193
subst 31240 31236 31195 33192 33194
+ 31011 1
+ 814 33186
= 33196 33197
spec 3716 30983 3717
spec 33198 30997 33199
subst 31191 31237 31196 33195 33200
subst 31191 31196 31145 31235 33201
refl 31187
law 33203
subst 31190 31186 31145 33202 33204
+ 31012 1
+ 814 33196
= 33206 33207
spec 3716 30984 3717
spec 33208 30997 33209
subst 31141 31187 31146 33205 33210
subst 31141 31146 31095 31185 33211
refl 31137
law 33213
subst 31140 31136 31095 33212 33214
+ 31013 1
+ 814 33206
= 33216 33217
spec 3716 30985 3717
spec 33218 30997 33219
subst 31091 31137 31096 33215 33220
subst 31091 31096 31060 31135 33221
refl 31087
law 33223
subst 31090 31086 31060 33222 33224
+ 31014 1
+ 25411 33216
= 33226 33227
spec 28015 30986 28016
spec 33228 30997 33229
subst 31058 31087 31061 33225 33230
subst 31058 31061 31034 31085 33231
refl 31054
law 33233
subst 31057 31053 31034 33232 33234
+ 31015 1
+ 811 33226
= 33236 33237
spec 3670 30987 3671
spec 33238 30997 33239
subst 31032 31054 31035 33235 33240
subst 31032 31035 25306 31052 33241
refl 31028
law 33243
subst 31031 31027 25306 33242 33244
+ 31016 1
+ 809 33236
= 33246 33247
spec 3687 30988 3688
spec 33248 30997 33249
subst 31026 31028 25307 33245 33250
* 25333 698
* 25330 711
+ 33252 33253
+ 30989 33254
+ 31016 25257
= 33256 33246
= 25257 1
+ 25264 25264
+ 594 33259
+ 594 33260
+ 590 33261
+ 590 33262
+ 11753 33263
+ 25383 25383
+ 770 33265
+ 770 33266
+ 767 33267
+ 767 33268
+ 11761 33269
= 33270 1
+ 11752 33263
+ 582 33272
+ 11760 33269
+ 763 33274
= 33275 843
= 33274 1
+ 9394 33263
+ 582 33278
+ 9423 33269
+ 763 33280
= 33281 843
= 33280 1
+ 25264 9393
+ 25264 33284
+ 594 33285
+ 594 33286
+ 590 33287
+ 590 33288
+ 604 33289
+ 25383 9422
+ 25383 33291
+ 770 33292
+ 770 33293
+ 767 33294
+ 767 33295
+ 782 33296
= 33297 1
+ 604 33288
+ 590 33299
+ 782 33295
+ 767 33301
= 33302 922
= 33301 1
+ 604 33287
+ 590 33305
+ 782 33294
+ 767 33307
= 33308 922
= 33307 1
+ 604 33286
+ 594 33311
+ 782 33293
+ 770 33313
= 33314 1052
= 33313 1
+ 604 33285
+ 594 33317
+ 782 33292
+ 770 33319
= 33320 1052
= 33319 1
+ 604 33284
+ 25264 33323
+ 782 33291
+ 25383 33325
= 33326 25786
spec 28930 9393 28931
refl 33324
law 33329
subst 33327 33323 30990 33328 33330
spec 28930 33284 28931
subst 33322 33324 30991 33331 33332
refl 33318
law 33334
subst 33321 33317 30991 33333 33335
spec 7881 33285 7882
subst 33316 33318 30992 33336 33337
refl 33312
law 33339
subst 33315 33311 30992 33338 33340
spec 7881 33286 7882
subst 33310 33312 30993 33341 33342
refl 33306
law 33344
subst 33309 33305 30993 33343 33345
spec 7890 33287 7891
subst 33304 33306 30994 33346 33347
refl 33300
law 33349
subst 33303 33299 30994 33348 33350
spec 7890 33288 7891
subst 33298 33300 30995 33351 33352
+ 9393 33263
+ 604 33354
+ 9422 33269
+ 782 33356
= 33357 1878
= 33356 1
+ 25264 728
+ 25264 33360
+ 594 33361
+ 594 33362
+ 590 33363
+ 590 33364
+ 604 33365
+ 25383 789
+ 25383 33367
+ 770 33368
+ 770 33369
+ 767 33370
+ 767 33371
+ 782 33372
= 33373 1
+ 604 33364
+ 590 33375
+ 782 33371
+ 767 33377
= 33378 922
= 33377 1
+ 604 33363
+ 590 33381
+ 782 33370
+ 767 33383
= 33384 922
= 33383 1
+ 604 33362
+ 594 33387
+ 782 33369
+ 770 33389
= 33390 1052
= 33389 1
+ 604 33361
+ 594 33393
+ 782 33368
+ 770 33395
= 33396 1052
= 33395 1
+ 604 33360
+ 25264 33399
+ 782 33367
+ 25383 33401
= 33402 25786
spec 28930 728 28931
refl 33400
law 33405
subst 33403 33399 33284 33404 33406
spec 28930 33360 28931
subst 33398 33400 33285 33407 33408
refl 33394
law 33410
subst 33397 33393 33285 33409 33411
spec 7881 33361 7882
subst 33392 33394 33286 33412 33413
refl 33388
law 33415
subst 33391 33387 33286 33414 33416
spec 7881 33362 7882
subst 33386 33388 33287 33417 33418
refl 33382
law 33420
subst 33385 33381 33287 33419 33421
spec 7890 33363 7891
subst 33380 33382 33288 33422 33423
refl 33376
law 33425
subst 33379 33375 33288 33424 33426
spec 7890 33364 7891
subst 33374 33376 33289 33427 33428
+ 728 33263
+ 604 33430
+ 789 33269
+ 782 33432
= 33433 1878
= 33432 1
+ 25264 616
+ 25264 33436
+ 594 33437
+ 594 33438
+ 590 33439
+ 590 33440
+ 616 33441
+ 25383 788
+ 25383 33443
+ 770 33444
+ 770 33445
+ 767 33446
+ 767 33447
+ 788 33448
= 33449 1
+ 616 33440
+ 590 33451
+ 788 33447
+ 767 33453
= 33454 922
= 33453 1
+ 616 33439
+ 590 33457
+ 788 33446
+ 767 33459
= 33460 922
= 33459 1
+ 616 33438
+ 594 33463
+ 788 33445
+ 770 33465
= 33466 1052
= 33465 1
+ 616 33437
+ 594 33469
+ 788 33444
+ 770 33471
= 33472 1052
= 33471 1
+ 616 33436
+ 25264 33475
+ 788 33443
+ 25383 33477
= 33478 25786
spec 29284 616 29285
refl 33476
law 33481
subst 33479 33475 33360 33480 33482
spec 29284 33436 29285
subst 33474 33476 33361 33483 33484
refl 33470
law 33486
subst 33473 33469 33361 33485 33487
spec 11988 33437 11989
subst 33468 33470 33362 33488 33489
refl 33464
law 33491
subst 33467 33463 33362 33490 33492
spec 11988 33438 11989
subst 33462 33464 33363 33493 33494
refl 33458
law 33496
subst 33461 33457 33363 33495 33497
spec 12002 33439 12003
subst 33456 33458 33364 33498 33499
refl 33452
law 33501
subst 33455 33451 33364 33500 33502
spec 12002 33440 12003
subst 33450 33452 33365 33503 33504
+ 616 33263
+ 616 33506
+ 788 33269
+ 788 33508
= 33509 2722
= 33508 1
+ 616 33262
+ 590 33512
+ 788 33268
+ 767 33514
= 33515 922
= 33514 1
+ 616 33261
+ 590 33518
+ 788 33267
+ 767 33520
= 33521 922
= 33520 1
+ 616 33260
+ 594 33524
+ 788 33266
+ 770 33526
= 33527 1052
= 33526 1
+ 616 33259
+ 594 33530
+ 788 33265
+ 770 33532
= 33533 1052
= 33532 1
+ 616 25264
+ 25264 33536
+ 788 25383
+ 25383 33538
= 33539 25786
spec 12047 25264 12048
refl 33537
law 33542
subst 33540 33536 33436 33541 33543
spec 29284 25264 29285
subst 33535 33537 33437 33544 33545
refl 33531
law 33547
subst 33534 33530 33437 33546 33548
spec 11988 33259 11989
subst 33529 33531 33438 33549 33550
refl 33525
law 33552
subst 33528 33524 33438 33551 33553
spec 11988 33260 11989
subst 33523 33525 33439 33554 33555
refl 33519
law 33557
subst 33522 33518 33439 33556 33558
spec 12002 33261 12003
subst 33517 33519 33440 33559 33560
refl 33513
law 33562
subst 33516 33512 33440 33561 33563
spec 12002 33262 12003
subst 33511 33513 33441 33564 33565
refl 33507
law 33567
subst 33510 33506 33441 33566 33568
spec 2936 33263 2942
subst 33435 33507 33442 33569 33570
subst 33435 33442 33365 33505 33571
refl 33431
law 33573
subst 33434 33430 33365 33572 33574
spec 12086 33263 12087
subst 33359 33431 33366 33575 33576
subst 33359 33366 33289 33429 33577
refl 33355
law 33579
subst 33358 33354 33289 33578 33580
spec 12096 33263 12097
subst 33283 33355 33290 33581 33582
subst 33283 33290 30995 33353 33583
refl 33279
law 33585
subst 33282 33278 30995 33584 33586
spec 12106 33263 12107
subst 33277 33279 30996 33587 33588
refl 33273
law 33590
subst 33276 33272 30996 33589 33591
spec 12115 33263 12116
subst 33271 33273 30997 33592 33593
+ 11753 33253
+ 11761 25256
= 33596 12113
= 25256 1
* 28079 3699
* 28082 3704
= 33600 1
+ 12126 33261
spec 12131 33261 12132
* 28078 3699
+ 12134 33604
* 28081 3704
+ 12137 33606
= 33607 1
+ 12126 33604
+ 12128 33606
= 33610 12129
= 33606 1
+ 12145 33259
spec 12150 33259 12151
* 267 3699
+ 12153 33615
* 266 3704
+ 12156 33617
= 33618 1
+ 12145 33615
+ 12147 33617
= 33621 12148
= 33617 1
* 267 3698
+ 33624 33624
* 266 3703
+ 33626 33626
= 33627 1
+ 25264 33624
+ 25383 33626
= 33630 25786
= 33626 1
* 1 28375
* 189 33633
* 5 28378
* 188 33635
= 33636 1
* 1 28382
* 5 28384
= 33639 56
refl 33638
law 33641
subst 33640 28382 25263 28410 33642
* 321 28375
spec 28515 28375 28516
* 224 28375
* 223 28378
= 33647 28418
refl 33646
law 33649
subst 33648 224 321 28521 33650
= 1 33647
spec 3861 28375 28526
subst 33652 33646 33634 33653 33650
subst 33637 33646 33644 33651 33654
subst 33637 33644 33638 33645 33655
subst 33637 33638 25264 33643 33656
* 189 3698
* 189 33658
* 188 3703
* 188 33660
= 33661 231
= 33660 1
* 1 28435
* 5 28437
= 33665 56
refl 33664
law 33667
subst 33666 28435 28375 28453 33668
* 321 3697
spec 28515 3697 28516
* 224 3697
* 223 3702
= 33673 3949
refl 33672
law 33675
subst 33674 224 321 28521 33676
= 1 33673
spec 3861 3697 28526
subst 33678 33672 33658 33679 33676
subst 33663 33672 33670 33677 33680
subst 33663 33670 33664 33671 33681
subst 33663 33664 33633 33669 33682
refl 33659
law 33684
subst 33662 33658 33633 33683 33685
spec 28364 3698 28365
subst 33632 33659 33634 33686 33687
subst 33632 33634 25264 33657 33688
refl 33629
law 33690
subst 33631 33624 25264 33689 33691
+ 1 33626
= 33627 33693
refl 33625
law 33695
subst 33694 33624 25264 33689 33696
subst 33628 33629 33259 33692 33697
* 266 3994
+ 33626 28362
= 33699 33700
spec 28488 3698 28489
spec 33701 3698 33702
subst 33623 33625 33259 33698 33703
refl 33620
law 33705
subst 33622 33615 33259 33704 33706
+ 1 33617
= 33618 33708
refl 33616
law 33710
subst 33709 12153 12145 12306 33711
subst 33619 33620 33613 33707 33712
spec 28618 3699 28619
subst 33612 33616 33613 33713 33714
subst 33612 33613 33261 33614 33715
refl 33609
law 33717
subst 33611 33604 33261 33716 33718
+ 1 33606
= 33607 33720
refl 33605
law 33722
subst 33721 12134 12126 12412 33723
subst 33608 33609 33602 33719 33724
spec 28634 3699 28635
subst 33601 33605 33602 33725 33726
subst 33601 33602 33263 33603 33727
* 28079 711
* 28082 570
= 33730 28632
refl 33729
law 33732
subst 33731 711 3699 4177 33733
= 25256 4181
refl 33253
law 33736
subst 33735 25330 28079 28693 33737
subst 33598 33729 33599 33734 33738
subst 33598 33599 33263 33728 33739
refl 33595
law 33741
subst 33597 33253 33263 33740 33742
+ 1 25256
= 25257 33744
= 25255 1
= 25255 5958
refl 33252
law 33748
subst 33747 25333 3696 28066 33749
subst 33746 12671 12438 12676 33750
subst 33746 12438 11753 12670 33751
refl 33254
law 33753
subst 33745 33252 11753 33752 33754
subst 33258 33595 33264 33743 33755
subst 33258 33264 30997 33594 33756
refl 33255
law 33758
subst 33257 33254 30997 33757 33759
+ 1 25257
= 25258 33761
* 25311 25311
* 25309 25309
+ 33763 33764
* 25325 25316
* 25321 25319
+ 33766 33767
+ 33765 33768
= 25254 1
+ 25273 25275
+ 25273 33771
+ 605 33772
+ 603 33773
+ 25267 33774
+ 25267 33775
+ 592 33776
+ 592 33777
+ 592 33778
+ 592 33779
+ 585 33780
+ 578 33781
+ 25272 12713
+ 25272 33783
+ 25271 33784
+ 25270 33785
+ 25270 33786
+ 25262 33787
+ 33782 33788
+ 25391 25414
+ 25391 33790
+ 816 33791
+ 815 33792
+ 25386 33793
+ 25386 33794
+ 814 33795
+ 814 33796
+ 814 33797
+ 814 33798
+ 811 33799
+ 809 33800
+ 25390 12733
+ 25390 33802
+ 25412 33803
+ 25389 33804
+ 25389 33805
+ 25411 33806
+ 33801 33807
= 33808 1
+ 33781 33788
+ 578 33810
+ 33800 33807
+ 809 33812
= 33813 841
= 33812 1
+ 33780 33788
+ 585 33816
+ 33799 33807
+ 811 33818
= 33819 918
= 33818 1
+ 25262 30985
+ 592 33822
+ 814 25492
+ 25411 1037
= 33824 33825
spec 9542 25262 9543
spec 33826 30985 33827
+ 33779 33788
+ 592 33829
+ 33798 33807
+ 814 33831
= 33832 1037
= 33831 1
+ 25262 30984
+ 592 33835
spec 33826 30984 33827
+ 33778 33788
+ 592 33838
+ 33797 33807
+ 814 33840
= 33841 1037
= 33840 1
+ 25262 30983
+ 592 33844
spec 33826 30983 33827
+ 33777 33788
+ 592 33847
+ 33796 33807
+ 814 33849
= 33850 1037
= 33849 1
+ 25262 30982
+ 592 33853
spec 33826 30982 33827
+ 33776 33788
+ 592 33856
+ 33795 33807
+ 814 33858
= 33859 1037
= 33858 1
+ 25262 30981
+ 25267 33862
spec 26025 30981 26026
+ 33775 33788
+ 25267 33865
+ 33794 33807
+ 25386 33867
= 33868 25991
= 33867 1
+ 25262 30980
+ 25267 33871
spec 26025 30980 26026
+ 33774 33788
+ 25267 33874
+ 33793 33807
+ 25386 33876
= 33877 25991
= 33876 1
+ 25270 30977
+ 25270 33880
+ 25262 33881
+ 603 33882
+ 25389 31004
+ 25389 33884
+ 25411 33885
+ 815 33886
= 33887 1
+ 603 33881
+ 25262 33889
+ 815 33885
+ 25411 33891
= 33892 25492
= 33891 1
+ 603 33880
+ 25270 33895
+ 815 33884
+ 25389 33897
= 33898 26195
+ 815 26195
+ 25389 1876
= 33900 33901
spec 3244 25270 3245
spec 33902 30977 33903
refl 33896
law 33905
subst 33899 33895 30979 33904 33906
spec 33902 33880 33903
subst 33894 33896 30980 33907 33908
refl 33890
law 33910
subst 33893 33889 30980 33909 33911
spec 28116 33881 28117
subst 33888 33890 33871 33912 33913
+ 33773 33788
+ 603 33915
+ 33792 33807
+ 815 33917
= 33918 1876
= 33917 1
+ 25270 30976
+ 25270 33921
+ 25262 33922
+ 605 33923
+ 25389 31003
+ 25389 33925
+ 25411 33926
+ 816 33927
= 33928 1
+ 605 33922
+ 25262 33930
+ 816 33926
+ 25411 33932
= 33933 25492
= 33932 1
+ 605 33921
+ 25270 33936
+ 816 33925
+ 25389 33938
= 33939 26195
+ 816 26195
+ 25389 2125
= 33941 33942
spec 3305 25270 3306
spec 33943 30976 33944
refl 33937
law 33946
subst 33940 33936 33880 33945 33947
spec 33943 33921 33944
subst 33935 33937 33881 33948 33949
refl 33931
law 33951
subst 33934 33930 33881 33950 33952
spec 28208 33922 28209
subst 33929 33931 33882 33953 33954
+ 33772 33788
+ 605 33956
+ 33791 33807
+ 816 33958
= 33959 2125
= 33958 1
+ 25272 30972
+ 25272 33962
+ 25271 33963
+ 25270 33964
+ 25270 33965
+ 25262 33966
+ 25273 33967
+ 25390 30999
+ 25390 33969
+ 25412 33970
+ 25389 33971
+ 25389 33972
+ 25411 33973
+ 25391 33974
= 33975 1
+ 25273 33966
+ 25262 33977
+ 25391 33973
+ 25411 33979
= 33980 25492
= 33979 1
+ 25273 33965
+ 25270 33983
+ 25391 33972
+ 25389 33985
= 33986 26195
= 33985 1
+ 25273 33964
+ 25270 33989
+ 25391 33971
+ 25389 33991
= 33992 26195
= 33991 1
+ 25273 33963
+ 25271 33995
+ 25391 33970
+ 25412 33997
= 33998 26630
= 33997 1
+ 25273 33962
+ 25272 34001
+ 25391 33969
+ 25390 34003
= 34004 26632
+ 25391 26632
+ 25390 26924
= 34006 34007
spec 26932 25272 26933
spec 34008 30972 34009
refl 34002
law 34011
subst 34005 34001 30974 34010 34012
spec 34008 33962 34009
subst 34000 34002 30975 34013 34014
refl 33996
law 34016
subst 33999 33995 30975 34015 34017
spec 26926 33963 26934
subst 33994 33996 30976 34018 34019
refl 33990
law 34021
subst 33993 33989 30976 34020 34022
+ 25391 26195
+ 25389 26924
= 34024 34025
spec 26932 25270 26933
spec 34026 33964 34027
subst 33988 33990 33921 34023 34028
refl 33984
law 34030
subst 33987 33983 33921 34029 34031
spec 34026 33965 34027
subst 33982 33984 33922 34032 34033
refl 33978
law 34035
subst 33981 33977 33922 34034 34036
spec 26983 33966 26984
subst 33976 33978 33923 34037 34038
+ 33771 33788
+ 25273 34040
+ 33790 33807
+ 25391 34042
= 34043 26924
= 34042 1
+ 25272 25368
+ 25272 34046
+ 25271 34047
+ 25270 34048
+ 25270 34049
+ 25262 34050
+ 25273 34051
+ 25390 25416
+ 25390 34053
+ 25412 34054
+ 25389 34055
+ 25389 34056
+ 25411 34057
+ 25391 34058
= 34059 1
+ 25273 34050
+ 25262 34061
+ 25391 34057
+ 25411 34063
= 34064 25492
= 34063 1
+ 25273 34049
+ 25270 34067
+ 25391 34056
+ 25389 34069
= 34070 26195
= 34069 1
+ 25273 34048
+ 25270 34073
+ 25391 34055
+ 25389 34075
= 34076 26195
= 34075 1
+ 25273 34047
+ 25271 34079
+ 25391 34054
+ 25412 34081
= 34082 26630
= 34081 1
+ 25273 34046
+ 25272 34085
+ 25391 34053
+ 25390 34087
= 34088 26632
spec 34008 25368 34009
refl 34086
law 34091
subst 34089 34085 33962 34090 34092
spec 34008 34046 34009
subst 34084 34086 33963 34093 34094
refl 34080
law 34096
subst 34083 34079 33963 34095 34097
spec 26926 34047 26934
subst 34078 34080 33964 34098 34099
refl 34074
law 34101
subst 34077 34073 33964 34100 34102
spec 34026 34048 34027
subst 34072 34074 33965 34103 34104
refl 34068
law 34106
subst 34071 34067 33965 34105 34107
spec 34026 34049 34027
subst 34066 34068 33966 34108 34109
refl 34062
law 34111
subst 34065 34061 33966 34110 34112
spec 26983 34050 26984
subst 34060 34062 33967 34113 34114
+ 25275 33788
+ 25273 34116
+ 25414 33807
+ 25391 34118
= 34119 26924
= 34118 1
+ 25275 33787
+ 25262 34122
+ 25414 33806
+ 25411 34124
= 34125 25492
= 34124 1
+ 25275 33786
+ 25270 34128
+ 25414 33805
+ 25389 34130
= 34131 26195
= 34130 1
+ 25275 33785
+ 25270 34134
+ 25414 33804
+ 25389 34136
= 34137 26195
= 34136 1
+ 25275 33784
+ 25271 34140
+ 25414 33803
+ 25412 34142
= 34143 26630
= 34142 1
+ 25275 33783
+ 25272 34146
+ 25414 33802
+ 25390 34148
= 34149 26632
= 34148 1
+ 25275 12713
+ 25272 34152
+ 25414 12733
+ 25390 34154
= 34155 26632
= 34154 1
+ 25275 619
+ 612 34158
+ 25414 824
+ 821 34160
= 34161 2720
spec 27920 619 27921
refl 34159
law 34164
subst 34162 34158 25276 34163 34165
+ 25414 2720
+ 821 27918
= 34167 34168
spec 27933 612 27934
spec 34169 619 34170
subst 34157 34159 25368 34166 34171
refl 34153
law 34173
subst 34156 34152 25368 34172 34174
+ 25414 26632
+ 25390 27918
= 34176 34177
spec 27933 25272 27934
spec 34178 12713 34179
subst 34151 34153 34046 34175 34180
refl 34147
law 34182
subst 34150 34146 34046 34181 34183
spec 34178 33783 34179
subst 34145 34147 34047 34184 34185
refl 34141
law 34187
subst 34144 34140 34047 34186 34188
+ 25414 26630
+ 25412 27918
= 34190 34191
spec 27933 25271 27934
spec 34192 33784 34193
subst 34139 34141 34048 34189 34194
refl 34135
law 34196
subst 34138 34134 34048 34195 34197
+ 25414 26195
+ 25389 27918
= 34199 34200
spec 27933 25270 27934
spec 34201 33785 34202
subst 34133 34135 34049 34198 34203
refl 34129
law 34205
subst 34132 34128 34049 34204 34206
spec 34201 33786 34202
subst 34127 34129 34050 34207 34208
refl 34123
law 34210
subst 34126 34122 34050 34209 34211
+ 25414 25492
+ 25411 27918
= 34213 34214
spec 27933 25262 27934
spec 34215 33787 34216
subst 34121 34123 34051 34212 34217
refl 34117
law 34219
subst 34120 34116 34051 34218 34220
+ 33790 1
+ 25391 27918
= 34222 34223
spec 27413 25275 27414
spec 34224 33788 34225
subst 34045 34117 34052 34221 34226
subst 34045 34052 33967 34115 34227
refl 34041
law 34229
subst 34044 34040 33967 34228 34230
+ 33791 1
+ 25391 34222
= 34232 34233
spec 27413 33771 27414
spec 34234 33788 34235
subst 33961 34041 33968 34231 34236
subst 33961 33968 33923 34039 34237
refl 33957
law 34239
subst 33960 33956 33923 34238 34240
+ 33792 1
+ 816 34232
= 34242 34243
spec 3620 33772 3621
spec 34244 33788 34245
subst 33920 33957 33924 34241 34246
subst 33920 33924 33882 33955 34247
refl 33916
law 34249
subst 33919 33915 33882 34248 34250
+ 33793 1
+ 815 34242
= 34252 34253
spec 3635 33773 3636
spec 34254 33788 34255
subst 33879 33916 33883 34251 34256
subst 33879 33883 33871 33914 34257
refl 33875
law 34259
subst 33878 33874 33871 34258 34260
+ 33794 1
+ 25386 34252
= 34262 34263
spec 27508 33774 27509
spec 34264 33788 34265
subst 33870 33875 33872 34261 34266
subst 33870 33872 33862 33873 34267
refl 33866
law 34269
subst 33869 33865 33862 34268 34270
+ 33795 1
+ 25386 34262
= 34272 34273
spec 27508 33775 27509
spec 34274 33788 34275
subst 33861 33866 33863 34271 34276
subst 33861 33863 33853 33864 34277
refl 33857
law 34279
subst 33860 33856 33853 34278 34280
+ 33796 1
+ 814 34272
= 34282 34283
spec 3716 33776 3717
spec 34284 33788 34285
subst 33852 33857 33854 34281 34286
subst 33852 33854 33844 33855 34287
refl 33848
law 34289
subst 33851 33847 33844 34288 34290
+ 33797 1
+ 814 34282
= 34292 34293
spec 3716 33777 3717
spec 34294 33788 34295
subst 33843 33848 33845 34291 34296
subst 33843 33845 33835 33846 34297
refl 33839
law 34299
subst 33842 33838 33835 34298 34300
+ 33798 1
+ 814 34292
= 34302 34303
spec 3716 33778 3717
spec 34304 33788 34305
subst 33834 33839 33836 34301 34306
subst 33834 33836 33822 33837 34307
refl 33830
law 34309
subst 33833 33829 33822 34308 34310
+ 33799 1
+ 814 34302
= 34312 34313
spec 3716 33779 3717
spec 34314 33788 34315
subst 33821 33830 33823 34311 34316
subst 33821 33823 30987 33828 34317
refl 33817
law 34319
subst 33820 33816 30987 34318 34320
+ 33800 1
+ 811 34312
= 34322 34323
spec 3670 33780 3671
spec 34324 33788 34325
subst 33815 33817 30988 34321 34326
refl 33811
law 34328
subst 33814 33810 30988 34327 34329
+ 33801 1
+ 809 34322
= 34331 34332
spec 3687 33781 3688
spec 34333 33788 34334
subst 33809 33811 30989 34330 34335
+ 33782 33768
+ 33801 25253
= 34338 34331
= 25253 1
+ 25270 619
+ 25270 34341
+ 25262 34342
+ 25272 612
+ 25272 34344
+ 25271 34345
+ 34343 34346
+ 25389 824
+ 25389 34348
+ 25411 34349
+ 25390 821
+ 25390 34351
+ 25412 34352
+ 34350 34353
= 34354 1
+ 34342 34346
+ 25262 34356
+ 34349 34353
+ 25411 34358
= 34359 25492
= 34358 1
+ 34341 34346
+ 25270 34362
+ 34348 34353
+ 25389 34364
= 34365 26195
= 34364 1
+ 619 34346
+ 25270 34368
+ 824 34353
+ 25389 34370
= 34371 26195
= 34370 1
+ 619 34345
+ 25271 34374
+ 824 34352
+ 25412 34376
= 34377 26630
= 34376 1
+ 619 34344
+ 25272 34380
+ 824 34351
+ 25390 34382
= 34383 26632
= 34382 1
+ 25272 13423
+ 25390 13425
= 34387 26632
refl 34386
law 34389
subst 34388 13423 12713 13431 34390
+ 824 26632
+ 25390 3484
= 34392 34393
spec 3494 25272 3495
spec 34394 612 34395
subst 34385 34386 33783 34391 34396
refl 34381
law 34398
subst 34384 34380 33783 34397 34399
spec 34394 34344 34395
subst 34379 34381 33784 34400 34401
refl 34375
law 34403
subst 34378 34374 33784 34402 34404
spec 28224 34345 28225
subst 34373 34375 33785 34405 34406
refl 34369
law 34408
subst 34372 34368 33785 34407 34409
+ 34348 1
+ 25389 3484
= 34411 34412
spec 27483 619 27484
spec 34413 34346 34414
subst 34367 34369 33786 34410 34415
refl 34363
law 34417
subst 34366 34362 33786 34416 34418
+ 34349 1
+ 25389 34411
= 34420 34421
spec 27483 34341 27484
spec 34422 34346 34423
subst 34361 34363 33787 34419 34424
refl 34357
law 34426
subst 34360 34356 33787 34425 34427
+ 34350 1
+ 25411 34420
= 34429 34430
spec 28015 34342 28016
spec 34431 34346 34432
subst 34355 34357 33788 34428 34433
+ 34343 33767
+ 34350 25252
= 34436 34429
= 25252 1
* 29761 29321
* 29763 29324
= 34440 1
+ 25271 25272
+ 34442 34344
+ 25412 25390
+ 34444 1
= 34445 26633
spec 27977 25272 27978
spec 34446 34344 34447
* 28375 29321
* 5460 29321
+ 34449 34450
* 28378 29324
* 5463 29324
+ 34452 34453
= 34454 1
+ 34442 34450
+ 34444 34453
= 34457 34445
= 34453 1
* 5460 3873
+ 34460 13507
* 5463 17965
+ 34462 13510
= 34463 1
+ 25272 13507
+ 25390 13510
= 34466 26632
refl 34465
law 34468
subst 34467 13507 612 13536 34469
= 34463 13540
= 34462 1
* 609 3873
* 99 34473
* 818 17965
* 114 34475
= 34476 520
= 34475 1
* 114 28375
* 197 28378
= 34480 1
* 3751 7531
spec 3756 7531 3762
* 3764 7531
* 234 25380
= 34485 28396
refl 34484
law 34487
subst 34486 3764 3751 3771 34488
= 1 34485
spec 3778 7531 3784
subst 34490 34484 34479 34491 34488
subst 34481 34484 34482 34489 34492
subst 34481 34482 30790 34483 34493
* 114 29399
* 197 29401
= 34496 494
refl 34495
law 34498
subst 34497 29399 28375 29426 34499
spec 4278 3873 4279
subst 34478 34495 34479 34500 34501
subst 34478 34479 30790 34494 34502
refl 34474
law 34504
subst 34477 34473 30790 34503 34505
spec 7402 3873 7403
subst 34472 34474 30791 34506 34507
subst 34472 30791 25272 30807 34508
refl 34461
law 34510
subst 34471 34460 25272 34509 34511
subst 34464 34465 34344 34470 34512
* 5463 29443
+ 34462 7400
= 34514 34515
spec 7492 3873 7493
spec 34516 382 34517
subst 34459 34461 34344 34513 34518
refl 34456
law 34520
subst 34458 34450 34344 34519 34521
+ 1 34453
= 34454 34523
= 34452 1
* 28375 3873
* 28375 382
+ 34526 34527
* 28378 17965
* 28378 4201
+ 34529 34530
= 34531 1
+ 25271 34527
+ 25412 34530
= 34534 26630
= 34530 1
* 5 29467
* 17 29469
= 34538 67
refl 34537
law 34540
subst 34539 29467 25266 29533 34541
spec 29962 382 29963
subst 34536 34537 25272 34542 34543
refl 34533
law 34545
subst 34535 34527 25272 34544 34546
+ 1 34530
= 34531 34548
= 34529 1
* 5 29549
* 17 29551
= 34552 67
refl 34551
law 34554
subst 34553 29549 25263 29563 34555
spec 29962 3873 29963
subst 34550 34551 25271 34556 34557
refl 34528
law 34559
subst 34549 34526 25271 34558 34560
subst 34532 34533 34442 34547 34561
* 28378 29443
+ 34529 29960
= 34563 34564
spec 30023 3873 30024
spec 34565 382 34566
subst 34525 34528 34442 34562 34567
refl 34451
law 34569
subst 34524 34449 34442 34568 34570
subst 34455 34456 34443 34522 34571
spec 30034 29321 30041
subst 34441 34451 34443 34572 34573
subst 34441 34443 34346 34448 34574
* 29761 25319
* 29763 25245
= 34577 30032
refl 34576
law 34579
subst 34578 25319 29321 29634 34580
= 25252 29638
refl 33767
law 34583
subst 34582 25321 29761 30106 34584
subst 34438 34576 34439 34581 34585
subst 34438 34439 34346 34575 34586
refl 34435
law 34588
subst 34437 33767 34346 34587 34589
+ 1 25252
= 25253 34591
= 25248 1
* 29320 29662
* 29323 29664
= 34595 1
+ 25262 25270
+ 34597 34341
+ 25411 25389
+ 34599 1
= 34600 26228
spec 28015 25270 28016
spec 34601 34341 34602
* 28499 29662
* 4961 29662
+ 34604 34605
* 28502 29664
* 4964 29664
+ 34607 34608
= 34609 1
+ 34597 34605
+ 34599 34608
= 34612 34600
= 34608 1
* 4961 321
+ 34615 13686
* 4964 4706
+ 34617 13689
= 34618 1
+ 25270 13686
+ 25389 13689
= 34621 26195
refl 34620
law 34623
subst 34622 13686 619 13715 34624
= 34618 13719
= 34617 1
* 613 321
* 99 34628
* 785 4706
* 114 34630
= 34631 520
= 34630 1
* 197 28499
* 189 28502
= 34635 1
* 325 7531
spec 3876 7531 3877
* 494 7531
* 230 25380
= 34640 28396
refl 34639
law 34642
subst 34641 494 325 3883 34643
= 1 34640
spec 3781 7531 3888
subst 34645 34639 34634 34646 34643
subst 34636 34639 34637 34644 34647
subst 34636 34637 30846 34638 34648
* 197 29667
* 189 29669
= 34651 224
refl 34650
law 34653
subst 34652 29667 28499 29700 34654
spec 3970 321 3971
subst 34633 34650 34634 34655 34656
subst 34633 34634 30846 34649 34657
refl 34629
law 34659
subst 34632 34628 30846 34658 34660
spec 6809 321 6810
subst 34627 34629 30847 34661 34662
subst 34627 30847 25270 30863 34663
refl 34616
law 34665
subst 34626 34615 25270 34664 34666
subst 34619 34620 34341 34625 34667
* 4964 29705
+ 34617 6807
= 34669 34670
spec 6925 321 6926
spec 34671 4974 34672
subst 34614 34616 34341 34668 34673
refl 34611
law 34675
subst 34613 34605 34341 34674 34676
+ 1 34608
= 34609 34678
= 34607 1
* 28499 321
* 28499 4974
+ 34681 34682
* 28502 4706
* 28502 4976
+ 34684 34685
= 34686 1
+ 25262 34682
+ 25411 34685
= 34689 25492
= 34685 1
* 1 29894
* 5 29896
= 34693 56
refl 34692
law 34695
subst 34694 29894 25269 29956 34696
spec 29539 4974 29540
subst 34691 34692 25270 34697 34698
refl 34688
law 34700
subst 34690 34682 25270 34699 34701
+ 1 34685
= 34686 34703
= 34684 1
* 1 29989
* 5 29991
= 34707 56
refl 34706
law 34709
subst 34708 29989 25261 30003 34710
spec 29539 321 29540
subst 34705 34706 25262 34711 34712
refl 34683
law 34714
subst 34704 34681 25262 34713 34715
subst 34687 34688 34597 34702 34716
* 28502 29705
+ 34684 29537
= 34718 34719
spec 29582 321 29583
spec 34720 4974 34721
subst 34680 34683 34597 34717 34722
refl 34606
law 34724
subst 34679 34604 34597 34723 34725
subst 34610 34611 34598 34677 34726
spec 29593 29662 29600
subst 34596 34606 34598 34727 34728
subst 34596 34598 34343 34603 34729
* 29320 25316
* 29323 25243
= 34732 29591
refl 34731
law 34734
subst 34733 25316 29662 29740 34735
= 25248 30051
refl 33766
law 34738
subst 34737 25325 29320 29749 34739
subst 34593 34731 34594 34736 34740
subst 34593 34594 34343 34730 34741
refl 33768
law 34743
subst 34592 33766 34343 34742 34744
subst 34340 34435 34347 34590 34745
subst 34340 34347 33788 34434 34746
refl 34337
law 34748
subst 34339 33768 33788 34747 34749
+ 1 25253
= 25254 34751
= 25242 1
+ 25267 33773
+ 25267 34754
+ 592 34755
+ 592 34756
+ 578 34757
+ 24575 34758
+ 25386 33792
+ 25386 34760
+ 814 34761
+ 814 34762
+ 809 34763
+ 24584 34764
= 34765 1
+ 578 33780
+ 585 34767
spec 13873 33780 13874
+ 24574 34758
+ 585 34770
+ 24583 34764
+ 811 34772
= 34773 918
= 34772 1
+ 578 33779
+ 592 34776
spec 13886 33779 13887
+ 24573 34758
+ 592 34779
+ 24582 34764
+ 814 34781
= 34782 1037
= 34781 1
+ 578 33778
+ 592 34785
spec 13886 33778 13887
+ 603 34758
+ 592 34788
+ 815 34764
+ 814 34790
= 34791 1037
= 34790 1
+ 603 34757
+ 578 34794
+ 815 34763
+ 809 34796
= 34797 841
= 34796 1
+ 603 34756
+ 592 34800
+ 815 34762
+ 814 34802
= 34803 1037
= 34802 1
+ 603 34755
+ 592 34806
+ 815 34761
+ 814 34808
= 34809 1037
= 34808 1
+ 603 34754
+ 25267 34812
+ 815 34760
+ 25386 34814
= 34815 25991
+ 815 25991
+ 25386 1876
= 34817 34818
spec 3244 25267 3245
spec 34819 33773 34820
refl 34813
law 34822
subst 34816 34812 33775 34821 34823
spec 34819 34754 34820
subst 34811 34813 33776 34824 34825
refl 34807
law 34827
subst 34810 34806 33776 34826 34828
spec 3238 34755 3246
subst 34805 34807 33777 34829 34830
refl 34801
law 34832
subst 34804 34800 33777 34831 34833
spec 3238 34756 3246
subst 34799 34801 33778 34834 34835
refl 34795
law 34837
subst 34798 34794 33778 34836 34838
spec 14009 34757 14010
subst 34793 34795 34785 34839 34840
refl 34789
law 34842
subst 34792 34788 34785 34841 34843
spec 24671 34758 24672
subst 34784 34789 34786 34844 34845
subst 34784 34786 34776 34787 34846
refl 34780
law 34848
subst 34783 34779 34776 34847 34849
spec 24681 34758 24682
subst 34775 34780 34777 34850 34851
subst 34775 34777 34767 34778 34852
refl 34771
law 34854
subst 34774 34770 34767 34853 34855
spec 24691 34758 24692
subst 34766 34771 34768 34856 34857
subst 34766 34768 33782 34769 34858
+ 24575 33764
+ 24584 25241
= 34861 24689
= 25241 1
* 30395 30395
* 30398 30398
= 34865 1
+ 592 25267
+ 578 34867
+ 592 34754
+ 34868 34869
+ 814 25386
+ 809 34871
+ 814 34760
+ 34872 34873
= 34874 1
+ 34867 34869
+ 578 34876
+ 34871 34873
+ 809 34878
= 34879 841
= 34878 1
+ 25267 34869
+ 592 34882
+ 25386 34873
+ 814 34884
= 34885 1037
spec 25993 34754 26003
refl 34883
law 34888
subst 34886 34882 34756 34887 34889
+ 34871 1
= 34891 25992
spec 3716 25267 3717
spec 34892 34869 34893
subst 34881 34883 34757 34890 34894
refl 34877
law 34896
subst 34880 34876 34757 34895 34897
+ 34872 1
+ 809 34891
= 34899 34900
spec 3687 34867 3688
spec 34901 34869 34902
subst 34875 34877 34758 34898 34903
* 4640 30395
* 30394 30395
+ 34905 34906
* 8036 30398
* 30397 30398
+ 34908 34909
= 34910 1
+ 34868 34906
+ 34872 34909
= 34913 34899
= 34909 1
+ 605 25273
+ 592 34916
+ 25267 33771
+ 34917 34918
+ 816 25391
+ 814 34920
+ 25386 33790
+ 34921 34922
= 34923 1
+ 34916 34918
+ 592 34925
+ 34920 34922
+ 814 34927
= 34928 1037
= 34927 1
+ 25267 33772
+ 605 34931
+ 816 25991
+ 25386 2125
= 34933 34934
spec 3305 25267 3306
spec 34935 33772 34936
+ 25273 34918
+ 605 34938
+ 25391 34922
+ 816 34940
= 34941 2125
spec 29236 33771 29237
refl 34939
law 34944
subst 34942 34938 34931 34943 34945
+ 34920 1
= 34947 26940
spec 3620 25273 3621
spec 34948 34918 34949
subst 34930 34939 34932 34946 34950
subst 34930 34932 34754 34937 34951
refl 34926
law 34953
subst 34929 34925 34754 34952 34954
+ 34921 1
+ 814 34947
= 34956 34957
spec 3716 34916 3717
spec 34958 34918 34959
subst 34924 34926 34869 34955 34960
* 8029 30395
* 18107 30395
+ 34962 34963
* 8037 30398
* 6962 30398
+ 34965 34966
= 34967 1
+ 34917 34963
+ 34921 34966
= 34970 34956
= 34966 1
* 18107 4640
* 18107 30394
+ 34973 34974
* 6962 8036
* 6962 30397
+ 34976 34977
= 34978 1
+ 25267 34974
+ 25386 34977
= 34981 25991
= 34977 1
* 18107 8029
+ 34984 28318
* 6962 8037
* 6962 6962
+ 34986 34987
= 34988 1
+ 25273 28318
+ 25391 34987
= 34991 26924
= 34987 1
subst 34993 28284 25275 28317 28319
refl 34990
law 34995
subst 34992 28318 25275 34994 34996
+ 1 34987
= 34988 34998
= 34986 1
* 189 8029
* 99 35001
* 188 8037
* 114 35003
= 35004 520
= 35003 1
* 5 29903
* 17 29905
= 35008 67
refl 35007
law 35010
subst 35009 29903 25268 29930 35011
* 3873 613
spec 28391 613 28392
* 230 613
* 215 785
= 35016 4984
refl 35015
law 35018
subst 35017 230 3873 28398 35019
= 1 35016
spec 28405 613 28406
subst 35021 35015 35001 35022 35019
subst 35006 35015 35013 35020 35023
subst 35006 35013 35007 35014 35024
subst 35006 35007 29358 35012 35025
refl 35002
law 35027
subst 35005 35001 29358 35026 35028
spec 28292 8029 28293
subst 35000 35002 29359 35029 35030
subst 35000 29359 25273 29376 35031
refl 34985
law 35033
subst 34999 34984 25273 35032 35034
subst 34989 34990 33771 34997 35035
* 6962 8595
+ 34986 28290
= 35037 35038
spec 30906 8029 30907
spec 35039 18107 35040
subst 34983 34985 33771 35036 35041
refl 34980
law 35043
subst 34982 34974 33771 35042 35044
+ 1 34977
= 34978 35046
= 34976 1
* 189 4640
* 99 35049
* 188 8036
* 114 35051
= 35052 520
= 35051 1
* 1 29476
* 5 29478
= 35056 56
refl 35055
law 35058
subst 35057 29476 25265 29503 35059
* 321 609
spec 28515 609 28516
* 224 609
* 223 818
= 35064 5481
refl 35063
law 35066
subst 35065 224 321 28521 35067
= 1 35064
spec 3861 609 28526
subst 35069 35063 35049 35070 35067
subst 35054 35063 35061 35068 35071
subst 35054 35061 35055 35062 35072
subst 35054 35055 29811 35060 35073
refl 35050
law 35075
subst 35053 35049 29811 35074 35076
spec 28292 4640 28293
subst 35048 35050 29812 35077 35078
subst 35048 29812 25267 29829 35079
refl 34975
law 35081
subst 35047 34973 25267 35080 35082
subst 34979 34980 34918 35045 35083
* 6962 8226
+ 34976 28290
= 35085 35086
spec 30906 4640 30907
spec 35087 30394 35088
subst 34972 34975 34918 35084 35089
refl 34969
law 35091
subst 34971 34963 34918 35090 35092
+ 1 34966
= 34967 35094
= 34965 1
* 8029 30394
+ 14253 35097
* 8037 30397
+ 14256 35099
= 35100 1
+ 592 35097
+ 814 35099
= 35103 1037
= 35099 1
* 8029 18107
+ 14254 35106
* 8037 6962
+ 14257 35108
= 35109 1
+ 605 35106
+ 816 35108
= 35112 2125
= 35108 1
* 5 30579
* 17 30581
= 35116 67
refl 35115
law 35118
subst 35117 30579 25269 30609 35119
spec 8994 18107 8995
subst 35114 35115 25273 35120 35121
refl 35111
law 35123
subst 35113 35106 25273 35122 35124
+ 1 35108
= 35109 35126
refl 35107
law 35128
subst 35127 14254 605 14271 35129
subst 35110 35111 34916 35125 35130
spec 24924 18107 24925
subst 35105 35107 34916 35131 35132
refl 35102
law 35134
subst 35104 35097 34916 35133 35135
+ 1 35099
= 35100 35137
refl 35098
law 35139
subst 35138 14253 592 14303 35140
subst 35101 35102 34917 35136 35141
spec 14310 30394 14311
subst 35096 35098 34917 35142 35143
refl 34964
law 35145
subst 35095 34962 34917 35144 35146
subst 34968 34969 34919 35093 35147
spec 30922 30395 30923
subst 34915 34964 34919 35148 35149
subst 34915 34919 34869 34961 35150
refl 34912
law 35152
subst 34914 34906 34869 35151 35153
+ 1 34909
= 34910 35155
= 34908 1
* 4640 30394
+ 14320 35158
* 8036 30397
+ 14323 35160
= 35161 1
+ 578 35158
+ 809 35160
= 35164 841
= 35160 1
* 4640 18107
+ 14321 35167
* 8036 6962
+ 14324 35169
= 35170 1
+ 592 35167
+ 814 35169
= 35173 1037
= 35169 1
* 1 30472
* 5 30474
= 35177 56
refl 35176
law 35179
subst 35178 30472 25266 30527 35180
spec 9229 18107 9230
subst 35175 35176 25267 35181 35182
refl 35172
law 35184
subst 35174 35167 25267 35183 35185
+ 1 35169
= 35170 35187
refl 35168
law 35189
subst 35188 14321 592 14338 35190
subst 35171 35172 34867 35186 35191
spec 24989 18107 24990
subst 35166 35168 34867 35192 35193
refl 35163
law 35195
subst 35165 35158 34867 35194 35196
+ 1 35160
= 35161 35198
refl 35159
law 35200
subst 35199 14320 578 14352 35201
subst 35162 35163 34868 35197 35202
spec 14359 30394 14360
subst 35157 35159 34868 35203 35204
refl 34907
law 35206
subst 35156 34905 34868 35205 35207
subst 34911 34912 34870 35154 35208
spec 30938 30395 30939
subst 34866 34907 34870 35209 35210
subst 34866 34870 34758 34904 35211
* 30395 25309
* 30398 25240
= 35214 30936
refl 35213
law 35216
subst 35215 25309 30395 30703 35217
= 25241 30707
refl 33764
law 35220
subst 35219 25309 30395 30703 35221
subst 34863 35213 34864 35218 35222
subst 34863 34864 34758 35212 35223
refl 34860
law 35225
subst 34862 33764 34758 35224 35226
+ 1 25241
= 25242 35228
= 25238 1
* 8701 25311
* 8703 25237
= 35232 20340
refl 35231
law 35234
subst 35233 25311 8701 30728 35235
= 25238 30949
refl 33763
law 35238
subst 35237 25311 8701 30728 35239
subst 35230 35231 25029 35236 35240
subst 35230 25029 24575 25097 35241
refl 33765
law 35243
subst 35229 33763 24575 35242 35244
subst 34753 34860 34759 35227 35245
subst 34753 34759 33782 34859 35246
refl 33769
law 35248
subst 34752 33765 33782 35247 35249
subst 33770 34337 33789 34750 35250
subst 33770 33789 30989 34336 35251
+ 33769 33254
refl 35253
law 35254
subst 33762 33769 30989 35252 35255
subst 25259 33255 30998 33760 35256
subst 25259 30998 25307 33251 35257
subst 25259 25307 25336 30971 35258
subst 25235 0 17 541 35259
subst 25190 0 188 25194 35260
subst 402 0 186 407 35261
intro 35262
mp 318 35263 14831
mp 293 310 35264
intro 35265
+ 48 200
+ 35267 416
* 35268 35268
+ 231 654
+ 35270 423
* 35271 35271
+ 35269 35272
+ 25202 14842
* 186 35274
+ 25205 14845
* 0 35276
+ 35275 35277
* 35278 35274
* 0 35274
* 186 35276
+ 35280 35281
* 35282 35276
+ 35279 35283
+ 35273 35284
* 25217 14857
* 25220 14860
+ 35286 35287
+ 35285 35288
* 35271 35268
* 35268 35271
+ 35290 35291
* 35282 35274
* 35278 35276
+ 35293 35294
+ 35292 35295
* 25220 14857
* 25217 14860
+ 35297 35298
+ 35296 35299
= 35289 35300
+ 517 200
+ 35302 416
* 35303 35303
+ 655 654
+ 35305 423
* 35306 35306
+ 35304 35307
+ 25202 14887
* 186 35309
+ 25205 14890
* 0 35311
+ 35310 35312
* 35313 35309
* 0 35309
* 186 35311
+ 35315 35316
* 35317 35311
+ 35314 35318
+ 35308 35319
* 25217 14902
* 25220 14905
+ 35321 35322
+ 35320 35323
= 35324 1
* 17 25265
* 1 35326
* 17 25268
* 1 35328
* 5 35326
* 5 35328
* 17 267
* 17 35332
+ 14921 35333
+ 14919 35334
+ 14919 35335
+ 14917 35336
+ 35331 35337
+ 35331 35338
+ 35330 35339
+ 35330 35340
+ 25271 35341
+ 605 35342
+ 604 35343
+ 604 35344
+ 603 35345
+ 35329 35346
+ 35329 35347
+ 35327 35348
+ 35327 35349
+ 25264 35350
+ 25264 35351
+ 594 35352
+ 594 35353
+ 592 35354
+ 592 35355
+ 592 35356
+ 592 35357
+ 590 35358
+ 590 35359
+ 25262 35360
+ 585 35361
+ 582 35362
+ 582 35363
+ 578 35364
+ 553 450
+ 35366 661
+ 517 201
+ 35368 666
* 35367 35369
* 35369 35367
+ 35370 35371
+ 25315 14963
* 0 35373
+ 25318 14966
* 194 35375
+ 35374 35376
* 35377 35373
* 194 35373
* 0 35375
+ 35379 35380
* 35381 35375
+ 35378 35382
+ 35372 35383
* 25330 14978
* 25333 14982
+ 35385 35386
+ 35384 35387
* 35306 35303
* 35303 35306
+ 35389 35390
* 35317 35309
* 35313 35311
+ 35392 35393
+ 35391 35394
* 25220 14902
* 25217 14905
+ 35396 35397
+ 35395 35398
= 1 35399
= 35399 1
+ 35331 14999
+ 35331 35402
+ 35330 35403
+ 35330 35404
+ 604 35405
+ 604 35406
+ 35329 35407
+ 35329 35408
+ 35327 35409
+ 35327 35410
+ 25264 35411
+ 25264 35412
+ 594 35413
+ 594 35414
+ 590 35415
+ 590 35416
+ 582 35417
+ 582 35418
+ 14917 35334
+ 25271 35420
+ 605 35421
+ 603 35422
+ 592 35423
+ 592 35424
+ 592 35425
+ 592 35426
+ 25262 35427
+ 585 35428
+ 578 35429
+ 35419 35430
* 99 25384
* 5 35432
* 99 25387
* 5 35434
* 17 35432
* 17 35434
+ 35437 15038
+ 35437 35438
+ 35436 35439
+ 35436 35440
+ 782 35441
+ 782 35442
+ 35435 35443
+ 35435 35444
+ 35433 35445
+ 35433 35446
+ 25383 35447
+ 25383 35448
+ 770 35449
+ 770 35450
+ 767 35451
+ 767 35452
+ 763 35453
+ 763 35454
+ 15060 621
+ 15058 35456
+ 25412 35457
+ 816 35458
+ 815 35459
+ 814 35460
+ 814 35461
+ 814 35462
+ 814 35463
+ 25411 35464
+ 811 35465
+ 809 35466
+ 35455 35467
= 35468 1
+ 578 35363
+ 582 35470
spec 845 35363 857
+ 35418 35430
+ 582 35473
+ 35454 35467
+ 763 35475
= 35476 843
= 35475 1
+ 578 35362
+ 582 35479
spec 845 35362 857
+ 35417 35430
+ 582 35482
+ 35453 35467
+ 763 35484
= 35485 843
= 35484 1
+ 25262 35359
+ 585 35488
+ 578 35489
+ 590 35490
+ 15037 35456
+ 15037 35492
+ 15058 35493
+ 35437 35494
+ 35437 35495
+ 35436 35496
+ 35436 35497
+ 25412 35498
+ 816 35499
+ 782 35500
+ 782 35501
+ 815 35502
+ 35435 35503
+ 35435 35504
+ 35433 35505
+ 35433 35506
+ 25383 35507
+ 25383 35508
+ 770 35509
+ 770 35510
+ 814 35511
+ 814 35512
+ 814 35513
+ 814 35514
+ 767 35515
+ 25411 35516
+ 811 35517
+ 809 35518
+ 767 35519
= 35520 1
+ 590 35489
+ 578 35522
+ 767 35518
+ 809 35524
= 35525 841
= 35524 1
+ 590 35488
+ 585 35528
+ 767 35517
+ 811 35530
= 35531 918
spec 25495 35359 25496
refl 35529
law 35534
subst 35532 35528 35361 35533 35535
spec 942 35488 943
subst 35527 35529 35362 35536 35537
refl 35523
law 35539
subst 35526 35522 35362 35538 35540
spec 951 35489 952
subst 35521 35523 35479 35541 35542
+ 35416 35430
+ 590 35544
+ 35452 35467
+ 767 35546
= 35547 922
= 35546 1
+ 25262 35358
+ 585 35550
+ 578 35551
+ 590 35552
+ 25411 35515
+ 811 35554
+ 809 35555
+ 767 35556
= 35557 1
+ 590 35551
+ 578 35559
+ 767 35555
+ 809 35561
= 35562 841
= 35561 1
+ 590 35550
+ 585 35565
+ 767 35554
+ 811 35567
= 35568 918
spec 25495 35358 25496
refl 35566
law 35571
subst 35569 35565 35488 35570 35572
spec 942 35550 943
subst 35564 35566 35489 35573 35574
refl 35560
law 35576
subst 35563 35559 35489 35575 35577
spec 951 35551 952
subst 35558 35560 35490 35578 35579
+ 35415 35430
+ 590 35581
+ 35451 35467
+ 767 35583
= 35584 922
= 35583 1
+ 592 35353
+ 592 35587
+ 592 35588
+ 592 35589
+ 25262 35590
+ 585 35591
+ 578 35592
+ 594 35593
+ 814 35510
+ 814 35595
+ 814 35596
+ 814 35597
+ 25411 35598
+ 811 35599
+ 809 35600
+ 770 35601
= 35602 1
+ 594 35592
+ 578 35604
+ 770 35600
+ 809 35606
= 35607 841
= 35606 1
+ 594 35591
+ 585 35610
+ 770 35599
+ 811 35612
= 35613 918
= 35612 1
+ 594 35590
+ 25262 35616
+ 770 35598
+ 25411 35618
= 35619 25492
= 35618 1
+ 594 35589
+ 592 35622
+ 770 35597
+ 814 35624
= 35625 1037
= 35624 1
+ 594 35588
+ 592 35628
+ 770 35596
+ 814 35630
= 35631 1037
= 35630 1
+ 594 35587
+ 592 35634
+ 770 35595
+ 814 35636
= 35637 1037
spec 1054 35353 1064
refl 35635
law 35640
subst 35638 35634 35355 35639 35641
spec 1054 35587 1064
subst 35633 35635 35356 35642 35643
refl 35629
law 35645
subst 35632 35628 35356 35644 35646
spec 1054 35588 1064
subst 35627 35629 35357 35647 35648
refl 35623
law 35650
subst 35626 35622 35357 35649 35651
spec 1054 35589 1064
subst 35621 35623 35358 35652 35653
refl 35617
law 35655
subst 35620 35616 35358 35654 35656
spec 25624 35590 25625
subst 35615 35617 35550 35657 35658
refl 35611
law 35660
subst 35614 35610 35550 35659 35661
spec 1095 35591 1096
subst 35609 35611 35551 35662 35663
refl 35605
law 35665
subst 35608 35604 35551 35664 35666
spec 1104 35592 1105
subst 35603 35605 35552 35667 35668
+ 35414 35430
+ 594 35670
+ 35450 35467
+ 770 35672
= 35673 1052
= 35672 1
+ 592 35352
+ 592 35676
+ 592 35677
+ 592 35678
+ 25262 35679
+ 585 35680
+ 578 35681
+ 594 35682
+ 814 35509
+ 814 35684
+ 814 35685
+ 814 35686
+ 25411 35687
+ 811 35688
+ 809 35689
+ 770 35690
= 35691 1
+ 594 35681
+ 578 35693
+ 770 35689
+ 809 35695
= 35696 841
= 35695 1
+ 594 35680
+ 585 35699
+ 770 35688
+ 811 35701
= 35702 918
= 35701 1
+ 594 35679
+ 25262 35705
+ 770 35687
+ 25411 35707
= 35708 25492
= 35707 1
+ 594 35678
+ 592 35711
+ 770 35686
+ 814 35713
= 35714 1037
= 35713 1
+ 594 35677
+ 592 35717
+ 770 35685
+ 814 35719
= 35720 1037
= 35719 1
+ 594 35676
+ 592 35723
+ 770 35684
+ 814 35725
= 35726 1037
spec 1054 35352 1064
refl 35724
law 35729
subst 35727 35723 35587 35728 35730
spec 1054 35676 1064
subst 35722 35724 35588 35731 35732
refl 35718
law 35734
subst 35721 35717 35588 35733 35735
spec 1054 35677 1064
subst 35716 35718 35589 35736 35737
refl 35712
law 35739
subst 35715 35711 35589 35738 35740
spec 1054 35678 1064
subst 35710 35712 35590 35741 35742
refl 35706
law 35744
subst 35709 35705 35590 35743 35745
spec 25624 35679 25625
subst 35704 35706 35591 35746 35747
refl 35700
law 35749
subst 35703 35699 35591 35748 35750
spec 1095 35680 1096
subst 35698 35700 35592 35751 35752
refl 35694
law 35754
subst 35697 35693 35592 35753 35755
spec 1104 35681 1105
subst 35692 35694 35593 35756 35757
+ 35413 35430
+ 594 35759
+ 35449 35467
+ 770 35761
= 35762 1052
= 35761 1
+ 592 35351
+ 592 35765
+ 592 35766
+ 592 35767
+ 25262 35768
+ 585 35769
+ 578 35770
+ 25264 35771
+ 814 35508
+ 814 35773
+ 814 35774
+ 814 35775
+ 25411 35776
+ 811 35777
+ 809 35778
+ 25383 35779
= 35780 1
+ 25264 35770
+ 578 35782
+ 25383 35778
+ 809 35784
= 35785 841
= 35784 1
+ 25264 35769
+ 585 35788
+ 25383 35777
+ 811 35790
= 35791 918
= 35790 1
+ 25264 35768
+ 25262 35794
+ 25383 35776
+ 25411 35796
= 35797 25492
= 35796 1
+ 25264 35767
+ 592 35800
+ 25383 35775
+ 814 35802
= 35803 1037
= 35802 1
+ 25264 35766
+ 592 35806
+ 25383 35774
+ 814 35808
= 35809 1037
= 35808 1
+ 25264 35765
+ 592 35812
+ 25383 35773
+ 814 35814
= 35815 1037
spec 25788 35351 25799
refl 35813
law 35818
subst 35816 35812 35676 35817 35819
spec 25788 35765 25799
subst 35811 35813 35677 35820 35821
refl 35807
law 35823
subst 35810 35806 35677 35822 35824
spec 25788 35766 25799
subst 35805 35807 35678 35825 35826
refl 35801
law 35828
subst 35804 35800 35678 35827 35829
spec 25788 35767 25799
subst 35799 35801 35679 35830 35831
refl 35795
law 35833
subst 35798 35794 35679 35832 35834
spec 25821 35768 25822
subst 35793 35795 35680 35835 35836
refl 35789
law 35838
subst 35792 35788 35680 35837 35839
spec 25830 35769 25831
subst 35787 35789 35681 35840 35841
refl 35783
law 35843
subst 35786 35782 35681 35842 35844
spec 25839 35770 25840
subst 35781 35783 35682 35845 35846
+ 35412 35430
+ 25264 35848
+ 35448 35467
+ 25383 35850
= 35851 25786
= 35850 1
+ 592 35350
+ 592 35854
+ 592 35855
+ 592 35856
+ 25262 35857
+ 585 35858
+ 578 35859
+ 25264 35860
+ 814 35507
+ 814 35862
+ 814 35863
+ 814 35864
+ 25411 35865
+ 811 35866
+ 809 35867
+ 25383 35868
= 35869 1
+ 25264 35859
+ 578 35871
+ 25383 35867
+ 809 35873
= 35874 841
= 35873 1
+ 25264 35858
+ 585 35877
+ 25383 35866
+ 811 35879
= 35880 918
= 35879 1
+ 25264 35857
+ 25262 35883
+ 25383 35865
+ 25411 35885
= 35886 25492
= 35885 1
+ 25264 35856
+ 592 35889
+ 25383 35864
+ 814 35891
= 35892 1037
= 35891 1
+ 25264 35855
+ 592 35895
+ 25383 35863
+ 814 35897
= 35898 1037
= 35897 1
+ 25264 35854
+ 592 35901
+ 25383 35862
+ 814 35903
= 35904 1037
spec 25788 35350 25799
refl 35902
law 35907
subst 35905 35901 35765 35906 35908
spec 25788 35854 25799
subst 35900 35902 35766 35909 35910
refl 35896
law 35912
subst 35899 35895 35766 35911 35913
spec 25788 35855 25799
subst 35894 35896 35767 35914 35915
refl 35890
law 35917
subst 35893 35889 35767 35916 35918
spec 25788 35856 25799
subst 35888 35890 35768 35919 35920
refl 35884
law 35922
subst 35887 35883 35768 35921 35923
spec 25821 35857 25822
subst 35882 35884 35769 35924 35925
refl 35878
law 35927
subst 35881 35877 35769 35926 35928
spec 25830 35858 25831
subst 35876 35878 35770 35929 35930
refl 35872
law 35932
subst 35875 35871 35770 35931 35933
spec 25839 35859 25840
subst 35870 35872 35771 35934 35935
+ 35411 35430
+ 25264 35937
+ 35447 35467
+ 25383 35939
= 35940 25786
= 35939 1
+ 592 35349
+ 592 35943
+ 592 35944
+ 592 35945
+ 25262 35946
+ 585 35947
+ 578 35948
+ 35327 35949
+ 814 35506
+ 814 35951
+ 814 35952
+ 814 35953
+ 25411 35954
+ 811 35955
+ 809 35956
+ 35433 35957
= 35958 1
+ 35327 35948
+ 578 35960
+ 35433 35956
+ 809 35962
= 35963 841
= 35962 1
+ 35327 35947
+ 585 35966
+ 35433 35955
+ 811 35968
= 35969 918
= 35968 1
+ 35327 35946
+ 25262 35972
+ 35433 35954
+ 25411 35974
= 35975 25492
= 35974 1
+ 35327 35945
+ 592 35978
+ 35433 35953
+ 814 35980
= 35981 1037
= 35980 1
+ 35327 35944
+ 592 35984
+ 35433 35952
+ 814 35986
= 35987 1037
= 35986 1
+ 35327 35943
+ 592 35990
+ 35433 35951
+ 814 35992
= 35993 1037
+ 35433 1037
+ 35433 1
+ 814 35996
= 35995 35997
* 114 25994
* 17 35999
+ 36000 8
+ 36000 1
+ 5 36002
= 36001 36003
all 36004
spec 34 35327 310
spec 36005 592 36006
spec 35998 35349 36007
refl 35991
law 36009
subst 35994 35990 35854 36008 36010
spec 35998 35943 36007
subst 35989 35991 35855 36011 36012
refl 35985
law 36014
subst 35988 35984 35855 36013 36015
spec 35998 35944 36007
subst 35983 35985 35856 36016 36017
refl 35979
law 36019
subst 35982 35978 35856 36018 36020
spec 35998 35945 36007
subst 35977 35979 35857 36021 36022
refl 35973
law 36024
subst 35976 35972 35857 36023 36025
+ 35433 25492
+ 25411 35996
= 36027 36028
spec 36005 25262 36006
spec 36029 35946 36030
subst 35971 35973 35858 36026 36031
refl 35967
law 36033
subst 35970 35966 35858 36032 36034
+ 35433 918
+ 811 35996
= 36036 36037
spec 36005 585 36006
spec 36038 35947 36039
subst 35965 35967 35859 36035 36040
refl 35961
law 36042
subst 35964 35960 35859 36041 36043
+ 35433 841
+ 809 35996
= 36045 36046
spec 36005 578 36006
spec 36047 35948 36048
subst 35959 35961 35860 36044 36049
+ 35410 35430
+ 35327 36051
+ 35446 35467
+ 35433 36053
= 36054 35996
= 36053 1
+ 592 35348
+ 592 36057
+ 592 36058
+ 592 36059
+ 25262 36060
+ 585 36061
+ 578 36062
+ 35327 36063
+ 814 35505
+ 814 36065
+ 814 36066
+ 814 36067
+ 25411 36068
+ 811 36069
+ 809 36070
+ 35433 36071
= 36072 1
+ 35327 36062
+ 578 36074
+ 35433 36070
+ 809 36076
= 36077 841
= 36076 1
+ 35327 36061
+ 585 36080
+ 35433 36069
+ 811 36082
= 36083 918
= 36082 1
+ 35327 36060
+ 25262 36086
+ 35433 36068
+ 25411 36088
= 36089 25492
= 36088 1
+ 35327 36059
+ 592 36092
+ 35433 36067
+ 814 36094
= 36095 1037
= 36094 1
+ 35327 36058
+ 592 36098
+ 35433 36066
+ 814 36100
= 36101 1037
= 36100 1
+ 35327 36057
+ 592 36104
+ 35433 36065
+ 814 36106
= 36107 1037
spec 35998 35348 36007
refl 36105
law 36110
subst 36108 36104 35943 36109 36111
spec 35998 36057 36007
subst 36103 36105 35944 36112 36113
refl 36099
law 36115
subst 36102 36098 35944 36114 36116
spec 35998 36058 36007
subst 36097 36099 35945 36117 36118
refl 36093
law 36120
subst 36096 36092 35945 36119 36121
spec 35998 36059 36007
subst 36091 36093 35946 36122 36123
refl 36087
law 36125
subst 36090 36086 35946 36124 36126
spec 36029 36060 36030
subst 36085 36087 35947 36127 36128
refl 36081
law 36130
subst 36084 36080 35947 36129 36131
spec 36038 36061 36039
subst 36079 36081 35948 36132 36133
refl 36075
law 36135
subst 36078 36074 35948 36134 36136
spec 36047 36062 36048
subst 36073 36075 35949 36137 36138
+ 35409 35430
+ 35327 36140
+ 35445 35467
+ 35433 36142
= 36143 35996
= 36142 1
+ 592 35347
+ 592 36146
+ 592 36147
+ 592 36148
+ 25262 36149
+ 585 36150
+ 578 36151
+ 35329 36152
+ 814 35504
+ 814 36154
+ 814 36155
+ 814 36156
+ 25411 36157
+ 811 36158
+ 809 36159
+ 35435 36160
= 36161 1
+ 35329 36151
+ 578 36163
+ 35435 36159
+ 809 36165
= 36166 841
= 36165 1
+ 35329 36150
+ 585 36169
+ 35435 36158
+ 811 36171
= 36172 918
= 36171 1
+ 35329 36149
+ 25262 36175
+ 35435 36157
+ 25411 36177
= 36178 25492
= 36177 1
+ 35329 36148
+ 592 36181
+ 35435 36156
+ 814 36183
= 36184 1037
= 36183 1
+ 35329 36147
+ 592 36187
+ 35435 36155
+ 814 36189
= 36190 1037
= 36189 1
+ 35329 36146
+ 592 36193
+ 35435 36154
+ 814 36195
= 36196 1037
+ 35435 1037
+ 35435 1
+ 814 36199
= 36198 36200
* 114 26198
* 17 36202
+ 36203 8
+ 36203 1
+ 5 36205
= 36204 36206
all 36207
spec 34 35329 310
spec 36208 592 36209
spec 36201 35347 36210
refl 36194
law 36212
subst 36197 36193 36057 36211 36213
spec 36201 36146 36210
subst 36192 36194 36058 36214 36215
refl 36188
law 36217
subst 36191 36187 36058 36216 36218
spec 36201 36147 36210
subst 36186 36188 36059 36219 36220
refl 36182
law 36222
subst 36185 36181 36059 36221 36223
spec 36201 36148 36210
subst 36180 36182 36060 36224 36225
refl 36176
law 36227
subst 36179 36175 36060 36226 36228
+ 35435 25492
+ 25411 36199
= 36230 36231
spec 36208 25262 36209
spec 36232 36149 36233
subst 36174 36176 36061 36229 36234
refl 36170
law 36236
subst 36173 36169 36061 36235 36237
+ 35435 918
+ 811 36199
= 36239 36240
spec 36208 585 36209
spec 36241 36150 36242
subst 36168 36170 36062 36238 36243
refl 36164
law 36245
subst 36167 36163 36062 36244 36246
+ 35435 841
+ 809 36199
= 36248 36249
spec 36208 578 36209
spec 36250 36151 36251
subst 36162 36164 36063 36247 36252
+ 35408 35430
+ 35329 36254
+ 35444 35467
+ 35435 36256
= 36257 36199
= 36256 1
+ 592 35346
+ 592 36260
+ 592 36261
+ 592 36262
+ 25262 36263
+ 585 36264
+ 578 36265
+ 35329 36266
+ 814 35503
+ 814 36268
+ 814 36269
+ 814 36270
+ 25411 36271
+ 811 36272
+ 809 36273
+ 35435 36274
= 36275 1
+ 35329 36265
+ 578 36277
+ 35435 36273
+ 809 36279
= 36280 841
= 36279 1
+ 35329 36264
+ 585 36283
+ 35435 36272
+ 811 36285
= 36286 918
= 36285 1
+ 35329 36263
+ 25262 36289
+ 35435 36271
+ 25411 36291
= 36292 25492
= 36291 1
+ 35329 36262
+ 592 36295
+ 35435 36270
+ 814 36297
= 36298 1037
= 36297 1
+ 35329 36261
+ 592 36301
+ 35435 36269
+ 814 36303
= 36304 1037
= 36303 1
+ 35329 36260
+ 592 36307
+ 35435 36268
+ 814 36309
= 36310 1037
spec 36201 35346 36210
refl 36308
law 36313
subst 36311 36307 36146 36312 36314
spec 36201 36260 36210
subst 36306 36308 36147 36315 36316
refl 36302
law 36318
subst 36305 36301 36147 36317 36319
spec 36201 36261 36210
subst 36300 36302 36148 36320 36321
refl 36296
law 36323
subst 36299 36295 36148 36322 36324
spec 36201 36262 36210
subst 36294 36296 36149 36325 36326
refl 36290
law 36328
subst 36293 36289 36149 36327 36329
spec 36232 36263 36233
subst 36288 36290 36150 36330 36331
refl 36284
law 36333
subst 36287 36283 36150 36332 36334
spec 36241 36264 36242
subst 36282 36284 36151 36335 36336
refl 36278
law 36338
subst 36281 36277 36151 36337 36339
spec 36250 36265 36251
subst 36276 36278 36152 36340 36341
+ 35407 35430
+ 35329 36343
+ 35443 35467
+ 35435 36345
= 36346 36199
= 36345 1
+ 603 35344
+ 592 36349
+ 592 36350
+ 592 36351
+ 592 36352
+ 25262 36353
+ 585 36354
+ 578 36355
+ 604 36356
+ 815 35501
+ 814 36358
+ 814 36359
+ 814 36360
+ 814 36361
+ 25411 36362
+ 811 36363
+ 809 36364
+ 782 36365
= 36366 1
+ 604 36355
+ 578 36368
+ 782 36364
+ 809 36370
= 36371 841
= 36370 1
+ 604 36354
+ 585 36374
+ 782 36363
+ 811 36376
= 36377 918
= 36376 1
+ 604 36353
+ 25262 36380
+ 782 36362
+ 25411 36382
= 36383 25492
= 36382 1
+ 604 36352
+ 592 36386
+ 782 36361
+ 814 36388
= 36389 1037
= 36388 1
+ 604 36351
+ 592 36392
+ 782 36360
+ 814 36394
= 36395 1037
= 36394 1
+ 604 36350
+ 592 36398
+ 782 36359
+ 814 36400
= 36401 1037
= 36400 1
+ 604 36349
+ 592 36404
+ 782 36358
+ 814 36406
= 36407 1037
spec 1880 35344 1889
refl 36405
law 36410
subst 36408 36404 35346 36409 36411
spec 1896 36349 1897
subst 36403 36405 36260 36412 36413
refl 36399
law 36415
subst 36402 36398 36260 36414 36416
spec 1896 36350 1897
subst 36397 36399 36261 36417 36418
refl 36393
law 36420
subst 36396 36392 36261 36419 36421
spec 1896 36351 1897
subst 36391 36393 36262 36422 36423
refl 36387
law 36425
subst 36390 36386 36262 36424 36426
spec 1896 36352 1897
subst 36385 36387 36263 36427 36428
refl 36381
law 36430
subst 36384 36380 36263 36429 36431
spec 26432 36353 26433
subst 36379 36381 36264 36432 36433
refl 36375
law 36435
subst 36378 36374 36264 36434 36436
spec 1929 36354 1930
subst 36373 36375 36265 36437 36438
refl 36369
law 36440
subst 36372 36368 36265 36439 36441
spec 1938 36355 1939
subst 36367 36369 36266 36442 36443
+ 35406 35430
+ 604 36445
+ 35442 35467
+ 782 36447
= 36448 1878
= 36447 1
+ 603 35343
+ 592 36451
+ 592 36452
+ 592 36453
+ 592 36454
+ 25262 36455
+ 585 36456
+ 578 36457
+ 604 36458
+ 815 35500
+ 814 36460
+ 814 36461
+ 814 36462
+ 814 36463
+ 25411 36464
+ 811 36465
+ 809 36466
+ 782 36467
= 36468 1
+ 604 36457
+ 578 36470
+ 782 36466
+ 809 36472
= 36473 841
= 36472 1
+ 604 36456
+ 585 36476
+ 782 36465
+ 811 36478
= 36479 918
= 36478 1
+ 604 36455
+ 25262 36482
+ 782 36464
+ 25411 36484
= 36485 25492
= 36484 1
+ 604 36454
+ 592 36488
+ 782 36463
+ 814 36490
= 36491 1037
= 36490 1
+ 604 36453
+ 592 36494
+ 782 36462
+ 814 36496
= 36497 1037
= 36496 1
+ 604 36452
+ 592 36500
+ 782 36461
+ 814 36502
= 36503 1037
= 36502 1
+ 604 36451
+ 592 36506
+ 782 36460
+ 814 36508
= 36509 1037
spec 1880 35343 1889
refl 36507
law 36512
subst 36510 36506 36349 36511 36513
spec 1896 36451 1897
subst 36505 36507 36350 36514 36515
refl 36501
law 36517
subst 36504 36500 36350 36516 36518
spec 1896 36452 1897
subst 36499 36501 36351 36519 36520
refl 36495
law 36522
subst 36498 36494 36351 36521 36523
spec 1896 36453 1897
subst 36493 36495 36352 36524 36525
refl 36489
law 36527
subst 36492 36488 36352 36526 36528
spec 1896 36454 1897
subst 36487 36489 36353 36529 36530
refl 36483
law 36532
subst 36486 36482 36353 36531 36533
spec 26432 36455 26433
subst 36481 36483 36354 36534 36535
refl 36477
law 36537
subst 36480 36476 36354 36536 36538
spec 1929 36456 1930
subst 36475 36477 36355 36539 36540
refl 36471
law 36542
subst 36474 36470 36355 36541 36543
spec 1938 36457 1939
subst 36469 36471 36356 36544 36545
+ 35405 35430
+ 604 36547
+ 35441 35467
+ 782 36549
= 36550 1878
= 36549 1
+ 25271 35340
+ 605 36553
+ 603 36554
+ 592 36555
+ 592 36556
+ 592 36557
+ 592 36558
+ 25262 36559
+ 585 36560
+ 578 36561
+ 35330 36562
+ 25412 35497
+ 816 36564
+ 815 36565
+ 814 36566
+ 814 36567
+ 814 36568
+ 814 36569
+ 25411 36570
+ 811 36571
+ 809 36572
+ 35436 36573
= 36574 1
+ 35330 36561
+ 578 36576
+ 35436 36572
+ 809 36578
= 36579 841
= 36578 1
+ 35330 36560
+ 585 36582
+ 35436 36571
+ 811 36584
= 36585 918
= 36584 1
+ 35330 36559
+ 25262 36588
+ 35436 36570
+ 25411 36590
= 36591 25492
= 36590 1
+ 35330 36558
+ 592 36594
+ 35436 36569
+ 814 36596
= 36597 1037
= 36596 1
+ 35330 36557
+ 592 36600
+ 35436 36568
+ 814 36602
= 36603 1037
= 36602 1
+ 35330 36556
+ 592 36606
+ 35436 36567
+ 814 36608
= 36609 1037
= 36608 1
+ 35330 36555
+ 592 36612
+ 35436 36566
+ 814 36614
= 36615 1037
= 36614 1
+ 35330 36554
+ 603 36618
+ 35436 36565
+ 815 36620
= 36621 1876
= 36620 1
+ 35330 36553
+ 605 36624
+ 35436 36564
+ 816 36626
= 36627 2125
+ 35436 26630
+ 35436 1
+ 25412 36630
= 36629 36631
* 99 35999
+ 36633 8
+ 36633 1
+ 5 36635
= 36634 36636
all 36637
spec 34 35330 310
spec 36638 25271 36639
spec 36632 35340 36640
refl 36625
law 36642
subst 36628 36624 35342 36641 36643
+ 35436 2125
+ 816 36630
= 36645 36646
spec 36638 605 36639
spec 36647 36553 36648
subst 36623 36625 35343 36644 36649
refl 36619
law 36651
subst 36622 36618 35343 36650 36652
+ 35436 1876
+ 815 36630
= 36654 36655
spec 36638 603 36639
spec 36656 36554 36657
subst 36617 36619 36451 36653 36658
refl 36613
law 36660
subst 36616 36612 36451 36659 36661
+ 35436 1037
+ 814 36630
= 36663 36664
spec 36638 592 36639
spec 36665 36555 36666
subst 36611 36613 36452 36662 36667
refl 36607
law 36669
subst 36610 36606 36452 36668 36670
spec 36665 36556 36666
subst 36605 36607 36453 36671 36672
refl 36601
law 36674
subst 36604 36600 36453 36673 36675
spec 36665 36557 36666
subst 36599 36601 36454 36676 36677
refl 36595
law 36679
subst 36598 36594 36454 36678 36680
spec 36665 36558 36666
subst 36593 36595 36455 36681 36682
refl 36589
law 36684
subst 36592 36588 36455 36683 36685
+ 35436 25492
+ 25411 36630
= 36687 36688
spec 36638 25262 36639
spec 36689 36559 36690
subst 36587 36589 36456 36686 36691
refl 36583
law 36693
subst 36586 36582 36456 36692 36694
+ 35436 918
+ 811 36630
= 36696 36697
spec 36638 585 36639
spec 36698 36560 36699
subst 36581 36583 36457 36695 36700
refl 36577
law 36702
subst 36580 36576 36457 36701 36703
+ 35436 841
+ 809 36630
= 36705 36706
spec 36638 578 36639
spec 36707 36561 36708
subst 36575 36577 36458 36704 36709
+ 35404 35430
+ 35330 36711
+ 35440 35467
+ 35436 36713
= 36714 36630
= 36713 1
+ 25271 35339
+ 605 36717
+ 603 36718
+ 592 36719
+ 592 36720
+ 592 36721
+ 592 36722
+ 25262 36723
+ 585 36724
+ 578 36725
+ 35330 36726
+ 25412 35496
+ 816 36728
+ 815 36729
+ 814 36730
+ 814 36731
+ 814 36732
+ 814 36733
+ 25411 36734
+ 811 36735
+ 809 36736
+ 35436 36737
= 36738 1
+ 35330 36725
+ 578 36740
+ 35436 36736
+ 809 36742
= 36743 841
= 36742 1
+ 35330 36724
+ 585 36746
+ 35436 36735
+ 811 36748
= 36749 918
= 36748 1
+ 35330 36723
+ 25262 36752
+ 35436 36734
+ 25411 36754
= 36755 25492
= 36754 1
+ 35330 36722
+ 592 36758
+ 35436 36733
+ 814 36760
= 36761 1037
= 36760 1
+ 35330 36721
+ 592 36764
+ 35436 36732
+ 814 36766
= 36767 1037
= 36766 1
+ 35330 36720
+ 592 36770
+ 35436 36731
+ 814 36772
= 36773 1037
= 36772 1
+ 35330 36719
+ 592 36776
+ 35436 36730
+ 814 36778
= 36779 1037
= 36778 1
+ 35330 36718
+ 603 36782
+ 35436 36729
+ 815 36784
= 36785 1876
= 36784 1
+ 35330 36717
+ 605 36788
+ 35436 36728
+ 816 36790
= 36791 2125
spec 36632 35339 36640
refl 36789
law 36794
subst 36792 36788 36553 36793 36795
spec 36647 36717 36648
subst 36787 36789 36554 36796 36797
refl 36783
law 36799
subst 36786 36782 36554 36798 36800
spec 36656 36718 36657
subst 36781 36783 36555 36801 36802
refl 36777
law 36804
subst 36780 36776 36555 36803 36805
spec 36665 36719 36666
subst 36775 36777 36556 36806 36807
refl 36771
law 36809
subst 36774 36770 36556 36808 36810
spec 36665 36720 36666
subst 36769 36771 36557 36811 36812
refl 36765
law 36814
subst 36768 36764 36557 36813 36815
spec 36665 36721 36666
subst 36763 36765 36558 36816 36817
refl 36759
law 36819
subst 36762 36758 36558 36818 36820
spec 36665 36722 36666
subst 36757 36759 36559 36821 36822
refl 36753
law 36824
subst 36756 36752 36559 36823 36825
spec 36689 36723 36690
subst 36751 36753 36560 36826 36827
refl 36747
law 36829
subst 36750 36746 36560 36828 36830
spec 36698 36724 36699
subst 36745 36747 36561 36831 36832
refl 36741
law 36834
subst 36744 36740 36561 36833 36835
spec 36707 36725 36708
subst 36739 36741 36562 36836 36837
+ 35403 35430
+ 35330 36839
+ 35439 35467
+ 35436 36841
= 36842 36630
= 36841 1
+ 25271 35338
+ 605 36845
+ 603 36846
+ 592 36847
+ 592 36848
+ 592 36849
+ 592 36850
+ 25262 36851
+ 585 36852
+ 578 36853
+ 35331 36854
+ 25412 35495
+ 816 36856
+ 815 36857
+ 814 36858
+ 814 36859
+ 814 36860
+ 814 36861
+ 25411 36862
+ 811 36863
+ 809 36864
+ 35437 36865
= 36866 1
+ 35331 36853
+ 578 36868
+ 35437 36864
+ 809 36870
= 36871 841
= 36870 1
+ 35331 36852
+ 585 36874
+ 35437 36863
+ 811 36876
= 36877 918
= 36876 1
+ 35331 36851
+ 25262 36880
+ 35437 36862
+ 25411 36882
= 36883 25492
= 36882 1
+ 35331 36850
+ 592 36886
+ 35437 36861
+ 814 36888
= 36889 1037
= 36888 1
+ 35331 36849
+ 592 36892
+ 35437 36860
+ 814 36894
= 36895 1037
= 36894 1
+ 35331 36848
+ 592 36898
+ 35437 36859
+ 814 36900
= 36901 1037
= 36900 1
+ 35331 36847
+ 592 36904
+ 35437 36858
+ 814 36906
= 36907 1037
= 36906 1
+ 35331 36846
+ 603 36910
+ 35437 36857
+ 815 36912
= 36913 1876
= 36912 1
+ 35331 36845
+ 605 36916
+ 35437 36856
+ 816 36918
= 36919 2125
+ 35437 26630
+ 35437 1
+ 25412 36922
= 36921 36923
* 99 36202
+ 36925 8
+ 36925 1
+ 5 36927
= 36926 36928
all 36929
spec 34 35331 310
spec 36930 25271 36931
spec 36924 35338 36932
refl 36917
law 36934
subst 36920 36916 36717 36933 36935
+ 35437 2125
+ 816 36922
= 36937 36938
spec 36930 605 36931
spec 36939 36845 36940
subst 36915 36917 36718 36936 36941
refl 36911
law 36943
subst 36914 36910 36718 36942 36944
+ 35437 1876
+ 815 36922
= 36946 36947
spec 36930 603 36931
spec 36948 36846 36949
subst 36909 36911 36719 36945 36950
refl 36905
law 36952
subst 36908 36904 36719 36951 36953
+ 35437 1037
+ 814 36922
= 36955 36956
spec 36930 592 36931
spec 36957 36847 36958
subst 36903 36905 36720 36954 36959
refl 36899
law 36961
subst 36902 36898 36720 36960 36962
spec 36957 36848 36958
subst 36897 36899 36721 36963 36964
refl 36893
law 36966
subst 36896 36892 36721 36965 36967
spec 36957 36849 36958
subst 36891 36893 36722 36968 36969
refl 36887
law 36971
subst 36890 36886 36722 36970 36972
spec 36957 36850 36958
subst 36885 36887 36723 36973 36974
refl 36881
law 36976
subst 36884 36880 36723 36975 36977
+ 35437 25492
+ 25411 36922
= 36979 36980
spec 36930 25262 36931
spec 36981 36851 36982
subst 36879 36881 36724 36978 36983
refl 36875
law 36985
subst 36878 36874 36724 36984 36986
+ 35437 918
+ 811 36922
= 36988 36989
spec 36930 585 36931
spec 36990 36852 36991
subst 36873 36875 36725 36987 36992
refl 36869
law 36994
subst 36872 36868 36725 36993 36995
+ 35437 841
+ 809 36922
= 36997 36998
spec 36930 578 36931
spec 36999 36853 37000
subst 36867 36869 36726 36996 37001
+ 35402 35430
+ 35331 37003
+ 35438 35467
+ 35437 37005
= 37006 36922
= 37005 1
+ 25271 35337
+ 605 37009
+ 603 37010
+ 592 37011
+ 592 37012
+ 592 37013
+ 592 37014
+ 25262 37015
+ 585 37016
+ 578 37017
+ 35331 37018
+ 25412 35494
+ 816 37020
+ 815 37021
+ 814 37022
+ 814 37023
+ 814 37024
+ 814 37025
+ 25411 37026
+ 811 37027
+ 809 37028
+ 35437 37029
= 37030 1
+ 35331 37017
+ 578 37032
+ 35437 37028
+ 809 37034
= 37035 841
= 37034 1
+ 35331 37016
+ 585 37038
+ 35437 37027
+ 811 37040
= 37041 918
= 37040 1
+ 35331 37015
+ 25262 37044
+ 35437 37026
+ 25411 37046
= 37047 25492
= 37046 1
+ 35331 37014
+ 592 37050
+ 35437 37025
+ 814 37052
= 37053 1037
= 37052 1
+ 35331 37013
+ 592 37056
+ 35437 37024
+ 814 37058
= 37059 1037
= 37058 1
+ 35331 37012
+ 592 37062
+ 35437 37023
+ 814 37064
= 37065 1037
= 37064 1
+ 35331 37011
+ 592 37068
+ 35437 37022
+ 814 37070
= 37071 1037
= 37070 1
+ 35331 37010
+ 603 37074
+ 35437 37021
+ 815 37076
= 37077 1876
= 37076 1
+ 35331 37009
+ 605 37080
+ 35437 37020
+ 816 37082
= 37083 2125
spec 36924 35337 36932
refl 37081
law 37086
subst 37084 37080 36845 37085 37087
spec 36939 37009 36940
subst 37079 37081 36846 37088 37089
refl 37075
law 37091
subst 37078 37074 36846 37090 37092
spec 36948 37010 36949
subst 37073 37075 36847 37093 37094
refl 37069
law 37096
subst 37072 37068 36847 37095 37097
spec 36957 37011 36958
subst 37067 37069 36848 37098 37099
refl 37063
law 37101
subst 37066 37062 36848 37100 37102
spec 36957 37012 36958
subst 37061 37063 36849 37103 37104
refl 37057
law 37106
subst 37060 37056 36849 37105 37107
spec 36957 37013 36958
subst 37055 37057 36850 37108 37109
refl 37051
law 37111
subst 37054 37050 36850 37110 37112
spec 36957 37014 36958
subst 37049 37051 36851 37113 37114
refl 37045
law 37116
subst 37048 37044 36851 37115 37117
spec 36981 37015 36982
subst 37043 37045 36852 37118 37119
refl 37039
law 37121
subst 37042 37038 36852 37120 37122
spec 36990 37016 36991
subst 37037 37039 36853 37123 37124
refl 37033
law 37126
subst 37036 37032 36853 37125 37127
spec 36999 37017 37000
subst 37031 37033 36854 37128 37129
+ 14999 35430
+ 35331 37131
+ 15038 35467
+ 35437 37133
= 37134 36922
= 37133 1
+ 14917 35335
+ 25271 37137
+ 605 37138
+ 603 37139
+ 592 37140
+ 592 37141
+ 592 37142
+ 592 37143
+ 25262 37144
+ 585 37145
+ 578 37146
+ 14919 37147
+ 15058 35492
+ 25412 37149
+ 816 37150
+ 815 37151
+ 814 37152
+ 814 37153
+ 814 37154
+ 814 37155
+ 25411 37156
+ 811 37157
+ 809 37158
+ 15037 37159
= 37160 1
+ 14919 37146
+ 578 37162
+ 15037 37158
+ 809 37164
= 37165 841
= 37164 1
+ 14919 37145
+ 585 37168
+ 15037 37157
+ 811 37170
= 37171 918
= 37170 1
+ 14919 37144
+ 25262 37174
+ 15037 37156
+ 25411 37176
= 37177 25492
= 37176 1
+ 14919 37143
+ 592 37180
+ 15037 37155
+ 814 37182
= 37183 1037
= 37182 1
+ 14919 37142
+ 592 37186
+ 15037 37154
+ 814 37188
= 37189 1037
= 37188 1
+ 14919 37141
+ 592 37192
+ 15037 37153
+ 814 37194
= 37195 1037
= 37194 1
+ 14919 37140
+ 592 37198
+ 15037 37152
+ 814 37200
= 37201 1037
= 37200 1
+ 14919 37139
+ 603 37204
+ 15037 37151
+ 815 37206
= 37207 1876
= 37206 1
+ 14919 37138
+ 605 37210
+ 15037 37150
+ 816 37212
= 37213 2125
= 37212 1
+ 14919 37137
+ 25271 37216
+ 15037 37149
+ 25412 37218
= 37219 26630
spec 16832 35335 16841
refl 37217
law 37222
subst 37220 37216 35337 37221 37223
+ 15037 26630
+ 25412 16830
= 37225 37226
spec 16839 25271 16840
spec 37227 37137 37228
subst 37215 37217 37009 37224 37229
refl 37211
law 37231
subst 37214 37210 37009 37230 37232
spec 16857 37138 16858
subst 37209 37211 37010 37233 37234
refl 37205
law 37236
subst 37208 37204 37010 37235 37237
spec 16866 37139 16867
subst 37203 37205 37011 37238 37239
refl 37199
law 37241
subst 37202 37198 37011 37240 37242
spec 16875 37140 16876
subst 37197 37199 37012 37243 37244
refl 37193
law 37246
subst 37196 37192 37012 37245 37247
spec 16875 37141 16876
subst 37191 37193 37013 37248 37249
refl 37187
law 37251
subst 37190 37186 37013 37250 37252
spec 16875 37142 16876
subst 37185 37187 37014 37253 37254
refl 37181
law 37256
subst 37184 37180 37014 37255 37257
spec 16875 37143 16876
subst 37179 37181 37015 37258 37259
refl 37175
law 37261
subst 37178 37174 37015 37260 37262
+ 15037 25492
+ 25411 16830
= 37264 37265
spec 16839 25262 16840
spec 37266 37144 37267
subst 37173 37175 37016 37263 37268
refl 37169
law 37270
subst 37172 37168 37016 37269 37271
spec 16908 37145 16909
subst 37167 37169 37017 37272 37273
refl 37163
law 37275
subst 37166 37162 37017 37274 37276
spec 16917 37146 16918
subst 37161 37163 37018 37277 37278
+ 14919 35430
+ 14919 37280
+ 15037 35467
+ 15037 37282
= 37283 16830
= 37282 1
+ 14919 35429
+ 578 37286
+ 15037 35466
+ 809 37288
= 37289 841
= 37288 1
+ 14919 35428
+ 585 37292
+ 15037 35465
+ 811 37294
= 37295 918
= 37294 1
+ 14919 35427
+ 25262 37298
+ 15037 35464
+ 25411 37300
= 37301 25492
= 37300 1
+ 14919 35426
+ 592 37304
+ 15037 35463
+ 814 37306
= 37307 1037
= 37306 1
+ 14919 35425
+ 592 37310
+ 15037 35462
+ 814 37312
= 37313 1037
= 37312 1
+ 14919 35424
+ 592 37316
+ 15037 35461
+ 814 37318
= 37319 1037
= 37318 1
+ 14919 35423
+ 592 37322
+ 15037 35460
+ 814 37324
= 37325 1037
= 37324 1
+ 14919 35422
+ 603 37328
+ 15037 35459
+ 815 37330
= 37331 1876
= 37330 1
+ 14919 35421
+ 605 37334
+ 15037 35458
+ 816 37336
= 37337 2125
= 37336 1
+ 14919 35420
+ 25271 37340
+ 15037 35457
+ 25412 37342
= 37343 26630
spec 16832 35334 16841
refl 37341
law 37346
subst 37344 37340 37137 37345 37347
spec 37227 35420 37228
subst 37339 37341 37138 37348 37349
refl 37335
law 37351
subst 37338 37334 37138 37350 37352
spec 16857 35421 16858
subst 37333 37335 37139 37353 37354
refl 37329
law 37356
subst 37332 37328 37139 37355 37357
spec 16866 35422 16867
subst 37327 37329 37140 37358 37359
refl 37323
law 37361
subst 37326 37322 37140 37360 37362
spec 16875 35423 16876
subst 37321 37323 37141 37363 37364
refl 37317
law 37366
subst 37320 37316 37141 37365 37367
spec 16875 35424 16876
subst 37315 37317 37142 37368 37369
refl 37311
law 37371
subst 37314 37310 37142 37370 37372
spec 16875 35425 16876
subst 37309 37311 37143 37373 37374
refl 37305
law 37376
subst 37308 37304 37143 37375 37377
spec 16875 35426 16876
subst 37303 37305 37144 37378 37379
refl 37299
law 37381
subst 37302 37298 37144 37380 37382
spec 37266 35427 37267
subst 37297 37299 37145 37383 37384
refl 37293
law 37386
subst 37296 37292 37145 37385 37387
spec 16908 35428 16909
subst 37291 37293 37146 37388 37389
refl 37287
law 37391
subst 37290 37286 37146 37390 37392
spec 16917 35429 16918
subst 37285 37287 37147 37393 37394
refl 37281
law 37396
subst 37284 37280 37147 37395 37397
spec 17042 35430 17048
subst 37136 37281 37148 37398 37399
subst 37136 37148 37018 37279 37400
refl 37132
law 37402
subst 37135 37131 37018 37401 37403
+ 35438 1
+ 35437 17040
= 37405 37406
+ 36925 5
+ 37408 1
= 37409 36926
all 37410
spec 23 35331 310
spec 37411 14999 37412
spec 37407 35430 37413
subst 37008 37132 37019 37404 37414
subst 37008 37019 36854 37130 37415
refl 37004
law 37417
subst 37007 37003 36854 37416 37418
+ 35439 1
+ 35437 37405
= 37420 37421
spec 37411 35402 37412
spec 37422 35430 37423
subst 36844 37004 36855 37419 37424
subst 36844 36855 36726 37002 37425
refl 36840
law 37427
subst 36843 36839 36726 37426 37428
+ 35440 1
+ 35436 37420
= 37430 37431
+ 36633 5
+ 37433 1
= 37434 36634
all 37435
spec 23 35330 310
spec 37436 35403 37437
spec 37432 35430 37438
subst 36716 36840 36727 37429 37439
subst 36716 36727 36562 36838 37440
refl 36712
law 37442
subst 36715 36711 36562 37441 37443
+ 35441 1
+ 35436 37430
= 37445 37446
spec 37436 35404 37437
spec 37447 35430 37448
subst 36552 36712 36563 37444 37449
subst 36552 36563 36458 36710 37450
refl 36548
law 37452
subst 36551 36547 36458 37451 37453
+ 35442 1
+ 782 37445
= 37455 37456
spec 3005 35405 3006
spec 37457 35430 37458
subst 36450 36548 36459 37454 37459
subst 36450 36459 36356 36546 37460
refl 36446
law 37462
subst 36449 36445 36356 37461 37463
+ 35443 1
+ 782 37455
= 37465 37466
spec 3005 35406 3006
spec 37467 35430 37468
subst 36348 36446 36357 37464 37469
subst 36348 36357 36266 36444 37470
refl 36344
law 37472
subst 36347 36343 36266 37471 37473
+ 35444 1
+ 35435 37465
= 37475 37476
+ 36203 5
+ 37478 1
= 37479 36204
all 37480
spec 23 35329 310
spec 37481 35407 37482
spec 37477 35430 37483
subst 36259 36344 36267 37474 37484
subst 36259 36267 36152 36342 37485
refl 36255
law 37487
subst 36258 36254 36152 37486 37488
+ 35445 1
+ 35435 37475
= 37490 37491
spec 37481 35408 37482
spec 37492 35430 37493
subst 36145 36255 36153 37489 37494
subst 36145 36153 36063 36253 37495
refl 36141
law 37497
subst 36144 36140 36063 37496 37498
+ 35446 1
+ 35433 37490
= 37500 37501
+ 36000 5
+ 37503 1
= 37504 36001
all 37505
spec 23 35327 310
spec 37506 35409 37507
spec 37502 35430 37508
subst 36056 36141 36064 37499 37509
subst 36056 36064 35949 36139 37510
refl 36052
law 37512
subst 36055 36051 35949 37511 37513
+ 35447 1
+ 35433 37500
= 37515 37516
spec 37506 35410 37507
spec 37517 35430 37518
subst 35942 36052 35950 37514 37519
subst 35942 35950 35860 36050 37520
refl 35938
law 37522
subst 35941 35937 35860 37521 37523
+ 35448 1
+ 25383 37515
= 37525 37526
spec 27533 35411 27534
spec 37527 35430 37528
subst 35853 35938 35861 37524 37529
subst 35853 35861 35771 35936 37530
refl 35849
law 37532
subst 35852 35848 35771 37531 37533
+ 35449 1
+ 25383 37525
= 37535 37536
spec 27533 35412 27534
spec 37537 35430 37538
subst 35764 35849 35772 37534 37539
subst 35764 35772 35682 35847 37540
refl 35760
law 37542
subst 35763 35759 35682 37541 37543
+ 35450 1
+ 770 37535
= 37545 37546
spec 3105 35413 3106
spec 37547 35430 37548
subst 35675 35760 35683 37544 37549
subst 35675 35683 35593 35758 37550
refl 35671
law 37552
subst 35674 35670 35593 37551 37553
+ 35451 1
+ 770 37545
= 37555 37556
spec 3105 35414 3106
spec 37557 35430 37558
subst 35586 35671 35594 37554 37559
subst 35586 35594 35552 35669 37560
refl 35582
law 37562
subst 35585 35581 35552 37561 37563
+ 35452 1
+ 767 37555
= 37565 37566
spec 3130 35415 3131
spec 37567 35430 37568
subst 35549 35582 35553 37564 37569
subst 35549 35553 35490 35580 37570
refl 35545
law 37572
subst 35548 35544 35490 37571 37573
+ 35453 1
+ 767 37565
= 37575 37576
spec 3130 35416 3131
spec 37577 35430 37578
subst 35487 35545 35491 37574 37579
subst 35487 35491 35479 35543 37580
refl 35483
law 37582
subst 35486 35482 35479 37581 37583
+ 35454 1
+ 763 37575
= 37585 37586
spec 3155 35417 3156
spec 37587 35430 37588
subst 35478 35483 35480 37584 37589
subst 35478 35480 35470 35481 37590
refl 35474
law 37592
subst 35477 35473 35470 37591 37593
+ 35455 1
+ 763 37585
= 37595 37596
spec 3155 35418 3156
spec 37597 35430 37598
subst 35469 35474 35471 37594 37599
subst 35469 35471 35365 35472 37600
+ 35419 35387
+ 35455 35398
= 37603 37595
= 35398 1
+ 25262 35423
+ 585 37606
+ 578 37607
+ 37608 3180
+ 25411 35460
+ 811 37610
+ 809 37611
+ 37612 3187
= 37613 1
+ 37607 3180
+ 578 37615
+ 37611 3187
+ 809 37617
= 37618 841
= 37617 1
+ 37606 3180
+ 585 37621
+ 37610 3187
+ 811 37623
= 37624 918
= 37623 1
+ 35423 3180
+ 25262 37627
+ 35460 3187
+ 25411 37629
= 37630 25492
= 37629 1
+ 592 35422
+ 592 37633
+ 592 37634
+ 592 37635
+ 603 37636
+ 814 35459
+ 814 37638
+ 814 37639
+ 814 37640
+ 815 37641
= 37642 1
+ 603 37635
+ 592 37644
+ 815 37640
+ 814 37646
= 37647 1037
= 37646 1
+ 603 37634
+ 592 37650
+ 815 37639
+ 814 37652
= 37653 1037
= 37652 1
+ 603 37633
+ 592 37656
+ 815 37638
+ 814 37658
= 37659 1037
spec 3238 35422 3246
refl 37657
law 37662
subst 37660 37656 35424 37661 37663
spec 3238 37633 3246
subst 37655 37657 35425 37664 37665
refl 37651
law 37667
subst 37654 37650 35425 37666 37668
spec 3238 37634 3246
subst 37649 37651 35426 37669 37670
refl 37645
law 37672
subst 37648 37644 35426 37671 37673
spec 3238 37635 3246
subst 37643 37645 35427 37674 37675
+ 35422 3180
+ 603 37677
+ 35459 3187
+ 815 37679
= 37680 1876
= 37679 1
+ 592 35421
+ 592 37683
+ 592 37684
+ 592 37685
+ 605 37686
+ 814 35458
+ 814 37688
+ 814 37689
+ 814 37690
+ 816 37691
= 37692 1
+ 605 37685
+ 592 37694
+ 816 37690
+ 814 37696
= 37697 1037
= 37696 1
+ 605 37684
+ 592 37700
+ 816 37689
+ 814 37702
= 37703 1037
= 37702 1
+ 605 37683
+ 592 37706
+ 816 37688
+ 814 37708
= 37709 1037
spec 3299 35421 3307
refl 37707
law 37712
subst 37710 37706 37633 37711 37713
spec 3299 37683 3307
subst 37705 37707 37634 37714 37715
refl 37701
law 37717
subst 37704 37700 37634 37716 37718
spec 3299 37684 3307
subst 37699 37701 37635 37719 37720
refl 37695
law 37722
subst 37698 37694 37635 37721 37723
spec 3299 37685 3307
subst 37693 37695 37636 37724 37725
+ 35421 3180
+ 605 37727
+ 35458 3187
+ 816 37729
= 37730 2125
= 37729 1
+ 592 35420
+ 592 37733
+ 592 37734
+ 592 37735
+ 25271 37736
+ 814 35457
+ 814 37738
+ 814 37739
+ 814 37740
+ 25412 37741
= 37742 1
+ 25271 37735
+ 592 37744
+ 25412 37740
+ 814 37746
= 37747 1037
= 37746 1
+ 25271 37734
+ 592 37750
+ 25412 37739
+ 814 37752
= 37753 1037
= 37752 1
+ 25271 37733
+ 592 37756
+ 25412 37738
+ 814 37758
= 37759 1037
spec 27770 35420 27778
refl 37757
law 37762
subst 37760 37756 37683 37761 37763
spec 27770 37733 27778
subst 37755 37757 37684 37764 37765
refl 37751
law 37767
subst 37754 37750 37684 37766 37768
spec 27770 37734 27778
subst 37749 37751 37685 37769 37770
refl 37745
law 37772
subst 37748 37744 37685 37771 37773
spec 27770 37735 27778
subst 37743 37745 37686 37774 37775
+ 35420 3180
+ 25271 37777
+ 35457 3187
+ 25412 37779
= 37780 26630
= 37779 1
+ 592 35334
+ 592 37783
+ 592 37784
+ 592 37785
+ 14917 37786
+ 814 35456
+ 814 37788
+ 814 37789
+ 814 37790
+ 15058 37791
= 37792 1
+ 14917 37785
+ 592 37794
+ 15058 37790
+ 814 37796
= 37797 1037
= 37796 1
+ 14917 37784
+ 592 37800
+ 15058 37789
+ 814 37802
= 37803 1037
= 37802 1
+ 14917 37783
+ 592 37806
+ 15058 37788
+ 814 37808
= 37809 1037
spec 17463 35334 17472
refl 37807
law 37812
subst 37810 37806 37733 37811 37813
spec 17463 37783 17472
subst 37805 37807 37734 37814 37815
refl 37801
law 37817
subst 37804 37800 37734 37816 37818
spec 17463 37784 17472
subst 37799 37801 37735 37819 37820
refl 37795
law 37822
subst 37798 37794 37735 37821 37823
spec 17463 37785 17472
subst 37793 37795 37736 37824 37825
+ 35334 3180
+ 14917 37827
+ 35456 3187
+ 15058 37829
= 37830 16828
= 37829 1
+ 592 35333
+ 592 37833
+ 592 37834
+ 592 37835
+ 14921 37836
+ 814 621
+ 814 37838
+ 814 37839
+ 814 37840
+ 15060 37841
= 37842 1
+ 14921 37835
+ 592 37844
+ 15060 37840
+ 814 37846
= 37847 1037
= 37846 1
+ 14921 37834
+ 592 37850
+ 15060 37839
+ 814 37852
= 37853 1037
= 37852 1
+ 14921 37833
+ 592 37856
+ 15060 37838
+ 814 37858
= 37859 1037
spec 17526 35333 17535
refl 37857
law 37862
subst 37860 37856 37783 37861 37863
spec 17526 37833 17535
subst 37855 37857 37784 37864 37865
refl 37851
law 37867
subst 37854 37850 37784 37866 37868
spec 17526 37834 17535
subst 37849 37851 37785 37869 37870
refl 37845
law 37872
subst 37848 37844 37785 37871 37873
spec 17526 37835 17535
subst 37843 37845 37786 37874 37875
+ 35333 3180
+ 14921 37877
+ 621 3187
+ 15060 37879
= 37880 17524
= 37879 1
+ 35333 3179
+ 592 37883
+ 621 3186
+ 814 37885
= 37886 1037
= 37885 1
+ 35333 3178
+ 592 37889
+ 621 3185
+ 814 37891
= 37892 1037
= 37891 1
+ 35333 592
+ 592 37895
+ 621 814
+ 814 37897
= 37898 1037
+ 621 1
+ 1 621
= 37900 37901
spec 15 35333 310
spec 37902 592 37903
refl 37896
law 37905
subst 37899 37895 37833 37904 37906
+ 621 1037
+ 814 37900
= 37908 37909
+ 576 8
+ 5 3536
= 37911 37912
all 37913
spec 34 35333 310
spec 37914 592 37915
spec 37910 592 37916
subst 37894 37896 37834 37907 37917
refl 37890
law 37919
subst 37893 37889 37834 37918 37920
spec 37910 3178 37916
subst 37888 37890 37835 37921 37922
refl 37884
law 37924
subst 37887 37883 37835 37923 37925
spec 37910 3179 37916
subst 37882 37884 37836 37926 37927
refl 37878
law 37929
subst 37881 37877 37836 37928 37930
+ 35456 1
+ 15060 37900
= 37932 37933
spec 17616 35333 17617
spec 37934 3180 37935
subst 37832 37878 37837 37931 37936
subst 37832 37837 37786 37876 37937
refl 37828
law 37939
subst 37831 37827 37786 37938 37940
+ 35457 1
+ 15058 37932
= 37942 37943
spec 17631 35334 17632
spec 37944 3180 37945
subst 37782 37828 37787 37941 37946
subst 37782 37787 37736 37826 37947
refl 37778
law 37949
subst 37781 37777 37736 37948 37950
+ 35458 1
+ 25412 37942
= 37952 37953
spec 27977 35420 27978
spec 37954 3180 37955
subst 37732 37778 37737 37951 37956
subst 37732 37737 37686 37776 37957
refl 37728
law 37959
subst 37731 37727 37686 37958 37960
+ 35459 1
+ 816 37952
= 37962 37963
spec 3620 35421 3621
spec 37964 3180 37965
subst 37682 37728 37687 37961 37966
subst 37682 37687 37636 37726 37967
refl 37678
law 37969
subst 37681 37677 37636 37968 37970
+ 35460 1
+ 815 37962
= 37972 37973
spec 3635 35422 3636
spec 37974 3180 37975
subst 37632 37678 37637 37971 37976
subst 37632 37637 35427 37676 37977
refl 37628
law 37979
subst 37631 37627 35427 37978 37980
+ 37610 1
+ 25411 37972
= 37982 37983
spec 28015 35423 28016
spec 37984 3180 37985
subst 37626 37628 35428 37981 37986
refl 37622
law 37988
subst 37625 37621 35428 37987 37989
+ 37611 1
+ 811 37982
= 37991 37992
spec 3670 37606 3671
spec 37993 3180 37994
subst 37620 37622 35429 37990 37995
refl 37616
law 37997
subst 37619 37615 35429 37996 37998
+ 37612 1
+ 809 37991
= 38000 38001
spec 3687 37607 3688
spec 38002 3180 38003
subst 37614 37616 35430 37999 38004
+ 37608 35386
+ 37612 35397
= 38007 38000
= 35397 1
= 35397 17728
refl 35386
law 38011
subst 38010 25333 3696 28066 38012
subst 38009 17698 3700 17727 38013
subst 38009 3700 3180 4029 38014
refl 38006
law 38016
subst 38008 35386 3180 38015 38017
+ 1 35397
= 35398 38019
= 35396 1
* 28079 17742
* 28082 17745
= 38023 1
+ 25271 35334
+ 605 38025
+ 25262 38026
+ 585 38027
+ 17749 38028
+ 25412 35456
+ 816 38030
+ 25411 38031
+ 811 38032
+ 17756 38033
= 38034 1
+ 17748 38028
+ 578 38036
+ 17755 38033
+ 809 38038
= 38039 841
= 38038 1
+ 25262 35422
+ 585 38042
+ 603 38043
+ 25411 35459
+ 811 38045
+ 815 38046
= 38047 1
+ 603 38042
+ 585 38049
+ 815 38045
+ 811 38051
= 38052 918
spec 28116 35422 28117
refl 38050
law 38055
subst 38053 38049 37606 38054 38056
spec 4404 38042 4405
subst 38048 38050 37607 38057 38058
+ 14917 38028
+ 603 38060
+ 15058 38033
+ 815 38062
= 38063 1876
= 38062 1
+ 14917 38027
+ 585 38066
+ 15058 38032
+ 811 38068
= 38069 918
= 38068 1
+ 14917 38026
+ 25262 38072
+ 15058 38031
+ 25411 38074
= 38075 25492
= 38074 1
+ 14917 38025
+ 605 38078
+ 15058 38030
+ 816 38080
= 38081 2125
+ 15058 26630
+ 25412 16828
= 38083 38084
spec 17470 25271 17471
spec 38085 35334 38086
refl 38079
law 38088
subst 38082 38078 35421 38087 38089
spec 17820 38025 17821
subst 38077 38079 35422 38090 38091
refl 38073
law 38093
subst 38076 38072 35422 38092 38094
+ 15058 25492
+ 25411 16828
= 38096 38097
spec 17470 25262 17471
spec 38098 38026 38099
subst 38071 38073 38042 38095 38100
refl 38067
law 38102
subst 38070 38066 38042 38101 38103
spec 17838 38027 17839
subst 38065 38067 38043 38104 38105
refl 38061
law 38107
subst 38064 38060 38043 38106 38108
spec 17847 38028 17848
subst 38041 38061 38044 38109 38110
subst 38041 38044 37607 38059 38111
refl 38037
law 38113
subst 38040 38036 37607 38112 38114
spec 17857 38028 17858
subst 38035 38037 37608 38115 38116
* 28078 17742
+ 17861 38118
* 28081 17745
+ 17864 38120
= 38121 1
+ 17749 38118
+ 17756 38120
= 38124 17855
= 38120 1
+ 25271 35333
+ 25262 38127
+ 17873 38128
+ 25412 621
+ 25411 38130
+ 17878 38131
= 38132 1
+ 17872 38128
+ 585 38134
+ 17877 38131
+ 811 38136
= 38137 918
= 38136 1
+ 25262 38025
+ 605 38140
spec 28208 38025 28209
+ 14921 38128
+ 605 38143
+ 15060 38131
+ 816 38145
= 38146 2125
= 38145 1
+ 14921 38127
+ 25262 38149
+ 15060 38130
+ 25411 38151
= 38152 25492
+ 15060 26630
+ 25412 17524
= 38154 38155
spec 17533 25271 17534
spec 38156 35333 38157
refl 38150
law 38159
subst 38153 38149 38025 38158 38160
+ 15060 25492
+ 25411 17524
= 38162 38163
spec 17533 25262 17534
spec 38164 38127 38165
subst 38148 38150 38140 38161 38166
refl 38144
law 38168
subst 38147 38143 38140 38167 38169
spec 17922 38128 17923
subst 38139 38144 38141 38170 38171
subst 38139 38141 38027 38142 38172
refl 38135
law 38174
subst 38138 38134 38027 38173 38175
spec 17932 38128 17933
subst 38133 38135 38028 38176 38177
* 267 17742
+ 17936 38179
* 266 17745
+ 17939 38181
= 38182 1
+ 17873 38179
+ 17878 38181
= 38185 17930
= 38181 1
* 267 17741
+ 28256 38188
* 266 17744
+ 28259 38190
= 38191 1
+ 25262 38188
+ 25411 38190
= 38194 25492
= 38190 1
* 267 253
+ 28267 38197
+ 28270 4584
= 38199 1
+ 25271 38197
+ 25412 4584
= 38202 26630
= 4584 1
* 17 3839
* 189 38205
= 4596 1
* 189 3839
* 17 38208
= 4600 6830
= 4599 1
* 3839 189
* 4594 1
* 99 231
= 38213 38214
spec 17980 189 17981
spec 38215 189 38216
* 201 189
= 4613 4834
spec 28298 17 28299
refl 38218
law 38221
subst 38219 201 3839 38220 38222
= 1 4613
* 200 1
* 188 6830
= 38225 38226
spec 28308 17 28309
spec 38227 189 38228
subst 38224 38218 38208 38229 38222
subst 38211 38218 38212 38223 38230
subst 38211 38212 35332 38217 38231
refl 38209
law 38233
subst 38210 38208 35332 38232 38234
* 3839 3839
spec 38215 3839 38216
* 201 3839
* 1 4594
= 4638 38239
refl 38238
law 38241
subst 38240 201 3839 38220 38242
= 1 4638
spec 38227 3839 38228
subst 38244 38238 38206 38245 38242
subst 38207 38238 38236 38243 38246
subst 38207 38236 38209 38237 38247
subst 38207 38209 35333 38235 38248
* 189 253
* 189 38250
= 4652 231
= 4651 1
* 17 201
= 4657 6830
refl 38254
law 38256
subst 38255 201 3839 38220 38257
* 3839 17
spec 38215 17 38216
* 201 17
= 4665 408
refl 38261
law 38263
subst 38262 201 3839 38220 38264
= 1 4665
spec 38227 17 38228
subst 38266 38261 38250 38267 38264
subst 38253 38261 38259 38265 38268
subst 38253 38259 38254 38260 38269
subst 38253 38254 38205 38258 38270
refl 38251
law 38272
subst 38252 38250 38205 38271 38273
spec 28364 253 28365
subst 38204 38251 38206 38274 38275
subst 38204 38206 35333 38249 38276
refl 38201
law 38278
subst 38203 38197 35333 38277 38279
+ 1 4584
= 38199 38281
refl 38198
law 38283
subst 38282 28267 25271 28476 38284
subst 38200 38201 38127 38280 38285
spec 28483 253 28490
subst 38196 38198 38127 38286 38287
refl 38193
law 38289
subst 38195 38188 38127 38288 38290
+ 1 38190
= 38191 38292
refl 38189
law 38294
subst 38293 28256 25262 28596 38295
subst 38192 38193 38128 38291 38296
spec 28603 17741 28604
subst 38187 38189 38128 38297 38298
refl 38184
law 38300
subst 38186 38179 38128 38299 38301
+ 1 38181
= 38182 38303
refl 38180
law 38305
subst 38304 17936 17873 18265 38306
subst 38183 38184 38129 38302 38307
spec 28618 17742 28619
subst 38126 38180 38129 38308 38309
subst 38126 38129 38028 38178 38310
refl 38123
law 38312
subst 38125 38118 38028 38311 38313
+ 1 38120
= 38121 38315
refl 38119
law 38317
subst 38316 17861 17749 18431 38318
subst 38122 38123 38029 38314 38319
spec 28634 17742 28635
subst 38024 38119 38029 38320 38321
subst 38024 38029 37608 38117 38322
* 28079 14978
* 28082 14902
= 38325 28632
refl 38324
law 38327
subst 38326 14978 17742 18489 38328
= 35396 18493
refl 35385
law 38331
subst 38330 25330 28079 28693 38332
subst 38021 38324 38022 38329 38333
subst 38021 38022 37608 38323 38334
refl 35387
law 38336
subst 38020 35385 37608 38335 38337
subst 37605 38006 37609 38018 38338
subst 37605 37609 35430 38005 38339
refl 37602
law 38341
subst 37604 35387 35430 38340 38342
+ 1 35398
= 35399 38344
= 35395 1
+ 35331 35331
+ 604 38347
+ 604 38348
+ 35327 38349
+ 35327 38350
+ 594 38351
+ 594 38352
+ 590 38353
+ 590 38354
+ 582 38355
+ 582 38356
+ 35330 14999
+ 35330 38358
+ 35329 38359
+ 35329 38360
+ 25264 38361
+ 25264 38362
+ 38357 38363
+ 35437 35437
+ 782 38365
+ 782 38366
+ 35433 38367
+ 35433 38368
+ 770 38369
+ 770 38370
+ 767 38371
+ 767 38372
+ 763 38373
+ 763 38374
+ 35436 15038
+ 35436 38376
+ 35435 38377
+ 35435 38378
+ 25383 38379
+ 25383 38380
+ 38375 38381
= 38382 1
+ 38356 38363
+ 582 38384
+ 38374 38381
+ 763 38386
= 38387 843
= 38386 1
+ 38355 38363
+ 582 38390
+ 38373 38381
+ 763 38392
= 38393 843
= 38392 1
+ 38354 38363
+ 590 38396
+ 38372 38381
+ 767 38398
= 38399 922
= 38398 1
+ 38353 38363
+ 590 38402
+ 38371 38381
+ 767 38404
= 38405 922
= 38404 1
+ 38352 38363
+ 594 38408
+ 38370 38381
+ 770 38410
= 38411 1052
= 38410 1
+ 38351 38363
+ 594 38414
+ 38369 38381
+ 770 38416
= 38417 1052
= 38416 1
+ 25264 35410
+ 25264 38420
+ 35327 38421
+ 25383 35446
+ 25383 38423
+ 35433 38424
= 38425 1
+ 35327 38420
+ 25264 38427
+ 35433 38423
+ 25383 38429
= 38430 25786
+ 35433 25786
+ 25383 35996
= 38432 38433
spec 36005 25264 36006
spec 38434 35410 38435
refl 38428
law 38437
subst 38431 38427 35412 38436 38438
spec 38434 38420 38435
subst 38426 38428 35413 38439 38440
+ 38350 38363
+ 35327 38442
+ 38368 38381
+ 35433 38444
= 38445 35996
= 38444 1
+ 25264 35409
+ 25264 38448
+ 35327 38449
+ 25383 35445
+ 25383 38451
+ 35433 38452
= 38453 1
+ 35327 38448
+ 25264 38455
+ 35433 38451
+ 25383 38457
= 38458 25786
spec 38434 35409 38435
refl 38456
law 38461
subst 38459 38455 38420 38460 38462
spec 38434 38448 38435
subst 38454 38456 38421 38463 38464
+ 38349 38363
+ 35327 38466
+ 38367 38381
+ 35433 38468
= 38469 35996
= 38468 1
+ 35329 35406
+ 35329 38472
+ 25264 38473
+ 25264 38474
+ 604 38475
+ 35435 35442
+ 35435 38477
+ 25383 38478
+ 25383 38479
+ 782 38480
= 38481 1
+ 604 38474
+ 25264 38483
+ 782 38479
+ 25383 38485
= 38486 25786
= 38485 1
+ 604 38473
+ 25264 38489
+ 782 38478
+ 25383 38491
= 38492 25786
= 38491 1
+ 604 38472
+ 35329 38495
+ 782 38477
+ 35435 38497
= 38498 36199
+ 782 36199
+ 35435 1878
= 38500 38501
spec 1887 35329 1888
spec 38502 35406 38503
refl 38496
law 38505
subst 38499 38495 35408 38504 38506
spec 38502 38472 38503
subst 38494 38496 35409 38507 38508
refl 38490
law 38510
subst 38493 38489 35409 38509 38511
spec 28930 38473 28931
subst 38488 38490 38448 38512 38513
refl 38484
law 38515
subst 38487 38483 38448 38514 38516
spec 28930 38474 28931
subst 38482 38484 38449 38517 38518
+ 38348 38363
+ 604 38520
+ 38366 38381
+ 782 38522
= 38523 1878
= 38522 1
+ 35329 35405
+ 35329 38526
+ 25264 38527
+ 25264 38528
+ 604 38529
+ 35435 35441
+ 35435 38531
+ 25383 38532
+ 25383 38533
+ 782 38534
= 38535 1
+ 604 38528
+ 25264 38537
+ 782 38533
+ 25383 38539
= 38540 25786
= 38539 1
+ 604 38527
+ 25264 38543
+ 782 38532
+ 25383 38545
= 38546 25786
= 38545 1
+ 604 38526
+ 35329 38549
+ 782 38531
+ 35435 38551
= 38552 36199
spec 38502 35405 38503
refl 38550
law 38555
subst 38553 38549 38472 38554 38556
spec 38502 38526 38503
subst 38548 38550 38473 38557 38558
refl 38544
law 38560
subst 38547 38543 38473 38559 38561
spec 28930 38527 28931
subst 38542 38544 38474 38562 38563
refl 38538
law 38565
subst 38541 38537 38474 38564 38566
spec 28930 38528 28931
subst 38536 38538 38475 38567 38568
+ 38347 38363
+ 604 38570
+ 38365 38381
+ 782 38572
= 38573 1878
= 38572 1
+ 35330 35402
+ 35330 38576
+ 35329 38577
+ 35329 38578
+ 25264 38579
+ 25264 38580
+ 35331 38581
+ 35436 35438
+ 35436 38583
+ 35435 38584
+ 35435 38585
+ 25383 38586
+ 25383 38587
+ 35437 38588
= 38589 1
+ 35331 38580
+ 25264 38591
+ 35437 38587
+ 25383 38593
= 38594 25786
= 38593 1
+ 35331 38579
+ 25264 38597
+ 35437 38586
+ 25383 38599
= 38600 25786
= 38599 1
+ 35331 38578
+ 35329 38603
+ 35437 38585
+ 35435 38605
= 38606 36199
= 38605 1
+ 35331 38577
+ 35329 38609
+ 35437 38584
+ 35435 38611
= 38612 36199
= 38611 1
+ 35331 38576
+ 35330 38615
+ 35437 38583
+ 35436 38617
= 38618 36630
+ 35437 36630
+ 35436 36922
= 38620 38621
spec 36930 35330 36931
spec 38622 35402 38623
refl 38616
law 38625
subst 38619 38615 35404 38624 38626
spec 38622 38576 38623
subst 38614 38616 35405 38627 38628
refl 38610
law 38630
subst 38613 38609 35405 38629 38631
+ 35437 36199
+ 35435 36922
= 38633 38634
spec 36930 35329 36931
spec 38635 38577 38636
subst 38608 38610 38526 38632 38637
refl 38604
law 38639
subst 38607 38603 38526 38638 38640
spec 38635 38578 38636
subst 38602 38604 38527 38641 38642
refl 38598
law 38644
subst 38601 38597 38527 38643 38645
+ 35437 25786
+ 25383 36922
= 38647 38648
spec 36930 25264 36931
spec 38649 38579 38650
subst 38596 38598 38528 38646 38651
refl 38592
law 38653
subst 38595 38591 38528 38652 38654
spec 38649 38580 38650
subst 38590 38592 38529 38655 38656
+ 35331 38363
+ 35331 38658
+ 35437 38381
+ 35437 38660
= 38661 36922
= 38660 1
+ 35331 38362
+ 25264 38664
+ 35437 38380
+ 25383 38666
= 38667 25786
= 38666 1
+ 35331 38361
+ 25264 38670
+ 35437 38379
+ 25383 38672
= 38673 25786
= 38672 1
+ 35331 38360
+ 35329 38676
+ 35437 38378
+ 35435 38678
= 38679 36199
= 38678 1
+ 35331 38359
+ 35329 38682
+ 35437 38377
+ 35435 38684
= 38685 36199
= 38684 1
+ 35331 38358
+ 35330 38688
+ 35437 38376
+ 35436 38690
= 38691 36630
spec 38622 14999 38623
refl 38689
law 38694
subst 38692 38688 38576 38693 38695
spec 38622 38358 38623
subst 38687 38689 38577 38696 38697
refl 38683
law 38699
subst 38686 38682 38577 38698 38700
spec 38635 38359 38636
subst 38681 38683 38578 38701 38702
refl 38677
law 38704
subst 38680 38676 38578 38703 38705
spec 38635 38360 38636
subst 38675 38677 38579 38706 38707
refl 38671
law 38709
subst 38674 38670 38579 38708 38710
spec 38649 38361 38650
subst 38669 38671 38580 38711 38712
refl 38665
law 38714
subst 38668 38664 38580 38713 38715
spec 38649 38362 38650
subst 38663 38665 38581 38716 38717
refl 38659
law 38719
subst 38662 38658 38581 38718 38720
+ 38365 1
+ 35437 36922
= 38722 38723
spec 37411 35331 37412
spec 38724 38363 38725
subst 38575 38659 38582 38721 38726
subst 38575 38582 38529 38657 38727
refl 38571
law 38729
subst 38574 38570 38529 38728 38730
+ 38366 1
+ 782 38722
= 38732 38733
spec 3005 38347 3006
spec 38734 38363 38735
subst 38525 38571 38530 38731 38736
subst 38525 38530 38475 38569 38737
refl 38521
law 38739
subst 38524 38520 38475 38738 38740
+ 38367 1
+ 782 38732
= 38742 38743
spec 3005 38348 3006
spec 38744 38363 38745
subst 38471 38521 38476 38741 38746
subst 38471 38476 38449 38519 38747
refl 38467
law 38749
subst 38470 38466 38449 38748 38750
+ 38368 1
+ 35433 38742
= 38752 38753
spec 37506 38349 37507
spec 38754 38363 38755
subst 38447 38467 38450 38751 38756
subst 38447 38450 38421 38465 38757
refl 38443
law 38759
subst 38446 38442 38421 38758 38760
+ 38369 1
+ 35433 38752
= 38762 38763
spec 37506 38350 37507
spec 38764 38363 38765
subst 38419 38443 38422 38761 38766
subst 38419 38422 35413 38441 38767
refl 38415
law 38769
subst 38418 38414 35413 38768 38770
+ 38370 1
+ 770 38762
= 38772 38773
spec 3105 38351 3106
spec 38774 38363 38775
subst 38413 38415 35414 38771 38776
refl 38409
law 38778
subst 38412 38408 35414 38777 38779
+ 38371 1
+ 770 38772
= 38781 38782
spec 3105 38352 3106
spec 38783 38363 38784
subst 38407 38409 35415 38780 38785
refl 38403
law 38787
subst 38406 38402 35415 38786 38788
+ 38372 1
+ 767 38781
= 38790 38791
spec 3130 38353 3131
spec 38792 38363 38793
subst 38401 38403 35416 38789 38794
refl 38397
law 38796
subst 38400 38396 35416 38795 38797
+ 38373 1
+ 767 38790
= 38799 38800
spec 3130 38354 3131
spec 38801 38363 38802
subst 38395 38397 35417 38798 38803
refl 38391
law 38805
subst 38394 38390 35417 38804 38806
+ 38374 1
+ 763 38799
= 38808 38809
spec 3155 38355 3156
spec 38810 38363 38811
subst 38389 38391 35418 38807 38812
refl 38385
law 38814
subst 38388 38384 35418 38813 38815
+ 38375 1
+ 763 38808
= 38817 38818
spec 3155 38356 3156
spec 38819 38363 38820
subst 38383 38385 35419 38816 38821
+ 38357 35383
+ 38375 35394
= 38824 38817
= 35394 1
+ 35330 14919
+ 35329 38827
+ 25264 38828
+ 38829 38829
+ 35436 15037
+ 35435 38831
+ 25383 38832
+ 38833 38833
= 38834 1
+ 38828 38829
+ 25264 38836
+ 38832 38833
+ 25383 38838
= 38839 25786
= 38838 1
+ 25264 38360
+ 35329 38842
+ 35435 25786
+ 25383 36199
= 38844 38845
spec 36208 25264 36209
spec 38846 38360 38847
+ 38827 38829
+ 35329 38849
+ 38831 38833
+ 35435 38851
= 38852 36199
= 38851 1
+ 35329 38358
+ 25264 38855
+ 35330 38856
+ 35435 38376
+ 25383 38858
+ 35436 38859
= 38860 1
+ 35330 38855
+ 25264 38862
+ 35436 38858
+ 25383 38864
= 38865 25786
+ 35436 36199
+ 35435 36630
= 38867 38868
spec 36638 35329 36639
spec 38869 38358 38870
refl 38863
law 38872
subst 38866 38862 38360 38871 38873
+ 35436 25786
+ 25383 36630
= 38875 38876
spec 36638 25264 36639
spec 38877 38855 38878
subst 38861 38863 38842 38874 38879
+ 14919 38829
+ 35330 38881
+ 15037 38833
+ 35436 38883
= 38884 36630
= 38883 1
+ 14919 38828
+ 25264 38887
+ 15037 38832
+ 25383 38889
= 38890 25786
= 38889 1
+ 14919 38827
+ 35329 38893
+ 15037 38831
+ 35435 38895
= 38896 36199
+ 15037 36630
+ 35436 16830
= 38898 38899
spec 16839 35330 16840
spec 38900 14919 38901
refl 38894
law 38903
subst 38897 38893 38358 38902 38904
+ 15037 36199
+ 35435 16830
= 38906 38907
spec 16839 35329 16840
spec 38908 38827 38909
subst 38892 38894 38855 38905 38910
refl 38888
law 38912
subst 38891 38887 38855 38911 38913
+ 15037 25786
+ 25383 16830
= 38915 38916
spec 16839 25264 16840
spec 38917 38828 38918
subst 38886 38888 38856 38914 38919
refl 38882
law 38921
subst 38885 38881 38856 38920 38922
+ 38831 1
= 38924 38899
spec 37436 14919 37437
spec 38925 38829 38926
subst 38854 38882 38857 38923 38927
subst 38854 38857 38842 38880 38928
refl 38850
law 38930
subst 38853 38849 38842 38929 38931
+ 38832 1
+ 35435 38924
= 38933 38934
spec 37481 38827 37482
spec 38935 38829 38936
subst 38841 38850 38843 38932 38937
subst 38841 38843 38362 38848 38938
refl 38837
law 38940
subst 38840 38836 38362 38939 38941
+ 38833 1
+ 25383 38933
= 38943 38944
spec 27533 38828 27534
spec 38945 38829 38946
subst 38835 38837 38363 38942 38947
+ 38829 35382
+ 38833 35393
= 38950 38943
= 35393 1
+ 28499 18297
+ 3873 3753
* 38953 38954
+ 28502 18300
+ 17965 18107
* 38956 38957
= 38958 1
+ 25264 35329
+ 38960 38827
+ 25383 35435
+ 38962 1
= 38963 38845
spec 27533 35329 27534
spec 38964 38827 38965
* 28499 38954
* 18297 38954
+ 38967 38968
* 28502 38957
* 18300 38957
+ 38970 38971
= 38972 1
+ 38960 38968
+ 38962 38971
= 38975 38963
= 38971 1
* 18297 3873
+ 38978 19157
* 18300 17965
+ 38980 19160
= 38981 1
+ 35330 19157
+ 35436 19160
= 38984 36630
refl 38983
law 38986
subst 38985 19157 14919 19229 38987
= 38981 19233
= 38980 1
* 17 30790
* 99 30792
= 38992 1
* 4051 25265
spec 19614 25265 19615
* 66 25265
* 192 25384
= 38997 29820
refl 38996
law 38999
subst 38998 66 4051 19620 39000
= 1 38997
spec 19627 25265 19628
subst 39002 38996 38991 39003 39000
subst 38993 38996 38994 39001 39004
subst 38993 38994 35330 38995 39005
* 17 34473
* 99 34475
= 39008 6830
refl 39007
law 39010
subst 39009 34473 30790 34503 39011
spec 19226 3873 19227
subst 38990 39007 38991 39012 39013
subst 38990 38991 35330 39006 39014
refl 38979
law 39016
subst 38989 38978 35330 39015 39017
subst 38982 38983 38827 38988 39018
* 18300 29443
+ 38980 19224
= 39020 39021
spec 19282 3873 19283
spec 39022 3753 39023
subst 38977 38979 38827 39019 39024
refl 38974
law 39026
subst 38976 38968 38827 39025 39027
+ 1 38971
= 38972 39029
= 38970 1
* 28499 3753
+ 29456 39032
* 28502 18107
+ 29459 39034
= 39035 1
+ 25264 39032
+ 25383 39034
= 39038 25786
= 39034 1
* 7531 3753
* 1 39041
* 25380 18107
* 5 39043
= 39044 56
= 39043 1
* 189 18093
* 188 18096
= 39048 1
* 17 29903
* 99 29905
= 39051 6830
refl 39050
law 39053
subst 39052 29903 25268 29930 39054
* 3839 613
spec 38215 613 38216
* 201 613
* 200 785
= 39059 4984
refl 39058
law 39061
subst 39060 201 3839 38220 39062
= 1 39059
spec 38227 613 38228
subst 39064 39058 39047 39065 39062
subst 39049 39058 39056 39063 39066
subst 39049 39056 39050 39057 39067
subst 39049 39050 35328 39055 39068
* 189 19189
* 188 19191
= 39071 231
refl 39070
law 39073
subst 39072 19189 18093 19214 39074
spec 29529 3753 29530
subst 39046 39070 39047 39075 39076
subst 39046 39047 35328 39069 39077
refl 39042
law 39079
subst 39045 39041 35328 39078 39080
spec 29539 3753 29540
subst 39040 39042 35329 39081 39082
refl 39037
law 39084
subst 39039 39032 35329 39083 39085
+ 1 39034
= 39035 39087
refl 39033
law 39089
subst 39088 29456 25264 29568 39090
subst 39036 39037 38960 39086 39091
spec 29575 3753 29584
subst 39031 39033 38960 39092 39093
refl 38969
law 39095
subst 39030 38967 38960 39094 39096
subst 38973 38974 38961 39028 39097
* 38956 1
+ 29537 19224
= 39099 39100
spec 29598 18297 29599
spec 39101 38954 39102
subst 38959 38969 38961 39098 39103
subst 38959 38961 38829 38966 39104
* 38953 35375
* 38956 35311
= 39107 39099
= 35311 1
+ 3873 14966
+ 17965 14890
= 39111 29443
refl 39110
law 39113
subst 39112 14966 3753 19389 39114
= 35311 19393
refl 35375
law 39117
subst 39116 25318 3873 29630 39118
subst 39109 39110 38954 39115 39119
refl 39106
law 39121
subst 39108 35375 38954 39120 39122
* 1 35311
= 35393 39124
= 35313 1
+ 38953 0
add0 38953
law 39128
+ 38953 35380
+ 38956 35312
+ 38956 1
= 39131 39132
= 35312 1
* 0 38954
spec 49 38954 310
= 35312 48
refl 35380
law 39138
subst 39137 35375 38954 39120 39139
subst 39134 39135 0 39136 39140
refl 39130
law 39142
subst 39133 35380 0 39141 39143
+ 1 35312
= 35313 39145
= 35310 1
+ 321 7419
* 194 39148
* 186 7182
= 39150 1
+ 29667 19431
+ 29669 19433
= 39153 1
+ 28499 19431
+ 28502 19433
= 39156 29674
refl 39155
law 39158
subst 39157 19431 18297 19459 39159
= 39153 19463
refl 39152
law 39162
subst 39161 29667 28499 29700 39163
subst 39154 39155 38953 39160 39164
spec 29708 7419 29709
subst 39151 39152 38953 39165 39166
= 35310 256
= 35309 1
+ 321 14963
+ 4706 14887
= 39171 29705
refl 39170
law 39173
subst 39172 14963 7419 19491 39174
= 35309 19495
refl 35373
law 39177
subst 39176 25315 321 29736 39178
subst 39169 39170 39148 39175 39179
refl 35379
law 39181
subst 39168 35373 39148 39180 39182
subst 39147 39149 38953 39167 39183
refl 35381
law 39185
subst 39146 35379 38953 39184 39186
subst 39126 39130 39127 39144 39187
subst 39126 39127 38953 39129 39188
refl 35382
law 39190
subst 39125 35381 38953 39189 39191
subst 38952 39106 38955 39123 39192
subst 38952 38955 38829 39105 39193
refl 38949
law 39195
subst 38951 35382 38829 39194 39196
+ 1 35393
= 35394 39198
= 35392 1
+ 28375 18093
* 39201 39148
+ 28378 18096
* 39203 7182
= 39204 1
+ 25264 35330
+ 35329 14919
+ 39206 39207
+ 25383 35436
+ 35435 15037
+ 39209 39210
= 39211 1
+ 35330 39207
+ 25264 39213
+ 35436 39210
+ 25383 39215
= 39216 25786
spec 38869 14919 38870
refl 39214
law 39219
subst 39217 39213 38828 39218 39220
+ 39209 1
= 39222 38876
spec 27533 35330 27534
spec 39223 39207 39224
subst 39212 39214 38829 39221 39225
* 28375 39148
* 18093 39148
+ 39227 39228
* 28378 7182
* 18096 7182
+ 39230 39231
= 39232 1
+ 39206 39228
+ 39209 39231
= 39235 39222
= 39231 1
* 18093 321
+ 39238 19545
* 18096 4706
+ 39240 19548
= 39241 1
+ 35329 19545
+ 35435 19548
= 39244 36199
refl 39243
law 39246
subst 39245 19545 14919 19601 39247
= 39241 19605
= 39240 1
* 17 30846
* 99 30848
= 39252 1
* 370 25268
spec 19242 25268 19243
* 67 25268
* 122 25387
= 39257 29367
refl 39256
law 39259
subst 39258 67 370 19250 39260
= 1 39257
spec 3759 25268 19255
subst 39262 39256 39251 39263 39260
subst 39253 39256 39254 39261 39264
subst 39253 39254 35329 39255 39265
* 17 34628
* 99 34630
= 39268 6830
refl 39267
law 39270
subst 39269 34628 30846 34658 39271
spec 19598 321 19599
subst 39250 39267 39251 39272 39273
subst 39250 39251 35329 39266 39274
refl 39239
law 39276
subst 39249 39238 35329 39275 39277
subst 39242 39243 39207 39248 39278
* 18096 29705
+ 39240 19596
= 39280 39281
spec 19655 321 19656
spec 39282 7419 39283
subst 39237 39239 39207 39279 39284
refl 39234
law 39286
subst 39236 39228 39207 39285 39287
+ 1 39231
= 39232 39289
= 39230 1
* 28375 7419
+ 29883 39292
* 28378 4974
+ 29886 39294
= 39295 1
+ 25264 39292
+ 25383 39294
= 39298 25786
= 39294 1
* 7531 7419
* 5 39301
* 25380 4974
* 17 39303
= 39304 67
= 39303 1
* 189 18297
* 188 18300
= 39308 1
* 17 29476
* 99 29478
= 39311 6830
refl 39310
law 39313
subst 39312 29476 25265 29503 39314
* 3839 609
spec 38215 609 38216
* 201 609
* 200 818
= 39319 5481
refl 39318
law 39321
subst 39320 201 3839 38220 39322
= 1 39319
spec 38227 609 38228
subst 39324 39318 39307 39325 39322
subst 39309 39318 39316 39323 39326
subst 39309 39316 39310 39317 39327
subst 39309 39310 35326 39315 39328
* 189 19431
* 188 19433
= 39331 231
refl 39330
law 39333
subst 39332 19431 18297 19459 39334
spec 29529 7419 29530
subst 39306 39330 39307 39335 39336
subst 39306 39307 35326 39329 39337
refl 39302
law 39339
subst 39305 39301 35326 39338 39340
spec 29962 7419 29963
subst 39300 39302 35330 39341 39342
refl 39297
law 39344
subst 39299 39292 35330 39343 39345
+ 1 39294
= 39295 39347
refl 39293
law 39349
subst 39348 29883 25264 30009 39350
subst 39296 39297 39206 39346 39351
spec 30016 7419 30025
subst 39291 39293 39206 39352 39353
refl 39229
law 39355
subst 39290 39227 39206 39354 39356
subst 39233 39234 39208 39288 39357
* 39203 1
+ 29960 19596
= 39359 39360
spec 30039 18093 30040
spec 39361 39148 39362
subst 39205 39229 39208 39358 39363
subst 39205 39208 38829 39226 39364
* 39201 35373
* 39203 35309
= 39367 39359
refl 39366
law 39369
subst 39368 35373 39148 39180 39370
* 1 35309
= 35392 39372
= 35317 1
+ 0 39201
spec 3 39201 310
+ 0 35376
+ 0 35316
= 39378 2
= 35316 1
* 194 38954
* 186 38957
= 39382 1
+ 29399 19189
+ 29401 19191
= 39385 1
+ 28375 19189
+ 28378 19191
= 39388 30068
refl 39387
law 39390
subst 39389 19189 18093 19214 39391
= 39385 19767
refl 39384
law 39394
subst 39393 29399 28375 29426 39395
subst 39386 39387 39201 39392 39396
spec 30080 3753 30081
subst 39383 39384 39201 39397 39398
= 35316 256
refl 35376
law 39401
subst 39400 35375 38954 39120 39402
subst 39380 39381 39201 39399 39403
refl 39377
law 39405
subst 39379 35376 39201 39404 39406
+ 1 35316
= 35317 39408
= 35315 1
* 0 39148
spec 49 39148 310
= 35315 48
refl 35374
law 39414
subst 39413 35373 39148 39180 39415
subst 39410 39411 0 39412 39416
refl 35377
law 39418
subst 39409 35374 0 39417 39419
subst 39374 39377 39375 39407 39420
subst 39374 39375 39201 39376 39421
refl 35378
law 39423
subst 39373 35377 39201 39422 39424
subst 39200 39366 39202 39371 39425
subst 39200 39202 38829 39365 39426
refl 35383
law 39428
subst 39199 35378 38829 39427 39429
subst 38826 38949 38830 39197 39430
subst 38826 38830 38363 38948 39431
refl 38823
law 39433
subst 38825 35383 38363 39432 39434
+ 1 35394
= 35395 39436
= 35391 1
+ 604 35331
+ 35327 39439
+ 594 39440
+ 590 39441
+ 582 39442
+ 39443 39443
+ 782 35437
+ 35433 39445
+ 770 39446
+ 767 39447
+ 763 39448
+ 39449 39449
= 39450 1
+ 39442 39443
+ 582 39452
+ 39448 39449
+ 763 39454
= 39455 843
= 39454 1
+ 582 38354
+ 590 39458
spec 7753 38354 7754
+ 39441 39443
+ 590 39461
+ 39447 39449
+ 767 39463
= 39464 922
= 39463 1
+ 590 38352
+ 582 39467
+ 594 39468
+ 767 38370
+ 763 39470
+ 770 39471
= 39472 1
+ 594 39467
+ 582 39474
+ 770 39470
+ 763 39476
= 39477 843
spec 7776 38352 7777
refl 39475
law 39480
subst 39478 39474 38354 39479 39481
spec 7784 39467 7785
subst 39473 39475 39458 39482 39483
+ 39440 39443
+ 594 39485
+ 39446 39449
+ 770 39487
= 39488 1052
= 39487 1
+ 594 38350
+ 590 39491
+ 582 39492
+ 35327 39493
+ 770 38368
+ 767 39495
+ 763 39496
+ 35433 39497
= 39498 1
+ 35327 39492
+ 582 39500
+ 35433 39496
+ 763 39502
= 39503 843
= 39502 1
+ 35327 39491
+ 590 39506
+ 35433 39495
+ 767 39508
= 39509 922
+ 35433 1052
+ 770 35996
= 39511 39512
spec 36005 594 36006
spec 39513 38350 39514
refl 39507
law 39516
subst 39510 39506 38352 39515 39517
+ 35433 922
+ 767 35996
= 39519 39520
spec 36005 590 36006
spec 39521 39491 39522
subst 39505 39507 39467 39518 39523
refl 39501
law 39525
subst 39504 39500 39467 39524 39526
+ 35433 843
+ 763 35996
= 39528 39529
spec 36005 582 36006
spec 39530 39492 39531
subst 39499 39501 39468 39527 39532
+ 39439 39443
+ 35327 39534
+ 39445 39449
+ 35433 39536
= 39537 35996
= 39536 1
+ 35327 38348
+ 594 39540
+ 590 39541
+ 582 39542
+ 604 39543
+ 35433 38366
+ 770 39545
+ 767 39546
+ 763 39547
+ 782 39548
= 39549 1
+ 604 39542
+ 582 39551
+ 782 39547
+ 763 39553
= 39554 843
= 39553 1
+ 604 39541
+ 590 39557
+ 782 39546
+ 767 39559
= 39560 922
= 39559 1
+ 604 39540
+ 594 39563
+ 782 39545
+ 770 39565
= 39566 1052
+ 782 35996
+ 35433 1878
= 39568 39569
spec 1887 35327 1888
spec 39570 38348 39571
refl 39564
law 39573
subst 39567 39563 38350 39572 39574
spec 7881 39540 7882
subst 39562 39564 39491 39575 39576
refl 39558
law 39578
subst 39561 39557 39491 39577 39579
spec 7890 39541 7891
subst 39556 39558 39492 39580 39581
refl 39552
law 39583
subst 39555 39551 39492 39582 39584
spec 7899 39542 7900
subst 39550 39552 39493 39585 39586
+ 35331 39443
+ 604 39588
+ 35437 39449
+ 782 39590
= 39591 1878
= 39590 1
+ 35331 39442
+ 582 39594
+ 35437 39448
+ 763 39596
= 39597 843
= 39596 1
+ 35331 39441
+ 590 39600
+ 35437 39447
+ 767 39602
= 39603 922
= 39602 1
+ 35331 39440
+ 594 39606
+ 35437 39446
+ 770 39608
= 39609 1052
= 39608 1
+ 35331 39439
+ 35327 39612
+ 35437 39445
+ 35433 39614
= 39615 35996
+ 35437 1878
+ 782 36922
= 39617 39618
spec 36930 604 36931
spec 39619 35331 39620
refl 39613
law 39622
subst 39616 39612 38348 39621 39623
+ 35437 35996
+ 35433 36922
= 39625 39626
spec 36930 35327 36931
spec 39627 39439 39628
subst 39611 39613 39540 39624 39629
refl 39607
law 39631
subst 39610 39606 39540 39630 39632
+ 35437 1052
+ 770 36922
= 39634 39635
spec 36930 594 36931
spec 39636 39440 39637
subst 39605 39607 39541 39633 39638
refl 39601
law 39640
subst 39604 39600 39541 39639 39641
+ 35437 922
+ 767 36922
= 39643 39644
spec 36930 590 36931
spec 39645 39441 39646
subst 39599 39601 39542 39642 39647
refl 39595
law 39649
subst 39598 39594 39542 39648 39650
+ 35437 843
+ 763 36922
= 39652 39653
spec 36930 582 36931
spec 39654 39442 39655
subst 39593 39595 39543 39651 39656
refl 39589
law 39658
subst 39592 39588 39543 39657 39659
+ 39445 1
= 39661 39618
spec 3005 35331 3006
spec 39662 39443 39663
subst 39539 39589 39544 39660 39664
subst 39539 39544 39493 39587 39665
refl 39535
law 39667
subst 39538 39534 39493 39666 39668
+ 39446 1
+ 35433 39661
= 39670 39671
spec 37506 39439 37507
spec 39672 39443 39673
subst 39490 39535 39494 39669 39674
subst 39490 39494 39468 39533 39675
refl 39486
law 39677
subst 39489 39485 39468 39676 39678
+ 39447 1
+ 770 39670
= 39680 39681
spec 3105 39440 3106
spec 39682 39443 39683
subst 39466 39486 39469 39679 39684
subst 39466 39469 39458 39484 39685
refl 39462
law 39687
subst 39465 39461 39458 39686 39688
+ 39448 1
+ 767 39680
= 39690 39691
spec 3130 39441 3131
spec 39692 39443 39693
subst 39457 39462 39459 39689 39694
subst 39457 39459 38356 39460 39695
refl 39453
law 39697
subst 39456 39452 38356 39696 39698
+ 39449 1
+ 763 39690
= 39700 39701
spec 3155 39442 3156
spec 39702 39443 39703
subst 39451 39453 38357 39699 39704
+ 39443 35371
+ 39449 35390
= 39707 39700
= 35390 1
+ 8026 3839
+ 8025 39710
* 39711 8030
+ 8033 4594
+ 8032 39713
* 39714 8038
= 39715 1
+ 590 39440
+ 8041 39717
+ 767 39446
+ 8044 39719
= 39720 1
+ 594 39717
+ 582 39722
+ 770 39719
+ 763 39724
= 39725 843
spec 7776 39440 7777
refl 39723
law 39728
subst 39726 39722 39442 39727 39729
spec 8058 39717 8059
subst 39721 39723 39443 39730 39731
* 39710 8030
+ 8062 39733
* 39713 8038
+ 8065 39735
= 39736 1
+ 8041 39733
+ 8044 39735
= 39739 8057
= 39735 1
+ 35327 35331
+ 8073 39742
+ 35433 35437
+ 8076 39744
= 39745 1
+ 604 39742
+ 590 39747
+ 782 39744
+ 767 39749
= 39750 922
spec 39570 35331 39571
refl 39748
law 39753
subst 39751 39747 39440 39752 39754
spec 8090 39742 8091
subst 39746 39748 39717 39755 39756
* 3839 8030
+ 8094 39758
* 4594 8038
+ 8097 39760
= 39761 1
+ 8073 39758
+ 8076 39760
= 39764 8089
= 39760 1
* 3839 4640
* 3839 8029
+ 39767 39768
* 4594 8036
* 4594 8037
+ 39770 39771
= 39772 1
+ 35327 39768
+ 35433 39771
= 39775 35996
= 39771 1
* 17 29358
* 99 29360
= 39779 1
* 4051 25268
spec 19614 25268 19615
* 66 25268
* 192 25387
= 39784 29367
refl 39783
law 39786
subst 39785 66 4051 19620 39787
= 1 39784
spec 19627 25268 19628
subst 39789 39783 39778 39790 39787
subst 39780 39783 39781 39788 39791
subst 39780 39781 35331 39782 39792
* 17 35001
* 99 35003
= 39795 6830
refl 39794
law 39797
subst 39796 35001 29358 35026 39798
spec 38215 8029 38216
subst 39777 39794 39778 39799 39800
subst 39777 39778 35331 39793 39801
refl 39774
law 39803
subst 39776 39768 35331 39802 39804
+ 1 39771
= 39772 39806
= 39770 1
* 17 29811
* 99 29813
= 39810 1
* 370 25265
spec 19242 25265 19243
* 67 25265
* 122 25384
= 39815 29820
refl 39814
law 39817
subst 39816 67 370 19250 39818
= 1 39815
spec 3759 25265 19255
subst 39820 39814 39809 39821 39818
subst 39811 39814 39812 39819 39822
subst 39811 39812 35327 39813 39823
* 17 35049
* 99 35051
= 39826 6830
refl 39825
law 39828
subst 39827 35049 29811 35074 39829
spec 38215 4640 38216
subst 39808 39825 39809 39830 39831
subst 39808 39809 35327 39824 39832
refl 39769
law 39834
subst 39807 39767 35327 39833 39835
subst 39773 39774 39742 39805 39836
* 4594 8226
+ 39770 38213
= 39838 39839
* 609 8
+ 8783 4606
= 39841 39842
all 39843
spec 71 3839 310
spec 39844 4640 39845
spec 39840 8029 39846
subst 39766 39769 39742 39837 39847
refl 39763
law 39849
subst 39765 39758 39742 39848 39850
+ 1 39760
= 39761 39852
refl 39759
law 39854
subst 39853 8094 8073 8425 39855
subst 39762 39763 39743 39851 39856
* 39713 1
+ 8317 38213
= 39858 39859
spec 8437 3839 8438
spec 39860 8030 39861
subst 39741 39759 39743 39857 39862
subst 39741 39743 39717 39757 39863
refl 39738
law 39865
subst 39740 39733 39717 39864 39866
+ 1 39735
= 39736 39868
refl 39734
law 39870
subst 39869 8062 8041 8566 39871
subst 39737 39738 39718 39867 39872
* 39714 1
+ 8478 39858
= 39874 39875
spec 8578 39710 8579
spec 39876 8030 39877
subst 39716 39734 39718 39873 39878
subst 39716 39718 39443 39732 39879
* 39711 35367
* 39714 35306
= 39882 39874
= 35306 1
= 35306 8681
= 35305 1
= 35305 17711
refl 35366
law 39888
subst 39887 553 0 28056 39889
subst 39886 17704 4154 17710 39890
subst 39886 4154 0 4156 39891
refl 35367
law 39893
subst 39885 35366 0 39892 39894
subst 39884 8590 8588 8680 39895
subst 39884 8588 8030 8589 39896
refl 39881
law 39898
subst 39883 35367 8030 39897 39899
* 1 35306
= 35390 39901
= 35303 1
+ 3839 8701
+ 4594 8703
= 39905 1
+ 3839 8026
+ 8025 39907
+ 4594 8033
+ 8032 39909
= 39910 8710
+ 4594 1
+ 1 4594
= 39912 39913
spec 15 3839 310
spec 39914 8026 39915
refl 39908
law 39917
subst 39911 39907 39710 39916 39918
+ 4594 8710
+ 8032 39912
= 39920 39921
+ 609 8
+ 5 8712
= 39923 39924
all 39925
spec 34 3839 310
spec 39926 8025 39927
spec 39922 8026 39928
subst 39906 39908 39711 39919 39929
+ 3839 666
+ 4594 416
= 39932 39912
refl 39931
law 39934
subst 39933 666 8701 8820 39935
= 35303 8824
= 35302 1
+ 0 3839
spec 3 3839 310
+ 0 201
+ 0 200
= 39942 2
refl 39941
law 39944
subst 39943 201 3839 38220 39945
+ 1 200
= 35302 39947
refl 35368
law 39949
subst 39948 517 0 5945 39950
subst 39938 39941 39939 39946 39951
subst 39938 39939 3839 39940 39952
refl 35369
law 39954
subst 39937 35368 3839 39953 39955
subst 39903 39931 39904 39936 39956
subst 39903 39904 39711 39930 39957
refl 35371
law 39959
subst 39902 35369 39711 39958 39960
subst 39709 39881 39712 39900 39961
subst 39709 39712 39443 39880 39962
refl 39706
law 39964
subst 39708 35371 39443 39963 39965
+ 1 35390
= 35391 39967
= 35389 1
* 8030 39711
* 8038 39714
= 39971 1
+ 590 35327
+ 582 39973
+ 594 39439
+ 39974 39975
+ 767 35433
+ 763 39977
+ 770 39445
+ 39978 39979
= 39980 1
+ 39973 39975
+ 582 39982
+ 39977 39979
+ 763 39984
= 39985 843
= 39984 1
+ 35327 39975
+ 590 39988
+ 35433 39979
+ 767 39990
= 39991 922
spec 39513 39439 39514
refl 39989
law 39994
subst 39992 39988 39441 39993 39995
+ 39977 1
= 39997 39520
spec 3130 35327 3131
spec 39998 39975 39999
subst 39987 39989 39442 39996 40000
refl 39983
law 40002
subst 39986 39982 39442 40001 40003
+ 39978 1
+ 763 39997
= 40005 40006
spec 3155 39973 3156
spec 40007 39975 40008
subst 39981 39983 39443 40004 40009
* 4640 39711
* 8029 39711
+ 40011 40012
* 8036 39714
* 8037 39714
+ 40014 40015
= 40016 1
+ 39974 40012
+ 39978 40015
= 40019 40005
= 40015 1
* 8029 39710
+ 8911 40022
* 8037 39713
+ 8914 40024
= 40025 1
+ 594 40022
+ 770 40024
= 40028 1052
= 40024 1
* 8029 3839
+ 8922 40031
* 8037 4594
+ 8925 40033
= 40034 1
+ 604 40031
+ 782 40033
= 40037 1878
= 40033 1
* 613 3839
* 5 40040
* 785 4594
* 17 40042
= 40043 67
= 40042 1
* 17 7531
* 197 40046
* 99 25380
* 189 40048
= 40049 1
* 3753 7531
spec 18110 7531 18111
* 234 7531
* 214 25380
= 40054 28396
refl 40053
law 40056
subst 40055 234 3753 18116 40057
= 1 40054
spec 18123 7531 18124
subst 40059 40053 40047 40060 40057
subst 40050 40053 40051 40058 40061
subst 40050 40051 35328 40052 40062
* 194 3839
* 197 40064
* 186 4594
* 189 40066
= 40067 224
= 40066 1
* 17 7539
* 99 29406
= 40071 6830
refl 40070
law 40073
subst 40072 7539 7531 29409 40074
* 4708 189
spec 18213 189 18214
* 340 189
* 18203 188
= 40079 4834
refl 40078
law 40081
subst 40080 340 4708 18206 40082
= 1 40079
spec 18225 189 18226
subst 40084 40078 40064 40085 40082
subst 40069 40078 40076 40083 40086
subst 40069 40076 40070 40077 40087
subst 40069 40070 40046 40075 40088
refl 40065
law 40090
subst 40068 40064 40046 40089 40091
spec 3970 3839 3971
subst 40045 40065 40047 40092 40093
subst 40045 40047 35328 40063 40094
refl 40041
law 40096
subst 40044 40040 35328 40095 40097
spec 8994 3839 8995
subst 40039 40041 35331 40098 40099
refl 40036
law 40101
subst 40038 40031 35331 40100 40102
+ 1 40033
= 40034 40104
refl 40032
law 40106
subst 40105 8922 604 9069 40107
subst 40035 40036 39439 40103 40108
spec 9076 3839 9085
subst 40030 40032 39439 40109 40110
refl 40027
law 40112
subst 40029 40022 39439 40111 40113
+ 1 40024
= 40025 40115
refl 40023
law 40117
subst 40116 8911 594 9154 40118
subst 40026 40027 39975 40114 40119
spec 9161 39710 9162
subst 40021 40023 39975 40120 40121
refl 40018
law 40123
subst 40020 40012 39975 40122 40124
+ 1 40015
= 40016 40126
= 40014 1
* 4640 39710
+ 9171 40129
* 8036 39713
+ 9174 40131
= 40132 1
+ 582 40129
+ 763 40131
= 40135 843
= 40131 1
* 4640 3839
+ 9182 40138
* 8036 4594
+ 9185 40140
= 40141 1
+ 590 40138
+ 767 40140
= 40144 922
= 40140 1
* 609 3839
* 1 40147
* 818 4594
* 5 40149
= 40150 56
= 40149 1
* 114 40046
* 197 40048
= 40154 1
* 7419 7531
spec 18313 7531 18314
* 120 7531
* 226 25380
= 40159 28396
refl 40158
law 40161
subst 40160 120 7419 18319 40162
= 1 40159
spec 18326 7531 18327
subst 40164 40158 40153 40165 40162
subst 40155 40158 40156 40163 40166
subst 40155 40156 35326 40157 40167
* 114 40064
* 197 40066
= 40170 494
refl 40169
law 40172
subst 40171 40064 40046 40089 40173
spec 4278 3839 4279
subst 40152 40169 40153 40174 40175
subst 40152 40153 35326 40168 40176
refl 40148
law 40178
subst 40151 40147 35326 40177 40179
spec 9229 3839 9230
subst 40146 40148 35327 40180 40181
refl 40143
law 40183
subst 40145 40138 35327 40182 40184
+ 1 40140
= 40141 40186
refl 40139
law 40188
subst 40187 9182 590 9258 40189
subst 40142 40143 39973 40185 40190
spec 9265 3839 9274
subst 40137 40139 39973 40191 40192
refl 40134
law 40194
subst 40136 40129 39973 40193 40195
+ 1 40131
= 40132 40197
refl 40130
law 40199
subst 40198 9171 582 9318 40200
subst 40133 40134 39974 40196 40201
spec 9325 39710 9326
subst 40128 40130 39974 40202 40203
refl 40013
law 40205
subst 40127 40011 39974 40204 40206
subst 40017 40018 39976 40125 40207
spec 9335 39711 9342
subst 39972 40013 39976 40208 40209
subst 39972 39976 39443 40010 40210
* 8030 35369
* 8038 35303
= 40213 9333
refl 40212
law 40215
subst 40214 35369 39711 39958 40216
* 1 35303
= 35389 40218
refl 35370
law 40220
subst 40219 35367 8030 39897 40221
subst 39969 40212 39970 40217 40222
subst 39969 39970 39443 40211 40223
refl 35372
law 40225
subst 39968 35370 39443 40224 40226
subst 39438 39706 39444 39966 40227
subst 39438 39444 38357 39705 40228
refl 35384
law 40230
subst 39437 35372 38357 40229 40231
subst 38346 38823 38364 39435 40232
subst 38346 38364 35419 38822 40233
refl 35388
law 40235
subst 38345 35384 35419 40234 40236
subst 35401 37602 35431 38343 40237
subst 35401 35431 35365 37601 40238
subst 35400 35388 35365 40239 40236
+ 35331 35420
+ 35331 40241
+ 35330 40242
+ 35330 40243
+ 25271 40244
+ 605 40245
+ 603 40246
+ 35329 40247
+ 35329 40248
+ 35327 40249
+ 35327 40250
+ 592 40251
+ 592 40252
+ 592 40253
+ 592 40254
+ 25262 40255
+ 585 40256
+ 578 40257
+ 25264 20703
+ 25264 40259
+ 594 40260
+ 594 40261
+ 590 40262
+ 590 40263
+ 582 40264
+ 582 40265
+ 40258 40266
+ 35437 35457
+ 35437 40268
+ 35436 40269
+ 35436 40270
+ 25412 40271
+ 816 40272
+ 815 40273
+ 35435 40274
+ 35435 40275
+ 35433 40276
+ 35433 40277
+ 814 40278
+ 814 40279
+ 814 40280
+ 814 40281
+ 25411 40282
+ 811 40283
+ 809 40284
+ 25383 20732
+ 25383 40286
+ 770 40287
+ 770 40288
+ 767 40289
+ 767 40290
+ 763 40291
+ 763 40292
+ 40285 40293
= 40294 1
+ 40257 40266
+ 578 40296
+ 40284 40293
+ 809 40298
= 40299 841
= 40298 1
+ 582 35361
+ 582 40302
+ 585 40303
+ 767 35516
+ 25411 40305
+ 763 40306
+ 763 40307
+ 811 40308
= 40309 1
+ 585 40302
+ 582 40311
+ 811 40307
+ 763 40313
= 40314 843
spec 9456 35361 9462
refl 40312
law 40317
subst 40315 40311 35363 40316 40318
spec 9456 40302 9462
subst 40310 40312 35364 40319 40320
+ 40256 40266
+ 585 40322
+ 40283 40293
+ 811 40324
= 40325 918
= 40324 1
+ 582 35360
+ 582 40328
+ 25262 40329
+ 763 40305
+ 763 40331
+ 25411 40332
= 40333 1
+ 25262 40328
+ 582 40335
+ 25411 40331
+ 763 40337
= 40338 843
spec 31073 35360 31079
refl 40336
law 40341
subst 40339 40335 40302 40340 40342
spec 31073 40328 31079
subst 40334 40336 40303 40343 40344
+ 40255 40266
+ 25262 40346
+ 40282 40293
+ 25411 40348
= 40349 25492
= 40348 1
+ 590 35357
+ 590 40352
+ 582 40353
+ 582 40354
+ 592 40355
+ 767 35514
+ 767 40357
+ 763 40358
+ 763 40359
+ 814 40360
= 40361 1
+ 592 40354
+ 582 40363
+ 814 40359
+ 763 40365
= 40366 843
= 40365 1
+ 592 40353
+ 582 40369
+ 814 40358
+ 763 40371
= 40372 843
= 40371 1
+ 592 40352
+ 590 40375
+ 814 40357
+ 767 40377
= 40378 922
spec 9538 35357 9544
refl 40376
law 40381
subst 40379 40375 35359 40380 40382
spec 9538 40352 9544
subst 40374 40376 35360 40383 40384
refl 40370
law 40386
subst 40373 40369 35360 40385 40387
spec 9556 40353 9557
subst 40368 40370 40328 40388 40389
refl 40364
law 40391
subst 40367 40363 40328 40390 40392
spec 9556 40354 9557
subst 40362 40364 40329 40393 40394
+ 40254 40266
+ 592 40396
+ 40281 40293
+ 814 40398
= 40399 1037
= 40398 1
+ 590 35356
+ 590 40402
+ 582 40403
+ 582 40404
+ 592 40405
+ 767 35513
+ 767 40407
+ 763 40408
+ 763 40409
+ 814 40410
= 40411 1
+ 592 40404
+ 582 40413
+ 814 40409
+ 763 40415
= 40416 843
= 40415 1
+ 592 40403
+ 582 40419
+ 814 40408
+ 763 40421
= 40422 843
= 40421 1
+ 592 40402
+ 590 40425
+ 814 40407
+ 767 40427
= 40428 922
spec 9538 35356 9544
refl 40426
law 40431
subst 40429 40425 40352 40430 40432
spec 9538 40402 9544
subst 40424 40426 40353 40433 40434
refl 40420
law 40436
subst 40423 40419 40353 40435 40437
spec 9556 40403 9557
subst 40418 40420 40354 40438 40439
refl 40414
law 40441
subst 40417 40413 40354 40440 40442
spec 9556 40404 9557
subst 40412 40414 40355 40443 40444
+ 40253 40266
+ 592 40446
+ 40280 40293
+ 814 40448
= 40449 1037
= 40448 1
+ 590 35355
+ 590 40452
+ 582 40453
+ 582 40454
+ 592 40455
+ 767 35512
+ 767 40457
+ 763 40458
+ 763 40459
+ 814 40460
= 40461 1
+ 592 40454
+ 582 40463
+ 814 40459
+ 763 40465
= 40466 843
= 40465 1
+ 592 40453
+ 582 40469
+ 814 40458
+ 763 40471
= 40472 843
= 40471 1
+ 592 40452
+ 590 40475
+ 814 40457
+ 767 40477
= 40478 922
spec 9538 35355 9544
refl 40476
law 40481
subst 40479 40475 40402 40480 40482
spec 9538 40452 9544
subst 40474 40476 40403 40483 40484
refl 40470
law 40486
subst 40473 40469 40403 40485 40487
spec 9556 40453 9557
subst 40468 40470 40404 40488 40489
refl 40464
law 40491
subst 40467 40463 40404 40490 40492
spec 9556 40454 9557
subst 40462 40464 40405 40493 40494
+ 40252 40266
+ 592 40496
+ 40279 40293
+ 814 40498
= 40499 1037
= 40498 1
+ 590 35354
+ 590 40502
+ 582 40503
+ 582 40504
+ 592 40505
+ 767 35511
+ 767 40507
+ 763 40508
+ 763 40509
+ 814 40510
= 40511 1
+ 592 40504
+ 582 40513
+ 814 40509
+ 763 40515
= 40516 843
= 40515 1
+ 592 40503
+ 582 40519
+ 814 40508
+ 763 40521
= 40522 843
= 40521 1
+ 592 40502
+ 590 40525
+ 814 40507
+ 767 40527
= 40528 922
spec 9538 35354 9544
refl 40526
law 40531
subst 40529 40525 40452 40530 40532
spec 9538 40502 9544
subst 40524 40526 40453 40533 40534
refl 40520
law 40536
subst 40523 40519 40453 40535 40537
spec 9556 40503 9557
subst 40518 40520 40454 40538 40539
refl 40514
law 40541
subst 40517 40513 40454 40540 40542
spec 9556 40504 9557
subst 40512 40514 40455 40543 40544
+ 40251 40266
+ 592 40546
+ 40278 40293
+ 814 40548
= 40549 1037
= 40548 1
+ 25264 35349
+ 25264 40552
+ 594 40553
+ 594 40554
+ 590 40555
+ 590 40556
+ 582 40557
+ 582 40558
+ 35327 40559
+ 25383 35506
+ 25383 40561
+ 770 40562
+ 770 40563
+ 767 40564
+ 767 40565
+ 763 40566
+ 763 40567
+ 35433 40568
= 40569 1
+ 35327 40558
+ 582 40571
+ 35433 40567
+ 763 40573
= 40574 843
= 40573 1
+ 35327 40557
+ 582 40577
+ 35433 40566
+ 763 40579
= 40580 843
= 40579 1
+ 35327 40556
+ 590 40583
+ 35433 40565
+ 767 40585
= 40586 922
= 40585 1
+ 35327 40555
+ 590 40589
+ 35433 40564
+ 767 40591
= 40592 922
= 40591 1
+ 35327 40554
+ 594 40595
+ 35433 40563
+ 770 40597
= 40598 1052
= 40597 1
+ 35327 40553
+ 594 40601
+ 35433 40562
+ 770 40603
= 40604 1052
= 40603 1
+ 35327 40552
+ 25264 40607
+ 35433 40561
+ 25383 40609
= 40610 25786
spec 38434 35349 38435
refl 40608
law 40613
subst 40611 40607 35351 40612 40614
spec 38434 40552 38435
subst 40606 40608 35352 40615 40616
refl 40602
law 40618
subst 40605 40601 35352 40617 40619
spec 39513 40553 39514
subst 40600 40602 35353 40620 40621
refl 40596
law 40623
subst 40599 40595 35353 40622 40624
spec 39513 40554 39514
subst 40594 40596 35354 40625 40626
refl 40590
law 40628
subst 40593 40589 35354 40627 40629
spec 39521 40555 39522
subst 40588 40590 40502 40630 40631
refl 40584
law 40633
subst 40587 40583 40502 40632 40634
spec 39521 40556 39522
subst 40582 40584 40503 40635 40636
refl 40578
law 40638
subst 40581 40577 40503 40637 40639
spec 39530 40557 39531
subst 40576 40578 40504 40640 40641
refl 40572
law 40643
subst 40575 40571 40504 40642 40644
spec 39530 40558 39531
subst 40570 40572 40505 40645 40646
+ 40250 40266
+ 35327 40648
+ 40277 40293
+ 35433 40650
= 40651 35996
= 40650 1
+ 25264 35348
+ 25264 40654
+ 594 40655
+ 594 40656
+ 590 40657
+ 590 40658
+ 582 40659
+ 582 40660
+ 35327 40661
+ 25383 35505
+ 25383 40663
+ 770 40664
+ 770 40665
+ 767 40666
+ 767 40667
+ 763 40668
+ 763 40669
+ 35433 40670
= 40671 1
+ 35327 40660
+ 582 40673
+ 35433 40669
+ 763 40675
= 40676 843
= 40675 1
+ 35327 40659
+ 582 40679
+ 35433 40668
+ 763 40681
= 40682 843
= 40681 1
+ 35327 40658
+ 590 40685
+ 35433 40667
+ 767 40687
= 40688 922
= 40687 1
+ 35327 40657
+ 590 40691
+ 35433 40666
+ 767 40693
= 40694 922
= 40693 1
+ 35327 40656
+ 594 40697
+ 35433 40665
+ 770 40699
= 40700 1052
= 40699 1
+ 35327 40655
+ 594 40703
+ 35433 40664
+ 770 40705
= 40706 1052
= 40705 1
+ 35327 40654
+ 25264 40709
+ 35433 40663
+ 25383 40711
= 40712 25786
spec 38434 35348 38435
refl 40710
law 40715
subst 40713 40709 40552 40714 40716
spec 38434 40654 38435
subst 40708 40710 40553 40717 40718
refl 40704
law 40720
subst 40707 40703 40553 40719 40721
spec 39513 40655 39514
subst 40702 40704 40554 40722 40723
refl 40698
law 40725
subst 40701 40697 40554 40724 40726
spec 39513 40656 39514
subst 40696 40698 40555 40727 40728
refl 40692
law 40730
subst 40695 40691 40555 40729 40731
spec 39521 40657 39522
subst 40690 40692 40556 40732 40733
refl 40686
law 40735
subst 40689 40685 40556 40734 40736
spec 39521 40658 39522
subst 40684 40686 40557 40737 40738
refl 40680
law 40740
subst 40683 40679 40557 40739 40741
spec 39530 40659 39531
subst 40678 40680 40558 40742 40743
refl 40674
law 40745
subst 40677 40673 40558 40744 40746
spec 39530 40660 39531
subst 40672 40674 40559 40747 40748
+ 40249 40266
+ 35327 40750
+ 40276 40293
+ 35433 40752
= 40753 35996
= 40752 1
+ 25264 35347
+ 25264 40756
+ 594 40757
+ 594 40758
+ 590 40759
+ 590 40760
+ 582 40761
+ 582 40762
+ 35329 40763
+ 25383 35504
+ 25383 40765
+ 770 40766
+ 770 40767
+ 767 40768
+ 767 40769
+ 763 40770
+ 763 40771
+ 35435 40772
= 40773 1
+ 35329 40762
+ 582 40775
+ 35435 40771
+ 763 40777
= 40778 843
= 40777 1
+ 35329 40761
+ 582 40781
+ 35435 40770
+ 763 40783
= 40784 843
= 40783 1
+ 35329 40760
+ 590 40787
+ 35435 40769
+ 767 40789
= 40790 922
= 40789 1
+ 35329 40759
+ 590 40793
+ 35435 40768
+ 767 40795
= 40796 922
= 40795 1
+ 35329 40758
+ 594 40799
+ 35435 40767
+ 770 40801
= 40802 1052
= 40801 1
+ 35329 40757
+ 594 40805
+ 35435 40766
+ 770 40807
= 40808 1052
= 40807 1
+ 35329 40756
+ 25264 40811
+ 35435 40765
+ 25383 40813
= 40814 25786
spec 38846 35347 38847
refl 40812
law 40817
subst 40815 40811 40654 40816 40818
spec 38846 40756 38847
subst 40810 40812 40655 40819 40820
refl 40806
law 40822
subst 40809 40805 40655 40821 40823
+ 35435 1052
+ 770 36199
= 40825 40826
spec 36208 594 36209
spec 40827 40757 40828
subst 40804 40806 40656 40824 40829
refl 40800
law 40831
subst 40803 40799 40656 40830 40832
spec 40827 40758 40828
subst 40798 40800 40657 40833 40834
refl 40794
law 40836
subst 40797 40793 40657 40835 40837
+ 35435 922
+ 767 36199
= 40839 40840
spec 36208 590 36209
spec 40841 40759 40842
subst 40792 40794 40658 40838 40843
refl 40788
law 40845
subst 40791 40787 40658 40844 40846
spec 40841 40760 40842
subst 40786 40788 40659 40847 40848
refl 40782
law 40850
subst 40785 40781 40659 40849 40851
+ 35435 843
+ 763 36199
= 40853 40854
spec 36208 582 36209
spec 40855 40761 40856
subst 40780 40782 40660 40852 40857
refl 40776
law 40859
subst 40779 40775 40660 40858 40860
spec 40855 40762 40856
subst 40774 40776 40661 40861 40862
+ 40248 40266
+ 35329 40864
+ 40275 40293
+ 35435 40866
= 40867 36199
= 40866 1
+ 25264 35346
+ 25264 40870
+ 594 40871
+ 594 40872
+ 590 40873
+ 590 40874
+ 582 40875
+ 582 40876
+ 35329 40877
+ 25383 35503
+ 25383 40879
+ 770 40880
+ 770 40881
+ 767 40882
+ 767 40883
+ 763 40884
+ 763 40885
+ 35435 40886
= 40887 1
+ 35329 40876
+ 582 40889
+ 35435 40885
+ 763 40891
= 40892 843
= 40891 1
+ 35329 40875
+ 582 40895
+ 35435 40884
+ 763 40897
= 40898 843
= 40897 1
+ 35329 40874
+ 590 40901
+ 35435 40883
+ 767 40903
= 40904 922
= 40903 1
+ 35329 40873
+ 590 40907
+ 35435 40882
+ 767 40909
= 40910 922
= 40909 1
+ 35329 40872
+ 594 40913
+ 35435 40881
+ 770 40915
= 40916 1052
= 40915 1
+ 35329 40871
+ 594 40919
+ 35435 40880
+ 770 40921
= 40922 1052
= 40921 1
+ 35329 40870
+ 25264 40925
+ 35435 40879
+ 25383 40927
= 40928 25786
spec 38846 35346 38847
refl 40926
law 40931
subst 40929 40925 40756 40930 40932
spec 38846 40870 38847
subst 40924 40926 40757 40933 40934
refl 40920
law 40936
subst 40923 40919 40757 40935 40937
spec 40827 40871 40828
subst 40918 40920 40758 40938 40939
refl 40914
law 40941
subst 40917 40913 40758 40940 40942
spec 40827 40872 40828
subst 40912 40914 40759 40943 40944
refl 40908
law 40946
subst 40911 40907 40759 40945 40947
spec 40841 40873 40842
subst 40906 40908 40760 40948 40949
refl 40902
law 40951
subst 40905 40901 40760 40950 40952
spec 40841 40874 40842
subst 40900 40902 40761 40953 40954
refl 40896
law 40956
subst 40899 40895 40761 40955 40957
spec 40855 40875 40856
subst 40894 40896 40762 40958 40959
refl 40890
law 40961
subst 40893 40889 40762 40960 40962
spec 40855 40876 40856
subst 40888 40890 40763 40963 40964
+ 40247 40266
+ 35329 40966
+ 40274 40293
+ 35435 40968
= 40969 36199
= 40968 1
+ 25264 35345
+ 25264 40972
+ 594 40973
+ 594 40974
+ 590 40975
+ 590 40976
+ 582 40977
+ 582 40978
+ 603 40979
+ 25383 35502
+ 25383 40981
+ 770 40982
+ 770 40983
+ 767 40984
+ 767 40985
+ 763 40986
+ 763 40987
+ 815 40988
= 40989 1
+ 603 40978
+ 582 40991
+ 815 40987
+ 763 40993
= 40994 843
= 40993 1
+ 603 40977
+ 582 40997
+ 815 40986
+ 763 40999
= 41000 843
= 40999 1
+ 603 40976
+ 590 41003
+ 815 40985
+ 767 41005
= 41006 922
= 41005 1
+ 603 40975
+ 590 41009
+ 815 40984
+ 767 41011
= 41012 922
= 41011 1
+ 603 40974
+ 594 41015
+ 815 40983
+ 770 41017
= 41018 1052
= 41017 1
+ 603 40973
+ 594 41021
+ 815 40982
+ 770 41023
= 41024 1052
= 41023 1
+ 603 40972
+ 25264 41027
+ 815 40981
+ 25383 41029
= 41030 25786
spec 31774 35345 31775
refl 41028
law 41033
subst 41031 41027 40870 41032 41034
spec 31774 40972 31775
subst 41026 41028 40871 41035 41036
refl 41022
law 41038
subst 41025 41021 40871 41037 41039
spec 10216 40973 10217
subst 41020 41022 40872 41040 41041
refl 41016
law 41043
subst 41019 41015 40872 41042 41044
spec 10216 40974 10217
subst 41014 41016 40873 41045 41046
refl 41010
law 41048
subst 41013 41009 40873 41047 41049
spec 10230 40975 10231
subst 41008 41010 40874 41050 41051
refl 41004
law 41053
subst 41007 41003 40874 41052 41054
spec 10230 40976 10231
subst 41002 41004 40875 41055 41056
refl 40998
law 41058
subst 41001 40997 40875 41057 41059
spec 10244 40977 10245
subst 40996 40998 40876 41060 41061
refl 40992
law 41063
subst 40995 40991 40876 41062 41064
spec 10244 40978 10245
subst 40990 40992 40877 41065 41066
+ 40246 40266
+ 603 41068
+ 40273 40293
+ 815 41070
= 41071 1876
= 41070 1
+ 604 35342
+ 604 41074
+ 25264 41075
+ 25264 41076
+ 594 41077
+ 594 41078
+ 590 41079
+ 590 41080
+ 582 41081
+ 582 41082
+ 605 41083
+ 782 35499
+ 782 41085
+ 25383 41086
+ 25383 41087
+ 770 41088
+ 770 41089
+ 767 41090
+ 767 41091
+ 763 41092
+ 763 41093
+ 816 41094
= 41095 1
+ 605 41082
+ 582 41097
+ 816 41093
+ 763 41099
= 41100 843
= 41099 1
+ 605 41081
+ 582 41103
+ 816 41092
+ 763 41105
= 41106 843
= 41105 1
+ 605 41080
+ 590 41109
+ 816 41091
+ 767 41111
= 41112 922
= 41111 1
+ 605 41079
+ 590 41115
+ 816 41090
+ 767 41117
= 41118 922
= 41117 1
+ 605 41078
+ 594 41121
+ 816 41089
+ 770 41123
= 41124 1052
= 41123 1
+ 605 41077
+ 594 41127
+ 816 41088
+ 770 41129
= 41130 1052
= 41129 1
+ 605 41076
+ 25264 41133
+ 816 41087
+ 25383 41135
= 41136 25786
= 41135 1
+ 605 41075
+ 25264 41139
+ 816 41086
+ 25383 41141
= 41142 25786
= 41141 1
+ 605 41074
+ 604 41145
+ 816 41085
+ 782 41147
= 41148 1878
spec 10337 35342 10338
refl 41146
law 41151
subst 41149 41145 35344 41150 41152
spec 10337 41074 10338
subst 41144 41146 35345 41153 41154
refl 41140
law 41156
subst 41143 41139 35345 41155 41157
spec 31905 41075 31906
subst 41138 41140 40972 41158 41159
refl 41134
law 41161
subst 41137 41133 40972 41160 41162
spec 31905 41076 31906
subst 41132 41134 40973 41163 41164
refl 41128
law 41166
subst 41131 41127 40973 41165 41167
spec 10364 41077 10365
subst 41126 41128 40974 41168 41169
refl 41122
law 41171
subst 41125 41121 40974 41170 41172
spec 10364 41078 10365
subst 41120 41122 40975 41173 41174
refl 41116
law 41176
subst 41119 41115 40975 41175 41177
spec 10378 41079 10379
subst 41114 41116 40976 41178 41179
refl 41110
law 41181
subst 41113 41109 40976 41180 41182
spec 10378 41080 10379
subst 41108 41110 40977 41183 41184
refl 41104
law 41186
subst 41107 41103 40977 41185 41187
spec 10392 41081 10393
subst 41102 41104 40978 41188 41189
refl 41098
law 41191
subst 41101 41097 40978 41190 41192
spec 10392 41082 10393
subst 41096 41098 40979 41193 41194
+ 40245 40266
+ 605 41196
+ 40272 40293
+ 816 41198
= 41199 2125
= 41198 1
+ 604 35341
+ 604 41202
+ 25264 41203
+ 25264 41204
+ 594 41205
+ 594 41206
+ 590 41207
+ 590 41208
+ 582 41209
+ 582 41210
+ 25271 41211
+ 782 35498
+ 782 41213
+ 25383 41214
+ 25383 41215
+ 770 41216
+ 770 41217
+ 767 41218
+ 767 41219
+ 763 41220
+ 763 41221
+ 25412 41222
= 41223 1
+ 25271 41210
+ 582 41225
+ 25412 41221
+ 763 41227
= 41228 843
= 41227 1
+ 25271 41209
+ 582 41231
+ 25412 41220
+ 763 41233
= 41234 843
= 41233 1
+ 25271 41208
+ 590 41237
+ 25412 41219
+ 767 41239
= 41240 922
= 41239 1
+ 25271 41207
+ 590 41243
+ 25412 41218
+ 767 41245
= 41246 922
= 41245 1
+ 25271 41206
+ 594 41249
+ 25412 41217
+ 770 41251
= 41252 1052
= 41251 1
+ 25271 41205
+ 594 41255
+ 25412 41216
+ 770 41257
= 41258 1052
= 41257 1
+ 25271 41204
+ 25264 41261
+ 25412 41215
+ 25383 41263
= 41264 25786
= 41263 1
+ 25271 41203
+ 25264 41267
+ 25412 41214
+ 25383 41269
= 41270 25786
= 41269 1
+ 25271 41202
+ 604 41273
+ 25412 41213
+ 782 41275
= 41276 1878
spec 32028 35341 32029
refl 41274
law 41279
subst 41277 41273 41074 41278 41280
spec 32028 41202 32029
subst 41272 41274 41075 41281 41282
refl 41268
law 41284
subst 41271 41267 41075 41283 41285
spec 32041 41203 32042
subst 41266 41268 41076 41286 41287
refl 41262
law 41289
subst 41265 41261 41076 41288 41290
spec 32041 41204 32042
subst 41260 41262 41077 41291 41292
refl 41256
law 41294
subst 41259 41255 41077 41293 41295
spec 32055 41205 32056
subst 41254 41256 41078 41296 41297
refl 41250
law 41299
subst 41253 41249 41078 41298 41300
spec 32055 41206 32056
subst 41248 41250 41079 41301 41302
refl 41244
law 41304
subst 41247 41243 41079 41303 41305
spec 32069 41207 32070
subst 41242 41244 41080 41306 41307
refl 41238
law 41309
subst 41241 41237 41080 41308 41310
spec 32069 41208 32070
subst 41236 41238 41081 41311 41312
refl 41232
law 41314
subst 41235 41231 41081 41313 41315
spec 32083 41209 32084
subst 41230 41232 41082 41316 41317
refl 41226
law 41319
subst 41229 41225 41082 41318 41320
spec 32083 41210 32084
subst 41224 41226 41083 41321 41322
+ 40244 40266
+ 25271 41324
+ 40271 40293
+ 25412 41326
= 41327 26630
= 41326 1
+ 604 35340
+ 604 41330
+ 25264 41331
+ 25264 41332
+ 594 41333
+ 594 41334
+ 590 41335
+ 590 41336
+ 582 41337
+ 582 41338
+ 35330 41339
+ 782 35497
+ 782 41341
+ 25383 41342
+ 25383 41343
+ 770 41344
+ 770 41345
+ 767 41346
+ 767 41347
+ 763 41348
+ 763 41349
+ 35436 41350
= 41351 1
+ 35330 41338
+ 582 41353
+ 35436 41349
+ 763 41355
= 41356 843
= 41355 1
+ 35330 41337
+ 582 41359
+ 35436 41348
+ 763 41361
= 41362 843
= 41361 1
+ 35330 41336
+ 590 41365
+ 35436 41347
+ 767 41367
= 41368 922
= 41367 1
+ 35330 41335
+ 590 41371
+ 35436 41346
+ 767 41373
= 41374 922
= 41373 1
+ 35330 41334
+ 594 41377
+ 35436 41345
+ 770 41379
= 41380 1052
= 41379 1
+ 35330 41333
+ 594 41383
+ 35436 41344
+ 770 41385
= 41386 1052
= 41385 1
+ 35330 41332
+ 25264 41389
+ 35436 41343
+ 25383 41391
= 41392 25786
= 41391 1
+ 35330 41331
+ 25264 41395
+ 35436 41342
+ 25383 41397
= 41398 25786
= 41397 1
+ 35330 41330
+ 604 41401
+ 35436 41341
+ 782 41403
= 41404 1878
+ 35436 1878
+ 782 36630
= 41406 41407
spec 36638 604 36639
spec 41408 35340 41409
refl 41402
law 41411
subst 41405 41401 41202 41410 41412
spec 41408 41330 41409
subst 41400 41402 41203 41413 41414
refl 41396
law 41416
subst 41399 41395 41203 41415 41417
spec 38877 41331 38878
subst 41394 41396 41204 41418 41419
refl 41390
law 41421
subst 41393 41389 41204 41420 41422
spec 38877 41332 38878
subst 41388 41390 41205 41423 41424
refl 41384
law 41426
subst 41387 41383 41205 41425 41427
+ 35436 1052
+ 770 36630
= 41429 41430
spec 36638 594 36639
spec 41431 41333 41432
subst 41382 41384 41206 41428 41433
refl 41378
law 41435
subst 41381 41377 41206 41434 41436
spec 41431 41334 41432
subst 41376 41378 41207 41437 41438
refl 41372
law 41440
subst 41375 41371 41207 41439 41441
+ 35436 922
+ 767 36630
= 41443 41444
spec 36638 590 36639
spec 41445 41335 41446
subst 41370 41372 41208 41442 41447
refl 41366
law 41449
subst 41369 41365 41208 41448 41450
spec 41445 41336 41446
subst 41364 41366 41209 41451 41452
refl 41360
law 41454
subst 41363 41359 41209 41453 41455
+ 35436 843
+ 763 36630
= 41457 41458
spec 36638 582 36639
spec 41459 41337 41460
subst 41358 41360 41210 41456 41461
refl 41354
law 41463
subst 41357 41353 41210 41462 41464
spec 41459 41338 41460
subst 41352 41354 41211 41465 41466
+ 40243 40266
+ 35330 41468
+ 40270 40293
+ 35436 41470
= 41471 36630
= 41470 1
+ 604 35339
+ 604 41474
+ 25264 41475
+ 25264 41476
+ 594 41477
+ 594 41478
+ 590 41479
+ 590 41480
+ 582 41481
+ 582 41482
+ 35330 41483
+ 782 35496
+ 782 41485
+ 25383 41486
+ 25383 41487
+ 770 41488
+ 770 41489
+ 767 41490
+ 767 41491
+ 763 41492
+ 763 41493
+ 35436 41494
= 41495 1
+ 35330 41482
+ 582 41497
+ 35436 41493
+ 763 41499
= 41500 843
= 41499 1
+ 35330 41481
+ 582 41503
+ 35436 41492
+ 763 41505
= 41506 843
= 41505 1
+ 35330 41480
+ 590 41509
+ 35436 41491
+ 767 41511
= 41512 922
= 41511 1
+ 35330 41479
+ 590 41515
+ 35436 41490
+ 767 41517
= 41518 922
= 41517 1
+ 35330 41478
+ 594 41521
+ 35436 41489
+ 770 41523
= 41524 1052
= 41523 1
+ 35330 41477
+ 594 41527
+ 35436 41488
+ 770 41529
= 41530 1052
= 41529 1
+ 35330 41476
+ 25264 41533
+ 35436 41487
+ 25383 41535
= 41536 25786
= 41535 1
+ 35330 41475
+ 25264 41539
+ 35436 41486
+ 25383 41541
= 41542 25786
= 41541 1
+ 35330 41474
+ 604 41545
+ 35436 41485
+ 782 41547
= 41548 1878
spec 41408 35339 41409
refl 41546
law 41551
subst 41549 41545 41330 41550 41552
spec 41408 41474 41409
subst 41544 41546 41331 41553 41554
refl 41540
law 41556
subst 41543 41539 41331 41555 41557
spec 38877 41475 38878
subst 41538 41540 41332 41558 41559
refl 41534
law 41561
subst 41537 41533 41332 41560 41562
spec 38877 41476 38878
subst 41532 41534 41333 41563 41564
refl 41528
law 41566
subst 41531 41527 41333 41565 41567
spec 41431 41477 41432
subst 41526 41528 41334 41568 41569
refl 41522
law 41571
subst 41525 41521 41334 41570 41572
spec 41431 41478 41432
subst 41520 41522 41335 41573 41574
refl 41516
law 41576
subst 41519 41515 41335 41575 41577
spec 41445 41479 41446
subst 41514 41516 41336 41578 41579
refl 41510
law 41581
subst 41513 41509 41336 41580 41582
spec 41445 41480 41446
subst 41508 41510 41337 41583 41584
refl 41504
law 41586
subst 41507 41503 41337 41585 41587
spec 41459 41481 41460
subst 41502 41504 41338 41588 41589
refl 41498
law 41591
subst 41501 41497 41338 41590 41592
spec 41459 41482 41460
subst 41496 41498 41339 41593 41594
+ 40242 40266
+ 35330 41596
+ 40269 40293
+ 35436 41598
= 41599 36630
= 41598 1
+ 604 35338
+ 604 41602
+ 25264 41603
+ 25264 41604
+ 594 41605
+ 594 41606
+ 590 41607
+ 590 41608
+ 582 41609
+ 582 41610
+ 35331 41611
+ 782 35495
+ 782 41613
+ 25383 41614
+ 25383 41615
+ 770 41616
+ 770 41617
+ 767 41618
+ 767 41619
+ 763 41620
+ 763 41621
+ 35437 41622
= 41623 1
+ 35331 41610
+ 582 41625
+ 35437 41621
+ 763 41627
= 41628 843
= 41627 1
+ 35331 41609
+ 582 41631
+ 35437 41620
+ 763 41633
= 41634 843
= 41633 1
+ 35331 41608
+ 590 41637
+ 35437 41619
+ 767 41639
= 41640 922
= 41639 1
+ 35331 41607
+ 590 41643
+ 35437 41618
+ 767 41645
= 41646 922
= 41645 1
+ 35331 41606
+ 594 41649
+ 35437 41617
+ 770 41651
= 41652 1052
= 41651 1
+ 35331 41605
+ 594 41655
+ 35437 41616
+ 770 41657
= 41658 1052
= 41657 1
+ 35331 41604
+ 25264 41661
+ 35437 41615
+ 25383 41663
= 41664 25786
= 41663 1
+ 35331 41603
+ 25264 41667
+ 35437 41614
+ 25383 41669
= 41670 25786
= 41669 1
+ 35331 41602
+ 604 41673
+ 35437 41613
+ 782 41675
= 41676 1878
spec 39619 35338 39620
refl 41674
law 41679
subst 41677 41673 41474 41678 41680
spec 39619 41602 39620
subst 41672 41674 41475 41681 41682
refl 41668
law 41684
subst 41671 41667 41475 41683 41685
spec 38649 41603 38650
subst 41666 41668 41476 41686 41687
refl 41662
law 41689
subst 41665 41661 41476 41688 41690
spec 38649 41604 38650
subst 41660 41662 41477 41691 41692
refl 41656
law 41694
subst 41659 41655 41477 41693 41695
spec 39636 41605 39637
subst 41654 41656 41478 41696 41697
refl 41650
law 41699
subst 41653 41649 41478 41698 41700
spec 39636 41606 39637
subst 41648 41650 41479 41701 41702
refl 41644
law 41704
subst 41647 41643 41479 41703 41705
spec 39645 41607 39646
subst 41642 41644 41480 41706 41707
refl 41638
law 41709
subst 41641 41637 41480 41708 41710
spec 39645 41608 39646
subst 41636 41638 41481 41711 41712
refl 41632
law 41714
subst 41635 41631 41481 41713 41715
spec 39654 41609 39655
subst 41630 41632 41482 41716 41717
refl 41626
law 41719
subst 41629 41625 41482 41718 41720
spec 39654 41610 39655
subst 41624 41626 41483 41721 41722
+ 40241 40266
+ 35331 41724
+ 40268 40293
+ 35437 41726
= 41727 36922
= 41726 1
+ 604 35337
+ 604 41730
+ 25264 41731
+ 25264 41732
+ 594 41733
+ 594 41734
+ 590 41735
+ 590 41736
+ 582 41737
+ 582 41738
+ 35331 41739
+ 782 35494
+ 782 41741
+ 25383 41742
+ 25383 41743
+ 770 41744
+ 770 41745
+ 767 41746
+ 767 41747
+ 763 41748
+ 763 41749
+ 35437 41750
= 41751 1
+ 35331 41738
+ 582 41753
+ 35437 41749
+ 763 41755
= 41756 843
= 41755 1
+ 35331 41737
+ 582 41759
+ 35437 41748
+ 763 41761
= 41762 843
= 41761 1
+ 35331 41736
+ 590 41765
+ 35437 41747
+ 767 41767
= 41768 922
= 41767 1
+ 35331 41735
+ 590 41771
+ 35437 41746
+ 767 41773
= 41774 922
= 41773 1
+ 35331 41734
+ 594 41777
+ 35437 41745
+ 770 41779
= 41780 1052
= 41779 1
+ 35331 41733
+ 594 41783
+ 35437 41744
+ 770 41785
= 41786 1052
= 41785 1
+ 35331 41732
+ 25264 41789
+ 35437 41743
+ 25383 41791
= 41792 25786
= 41791 1
+ 35331 41731
+ 25264 41795
+ 35437 41742
+ 25383 41797
= 41798 25786
= 41797 1
+ 35331 41730
+ 604 41801
+ 35437 41741
+ 782 41803
= 41804 1878
spec 39619 35337 39620
refl 41802
law 41807
subst 41805 41801 41602 41806 41808
spec 39619 41730 39620
subst 41800 41802 41603 41809 41810
refl 41796
law 41812
subst 41799 41795 41603 41811 41813
spec 38649 41731 38650
subst 41794 41796 41604 41814 41815
refl 41790
law 41817
subst 41793 41789 41604 41816 41818
spec 38649 41732 38650
subst 41788 41790 41605 41819 41820
refl 41784
law 41822
subst 41787 41783 41605 41821 41823
spec 39636 41733 39637
subst 41782 41784 41606 41824 41825
refl 41778
law 41827
subst 41781 41777 41606 41826 41828
spec 39636 41734 39637
subst 41776 41778 41607 41829 41830
refl 41772
law 41832
subst 41775 41771 41607 41831 41833
spec 39645 41735 39646
subst 41770 41772 41608 41834 41835
refl 41766
law 41837
subst 41769 41765 41608 41836 41838
spec 39645 41736 39646
subst 41764 41766 41609 41839 41840
refl 41760
law 41842
subst 41763 41759 41609 41841 41843
spec 39654 41737 39655
subst 41758 41760 41610 41844 41845
refl 41754
law 41847
subst 41757 41753 41610 41846 41848
spec 39654 41738 39655
subst 41752 41754 41611 41849 41850
+ 35420 40266
+ 35331 41852
+ 35457 40293
+ 35437 41854
= 41855 36922
= 41854 1
+ 604 35336
+ 604 41858
+ 25264 41859
+ 25264 41860
+ 594 41861
+ 594 41862
+ 590 41863
+ 590 41864
+ 582 41865
+ 582 41866
+ 14917 41867
+ 782 35493
+ 782 41869
+ 25383 41870
+ 25383 41871
+ 770 41872
+ 770 41873
+ 767 41874
+ 767 41875
+ 763 41876
+ 763 41877
+ 15058 41878
= 41879 1
+ 14917 41866
+ 582 41881
+ 15058 41877
+ 763 41883
= 41884 843
= 41883 1
+ 14917 41865
+ 582 41887
+ 15058 41876
+ 763 41889
= 41890 843
= 41889 1
+ 14917 41864
+ 590 41893
+ 15058 41875
+ 767 41895
= 41896 922
= 41895 1
+ 14917 41863
+ 590 41899
+ 15058 41874
+ 767 41901
= 41902 922
= 41901 1
+ 14917 41862
+ 594 41905
+ 15058 41873
+ 770 41907
= 41908 1052
= 41907 1
+ 14917 41861
+ 594 41911
+ 15058 41872
+ 770 41913
= 41914 1052
= 41913 1
+ 14917 41860
+ 25264 41917
+ 15058 41871
+ 25383 41919
= 41920 25786
= 41919 1
+ 14917 41859
+ 25264 41923
+ 15058 41870
+ 25383 41925
= 41926 25786
= 41925 1
+ 14917 41858
+ 604 41929
+ 15058 41869
+ 782 41931
= 41932 1878
spec 22383 35336 22384
refl 41930
law 41935
subst 41933 41929 41730 41934 41936
spec 22383 41858 22384
subst 41928 41930 41731 41937 41938
refl 41924
law 41940
subst 41927 41923 41731 41939 41941
+ 15058 25786
+ 25383 16828
= 41943 41944
spec 17470 25264 17471
spec 41945 41859 41946
subst 41922 41924 41732 41942 41947
refl 41918
law 41949
subst 41921 41917 41732 41948 41950
spec 41945 41860 41946
subst 41916 41918 41733 41951 41952
refl 41912
law 41954
subst 41915 41911 41733 41953 41955
spec 22410 41861 22411
subst 41910 41912 41734 41956 41957
refl 41906
law 41959
subst 41909 41905 41734 41958 41960
spec 22410 41862 22411
subst 41904 41906 41735 41961 41962
refl 41900
law 41964
subst 41903 41899 41735 41963 41965
spec 22424 41863 22425
subst 41898 41900 41736 41966 41967
refl 41894
law 41969
subst 41897 41893 41736 41968 41970
spec 22424 41864 22425
subst 41892 41894 41737 41971 41972
refl 41888
law 41974
subst 41891 41887 41737 41973 41975
spec 22438 41865 22439
subst 41886 41888 41738 41976 41977
refl 41882
law 41979
subst 41885 41881 41738 41978 41980
spec 22438 41866 22439
subst 41880 41882 41739 41981 41982
+ 35334 40266
+ 14917 41984
+ 35456 40293
+ 15058 41986
= 41987 16828
= 41986 1
+ 14919 35333
+ 14919 41990
+ 604 41991
+ 604 41992
+ 25264 41993
+ 25264 41994
+ 594 41995
+ 594 41996
+ 590 41997
+ 590 41998
+ 582 41999
+ 582 42000
+ 14921 42001
+ 15037 621
+ 15037 42003
+ 782 42004
+ 782 42005
+ 25383 42006
+ 25383 42007
+ 770 42008
+ 770 42009
+ 767 42010
+ 767 42011
+ 763 42012
+ 763 42013
+ 15060 42014
= 42015 1
+ 14921 42000
+ 582 42017
+ 15060 42013
+ 763 42019
= 42020 843
= 42019 1
+ 14921 41999
+ 582 42023
+ 15060 42012
+ 763 42025
= 42026 843
= 42025 1
+ 14921 41998
+ 590 42029
+ 15060 42011
+ 767 42031
= 42032 922
= 42031 1
+ 14921 41997
+ 590 42035
+ 15060 42010
+ 767 42037
= 42038 922
= 42037 1
+ 14921 41996
+ 594 42041
+ 15060 42009
+ 770 42043
= 42044 1052
= 42043 1
+ 14921 41995
+ 594 42047
+ 15060 42008
+ 770 42049
= 42050 1052
= 42049 1
+ 14921 41994
+ 25264 42053
+ 15060 42007
+ 25383 42055
= 42056 25786
= 42055 1
+ 14921 41993
+ 25264 42059
+ 15060 42006
+ 25383 42061
= 42062 25786
= 42061 1
+ 14921 41992
+ 604 42065
+ 15060 42005
+ 782 42067
= 42068 1878
= 42067 1
+ 14921 41991
+ 604 42071
+ 15060 42004
+ 782 42073
= 42074 1878
= 42073 1
+ 14921 41990
+ 14919 42077
+ 15060 42003
+ 15037 42079
= 42080 16830
spec 22547 35333 22548
refl 42078
law 42083
subst 42081 42077 35335 42082 42084
spec 22547 41990 22548
subst 42076 42078 35336 42085 42086
refl 42072
law 42088
subst 42075 42071 35336 42087 42089
spec 22560 41991 22561
subst 42070 42072 41858 42090 42091
refl 42066
law 42093
subst 42069 42065 41858 42092 42094
spec 22560 41992 22561
subst 42064 42066 41859 42095 42096
refl 42060
law 42098
subst 42063 42059 41859 42097 42099
+ 15060 25786
+ 25383 17524
= 42101 42102
spec 17533 25264 17534
spec 42103 41993 42104
subst 42058 42060 41860 42100 42105
refl 42054
law 42107
subst 42057 42053 41860 42106 42108
spec 42103 41994 42104
subst 42052 42054 41861 42109 42110
refl 42048
law 42112
subst 42051 42047 41861 42111 42113
spec 22588 41995 22589
subst 42046 42048 41862 42114 42115
refl 42042
law 42117
subst 42045 42041 41862 42116 42118
spec 22588 41996 22589
subst 42040 42042 41863 42119 42120
refl 42036
law 42122
subst 42039 42035 41863 42121 42123
spec 22602 41997 22603
subst 42034 42036 41864 42124 42125
refl 42030
law 42127
subst 42033 42029 41864 42126 42128
spec 22602 41998 22603
subst 42028 42030 41865 42129 42130
refl 42024
law 42132
subst 42027 42023 41865 42131 42133
spec 22616 41999 22617
subst 42022 42024 41866 42134 42135
refl 42018
law 42137
subst 42021 42017 41866 42136 42138
spec 22616 42000 22617
subst 42016 42018 41867 42139 42140
+ 35333 40266
+ 14921 42142
+ 621 40293
+ 15060 42144
= 42145 17524
= 42144 1
+ 35333 40265
+ 582 42148
+ 621 40292
+ 763 42150
= 42151 843
= 42150 1
+ 35333 40264
+ 582 42154
+ 621 40291
+ 763 42156
= 42157 843
= 42156 1
+ 35333 40263
+ 590 42160
+ 621 40290
+ 767 42162
= 42163 922
= 42162 1
+ 35333 40262
+ 590 42166
+ 621 40289
+ 767 42168
= 42169 922
= 42168 1
+ 35333 40261
+ 594 42172
+ 621 40288
+ 770 42174
= 42175 1052
= 42174 1
+ 35333 40260
+ 594 42178
+ 621 40287
+ 770 42180
= 42181 1052
= 42180 1
+ 35333 40259
+ 25264 42184
+ 621 40286
+ 25383 42186
= 42187 25786
= 42186 1
+ 35333 20703
+ 25264 42190
+ 621 20732
+ 25383 42192
= 42193 25786
= 42192 1
+ 35333 20702
+ 604 42196
+ 621 20731
+ 782 42198
= 42199 1878
= 42198 1
+ 35333 14999
+ 604 42202
+ 621 15038
+ 782 42204
= 42205 1878
= 42204 1
+ 35333 14919
+ 14919 42208
+ 621 15037
+ 15037 42210
= 42211 16830
spec 37902 14919 37903
refl 42209
law 42214
subst 42212 42208 41990 42213 42215
+ 621 16830
+ 15037 37900
= 42217 42218
spec 37914 14919 37915
spec 42219 14919 42220
subst 42207 42209 41991 42216 42221
refl 42203
law 42223
subst 42206 42202 41991 42222 42224
+ 621 1878
+ 782 37900
= 42226 42227
spec 37914 604 37915
spec 42228 14999 42229
subst 42201 42203 41992 42225 42230
refl 42197
law 42232
subst 42200 42196 41992 42231 42233
spec 42228 20702 42229
subst 42195 42197 41993 42234 42235
refl 42191
law 42237
subst 42194 42190 41993 42236 42238
+ 621 25786
+ 25383 37900
= 42240 42241
spec 37914 25264 37915
spec 42242 20703 42243
subst 42189 42191 41994 42239 42244
refl 42185
law 42246
subst 42188 42184 41994 42245 42247
spec 42242 40259 42243
subst 42183 42185 41995 42248 42249
refl 42179
law 42251
subst 42182 42178 41995 42250 42252
+ 621 1052
+ 770 37900
= 42254 42255
spec 37914 594 37915
spec 42256 40260 42257
subst 42177 42179 41996 42253 42258
refl 42173
law 42260
subst 42176 42172 41996 42259 42261
spec 42256 40261 42257
subst 42171 42173 41997 42262 42263
refl 42167
law 42265
subst 42170 42166 41997 42264 42266
+ 621 922
+ 767 37900
= 42268 42269
spec 37914 590 37915
spec 42270 40262 42271
subst 42165 42167 41998 42267 42272
refl 42161
law 42274
subst 42164 42160 41998 42273 42275
spec 42270 40263 42271
subst 42159 42161 41999 42276 42277
refl 42155
law 42279
subst 42158 42154 41999 42278 42280
+ 621 843
+ 763 37900
= 42282 42283
spec 37914 582 37915
spec 42284 40264 42285
subst 42153 42155 42000 42281 42286
refl 42149
law 42288
subst 42152 42148 42000 42287 42289
spec 42284 40265 42285
subst 42147 42149 42001 42290 42291
refl 42143
law 42293
subst 42146 42142 42001 42292 42294
spec 37934 40266 37935
subst 41989 42143 42002 42295 42296
subst 41989 42002 41867 42141 42297
refl 41985
law 42299
subst 41988 41984 41867 42298 42300
spec 37944 40266 37945
subst 41857 41985 41868 42301 42302
subst 41857 41868 41739 41983 42303
refl 41853
law 42305
subst 41856 41852 41739 42304 42306
+ 40268 1
+ 35437 37942
= 42308 42309
spec 37411 35420 37412
spec 42310 40266 42311
subst 41729 41853 41740 42307 42312
subst 41729 41740 41611 41851 42313
refl 41725
law 42315
subst 41728 41724 41611 42314 42316
+ 40269 1
+ 35437 42308
= 42318 42319
spec 37411 40241 37412
spec 42320 40266 42321
subst 41601 41725 41612 42317 42322
subst 41601 41612 41483 41723 42323
refl 41597
law 42325
subst 41600 41596 41483 42324 42326
+ 40270 1
+ 35436 42318
= 42328 42329
spec 37436 40242 37437
spec 42330 40266 42331
subst 41473 41597 41484 42327 42332
subst 41473 41484 41339 41595 42333
refl 41469
law 42335
subst 41472 41468 41339 42334 42336
+ 40271 1
+ 35436 42328
= 42338 42339
spec 37436 40243 37437
spec 42340 40266 42341
subst 41329 41469 41340 42337 42342
subst 41329 41340 41211 41467 42343
refl 41325
law 42345
subst 41328 41324 41211 42344 42346
+ 40272 1
+ 25412 42338
= 42348 42349
spec 27977 40244 27978
spec 42350 40266 42351
subst 41201 41325 41212 42347 42352
subst 41201 41212 41083 41323 42353
refl 41197
law 42355
subst 41200 41196 41083 42354 42356
+ 40273 1
+ 816 42348
= 42358 42359
spec 3620 40245 3621
spec 42360 40266 42361
subst 41073 41197 41084 42357 42362
subst 41073 41084 40979 41195 42363
refl 41069
law 42365
subst 41072 41068 40979 42364 42366
+ 40274 1
+ 815 42358
= 42368 42369
spec 3635 40246 3636
spec 42370 40266 42371
subst 40971 41069 40980 42367 42372
subst 40971 40980 40877 41067 42373
refl 40967
law 42375
subst 40970 40966 40877 42374 42376
+ 40275 1
+ 35435 42368
= 42378 42379
spec 37481 40247 37482
spec 42380 40266 42381
subst 40869 40967 40878 42377 42382
subst 40869 40878 40763 40965 42383
refl 40865
law 42385
subst 40868 40864 40763 42384 42386
+ 40276 1
+ 35435 42378
= 42388 42389
spec 37481 40248 37482
spec 42390 40266 42391
subst 40755 40865 40764 42387 42392
subst 40755 40764 40661 40863 42393
refl 40751
law 42395
subst 40754 40750 40661 42394 42396
+ 40277 1
+ 35433 42388
= 42398 42399
spec 37506 40249 37507
spec 42400 40266 42401
subst 40653 40751 40662 42397 42402
subst 40653 40662 40559 40749 42403
refl 40649
law 42405
subst 40652 40648 40559 42404 42406
+ 40278 1
+ 35433 42398
= 42408 42409
spec 37506 40250 37507
spec 42410 40266 42411
subst 40551 40649 40560 42407 42412
subst 40551 40560 40505 40647 42413
refl 40547
law 42415
subst 40550 40546 40505 42414 42416
+ 40279 1
+ 814 42408
= 42418 42419
spec 3716 40251 3717
spec 42420 40266 42421
subst 40501 40547 40506 42417 42422
subst 40501 40506 40455 40545 42423
refl 40497
law 42425
subst 40500 40496 40455 42424 42426
+ 40280 1
+ 814 42418
= 42428 42429
spec 3716 40252 3717
spec 42430 40266 42431
subst 40451 40497 40456 42427 42432
subst 40451 40456 40405 40495 42433
refl 40447
law 42435
subst 40450 40446 40405 42434 42436
+ 40281 1
+ 814 42428
= 42438 42439
spec 3716 40253 3717
spec 42440 40266 42441
subst 40401 40447 40406 42437 42442
subst 40401 40406 40355 40445 42443
refl 40397
law 42445
subst 40400 40396 40355 42444 42446
+ 40282 1
+ 814 42438
= 42448 42449
spec 3716 40254 3717
spec 42450 40266 42451
subst 40351 40397 40356 42447 42452
subst 40351 40356 40329 40395 42453
refl 40347
law 42455
subst 40350 40346 40329 42454 42456
+ 40283 1
+ 25411 42448
= 42458 42459
spec 28015 40255 28016
spec 42460 40266 42461
subst 40327 40347 40330 42457 42462
subst 40327 40330 40303 40345 42463
refl 40323
law 42465
subst 40326 40322 40303 42464 42466
+ 40284 1
+ 811 42458
= 42468 42469
spec 3670 40256 3671
spec 42470 40266 42471
subst 40301 40323 40304 42467 42472
subst 40301 40304 35364 40321 42473
refl 40297
law 42475
subst 40300 40296 35364 42474 42476
+ 40285 1
+ 809 42468
= 42478 42479
spec 3687 40257 3688
spec 42480 40266 42481
subst 40295 40297 35365 42477 42482
* 25333 14978
* 25330 14982
+ 42484 42485
+ 40258 42486
+ 40285 35323
= 42488 42478
= 35323 1
+ 22975 33263
+ 22978 33269
= 42492 1
+ 22974 33263
+ 582 42494
+ 22977 33269
+ 763 42496
= 42497 843
= 42496 1
+ 20703 33263
+ 582 42500
+ 20732 33269
+ 763 42502
= 42503 843
= 42502 1
+ 25264 20702
+ 25264 42506
+ 594 42507
+ 594 42508
+ 590 42509
+ 590 42510
+ 604 42511
+ 25383 20731
+ 25383 42513
+ 770 42514
+ 770 42515
+ 767 42516
+ 767 42517
+ 782 42518
= 42519 1
+ 604 42510
+ 590 42521
+ 782 42517
+ 767 42523
= 42524 922
= 42523 1
+ 604 42509
+ 590 42527
+ 782 42516
+ 767 42529
= 42530 922
= 42529 1
+ 604 42508
+ 594 42533
+ 782 42515
+ 770 42535
= 42536 1052
= 42535 1
+ 604 42507
+ 594 42539
+ 782 42514
+ 770 42541
= 42542 1052
= 42541 1
+ 604 42506
+ 25264 42545
+ 782 42513
+ 25383 42547
= 42548 25786
spec 28930 20702 28931
refl 42546
law 42551
subst 42549 42545 40259 42550 42552
spec 28930 42506 28931
subst 42544 42546 40260 42553 42554
refl 42540
law 42556
subst 42543 42539 40260 42555 42557
spec 7881 42507 7882
subst 42538 42540 40261 42558 42559
refl 42534
law 42561
subst 42537 42533 40261 42560 42562
spec 7881 42508 7882
subst 42532 42534 40262 42563 42564
refl 42528
law 42566
subst 42531 42527 40262 42565 42567
spec 7890 42509 7891
subst 42526 42528 40263 42568 42569
refl 42522
law 42571
subst 42525 42521 40263 42570 42572
spec 7890 42510 7891
subst 42520 42522 40264 42573 42574
+ 20702 33263
+ 604 42576
+ 20731 33269
+ 782 42578
= 42579 1878
= 42578 1
+ 25264 14999
+ 25264 42582
+ 594 42583
+ 594 42584
+ 590 42585
+ 590 42586
+ 604 42587
+ 25383 15038
+ 25383 42589
+ 770 42590
+ 770 42591
+ 767 42592
+ 767 42593
+ 782 42594
= 42595 1
+ 604 42586
+ 590 42597
+ 782 42593
+ 767 42599
= 42600 922
= 42599 1
+ 604 42585
+ 590 42603
+ 782 42592
+ 767 42605
= 42606 922
= 42605 1
+ 604 42584
+ 594 42609
+ 782 42591
+ 770 42611
= 42612 1052
= 42611 1
+ 604 42583
+ 594 42615
+ 782 42590
+ 770 42617
= 42618 1052
= 42617 1
+ 604 42582
+ 25264 42621
+ 782 42589
+ 25383 42623
= 42624 25786
spec 28930 14999 28931
refl 42622
law 42627
subst 42625 42621 42506 42626 42628
spec 28930 42582 28931
subst 42620 42622 42507 42629 42630
refl 42616
law 42632
subst 42619 42615 42507 42631 42633
spec 7881 42583 7882
subst 42614 42616 42508 42634 42635
refl 42610
law 42637
subst 42613 42609 42508 42636 42638
spec 7881 42584 7882
subst 42608 42610 42509 42639 42640
refl 42604
law 42642
subst 42607 42603 42509 42641 42643
spec 7890 42585 7891
subst 42602 42604 42510 42644 42645
refl 42598
law 42647
subst 42601 42597 42510 42646 42648
spec 7890 42586 7891
subst 42596 42598 42511 42649 42650
+ 14999 33263
+ 604 42652
+ 15038 33269
+ 782 42654
= 42655 1878
= 42654 1
+ 25264 14919
+ 25264 42658
+ 594 42659
+ 594 42660
+ 590 42661
+ 590 42662
+ 14919 42663
+ 25383 15037
+ 25383 42665
+ 770 42666
+ 770 42667
+ 767 42668
+ 767 42669
+ 15037 42670
= 42671 1
+ 14919 42662
+ 590 42673
+ 15037 42669
+ 767 42675
= 42676 922
= 42675 1
+ 14919 42661
+ 590 42679
+ 15037 42668
+ 767 42681
= 42682 922
= 42681 1
+ 14919 42660
+ 594 42685
+ 15037 42667
+ 770 42687
= 42688 1052
= 42687 1
+ 14919 42659
+ 594 42691
+ 15037 42666
+ 770 42693
= 42694 1052
= 42693 1
+ 14919 42658
+ 25264 42697
+ 15037 42665
+ 25383 42699
= 42700 25786
spec 38917 14919 38918
refl 42698
law 42703
subst 42701 42697 42582 42702 42704
spec 38917 42658 38918
subst 42696 42698 42583 42705 42706
refl 42692
law 42708
subst 42695 42691 42583 42707 42709
spec 23200 42659 23201
subst 42690 42692 42584 42710 42711
refl 42686
law 42713
subst 42689 42685 42584 42712 42714
spec 23200 42660 23201
subst 42684 42686 42585 42715 42716
refl 42680
law 42718
subst 42683 42679 42585 42717 42719
spec 23214 42661 23215
subst 42678 42680 42586 42720 42721
refl 42674
law 42723
subst 42677 42673 42586 42722 42724
spec 23214 42662 23215
subst 42672 42674 42587 42725 42726
+ 14919 33263
+ 14919 42728
+ 15037 33269
+ 15037 42730
= 42731 16830
= 42730 1
+ 14919 33262
+ 590 42734
+ 15037 33268
+ 767 42736
= 42737 922
= 42736 1
+ 14919 33261
+ 590 42740
+ 15037 33267
+ 767 42742
= 42743 922
= 42742 1
+ 14919 33260
+ 594 42746
+ 15037 33266
+ 770 42748
= 42749 1052
= 42748 1
+ 14919 33259
+ 594 42752
+ 15037 33265
+ 770 42754
= 42755 1052
= 42754 1
+ 14919 25264
+ 25264 42758
+ 15037 25383
+ 25383 42760
= 42761 25786
spec 23259 25264 23260
refl 42759
law 42764
subst 42762 42758 42658 42763 42765
spec 38917 25264 38918
subst 42757 42759 42659 42766 42767
refl 42753
law 42769
subst 42756 42752 42659 42768 42770
spec 23200 33259 23201
subst 42751 42753 42660 42771 42772
refl 42747
law 42774
subst 42750 42746 42660 42773 42775
spec 23200 33260 23201
subst 42745 42747 42661 42776 42777
refl 42741
law 42779
subst 42744 42740 42661 42778 42780
spec 23214 33261 23215
subst 42739 42741 42662 42781 42782
refl 42735
law 42784
subst 42738 42734 42662 42783 42785
spec 23214 33262 23215
subst 42733 42735 42663 42786 42787
refl 42729
law 42789
subst 42732 42728 42663 42788 42790
spec 17042 33263 17048
subst 42657 42729 42664 42791 42792
subst 42657 42664 42587 42727 42793
refl 42653
law 42795
subst 42656 42652 42587 42794 42796
spec 23298 33263 23299
subst 42581 42653 42588 42797 42798
subst 42581 42588 42511 42651 42799
refl 42577
law 42801
subst 42580 42576 42511 42800 42802
spec 23308 33263 23309
subst 42505 42577 42512 42803 42804
subst 42505 42512 40264 42575 42805
refl 42501
law 42807
subst 42504 42500 40264 42806 42808
spec 23318 33263 23319
subst 42499 42501 40265 42809 42810
refl 42495
law 42812
subst 42498 42494 40265 42811 42813
spec 23327 33263 23328
subst 42493 42495 40266 42814 42815
+ 22975 42485
+ 22978 35322
= 42818 23325
= 35322 1
* 28079 14982
* 28082 14905
= 42822 28632
refl 42821
law 42824
subst 42823 14982 3699 17724 42825
= 35322 17728
refl 42485
law 42828
subst 42827 25330 28079 28693 42829
subst 42820 42821 33599 42826 42830
subst 42820 33599 33263 33728 42831
refl 42817
law 42833
subst 42819 42485 33263 42832 42834
+ 1 35322
= 35323 42836
= 35321 1
= 35321 18493
refl 42484
law 42840
subst 42839 25333 3696 28066 42841
subst 42838 23508 23353 23513 42842
subst 42838 23353 22975 23507 42843
refl 42486
law 42845
subst 42837 42484 22975 42844 42846
subst 42490 42817 42491 42835 42847
subst 42490 42491 40266 42816 42848
refl 42487
law 42850
subst 42489 42486 40266 42849 42851
+ 1 35323
= 35324 42853
* 35369 35369
* 35367 35367
+ 42855 42856
* 35381 35373
* 35377 35375
+ 42858 42859
+ 42857 42860
= 35320 1
+ 35330 35333
+ 35330 42863
+ 605 42864
+ 603 42865
+ 35329 42866
+ 35329 42867
+ 592 42868
+ 592 42869
+ 592 42870
+ 592 42871
+ 585 42872
+ 578 42873
+ 35331 23550
+ 35331 42875
+ 25271 42876
+ 35327 42877
+ 35327 42878
+ 25262 42879
+ 42874 42880
+ 35436 621
+ 35436 42882
+ 816 42883
+ 815 42884
+ 35435 42885
+ 35435 42886
+ 814 42887
+ 814 42888
+ 814 42889
+ 814 42890
+ 811 42891
+ 809 42892
+ 35437 23570
+ 35437 42894
+ 25412 42895
+ 35433 42896
+ 35433 42897
+ 25411 42898
+ 42893 42899
= 42900 1
+ 42873 42880
+ 578 42902
+ 42892 42899
+ 809 42904
= 42905 841
= 42904 1
+ 42872 42880
+ 585 42908
+ 42891 42899
+ 811 42910
= 42911 918
= 42910 1
+ 25262 40254
+ 592 42914
spec 33826 40254 33827
+ 42871 42880
+ 592 42917
+ 42890 42899
+ 814 42919
= 42920 1037
= 42919 1
+ 25262 40253
+ 592 42923
spec 33826 40253 33827
+ 42870 42880
+ 592 42926
+ 42889 42899
+ 814 42928
= 42929 1037
= 42928 1
+ 25262 40252
+ 592 42932
spec 33826 40252 33827
+ 42869 42880
+ 592 42935
+ 42888 42899
+ 814 42937
= 42938 1037
= 42937 1
+ 25262 40251
+ 592 42941
spec 33826 40251 33827
+ 42868 42880
+ 592 42944
+ 42887 42899
+ 814 42946
= 42947 1037
= 42946 1
+ 35327 40248
+ 35327 42950
+ 25262 42951
+ 35329 42952
+ 35433 40275
+ 35433 42954
+ 25411 42955
+ 35435 42956
= 42957 1
+ 35329 42951
+ 25262 42959
+ 35435 42955
+ 25411 42961
= 42962 25492
= 42961 1
+ 35329 42950
+ 35327 42965
+ 35435 42954
+ 35433 42967
= 42968 35996
+ 35435 35996
+ 35433 36199
= 42970 42971
spec 36208 35327 36209
spec 42972 40248 42973
refl 42966
law 42975
subst 42969 42965 40250 42974 42976
spec 42972 42950 42973
subst 42964 42966 40251 42977 42978
refl 42960
law 42980
subst 42963 42959 40251 42979 42981
spec 36232 42951 36233
subst 42958 42960 42941 42982 42983
+ 42867 42880
+ 35329 42985
+ 42886 42899
+ 35435 42987
= 42988 36199
= 42987 1
+ 35327 40247
+ 35327 42991
+ 25262 42992
+ 35329 42993
+ 35433 40274
+ 35433 42995
+ 25411 42996
+ 35435 42997
= 42998 1
+ 35329 42992
+ 25262 43000
+ 35435 42996
+ 25411 43002
= 43003 25492
= 43002 1
+ 35329 42991
+ 35327 43006
+ 35435 42995
+ 35433 43008
= 43009 35996
spec 42972 40247 42973
refl 43007
law 43012
subst 43010 43006 42950 43011 43013
spec 42972 42991 42973
subst 43005 43007 42951 43014 43015
refl 43001
law 43017
subst 43004 43000 42951 43016 43018
spec 36232 42992 36233
subst 42999 43001 42952 43019 43020
+ 42866 42880
+ 35329 43022
+ 42885 42899
+ 35435 43024
= 43025 36199
= 43024 1
+ 35327 40246
+ 35327 43028
+ 25262 43029
+ 603 43030
+ 35433 40273
+ 35433 43032
+ 25411 43033
+ 815 43034
= 43035 1
+ 603 43029
+ 25262 43037
+ 815 43033
+ 25411 43039
= 43040 25492
= 43039 1
+ 603 43028
+ 35327 43043
+ 815 43032
+ 35433 43045
= 43046 35996
+ 815 35996
+ 35433 1876
= 43048 43049
spec 3244 35327 3245
spec 43050 40246 43051
refl 43044
law 43053
subst 43047 43043 42991 43052 43054
spec 43050 43028 43051
subst 43042 43044 42992 43055 43056
refl 43038
law 43058
subst 43041 43037 42992 43057 43059
spec 28116 43029 28117
subst 43036 43038 42993 43060 43061
+ 42865 42880
+ 603 43063
+ 42884 42899
+ 815 43065
= 43066 1876
= 43065 1
+ 35327 40245
+ 35327 43069
+ 25262 43070
+ 605 43071
+ 35433 40272
+ 35433 43073
+ 25411 43074
+ 816 43075
= 43076 1
+ 605 43070
+ 25262 43078
+ 816 43074
+ 25411 43080
= 43081 25492
= 43080 1
+ 605 43069
+ 35327 43084
+ 816 43073
+ 35433 43086
= 43087 35996
+ 816 35996
+ 35433 2125
= 43089 43090
spec 3305 35327 3306
spec 43091 40245 43092
refl 43085
law 43094
subst 43088 43084 43028 43093 43095
spec 43091 43069 43092
subst 43083 43085 43029 43096 43097
refl 43079
law 43099
subst 43082 43078 43029 43098 43100
spec 28208 43070 28209
subst 43077 43079 43030 43101 43102
+ 42864 42880
+ 605 43104
+ 42883 42899
+ 816 43106
= 43107 2125
= 43106 1
+ 25271 40243
+ 35327 43110
+ 35327 43111
+ 25262 43112
+ 35330 43113
+ 25412 40270
+ 35433 43115
+ 35433 43116
+ 25411 43117
+ 35436 43118
= 43119 1
+ 35330 43112
+ 25262 43121
+ 35436 43117
+ 25411 43123
= 43124 25492
= 43123 1
+ 35330 43111
+ 35327 43127
+ 35436 43116
+ 35433 43129
= 43130 35996
= 43129 1
+ 35330 43110
+ 35327 43133
+ 35436 43115
+ 35433 43135
= 43136 35996
spec 36632 40243 36640
refl 43134
law 43139
subst 43137 43133 40245 43138 43140
+ 35436 35996
+ 35433 36630
= 43142 43143
spec 36638 35327 36639
spec 43144 43110 43145
subst 43132 43134 43069 43141 43146
refl 43128
law 43148
subst 43131 43127 43069 43147 43149
spec 43144 43111 43145
subst 43126 43128 43070 43150 43151
refl 43122
law 43153
subst 43125 43121 43070 43152 43154
spec 36689 43112 36690
subst 43120 43122 43071 43155 43156
+ 42863 42880
+ 35330 43158
+ 42882 42899
+ 35436 43160
= 43161 36630
= 43160 1
+ 25271 40242
+ 35327 43164
+ 35327 43165
+ 25262 43166
+ 35330 43167
+ 25412 40269
+ 35433 43169
+ 35433 43170
+ 25411 43171
+ 35436 43172
= 43173 1
+ 35330 43166
+ 25262 43175
+ 35436 43171
+ 25411 43177
= 43178 25492
= 43177 1
+ 35330 43165
+ 35327 43181
+ 35436 43170
+ 35433 43183
= 43184 35996
= 43183 1
+ 35330 43164
+ 35327 43187
+ 35436 43169
+ 35433 43189
= 43190 35996
spec 36632 40242 36640
refl 43188
law 43193
subst 43191 43187 43110 43192 43194
spec 43144 43164 43145
subst 43186 43188 43111 43195 43196
refl 43182
law 43198
subst 43185 43181 43111 43197 43199
spec 43144 43165 43145
subst 43180 43182 43112 43200 43201
refl 43176
law 43203
subst 43179 43175 43112 43202 43204
spec 36689 43166 36690
subst 43174 43176 43113 43205 43206
+ 35333 42880
+ 35330 43208
+ 621 42899
+ 35436 43210
= 43211 36630
= 43210 1
+ 35333 42879
+ 25262 43214
+ 621 42898
+ 25411 43216
= 43217 25492
= 43216 1
+ 35333 42878
+ 35327 43220
+ 621 42897
+ 35433 43222
= 43223 35996
= 43222 1
+ 35333 42877
+ 35327 43226
+ 621 42896
+ 35433 43228
= 43229 35996
= 43228 1
+ 35333 42876
+ 25271 43232
+ 621 42895
+ 25412 43234
= 43235 26630
= 43234 1
+ 35333 42875
+ 35331 43238
+ 621 42894
+ 35437 43240
= 43241 36922
= 43240 1
+ 35333 23550
+ 35331 43244
+ 621 23570
+ 35437 43246
= 43247 36922
= 43246 1
+ 35333 14921
+ 14917 43250
+ 621 15060
+ 15058 43252
= 43253 16828
spec 37902 14921 37903
refl 43251
law 43256
subst 43254 43250 35334 43255 43257
+ 621 16828
+ 15058 37900
= 43259 43260
spec 37914 14917 37915
spec 43261 14921 43262
subst 43249 43251 35420 43258 43263
refl 43245
law 43265
subst 43248 43244 35420 43264 43266
+ 621 36922
+ 35437 37900
= 43268 43269
spec 37914 35331 37915
spec 43270 23550 43271
subst 43243 43245 40241 43267 43272
refl 43239
law 43274
subst 43242 43238 40241 43273 43275
spec 43270 42875 43271
subst 43237 43239 40242 43276 43277
refl 43233
law 43279
subst 43236 43232 40242 43278 43280
+ 621 26630
+ 25412 37900
= 43282 43283
spec 37914 25271 37915
spec 43284 42876 43285
subst 43231 43233 43164 43281 43286
refl 43227
law 43288
subst 43230 43226 43164 43287 43289
+ 621 35996
+ 35433 37900
= 43291 43292
spec 37914 35327 37915
spec 43293 42877 43294
subst 43225 43227 43165 43290 43295
refl 43221
law 43297
subst 43224 43220 43165 43296 43298
spec 43293 42878 43294
subst 43219 43221 43166 43299 43300
refl 43215
law 43302
subst 43218 43214 43166 43301 43303
+ 621 25492
+ 25411 37900
= 43305 43306
spec 37914 25262 37915
spec 43307 42879 43308
subst 43213 43215 43167 43304 43309
refl 43209
law 43311
subst 43212 43208 43167 43310 43312
+ 42882 1
+ 35436 37900
= 43314 43315
spec 37436 35333 37437
spec 43316 42880 43317
subst 43163 43209 43168 43313 43318
subst 43163 43168 43113 43207 43319
refl 43159
law 43321
subst 43162 43158 43113 43320 43322
+ 42883 1
+ 35436 43314
= 43324 43325
spec 37436 42863 37437
spec 43326 42880 43327
subst 43109 43159 43114 43323 43328
subst 43109 43114 43071 43157 43329
refl 43105
law 43331
subst 43108 43104 43071 43330 43332
+ 42884 1
+ 816 43324
= 43334 43335
spec 3620 42864 3621
spec 43336 42880 43337
subst 43068 43105 43072 43333 43338
subst 43068 43072 43030 43103 43339
refl 43064
law 43341
subst 43067 43063 43030 43340 43342
+ 42885 1
+ 815 43334
= 43344 43345
spec 3635 42865 3636
spec 43346 42880 43347
subst 43027 43064 43031 43343 43348
subst 43027 43031 42993 43062 43349
refl 43023
law 43351
subst 43026 43022 42993 43350 43352
+ 42886 1
+ 35435 43344
= 43354 43355
spec 37481 42866 37482
spec 43356 42880 43357
subst 42990 43023 42994 43353 43358
subst 42990 42994 42952 43021 43359
refl 42986
law 43361
subst 42989 42985 42952 43360 43362
+ 42887 1
+ 35435 43354
= 43364 43365
spec 37481 42867 37482
spec 43366 42880 43367
subst 42949 42986 42953 43363 43368
subst 42949 42953 42941 42984 43369
refl 42945
law 43371
subst 42948 42944 42941 43370 43372
+ 42888 1
+ 814 43364
= 43374 43375
spec 3716 42868 3717
spec 43376 42880 43377
subst 42940 42945 42942 43373 43378
subst 42940 42942 42932 42943 43379
refl 42936
law 43381
subst 42939 42935 42932 43380 43382
+ 42889 1
+ 814 43374
= 43384 43385
spec 3716 42869 3717
spec 43386 42880 43387
subst 42931 42936 42933 43383 43388
subst 42931 42933 42923 42934 43389
refl 42927
law 43391
subst 42930 42926 42923 43390 43392
+ 42890 1
+ 814 43384
= 43394 43395
spec 3716 42870 3717
spec 43396 42880 43397
subst 42922 42927 42924 43393 43398
subst 42922 42924 42914 42925 43399
refl 42918
law 43401
subst 42921 42917 42914 43400 43402
+ 42891 1
+ 814 43394
= 43404 43405
spec 3716 42871 3717
spec 43406 42880 43407
subst 42913 42918 42915 43403 43408
subst 42913 42915 40256 42916 43409
refl 42909
law 43411
subst 42912 42908 40256 43410 43412
+ 42892 1
+ 811 43404
= 43414 43415
spec 3670 42872 3671
spec 43416 42880 43417
subst 42907 42909 40257 43413 43418
refl 42903
law 43420
subst 42906 42902 40257 43419 43421
+ 42893 1
+ 809 43414
= 43423 43424
spec 3687 42873 3688
spec 43425 42880 43426
subst 42901 42903 40258 43422 43427
+ 42874 42860
+ 42893 35319
= 43430 43423
= 35319 1
+ 35327 14917
+ 35327 43433
+ 25262 43434
+ 35331 14921
+ 35331 43436
+ 25271 43437
+ 43435 43438
+ 35433 15058
+ 35433 43440
+ 25411 43441
+ 35437 15060
+ 35437 43443
+ 25412 43444
+ 43442 43445
= 43446 1
+ 43434 43438
+ 25262 43448
+ 43441 43445
+ 25411 43450
= 43451 25492
= 43450 1
+ 43433 43438
+ 35327 43454
+ 43440 43445
+ 35433 43456
= 43457 35996
= 43456 1
+ 14917 43438
+ 35327 43460
+ 15058 43445
+ 35433 43462
= 43463 35996
= 43462 1
+ 14917 43437
+ 25271 43466
+ 15058 43444
+ 25412 43468
= 43469 26630
= 43468 1
+ 14917 43436
+ 35331 43472
+ 15058 43443
+ 35437 43474
= 43475 36922
+ 15058 36922
+ 35437 16828
= 43477 43478
spec 17470 35331 17471
spec 43479 14921 43480
refl 43473
law 43482
subst 43476 43472 42875 43481 43483
spec 43479 43436 43480
subst 43471 43473 42876 43484 43485
refl 43467
law 43487
subst 43470 43466 42876 43486 43488
spec 38085 43437 38086
subst 43465 43467 42877 43489 43490
refl 43461
law 43492
subst 43464 43460 42877 43491 43493
+ 43440 1
+ 35433 16828
= 43495 43496
spec 37506 14917 37507
spec 43497 43438 43498
subst 43459 43461 42878 43494 43499
refl 43455
law 43501
subst 43458 43454 42878 43500 43502
+ 43441 1
+ 35433 43495
= 43504 43505
spec 37506 43433 37507
spec 43506 43438 43507
subst 43453 43455 42879 43503 43508
refl 43449
law 43510
subst 43452 43448 42879 43509 43511
+ 43442 1
+ 25411 43504
= 43513 43514
spec 28015 43434 28016
spec 43515 43438 43516
subst 43447 43449 42880 43512 43517
+ 43435 42859
+ 43442 35318
= 43520 43513
= 35318 1
* 39201 38954
* 39203 38957
= 43524 1
+ 25271 35331
+ 43526 43436
+ 25412 35437
+ 43528 1
= 43529 36923
spec 27977 35331 27978
spec 43530 43436 43531
* 28375 38954
* 18093 38954
+ 43533 43534
* 28378 38957
* 18096 38957
+ 43536 43537
= 43538 1
+ 43526 43534
+ 43528 43537
= 43541 43529
= 43537 1
* 18093 3873
+ 43544 24318
* 18096 17965
+ 43546 24321
= 43547 1
+ 35331 24318
+ 35437 24321
= 43550 36922
refl 43549
law 43552
subst 43551 24318 14921 24347 43553
= 43547 24351
= 43546 1
* 17 29377
* 99 29379
= 43558 6830
refl 43557
law 43560
subst 43559 29377 29358 29432 43561
spec 19598 3873 19599
subst 43556 43557 39778 43562 43563
subst 43556 39778 35331 39793 43564
refl 43545
law 43566
subst 43555 43544 35331 43565 43567
subst 43548 43549 43436 43554 43568
* 18096 29443
+ 43546 19596
= 43570 43571
spec 19655 3873 19656
spec 43572 3753 43573
subst 43543 43545 43436 43569 43574
refl 43540
law 43576
subst 43542 43534 43436 43575 43577
+ 1 43537
= 43538 43579
= 43536 1
* 28375 3753
+ 34526 43582
* 28378 18107
+ 34529 43584
= 43585 1
+ 25271 43582
+ 25412 43584
= 43588 26630
= 43584 1
* 5 39041
* 17 39043
= 43592 67
refl 43591
law 43594
subst 43593 39041 35328 39078 43595
spec 29962 3753 29963
subst 43590 43591 35331 43596 43597
refl 43587
law 43599
subst 43589 43582 35331 43598 43600
+ 1 43584
= 43585 43602
refl 43583
law 43604
subst 43603 34526 25271 34558 43605
subst 43586 43587 43526 43601 43606
spec 34565 3753 34566
subst 43581 43583 43526 43607 43608
refl 43535
law 43610
subst 43580 43533 43526 43609 43611
subst 43539 43540 43527 43578 43612
spec 39361 38954 39362
subst 43525 43535 43527 43613 43614
subst 43525 43527 43438 43532 43615
* 39201 35375
* 39203 35311
= 43618 39359
refl 43617
law 43620
subst 43619 35375 38954 39120 43621
= 35318 39124
refl 42859
law 43624
subst 43623 35377 39201 39422 43625
subst 43522 43617 43523 43622 43626
subst 43522 43523 43438 43616 43627
refl 43519
law 43629
subst 43521 42859 43438 43628 43630
+ 1 35318
= 35319 43632
= 35314 1
* 38953 39148
* 38956 7182
= 43636 1
+ 25262 35327
+ 43638 43433
+ 25411 35433
+ 43640 1
= 43641 36028
spec 28015 35327 28016
spec 43642 43433 43643
* 28499 39148
* 18297 39148
+ 43645 43646
* 28502 7182
* 18300 7182
+ 43648 43649
= 43650 1
+ 43638 43646
+ 43640 43649
= 43653 43641
= 43649 1
* 18297 321
+ 43656 24454
* 18300 4706
+ 43658 24457
= 43659 1
+ 35327 24454
+ 35433 24457
= 43662 35996
refl 43661
law 43664
subst 43663 24454 14917 24483 43665
= 43659 24487
= 43658 1
* 17 29830
* 99 29832
= 43670 6830
refl 43669
law 43672
subst 43671 29830 29811 29860 43673
spec 19226 321 19227
subst 43668 43669 39809 43674 43675
subst 43668 39809 35327 39824 43676
refl 43657
law 43678
subst 43667 43656 35327 43677 43679
subst 43660 43661 43433 43666 43680
* 18300 29705
+ 43658 19224
= 43682 43683
spec 19282 321 19283
spec 43684 7419 43685
subst 43655 43657 43433 43681 43686
refl 43652
law 43688
subst 43654 43646 43433 43687 43689
+ 1 43649
= 43650 43691
= 43648 1
* 28499 7419
+ 34681 43694
* 28502 4974
+ 34684 43696
= 43697 1
+ 25262 43694
+ 25411 43696
= 43700 25492
= 43696 1
* 1 39301
* 5 39303
= 43704 56
refl 43703
law 43706
subst 43705 39301 35326 39338 43707
spec 29539 7419 29540
subst 43702 43703 35327 43708 43709
refl 43699
law 43711
subst 43701 43694 35327 43710 43712
+ 1 43696
= 43697 43714
refl 43695
law 43716
subst 43715 34681 25262 34713 43717
subst 43698 43699 43638 43713 43718
spec 34720 7419 34721
subst 43693 43695 43638 43719 43720
refl 43647
law 43722
subst 43692 43645 43638 43721 43723
subst 43651 43652 43639 43690 43724
spec 39101 39148 39102
subst 43637 43647 43639 43725 43726
subst 43637 43639 43435 43644 43727
* 38953 35373
* 38956 35309
= 43730 39099
refl 43729
law 43732
subst 43731 35373 39148 39180 43733
= 35314 39372
refl 42858
law 43736
subst 43735 35381 38953 39189 43737
subst 43634 43729 43635 43734 43738
subst 43634 43635 43435 43728 43739
refl 42860
law 43741
subst 43633 42858 43435 43740 43742
subst 43432 43519 43439 43631 43743
subst 43432 43439 42880 43518 43744
refl 43429
law 43746
subst 43431 42860 42880 43745 43747
+ 1 35319
= 35320 43749
= 35308 1
+ 603 42864
+ 35329 43752
+ 35329 43753
+ 592 43754
+ 592 43755
+ 585 43756
+ 43757 13856
+ 815 42883
+ 35435 43759
+ 35435 43760
+ 814 43761
+ 814 43762
+ 811 43763
+ 43764 13866
= 43765 1
+ 578 42872
+ 585 43767
spec 13873 42872 13874
+ 43756 13856
+ 585 43770
+ 43763 13866
+ 811 43772
= 43773 918
= 43772 1
+ 578 42871
+ 592 43776
spec 13886 42871 13887
+ 43755 13856
+ 592 43779
+ 43762 13866
+ 814 43781
= 43782 1037
= 43781 1
+ 578 42870
+ 592 43785
spec 13886 42870 13887
+ 43754 13856
+ 592 43788
+ 43761 13866
+ 814 43790
= 43791 1037
= 43790 1
+ 592 42867
+ 592 43794
+ 578 43795
+ 35329 43796
+ 814 42886
+ 814 43798
+ 809 43799
+ 35435 43800
= 43801 1
+ 35329 43795
+ 578 43803
+ 35435 43799
+ 809 43805
= 43806 841
= 43805 1
+ 35329 43794
+ 592 43809
+ 35435 43798
+ 814 43811
= 43812 1037
spec 36201 42867 36210
refl 43810
law 43815
subst 43813 43809 42869 43814 43816
spec 36201 43794 36210
subst 43808 43810 42870 43817 43818
refl 43804
law 43820
subst 43807 43803 42870 43819 43821
spec 36250 43795 36251
subst 43802 43804 43785 43822 43823
+ 43753 13856
+ 35329 43825
+ 43760 13866
+ 35435 43827
= 43828 36199
= 43827 1
+ 592 42866
+ 592 43831
+ 578 43832
+ 35329 43833
+ 814 42885
+ 814 43835
+ 809 43836
+ 35435 43837
= 43838 1
+ 35329 43832
+ 578 43840
+ 35435 43836
+ 809 43842
= 43843 841
= 43842 1
+ 35329 43831
+ 592 43846
+ 35435 43835
+ 814 43848
= 43849 1037
spec 36201 42866 36210
refl 43847
law 43852
subst 43850 43846 43794 43851 43853
spec 36201 43831 36210
subst 43845 43847 43795 43854 43855
refl 43841
law 43857
subst 43844 43840 43795 43856 43858
spec 36250 43832 36251
subst 43839 43841 43796 43859 43860
+ 43752 13856
+ 35329 43862
+ 43759 13866
+ 35435 43864
= 43865 36199
= 43864 1
+ 592 42865
+ 592 43868
+ 578 43869
+ 603 43870
+ 814 42884
+ 814 43872
+ 809 43873
+ 815 43874
= 43875 1
+ 603 43869
+ 578 43877
+ 815 43873
+ 809 43879
= 43880 841
= 43879 1
+ 603 43868
+ 592 43883
+ 815 43872
+ 814 43885
= 43886 1037
spec 3238 42865 3246
refl 43884
law 43889
subst 43887 43883 43831 43888 43890
spec 3238 43868 3246
subst 43882 43884 43832 43891 43892
refl 43878
law 43894
subst 43881 43877 43832 43893 43895
spec 14009 43869 14010
subst 43876 43878 43833 43896 43897
+ 42864 13856
+ 603 43899
+ 42883 13866
+ 815 43901
= 43902 1876
= 43901 1
+ 605 42863
+ 592 43905
+ 592 43906
+ 578 43907
+ 35330 43908
+ 816 42882
+ 814 43910
+ 814 43911
+ 809 43912
+ 35436 43913
= 43914 1
+ 35330 43907
+ 578 43916
+ 35436 43912
+ 809 43918
= 43919 841
= 43918 1
+ 35330 43906
+ 592 43922
+ 35436 43911
+ 814 43924
= 43925 1037
= 43924 1
+ 35330 43905
+ 592 43928
+ 35436 43910
+ 814 43930
= 43931 1037
spec 36647 42863 36648
refl 43929
law 43934
subst 43932 43928 42865 43933 43935
spec 36665 43905 36666
subst 43927 43929 43868 43936 43937
refl 43923
law 43939
subst 43926 43922 43868 43938 43940
spec 36665 43906 36666
subst 43921 43923 43869 43941 43942
refl 43917
law 43944
subst 43920 43916 43869 43943 43945
spec 36707 43907 36708
subst 43915 43917 43870 43946 43947
+ 42863 13856
+ 35330 43949
+ 42882 13866
+ 35436 43951
= 43952 36630
= 43951 1
+ 605 35333
+ 592 43955
+ 592 43956
+ 578 43957
+ 35330 43958
+ 816 621
+ 814 43960
+ 814 43961
+ 809 43962
+ 35436 43963
= 43964 1
+ 35330 43957
+ 578 43966
+ 35436 43962
+ 809 43968
= 43969 841
= 43968 1
+ 35330 43956
+ 592 43972
+ 35436 43961
+ 814 43974
= 43975 1037
= 43974 1
+ 35330 43955
+ 592 43978
+ 35436 43960
+ 814 43980
= 43981 1037
spec 36647 35333 36648
refl 43979
law 43984
subst 43982 43978 43905 43983 43985
spec 36665 43955 36666
subst 43977 43979 43906 43986 43987
refl 43973
law 43989
subst 43976 43972 43906 43988 43990
spec 36665 43956 36666
subst 43971 43973 43907 43991 43992
refl 43967
law 43994
subst 43970 43966 43907 43993 43995
spec 36707 43957 36708
subst 43965 43967 43908 43996 43997
+ 35333 13856
+ 35330 43999
+ 621 13866
+ 35436 44001
= 44002 36630
= 44001 1
+ 35333 13855
+ 578 44005
+ 621 13865
+ 809 44007
= 44008 841
= 44007 1
+ 35333 13854
+ 592 44011
+ 621 13864
+ 814 44013
= 44014 1037
= 44013 1
+ 35333 605
+ 592 44017
+ 621 816
+ 814 44019
= 44020 1037
spec 37902 605 37903
refl 44018
law 44023
subst 44021 44017 43955 44022 44024
spec 37910 605 37916
subst 44016 44018 43956 44025 44026
refl 44012
law 44028
subst 44015 44011 43956 44027 44029
spec 37910 13854 37916
subst 44010 44012 43957 44030 44031
refl 44006
law 44033
subst 44009 44005 43957 44032 44034
+ 621 841
+ 809 37900
= 44036 44037
spec 37914 578 37915
spec 44038 13855 44039
subst 44004 44006 43958 44035 44040
refl 44000
law 44042
subst 44003 43999 43958 44041 44043
spec 43316 13856 43317
subst 43954 44000 43959 44044 44045
subst 43954 43959 43908 43998 44046
refl 43950
law 44048
subst 43953 43949 43908 44047 44049
spec 43326 13856 43327
subst 43904 43950 43909 44050 44051
subst 43904 43909 43870 43948 44052
refl 43900
law 44054
subst 43903 43899 43870 44053 44055
+ 43759 1
+ 815 43324
= 44057 44058
spec 3635 42864 3636
spec 44059 13856 44060
subst 43867 43900 43871 44056 44061
subst 43867 43871 43833 43898 44062
refl 43863
law 44064
subst 43866 43862 43833 44063 44065
+ 43760 1
+ 35435 44057
= 44067 44068
spec 37481 43752 37482
spec 44069 13856 44070
subst 43830 43863 43834 44066 44071
subst 43830 43834 43796 43861 44072
refl 43826
law 44074
subst 43829 43825 43796 44073 44075
+ 43761 1
+ 35435 44067
= 44077 44078
spec 37481 43753 37482
spec 44079 13856 44080
subst 43793 43826 43797 44076 44081
subst 43793 43797 43785 43824 44082
refl 43789
law 44084
subst 43792 43788 43785 44083 44085
+ 43762 1
+ 814 44077
= 44087 44088
spec 3716 43754 3717
spec 44089 13856 44090
subst 43784 43789 43786 44086 44091
subst 43784 43786 43776 43787 44092
refl 43780
law 44094
subst 43783 43779 43776 44093 44095
+ 43763 1
+ 814 44087
= 44097 44098
spec 3716 43755 3717
spec 44099 13856 44100
subst 43775 43780 43777 44096 44101
subst 43775 43777 43767 43778 44102
refl 43771
law 44104
subst 43774 43770 43767 44103 44105
+ 43764 1
+ 811 44097
= 44107 44108
spec 3670 43756 3671
spec 44109 13856 44110
subst 43766 43771 43768 44106 44111
subst 43766 43768 42874 43769 44112
+ 43757 42856
+ 43764 35307
= 44115 44107
= 35307 1
* 8030 35367
* 8038 35306
= 44119 9333
refl 44118
law 44121
subst 44120 35367 8030 39897 44122
= 35307 39901
refl 42856
law 44125
subst 44124 35367 8030 39897 44126
subst 44117 44118 14232 44123 44127
subst 44117 14232 13856 14369 44128
refl 44114
law 44130
subst 44116 42856 13856 44129 44131
+ 1 35307
= 35308 44133
= 35304 1
* 39711 39711
* 39714 39714
= 44137 1
+ 592 35329
+ 585 44139
+ 592 43753
+ 44140 44141
+ 814 35435
+ 811 44143
+ 814 43760
+ 44144 44145
= 44146 1
+ 44139 44141
+ 585 44148
+ 44143 44145
+ 811 44150
= 44151 918
= 44150 1
+ 35329 44141
+ 592 44154
+ 35435 44145
+ 814 44156
= 44157 1037
spec 36201 43753 36210
refl 44155
law 44160
subst 44158 44154 43755 44159 44161
+ 44143 1
= 44163 36200
spec 3716 35329 3717
spec 44164 44141 44165
subst 44153 44155 43756 44162 44166
refl 44149
law 44168
subst 44152 44148 43756 44167 44169
+ 44144 1
+ 811 44163
= 44171 44172
spec 3670 44139 3671
spec 44173 44141 44174
subst 44147 44149 43757 44170 44175
* 8025 39711
* 39710 39711
+ 44177 44178
* 8032 39714
* 39713 39714
+ 44180 44181
= 44182 1
+ 44140 44178
+ 44144 44181
= 44185 44171
= 44181 1
+ 603 35330
+ 592 44188
+ 35329 42863
+ 44189 44190
+ 815 35436
+ 814 44192
+ 35435 42882
+ 44193 44194
= 44195 1
+ 44188 44190
+ 592 44197
+ 44192 44194
+ 814 44199
= 44200 1037
= 44199 1
+ 35329 42864
+ 603 44203
+ 815 36199
+ 35435 1876
= 44205 44206
spec 3244 35329 3245
spec 44207 42864 44208
+ 35330 44190
+ 603 44210
+ 35436 44194
+ 815 44212
= 44213 1876
spec 38869 42863 38870
refl 44211
law 44216
subst 44214 44210 44203 44215 44217
+ 44192 1
= 44219 36655
spec 3635 35330 3636
spec 44220 44190 44221
subst 44202 44211 44204 44218 44222
subst 44202 44204 43753 44209 44223
refl 44198
law 44225
subst 44201 44197 43753 44224 44226
+ 44193 1
+ 814 44219
= 44228 44229
spec 3716 44188 3717
spec 44230 44190 44231
subst 44196 44198 44141 44227 44232
* 8026 39711
* 3839 39711
+ 44234 44235
* 8033 39714
* 4594 39714
+ 44237 44238
= 44239 1
+ 44189 44235
+ 44193 44238
= 44242 44228
= 44238 1
* 3839 8025
* 3839 39710
+ 44245 44246
* 4594 8032
* 4594 39713
+ 44248 44249
= 44250 1
+ 35329 44246
+ 35435 44249
= 44253 36199
= 44249 1
* 3839 8026
+ 44256 38236
* 4594 8033
+ 44258 4636
= 44259 1
+ 35330 38236
+ 35436 4636
= 44262 36630
= 4636 1
subst 44264 38209 35333 38235 38237
refl 44261
law 44266
subst 44263 38236 35333 44265 44267
+ 1 4636
= 44259 44269
= 44258 1
* 17 30808
* 99 30810
= 44273 6830
refl 44272
law 44275
subst 44274 30808 30790 30833 44276
spec 38215 8026 38216
subst 44271 44272 38991 44277 44278
subst 44271 38991 35330 39006 44279
refl 44257
law 44281
subst 44270 44256 35330 44280 44282
subst 44260 44261 42863 44268 44283
* 4594 8737
+ 44258 38213
= 44285 44286
spec 39844 8026 39845
spec 44287 3839 44288
subst 44255 44257 42863 44284 44289
refl 44252
law 44291
subst 44254 44246 42863 44290 44292
+ 1 44249
= 44250 44294
= 44248 1
* 17 30864
* 99 30866
= 44298 6830
refl 44297
law 44300
subst 44299 30864 30846 30889 44301
spec 38215 8025 38216
subst 44296 44297 39251 44302 44303
subst 44296 39251 35329 39266 44304
refl 44247
law 44306
subst 44295 44245 35329 44305 44307
subst 44251 44252 44190 44293 44308
* 4594 8710
+ 44248 38213
= 44310 44311
spec 39844 8025 39845
spec 44312 39710 44313
subst 44244 44247 44190 44309 44314
refl 44241
law 44316
subst 44243 44235 44190 44315 44317
+ 1 44238
= 44239 44319
= 44237 1
* 8026 39710
+ 14621 44322
* 8033 39713
+ 14624 44324
= 44325 1
+ 592 44322
+ 814 44324
= 44328 1037
= 44324 1
* 8026 3839
+ 14632 44331
* 8033 4594
+ 14635 44333
= 44334 1
+ 603 44331
+ 815 44333
= 44337 1876
= 44333 1
* 5 40147
* 17 40149
= 44341 67
refl 44340
law 44343
subst 44342 40147 35326 40177 44344
spec 8319 3839 8320
subst 44339 44340 35330 44345 44346
refl 44336
law 44348
subst 44338 44331 35330 44347 44349
+ 1 44333
= 44334 44351
refl 44332
law 44353
subst 44352 14632 603 14664 44354
subst 44335 44336 44188 44350 44355
spec 14671 3839 14672
subst 44330 44332 44188 44356 44357
refl 44327
law 44359
subst 44329 44322 44188 44358 44360
+ 1 44324
= 44325 44362
refl 44323
law 44364
subst 44363 14621 592 14689 44365
subst 44326 44327 44189 44361 44366
spec 14696 39710 14697
subst 44321 44323 44189 44367 44368
refl 44236
law 44370
subst 44320 44234 44189 44369 44371
subst 44240 44241 44191 44318 44372
spec 39860 39711 39861
subst 44187 44236 44191 44373 44374
subst 44187 44191 44141 44233 44375
refl 44184
law 44377
subst 44186 44178 44141 44376 44378
+ 1 44181
= 44182 44380
= 44180 1
* 8025 39710
+ 14713 44383
* 8032 39713
+ 14716 44385
= 44386 1
+ 585 44383
+ 811 44385
= 44389 918
= 44385 1
* 8025 3839
+ 14724 44392
* 8032 4594
+ 14727 44394
= 44395 1
+ 592 44392
+ 814 44394
= 44398 1037
= 44394 1
* 1 40040
* 5 40042
= 44402 56
refl 44401
law 44404
subst 44403 40040 35328 40095 44405
spec 8480 3839 8481
subst 44400 44401 35329 44406 44407
refl 44397
law 44409
subst 44399 44392 35329 44408 44410
+ 1 44394
= 44395 44412
refl 44393
law 44414
subst 44413 14724 592 14756 44415
subst 44396 44397 44139 44411 44416
spec 14763 3839 14764
subst 44391 44393 44139 44417 44418
refl 44388
law 44420
subst 44390 44383 44139 44419 44421
+ 1 44385
= 44386 44423
refl 44384
law 44425
subst 44424 14713 585 14780 44426
subst 44387 44388 44140 44422 44427
spec 14787 39710 14788
subst 44382 44384 44140 44428 44429
refl 44179
law 44431
subst 44381 44177 44140 44430 44432
subst 44183 44184 44142 44379 44433
spec 39876 39711 39877
subst 44138 44179 44142 44434 44435
subst 44138 44142 43757 44176 44436
* 39711 35369
* 39714 35303
= 44439 39874
refl 44438
law 44441
subst 44440 35369 39711 39958 44442
= 35304 40218
refl 42855
law 44445
subst 44444 35369 39711 39958 44446
subst 44135 44438 44136 44443 44447
subst 44135 44136 43757 44437 44448
refl 42857
law 44450
subst 44134 42855 43757 44449 44451
subst 43751 44114 43758 44132 44452
subst 43751 43758 42874 44113 44453
refl 42861
law 44455
subst 43750 42857 42874 44454 44456
subst 42862 43429 42881 43748 44457
subst 42862 42881 40258 43428 44458
+ 42861 42486
refl 44460
law 44461
subst 42854 42861 40258 44459 44462
subst 35325 42487 40267 42852 44463
subst 35325 40267 35365 42483 44464
subst 35325 35365 35388 40240 44465
subst 35301 0 99 14879 44466
subst 25190 0 188 25194 44467
subst 402 0 186 407 44468
mp 293 310 44469
intro 44470
mp 317 35266 44471
intro 44472
dne 44473
intro 44474
mp 319 44475 25143
mp 293 310 44476
intro 44477
mp 313 25149 44478
intro 44479
dne 44480
intro 44481
= 260 0
= 194 0
imp 44484 86
imp 44485 149
imp 44483 44486
spec 184 188 310
spec 44487 189 44488
mp 191 44489 310
mp 315 44482 44490
intro 44491
intro 44492
intro 44493
intro 44494
intro 44495
intro 44496
gen 44497
gen 44498
gen 44499
gen 44500
gen 44501
gen 44502
gen 44503
gen 44504
gen 44505
gen 44506
mp 309 311 44507
intro 44508
= 0 56
= 0 1
imp 44511 86
imp 170 44512
spec 147 0 310
spec 44513 56 44514
= 162 99
imp 44516 86
all 44517
imp 44518 86
= 162 122
imp 44520 86
all 44521
imp 44522 86
imp 170 44523
imp 44519 44524
spec 177 5 310
spec 44525 1 44526
= 0 5
imp 44528 86
= 2 17
imp 44530 86
all 44531
imp 44532 86
imp 44512 170
imp 89 44534
spec 160 0 310
spec 44535 5 44536
spec 89 5 310
mp 44533 44537 44538
refl 0
law 44540
subst 149 0 5 310 44541
mp 180 310 44542
intro 44543
mp 44529 44539 44544
mp 166 44527 44545
spec 44535 1 44536
spec 89 1 310
mp 89 44547 44548
subst 149 0 1 310 44541
mp 149 310 44550
intro 44551
mp 44512 44549 44552
mp 170 44546 44553
mp 174 44515 44554
= 1 66
refl 56
law 44557
subst 44556 56 0 310 44558
mp 44510 44555 44559
intro 44560
dne 44561
mp 149 310 44562
intro 44563
mp 180 310 310
intro 44565
dne 44566
mp 149 310 44567
intro 44568
mp 181 44564 44569
intro 44570
dne 44571
intro 44572
intro 44573
gen 44574
gen 44575
mp 185 44509 44576
intro 44577
* 51 51
+ 44579 1
= 44580 66
imp 44581 86
all 44582
imp 44583 86
= 162 44579
imp 44585 86
all 44586
imp 44587 86
= 44580 5
imp 44589 86
all 44590
imp 44591 86
imp 44592 170
imp 44588 44593
imp 95 170
imp 166 44595
all 44596
spec 112 51 310
spec 44597 44579 44598
spec 44594 56 44599
= 51 44579
= 51 1
imp 44602 170
spec 97 51 310
spec 44603 44579 44604
= 1 44579
spec 53 51 310
refl 44579
law 44608
subst 44606 44579 51 44607 44609
mp 44601 44605 44610
mp 44588 44600 44611
= 44580 122
imp 44613 86
all 44614
imp 44615 86
imp 170 44616
imp 44519 44617
= 162 114
imp 44619 86
all 44620
imp 44621 86
* 51 17
+ 44623 1
= 44624 3764
imp 44625 86
all 44626
imp 44627 86
imp 95 44628
imp 44622 44629
all 44630
= 44624 122
imp 44632 86
all 44633
imp 44634 86
imp 95 44635
imp 44519 44636
all 44637
all 44638
spec 131 51 310
spec 44639 5 44640
spec 44631 51 44641
spec 44618 1 44642
mp 166 44643 310
mp 170 44644 310
mp 44584 44612 44645
intro 44646
intro 44647
gen 44648
gen 44649
mp 178 44578 44650
intro 44651
s 99
+ 44653 1
= 44654 17
imp 44655 86
all 44656
imp 44657 86
spec 156 1 310
mp 150 44659 310
s 114
+ 44661 1
= 44662 99
imp 44663 86
all 44664
imp 44665 86
spec 44664 1 310
+ 44661 5
= 44668 1
+ 99 5
+ 114 17
= 1 44671
refl 44670
law 44673
subst 44672 44670 17 310 44674
subst 538 17 44670 44675 540
= 44668 115
= 1 17
refl 5
law 44679
subst 44678 5 151 310 44680
+ 1 99
+ 51 44682
+ 99 151
+ 114 6
= 1 44685
= 44685 1
+ 99 162
+ 51 5
+ 114 44689
= 44690 1
+ 51 100
+ 114 5
+ 51 44693
= 44694 162
+ 1 114
= 115 44696
spec 15 99 310
spec 44697 1 44698
refl 44692
law 44700
subst 44695 100 44682 44699 44701
+ 114 162
+ 51 115
= 44703 44704
+ 197 8
+ 197 1
+ 5 44707
= 44706 44708
all 44709
spec 34 99 310
spec 44710 51 44711
spec 44705 1 44712
subst 44691 44692 44683 44702 44713
= 44685 115
= 6 1
+ 1 51
spec 15 1 310
spec 14 51 44718
+ 5 51
= 1 44720
= 44720 1
+ 1 0
s 44723
+ 5 0
s 44725
= 44726 151
add0 1
law 44728
refl 44724
law 44730
subst 44727 44723 1 44729 44731
addS 1 0
law 44733
subst 44722 44724 151 44732 44734
refl 44717
law 44736
subst 44721 44717 151 44735 44737
subst 44716 44717 162 44719 44738
refl 44684
law 44740
subst 44715 151 162 44739 44741
subst 44687 44688 44683 44714 44742
subst 44686 44684 44683 44743 44741
+ 51 99
+ 44745 1
+ 51 114
+ 44747 5
= 44748 1
+ 44747 1
= 44750 44704
+ 44689 1
+ 51 8
= 44752 44753
all 44754
spec 23 51 310
spec 44755 99 44756
spec 44751 1 44757
subst 44749 44692 44683 44702 44758
= 44668 13
= 44661 1
+ 99 51
spec 44697 51 44698
+ 114 51
= 1 44764
= 44764 1
+ 99 0
s 44767
+ 114 0
s 44769
= 44770 151
add0 99
law 44772
refl 44768
law 44774
subst 44771 44767 99 44773 44775
addS 99 0
law 44777
subst 44766 44768 44653 44776 44778
refl 44762
law 44780
subst 44765 44762 44653 44779 44781
subst 44761 44762 44745 44763 44782
refl 44654
law 44784
subst 44760 44653 44745 44783 44785
subst 44669 44746 44683 44759 44786
subst 44669 44683 44684 44744 44787
subst 44677 151 5 44681 44788
subst 44669 44670 17 44676 44789
mp 44655 44667 44790
intro 44791
mp 44666 310 44792
intro 44793
gen 44794
mp 154 44660 44795
intro 44796
dne 44797
mp 44658 310 44798
intro 44799
= 99 1
= 99 100
= 1 5
refl 1
law 44804
subst 44803 1 0 310 44805
= 1 44767
+ 17 0
add0 17
law 44809
refl 44808
law 44811
subst 44807 44808 17 44810 44812
subst 44802 0 1 44806 44813
subst 44801 25 5 310 44814
mp 37 310 44815
intro 44816
dne 44817
mp 44658 310 44818
intro 44819
mp 150 44800 44820
intro 44821
dne 44822
mp 44658 310 44823
intro 44824
gen 44825
mp 94 310 44826
intro 44827
dne 44828
intro 44829
intro 44830
gen 44831
gen 44832
mp 161 44652 44833
intro 44834
= 151 0
imp 44836 86
= 6 151
imp 44838 86
all 44839
imp 44840 86
imp 44837 44841
imp 156 44842
all 44843
= 0 0
imp 44845 86
= 0 151
imp 44847 86
all 44848
imp 44849 86
imp 44846 44850
ind 156
mp 44845 310 44541
intro 44853
dne 44854
intro 44855
mp 44851 44852 44856
= 151 151
spec 44839 1 310
refl 151
law 44860
mp 44858 44859 44861
intro 44862
intro 44863
intro 44864
gen 44865
mp 44844 44857 44866
mp 157 44835 44867
intro 44868
= 140 17
imp 44870 86
all 44871
imp 44872 86
spec 137 5 310
= 8 17
imp 44875 86
all 44876
imp 44877 86
= 44654 5
imp 44879 86
all 44880
imp 44881 86
imp 95 44882
imp 44658 44883
= 44662 17
imp 44885 86
all 44886
imp 44887 86
= 44662 5
imp 44889 86
all 44890
imp 44891 86
imp 95 44892
imp 44888 44893
all 44894
spec 112 6 310
spec 44895 1 44896
spec 44884 5 44897
mp 144 44898 310
spec 97 1 310
spec 96 5 44900
subst 44678 5 1 310 44680
mp 44803 44901 44902
mp 44878 44899 44903
mp 44873 44874 44904
intro 44905
intro 44906
gen 44907
gen 44908
mp 148 44869 44909
intro 44910
nz 1
law 44912
+ 5 151
= 44914 44725
+ 1 6
= 44916 44723
= 6 0
imp 44917 44918
+ 1 139
= 44920 13
= 139 5
imp 44921 44922
all 44923
spec 46 151 310
spec 44924 0 44925
spec 44919 5 44926
+ 17 6
= 44928 1
+ 139 5
= 44930 1
= 1 44808
add0 5
law 44933
refl 44725
law 44935
subst 44932 44725 5 44934 44936
subst 44931 5 44725 44937 310
+ 51 13
= 1 44930
+ 51 17
+ 44941 5
= 44942 1
+ 51 18
= 44944 162
= 25 42
spec 15 5 310
spec 44946 1 44947
refl 44753
law 44949
subst 44945 8 13 44948 44950
+ 44941 1
+ 51 25
= 44952 44953
spec 44755 5 44756
spec 44954 1 44955
subst 44943 44753 44939 44951 44956
= 44930 13
= 139 1
spec 44946 51 44947
+ 17 51
= 1 44961
= 44961 1
s 44808
= 44964 151
refl 44726
law 44966
subst 44965 44725 5 44934 44967
addS 5 0
law 44969
subst 44963 44726 6 44968 44970
refl 44720
law 44972
subst 44962 44720 6 44971 44973
subst 44959 44720 44689 44960 44974
refl 7
law 44976
subst 44958 6 44689 44975 44977
subst 44931 44752 44939 44957 44978
subst 44940 7 44939 44979 44977
+ 5 162
+ 17 44689
= 44982 1
+ 17 162
= 44984 44953
+ 99 8
+ 5 100
= 44986 44987
all 44988
spec 34 5 310
spec 44989 51 44990
spec 44985 1 44991
subst 44983 44753 44939 44951 44992
= 44928 25
refl 44914
law 44995
subst 44994 151 162 44739 44996
subst 44929 44981 44939 44993 44997
subst 44929 44939 7 44980 44998
subst 44929 7 44725 44938 44999
mp 44915 44927 45000
mp 44836 44913 45001
mp 86 310 45002
intro 45003
gen 45004
mp 135 310 45005
intro 45006
dne 45007
intro 45008
gen 45009
mp 138 44911 45010
intro 45011
+ 226 1
= 45013 120
imp 45014 86
all 45015
imp 45016 86
+ 342 1
= 45018 226
imp 45019 86
all 45020
imp 45021 86
+ 7417 520
+ 226 45023
= 45024 120
spec 45020 45023 310
+ 7419 61
+ 342 45027
= 45028 408
+ 197 5
= 1 197
+ 189 17
= 1 45032
refl 45030
law 45034
subst 45033 45030 114 310 45035
refl 114
law 45037
subst 45031 114 45030 45036 45038
* 45032 5
+ 7419 45040
+ 342 45041
* 45032 1
= 45042 45043
= 1 44693
refl 100
law 45046
subst 45045 100 17 310 45047
subst 538 17 100 45048 540
= 45042 1
+ 7417 4974
+ 325 45051
+ 61 45052
* 45030 100
* 45032 44693
= 1 45055
= 45055 1
+ 5 197
* 45058 44682
+ 17 189
+ 5 114
* 45060 45061
= 45062 1
+ 61 7417
+ 325 4974
+ 45064 45065
+ 4051 7419
+ 3873 4976
+ 45067 45068
= 45069 1
+ 7417 45065
+ 61 45071
+ 7419 45068
+ 4051 45073
+ 4051 1
= 45074 45075
+ 3873 1
+ 7419 45077
+ 7419 1
+ 3873 45079
= 45078 45080
+ 4974 8
+ 4974 1
+ 5 45083
= 45082 45084
all 45085
spec 34 7417 310
spec 45086 325 45087
spec 45081 4974 45088
refl 45072
law 45090
subst 45076 45071 45052 45089 45091
+ 45067 1
+ 4051 45079
= 45093 45094
+ 273 5
+ 45096 1
+ 273 8
= 45097 45098
all 45099
spec 23 61 310
spec 45100 7417 45101
spec 45095 45065 45102
subst 45070 45072 45053 45092 45103
* 5 44682
* 197 44682
+ 45105 45106
* 17 45061
* 189 45061
+ 45108 45109
= 45110 1
+ 45064 45106
+ 45067 45109
= 45113 45093
= 45109 1
+ 494 226
+ 230 342
= 45117 1
+ 325 226
+ 3873 342
= 45120 45077
refl 45119
law 45122
subst 45121 226 4974 4986 45123
+ 1 342
= 45117 45125
refl 45116
law 45127
subst 45126 494 325 3883 45128
subst 45118 45119 45065 45124 45129
* 189 8
+ 230 224
= 45131 45132
* 188 8
+ 223 231
= 45134 45135
all 45136
spec 71 197 310
spec 45137 1 45138
spec 45133 99 45139
subst 45115 45116 45065 45130 45140
refl 45112
law 45142
subst 45114 45106 45065 45141 45143
+ 1 45109
= 45110 45145
= 45108 1
+ 56 7417
+ 66 7419
+ 1 7419
= 45149 45150
refl 45148
law 45152
subst 45151 56 61 4062 45153
* 99 8
+ 122 6830
= 45155 45156
all 45157
spec 71 5 310
spec 45158 1 45159
spec 69 99 45160
subst 45147 45148 45064 45154 45161
refl 45107
law 45163
subst 45146 45105 45064 45162 45164
subst 45111 45112 45066 45144 45165
* 45060 1
+ 67 224
= 45167 45168
* 44670 1
+ 6830 56
= 45170 45171
all 45172
spec 77 5 310
spec 45173 197 45174
spec 45169 44682 45175
subst 45063 45107 45066 45166 45176
subst 45063 45066 45053 45104 45177
* 45058 100
* 45060 44693
= 45180 45167
refl 45179
law 45182
subst 45181 100 44682 44699 45183
* 1 44693
= 45055 45185
+ 189 1
+ 1 189
= 45187 45188
spec 15 197 310
spec 45189 5 45190
refl 45054
law 45192
subst 45186 45030 45058 45191 45193
subst 45057 45179 45059 45184 45194
subst 45057 45059 45053 45178 45195
subst 45056 45054 45053 45196 45193
+ 325 7417
+ 61 45198
+ 4974 45199
+ 3873 7419
+ 4051 45201
+ 4976 45202
= 45203 1
+ 4974 45198
+ 61 45205
+ 4976 45201
+ 4051 45207
= 45208 45075
= 45207 1
+ 4974 7417
+ 325 45211
+ 4976 7419
+ 3873 45213
= 45214 45077
+ 1 4976
= 7273 45216
spec 15 4974 310
spec 45217 7417 45218
refl 45212
law 45220
subst 45215 45211 45051 45219 45221
+ 4976 45077
+ 3873 7273
= 45223 45224
+ 7529 8
+ 7529 1
+ 5 45227
= 45226 45228
all 45229
spec 34 4974 310
spec 45230 325 45231
spec 45225 7417 45232
subst 45210 45212 45052 45222 45233
refl 45206
law 45235
subst 45209 45205 45052 45234 45236
+ 4976 45075
+ 4051 7273
= 45238 45239
spec 45230 61 45231
spec 45240 45198 45241
subst 45204 45206 45053 45237 45242
* 45030 1
+ 7417 45244
+ 4974 45245
+ 4976 45041
= 45247 7273
= 45041 1
+ 61 325
+ 7417 45250
+ 4051 3873
+ 7419 45252
= 45253 1
+ 7417 325
+ 61 45255
+ 7419 3873
+ 4051 45257
= 45258 45075
= 45079 45150
spec 15 7417 310
spec 45260 325 45261
refl 45256
law 45263
subst 45259 45255 45198 45262 45264
+ 7419 45075
= 45266 45094
spec 45086 61 45087
spec 45267 325 45268
subst 45254 45256 45199 45265 45269
= 45041 45079
= 45040 1
* 45058 1
* 45060 5
= 45274 1
+ 56 494
+ 66 230
= 45277 1
+ 61 494
+ 4051 230
= 45280 45075
refl 45279
law 45282
subst 45281 494 325 3883 45283
+ 1 230
= 45277 45285
refl 45276
law 45287
subst 45286 56 61 4062 45288
subst 45278 45279 45250 45284 45289
spec 45169 1 45175
subst 45275 45276 45250 45290 45291
= 45040 61
refl 45244
law 45294
subst 45293 45030 45058 45191 45295
subst 45272 45273 45250 45292 45296
refl 45245
law 45298
subst 45271 45244 45250 45297 45299
subst 45249 45251 45199 45270 45300
refl 45246
law 45302
subst 45248 45245 45199 45301 45303
+ 1 45041
= 45042 45305
+ 226 45245
refl 45307
law 45308
subst 45306 226 4974 4986 45309
subst 45050 45246 45200 45304 45310
subst 45050 45200 45053 45243 45311
subst 45050 45053 45054 45197 45312
subst 45044 100 17 45049 45313
subst 45029 45030 114 45039 45314
mp 45025 45026 45315
intro 45316
mp 45022 310 45317
intro 45318
gen 45319
mp 103 310 45320
intro 45321
dne 45322
mp 45017 310 45323
intro 45324
gen 45325
mp 118 310 45326
intro 45327
dne 45328
intro 45329
intro 45330
gen 45331
gen 45332
gen 45333
gen 45334
mp 132 45012 45335
intro 45336
= 115 17
imp 45338 86
all 45339
imp 45340 86
= 44707 99
imp 45342 86
all 45343
imp 45344 86
+ 114 8
= 45346 17
spec 45343 8 310
+ 197 18
= 45349 1
= 45349 13
+ 197 17
= 1 45352
refl 44693
law 45354
subst 45353 44693 99 310 45355
subst 14876 99 44693 45356 14878
+ 1 45061
+ 44693 1
+ 45352 5
= 1 45360
= 45360 1
+ 45061 1
+ 17 197
+ 45364 5
= 45365 1
+ 5 44696
spec 44989 1 44990
spec 32 114 45368
+ 5 115
+ 17 45030
= 45371 25
+ 1 197
= 44707 45373
spec 15 114 310
spec 45374 1 45375
refl 45370
law 45377
subst 45372 115 44696 45376 45378
+ 45364 1
+ 17 44707
= 45380 45381
+ 44670 1
= 45383 44986
all 45384
spec 23 5 310
spec 45385 114 45386
spec 45382 1 45387
subst 45366 45370 45367 45379 45388
subst 45366 45367 45358 45369 45389
= 45360 13
spec 45374 5 45375
refl 45359
law 45393
subst 45391 44693 45061 45392 45394
subst 45362 45363 45358 45390 45395
subst 45361 45359 45358 45396 45394
+ 114 13
+ 5 17
+ 197 45399
= 45400 1
+ 1 44693
+ 5 45352
= 45403 8
refl 45402
law 45405
subst 45404 44693 45061 45392 45406
+ 189 8
+ 5 45187
= 45408 45409
all 45410
spec 34 114 310
spec 45411 1 45412
spec 44709 5 45413
subst 45401 45402 45358 45407 45414
= 45349 44707
refl 45346
law 45417
subst 45416 8 13 44948 45418
subst 45350 45398 45358 45415 45419
subst 45350 45358 45359 45397 45420
subst 45351 44693 99 45357 45421
subst 45350 100 17 45049 45422
mp 45347 45348 45423
intro 45424
mp 45345 310 45425
intro 45426
gen 45427
mp 103 310 45428
intro 45429
dne 45430
mp 45341 310 45431
intro 45432
gen 45433
mp 103 310 45434
intro 45435
dne 45436
intro 45437
intro 45438
gen 45439
gen 45440
gen 45441
mp 113 45337 45442
intro 45443
= 44725 1
spec 93 0 310
= 44808 1
subst 45447 5 1 310 44934
mp 45445 45446 45448
intro 45449
intro 45450
gen 45451
gen 45452
mp 98 45444 45453
intro 45454
spec 87 1 310
spec 3 1 310
mp 3 45456 45457
intro 45458
gen 45459
mp 90 45455 45460
intro 45461
* 66 151
* 5 151
* 17 45464
= 45463 45465
imp 81 45466
all 45467
* 56 0
* 1 0
* 5 45470
= 45469 45471
ind 81
* 66 0
= 45474 1
* 5 0
= 14980 67
= 1 45476
mul0 1
law 45479
refl 45470
law 45481
subst 45478 45470 0 45480 45482
refl 45476
law 45484
subst 45477 0 45470 45483 45485
= 1 14980
mul0 5
law 45488
subst 45487 45476 0 45489 45485
subst 44511 45476 45471 45486 45490
mul0 56
law 45492
subst 45475 0 45471 45491 45493
mp 45472 45473 45494
* 192 6
= 45496 1
+ 79 66
* 192 5
+ 45499 192
= 45500 1
+ 80 66
* 99 66
+ 45503 192
= 45504 1
+ 56 5
* 17 45506
+ 66 17
* 99 45508
= 45509 6830
* 17 6
= 1 45511
mulS 5 1
law 45513
refl 45464
law 45515
subst 45512 45464 45506 45514 45516
refl 45507
law 45518
subst 45510 45506 45464 45517 45519
= 1 45509
+ 66 1
* 99 45522
+ 45503 6830
= 45523 45524
* 114 8
+ 3764 520
= 45526 45527
all 45528
spec 71 17 310
spec 45529 56 45530
spec 45525 5 45531
subst 45521 45507 45502 45532 45519
subst 45505 45507 45465 45520 45533
+ 1 192
= 45500 45535
refl 45498
law 45537
subst 45536 79 80 310 45538
subst 45501 45502 45465 45534 45539
mulS 66 1
law 45541
subst 45497 45498 45465 45540 45542
intro 45543
gen 45544
mp 45468 45495 45545
gen 45546
gen 45547
mp 84 45462 45548
intro 45549
+ 99 17
* 45551 5
= 45552 1
* 1 18
* 5 45551
= 45555 1
+ 370 61
+ 7417 4051
= 45558 1
+ 67 61
+ 122 4051
+ 122 1
= 45561 45562
spec 63 1 310
spec 62 5 45564
refl 45560
law 45566
subst 45563 61 56 45565 45567
+ 1 4051
= 45558 45569
spec 62 17 45564
refl 45557
law 45572
subst 45570 370 67 45571 45573
subst 45559 45560 74 45568 45574
* 5 100
+ 7417 56
= 45576 45577
spec 71 1 310
spec 70 17 45579
spec 45578 5 45580
subst 45556 45557 74 45575 45581
* 45551 1
* 1 45551
= 45583 45584
spec 63 18 310
spec 45585 1 45586
subst 45553 45554 74 45582 45587
gen 45588
gen 45589
gen 45590
mp 78 45550 45591
intro 45592
* 17 44914
* 17 151
+ 66 45595
= 45594 45596
imp 69 45597
all 45598
* 5 44723
+ 56 45476
= 45600 45601
ind 69
* 17 44725
= 45604 1
= 66 1
+ 56 0
+ 66 0
= 45608 45522
refl 45607
law 45610
subst 45609 0 45476 45490 45611
= 1 45608
add0 56
law 45614
subst 45613 45607 56 45615 45611
subst 45606 45607 45601 45612 45616
= 45604 67
refl 45600
law 45619
subst 45618 44723 1 44729 45620
subst 45605 56 45601 45617 45621
mp 45602 45603 45622
* 99 44928
= 45624 1
* 17 9
s 18
* 99 45627
= 45628 1
+ 65 17
* 99 18
+ 45631 99
= 45632 1
+ 68 17
+ 192 122
+ 45635 99
= 45636 1
+ 67 17
+ 66 45638
+ 122 99
+ 192 45640
+ 192 1
= 45641 45642
* 99 6
= 1 45644
mulS 17 1
law 45646
refl 45595
law 45648
subst 45645 45595 45638 45647 45649
refl 45639
law 45651
subst 45643 45638 45595 45650 45652
+ 45635 1
+ 192 45562
= 45654 45655
+ 233 5
+ 45657 1
+ 233 8
= 45658 45659
all 45660
spec 23 66 310
spec 45661 67 45662
spec 45656 17 45663
subst 45637 45639 45596 45653 45664
= 45632 44682
refl 45630
law 45667
subst 45666 65 68 310 45668
subst 45633 45634 45596 45665 45669
mulS 17 8
law 45671
subst 45629 45630 45596 45670 45672
= 45624 6830
addS 5 1
law 45675
refl 45594
law 45677
subst 45674 44914 9 45676 45678
subst 45625 45626 45596 45673 45679
intro 45680
gen 45681
mp 45599 45623 45682
gen 45683
gen 45684
mp 72 45593 45685
intro 45686
* 151 5
= 45464 45688
imp 62 45689
all 45690
= 45470 48
ind 62
= 45476 1
= 1 447
refl 48
law 45696
subst 45695 48 0 4090 45697
subst 45694 0 48 45698 45480
mp 45692 45693 45699
= 45511 1
= 45508 1
+ 61 5
* 6 17
= 1 45704
spec 59 1 310
spec 58 5 45706
refl 45688
law 45708
subst 45705 45688 45703 45707 45709
= 45508 42
refl 45506
law 45712
subst 45711 56 61 310 45713
subst 45702 45703 45688 45710 45714
subst 45701 45506 45688 45715 45514
intro 45716
gen 45717
mp 45691 45700 45718
gen 45719
mp 64 45687 45720
intro 45721
* 6 151
+ 45464 151
= 45723 45724
imp 58 45725
all 45726
* 151 0
+ 45470 0
= 45728 45729
ind 58
* 6 0
= 45732 1
+ 45476 0
= 1 45734
add0 45470
law 45736
refl 45729
law 45738
subst 45735 45729 45470 45737 45739
subst 44511 45470 45729 45740 45483
mul0 151
law 45742
subst 45733 0 45729 45741 45743
mp 45730 45731 45744
* 139 6
= 45746 1
+ 55 6
* 139 5
+ 45749 139
= 45750 1
+ 57 6
+ 66 5
+ 45753 139
= 45754 1
+ 57 5
s 45756
+ 45753 17
s 45758
= 45759 1
+ 45506 1
s 45761
+ 45508 5
s 45763
= 45764 1
+ 45506 151
+ 45508 6
= 45767 44916
refl 45766
law 45769
subst 45768 45506 45464 45517 45770
= 1 45767
addS 45506 1
law 45773
subst 45772 45766 45762 45774 45770
subst 45765 45766 45724 45771 45775
= 45759 151
+ 45753 1
+ 45522 5
= 45778 45779
+ 192 5
+ 45781 1
+ 45642 5
= 45782 45783
all 45784
spec 29 56 310
spec 45785 1 45786
spec 45780 5 45787
refl 45757
law 45789
subst 45777 45756 45761 45788 45790
subst 45760 45762 45724 45776 45791
addS 57 5
law 45793
subst 45755 45757 45724 45792 45794
= 45750 44920
refl 45748
law 45797
subst 45796 55 57 310 45798
subst 45751 45752 45724 45795 45799
mulS 6 1
law 45801
subst 45747 45748 45724 45800 45802
intro 45803
gen 45804
mp 45727 45745 45805
gen 45806
mp 60 45722 45807
intro 45808
* 51 151
= 45810 151
imp 53 45811
all 45812
* 51 0
= 45814 0
ind 53
mul0 51
law 45817
mp 45815 45816 45818
* 51 6
= 45820 1
+ 52 51
* 51 5
+ 45823 51
= 45824 1
+ 52 0
s 45826
+ 45823 0
s 45828
= 45829 1
s 52
s 45823
= 45832 151
refl 45831
law 45834
subst 45833 52 1 310 45835
= 45829 151
add0 52
law 45838
refl 45827
law 45840
subst 45837 45826 52 45839 45841
subst 45830 45831 151 45836 45842
addS 52 0
law 45844
subst 45825 45827 151 45843 45845
mulS 51 1
law 45847
subst 45821 45822 151 45846 45848
intro 45849
gen 45850
mp 45813 45819 45851
mp 54 45809 45852
intro 45853
* 0 151
= 45855 0
imp 49 45856
all 45857
= 517 0
ind 49
mp 45859 45860 5945
* 0 6
= 45862 1
+ 48 0
+ 447 0
= 45865 1
add0 48
law 45867
subst 45866 48 0 310 45868
mulS 0 1
law 45870
subst 45863 45864 0 45869 45871
intro 45872
gen 45873
mp 45858 45861 45874
mp 50 45854 45875
intro 45876
= 100 25
= 99 17
imp 45878 45879
= 115 8
= 114 5
imp 45881 45882
all 45883
spec 40 17 310
spec 45884 5 45885
spec 45880 1 45886
= 44670 1
+ 5 99
= 45889 1
spec 14 5 44718
subst 45890 13 8 45891 310
= 100 44682
spec 15 17 310
spec 45893 1 45894
subst 45888 42 8 45892 45895
mp 36 45887 45896
intro 45897
gen 45898
gen 45899
gen 45900
mp 47 45877 45901
intro 45902
+ 17 151
= 45904 44914
imp 45905 37
imp 38 45906
all 45907
= 44725 44723
imp 45909 91
ind 38
= 17 1
subst 45447 44723 1 44729 310
subst 45912 44725 1 45913 44937
intro 45914
mp 45910 45911 45915
s 25
= 45917 9
inj 25 8
law 45919
s 44670
= 45921 1
+ 99 6
= 45923 1
subst 45924 44914 9 45676 310
= 1 45923
addS 17 1
law 45927
refl 45904
law 45929
subst 45926 45904 45917 45928 45930
subst 45922 45904 9 45925 45931
mp 45918 45920 45932
mp 36 310 45933
intro 45934
intro 45935
gen 45936
mp 45908 45916 45937
gen 45938
gen 45939
mp 41 45903 45940
intro 45941
+ 99 18
= 45943 1
+ 45551 5
= 45945 1
+ 45399 1
+ 17 99
+ 45948 1
+ 17 100
= 45949 45950
spec 45385 17 45386
spec 45951 1 45952
= 45945 13
spec 45893 5 45894
refl 19
law 45956
subst 45954 18 45399 45955 45957
subst 45946 45947 31 45953 45958
= 1 45945
+ 45551 1
+ 99 25
= 45961 45962
= 45359 45346
all 45964
spec 23 17 310
spec 45965 5 45966
spec 45963 1 45967
subst 45960 19 20 45968 45957
subst 45944 19 31 45959 45969
gen 45970
gen 45971
gen 45972
mp 35 45942 45973
intro 45974
+ 17 13
+ 44670 17
= 1 45977
spec 45965 1 45966
spec 45384 5 45979
refl 26
law 45981
subst 45978 26 45976 45980 45982
= 45943 100
refl 20
law 45985
subst 45984 8 13 44948 45986
subst 45944 45976 26 45983 45987
subst 45946 20 26 45988 45968
gen 45989
gen 45990
gen 45991
mp 30 45975 45992
intro 45993
+ 18 151
+ 17 44914
= 45995 45996
imp 21 45997
all 45998
+ 8 0
+ 5 44723
= 46000 46001
ind 21
+ 18 0
= 46004 1
= 18 25
= 1 44725
refl 44723
law 46008
subst 46007 44723 1 44729 46009
refl 8
law 46011
subst 46006 1 44723 46010 46012
add0 8
law 46014
subst 46005 8 46001 46013 46015
mp 46002 46003 46016
+ 45551 6
= 46018 1
s 19
s 45945
= 46021 1
s 20
s 45943
= 46024 1
+ 17 9
+ 99 45627
= 46027 100
= 1 44928
subst 46029 44914 9 45676 44996
refl 46026
law 46031
subst 46028 9 44914 46030 46032
= 1 46027
addS 17 8
law 46035
subst 46034 46026 46023 46036 46032
subst 46025 46026 45996 46033 46037
= 46021 151
refl 46020
law 46040
subst 46039 19 20 310 46041
subst 46022 46023 45996 46038 46042
addS 18 1
law 46044
subst 46019 46020 45996 46043 46045
intro 46046
gen 46047
mp 45999 46017 46048
gen 46049
gen 46050
mp 24 45994 46051
intro 46052
+ 151 5
= 44914 46054
imp 14 46055
all 46056
= 44723 2
ind 14
+ 0 5
= 1 46060
refl 2
law 46062
subst 46061 2 1 45457 46063
subst 45445 1 2 46064 44729
mp 46058 46059 46065
= 45627 1
s 13
+ 6 17
= 1 46069
spec 11 1 310
spec 10 5 46071
refl 46054
law 46073
subst 46070 46054 46068 46072 46074
= 45627 151
refl 9
law 46077
subst 46076 8 13 310 46078
subst 46067 46068 46054 46075 46079
subst 44929 9 46054 46080 45676
intro 46081
gen 46082
mp 46057 46066 46083
gen 46084
mp 16 46053 46085
intro 46086
+ 6 151
s 44914
= 46088 46089
imp 10 46090
all 46091
+ 151 0
= 46093 44724
ind 10
+ 6 0
= 46096 1
subst 44838 1 44723 46010 44861
add0 151
law 46099
subst 46097 151 44724 46098 46100
mp 46094 46095 46101
+ 139 6
= 46103 1
s 7
s 44930
= 46106 1
s 9
s 45627
= 46109 151
refl 46108
law 46111
subst 46110 9 44914 46030 46112
= 46106 151
refl 46105
law 46115
subst 46114 7 9 310 46116
subst 46107 46108 46089 46113 46117
addS 6 1
law 46119
subst 46104 46105 46089 46118 46120
intro 46121
gen 46122
mp 46092 46102 46123
gen 46124
mp 12 46087 46125
intro 46126
+ 0 151
= 46128 151
imp 3 46129
all 46130
= 4154 0
ind 3
mp 46132 46133 4156
+ 0 6
= 46135 1
s 2
s 46060
= 46138 151
refl 46137
law 46140
subst 46139 2 1 310 46141
addS 0 1
law 46143
subst 46136 46137 151 46142 46144
intro 46145
gen 46146
mp 46131 46134 46147
mp 4 46127 46148"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((n0 = 0) → (((n2 * n3) = 0) → (((n6 * n7) = 0) → (((n0 * n1) = 0) → (((n4 * n5) = 0) → (((n8 * n9) = 0) → ((((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9)))))) = (((((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((n0 = 0) → (((n2 * n3) = 0) → (((n6 * n7) = 0) → (((n0 * n1) = 0) → (((n4 * n5) = 0) → (((n8 * n9) = 0) → ((((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9)))))) = (((((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9))))))))))))))))))))))) :=
  exportedNegative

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
