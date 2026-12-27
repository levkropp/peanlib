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
  peanis_table% "v n7
v n6
* 0 1
z
= 2 3
v n5
v n4
* 5 6
= 7 3
v n3
v n2
* 9 10
= 11 3
v n1
v n0
* 13 14
= 15 3
* 5 5
* 6 6
+ 17 18
* 1 9
* 0 10
+ 20 21
* 22 9
* 0 9
* 1 10
+ 24 25
* 26 10
+ 23 27
+ 19 28
+ 29 14
* 6 5
+ 31 7
* 26 9
* 22 10
+ 33 34
+ 32 35
+ 36 13
= 30 37
v n9
* 39 9
v n8
* 41 10
+ 40 42
v n11
* 44 0
v n10
* 46 1
+ 45 47
* 48 13
* 46 0
* 44 1
+ 50 51
* 52 14
+ 49 53
+ 43 54
+ 55 3
* 41 9
* 39 10
+ 57 58
* 52 13
* 48 14
+ 60 61
+ 59 62
s 3
+ 63 64
= 56 65
* 39 13
* 41 14
+ 67 68
+ 69 26
+ 70 3
* 41 13
* 39 14
+ 72 73
+ 74 22
+ 75 3
= 71 76
+ 5 6
= 78 64
imp 77 79
imp 66 80
imp 16 81
imp 12 82
all 83
all 84
all 85
all 86
= 13 64
+ 27 23
+ 19 89
+ 90 3
+ 34 33
+ 32 92
+ 93 64
= 91 94
* 5 10
* 6 9
+ 96 97
* 9 5
* 10 6
+ 99 100
+ 98 101
+ 102 3
* 6 10
* 5 9
+ 104 105
* 10 5
* 9 6
+ 107 108
+ 106 109
+ 110 3
= 103 111
bot
imp 112 113
imp 95 114
imp 115 113
imp 88 116
= 14 64
+ 7 31
+ 119 35
+ 120 3
+ 18 17
+ 122 28
+ 123 64
= 121 124
+ 105 104
+ 108 107
+ 126 127
+ 128 3
+ 97 96
+ 100 99
+ 130 131
+ 132 3
= 129 133
imp 134 113
imp 125 135
imp 136 113
imp 118 137
imp 138 113
imp 117 139
imp 140 113
imp 141 113
imp 87 142
imp 143 113
imp 38 144
imp 16 145
imp 12 146
imp 8 147
imp 4 148
all 149
all 150
all 151
all 152
all 153
all 154
all 155
all 156
= 44 3
* 44 46
= 159 3
* 39 41
= 161 3
* 39 39
* 41 41
+ 163 164
* 52 0
* 48 1
+ 166 167
+ 165 168
+ 169 6
* 41 39
+ 171 161
* 48 0
* 52 1
+ 173 174
+ 172 175
+ 176 5
= 170 177
+ 5 3
+ 6 64
= 179 180
imp 77 181
imp 66 182
imp 16 183
imp 12 184
imp 178 185
imp 8 186
imp 4 187
imp 162 188
imp 160 189
imp 158 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202
+ 13 3
+ 14 64
= 204 205
imp 206 116
imp 38 207
imp 16 208
imp 12 209
imp 8 210
imp 4 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
all 219
imp 220 113
imp 203 221
imp 222 113
imp 157 223"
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
= 7 5
imp 151 86
all 152
imp 153 86
imp 154 86
all 155
s 17
+ 157 1
= 158 5
imp 159 86
all 160
imp 161 86
imp 96 86
imp 162 163
all 164
all 165
= 1 0
imp 167 86
s 1
= 5 169
imp 170 86
all 171
imp 172 86
imp 168 173
all 174
imp 163 162
imp 100 176
all 177
all 178
= 8 17
imp 180 86
all 181
imp 182 86
imp 183 96
imp 100 184
all 185
all 186
+ 51 1
= 188 17
imp 189 86
all 190
imp 191 86
= 188 5
imp 193 86
all 194
imp 195 86
= 188 66
imp 197 86
all 198
imp 199 86
imp 196 200
imp 192 201
all 202
all 203
= 56 0
= 5 0
imp 206 86
imp 207 167
imp 205 208
all 209
all 210
v n5
= 212 0
* 104 17
= 214 0
* 17 104
+ 216 214
* 212 5
* 119 1
+ 218 219
* 220 5
* 119 5
* 212 1
+ 222 223
* 224 1
+ 221 225
+ 217 226
= 227 0
imp 205 228
imp 215 229
imp 213 230
all 231
all 232
all 233
all 234
all 235
all 236
= 8 0
imp 238 86
all 239
imp 240 86
imp 241 167
all 242
v n7
= 244 0
v n6
* 244 246
= 247 0
* 212 119
= 249 0
* 212 212
* 119 119
+ 251 252
* 246 104
* 244 17
+ 254 255
* 256 104
* 244 104
* 246 17
+ 258 259
* 260 17
+ 257 261
+ 253 262
+ 263 1
* 119 212
+ 265 249
* 260 104
* 256 17
+ 267 268
+ 266 269
+ 270 5
= 264 271
imp 272 167
imp 205 273
imp 215 274
imp 250 275
imp 248 276
imp 245 277
all 278
all 279
all 280
all 281
all 282
all 283
all 284
all 285
v n9
* 287 104
v n8
* 289 17
+ 288 290
v n11
* 292 244
v n10
* 294 246
+ 293 295
* 296 5
* 294 244
* 292 246
+ 298 299
* 300 1
+ 297 301
+ 291 302
+ 303 0
* 289 104
* 287 17
+ 305 306
* 300 5
* 296 1
+ 308 309
+ 307 310
+ 311 51
= 304 312
* 287 5
* 289 1
+ 314 315
+ 316 260
+ 317 0
* 289 5
* 287 1
+ 319 320
+ 321 256
+ 322 0
= 318 323
+ 212 119
= 325 51
imp 324 326
imp 313 327
imp 205 328
imp 215 329
all 330
all 331
all 332
all 333
= 5 51
+ 261 257
+ 253 336
+ 337 0
+ 268 267
+ 266 339
+ 340 51
= 338 341
* 212 17
* 119 104
+ 343 344
* 104 212
* 17 119
+ 346 347
+ 345 348
+ 349 0
* 212 104
+ 138 351
* 17 212
* 104 119
+ 353 354
+ 352 355
+ 356 0
= 350 357
imp 358 86
imp 342 359
imp 360 86
imp 335 361
= 1 51
+ 249 265
+ 364 269
+ 365 0
+ 252 251
+ 367 262
+ 368 51
= 366 369
+ 351 138
+ 354 353
+ 371 372
+ 373 0
+ 344 343
+ 347 346
+ 375 376
+ 377 0
= 374 378
imp 379 86
imp 370 380
imp 381 86
imp 363 382
imp 383 86
imp 362 384
imp 385 86
imp 386 86
imp 334 387
imp 388 86
imp 272 389
imp 205 390
imp 215 391
imp 250 392
imp 248 393
all 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
imp 402 402
= 292 0
* 292 294
= 405 0
* 287 289
= 407 0
* 287 287
* 289 289
+ 409 410
* 300 244
* 296 246
+ 412 413
+ 411 414
+ 415 119
* 289 287
+ 417 407
* 296 244
* 300 246
+ 419 420
+ 418 421
+ 422 212
= 416 423
+ 212 0
+ 119 51
= 425 426
imp 324 427
imp 313 428
imp 205 429
imp 215 430
imp 424 431
imp 250 432
imp 248 433
imp 408 434
imp 406 435
imp 404 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
all 448
imp 402 449
+ 212 17
+ 119 104
= 451 452
= 105 18
+ 212 1
+ 119 5
= 455 456
imp 454 457
imp 453 458
all 459
all 460
all 461
all 462
all 463
all 464
+ 5 0
+ 1 51
= 466 467
imp 468 361
imp 272 469
imp 205 470
imp 215 471
imp 250 472
imp 248 473
all 474
all 475
all 476
all 477
all 478
all 479
all 480
all 481
hyp
mp 402 483 483
mp 449 483 484
mp 482 485 483
intro 486
intro 487
intro 488
+ 263 0
+ 270 51
= 490 491
+ 337 270
+ 340 263
= 493 494
* 246 246
+ 496 251
* 289 119
+ 498 258
* 499 104
* 244 119
+ 501 305
* 502 119
+ 500 503
+ 497 504
* 212 246
* 246 212
+ 506 507
* 499 119
* 502 104
+ 509 510
+ 508 511
+ 505 512
+ 510 509
+ 508 514
+ 503 500
+ 497 516
+ 515 517
= 513 518
+ 517 1
+ 512 51
= 520 521
+ 505 1
+ 515 51
= 523 524
imp 522 525
imp 519 526
* 244 244
+ 528 496
* 287 212
+ 530 498
* 531 119
* 289 212
* 287 119
+ 533 534
* 535 212
+ 532 536
+ 529 537
* 246 244
+ 539 247
* 531 212
* 535 119
+ 541 542
+ 540 543
+ 538 544
+ 542 541
+ 540 546
+ 536 532
+ 529 548
+ 547 549
= 545 550
+ 549 1
+ 544 5
= 552 553
+ 538 1
+ 547 5
= 555 556
imp 554 557
imp 551 558
all 559
+ 410 528
+ 295 530
* 562 212
* 287 246
* 294 212
+ 564 565
* 566 246
+ 563 567
+ 561 568
+ 569 17
* 244 289
* 289 244
+ 571 572
* 566 212
* 562 246
+ 574 575
+ 573 576
+ 567 563
+ 561 578
+ 577 579
= 570 580
+ 579 1
= 582 18
+ 569 1
+ 577 5
= 584 585
imp 583 586
imp 581 587
all 588
all 589
+ 413 412
+ 411 591
+ 592 17
+ 420 419
+ 418 594
+ 595 104
= 593 596
+ 592 1
+ 595 5
= 598 599
imp 454 600
imp 597 601
all 602
all 603
all 604
* 294 294
+ 606 409
v n12
* 608 289
+ 609 293
* 610 244
* 292 289
* 608 244
+ 612 613
* 614 289
+ 611 615
+ 607 616
+ 617 17
= 618 452
+ 617 1
= 620 456
imp 454 621
imp 619 622
all 623
all 624
all 625
all 626
spec 464 337 483
spec 627 340 628
spec 605 263 629
spec 590 270 630
spec 560 51 631
spec 527 0 632
= 513 1
* 17 246
* 17 635
* 17 244
* 17 637
* 104 246
* 17 639
* 104 244
* 17 641
* 104 639
* 104 641
+ 265 251
+ 265 645
+ 252 646
+ 644 647
+ 643 648
+ 642 649
+ 642 650
+ 640 651
+ 640 652
+ 638 653
+ 636 654
= 1 518
= 518 1
+ 265 265
+ 644 658
+ 640 659
+ 640 660
+ 638 661
+ 643 367
+ 642 663
+ 642 664
+ 636 665
+ 662 666
* 104 289
* 104 668
* 119 244
* 104 670
* 119 289
* 119 672
+ 506 506
+ 673 674
+ 671 675
+ 671 676
+ 669 677
* 104 672
* 119 670
+ 251 496
+ 680 681
+ 679 682
+ 679 683
+ 644 684
+ 678 685
= 686 1
+ 636 653
+ 638 688
+ 644 1
+ 669 690
+ 669 1
+ 644 692
= 691 693
* 119 287
* 119 695
+ 696 8
+ 696 1
+ 5 698
= 697 699
all 700
spec 34 638 483
spec 701 636 702
spec 694 653 703
+ 661 666
+ 638 705
+ 677 685
+ 669 707
= 708 692
= 707 1
+ 636 652
+ 640 711
+ 671 690
+ 671 1
+ 644 714
= 713 715
* 212 289
* 119 717
+ 718 8
+ 718 1
+ 5 720
= 719 721
all 722
spec 34 640 483
spec 723 636 724
spec 716 652 725
+ 660 666
+ 640 727
+ 676 685
+ 671 729
= 730 714
= 729 1
+ 636 651
+ 640 733
spec 716 651 725
+ 659 666
+ 640 736
+ 675 685
+ 671 738
= 739 714
= 738 1
+ 643 647
+ 642 742
+ 642 743
+ 636 744
+ 644 745
+ 506 496
+ 506 747
+ 251 748
+ 680 749
+ 679 750
+ 679 751
+ 644 752
+ 673 753
= 754 1
+ 644 744
+ 636 756
+ 673 752
+ 644 758
= 759 690
= 758 1
+ 644 743
+ 642 762
+ 673 751
+ 679 764
+ 679 1
= 765 766
= 764 1
+ 644 742
+ 642 769
+ 673 750
+ 679 771
= 772 766
+ 680 1
+ 673 774
+ 673 1
+ 680 776
= 775 777
* 212 287
* 212 779
+ 780 8
+ 780 1
+ 5 782
= 781 783
all 784
spec 34 644 483
spec 785 643 786
spec 778 647 787
refl 770
law 789
subst 773 769 649 788 790
+ 673 766
+ 679 776
= 792 793
spec 785 642 786
spec 794 742 795
subst 768 770 650 791 796
refl 763
law 798
subst 767 762 650 797 799
spec 794 743 795
subst 761 763 651 800 801
refl 757
law 803
subst 760 756 651 802 804
+ 673 690
+ 644 776
= 806 807
spec 785 636 786
spec 808 744 809
subst 755 757 733 805 810
+ 658 666
+ 644 812
+ 674 685
+ 673 814
= 815 776
= 814 1
+ 252 645
+ 643 818
+ 642 819
+ 642 820
+ 636 821
+ 265 822
+ 251 747
+ 680 824
+ 679 825
+ 679 826
+ 644 827
+ 506 828
= 829 1
+ 265 821
+ 636 831
+ 506 827
+ 644 833
= 834 690
= 833 1
+ 265 820
+ 642 837
+ 506 826
+ 679 839
= 840 766
= 839 1
+ 265 819
+ 642 843
+ 506 825
+ 679 845
= 846 766
= 845 1
+ 265 818
+ 643 849
+ 506 824
+ 680 851
= 852 774
+ 251 1
+ 506 854
+ 506 1
+ 251 856
= 855 857
+ 539 8
+ 539 1
+ 5 860
= 859 861
all 862
spec 34 265 483
spec 863 252 864
spec 858 645 865
refl 850
law 867
subst 853 849 647 866 868
+ 506 774
+ 680 856
= 870 871
spec 863 643 864
spec 872 818 873
subst 848 850 742 869 874
refl 844
law 876
subst 847 843 742 875 877
+ 506 766
+ 679 856
= 879 880
spec 863 642 864
spec 881 819 882
subst 842 844 743 878 883
refl 838
law 885
subst 841 837 743 884 886
spec 881 820 882
subst 836 838 744 887 888
refl 832
law 890
subst 835 831 744 889 891
+ 506 690
+ 644 856
= 893 894
spec 863 636 864
spec 895 821 896
subst 830 832 745 892 897
+ 265 666
+ 265 899
+ 506 685
+ 506 901
= 902 856
= 901 1
+ 265 665
+ 636 905
+ 506 684
+ 644 907
= 908 690
= 907 1
+ 265 664
+ 642 911
+ 506 683
+ 679 913
= 914 766
= 913 1
+ 265 663
+ 642 917
+ 506 682
+ 679 919
= 920 766
= 919 1
+ 265 367
+ 643 923
+ 506 681
+ 680 925
= 926 774
spec 858 251 865
refl 924
law 929
subst 927 923 818 928 930
spec 872 367 873
subst 922 924 819 931 932
refl 918
law 934
subst 921 917 819 933 935
spec 881 663 882
subst 916 918 820 936 937
refl 912
law 939
subst 915 911 820 938 940
spec 881 664 882
subst 910 912 821 941 942
refl 906
law 944
subst 909 905 821 943 945
spec 895 665 896
subst 904 906 822 946 947
refl 900
law 949
subst 903 899 822 948 950
+ 674 1
+ 506 856
= 952 953
+ 539 5
+ 955 1
= 956 859
all 957
spec 23 265 483
spec 958 265 959
spec 954 666 960
subst 817 900 823 951 961
subst 817 823 745 898 962
refl 813
law 964
subst 816 812 745 963 965
+ 675 1
+ 673 952
= 967 968
+ 780 5
+ 970 1
= 971 781
all 972
spec 23 644 483
spec 973 658 974
spec 969 666 975
subst 741 813 746 966 976
subst 741 746 733 811 977
refl 737
law 979
subst 740 736 733 978 980
+ 676 1
+ 671 967
= 982 983
+ 718 5
+ 985 1
= 986 719
all 987
spec 23 640 483
spec 988 659 989
spec 984 666 990
subst 732 737 734 981 991
subst 732 734 711 735 992
refl 728
law 994
subst 731 727 711 993 995
+ 677 1
+ 671 982
= 997 998
spec 988 660 989
spec 999 666 1000
subst 710 728 712 996 1001
subst 710 712 688 726 1002
refl 706
law 1004
subst 709 705 688 1003 1005
+ 678 1
+ 669 997
= 1007 1008
+ 696 5
+ 1010 1
= 1011 697
all 1012
spec 23 638 483
spec 1013 661 1014
spec 1009 666 1015
subst 687 706 689 1006 1016
subst 687 689 655 704 1017
+ 662 263
+ 678 517
= 1020 1007
= 517 1
+ 642 643
+ 642 1023
+ 636 1024
+ 367 1025
+ 679 680
+ 679 1027
+ 644 1028
+ 681 1029
= 1030 1
+ 643 251
+ 642 1032
+ 642 1033
+ 636 1034
+ 252 1035
+ 680 496
+ 679 1037
+ 679 1038
+ 644 1039
+ 251 1040
= 1041 1
+ 252 1034
+ 636 1043
+ 251 1039
+ 644 1045
= 1046 690
= 1045 1
+ 252 1033
+ 642 1049
+ 251 1038
+ 679 1051
= 1052 766
= 1051 1
+ 252 1032
+ 642 1055
+ 251 1037
+ 679 1057
= 1058 766
+ 251 774
+ 680 854
= 1060 1061
+ 496 8
+ 496 1
+ 5 1064
= 1063 1065
all 1066
spec 34 252 483
spec 1067 643 1068
spec 1062 251 1069
refl 1056
law 1071
subst 1059 1055 663 1070 1072
+ 251 766
+ 679 854
= 1074 1075
spec 1067 642 1068
spec 1076 1032 1077
subst 1054 1056 664 1073 1078
refl 1050
law 1080
subst 1053 1049 664 1079 1081
spec 1076 1033 1077
subst 1048 1050 665 1082 1083
refl 1044
law 1085
subst 1047 1043 665 1084 1086
+ 251 690
+ 644 854
= 1088 1089
spec 1067 636 1068
spec 1090 1034 1091
subst 1042 1044 666 1087 1092
+ 251 1025
+ 252 1094
+ 496 1029
+ 251 1096
= 1097 854
= 1096 1
+ 251 1024
+ 636 1100
+ 496 1028
+ 644 1102
= 1103 690
= 1102 1
+ 251 1023
+ 642 1106
+ 496 1027
+ 679 1108
= 1109 766
= 1108 1
+ 251 643
+ 642 1112
+ 496 680
+ 679 1114
= 1115 766
+ 1 496
= 1064 1117
spec 15 251 483
spec 1118 643 1119
refl 1113
law 1121
subst 1116 1112 1032 1120 1122
+ 496 766
+ 679 1064
= 1124 1125
+ 528 8
+ 528 1
+ 5 1128
= 1127 1129
all 1130
spec 34 251 483
spec 1131 642 1132
spec 1126 643 1133
subst 1111 1113 1033 1123 1134
refl 1107
law 1136
subst 1110 1106 1033 1135 1137
spec 1126 1023 1133
subst 1105 1107 1034 1138 1139
refl 1101
law 1141
subst 1104 1100 1034 1140 1142
+ 496 690
+ 644 1064
= 1144 1145
spec 1131 636 1132
spec 1146 1024 1147
subst 1099 1101 1035 1143 1148
refl 1095
law 1150
subst 1098 1094 1035 1149 1151
+ 681 1
+ 251 1064
= 1153 1154
+ 496 5
+ 1156 1
= 1157 1063
all 1158
spec 23 252 483
spec 1159 251 1160
spec 1155 1025 1161
subst 1031 1095 1036 1152 1162
subst 1031 1036 666 1093 1163
+ 681 516
= 1165 1153
= 516 1
+ 636 642
+ 1023 1168
+ 644 679
+ 1027 1170
= 1171 1
+ 636 1023
+ 642 1173
+ 679 690
+ 644 766
= 1175 1176
* 119 779
+ 1178 8
+ 1178 1
+ 5 1180
= 1179 1181
all 1182
spec 34 642 483
spec 1183 636 1184
spec 1177 1023 1185
+ 643 1168
+ 642 1187
+ 680 1170
+ 679 1189
= 1190 766
= 1189 1
+ 643 642
+ 636 1193
+ 680 679
+ 644 1195
= 1196 690
+ 1 680
= 774 1198
spec 15 643 483
spec 1199 642 1200
refl 1194
law 1202
subst 1197 1193 1023 1201 1203
+ 680 690
+ 644 774
= 1205 1206
* 212 717
+ 1208 8
+ 1208 1
+ 5 1210
= 1209 1211
all 1212
spec 34 643 483
spec 1213 636 1214
spec 1207 642 1215
subst 1192 1194 1173 1204 1216
refl 1188
law 1218
subst 1191 1187 1173 1217 1219
+ 1027 1
+ 679 774
= 1221 1222
+ 1178 5
+ 1224 1
= 1225 1179
all 1226
spec 23 642 483
spec 1227 643 1228
spec 1223 1168 1229
subst 1172 1188 1174 1220 1230
subst 1172 1174 1025 1186 1231
+ 1023 261
+ 1027 500
= 1234 1221
= 500 1
+ 635 641
* 1237 17
+ 641 672
* 1239 104
= 1240 1
* 635 17
* 641 17
+ 1242 1243
* 641 104
* 672 104
+ 1245 1246
= 1247 1
+ 636 1243
+ 644 1246
= 1250 690
= 1246 1
* 104 637
* 119 668
= 1254 1
* 216 244
* 354 1
* 104 219
= 1257 1258
* 222 1
* 119 56
= 1260 1261
all 1262
spec 83 17 483
spec 1263 104 1264
spec 1259 244 1265
* 214 244
* 344 289
* 1 289
= 1268 1269
* 1 119
= 219 1271
spec 63 104 483
spec 1272 17 1273
refl 1267
law 1275
subst 1270 214 216 1274 1276
= 1 1268
* 344 1
* 104 1
* 119 1280
= 1279 1281
* 218 1
* 212 56
= 1283 1284
all 1285
spec 83 104 483
spec 1286 17 1287
spec 1282 244 1288
subst 1278 1267 1253 1289 1276
subst 1255 1267 1256 1277 1290
subst 1255 1256 642 1266 1291
* 104 255
* 119 305
= 1294 219
= 315 1269
spec 63 244 483
spec 1296 17 1297
refl 1293
law 1299
subst 1295 255 637 1298 1300
* 672 1
* 119 315
= 1302 1303
spec 1286 244 1287
spec 1304 17 1305
subst 1252 1293 1253 1301 1306
subst 1252 1253 642 1292 1307
refl 1249
law 1309
subst 1251 1243 642 1308 1310
+ 1 1246
= 1247 1312
= 1245 1
* 17 259
* 104 258
= 1316 1280
* 244 1
* 1 244
= 1318 1319
spec 63 246 483
spec 1320 17 1321
refl 1315
law 1323
subst 1317 259 635 1322 1324
* 641 1
* 104 1318
= 1326 1327
spec 1263 246 1264
spec 1328 17 1329
subst 1314 1315 636 1325 1330
refl 1244
law 1332
subst 1313 1242 636 1331 1333
subst 1248 1249 1168 1311 1334
* 1239 1
+ 1326 1302
= 1336 1337
+ 672 5
* 1339 1
+ 1302 56
= 1340 1341
all 1342
spec 77 635 483
spec 1343 641 1344
spec 1338 17 1345
subst 1241 1244 1168 1335 1346
* 1 104
= 500 1348
= 499 1
+ 641 635
+ 672 1
+ 1 672
= 1352 1353
spec 15 641 483
spec 1354 635 1355
+ 641 259
+ 672 258
= 1358 1352
refl 1357
law 1360
subst 1359 259 635 1322 1361
+ 1 258
= 499 1363
spec 1296 104 1297
refl 260
law 1366
subst 1364 258 641 1365 1367
subst 1350 1357 1351 1362 1368
subst 1350 1351 1237 1356 1369
refl 261
law 1371
subst 1349 260 1237 1370 1372
subst 1236 1238 1168 1347 1373
refl 1233
law 1375
subst 1235 261 1168 1374 1376
+ 1 500
= 516 1378
= 503 1
+ 637 639
* 1381 104
+ 668 670
* 1383 119
= 1384 1
* 637 104
* 639 104
+ 1386 1387
* 668 119
* 670 119
+ 1389 1390
= 1391 1
+ 642 1387
+ 679 1390
= 1394 766
= 1390 1
* 104 254
* 119 501
= 1398 219
spec 1320 104 1321
refl 1397
law 1401
subst 1399 254 639 1400 1402
* 670 1
* 119 1318
= 1404 1405
spec 1286 246 1287
spec 1406 104 1407
subst 1396 1397 643 1403 1408
refl 1393
law 1410
subst 1395 1387 643 1409 1411
+ 1 1390
= 1391 1413
= 1389 1
* 17 258
* 104 498
= 1417 1280
refl 1416
law 1419
subst 1418 258 641 1365 1420
* 668 1
* 104 315
= 1422 1423
spec 1263 244 1264
spec 1424 104 1425
subst 1415 1416 642 1421 1426
refl 1388
law 1428
subst 1414 1386 642 1427 1429
subst 1392 1393 1023 1412 1430
* 1383 1
+ 1422 1404
= 1432 1433
+ 695 5
* 1435 1
* 695 1
+ 1437 56
= 1436 1438
all 1439
spec 77 637 483
spec 1440 639 1441
spec 1434 104 1442
subst 1385 1388 1023 1431 1443
= 503 1271
= 502 1
+ 639 637
+ 670 1
+ 1 670
= 1448 1449
spec 15 639 483
spec 1450 637 1451
+ 639 255
+ 670 305
= 1454 1448
refl 1453
law 1456
subst 1455 255 637 1298 1457
+ 1 305
= 502 1459
refl 256
law 1461
subst 1460 254 639 1400 1462
subst 1446 1453 1447 1458 1463
subst 1446 1447 1381 1452 1464
refl 257
law 1466
subst 1445 256 1381 1465 1467
subst 1380 1382 1023 1444 1468
refl 262
law 1470
subst 1379 257 1023 1469 1471
subst 1167 1233 1169 1377 1472
subst 1167 1169 1025 1232 1473
refl 368
law 1475
subst 1166 262 1025 1474 1476
+ 1 516
= 517 1478
spec 1118 252 1119
refl 263
law 1481
subst 1479 253 367 1480 1482
subst 1022 368 1026 1477 1483
subst 1022 1026 666 1164 1484
refl 1019
law 1486
subst 1021 263 666 1485 1487
+ 1 517
= 518 1489
= 515 1
+ 640 644
+ 640 1492
+ 638 1493
+ 658 1494
+ 671 673
+ 671 1496
+ 669 1497
+ 674 1498
= 1499 1
+ 644 265
+ 640 1501
+ 640 1502
+ 638 1503
+ 265 1504
+ 673 506
+ 671 1506
+ 671 1507
+ 669 1508
+ 506 1509
= 1510 1
+ 265 1503
+ 638 1512
+ 506 1508
+ 669 1514
= 1515 692
= 1514 1
+ 265 1502
+ 640 1518
+ 506 1507
+ 671 1520
= 1521 714
= 1520 1
+ 265 1501
+ 640 1524
+ 506 1506
+ 671 1526
= 1527 714
+ 506 776
+ 673 856
= 1529 1530
spec 863 644 864
spec 1531 265 1532
refl 1525
law 1534
subst 1528 1524 659 1533 1535
+ 506 714
+ 671 856
= 1537 1538
spec 863 640 864
spec 1539 1501 1540
subst 1523 1525 660 1536 1541
refl 1519
law 1543
subst 1522 1518 660 1542 1544
spec 1539 1502 1540
subst 1517 1519 661 1545 1546
refl 1513
law 1548
subst 1516 1512 661 1547 1549
+ 506 692
+ 669 856
= 1551 1552
spec 863 638 864
spec 1553 1503 1554
subst 1511 1513 662 1550 1555
+ 265 1494
+ 265 1557
+ 506 1498
+ 506 1559
= 1560 856
= 1559 1
+ 265 1493
+ 638 1563
+ 506 1497
+ 669 1565
= 1566 692
= 1565 1
+ 265 1492
+ 640 1569
+ 506 1496
+ 671 1571
= 1572 714
= 1571 1
+ 265 644
+ 640 1575
+ 506 673
+ 671 1577
= 1578 714
+ 1 506
= 856 1580
spec 15 265 483
spec 1581 644 1582
refl 1576
law 1584
subst 1579 1575 1501 1583 1585
spec 1539 644 1540
subst 1574 1576 1502 1586 1587
refl 1570
law 1589
subst 1573 1569 1502 1588 1590
spec 1539 1492 1540
subst 1568 1570 1503 1591 1592
refl 1564
law 1594
subst 1567 1563 1503 1593 1595
spec 1553 1493 1554
subst 1562 1564 1504 1596 1597
refl 1558
law 1599
subst 1561 1557 1504 1598 1600
spec 954 1494 960
subst 1500 1558 1505 1601 1602
subst 1500 1505 662 1556 1603
+ 658 339
+ 674 514
= 1606 952
= 514 1
+ 638 640
+ 1609 1492
+ 669 671
+ 1611 1
+ 669 714
= 1612 1613
spec 1013 640 1014
spec 1614 1492 1615
+ 1609 267
+ 1611 509
= 1618 1612
= 509 1
* 1237 104
* 1239 119
= 1622 1
* 635 104
+ 1624 1245
* 641 119
* 672 119
+ 1626 1627
= 1628 1
+ 640 1245
+ 671 1627
= 1631 714
= 1627 1
* 119 498
= 1634 219
refl 1316
law 1636
subst 1635 258 641 1365 1637
spec 1304 104 1305
subst 1633 1316 644 1638 1639
refl 1630
law 1641
subst 1632 1245 644 1640 1642
+ 1 1627
= 1628 1644
= 1626 1
* 17 254
* 104 501
= 1648 1280
refl 1647
law 1650
subst 1649 254 639 1400 1651
spec 1328 104 1329
subst 1646 1647 640 1652 1653
refl 1625
law 1655
subst 1645 1624 640 1654 1656
subst 1629 1630 1492 1643 1657
spec 1338 104 1345
subst 1623 1625 1492 1658 1659
= 509 1271
refl 267
law 1662
subst 1661 260 1237 1370 1663
subst 1620 1621 1492 1660 1664
refl 1617
law 1666
subst 1619 267 1492 1665 1667
+ 1 509
= 514 1669
= 510 1
* 1381 17
* 1383 104
= 1673 1
* 637 17
* 639 17
+ 1675 1676
* 668 104
* 670 104
+ 1678 1679
= 1680 1
+ 638 1676
+ 669 1679
= 1683 692
= 1679 1
* 104 635
* 119 641
= 1687 1
* 216 246
spec 1259 246 1265
* 214 246
* 344 244
= 1692 1319
refl 1691
law 1694
subst 1693 214 216 1274 1695
= 1 1692
spec 1282 246 1288
subst 1697 1691 1686 1698 1695
subst 1688 1691 1689 1696 1699
subst 1688 1689 640 1690 1700
* 104 259
* 119 258
= 1703 219
refl 1702
law 1705
subst 1704 259 635 1322 1706
spec 1406 17 1407
subst 1685 1702 1686 1707 1708
subst 1685 1686 640 1701 1709
refl 1682
law 1711
subst 1684 1676 640 1710 1712
+ 1 1679
= 1680 1714
= 1678 1
* 17 255
* 104 305
= 1718 1280
refl 1717
law 1720
subst 1719 255 637 1298 1721
spec 1424 17 1425
subst 1716 1717 638 1722 1723
refl 1677
law 1725
subst 1715 1675 638 1724 1726
subst 1681 1682 1609 1713 1727
spec 1434 17 1442
subst 1674 1677 1609 1728 1729
= 510 1348
refl 268
law 1732
subst 1731 256 1381 1465 1733
subst 1671 1672 1609 1730 1734
refl 339
law 1736
subst 1670 268 1609 1735 1737
subst 1608 1617 1610 1668 1738
subst 1608 1610 1494 1616 1739
refl 1605
law 1741
subst 1607 339 1494 1740 1742
+ 1 514
= 515 1744
= 508 856
* 246 1
* 1 246
= 1747 1748
spec 63 212 483
spec 1749 119 1750
refl 266
law 1752
subst 1746 249 265 1751 1753
refl 340
law 1755
subst 1745 266 658 1754 1756
subst 1491 1605 1495 1743 1757
subst 1491 1495 662 1604 1758
refl 494
law 1760
subst 1490 340 662 1759 1761
subst 657 1019 667 1488 1762
subst 657 667 655 1018 1763
subst 656 494 655 1764 1761
+ 666 662
+ 685 678
= 1767 1
+ 665 662
+ 636 1769
+ 684 678
+ 644 1771
= 1772 690
= 1771 1
+ 640 650
+ 640 1775
+ 638 1776
+ 642 1777
+ 673 749
+ 680 1779
+ 679 1780
+ 671 1781
+ 671 1782
+ 669 1783
+ 679 1784
= 1785 1
+ 642 1776
+ 638 1787
+ 679 1783
+ 669 1789
= 1790 692
= 1789 1
+ 642 1775
+ 640 1793
+ 679 1782
+ 671 1795
= 1796 714
+ 679 714
+ 671 766
= 1798 1799
spec 1183 640 1184
spec 1800 650 1801
refl 1794
law 1803
subst 1797 1793 652 1802 1804
spec 1800 1775 1801
subst 1792 1794 653 1805 1806
refl 1788
law 1808
subst 1791 1787 653 1807 1809
+ 679 692
+ 669 766
= 1811 1812
spec 1183 638 1184
spec 1813 1776 1814
subst 1786 1788 654 1810 1815
+ 664 662
+ 642 1817
+ 683 678
+ 679 1819
= 1820 766
= 1819 1
+ 640 649
+ 640 1823
+ 638 1824
+ 642 1825
+ 671 1780
+ 671 1827
+ 669 1828
+ 679 1829
= 1830 1
+ 642 1824
+ 638 1832
+ 679 1828
+ 669 1834
= 1835 692
= 1834 1
+ 642 1823
+ 640 1838
+ 679 1827
+ 671 1840
= 1841 714
spec 1800 649 1801
refl 1839
law 1844
subst 1842 1838 1775 1843 1845
spec 1800 1823 1801
subst 1837 1839 1776 1846 1847
refl 1833
law 1849
subst 1836 1832 1776 1848 1850
spec 1813 1824 1814
subst 1831 1833 1777 1851 1852
+ 663 662
+ 642 1854
+ 682 678
+ 679 1856
= 1857 766
= 1856 1
+ 640 648
+ 640 1860
+ 638 1861
+ 643 1862
+ 671 1779
+ 671 1864
+ 669 1865
+ 680 1866
= 1867 1
+ 643 1861
+ 638 1869
+ 680 1865
+ 669 1871
= 1872 692
= 1871 1
+ 643 1860
+ 640 1875
+ 680 1864
+ 671 1877
= 1878 714
+ 680 714
+ 671 774
= 1880 1881
spec 1213 640 1214
spec 1882 648 1883
refl 1876
law 1885
subst 1879 1875 1823 1884 1886
spec 1882 1860 1883
subst 1874 1876 1824 1887 1888
refl 1870
law 1890
subst 1873 1869 1824 1889 1891
+ 680 692
+ 669 774
= 1893 1894
spec 1213 638 1214
spec 1895 1861 1896
subst 1868 1870 1825 1892 1897
+ 367 662
+ 643 1899
+ 681 678
+ 680 1901
= 1902 774
= 1901 1
+ 644 646
+ 640 1905
+ 640 1906
+ 638 1907
+ 252 1908
+ 673 748
+ 671 1910
+ 671 1911
+ 669 1912
+ 251 1913
= 1914 1
+ 252 1907
+ 638 1916
+ 251 1912
+ 669 1918
= 1919 692
= 1918 1
+ 252 1906
+ 640 1922
+ 251 1911
+ 671 1924
= 1925 714
= 1924 1
+ 252 1905
+ 640 1928
+ 251 1910
+ 671 1930
= 1931 714
+ 251 776
+ 673 854
= 1933 1934
spec 1067 644 1068
spec 1935 646 1936
refl 1929
law 1938
subst 1932 1928 648 1937 1939
+ 251 714
+ 671 854
= 1941 1942
spec 1067 640 1068
spec 1943 1905 1944
subst 1927 1929 1860 1940 1945
refl 1923
law 1947
subst 1926 1922 1860 1946 1948
spec 1943 1906 1944
subst 1921 1923 1861 1949 1950
refl 1917
law 1952
subst 1920 1916 1861 1951 1953
+ 251 692
+ 669 854
= 1955 1956
spec 1067 638 1068
spec 1957 1907 1958
subst 1915 1917 1862 1954 1959
+ 251 662
+ 252 1961
+ 496 678
+ 251 1963
= 1964 854
= 1963 1
+ 251 661
+ 638 1967
+ 496 677
+ 669 1969
= 1970 692
= 1969 1
+ 251 660
+ 640 1973
+ 496 676
+ 671 1975
= 1976 714
= 1975 1
+ 251 659
+ 640 1979
+ 496 675
+ 671 1981
= 1982 714
= 1981 1
+ 251 658
+ 644 1985
+ 496 674
+ 673 1987
= 1988 776
= 1987 1
+ 251 265
+ 265 1991
+ 496 506
+ 506 1993
= 1994 856
spec 1118 265 1119
refl 1992
law 1997
subst 1995 1991 645 1996 1998
+ 496 856
+ 506 1064
= 2000 2001
spec 1131 265 1132
spec 2002 265 2003
subst 1990 1992 646 1999 2004
refl 1986
law 2006
subst 1989 1985 646 2005 2007
+ 496 776
+ 673 1064
= 2009 2010
spec 1131 644 1132
spec 2011 658 2012
subst 1984 1986 1905 2008 2013
refl 1980
law 2015
subst 1983 1979 1905 2014 2016
+ 496 714
+ 671 1064
= 2018 2019
spec 1131 640 1132
spec 2020 659 2021
subst 1978 1980 1906 2017 2022
refl 1974
law 2024
subst 1977 1973 1906 2023 2025
spec 2020 660 2021
subst 1972 1974 1907 2026 2027
refl 1968
law 2029
subst 1971 1967 1907 2028 2030
+ 496 692
+ 669 1064
= 2032 2033
spec 1131 638 1132
spec 2034 661 2035
subst 1966 1968 1908 2031 2036
refl 1962
law 2038
subst 1965 1961 1908 2037 2039
spec 1155 662 1161
subst 1904 1962 1909 2040 2041
subst 1904 1909 1862 1960 2042
refl 1900
law 2044
subst 1903 1899 1862 2043 2045
+ 682 1
+ 680 1153
= 2047 2048
+ 1208 5
+ 2050 1
= 2051 1209
all 2052
spec 23 643 483
spec 2053 367 2054
spec 2049 662 2055
subst 1859 1900 1863 2046 2056
subst 1859 1863 1825 1898 2057
refl 1855
law 2059
subst 1858 1854 1825 2058 2060
+ 683 1
+ 679 2047
= 2062 2063
spec 1227 663 1228
spec 2064 662 2065
subst 1822 1855 1826 2061 2066
subst 1822 1826 1777 1853 2067
refl 1818
law 2069
subst 1821 1817 1777 2068 2070
+ 684 1
+ 679 2062
= 2072 2073
spec 1227 664 1228
spec 2074 662 2075
subst 1774 1818 1778 2071 2076
subst 1774 1778 654 1816 2077
refl 1770
law 2079
subst 1773 1769 654 2078 2080
+ 685 1
+ 644 2072
= 2082 2083
+ 673 5
+ 2085 1
+ 673 8
= 2086 2087
all 2088
spec 23 636 483
spec 2089 665 2090
spec 2084 662 2091
subst 1768 1770 655 2081 2092
+ 666 270
+ 685 512
= 2095 2082
= 512 1
+ 658 269
+ 674 511
= 2099 952
= 511 1
+ 1492 1609
+ 1496 1611
= 2103 1
+ 638 1492
+ 640 2105
+ 671 692
= 2107 1613
spec 723 638 724
spec 2108 1492 2109
+ 644 1609
+ 640 2111
+ 673 1611
+ 671 2113
= 2114 714
= 2113 1
+ 644 640
+ 638 2117
+ 673 671
+ 669 2119
= 2120 692
+ 1 673
= 776 2122
spec 15 644 483
spec 2123 640 2124
refl 2118
law 2126
subst 2121 2117 1492 2125 2127
+ 673 692
+ 669 776
= 2129 2130
spec 785 638 786
spec 2131 640 2132
subst 2116 2118 2105 2128 2133
refl 2112
law 2135
subst 2115 2111 2105 2134 2136
+ 1496 1
+ 671 776
= 2138 2139
spec 988 644 989
spec 2140 1609 2141
subst 2104 2112 2106 2137 2142
subst 2104 2106 1494 2110 2143
+ 1492 268
+ 1496 510
= 2146 2138
refl 2145
law 2148
subst 2147 268 1609 1735 2149
+ 1 510
= 511 2151
refl 269
law 2153
subst 2152 267 1492 1665 2154
subst 2101 2145 2102 2150 2155
subst 2101 2102 1494 2144 2156
refl 2098
law 2158
subst 2100 269 1494 2157 2159
+ 1 511
= 512 2161
refl 270
law 2163
subst 2162 266 658 1754 2164
subst 2097 2098 1495 2160 2165
subst 2097 1495 662 1604 2166
refl 2094
law 2168
subst 2096 270 662 2167 2169
+ 1 512
= 513 2171
= 505 1
+ 367 336
+ 681 504
= 2175 1153
= 504 1
+ 1168 1023
+ 1170 1
= 2179 1176
spec 2089 642 2090
spec 2180 1023 2181
+ 1168 257
+ 1170 503
= 2184 2179
refl 2183
law 2186
subst 2185 257 1023 1469 2187
+ 1 503
= 504 2189
refl 336
law 2191
subst 2190 261 1168 1374 2192
subst 2177 2183 2178 2188 2193
subst 2177 2178 1025 2182 2194
refl 2174
law 2196
subst 2176 336 1025 2195 2197
+ 1 504
= 505 2199
refl 337
law 2201
subst 2200 253 367 1480 2202
subst 2173 2174 1026 2198 2203
subst 2173 1026 666 1164 2204
refl 493
law 2206
subst 2172 337 666 2205 2207
subst 634 2094 1766 2170 2208
subst 634 1766 655 2093 2209
subst 634 655 494 1765 2210
mp 495 633 2211
+ 517 5
+ 512 17
= 2213 2214
+ 5 51
= 25 2216
imp 2217 522
imp 2215 2218
+ 549 17
+ 544 104
= 2220 2221
imp 454 554
imp 2222 2223
all 2224
+ 579 17
+ 575 574
+ 573 2227
+ 2228 119
= 2226 2229
= 120 18
+ 2228 5
= 582 2232
imp 2231 2233
imp 2230 2234
all 2235
all 2236
+ 415 17
+ 422 104
= 2238 2239
+ 415 1
+ 422 5
= 2241 2242
imp 454 2243
imp 2240 2244
all 2245
all 2246
all 2247
+ 615 611
+ 607 2249
+ 2250 17
= 2251 452
+ 2250 1
= 2253 456
imp 454 2254
imp 2252 2255
all 2256
all 2257
all 2258
all 2259
spec 464 263 483
spec 2260 270 2261
spec 2248 5 2262
spec 2237 1 2263
spec 2225 51 2264
spec 2219 0 2265
mp 272 2266 483
mp 468 2267 483
mp 492 2212 2268
mp 342 483 2269
+ 254 249
* 119 246
+ 2272 346
+ 2271 2273
+ 2274 0
= 2275 1
+ 354 346
+ 353 2277
+ 347 2278
* 246 119
+ 351 2280
+ 639 265
+ 2281 2282
+ 2283 0
= 1 2284
= 2284 1
+ 2279 0
add0 2279
law 2288
+ 1 0
= 2284 2290
= 2283 1
+ 376 355
+ 346 2272
+ 2294 2282
= 2295 1
+ 346 355
+ 347 2297
+ 2272 2282
+ 346 2299
+ 346 1
= 2300 2301
= 2299 1
+ 346 354
+ 353 2304
+ 2272 265
+ 639 2306
+ 639 1
= 2307 2308
+ 2272 1
+ 1 2272
= 2310 2311
spec 15 346 483
spec 2312 354 2313
refl 2305
law 2315
subst 2309 2304 2277 2314 2316
+ 2272 2308
+ 639 2310
= 2318 2319
* 212 244
+ 2321 8
+ 2321 1
+ 5 2323
= 2322 2324
all 2325
spec 34 346 483
spec 2326 353 2327
spec 2320 354 2328
subst 2303 2305 2278 2317 2329
refl 2298
law 2331
subst 2302 2297 2278 2330 2332
+ 2294 1
+ 346 2310
= 2334 2335
+ 2272 5
+ 2337 1
+ 2272 8
= 2338 2339
all 2340
spec 23 347 483
spec 2341 346 2342
spec 2336 355 2343
subst 2296 2298 2279 2333 2344
+ 1 2282
= 2283 2346
= 2281 1
+ 347 351
+ 346 2280
= 2350 2301
spec 1749 104 1750
refl 2349
law 2353
subst 2351 351 346 2352 2354
+ 1 2280
= 2281 2356
* 1 212
= 223 2358
spec 63 119 483
spec 2359 17 2360
refl 352
law 2362
subst 2357 138 347 2361 2363
subst 2348 2349 376 2355 2364
refl 356
law 2366
subst 2347 352 376 2365 2367
subst 2292 2293 2279 2345 2368
refl 357
law 2370
subst 2291 356 2279 2369 2371
subst 2286 2287 2279 2289 2372
subst 2285 357 2279 2373 2371
= 2275 2290
= 2274 1
+ 355 376
+ 2282 2294
= 2378 1
+ 347 2277
+ 353 2380
+ 639 2301
+ 346 2308
= 2382 2383
+ 670 8
+ 5 1448
= 2385 2386
all 2387
spec 34 353 483
spec 2388 347 2389
spec 2384 2277 2390
+ 354 376
+ 353 2392
+ 265 2294
+ 639 2394
= 2395 2308
+ 265 2301
+ 265 1
+ 346 2398
= 2397 2399
+ 506 8
+ 5 856
= 2401 2402
all 2403
spec 34 354 483
spec 2404 347 2405
spec 2400 346 2406
refl 2393
law 2408
subst 2396 2392 2380 2407 2409
+ 2282 1
+ 639 2398
= 2411 2412
+ 670 5
+ 2414 1
= 2415 2385
all 2416
spec 23 353 483
spec 2417 354 2418
spec 2413 376 2419
subst 2379 2393 2381 2410 2420
subst 2379 2381 2279 2391 2421
+ 355 348
+ 2282 2273
= 2424 2411
spec 2312 347 2313
refl 2423
law 2427
subst 2425 348 376 2426 2428
+ 1 2273
= 2274 2430
= 2271 1
+ 353 344
+ 639 249
= 2434 2308
spec 2359 104 2360
refl 2433
law 2437
subst 2435 344 354 2436 2438
+ 1 249
= 2271 2440
spec 1749 17 1750
refl 345
law 2443
subst 2441 343 353 2442 2444
subst 2432 2433 355 2439 2445
refl 349
law 2447
subst 2431 345 355 2446 2448
subst 2376 2423 2377 2429 2449
subst 2376 2377 2279 2422 2450
refl 350
law 2452
subst 2375 349 2279 2451 2453
subst 2276 2287 2279 2289 2454
subst 2276 2279 357 2374 2455
mp 358 2270 2456
intro 2457
intro 2458
intro 2459
intro 2460
intro 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
gen 2467
gen 2468
gen 2469
gen 2470
gen 2471
mp 482 489 2472
intro 2473
+ 104 17
+ 455 2475
+ 456 2475
= 2476 2477
+ 246 5
+ 2479 1
+ 451 1
= 2480 2481
= 2479 451
imp 2482 2483
+ 244 17
+ 2485 1
= 2486 8
= 2485 5
imp 2487 2488
all 2489
spec 40 455 483
spec 2490 456 2491
spec 2484 2475 2492
+ 2479 452
= 2494 1
+ 451 105
+ 246 104
+ 2497 456
= 2498 1
+ 452 105
+ 325 456
= 2501 1
+ 452 18
+ 325 2475
= 2504 1
+ 104 119
+ 17 2506
+ 5 2507
+ 451 452
= 1 2509
= 2509 1
+ 5 119
+ 17 104
+ 2512 2513
+ 17 212
+ 2515 2506
= 2516 1
+ 119 2513
+ 5 2518
+ 212 2506
+ 17 2520
= 2521 25
= 2520 1
+ 17 452
+ 104 325
= 2525 105
+ 1 212
= 455 2527
spec 15 119 483
spec 2528 104 2529
refl 2524
law 2531
subst 2526 452 2506 2530 2532
+ 212 105
+ 104 455
= 2534 2535
+ 246 8
+ 246 1
+ 5 2538
= 2537 2539
all 2540
spec 34 119 483
spec 2541 17 2542
spec 2536 104 2543
subst 2523 2524 2507 2533 2544
refl 2519
law 2546
subst 2522 2518 2507 2545 2547
+ 2515 1
+ 17 455
= 2549 2550
+ 127 1
+ 104 8
= 2552 2553
all 2554
spec 23 5 483
spec 2555 119 2556
spec 2551 2513 2557
subst 2517 2519 2508 2548 2558
+ 2512 2475
+ 2515 452
= 2561 2549
+ 1 119
= 120 2563
spec 15 104 483
spec 2564 17 2565
refl 2560
law 2567
subst 2562 2475 2513 2566 2568
+ 1 452
= 2509 2570
spec 2528 5 2529
refl 2477
law 2573
subst 2571 456 2512 2572 2574
subst 2511 2560 2514 2569 2575
subst 2511 2514 2508 2559 2576
subst 2510 2477 2508 2577 2574
+ 5 17
+ 2506 2579
+ 119 212
+ 2581 2513
= 2582 1
+ 17 119
+ 5 2584
+ 104 2585
+ 104 212
+ 17 2587
+ 119 2588
= 2589 1
+ 104 2584
+ 5 2591
+ 119 2587
+ 17 2593
= 2594 25
+ 119 105
+ 104 120
= 2596 2597
+ 212 8
+ 5 455
= 2599 2600
all 2601
spec 34 104 483
spec 2602 17 2603
spec 2598 119 2604
refl 2592
law 2606
subst 2595 2591 2507 2605 2607
+ 119 25
+ 17 120
= 2609 2610
spec 2602 5 2603
spec 2611 2584 2612
subst 2590 2592 2508 2608 2613
+ 119 2579
+ 104 2615
+ 212 2513
+ 119 2617
= 2618 120
= 2617 1
+ 5 125
+ 212 104
+ 17 2622
= 2623 25
spec 2528 17 2529
refl 2621
law 2626
subst 2624 125 2584 2625 2627
+ 212 25
= 2629 2550
spec 2541 5 2542
spec 2630 17 2631
subst 2620 2621 2585 2628 2632
refl 2616
law 2634
subst 2619 2615 2585 2633 2635
+ 2581 1
+ 119 455
= 2637 2638
+ 212 5
+ 2640 1
= 2641 2599
all 2642
spec 23 104 483
spec 2643 119 2644
spec 2639 2579 2645
subst 2583 2616 2586 2636 2646
subst 2583 2586 2508 2614 2647
+ 2506 18
+ 2581 2475
= 2650 2637
+ 1 104
= 105 2652
spec 15 17 483
spec 2653 5 2654
refl 2649
law 2656
subst 2651 18 2579 2655 2657
+ 1 2475
= 2504 2659
refl 2503
law 2661
subst 2660 452 2506 2530 2662
subst 2505 2649 2580 2658 2663
subst 2505 2580 2508 2648 2664
subst 2505 2508 2477 2578 2665
+ 325 1
= 2667 2504
= 1 456
refl 105
law 2670
subst 2669 105 18 483 2671
subst 2668 18 105 2672 2662
subst 2502 2503 2477 2666 2673
+ 1 456
= 2675 2501
= 1 2497
refl 451
law 2678
subst 2677 451 452 483 2679
refl 2500
law 2681
subst 2676 452 451 2680 2682
subst 2499 2500 2477 2674 2683
+ 1 2588
= 1 2498
+ 2515 2652
+ 104 246
+ 2688 2512
= 2689 1
+ 1 2587
+ 17 2691
+ 5 105
= 2553 2693
+ 119 8
+ 5 120
= 2695 2696
all 2697
spec 34 17 483
spec 2698 1 2699
spec 2694 2587 2700
+ 212 2652
+ 17 2702
+ 246 2512
+ 104 2704
= 2705 105
= 2704 1
+ 1 2622
+ 246 119
+ 5 2709
= 2710 8
+ 1 246
= 2538 2712
spec 15 212 483
spec 2713 104 2714
refl 2708
law 2716
subst 2711 2622 2587 2715 2717
+ 244 8
+ 244 1
+ 5 2720
= 2719 2721
all 2722
spec 34 212 483
spec 2723 1 2724
spec 2540 104 2725
subst 2707 2708 2691 2718 2726
refl 2703
law 2728
subst 2706 2702 2691 2727 2729
+ 2688 1
+ 104 2538
= 2731 2732
+ 456 1
= 2734 2695
all 2735
spec 23 17 483
spec 2736 212 2737
spec 2733 2652 2738
subst 2690 2703 2692 2730 2739
subst 2690 2692 2685 2701 2740
+ 2515 105
+ 2688 456
= 2743 2731
spec 2564 1 2565
refl 2742
law 2746
subst 2744 105 2652 2745 2747
= 2498 2675
spec 2713 17 2714
refl 2496
law 2751
subst 2749 451 2515 2750 2752
subst 2499 2742 2687 2748 2753
subst 2499 2687 2685 2741 2754
subst 2686 2496 2685 2755 2752
+ 2527 2513
+ 5 246
+ 2758 2506
= 2759 1
+ 1 2617
+ 246 2506
+ 5 2762
= 2763 8
= 2762 1
+ 104 2709
= 2766 105
refl 2623
law 2768
subst 2767 2622 2587 2715 2769
+ 246 105
= 2771 2732
spec 2723 17 2724
spec 2772 104 2773
subst 2765 2623 2588 2770 2774
refl 2761
law 2776
subst 2764 2617 2588 2775 2777
+ 2758 1
= 2779 2539
spec 23 1 483
spec 22 212 2781
spec 2780 2513 2782
subst 2760 2761 2685 2778 2783
+ 2527 2475
+ 2758 452
= 2786 2779
refl 2785
law 2788
subst 2787 2475 2513 2566 2789
= 2494 2570
spec 2713 1 2714
refl 2476
law 2793
subst 2791 455 2527 2792 2794
subst 2495 2785 2757 2790 2795
subst 2495 2757 2685 2784 2796
subst 2495 2685 2496 2756 2797
subst 2495 2496 2477 2684 2798
mp 2478 2493 2799
intro 2800
intro 2801
gen 2802
gen 2803
gen 2804
gen 2805
gen 2806
gen 2807
mp 465 2474 2808
intro 2809
= 119 0
+ 246 0
= 2812 1
+ 246 212
= 2814 1
= 51 467
= 1 212
refl 119
law 2818
subst 2817 119 0 483 2819
+ 0 51
= 1 2821
spec 3 51 483
refl 2821
law 2824
subst 2822 2821 51 2823 2825
subst 2816 0 119 2820 2826
subst 2815 51 426 2827 483
= 2812 2538
refl 425
law 2830
subst 2829 0 119 2820 2831
subst 2813 325 426 2828 2832
intro 2833
= 344 0
= 67 0
* 294 119
+ 2837 288
* 610 17
* 614 1
+ 2839 2840
+ 2838 2841
+ 2842 0
* 294 104
+ 534 2844
* 614 17
* 610 1
+ 2846 2847
+ 2845 2848
+ 2849 51
= 2843 2850
* 294 17
+ 2852 320
+ 2853 499
+ 2854 0
* 294 1
+ 306 2856
+ 2857 502
+ 2858 0
= 2855 2859
= 2814 51
imp 2860 2861
imp 2851 2862
imp 2836 2863
imp 2835 2864
* 292 212
+ 2866 2837
v n13
* 2868 287
+ 2869 609
* 2870 5
* 608 287
* 2868 289
+ 2872 2873
* 2874 1
+ 2871 2875
+ 2867 2876
+ 2877 0
* 292 119
+ 565 2879
* 2874 5
* 2870 1
+ 2881 2882
+ 2880 2883
+ 2884 51
= 2878 2885
* 292 5
+ 2887 2856
+ 2888 531
+ 2889 0
* 294 5
* 292 1
+ 2891 2892
+ 2893 535
+ 2894 0
= 2890 2895
+ 244 246
= 2897 51
imp 2896 2898
imp 2886 2899
imp 205 2900
imp 250 2901
all 2902
= 259 0
* 608 246
* 292 17
+ 2905 2906
v n14
* 2908 294
+ 2909 2869
* 2910 5
* 2868 294
* 2908 287
+ 2912 2913
* 2914 1
+ 2911 2915
+ 2907 2916
+ 2917 0
* 608 17
+ 299 2919
* 2914 5
* 2910 1
+ 2921 2922
+ 2920 2923
+ 2924 51
= 2918 2925
* 608 5
+ 2927 2892
+ 295 306
+ 2928 2929
+ 2930 0
* 608 1
+ 2887 2932
+ 564 2852
+ 2933 2934
+ 2935 0
= 2931 2936
+ 289 244
= 2938 51
imp 2937 2939
imp 2926 2940
imp 205 2941
imp 2904 2942
all 2943
all 2944
* 2868 104
+ 2946 2919
v n15
* 2948 292
+ 2949 2909
* 2950 5
* 2908 292
* 2948 294
+ 2952 2953
* 2954 1
+ 2951 2955
+ 2947 2956
+ 2957 0
* 608 104
* 2868 17
+ 2959 2960
* 2954 5
* 2950 1
+ 2962 2963
+ 2961 2964
+ 2965 51
= 2958 2966
* 2868 5
+ 2968 2932
* 292 104
+ 2970 2852
+ 2969 2971
+ 2972 0
* 2868 1
+ 2927 2974
+ 2844 2906
+ 2975 2976
+ 2977 0
= 2973 2978
+ 287 289
= 2980 51
imp 2979 2981
imp 2967 2982
imp 205 2983
imp 215 2984
all 2985
all 2986
all 2987
all 2988
= 212 51
+ 592 0
+ 595 51
= 2991 2992
+ 564 572
* 244 287
* 246 289
+ 2995 2996
+ 2994 2997
+ 2998 0
* 289 246
* 287 244
+ 3000 3001
* 246 287
+ 3003 571
+ 3002 3004
+ 3005 0
= 2999 3006
imp 3007 86
imp 2993 3008
imp 3009 86
imp 2990 3010
= 119 51
+ 407 417
+ 3013 421
+ 3014 0
+ 410 409
+ 3016 414
+ 3017 51
= 3015 3018
+ 3001 3000
+ 571 3003
+ 3020 3021
+ 3022 0
+ 572 564
+ 2996 2995
+ 3024 3025
+ 3026 0
= 3023 3027
imp 3028 86
imp 3019 3029
imp 3030 86
imp 3012 3031
imp 3032 86
imp 3011 3033
imp 3034 86
imp 3035 86
imp 2989 3036
* 608 292
= 3038 0
* 294 287
= 3040 0
= 572 0
= 1747 0
* 287 294
+ 3044 3040
* 610 289
* 614 244
+ 3046 3047
+ 3045 3048
+ 3049 246
= 2253 3050
* 2908 104
+ 3052 2960
v n16
* 3054 608
+ 3055 2949
* 3056 5
* 2948 608
* 3054 292
+ 3058 3059
* 3060 1
+ 3057 3061
+ 3053 3062
+ 3063 0
* 2908 17
+ 2946 3065
* 3060 5
* 3056 1
+ 3067 3068
+ 3066 3069
+ 3070 51
= 3064 3071
* 2908 5
+ 3073 2974
+ 2959 2906
+ 3074 3075
+ 3076 0
* 2908 1
+ 2968 3078
+ 2970 2919
+ 3079 3080
+ 3081 0
= 3077 3082
+ 294 119
= 3084 51
imp 3083 3085
imp 3072 3086
imp 205 3087
imp 215 3088
all 3089
all 3090
all 3091
all 3092
= 246 51
+ 617 0
+ 3047 3046
+ 3045 3096
+ 3097 51
= 3095 3098
+ 298 407
* 289 294
+ 3101 2995
+ 3100 3102
+ 3103 0
* 294 289
+ 3001 3105
* 244 294
+ 3107 417
+ 3106 3108
+ 3109 0
= 3104 3110
imp 3111 86
imp 3099 3112
imp 3113 86
imp 3094 3114
+ 3040 3044
+ 3116 3048
+ 3117 0
+ 409 606
+ 3119 2249
+ 3120 51
= 3118 3121
+ 3105 3001
+ 417 3107
+ 3123 3124
+ 3125 0
+ 407 298
+ 2995 3101
+ 3127 3128
+ 3129 0
= 3126 3130
imp 3131 86
imp 3122 3132
imp 3133 86
imp 363 3134
imp 3135 86
imp 3115 3136
imp 3137 86
imp 3138 86
imp 3093 3139
imp 3140 86
imp 3051 3141
imp 3043 3142
imp 3042 3143
imp 3041 3144
imp 3039 3145
* 2868 608
= 3147 0
* 292 292
+ 3149 606
* 2874 287
* 2870 289
+ 3151 3152
+ 3150 3153
+ 3154 1
* 294 292
+ 3156 405
* 2870 287
* 2874 289
+ 3158 3159
+ 3157 3160
+ 3161 5
= 3155 3162
* 2948 104
+ 3164 3065
v n17
* 3166 2868
+ 3167 3055
* 3168 5
* 3054 2868
* 3166 608
+ 3170 3171
* 3172 1
+ 3169 3173
+ 3165 3174
+ 3175 0
* 2948 17
+ 3052 3177
* 3172 5
* 3168 1
+ 3179 3180
+ 3178 3181
+ 3182 51
= 3176 3183
* 2948 5
+ 3185 3078
+ 3186 2947
+ 3187 0
* 2948 1
+ 3073 3189
+ 3190 2961
+ 3191 0
= 3188 3192
imp 3193 326
imp 3184 3194
imp 205 3195
imp 215 3196
all 3197
all 3198
all 3199
all 3200
+ 3152 3151
+ 3150 3202
+ 3203 0
+ 3159 3158
+ 3157 3205
+ 3206 51
= 3204 3207
+ 612 3040
* 287 292
+ 3210 3101
+ 3209 3211
+ 3212 0
* 292 287
+ 3105 3214
* 289 292
+ 3216 3044
+ 3215 3217
+ 3218 0
= 3213 3219
imp 3220 86
imp 3208 3221
imp 3222 86
imp 335 3223
+ 405 3156
+ 3225 3160
+ 3226 0
+ 606 3149
+ 3228 3153
+ 3229 51
= 3227 3230
+ 3214 3105
+ 3044 3216
+ 3232 3233
+ 3234 0
+ 3040 612
+ 3101 3210
+ 3236 3237
+ 3238 0
= 3235 3239
imp 3240 86
imp 3231 3241
imp 3242 86
imp 363 3243
imp 3244 86
imp 3224 3245
imp 3246 86
imp 3247 86
imp 3201 3248
imp 3249 86
imp 3163 3250
imp 205 3251
imp 408 3252
imp 406 3253
imp 3148 3254
all 3255
* 2908 2868
= 3257 0
= 2852 0
* 608 608
+ 3260 3149
+ 2912 3065
* 3262 294
+ 2909 2960
* 3264 17
+ 3263 3265
+ 3261 3266
+ 3267 1
* 292 608
+ 3269 3038
* 3264 294
* 3262 17
+ 3271 3272
+ 3270 3273
+ 3274 5
= 3268 3275
* 3054 104
+ 3277 3177
v n18
* 3279 2908
* 3166 246
+ 3280 3281
* 3282 5
* 3166 2908
* 3279 246
+ 3284 3285
* 3286 1
+ 3283 3287
+ 3278 3288
+ 3289 0
* 3054 17
+ 3164 3291
* 3286 5
* 3282 1
+ 3293 3294
+ 3292 3295
+ 3296 51
= 3290 3297
* 3054 5
+ 3299 3189
+ 3052 259
+ 3300 3301
+ 3302 0
* 3054 1
+ 3185 3304
+ 254 3065
+ 3305 3306
+ 3307 0
= 3303 3308
imp 3309 326
imp 3298 3310
imp 205 3311
imp 215 3312
all 3313
all 3314
all 3315
all 3316
+ 3265 3263
+ 3261 3318
+ 3319 0
+ 3272 3271
+ 3270 3321
+ 3322 51
= 3320 3323
+ 2919 405
* 294 608
* 17 292
+ 3326 3327
+ 3325 3328
+ 3329 0
* 608 294
+ 2906 3331
* 17 608
+ 3333 3156
+ 3332 3334
+ 3335 0
= 3330 3336
imp 3337 86
imp 3324 3338
imp 3339 86
imp 335 3340
+ 3038 3269
+ 3342 3273
+ 3343 0
+ 3149 3260
+ 3345 3266
+ 3346 51
= 3344 3347
+ 3331 2906
+ 3156 3333
+ 3349 3350
+ 3351 0
+ 405 2919
+ 3327 3326
+ 3353 3354
+ 3355 0
= 3352 3356
imp 3357 86
imp 3348 3358
imp 3359 86
imp 363 3360
imp 3361 86
imp 3341 3362
imp 3363 86
imp 3364 86
imp 3317 3365
imp 3366 86
imp 3276 3367
imp 205 3368
imp 3259 3369
imp 3039 3370
imp 3258 3371
all 3372
all 3373
* 2948 2908
= 3375 0
* 2868 2868
+ 3377 3260
* 3178 104
* 3165 17
+ 3379 3380
+ 3378 3381
+ 3382 1
* 608 2868
+ 3384 3147
* 3165 104
* 3178 17
+ 3386 3387
+ 3385 3388
+ 3389 5
= 3383 3390
* 3166 104
+ 3392 3291
v n19
* 3394 244
+ 3395 3285
* 3396 5
* 3279 244
* 3394 246
+ 3398 3399
* 3400 1
+ 3397 3401
+ 3393 3402
+ 3403 0
* 3166 17
+ 3277 3405
* 3400 5
* 3396 1
+ 3407 3408
+ 3406 3409
+ 3410 51
= 3404 3411
* 3166 5
+ 3413 3304
+ 3414 260
+ 3415 0
* 3166 1
+ 3299 3417
+ 3418 256
+ 3419 0
= 3416 3420
imp 3421 326
imp 3412 3422
imp 205 3423
imp 215 3424
all 3425
all 3426
all 3427
all 3428
+ 3380 3379
+ 3378 3430
+ 3431 0
+ 3387 3386
+ 3385 3433
+ 3434 51
= 3432 3435
+ 2960 2959
* 104 2868
+ 3438 3333
+ 3437 3439
+ 3440 0
+ 2919 2946
* 17 2868
* 104 608
+ 3443 3444
+ 3442 3445
+ 3446 0
= 3441 3447
imp 3448 86
imp 3436 3449
imp 3450 86
imp 335 3451
+ 3147 3384
+ 3453 3388
+ 3454 0
+ 3260 3377
+ 3456 3381
+ 3457 51
= 3455 3458
+ 3444 3443
+ 2947 3460
+ 3461 0
+ 3333 3438
+ 2961 3463
+ 3464 0
= 3462 3465
imp 3466 86
imp 3459 3467
imp 3468 86
imp 363 3469
imp 3470 86
imp 3452 3471
imp 3472 86
imp 3473 86
imp 3429 3474
imp 3475 86
imp 3391 3476
imp 205 3477
imp 215 3478
imp 3148 3479
imp 3376 3480
all 3481
all 3482
all 3483
* 3054 2948
= 3485 0
* 2908 119
= 3487 0
* 2908 2908
+ 3489 252
* 3292 104
* 3278 17
+ 3491 3492
+ 3490 3493
+ 3494 1
* 119 2908
+ 3496 3487
* 3278 104
* 3292 17
+ 3498 3499
+ 3497 3500
+ 3501 5
= 3495 3502
* 3279 104
+ 3504 290
v n20
* 3506 244
+ 3507 3399
* 3508 5
* 3506 246
+ 3395 3510
* 3511 1
+ 3509 3512
+ 3505 3513
+ 3514 0
* 3279 17
+ 305 3516
* 3511 5
* 3508 1
+ 3518 3519
+ 3517 3520
+ 3521 51
= 3515 3522
* 3279 5
+ 3524 315
+ 3525 260
+ 3526 0
* 3279 1
+ 319 3528
+ 3529 256
+ 3530 0
= 3527 3531
imp 3532 326
imp 3523 3533
imp 205 3534
imp 215 3535
all 3536
all 3537
all 3538
all 3539
+ 3492 3491
+ 3490 3541
+ 3542 0
+ 3499 3498
+ 3497 3544
+ 3545 51
= 3543 3546
+ 3065 344
* 104 2908
+ 3549 347
+ 3548 3550
+ 3551 0
+ 138 3052
* 17 2908
+ 3554 354
+ 3553 3555
+ 3556 0
= 3552 3557
imp 3558 86
imp 3547 3559
imp 3560 86
imp 335 3561
+ 3487 3496
+ 3563 3500
+ 3564 0
+ 252 3489
+ 3566 3493
+ 3567 51
= 3565 3568
+ 3052 138
+ 354 3554
+ 3570 3571
+ 3572 0
+ 344 3065
+ 347 3549
+ 3574 3575
+ 3576 0
= 3573 3577
imp 3578 86
imp 3569 3579
imp 3580 86
imp 363 3581
imp 3582 86
imp 3562 3583
imp 3584 86
imp 3585 86
imp 3540 3586
imp 3587 86
imp 3503 3588
imp 205 3589
imp 215 3590
imp 3488 3591
imp 3486 3592
all 3593
all 3594
all 3595
all 3596
* 3166 3054
= 3598 0
* 3406 104
* 3393 17
+ 3600 3601
+ 253 3602
+ 3603 1
* 3393 104
* 3406 17
+ 3605 3606
+ 266 3607
+ 3608 5
= 3604 3609
v n21
* 3611 244
+ 3612 3510
* 3613 5
* 3611 246
+ 3507 3615
* 3616 1
+ 3614 3617
+ 291 3618
+ 3619 0
* 3616 5
* 3613 1
+ 3621 3622
+ 307 3623
+ 3624 51
= 3620 3625
imp 3626 327
imp 205 3627
imp 215 3628
all 3629
all 3630
all 3631
all 3632
+ 3601 3600
+ 253 3634
+ 3635 0
+ 3606 3605
+ 266 3637
+ 3638 51
= 3636 3639
imp 3640 359
imp 3641 86
imp 335 3642
+ 364 3607
+ 3644 0
+ 367 3602
+ 3646 51
= 3645 3647
imp 3648 380
imp 3649 86
imp 363 3650
imp 3651 86
imp 3643 3652
imp 3653 86
imp 3654 86
imp 3633 3655
imp 3656 86
imp 3610 3657
imp 205 3658
imp 215 3659
imp 250 3660
imp 3599 3661
all 3662
all 3663
all 3664
all 3665
all 3666
= 3285 0
+ 254 3516
* 3669 104
+ 3504 259
* 3671 17
+ 3670 3672
+ 253 3673
+ 3674 1
* 3671 104
* 3669 17
+ 3676 3677
+ 266 3678
+ 3679 5
= 3675 3680
v n22
* 3682 244
+ 3683 295
* 3684 5
* 3682 246
+ 298 3686
* 3687 1
+ 3685 3688
+ 291 3689
+ 3690 0
* 3687 5
* 3684 1
+ 3692 3693
+ 307 3694
+ 3695 51
= 3691 3696
imp 3697 327
imp 205 3698
imp 215 3699
all 3700
all 3701
all 3702
all 3703
+ 3672 3670
+ 253 3705
+ 3706 0
+ 3677 3676
+ 266 3708
+ 3709 51
= 3707 3710
imp 3711 359
imp 3712 86
imp 335 3713
+ 364 3678
+ 3715 0
+ 367 3673
+ 3717 51
= 3716 3718
imp 3719 380
imp 3720 86
imp 363 3721
imp 3722 86
imp 3714 3723
imp 3724 86
imp 3725 86
imp 3704 3726
imp 3727 86
imp 3681 3728
imp 205 3729
imp 215 3730
imp 250 3731
imp 3668 3732
all 3733
all 3734
all 3735
all 3736
all 3737
all 3738
spec 401 292 484
spec 3739 294 3740
spec 3667 287 3741
spec 3597 289 3742
spec 3484 244 3743
spec 3374 246 3744
spec 3256 212 3745
spec 3146 119 3746
mp 406 3747 483
mp 408 3748 483
mp 248 3749 483
mp 250 3750 483
mp 424 3751 483
mp 2989 483 483
intro 3753
intro 3754
mp 3037 3752 3755
intro 3756
dne 3757
spec 2988 104 3758
spec 2945 17 3759
spec 2903 5 3760
spec 2865 1 3761
mp 215 3762 483
mp 205 3763 483
mp 313 3764 483
mp 324 3765 483
mp 326 2834 3766
intro 3767
= 608 0
imp 3051 167
imp 3043 3770
imp 3042 3771
imp 3041 3772
imp 3039 3773
imp 3769 3774
= 2868 0
imp 3163 167
imp 205 3777
imp 408 3778
imp 406 3779
imp 3148 3780
imp 3776 3781
all 3782
= 2908 0
imp 3276 167
imp 205 3785
imp 3259 3786
imp 3039 3787
imp 3258 3788
imp 3784 3789
all 3790
all 3791
= 2948 0
imp 3391 167
imp 205 3794
imp 215 3795
imp 3148 3796
imp 3376 3797
imp 3793 3798
all 3799
all 3800
all 3801
= 3054 0
imp 3503 167
imp 205 3804
imp 215 3805
imp 3488 3806
imp 3486 3807
imp 3803 3808
all 3809
all 3810
all 3811
all 3812
= 3166 0
imp 3610 167
imp 205 3815
imp 215 3816
imp 250 3817
imp 3599 3818
imp 3814 3819
all 3820
all 3821
all 3822
all 3823
all 3824
= 3279 0
imp 3681 167
imp 205 3827
imp 215 3828
imp 250 3829
imp 3668 3830
imp 3826 3831
all 3832
all 3833
all 3834
all 3835
all 3836
all 3837
spec 285 292 483
spec 3838 294 3839
spec 3825 287 3840
spec 3813 289 3841
spec 3802 244 3842
spec 3792 246 3843
spec 3783 212 3844
spec 3775 119 3845
mp 404 3846 483
mp 406 3847 483
mp 408 3848 483
mp 248 3849 483
mp 250 3850 483
mp 424 3851 483
mp 2811 3768 3852
intro 3853
intro 3854
intro 3855
intro 3856
intro 3857
intro 3858
intro 3859
intro 3860
intro 3861
intro 3862
gen 3863
gen 3864
gen 3865
gen 3866
gen 3867
gen 3868
gen 3869
gen 3870
gen 3871
gen 3872
gen 3873
gen 3874
intro 3875
mp 450 2810 3876
intro 3877
intro 483
mp 403 3878 3879
intro 3880
= 270 0
mp 207 483 483
mp 167 483 3883
intro 3884
spec 242 1 483
+ 2213 1
= 3887 0
imp 3888 86
all 3889
imp 3890 86
= 8 2213
imp 3892 86
all 3893
imp 3894 86
= 25 2220
imp 3896 86
all 3897
imp 3898 86
+ 2220 1
= 3900 5
imp 3901 86
all 3902
imp 3903 86
imp 3904 100
imp 3899 3905
spec 117 1 483
spec 116 264 3907
spec 3906 0 3908
+ 0 5
+ 3910 1
= 3911 2213
imp 3912 86
all 3913
imp 3914 86
= 8 3910
imp 3916 86
all 3917
imp 3918 86
+ 0 17
= 25 3920
imp 3921 86
all 3922
imp 3923 86
+ 3920 1
= 3925 5
imp 3926 86
all 3927
imp 3928 86
imp 3929 100
imp 3924 3930
spec 116 2 3907
spec 3931 264 3932
= 1 2
spec 102 1 483
spec 101 2 3935
= 1 3910
spec 3 1 483
refl 2
law 3939
subst 3937 2 1 3938 3940
mp 3934 3936 3941
mp 3919 3933 3942
= 3887 2213
imp 3944 86
all 3945
imp 3946 86
= 3925 2220
imp 3948 86
all 3949
imp 3950 86
imp 3904 3929
imp 3951 3952
+ 0 104
+ 3954 1
= 3955 17
imp 3956 86
all 3957
imp 3958 86
= 3955 5
imp 3960 86
all 3961
imp 3962 86
imp 100 3963
imp 3959 3964
all 3965
spec 117 2 483
spec 3966 264 3967
spec 3953 264 3968
= 2 517
imp 3970 86
all 3971
imp 3972 86
= 2 549
imp 3974 86
all 3975
imp 3976 86
+ 549 5
= 3925 3978
imp 3979 86
all 3980
imp 3981 86
imp 100 3982
imp 3977 3983
= 2 579
imp 3985 86
all 3986
imp 3987 86
+ 579 5
= 3925 3989
imp 3990 86
all 3991
imp 3992 86
imp 100 3993
imp 3988 3994
all 3995
= 2 104
imp 3997 86
all 3998
imp 3999 86
= 3925 127
imp 4001 86
all 4002
imp 4003 86
imp 100 4004
imp 4000 4005
all 4006
all 4007
spec 136 0 483
spec 4008 263 4009
spec 3996 1 4010
spec 3984 1 4011
spec 94 263 483
mp 3973 4012 4013
spec 89 1 483
mp 89 4014 4015
mp 3915 3969 4016
= 264 264
= 2213 1
imp 4019 3904
spec 102 264 483
spec 4020 264 4021
refl 264
law 4023
mp 4018 4022 4024
mp 3947 4017 4025
mp 3915 3943 4026
mp 3895 3909 4027
= 264 0
spec 4020 0 4021
= 42 0
= 1 512
subst 4032 270 0 483 2164
= 2 0
= 1 17
refl 5
law 4036
subst 4035 5 0 483 4037
add0 0
law 4039
subst 4034 0 5 4038 4040
subst 4031 0 270 4033 4041
subst 4019 271 0 4042 483
subst 4019 264 0 4043 4024
mp 4029 4030 4044
mp 3891 4028 4045
mp 241 3886 4046
mp 167 483 4047
intro 4048
mp 207 3885 4049
intro 4050
dne 4051
intro 4052
= 17 0
imp 4054 86
imp 4055 167
imp 2836 4056
spec 210 5 483
spec 4057 1 4058
mp 205 4059 483
mp 208 4053 4060
intro 4061
= 289 0
= 507 0
= 219 0
+ 498 1318
* 4066 119
+ 501 315
* 4068 1
+ 4067 4069
+ 508 4070
= 4071 0
imp 4065 4072
imp 4064 4073
imp 4063 4074
= 287 0
* 316 5
* 321 1
+ 4077 4078
+ 540 4079
= 4080 0
imp 205 4081
imp 248 4082
imp 4076 4083
all 4084
= 294 0
= 290 0
* 17 289
+ 4088 290
+ 2891 320
* 4090 5
+ 314 2856
* 4092 1
+ 4091 4093
+ 4089 4094
= 4095 0
imp 205 4096
imp 4087 4097
imp 4086 4098
all 4099
all 4100
* 2888 5
* 2893 1
+ 4102 4103
+ 217 4104
= 4105 0
imp 205 4106
imp 215 4107
imp 404 4108
all 4109
all 4110
all 4111
+ 2927 219
* 4113 5
+ 222 2932
* 4115 1
+ 4114 4116
+ 217 4117
= 4118 0
imp 205 4119
imp 215 4120
imp 3769 4121
all 4122
all 4123
all 4124
all 4125
spec 236 244 483
spec 4126 246 4127
spec 4112 212 4128
spec 4101 119 4129
spec 4085 104 4130
spec 4075 17 4131
mp 245 4132 483
mp 250 4133 483
mp 215 4134 483
mp 3882 4062 4135
intro 4136
intro 4137
intro 4138
intro 4139
intro 4140
intro 4141
gen 4142
gen 4143
gen 4144
gen 4145
gen 4146
gen 4147
gen 4148
gen 4149
mp 286 3881 4150
intro 4151
spec 186 1 483
spec 185 0 4153
mp 241 4154 483
spec 94 1 483
mp 94 4155 4156
intro 4157
gen 4158
mp 243 4152 4159
intro 4160
= 104 0
imp 4162 86
imp 4163 4054
+ 354 344
* 1 17
+ 4166 218
* 4167 17
+ 343 61
* 4169 5
+ 4168 4170
+ 4165 4171
= 4172 0
= 1 246
refl 212
law 4175
subst 4174 212 0 483 4176
+ 1271 219
* 0 17
+ 4179 218
* 4180 17
* 0 5
+ 343 4182
* 4183 5
+ 4181 4184
+ 4178 4185
= 4186 0
= 1 104
refl 17
law 4189
subst 4188 17 0 483 4190
* 0 119
* 119 0
+ 4192 4193
+ 4179 223
* 4195 17
+ 343 48
* 4197 1
+ 4196 4198
+ 4194 4199
= 4200 0
= 1 5
refl 1
law 4203
subst 4202 1 0 483 4204
* 212 0
+ 4179 4206
* 4207 17
* 0 0
+ 343 4209
* 4210 0
+ 4208 4211
+ 4194 4212
= 4213 1
+ 0 0
+ 4182 4193
* 4216 5
+ 222 4209
* 4218 0
+ 4217 4219
+ 0 4220
+ 0 4212
= 4222 2
= 4212 1
+ 0 4219
+ 0 4211
= 4226 2
= 4211 1
* 5 119
* 4229 0
mul0 4229
law 4231
* 1 0
= 4211 4233
= 4210 1
+ 4229 0
add0 4229
law 4237
+ 4229 4209
+ 353 4209
+ 353 1
= 4240 4241
mul0 0
law 4243
refl 4239
law 4245
subst 4242 4209 0 4244 4246
+ 1 4209
= 4210 4248
spec 2359 5 2360
refl 4218
law 4251
subst 4249 222 4229 4250 4252
subst 4235 4239 4236 4247 4253
subst 4235 4236 4229 4238 4254
refl 4219
law 4256
subst 4234 4218 4229 4255 4257
subst 4228 4230 0 4232 4258
refl 4225
law 4260
subst 4227 4219 0 4259 4261
+ 1 4211
= 4212 4263
= 4208 1
spec 49 5 483
= 4208 4166
= 4207 1
+ 0 4193
+ 0 4206
= 4270 2
mul0 119
law 4272
refl 4269
law 4274
subst 4271 4193 0 4273 4275
+ 1 4206
= 4207 4277
refl 4216
law 4279
subst 4278 4182 0 4266 4280
subst 4268 4269 4215 4276 4281
subst 4268 4215 0 4040 4282
refl 4217
law 4284
subst 4267 4216 0 4283 4285
subst 4265 4182 0 4266 4286
refl 4220
law 4288
subst 4264 4217 0 4287 4289
subst 4224 4225 4215 4262 4290
subst 4224 4215 0 4040 4291
refl 4221
law 4293
subst 4223 4220 0 4292 4294
+ 1 4212
= 4213 4296
* 0 104
* 104 0
+ 4298 4299
= 4194 1
+ 0 4299
= 4269 2
mul0 104
law 4304
refl 4302
law 4306
subst 4303 4299 0 4305 4307
+ 1 4193
= 4194 4309
spec 49 104 483
refl 4300
law 4312
subst 4310 4298 0 4311 4313
subst 4301 4302 4215 4308 4314
subst 4301 4215 0 4040 4315
+ 4300 4220
refl 4317
law 4318
subst 4297 4300 0 4316 4319
subst 4214 4221 4215 4295 4320
subst 4214 4215 0 4040 4321
subst 4201 0 1 4205 4322
subst 4187 0 17 4191 4323
subst 4173 0 212 4177 4324
intro 4325
mp 167 4326 3883
mp 228 483 4327
intro 4328
+ 48 218
* 4330 1
+ 223 4182
* 4332 5
+ 4331 4333
+ 4194 4334
= 4335 0
+ 4209 218
* 4337 0
+ 4206 4182
* 4339 5
+ 4338 4340
+ 4194 4341
= 4342 1
+ 4209 219
* 4344 0
+ 4193 48
* 4346 1
+ 4345 4347
+ 0 4348
+ 0 4341
= 4350 2
= 4341 1
+ 0 4347
+ 0 4340
= 4354 2
= 4340 1
spec 49 1 483
= 4340 61
= 4339 1
+ 0 48
+ 0 4182
= 4361 2
refl 4360
law 4363
subst 4362 48 0 4357 4364
+ 1 4182
= 4339 4366
refl 4346
law 4368
subst 4367 4193 0 4273 4369
subst 4359 4360 4215 4365 4370
subst 4359 4215 0 4040 4371
refl 4347
law 4373
subst 4358 4346 0 4372 4374
subst 4356 48 0 4357 4375
refl 4353
law 4377
subst 4355 4347 0 4376 4378
+ 1 4340
= 4341 4380
= 4338 1
* 1271 0
mul0 1271
law 4384
= 4338 4233
= 4337 1
+ 0 1271
spec 3 1271 483
+ 0 219
+ 0 218
= 4391 2
spec 2359 1 2360
refl 4390
law 4394
subst 4392 219 1271 4393 4395
+ 1 218
= 4337 4397
refl 4344
law 4399
subst 4398 4209 0 4244 4400
subst 4387 4390 4388 4396 4401
subst 4387 4388 1271 4389 4402
refl 4345
law 4404
subst 4386 4344 1271 4403 4405
subst 4382 4383 0 4385 4406
refl 4348
law 4408
subst 4381 4345 0 4407 4409
subst 4352 4353 4215 4379 4410
subst 4352 4215 0 4040 4411
refl 4349
law 4413
subst 4351 4348 0 4412 4414
+ 1 4341
= 4342 4416
+ 4300 4348
refl 4418
law 4419
subst 4417 4300 0 4316 4420
subst 4343 4349 4215 4415 4421
subst 4343 4215 0 4040 4422
subst 4336 0 5 4038 4423
subst 4187 0 17 4191 4424
subst 4173 0 212 4177 4425
mp 228 483 4426
intro 4427
mp 207 4329 4428
intro 4429
dne 4430
intro 4431
mp 208 4432 4060
intro 4433
mp 4163 483 483
mp 4054 4434 4435
mp 228 483 4436
intro 4437
+ 1280 1348
+ 4439 4185
= 4440 0
= 1 119
refl 104
law 4443
subst 4442 104 0 483 4444
+ 4299 4298
+ 4446 4199
= 4447 0
+ 4446 4212
= 4449 1
= 4449 4296
* 17 0
+ 4452 4179
= 4446 1
+ 0 4179
+ 0 4298
= 4456 2
spec 49 17 483
refl 4455
law 4459
subst 4457 4179 0 4458 4460
+ 1 4298
= 4446 4462
mul0 17
law 4464
refl 4453
law 4466
subst 4463 4452 0 4465 4467
subst 4454 4455 4215 4461 4468
subst 4454 4215 0 4040 4469
+ 4453 4220
refl 4471
law 4472
subst 4451 4453 0 4470 4473
subst 4450 4221 4215 4295 4474
subst 4450 4215 0 4040 4475
subst 4448 0 1 4205 4476
subst 4441 0 104 4445 4477
subst 4173 0 212 4177 4478
intro 4479
mp 167 4480 3883
mp 228 483 4481
intro 4482
+ 4446 4334
= 4484 0
+ 4446 4341
= 4486 1
= 4486 4416
+ 4453 4348
refl 4489
law 4490
subst 4488 4453 0 4470 4491
subst 4487 4349 4215 4415 4492
subst 4487 4215 0 4040 4493
subst 4485 0 5 4038 4494
subst 4441 0 104 4445 4495
subst 4173 0 212 4177 4496
mp 228 483 4497
intro 4498
mp 207 4483 4499
intro 4500
dne 4501
intro 4502
mp 208 4503 4060
mp 228 483 4504
intro 4505
mp 4163 4438 4506
intro 4507
dne 4508
intro 4509
imp 2811 86
imp 4511 167
imp 4065 4512
spec 210 104 483
spec 4513 17 4514
mp 215 4515 483
mp 4164 4510 4516
intro 4517
intro 4518
intro 4519
gen 4520
gen 4521
gen 4522
gen 4523
gen 4524
gen 4525
mp 237 4161 4526
intro 4527
= 0 56
= 0 1
imp 4530 86
imp 196 4531
spec 165 0 483
spec 4532 56 4533
= 188 104
imp 4535 86
all 4536
imp 4537 86
= 188 140
imp 4539 86
all 4540
imp 4541 86
imp 196 4542
imp 4538 4543
spec 203 5 483
spec 4544 1 4545
= 0 5
imp 4547 86
= 2 17
imp 4549 86
all 4550
imp 4551 86
imp 4531 196
imp 94 4553
spec 178 0 483
spec 4554 5 4555
spec 94 5 483
mp 4552 4556 4557
refl 0
law 4559
subst 167 0 5 483 4560
mp 206 483 4561
intro 4562
mp 4548 4558 4563
mp 192 4546 4564
spec 4554 1 4555
mp 94 4566 4156
subst 167 0 1 483 4560
mp 167 483 4568
intro 4569
mp 4531 4567 4570
mp 196 4565 4571
mp 200 4534 4572
= 1 66
refl 56
law 4575
subst 4574 56 0 483 4576
mp 4529 4573 4577
intro 4578
dne 4579
mp 167 483 4580
intro 4581
mp 206 483 483
intro 4583
dne 4584
mp 167 483 4585
intro 4586
mp 207 4582 4587
intro 4588
dne 4589
intro 4590
intro 4591
gen 4592
gen 4593
mp 211 4528 4594
intro 4595
* 51 51
+ 4597 1
= 4598 66
imp 4599 86
all 4600
imp 4601 86
= 188 4597
imp 4603 86
all 4604
imp 4605 86
= 4598 5
imp 4607 86
all 4608
imp 4609 86
imp 4610 196
imp 4606 4611
imp 100 196
imp 192 4613
all 4614
spec 117 51 483
spec 4615 4597 4616
spec 4612 56 4617
= 51 4597
= 51 1
imp 4620 196
spec 102 51 483
spec 4621 4597 4622
= 1 4597
spec 53 51 483
refl 4597
law 4626
subst 4624 4597 51 4625 4627
mp 4619 4623 4628
mp 4606 4618 4629
= 4598 140
imp 4631 86
all 4632
imp 4633 86
imp 196 4634
imp 4538 4635
= 188 119
imp 4637 86
all 4638
imp 4639 86
* 51 17
+ 4641 1
= 4642 222
imp 4643 86
all 4644
imp 4645 86
imp 100 4646
imp 4640 4647
all 4648
= 4642 140
imp 4650 86
all 4651
imp 4652 86
imp 100 4653
imp 4538 4654
all 4655
all 4656
spec 149 51 483
spec 4657 5 4658
spec 4649 51 4659
spec 4636 1 4660
mp 192 4661 483
mp 196 4662 483
mp 4602 4630 4663
intro 4664
intro 4665
gen 4666
gen 4667
mp 204 4596 4668
intro 4669
= 158 17
imp 4671 86
all 4672
imp 4673 86
spec 155 5 483
s 104
+ 4676 1
= 4677 17
imp 4678 86
all 4679
imp 4680 86
= 4677 5
imp 4682 86
all 4683
imp 4684 86
imp 100 4685
imp 4681 4686
s 119
+ 4688 1
= 4689 17
imp 4690 86
all 4691
imp 4692 86
= 4689 5
imp 4694 86
all 4695
imp 4696 86
imp 100 4697
imp 4693 4698
all 4699
spec 117 6 483
spec 4700 1 4701
spec 4687 5 4702
= 17 1
imp 4704 86
imp 4705 4685
imp 113 4706
spec 178 5 483
spec 4707 1 4708
mp 100 4709 483
mp 163 4710 483
mp 162 4703 4711
mp 183 4712 483
mp 4674 4675 4713
intro 4714
dne 4715
intro 4716
intro 4717
gen 4718
gen 4719
mp 187 4670 4720
intro 4721
spec 174 1 483
mp 168 4723 483
= 4689 104
imp 4725 86
all 4726
imp 4727 86
spec 4726 1 483
+ 4688 5
= 4730 1
= 1 125
refl 127
law 4733
subst 4732 127 17 483 4734
subst 4188 17 127 4735 4190
= 4730 120
subst 4035 5 169 483 4037
+ 51 2652
+ 104 169
+ 119 6
= 1 4741
= 4741 1
+ 104 188
+ 51 5
+ 119 4745
= 4746 1
+ 51 105
+ 51 456
= 4749 188
refl 4748
law 4751
subst 4750 105 2652 2745 4752
+ 119 188
+ 51 120
= 4754 4755
spec 2602 51 2603
spec 4756 1 4757
subst 4747 4748 4739 4753 4758
= 4741 120
= 6 1
spec 15 1 483
spec 14 51 4762
= 1 2216
= 2216 1
s 2290
s 466
= 4767 169
add0 1
law 4769
refl 4766
law 4771
subst 4768 2290 1 4770 4772
addS 1 0
law 4774
subst 4765 4766 169 4773 4775
refl 467
law 4777
subst 4764 467 169 4776 4778
subst 4761 467 188 4763 4779
refl 4740
law 4781
subst 4760 169 188 4780 4782
subst 4743 4744 4739 4759 4783
subst 4742 4740 4739 4784 4782
+ 51 104
+ 4786 1
+ 51 119
+ 4788 5
= 4789 1
+ 4788 1
= 4791 4755
+ 4745 1
+ 51 8
= 4793 4794
all 4795
spec 23 51 483
spec 4796 104 4797
spec 4792 1 4798
subst 4790 4748 4739 4753 4799
= 4730 13
= 4688 1
+ 104 51
spec 2564 51 2565
= 1 426
= 426 1
+ 104 0
s 4807
+ 119 0
s 4809
= 4810 169
add0 104
law 4812
refl 4808
law 4814
subst 4811 4807 104 4813 4815
addS 104 0
law 4817
subst 4806 4808 4676 4816 4818
refl 4803
law 4820
subst 4805 4803 4676 4819 4821
subst 4802 4803 4786 4804 4822
refl 4677
law 4824
subst 4801 4676 4786 4823 4825
subst 4731 4787 4739 4800 4826
subst 4731 4739 4740 4785 4827
subst 4737 169 5 4738 4828
subst 4731 127 17 4736 4829
mp 4678 4729 4830
intro 4831
mp 4728 483 4832
intro 4833
gen 4834
mp 172 4724 4835
intro 4836
dne 4837
mp 4681 483 4838
intro 4839
= 104 1
= 104 105
= 1 4807
+ 17 0
add0 17
law 4845
refl 4844
law 4847
subst 4843 4844 17 4846 4848
subst 4842 0 1 4205 4849
subst 4841 25 5 483 4850
mp 37 483 4851
intro 4852
dne 4853
mp 4681 483 4854
intro 4855
mp 168 4840 4856
intro 4857
dne 4858
mp 4681 483 4859
intro 4860
gen 4861
mp 99 483 4862
intro 4863
dne 4864
intro 4865
intro 4866
gen 4867
gen 4868
mp 179 4722 4869
intro 4870
= 169 0
imp 4872 86
= 6 169
imp 4874 86
all 4875
imp 4876 86
imp 4873 4877
imp 174 4878
all 4879
= 0 0
imp 4881 86
= 0 169
imp 4883 86
all 4884
imp 4885 86
imp 4882 4886
ind 174
mp 4881 483 4560
intro 4889
dne 4890
intro 4891
mp 4887 4888 4892
= 169 169
spec 4875 1 483
refl 169
law 4896
mp 4894 4895 4897
intro 4898
intro 4899
intro 4900
gen 4901
mp 4880 4893 4902
mp 175 4871 4903
intro 4904
mp 162 4703 483
spec 101 5 3935
subst 4035 5 1 483 4037
mp 4202 4907 4908
mp 183 4906 4909
mp 4674 4675 4910
intro 4911
intro 4912
gen 4913
gen 4914
mp 166 4905 4915
intro 4916
nz 1
law 4918
+ 5 169
= 4920 466
+ 1 6
= 4922 2290
= 6 0
imp 4923 4924
+ 1 157
= 4926 13
= 157 5
imp 4927 4928
all 4929
spec 46 169 483
spec 4930 0 4931
spec 4925 5 4932
+ 17 6
= 4934 1
+ 157 5
= 4936 1
= 1 4844
add0 5
law 4939
refl 466
law 4941
subst 4938 466 5 4940 4942
subst 4937 5 466 4943 483
+ 51 13
= 1 4936
+ 51 17
+ 4947 5
= 4948 1
+ 51 18
= 4950 188
= 25 42
spec 15 5 483
spec 4952 1 4953
refl 4794
law 4955
subst 4951 8 13 4954 4956
+ 4947 1
+ 51 25
= 4958 4959
spec 4796 5 4797
spec 4960 1 4961
subst 4949 4794 4945 4957 4962
= 4936 13
= 157 1
spec 4952 51 4953
+ 17 51
= 1 4967
= 4967 1
s 4844
= 4970 169
refl 4767
law 4972
subst 4971 466 5 4940 4973
addS 5 0
law 4975
subst 4969 4767 6 4974 4976
refl 2216
law 4978
subst 4968 2216 6 4977 4979
subst 4965 2216 4745 4966 4980
refl 7
law 4982
subst 4964 6 4745 4981 4983
subst 4937 4793 4945 4963 4984
subst 4946 7 4945 4985 4983
+ 5 188
+ 17 4745
= 4988 1
+ 17 188
= 4990 4959
all 2694
spec 34 5 483
spec 4992 51 4993
spec 4991 1 4994
subst 4989 4794 4945 4957 4995
= 4934 25
refl 4920
law 4998
subst 4997 169 188 4780 4999
subst 4935 4987 4945 4996 5000
subst 4935 4945 7 4986 5001
subst 4935 7 466 4944 5002
mp 4921 4933 5003
mp 4872 4919 5004
mp 86 483 5005
intro 5006
gen 5007
mp 153 483 5008
intro 5009
dne 5010
intro 5011
gen 5012
mp 156 4917 5013
intro 5014
+ 351 1
= 5016 138
imp 5017 86
all 5018
imp 5019 86
+ 2280 1
= 5021 351
imp 5022 86
all 5023
imp 5024 86
* 5 104
+ 5026 219
+ 351 5027
= 5028 138
spec 5023 5027 483
+ 347 61
+ 2280 5031
= 5032 1348
+ 246 17
= 1 5034
refl 2640
law 5036
subst 5035 2640 119 483 5037
subst 2817 119 2640 5038 2819
* 5034 5
+ 347 5040
+ 2280 5041
* 5034 1
= 5042 5043
subst 2669 105 17 483 2671
subst 4188 17 105 5045 4190
= 5042 1
+ 5026 346
+ 2358 5048
+ 61 5049
* 2640 105
* 5034 456
= 1 5052
= 5052 1
+ 5 212
* 5055 2652
+ 17 246
* 5057 2512
= 5058 1
+ 61 5026
+ 2358 346
+ 5060 5061
* 5 17
+ 5063 347
* 5 246
+ 5065 2272
+ 5064 5066
= 5067 1
+ 5026 5061
+ 61 5069
+ 347 5066
+ 5063 5071
+ 5063 1
= 5072 5073
+ 5065 1
+ 347 5075
+ 347 1
+ 5065 5077
= 5076 5078
+ 346 8
+ 5 2301
= 5080 5081
all 5082
spec 34 5026 483
spec 5083 2358 5084
spec 5079 346 5085
refl 5070
law 5087
subst 5074 5069 5049 5086 5088
+ 5064 1
+ 5063 5077
= 5090 5091
+ 216 5
+ 5093 1
+ 216 8
= 5094 5095
all 5096
spec 23 61 483
spec 5097 5026 5098
spec 5092 5061 5099
subst 5068 5070 5050 5089 5100
* 5 2652
* 212 2652
+ 5102 5103
* 17 2512
* 246 2512
+ 5105 5106
= 5107 1
+ 5060 5103
+ 5064 5106
= 5110 5090
= 5106 1
+ 223 351
* 246 5
+ 5114 2280
= 5115 1
+ 2358 351
+ 5065 2280
= 5118 5075
refl 5117
law 5120
subst 5119 351 346 2352 5121
= 5115 2356
spec 1749 1 1750
refl 5113
law 5125
subst 5123 223 2358 5124 5126
subst 5116 5117 5061 5122 5127
* 246 8
+ 5114 1747
= 5129 5130
* 244 8
* 244 5
+ 5133 1318
= 5132 5134
all 5135
spec 71 212 483
spec 5136 1 5137
spec 5131 104 5138
subst 5112 5113 5061 5128 5139
refl 5109
law 5141
subst 5111 5103 5061 5140 5142
+ 1 5106
= 5107 5144
= 5105 1
+ 56 5026
+ 66 347
+ 1 347
= 5148 5149
= 67 4166
spec 63 5 483
spec 5151 1 5152
refl 5147
law 5154
subst 5150 56 61 5153 5155
* 104 8
+ 140 1280
= 5157 5158
all 5159
spec 71 5 483
spec 5160 1 5161
spec 69 104 5162
subst 5146 5147 5060 5156 5163
refl 5104
law 5165
subst 5145 5102 5060 5164 5166
subst 5108 5109 5062 5143 5167
* 5057 1
+ 67 1747
= 5169 5170
* 127 1
+ 1280 56
= 5172 5173
all 5174
spec 77 5 483
spec 5175 212 5176
spec 5171 2652 5177
subst 5059 5104 5062 5168 5178
subst 5059 5062 5050 5101 5179
* 5055 105
* 5057 456
= 5182 5169
refl 5181
law 5184
subst 5183 105 2652 2745 5185
* 1 456
= 5052 5187
spec 2713 5 2714
refl 5051
law 5190
subst 5188 2640 5055 5189 5191
subst 5054 5181 5056 5186 5192
subst 5054 5056 5050 5180 5193
subst 5053 5051 5050 5194 5191
+ 2358 5026
+ 61 5196
+ 346 5197
+ 5065 347
+ 5063 5199
+ 2272 5200
= 5201 1
+ 346 5196
+ 61 5203
+ 2272 5199
+ 5063 5205
= 5206 5073
= 5205 1
+ 346 5026
+ 2358 5209
+ 2272 347
+ 5065 5211
= 5212 5075
spec 2312 5026 2313
refl 5210
law 5215
subst 5213 5209 5048 5214 5216
+ 2272 5075
+ 5065 2310
= 5218 5219
spec 2326 2358 2327
spec 5220 5026 5221
subst 5208 5210 5049 5217 5222
refl 5204
law 5224
subst 5207 5203 5049 5223 5225
+ 2272 5073
+ 5063 2310
= 5227 5228
spec 2326 61 2327
spec 5229 5196 5230
subst 5202 5204 5050 5226 5231
* 2640 1
+ 5026 5233
+ 346 5234
+ 2272 5041
= 5236 2310
= 5041 1
+ 61 2358
+ 5026 5239
+ 5063 5065
+ 347 5241
= 5242 1
+ 5026 2358
+ 61 5244
+ 347 5065
+ 5063 5246
= 5247 5073
= 5077 5149
spec 15 5026 483
spec 5249 2358 5250
refl 5245
law 5252
subst 5248 5244 5196 5251 5253
+ 347 5073
= 5255 5091
spec 5083 61 5084
spec 5256 2358 5257
subst 5243 5245 5197 5254 5258
= 5041 5077
= 5040 1
* 5055 1
* 5057 5
= 5263 1
+ 56 223
+ 66 5114
= 5266 1
+ 61 223
+ 5063 5114
= 5269 5073
refl 5268
law 5271
subst 5270 223 2358 5124 5272
+ 1 5114
= 5266 5274
refl 5265
law 5276
subst 5275 56 61 5153 5277
subst 5267 5268 5239 5273 5278
spec 5171 1 5177
subst 5264 5265 5239 5279 5280
= 5040 61
refl 5233
law 5283
subst 5282 2640 5055 5189 5284
subst 5261 5262 5239 5281 5285
refl 5234
law 5287
subst 5260 5233 5239 5286 5288
subst 5238 5240 5197 5259 5289
refl 5235
law 5291
subst 5237 5234 5197 5290 5292
+ 1 5041
= 5042 5294
+ 351 5234
refl 5296
law 5297
subst 5295 351 346 2352 5298
subst 5047 5235 5198 5293 5299
subst 5047 5198 5050 5232 5300
subst 5047 5050 5051 5195 5301
subst 5044 105 17 5046 5302
subst 5033 2640 119 5039 5303
mp 5029 5030 5304
intro 5305
mp 5025 483 5306
intro 5307
gen 5308
mp 108 483 5309
intro 5310
dne 5311
mp 5020 483 5312
intro 5313
gen 5314
mp 123 483 5315
intro 5316
dne 5317
intro 5318
intro 5319
gen 5320
gen 5321
gen 5322
gen 5323
mp 150 5015 5324
intro 5325
+ 2622 1
= 5327 125
imp 5328 86
all 5329
imp 5330 86
+ 2709 1
= 5332 2622
imp 5333 86
all 5334
imp 5335 86
+ 2622 8
= 5337 125
spec 5334 8 483
+ 2709 18
= 5340 2652
+ 5034 1
= 5340 5342
= 5340 1
+ 5 2587
+ 1 5345
+ 2640 105
+ 5034 456
= 1 5348
= 5348 1
+ 5055 2652
+ 5057 2512
= 5352 1
+ 5 2691
spec 4992 1 4993
spec 32 2587 5355
+ 5 2702
+ 17 2704
= 5358 25
refl 5357
law 5360
subst 5359 2702 2691 2727 5361
+ 5057 1
+ 17 2538
= 5363 5364
spec 2555 212 2556
spec 5365 2652 5366
subst 5353 5357 5354 5362 5367
subst 5353 5354 5346 5356 5368
+ 5055 105
+ 5057 456
= 5371 5363
refl 5370
law 5373
subst 5372 105 2652 2745 5374
= 5348 2675
refl 5347
law 5377
subst 5376 2640 5055 5189 5378
subst 5350 5370 5351 5375 5379
subst 5350 5351 5346 5369 5380
subst 5349 5347 5346 5381 5378
+ 2587 13
+ 119 246
+ 5384 2579
= 5385 1
+ 1 5055
+ 104 5387
+ 5 5057
+ 119 5389
= 5390 1
+ 104 5055
+ 1 5392
+ 119 5057
+ 5 5394
= 5395 8
spec 2611 212 2612
refl 5393
law 5398
subst 5396 5392 5345 5397 5399
spec 2602 1 2603
spec 2697 5055 5401
subst 5391 5393 5346 5400 5402
+ 212 13
+ 104 5404
+ 246 2579
+ 119 5406
= 5407 120
= 5406 1
+ 1 2640
+ 5 5034
= 5411 8
refl 5410
law 5413
subst 5412 2640 5055 5189 5414
spec 2540 5 2725
subst 5409 5410 5387 5415 5416
refl 5405
law 5418
subst 5408 5404 5387 5417 5419
+ 5384 1
+ 119 2538
= 5421 5422
spec 2643 212 2644
spec 5423 13 5424
subst 5386 5405 5388 5420 5425
subst 5386 5388 5346 5403 5426
+ 2587 8
+ 5384 18
= 5429 5421
refl 5428
law 5431
subst 5430 8 13 4954 5432
+ 1 18
= 5340 5434
refl 5337
law 5436
subst 5435 2622 2587 2715 5437
subst 5344 5428 5383 5433 5438
subst 5344 5383 5346 5427 5439
subst 5344 5346 5347 5382 5440
subst 5343 105 17 5046 5441
subst 5341 2640 119 5039 5442
mp 5338 5339 5443
intro 5444
mp 5336 483 5445
intro 5446
gen 5447
mp 108 483 5448
intro 5449
dne 5450
mp 5331 483 5451
intro 5452
gen 5453
mp 123 483 5454
intro 5455
dne 5456
intro 5457
intro 5458
gen 5459
gen 5460
gen 5461
gen 5462
mp 137 5326 5463
intro 5464
= 120 17
imp 5466 86
all 5467
imp 5468 86
= 455 104
imp 5470 86
all 5471
imp 5472 86
= 2695 17
spec 5471 8 483
+ 212 18
= 5476 1
= 5476 13
= 1 451
refl 456
law 5480
subst 5479 456 104 483 5481
subst 4442 104 456 5482 4444
+ 1 2512
+ 451 5
= 1 5485
= 5485 1
+ 2512 1
+ 2515 5
= 5489 1
+ 5 2563
spec 32 119 5355
+ 17 2640
= 5493 25
spec 2528 1 2529
refl 2696
law 5496
subst 5494 120 2563 5495 5497
spec 2551 1 2557
subst 5490 2696 5491 5498 5499
subst 5490 5491 5484 5492 5500
= 5485 13
refl 2734
law 5503
subst 5502 456 2512 2572 5504
subst 5487 5488 5484 5501 5505
subst 5486 2734 5484 5506 5504
+ 119 13
+ 212 2579
= 5509 1
+ 5 451
= 5511 8
refl 2675
law 5513
subst 5512 456 2512 2572 5514
spec 2541 1 2542
spec 2601 5 5516
subst 5510 2675 5484 5515 5517
= 5476 455
refl 2695
law 5520
subst 5519 8 13 4954 5521
subst 5477 5508 5484 5518 5522
subst 5477 5484 2734 5507 5523
subst 5478 456 104 5483 5524
subst 5477 105 17 5046 5525
mp 5474 5475 5526
intro 5527
mp 5473 483 5528
intro 5529
gen 5530
mp 108 483 5531
intro 5532
dne 5533
mp 5469 483 5534
intro 5535
gen 5536
mp 108 483 5537
intro 5538
dne 5539
intro 5540
intro 5541
gen 5542
gen 5543
gen 5544
mp 118 5465 5545
intro 5546
= 466 1
spec 98 0 483
= 4844 1
subst 5550 5 1 483 4940
mp 5548 5549 5551
intro 5552
intro 5553
gen 5554
gen 5555
mp 103 5547 5556
intro 5557
spec 92 1 483
mp 3 5559 3938
intro 5560
gen 5561
mp 95 5558 5562
intro 5563
= 2290 1
spec 87 0 483
mp 5565 5566 4770
intro 5567
gen 5568
mp 90 5564 5569
intro 5570
* 66 169
* 5 169
* 17 5573
= 5572 5574
imp 81 5575
all 5576
* 56 0
* 5 4233
= 5578 5579
ind 81
* 66 0
= 5582 1
* 5 0
= 4452 67
= 1 5584
mul0 1
law 5587
refl 4233
law 5589
subst 5586 4233 0 5588 5590
refl 5584
law 5592
subst 5585 0 4233 5591 5593
= 1 4452
mul0 5
law 5596
subst 5595 5584 0 5597 5593
subst 4530 5584 5579 5594 5598
mul0 56
law 5600
subst 5583 0 5579 5599 5601
mp 5580 5581 5602
* 214 6
= 5604 1
+ 79 66
* 214 5
+ 5607 214
= 5608 1
+ 80 66
* 104 66
+ 5611 214
= 5612 1
+ 56 5
* 17 5614
+ 66 17
* 104 5616
= 5617 1280
* 17 6
= 1 5619
mulS 5 1
law 5621
refl 5573
law 5623
subst 5620 5573 5614 5622 5624
refl 5615
law 5626
subst 5618 5614 5573 5625 5627
= 1 5617
+ 66 1
* 104 5630
+ 5611 1280
= 5631 5632
* 119 8
+ 222 219
= 5634 5635
all 5636
spec 71 17 483
spec 5637 56 5638
spec 5633 5 5639
subst 5629 5615 5610 5640 5627
subst 5613 5615 5574 5628 5641
+ 1 214
= 5608 5643
refl 5606
law 5645
subst 5644 79 80 483 5646
subst 5609 5610 5574 5642 5647
mulS 66 1
law 5649
subst 5605 5606 5574 5648 5650
intro 5651
gen 5652
mp 5577 5603 5653
gen 5654
gen 5655
mp 84 5571 5656
intro 5657
* 2475 5
= 5659 1
* 1 18
* 5 2475
= 5662 1
+ 4166 61
+ 5026 5063
= 5665 1
+ 67 61
+ 140 5063
+ 140 1
= 5668 5669
spec 63 1 483
spec 62 5 5671
refl 5667
law 5673
subst 5670 61 56 5672 5674
+ 1 5063
= 5665 5676
spec 62 17 5671
refl 5664
law 5679
subst 5677 4166 67 5678 5680
subst 5666 5667 74 5675 5681
* 5 105
+ 5026 56
= 5683 5684
spec 71 1 483
spec 70 17 5686
spec 5685 5 5687
subst 5663 5664 74 5682 5688
* 2475 1
* 1 2475
= 5690 5691
spec 63 18 483
spec 5692 1 5693
subst 5660 5661 74 5689 5694
gen 5695
gen 5696
gen 5697
mp 78 5658 5698
intro 5699
* 17 4920
* 17 169
+ 66 5702
= 5701 5703
imp 69 5704
all 5705
* 5 2290
+ 56 5584
= 5707 5708
ind 69
* 17 466
= 5711 1
= 66 1
+ 56 0
+ 66 0
= 5715 5630
refl 5714
law 5717
subst 5716 0 5584 5598 5718
= 1 5715
add0 56
law 5721
subst 5720 5714 56 5722 5718
subst 5713 5714 5708 5719 5723
= 5711 67
refl 5707
law 5726
subst 5725 2290 1 4770 5727
subst 5712 56 5708 5724 5728
mp 5709 5710 5729
* 104 4934
= 5731 1
* 17 9
s 18
* 104 5734
= 5735 1
+ 65 17
* 104 18
+ 5738 104
= 5739 1
+ 68 17
+ 214 140
+ 5742 104
= 5743 1
+ 67 17
+ 66 5745
+ 140 104
+ 214 5747
+ 214 1
= 5748 5749
* 104 6
= 1 5751
mulS 17 1
law 5753
refl 5702
law 5755
subst 5752 5702 5745 5754 5756
refl 5746
law 5758
subst 5750 5745 5702 5757 5759
+ 5742 1
+ 214 5669
= 5761 5762
+ 344 5
+ 5764 1
+ 344 8
= 5765 5766
all 5767
spec 23 66 483
spec 5768 67 5769
spec 5763 17 5770
subst 5744 5746 5703 5760 5771
= 5739 2652
refl 5737
law 5774
subst 5773 65 68 483 5775
subst 5740 5741 5703 5772 5776
mulS 17 8
law 5778
subst 5736 5737 5703 5777 5779
= 5731 1280
addS 5 1
law 5782
refl 5701
law 5784
subst 5781 4920 9 5783 5785
subst 5732 5733 5703 5780 5786
intro 5787
gen 5788
mp 5706 5730 5789
gen 5790
gen 5791
mp 72 5700 5792
intro 5793
* 169 5
= 5573 5795
imp 62 5796
all 5797
= 4233 48
ind 62
= 5584 1
= 1 4182
refl 48
law 5803
subst 5802 48 0 4357 5804
subst 5801 0 48 5805 5588
mp 5799 5800 5806
= 5619 1
= 5616 1
+ 61 5
* 6 17
= 1 5811
spec 59 1 483
spec 58 5 5813
refl 5795
law 5815
subst 5812 5795 5810 5814 5816
= 5616 42
refl 5614
law 5819
subst 5818 56 61 483 5820
subst 5809 5810 5795 5817 5821
subst 5808 5614 5795 5822 5622
intro 5823
gen 5824
mp 5798 5807 5825
gen 5826
mp 64 5794 5827
intro 5828
* 6 169
+ 5573 169
= 5830 5831
imp 58 5832
all 5833
* 169 0
+ 4233 0
= 5835 5836
ind 58
* 6 0
= 5839 1
+ 5584 0
= 1 5841
add0 4233
law 5843
refl 5836
law 5845
subst 5842 5836 4233 5844 5846
subst 4530 4233 5836 5847 5591
mul0 169
law 5849
subst 5840 0 5836 5848 5850
mp 5837 5838 5851
* 157 6
= 5853 1
+ 55 6
* 157 5
+ 5856 157
= 5857 1
+ 57 6
+ 66 5
+ 5860 157
= 5861 1
+ 57 5
s 5863
+ 5860 17
s 5865
= 5866 1
+ 5614 1
s 5868
+ 5616 5
s 5870
= 5871 1
+ 5614 169
+ 5616 6
= 5874 4922
refl 5873
law 5876
subst 5875 5614 5573 5625 5877
= 1 5874
addS 5614 1
law 5880
subst 5879 5873 5869 5881 5877
subst 5872 5873 5831 5878 5882
= 5866 169
+ 5860 1
+ 5630 5
= 5885 5886
+ 214 5
+ 5888 1
+ 5749 5
= 5889 5890
all 5891
spec 29 56 483
spec 5892 1 5893
spec 5887 5 5894
refl 5864
law 5896
subst 5884 5863 5868 5895 5897
subst 5867 5869 5831 5883 5898
addS 57 5
law 5900
subst 5862 5864 5831 5899 5901
= 5857 4926
refl 5855
law 5904
subst 5903 55 57 483 5905
subst 5858 5859 5831 5902 5906
mulS 6 1
law 5908
subst 5854 5855 5831 5907 5909
intro 5910
gen 5911
mp 5834 5852 5912
gen 5913
mp 60 5829 5914
intro 5915
* 51 169
= 5917 169
imp 53 5918
all 5919
* 51 0
= 5921 0
ind 53
mul0 51
law 5924
mp 5922 5923 5925
* 51 6
= 5927 1
+ 52 51
* 51 5
+ 5930 51
= 5931 1
+ 52 0
s 5933
+ 5930 0
s 5935
= 5936 1
s 52
s 5930
= 5939 169
refl 5938
law 5941
subst 5940 52 1 483 5942
= 5936 169
add0 52
law 5945
refl 5934
law 5947
subst 5944 5933 52 5946 5948
subst 5937 5938 169 5943 5949
addS 52 0
law 5951
subst 5932 5934 169 5950 5952
mulS 51 1
law 5954
subst 5928 5929 169 5953 5955
intro 5956
gen 5957
mp 5920 5926 5958
mp 54 5916 5959
intro 5960
* 0 169
= 5962 0
imp 49 5963
all 5964
= 4209 0
ind 49
mp 5966 5967 4244
* 0 6
= 5969 1
+ 48 0
+ 4182 0
= 5972 1
add0 48
law 5974
subst 5973 48 0 483 5975
mulS 0 1
law 5977
subst 5970 5971 0 5976 5978
intro 5979
gen 5980
mp 5965 5968 5981
mp 50 5961 5982
intro 5983
= 105 25
= 104 17
imp 5985 5986
= 120 8
= 119 5
imp 5988 5989
all 5990
spec 40 17 483
spec 5991 5 5992
spec 5987 1 5993
= 127 1
+ 5 104
= 5996 1
spec 14 5 4762
subst 5997 13 8 5998 483
spec 2653 1 2654
subst 5995 42 8 5999 6000
mp 36 5994 6001
intro 6002
gen 6003
gen 6004
gen 6005
mp 47 5984 6006
intro 6007
+ 17 169
= 6009 4920
imp 6010 37
imp 38 6011
all 6012
= 466 2290
imp 6014 96
ind 38
subst 5550 2290 1 4770 483
subst 4704 466 1 6017 4943
intro 6018
mp 6015 6016 6019
s 25
= 6021 9
inj 25 8
law 6023
s 127
= 6025 1
+ 104 6
= 6027 1
subst 6028 4920 9 5783 483
= 1 6027
addS 17 1
law 6031
refl 6009
law 6033
subst 6030 6009 6021 6032 6034
subst 6026 6009 9 6029 6035
mp 6022 6024 6036
mp 36 483 6037
intro 6038
intro 6039
gen 6040
mp 6013 6020 6041
gen 6042
gen 6043
mp 41 6008 6044
intro 6045
+ 104 18
= 6047 1
+ 2475 5
= 6049 1
+ 2579 1
+ 2513 1
+ 17 105
= 6052 6053
spec 2555 17 2556
spec 6054 1 6055
= 6049 13
refl 19
law 6058
subst 6057 18 2579 2655 6059
subst 6050 6051 31 6056 6060
= 1 6049
+ 2475 1
+ 104 25
= 6063 6064
spec 2736 5 2737
spec 6065 1 6066
subst 6062 19 20 6067 6059
subst 6048 19 31 6061 6068
gen 6069
gen 6070
gen 6071
mp 35 6046 6072
intro 6073
+ 17 13
+ 127 17
= 1 6076
spec 2736 1 2737
spec 2554 5 6078
refl 26
law 6080
subst 6077 26 6075 6079 6081
= 6047 105
refl 20
law 6084
subst 6083 8 13 4954 6085
subst 6048 6075 26 6082 6086
subst 6050 20 26 6087 6067
gen 6088
gen 6089
gen 6090
mp 30 6074 6091
intro 6092
+ 18 169
+ 17 4920
= 6094 6095
imp 21 6096
all 6097
+ 8 0
+ 5 2290
= 6099 6100
ind 21
+ 18 0
= 6103 1
= 18 25
= 1 466
refl 2290
law 6107
subst 6106 2290 1 4770 6108
refl 8
law 6110
subst 6105 1 2290 6109 6111
add0 8
law 6113
subst 6104 8 6100 6112 6114
mp 6101 6102 6115
+ 2475 6
= 6117 1
s 19
s 6049
= 6120 1
s 20
s 6047
= 6123 1
+ 17 9
+ 104 5734
= 6126 105
= 1 4934
subst 6128 4920 9 5783 4999
refl 6125
law 6130
subst 6127 9 4920 6129 6131
= 1 6126
addS 17 8
law 6134
subst 6133 6125 6122 6135 6131
subst 6124 6125 6095 6132 6136
= 6120 169
refl 6119
law 6139
subst 6138 19 20 483 6140
subst 6121 6122 6095 6137 6141
addS 18 1
law 6143
subst 6118 6119 6095 6142 6144
intro 6145
gen 6146
mp 6098 6116 6147
gen 6148
gen 6149
mp 24 6093 6150
intro 6151
+ 169 5
= 4920 6153
imp 14 6154
all 6155
= 2290 2
ind 14
subst 5548 1 2 3941 4770
mp 6157 6158 6159
= 5734 1
s 13
+ 6 17
= 1 6163
spec 11 1 483
spec 10 5 6165
refl 6153
law 6167
subst 6164 6153 6162 6166 6168
= 5734 169
refl 9
law 6171
subst 6170 8 13 483 6172
subst 6161 6162 6153 6169 6173
subst 4935 9 6153 6174 5783
intro 6175
gen 6176
mp 6156 6160 6177
gen 6178
mp 16 6152 6179
intro 6180
+ 6 169
s 4920
= 6182 6183
imp 10 6184
all 6185
+ 169 0
= 6187 4766
ind 10
+ 6 0
= 6190 1
subst 4874 1 2290 6109 4897
add0 169
law 6193
subst 6191 169 4766 6192 6194
mp 6188 6189 6195
+ 157 6
= 6197 1
s 7
s 4936
= 6200 1
s 9
s 5734
= 6203 169
refl 6202
law 6205
subst 6204 9 4920 6129 6206
= 6200 169
refl 6199
law 6209
subst 6208 7 9 483 6210
subst 6201 6202 6183 6207 6211
addS 6 1
law 6213
subst 6198 6199 6183 6212 6214
intro 6215
gen 6216
mp 6186 6196 6217
gen 6218
mp 12 6181 6219
intro 6220
+ 0 169
= 6222 169
imp 3 6223
all 6224
= 4215 0
ind 3
mp 6226 6227 4040
+ 0 6
= 6229 1
s 2
s 3910
= 6232 169
refl 6231
law 6234
subst 6233 2 1 483 6235
addS 0 1
law 6237
subst 6230 6231 169 6236 6238
intro 6239
gen 6240
mp 6225 6228 6241
mp 4 6221 6242"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n2 * n8) + (n3 * n9)) + ((((n0 * n4) + (n1 * n5)) * n10) + (((n1 * n4) + (n0 * n5)) * n11))) + 0) = ((((n3 * n8) + (n2 * n9)) + ((((n1 * n4) + (n0 * n5)) * n10) + (((n0 * n4) + (n1 * n5)) * n11))) + (Nat.succ 0))) → ((((((n2 * n10) + (n3 * n11)) + ((n4 * n8) + (n5 * n9))) + 0) = ((((n3 * n10) + (n2 * n11)) + ((n5 * n8) + (n4 * n9))) + 0)) → ((n6 + n7) = (Nat.succ 0)))))))))) → (((((n6 = (Nat.succ 0)) → (((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) → ((((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0)) → False)) → False)) → (((n7 = (Nat.succ 0)) → (((((((n2 * n3) + (n3 * n2)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + 0) = ((((n3 * n3) + (n2 * n2)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + (Nat.succ 0))) → ((((((n2 * n4) + (n3 * n5)) + ((n4 * n3) + (n5 * n2))) + 0) = ((((n3 * n4) + (n2 * n5)) + ((n5 * n3) + (n4 * n2))) + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((n0 = 0) → (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n2 * n8) + (n3 * n9)) + ((((n0 * n4) + (n1 * n5)) * n10) + (((n1 * n4) + (n0 * n5)) * n11))) + 0) = ((((n3 * n8) + (n2 * n9)) + ((((n1 * n4) + (n0 * n5)) * n10) + (((n0 * n4) + (n1 * n5)) * n11))) + (Nat.succ 0))) → ((((((n2 * n10) + (n3 * n11)) + ((n4 * n8) + (n5 * n9))) + 0) = ((((n3 * n10) + (n2 * n11)) + ((n5 * n8) + (n4 * n9))) + 0)) → ((n6 + 0) = (n7 + (Nat.succ 0))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n6 + 0) = (n7 + (Nat.succ 0))) → (((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) → ((((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0)) → False)) → False))))))))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n2 * n8) + (n3 * n9)) + ((((n0 * n4) + (n1 * n5)) * n10) + (((n1 * n4) + (n0 * n5)) * n11))) + 0) = ((((n3 * n8) + (n2 * n9)) + ((((n1 * n4) + (n0 * n5)) * n10) + (((n0 * n4) + (n1 * n5)) * n11))) + (Nat.succ 0))) → ((((((n2 * n10) + (n3 * n11)) + ((n4 * n8) + (n5 * n9))) + 0) = ((((n3 * n10) + (n2 * n11)) + ((n5 * n8) + (n4 * n9))) + 0)) → ((n6 + n7) = (Nat.succ 0)))))))))) ∧ (((n6 = (Nat.succ 0)) → ((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) ∧ (((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0)))) ∧ ((n7 = (Nat.succ 0)) → ((((((n2 * n3) + (n3 * n2)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + 0) = ((((n3 * n3) + (n2 * n2)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + (Nat.succ 0))) ∧ (((((n2 * n4) + (n3 * n5)) + ((n4 * n3) + (n5 * n2))) + 0) = ((((n3 * n4) + (n2 * n5)) + ((n5 * n3) + (n4 * n2))) + 0))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((n0 = 0) → (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n2 * n8) + (n3 * n9)) + ((((n0 * n4) + (n1 * n5)) * n10) + (((n1 * n4) + (n0 * n5)) * n11))) + 0) = ((((n3 * n8) + (n2 * n9)) + ((((n1 * n4) + (n0 * n5)) * n10) + (((n0 * n4) + (n1 * n5)) * n11))) + (Nat.succ 0))) → ((((((n2 * n10) + (n3 * n11)) + ((n4 * n8) + (n5 * n9))) + 0) = ((((n3 * n10) + (n2 * n11)) + ((n5 * n8) + (n4 * n9))) + 0)) → ((n6 + 0) = (n7 + (Nat.succ 0))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n6 + 0) = (n7 + (Nat.succ 0))) → ((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) ∧ (((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0))))))))))))))))))) :=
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
