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
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 0 9
+ 10 1
+ 3 9
= 11 12
imp 13 5
all 14
imp 15 5
imp 8 16
all 17
all 18
all 19
imp 16 8
all 21
all 22
all 23
s 0
+ 25 1
= 26 3
imp 27 5
all 28
imp 29 5
z
s 31
+ 32 1
= 33 9
imp 34 5
all 35
imp 36 5
* 0 9
s 38
+ 39 1
* 3 9
= 40 41
imp 42 5
all 43
imp 44 5
imp 37 45
imp 30 46
all 47
all 48
all 49
v n6
+ 51 0
+ 52 1
v n5
v n4
+ 54 55
= 53 56
imp 57 5
all 58
imp 59 5
+ 51 3
+ 61 10
+ 62 1
+ 54 9
+ 55 3
+ 64 65
= 63 66
imp 67 5
all 68
imp 69 5
imp 60 70
all 71
all 72
all 73
all 74
all 75
all 76
imp 70 60
all 78
all 79
all 80
all 81
all 82
all 83
+ 54 3
s 85
+ 86 1
+ 55 0
= 87 88
imp 89 5
all 90
imp 91 5
* 54 9
+ 93 41
s 94
+ 95 1
* 55 9
+ 97 38
= 96 98
imp 99 5
all 100
imp 101 5
imp 37 102
imp 92 103
all 104
all 105
all 106
all 107
all 108
= 33 32
imp 110 5
all 111
imp 112 5
* 54 0
* 55 3
+ 114 115
* 116 9
* 55 0
* 54 3
+ 118 119
* 120 1
+ 117 121
* 3 1
+ 38 123
* 54 124
* 0 1
+ 41 126
* 55 127
+ 125 128
= 122 129
all 130
all 131
all 132
all 133
all 134
all 135
* 120 9
* 116 1
+ 137 138
* 55 124
* 54 127
+ 140 141
= 139 142
all 143
all 144
all 145
all 146
all 147
all 148
* 9 0
* 1 3
+ 150 151
= 124 152
all 153
all 154
all 155
all 156
* 1 0
* 9 3
+ 158 159
= 127 160
all 161
all 162
all 163
all 164
* 54 10
+ 3 1
* 55 167
+ 166 168
* 55 1
+ 93 170
+ 116 171
= 169 172
all 173
all 174
all 175
all 176
all 177
all 178
* 55 10
* 54 167
+ 180 181
* 54 1
+ 97 183
+ 120 184
= 182 185
all 186
all 187
all 188
all 189
all 190
all 191
imp 192 5
imp 179 193
imp 194 5
imp 195 5
imp 165 196
imp 197 5
imp 198 5
imp 157 199
imp 200 5
imp 201 5
imp 149 202
imp 203 5
imp 204 5
imp 136 205
imp 206 5
imp 207 5
imp 113 208
imp 209 5
imp 210 5
imp 109 211
imp 212 5
imp 213 5
imp 84 214
imp 215 5
imp 216 5
imp 77 217
imp 218 5
imp 219 5
imp 50 220
imp 221 5
imp 222 5
imp 24 223
imp 224 5
imp 225 5
imp 20 226
imp 227 5"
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
* 0 1
= 42 0
all 43
s 0
* 45 1
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
+ 121 1
= 145 18
imp 146 80
all 147
imp 148 80
imp 149 103
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 80
all 157
imp 158 80
imp 94 159
all 160
all 161
imp 103 149
all 163
all 164
all 165
s 113
+ 167 1
= 168 98
imp 169 80
all 170
imp 171 80
+ 45 1
= 173 17
imp 174 80
all 175
imp 176 80
s 132
+ 178 1
= 179 134
imp 180 80
all 181
imp 182 80
imp 94 183
imp 177 184
imp 172 185
all 186
all 187
all 188
all 189
s 98
+ 191 1
= 192 17
imp 193 80
all 194
imp 195 80
= 173 5
imp 197 80
all 198
imp 199 80
s 134
+ 201 1
= 202 60
imp 203 80
all 204
imp 205 80
imp 200 206
imp 196 207
all 208
all 209
all 210
v n6
+ 212 98
+ 213 1
v n5
+ 215 113
= 214 216
imp 217 80
all 218
imp 219 80
+ 212 17
+ 221 121
+ 222 1
+ 215 5
+ 224 119
= 223 225
imp 226 80
all 227
imp 228 80
imp 220 229
all 230
all 231
all 232
all 233
all 234
all 235
imp 229 220
all 237
all 238
all 239
all 240
all 241
all 242
+ 215 17
s 244
+ 245 1
+ 113 98
= 246 247
imp 248 80
all 249
imp 250 80
* 215 5
+ 252 60
s 253
+ 254 1
* 113 5
+ 256 134
= 255 257
imp 258 80
all 259
imp 260 80
imp 200 261
imp 251 262
all 263
all 264
all 265
all 266
all 267
= 173 6
imp 269 80
all 270
imp 271 80
all 272
= 173 45
imp 274 80
all 275
imp 276 80
* 215 98
+ 278 132
* 279 5
* 113 98
* 215 17
+ 281 282
* 283 1
+ 280 284
+ 134 61
* 215 286
* 98 1
+ 60 288
* 113 289
+ 287 290
= 285 291
all 292
all 293
all 294
all 295
all 296
all 297
* 283 5
* 279 1
+ 299 300
* 113 286
* 215 289
+ 302 303
= 301 304
all 305
all 306
all 307
all 308
all 309
all 310
* 5 98
* 1 17
+ 312 313
= 286 314
all 315
all 316
all 317
all 318
* 1 98
* 5 17
+ 320 321
= 289 322
all 323
all 324
all 325
all 326
* 215 121
* 113 25
+ 328 329
* 113 1
+ 252 331
+ 279 332
= 330 333
all 334
all 335
all 336
all 337
all 338
all 339
* 113 121
* 215 25
+ 341 342
* 215 1
+ 256 344
+ 283 345
= 343 346
all 347
all 348
all 349
all 350
all 351
all 352
imp 353 80
imp 340 354
imp 355 80
imp 356 80
imp 327 357
imp 358 80
imp 359 80
imp 319 360
imp 361 80
imp 362 80
imp 311 363
imp 364 80
imp 365 80
imp 298 366
imp 367 80
imp 368 80
imp 277 369
imp 370 80
imp 371 80
imp 268 372
imp 373 80
imp 374 80
imp 243 375
imp 376 80
imp 377 80
imp 236 378
imp 379 80
imp 380 80
imp 211 381
imp 382 80
imp 383 80
imp 153 384
imp 385 80
hyp
+ 113 5
+ 388 1
= 389 121
imp 390 80
all 391
imp 392 80
imp 118 393
+ 215 1
= 395 17
imp 396 80
all 397
imp 398 80
+ 224 1
= 400 18
imp 401 80
all 402
imp 403 80
imp 399 404
all 405
spec 165 17 387
spec 406 5 407
spec 394 1 408
mp 103 409 387
intro 410
gen 411
gen 412
gen 413
mp 166 387 414
imp 393 118
imp 404 399
all 417
spec 152 17 387
spec 418 5 419
spec 416 1 420
mp 149 421 387
intro 422
gen 423
gen 424
gen 425
mp 153 387 426
s 256
+ 428 1
= 429 134
imp 430 80
all 431
imp 432 80
imp 200 433
imp 172 434
s 215
+ 436 1
= 437 17
imp 438 80
all 439
imp 440 80
s 252
+ 442 1
= 443 60
imp 444 80
all 445
imp 446 80
imp 200 447
imp 441 448
all 449
spec 210 17 387
spec 450 5 451
spec 435 1 452
mp 196 453 387
mp 200 454 387
intro 455
intro 456
gen 457
gen 458
gen 459
mp 211 387 460
v n7
+ 462 113
+ 463 1
+ 212 215
= 464 465
imp 466 80
all 467
imp 468 80
+ 462 98
+ 470 388
+ 471 1
+ 212 5
+ 215 98
+ 473 474
= 472 475
imp 476 80
all 477
imp 478 80
imp 469 479
v n8
+ 481 215
+ 482 1
+ 462 212
= 483 484
imp 485 80
all 486
imp 487 80
+ 481 17
+ 489 224
+ 490 1
+ 462 5
+ 492 221
= 491 493
imp 494 80
all 495
imp 496 80
imp 488 497
all 498
v n9
+ 500 98
+ 501 1
+ 481 462
= 502 503
imp 504 80
all 505
imp 506 80
+ 500 17
+ 508 121
+ 509 1
+ 481 5
+ 462 17
+ 511 512
= 510 513
imp 514 80
all 515
imp 516 80
imp 507 517
all 518
all 519
v n10
+ 521 98
+ 522 1
+ 500 113
= 523 524
imp 525 80
all 526
imp 527 80
+ 521 17
+ 529 121
+ 530 1
+ 500 5
+ 532 119
= 531 533
imp 534 80
all 535
imp 536 80
imp 528 537
all 538
all 539
all 540
v n11
+ 542 98
+ 543 1
= 544 216
imp 545 80
all 546
imp 547 80
+ 542 17
+ 549 121
+ 550 1
= 551 225
imp 552 80
all 553
imp 554 80
imp 548 555
all 556
all 557
all 558
all 559
spec 235 215 387
spec 560 113 561
spec 541 98 562
spec 520 17 563
spec 499 5 564
spec 480 1 565
mp 220 566 387
intro 567
gen 568
gen 569
gen 570
gen 571
gen 572
gen 573
mp 236 387 574
imp 479 469
imp 497 488
all 577
imp 517 507
all 579
all 580
imp 537 528
all 582
all 583
all 584
imp 555 548
all 586
all 587
all 588
all 589
spec 242 215 387
spec 590 113 591
spec 585 98 592
spec 581 17 593
spec 578 5 594
spec 576 1 595
mp 229 596 387
intro 597
gen 598
gen 599
gen 600
gen 601
gen 602
gen 603
mp 243 387 604
s 213
+ 606 1
= 607 216
imp 608 80
all 609
imp 610 80
* 212 5
+ 612 134
s 613
+ 614 1
+ 252 256
= 615 616
imp 617 80
all 618
imp 619 80
imp 200 620
imp 611 621
s 512
+ 623 1
= 624 465
imp 625 80
all 626
imp 627 80
* 462 5
+ 629 60
s 630
+ 631 1
+ 612 252
= 632 633
imp 634 80
all 635
imp 636 80
imp 200 637
imp 628 638
all 639
s 489
+ 641 1
= 642 470
imp 643 80
all 644
imp 645 80
* 481 5
+ 647 60
s 648
+ 649 1
+ 629 134
= 650 651
imp 652 80
all 653
imp 654 80
imp 200 655
imp 646 656
all 657
all 658
s 508
+ 660 1
= 661 247
imp 662 80
all 663
imp 664 80
* 500 5
+ 666 60
s 667
+ 668 1
= 669 257
imp 670 80
all 671
imp 672 80
imp 200 673
imp 665 674
all 675
all 676
all 677
spec 267 113 387
spec 678 98 679
spec 659 17 680
spec 640 5 681
spec 622 1 682
mp 251 683 387
mp 200 684 387
intro 685
intro 686
gen 687
gen 688
gen 689
gen 690
gen 691
mp 268 387 692
mp 277 387 387
* 212 113
+ 695 278
* 696 17
* 215 113
* 212 98
+ 698 699
* 700 1
+ 697 701
+ 132 288
* 212 703
* 98 17
+ 705 331
* 215 706
+ 704 707
= 702 708
* 462 215
+ 710 695
* 711 5
* 212 215
* 462 113
+ 713 714
* 715 1
+ 712 716
* 462 332
* 212 345
+ 718 719
= 717 720
all 721
* 481 212
* 462 17
+ 723 724
* 725 5
* 462 212
* 481 17
+ 727 728
* 729 1
+ 726 730
+ 612 61
* 481 732
* 212 1
+ 60 734
* 462 735
+ 733 736
= 731 737
all 738
all 739
* 500 98
+ 741 728
* 742 5
* 481 98
* 500 17
+ 744 745
* 746 1
+ 743 747
* 500 286
* 481 289
+ 749 750
= 748 751
all 752
all 753
all 754
* 521 98
+ 756 132
* 757 5
* 521 17
+ 281 759
* 760 1
+ 758 761
* 521 286
+ 763 290
= 762 764
all 765
all 766
all 767
all 768
spec 297 215 387
spec 769 113 770
spec 755 98 771
spec 740 17 772
spec 722 5 773
spec 709 1 774
gen 775
gen 776
gen 777
gen 778
gen 779
gen 780
mp 298 387 781
* 700 17
* 696 1
+ 783 784
* 215 703
* 212 706
+ 786 787
= 785 788
* 715 5
* 711 1
+ 790 791
* 212 332
* 462 345
+ 793 794
= 792 795
all 796
* 729 5
* 725 1
+ 798 799
* 462 732
* 481 735
+ 801 802
= 800 803
all 804
all 805
* 746 5
* 742 1
+ 807 808
* 481 286
* 500 289
+ 810 811
= 809 812
all 813
all 814
all 815
* 760 5
* 757 1
+ 817 818
* 521 289
+ 302 820
= 819 821
all 822
all 823
all 824
all 825
spec 310 215 387
spec 826 113 827
spec 816 98 828
spec 806 17 829
spec 797 5 830
spec 789 1 831
gen 832
gen 833
gen 834
gen 835
gen 836
gen 837
mp 311 387 838
* 17 113
+ 840 320
= 703 841
* 5 215
* 1 113
+ 843 844
= 332 845
all 846
* 5 212
+ 848 313
= 732 849
all 850
all 851
spec 318 98 387
spec 852 17 853
spec 847 5 854
spec 842 1 855
gen 856
gen 857
gen 858
gen 859
mp 319 387 860
* 17 98
+ 844 862
= 706 863
* 1 215
* 5 113
+ 865 866
= 345 867
all 868
* 1 212
+ 870 321
= 735 871
all 872
all 873
spec 326 98 387
spec 874 17 875
spec 869 5 876
spec 864 1 877
gen 878
gen 879
gen 880
gen 881
mp 327 387 882
* 212 119
* 215 99
+ 884 885
* 212 17
+ 887 344
+ 696 888
= 886 889
* 462 224
* 212 114
+ 891 892
+ 629 734
+ 711 894
= 893 895
all 896
* 481 473
* 462 25
+ 898 899
* 462 1
+ 647 901
+ 725 902
= 900 903
all 904
all 905
* 500 121
* 481 25
+ 907 908
* 481 1
+ 666 910
+ 742 911
= 909 912
all 913
all 914
all 915
* 521 121
+ 917 329
* 521 5
+ 919 331
+ 757 920
= 918 921
all 922
all 923
all 924
all 925
spec 339 215 387
spec 926 113 927
spec 916 98 928
spec 906 17 929
spec 897 5 930
spec 890 1 931
gen 932
gen 933
gen 934
gen 935
gen 936
gen 937
mp 340 387 938
* 215 119
* 212 99
+ 940 941
+ 282 734
+ 700 943
= 942 944
* 212 224
* 462 114
+ 946 947
+ 612 901
+ 715 949
= 948 950
all 951
* 462 473
+ 953 908
+ 629 910
+ 729 955
= 954 956
all 957
all 958
* 481 121
* 500 25
+ 960 961
* 500 1
+ 647 963
+ 746 964
= 962 965
all 966
all 967
all 968
* 521 25
+ 341 970
* 521 1
+ 256 972
+ 760 973
= 971 974
all 975
all 976
all 977
all 978
spec 352 215 387
spec 979 113 980
spec 969 98 981
spec 959 17 982
spec 952 5 983
spec 945 1 984
gen 985
gen 986
gen 987
gen 988
gen 989
gen 990
mp 353 939 991
intro 992
mp 356 883 993
intro 994
mp 359 861 995
intro 996
mp 362 839 997
intro 998
mp 365 782 999
intro 1000
mp 368 694 1001
intro 1002
mp 371 693 1003
intro 1004
mp 374 605 1005
intro 1006
mp 377 575 1007
intro 1008
mp 380 461 1009
intro 1010
mp 383 427 1011
intro 1012
mp 386 415 1013
intro 1014
intro 1015
* 212 121
+ 940 1017
= 1018 1
* 17 215
* 98 113
+ 1020 1021
+ 866 1022
+ 865 1023
+ 282 612
+ 700 1025
= 1 1026
= 1026 1
+ 1022 867
* 98 212
* 113 215
+ 1030 1031
+ 848 1020
+ 1032 1033
= 1034 1
+ 866 1021
+ 865 1036
+ 1020 1037
+ 1020 1031
+ 848 1039
+ 1030 1040
= 1041 1
+ 1020 1036
+ 865 1043
+ 1030 1039
+ 848 1045
+ 848 1
= 1046 1047
+ 1020 1
+ 1030 1049
+ 1030 1
+ 1020 1051
= 1050 1052
* 113 462
+ 1054 8
+ 1054 1
+ 5 1056
= 1055 1057
all 1058
spec 34 1020 387
spec 1059 866 1060
spec 1053 1021 1061
refl 1044
law 1063
subst 1048 1043 1023 1062 1064
+ 1030 1047
+ 848 1051
= 1066 1067
spec 1059 865 1060
spec 1068 1036 1069
subst 1042 1044 1024 1065 1070
+ 1021 867
+ 1020 1072
+ 1031 1033
+ 1030 1074
= 1075 1051
= 1074 1
+ 1021 866
+ 865 1078
+ 1031 1020
+ 848 1080
= 1081 1047
+ 1031 1
+ 1 1031
= 1083 1084
spec 15 1021 387
spec 1085 866 1086
refl 1079
law 1088
subst 1082 1078 1036 1087 1089
+ 1031 1047
+ 848 1083
= 1091 1092
* 215 212
+ 1094 8
+ 1094 1
+ 5 1096
= 1095 1097
all 1098
spec 34 1021 387
spec 1099 865 1100
spec 1093 866 1101
subst 1077 1079 1037 1090 1102
refl 1073
law 1104
subst 1076 1072 1037 1103 1105
+ 1032 1
+ 1030 1083
= 1107 1108
+ 1054 5
+ 1110 1
= 1111 1055
all 1112
spec 23 1020 387
spec 1113 1021 1114
spec 1109 867 1115
subst 1035 1073 1038 1106 1116
subst 1035 1038 1024 1071 1117
+ 1022 345
+ 1032 1025
= 1120 1107
= 1025 1
+ 866 865
+ 1 1020
= 1049 1124
spec 15 866 387
spec 1125 865 1126
+ 866 344
+ 1020 612
= 1129 1049
= 734 870
spec 57 215 387
spec 1131 1 1132
refl 1128
law 1134
subst 1130 344 865 1133 1135
+ 1 612
= 1025 1137
= 344 865
spec 57 113 387
spec 1139 5 1140
refl 345
law 1142
subst 1138 256 866 1141 1143
subst 1122 1128 1123 1136 1144
subst 1122 1123 867 1127 1145
refl 1119
law 1147
subst 1121 345 867 1146 1148
+ 1 1025
= 1026 1150
= 700 1
+ 1021 1020
spec 1085 1020 1086
+ 1021 282
+ 1031 699
= 1156 1083
spec 1131 17 1132
refl 1155
law 1159
subst 1157 282 1020 1158 1160
+ 1 699
= 700 1162
spec 1139 98 1140
refl 283
law 1165
subst 1163 281 1021 1164 1166
subst 1152 1155 1153 1161 1167
subst 1152 1153 1022 1154 1168
refl 346
law 1170
subst 1151 283 1022 1169 1171
subst 1028 1119 1029 1149 1172
subst 1028 1029 1024 1118 1173
subst 1027 346 1024 1174 1171
+ 865 1020
+ 1036 1176
+ 848 1030
+ 1039 1178
= 1179 1
+ 865 1022
+ 866 1181
+ 1020 1047
+ 848 1049
= 1183 1184
+ 1030 8
+ 5 1051
= 1186 1187
all 1188
spec 34 866 387
spec 1189 865 1190
spec 1185 1022 1191
+ 1021 1176
+ 866 1193
+ 1031 1178
+ 1020 1195
= 1196 1049
= 1195 1
+ 865 1153
+ 1031 1030
+ 848 1200
= 1201 1047
refl 1199
law 1203
subst 1202 1153 1022 1154 1204
spec 1093 1020 1101
subst 1198 1199 1181 1205 1206
refl 1194
law 1208
subst 1197 1193 1181 1207 1209
+ 1039 1
+ 1020 1083
= 1211 1212
+ 1030 5
+ 1214 1
= 1215 1186
all 1216
spec 23 866 387
spec 1217 1021 1218
spec 1213 1176 1219
subst 1180 1194 1182 1210 1220
subst 1180 1182 1024 1192 1221
+ 1036 342
+ 1039 1017
= 1224 1211
= 1017 1
+ 1 17
* 215 1227
+ 5 98
* 212 1229
= 1230 1
+ 344 282
+ 612 699
= 1233 1
+ 865 282
+ 848 699
= 1236 1047
refl 1235
law 1238
subst 1237 282 1020 1158 1239
= 1233 1162
refl 1232
law 1242
subst 1241 344 865 1133 1243
subst 1234 1235 1176 1240 1244
* 212 8
+ 612 734
= 1246 1247
* 462 8
+ 629 901
= 1249 1250
all 1251
spec 65 215 387
spec 1252 1 1253
spec 1248 17 1254
subst 1231 1232 1176 1245 1255
= 1017 734
+ 1 98
= 99 1258
spec 15 17 387
spec 1259 1 1260
refl 342
law 1262
subst 1257 25 1227 1261 1263
subst 1226 1228 1176 1256 1264
refl 1223
law 1266
subst 1225 342 1176 1265 1267
+ 1 1017
= 1018 1269
= 940 1
* 113 1229
+ 17 113
* 215 1273
= 1274 1
+ 256 281
+ 282 698
= 1277 1
+ 866 281
+ 1020 698
= 1280 1049
refl 1279
law 1282
subst 1281 281 1021 1164 1283
+ 1 698
= 1277 1285
refl 1276
law 1287
subst 1286 256 866 1141 1288
subst 1278 1279 1036 1284 1289
+ 282 344
= 342 1291
all 1248
spec 65 113 387
spec 1293 5 1294
spec 1292 98 1295
subst 1275 1276 1036 1290 1296
= 940 344
+ 1 113
= 114 1299
spec 15 98 387
spec 1300 5 1301
refl 341
law 1303
subst 1298 121 1229 1302 1304
subst 1271 1272 1036 1297 1305
refl 343
law 1307
subst 1270 341 1036 1306 1308
subst 1019 1223 1177 1268 1309
subst 1019 1177 1024 1222 1310
subst 1019 1024 346 1175 1311
gen 1312
gen 1313
gen 1314
gen 1315
gen 1316
gen 1317
mp 353 1016 1318
intro 1319
+ 884 328
= 1321 1
* 98 215
+ 840 1323
+ 843 1324
+ 844 1325
+ 887 252
+ 696 1327
= 1 1328
= 1328 1
+ 844 843
+ 1324 1331
* 113 212
+ 1323 1333
* 17 212
+ 843 1335
+ 1334 1336
= 1337 1
+ 843 1323
+ 844 1339
+ 840 1340
+ 1335 1333
+ 843 1342
+ 1323 1343
= 1344 1
+ 840 1339
+ 844 1346
+ 1323 1342
+ 843 1348
+ 843 1
= 1349 1350
+ 1335 1
+ 1323 1352
+ 1323 1
+ 1335 1354
= 1353 1355
+ 1333 8
+ 1333 1
+ 5 1358
= 1357 1359
all 1360
spec 34 840 387
spec 1361 843 1362
spec 1356 1323 1363
refl 1347
law 1365
subst 1351 1346 1325 1364 1366
+ 1323 1350
+ 843 1354
= 1368 1369
spec 1361 844 1362
spec 1370 1339 1371
subst 1345 1347 1326 1367 1372
+ 1323 1331
+ 840 1374
+ 1333 1336
+ 1323 1376
= 1377 1354
= 1376 1
+ 1323 843
+ 844 1380
+ 1333 1335
+ 843 1382
= 1383 1350
+ 1 1333
= 1358 1385
spec 15 1323 387
spec 1386 843 1387
refl 1381
law 1389
subst 1384 1380 1339 1388 1390
+ 1333 1350
+ 843 1358
= 1392 1393
* 215 462
+ 1395 8
+ 1395 1
+ 5 1397
= 1396 1398
all 1399
spec 34 1323 387
spec 1400 844 1401
spec 1394 843 1402
subst 1379 1381 1340 1391 1403
refl 1375
law 1405
subst 1378 1374 1340 1404 1406
+ 1334 1
+ 1323 1358
= 1408 1409
+ 1333 5
+ 1411 1
= 1412 1357
all 1413
spec 23 840 387
spec 1414 1323 1415
spec 1410 1331 1416
subst 1338 1375 1341 1407 1417
subst 1338 1341 1326 1373 1418
+ 1324 332
+ 1334 1327
= 1421 1408
= 1327 1
+ 1 1335
= 1352 1424
spec 15 843 387
spec 1425 844 1426
+ 843 331
+ 1335 252
= 1429 1352
spec 1139 1 1140
refl 1428
law 1432
subst 1430 331 844 1431 1433
+ 1 252
= 1327 1435
spec 1131 5 1132
refl 332
law 1438
subst 1436 252 843 1437 1439
subst 1423 1428 845 1434 1440
subst 1423 845 1331 1427 1441
refl 1420
law 1443
subst 1422 332 1331 1442 1444
+ 1 1327
= 1328 1446
= 696 1
+ 1323 840
spec 1386 840 1387
+ 1323 132
+ 1333 278
= 1452 1358
spec 1139 17 1140
refl 1451
law 1455
subst 1453 132 840 1454 1456
+ 1 278
= 696 1458
spec 1131 98 1132
refl 279
law 1461
subst 1459 278 1323 1460 1462
subst 1448 1451 1449 1457 1463
subst 1448 1449 1324 1450 1464
refl 333
law 1466
subst 1447 279 1324 1465 1467
subst 1330 1420 1332 1445 1468
subst 1330 1332 1326 1419 1469
subst 1329 333 1326 1470 1467
+ 844 840
+ 1339 1472
+ 1342 1339
= 1474 1
+ 844 1324
+ 843 1476
+ 1335 1350
+ 843 1352
= 1478 1479
* 98 462
+ 1481 8
+ 1481 1
+ 5 1483
= 1482 1484
all 1485
spec 34 843 387
spec 1486 844 1487
spec 1480 1324 1488
+ 1323 1472
+ 843 1490
+ 1333 1339
+ 1335 1492
= 1493 1352
= 1492 1
+ 844 1449
+ 1333 1323
+ 843 1497
= 1498 1350
refl 1496
law 1500
subst 1499 1449 1324 1450 1501
spec 1394 840 1402
subst 1495 1496 1476 1502 1503
refl 1491
law 1505
subst 1494 1490 1476 1504 1506
+ 1342 1
+ 1335 1358
= 1508 1509
+ 1481 5
+ 1511 1
= 1512 1482
all 1513
spec 23 843 387
spec 1514 1323 1515
spec 1510 1472 1516
subst 1475 1491 1477 1507 1517
subst 1475 1477 1326 1489 1518
+ 1339 329
+ 1342 328
= 1521 1508
= 328 1
* 113 1227
* 215 1229
= 1525 1
+ 331 132
+ 252 278
= 1528 1
+ 844 132
+ 843 278
= 1531 1350
refl 1530
law 1533
subst 1532 132 840 1454 1534
= 1528 1458
refl 1527
law 1537
subst 1536 331 844 1431 1538
subst 1529 1530 1472 1535 1539
* 215 8
+ 252 344
= 1541 1542
spec 1293 1 1294
spec 1543 17 1544
subst 1526 1527 1472 1540 1545
= 328 344
refl 329
law 1548
subst 1547 25 1227 1261 1549
subst 1523 1524 1472 1546 1550
refl 1520
law 1552
subst 1522 329 1472 1551 1553
+ 1 328
= 1321 1555
= 884 1
* 212 1273
= 1558 1
+ 887 695
= 1560 1
+ 1335 695
= 1562 1352
refl 1531
law 1564
subst 1563 278 1323 1460 1565
+ 1 695
= 1560 1567
refl 1528
law 1569
subst 1568 252 843 1437 1570
subst 1561 1531 1339 1566 1571
* 212 25
+ 887 734
= 1573 1574
spec 1252 5 1253
spec 1575 98 1576
subst 1559 1528 1339 1572 1577
= 884 734
refl 328
law 1580
subst 1579 121 1229 1302 1581
subst 1557 1525 1339 1578 1582
refl 330
law 1584
subst 1556 328 1339 1583 1585
subst 1322 1520 1473 1554 1586
subst 1322 1473 1326 1519 1587
subst 1322 1326 333 1471 1588
gen 1589
gen 1590
gen 1591
gen 1592
gen 1593
gen 1594
mp 340 1320 1595
intro 1596
+ 705 256
= 1598 1
+ 321 320
+ 862 1
+ 1 862
= 1601 1602
spec 15 321 387
spec 1603 320 1604
+ 321 288
+ 862 256
= 1607 1601
= 331 844
spec 57 98 387
spec 1609 1 1610
refl 1606
law 1612
subst 1608 288 320 1611 1613
+ 1 256
= 1598 1615
= 288 320
spec 57 17 387
spec 1617 5 1618
refl 289
law 1620
subst 1616 60 321 1619 1621
subst 1599 1606 1600 1614 1622
subst 1599 1600 322 1605 1623
gen 1624
gen 1625
gen 1626
gen 1627
mp 327 1597 1628
intro 1629
+ 132 134
= 1631 1
+ 313 312
+ 840 312
= 1 1634
+ 840 1
+ 1 840
= 1636 1637
spec 15 312 387
spec 1638 313 1639
refl 314
law 1641
subst 1635 314 1633 1640 1642
+ 312 61
+ 840 134
= 1645 1636
spec 1617 1 1618
refl 1644
law 1648
subst 1646 61 313 1647 1649
+ 1 134
= 1631 1651
spec 1609 5 1610
refl 286
law 1654
subst 1652 134 312 1653 1655
subst 1632 1644 314 1650 1656
subst 1632 314 1633 1640 1657
subst 1632 1633 314 1643 1658
gen 1659
gen 1660
gen 1661
gen 1662
mp 319 1630 1663
intro 1664
* 696 5
+ 783 1666
= 1667 1
* 1 840
* 1 1323
* 5 1020
* 5 1021
+ 1671 1672
+ 1670 1673
+ 1669 1674
* 215 1631
* 212 1598
+ 1676 1677
= 1 1678
= 1678 1
+ 1669 1672
+ 1670 1671
+ 1681 1682
* 5 1323
* 17 1031
+ 1684 1685
* 5 1333
* 17 1030
+ 1687 1688
+ 1686 1689
= 1690 1
+ 1672 1682
+ 1669 1692
+ 1685 1689
+ 1684 1694
+ 1684 1
= 1695 1696
= 1694 1
+ 1672 1671
+ 1670 1699
+ 1685 1688
+ 1687 1701
+ 1687 1
= 1702 1703
+ 1685 1
+ 1 1685
= 1705 1706
spec 15 1672 387
spec 1707 1671 1708
refl 1700
law 1710
subst 1704 1699 1673 1709 1711
+ 1685 1703
+ 1687 1705
= 1713 1714
* 98 1094
+ 1716 8
+ 1716 1
+ 5 1718
= 1717 1719
all 1720
spec 34 1672 387
spec 1721 1670 1722
spec 1715 1671 1723
subst 1698 1700 1674 1712 1724
refl 1693
law 1726
subst 1697 1692 1674 1725 1727
+ 1686 1
+ 1684 1705
= 1729 1730
* 17 1333
+ 1732 5
+ 1733 1
+ 1732 8
= 1734 1735
all 1736
spec 23 1669 387
spec 1737 1672 1738
spec 1731 1682 1739
subst 1691 1693 1675 1728 1740
+ 1681 303
+ 1686 1677
= 1743 1729
= 1677 1
* 215 322
+ 866 862
* 212 1747
= 1748 1
* 215 320
* 215 321
+ 1750 1751
* 212 866
* 212 862
+ 1753 1754
= 1755 1
+ 1670 1751
+ 1687 1754
= 1758 1703
= 1754 1
* 5 282
* 17 699
= 1762 61
refl 1761
law 1764
subst 1763 282 1020 1158 1765
* 843 17
* 1335 1
* 17 734
= 1768 1769
* 134 1
* 98 50
= 1771 1772
all 1773
spec 77 5 387
spec 1774 215 1775
spec 1770 17 1776
* 252 17
* 887 98
= 1779 320
refl 1778
law 1781
subst 1780 252 843 1437 1782
= 1 1779
* 887 1
* 212 61
= 1785 1786
* 629 1
* 462 50
= 1788 1789
all 1790
spec 77 215 387
spec 1791 5 1792
spec 1787 17 1793
subst 1784 1778 1751 1794 1782
subst 1760 1778 1767 1783 1795
subst 1760 1767 1761 1777 1796
subst 1760 1761 1671 1766 1797
refl 1757
law 1799
subst 1759 1751 1671 1798 1800
+ 1 1754
= 1755 1802
= 1753 1
* 1 278
* 5 695
= 1806 50
refl 1805
law 1808
subst 1807 278 1323 1460 1809
* 865 98
* 848 1
* 5 734
= 1812 1813
spec 77 1 387
spec 76 215 1815
spec 1814 98 1816
* 344 98
* 612 113
= 1819 844
refl 1818
law 1821
subst 1820 344 865 1133 1822
= 1 1819
* 612 1
* 212 50
= 1825 1826
spec 1791 1 1792
spec 1827 98 1828
subst 1824 1818 1750 1829 1822
subst 1804 1818 1811 1823 1830
subst 1804 1811 1805 1817 1831
subst 1804 1805 1670 1810 1832
refl 1752
law 1834
subst 1803 1750 1670 1833 1835
subst 1756 1757 1682 1801 1836
+ 866 1
* 212 1838
+ 1753 734
= 1839 1840
spec 1252 320 1253
spec 1841 321 1842
subst 1749 1752 1682 1837 1843
= 1677 734
refl 303
law 1846
subst 1845 289 322 1624 1847
subst 1745 1746 1682 1844 1848
refl 1742
law 1850
subst 1744 303 1682 1849 1851
+ 1 1677
= 1678 1853
= 1676 1
* 113 1633
+ 312 840
* 215 1857
= 1858 1
* 113 313
* 113 312
+ 1860 1861
* 215 312
* 215 840
+ 1863 1864
= 1865 1
+ 1669 1861
+ 1684 1864
= 1868 1696
= 1864 1
* 5 281
* 17 698
= 1872 61
refl 1871
law 1874
subst 1873 281 1021 1164 1875
* 866 98
* 1020 1
* 17 344
= 1878 1879
spec 1774 113 1775
spec 1880 98 1881
* 256 98
* 282 113
= 1884 844
refl 1883
law 1886
subst 1885 256 866 1141 1887
= 1 1884
* 282 1
* 215 61
= 1890 1891
all 1827
spec 77 113 387
spec 1893 5 1894
spec 1892 98 1895
subst 1889 1883 1861 1896 1887
subst 1870 1883 1877 1888 1897
subst 1870 1877 1871 1882 1898
subst 1870 1871 1672 1876 1899
refl 1867
law 1901
subst 1869 1861 1672 1900 1902
+ 1 1864
= 1865 1904
= 1863 1
* 1 132
* 5 278
= 1908 50
refl 1907
law 1910
subst 1909 132 840 1454 1911
* 844 17
* 843 1
* 5 344
= 1914 1915
spec 76 113 1815
spec 1916 17 1917
* 331 17
* 252 98
= 1920 320
refl 1919
law 1922
subst 1921 331 844 1431 1923
= 1 1920
* 252 1
* 215 50
= 1926 1927
spec 1893 1 1894
spec 1928 17 1929
subst 1925 1919 1860 1930 1923
subst 1906 1919 1913 1924 1931
subst 1906 1913 1907 1918 1932
subst 1906 1907 1669 1912 1933
refl 1862
law 1935
subst 1905 1860 1669 1934 1936
subst 1866 1867 1681 1903 1937
+ 312 1
* 215 1939
+ 1863 344
= 1940 1941
spec 1293 313 1294
spec 1942 312 1943
subst 1859 1862 1681 1938 1944
= 1676 344
refl 302
law 1947
subst 1946 286 1633 1658 1948
subst 1855 1856 1681 1945 1949
refl 304
law 1951
subst 1854 302 1681 1950 1952
subst 1680 1742 1683 1852 1953
subst 1680 1683 1675 1741 1954
subst 1679 304 1675 1955 1952
+ 1669 1670
+ 1673 1957
+ 1688 1685
+ 1684 1687
+ 1959 1960
= 1961 1
+ 1670 1672
+ 1669 1963
+ 1671 1964
+ 1687 1685
+ 1684 1966
+ 1688 1967
= 1968 1
+ 1671 1963
+ 1669 1970
+ 1688 1966
+ 1684 1972
= 1973 1696
+ 1688 1703
+ 1688 1
+ 1687 1976
= 1975 1977
* 98 1054
+ 1979 8
+ 1979 1
+ 5 1981
= 1980 1982
all 1983
spec 34 1671 387
spec 1984 1670 1985
spec 1978 1672 1986
refl 1971
law 1988
subst 1974 1970 1674 1987 1989
+ 1688 1696
+ 1684 1976
= 1991 1992
spec 1984 1669 1985
spec 1993 1963 1994
subst 1969 1971 1675 1990 1995
+ 1672 1957
+ 1671 1997
+ 1685 1960
+ 1688 1999
= 2000 1976
= 1999 1
+ 1672 1670
+ 1669 2003
+ 1685 1687
+ 1684 2005
= 2006 1696
spec 1707 1670 1708
refl 2004
law 2009
subst 2007 2003 1963 2008 2010
+ 1685 1696
= 2012 1730
spec 1721 1669 1722
spec 2013 1670 2014
subst 2002 2004 1964 2011 2015
refl 1998
law 2017
subst 2001 1997 1964 2016 2018
+ 1959 1
+ 1688 1705
= 2020 2021
+ 1979 5
+ 2023 1
= 2024 1980
all 2025
spec 23 1671 387
spec 2026 1672 2027
spec 2022 1957 2028
subst 1962 1998 1965 2019 2029
subst 1962 1965 1675 1996 2030
+ 1673 300
+ 1959 1666
= 2033 2020
= 1666 1
* 1324 1
* 1334 5
= 2037 1
* 840 1
* 1323 1
+ 2039 2040
* 1323 5
* 1333 5
+ 2042 2043
= 2044 1
+ 1669 2040
+ 1684 2043
= 2047 1696
= 2043 1
* 98 865
* 113 848
= 2051 1
* 320 215
* 866 1
* 5 331
= 2054 2055
spec 76 98 1815
spec 2056 215 2057
* 288 215
* 256 212
= 2060 870
refl 2059
law 2062
subst 2061 288 320 1611 2063
= 1 2060
* 256 1
* 113 50
= 2066 2067
all 1928
spec 77 98 387
spec 2069 1 2070
spec 2068 215 2071
subst 2065 2059 2050 2072 2063
subst 2052 2059 2053 2064 2073
subst 2052 2053 1670 2058 2074
* 98 344
* 113 612
= 2077 331
refl 2076
law 2079
subst 2078 344 865 1133 2080
* 1333 1
* 113 734
= 2082 2083
spec 2069 215 2070
spec 2084 1 2085
subst 2049 2076 2050 2081 2086
subst 2049 2050 1670 2075 2087
refl 2046
law 2089
subst 2048 2040 1670 2088 2090
+ 1 2043
= 2044 2092
= 2042 1
* 17 844
* 98 843
= 2096 1
* 313 113
* 312 1
* 5 288
= 2099 2100
spec 76 17 1815
spec 2101 113 2102
* 61 113
* 134 215
= 2105 865
refl 2104
law 2107
subst 2106 61 313 1647 2108
= 1 2105
all 2068
spec 77 17 387
spec 2111 1 2112
spec 1773 113 2113
subst 2110 2104 2095 2114 2108
subst 2097 2104 2098 2109 2115
subst 2097 2098 1669 2103 2116
* 17 331
* 98 252
= 2119 288
refl 2118
law 2121
subst 2120 331 844 1431 2122
= 2040 2076
spec 2111 113 2112
spec 2124 1 2125
subst 2094 2118 2095 2123 2126
subst 2094 2095 1669 2117 2127
refl 2041
law 2129
subst 2093 2039 1669 2128 2130
subst 2045 2046 1957 2091 2131
* 1334 1
+ 2040 2082
= 2133 2134
* 1411 1
+ 2082 50
= 2136 2137
all 2138
spec 71 840 387
spec 2139 1323 2140
spec 2135 1 2141
subst 2038 2041 1957 2132 2142
= 1666 55
refl 300
law 2145
subst 2144 279 1324 1465 2146
subst 2035 2036 1957 2143 2147
refl 2032
law 2149
subst 2034 300 1957 2148 2150
+ 1 1666
= 1667 2152
= 783 1
* 1022 5
* 1032 17
= 2156 1
* 1020 5
* 1021 5
+ 2158 2159
* 1030 17
* 1031 17
+ 2161 2162
= 2163 1
+ 1671 2159
+ 1688 2162
= 2166 1976
= 2162 1
* 98 866
* 113 1020
= 2170 1
* 312 113
= 2039 2118
spec 1774 98 1775
spec 2173 113 2174
* 134 113
* 132 215
= 2177 865
refl 2176
law 2179
subst 2178 134 312 1653 2180
= 1 2177
* 132 1
* 113 61
= 2183 2184
spec 2069 5 2070
spec 2185 113 2186
subst 2182 2176 2169 2187 2180
subst 2171 2176 2172 2181 2188
subst 2171 2172 1672 2175 2189
* 98 256
* 113 282
= 2192 331
refl 2191
law 2194
subst 2193 256 866 1141 2195
* 1031 1
* 113 344
= 2197 2198
spec 2069 113 2070
spec 2199 5 2200
subst 2168 2191 2169 2196 2201
subst 2168 2169 1672 2190 2202
refl 2165
law 2204
subst 2167 2159 1672 2203 2205
+ 1 2162
= 2163 2207
= 2161 1
* 17 843
* 98 1335
= 2211 1
* 321 215
* 862 1
* 17 288
= 2214 2215
spec 1774 17 1775
spec 2216 215 2217
* 60 215
* 705 212
= 2220 870
refl 2219
law 2222
subst 2221 60 321 1619 2223
= 1 2220
* 705 1
* 98 61
= 2226 2227
spec 2111 5 2112
spec 2228 215 2229
subst 2225 2219 2210 2230 2223
subst 2212 2219 2213 2224 2231
subst 2212 2213 1671 2218 2232
* 17 252
* 98 887
= 2235 288
refl 2234
law 2237
subst 2236 252 843 1437 2238
* 1030 1
* 98 734
= 2240 2241
spec 2111 215 2112
spec 2242 5 2243
subst 2209 2234 2210 2239 2244
subst 2209 2210 1671 2233 2245
refl 2160
law 2247
subst 2208 2158 1671 2246 2248
subst 2164 2165 1673 2206 2249
* 1032 1
+ 2240 2197
= 2251 2252
* 1110 1
* 1054 1
+ 2255 50
= 2254 2256
all 2257
spec 71 1020 387
spec 2258 1021 2259
spec 2253 5 2260
subst 2157 2160 1673 2250 2261
= 783 313
refl 299
law 2264
subst 2263 283 1022 1169 2265
subst 2154 2155 1673 2262 2266
refl 301
law 2268
subst 2153 299 1673 2267 2269
subst 1668 2032 1958 2151 2270
subst 1668 1958 1675 2031 2271
subst 1668 1675 304 1956 2272
gen 2273
gen 2274
gen 2275
gen 2276
gen 2277
gen 2278
mp 311 1665 2279
intro 2280
* 700 5
+ 697 2282
= 2283 1
* 1 1020
* 1 1021
* 5 840
+ 2287 1684
+ 2286 2288
+ 2285 2289
* 212 1631
* 215 1598
+ 2291 2292
= 1 2293
= 2293 1
+ 2285 1684
+ 2286 2287
+ 2296 2297
* 5 1030
+ 2299 1732
* 5 1031
* 17 1323
+ 2301 2302
+ 2300 2303
= 2304 1
+ 1684 2297
+ 2285 2306
+ 1732 2303
+ 2299 2308
+ 2299 1
= 2309 2310
= 2308 1
+ 1684 2287
+ 2286 2313
+ 1732 2302
+ 2301 2315
+ 2301 1
= 2316 2317
+ 1732 1
+ 1 1732
= 2319 2320
spec 15 1684 387
spec 2321 2287 2322
refl 2314
law 2324
subst 2318 2313 2288 2323 2325
+ 1732 2317
+ 2301 2319
= 2327 2328
* 98 1395
+ 2330 8
+ 2330 1
+ 5 2332
= 2331 2333
all 2334
spec 34 1684 387
spec 2335 2286 2336
spec 2329 2287 2337
subst 2312 2314 2289 2326 2338
refl 2307
law 2340
subst 2311 2306 2289 2339 2341
+ 2300 1
+ 2299 2319
= 2343 2344
* 17 1054
+ 2346 5
+ 2347 1
+ 2346 8
= 2348 2349
all 2350
spec 23 2285 387
spec 2351 1684 2352
spec 2345 2297 2353
subst 2305 2307 2290 2342 2354
+ 2296 290
+ 2300 2292
= 2357 2343
= 2292 1
* 113 322
* 215 1747
= 2361 1
* 113 320
* 113 321
+ 2363 2364
* 215 866
* 215 862
+ 2366 2367
= 2368 1
+ 2286 2364
+ 2301 2367
= 2371 2317
= 2367 1
* 5 132
* 17 278
= 2375 61
refl 2374
law 2377
subst 2376 132 840 1454 2378
* 866 17
spec 1880 17 1881
* 256 17
* 282 98
= 2383 320
refl 2382
law 2385
subst 2384 256 866 1141 2386
= 1 2383
spec 1892 17 1895
subst 2388 2382 2364 2389 2386
subst 2373 2382 2380 2387 2390
subst 2373 2380 2374 2381 2391
subst 2373 2374 2287 2379 2392
refl 2370
law 2394
subst 2372 2364 2287 2393 2395
+ 1 2367
= 2368 2397
= 2366 1
* 1 281
* 5 698
= 2401 50
refl 2400
law 2403
subst 2402 281 1021 1164 2404
* 844 98
spec 1916 98 1917
* 331 98
* 252 113
= 2409 844
refl 2408
law 2411
subst 2410 331 844 1431 2412
= 1 2409
spec 1928 98 1929
subst 2414 2408 2363 2415 2412
subst 2399 2408 2406 2413 2416
subst 2399 2406 2400 2407 2417
subst 2399 2400 2286 2405 2418
refl 2365
law 2420
subst 2398 2363 2286 2419 2421
subst 2369 2370 2297 2396 2422
* 215 1838
+ 2366 344
= 2424 2425
spec 1293 320 1294
spec 2426 321 2427
subst 2362 2365 2297 2423 2428
= 2292 344
refl 290
law 2431
subst 2430 289 322 1624 2432
subst 2359 2360 2297 2429 2433
refl 2356
law 2435
subst 2358 290 2297 2434 2436
+ 1 2292
= 2293 2438
= 2291 1
* 215 1633
* 212 1857
= 2442 1
* 215 313
+ 2444 1863
* 212 312
* 212 840
+ 2446 2447
= 2448 1
+ 2285 1863
+ 2299 2447
= 2451 2310
= 2447 1
* 17 695
= 2454 61
refl 1908
law 2456
subst 2455 278 1323 1460 2457
* 843 98
spec 1770 98 1776
* 887 113
= 2461 844
refl 1920
law 2463
subst 2462 252 843 1437 2464
= 1 2461
spec 1787 98 1793
subst 2466 1920 1863 2467 2464
subst 2453 1920 2459 2465 2468
subst 2453 2459 1908 2460 2469
subst 2453 1908 1684 2458 2470
refl 2450
law 2472
subst 2452 1863 1684 2471 2473
+ 1 2447
= 2448 2475
= 2446 1
* 1 282
* 5 699
= 2479 50
refl 2478
law 2481
subst 2480 282 1020 1158 2482
* 865 17
spec 1814 17 1816
* 344 17
* 612 98
= 2487 320
refl 2486
law 2489
subst 2488 344 865 1133 2490
= 1 2487
spec 1827 17 1828
subst 2492 2486 2444 2493 2490
subst 2477 2486 2484 2491 2494
subst 2477 2484 2478 2485 2495
subst 2477 2478 2285 2483 2496
refl 2445
law 2498
subst 2476 2444 2285 2497 2499
subst 2449 2450 2296 2474 2500
* 212 1939
+ 2446 734
= 2502 2503
spec 1252 313 1253
spec 2504 312 2505
subst 2443 2445 2296 2501 2506
= 2291 734
refl 287
law 2509
subst 2508 286 1633 1658 2510
subst 2440 2441 2296 2507 2511
refl 291
law 2513
subst 2439 287 2296 2512 2514
subst 2295 2356 2298 2437 2515
subst 2295 2298 2290 2355 2516
subst 2294 291 2290 2517 2514
+ 2285 2286
+ 2288 2519
+ 2302 1732
+ 2299 2301
+ 2521 2522
= 2523 1
+ 2286 1684
+ 2285 2525
+ 2287 2526
+ 2301 1732
+ 2299 2528
+ 2302 2529
= 2530 1
+ 2287 2525
+ 2285 2532
+ 2302 2528
+ 2299 2534
= 2535 2310
+ 2302 2317
+ 2302 1
+ 2301 2538
= 2537 2539
* 98 1333
+ 2541 8
+ 2541 1
+ 5 2543
= 2542 2544
all 2545
spec 34 2287 387
spec 2546 2286 2547
spec 2540 1684 2548
refl 2533
law 2550
subst 2536 2532 2289 2549 2551
+ 2302 2310
+ 2299 2538
= 2553 2554
spec 2546 2285 2547
spec 2555 2525 2556
subst 2531 2533 2290 2552 2557
+ 1684 2519
+ 2287 2559
+ 1732 2522
+ 2302 2561
= 2562 2538
= 2561 1
+ 1684 2286
+ 2285 2565
+ 1732 2301
+ 2299 2567
= 2568 2310
spec 2321 2286 2322
refl 2566
law 2571
subst 2569 2565 2525 2570 2572
+ 1732 2310
= 2574 2344
spec 2335 2285 2336
spec 2575 2286 2576
subst 2564 2566 2526 2573 2577
refl 2560
law 2579
subst 2563 2559 2526 2578 2580
+ 2521 1
+ 2302 2319
= 2582 2583
+ 2541 5
+ 2585 1
= 2586 2542
all 2587
spec 23 2287 387
spec 2588 1684 2589
spec 2584 2519 2590
subst 2524 2560 2527 2581 2591
subst 2524 2527 2290 2558 2592
+ 2288 284
+ 2521 2282
= 2595 2582
= 2282 1
* 1022 1
* 1032 5
= 2599 1
* 1021 1
+ 1878 2601
* 1030 5
* 1031 5
+ 2603 2604
= 2605 1
+ 2285 2601
+ 2299 2604
= 2608 2310
= 2604 1
* 98 844
* 113 843
= 2612 1
* 320 113
spec 2056 113 2057
* 288 113
* 256 215
= 2617 865
refl 2616
law 2619
subst 2618 288 320 1611 2620
= 1 2617
spec 2068 113 2071
subst 2622 2616 2611 2623 2620
subst 2613 2616 2614 2621 2624
subst 2613 2614 2286 2615 2625
* 98 331
* 113 252
= 2628 331
refl 2627
law 2630
subst 2629 331 844 1431 2631
spec 2199 1 2200
subst 2610 2627 2611 2632 2633
subst 2610 2611 2286 2626 2634
refl 2607
law 2636
subst 2609 2601 2286 2635 2637
+ 1 2604
= 2605 2639
= 2603 1
* 17 865
* 98 848
= 2643 1
* 313 215
spec 2101 215 2102
* 61 215
* 134 212
= 2648 870
refl 2647
law 2650
subst 2649 61 313 1647 2651
= 1 2648
spec 1773 215 2113
subst 2653 2647 2642 2654 2651
subst 2644 2647 2645 2652 2655
subst 2644 2645 2285 2646 2656
* 98 612
= 2658 288
refl 1879
law 2660
subst 2659 344 865 1133 2661
spec 2242 1 2243
subst 2641 1879 2642 2662 2663
subst 2641 2642 2285 2657 2664
refl 2602
law 2666
subst 2640 1878 2285 2665 2667
subst 2606 2607 2519 2638 2668
spec 2253 1 2260
subst 2600 2602 2519 2669 2670
= 2282 55
refl 284
law 2673
subst 2672 283 1022 1169 2674
subst 2597 2598 2519 2671 2675
refl 2594
law 2677
subst 2596 284 2519 2676 2678
+ 1 2282
= 2283 2680
= 697 1
* 1324 5
* 1334 17
= 2684 1
* 840 5
+ 2686 2042
* 1323 17
* 1333 17
+ 2688 2689
= 2690 1
+ 2287 2042
+ 2302 2689
= 2693 2538
= 2689 1
* 113 1335
= 2696 1
* 312 215
spec 2173 215 2174
* 132 212
= 2700 870
refl 2105
law 2702
subst 2701 134 312 1653 2703
= 1 2700
spec 2185 215 2186
subst 2705 2105 2096 2706 2703
subst 2697 2105 2698 2704 2707
subst 2697 2698 1684 2699 2708
* 113 887
= 2710 331
refl 2119
law 2712
subst 2711 252 843 1437 2713
spec 2084 5 2085
subst 2695 2119 2096 2714 2715
subst 2695 2096 1684 2709 2716
refl 2692
law 2718
subst 2694 2042 1684 2717 2719
+ 1 2689
= 2690 2721
= 2688 1
* 17 866
* 98 1020
= 2725 1
* 321 113
spec 2216 113 2217
* 60 113
* 705 215
= 2730 865
refl 2729
law 2732
subst 2731 60 321 1619 2733
= 1 2730
spec 2228 113 2229
subst 2735 2729 2724 2736 2733
subst 2726 2729 2727 2734 2737
subst 2726 2727 2287 2728 2738
* 17 256
* 98 282
= 2741 288
refl 2740
law 2743
subst 2742 256 866 1141 2744
spec 2124 5 2125
subst 2723 2740 2724 2745 2746
subst 2723 2724 2287 2739 2747
refl 2687
law 2749
subst 2722 2686 2287 2748 2750
subst 2691 2692 2288 2720 2751
spec 2135 5 2141
subst 2685 2687 2288 2752 2753
= 697 313
refl 280
law 2756
subst 2755 279 1324 1465 2757
subst 2682 2683 2288 2754 2758
refl 285
law 2760
subst 2681 280 2288 2759 2761
subst 2284 2594 2520 2679 2762
subst 2284 2520 2290 2593 2763
subst 2284 2290 291 2518 2764
gen 2765
gen 2766
gen 2767
gen 2768
gen 2769
gen 2770
mp 298 2281 2771
intro 2772
spec 272 0 387
mp 277 2773 2774
intro 2775
imp 88 272
spec 161 0 387
spec 2777 1 2778
spec 88 1 387
mp 88 2779 2780
gen 2781
mp 273 2776 2782
intro 2783
* 244 5
s 2785
+ 2786 1
= 2787 257
imp 2788 80
all 2789
imp 2790 80
= 255 2786
imp 2792 80
all 2793
imp 2794 80
+ 887 705
s 2796
+ 2797 1
* 213 17
s 2799
= 2798 2800
imp 2801 80
all 2802
imp 2803 80
+ 2800 1
= 2805 5
imp 2806 80
all 2807
imp 2808 80
= 2798 5
imp 2810 80
all 2811
imp 2812 80
imp 2809 2813
imp 2804 2814
+ 288 61
* 462 98
+ 2817 281
s 2818
+ 2819 1
= 2820 17
imp 2821 80
all 2822
imp 2823 80
= 2820 5
imp 2825 80
all 2826
imp 2827 80
imp 94 2828
imp 2824 2829
all 2830
* 388 1
s 2832
+ 331 50
s 2834
spec 111 2835 387
spec 2831 2833 2836
spec 2815 2816 2837
= 2835 2833
= 254 1
imp 2840 2813
spec 96 2835 387
spec 2841 2833 2842
+ 55 844
+ 45 2844
= 1 2786
= 2786 1
+ 2844 45
+ 321 843
+ 2849 45
= 2850 1
+ 45 844
+ 55 2852
+ 321 173
+ 321 1
+ 45 2855
= 2854 2856
+ 862 8
+ 5 1601
= 2858 2859
all 2860
spec 34 55 387
spec 2861 45 2862
spec 2857 844 2863
+ 844 45
+ 55 2865
+ 843 45
+ 321 2867
= 2868 2855
+ 1 843
= 1350 2870
spec 15 844 387
spec 2871 45 2872
refl 2866
law 2874
subst 2869 2865 2852 2873 2875
+ 2849 1
+ 321 1350
= 2877 2878
+ 862 5
+ 2880 1
= 2881 2858
all 2882
spec 23 55 387
spec 2883 844 2884
spec 2879 45 2885
subst 2851 2866 2853 2876 2886
subst 2851 2853 2845 2864 2887
s 2844
= 1 2850
+ 2844 0
s 2891
+ 2849 0
s 2893
s 1
= 2894 2895
add0 2844
law 2897
refl 2892
law 2899
subst 2896 2891 2844 2898 2900
addS 2844 0
law 2902
subst 2851 2892 2889 2901 2903
refl 2848
law 2905
subst 2890 2848 2889 2904 2906
= 2786 2895
= 2785 1
+ 5 113
* 2910 1
+ 17 215
* 2912 5
= 2913 1
+ 50 331
+ 60 252
= 2916 1
+ 55 331
+ 321 252
= 2919 2855
refl 2918
law 2921
subst 2920 331 844 1431 2922
= 2916 1435
= 61 313
spec 57 5 387
spec 2925 1 2926
refl 2915
law 2928
subst 2924 50 55 2927 2929
subst 2917 2918 2844 2923 2930
* 2912 1
+ 61 344
= 2932 2933
* 121 1
+ 288 50
= 2935 2936
all 2937
spec 71 5 387
spec 2938 113 2939
spec 2934 1 2940
subst 2914 2915 2844 2931 2941
= 2785 55
+ 1 215
= 395 2944
spec 15 113 387
spec 2945 5 2946
refl 2832
law 2948
subst 2943 388 2910 2947 2949
subst 2909 2911 2844 2942 2950
refl 2833
law 2952
subst 2908 2832 2844 2951 2953
subst 2847 2889 2848 2907 2954
subst 2847 2848 2845 2888 2955
subst 2846 2833 2845 2956 2953
= 254 2895
= 253 1
+ 844 55
spec 2871 55 2872
+ 844 50
+ 843 60
= 2963 1350
refl 2962
law 2965
subst 2964 50 55 2927 2966
+ 1 60
= 253 2968
refl 2834
law 2970
subst 2969 331 844 1431 2971
subst 2959 2962 2960 2967 2972
subst 2959 2960 2844 2961 2973
refl 2835
law 2975
subst 2958 2834 2844 2974 2976
subst 2840 2889 2848 2907 2977
subst 2840 2848 2845 2888 2978
subst 2840 2845 2833 2957 2979
mp 2839 2843 2980
mp 2795 2838 2981
* 247 5
+ 2983 1
= 2984 257
imp 2985 80
all 2986
imp 2987 80
= 2787 2983
imp 2989 80
all 2990
imp 2991 80
* 216 17
= 2805 2993
imp 2994 80
all 2995
imp 2996 80
+ 2993 1
= 2998 5
imp 2999 80
all 3000
imp 3001 80
imp 3002 2809
imp 2997 3003
* 463 98
s 3005
+ 3006 1
= 3007 17
imp 3008 80
all 3009
imp 3010 80
= 3007 5
imp 3012 80
all 3013
imp 3014 80
imp 94 3015
imp 3011 3016
all 3017
+ 98 17
* 3019 1
spec 111 2833 387
spec 3018 3020 3021
spec 3004 2816 3022
* 216 5
= 2805 3024
imp 3025 80
all 3026
imp 3027 80
imp 94 3028
imp 177 3029
imp 611 3030
s 463
+ 3032 1
= 3033 465
imp 3034 80
all 3035
imp 3036 80
* 463 17
s 3038
+ 3039 1
* 465 5
= 3040 3041
imp 3042 80
all 3043
imp 3044 80
imp 94 3045
imp 177 3046
imp 3037 3047
all 3048
s 482
+ 3050 1
= 3051 98
imp 3052 80
all 3053
imp 3054 80
* 482 17
s 3056
+ 3057 1
= 3058 134
imp 3059 80
all 3060
imp 3061 80
imp 94 3062
imp 177 3063
imp 3055 3064
all 3065
all 3066
spec 189 388 387
spec 3067 3019 3068
spec 3049 1 3069
spec 3031 1 3070
mp 251 3071 387
mp 200 3072 387
spec 83 1 387
mp 83 3073 3074
mp 2992 3023 3075
= 3020 2816
= 2983 1
imp 3078 3002
spec 96 3020 387
spec 3079 2816 3080
+ 313 320
= 1 257
= 257 1
+ 320 313
+ 1 866
= 1838 3086
spec 15 320 387
spec 3087 313 3088
+ 320 61
+ 866 134
= 3091 1838
refl 3090
law 3093
subst 3092 61 313 1647 3094
= 257 1651
refl 2816
law 3097
subst 3096 288 320 1611 3098
subst 3084 3090 3085 3095 3099
subst 3084 3085 3082 3089 3100
subst 3083 2816 3082 3101 3098
+ 17 98
* 3103 1
+ 98 113
* 3105 5
= 3106 1
+ 61 288
+ 134 256
= 3109 1
+ 313 288
+ 312 256
= 3112 1939
refl 3111
law 3114
subst 3113 288 320 1611 3115
= 3109 1615
refl 3108
law 3118
subst 3117 61 313 1647 3119
subst 3110 3111 3082 3116 3120
* 3105 1
+ 288 331
= 3122 3123
= 2832 2834
all 3125
spec 71 17 387
spec 3126 98 3127
spec 3124 1 3128
subst 3107 3108 3082 3121 3129
= 2983 55
spec 1300 17 1301
refl 3020
law 3133
subst 3131 3019 3103 3132 3134
subst 3078 3104 3082 3130 3135
subst 3078 3082 2816 3102 3136
mp 3077 3081 3137
mp 2988 3076 3138
mp 2791 2982 3139
intro 3140
intro 3141
gen 3142
gen 3143
gen 3144
gen 3145
gen 3146
mp 268 2784 3147
intro 3148
+ 213 18
+ 3150 1
+ 216 18
= 3151 3152
imp 3153 80
all 3154
imp 3155 80
+ 463 5
+ 3157 1
+ 465 5
= 3158 3159
imp 3160 80
all 3161
imp 3162 80
imp 3163 469
+ 482 5
+ 3165 1
= 3166 18
imp 3167 80
all 3168
imp 3169 80
= 483 17
imp 3171 80
all 3172
imp 3173 80
imp 3170 3174
all 3175
spec 152 244 387
spec 3176 247 3177
spec 3164 8 3178
= 223 3152
imp 3180 80
all 3181
imp 3182 80
= 3151 222
imp 3184 80
all 3185
imp 3186 80
+ 463 3019
+ 3188 1
+ 470 119
= 3189 3190
imp 3191 80
all 3192
imp 3193 80
+ 3190 1
= 3195 5
imp 3196 80
all 3197
imp 3198 80
= 3189 5
imp 3200 80
all 3201
imp 3202 80
imp 3199 3203
imp 3194 3204
+ 247 8
+ 482 247
+ 3207 1
= 3208 17
imp 3209 80
all 3210
imp 3211 80
= 3208 5
imp 3213 80
all 3214
imp 3215 80
imp 94 3216
imp 3212 3217
all 3218
+ 224 25
+ 244 8
spec 111 3221 387
spec 3219 3220 3222
spec 3205 3206 3223
= 3221 3220
= 3150 1
imp 3226 3203
spec 96 3221 387
spec 3227 3220 3228
+ 5 2912
+ 1 3230
= 1 222
= 222 1
+ 5 215
+ 3234 1227
+ 17 212
+ 3236 1229
= 3237 1
+ 1 2912
+ 5 3239
+ 98 8
+ 5 99
= 3241 3242
all 3243
spec 34 5 387
spec 3244 1 3245
spec 32 2912 3246
+ 215 1227
+ 5 3248
+ 212 1229
+ 17 3250
= 3251 25
= 3250 1
+ 1 244
+ 5 213
= 3255 8
+ 212 1
+ 1 212
= 3257 3258
spec 15 215 387
spec 3259 17 3260
refl 3254
law 3262
subst 3256 244 2912 3261 3263
+ 212 8
+ 5 3257
= 3265 3266
+ 462 8
+ 462 1
+ 5 3269
= 3268 3270
all 3271
spec 34 215 387
spec 3272 1 3273
spec 3267 17 3274
subst 3253 3254 3239 3264 3275
refl 3249
law 3277
subst 3252 3248 3239 3276 3278
+ 3236 1
+ 17 3257
= 3280 3281
= 145 3241
all 3283
spec 23 5 387
spec 3284 215 3285
spec 3282 1227 3286
subst 3238 3249 3240 3279 3287
subst 3238 3240 3231 3247 3288
+ 3234 25
+ 3236 121
= 3291 3280
refl 3290
law 3293
subst 3292 25 1227 1261 3294
+ 1 121
= 222 3296
spec 3259 5 3260
refl 3220
law 3299
subst 3297 224 3234 3298 3300
subst 3233 3290 3235 3295 3301
subst 3233 3235 3231 3289 3302
subst 3232 3220 3231 3303 3300
+ 2912 13
+ 98 212
+ 5 17
+ 3306 3307
= 3308 1
+ 1 3234
+ 17 3310
+ 5 3236
+ 98 3312
= 3313 1
+ 17 3234
+ 1 3315
+ 98 3236
+ 5 3317
= 3318 8
+ 98 25
+ 17 99
= 3320 3321
+ 113 8
+ 5 114
= 3323 3324
all 3325
spec 34 17 387
spec 3326 5 3327
spec 3322 215 3328
refl 3316
law 3330
subst 3319 3315 3230 3329 3331
spec 3326 1 3327
spec 3243 3234 3333
subst 3314 3316 3231 3332 3334
+ 215 13
+ 17 3336
+ 212 3307
+ 98 3338
= 3339 99
= 3338 1
+ 1 224
+ 5 221
= 3343 8
refl 3342
law 3345
subst 3344 224 3234 3298 3346
spec 3267 5 3274
subst 3341 3342 3310 3347 3348
refl 3337
law 3350
subst 3340 3336 3310 3349 3351
+ 3306 1
+ 98 3257
= 3353 3354
= 389 3323
all 3356
spec 23 17 387
spec 3357 215 3358
spec 3355 13 3359
subst 3309 3337 3311 3352 3360
subst 3309 3311 3231 3335 3361
+ 2912 8
+ 3306 18
= 3364 3353
= 25 1227
spec 15 5 387
spec 3366 1 3367
refl 3363
law 3369
subst 3365 8 13 3368 3370
+ 1 18
= 3150 3372
refl 3221
law 3374
subst 3373 244 2912 3261 3375
subst 3226 3363 3305 3371 3376
subst 3226 3305 3231 3362 3377
subst 3226 3231 3220 3304 3378
mp 3225 3229 3379
mp 3187 3224 3380
+ 225 1
= 3382 3152
imp 3383 80
all 3384
imp 3385 80
+ 221 474
= 3195 3387
imp 3388 80
all 3389
imp 3390 80
+ 3387 1
= 3392 5
imp 3393 80
all 3394
imp 3395 80
imp 3396 3199
imp 3391 3397
+ 481 113
+ 3399 474
+ 3400 1
= 3401 17
imp 3402 80
all 3403
imp 3404 80
= 3401 5
imp 3406 80
all 3407
imp 3408 80
imp 94 3409
imp 3405 3410
all 3411
+ 114 121
spec 111 3220 387
spec 3412 3413 3414
spec 3398 3206 3415
mp 229 3416 387
= 3413 3206
= 225 1
imp 3419 3396
spec 96 3413 387
spec 3420 3206 3421
+ 5 3105
+ 1 3423
= 1 3152
= 3152 1
+ 3105 13
+ 113 215
+ 3428 3307
= 3429 1
+ 1 2910
+ 98 3431
+ 113 3230
= 3433 1
+ 98 2910
+ 1 3435
+ 113 2912
+ 5 3437
= 3438 8
+ 113 25
+ 17 114
= 3440 3441
+ 215 8
+ 5 395
= 3443 3444
all 3445
spec 34 98 387
spec 3446 5 3447
spec 3442 113 3448
refl 3436
law 3450
subst 3439 3435 3423 3449 3451
spec 3446 1 3447
spec 3325 2910 3453
subst 3434 3436 3424 3452 3454
+ 113 13
+ 98 3456
+ 215 3307
+ 113 3458
= 3459 114
= 3458 1
+ 1 388
+ 5 244
= 3463 8
refl 3462
law 3465
subst 3464 388 2910 2947 3466
all 3267
spec 34 113 387
spec 3468 1 3469
spec 3445 5 3470
subst 3461 3462 3431 3467 3471
refl 3457
law 3473
subst 3460 3456 3431 3472 3474
+ 3428 1
+ 113 395
= 3476 3477
= 400 3443
all 3479
spec 23 98 387
spec 3480 113 3481
spec 3478 13 3482
subst 3430 3457 3432 3475 3483
subst 3430 3432 3424 3455 3484
+ 3105 8
+ 3428 18
= 3487 3476
refl 3486
law 3489
subst 3488 8 13 3368 3490
= 3152 3372
spec 2945 98 2946
refl 3206
law 3494
subst 3492 247 3105 3493 3495
subst 3426 3486 3427 3491 3496
subst 3426 3427 3424 3485 3497
subst 3425 3206 3424 3498 3495
+ 1299 1229
+ 3234 1273
= 3501 1
+ 113 1229
+ 1 3503
+ 215 1273
+ 5 3505
= 3506 8
= 3505 1
+ 5 247
+ 17 216
= 3510 25
refl 3509
law 3512
subst 3511 247 3105 3493 3513
+ 215 25
+ 17 395
= 3515 3516
spec 3468 5 3469
spec 3517 98 3518
subst 3508 3509 3423 3514 3519
refl 3504
law 3521
subst 3507 3503 3423 3520 3522
+ 3234 1
= 3524 3444
spec 23 1 387
spec 22 113 3526
spec 3525 1229 3527
subst 3502 3504 3424 3523 3528
+ 1299 121
+ 3234 119
= 3531 3524
refl 3530
law 3533
subst 3532 121 1229 1302 3534
+ 1 119
= 225 3536
spec 2945 1 2946
refl 3413
law 3539
subst 3537 114 1299 3538 3540
subst 3419 3530 3500 3535 3541
subst 3419 3500 3424 3529 3542
subst 3419 3424 3206 3499 3543
mp 3418 3422 3544
mp 3386 3417 3545
mp 3183 3381 3546
mp 3156 3179 3547
intro 3548
gen 3549
gen 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 243 3149 3555
intro 3556
= 3151 225
imp 3558 80
all 3559
imp 3560 80
= 223 3150
imp 3562 80
all 3563
imp 3564 80
= 3195 3188
imp 3566 80
all 3567
imp 3568 80
imp 3203 3199
imp 3569 3570
spec 3412 3221 3414
spec 3571 3413 3572
= 3220 3221
imp 3233 3199
spec 96 3220 387
spec 3575 3221 3576
= 1 3150
subst 3578 3221 3231 3378 3375
subst 3233 3231 3221 3579 3303
mp 3574 3577 3580
mp 3565 3573 3581
+ 3152 1
= 3583 225
imp 3584 80
all 3585
imp 3586 80
+ 465 3019
= 3189 3588
imp 3589 80
all 3590
imp 3591 80
+ 3588 1
= 3593 5
imp 3594 80
all 3595
imp 3596 80
imp 3597 3203
imp 3592 3598
spec 3219 3206 3222
spec 3599 3413 3600
= 19 18
imp 3602 80
all 3603
imp 3604 80
+ 3019 1
= 3606 5
imp 3607 80
all 3608
imp 3609 80
= 3189 3159
imp 3611 80
all 3612
imp 3613 80
imp 3610 3614
imp 469 3615
+ 482 17
+ 3617 1
+ 484 5
= 3618 3619
imp 3620 80
all 3621
imp 3622 80
imp 94 3623
imp 488 3624
all 3625
+ 500 212
+ 3627 1
= 3628 98
imp 3629 80
all 3630
imp 3631 80
+ 3627 17
+ 3633 1
= 3634 121
imp 3635 80
all 3636
imp 3637 80
imp 94 3638
imp 3632 3639
all 3640
all 3641
spec 130 244 387
spec 3642 247 3643
spec 3626 8 3644
spec 3616 8 3645
mp 220 3646 387
spec 83 8 387
mp 3605 3647 3648
mp 3156 3601 3649
= 3206 3413
imp 3426 3597
spec 96 3206 387
spec 3652 3413 3653
= 1 225
subst 3655 3413 3424 3543 3540
subst 3426 3424 3413 3656 3498
mp 3651 3654 3657
mp 3587 3650 3658
mp 3561 3582 3659
intro 3660
gen 3661
gen 3662
gen 3663
gen 3664
gen 3665
gen 3666
mp 236 3557 3667
intro 3668
= 437 113
imp 3670 80
all 3671
imp 3672 80
s 282
+ 3674 1
= 3675 256
imp 3676 80
all 3677
imp 3678 80
imp 94 3679
imp 177 3680
imp 3673 3681
all 3682
s 212
+ 3684 1
= 3685 98
imp 3686 80
all 3687
imp 3688 80
s 887
+ 3690 1
= 3691 134
imp 3692 80
all 3693
imp 3694 80
imp 94 3695
imp 177 3696
imp 3689 3697
all 3698
all 3699
spec 189 17 387
spec 3700 5 3701
spec 3683 1 3702
spec 186 1 3703
mp 196 3704 387
mp 200 3705 387
mp 83 3706 3074
intro 3707
intro 3708
gen 3709
gen 3710
gen 3711
mp 211 3669 3712
intro 3713
* 167 17
+ 3715 1
= 3716 134
imp 3717 80
all 3718
imp 3719 80
= 179 3715
imp 3721 80
all 3722
imp 3723 80
s 278
+ 3725 1
* 436 98
= 3726 3727
imp 3728 80
all 3729
imp 3730 80
+ 3727 1
= 3732 5
imp 3733 80
all 3734
imp 3735 80
= 3726 5
imp 3737 80
all 3738
imp 3739 80
imp 3736 3740
imp 3731 3741
s 695
+ 3743 1
= 3744 17
imp 3745 80
all 3746
imp 3747 80
= 3744 5
imp 3749 80
all 3750
imp 3751 80
imp 94 3752
imp 3748 3753
all 3754
* 191 5
spec 111 201 387
spec 3755 3756 3757
spec 3742 61 3758
+ 132 45
+ 3760 1
= 3761 3715
imp 3762 80
all 3763
imp 3764 80
= 179 3760
imp 3766 80
all 3767
imp 3768 80
+ 278 45
= 3726 3770
imp 3771 80
all 3772
imp 3773 80
+ 3770 1
= 3775 5
imp 3776 80
all 3777
imp 3778 80
imp 3779 3740
imp 3774 3780
+ 134 45
spec 3755 3782 3757
spec 3781 3756 3783
= 201 3782
= 178 1
imp 3786 3740
spec 96 201 387
spec 3787 3782 3788
+ 45 312
= 1 3760
= 3760 1
+ 312 45
spec 1638 45 1639
+ 1 45
= 3760 3795
refl 3782
law 3797
subst 3796 134 312 1653 3798
subst 3792 3793 3790 3794 3799
subst 3791 3782 3790 3800 3798
s 312
+ 840 45
= 1 3803
= 3803 1
+ 312 0
s 3806
+ 840 0
s 3808
= 3809 2895
add0 312
law 3811
refl 3807
law 3813
subst 3810 3806 312 3812 3814
addS 312 0
law 3816
subst 3805 3807 3802 3815 3817
refl 3793
law 3819
subst 3804 3793 3802 3818 3820
= 178 2895
refl 201
law 3823
subst 3822 134 312 1653 3824
subst 3786 3802 3793 3821 3825
subst 3786 3793 3790 3794 3826
subst 3786 3790 3782 3801 3827
mp 3785 3789 3828
mp 3769 3784 3829
+ 132 17
+ 3831 1
= 3832 3715
imp 3833 80
all 3834
imp 3835 80
= 3761 3831
imp 3837 80
all 3838
imp 3839 80
+ 278 98
= 3775 3841
imp 3842 80
all 3843
imp 3844 80
+ 3841 1
= 3846 5
imp 3847 80
all 3848
imp 3849 80
imp 3850 3779
imp 3845 3851
+ 695 45
+ 3853 1
= 3854 17
imp 3855 80
all 3856
imp 3857 80
= 3854 5
imp 3859 80
all 3860
imp 3861 80
imp 94 3862
imp 3858 3863
all 3864
+ 134 5
spec 111 3782 387
spec 3865 3866 3867
spec 3852 3756 3868
= 133 132
imp 3870 80
all 3871
imp 3872 80
+ 278 1
= 3874 278
imp 3875 80
all 3876
imp 3877 80
+ 278 5
= 3775 3879
imp 3880 80
all 3881
imp 3882 80
imp 200 3883
imp 3878 3884
+ 695 1
= 3886 695
imp 3887 80
all 3888
imp 3889 80
+ 695 17
+ 3891 1
+ 695 5
= 3892 3893
imp 3894 80
all 3895
imp 3896 80
imp 94 3897
imp 3890 3898
all 3899
+ 710 1
= 3901 98
imp 3902 80
all 3903
imp 3904 80
+ 710 17
+ 3906 1
= 3907 121
imp 3908 80
all 3909
imp 3910 80
imp 94 3911
imp 3905 3912
all 3913
all 3914
spec 130 134 387
spec 3915 134 3916
spec 3900 45 3917
spec 3885 5 3918
spec 83 134 387
mp 3873 3919 3920
mp 177 3921 387
mp 3840 3869 3922
= 3866 3756
= 3831 1
imp 3925 3850
spec 96 3866 387
spec 3926 3756 3927
+ 5 312
= 1 3715
= 3715 1
+ 45 98
* 3932 5
+ 45 113
* 3934 17
= 3935 1
* 45 5
+ 3937 134
* 45 17
+ 3939 132
= 3940 1
+ 5 134
+ 17 132
= 3943 25
refl 3942
law 3945
subst 3944 134 312 1653 3946
+ 1 132
= 3940 3948
spec 47 5 387
refl 3938
law 3951
subst 3949 3937 5 3950 3952
subst 3941 3942 3929 3947 3953
* 3934 1
+ 46 331
= 3955 3956
+ 45 5
* 3958 1
+ 46 50
= 3959 3960
all 3961
spec 71 45 387
spec 3962 98 3963
spec 3957 5 3964
subst 3936 3938 3929 3954 3965
= 3715 313
= 167 1
+ 98 45
spec 1300 45 1301
+ 113 45
= 1 3971
= 3971 1
+ 98 0
s 3974
+ 113 0
s 3976
= 3977 2895
add0 98
law 3979
refl 3975
law 3981
subst 3978 3974 98 3980 3982
addS 98 0
law 3984
subst 3973 3975 191 3983 3985
refl 3969
law 3987
subst 3972 3969 191 3986 3988
subst 3968 3969 3932 3970 3989
refl 3756
law 3991
subst 3967 191 3932 3990 3992
subst 3931 3933 3929 3966 3993
subst 3930 3756 3929 3994 3992
+ 312 5
spec 1638 5 1639
= 3831 1227
refl 3866
law 3999
subst 3998 134 312 1653 4000
subst 3925 3996 3929 3997 4001
subst 3925 3929 3756 3995 4002
mp 3924 3928 4003
mp 3836 3923 4004
mp 3765 3830 4005
mp 3724 3759 4006
= 3732 256
imp 4008 80
all 4009
imp 4010 80
imp 107 4011
imp 3673 4012
= 3685 215
imp 4014 80
all 4015
imp 4016 80
* 3684 17
+ 4018 1
= 4019 252
imp 4020 80
all 4021
imp 4022 80
imp 94 4023
imp 4017 4024
all 4025
s 462
+ 4027 1
= 4028 98
imp 4029 80
all 4030
imp 4031 80
* 4027 17
+ 4033 1
= 4034 134
imp 4035 80
all 4036
imp 4037 80
imp 94 4038
imp 4032 4039
all 4040
all 4041
spec 143 191 387
spec 4042 17 4043
spec 4026 5 4044
spec 4013 1 4045
mp 172 4046 387
mp 94 4047 387
mp 3720 4007 4048
intro 4049
intro 4050
intro 4051
gen 4052
gen 4053
gen 4054
gen 4055
mp 190 3714 4056
intro 4057
mp 153 4058 426
intro 4059
= 395 113
imp 4061 80
all 4062
imp 4063 80
+ 244 1
= 4065 388
imp 4066 80
all 4067
imp 4068 80
imp 94 4069
imp 4064 4070
all 4071
= 3257 98
imp 4073 80
all 4074
imp 4075 80
+ 221 1
= 4077 121
imp 4078 80
all 4079
imp 4080 80
imp 94 4081
imp 4076 4082
all 4083
all 4084
spec 130 17 387
spec 4085 5 4086
spec 4072 1 4087
spec 127 1 4088
mp 103 4089 387
mp 83 4090 3074
intro 4091
gen 4092
gen 4093
gen 4094
mp 166 4060 4095
intro 4096
= 192 154
imp 4098 80
all 4099
imp 4100 80
spec 4099 1 387
+ 191 5
= 4103 2895
= 1 17
= 1 121
refl 25
law 4107
subst 4106 25 5 387 4108
refl 5
law 4110
subst 4105 5 25 4109 4111
= 4103 1
+ 45 1227
s 25
s 121
= 1 4116
= 4116 1
+ 1227 45
+ 1229 45
= 4120 1
+ 45 17
+ 1 4122
+ 5 173
+ 45 8
= 4124 4125
spec 34 1 387
spec 33 45 4127
spec 4126 17 4128
+ 17 45
+ 1 4130
+ 5 3969
= 4132 8
spec 1259 45 1260
refl 4131
law 4135
subst 4133 4130 4122 4134 4136
+ 1229 1
= 4138 3242
spec 22 17 3526
spec 4139 45 4140
subst 4121 4131 4123 4137 4141
subst 4121 4123 4114 4129 4142
s 1227
= 1 4120
+ 1227 0
s 4146
+ 1229 0
s 4148
= 4149 2895
add0 1227
law 4151
refl 4147
law 4153
subst 4150 4146 1227 4152 4154
addS 1227 0
law 4156
subst 4121 4147 4144 4155 4157
refl 4119
law 4159
subst 4145 4119 4144 4158 4160
= 4116 2895
refl 4115
law 4163
subst 4162 25 1227 1261 4164
subst 4118 4144 4119 4161 4165
subst 4118 4119 4114 4143 4166
subst 4117 4115 4114 4167 4164
+ 4122 1
+ 3932 5
= 4170 1
+ 45 25
+ 45 121
= 4173 173
refl 4172
law 4175
subst 4174 25 1227 1261 4176
+ 3932 1
+ 45 99
= 4178 4179
+ 3958 1
= 4181 4125
all 4182
spec 23 45 387
spec 4183 17 4184
spec 4180 1 4185
subst 4171 4172 4114 4177 4186
= 4103 13
= 191 1
= 1 3969
= 3969 1
+ 17 0
s 4192
= 3975 2895
add0 17
law 4195
refl 4193
law 4197
subst 4194 4192 17 4196 4198
addS 17 0
law 4200
subst 4191 4193 154 4199 4201
refl 4130
law 4203
subst 4190 4130 154 4202 4204
subst 4189 4130 4122 4134 4205
refl 155
law 4207
subst 4188 154 4122 4206 4208
subst 4113 4169 4114 4187 4209
subst 4113 4114 4115 4168 4210
subst 4104 25 5 4112 4211
mp 156 4102 4212
intro 4213
mp 4101 387 4214
intro 4215
gen 4216
mp 93 387 4217
intro 4218
dne 4219
intro 4220
gen 4221
gen 4222
mp 162 4097 4223
intro 4224
spec 116 1 387
+ 99 5
= 4227 18
= 389 99
= 388 98
imp 4229 4230
= 4065 8
= 244 5
imp 4232 4233
all 4234
spec 40 99 387
spec 4235 17 4236
spec 4231 5 4237
+ 388 17
= 4239 1
+ 1 1229
+ 119 5
= 1 4242
= 4242 1
+ 1273 5
= 4245 1
+ 5 1258
spec 32 98 3246
+ 17 388
= 4249 25
spec 1300 1 1301
refl 3242
law 4252
subst 4250 99 1258 4251 4253
+ 1273 1
= 4255 3441
spec 3284 98 3285
spec 4256 1 4257
subst 4246 3242 4247 4254 4258
subst 4246 4247 4241 4248 4259
= 4242 13
refl 145
law 4262
subst 4261 121 1229 1302 4263
subst 4244 4138 4241 4260 4264
subst 4243 145 4241 4265 4263
+ 1258 5
+ 2910 17
= 4268 1
+ 5 119
= 4270 8
refl 3296
law 4272
subst 4271 121 1229 1302 4273
+ 2910 1
= 4275 3324
spec 22 98 3526
spec 4276 5 4277
subst 4269 3296 4241 4274 4278
= 4239 1227
refl 4227
law 4281
subst 4280 99 1258 4251 4282
subst 4240 4267 4241 4279 4283
subst 4240 4241 145 4266 4284
subst 4240 145 18 387 4285
mp 4228 4238 4286
mp 100 4226 4287
intro 4288
mp 118 387 4289
intro 4290
gen 4291
mp 148 387 4292
intro 4293
dne 4294
intro 4295
gen 4296
gen 4297
gen 4298
mp 153 4225 4299
intro 4300
= 3874 132
imp 4302 80
all 4303
imp 4304 80
= 3886 278
imp 4306 80
all 4307
imp 4308 80
+ 312 331
+ 278 4310
= 4311 132
spec 4307 4310 387
+ 840 55
+ 695 4314
= 4315 320
= 1 215
= 1 221
refl 224
law 4319
subst 4318 224 113 387 4320
refl 113
law 4322
subst 4317 113 224 4321 4323
* 221 5
+ 840 4325
+ 695 4326
* 221 1
= 4327 4328
= 1 98
= 1 388
refl 99
law 4332
subst 4331 99 17 387 4333
refl 17
law 4335
subst 4330 17 99 4334 4336
= 4327 1
+ 312 1323
+ 865 4339
+ 55 4340
* 224 99
* 221 388
= 1 4343
= 4343 1
* 3234 1258
* 3236 2910
= 4347 1
+ 55 312
+ 865 1323
+ 4349 4350
+ 321 840
+ 848 1333
+ 4352 4353
= 4354 1
+ 312 4350
+ 55 4356
+ 840 4353
+ 321 4358
= 4359 2855
+ 840 1047
+ 848 1636
= 4361 4362
+ 1323 8
+ 5 1354
= 4364 4365
all 4366
spec 34 312 387
spec 4367 865 4368
spec 4363 1323 4369
refl 4357
law 4371
subst 4360 4356 4340 4370 4372
+ 4352 1
+ 321 1636
= 4374 4375
spec 2883 312 2884
spec 4376 4350 4377
subst 4355 4357 4341 4373 4378
* 5 1258
* 215 1258
+ 4380 4381
* 17 2910
* 212 2910
+ 4383 4384
= 4385 1
+ 4349 4381
+ 4352 4384
= 4388 4374
= 4384 1
+ 344 278
+ 612 695
= 4392 1
+ 865 278
+ 848 695
= 4395 1047
refl 4394
law 4397
subst 4396 278 1323 1460 4398
= 4392 1567
refl 4391
law 4401
subst 4400 344 865 1133 4402
subst 4393 4394 4350 4399 4403
spec 1248 98 1254
subst 4390 4391 4350 4404 4405
refl 4387
law 4407
subst 4389 4381 4350 4406 4408
+ 1 4384
= 4385 4410
= 4383 1
+ 50 312
+ 60 840
= 4414 1637
refl 4413
law 4416
subst 4415 50 55 2927 4417
* 98 8
+ 134 288
= 4419 4420
all 4421
spec 65 5 387
spec 4422 1 4423
spec 63 98 4424
subst 4412 4413 4349 4418 4425
refl 4382
law 4427
subst 4411 4380 4349 4426 4428
subst 4386 4387 4351 4409 4429
* 3236 1
+ 61 734
= 4431 4432
spec 2938 215 2939
spec 4433 1258 4434
subst 4348 4382 4351 4430 4435
subst 4348 4351 4341 4379 4436
* 3234 99
* 3236 388
= 4439 4431
refl 4438
law 4441
subst 4440 99 1258 4251 4442
* 1 388
= 4343 4444
refl 4342
law 4446
subst 4445 224 3234 3298 4447
subst 4345 4438 4346 4443 4448
subst 4345 4346 4341 4437 4449
subst 4344 4342 4341 4450 4447
+ 865 312
+ 55 4452
+ 1323 4453
+ 848 840
+ 321 4455
+ 1333 4456
= 4457 1
+ 1323 4452
+ 55 4459
+ 1333 4455
+ 321 4461
= 4462 2855
= 4461 1
+ 1323 312
+ 865 4465
+ 1333 840
+ 848 4467
= 4468 1047
spec 1386 312 1387
refl 4466
law 4471
subst 4469 4465 4339 4470 4472
+ 1333 1047
+ 848 1358
= 4474 4475
spec 1400 865 1401
spec 4476 312 4477
subst 4464 4466 4340 4473 4478
refl 4460
law 4480
subst 4463 4459 4340 4479 4481
+ 1333 2855
+ 321 1358
= 4483 4484
spec 1400 55 1401
spec 4485 4452 4486
subst 4458 4460 4341 4482 4487
* 224 1
+ 312 4489
+ 1323 4490
+ 1333 4326
= 4492 1358
= 4326 1
+ 55 865
+ 312 4495
+ 321 848
+ 840 4497
= 4498 1
+ 312 865
+ 55 4500
+ 840 848
+ 321 4502
= 4503 2855
spec 1638 865 1639
refl 4501
law 4506
subst 4504 4500 4452 4505 4507
+ 840 2855
= 4509 4375
spec 4367 55 4368
spec 4510 865 4511
subst 4499 4501 4453 4508 4512
= 4326 1636
= 4325 1
* 3234 1
* 3236 5
= 4517 1
+ 50 344
+ 60 612
= 4520 1
+ 55 344
+ 321 612
= 4523 2855
refl 4522
law 4525
subst 4524 344 865 1133 4526
= 4520 1137
refl 4519
law 4529
subst 4528 50 55 2927 4530
subst 4521 4522 4495 4527 4531
spec 4433 1 4434
subst 4518 4519 4495 4532 4533
= 4325 55
refl 4489
law 4536
subst 4535 224 3234 3298 4537
subst 4515 4516 4495 4534 4538
refl 4490
law 4540
subst 4514 4489 4495 4539 4541
subst 4494 4496 4453 4513 4542
refl 4491
law 4544
subst 4493 4490 4453 4543 4545
+ 1 4326
= 4327 4547
+ 278 4490
refl 4549
law 4550
subst 4548 278 1323 1460 4551
subst 4338 4491 4454 4546 4552
subst 4338 4454 4341 4488 4553
subst 4338 4341 4342 4451 4554
subst 4329 99 17 4337 4555
subst 4316 224 113 4324 4556
mp 4312 4313 4557
intro 4558
mp 4309 387 4559
intro 4560
gen 4561
mp 102 387 4562
intro 4563
dne 4564
mp 4305 387 4565
intro 4566
gen 4567
mp 117 387 4568
intro 4569
dne 4570
intro 4571
intro 4572
gen 4573
gen 4574
gen 4575
gen 4576
mp 144 4301 4577
intro 4578
+ 474 1
= 4580 119
imp 4581 80
all 4582
imp 4583 80
+ 212 113
+ 4585 1
= 4586 474
imp 4587 80
all 4588
imp 4589 80
+ 474 8
= 4591 119
spec 4588 8 387
+ 4585 18
= 4594 1258
= 4594 4077
= 4594 1
+ 98 215
+ 5 4598
+ 1 4599
+ 224 99
+ 221 388
= 1 4602
= 4602 1
+ 3234 1258
+ 3236 2910
= 4606 1
+ 1 4598
+ 5 4608
spec 32 4598 3246
+ 215 1258
+ 5 4611
+ 212 2910
+ 17 4613
= 4614 25
= 4613 1
+ 1 474
+ 5 4585
= 4618 8
spec 3259 98 3260
refl 4617
law 4621
subst 4619 474 4598 4620 4622
spec 3267 98 3274
subst 4616 4617 4608 4623 4624
refl 4612
law 4626
subst 4615 4611 4608 4625 4627
spec 3282 1258 3286
subst 4607 4612 4609 4628 4629
subst 4607 4609 4600 4610 4630
+ 3234 99
+ 3236 388
= 4633 3280
refl 4632
law 4635
subst 4634 99 1258 4251 4636
= 4602 3462
refl 4601
law 4639
subst 4638 224 3234 3298 4640
subst 4604 4632 4605 4637 4641
subst 4604 4605 4600 4631 4642
subst 4603 4601 4600 4643 4640
+ 4598 13
+ 113 212
+ 4646 3307
= 4647 1
+ 98 3310
+ 113 3312
= 4650 1
+ 98 3234
+ 1 4652
+ 113 3236
+ 5 4654
= 4655 8
spec 3442 215 3448
refl 4653
law 4658
subst 4656 4652 4599 4657 4659
spec 3325 3234 3453
subst 4651 4653 4600 4660 4661
+ 98 3336
+ 113 3338
= 4664 114
refl 4663
law 4666
subst 4665 3336 3310 3349 4667
+ 4646 1
+ 113 3257
= 4669 4670
spec 3480 215 3481
spec 4671 13 4672
subst 4648 4663 4649 4668 4673
subst 4648 4649 4600 4662 4674
+ 4598 8
+ 4646 18
= 4677 4669
refl 4676
law 4679
subst 4678 8 13 3368 4680
= 4594 3372
refl 4591
law 4683
subst 4682 474 4598 4620 4684
subst 4597 4676 4645 4681 4685
subst 4597 4645 4600 4675 4686
subst 4597 4600 4601 4644 4687
subst 4596 99 17 4337 4688
subst 4595 224 113 4324 4689
mp 4592 4593 4690
intro 4691
mp 4590 387 4692
intro 4693
gen 4694
mp 102 387 4695
intro 4696
dne 4697
mp 4584 387 4698
intro 4699
gen 4700
mp 117 387 4701
intro 4702
dne 4703
intro 4704
intro 4705
gen 4706
gen 4707
gen 4708
gen 4709
mp 131 4579 4710
intro 4711
= 114 17
imp 4713 80
all 4714
imp 4715 80
= 395 98
imp 4717 80
all 4718
imp 4719 80
= 3323 17
spec 4718 8 387
+ 215 18
= 4723 1
= 4723 13
= 1 113
= 1 244
refl 388
law 4728
subst 4727 388 98 387 4729
refl 98
law 4731
subst 4726 98 388 4730 4732
+ 244 5
= 1 4734
= 4734 1
+ 2912 5
= 4737 1
+ 5 1299
spec 32 113 3246
+ 17 224
= 4741 25
refl 3324
law 4743
subst 4742 114 1299 3538 4744
+ 2912 1
= 4746 3516
spec 3284 113 3285
spec 4747 1 4748
subst 4738 3324 4739 4745 4749
subst 4738 4739 3431 4740 4750
= 4734 13
refl 389
law 4753
subst 4752 388 2910 2947 4754
subst 4736 4275 3431 4751 4755
subst 4735 389 3431 4756 4754
= 4723 395
refl 3323
law 4759
subst 4758 8 13 3368 4760
subst 4724 3456 3431 3472 4761
subst 4724 3431 389 4757 4762
subst 4725 388 98 4733 4763
subst 4724 99 17 4337 4764
mp 4721 4722 4765
intro 4766
mp 4720 387 4767
intro 4768
gen 4769
mp 102 387 4770
intro 4771
dne 4772
mp 4716 387 4773
intro 4774
gen 4775
mp 102 387 4776
intro 4777
dne 4778
intro 4779
intro 4780
gen 4781
gen 4782
gen 4783
mp 112 4712 4784
intro 4785
+ 5 0
= 4787 1
spec 92 0 387
= 4192 1
add0 5
law 4791
subst 4790 5 1 387 4792
mp 4788 4789 4793
intro 4794
intro 4795
gen 4796
gen 4797
mp 97 4786 4798
intro 4799
spec 86 1 387
spec 3 1 387
mp 3 4801 4802
intro 4803
gen 4804
mp 89 4800 4805
intro 4806
+ 1 0
= 4808 1
spec 81 0 387
add0 1
law 4811
mp 4809 4810 4812
intro 4813
gen 4814
mp 84 4807 4815
intro 4816
* 60 2895
* 5 2895
* 17 4819
= 4818 4820
imp 75 4821
all 4822
* 50 0
* 1 0
* 5 4825
= 4824 4826
ind 75
* 60 0
= 4829 1
= 0 1
* 5 0
* 17 0
= 4833 61
= 1 4832
mul0 1
law 4836
refl 4825
law 4838
subst 4835 4825 0 4837 4839
refl 4832
law 4841
subst 4834 0 4825 4840 4842
= 1 4833
mul0 5
law 4845
subst 4844 4832 0 4846 4842
subst 4831 4832 4826 4843 4847
mul0 50
law 4849
subst 4830 0 4826 4848 4850
mp 4827 4828 4851
* 705 6
= 4853 1
+ 73 60
* 705 5
+ 4856 705
= 4857 1
+ 74 60
* 98 60
+ 4860 705
= 4861 1
+ 50 5
* 17 4863
+ 60 17
* 98 4865
= 4866 288
* 17 6
= 1 4868
mulS 5 1
law 4870
refl 4819
law 4872
subst 4869 4819 4863 4871 4873
refl 4864
law 4875
subst 4867 4863 4819 4874 4876
= 1 4866
+ 60 1
* 98 4879
+ 4860 288
= 4880 4881
* 113 8
+ 256 331
= 4883 4884
all 4885
spec 65 17 387
spec 4886 50 4887
spec 4882 5 4888
subst 4878 4864 4859 4889 4876
subst 4862 4864 4820 4877 4890
+ 1 705
= 4857 4892
refl 4855
law 4894
subst 4893 73 74 387 4895
subst 4858 4859 4820 4891 4896
mulS 60 1
law 4898
subst 4854 4855 4820 4897 4899
intro 4900
gen 4901
mp 4823 4852 4902
gen 4903
gen 4904
mp 78 4817 4905
intro 4906
* 3019 5
= 4908 1
* 1 18
* 5 3019
= 4911 1
+ 313 55
+ 312 321
= 4914 1
+ 61 55
+ 134 321
+ 134 1
= 4917 4918
spec 57 1 387
spec 56 5 4920
refl 4916
law 4922
subst 4919 55 50 4921 4923
+ 1 321
= 4914 4925
spec 56 17 4920
refl 4913
law 4928
subst 4926 313 61 4927 4929
subst 4915 4916 68 4924 4930
* 5 99
+ 312 50
= 4932 4933
spec 65 1 387
spec 64 17 4935
spec 4934 5 4936
subst 4912 4913 68 4931 4937
* 1 3019
= 3020 4939
spec 57 18 387
spec 4940 1 4941
subst 4909 4910 68 4938 4942
gen 4943
gen 4944
gen 4945
mp 72 4907 4946
intro 4947
+ 5 2895
* 17 4949
* 17 2895
+ 60 4951
= 4950 4952
imp 63 4953
all 4954
* 5 4808
+ 50 4832
= 4956 4957
ind 63
* 17 4787
= 4960 1
= 60 1
+ 50 0
+ 60 0
= 4964 4879
refl 4963
law 4966
subst 4965 0 4832 4847 4967
= 1 4964
add0 50
law 4970
subst 4969 4963 50 4971 4967
subst 4962 4963 4957 4968 4972
= 4960 61
refl 4956
law 4975
subst 4974 4808 1 4812 4976
subst 4961 50 4957 4973 4977
mp 4958 4959 4978
+ 17 6
* 98 4980
= 4981 1
* 17 9
s 18
* 98 4984
= 4985 1
+ 59 17
* 98 18
+ 4988 98
= 4989 1
+ 62 17
+ 705 134
+ 4992 98
= 4993 1
+ 61 17
+ 60 4995
+ 134 98
+ 705 4997
+ 705 1
= 4998 4999
* 98 6
= 1 5001
mulS 17 1
law 5003
refl 4951
law 5005
subst 5002 4951 4995 5004 5006
refl 4996
law 5008
subst 5000 4995 4951 5007 5009
+ 4992 1
+ 705 4918
= 5011 5012
+ 281 5
+ 5014 1
+ 281 8
= 5015 5016
all 5017
spec 23 60 387
spec 5018 61 5019
spec 5013 17 5020
subst 4994 4996 4952 5010 5021
= 4989 1258
refl 4987
law 5024
subst 5023 59 62 387 5025
subst 4990 4991 4952 5022 5026
mulS 17 8
law 5028
subst 4986 4987 4952 5027 5029
= 4981 288
addS 5 1
law 5032
refl 4950
law 5034
subst 5031 4949 9 5033 5035
subst 4982 4983 4952 5030 5036
intro 5037
gen 5038
mp 4955 4979 5039
gen 5040
gen 5041
mp 66 4948 5042
intro 5043
* 2895 5
= 4819 5045
imp 56 5046
all 5047
= 4825 42
ind 56
= 4832 1
* 0 5
= 1 5052
spec 43 1 387
refl 42
law 5055
subst 5053 42 0 5054 5056
subst 5051 0 42 5057 4837
mp 5049 5050 5058
= 4868 1
= 4865 1
+ 55 5
* 6 17
= 1 5063
spec 53 1 387
spec 52 5 5065
refl 5045
law 5067
subst 5064 5045 5062 5066 5068
= 4865 1227
refl 4863
law 5071
subst 5070 50 55 387 5072
subst 5061 5062 5045 5069 5073
subst 5060 4863 5045 5074 4871
intro 5075
gen 5076
mp 5048 5059 5077
gen 5078
mp 58 5044 5079
intro 5080
* 6 2895
+ 4819 2895
= 5082 5083
imp 52 5084
all 5085
* 2895 0
+ 4825 0
= 5087 5088
ind 52
* 6 0
= 5091 1
+ 4832 0
= 1 5093
add0 4825
law 5095
refl 5088
law 5097
subst 5094 5088 4825 5096 5098
subst 4831 4825 5088 5099 4840
mul0 2895
law 5101
subst 5092 0 5088 5100 5102
mp 5089 5090 5103
* 154 6
= 5105 1
+ 49 6
* 154 5
+ 5108 154
= 5109 1
+ 51 6
+ 60 5
+ 5112 154
= 5113 1
+ 51 5
s 5115
+ 5112 17
s 5117
= 5118 1
+ 4863 1
s 5120
+ 4865 5
s 5122
= 5123 1
+ 4863 2895
+ 4865 6
+ 1 6
= 5126 5127
refl 5125
law 5129
subst 5128 4863 4819 4874 5130
= 1 5126
addS 4863 1
law 5133
subst 5132 5125 5121 5134 5130
subst 5124 5125 5083 5131 5135
= 5118 2895
+ 5112 1
+ 4879 5
= 5138 5139
+ 705 5
+ 5141 1
+ 4999 5
= 5142 5143
all 5144
spec 29 50 387
spec 5145 1 5146
spec 5140 5 5147
refl 5116
law 5149
subst 5137 5115 5120 5148 5150
subst 5119 5121 5083 5136 5151
addS 51 5
law 5153
subst 5114 5116 5083 5152 5154
+ 1 154
= 5109 5156
refl 5107
law 5158
subst 5157 49 51 387 5159
subst 5110 5111 5083 5155 5160
mulS 6 1
law 5162
subst 5106 5107 5083 5161 5163
intro 5164
gen 5165
mp 5086 5104 5166
gen 5167
mp 54 5081 5168
intro 5169
* 45 2895
= 5171 2895
imp 47 5172
all 5173
* 45 0
= 5175 0
ind 47
mul0 45
law 5178
mp 5176 5177 5179
* 45 6
= 5181 1
+ 46 45
+ 3937 45
= 5184 1
+ 46 0
s 5186
+ 3937 0
s 5188
= 5189 1
s 46
s 3937
= 5192 2895
refl 5191
law 5194
subst 5193 46 1 387 5195
= 5189 2895
add0 46
law 5198
refl 5187
law 5200
subst 5197 5186 46 5199 5201
subst 5190 5191 2895 5196 5202
addS 46 0
law 5204
subst 5185 5187 2895 5203 5205
mulS 45 1
law 5207
subst 5182 5183 2895 5206 5208
intro 5209
gen 5210
mp 5174 5180 5211
mp 48 5170 5212
intro 5213
* 0 2895
= 5215 0
imp 43 5216
all 5217
* 0 0
= 5219 0
ind 43
mul0 0
law 5222
mp 5220 5221 5223
* 0 6
= 5225 1
+ 42 0
+ 5052 0
= 5228 1
add0 42
law 5230
subst 5229 42 0 387 5231
mulS 0 1
law 5233
subst 5226 5227 0 5232 5234
intro 5235
gen 5236
mp 5218 5224 5237
mp 44 5214 5238
intro 5239
+ 17 2895
= 5241 4949
imp 5242 37
imp 38 5243
all 5244
= 4787 4808
imp 5246 90
ind 38
= 17 1
subst 4790 4808 1 4812 387
= 1 4192
refl 4787
law 5252
subst 5251 4787 5 4792 5253
subst 5249 4787 1 5250 5254
intro 5255
mp 5247 5248 5256
= 4115 9
inj 25 8
law 5259
+ 98 6
= 5261 1
subst 5262 4949 9 5033 387
= 1 5261
addS 17 1
law 5265
refl 5241
law 5267
subst 5264 5241 4115 5266 5268
subst 4118 5241 9 5263 5269
mp 5258 5260 5270
mp 36 387 5271
intro 5272
intro 5273
gen 5274
mp 5245 5257 5275
gen 5276
gen 5277
mp 41 5240 5278
intro 5279
+ 98 18
= 5281 1
+ 3019 5
= 5283 1
+ 3307 1
+ 3103 1
= 5286 3321
spec 3284 17 3285
spec 5287 1 5288
= 5283 13
spec 1259 5 1260
refl 19
law 5292
subst 5290 18 3307 5291 5293
subst 5284 5285 31 5289 5294
= 1 5283
= 3606 3320
spec 3357 5 3358
spec 5297 1 5298
subst 5296 19 20 5299 5293
subst 5282 19 31 5295 5300
gen 5301
gen 5302
gen 5303
mp 35 5280 5304
intro 5305
+ 17 13
+ 121 17
= 1 5308
spec 3357 1 3358
spec 3283 5 5310
refl 26
law 5312
subst 5309 26 5307 5311 5313
= 5281 99
refl 20
law 5316
subst 5315 8 13 3368 5317
subst 5282 5307 26 5314 5318
subst 5284 20 26 5319 5299
gen 5320
gen 5321
gen 5322
mp 30 5306 5323
intro 5324
+ 18 2895
+ 17 4949
= 5326 5327
imp 21 5328
all 5329
+ 8 0
+ 5 4808
= 5331 5332
ind 21
+ 18 0
= 5335 1
= 18 25
= 1 4787
refl 4808
law 5339
subst 5338 4808 1 4812 5340
refl 8
law 5342
subst 5337 1 4808 5341 5343
add0 8
law 5345
subst 5336 8 5332 5344 5346
mp 5333 5334 5347
+ 3019 6
= 5349 1
s 19
s 5283
= 5352 1
s 20
s 5281
= 5355 1
+ 17 9
+ 98 4984
= 5358 99
= 1 4980
refl 4949
law 5361
subst 5360 4949 9 5033 5362
refl 5357
law 5364
subst 5359 9 4949 5363 5365
= 1 5358
addS 17 8
law 5368
subst 5367 5357 5354 5369 5365
subst 5356 5357 5327 5366 5370
= 5352 2895
refl 5351
law 5373
subst 5372 19 20 387 5374
subst 5353 5354 5327 5371 5375
addS 18 1
law 5377
subst 5350 5351 5327 5376 5378
intro 5379
gen 5380
mp 5330 5348 5381
gen 5382
gen 5383
mp 24 5325 5384
intro 5385
+ 2895 5
= 4949 5387
imp 14 5388
all 5389
= 4808 2
ind 14
+ 0 5
= 1 5393
refl 2
law 5395
subst 5394 2 1 4802 5396
subst 4788 1 2 5397 4812
mp 5391 5392 5398
= 4980 1
= 4984 1
s 13
+ 6 17
= 1 5403
spec 11 1 387
spec 10 5 5405
refl 5387
law 5407
subst 5404 5387 5402 5406 5408
= 4984 2895
refl 9
law 5411
subst 5410 8 13 387 5412
subst 5401 5402 5387 5409 5413
subst 5400 9 5387 5414 5033
intro 5415
gen 5416
mp 5390 5399 5417
gen 5418
mp 16 5386 5419
intro 5420
+ 6 2895
s 4949
= 5422 5423
imp 10 5424
all 5425
+ 2895 0
s 4808
= 5427 5428
ind 10
+ 6 0
= 5431 1
= 6 2895
refl 2895
law 5434
subst 5433 1 4808 5341 5435
add0 2895
law 5437
subst 5432 2895 5428 5436 5438
mp 5429 5430 5439
+ 154 6
= 5441 1
s 7
+ 154 5
s 5444
= 5445 1
s 9
s 4984
= 5448 2895
refl 5447
law 5450
subst 5449 9 4949 5363 5451
= 5445 2895
refl 5443
law 5454
subst 5453 7 9 387 5455
subst 5446 5447 5423 5452 5456
addS 6 1
law 5458
subst 5442 5443 5423 5457 5459
intro 5460
gen 5461
mp 5426 5440 5462
gen 5463
mp 12 5421 5464
intro 5465
+ 0 2895
= 5467 2895
imp 3 5468
all 5469
+ 0 0
= 5471 0
ind 3
add0 0
law 5474
mp 5472 5473 5475
+ 0 6
= 5477 1
s 2
s 5393
= 5480 2895
refl 5479
law 5482
subst 5481 2 1 387 5483
addS 0 1
law 5485
subst 5478 5479 2895 5484 5486
intro 5487
gen 5488
mp 5470 5476 5489
mp 4 5466 5490"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n1 * n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False) → ((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False) → ((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (n0 + n3)) + n5) = (n1 + n2)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ ((n0 * n4) + (n3 * n4))) + n5) = ((n1 * n4) + (n2 * n4))) → False)) → False)))))))) → (((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) = ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) = ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n2) + (n1 * n3)) = ((n2 * n0) + (n3 * n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 * n2) + (n0 * n3)) = ((n3 * n0) + (n2 * n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * (n2 + n4)) + (n1 * (n3 + n5))) = (((n0 * n2) + (n1 * n3)) + ((n0 * n4) + (n1 * n5)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 * (n2 + n4)) + (n0 * (n3 + n5))) = (((n1 * n2) + (n0 * n3)) + ((n1 * n4) + (n0 * n5)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2))) → (∃ n3 : Nat, ((n0 + n3) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n1 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2))) → (∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4)))) → (∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (n0 + n3)) + n5) = (n1 + n2))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ ((n0 * n4) + (n3 * n4))) + n5) = ((n1 * n4) + (n2 * n4))))))))))) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) = ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) = ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n2) + (n1 * n3)) = ((n2 * n0) + (n3 * n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 * n2) + (n0 * n3)) = ((n3 * n0) + (n2 * n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * (n2 + n4)) + (n1 * (n3 + n5))) = (((n0 * n2) + (n1 * n3)) + ((n0 * n4) + (n1 * n5)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 * (n2 + n4)) + (n0 * (n3 + n5))) = (((n1 * n2) + (n0 * n3)) + ((n1 * n4) + (n0 * n5)))))))))))))))))))))) :=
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
