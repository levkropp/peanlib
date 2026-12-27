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
  peanis_table% "v n1
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 3
= 2 10
imp 11 5
all 12
imp 13 5
z
s 15
= 1 16
imp 14 17
imp 8 18
all 19
= 2 9
imp 21 5
all 22
imp 23 5
imp 24 17
imp 8 25
all 26
imp 20 27
imp 27 20
imp 29 5
imp 28 30
imp 31 5
all 32
all 33"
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
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
* 124 17
+ 130 1
* 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 1 0
imp 168 86
s 1
= 5 170
imp 171 86
all 172
imp 173 86
imp 169 174
all 175
imp 105 86
= 8 17
imp 178 86
all 179
imp 180 86
imp 177 181
all 182
all 183
imp 101 86
= 154 5
imp 186 86
all 187
imp 188 86
imp 185 189
imp 105 190
all 191
all 192
imp 181 101
imp 105 194
all 195
all 196
= 56 109
imp 198 86
all 199
imp 200 86
= 56 17
imp 202 86
all 203
imp 204 86
= 1 51
imp 205 206
imp 201 207
all 208
imp 201 206
imp 205 210
all 211
imp 209 212
all 213
all 214
= 8 0
imp 216 86
all 217
imp 218 86
imp 219 168
all 220
* 109 1
= 222 17
imp 223 86
all 224
imp 225 86
= 222 18
imp 227 86
all 228
imp 229 86
= 222 5
imp 231 86
all 232
imp 233 86
imp 230 234
imp 226 235
all 236
all 237
all 238
imp 230 226
imp 234 240
all 241
all 242
all 243
+ 17 132
+ 0 222
= 245 246
imp 247 86
all 248
imp 249 86
imp 250 86
all 251
imp 252 86
= 67 5
imp 254 86
all 255
imp 256 86
imp 253 257
all 258
all 259
v n5
* 261 5
+ 124 262
* 261 1
+ 109 264
= 263 265
imp 266 86
all 267
imp 268 86
imp 269 86
all 270
imp 271 86
+ 109 262
+ 17 264
= 273 274
imp 275 86
all 276
imp 277 86
imp 278 86
all 279
imp 280 86
= 263 274
imp 282 86
all 283
imp 284 86
imp 285 86
all 286
imp 287 86
imp 281 288
imp 272 289
all 290
all 291
all 292
all 293
* 124 5
+ 109 295
* 124 1
+ 17 297
= 296 298
imp 299 86
all 300
imp 301 86
imp 302 86
all 303
imp 304 86
+ 17 295
+ 109 297
= 306 307
imp 308 86
all 309
imp 310 86
imp 311 86
all 312
imp 313 86
imp 305 314
all 315
all 316
all 317
= 297 109
imp 319 86
all 320
imp 321 86
imp 305 281
imp 322 323
all 324
all 325
all 326
all 327
imp 257 253
all 329
all 330
= 56 124
imp 332 86
all 333
imp 334 86
imp 335 206
imp 201 336
all 337
imp 205 336
all 339
imp 338 340
imp 305 341
all 342
all 343
all 344
imp 335 210
all 346
imp 335 207
all 348
imp 347 349
imp 349 347
imp 351 86
imp 350 352
imp 353 86
imp 305 354
all 355
all 356
all 357
+ 17 109
= 56 359
imp 360 86
all 361
imp 362 86
imp 363 206
imp 201 364
all 365
imp 366 209
imp 209 366
imp 368 86
imp 367 369
imp 370 86
all 371
all 372
+ 17 124
= 56 374
imp 375 86
all 376
imp 377 86
imp 378 206
imp 335 379
all 380
imp 381 349
imp 349 381
imp 383 86
imp 382 384
imp 385 86
hyp
spec 372 5 387
spec 386 1 388
gen 389
gen 390
intro 391
+ 359 132
+ 17 222
= 393 394
imp 395 86
all 396
imp 397 86
imp 398 86
all 399
imp 400 86
+ 109 124
+ 402 295
= 403 298
imp 404 86
all 405
imp 406 86
imp 407 86
all 408
imp 409 86
= 56 402
imp 411 86
all 412
imp 413 86
imp 414 206
imp 335 415
all 416
imp 417 349
imp 349 417
imp 419 86
imp 418 420
imp 421 86
imp 410 422
= 56 261
imp 424 86
all 425
imp 426 86
imp 427 210
all 428
imp 427 207
all 430
imp 429 431
imp 431 429
imp 433 86
imp 432 434
imp 435 86
imp 281 436
all 437
spec 357 5 387
spec 438 13 439
spec 423 1 440
+ 5 17
* 17 0
+ 442 443
+ 5 67
= 444 445
imp 446 86
all 447
imp 448 86
spec 399 0 387
* 5 0
+ 13 451
* 5 51
+ 1 453
= 452 454
spec 447 51 387
= 444 1
* 17 51
+ 5 458
= 1 459
= 459 8
spec 53 5 387
refl 454
law 463
subst 461 453 5 462 464
subst 460 454 13 465 464
+ 13 0
add0 13
law 468
+ 442 1
= 444 470
mul0 5
law 472
refl 452
law 474
subst 471 451 0 473 475
subst 457 467 13 469 476
subst 457 13 454 466 477
mp 455 456 478
intro 479
mp 449 450 480
intro 481
mp 401 441 482
gen 483
gen 484
mp 373 392 485
intro 486
spec 214 1 387
spec 213 17 488
imp 427 206
imp 335 490
all 491
imp 205 490
all 493
imp 492 494
imp 288 495
v n6
* 497 5
+ 109 498
* 497 1
+ 17 500
= 499 501
imp 502 86
all 503
imp 504 86
imp 505 86
all 506
imp 507 86
= 56 497
imp 509 86
all 510
imp 511 86
imp 512 206
imp 201 513
all 514
imp 205 513
all 516
imp 515 517
imp 508 518
all 519
spec 344 17 387
spec 520 5 521
spec 496 1 522
mp 305 523 387
imp 431 494
spec 214 17 387
spec 525 5 526
mp 347 527 387
mp 338 524 528
mp 340 489 529
intro 530
mp 350 387 531
imp 349 340
spec 214 5 387
spec 533 17 534
imp 201 490
all 536
imp 537 494
imp 281 538
spec 520 1 521
spec 539 5 540
+ 17 262
+ 124 264
= 542 543
imp 544 86
all 545
imp 546 86
imp 547 86
all 548
imp 549 86
imp 288 550
+ 17 498
+ 109 500
= 552 553
imp 554 86
all 555
imp 556 86
imp 557 86
all 558
imp 559 86
imp 508 560
all 561
spec 317 17 387
spec 562 5 563
spec 551 1 564
mp 305 565 387
mp 314 541 566
spec 525 1 526
mp 349 568 387
mp 340 567 569
mp 338 535 570
intro 571
mp 351 532 572
intro 573
intro 574
gen 575
gen 576
gen 577
mp 358 487 578
intro 579
spec 491 1 387
+ 124 66
+ 0 67
= 582 583
imp 584 86
all 585
imp 586 86
imp 587 86
all 588
imp 589 86
spec 259 1 387
spec 258 17 591
+ 109 66
= 593 583
imp 594 86
all 595
imp 596 86
imp 597 86
all 598
imp 599 86
+ 109 67
= 582 601
imp 602 86
all 603
imp 604 86
imp 605 86
all 606
imp 607 86
+ 261 132
+ 124 222
= 609 610
imp 611 86
all 612
imp 613 86
imp 614 86
all 615
imp 616 86
+ 124 132
= 618 394
imp 619 86
all 620
imp 621 86
imp 622 86
all 623
imp 624 86
= 609 394
imp 626 86
all 627
imp 628 86
imp 629 86
all 630
imp 631 86
imp 625 632
imp 617 633
+ 497 295
= 635 307
imp 636 86
all 637
imp 638 86
imp 639 86
all 640
imp 641 86
= 635 298
imp 643 86
all 644
imp 645 86
imp 646 86
all 647
imp 648 86
imp 305 649
imp 642 650
all 651
spec 293 1 387
spec 292 17 653
spec 652 5 654
spec 634 0 655
+ 124 67
= 593 657
imp 658 86
all 659
imp 660 86
imp 661 86
all 662
imp 663 86
= 245 610
imp 665 86
all 666
imp 667 86
imp 668 86
all 669
imp 670 86
imp 625 671
spec 317 1 387
spec 316 5 673
spec 672 17 674
= 273 543
imp 676 86
all 677
imp 678 86
imp 679 86
all 680
imp 681 86
= 67 261
imp 683 86
all 684
imp 685 86
+ 124 498
= 687 501
imp 688 86
all 689
imp 690 86
imp 691 86
all 692
imp 693 86
imp 694 625
imp 686 695
= 222 497
imp 697 86
all 698
imp 699 86
v n7
* 701 5
+ 109 702
* 701 1
+ 17 704
= 703 705
imp 706 86
all 707
imp 708 86
imp 709 86
all 710
imp 711 86
imp 712 305
imp 700 713
all 714
spec 327 1 387
spec 326 109 716
spec 715 5 717
spec 696 17 718
mp 335 719 387
+ 261 498
= 721 501
imp 722 86
all 723
imp 724 86
imp 725 86
all 726
imp 727 86
+ 261 500
= 552 729
imp 730 86
all 731
imp 732 86
imp 733 86
all 734
imp 735 86
imp 728 736
+ 17 702
+ 109 704
= 738 739
imp 740 86
all 741
imp 742 86
imp 743 86
all 744
imp 745 86
imp 712 746
all 747
spec 317 109 387
spec 748 17 749
spec 737 5 750
mp 272 751 387
mp 682 720 752
mp 664 675 753
mp 608 656 754
spec 330 1 387
spec 329 5 756
mp 205 757 387
mp 600 755 758
mp 590 592 759
mp 201 581 760
mp 335 761 387
intro 762
intro 763
gen 764
intro 765
intro 766
gen 767
gen 768
gen 769
mp 345 580 770
intro 771
+ 0 297
= 296 773
imp 774 86
all 775
imp 776 86
imp 777 86
all 778
imp 779 86
* 109 0
+ 17 781
= 782 246
imp 783 86
all 784
imp 785 86
spec 778 0 387
+ 5 443
= 788 583
spec 784 1 387
= 782 1
= 17 1
= 132 1
* 1 17
+ 0 132
= 1 795
= 795 1
+ 0 794
spec 3 794 387
= 795 2
* 1 109
= 222 801
spec 63 17 387
spec 802 1 803
refl 583
law 805
subst 800 67 794 804 806
subst 797 798 794 799 807
subst 796 583 794 808 806
subst 793 794 583 809 804
= 1 132
refl 67
law 812
subst 811 67 5 387 813
subst 792 67 583 810 814
+ 5 0
add0 5
law 817
= 782 25
mul0 17
law 820
refl 788
law 822
subst 819 443 0 821 823
subst 791 816 5 818 824
subst 791 5 583 815 825
mp 789 790 826
intro 827
mp 786 787 828
intro 829
mp 780 387 830
intro 831
gen 832
mp 256 387 833
intro 834
dne 835
intro 836
gen 837
gen 838
mp 331 772 839
intro 840
= 687 553
imp 842 86
all 843
imp 844 86
imp 845 86
all 846
imp 847 86
+ 261 702
+ 124 704
= 849 850
imp 851 86
all 852
imp 853 86
imp 854 86
all 855
imp 856 86
v n8
* 858 5
+ 497 859
* 858 1
+ 261 861
= 860 862
imp 863 86
all 864
imp 865 86
imp 866 86
all 867
imp 868 86
* 109 17
* 701 870
+ 261 871
= 872 850
imp 873 86
all 874
imp 875 86
spec 867 66 387
* 497 66
+ 124 878
* 497 67
+ 109 880
= 879 881
spec 874 67 387
= 872 1
* 497 17
* 885 5
+ 124 886
* 701 109
* 888 17
+ 261 889
= 890 1
+ 261 885
= 892 1
= 687 1
* 885 1
+ 109 895
* 888 5
+ 124 897
= 898 1
* 17 497
* 1 900
+ 901 109
* 701 132
+ 124 903
= 1 904
= 904 1
+ 109 901
+ 1 124
= 125 908
spec 15 109 387
spec 909 901 910
= 904 125
= 903 1
* 497 794
* 5 109
* 701 915
= 916 1
* 1 885
* 5 888
= 919 56
* 1 701
= 704 921
spec 63 497 387
spec 922 17 923
refl 918
law 925
subst 920 885 900 924 926
* 1 497
* 928 17
* 5 701
* 930 1
* 5 704
= 931 932
spec 83 1 387
spec 82 497 934
spec 933 17 935
* 500 17
* 702 109
= 938 801
spec 922 1 923
refl 937
law 941
subst 939 500 928 940 942
= 1 938
* 702 1
* 701 56
= 945 946
* 859 1
* 858 56
= 948 949
all 950
spec 83 497 387
spec 951 1 952
spec 947 17 953
subst 944 937 914 954 942
subst 917 937 929 943 955
subst 917 929 918 936 956
subst 917 918 901 927 957
= 903 704
refl 880
law 960
subst 959 67 794 804 961
subst 913 914 901 958 962
refl 881
law 964
subst 912 880 901 963 965
subst 906 907 902 911 966
subst 905 881 902 967 965
= 898 125
= 897 1
* 900 1
* 109 701
* 972 5
= 973 1
* 17 928
* 109 930
= 976 1
* 794 497
* 915 1
* 5 222
= 979 980
spec 82 17 934
spec 981 497 982
* 67 497
* 132 701
= 985 921
refl 984
law 987
subst 986 67 794 804 988
= 1 985
* 132 1
* 109 56
= 991 992
* 295 1
* 124 56
= 994 995
all 996
spec 83 17 387
spec 997 1 998
spec 993 497 999
subst 990 984 975 1000 988
subst 977 984 978 989 1001
subst 977 978 901 983 1002
* 17 500
* 109 702
= 1005 222
refl 1004
law 1007
subst 1006 500 928 940 1008
* 972 1
* 109 704
= 1010 1011
spec 997 497 998
spec 1012 1 1013
subst 974 1004 975 1009 1014
subst 974 975 901 1003 1015
= 897 61
refl 895
law 1018
subst 1017 885 900 924 1019
subst 970 971 901 1016 1020
refl 896
law 1022
subst 969 895 901 1021 1023
subst 899 907 902 911 1024
subst 899 902 881 968 1025
+ 124 61
= 687 1027
= 1 888
refl 885
law 1030
subst 1029 885 261 387 1031
refl 265
law 1033
subst 1028 261 885 1032 1034
subst 894 896 881 1026 1035
subst 893 265 881 1036 387
+ 261 794
= 890 1038
refl 887
law 1040
subst 1039 885 261 387 1041
subst 891 263 881 1037 1042
* 5 900
+ 1044 124
= 1 890
+ 124 1044
+ 261 1
+ 1 261
= 1048 1049
spec 15 124 387
spec 1050 1044 1051
= 890 1048
= 889 1
* 900 5
* 972 17
= 1056 1
* 5 497
* 17 1058
* 17 701
* 109 1060
= 1061 1
* 5 17
* 1063 497
* 17 109
* 1065 1
* 17 222
= 1066 1067
all 993
spec 83 5 387
spec 1069 17 1070
spec 1068 497 1071
* 66 497
* 870 701
= 1074 921
spec 802 5 803
refl 1073
law 1077
subst 1075 66 1063 1076 1078
= 1 1074
* 870 1
* 109 67
= 1081 1082
spec 997 5 998
spec 1083 497 1084
subst 1080 1073 1059 1085 1078
subst 1062 1073 1064 1079 1086
subst 1062 1064 1044 1072 1087
* 17 498
* 701 17
* 109 1090
= 1091 222
spec 922 5 923
refl 1089
law 1094
subst 1092 498 1058 1093 1095
spec 1012 5 1013
subst 1057 1089 1059 1096 1097
subst 1057 1059 1044 1088 1098
= 889 794
refl 886
law 1101
subst 1100 885 900 924 1102
subst 1054 1055 1044 1099 1103
subst 1053 886 1044 1104 1041
subst 891 1047 1045 1052 1105
subst 1046 887 1045 1106 1041
= 872 1048
= 871 1
* 497 1063
* 701 1065
= 1111 1
* 5 885
* 17 888
= 1114 67
refl 1113
law 1116
subst 1115 885 900 924 1117
* 1058 17
* 1060 1
* 17 704
= 1120 1121
spec 1069 497 1070
spec 1122 17 1123
* 498 17
* 1090 109
= 1126 801
refl 1125
law 1128
subst 1127 498 1058 1093 1129
= 1 1126
* 1090 1
* 701 67
= 1132 1133
spec 951 5 952
spec 1134 17 1135
subst 1131 1125 1110 1136 1129
subst 1112 1125 1119 1130 1137
subst 1112 1119 1113 1124 1138
subst 1112 1113 1044 1118 1139
= 871 704
refl 878
law 1142
subst 1141 66 1063 1076 1143
subst 1109 1110 1044 1140 1144
refl 879
law 1146
subst 1108 878 1044 1145 1147
subst 884 1047 1045 1052 1148
subst 884 1045 887 1107 1149
subst 884 887 881 1043 1150
mp 882 883 1151
intro 1152
mp 876 877 1153
intro 1154
mp 869 387 1155
intro 1156
gen 1157
mp 268 387 1158
intro 1159
dne 1160
mp 857 387 1161
intro 1162
gen 1163
mp 271 387 1164
intro 1165
dne 1166
mp 848 387 1167
intro 1168
gen 1169
mp 321 387 1170
intro 1171
dne 1172
intro 1173
intro 1174
gen 1175
gen 1176
gen 1177
gen 1178
mp 328 841 1179
intro 1180
= 687 729
imp 1182 86
all 1183
imp 1184 86
imp 1185 86
all 1186
imp 1187 86
spec 1186 1 387
= 298 296
spec 677 5 387
* 261 17
+ 124 1192
= 1 1193
refl 296
law 1195
subst 1194 296 298 387 1196
mp 1190 1191 1197
intro 1198
mp 679 1189 1199
intro 1200
mp 1188 387 1201
intro 1202
gen 1203
mp 301 387 1204
intro 1205
dne 1206
mp 682 387 1207
intro 1208
gen 1209
mp 304 387 1210
intro 1211
dne 1212
intro 1213
gen 1214
gen 1215
gen 1216
mp 318 1181 1217
intro 1218
= 721 553
imp 1220 86
all 1221
imp 1222 86
imp 1223 86
all 1224
imp 1225 86
+ 497 702
= 1227 850
imp 1228 86
all 1229
imp 1230 86
imp 1231 86
all 1232
imp 1233 86
+ 701 859
= 1235 862
imp 1236 86
all 1237
imp 1238 86
imp 1239 86
all 1240
imp 1241 86
v n9
* 1243 5
+ 858 1244
* 1243 1
+ 497 1246
= 1245 1247
imp 1248 86
all 1249
imp 1250 86
imp 1251 86
all 1252
imp 1253 86
+ 124 17
* 858 1255
+ 701 1256
= 1257 862
imp 1258 86
all 1259
imp 1260 86
spec 1252 143 387
* 701 143
+ 497 1263
* 701 25
+ 124 1265
= 1264 1266
spec 1259 25 387
= 1257 1
+ 497 888
+ 1270 702
* 858 124
+ 701 1272
* 858 17
+ 1273 1274
= 1275 1
+ 261 1090
+ 1277 702
* 858 109
+ 497 1279
+ 1280 1274
= 1281 1
+ 849 1090
+ 497 1274
+ 1284 1279
= 1285 1
+ 850 1090
+ 261 859
+ 1288 1279
= 1289 1
+ 1060 124
+ 921 1291
* 858 143
+ 261 1293
= 1 1294
= 1294 1
+ 921 1060
+ 124 1297
* 5 858
* 109 858
+ 1299 1300
+ 261 1301
= 1302 1
+ 124 1060
+ 921 1304
+ 261 1300
+ 1299 1306
+ 1299 1
= 1307 1308
spec 1050 1060 1051
refl 1305
law 1311
subst 1309 1304 1291 1310 1312
+ 261 1308
+ 1299 1048
= 1314 1315
+ 497 8
+ 497 1
+ 5 1318
= 1317 1319
all 1320
spec 34 124 387
spec 1321 921 1322
spec 1316 1060 1323
subst 1303 1305 1292 1313 1324
= 1294 1048
= 1293 1
* 701 42
+ 5 109
* 858 1329
= 1330 1
+ 704 1090
+ 859 1279
= 1333 1
+ 921 1090
+ 1299 1279
= 1336 1308
* 1 858
= 861 1338
spec 63 701 387
spec 1339 17 1340
refl 1335
law 1342
subst 1337 1090 1060 1341 1343
+ 1 1279
= 1333 1345
spec 1339 1 1340
refl 1332
law 1348
subst 1346 704 921 1347 1349
subst 1334 1335 1297 1344 1350
* 858 8
+ 859 861
= 1352 1353
* 1243 8
+ 1244 1246
= 1355 1356
all 1357
spec 71 701 387
spec 1358 1 1359
spec 1354 17 1360
subst 1331 1332 1297 1351 1361
= 1293 861
+ 1 109
= 110 1364
spec 15 17 387
spec 1365 1 1366
refl 1265
law 1368
subst 1363 25 42 1367 1369
subst 1327 1328 1297 1362 1370
refl 1266
law 1372
subst 1326 1265 1297 1371 1373
subst 1296 1298 1292 1325 1374
subst 1295 1266 1292 1375 1373
+ 921 124
+ 1377 1060
+ 1299 261
+ 1379 1300
= 1380 1
+ 1379 1
= 1382 1315
* 17 1243
+ 1384 5
+ 1385 1
+ 1384 8
= 1386 1387
all 1388
spec 23 921 387
spec 1389 124 1390
spec 1383 1060 1391
subst 1381 1305 1292 1313 1392
+ 1377 1090
+ 1379 1279
= 1395 1382
refl 1394
law 1397
subst 1396 1090 1060 1341 1398
= 1289 1345
= 1288 1
+ 124 921
spec 1050 921 1051
= 1288 1048
refl 850
law 1405
subst 1404 704 921 1347 1406
subst 1401 1402 1377 1403 1407
refl 1287
law 1409
subst 1400 850 1377 1408 1410
subst 1290 1394 1378 1399 1411
subst 1290 1378 1292 1393 1412
subst 1290 1292 1266 1376 1413
= 1285 1345
refl 1283
law 1416
subst 1415 849 850 387 1417
subst 1286 1287 1266 1414 1418
+ 1060 261
+ 930 1420
= 1 1285
+ 930 261
+ 1423 1060
* 17 858
+ 1425 497
+ 1426 1300
= 1427 1
+ 261 1060
+ 930 1429
+ 497 1300
+ 1425 1431
+ 1425 1
= 1432 1433
+ 1 497
= 1318 1435
spec 15 261 387
spec 1436 1060 1437
refl 1430
law 1439
subst 1434 1429 1420 1438 1440
+ 1426 1
+ 1425 1318
= 1442 1443
* 109 1243
+ 1445 5
+ 1446 1
+ 1445 8
= 1447 1448
all 1449
spec 23 930 387
spec 1450 261 1451
spec 1444 1060 1452
subst 1428 1430 1421 1441 1453
+ 1423 1090
+ 1426 1279
= 1456 1442
refl 1455
law 1458
subst 1457 1090 1060 1341 1459
= 1284 1
+ 261 930
spec 1436 930 1437
= 1284 1318
spec 1339 5 1340
refl 849
law 1466
subst 1464 702 930 1465 1467
subst 1461 1462 1423 1463 1468
subst 1415 849 1423 1469 1417
subst 1286 1455 1424 1460 1470
subst 1286 1424 1421 1454 1471
subst 1422 1283 1421 1472 1417
+ 1420 930
+ 1300 497
+ 1475 1425
= 1476 1
+ 1060 1423
+ 1300 1433
+ 1300 1
+ 1425 1480
= 1479 1481
* 124 1243
+ 1483 8
+ 1483 1
+ 5 1485
= 1484 1486
all 1487
spec 34 1060 387
spec 1488 930 1489
spec 1482 261 1490
+ 1060 1462
+ 497 1425
+ 1300 1493
= 1494 1480
refl 1492
law 1496
subst 1495 1462 1423 1463 1497
+ 1475 1
+ 1300 1318
= 1499 1500
+ 1483 5
+ 1502 1
= 1503 1484
all 1504
spec 23 1060 387
spec 1505 261 1506
spec 1501 930 1507
subst 1477 1492 1478 1498 1508
subst 1477 1478 1421 1491 1509
+ 1420 702
+ 1475 1274
= 1512 1499
refl 1511
law 1514
subst 1513 702 930 1465 1515
+ 1 1274
= 1281 1517
= 1280 1
= 1280 1318
refl 1277
law 1521
subst 1520 1090 1060 1341 1522
subst 1519 1429 1420 1438 1523
refl 1278
law 1525
subst 1518 1277 1420 1524 1526
subst 1282 1511 1474 1516 1527
subst 1282 1474 1421 1510 1528
subst 1282 1421 1283 1473 1529
subst 1282 1283 1266 1419 1530
= 1275 1517
refl 1271
law 1533
subst 1532 1270 1277 387 1534
subst 1276 1278 1266 1531 1535
+ 972 497
+ 930 1537
= 1 1275
+ 1537 930
* 124 858
+ 1541 701
+ 1542 1425
= 1543 1
+ 930 497
+ 972 1545
+ 1541 1433
+ 1541 1
+ 1425 1548
= 1547 1549
* 261 1243
+ 1551 8
+ 1551 1
+ 5 1553
= 1552 1554
all 1555
spec 34 972 387
spec 1556 930 1557
spec 1550 497 1558
+ 497 930
+ 972 1560
+ 701 1425
+ 1541 1562
= 1563 1548
+ 701 1
+ 1 701
= 1565 1566
spec 15 497 387
spec 1567 930 1568
refl 1561
law 1570
subst 1564 1560 1545 1569 1571
+ 1542 1
+ 1541 1565
= 1573 1574
+ 1551 5
+ 1576 1
= 1577 1552
all 1578
spec 23 972 387
spec 1579 497 1580
spec 1575 930 1581
subst 1544 1561 1546 1572 1582
subst 1544 1546 1538 1559 1583
+ 1537 702
+ 1542 1274
= 1586 1573
refl 1585
law 1588
subst 1587 702 930 1465 1589
= 1273 1
+ 497 972
spec 1567 972 1568
= 1273 1565
spec 1339 109 1340
refl 1270
law 1596
subst 1594 888 972 1595 1597
subst 1591 1592 1537 1593 1598
subst 1532 1270 1537 1599 1534
subst 1276 1585 1540 1590 1600
subst 1276 1540 1538 1584 1601
subst 1539 1271 1538 1602 1534
+ 930 972
+ 497 1604
+ 1425 1541
+ 701 1606
= 1607 1
+ 930 1592
+ 701 1541
+ 1425 1610
= 1611 1433
refl 1609
law 1613
subst 1612 1592 1537 1593 1614
+ 701 1433
+ 1425 1565
= 1616 1617
+ 858 8
+ 858 1
+ 5 1620
= 1619 1621
all 1622
spec 34 497 387
spec 1623 930 1624
spec 1618 972 1625
subst 1608 1609 1538 1615 1626
= 1257 1565
= 1256 1
* 701 1329
* 858 374
= 1631 1
+ 702 888
+ 1274 1272
= 1634 1
+ 930 888
+ 1425 1272
= 1637 1433
refl 1636
law 1639
subst 1638 888 972 1595 1640
+ 1 1272
= 1634 1642
refl 1633
law 1644
subst 1643 702 930 1465 1645
subst 1635 1636 1604 1641 1646
* 858 25
+ 1274 861
= 1648 1649
spec 1358 5 1359
spec 1650 109 1651
subst 1632 1633 1604 1647 1652
= 1256 861
spec 909 5 910
refl 1263
law 1656
subst 1654 143 1329 1655 1657
subst 1629 1630 1604 1653 1658
refl 1264
law 1660
subst 1628 1263 1604 1659 1661
subst 1269 1605 1538 1627 1662
subst 1269 1538 1271 1603 1663
subst 1269 1271 1266 1536 1664
mp 1267 1268 1665
intro 1666
mp 1261 1262 1667
intro 1668
mp 1254 387 1669
intro 1670
gen 1671
mp 853 387 1672
intro 1673
dne 1674
mp 1242 387 1675
intro 1676
gen 1677
mp 856 387 1678
intro 1679
dne 1680
mp 1234 387 1681
intro 1682
gen 1683
mp 268 387 1684
intro 1685
dne 1686
mp 1226 387 1687
intro 1688
gen 1689
mp 271 387 1690
intro 1691
dne 1692
intro 1693
intro 1694
gen 1695
gen 1696
gen 1697
gen 1698
mp 294 1219 1699
intro 1700
+ 109 130
= 297 1702
imp 1703 86
all 1704
imp 1705 86
= 297 130
imp 1707 86
all 1708
imp 1709 86
= 264 5
imp 1711 86
all 1712
imp 1713 86
+ 124 5
= 264 1715
imp 1716 86
all 1717
imp 1718 86
= 264 124
imp 1720 86
all 1721
imp 1722 86
imp 1719 1723
imp 1714 1724
= 500 5
imp 1726 86
all 1727
imp 1728 86
= 500 18
imp 1730 86
all 1731
imp 1732 86
= 500 17
imp 1734 86
all 1735
imp 1736 86
imp 1733 1737
imp 1729 1738
all 1739
spec 243 109 387
spec 1740 17 1741
spec 1725 132 1742
= 132 132
spec 1708 5 387
refl 132
law 1746
mp 1744 1745 1747
intro 1748
mp 1710 1743 1749
= 222 245
spec 1704 1 387
= 295 1
= 1 1702
refl 245
law 1755
subst 1754 245 246 387 1756
+ 0 295
= 1 1758
= 1758 1
+ 0 801
spec 3 801 387
= 1758 2
* 1 124
= 297 1764
spec 63 109 387
spec 1765 1 1766
refl 246
law 1768
subst 1763 222 801 1767 1769
subst 1760 1761 801 1762 1770
subst 1759 246 801 1771 1769
subst 1753 801 246 1772 1767
subst 1753 246 245 1757 1773
mp 1751 1752 1774
intro 1775
mp 1706 1750 1776
mp 322 387 1777
intro 1778
gen 1779
mp 249 387 1780
intro 1781
dne 1782
mp 226 387 1783
intro 1784
gen 1785
mp 252 387 1786
intro 1787
dne 1788
intro 1789
gen 1790
gen 1791
mp 260 1701 1792
intro 1793
= 222 442
imp 1795 86
all 1796
imp 1797 86
= 297 17
imp 1799 86
all 1800
imp 1801 86
= 297 18
imp 1803 86
all 1804
imp 1805 86
= 297 5
imp 1807 86
all 1808
imp 1809 86
imp 1806 1810
imp 1802 1811
= 264 17
imp 1813 86
all 1814
imp 1815 86
= 264 18
imp 1817 86
all 1818
imp 1819 86
imp 1820 1714
imp 1816 1821
all 1822
spec 238 17 387
spec 1823 1 1824
spec 1812 5 1825
mp 234 1826 387
= 25 42
spec 15 5 387
spec 1828 1 1829
subst 1810 8 13 1830 387
mp 1798 1827 1831
intro 1832
intro 1833
gen 1834
gen 1835
gen 1836
mp 244 1794 1837
intro 1838
+ 109 17
= 297 1840
imp 1841 86
all 1842
= 264 109
imp 1844 86
all 1845
imp 1846 86
+ 124 109
+ 1848 1
= 1849 124
imp 1850 86
all 1851
imp 1852 86
= 17 0
= 1 109
refl 17
law 1856
subst 1855 17 0 387 1857
spec 89 124 387
subst 1729 0 17 1858 1859
intro 1860
= 110 0
imp 1862 86
all 1863
imp 1864 86
spec 220 17 387
+ 402 1
+ 0 124
= 1867 1868
imp 1869 86
all 1870
imp 1871 86
+ 1715 1
+ 0 5
= 1873 1874
imp 1875 86
all 1876
imp 1877 86
= 125 0
imp 1879 86
all 1880
imp 1881 86
imp 1878 1882
+ 261 5
+ 1884 1
= 1885 18
imp 1886 86
all 1887
imp 1888 86
= 1048 17
imp 1890 86
all 1891
imp 1892 86
imp 1889 1893
all 1894
spec 151 17 387
spec 1895 0 1896
spec 1883 109 1897
= 1849 1868
imp 1899 86
all 1900
imp 1901 86
= 1867 1848
imp 1903 86
all 1904
imp 1905 86
+ 124 261
+ 1907 1
+ 261 124
= 1908 1909
imp 1910 86
all 1911
imp 1912 86
+ 1909 1
= 1914 5
imp 1915 86
all 1916
imp 1917 86
= 1908 5
imp 1919 86
all 1920
imp 1921 86
imp 1918 1922
imp 1913 1923
+ 0 109
+ 261 497
+ 1926 1
= 1927 17
imp 1928 86
all 1929
imp 1930 86
= 1927 5
imp 1932 86
all 1933
imp 1934 86
imp 105 1935
imp 1931 1936
all 1937
spec 122 359 387
spec 1938 1840 1939
spec 1924 1925 1940
= 359 1840
= 402 1
imp 1943 1922
spec 107 359 387
spec 1944 1840 1945
= 1 1848
spec 909 17 910
refl 1840
law 1949
subst 1947 1840 359 1948 1950
mp 1942 1946 1951
mp 1906 1941 1952
= 125 1868
imp 1954 86
all 1955
imp 1956 86
= 1914 261
imp 1958 86
all 1959
imp 1960 86
= 1048 5
imp 1962 86
all 1963
imp 1964 86
imp 1965 1918
imp 1961 1966
+ 497 261
+ 1968 1
= 1969 17
imp 1970 86
all 1971
imp 1972 86
= 1969 5
imp 1974 86
all 1975
imp 1976 86
imp 105 1977
imp 1973 1978
all 1979
spec 122 1840 387
spec 1980 109 1981
spec 1967 1925 1982
mp 1853 1983 387
= 109 1925
= 124 1
imp 1986 1965
spec 107 109 387
spec 1987 1925 1988
= 1 1868
spec 3 109 387
refl 1925
law 1992
subst 1990 1925 109 1991 1993
mp 1985 1989 1994
mp 1957 1984 1995
mp 1902 1953 1996
mp 1872 1898 1997
mp 1865 1866 1998
mp 1854 1861 1999
intro 2000
+ 262 1
= 2002 124
imp 2003 86
all 2004
imp 2005 86
= 1849 262
imp 2007 86
all 2008
imp 2009 86
= 1914 885
imp 2011 86
all 2012
imp 2013 86
+ 885 1
= 2015 5
imp 2016 86
all 2017
imp 2018 86
imp 2019 1918
imp 2014 2020
spec 1980 297 1981
spec 2021 109 2022
= 1840 297
= 1848 1
imp 2025 1918
spec 107 1840 387
spec 2026 297 2027
= 1 262
refl 297
law 2030
subst 2029 297 1840 387 2031
mp 2024 2028 2032
mp 2010 2023 2033
+ 1192 1
= 2035 124
imp 2036 86
all 2037
imp 2038 86
= 2002 1192
imp 2040 86
all 2041
imp 2042 86
* 497 109
= 2015 2044
imp 2045 86
all 2046
imp 2047 86
+ 2044 1
= 2049 5
imp 2050 86
all 2051
imp 2052 86
imp 2053 2019
imp 2048 2054
+ 888 1
= 2056 17
imp 2057 86
all 2058
imp 2059 86
= 2056 5
imp 2061 86
all 2062
imp 2063 86
imp 105 2064
imp 2060 2065
all 2066
spec 122 297 387
spec 2067 295 2068
spec 2055 109 2069
= 1048 261
imp 2071 86
all 2072
imp 2073 86
= 1318 497
imp 2075 86
all 2076
imp 2077 86
= 2015 498
imp 2079 86
all 2080
imp 2081 86
imp 105 2082
imp 2078 2083
= 1565 701
imp 2085 86
all 2086
imp 2087 86
+ 1090 1
= 2089 702
imp 2090 86
all 2091
imp 2092 86
imp 105 2093
imp 2088 2094
all 2095
= 1620 109
imp 2097 86
all 2098
imp 2099 86
+ 1274 1
= 2101 132
imp 2102 86
all 2103
imp 2104 86
imp 105 2105
imp 2100 2106
all 2107
all 2108
spec 141 124 387
spec 2109 124 2110
spec 2096 1 2111
spec 2084 5 2112
spec 94 124 387
mp 2074 2113 2114
imp 118 86
= 8 109
imp 2117 86
all 2118
imp 2119 86
imp 2116 2120
spec 183 5 387
spec 2121 1 2122
mp 177 2123 387
mp 181 2115 2124
mp 2043 2070 2125
= 295 109
= 1192 1
imp 2128 2053
spec 107 295 387
spec 2129 109 2130
mp 2127 2131 387
mp 2039 2126 2132
mp 2006 2034 2133
mp 1853 2001 2134
mp 1847 387 2135
intro 2136
= 500 124
imp 2138 86
all 2139
imp 2140 86
spec 2139 1 387
= 543 1848
+ 1 498
= 2144 908
= 498 124
imp 2145 2146
+ 1 1090
= 2148 13
= 1090 5
imp 2149 2150
all 2151
spec 46 264 387
spec 2152 109 2153
spec 2147 124 2154
= 721 1
+ 1192 264
+ 2044 498
= 2158 1
* 261 25
* 497 143
= 2161 1
= 2161 500
refl 2160
law 2164
subst 2163 25 5 387 2165
subst 2162 262 1848 387 2166
= 1 2161
* 497 110
+ 2044 500
= 2169 2170
* 701 8
+ 702 704
= 2172 2173
all 2174
spec 71 261 387
spec 2175 17 2176
spec 2171 1 2177
subst 2168 2160 2157 2178 2165
subst 2159 2160 1848 2167 2179
= 721 2144
= 1 2044
refl 1192
law 2183
subst 2182 1192 124 387 2184
refl 543
law 2186
subst 2181 124 1192 2185 2187
subst 2156 2157 1848 2180 2188
mp 2143 2155 2189
mp 1844 2142 2190
intro 2191
mp 2141 387 2192
intro 2193
gen 2194
mp 104 387 2195
intro 2196
dne 2197
mp 1847 387 2198
intro 2199
mp 177 2137 2200
intro 2201
dne 2202
mp 1847 387 2203
intro 2204
gen 2205
mp 1843 387 2206
intro 2207
dne 2208
mp 1802 387 2209
intro 2210
gen 2211
mp 225 387 2212
intro 2213
dne 2214
intro 2215
intro 2216
gen 2217
gen 2218
gen 2219
mp 239 1839 2220
intro 2221
spec 196 1 387
spec 195 0 2223
mp 219 2224 387
spec 99 1 387
mp 99 2225 2226
intro 2227
gen 2228
mp 221 2222 2229
intro 2230
spec 346 1 387
mp 201 2232 387
mp 205 2233 387
intro 2234
intro 2235
gen 2236
intro 2237
gen 2238
gen 2239
mp 215 2231 2240
intro 2241
= 154 17
imp 2243 86
all 2244
imp 2245 86
spec 166 5 387
s 109
+ 2248 1
= 2249 17
imp 2250 86
all 2251
imp 2252 86
= 2249 5
imp 2254 86
all 2255
imp 2256 86
imp 105 2257
imp 2253 2258
s 124
+ 2260 1
= 2261 17
imp 2262 86
all 2263
imp 2264 86
= 2261 5
imp 2266 86
all 2267
imp 2268 86
imp 105 2269
imp 2265 2270
all 2271
spec 122 6 387
spec 2272 1 2273
spec 2259 5 2274
imp 792 86
imp 2276 2257
imp 118 2277
spec 192 5 387
spec 2278 1 2279
mp 105 2280 387
mp 185 2281 387
mp 189 2275 2282
mp 181 2283 387
mp 2246 2247 2284
intro 2285
dne 2286
intro 2287
intro 2288
gen 2289
gen 2290
mp 197 2242 2291
intro 2292
spec 175 1 387
mp 169 2294 387
= 2261 109
imp 2296 86
all 2297
imp 2298 86
spec 2297 1 387
+ 2260 5
= 2301 1
= 1 1255
refl 143
law 2304
subst 2303 143 17 387 2305
subst 1855 17 143 2306 1857
= 2301 125
= 1 17
refl 5
law 2310
subst 2309 5 170 387 2311
+ 51 1364
+ 109 170
+ 124 6
= 1 2315
= 2315 1
+ 51 1
+ 109 2318
+ 51 5
+ 124 2320
= 2321 1
+ 51 110
+ 51 1715
= 2324 2318
spec 909 1 910
refl 2323
law 2327
subst 2325 110 1364 2326 2328
+ 124 2318
+ 51 125
= 2330 2331
+ 261 8
+ 5 1048
= 2333 2334
all 2335
spec 34 109 387
spec 2336 51 2337
spec 2332 1 2338
subst 2322 2323 2313 2329 2339
= 2315 125
= 6 1
+ 1 51
spec 15 1 387
spec 14 51 2344
+ 5 51
= 1 2346
= 2346 1
+ 1 0
s 2349
s 816
= 2351 170
add0 1
law 2353
refl 2350
law 2355
subst 2352 2349 1 2354 2356
addS 1 0
law 2358
subst 2348 2350 170 2357 2359
refl 2343
law 2361
subst 2347 2343 170 2360 2362
subst 2342 2343 2318 2345 2363
refl 2314
law 2365
subst 2341 170 2318 2364 2366
subst 2317 2319 2313 2340 2367
subst 2316 2314 2313 2368 2366
+ 51 109
+ 2370 1
+ 51 124
+ 2372 5
= 2373 1
+ 2372 1
= 2375 2331
+ 2320 1
+ 51 8
= 2377 2378
all 2379
spec 23 51 387
spec 2380 109 2381
spec 2376 1 2382
subst 2374 2323 2313 2329 2383
= 2301 13
= 2260 1
+ 109 51
spec 909 51 910
+ 124 51
= 1 2389
= 2389 1
+ 109 0
s 2392
+ 124 0
s 2394
= 2395 170
add0 109
law 2397
refl 2393
law 2399
subst 2396 2392 109 2398 2400
addS 109 0
law 2402
subst 2391 2393 2248 2401 2403
refl 2387
law 2405
subst 2390 2387 2248 2404 2406
subst 2386 2387 2370 2388 2407
refl 2249
law 2409
subst 2385 2248 2370 2408 2410
subst 2302 2371 2313 2384 2411
subst 2302 2313 2314 2369 2412
subst 2308 170 5 2312 2413
subst 2302 143 17 2307 2414
mp 2250 2300 2415
intro 2416
mp 2299 387 2417
intro 2418
gen 2419
mp 173 2295 2420
intro 2421
dne 2422
mp 2253 387 2423
intro 2424
= 109 1
= 109 110
= 1 5
refl 1
law 2429
subst 2428 1 0 387 2430
= 1 2392
+ 17 0
add0 17
law 2434
refl 2433
law 2436
subst 2432 2433 17 2435 2437
subst 2427 0 1 2431 2438
subst 2426 25 5 387 2439
mp 37 387 2440
intro 2441
dne 2442
mp 2253 387 2443
intro 2444
mp 169 2425 2445
intro 2446
dne 2447
mp 2253 387 2448
intro 2449
gen 2450
mp 104 387 2451
intro 2452
dne 2453
intro 2454
intro 2455
gen 2456
gen 2457
mp 193 2293 2458
intro 2459
imp 189 86
= 8 153
imp 2462 86
all 2463
imp 2464 86
imp 2461 2465
all 2466
imp 183 2467
all 2468
imp 99 86
imp 2470 219
all 2471
ind 183
mp 99 387 2226
intro 2474
dne 2475
intro 2476
gen 2477
mp 2472 2473 2478
= 25 2248
imp 2480 86
all 2481
imp 2482 86
= 8 2260
imp 2484 86
all 2485
imp 2486 86
spec 160 1 387
spec 159 17 2488
= 125 5
imp 2490 86
all 2491
imp 2492 86
imp 2493 86
= 8 124
imp 2495 86
all 2496
imp 2497 86
imp 2494 2498
spec 2499 1 387
= 2261 6
imp 2501 86
all 2502
imp 2503 86
imp 2493 2504
spec 160 17 387
spec 2505 1 2506
mp 118 2507 387
subst 2269 170 5 2312 2508
mp 2253 387 2509
intro 2510
mp 2116 2500 2511
mp 2120 2489 2512
subst 2487 170 5 2312 2513
mp 2483 387 2514
intro 2515
gen 2516
mp 173 2295 2517
intro 2518
dne 2519
mp 2465 387 2520
intro 2521
= 8 2248
imp 2523 86
all 2524
imp 2525 86
spec 99 6 387
subst 2526 0 1 2431 2527
mp 2465 387 2528
intro 2529
mp 169 2522 2530
intro 2531
dne 2532
intro 2533
gen 2534
intro 2535
gen 2536
mp 2469 2479 2537
mp 184 2460 2538
intro 2539
= 170 0
imp 2541 86
= 6 170
imp 2543 86
all 2544
imp 2545 86
imp 2542 2546
imp 175 2547
all 2548
= 0 0
imp 2550 86
= 0 170
imp 2552 86
all 2553
imp 2554 86
imp 2551 2555
ind 175
refl 0
law 2558
mp 2550 387 2559
intro 2560
dne 2561
intro 2562
mp 2556 2557 2563
= 170 170
spec 2544 1 387
refl 170
law 2567
mp 2565 2566 2568
intro 2569
intro 2570
intro 2571
gen 2572
mp 2549 2564 2573
mp 176 2540 2574
intro 2575
nz 1
law 2577
+ 5 170
= 2579 816
+ 1 6
= 2581 2349
= 6 0
imp 2582 2583
+ 1 153
= 2585 13
= 153 5
imp 2586 2587
all 2588
spec 46 170 387
spec 2589 0 2590
spec 2584 5 2591
+ 17 6
= 2593 1
+ 153 5
= 2595 1
= 1 2433
refl 816
law 2598
subst 2597 816 5 818 2599
subst 2596 5 816 2600 387
+ 51 13
= 1 2595
+ 51 17
+ 2604 5
= 2605 1
+ 51 18
= 2607 2318
refl 2378
law 2609
subst 2608 8 13 1830 2610
+ 2604 1
+ 51 25
= 2612 2613
spec 2380 5 2381
spec 2614 1 2615
subst 2606 2378 2602 2611 2616
= 2595 13
= 153 1
spec 1828 51 1829
+ 17 51
= 1 2621
= 2621 1
s 2433
= 2624 170
refl 2351
law 2626
subst 2625 816 5 818 2627
addS 5 0
law 2629
subst 2623 2351 6 2628 2630
refl 2346
law 2632
subst 2622 2346 6 2631 2633
subst 2619 2346 2320 2620 2634
refl 7
law 2636
subst 2618 6 2320 2635 2637
subst 2596 2377 2602 2617 2638
subst 2603 7 2602 2639 2637
+ 5 2318
+ 17 2320
= 2642 1
+ 17 2318
= 2644 2613
+ 109 8
+ 5 110
= 2646 2647
all 2648
spec 34 5 387
spec 2649 51 2650
spec 2645 1 2651
subst 2643 2378 2602 2611 2652
= 2593 25
refl 2579
law 2655
subst 2654 170 2318 2364 2656
subst 2594 2641 2602 2653 2657
subst 2594 2602 7 2640 2658
subst 2594 7 816 2601 2659
mp 2580 2592 2660
mp 2541 2578 2661
mp 86 387 2662
intro 2663
gen 2664
mp 164 387 2665
intro 2666
dne 2667
intro 2668
gen 2669
mp 167 2576 2670
intro 2671
= 2249 153
imp 2673 86
all 2674
imp 2675 86
spec 2674 1 387
+ 2248 5
= 2678 170
= 1 143
refl 25
law 2681
subst 2680 25 5 387 2682
subst 2309 5 25 2683 2311
= 2678 1
+ 51 42
s 25
s 143
= 1 2688
= 2688 1
+ 42 51
+ 1329 51
= 2692 1
+ 1 2604
= 2641 2378
spec 34 1 387
spec 33 51 2696
spec 2695 17 2697
+ 1 2621
+ 5 2387
= 2700 8
spec 1365 51 1366
refl 2699
law 2703
subst 2701 2621 2604 2702 2704
+ 1329 1
= 2706 2647
spec 23 1 387
spec 22 17 2708
spec 2707 51 2709
subst 2693 2699 2694 2705 2710
subst 2693 2694 2686 2698 2711
s 42
= 1 2692
+ 42 0
s 2715
+ 1329 0
s 2717
= 2718 170
add0 42
law 2720
refl 2716
law 2722
subst 2719 2715 42 2721 2723
addS 42 0
law 2725
subst 2693 2716 2713 2724 2726
refl 2691
law 2728
subst 2714 2691 2713 2727 2729
= 2688 170
refl 2687
law 2732
subst 2731 25 42 1367 2733
subst 2690 2713 2691 2730 2734
subst 2690 2691 2686 2712 2735
subst 2689 2687 2686 2736 2733
+ 2370 5
= 2738 1
+ 51 143
= 2740 2318
refl 2613
law 2742
subst 2741 25 42 1367 2743
= 2371 2323
spec 2380 17 2381
spec 2745 1 2746
subst 2739 2613 2686 2744 2747
= 2678 13
= 2248 1
= 1 2387
= 2387 1
= 2393 170
refl 2624
law 2754
subst 2753 2433 17 2435 2755
addS 17 0
law 2757
subst 2752 2624 153 2756 2758
refl 2621
law 2760
subst 2751 2621 153 2759 2761
subst 2750 2621 2604 2702 2762
refl 154
law 2764
subst 2749 153 2604 2763 2765
subst 2685 2612 2686 2748 2766
subst 2685 2686 2687 2737 2767
subst 2679 25 5 2684 2768
mp 155 2677 2769
intro 2770
mp 2676 387 2771
intro 2772
gen 2773
mp 104 387 2774
intro 2775
dne 2776
intro 2777
gen 2778
gen 2779
mp 161 2672 2780
intro 2781
spec 127 1 387
+ 110 5
= 2784 18
= 1873 110
= 1715 109
imp 2786 2787
+ 261 17
+ 2789 1
= 2790 8
= 2789 5
imp 2791 2792
all 2793
spec 40 110 387
spec 2794 17 2795
spec 2788 5 2796
+ 1715 17
= 2798 1
+ 1 1329
+ 1255 5
= 1 2801
= 2801 1
+ 374 5
= 2804 1
+ 5 1364
spec 2649 1 2650
spec 32 109 2807
+ 17 1715
= 2809 25
refl 2647
law 2811
subst 2810 110 1364 2326 2812
+ 374 1
+ 17 125
= 2814 2815
= 144 2646
all 2817
spec 23 5 387
spec 2818 109 2819
spec 2816 1 2820
subst 2805 2647 2806 2813 2821
subst 2805 2806 2800 2808 2822
= 2801 13
refl 144
law 2825
subst 2824 143 1329 1655 2826
subst 2803 2706 2800 2823 2827
subst 2802 144 2800 2828 2826
+ 1364 5
+ 5 124
+ 2831 17
= 2832 1
+ 1 143
+ 5 1255
= 2835 8
refl 2834
law 2837
subst 2836 143 1329 1655 2838
+ 2831 1
+ 5 125
= 2840 2841
spec 22 109 2708
spec 2842 5 2843
subst 2833 2834 2800 2839 2844
= 2798 42
refl 2784
law 2847
subst 2846 110 1364 2326 2848
subst 2799 2830 2800 2845 2849
subst 2799 2800 144 2829 2850
subst 2799 144 18 387 2851
mp 2785 2797 2852
mp 111 2783 2853
intro 2854
mp 129 387 2855
intro 2856
gen 2857
mp 147 387 2858
intro 2859
dne 2860
intro 2861
gen 2862
gen 2863
gen 2864
mp 152 2782 2865
intro 2866
* 261 109
+ 2868 1
= 2869 130
imp 2870 86
all 2871
imp 2872 86
* 497 124
+ 2874 1
= 2875 2868
imp 2876 86
all 2877
imp 2878 86
+ 915 297
+ 2868 2880
= 2881 130
spec 2877 2880 387
* 17 124
+ 2884 61
+ 2874 2885
= 2886 801
= 1 261
+ 497 17
= 1 2889
refl 1884
law 2891
subst 2890 1884 124 387 2892
refl 124
law 2894
subst 2888 124 1884 2893 2895
* 2889 5
+ 2884 2897
+ 2874 2898
* 2889 1
= 2899 2900
= 1 1715
refl 110
law 2903
subst 2902 110 17 387 2904
subst 1855 17 110 2905 1857
= 2899 1
* 1 261
* 109 261
+ 915 2909
+ 2908 2910
+ 61 2911
* 1884 110
* 2889 1715
= 1 2914
= 2914 1
+ 5 261
* 2917 1364
+ 17 497
* 2919 2831
= 2920 1
+ 61 915
+ 2908 2909
+ 2922 2923
+ 1063 2884
* 124 497
+ 1058 2926
+ 2925 2927
= 2928 1
+ 915 2923
+ 61 2930
+ 2884 2927
+ 1063 2932
+ 1063 1
= 2933 2934
+ 1058 1
+ 2884 2936
+ 2884 1
+ 1058 2938
= 2937 2939
+ 2909 8
+ 2909 1
+ 5 2942
= 2941 2943
all 2944
spec 34 915 387
spec 2945 2908 2946
spec 2940 2909 2947
refl 2931
law 2949
subst 2935 2930 2911 2948 2950
+ 2925 1
+ 1063 2938
= 2952 2953
+ 1065 5
+ 2955 1
+ 1065 8
= 2956 2957
all 2958
spec 23 61 387
spec 2959 915 2960
spec 2954 2923 2961
subst 2929 2931 2912 2951 2962
* 5 1364
* 261 1364
+ 2964 2965
* 17 2831
* 497 2831
+ 2967 2968
= 2969 1
+ 2922 2965
+ 2925 2968
= 2972 2952
= 2968 1
+ 264 2868
+ 498 2874
= 2976 1
+ 2908 2868
+ 1058 2874
= 2979 2936
= 500 928
spec 63 261 387
spec 2981 109 2982
refl 2978
law 2984
subst 2980 2868 2909 2983 2985
+ 1 2874
= 2976 2987
spec 2981 1 2982
refl 2975
law 2990
subst 2988 264 2908 2989 2991
subst 2977 2978 2923 2986 2992
* 497 8
+ 498 500
= 2994 2995
spec 2175 1 2176
spec 2996 109 2997
subst 2974 2975 2923 2993 2998
refl 2971
law 3000
subst 2973 2965 2923 2999 3001
+ 1 2968
= 2969 3003
= 2967 1
+ 56 915
+ 66 2884
+ 1 2884
= 3007 3008
= 67 794
spec 63 5 387
spec 3010 1 3011
refl 3006
law 3013
subst 3009 56 61 3012 3014
* 109 8
+ 132 222
= 3016 3017
all 3018
spec 71 5 387
spec 3019 1 3020
spec 69 109 3021
subst 3005 3006 2922 3015 3022
refl 2966
law 3024
subst 3004 2964 2922 3023 3025
subst 2970 2971 2924 3002 3026
* 2919 1
+ 67 500
= 3028 3029
* 143 1
+ 222 56
= 3031 3032
all 3033
spec 77 5 387
spec 3034 261 3035
spec 3030 1364 3036
subst 2921 2966 2924 3027 3037
subst 2921 2924 2912 2963 3038
* 2917 110
* 2919 1715
= 3041 3028
refl 3040
law 3043
subst 3042 110 1364 2326 3044
* 1 1715
= 2914 3046
spec 1436 5 1437
refl 2913
law 3049
subst 3047 1884 2917 3048 3050
subst 2916 3040 2918 3045 3051
subst 2916 2918 2912 3039 3052
subst 2915 2913 2912 3053 3050
+ 2908 915
+ 61 3055
+ 2909 3056
+ 1058 2884
+ 1063 3058
+ 2926 3059
= 3060 1
+ 2909 3055
+ 61 3062
+ 2926 3058
+ 1063 3064
= 3065 2934
= 3064 1
+ 2909 915
+ 2908 3068
+ 2926 2884
+ 1058 3070
= 3071 2936
+ 2926 1
+ 1 2926
= 3073 3074
spec 15 2909 387
spec 3075 915 3076
refl 3069
law 3078
subst 3072 3068 2910 3077 3079
+ 2926 2936
+ 1058 3073
= 3081 3082
* 261 701
+ 3084 8
+ 3084 1
+ 5 3086
= 3085 3087
all 3088
spec 34 2909 387
spec 3089 2908 3090
spec 3083 915 3091
subst 3067 3069 2911 3080 3092
refl 3063
law 3094
subst 3066 3062 2911 3093 3095
+ 2926 2934
+ 1063 3073
= 3097 3098
spec 3089 61 3090
spec 3099 3055 3100
subst 3061 3063 2912 3096 3101
* 1884 1
+ 915 3103
+ 2909 3104
+ 2926 2898
= 3106 3073
= 2898 1
+ 61 2908
+ 915 3109
+ 1063 1058
+ 2884 3111
= 3112 1
+ 915 2908
+ 61 3114
+ 2884 1058
+ 1063 3116
= 3117 2934
= 2938 3008
spec 15 915 387
spec 3119 2908 3120
refl 3115
law 3122
subst 3118 3114 3055 3121 3123
+ 2884 2934
= 3125 2953
spec 2945 61 2946
spec 3126 2908 3127
subst 3113 3115 3056 3124 3128
= 2898 2938
= 2897 1
* 2917 1
* 2919 5
= 3133 1
+ 56 264
+ 66 498
= 3136 1
+ 61 264
+ 1063 498
= 3139 2934
refl 3138
law 3141
subst 3140 264 2908 2989 3142
= 3136 2144
refl 3135
law 3145
subst 3144 56 61 3012 3146
subst 3137 3138 3109 3143 3147
spec 3030 1 3036
subst 3134 3135 3109 3148 3149
= 2897 61
refl 3103
law 3152
subst 3151 1884 2917 3048 3153
subst 3131 3132 3109 3150 3154
refl 3104
law 3156
subst 3130 3103 3109 3155 3157
subst 3108 3110 3056 3129 3158
refl 3105
law 3160
subst 3107 3104 3056 3159 3161
+ 1 2898
= 2899 3163
+ 2868 3104
refl 3165
law 3166
subst 3164 2868 2909 2983 3167
subst 2907 3105 3057 3162 3168
subst 2907 3057 2912 3102 3169
subst 2907 2912 2913 3054 3170
subst 2901 110 17 2906 3171
subst 2887 1884 124 2896 3172
mp 2882 2883 3173
intro 3174
mp 2879 387 3175
intro 3176
gen 3177
mp 113 387 3178
intro 3179
dne 3180
mp 2873 387 3181
intro 3182
gen 3183
mp 128 387 3184
intro 3185
dne 3186
intro 3187
intro 3188
gen 3189
gen 3190
gen 3191
gen 3192
mp 142 2867 3193
intro 3194
= 125 17
imp 3196 86
all 3197
imp 3198 86
= 1048 109
imp 3200 86
all 3201
imp 3202 86
+ 124 8
= 3204 17
spec 3201 8 387
+ 261 18
= 3207 1
= 3207 13
= 1 124
= 1 2789
refl 1715
law 3212
subst 3211 1715 109 387 3213
refl 109
law 3215
subst 3210 109 1715 3214 3216
+ 1 2831
+ 2789 5
= 1 3219
= 3219 1
+ 17 261
+ 3222 5
= 3223 1
+ 5 908
spec 32 124 2807
+ 17 1884
= 3227 25
spec 1050 1 1051
refl 2841
law 3230
subst 3228 125 908 3229 3231
+ 3222 1
+ 17 1048
= 3233 3234
spec 2818 124 2819
spec 3235 1 3236
subst 3224 2841 3225 3232 3237
subst 3224 3225 3218 3226 3238
= 3219 13
spec 1050 5 1051
refl 1873
law 3242
subst 3240 1715 2831 3241 3243
subst 3221 2840 3218 3239 3244
subst 3220 1873 3218 3245 3243
+ 124 13
+ 261 442
= 3248 1
+ 1 1715
+ 5 2789
= 3251 8
refl 3250
law 3253
subst 3252 1715 2831 3241 3254
spec 1321 1 1322
spec 2335 5 3256
subst 3249 3250 3218 3255 3257
= 3207 1048
refl 3204
law 3260
subst 3259 8 13 1830 3261
subst 3208 3247 3218 3258 3262
subst 3208 3218 1873 3246 3263
subst 3209 1715 109 3217 3264
subst 3208 110 17 2906 3265
mp 3205 3206 3266
intro 3267
mp 3203 387 3268
intro 3269
gen 3270
mp 113 387 3271
intro 3272
dne 3273
mp 3199 387 3274
intro 3275
gen 3276
mp 113 387 3277
intro 3278
dne 3279
intro 3280
intro 3281
gen 3282
gen 3283
gen 3284
mp 123 3195 3285
intro 3286
= 816 1
spec 103 0 387
= 2433 1
subst 3290 5 1 387 818
mp 3288 3289 3291
intro 3292
intro 3293
gen 3294
gen 3295
mp 108 3287 3296
intro 3297
spec 97 1 387
spec 3 1 387
mp 3 3299 3300
intro 3301
gen 3302
mp 100 3298 3303
intro 3304
= 2349 1
spec 92 0 387
mp 3306 3307 2354
intro 3308
gen 3309
mp 95 3305 3310
intro 3311
* 1 0
= 3313 0
spec 87 0 387
mul0 1
law 3316
mp 3314 3315 3317
intro 3318
gen 3319
mp 90 3312 3320
intro 3321
* 66 170
* 5 170
* 17 3324
= 3323 3325
imp 81 3326
all 3327
* 56 0
* 5 3313
= 3329 3330
ind 81
* 66 0
= 3333 1
= 0 1
= 443 67
= 1 451
refl 3313
law 3338
subst 3337 3313 0 3317 3339
refl 451
law 3341
subst 3336 0 3313 3340 3342
= 1 443
subst 3344 451 0 473 3342
subst 3335 451 3330 3343 3345
mul0 56
law 3347
subst 3334 0 3330 3346 3348
mp 3331 3332 3349
* 870 6
= 3351 1
+ 79 66
* 870 5
+ 3354 870
= 3355 1
+ 80 66
* 109 66
+ 3358 870
= 3359 1
+ 56 5
* 17 3361
+ 66 17
* 109 3363
= 3364 222
* 17 6
= 1 3366
mulS 5 1
law 3368
refl 3324
law 3370
subst 3367 3324 3361 3369 3371
refl 3362
law 3373
subst 3365 3361 3324 3372 3374
= 1 3364
+ 66 1
* 109 3377
+ 3358 222
= 3378 3379
* 124 8
+ 295 297
= 3381 3382
all 3383
spec 71 17 387
spec 3384 56 3385
spec 3380 5 3386
subst 3376 3362 3357 3387 3374
subst 3360 3362 3325 3375 3388
+ 1 870
= 3355 3390
refl 3353
law 3392
subst 3391 79 80 387 3393
subst 3356 3357 3325 3389 3394
mulS 66 1
law 3396
subst 3352 3353 3325 3395 3397
intro 3398
gen 3399
mp 3328 3350 3400
gen 3401
gen 3402
mp 84 3322 3403
intro 3404
* 1840 5
= 3406 1
* 1 18
* 5 1840
= 3409 1
+ 794 61
+ 915 1063
= 3412 1
+ 67 61
+ 132 1063
+ 132 1
= 3415 3416
spec 63 1 387
spec 62 5 3418
refl 3414
law 3420
subst 3417 61 56 3419 3421
+ 1 1063
= 3412 3423
spec 62 17 3418
refl 3411
law 3426
subst 3424 794 67 3425 3427
subst 3413 3414 74 3422 3428
* 5 110
+ 915 56
= 3430 3431
spec 71 1 387
spec 70 17 3433
spec 3432 5 3434
subst 3410 3411 74 3429 3435
* 1840 1
* 1 1840
= 3437 3438
spec 63 18 387
spec 3439 1 3440
subst 3407 3408 74 3436 3441
gen 3442
gen 3443
gen 3444
mp 78 3405 3445
intro 3446
* 17 2579
* 17 170
+ 66 3449
= 3448 3450
imp 69 3451
all 3452
* 5 2349
+ 56 451
= 3454 3455
ind 69
* 17 816
= 3458 1
= 66 1
+ 56 0
+ 66 0
= 3462 3377
refl 3461
law 3464
subst 3463 0 451 3345 3465
= 1 3462
add0 56
law 3468
subst 3467 3461 56 3469 3465
subst 3460 3461 3455 3466 3470
= 3458 67
refl 3454
law 3473
subst 3472 2349 1 2354 3474
subst 3459 56 3455 3471 3475
mp 3456 3457 3476
* 109 2593
= 3478 1
* 17 9
s 18
* 109 3481
= 3482 1
+ 65 17
* 109 18
+ 3485 109
= 3486 1
+ 68 17
+ 870 132
+ 3489 109
= 3490 1
+ 67 17
+ 66 3492
+ 132 109
+ 870 3494
+ 870 1
= 3495 3496
* 109 6
= 1 3498
mulS 17 1
law 3500
refl 3449
law 3502
subst 3499 3449 3492 3501 3503
refl 3493
law 3505
subst 3497 3492 3449 3504 3506
+ 3489 1
+ 870 3416
= 3508 3509
* 124 109
+ 3511 5
+ 3512 1
+ 3511 8
= 3513 3514
all 3515
spec 23 66 387
spec 3516 67 3517
spec 3510 17 3518
subst 3491 3493 3450 3507 3519
= 3486 1364
refl 3484
law 3522
subst 3521 65 68 387 3523
subst 3487 3488 3450 3520 3524
mulS 17 8
law 3526
subst 3483 3484 3450 3525 3527
= 3478 222
addS 5 1
law 3530
refl 3448
law 3532
subst 3529 2579 9 3531 3533
subst 3479 3480 3450 3528 3534
intro 3535
gen 3536
mp 3453 3477 3537
gen 3538
gen 3539
mp 72 3447 3540
intro 3541
* 170 5
= 3324 3543
imp 62 3544
all 3545
= 3313 48
ind 62
= 451 1
* 0 5
= 1 3550
spec 49 1 387
refl 48
law 3553
subst 3551 48 0 3552 3554
subst 3549 0 48 3555 3317
mp 3547 3548 3556
= 3366 1
= 3363 1
+ 61 5
* 6 17
= 1 3561
spec 59 1 387
spec 58 5 3563
refl 3543
law 3565
subst 3562 3543 3560 3564 3566
= 3363 42
refl 3361
law 3569
subst 3568 56 61 387 3570
subst 3559 3560 3543 3567 3571
subst 3558 3361 3543 3572 3369
intro 3573
gen 3574
mp 3546 3557 3575
gen 3576
mp 64 3542 3577
intro 3578
* 6 170
+ 3324 170
= 3580 3581
imp 58 3582
all 3583
* 170 0
+ 3313 0
= 3585 3586
ind 58
* 6 0
= 3589 1
+ 451 0
= 1 3591
add0 3313
law 3593
refl 3586
law 3595
subst 3592 3586 3313 3594 3596
subst 3335 3313 3586 3597 3340
mul0 170
law 3599
subst 3590 0 3586 3598 3600
mp 3587 3588 3601
* 153 6
= 3603 1
+ 55 6
* 153 5
+ 3606 153
= 3607 1
+ 57 6
+ 66 5
+ 3610 153
= 3611 1
+ 57 5
s 3613
+ 3610 17
s 3615
= 3616 1
+ 3361 1
s 3618
+ 3363 5
s 3620
= 3621 1
+ 3361 170
+ 3363 6
= 3624 2581
refl 3623
law 3626
subst 3625 3361 3324 3372 3627
= 1 3624
addS 3361 1
law 3630
subst 3629 3623 3619 3631 3627
subst 3622 3623 3581 3628 3632
= 3616 170
+ 3610 1
+ 3377 5
= 3635 3636
+ 870 5
+ 3638 1
+ 3496 5
= 3639 3640
all 3641
spec 29 56 387
spec 3642 1 3643
spec 3637 5 3644
refl 3614
law 3646
subst 3634 3613 3618 3645 3647
subst 3617 3619 3581 3633 3648
addS 57 5
law 3650
subst 3612 3614 3581 3649 3651
= 3607 2585
refl 3605
law 3654
subst 3653 55 57 387 3655
subst 3608 3609 3581 3652 3656
mulS 6 1
law 3658
subst 3604 3605 3581 3657 3659
intro 3660
gen 3661
mp 3584 3602 3662
gen 3663
mp 60 3579 3664
intro 3665
= 453 1
+ 3313 1
+ 451 5
= 3669 1
= 3669 13
refl 3668
law 3672
subst 3671 3313 0 3317 3673
subst 3670 2 1 3300 3674
mulS 1 0
law 3676
subst 3667 3668 1 3675 3677
gen 3678
mp 54 3666 3679
intro 3680
* 0 170
= 3682 0
imp 49 3683
all 3684
* 0 0
= 3686 0
ind 49
mul0 0
law 3689
mp 3687 3688 3690
* 0 6
= 3692 1
+ 48 0
+ 3550 0
= 3695 1
add0 48
law 3697
subst 3696 48 0 387 3698
mulS 0 1
law 3700
subst 3693 3694 0 3699 3701
intro 3702
gen 3703
mp 3685 3691 3704
mp 50 3681 3705
intro 3706
= 110 25
= 109 17
imp 3708 3709
= 125 8
= 124 5
imp 3711 3712
all 3713
spec 40 17 387
spec 3714 5 3715
spec 3710 1 3716
= 143 1
= 1329 1
spec 14 5 2344
subst 3719 13 8 3720 387
subst 3718 42 8 3721 1367
mp 36 3717 3722
intro 3723
gen 3724
gen 3725
gen 3726
mp 47 3707 3727
intro 3728
+ 17 170
= 3730 2579
imp 3731 37
imp 38 3732
all 3733
= 816 2349
imp 3735 101
ind 38
subst 3290 2349 1 2354 387
subst 792 816 1 3738 2600
intro 3739
mp 3736 3737 3740
= 2687 9
inj 25 8
law 3743
+ 109 6
= 3745 1
subst 3746 2579 9 3531 387
= 1 3745
addS 17 1
law 3749
refl 3730
law 3751
subst 3748 3730 2687 3750 3752
subst 2690 3730 9 3747 3753
mp 3742 3744 3754
mp 36 387 3755
intro 3756
intro 3757
gen 3758
mp 3734 3741 3759
gen 3760
gen 3761
mp 41 3729 3762
intro 3763
+ 109 18
= 3765 1
+ 1840 5
= 3767 1
+ 359 1
+ 17 110
= 3769 3770
spec 2818 17 2819
spec 3771 1 3772
= 3767 13
spec 1365 5 1366
refl 19
law 3776
subst 3774 18 442 3775 3777
subst 3768 470 31 3773 3778
= 1 3767
+ 1840 1
+ 109 25
= 3781 3782
= 1873 3204
all 3784
spec 23 17 387
spec 3785 5 3786
spec 3783 1 3787
subst 3780 19 20 3788 3777
subst 3766 19 31 3779 3789
gen 3790
gen 3791
gen 3792
mp 35 3764 3793
intro 3794
+ 17 13
+ 143 17
= 1 3797
spec 3785 1 3786
spec 2817 5 3799
refl 26
law 3801
subst 3798 26 3796 3800 3802
= 3765 110
refl 20
law 3805
subst 3804 8 13 1830 3806
subst 3766 3796 26 3803 3807
subst 3768 20 26 3808 3788
gen 3809
gen 3810
gen 3811
mp 30 3795 3812
intro 3813
+ 18 170
+ 17 2579
= 3815 3816
imp 21 3817
all 3818
+ 8 0
+ 5 2349
= 3820 3821
ind 21
+ 18 0
= 3824 1
= 18 25
= 1 816
refl 2349
law 3828
subst 3827 2349 1 2354 3829
refl 8
law 3831
subst 3826 1 2349 3830 3832
add0 8
law 3834
subst 3825 8 3821 3833 3835
mp 3822 3823 3836
+ 1840 6
= 3838 1
s 19
s 3767
= 3841 1
s 20
s 3765
= 3844 1
+ 17 9
+ 109 3481
= 3847 110
= 1 2593
subst 3849 2579 9 3531 2656
refl 3846
law 3851
subst 3848 9 2579 3850 3852
= 1 3847
addS 17 8
law 3855
subst 3854 3846 3843 3856 3852
subst 3845 3846 3816 3853 3857
= 3841 170
refl 3840
law 3860
subst 3859 19 20 387 3861
subst 3842 3843 3816 3858 3862
addS 18 1
law 3864
subst 3839 3840 3816 3863 3865
intro 3866
gen 3867
mp 3819 3837 3868
gen 3869
gen 3870
mp 24 3814 3871
intro 3872
+ 170 5
= 2579 3874
imp 14 3875
all 3876
= 2349 2
ind 14
= 1 1874
refl 2
law 3881
subst 3880 2 1 3300 3882
subst 3288 1 2 3883 2354
mp 3878 3879 3884
= 3481 1
s 13
+ 6 17
= 1 3888
spec 11 1 387
spec 10 5 3890
refl 3874
law 3892
subst 3889 3874 3887 3891 3893
= 3481 170
refl 9
law 3896
subst 3895 8 13 387 3897
subst 3886 3887 3874 3894 3898
subst 2594 9 3874 3899 3531
intro 3900
gen 3901
mp 3877 3885 3902
gen 3903
mp 16 3873 3904
intro 3905
+ 6 170
s 2579
= 3907 3908
imp 10 3909
all 3910
+ 170 0
= 3912 2350
ind 10
+ 6 0
= 3915 1
subst 2543 1 2349 3830 2568
add0 170
law 3918
subst 3916 170 2350 3917 3919
mp 3913 3914 3920
+ 153 6
= 3922 1
s 7
s 2595
= 3925 1
s 9
s 3481
= 3928 170
refl 3927
law 3930
subst 3929 9 2579 3850 3931
= 3925 170
refl 3924
law 3934
subst 3933 7 9 387 3935
subst 3926 3927 3908 3932 3936
addS 6 1
law 3938
subst 3923 3924 3908 3937 3939
intro 3940
gen 3941
mp 3911 3921 3942
gen 3943
mp 12 3906 3944
intro 3945
+ 0 170
= 3947 170
imp 3 3948
all 3949
+ 0 0
= 3951 0
ind 3
add0 0
law 3954
mp 3952 3953 3955
+ 0 6
= 3957 1
s 2
s 1874
= 3960 170
refl 3959
law 3962
subst 3961 2 1 387 3963
addS 0 1
law 3965
subst 3958 3959 170 3964 3966
intro 3967
gen 3968
mp 3950 3956 3969
mp 4 3946 3970"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n1 + n0)) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n1 + n0)) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n1 + n0))) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n1 + n0))) → (n2 = (Nat.succ 0))))))))) :=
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
