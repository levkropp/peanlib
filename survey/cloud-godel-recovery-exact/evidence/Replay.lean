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
v n5
+ 82 2
= 83 4
imp 84 10
all 85
imp 86 10
z
s 88
s 89
+ 90 2
* 89 6
s 92
= 91 93
imp 94 10
all 95
imp 96 10
* 2 93
+ 98 89
= 14 99
imp 100 10
all 101
imp 102 10
imp 103 10
imp 97 104
imp 105 10
s 40
= 25 107
imp 108 10
all 109
imp 110 10
* 24 6
s 112
+ 113 2
s 24
* 115 0
s 116
= 114 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 112
= 4 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
imp 64 130
imp 111 131
all 132
all 133
s 82
+ 135 2
s 26
s 137
* 138 6
s 139
= 136 140
imp 141 10
all 142
imp 143 10
* 2 140
+ 145 82
= 14 146
imp 147 10
all 148
imp 149 10
imp 150 10
imp 144 151
imp 152 10
imp 153 10
imp 134 154
imp 155 10
imp 156 10
imp 106 157
imp 158 10
imp 159 10
all 160
imp 161 10
imp 162 10
all 163
imp 164 10
= 25 6
imp 166 10
all 167
imp 168 10
= 32 82
imp 170 10
all 171
imp 172 10
* 6 2
* 1 4
s 175
= 174 176
imp 177 10
all 178
imp 179 10
* 24 4
s 181
= 174 182
imp 183 10
all 184
imp 185 10
= 2 89
imp 186 187
imp 180 188
all 189
imp 173 190
imp 169 191
imp 165 192
imp 87 193
all 194
all 195
all 196
all 197
all 198
+ 6 2
= 200 4
imp 201 10
all 202
imp 203 10
imp 165 55
imp 204 205
all 206
all 207
all 208
all 209
imp 210 10
imp 199 211
imp 212 10
imp 213 10
imp 81 214
imp 215 10"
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
= 70 5
imp 747 89
all 748
imp 749 89
= 268 5
imp 751 89
all 752
imp 753 89
imp 750 754
imp 272 755
all 756
all 757
all 758
= 1 51
imp 298 760
imp 446 761
all 762
imp 527 761
all 764
imp 763 765
imp 272 766
all 767
all 768
all 769
imp 207 123
imp 750 771
all 772
all 773
= 48 5
imp 775 89
all 776
imp 777 89
imp 778 206
all 779
imp 298 119
imp 750 781
all 782
all 783
= 59 51
imp 785 89
all 786
imp 787 89
imp 788 760
all 789
imp 231 89
all 791
imp 792 89
imp 793 206
all 794
= 268 18
imp 796 89
all 797
imp 798 89
imp 799 754
imp 272 800
all 801
all 802
all 803
+ 378 51
= 59 805
imp 806 89
all 807
imp 808 89
imp 809 761
all 810
all 811
all 812
imp 405 216
imp 132 206
imp 815 89
imp 814 816
imp 817 89
imp 818 89
all 819
imp 820 89
all 821
all 822
imp 298 298
imp 102 824
all 825
imp 826 89
imp 92 827
imp 828 89
imp 829 89
imp 102 830
imp 831 89
all 832
+ 69 1
= 834 127
imp 835 89
imp 453 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 259 844
all 845
all 846
= 17 0
= 1 127
imp 848 849
+ 268 5
= 851 142
imp 852 89
all 853
imp 854 89
imp 855 89
imp 453 856
imp 857 89
imp 523 858
imp 859 89
imp 850 860
imp 861 89
imp 838 862
all 863
all 864
all 865
all 866
= 5 0
= 1 17
imp 868 869
+ 70 5
= 871 127
imp 872 89
all 873
imp 874 89
imp 875 89
imp 409 876
imp 877 89
imp 255 878
imp 879 89
imp 870 880
imp 881 89
imp 882 89
all 883
imp 884 89
all 885
all 886
imp 446 298
imp 527 888
all 889
imp 890 89
imp 298 891
imp 892 89
imp 893 89
imp 446 894
imp 895 89
imp 527 298
imp 446 897
all 898
imp 899 89
imp 446 900
imp 901 89
imp 902 89
imp 298 903
imp 904 89
imp 896 905
all 906
all 907
all 908
imp 799 272
imp 754 910
all 911
all 912
all 913
+ 17 163
+ 0 268
= 915 916
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 750
all 924
all 925
* 394 5
+ 142 927
* 394 1
+ 127 929
= 928 930
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
+ 127 927
+ 17 929
= 938 939
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
= 928 939
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 946 953
imp 937 954
all 955
all 956
all 957
all 958
* 142 5
+ 127 960
* 142 1
+ 17 962
= 961 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
+ 17 960
+ 127 962
= 971 972
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 970 979
all 980
all 981
all 982
= 962 127
imp 984 89
all 985
imp 986 89
imp 970 946
imp 987 988
all 989
all 990
all 991
all 992
imp 750 923
all 994
all 995
imp 398 298
imp 527 997
all 998
imp 999 89
imp 527 1000
imp 1001 89
imp 1002 89
imp 446 1003
imp 1004 89
imp 446 997
all 1006
imp 1007 89
imp 527 1008
imp 1009 89
imp 1010 89
imp 298 1011
imp 1012 89
imp 1005 1013
imp 937 1014
all 1015
all 1016
all 1017
all 1018
imp 848 868
= 7 142
imp 1021 89
all 1022
imp 1023 89
+ 378 1
= 1025 142
imp 1026 89
imp 1024 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 523 1032
imp 1033 89
imp 1020 1034
imp 1035 89
imp 838 1036
all 1037
all 1038
all 1039
all 1040
imp 868 206
imp 255 841
imp 1043 89
imp 1042 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
all 1049
all 1050
= 695 394
imp 1052 89
all 1053
imp 1054 89
* 142 127
+ 1056 17
= 1057 394
imp 1058 89
imp 1055 1059
imp 1060 89
= 7 394
imp 1062 89
all 1063
imp 1064 89
+ 960 1
= 1066 394
imp 1067 89
imp 1065 1068
imp 1069 89
= 127 5
= 17 1
imp 1072 89
imp 1071 1073
imp 1074 89
imp 1070 1075
imp 1061 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
imp 862 838
imp 1036 1084
imp 523 1085
all 1086
all 1087
all 1088
all 1089
imp 862 835
imp 1036 1091
all 1092
all 1093
all 1094
all 1095
+ 142 268
= 915 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 882 1104
all 1105
all 1106
all 1107
= 127 0
= 5 17
imp 1109 1110
= 184 142
imp 1112 89
all 1113
imp 1114 89
+ 962 17
= 1116 127
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 389 1123
imp 1124 89
imp 1111 1125
imp 1126 89
imp 398 897
all 1128
imp 1129 89
imp 446 1130
imp 1131 89
imp 1132 89
imp 527 1133
imp 1134 89
imp 1013 1135
imp 1127 1136
all 1137
all 1138
all 1139
all 1140
imp 896 89
all 1142
imp 1143 89
imp 405 1144
all 1145
all 1146
all 1147
all 1144
all 1149
* 378 1
= 1151 163
imp 1152 89
all 1153
imp 1154 89
imp 750 1155
all 1156
all 1157
all 1158
imp 848 89
imp 1155 750
imp 1160 1161
all 1162
all 1163
all 1164
= 268 394
imp 1166 89
all 1167
imp 1168 89
= 268 142
imp 1170 89
all 1171
imp 1172 89
= 59 542
imp 1174 89
all 1175
imp 1176 89
imp 398 527
imp 1177 1178
all 1179
imp 1180 89
imp 1173 1181
imp 1182 89
imp 1183 89
imp 1169 1184
imp 1185 89
* 17 394
= 59 1187
imp 1188 89
all 1189
imp 1190 89
* 17 142
= 59 1192
imp 1193 89
all 1194
imp 1195 89
* 17 127
= 59 1197
imp 1198 89
all 1199
imp 1200 89
imp 1196 1201
imp 1191 1202
imp 1186 1203
all 1204
all 1205
all 1206
all 1207
all 1208
imp 119 750
all 1210
all 1211
= 55 17
imp 1213 89
all 1214
imp 1215 89
imp 298 788
imp 446 1217
all 1218
imp 1219 89
imp 97 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 763 1225
all 1226
all 1227
imp 446 760
imp 298 1229
all 1230
= 59 378
imp 1232 89
all 1233
imp 1234 89
imp 1235 446
imp 446 1235
imp 1237 89
imp 1236 1238
imp 1239 89
imp 1231 1240
all 1241
all 1242
all 1243
imp 147 129
= 128 142
imp 1246 89
all 1247
imp 1248 89
imp 1249 206
imp 1250 89
imp 1245 1251
imp 1252 89
imp 1253 298
all 1254
+ 161 51
= 59 1256
imp 1257 89
all 1258
imp 1259 89
imp 809 760
imp 1260 1261
all 1262
imp 1255 1263
all 1264
all 1265
all 1266
s 51
+ 1268 1
* 51 5
s 1270
= 1269 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 51
= 17 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
= 184 0
imp 1285 89
all 1286
imp 1287 89
* 183 5
s 1289
+ 1290 1
s 183
* 1292 127
s 1293
= 1291 1294
imp 1295 89
all 1296
imp 1297 89
* 1 1294
+ 1299 1289
= 142 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
imp 355 1307
imp 1288 1308
all 1309
all 1310
imp 1284 89
imp 1311 1312
imp 1313 89
imp 1314 89
imp 1284 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
* 183 720
s 1324
= 7 1325
imp 1326 89
all 1327
imp 1328 89
v n9
* 1 1325
+ 1331 5
= 1330 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1329 1337
imp 1338 89
imp 1339 558
imp 541 1340
all 1341
all 1342
= 184 127
imp 1344 89
all 1345
imp 1346 89
= 394 673
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 671 1352
imp 1353 89
imp 1354 558
imp 1347 1355
imp 1343 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
imp 713 1308
all 1365
all 1366
imp 709 89
imp 1367 1368
imp 1369 89
imp 1370 89
imp 1284 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
s 542
= 184 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 1308
all 1385
all 1386
* 591 127
s 1388
+ 1389 1
s 591
* 1391 5
s 1392
= 1390 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 1388
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1387 1407
imp 1408 89
imp 1409 89
imp 1284 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1379 1418
all 1419
all 1420
imp 1379 89
all 1422
imp 1423 89
all 1424
= 695 1393
imp 1426 89
all 1427
imp 1428 89
+ 1398 127
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
imp 1437 89
imp 1387 1438
imp 1439 89
imp 1440 89
imp 1284 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
= 184 549
imp 1450 89
all 1451
imp 1452 89
imp 1453 1308
all 1454
all 1455
* 593 5
s 1457
= 695 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 127
= 17 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
imp 1471 89
imp 1456 1472
imp 1473 89
imp 1474 89
imp 1284 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
* 183 1
= 5 1484
imp 1485 89
imp 1483 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1449 1491
all 1492
all 1493
imp 1379 750
imp 255 1495
all 1496
all 1497
= 695 1271
imp 1499 89
all 1500
imp 1501 89
+ 1276 127
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 1311 1511
imp 1512 89
imp 1513 89
imp 1284 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 760
all 1523
= 592 1458
imp 1525 89
all 1526
imp 1527 89
+ 1463 142
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 1536 89
imp 1456 1537
imp 1538 89
imp 1539 89
imp 1284 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1483 119
imp 1548 1549
all 1550
all 1551
all 1552
+ 720 542
= 184 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 1308
all 1559
all 1560
+ 542 142
s 1562
* 1563 5
s 1564
= 695 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 127
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
imp 1578 89
imp 1561 1579
imp 1580 89
imp 1581 89
imp 1284 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 754
all 1591
all 1592
imp 1379 1593
all 1594
all 1595
= 184 720
imp 1597 89
all 1598
imp 1599 89
imp 1600 1308
all 1601
all 1602
* 1380 5
s 1604
= 592 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 142
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1603 1619
imp 1620 89
imp 1621 89
imp 1284 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1483 750
imp 1630 1631
all 1632
all 1633
imp 123 1634
all 1635
all 1636
imp 1379 754
all 1638
imp 123 1639
imp 255 1640
all 1641
all 1642
+ 394 1
= 1644 142
imp 1645 89
all 1646
imp 1647 89
s 720
= 184 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 1308
all 1654
all 1655
+ 593 1
s 1380
* 1658 5
s 1659
= 1657 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 394
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1656 1674
imp 1675 89
imp 1676 89
imp 1284 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
= 59 458
imp 1686 89
all 1687
imp 1688 89
= 59 667
imp 1690 89
all 1691
imp 1692 89
imp 1693 760
imp 1689 1694
all 1695
imp 1065 1696
imp 201 1697
imp 1685 1698
imp 1648 1699
all 1700
all 1701
all 1702
all 1703
all 1704
imp 1379 259
all 1706
all 1707
imp 1379 123
all 1709
all 1710
imp 1685 337
imp 393 1712
all 1713
all 1714
all 1715
all 1716
imp 1717 89
imp 1705 1718
imp 1719 89
hyp
mp 746 1721 1721
mp 1705 1721 1721
mp 1717 1723 1721
intro 1724
mp 1720 1722 1725
intro 1726
intro 1727
= 592 333
imp 1729 89
all 1730
imp 1731 89
= 7 591
imp 1733 89
all 1734
imp 1735 89
= 184 593
imp 1737 89
all 1738
imp 1739 89
= 1657 5
imp 1741 89
all 1742
imp 1743 89
imp 1744 201
imp 1740 1745
* 6 17
s 1747
= 695 17
imp 1749 89
all 1750
imp 1751 89
= 695 5
imp 1753 89
all 1754
imp 1755 89
imp 123 1756
imp 1752 1757
all 1758
spec 140 208 1721
spec 1759 313 1760
spec 1746 1748 1761
spec 190 1 1721
spec 189 127 1763
mp 393 1764 1721
mp 1736 1762 1765
= 128 333
imp 1767 89
all 1768
imp 1769 89
= 592 127
imp 1771 89
all 1772
imp 1773 89
= 1657 142
imp 1775 89
all 1776
imp 1777 89
imp 665 1744
imp 1778 1779
+ 1380 1
= 1781 17
imp 1782 89
all 1783
imp 1784 89
= 1781 5
imp 1786 89
all 1787
imp 1788 89
imp 123 1789
imp 1785 1790
all 1791
spec 140 313 1721
spec 1792 17 1793
spec 1780 1748 1794
s 1330
= 184 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 1308
all 1801
all 1802
s 549
s 1804
* 1805 5
s 1806
= 695 1807
imp 1808 89
all 1809
imp 1810 89
* 1 1807
+ 1812 127
= 17 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1811 1818
imp 1819 89
imp 1820 89
imp 1803 1821
imp 1822 89
imp 1823 89
imp 1284 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 1744
spec 1710 313 1721
spec 1833 17 1834
mp 1685 1835 1721
mp 1774 1795 1836
+ 332 1
= 1838 333
imp 1839 89
all 1840
imp 1841 89
= 128 332
imp 1843 89
all 1844
imp 1845 89
= 143 457
imp 1847 89
all 1848
imp 1849 89
+ 457 1
= 1851 5
imp 1852 89
all 1853
imp 1854 89
imp 1855 665
imp 1850 1856
= 1644 17
imp 1858 89
all 1859
imp 1860 89
= 1644 5
imp 1862 89
all 1863
imp 1864 89
imp 123 1865
imp 1861 1866
all 1867
spec 140 17 1721
spec 1868 1747 1869
spec 1857 1748 1870
* 51 127
+ 1872 1
= 1873 332
imp 1874 89
all 1875
imp 1876 89
= 128 1872
imp 1878 89
all 1879
imp 1880 89
* 51 142
= 143 1882
imp 1883 89
all 1884
imp 1885 89
+ 1882 1
= 1887 5
imp 1888 89
all 1889
imp 1890 89
imp 1891 665
imp 1886 1892
* 51 17
spec 1868 1894 1869
spec 1893 1747 1895
= 17 1894
= 127 1
imp 1898 665
spec 125 17 1721
spec 1899 1894 1900
= 1 1872
spec 56 17 1721
refl 1894
law 1904
subst 1902 1894 17 1903 1905
mp 1897 1901 1906
mp 1881 1896 1907
= 1838 332
imp 1909 89
all 1910
imp 1911 89
= 1887 457
imp 1913 89
all 1914
imp 1915 89
imp 1855 1891
imp 1916 1917
* 51 394
+ 1919 1
= 1920 17
imp 1921 89
all 1922
imp 1923 89
= 1920 5
imp 1925 89
all 1926
imp 1927 89
imp 123 1928
imp 1924 1929
all 1930
spec 140 1894 1721
spec 1931 1747 1932
spec 1918 1747 1933
= 128 127
imp 1935 89
all 1936
imp 1937 89
= 246 183
imp 1939 89
all 1940
imp 1941 89
= 246 313
imp 1943 89
all 1944
imp 1945 89
* 313 5
= 1887 1947
imp 1948 89
all 1949
imp 1950 89
imp 665 1951
imp 1946 1952
= 246 591
imp 1954 89
all 1955
imp 1956 89
+ 1894 1
= 1958 598
imp 1959 89
all 1960
imp 1961 89
imp 123 1962
imp 1957 1963
all 1964
= 1958 163
imp 1966 89
all 1967
imp 1968 89
imp 123 1969
imp 523 1970
all 1971
all 1972
spec 172 51 1721
spec 1973 6 1974
spec 1965 17 1975
spec 1953 17 1976
spec 250 5 1721
mp 1942 1977 1978
spec 107 17 1721
mp 1938 1979 1980
mp 1877 1934 1981
= 1747 1747
= 332 1
imp 1984 1855
spec 125 1747 1721
spec 1985 1747 1986
refl 1747
law 1988
mp 1983 1987 1989
mp 1912 1982 1990
mp 1877 1908 1991
mp 1846 1871 1992
+ 1747 51
= 1994 1748
spec 1840 51 1721
+ 332 51
= 1997 1
* 5 17
+ 1999 17
+ 51 2000
= 1 333
= 333 1
+ 2000 51
+ 1197 127
+ 2005 51
= 2006 1
+ 51 17
+ 1999 2008
+ 1197 246
+ 1197 1
+ 51 2011
= 2010 2012
* 127 142
+ 2014 8
+ 2014 1
+ 5 2016
= 2015 2017
all 2018
spec 34 1999 1721
spec 2019 51 2020
spec 2013 17 2021
+ 17 51
+ 1999 2023
+ 127 51
+ 1197 2025
= 2026 2011
+ 1 127
= 128 2028
spec 15 17 1721
spec 2029 51 2030
refl 2024
law 2032
subst 2027 2023 2008 2031 2033
+ 2005 1
+ 1197 128
= 2035 2036
+ 2014 5
+ 2038 1
= 2039 2015
all 2040
spec 23 1999 1721
spec 2041 17 2042
spec 2037 51 2043
subst 2007 2024 2009 2034 2044
subst 2007 2009 2001 2022 2045
s 2000
= 1 2006
+ 2000 0
s 2049
+ 2005 0
s 2051
= 2052 208
add0 2000
law 2054
refl 2050
law 2056
subst 2053 2049 2000 2055 2057
addS 2000 0
law 2059
subst 2007 2050 2047 2058 2060
refl 2004
law 2062
subst 2048 2004 2047 2061 2063
= 333 208
+ 51 5
* 2066 17
* 2008 127
= 2068 1
+ 17 1999
spec 2029 1999 2030
+ 1894 1999
+ 1872 1197
+ 1 1197
= 2073 2074
refl 2072
law 2076
subst 2075 1894 17 1903 2077
* 2008 1
+ 55 70
= 2079 2080
* 2066 1
+ 55 59
= 2082 2083
all 2084
spec 80 51 1721
spec 2085 5 2086
spec 2081 17 2087
subst 2069 2072 2070 2078 2088
subst 2069 2070 2000 2071 2089
* 1 127
= 332 2091
= 183 1
+ 5 51
= 25 42
spec 15 5 1721
spec 2095 51 2096
= 1 2023
= 2023 1
+ 5 0
s 2100
+ 17 0
s 2102
= 2103 208
add0 5
law 2105
refl 2101
law 2107
subst 2104 2100 5 2106 2108
addS 5 0
law 2110
subst 2099 2101 6 2109 2111
refl 2094
law 2113
subst 2098 2094 6 2112 2114
subst 2093 2094 2066 2097 2115
subst 2092 6 2066 2116 1989
subst 1984 2067 2000 2090 2117
refl 1748
law 2119
subst 2065 1747 2000 2118 2120
subst 2003 2047 2004 2064 2121
subst 2003 2004 2001 2046 2122
subst 2002 1748 2001 2123 2120
+ 1 51
= 1997 2125
refl 1994
law 2127
subst 2126 1747 2000 2118 2128
subst 1998 2004 2001 2046 2129
subst 1998 2001 1748 2124 2130
mp 1995 1996 2131
intro 2132
mp 1842 1993 2133
mp 1770 1837 2134
mp 1732 1766 2135
intro 2136
intro 2137
gen 2138
gen 2139
gen 2140
gen 2141
mp 1717 1728 2142
intro 2143
imp 868 89
imp 207 136
imp 754 2146
spec 773 5 1721
spec 2147 1 2148
imp 1483 754
imp 523 2150
spec 1497 5 1721
spec 2151 1 2152
= 0 5
imp 2154 89
= 2 17
imp 2156 89
all 2157
imp 2158 89
= 0 1
imp 2160 89
imp 2161 259
imp 112 2162
spec 225 0 1721
spec 2163 5 2164
spec 112 5 1721
mp 2159 2165 2166
refl 0
law 2168
subst 206 0 5 1721 2169
mp 868 1721 2170
intro 2171
mp 2155 2167 2172
mp 255 2153 2173
mp 1379 2174 1721
mp 750 2149 2175
imp 259 2161
spec 204 0 1721
spec 2177 1 2178
imp 1483 259
spec 1707 5 1721
spec 2180 1 2181
mp 1379 2182 1721
mp 259 2179 2183
= 1 5
refl 1
law 2186
subst 2185 1 0 1721 2187
mp 2160 2184 2188
intro 2189
mp 207 2176 2190
mp 123 1721 2191
intro 2192
refl 5
law 2194
subst 869 5 0 1721 2195
spec 112 1 1721
subst 219 0 5 2196 2197
mp 123 1721 2198
intro 2199
mp 2145 2193 2200
intro 2201
dne 2202
intro 2203
gen 2204
gen 2205
mp 1711 2144 2206
intro 2207
imp 1449 259
all 2209
imp 1707 2210
all 2211
imp 1522 259
all 2213
ind 1707
spec 1523 1 1721
mp 1522 2216 1721
subst 2185 1 51 2217 2187
spec 250 0 1721
subst 259 51 1 2218 2219
intro 2220
gen 2221
mp 2214 2215 2222
= 184 1804
imp 2224 89
all 2225
imp 2226 89
imp 2227 1308
all 2228
all 2229
s 593
* 2231 5
s 2232
= 695 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 127
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
imp 2246 89
imp 2230 2247
imp 2248 89
imp 2249 89
imp 1284 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 695 1605
imp 2259 89
all 2260
imp 2261 89
+ 1610 127
= 17 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 2270 89
imp 1603 2271
imp 2272 89
imp 2273 89
imp 1284 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
= 5 318
imp 2283 89
imp 2282 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2258 2289
spec 1493 5 1721
spec 2290 1 2291
mp 1449 2292 1721
subst 869 5 1484 1721 2195
= 246 598
imp 2295 89
all 2296
imp 2297 89
imp 259 2298
imp 1957 2299
spec 266 183 1721
spec 2300 1 2301
spec 250 17 1721
mp 1946 2302 2303
imp 2282 259
spec 2305 1 1721
mp 1483 2306 1721
mp 259 2304 2307
subst 259 1484 5 2294 2308
intro 2309
mp 1485 1721 1721
intro 2311
intro 2312
mp 1487 1721 2313
intro 2314
dne 2315
mp 1485 2310 2316
intro 2317
mp 1483 1721 1721
intro 2319
intro 2320
mp 1487 1721 2321
intro 2322
dne 2323
mp 1483 2318 2324
intro 2325
mp 1488 2326 1721
mp 255 1721 2327
intro 2328
gen 2329
mp 1490 2293 2330
intro 2331
dne 2332
intro 2333
gen 2334
intro 2335
gen 2336
mp 2212 2223 2337
mp 1708 2208 2338
intro 2339
= 59 414
imp 2341 89
all 2342
imp 2343 89
imp 2344 760
imp 298 2345
all 2346
* 591 394
+ 2348 51
= 59 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 761
all 2354
* 208 17
+ 2356 51
s 2356
* 6 127
+ 2359 51
= 2360 1
* 1 17
+ 2362 17
+ 51 2363
s 2359
= 1 2365
= 2365 1
+ 2363 51
* 5 127
+ 2369 127
+ 2370 51
= 2371 1
+ 2362 2008
+ 2369 246
+ 2369 1
+ 51 2375
= 2374 2376
+ 1192 8
+ 1192 1
+ 5 2379
= 2378 2380
all 2381
spec 34 2362 1721
spec 2382 51 2383
spec 2377 17 2384
+ 2362 2023
+ 2369 2025
= 2387 2375
refl 2386
law 2389
subst 2388 2023 2008 2031 2390
+ 2370 1
+ 2369 128
= 2392 2393
+ 1192 5
+ 2395 1
= 2396 2378
all 2397
spec 23 2362 1721
spec 2398 17 2399
spec 2394 51 2400
subst 2372 2386 2373 2391 2401
subst 2372 2373 2364 2385 2402
s 2363
= 1 2371
+ 2363 0
s 2406
+ 2370 0
s 2408
= 2409 208
add0 2363
law 2411
refl 2407
law 2413
subst 2410 2406 2363 2412 2414
addS 2363 0
law 2416
subst 2372 2407 2404 2415 2417
refl 2368
law 2419
subst 2405 2368 2404 2418 2420
= 2365 208
= 2359 1
* 246 17
* 2066 127
= 2425 1
+ 17 2362
spec 2029 2362 2030
+ 1894 2362
+ 1872 2369
+ 1 2369
= 2430 2431
refl 2429
law 2433
subst 2432 1894 17 1903 2434
spec 2085 1 2086
spec 2084 17 2436
subst 2426 2429 2427 2435 2437
subst 2426 2427 2363 2428 2438
= 2359 2091
= 6 1
spec 15 1 1721
spec 14 51 2442
= 1 2094
= 2094 1
+ 1 0
s 2446
= 2101 208
add0 1
law 2449
refl 2447
law 2451
subst 2448 2446 1 2450 2452
addS 1 0
law 2454
subst 2445 2447 208 2453 2455
refl 2125
law 2457
subst 2444 2125 208 2456 2458
subst 2441 2125 246 2443 2459
refl 2356
law 2461
subst 2440 208 246 2460 2462
subst 2423 2424 2363 2439 2463
refl 2358
law 2465
subst 2422 2356 2363 2464 2466
subst 2367 2404 2368 2421 2467
subst 2367 2368 2364 2403 2468
subst 2366 2358 2364 2469 2466
= 2360 2125
refl 2357
law 2472
subst 2471 2356 2363 2464 2473
subst 2361 2368 2364 2403 2474
subst 2361 2364 2358 2470 2475
= 695 183
imp 2477 89
all 2478
imp 2479 89
imp 2480 185
imp 616 206
imp 2482 89
imp 2481 2483
imp 2484 89
imp 2485 527
all 2486
= 592 313
imp 2488 89
all 2489
imp 2490 89
imp 2491 2477
= 695 591
imp 2493 89
all 2494
imp 2495 89
imp 2496 206
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 298
all 2501
* 591 17
+ 2503 51
= 59 2504
imp 2505 89
all 2506
imp 2507 89
* 313 17
+ 2509 51
= 59 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 760
imp 2508 2515
all 2516
imp 2502 2517
= 1657 127
imp 2519 89
all 2520
imp 2521 89
= 592 17
imp 2522 2523
= 128 593
imp 2525 89
all 2526
imp 2527 89
imp 2528 206
imp 2529 89
imp 2524 2530
imp 2531 89
imp 2532 298
all 2533
* 593 17
+ 2535 51
= 59 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 1261
all 2541
imp 2534 2542
all 2543
spec 1266 6 1721
spec 2544 208 2545
spec 2518 17 2546
= 1781 1807
imp 2548 89
all 2549
imp 2550 89
+ 1812 542
= 17 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2551 2557
imp 2558 89
imp 2559 89
imp 1803 2560
imp 2561 89
imp 2562 89
imp 1284 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
v n10
s 2572
= 184 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 1308
all 2578
all 2579
s 1649
* 2581 5
s 2582
= 695 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 127
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 2580 2597
imp 2598 89
imp 2599 89
imp 1284 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 750
= 8 593
imp 2610 89
all 2611
imp 2612 89
spec 1642 1 1721
spec 1641 591 2614
spec 2163 1 2164
mp 112 2616 2197
= 183 6
s 313
+ 2619 1
= 2620 183
imp 2621 89
all 2622
imp 2623 89
+ 1391 1
= 2625 5
imp 2626 89
all 2627
imp 2628 89
= 313 1
imp 2630 89
imp 2629 2631
spec 204 183 1721
spec 2632 6 2633
= 592 5
imp 2635 89
all 2636
imp 2637 89
= 2625 6
imp 2639 89
all 2640
imp 2641 89
imp 2638 2642
spec 190 183 1721
spec 2643 5 2644
mp 1752 2645 1721
mp 2624 2634 2646
+ 183 0
+ 313 0
= 2649 1
= 2649 695
refl 2648
law 2652
subst 2651 0 1 2188 2653
subst 2650 184 6 1721 2654
= 1 2649
+ 2008 0
add0 2008
law 2658
= 2649 2446
= 1 2025
= 2025 1
+ 127 0
s 2663
= 2664 208
add0 17
law 2666
refl 2103
law 2668
subst 2665 2102 17 2667 2669
addS 17 0
law 2671
subst 2662 2103 183 2670 2672
refl 2023
law 2674
subst 2661 2023 183 2673 2675
subst 2630 2023 2008 2031 2676
subst 2660 183 2008 2677 2653
subst 2650 2657 2008 2659 2678
subst 2656 2648 2008 2679 2653
subst 2630 2008 2648 2680 2677
subst 2630 2648 6 2655 2681
mp 2618 2647 2682
intro 2683
subst 206 0 1 1721 2169
mp 206 2684 2685
intro 2686
mp 2161 2617 2687
mp 259 2615 2688
= 8 183
imp 2690 89
all 2691
imp 2692 89
= 25 313
imp 2694 89
all 2695
imp 2696 89
imp 1756 123
imp 2697 2698
spec 140 1 1721
spec 139 6 2700
spec 2699 591 2701
+ 1 183
= 2703 6
spec 2691 183 1721
+ 5 313
= 2706 1
+ 51 42
+ 313 5
= 1 2709
= 2709 1
+ 2008 1
+ 51 127
+ 2713 5
= 2714 1
+ 51 25
+ 51 150
= 2717 246
spec 2029 1 2030
refl 2716
law 2720
subst 2718 25 42 2719 2721
+ 2713 1
+ 51 128
= 2723 2724
+ 2066 1
+ 51 8
= 2726 2727
all 2728
spec 23 51 1721
spec 2729 17 2730
spec 2725 1 2731
subst 2715 2716 2708 2722 2732
= 2709 13
refl 184
law 2735
subst 2734 183 2008 2677 2736
subst 2711 2712 2708 2733 2737
subst 2710 184 2708 2738 2736
+ 1 2008
+ 5 246
= 2741 2727
spec 34 1 1721
spec 33 51 2743
spec 2742 17 2744
= 2706 8
refl 2703
law 2747
subst 2746 183 2008 2677 2748
subst 2707 2740 2708 2745 2749
subst 2707 2708 184 2739 2750
subst 2707 184 6 1721 2751
mp 2704 2705 2752
intro 2753
mp 2693 2702 2754
+ 542 1
= 2756 593
imp 2757 89
all 2758
imp 2759 89
= 695 549
imp 2761 89
all 2762
imp 2763 89
+ 549 1
= 2765 5
imp 2766 89
all 2767
imp 2768 89
imp 2769 1756
imp 2764 2770
imp 2523 89
all 2772
imp 2773 89
imp 123 2638
imp 2774 2775
all 2776
spec 140 6 1721
spec 2777 394 2778
spec 2771 591 2779
mp 713 2780 1721
= 1644 593
imp 2782 89
all 2783
imp 2784 89
= 2756 394
imp 2786 89
all 2787
imp 2788 89
= 2765 542
imp 2790 89
all 2791
imp 2792 89
= 2756 5
imp 2794 89
all 2795
imp 2796 89
imp 2797 2769
imp 2793 2798
+ 720 1
= 2800 17
imp 2801 89
all 2802
imp 2803 89
= 2800 5
imp 2805 89
all 2806
imp 2807 89
imp 123 2808
imp 2804 2809
all 2810
spec 140 394 1721
spec 2811 142 2812
spec 2799 591 2813
mp 2789 2814 1721
spec 117 142 1721
mp 2785 2815 2816
mp 2760 2781 2817
mp 1740 2755 2818
mp 2613 2689 2819
spec 2609 127 2820
mp 2571 2821 1721
intro 2822
mp 2481 1721 1721
intro 2824
intro 2825
mp 2484 1721 2826
intro 2827
dne 2828
= 592 6
imp 2830 89
all 2831
imp 2832 89
imp 665 2833
spec 190 17 1721
spec 2834 5 2835
= 128 313
imp 2837 89
all 2838
imp 2839 89
= 143 591
imp 2841 89
all 2842
imp 2843 89
imp 2638 665
imp 2844 2845
spec 1868 183 1869
spec 2846 5 2847
spec 117 17 1721
mp 2840 2848 2849
mp 1752 2850 1721
mp 132 2836 2851
mp 2480 2829 2852
mp 185 2823 2853
intro 2854
gen 2855
mp 2487 2547 2856
subst 2355 2357 2358 2476 2857
subst 2347 1994 1748 2131 2858
intro 2859
intro 2860
intro 2861
intro 2862
gen 2863
gen 2864
gen 2865
gen 2866
gen 2867
mp 1705 2340 2868
intro 2869
imp 2282 89
all 2871
spec 1424 17 1721
= 962 17
imp 2874 89
all 2875
imp 2876 89
= 962 5
imp 2878 89
all 2879
imp 2880 89
= 929 17
imp 2882 89
all 2883
imp 2884 89
= 929 5
imp 2886 89
all 2887
imp 2888 89
imp 750 2889
imp 2885 2890
* 542 1
= 2892 17
imp 2893 89
all 2894
imp 2895 89
= 2892 5
imp 2897 89
all 2898
imp 2899 89
imp 750 2900
imp 2896 2901
all 2902
spec 758 127 1721
spec 2903 1 2904
spec 2891 5 2905
= 246 394
imp 2907 89
all 2908
imp 2909 89
= 184 1330
imp 2911 89
all 2912
imp 2913 89
imp 2914 1308
all 2915
all 2916
* 1804 5
s 2918
= 695 2919
imp 2920 89
all 2921
imp 2922 89
* 1 2919
+ 2924 127
= 17 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2923 2930
imp 2931 89
imp 2932 89
imp 2917 2933
imp 2934 89
imp 2935 89
imp 1284 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 2889
imp 2910 2945
spec 1497 127 1721
spec 2946 1 2947
mp 389 2948 1721
mp 2282 2949 1721
mp 2881 2906 2950
= 592 2919
imp 2952 89
all 2953
imp 2954 89
+ 2924 142
= 17 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2955 2961
imp 2962 89
imp 2963 89
imp 2917 2964
imp 2965 89
imp 2966 89
imp 1284 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2282 750
imp 2975 2976
= 184 2572
imp 2978 89
all 2979
imp 2980 89
imp 2981 1308
all 2982
all 2983
* 1649 5
s 2985
= 592 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 142
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 2999 89
imp 2984 3000
imp 3001 89
imp 3002 89
imp 1284 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2944 750
imp 3011 3012
all 3013
v n11
= 184 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 1308
all 3020
all 3021
* 1796 5
s 3023
= 592 3024
imp 3025 89
all 3026
imp 3027 89
* 1 3024
+ 3029 142
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
imp 3037 89
imp 3022 3038
imp 3039 89
imp 3040 89
imp 1284 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 1631
all 3050
all 3051
imp 1865 3052
spec 1636 127 1721
spec 3053 17 3054
mp 147 3055 1721
spec 3014 1 3056
spec 2977 5 3057
mp 2282 3058 1721
mp 1548 3059 1721
mp 298 2951 3060
mp 2877 1721 3061
intro 3062
gen 3063
mp 2872 2873 3064
intro 3065
dne 3066
intro 3067
gen 3068
intro 3069
intro 3070
gen 3071
gen 3072
mp 1643 2870 3073
intro 3074
+ 1330 394
= 184 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 1308
all 3081
all 3082
+ 549 127
s 3084
* 3085 5
s 3086
= 592 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 142
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3083 3101
imp 3102 89
imp 3103 89
imp 1284 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
+ 2572 542
= 184 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 1308
all 3118
all 3119
+ 720 142
s 3121
* 3122 5
s 3123
= 695 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 127
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
imp 3137 89
imp 3120 3138
imp 3139 89
imp 3140 89
imp 1284 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 2881
+ 3015 542
= 184 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 1308
all 3156
all 3157
+ 1330 142
s 3159
* 3160 5
s 3161
= 695 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 127
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 89
imp 3158 3176
imp 3177 89
imp 3178 89
imp 1284 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 2889
all 3188
= 1657 2919
imp 3190 89
all 3191
imp 3192 89
+ 2924 394
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3201 89
imp 2917 3202
imp 3203 89
imp 3204 89
imp 1284 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
= 695 2986
imp 3214 89
all 3215
imp 3216 89
+ 2991 127
= 17 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3217 3223
imp 3224 89
imp 3225 89
imp 2984 3226
imp 3227 89
imp 3228 89
imp 1284 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
v n12
+ 3238 542
= 184 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 1308
all 3244
all 3245
+ 2572 142
s 3247
* 3248 5
s 3249
= 695 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 127
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
imp 3263 89
imp 3246 3264
imp 3265 89
imp 3266 89
imp 1284 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 754
all 3276
all 3277
imp 3237 3278
spec 1595 142 1721
spec 3279 17 3280
mp 3213 3281 1721
spec 3189 1 3282
spec 3150 5 3283
imp 541 1308
all 3285
all 3286
s 1947
= 1657 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 394
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
imp 3301 89
imp 3287 3302
imp 3303 89
imp 3304 89
imp 1284 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
= 1 505
refl 143
law 3315
subst 3314 143 127 1721 3316
subst 3313 127 143 3317 1721
mp 3112 3284 3318
mp 272 1721 3319
intro 3320
gen 3321
mp 146 1721 3322
intro 3323
dne 3324
intro 3325
intro 3326
gen 3327
gen 3328
intro 3329
gen 3330
gen 3331
mp 1637 3075 3332
intro 3333
+ 720 1380
= 184 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 1308
all 3340
all 3341
+ 542 591
s 3343
* 3344 5
s 3345
= 695 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 127
= 17 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3359 89
imp 3342 3360
imp 3361 89
imp 3362 89
imp 1284 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 754
all 3372
imp 1592 3373
all 3374
+ 549 0
= 184 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 1308
all 3381
all 3382
+ 394 0
s 3384
* 3385 5
s 3386
= 695 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 127
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
imp 3383 3401
imp 3402 89
imp 3403 89
imp 1284 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 750
all 3413
ind 1592
imp 1072 754
spec 1211 5 1721
spec 3416 1 3417
= 1657 1605
imp 3419 89
all 3420
imp 3421 89
+ 1610 394
= 17 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3422 3428
imp 3429 89
imp 3430 89
imp 1603 3431
imp 3432 89
imp 3433 89
imp 1284 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 2282 1072
imp 3442 3443
imp 2944 119
imp 2975 3445
all 3446
spec 1552 17 1721
spec 3447 5 3448
spec 3444 1 3449
mp 1548 3450 1721
= 592 3288
imp 3452 89
all 3453
imp 3454 89
+ 3293 142
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3455 3461
imp 3462 89
imp 3463 89
imp 3287 3464
imp 3465 89
imp 3466 89
imp 1284 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
subst 3475 2102 17 2667 1721
mp 1483 3451 3476
mp 119 3418 3477
intro 3478
gen 3479
mp 3414 3415 3480
+ 1330 549
= 184 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 1308
all 3487
all 3488
+ 549 394
s 3490
* 3491 5
s 3492
= 695 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 127
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
imp 3506 89
imp 3489 3507
imp 3508 89
imp 3509 89
imp 1284 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
s 148
* 3519 1
= 5 3520
imp 3521 89
imp 3518 3522
imp 3523 89
imp 3524 89
all 3525
s 1554
= 184 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 1308
all 3532
all 3533
s 1563
* 3535 5
s 3536
= 695 3537
imp 3538 89
all 3539
imp 3540 89
* 1 3537
+ 3542 127
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3541 3548
imp 3549 89
imp 3550 89
imp 3534 3551
imp 3552 89
imp 3553 89
imp 1284 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
s 3482
= 184 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 1308
all 3568
all 3569
s 3491
* 3571 5
s 3572
= 695 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 127
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3570 3587
imp 3588 89
imp 3589 89
imp 1284 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
+ 2572 720
= 184 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 1308
all 3604
all 3605
* 3527 5
s 3607
= 695 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 127
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
imp 3621 89
imp 3606 3622
imp 3623 89
imp 3624 89
imp 1284 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
+ 394 127
s 3634
* 3635 1
= 5 3636
imp 3637 89
imp 3633 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3598 3643
spec 1493 150 1721
spec 3644 1 3645
+ 127 6
s 150
+ 142 183
= 3649 1
+ 5 127
+ 51 3651
= 1 3519
= 3519 1
+ 3651 51
+ 17 142
+ 3656 51
= 3657 1
+ 5 2713
+ 17 246
= 3660 2716
+ 127 8
+ 5 128
= 3662 3663
all 3664
spec 34 5 1721
spec 3665 51 3666
spec 3661 127 3667
+ 5 2025
+ 142 51
+ 17 3670
= 3671 25
+ 1 142
= 143 3673
spec 15 127 1721
spec 3674 51 3675
refl 3669
law 3677
subst 3672 2025 2713 3676 3678
+ 3656 1
+ 17 143
= 3680 3681
= 174 3662
all 3683
spec 23 5 1721
spec 3684 127 3685
spec 3682 51 3686
subst 3658 3669 3659 3679 3687
subst 3658 3659 3652 3668 3688
s 3651
= 1 3657
+ 3651 0
s 3692
+ 3656 0
s 3694
= 3695 208
add0 3651
law 3697
refl 3693
law 3699
subst 3696 3692 3651 3698 3700
addS 3651 0
law 3702
subst 3658 3693 3690 3701 3703
refl 3655
law 3705
subst 3691 3655 3690 3704 3706
= 3519 208
spec 3674 5 3675
refl 3648
law 3710
subst 3708 150 3651 3709 3711
subst 3654 3690 3655 3707 3712
subst 3654 3655 3652 3689 3713
subst 3653 3648 3652 3714 3711
+ 127 2066
+ 142 2008
= 3717 1
+ 51 148
= 3719 246
refl 2717
law 3721
subst 3720 150 3651 3709 3722
+ 142 246
+ 51 143
= 3724 3725
+ 394 8
+ 5 1644
= 3727 3728
all 3729
spec 34 127 1721
spec 3730 51 3731
spec 3726 5 3732
subst 3718 2717 3652 3723 3733
= 3649 143
refl 3647
law 3736
subst 3735 6 2066 2116 3737
subst 3650 3716 3652 3734 3738
subst 3650 3652 3648 3715 3739
subst 3475 3647 3648 3740 1721
mp 3562 3646 3741
subst 869 5 3520 1721 2195
* 1 3519
* 5 3635
= 3745 1
* 1 142
+ 2362 3747
+ 1 3748
* 3635 5
= 1 3750
= 3750 1
+ 51 3656
* 3753 1
+ 127 394
+ 51 3755
* 3756 5
= 3757 1
* 3656 1
+ 55 3759
* 3755 5
+ 1270 3761
= 3762 1
+ 1 3759
+ 5 3761
= 3765 8
= 3761 1
+ 70 962
+ 163 927
= 3769 1
+ 2362 962
+ 2369 927
= 3772 2375
* 1 394
= 929 3774
spec 66 142 1721
spec 3775 1 3776
refl 3771
law 3778
subst 3773 962 3747 3777 3779
+ 1 927
= 3769 3781
= 268 2091
spec 66 17 1721
spec 3783 1 3784
refl 3768
law 3786
subst 3782 70 2362 3785 3787
subst 3770 3771 3748 3780 3788
* 3755 1
+ 268 929
= 3790 3791
+ 142 5
* 3793 1
+ 962 59
= 3794 3795
all 3796
spec 80 17 1721
spec 3797 142 3798
spec 3792 1 3799
subst 3767 3768 3748 3789 3800
refl 3764
law 3802
subst 3766 3759 3748 3801 3803
+ 1 3761
= 3762 3805
spec 56 1 1721
refl 3760
law 3808
subst 3806 55 1 3807 3809
subst 3763 3764 3749 3804 3810
* 3756 1
+ 55 3790
= 3812 3813
spec 2085 3656 2086
spec 3814 1 3815
subst 3758 3760 3749 3811 3816
= 3750 64
= 3635 1
+ 3755 51
= 3820 1
+ 51 142
+ 17 3822
+ 127 246
= 3824 2724
+ 142 8
+ 5 143
= 3826 3827
all 3828
spec 34 17 1721
spec 3829 51 3830
spec 3825 142 3831
+ 394 51
+ 127 3833
= 3834 128
+ 1 394
= 1644 3836
spec 15 142 1721
spec 3837 51 3838
refl 3671
law 3840
subst 3835 3670 3822 3839 3841
+ 3755 1
+ 127 1644
= 3843 3844
+ 3793 1
= 3846 3826
all 3847
spec 23 17 1721
spec 3848 142 3849
spec 3845 51 3850
subst 3821 3671 3823 3842 3851
subst 3821 3823 3753 3832 3852
s 3656
= 1 3820
+ 3755 0
s 3856
= 3857 208
add0 3656
law 3859
refl 3695
law 3861
subst 3858 3694 3656 3860 3862
addS 3656 0
law 3864
subst 3821 3695 3854 3863 3865
refl 3657
law 3867
subst 3855 3657 3854 3866 3868
= 3635 208
spec 3837 17 3838
refl 3519
law 3872
subst 3870 148 3656 3871 3873
subst 3819 3854 3657 3869 3874
subst 3819 3657 3753 3853 3875
refl 3520
law 3877
subst 3818 3519 3753 3876 3878
subst 3752 3754 3749 3817 3879
subst 3751 3520 3749 3880 3878
* 1 3753
* 5 3756
= 3883 1
* 1 3656
+ 52 3885
* 5 51
* 5 3755
+ 3887 3888
= 3889 1
+ 1 3885
+ 5 3888
= 3892 8
* 5 128
+ 2369 59
= 3894 3895
spec 74 1 1721
spec 73 17 3897
spec 3896 142 3898
refl 3891
law 3900
subst 3893 3885 3748 3899 3901
+ 1 3888
= 3889 3903
spec 53 1 1721
refl 3886
law 3906
subst 3904 52 1 3905 3907
subst 3890 3891 3749 3902 3908
* 5 246
+ 3887 59
= 3910 3911
spec 73 51 3897
spec 3912 3656 3913
subst 3884 3886 3749 3909 3914
= 3745 59
refl 3744
law 3917
subst 3916 3519 3753 3876 3918
subst 3746 3882 3749 3915 3919
subst 3746 3749 3520 3881 3920
= 929 69
imp 3922 89
all 3923
imp 3924 89
imp 2885 3925
= 2892 69
imp 3927 89
all 3928
imp 3929 89
imp 2896 3930
all 3931
spec 279 127 1721
spec 3932 1 3933
spec 3926 3519 3934
imp 3633 2889
spec 3936 1 1721
mp 3518 3937 1721
mp 2881 3935 3938
subst 2889 3744 3520 3921 3939
subst 2889 3520 5 3743 3940
intro 3941
mp 3521 1721 1721
intro 3943
intro 3944
mp 3523 1721 3945
intro 3946
dne 3947
mp 3521 3942 3948
intro 3949
mp 3518 1721 1721
intro 3951
intro 3952
mp 3523 1721 3953
intro 3954
dne 3955
mp 3518 3950 3956
intro 3957
mp 3524 3958 1721
mp 2877 1721 3959
intro 3960
gen 3961
mp 3526 3742 3962
intro 3963
dne 3964
intro 3965
gen 3966
intro 3967
gen 3968
mp 3375 3481 3969
intro 3970
gen 3971
gen 3972
mp 1596 3334 3973
intro 3974
= 592 2233
imp 3976 89
all 3977
imp 3978 89
+ 2238 142
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3979 3985
imp 3986 89
imp 3987 89
imp 2230 3988
imp 3989 89
imp 3990 89
imp 1284 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 2258 119
imp 3999 4000
all 4001
all 4002
imp 1552 4003
all 4004
= 592 1271
imp 4006 89
all 4007
imp 4008 89
+ 1276 142
= 17 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4009 4015
imp 4016 89
imp 4017 89
imp 1311 4018
imp 4019 89
imp 4020 89
imp 1284 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 1522 119
imp 4029 4030
all 4031
all 4032
ind 1552
spec 1523 5 1721
mp 4029 4035 1721
subst 1072 51 1 2218 4036
intro 4037
intro 4038
gen 4039
gen 4040
mp 4033 4034 4041
= 17 318
imp 4043 89
imp 2282 4044
imp 4045 89
imp 4046 89
all 4047
= 695 1660
imp 4049 89
all 4050
imp 4051 89
+ 1665 127
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 4060 89
imp 1656 4061
imp 4062 89
imp 4063 89
imp 1284 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
= 5 601
imp 4073 89
imp 2944 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4072 4079
spec 1493 17 1721
spec 4080 5 4081
mp 3999 4082 1721
= 17 601
imp 4084 89
imp 2944 4085
imp 4086 89
imp 4087 89
all 4088
= 592 1660
imp 4090 89
all 4091
imp 4092 89
+ 1665 142
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 1656 4102
imp 4103 89
imp 4104 89
imp 1284 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
* 593 1
= 5 4114
imp 4115 89
imp 3237 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 1832 4121
spec 1493 127 1721
spec 4122 5 4123
mp 4113 4124 1721
= 127 17
= 142 1
= 2535 1
mp 4084 1721 1721
intro 4129
intro 4130
mp 4086 1721 4131
intro 4132
dne 4133
refl 17
law 4135
subst 849 17 601 4134 4136
= 2535 4114
= 1657 2986
imp 4139 89
all 4140
imp 4141 89
+ 2991 394
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 2984 4151
imp 4152 89
imp 4153 89
imp 1284 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 3237 1072
imp 4162 4163
= 695 3024
imp 4165 89
all 4166
imp 4167 89
+ 3029 127
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 3022 4177
imp 4178 89
imp 4179 89
imp 1284 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 119
imp 3049 4189
all 4190
spec 4191 5 1721
spec 4164 1 4192
= 127 598
imp 4194 89
imp 2975 4195
mp 2975 1721 1721
intro 4197
intro 4198
mp 4196 1721 4199
intro 4200
dne 4201
mp 2975 4193 4202
mp 2944 1721 1721
intro 4204
intro 4205
mp 4086 1721 4206
intro 4207
dne 4208
mp 2944 4203 4209
refl 598
law 4211
subst 4138 5 1 4210 4212
subst 4128 601 17 4137 4213
mp 4194 1721 1721
intro 4215
intro 4216
mp 4196 1721 4217
intro 4218
dne 4219
subst 4127 598 17 4214 4220
mp 4126 1721 4221
intro 4222
gen 4223
mp 4089 4125 4224
intro 4225
dne 4226
mp 37 1721 4227
intro 4228
gen 4229
mp 4048 4083 4230
intro 4231
dne 4232
intro 4233
intro 4234
gen 4235
gen 4236
intro 4237
gen 4238
mp 4005 4042 4239
mp 1553 3975 4240
intro 4241
= 5 51
= 17 51
s 1894
= 592 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 142
= 127 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
= 7 4245
imp 4259 89
all 4260
imp 4261 89
+ 4250 5
= 127 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 1898
imp 4258 4271
s 1872
= 184 4273
imp 4274 89
all 4275
imp 4276 89
* 1 4273
+ 4278 17
= 142 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4277 4284
imp 4285 89
= 7 4273
imp 4287 89
all 4288
imp 4289 89
+ 4278 5
= 142 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
imp 4298 119
imp 4286 4299
all 4300
= 542 492
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 490 4306
imp 4307 89
= 542 647
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 646 4313
imp 4314 89
imp 4315 119
imp 4308 4316
all 4317
all 4318
all 4319
spec 660 5 1721
spec 4320 1 4321
spec 658 0 4322
spec 4301 17 4323
spec 4272 51 4324
mp 1510 4325 1721
mp 1284 4326 1721
intro 4327
mp 1510 1721 1721
intro 4329
intro 4330
mp 1512 1721 4331
intro 4332
dne 4333
mp 1510 4328 4334
intro 4335
mp 1311 1721 1721
intro 4337
intro 4338
mp 1512 1721 4339
intro 4340
dne 4341
mp 1311 4336 4342
intro 4343
mp 1513 1721 1721
intro 4345
intro 4346
mp 1515 1721 4347
intro 4348
dne 4349
mp 1513 4344 4350
intro 4351
mp 1284 1721 1721
intro 4353
intro 4354
mp 1515 1721 4355
intro 4356
dne 4357
mp 1284 4352 4358
intro 4359
mp 1516 4360 1721
mp 4244 1721 4361
intro 4362
gen 4363
mp 1518 1721 4364
intro 4365
dne 4366
mp 4243 1721 4367
intro 4368
gen 4369
mp 1521 1721 4370
intro 4371
dne 4372
intro 4373
gen 4374
mp 1524 4242 4375
intro 4376
= 17 208
imp 4378 89
all 4379
spec 367 5 1721
mp 255 4381 1721
= 17 58
imp 4383 89
imp 1379 4384
imp 4385 89
imp 4386 89
all 4387
imp 1740 1308
all 4389
all 4390
* 2619 5
s 4392
= 592 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 142
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
imp 4406 89
imp 4391 4407
imp 4408 89
imp 4409 89
imp 1284 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
spec 1493 1 1721
spec 1492 5 4419
subst 3313 17 208 1721 1721
mp 4418 4420 4421
spec 985 1 1721
= 960 1
subst 849 17 58 1721 4136
= 960 64
refl 268
law 4427
subst 4426 127 6 1721 4428
subst 4424 58 17 4425 4429
mp 269 4423 4430
intro 4431
intro 4432
mp 4383 1721 1721
intro 4434
intro 4435
mp 4385 1721 4436
intro 4437
dne 4438
mp 4383 4433 4439
intro 4440
mp 1379 1721 1721
intro 4442
intro 4443
mp 4385 1721 4444
intro 4445
dne 4446
mp 1379 4441 4447
intro 4448
mp 4386 4449 1721
mp 987 1721 4450
intro 4451
gen 4452
mp 4388 4422 4453
intro 4454
dne 4455
mp 272 1721 4456
intro 4457
gen 4458
mp 4380 4382 4459
intro 4460
dne 4461
intro 4462
intro 4463
gen 4464
gen 4465
mp 1498 4377 4466
intro 4467
imp 4048 89
= 127 601
imp 4470 89
imp 2944 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
s 2535
= 7 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 5
= 127 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
imp 4490 89
all 4491
= 394 348
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 337 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
all 4502
spec 365 5 1721
spec 4503 1 4504
spec 363 127 4505
= 142 4114
imp 4507 89
imp 3237 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
spec 4511 1 1721
= 142 1277
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 1275 4519
imp 4520 89
= 542 348
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 337 4526
imp 4527 89
= 542 1300
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 1298 4533
imp 4534 89
imp 4528 4535
imp 1600 4536
all 4537
all 4538
= 184 1605
imp 4540 89
all 4541
imp 4542 89
+ 1610 17
= 142 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 89
imp 4539 4552
imp 4553 89
imp 4554 89
imp 4521 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
spec 2942 17 1721
= 1269 4245
imp 4562 89
all 4563
imp 4564 89
+ 4250 51
= 127 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
* 1292 142
s 4574
= 1291 4575
imp 4576 89
all 4577
imp 4578 89
* 1 4575
+ 4580 1289
= 394 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4579 4586
imp 4587 89
imp 1354 4588
imp 1453 4589
all 4590
all 4591
imp 4592 4491
imp 4593 89
imp 4594 89
imp 4573 4595
imp 4596 89
spec 4558 5 1721
mp 4573 1721 1721
= 695 1649
imp 4600 89
all 4601
imp 4602 89
= 7 414
imp 4604 89
all 4605
imp 4606 89
* 1 414
+ 4608 5
= 542 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
+ 3288 1
* 2619 394
s 4618
= 4617 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 1947
= 542 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
imp 4616 4632
imp 4603 4633
* 1292 542
s 4635
= 1291 4636
imp 4637 89
all 4638
imp 4639 89
* 1 4636
+ 4641 1289
= 549 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4640 4647
imp 4648 89
imp 558 4649
imp 1800 4650
all 4651
spec 4652 5 1721
spec 4634 1 4653
= 2765 1804
imp 4655 89
all 4656
imp 4657 89
= 695 720
imp 4659 89
all 4660
imp 4661 89
imp 2808 1756
imp 4662 4663
spec 2777 542 2778
spec 4664 1380 4665
mp 1453 4666 1721
spec 117 542 1721
mp 4658 4667 4668
mp 2227 4654 4669
mp 1354 4670 1721
intro 4671
intro 4672
gen 4673
gen 4674
mp 4592 1721 4675
mp 4490 4676 1721
intro 4677
mp 4594 4599 4678
intro 4679
mp 4597 4598 4680
intro 4681
mp 4560 4561 4682
intro 4683
mp 2944 1721 4684
+ 1458 1
* 2231 17
s 4687
= 4686 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 1457
= 127 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
= 592 4688
imp 4702 89
all 4703
imp 4704 89
+ 4693 142
= 127 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
* 1658 127
s 4714
= 1657 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 394
= 142 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
= 7 4715
imp 4729 89
all 4730
imp 4731 89
+ 4720 5
= 142 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 4127
imp 4728 4741
* 1805 142
s 4743
= 184 4744
imp 4745 89
all 4746
imp 4747 89
* 1 4744
+ 4749 17
= 394 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
= 7 4744
imp 4758 89
all 4759
imp 4760 89
+ 4749 5
= 394 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
imp 4769 119
imp 4757 4770
all 4771
= 184 414
imp 4773 89
all 4774
imp 4775 89
+ 4608 17
= 542 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4616 119
imp 4784 4785
all 4786
all 4787
= 549 492
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 490 4793
imp 4794 89
= 549 647
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 646 4800
imp 4801 89
imp 4802 119
imp 4795 4803
all 4804
all 4805
all 4806
spec 660 17 1721
spec 4807 5 4808
spec 4788 591 4809
spec 4772 127 4810
spec 4742 601 4811
mp 4713 4812 1721
= 1657 593
imp 4814 89
all 4815
imp 4816 89
= 1781 1380
imp 4818 89
all 4819
imp 4820 89
* 1380 127
s 4822
= 7 4823
imp 4824 89
all 4825
imp 4826 89
* 1 4823
+ 4828 5
= 142 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4827 4834
imp 4835 89
+ 1605 1
= 4837 4715
imp 4838 89
all 4839
imp 4840 89
+ 4720 1604
= 142 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4841 4847
imp 4848 89
imp 4836 4849
imp 4821 4850
imp 2227 4589
all 4852
spec 4853 142 1721
spec 4851 1 4854
spec 107 591 1721
mp 4817 4855 4856
mp 4490 4857 1721
mp 4701 4813 4858
mp 4470 4685 4859
intro 4860
mp 4473 4514 4861
intro 4862
mp 4513 1721 4863
intro 4864
gen 4865
mp 4492 4506 4866
intro 4867
dne 4868
intro 4869
mp 1437 1721 1721
intro 4871
intro 4872
mp 1439 1721 4873
intro 4874
dne 4875
mp 1437 4870 4876
intro 4877
mp 1387 1721 1721
intro 4879
intro 4880
mp 1439 1721 4881
intro 4882
dne 4883
mp 1387 4878 4884
intro 4885
mp 1440 1721 1721
intro 4887
intro 4888
mp 1442 1721 4889
intro 4890
dne 4891
mp 1440 4886 4892
intro 4893
mp 1442 1721 4355
intro 4895
dne 4896
mp 1284 4894 4897
intro 4898
mp 1443 4899 1721
mp 4476 1721 4900
intro 4901
gen 4902
mp 1445 1721 4903
intro 4904
dne 4905
mp 4469 1721 4906
intro 4907
gen 4908
mp 1448 1721 4909
intro 4910
dne 4911
intro 4912
gen 4913
gen 4914
mp 1494 4468 4915
intro 4916
imp 1449 89
all 4918
imp 4919 89
imp 1424 4920
all 4921
imp 1522 89
all 4923
imp 4924 89
ind 1424
spec 4923 51 1721
mp 1323 4927 1721
intro 4928
mp 4925 4926 4929
imp 2258 89
all 4931
imp 4932 89
spec 4931 58 1721
* 593 127
s 4935
+ 4936 1
= 4937 2233
imp 4938 89
all 4939
imp 4940 89
+ 2238 4935
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
imp 4949 89
imp 2230 4950
imp 4951 89
imp 4952 89
imp 1284 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 1483 4961
spec 1420 5 1721
spec 4962 1 4963
mp 1379 4964 1721
mp 1418 4934 4965
intro 4966
mp 4933 1721 4967
intro 4968
gen 4969
mp 1423 1721 4970
intro 4971
dne 4972
intro 4973
gen 4974
mp 4922 4930 4975
mp 1425 4917 4976
intro 4977
* 593 142
s 4979
+ 4980 1
= 4981 2233
imp 4982 89
all 4983
imp 4984 89
+ 2238 4979
= 17 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4985 4991
imp 4992 89
imp 4993 89
imp 2230 4994
imp 4995 89
imp 4996 89
imp 1284 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
* 1380 394
s 5006
+ 5007 1
= 5008 1660
imp 5009 89
all 5010
imp 5011 89
+ 1665 5006
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 1656 5021
imp 5022 89
imp 5023 89
imp 1284 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 7 411
imp 5033 89
all 5034
imp 5035 89
* 1 411
+ 5037 5
= 542 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5036 5043
imp 5044 89
imp 5045 355
imp 1653 5046
all 5047
all 5048
imp 5049 89
imp 5020 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 558 355
imp 1800 5058
all 5059
all 5060
imp 5061 89
imp 1820 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
= 1330 722
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 719 5075
imp 5076 89
imp 5077 355
imp 713 5078
all 5079
all 5080
imp 5081 89
imp 709 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
all 5090
all 5091
spec 745 5 1721
spec 5092 1 5093
spec 743 313 5094
spec 5070 2509 5095
* 1804 542
s 5097
+ 5098 1
= 5099 1807
imp 5100 89
all 5101
imp 5102 89
+ 1812 5097
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
imp 5111 89
imp 1803 5112
imp 5113 89
imp 5114 89
imp 1284 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
* 1649 549
s 5124
+ 5125 1
= 5126 2583
imp 5127 89
all 5128
imp 5129 89
+ 2588 5124
= 17 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5130 5136
imp 5137 89
imp 5138 89
imp 2580 5139
imp 5140 89
imp 5141 89
imp 1284 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
= 127 1277
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 1275 5155
imp 5156 89
= 394 1300
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 1298 5162
imp 5163 89
imp 4499 5164
imp 1800 5165
all 5166
all 5167
= 127 5104
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5103 5173
imp 5174 89
imp 5175 89
imp 5168 5176
imp 5177 89
imp 5178 89
imp 5157 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
spec 5148 5 1721
spec 5182 1 1721
= 1269 4273
imp 5187 89
all 5188
imp 5189 89
+ 4278 51
= 142 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5190 5196
imp 5197 89
= 246 1380
imp 5199 89
all 5200
imp 5201 89
= 246 1804
imp 5203 89
all 5204
imp 5205 89
s 1882
= 7 5207
imp 5208 89
all 5209
imp 5210 89
* 1 5207
+ 5212 5
= 394 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5211 5218
imp 5219 89
imp 5220 4270
imp 5206 5221
spec 5048 0 1721
spec 5222 51 5223
spec 250 394 1721
mp 5202 5224 5225
mp 5198 5226 1721
mp 1284 1721 5227
= 5 549
imp 5229 89
* 1292 394
s 5231
= 1291 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 1289
= 542 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
+ 1292 1
= 5246 1649
imp 5247 89
all 5248
imp 5249 89
= 2620 1796
imp 5251 89
all 5252
imp 5253 89
* 2619 542
s 5255
= 7 5256
imp 5257 89
all 5258
imp 5259 89
* 1 5256
+ 5261 5
= 549 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5260 5267
imp 5268 89
* 2619 142
s 5270
= 7 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 5
= 394 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
imp 5269 5284
imp 5254 5285
imp 729 5045
imp 2577 5287
all 5288
spec 5289 6 1721
spec 5286 58 5290
= 2620 6
imp 5292 89
all 5293
imp 5294 89
imp 1756 5295
spec 190 6 1721
spec 5296 549 5297
mp 1600 5298 1721
mp 5250 5291 5299
= 695 1330
imp 5301 89
all 5302
imp 5303 89
* 313 542
s 5305
= 7 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 5
= 549 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
= 4617 5256
imp 5320 89
all 5321
imp 5322 89
+ 5261 1947
= 549 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
imp 5319 5331
imp 5304 5332
* 1292 549
s 5334
= 1291 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 1289
= 720 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
imp 729 5348
imp 2981 5349
all 5350
spec 5351 5 1721
spec 5333 1 5352
mp 1600 5353 1721
all 5289
s 3015
= 184 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 1340
all 5361
all 5362
= 695 1796
imp 5364 89
all 5365
imp 5366 89
imp 654 5319
imp 5367 5368
imp 5363 5369
s 3238
= 184 5371
imp 5372 89
all 5373
imp 5374 89
* 183 1330
s 5376
= 7 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 5
= 2572 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 729
imp 5375 5391
all 5392
all 5393
imp 5045 729
imp 2577 5395
imp 5394 5396
all 5397
* 183 2572
s 5399
= 7 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 5
= 3015 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
imp 5413 1339
imp 541 5414
all 5415
all 5416
imp 558 1339
imp 1347 5418
imp 5417 5419
all 5420
all 5421
* 183 3015
s 5423
= 7 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 5
= 3238 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
= 2572 551
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 548 5442
imp 5443 89
imp 5437 5444
imp 541 5445
all 5446
all 5447
= 720 673
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 671 5453
imp 5454 89
imp 5455 5390
imp 1347 5456
imp 5448 5457
all 5458
all 5459
all 5460
* 183 3238
s 5462
= 7 5463
imp 5464 89
all 5465
imp 5466 89
v n13
* 1 5463
+ 5469 5
= 5468 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5467 5475
imp 5476 89
imp 5477 558
imp 541 5478
all 5479
all 5480
imp 1354 5413
imp 1347 5482
imp 5481 5483
all 5484
all 5485
all 5486
all 5487
v n14
= 5489 1332
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 1329 5494
imp 5495 89
imp 5496 558
imp 541 5497
all 5498
all 5499
= 3238 551
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 548 5505
imp 5506 89
imp 1354 5507
imp 1347 5508
imp 5500 5509
all 5510
all 5511
all 5512
all 5513
all 5514
spec 1363 394 1721
spec 5515 142 5516
spec 5488 127 5517
spec 5461 17 5518
spec 5422 1804 5519
spec 5398 5 5520
spec 5370 1 5521
mp 5355 5522 1721
mp 1653 5523 1721
mp 355 5524 1721
mp 5045 5354 5525
mp 5245 5300 5526
intro 5527
= 25 720
imp 5529 89
all 5530
imp 5531 89
imp 1073 1756
imp 136 5533
spec 225 5 1721
spec 5534 549 5535
= 695 6
imp 5537 89
all 5538
imp 5539 89
imp 5540 136
spec 282 5 1721
spec 5541 549 5542
mp 1653 5543 1721
mp 5532 5536 5544
mp 5230 5545 1721
mp 1600 5528 5546
mp 1307 1721 5547
intro 5548
+ 1748 1
s 6
* 5551 142
s 5552
= 5550 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 1747
= 394 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
subst 869 5 549 1721 2195
+ 3024 1
s 1796
* 5569 142
s 5570
= 5568 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 3023
= 394 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
* 1649 127
s 5585
= 7 5586
imp 5587 89
all 5588
imp 5589 89
* 1 5586
+ 5591 5
= 142 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5590 5597
imp 5598 89
+ 1804 1
= 5600 5586
imp 5601 89
all 5602
imp 5603 89
+ 5591 549
= 142 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5604 5610
imp 5611 89
+ 1649 1
* 1796 142
s 5614
= 5613 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 720
= 394 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
= 7 5615
imp 5629 89
all 5630
imp 5631 89
+ 5620 5
= 394 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
= 549 1
imp 5640 5641
imp 5628 5642
* 2573 394
s 5644
= 184 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 17
= 542 5651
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
= 542 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5662 5668
imp 5669 89
imp 5670 119
imp 5658 5671
all 5672
= 184 5306
imp 5674 89
all 5675
imp 5676 89
+ 5311 17
= 549 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
imp 5319 119
imp 5685 5686
all 5687
all 5688
= 720 492
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 490 5694
imp 5695 89
= 720 647
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 646 5701
imp 5702 89
imp 5703 119
imp 5696 5704
all 5705
all 5706
all 5707
spec 660 127 1721
spec 5708 17 5709
spec 5689 549 5710
spec 5673 542 5711
spec 5643 1 5712
* 1649 394
s 5714
= 5600 5715
imp 5716 89
all 5717
imp 5718 89
* 1 5715
+ 5720 549
= 542 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5719 5726
imp 5727 89
= 5613 1649
imp 5729 89
all 5730
imp 5731 89
+ 1796 1
= 5733 1796
imp 5734 89
all 5735
imp 5736 89
* 1796 542
s 5738
= 7 5739
imp 5740 89
all 5741
imp 5742 89
* 1 5739
+ 5744 5
= 549 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5743 5750
imp 5751 89
imp 5752 5640
imp 5737 5753
spec 5289 549 1721
spec 5754 542 5755
spec 107 1804 1721
mp 5732 5756 5757
mp 5728 5758 1721
mp 5612 5713 5759
= 184 455
imp 5761 89
all 5762
imp 5763 89
* 1 455
+ 5765 17
= 394 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
subst 5773 5 549 1721 1721
mp 5599 5760 5774
subst 5584 542 1 5775 1721
subst 5566 549 5 5567 5776
mp 1307 1721 5777
intro 5778
mp 5230 5549 5779
intro 5780
dne 5781
intro 5782
intro 5783
gen 5784
gen 5785
mp 1656 1721 5786
mp 5020 5787 1721
intro 5788
mp 5023 5228 5789
intro 5790
mp 5026 5186 5791
intro 5792
mp 5184 5185 5793
intro 5794
intro 5795
mp 5049 1721 1721
intro 5797
intro 5798
mp 5051 1721 5799
intro 5800
dne 5801
mp 5049 5796 5802
intro 5803
mp 5020 1721 1721
intro 5805
intro 5806
mp 5051 1721 5807
intro 5808
dne 5809
mp 5020 5804 5810
intro 5811
mp 5052 5812 1721
mp 5150 1721 5813
intro 5814
gen 5815
mp 5054 1721 5816
intro 5817
dne 5818
mp 5123 1721 5819
intro 5820
gen 5821
mp 5057 5096 5822
intro 5823
dne 5824
intro 5825
mp 709 1721 1721
intro 5827
intro 5828
mp 1369 1721 5829
intro 5830
dne 5831
mp 709 5826 5832
intro 5833
mp 1367 1721 1721
intro 5835
intro 5836
mp 1369 1721 5837
intro 5838
dne 5839
mp 1367 5834 5840
intro 5841
mp 1370 1721 1721
intro 5843
intro 5844
mp 1372 1721 5845
intro 5846
dne 5847
mp 1370 5842 5848
intro 5849
mp 1372 1721 4355
intro 5851
dne 5852
mp 1284 5850 5853
intro 5854
mp 1373 5855 1721
mp 5032 1721 5856
intro 5857
gen 5858
mp 1375 1721 5859
intro 5860
dne 5861
mp 5005 1721 5862
intro 5863
gen 5864
mp 1378 1721 5865
intro 5866
dne 5867
intro 5868
gen 5869
gen 5870
mp 1421 4978 5871
intro 5872
* 313 549
s 5874
= 7 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 5
= 720 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
imp 5888 89
all 5889
imp 1339 89
all 5891
imp 5892 89
= 2572 348
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 337 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
all 5903
spec 365 542 1721
spec 5904 394 5905
spec 5893 5 5906
= 184 5875
imp 5908 89
all 5909
imp 5910 89
+ 5880 17
= 720 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5911 5917
imp 5918 89
* 591 720
s 5920
= 7 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 5
= 1330 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
* 591 542
s 5935
= 184 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 17
= 549 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
= 7 5936
imp 5950 89
all 5951
imp 5952 89
+ 5941 5
= 549 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5953 5959
imp 5960 89
imp 5961 119
imp 5949 5962
* 593 549
s 5964
= 184 5965
imp 5966 89
all 5967
imp 5968 89
* 1 5965
+ 5970 17
= 720 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5969 5976
imp 5977 89
= 7 5965
imp 5979 89
all 5980
imp 5981 89
+ 5970 5
= 720 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
imp 5990 119
imp 5978 5991
all 5992
* 313 720
s 5994
= 184 5995
imp 5996 89
all 5997
imp 5998 89
* 1 5995
+ 6000 17
= 1330 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 5999 6006
imp 6007 89
= 7 5995
imp 6009 89
all 6010
imp 6011 89
+ 6000 5
= 1330 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6012 6018
imp 6019 89
imp 6020 119
imp 6008 6021
all 6022
all 6023
= 2572 492
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 490 6029
imp 6030 89
= 2572 647
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 646 6036
imp 6037 89
imp 6038 119
imp 6031 6039
all 6040
all 6041
all 6042
spec 660 394 1721
spec 6043 142 6044
spec 6024 17 6045
spec 5993 1 6046
spec 5963 5 6047
= 695 142
imp 6049 89
all 6050
imp 6051 89
= 592 394
imp 6053 89
all 6054
imp 6055 89
imp 5934 5961
imp 6056 6057
imp 713 5391
all 6059
spec 6060 17 1721
spec 6058 1 6061
mp 6052 6062 1721
mp 5888 6063 1721
mp 4616 6048 6064
mp 4784 6065 1721
subst 5934 1 5 6066 1721
mp 5919 1721 6067
intro 6068
gen 6069
mp 5890 5907 6070
intro 6071
dne 6072
intro 6073
intro 6074
intro 6075
gen 6076
gen 6077
gen 6078
gen 6079
gen 6080
gen 6081
gen 6082
mp 1364 5873 6083
intro 6084
= 51 1277
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 1275 6090
imp 6091 89
= 51 348
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 337 6097
imp 6098 89
= 51 1300
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 1298 6104
imp 6105 89
imp 6099 6106
imp 1288 6107
all 6108
all 6109
imp 6092 89
imp 6110 6111
imp 6112 89
imp 6113 89
imp 6092 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
spec 1321 51 1721
* 51 51
s 6121
= 1269 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 51
= 51 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
* 183 51
s 6136
= 7 6137
imp 6138 89
all 6139
imp 6140 89
* 1 6137
+ 6142 5
= 51 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6141 6148
imp 6149 89
* 1292 51
s 6151
= 1291 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 1289
= 51 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
imp 6150 6165
imp 1288 6166
all 6167
all 6168
imp 6135 89
imp 6169 6170
imp 6171 89
imp 6172 89
imp 6135 6173
imp 6174 89
spec 6117 51 1721
+ 1268 0
= 6177 6122
spec 6124 0 1721
= 6177 1
+ 51 51
= 1 6122
= 6122 1
= 1 6181
= 6181 1
+ 51 0
s 6186
= 6187 208
add0 51
law 6189
refl 6187
law 6191
subst 6188 6186 51 6190 6192
addS 51 0
law 6194
subst 6185 6187 1268 6193 6195
refl 6181
law 6197
subst 6184 6181 1268 6196 6198
= 6122 208
spec 56 51 1721
refl 6122
law 6202
subst 6200 6121 51 6201 6203
subst 6183 1268 6181 6199 6204
subst 6182 6122 6181 6205 6203
+ 6181 0
add0 6181
law 6208
= 6177 2446
refl 6177
law 6211
subst 6210 1268 6181 6199 6212
subst 6180 6207 6181 6209 6213
subst 6180 6181 6122 6206 6214
mp 6178 6179 6215
intro 6216
mp 6126 1721 6217
* 0 6122
+ 6219 51
= 51 6220
spec 6130 0 1721
= 1 6220
= 6220 1
+ 0 51
spec 3 51 1721
= 6220 2125
= 6219 1
* 0 6181
spec 49 6181 1721
= 6219 48
refl 6219
law 6232
subst 6231 6122 6181 6205 6233
subst 6228 6229 0 6230 6234
refl 6220
law 6236
subst 6227 6219 0 6235 6237
subst 6224 6225 51 6226 6238
subst 6223 6220 51 6239 6237
mp 6221 6222 6240
intro 6241
mp 6132 6218 6242
intro 6243
mp 6135 1721 6244
= 184 17
imp 6246 89
all 6247
imp 6248 89
spec 196 5 1721
= 695 0
imp 6251 89
all 6252
imp 6253 89
imp 112 1756
imp 6254 6255
spec 2777 0 2778
spec 6256 5 6257
mp 1288 6258 1721
mp 2159 6259 2166
mp 6249 6250 6260
intro 6261
dne 6262
intro 6263
intro 6264
gen 6265
gen 6266
mp 6169 1721 6267
mp 6135 6268 6244
intro 6269
mp 6172 6245 6270
intro 6271
mp 6175 6176 6272
intro 6273
mp 6119 6120 6274
intro 6275
mp 1323 6085 6276
intro 6277
imp 1648 144
= 143 394
imp 6280 89
all 6281
imp 6282 89
imp 6283 206
imp 6284 89
imp 6279 6285
imp 6286 89
imp 6287 89
all 6288
= 25 394
imp 6290 89
all 6291
imp 6292 89
imp 6293 390
imp 1861 206
imp 6295 89
imp 6294 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
spec 822 17 1721
spec 6301 127 6302
= 70 127
imp 6304 89
all 6305
imp 6306 89
= 70 17
imp 6308 89
all 6309
imp 6310 89
imp 527 760
imp 446 6312
spec 6313 5 1721
spec 92 5 1721
mp 6311 6314 6315
imp 750 2881
imp 2877 6317
all 6318
spec 758 5 1721
spec 6319 1 6320
spec 756 17 6321
= 70 2369
imp 6323 89
all 6324
imp 6325 89
imp 6326 750
imp 750 6326
imp 6328 89
imp 6327 6329
all 6313
imp 398 760
imp 298 6332
all 6333
imp 1196 298
imp 298 1196
imp 6336 89
imp 6335 6337
imp 6338 89
imp 6334 6339
spec 1243 1 1721
spec 1242 17 6341
spec 6340 5 6342
mp 6331 6343 1721
mp 6327 1721 1721
intro 6345
intro 6346
mp 6330 6344 6347
intro 6348
dne 6349
imp 1648 89
= 1 2369
= 2091 0
mp 6284 1721 1721
intro 6354
intro 6355
mp 6286 1721 6356
intro 6357
dne 6358
imp 2797 89
= 8 542
imp 6361 89
all 6362
imp 6363 89
imp 6360 6364
spec 221 142 1721
spec 6365 127 6366
mp 6351 6367 1721
mp 6283 6359 6368
subst 2185 1 0 6369 2187
spec 49 17 1721
subst 6353 0 1 6370 6371
refl 2362
law 6373
subst 6352 2362 0 6372 6374
spec 102 5 1721
subst 754 0 2362 6375 6376
mp 6326 1721 6377
intro 6378
* 394 127
+ 6380 51
+ 6381 2369
= 70 6382
imp 6383 89
all 6384
imp 6385 89
= 70 6381
imp 6387 89
all 6388
imp 6389 89
* 542 142
+ 6391 51
= 268 6392
imp 6393 89
all 6394
imp 6395 89
+ 6392 5
= 268 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 754
imp 6396 6402
= 962 18
imp 6404 89
all 6405
imp 6406 89
imp 6407 2881
imp 2877 6408
all 6409
spec 803 5 1721
spec 6410 1256 6411
spec 6403 2362 6412
mp 6390 6413 1721
+ 1256 2362
+ 1056 51
= 6416 1
* 143 17
+ 6418 51
* 505 127
+ 6420 51
= 6421 1
+ 2362 1192
+ 51 6423
= 1 6382
= 6382 1
+ 51 1192
+ 6427 2362
* 127 394
+ 51 6429
+ 6430 2369
= 6431 1
+ 1192 2362
+ 51 6433
+ 6429 2369
+ 51 6435
= 6436 246
+ 6429 1
+ 1 6429
= 6438 6439
spec 15 1192 1721
spec 6440 2362 6441
refl 6434
law 6443
subst 6437 6433 6423 6442 6444
+ 6430 1
+ 51 6438
= 6446 6447
spec 2729 1192 2730
spec 6448 2362 6449
subst 6432 6434 6424 6445 6450
= 6382 2431
= 6381 1
+ 1192 51
spec 6440 51 6441
= 6381 2125
spec 3775 17 3776
refl 1256
law 6458
subst 6456 161 1192 6457 6459
subst 6453 6454 6427 6455 6460
refl 6415
law 6462
subst 6452 1256 6427 6461 6463
subst 6426 6428 6424 6451 6464
subst 6425 6415 6424 6465 6463
+ 6423 51
+ 2369 6429
+ 6468 51
= 6469 1
+ 2362 6427
spec 2377 1192 2384
+ 2362 6454
+ 6429 51
+ 2369 6474
= 6475 2375
refl 6473
law 6477
subst 6476 6454 6427 6455 6478
+ 6468 1
+ 2369 6438
= 6480 6481
spec 2398 1192 2399
spec 6482 51 6483
subst 6470 6473 6471 6479 6484
subst 6470 6471 6424 6472 6485
= 6421 2125
= 6420 1
* 3673 17
+ 5 394
* 6490 127
= 6491 1
+ 2362 161
+ 2369 6380
= 6494 2375
refl 6493
law 6496
subst 6495 161 1192 6457 6497
* 6490 1
+ 59 929
= 6499 6500
spec 80 1 1721
spec 79 142 6502
spec 6501 17 6503
subst 6492 6493 6423 6498 6504
= 6420 2091
spec 3837 1 3838
refl 6418
law 6508
subst 6506 143 3673 6507 6509
subst 6488 6489 6423 6505 6510
refl 6419
law 6512
subst 6487 6418 6423 6511 6513
subst 6422 6467 6424 6486 6514
subst 6422 6424 6415 6466 6515
+ 2091 51
= 6517 6421
= 1 142
mp 6279 1721 1721
intro 6520
intro 6521
mp 6286 1721 6522
intro 6523
dne 6524
mp 1648 6525 1721
subst 3314 143 127 6526 3316
refl 127
law 6528
subst 6519 127 143 6527 6529
subst 6518 143 127 6530 6513
subst 6417 6419 6415 6516 6531
subst 754 805 6415 6532 1721
mp 6386 6414 6533
mp 6326 1721 6534
intro 6535
mp 6351 6379 6536
intro 6537
dne 6538
mp 6326 6350 6539
mp 750 6322 6540
imp 2789 1645
= 1644 542
imp 6543 89
all 6544
imp 6545 89
imp 6546 206
imp 6547 89
imp 6542 6548
imp 6549 89
imp 6550 527
spec 6551 1 1721
mp 6287 6552 1721
mp 446 6541 6553
mp 6307 6316 6554
mp 4243 1721 6555
intro 6556
gen 6557
mp 6289 6303 6558
intro 6559
dne 6560
intro 6561
= 59 6381
imp 6563 89
all 6564
imp 6565 89
imp 6566 1229
all 6567
= 59 6392
imp 6569 89
all 6570
imp 6571 89
imp 6572 761
all 6573
imp 6574 763
imp 6390 6575
+ 163 51
spec 769 1 1721
spec 768 6577 6578
spec 6576 5 6579
mp 1260 6580 1721
* 542 17
+ 6582 51
= 59 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 761
all 6588
spec 812 127 1721
spec 6589 5 6590
mp 6568 6581 6591
mp 1231 6562 6592
intro 6593
intro 6594
gen 6595
intro 6596
gen 6597
gen 6598
gen 6599
mp 1267 6278 6600
intro 6601
* 17 51
spec 53 17 1721
= 59 163
imp 6605 89
all 6606
imp 6607 89
imp 446 788
imp 298 6609
all 6610
imp 6611 89
imp 1216 6612
imp 6613 89
imp 6614 89
imp 97 6615
imp 6616 89
= 55 127
imp 6618 89
all 6619
imp 6620 89
imp 527 788
imp 446 6622
all 6623
imp 6624 89
imp 6621 6625
imp 6626 89
imp 6627 89
imp 1216 6628
imp 6629 89
= 59 161
imp 6631 89
all 6632
imp 6633 89
= 59 1056
imp 6635 89
all 6636
imp 6637 89
* 142 51
= 59 6639
imp 6640 89
all 6641
imp 6642 89
imp 6638 6643
imp 6634 6644
imp 6630 6645
= 55 142
imp 6647 89
all 6648
imp 6649 89
imp 398 788
imp 527 6651
all 6652
imp 6653 89
imp 6650 6654
imp 6655 89
imp 6656 89
imp 6621 6657
imp 6658 89
= 59 6603
imp 6660 89
all 6661
imp 6662 89
imp 1196 6663
imp 1201 6664
imp 6659 6665
all 6666
imp 1177 527
imp 398 6668
all 6669
imp 6670 89
imp 1169 6671
imp 6672 89
imp 6673 89
imp 1173 6674
imp 6675 89
imp 1191 1201
imp 1196 6677
imp 6676 6678
all 6679
all 6680
spec 1208 1 1721
spec 1207 5 6682
spec 6681 51 6683
spec 6667 17 6684
spec 6646 1 6685
spec 1227 1 1721
spec 1226 5 6687
mp 1231 6688 1721
mp 6617 6686 6689
= 2362 70
spec 6606 17 1721
= 1 163
refl 70
law 6694
subst 6693 70 2362 3785 6695
mp 6691 6692 6696
intro 6697
mp 6608 6690 6698
mp 1235 6699 1721
subst 750 6603 17 6604 6700
intro 6701
mp 1236 1721 6702
= 70 142
imp 6704 89
all 6705
imp 6706 89
= 70 960
imp 6708 89
all 6709
imp 6710 89
imp 6707 6711
spec 279 1 1721
spec 278 17 6713
spec 6712 5 6714
mp 446 6715 1721
intro 6716
mp 1237 6703 6717
intro 6718
intro 6719
gen 6720
gen 6721
gen 6722
mp 1244 6602 6723
intro 6724
spec 97 5 1721
mp 1216 1721 6726
spec 97 1 1721
mp 97 1721 6728
spec 1211 1 1721
spec 1210 51 6730
imp 527 1229
spec 6732 1 1721
mp 446 6733 1721
mp 298 6734 1721
mp 760 6731 6735
intro 6736
intro 6737
gen 6738
mp 1219 6729 6739
intro 6740
mp 1222 6727 6741
intro 6742
intro 6743
gen 6744
gen 6745
mp 1228 6725 6746
intro 6747
subst 754 5 1 1721 6315
intro 6749
gen 6750
gen 6751
mp 1212 6748 6752
intro 6753
* 127 542
= 59 6755
imp 6756 89
all 6757
imp 6758 89
= 59 6429
imp 6760 89
all 6761
imp 6762 89
* 142 549
= 59 6764
imp 6765 89
all 6766
imp 6767 89
* 142 542
= 59 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 298
imp 6768 6774
all 6775
imp 6776 89
imp 6763 6777
imp 6778 89
imp 6779 89
imp 6759 6780
imp 6781 89
imp 6782 89
all 6783
* 394 720
= 59 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 888
all 6790
imp 6791 89
imp 298 6792
imp 6793 89
imp 6794 89
imp 6768 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
* 5 142
spec 1149 6801 1721
spec 6800 2369 6802
= 70 2014
imp 6804 89
all 6805
imp 6806 89
= 268 6429
imp 6808 89
all 6809
imp 6810 89
= 268 6755
imp 6812 89
all 6813
imp 6814 89
mp 6779 1721 1721
intro 6816
intro 6817
mp 6781 1721 6818
intro 6819
dne 6820
mp 6776 1721 1721
intro 6822
intro 6823
mp 6778 6821 6824
intro 6825
dne 6826
spec 6775 17 6827
= 1187 1187
spec 6813 394 1721
refl 1187
law 6831
mp 6829 6830 6832
intro 6833
mp 6815 6828 6834
= 1192 1192
spec 6809 142 1721
refl 1192
law 6838
mp 6836 6837 6839
intro 6840
mp 6811 6835 6841
* 142 394
= 268 6843
imp 6844 89
all 6845
imp 6846 89
= 70 6843
imp 6848 89
all 6849
imp 6850 89
imp 754 2881
imp 987 6852
all 2891
spec 758 17 1721
spec 6854 5 6855
spec 6853 2014 6856
= 268 6769
imp 6858 89
all 6859
imp 6860 89
= 268 6764
imp 6862 89
all 6863
imp 6864 89
* 394 549
= 59 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 446
imp 6789 6871
= 70 6769
imp 6873 89
all 6874
imp 6875 89
all 6872
imp 6877 89
imp 6876 6878
= 70 6764
imp 6880 89
all 6881
imp 6882 89
imp 6879 89
imp 6884 89
imp 6883 6885
mp 6884 1721 1721
intro 6887
intro 6888
mp 6886 1721 6889
intro 6890
dne 6891
mp 6877 1721 1721
intro 6893
intro 6894
mp 6879 6892 6895
intro 6896
dne 6897
spec 6872 17 6898
mp 6865 6899 1721
mp 6861 6900 1721
mp 272 6857 6901
* 394 542
= 59 6903
imp 6904 89
all 6905
imp 6906 89
* 394 17
* 6908 1
= 6909 927
imp 6910 89
all 6911
imp 6912 89
imp 750 6913
* 6582 1
* 542 5
= 6915 6916
imp 6917 89
all 6918
imp 6919 89
imp 750 6920
all 6921
spec 1158 127 1721
spec 6922 1 6923
spec 6914 142 6924
= 59 549
imp 6926 89
all 6927
imp 6928 89
= 59 720
imp 6930 89
all 6931
imp 6932 89
imp 6929 1177
imp 6933 6934
= 929 542
imp 6936 89
all 6937
imp 6938 89
all 6935
imp 6940 89
imp 6939 6941
= 929 549
imp 6943 89
all 6944
imp 6945 89
imp 6942 89
imp 6947 89
imp 6946 6948
mp 6947 1721 1721
intro 6950
intro 6951
mp 6949 1721 6952
intro 6953
dne 6954
mp 6940 1721 1721
intro 6956
intro 6957
mp 6942 6955 6958
intro 6959
dne 6960
spec 6935 1 6961
* 960 1
= 6963 6764
imp 6964 89
all 6965
imp 6966 89
imp 1109 89
= 142 0
imp 6969 89
imp 6913 750
imp 6970 6971
= 394 0
imp 6973 89
imp 6920 750
imp 6974 6975
all 6976
spec 1164 127 1721
spec 6977 1 6978
spec 6972 542 6979
mp 6968 6980 1721
= 1 960
subst 6982 268 5 1721 4428
mp 6883 1721 1721
intro 6984
intro 6985
mp 6886 1721 6986
intro 6987
dne 6988
subst 6789 5 268 6983 6989
mp 6967 6981 6990
mp 6929 6962 6991
= 6963 6769
imp 6993 89
all 6994
imp 6995 89
spec 6972 394 6979
mp 6968 6997 1721
mp 6876 1721 1721
intro 6999
intro 7000
mp 6879 6892 7001
intro 7002
dne 7003
subst 6870 5 268 6983 7004
mp 6996 6998 7005
mp 1177 6992 7006
mp 398 6925 7007
subst 6907 268 5 1721 7008
mp 6851 6902 7009
mp 6847 1721 7010
intro 7011
gen 7012
mp 753 6842 7013
intro 7014
dne 7015
mp 6807 1721 7016
intro 7017
gen 7018
mp 6784 6803 7019
intro 7020
dne 7021
mp 1201 1721 7022
intro 7023
= 1 1197
subst 6353 0 5 2196 6371
refl 1999
law 7027
subst 7025 1999 0 7026 7028
spec 102 1 1721
subst 750 0 1999 7029 7030
mp 1201 1721 7031
intro 7032
mp 2145 7024 7033
intro 7034
dne 7035
intro 7036
intro 7037
intro 7038
gen 7039
gen 7040
gen 7041
gen 7042
gen 7043
mp 1209 6754 7044
intro 7045
spec 270 1 1721
= 142 208
imp 7048 89
all 7049
spec 213 127 1721
mp 6968 7051 1721
= 163 17
* 163 208
= 7054 235
* 161 208
* 127 208
= 7056 7057
= 161 127
imp 7058 7059
* 6380 208
= 7061 236
= 6380 5
imp 7062 7063
all 7064
spec 244 163 1721
spec 7065 17 7066
spec 7060 1 7067
* 161 1
= 7069 268
* 161 394
= 7071 1
* 1056 5
* 394 142
* 7074 17
= 7075 1
subst 7076 161 1192 6457 1721
* 5 2014
= 1 7075
* 2014 5
* 6843 17
= 7081 1
* 127 6801
* 142 1187
= 7084 1
* 2369 142
* 1192 1
* 17 962
= 7087 7088
* 163 1
* 127 59
= 7090 7091
all 7092
spec 86 5 1721
spec 7093 127 7094
spec 7089 142 7095
* 163 142
= 7071 3774
= 962 3747
spec 66 127 1721
spec 7099 5 7100
refl 7097
law 7102
subst 7098 163 2369 7101 7103
= 1 7071
* 142 70
= 7069 7106
* 927 1
* 394 59
= 7108 7109
all 7110
spec 86 127 1721
spec 7111 5 7112
spec 7107 142 7113
subst 7105 7097 7083 7114 7103
subst 7085 7097 7086 7104 7115
subst 7085 7086 7078 7096 7116
* 127 960
* 142 6908
= 7119 962
spec 3775 5 3776
refl 7118
law 7122
subst 7120 960 6801 7121 7123
* 6843 1
* 142 929
= 7125 7126
spec 7111 142 7112
spec 7127 5 7128
subst 7082 7118 7083 7124 7129
subst 7082 7083 7078 7117 7130
= 7075 2362
spec 3775 127 3776
refl 7073
law 7134
subst 7132 1056 2014 7133 7135
subst 7076 7080 7078 7131 7136
subst 7079 7073 7078 7137 7135
subst 7072 7086 7078 7096 7104
subst 7072 7078 7073 7138 7139
subst 7072 7073 1192 7077 7140
subst 7070 142 208 1721 7141
mp 7055 7068 7142
mp 7053 1721 7143
intro 7144
gen 7145
mp 7050 7052 7146
intro 7147
dne 7148
mp 747 7047 7149
intro 7150
mp 272 1721 7151
intro 7152
gen 7153
mp 1154 1721 7154
intro 7155
dne 7156
intro 7157
intro 7158
gen 7159
gen 7160
gen 7161
mp 1165 7046 7162
intro 7163
* 1056 1
= 7165 161
imp 7166 89
all 7167
imp 7168 89
spec 7167 1 1721
= 7073 1
* 127 70
* 142 163
= 7173 962
refl 7172
law 7175
subst 7174 70 5 1721 7176
* 1 1197
= 1 7173
= 7173 1
* 127 2362
* 142 2369
= 7182 1
* 1 378
* 5 1056
= 7185 59
spec 7099 17 7100
refl 7184
law 7188
subst 7186 378 1197 7187 7189
* 2091 17
* 6801 1
* 5 962
= 7192 7193
spec 86 1 1721
spec 85 127 7195
spec 7194 17 7196
* 268 17
* 960 127
= 7199 2091
spec 7099 1 7100
refl 7198
law 7202
subst 7200 268 2091 7201 7203
= 1 7199
* 142 59
= 6963 7206
spec 7111 1 7112
spec 7207 17 7208
subst 7205 7198 7181 7209 7203
subst 7183 7198 7191 7204 7210
subst 7183 7191 7184 7197 7211
subst 7183 7184 7178 7190 7212
subst 7174 70 2362 3785 7176
subst 7180 7181 7178 7213 7214
subst 7179 7172 7178 7215 7176
* 1197 1
= 7080 1
* 17 2091
= 7083 1
* 2362 127
* 2369 1
* 5 268
= 7222 7223
spec 85 17 7195
spec 7224 127 7225
* 70 127
= 7097 3747
refl 7227
law 7229
subst 7228 70 2362 3785 7230
= 1 7097
all 7207
spec 86 17 1721
spec 7233 1 7234
spec 7092 127 7235
subst 7232 7227 7219 7236 7230
subst 7220 7227 7221 7231 7237
subst 7220 7221 7178 7226 7238
* 17 268
= 7118 268
refl 7240
law 7242
subst 7241 268 2091 7201 7243
* 2014 1
* 127 962
= 7245 7246
spec 7233 127 7234
spec 7247 1 7248
subst 7218 7240 7219 7244 7249
subst 7218 7219 7178 7239 7250
= 7073 64
refl 1151
law 7253
subst 7252 378 1197 7187 7254
subst 7171 7217 7178 7251 7255
subst 7171 7178 7172 7216 7256
subst 7171 7172 163 7177 7257
mp 1152 7170 7258
intro 7259
mp 7169 1721 7260
intro 7261
gen 7262
mp 749 1721 7263
intro 7264
dne 7265
intro 7266
gen 7267
gen 7268
gen 7269
mp 1159 7164 7270
intro 7271
= 25 17
imp 7273 89
all 7274
imp 7275 89
imp 398 888
all 7277
imp 7278 89
imp 298 7279
imp 7280 89
imp 7281 89
imp 527 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 1938 7287
= 25 142
imp 7289 89
all 7290
imp 7291 89
imp 7292 1144
all 7293
spec 1147 5 1721
spec 7294 5 7295
spec 7288 1 7296
spec 107 5 1721
mp 7276 7297 7298
gen 7299
gen 7300
mp 1150 7272 7301
intro 7302
imp 2697 1144
all 7304
all 7305
imp 1147 7306
all 7307
= 25 0
imp 7309 89
all 7310
imp 7311 89
imp 7312 1144
all 7313
all 7314
ind 1147
imp 446 824
all 7317
imp 7318 89
imp 92 7319
imp 7320 89
imp 7321 89
imp 298 7322
imp 7323 89
spec 1142 1 1721
imp 446 446
imp 298 7326
all 7327
imp 7328 89
imp 6311 7329
imp 7330 89
imp 7331 89
imp 750 7332
imp 7333 89
spec 794 5 1721
mp 7312 7335 1721
subst 869 5 0 7336 2195
spec 832 1 1721
subst 7334 0 5 7337 7338
mp 7324 7325 7339
intro 7340
intro 7341
gen 7342
gen 7343
mp 7315 7316 7344
imp 848 2185
= 851 17
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 453 7351
imp 7352 89
imp 523 7353
imp 7354 89
imp 7346 7355
imp 7356 89
imp 7357 89
all 7358
spec 886 1 1721
spec 885 5 7360
imp 1135 89
all 7362
imp 7363 89
imp 1013 89
all 7365
imp 6293 1144
= 25 542
imp 7368 89
all 7369
imp 7370 89
imp 7371 1144
all 7372
spec 7373 1 1721
spec 7367 17 7374
spec 282 1 1721
spec 281 127 7376
= 128 591
imp 7378 89
all 7379
imp 7380 89
imp 665 201
imp 1115 7382
spec 1759 17 1760
spec 7383 313 7384
mp 7354 1721 1721
intro 7386
intro 7387
mp 7356 1721 7388
intro 7389
dne 7390
= 0 17
imp 7392 89
= 2 127
imp 7394 89
all 7395
imp 7396 89
spec 2163 17 2164
spec 112 17 1721
mp 7397 7398 7399
subst 206 0 17 1721 2169
mp 848 1721 7401
intro 7402
mp 7393 7400 7403
mp 523 7391 7404
mp 453 1721 1721
intro 7406
intro 7407
mp 7352 7405 7408
intro 7409
dne 7410
mp 453 7385 7411
mp 7381 7412 1721
mp 1736 7377 7413
mp 393 7375 7414
imp 1177 997
all 7416
imp 7417 89
imp 527 7418
imp 7419 89
imp 7420 89
imp 398 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
spec 7424 1 1721
= 17 127
imp 6969 7428
+ 929 127
= 7430 142
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 1055 7435
imp 7436 89
imp 2910 7437
imp 7438 89
imp 7429 7439
imp 7440 89
imp 1177 298
imp 527 7442
all 7443
imp 7444 89
imp 398 7445
imp 7446 89
imp 7447 89
imp 446 7448
imp 7449 89
imp 7450 7423
imp 7441 7451
= 5 142
imp 6973 7453
= 246 542
imp 7455 89
all 7456
imp 7457 89
+ 2892 17
= 7459 394
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 713 7464
imp 7465 89
imp 7458 7466
imp 7467 89
imp 7454 7468
imp 7469 89
imp 6929 298
imp 446 7471
all 7472
imp 7473 89
imp 1177 7474
imp 7475 89
imp 7476 89
imp 298 7477
imp 7478 89
imp 6929 7442
all 7480
imp 7481 89
imp 398 7482
imp 7483 89
imp 7484 89
imp 1177 7485
imp 7486 89
imp 7479 7487
imp 7470 7488
all 7489
= 542 0
imp 7491 1110
= 246 549
imp 7493 89
all 7494
imp 7495 89
* 549 1
+ 7497 17
= 7498 127
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 1453 7503
imp 7504 89
imp 7496 7505
imp 7506 89
imp 7492 7507
imp 7508 89
imp 6933 298
imp 446 7510
all 7511
imp 7512 89
imp 6929 7513
imp 7514 89
imp 7515 89
imp 298 7516
imp 7517 89
imp 6933 897
all 7519
imp 7520 89
imp 446 7521
imp 7522 89
imp 7523 89
imp 6929 7524
imp 7525 89
imp 7518 7526
imp 7509 7527
all 7528
all 7529
spec 1140 127 1721
spec 7530 17 7531
spec 7490 5 7532
spec 7452 1 7533
mp 1127 7534 1721
mp 1013 7535 1721
mp 1135 7427 7536
intro 7537
mp 7426 1721 7538
intro 7539
gen 7540
mp 7366 7415 7541
intro 7542
dne 7543
mp 7364 1721 7544
intro 7545
gen 7546
mp 7359 7361 7547
intro 7548
dne 7549
mp 1144 1721 7550
intro 7551
subst 7334 0 5 2196 7338
mp 7324 7325 7553
intro 7554
mp 1144 1721 7555
intro 7556
mp 2145 7552 7557
intro 7558
dne 7559
intro 7560
gen 7561
gen 7562
intro 7563
gen 7564
mp 7308 7345 7565
mp 1148 7303 7566
intro 7567
imp 398 7442
all 7569
imp 7570 89
imp 398 7571
imp 7572 89
imp 7573 89
imp 527 7574
imp 7575 89
imp 7576 7423
imp 1177 888
all 7578
imp 7579 89
imp 298 7580
imp 7581 89
imp 7582 89
imp 398 7583
imp 7584 89
imp 446 7442
all 7586
imp 7587 89
imp 398 7588
imp 7589 89
imp 7590 89
imp 298 7591
imp 7592 89
imp 7585 7593
all 7594
spec 908 17 1721
spec 7595 127 7596
spec 7577 1 7597
+ 142 929
= 938 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
+ 142 6916
+ 394 2892
= 7607 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7450 7576
imp 7615 7616
* 549 5
+ 394 7618
+ 127 7497
= 7619 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 398 7471
all 7628
imp 7629 89
imp 1177 7630
imp 7631 89
imp 7632 89
imp 527 7633
imp 7634 89
imp 7635 7479
imp 7627 7636
all 7637
* 720 5
+ 142 7639
* 720 1
+ 127 7641
= 7640 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 527 7510
all 7650
imp 7651 89
imp 6929 7652
imp 7653 89
imp 7654 89
imp 446 7655
imp 7656 89
imp 7657 7518
imp 7649 7658
all 7659
all 7660
spec 1018 127 1721
spec 7661 5 7662
spec 7638 17 7663
spec 7617 1 7664
imp 6969 849
+ 929 5
= 7667 142
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 1065 7672
imp 7673 89
imp 2910 7674
imp 7675 89
imp 7666 7676
imp 7677 89
+ 17 6916
= 7679 7608
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7678 7686
imp 868 6519
= 871 394
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 409 7693
imp 7694 89
imp 255 7695
imp 7696 89
imp 7688 7697
imp 7698 89
+ 542 268
= 915 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7699 7707
all 7708
spec 1107 17 1721
spec 7709 127 7710
spec 7687 5 7711
mp 1127 7712 1721
mp 7606 7665 7713
mp 1013 7714 1721
mp 1005 7598 7715
intro 7716
intro 7717
gen 7718
gen 7719
gen 7720
gen 7721
mp 1141 7568 7722
intro 7723
imp 848 206
+ 163 1
= 7726 142
imp 7727 89
imp 1024 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 523 7733
imp 7734 89
imp 7725 7735
imp 7736 89
imp 7737 89
all 7738
= 834 394
imp 7740 89
imp 453 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 255 7746
imp 7747 89
imp 1042 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
spec 1050 17 1721
spec 7753 5 7754
+ 394 962
= 961 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
spec 7761 1 1721
+ 5 70
* 17 0
+ 127 7766
= 7765 7767
spec 1099 0 1721
= 915 1
+ 163 17
= 7771 1
* 127 0
+ 142 7773
= 1 7774
= 7774 1
add0 127
law 7777
= 7774 143
mul0 17
law 7780
refl 7767
law 7782
subst 7779 7766 0 7781 7783
subst 7776 2663 127 7778 7784
subst 7775 7767 127 7785 7783
= 5 127
imp 848 7787
+ 268 17
= 7789 142
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 1347 7794
imp 7795 89
imp 523 7796
imp 7797 89
imp 7788 7798
imp 7799 89
imp 1109 868
= 162 394
imp 7802 89
imp 1065 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 389 7808
imp 7809 89
imp 7801 7810
imp 7811 89
imp 1109 6519
+ 962 5
= 7814 394
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 1024 7819
imp 7820 89
imp 389 7821
imp 7822 89
imp 7813 7823
imp 7824 89
imp 7825 7727
imp 7812 7826
imp 6969 868
= 7 542
imp 7829 89
all 7830
imp 7831 89
+ 6908 1
= 7833 542
imp 7834 89
imp 7832 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 2910 7840
imp 7841 89
imp 7828 7842
imp 7843 89
= 1 394
imp 6969 7845
= 7667 542
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 1065 7851
imp 7852 89
imp 2910 7853
imp 7854 89
imp 7846 7855
imp 7856 89
imp 7857 1067
imp 7844 7858
all 7859
= 1025 549
imp 7861 89
imp 1024 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 523 7867
imp 7868 89
imp 1020 7869
imp 7870 89
= 1 542
imp 848 7872
= 851 549
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 453 7878
imp 7879 89
imp 523 7880
imp 7881 89
imp 7873 7882
imp 7883 89
= 834 542
imp 7884 7885
imp 7871 7886
all 7887
all 7888
spec 1095 127 1721
spec 7889 17 7890
spec 7860 1 7891
spec 7827 5 7892
mp 7737 7893 1721
mp 7800 7894 1721
subst 7772 127 7767 7786 7895
+ 2362 5
= 1 7771
= 7771 42
refl 871
law 7900
subst 7899 70 2362 3785 7901
subst 7898 871 7897 7902 7901
+ 5 2362
spec 2095 2362 2096
= 915 25
refl 7765
law 7907
subst 7906 70 2362 3785 7908
subst 7770 7904 7897 7905 7909
subst 7770 7897 871 7903 7910
subst 7770 871 7767 7896 7911
mp 7768 7769 7912
intro 7913
mp 1101 7764 7914
intro 7915
mp 7763 1721 7916
intro 7917
gen 7918
mp 7739 7755 7919
intro 7920
dne 7921
intro 7922
gen 7923
gen 7924
gen 7925
mp 1108 7724 7926
intro 7927
imp 1109 848
+ 1056 1
= 7930 394
imp 7931 89
imp 1065 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 389 7937
imp 7938 89
imp 7929 7939
imp 7940 89
imp 7825 1029
imp 7941 7942
imp 389 7943
imp 7857 1070
imp 7844 7945
imp 2910 7946
all 7947
imp 7885 89
imp 453 7949
imp 7950 89
imp 7884 7951
imp 7871 7952
imp 523 7953
all 7954
all 7955
spec 1089 127 1721
spec 7956 17 7957
spec 7948 5 7958
spec 7944 1 7959
mp 523 7960 7404
mp 1036 7961 1721
mp 862 7962 1721
mp 835 1721 1721
intro 7964
intro 7965
mp 837 7963 7966
intro 7967
dne 7968
mp 835 1721 7969
intro 7970
= 475 1
mp 850 1721 1721
intro 7973
intro 7974
mp 861 1721 7975
intro 7976
dne 7977
mp 848 7978 1721
spec 3 1 1721
= 475 13
= 378 1
* 0 5
spec 49 5 1721
= 378 2362
refl 69
law 7986
subst 7985 17 0 1721 7987
subst 7982 7983 0 7984 7988
refl 834
law 7990
subst 7981 69 0 7989 7991
subst 7972 2 1 7980 7992
subst 7972 1 127 7979 7993
mp 835 1721 7994
intro 7995
mp 1160 7971 7996
intro 7997
dne 7998
intro 7999
intro 8000
gen 8001
gen 8002
gen 8003
gen 8004
mp 1096 7928 8005
intro 8006
mp 1033 1721 1721
intro 8008
intro 8009
mp 1035 1721 8010
intro 8011
dne 8012
mp 523 8013 1721
= 475 142
imp 8015 89
imp 1115 8016
imp 8017 89
= 1116 394
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 1115 8023
imp 8024 89
imp 1055 8020
imp 8026 89
+ 7074 1
= 8028 542
imp 8029 89
imp 7832 8030
imp 8031 89
imp 1110 89
imp 1898 8033
+ 1056 5
= 8035 394
imp 8036 89
imp 541 8037
imp 8038 89
= 695 542
imp 8040 89
all 8041
imp 8042 89
+ 7074 17
= 8044 542
imp 8045 89
imp 8043 8046
imp 8047 89
+ 927 1
= 8049 542
imp 8050 89
imp 7832 8051
imp 8052 89
= 142 5
imp 8054 1073
imp 8055 89
imp 8053 8056
imp 8048 8057
= 592 549
imp 8059 89
all 8060
imp 8061 89
* 542 394
+ 8063 127
= 8064 549
imp 8065 89
imp 8062 8066
imp 8067 89
= 7 549
imp 8069 89
all 8070
imp 8071 89
+ 6916 1
= 8073 549
imp 8074 89
imp 8072 8075
imp 8076 89
= 394 5
imp 1898 89
imp 8078 8079
imp 8080 89
imp 8077 8081
imp 8068 8082
all 8083
* 549 542
+ 8085 17
= 8086 720
imp 8087 89
imp 4662 8088
imp 8089 89
= 7 720
imp 8091 89
all 8092
imp 8093 89
+ 7618 1
= 8095 720
imp 8096 89
imp 8094 8097
imp 8098 89
= 542 5
imp 8100 1073
imp 8101 89
imp 8099 8102
imp 8090 8103
all 8104
all 8105
* 720 127
+ 8107 17
= 8108 1330
imp 8109 89
imp 5304 8110
imp 8111 89
= 7 1330
imp 8113 89
all 8114
imp 8115 89
+ 7639 1
= 8117 1330
imp 8118 89
imp 8116 8119
imp 8120 89
imp 8121 1075
imp 8112 8122
all 8123
all 8124
all 8125
= 1057 2572
imp 8127 89
imp 1055 8128
imp 8129 89
= 1066 2572
imp 8131 89
imp 1065 8132
imp 8133 89
imp 8134 1075
imp 8130 8135
all 8136
all 8137
all 8138
all 8139
spec 1082 394 1721
spec 8140 142 8141
spec 8126 127 8142
spec 8106 5 8143
spec 8084 1 8144
spec 8058 17 8145
mp 8039 8146 1721
mp 8027 8147 1721
mp 1110 1721 1721
intro 8149
intro 8150
mp 8034 8148 8151
intro 8152
dne 8153
subst 8032 5 17 8154 1721
intro 8155
mp 1055 1721 1721
mp 8019 8157 1721
intro 8158
mp 8027 8156 8159
mp 1061 1721 8160
intro 8161
gen 8162
mp 8021 1721 8163
intro 8164
dne 8165
intro 8166
mp 8022 1721 1721
intro 8168
intro 8169
mp 8024 1721 8170
intro 8171
dne 8172
mp 8022 8167 8173
intro 8174
mp 1115 1721 1721
intro 8176
intro 8177
mp 8024 1721 8178
intro 8179
dne 8180
mp 1115 8175 8181
intro 8182
imp 1109 7453
imp 389 8025
imp 8185 89
imp 8184 8186
mp 8185 1721 1721
intro 8188
intro 8189
mp 8187 1721 8190
intro 8191
dne 8192
mp 389 8193 1721
mp 8025 8183 8194
intro 8195
mp 1026 1721 1721
intro 8197
intro 8198
mp 1028 1721 8199
intro 8200
dne 8201
mp 1026 8196 8202
intro 8203
mp 1024 1721 1721
intro 8205
intro 8206
mp 1028 1721 8207
intro 8208
dne 8209
mp 1024 8204 8210
intro 8211
mp 1029 8212 1721
mp 8018 1721 8213
intro 8214
gen 8215
mp 1031 8014 8216
intro 8217
dne 8218
intro 8219
intro 8220
intro 8221
gen 8222
gen 8223
gen 8224
gen 8225
mp 1090 8007 8226
intro 8227
= 394 208
imp 8229 89
all 8230
spec 367 142 1721
imp 2638 259
imp 1957 8233
imp 123 259
imp 255 8235
all 8236
spec 140 51 1721
spec 8237 183 8238
spec 8234 142 8239
imp 112 250
spec 190 0 1721
spec 8241 17 8242
mp 7397 8243 7399
mp 1946 8240 8244
intro 8157
intro 8246
mp 1060 1721 8247
intro 8248
dne 8249
mp 1055 8245 8250
mp 2910 8232 8251
= 142 17
imp 1071 89
imp 8253 8254
imp 8255 89
* 208 142
+ 8257 127
= 8258 542
imp 8259 89
imp 2833 8260
imp 8261 89
+ 2356 5
= 8263 542
imp 8264 89
imp 188 8265
imp 8266 89
= 128 394
imp 8268 89
all 8269
imp 8270 89
= 1644 127
imp 8272 89
all 8273
imp 8274 89
= 394 1
imp 6364 8276
imp 2797 8277
spec 229 142 1721
spec 8278 17 8279
+ 2359 17
= 8281 549
+ 58 142
= 8283 549
imp 8284 393
imp 8282 8285
imp 2480 8286
+ 1289 127
= 8288 720
+ 1484 394
= 8290 720
imp 8291 219
imp 8289 8292
imp 2491 8293
all 8294
= 1657 591
imp 8296 89
all 8297
imp 8298 89
+ 1947 142
= 8300 1330
= 617 1330
imp 8302 219
imp 8301 8303
imp 8299 8304
all 8305
all 8306
= 599 2572
= 602 2572
imp 8309 219
imp 8308 8310
imp 597 8311
all 8312
all 8313
all 8314
= 599 3015
= 602 3015
imp 8317 219
imp 8316 8318
imp 597 8319
all 8320
all 8321
all 8322
all 8323
spec 611 542 1721
spec 8324 1 8325
spec 8315 5 8326
spec 8307 127 8327
spec 8295 17 8328
spec 8287 142 8329
mp 188 8330 1721
mp 8264 8331 1721
mp 8259 8332 1721
mp 8275 8280 8333
= 1657 183
imp 8335 89
all 8336
imp 8337 89
* 6 394
+ 8339 142
= 8340 549
+ 58 17
= 8342 549
imp 8343 6364
imp 8341 8344
imp 8338 8345
= 1781 313
imp 8347 89
all 8348
imp 8349 89
+ 1289 394
= 8351 720
+ 1484 127
= 8353 720
imp 8354 219
imp 8352 8355
imp 8350 8356
all 8357
= 5600 591
imp 8359 89
all 8360
imp 8361 89
+ 1947 542
= 8363 1330
imp 8364 8303
imp 8362 8365
all 8366
all 8367
spec 8315 127 8326
spec 8368 5 8369
spec 8358 142 8370
spec 8346 17 8371
mp 2833 8372 1721
mp 8259 8373 1721
mp 8264 8374 1721
mp 8271 8334 8375
mp 8253 1721 8376
+ 8257 5
= 8258 8378
= 3673 42
imp 8380 8253
= 3836 13
imp 8382 8078
all 8383
spec 46 127 1721
spec 8384 5 8385
spec 8381 8257 8386
= 8340 1
= 8281 8342
refl 142
law 8390
subst 7845 142 17 8376 8391
refl 8263
law 8393
subst 8389 17 142 8392 8394
= 1 8281
subst 8396 8263 542 1721 8394
subst 5641 8263 8378 8395 8397
subst 8388 542 8378 8398 1721
mp 8379 8387 8399
mp 1071 8377 8400
intro 8401
intro 8402
mp 8264 1721 1721
intro 8404
intro 8405
mp 8266 1721 8406
intro 8407
dne 8408
mp 8264 8403 8409
intro 8410
mp 188 1721 1721
intro 8412
intro 8413
mp 8266 1721 8414
intro 8415
dne 8416
mp 188 8411 8417
intro 8418
+ 2091 17
= 8420 549
imp 8421 89
imp 1756 8422
imp 8423 89
subst 8424 394 208 1721 1721
mp 8267 8419 8425
intro 8426
mp 8259 1721 1721
intro 8428
intro 8429
mp 8261 1721 8430
intro 8431
dne 8432
mp 8259 8427 8433
intro 8434
mp 2833 1721 1721
intro 8436
intro 8437
mp 8261 1721 8438
intro 8439
dne 8440
mp 2833 8435 8441
intro 8442
+ 3774 142
= 8444 549
imp 8445 89
imp 1744 8446
imp 8447 89
subst 8448 394 208 1721 1721
mp 8262 8443 8449
mp 8256 1721 8450
intro 8451
gen 8452
mp 8231 8252 8453
intro 8454
dne 8455
intro 8456
intro 8457
gen 8458
gen 8459
gen 8460
gen 8461
gen 8462
gen 8463
mp 1083 8228 8464
intro 8465
= 834 142
imp 8467 89
imp 453 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 259 8476
spec 846 5 1721
spec 8477 1 8478
mp 206 1721 2685
intro 8480
mp 2161 2617 8481
mp 259 8479 8482
imp 7739 89
imp 1109 206
imp 1070 89
all 8486
imp 8487 89
imp 389 8488
imp 8489 89
imp 8485 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
spec 8493 5 1721
imp 1029 7941
imp 1070 7844
all 8498
imp 7951 7871
all 8500
all 8501
spec 1040 127 1721
spec 8502 17 8503
spec 8499 5 8504
spec 8497 1 8505
mp 838 8506 1721
mp 1036 8496 8507
intro 8508
mp 8495 1721 8509
intro 8510
gen 8511
mp 840 1721 8512
intro 8513
dne 8514
mp 8484 1721 8515
intro 8516
gen 8517
mp 843 8483 8518
intro 8519
dne 8520
mp 1049 1721 8521
intro 8522
= 0 0
imp 206 8524
* 5 0
+ 8526 1
= 8527 17
imp 8528 89
imp 409 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 259 8534
imp 8535 89
imp 8525 8536
imp 8537 89
spec 1047 0 1721
intro 2169
mp 8525 1721 8540
mp 259 2179 1721
mp 2160 8542 2188
intro 8543
dne 8544
intro 8545
mp 8535 8541 8546
intro 8547
mp 8538 8539 8548
intro 8549
mp 1049 1721 8550
intro 8551
mp 207 8523 8552
intro 8553
dne 8554
gen 8555
gen 8556
mp 1051 8466 8557
intro 8558
spec 2177 17 2178
imp 201 259
imp 1942 8561
spec 8237 208 8238
spec 8562 17 8563
spec 8241 1 8242
mp 112 8565 2197
mp 250 8564 8566
mp 837 1721 7408
intro 8568
dne 8569
mp 453 8567 8570
mp 523 8560 8571
subst 849 17 0 1721 4136
mp 7392 8572 8573
intro 8574
dne 8575
intro 8576
mp 1020 1721 8577
spec 1030 1 1721
mp 838 8579 1721
intro 8580
intro 8581
mp 1033 8578 8582
intro 8583
intro 8584
gen 8585
gen 8586
gen 8587
gen 8588
mp 1041 8559 8589
intro 8590
+ 127 69
+ 0 70
= 8592 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
spec 925 1 1721
spec 924 5 8601
+ 142 69
= 8603 8593
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
+ 142 70
= 8592 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
+ 142 163
+ 394 268
= 8619 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
+ 394 163
+ 17 268
= 8628 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
= 8619 8629
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8636 8643
imp 8627 8644
+ 394 960
= 8646 972
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
= 8646 963
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 970 8660
imp 8653 8661
all 8662
spec 958 1 1721
spec 957 5 8664
spec 8663 17 8665
spec 8645 0 8666
+ 127 70
= 8603 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
= 915 8620
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8636 8682
spec 982 1 1721
spec 981 17 8684
spec 8683 5 8685
= 70 394
imp 8687 89
all 8688
imp 8689 89
+ 394 6916
+ 17 2892
= 8691 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 8636
imp 8690 8700
= 268 542
imp 8702 89
all 8703
imp 8704 89
+ 127 7618
+ 17 7497
= 8706 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 970
imp 8705 8715
all 8716
spec 992 1 1721
spec 991 127 8718
spec 8717 17 8719
spec 8701 5 8720
mp 1002 1721 1721
intro 8722
intro 8723
mp 1004 1721 8724
intro 8725
dne 8726
mp 527 1721 1721
intro 8728
intro 8729
mp 1001 8727 8730
intro 8731
dne 8732
mp 527 8721 8733
mp 937 8734 1721
mp 8675 8686 8735
mp 8618 8667 8736
spec 995 1 1721
spec 994 17 8738
mp 446 1721 1721
intro 8740
intro 8741
mp 1004 1721 8742
intro 8743
dne 8744
mp 446 8739 8745
mp 8610 8737 8746
mp 8600 8602 8747
mp 298 1721 8748
mp 527 1721 8733
imp 1177 446
imp 398 8751
all 8752
imp 8753 89
imp 8690 8754
imp 8755 89
imp 8756 89
imp 6707 8757
mp 8756 1721 1721
intro 8759
intro 8760
mp 8758 1721 8761
intro 8762
dne 8763
mp 8753 1721 1721
intro 8765
intro 8766
mp 8755 8764 8767
intro 8768
dne 8769
spec 8752 1 8770
+ 394 69
= 8772 8593
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
spec 924 127 8601
= 8772 8611
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
+ 542 163
= 8788 8620
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
= 8788 8629
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8636 8802
imp 8795 8803
+ 549 960
= 8805 972
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
= 8805 963
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 970 8819
imp 8812 8820
all 8821
spec 957 127 8664
spec 8822 17 8823
spec 8804 0 8824
+ 394 70
= 8603 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
spec 8683 127 8685
= 70 542
imp 8835 89
all 8836
imp 8837 89
= 7619 8707
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 8636
imp 8838 8846
= 268 549
imp 8848 89
all 8849
imp 8850 89
+ 127 7639
+ 17 7641
= 8852 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 970
imp 8851 8861
all 8862
spec 991 142 8718
spec 8863 17 8864
spec 8847 127 8865
mp 398 8866 1721
+ 142 2892
= 8691 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
+ 542 7618
= 8876 8707
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
+ 17 7618
+ 542 7497
= 8884 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8883 8892
+ 17 7639
= 8894 7642
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8860 8901
all 8902
spec 982 142 1721
spec 8903 127 8904
spec 8893 17 8905
mp 8875 8906 1721
mp 7615 8867 8907
mp 8833 8834 8908
mp 8787 8825 8909
mp 446 8739 1721
mp 8610 8910 8911
mp 8779 8780 8912
mp 527 8771 8913
mp 398 8914 1721
intro 8915
intro 8916
gen 8917
mp 1007 8750 8918
intro 8919
mp 1010 8749 8920
intro 8921
intro 8922
intro 8923
gen 8924
gen 8925
gen 8926
gen 8927
mp 1019 8591 8928
intro 8929
+ 0 962
= 961 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
+ 17 7773
= 8939 916
imp 8940 89
all 8941
imp 8942 89
spec 8936 0 1721
+ 5 7766
= 8945 8593
spec 8941 1 1721
= 8939 1
= 163 1
+ 0 163
= 1 8950
= 8950 1
+ 0 2362
spec 3 2362 1721
= 8950 2
refl 8593
law 8956
subst 8955 70 2362 3785 8957
subst 8952 8953 2362 8954 8958
subst 8951 8593 2362 8959 8957
subst 8949 2362 8593 8960 3785
subst 6693 70 5 1721 6695
subst 1072 70 8593 8961 8962
= 8939 25
refl 8945
law 8965
subst 8964 7766 0 7781 8966
subst 8948 2100 5 2106 8967
subst 8948 5 8593 8963 8968
mp 8946 8947 8969
intro 8970
mp 8943 8944 8971
intro 8972
mp 8938 1721 8973
intro 8974
gen 8975
mp 749 1721 8976
intro 8977
dne 8978
intro 8979
gen 8980
gen 8981
mp 996 8930 8982
intro 8983
+ 127 2892
= 7607 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
+ 142 7497
= 7619 8993
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
+ 542 7639
+ 394 7641
= 9001 9002
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
* 549 378
+ 394 9010
= 9011 8993
imp 9012 89
all 9013
imp 9014 89
spec 9007 69 1721
* 542 69
+ 142 9017
* 542 70
+ 127 9019
= 9018 9020
spec 9013 70 1721
= 9011 1
* 6582 5
+ 142 9024
* 549 127
* 9026 17
+ 394 9027
= 9028 1
+ 394 6582
= 9030 1
= 7607 1
+ 127 6915
* 9026 5
+ 142 9034
= 9035 1
* 17 542
* 1 9037
+ 9038 127
* 549 163
+ 142 9040
= 1 9041
= 9041 1
+ 127 9038
spec 3674 9038 3675
= 9041 143
= 9040 1
* 542 2362
* 549 2369
= 9049 1
* 1 6582
* 5 9026
= 9052 59
* 1 549
= 7497 9054
spec 66 542 1721
spec 9055 17 9056
refl 9051
law 9058
subst 9053 6582 9037 9057 9059
* 1 542
* 9061 17
* 5 549
* 9063 1
* 5 7497
= 9064 9065
spec 85 542 7195
spec 9066 17 9067
* 2892 17
* 7618 127
= 9070 2091
spec 9055 1 9056
refl 9069
law 9073
subst 9071 2892 9061 9072 9074
= 1 9070
* 7618 1
* 549 59
= 9077 9078
* 7639 1
* 720 59
= 9080 9081
all 9082
spec 86 542 1721
spec 9083 1 9084
spec 9079 17 9085
subst 9076 9069 9048 9086 9074
subst 9050 9069 9062 9075 9087
subst 9050 9062 9051 9068 9088
subst 9050 9051 9038 9060 9089
= 9040 7497
refl 9019
law 9092
subst 9091 70 2362 3785 9093
subst 9047 9048 9038 9090 9094
refl 9020
law 9096
subst 9046 9019 9038 9095 9097
subst 9043 9044 9039 9045 9098
subst 9042 9020 9039 9099 9097
= 9035 143
= 9034 1
* 9037 1
* 127 549
* 9104 5
= 9105 1
* 17 9061
* 127 9063
= 9108 1
* 2362 542
spec 7224 542 7225
* 70 542
* 163 549
= 9113 9054
refl 9112
law 9115
subst 9114 70 2362 3785 9116
= 1 9113
spec 7092 542 7235
subst 9118 9112 9107 9119 9116
subst 9109 9112 9110 9117 9120
subst 9109 9110 9038 9111 9121
* 17 2892
* 127 7618
= 9124 268
refl 9123
law 9126
subst 9125 2892 9061 9072 9127
* 9104 1
* 127 7497
= 9129 9130
spec 7233 542 7234
spec 9131 1 9132
subst 9106 9123 9107 9128 9133
subst 9106 9107 9038 9122 9134
= 9034 64
refl 6915
law 9137
subst 9136 6582 9037 9057 9138
subst 9102 9103 9038 9135 9139
refl 9033
law 9141
subst 9101 6915 9038 9140 9142
subst 9036 9044 9039 9045 9143
subst 9036 9039 9020 9100 9144
+ 142 64
= 7607 9146
= 1 9026
refl 6582
law 9149
subst 9148 6582 394 1721 9150
refl 930
law 9152
subst 9147 394 6582 9151 9153
subst 9032 9033 9020 9145 9154
subst 9031 930 9020 9155 1721
+ 394 2362
= 9028 9157
refl 9025
law 9159
subst 9158 6582 394 1721 9160
subst 9029 928 9020 9156 9161
* 5 9037
+ 9163 142
= 1 9028
+ 142 9163
spec 3837 9163 3838
= 9028 1644
= 9027 1
* 9037 5
* 9104 17
= 9171 1
* 5 542
* 17 9173
* 17 549
* 127 9175
= 9176 1
* 1999 542
= 7217 7240
spec 7093 17 7094
spec 9179 542 9180
* 69 542
* 378 549
= 9183 9054
spec 3783 5 3784
refl 9182
law 9186
subst 9184 69 1999 9185 9187
= 1 9183
= 1151 7172
spec 7233 5 7234
spec 9190 542 9191
subst 9189 9182 9174 9192 9187
subst 9177 9182 9178 9188 9193
subst 9177 9178 9163 9181 9194
* 17 6916
* 549 17
* 127 9197
= 9198 268
spec 9055 5 9056
refl 9196
law 9201
subst 9199 6916 9173 9200 9202
spec 9131 5 9132
subst 9172 9196 9174 9203 9204
subst 9172 9174 9163 9195 9205
= 9027 2362
refl 9024
law 9208
subst 9207 6582 9037 9057 9209
subst 9169 9170 9163 9206 9210
subst 9168 9024 9163 9211 9160
subst 9029 9166 9164 9167 9212
subst 9165 9025 9164 9213 9160
= 9011 1644
= 9010 1
* 542 1999
* 549 1197
= 9218 1
* 5 6582
* 17 9026
= 9221 70
refl 9220
law 9223
subst 9222 6582 9037 9057 9224
* 9173 17
* 9175 1
* 17 7497
= 9227 9228
spec 7093 542 7094
spec 9229 17 9230
* 6916 17
* 9197 127
= 9233 2091
refl 9232
law 9235
subst 9234 6916 9173 9200 9236
= 1 9233
* 9197 1
* 549 70
= 9239 9240
spec 9083 5 9084
spec 9241 17 9242
subst 9238 9232 9217 9243 9236
subst 9219 9232 9226 9237 9244
subst 9219 9226 9220 9231 9245
subst 9219 9220 9163 9225 9246
= 9010 7497
refl 9017
law 9249
subst 9248 69 1999 9185 9250
subst 9216 9217 9163 9247 9251
refl 9018
law 9253
subst 9215 9017 9163 9252 9254
subst 9023 9166 9164 9167 9255
subst 9023 9164 9025 9214 9256
subst 9023 9025 9020 9162 9257
mp 9021 9022 9258
intro 9259
mp 9015 9016 9260
intro 9261
mp 9009 1721 9262
intro 9263
gen 9264
mp 933 1721 9265
intro 9266
dne 9267
mp 9000 1721 9268
intro 9269
gen 9270
mp 936 1721 9271
intro 9272
dne 9273
mp 8992 1721 9274
intro 9275
gen 9276
mp 986 1721 9277
intro 9278
dne 9279
intro 9280
intro 9281
gen 9282
gen 9283
gen 9284
gen 9285
mp 993 8984 9286
intro 9287
spec 7613 1 1721
= 963 961
spec 7601 5 1721
+ 142 6908
= 1 9292
refl 961
law 9294
subst 9293 961 963 1721 9295
mp 9290 9291 9296
intro 9297
mp 7603 9289 9298
intro 9299
mp 7615 1721 9300
intro 9301
gen 9302
mp 966 1721 9303
intro 9304
dne 9305
mp 7606 1721 9306
intro 9307
gen 9308
mp 969 1721 9309
intro 9310
dne 9311
intro 9312
gen 9313
gen 9314
gen 9315
mp 983 9288 9316
intro 9317
= 8691 8985
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
= 8876 8993
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
+ 549 7639
= 9333 9002
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
* 1330 5
+ 720 9341
* 1330 1
+ 542 9343
= 9342 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
* 720 148
+ 549 9352
= 9353 9002
imp 9354 89
all 9355
imp 9356 89
spec 9349 150 1721
* 549 150
+ 542 9359
* 549 25
+ 142 9361
= 9360 9362
spec 9355 25 1721
= 9353 1
+ 542 9026
+ 9366 7618
* 720 142
+ 549 9368
* 720 17
+ 9369 9370
= 9371 1
+ 394 9197
+ 9373 7618
+ 542 8107
+ 9375 9370
= 9376 1
+ 7619 9197
+ 542 9370
+ 9379 8107
= 9380 1
+ 8993 9197
+ 394 7639
+ 9383 8107
= 9384 1
+ 9175 142
+ 9054 9386
* 720 150
+ 394 9388
= 1 9389
= 9389 1
+ 9054 9175
+ 142 9392
* 5 720
* 127 720
+ 9394 9395
+ 394 9396
= 9397 1
+ 142 9175
+ 9054 9399
+ 394 9395
+ 9394 9401
+ 9394 1
= 9402 9403
spec 3837 9175 3838
refl 9400
law 9406
subst 9404 9399 9386 9405 9407
+ 394 9403
+ 9394 1644
= 9409 9410
+ 542 8
+ 5 2756
= 9412 9413
all 9414
spec 34 142 1721
spec 9415 9054 9416
spec 9411 9175 9417
subst 9398 9400 9387 9408 9418
= 9389 1644
= 9388 1
* 549 42
* 720 3651
= 9423 1
+ 7497 9197
+ 7639 8107
= 9426 1
+ 9054 9197
+ 9394 8107
= 9429 9403
* 1 720
= 7641 9431
spec 66 549 1721
spec 9432 17 9433
refl 9428
law 9435
subst 9430 9197 9175 9434 9436
+ 1 8107
= 9426 9438
spec 9432 1 9433
refl 9425
law 9441
subst 9439 7497 9054 9440 9442
subst 9427 9428 9392 9437 9443
* 720 8
+ 7639 7641
= 9445 9446
* 1330 8
+ 9341 9343
= 9448 9449
all 9450
spec 74 549 1721
spec 9451 1 9452
spec 9447 17 9453
subst 9424 9425 9392 9444 9454
= 9388 7641
refl 9361
law 9457
subst 9456 25 42 2719 9458
subst 9421 9422 9392 9455 9459
refl 9362
law 9461
subst 9420 9361 9392 9460 9462
subst 9391 9393 9387 9419 9463
subst 9390 9362 9387 9464 9462
+ 9054 142
+ 9466 9175
+ 9394 394
+ 9468 9395
= 9469 1
+ 9468 1
= 9471 9410
* 17 1330
+ 9473 5
+ 9474 1
+ 9473 8
= 9475 9476
all 9477
spec 23 9054 1721
spec 9478 142 9479
spec 9472 9175 9480
subst 9470 9400 9387 9408 9481
+ 9466 9197
+ 9468 8107
= 9484 9471
refl 9483
law 9486
subst 9485 9197 9175 9434 9487
= 9384 9438
= 9383 1
+ 142 9054
spec 3837 9054 3838
= 9383 1644
refl 8993
law 9494
subst 9493 7497 9054 9440 9495
subst 9490 9491 9466 9492 9496
refl 9382
law 9498
subst 9489 8993 9466 9497 9499
subst 9385 9483 9467 9488 9500
subst 9385 9467 9387 9482 9501
subst 9385 9387 9362 9465 9502
= 9380 9438
refl 9378
law 9505
subst 9504 7619 8993 1721 9506
subst 9381 9382 9362 9503 9507
+ 9175 394
+ 9063 9509
= 1 9380
+ 9063 394
+ 9512 9175
* 17 720
+ 9514 542
+ 9515 9395
= 9516 1
+ 394 9175
+ 9063 9518
+ 542 9395
+ 9514 9520
+ 9514 1
= 9521 9522
+ 1 542
= 2756 9524
spec 15 394 1721
spec 9525 9175 9526
refl 9519
law 9528
subst 9523 9518 9509 9527 9529
+ 9515 1
+ 9514 2756
= 9531 9532
* 127 1330
+ 9534 5
+ 9535 1
+ 9534 8
= 9536 9537
all 9538
spec 23 9063 1721
spec 9539 394 9540
spec 9533 9175 9541
subst 9517 9519 9510 9530 9542
+ 9512 9197
+ 9515 8107
= 9545 9531
refl 9544
law 9547
subst 9546 9197 9175 9434 9548
= 9379 1
+ 394 9063
spec 9525 9063 9526
= 9379 2756
spec 9432 5 9433
refl 7619
law 9555
subst 9553 7618 9063 9554 9556
subst 9550 9551 9512 9552 9557
subst 9504 7619 9512 9558 9506
subst 9381 9544 9513 9549 9559
subst 9381 9513 9510 9543 9560
subst 9511 9378 9510 9561 9506
+ 9509 9063
+ 9395 542
+ 9564 9514
= 9565 1
+ 9175 9512
+ 9395 9522
+ 9395 1
+ 9514 9569
= 9568 9570
* 142 1330
+ 9572 8
+ 9572 1
+ 5 9574
= 9573 9575
all 9576
spec 34 9175 1721
spec 9577 9063 9578
spec 9571 394 9579
+ 9175 9551
+ 542 9514
+ 9395 9582
= 9583 9569
refl 9581
law 9585
subst 9584 9551 9512 9552 9586
+ 9564 1
+ 9395 2756
= 9588 9589
+ 9572 5
+ 9591 1
= 9592 9573
all 9593
spec 23 9175 1721
spec 9594 394 9595
spec 9590 9063 9596
subst 9566 9581 9567 9587 9597
subst 9566 9567 9510 9580 9598
+ 9509 7618
+ 9564 9370
= 9601 9588
refl 9600
law 9603
subst 9602 7618 9063 9554 9604
+ 1 9370
= 9376 9606
= 9375 1
= 9375 2756
refl 9373
law 9610
subst 9609 9197 9175 9434 9611
subst 9608 9518 9509 9527 9612
refl 9374
law 9614
subst 9607 9373 9509 9613 9615
subst 9377 9600 9563 9605 9616
subst 9377 9563 9510 9599 9617
subst 9377 9510 9378 9562 9618
subst 9377 9378 9362 9508 9619
= 9371 9606
refl 9367
law 9622
subst 9621 9366 9373 1721 9623
subst 9372 9374 9362 9620 9624
+ 9104 542
+ 9063 9626
= 1 9371
+ 9626 9063
* 142 720
+ 9630 549
+ 9631 9514
= 9632 1
+ 9063 542
+ 9104 9634
+ 9630 9522
+ 9630 1
+ 9514 9637
= 9636 9638
* 394 1330
+ 9640 8
+ 9640 1
+ 5 9642
= 9641 9643
all 9644
spec 34 9104 1721
spec 9645 9063 9646
spec 9639 542 9647
+ 542 9063
+ 9104 9649
+ 549 9514
+ 9630 9651
= 9652 9637
+ 1 549
= 2765 9654
spec 15 542 1721
spec 9655 9063 9656
refl 9650
law 9658
subst 9653 9649 9634 9657 9659
+ 9631 1
+ 9630 2765
= 9661 9662
+ 9640 5
+ 9664 1
= 9665 9641
all 9666
spec 23 9104 1721
spec 9667 542 9668
spec 9663 9063 9669
subst 9633 9650 9635 9660 9670
subst 9633 9635 9627 9648 9671
+ 9626 7618
+ 9631 9370
= 9674 9661
refl 9673
law 9676
subst 9675 7618 9063 9554 9677
= 9369 1
+ 542 9104
spec 9655 9104 9656
= 9369 2765
spec 9432 127 9433
refl 9366
law 9684
subst 9682 9026 9104 9683 9685
subst 9679 9680 9626 9681 9686
subst 9621 9366 9626 9687 9623
subst 9372 9673 9629 9678 9688
subst 9372 9629 9627 9672 9689
subst 9628 9367 9627 9690 9623
+ 9063 9104
+ 542 9692
+ 9514 9630
+ 549 9694
= 9695 1
+ 9063 9680
+ 549 9630
+ 9514 9698
= 9699 9522
refl 9697
law 9701
subst 9700 9680 9626 9681 9702
+ 549 9522
+ 9514 2765
= 9704 9705
+ 720 8
+ 5 2800
= 9707 9708
all 9709
spec 34 542 1721
spec 9710 9063 9711
spec 9706 9104 9712
subst 9696 9697 9627 9703 9713
= 9353 2765
= 9352 1
* 549 3651
* 720 3656
= 9718 1
+ 7618 9026
+ 9370 9368
= 9721 1
+ 9063 9026
+ 9514 9368
= 9724 9522
refl 9723
law 9726
subst 9725 9026 9104 9683 9727
+ 1 9368
= 9721 9729
refl 9720
law 9731
subst 9730 7618 9063 9554 9732
subst 9722 9723 9692 9728 9733
* 720 25
+ 9370 7641
= 9735 9736
spec 9451 5 9452
spec 9737 127 9738
subst 9719 9720 9692 9734 9739
= 9352 7641
refl 9359
law 9742
subst 9741 150 3651 3709 9743
subst 9716 9717 9692 9740 9744
refl 9360
law 9746
subst 9715 9359 9692 9745 9747
subst 9365 9693 9627 9714 9748
subst 9365 9627 9367 9691 9749
subst 9365 9367 9362 9625 9750
mp 9363 9364 9751
intro 9752
mp 9357 9358 9753
intro 9754
mp 9351 1721 9755
intro 9756
gen 9757
mp 8996 1721 9758
intro 9759
dne 9760
mp 9340 1721 9761
intro 9762
gen 9763
mp 8999 1721 9764
intro 9765
dne 9766
mp 9332 1721 9767
intro 9768
gen 9769
mp 933 1721 9770
intro 9771
dne 9772
mp 9325 1721 9773
intro 9774
gen 9775
mp 936 1721 9776
intro 9777
dne 9778
intro 9779
intro 9780
gen 9781
gen 9782
gen 9783
gen 9784
mp 959 9318 9785
intro 9786
+ 127 161
= 962 9788
imp 9789 89
all 9790
imp 9791 89
= 962 161
imp 9793 89
all 9794
imp 9795 89
= 929 3793
imp 9797 89
all 9798
imp 9799 89
= 929 142
imp 9801 89
all 9802
imp 9803 89
imp 9800 9804
imp 2889 9805
= 2892 18
imp 9807 89
all 9808
imp 9809 89
imp 9810 2896
imp 2900 9811
all 9812
spec 913 127 1721
spec 9813 17 9814
spec 9806 163 9815
= 163 163
spec 9794 5 1721
refl 163
law 9819
mp 9817 9818 9820
intro 9821
mp 9796 9816 9822
= 268 915
spec 9790 1 1721
= 1 9788
refl 915
law 9827
subst 9826 915 916 1721 9828
+ 0 960
= 1 9830
= 9830 1
+ 0 2091
spec 3 2091 1721
= 9830 2
refl 916
law 9836
subst 9835 268 2091 7201 9837
subst 9832 9833 2091 9834 9838
subst 9831 916 2091 9839 9837
subst 4424 2091 916 9840 7201
subst 4424 916 915 9829 9841
mp 9824 9825 9842
intro 9843
mp 9792 9823 9844
mp 987 1721 9845
intro 9846
gen 9847
mp 919 1721 9848
intro 9849
dne 9850
mp 272 1721 9851
intro 9852
gen 9853
mp 922 1721 9854
intro 9855
dne 9856
intro 9857
gen 9858
gen 9859
mp 926 9787 9860
intro 9861
+ 5 17
= 268 9863
imp 9864 89
all 9865
imp 9866 89
= 929 18
imp 9868 89
all 9869
imp 9870 89
imp 9871 2889
imp 2885 9872
all 9873
spec 803 17 1721
spec 9874 1 9875
spec 6409 5 9876
mp 754 9877 1721
spec 2095 1 2096
subst 2881 8 13 9879 1721
mp 9867 9878 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
mp 914 9862 9886
intro 9887
mp 893 1721 1721
intro 9889
intro 9890
mp 895 1721 9891
intro 9892
dne 9893
mp 298 1721 1721
intro 9895
intro 9896
mp 892 9894 9897
intro 9898
dne 9899
mp 298 1721 9900
mp 895 1721 8742
intro 9902
dne 9903
mp 446 1721 9904
imp 527 446
imp 398 9906
all 9907
imp 9908 89
imp 6307 9909
imp 9910 89
imp 9911 89
imp 6707 9912
mp 9911 1721 1721
intro 9914
intro 9915
mp 9913 1721 9916
intro 9917
dne 9918
mp 9908 1721 1721
intro 9920
intro 9921
mp 9910 9919 9922
intro 9923
dne 9924
spec 9907 1 9925
mp 527 9926 1721
mp 446 9927 1721
intro 9928
intro 9929
gen 9930
mp 899 9905 9931
intro 9932
mp 902 9901 9933
intro 9934
intro 9935
gen 9936
gen 9937
gen 9938
mp 909 9888 9939
intro 9940
imp 862 89
all 9942
imp 9943 89
imp 7825 89
all 9945
imp 9946 89
spec 9945 1 1721
imp 1029 7825
imp 1070 7857
all 9950
imp 7951 7884
all 9952
all 9953
spec 866 127 1721
spec 9954 17 9955
spec 9951 5 9956
spec 9949 1 9957
mp 838 9958 1721
mp 862 9948 9959
intro 9960
mp 9947 1721 9961
intro 9962
gen 9963
mp 840 1721 9964
intro 9965
dne 9966
mp 9944 1721 9967
intro 9968
gen 9969
mp 843 8483 9970
intro 9971
dne 9972
mp 885 1721 9973
intro 9974
= 5 5
imp 206 9976
+ 59 17
= 9978 17
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 201 9983
imp 9984 89
imp 259 9985
imp 9986 89
imp 9977 9987
imp 9988 89
spec 883 5 1721
intro 2195
mp 9977 1721 9991
mp 9986 9992 8546
intro 9993
mp 9989 9990 9994
intro 9995
mp 885 1721 9996
intro 9997
mp 207 9975 9998
intro 9999
dne 10000
gen 10001
gen 10002
mp 887 9941 10003
intro 10004
mp 850 1721 8577
mp 453 1721 8570
spec 853 5 1721
mp 837 1721 7966
intro 10009
dne 10010
mp 835 10008 10011
intro 10012
mp 855 10007 10013
intro 10014
intro 10015
mp 859 10006 10016
intro 10017
intro 10018
gen 10019
gen 10020
gen 10021
gen 10022
mp 867 10005 10023
intro 10024
spec 367 1 1721
mp 259 10026 1721
imp 7733 89
all 10028
imp 10029 89
imp 7746 89
all 10031
imp 10032 89
subst 869 5 208 1721 2195
= 7 183
imp 10035 89
all 10036
imp 10037 89
+ 1484 5
= 10039 142
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10038 10044
imp 10045 89
imp 10046 89
all 10047
spec 330 1 1721
spec 329 17 10049
+ 1947 1
= 10051 394
imp 10052 89
imp 1736 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
= 7 593
imp 10062 89
all 10063
imp 10064 89
+ 598 1
= 10066 542
imp 10067 89
imp 10065 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
spec 10074 1 1721
imp 616 10041
imp 10078 89
spec 10056 5 1721
mp 616 1721 1721
mp 10040 10081 1721
intro 10082
mp 10079 10080 10083
intro 10084
mp 10058 10077 10085
intro 10086
mp 10076 1721 10087
intro 10088
gen 10089
mp 10042 1721 10090
intro 10091
dne 10092
intro 10093
mp 10043 1721 1721
intro 10095
intro 10096
mp 10045 1721 10097
intro 10098
dne 10099
mp 10043 10094 10100
intro 10101
mp 10038 1721 1721
intro 10103
intro 10104
mp 10045 1721 10105
intro 10106
dne 10107
mp 10038 10102 10108
intro 10109
mp 10046 10110 1721
mp 10061 1721 10111
intro 10112
gen 10113
mp 10048 10050 10114
intro 10115
dne 10116
subst 10033 208 5 10034 10117
mp 10030 1721 10118
intro 10119
gen 10120
mp 211 10027 10121
intro 10122
dne 10123
intro 10124
gen 10125
gen 10126
mp 847 10025 10127
intro 10128
mp 102 1721 7030
spec 92 1 1721
mp 92 1721 10131
intro 1721
intro 10133
gen 10134
mp 826 10132 10135
intro 10136
mp 829 10130 10137
intro 10138
gen 10139
mp 833 10129 10140
intro 10141
imp 302 294
spec 221 5 1721
spec 10143 1 10144
mp 215 10145 1721
imp 1249 402
imp 147 206
imp 10148 89
imp 10147 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
spec 10152 1 1721
mp 814 1721 10133
mp 132 1721 1721
intro 10157
dne 10158
intro 10159
mp 815 10156 10160
intro 10161
mp 818 10155 10162
intro 10163
mp 10154 1721 10164
intro 10165
gen 10166
mp 218 10146 10167
intro 10168
dne 10169
mp 821 1721 10170
intro 10171
= 2446 5
imp 219 10173
imp 123 8524
imp 10175 89
imp 10174 10176
imp 10177 89
spec 819 0 1721
= 2100 1
spec 229 1 1721
spec 228 5 10181
mp 219 10182 1721
mp 123 10183 1721
subst 10180 1 5 10184 2450
intro 10185
mp 10174 1721 10186
mp 10175 10187 8540
intro 10188
mp 10178 10179 10189
intro 10190
mp 821 1721 10191
intro 10192
mp 215 10172 10193
intro 10194
dne 10195
gen 10196
gen 10197
mp 823 10142 10198
intro 10199
spec 789 1 1721
= 70 1056
imp 10202 89
all 10203
imp 10204 89
= 70 8035
imp 10206 89
all 10207
imp 10208 89
imp 10209 750
imp 10205 10210
spec 803 1 1721
spec 802 69 10212
spec 10211 51 10213
= 1 378
subst 10215 69 1999 9185 7987
= 70 163
imp 10217 89
all 10218
imp 10219 89
imp 6307 10220
spec 278 5 6713
spec 10221 17 10222
mp 298 10223 1721
subst 750 1999 69 10216 10224
mp 1235 10214 10225
mp 809 10226 1721
mp 788 10201 10227
intro 10228
intro 10229
gen 10230
gen 10231
gen 10232
mp 813 10200 10233
intro 10234
+ 127 17
= 962 10236
imp 10237 89
all 10238
= 929 127
imp 10240 89
all 10241
imp 10242 89
+ 142 127
+ 10244 1
= 10245 142
imp 10246 89
all 10247
imp 10248 89
spec 102 142 1721
subst 2900 0 17 8573 10250
intro 10251
= 128 0
imp 10253 89
all 10254
imp 10255 89
spec 794 17 1721
+ 127 142
+ 10258 1
+ 0 142
= 10259 10260
imp 10261 89
all 10262
imp 10263 89
+ 0 5
= 3846 10265
imp 10266 89
all 10267
imp 10268 89
= 143 0
imp 10270 89
all 10271
imp 10272 89
imp 10269 10273
+ 505 1
= 10275 18
imp 10276 89
all 10277
imp 10278 89
imp 10279 1861
all 10280
spec 181 17 1721
spec 10281 0 10282
spec 10274 127 10283
= 10245 10260
imp 10285 89
all 10286
imp 10287 89
= 10259 10244
imp 10289 89
all 10290
imp 10291 89
+ 142 394
+ 10293 1
+ 394 142
= 10294 10295
imp 10296 89
all 10297
imp 10298 89
+ 10295 1
= 10300 5
imp 10301 89
all 10302
imp 10303 89
= 10294 5
imp 10305 89
all 10306
imp 10307 89
imp 10304 10308
imp 10299 10309
+ 0 127
+ 394 542
+ 10312 1
= 10313 17
imp 10314 89
all 10315
imp 10316 89
= 10313 5
imp 10318 89
all 10319
imp 10320 89
imp 123 10321
imp 10317 10322
all 10323
+ 17 127
spec 140 10325 1721
spec 10324 10236 10326
spec 10310 10311 10327
= 10325 10236
= 10258 1
imp 10330 10308
spec 125 10325 1721
spec 10331 10236 10332
= 1 10244
spec 3674 17 3675
refl 10236
law 10336
subst 10334 10236 10325 10335 10337
mp 10329 10333 10338
mp 10292 10328 10339
= 143 10260
imp 10341 89
all 10342
imp 10343 89
= 10300 394
imp 10345 89
all 10346
imp 10347 89
imp 1865 10304
imp 10348 10349
+ 542 394
+ 10351 1
= 10352 17
imp 10353 89
all 10354
imp 10355 89
= 10352 5
imp 10357 89
all 10358
imp 10359 89
imp 123 10360
imp 10356 10361
all 10362
spec 140 10236 1721
spec 10363 127 10364
spec 10350 10311 10365
mp 10249 10366 1721
= 127 10311
imp 4127 1865
spec 125 127 1721
spec 10369 10311 10370
= 1 10260
spec 3 127 1721
refl 10311
law 10374
subst 10372 10311 127 10373 10375
mp 10368 10371 10376
mp 10344 10367 10377
mp 10288 10340 10378
mp 10264 10284 10379
mp 10256 10257 10380
mp 848 10252 10381
intro 10382
= 8049 142
imp 10384 89
all 10385
imp 10386 89
= 10245 927
imp 10388 89
all 10389
imp 10390 89
= 10300 6582
imp 10392 89
all 10393
imp 10394 89
+ 6582 1
= 10396 5
imp 10397 89
all 10398
imp 10399 89
imp 10400 10304
imp 10395 10401
spec 10363 962 10364
spec 10402 127 10403
= 10236 962
= 10244 1
imp 10406 10304
spec 125 10236 1721
spec 10407 962 10408
= 1 927
refl 962
law 10411
subst 10410 962 10236 1721 10412
mp 10405 10409 10413
mp 10391 10404 10414
= 7833 142
imp 10416 89
all 10417
imp 10418 89
= 8049 6908
imp 10420 89
all 10421
imp 10422 89
* 542 127
= 10396 10424
imp 10425 89
all 10426
imp 10427 89
+ 10424 1
= 10429 5
imp 10430 89
all 10431
imp 10432 89
imp 10433 10400
imp 10428 10434
+ 9026 1
= 10436 17
imp 10437 89
all 10438
imp 10439 89
= 10436 5
imp 10441 89
all 10442
imp 10443 89
imp 123 10444
imp 10440 10445
all 10446
spec 140 962 1721
spec 10447 960 10448
spec 10435 127 10449
= 1644 394
imp 10451 89
all 10452
imp 10453 89
= 2756 542
imp 10455 89
all 10456
imp 10457 89
= 10396 6916
imp 10459 89
all 10460
imp 10461 89
imp 123 10462
imp 10458 10463
= 2765 549
imp 10465 89
all 10466
imp 10467 89
+ 9197 1
= 10469 7618
imp 10470 89
all 10471
imp 10472 89
imp 123 10473
imp 10468 10474
all 10475
= 2800 127
imp 10477 89
all 10478
imp 10479 89
+ 9370 1
= 10481 163
imp 10482 89
all 10483
imp 10484 89
imp 123 10485
imp 10480 10486
all 10487
all 10488
spec 172 142 1721
spec 10489 142 10490
spec 10476 1 10491
spec 10464 5 10492
spec 107 142 1721
mp 10454 10493 10494
mp 219 10495 10146
mp 10423 10450 10496
= 960 127
= 6908 1
imp 10499 10433
spec 125 960 1721
spec 10500 127 10501
mp 10498 10502 1721
mp 10419 10497 10503
mp 10387 10415 10504
mp 10249 10383 10505
mp 10243 1721 10506
intro 10507
= 2892 142
imp 10509 89
all 10510
imp 10511 89
spec 10510 1 1721
= 7599 10244
+ 1 6916
= 10515 3673
= 6916 142
imp 10516 10517
+ 1 9197
= 10519 13
= 9197 5
imp 10520 10521
all 10522
spec 46 929 1721
spec 10523 127 10524
spec 10518 142 10525
= 8691 1
+ 6908 929
+ 10424 6916
= 10529 1
* 394 25
* 542 150
= 10532 1
= 10532 2892
refl 10531
law 10535
subst 10534 25 5 1721 10536
subst 10533 927 10244 1721 10537
= 1 10532
* 542 128
+ 10424 2892
= 10540 10541
* 549 8
+ 7618 7497
= 10543 10544
all 10545
spec 74 394 1721
spec 10546 17 10547
spec 10542 1 10548
subst 10539 10531 10528 10549 10536
subst 10530 10531 10244 10538 10550
= 8691 10515
= 1 10424
refl 6908
law 10554
subst 10553 6908 142 1721 10555
refl 7599
law 10557
subst 10552 142 6908 10556 10558
subst 10527 10528 10244 10551 10559
mp 10514 10526 10560
mp 10240 10513 10561
intro 10562
mp 10512 1721 10563
intro 10564
gen 10565
mp 122 1721 10566
intro 10567
dne 10568
mp 10243 1721 10569
intro 10570
mp 215 10508 10571
intro 10572
dne 10573
mp 10243 1721 10574
intro 10575
gen 10576
mp 10239 1721 10577
intro 10578
dne 10579
mp 2877 1721 10580
intro 10581
gen 10582
mp 271 1721 10583
intro 10584
dne 10585
intro 10586
intro 10587
gen 10588
gen 10589
gen 10590
mp 804 10235 10591
intro 10592
spec 228 0 10181
mp 793 10594 1721
mp 112 10595 2197
intro 10596
gen 10597
mp 795 10593 10598
intro 10599
spec 783 1 1721
spec 782 51 10601
mp 788 10602 1721
mp 97 10603 6728
intro 10604
gen 10605
mp 790 10600 10606
intro 10607
imp 294 1072
imp 136 10609
spec 229 5 1721
spec 10610 1 10611
mp 750 2149 1721
mp 207 10613 1721
mp 123 10612 10614
spec 773 1 1721
spec 772 5 10616
mp 298 10617 1721
mp 2145 10618 1721
mp 219 10615 10619
mp 119 1721 10620
intro 10621
subst 119 0 5 2196 1721
intro 10623
= 48 17
imp 10625 89
all 10626
imp 10627 89
spec 779 5 1721
subst 446 1 0 1721 1721
mp 10628 10629 10630
mp 868 10624 10631
subst 2185 1 5 10632 2187
mp 119 1721 10633
intro 10634
mp 207 10622 10635
intro 10636
dne 10637
mp 119 1721 10638
intro 10639
subst 1072 0 1 2188 1721
intro 10641
spec 779 1 1721
subst 298 5 0 1721 1721
mp 778 10643 10644
mp 206 10642 10645
mp 119 1721 10646
intro 10647
mp 2145 10640 10648
intro 10649
dne 10650
intro 10651
intro 10652
gen 10653
gen 10654
mp 784 10608 10655
intro 10656
spec 49 1 1721
= 1 7983
refl 48
law 10660
subst 10659 48 5 1721 10661
subst 1072 48 0 10658 10662
mp 868 1721 10663
intro 10664
gen 10665
mp 777 1721 10666
intro 10667
dne 10668
intro 10669
gen 10670
mp 780 10657 10671
intro 10672
= 7726 17
imp 10674 89
all 10675
imp 10676 89
= 128 163
imp 10678 89
all 10679
imp 10680 89
= 143 161
imp 10682 89
all 10683
imp 10684 89
= 162 5
imp 10686 89
all 10687
imp 10688 89
imp 10689 665
imp 10685 10690
spec 1868 70 1869
spec 10691 5 10692
= 143 960
imp 10694 89
all 10695
imp 10696 89
imp 259 10697
spec 289 17 1721
spec 10698 1 10699
mp 259 10700 8482
mp 10681 10693 10701
imp 8949 10689
spec 125 70 1721
spec 10703 5 10704
mp 747 10705 1721
mp 10677 10702 10706
intro 10707
= 163 268
subst 10709 1 0 1721 6695
subst 8949 7766 0 7781 10710
subst 1072 70 0 10711 8962
mp 868 1721 10712
intro 10713
mp 207 10708 10714
mp 132 1721 10715
intro 10716
gen 10717
mp 749 1721 10718
intro 10719
dne 10720
intro 10721
intro 10722
gen 10723
gen 10724
mp 774 10673 10725
intro 10726
imp 2889 750
imp 8690 10728
spec 758 1 1721
spec 757 127 10730
spec 10729 17 10731
mp 527 10732 1721
mp 987 10733 1721
mp 446 6733 10734
mp 298 10735 1721
intro 10736
intro 10737
gen 10738
intro 10739
intro 10740
gen 10741
gen 10742
gen 10743
mp 770 10727 10744
intro 10745
= 7206 17
spec 10241 59 1721
* 394 69
= 10749 1
* 6908 5
= 10751 1
= 10751 64
refl 6963
law 10754
subst 10753 960 127 1721 10755
subst 10752 268 17 1721 10756
= 1 10751
* 394 70
= 6909 10759
* 6916 1
* 542 59
= 10761 10762
all 10763
spec 86 142 1721
spec 10764 5 10765
spec 10760 1 10766
subst 10758 6963 7206 10767 10755
subst 10750 6963 17 10757 10768
mp 10747 10748 10769
intro 10770
mp 10243 1721 10771
intro 10772
gen 10773
mp 271 1721 10774
intro 10775
dne 10776
mp 2877 1721 10777
intro 10778
gen 10779
mp 271 1721 10780
intro 10781
dne 10782
intro 10783
intro 10784
gen 10785
gen 10786
gen 10787
mp 759 10746 10788
intro 10789
imp 393 298
imp 259 10791
all 10792
+ 394 17
+ 10794 1
= 10795 5
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 10793 10800
imp 10801 89
imp 10802 89
imp 259 10803
imp 10804 89
imp 10805 89
all 10806
+ 542 127
+ 10808 1
= 10809 5
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 301 10814
imp 10815 89
imp 10816 89
imp 259 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
spec 311 128 1721
spec 10822 5 10823
imp 1339 355
imp 1453 10825
all 10826
all 10827
imp 10828 89
imp 1536 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 729 680
imp 713 10838
all 10839
all 10840
imp 10841 89
all 10842
= 8 394
imp 10844 89
all 10845
imp 10846 89
imp 10847 298
imp 259 10848
all 10849
imp 1339 680
imp 1453 10851
all 10852
all 10853
imp 10854 89
all 10855
imp 10856 89
imp 2797 10857
imp 10850 10858
imp 259 10859
imp 5390 680
imp 541 10861
all 10862
all 10863
imp 10864 89
all 10865
imp 10866 89
imp 2769 10867
imp 301 10868
imp 259 10869
all 10870
= 3015 551
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 548 10876
imp 10877 89
imp 10878 680
imp 541 10879
all 10880
all 10881
imp 10882 89
all 10883
imp 10884 89
imp 2808 10885
imp 301 10886
imp 259 10887
all 10888
all 10889
spec 693 142 1721
spec 10890 127 10891
spec 10871 17 10892
spec 10860 1 10893
mp 259 10894 1721
mp 10793 10895 1721
= 1644 10794
imp 10897 89
all 10898
imp 10899 89
= 2756 10808
imp 10901 89
all 10902
imp 10903 89
imp 10813 2797
imp 10904 10905
= 2765 17
imp 10907 89
all 10908
imp 10909 89
imp 123 2769
imp 10910 10911
all 10912
spec 140 142 1721
spec 10913 3793 10914
spec 10906 1 10915
= 3793 3793
spec 10898 5 1721
refl 3793
law 10919
mp 10917 10918 10920
intro 10921
mp 10900 10916 10922
mp 10799 10923 1721
mp 1865 10896 10924
imp 5390 355
imp 1600 10926
all 10927
all 10928
imp 10929 89
imp 3430 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
= 592 4936
imp 10939 89
all 10940
imp 10941 89
* 1 4936
+ 10943 142
= 5 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10942 10949
imp 10950 89
= 142 5038
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 5036 10956
imp 10957 89
= 127 5038
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 5036 10963
imp 10964 89
imp 10958 10965
imp 1453 10966
all 10967
all 10968
imp 10969 89
imp 10951 10970
imp 10971 89
imp 10972 89
all 10973
imp 10847 446
imp 259 10975
all 10976
imp 6364 527
imp 259 10978
all 10979
* 1380 142
s 10981
= 184 10982
imp 10983 89
all 10984
imp 10985 89
* 1 10982
+ 10987 17
= 5 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10986 10993
imp 10994 89
= 394 551
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 548 11000
imp 11001 89
imp 11002 565
imp 1600 11003
all 11004
all 11005
imp 11006 89
imp 10995 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 294 11012
imp 10980 11013
imp 523 11014
imp 294 398
imp 259 11016
all 11017
= 5 4777
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 4776 11023
imp 11024 89
= 542 722
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 719 11030
imp 11031 89
= 127 722
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 719 11037
imp 11038 89
imp 11032 11039
imp 541 11040
all 11041
all 11042
imp 11043 89
imp 11025 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 393 11049
imp 11018 11050
imp 389 11051
all 11052
spec 581 1 1721
spec 580 5 11054
spec 11053 127 11055
spec 11015 17 11056
mp 255 11057 1721
mp 10977 11058 1721
= 10809 17
imp 11060 89
all 11061
imp 11062 89
= 128 10808
imp 11064 89
all 11065
imp 11066 89
+ 549 142
= 143 11068
imp 11069 89
all 11070
imp 11071 89
+ 11068 1
= 11073 5
imp 11074 89
all 11075
imp 11076 89
imp 11077 665
imp 11072 11078
spec 1868 10794 1869
spec 11079 5 11080
+ 17 394
= 11082 10794
spec 11065 394 1721
spec 2029 394 2030
mp 11083 11084 11085
intro 11086
mp 11067 11081 11087
mp 11063 11088 1721
mp 132 11059 11089
= 1781 2919
imp 11091 89
all 11092
imp 11093 89
+ 2924 542
= 17 11095
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 11094 11100
imp 11101 89
imp 5413 355
imp 2914 11103
all 11104
all 11105
imp 11106 89
imp 11102 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
spec 11113 1 1721
imp 1339 10965
imp 1453 11117
all 11118
all 11119
imp 11120 89
imp 10951 11121
imp 11122 89
spec 10933 17 1721
mp 10951 1721 1721
= 394 5312
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 5310 11130
imp 11131 89
= 142 5312
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 5310 11137
imp 11138 89
imp 11132 11139
imp 4662 11140
= 394 722
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 719 11146
imp 11147 89
imp 11032 11148
imp 2914 11149
all 11150
spec 11151 5 1721
spec 11141 1 11152
mp 1453 11153 1721
* 313 1330
s 11155
= 7 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 5
= 2572 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
imp 11169 11132
imp 4662 11170
imp 5413 11032
imp 2914 11172
all 11173
spec 11174 5 1721
spec 11171 1 11175
mp 1453 11176 1721
mp 1339 11177 1721
mp 10958 11154 11178
intro 11179
intro 11180
gen 11181
gen 11182
mp 11120 11125 11183
intro 11184
mp 11123 11124 11185
intro 11186
mp 10935 11116 11187
intro 11188
intro 11189
mp 10969 1721 1721
intro 11191
intro 11192
mp 10971 1721 11193
intro 11194
dne 11195
mp 10969 11190 11196
intro 11197
intro 11125
intro 11199
mp 10971 1721 11200
intro 11201
dne 11202
mp 10951 11198 11203
intro 11204
mp 10972 11205 1721
mp 11115 1721 11206
intro 11207
gen 11208
mp 10974 11090 11209
intro 11210
dne 11211
mp 10938 1721 11212
intro 11213
gen 11214
mp 10843 10925 11215
intro 11216
dne 11217
intro 11218
mp 10799 1721 1721
intro 11220
intro 11221
mp 10801 1721 11222
intro 11223
dne 11224
mp 10799 11219 11225
intro 11226
mp 10793 1721 1721
intro 11228
intro 11229
mp 10801 1721 11230
intro 11231
dne 11232
mp 10793 11227 11233
intro 11234
mp 10802 1721 1721
intro 11236
intro 11237
mp 10804 1721 11238
intro 11239
dne 11240
mp 10802 11235 11241
intro 11242
mp 259 1721 1721
intro 11244
intro 11245
mp 10804 1721 11246
intro 11247
dne 11248
mp 259 11243 11249
intro 11250
mp 10805 11251 1721
mp 10837 1721 11252
intro 11253
gen 11254
mp 10807 10824 11255
intro 11256
dne 11257
gen 11258
gen 11259
gen 11260
gen 11261
mp 746 10790 11262
intro 11263
imp 729 10965
imp 1115 11265
all 11266
all 11267
imp 11268 89
all 11269
imp 11270 89
imp 294 11271
all 11272
spec 11272 5 1721
mp 7276 11274 7298
intro 11275
= 184 591
imp 11277 89
all 11278
imp 11279 89
imp 11280 11265
all 11281
all 11282
imp 11283 89
all 11284
imp 11285 89
imp 453 11286
imp 11272 11287
all 11288
imp 1288 681
all 11290
all 11291
imp 11292 89
all 11293
imp 11294 89
imp 2159 11295
ind 11272
= 0 348
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 337 11302
imp 11303 89
imp 5045 11304
imp 1288 11305
all 11306
all 11307
spec 11293 0 1721
mp 11308 11309 6267
intro 11310
intro 11311
mp 11296 11297 11312
mp 294 1721 1721
imp 1339 565
imp 1740 11315
all 11316
all 11317
imp 11318 89
all 11319
imp 11320 89
imp 5319 89
all 11322
imp 729 89
all 11324
imp 11325 89
= 1330 348
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 337 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
all 11336
spec 365 394 1721
spec 11337 142 11338
spec 11326 5 11339
imp 5390 11039
imp 1384 11341
all 11342
all 11343
imp 11344 89
all 11345
imp 11346 89
s 2348
= 184 11348
imp 11349 89
all 11350
imp 11351 89
* 1 11348
+ 11353 17
= 5 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11352 11359
imp 11360 89
imp 11148 11039
imp 713 11362
all 11363
all 11364
imp 11365 89
imp 11361 11366
imp 11367 89
imp 11368 89
all 11369
imp 10847 1177
imp 259 11371
all 11372
* 593 542
s 11374
= 184 11375
imp 11376 89
all 11377
imp 11378 89
* 1 11375
+ 11380 17
= 5 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 11379 11386
imp 11387 89
= 542 1332
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 1329 11393
imp 11394 89
= 127 1332
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 1329 11400
imp 11401 89
imp 11395 11402
imp 1453 11403
all 11404
all 11405
imp 11406 89
imp 11388 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 10847 11412
imp 11373 11413
imp 2910 11414
imp 294 6929
imp 259 11416
all 11417
= 5 5912
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 5911 11423
imp 11424 89
= 549 5383
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 5381 11430
imp 11431 89
= 127 5383
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 5381 11437
imp 11438 89
imp 11432 11439
imp 541 11440
all 11441
all 11442
imp 11443 89
imp 11425 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 6364 11449
imp 11418 11450
imp 7458 11451
all 11452
= 720 551
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 548 11458
imp 11459 89
imp 11460 565
imp 541 11461
all 11462
all 11463
imp 11464 89
imp 537 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 294 11470
imp 530 11471
imp 523 11472
all 11473
all 11474
spec 581 5 1721
spec 11475 127 11476
spec 11453 17 11477
spec 11415 1 11478
mp 389 11479 1721
= 8 549
imp 11481 89
all 11482
imp 11483 89
imp 11484 1177
imp 259 11485
spec 11486 1 1721
mp 259 11487 1721
= 143 542
imp 11489 89
all 11490
imp 11491 89
imp 1865 123
imp 6293 11493
spec 139 127 2700
spec 11494 394 11495
mp 393 11496 1721
mp 11492 11497 1721
mp 6364 11488 11498
intro 11499
intro 11500
gen 11501
mp 401 11480 11502
= 2765 142
imp 11504 89
all 11505
imp 11506 89
imp 2808 123
imp 5532 11508
spec 139 542 2700
spec 11509 127 11510
* 591 549
s 11512
= 7 11513
imp 11514 89
all 11515
imp 11516 89
* 1 11513
+ 11518 5
= 720 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11517 11524
imp 11525 89
= 8 720
imp 11527 89
all 11528
imp 11529 89
imp 11526 11530
= 8 1330
imp 11532 89
all 11533
imp 11534 89
imp 1339 11535
all 11536
= 8 2572
imp 11538 89
all 11539
imp 11540 89
imp 5900 11541
all 11542
all 11543
spec 586 542 1721
spec 11544 394 11545
spec 11537 17 11546
spec 11531 1 11547
mp 5319 11548 1721
mp 11484 11511 11549
mp 11507 11550 1721
mp 393 11503 11551
imp 5413 11402
imp 2227 11553
all 11554
all 11555
imp 11556 89
all 11557
imp 11558 89
spec 11557 1 1721
= 5 394
imp 11561 89
= 542 6013
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 6012 11567
imp 11568 89
= 142 6013
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 6012 11574
imp 11575 89
imp 11569 11576
imp 2764 11577
= 394 5383
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 5381 11583
imp 11584 89
imp 11432 11585
imp 1600 11586
all 11587
spec 11588 5 1721
spec 11578 1 11589
mp 713 11590 1721
* 313 2572
s 11592
= 7 11593
imp 11594 89
all 11595
imp 11596 89
* 1 11593
+ 11598 5
= 3015 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11597 11604
imp 11605 89
imp 11606 11569
imp 2764 11607
imp 5437 11432
imp 1600 11609
all 11610
spec 11611 5 1721
spec 11608 1 11612
mp 713 11613 1721
mp 5390 11614 1721
mp 11148 11591 11615
intro 11616
spec 5534 394 5535
spec 5541 394 5542
mp 1384 11619 1721
mp 7371 11618 11620
mp 11562 11621 1721
mp 713 11617 11622
mp 11039 1721 11623
intro 11624
* 6 720
s 11626
= 184 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 17
= 142 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
subst 869 5 394 1721 2195
* 1380 1330
s 11642
= 7 11643
imp 11644 89
all 11645
imp 11646 89
* 1 11643
+ 11648 5
= 2572 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11647 11654
imp 11655 89
* 1804 720
s 11657
= 7 11658
imp 11659 89
all 11660
imp 11661 89
* 1 11658
+ 11663 5
= 142 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 11662 11669
imp 11670 89
= 592 11643
imp 11672 89
all 11673
imp 11674 89
+ 11648 142
= 2572 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11675 11681
imp 11682 89
* 1804 2572
s 11684
= 1657 11685
imp 11686 89
all 11687
imp 11688 89
* 1 11685
+ 11690 394
= 3015 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11689 11696
imp 11697 89
= 7 11685
imp 11699 89
all 11700
imp 11701 89
+ 11690 5
= 3015 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11702 11708
imp 11709 89
imp 11710 4127
imp 11698 11711
* 1649 3015
s 11713
= 184 11714
imp 11715 89
all 11716
imp 11717 89
* 1 11714
+ 11719 17
= 3238 11720
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
imp 11718 11725
imp 11726 89
= 7 11714
imp 11728 89
all 11729
imp 11730 89
+ 11719 5
= 3238 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11731 11737
imp 11738 89
imp 11739 119
imp 11727 11740
all 11741
* 313 3238
s 11743
= 184 11744
imp 11745 89
all 11746
imp 11747 89
* 1 11744
+ 11749 17
= 5468 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11748 11755
imp 11756 89
= 7 11744
imp 11758 89
all 11759
imp 11760 89
+ 11749 5
= 5468 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11761 11767
imp 11768 89
imp 11769 119
imp 11757 11770
all 11771
all 11772
= 5489 492
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 490 11778
imp 11779 89
= 5489 647
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 646 11785
imp 11786 89
imp 11787 119
imp 11780 11788
all 11789
all 11790
all 11791
spec 660 1330 1721
spec 11792 720 11793
spec 11773 394 11794
spec 11742 127 11795
spec 11712 1 11796
mp 11683 11797 1721
mp 11656 11798 1721
subst 11671 127 1 11799 1721
intro 11800
* 6 2572
s 11802
= 184 11803
imp 11804 89
all 11805
imp 11806 89
* 1 11803
+ 11808 17
= 3015 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 11807 11814
imp 11815 89
refl 394
law 11817
subst 7872 394 5 11641 11818
subst 11816 5 394 11819 1721
mp 11656 11801 11820
subst 11640 394 5 11641 11821
mp 11039 1721 11822
intro 11823
mp 11562 11625 11824
intro 11825
dne 11826
intro 11827
intro 11828
gen 11829
gen 11830
mp 11344 11560 11831
intro 11832
intro 11833
mp 11365 1721 1721
intro 11835
intro 11836
mp 11367 1721 11837
intro 11838
dne 11839
mp 11365 11834 11840
intro 11841
mp 11361 1721 1721
intro 11843
intro 11844
mp 11367 1721 11845
intro 11846
dne 11847
mp 11361 11842 11848
intro 11849
mp 11368 11850 1721
mp 11559 1721 11851
intro 11852
gen 11853
mp 11370 11552 11854
intro 11855
dne 11856
mp 11347 1721 11857
intro 11858
gen 11859
mp 11323 11340 11860
intro 11861
dne 11862
mp 11321 1721 11863
intro 11864
gen 11865
mp 11270 11314 11866
intro 11867
dne 11868
intro 11869
= 25 183
imp 11871 89
all 11872
imp 11873 89
imp 201 123
imp 11874 11875
spec 139 208 2700
spec 11876 17 11877
spec 117 1 1721
mp 117 11878 11879
mp 453 11880 1721
mp 294 11870 11881
intro 11882
intro 11883
gen 11884
mp 11289 11313 11885
mp 11273 11276 11886
intro 11887
intro 11888
intro 11889
gen 11890
gen 11891
gen 11892
gen 11893
mp 694 11264 11894
intro 11895
+ 500 5
= 11897 394
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 646 11902
imp 11903 89
+ 500 17
= 11905 394
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 490 11910
imp 11911 89
= 695 11348
imp 11913 89
all 11914
imp 11915 89
* 11348 1
+ 11917 127
= 11918 542
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 11916 11923
imp 11924 89
= 7 11348
imp 11926 89
all 11927
imp 11928 89
+ 11917 5
= 11930 542
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11929 11935
imp 11936 89
imp 11937 1072
imp 11925 11938
* 11375 1
+ 11940 17
= 11941 549
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11379 11946
imp 11947 89
= 7 11375
imp 11949 89
all 11950
imp 11951 89
+ 11940 5
= 11953 549
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
imp 11960 119
imp 11948 11961
all 11962
= 617 720
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 616 11968
imp 11969 89
= 319 720
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 317 11975
imp 11976 89
imp 11977 119
imp 11970 11978
all 11979
all 11980
spec 636 142 1721
spec 11981 332 11982
spec 11963 5 11983
spec 11939 1 11984
+ 11353 5
= 542 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11929 11991
imp 11992 89
imp 11993 11937
* 544 1
+ 11995 5
= 11996 549
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 548 12001
imp 12002 89
imp 558 12003
all 12004
= 720 348
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 337 12010
imp 12011 89
= 339 720
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 337 12017
imp 12018 89
imp 12012 12019
all 12020
all 12021
spec 641 142 1721
spec 12022 127 12023
spec 12005 17 12024
spec 11994 5 12025
mp 499 12026 1721
mp 11912 11985 12027
spec 11994 1 12025
mp 654 12029 1721
mp 11904 12028 12030
intro 12031
intro 12032
gen 12033
gen 12034
gen 12035
gen 12036
gen 12037
mp 661 11896 12038
intro 12039
mp 337 1721 1721
intro 12041
intro 12042
mp 354 1721 12043
intro 12044
dne 12045
mp 337 1721 12046
mp 352 1721 1721
intro 12048
intro 12049
mp 354 1721 12050
intro 12051
dne 12052
spec 11907 1 1721
* 458 5
+ 12055 17
= 12056 1
subst 7845 142 348 1721 8391
= 12056 42
= 500 491
spec 66 333 1721
spec 12060 1 12061
refl 339
law 12063
subst 12059 338 347 12062 12064
subst 12057 348 142 12058 12065
mp 340 12054 12066
intro 12067
mp 11909 1721 12068
intro 12069
gen 12070
mp 351 12053 12071
intro 12072
dne 12073
mp 343 12047 12074
intro 12075
intro 12076
gen 12077
gen 12078
gen 12079
gen 12080
mp 642 12040 12081
intro 12082
imp 603 89
all 12084
+ 598 17
= 599 12086
= 3673 2028
= 142 127
imp 12088 12089
spec 8384 17 8385
spec 12090 598 12091
+ 2535 142
= 12093 1
= 542 1
+ 4114 127
+ 2535 127
= 12096 12097
= 695 593
imp 12099 89
all 12100
imp 12101 89
= 592 1380
imp 12103 89
all 12104
imp 12105 89
+ 1457 127
= 12107 542
+ 4114 142
= 12109 542
imp 12110 219
imp 12108 12111
imp 12106 12112
= 1657 1804
imp 12114 89
all 12115
imp 12116 89
+ 1604 142
= 12118 549
* 1380 1
+ 12120 394
= 12121 549
imp 12122 219
imp 12119 12123
imp 12117 12124
all 12125
= 1781 1649
imp 12127 89
all 12128
imp 12129 89
+ 2918 394
= 12131 720
* 1804 1
+ 12133 17
= 12134 720
imp 12135 219
imp 12132 12136
imp 12130 12137
all 12138
all 12139
= 592 1796
imp 12141 89
all 12142
imp 12143 89
+ 2985 127
= 12145 1330
* 1649 1
+ 12147 17
= 12148 1330
imp 12149 219
imp 12146 12150
imp 12144 12151
all 12152
all 12153
all 12154
all 8315
spec 611 394 1721
spec 12156 142 12157
spec 12155 17 12158
spec 12140 127 12159
spec 12126 1 12160
spec 12113 5 12161
mp 12102 12162 1721
mp 603 12163 1721
mp 600 12164 1721
mp 123 10612 12165
= 1657 1380
imp 12167 89
all 12168
imp 12169 89
= 12093 542
= 12096 542
imp 12172 294
imp 12171 12173
imp 12170 12174
= 1781 1804
imp 12176 89
all 12177
imp 12178 89
+ 1604 394
= 12180 549
+ 12120 142
= 12182 549
imp 12183 219
imp 12181 12184
imp 12179 12185
all 12186
= 5600 1649
imp 12188 89
all 12189
imp 12190 89
+ 2918 542
= 12192 720
imp 12193 12136
imp 12191 12194
all 12195
all 12196
spec 12155 127 12158
spec 12197 17 12198
spec 12187 5 12199
spec 12175 1 12200
mp 597 12201 1721
mp 600 12202 1721
mp 603 12203 1721
mp 219 12166 12204
subst 869 5 1 12205 2195
subst 2185 1 5 12206 2187
refl 12086
law 12208
subst 12098 5 1 12207 12209
= 1 12107
refl 602
law 12212
subst 12211 602 394 1721 12213
subst 12095 602 12086 12210 12214
subst 12094 394 12086 12215 1721
mp 12087 12092 12216
mp 4126 1721 12217
intro 12218
gen 12219
mp 12085 1721 12220
intro 12221
dne 12222
mp 37 1721 12223
intro 12224
gen 12225
mp 620 1721 12226
intro 12227
dne 12228
intro 12229
mp 628 1721 1721
intro 12231
intro 12232
mp 630 1721 12233
intro 12234
dne 12235
mp 628 12230 12236
intro 12237
mp 317 1721 1721
intro 12239
intro 12240
mp 630 1721 12241
intro 12242
dne 12243
mp 317 12238 12244
intro 12245
mp 631 12246 1721
intro 12247
mp 621 1721 1721
intro 12249
intro 12250
mp 623 1721 12251
intro 12252
dne 12253
mp 621 12248 12254
intro 12255
intro 10081
intro 12257
mp 623 1721 12258
intro 12259
dne 12260
mp 616 12256 12261
intro 12262
mp 624 12263 1721
intro 12264
intro 12265
gen 12266
gen 12267
gen 12268
gen 12269
mp 637 12083 12270
intro 12271
s 12093
+ 12273 1
= 12274 12093
imp 12275 89
all 12276
imp 12277 89
spec 196 599 1721
+ 12107 1
= 12280 12093
imp 12281 89
all 12282
imp 12283 89
= 12274 12107
imp 12285 89
all 12286
imp 12287 89
+ 4822 394
s 12289
+ 12290 1
* 1380 17
+ 12292 142
= 12291 12293
imp 12294 89
all 12295
imp 12296 89
+ 12293 1
= 12298 5
imp 12299 89
all 12300
imp 12301 89
= 12291 5
imp 12303 89
all 12304
imp 12305 89
imp 12302 12306
imp 12297 12307
* 1804 142
+ 12309 542
s 12310
+ 12311 1
= 12312 17
imp 12313 89
all 12314
imp 12315 89
= 12312 5
imp 12317 89
all 12318
imp 12319 89
imp 123 12320
imp 12316 12321
all 12322
s 599
spec 140 12324 1721
spec 12323 602 12325
spec 12308 599 12326
+ 2535 593
+ 12328 1
= 12329 12107
imp 12330 89
all 12331
imp 12332 89
= 12274 12328
imp 12334 89
all 12335
imp 12336 89
+ 4822 1380
= 12291 12338
imp 12339 89
all 12340
imp 12341 89
+ 12338 1
= 12343 5
imp 12344 89
all 12345
imp 12346 89
imp 12347 12306
imp 12342 12348
+ 598 591
spec 12323 12350 12325
spec 12349 602 12351
+ 2535 591
+ 12353 1
= 12354 12328
imp 12355 89
all 12356
imp 12357 89
= 12274 12353
imp 12359 89
all 12360
imp 12361 89
+ 4822 593
= 12291 12363
imp 12364 89
all 12365
imp 12366 89
+ 12363 1
= 12368 5
imp 12369 89
all 12370
imp 12371 89
imp 12372 12306
imp 12367 12373
+ 598 313
spec 12323 12375 12325
spec 12374 12350 12376
= 12324 12375
= 12273 1
imp 12379 12306
spec 125 12324 1721
spec 12380 12375 12381
= 1 12353
addS 598 127
law 12384
refl 12375
law 12386
subst 12383 12375 12324 12385 12387
mp 12378 12382 12388
mp 12362 12377 12389
+ 2535 1
= 12391 2535
imp 12392 89
all 12393
imp 12394 89
+ 4822 1
= 12396 4822
imp 12397 89
all 12398
imp 12399 89
+ 4822 5
= 12368 12401
imp 12402 89
all 12403
imp 12404 89
imp 1744 12405
imp 12400 12406
+ 12309 1
= 12408 12309
imp 12409 89
all 12410
imp 12411 89
+ 12309 17
+ 12413 1
+ 12309 5
= 12414 12415
imp 12416 89
all 12417
imp 12418 89
imp 123 12419
imp 12412 12420
all 12421
+ 5714 1
= 12423 127
imp 12424 89
all 12425
imp 12426 89
+ 5714 17
+ 12428 1
= 12429 150
imp 12430 89
all 12431
imp 12432 89
imp 123 12433
imp 12427 12434
all 12435
all 12436
spec 159 598 1721
spec 12437 598 12438
spec 12422 313 12439
spec 12407 591 12440
spec 107 598 1721
mp 12395 12441 12442
mp 597 12443 1721
mp 12358 12390 12444
mp 12337 12352 12445
+ 1457 1
= 12447 12107
imp 12448 89
all 12449
imp 12450 89
= 12329 1457
imp 12452 89
all 12453
imp 12454 89
= 12343 12292
imp 12456 89
all 12457
imp 12458 89
+ 12292 1
= 12460 5
imp 12461 89
all 12462
imp 12463 89
imp 12464 12347
imp 12459 12465
+ 12309 1804
+ 12467 1
= 12468 17
imp 12469 89
all 12470
imp 12471 89
= 12468 5
imp 12473 89
all 12474
imp 12475 89
imp 123 12476
imp 12472 12477
all 12478
spec 140 12350 1721
spec 12479 601 12480
spec 12466 602 12481
* 593 183
+ 12483 1
= 12484 1457
imp 12485 89
all 12486
imp 12487 89
= 12329 12483
imp 12489 89
all 12490
imp 12491 89
* 1380 313
= 12343 12493
imp 12494 89
all 12495
imp 12496 89
+ 12493 1
= 12498 5
imp 12499 89
all 12500
imp 12501 89
imp 12502 12347
imp 12497 12503
* 591 6
spec 12479 12505 12480
spec 12504 601 12506
= 12350 12505
= 12328 1
imp 12509 12347
spec 125 12350 1721
spec 12510 12505 12511
= 1 12483
mulS 591 5
law 12514
refl 12505
law 12516
subst 12513 12505 12350 12515 12517
mp 12508 12512 12518
mp 12492 12507 12519
= 12498 1604
imp 12521 89
all 12522
imp 12523 89
imp 1756 12524
imp 4821 12525
= 5600 1804
imp 12527 89
all 12528
imp 12529 89
* 1804 17
+ 12531 1
= 12532 2918
imp 12533 89
all 12534
imp 12535 89
imp 123 12536
imp 12530 12537
all 12538
= 5613 127
imp 12540 89
all 12541
imp 12542 89
* 1649 17
+ 12544 1
= 12545 163
imp 12546 89
all 12547
imp 12548 89
imp 123 12549
imp 12543 12550
all 12551
all 12552
spec 172 591 1721
spec 12553 591 12554
spec 12539 6 12555
spec 12526 1 12556
mp 4817 12557 4856
mp 201 12558 1721
mp 12488 12520 12559
mp 12455 12482 12560
= 602 602
spec 12449 17 1721
mp 12562 12563 12213
intro 12564
mp 12451 12561 12565
mp 12333 12446 12566
mp 12288 12327 12567
= 602 599
= 12107 1
imp 12570 12302
spec 125 602 1721
spec 12571 599 12572
= 1 12093
refl 599
law 12575
subst 12574 599 394 1721 12576
subst 12570 394 599 12577 1721
mp 12569 12573 12578
mp 12284 12568 12579
mp 12278 12279 12580
intro 12581
imp 219 89
spec 589 1 1721
spec 588 5 12584
mp 12583 12585 1721
mp 201 12582 12586
intro 12587
dne 12588
intro 12589
intro 12590
intro 12591
gen 12592
gen 12593
gen 12594
gen 12595
gen 12596
gen 12597
mp 612 12272 12598
intro 12599
imp 2185 89
spec 225 1 1721
spec 224 5 12602
mp 219 12603 10146
imp 1072 136
spec 125 5 1721
spec 12605 1 12606
subst 2185 1 5 1721 2187
mp 119 12607 12608
mp 123 1721 12609
intro 12610
mp 12601 12604 12611
intro 12612
gen 12613
gen 12614
mp 590 12600 12615
intro 12616
+ 5 347
= 12618 142
spec 6291 347 1721
* 5 458
+ 17 12621
= 12622 1
spec 2095 347 2096
subst 12623 348 142 12058 12624
mp 12619 12620 12625
intro 12626
mp 6293 1721 12627
intro 12628
gen 12629
mp 351 12053 12630
intro 12631
dne 12632
intro 12633
gen 12634
gen 12635
gen 12636
gen 12637
mp 587 12617 12638
intro 12639
s 8339
* 12641 1
* 11348 17
s 12643
= 12642 12644
imp 12645 89
all 12646
imp 12647 89
imp 1024 12648
all 12649
imp 12650 89
all 12651
imp 219 398
imp 259 12653
all 12654
* 6 542
s 12656
* 12657 1
* 5306 17
s 12659
= 12658 12660
imp 12661 89
all 12662
imp 12663 89
imp 453 12664
all 12665
imp 12666 89
all 12667
imp 12668 89
imp 12655 12669
imp 389 12670
spec 472 17 1721
spec 12671 5 12672
mp 523 12673 1721
mp 530 12674 1721
+ 11353 127
= 5 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 11916 12681
imp 12682 89
imp 729 11039
imp 713 12684
all 12685
all 12686
imp 12687 89
imp 12683 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
s 12055
* 457 394
+ 12695 17
* 12694 12696
+ 394 12697
= 12698 492
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 490 12703
imp 12704 89
* 11375 127
s 12706
* 11374 549
+ 12708 142
* 12707 12709
+ 549 12710
= 12711 551
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
imp 548 12716
imp 12717 89
imp 558 12718
imp 541 12719
all 12720
all 12721
imp 12722 89
imp 12705 12723
imp 12724 89
s 338
* 332 142
+ 12727 5
* 12726 12728
+ 142 12729
spec 12691 12730 1721
= 25 457
imp 12732 89
all 12733
imp 12734 89
imp 136 5540
spec 190 5 1721
spec 12736 332 12737
imp 1865 136
imp 8271 12739
= 143 17
imp 12741 89
all 12742
imp 12743 89
imp 123 665
imp 12744 12745
all 12746
spec 140 5 1721
spec 12747 127 12748
spec 12740 332 12749
mp 7292 12750 1721
= 1644 1919
imp 12752 89
all 12753
imp 12754 89
imp 1928 1865
imp 12755 12756
= 2756 17
imp 12758 89
all 12759
imp 12760 89
imp 123 2797
imp 12761 12762
all 12763
spec 140 127 1721
spec 12764 1872 12765
spec 12757 332 12766
= 127 1872
spec 10369 1872 10370
= 1 1882
spec 56 127 1721
refl 1872
law 12772
subst 12770 1872 127 12771 12773
mp 12768 12769 12774
mp 1886 12767 12775
= 143 142
imp 12777 89
all 12778
imp 12779 89
= 1920 598
imp 12781 89
all 12782
imp 12783 89
imp 1865 12784
imp 1957 12785
= 246 593
imp 12787 89
all 12788
imp 12789 89
= 1958 1457
imp 12791 89
all 12792
imp 12793 89
imp 123 12794
imp 12790 12795
all 12796
spec 1973 183 1974
spec 12797 127 12798
spec 12786 127 12799
mp 1946 12800 2303
spec 107 127 1721
mp 12780 12801 12802
mp 1916 12776 12803
mp 1850 12751 12804
mp 12735 12738 12805
mp 490 1721 12806
* 1 12728
+ 12808 142
* 12809 333
+ 12810 5
= 12730 12811
spec 12700 12809 1721
s 500
* 12814 12696
+ 394 12815
* 1 12696
+ 12817 394
* 12818 458
+ 12819 17
= 12816 12820
s 11917
* 2348 542
+ 12823 5
* 12822 12824
+ 542 12825
* 1 12824
+ 12827 542
* 12828 11348
+ 12829 5
= 12826 12830
all 12831
s 11940
* 11374 17
+ 12834 5
* 12833 12835
+ 17 12836
* 1 12835
+ 12838 17
* 12839 11375
+ 12840 5
= 12837 12841
all 12842
all 12843
spec 485 332 1721
spec 12844 142 12845
spec 12832 5 12846
spec 12821 1 12847
mp 12812 12813 12848
intro 12849
mp 12702 12807 12850
intro 12851
mp 12705 1721 12852
= 11995 12710
imp 12854 89
all 12855
imp 12856 89
* 5875 1
= 12858 5
imp 12859 89
all 12860
imp 12861 89
+ 720 5
= 12863 5912
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 5911 12868
imp 12869 89
imp 12862 12870
imp 5919 12871
+ 12823 127
* 12644 12873
= 184 5921
imp 12875 89
all 12876
imp 12877 89
+ 5926 17
= 1330 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12878 12884
imp 12885 89
* 5921 1
= 12887 5
imp 12888 89
all 12889
imp 12890 89
+ 1330 5
= 12892 12879
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12878 12897
imp 12898 89
imp 12891 12899
imp 12886 12900
all 12901
= 184 11156
imp 12903 89
all 12904
imp 12905 89
+ 11161 17
= 2572 12907
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 12906 12912
imp 12913 89
* 11156 1
= 12915 5
imp 12916 89
all 12917
imp 12918 89
+ 2572 5
= 12920 12907
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 12906 12925
imp 12926 89
imp 12919 12927
imp 12914 12928
all 12929
all 12930
= 3015 492
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 490 12936
imp 12937 89
+ 3015 5
= 12939 492
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 490 12944
imp 12945 89
imp 504 12946
imp 12938 12947
all 12948
all 12949
all 12950
spec 518 542 1721
spec 12951 394 12952
spec 12931 5 12953
spec 12902 1 12954
spec 12872 12874 12955
mp 558 12956 1721
= 11995 12707
imp 12958 89
all 12959
imp 12960 89
* 1380 549
s 12962
* 12963 142
s 12964
= 12858 12965
imp 12966 89
all 12967
imp 12968 89
* 12965 5
= 12858 12970
imp 12971 89
all 12972
imp 12973 89
imp 12969 12974
= 12887 17
imp 12976 89
all 12977
imp 12978 89
= 12887 69
imp 12980 89
all 12981
imp 12982 89
imp 12979 12983
all 12984
spec 279 12641 1721
spec 12985 12644 12986
spec 12975 12873 12987
* 6 549
s 12989
* 12990 1
= 12991 12965
imp 12992 89
all 12993
imp 12994 89
imp 7832 12995
spec 12996 5 1721
mp 541 12997 1721
mp 12961 12988 12998
mp 12857 12957 12999
intro 13000
intro 13001
gen 13002
gen 13003
mp 12722 12853 13004
intro 13005
mp 12725 12731 13006
intro 13007
mp 12693 1721 13008
intro 13009
gen 13010
mp 12652 12675 13011
intro 13012
dne 13013
intro 13014
intro 13015
intro 13016
gen 13017
gen 13018
gen 13019
gen 13020
mp 582 12640 13021
intro 13022
mp 490 1721 1721
intro 13024
intro 13025
mp 498 1721 13026
intro 13027
dne 13028
mp 490 1721 13029
mp 496 1721 1721
intro 13031
intro 13032
mp 498 1721 13033
intro 13034
dne 13035
+ 542 17
= 13037 12676
imp 13038 89
all 13039
imp 13040 89
= 11917 17
imp 13042 89
all 13043
+ 11380 142
= 3084 13045
imp 13046 89
all 13047
imp 13048 89
* 8 11348
+ 13050 127
= 13037 13051
spec 13047 8 1721
* 18 11375
+ 13054 142
= 2028 13055
* 5 11348
+ 13057 127
= 1 549
refl 542
law 13060
subst 13059 542 13058 1721 13061
* 17 11375
+ 13063 142
+ 13064 1
= 13065 13055
* 11375 5
= 1 13067
refl 11917
law 13069
subst 13068 11917 17 1721 13070
subst 849 17 11917 13071 4136
+ 13064 13067
= 13073 1
* 1 6843
* 5 6843
* 5 394
+ 13077 127
+ 13076 13078
+ 5 13079
+ 3774 13080
+ 13075 13081
+ 1 13082
= 1 13055
= 13055 1
+ 13076 13077
+ 5 13086
+ 3774 13087
+ 13075 13088
+ 1 13089
+ 13090 127
* 5 6903
* 17 6903
+ 13093 9037
+ 17 13094
+ 9173 13095
+ 13092 13096
+ 5 13097
+ 13098 142
= 13099 1
+ 13089 127
+ 1 13101
+ 13097 142
+ 5 13103
= 13104 8
= 13103 1
+ 13088 127
+ 13075 13107
+ 13096 142
+ 13092 13109
+ 13092 1
= 13110 13111
= 13109 1
+ 13087 127
+ 3774 13114
+ 13095 142
+ 9173 13116
+ 9173 1
= 13117 13118
= 13116 1
+ 13086 127
+ 5 13121
+ 13094 142
+ 17 13123
= 13124 25
+ 13094 1
+ 9037 1
+ 13093 13127
= 13126 13128
* 542 549
* 127 13130
+ 13131 5
+ 13132 1
+ 13131 8
= 13133 13134
all 13135
spec 23 13076 1721
spec 13136 13077 13137
spec 13129 127 13138
refl 13122
law 13140
subst 13125 13121 13079 13139 13141
+ 13095 1
+ 17 13126
= 13143 13144
spec 3684 13086 3685
spec 13145 127 13146
subst 13120 13122 13080 13142 13147
refl 13115
law 13149
subst 13119 13114 13080 13148 13150
+ 13096 1
+ 9173 13143
= 13152 13153
+ 9175 5
+ 13155 1
+ 9175 8
= 13156 13157
all 13158
spec 23 3774 1721
spec 13159 13087 13160
spec 13154 127 13161
subst 13113 13115 13081 13151 13162
refl 13108
law 13164
subst 13112 13107 13081 13163 13165
+ 13097 1
+ 13092 13152
= 13167 13168
* 17 13130
+ 13170 5
+ 13171 1
+ 13170 8
= 13172 13173
all 13174
spec 23 13075 1721
spec 13175 13088 13176
spec 13169 127 13177
subst 13106 13108 13082 13166 13178
refl 13102
law 13180
subst 13105 13101 13082 13179 13181
+ 13098 1
+ 5 13167
= 13183 13184
spec 23 1 1721
spec 22 13089 13186
spec 13185 127 13187
subst 13100 13102 13083 13182 13188
= 13055 3673
= 13054 1
+ 6843 394
+ 51 13192
* 13 13193
+ 6903 542
+ 51 13195
* 9863 13196
= 13197 1
+ 13075 3774
+ 1 13199
+ 13200 13087
+ 13092 9173
+ 5 13202
+ 13203 13095
= 13204 1
+ 13199 13087
+ 1 13206
+ 13202 13095
+ 5 13208
= 13209 8
+ 13202 1
+ 13092 13118
= 13211 13212
spec 13175 3774 13176
spec 13213 13087 13214
refl 13207
law 13216
subst 13210 13206 13089 13215 13217
+ 13203 1
+ 5 13211
= 13219 13220
spec 22 13199 13186
spec 13221 13087 13222
subst 13205 13207 13090 13218 13223
* 1 13193
* 5 13193
+ 13225 13226
* 5 13196
* 17 13196
+ 13228 13229
= 13230 1
+ 13200 13226
+ 13203 13229
= 13233 13219
= 13229 1
* 5 13192
+ 3887 13236
* 17 13195
+ 6603 13238
= 13239 1
+ 5 13236
+ 17 13238
= 13242 25
+ 6903 1
* 17 13244
+ 13093 70
= 13245 13246
* 127 8
+ 163 268
= 13248 13249
all 13250
spec 74 5 1721
spec 13251 6843 13252
spec 13247 394 13253
refl 13241
law 13255
subst 13243 13236 13086 13254 13256
+ 1 13238
= 13239 13258
spec 53 5 1721
refl 13237
law 13261
subst 13259 3887 5 13260 13262
subst 13240 13241 13087 13257 13263
* 17 246
+ 6603 70
= 13265 13266
spec 13251 51 13252
spec 13267 13192 13268
subst 13235 13237 13087 13264 13269
refl 13232
law 13271
subst 13234 13226 13087 13270 13272
+ 1 13229
= 13230 13274
= 13228 1
* 1 13192
+ 52 13277
* 5 13195
+ 3887 13279
= 13280 1
+ 1 13277
+ 5 13279
= 13283 8
* 5 13244
+ 13092 59
= 13285 13286
spec 73 6843 3897
spec 13287 394 13288
refl 13282
law 13290
subst 13284 13277 13199 13289 13291
+ 1 13279
= 13280 13293
refl 13278
law 13295
subst 13294 52 1 3905 13296
subst 13281 13282 13200 13292 13297
spec 3912 13192 3913
subst 13276 13278 13200 13298 13299
refl 13227
law 13301
subst 13275 13225 13200 13300 13302
subst 13231 13232 13201 13273 13303
* 9863 1
+ 59 70
= 13305 13306
spec 79 5 6502
spec 13307 13193 13308
subst 13198 13227 13201 13304 13309
subst 13198 13201 13090 13224 13310
* 13 11348
* 9863 11375
= 13313 13305
= 11375 1
+ 13192 51
+ 13195 51
= 13317 1
+ 51 394
+ 6843 13319
+ 6903 246
+ 51 13244
= 13321 13322
+ 13130 8
+ 13130 1
+ 5 13325
= 13324 13326
all 13327
spec 34 6843 1721
spec 13328 51 13329
spec 13323 394 13330
+ 6843 3833
+ 542 51
+ 6903 13333
= 13334 13244
spec 9525 51 9526
refl 13332
law 13337
subst 13335 3833 13319 13336 13338
+ 13195 1
+ 6903 2756
= 13340 13341
+ 13130 5
+ 13343 1
= 13344 13324
all 13345
spec 23 6843 1721
spec 13346 394 13347
spec 13342 51 13348
subst 13318 13332 13320 13339 13349
subst 13318 13320 13193 13331 13350
s 13192
= 1 13317
+ 13192 0
s 13354
+ 13195 0
s 13356
= 13357 208
add0 13192
law 13359
refl 13355
law 13361
subst 13358 13354 13192 13360 13362
addS 13192 0
law 13364
subst 13318 13355 13352 13363 13365
refl 13316
law 13367
subst 13353 13316 13352 13366 13368
= 11375 208
= 11374 1
* 3822 394
* 13319 542
= 13373 1
+ 394 6843
spec 9525 6843 9526
+ 1919 6843
* 51 542
+ 13378 6903
+ 1 6903
= 13379 13380
spec 56 394 1721
refl 13377
law 13383
subst 13381 1919 394 13382 13384
* 13319 1
+ 55 929
= 13386 13387
spec 2085 142 2086
spec 13388 394 13389
subst 13374 13377 13375 13385 13390
subst 13374 13375 13192 13376 13391
= 11374 9061
= 593 1
= 1 3833
= 3833 1
+ 142 0
s 13397
= 3385 208
add0 142
law 13400
refl 13398
law 13402
subst 13399 13397 142 13401 13403
addS 142 0
law 13405
subst 13396 13398 591 13404 13406
refl 3670
law 13408
subst 13395 3670 591 13407 13409
subst 13394 3670 3822 3839 13410
refl 2348
law 13412
subst 13393 591 3822 13411 13413
subst 13371 13372 13192 13392 13414
refl 11348
law 13416
subst 13370 2348 13192 13415 13417
subst 13315 13352 13316 13369 13418
subst 13315 13316 13193 13351 13419
refl 13312
law 13421
subst 13314 11348 13193 13420 13422
= 13054 11380
refl 13050
law 13425
subst 13424 8 13 9879 13426
subst 13191 13312 13194 13423 13427
subst 13191 13194 13090 13311 13428
refl 13051
law 13430
subst 13190 13050 13090 13429 13431
subst 13085 13091 13083 13189 13432
subst 13084 13051 13083 13433 13431
+ 13080 13200
+ 9037 142
+ 13093 13436
+ 17 13437
+ 13438 13203
= 13439 1
+ 3774 13079
+ 13075 13441
+ 1 13442
+ 5 13443
+ 9173 13437
+ 13092 13445
+ 5 13446
+ 17 13447
= 13448 1
+ 5 13442
+ 1 13450
+ 17 13446
+ 5 13452
= 13453 8
= 13452 1
+ 5 13441
+ 13075 13456
+ 17 13445
+ 13092 13458
= 13459 13111
+ 17 13118
+ 9173 25
= 13461 13462
spec 3665 3774 3666
spec 13463 13079 13464
refl 13457
law 13466
subst 13460 13456 13081 13465 13467
+ 17 13111
+ 13092 25
= 13469 13470
spec 3665 13075 3666
spec 13471 13441 13472
subst 13455 13457 13082 13468 13473
refl 13451
law 13475
subst 13454 13450 13082 13474 13476
spec 3665 1 3666
spec 32 13442 13478
subst 13449 13451 13083 13477 13479
+ 13079 13200
+ 5 13481
+ 13437 13203
+ 17 13483
= 13484 25
= 13483 1
+ 3774 13078
+ 13075 13487
+ 1 13488
+ 13076 13489
+ 9173 13436
+ 13092 13491
+ 5 13492
+ 13093 13493
= 13494 1
+ 13076 13488
+ 1 13496
+ 13093 13492
+ 5 13498
= 13499 8
= 13498 1
+ 13076 13487
+ 13075 13502
+ 13093 13491
+ 13092 13504
= 13505 13111
+ 13093 13118
+ 13093 1
+ 9173 13508
= 13507 13509
+ 13131 1
+ 5 13511
= 13134 13512
all 13513
spec 34 13076 1721
spec 13514 3774 13515
spec 13510 13078 13516
refl 13503
law 13518
subst 13506 13502 13441 13517 13519
+ 13093 13111
+ 13092 13508
= 13521 13522
spec 13514 13075 13515
spec 13523 13487 13524
subst 13501 13503 13442 13520 13525
refl 13497
law 13527
subst 13500 13496 13442 13526 13528
+ 13093 8
+ 5 13508
= 13530 13531
spec 13514 1 13515
spec 13532 13488 13533
subst 13495 13497 13443 13529 13534
+ 13078 13200
+ 13076 13536
+ 13436 13203
+ 13093 13538
= 13539 13508
= 13538 1
+ 3774 127
+ 13075 13542
+ 1 13543
+ 13077 13544
+ 9173 142
+ 13092 13546
+ 5 13547
+ 9037 13548
= 13549 1
+ 13077 13543
+ 1 13551
+ 9037 13547
+ 5 13553
= 13554 8
= 13553 1
+ 13077 13542
+ 13075 13557
+ 9037 13546
+ 13092 13559
= 13560 13111
+ 9037 13118
+ 9173 13127
= 13562 13563
+ 9104 8
+ 9104 1
+ 5 13566
= 13565 13567
all 13568
spec 34 13077 1721
spec 13569 3774 13570
spec 13564 127 13571
refl 13558
law 13573
subst 13561 13557 13487 13572 13574
+ 9037 13111
+ 13092 13127
= 13576 13577
spec 13569 13075 13570
spec 13578 13542 13579
subst 13556 13558 13488 13575 13580
refl 13552
law 13582
subst 13555 13551 13488 13581 13583
+ 9037 8
+ 5 13127
= 13585 13586
spec 13569 1 13570
spec 13587 13543 13588
subst 13550 13552 13489 13584 13589
+ 127 13200
+ 13077 13591
+ 142 13203
+ 9037 13593
= 13594 13127
= 13593 1
+ 127 13199
+ 1 13597
+ 142 13202
+ 5 13599
= 13600 8
= 13599 1
+ 127 3774
+ 13075 13603
+ 142 9173
+ 13092 13605
= 13606 13111
spec 3674 3774 3675
refl 13604
law 13609
subst 13607 13603 13542 13608 13610
+ 142 13111
+ 13092 143
= 13612 13613
spec 3730 13075 3731
spec 13614 3774 13615
subst 13602 13604 13543 13611 13616
refl 13598
law 13618
subst 13601 13597 13543 13617 13619
spec 3730 1 3731
spec 3828 13199 13621
subst 13596 13598 13544 13620 13622
refl 13592
law 13624
subst 13595 13591 13544 13623 13625
+ 13436 1
+ 9037 143
= 13627 13628
+ 9104 5
+ 13630 1
= 13631 13565
all 13632
spec 23 13077 1721
spec 13633 127 13634
spec 13629 13200 13635
subst 13541 13592 13545 13626 13636
subst 13541 13545 13489 13590 13637
refl 13537
law 13639
subst 13540 13536 13489 13638 13640
+ 13437 1
+ 13093 13627
= 13642 13643
spec 13136 13078 13137
spec 13644 13200 13645
subst 13486 13537 13490 13641 13646
subst 13486 13490 13443 13535 13647
refl 13482
law 13649
subst 13485 13481 13443 13648 13650
+ 13438 1
+ 17 13642
= 13652 13653
spec 3684 13079 3685
spec 13654 13200 13655
subst 13440 13482 13444 13651 13656
subst 13440 13444 13083 13480 13657
+ 13080 11917
+ 13438 13067
= 13660 13652
= 13067 1
* 13193 1
* 13196 5
= 13664 1
* 13192 1
+ 55 13666
* 13195 5
+ 1270 13668
= 13669 1
+ 1 13666
+ 5 13668
= 13672 8
= 13668 1
+ 7125 929
* 6903 5
+ 13676 6916
= 13677 1
+ 13075 929
+ 13092 6916
= 13680 13111
= 2892 9061
spec 66 394 1721
spec 13682 1 13683
refl 13679
law 13685
subst 13681 929 3774 13684 13686
= 13677 10515
= 13676 1
* 142 3774
* 394 9173
= 13691 1
* 3747 394
* 13077 1
* 5 929
= 13694 13695
spec 85 142 7195
spec 13696 394 13697
* 962 394
* 927 542
= 13700 9061
refl 13699
law 13702
subst 13701 962 3747 3777 13703
= 1 13700
spec 10764 1 10765
spec 7110 394 13706
subst 13705 13699 13690 13707 13703
subst 13692 13699 13693 13704 13708
subst 13692 13693 13075 13698 13709
* 394 6916
= 13711 929
refl 7126
law 13713
subst 13712 929 3774 13684 13714
* 6903 1
* 394 2892
= 13716 13717
spec 10764 394 10765
spec 13718 1 13719
subst 13689 7126 13690 13715 13720
subst 13689 13690 13075 13710 13721
refl 13675
law 13723
subst 13688 7125 13075 13722 13724
subst 13678 13679 13199 13687 13725
* 13195 1
+ 13716 2892
= 13727 13728
* 13343 1
* 13130 1
+ 13731 59
= 13730 13732
all 13733
spec 80 6843 1721
spec 13734 394 13735
spec 13729 1 13736
subst 13674 13675 13199 13726 13737
refl 13671
law 13739
subst 13673 13666 13199 13738 13740
+ 1 13668
= 13669 13742
refl 13667
law 13744
subst 13743 55 1 3807 13745
subst 13670 13671 13200 13741 13746
* 13196 1
+ 55 13727
= 13748 13749
spec 2085 13192 2086
spec 13750 1 13751
subst 13665 13667 13200 13747 13752
= 13067 64
subst 13754 11348 13193 13420 13070
subst 13662 13663 13200 13753 13755
refl 13659
law 13757
subst 13661 11917 13200 13756 13758
+ 1 13067
= 13073 13760
= 13064 1
= 13064 3673
= 13063 1
= 13063 70
refl 13057
law 13766
subst 13765 11348 13193 13420 13767
subst 13764 13226 13087 13270 13768
refl 13058
law 13770
subst 13763 13057 13087 13769 13771
subst 13762 13114 13080 13148 13772
+ 13058 11917
refl 13774
law 13775
subst 13761 13058 13080 13773 13776
subst 13074 13659 13435 13759 13777
subst 13074 13435 13083 13658 13778
subst 13074 13083 13051 13434 13779
subst 13066 11917 17 13072 13780
subst 13056 13058 542 13062 13781
mp 13052 13053 13782
intro 13783
mp 13049 1721 13784
intro 13785
gen 13786
mp 13044 1721 13787
intro 13788
dne 13789
mp 13041 1721 13790
intro 13791
gen 13792
mp 495 13036 13793
intro 13794
dne 13795
mp 509 13030 13796
intro 13797
intro 13798
intro 13799
gen 13800
gen 13801
gen 13802
gen 13803
gen 13804
mp 519 13023 13805
intro 13806
* 696 1057
+ 127 13808
= 13809 1
* 1 2369
* 127 127
* 17 13812
* 1 13813
+ 17 1197
+ 5 13815
+ 13814 13816
+ 7178 13817
+ 13811 13818
+ 64 13819
* 5 1057
+ 13821 127
* 13822 591
+ 13823 17
= 1 13824
= 13824 1
+ 13814 13815
+ 7178 13827
+ 13811 13828
+ 64 13829
+ 13830 5
* 5 1192
* 142 142
* 127 13833
* 5 13834
+ 127 2014
+ 13835 13836
+ 7078 13837
+ 13832 13838
+ 1999 13839
+ 13840 17
= 13841 1
+ 13829 5
+ 64 13843
+ 13839 17
+ 1999 13845
+ 1999 1
= 13846 13847
= 13845 1
+ 13828 5
+ 13811 13850
+ 13838 17
+ 13832 13852
+ 13832 1
= 13853 13854
= 13852 1
+ 13827 5
+ 7178 13857
+ 13837 17
+ 7078 13859
+ 7078 1
= 13860 13861
= 13859 1
+ 13815 5
+ 13814 13864
+ 13836 17
+ 13835 13866
+ 13835 1
= 13867 13868
= 13866 1
+ 5 1197
+ 17 13871
+ 127 25
+ 17 128
= 13873 13874
spec 3829 5 3830
spec 13875 1197 13876
+ 1197 5
+ 17 13878
+ 2014 17
+ 127 13880
= 13881 128
+ 1 2014
= 2016 13883
spec 15 1197 1721
spec 13884 5 13885
refl 13879
law 13887
subst 13882 13878 13871 13886 13888
+ 13836 1
+ 127 2016
= 13890 13891
spec 3848 1197 3849
spec 13892 5 13893
subst 13870 13879 13872 13889 13894
subst 13870 13872 13816 13877 13895
refl 13865
law 13897
subst 13869 13864 13816 13896 13898
+ 13837 1
+ 13835 13890
= 13900 13901
* 394 394
* 142 13903
* 17 13904
+ 13905 5
+ 13906 1
+ 13905 8
= 13907 13908
all 13909
spec 23 13814 1721
spec 13910 13815 13911
spec 13902 5 13912
subst 13863 13865 13817 13899 13913
refl 13858
law 13915
subst 13862 13857 13817 13914 13916
+ 13838 1
+ 7078 13900
= 13918 13919
* 17 6843
+ 13921 5
+ 13922 1
+ 13921 8
= 13923 13924
all 13925
spec 23 7178 1721
spec 13926 13827 13927
spec 13920 5 13928
subst 13856 13858 13818 13917 13929
refl 13851
law 13931
subst 13855 13850 13818 13930 13932
+ 13839 1
+ 13832 13918
= 13934 13935
* 17 6429
+ 13937 5
+ 13938 1
+ 13937 8
= 13939 13940
all 13941
spec 23 13811 1721
spec 13942 13828 13943
spec 13936 5 13944
subst 13849 13851 13819 13933 13945
refl 13844
law 13947
subst 13848 13843 13819 13946 13948
+ 13840 1
+ 1999 13934
= 13950 13951
+ 13878 1
+ 1197 8
= 13953 13954
all 13955
spec 23 64 1721
spec 13956 13829 13957
spec 13952 5 13958
subst 13842 13844 13820 13949 13959
= 13824 42
= 13823 1
+ 7178 17
+ 64 13963
* 13964 2713
+ 7078 127
+ 1999 13966
* 13967 3822
= 13968 1
+ 64 13811
+ 13970 13828
+ 1999 13832
+ 13972 1
+ 1999 13854
= 13973 13974
spec 13956 13811 13957
spec 13975 13828 13976
* 64 2713
* 13963 2713
+ 13978 13979
* 1999 3822
* 13966 3822
+ 13981 13982
= 13983 1
+ 13970 13979
+ 13972 13982
= 13986 13973
= 13982 1
+ 7178 13814
+ 13989 13815
+ 7078 13835
+ 13991 1
+ 7078 13868
= 13992 13993
spec 13926 13814 13927
spec 13994 13815 13995
* 7178 2713
* 17 2713
+ 13997 13998
* 7078 3822
* 127 3822
+ 14000 14001
= 14002 1
+ 13989 13998
+ 13991 14001
= 14005 13992
= 14001 1
+ 6603 1197
* 127 51
+ 14009 2014
= 14010 13883
refl 14008
law 14012
subst 14011 6603 17 6604 14013
* 127 246
+ 14009 268
= 14015 14016
* 142 8
+ 960 962
= 14018 14019
all 14020
spec 74 17 1721
spec 14021 51 14022
spec 14017 127 14023
subst 14007 14008 13815 14014 14024
refl 14004
law 14026
subst 14006 13998 13815 14025 14027
+ 1 14001
= 14002 14029
= 14000 1
* 7178 51
* 7178 127
+ 14032 14033
* 7078 51
* 7078 142
+ 14035 14036
= 14037 1
+ 7178 14033
+ 7078 14036
= 14040 13861
= 14036 1
* 1197 127
* 1 14043
* 2014 142
* 5 14045
= 14046 59
spec 7247 127 7248
refl 14044
law 14049
subst 14047 14043 13813 14048 14050
* 7078 1
* 5 7245
= 14052 14053
spec 85 1197 7195
spec 14054 127 14055
subst 14042 14044 13814 14051 14056
refl 14039
law 14058
subst 14041 14033 13814 14057 14059
+ 1 14036
= 14037 14061
spec 53 7178 1721
refl 14034
law 14064
subst 14062 14032 7178 14063 14065
subst 14038 14039 13989 14060 14066
* 7078 246
+ 14035 14052
= 14068 14069
* 13921 8
* 13921 5
* 13921 1
+ 14072 14073
= 14071 14074
all 14075
spec 74 7178 1721
spec 14076 51 14077
spec 14070 127 14078
subst 14031 14034 13989 14067 14079
refl 13999
law 14081
subst 14030 13997 13989 14080 14082
subst 14003 14004 13990 14028 14083
* 13966 1
+ 14052 268
= 14085 14086
* 13922 1
+ 14073 59
= 14088 14089
all 14090
spec 80 7178 1721
spec 14091 17 14092
spec 14087 2713 14093
subst 13988 13999 13990 14084 14094
subst 13988 13990 13828 13996 14095
refl 13985
law 14097
subst 13987 13979 13828 14096 14098
+ 1 13982
= 13983 14100
= 13981 1
* 64 51
* 64 127
+ 14103 14104
* 1999 51
* 1999 142
+ 14106 14107
= 14108 1
+ 64 14104
+ 1999 14107
= 14111 13847
* 1999 1
* 5 70
= 14113 14114
spec 85 5 7195
spec 14115 127 14116
refl 14110
law 14118
subst 14112 14104 13811 14117 14119
+ 1 14107
= 14108 14121
spec 53 64 1721
refl 14105
law 14124
subst 14122 14103 64 14123 14125
subst 14109 14110 13970 14120 14126
* 1999 246
+ 14106 14113
= 14128 14129
* 1197 8
* 1197 5
+ 14132 7217
= 14131 14133
all 14134
spec 74 64 1721
spec 14135 51 14136
spec 14130 127 14137
subst 14102 14105 13970 14127 14138
refl 13980
law 14140
subst 14101 13978 13970 14139 14141
subst 13984 13985 13971 14099 14142
* 13967 1
+ 14113 14085
= 14144 14145
* 13878 1
+ 7217 59
= 14147 14148
all 14149
spec 80 64 1721
spec 14150 13963 14151
spec 14146 2713 14152
subst 13969 13980 13971 14143 14153
subst 13969 13971 13830 13977 14154
* 13964 313
* 13967 591
= 14157 14144
= 591 1
= 1 3670
= 3670 1
= 13398 208
refl 2664
law 14163
subst 14162 2663 127 7778 14164
addS 127 0
law 14166
subst 14161 2664 313 14165 14167
refl 2025
law 14169
subst 14160 2025 313 14168 14170
subst 14159 2025 2713 3676 14171
refl 14156
law 14173
subst 14158 313 2713 14172 14174
* 1 591
= 13823 14176
= 13822 1
+ 64 7178
+ 14179 17
+ 1999 7078
+ 14181 1
+ 1999 13861
= 14182 14183
spec 13956 7178 13957
spec 14184 17 14185
= 13822 2028
= 13821 1
* 1 13871
* 5 25
+ 1999 59
= 14190 14191
spec 73 5 3897
spec 14192 1197 14193
= 13821 59
= 1057 1
= 1057 42
refl 475
law 14198
subst 14197 378 1197 7187 14199
subst 14196 13878 13871 13886 14200
refl 478
law 14202
subst 14195 475 13871 14201 14203
subst 14188 14189 14179 14194 14204
refl 479
law 14206
subst 14187 478 14179 14205 14207
subst 14178 14180 13964 14186 14208
refl 480
law 14210
subst 14177 479 13964 14209 14211
subst 13962 14156 13965 14175 14212
subst 13962 13965 13830 14155 14213
refl 481
law 14215
subst 13961 480 13830 14214 14216
subst 13826 13831 13820 13960 14217
subst 13825 481 13820 14218 14216
+ 13814 13871
+ 7178 14220
+ 13811 14221
+ 64 14222
+ 17 14223
+ 17 2014
+ 13835 14225
+ 7078 14226
+ 13832 14227
+ 1999 14228
+ 127 14229
= 14230 1
+ 17 14222
+ 64 14232
+ 127 14228
+ 1999 14234
= 14235 13847
= 14234 1
+ 17 14221
+ 13811 14238
+ 127 14227
+ 13832 14240
= 14241 13854
= 14240 1
+ 17 14220
+ 7178 14244
+ 127 14226
+ 7078 14246
= 14247 13861
= 14246 1
+ 13814 13872
+ 127 14225
+ 13835 14251
= 14252 13868
refl 14250
law 14254
subst 14253 13872 13816 13877 14255
+ 127 13868
+ 13835 128
= 14257 14258
spec 3829 13814 3830
spec 14259 13871 14260
subst 14249 14250 13817 14256 14261
refl 14245
law 14263
subst 14248 14244 13817 14262 14264
+ 127 13861
+ 7078 128
= 14266 14267
spec 3829 7178 3830
spec 14268 14220 14269
subst 14243 14245 13818 14265 14270
refl 14239
law 14272
subst 14242 14238 13818 14271 14273
+ 127 13854
+ 13832 128
= 14275 14276
spec 3829 13811 3830
spec 14277 14221 14278
subst 14237 14239 13819 14274 14279
refl 14233
law 14281
subst 14236 14232 13819 14280 14282
+ 127 13847
+ 1999 128
= 14284 14285
spec 3829 64 3830
spec 14286 14222 14287
subst 14231 14233 13820 14283 14288
= 13809 128
= 13808 1
+ 1 2091
+ 51 14292
* 14293 13871
+ 5 6801
+ 51 14295
* 14296 14225
= 14297 1
+ 13811 13989
+ 64 14299
+ 13871 14300
+ 13832 13991
+ 1999 14302
+ 14225 14303
= 14304 1
+ 13814 1197
+ 7178 14306
+ 13811 14307
+ 64 14308
+ 5 14309
+ 13835 2014
+ 7078 14311
+ 13832 14312
+ 1999 14313
+ 17 14314
= 14315 1
+ 5 14308
+ 64 14317
+ 17 14313
+ 1999 14319
= 14320 13847
= 14319 1
+ 5 14307
+ 13811 14323
+ 17 14312
+ 13832 14325
= 14326 13854
= 14325 1
+ 5 14306
+ 7178 14329
+ 17 14311
+ 7078 14331
= 14332 13861
+ 17 13868
+ 13835 25
= 14334 14335
spec 3665 13814 3666
spec 14336 1197 14337
refl 14330
law 14339
subst 14333 14329 14220 14338 14340
+ 17 13861
+ 7078 25
= 14342 14343
spec 3665 7178 3666
spec 14344 14306 14345
subst 14328 14330 14221 14341 14346
refl 14324
law 14348
subst 14327 14323 14221 14347 14349
+ 17 13854
+ 13832 25
= 14351 14352
spec 3665 13811 3666
spec 14353 14307 14354
subst 14322 14324 14222 14350 14355
refl 14318
law 14357
subst 14321 14317 14222 14356 14358
+ 17 13847
+ 1999 25
= 14360 14361
spec 3665 64 3666
spec 14362 14308 14363
subst 14316 14318 14223 14359 14364
+ 1197 14300
+ 5 14366
+ 2014 14303
+ 17 14368
= 14369 25
= 14368 1
+ 1197 14299
+ 64 14372
+ 2014 14302
+ 1999 14374
= 14375 13847
= 14374 1
+ 1197 13989
+ 13811 14378
+ 2014 13991
+ 13832 14380
= 14381 13854
= 14380 1
+ 1197 13814
+ 7178 14384
+ 2014 13835
+ 7078 14386
= 14387 13861
spec 13884 13814 13885
refl 14385
law 14390
subst 14388 14384 14306 14389 14391
+ 2014 13861
+ 7078 2016
= 14393 14394
+ 6843 8
+ 6843 1
+ 5 14397
= 14396 14398
all 14399
spec 34 1197 1721
spec 14400 7178 14401
spec 14395 13814 14402
subst 14383 14385 14307 14392 14403
refl 14379
law 14405
subst 14382 14378 14307 14404 14406
+ 2014 13854
+ 13832 2016
= 14408 14409
spec 14400 13811 14401
spec 14410 13989 14411
subst 14377 14379 14308 14407 14412
refl 14373
law 14414
subst 14376 14372 14308 14413 14415
+ 2014 13847
+ 1999 2016
= 14417 14418
spec 14400 64 14401
spec 14419 14299 14420
subst 14371 14373 14309 14416 14421
refl 14367
law 14423
subst 14370 14366 14309 14422 14424
+ 14225 1
+ 17 2016
= 14426 14427
spec 3684 1197 3685
spec 14428 14300 14429
subst 14305 14367 14310 14425 14430
subst 14305 14310 14223 14365 14431
* 51 13871
* 14292 13871
+ 14433 14434
* 51 14225
* 14295 14225
+ 14436 14437
= 14438 1
+ 13871 14434
+ 14225 14437
= 14441 14426
= 14437 1
+ 13811 13814
+ 14179 14444
+ 13832 13835
+ 14181 14446
= 14447 1
+ 7178 14444
+ 64 14449
+ 7078 14446
+ 1999 14451
= 14452 13847
+ 7078 13854
+ 13832 13861
= 14454 14455
+ 13921 1
+ 5 14457
= 13924 14458
all 14459
spec 34 7178 1721
spec 14460 13811 14461
spec 14456 13814 14462
refl 14450
law 14464
subst 14453 14449 14299 14463 14465
spec 14184 14444 14185
subst 14448 14450 14300 14466 14467
* 2091 13871
+ 14189 14469
* 5 14225
* 6801 14225
+ 14471 14472
= 14473 1
+ 14179 14469
+ 14181 14472
= 14476 14182
= 14472 1
* 2091 5
* 2091 1197
+ 14479 14480
* 6801 17
* 6801 2014
+ 14482 14483
= 14484 1
+ 13811 14480
+ 13832 14483
= 14487 13854
= 14483 1
* 127 1197
* 1 14490
* 142 2014
* 5 14492
= 14493 59
= 14492 1
* 378 127
* 1056 142
= 14497 3747
refl 14496
law 14499
subst 14498 378 1197 7187 14500
= 1 14497
* 142 268
= 7165 14503
spec 7111 17 7112
spec 14504 127 14505
subst 14502 14496 14490 14506 14500
subst 14495 14496 14043 14501 14507
subst 14495 14043 13813 14048 14508
refl 14491
law 14510
subst 14494 14490 13813 14509 14511
spec 7194 1197 7196
subst 14489 14491 13814 14512 14513
refl 14486
law 14515
subst 14488 14480 13814 14514 14516
+ 1 14483
= 14484 14518
= 14482 1
* 1 163
* 5 161
= 14522 59
refl 14521
law 14524
subst 14523 163 2369 7101 14525
spec 7194 5 7196
subst 14520 14521 13811 14526 14527
refl 14481
law 14529
subst 14519 14479 13811 14528 14530
subst 14485 14486 14444 14517 14531
* 6801 25
+ 14482 7192
= 14533 14534
* 1187 8
* 1187 5
* 1187 1
+ 14537 14538
= 14536 14539
all 14540
spec 74 2091 1721
spec 14541 5 14542
spec 14535 1197 14543
subst 14478 14481 14444 14532 14544
refl 14475
law 14546
subst 14477 14469 14444 14545 14547
+ 1 14472
= 14473 14549
refl 14470
law 14551
subst 14550 14189 14179 14194 14552
subst 14474 14475 14445 14548 14553
* 14295 1
+ 59 7192
= 14555 14556
spec 79 2091 6502
spec 14557 13871 14558
subst 14443 14470 14445 14554 14559
subst 14443 14445 14300 14468 14560
refl 14440
law 14562
subst 14442 14434 14300 14561 14563
+ 1 14437
= 14438 14565
= 14436 1
* 51 1197
+ 1270 14568
* 51 2014
+ 1894 14570
= 14571 1
+ 5 14568
+ 17 14570
= 14574 25
spec 56 1197 1721
refl 14573
law 14577
subst 14575 14568 1197 14576 14578
+ 1 14570
= 14571 14580
spec 56 5 1721
refl 14569
law 14583
subst 14581 1270 5 14582 14584
subst 14572 14573 13871 14579 14585
* 51 25
+ 1894 55
= 14587 14588
* 51 8
+ 1270 55
= 14590 14591
all 14592
spec 74 51 1721
spec 14593 5 14594
spec 14589 1197 14595
subst 14567 14569 13871 14586 14596
refl 14435
law 14598
subst 14566 14433 13871 14597 14599
subst 14439 14440 14301 14564 14600
* 14296 1
+ 55 14555
= 14602 14603
spec 2085 14292 2086
spec 14604 13871 14605
subst 14298 14435 14301 14601 14606
subst 14298 14301 14223 14432 14607
* 14293 475
* 14296 1057
= 14610 14602
refl 14609
law 14612
subst 14611 475 13871 14201 14613
* 1 1057
= 13808 14615
= 696 1
+ 14292 51
+ 14295 51
= 14619 1
+ 51 2091
+ 1 14621
spec 2742 2091 2744
+ 1 6517
+ 6801 51
+ 5 14625
= 14626 8
+ 6801 1
+ 1 6801
= 14628 14629
spec 15 2091 1721
spec 14630 51 14631
refl 14624
law 14633
subst 14627 6517 14621 14632 14634
+ 14295 1
+ 5 14628
= 14636 14637
spec 22 2091 13186
spec 14638 51 14639
subst 14620 14624 14622 14635 14640
subst 14620 14622 14293 14623 14641
s 14292
= 1 14619
+ 14292 0
s 14645
+ 14295 0
s 14647
= 14648 208
add0 14292
law 14650
refl 14646
law 14652
subst 14649 14645 14292 14651 14653
addS 14292 0
law 14655
subst 14620 14646 14643 14654 14656
refl 14618
law 14658
subst 14644 14618 14643 14657 14659
= 696 208
= 598 1
* 2713 1
* 3822 5
= 14664 1
+ 55 268
+ 1270 960
= 14667 1
+ 1 268
+ 5 960
= 14670 8
refl 14669
law 14672
subst 14671 268 2091 7201 14673
+ 1 960
= 14667 14675
refl 14666
law 14677
subst 14676 55 1 3807 14678
subst 14668 14669 14292 14674 14679
* 3822 1
+ 55 962
= 14681 14682
spec 2085 127 2086
spec 14683 1 14684
subst 14665 14666 14292 14680 14685
= 598 64
refl 318
law 14688
subst 14687 313 2713 14172 14689
subst 14662 14663 14292 14686 14690
refl 474
law 14692
subst 14661 318 14292 14691 14693
subst 14617 14643 14618 14660 14694
subst 14617 14618 14293 14642 14695
refl 476
law 14697
subst 14616 474 14293 14696 14698
subst 14291 14609 14294 14614 14699
subst 14291 14294 14223 14608 14700
refl 477
law 14702
subst 14290 476 14223 14701 14703
subst 13810 14224 13820 14289 14704
subst 13810 13820 481 14219 14705
gen 14706
gen 14707
gen 14708
gen 14709
mp 486 13807 14710
intro 14711
imp 453 12648
all 14713
imp 14714 89
all 14715
imp 14716 89
imp 219 14717
all 14718
spec 14718 1 1721
spec 107 1 1721
mp 107 14720 14721
intro 14722
imp 317 12648
all 14724
imp 14725 89
all 14726
imp 14727 89
imp 409 14728
imp 14718 14729
all 14730
= 7 0
imp 14732 89
all 14733
imp 14734 89
imp 14735 464
all 14736
imp 14737 89
all 14738
imp 14739 89
imp 112 14740
ind 14718
* 2365 1
* 333 0
s 14744
= 14743 14745
imp 14746 89
all 14747
imp 14748 89
imp 14735 14749
all 14750
spec 14738 0 1721
spec 196 1 1721
imp 112 201
imp 1288 14754
spec 1759 0 1760
spec 14755 1 14756
mp 14735 14757 1721
mp 112 14758 2197
mp 195 14753 14759
intro 14760
dne 14761
intro 14762
gen 14763
mp 14751 14752 14764
intro 14765
intro 14766
mp 14741 14742 14767
spec 11876 5 11877
mp 117 14769 11879
mp 409 14770 1721
mp 219 1721 14771
* 11375 17
s 14773
= 12658 14774
imp 14775 89
all 14776
imp 14777 89
imp 1736 14778
all 14779
imp 14780 89
all 14781
imp 14782 89
* 414 5
= 14784 12822
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
* 544 5
= 14791 12833
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 1024 14798
imp 12780 14799
imp 11373 14800
imp 2910 14801
imp 6364 6929
imp 259 14803
all 14804
* 715 5
s 12858
= 14806 14807
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 409 14814
imp 6293 14815
imp 14805 14816
imp 7458 14817
all 14818
imp 393 6933
imp 259 14820
all 14821
* 1325 5
* 5995 1
s 14824
= 14823 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 409 14832
imp 405 14833
imp 14822 14834
imp 7496 14835
all 14836
all 14837
spec 430 127 1721
spec 14838 17 14839
spec 14819 17 14840
spec 14802 5 14841
mp 389 14842 1721
mp 401 14843 1721
mp 1938 14844 1980
mp 1347 14845 1721
* 12963 17
s 14847
= 12991 14848
imp 14849 89
all 14850
imp 14851 89
imp 10065 14852
all 14853
imp 14854 89
all 14855
imp 14856 89
= 7 1380
imp 14858 89
all 14859
imp 14860 89
* 11627 1
* 11658 17
s 14863
= 14862 14864
imp 14865 89
all 14866
imp 14867 89
imp 14861 14868
all 14869
imp 14870 89
all 14871
imp 14872 89
* 142 14848
+ 14874 17
* 12963 14875
s 14876
= 12991 14877
imp 14878 89
all 14879
imp 14880 89
imp 10065 14881
all 14882
* 17 12822
+ 14884 1
spec 14871 14885 1721
* 1325 1
= 14887 5
imp 14888 89
all 14889
imp 14890 89
s 13067
* 12707 14892
* 127 14892
+ 14894 5
* 11375 14895
s 14896
= 1 14877
* 12963 1
s 14899
* 142 14900
+ 14901 1
* 12963 14902
s 14903
* 12965 14900
= 14904 14905
* 11658 1
s 14907
* 5 14908
+ 14909 1
* 11658 14910
s 14911
* 11658 5
s 14913
* 14914 14908
= 14912 14915
all 14916
spec 441 11375 1721
spec 14917 127 14918
spec 14906 5 14919
refl 14897
law 14921
subst 14898 14897 14893 14920 14922
imp 6519 89
* 12965 14848
= 12991 14925
imp 14926 89
all 14927
imp 14928 89
* 11658 394
s 14930
= 14887 14931
imp 14932 89
all 14933
imp 14934 89
* 14931 5
= 14887 14936
imp 14937 89
all 14938
imp 14939 89
imp 14935 14940
= 12915 17
imp 14942 89
all 14943
imp 14944 89
= 12915 69
imp 14946 89
all 14947
imp 14948 89
imp 14945 14949
all 14950
* 208 542
s 14952
spec 279 14953 1721
spec 14951 12707 14954
spec 14941 14892 14955
= 14862 14931
imp 14957 89
all 14958
imp 14959 89
imp 7832 14960
spec 14961 1 1721
spec 224 142 12602
spec 281 142 7376
mp 10065 14964 1721
mp 10847 14963 14965
mp 14924 14966 1721
mp 1065 14962 14967
mp 12995 14956 14968
mp 14929 1721 14969
intro 14970
* 11658 127
s 14972
* 14931 14973
= 14862 14974
imp 14975 89
all 14976
imp 14977 89
subst 2185 1 142 1721 2187
* 1380 720
s 14980
* 14981 1
= 14982 5
imp 14983 89
all 14984
imp 14985 89
* 14892 12707
= 1 14925
* 12965 1
* 1 12965
= 14989 14990
spec 66 12707 1721
spec 14991 14892 14992
refl 14893
law 14994
subst 14988 14893 14987 14993 14995
* 5965 1
= 14997 14848
imp 14998 89
all 14999
imp 15000 89
= 14982 14973
imp 15002 89
all 15003
imp 15004 89
* 14973 5
= 14982 15006
imp 15007 89
all 15008
imp 15009 89
imp 15005 15010
* 1804 1330
s 15012
* 15013 1
= 15014 17
imp 15015 89
all 15016
imp 15017 89
= 15014 69
imp 15019 89
all 15020
imp 15021 89
imp 15018 15022
all 15023
spec 279 5936 1721
spec 15024 14892 15025
spec 15011 12707 15026
* 5936 17
= 15028 14892
spec 14999 17 1721
mp 15029 15030 1721
intro 15031
mp 15001 15027 15032
subst 14986 14987 14893 14996 15033
subst 14978 142 1 14979 15034
mp 14929 1721 15035
intro 15036
mp 14924 14971 15037
intro 15038
dne 15039
subst 14891 14893 14897 14923 15040
intro 15041
gen 15042
mp 14883 14886 15043
intro 15044
mp 14873 1721 15045
intro 15046
gen 15047
mp 14787 1721 15048
intro 15049
dne 15050
mp 14857 1721 15051
intro 15052
gen 15053
mp 14790 14846 15054
intro 15055
dne 15056
mp 14783 1721 15057
intro 15058
gen 15059
mp 14716 14772 15060
intro 15061
dne 15062
intro 15063
intro 15064
gen 15065
mp 14731 14768 15066
mp 14719 14723 15067
intro 15068
intro 15069
gen 15070
gen 15071
mp 473 14712 15072
intro 15073
s 163
* 17 15075
+ 15076 5
* 127 15077
s 15078
= 15079 1
* 17 17
* 5 15081
* 1 15082
+ 2362 1999
+ 15083 15084
+ 51 15085
s 378
* 15087 15075
= 1 15088
= 15088 1
+ 51 1999
+ 51 2362
* 15091 15092
+ 51 1197
+ 51 2369
* 15094 15095
= 15096 1
+ 15083 1999
+ 15092 15098
* 5 13813
+ 15100 1197
+ 15095 15101
= 15102 1
+ 2362 15098
+ 51 15104
+ 2369 15101
+ 51 15106
= 15107 246
+ 15100 1
+ 2369 15109
+ 15100 2375
= 15110 15111
spec 2382 15083 2383
spec 15112 1999 15113
refl 15105
law 15115
subst 15108 15104 15085 15114 15116
+ 15095 1
= 15118 2376
spec 2729 2362 2730
spec 15119 15098 15120
subst 15103 15105 15086 15117 15121
* 51 15092
* 1999 15092
+ 15123 15124
* 51 15095
* 1197 15095
+ 15126 15127
= 15128 1
+ 15092 15124
+ 15095 15127
= 15131 15118
= 15127 1
+ 1999 15083
= 2011 2074
spec 15 1999 1721
spec 15135 15083 15136
* 1999 2362
+ 14106 15138
* 1197 51
* 1197 2369
+ 15140 15141
= 15142 1
+ 1999 15138
+ 1197 15141
= 15145 2011
= 15141 1
* 1 15081
* 5 15148
* 5 13812
* 17 15150
= 15151 1
* 64 15081
spec 14115 15081 14116
* 59 15081
* 69 13812
* 1 13812
= 15156 15157
= 70 2362
spec 66 5 1721
spec 15159 1 15160
refl 15155
law 15162
subst 15158 59 64 15161 15163
= 1 15156
spec 7093 1 7094
spec 84 15081 15166
subst 15165 15155 15149 15167 15163
subst 15152 15155 15153 15164 15168
subst 15152 15153 15083 15154 15169
* 17 2362
* 5 15171
* 127 2369
* 17 15173
= 15174 70
= 15173 1
* 2362 17
spec 7224 17 7225
* 70 17
* 163 127
= 15180 2091
refl 15179
law 15182
subst 15181 70 2362 3785 15183
= 1 15180
spec 7092 17 7235
subst 15185 15179 15171 15186 15183
subst 15176 15179 15177 15184 15187
subst 15176 15177 15148 15178 15188
refl 15172
law 15190
subst 15175 15171 15148 15189 15191
spec 9179 2362 9180
subst 15147 15172 15149 15192 15193
subst 15147 15149 15083 15170 15194
refl 15144
law 15196
subst 15146 15138 15083 15195 15197
+ 1 15141
= 15142 15199
spec 53 1999 1721
refl 15139
law 15202
subst 15200 14106 1999 15201 15203
subst 15143 15144 15134 15198 15204
* 1197 246
+ 15140 7217
= 15206 15207
* 2014 8
+ 7080 7245
= 15209 15210
all 15211
spec 74 1999 1721
spec 15212 51 15213
spec 15208 2362 15214
subst 15133 15139 15134 15205 15215
subst 15133 15134 15098 15137 15216
refl 15130
law 15218
subst 15132 15124 15098 15217 15219
+ 1 15127
= 15128 15221
= 15126 1
* 51 2362
+ 6121 15224
* 51 2369
+ 6121 15226
= 15227 1
+ 51 15224
+ 51 15226
= 15230 246
spec 56 2362 1721
refl 15229
law 15233
subst 15231 15224 2362 15232 15234
+ 1 15226
= 15227 15236
refl 15225
law 15238
subst 15237 6121 51 6201 15239
subst 15228 15229 15092 15235 15240
* 51 246
+ 6121 55
= 15242 15243
spec 14593 51 14594
spec 15244 2362 15245
subst 15223 15225 15092 15241 15246
refl 15125
law 15248
subst 15222 15123 15092 15247 15249
subst 15129 15130 15099 15220 15250
* 15094 1
+ 55 7217
= 15252 15253
spec 2085 1999 2086
spec 15254 15092 15255
subst 15097 15125 15099 15251 15256
subst 15097 15099 15086 15122 15257
* 15091 432
* 15094 15075
= 15260 15252
= 15075 1
+ 2362 51
= 2375 2431
spec 15 2362 1721
spec 15264 51 15265
s 2362
+ 2369 51
= 1 15268
= 15268 1
+ 2362 0
s 15271
+ 2369 0
s 15273
= 15274 208
add0 2362
law 15276
refl 15272
law 15278
subst 15275 15271 2362 15277 15279
addS 2362 0
law 15281
subst 15270 15272 15267 15280 15282
refl 15263
law 15284
subst 15269 15263 15267 15283 15285
= 15075 208
refl 432
law 15288
subst 15287 70 2362 3785 15289
subst 15262 15267 15263 15286 15290
subst 15262 15263 15092 15266 15291
refl 15259
law 15293
subst 15261 432 15092 15292 15294
* 1 15075
= 15088 15296
= 15087 1
+ 1999 51
spec 15135 51 15136
s 1999
+ 1197 51
= 1 15302
= 15302 1
+ 1999 0
s 15305
+ 1197 0
s 15307
= 15308 208
add0 1999
law 15310
refl 15306
law 15312
subst 15309 15305 1999 15311 15313
addS 1999 0
law 15315
subst 15304 15306 15301 15314 15316
refl 15299
law 15318
subst 15303 15299 15301 15317 15319
= 15087 208
refl 437
law 15322
subst 15321 69 1999 9185 15323
subst 15298 15301 15299 15320 15324
subst 15298 15299 15091 15300 15325
refl 438
law 15327
subst 15297 437 15091 15326 15328
subst 15090 15259 15093 15295 15329
subst 15090 15093 15086 15258 15330
subst 15089 438 15086 15331 15328
+ 15085 51
+ 2369 1197
+ 15100 15334
+ 15335 51
= 15336 1
+ 51 15084
+ 15083 15338
+ 15100 246
+ 51 15109
= 15340 15341
* 17 13834
+ 15343 8
+ 15343 1
+ 5 15345
= 15344 15346
all 15347
spec 34 15083 1721
spec 15348 51 15349
spec 15342 15084 15350
+ 15084 51
+ 15083 15352
+ 15334 51
+ 15100 15354
= 15355 15109
= 15354 1
+ 2362 15091
spec 2377 1999 2384
+ 2362 15299
+ 2369 15302
= 15361 2375
refl 15360
law 15363
subst 15362 15299 15091 15300 15364
+ 15334 1
+ 2369 2011
= 15366 15367
spec 2398 1999 2399
spec 15368 51 15369
subst 15357 15360 15358 15365 15370
subst 15357 15358 15338 15359 15371
refl 15353
law 15373
subst 15356 15352 15338 15372 15374
+ 15335 1
+ 15100 15366
= 15376 15377
+ 15343 5
+ 15379 1
= 15380 15344
all 15381
spec 23 15083 1721
spec 15382 15084 15383
spec 15378 51 15384
subst 15337 15353 15339 15375 15385
subst 15337 15339 15086 15351 15386
s 15085
= 1 15336
+ 15085 0
s 15390
+ 15335 0
s 15392
= 15393 208
add0 15085
law 15395
refl 15391
law 15397
subst 15394 15390 15085 15396 15398
addS 15085 0
law 15400
subst 15337 15391 15388 15399 15401
refl 15333
law 15403
subst 15389 15333 15388 15402 15404
= 15079 208
= 15078 1
* 1 1999
+ 15408 5
+ 1 15409
* 17 15410
* 5 1197
+ 15412 17
+ 5 15413
* 127 15414
= 15415 1
* 17 15409
+ 70 15417
* 127 15413
+ 163 15419
= 15420 1
+ 2362 15417
+ 2369 15419
= 15423 2375
= 15419 1
* 17 15408
+ 15426 69
* 127 15412
+ 15428 378
= 15429 1
+ 15083 69
+ 15100 378
= 15432 15109
refl 15431
law 15434
subst 15433 69 1999 9185 15435
+ 1 378
= 15429 15437
= 15428 1
* 17 1999
* 1 15440
* 5 14490
= 15442 59
= 14490 1
* 1999 17
spec 9179 17 9180
* 69 17
= 14496 2091
refl 15447
law 15449
subst 15448 69 1999 9185 15450
= 1 14496
spec 9190 17 9191
subst 15452 15447 15440 15453 15450
subst 15444 15447 15445 15451 15454
subst 15444 15445 15082 15446 15455
refl 15441
law 15457
subst 15443 15440 15082 15456 15458
* 2362 1999
spec 7224 1999 7225
* 70 1999
* 163 1197
= 15463 7178
refl 15462
law 15465
subst 15464 70 2362 3785 15466
= 1 15463
spec 7092 1999 7235
subst 15468 15462 15426 15469 15466
subst 15439 15462 15460 15467 15470
subst 15439 15460 15441 15461 15471
subst 15439 15441 15083 15459 15472
refl 15427
law 15474
subst 15438 15426 15083 15473 15475
subst 15430 15431 15098 15436 15476
+ 15412 1
* 127 15478
+ 15428 268
= 15479 15480
spec 14021 15408 14022
spec 15481 5 15482
subst 15425 15427 15098 15477 15483
refl 15422
law 15485
subst 15424 15417 15098 15484 15486
+ 1 15419
= 15420 15488
refl 15418
law 15490
subst 15489 70 2362 3785 15491
subst 15421 15422 15104 15487 15492
spec 14021 1 14022
spec 13250 15409 15494
subst 15416 15418 15104 15493 15495
subst 15416 15104 15085 15114 15496
= 15078 268
= 15077 1
+ 15409 1
+ 15413 5
= 15501 1
+ 15408 13
+ 15412 8
+ 5 15478
= 15504 15505
* 17 2014
+ 15507 8
+ 15507 1
+ 5 15509
= 15508 15510
all 15511
spec 34 15408 1721
spec 15512 1 15513
spec 15506 5 15514
+ 15408 8
+ 15412 18
= 15517 15478
refl 15516
law 15519
subst 15518 8 13 9879 15520
+ 15413 1
+ 15412 25
= 15522 15523
+ 15507 5
+ 15525 1
= 15526 15508
all 15527
spec 23 15408 1721
spec 15528 5 15529
spec 15524 1 15530
subst 15502 15516 15503 15521 15531
subst 15502 15503 15410 15515 15532
= 15077 13
= 15076 1
* 5 15092
* 17 15095
= 15537 1
+ 5 15408
spec 2095 15408 2096
* 5 2362
+ 3887 15541
* 17 2369
+ 6603 15543
= 15544 1
+ 5 15541
+ 17 15543
= 15547 25
= 15543 1
* 64 17
spec 14115 17 14116
* 59 17
* 69 127
= 15553 2091
refl 15552
law 15555
subst 15554 59 64 15161 15556
= 1 15553
spec 84 17 15166
subst 15558 15552 15541 15559 15556
subst 15549 15552 15550 15557 15560
subst 15549 15550 15408 15551 15561
refl 15546
law 15563
subst 15548 15541 15408 15562 15564
+ 1 15543
= 15544 15566
refl 15542
law 15568
subst 15567 3887 5 13260 15569
subst 15545 15546 15539 15565 15570
spec 13267 2362 13268
subst 15538 15542 15539 15571 15572
subst 15538 15539 15409 15540 15573
= 15076 70
refl 433
law 15576
subst 15575 432 15092 15292 15577
subst 15535 15536 15409 15574 15578
refl 434
law 15580
subst 15534 433 15409 15579 15581
subst 15499 15500 15410 15533 15582
refl 435
law 15584
subst 15498 434 15410 15583 15585
subst 15407 15411 15085 15497 15586
refl 436
law 15588
subst 15406 435 15085 15587 15589
subst 15080 15388 15333 15405 15590
subst 15080 15333 15086 15387 15591
subst 15080 15086 438 15332 15592
gen 15593
gen 15594
gen 15595
mp 442 15074 15596
intro 15597
* 5306 5
* 5936 1
s 15600
= 15599 15601
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
= 58 394
imp 15609 89
all 15610
spec 11372 208 1721
spec 250 1 1721
mp 250 15612 15613
spec 7383 127 7384
+ 208 5
= 15616 17
spec 451 5 1721
+ 6 17
= 15619 1
+ 51 13
+ 183 5
= 1 15622
= 15622 1
+ 2008 5
= 15625 1
+ 51 18
= 15627 246
refl 2727
law 15629
subst 15628 8 13 9879 15630
= 2712 2716
spec 2729 5 2730
spec 15632 1 15633
subst 15626 2727 15621 15631 15634
= 15622 13
refl 7
law 15637
subst 15636 6 2066 2116 15638
subst 15624 2726 15621 15635 15639
subst 15623 7 15621 15640 15638
+ 246 5
spec 2729 1 2730
spec 2728 5 15643
= 15619 42
refl 15616
law 15646
subst 15645 208 246 2460 15647
subst 15620 15642 15621 15644 15648
subst 15620 15621 7 15641 15649
subst 15620 7 17 1721 15650
mp 15617 15618 15651
intro 15652
mp 453 15615 15653
mp 1249 15654 1721
mp 1024 15614 15655
* 11513 5
s 14997
= 15657 15658
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
* 5306 1
* 5305 5305
* 5305 15667
s 15668
= 15666 15669
imp 15670 89
all 15671
= 246 5305
imp 15673 89
all 15674
imp 15675 89
spec 376 410 1721
spec 2300 394 2301
mp 1946 15678 2303
mp 7458 15679 1721
mp 15676 15677 15680
* 593 720
s 15682
* 15683 5
s 14982
= 15684 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
all 15690
imp 15691 89
* 591 11512
* 2503 15693
+ 15694 5
* 11513 15695
= 15696 15658
imp 15697 89
all 15698
imp 15699 89
* 313 5305
* 1947 15701
+ 15702 1
spec 15690 15703 1721
* 5306 15703
* 5936 15702
s 15706
= 15705 15707
spec 15698 15702 1721
= 15696 1
* 5306 15702
+ 15711 15666
* 11513 15694
+ 15713 15657
= 15714 1
+ 15711 15669
* 11512 11512
* 11512 15717
s 15718
+ 15713 15719
= 15720 1
* 543 15702
s 15722
+ 15711 15723
* 5874 15694
s 15725
+ 15713 15726
= 15727 1
+ 5306 543
* 15729 15702
s 15730
+ 11513 5874
* 15732 15694
s 15733
* 1 15694
s 15735
= 15734 15736
= 1 5965
= 5965 1
+ 313 183
* 15740 542
s 15741
+ 591 313
* 15743 549
s 15744
= 15745 1
+ 5305 543
s 15747
= 1 15732
+ 11513 1
+ 11512 1
s 15751
= 15750 15752
spec 11 5305 1721
spec 15753 543 15754
refl 15729
law 15756
subst 15749 15729 15748 15755 15757
= 15745 208
* 15743 1
+ 601 318
= 15760 15761
+ 593 5
* 15763 1
+ 4114 59
= 15764 15765
all 15766
spec 80 313 1721
spec 15767 183 15768
spec 15762 542 15769
refl 15742
law 15771
subst 15759 15741 15747 15770 15772
subst 15746 15748 15729 15758 15773
s 9054
= 5965 15775
+ 313 17
s 15777
= 1 15743
addS 313 17
law 15780
refl 15740
law 15782
subst 15779 15740 15778 15781 15783
= 593 208
+ 591 127
= 1 15786
refl 15777
law 15788
subst 15787 15777 142 1721 15789
refl 591
law 15791
subst 15785 142 15777 15790 15792
subst 13394 15778 15740 15784 15793
refl 5936
law 15795
subst 15776 591 15740 15794 15796
subst 15739 15742 15729 15774 15797
subst 15738 5936 15729 15798 15796
refl 15731
law 15800
subst 15737 15729 5936 15799 15801
+ 15711 15722
s 15803
+ 15713 15725
s 15805
= 15806 208
= 1 15733
* 15732 1
* 11513 1
* 5874 1
+ 15810 15811
= 15809 15812
+ 15683 5
* 15814 1
* 15683 1
+ 15816 59
= 15815 15817
all 15818
spec 80 5306 1721
spec 15819 543 15820
spec 15813 15702 15821
refl 15730
law 15823
subst 15808 15730 15803 15822 15824
refl 15804
law 15826
subst 15807 15803 15730 15825 15827
addS 15711 15722
law 15829
subst 15728 15804 15731 15828 15830
subst 15728 15731 15707 15802 15831
+ 15713 208
= 15720 15833
= 1 15725
= 15725 1
* 183 1947
* 542 15701
* 15837 15838
* 549 15693
* 1 15840
= 15841 15718
* 313 2503
= 1 15843
= 15843 1
* 313 1289
* 591 2509
= 15847 601
refl 15846
law 15849
subst 15848 1289 542 1721 15850
+ 15412 2369
+ 1999 15852
+ 5 15853
= 1 15847
= 15847 1
+ 5 1999
* 2713 15857
* 3822 13815
= 15859 1
+ 15857 15852
+ 13815 1
+ 17 2011
= 15862 15863
spec 3684 1999 3685
spec 15864 15852 15865
* 51 15857
* 127 15857
+ 15867 15868
* 51 13815
* 142 13815
+ 15870 15871
= 15872 1
+ 15857 15868
+ 13815 15871
= 15875 15862
= 15871 1
+ 2369 15412
+ 1 1192
= 2379 15879
spec 15 2369 1721
spec 15880 15412 15881
* 127 1999
+ 163 15883
* 142 1197
+ 161 15885
= 15886 1
+ 2369 15883
+ 1192 15885
= 15889 2379
= 15885 1
* 5 378
* 17 1056
= 15893 70
refl 15892
law 15895
subst 15894 378 1197 7187 15896
* 2369 17
spec 7089 17 7095
* 163 17
* 161 127
= 15901 2091
refl 15900
law 15903
subst 15902 163 2369 7101 15904
= 1 15901
spec 7107 17 7113
subst 15906 15900 15883 15907 15904
subst 15891 15900 15898 15905 15908
subst 15891 15898 15892 15899 15909
subst 15891 15892 15412 15897 15910
refl 15888
law 15912
subst 15890 15883 15412 15911 15913
+ 1 15885
= 15886 15915
refl 15884
law 15917
subst 15916 163 2369 7101 15918
subst 15887 15888 15878 15914 15919
* 142 25
+ 161 962
= 15921 15922
* 394 8
+ 927 929
= 15924 15925
all 15926
spec 74 127 1721
spec 15927 5 15928
spec 15923 1999 15929
subst 15877 15884 15878 15920 15930
subst 15877 15878 15852 15882 15931
refl 15874
law 15933
subst 15876 15868 15852 15932 15934
+ 1 15871
= 15872 15936
= 15870 1
* 51 1999
+ 1270 15939
+ 1894 14568
= 15941 1
+ 5 15939
+ 17 14568
= 15944 25
spec 56 1999 1721
refl 15943
law 15947
subst 15945 15939 1999 15946 15948
+ 1 14568
= 15941 15950
refl 15940
law 15952
subst 15951 1270 5 14582 15953
subst 15942 15943 15857 15949 15954
spec 14589 1999 14595
subst 15938 15940 15857 15955 15956
refl 15869
law 15958
subst 15937 15867 15857 15957 15959
subst 15873 15874 15861 15935 15960
spec 14683 15857 14684
subst 15860 15869 15861 15961 15962
subst 15860 15861 15854 15866 15963
* 2713 1289
* 3822 2509
= 15966 14681
= 2509 1
* 2008 5
* 2713 17
= 15970 1
+ 1270 69
+ 1894 378
= 15973 1
+ 5 69
+ 17 378
= 15976 25
refl 15975
law 15978
subst 15977 69 1999 9185 15979
= 15973 15437
refl 15972
law 15982
subst 15981 1270 5 14582 15983
subst 15974 15975 15857 15980 15984
= 14663 14666
spec 2085 17 2086
spec 15986 5 15987
subst 15971 15972 15857 15985 15988
= 2509 2362
refl 1289
law 15991
subst 15990 183 2008 2677 15992
subst 15968 15969 15857 15989 15993
refl 15965
law 15995
subst 15967 1289 15857 15994 15996
* 1 2509
= 15847 15998
subst 15999 313 2713 14172 15850
subst 15856 15965 15858 15997 16000
subst 15856 15858 15854 15964 16001
subst 15855 15846 15854 16002 15850
+ 5 2369
* 2008 16004
+ 17 1192
* 2713 16006
= 16007 1
+ 1999 15412
+ 16004 16009
+ 1197 15507
+ 16006 16011
= 16012 1
+ 2369 16009
+ 5 16014
+ 1192 16011
+ 17 16016
= 16017 25
= 16016 1
+ 1999 15878
+ 1192 15507
+ 1197 16021
= 16022 2011
refl 16020
law 16024
subst 16023 15878 15852 15882 16025
+ 1192 2011
+ 1197 2379
= 16027 16028
+ 6429 8
+ 5 6438
= 16030 16031
all 16032
spec 34 2369 1721
spec 16033 1999 16034
spec 16029 15412 16035
subst 16019 16020 15853 16026 16036
refl 16015
law 16038
subst 16018 16014 15853 16037 16039
+ 16006 1
+ 17 2379
= 16041 16042
spec 3684 2369 3685
spec 16043 16009 16044
subst 16013 16015 15854 16040 16045
* 51 16004
* 17 16004
+ 16047 16048
* 51 16006
* 127 16006
+ 16050 16051
= 16052 1
+ 16004 16048
+ 16006 16051
= 16055 16041
= 16051 1
+ 69 15543
* 127 1192
+ 378 16059
= 16060 1
+ 1999 15543
+ 1197 16059
= 16063 2011
= 16059 1
* 1999 127
spec 9179 127 9180
* 378 142
= 16068 3747
refl 15553
law 16070
subst 16069 69 1999 9185 16071
= 1 16068
spec 9190 127 9191
subst 16073 15553 15543 16074 16071
subst 16065 15553 16066 16072 16075
subst 16065 16066 15412 16067 16076
refl 16062
law 16078
subst 16064 15543 15412 16077 16079
+ 1 16059
= 16060 16081
refl 16058
law 16083
subst 16082 69 1999 9185 16084
subst 16061 16062 16009 16080 16085
* 127 25
+ 378 268
= 16087 16088
spec 14021 5 14022
spec 16089 2369 16090
subst 16057 16058 16009 16086 16091
refl 16054
law 16093
subst 16056 16048 16009 16092 16094
+ 1 16051
= 16052 16096
= 16050 1
+ 1270 15226
* 51 1192
+ 1894 16100
= 16101 1
+ 5 15226
+ 17 16100
= 16104 25
spec 56 2369 1721
refl 16103
law 16107
subst 16105 15226 2369 16106 16108
+ 1 16100
= 16101 16110
refl 16099
law 16112
subst 16111 1270 5 14582 16113
subst 16102 16103 16004 16109 16114
spec 14589 2369 14595
subst 16098 16099 16004 16115 16116
refl 16049
law 16118
subst 16097 16047 16004 16117 16119
subst 16053 16054 16010 16095 16120
spec 15986 16004 15987
subst 16008 16049 16010 16121 16122
subst 16008 16010 15854 16046 16123
* 2008 1947
* 2713 2503
= 16126 14663
= 2503 1
* 2713 5
* 3822 17
= 16130 1
+ 1270 163
+ 1894 161
= 16133 1
+ 5 163
+ 17 161
= 16136 25
refl 16135
law 16138
subst 16137 163 2369 7101 16139
+ 1 161
= 16133 16141
refl 16132
law 16143
subst 16142 1270 5 14582 16144
subst 16134 16135 16004 16140 16145
spec 14683 5 14684
subst 16131 16132 16004 16146 16147
= 2503 2362
refl 1947
law 16150
subst 16149 313 2713 14172 16151
subst 16128 16129 16004 16148 16152
refl 16125
law 16154
subst 16127 1947 16004 16153 16155
* 1 2503
= 15843 16157
refl 15837
law 16159
subst 16158 183 2008 2677 16160
subst 15845 16125 16005 16156 16161
subst 15845 16005 15854 16124 16162
subst 15845 15854 15846 16003 16163
subst 15845 15846 5305 15851 16164
subst 15844 15837 5305 16165 16160
* 11512 1
= 16167 15718
= 1 15840
= 15840 1
* 542 313
* 16171 5305
* 549 591
* 16173 11512
* 1 11512
= 16174 16175
spec 9055 313 9056
refl 16172
law 16178
subst 16176 16171 5305 16177 16179
= 1 16174
* 16173 1
* 549 601
= 16182 16183
spec 9083 313 9084
spec 16184 5305 16185
subst 16181 16172 15838 16186 16179
subst 16170 16172 15667 16180 16187
refl 15838
law 16189
subst 16169 15838 15667 16188 16190
refl 15668
law 16192
subst 16168 15667 15838 16191 16193
subst 15842 5305 15837 16166 16194
* 2503 1
* 5874 16196
* 15843 7497
= 16197 16198
* 5920 59
* 598 7641
= 16200 16201
all 16202
* 2535 59
* 1457 70
= 16204 16205
all 16206
all 16207
spec 384 183 1721
spec 16208 542 16209
spec 16203 1947 16210
spec 16199 15701 16211
subst 15836 15839 15668 16195 16212
refl 15722
law 16214
subst 15835 15722 15668 16213 16215
refl 15716
law 16217
subst 15834 15668 15722 16216 16218
subst 15721 15724 15707 15832 16219
+ 15713 1
= 15714 16221
refl 15712
law 16223
subst 16222 15666 15669 1721 16224
subst 15715 15716 15707 16220 16225
+ 15694 1
* 11513 16227
+ 15713 15810
= 16228 16229
* 15683 8
+ 15684 15816
= 16231 16232
all 16233
spec 74 5306 1721
spec 16234 15702 16235
spec 16230 1 16236
subst 15710 15712 15707 16226 16237
mp 15708 15709 16238
intro 16239
mp 15700 15704 16240
intro 16241
mp 15692 1721 16242
intro 16243
gen 16244
mp 15672 15681 16245
intro 16246
dne 16247
mp 15665 1721 16248
intro 16249
gen 16250
mp 15611 15656 16251
intro 16252
dne 16253
mp 15608 1721 16254
intro 16255
gen 16256
mp 408 1721 16257
intro 16258
dne 16259
intro 16260
intro 16261
intro 16262
intro 16263
gen 16264
gen 16265
gen 16266
gen 16267
mp 431 15598 16268
intro 16269
* 1056 69
= 16271 1
* 127 83
* 127 69
* 142 16274
= 16275 1
* 127 14114
* 161 163
= 1 16278
spec 7107 70 7113
refl 380
law 16281
subst 16279 380 16277 16280 16282
= 16275 962
= 16274 1
* 17 163
= 1 16286
= 16286 1
= 16286 70
refl 14114
law 16290
subst 16289 70 2362 3785 16291
subst 16288 15541 15408 15562 16292
subst 16287 14114 15408 16293 16291
* 17 64
= 15883 1
* 1 69
= 15892 59
refl 16297
law 16299
subst 16298 69 1999 9185 16300
* 2362 5
spec 7224 5 7225
* 70 5
= 15900 2362
refl 16304
law 16306
subst 16305 70 2362 3785 16307
= 1 15900
spec 7092 5 7235
subst 16309 16304 16295 16310 16307
subst 16296 16304 16302 16308 16311
subst 16296 16302 16297 16303 16312
subst 16296 16297 15408 16301 16313
= 16274 268
refl 83
law 16316
subst 16315 59 64 15161 16317
subst 16285 16295 15408 16314 16318
subst 16285 15408 14114 16294 16319
refl 16273
law 16321
subst 16284 83 14114 16320 16322
subst 16276 16277 380 16283 16323
spec 14504 59 14505
subst 16272 16273 380 16324 16325
gen 16326
gen 16327
gen 16328
gen 16329
mp 385 16270 16330
intro 16331
* 17 15081
s 16333
= 1484 16334
imp 16335 89
all 16336
imp 16337 89
s 59
* 6 16339
= 16340 371
spec 16336 16339 1721
s 64
* 208 16343
* 1 1
* 1 16345
s 16346
= 16344 16347
* 6 5
s 16349
* 5551 16350
= 16351 1
+ 16345 16346
+ 16345 16353
+ 16345 16354
+ 1 16355
+ 1 16356
+ 1 16357
+ 51 16358
+ 51 16359
* 208 208
* 208 16361
s 16362
* 6 6
* 6 16364
s 16365
= 1 16366
= 16366 1
+ 16359 51
+ 369 370
+ 369 16370
+ 369 16371
+ 5 16372
+ 5 16373
+ 5 16374
+ 51 16375
+ 16376 51
= 16377 1
+ 16358 51
+ 51 16379
+ 16375 51
+ 51 16381
= 16382 246
= 16381 1
+ 51 16357
+ 1 16385
spec 2742 16357 2744
+ 16357 51
+ 1 16388
+ 16374 51
+ 5 16390
= 16391 8
= 16390 1
+ 51 16356
+ 1 16394
spec 2742 16356 2744
+ 16356 51
+ 1 16397
+ 16373 51
+ 5 16399
= 16400 8
= 16399 1
+ 51 16355
+ 1 16403
spec 2742 16355 2744
+ 16355 51
+ 1 16406
+ 16372 51
+ 5 16408
= 16409 8
= 16408 1
+ 51 16354
+ 16345 16412
+ 369 246
+ 369 1
+ 51 16415
= 16414 16416
+ 15081 8
+ 15081 1
+ 5 16419
= 16418 16420
all 16421
spec 34 16345 1721
spec 16422 51 16423
spec 16417 16354 16424
+ 16354 51
+ 16345 16426
+ 16371 51
+ 369 16428
= 16429 16415
= 16428 1
+ 51 16353
+ 16345 16432
spec 16417 16353 16424
+ 16353 51
+ 16345 16435
+ 16370 51
+ 369 16437
= 16438 16415
= 16437 1
+ 51 16346
+ 16345 16441
spec 16417 16346 16424
+ 16346 51
+ 16345 16444
+ 370 51
+ 369 16446
= 16447 16415
+ 370 1
+ 1 370
= 16449 16450
spec 15 16346 1721
spec 16451 51 16452
refl 16445
law 16454
subst 16448 16444 16441 16453 16455
+ 16370 1
+ 369 16449
= 16457 16458
+ 15081 5
+ 16460 1
= 16461 16418
all 16462
spec 23 16345 1721
spec 16463 16346 16464
spec 16459 51 16465
subst 16440 16445 16442 16456 16466
subst 16440 16442 16432 16443 16467
refl 16436
law 16469
subst 16439 16435 16432 16468 16470
+ 16371 1
+ 369 16457
= 16472 16473
spec 16463 16353 16464
spec 16474 51 16475
subst 16431 16436 16433 16471 16476
subst 16431 16433 16412 16434 16477
refl 16427
law 16479
subst 16430 16426 16412 16478 16480
+ 16372 1
+ 369 16472
= 16482 16483
spec 16463 16354 16464
spec 16484 51 16485
subst 16411 16427 16413 16481 16486
subst 16411 16413 16403 16425 16487
refl 16407
law 16489
subst 16410 16406 16403 16488 16490
+ 16373 1
+ 5 16482
= 16492 16493
spec 22 16355 13186
spec 16494 51 16495
subst 16402 16407 16404 16491 16496
subst 16402 16404 16394 16405 16497
refl 16398
law 16499
subst 16401 16397 16394 16498 16500
+ 16374 1
+ 5 16492
= 16502 16503
spec 22 16356 13186
spec 16504 51 16505
subst 16393 16398 16395 16501 16506
subst 16393 16395 16385 16396 16507
refl 16389
law 16509
subst 16392 16388 16385 16508 16510
+ 16375 1
+ 5 16502
= 16512 16513
spec 22 16357 13186
spec 16514 51 16515
subst 16384 16389 16386 16511 16516
subst 16384 16386 16359 16387 16517
refl 16380
law 16519
subst 16383 16379 16359 16518 16520
+ 16376 1
+ 51 16512
= 16522 16523
spec 2729 16358 2730
spec 16524 51 16525
subst 16378 16380 16360 16521 16526
s 16359
= 1 16377
+ 16359 0
s 16530
+ 16376 0
s 16532
= 16533 208
add0 16359
law 16535
refl 16531
law 16537
subst 16534 16530 16359 16536 16538
addS 16359 0
law 16540
subst 16378 16531 16528 16539 16541
refl 16369
law 16543
subst 16529 16369 16528 16542 16544
= 16366 208
= 16365 1
+ 1 16345
+ 1 16548
+ 51 16549
* 246 16550
+ 5 369
+ 5 16552
+ 51 16553
* 2066 16554
= 16555 1
+ 1 16354
+ 16550 16557
+ 5 16371
+ 16554 16559
= 16560 1
+ 16549 16557
+ 51 16562
+ 16553 16559
+ 51 16564
= 16565 246
= 16564 1
+ 16548 16557
+ 1 16568
+ 16552 16559
+ 5 16570
= 16571 8
= 16570 1
+ 16345 16557
+ 1 16574
+ 369 16559
+ 5 16576
= 16577 8
+ 369 8
+ 5 16415
= 16579 16580
spec 16422 1 16423
spec 16581 16354 16582
refl 16575
law 16584
subst 16578 16574 16356 16583 16585
+ 16552 1
= 16587 16580
spec 22 16345 13186
spec 16588 16557 16589
subst 16573 16575 16357 16586 16590
refl 16569
law 16592
subst 16572 16568 16357 16591 16593
+ 16553 1
+ 5 16587
= 16595 16596
spec 22 16548 13186
spec 16597 16557 16598
subst 16567 16569 16358 16594 16599
refl 16563
law 16601
subst 16566 16562 16358 16600 16602
+ 16554 1
+ 51 16595
= 16604 16605
spec 2729 16549 2730
spec 16606 16557 16607
subst 16561 16563 16359 16603 16608
* 51 16550
* 1 16550
+ 16610 16611
* 51 16554
* 5 16554
+ 16613 16614
= 16615 1
+ 16550 16611
+ 16554 16614
= 16618 16604
= 16614 1
* 1 16549
+ 52 16621
* 5 16553
+ 3887 16623
= 16624 1
+ 1 16621
+ 5 16623
= 16627 8
= 16623 1
* 1 16548
+ 16345 16630
* 5 16552
+ 369 16632
= 16633 16415
* 5 8
+ 369 59
= 16635 16636
spec 73 1 3897
spec 16637 16345 16638
refl 16631
law 16640
subst 16634 16630 16353 16639 16641
spec 16637 16548 16638
subst 16629 16631 16354 16642 16643
refl 16626
law 16645
subst 16628 16621 16354 16644 16646
+ 1 16623
= 16624 16648
refl 16622
law 16650
subst 16649 52 1 3905 16651
subst 16625 16626 16557 16647 16652
spec 3912 16549 3913
subst 16620 16622 16557 16653 16654
refl 16617
law 16656
subst 16619 16611 16557 16655 16657
+ 1 16614
= 16615 16659
= 16613 1
* 51 16549
+ 6121 16662
* 51 16553
+ 6121 16664
= 16665 1
+ 51 16662
+ 51 16664
= 16668 246
= 16664 1
* 51 16548
+ 55 16671
* 51 16552
+ 1270 16673
= 16674 1
+ 1 16671
+ 5 16673
= 16677 8
= 16673 1
* 51 16345
+ 55 16680
* 51 369
+ 1270 16682
= 16683 1
+ 1 16680
+ 5 16682
= 16686 8
spec 56 16345 1721
refl 16685
law 16689
subst 16687 16680 16345 16688 16690
+ 1 16682
= 16683 16692
refl 16681
law 16694
subst 16693 55 1 3807 16695
subst 16684 16685 16548 16691 16696
spec 14593 1 14594
spec 14592 16345 16698
subst 16679 16681 16548 16697 16699
refl 16676
law 16701
subst 16678 16671 16548 16700 16702
+ 1 16673
= 16674 16704
refl 16672
law 16706
subst 16705 55 1 3807 16707
subst 16675 16676 16549 16703 16708
spec 14592 16548 16698
subst 16670 16672 16549 16709 16710
refl 16667
law 16712
subst 16669 16662 16549 16711 16713
+ 1 16664
= 16665 16715
refl 16663
law 16717
subst 16716 6121 51 6201 16718
subst 16666 16667 16550 16714 16719
spec 15244 16549 15245
subst 16661 16663 16550 16720 16721
refl 16612
law 16723
subst 16660 16610 16550 16722 16724
subst 16616 16617 16558 16658 16725
spec 2084 16550 2436
subst 16556 16612 16558 16726 16727
subst 16556 16558 16359 16609 16728
* 246 16361
* 2066 16364
= 16731 2082
= 16364 1
* 246 246
* 2066 2066
= 16735 1
+ 246 16548
spec 2728 16548 15643
* 1 246
+ 15242 16739
* 51 2066
* 5 2066
+ 16741 16742
= 16743 1
+ 246 16739
+ 2066 16742
= 16746 2726
= 16742 1
+ 52 16345
+ 3887 369
+ 1 369
= 16750 16751
refl 16749
law 16753
subst 16752 52 1 3905 16754
spec 3912 1 3913
subst 16748 16749 16548 16755 16756
refl 16745
law 16758
subst 16747 16739 16548 16757 16759
+ 1 16742
= 16743 16761
= 16741 1
+ 6121 1270
= 16764 1
+ 51 55
+ 51 1270
= 16767 246
refl 16766
law 16769
subst 16768 55 1 3807 16770
+ 1 1270
= 16764 16772
refl 15243
law 16774
subst 16773 6121 51 6201 16775
subst 16765 16766 246 16771 16776
spec 15244 1 15245
subst 16763 15243 246 16777 16778
refl 16740
law 16780
subst 16762 15242 246 16779 16781
subst 16744 16745 16737 16760 16782
spec 2084 246 2436
subst 16736 16740 16737 16783 16784
subst 16736 16737 16550 16738 16785
* 246 208
* 2066 6
= 16788 2082
refl 16787
law 16790
subst 16789 208 246 2460 16791
* 1 6
= 16364 16793
refl 16361
law 16795
subst 16794 208 246 2460 16796
subst 16733 16787 16734 16792 16797
subst 16733 16734 16550 16786 16798
refl 16730
law 16800
subst 16732 16361 16550 16799 16801
* 1 16364
= 16365 16803
refl 16362
law 16805
subst 16804 208 246 2460 16806
subst 16547 16730 16551 16802 16807
subst 16547 16551 16359 16729 16808
refl 16363
law 16810
subst 16546 16362 16359 16809 16811
subst 16368 16528 16369 16545 16812
subst 16368 16369 16360 16527 16813
subst 16367 16363 16360 16814 16811
+ 51 246
+ 51 16548
* 16816 16817
+ 51 2066
+ 51 16552
* 16819 16820
= 16821 1
+ 1 16557
+ 51 16823
+ 16817 16824
+ 5 16559
+ 51 16826
+ 16820 16827
= 16828 1
+ 16548 16824
+ 51 16830
+ 16552 16827
+ 51 16832
= 16833 246
= 16832 1
+ 16345 16824
+ 1 16836
+ 369 16827
+ 5 16838
= 16839 8
= 16838 1
+ 16345 16823
+ 51 16842
+ 369 16826
+ 51 16844
= 16845 246
= 16844 1
spec 16581 16557 16582
subst 16847 16575 16357 16586 16848
refl 16843
law 16850
subst 16846 16842 16357 16849 16851
spec 16417 16823 16424
subst 16841 16843 16385 16852 16853
refl 16837
law 16855
subst 16840 16836 16385 16854 16856
spec 16588 16824 16589
subst 16835 16837 16386 16857 16858
subst 16835 16386 16359 16387 16859
refl 16831
law 16861
subst 16834 16830 16359 16860 16862
+ 16820 1
+ 51 16587
= 16864 16865
spec 2729 16548 2730
spec 16866 16824 16867
subst 16829 16831 16360 16863 16868
* 51 16817
* 246 16817
+ 16870 16871
* 51 16820
* 2066 16820
+ 16873 16874
= 16875 1
+ 16817 16871
+ 16820 16874
= 16878 16864
= 16874 1
+ 1 16353
+ 16817 16881
+ 5 16370
+ 16820 16883
= 16884 1
+ 16548 16881
+ 51 16886
+ 16552 16883
+ 51 16888
= 16889 246
= 16888 1
+ 16345 16881
+ 1 16892
+ 369 16883
+ 5 16894
= 16895 8
spec 16581 16353 16582
refl 16893
law 16898
subst 16896 16892 16557 16897 16899
spec 16588 16881 16589
subst 16891 16893 16823 16900 16901
refl 16887
law 16903
subst 16890 16886 16823 16902 16904
spec 16866 16881 16867
subst 16885 16887 16824 16905 16906
* 1 16817
+ 16870 16908
* 5 16820
+ 16873 16910
= 16911 1
+ 16817 16908
+ 16820 16910
= 16914 16864
= 16910 1
+ 52 16630
+ 3887 16632
= 16918 1
+ 1 16630
+ 5 16632
= 16921 8
refl 16920
law 16923
subst 16922 16630 16353 16639 16924
+ 1 16632
= 16918 16926
refl 16917
law 16928
subst 16927 52 1 3905 16929
subst 16919 16920 16881 16925 16930
spec 3912 16548 3913
subst 16916 16917 16881 16931 16932
refl 16913
law 16934
subst 16915 16908 16881 16933 16935
+ 1 16910
= 16911 16937
= 16873 1
+ 6121 16671
+ 6121 16673
= 16941 1
+ 51 16671
+ 51 16673
= 16944 246
refl 16943
law 16946
subst 16945 16671 16548 16700 16947
= 16941 16704
refl 16940
law 16950
subst 16949 6121 51 6201 16951
subst 16942 16943 16817 16948 16952
spec 15244 16548 15245
subst 16939 16940 16817 16953 16954
refl 16909
law 16956
subst 16938 16870 16817 16955 16957
subst 16912 16913 16882 16936 16958
spec 2084 16817 2436
subst 16880 16909 16882 16959 16960
subst 16880 16882 16824 16907 16961
refl 16877
law 16963
subst 16879 16871 16824 16962 16964
+ 1 16874
= 16875 16966
refl 16872
law 16968
subst 16967 16870 16817 16955 16969
subst 16876 16877 16825 16965 16970
* 16819 1
+ 55 2082
= 16972 16973
spec 2085 246 2086
spec 16974 16817 16975
subst 16822 16872 16825 16971 16976
subst 16822 16825 16360 16869 16977
* 208 1
s 16979
* 16816 16980
* 16819 16350
= 16982 16972
= 16350 1
+ 16548 51
+ 16552 51
= 16986 1
+ 51 16345
+ 1 16988
spec 2742 16345 2744
+ 16345 51
+ 1 16991
+ 369 51
+ 5 16993
= 16994 8
= 16415 16751
spec 15 16345 1721
spec 16996 51 16997
refl 16992
law 16999
subst 16995 16991 16988 16998 17000
spec 16588 51 16589
subst 16987 16992 16989 17001 17002
subst 16987 16989 16817 16990 17003
s 16548
= 1 16986
+ 16548 0
s 17007
+ 16552 0
s 17009
= 17010 208
add0 16548
law 17012
refl 17008
law 17014
subst 17011 17007 16548 17013 17015
addS 16548 0
law 17017
subst 16987 17008 17005 17016 17018
refl 16985
law 17020
subst 17006 16985 17005 17019 17021
= 16350 208
= 16349 1
* 246 1
* 2066 5
= 17026 1
+ 55 16345
+ 1270 369
= 17029 16751
refl 17028
law 17031
subst 17030 55 1 3807 17032
spec 2084 1 2436
subst 17027 17028 16548 17033 17034
= 16349 64
refl 16979
law 17037
subst 17036 208 246 2460 17038
subst 17024 17025 16548 17035 17039
refl 16980
law 17041
subst 17023 16979 16548 17040 17042
subst 16984 17005 16985 17022 17043
subst 16984 16985 16817 17004 17044
refl 16981
law 17046
subst 16983 16980 16817 17045 17047
* 1 16350
= 16351 17049
s 208
= 5551 1
+ 246 51
+ 2066 51
= 17054 1
+ 51 2125
+ 51 2094
= 17057 246
refl 17056
law 17059
subst 17058 2125 246 2443 17060
spec 2728 51 15643
subst 17055 17056 16816 17061 17062
s 246
= 1 17054
+ 246 0
s 17066
+ 2066 0
s 17068
= 17069 208
add0 246
law 17071
refl 17067
law 17073
subst 17070 17066 246 17072 17074
addS 246 0
law 17076
subst 17055 17067 17064 17075 17077
refl 17053
law 17079
subst 17065 17053 17064 17078 17080
= 5551 208
refl 17051
law 17083
subst 17082 208 246 2460 17084
subst 17052 17064 17053 17081 17085
subst 17052 17053 16816 17063 17086
* 17051 16980
refl 17088
law 17089
subst 17050 17051 16816 17087 17090
subst 16352 16981 16818 17048 17091
subst 16352 16818 16360 16978 17092
subst 16352 16360 16363 16815 17093
subst 16348 208 5 10034 17094
mp 16341 16342 17095
intro 17096
mp 16338 1721 17097
intro 17098
gen 17099
mp 211 10027 17100
intro 17101
dne 17102
intro 17103
gen 17104
mp 377 16332 17105
intro 17106
spec 213 1 1721
mp 207 17108 8544
intro 17109
gen 17110
mp 368 17107 17111
intro 17112
imp 346 89
all 17114
= 11897 17
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 646 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
* 208 5
spec 330 17126 1721
spec 17125 17 17127
imp 654 89
all 17129
imp 17130 89
spec 17129 1 1721
imp 11904 654
* 411 1
+ 17134 5
= 17135 542
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 5036 17140
imp 17141 89
imp 17142 5045
all 17143
= 339 549
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 337 17149
imp 17150 89
= 549 348
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
imp 337 17156
imp 17157 89
imp 17151 17158
all 17159
all 17160
spec 359 127 1721
spec 17161 17 17162
spec 17144 5 17163
spec 17133 1 17164
mp 346 17165 1721
mp 355 17132 17166
intro 17167
mp 17131 1721 17168
intro 17169
gen 17170
mp 17115 17128 17171
intro 17172
dne 17173
gen 17174
gen 17175
gen 17176
mp 366 17113 17177
intro 17178
mp 345 1721 12043
intro 17180
dne 17181
mp 337 1721 17182
mp 343 1721 1721
intro 17184
intro 17185
mp 345 1721 17186
intro 17187
dne 17188
spec 494 1 1721
= 1 12056
subst 17191 339 142 1721 12064
subst 8276 339 348 12065 17192
mp 349 17190 17193
intro 17194
mp 496 1721 17195
intro 17196
gen 17197
mp 342 17189 17198
intro 17199
dne 17200
mp 352 17183 17201
intro 17202
intro 17203
gen 17204
gen 17205
gen 17206
gen 17207
mp 360 17179 17208
intro 17209
= 319 183
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 317 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 329 17220
all 17221
= 10039 0
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
imp 10038 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
ind 329
+ 58 0
= 17234 0
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 250 17239
imp 17240 89
spec 17230 0 1721
mp 250 1721 15613
* 208 0
+ 17244 0
= 17245 0
spec 17236 0 1721
* 6 0
+ 17248 0
= 17249 1
mul0 208
law 17251
add0 17244
law 17253
subst 17250 17244 0 17252 17254
mp 17246 17247 17255
intro 17256
mp 17238 17243 17257
intro 17258
mp 17241 17242 17259
intro 17260
mp 17232 17233 17261
+ 601 5
= 17263 313
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 1736 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
mp 323 1721 1721
intro 17274
intro 17275
mp 325 1721 17276
intro 17277
dne 17278
+ 4114 5
= 17280 591
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 10065 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
= 6 313
imp 17291 89
= 5246 591
imp 17293 89
all 17294
imp 17295 89
+ 601 183
= 17297 313
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
imp 17296 17302
imp 17303 89
spec 17288 6 1721
imp 2093 89
= 2620 5
imp 17307 89
all 17308
imp 17309 89
imp 17306 17310
imp 1756 17311
spec 225 6 1721
spec 17312 313 17313
mp 11280 17314 1721
mp 17292 17315 1721
mp 17296 1721 17316
+ 318 6
= 17318 183
spec 17299 1 1721
+ 598 183
= 17321 1
s 319
s 12086
= 17324 208
refl 17323
law 17326
subst 17325 319 17 1721 17327
addS 318 5
law 17329
subst 17322 17323 183 17328 17330
mp 17319 17320 17331
intro 17332
mp 17301 17317 17333
intro 17334
mp 17304 17305 17335
intro 17336
mp 17290 1721 17337
intro 17338
+ 601 0
= 17340 313
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 1957 17345
imp 17346 89
spec 17288 0 1721
spec 250 127 1721
mp 1957 1721 17349
* 313 208
+ 17351 0
= 17352 183
spec 17342 208 1721
+ 12505 0
= 17355 1
+ 318 313
= 12350 1
+ 64 1
+ 64 183
= 17359 17360
= 1 591
= 1 183
refl 6
law 17364
subst 17363 6 313 1721 17365
refl 313
law 17367
subst 17362 313 6 17366 17368
+ 58 6
refl 17370
law 17371
subst 17361 6 313 17369 17372
subst 17358 17318 183 17331 17373
mulS 313 1
law 17375
add0 17351
law 17377
subst 17356 17351 17357 17376 17378
subst 17356 17357 183 17374 17379
mp 17353 17354 17380
intro 17381
mp 17344 17350 17382
intro 17383
mp 17347 17348 17384
intro 17385
mp 17290 1721 17386
intro 17387
mp 17292 17339 17388
intro 17389
dne 17390
mp 17290 1721 17391
intro 17392
gen 17393
mp 322 17279 17394
intro 17395
dne 17396
intro 17397
mp 325 1721 12241
intro 17399
dne 17400
mp 317 17398 17401
mp 17273 1721 17402
intro 17403
gen 17404
mp 328 1721 17405
intro 17406
dne 17407
intro 17408
gen 17409
mp 17222 17262 17410
gen 17411
mp 331 17210 17412
intro 17413
= 8 313
imp 17415 89
all 17416
imp 17417 89
imp 17418 298
imp 259 17419
all 17420
imp 17421 302
imp 17422 89
imp 17423 89
imp 259 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 310 17429
all 17430
imp 793 298
imp 259 17432
all 17433
imp 17434 215
imp 17435 89
imp 17436 89
imp 259 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
ind 310
= 59 183
imp 17444 89
all 17445
imp 17446 89
imp 793 17447
imp 259 17448
all 17449
imp 117 89
imp 17450 17451
imp 17452 89
imp 17453 89
imp 250 17454
imp 17455 89
spec 17440 208 1721
= 246 0
imp 17458 89
all 17459
imp 17460 89
spec 196 0 1721
spec 8237 1 8238
spec 8236 0 17463
mp 259 17464 1721
mp 793 17465 1721
mp 17461 17462 17466
intro 17467
dne 17468
intro 17469
intro 17470
gen 17471
mp 17450 1721 17472
mp 117 17473 11879
intro 17474
mp 17453 17243 17475
intro 17476
mp 17456 17457 17477
intro 17478
mp 17442 17443 17479
= 8 591
imp 17481 89
all 17482
imp 17483 89
imp 17484 298
imp 259 17485
all 17486
imp 665 89
imp 17487 17488
imp 17489 89
imp 17490 89
imp 259 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
* 5 183
= 246 17497
imp 17498 89
all 17499
imp 17500 89
* 17 313
= 59 17502
imp 17503 89
all 17504
imp 17505 89
imp 17418 17506
imp 259 17507
all 17508
= 128 17497
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
imp 17509 17514
imp 17515 89
imp 17516 89
imp 17501 17517
imp 17518 89
spec 17494 16793 1721
spec 266 1 1721
spec 265 6 17521
mp 259 17522 1721
mp 1942 17523 1978
mp 17501 1721 17524
imp 17363 89
spec 10221 183 10222
imp 393 446
imp 259 17528
spec 17529 1 1721
mp 259 17530 1721
spec 281 17 7376
spec 224 183 12602
mp 17418 17533 1721
mp 17526 17534 1721
mp 317 17532 17535
mp 294 17531 17536
mp 298 17527 17537
mp 17506 1721 17538
intro 17539
= 64 17497
spec 17504 5 1721
= 2362 17502
subst 2185 1 183 1721 2187
* 1 313
= 318 17545
spec 66 183 1721
spec 17546 5 17547
subst 17543 183 1 17544 17548
mp 17541 17542 17549
intro 17550
mp 17506 1721 17551
intro 17552
mp 17526 17540 17553
intro 17554
dne 17555
intro 17556
intro 17557
gen 17558
mp 17509 1721 17559
= 8 17497
imp 17561 89
all 17562
imp 17563 89
spec 1868 1 1869
spec 12746 16793 17565
mp 136 17566 1721
spec 289 1 1721
spec 288 6 17568
mp 1942 17569 1978
mp 17564 17567 17570
mp 17513 17560 17571
intro 17572
mp 17516 17525 17573
intro 17574
mp 17519 17520 17575
intro 17576
intro 17577
mp 136 1721 1721
intro 17579
intro 17580
mp 303 1721 17581
intro 17582
dne 17583
mp 136 17578 17584
intro 17585
mp 301 1721 1721
intro 17587
intro 17588
mp 303 1721 17589
intro 17590
dne 17591
mp 301 17586 17592
intro 17593
mp 304 1721 1721
intro 17595
intro 17596
mp 306 1721 17597
intro 17598
dne 17599
mp 304 17594 17600
intro 17601
mp 306 1721 11246
intro 17603
dne 17604
mp 259 17602 17605
intro 17606
mp 307 17607 1721
mp 17496 1721 17608
intro 17609
gen 17610
mp 309 1721 17611
intro 17612
dne 17613
intro 17614
gen 17615
mp 17431 17480 17616
gen 17617
mp 312 17414 17618
intro 17619
+ 6603 1
= 17621 69
imp 17622 89
all 17623
imp 17624 89
= 25 6603
imp 17626 89
all 17627
imp 17628 89
= 128 14009
imp 17630 89
all 17631
imp 17632 89
+ 14009 1
= 17634 5
imp 17635 89
all 17636
imp 17637 89
imp 17638 136
imp 17633 17639
spec 12747 3887 12748
spec 17640 59 17641
= 5 3887
spec 12605 3887 12606
= 1 6603
refl 3887
law 17646
subst 17645 3887 5 13260 17647
mp 17643 17644 17648
mp 17629 17642 17649
= 17634 163
imp 17651 89
all 17652
imp 17653 89
imp 259 17654
imp 1938 17655
= 162 960
imp 17657 89
all 17658
imp 17659 89
imp 123 17660
imp 12780 17661
all 17662
= 7833 163
imp 17664 89
all 17665
imp 17666 89
imp 123 17667
imp 8275 17668
all 17669
all 17670
spec 172 5 1721
spec 17671 5 17672
spec 17663 51 17673
spec 17656 1 17674
mp 7276 17675 7298
mp 259 17676 1721
mp 17625 17650 17677
intro 17678
gen 17679
gen 17680
mp 290 17620 17681
intro 17682
+ 2023 1
= 17684 2094
imp 17685 89
all 17686
imp 17687 89
= 3846 18
imp 17689 89
all 17690
imp 17691 89
imp 17692 12744
all 17693
spec 181 5 1721
spec 17694 1 17695
spec 179 51 17696
= 184 2094
imp 17698 89
all 17699
imp 17700 89
= 17684 183
imp 17702 89
all 17703
imp 17704 89
+ 2025 1
= 17706 313
imp 17707 89
all 17708
imp 17709 89
= 17706 5
imp 17711 89
all 17712
imp 17713 89
imp 1756 17714
imp 17710 17715
+ 3670 1
= 17717 17
imp 17718 89
all 17719
imp 17720 89
= 17717 5
imp 17722 89
all 17723
imp 17724 89
imp 123 17725
imp 17721 17726
all 17727
spec 140 2094 1721
spec 17728 6 17729
spec 17716 2125 17730
= 2094 6
imp 2099 17714
spec 125 2094 1721
spec 17733 6 17734
subst 17363 6 2066 2116 17365
subst 2099 2066 6 17736 2097
mp 17732 17735 17737
mp 17705 17731 17738
= 7 2094
imp 17740 89
all 17741
imp 17742 89
imp 201 1756
imp 2480 17744
spec 2777 208 2778
spec 17745 2125 17746
mp 188 17747 1721
= 208 2125
imp 2441 201
spec 125 208 1721
spec 17750 2125 17751
subst 2444 2125 246 2443 2458
subst 2441 246 2125 17753 2460
mp 17749 17752 17754
mp 17743 17748 17755
mp 17701 17739 17756
mp 17688 17697 17757
intro 17758
gen 17759
gen 17760
mp 283 17683 17761
intro 17762
= 962 378
imp 17764 89
all 17765
imp 17766 89
* 127 64
= 17768 69
spec 17765 64 1721
* 142 1999
= 17771 1
* 268 5
* 960 17
= 17774 2362
refl 17773
law 17776
subst 17775 268 17 1721 17777
= 1 17774
spec 7207 5 7208
subst 17779 17773 17768 17780 17777
subst 17772 17773 69 17778 17781
mp 17769 17770 17782
intro 17783
mp 17767 1721 17784
intro 17785
gen 17786
mp 271 1721 17787
intro 17788
dne 17789
intro 17790
gen 17791
gen 17792
gen 17793
mp 280 17763 17794
intro 17795
+ 6121 1
= 17797 69
imp 17798 89
all 17799
imp 17800 89
= 246 6121
imp 17802 89
all 17803
imp 17804 89
= 17797 5
imp 17806 89
all 17807
imp 17808 89
imp 17809 259
imp 17805 17810
spec 8237 6121 8238
spec 17811 59 17812
= 51 6121
= 51 1
imp 17815 259
spec 125 51 1721
spec 17816 6121 17817
= 1 6121
refl 6121
law 17820
subst 17819 6121 51 6201 17821
mp 17814 17818 17822
mp 17805 17813 17823
= 17797 163
imp 17825 89
all 17826
imp 17827 89
imp 259 17828
imp 523 17829
= 1958 960
imp 17831 89
all 17832
imp 17833 89
imp 123 17834
imp 389 17835
all 17836
spec 1973 5 1974
spec 17837 51 17838
spec 17830 1 17839
mp 255 17840 1721
mp 259 17841 1721
mp 17801 17824 17842
intro 17843
intro 17844
gen 17845
gen 17846
mp 267 17796 17847
intro 17848
gen 8566
mp 251 17849 17850
intro 17851
imp 132 89
= 236 235
= 235 7057
imp 17855 7428
imp 1249 17856
= 7057 236
imp 17858 1071
imp 12744 17859
all 17860
spec 241 5 1721
spec 17861 17 17862
spec 17857 1 17863
imp 17488 393
spec 221 17 1721
spec 17865 5 17866
mp 17853 17867 1721
mp 405 17864 17868
* 127 6
= 1 17870
refl 235
law 17872
subst 17871 235 236 1721 17873
mp 17854 17869 17874
subst 869 5 17 17875 2195
mp 37 1721 17876
intro 17877
= 7057 235
imp 17879 4126
imp 147 17880
* 142 208
= 17882 236
imp 17883 8054
imp 1861 17884
all 17885
spec 241 17 1721
spec 17886 5 17887
spec 17881 1 17888
mp 132 17889 1721
mp 237 17890 1721
mp 37 1721 17891
intro 17892
mp 17853 17878 17893
intro 17894
dne 17895
intro 17896
gen 17897
gen 17898
gen 17899
mp 245 17852 17900
intro 17901
= 16793 0
= 142 143
= 1 13397
refl 2663
law 17906
subst 17905 2663 127 7778 17907
subst 17904 0 1 2188 17908
subst 4127 128 17 1721 17909
intro 17910
= 17359 0
= 13847 0
imp 17913 206
spec 233 64 1721
spec 17914 1 17915
+ 1999 5
= 17917 1
= 1 17497
mulS 1 5
law 17920
refl 16793
law 17922
subst 17919 16793 17359 17921 17923
subst 17918 16793 0 1721 17924
mp 17912 17916 17925
mp 206 17911 17926
intro 17927
+ 17870 16793
+ 17870 0
= 17929 17930
+ 1 17497
= 17932 2446
= 17497 0
imp 17933 17934
+ 1 17502
= 17936 13
= 17502 5
imp 17937 17938
all 17939
spec 46 16793 1721
spec 17940 0 17941
spec 17935 17870 17942
* 142 183
+ 17944 17497
= 17945 1
* 128 6
* 3793 183
= 17948 1
* 17 6
* 127 183
= 17951 1
+ 17944 0
= 1 17953
add0 17870
law 17955
refl 17930
law 17957
subst 17954 17930 17870 17956 17958
= 1 17944
refl 17870
law 17961
subst 17960 17870 17950 1721 17962
subst 17952 17870 17930 17959 17963
* 1 183
= 17948 17965
refl 17947
law 17967
subst 17966 128 17 1721 17968
subst 17949 17950 17930 17964 17969
+ 64 2370
+ 1 17971
= 1 17948
* 2028 2066
+ 5 142
* 17975 2008
= 17976 1
+ 1 64
+ 17978 2370
+ 15857 1
+ 5 13847
= 17980 17981
spec 22 64 13186
spec 17982 2370 17983
* 1 2066
* 127 2066
+ 17985 17986
* 5 2008
* 142 2008
+ 17988 17989
= 17990 1
+ 17978 17986
+ 15857 17989
= 17993 17980
= 17989 1
+ 127 2369
spec 3674 2369 3675
+ 14009 163
+ 6639 161
= 17999 1
+ 127 163
+ 142 161
= 18002 143
refl 18001
law 18004
subst 18003 163 2369 7101 18005
= 17999 16141
spec 53 127 1721
refl 17998
law 18009
subst 18007 14009 127 18008 18010
subst 18000 18001 17996 18006 18011
* 142 246
+ 6639 962
= 18013 18014
spec 15927 51 15928
spec 18015 5 18016
subst 17995 17998 17996 18012 18017
subst 17995 17996 2370 17997 18018
refl 17992
law 18020
subst 17994 17986 2370 18019 18021
+ 1 17989
= 17990 18023
= 17988 1
+ 52 64
+ 3887 1999
+ 1 1999
= 18027 18028
refl 18026
law 18030
subst 18029 52 1 3905 18031
spec 3912 5 3913
subst 18025 18026 17978 18032 18033
refl 17987
law 18035
subst 18024 17985 17978 18034 18036
subst 17991 17992 17979 18022 18037
* 17975 1
+ 59 962
= 18039 18040
spec 79 127 6502
spec 18041 2066 18042
subst 17977 17987 17979 18038 18043
subst 17977 17979 17972 17984 18044
* 2028 6
* 17975 183
= 18047 18039
refl 18046
law 18049
subst 18048 6 2066 2116 18050
spec 3674 1 3675
subst 17966 128 2028 18052 17968
subst 17949 18046 17974 18051 18053
subst 17949 17974 17972 18045 18054
subst 17973 17947 17972 18055 17968
+ 2370 17978
+ 1192 142
+ 18058 15857
= 18059 1
+ 64 127
+ 1 18061
+ 2369 18062
+ 1999 142
+ 5 18064
+ 1192 18065
= 18066 1
+ 2369 18061
+ 1 18068
+ 1192 18064
+ 5 18070
= 18071 8
+ 1192 13847
+ 1999 2379
= 18073 18074
spec 16033 64 16034
spec 18075 127 18076
refl 18069
law 18078
subst 18072 18068 17971 18077 18079
spec 16033 1 16034
spec 2381 18061 18081
subst 18067 18069 17972 18080 18082
+ 127 17978
+ 2369 18084
+ 142 15857
+ 1192 18086
= 18087 2379
= 18086 1
+ 127 64
+ 1 18090
+ 142 1999
+ 5 18092
= 18093 8
spec 3674 64 3675
refl 18091
law 18096
subst 18094 18090 18061 18095 18097
spec 3828 64 13621
subst 18089 18091 18062 18098 18099
refl 18085
law 18101
subst 18088 18084 18062 18100 18102
+ 18058 1
+ 1192 143
= 18104 18105
+ 6429 5
+ 18107 1
= 18108 16030
all 18109
spec 23 2369 1721
spec 18110 127 18111
spec 18106 17978 18112
subst 18060 18085 18063 18103 18113
subst 18060 18063 17972 18083 18114
+ 2370 16793
+ 18058 17497
= 18117 18104
= 17497 1
= 17497 59
subst 18120 6 2066 2116 17923
subst 18119 17985 17978 18034 18121
refl 18116
law 18123
subst 18118 16793 17978 18122 18124
= 17945 17932
= 17944 1
= 17944 962
subst 18128 6 2066 2116 17962
subst 18127 17986 2370 18019 18129
refl 17929
law 18131
subst 18126 17870 2370 18130 18132
subst 17946 18116 18057 18125 18133
subst 17946 18057 17972 18115 18134
subst 17946 17972 17947 18056 18135
subst 17946 17947 17930 17970 18136
mp 17931 17943 18137
mp 17903 17928 18138
mp 4126 1721 18139
intro 18140
gen 18141
mp 131 1721 18142
intro 18143
dne 18144
intro 18145
intro 18146
gen 18147
gen 18148
gen 18149
mp 242 17902 18150
intro 18151
+ 5 208
= 18153 0
= 208 0
imp 18154 18155
imp 232 18156
all 18157
= 2446 0
imp 18159 8524
ind 232
mp 18160 18161 8540
= 9 0
nz 8
law 18164
s 18
= 18166 1
+ 17 6
= 1 18168
addS 5 1
law 18170
refl 18153
law 18172
subst 18169 18153 9 18171 18173
subst 18167 18153 0 1721 18174
mp 18163 18165 18175
intro 18176
dne 18177
intro 18178
intro 18179
gen 18180
mp 18158 18162 18181
gen 18182
mp 234 18152 18183
intro 18184
spec 2777 1 2778
spec 1758 5 18186
spec 5534 1 5535
mp 123 18188 1721
mp 202 18189 1721
mp 201 18187 18190
mp 219 18191 1721
mp 6249 6250 18192
intro 18193
dne 18194
intro 18195
intro 18196
gen 18197
gen 18198
mp 230 18185 18199
intro 18200
mp 207 17108 1721
spec 1772 1 1721
+ 591 5
= 18204 1
= 1 148
refl 150
law 18207
subst 18206 150 17 1721 18208
subst 849 17 150 18209 4136
= 18204 143
+ 51 2028
+ 127 208
+ 142 6
= 1 18214
= 18214 1
+ 142 2066
= 18217 1
+ 51 3793
= 18219 246
refl 2724
law 18221
subst 18220 128 2028 18052 18222
spec 3726 1 3732
subst 18218 2724 18212 18223 18224
= 18214 143
refl 18213
law 18227
subst 18226 208 246 2460 18228
subst 18216 3824 18212 18225 18229
subst 18215 18213 18212 18230 18228
+ 3822 5
= 18232 1
+ 3822 1
= 18234 3725
spec 2729 127 2730
spec 18235 1 18236
subst 18233 2724 18212 18223 18237
= 18204 13
refl 695
law 18240
subst 18239 313 2713 14172 18241
subst 18205 2723 18212 18238 18242
subst 18205 18212 18213 18231 18243
subst 18211 208 5 10034 18244
subst 18205 150 17 18210 18245
mp 1749 18203 18246
intro 18247
mp 1774 1721 18248
intro 18249
gen 18250
mp 211 18202 18251
intro 18252
dne 18253
mp 1752 1721 18254
intro 18255
= 127 128
= 1 2663
refl 2102
law 18259
subst 18258 2102 17 2667 18260
subst 18257 0 1 2188 18261
subst 1898 25 5 1721 18262
mp 37 1721 18263
intro 18264
dne 18265
mp 1752 1721 18266
intro 18267
mp 207 18256 18268
intro 18269
dne 18270
mp 1752 1721 18271
intro 18272
gen 18273
mp 122 1721 18274
intro 18275
dne 18276
intro 18277
intro 18278
gen 18279
gen 18280
mp 226 18201 18281
intro 18282
imp 201 89
imp 18284 2693
all 18285
imp 221 18286
all 18287
imp 112 89
imp 18289 793
all 18290
ind 221
mp 112 1721 2197
intro 18293
dne 18294
intro 18295
gen 18296
mp 18291 18292 18297
spec 189 17 1763
spec 17865 1 1721
spec 2834 1 2835
mp 136 18301 1721
subst 2638 208 5 10034 18302
mp 1752 1721 18303
intro 18304
mp 302 18300 18305
mp 294 18299 18306
subst 17484 208 5 10034 18307
mp 2697 1721 18308
intro 18309
gen 18310
mp 211 18202 18311
intro 18312
dne 18313
mp 2693 1721 18314
intro 18315
spec 112 6 1721
subst 17418 0 1 2188 18317
mp 2693 1721 18318
intro 18319
mp 207 18316 18320
intro 18321
dne 18322
intro 18323
gen 18324
intro 18325
gen 18326
mp 18288 18298 18327
mp 222 18283 18328
intro 18329
imp 18155 89
= 6 208
imp 18332 89
all 18333
imp 18334 89
imp 18331 18335
imp 213 18336
all 18337
imp 8524 89
= 0 208
imp 18340 89
all 18341
imp 18342 89
imp 18339 18343
ind 213
mp 8524 1721 2169
intro 18346
dne 18347
intro 18348
mp 18344 18345 18349
= 208 208
spec 18333 1 1721
refl 208
law 18353
mp 18351 18352 18354
intro 18355
intro 18356
intro 18357
gen 18358
mp 18338 18350 18359
mp 214 18330 18360
intro 18361
mp 201 18187 1721
spec 125 1 1721
spec 124 5 18364
subst 869 5 1 1721 2195
mp 2185 18365 18366
mp 219 18363 18367
mp 6249 6250 18368
intro 18369
intro 18370
gen 18371
gen 18372
mp 205 18362 18373
intro 18374
nz 1
law 18376
= 18153 2100
+ 1 6
= 18379 2446
= 6 0
imp 18380 18381
= 2703 13
= 183 5
imp 18383 18384
all 18385
spec 46 208 1721
spec 18386 0 18387
spec 18382 5 18388
= 18168 1
= 1 2102
refl 2100
law 18392
subst 18391 2100 5 2106 18393
subst 15624 5 2100 18394 1721
+ 17 2066
= 18396 1
spec 3661 1 3667
subst 18397 2727 15621 15631 18398
= 18168 25
subst 18400 208 246 2460 18173
subst 18390 2741 15621 18399 18401
subst 18390 15621 7 15641 18402
subst 18390 7 2100 18395 18403
mp 18378 18389 18404
mp 18155 18377 18405
mp 89 1721 18406
intro 18407
gen 18408
mp 194 1721 18409
intro 18410
dne 18411
intro 18412
gen 18413
mp 197 18375 18414
intro 18415
spec 2478 1 1721
= 2709 208
= 1 150
refl 25
law 18420
subst 18419 25 5 1721 18421
subst 869 5 25 18422 2195
s 25
= 1 3648
= 3648 1
+ 42 51
= 3655 1
+ 1 2023
= 3669 8
refl 18429
law 18431
subst 18430 2023 2008 2031 18432
+ 3651 1
= 18434 3663
spec 22 17 13186
spec 18435 51 18436
subst 18428 18429 2740 18433 18437
subst 18428 2740 2708 2745 18438
s 42
= 1 3655
+ 42 0
s 18442
= 3693 208
add0 42
law 18445
refl 18443
law 18447
subst 18444 18442 42 18446 18448
addS 42 0
law 18450
subst 18428 18443 18440 18449 18451
refl 18427
law 18453
subst 18441 18427 18440 18452 18454
= 3648 208
refl 18424
law 18457
subst 18456 25 42 2719 18458
subst 18426 18440 18427 18455 18459
subst 18426 18427 2708 18439 18460
subst 18425 18424 2708 18461 18458
subst 2711 2708 18424 18462 2738
subst 18418 25 5 18423 18463
mp 185 18417 18464
intro 18465
mp 2480 1721 18466
intro 18467
gen 18468
mp 122 1721 18469
intro 18470
dne 18471
intro 18472
gen 18473
gen 18474
mp 191 18416 18475
intro 18476
spec 145 1 1721
+ 128 5
= 18479 18
= 3846 128
= 3793 127
imp 18481 18482
= 10795 8
= 10794 5
imp 18484 18485
all 18486
spec 40 128 1721
spec 18487 17 18488
spec 18483 5 18489
+ 3793 17
= 18491 1
+ 1 3651
+ 148 5
= 1 18494
= 18494 1
+ 3656 5
= 18497 1
+ 5 2028
spec 32 127 13478
+ 17 3793
= 18501 25
refl 3663
law 18503
subst 18502 128 2028 18052 18504
spec 3682 1 3686
subst 18498 3663 18499 18505 18506
subst 18498 18499 18493 18500 18507
= 18494 13
refl 174
law 18510
subst 18509 150 3651 3709 18511
subst 18496 18434 18493 18508 18512
subst 18495 174 18493 18513 18511
+ 2028 5
+ 17975 17
= 18516 1
+ 1 150
+ 5 148
= 18519 8
refl 18518
law 18521
subst 18520 150 3651 3709 18522
+ 17975 1
= 18524 3827
spec 22 127 13186
spec 18525 5 18526
subst 18517 18518 18493 18523 18527
= 18491 42
refl 18479
law 18530
subst 18529 128 2028 18052 18531
subst 18492 18515 18493 18528 18532
subst 18492 18493 174 18514 18533
subst 18492 174 18 1721 18534
mp 18480 18490 18535
mp 129 18478 18536
intro 18537
mp 147 1721 18538
intro 18539
gen 18540
mp 177 1721 18541
intro 18542
dne 18543
intro 18544
gen 18545
gen 18546
gen 18547
mp 182 18477 18548
intro 18549
+ 6380 1
= 18551 161
imp 18552 89
all 18553
imp 18554 89
+ 6391 1
= 18556 6380
imp 18557 89
all 18558
imp 18559 89
+ 2369 962
+ 6380 18561
= 18562 161
spec 18558 18561 1721
+ 1192 64
+ 6391 18565
= 18566 2091
= 1 13037
refl 505
law 18569
subst 18568 505 142 1721 18570
subst 7845 142 505 18571 8391
* 13037 5
+ 1192 18573
+ 6391 18574
* 13037 1
= 18575 18576
= 1 3793
refl 128
law 18579
subst 18578 128 17 1721 18580
subst 849 17 128 18581 4136
= 18575 1
+ 3774 6468
+ 64 18584
* 505 128
* 13037 3793
= 1 18587
= 18587 1
* 6490 2028
+ 17 542
* 18591 17975
= 18592 1
+ 64 2369
+ 3774 6429
+ 18594 18595
+ 1999 1192
+ 9173 6769
+ 18597 18598
= 18599 1
+ 2369 18595
+ 64 18601
+ 1192 18598
+ 1999 18603
= 18604 13847
+ 1192 13118
+ 9173 2379
= 18606 18607
spec 16033 3774 16034
spec 18608 6429 18609
refl 18602
law 18611
subst 18605 18601 18584 18610 18612
+ 18597 1
= 18614 18074
spec 13956 2369 13957
spec 18615 18595 18616
subst 18600 18602 18585 18613 18617
* 5 2028
* 394 2028
+ 18619 18620
* 17 17975
* 542 17975
+ 18622 18623
= 18624 1
+ 18594 18620
+ 18597 18623
= 18627 18614
= 18623 1
+ 929 6380
+ 6916 6391
= 18631 1
+ 3774 6380
+ 9173 6391
= 18634 13118
spec 13682 127 13683
refl 18633
law 18637
subst 18635 6380 6429 18636 18638
+ 1 6391
= 18631 18640
refl 18630
law 18642
subst 18641 929 3774 13684 18643
subst 18632 18633 18595 18639 18644
* 542 8
+ 6916 2892
= 18646 18647
spec 10546 1 10547
spec 18648 127 18649
subst 18629 18630 18595 18645 18650
refl 18626
law 18652
subst 18628 18620 18595 18651 18653
+ 1 18623
= 18624 18655
= 18622 1
+ 59 2369
+ 69 1192
= 18659 15879
refl 18658
law 18661
subst 18660 59 64 15161 18662
spec 13251 1 13252
spec 72 127 18664
subst 18657 18658 18594 18663 18665
refl 18621
law 18667
subst 18656 18619 18594 18666 18668
subst 18625 18626 18596 18654 18669
* 18591 1
+ 70 2892
= 18671 18672
* 150 1
+ 268 59
= 18674 18675
all 18676
spec 80 5 1721
spec 18677 394 18678
spec 18673 2028 18679
subst 18593 18621 18596 18670 18680
subst 18593 18596 18585 18618 18681
* 6490 128
* 18591 3793
= 18684 18671
refl 18683
law 18686
subst 18685 128 2028 18052 18687
* 1 3793
= 18587 18689
spec 9525 5 9526
refl 18586
law 18692
subst 18690 505 6490 18691 18693
subst 18589 18683 18590 18688 18694
subst 18589 18590 18585 18682 18695
subst 18588 18586 18585 18696 18693
+ 3774 2369
+ 64 18698
+ 6429 18699
+ 9173 1192
+ 1999 18701
+ 6769 18702
= 18703 1
+ 6429 18698
+ 64 18705
+ 6769 18701
+ 1999 18707
= 18708 13847
= 18707 1
+ 3774 6435
+ 6769 1192
+ 9173 18712
= 18713 13118
+ 6769 1
+ 1 6769
= 18715 18716
spec 15 6429 1721
spec 18717 2369 18718
refl 18711
law 18720
subst 18714 6435 6468 18719 18721
+ 6769 13118
+ 9173 18715
= 18723 18724
+ 6866 8
+ 6866 1
+ 5 18727
= 18726 18728
all 18729
spec 34 6429 1721
spec 18730 3774 18731
spec 18725 2369 18732
subst 18710 18711 18584 18722 18733
refl 18706
law 18735
subst 18709 18705 18584 18734 18736
+ 6769 13847
+ 1999 18715
= 18738 18739
spec 18730 64 18731
spec 18740 18698 18741
subst 18704 18706 18585 18737 18742
* 505 1
+ 2369 18744
+ 6429 18745
+ 6769 18574
= 18747 18715
= 18574 1
+ 64 3774
+ 2369 18750
+ 1999 9173
+ 1192 18752
= 18753 1
+ 2369 3774
+ 64 18755
+ 1192 9173
+ 1999 18757
= 18758 13847
spec 15880 3774 15881
refl 18756
law 18761
subst 18759 18755 18698 18760 18762
spec 18075 3774 18076
subst 18754 18756 18699 18763 18764
= 18574 2379
= 18573 1
* 18591 5
= 18768 1
+ 69 6916
= 18770 1
+ 64 929
+ 1999 6916
= 18773 13847
refl 18772
law 18775
subst 18774 929 3774 13684 18776
= 18770 10515
refl 6500
law 18779
subst 18778 59 64 15161 18780
subst 18771 18772 18750 18777 18781
spec 18673 1 18679
subst 18769 6500 18750 18782 18783
= 18573 64
refl 18744
law 18786
subst 18785 505 6490 18691 18787
subst 18767 6499 18750 18784 18788
refl 18745
law 18790
subst 18766 18744 18750 18789 18791
subst 18749 18751 18699 18765 18792
refl 18746
law 18794
subst 18748 18745 18699 18793 18795
+ 1 18574
= 18575 18797
+ 6380 18745
refl 18799
law 18800
subst 18798 6380 6429 18636 18801
subst 18583 18746 18700 18796 18802
subst 18583 18700 18585 18743 18803
subst 18583 18585 18586 18697 18804
subst 18577 128 17 18582 18805
subst 18567 505 142 18572 18806
mp 18563 18564 18807
intro 18808
mp 18560 1721 18809
intro 18810
gen 18811
mp 131 1721 18812
intro 18813
dne 18814
mp 18555 1721 18815
intro 18816
gen 18817
mp 146 1721 18818
intro 18819
dne 18820
intro 18821
intro 18822
gen 18823
gen 18824
gen 18825
gen 18826
mp 173 18550 18827
intro 18828
+ 3634 1
= 18830 148
imp 18831 89
all 18832
imp 18833 89
+ 1562 1
= 18835 3634
imp 18836 89
all 18837
imp 18838 89
+ 3634 8
= 18840 148
spec 18837 8 1721
+ 1562 18
= 18843 2028
+ 13037 1
= 18843 18845
= 18843 1
+ 5 3755
+ 1 18848
+ 505 128
+ 13037 3793
= 1 18851
= 18851 1
+ 6490 2028
+ 18591 17975
= 18855 1
+ 1 3755
+ 5 18857
spec 32 3755 13478
+ 394 2028
+ 5 18860
+ 542 17975
+ 17 18862
= 18863 25
= 18862 1
+ 1 3634
+ 5 1562
= 18867 8
spec 9525 127 9526
refl 18866
law 18870
subst 18868 3634 3755 18869 18871
+ 549 8
+ 5 2765
= 18873 18874
all 18875
spec 34 394 1721
spec 18876 1 18877
spec 9414 127 18878
subst 18865 18866 18857 18872 18879
refl 18861
law 18881
subst 18864 18860 18857 18880 18882
+ 18591 1
+ 17 2756
= 18884 18885
spec 3684 394 3685
spec 18886 2028 18887
subst 18856 18861 18858 18883 18888
subst 18856 18858 18849 18859 18889
+ 6490 128
+ 18591 3793
= 18892 18884
refl 18891
law 18894
subst 18893 128 2028 18052 18895
+ 1 3793
= 18851 18897
refl 18850
law 18899
subst 18898 505 6490 18691 18900
subst 18853 18891 18854 18896 18901
subst 18853 18854 18849 18890 18902
subst 18852 18850 18849 18903 18900
+ 3755 13
+ 142 542
+ 18906 9863
= 18907 1
+ 1 6490
+ 127 18909
+ 5 18591
+ 142 18911
= 18912 1
+ 127 6490
+ 1 18914
+ 142 18591
+ 5 18916
= 18917 8
+ 142 25
= 18919 3681
spec 3730 5 3731
spec 18920 394 18921
refl 18915
law 18923
subst 18918 18914 18848 18922 18924
spec 3828 6490 13621
subst 18913 18915 18849 18925 18926
+ 394 13
+ 127 18928
+ 542 9863
+ 142 18930
= 18931 143
= 18930 1
+ 1 505
+ 5 13037
= 18935 8
refl 18934
law 18937
subst 18936 505 6490 18691 18938
spec 9414 5 18878
subst 18933 18934 18909 18939 18940
refl 18929
law 18942
subst 18932 18928 18909 18941 18943
+ 18906 1
+ 142 2756
= 18945 18946
= 10275 3727
all 18948
spec 23 127 1721
spec 18949 394 18950
spec 18947 13 18951
subst 18908 18929 18910 18944 18952
subst 18908 18910 18849 18927 18953
+ 3755 8
+ 18906 18
= 18956 18945
refl 18955
law 18958
subst 18957 8 13 9879 18959
+ 1 18
= 18843 18961
refl 18840
law 18963
subst 18962 3634 3755 18869 18964
subst 18847 18955 18905 18960 18965
subst 18847 18905 18849 18954 18966
subst 18847 18849 18850 18904 18967
subst 18846 128 17 18582 18968
subst 18844 505 142 18572 18969
mp 18841 18842 18970
intro 18971
mp 18839 1721 18972
intro 18973
gen 18974
mp 131 1721 18975
intro 18976
dne 18977
mp 18834 1721 18978
intro 18979
gen 18980
mp 146 1721 18981
intro 18982
dne 18983
intro 18984
intro 18985
gen 18986
gen 18987
gen 18988
gen 18989
mp 160 18829 18990
intro 18991
= 3826 17
spec 8273 8 1721
+ 394 18
= 18995 1
= 18995 13
= 1 10794
subst 18998 3793 127 1721 10920
subst 6519 127 3793 18999 6529
+ 1 17975
+ 10794 5
= 1 19002
= 19002 1
+ 11082 5
= 19005 1
+ 5 3673
spec 32 142 13478
+ 17 505
= 19009 25
refl 3827
law 19011
subst 19010 143 3673 6507 19012
+ 11082 1
+ 17 1644
= 19014 19015
spec 3684 142 3685
spec 19016 1 19017
subst 19006 3827 19007 19013 19018
subst 19006 19007 19001 19008 19019
= 19002 13
spec 3837 5 3838
refl 3846
law 19023
subst 19021 3793 17975 19022 19024
subst 19004 18524 19001 19020 19025
subst 19003 3846 19001 19026 19024
+ 142 13
+ 394 9863
= 19029 1
+ 5 10794
= 19031 8
refl 18897
law 19033
subst 19032 3793 17975 19022 19034
spec 9415 1 9416
spec 3729 5 19036
subst 19030 18897 19001 19035 19037
= 18995 1644
refl 3826
law 19040
subst 19039 8 13 9879 19041
subst 18996 19028 19001 19038 19042
subst 18996 19001 3846 19027 19043
subst 18997 3793 127 19000 19044
subst 18996 128 17 18582 19045
mp 18993 18994 19046
intro 19047
mp 8275 1721 19048
intro 19049
gen 19050
mp 131 1721 19051
intro 19052
dne 19053
mp 12744 1721 19054
intro 19055
gen 19056
mp 131 1721 19057
intro 19058
dne 19059
intro 19060
intro 19061
gen 19062
gen 19063
gen 19064
mp 141 18992 19065
intro 19066
spec 121 0 1721
= 2102 1
subst 19069 5 1 1721 2106
mp 10180 19068 19070
intro 19071
intro 19072
gen 19073
gen 19074
mp 126 19067 19075
intro 19076
= 2125 208
spec 115 51 1721
= 1 6
subst 19080 208 246 2460 18354
subst 2445 246 208 19081 2443
mp 19078 19079 19082
intro 19083
gen 19084
mp 118 19077 19085
intro 19086
spec 110 1 1721
mp 3 19088 7980
intro 19089
gen 19090
mp 113 19087 19091
intro 19092
= 2446 1
spec 105 0 1721
mp 19094 19095 2450
intro 19096
gen 19097
mp 108 19093 19098
intro 19099
* 1 0
= 19101 0
spec 100 0 1721
mul0 1
law 19104
mp 19102 19103 19105
intro 19106
gen 19107
mp 103 19100 19108
intro 19109
spec 95 1 1721
mp 56 19111 3807
intro 19112
gen 19113
mp 98 19110 19114
intro 19115
spec 90 51 1721
mp 53 19117 3905
intro 19118
gen 19119
mp 93 19116 19120
intro 19121
* 69 208
* 17 236
= 19123 19124
imp 84 19125
all 19126
* 59 0
* 5 19101
= 19128 19129
ind 84
* 69 0
= 19132 1
= 7766 70
= 1 8526
refl 19101
law 19136
subst 19135 19101 0 19105 19137
refl 8526
law 19139
subst 19134 0 19101 19138 19140
= 1 7766
mul0 5
law 19143
subst 19142 8526 0 19144 19140
subst 2160 8526 19129 19141 19145
mul0 59
law 19147
subst 19133 0 19129 19146 19148
mp 19130 19131 19149
* 378 6
= 19151 1
+ 82 69
* 378 5
+ 19154 378
= 19155 1
+ 83 69
+ 16274 378
= 19158 1
+ 59 5
* 17 19160
+ 69 17
* 127 19162
= 19163 268
= 1 17950
mulS 5 1
law 19166
refl 236
law 19168
subst 19165 236 19160 19167 19169
refl 19161
law 19171
subst 19164 19160 236 19170 19172
= 1 19163
* 127 834
+ 16274 268
= 19175 19176
spec 14021 59 14022
spec 19177 5 19178
subst 19174 19161 19157 19179 19172
subst 19159 19161 19124 19173 19180
= 19155 15437
refl 19153
law 19183
subst 19182 82 83 1721 19184
subst 19156 19157 19124 19181 19185
mulS 69 1
law 19187
subst 19152 19153 19124 19186 19188
intro 19189
gen 19190
mp 19127 19150 19191
gen 19192
gen 19193
mp 87 19122 19194
intro 19195
* 10236 5
= 19197 1
* 1 18
* 5 10236
= 19200 1
+ 2362 64
+ 2369 1999
= 19203 1
+ 70 64
+ 163 1999
= 19206 7726
spec 66 1 1721
spec 65 5 19208
refl 19205
law 19210
subst 19207 64 59 19209 19211
= 19203 18028
spec 65 17 19208
refl 19202
law 19215
subst 19213 2362 70 19214 19216
subst 19204 19205 77 19212 19217
spec 3896 5 3898
subst 19201 19202 77 19218 19219
* 10236 1
* 1 10236
= 19221 19222
spec 66 18 1721
spec 19223 1 19224
subst 19198 19199 77 19220 19225
gen 19226
gen 19227
gen 19228
mp 81 19196 19229
intro 19230
* 17 18153
+ 69 235
= 19232 19233
imp 72 19234
all 19235
* 5 2446
+ 59 8526
= 19237 19238
ind 72
* 17 2100
= 19241 1
= 69 1
+ 59 0
+ 69 0
= 19245 834
refl 19244
law 19247
subst 19246 0 8526 19145 19248
= 1 19245
add0 59
law 19251
subst 19250 19244 59 19252 19248
subst 19243 19244 19238 19249 19253
= 19241 70
refl 19237
law 19256
subst 19255 2446 1 2450 19257
subst 19242 59 19238 19254 19258
mp 19239 19240 19259
* 127 18168
= 19261 1
* 17 9
* 127 18166
= 19264 1
+ 68 17
* 127 18
+ 19267 127
= 19268 1
+ 71 17
+ 378 163
+ 19271 127
= 19272 1
+ 70 17
+ 69 19274
+ 163 127
+ 378 19276
= 19277 1025
mulS 17 1
law 19279
subst 17871 235 19274 19280 17873
refl 19275
law 19282
subst 19278 19274 235 19281 19283
+ 19271 1
+ 378 7726
= 19285 19286
+ 8035 1
+ 1056 8
= 19288 19289
all 19290
spec 23 69 1721
spec 19291 70 19292
spec 19287 17 19293
subst 19273 19275 19233 19284 19294
= 19268 2028
refl 19266
law 19297
subst 19296 68 71 1721 19298
subst 19269 19270 19233 19295 19299
mulS 17 8
law 19301
subst 19265 19266 19233 19300 19302
= 19261 268
refl 19232
law 19305
subst 19304 18153 9 18171 19306
subst 19262 19263 19233 19303 19307
intro 19308
gen 19309
mp 19236 19260 19310
gen 19311
gen 19312
mp 75 19231 19313
intro 19314
= 236 17126
imp 65 19316
all 19317
= 19101 48
ind 65
= 8526 1
subst 10659 48 0 10658 10661
subst 19321 0 48 19322 19105
mp 19319 19320 19323
= 17950 1
= 19162 1
+ 64 5
= 1 1747
spec 62 1 1721
spec 61 5 19329
refl 17126
law 19331
subst 19328 17126 19327 19330 19332
= 19162 42
refl 19160
law 19335
subst 19334 59 64 1721 19336
subst 19326 19327 17126 19333 19337
subst 19325 19160 17126 19338 19167
intro 19339
gen 19340
mp 19318 19324 19341
gen 19342
mp 67 19315 19343
intro 19344
* 6 208
+ 236 208
= 19346 19347
imp 61 19348
all 19349
+ 19101 0
= 17244 19351
ind 61
= 17248 1
+ 8526 0
= 1 19355
add0 19101
law 19357
refl 19351
law 19359
subst 19356 19351 19101 19358 19360
subst 2160 19101 19351 19361 19138
subst 19354 0 19351 19362 17252
mp 19352 19353 19363
* 183 6
= 19365 1
+ 1289 183
= 19367 1
+ 60 6
+ 69 5
+ 19370 183
= 19371 1
+ 60 5
s 19373
+ 19370 17
s 19375
= 19376 1
+ 19160 1
s 19378
+ 19162 5
s 19380
= 19381 1
+ 19160 208
+ 19162 6
= 19384 18379
refl 19383
law 19386
subst 19385 19160 236 19170 19387
= 1 19384
addS 19160 1
law 19390
subst 19389 19383 19379 19391 19387
subst 19382 19383 19347 19388 19392
= 19376 208
+ 19370 1
+ 834 5
= 19395 19396
+ 475 1
+ 1025 5
= 19398 19399
all 19400
spec 29 59 1721
spec 19401 1 19402
spec 19397 5 19403
refl 19374
law 19405
subst 19394 19373 19378 19404 19406
subst 19377 19379 19347 19393 19407
addS 60 5
law 19409
subst 19372 19374 19347 19408 19410
= 19367 2703
subst 19412 58 60 1721 17372
subst 19368 19369 19347 19411 19413
mulS 6 1
law 19415
subst 19366 17370 19347 19414 19416
intro 19417
gen 19418
mp 19350 19364 19419
gen 19420
mp 63 19345 19421
intro 19422
* 51 208
= 19424 208
imp 56 19425
all 19426
* 51 0
= 19428 0
ind 56
mul0 51
law 19431
mp 19429 19430 19432
* 51 6
= 19434 1
+ 55 51
+ 1270 51
= 19437 1
+ 55 0
s 19439
+ 1270 0
s 19441
= 19442 1
s 55
= 1271 208
refl 19444
law 19446
subst 19445 55 1 1721 19447
= 19442 208
add0 55
law 19450
refl 19440
law 19452
subst 19449 19439 55 19451 19453
subst 19443 19444 208 19448 19454
addS 55 0
law 19456
subst 19438 19440 208 19455 19457
mulS 51 1
law 19459
subst 19435 19436 208 19458 19460
intro 19461
gen 19462
mp 19427 19433 19463
mp 57 19423 19464
intro 19465
= 3887 1
+ 19101 1
+ 8526 5
= 19469 1
= 19469 13
refl 19468
law 19472
subst 19471 19101 0 19105 19473
subst 19470 2 1 7980 19474
mulS 1 0
law 19476
subst 19467 19468 1 19475 19477
gen 19478
mp 54 19466 19479
intro 19480
* 0 208
= 19482 0
imp 49 19483
all 19484
* 0 0
= 19486 0
ind 49
mul0 0
law 19489
mp 19487 19488 19490
* 0 6
= 19492 1
+ 48 0
+ 7983 0
= 19495 1
add0 48
law 19497
subst 19496 48 0 1721 19498
mulS 0 1
law 19500
subst 19493 19494 0 19499 19501
intro 19502
gen 19503
mp 19485 19491 19504
mp 50 19481 19505
intro 19506
= 128 25
imp 19508 4126
= 143 8
imp 19510 8054
all 19511
spec 40 17 1721
spec 19512 5 19513
spec 19509 1 19514
= 150 1
= 3651 1
spec 14 5 2442
subst 19517 13 8 19518 1721
subst 19516 42 8 19519 2719
mp 36 19515 19520
intro 19521
gen 19522
gen 19523
gen 19524
mp 47 19507 19525
intro 19526
+ 17 208
= 19528 18153
imp 19529 37
imp 38 19530
all 19531
= 2100 2446
imp 19533 119
ind 38
subst 19069 2446 1 2450 1721
subst 1072 2100 1 19536 18394
intro 19537
mp 19534 19535 19538
= 18424 9
inj 25 8
law 19541
= 3647 1
subst 19543 18153 9 18171 1721
= 1 3647
addS 17 1
law 19546
refl 19528
law 19548
subst 19545 19528 18424 19547 19549
subst 18426 19528 9 19544 19550
mp 19540 19542 19551
mp 36 1721 19552
intro 19553
intro 19554
gen 19555
mp 19532 19539 19556
gen 19557
gen 19558
mp 41 19527 19559
intro 19560
+ 127 18
= 19562 1
+ 10236 5
= 19564 1
+ 9863 1
+ 10325 1
= 19567 13874
spec 3684 17 3685
spec 19568 1 19569
= 19564 13
spec 2029 5 2030
refl 19
law 19573
subst 19571 18 9863 19572 19574
subst 19565 19566 31 19570 19575
= 1 19564
+ 10236 1
= 19578 13873
spec 3848 5 3849
spec 19579 1 19580
subst 19577 19 20 19581 19574
subst 19563 19 31 19576 19582
gen 19583
gen 19584
gen 19585
mp 35 19561 19586
intro 19587
+ 17 13
+ 150 17
= 1 19590
spec 3848 1 3849
spec 3683 5 19592
refl 26
law 19594
subst 19591 26 19589 19593 19595
= 19562 128
refl 20
law 19598
subst 19597 8 13 9879 19599
subst 19563 19589 26 19596 19600
subst 19565 20 26 19601 19581
gen 19602
gen 19603
gen 19604
mp 30 19588 19605
intro 19606
+ 18 208
+ 17 18153
= 19608 19609
imp 21 19610
all 19611
+ 8 0
+ 5 2446
= 19613 19614
ind 21
+ 18 0
= 19617 1
= 18 25
= 1 2100
refl 2446
law 19621
subst 19620 2446 1 2450 19622
refl 8
law 19624
subst 19619 1 2446 19623 19625
add0 8
law 19627
subst 19618 8 19614 19626 19628
mp 19615 19616 19629
+ 10236 6
= 19631 1
s 19
s 19564
= 19634 1
s 20
s 19562
= 19637 1
+ 17 9
+ 127 18166
= 19640 128
refl 19639
law 19642
subst 19641 9 18153 18174 19643
= 1 19640
addS 17 8
law 19646
subst 19645 19639 19636 19647 19643
subst 19638 19639 19609 19644 19648
= 19634 208
refl 19633
law 19651
subst 19650 19 20 1721 19652
subst 19635 19636 19609 19649 19653
addS 18 1
law 19655
subst 19632 19633 19609 19654 19656
intro 19657
gen 19658
mp 19612 19630 19659
gen 19660
gen 19661
mp 24 19607 19662
intro 19663
= 18153 15616
imp 14 19665
all 19666
= 2446 2
ind 14
= 1 10265
refl 2
law 19671
subst 19670 2 1 7980 19672
subst 10180 1 2 19673 2450
mp 19668 19669 19674
s 13
= 1 15619
spec 11 1 1721
spec 10 5 19678
subst 19677 15616 19676 19679 15647
= 18166 208
refl 9
law 19682
subst 19681 8 13 1721 19683
subst 18167 19676 15616 19680 19684
subst 18390 9 15616 19685 18171
intro 19686
gen 19687
mp 19667 19675 19688
gen 19689
mp 16 19664 19690
intro 19691
+ 6 208
s 18153
= 19693 19694
imp 10 19695
all 19696
+ 208 0
= 19698 2447
ind 10
+ 6 0
= 19701 1
subst 18332 1 2446 19623 18354
add0 208
law 19704
subst 19702 208 2447 19703 19705
mp 19699 19700 19706
+ 183 6
= 19708 1
s 7
s 15622
= 19711 1
s 9
s 18166
= 19714 208
refl 19713
law 19716
subst 19715 9 18153 18174 19717
= 19711 208
refl 19710
law 19720
subst 19719 7 9 1721 19721
subst 19712 19713 19694 19718 19722
addS 6 1
law 19724
subst 19709 19710 19694 19723 19725
intro 19726
gen 19727
mp 19697 19707 19728
gen 19729
mp 12 19692 19730
intro 19731
+ 0 208
= 19733 208
imp 3 19734
all 19735
+ 0 0
= 19737 0
ind 3
add0 0
law 19740
mp 19738 19739 19741
+ 0 6
= 19743 1
s 2
s 10265
= 19746 208
refl 19745
law 19748
subst 19747 2 1 1721 19749
addS 0 1
law 19751
subst 19744 19745 208 19750 19752
intro 19753
gen 19754
mp 19736 19742 19755
mp 4 19732 19756"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ ((Nat.succ n4) * n2))) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 + n5) = n1)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ ((Nat.succ n3) * n2)))) → ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ ((Nat.succ n4) * n2)))) → (n5 = (Nat.succ 0)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))))))))))) :=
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
