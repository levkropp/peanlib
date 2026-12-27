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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
v n2
= 4 14
s 11
= 10 16
imp 15 17
s 4
+ 19 2
= 20 0
imp 21 6
all 22
imp 23 6
s 16
= 10 25
imp 24 26
imp 27 6
imp 18 28
imp 29 6
imp 30 6
imp 13 31
imp 32 6
= 2 11
imp 9 34
= 2 16
imp 15 36
= 2 25
imp 24 38
imp 39 6
imp 37 40
imp 41 6
imp 42 6
imp 35 43
imp 44 6
= 10 2
imp 45 46
imp 33 47
all 48
all 49
all 50
all 51"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
s 17
+ 90 1
= 91 6
imp 92 77
all 93
imp 94 77
imp 86 95
all 96
all 97
= 1 0
imp 99 77
s 1
= 5 101
imp 102 77
all 103
imp 104 77
imp 100 105
all 106
imp 86 77
= 8 17
imp 109 77
all 110
imp 111 77
imp 108 112
all 113
all 114
imp 82 77
= 91 5
imp 117 77
all 118
imp 119 77
imp 116 120
imp 86 121
all 122
all 123
= 7 17
imp 125 77
all 126
imp 127 77
imp 108 128
all 129
all 130
imp 120 77
imp 132 112
all 133
all 134
v n3
= 136 17
imp 137 77
hyp
v n4
s 140
+ 141 1
= 142 136
imp 143 77
all 144
imp 145 77
imp 146 77
s 136
+ 148 1
= 149 140
imp 150 77
all 151
imp 152 77
= 17 1
s 39
= 1 5
= 1 39
imp 137 157
= 1 155
imp 153 159
imp 160 77
imp 158 161
imp 146 99
imp 162 77
imp 164 77
imp 163 165
mp 164 139 139
intro 167
intro 168
mp 166 139 169
intro 170
dne 171
mp 160 139 139
intro 173
intro 174
mp 162 172 175
intro 176
dne 177
mp 153 178 139
refl 1
law 180
subst 156 1 155 179 181
= 5 39
imp 137 183
= 5 155
imp 153 185
imp 186 77
imp 184 187
= 5 0
imp 146 189
imp 188 77
imp 191 77
imp 190 192
mp 191 139 139
intro 194
intro 195
mp 193 139 196
intro 197
dne 198
mp 186 139 139
intro 200
intro 201
mp 188 199 202
intro 203
dne 204
mp 153 205 139
subst 154 155 1 182 206
intro 207
= 17 136
imp 209 77
+ 136 1
= 211 140
imp 212 77
all 213
imp 214 77
+ 140 1
= 216 5
imp 217 77
all 218
imp 219 77
= 136 1
imp 221 77
= 142 5
imp 223 77
all 224
imp 225 77
imp 222 226
imp 220 227
spec 123 17 139
spec 228 136 229
v n5
s 231
+ 232 1
= 233 5
imp 234 77
all 235
imp 236 77
imp 237 77
= 8 231
imp 239 77
all 240
imp 241 77
imp 238 242
spec 134 136 139
spec 243 17 244
mp 147 245 139
mp 215 230 246
= 1 136
refl 17
law 249
subst 248 17 136 139 250
mp 137 139 251
intro 252
mp 210 247 253
mp 153 208 254
mp 82 139 255
intro 256
mp 163 139 139
intro 258
intro 259
mp 166 139 260
intro 261
dne 262
mp 146 263 139
subst 156 1 0 264 181
mp 190 139 139
intro 266
intro 267
mp 193 139 268
intro 269
dne 270
mp 146 271 139
subst 154 0 1 265 272
mp 82 139 273
intro 274
mp 147 257 275
intro 276
dne 277
mp 82 139 278
intro 279
mp 158 139 139
intro 281
intro 282
mp 162 172 283
intro 284
dne 285
mp 137 286 139
subst 156 1 39 287 181
mp 184 139 139
intro 289
intro 290
mp 188 199 291
intro 292
dne 293
mp 137 294 139
subst 154 39 1 288 295
mp 82 139 296
intro 297
mp 138 280 298
intro 299
dne 300
intro 301
intro 302
gen 303
gen 304
gen 305
gen 306
intro 307
imp 112 77
spec 130 1 139
spec 129 5 310
mp 309 311 139
mp 120 139 312
intro 313
dne 314
intro 315
gen 316
gen 317
mp 135 308 318
intro 319
imp 156 77
spec 123 1 139
spec 122 5 322
= 211 5
imp 324 77
all 325
imp 326 77
imp 327 77
= 8 136
imp 329 77
all 330
imp 331 77
imp 328 332
spec 114 5 139
spec 333 1 334
mp 108 335 139
mp 112 323 336
imp 154 327
spec 88 5 139
spec 338 1 339
subst 156 1 5 139 181
mp 82 340 341
mp 86 139 342
intro 343
mp 321 337 344
intro 345
gen 346
gen 347
mp 131 320 348
intro 349
= 149 17
imp 351 77
all 352
imp 353 77
spec 106 1 139
mp 100 355 139
spec 144 1 139
+ 141 5
= 358 1
+ 136 5
+ 140 17
= 1 361
refl 360
law 363
subst 362 360 17 139 364
subst 248 17 360 365 250
= 358 216
= 1 17
refl 5
law 369
subst 368 5 101 139 370
+ 1 136
+ 39 372
+ 136 101
+ 140 6
= 1 375
= 375 1
+ 39 1
+ 136 378
+ 39 5
+ 140 380
= 381 1
+ 39 211
+ 140 5
+ 39 384
= 385 378
+ 1 140
= 216 387
spec 15 136 139
spec 388 1 389
refl 383
law 391
subst 386 211 372 390 392
+ 140 378
+ 39 216
= 394 395
+ 231 8
+ 231 1
+ 5 398
= 397 399
all 400
spec 34 136 139
spec 401 39 402
spec 396 1 403
subst 382 383 373 393 404
= 375 216
= 6 1
+ 1 39
spec 15 1 139
spec 14 39 409
+ 5 39
= 1 411
= 411 1
+ 1 0
s 414
+ 5 0
s 416
= 417 101
add0 1
law 419
refl 415
law 421
subst 418 414 1 420 422
addS 1 0
law 424
subst 413 415 101 423 425
refl 408
law 427
subst 412 408 101 426 428
subst 407 408 378 410 429
refl 374
law 431
subst 406 101 378 430 432
subst 377 379 373 405 433
subst 376 374 373 434 432
+ 39 136
+ 436 1
+ 39 140
+ 438 5
= 439 1
+ 438 1
= 441 395
+ 380 1
+ 39 8
= 443 444
all 445
spec 23 39 139
spec 446 136 447
spec 442 1 448
subst 440 383 373 393 449
= 358 13
= 141 1
+ 136 39
spec 388 39 389
+ 140 39
= 1 455
= 455 1
+ 136 0
s 458
+ 140 0
s 460
= 461 101
add0 136
law 463
refl 459
law 465
subst 462 458 136 464 466
addS 136 0
law 468
subst 457 459 148 467 469
refl 453
law 471
subst 456 453 148 470 472
subst 452 453 436 454 473
refl 149
law 475
subst 451 148 436 474 476
subst 359 437 373 450 477
subst 359 373 374 435 478
subst 367 101 5 371 479
subst 359 360 17 366 480
mp 351 357 481
intro 482
mp 146 139 483
intro 484
gen 485
mp 104 356 486
intro 487
dne 488
mp 354 139 489
intro 490
= 17 5
= 136 211
subst 156 1 0 139 181
= 1 458
+ 17 0
add0 17
law 497
refl 496
law 499
subst 495 496 17 498 500
subst 493 0 1 494 501
subst 221 25 5 139 502
mp 492 139 503
intro 504
dne 505
mp 354 139 506
intro 507
mp 100 491 508
intro 509
dne 510
mp 354 139 511
intro 512
gen 513
mp 85 139 514
intro 515
dne 516
intro 517
intro 518
gen 519
gen 520
mp 124 350 521
intro 522
= 8 90
imp 524 77
all 525
imp 526 77
imp 132 527
all 528
imp 114 529
all 530
imp 80 77
= 8 0
imp 533 77
all 534
imp 535 77
imp 532 536
all 537
ind 114
spec 80 1 139
mp 80 139 540
intro 541
dne 542
intro 543
gen 544
mp 538 539 545
= 25 148
imp 547 77
all 548
imp 549 77
= 8 141
imp 551 77
all 552
imp 553 77
spec 97 1 139
spec 96 17 555
imp 220 77
= 8 140
imp 558 77
all 559
imp 560 77
imp 557 561
spec 562 1 139
= 142 6
imp 564 77
all 565
imp 566 77
imp 220 567
spec 97 17 139
spec 568 1 569
mp 327 570 139
subst 226 101 5 371 571
mp 354 139 572
intro 573
mp 328 563 574
mp 332 556 575
subst 554 101 5 371 576
mp 550 139 577
intro 578
gen 579
mp 104 356 580
intro 581
dne 582
mp 527 139 583
intro 584
= 8 148
imp 586 77
all 587
imp 588 77
spec 80 6 139
subst 589 0 1 494 590
mp 527 139 591
intro 592
mp 100 585 593
intro 594
dne 595
intro 596
gen 597
intro 598
gen 599
mp 531 546 600
mp 115 523 601
intro 602
= 101 0
imp 604 77
= 6 101
imp 606 77
all 607
imp 608 77
imp 605 609
imp 106 610
all 611
= 0 0
imp 613 77
= 0 101
imp 615 77
all 616
imp 617 77
imp 614 618
ind 106
refl 0
law 621
mp 613 139 622
intro 623
dne 624
intro 625
mp 619 620 626
= 101 101
spec 607 1 139
refl 101
law 630
mp 628 629 631
intro 632
intro 633
intro 634
gen 635
mp 612 627 636
mp 107 603 637
intro 638
= 149 90
imp 640 77
all 641
imp 642 77
spec 641 1 139
+ 148 5
= 645 101
= 1 360
refl 25
law 648
subst 647 25 5 139 649
subst 368 5 25 650 370
= 645 1
+ 1 17
+ 39 653
s 25
s 360
= 1 656
= 656 1
+ 653 39
+ 5 136
+ 660 39
= 661 1
+ 39 17
+ 1 663
+ 5 378
= 665 444
spec 34 1 139
spec 33 39 667
spec 666 17 668
+ 17 39
+ 1 670
+ 5 453
= 672 8
= 211 372
spec 15 17 139
spec 674 39 675
refl 671
law 677
subst 673 670 663 676 678
+ 660 1
+ 5 211
= 680 681
spec 23 1 139
spec 22 17 683
spec 682 39 684
subst 662 671 664 679 685
subst 662 664 654 669 686
s 653
= 1 661
+ 653 0
s 690
+ 660 0
s 692
= 693 101
add0 653
law 695
refl 691
law 697
subst 694 690 653 696 698
addS 653 0
law 700
subst 662 691 688 699 701
refl 659
law 703
subst 689 659 688 702 704
= 656 101
spec 674 1 675
refl 655
law 708
subst 706 25 653 707 709
subst 658 688 659 705 710
subst 658 659 654 687 711
subst 657 655 654 712 709
+ 663 1
+ 436 5
= 715 1
+ 39 25
+ 39 360
= 718 378
refl 717
law 720
subst 719 25 653 707 721
= 437 383
spec 446 17 447
spec 723 1 724
subst 716 717 654 722 725
= 645 13
= 148 1
= 1 453
= 453 1
s 496
= 459 101
refl 731
law 733
subst 732 496 17 498 734
addS 17 0
law 736
subst 730 731 90 735 737
refl 670
law 739
subst 729 670 90 738 740
subst 728 670 663 676 741
refl 91
law 743
subst 727 90 663 742 744
subst 652 714 654 726 745
subst 652 654 655 713 746
subst 646 25 5 651 747
mp 92 644 748
intro 749
mp 643 139 750
intro 751
gen 752
mp 85 139 753
intro 754
dne 755
intro 756
gen 757
gen 758
mp 98 639 759
intro 760
= 416 1
spec 84 0 139
= 496 1
add0 5
law 765
subst 764 5 1 139 766
mp 762 763 767
intro 768
intro 769
gen 770
gen 771
mp 89 761 772
intro 773
spec 78 1 139
spec 3 1 139
mp 3 775 776
intro 777
gen 778
mp 81 774 779
intro 780
* 57 101
* 5 101
* 17 783
= 782 784
imp 72 785
all 786
* 47 0
* 1 0
* 5 789
= 788 790
ind 72
* 57 0
= 793 1
= 0 1
* 5 0
* 17 0
= 797 58
= 1 796
mul0 1
law 800
refl 789
law 802
subst 799 789 0 801 803
refl 796
law 805
subst 798 0 789 804 806
= 1 797
mul0 5
law 809
subst 808 796 0 810 806
subst 795 796 790 807 811
mul0 47
law 813
subst 794 0 790 812 814
mp 791 792 815
* 136 17
* 817 6
= 818 1
+ 70 57
* 817 5
+ 821 817
= 822 1
+ 71 57
* 136 57
+ 825 817
= 826 1
+ 47 5
* 17 828
+ 57 17
* 136 830
* 136 1
= 831 832
* 17 6
= 1 834
mulS 5 1
law 836
refl 783
law 838
subst 835 783 828 837 839
refl 829
law 841
subst 833 828 783 840 842
= 1 831
+ 57 1
* 136 845
+ 825 832
= 846 847
* 140 8
* 140 5
* 140 1
+ 850 851
= 849 852
all 853
spec 62 17 139
spec 854 47 855
spec 848 5 856
subst 844 829 824 857 842
subst 827 829 784 843 858
+ 1 817
= 822 860
refl 820
law 862
subst 861 70 71 139 863
subst 823 824 784 859 864
mulS 57 1
law 866
subst 819 820 784 865 867
intro 868
gen 869
mp 787 816 870
gen 871
gen 872
mp 75 781 873
intro 874
+ 136 17
* 876 5
= 877 1
* 1 18
* 5 876
= 880 1
* 1 17
+ 882 52
* 5 136
* 5 17
+ 884 885
= 886 1
+ 58 52
* 136 5
+ 889 885
+ 889 1
= 890 891
spec 54 1 139
spec 53 5 893
refl 888
law 895
subst 892 52 47 894 896
+ 1 885
= 886 898
spec 53 17 893
refl 883
law 901
subst 899 882 58 900 902
subst 887 888 65 897 903
* 5 211
+ 884 47
= 905 906
spec 62 1 139
spec 61 17 908
spec 907 5 909
subst 881 883 65 904 910
* 876 1
* 1 876
= 912 913
spec 54 18 139
spec 914 1 915
subst 878 879 65 911 916
gen 917
gen 918
gen 919
mp 69 875 920
intro 921
+ 5 101
* 17 923
* 17 101
+ 57 925
= 924 926
imp 60 927
all 928
* 5 414
+ 47 796
= 930 931
ind 60
* 17 416
= 934 1
= 57 1
+ 47 0
+ 57 0
= 938 845
refl 937
law 940
subst 939 0 796 811 941
= 1 938
add0 47
law 944
subst 943 937 47 945 941
subst 936 937 931 942 946
= 934 58
refl 930
law 949
subst 948 414 1 420 950
subst 935 47 931 947 951
mp 932 933 952
+ 17 6
* 136 954
= 955 1
* 17 9
s 18
* 136 958
= 959 1
+ 56 17
* 136 18
+ 962 136
= 963 1
+ 59 17
+ 817 889
+ 966 136
= 967 1
+ 58 17
+ 57 969
+ 889 136
+ 817 971
+ 817 1
= 972 973
* 136 6
= 1 975
mulS 17 1
law 977
refl 925
law 979
subst 976 925 969 978 980
refl 970
law 982
subst 974 969 925 981 983
+ 966 1
+ 817 891
= 985 986
* 140 136
+ 988 5
+ 989 1
+ 988 8
= 990 991
all 992
spec 23 57 139
spec 993 58 994
spec 987 17 995
subst 968 970 926 984 996
= 963 372
refl 961
law 999
subst 998 56 59 139 1000
subst 964 965 926 997 1001
mulS 17 8
law 1003
subst 960 961 926 1002 1004
= 955 832
addS 5 1
law 1007
refl 924
law 1009
subst 1006 923 9 1008 1010
subst 956 957 926 1005 1011
intro 1012
gen 1013
mp 929 953 1014
gen 1015
gen 1016
mp 63 922 1017
intro 1018
* 101 5
= 783 1020
imp 53 1021
all 1022
= 789 36
ind 53
= 796 1
* 0 5
= 1 1027
spec 37 1 139
refl 36
law 1030
subst 1028 36 0 1029 1031
subst 1026 0 36 1032 801
mp 1024 1025 1033
= 834 1
= 830 1
+ 52 5
* 6 17
= 1 1038
spec 50 1 139
spec 49 5 1040
refl 1020
law 1042
subst 1039 1020 1037 1041 1043
= 830 653
refl 828
law 1046
subst 1045 47 52 139 1047
subst 1036 1037 1020 1044 1048
subst 1035 828 1020 1049 837
intro 1050
gen 1051
mp 1023 1034 1052
gen 1053
mp 55 1019 1054
intro 1055
* 6 101
+ 783 101
= 1057 1058
imp 49 1059
all 1060
* 101 0
+ 789 0
= 1062 1063
ind 49
* 6 0
= 1066 1
+ 796 0
= 1 1068
add0 789
law 1070
refl 1063
law 1072
subst 1069 1063 789 1071 1073
subst 795 789 1063 1074 804
mul0 101
law 1076
subst 1067 0 1063 1075 1077
mp 1064 1065 1078
* 90 6
= 1080 1
+ 46 6
* 90 5
+ 1083 90
= 1084 1
+ 48 6
+ 57 5
+ 1087 90
= 1088 1
+ 48 5
s 1090
+ 1087 17
s 1092
= 1093 1
+ 828 1
s 1095
+ 830 5
s 1097
= 1098 1
+ 828 101
+ 830 6
+ 1 6
= 1101 1102
refl 1100
law 1104
subst 1103 828 783 840 1105
= 1 1101
addS 828 1
law 1108
subst 1107 1100 1096 1109 1105
subst 1099 1100 1058 1106 1110
= 1093 101
+ 1087 1
+ 845 5
= 1113 1114
+ 817 5
+ 1116 1
+ 973 5
= 1117 1118
all 1119
spec 29 47 139
spec 1120 1 1121
spec 1115 5 1122
refl 1091
law 1124
subst 1112 1090 1095 1123 1125
subst 1094 1096 1058 1111 1126
addS 48 5
law 1128
subst 1089 1091 1058 1127 1129
+ 1 90
= 1084 1131
refl 1082
law 1133
subst 1132 46 48 139 1134
subst 1085 1086 1058 1130 1135
mulS 6 1
law 1137
subst 1081 1082 1058 1136 1138
intro 1139
gen 1140
mp 1061 1079 1141
gen 1142
mp 51 1056 1143
intro 1144
* 39 101
= 1146 101
imp 44 1147
all 1148
* 39 0
= 1150 0
ind 44
mul0 39
law 1153
mp 1151 1152 1154
* 39 6
= 1156 1
+ 43 39
* 39 5
+ 1159 39
= 1160 1
+ 43 0
s 1162
+ 1159 0
s 1164
= 1165 1
s 43
s 1159
= 1168 101
refl 1167
law 1170
subst 1169 43 1 139 1171
= 1165 101
add0 43
law 1174
refl 1163
law 1176
subst 1173 1162 43 1175 1177
subst 1166 1167 101 1172 1178
addS 43 0
law 1180
subst 1161 1163 101 1179 1181
mulS 39 1
law 1183
subst 1157 1158 101 1182 1184
intro 1185
gen 1186
mp 1149 1155 1187
mp 45 1145 1188
intro 1189
* 5 39
= 1191 1
+ 789 1
+ 796 5
= 1194 1
= 1194 13
refl 1193
law 1197
subst 1196 789 0 801 1198
subst 1195 2 1 776 1199
mulS 1 0
law 1201
subst 1192 1193 1 1200 1202
gen 1203
mp 42 1190 1204
intro 1205
* 0 101
= 1207 0
imp 37 1208
all 1209
* 0 0
= 1211 0
ind 37
mul0 0
law 1214
mp 1212 1213 1215
* 0 6
= 1217 1
+ 36 0
+ 1027 0
= 1220 1
add0 36
law 1222
subst 1221 36 0 139 1223
mulS 0 1
law 1225
subst 1218 1219 0 1224 1226
intro 1227
gen 1228
mp 1210 1216 1229
mp 38 1206 1230
intro 1231
+ 136 18
= 1233 1
+ 876 5
= 1235 1
+ 5 17
+ 1237 1
+ 17 136
+ 1239 1
+ 17 211
= 1240 1241
+ 360 1
+ 136 8
= 1243 1244
all 1245
spec 23 5 139
spec 1246 17 1247
spec 1242 1 1248
= 1235 13
spec 674 5 675
refl 19
law 1252
subst 1250 18 1237 1251 1253
subst 1236 1238 31 1249 1254
= 1 1235
+ 876 1
+ 136 25
= 1257 1258
+ 384 1
+ 140 8
= 1260 1261
all 1262
spec 23 17 139
spec 1263 5 1264
spec 1259 1 1265
subst 1256 19 20 1266 1253
subst 1234 19 31 1255 1267
gen 1268
gen 1269
gen 1270
mp 35 1232 1271
intro 1272
+ 17 13
+ 360 17
= 1 1275
spec 1263 1 1264
spec 1245 5 1277
refl 26
law 1279
subst 1276 26 1274 1278 1280
= 1233 211
= 25 653
spec 15 5 139
spec 1283 1 1284
refl 20
law 1286
subst 1282 8 13 1285 1287
subst 1234 1274 26 1281 1288
subst 1236 20 26 1289 1266
gen 1290
gen 1291
gen 1292
mp 30 1273 1293
intro 1294
+ 18 101
+ 17 923
= 1296 1297
imp 21 1298
all 1299
+ 8 0
+ 5 414
= 1301 1302
ind 21
+ 18 0
= 1305 1
= 18 25
= 1 416
refl 414
law 1309
subst 1308 414 1 420 1310
refl 8
law 1312
subst 1307 1 414 1311 1313
add0 8
law 1315
subst 1306 8 1302 1314 1316
mp 1303 1304 1317
+ 876 6
= 1319 1
s 19
s 1235
= 1322 1
s 20
s 1233
= 1325 1
+ 17 9
+ 136 958
= 1328 211
= 1 954
refl 923
law 1331
subst 1330 923 9 1008 1332
refl 1327
law 1334
subst 1329 9 923 1333 1335
= 1 1328
addS 17 8
law 1338
subst 1337 1327 1324 1339 1335
subst 1326 1327 1297 1336 1340
= 1322 101
refl 1321
law 1343
subst 1342 19 20 139 1344
subst 1323 1324 1297 1341 1345
addS 18 1
law 1347
subst 1320 1321 1297 1346 1348
intro 1349
gen 1350
mp 1300 1318 1351
gen 1352
gen 1353
mp 24 1295 1354
intro 1355
+ 101 5
= 923 1357
imp 14 1358
all 1359
= 414 2
ind 14
+ 0 5
= 1 1363
refl 2
law 1365
subst 1364 2 1 776 1366
subst 762 1 2 1367 420
mp 1361 1362 1368
= 954 1
= 958 1
s 13
+ 6 17
= 1 1373
spec 11 1 139
spec 10 5 1375
refl 1357
law 1377
subst 1374 1357 1372 1376 1378
= 958 101
refl 9
law 1381
subst 1380 8 13 139 1382
subst 1371 1372 1357 1379 1383
subst 1370 9 1357 1384 1008
intro 1385
gen 1386
mp 1360 1369 1387
gen 1388
mp 16 1356 1389
intro 1390
+ 6 101
s 923
= 1392 1393
imp 10 1394
all 1395
+ 101 0
= 1397 415
ind 10
+ 6 0
= 1400 1
subst 606 1 414 1311 631
add0 101
law 1403
subst 1401 101 415 1402 1404
mp 1398 1399 1405
+ 90 6
= 1407 1
s 7
+ 90 5
s 1410
= 1411 1
s 9
s 958
= 1414 101
refl 1413
law 1416
subst 1415 9 923 1333 1417
= 1411 101
refl 1409
law 1420
subst 1419 7 9 139 1421
subst 1412 1413 1393 1418 1422
addS 6 1
law 1424
subst 1408 1409 1393 1423 1425
intro 1426
gen 1427
mp 1396 1406 1428
gen 1429
mp 12 1391 1430
intro 1431
+ 0 101
= 1433 101
imp 3 1434
all 1435
+ 0 0
= 1437 0
ind 3
add0 0
law 1440
mp 1438 1439 1441
+ 0 6
= 1443 1
s 2
s 1363
= 1446 101
refl 1445
law 1448
subst 1447 2 1 139 1449
addS 0 1
law 1451
subst 1444 1445 101 1450 1452
intro 1453
gen 1454
mp 1436 1442 1455
mp 4 1432 1456"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → (((((n0 = n1) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → (((((n0 = n1) → (n3 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ (((n0 = n1) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = (Nat.succ (Nat.succ 0)))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ (((n0 = n1) → (n3 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = (Nat.succ (Nat.succ 0)))))) → (n2 = n3))))))) :=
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
