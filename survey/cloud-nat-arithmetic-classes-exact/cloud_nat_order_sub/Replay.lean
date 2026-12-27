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
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 1
= 10 0
imp 8 11
+ 3 1
= 13 0
imp 14 5
all 15
imp 16 5
z
= 1 18
imp 17 19
imp 20 5
imp 12 21
imp 22 5
v n1
+ 24 1
= 25 9
imp 26 5
all 27
imp 28 5
+ 9 0
= 13 30
imp 31 5
all 32
imp 33 5
imp 29 34
imp 34 29
imp 36 5
imp 35 37
imp 38 5
imp 23 39
all 40
all 41
all 42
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
= 8 5
bot
imp 37 38
all 39
imp 40 38
all 41
= 2 5
imp 43 38
all 44
imp 45 38
all 46
= 5 1
= 25 5
imp 49 38
all 50
imp 51 38
imp 48 52
all 53
all 54
v n3
+ 56 1
= 57 17
imp 58 38
all 59
imp 60 38
= 57 5
imp 62 38
all 63
imp 64 38
imp 52 65
imp 61 66
all 67
all 68
all 69
v n4
+ 71 1
= 72 56
imp 73 38
all 74
imp 75 38
+ 71 17
+ 77 1
+ 56 5
= 78 79
imp 80 38
all 81
imp 82 38
imp 52 83
imp 76 84
all 85
all 86
all 87
all 88
+ 79 1
= 90 18
imp 91 38
all 92
imp 93 38
imp 94 61
all 95
all 96
all 97
s 17
+ 99 1
= 100 6
imp 101 38
all 102
imp 103 38
imp 52 104
all 105
all 106
= 1 0
imp 108 38
s 1
= 5 110
imp 111 38
all 112
imp 113 38
imp 109 114
all 115
imp 52 38
= 8 17
imp 118 38
all 119
imp 120 38
imp 117 121
all 122
all 123
+ 17 56
= 72 125
imp 126 38
all 127
imp 128 38
imp 129 121
imp 121 129
hyp
imp 76 38
+ 5 56
+ 134 1
= 135 125
imp 136 38
all 137
imp 138 38
= 72 134
imp 140 38
all 141
imp 142 38
v n5
+ 144 1
+ 17 71
= 145 146
imp 147 38
all 148
imp 149 38
+ 146 1
= 151 5
imp 152 38
all 153
imp 154 38
= 145 5
imp 156 38
all 157
imp 158 38
imp 155 159
imp 150 160
+ 5 17
v n6
+ 163 1
= 164 17
imp 165 38
all 166
imp 167 38
= 164 5
imp 169 38
all 170
imp 171 38
imp 52 172
imp 168 173
all 174
+ 1 17
spec 69 56 132
spec 175 176 177
spec 161 162 178
= 56 176
= 71 1
imp 181 159
spec 54 56 132
spec 182 176 183
+ 1 56
= 57 185
spec 15 17 132
spec 186 1 187
= 1 79
= 57 71
imp 190 38
all 191
imp 192 38
= 25 56
imp 193 194
imp 76 108
imp 196 38
imp 195 197
mp 195 132 132
intro 199
intro 200
mp 198 132 201
intro 202
dne 203
imp 159 38
= 8 144
imp 206 38
all 207
imp 208 38
imp 205 209
spec 123 56 132
spec 210 17 211
mp 133 212 132
mp 193 204 213
refl 25
law 215
subst 189 25 56 214 216
subst 181 25 176 188 217
mp 180 184 218
mp 143 179 219
+ 125 1
= 221 125
imp 222 38
all 223
imp 224 38
+ 56 71
= 151 226
imp 227 38
all 228
imp 229 38
+ 226 1
= 231 5
imp 232 38
all 233
imp 234 38
imp 235 155
imp 230 236
+ 56 144
+ 238 1
= 239 17
imp 240 38
all 241
imp 242 38
= 239 5
imp 244 38
all 245
imp 246 38
imp 52 247
imp 243 248
all 249
spec 69 176 132
spec 250 162 251
spec 237 162 252
= 57 56
imp 254 38
all 255
imp 256 38
imp 194 38
all 258
imp 259 38
= 72 5
imp 261 38
all 262
imp 263 38
= 151 79
imp 265 38
all 266
imp 267 38
imp 264 268
imp 260 269
+ 56 17
+ 271 1
+ 71 5
= 272 273
imp 274 38
all 275
imp 276 38
imp 52 277
imp 193 278
all 279
spec 88 1 132
spec 87 5 281
spec 280 17 282
spec 270 17 283
mp 121 284 132
spec 41 17 132
mp 257 285 286
mp 139 253 287
= 162 162
= 125 1
imp 290 235
spec 54 162 132
spec 291 162 292
refl 162
law 294
mp 289 293 295
mp 225 288 296
mp 139 220 297
mp 129 132 298
intro 299
= 57 125
imp 301 38
all 302
imp 303 38
= 145 71
imp 305 38
all 306
imp 307 38
imp 264 159
imp 308 309
spec 175 17 177
spec 310 162 311
mp 76 312 132
+ 0 56
+ 314 1
= 315 125
imp 316 38
all 317
imp 318 38
= 57 314
imp 320 38
all 321
imp 322 38
+ 0 71
= 72 324
imp 325 38
all 326
imp 327 38
+ 324 1
= 329 5
imp 330 38
all 331
imp 332 38
imp 333 264
imp 328 334
= 145 17
imp 336 38
all 337
imp 338 38
imp 52 159
imp 339 340
all 341
+ 0 17
spec 69 17 132
spec 342 343 344
spec 335 162 345
= 17 343
= 56 1
imp 348 264
spec 54 17 132
spec 349 343 350
= 1 314
spec 3 17 132
refl 343
law 354
subst 352 343 17 353 355
mp 347 351 356
mp 323 346 357
= 329 226
imp 359 38
all 360
imp 361 38
imp 235 333
imp 362 363
+ 0 144
+ 365 1
= 366 17
imp 367 38
all 368
imp 369 38
= 366 5
imp 371 38
all 372
imp 373 38
imp 52 374
imp 370 375
all 376
spec 69 343 132
spec 377 162 378
spec 364 162 379
= 2 17
imp 381 38
all 382
imp 383 38
= 2 56
imp 385 38
all 386
imp 387 38
= 329 79
imp 389 38
all 390
imp 391 38
imp 264 392
imp 388 393
= 2 71
imp 395 38
all 396
imp 397 38
+ 343 1
= 399 273
imp 400 38
all 401
imp 402 38
imp 52 403
imp 398 404
all 405
= 399 79
imp 407 38
all 408
imp 409 38
imp 52 410
imp 388 411
all 412
all 413
spec 88 0 132
spec 414 5 415
spec 406 17 416
spec 394 17 417
spec 46 5 132
mp 384 418 419
mp 257 420 286
mp 319 380 421
mp 225 422 296
mp 319 358 423
mp 304 313 424
mp 129 132 425
intro 426
mp 133 300 427
intro 428
dne 429
intro 430
mp 131 132 431
= 19 79
imp 433 38
all 434
imp 435 38
imp 436 260
spec 97 1 132
spec 96 5 438
spec 437 17 439
= 135 71
imp 441 38
all 442
imp 443 38
= 151 144
imp 445 38
all 446
imp 447 38
imp 159 155
imp 448 449
spec 250 56 251
spec 450 162 451
= 176 56
= 134 1
imp 454 155
spec 54 176 132
spec 455 56 456
subst 189 25 176 188 216
subst 454 25 56 214 458
mp 453 457 459
mp 444 452 460
= 145 226
imp 462 38
all 463
imp 464 38
imp 235 159
imp 465 466
spec 175 162 177
spec 467 162 468
mp 129 469 132
mp 225 470 296
mp 129 461 471
mp 139 440 472
mp 121 132 473
intro 474
= 8 0
imp 476 38
all 477
imp 478 38
= 25 0
imp 480 38
all 481
imp 482 38
imp 46 52
imp 483 484
spec 69 1 132
spec 68 0 486
spec 485 5 487
spec 54 1 132
spec 53 0 489
mp 196 132 132
intro 491
intro 492
mp 198 132 493
intro 494
dne 495
mp 76 496 132
mp 108 490 497
mp 479 488 498
= 25 17
imp 500 38
all 501
imp 502 38
imp 65 46
imp 388 504
imp 52 46
imp 384 506
all 507
spec 69 0 132
spec 508 5 509
spec 505 5 510
mp 384 511 419
= 5 5
= 17 1
imp 514 65
spec 54 5 132
spec 515 5 516
refl 5
law 518
mp 513 517 519
mp 503 512 520
mp 384 499 521
mp 121 132 522
intro 523
mp 133 475 524
intro 525
dne 526
intro 527
mp 130 432 528
intro 529
intro 530
gen 531
gen 532
gen 533
gen 534
intro 535
= 100 5
imp 537 38
all 538
imp 539 38
imp 540 38
= 8 99
imp 542 38
all 543
imp 544 38
imp 541 545
all 546
imp 123 547
all 548
imp 46 38
imp 550 479
all 551
ind 123
spec 46 1 132
mp 46 132 554
intro 555
dne 556
intro 557
gen 558
mp 552 553 559
spec 115 1 132
mp 109 561 132
s 56
= 25 563
imp 564 38
all 565
imp 566 38
s 71
= 8 568
imp 569 38
all 570
imp 571 38
= 1 17
subst 573 5 110 132 519
= 8 56
imp 575 38
all 576
imp 577 38
spec 106 1 132
spec 105 17 579
imp 65 38
imp 264 38
= 8 71
imp 583 38
all 584
imp 585 38
imp 582 586
spec 587 1 132
+ 563 1
= 589 17
imp 590 38
all 591
imp 592 38
+ 568 1
= 594 5
imp 595 38
all 596
imp 597 38
= 594 6
imp 599 38
all 600
imp 601 38
imp 264 602
spec 106 17 132
spec 603 1 604
mp 65 605 132
subst 598 110 5 574 606
mp 593 132 607
intro 608
mp 581 588 609
mp 578 580 610
subst 572 110 5 574 611
mp 567 132 612
intro 613
gen 614
mp 113 562 615
intro 616
dne 617
mp 545 132 618
intro 619
= 8 563
imp 621 38
all 622
imp 623 38
= 1 5
refl 1
law 626
subst 625 1 0 132 627
spec 46 6 132
subst 624 0 1 628 629
mp 545 132 630
intro 631
mp 109 620 632
intro 633
dne 634
intro 635
gen 636
intro 637
gen 638
mp 549 560 639
mp 124 536 640
intro 641
= 110 0
imp 643 38
= 6 110
imp 645 38
all 646
imp 647 38
imp 644 648
imp 115 649
all 650
= 0 0
imp 652 38
= 0 110
imp 654 38
all 655
imp 656 38
imp 653 657
ind 115
refl 0
law 660
mp 652 132 661
intro 662
dne 663
intro 664
mp 658 659 665
= 110 110
spec 646 1 132
refl 110
law 669
mp 667 668 670
intro 671
intro 672
intro 673
gen 674
mp 651 666 675
mp 116 642 676
intro 677
= 589 99
imp 679 38
all 680
imp 681 38
spec 680 1 132
+ 563 5
= 684 110
subst 189 25 5 132 216
subst 573 5 25 686 519
= 684 1
s 0
+ 689 176
s 25
s 79
= 1 692
= 692 1
+ 176 689
+ 134 689
= 696 1
+ 689 17
+ 1 698
+ 689 1
+ 5 700
+ 689 8
= 701 702
spec 29 1 132
spec 28 689 704
spec 703 17 705
+ 17 689
+ 1 707
+ 56 689
+ 5 709
= 710 8
spec 186 689 187
refl 708
law 713
subst 711 707 698 712 714
+ 5 57
= 135 716
spec 23 1 132
spec 22 17 718
spec 717 689 719
subst 697 708 699 715 720
subst 697 699 690 706 721
s 176
= 1 696
+ 176 0
s 725
+ 134 0
s 727
= 728 110
add0 176
law 730
refl 726
law 732
subst 729 725 176 731 733
addS 176 0
law 735
subst 697 726 723 734 736
refl 695
law 738
subst 724 695 723 737 739
= 692 110
refl 691
law 742
subst 741 25 176 188 743
subst 694 723 695 740 744
subst 694 695 690 722 745
subst 693 691 690 746 743
+ 698 1
+ 689 56
+ 749 5
= 750 1
+ 689 25
+ 689 79
= 753 700
refl 752
law 755
subst 754 25 176 188 756
+ 749 1
+ 689 57
= 758 759
+ 689 5
+ 761 1
= 762 702
all 763
spec 23 689 132
spec 764 17 765
spec 760 1 766
subst 751 752 690 757 767
= 684 13
= 563 1
= 1 709
= 709 1
+ 17 0
s 773
+ 56 0
s 775
= 776 110
add0 17
law 778
refl 774
law 780
subst 777 773 17 779 781
addS 17 0
law 783
subst 772 774 99 782 784
refl 707
law 786
subst 771 707 99 785 787
subst 770 707 698 712 788
refl 100
law 790
subst 769 99 698 789 791
subst 688 748 690 768 792
subst 688 690 691 747 793
subst 685 25 5 687 794
mp 101 683 795
intro 796
mp 682 132 797
intro 798
gen 799
mp 51 132 800
intro 801
dne 802
intro 803
gen 804
gen 805
mp 107 678 806
intro 807
spec 74 1 132
+ 57 5
= 810 18
+ 273 1
= 812 57
= 273 56
imp 813 814
+ 144 17
+ 816 1
= 817 8
= 816 5
imp 818 819
all 820
spec 35 57 132
spec 821 17 822
spec 815 5 823
+ 273 17
= 825 1
+ 1 134
+ 77 5
= 1 828
= 828 1
+ 146 5
= 831 1
+ 5 185
+ 56 8
= 834 716
all 835
spec 29 5 132
spec 836 1 837
spec 27 56 838
+ 17 273
= 840 25
+ 1 71
= 72 842
spec 15 56 132
spec 843 1 844
refl 716
law 846
subst 841 57 185 845 847
+ 17 72
= 151 849
= 90 834
all 851
spec 23 5 132
spec 852 56 853
spec 850 1 854
subst 832 716 833 848 855
subst 832 833 827 839 856
= 828 13
spec 843 5 844
refl 90
law 860
subst 858 79 134 859 861
subst 830 135 827 857 862
subst 829 90 827 863 861
+ 185 5
+ 5 71
+ 866 17
= 867 1
+ 1 79
+ 5 77
= 870 8
refl 869
law 872
subst 871 79 134 859 873
+ 866 1
+ 5 72
= 875 876
spec 22 56 718
spec 877 5 878
subst 868 869 827 874 879
= 825 176
refl 810
law 882
subst 881 57 185 845 883
subst 826 865 827 880 884
subst 826 827 90 864 885
subst 826 90 18 132 886
mp 811 824 887
mp 58 809 888
intro 889
mp 76 132 890
intro 891
gen 892
mp 93 132 893
intro 894
dne 895
intro 896
gen 897
gen 898
gen 899
mp 98 808 900
intro 901
+ 144 56
+ 903 1
= 904 77
imp 905 38
all 906
imp 907 38
+ 163 71
+ 909 1
= 910 903
imp 911 38
all 912
imp 913 38
+ 903 8
= 915 77
spec 912 8 132
+ 909 18
= 918 185
+ 144 5
= 1 144
+ 163 17
= 1 922
refl 920
law 924
subst 923 920 71 132 925
refl 71
law 927
subst 921 71 920 926 928
+ 922 1
= 918 930
= 1 56
= 1 273
refl 57
law 934
subst 933 57 17 132 935
refl 17
law 937
subst 932 17 57 936 938
= 918 1
+ 5 238
+ 1 941
+ 920 57
+ 922 273
= 1 944
= 944 1
+ 5 144
+ 947 185
+ 17 163
+ 949 866
= 950 1
+ 1 238
+ 5 952
spec 27 238 838
+ 144 185
+ 5 955
+ 163 866
+ 17 957
= 958 25
= 957 1
+ 1 903
+ 5 909
= 962 8
+ 1 163
= 164 964
spec 15 144 132
spec 965 56 966
refl 961
law 968
subst 963 903 238 967 969
+ 163 8
+ 5 164
= 971 972
v n7
+ 974 8
+ 974 1
+ 5 976
= 975 977
all 978
spec 29 144 132
spec 979 1 980
spec 973 56 981
subst 960 961 952 970 982
refl 956
law 984
subst 959 955 952 983 985
+ 949 1
+ 17 164
= 987 988
spec 852 144 853
spec 989 185 990
subst 951 956 953 986 991
subst 951 953 942 954 992
+ 947 57
+ 949 273
= 995 987
refl 994
law 997
subst 996 57 185 845 998
+ 1 273
= 944 1000
spec 965 5 966
refl 943
law 1003
subst 1001 920 947 1002 1004
subst 946 994 948 999 1005
subst 946 948 942 993 1006
subst 945 943 942 1007 1004
+ 238 13
+ 71 163
+ 1010 162
= 1011 1
+ 1 947
+ 56 1013
+ 5 949
+ 71 1015
= 1016 1
+ 56 947
+ 1 1018
+ 71 949
+ 5 1020
= 1021 8
+ 71 25
= 1023 849
+ 144 8
+ 5 145
= 1025 1026
all 1027
spec 29 56 132
spec 1028 5 1029
spec 1024 144 1030
refl 1019
law 1032
subst 1022 1018 941 1031 1033
+ 71 8
= 1035 876
spec 1028 1 1029
spec 1036 947 1037
subst 1017 1019 942 1034 1038
+ 144 13
+ 56 1040
+ 163 162
+ 71 1042
= 1043 72
= 1042 1
+ 1 920
+ 5 922
= 1047 8
refl 1046
law 1049
subst 1048 920 947 1002 1050
spec 973 5 981
subst 1045 1046 1013 1051 1052
refl 1041
law 1054
subst 1044 1040 1013 1053 1055
+ 1010 1
+ 71 164
= 1057 1058
+ 920 1
= 1060 1025
all 1061
spec 23 56 132
spec 1062 144 1063
spec 1059 13 1064
subst 1012 1041 1014 1056 1065
subst 1012 1014 942 1039 1066
+ 238 8
+ 1010 18
= 1069 1057
= 25 176
spec 15 5 132
spec 1071 1 1072
refl 1068
law 1074
subst 1070 8 13 1073 1075
+ 1 18
= 918 1077
refl 915
law 1079
subst 1078 903 238 967 1080
subst 940 1068 1009 1076 1081
subst 940 1009 942 1067 1082
subst 940 942 943 1008 1083
subst 931 57 17 939 1084
subst 919 920 71 929 1085
mp 916 917 1086
intro 1087
mp 914 132 1088
intro 1089
gen 1090
mp 60 132 1091
intro 1092
dne 1093
mp 908 132 1094
intro 1095
gen 1096
mp 75 132 1097
intro 1098
dne 1099
intro 1100
intro 1101
gen 1102
gen 1103
gen 1104
gen 1105
mp 89 902 1106
intro 1107
= 72 17
imp 1109 38
all 1110
imp 1111 38
= 145 56
imp 1113 38
all 1114
imp 1115 38
= 1035 17
spec 1114 8 132
+ 144 18
= 1119 1
= 1119 13
= 1 71
= 1 816
refl 273
law 1124
subst 1123 273 56 132 1125
refl 56
law 1127
subst 1122 56 273 1126 1128
+ 1 866
+ 816 5
= 1 1131
= 1131 1
+ 17 144
+ 1134 5
= 1135 1
+ 5 842
spec 27 71 838
+ 17 920
= 1139 25
+ 1 144
= 145 1141
spec 15 71 132
spec 1142 1 1143
refl 876
law 1145
subst 1140 72 842 1144 1146
+ 1134 1
+ 17 145
= 1148 1149
spec 852 71 853
spec 1150 1 1151
subst 1136 876 1137 1147 1152
subst 1136 1137 1130 1138 1153
= 1131 13
spec 1142 5 1143
refl 812
law 1157
subst 1155 273 866 1156 1158
subst 1133 875 1130 1154 1159
subst 1132 812 1130 1160 1158
+ 71 13
+ 144 162
= 1163 1
+ 5 816
= 1165 8
refl 1000
law 1167
subst 1166 273 866 1156 1168
all 973
spec 29 71 132
spec 1170 1 1171
spec 1027 5 1172
subst 1164 1000 1130 1169 1173
= 1119 145
refl 1035
law 1176
subst 1175 8 13 1073 1177
subst 1120 1162 1130 1174 1178
subst 1120 1130 812 1161 1179
subst 1121 273 56 1129 1180
subst 1120 57 17 939 1181
mp 1117 1118 1182
intro 1183
mp 1116 132 1184
intro 1185
gen 1186
mp 60 132 1187
intro 1188
dne 1189
mp 1112 132 1190
intro 1191
gen 1192
mp 60 132 1193
intro 1194
dne 1195
intro 1196
intro 1197
gen 1198
gen 1199
gen 1200
mp 70 1108 1201
intro 1202
+ 5 0
= 1204 1
spec 50 0 132
= 773 1
add0 5
law 1208
subst 1207 5 1 132 1209
mp 1205 1206 1210
intro 1211
intro 1212
gen 1213
gen 1214
mp 55 1203 1215
intro 1216
spec 44 1 132
spec 3 1 132
mp 3 1218 1219
intro 1220
gen 1221
mp 47 1217 1222
intro 1223
+ 1 0
= 1225 1
spec 39 0 132
add0 1
law 1228
mp 1226 1227 1229
intro 1230
gen 1231
mp 42 1224 1232
intro 1233
+ 17 110
+ 5 110
= 1235 1236
imp 1237 32
imp 33 1238
all 1239
= 1204 1225
imp 1241 48
ind 33
subst 1207 1225 1 1229 132
= 1 773
refl 1204
law 1246
subst 1245 1204 5 1209 1247
subst 514 1204 1 1244 1248
intro 1249
mp 1242 1243 1250
= 691 9
inj 25 8
law 1253
+ 56 6
= 1255 1
addS 5 1
law 1257
subst 1256 1236 9 1258 132
= 1 1255
addS 17 1
law 1261
refl 1235
law 1263
subst 1260 1235 691 1262 1264
subst 694 1235 9 1259 1265
mp 1252 1254 1266
mp 31 132 1267
intro 1268
intro 1269
gen 1270
mp 1240 1251 1271
gen 1272
gen 1273
mp 36 1234 1274
intro 1275
+ 56 18
= 1277 1
+ 271 5
= 1279 1
+ 162 1
+ 17 57
= 221 1282
spec 852 17 853
spec 1283 1 1284
= 1279 13
spec 186 5 187
refl 19
law 1288
subst 1286 18 162 1287 1289
subst 1280 1281 26 1285 1290
= 1 1279
+ 56 25
= 272 1293
= 812 1035
all 1295
spec 23 17 132
spec 1296 5 1297
spec 1294 1 1298
subst 1292 19 20 1299 1289
subst 1278 19 26 1291 1300
gen 1301
gen 1302
gen 1303
mp 30 1276 1304
intro 1305
+ 18 110
+ 17 1236
= 1307 1308
imp 21 1309
all 1310
+ 8 0
+ 5 1225
= 1312 1313
ind 21
+ 18 0
= 1316 1
= 18 25
= 1 1204
refl 1225
law 1320
subst 1319 1225 1 1229 1321
refl 8
law 1323
subst 1318 1 1225 1322 1324
add0 8
law 1326
subst 1317 8 1313 1325 1327
mp 1314 1315 1328
+ 271 6
= 1330 1
s 19
s 1279
= 1333 1
s 20
s 1277
= 1336 1
+ 17 9
s 18
+ 56 1339
= 1340 57
+ 17 6
= 1 1342
refl 1236
law 1344
subst 1343 1236 9 1258 1345
refl 1338
law 1347
subst 1341 9 1236 1346 1348
= 1 1340
addS 17 8
law 1351
subst 1350 1338 1335 1352 1348
subst 1337 1338 1308 1349 1353
= 1333 110
refl 1332
law 1356
subst 1355 19 20 132 1357
subst 1334 1335 1308 1354 1358
addS 18 1
law 1360
subst 1331 1332 1308 1359 1361
intro 1362
gen 1363
mp 1311 1329 1364
gen 1365
gen 1366
mp 24 1306 1367
intro 1368
+ 110 5
= 1236 1370
imp 14 1371
all 1372
= 1225 2
ind 14
+ 0 5
= 1 1376
refl 2
law 1378
subst 1377 2 1 1219 1379
subst 1205 1 2 1380 1229
mp 1374 1375 1381
= 1342 1
= 1339 1
s 13
+ 6 17
= 1 1386
spec 11 1 132
spec 10 5 1388
refl 1370
law 1390
subst 1387 1370 1385 1389 1391
= 1339 110
refl 9
law 1394
subst 1393 8 13 132 1395
subst 1384 1385 1370 1392 1396
subst 1383 9 1370 1397 1258
intro 1398
gen 1399
mp 1373 1382 1400
gen 1401
mp 16 1369 1402
intro 1403
+ 6 110
s 1236
= 1405 1406
imp 10 1407
all 1408
+ 110 0
s 1225
= 1410 1411
ind 10
+ 6 0
= 1414 1
subst 645 1 1225 1322 670
add0 110
law 1417
subst 1415 110 1411 1416 1418
mp 1412 1413 1419
+ 99 6
= 1421 1
s 7
+ 99 5
s 1424
= 1425 1
s 9
s 1339
= 1428 110
refl 1427
law 1430
subst 1429 9 1236 1346 1431
= 1425 110
refl 1423
law 1434
subst 1433 7 9 132 1435
subst 1426 1427 1406 1432 1436
addS 6 1
law 1438
subst 1422 1423 1406 1437 1439
intro 1440
gen 1441
mp 1409 1420 1442
gen 1443
mp 12 1404 1444
intro 1445
+ 0 110
= 1447 110
imp 3 1448
all 1449
+ 0 0
= 1451 0
ind 3
add0 0
law 1454
mp 1452 1453 1455
+ 0 6
= 1457 1
s 2
s 1376
= 1460 110
refl 1459
law 1462
subst 1461 2 1 132 1463
addS 0 1
law 1465
subst 1458 1459 110 1464 1466
intro 1467
gen 1468
mp 1450 1456 1469
mp 4 1446 1470"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((n0 + n4) = (n2 + n1)) → False)) → False)) → ((((∀ n4 : Nat, (((n0 + n4) = (n2 + n1)) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = 0))) → (((∃ n4 : Nat, ((n3 + n4) = n2)) → (∃ n4 : Nat, ((n0 + n4) = (n2 + n1)))) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n2 + n1))) → (∃ n4 : Nat, ((n3 + n4) = n2))))))))) :=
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
