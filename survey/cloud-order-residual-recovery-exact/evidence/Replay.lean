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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 10 0
= 2 0
imp 11 12
v n1
s 14
+ 15 2
v n5
= 16 17
imp 18 6
all 19
imp 20 6
* 4 14
+ 22 2
v n2
= 23 24
imp 25 6
imp 21 26
imp 27 6
imp 28 6
all 29
imp 30 6
imp 9 31
imp 32 6
imp 13 33
imp 34 6
* 10 4
+ 36 2
= 37 24
imp 38 6
all 39
imp 40 6
+ 10 2
= 42 14
imp 43 6
all 44
imp 45 6
imp 41 46
imp 46 41
imp 48 6
imp 47 49
imp 50 6
imp 35 51
imp 9 52
all 53
all 54
all 55
all 56
= 16 15
imp 58 6
all 59
imp 60 6
all 61
+ 24 10
+ 63 2
+ 4 14
= 64 65
imp 66 6
all 67
imp 68 6
imp 69 6
+ 4 1
+ 71 14
+ 72 2
+ 10 0
+ 74 24
= 73 75
imp 76 6
all 77
imp 78 6
+ 14 1
+ 4 80
+ 81 2
+ 24 0
+ 10 83
= 82 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 79 89
imp 90 6
imp 70 91
all 92
all 93
all 94
all 95
imp 96 6
imp 62 97
imp 98 6
imp 99 6
imp 57 100
imp 101 6"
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
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 193 6
imp 200 80
all 201
imp 202 80
all 203
s 98
= 7 205
imp 206 80
all 207
imp 208 80
* 205 1
+ 210 5
= 211 17
imp 212 80
all 213
imp 214 80
imp 215 80
imp 209 216
imp 217 80
imp 218 80
all 219
imp 220 80
all 221
all 222
= 7 98
imp 224 80
all 225
imp 226 80
+ 66 1
= 228 98
imp 229 80
imp 227 230
imp 231 80
imp 232 80
all 233
imp 234 80
imp 235 80
all 236
imp 237 80
imp 197 238
all 239
all 240
= 17 0
= 1 98
imp 242 243
= 193 98
imp 245 80
all 246
imp 247 80
* 98 1
+ 249 5
= 250 113
imp 251 80
all 252
imp 253 80
imp 254 80
imp 227 255
imp 256 80
imp 248 257
imp 258 80
imp 244 259
imp 260 80
imp 232 261
all 262
all 263
all 264
all 265
= 5 0
= 1 17
imp 267 268
= 193 17
imp 270 80
all 271
imp 272 80
= 7 17
imp 274 80
all 275
imp 276 80
+ 67 5
= 278 98
imp 279 80
all 280
imp 281 80
imp 282 80
imp 277 283
imp 284 80
imp 273 285
imp 286 80
imp 269 287
imp 288 80
imp 289 80
all 290
imp 291 80
all 292
all 293
imp 177 277
all 295
all 296
s 113
+ 298 1
v n5
s 300
= 299 301
imp 302 80
all 303
imp 304 80
* 298 5
+ 306 98
= 307 300
* 298 1
+ 309 17
= 310 300
imp 311 181
imp 308 312
imp 305 313
all 314
all 315
all 316
all 317
all 318
all 319
+ 205 1
= 321 300
imp 322 80
all 323
imp 324 80
* 113 98
+ 326 17
= 327 300
imp 328 80
imp 325 329
imp 330 80
= 7 300
imp 332 80
all 333
imp 334 80
* 113 5
+ 336 1
= 337 300
imp 338 80
imp 335 339
imp 340 80
= 98 5
= 17 1
imp 343 80
imp 342 344
imp 345 80
imp 341 346
imp 331 347
all 348
all 349
all 350
all 351
all 352
all 353
imp 242 267
= 7 113
imp 356 80
all 357
imp 358 80
* 98 17
+ 360 1
= 361 113
imp 362 80
imp 359 363
imp 364 80
imp 365 80
all 366
imp 367 80
imp 248 368
imp 369 80
imp 355 370
imp 371 80
imp 261 232
imp 372 373
imp 248 374
all 375
all 376
all 377
all 378
imp 261 229
imp 372 380
all 381
all 382
all 383
all 384
imp 267 168
imp 273 235
imp 387 80
imp 386 388
imp 389 80
all 230
imp 391 80
imp 390 392
all 393
all 394
all 395
= 299 98
imp 397 80
all 398
imp 399 80
s 119
+ 401 1
= 402 121
imp 403 80
all 404
imp 405 80
imp 94 406
imp 400 407
all 408
all 409
all 410
all 411
* 17 6
= 321 413
imp 414 80
all 415
imp 416 80
imp 390 417
imp 273 418
all 419
all 420
all 421
+ 134 1
= 423 113
imp 424 80
all 425
imp 426 80
imp 181 427
imp 427 181
imp 429 80
imp 428 430
imp 431 80
imp 372 432
imp 248 433
all 434
all 435
all 436
all 437
= 193 113
imp 439 80
all 440
imp 441 80
= 98 0
imp 443 168
= 337 17
imp 445 80
imp 335 446
imp 447 80
imp 448 80
all 449
imp 450 80
imp 442 451
imp 452 80
imp 444 453
imp 454 80
* 98 113
+ 456 1
= 457 17
imp 458 80
all 459
imp 460 80
imp 461 107
imp 107 461
imp 463 80
imp 462 464
imp 465 80
imp 455 466
imp 442 467
all 468
all 469
all 470
all 471
= 7 6
imp 473 80
all 474
imp 475 80
all 476
+ 17 98
+ 478 1
+ 113 5
= 479 480
imp 481 80
all 482
imp 483 80
imp 484 80
+ 113 51
+ 486 5
+ 487 1
+ 98 0
+ 489 17
= 488 490
imp 491 80
all 492
imp 493 80
+ 5 51
+ 113 495
+ 496 1
+ 17 0
+ 98 498
= 497 499
imp 500 80
all 501
imp 502 80
imp 503 80
imp 494 504
imp 505 80
imp 485 506
all 507
all 508
all 509
all 510
imp 511 80
imp 477 512
imp 513 80
hyp
mp 472 515 515
mp 477 515 515
mp 511 517 515
intro 518
mp 514 516 519
intro 520
intro 521
s 480
+ 523 1
= 524 490
imp 525 80
all 526
imp 527 80
= 488 523
imp 529 80
all 530
imp 531 80
+ 300 51
+ 533 17
+ 534 1
+ 300 17
s 536
= 535 537
imp 538 80
all 539
imp 540 80
+ 537 1
= 542 5
imp 543 80
all 544
imp 545 80
= 535 5
imp 547 80
all 548
imp 549 80
imp 546 550
imp 541 551
+ 498 5
v n6
+ 554 51
+ 555 98
+ 556 1
= 557 17
imp 558 80
all 559
imp 560 80
= 557 5
imp 562 80
all 563
imp 564 80
imp 94 565
imp 561 566
all 567
s 99
+ 98 51
+ 570 1
spec 111 571 515
spec 568 569 572
spec 552 553 573
= 571 569
= 487 1
imp 576 550
spec 96 571 515
spec 577 569 578
+ 1 98
+ 51 580
= 1 523
= 523 1
+ 580 51
+ 5 113
+ 585 51
= 586 1
+ 51 98
+ 1 588
+ 5 193
+ 51 8
= 590 591
spec 34 1 515
spec 33 51 593
spec 592 98 594
+ 1 570
+ 5 486
= 597 8
+ 1 113
= 114 599
spec 15 98 515
spec 600 51 601
refl 596
law 603
subst 598 570 588 602 604
+ 585 1
+ 5 114
= 606 607
spec 23 1 515
spec 22 98 609
spec 608 51 610
subst 587 596 589 605 611
subst 587 589 581 595 612
s 580
= 1 586
+ 580 0
s 616
+ 585 0
s 618
= 619 170
add0 580
law 621
refl 617
law 623
subst 620 616 580 622 624
addS 580 0
law 626
subst 587 617 614 625 627
refl 584
law 629
subst 615 584 614 628 630
= 523 170
spec 600 1 601
refl 569
law 634
subst 632 99 580 633 635
subst 583 614 584 631 636
subst 583 584 581 613 637
subst 582 569 581 638 635
+ 588 1
+ 51 113
+ 641 5
= 642 1
+ 51 99
+ 51 480
= 645 193
refl 644
law 647
subst 646 99 580 633 648
+ 641 1
+ 51 114
= 650 651
+ 51 5
+ 653 1
= 654 591
all 655
spec 23 51 515
spec 656 98 657
spec 652 1 658
subst 643 644 581 649 659
= 487 13
refl 571
law 662
subst 661 570 588 602 663
subst 576 640 581 660 664
subst 576 581 569 639 665
mp 575 579 666
mp 532 574 667
= 479 490
imp 669 80
all 670
imp 671 80
= 524 478
imp 673 80
all 674
imp 675 80
+ 98 113
= 542 677
imp 678 80
all 679
imp 680 80
+ 677 1
= 682 5
imp 683 80
all 684
imp 685 80
imp 686 546
imp 681 687
+ 554 98
s 689
+ 690 1
= 691 17
imp 692 80
all 693
imp 694 80
= 691 5
imp 696 80
all 697
imp 698 80
imp 94 699
imp 695 700
all 701
+ 5 17
spec 111 569 515
spec 702 703 704
spec 688 553 705
imp 686 80
= 7 677
imp 708 80
all 709
imp 710 80
imp 707 711
spec 296 703 515
spec 712 99 713
mp 485 714 515
mp 676 706 715
= 703 553
= 478 1
imp 718 686
spec 96 703 515
spec 719 553 720
= 1 490
= 490 1
= 99 580
spec 15 17 515
spec 724 5 725
= 490 42
add0 17
law 728
refl 553
law 730
subst 727 498 17 729 731
subst 723 18 703 726 732
subst 722 553 703 733 731
mp 717 721 734
mp 672 716 735
mp 528 668 736
mp 494 515 737
= 524 499
imp 739 80
all 740
imp 741 80
= 497 523
imp 743 80
all 744
imp 745 80
+ 17 51
+ 300 747
+ 748 1
= 749 537
imp 750 80
all 751
imp 752 80
= 749 5
imp 754 80
all 755
imp 756 80
imp 546 757
imp 753 758
+ 5 0
+ 17 760
+ 554 570
+ 762 1
= 763 17
imp 764 80
all 765
imp 766 80
= 763 5
imp 768 80
all 769
imp 770 80
imp 94 771
imp 767 772
all 773
+ 1 51
+ 98 775
spec 111 776 515
spec 774 569 777
spec 759 761 778
= 776 569
= 496 1
imp 781 757
spec 96 776 515
spec 782 569 783
+ 98 193
+ 113 653
= 786 1
+ 113 193
= 788 651
+ 300 8
+ 300 1
+ 5 791
= 790 792
all 793
spec 34 98 515
spec 794 51 795
spec 789 1 796
subst 787 644 581 649 797
= 496 114
spec 15 1 515
spec 14 51 800
refl 776
law 802
subst 799 775 193 801 803
subst 781 785 581 798 804
subst 781 581 569 639 805
mp 780 784 806
mp 746 779 807
= 479 499
imp 809 80
all 810
imp 811 80
spec 688 761 705
mp 676 813 715
= 703 761
spec 719 761 720
= 1 499
= 499 1
= 499 99
add0 5
law 820
refl 761
law 822
subst 819 760 5 821 823
subst 818 18 703 726 824
subst 817 761 703 825 823
mp 815 816 826
mp 812 814 827
mp 742 808 828
mp 503 738 829
intro 830
intro 831
gen 832
gen 833
gen 834
gen 835
mp 511 522 836
intro 837
spec 83 170 515
gen 839
mp 477 838 840
intro 841
+ 326 1
= 843 17
imp 844 80
all 845
imp 846 80
imp 107 847
imp 847 107
imp 849 80
imp 848 850
= 193 300
imp 852 80
all 853
imp 854 80
= 113 0
imp 856 267
= 7 554
imp 858 80
all 859
imp 860 80
* 300 17
+ 862 1
= 863 98
imp 864 80
imp 861 865
imp 866 80
imp 867 80
all 868
imp 869 80
imp 855 870
imp 871 80
imp 857 872
imp 873 80
* 300 5
+ 875 1
= 876 98
imp 877 80
all 878
imp 879 80
imp 181 880
imp 880 181
imp 882 80
imp 881 883
imp 884 80
imp 874 885
imp 855 886
= 193 554
imp 888 80
all 889
imp 890 80
= 300 0
imp 892 267
v n7
= 7 894
imp 895 80
all 896
imp 897 80
* 554 17
+ 899 1
= 900 113
imp 901 80
imp 898 902
imp 903 80
imp 904 80
all 905
imp 906 80
imp 891 907
imp 908 80
imp 893 909
imp 910 80
* 554 5
+ 912 1
= 913 113
imp 914 80
all 915
imp 916 80
imp 181 917
imp 917 181
imp 919 80
imp 918 920
imp 921 80
imp 911 922
imp 891 923
all 924
= 361 300
imp 926 80
imp 359 927
imp 928 80
imp 929 80
all 930
imp 931 80
imp 248 932
imp 933 80
imp 355 934
imp 935 80
= 423 300
imp 937 80
all 938
imp 939 80
imp 181 940
imp 940 181
imp 942 80
imp 941 943
imp 944 80
imp 936 945
imp 248 946
all 947
all 948
spec 437 5 515
spec 949 98 950
spec 925 1 951
spec 887 17 952
mp 442 953 515
mp 455 954 515
mp 849 515 515
intro 956
intro 957
mp 851 955 958
intro 959
dne 960
= 8 98
imp 962 80
all 963
imp 964 80
* 17 98
= 1 326
* 113 1
* 1 113
= 968 969
spec 63 98 515
spec 970 17 971
refl 360
law 973
subst 967 360 966 972 974
subst 965 966 360 975 515
mp 847 961 976
intro 977
mp 462 515 978
mp 848 515 515
intro 980
intro 981
mp 851 955 982
intro 983
dne 984
mp 107 985 515
subst 965 360 966 972 986
intro 987
mp 463 979 988
intro 989
intro 990
intro 991
gen 992
gen 993
gen 994
gen 995
mp 472 842 996
intro 997
all 363
imp 999 80
= 423 360
imp 1001 80
all 1002
imp 1003 80
= 133 326
imp 1005 80
all 1006
imp 1007 80
= 843 5
imp 1009 80
all 1010
imp 1011 80
= 133 5
imp 1013 80
all 1014
imp 1015 80
imp 1012 1016
imp 1008 1017
* 300 98
+ 1019 1
= 1020 17
imp 1021 80
all 1022
imp 1023 80
= 1020 5
imp 1025 80
all 1026
imp 1027 80
imp 94 1028
imp 1024 1029
all 1030
spec 111 67 515
spec 1031 66 1032
spec 1018 98 1033
= 99 98
imp 1035 80
all 1036
imp 1037 80
= 114 113
imp 1039 80
all 1040
imp 1041 80
= 133 336
imp 1043 80
all 1044
imp 1045 80
imp 94 1046
imp 1042 1047
= 791 300
imp 1049 80
all 1050
imp 1051 80
= 863 875
imp 1053 80
all 1054
imp 1055 80
imp 94 1056
imp 1052 1057
all 1058
+ 554 1
= 1060 98
imp 1061 80
all 1062
imp 1063 80
= 900 134
imp 1065 80
all 1066
imp 1067 80
imp 94 1068
imp 1064 1069
all 1070
all 1071
spec 143 17 515
spec 1072 17 1073
spec 1059 1 1074
spec 1048 5 1075
spec 83 17 515
mp 1038 1076 1077
mp 181 1078 515
mp 1004 1034 1079
imp 341 80
all 1081
imp 1082 80
imp 442 1083
imp 1084 80
imp 444 1085
imp 1086 80
all 339
imp 1088 80
imp 1087 1089
= 228 554
imp 1091 80
imp 227 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
imp 273 1097
imp 1098 80
imp 386 1099
imp 1100 80
all 1092
imp 1102 80
imp 1101 1103
all 1104
spec 395 98 515
spec 1105 17 1106
spec 1090 5 1107
mp 372 1108 515
mp 1000 1080 1109
intro 1110
mp 428 515 1111
= 299 113
imp 1113 80
all 1114
imp 1115 80
spec 158 98 515
= 299 134
imp 1118 80
all 1119
imp 1120 80
+ 301 1
= 1122 132
imp 1123 80
all 1124
imp 1125 80
= 1122 5
imp 1127 80
all 1128
imp 1129 80
imp 1016 1130
imp 1126 1131
s 554
+ 1133 1
= 1134 17
imp 1135 80
all 1136
imp 1137 80
= 1134 5
imp 1139 80
all 1140
imp 1141 80
imp 94 1142
imp 1138 1143
all 1144
spec 111 205 515
spec 1145 67 1146
spec 1132 98 1147
* 98 145
+ 1149 1
= 1150 134
imp 1151 80
all 1152
imp 1153 80
= 299 1149
imp 1155 80
all 1156
imp 1157 80
* 113 205
= 1122 1159
imp 1160 80
all 1161
imp 1162 80
+ 1159 1
= 1164 5
imp 1165 80
all 1166
imp 1167 80
imp 1168 1130
imp 1163 1169
spec 1145 413 1146
spec 1170 67 1171
* 113 6
= 1122 1173
imp 1174 80
all 1175
imp 1176 80
imp 1087 1177
imp 442 1178
= 1134 413
imp 1180 80
all 1181
imp 1182 80
imp 1101 1183
imp 273 1184
all 1185
spec 421 98 515
spec 1186 17 1187
spec 1179 5 1188
mp 248 1189 515
mp 372 1190 515
mp 1158 1172 1191
= 321 5
imp 1193 80
all 1194
imp 1195 80
= 1164 336
imp 1197 80
all 1198
imp 1199 80
imp 1196 1200
imp 1042 1201
spec 1059 6 1074
spec 1202 1 1203
mp 1038 1204 1077
imp 181 80
spec 296 1 515
spec 295 5 1207
mp 1206 1208 515
mp 163 1205 1209
mp 1154 1192 1210
mp 1121 1148 1211
mp 427 1212 515
mp 1116 1117 1213
intro 1214
dne 1215
intro 1216
mp 429 1112 1217
intro 1218
intro 1219
intro 1220
gen 1221
gen 1222
gen 1223
gen 1224
mp 438 998 1225
intro 1226
mp 387 515 515
intro 1228
intro 1229
mp 389 515 1230
intro 1231
dne 1232
mp 273 1233 515
+ 5 360
s 1235
+ 1236 1
= 1237 1149
imp 1238 80
all 1239
imp 1240 80
= 299 1236
imp 1242 80
all 1243
imp 1244 80
+ 17 326
s 1246
= 1122 1247
imp 1248 80
all 1249
imp 1250 80
+ 1247 1
= 1252 5
imp 1253 80
all 1254
imp 1255 80
imp 1256 1130
imp 1251 1257
+ 1 66
s 1259
spec 1145 1260 1146
spec 1258 413 1261
= 205 1260
= 298 1
imp 1264 1130
spec 96 205 515
spec 1265 1260 1266
= 298 170
= 113 1
+ 360 5
= 1270 1
* 5 17
+ 1 1272
= 1 1235
= 1235 8
* 1 98
= 249 1276
spec 63 17 515
spec 1277 5 1278
refl 1259
law 1280
subst 1275 66 1272 1279 1281
subst 1274 1259 1273 1282 1281
+ 1272 1
+ 966 1
+ 1 966
= 1285 1286
spec 15 1272 515
spec 1287 1 1288
= 1270 13
refl 228
law 1291
subst 1290 66 1272 1279 1292
subst 1271 1284 1273 1289 1293
subst 1271 1273 1259 1283 1294
= 1 1270
subst 1296 228 98 515 1292
subst 1269 228 1259 1295 1297
refl 205
law 1299
subst 1268 98 1259 1298 1300
mp 1263 1267 1301
mp 1245 1262 1302
+ 98 360
+ 1304 1
= 1305 1149
imp 1306 80
all 1307
imp 1308 80
= 1237 1304
imp 1310 80
all 1311
imp 1312 80
+ 113 326
= 1252 1314
imp 1315 80
all 1316
imp 1317 80
+ 1314 1
= 1319 5
imp 1320 80
all 1321
imp 1322 80
imp 1323 1256
imp 1318 1324
* 300 113
+ 98 1326
s 1327
+ 1328 1
= 1329 17
imp 1330 80
all 1331
imp 1332 80
= 1329 5
imp 1334 80
all 1335
imp 1336 80
imp 94 1337
imp 1333 1338
all 1339
+ 17 66
spec 111 1260 515
spec 1340 1341 1342
spec 1325 413 1343
= 361 360
imp 1345 80
all 1346
imp 1347 80
= 146 113
imp 1349 80
all 1350
imp 1351 80
= 1252 480
imp 1353 80
all 1354
imp 1355 80
imp 1012 1356
imp 1352 1357
+ 98 17
s 1359
+ 1360 1
+ 300 5
= 1361 1362
imp 1363 80
all 1364
imp 1365 80
imp 94 1366
imp 325 1367
all 1368
spec 411 1 515
spec 410 17 1370
spec 1369 66 1371
spec 1358 66 1372
mp 227 1373 515
spec 83 66 515
mp 1348 1374 1375
mp 1313 1344 1376
= 1341 413
= 1304 1
imp 1379 1323
spec 96 1341 515
spec 1380 413 1381
+ 1272 17
= 1 1149
= 1149 1
* 17 653
+ 51 17
* 98 1387
= 1388 1
+ 17 1272
spec 724 1272 725
* 17 51
+ 1392 66
* 98 51
+ 1394 360
= 1395 1
= 1304 99
refl 1341
law 1398
subst 1397 66 1272 1279 1399
+ 1 360
= 1395 1401
spec 53 17 515
refl 1393
law 1404
subst 1402 1392 17 1403 1405
subst 1396 1341 1390 1400 1406
* 98 193
+ 1394 249
= 1408 1409
* 113 8
+ 336 968
= 1411 1412
all 1413
spec 71 17 515
spec 1414 51 1415
spec 1410 5 1416
subst 1389 1393 1390 1407 1417
subst 1389 1390 1383 1391 1418
= 1149 249
= 145 1
= 25 42
spec 15 5 515
spec 1422 51 1423
= 1 747
= 747 1
s 760
s 498
= 1428 170
refl 1427
law 1430
subst 1429 760 5 821 1431
addS 5 0
law 1433
subst 1426 1427 6 1432 1434
refl 495
law 1436
subst 1425 495 6 1435 1437
subst 1421 495 653 1424 1438
refl 413
law 1440
subst 1420 6 653 1439 1441
subst 1385 1386 1383 1419 1442
subst 1384 413 1383 1443 1441
subst 1379 1390 1383 1391 1400
subst 1379 1383 413 1444 1445
mp 1378 1382 1446
mp 1309 1377 1447
mp 1241 1303 1448
intro 1449
mp 229 515 515
intro 1451
intro 1452
mp 231 515 1453
intro 1454
dne 1455
mp 229 1450 1456
intro 1457
mp 227 515 515
intro 1459
intro 1460
mp 231 515 1461
intro 1462
dne 1463
mp 227 1458 1464
intro 1465
mp 232 1466 515
mp 1158 515 1467
intro 1468
gen 1469
mp 234 1234 1470
intro 1471
dne 1472
intro 1473
intro 1474
gen 1475
gen 1476
gen 1477
mp 422 1227 1478
intro 1479
+ 298 17
+ 1481 1
= 1482 121
imp 1483 80
all 1484
imp 1485 80
= 402 1481
imp 1487 80
all 1488
imp 1489 80
+ 300 98
s 1491
+ 1492 1
+ 301 98
= 1493 1494
imp 1495 80
all 1496
imp 1497 80
+ 1494 1
= 1499 5
imp 1500 80
all 1501
imp 1502 80
= 1493 5
imp 1504 80
all 1505
imp 1506 80
imp 1503 1507
imp 1498 1508
+ 554 113
s 1510
+ 1511 1
= 1512 17
imp 1513 80
all 1514
imp 1515 80
= 1512 5
imp 1517 80
all 1518
imp 1519 80
imp 94 1520
imp 1516 1521
all 1522
+ 205 5
s 121
spec 111 1525 515
spec 1523 1524 1526
spec 1509 25 1527
= 1525 1524
= 401 1
imp 1530 1507
spec 96 1525 515
spec 1531 1524 1532
= 1 1481
s 114
= 299 1535
spec 11 98 515
spec 1536 5 1537
refl 1524
law 1539
subst 1534 1524 1525 1538 1540
mp 1529 1533 1541
mp 1490 1528 1542
= 1122 113
imp 1544 80
all 1545
imp 1546 80
= 1499 480
imp 1548 80
all 1549
imp 1550 80
imp 107 1551
imp 1547 1552
= 1134 300
imp 1554 80
all 1555
imp 1556 80
+ 1133 17
+ 1558 1
= 1559 1362
imp 1560 80
all 1561
imp 1562 80
imp 94 1563
imp 1557 1564
all 1565
s 894
+ 1567 1
= 1568 98
imp 1569 80
all 1570
imp 1571 80
+ 1567 17
+ 1573 1
= 1574 121
imp 1575 80
all 1576
imp 1577 80
imp 94 1578
imp 1572 1579
all 1580
all 1581
spec 130 205 515
spec 1582 17 1583
spec 1566 5 1584
spec 1553 1 1585
mp 400 1586 515
mp 94 1587 515
mp 1486 1543 1588
intro 1589
intro 1590
gen 1591
gen 1592
gen 1593
gen 1594
mp 412 1480 1595
intro 1596
imp 261 80
all 1598
= 1 113
imp 267 1600
= 278 300
imp 1602 80
all 1603
imp 1604 80
imp 1605 80
imp 277 1606
imp 1607 80
imp 273 1608
imp 1609 80
imp 1601 1610
imp 1611 80
imp 1612 80
all 1613
imp 1614 80
spec 293 17 515
spec 1615 5 1616
spec 363 1 515
imp 443 242
= 843 300
imp 1620 80
imp 335 1621
imp 1622 80
imp 1623 80
all 1624
imp 1625 80
imp 442 1626
imp 1627 80
imp 1619 1628
imp 1629 80
imp 443 1600
+ 968 5
= 1632 300
imp 1633 80
all 1634
imp 1635 80
imp 1636 80
imp 359 1637
imp 1638 80
imp 442 1639
imp 1640 80
imp 1631 1641
imp 1642 80
imp 1643 362
imp 1630 1644
= 863 554
imp 1646 80
imp 861 1647
imp 1648 80
imp 1649 80
all 1650
imp 1651 80
imp 855 1652
imp 1653 80
imp 857 1654
imp 1655 80
= 1 300
imp 856 1657
* 300 1
+ 1659 5
= 1660 554
imp 1661 80
all 1662
imp 1663 80
imp 1664 80
imp 335 1665
imp 1666 80
imp 855 1667
imp 1668 80
imp 1658 1669
imp 1670 80
imp 1671 338
imp 1656 1672
all 1673
= 361 894
imp 1675 80
imp 359 1676
imp 1677 80
imp 1678 80
all 1679
imp 1680 80
imp 248 1681
imp 1682 80
imp 355 1683
imp 1684 80
= 1 554
imp 242 1686
= 250 894
imp 1688 80
all 1689
imp 1690 80
imp 1691 80
imp 227 1692
imp 1693 80
imp 248 1694
imp 1695 80
imp 1687 1696
imp 1697 80
imp 1698 1091
imp 1685 1699
all 1700
all 1701
spec 384 98 515
spec 1702 17 1703
spec 1674 5 1704
spec 1645 1 1705
mp 372 1706 515
mp 261 1707 515
mp 229 1618 1708
intro 1709
mp 1000 515 1710
intro 1711
gen 1712
mp 1599 1617 1713
intro 1714
dne 1715
intro 1716
gen 1717
gen 1718
gen 1719
mp 396 1597 1720
intro 1721
imp 242 80
imp 1643 365
imp 1630 1724
imp 442 1725
imp 1671 341
imp 1656 1727
imp 855 1728
all 1729
imp 1698 1094
imp 1685 1731
imp 248 1732
all 1733
all 1734
spec 378 98 515
spec 1735 17 1736
spec 1730 5 1737
spec 1726 1 1738
= 0 17
imp 1740 80
= 2 98
imp 1742 80
all 1743
imp 1744 80
= 0 1
imp 1746 80
imp 1747 197
imp 88 1748
spec 187 0 515
spec 1749 17 1750
spec 88 17 515
mp 1745 1751 1752
refl 0
law 1754
subst 168 0 17 515 1755
mp 242 515 1756
intro 1757
mp 1741 1753 1758
mp 248 1739 1759
mp 372 1760 515
mp 261 1761 515
mp 231 1762 1453
intro 1763
dne 1764
mp 229 515 1765
intro 1766
mp 244 515 515
intro 1768
intro 1769
mp 260 515 1770
intro 1771
dne 1772
mp 242 1773 515
spec 3 1 515
= 360 1
* 0 5
spec 49 5 515
* 1 17
= 360 1779
refl 66
law 1781
subst 1780 17 0 515 1782
subst 1776 1777 0 1778 1783
subst 1290 66 0 1784 1292
subst 1271 2 1 1775 1785
subst 1271 1 98 1774 1786
mp 229 515 1787
intro 1788
mp 1723 1767 1789
intro 1790
dne 1791
intro 1792
intro 1793
gen 1794
gen 1795
gen 1796
gen 1797
mp 385 1722 1798
intro 1799
mp 369 515 515
intro 1801
intro 1802
mp 371 515 1803
intro 1804
dne 1805
mp 248 1806 515
= 1270 113
imp 1808 80
imp 1352 1809
imp 1810 80
+ 968 17
= 1812 300
imp 1813 80
all 1814
imp 1815 80
imp 1816 80
imp 1352 1817
imp 1818 80
imp 325 1814
imp 1820 80
+ 1326 1
= 1822 554
imp 1823 80
imp 861 1824
imp 1825 80
= 98 1
= 5 17
imp 1828 80
imp 1827 1829
= 146 300
imp 1831 80
all 1832
imp 1833 80
+ 326 5
= 1835 300
imp 1836 80
imp 1834 1837
imp 1838 80
= 321 554
imp 1840 80
all 1841
imp 1842 80
+ 1326 17
= 1844 554
imp 1845 80
imp 1843 1846
imp 1847 80
= 876 554
imp 1849 80
imp 861 1850
imp 1851 80
= 113 5
imp 1853 344
imp 1854 80
imp 1852 1855
imp 1848 1856
= 299 894
imp 1858 80
all 1859
imp 1860 80
* 554 300
+ 1862 98
= 1863 894
imp 1864 80
imp 1861 1865
imp 1866 80
= 913 894
imp 1868 80
imp 898 1869
imp 1870 80
= 300 5
imp 1827 80
imp 1872 1873
imp 1874 80
imp 1871 1875
imp 1867 1876
all 1877
v n8
= 321 1879
imp 1880 80
all 1881
imp 1882 80
* 894 554
+ 1884 17
= 1885 1879
imp 1886 80
imp 1883 1887
imp 1888 80
= 7 1879
imp 1890 80
all 1891
imp 1892 80
* 894 5
+ 1894 1
= 1895 1879
imp 1896 80
imp 1893 1897
imp 1898 80
= 554 5
imp 1900 344
imp 1901 80
imp 1899 1902
imp 1889 1903
all 1904
all 1905
v n9
= 321 1907
imp 1908 80
all 1909
imp 1910 80
* 1879 98
+ 1912 17
= 1913 1907
imp 1914 80
imp 1911 1915
imp 1916 80
= 7 1907
imp 1918 80
all 1919
imp 1920 80
* 1879 5
+ 1922 1
= 1923 1907
imp 1924 80
imp 1921 1925
imp 1926 80
imp 1927 346
imp 1917 1928
all 1929
all 1930
all 1931
v n10
= 327 1933
imp 1934 80
imp 325 1935
imp 1936 80
= 337 1933
imp 1938 80
imp 335 1939
imp 1940 80
imp 1941 346
imp 1937 1942
all 1943
all 1944
all 1945
all 1946
spec 353 300 515
spec 1947 113 1948
spec 1932 98 1949
spec 1906 5 1950
spec 1878 1 1951
spec 1857 17 1952
mp 1839 1953 515
mp 1821 1954 515
mp 1828 515 515
intro 1956
intro 1957
mp 1830 1955 1958
intro 1959
dne 1960
subst 1826 5 17 1961 515
intro 1962
mp 325 515 515
mp 1813 1964 515
intro 1965
mp 1821 1963 1966
mp 331 515 1967
intro 1968
gen 1969
mp 1815 515 1970
intro 1971
dne 1972
intro 1973
mp 1816 515 515
intro 1975
intro 1976
mp 1818 515 1977
intro 1978
dne 1979
mp 1816 1974 1980
intro 1981
mp 1352 515 515
intro 1983
intro 1984
mp 1818 515 1985
intro 1986
dne 1987
mp 1352 1982 1988
intro 1989
= 5 113
imp 443 1991
imp 442 1819
imp 1993 80
imp 1992 1994
mp 1993 515 515
intro 1996
intro 1997
mp 1995 515 1998
intro 1999
dne 2000
mp 442 2001 515
mp 1819 1990 2002
intro 2003
mp 362 515 515
intro 2005
intro 2006
mp 364 515 2007
intro 2008
dne 2009
mp 362 2004 2010
intro 2011
mp 359 515 515
intro 2013
intro 2014
mp 364 515 2015
intro 2016
dne 2017
mp 359 2012 2018
intro 2019
mp 365 2020 515
mp 1811 515 2021
intro 2022
gen 2023
mp 367 1807 2024
intro 2025
dne 2026
intro 2027
intro 2028
intro 2029
gen 2030
gen 2031
gen 2032
gen 2033
mp 379 1800 2034
intro 2035
= 300 170
imp 2037 80
all 2038
spec 198 113 515
= 193 205
imp 2041 80
all 2042
imp 2043 80
= 193 298
imp 2045 80
all 2046
imp 2047 80
= 299 5
imp 2049 80
all 2050
imp 2051 80
imp 2052 197
imp 2048 2053
imp 94 197
imp 273 2055
all 2056
spec 111 51 515
spec 2057 145 2058
spec 2054 113 2059
imp 88 203
spec 152 0 515
spec 2061 17 2062
mp 1745 2063 1752
mp 2044 2060 2064
intro 1964
intro 2066
mp 330 515 2067
intro 2068
dne 2069
mp 325 2065 2070
mp 855 2040 2071
= 113 17
imp 342 80
imp 2073 2074
imp 2075 80
= 299 6
imp 2077 80
all 2078
imp 2079 80
* 170 113
+ 2081 98
= 2082 554
imp 2083 80
imp 2080 2084
imp 2085 80
* 170 17
+ 2087 5
= 2088 554
imp 2089 80
imp 150 2090
imp 2091 80
= 99 300
imp 2093 80
all 2094
imp 2095 80
= 791 98
imp 2097 80
all 2098
imp 2099 80
= 1060 5
imp 2101 80
all 2102
imp 2103 80
= 8 554
imp 2105 80
all 2106
imp 2107 80
= 300 1
imp 2108 2109
imp 2104 2110
spec 191 113 515
spec 2111 17 2112
= 321 145
imp 2114 80
all 2115
imp 2116 80
* 6 98
+ 2118 17
= 2119 894
+ 55 113
= 2121 894
= 8 113
imp 2123 80
all 2124
imp 2125 80
imp 2122 2126
imp 2120 2127
imp 2117 2128
= 299 205
imp 2130 80
all 2131
imp 2132 80
* 145 5
+ 2134 98
= 2135 1879
* 145 1
+ 2137 300
= 2138 1879
imp 2139 181
imp 2136 2140
imp 2133 2141
all 2142
= 1122 298
imp 2144 80
all 2145
imp 2146 80
* 205 5
+ 2148 113
= 2149 1907
+ 210 17
= 2151 1907
imp 2152 181
imp 2150 2153
imp 2147 2154
all 2155
all 2156
= 307 1933
= 310 1933
imp 2159 181
imp 2158 2160
imp 305 2161
all 2162
all 2163
all 2164
v n11
= 307 2166
= 310 2166
imp 2168 181
imp 2167 2169
imp 305 2170
all 2171
all 2172
all 2173
all 2174
spec 319 554 515
spec 2175 1 2176
spec 2165 5 2177
spec 2157 98 2178
spec 2143 17 2179
spec 2129 113 2180
mp 150 2181 515
mp 2089 2182 515
mp 2083 2183 515
mp 2100 2113 2184
= 1122 145
imp 2186 80
all 2187
imp 2188 80
* 6 300
+ 2190 113
= 2191 894
+ 55 17
= 2193 894
imp 2194 2108
imp 2192 2195
imp 2189 2196
= 1134 205
imp 2198 80
all 2199
imp 2200 80
+ 2134 300
= 2202 1879
+ 2137 98
= 2204 1879
imp 2205 181
imp 2203 2206
imp 2201 2207
all 2208
= 1568 298
imp 2210 80
all 2211
imp 2212 80
+ 2148 554
= 2214 1907
imp 2215 2153
imp 2213 2216
all 2217
all 2218
spec 2165 98 2177
spec 2219 5 2220
spec 2209 113 2221
spec 2197 17 2222
mp 2080 2223 515
mp 2083 2224 515
mp 2089 2225 515
mp 2096 2185 2226
mp 2073 515 2227
+ 2081 5
= 2082 2229
= 599 42
imp 2231 2073
+ 1 300
= 2233 13
imp 2234 1872
all 2235
spec 46 98 515
spec 2236 5 2237
spec 2232 2081 2238
= 2191 1
= 894 1
= 2119 2193
refl 113
law 2243
subst 1657 113 17 2227 2244
refl 2088
law 2246
subst 2242 17 113 2245 2247
= 1 2119
subst 2249 2088 554 515 2247
subst 2241 2088 2229 2248 2250
subst 2240 554 2229 2251 515
mp 2230 2239 2252
mp 342 2228 2253
intro 2254
intro 2255
mp 2089 515 515
intro 2257
intro 2258
mp 2091 515 2259
intro 2260
dne 2261
mp 2089 2256 2262
intro 2263
mp 150 515 515
intro 2265
intro 2266
mp 2091 515 2267
intro 2268
dne 2269
mp 150 2264 2270
intro 2271
+ 1276 17
= 2273 894
imp 2274 80
imp 1196 2275
imp 2276 80
subst 2277 300 170 515 515
mp 2092 2272 2278
intro 2279
mp 2083 515 515
intro 2281
intro 2282
mp 2085 515 2283
intro 2284
dne 2285
mp 2083 2280 2286
intro 2287
mp 2080 515 515
intro 2289
intro 2290
mp 2085 515 2291
intro 2292
dne 2293
mp 2080 2288 2294
intro 2295
* 1 300
+ 2297 113
= 2298 894
imp 2299 80
imp 1130 2300
imp 2301 80
subst 2302 300 170 515 515
mp 2086 2296 2303
mp 2076 515 2304
intro 2305
gen 2306
mp 2039 2072 2307
intro 2308
dne 2309
intro 2310
intro 2311
gen 2312
gen 2313
gen 2314
gen 2315
gen 2316
gen 2317
mp 354 2036 2318
intro 2319
* 301 17
+ 2321 113
s 2322
+ 2323 1
= 2324 2322
imp 2325 80
all 2326
imp 2327 80
spec 158 307 515
* 301 5
+ 2330 98
+ 2331 1
= 2332 2322
imp 2333 80
all 2334
imp 2335 80
= 2324 2331
imp 2337 80
all 2338
imp 2339 80
* 1133 98
+ 2341 300
s 2342
+ 2343 1
* 1133 17
+ 2345 113
= 2344 2346
imp 2347 80
all 2348
imp 2349 80
+ 2346 1
= 2351 5
imp 2352 80
all 2353
imp 2354 80
= 2344 5
imp 2356 80
all 2357
imp 2358 80
imp 2355 2359
imp 2350 2360
* 1567 113
+ 2362 554
s 2363
+ 2364 1
= 2365 17
imp 2366 80
all 2367
imp 2368 80
= 2365 5
imp 2370 80
all 2371
imp 2372 80
imp 94 2373
imp 2369 2374
all 2375
s 307
spec 111 2377 515
spec 2376 310 2378
spec 2361 307 2379
+ 2321 301
+ 2381 1
= 2382 2331
imp 2383 80
all 2384
imp 2385 80
= 2324 2381
imp 2387 80
all 2388
imp 2389 80
+ 2341 1133
= 2344 2391
imp 2392 80
all 2393
imp 2394 80
+ 2391 1
= 2396 5
imp 2397 80
all 2398
imp 2399 80
imp 2400 2359
imp 2395 2401
+ 306 298
spec 2376 2403 2378
spec 2402 310 2404
+ 2321 298
+ 2406 1
= 2407 2381
imp 2408 80
all 2409
imp 2410 80
= 2324 2406
imp 2412 80
all 2413
imp 2414 80
+ 2341 301
= 2344 2416
imp 2417 80
all 2418
imp 2419 80
+ 2416 1
= 2421 5
imp 2422 80
all 2423
imp 2424 80
imp 2425 2359
imp 2420 2426
+ 306 205
spec 2376 2428 2378
spec 2427 2403 2429
= 2377 2428
= 2323 1
imp 2432 2359
spec 96 2377 515
spec 2433 2428 2434
= 1 2406
addS 306 98
law 2437
refl 2428
law 2439
subst 2436 2428 2377 2438 2440
mp 2431 2435 2441
mp 2415 2430 2442
+ 2321 1
= 2444 2321
imp 2445 80
all 2446
imp 2447 80
+ 2341 1
= 2449 2341
imp 2450 80
all 2451
imp 2452 80
+ 2341 5
= 2421 2454
imp 2455 80
all 2456
imp 2457 80
imp 1130 2458
imp 2453 2459
+ 2362 1
= 2461 2362
imp 2462 80
all 2463
imp 2464 80
+ 2362 17
+ 2466 1
+ 2362 5
= 2467 2468
imp 2469 80
all 2470
imp 2471 80
imp 94 2472
imp 2465 2473
all 2474
s 1879
* 2476 300
+ 2477 1
= 2478 98
imp 2479 80
all 2480
imp 2481 80
+ 2477 17
+ 2483 1
= 2484 121
imp 2485 80
all 2486
imp 2487 80
imp 94 2488
imp 2482 2489
all 2490
all 2491
spec 130 306 515
spec 2492 306 2493
spec 2475 205 2494
spec 2460 298 2495
spec 83 306 515
mp 2448 2496 2497
mp 305 2498 515
mp 2411 2443 2499
mp 2390 2405 2500
+ 2330 1
= 2502 2331
imp 2503 80
all 2504
imp 2505 80
= 2382 2330
imp 2507 80
all 2508
imp 2509 80
= 2396 2345
imp 2511 80
all 2512
imp 2513 80
+ 2345 1
= 2515 5
imp 2516 80
all 2517
imp 2518 80
imp 2519 2400
imp 2514 2520
+ 2362 1567
+ 2522 1
= 2523 17
imp 2524 80
all 2525
imp 2526 80
= 2523 5
imp 2528 80
all 2529
imp 2530 80
imp 94 2531
imp 2527 2532
all 2533
spec 111 2403 515
spec 2534 309 2535
spec 2521 310 2536
* 301 145
+ 2538 1
= 2539 2330
imp 2540 80
all 2541
imp 2542 80
= 2382 2538
imp 2544 80
all 2545
imp 2546 80
* 1133 205
= 2396 2548
imp 2549 80
all 2550
imp 2551 80
+ 2548 1
= 2553 5
imp 2554 80
all 2555
imp 2556 80
imp 2557 2400
imp 2552 2558
* 298 6
spec 2534 2560 2535
spec 2559 309 2561
= 2403 2560
= 2381 1
imp 2564 2400
spec 96 2403 515
spec 2565 2560 2566
= 1 2538
mulS 298 5
law 2569
refl 2560
law 2571
subst 2568 2560 2403 2570 2572
mp 2563 2567 2573
mp 2547 2562 2574
= 1122 301
imp 2576 80
all 2577
imp 2578 80
= 1134 1133
imp 2580 80
all 2581
imp 2582 80
* 1133 5
= 2553 2584
imp 2585 80
all 2586
imp 2587 80
imp 1196 2588
imp 2583 2589
= 1568 1567
imp 2591 80
all 2592
imp 2593 80
* 1567 17
+ 2595 1
* 1567 5
= 2596 2597
imp 2598 80
all 2599
imp 2600 80
imp 94 2601
imp 2594 2602
all 2603
+ 2476 1
= 2605 98
imp 2606 80
all 2607
imp 2608 80
* 2476 17
+ 2610 1
= 2611 134
imp 2612 80
all 2613
imp 2614 80
imp 94 2615
imp 2609 2616
all 2617
all 2618
spec 143 298 515
spec 2619 298 2620
spec 2604 6 2621
spec 2590 1 2622
spec 83 298 515
mp 2579 2623 2624
mp 163 2625 515
mp 2543 2575 2626
mp 2510 2537 2627
= 310 310
spec 2504 17 515
refl 310
law 2631
mp 2629 2630 2632
intro 2633
mp 2506 2628 2634
mp 2386 2501 2635
mp 2340 2380 2636
= 310 307
= 2331 1
imp 2639 2355
spec 96 310 515
spec 2640 307 2641
= 1 2322
refl 307
law 2644
subst 2643 307 300 515 2645
subst 2639 300 307 2646 515
mp 2638 2642 2647
mp 2336 2637 2648
mp 2328 2329 2649
intro 2650
mp 163 2651 1209
intro 2652
dne 2653
intro 2654
intro 2655
intro 2656
gen 2657
gen 2658
gen 2659
gen 2660
gen 2661
gen 2662
mp 320 2320 2663
intro 2664
= 1 5
imp 2666 80
spec 187 1 515
spec 186 5 2668
imp 107 80
imp 2670 965
spec 183 5 515
spec 2671 1 2672
mp 177 2673 515
mp 181 2669 2674
imp 343 107
spec 96 5 515
spec 2676 1 2677
refl 1
law 2679
subst 2666 1 5 515 2680
mp 90 2678 2681
mp 94 515 2682
intro 2683
mp 2667 2675 2684
intro 2685
gen 2686
gen 2687
mp 297 2665 2688
intro 2689
= 228 113
imp 2691 80
imp 227 2692
imp 2693 80
imp 2694 80
all 2695
imp 2696 80
imp 2697 80
all 2698
imp 2699 80
imp 197 2700
spec 240 5 515
spec 2701 1 2702
spec 1749 1 1750
spec 88 1 515
mp 88 2704 2705
subst 168 0 1 515 1755
mp 168 515 2707
intro 2708
mp 1747 2706 2709
mp 197 2703 2710
imp 1599 80
imp 1643 80
all 2713
imp 2714 80
spec 2713 1 515
imp 365 1643
imp 341 1671
all 2718
imp 1094 1698
all 2720
all 2721
spec 265 98 515
spec 2722 17 2723
spec 2719 5 2724
spec 2717 1 2725
mp 232 2726 515
mp 261 2716 2727
intro 2728
mp 2715 515 2729
intro 2730
gen 2731
mp 234 515 2732
intro 2733
dne 2734
mp 2712 515 2735
intro 2736
gen 2737
mp 237 2711 2738
intro 2739
dne 2740
mp 292 515 2741
intro 2742
= 5 5
imp 168 2744
+ 56 17
= 2746 17
imp 2747 80
all 2748
imp 2749 80
imp 2750 80
imp 163 2751
imp 2752 80
imp 197 2753
imp 2754 80
imp 2745 2755
imp 2756 80
spec 290 5 515
refl 5
law 2759
intro 2760
mp 2745 515 2761
imp 197 1747
spec 166 0 515
spec 2763 1 2764
mp 197 2765 515
subst 2666 1 0 515 2680
mp 1746 2766 2767
intro 2768
dne 2769
intro 2770
mp 2754 2762 2771
intro 2772
mp 2757 2758 2773
intro 2774
mp 292 515 2775
intro 2776
mp 169 2743 2777
intro 2778
dne 2779
gen 2780
gen 2781
mp 294 2690 2782
intro 2783
spec 2763 17 2764
= 193 145
imp 2786 80
all 2787
imp 2788 80
imp 163 197
imp 2789 2790
spec 2057 170 2058
spec 2791 17 2792
spec 2061 1 2062
mp 88 2794 2705
mp 203 2793 2795
mp 227 2796 1464
mp 248 2785 2797
refl 17
law 2799
subst 243 17 0 515 2800
mp 1740 2798 2801
intro 2802
dne 2803
intro 2804
mp 244 515 2805
mp 227 515 1464
spec 252 5 515
mp 229 2808 1456
intro 2809
mp 254 2807 2810
intro 2811
intro 2812
mp 258 2806 2813
intro 2814
intro 2815
gen 2816
gen 2817
gen 2818
gen 2819
mp 266 2784 2820
intro 2821
spec 198 1 515
mp 197 2823 515
imp 359 425
imp 2825 80
imp 2826 80
all 2827
imp 2828 80
imp 2829 80
all 2830
imp 2831 80
= 228 300
imp 2833 80
imp 227 2834
imp 2835 80
imp 2836 80
all 2837
imp 2838 80
imp 2839 80
all 2840
imp 2841 80
subst 268 5 170 515 2760
= 7 145
imp 2844 80
all 2845
imp 2846 80
+ 2137 5
= 2848 113
imp 2849 80
all 2850
imp 2851 80
imp 2852 80
imp 2847 2853
imp 2854 80
imp 2855 80
all 2856
spec 222 1 515
spec 221 17 2858
= 7 298
imp 2860 80
all 2861
imp 2862 80
+ 2148 1
= 2864 300
imp 2865 80
imp 2863 2866
imp 2867 80
imp 2868 80
all 2869
imp 2870 80
imp 2871 80
all 2872
imp 2873 80
= 7 301
imp 2875 80
all 2876
imp 2877 80
+ 306 1
= 2879 554
imp 2880 80
imp 2878 2881
imp 2882 80
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
all 2887
imp 2888 80
spec 2887 1 515
= 146 205
imp 2891 80
all 2892
imp 2893 80
imp 2894 2850
imp 2895 80
spec 2869 5 515
mp 2894 515 515
mp 2849 2898 515
intro 2899
mp 2896 2897 2900
intro 2901
mp 2871 2890 2902
intro 2903
mp 2889 515 2904
intro 2905
gen 2906
mp 2851 515 2907
intro 2908
dne 2909
intro 2910
mp 2852 515 515
intro 2912
intro 2913
mp 2854 515 2914
intro 2915
dne 2916
mp 2852 2911 2917
intro 2918
mp 2847 515 515
intro 2920
intro 2921
mp 2854 515 2922
intro 2923
dne 2924
mp 2847 2919 2925
intro 2926
mp 2855 2927 515
mp 2874 515 2928
intro 2929
gen 2930
mp 2857 2859 2931
intro 2932
dne 2933
subst 2842 170 5 2843 2934
mp 2832 515 2935
intro 2936
gen 2937
mp 173 2824 2938
intro 2939
dne 2940
intro 2941
gen 2942
gen 2943
mp 241 2822 2944
intro 2945
= 211 145
imp 2947 80
all 2948
imp 2949 80
imp 2950 80
imp 209 2951
imp 2952 80
imp 2953 80
all 2954
imp 2955 80
imp 221 2956
all 2957
= 2848 0
imp 2959 80
all 2960
imp 2961 80
imp 2962 80
imp 2847 2963
imp 2964 80
imp 2965 80
all 2966
imp 2967 80
ind 221
+ 55 0
= 2970 0
imp 2971 80
all 2972
imp 2973 80
imp 2974 80
imp 203 2975
imp 2976 80
spec 2966 0 515
spec 203 1 515
mp 203 515 2979
* 170 0
+ 2981 0
= 2982 0
spec 2972 0 515
* 6 0
+ 2985 0
= 2986 1
mul0 170
law 2988
add0 2981
law 2990
subst 2987 2981 0 2989 2991
mp 2983 2984 2992
intro 2993
mp 2974 2980 2994
intro 2995
mp 2977 2978 2996
intro 2997
mp 2968 2969 2998
+ 309 5
= 3000 205
imp 3001 80
all 3002
imp 3003 80
imp 3004 80
imp 2863 3005
imp 3006 80
imp 3007 80
all 3008
imp 3009 80
mp 215 515 515
intro 3011
intro 3012
mp 217 515 3013
intro 3014
dne 3015
* 301 1
+ 3017 5
= 3018 298
imp 3019 80
all 3020
imp 3021 80
imp 3022 80
imp 2878 3023
imp 3024 80
imp 3025 80
all 3026
imp 3027 80
= 6 205
imp 3029 80
s 145
+ 3031 1
= 3032 298
imp 3033 80
all 3034
imp 3035 80
+ 309 145
= 3037 205
imp 3038 80
all 3039
imp 3040 80
imp 3041 80
imp 3036 3042
imp 3043 80
spec 3026 6 515
= 146 298
imp 3046 80
all 3047
imp 3048 80
imp 1421 80
s 205
+ 3051 1
= 3052 5
imp 3053 80
all 3054
imp 3055 80
imp 3050 3056
imp 1196 3057
spec 187 6 515
spec 3058 205 3059
mp 3049 3060 515
mp 3030 3061 515
mp 3036 515 3062
+ 210 6
= 3064 145
spec 3039 1 515
+ 306 145
= 3067 1
s 211
+ 306 17
s 3070
= 3071 170
refl 3069
law 3073
subst 3072 211 17 515 3074
addS 210 5
law 3076
subst 3068 3069 145 3075 3077
mp 3065 3066 3078
intro 3079
mp 3041 3063 3080
intro 3081
mp 3044 3045 3082
intro 3083
mp 3028 515 3084
intro 3085
+ 309 0
= 3087 205
imp 3088 80
all 3089
imp 3090 80
imp 3091 80
imp 2048 3092
imp 3093 80
spec 3026 0 515
spec 203 98 515
mp 2048 515 3096
* 205 170
+ 3098 0
= 3099 145
spec 3089 170 515
+ 2560 0
= 3102 1
+ 210 205
= 2403 1
+ 61 1
+ 61 145
= 3106 3107
= 1 298
= 1 145
refl 6
law 3111
subst 3110 6 205 515 3112
subst 3109 205 6 3113 1300
+ 55 6
refl 3115
law 3116
subst 3108 6 205 3114 3117
subst 3105 3064 145 3078 3118
mulS 205 1
law 3120
add0 3098
law 3122
subst 3103 3098 3104 3121 3123
subst 3103 3104 145 3119 3124
mp 3100 3101 3125
intro 3126
mp 3091 3097 3127
intro 3128
mp 3094 3095 3129
intro 3130
mp 3028 515 3131
intro 3132
mp 3030 3086 3133
intro 3134
dne 3135
mp 3028 515 3136
intro 3137
gen 3138
mp 214 3016 3139
intro 3140
dne 3141
intro 3142
mp 209 515 515
intro 3144
intro 3145
mp 217 515 3146
intro 3147
dne 3148
mp 209 3143 3149
mp 3010 515 3150
intro 3151
gen 3152
mp 220 515 3153
intro 3154
dne 3155
intro 3156
gen 3157
mp 2958 2999 3158
gen 3159
mp 223 2946 3160
intro 3161
gen 2795
mp 204 3162 3163
intro 3164
spec 175 1 515
mp 169 3166 2769
intro 3167
gen 3168
mp 199 3165 3169
intro 3170
= 146 17
imp 3172 80
all 3173
imp 3174 80
spec 158 5 515
= 321 17
imp 3177 80
all 3178
imp 3179 80
imp 94 1196
imp 3180 3181
= 299 17
imp 3183 80
all 3184
imp 3185 80
imp 94 2052
imp 3186 3187
all 3188
spec 111 6 515
spec 3189 1 3190
spec 3182 5 3191
imp 344 1196
imp 107 3193
spec 187 5 515
spec 3194 1 3195
mp 94 3196 515
mp 164 3197 515
mp 163 3192 3198
mp 181 3199 515
mp 3175 3176 3200
intro 3201
dne 3202
intro 3203
intro 3204
gen 3205
gen 3206
mp 192 3171 3207
intro 3208
mp 169 3166 515
spec 398 1 515
+ 298 5
= 3212 1
= 1 119
refl 121
law 3215
subst 3214 121 17 515 3216
subst 243 17 121 3217 2800
= 3212 114
+ 98 170
+ 113 6
= 1 3221
= 3221 1
= 3221 114
= 6 1
= 1 495
= 495 1
+ 1 0
s 3228
= 1427 170
add0 1
law 3231
refl 3229
law 3233
subst 3230 3228 1 3232 3234
addS 1 0
law 3236
subst 3227 3229 170 3235 3237
refl 775
law 3239
subst 3226 775 170 3238 3240
subst 3225 775 193 801 3241
refl 3220
law 3243
subst 3224 170 193 3242 3244
subst 3223 785 581 798 3245
subst 3222 3220 581 3246 3244
= 3212 13
= 1 486
= 486 1
s 489
+ 113 0
s 3252
= 3253 170
add0 98
law 3255
refl 3251
law 3257
subst 3254 489 98 3256 3258
addS 98 0
law 3260
subst 3250 3251 205 3259 3261
refl 570
law 3263
subst 3249 570 205 3262 3264
subst 1264 570 588 602 3265
refl 321
law 3267
subst 3248 205 588 3266 3268
subst 3213 640 581 660 3269
subst 3213 581 3220 3247 3270
subst 3219 170 5 2843 3271
subst 3213 121 17 3218 3272
mp 3177 3211 3273
intro 3274
mp 400 515 3275
intro 3276
gen 3277
mp 173 3210 3278
intro 3279
dne 3280
mp 3180 515 3281
intro 3282
= 98 99
= 1 489
refl 498
law 3286
subst 3285 498 17 729 3287
subst 3284 0 1 2767 3288
subst 1827 25 5 515 3289
mp 37 515 3290
intro 3291
dne 3292
mp 3180 515 3293
intro 3294
mp 169 3283 3295
intro 3296
dne 3297
mp 3180 515 3298
intro 3299
gen 3300
mp 93 515 3301
intro 3302
dne 3303
intro 3304
intro 3305
gen 3306
gen 3307
mp 188 3209 3308
intro 3309
imp 163 80
= 8 145
imp 3312 80
all 3313
imp 3314 80
imp 3311 3315
all 3316
imp 183 3317
all 3318
imp 88 80
= 8 0
imp 3321 80
all 3322
imp 3323 80
imp 3320 3324
all 3325
ind 183
mp 88 515 2705
intro 3328
dne 3329
intro 3330
gen 3331
mp 3326 3327 3332
= 25 205
imp 3334 80
all 3335
imp 3336 80
= 8 298
imp 3338 80
all 3339
imp 3340 80
spec 152 1 515
spec 151 17 3342
= 114 5
imp 3344 80
all 3345
imp 3346 80
imp 3347 80
imp 3348 2126
spec 3349 1 515
imp 3347 2080
spec 152 17 515
spec 3351 1 3352
mp 107 3353 515
subst 2052 170 5 2843 3354
mp 3180 515 3355
intro 3356
mp 2670 3350 3357
mp 965 3343 3358
subst 3341 170 5 2843 3359
mp 3337 515 3360
intro 3361
gen 3362
mp 173 3210 3363
intro 3364
dne 3365
mp 3315 515 3366
intro 3367
= 8 205
imp 3369 80
all 3370
imp 3371 80
spec 88 6 515
subst 3372 0 1 2767 3373
mp 3315 515 3374
intro 3375
mp 169 3368 3376
intro 3377
dne 3378
intro 3379
gen 3380
intro 3381
gen 3382
mp 3319 3333 3383
mp 184 3310 3384
intro 3385
= 170 0
imp 3387 80
= 6 170
imp 3389 80
all 3390
imp 3391 80
imp 3388 3392
imp 175 3393
all 3394
= 0 0
imp 3396 80
= 0 170
imp 3398 80
all 3399
imp 3400 80
imp 3397 3401
ind 175
mp 3396 515 1755
intro 3404
dne 3405
intro 3406
mp 3402 3403 3407
= 170 170
spec 3390 1 515
refl 170
law 3411
mp 3409 3410 3412
intro 3413
intro 3414
intro 3415
gen 3416
mp 3395 3408 3417
mp 176 3386 3418
intro 3419
mp 163 3192 515
spec 96 1 515
spec 95 5 3422
subst 268 5 1 515 2760
mp 2666 3423 3424
mp 181 3421 3425
mp 3175 3176 3426
intro 3427
intro 3428
gen 3429
gen 3430
mp 167 3420 3431
intro 3432
nz 1
law 3434
+ 5 170
= 3436 760
+ 1 6
= 3438 3228
= 6 0
imp 3439 3440
+ 1 145
= 3442 13
= 145 5
imp 3443 3444
all 3445
spec 46 170 515
spec 3446 0 3447
spec 3441 5 3448
+ 17 6
= 3450 1
+ 145 5
= 3452 1
= 1 498
refl 760
law 3455
subst 3454 760 5 821 3456
subst 3453 5 760 3457 515
+ 51 13
= 1 3452
+ 1387 5
= 3461 1
+ 51 18
= 3463 193
spec 1422 1 1423
refl 591
law 3466
subst 3464 8 13 3465 3467
+ 1387 1
+ 51 25
= 3469 3470
spec 656 5 657
spec 3471 1 3472
subst 3462 591 3459 3468 3473
= 3452 13
refl 7
law 3476
subst 3475 6 653 1439 3477
subst 3453 654 3459 3474 3478
subst 3460 7 3459 3479 3477
+ 17 653
= 3481 1
+ 17 193
= 3483 3470
+ 98 8
+ 5 99
= 3485 3486
all 3487
spec 34 5 515
spec 3488 51 3489
spec 3484 1 3490
subst 3482 591 3459 3468 3491
= 3450 25
refl 3436
law 3494
subst 3493 170 193 3242 3495
subst 3451 590 3459 3492 3496
subst 3451 3459 7 3480 3497
subst 3451 7 760 3458 3498
mp 3437 3449 3499
mp 3387 3435 3500
mp 80 515 3501
intro 3502
gen 3503
mp 156 515 3504
intro 3505
dne 3506
intro 3507
gen 3508
mp 159 3433 3509
intro 3510
spec 2115 1 515
= 1524 170
= 1 121
refl 25
law 3515
subst 3514 25 5 515 3516
subst 268 5 25 3517 2760
= 1524 1
+ 51 42
s 25
= 1 1525
= 1525 1
+ 42 51
+ 5 98
+ 3525 51
= 3526 1
+ 1 1387
spec 592 17 594
+ 1 747
+ 5 570
= 3531 8
spec 724 51 725
refl 3530
law 3534
subst 3532 747 1387 3533 3535
+ 3525 1
= 3537 3486
spec 22 17 609
spec 3538 51 3539
subst 3527 3530 3528 3536 3540
subst 3527 3528 3520 3529 3541
s 42
= 1 3526
+ 42 0
s 3545
+ 3525 0
s 3547
= 3548 170
add0 42
law 3550
refl 3546
law 3552
subst 3549 3545 42 3551 3553
addS 42 0
law 3555
subst 3527 3546 3543 3554 3556
refl 3524
law 3558
subst 3544 3524 3543 3557 3559
= 1525 170
spec 724 1 725
refl 3521
law 3563
subst 3561 25 42 3562 3564
subst 3523 3543 3524 3560 3565
subst 3523 3524 3520 3542 3566
subst 3522 3521 3520 3567 3564
+ 588 5
= 3569 1
+ 51 121
= 3571 193
refl 3470
law 3573
subst 3572 25 42 3562 3574
= 640 644
spec 656 17 657
spec 3576 1 3577
subst 3570 3470 3520 3575 3578
= 1524 13
= 205 1
= 1 570
= 570 1
= 3251 170
refl 1428
law 3585
subst 3584 498 17 729 3586
addS 17 0
law 3588
subst 3583 1428 145 3587 3589
refl 747
law 3591
subst 3582 747 145 3590 3592
subst 3581 747 1387 3533 3593
refl 146
law 3595
subst 3580 145 1387 3594 3596
subst 3519 3469 3520 3579 3597
subst 3519 3520 3521 3568 3598
subst 3513 25 5 3518 3599
mp 147 3512 3600
intro 3601
mp 2117 515 3602
intro 3603
gen 3604
mp 93 515 3605
intro 3606
dne 3607
intro 3608
gen 3609
gen 3610
mp 153 3511 3611
intro 3612
= 1020 132
imp 3614 80
all 3615
imp 3616 80
* 554 113
+ 3618 1
= 3619 1019
imp 3620 80
all 3621
imp 3622 80
* 5 98
+ 3624 968
+ 1019 3625
= 3626 132
spec 3621 3625 515
* 17 113
+ 3629 61
+ 3618 3630
= 3631 1276
+ 554 17
= 1 3633
refl 1362
law 3635
subst 3634 1362 113 515 3636
subst 1657 113 1362 3637 2244
* 3633 5
+ 3629 3639
+ 3618 3640
* 3633 1
= 3641 3642
= 1 480
refl 99
law 3645
subst 3644 99 17 515 3646
subst 243 17 99 3647 2800
= 3641 1
* 98 300
+ 3624 3650
+ 2297 3651
+ 61 3652
* 1362 99
* 3633 480
= 1 3655
= 3655 1
+ 5 300
* 3658 580
+ 17 554
* 3660 585
= 3661 1
+ 61 3624
+ 2297 3650
+ 3663 3664
+ 1272 3629
* 5 554
* 113 554
+ 3667 3668
+ 3666 3669
= 3670 1
+ 3624 3664
+ 61 3672
+ 3629 3669
+ 1272 3674
= 3675 1284
+ 3667 1
+ 3629 3677
+ 3629 1
+ 3667 3679
= 3678 3680
+ 3650 8
+ 3650 1
+ 5 3683
= 3682 3684
all 3685
spec 34 3624 515
spec 3686 2297 3687
spec 3681 3650 3688
refl 3673
law 3690
subst 3676 3672 3652 3689 3691
+ 3666 1
+ 1272 3679
= 3693 3694
+ 966 5
+ 3696 1
+ 966 8
= 3697 3698
all 3699
spec 23 61 515
spec 3700 3624 3701
spec 3695 3664 3702
subst 3671 3673 3653 3692 3703
* 5 580
* 300 580
+ 3705 3706
* 17 585
* 554 585
+ 3708 3709
= 3710 1
+ 3663 3706
+ 3666 3709
= 3713 3693
= 3709 1
+ 1659 1019
+ 912 3618
= 3717 1
+ 2297 1019
+ 3667 3618
= 3720 3677
* 554 1
* 1 554
= 3722 3723
spec 63 300 515
spec 3724 98 3725
refl 3719
law 3727
subst 3721 1019 3650 3726 3728
+ 1 3618
= 3717 3730
spec 3724 1 3725
refl 3716
law 3733
subst 3731 1659 2297 3732 3734
subst 3718 3719 3664 3729 3735
* 554 8
+ 912 3722
= 3737 3738
* 894 8
* 894 1
+ 1894 3741
= 3740 3742
all 3743
spec 71 300 515
spec 3744 1 3745
spec 3739 98 3746
subst 3715 3716 3664 3736 3747
refl 3712
law 3749
subst 3714 3706 3664 3748 3750
+ 1 3709
= 3710 3752
= 3708 1
+ 56 3624
+ 66 3629
+ 1 3629
= 3756 3757
= 67 1779
spec 63 5 515
spec 3759 1 3760
refl 3755
law 3762
subst 3758 56 61 3761 3763
* 98 8
+ 134 249
= 3765 3766
all 3767
spec 71 5 515
spec 3768 1 3769
spec 69 98 3770
subst 3754 3755 3663 3764 3771
refl 3707
law 3773
subst 3753 3705 3663 3772 3774
subst 3711 3712 3665 3751 3775
* 3660 1
+ 67 3722
= 3777 3778
* 121 1
+ 249 56
= 3780 3781
all 3782
spec 77 5 515
spec 3783 300 3784
spec 3779 580 3785
subst 3662 3707 3665 3776 3786
subst 3662 3665 3653 3704 3787
* 3658 99
* 3660 480
= 3790 3777
refl 3789
law 3792
subst 3791 99 580 633 3793
* 1 480
= 3655 3795
+ 1 554
= 1060 3797
spec 15 300 515
spec 3798 5 3799
refl 3654
law 3801
subst 3796 1362 3658 3800 3802
subst 3657 3789 3659 3794 3803
subst 3657 3659 3653 3788 3804
subst 3656 3654 3653 3805 3802
+ 2297 3624
+ 61 3807
+ 3650 3808
+ 3667 3629
+ 1272 3810
+ 3668 3811
= 3812 1
+ 3650 3807
+ 61 3814
+ 3668 3810
+ 1272 3816
= 3817 1284
= 3816 1
+ 3650 3624
+ 2297 3820
+ 3668 3629
+ 3667 3822
= 3823 3677
+ 3668 1
+ 1 3668
= 3825 3826
spec 15 3650 515
spec 3827 3624 3828
refl 3821
law 3830
subst 3824 3820 3651 3829 3831
+ 3668 3677
+ 3667 3825
= 3833 3834
* 300 894
+ 3836 8
+ 3836 1
+ 5 3838
= 3837 3839
all 3840
spec 34 3650 515
spec 3841 2297 3842
spec 3835 3624 3843
subst 3819 3821 3652 3832 3844
refl 3815
law 3846
subst 3818 3814 3652 3845 3847
+ 3668 1284
+ 1272 3825
= 3849 3850
spec 3841 61 3842
spec 3851 3807 3852
subst 3813 3815 3653 3848 3853
* 1362 1
+ 3624 3855
+ 3650 3856
+ 3668 3640
= 3858 3825
= 3640 1
+ 61 2297
+ 3624 3861
+ 1272 3667
+ 3629 3863
= 3864 1
+ 3624 2297
+ 61 3866
+ 3629 3667
+ 1272 3868
= 3869 1284
= 3679 3757
spec 15 3624 515
spec 3871 2297 3872
refl 3867
law 3874
subst 3870 3866 3807 3873 3875
+ 3629 1284
= 3877 3694
spec 3686 61 3687
spec 3878 2297 3879
subst 3865 3867 3808 3876 3880
= 3640 3679
= 3639 1
* 3658 1
* 3660 5
= 3885 1
+ 56 1659
+ 66 912
= 3888 1
+ 61 1659
+ 1272 912
= 3891 1284
refl 3890
law 3893
subst 3892 1659 2297 3732 3894
+ 1 912
= 3888 3896
refl 3887
law 3898
subst 3897 56 61 3761 3899
subst 3889 3890 3861 3895 3900
spec 3779 1 3785
subst 3886 3887 3861 3901 3902
= 3639 61
refl 3855
law 3905
subst 3904 1362 3658 3800 3906
subst 3883 3884 3861 3903 3907
refl 3856
law 3909
subst 3882 3855 3861 3908 3910
subst 3860 3862 3808 3881 3911
refl 3857
law 3913
subst 3859 3856 3808 3912 3914
+ 1 3640
= 3641 3916
+ 1019 3856
refl 3918
law 3919
subst 3917 1019 3650 3726 3920
subst 3649 3857 3809 3915 3921
subst 3649 3809 3653 3854 3922
subst 3649 3653 3654 3806 3923
subst 3643 99 17 3648 3924
subst 3632 1362 113 3638 3925
mp 3627 3628 3926
intro 3927
mp 3623 515 3928
intro 3929
gen 3930
mp 102 515 3931
intro 3932
dne 3933
mp 3617 515 3934
intro 3935
gen 3936
mp 117 515 3937
intro 3938
dne 3939
intro 3940
intro 3941
gen 3942
gen 3943
gen 3944
gen 3945
mp 144 3613 3946
intro 3947
+ 1491 1
= 3949 119
imp 3950 80
all 3951
imp 3952 80
+ 1510 1
= 3954 1491
imp 3955 80
all 3956
imp 3957 80
+ 1491 8
= 3959 119
spec 3956 8 515
+ 1510 18
= 3962 580
+ 3633 1
= 3962 3964
= 3962 1
+ 98 300
+ 5 3967
+ 1 3968
+ 1362 99
+ 3633 480
= 1 3971
= 3971 1
+ 3658 580
+ 3660 585
= 3975 1
+ 1 3967
+ 5 3977
spec 3488 1 3489
spec 32 3967 3979
+ 300 580
+ 5 3981
+ 554 585
+ 17 3983
= 3984 25
= 3983 1
+ 1 1491
+ 5 1510
= 3988 8
spec 3798 98 3799
refl 3987
law 3991
subst 3989 1491 3967 3990 3992
+ 554 8
+ 5 1060
= 3994 3995
+ 894 8
+ 894 1
+ 5 3998
= 3997 3999
all 4000
spec 34 300 515
spec 4001 1 4002
spec 3996 98 4003
subst 3986 3987 3977 3993 4004
refl 3982
law 4006
subst 3985 3981 3977 4005 4007
+ 3660 1
+ 17 1060
= 4009 4010
+ 121 1
= 4012 3485
all 4013
spec 23 5 515
spec 4014 300 4015
spec 4011 580 4016
subst 3976 3982 3978 4008 4017
subst 3976 3978 3969 3980 4018
+ 3658 99
+ 3660 480
= 4021 4009
refl 4020
law 4023
subst 4022 99 580 633 4024
+ 1 480
= 3971 4026
refl 3970
law 4028
subst 4027 1362 3658 3800 4029
subst 3973 4020 3974 4025 4030
subst 3973 3974 3969 4019 4031
subst 3972 3970 3969 4032 4029
+ 3967 13
+ 113 554
+ 4035 703
= 4036 1
+ 1 3658
+ 98 4038
+ 5 3660
+ 113 4040
= 4041 1
+ 98 3658
+ 1 4043
+ 113 3660
+ 5 4045
= 4046 8
+ 113 25
+ 17 114
= 4048 4049
spec 794 5 795
spec 4050 300 4051
refl 4044
law 4053
subst 4047 4043 3968 4052 4054
+ 113 8
= 4056 607
spec 794 1 795
spec 4057 3658 4058
subst 4042 4044 3969 4055 4059
+ 300 13
+ 98 4061
+ 554 703
+ 113 4063
= 4064 114
= 4063 1
+ 1 1362
+ 5 3633
= 4068 8
refl 4067
law 4070
subst 4069 1362 3658 3800 4071
spec 3996 5 4003
subst 4066 4067 4038 4072 4073
refl 4062
law 4075
subst 4065 4061 4038 4074 4076
+ 4035 1
+ 113 1060
= 4078 4079
+ 1362 1
= 4081 790
all 4082
spec 23 98 515
spec 4083 300 4084
spec 4080 13 4085
subst 4037 4062 4039 4077 4086
subst 4037 4039 3969 4060 4087
+ 3967 8
+ 4035 18
= 4090 4078
refl 4089
law 4092
subst 4091 8 13 3465 4093
+ 1 18
= 3962 4095
refl 3959
law 4097
subst 4096 1491 3967 3990 4098
subst 3966 4089 4034 4094 4099
subst 3966 4034 3969 4088 4100
subst 3966 3969 3970 4033 4101
subst 3965 99 17 3648 4102
subst 3963 1362 113 3638 4103
mp 3960 3961 4104
intro 4105
mp 3958 515 4106
intro 4107
gen 4108
mp 102 515 4109
intro 4110
dne 4111
mp 3953 515 4112
intro 4113
gen 4114
mp 117 515 4115
intro 4116
dne 4117
intro 4118
intro 4119
gen 4120
gen 4121
gen 4122
gen 4123
mp 131 3948 4124
intro 4125
= 114 17
imp 4127 80
all 4128
imp 4129 80
= 4056 17
spec 2098 8 515
+ 300 18
= 4133 1
= 4133 13
= 1 536
refl 480
law 4137
subst 4136 480 98 515 4138
refl 98
law 4140
subst 1600 98 480 4139 4141
+ 1 585
+ 480 1
+ 536 5
= 1 4145
= 4145 1
+ 17 300
+ 4148 5
= 4149 1
+ 5 599
spec 32 113 3979
+ 17 1362
= 4153 25
= 791 2233
spec 15 113 515
spec 4155 1 4156
refl 607
law 4158
subst 4154 114 599 4157 4159
+ 4148 1
+ 17 791
= 4161 4162
spec 4014 113 4015
spec 4163 1 4164
subst 4150 607 4151 4160 4165
subst 4150 4151 4143 4152 4166
= 4145 13
spec 4155 5 4156
refl 4144
law 4170
subst 4168 480 585 4169 4171
subst 4147 606 4143 4167 4172
subst 4146 4144 4143 4173 4171
+ 113 13
+ 300 703
= 4176 1
+ 5 536
= 4178 8
refl 4026
law 4180
subst 4179 480 585 4169 4181
all 3996
spec 34 113 515
spec 4183 1 4184
spec 793 5 4185
subst 4177 4026 4143 4182 4186
= 4133 791
refl 4056
law 4189
subst 4188 8 13 3465 4190
subst 4134 4175 4143 4187 4191
subst 4134 4143 4144 4174 4192
subst 4135 480 98 4142 4193
subst 4134 99 17 3648 4194
mp 4131 4132 4195
intro 4196
mp 2100 515 4197
intro 4198
gen 4199
mp 102 515 4200
intro 4201
dne 4202
mp 4130 515 4203
intro 4204
gen 4205
mp 102 515 4206
intro 4207
dne 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
mp 112 4126 4214
intro 4215
= 760 1
spec 92 0 515
= 498 1
subst 4219 5 1 515 821
mp 4217 4218 4220
intro 4221
intro 4222
gen 4223
gen 4224
mp 97 4216 4225
intro 4226
spec 86 1 515
mp 3 4228 1775
intro 4229
gen 4230
mp 89 4227 4231
intro 4232
= 3228 1
spec 81 0 515
mp 4234 4235 3232
intro 4236
gen 4237
mp 84 4233 4238
intro 4239
* 1359 5
= 4241 1
* 1 18
* 5 1359
= 4244 1
+ 1779 61
+ 3624 1272
= 4247 1
+ 67 61
+ 134 1272
= 4250 423
spec 63 1 515
spec 62 5 4252
refl 4249
law 4254
subst 4251 61 56 4253 4255
= 4247 1273
spec 62 17 4252
refl 4246
law 4259
subst 4257 1779 67 4258 4260
subst 4248 4249 74 4256 4261
* 5 99
+ 3624 56
= 4263 4264
spec 71 1 515
spec 70 17 4266
spec 4265 5 4267
subst 4245 4246 74 4262 4268
* 1359 1
* 1 1359
= 4270 4271
spec 63 18 515
spec 4272 1 4273
subst 4242 4243 74 4269 4274
gen 4275
gen 4276
gen 4277
mp 78 4240 4278
intro 4279
* 17 3436
* 17 170
+ 66 4282
= 4281 4283
imp 69 4284
all 4285
* 5 3228
* 5 0
+ 56 4288
= 4287 4289
ind 69
* 17 760
= 4292 1
= 66 1
+ 56 0
+ 66 0
= 4296 228
* 17 0
= 1 4298
mul0 5
law 4300
refl 4288
law 4302
subst 4299 4288 0 4301 4303
refl 4295
law 4305
subst 4297 0 4288 4304 4306
= 1 4296
add0 56
law 4309
subst 4308 4295 56 4310 4306
subst 4294 4295 4289 4307 4311
= 4292 67
refl 4287
law 4314
subst 4313 3228 1 3232 4315
subst 4293 56 4289 4312 4316
mp 4290 4291 4317
* 98 3450
= 4319 1
* 17 9
s 18
* 98 4322
= 4323 1
+ 65 17
* 98 18
+ 4326 98
= 4327 1
+ 68 17
+ 360 134
+ 4330 98
= 4331 1
+ 67 17
+ 66 4333
+ 134 98
+ 360 4335
= 4336 361
* 98 6
= 1 4338
mulS 17 1
law 4340
refl 4282
law 4342
subst 4339 4282 4333 4341 4343
refl 4334
law 4345
subst 4337 4333 4282 4344 4346
+ 4330 1
+ 360 423
= 4348 4349
+ 1835 1
+ 326 8
= 4351 4352
all 4353
spec 23 66 515
spec 4354 67 4355
spec 4350 17 4356
subst 4332 4334 4283 4347 4357
= 4327 580
refl 4325
law 4360
subst 4359 65 68 515 4361
subst 4328 4329 4283 4358 4362
mulS 17 8
law 4364
subst 4324 4325 4283 4363 4365
= 4319 249
addS 5 1
law 4368
refl 4281
law 4370
subst 4367 3436 9 4369 4371
subst 4320 4321 4283 4366 4372
intro 4373
gen 4374
mp 4286 4318 4375
gen 4376
gen 4377
mp 72 4280 4378
intro 4379
* 5 170
* 170 5
= 4381 4382
imp 62 4383
all 4384
* 1 0
= 4386 48
ind 62
= 4288 1
= 1 1777
spec 49 1 515
refl 48
law 4392
subst 4390 48 0 4391 4393
mul0 1
law 4395
subst 4389 0 48 4394 4396
mp 4387 4388 4397
= 413 1
+ 56 5
+ 66 17
= 4401 1
+ 61 5
* 6 17
= 1 4404
spec 59 1 515
spec 58 5 4406
refl 4382
law 4408
subst 4405 4382 4403 4407 4409
= 4401 42
refl 4400
law 4412
subst 4411 56 61 515 4413
subst 4402 4403 4382 4410 4414
mulS 5 1
law 4416
subst 4399 4400 4382 4415 4417
intro 4418
gen 4419
mp 4385 4398 4420
gen 4421
mp 64 4380 4422
intro 4423
* 6 170
+ 4381 170
= 4425 4426
imp 58 4427
all 4428
+ 4386 0
= 2981 4430
ind 58
= 2985 1
+ 4288 0
= 1 4434
add0 4386
law 4436
refl 4430
law 4438
subst 4435 4430 4386 4437 4439
= 1 4288
refl 4386
law 4442
subst 4441 4386 0 4396 4443
subst 1746 4386 4430 4440 4444
subst 4433 0 4430 4445 2989
mp 4431 4432 4446
* 145 6
= 4448 1
+ 2134 145
= 4450 1
+ 57 6
+ 66 5
+ 4453 145
= 4454 1
+ 57 5
s 4456
+ 4453 17
s 4458
= 4459 1
+ 4400 1
s 4461
+ 4401 5
s 4463
= 4464 1
+ 4400 170
+ 4401 6
= 4467 3438
= 1 413
refl 4381
law 4470
subst 4469 4381 4400 4417 4471
refl 4466
law 4473
subst 4468 4400 4381 4472 4474
= 1 4467
addS 4400 1
law 4477
subst 4476 4466 4462 4478 4474
subst 4465 4466 4426 4475 4479
= 4459 170
+ 4453 1
+ 228 5
= 4482 4483
+ 1270 1
+ 361 5
= 4485 4486
all 4487
spec 29 56 515
spec 4488 1 4489
spec 4484 5 4490
refl 4457
law 4492
subst 4481 4456 4461 4491 4493
subst 4460 4462 4426 4480 4494
addS 57 5
law 4496
subst 4455 4457 4426 4495 4497
= 4450 3442
subst 4499 55 57 515 3117
subst 4451 4452 4426 4498 4500
mulS 6 1
law 4502
subst 4449 3115 4426 4501 4503
intro 4504
gen 4505
mp 4429 4447 4506
gen 4507
mp 60 4424 4508
intro 4509
* 5 51
= 4511 1
+ 4386 1
+ 4288 5
= 4514 1
= 4514 13
refl 4513
law 4517
subst 4516 4386 0 4396 4518
subst 4515 2 1 1775 4519
mulS 1 0
law 4521
subst 4512 4513 1 4520 4522
gen 4523
mp 54 4510 4524
intro 4525
* 0 170
= 4527 0
imp 49 4528
all 4529
* 0 0
= 4531 0
ind 49
mul0 0
law 4534
mp 4532 4533 4535
* 0 6
= 4537 1
+ 48 0
+ 1777 0
= 4540 1
add0 48
law 4542
subst 4541 48 0 515 4543
mulS 0 1
law 4545
subst 4538 4539 0 4544 4546
intro 4547
gen 4548
mp 4530 4536 4549
mp 50 4526 4550
intro 4551
= 99 25
= 98 17
imp 4553 4554
= 114 8
imp 4556 1853
all 4557
spec 40 17 515
spec 4558 5 4559
spec 4555 1 4560
= 121 1
= 3525 1
spec 14 5 800
subst 4563 13 8 4564 515
subst 4562 42 8 4565 3562
mp 36 4561 4566
intro 4567
gen 4568
gen 4569
gen 4570
mp 47 4552 4571
intro 4572
+ 17 170
= 4574 3436
imp 4575 37
imp 38 4576
all 4577
= 760 3228
imp 4579 90
ind 38
subst 4219 3228 1 3232 515
subst 343 760 1 4582 3457
intro 4583
mp 4580 4581 4584
= 3521 9
inj 25 8
law 4587
+ 98 6
= 4589 1
subst 4590 3436 9 4369 515
= 1 4589
addS 17 1
law 4593
refl 4574
law 4595
subst 4592 4574 3521 4594 4596
subst 3523 4574 9 4591 4597
mp 4586 4588 4598
mp 36 515 4599
intro 4600
intro 4601
gen 4602
mp 4578 4585 4603
gen 4604
gen 4605
mp 41 4573 4606
intro 4607
+ 98 18
= 4609 1
+ 1359 5
= 4611 1
+ 703 1
+ 17 99
= 479 4614
spec 4014 17 4015
spec 4615 1 4616
= 4611 13
refl 19
law 4619
subst 4618 18 703 726 4620
subst 4612 4613 31 4617 4621
= 1 4611
+ 1359 1
+ 98 25
= 4624 4625
= 4144 4056
all 4627
spec 23 17 515
spec 4628 5 4629
spec 4626 1 4630
subst 4623 19 20 4631 4620
subst 4610 19 31 4622 4632
gen 4633
gen 4634
gen 4635
mp 35 4608 4636
intro 4637
+ 17 13
+ 121 17
= 1 4640
spec 4628 1 4629
spec 4013 5 4642
refl 26
law 4644
subst 4641 26 4639 4643 4645
= 4609 99
refl 20
law 4648
subst 4647 8 13 3465 4649
subst 4610 4639 26 4646 4650
subst 4612 20 26 4651 4631
gen 4652
gen 4653
gen 4654
mp 30 4638 4655
intro 4656
+ 18 170
+ 17 3436
= 4658 4659
imp 21 4660
all 4661
+ 8 0
+ 5 3228
= 4663 4664
ind 21
+ 18 0
= 4667 1
= 18 25
= 1 760
refl 3228
law 4671
subst 4670 3228 1 3232 4672
refl 8
law 4674
subst 4669 1 3228 4673 4675
add0 8
law 4677
subst 4668 8 4664 4676 4678
mp 4665 4666 4679
+ 1359 6
= 4681 1
s 19
s 4611
= 4684 1
s 20
s 4609
= 4687 1
+ 17 9
+ 98 4322
= 4690 99
= 1 3450
subst 4692 3436 9 4369 3495
refl 4689
law 4694
subst 4691 9 3436 4693 4695
= 1 4690
addS 17 8
law 4698
subst 4697 4689 4686 4699 4695
subst 4688 4689 4659 4696 4700
= 4684 170
refl 4683
law 4703
subst 4702 19 20 515 4704
subst 4685 4686 4659 4701 4705
addS 18 1
law 4707
subst 4682 4683 4659 4706 4708
intro 4709
gen 4710
mp 4662 4680 4711
gen 4712
gen 4713
mp 24 4657 4714
intro 4715
+ 170 5
= 3436 4717
imp 14 4718
all 4719
= 3228 2
ind 14
+ 0 5
= 1 4723
refl 2
law 4725
subst 4724 2 1 1775 4726
subst 4217 1 2 4727 3232
mp 4721 4722 4728
= 4322 1
s 13
+ 6 17
= 1 4732
spec 11 1 515
spec 10 5 4734
refl 4717
law 4736
subst 4733 4717 4731 4735 4737
= 4322 170
refl 9
law 4740
subst 4739 8 13 515 4741
subst 4730 4731 4717 4738 4742
subst 3451 9 4717 4743 4369
intro 4744
gen 4745
mp 4720 4729 4746
gen 4747
mp 16 4716 4748
intro 4749
+ 6 170
s 3436
= 4751 4752
imp 10 4753
all 4754
+ 170 0
= 4756 3229
ind 10
+ 6 0
= 4759 1
subst 3389 1 3228 4673 3412
add0 170
law 4762
subst 4760 170 3229 4761 4763
mp 4757 4758 4764
+ 145 6
= 4766 1
s 7
s 3452
= 4769 1
s 9
s 4322
= 4772 170
refl 4771
law 4774
subst 4773 9 3436 4693 4775
= 4769 170
refl 4768
law 4778
subst 4777 7 9 515 4779
subst 4770 4771 4752 4776 4780
addS 6 1
law 4782
subst 4767 4768 4752 4781 4783
intro 4784
gen 4785
mp 4755 4765 4786
gen 4787
mp 12 4750 4788
intro 4789
+ 0 170
= 4791 170
imp 3 4792
all 4793
+ 0 0
= 4795 0
ind 3
add0 0
law 4798
mp 4796 4797 4799
+ 0 6
= 4801 1
s 2
s 4723
= 4804 170
refl 4803
law 4806
subst 4805 2 1 515 4807
addS 0 1
law 4809
subst 4802 4803 170 4808 4810
intro 4811
gen 4812
mp 4794 4800 4813
mp 4 4790 4814"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n3) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((n1 * n0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((n1 * n0) + n4) = n2) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ n0)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∀ n4 : Nat, ((((n2 + n1) + n4) = (n0 + n3)) → False)) → False) → False) → ((((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) + n3) + n4) = ((n1 + 0) + n2)) → False)) → False) → (((∀ n4 : Nat, ((((n0 + (n3 + (Nat.succ 0))) + n4) = (n1 + (n2 + 0))) → False)) → False) → False)) → False)))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (((n0 * n3) + n4) = n2))))) → (((∃ n4 : Nat, (((n1 * n0) + n4) = n2)) → (∃ n4 : Nat, ((n1 + n4) = n3))) ∧ ((∃ n4 : Nat, ((n1 + n4) = n3)) → (∃ n4 : Nat, (((n1 * n0) + n4) = n2)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ n0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((n2 + n1) + n4) = (n0 + n3))) → False) → ((∃ n4 : Nat, ((((n0 + (Nat.succ 0)) + n3) + n4) = ((n1 + 0) + n2))) ∧ (∃ n4 : Nat, (((n0 + (n3 + (Nat.succ 0))) + n4) = (n1 + (n2 + 0)))))))))))) :=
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
