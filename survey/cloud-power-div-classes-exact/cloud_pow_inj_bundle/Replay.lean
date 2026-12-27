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
= 14 82
imp 83 10
s 82
s 85
+ 86 2
* 85 6
s 88
= 87 89
imp 90 10
all 91
imp 92 10
* 2 89
+ 94 85
= 14 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 93 100
imp 101 10
= 25 33
imp 103 10
all 104
imp 105 10
v n9
* 6 107
s 108
+ 109 2
s 24
* 111 0
s 112
= 110 113
imp 114 10
all 115
imp 116 10
* 2 113
+ 118 108
= 4 119
imp 120 10
all 121
imp 122 10
imp 123 10
imp 117 124
imp 125 10
imp 64 126
imp 106 127
all 128
all 129
+ 5 2
v n5
s 132
* 133 6
s 134
= 131 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 4
= 14 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
imp 148 10
imp 130 149
imp 150 10
imp 151 10
imp 102 152
imp 153 10
imp 154 10
all 155
imp 156 10
imp 157 10
all 158
imp 159 10
* 6 40
s 161
+ 162 2
= 163 113
imp 164 10
all 165
imp 166 10
+ 118 161
= 4 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 167 173
imp 174 10
imp 64 175
imp 106 176
all 177
all 178
= 3 135
imp 180 10
all 181
imp 182 10
+ 140 0
= 14 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 183 189
imp 190 10
imp 191 10
imp 179 192
imp 193 10
imp 194 10
imp 102 195
imp 196 10
imp 197 10
all 198
imp 199 10
imp 200 10
all 201
imp 202 10
= 6 2
= 4 0
imp 204 205
imp 203 206
imp 160 207
imp 84 208
all 209
all 210
all 211
all 212
all 213
imp 214 10
imp 81 215
imp 216 10"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
imp 186 89
imp 717 204
all 718
all 719
s 51
+ 721 1
* 51 5
s 723
= 722 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 51
= 17 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
s 512
= 169 738
imp 739 89
all 740
imp 741 89
* 5 519
s 743
+ 744 1
s 168
* 746 112
s 747
= 745 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 743
= 127 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
imp 325 761
imp 742 762
all 763
all 764
s 561
* 766 5
s 767
= 665 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 112
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 781 89
imp 765 782
imp 783 89
imp 784 89
imp 737 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
= 169 519
imp 794 89
all 795
imp 796 89
* 5 690
s 798
+ 799 1
= 800 748
imp 801 89
all 802
imp 803 89
+ 753 798
= 127 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
imp 325 812
imp 797 813
all 814
all 815
* 563 5
s 817
= 665 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 112
= 17 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
imp 831 89
imp 816 832
imp 833 89
imp 834 89
imp 737 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
* 1 112
= 5 844
imp 845 89
imp 843 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 793 851
all 852
all 853
all 854
= 169 0
imp 856 89
all 857
imp 858 89
* 5 512
s 860
+ 861 1
= 862 748
imp 863 89
all 864
imp 865 89
+ 753 860
= 127 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 866 872
imp 873 89
imp 325 874
imp 859 875
all 876
all 877
= 665 724
imp 879 89
all 880
imp 881 89
+ 729 112
= 17 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 882 888
imp 889 89
imp 890 89
imp 878 891
imp 892 89
imp 893 89
imp 737 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
= 1 51
imp 902 903
all 904
all 905
v n9
* 5 907
s 908
+ 909 1
= 910 748
imp 911 89
all 912
imp 913 89
+ 753 908
= 127 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 914 920
imp 921 89
imp 325 922
imp 797 923
all 924
all 925
= 562 818
imp 927 89
all 928
imp 929 89
+ 823 127
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 938 89
imp 926 939
imp 940 89
imp 941 89
imp 737 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 843 108
imp 950 951
all 952
all 953
all 954
imp 108 955
all 956
all 957
= 562 112
imp 959 89
all 960
imp 961 89
s 146
+ 963 1
= 964 148
imp 965 89
all 966
imp 967 89
imp 108 968
imp 225 969
imp 962 970
all 971
all 972
all 973
all 974
imp 683 762
all 976
all 977
imp 679 89
imp 978 979
imp 980 89
imp 981 89
imp 737 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 229
all 991
all 992
imp 229 993
all 994
+ 563 1
= 996 127
imp 997 89
all 998
imp 999 89
s 519
= 169 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 923
all 1006
all 1007
s 563
* 1009 5
s 1010
= 562 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 127
= 17 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
imp 1024 89
imp 1008 1025
imp 1026 89
imp 1027 89
imp 737 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1005 813
all 1037
all 1038
= 665 1011
imp 1040 89
all 1041
imp 1042 89
+ 1016 112
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1043 1049
imp 1050 89
imp 1051 89
imp 1039 1052
imp 1053 89
imp 1054 89
imp 737 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 186
imp 1036 1064
imp 1000 1065
all 1066
all 1067
all 1068
all 1069
all 1070
= 17 0
imp 1072 89
= 127 112
imp 104 1074
imp 843 1075
imp 950 1076
imp 1073 1077
all 1078
all 1079
all 1080
all 1081
all 1082
hyp
* 168 690
s 1085
= 7 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 5
= 907 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
imp 1099 325
imp 797 1100
all 1101
all 1102
imp 1103 89
imp 831 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
* 168 907
s 1113
= 7 1114
imp 1115 89
all 1116
imp 1117 89
v n10
* 1 1114
+ 1120 5
= 1119 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1118 1126
imp 1127 89
imp 1128 325
imp 683 1129
all 1130
all 1131
imp 1132 89
imp 679 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
all 1141
v n11
= 1143 692
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 689 1148
imp 1149 89
imp 1150 325
imp 683 1151
all 1152
all 1153
imp 1154 89
imp 679 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
all 1163
all 1164
spec 715 112 1084
spec 1165 17 1166
spec 1142 5 1167
spec 1112 1 1168
gen 1169
gen 1170
gen 1171
gen 1172
mp 716 1084 1173
= 112 0
imp 1175 89
= 169 690
imp 1177 89
all 1178
imp 1179 89
* 5 1119
s 1181
+ 1182 1
= 1183 748
imp 1184 89
all 1185
imp 1186 89
+ 753 1181
= 127 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1187 1193
imp 1194 89
imp 325 1195
imp 1180 1196
all 1197
all 1198
* 738 5
s 1200
= 996 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 364
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
imp 1214 89
imp 1199 1215
imp 1216 89
imp 1217 89
imp 737 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1180 923
all 1227
all 1228
= 665 1201
imp 1230 89
all 1231
imp 1232 89
+ 1206 112
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 1229 1242
imp 1243 89
imp 1244 89
imp 737 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
= 17 1
= 364 127
imp 1254 1255
imp 1253 1256
imp 1226 1257
imp 1176 1258
= 127 0
imp 1260 89
= 169 907
imp 1262 89
all 1263
imp 1264 89
* 5 1143
s 1266
+ 1267 1
= 1268 748
imp 1269 89
all 1270
imp 1271 89
+ 753 1266
= 127 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 325 1280
imp 1265 1281
all 1282
all 1283
* 1001 5
s 1285
= 562 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1284 1300
imp 1301 89
imp 1302 89
imp 737 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1265 1196
all 1312
all 1313
= 665 1286
imp 1315 89
all 1316
imp 1317 89
+ 1291 112
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 89
imp 1314 1327
imp 1328 89
imp 1329 89
imp 737 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
= 512 364
imp 104 1339
imp 1338 1340
imp 1311 1341
imp 1261 1342
all 1343
v n12
* 5 1345
s 1346
+ 1347 1
= 1348 748
imp 1349 89
all 1350
imp 1351 89
+ 753 1346
= 127 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 325 1360
imp 797 1361
all 1362
all 1363
imp 1364 939
imp 1365 89
imp 1366 89
imp 737 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 797 1281
all 1376
all 1377
imp 1378 832
imp 1379 89
imp 1380 89
imp 737 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
= 519 512
imp 104 1390
imp 1389 1391
imp 1375 1392
imp 1073 1393
all 1394
all 1395
v n13
* 5 1397
s 1398
+ 1399 1
= 1400 748
imp 1401 89
all 1402
imp 1403 89
+ 753 1398
= 127 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1404 1410
imp 1411 89
imp 325 1412
imp 797 1413
all 1414
all 1415
imp 1416 939
imp 1417 89
imp 1418 89
imp 737 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
= 690 112
imp 104 1428
imp 843 1429
imp 1427 1430
imp 1073 1431
all 1432
all 1433
all 1434
spec 1082 127 1084
spec 1435 112 1436
spec 1396 17 1437
spec 1344 5 1438
spec 1259 1 1439
mp 1073 1440 1084
mp 950 1441 1084
mp 843 1442 1084
mp 104 1443 1084
intro 1444
intro 1445
intro 1446
intro 1447
gen 1448
gen 1449
gen 1450
gen 1451
gen 1452
mp 1083 1174 1453
intro 1454
intro 1455
imp 1000 89
= 562 364
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
= 128 364
imp 1463 89
all 1464
imp 1465 89
+ 364 1
= 1467 127
imp 1468 89
all 1469
imp 1470 89
+ 512 1
= 1472 5
imp 1473 89
all 1474
imp 1475 89
= 8 512
imp 1477 89
all 1478
imp 1479 89
= 364 1
imp 1480 1481
imp 1476 1482
spec 214 127 1084
spec 1483 112 1484
= 996 5
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
= 8 364
imp 1491 89
all 1492
imp 1493 89
imp 1490 1494
spec 719 112 1084
spec 1495 127 1496
mp 1462 1497 1084
mp 1471 1485 1498
+ 738 1
= 1500 5
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1505 1480
spec 719 127 1084
spec 1506 112 1507
mp 1457 1508 1084
mp 1466 1499 1509
mp 1074 1084 1510
intro 1511
= 1 5
spec 189 1 1084
spec 188 5 1514
= 112 193
imp 1516 89
all 1517
spec 337 17 1084
= 0 17
imp 1520 89
= 2 112
imp 1522 89
all 1523
imp 1524 89
= 0 1
imp 1526 89
imp 1527 229
imp 97 1528
spec 210 0 1084
spec 1529 17 1530
spec 97 17 1084
mp 1525 1531 1532
refl 0
law 1534
subst 191 0 17 1084 1535
mp 1072 1084 1536
intro 1537
mp 1521 1533 1538
mp 493 1519 1539
= 169 112
imp 1541 89
all 1542
imp 1543 89
= 169 563
imp 1545 89
all 1546
imp 1547 89
imp 1548 1196
all 1549
all 1550
s 283
* 1552 5
s 1553
= 996 1554
imp 1555 89
all 1556
imp 1557 89
* 1 1554
+ 1559 364
= 17 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1558 1565
imp 1566 89
imp 1567 89
imp 1551 1568
imp 1569 89
imp 1570 89
imp 737 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1548 923
all 1580
all 1581
= 562 1554
imp 1583 89
all 1584
imp 1585 89
+ 1559 127
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 1594 89
imp 1582 1595
imp 1596 89
imp 1597 89
imp 737 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
= 996 512
imp 1607 89
all 1608
imp 1609 89
= 1500 519
imp 1611 89
all 1612
imp 1613 89
imp 742 1196
all 1615
all 1616
= 996 768
imp 1618 89
all 1619
imp 1620 89
+ 773 364
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1617 1630
imp 1631 89
imp 1632 89
imp 737 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 742 1281
all 1642
all 1643
imp 1644 782
imp 1645 89
imp 1646 89
imp 737 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
= 665 5
imp 1656 89
all 1657
imp 1658 89
imp 1655 1659
imp 1641 1660
imp 1614 1661
+ 1001 1
= 1663 690
imp 1664 89
all 1665
imp 1666 89
imp 1005 1281
all 1668
all 1669
imp 1670 1025
imp 1671 89
imp 1672 89
imp 737 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1005 1361
all 1682
all 1683
imp 1684 1052
imp 1685 89
imp 1686 89
imp 737 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 186
imp 1681 1696
imp 1667 1697
all 1698
s 690
+ 1700 1
= 1701 907
imp 1702 89
all 1703
imp 1704 89
imp 1684 1025
imp 1706 89
imp 1707 89
imp 737 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1005 1413
all 1717
all 1718
imp 1719 1052
imp 1720 89
imp 1721 89
imp 737 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 186
imp 1716 1731
imp 1705 1732
all 1733
all 1734
s 907
+ 1736 1
= 1737 127
imp 1738 89
all 1739
imp 1740 89
imp 1719 1025
imp 1742 89
imp 1743 89
imp 737 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 1064
imp 1741 1753
all 1754
all 1755
all 1756
spec 1070 127 1084
spec 1757 364 1758
spec 1735 1 1759
spec 1699 5 1760
spec 1662 17 1761
mp 1610 1762 1084
imp 511 1196
all 1764
all 1765
* 283 5
s 1767
= 996 1768
imp 1769 89
all 1770
imp 1771 89
* 1 1768
+ 1773 364
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1772 1779
imp 1780 89
imp 1781 89
imp 1766 1782
imp 1783 89
imp 1784 89
imp 737 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
subst 1793 112 193 1084 1084
mp 1606 1763 1794
imp 511 1281
all 1796
all 1797
= 1500 1768
imp 1799 89
all 1800
imp 1801 89
+ 1773 512
= 17 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
imp 1810 89
imp 1798 1811
imp 1812 89
imp 1813 89
imp 737 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
subst 1822 112 193 1084 1084
mp 1579 1795 1823
mp 1544 1084 1824
intro 1825
gen 1826
mp 1518 1540 1827
intro 1828
dne 1829
mp 379 1515 1830
= 1 17
refl 5
law 1833
subst 1832 5 1 1084 1834
mp 1513 1831 1835
intro 1836
dne 1837
mp 1074 1084 1838
intro 1839
mp 1462 1512 1840
intro 1841
dne 1842
mp 1074 1084 1843
intro 1844
imp 1254 89
imp 1659 1846
spec 189 5 1084
spec 1847 1 1848
= 665 17
imp 1850 89
all 1851
imp 1852 89
= 1500 364
imp 1854 89
all 1855
imp 1856 89
= 1663 512
imp 1858 89
all 1859
imp 1860 89
= 1500 768
imp 1862 89
all 1863
imp 1864 89
+ 773 512
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 1873 89
imp 1644 1874
imp 1875 89
imp 1876 89
imp 737 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1617 782
imp 1886 89
imp 1887 89
imp 737 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 562 5
imp 1897 89
all 1898
imp 1899 89
imp 1896 1900
imp 1885 1901
imp 1861 1902
= 1701 519
imp 1904 89
all 1905
imp 1906 89
imp 1670 1052
imp 1908 89
imp 1909 89
imp 737 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 186
imp 1716 1919
imp 1907 1920
all 1921
= 1737 690
imp 1923 89
all 1924
imp 1925 89
imp 1752 1696
imp 1926 1927
all 1928
all 1929
s 1119
+ 1931 1
= 1932 127
imp 1933 89
all 1934
imp 1935 89
v n14
* 5 1937
s 1938
+ 1939 1
= 1940 748
imp 1941 89
all 1942
imp 1943 89
+ 753 1938
= 127 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1944 1950
imp 1951 89
imp 325 1952
imp 1005 1953
all 1954
all 1955
imp 1956 1025
imp 1957 89
imp 1958 89
imp 737 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 1064
imp 1936 1968
all 1969
all 1970
all 1971
spec 1070 364 1084
spec 1972 127 1973
spec 1930 1 1974
spec 1922 17 1975
spec 1903 5 1976
mp 1857 1977 1084
mp 1579 1978 1823
mp 1606 1979 1794
mp 1853 1084 1980
intro 1981
gen 1982
mp 1518 1540 1983
intro 1984
dne 1985
mp 186 1849 1986
mp 104 1987 1084
intro 1988
dne 1989
mp 1074 1084 1990
intro 1991
mp 1457 1845 1992
intro 1993
dne 1994
intro 1995
intro 1996
intro 1997
intro 1998
gen 1999
gen 2000
gen 2001
gen 2002
gen 2003
mp 1083 1456 2004
intro 2005
imp 1199 1242
imp 2007 89
imp 2008 89
imp 737 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
* 1 364
= 17 2018
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
all 2023
= 169 1700
imp 2025 89
all 2026
imp 2027 89
imp 2028 1196
all 2029
all 2030
s 738
* 2032 5
s 2033
= 665 2034
imp 2035 89
all 2036
imp 2037 89
* 1 2034
+ 2039 112
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2038 2045
imp 2046 89
imp 2047 89
imp 2031 2048
imp 2049 89
imp 2050 89
imp 737 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 1284 1327
imp 2060 89
imp 2061 89
imp 737 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
* 1 512
= 5 2071
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2059 2078
imp 1364 832
imp 2080 89
imp 2081 89
imp 737 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
* 1 519
= 5 2091
imp 2092 89
imp 2090 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 1655 2098
all 2099
spec 854 127 1084
spec 2100 17 2101
spec 2079 5 2102
mp 1036 2103 1084
imp 1338 2020
imp 2105 89
imp 2106 89
all 2107
imp 2028 923
all 2109
all 2110
= 562 2034
imp 2112 89
all 2113
imp 2114 89
+ 2039 127
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 2123 89
imp 2111 2124
imp 2125 89
imp 2126 89
imp 737 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
= 169 1736
imp 2136 89
all 2137
imp 2138 89
imp 2139 1196
all 2140
all 2141
s 1001
* 2143 5
s 2144
= 665 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 112
= 17 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
imp 2158 89
imp 2142 2159
imp 2160 89
imp 2161 89
imp 737 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
= 169 1119
imp 2171 89
all 2172
imp 2173 89
imp 2174 1281
all 2175
all 2176
* 1700 5
s 2178
= 665 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 112
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
imp 2192 89
imp 2177 2193
imp 2194 89
imp 2195 89
imp 737 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 2073
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2170 2209
spec 2100 112 2101
spec 2210 5 2211
mp 2135 2212 1084
* 17 519
s 2214
+ 2215 1
= 2216 112
imp 2217 89
all 2218
imp 2219 89
= 562 2215
imp 2221 89
all 2222
imp 2223 89
* 112 690
s 2225
= 996 2226
imp 2227 89
all 2228
imp 2229 89
+ 2226 1
= 2231 5
imp 2232 89
all 2233
imp 2234 89
imp 2235 1489
imp 2230 2236
= 1500 17
imp 2238 89
all 2239
imp 2240 89
imp 108 1504
imp 2241 2242
all 2243
spec 125 283 1084
spec 2244 861 2245
spec 2237 17 2246
= 283 861
= 561 1
imp 2249 1489
spec 110 283 1084
spec 2250 861 2251
= 561 193
refl 283
law 2254
subst 2253 112 860 1084 2255
mp 2248 2252 2256
mp 2224 2247 2257
+ 860 1
= 2259 112
imp 2260 89
all 2261
imp 2262 89
= 2216 860
imp 2264 89
all 2265
imp 2266 89
= 2231 2214
imp 2268 89
all 2269
imp 2270 89
+ 2214 1
= 2272 5
imp 2273 89
all 2274
imp 2275 89
imp 2276 2235
imp 2271 2277
* 127 907
s 2279
+ 2280 1
= 2281 17
imp 2282 89
all 2283
imp 2284 89
= 2281 5
imp 2286 89
all 2287
imp 2288 89
imp 108 2289
imp 2285 2290
all 2291
spec 125 861 1084
spec 2292 2018 2293
spec 2278 17 2294
= 745 860
imp 2296 89
all 2297
imp 2298 89
= 2216 744
imp 2300 89
all 2301
imp 2302 89
* 17 690
s 2304
= 2231 2305
imp 2306 89
all 2307
imp 2308 89
+ 2305 1
= 2310 5
imp 2311 89
all 2312
imp 2313 89
imp 2314 2235
imp 2309 2315
s 2071
spec 2292 2317 2293
spec 2316 2018 2318
= 2272 743
imp 2320 89
all 2321
imp 2322 89
+ 2225 1
= 2324 5
imp 2325 89
all 2326
imp 2327 89
= 2231 6
imp 2329 89
all 2330
imp 2331 89
imp 2328 2332
spec 175 860 1084
spec 2333 2071 2334
+ 519 1
= 2336 519
imp 2337 89
all 2338
imp 2339 89
+ 690 1
= 2341 5
imp 2342 89
all 2343
imp 2344 89
= 2324 69
imp 2346 89
all 2347
imp 2348 89
imp 2345 2349
imp 117 2350
= 1467 112
imp 2352 89
all 2353
imp 2354 89
* 364 17
+ 2356 1
= 2357 148
imp 2358 89
all 2359
imp 2360 89
imp 108 2361
imp 2355 2362
all 2363
all 2364
spec 157 5 1084
spec 2365 1 2366
spec 155 512 2367
spec 2351 512 2368
imp 2174 1361
all 2370
all 2371
= 996 2179
imp 2373 89
all 2374
imp 2375 89
+ 2184 364
= 17 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 2384 89
imp 2372 2385
imp 2386 89
imp 2387 89
imp 737 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2204 121
imp 2396 2397
= 169 1143
imp 2399 89
all 2400
imp 2401 89
imp 2402 1413
all 2403
all 2404
* 1736 5
s 2406
= 562 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 127
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
imp 2405 2421
imp 2422 89
imp 2423 89
imp 737 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2402 1361
all 2433
all 2434
= 665 2407
imp 2436 89
all 2437
imp 2438 89
+ 2412 112
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 89
imp 2435 2448
imp 2449 89
imp 2450 89
imp 737 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 108
imp 2432 2460
all 2461
imp 797 1953
all 2463
all 2464
imp 2465 939
imp 2466 89
imp 2467 89
imp 737 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 1416 832
imp 2477 89
imp 2478 89
imp 737 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 108
imp 2476 2488
all 2489
all 2490
= 2336 512
imp 2492 89
all 2493
imp 2494 89
v n15
* 5 2496
s 2497
+ 2498 1
= 2499 748
imp 2500 89
all 2501
imp 2502 89
+ 753 2497
= 127 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 325 2511
imp 797 2512
all 2513
all 2514
imp 2515 939
imp 2516 89
imp 2517 89
imp 737 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 951
all 2527
all 2528
all 2529
imp 2345 2530
spec 957 512 1084
spec 2531 364 2532
= 2336 1001
imp 2534 89
all 2535
imp 2536 89
= 2341 1700
imp 2538 89
all 2539
imp 2540 89
= 1701 5
imp 2542 89
all 2543
imp 2544 89
imp 2545 2345
imp 2541 2546
+ 907 1
= 2548 17
imp 2549 89
all 2550
imp 2551 89
= 2548 5
imp 2553 89
all 2554
imp 2555 89
imp 108 2556
imp 2552 2557
all 2558
spec 125 512 1084
spec 2559 738 2560
spec 2547 364 2561
spec 102 512 1084
mp 2537 2562 2563
mp 1861 2564 1084
mp 2495 2533 2565
spec 2491 127 2566
spec 2462 5 2567
spec 2398 1 2568
mp 1311 2569 1084
mp 1338 2570 1084
mp 108 2369 2571
spec 92 512 1084
mp 2340 2572 2573
mp 2323 2335 2574
mp 2303 2319 2575
* 519 5
s 2577
+ 2578 1
= 2579 860
imp 2580 89
all 2581
imp 2582 89
= 745 2578
imp 2584 89
all 2585
imp 2586 89
* 690 17
s 2588
= 2310 2589
imp 2590 89
all 2591
imp 2592 89
+ 2589 1
= 2594 5
imp 2595 89
all 2596
imp 2597 89
imp 2598 2314
imp 2593 2599
* 112 907
s 2601
+ 2602 1
= 2603 17
imp 2604 89
all 2605
imp 2606 89
= 2603 5
imp 2608 89
all 2609
imp 2610 89
imp 108 2611
imp 2607 2612
all 2613
* 512 1
s 2615
spec 125 2317 1084
spec 2614 2616 2617
spec 2600 2018 2618
= 2317 2616
= 744 1
imp 2621 2314
spec 110 2317 1084
spec 2622 2616 2623
+ 51 2071
= 1 2578
= 2578 1
+ 2071 51
+ 743 1
+ 1 743
= 2629 2630
spec 15 2071 1084
spec 2631 51 2632
+ 743 51
= 1 2634
= 2634 1
+ 2071 0
s 2637
+ 743 0
s 2639
= 2640 193
add0 2071
law 2642
refl 2638
law 2644
subst 2641 2637 2071 2643 2645
addS 2071 0
law 2647
subst 2636 2638 2317 2646 2648
refl 2628
law 2650
subst 2635 2628 2317 2649 2651
= 2578 193
* 519 1
= 2654 2091
spec 66 512 1084
spec 2655 1 2656
refl 2616
law 2658
subst 2653 2615 2071 2657 2659
subst 2627 2317 2628 2652 2660
subst 2627 2628 2625 2633 2661
subst 2626 2616 2625 2662 2659
subst 2621 2628 2625 2633 2652
subst 2621 2625 2616 2663 2664
mp 2620 2624 2665
mp 2587 2619 2666
* 512 5
+ 2668 1
= 2669 860
imp 2670 89
all 2671
imp 2672 89
= 2579 2668
imp 2674 89
all 2675
imp 2676 89
* 519 17
= 2594 2678
imp 2679 89
all 2680
imp 2681 89
+ 2678 1
= 2683 5
imp 2684 89
all 2685
imp 2686 89
imp 2687 2598
imp 2682 2688
* 907 112
s 2690
+ 2691 1
= 2692 17
imp 2693 89
all 2694
imp 2695 89
= 2692 5
imp 2697 89
all 2698
imp 2699 89
imp 108 2700
imp 2696 2701
all 2702
* 364 1
spec 125 2616 1084
spec 2703 2704 2705
spec 2689 2018 2706
= 2594 2577
imp 2708 89
all 2709
imp 2710 89
imp 108 2711
imp 225 2712
imp 1907 2713
* 907 17
s 2715
+ 2716 1
* 690 5
= 2717 2718
imp 2719 89
all 2720
imp 2721 89
imp 108 2722
imp 225 2723
imp 1926 2724
all 2725
= 1932 112
imp 2727 89
all 2728
imp 2729 89
* 1119 17
s 2731
+ 2732 1
= 2733 148
imp 2734 89
all 2735
imp 2736 89
imp 108 2737
imp 225 2738
imp 2730 2739
all 2740
all 2741
spec 974 512 1084
spec 2742 364 2743
spec 2726 1 2744
spec 2714 1 2745
mp 1861 2746 1084
imp 2204 229
imp 683 1361
all 2749
all 2750
imp 2751 979
imp 2752 89
imp 2753 89
imp 737 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 229
all 2763
= 216 512
imp 2765 89
all 2766
imp 2767 89
spec 994 364 1084
= 216 1001
imp 2770 89
all 2771
imp 2772 89
= 216 1700
imp 2774 89
all 2775
imp 2776 89
imp 2545 229
imp 2777 2778
imp 108 229
imp 225 2780
all 2781
spec 125 51 1084
spec 2782 738 2783
spec 2779 364 2784
= 2 519
imp 2786 89
all 2787
imp 2788 89
imp 97 220
spec 175 0 1084
spec 2790 512 2791
spec 97 512 1084
mp 2789 2792 2793
mp 2773 2785 2794
mp 1861 2795 1084
mp 2768 2769 2796
spec 2764 127 2797
spec 2748 1 2798
mp 1338 2799 1084
mp 229 2747 2800
spec 92 1 1084
mp 92 2801 2802
mp 2677 2707 2803
= 2704 2018
= 2668 1
imp 2806 2687
spec 110 2704 1084
spec 2807 2018 2808
= 2615 2071
spec 66 364 1084
spec 2810 1 2811
mp 2805 2809 2812
mp 2673 2804 2813
mp 2583 2667 2814
mp 2299 2576 2815
mp 2267 2295 2816
= 2018 17
= 860 1
imp 2819 2276
spec 110 2018 1084
spec 2820 17 2821
= 1 112
refl 17
law 2824
subst 2823 17 2018 1084 2825
mp 2818 2822 2826
mp 2263 2817 2827
mp 2220 2258 2828
intro 2829
mp 2019 1084 1084
intro 2831
intro 2832
mp 2105 1084 2833
intro 2834
dne 2835
mp 2019 2830 2836
intro 2837
mp 1338 1084 1084
intro 2839
intro 2840
mp 2105 1084 2841
intro 2842
dne 2843
mp 1338 2838 2844
intro 2845
mp 2106 2846 1084
mp 962 1084 2847
intro 2848
gen 2849
mp 2108 2213 2850
intro 2851
dne 2852
intro 2853
mp 2021 1084 2833
intro 2855
dne 2856
mp 2019 2854 2857
intro 2858
mp 2017 1084 1084
intro 2860
intro 2861
mp 2021 1084 2862
intro 2863
dne 2864
mp 2017 2859 2865
intro 2866
mp 2022 2867 1084
mp 1853 1084 2868
intro 2869
gen 2870
mp 2024 2104 2871
intro 2872
dne 2873
intro 2874
intro 2875
intro 2876
gen 2877
gen 2878
gen 2879
gen 2880
gen 2881
mp 1071 2006 2882
intro 2883
imp 793 229
all 2885
imp 992 2886
all 2887
imp 902 229
all 2889
ind 992
imp 859 762
all 2892
all 2893
imp 2894 891
imp 2895 89
imp 2896 89
imp 737 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 903
spec 905 5 1084
spec 2906 1 2907
mp 902 2908 1084
refl 1
law 2910
subst 1513 1 51 2909 2911
spec 92 51 1084
subst 229 51 1 2912 2913
intro 2914
gen 2915
mp 2890 2891 2916
* 1 127
= 5 2918
imp 2919 89
imp 1253 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 1063 2925
imp 742 923
all 2927
all 2928
imp 2929 782
imp 2930 89
imp 2931 89
imp 737 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 797 1196
all 2941
all 2942
imp 2943 832
imp 2944 89
imp 2945 89
imp 737 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
= 5 2018
imp 2955 89
imp 2954 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2940 2961
all 2962
spec 854 17 1084
spec 2963 5 2964
spec 2926 1 2965
mp 793 2966 1084
mp 845 1084 1084
intro 2968
intro 2969
mp 847 1084 2970
intro 2971
dne 2972
subst 1832 5 844 2973 1834
spec 236 1 1084
spec 235 112 2975
imp 1253 229
spec 2977 1 1084
mp 843 1084 1084
intro 2979
intro 2980
mp 847 1084 2981
intro 2982
dne 2983
mp 843 2978 2984
mp 229 2976 2985
mp 359 2986 1084
subst 229 844 5 2974 2987
mp 225 1084 2988
intro 2989
gen 2990
mp 850 2967 2991
intro 2992
dne 2993
intro 2994
gen 2995
intro 2996
gen 2997
mp 2888 2917 2998
intro 2999
gen 3000
mp 995 2884 3001
intro 3002
* 561 17
+ 3004 1
= 3005 148
imp 3006 89
all 3007
imp 3008 89
= 964 3004
imp 3010 89
all 3011
imp 3012 89
* 364 112
s 3014
+ 3015 1
* 563 112
= 3016 3017
imp 3018 89
all 3019
imp 3020 89
+ 3017 1
= 3022 5
imp 3023 89
all 3024
imp 3025 89
= 3016 5
imp 3027 89
all 3028
imp 3029 89
imp 3026 3030
imp 3021 3031
* 512 127
s 3033
+ 3034 1
= 3035 17
imp 3036 89
all 3037
imp 3038 89
= 3035 5
imp 3040 89
all 3041
imp 3042 89
imp 108 3043
imp 3039 3044
all 3045
s 148
spec 125 3047 1084
spec 3046 1767 3048
spec 3032 70 3049
+ 146 51
+ 3051 1
= 3052 3004
imp 3053 89
all 3054
imp 3055 89
= 964 3051
imp 3057 89
all 3058
imp 3059 89
+ 3014 51
= 3016 3061
imp 3062 89
all 3063
imp 3064 89
+ 3061 1
= 3066 5
imp 3067 89
all 3068
imp 3069 89
imp 3070 3030
imp 3065 3071
+ 148 51
spec 3046 3073 3048
spec 3072 1767 3074
= 3047 3073
= 963 1
imp 3077 3030
spec 110 3047 1084
spec 3078 3073 3079
* 5 112
+ 51 3081
= 1 3051
= 3051 1
+ 3081 51
* 17 127
+ 3086 1
+ 1 3086
= 3087 3088
spec 15 3081 1084
spec 3089 51 3090
+ 1 51
= 3051 3092
* 127 1
= 3094 2918
spec 66 112 1084
spec 3095 5 3096
refl 3073
law 3098
subst 3093 148 3081 3097 3099
subst 3084 3085 3082 3091 3100
subst 3083 3073 3082 3101 3099
s 3081
+ 3086 51
= 1 3104
= 3104 1
+ 3081 0
s 3107
+ 3086 0
s 3109
= 3110 193
add0 3081
law 3112
refl 3108
law 3114
subst 3111 3107 3081 3113 3115
addS 3081 0
law 3117
subst 3106 3108 3103 3116 3118
refl 3085
law 3120
subst 3105 3085 3103 3119 3121
= 963 193
refl 3047
law 3124
subst 3123 148 3081 3097 3125
subst 3077 3103 3085 3122 3126
subst 3077 3085 3082 3091 3127
subst 3077 3082 3073 3102 3128
mp 3076 3080 3129
mp 3060 3075 3130
+ 146 17
+ 3132 1
= 3133 3004
imp 3134 89
all 3135
imp 3136 89
= 3052 3132
imp 3138 89
all 3139
imp 3140 89
+ 3014 112
= 3066 3142
imp 3143 89
all 3144
imp 3145 89
+ 3142 1
= 3147 5
imp 3148 89
all 3149
imp 3150 89
imp 3151 3070
imp 3146 3152
+ 3033 51
+ 3154 1
= 3155 17
imp 3156 89
all 3157
imp 3158 89
= 3155 5
imp 3160 89
all 3161
imp 3162 89
imp 108 3163
imp 3159 3164
all 3165
+ 148 5
spec 125 3073 1084
spec 3166 3167 3168
spec 3153 1767 3169
= 147 146
imp 3171 89
all 3172
imp 3173 89
+ 3014 1
= 3175 3014
imp 3176 89
all 3177
imp 3178 89
+ 3014 5
= 3066 3180
imp 3181 89
all 3182
imp 3183 89
imp 229 3184
imp 3179 3185
+ 3033 1
= 3187 3033
imp 3188 89
all 3189
imp 3190 89
+ 3033 17
+ 3192 1
+ 3033 5
= 3193 3194
imp 3195 89
all 3196
imp 3197 89
imp 108 3198
imp 3191 3199
all 3200
* 519 364
+ 3202 1
= 3203 112
imp 3204 89
all 3205
imp 3206 89
+ 3202 17
+ 3208 1
= 3209 135
imp 3210 89
all 3211
imp 3212 89
imp 108 3213
imp 3207 3214
all 3215
all 3216
spec 144 148 1084
spec 3217 148 3218
spec 3201 51 3219
spec 3186 5 3220
spec 92 148 1084
mp 3174 3221 3222
mp 225 3223 1084
mp 3141 3170 3224
= 3167 1767
= 3132 1
imp 3227 3151
spec 110 3167 1084
spec 3228 1767 3229
+ 5 3081
= 1 3004
= 3004 1
+ 51 112
* 3234 5
+ 51 127
* 3236 17
= 3237 1
+ 723 148
* 51 17
+ 3240 146
= 3241 1
+ 5 148
+ 17 146
= 3244 25
refl 3243
law 3246
subst 3245 148 3081 3097 3247
+ 1 146
= 3241 3249
spec 56 5 1084
refl 3239
law 3252
subst 3250 723 5 3251 3253
subst 3242 3243 3231 3248 3254
* 3236 1
+ 55 3094
= 3256 3257
+ 51 5
* 3259 1
+ 55 59
= 3260 3261
all 3262
spec 80 51 1084
spec 3263 112 3264
spec 3258 5 3265
subst 3238 3239 3231 3255 3266
* 1 17
= 3004 3268
+ 112 51
+ 1 127
= 128 3271
spec 15 112 1084
spec 3272 51 3273
+ 127 51
= 1 3275
= 3275 1
+ 112 0
s 3278
+ 127 0
s 3280
= 3281 193
add0 112
law 3283
refl 3279
law 3285
subst 3282 3278 112 3284 3286
addS 112 0
law 3288
subst 3277 3279 283 3287 3289
refl 3270
law 3291
subst 3276 3270 283 3290 3292
subst 2249 3270 3234 3274 3293
refl 1767
law 3295
subst 3269 283 3234 3294 3296
subst 3233 3235 3231 3267 3297
subst 3232 1767 3231 3298 3296
+ 3081 5
spec 3089 5 3090
= 3132 42
refl 3167
law 3303
subst 3302 148 3081 3097 3304
subst 3227 3300 3231 3301 3305
subst 3227 3231 1767 3299 3306
mp 3226 3230 3307
mp 3137 3225 3308
mp 3056 3131 3309
mp 3013 3050 3310
* 127 5
= 3022 3312
imp 3313 89
all 3314
imp 3315 89
imp 121 3316
imp 1000 3317
* 738 17
+ 3319 1
* 364 5
= 3320 3321
imp 3322 89
all 3323
imp 3324 89
imp 108 3325
imp 1857 3326
all 3327
= 1663 112
imp 3329 89
all 3330
imp 3331 89
* 1001 17
+ 3333 1
= 3334 148
imp 3335 89
all 3336
imp 3337 89
imp 108 3338
imp 3332 3339
all 3340
all 3341
spec 157 283 1084
spec 3342 17 3343
spec 3328 5 3344
spec 3318 1 3345
mp 962 3346 1084
mp 108 3347 1084
mp 3009 3311 3348
intro 3349
intro 3350
intro 3351
gen 3352
gen 3353
gen 3354
gen 3355
mp 975 3003 3356
intro 3357
imp 1063 108
imp 1036 3359
all 3360
all 3361
imp 954 3362
all 3363
imp 859 813
all 3365
all 3366
= 562 724
imp 3368 89
all 3369
imp 3370 89
+ 729 127
= 17 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
imp 3379 89
imp 3367 3380
imp 3381 89
imp 3382 89
imp 737 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 2905 108
imp 3391 3392
all 3393
all 3394
ind 954
imp 1254 121
spec 110 5 1084
spec 3397 1 3398
imp 859 923
all 3400
all 3401
imp 3402 891
imp 3403 89
imp 3404 89
imp 737 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 903
spec 905 112 1084
spec 3414 5 3415
mp 3391 3416 1084
subst 1832 5 51 3417 1834
= 51 1
imp 3367 891
imp 3420 89
imp 3421 89
imp 737 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 903
spec 905 17 1084
spec 3431 1 3432
mp 2905 3433 1084
subst 1513 1 51 3434 2911
refl 51
law 3436
subst 3419 51 1 3435 3437
subst 1513 51 5 3418 3438
mp 104 3399 3439
intro 3440
intro 3441
gen 3442
gen 3443
mp 3395 3396 3444
= 2272 112
imp 3446 89
all 3447
imp 3448 89
= 128 2214
imp 3450 89
all 3451
imp 3452 89
= 1467 2225
imp 3454 89
all 3455
imp 3456 89
= 1467 5
imp 3458 89
all 3459
imp 3460 89
imp 2328 3461
imp 3457 3462
= 1472 17
imp 3464 89
all 3465
imp 3466 89
imp 108 1476
imp 3467 3468
all 3469
spec 125 112 1084
spec 3470 860 3471
spec 3463 17 3472
= 112 860
= 127 1
imp 3475 3461
spec 110 112 1084
spec 3476 860 3477
mp 3474 3478 1084
mp 3453 3473 3479
= 2272 860
imp 3481 89
all 3482
imp 3483 89
= 2324 2214
imp 3485 89
all 3486
imp 3487 89
imp 2276 2328
imp 3488 3489
+ 2279 1
= 3491 17
imp 3492 89
all 3493
imp 3494 89
= 3491 5
imp 3496 89
all 3497
imp 3498 89
imp 108 3499
imp 3495 3500
all 3501
spec 125 860 1084
spec 3502 2018 3503
spec 3490 17 3504
spec 2351 364 2368
spec 2462 5 1084
spec 2398 1 3507
mp 1311 3508 1084
mp 1338 3509 1084
mp 108 3506 3510
mp 2495 3511 1084
mp 3484 3505 3512
mp 2263 3513 2827
mp 3449 3480 3514
intro 3515
mp 2019 3516 2836
intro 3517
mp 1338 3518 2844
intro 3519
mp 2106 3520 1084
mp 132 1084 3521
intro 3522
gen 3523
mp 2108 2213 3524
intro 3525
dne 3526
intro 3527
mp 2019 3528 2857
intro 3529
mp 2017 3530 2865
intro 3531
mp 2022 3532 1084
mp 117 1084 3533
intro 3534
gen 3535
mp 2024 2104 3536
intro 3537
dne 3538
intro 3539
intro 3540
gen 3541
gen 3542
intro 3543
gen 3544
mp 3364 3445 3545
intro 3546
gen 3547
gen 3548
mp 958 3358 3549
intro 3550
= 5 51
= 17 51
s 3240
= 562 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 127
= 112 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
= 7 3554
imp 3568 89
all 3569
imp 3570 89
+ 3559 5
= 112 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3571 3577
imp 3578 89
= 112 1
imp 3579 3580
imp 3567 3581
* 51 112
s 3583
= 169 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 17
= 127 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
= 7 3584
imp 3598 89
all 3599
imp 3600 89
+ 3589 5
= 127 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3601 3607
imp 3608 89
imp 3609 104
imp 3597 3610
all 3611
= 512 462
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 460 3617
imp 3618 89
= 512 617
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 616 3624
imp 3625 89
imp 3626 104
imp 3619 3627
all 3628
all 3629
all 3630
spec 630 5 1084
spec 3631 1 3632
spec 628 0 3633
spec 3612 17 3634
spec 3582 51 3635
mp 890 3636 1084
mp 737 3637 1084
intro 3638
mp 890 1084 1084
intro 3640
intro 3641
mp 892 1084 3642
intro 3643
dne 3644
mp 890 3639 3645
intro 3646
mp 878 1084 1084
intro 3648
intro 3649
mp 892 1084 3650
intro 3651
dne 3652
mp 878 3647 3653
intro 3654
mp 893 1084 1084
intro 3656
intro 3657
mp 895 1084 3658
intro 3659
dne 3660
mp 893 3655 3661
intro 3662
mp 737 1084 1084
intro 3664
intro 3665
mp 895 1084 3666
intro 3667
dne 3668
mp 737 3663 3669
intro 3670
mp 896 3671 1084
mp 3553 1084 3672
intro 3673
gen 3674
mp 898 1084 3675
intro 3676
dne 3677
mp 3552 1084 3678
intro 3679
gen 3680
mp 901 1084 3681
intro 3682
dne 3683
intro 3684
gen 3685
gen 3686
mp 906 3551 3687
intro 3688
= 17 2918
imp 3690 89
imp 1253 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
= 112 2018
imp 3697 89
imp 1338 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
* 563 17
s 3704
= 7 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 5
= 112 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
imp 3718 89
all 3719
= 364 318
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 307 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
all 3730
spec 335 5 1084
spec 3731 1 3732
spec 333 112 3733
= 127 2071
imp 3735 89
imp 2204 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
spec 3739 1 1084
= 127 730
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 728 3747
imp 3748 89
= 512 318
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 307 3754
imp 3755 89
= 512 915
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 914 3761
imp 3762 89
imp 3756 3763
imp 1180 3764
all 3765
all 3766
= 169 1201
imp 3768 89
all 3769
imp 3770 89
+ 1206 17
= 127 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3771 3777
imp 3778 89
imp 3779 89
imp 3767 3780
imp 3781 89
imp 3782 89
imp 3749 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
spec 1336 17 1084
= 722 3554
imp 3790 89
all 3791
imp 3792 89
+ 3559 51
= 112 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
= 364 643
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 641 3806
imp 3807 89
* 746 127
s 3809
= 800 3810
imp 3811 89
all 3812
imp 3813 89
* 1 3810
+ 3815 798
= 364 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3814 3821
imp 3822 89
imp 3808 3823
imp 797 3824
all 3825
all 3826
imp 3827 3719
imp 3828 89
imp 3829 89
imp 3801 3830
imp 3831 89
spec 3786 5 1084
mp 3801 1084 1084
= 665 1700
imp 3835 89
all 3836
imp 3837 89
= 7 384
imp 3839 89
all 3840
imp 3841 89
* 1 384
+ 3843 5
= 512 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
* 1552 364
s 3852
= 910 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 908
= 512 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
imp 3851 3866
imp 3838 3867
* 746 512
s 3869
= 1183 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 1181
= 519 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
imp 528 3883
imp 2139 3884
all 3885
spec 3886 5 1084
spec 3868 1 3887
= 665 690
imp 3889 89
all 3890
imp 3891 89
imp 2345 1659
imp 3892 3893
= 562 17
imp 3895 89
all 3896
imp 3897 89
imp 108 1900
imp 3898 3899
all 3900
spec 125 6 1084
spec 3901 512 3902
spec 3894 738 3903
mp 797 3904 1084
mp 2537 3905 2563
mp 1005 3888 3906
mp 3808 3907 1084
intro 3908
intro 3909
gen 3910
gen 3911
mp 3827 1084 3912
mp 3718 3913 1084
intro 3914
mp 3829 3834 3915
intro 3916
mp 3832 3833 3917
intro 3918
mp 3788 3789 3919
intro 3920
mp 1338 1084 3921
* 1009 17
s 3923
= 862 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 860
= 112 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
= 562 3924
imp 3938 89
all 3939
imp 3940 89
+ 3929 127
= 112 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3941 3947
imp 3948 89
* 2032 112
s 3950
= 996 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 364
= 127 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
= 7 3951
imp 3965 89
all 3966
imp 3967 89
+ 3956 5
= 127 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3968 3974
imp 3975 89
imp 3976 3475
imp 3964 3977
* 2143 127
s 3979
= 169 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 17
= 364 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
= 7 3980
imp 3994 89
all 3995
imp 3996 89
+ 3985 5
= 364 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3997 4003
imp 4004 89
imp 4005 104
imp 3993 4006
all 4007
= 169 384
imp 4009 89
all 4010
imp 4011 89
+ 3843 17
= 512 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 3851 104
imp 4020 4021
all 4022
all 4023
= 519 462
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 460 4029
imp 4030 89
= 519 617
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 616 4036
imp 4037 89
imp 4038 104
imp 4031 4039
all 4040
all 4041
all 4042
spec 630 17 1084
spec 4043 5 4044
spec 4024 561 4045
spec 4008 112 4046
spec 3978 2018 4047
mp 3949 4048 1084
= 996 563
imp 4050 89
all 4051
imp 4052 89
= 1500 738
imp 4054 89
all 4055
imp 4056 89
* 738 112
s 4058
= 7 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 5
= 127 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
= 745 3951
imp 4073 89
all 4074
imp 4075 89
+ 3956 743
= 127 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4076 4082
imp 4083 89
imp 4072 4084
imp 4057 4085
imp 1005 3824
all 4087
spec 4088 127 1084
spec 4086 1 4089
spec 92 561 1084
mp 4053 4090 4091
mp 3718 4092 1084
mp 3937 4049 4093
mp 3697 3922 4094
intro 4095
mp 3700 3742 4096
intro 4097
mp 3741 1084 4098
intro 4099
gen 4100
mp 3720 3734 4101
intro 4102
dne 4103
intro 4104
mp 781 1084 1084
intro 4106
intro 4107
mp 783 1084 4108
intro 4109
dne 4110
mp 781 4105 4111
intro 4112
mp 765 1084 1084
intro 4114
intro 4115
mp 783 1084 4116
intro 4117
dne 4118
mp 765 4113 4119
intro 4120
mp 784 1084 1084
intro 4122
intro 4123
mp 786 1084 4124
intro 4125
dne 4126
mp 784 4121 4127
intro 4128
mp 786 1084 3666
intro 4130
dne 4131
mp 737 4129 4132
intro 4133
mp 787 4134 1084
mp 3703 1084 4135
intro 4136
gen 4137
mp 789 1084 4138
intro 4139
dne 4140
mp 3696 1084 4141
intro 4142
gen 4143
mp 792 1084 4144
intro 4145
dne 4146
intro 4147
gen 4148
gen 4149
gen 4150
mp 855 3689 4151
intro 4152
imp 204 89
spec 559 1 1084
spec 558 5 4155
mp 4154 4156 1084
mp 186 1084 4157
intro 4158
dne 4159
intro 4160
gen 4161
gen 4162
mp 720 4153 4163
intro 4164
imp 363 268
imp 229 4166
all 4167
+ 364 17
+ 4169 1
= 4170 5
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
imp 4177 89
imp 229 4178
imp 4179 89
imp 4180 89
all 4181
+ 512 112
+ 4183 1
= 4184 5
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 271 4189
imp 4190 89
imp 4191 89
imp 229 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
spec 281 113 1084
spec 4197 5 4198
imp 938 1104
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 699 650
imp 683 4208
all 4209
all 4210
imp 4211 89
all 4212
imp 1494 268
imp 229 4214
all 4215
imp 1099 650
imp 797 4217
all 4218
all 4219
imp 4220 89
all 4221
imp 4222 89
imp 1476 4223
imp 4216 4224
imp 229 4225
= 2336 5
imp 4227 89
all 4228
imp 4229 89
imp 1128 650
imp 511 4231
all 4232
all 4233
imp 4234 89
all 4235
imp 4236 89
imp 4230 4237
imp 271 4238
imp 229 4239
all 4240
= 1143 521
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 518 4246
imp 4247 89
imp 4248 650
imp 511 4249
all 4250
all 4251
imp 4252 89
all 4253
imp 4254 89
imp 2345 4255
imp 271 4256
imp 229 4257
all 4258
all 4259
spec 663 127 1084
spec 4260 112 4261
spec 4241 17 4262
spec 4226 1 4263
mp 229 4264 1084
mp 4168 4265 1084
= 1467 4169
imp 4267 89
all 4268
imp 4269 89
= 1472 4183
imp 4271 89
all 4272
imp 4273 89
imp 4188 1476
imp 4274 4275
= 2336 17
imp 4277 89
all 4278
imp 4279 89
imp 108 4230
imp 4280 4281
all 4282
+ 127 5
spec 125 127 1084
spec 4283 4284 4285
spec 4276 1 4286
= 4284 4284
spec 4268 5 1084
refl 4284
law 4290
mp 4288 4289 4291
intro 4292
mp 4270 4287 4293
mp 4174 4294 1084
mp 3461 4266 4295
imp 1180 1129
all 4297
all 4298
imp 4299 89
imp 1214 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
s 3017
= 562 4309
imp 4310 89
all 4311
imp 4312 89
* 1 4309
+ 4314 127
= 5 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
= 7 381
imp 4323 89
all 4324
imp 4325 89
* 1 381
+ 4327 5
= 127 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
= 112 4328
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4326 4340
imp 4341 89
imp 4335 4342
imp 797 4343
all 4344
all 4345
imp 4346 89
imp 4322 4347
imp 4348 89
imp 4349 89
all 4350
imp 1494 416
imp 229 4352
all 4353
imp 1480 497
imp 229 4355
all 4356
* 738 127
s 4358
= 169 4359
imp 4360 89
all 4361
imp 4362 89
* 1 4359
+ 4364 17
= 5 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4363 4370
imp 4371 89
= 364 521
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 518 4377
imp 4378 89
imp 4379 535
imp 1180 4380
all 4381
all 4382
imp 4383 89
imp 4372 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 264 4389
imp 4357 4390
imp 493 4391
imp 264 368
imp 229 4393
all 4394
= 5 4013
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4012 4400
imp 4401 89
= 512 692
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 689 4407
imp 4408 89
= 112 692
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 689 4414
imp 4415 89
imp 4409 4416
imp 511 4417
all 4418
all 4419
imp 4420 89
imp 4402 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 363 4426
imp 4395 4427
imp 359 4428
all 4429
spec 551 1 1084
spec 550 5 4431
spec 4430 112 4432
spec 4392 17 4433
mp 225 4434 1084
mp 4354 4435 1084
= 4184 17
imp 4437 89
all 4438
imp 4439 89
= 113 4183
imp 4441 89
all 4442
imp 4443 89
+ 519 127
= 128 4445
imp 4446 89
all 4447
imp 4448 89
+ 4445 1
= 4450 5
imp 4451 89
all 4452
imp 4453 89
imp 4454 635
imp 4449 4455
= 1467 17
imp 4457 89
all 4458
imp 4459 89
imp 108 3461
imp 4460 4461
all 4462
spec 125 17 1084
spec 4463 4169 4464
spec 4456 5 4465
+ 17 364
= 4467 4169
spec 4442 364 1084
+ 1 112
= 113 4470
spec 15 17 1084
spec 4471 364 4472
mp 4468 4469 4473
intro 4474
mp 4444 4466 4475
mp 4440 4476 1084
mp 117 4436 4477
= 1500 1286
imp 4479 89
all 4480
imp 4481 89
+ 1291 512
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
* 168 1119
s 4491
= 7 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 5
= 1143 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 325
imp 1265 4506
all 4507
all 4508
imp 4509 89
imp 4490 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
spec 4516 1 1084
imp 1099 4342
imp 797 4520
all 4521
all 4522
imp 4523 89
imp 4322 4524
imp 4525 89
spec 4303 17 1084
mp 4322 1084 1084
* 283 512
s 4529
= 7 4530
imp 4531 89
all 4532
imp 4533 89
* 1 4530
+ 4535 5
= 364 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4534 4541
imp 4542 89
= 127 4536
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4534 4548
imp 4549 89
imp 4543 4550
imp 3892 4551
= 364 692
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 689 4557
imp 4558 89
imp 4409 4559
imp 1265 4560
all 4561
spec 4562 5 1084
spec 4552 1 4563
mp 797 4564 1084
* 283 907
s 4566
= 7 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 5
= 1119 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
imp 4580 4543
imp 3892 4581
imp 4505 4409
imp 1265 4583
all 4584
spec 4585 5 1084
spec 4582 1 4586
mp 797 4587 1084
mp 1099 4588 1084
mp 4335 4565 4589
intro 4590
intro 4591
gen 4592
gen 4593
mp 4523 4528 4594
intro 4595
mp 4526 4527 4596
intro 4597
mp 4305 4519 4598
intro 4599
intro 4600
mp 4346 1084 1084
intro 4602
intro 4603
mp 4348 1084 4604
intro 4605
dne 4606
mp 4346 4601 4607
intro 4608
intro 4528
intro 4610
mp 4348 1084 4611
intro 4612
dne 4613
mp 4322 4609 4614
intro 4615
mp 4349 4616 1084
mp 4518 1084 4617
intro 4618
gen 4619
mp 4351 4478 4620
intro 4621
dne 4622
mp 4308 1084 4623
intro 4624
gen 4625
mp 4213 4296 4626
intro 4627
dne 4628
intro 4629
mp 4174 1084 1084
intro 4631
intro 4632
mp 4176 1084 4633
intro 4634
dne 4635
mp 4174 4630 4636
intro 4637
mp 4168 1084 1084
intro 4639
intro 4640
mp 4176 1084 4641
intro 4642
dne 4643
mp 4168 4638 4644
intro 4645
mp 4177 1084 1084
intro 4647
intro 4648
mp 4179 1084 4649
intro 4650
dne 4651
mp 4177 4646 4652
intro 4653
mp 229 1084 1084
intro 4655
intro 4656
mp 4179 1084 4657
intro 4658
dne 4659
mp 229 4654 4660
intro 4661
mp 4180 4662 1084
mp 4207 1084 4663
intro 4664
gen 4665
mp 4182 4199 4666
intro 4667
dne 4668
gen 4669
gen 4670
gen 4671
gen 4672
mp 716 4165 4673
intro 4674
= 169 127
imp 4676 89
all 4677
imp 4678 89
imp 699 4342
imp 4679 4680
all 4681
all 4682
imp 4683 89
all 4684
imp 4685 89
imp 264 4686
all 4687
= 25 17
imp 4689 89
all 4690
imp 4691 89
spec 4687 5 1084
spec 92 5 1084
mp 4692 4693 4694
intro 4695
= 169 561
imp 4697 89
all 4698
imp 4699 89
imp 4700 4680
all 4701
all 4702
imp 4703 89
all 4704
imp 4705 89
imp 423 4706
imp 4687 4707
all 4708
= 2 17
imp 4710 89
all 4711
imp 4712 89
imp 859 651
all 4714
all 4715
imp 4716 89
all 4717
imp 4718 89
imp 4713 4719
ind 4687
= 512 4328
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4326 4726
imp 4727 89
= 0 318
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 307 4733
imp 4734 89
imp 4728 4735
imp 859 4736
all 4737
all 4738
spec 4717 0 1084
= 169 17
imp 4741 89
all 4742
imp 4743 89
spec 181 5 1084
= 665 0
imp 4746 89
all 4747
imp 4748 89
imp 97 1659
imp 4749 4750
spec 3901 0 3902
spec 4751 5 4752
mp 859 4753 1084
spec 97 5 1084
mp 4713 4754 4755
mp 4744 4745 4756
intro 4757
dne 4758
intro 4759
intro 4760
gen 4761
gen 4762
mp 4739 4740 4763
intro 4764
intro 4765
mp 4720 4721 4766
mp 264 1084 1084
imp 1099 535
imp 1548 4769
all 4770
all 4771
imp 4772 89
all 4773
imp 4774 89
= 519 4536
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4534 4780
imp 4781 89
imp 4782 89
all 4783
imp 699 89
all 4785
imp 4786 89
= 907 318
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 307 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
all 4797
spec 335 364 1084
spec 4798 127 4799
spec 4787 5 4800
imp 1128 4416
imp 742 4802
all 4803
all 4804
imp 4805 89
all 4806
imp 4807 89
* 561 364
s 4809
= 169 4810
imp 4811 89
all 4812
imp 4813 89
* 1 4810
+ 4815 17
= 5 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4814 4821
imp 4822 89
imp 4559 4416
imp 683 4824
all 4825
all 4826
imp 4827 89
imp 4823 4828
imp 4829 89
imp 4830 89
all 4831
= 216 364
imp 4833 89
all 4834
imp 4835 89
= 59 512
imp 4837 89
all 4838
imp 4839 89
imp 1494 4840
imp 229 4841
all 4842
* 563 512
s 4844
= 169 4845
imp 4846 89
all 4847
imp 4848 89
* 1 4845
+ 4850 17
= 5 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4849 4856
imp 4857 89
= 512 1092
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 1090 4863
imp 4864 89
= 112 1092
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 1090 4870
imp 4871 89
imp 4865 4872
imp 797 4873
all 4874
all 4875
imp 4876 89
imp 4858 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 1494 4882
imp 4843 4883
imp 4836 4884
= 59 519
imp 4886 89
all 4887
imp 4888 89
imp 264 4889
imp 229 4890
all 4891
* 283 519
s 4893
= 169 4894
imp 4895 89
all 4896
imp 4897 89
* 1 4894
+ 4899 17
= 5 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4898 4905
imp 4906 89
= 519 1121
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 1118 4912
imp 4913 89
= 112 1121
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 1118 4919
imp 4920 89
imp 4914 4921
imp 511 4922
all 4923
all 4924
imp 4925 89
imp 4907 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 1480 4931
imp 4892 4932
imp 2768 4933
all 4934
= 690 521
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 518 4940
imp 4941 89
imp 4942 535
imp 511 4943
all 4944
all 4945
imp 4946 89
imp 507 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 264 4952
imp 500 4953
imp 493 4954
all 4955
all 4956
spec 551 5 1084
spec 4957 112 4958
spec 4935 17 4959
spec 4885 1 4960
mp 359 4961 1084
= 8 519
imp 4963 89
all 4964
imp 4965 89
imp 4966 4840
imp 229 4967
spec 4968 1 1084
mp 229 4969 1084
= 128 512
imp 4971 89
all 4972
imp 4973 89
= 25 364
imp 4975 89
all 4976
imp 4977 89
imp 3461 108
imp 4978 4979
spec 125 1 1084
spec 124 112 4981
spec 4980 364 4982
mp 363 4983 1084
mp 4974 4984 1084
mp 1480 4970 4985
intro 4986
intro 4987
gen 4988
mp 371 4962 4989
= 2336 127
imp 4991 89
all 4992
imp 4993 89
= 25 690
imp 4995 89
all 4996
imp 4997 89
imp 2345 108
imp 4998 4999
spec 124 512 4981
spec 5000 112 5001
* 561 519
s 5003
= 7 5004
imp 5005 89
all 5006
imp 5007 89
* 1 5004
+ 5009 5
= 690 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5008 5015
imp 5016 89
= 8 690
imp 5018 89
all 5019
imp 5020 89
imp 5017 5021
= 8 907
imp 5023 89
all 5024
imp 5025 89
imp 1099 5026
all 5027
= 1119 318
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 307 5033
imp 5034 89
= 8 1119
imp 5036 89
all 5037
imp 5038 89
imp 5035 5039
all 5040
all 5041
spec 556 512 1084
spec 5042 364 5043
spec 5028 17 5044
spec 5022 1 5045
mp 4782 5046 1084
mp 4966 5002 5047
mp 4994 5048 1084
mp 363 4990 5049
imp 4505 4872
imp 1005 5051
all 5052
all 5053
imp 5054 89
all 5055
imp 5056 89
spec 5055 1 1084
= 5 364
imp 5059 89
= 665 519
imp 5061 89
all 5062
imp 5063 89
* 283 690
s 5065
= 7 5066
imp 5067 89
all 5068
imp 5069 89
* 1 5066
+ 5071 5
= 512 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5070 5077
imp 5078 89
= 127 5072
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5070 5084
imp 5085 89
imp 5079 5086
imp 5064 5087
= 364 1121
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 1118 5093
imp 5094 89
imp 4914 5095
imp 1180 5096
all 5097
spec 5098 5 1084
spec 5088 1 5099
mp 683 5100 1084
* 283 1119
s 5102
= 7 5103
imp 5104 89
all 5105
imp 5106 89
* 1 5103
+ 5108 5
= 1143 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5107 5114
imp 5115 89
imp 5116 5079
imp 5064 5117
* 168 1143
s 5119
= 7 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 5
= 1345 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
imp 5133 4914
imp 1180 5134
all 5135
spec 5136 5 1084
spec 5118 1 5137
mp 683 5138 1084
mp 1128 5139 1084
mp 4559 5101 5140
intro 5141
= 25 512
imp 5143 89
all 5144
imp 5145 89
imp 1846 1659
imp 121 5147
spec 210 5 1084
spec 5148 364 5149
= 665 6
imp 5151 89
all 5152
imp 5153 89
imp 5154 121
spec 252 5 1084
spec 5155 364 5156
mp 742 5157 1084
mp 5146 5150 5158
mp 5060 5159 1084
mp 683 5142 5160
mp 4416 1084 5161
intro 5162
* 6 690
s 5164
= 169 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 17
= 127 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
subst 1832 5 364 1084 1834
* 738 907
s 5180
= 7 5181
imp 5182 89
all 5183
imp 5184 89
* 1 5181
+ 5186 5
= 1119 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5185 5192
imp 5193 89
* 1001 690
s 5195
= 7 5196
imp 5197 89
all 5198
imp 5199 89
* 1 5196
+ 5201 5
= 127 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5200 5207
imp 5208 89
= 562 5181
imp 5210 89
all 5211
imp 5212 89
+ 5186 127
= 1119 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
* 1001 1119
s 5222
= 996 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 364
= 1143 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
= 7 5223
imp 5237 89
all 5238
imp 5239 89
+ 5228 5
= 1143 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 3475
imp 5236 5249
* 1700 1143
s 5251
= 169 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 17
= 1345 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
= 7 5252
imp 5266 89
all 5267
imp 5268 89
+ 5257 5
= 1345 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5269 5275
imp 5276 89
imp 5277 104
imp 5265 5278
all 5279
* 283 1345
s 5281
= 169 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 17
= 1397 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
= 7 5282
imp 5296 89
all 5297
imp 5298 89
+ 5287 5
= 1397 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 104
imp 5295 5308
all 5309
all 5310
= 1937 462
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 460 5316
imp 5317 89
= 1937 617
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 616 5323
imp 5324 89
imp 5325 104
imp 5318 5326
all 5327
all 5328
all 5329
spec 630 907 1084
spec 5330 690 5331
spec 5311 364 5332
spec 5280 112 5333
spec 5250 1 5334
mp 5221 5335 1084
mp 5194 5336 1084
subst 5209 112 1 5337 1084
intro 5338
* 6 1119
s 5340
= 169 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 17
= 1143 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
= 1 512
refl 364
law 5356
subst 5355 364 5 5179 5357
subst 5354 5 364 5358 1084
mp 5194 5339 5359
subst 5178 364 5 5179 5360
mp 4416 1084 5361
intro 5362
mp 5060 5163 5363
intro 5364
dne 5365
intro 5366
intro 5367
gen 5368
gen 5369
mp 4805 5058 5370
intro 5371
intro 5372
mp 4827 1084 1084
intro 5374
intro 5375
mp 4829 1084 5376
intro 5377
dne 5378
mp 4827 5373 5379
intro 5380
mp 4823 1084 1084
intro 5382
intro 5383
mp 4829 1084 5384
intro 5385
dne 5386
mp 4823 5381 5387
intro 5388
mp 4830 5389 1084
mp 5057 1084 5390
intro 5391
gen 5392
mp 4832 5050 5393
intro 5394
dne 5395
mp 4808 1084 5396
intro 5397
gen 5398
mp 4784 4801 5399
intro 5400
dne 5401
mp 4775 1084 5402
intro 5403
gen 5404
mp 4685 4768 5405
intro 5406
dne 5407
intro 5408
= 25 168
imp 5410 89
all 5411
imp 5412 89
imp 186 108
imp 5413 5414
spec 124 193 4981
spec 5415 17 5416
spec 102 1 1084
mp 102 5417 5418
mp 423 5419 1084
mp 264 5409 5420
intro 5421
intro 5422
gen 5423
mp 4709 4767 5424
mp 4688 4696 5425
intro 5426
intro 5427
intro 5428
gen 5429
gen 5430
gen 5431
gen 5432
mp 664 4675 5433
intro 5434
+ 470 5
= 5436 364
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 616 5441
imp 5442 89
+ 470 17
= 5444 364
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 460 5449
imp 5450 89
= 665 4810
imp 5452 89
all 5453
imp 5454 89
* 4810 1
+ 5456 112
= 5457 512
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
= 7 4810
imp 5465 89
all 5466
imp 5467 89
+ 5456 5
= 5469 512
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5476 1254
imp 5464 5477
* 4845 1
+ 5479 17
= 5480 519
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 4849 5485
imp 5486 89
= 7 4845
imp 5488 89
all 5489
imp 5490 89
+ 5479 5
= 5492 519
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5491 5497
imp 5498 89
imp 5499 104
imp 5487 5500
all 5501
= 587 690
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 586 5507
imp 5508 89
= 289 690
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 287 5514
imp 5515 89
imp 5516 104
imp 5509 5517
all 5518
all 5519
spec 606 127 1084
spec 5520 302 5521
spec 5502 5 5522
spec 5478 1 5523
+ 4815 5
= 512 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5468 5530
imp 5531 89
imp 5532 5476
* 514 1
+ 5534 5
= 5535 519
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 518 5540
imp 5541 89
imp 528 5542
all 5543
= 690 318
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 307 5549
imp 5550 89
= 309 690
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 307 5556
imp 5557 89
imp 5551 5558
all 5559
all 5560
spec 611 127 1084
spec 5561 112 5562
spec 5544 17 5563
spec 5533 5 5564
mp 469 5565 1084
mp 5451 5524 5566
spec 5533 1 5564
mp 624 5568 1084
mp 5443 5567 5569
intro 5570
intro 5571
gen 5572
gen 5573
gen 5574
gen 5575
gen 5576
mp 631 5435 5577
intro 5578
mp 307 1084 1084
intro 5580
intro 5581
mp 324 1084 5582
intro 5583
dne 5584
mp 307 1084 5585
mp 322 1084 1084
intro 5587
intro 5588
mp 324 1084 5589
intro 5590
dne 5591
spec 5446 1 1084
* 428 5
+ 5594 17
= 5595 1
= 1 364
refl 127
law 5598
subst 5597 127 318 1084 5599
= 5595 42
= 470 461
spec 66 303 1084
spec 5602 1 5603
refl 309
law 5605
subst 5601 308 317 5604 5606
subst 5596 318 127 5600 5607
mp 310 5593 5608
intro 5609
mp 5448 1084 5610
intro 5611
gen 5612
mp 321 5592 5613
intro 5614
dne 5615
mp 313 5586 5616
intro 5617
intro 5618
gen 5619
gen 5620
gen 5621
gen 5622
mp 612 5579 5623
intro 5624
imp 573 89
all 5626
= 112 17
+ 568 17
= 569 5629
= 3271 4470
imp 5631 1074
+ 1 364
= 5633 13
= 364 5
imp 5634 5635
all 5636
spec 46 112 1084
spec 5637 17 5638
spec 5632 568 5639
+ 3704 127
= 5641 1
= 512 1
* 563 1
+ 5644 112
+ 3704 112
= 5645 5646
imp 264 1254
imp 121 5648
spec 214 5 1084
spec 5649 1 5650
= 665 563
imp 5652 89
all 5653
imp 5654 89
= 562 738
imp 5656 89
all 5657
imp 5658 89
+ 817 112
= 5660 512
+ 5644 127
= 5662 512
imp 5663 204
imp 5661 5664
imp 5659 5665
= 996 1001
imp 5667 89
all 5668
imp 5669 89
+ 1200 127
= 5671 519
* 738 1
+ 5673 364
= 5674 519
imp 5675 204
imp 5672 5676
imp 5670 5677
all 5678
= 1500 1700
imp 5680 89
all 5681
imp 5682 89
+ 1285 364
= 5684 690
* 1001 1
+ 5686 17
= 5687 690
imp 5688 204
imp 5685 5689
imp 5683 5690
all 5691
all 5692
= 562 1736
imp 5694 89
all 5695
imp 5696 89
+ 2178 112
= 5698 907
* 1700 1
+ 5700 17
= 5701 907
imp 5702 204
imp 5699 5703
imp 5697 5704
all 5705
all 5706
all 5707
= 569 1119
= 572 1119
imp 5710 204
imp 5709 5711
imp 567 5712
all 5713
all 5714
all 5715
all 5716
spec 581 364 1084
spec 5717 127 5718
spec 5708 17 5719
spec 5693 112 5720
spec 5679 1 5721
spec 5666 5 5722
mp 5655 5723 1084
mp 573 5724 1084
mp 570 5725 1084
mp 108 5651 5726
= 996 738
imp 5728 89
all 5729
imp 5730 89
= 5641 512
= 5645 512
imp 5733 264
imp 5732 5734
imp 5731 5735
= 1500 1001
imp 5737 89
all 5738
imp 5739 89
+ 1200 364
= 5741 519
+ 5673 127
= 5743 519
imp 5744 204
imp 5742 5745
imp 5740 5746
all 5747
= 1663 1700
imp 5749 89
all 5750
imp 5751 89
+ 1285 512
= 5753 690
imp 5754 5689
imp 5752 5755
all 5756
all 5757
spec 5708 112 5719
spec 5758 17 5759
spec 5748 5 5760
spec 5736 1 5761
mp 567 5762 1084
mp 570 5763 1084
mp 573 5764 1084
mp 204 5727 5765
subst 1832 5 1 5766 1834
subst 1513 1 5 5767 2911
refl 5629
law 5769
subst 5647 5 1 5768 5770
= 1 5660
refl 572
law 5773
subst 5772 572 364 1084 5774
subst 5643 572 5629 5771 5775
subst 5642 364 5629 5776 1084
mp 5630 5640 5777
mp 5628 1084 5778
intro 5779
gen 5780
mp 5627 1084 5781
intro 5782
dne 5783
mp 37 1084 5784
intro 5785
gen 5786
mp 590 1084 5787
intro 5788
dne 5789
intro 5790
mp 598 1084 1084
intro 5792
intro 5793
mp 600 1084 5794
intro 5795
dne 5796
mp 598 5791 5797
intro 5798
mp 287 1084 1084
intro 5800
intro 5801
mp 600 1084 5802
intro 5803
dne 5804
mp 287 5799 5805
intro 5806
mp 601 5807 1084
intro 5808
mp 591 1084 1084
intro 5810
intro 5811
mp 593 1084 5812
intro 5813
dne 5814
mp 591 5809 5815
intro 5816
mp 586 1084 1084
intro 5818
intro 5819
mp 593 1084 5820
intro 5821
dne 5822
mp 586 5817 5823
intro 5824
mp 594 5825 1084
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
gen 5831
mp 607 5625 5832
intro 5833
s 5641
+ 5835 1
= 5836 5641
imp 5837 89
all 5838
imp 5839 89
spec 181 569 1084
+ 5660 1
= 5842 5641
imp 5843 89
all 5844
imp 5845 89
= 5836 5660
imp 5847 89
all 5848
imp 5849 89
+ 4058 364
s 5851
+ 5852 1
+ 3319 127
= 5853 5854
imp 5855 89
all 5856
imp 5857 89
+ 5854 1
= 5859 5
imp 5860 89
all 5861
imp 5862 89
= 5853 5
imp 5864 89
all 5865
imp 5866 89
imp 5863 5867
imp 5858 5868
* 1001 127
+ 5870 512
s 5871
+ 5872 1
= 5873 17
imp 5874 89
all 5875
imp 5876 89
= 5873 5
imp 5878 89
all 5879
imp 5880 89
imp 108 5881
imp 5877 5882
all 5883
s 569
spec 125 5885 1084
spec 5884 572 5886
spec 5869 569 5887
+ 3704 563
+ 5889 1
= 5890 5660
imp 5891 89
all 5892
imp 5893 89
= 5836 5889
imp 5895 89
all 5896
imp 5897 89
+ 4058 738
= 5853 5899
imp 5900 89
all 5901
imp 5902 89
+ 5899 1
= 5904 5
imp 5905 89
all 5906
imp 5907 89
imp 5908 5867
imp 5903 5909
+ 568 561
spec 5884 5911 5886
spec 5910 572 5912
+ 3704 561
+ 5914 1
= 5915 5889
imp 5916 89
all 5917
imp 5918 89
= 5836 5914
imp 5920 89
all 5921
imp 5922 89
+ 4058 563
= 5853 5924
imp 5925 89
all 5926
imp 5927 89
+ 5924 1
= 5929 5
imp 5930 89
all 5931
imp 5932 89
imp 5933 5867
imp 5928 5934
+ 568 283
spec 5884 5936 5886
spec 5935 5911 5937
= 5885 5936
= 5835 1
imp 5940 5867
spec 110 5885 1084
spec 5941 5936 5942
= 1 5914
addS 568 112
law 5945
refl 5936
law 5947
subst 5944 5936 5885 5946 5948
mp 5939 5943 5949
mp 5923 5938 5950
+ 3704 1
= 5952 3704
imp 5953 89
all 5954
imp 5955 89
+ 4058 1
= 5957 4058
imp 5958 89
all 5959
imp 5960 89
+ 4058 5
= 5929 5962
imp 5963 89
all 5964
imp 5965 89
imp 1489 5966
imp 5961 5967
+ 5870 1
= 5969 5870
imp 5970 89
all 5971
imp 5972 89
+ 5870 17
+ 5974 1
+ 5870 5
= 5975 5976
imp 5977 89
all 5978
imp 5979 89
imp 108 5980
imp 5973 5981
all 5982
* 1700 364
+ 5984 1
= 5985 112
imp 5986 89
all 5987
imp 5988 89
+ 5984 17
+ 5990 1
= 5991 135
imp 5992 89
all 5993
imp 5994 89
imp 108 5995
imp 5989 5996
all 5997
all 5998
spec 144 568 1084
spec 5999 568 6000
spec 5983 283 6001
spec 5968 561 6002
spec 92 568 1084
mp 5956 6003 6004
mp 567 6005 1084
mp 5919 5951 6006
mp 5898 5913 6007
+ 817 1
= 6009 5660
imp 6010 89
all 6011
imp 6012 89
= 5890 817
imp 6014 89
all 6015
imp 6016 89
= 5904 3319
imp 6018 89
all 6019
imp 6020 89
= 3320 5
imp 6022 89
all 6023
imp 6024 89
imp 6025 5908
imp 6021 6026
+ 5870 1001
+ 6028 1
= 6029 17
imp 6030 89
all 6031
imp 6032 89
= 6029 5
imp 6034 89
all 6035
imp 6036 89
imp 108 6037
imp 6033 6038
all 6039
spec 125 5911 1084
spec 6040 571 6041
spec 6027 572 6042
* 563 168
+ 6044 1
= 6045 817
imp 6046 89
all 6047
imp 6048 89
= 5890 6044
imp 6050 89
all 6051
imp 6052 89
* 738 283
= 5904 6054
imp 6055 89
all 6056
imp 6057 89
+ 6054 1
= 6059 5
imp 6060 89
all 6061
imp 6062 89
imp 6063 5908
imp 6058 6064
* 561 6
spec 6040 6066 6041
spec 6065 571 6067
= 5911 6066
= 5889 1
imp 6070 5908
spec 110 5911 1084
spec 6071 6066 6072
= 1 6044
mulS 561 5
law 6075
refl 6066
law 6077
subst 6074 6066 5911 6076 6078
mp 6069 6073 6079
mp 6053 6068 6080
= 6059 1200
imp 6082 89
all 6083
imp 6084 89
imp 1659 6085
imp 4057 6086
= 1663 1001
imp 6088 89
all 6089
imp 6090 89
= 3334 1285
imp 6092 89
all 6093
imp 6094 89
imp 108 6095
imp 6091 6096
all 6097
= 1701 112
imp 6099 89
all 6100
imp 6101 89
* 1700 17
+ 6103 1
= 6104 148
imp 6105 89
all 6106
imp 6107 89
imp 108 6108
imp 6102 6109
all 6110
all 6111
spec 157 561 1084
spec 6112 561 6113
spec 6098 6 6114
spec 6087 1 6115
mp 4053 6116 4091
mp 186 6117 1084
mp 6049 6081 6118
mp 6017 6043 6119
= 572 572
spec 6011 17 1084
mp 6121 6122 5774
intro 6123
mp 6013 6120 6124
mp 5894 6008 6125
mp 5850 5888 6126
= 572 569
= 5660 1
imp 6129 5863
spec 110 572 1084
spec 6130 569 6131
= 1 5641
refl 569
law 6134
subst 6133 569 364 1084 6135
subst 6129 364 569 6136 1084
mp 6128 6132 6137
mp 5846 6127 6138
mp 5840 5841 6139
intro 6140
mp 186 6141 4157
intro 6142
dne 6143
intro 6144
intro 6145
intro 6146
gen 6147
gen 6148
gen 6149
gen 6150
gen 6151
gen 6152
mp 582 5834 6153
intro 6154
imp 1513 89
spec 210 1 1084
spec 209 5 6157
imp 272 264
spec 206 5 1084
spec 6159 1 6160
mp 200 6161 1084
mp 204 6158 6162
subst 1513 1 5 1084 2911
mp 104 3399 6164
mp 108 1084 6165
intro 6166
mp 6156 6163 6167
intro 6168
gen 6169
gen 6170
mp 560 6155 6171
intro 6172
+ 5 317
= 6174 127
spec 4976 317 1084
* 5 428
+ 17 6177
= 6178 1
= 25 42
spec 15 5 1084
spec 6180 317 6181
subst 6179 318 127 5600 6182
mp 6175 6176 6183
intro 6184
mp 4978 1084 6185
intro 6186
gen 6187
mp 321 5592 6188
intro 6189
dne 6190
intro 6191
gen 6192
gen 6193
gen 6194
gen 6195
mp 557 6173 6196
intro 6197
= 7 127
imp 6199 89
all 6200
imp 6201 89
* 6 364
s 6203
* 6204 1
* 4810 17
s 6206
= 6205 6207
imp 6208 89
all 6209
imp 6210 89
imp 6202 6211
all 6212
imp 6213 89
all 6214
imp 204 368
imp 229 6216
all 6217
* 6 512
s 6219
* 6220 1
* 4530 17
s 6222
= 6221 6223
imp 6224 89
all 6225
imp 6226 89
imp 423 6227
all 6228
imp 6229 89
all 6230
imp 6231 89
imp 6218 6232
imp 359 6233
spec 442 17 1084
spec 6234 5 6235
mp 493 6236 1084
mp 500 6237 1084
+ 4815 112
= 5 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 5455 6244
imp 6245 89
imp 699 4416
imp 683 6247
all 6248
all 6249
imp 6250 89
imp 6246 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
s 5594
* 427 364
+ 6258 17
* 6257 6259
+ 364 6260
= 6261 462
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 460 6266
imp 6267 89
* 4845 112
s 6269
* 4844 519
+ 6271 127
* 6270 6272
+ 519 6273
= 6274 521
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 518 6279
imp 6280 89
imp 528 6281
imp 511 6282
all 6283
all 6284
imp 6285 89
imp 6268 6286
imp 6287 89
s 308
* 302 127
+ 6290 5
* 6289 6291
+ 127 6292
spec 6254 6293 1084
= 25 427
imp 6295 89
all 6296
imp 6297 89
imp 121 5154
spec 175 5 1084
spec 6299 302 6300
= 128 427
imp 6302 89
all 6303
imp 6304 89
= 25 127
imp 6306 89
all 6307
imp 6308 89
= 113 364
imp 6310 89
all 6311
imp 6312 89
imp 3461 121
imp 6313 6314
= 128 17
imp 6316 89
all 6317
imp 6318 89
imp 108 635
imp 6319 6320
all 6321
spec 125 5 1084
spec 6322 112 6323
spec 6315 302 6324
mp 6309 6325 1084
* 51 127
+ 6327 1
= 6328 427
imp 6329 89
all 6330
imp 6331 89
= 128 6327
imp 6333 89
all 6334
imp 6335 89
* 51 364
= 1467 6337
imp 6338 89
all 6339
imp 6340 89
+ 6337 1
= 6342 5
imp 6343 89
all 6344
imp 6345 89
imp 6346 3461
imp 6341 6347
spec 3470 3583 3471
spec 6348 302 6349
= 112 3583
spec 3476 3583 3477
= 1 6327
spec 56 112 1084
refl 3583
law 6355
subst 6353 3583 112 6354 6356
mp 6351 6352 6357
mp 6336 6350 6358
= 128 127
imp 6360 89
all 6361
imp 6362 89
= 216 283
imp 6364 89
all 6365
imp 6366 89
= 216 561
imp 6368 89
all 6369
imp 6370 89
= 6342 568
imp 6372 89
all 6373
imp 6374 89
imp 3461 6375
imp 6371 6376
= 216 563
imp 6378 89
all 6379
imp 6380 89
+ 3240 1
= 6382 817
imp 6383 89
all 6384
imp 6385 89
imp 108 6386
imp 6381 6387
all 6388
= 6382 148
imp 6390 89
all 6391
imp 6392 89
imp 108 6393
imp 493 6394
all 6395
all 6396
spec 157 51 1084
spec 6397 168 6398
spec 6389 112 6399
spec 6377 112 6400
spec 220 17 1084
mp 6367 6401 6402
spec 92 112 1084
mp 6363 6403 6404
mp 6332 6359 6405
mp 6305 6326 6406
mp 6298 6301 6407
mp 460 1084 6408
* 1 6291
+ 6410 127
* 6411 303
+ 6412 5
= 6293 6413
spec 6263 6411 1084
s 470
* 6416 6259
+ 364 6417
* 1 6259
+ 6419 364
* 6420 428
+ 6421 17
= 6418 6422
s 5456
* 4809 512
+ 6425 5
* 6424 6426
+ 512 6427
* 1 6426
+ 6429 512
* 6430 4810
+ 6431 5
= 6428 6432
all 6433
s 5479
* 4844 17
+ 6436 5
* 6435 6437
+ 17 6438
* 1 6437
+ 6440 17
* 6441 4845
+ 6442 5
= 6439 6443
all 6444
all 6445
spec 455 302 1084
spec 6446 127 6447
spec 6434 5 6448
spec 6423 1 6449
mp 6414 6415 6450
intro 6451
mp 6265 6409 6452
intro 6453
mp 6268 1084 6454
= 5534 6273
imp 6456 89
all 6457
imp 6458 89
= 690 4900
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 4898 6464
imp 6465 89
* 4894 1
= 6467 5
imp 6468 89
all 6469
imp 6470 89
+ 690 5
= 6472 4900
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 4898 6477
imp 6478 89
imp 6471 6479
imp 6466 6480
+ 6425 112
* 6207 6482
* 561 690
s 6484
= 169 6485
imp 6486 89
all 6487
imp 6488 89
* 1 6485
+ 6490 17
= 907 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6489 6496
imp 6497 89
* 6485 1
= 6499 5
imp 6500 89
all 6501
imp 6502 89
+ 907 5
= 6504 6491
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6489 6509
imp 6510 89
imp 6503 6511
imp 6498 6512
all 6513
= 169 4567
imp 6515 89
all 6516
imp 6517 89
+ 4572 17
= 1119 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
* 4567 1
= 6527 5
imp 6528 89
all 6529
imp 6530 89
+ 1119 5
= 6532 6519
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6518 6537
imp 6538 89
imp 6531 6539
imp 6526 6540
all 6541
all 6542
= 1143 462
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 460 6548
imp 6549 89
+ 1143 5
= 6551 462
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 460 6556
imp 6557 89
imp 474 6558
imp 6550 6559
all 6560
all 6561
all 6562
spec 488 512 1084
spec 6563 364 6564
spec 6543 5 6565
spec 6514 1 6566
spec 6481 6483 6567
mp 528 6568 1084
= 5534 6270
imp 6570 89
all 6571
imp 6572 89
* 738 519
s 6574
* 6575 127
s 6576
= 6467 6577
imp 6578 89
all 6579
imp 6580 89
* 6577 5
= 6467 6582
imp 6583 89
all 6584
imp 6585 89
imp 6581 6586
= 6499 17
imp 6588 89
all 6589
imp 6590 89
= 6499 69
imp 6592 89
all 6593
imp 6594 89
imp 6591 6595
all 6596
spec 249 6204 1084
spec 6597 6207 6598
spec 6587 6482 6599
= 7 512
imp 6601 89
all 6602
imp 6603 89
* 6 519
s 6605
* 6606 1
= 6607 6577
imp 6608 89
all 6609
imp 6610 89
imp 6604 6611
spec 6612 5 1084
mp 511 6613 1084
mp 6573 6600 6614
mp 6459 6569 6615
intro 6616
intro 6617
gen 6618
gen 6619
mp 6285 6455 6620
intro 6621
mp 6288 6294 6622
intro 6623
mp 6256 1084 6624
intro 6625
gen 6626
mp 6215 6238 6627
intro 6628
dne 6629
intro 6630
intro 6631
intro 6632
gen 6633
gen 6634
gen 6635
gen 6636
mp 552 6198 6637
intro 6638
mp 460 1084 1084
intro 6640
intro 6641
mp 468 1084 6642
intro 6643
dne 6644
mp 460 1084 6645
mp 466 1084 1084
intro 6647
intro 6648
mp 468 1084 6649
intro 6650
dne 6651
+ 512 17
= 6653 6239
imp 6654 89
all 6655
imp 6656 89
= 5456 17
imp 6658 89
all 6659
+ 519 112
+ 4850 127
= 6661 6662
imp 6663 89
all 6664
imp 6665 89
* 8 4810
+ 6667 112
= 6653 6668
spec 6664 8 1084
* 18 4845
+ 6671 127
= 4470 6672
* 5 4810
+ 6674 112
= 1 519
refl 512
law 6677
subst 6676 512 6675 1084 6678
* 17 4845
+ 6680 127
+ 6681 1
= 6682 6672
* 4845 5
= 1 6684
refl 5456
law 6686
subst 6685 5456 17 1084 6687
subst 2823 17 5456 6688 2825
+ 6681 6684
= 6690 1
* 127 364
* 1 6692
* 5 6692
* 5 364
+ 6695 112
+ 6694 6696
+ 5 6697
+ 2018 6698
+ 6693 6699
+ 1 6700
= 1 6672
= 6672 1
+ 6694 6695
+ 5 6704
+ 2018 6705
+ 6693 6706
+ 1 6707
+ 6708 112
* 364 512
* 5 6710
* 17 6710
* 17 512
+ 6712 6713
+ 17 6714
+ 860 6715
+ 6711 6716
+ 5 6717
+ 6718 127
= 6719 1
+ 6707 112
+ 1 6721
+ 6717 127
+ 5 6723
= 6724 8
= 6723 1
+ 6706 112
+ 6693 6727
+ 6716 127
+ 6711 6729
+ 6711 1
= 6730 6731
= 6729 1
+ 6705 112
+ 2018 6734
+ 6715 127
+ 860 6736
= 6737 2259
= 6736 1
+ 6704 112
+ 5 6740
+ 6714 127
+ 17 6742
= 6743 25
+ 6714 1
+ 6713 1
+ 6712 6746
= 6745 6747
* 512 519
* 112 6749
+ 6750 5
+ 6751 1
+ 6750 8
= 6752 6753
all 6754
spec 23 6694 1084
spec 6755 6695 6756
spec 6748 112 6757
refl 6741
law 6759
subst 6744 6740 6697 6758 6760
+ 6715 1
+ 17 6745
= 6762 6763
+ 112 8
= 159 6765
all 6766
spec 23 5 1084
spec 6767 6704 6768
spec 6764 112 6769
subst 6739 6741 6698 6761 6770
refl 6735
law 6772
subst 6738 6734 6698 6771 6773
+ 6716 1
+ 860 6762
= 6775 6776
+ 2214 5
+ 6778 1
+ 2214 8
= 6779 6780
all 6781
spec 23 2018 1084
spec 6782 6705 6783
spec 6777 112 6784
subst 6733 6735 6699 6774 6785
refl 6728
law 6787
subst 6732 6727 6699 6786 6788
+ 6717 1
+ 6711 6775
= 6790 6791
* 17 6749
+ 6793 5
+ 6794 1
+ 6793 8
= 6795 6796
all 6797
spec 23 6693 1084
spec 6798 6706 6799
spec 6792 112 6800
subst 6726 6728 6700 6789 6801
refl 6722
law 6803
subst 6725 6721 6700 6802 6804
+ 6718 1
+ 5 6790
= 6806 6807
spec 23 1 1084
spec 22 6707 6809
spec 6808 112 6810
subst 6720 6722 6701 6805 6811
= 6672 3271
= 6671 1
+ 6692 364
+ 51 6815
* 13 6816
+ 5 17
+ 6710 512
+ 51 6819
* 6818 6820
= 6821 1
+ 6693 2018
+ 1 6823
+ 6824 6705
+ 6711 860
+ 5 6826
+ 6827 6715
= 6828 1
+ 6823 6705
+ 1 6830
+ 6826 6715
+ 5 6832
= 6833 8
+ 6826 1
+ 6711 2259
= 6835 6836
spec 6798 2018 6799
spec 6837 6705 6838
refl 6831
law 6840
subst 6834 6830 6707 6839 6841
+ 6827 1
+ 5 6835
= 6843 6844
spec 22 6823 6809
spec 6845 6705 6846
subst 6829 6831 6708 6842 6847
* 1 6816
* 5 6816
+ 6849 6850
* 5 6820
* 17 6820
+ 6852 6853
= 6854 1
+ 6824 6850
+ 6827 6853
= 6857 6843
= 6853 1
* 5 51
* 5 6815
+ 6860 6861
* 17 51
* 17 6819
+ 6863 6864
= 6865 1
+ 5 6861
+ 17 6864
= 6868 25
+ 6710 1
* 17 6870
+ 6712 70
= 6871 6872
* 112 8
+ 148 238
= 6874 6875
all 6876
spec 74 5 1084
spec 6877 6692 6878
spec 6873 364 6879
refl 6867
law 6881
subst 6869 6861 6704 6880 6882
+ 1 6864
= 6865 6884
spec 53 5 1084
refl 6862
law 6887
subst 6885 6860 5 6886 6888
subst 6866 6867 6705 6883 6889
* 17 216
+ 6863 70
= 6891 6892
spec 6877 51 6878
spec 6893 6815 6894
subst 6859 6862 6705 6890 6895
refl 6856
law 6897
subst 6858 6850 6705 6896 6898
+ 1 6853
= 6854 6900
= 6852 1
* 1 6815
+ 52 6903
* 5 6819
+ 6860 6905
= 6906 1
+ 1 6903
+ 5 6905
= 6909 8
* 5 6870
+ 6711 59
= 6911 6912
spec 74 1 1084
spec 73 6692 6914
spec 6913 364 6915
refl 6908
law 6917
subst 6910 6903 6823 6916 6918
+ 1 6905
= 6906 6920
spec 53 1 1084
refl 6904
law 6923
subst 6921 52 1 6922 6924
subst 6907 6908 6824 6919 6925
* 5 216
+ 6860 59
= 6927 6928
spec 73 51 6914
spec 6929 6815 6930
subst 6902 6904 6824 6926 6931
refl 6851
law 6933
subst 6901 6849 6824 6932 6934
subst 6855 6856 6825 6899 6935
* 6818 1
+ 59 70
= 6937 6938
spec 80 1 1084
spec 79 5 6940
spec 6939 6816 6941
subst 6822 6851 6825 6936 6942
subst 6822 6825 6708 6848 6943
* 13 4810
* 6818 4845
= 6946 6937
= 4845 1
+ 6815 51
+ 6819 51
= 6950 1
+ 51 364
+ 6692 6952
+ 6710 216
+ 51 6870
= 6954 6955
+ 6749 8
+ 6749 1
+ 5 6958
= 6957 6959
all 6960
spec 34 6692 1084
spec 6961 51 6962
spec 6956 364 6963
+ 364 51
+ 6692 6965
+ 512 51
+ 6710 6967
= 6968 6870
+ 1 512
= 1472 6970
spec 15 364 1084
spec 6971 51 6972
refl 6966
law 6974
subst 6969 6965 6952 6973 6975
+ 6819 1
+ 6710 1472
= 6977 6978
+ 6749 5
+ 6980 1
= 6981 6957
all 6982
spec 23 6692 1084
spec 6983 364 6984
spec 6979 51 6985
subst 6951 6966 6953 6976 6986
subst 6951 6953 6816 6964 6987
s 6815
= 1 6950
+ 6815 0
s 6991
+ 6819 0
s 6993
= 6994 193
add0 6815
law 6996
refl 6992
law 6998
subst 6995 6991 6815 6997 6999
addS 6815 0
law 7001
subst 6951 6992 6989 7000 7002
refl 6949
law 7004
subst 6990 6949 6989 7003 7005
= 4845 193
= 4844 1
* 3236 364
* 6952 512
= 7010 1
+ 364 6692
spec 6971 6692 6972
+ 6337 6692
* 51 512
+ 7015 6710
+ 1 6710
= 7016 7017
spec 56 364 1084
refl 7014
law 7020
subst 7018 6337 364 7019 7021
* 6952 1
+ 55 2704
= 7023 7024
spec 3263 127 3264
spec 7025 364 7026
subst 7011 7014 7012 7022 7027
subst 7011 7012 6815 7013 7028
= 4844 2071
= 563 1
= 1467 5633
spec 15 127 1084
spec 7032 51 7033
= 1 6965
= 6965 1
+ 364 0
s 7037
= 7038 193
add0 127
law 7040
refl 3281
law 7042
subst 7039 3280 127 7041 7043
addS 127 0
law 7045
subst 7036 3281 561 7044 7046
refl 3275
law 7048
subst 7035 3275 561 7047 7049
subst 7031 3275 3236 7034 7050
refl 4809
law 7052
subst 7030 561 3236 7051 7053
subst 7008 7009 6815 7029 7054
refl 4810
law 7056
subst 7007 4809 6815 7055 7057
subst 6948 6989 6949 7006 7058
subst 6948 6949 6816 6988 7059
refl 6945
law 7061
subst 6947 4810 6816 7060 7062
= 6671 4850
spec 6180 1 6181
refl 6667
law 7066
subst 7064 8 13 7065 7067
subst 6814 6945 6817 7063 7068
subst 6814 6817 6708 6944 7069
refl 6668
law 7071
subst 6813 6667 6708 7070 7072
subst 6703 6709 6701 6812 7073
subst 6702 6668 6701 7074 7072
+ 6698 6824
+ 6713 127
+ 6712 7077
+ 17 7078
+ 7079 6827
= 7080 1
+ 2018 6697
+ 6693 7082
+ 1 7083
+ 5 7084
+ 860 7078
+ 6711 7086
+ 5 7087
+ 17 7088
= 7089 1
+ 5 7083
+ 1 7091
+ 17 7087
+ 5 7093
= 7094 8
= 7093 1
+ 5 7082
+ 6693 7097
+ 17 7086
+ 6711 7099
= 7100 6731
+ 17 2259
+ 860 25
= 7102 7103
+ 5 113
= 6765 7105
all 7106
spec 34 5 1084
spec 7107 2018 7108
spec 7104 6697 7109
refl 7098
law 7111
subst 7101 7097 6699 7110 7112
+ 17 6731
+ 6711 25
= 7114 7115
spec 7107 6693 7108
spec 7116 7082 7117
subst 7096 7098 6700 7113 7118
refl 7092
law 7120
subst 7095 7091 6700 7119 7121
spec 7107 1 7108
spec 32 7083 7123
subst 7090 7092 6701 7122 7124
+ 6697 6824
+ 5 7126
+ 7078 6827
+ 17 7128
= 7129 25
= 7128 1
+ 2018 6696
+ 6693 7132
+ 1 7133
+ 6694 7134
+ 860 7077
+ 6711 7136
+ 5 7137
+ 6712 7138
= 7139 1
+ 6694 7133
+ 1 7141
+ 6712 7137
+ 5 7143
= 7144 8
= 7143 1
+ 6694 7132
+ 6693 7147
+ 6712 7136
+ 6711 7149
= 7150 6731
+ 6712 2259
+ 6712 1
+ 860 7153
= 7152 7154
+ 6750 1
+ 5 7156
= 6753 7157
all 7158
spec 34 6694 1084
spec 7159 2018 7160
spec 7155 6696 7161
refl 7148
law 7163
subst 7151 7147 7082 7162 7164
+ 6712 6731
+ 6711 7153
= 7166 7167
spec 7159 6693 7160
spec 7168 7132 7169
subst 7146 7148 7083 7165 7170
refl 7142
law 7172
subst 7145 7141 7083 7171 7173
+ 6712 8
+ 5 7153
= 7175 7176
spec 7159 1 7160
spec 7177 7133 7178
subst 7140 7142 7084 7174 7179
+ 6696 6824
+ 6694 7181
+ 7077 6827
+ 6712 7183
= 7184 7153
= 7183 1
+ 2018 112
+ 6693 7187
+ 1 7188
+ 6695 7189
+ 860 127
+ 6711 7191
+ 5 7192
+ 6713 7193
= 7194 1
+ 6695 7188
+ 1 7196
+ 6713 7192
+ 5 7198
= 7199 8
= 7198 1
+ 6695 7187
+ 6693 7202
+ 6713 7191
+ 6711 7204
= 7205 6731
+ 6713 2259
+ 860 6746
= 7207 7208
* 112 519
+ 7210 8
+ 7210 1
+ 5 7212
= 7211 7213
all 7214
spec 34 6695 1084
spec 7215 2018 7216
spec 7209 112 7217
refl 7203
law 7219
subst 7206 7202 7132 7218 7220
+ 6713 6731
+ 6711 6746
= 7222 7223
spec 7215 6693 7216
spec 7224 7187 7225
subst 7201 7203 7133 7221 7226
refl 7197
law 7228
subst 7200 7196 7133 7227 7229
+ 6713 8
+ 5 6746
= 7231 7232
spec 7215 1 7216
spec 7233 7188 7234
subst 7195 7197 7134 7230 7235
+ 112 6824
+ 6695 7237
+ 127 6827
+ 6713 7239
= 7240 6746
= 7239 1
+ 112 6823
+ 1 7243
+ 127 6826
+ 5 7245
= 7246 8
= 7245 1
+ 112 2018
+ 6693 7249
+ 127 860
+ 6711 7251
= 7252 6731
spec 3272 2018 3273
refl 7250
law 7255
subst 7253 7249 7187 7254 7256
+ 127 6731
+ 6711 128
= 7258 7259
+ 364 8
+ 5 1467
= 7261 7262
all 7263
spec 34 112 1084
spec 7264 6693 7265
spec 7260 2018 7266
subst 7248 7250 7188 7257 7267
refl 7244
law 7269
subst 7247 7243 7188 7268 7270
+ 127 8
+ 5 128
= 7272 7273
spec 7264 1 7265
spec 7274 6823 7275
subst 7242 7244 7189 7271 7276
refl 7238
law 7278
subst 7241 7237 7189 7277 7279
+ 7077 1
+ 6713 128
= 7281 7282
+ 7210 5
+ 7284 1
= 7285 7211
all 7286
spec 23 6695 1084
spec 7287 112 7288
spec 7283 6824 7289
subst 7186 7238 7190 7280 7290
subst 7186 7190 7134 7236 7291
refl 7182
law 7293
subst 7185 7181 7134 7292 7294
+ 7078 1
+ 6712 7281
= 7296 7297
spec 6755 6696 6756
spec 7298 6824 7299
subst 7131 7182 7135 7295 7300
subst 7131 7135 7084 7180 7301
refl 7127
law 7303
subst 7130 7126 7084 7302 7304
+ 7079 1
+ 17 7296
= 7306 7307
spec 6767 6697 6768
spec 7308 6824 7309
subst 7081 7127 7085 7305 7310
subst 7081 7085 6701 7125 7311
+ 6698 5456
+ 7079 6684
= 7314 7306
= 6684 1
* 6816 1
* 6820 5
= 7318 1
* 6815 1
+ 55 7320
* 6819 5
+ 723 7322
= 7323 1
+ 1 7320
+ 5 7322
= 7326 8
= 7322 1
* 6692 1
+ 7329 2704
* 6710 5
+ 7331 2668
= 7332 1
+ 6693 2704
+ 6711 2668
= 7335 6731
refl 7334
law 7337
subst 7336 2704 2018 2812 7338
+ 1 2668
= 7332 7340
= 7331 1
* 127 2018
* 364 860
= 7344 1
* 2918 364
* 6695 1
* 5 2704
= 7347 7348
spec 86 1 1084
spec 85 127 7350
spec 7349 364 7351
* 3094 364
* 3321 512
= 7354 2071
spec 66 127 1084
spec 2805 1 7356
refl 7353
law 7358
subst 7355 3094 2918 7357 7359
= 1 7354
* 3321 1
* 364 59
= 7362 7363
* 2668 1
* 512 59
= 7365 7366
all 7367
spec 86 127 1084
spec 7368 1 7369
spec 7364 364 7370
subst 7361 7353 7343 7371 7359
subst 7345 7353 7346 7360 7372
subst 7345 7346 6693 7352 7373
* 127 2704
* 364 2668
= 7376 2704
refl 7375
law 7378
subst 7377 2704 2018 2812 7379
* 6710 1
* 364 2615
= 7381 7382
spec 7368 364 7369
spec 7383 1 7384
subst 7342 7375 7343 7380 7385
subst 7342 7343 6693 7374 7386
refl 7330
law 7388
subst 7341 7329 6693 7387 7389
subst 7333 7334 6823 7339 7390
* 6819 1
+ 7381 2615
= 7392 7393
* 6980 1
* 6749 1
+ 7396 59
= 7395 7397
all 7398
spec 80 6692 1084
spec 7399 364 7400
spec 7394 1 7401
subst 7328 7330 6823 7391 7402
refl 7325
law 7404
subst 7327 7320 6823 7403 7405
+ 1 7322
= 7323 7407
spec 56 1 1084
refl 7321
law 7410
subst 7408 55 1 7409 7411
subst 7324 7325 6824 7406 7412
* 6820 1
+ 55 7392
= 7414 7415
spec 3263 6815 3264
spec 7416 1 7417
subst 7319 7321 6824 7413 7418
= 6684 64
subst 7420 4810 6816 7060 6687
subst 7316 7317 6824 7419 7421
refl 7313
law 7423
subst 7315 5456 6824 7422 7424
+ 1 6684
= 6690 7426
= 6681 1
= 6681 3271
= 6680 1
= 6680 70
refl 6674
law 7432
subst 7431 4810 6816 7060 7433
subst 7430 6850 6705 6896 7434
refl 6675
law 7436
subst 7429 6674 6705 7435 7437
subst 7428 6734 6698 6771 7438
+ 6675 5456
refl 7440
law 7441
subst 7427 6675 6698 7439 7442
subst 6691 7313 7076 7425 7443
subst 6691 7076 6701 7312 7444
subst 6691 6701 6668 7075 7445
subst 6683 5456 17 6689 7446
subst 6673 6675 512 6679 7447
mp 6669 6670 7448
intro 7449
mp 6666 1084 7450
intro 7451
gen 7452
mp 6660 1084 7453
intro 7454
dne 7455
mp 6657 1084 7456
intro 7457
gen 7458
mp 465 6652 7459
intro 7460
dne 7461
mp 479 6646 7462
intro 7463
intro 7464
intro 7465
gen 7466
gen 7467
gen 7468
gen 7469
gen 7470
mp 489 6639 7471
intro 7472
* 127 112
+ 7474 17
* 666 7475
+ 112 7476
= 7477 1
* 1 3081
* 17 112
* 1 7480
* 112 112
* 17 7482
* 1 7483
+ 17 7480
+ 5 7485
+ 7484 7486
+ 7481 7487
+ 7479 7488
+ 64 7489
* 5 7475
+ 7491 112
* 7492 561
+ 7493 17
= 1 7494
= 7494 1
+ 7484 7485
+ 7481 7497
+ 7479 7498
+ 64 7499
+ 7500 5
* 5 17
* 5 3086
* 112 127
* 5 7504
* 127 127
* 112 7506
* 5 7507
+ 112 7504
+ 7508 7509
+ 7505 7510
+ 7503 7511
+ 7502 7512
+ 7513 17
= 7514 1
+ 7499 5
+ 64 7516
+ 7512 17
+ 7502 7518
+ 7502 1
= 7519 7520
= 7518 1
+ 7498 5
+ 7479 7523
+ 7511 17
+ 7503 7525
+ 7503 1
= 7526 7527
= 7525 1
+ 7497 5
+ 7481 7530
+ 7510 17
+ 7505 7532
+ 7505 1
= 7533 7534
= 7532 1
+ 7485 5
+ 7484 7537
+ 7509 17
+ 7508 7539
+ 7508 1
= 7540 7541
= 7539 1
+ 5 7480
+ 17 7544
+ 112 25
+ 17 113
= 7546 7547
all 7274
spec 34 17 1084
spec 7549 5 7550
spec 7548 7480 7551
+ 7480 5
+ 17 7553
+ 7504 17
+ 112 7555
= 7556 113
+ 7504 1
+ 1 7504
= 7558 7559
spec 15 7480 1084
spec 7560 5 7561
refl 7554
law 7563
subst 7557 7553 7544 7562 7564
+ 7509 1
+ 112 7558
= 7566 7567
+ 4284 1
= 7569 7272
all 7570
spec 23 17 1084
spec 7571 7480 7572
spec 7568 5 7573
subst 7543 7554 7545 7565 7574
subst 7543 7545 7486 7552 7575
refl 7538
law 7577
subst 7542 7537 7486 7576 7578
+ 7510 1
+ 7508 7566
= 7580 7581
* 364 364
* 127 7583
* 17 7584
+ 7585 5
+ 7586 1
+ 7585 8
= 7587 7588
all 7589
spec 23 7484 1084
spec 7590 7485 7591
spec 7582 5 7592
subst 7536 7538 7487 7579 7593
refl 7531
law 7595
subst 7535 7530 7487 7594 7596
+ 7511 1
+ 7505 7580
= 7598 7599
* 17 6692
+ 7601 5
+ 7602 1
+ 7601 8
= 7603 7604
all 7605
spec 23 7481 1084
spec 7606 7497 7607
spec 7600 5 7608
subst 7529 7531 7488 7597 7609
refl 7524
law 7611
subst 7528 7523 7488 7610 7612
+ 7512 1
+ 7503 7598
= 7614 7615
* 112 364
* 17 7617
+ 7618 5
+ 7619 1
+ 7618 8
= 7620 7621
all 7622
spec 23 7479 1084
spec 7623 7498 7624
spec 7616 5 7625
subst 7522 7524 7489 7613 7626
refl 7517
law 7628
subst 7521 7516 7489 7627 7629
+ 7513 1
+ 7502 7614
= 7631 7632
+ 7553 1
+ 7480 8
= 7634 7635
all 7636
spec 23 64 1084
spec 7637 7499 7638
spec 7633 5 7639
subst 7515 7517 7490 7630 7640
= 7494 42
= 7493 1
+ 7481 17
+ 64 7644
* 7645 3234
+ 7505 112
+ 7502 7647
* 7648 3236
= 7649 1
+ 64 7479
+ 7651 7498
+ 7502 7503
+ 7653 1
+ 7502 7527
= 7654 7655
spec 7637 7479 7638
spec 7656 7498 7657
* 64 3234
* 7644 3234
+ 7659 7660
* 7502 3236
* 7647 3236
+ 7662 7663
= 7664 1
+ 7651 7660
+ 7653 7663
= 7667 7654
= 7663 1
+ 7481 7484
+ 7670 7485
+ 7505 7508
+ 7672 1
+ 7505 7541
= 7673 7674
spec 7606 7484 7607
spec 7675 7485 7676
* 7481 3234
* 17 3234
+ 7678 7679
* 7505 3236
* 112 3236
+ 7681 7682
= 7683 1
+ 7670 7679
+ 7672 7682
= 7686 7673
= 7682 1
+ 6863 7480
* 112 51
+ 7690 7504
= 7691 7559
spec 53 17 1084
refl 7689
law 7694
subst 7692 6863 17 7693 7695
* 112 216
+ 7690 238
= 7697 7698
* 127 8
+ 3312 3094
= 7700 7701
all 7702
spec 74 17 1084
spec 7703 51 7704
spec 7699 112 7705
subst 7688 7689 7485 7696 7706
refl 7685
law 7708
subst 7687 7679 7485 7707 7709
+ 1 7682
= 7683 7711
= 7681 1
* 7481 51
* 7481 112
+ 7714 7715
* 7505 51
* 7505 127
+ 7717 7718
= 7719 1
+ 7481 7715
+ 7505 7718
= 7722 7534
= 7718 1
* 7480 112
* 1 7725
* 7504 127
* 5 7727
= 7728 59
* 7504 1
* 112 3094
= 7730 7731
* 3312 1
* 127 59
= 7733 7734
all 7735
spec 86 17 1084
spec 7736 112 7737
spec 7732 112 7738
refl 7726
law 7740
subst 7729 7725 7483 7739 7741
* 7505 1
* 5 7730
= 7743 7744
spec 85 7480 7350
spec 7745 112 7746
subst 7724 7726 7484 7742 7747
refl 7721
law 7749
subst 7723 7715 7484 7748 7750
+ 1 7718
= 7719 7752
spec 53 7481 1084
refl 7716
law 7755
subst 7753 7714 7481 7754 7756
subst 7720 7721 7670 7751 7757
* 7505 216
+ 7717 7743
= 7759 7760
* 7601 8
* 7601 5
* 7601 1
+ 7763 7764
= 7762 7765
all 7766
spec 74 7481 1084
spec 7767 51 7768
spec 7761 112 7769
subst 7713 7716 7670 7758 7770
refl 7680
law 7772
subst 7712 7678 7670 7771 7773
subst 7684 7685 7671 7710 7774
* 7647 1
+ 7743 238
= 7776 7777
* 7602 1
+ 7764 59
= 7779 7780
all 7781
spec 80 7481 1084
spec 7782 17 7783
spec 7778 3234 7784
subst 7669 7680 7671 7775 7785
subst 7669 7671 7498 7677 7786
refl 7666
law 7788
subst 7668 7660 7498 7787 7789
+ 1 7663
= 7664 7791
= 7662 1
* 64 51
* 64 112
+ 7794 7795
* 7502 51
* 7502 127
+ 7797 7798
= 7799 1
+ 64 7795
+ 7502 7798
= 7802 7520
* 7502 1
* 5 70
= 7804 7805
spec 85 5 7350
spec 7806 112 7807
refl 7801
law 7809
subst 7803 7795 7479 7808 7810
+ 1 7798
= 7799 7812
spec 53 64 1084
refl 7796
law 7815
subst 7813 7794 64 7814 7816
subst 7800 7801 7651 7811 7817
* 7502 216
+ 7797 7804
= 7819 7820
* 7480 8
* 7480 5
* 7480 1
+ 7823 7824
= 7822 7825
all 7826
spec 74 64 1084
spec 7827 51 7828
spec 7821 112 7829
subst 7793 7796 7651 7818 7830
refl 7661
law 7832
subst 7792 7659 7651 7831 7833
subst 7665 7666 7652 7790 7834
* 7648 1
+ 7804 7776
= 7836 7837
* 7553 1
+ 7824 59
= 7839 7840
all 7841
spec 80 64 1084
spec 7842 7644 7843
spec 7838 3234 7844
subst 7650 7661 7652 7835 7845
subst 7650 7652 7500 7658 7846
* 7645 283
* 7648 561
= 7849 7836
refl 7848
law 7851
subst 7850 283 3234 3294 7852
* 1 561
= 7493 7854
= 7492 1
+ 64 7481
+ 7857 17
+ 7502 7505
+ 7859 1
+ 7502 7534
= 7860 7861
spec 7637 7481 7638
spec 7862 17 7863
= 7492 4470
= 7491 1
* 1 7544
* 5 25
+ 7502 59
= 7868 7869
spec 73 5 6914
spec 7870 7480 7871
= 7491 59
= 7475 1
= 7475 42
spec 3095 17 3096
refl 445
law 7877
subst 7875 348 7480 7876 7878
subst 7874 7553 7544 7562 7879
refl 448
law 7881
subst 7873 445 7544 7880 7882
subst 7866 7867 7857 7872 7883
refl 449
law 7885
subst 7865 448 7857 7884 7886
subst 7856 7858 7645 7864 7887
refl 450
law 7889
subst 7855 449 7645 7888 7890
subst 7643 7848 7646 7853 7891
subst 7643 7646 7500 7847 7892
refl 451
law 7894
subst 7642 450 7500 7893 7895
subst 7496 7501 7490 7641 7896
subst 7495 451 7490 7897 7895
+ 7484 7544
+ 7481 7899
+ 7479 7900
+ 64 7901
+ 17 7902
+ 17 7504
+ 7508 7904
+ 7505 7905
+ 7503 7906
+ 7502 7907
+ 112 7908
= 7909 1
+ 17 7901
+ 64 7911
+ 112 7907
+ 7502 7913
= 7914 7520
= 7913 1
+ 17 7900
+ 7479 7917
+ 112 7906
+ 7503 7919
= 7920 7527
= 7919 1
+ 17 7899
+ 7481 7923
+ 112 7905
+ 7505 7925
= 7926 7534
= 7925 1
+ 7484 7545
+ 112 7904
+ 7508 7930
= 7931 7541
refl 7929
law 7933
subst 7932 7545 7486 7552 7934
+ 112 7541
+ 7508 113
= 7936 7937
spec 7549 7484 7550
spec 7938 7544 7939
subst 7928 7929 7487 7935 7940
refl 7924
law 7942
subst 7927 7923 7487 7941 7943
+ 112 7534
+ 7505 113
= 7945 7946
spec 7549 7481 7550
spec 7947 7899 7948
subst 7922 7924 7488 7944 7949
refl 7918
law 7951
subst 7921 7917 7488 7950 7952
+ 112 7527
+ 7503 113
= 7954 7955
spec 7549 7479 7550
spec 7956 7900 7957
subst 7916 7918 7489 7953 7958
refl 7912
law 7960
subst 7915 7911 7489 7959 7961
+ 112 7520
+ 7502 113
= 7963 7964
spec 7549 64 7550
spec 7965 7901 7966
subst 7910 7912 7490 7962 7967
= 7477 113
= 7476 1
+ 1 844
+ 51 7971
* 7972 7544
* 5 127
+ 5 7974
+ 51 7975
* 7976 7904
= 7977 1
+ 7479 7670
+ 64 7979
+ 7544 7980
+ 7503 7672
+ 7502 7982
+ 7904 7983
= 7984 1
+ 7484 7480
+ 7481 7986
+ 7479 7987
+ 64 7988
+ 5 7989
+ 7508 7504
+ 7505 7991
+ 7503 7992
+ 7502 7993
+ 17 7994
= 7995 1
+ 5 7988
+ 64 7997
+ 17 7993
+ 7502 7999
= 8000 7520
= 7999 1
+ 5 7987
+ 7479 8003
+ 17 7992
+ 7503 8005
= 8006 7527
= 8005 1
+ 5 7986
+ 7481 8009
+ 17 7991
+ 7505 8011
= 8012 7534
+ 17 7541
+ 7508 25
= 8014 8015
spec 7107 7484 7108
spec 8016 7480 8017
refl 8010
law 8019
subst 8013 8009 7899 8018 8020
+ 17 7534
+ 7505 25
= 8022 8023
spec 7107 7481 7108
spec 8024 7986 8025
subst 8008 8010 7900 8021 8026
refl 8004
law 8028
subst 8007 8003 7900 8027 8029
+ 17 7527
+ 7503 25
= 8031 8032
spec 7107 7479 7108
spec 8033 7987 8034
subst 8002 8004 7901 8030 8035
refl 7998
law 8037
subst 8001 7997 7901 8036 8038
+ 17 7520
+ 7502 25
= 8040 8041
spec 7107 64 7108
spec 8042 7988 8043
subst 7996 7998 7902 8039 8044
+ 7480 7980
+ 5 8046
+ 7504 7983
+ 17 8048
= 8049 25
= 8048 1
+ 7480 7979
+ 64 8052
+ 7504 7982
+ 7502 8054
= 8055 7520
= 8054 1
+ 7480 7670
+ 7479 8058
+ 7504 7672
+ 7503 8060
= 8061 7527
= 8060 1
+ 7480 7484
+ 7481 8064
+ 7504 7508
+ 7505 8066
= 8067 7534
spec 7560 7484 7561
refl 8065
law 8070
subst 8068 8064 7986 8069 8071
+ 7504 7534
+ 7505 7558
= 8073 8074
+ 6692 8
+ 6692 1
+ 5 8077
= 8076 8078
all 8079
spec 34 7480 1084
spec 8080 7481 8081
spec 8075 7484 8082
subst 8063 8065 7987 8072 8083
refl 8059
law 8085
subst 8062 8058 7987 8084 8086
+ 7504 7527
+ 7503 7558
= 8088 8089
spec 8080 7479 8081
spec 8090 7670 8091
subst 8057 8059 7988 8087 8092
refl 8053
law 8094
subst 8056 8052 7988 8093 8095
+ 7504 7520
+ 7502 7558
= 8097 8098
spec 8080 64 8081
spec 8099 7979 8100
subst 8051 8053 7989 8096 8101
refl 8047
law 8103
subst 8050 8046 7989 8102 8104
+ 7904 1
+ 17 7558
= 8106 8107
spec 6767 7480 6768
spec 8108 7980 8109
subst 7985 8047 7990 8105 8110
subst 7985 7990 7902 8045 8111
* 51 7544
* 7971 7544
+ 8113 8114
* 51 7904
* 7975 7904
+ 8116 8117
= 8118 1
+ 7544 8114
+ 7904 8117
= 8121 8106
= 8117 1
+ 7479 7484
+ 7857 8124
+ 7503 7508
+ 7859 8126
= 8127 1
+ 7481 8124
+ 64 8129
+ 7505 8126
+ 7502 8131
= 8132 7520
+ 7505 7527
+ 7503 7534
= 8134 8135
+ 7601 1
+ 5 8137
= 7604 8138
all 8139
spec 34 7481 1084
spec 8140 7479 8141
spec 8136 7484 8142
refl 8130
law 8144
subst 8133 8129 7979 8143 8145
spec 7862 8124 7863
subst 8128 8130 7980 8146 8147
* 844 7544
+ 7867 8149
* 5 7904
* 7974 7904
+ 8151 8152
= 8153 1
+ 7857 8149
+ 7859 8152
= 8156 7860
= 8152 1
* 844 5
* 844 7480
+ 8159 8160
* 7974 17
* 7974 7504
+ 8162 8163
= 8164 1
+ 7479 8160
+ 7503 8163
= 8167 7527
= 8163 1
* 112 7480
* 1 8170
* 127 7504
* 5 8172
= 8173 59
= 8172 1
* 348 112
* 7474 127
= 8177 2918
refl 8176
law 8179
subst 8178 348 7480 7876 8180
= 1 8177
* 7474 1
* 127 238
= 8183 8184
all 7364
spec 86 112 1084
spec 8186 17 8187
spec 8185 112 8188
subst 8182 8176 8170 8189 8180
subst 8175 8176 7725 8181 8190
subst 8175 7725 7483 7739 8191
refl 8171
law 8193
subst 8174 8170 7483 8192 8194
* 7974 1
* 5 3094
= 8196 8197
spec 85 112 7350
spec 8198 7480 8199
subst 8169 8171 7484 8195 8200
refl 8166
law 8202
subst 8168 8160 7484 8201 8203
+ 1 8163
= 8164 8205
= 8162 1
* 1 148
* 5 146
= 8209 59
refl 8208
law 8211
subst 8210 148 3081 3097 8212
spec 8198 5 8199
subst 8207 8208 7479 8213 8214
refl 8161
law 8216
subst 8206 8159 7479 8215 8217
subst 8165 8166 8124 8204 8218
* 7974 25
+ 8162 8196
= 8220 8221
* 17 364
* 8223 8
* 8223 5
* 8223 1
+ 8225 8226
= 8224 8227
all 8228
spec 74 844 1084
spec 8229 5 8230
spec 8222 7480 8231
subst 8158 8161 8124 8219 8232
refl 8155
law 8234
subst 8157 8149 8124 8233 8235
+ 1 8152
= 8153 8237
refl 8150
law 8239
subst 8238 7867 7857 7872 8240
subst 8154 8155 8125 8236 8241
* 7975 1
+ 59 8196
= 8243 8244
spec 79 844 6940
spec 8245 7544 8246
subst 8123 8150 8125 8242 8247
subst 8123 8125 7980 8148 8248
refl 8120
law 8250
subst 8122 8114 7980 8249 8251
+ 1 8117
= 8118 8253
= 8116 1
* 51 7480
+ 723 8256
* 51 7504
+ 3240 8258
= 8259 1
+ 5 8256
+ 17 8258
= 8262 25
spec 56 7480 1084
refl 8261
law 8265
subst 8263 8256 7480 8264 8266
+ 1 8258
= 8259 8268
refl 8257
law 8270
subst 8269 723 5 3251 8271
subst 8260 8261 7544 8267 8272
* 51 25
+ 3240 55
= 8274 8275
* 51 8
+ 723 55
= 8277 8278
all 8279
spec 74 51 1084
spec 8280 5 8281
spec 8276 7480 8282
subst 8255 8257 7544 8273 8283
refl 8115
law 8285
subst 8254 8113 7544 8284 8286
subst 8119 8120 7981 8252 8287
* 7976 1
+ 55 8243
= 8289 8290
spec 3263 7971 3264
spec 8291 7544 8292
subst 7978 8115 7981 8288 8293
subst 7978 7981 7902 8112 8294
* 7972 445
* 7976 7475
= 8297 8289
refl 8296
law 8299
subst 8298 445 7544 7880 8300
* 1 7475
= 7476 8302
= 666 1
+ 7971 51
+ 7975 51
= 8306 1
+ 51 844
+ 1 8308
+ 5 216
+ 51 8
= 8310 8311
spec 34 1 1084
spec 33 51 8313
spec 8312 844 8314
+ 844 51
+ 1 8316
+ 7974 51
+ 5 8318
= 8319 8
+ 7974 1
+ 1 7974
= 8321 8322
spec 15 844 1084
spec 8323 51 8324
refl 8317
law 8326
subst 8320 8316 8308 8325 8327
+ 7975 1
+ 5 8321
= 8329 8330
spec 22 844 6809
spec 8331 51 8332
subst 8307 8317 8309 8328 8333
subst 8307 8309 7972 8315 8334
s 7971
= 1 8306
+ 7971 0
s 8338
+ 7975 0
s 8340
= 8341 193
add0 7971
law 8343
refl 8339
law 8345
subst 8342 8338 7971 8344 8346
addS 7971 0
law 8348
subst 8307 8339 8336 8347 8349
refl 8305
law 8351
subst 8337 8305 8336 8350 8352
= 666 193
= 568 1
* 3234 1
* 3236 5
= 8357 1
+ 55 238
+ 723 3312
= 8360 1
+ 1 238
+ 5 3312
= 8363 8
spec 3095 1 3096
refl 8362
law 8366
subst 8364 238 844 8365 8367
+ 1 3312
= 8360 8369
refl 8359
law 8371
subst 8370 55 1 7409 8372
subst 8361 8362 7971 8368 8373
spec 3258 1 3265
subst 8358 8359 7971 8374 8375
= 568 64
refl 288
law 8378
subst 8377 283 3234 3294 8379
subst 8355 8356 7971 8376 8380
refl 444
law 8382
subst 8354 288 7971 8381 8383
subst 8304 8336 8305 8353 8384
subst 8304 8305 7972 8335 8385
refl 446
law 8387
subst 8303 444 7972 8386 8388
subst 7970 8296 7973 8301 8389
subst 7970 7973 7902 8295 8390
refl 447
law 8392
subst 7969 446 7902 8391 8393
subst 7478 7903 7490 7968 8394
subst 7478 7490 451 7898 8395
gen 8396
gen 8397
gen 8398
gen 8399
mp 456 7473 8400
intro 8401
imp 423 6211
all 8403
imp 8404 89
all 8405
imp 8406 89
imp 204 8407
all 8408
spec 8408 1 1084
mp 92 8410 2802
intro 8411
imp 287 6211
all 8413
imp 8414 89
all 8415
imp 8416 89
imp 379 8417
imp 8408 8418
all 8419
= 7 0
imp 8421 89
all 8422
imp 8423 89
imp 8424 434
all 8425
imp 8426 89
all 8427
imp 8428 89
imp 97 8429
ind 8408
* 6 112
s 8432
* 8433 1
* 303 0
s 8435
= 8434 8436
imp 8437 89
all 8438
imp 8439 89
imp 8424 8440
all 8441
spec 8427 0 1084
spec 181 1 1084
imp 97 186
imp 859 8445
imp 108 1659
imp 1853 8447
all 8448
spec 125 193 1084
spec 8449 0 8450
spec 8446 1 8451
mp 8424 8452 1084
spec 97 1 1084
mp 97 8453 8454
mp 180 8444 8455
intro 8456
dne 8457
intro 8458
gen 8459
mp 8442 8443 8460
intro 8461
intro 8462
mp 8430 8431 8463
spec 5415 5 5416
mp 102 8465 5418
mp 379 8466 1084
mp 204 1084 8467
= 7 561
imp 8469 89
all 8470
imp 8471 89
* 4845 17
s 8473
= 6221 8474
imp 8475 89
all 8476
imp 8477 89
imp 8472 8478
all 8479
imp 8480 89
all 8481
imp 8482 89
* 384 5
= 8484 6424
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
= 113 112
imp 8491 89
all 8492
imp 8493 89
* 514 5
= 8495 6435
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 6202 8502
imp 6363 8503
imp 4843 8504
imp 4836 8505
imp 1480 4889
imp 229 8507
all 8508
* 685 5
s 6467
= 8510 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 379 8518
imp 4978 8519
imp 8509 8520
imp 2768 8521
all 8522
= 216 519
imp 8524 89
all 8525
imp 8526 89
= 59 690
imp 8528 89
all 8529
imp 8530 89
imp 363 8531
imp 229 8532
all 8533
* 1086 5
* 5066 1
s 8536
= 8535 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 379 8544
imp 375 8545
imp 8534 8546
imp 8527 8547
all 8548
all 8549
spec 400 112 1084
spec 8550 17 8551
spec 8523 17 8552
spec 8506 5 8553
mp 359 8554 1084
mp 371 8555 1084
spec 92 17 1084
mp 8494 8556 8557
mp 1544 8558 1084
= 7 563
imp 8560 89
all 8561
imp 8562 89
* 6575 17
s 8564
= 6607 8565
imp 8566 89
all 8567
imp 8568 89
imp 8563 8569
all 8570
imp 8571 89
all 8572
imp 8573 89
= 7 738
imp 8575 89
all 8576
imp 8577 89
* 5165 1
* 5196 17
s 8580
= 8579 8581
imp 8582 89
all 8583
imp 8584 89
imp 8578 8585
all 8586
imp 8587 89
all 8588
imp 8589 89
* 127 8565
+ 8591 17
* 6575 8592
s 8593
= 6607 8594
imp 8595 89
all 8596
imp 8597 89
imp 8563 8598
all 8599
* 17 6424
+ 8601 1
spec 8588 8602 1084
* 1086 1
= 8604 5
imp 8605 89
all 8606
imp 8607 89
s 6684
* 6270 8609
* 112 8609
+ 8611 5
* 4845 8612
s 8613
= 1 8594
* 6575 1
s 8616
* 127 8617
+ 8618 1
* 6575 8619
s 8620
* 6577 8617
= 8621 8622
* 5196 1
s 8624
* 5 8625
+ 8626 1
* 5196 8627
s 8628
* 5196 5
s 8630
* 8631 8625
= 8629 8632
all 8633
spec 411 4845 1084
spec 8634 112 8635
spec 8623 5 8636
refl 8614
law 8638
subst 8615 8614 8610 8637 8639
= 1 127
imp 8641 89
* 6577 8565
= 6607 8643
imp 8644 89
all 8645
imp 8646 89
* 5196 364
s 8648
= 8604 8649
imp 8650 89
all 8651
imp 8652 89
* 8649 5
= 8604 8654
imp 8655 89
all 8656
imp 8657 89
imp 8653 8658
= 6527 17
imp 8660 89
all 8661
imp 8662 89
= 6527 69
imp 8664 89
all 8665
imp 8666 89
imp 8663 8667
all 8668
* 193 512
s 8670
spec 249 8671 1084
spec 8669 6270 8672
spec 8659 8609 8673
= 7 364
imp 8675 89
all 8676
imp 8677 89
= 8579 8649
imp 8679 89
all 8680
imp 8681 89
imp 6604 8682
spec 8683 1 1084
spec 209 127 6157
spec 252 1 1084
spec 251 127 8686
mp 8563 8687 1084
mp 1494 8685 8688
mp 8642 8689 1084
mp 8678 8684 8690
mp 6611 8674 8691
mp 8647 1084 8692
intro 8693
* 5196 112
s 8695
* 8649 8696
= 8579 8697
imp 8698 89
all 8699
imp 8700 89
subst 1513 1 127 1084 2911
* 738 690
s 8703
* 8704 1
= 8705 5
imp 8706 89
all 8707
imp 8708 89
* 8609 6270
= 1 8643
* 6577 1
* 1 6577
= 8712 8713
spec 66 6270 1084
spec 8714 8609 8715
refl 8610
law 8717
subst 8711 8610 8710 8716 8718
* 563 519
s 8720
* 8721 1
= 8722 8565
imp 8723 89
all 8724
imp 8725 89
= 8705 8696
imp 8727 89
all 8728
imp 8729 89
* 8696 5
= 8705 8731
imp 8732 89
all 8733
imp 8734 89
imp 8730 8735
* 1001 907
s 8737
* 8738 1
= 8739 17
imp 8740 89
all 8741
imp 8742 89
= 8739 69
imp 8744 89
all 8745
imp 8746 89
imp 8743 8747
all 8748
* 561 512
s 8750
spec 249 8751 1084
spec 8749 8609 8752
spec 8736 6270 8753
* 8751 17
= 8755 8609
spec 8724 17 1084
mp 8756 8757 1084
intro 8758
mp 8726 8754 8759
subst 8709 8710 8610 8719 8760
subst 8701 127 1 8702 8761
mp 8647 1084 8762
intro 8763
mp 8642 8694 8764
intro 8765
dne 8766
subst 8608 8610 8614 8640 8767
intro 8768
gen 8769
mp 8600 8603 8770
intro 8771
mp 8590 1084 8772
intro 8773
gen 8774
mp 8487 1084 8775
intro 8776
dne 8777
mp 8574 1084 8778
intro 8779
gen 8780
mp 8490 8559 8781
intro 8782
dne 8783
mp 8483 1084 8784
intro 8785
gen 8786
mp 8406 8468 8787
intro 8788
dne 8789
intro 8790
intro 8791
gen 8792
mp 8420 8464 8793
mp 8409 8412 8794
intro 8795
intro 8796
gen 8797
gen 8798
mp 443 8402 8799
intro 8800
* 17 3047
+ 8802 5
* 112 8803
s 8804
= 8805 1
* 17 17
* 5 8807
* 1 8808
+ 3268 7502
+ 8809 8810
+ 51 8811
s 348
* 8813 3047
= 1 8814
= 8814 1
+ 51 7502
+ 51 3268
* 8817 8818
+ 51 7480
* 8820 3082
= 8821 1
+ 8809 7502
+ 8818 8823
* 5 7483
+ 8825 7480
+ 3082 8826
= 8827 1
+ 3268 8823
+ 51 8829
+ 3081 8826
+ 51 8831
= 8832 216
+ 8825 1
+ 3081 8834
+ 3081 1
+ 8825 8836
= 8835 8837
+ 3086 8
+ 5 3087
= 8839 8840
all 8841
spec 34 3268 1084
spec 8842 8809 8843
spec 8838 7502 8844
refl 8830
law 8846
subst 8833 8829 8811 8845 8847
+ 3082 1
+ 51 8836
= 8849 8850
+ 3259 1
= 8852 8311
all 8853
spec 23 51 1084
spec 8854 3268 8855
spec 8851 8823 8856
subst 8828 8830 8812 8848 8857
* 51 8818
* 7502 8818
+ 8859 8860
* 51 3082
* 7480 3082
+ 8862 8863
= 8864 1
+ 8818 8860
+ 3082 8863
= 8867 8849
= 8863 1
+ 7502 8809
+ 7480 1
+ 1 7480
= 8871 8872
spec 15 7502 1084
spec 8873 8809 8874
* 7502 3268
+ 7797 8876
* 7480 51
* 7480 3081
+ 8878 8879
= 8880 1
+ 7502 8876
+ 7480 8879
= 8883 8871
= 8879 1
* 1 8807
* 5 8886
* 5 7482
* 17 8888
= 8889 1
* 64 8807
spec 7806 8807 7807
* 59 8807
* 69 7482
* 1 7482
= 8894 8895
= 70 3268
spec 66 5 1084
spec 8897 1 8898
refl 8893
law 8900
subst 8896 59 64 8899 8901
= 1 8894
* 148 1
* 112 59
= 8904 8905
all 8906
spec 86 5 1084
spec 8907 1 8908
spec 84 8807 8909
subst 8903 8893 8887 8910 8901
subst 8890 8893 8891 8902 8911
subst 8890 8891 8809 8892 8912
* 17 3268
* 5 8914
* 112 3081
* 17 8916
= 8917 70
= 8916 1
* 3268 17
* 3081 1
* 5 238
= 8921 8922
spec 85 17 7350
spec 8923 17 8924
* 70 17
* 148 112
= 8927 844
= 238 844
spec 66 17 1084
spec 8929 1 8930
refl 8926
law 8932
subst 8928 70 3268 8931 8933
= 1 8927
spec 7736 1 7737
spec 8906 17 8936
subst 8935 8926 8914 8937 8933
subst 8919 8926 8920 8934 8938
subst 8919 8920 8886 8925 8939
refl 8915
law 8941
subst 8918 8914 8886 8940 8942
* 17 238
= 7824 8944
spec 8907 17 8908
spec 8945 3268 8946
subst 8885 8915 8887 8943 8947
subst 8885 8887 8809 8913 8948
refl 8882
law 8950
subst 8884 8876 8809 8949 8951
+ 1 8879
= 8880 8953
spec 53 7502 1084
refl 8877
law 8956
subst 8954 7797 7502 8955 8957
subst 8881 8882 8870 8952 8958
* 7480 216
+ 8878 7824
= 8960 8961
* 7504 8
* 7504 5
+ 8964 7730
= 8963 8965
all 8966
spec 74 7502 1084
spec 8967 51 8968
spec 8962 3268 8969
subst 8869 8877 8870 8959 8970
subst 8869 8870 8823 8875 8971
refl 8866
law 8973
subst 8868 8860 8823 8972 8974
+ 1 8863
= 8864 8976
= 8862 1
* 51 51
* 51 3268
+ 8979 8980
* 51 3081
+ 8979 8982
= 8983 1
+ 51 8980
+ 51 8982
= 8986 216
spec 56 3268 1084
refl 8985
law 8989
subst 8987 8980 3268 8988 8990
+ 1 8982
= 8983 8992
spec 56 51 1084
refl 8981
law 8995
subst 8993 8979 51 8994 8996
subst 8984 8985 8818 8991 8997
* 51 216
+ 8979 55
= 8999 9000
spec 8280 51 8281
spec 9001 3268 9002
subst 8978 8981 8818 8998 9003
refl 8861
law 9005
subst 8977 8859 8818 9004 9006
subst 8865 8866 8824 8975 9007
* 8820 1
+ 55 7824
= 9009 9010
spec 3263 7502 3264
spec 9011 8818 9012
subst 8822 8861 8824 9008 9013
subst 8822 8824 8812 8858 9014
* 8817 402
* 8820 3047
= 9017 9009
= 3047 1
+ 3268 51
+ 1 3081
= 8836 9021
spec 15 3268 1084
spec 9022 51 9023
s 3268
= 1 3085
= 3085 1
+ 3268 0
s 9028
= 3108 193
add0 3268
law 9031
refl 9029
law 9033
subst 9030 9028 3268 9032 9034
addS 3268 0
law 9036
subst 9027 9029 9025 9035 9037
refl 9020
law 9039
subst 9026 9020 9025 9038 9040
= 3047 193
refl 402
law 9043
subst 9042 70 3268 8931 9044
subst 9019 9025 9020 9041 9045
subst 9019 9020 8818 9024 9046
refl 9016
law 9048
subst 9018 402 8818 9047 9049
* 1 3047
= 8814 9051
= 8813 1
+ 7502 51
spec 8873 51 8874
s 7502
+ 7480 51
= 1 9057
= 9057 1
+ 7502 0
s 9060
+ 7480 0
s 9062
= 9063 193
add0 7502
law 9065
refl 9061
law 9067
subst 9064 9060 7502 9066 9068
addS 7502 0
law 9070
subst 9059 9061 9056 9069 9071
refl 9054
law 9073
subst 9058 9054 9056 9072 9074
= 8813 193
spec 8929 5 8930
refl 407
law 9078
subst 9076 69 7502 9077 9079
subst 9053 9056 9054 9075 9080
subst 9053 9054 8817 9055 9081
refl 408
law 9083
subst 9052 407 8817 9082 9084
subst 8816 9016 8819 9050 9085
subst 8816 8819 8812 9015 9086
subst 8815 408 8812 9087 9084
+ 8811 51
+ 3081 7480
+ 8825 9090
+ 9091 51
= 9092 1
+ 51 8810
+ 8809 9094
+ 8825 216
+ 51 8834
= 9096 9097
* 17 7507
+ 9099 8
+ 9099 1
+ 5 9101
= 9100 9102
all 9103
spec 34 8809 1084
spec 9104 51 9105
spec 9098 8810 9106
+ 8810 51
+ 8809 9108
+ 9090 51
+ 8825 9110
= 9111 8834
= 9110 1
+ 3268 8817
+ 3081 216
= 9115 8850
spec 8842 51 8843
spec 9116 7502 9117
+ 3268 9054
+ 3081 9057
= 9120 8836
refl 9119
law 9122
subst 9121 9054 8817 9055 9123
+ 9090 1
+ 3081 8871
= 9125 9126
+ 3086 5
+ 9128 1
= 9129 8839
all 9130
spec 23 3268 1084
spec 9131 7502 9132
spec 9127 51 9133
subst 9113 9119 9114 9124 9134
subst 9113 9114 9094 9118 9135
refl 9109
law 9137
subst 9112 9108 9094 9136 9138
+ 9091 1
+ 8825 9125
= 9140 9141
+ 9099 5
+ 9143 1
= 9144 9100
all 9145
spec 23 8809 1084
spec 9146 8810 9147
spec 9142 51 9148
subst 9093 9109 9095 9139 9149
subst 9093 9095 8812 9107 9150
s 8811
= 1 9092
+ 8811 0
s 9154
+ 9091 0
s 9156
= 9157 193
add0 8811
law 9159
refl 9155
law 9161
subst 9158 9154 8811 9160 9162
addS 8811 0
law 9164
subst 9093 9155 9152 9163 9165
refl 9089
law 9167
subst 9153 9089 9152 9166 9168
= 8805 193
= 8804 1
* 1 7502
+ 9172 5
+ 1 9173
* 17 9174
* 5 7480
+ 9176 17
+ 5 9177
* 112 9178
= 9179 1
* 17 9173
+ 70 9181
* 112 9177
+ 148 9183
= 9184 1
+ 3268 9181
+ 3081 9183
= 9187 8836
= 9183 1
* 17 9172
+ 9190 69
* 112 9176
+ 9192 348
= 9193 1
+ 8809 69
+ 8825 348
= 9196 8834
refl 9195
law 9198
subst 9197 69 7502 9077 9199
+ 1 348
= 9193 9201
= 9192 1
* 17 7502
* 1 9204
* 5 8170
= 9206 59
= 8170 1
* 7502 17
spec 8945 17 8946
* 69 17
= 8176 844
refl 9211
law 9213
subst 9212 69 7502 9077 9214
= 1 8176
* 348 1
* 112 70
= 9217 9218
spec 7736 5 7737
spec 9219 17 9220
subst 9216 9211 9204 9221 9214
subst 9208 9211 9209 9215 9222
subst 9208 9209 8808 9210 9223
refl 9205
law 9225
subst 9207 9204 8808 9224 9226
* 3268 7502
spec 8923 7502 8924
* 70 7502
* 148 7480
= 9231 7481
refl 9230
law 9233
subst 9232 70 3268 8931 9234
= 1 9231
spec 8906 7502 8936
subst 9236 9230 9190 9237 9234
subst 9203 9230 9228 9235 9238
subst 9203 9228 9205 9229 9239
subst 9203 9205 8809 9227 9240
refl 9191
law 9242
subst 9202 9190 8809 9241 9243
subst 9194 9195 8823 9200 9244
+ 9176 1
* 112 9246
+ 9192 238
= 9247 9248
spec 7703 9172 7704
spec 9249 5 9250
subst 9189 9191 8823 9245 9251
refl 9186
law 9253
subst 9188 9181 8823 9252 9254
+ 1 9183
= 9184 9256
refl 9182
law 9258
subst 9257 70 3268 8931 9259
subst 9185 9186 8829 9255 9260
spec 7703 1 7704
spec 6876 9173 9262
subst 9180 9182 8829 9261 9263
subst 9180 8829 8811 8845 9264
= 8804 238
= 8803 1
+ 9173 1
+ 9177 5
= 9269 1
+ 9172 13
+ 9176 8
+ 5 9246
= 9272 9273
* 17 7504
+ 9275 8
+ 9275 1
+ 5 9277
= 9276 9278
all 9279
spec 34 9172 1084
spec 9280 1 9281
spec 9274 5 9282
+ 9172 8
+ 9176 18
= 9285 9246
refl 9284
law 9287
subst 9286 8 13 7065 9288
+ 9177 1
+ 9176 25
= 9290 9291
+ 9275 5
+ 9293 1
= 9294 9276
all 9295
spec 23 9172 1084
spec 9296 5 9297
spec 9292 1 9298
subst 9270 9284 9271 9289 9299
subst 9270 9271 9174 9283 9300
= 8803 13
= 8802 1
* 5 8818
* 17 3082
= 9305 1
+ 5 9172
spec 6180 9172 6181
* 5 3268
+ 6860 9309
* 17 3081
+ 6863 9311
= 9312 1
+ 5 9309
+ 17 9311
= 9315 25
= 9311 1
* 64 17
spec 7806 17 7807
* 59 17
* 69 112
= 9321 844
refl 9320
law 9323
subst 9322 59 64 8899 9324
= 1 9321
spec 84 17 8909
subst 9326 9320 9309 9327 9324
subst 9317 9320 9318 9325 9328
subst 9317 9318 9172 9319 9329
refl 9314
law 9331
subst 9316 9309 9172 9330 9332
+ 1 9311
= 9312 9334
refl 9310
law 9336
subst 9335 6860 5 6886 9337
subst 9313 9314 9307 9333 9338
spec 6893 3268 6894
subst 9306 9310 9307 9339 9340
subst 9306 9307 9173 9308 9341
= 8802 70
refl 403
law 9344
subst 9343 402 8818 9047 9345
subst 9303 9304 9173 9342 9346
refl 404
law 9348
subst 9302 403 9173 9347 9349
subst 9267 9268 9174 9301 9350
refl 405
law 9352
subst 9266 404 9174 9351 9353
subst 9171 9175 8811 9265 9354
refl 406
law 9356
subst 9170 405 8811 9355 9357
subst 8806 9152 9089 9169 9358
subst 8806 9089 8812 9151 9359
subst 8806 8812 408 9088 9360
gen 9361
gen 9362
gen 9363
mp 412 8801 9364
intro 9365
* 4530 5
* 8751 1
s 9368
= 9367 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
= 58 364
imp 9377 89
all 9378
spec 4842 193 1084
spec 220 1 1084
mp 220 9380 9381
= 113 127
imp 9383 89
all 9384
imp 9385 89
imp 635 186
imp 4679 9387
spec 8449 17 8450
spec 9388 112 9389
+ 193 5
= 9391 17
spec 421 5 1084
+ 6 17
= 9394 1
+ 51 13
+ 168 5
= 1 9397
= 9397 1
+ 51 17
+ 9400 5
= 9401 1
+ 51 18
= 9403 216
refl 8311
law 9405
subst 9404 8 13 7065 9406
+ 9400 1
+ 51 25
= 9408 9409
spec 8854 5 8855
spec 9410 1 9411
subst 9402 8311 9396 9407 9412
= 9397 13
= 168 1
+ 5 51
spec 6180 51 6181
+ 17 51
= 1 9418
= 9418 1
+ 5 0
s 9421
+ 17 0
s 9423
= 9424 193
add0 5
law 9426
refl 9422
law 9428
subst 9425 9421 5 9427 9429
addS 5 0
law 9431
subst 9420 9422 6 9430 9432
refl 9416
law 9434
subst 9419 9416 6 9433 9435
subst 9415 9416 3259 9417 9436
refl 7
law 9438
subst 9414 6 3259 9437 9439
subst 9399 8852 9396 9413 9440
subst 9398 7 9396 9441 9439
+ 216 5
spec 8854 1 8855
spec 8853 5 9444
= 9394 42
= 6 1
spec 15 1 1084
spec 14 51 9448
= 1 9416
= 9416 1
+ 1 0
s 9452
= 9422 193
add0 1
law 9455
refl 9453
law 9457
subst 9454 9452 1 9456 9458
addS 1 0
law 9460
subst 9451 9453 193 9459 9461
refl 3092
law 9463
subst 9450 3092 193 9462 9464
subst 9447 3092 216 9449 9465
refl 9391
law 9467
subst 9446 193 216 9466 9468
subst 9395 9443 9396 9445 9469
subst 9395 9396 7 9442 9470
subst 9395 7 17 1084 9471
mp 9392 9393 9472
intro 9473
mp 423 9390 9474
mp 9386 9475 1084
mp 6202 9382 9476
* 5004 5
s 8722
= 9478 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
* 4530 1
* 4529 4529
* 4529 9488
s 9489
= 9487 9490
imp 9491 89
all 9492
= 216 4529
imp 9494 89
all 9495
imp 9496 89
spec 346 380 1084
= 216 568
imp 9499 89
all 9500
imp 9501 89
imp 229 9502
imp 6371 9503
spec 236 168 1084
spec 9504 364 9505
mp 6367 9506 6402
mp 2768 9507 1084
mp 9497 9498 9508
* 563 690
s 9510
* 9511 5
s 8705
= 9512 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
* 561 5003
* 3004 9521
+ 9522 5
* 5004 9523
= 9524 9479
imp 9525 89
all 9526
imp 9527 89
* 283 4529
* 1767 9529
+ 9530 1
spec 9518 9531 1084
* 4530 9531
* 8751 9530
s 9534
= 9533 9535
spec 9526 9530 1084
= 9524 1
* 4530 9530
+ 9539 9487
* 5004 9522
+ 9541 9478
= 9542 1
+ 9539 9490
* 5003 5003
* 5003 9545
s 9546
+ 9541 9547
= 9548 1
* 513 9530
s 9550
+ 9539 9551
* 4893 9522
s 9553
+ 9541 9554
= 9555 1
+ 4530 513
* 9557 9530
s 9558
+ 5004 4893
* 9560 9522
s 9561
* 1 9522
s 9563
= 9562 9564
= 1 8721
= 8721 1
+ 283 168
* 9568 512
s 9569
+ 561 283
* 9571 519
s 9572
= 9573 1
+ 4529 513
s 9575
= 1 9560
+ 5004 1
+ 5003 1
s 9579
= 9578 9580
spec 11 4529 1084
spec 9581 513 9582
refl 9557
law 9584
subst 9577 9557 9576 9583 9585
= 9573 193
* 9571 1
+ 571 288
= 9588 9589
+ 563 5
* 9591 1
+ 5644 59
= 9592 9593
all 9594
spec 80 283 1084
spec 9595 168 9596
spec 9590 512 9597
refl 9570
law 9599
subst 9587 9569 9575 9598 9600
subst 9574 9576 9557 9586 9601
s 2091
= 8721 9603
+ 283 17
s 9605
= 1 9571
addS 283 17
law 9608
refl 9568
law 9610
subst 9607 9568 9606 9609 9611
= 563 193
+ 561 112
= 1 9614
refl 9605
law 9616
subst 9615 9605 127 1084 9617
refl 561
law 9619
subst 9613 127 9605 9618 9620
subst 7031 9606 9568 9612 9621
refl 8751
law 9623
subst 9604 561 9568 9622 9624
subst 9567 9570 9557 9602 9625
subst 9566 8751 9557 9626 9624
refl 9559
law 9628
subst 9565 9557 8751 9627 9629
+ 9539 9550
s 9631
+ 9541 9553
s 9633
= 9634 193
= 1 9561
* 9560 1
* 5004 1
* 4893 1
+ 9638 9639
= 9637 9640
+ 9511 5
* 9642 1
* 9511 1
+ 9644 59
= 9643 9645
all 9646
spec 80 4530 1084
spec 9647 513 9648
spec 9641 9530 9649
refl 9558
law 9651
subst 9636 9558 9631 9650 9652
refl 9632
law 9654
subst 9635 9631 9558 9653 9655
addS 9539 9550
law 9657
subst 9556 9632 9559 9656 9658
subst 9556 9559 9535 9630 9659
+ 9541 193
= 9548 9661
= 1 9553
= 9553 1
* 168 1767
* 512 9529
* 9665 9666
* 519 9521
* 1 9668
= 9669 9546
* 283 3004
= 1 9671
= 9671 1
* 168 5
* 283 9674
* 283 17
* 561 9676
= 9677 571
refl 9675
law 9679
subst 9678 9674 512 1084 9680
+ 9176 3081
+ 7502 9682
+ 5 9683
= 1 9677
= 9677 1
+ 5 7502
* 3234 9687
* 3236 7485
= 9689 1
+ 9687 9682
+ 7485 1
+ 17 8871
= 9692 9693
spec 6767 7502 6768
spec 9694 9682 9695
* 51 9687
* 112 9687
+ 9697 9698
* 51 7485
* 127 7485
+ 9700 9701
= 9702 1
+ 9687 9698
+ 7485 9701
= 9705 9692
= 9701 1
+ 3081 9176
spec 3089 9176 3090
* 112 7502
+ 148 9710
* 127 7480
+ 146 9712
= 9713 1
+ 3081 9710
+ 3086 9712
= 9716 3087
= 9712 1
* 5 348
* 17 7474
= 9720 70
refl 9719
law 9722
subst 9721 348 7480 7876 9723
* 3081 17
* 3086 1
* 17 3094
= 9726 9727
spec 8907 112 8908
spec 9728 17 9729
* 148 17
* 146 112
= 9732 844
refl 9731
law 9734
subst 9733 148 3081 3097 9735
= 1 9732
* 146 1
* 127 70
= 9738 9739
spec 8186 5 8187
spec 9740 17 9741
subst 9737 9731 9710 9742 9735
subst 9718 9731 9725 9736 9743
subst 9718 9725 9719 9730 9744
subst 9718 9719 9176 9724 9745
refl 9715
law 9747
subst 9717 9710 9176 9746 9748
+ 1 9712
= 9713 9750
refl 9711
law 9752
subst 9751 148 3081 3097 9753
subst 9714 9715 9708 9749 9754
* 127 25
+ 146 3094
= 9756 9757
* 364 8
+ 3321 2704
= 9759 9760
all 9761
spec 74 112 1084
spec 9762 5 9763
spec 9758 7502 9764
subst 9707 9711 9708 9755 9765
subst 9707 9708 9682 9709 9766
refl 9704
law 9768
subst 9706 9698 9682 9767 9769
+ 1 9701
= 9702 9771
= 9700 1
* 51 7502
+ 723 9774
+ 3240 8256
= 9776 1
+ 5 9774
+ 17 8256
= 9779 25
spec 56 7502 1084
refl 9778
law 9782
subst 9780 9774 7502 9781 9783
+ 1 8256
= 9776 9785
refl 9775
law 9787
subst 9786 723 5 3251 9788
subst 9777 9778 9687 9784 9789
spec 8276 7502 8282
subst 9773 9775 9687 9790 9791
refl 9699
law 9793
subst 9772 9697 9687 9792 9794
subst 9703 9704 9691 9770 9795
spec 3258 9687 3265
subst 9690 9699 9691 9796 9797
subst 9690 9691 9684 9696 9798
* 3234 9674
* 3236 9676
= 9801 3256
= 9676 1
* 9400 5
* 3234 17
= 9805 1
+ 723 69
+ 3240 348
= 9808 1
+ 5 69
+ 17 348
= 9811 25
refl 9810
law 9813
subst 9812 69 7502 9077 9814
= 9808 9201
refl 9807
law 9817
subst 9816 723 5 3251 9818
subst 9809 9810 9687 9815 9819
= 8356 8359
spec 3263 17 3264
spec 9821 5 9822
subst 9806 9807 9687 9820 9823
= 9676 3268
= 283 1
spec 4471 51 4472
= 1 3270
= 3270 1
= 3279 193
add0 17
law 9831
refl 9424
law 9833
subst 9830 9423 17 9832 9834
addS 17 0
law 9836
subst 9829 9424 168 9835 9837
refl 9418
law 9839
subst 9828 9418 168 9838 9840
subst 9826 9418 9400 9827 9841
refl 9674
law 9843
subst 9825 168 9400 9842 9844
subst 9803 9804 9687 9824 9845
refl 9800
law 9847
subst 9802 9674 9687 9846 9848
* 1 9676
= 9677 9850
subst 9851 283 3234 3294 9680
subst 9686 9800 9688 9849 9852
subst 9686 9688 9684 9799 9853
subst 9685 9675 9684 9854 9680
* 9400 3231
+ 17 3086
* 3234 9857
= 9858 1
+ 7502 9176
+ 3231 9860
+ 7480 9275
+ 9857 9862
= 9863 1
+ 3081 9860
+ 5 9865
+ 3086 9862
+ 17 9867
= 9868 25
= 9867 1
+ 7502 9708
+ 3086 9275
+ 7480 9872
= 9873 8871
refl 9871
law 9875
subst 9874 9708 9682 9709 9876
+ 3086 8871
+ 7480 3087
= 9878 9879
+ 7617 8
+ 7617 1
+ 5 9882
= 9881 9883
all 9884
spec 34 3081 1084
spec 9885 7502 9886
spec 9880 9176 9887
subst 9870 9871 9683 9877 9888
refl 9866
law 9890
subst 9869 9865 9683 9889 9891
+ 9857 1
+ 17 3087
= 9893 9894
spec 6767 3081 6768
spec 9895 9860 9896
subst 9864 9866 9684 9892 9897
* 51 3231
* 17 3231
+ 9899 9900
* 51 9857
* 112 9857
+ 9902 9903
= 9904 1
+ 3231 9900
+ 9857 9903
= 9907 9893
= 9903 1
+ 69 9311
* 112 3086
+ 348 9911
= 9912 1
+ 7502 9311
+ 7480 9911
= 9915 8871
= 9911 1
* 7502 112
spec 8945 112 8946
* 348 127
= 9920 2918
refl 9321
law 9922
subst 9921 69 7502 9077 9923
= 1 9920
spec 9219 112 9220
subst 9925 9321 9311 9926 9923
subst 9917 9321 9918 9924 9927
subst 9917 9918 9176 9919 9928
refl 9914
law 9930
subst 9916 9311 9176 9929 9931
+ 1 9911
= 9912 9933
refl 9910
law 9935
subst 9934 69 7502 9077 9936
subst 9913 9914 9860 9932 9937
* 112 25
+ 348 238
= 9939 9940
spec 7703 5 7704
spec 9941 3081 9942
subst 9909 9910 9860 9938 9943
refl 9906
law 9945
subst 9908 9900 9860 9944 9946
+ 1 9903
= 9904 9948
= 9902 1
+ 723 8982
* 51 3086
+ 3240 9952
= 9953 1
+ 5 8982
+ 17 9952
= 9956 25
spec 56 3081 1084
refl 9955
law 9959
subst 9957 8982 3081 9958 9960
+ 1 9952
= 9953 9962
refl 9951
law 9964
subst 9963 723 5 3251 9965
subst 9954 9955 3231 9961 9966
spec 8276 3081 8282
subst 9950 9951 3231 9967 9968
refl 9901
law 9970
subst 9949 9899 3231 9969 9971
subst 9905 9906 9861 9947 9972
spec 9821 3231 9822
subst 9859 9901 9861 9973 9974
subst 9859 9861 9684 9898 9975
* 9400 1767
* 3234 3004
= 9978 8356
refl 9977
law 9980
subst 9979 1767 3231 3298 9981
* 1 3004
= 9671 9983
refl 9665
law 9985
subst 9984 168 9400 9842 9986
subst 9673 9977 9856 9982 9987
subst 9673 9856 9684 9976 9988
subst 9673 9684 9675 9855 9989
subst 9673 9675 4529 9681 9990
subst 9672 9665 4529 9991 9986
* 5003 1
= 9993 9546
= 1 9668
= 9668 1
* 512 283
* 9997 4529
* 519 561
* 9999 5003
* 1 5003
= 10000 10001
spec 2655 283 2656
refl 9998
law 10004
subst 10002 9997 4529 10003 10005
= 1 10000
* 9999 1
* 519 571
= 10008 10009
* 2718 1
* 690 59
= 10011 10012
all 10013
spec 86 512 1084
spec 10014 283 10015
spec 10010 4529 10016
subst 10007 9998 9666 10017 10005
subst 9996 9998 9488 10006 10018
refl 9666
law 10020
subst 9995 9666 9488 10019 10021
refl 9489
law 10023
subst 9994 9488 9666 10022 10024
subst 9670 4529 9665 9992 10025
* 3004 1
* 4893 10027
* 9671 2654
= 10028 10029
* 6484 59
* 690 1
* 568 10032
= 10031 10033
all 10034
* 3704 59
* 817 70
= 10036 10037
all 10038
all 10039
spec 354 168 1084
spec 10040 512 10041
spec 10035 1767 10042
spec 10030 9529 10043
subst 9664 9667 9489 10026 10044
refl 9550
law 10046
subst 9663 9550 9489 10045 10047
refl 9544
law 10049
subst 9662 9489 9550 10048 10050
subst 9549 9552 9535 9660 10051
+ 9541 1
= 9542 10053
refl 9540
law 10055
subst 10054 9487 9490 1084 10056
subst 9543 9544 9535 10052 10057
+ 9522 1
* 5004 10059
+ 9541 9638
= 10060 10061
* 9511 8
+ 9512 9644
= 10063 10064
all 10065
spec 74 4530 1084
spec 10066 9530 10067
spec 10062 1 10068
subst 9538 9540 9535 10058 10069
mp 9536 9537 10070
intro 10071
mp 9528 9532 10072
intro 10073
mp 9520 1084 10074
intro 10075
gen 10076
mp 9493 9509 10077
intro 10078
dne 10079
mp 9486 1084 10080
intro 10081
gen 10082
mp 9379 9477 10083
intro 10084
dne 10085
mp 9376 1084 10086
intro 10087
gen 10088
mp 378 1084 10089
intro 10090
dne 10091
intro 10092
intro 10093
intro 10094
intro 10095
gen 10096
gen 10097
gen 10098
gen 10099
mp 401 9366 10100
intro 10101
* 7474 69
= 10103 1
* 112 83
* 112 69
* 127 10106
= 10107 1
* 112 7805
* 146 148
= 1 10110
spec 9740 70 9741
refl 350
law 10113
subst 10111 350 10109 10112 10114
= 10107 3094
= 10106 1
* 17 148
= 1 10118
= 10118 1
= 10118 70
refl 7805
law 10122
subst 10121 70 3268 8931 10123
subst 10120 9309 9172 9330 10124
subst 10119 7805 9172 10125 10123
* 17 64
= 9710 1
* 1 69
= 9719 59
refl 10129
law 10131
subst 10130 69 7502 9077 10132
* 3268 5
spec 8923 5 8924
* 70 5
= 9731 3268
refl 10136
law 10138
subst 10137 70 3268 8931 10139
= 1 9731
spec 8906 5 8936
subst 10141 10136 10127 10142 10139
subst 10128 10136 10134 10140 10143
subst 10128 10134 10129 10135 10144
subst 10128 10129 9172 10133 10145
= 10106 238
refl 83
law 10148
subst 10147 59 64 8899 10149
subst 10117 10127 9172 10146 10150
subst 10117 9172 7805 10126 10151
refl 10105
law 10153
subst 10116 83 7805 10152 10154
subst 10108 10109 350 10115 10155
spec 8185 59 8188
subst 10104 10105 350 10156 10157
gen 10158
gen 10159
gen 10160
gen 10161
mp 355 10102 10162
intro 10163
spec 337 1 1084
mp 229 10165 1084
* 168 1
* 17 8807
s 10168
= 10167 10169
imp 10170 89
all 10171
imp 10172 89
s 59
* 6 10174
= 10175 341
spec 10171 10174 1084
s 64
* 193 10178
* 1 1
* 1 10180
s 10181
= 10179 10182
subst 1832 5 193 1084 1834
s 6
* 6 5
s 10186
* 10185 10187
= 10188 1
+ 10180 10181
+ 10180 10190
+ 10180 10191
+ 1 10192
+ 1 10193
+ 1 10194
+ 51 10195
+ 51 10196
* 193 193
* 193 10198
s 10199
* 6 6
* 6 10201
s 10202
= 1 10203
= 10203 1
+ 10196 51
+ 339 340
+ 339 10207
+ 339 10208
+ 5 10209
+ 5 10210
+ 5 10211
+ 51 10212
+ 10213 51
= 10214 1
+ 10195 51
+ 51 10216
+ 10212 51
+ 51 10218
= 10219 216
= 10218 1
+ 51 10194
+ 1 10222
spec 8312 10194 8314
+ 10194 51
+ 1 10225
+ 10211 51
+ 5 10227
= 10228 8
= 10227 1
+ 51 10193
+ 1 10231
spec 8312 10193 8314
+ 10193 51
+ 1 10234
+ 10210 51
+ 5 10236
= 10237 8
= 10236 1
+ 51 10192
+ 1 10240
spec 8312 10192 8314
+ 10192 51
+ 1 10243
+ 10209 51
+ 5 10245
= 10246 8
= 10245 1
+ 51 10191
+ 10180 10249
+ 339 216
+ 339 1
+ 51 10252
= 10251 10253
+ 8807 8
+ 8807 1
+ 5 10256
= 10255 10257
all 10258
spec 34 10180 1084
spec 10259 51 10260
spec 10254 10191 10261
+ 10191 51
+ 10180 10263
+ 10208 51
+ 339 10265
= 10266 10252
= 10265 1
+ 51 10190
+ 10180 10269
spec 10254 10190 10261
+ 10190 51
+ 10180 10272
+ 10207 51
+ 339 10274
= 10275 10252
= 10274 1
+ 51 10181
+ 10180 10278
spec 10254 10181 10261
+ 10181 51
+ 10180 10281
+ 340 51
+ 339 10283
= 10284 10252
+ 340 1
+ 1 340
= 10286 10287
spec 15 10181 1084
spec 10288 51 10289
refl 10282
law 10291
subst 10285 10281 10278 10290 10292
+ 10207 1
+ 339 10286
= 10294 10295
+ 8807 5
+ 10297 1
= 10298 10255
all 10299
spec 23 10180 1084
spec 10300 10181 10301
spec 10296 51 10302
subst 10277 10282 10279 10293 10303
subst 10277 10279 10269 10280 10304
refl 10273
law 10306
subst 10276 10272 10269 10305 10307
+ 10208 1
+ 339 10294
= 10309 10310
spec 10300 10190 10301
spec 10311 51 10312
subst 10268 10273 10270 10308 10313
subst 10268 10270 10249 10271 10314
refl 10264
law 10316
subst 10267 10263 10249 10315 10317
+ 10209 1
+ 339 10309
= 10319 10320
spec 10300 10191 10301
spec 10321 51 10322
subst 10248 10264 10250 10318 10323
subst 10248 10250 10240 10262 10324
refl 10244
law 10326
subst 10247 10243 10240 10325 10327
+ 10210 1
+ 5 10319
= 10329 10330
spec 22 10192 6809
spec 10331 51 10332
subst 10239 10244 10241 10328 10333
subst 10239 10241 10231 10242 10334
refl 10235
law 10336
subst 10238 10234 10231 10335 10337
+ 10211 1
+ 5 10329
= 10339 10340
spec 22 10193 6809
spec 10341 51 10342
subst 10230 10235 10232 10338 10343
subst 10230 10232 10222 10233 10344
refl 10226
law 10346
subst 10229 10225 10222 10345 10347
+ 10212 1
+ 5 10339
= 10349 10350
spec 22 10194 6809
spec 10351 51 10352
subst 10221 10226 10223 10348 10353
subst 10221 10223 10196 10224 10354
refl 10217
law 10356
subst 10220 10216 10196 10355 10357
+ 10213 1
+ 51 10349
= 10359 10360
spec 8854 10195 8855
spec 10361 51 10362
subst 10215 10217 10197 10358 10363
s 10196
= 1 10214
+ 10196 0
s 10367
+ 10213 0
s 10369
= 10370 193
add0 10196
law 10372
refl 10368
law 10374
subst 10371 10367 10196 10373 10375
addS 10196 0
law 10377
subst 10215 10368 10365 10376 10378
refl 10206
law 10380
subst 10366 10206 10365 10379 10381
= 10203 193
= 10202 1
+ 1 10180
+ 1 10385
+ 51 10386
* 216 10387
+ 5 339
+ 5 10389
+ 51 10390
* 3259 10391
= 10392 1
+ 1 10191
+ 10387 10394
+ 5 10208
+ 10391 10396
= 10397 1
+ 10386 10394
+ 51 10399
+ 10390 10396
+ 51 10401
= 10402 216
= 10401 1
+ 10385 10394
+ 1 10405
+ 10389 10396
+ 5 10407
= 10408 8
= 10407 1
+ 10180 10394
+ 1 10411
+ 339 10396
+ 5 10413
= 10414 8
+ 339 8
+ 5 10252
= 10416 10417
spec 10259 1 10260
spec 10418 10191 10419
refl 10412
law 10421
subst 10415 10411 10193 10420 10422
+ 10389 1
= 10424 10417
spec 22 10180 6809
spec 10425 10394 10426
subst 10410 10412 10194 10423 10427
refl 10406
law 10429
subst 10409 10405 10194 10428 10430
+ 10390 1
+ 5 10424
= 10432 10433
spec 22 10385 6809
spec 10434 10394 10435
subst 10404 10406 10195 10431 10436
refl 10400
law 10438
subst 10403 10399 10195 10437 10439
+ 10391 1
+ 51 10432
= 10441 10442
spec 8854 10386 8855
spec 10443 10394 10444
subst 10398 10400 10196 10440 10445
* 51 10387
* 1 10387
+ 10447 10448
* 51 10391
* 5 10391
+ 10450 10451
= 10452 1
+ 10387 10448
+ 10391 10451
= 10455 10441
= 10451 1
* 1 10386
+ 52 10458
* 5 10390
+ 6860 10460
= 10461 1
+ 1 10458
+ 5 10460
= 10464 8
= 10460 1
* 1 10385
+ 10180 10467
* 5 10389
+ 339 10469
= 10470 10252
* 5 8
+ 339 59
= 10472 10473
spec 73 1 6914
spec 10474 10180 10475
refl 10468
law 10477
subst 10471 10467 10190 10476 10478
spec 10474 10385 10475
subst 10466 10468 10191 10479 10480
refl 10463
law 10482
subst 10465 10458 10191 10481 10483
+ 1 10460
= 10461 10485
refl 10459
law 10487
subst 10486 52 1 6922 10488
subst 10462 10463 10394 10484 10489
spec 6929 10386 6930
subst 10457 10459 10394 10490 10491
refl 10454
law 10493
subst 10456 10448 10394 10492 10494
+ 1 10451
= 10452 10496
= 10450 1
* 51 10386
+ 8979 10499
* 51 10390
+ 8979 10501
= 10502 1
+ 51 10499
+ 51 10501
= 10505 216
= 10501 1
* 51 10385
+ 55 10508
* 51 10389
+ 723 10510
= 10511 1
+ 1 10508
+ 5 10510
= 10514 8
= 10510 1
* 51 10180
+ 55 10517
* 51 339
+ 723 10519
= 10520 1
+ 1 10517
+ 5 10519
= 10523 8
spec 56 10180 1084
refl 10522
law 10526
subst 10524 10517 10180 10525 10527
+ 1 10519
= 10520 10529
refl 10518
law 10531
subst 10530 55 1 7409 10532
subst 10521 10522 10385 10528 10533
spec 8280 1 8281
spec 8279 10180 10535
subst 10516 10518 10385 10534 10536
refl 10513
law 10538
subst 10515 10508 10385 10537 10539
+ 1 10510
= 10511 10541
refl 10509
law 10543
subst 10542 55 1 7409 10544
subst 10512 10513 10386 10540 10545
spec 8279 10385 10535
subst 10507 10509 10386 10546 10547
refl 10504
law 10549
subst 10506 10499 10386 10548 10550
+ 1 10501
= 10502 10552
refl 10500
law 10554
subst 10553 8979 51 8994 10555
subst 10503 10504 10387 10551 10556
spec 9001 10386 9002
subst 10498 10500 10387 10557 10558
refl 10449
law 10560
subst 10497 10447 10387 10559 10561
subst 10453 10454 10395 10495 10562
spec 3263 1 3264
spec 3262 10387 10564
subst 10393 10449 10395 10563 10565
subst 10393 10395 10196 10446 10566
* 216 10198
* 3259 10201
= 10569 3260
= 10201 1
* 216 216
* 3259 3259
= 10573 1
+ 216 10385
spec 8853 10385 9444
* 1 216
+ 8999 10577
* 51 3259
* 5 3259
+ 10579 10580
= 10581 1
+ 216 10577
+ 3259 10580
= 10584 8852
= 10580 1
+ 52 10180
+ 6860 339
+ 1 339
= 10588 10589
refl 10587
law 10591
subst 10590 52 1 6922 10592
spec 6929 1 6930
subst 10586 10587 10385 10593 10594
refl 10583
law 10596
subst 10585 10577 10385 10595 10597
+ 1 10580
= 10581 10599
= 10579 1
+ 8979 723
= 10602 1
+ 51 55
+ 51 723
= 10605 216
refl 10604
law 10607
subst 10606 55 1 7409 10608
+ 1 723
= 10602 10610
refl 9000
law 10612
subst 10611 8979 51 8994 10613
subst 10603 10604 216 10609 10614
spec 9001 1 9002
subst 10601 9000 216 10615 10616
refl 10578
law 10618
subst 10600 8999 216 10617 10619
subst 10582 10583 10575 10598 10620
spec 3262 216 10564
subst 10574 10578 10575 10621 10622
subst 10574 10575 10387 10576 10623
* 216 193
* 3259 6
= 10626 3260
refl 10625
law 10628
subst 10627 193 216 9466 10629
* 1 6
= 10201 10631
refl 10198
law 10633
subst 10632 193 216 9466 10634
subst 10571 10625 10572 10630 10635
subst 10571 10572 10387 10624 10636
refl 10568
law 10638
subst 10570 10198 10387 10637 10639
* 1 10201
= 10202 10641
refl 10199
law 10643
subst 10642 193 216 9466 10644
subst 10384 10568 10388 10640 10645
subst 10384 10388 10196 10567 10646
refl 10200
law 10648
subst 10383 10199 10196 10647 10649
subst 10205 10365 10206 10382 10650
subst 10205 10206 10197 10364 10651
subst 10204 10200 10197 10652 10649
+ 51 216
+ 51 10385
* 10654 10655
+ 51 3259
+ 51 10389
* 10657 10658
= 10659 1
+ 1 10394
+ 51 10661
+ 10655 10662
+ 5 10396
+ 51 10664
+ 10658 10665
= 10666 1
+ 10385 10662
+ 51 10668
+ 10389 10665
+ 51 10670
= 10671 216
= 10670 1
+ 10180 10662
+ 1 10674
+ 339 10665
+ 5 10676
= 10677 8
= 10676 1
+ 10180 10661
+ 51 10680
+ 339 10664
+ 51 10682
= 10683 216
= 10682 1
spec 10418 10394 10419
subst 10685 10412 10194 10423 10686
refl 10681
law 10688
subst 10684 10680 10194 10687 10689
spec 10254 10661 10261
subst 10679 10681 10222 10690 10691
refl 10675
law 10693
subst 10678 10674 10222 10692 10694
spec 10425 10662 10426
subst 10673 10675 10223 10695 10696
subst 10673 10223 10196 10224 10697
refl 10669
law 10699
subst 10672 10668 10196 10698 10700
+ 10658 1
+ 51 10424
= 10702 10703
spec 8854 10385 8855
spec 10704 10662 10705
subst 10667 10669 10197 10701 10706
* 51 10655
* 216 10655
+ 10708 10709
* 51 10658
* 3259 10658
+ 10711 10712
= 10713 1
+ 10655 10709
+ 10658 10712
= 10716 10702
= 10712 1
+ 1 10190
+ 10655 10719
+ 5 10207
+ 10658 10721
= 10722 1
+ 10385 10719
+ 51 10724
+ 10389 10721
+ 51 10726
= 10727 216
= 10726 1
+ 10180 10719
+ 1 10730
+ 339 10721
+ 5 10732
= 10733 8
spec 10418 10190 10419
refl 10731
law 10736
subst 10734 10730 10394 10735 10737
spec 10425 10719 10426
subst 10729 10731 10661 10738 10739
refl 10725
law 10741
subst 10728 10724 10661 10740 10742
spec 10704 10719 10705
subst 10723 10725 10662 10743 10744
* 1 10655
+ 10708 10746
* 5 10658
+ 10711 10748
= 10749 1
+ 10655 10746
+ 10658 10748
= 10752 10702
= 10748 1
+ 52 10467
+ 6860 10469
= 10756 1
+ 1 10467
+ 5 10469
= 10759 8
refl 10758
law 10761
subst 10760 10467 10190 10476 10762
+ 1 10469
= 10756 10764
refl 10755
law 10766
subst 10765 52 1 6922 10767
subst 10757 10758 10719 10763 10768
spec 6929 10385 6930
subst 10754 10755 10719 10769 10770
refl 10751
law 10772
subst 10753 10746 10719 10771 10773
+ 1 10748
= 10749 10775
= 10711 1
+ 8979 10508
+ 8979 10510
= 10779 1
+ 51 10508
+ 51 10510
= 10782 216
refl 10781
law 10784
subst 10783 10508 10385 10537 10785
= 10779 10541
refl 10778
law 10788
subst 10787 8979 51 8994 10789
subst 10780 10781 10655 10786 10790
spec 9001 10385 9002
subst 10777 10778 10655 10791 10792
refl 10747
law 10794
subst 10776 10708 10655 10793 10795
subst 10750 10751 10720 10774 10796
spec 3262 10655 10564
subst 10718 10747 10720 10797 10798
subst 10718 10720 10662 10745 10799
refl 10715
law 10801
subst 10717 10709 10662 10800 10802
+ 1 10712
= 10713 10804
refl 10710
law 10806
subst 10805 10708 10655 10793 10807
subst 10714 10715 10663 10803 10808
* 10657 1
+ 55 3260
= 10810 10811
spec 3263 216 3264
spec 10812 10655 10813
subst 10660 10710 10663 10809 10814
subst 10660 10663 10197 10707 10815
* 193 1
s 10817
* 10654 10818
* 10657 10187
= 10820 10810
= 10187 1
+ 10385 51
+ 10389 51
= 10824 1
+ 51 10180
+ 1 10826
spec 8312 10180 8314
+ 10180 51
+ 1 10829
+ 339 51
+ 5 10831
= 10832 8
= 10252 10589
spec 15 10180 1084
spec 10834 51 10835
refl 10830
law 10837
subst 10833 10829 10826 10836 10838
spec 10425 51 10426
subst 10825 10830 10827 10839 10840
subst 10825 10827 10655 10828 10841
s 10385
= 1 10824
+ 10385 0
s 10845
+ 10389 0
s 10847
= 10848 193
add0 10385
law 10850
refl 10846
law 10852
subst 10849 10845 10385 10851 10853
addS 10385 0
law 10855
subst 10825 10846 10843 10854 10856
refl 10823
law 10858
subst 10844 10823 10843 10857 10859
= 10187 193
= 10186 1
* 216 1
* 3259 5
= 10864 1
+ 55 10180
+ 723 339
= 10867 10589
refl 10866
law 10869
subst 10868 55 1 7409 10870
spec 3262 1 10564
subst 10865 10866 10385 10871 10872
= 10186 64
refl 10817
law 10875
subst 10874 193 216 9466 10876
subst 10862 10863 10385 10873 10877
refl 10818
law 10879
subst 10861 10817 10385 10878 10880
subst 10822 10843 10823 10860 10881
subst 10822 10823 10655 10842 10882
refl 10819
law 10884
subst 10821 10818 10655 10883 10885
* 1 10187
= 10188 10887
s 193
= 10185 1
+ 216 51
+ 3259 51
= 10892 1
+ 51 3092
+ 51 9416
= 10895 216
refl 10894
law 10897
subst 10896 3092 216 9449 10898
spec 8853 51 9444
subst 10893 10894 10654 10899 10900
s 216
= 1 10892
+ 216 0
s 10904
+ 3259 0
s 10906
= 10907 193
add0 216
law 10909
refl 10905
law 10911
subst 10908 10904 216 10910 10912
addS 216 0
law 10914
subst 10893 10905 10902 10913 10915
refl 10891
law 10917
subst 10903 10891 10902 10916 10918
= 10185 193
refl 10889
law 10921
subst 10920 193 216 9466 10922
subst 10890 10902 10891 10919 10923
subst 10890 10891 10654 10901 10924
* 10889 10818
refl 10926
law 10927
subst 10888 10889 10654 10925 10928
subst 10189 10819 10656 10886 10929
subst 10189 10656 10197 10816 10930
subst 10189 10197 10200 10653 10931
subst 10183 193 5 10184 10932
mp 10176 10177 10933
intro 10934
mp 10173 1084 10935
intro 10936
gen 10937
mp 196 10166 10938
intro 10939
dne 10940
intro 10941
gen 10942
mp 347 10164 10943
intro 10944
spec 198 1 1084
imp 229 1527
spec 189 0 1084
spec 10947 1 10948
mp 229 10949 1084
subst 1513 1 0 1084 2911
mp 1526 10950 10951
intro 10952
mp 192 10946 10953
intro 10954
gen 10955
mp 338 10945 10956
intro 10957
imp 316 89
all 10959
= 5436 17
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 616 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
* 193 5
spec 300 10971 1084
spec 10970 17 10972
imp 624 89
all 10974
imp 10975 89
spec 10974 1 1084
imp 5443 624
* 381 1
+ 10979 5
= 10980 512
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 4326 10985
imp 10986 89
imp 10987 4728
all 10988
= 309 519
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 307 10994
imp 10995 89
= 519 318
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 307 11001
imp 11002 89
imp 10996 11003
all 11004
all 11005
spec 329 112 1084
spec 11006 17 11007
spec 10989 5 11008
spec 10978 1 11009
mp 316 11010 1084
mp 325 10977 11011
intro 11012
mp 10976 1084 11013
intro 11014
gen 11015
mp 10960 10973 11016
intro 11017
dne 11018
gen 11019
gen 11020
gen 11021
mp 336 10958 11022
intro 11023
mp 315 1084 5582
intro 11025
dne 11026
mp 307 1084 11027
mp 313 1084 1084
intro 11029
intro 11030
mp 315 1084 11031
intro 11032
dne 11033
spec 464 1 1084
= 1 5595
subst 11036 309 127 1084 5606
subst 1481 309 318 5607 11037
mp 319 11035 11038
intro 11039
mp 466 1084 11040
intro 11041
gen 11042
mp 312 11034 11043
intro 11044
dne 11045
mp 322 11028 11046
intro 11047
intro 11048
gen 11049
gen 11050
gen 11051
gen 11052
mp 330 11024 11053
intro 11054
= 289 168
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 287 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 299 11065
all 11066
= 7 168
imp 11068 89
all 11069
imp 11070 89
+ 10167 5
= 11072 0
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
ind 299
+ 58 0
= 11084 0
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 220 11089
imp 11090 89
spec 11080 0 1084
mp 220 1084 9381
* 193 0
+ 11094 0
= 11095 0
spec 11086 0 1084
* 6 0
+ 11098 0
= 11099 1
mul0 193
law 11101
add0 11094
law 11103
subst 11100 11094 0 11102 11104
mp 11096 11097 11105
intro 11106
mp 11088 11093 11107
intro 11108
mp 11091 11092 11109
intro 11110
mp 11082 11083 11111
+ 571 5
= 11113 283
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 8472 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
mp 293 1084 1084
intro 11124
intro 11125
mp 295 1084 11126
intro 11127
dne 11128
+ 5644 5
= 11130 561
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 8563 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
= 6 283
imp 11141 89
+ 746 1
= 11143 561
imp 11144 89
all 11145
imp 11146 89
+ 571 168
= 11148 283
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11147 11153
imp 11154 89
spec 11138 6 1084
imp 9415 89
+ 1552 1
= 11158 5
imp 11159 89
all 11160
imp 11161 89
imp 11157 11162
imp 1659 11163
spec 210 6 1084
spec 11164 283 11165
mp 4700 11166 1084
mp 11142 11167 1084
mp 11147 1084 11168
+ 288 6
= 11170 168
spec 11150 1 1084
+ 568 168
= 11173 1
s 289
s 5629
= 11176 193
refl 11175
law 11178
subst 11177 289 17 1084 11179
addS 288 5
law 11181
subst 11174 11175 168 11180 11182
mp 11171 11172 11183
intro 11184
mp 11152 11169 11185
intro 11186
mp 11155 11156 11187
intro 11188
mp 11140 1084 11189
intro 11190
+ 571 0
= 11192 283
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 6371 11197
imp 11198 89
spec 11138 0 1084
spec 220 112 1084
mp 6371 1084 11201
* 283 193
+ 11203 0
= 11204 168
spec 11194 193 1084
+ 6066 0
= 11207 1
+ 288 283
= 5911 1
+ 64 1
+ 64 168
= 11211 11212
= 1 561
= 1 168
refl 6
law 11216
subst 11215 6 283 1084 11217
subst 11214 283 6 11218 2255
+ 58 6
refl 11220
law 11221
subst 11213 6 283 11219 11222
subst 11210 11170 168 11183 11223
mulS 283 1
law 11225
add0 11203
law 11227
subst 11208 11203 11209 11226 11228
subst 11208 11209 168 11224 11229
mp 11205 11206 11230
intro 11231
mp 11196 11202 11232
intro 11233
mp 11199 11200 11234
intro 11235
mp 11140 1084 11236
intro 11237
mp 11142 11191 11238
intro 11239
dne 11240
mp 11140 1084 11241
intro 11242
gen 11243
mp 292 11129 11244
intro 11245
dne 11246
intro 11247
mp 295 1084 5802
intro 11249
dne 11250
mp 287 11248 11251
mp 11123 1084 11252
intro 11253
gen 11254
mp 298 1084 11255
intro 11256
dne 11257
intro 11258
gen 11259
mp 11067 11112 11260
gen 11261
mp 301 11055 11262
intro 11263
= 8 283
imp 11265 89
all 11266
imp 11267 89
imp 11268 268
imp 229 11269
all 11270
imp 11271 272
imp 11272 89
imp 11273 89
imp 229 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 280 11279
all 11280
= 8 0
imp 11282 89
all 11283
imp 11284 89
imp 11285 268
imp 229 11286
all 11287
imp 11288 200
imp 11289 89
imp 11290 89
imp 229 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
ind 280
= 59 168
imp 11298 89
all 11299
imp 11300 89
imp 11285 11301
imp 229 11302
all 11303
imp 102 89
imp 11304 11305
imp 11306 89
imp 11307 89
imp 220 11308
imp 11309 89
spec 11294 193 1084
= 216 0
imp 11312 89
all 11313
imp 11314 89
spec 181 0 1084
spec 2782 1 2783
spec 2781 0 11317
mp 229 11318 1084
mp 11285 11319 1084
mp 11315 11316 11320
intro 11321
dne 11322
intro 11323
intro 11324
gen 11325
mp 11304 1084 11326
mp 102 11327 5418
intro 11328
mp 11307 11093 11329
intro 11330
mp 11310 11311 11331
intro 11332
mp 11296 11297 11333
= 8 561
imp 11335 89
all 11336
imp 11337 89
imp 11338 268
imp 229 11339
all 11340
imp 635 89
imp 11341 11342
imp 11343 89
imp 11344 89
imp 229 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
* 5 168
= 216 11351
imp 11352 89
all 11353
imp 11354 89
* 17 283
= 59 11356
imp 11357 89
all 11358
imp 11359 89
imp 11268 11360
imp 229 11361
all 11362
= 113 11351
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11363 11368
imp 11369 89
imp 11370 89
imp 11355 11371
imp 11372 89
spec 11348 10631 1084
= 216 168
imp 11375 89
all 11376
imp 11377 89
spec 235 6 2975
mp 229 11379 1084
spec 220 5 1084
mp 11378 11380 11381
mp 11355 1084 11382
imp 11215 89
= 70 112
imp 11385 89
all 11386
imp 11387 89
= 70 148
imp 11389 89
all 11390
imp 11391 89
imp 11388 11392
spec 249 1 1084
spec 248 5 11394
spec 11393 168 11395
imp 363 416
imp 229 11397
spec 11398 1 1084
mp 229 11399 1084
spec 251 17 8686
spec 209 168 6157
mp 11268 11402 1084
mp 11384 11403 1084
mp 287 11401 11404
mp 264 11400 11405
mp 268 11396 11406
mp 11360 1084 11407
intro 11408
= 64 11351
spec 11358 5 1084
= 3268 11356
subst 1513 1 168 1084 2911
* 1 283
= 288 11414
spec 66 168 1084
spec 11415 5 11416
subst 11412 168 1 11413 11417
mp 11410 11411 11418
intro 11419
mp 11360 1084 11420
intro 11421
mp 11384 11409 11422
intro 11423
dne 11424
intro 11425
intro 11426
gen 11427
mp 11363 1084 11428
= 8 11351
imp 11430 89
all 11431
imp 11432 89
spec 4463 1 4464
spec 6321 10631 11434
mp 121 11435 1084
spec 259 1 1084
spec 258 6 11437
mp 11378 11438 11381
mp 11433 11436 11439
mp 11367 11429 11440
intro 11441
mp 11370 11383 11442
intro 11443
mp 11373 11374 11444
intro 11445
intro 11446
mp 121 1084 1084
intro 11448
intro 11449
mp 273 1084 11450
intro 11451
dne 11452
mp 121 11447 11453
intro 11454
mp 271 1084 1084
intro 11456
intro 11457
mp 273 1084 11458
intro 11459
dne 11460
mp 271 11455 11461
intro 11462
mp 274 1084 1084
intro 11464
intro 11465
mp 276 1084 11466
intro 11467
dne 11468
mp 274 11463 11469
intro 11470
mp 276 1084 4657
intro 11472
dne 11473
mp 229 11471 11474
intro 11475
mp 277 11476 1084
mp 11350 1084 11477
intro 11478
gen 11479
mp 279 1084 11480
intro 11481
dne 11482
intro 11483
gen 11484
mp 11281 11334 11485
gen 11486
mp 282 11264 11487
intro 11488
+ 6863 1
= 11490 69
imp 11491 89
all 11492
imp 11493 89
= 25 6863
imp 11495 89
all 11496
imp 11497 89
= 113 7690
imp 11499 89
all 11500
imp 11501 89
+ 7690 1
= 11503 5
imp 11504 89
all 11505
imp 11506 89
imp 11507 121
imp 11502 11508
spec 6322 6860 6323
spec 11509 59 11510
= 5 6860
spec 3397 6860 3398
= 1 6863
refl 6860
law 11515
subst 11514 6860 5 6886 11516
mp 11512 11513 11517
mp 11498 11511 11518
= 11503 148
imp 11520 89
all 11521
imp 11522 89
imp 229 11523
imp 8494 11524
= 147 3312
imp 11526 89
all 11527
imp 11528 89
imp 108 11529
imp 6363 11530
all 11531
spec 2365 5 2366
spec 11532 51 11533
spec 11525 1 11534
mp 4692 11535 4694
mp 229 11536 1084
mp 11494 11519 11537
intro 11538
gen 11539
gen 11540
mp 260 11489 11541
intro 11542
+ 9418 1
= 11544 9416
imp 11545 89
all 11546
imp 11547 89
= 7569 18
imp 11549 89
all 11550
imp 11551 89
imp 11552 6319
all 11553
spec 166 5 1084
spec 11554 1 11555
spec 164 51 11556
= 169 9416
imp 11558 89
all 11559
imp 11560 89
= 11544 168
imp 11562 89
all 11563
imp 11564 89
+ 3270 1
= 11566 283
imp 11567 89
all 11568
imp 11569 89
= 11566 5
imp 11571 89
all 11572
imp 11573 89
imp 1659 11574
imp 11570 11575
+ 3275 1
= 11577 17
imp 11578 89
all 11579
imp 11580 89
= 11577 5
imp 11582 89
all 11583
imp 11584 89
imp 108 11585
imp 11581 11586
all 11587
spec 125 9416 1084
spec 11588 6 11589
spec 11576 3092 11590
= 9416 6
imp 9420 11574
spec 110 9416 1084
spec 11593 6 11594
subst 11215 6 3259 9437 11217
subst 9420 3259 6 11596 9417
mp 11592 11595 11597
mp 11565 11591 11598
= 7 9416
imp 11600 89
all 11601
imp 11602 89
= 665 168
imp 11604 89
all 11605
imp 11606 89
imp 186 1659
imp 11607 11608
spec 3901 193 3902
spec 11609 3092 11610
mp 173 11611 1084
= 193 3092
imp 9447 186
spec 110 193 1084
spec 11614 3092 11615
subst 9450 3092 216 9449 9464
subst 9447 216 3092 11617 9466
mp 11613 11616 11618
mp 11603 11612 11619
mp 11561 11599 11620
mp 11548 11557 11621
intro 11622
gen 11623
gen 11624
mp 253 11543 11625
intro 11626
= 3094 348
imp 11628 89
all 11629
imp 11630 89
* 112 64
= 11632 69
spec 11629 64 1084
* 127 7502
= 11635 1
* 238 5
* 3312 17
= 11638 3268
refl 11637
law 11640
subst 11639 238 17 1084 11641
= 1 11638
spec 8186 1 8187
spec 7735 5 11644
subst 11643 11637 11632 11645 11641
subst 11636 11637 69 11642 11646
mp 11633 11634 11647
intro 11648
mp 11631 1084 11649
intro 11650
gen 11651
mp 241 1084 11652
intro 11653
dne 11654
intro 11655
gen 11656
gen 11657
gen 11658
mp 250 11627 11659
intro 11660
+ 8979 1
= 11662 69
imp 11663 89
all 11664
imp 11665 89
= 216 8979
imp 11667 89
all 11668
imp 11669 89
= 11662 5
imp 11671 89
all 11672
imp 11673 89
imp 11674 229
imp 11670 11675
spec 2782 8979 2783
spec 11676 59 11677
= 51 8979
imp 3419 229
spec 110 51 1084
spec 11680 8979 11681
= 1 8979
refl 8979
law 11684
subst 11683 8979 51 8994 11685
mp 11679 11682 11686
mp 11670 11678 11687
= 11662 148
imp 11689 89
all 11690
imp 11691 89
imp 229 11692
imp 493 11693
= 6382 3312
imp 11695 89
all 11696
imp 11697 89
imp 108 11698
imp 359 11699
all 11700
spec 6397 5 6398
spec 11701 51 11702
spec 11694 1 11703
mp 225 11704 1084
mp 229 11705 1084
mp 11666 11688 11706
intro 11707
intro 11708
gen 11709
gen 11710
mp 237 11661 11711
intro 11712
spec 2790 1 2791
mp 97 11714 8454
gen 11715
mp 221 11713 11716
intro 11717
spec 3901 1 3902
spec 8448 5 11719
spec 5148 1 5149
mp 108 11721 1084
mp 187 11722 1084
mp 186 11720 11723
mp 204 11724 1084
mp 4744 4745 11725
intro 11726
dne 11727
intro 11728
intro 11729
gen 11730
gen 11731
mp 215 11718 11732
intro 11733
mp 192 10946 1084
spec 960 1 1084
+ 561 5
= 11737 1
= 1 133
refl 135
law 11740
subst 11739 135 17 1084 11741
subst 2823 17 135 11742 2825
= 11737 128
+ 51 4470
+ 112 193
+ 127 6
= 1 11747
= 11747 1
+ 112 216
+ 127 3259
= 11751 1
+ 51 113
+ 51 4284
= 11754 216
spec 3272 1 3273
refl 11753
law 11757
subst 11755 113 4470 11756 11758
+ 127 216
+ 51 128
= 11760 11761
spec 7264 51 7265
spec 11762 1 11763
subst 11752 11753 11745 11759 11764
= 11747 128
refl 11746
law 11767
subst 11766 193 216 9466 11768
subst 11749 11750 11745 11765 11769
subst 11748 11746 11745 11770 11768
+ 3234 1
+ 3236 5
= 11773 1
+ 3236 1
= 11775 11761
spec 8854 112 8855
spec 11776 1 11777
subst 11774 11753 11745 11759 11778
= 11737 13
refl 665
law 11781
subst 11780 283 3234 3294 11782
subst 11738 11772 11745 11779 11783
subst 11738 11745 11746 11771 11784
subst 11744 193 5 10184 11785
subst 11738 135 17 11743 11786
mp 1850 11736 11787
intro 11788
mp 962 1084 11789
intro 11790
gen 11791
mp 196 11735 11792
intro 11793
dne 11794
mp 1853 1084 11795
intro 11796
= 112 113
= 1 3278
refl 9423
law 11800
subst 11799 9423 17 9832 11801
subst 11798 0 1 10951 11802
subst 3580 25 5 1084 11803
mp 37 1084 11804
intro 11805
dne 11806
mp 1853 1084 11807
intro 11808
mp 192 11797 11809
intro 11810
dne 11811
mp 1853 1084 11812
intro 11813
gen 11814
mp 107 1084 11815
intro 11816
dne 11817
intro 11818
intro 11819
gen 11820
gen 11821
mp 211 11734 11822
intro 11823
= 8 168
imp 11825 89
all 11826
imp 11827 89
imp 717 11828
all 11829
imp 206 11830
all 11831
imp 97 89
imp 11833 11285
all 11834
ind 206
mp 97 1084 8454
intro 11837
dne 11838
intro 11839
gen 11840
mp 11835 11836 11841
= 25 283
imp 11843 89
all 11844
imp 11845 89
spec 175 1 1084
spec 174 17 11847
imp 11342 363
spec 11849 1 1084
= 562 6
imp 11851 89
all 11852
imp 11853 89
imp 635 11854
spec 175 17 1084
spec 11855 1 11856
mp 121 11857 1084
subst 1900 193 5 10184 11858
mp 1853 1084 11859
intro 11860
mp 272 11850 11861
mp 264 11848 11862
subst 11338 193 5 10184 11863
mp 11846 1084 11864
intro 11865
gen 11866
mp 196 11735 11867
intro 11868
dne 11869
mp 11828 1084 11870
intro 11871
spec 97 6 1084
subst 11268 0 1 10951 11873
mp 11828 1084 11874
intro 11875
mp 192 11872 11876
intro 11877
dne 11878
intro 11879
gen 11880
intro 11881
gen 11882
mp 11832 11842 11883
mp 207 11824 11884
intro 11885
= 193 0
imp 11887 89
= 6 193
imp 11889 89
all 11890
imp 11891 89
imp 11888 11892
imp 198 11893
all 11894
= 0 0
imp 11896 89
= 0 193
imp 11898 89
all 11899
imp 11900 89
imp 11897 11901
ind 198
mp 11896 1084 1535
intro 11904
dne 11905
intro 11906
mp 11902 11903 11907
= 193 193
spec 11890 1 1084
refl 193
law 11911
mp 11909 11910 11912
intro 11913
intro 11914
intro 11915
gen 11916
mp 11895 11908 11917
mp 199 11886 11918
intro 11919
mp 186 11720 1084
spec 110 1 1084
spec 109 5 11922
mp 1513 11923 1835
mp 204 11921 11924
mp 4744 4745 11925
intro 11926
intro 11927
gen 11928
gen 11929
mp 190 11920 11930
intro 11931
nz 1
law 11933
+ 5 193
= 11935 9421
+ 1 6
= 11937 9452
= 6 0
imp 11938 11939
+ 1 168
= 11941 13
= 168 5
imp 11942 11943
all 11944
spec 46 193 1084
spec 11945 0 11946
spec 11940 5 11947
+ 17 6
= 11949 1
= 1 9423
refl 9421
law 11952
subst 11951 9421 5 9427 11953
subst 9399 5 9421 11954 1084
+ 17 3259
= 11956 1
+ 17 216
= 11958 9409
spec 7107 51 7108
spec 11959 1 11960
subst 11957 8311 9396 9407 11961
= 11949 25
refl 11935
law 11964
subst 11963 193 216 9466 11965
subst 11950 8310 9396 11962 11966
subst 11950 9396 7 9442 11967
subst 11950 7 9421 11955 11968
mp 11936 11948 11969
mp 11887 11934 11970
mp 89 1084 11971
intro 11972
gen 11973
mp 179 1084 11974
intro 11975
dne 11976
intro 11977
gen 11978
mp 182 11932 11979
intro 11980
spec 11605 1 1084
+ 283 5
= 11983 193
= 1 135
refl 25
law 11986
subst 11985 25 5 1084 11987
subst 1832 5 25 11988 1834
= 11983 1
+ 51 42
s 25
s 135
= 1 11993
= 11993 1
+ 42 51
+ 5 112
+ 11997 51
= 11998 1
+ 1 9400
spec 8312 17 8314
+ 1 9418
+ 5 3270
= 12003 8
refl 12002
law 12005
subst 12004 9418 9400 9827 12006
+ 11997 1
= 12008 7105
spec 22 17 6809
spec 12009 51 12010
subst 11999 12002 12000 12007 12011
subst 11999 12000 11991 12001 12012
s 42
= 1 11998
+ 42 0
s 12016
+ 11997 0
s 12018
= 12019 193
add0 42
law 12021
refl 12017
law 12023
subst 12020 12016 42 12022 12024
addS 42 0
law 12026
subst 11999 12017 12014 12025 12027
refl 11996
law 12029
subst 12015 11996 12014 12028 12030
= 11993 193
spec 4471 1 4472
refl 11992
law 12034
subst 12032 25 42 12033 12035
subst 11995 12014 11996 12031 12036
subst 11995 11996 11991 12013 12037
subst 11994 11992 11991 12038 12035
+ 3234 5
= 12040 1
+ 51 135
= 12042 216
refl 9409
law 12044
subst 12043 25 42 12033 12045
= 11772 11753
spec 8854 17 8855
spec 12047 1 12048
subst 12041 9409 11991 12046 12049
= 11983 13
refl 169
law 12052
subst 12051 168 9400 9842 12053
subst 11990 9408 11991 12050 12054
subst 11990 11991 11992 12039 12055
subst 11984 25 5 11989 12056
mp 170 11982 12057
intro 12058
mp 11607 1084 12059
intro 12060
gen 12061
mp 107 1084 12062
intro 12063
dne 12064
intro 12065
gen 12066
gen 12067
mp 176 11981 12068
intro 12069
spec 130 1 1084
+ 113 5
= 12072 18
= 7569 113
= 4284 112
imp 12074 12075
= 4170 8
= 4169 5
imp 12077 12078
all 12079
spec 40 113 1084
spec 12080 17 12081
spec 12076 5 12082
+ 4284 17
= 12084 1
+ 1 11997
+ 133 5
= 1 12087
= 12087 1
+ 17 127
+ 12090 5
= 12091 1
+ 5 4470
spec 32 112 7123
+ 17 4284
= 12095 25
refl 7105
law 12097
subst 12096 113 4470 11756 12098
+ 12090 1
+ 17 128
= 12100 12101
spec 6767 112 6768
spec 12102 1 12103
subst 12092 7105 12093 12099 12104
subst 12092 12093 12086 12094 12105
= 12087 13
spec 3272 5 3273
refl 159
law 12109
subst 12107 135 11997 12108 12110
subst 12089 12008 12086 12106 12111
subst 12088 159 12086 12112 12110
+ 4470 5
+ 5 127
+ 12115 17
= 12116 1
+ 1 135
+ 5 133
= 12119 8
refl 12118
law 12121
subst 12120 135 11997 12108 12122
+ 12115 1
= 12124 7273
spec 22 112 6809
spec 12125 5 12126
subst 12117 12118 12086 12123 12127
= 12084 42
refl 12072
law 12130
subst 12129 113 4470 11756 12131
subst 12085 12114 12086 12128 12132
subst 12085 12086 159 12113 12133
subst 12085 159 18 1084 12134
mp 12073 12083 12135
mp 114 12071 12136
intro 12137
mp 132 1084 12138
intro 12139
gen 12140
mp 162 1084 12141
intro 12142
dne 12143
intro 12144
gen 12145
gen 12146
gen 12147
mp 167 12070 12148
intro 12149
= 3175 146
imp 12151 89
all 12152
imp 12153 89
= 3187 3014
imp 12155 89
all 12156
imp 12157 89
+ 3081 3094
+ 3014 12159
= 12160 146
spec 12156 12159 1084
+ 3086 64
+ 3033 12163
= 12164 844
= 1 6653
refl 475
law 12167
subst 12166 475 127 1084 12168
subst 5597 127 475 12169 5599
* 6653 5
+ 3086 12171
+ 3033 12172
* 6653 1
= 12173 12174
= 1 4284
refl 113
law 12177
subst 12176 113 17 1084 12178
subst 2823 17 113 12179 2825
= 12173 1
+ 3081 7617
+ 2018 12182
+ 64 12183
* 475 113
* 6653 4284
= 1 12186
= 12186 1
+ 5 364
* 12189 4470
+ 17 512
* 12191 12115
= 12192 1
+ 64 3081
+ 2018 7617
+ 12194 12195
+ 7502 3086
* 127 512
+ 860 12198
+ 12197 12199
= 12200 1
+ 3081 12195
+ 64 12202
+ 3086 12199
+ 7502 12204
= 12205 7520
+ 3086 2259
+ 860 3087
= 12207 12208
spec 9885 2018 9886
spec 12209 7617 12210
refl 12203
law 12212
subst 12206 12202 12183 12211 12213
+ 12197 1
+ 7502 3087
= 12215 12216
spec 7637 3081 7638
spec 12217 12195 12218
subst 12201 12203 12184 12214 12219
* 5 4470
* 364 4470
+ 12221 12222
* 17 12115
* 512 12115
+ 12224 12225
= 12226 1
+ 12194 12222
+ 12197 12225
= 12229 12215
= 12225 1
+ 2704 3014
+ 2668 3033
= 12233 1
+ 2018 3014
+ 860 3033
= 12236 2259
spec 2810 112 2811
refl 12235
law 12239
subst 12237 3014 7617 12238 12240
+ 1 3033
= 12233 12242
refl 12232
law 12244
subst 12243 2704 2018 2812 12245
subst 12234 12235 12195 12241 12246
* 512 8
+ 2668 2615
= 12248 12249
* 519 8
+ 2577 2654
= 12251 12252
all 12253
spec 74 364 1084
spec 12254 1 12255
spec 12250 112 12256
subst 12231 12232 12195 12247 12257
refl 12228
law 12259
subst 12230 12222 12195 12258 12260
+ 1 12225
= 12226 12262
= 12224 1
+ 59 3081
+ 69 3086
= 12266 3088
refl 12265
law 12268
subst 12267 59 64 8899 12269
spec 6877 1 6878
spec 72 112 12271
subst 12264 12265 12194 12270 12272
refl 12223
law 12274
subst 12263 12221 12194 12273 12275
subst 12227 12228 12196 12261 12276
* 12191 1
+ 70 2615
= 12278 12279
* 135 1
+ 238 59
= 12281 12282
all 12283
spec 80 5 1084
spec 12284 364 12285
spec 12280 4470 12286
subst 12193 12223 12196 12277 12287
subst 12193 12196 12184 12220 12288
* 12189 113
* 12191 4284
= 12291 12278
refl 12290
law 12293
subst 12292 113 4470 11756 12294
* 1 4284
= 12186 12296
spec 6971 5 6972
refl 12185
law 12299
subst 12297 475 12189 12298 12300
subst 12188 12290 12190 12295 12301
subst 12188 12190 12184 12289 12302
subst 12187 12185 12184 12303 12300
+ 2018 3081
+ 64 12305
+ 7617 12306
+ 860 3086
+ 7502 12308
+ 12198 12309
= 12310 1
+ 7617 12305
+ 64 12312
+ 12198 12308
+ 7502 12314
= 12315 7520
= 12314 1
+ 7617 3081
+ 2018 12318
+ 12198 3086
+ 860 12320
= 12321 2259
+ 12198 1
+ 1 12198
= 12323 12324
spec 15 7617 1084
spec 12325 3081 12326
refl 12319
law 12328
subst 12322 12318 12182 12327 12329
+ 12198 2259
+ 860 12323
= 12331 12332
* 364 519
+ 12334 8
+ 12334 1
+ 5 12336
= 12335 12337
all 12338
spec 34 7617 1084
spec 12339 2018 12340
spec 12333 3081 12341
subst 12317 12319 12183 12330 12342
refl 12313
law 12344
subst 12316 12312 12183 12343 12345
+ 12198 7520
+ 7502 12323
= 12347 12348
spec 12339 64 12340
spec 12349 12305 12350
subst 12311 12313 12184 12346 12351
* 475 1
+ 3081 12353
+ 7617 12354
+ 12198 12172
= 12356 12323
= 12172 1
+ 64 2018
+ 3081 12359
+ 7502 860
+ 3086 12361
= 12362 1
+ 3081 2018
+ 64 12364
+ 3086 860
+ 7502 12366
= 12367 7520
spec 3089 2018 3090
refl 12365
law 12370
subst 12368 12364 12305 12369 12371
+ 3086 7520
= 12373 12216
spec 9885 64 9886
spec 12374 2018 12375
subst 12363 12365 12306 12372 12376
= 12172 3087
= 12171 1
* 12189 1
* 12191 5
= 12381 1
+ 59 2704
+ 69 2668
= 12384 1
+ 64 2704
+ 7502 2668
= 12387 7520
refl 12386
law 12389
subst 12388 2704 2018 2812 12390
= 12384 7340
refl 12383
law 12393
subst 12392 59 64 8899 12394
subst 12385 12386 12359 12391 12395
spec 12280 1 12286
subst 12382 12383 12359 12396 12397
= 12171 64
refl 12353
law 12400
subst 12399 475 12189 12298 12401
subst 12379 12380 12359 12398 12402
refl 12354
law 12404
subst 12378 12353 12359 12403 12405
subst 12358 12360 12306 12377 12406
refl 12355
law 12408
subst 12357 12354 12306 12407 12409
+ 1 12172
= 12173 12411
+ 3014 12354
refl 12413
law 12414
subst 12412 3014 7617 12238 12415
subst 12181 12355 12307 12410 12416
subst 12181 12307 12184 12352 12417
subst 12181 12184 12185 12304 12418
subst 12175 113 17 12180 12419
subst 12165 475 127 12170 12420
mp 12161 12162 12421
intro 12422
mp 12158 1084 12423
intro 12424
gen 12425
mp 116 1084 12426
intro 12427
dne 12428
mp 12154 1084 12429
intro 12430
gen 12431
mp 131 1084 12432
intro 12433
dne 12434
intro 12435
intro 12436
gen 12437
gen 12438
gen 12439
gen 12440
mp 158 12150 12441
intro 12442
+ 364 112
+ 12444 1
= 12445 133
imp 12446 89
all 12447
imp 12448 89
+ 512 127
+ 12450 1
= 12451 12444
imp 12452 89
all 12453
imp 12454 89
+ 12444 8
= 12456 133
spec 12453 8 1084
+ 12450 18
= 12459 4470
+ 6653 1
= 12459 12461
= 12459 1
+ 112 364
+ 5 12464
+ 1 12465
+ 475 113
+ 6653 4284
= 1 12468
= 12468 1
+ 12189 4470
+ 12191 12115
= 12472 1
+ 1 12464
+ 5 12474
spec 32 12464 7123
+ 364 4470
+ 5 12477
+ 512 12115
+ 17 12479
= 12480 25
= 12479 1
+ 1 12444
+ 5 12450
= 12484 8
spec 6971 112 6972
refl 12483
law 12487
subst 12485 12444 12464 12486 12488
+ 512 8
+ 5 1472
= 12490 12491
+ 519 8
+ 5 2336
= 12493 12494
all 12495
spec 34 364 1084
spec 12496 1 12497
spec 12492 112 12498
subst 12482 12483 12474 12489 12499
refl 12478
law 12501
subst 12481 12477 12474 12500 12502
+ 12191 1
+ 17 1472
= 12504 12505
spec 6767 364 6768
spec 12506 4470 12507
subst 12473 12478 12475 12503 12508
subst 12473 12475 12466 12476 12509
+ 12189 113
+ 12191 4284
= 12512 12504
refl 12511
law 12514
subst 12513 113 4470 11756 12515
+ 1 4284
= 12468 12517
refl 12467
law 12519
subst 12518 475 12189 12298 12520
subst 12470 12511 12471 12516 12521
subst 12470 12471 12466 12510 12522
subst 12469 12467 12466 12523 12520
+ 12464 13
+ 127 512
+ 12526 6818
= 12527 1
+ 1 12189
+ 112 12529
+ 5 12191
+ 127 12531
= 12532 1
+ 112 12189
+ 1 12534
+ 127 12191
+ 5 12536
= 12537 8
+ 127 25
= 12539 12101
spec 7264 5 7265
spec 12540 364 12541
refl 12535
law 12543
subst 12538 12534 12465 12542 12544
spec 7274 12189 7275
subst 12533 12535 12466 12545 12546
+ 364 13
+ 112 12548
+ 512 6818
+ 127 12550
= 12551 128
= 12550 1
+ 1 475
+ 5 6653
= 12555 8
refl 12554
law 12557
subst 12556 475 12189 12298 12558
spec 12492 5 12498
subst 12553 12554 12529 12559 12560
refl 12549
law 12562
subst 12552 12548 12529 12561 12563
+ 12526 1
+ 127 1472
= 12565 12566
+ 475 1
= 12568 7261
all 12569
spec 23 112 1084
spec 12570 364 12571
spec 12567 13 12572
subst 12528 12549 12530 12564 12573
subst 12528 12530 12466 12547 12574
+ 12464 8
+ 12526 18
= 12577 12565
refl 12576
law 12579
subst 12578 8 13 7065 12580
+ 1 18
= 12459 12582
refl 12456
law 12584
subst 12583 12444 12464 12486 12585
subst 12463 12576 12525 12581 12586
subst 12463 12525 12466 12575 12587
subst 12463 12466 12467 12524 12588
subst 12462 113 17 12180 12589
subst 12460 475 127 12170 12590
mp 12457 12458 12591
intro 12592
mp 12455 1084 12593
intro 12594
gen 12595
mp 116 1084 12596
intro 12597
dne 12598
mp 12449 1084 12599
intro 12600
gen 12601
mp 131 1084 12602
intro 12603
dne 12604
intro 12605
intro 12606
gen 12607
gen 12608
gen 12609
gen 12610
mp 145 12443 12611
intro 12612
= 7272 17
spec 2353 8 1084
+ 364 18
= 12616 1
= 12616 13
= 1 4169
subst 12619 4284 112 1084 4291
refl 112
law 12621
subst 8641 112 4284 12620 12622
+ 1 12115
+ 4169 5
= 1 12625
= 12625 1
+ 4467 5
= 12628 1
+ 5 3271
spec 32 127 7123
+ 17 475
= 12632 25
spec 7032 1 7033
refl 7273
law 12635
subst 12633 128 3271 12634 12636
+ 4467 1
+ 17 1467
= 12638 12639
spec 6767 127 6768
spec 12640 1 12641
subst 12629 7273 12630 12637 12642
subst 12629 12630 12624 12631 12643
= 12625 13
spec 7032 5 7033
refl 7569
law 12647
subst 12645 4284 12115 12646 12648
subst 12627 12124 12624 12644 12649
subst 12626 7569 12624 12650 12648
+ 127 13
+ 364 6818
= 12653 1
+ 5 4169
= 12655 8
refl 12517
law 12657
subst 12656 4284 12115 12646 12658
all 12492
spec 34 127 1084
spec 12660 1 12661
spec 7263 5 12662
subst 12654 12517 12624 12659 12663
= 12616 1467
refl 7272
law 12666
subst 12665 8 13 7065 12667
subst 12617 12652 12624 12664 12668
subst 12617 12624 7569 12651 12669
subst 12618 4284 112 12623 12670
subst 12617 113 17 12180 12671
mp 12614 12615 12672
intro 12673
mp 2355 1084 12674
intro 12675
gen 12676
mp 116 1084 12677
intro 12678
dne 12679
mp 6319 1084 12680
intro 12681
gen 12682
mp 116 1084 12683
intro 12684
dne 12685
intro 12686
intro 12687
gen 12688
gen 12689
gen 12690
mp 126 12613 12691
intro 12692
= 9421 1
spec 106 0 1084
= 9423 1
subst 12696 5 1 1084 9427
mp 12694 12695 12697
intro 12698
intro 12699
gen 12700
gen 12701
mp 111 12693 12702
intro 12703
= 3092 193
spec 100 51 1084
= 1 6
subst 12707 193 216 9466 11912
subst 9451 216 193 12708 9449
mp 12705 12706 12709
intro 12710
gen 12711
mp 103 12704 12712
intro 12713
spec 95 1 1084
spec 3 1 1084
mp 3 12715 12716
intro 12717
gen 12718
mp 98 12714 12719
intro 12720
= 9452 1
spec 90 0 1084
mp 12722 12723 9456
intro 12724
gen 12725
mp 93 12721 12726
intro 12727
* 69 193
* 5 193
* 17 12730
= 12729 12731
imp 84 12732
all 12733
* 59 0
* 1 0
* 5 12736
= 12735 12737
ind 84
* 69 0
= 12740 1
* 5 0
* 17 0
= 12743 70
= 1 12742
mul0 1
law 12746
refl 12736
law 12748
subst 12745 12736 0 12747 12749
refl 12742
law 12751
subst 12744 0 12736 12750 12752
= 1 12743
mul0 5
law 12755
subst 12754 12742 0 12756 12752
subst 1526 12742 12737 12753 12757
mul0 59
law 12759
subst 12741 0 12737 12758 12760
mp 12738 12739 12761
* 348 6
= 12763 1
+ 82 69
* 348 5
+ 12766 348
= 12767 1
+ 83 69
+ 10106 348
= 12770 1
+ 59 5
* 17 12772
+ 69 17
* 112 12774
= 12775 238
* 17 6
= 1 12777
mulS 5 1
law 12779
refl 12730
law 12781
subst 12778 12730 12772 12780 12782
refl 12773
law 12784
subst 12776 12772 12730 12783 12785
= 1 12775
+ 69 1
* 112 12788
+ 10106 238
= 12789 12790
spec 7703 59 7704
spec 12791 5 12792
subst 12787 12773 12769 12793 12785
subst 12771 12773 12731 12786 12794
= 12767 9201
refl 12765
law 12797
subst 12796 82 83 1084 12798
subst 12768 12769 12731 12795 12799
mulS 69 1
law 12801
subst 12764 12765 12731 12800 12802
intro 12803
gen 12804
mp 12734 12762 12805
gen 12806
gen 12807
mp 87 12728 12808
intro 12809
+ 112 17
* 12811 5
= 12812 1
* 1 18
* 5 12811
= 12815 1
+ 3268 64
+ 3081 7502
= 12818 1
+ 70 64
+ 148 7502
+ 148 1
= 12821 12822
spec 66 1 1084
spec 65 5 12824
refl 12820
law 12826
subst 12823 64 59 12825 12827
+ 1 7502
= 12818 12829
spec 65 17 12824
refl 12817
law 12832
subst 12830 3268 70 12831 12833
subst 12819 12820 77 12828 12834
* 5 113
+ 3081 59
= 12836 12837
spec 73 17 6914
spec 12838 5 12839
subst 12816 12817 77 12835 12840
* 12811 1
* 1 12811
= 12842 12843
spec 66 18 1084
spec 12844 1 12845
subst 12813 12814 77 12841 12846
gen 12847
gen 12848
gen 12849
mp 81 12810 12850
intro 12851
* 17 11935
* 17 193
+ 69 12854
= 12853 12855
imp 72 12856
all 12857
* 5 9452
+ 59 12742
= 12859 12860
ind 72
* 17 9421
= 12863 1
= 69 1
+ 59 0
+ 69 0
= 12867 12788
refl 12866
law 12869
subst 12868 0 12742 12757 12870
= 1 12867
add0 59
law 12873
subst 12872 12866 59 12874 12870
subst 12865 12866 12860 12871 12875
= 12863 70
refl 12859
law 12878
subst 12877 9452 1 9456 12879
subst 12864 59 12860 12876 12880
mp 12861 12862 12881
* 112 11949
= 12883 1
* 17 9
s 18
* 112 12886
= 12887 1
+ 68 17
* 112 18
+ 12890 112
= 12891 1
+ 71 17
+ 348 148
+ 12894 112
= 12895 1
+ 70 17
+ 69 12897
+ 148 112
+ 348 12899
+ 348 1
= 12900 12901
* 112 6
= 1 12903
mulS 17 1
law 12905
refl 12854
law 12907
subst 12904 12854 12897 12906 12908
refl 12898
law 12910
subst 12902 12897 12854 12909 12911
+ 12894 1
+ 348 12822
= 12913 12914
+ 7474 5
+ 12916 1
+ 7474 8
= 12917 12918
all 12919
spec 23 69 1084
spec 12920 70 12921
spec 12915 17 12922
subst 12896 12898 12855 12912 12923
= 12891 4470
refl 12889
law 12926
subst 12925 68 71 1084 12927
subst 12892 12893 12855 12924 12928
mulS 17 8
law 12930
subst 12888 12889 12855 12929 12931
= 12883 238
addS 5 1
law 12934
refl 12853
law 12936
subst 12933 11935 9 12935 12937
subst 12884 12885 12855 12932 12938
intro 12939
gen 12940
mp 12858 12882 12941
gen 12942
gen 12943
mp 75 12852 12944
intro 12945
= 12730 10971
imp 65 12947
all 12948
= 12736 48
ind 65
= 12742 1
* 0 5
= 1 12953
spec 49 1 1084
refl 48
law 12956
subst 12954 48 0 12955 12957
subst 12952 0 48 12958 12747
mp 12950 12951 12959
= 12777 1
= 12774 1
+ 64 5
* 6 17
= 1 12964
spec 62 1 1084
spec 61 5 12966
refl 10971
law 12968
subst 12965 10971 12963 12967 12969
= 12774 42
refl 12772
law 12972
subst 12971 59 64 1084 12973
subst 12962 12963 10971 12970 12974
subst 12961 12772 10971 12975 12780
intro 12976
gen 12977
mp 12949 12960 12978
gen 12979
mp 67 12946 12980
intro 12981
* 6 193
+ 12730 193
= 12983 12984
imp 61 12985
all 12986
+ 12736 0
= 11094 12988
ind 61
= 11098 1
+ 12742 0
= 1 12992
add0 12736
law 12994
refl 12988
law 12996
subst 12993 12988 12736 12995 12997
subst 1526 12736 12988 12998 12750
subst 12991 0 12988 12999 11102
mp 12989 12990 13000
* 168 6
= 13002 1
+ 9674 168
= 13004 1
+ 60 6
+ 69 5
+ 13007 168
= 13008 1
+ 60 5
s 13010
+ 13007 17
s 13012
= 13013 1
+ 12772 1
s 13015
+ 12774 5
s 13017
= 13018 1
+ 12772 193
+ 12774 6
= 13021 11937
refl 13020
law 13023
subst 13022 12772 12730 12783 13024
= 1 13021
addS 12772 1
law 13027
subst 13026 13020 13016 13028 13024
subst 13019 13020 12984 13025 13029
= 13013 193
+ 13007 1
+ 12788 5
= 13032 13033
+ 445 1
+ 12901 5
= 13035 13036
all 13037
spec 29 59 1084
spec 13038 1 13039
spec 13034 5 13040
refl 13011
law 13042
subst 13031 13010 13015 13041 13043
subst 13014 13016 12984 13030 13044
addS 60 5
law 13046
subst 13009 13011 12984 13045 13047
= 13004 11941
subst 13049 58 60 1084 11222
subst 13005 13006 12984 13048 13050
mulS 6 1
law 13052
subst 13003 11220 12984 13051 13053
intro 13054
gen 13055
mp 12987 13001 13056
gen 13057
mp 63 12982 13058
intro 13059
* 51 193
= 13061 193
imp 56 13062
all 13063
* 51 0
= 13065 0
ind 56
mul0 51
law 13068
mp 13066 13067 13069
* 51 6
= 13071 1
+ 55 51
+ 723 51
= 13074 1
+ 55 0
s 13076
+ 723 0
s 13078
= 13079 1
s 55
= 724 193
refl 13081
law 13083
subst 13082 55 1 1084 13084
= 13079 193
add0 55
law 13087
refl 13077
law 13089
subst 13086 13076 55 13088 13090
subst 13080 13081 193 13085 13091
addS 55 0
law 13093
subst 13075 13077 193 13092 13094
mulS 51 1
law 13096
subst 13072 13073 193 13095 13097
intro 13098
gen 13099
mp 13064 13070 13100
mp 57 13060 13101
intro 13102
= 6860 1
+ 12736 1
+ 12742 5
= 13106 1
= 13106 13
refl 13105
law 13109
subst 13108 12736 0 12747 13110
subst 13107 2 1 12716 13111
mulS 1 0
law 13113
subst 13104 13105 1 13112 13114
gen 13115
mp 54 13103 13116
intro 13117
* 0 193
= 13119 0
imp 49 13120
all 13121
* 0 0
= 13123 0
ind 49
mul0 0
law 13126
mp 13124 13125 13127
* 0 6
= 13129 1
+ 48 0
+ 12953 0
= 13132 1
add0 48
law 13134
subst 13133 48 0 1084 13135
mulS 0 1
law 13137
subst 13130 13131 0 13136 13138
intro 13139
gen 13140
mp 13122 13128 13141
mp 50 13118 13142
intro 13143
= 113 25
imp 13145 5628
= 128 8
= 127 5
imp 13147 13148
all 13149
spec 40 17 1084
spec 13150 5 13151
spec 13146 1 13152
= 135 1
= 11997 1
spec 14 5 9448
subst 13155 13 8 13156 1084
subst 13154 42 8 13157 12033
mp 36 13153 13158
intro 13159
gen 13160
gen 13161
gen 13162
mp 47 13144 13163
intro 13164
+ 17 193
= 13166 11935
imp 13167 37
imp 38 13168
all 13169
= 9421 9452
imp 13171 104
ind 38
subst 12696 9452 1 9456 1084
subst 1254 9421 1 13174 11954
intro 13175
mp 13172 13173 13176
= 11992 9
inj 25 8
law 13179
+ 112 6
= 13181 1
subst 13182 11935 9 12935 1084
= 1 13181
addS 17 1
law 13185
refl 13166
law 13187
subst 13184 13166 11992 13186 13188
subst 11995 13166 9 13183 13189
mp 13178 13180 13190
mp 36 1084 13191
intro 13192
intro 13193
gen 13194
mp 13170 13177 13195
gen 13196
gen 13197
mp 41 13165 13198
intro 13199
+ 112 18
= 13201 1
+ 12811 5
= 13203 1
+ 6818 1
+ 17 112
+ 13206 1
= 13207 7547
spec 6767 17 6768
spec 13208 1 13209
= 13203 13
spec 4471 5 4472
refl 19
law 13213
subst 13211 18 6818 13212 13214
subst 13204 13205 31 13210 13215
= 1 13203
+ 12811 1
= 13218 7546
spec 7571 5 7572
spec 13219 1 13220
subst 13217 19 20 13221 13214
subst 13202 19 31 13216 13222
gen 13223
gen 13224
gen 13225
mp 35 13200 13226
intro 13227
+ 17 13
+ 135 17
= 1 13230
spec 7571 1 7572
spec 6766 5 13232
refl 26
law 13234
subst 13231 26 13229 13233 13235
= 13201 113
refl 20
law 13238
subst 13237 8 13 7065 13239
subst 13202 13229 26 13236 13240
subst 13204 20 26 13241 13221
gen 13242
gen 13243
gen 13244
mp 30 13228 13245
intro 13246
+ 18 193
+ 17 11935
= 13248 13249
imp 21 13250
all 13251
+ 8 0
+ 5 9452
= 13253 13254
ind 21
+ 18 0
= 13257 1
= 18 25
= 1 9421
refl 9452
law 13261
subst 13260 9452 1 9456 13262
refl 8
law 13264
subst 13259 1 9452 13263 13265
add0 8
law 13267
subst 13258 8 13254 13266 13268
mp 13255 13256 13269
+ 12811 6
= 13271 1
s 19
s 13203
= 13274 1
s 20
s 13201
= 13277 1
+ 17 9
+ 112 12886
= 13280 113
= 1 11949
subst 13282 11935 9 12935 11965
refl 13279
law 13284
subst 13281 9 11935 13283 13285
= 1 13280
addS 17 8
law 13288
subst 13287 13279 13276 13289 13285
subst 13278 13279 13249 13286 13290
= 13274 193
refl 13273
law 13293
subst 13292 19 20 1084 13294
subst 13275 13276 13249 13291 13295
addS 18 1
law 13297
subst 13272 13273 13249 13296 13298
intro 13299
gen 13300
mp 13252 13270 13301
gen 13302
gen 13303
mp 24 13247 13304
intro 13305
= 11935 9391
imp 14 13307
all 13308
= 9452 2
ind 14
+ 0 5
= 1 13312
refl 2
law 13314
subst 13313 2 1 12716 13315
subst 12694 1 2 13316 9456
mp 13310 13311 13317
= 12886 1
s 13
= 1 9394
spec 11 1 1084
spec 10 5 13322
subst 13321 9391 13320 13323 9468
= 12886 193
refl 9
law 13326
subst 13325 8 13 1084 13327
subst 13319 13320 9391 13324 13328
subst 11950 9 9391 13329 12935
intro 13330
gen 13331
mp 13309 13318 13332
gen 13333
mp 16 13306 13334
intro 13335
+ 6 193
s 11935
= 13337 13338
imp 10 13339
all 13340
+ 193 0
= 13342 9453
ind 10
+ 6 0
= 13345 1
subst 11889 1 9452 13263 11912
add0 193
law 13348
subst 13346 193 9453 13347 13349
mp 13343 13344 13350
+ 168 6
= 13352 1
s 7
s 9397
= 13355 1
s 9
s 12886
= 13358 193
refl 13357
law 13360
subst 13359 9 11935 13283 13361
= 13355 193
refl 13354
law 13364
subst 13363 7 9 1084 13365
subst 13356 13357 13338 13362 13366
addS 6 1
law 13368
subst 13353 13354 13338 13367 13369
intro 13370
gen 13371
mp 13341 13351 13372
gen 13373
mp 12 13336 13374
intro 13375
+ 0 193
= 13377 193
imp 3 13378
all 13379
+ 0 0
= 13381 0
ind 3
add0 0
law 13384
mp 13382 13383 13385
+ 0 6
= 13387 1
s 2
s 13312
= 13390 193
refl 13389
law 13392
subst 13391 2 1 1084 13393
addS 0 1
law 13395
subst 13388 13389 193 13394 13396
intro 13397
gen 13398
mp 13380 13386 13399
mp 4 13376 13400"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 = 0) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = n4) → (n0 = n1)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 = 0) → False) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → ((n3 = n4) → (n0 = n1))))))))))) :=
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
