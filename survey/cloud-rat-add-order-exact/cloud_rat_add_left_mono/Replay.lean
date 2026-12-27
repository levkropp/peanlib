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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
= 3 10
imp 11 6
all 12
imp 13 6
v n3
= 3 15
imp 16 6
all 17
imp 18 6
v n2
= 3 20
imp 21 6
all 22
imp 23 6
v n1
= 3 25
imp 26 6
all 27
imp 28 6
v n15
* 30 10
v n12
* 32 4
+ 31 33
+ 34 2
v n14
* 36 10
v n13
* 38 4
+ 37 39
= 35 40
imp 41 6
all 42
imp 43 6
v n8
* 20 10
* 45 46
v n9
* 48 10
* 38 20
+ 49 50
* 51 25
+ 47 52
v n7
* 54 46
v n10
* 56 10
* 36 20
+ 57 58
* 59 25
+ 55 60
= 53 61
v n6
* 20 15
* 63 64
* 48 15
v n11
* 67 20
+ 66 68
* 69 2
+ 65 70
* 4 64
* 56 15
* 32 20
+ 73 74
* 75 2
+ 72 76
= 71 77
* 48 25
* 63 20
+ 79 80
+ 81 2
* 45 25
* 54 20
+ 83 84
= 82 85
imp 86 6
all 87
imp 88 6
imp 78 89
imp 62 90
imp 44 91
imp 29 92
imp 24 93
imp 19 94
imp 14 95
imp 9 96
all 97
all 98
all 99
all 100
all 101
all 102
all 103
all 104
all 105
all 106
all 107
all 108
all 109
all 110
all 111"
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
+ 127 1
= 151 18
imp 152 86
all 153
imp 154 86
imp 155 109
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 86
all 163
imp 164 86
imp 100 165
all 166
all 167
= 7 5
imp 169 86
all 170
imp 171 86
imp 172 86
all 173
= 1 0
imp 175 86
s 1
= 5 177
imp 178 86
all 179
imp 180 86
imp 176 181
all 182
imp 100 86
= 8 17
imp 185 86
all 186
imp 187 86
imp 184 188
all 189
all 190
imp 96 86
= 161 5
imp 193 86
all 194
imp 195 86
imp 192 196
imp 100 197
all 198
all 199
= 7 17
imp 201 86
all 202
imp 203 86
imp 184 204
all 205
all 206
imp 196 86
imp 208 188
all 209
all 210
s 119
+ 212 1
= 213 104
imp 214 86
all 215
imp 216 86
+ 51 1
= 218 17
imp 219 86
all 220
imp 221 86
s 138
+ 223 1
= 224 140
imp 225 86
all 226
imp 227 86
imp 100 228
imp 222 229
imp 217 230
all 231
all 232
all 233
all 234
= 218 5
imp 236 86
all 237
imp 238 86
v n5
* 240 5
+ 241 66
+ 242 1
* 119 5
+ 244 140
= 243 245
imp 246 86
all 247
imp 248 86
+ 240 17
+ 250 1
+ 119 104
= 251 252
imp 253 86
all 254
imp 255 86
imp 249 256
imp 239 257
all 258
all 259
all 260
all 261
all 262
= 218 66
imp 264 86
all 265
imp 266 86
imp 239 267
imp 222 268
all 269
all 270
= 105 18
v n6
+ 273 104
+ 274 1
+ 240 119
= 275 276
imp 277 86
all 278
imp 279 86
+ 273 5
+ 281 1
= 282 250
imp 283 86
all 284
imp 285 86
imp 280 286
imp 272 287
all 288
all 289
all 290
all 291
all 292
all 293
= 250 252
+ 240 1
+ 119 5
= 296 297
imp 272 298
imp 295 299
all 300
all 301
all 302
all 303
all 304
all 305
+ 5 17
+ 1 104
= 307 308
imp 272 309
all 310
all 311
all 312
all 313
+ 104 17
= 297 315
* 119 1
+ 317 56
* 104 1
+ 319 67
= 318 320
imp 316 321
all 322
all 323
all 324
all 325
all 326
+ 119 240
+ 328 1
+ 104 273
= 329 330
imp 331 86
all 332
imp 333 86
+ 17 240
+ 335 1
+ 5 273
= 336 337
imp 338 86
all 339
imp 340 86
imp 334 341
imp 272 342
all 343
all 344
all 345
all 346
all 347
all 348
imp 256 249
all 350
all 351
all 352
all 353
all 354
v n9
* 356 17
* 273 104
+ 357 358
+ 359 1
v n8
* 361 17
v n7
* 363 104
+ 362 364
= 360 365
imp 366 86
all 367
imp 368 86
* 356 5
* 240 104
+ 370 371
* 372 17
* 273 5
+ 374 138
* 375 104
+ 373 376
+ 377 1
* 361 5
* 119 104
+ 379 380
* 381 17
* 363 5
* 240 17
+ 383 384
* 385 104
+ 382 386
= 378 387
imp 388 86
all 389
imp 390 86
imp 369 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399
all 400
= 218 240
imp 402 86
all 403
imp 404 86
= 218 119
imp 406 86
all 407
imp 408 86
= 218 104
imp 410 86
all 411
imp 412 86
v n15
* 414 119
v n12
* 416 240
+ 415 417
+ 418 1
v n14
* 420 119
v n13
* 422 240
+ 421 423
= 419 424
imp 425 86
all 426
imp 427 86
* 361 138
* 422 17
* 356 119
+ 430 431
* 432 5
+ 429 433
* 363 138
* 420 17
v n10
* 437 119
+ 436 438
* 439 5
+ 435 440
= 434 441
* 104 17
* 273 443
v n11
* 445 17
* 356 104
+ 446 447
* 448 1
+ 444 449
* 240 443
* 416 17
* 437 104
+ 452 453
* 454 1
+ 451 455
= 450 456
* 273 17
+ 370 458
+ 459 1
* 363 17
+ 379 461
= 460 462
imp 463 86
all 464
imp 465 86
imp 457 466
imp 442 467
imp 428 468
imp 239 469
imp 222 470
imp 413 471
imp 409 472
imp 405 473
all 474
all 475
all 476
all 477
all 478
all 479
all 480
all 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
* 5 17
* 119 490
+ 384 383
* 492 1
+ 491 493
* 104 490
+ 458 379
* 496 1
+ 495 497
= 494 498
* 119 66
* 385 1
+ 500 501
* 104 66
+ 379 458
* 504 1
+ 503 505
= 502 506
imp 499 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
= 218 273
imp 518 86
all 519
imp 520 86
v n16
* 522 240
* 422 273
+ 523 524
+ 525 1
* 414 240
* 420 273
+ 527 528
= 526 529
imp 530 86
all 531
imp 532 86
* 356 371
* 420 104
* 437 240
+ 535 536
* 537 17
+ 534 538
* 361 371
* 414 104
* 445 240
+ 541 542
* 543 17
+ 540 544
= 539 545
* 363 380
* 416 104
+ 548 438
* 549 1
+ 547 550
* 273 380
* 422 104
* 445 119
+ 553 554
* 555 1
+ 552 556
= 551 557
* 437 5
+ 559 364
+ 560 1
* 361 104
+ 370 562
= 561 563
imp 564 86
all 565
imp 566 86
imp 558 567
imp 546 568
imp 533 569
imp 239 570
imp 413 571
imp 409 572
imp 405 573
imp 521 574
= 218 363
imp 576 86
all 577
imp 578 86
v n17
* 580 273
* 420 363
+ 581 582
+ 583 1
* 522 273
* 414 363
+ 585 586
= 584 587
imp 588 86
all 589
imp 590 86
* 273 119
* 437 592
* 445 273
+ 415 594
* 595 5
+ 593 596
* 356 592
* 522 119
* 416 273
+ 599 600
* 601 5
+ 598 602
= 597 603
* 240 119
* 361 605
* 422 119
+ 607 542
* 608 1
+ 606 609
* 363 605
+ 421 417
* 612 1
+ 611 613
= 610 614
* 445 5
+ 616 362
+ 617 1
+ 559 357
= 618 619
imp 620 86
all 621
imp 622 86
imp 615 623
imp 604 624
imp 591 625
imp 239 626
imp 222 627
imp 405 628
imp 521 629
imp 579 630
all 631
= 218 361
imp 633 86
all 634
imp 635 86
v n18
* 637 363
* 414 361
+ 638 639
+ 640 1
* 580 363
* 522 361
+ 642 643
= 641 644
imp 645 86
all 646
imp 647 86
* 445 461
* 522 17
* 416 363
+ 650 651
* 652 5
+ 649 653
* 437 461
* 580 17
* 422 363
+ 656 657
* 658 5
+ 655 659
= 654 660
* 356 458
+ 436 600
* 663 1
+ 662 664
* 361 458
* 414 17
+ 667 524
* 668 1
+ 666 669
= 665 670
* 416 5
+ 672 357
+ 673 1
* 437 17
+ 616 675
= 674 676
imp 677 86
all 678
imp 679 86
imp 671 680
imp 661 681
imp 648 682
imp 239 683
imp 222 684
imp 413 685
imp 579 686
imp 636 687
all 688
all 689
= 218 356
imp 691 86
all 692
imp 693 86
v n19
* 695 119
* 522 356
+ 696 697
+ 698 1
* 637 119
* 580 356
+ 700 701
= 699 702
imp 703 86
all 704
imp 705 86
* 416 362
* 422 361
+ 656 708
* 709 5
+ 707 710
* 445 362
* 637 17
* 420 361
+ 713 714
* 715 5
+ 712 716
= 711 717
* 437 443
+ 667 553
* 720 1
+ 719 721
* 356 443
+ 650 535
* 724 1
+ 723 725
= 722 726
* 422 5
+ 728 675
+ 729 1
+ 672 446
= 730 731
imp 732 86
all 733
imp 734 86
imp 727 735
imp 718 736
imp 706 737
imp 239 738
imp 222 739
imp 413 740
imp 409 741
imp 694 742
all 743
all 744
all 745
v n20
* 747 119
* 580 240
+ 748 749
+ 750 1
* 637 240
+ 696 752
= 751 753
imp 754 86
all 755
imp 756 86
* 422 138
+ 713 421
* 759 5
+ 758 760
* 416 138
* 695 17
+ 763 415
* 764 5
+ 762 765
= 761 766
* 445 443
+ 768 725
+ 656 541
* 770 1
+ 719 771
= 769 772
* 420 5
+ 774 446
+ 775 1
+ 728 452
= 776 777
imp 778 86
all 779
imp 780 86
imp 773 781
imp 767 782
imp 757 783
imp 239 784
imp 222 785
imp 413 786
imp 409 787
imp 405 788
all 789
all 790
all 791
all 792
v n21
* 794 119
+ 795 752
+ 796 1
* 695 240
+ 748 798
= 797 799
imp 800 86
all 801
imp 802 86
* 420 138
+ 804 765
* 747 17
+ 806 599
* 807 5
+ 758 808
= 805 809
* 416 443
+ 811 771
* 522 104
+ 713 813
* 814 1
+ 451 815
= 812 816
* 414 5
+ 818 458
+ 819 1
+ 774 430
= 820 821
imp 822 86
all 823
imp 824 86
imp 817 825
imp 810 826
imp 803 827
imp 239 828
imp 222 829
imp 413 830
imp 409 831
imp 405 832
all 833
all 834
all 835
all 836
all 837
v n22
* 839 119
+ 840 798
+ 841 1
* 747 240
+ 795 843
= 842 844
imp 845 86
all 846
imp 847 86
* 414 138
+ 849 808
* 794 17
* 580 119
+ 851 852
* 853 5
+ 804 854
= 850 855
+ 444 815
* 580 104
+ 763 858
* 859 1
+ 451 860
= 857 861
* 522 5
+ 863 458
+ 864 1
+ 818 461
= 865 866
imp 867 86
all 868
imp 869 86
imp 862 870
imp 856 871
imp 848 872
imp 239 873
imp 222 874
imp 413 875
imp 409 876
imp 405 877
all 878
all 879
all 880
all 881
all 882
all 883
v n23
* 885 119
+ 886 843
+ 887 1
* 794 240
+ 840 889
= 888 890
imp 891 86
all 892
imp 893 86
* 522 138
+ 895 854
* 839 17
+ 897 700
* 898 5
+ 435 899
= 896 900
+ 444 860
* 637 104
+ 806 903
* 904 1
+ 451 905
= 902 906
* 580 5
+ 908 458
+ 909 1
= 910 462
imp 911 86
all 912
imp 913 86
imp 907 914
imp 901 915
imp 894 916
imp 239 917
imp 222 918
imp 413 919
imp 409 920
imp 405 921
all 922
all 923
all 924
all 925
all 926
all 927
all 928
v n24
* 930 119
+ 931 889
+ 932 1
* 839 240
+ 886 934
= 933 935
imp 936 86
all 937
imp 938 86
+ 429 899
* 885 17
+ 941 696
* 942 5
+ 435 943
= 940 944
+ 444 905
* 695 104
+ 851 947
* 948 1
+ 451 949
= 946 950
imp 951 466
imp 945 952
imp 939 953
imp 239 954
imp 222 955
imp 413 956
imp 409 957
imp 405 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
all 966
v n25
* 968 119
+ 969 934
+ 970 1
* 885 240
+ 931 972
= 971 973
imp 974 86
all 975
imp 976 86
+ 941 431
* 978 5
+ 429 979
* 930 17
+ 981 748
* 982 5
+ 435 983
= 980 984
+ 851 447
* 986 1
+ 444 987
* 747 104
+ 897 989
* 990 1
+ 451 991
= 988 992
imp 993 466
imp 985 994
imp 977 995
imp 239 996
imp 222 997
imp 413 998
imp 409 999
imp 405 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
v n26
* 1011 119
+ 1012 972
+ 1013 1
* 930 240
+ 969 1015
= 1014 1016
imp 1017 86
all 1018
imp 1019 86
+ 981 431
* 1021 5
+ 429 1022
* 968 17
+ 1024 438
* 1025 5
+ 435 1026
= 1023 1027
+ 897 447
* 1029 1
+ 444 1030
+ 941 453
* 1032 1
+ 451 1033
= 1031 1034
imp 1035 466
imp 1028 1036
imp 1020 1037
imp 239 1038
imp 222 1039
imp 413 1040
imp 409 1041
imp 405 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
v n27
* 1054 119
+ 1055 417
+ 1056 1
* 968 240
+ 1012 1058
= 1057 1059
imp 1060 86
all 1061
imp 1062 86
+ 1024 431
* 1064 5
+ 429 1065
* 1011 17
+ 1067 438
* 1068 5
+ 435 1069
= 1066 1070
+ 981 453
* 1072 1
+ 451 1073
= 450 1074
imp 1075 466
imp 1071 1076
imp 1063 1077
imp 239 1078
imp 222 1079
imp 413 1080
imp 409 1081
imp 405 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
v n28
* 1095 119
+ 1096 417
+ 1097 1
+ 1055 423
= 1098 1099
imp 1100 86
all 1101
imp 1102 86
+ 1067 431
* 1104 5
+ 429 1105
* 1054 17
+ 1107 438
* 1108 5
+ 435 1109
= 1106 1110
imp 1111 467
imp 1103 1112
imp 239 1113
imp 222 1114
imp 413 1115
imp 409 1116
imp 405 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
v n29
* 1131 119
+ 1132 417
+ 1133 1
= 1134 424
imp 1135 86
all 1136
imp 1137 86
* 1095 17
+ 1139 438
* 1140 5
+ 435 1141
= 434 1142
imp 1143 467
imp 1138 1144
imp 239 1145
imp 222 1146
imp 413 1147
imp 409 1148
imp 405 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
hyp
spec 488 420 1164
spec 1163 422 1165
spec 1130 416 1166
spec 1094 445 1167
spec 1053 437 1168
spec 1010 356 1169
spec 967 361 1170
spec 929 363 1171
spec 884 273 1172
spec 838 240 1173
spec 793 119 1174
spec 746 104 1175
spec 690 17 1176
spec 632 5 1177
spec 575 1 1178
mp 405 1179 1164
mp 409 1180 1164
mp 413 1181 1164
mp 222 1182 1164
mp 239 1183 1164
mp 428 1184 1164
* 17 119
* 361 1186
+ 431 430
* 1188 5
+ 1187 1189
* 363 1186
+ 438 436
* 1192 5
+ 1191 1193
= 1190 1194
* 104 240
* 356 1196
+ 536 535
* 1198 1
+ 1197 1199
* 361 1196
+ 542 541
* 1202 1
+ 1201 1203
= 1200 1204
* 537 1
+ 534 1206
* 543 1
+ 540 1208
= 1207 1209
imp 1205 1210
* 5 273
* 437 1212
+ 594 818
* 1214 1
+ 1213 1215
* 356 1212
+ 600 863
* 1218 1
+ 1217 1219
= 1216 1220
* 437 374
+ 818 594
* 1223 1
+ 1222 1224
* 356 374
+ 863 600
* 1227 1
+ 1226 1228
= 1225 1229
imp 1221 1230
all 1231
* 445 490
+ 452 863
* 1234 1
+ 1233 1235
* 437 490
+ 430 908
* 1238 1
+ 1237 1239
= 1236 1240
* 445 66
+ 863 452
* 1243 1
+ 1242 1244
* 437 66
+ 908 430
* 1247 1
+ 1246 1248
= 1245 1249
imp 1241 1250
all 1251
all 1252
* 416 490
+ 1254 1239
* 637 5
+ 436 1256
* 1257 1
+ 495 1258
= 1255 1259
* 416 66
+ 1261 1248
+ 1256 436
* 1263 1
+ 503 1264
= 1262 1265
imp 1260 1266
all 1267
all 1268
all 1269
+ 491 1258
* 695 5
+ 667 1272
* 1273 1
+ 495 1274
= 1271 1275
+ 500 1264
+ 1272 667
* 1278 1
+ 503 1279
= 1277 1280
imp 1276 1281
all 1282
all 1283
all 1284
all 1285
+ 384 1272
* 1287 1
+ 491 1288
* 747 5
+ 650 1290
* 1291 1
+ 495 1292
= 1289 1293
+ 1272 384
* 1295 1
+ 500 1296
+ 1290 650
* 1298 1
+ 503 1299
= 1297 1300
imp 1294 1301
all 1302
all 1303
all 1304
all 1305
all 1306
+ 384 1290
* 1308 1
+ 491 1309
* 794 5
+ 458 1311
* 1312 1
+ 495 1313
= 1310 1314
+ 1290 384
* 1316 1
+ 500 1317
+ 1311 458
* 1319 1
+ 503 1320
= 1318 1321
imp 1315 1322
all 1323
all 1324
all 1325
all 1326
all 1327
all 1328
* 839 5
+ 458 1330
* 1331 1
+ 495 1332
= 494 1333
+ 1330 458
* 1335 1
+ 503 1336
= 502 1337
imp 1334 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
spec 516 420 1164
spec 1346 422 1347
spec 1329 437 1348
spec 1307 356 1349
spec 1286 361 1350
spec 1270 363 1351
spec 1253 119 1352
spec 1232 17 1353
spec 1211 5 1354
mp 1195 1355 1164
mp 442 1185 1356
* 17 104
* 273 1358
+ 447 446
* 1360 1
+ 1359 1361
* 240 1358
+ 453 452
* 1364 1
+ 1363 1365
= 1362 1366
* 104 119
* 363 1368
+ 438 548
* 1370 1
+ 1369 1371
* 273 1368
+ 554 553
* 1374 1
+ 1373 1375
= 1372 1376
imp 1377 558
* 5 240
* 361 1379
+ 542 728
* 1381 1
+ 1380 1382
* 363 1379
+ 417 774
* 1385 1
+ 1384 1386
= 1383 1387
* 361 241
+ 728 542
* 1390 1
+ 1389 1391
* 363 241
+ 774 417
* 1394 1
+ 1393 1395
= 1392 1396
imp 1388 1397
all 1398
* 356 490
+ 452 774
* 1401 1
+ 1400 1402
* 361 490
+ 430 818
* 1405 1
+ 1404 1406
= 1403 1407
* 356 66
+ 774 452
* 1410 1
+ 1409 1411
* 361 66
+ 818 430
* 1414 1
+ 1413 1415
= 1412 1416
imp 1408 1417
all 1418
all 1419
+ 1237 1406
+ 436 863
* 1422 1
+ 495 1423
= 1421 1424
+ 1246 1415
+ 863 436
* 1427 1
+ 503 1428
= 1426 1429
imp 1425 1430
all 1431
all 1432
all 1433
+ 491 1423
+ 667 908
* 1436 1
+ 495 1437
= 1435 1438
+ 500 1428
+ 908 667
* 1441 1
+ 503 1442
= 1440 1443
imp 1439 1444
all 1445
all 1446
all 1447
all 1448
+ 384 908
* 1450 1
+ 491 1451
+ 650 1256
* 1453 1
+ 495 1454
= 1452 1455
+ 908 384
* 1457 1
+ 500 1458
+ 1256 650
* 1460 1
+ 503 1461
= 1459 1462
imp 1456 1463
all 1464
all 1465
all 1466
all 1467
all 1468
+ 384 1256
* 1470 1
+ 491 1471
+ 458 1272
* 1473 1
+ 495 1474
= 1472 1475
+ 1256 384
* 1477 1
+ 500 1478
+ 1272 458
* 1480 1
+ 503 1481
= 1479 1482
imp 1476 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
+ 458 1290
* 1491 1
+ 495 1492
= 494 1493
+ 1290 458
* 1495 1
+ 503 1496
= 502 1497
imp 1494 1498
all 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
spec 516 416 1164
spec 1506 445 1507
spec 1490 437 1508
spec 1469 356 1509
spec 1449 273 1510
spec 1434 240 1511
spec 1420 104 1512
spec 1399 17 1513
spec 1378 1 1514
mp 1367 1515 1164
mp 457 1357 1516
intro 1517
intro 1518
intro 1519
intro 1520
intro 1521
intro 1522
intro 1523
intro 1524
gen 1525
gen 1526
gen 1527
gen 1528
gen 1529
gen 1530
gen 1531
gen 1532
gen 1533
gen 1534
gen 1535
gen 1536
gen 1537
gen 1538
gen 1539
intro 1540
+ 362 358
* 1542 5
+ 451 1543
= 1544 1
+ 358 362
* 1546 5
+ 1363 1547
= 1548 1
* 119 1358
+ 364 357
* 1551 5
+ 1550 1552
= 1553 1
* 5 361
* 1 1555
* 17 273
* 1 1557
* 5 1358
+ 1558 1559
+ 1556 1560
* 119 443
+ 357 364
* 1563 5
+ 1562 1564
= 1 1565
= 1565 1
+ 1556 1558
+ 1559 1568
* 17 1368
* 17 356
* 5 1571
* 104 363
* 5 1573
+ 1572 1574
+ 1570 1575
= 1576 1
+ 1559 1558
+ 1556 1578
+ 1570 1574
+ 1572 1580
+ 1572 1
= 1581 1582
+ 1570 1
+ 1 1570
= 1584 1585
spec 15 1559 1164
spec 1586 1558 1587
refl 1579
law 1589
subst 1583 1578 1560 1588 1590
+ 1570 1582
+ 1572 1584
= 1592 1593
* 119 240
* 104 1595
+ 1596 8
+ 1596 1
+ 5 1598
= 1597 1599
all 1600
spec 34 1559 1164
spec 1601 1556 1602
spec 1594 1558 1603
subst 1577 1579 1561 1591 1604
+ 1559 505
+ 1570 1564
= 1607 1584
= 1564 1
+ 1555 1557
* 1610 1
+ 1571 1573
* 1612 5
= 1613 1
* 1555 1
* 1557 1
+ 1615 1616
* 1571 5
* 1573 5
+ 1618 1619
= 1620 1
+ 1556 1616
+ 1572 1619
= 1623 1582
= 1619 1
* 1 273
* 17 1626
* 5 363
* 104 1628
= 1629 1
* 1 17
* 1631 273
* 5 104
* 1633 1
* 5 319
= 1634 1635
spec 83 1 1164
spec 82 17 1637
spec 1636 273 1638
* 67 273
* 140 363
* 1 363
= 1641 1642
* 1 104
= 319 1644
spec 63 17 1164
spec 1645 1 1646
refl 1640
law 1648
subst 1643 67 1631 1647 1649
= 1 1641
* 140 1
* 104 56
= 1652 1653
* 244 1
* 119 56
= 1655 1656
all 1657
spec 83 17 1164
spec 1658 1 1659
spec 1654 273 1660
subst 1651 1640 1627 1661 1649
subst 1630 1640 1632 1650 1662
subst 1630 1632 1558 1639 1663
* 273 1
* 17 1665
* 104 383
= 1667 319
* 363 1
= 1669 1642
spec 63 273 1164
spec 1670 1 1671
refl 1666
law 1673
subst 1668 1665 1626 1672 1674
* 1573 1
* 104 1669
= 1676 1677
spec 1658 273 1659
spec 1678 1 1679
subst 1625 1666 1627 1675 1680
subst 1625 1627 1558 1664 1681
refl 1622
law 1683
subst 1624 1616 1558 1682 1684
+ 1 1619
= 1620 1686
= 1618 1
* 1 361
* 5 1689
* 5 356
* 17 1691
= 1692 1
* 61 361
* 490 1
* 5 67
= 1695 1696
spec 82 5 1637
spec 1697 361 1698
* 56 361
* 66 356
* 1 356
= 1701 1702
= 67 1631
spec 63 5 1164
spec 1704 1 1705
refl 1700
law 1707
subst 1703 56 61 1706 1708
= 1 1701
all 1654
spec 83 5 1164
spec 1711 1 1712
spec 81 361 1713
subst 1710 1700 1690 1714 1708
subst 1693 1700 1694 1709 1715
subst 1693 1694 1556 1699 1716
* 361 1
* 5 1718
* 17 370
= 1720 67
* 356 1
= 1722 1702
spec 63 361 1164
spec 1723 1 1724
refl 1719
law 1726
subst 1721 1718 1689 1725 1727
* 1571 1
* 17 1722
= 1729 1730
spec 1711 361 1712
spec 1731 1 1732
subst 1688 1719 1690 1728 1733
subst 1688 1690 1556 1717 1734
refl 1617
law 1736
subst 1687 1615 1556 1735 1737
subst 1621 1622 1568 1685 1738
* 1612 1
+ 1729 1676
= 1740 1741
* 104 437
+ 1743 5
* 1744 1
* 1743 1
+ 1746 56
= 1745 1747
all 1748
spec 77 1555 1164
spec 1749 1557 1750
spec 1742 1 1751
subst 1614 1617 1568 1739 1752
= 1564 61
= 1563 1
+ 1555 458
+ 1571 364
+ 1571 1
= 1757 1758
spec 1670 17 1671
refl 1756
law 1761
subst 1759 458 1557 1760 1762
+ 1 364
= 1563 1764
spec 1723 5 1724
refl 504
law 1767
subst 1765 379 1555 1766 1768
subst 1755 1756 1610 1763 1769
refl 505
law 1771
subst 1754 504 1610 1770 1772
subst 1609 1611 1568 1753 1773
refl 1606
law 1775
subst 1608 505 1568 1774 1776
+ 1 1564
= 1565 1778
= 1562 1
= 1550 1
* 5 443
* 17 380
= 1783 67
* 1 119
= 317 1785
spec 63 104 1164
spec 1786 17 1787
refl 1782
law 1789
subst 1784 443 1358 1788 1790
* 1633 17
* 1186 1
* 17 317
= 1793 1794
spec 1711 104 1712
spec 1795 17 1796
* 140 17
* 138 104
= 1799 1644
spec 1786 5 1787
refl 1798
law 1802
subst 1800 140 1633 1801 1803
= 1 1799
* 138 1
* 119 67
= 1806 1807
* 241 1
* 240 56
= 1809 1810
all 1811
spec 83 104 1164
spec 1812 5 1813
spec 1808 17 1814
subst 1805 1798 495 1815 1803
subst 1781 1798 1792 1804 1816
subst 1781 1792 1782 1797 1817
subst 1781 1782 1559 1791 1818
= 1562 317
spec 1645 5 1646
refl 503
law 1822
subst 1820 66 490 1821 1823
subst 1780 495 1559 1819 1824
refl 506
law 1826
subst 1779 503 1559 1825 1827
subst 1567 1606 1569 1777 1828
subst 1567 1569 1561 1605 1829
subst 1566 506 1561 1830 1827
+ 1559 497
+ 1570 1552
= 1833 1584
= 1552 1
= 1552 61
= 1551 1
+ 1557 1555
+ 1573 1
+ 1 1573
= 1839 1840
spec 15 1557 1164
spec 1841 1555 1842
+ 1557 379
+ 1573 357
= 1845 1839
refl 1844
law 1847
subst 1846 379 1555 1766 1848
+ 1 357
= 1551 1850
refl 496
law 1852
subst 1851 458 1557 1760 1853
subst 1837 1844 1838 1849 1854
subst 1837 1838 1610 1843 1855
refl 497
law 1857
subst 1836 496 1610 1856 1858
subst 1835 1611 1568 1753 1859
refl 1832
law 1861
subst 1834 497 1568 1860 1862
+ 1 1552
= 1553 1864
refl 498
law 1866
subst 1865 495 1559 1819 1867
subst 1554 1832 1569 1863 1868
subst 1554 1569 1561 1605 1869
subst 1554 1561 506 1831 1870
subst 1549 498 506 1871 1164
* 1 1628
* 17 240
* 1 1874
* 5 1186
+ 1875 1876
+ 1873 1877
= 1 1548
+ 1873 1875
+ 1876 1880
* 17 1196
* 17 361
* 5 1883
* 104 273
* 5 1885
+ 1884 1886
+ 1882 1887
= 1888 1
+ 1876 1875
+ 1873 1890
+ 1882 1886
+ 1884 1892
+ 1884 1
= 1893 1894
+ 1882 1
+ 1 1882
= 1896 1897
spec 15 1876 1164
spec 1898 1875 1899
refl 1891
law 1901
subst 1895 1890 1877 1900 1902
+ 1882 1894
+ 1884 1896
= 1904 1905
* 119 273
* 104 1907
+ 1908 8
+ 1908 1
+ 5 1910
= 1909 1911
all 1912
spec 34 1876 1164
spec 1913 1873 1914
spec 1906 1875 1915
subst 1889 1891 1878 1903 1916
+ 1876 493
+ 1882 1547
= 1919 1896
= 1547 1
+ 1628 1874
* 1922 1
+ 1883 1885
* 1924 5
= 1925 1
* 1628 1
* 1874 1
+ 1927 1928
* 1883 5
* 1885 5
+ 1930 1931
= 1932 1
+ 1873 1928
+ 1884 1931
= 1935 1894
= 1931 1
* 1 240
* 17 1938
* 104 1212
= 1940 1
* 1631 240
spec 1636 240 1638
* 67 240
* 140 273
= 1945 1626
refl 1944
law 1947
subst 1946 67 1631 1647 1948
= 1 1945
spec 1654 240 1660
subst 1950 1944 1939 1951 1948
subst 1941 1944 1942 1949 1952
subst 1941 1942 1875 1943 1953
* 240 1
* 17 1955
* 104 374
= 1957 319
= 1665 1626
spec 63 240 1164
spec 1959 1 1960
refl 1956
law 1962
subst 1958 1955 1938 1961 1963
* 1885 1
* 104 1665
= 1965 1966
spec 1658 240 1659
spec 1967 1 1968
subst 1937 1956 1939 1964 1969
subst 1937 1939 1875 1954 1970
refl 1934
law 1972
subst 1936 1928 1875 1971 1973
+ 1 1931
= 1932 1975
= 1930 1
* 5 1642
* 17 1555
= 1979 1
* 61 363
spec 1697 363 1698
* 56 363
* 66 361
= 1984 1689
refl 1983
law 1986
subst 1985 56 61 1706 1987
= 1 1984
spec 81 363 1713
subst 1989 1983 1978 1990 1987
subst 1980 1983 1981 1988 1991
subst 1980 1981 1873 1982 1992
* 5 1669
* 17 379
= 1995 67
= 1718 1689
spec 63 363 1164
spec 1997 1 1998
refl 1994
law 2000
subst 1996 1669 1642 1999 2001
* 1883 1
* 17 1718
= 2003 2004
spec 1711 363 1712
spec 2005 1 2006
subst 1977 1994 1978 2002 2007
subst 1977 1978 1873 1993 2008
refl 1929
law 2010
subst 1976 1927 1873 2009 2011
subst 1933 1934 1880 1974 2012
* 1924 1
+ 2003 1965
= 2014 2015
* 104 356
+ 2017 5
* 2018 1
* 2017 1
+ 2020 56
= 2019 2021
all 2022
spec 77 1628 1164
spec 2023 1874 2024
spec 2016 1 2025
subst 1926 1929 1880 2013 2026
= 1547 61
= 1546 1
+ 1874 1628
+ 1885 1
+ 1 1885
= 2031 2032
spec 15 1874 1164
spec 2033 1628 2034
+ 1874 383
+ 1885 362
= 2037 2031
spec 1997 5 1998
refl 2036
law 2040
subst 2038 383 1628 2039 2041
+ 1 362
= 1546 2043
spec 1959 17 1960
refl 492
law 2046
subst 2044 384 1874 2045 2047
subst 2029 2036 2030 2042 2048
subst 2029 2030 1922 2035 2049
refl 493
law 2051
subst 2028 492 1922 2050 2052
subst 1921 1923 1880 2027 2053
refl 1918
law 2055
subst 1920 493 1880 2054 2056
+ 1 1547
= 1548 2058
= 1363 1
* 5 138
* 17 371
= 2062 67
= 1955 1938
spec 63 119 1164
spec 2064 17 2065
refl 2061
law 2067
subst 2063 138 1186 2066 2068
* 5 119
* 2070 17
= 1928 1956
spec 1711 119 1712
spec 2072 17 2073
* 244 17
* 384 104
= 2076 1644
spec 2064 5 2065
refl 2075
law 2079
subst 2077 244 2070 2078 2080
= 1 2076
* 384 1
* 240 67
= 2083 2084
* 374 1
* 273 56
= 2086 2087
all 2088
spec 83 119 1164
spec 2089 5 2090
spec 2085 17 2091
subst 2082 2075 491 2092 2080
subst 2060 2075 2071 2081 2093
subst 2060 2071 2061 2074 2094
subst 2060 2061 1876 2069 2095
refl 494
law 2097
subst 2059 491 1876 2096 2098
subst 1549 1918 1881 2057 2099
subst 1549 1881 1878 1917 2100
subst 1879 494 1878 2101 2098
+ 1876 501
+ 1882 1543
= 2104 1896
= 1543 1
= 1543 61
= 1542 1
+ 1628 384
+ 1883 358
+ 1883 1
= 2110 2111
refl 2109
law 2113
subst 2112 384 1874 2045 2114
+ 1 358
= 1542 2116
refl 385
law 2118
subst 2117 383 1628 2039 2119
subst 2108 2109 1922 2115 2120
refl 501
law 2122
subst 2107 385 1922 2121 2123
subst 2106 1923 1880 2027 2124
refl 2103
law 2126
subst 2105 501 1880 2125 2127
+ 1 1543
= 1544 2129
= 451 1
= 451 1955
refl 500
law 2133
subst 2132 66 490 1821 2134
subst 2131 491 1876 2096 2135
refl 502
law 2137
subst 2130 500 1876 2136 2138
subst 1545 2103 1881 2128 2139
subst 1545 1881 1878 1917 2140
subst 1545 1878 494 2102 2141
subst 1545 494 506 1872 2142
intro 2143
gen 2144
gen 2145
gen 2146
gen 2147
gen 2148
gen 2149
gen 2150
gen 2151
gen 2152
mp 517 1541 2153
intro 2154
* 605 104
* 370 2156
* 458 2156
+ 2157 2158
+ 2159 1
* 379 2156
* 461 2156
+ 2161 2162
= 2160 2163
imp 2164 86
all 2165
imp 2166 86
= 218 2156
imp 2168 86
all 2169
imp 2170 86
* 675 5
* 364 5
+ 2172 2173
+ 2174 1
* 357 5
* 562 5
+ 2176 2177
= 2175 2178
imp 2179 86
all 2180
imp 2181 86
+ 675 364
+ 2183 1
+ 357 562
= 2184 2185
imp 2186 86
all 2187
imp 2188 86
imp 2182 2189
imp 239 2190
* 380 17
* 445 104
* 2193 5
+ 2194 66
+ 2195 1
* 453 5
* 431 5
+ 2197 2198
= 2196 2199
imp 2200 86
all 2201
imp 2202 86
+ 2193 17
+ 2204 1
+ 453 431
= 2205 2206
imp 2207 86
all 2208
imp 2209 86
imp 2203 2210
imp 239 2211
all 2212
* 416 119
* 2214 5
+ 2215 66
+ 2216 1
* 554 5
+ 2218 140
= 2217 2219
imp 2220 86
all 2221
imp 2222 86
+ 2214 17
+ 2224 1
+ 554 104
= 2225 2226
imp 2227 86
all 2228
imp 2229 86
imp 2223 2230
imp 239 2231
all 2232
all 2233
* 423 5
+ 2235 66
+ 2236 1
= 2237 245
imp 2238 86
all 2239
imp 2240 86
+ 423 17
+ 2242 1
= 2243 252
imp 2244 86
all 2245
imp 2246 86
imp 2241 2247
imp 239 2248
all 2249
all 2250
all 2251
spec 262 1718 1164
spec 2252 1669 2253
spec 2234 374 2254
spec 2213 241 2255
spec 2191 2192 2256
= 218 605
imp 2258 86
all 2259
imp 2260 86
* 273 240
= 218 2262
imp 2263 86
all 2264
imp 2265 86
* 2262 5
= 218 2267
imp 2268 86
all 2269
imp 2270 86
imp 239 2271
imp 2266 2272
spec 270 380 1164
spec 2273 17 2274
= 218 374
imp 2276 86
all 2277
imp 2278 86
imp 239 2279
imp 521 2280
spec 270 119 1164
spec 2281 104 2282
mp 405 2283 1164
mp 409 2284 1164
mp 2261 2275 2285
mp 413 2286 1164
mp 2171 2257 2287
* 549 240
* 2289 66
+ 2157 2290
+ 2291 1
* 555 240
* 2293 66
+ 2161 2294
= 2292 2295
imp 2296 86
all 2297
imp 2298 86
* 454 119
* 2300 56
* 241 2192
+ 2301 2302
* 448 119
* 2304 56
* 374 2192
+ 2305 2306
= 2303 2307
+ 2294 1
+ 2290 2162
= 2309 2310
* 2262 119
* 675 2312
* 608 273
* 2314 443
+ 2313 2315
+ 2316 1
* 357 2312
* 612 273
* 2319 443
+ 2318 2320
= 2317 2321
imp 2322 86
all 2323
imp 2324 86
+ 2313 5
+ 2326 1
* 562 2312
+ 2318 2328
= 2327 2329
imp 2330 86
all 2331
imp 2332 86
imp 2325 2333
imp 2311 2334
+ 2320 1
+ 2315 5
= 2336 2337
* 363 273
* 2339 240
* 2193 2340
* 420 240
+ 2342 600
* 2343 363
* 2344 380
+ 2341 2345
+ 2346 1
* 453 2340
+ 527 524
* 2349 363
* 2350 380
+ 2348 2351
= 2347 2352
imp 2353 86
all 2354
imp 2355 86
+ 2341 5
+ 2357 1
+ 2348 17
= 2358 2359
imp 2360 86
all 2361
imp 2362 86
imp 2356 2363
imp 2338 2364
all 2365
+ 2351 1
= 2367 18
* 361 363
* 2369 273
* 2214 2370
+ 2371 104
+ 2372 1
* 554 2370
+ 585 582
* 2375 361
* 2376 605
+ 2374 2377
= 2373 2378
imp 2379 86
all 2380
imp 2381 86
+ 2371 5
+ 2383 1
+ 2374 17
= 2384 2385
imp 2386 86
all 2387
imp 2388 86
imp 2382 2389
imp 2368 2390
all 2391
all 2392
* 356 361
* 2394 363
* 423 2395
+ 2396 104
+ 2397 1
* 417 2395
+ 2399 119
= 2398 2400
imp 2401 86
all 2402
imp 2403 86
+ 2396 5
+ 2405 1
+ 2399 17
= 2406 2407
imp 2408 86
all 2409
imp 2410 86
imp 2404 2411
imp 272 2412
all 2413
all 2414
all 2415
* 437 356
* 2417 361
* 528 2418
+ 2419 104
+ 2420 1
= 2421 276
imp 2422 86
all 2423
imp 2424 86
+ 2419 5
+ 2426 1
= 2427 250
imp 2428 86
all 2429
imp 2430 86
imp 2425 2431
imp 272 2432
all 2433
all 2434
all 2435
all 2436
* 1669 2192
* 1718 2192
spec 293 2439 1164
spec 2437 2438 2440
spec 2416 2301 2441
spec 2393 2305 2442
spec 2366 2306 2443
spec 2335 2302 2444
* 455 244
+ 2446 2302
* 449 244
+ 2448 2306
= 2447 2449
+ 2301 2448
+ 2305 2446
= 2451 2452
* 549 5
* 2454 384
+ 2294 2455
* 555 5
* 2457 384
+ 2290 2458
= 2456 2459
+ 2458 1
+ 2455 2162
= 2461 2462
imp 2463 2311
imp 2460 2464
* 608 17
* 2466 358
+ 2320 2467
* 612 17
* 2469 358
+ 2315 2470
= 2468 2471
+ 2470 1
+ 2467 5
= 2473 2474
imp 2475 2338
imp 2472 2476
all 2477
+ 2351 17
* 2349 104
* 363 119
* 2480 2481
+ 2345 2482
= 2479 2483
+ 2482 1
= 2485 18
+ 2345 5
= 2367 2487
imp 2486 2488
imp 2484 2489
all 2490
all 2491
+ 2377 17
* 414 273
+ 2494 657
* 2495 361
* 2496 605
+ 2497 104
= 2493 2498
+ 2377 1
+ 2497 5
= 2500 2501
imp 272 2502
imp 2499 2503
all 2504
all 2505
all 2506
+ 642 639
* 2508 356
* 2509 2262
+ 2510 17
= 2511 252
+ 2510 1
= 2513 297
imp 272 2514
imp 2512 2515
all 2516
all 2517
all 2518
all 2519
spec 305 2301 1164
spec 2520 2305 2521
spec 2507 2446 2522
spec 2492 2448 2523
spec 2478 2306 2524
spec 2465 2302 2525
= 2456 1
* 119 445
* 17 2528
* 5 2529
* 1 2530
* 119 416
* 17 2532
* 5 2533
* 1 2534
* 119 356
* 104 2536
* 5 2537
* 1 2538
* 119 437
* 104 2540
* 5 2541
* 1 2542
+ 2539 2543
+ 2535 2544
+ 2531 2545
= 1 2459
= 2459 1
+ 2531 2539
+ 2535 2543
+ 2549 2550
* 240 416
* 104 2552
* 17 2553
* 5 2554
* 240 437
* 119 2556
* 17 2557
* 5 2558
+ 2555 2559
* 240 422
* 104 2561
* 17 2562
* 5 2563
* 240 445
* 119 2565
* 17 2566
* 5 2567
+ 2564 2568
+ 2560 2569
= 2570 1
+ 2539 2550
+ 2531 2572
+ 2559 2569
+ 2555 2574
+ 2555 1
= 2575 2576
+ 2564 1
+ 2559 2578
+ 2559 1
+ 2564 2580
= 2579 2581
* 273 445
* 240 2583
* 104 2584
* 17 2585
+ 2586 8
+ 2586 1
+ 5 2588
= 2587 2589
all 2590
spec 34 2539 1164
spec 2591 2535 2592
spec 2582 2543 2593
refl 2573
law 2595
subst 2577 2572 2545 2594 2596
+ 2560 1
+ 2555 2580
= 2598 2599
* 273 422
* 119 2601
* 104 2602
* 17 2603
+ 2604 5
+ 2605 1
+ 2604 8
= 2606 2607
all 2608
spec 23 2531 1164
spec 2609 2539 2610
spec 2600 2550 2611
subst 2571 2573 2546 2597 2612
+ 2549 2446
+ 2560 2458
= 2615 2598
= 2458 1
* 17 416
* 1 2618
* 1 1743
+ 2619 2620
* 2621 2070
* 104 422
* 5 2623
* 5 2528
+ 2624 2625
* 2626 1874
= 2627 1
* 2619 2070
* 2620 2070
+ 2629 2630
* 2624 1874
* 2625 1874
+ 2632 2633
= 2634 1
+ 2535 2630
+ 2564 2633
= 2637 2578
= 2633 1
* 1743 2070
* 1 2640
* 2528 1874
* 5 2642
= 2643 56
= 2642 1
* 5 2540
* 104 2646
* 17 2565
* 119 2648
= 2649 1
* 1633 2540
spec 1795 2540 1796
* 140 2540
* 138 2565
* 1 2565
= 2654 2655
refl 2653
law 2657
subst 2656 140 1633 1801 2658
= 1 2654
spec 1808 2540 1814
subst 2660 2653 2647 2661 2658
subst 2650 2653 2651 2659 2662
subst 2650 2651 2542 2652 2663
* 437 2070
* 104 2665
* 445 1874
* 119 2667
= 2668 317
= 2667 1
* 5 438
* 17 542
= 2672 67
* 445 1
* 1 445
= 2674 2675
spec 63 437 1164
spec 2676 119 2677
refl 2671
law 2679
subst 2673 438 2540 2678 2680
* 5 437
* 2682 119
* 17 445
* 2684 1
* 17 2674
= 2685 2686
spec 1711 437 1712
spec 2687 119 2688
* 559 119
* 446 240
= 2691 1938
spec 2676 5 2677
refl 2690
law 2694
subst 2692 559 2682 2693 2695
= 1 2691
* 446 1
* 445 67
= 2698 2699
* 672 1
* 416 56
= 2701 2702
all 2703
spec 83 437 1164
spec 2704 5 2705
spec 2700 119 2706
subst 2697 2690 2665 2707 2695
subst 2670 2690 2683 2696 2708
subst 2670 2683 2671 2689 2709
subst 2670 2671 2646 2681 2710
refl 2666
law 2712
subst 2669 2665 2646 2711 2713
* 2528 1
* 119 2674
= 2715 2716
spec 1812 437 1813
spec 2717 2070 2718
subst 2645 2666 2647 2714 2719
subst 2645 2647 2542 2664 2720
refl 2641
law 2722
subst 2644 2640 2542 2721 2723
* 2625 1
* 5 2715
= 2725 2726
spec 82 1743 1637
spec 2727 2070 2728
subst 2639 2641 2543 2724 2729
refl 2636
law 2731
subst 2638 2630 2543 2730 2732
+ 1 2633
= 2634 2734
= 2632 1
* 2618 2070
* 1 2737
* 2623 1874
* 5 2739
= 2740 56
= 2739 1
* 5 2532
* 17 2743
* 17 2561
* 104 2745
= 2746 1
* 490 2532
* 1358 1
* 17 319
= 2749 2750
spec 1711 17 1712
spec 2751 2532 2752
* 66 2532
* 443 2561
* 1 2561
= 2755 2756
refl 2754
law 2758
subst 2757 66 490 1821 2759
= 1 2755
* 443 1
* 104 67
= 2762 2763
spec 1658 5 1659
spec 2764 2532 2765
subst 2761 2754 2744 2766 2759
subst 2747 2754 2748 2760 2767
subst 2747 2748 2534 2753 2768
* 416 2070
* 17 2770
* 422 1874
* 104 2772
= 2773 319
= 2772 1
* 5 2214
* 17 423
= 2777 67
* 422 1
* 1 422
= 2779 2780
spec 63 416 1164
spec 2781 119 2782
refl 2776
law 2784
subst 2778 2214 2532 2783 2785
* 5 416
* 2787 119
* 17 422
* 2789 1
* 17 2779
= 2790 2791
spec 1711 416 1712
spec 2792 119 2793
* 672 119
* 430 240
= 2796 1938
spec 2781 5 2782
refl 2795
law 2799
subst 2797 672 2787 2798 2800
= 1 2796
* 430 1
* 422 67
= 2803 2804
* 774 1
* 420 56
= 2806 2807
all 2808
spec 83 416 1164
spec 2809 5 2810
spec 2805 119 2811
subst 2802 2795 2770 2812 2800
subst 2775 2795 2788 2801 2813
subst 2775 2788 2776 2794 2814
subst 2775 2776 2743 2786 2815
refl 2771
law 2817
subst 2774 2770 2743 2816 2818
* 2623 1
* 104 2779
= 2820 2821
spec 1658 416 1659
spec 2822 2070 2823
subst 2742 2771 2744 2819 2824
subst 2742 2744 2534 2769 2825
refl 2738
law 2827
subst 2741 2737 2534 2826 2828
* 2624 1
* 5 2820
= 2830 2831
spec 82 2618 1637
spec 2832 2070 2833
subst 2736 2738 2535 2829 2834
refl 2631
law 2836
subst 2735 2629 2535 2835 2837
subst 2635 2636 2550 2733 2838
* 2626 1
+ 2830 2725
= 2840 2841
* 119 420
* 17 2843
+ 2844 5
* 2845 1
* 2844 1
+ 2847 56
= 2846 2848
all 2849
spec 77 2619 1164
spec 2850 2620 2851
spec 2842 2070 2852
subst 2628 2631 2550 2839 2853
* 2621 244
* 2626 384
= 2856 2840
refl 2855
law 2858
subst 2857 244 2070 2078 2859
* 1 384
= 2458 2861
= 2457 1
+ 2618 1743
* 2864 1
+ 2623 2528
* 2866 5
= 2867 1
* 2618 1
+ 2869 1746
* 2623 5
* 2528 5
+ 2871 2872
= 2873 1
+ 2619 1746
+ 2624 2872
+ 2624 1
= 2876 2877
= 2872 1
* 1 437
* 104 2880
* 5 445
* 119 2882
= 2883 1
* 1644 437
* 2070 1
* 5 317
= 2886 2887
spec 82 104 1637
spec 2888 437 2889
* 319 437
* 244 445
= 2892 2675
spec 1786 1 1787
refl 2891
law 2895
subst 2893 319 1644 2894 2896
= 1 2892
spec 1812 1 1813
spec 1657 437 2899
subst 2898 2891 2881 2900 2896
subst 2884 2891 2885 2897 2901
subst 2884 2885 2620 2890 2902
* 437 1
* 104 2904
* 119 616
= 2906 317
spec 2676 1 2677
refl 2905
law 2909
subst 2907 2904 2880 2908 2910
spec 2717 1 2718
subst 2879 2905 2881 2911 2912
subst 2879 2881 2620 2903 2913
refl 2875
law 2915
subst 2878 1746 2620 2914 2916
+ 1 2872
= 2873 2918
= 2871 1
* 1 416
* 17 2921
* 5 422
* 104 2923
= 2924 1
* 1631 416
spec 1636 416 1638
* 67 416
* 140 422
= 2929 2780
refl 2928
law 2931
subst 2930 67 1631 1647 2932
= 1 2929
spec 1654 416 1660
subst 2934 2928 2922 2935 2932
subst 2925 2928 2926 2933 2936
subst 2925 2926 2619 2927 2937
* 416 1
* 17 2939
* 104 728
= 2941 319
spec 2781 1 2782
refl 2940
law 2944
subst 2942 2939 2921 2943 2945
spec 2822 1 2823
subst 2920 2940 2922 2946 2947
subst 2920 2922 2619 2938 2948
refl 2870
law 2950
subst 2919 2869 2619 2949 2951
subst 2874 2875 2621 2917 2952
* 2866 1
+ 2820 2715
= 2954 2955
+ 2843 5
* 2957 1
* 2843 1
+ 2959 56
= 2958 2960
all 2961
spec 77 2618 1164
spec 2962 1743 2963
spec 2956 1 2964
subst 2868 2870 2621 2953 2965
= 2457 61
= 555 1
+ 2618 453
+ 2623 554
+ 2623 1
= 2970 2971
spec 2676 104 2677
refl 2969
law 2974
subst 2972 453 1743 2973 2975
+ 1 554
= 555 2977
spec 2781 17 2782
refl 454
law 2980
subst 2978 452 2618 2979 2981
subst 2968 2969 2864 2976 2982
refl 455
law 2984
subst 2967 454 2864 2983 2985
subst 2863 2865 2621 2966 2986
refl 2446
law 2988
subst 2862 455 2621 2987 2989
subst 2617 2855 2622 2860 2990
subst 2617 2622 2550 2854 2991
refl 2614
law 2993
subst 2616 2446 2550 2992 2994
+ 1 2458
= 2459 2996
= 2290 1
+ 2529 2537
* 2999 61
+ 2553 2557
* 3001 490
= 3002 1
* 2529 61
* 2537 61
+ 3004 3005
* 2553 490
* 2557 490
+ 3007 3008
= 3009 1
+ 2531 3005
+ 2555 3008
= 3012 2576
= 3008 1
* 5 2536
* 1 3015
* 104 3016
* 17 2556
* 5 3018
* 119 3019
= 3020 1
* 104 3015
* 1 3022
* 119 3018
* 5 3024
= 3025 56
= 3024 1
* 1633 2536
spec 1795 2536 1796
* 140 2536
* 138 2556
* 1 2556
= 3031 3032
refl 3030
law 3034
subst 3033 140 1633 1801 3035
= 1 3031
spec 1808 2536 1814
subst 3037 3030 3022 3038 3035
subst 3027 3030 3028 3036 3039
subst 3027 3028 2538 3029 3040
refl 3023
law 3042
subst 3026 3022 2538 3041 3043
* 1644 3015
spec 2888 3015 2889
* 319 3015
* 244 3018
* 1 3018
= 3048 3049
refl 3047
law 3051
subst 3050 319 1644 2894 3052
= 1 3048
spec 1657 3015 2899
subst 3054 3047 3017 3055 3052
subst 3021 3047 3045 3053 3056
subst 3021 3045 3023 3046 3057
subst 3021 3023 2539 3044 3058
* 2536 61
* 104 3060
* 2556 490
* 119 3062
= 3063 317
= 3062 1
* 1 1691
* 119 3066
* 17 437
* 5 3068
* 240 3069
= 3070 1
* 119 1691
* 1 3072
* 240 3068
* 5 3074
= 3075 56
= 3074 1
* 2070 356
spec 2072 356 2073
* 244 356
* 384 437
= 3081 2880
refl 3080
law 3083
subst 3082 244 2070 2078 3084
= 1 3081
spec 2085 356 2091
subst 3086 3080 3072 3087 3084
subst 3077 3080 3078 3085 3088
subst 3077 3078 3015 3079 3089
refl 3073
law 3091
subst 3076 3072 3015 3090 3092
* 1785 1691
* 1379 1
* 5 1955
= 3095 3096
spec 82 119 1637
spec 3097 1691 3098
* 317 1691
* 241 3068
* 1 3068
= 3101 3102
spec 2064 1 2065
refl 3100
law 3105
subst 3103 317 1785 3104 3106
= 1 3101
spec 2089 1 2090
spec 1811 1691 3109
subst 3108 3100 3067 3110 3106
subst 3071 3100 3094 3107 3111
subst 3071 3094 3073 3099 3112
subst 3071 3073 3016 3093 3113
* 356 61
* 119 3115
* 240 1237
= 3117 1955
= 1237 1
* 1 370
* 5 675
= 3121 56
= 2904 2880
spec 63 356 1164
spec 3123 5 3124
refl 3120
law 3126
subst 3122 370 1691 3125 3127
* 1702 5
* 2682 1
* 5 2904
= 3130 3131
spec 82 356 1637
spec 3132 5 3133
* 1722 5
* 559 17
= 3136 1631
spec 3123 1 3124
refl 3135
law 3139
subst 3137 1722 1702 3138 3140
= 1 3136
* 559 1
* 437 56
= 3143 3144
* 616 1
* 445 56
= 3146 3147
all 3148
spec 83 356 1164
spec 3149 1 3150
spec 3145 5 3151
subst 3142 3135 3115 3152 3140
subst 3119 3135 3129 3141 3153
subst 3119 3129 3120 3134 3154
subst 3119 3120 3066 3128 3155
refl 3116
law 3157
subst 3118 3115 3066 3156 3158
* 2556 1
* 240 2904
= 3160 3161
spec 2089 356 2090
spec 3162 61 3163
subst 3065 3116 3067 3159 3164
subst 3065 3067 3016 3114 3165
refl 3061
law 3167
subst 3064 3060 3016 3166 3168
* 2557 1
* 119 3160
= 3170 3171
spec 1812 2536 1813
spec 3172 61 3173
subst 3014 3061 3017 3169 3174
subst 3014 3017 2539 3059 3175
refl 3011
law 3177
subst 3013 3005 2539 3176 3178
+ 1 3008
= 3009 3180
= 3007 1
* 1 2625
* 17 3183
* 17 2552
* 5 3185
* 104 3186
= 3187 1
* 17 2625
* 1 3189
* 104 3185
* 5 3191
= 3192 56
= 3191 1
* 490 2528
spec 2751 2528 2752
* 66 2528
* 443 2552
* 1 2552
= 3198 3199
refl 3197
law 3201
subst 3200 66 490 1821 3202
= 1 3198
spec 2764 2528 2765
subst 3204 3197 3189 3205 3202
subst 3194 3197 3195 3203 3206
subst 3194 3195 2530 3196 3207
refl 3190
law 3209
subst 3193 3189 2530 3208 3210
* 1631 2625
spec 1636 2625 1638
* 67 2625
* 140 3185
* 1 3185
= 3215 3216
refl 3214
law 3218
subst 3217 67 1631 1647 3219
= 1 3215
spec 1654 2625 1660
subst 3221 3214 3184 3222 3219
subst 3188 3214 3212 3220 3223
subst 3188 3212 3190 3213 3224
subst 3188 3190 2531 3211 3225
* 2528 61
* 17 3227
* 2552 490
* 104 3229
= 3230 319
= 3229 1
* 1 2882
* 119 3233
* 5 2618
* 240 3235
= 3236 1
* 1 2883
* 240 2618
* 5 3239
= 3240 56
= 3239 1
* 2070 445
spec 2072 445 2073
* 384 416
= 3245 2921
refl 2892
law 3247
subst 3246 244 2070 2078 3248
= 1 3245
spec 2085 445 2091
subst 3250 2892 2883 3251 3248
subst 3242 2892 3243 3249 3252
subst 3242 3243 2625 3244 3253
refl 3238
law 3255
subst 3241 2883 2625 3254 3256
* 1785 2882
spec 3097 2882 3098
* 317 2882
* 241 2618
= 3261 2619
refl 3260
law 3263
subst 3262 317 1785 3104 3264
= 1 3261
spec 1811 2882 3109
subst 3266 3260 3234 3267 3264
subst 3237 3260 3258 3265 3268
subst 3237 3258 3238 3259 3269
subst 3237 3238 3183 3257 3270
* 445 61
* 119 3272
* 240 1254
= 3274 1955
= 1254 1
* 1 616
* 5 452
= 3278 56
= 2939 2921
spec 63 445 1164
spec 3280 5 3281
refl 3277
law 3283
subst 3279 616 2882 3282 3284
* 2675 5
* 2787 1
* 5 2939
= 3287 3288
spec 82 445 1637
spec 3289 5 3290
* 2674 5
* 672 17
= 3293 1631
spec 3280 1 3281
refl 3292
law 3296
subst 3294 2674 2675 3295 3297
= 1 3293
* 728 1
* 422 56
= 3300 3301
all 3302
spec 83 445 1164
spec 3303 1 3304
spec 2703 5 3305
subst 3299 3292 3272 3306 3297
subst 3276 3292 3286 3298 3307
subst 3276 3286 3277 3291 3308
subst 3276 3277 3233 3285 3309
refl 3273
law 3311
subst 3275 3272 3233 3310 3312
* 2552 1
* 240 2939
= 3314 3315
spec 2089 445 2090
spec 3316 61 3317
subst 3232 3273 3234 3313 3318
subst 3232 3234 3183 3271 3319
refl 3228
law 3321
subst 3231 3227 3183 3320 3322
* 2553 1
* 104 3314
= 3324 3325
spec 1658 2528 1659
spec 3326 61 3327
subst 3182 3228 3184 3323 3328
subst 3182 3184 2531 3226 3329
refl 3006
law 3331
subst 3181 3004 2531 3330 3332
subst 3010 3011 2549 3179 3333
* 3001 1
+ 3324 3170
= 3335 3336
+ 2602 5
* 3338 1
* 2602 1
+ 3340 56
= 3339 3341
all 3342
spec 77 2529 1164
spec 3343 2537 3344
spec 3337 61 3345
subst 3003 3006 2549 3334 3346
* 2999 56
* 3001 66
= 3349 3335
refl 3348
law 3351
subst 3350 56 61 1706 3352
* 1 66
= 2290 3354
= 2289 1
+ 2684 2017
* 3357 119
* 104 416
+ 3359 2540
* 3360 240
= 3361 1
* 2684 119
* 2017 119
+ 3363 3364
* 3359 240
* 2540 240
+ 3366 3367
= 3368 1
+ 2529 3364
+ 2553 3367
+ 2553 1
= 3371 3372
= 3367 1
* 104 431
* 119 536
= 3376 317
spec 3123 119 3124
refl 3375
law 3379
subst 3377 431 2536 3378 3380
* 2540 1
* 119 2904
= 3382 3383
spec 1812 356 1813
spec 3384 119 3385
subst 3374 3375 2537 3381 3386
refl 3370
law 3388
subst 3373 3364 2537 3387 3389
+ 1 3367
= 3368 3391
= 3366 1
* 17 554
* 104 417
= 3395 319
spec 3280 119 3281
refl 3394
law 3398
subst 3396 554 2528 3397 3399
* 3359 1
* 104 2939
= 3401 3402
spec 1658 445 1659
spec 3403 119 3404
subst 3393 3394 2529 3400 3405
refl 3365
law 3407
subst 3392 3363 2529 3406 3408
subst 3369 3370 2999 3390 3409
* 3360 1
+ 3401 3382
= 3411 3412
* 119 422
+ 3414 5
* 3415 1
* 3414 1
+ 3417 56
= 3416 3418
all 3419
spec 77 2684 1164
spec 3420 2017 3421
spec 3413 119 3422
subst 3362 3365 2999 3410 3423
= 2289 1938
= 549 1
+ 2684 447
+ 3359 438
+ 3359 1
= 3428 3429
spec 3123 104 3124
refl 3427
law 3432
subst 3430 447 2017 3431 3433
+ 1 438
= 549 3435
spec 3280 17 3281
refl 448
law 3438
subst 3436 446 2684 3437 3439
subst 3426 3427 3357 3434 3440
refl 2304
law 3442
subst 3425 448 3357 3441 3443
subst 3356 3358 2999 3424 3444
refl 2305
law 3446
subst 3355 2304 2999 3445 3447
subst 2998 3348 3000 3353 3448
subst 2998 3000 2549 3347 3449
refl 2452
law 3451
subst 2997 2305 2549 3450 3452
subst 2548 2614 2551 2995 3453
subst 2548 2551 2546 2613 3454
subst 2547 2452 2546 3455 3452
+ 2550 2549
+ 2569 2560
= 3458 1
+ 2531 2544
+ 2535 3460
+ 2564 2576
+ 2555 2578
= 3462 3463
* 273 420
* 119 3465
* 104 3466
* 17 3467
+ 3468 8
+ 3468 1
+ 5 3470
= 3469 3471
all 3472
spec 34 2535 1164
spec 3473 2531 3474
spec 3464 2544 3475
+ 2543 2549
+ 2535 3477
+ 2568 2560
+ 2564 3479
= 3480 2578
= 3479 1
+ 2543 2539
+ 2531 3483
+ 2568 2559
+ 2555 3485
= 3486 2576
+ 2568 1
+ 1 2568
= 3488 3489
spec 15 2543 1164
spec 3490 2539 3491
refl 3484
law 3493
subst 3487 3483 2544 3492 3494
+ 2568 2576
+ 2555 3488
= 3496 3497
* 273 416
* 240 3499
* 104 3500
* 17 3501
+ 3502 8
+ 3502 1
+ 5 3504
= 3503 3505
all 3506
spec 34 2543 1164
spec 3507 2531 3508
spec 3498 2539 3509
subst 3482 3484 3460 3495 3510
refl 3478
law 3512
subst 3481 3477 3460 3511 3513
+ 2569 1
+ 2564 3488
= 3515 3516
+ 3468 5
+ 3518 1
= 3519 3469
all 3520
spec 23 2535 1164
spec 3521 2543 3522
spec 3517 2549 3523
subst 3459 3478 3461 3514 3524
subst 3459 3461 2546 3476 3525
+ 2550 2448
+ 2569 2455
= 3528 3515
= 2455 1
* 1 2684
* 1 2017
+ 3531 3532
* 3533 2070
* 5 3359
+ 3535 2646
* 3536 1874
= 3537 1
* 3531 2070
* 3532 2070
+ 3539 3540
* 3535 1874
* 2646 1874
+ 3542 3543
= 3544 1
+ 2531 3540
+ 2555 3543
= 3547 2576
= 3543 1
* 2017 2070
* 1 3550
* 2540 1874
* 5 3552
= 3553 56
= 3552 1
* 356 2070
* 104 3556
* 437 1874
* 119 3558
= 3559 317
= 3558 1
* 5 431
* 17 536
= 3563 67
refl 3562
law 3565
subst 3564 431 2536 3378 3566
* 1691 119
* 3068 1
* 17 2904
= 3569 3570
spec 1711 356 1712
spec 3571 119 3572
* 370 119
* 675 240
= 3575 1938
refl 3574
law 3577
subst 3576 370 1691 3125 3578
= 1 3575
* 675 1
* 437 67
= 3581 3582
spec 3149 5 3150
spec 3583 119 3584
subst 3580 3574 3556 3585 3578
subst 3561 3574 3568 3579 3586
subst 3561 3568 3562 3573 3587
subst 3561 3562 3015 3567 3588
refl 3557
law 3590
subst 3560 3556 3015 3589 3591
spec 3384 2070 3385
subst 3555 3557 3022 3592 3593
subst 3555 3022 2538 3041 3594
refl 3551
law 3596
subst 3554 3550 2538 3595 3597
* 2646 1
* 5 3382
= 3599 3600
spec 82 2017 1637
spec 3601 2070 3602
subst 3549 3551 2539 3598 3603
refl 3546
law 3605
subst 3548 3540 2539 3604 3606
+ 1 3543
= 3544 3608
= 3542 1
* 2684 2070
* 1 3611
* 3359 1874
* 5 3613
= 3614 56
= 3613 1
* 445 2070
* 17 3617
* 416 1874
* 104 3619
= 3620 319
= 3619 1
* 5 554
* 17 417
= 3624 67
refl 3623
law 3626
subst 3625 554 2528 3397 3627
* 2882 119
= 2869 2940
spec 1711 445 1712
spec 3630 119 3631
* 616 119
* 452 240
= 3634 1938
refl 3633
law 3636
subst 3635 616 2882 3282 3637
= 1 3634
* 452 1
* 416 67
= 3640 3641
spec 3303 5 3304
spec 3642 119 3643
subst 3639 3633 3617 3644 3637
subst 3622 3633 3629 3638 3645
subst 3622 3629 3623 3632 3646
subst 3622 3623 2625 3628 3647
refl 3618
law 3649
subst 3621 3617 2625 3648 3650
spec 3403 2070 3404
subst 3616 3618 3189 3651 3652
subst 3616 3189 2530 3208 3653
refl 3612
law 3655
subst 3615 3611 2530 3654 3656
* 3535 1
* 5 3401
= 3658 3659
spec 82 2684 1637
spec 3660 2070 3661
subst 3610 3612 2531 3657 3662
refl 3541
law 3664
subst 3609 3539 2531 3663 3665
subst 3545 3546 2549 3607 3666
* 3536 1
+ 3658 3599
= 3668 3669
* 17 3414
+ 3671 5
* 3672 1
* 3671 1
+ 3674 56
= 3673 3675
all 3676
spec 77 3531 1164
spec 3677 3532 3678
spec 3670 2070 3679
subst 3538 3541 2549 3667 3680
* 3533 244
* 3536 384
= 3683 3668
refl 3682
law 3685
subst 3684 244 2070 2078 3686
= 2455 2861
= 2454 1
* 3357 1
* 3360 5
= 3691 1
+ 2685 2020
* 3359 5
* 2540 5
+ 3694 3695
= 3696 1
+ 3531 2020
+ 3535 3695
+ 3535 1
= 3699 3700
= 3695 1
* 104 1702
* 119 2682
= 3704 1
* 1644 356
spec 2888 356 2889
* 319 356
* 244 437
= 3709 2880
refl 3708
law 3711
subst 3710 319 1644 2894 3712
= 1 3709
spec 1657 356 2899
subst 3714 3708 3703 3715 3712
subst 3705 3708 3706 3713 3716
subst 3705 3706 3532 3707 3717
* 104 1722
* 119 559
= 3720 317
refl 3719
law 3722
subst 3721 1722 1702 3138 3723
spec 3384 1 3385
subst 3702 3719 3703 3724 3725
subst 3702 3703 3532 3718 3726
refl 3698
law 3728
subst 3701 2020 3532 3727 3729
+ 1 3695
= 3696 3731
= 3694 1
* 17 2675
* 104 2787
= 3735 1
* 1631 445
spec 1636 445 1638
* 67 445
* 140 416
= 3740 2921
refl 3739
law 3742
subst 3741 67 1631 1647 3743
= 1 3740
spec 1654 445 1660
subst 3745 3739 3734 3746 3743
subst 3736 3739 3737 3744 3747
subst 3736 3737 3531 3738 3748
* 104 672
= 3750 319
refl 2686
law 3752
subst 3751 2674 2675 3295 3753
spec 3403 1 3404
subst 3733 2686 3734 3754 3755
subst 3733 3734 3531 3749 3756
refl 3693
law 3758
subst 3732 2685 3531 3757 3759
subst 3697 3698 3533 3730 3760
spec 3413 1 3422
subst 3692 3693 3533 3761 3762
= 2454 61
refl 449
law 3765
subst 3764 448 3357 3441 3766
subst 3689 3690 3533 3763 3767
refl 2448
law 3769
subst 3688 449 3533 3768 3770
subst 3530 3682 3534 3687 3771
subst 3530 3534 2549 3681 3772
refl 3527
law 3774
subst 3529 2448 2549 3773 3775
+ 1 2455
= 2456 3777
= 2294 1
+ 2533 2541
* 3780 61
+ 2562 2566
* 3782 490
= 3783 1
* 2533 61
* 2541 61
+ 3785 3786
* 2562 490
* 2566 490
+ 3788 3789
= 3790 1
+ 2535 3786
+ 2564 3789
= 3793 2578
= 3789 1
* 1 2646
* 104 3796
* 5 2648
* 119 3798
= 3799 1
* 1 2647
* 5 2649
= 3802 56
refl 3801
law 3804
subst 3803 2647 2542 2664 3805
* 1644 2646
spec 2888 2646 2889
* 319 2646
* 244 2648
* 1 2648
= 3810 3811
refl 3809
law 3813
subst 3812 319 1644 2894 3814
= 1 3810
spec 1657 2646 2899
subst 3816 3809 3797 3817 3814
subst 3800 3809 3807 3815 3818
subst 3800 3807 3801 3808 3819
subst 3800 3801 2543 3806 3820
* 2540 61
* 104 3822
* 2565 490
* 119 3824
= 3825 317
= 3824 1
* 1 2682
* 119 3828
* 5 2684
* 240 3830
= 3831 1
* 1 3704
* 240 2684
* 5 3834
= 3835 56
= 3834 1
* 2070 437
spec 2072 437 2073
* 384 445
= 3840 2675
refl 3709
law 3842
subst 3841 244 2070 2078 3843
= 1 3840
spec 2085 437 2091
subst 3845 3709 3704 3846 3843
subst 3837 3709 3838 3844 3847
subst 3837 3838 2646 3839 3848
refl 3833
law 3850
subst 3836 3704 2646 3849 3851
* 1785 2682
spec 3097 2682 3098
* 317 2682
* 241 2684
= 3856 3531
refl 3855
law 3858
subst 3857 317 1785 3104 3859
= 1 3856
spec 1811 2682 3109
subst 3861 3855 3829 3862 3859
subst 3832 3855 3853 3860 3863
subst 3832 3853 3833 3854 3864
subst 3832 3833 3796 3852 3865
* 437 61
* 119 3867
* 240 1233
= 3869 1955
= 1233 1
* 1 559
* 5 446
= 3873 56
refl 3872
law 3875
subst 3874 559 2682 2693 3876
* 2880 5
* 2882 1
* 5 2674
= 3879 3880
spec 82 437 1637
spec 3881 5 3882
* 2904 5
* 616 17
= 3885 1631
refl 3884
law 3887
subst 3886 2904 2880 2908 3888
= 1 3885
spec 2704 1 2705
spec 3148 5 3891
subst 3890 3884 3867 3892 3888
subst 3871 3884 3878 3889 3893
subst 3871 3878 3872 3883 3894
subst 3871 3872 3828 3877 3895
refl 3868
law 3897
subst 3870 3867 3828 3896 3898
* 2565 1
* 240 2674
= 3900 3901
spec 2089 437 2090
spec 3902 61 3903
subst 3827 3868 3829 3899 3904
subst 3827 3829 3796 3866 3905
refl 3823
law 3907
subst 3826 3822 3796 3906 3908
* 2566 1
* 119 3900
= 3910 3911
spec 1812 2540 1813
spec 3912 61 3913
subst 3795 3823 3797 3909 3914
subst 3795 3797 2543 3821 3915
refl 3792
law 3917
subst 3794 3786 2543 3916 3918
+ 1 3789
= 3790 3920
= 3788 1
* 1 2743
* 17 3923
* 5 2745
* 104 3925
= 3926 1
* 1 2744
* 5 2746
= 3929 56
refl 3928
law 3931
subst 3930 2744 2534 2769 3932
* 1631 2743
spec 1636 2743 1638
* 67 2743
* 140 2745
* 1 2745
= 3937 3938
refl 3936
law 3940
subst 3939 67 1631 1647 3941
= 1 3937
spec 1654 2743 1660
subst 3943 3936 3924 3944 3941
subst 3927 3936 3934 3942 3945
subst 3927 3934 3928 3935 3946
subst 3927 3928 2535 3933 3947
* 2532 61
* 17 3949
* 2561 490
* 104 3951
= 3952 319
= 3951 1
* 1 2787
* 119 3955
* 5 2789
* 240 3957
= 3958 1
* 119 2787
* 1 3960
* 240 2789
* 5 3962
= 3963 56
= 3962 1
* 2070 416
spec 2072 416 2073
* 244 416
* 384 422
= 3969 2780
refl 3968
law 3971
subst 3970 244 2070 2078 3972
= 1 3969
spec 2085 416 2091
subst 3974 3968 3960 3975 3972
subst 3965 3968 3966 3973 3976
subst 3965 3966 2743 3967 3977
refl 3961
law 3979
subst 3964 3960 2743 3978 3980
* 1785 2787
spec 3097 2787 3098
* 317 2787
* 241 2789
* 1 2789
= 3985 3986
refl 3984
law 3988
subst 3987 317 1785 3104 3989
= 1 3985
spec 1811 2787 3109
subst 3991 3984 3956 3992 3989
subst 3959 3984 3982 3990 3993
subst 3959 3982 3961 3983 3994
subst 3959 3961 3923 3981 3995
* 416 61
* 119 3997
* 422 490
* 240 3999
= 4000 1955
= 3999 1
* 1 672
* 5 430
= 4004 56
refl 4003
law 4006
subst 4005 672 2787 2798 4007
* 2921 5
* 2923 1
* 5 2779
= 4010 4011
spec 82 416 1637
spec 4012 5 4013
* 2939 5
* 728 17
= 4016 1631
refl 4015
law 4018
subst 4017 2939 2921 2943 4019
= 1 4016
spec 2809 1 2810
spec 3302 5 4022
subst 4021 4015 3997 4023 4019
subst 4002 4015 4009 4020 4024
subst 4002 4009 4003 4014 4025
subst 4002 4003 3955 4008 4026
refl 3998
law 4028
subst 4001 3997 3955 4027 4029
* 2561 1
* 240 2779
= 4031 4032
spec 2089 416 2090
spec 4033 61 4034
subst 3954 3998 3956 4030 4035
subst 3954 3956 3923 3996 4036
refl 3950
law 4038
subst 3953 3949 3923 4037 4039
* 2562 1
* 104 4031
= 4041 4042
spec 1658 2532 1659
spec 4043 61 4044
subst 3922 3950 3924 4040 4045
subst 3922 3924 2535 3948 4046
refl 3787
law 4048
subst 3921 3785 2535 4047 4049
subst 3791 3792 2550 3919 4050
* 3782 1
+ 4041 3910
= 4052 4053
+ 3466 5
* 4055 1
* 3466 1
+ 4057 56
= 4056 4058
all 4059
spec 77 2533 1164
spec 4060 2541 4061
spec 4054 61 4062
subst 3784 3787 2550 4051 4063
* 3780 56
* 3782 66
= 4066 4052
refl 4065
law 4068
subst 4067 56 61 1706 4069
= 2294 3354
= 2293 1
* 2864 119
* 2866 240
= 4074 1
* 2618 119
* 1743 119
+ 4076 4077
* 2623 240
* 2528 240
+ 4079 4080
= 4081 1
+ 2533 4077
+ 2562 4080
+ 2562 1
= 4084 4085
= 4080 1
* 104 438
* 119 542
= 4089 317
refl 4088
law 4091
subst 4090 438 2540 2678 4092
spec 2717 119 2718
subst 4087 4088 2541 4093 4094
refl 4083
law 4096
subst 4086 4077 2541 4095 4097
+ 1 4080
= 4081 4099
= 4079 1
* 17 2214
* 104 423
= 4103 319
refl 4102
law 4105
subst 4104 2214 2532 2783 4106
spec 2822 119 2823
subst 4101 4102 2533 4107 4108
refl 4078
law 4110
subst 4100 4076 2533 4109 4111
subst 4082 4083 3780 4098 4112
spec 2956 119 2964
subst 4075 4078 3780 4113 4114
= 2293 1938
refl 2300
law 4117
subst 4116 454 2864 2983 4118
subst 4072 4073 3780 4115 4119
refl 2301
law 4121
subst 4071 2300 3780 4120 4122
subst 3779 4065 3781 4070 4123
subst 3779 3781 2550 4064 4124
refl 2451
law 4126
subst 3778 2301 2550 4125 4127
subst 2527 3527 3457 3776 4128
subst 2527 3457 2546 3526 4129
subst 2527 2546 2452 3456 4130
mp 2453 2526 4131
* 444 244
+ 4133 2302
* 451 244
+ 4135 2306
= 4134 4136
+ 2446 4135
+ 2448 4133
= 4138 4139
* 552 384
+ 2458 4141
* 547 384
+ 2455 4143
= 4142 4144
+ 4143 1
+ 4141 2162
= 4146 4147
imp 4148 2463
imp 4145 4149
* 611 358
+ 2470 4151
* 606 358
+ 2467 4153
= 4152 4154
+ 4153 1
+ 4151 5
= 4156 4157
imp 4158 2475
imp 4155 4159
all 4160
+ 2482 17
* 2343 104
* 4163 2481
* 356 2262
* 4165 2481
+ 4164 4166
= 4162 4167
+ 4166 1
= 4169 18
+ 4164 5
= 2485 4171
imp 4170 4172
imp 4168 4173
all 4174
all 4175
* 2375 119
* 361 240
* 4177 4178
+ 4179 17
* 2495 119
* 4181 4178
+ 4182 104
= 4180 4183
+ 4179 1
+ 4182 5
= 4185 4186
imp 272 4187
imp 4184 4188
all 4189
all 4190
all 4191
* 2508 240
* 356 273
* 4193 4194
+ 4195 17
= 4196 252
+ 4195 1
= 4198 297
imp 272 4199
imp 4197 4200
all 4201
all 4202
all 4203
all 4204
spec 305 2446 1164
spec 4205 2448 4206
spec 4192 4133 4207
spec 4176 4135 4208
spec 4161 2306 4209
spec 4150 2302 4210
+ 4133 2448
+ 4135 2446
= 4212 4213
+ 4141 2458
= 4146 4215
+ 1 4143
= 4142 4217
imp 4216 4218
+ 5 4151
+ 1 4153
= 4220 4221
imp 4158 4222
all 4223
+ 1 4166
= 307 4225
imp 4170 4226
all 4227
all 4228
spec 313 4133 1164
spec 4229 4135 4230
spec 4224 2446 4231
spec 4219 2448 4232
+ 547 2454
+ 552 2457
= 4234 4235
* 547 1
* 2454 1
+ 4237 4238
* 552 1
* 2457 1
+ 4240 4241
= 4239 4242
imp 4236 4243
+ 606 5
+ 611 2469
= 4245 4246
* 606 1
+ 4248 56
* 611 1
* 2469 1
+ 4250 4251
= 4249 4252
imp 4247 4253
all 4254
+ 4165 5
* 361 2262
+ 4257 17
= 4256 4258
* 4165 1
+ 4260 56
* 4257 1
+ 4262 67
= 4261 4263
imp 4259 4264
all 4265
all 4266
* 437 2339
+ 4268 5
= 4269 315
* 4268 1
+ 4271 56
= 4272 320
imp 4270 4273
all 4274
all 4275
all 4276
spec 326 444 1164
spec 4277 451 4278
spec 4267 455 4279
spec 4255 449 4280
spec 4244 244 4281
mp 457 4282 1164
mp 4214 4233 4283
mp 4140 4211 4284
+ 4143 2158
= 4286 1
* 17 1596
* 5 4288
* 17 1908
* 5 4290
+ 4289 4291
= 1 4147
= 4147 1
+ 4289 2306
* 240 273
* 119 4296
* 104 4297
* 17 4298
+ 4299 2162
+ 4299 1
= 4300 4301
= 2162 1
* 1212 1570
* 17 363
* 4305 1596
= 4306 1
* 273 1570
* 5 4308
* 363 1596
* 17 4310
= 4311 67
= 4310 1
* 17 1373
* 363 1595
* 104 4315
= 4316 319
= 4315 1
* 104 592
* 363 240
* 119 4320
= 4321 317
spec 1670 119 1671
refl 4319
law 4324
subst 4322 592 1907 4323 4325
* 1885 119
* 119 363
* 4328 1
* 119 1669
= 4329 4330
spec 1812 273 1813
spec 4331 119 4332
* 358 119
* 2481 240
= 4335 1938
spec 1670 104 1671
refl 4334
law 4338
subst 4336 358 1885 4337 4339
= 1 4335
* 2481 1
* 363 317
= 4342 4343
* 379 1
* 361 56
= 4345 4346
all 4347
spec 83 273 1164
spec 4348 104 4349
spec 4344 119 4350
subst 4341 4334 1373 4351 4339
subst 4318 4334 4327 4340 4352
subst 4318 4327 4319 4333 4353
subst 4318 4319 1908 4326 4354
refl 4314
law 4356
subst 4317 1373 1908 4355 4357
* 1557 1368
spec 1678 1368 1679
* 458 1368
* 364 1595
* 1 1595
= 4362 4363
refl 4361
law 4365
subst 4364 458 1557 1760 4366
= 1 4362
* 364 1
* 363 319
= 4369 4370
spec 4348 17 4349
spec 4371 1368 4372
subst 4368 4361 4308 4373 4366
subst 4313 4361 4359 4367 4374
subst 4313 4359 4314 4360 4375
subst 4313 4314 4290 4358 4376
refl 4309
law 4378
subst 4312 4308 4290 4377 4379
* 4305 1
* 17 1669
= 4381 4382
spec 1711 273 1712
spec 4383 1570 4384
subst 4307 4309 4291 4380 4385
* 1212 2192
* 4305 2156
= 4388 4381
= 2156 1
* 1368 17
* 1595 104
= 4392 1
* 104 1186
* 119 1196
= 4395 1
* 1358 119
* 1368 1
* 104 317
= 4398 4399
spec 1658 104 1659
spec 4400 119 4401
* 443 119
* 380 240
= 4404 1938
refl 4403
law 4406
subst 4405 443 1358 1788 4407
= 1 4404
* 380 1
* 119 319
= 4410 4411
spec 1812 17 1813
spec 4412 119 4413
subst 4409 4403 4394 4414 4407
subst 4396 4403 4397 4408 4415
subst 4396 4397 1570 4402 4416
* 104 138
* 119 371
= 4419 317
refl 4418
law 4421
subst 4420 138 1186 2066 4422
* 1595 1
* 119 1955
= 4424 4425
spec 1812 119 1813
spec 4426 17 4427
subst 4393 4418 4394 4423 4428
subst 4393 4394 1570 4417 4429
= 2156 1644
spec 2064 104 2065
refl 2192
law 4433
subst 4431 380 1368 4432 4434
subst 4390 4391 1570 4430 4435
refl 4387
law 4437
subst 4389 2192 1570 4436 4438
* 1 2156
= 2162 4440
spec 1670 5 1671
refl 2306
law 4443
subst 4441 374 1212 4442 4444
subst 4303 4387 4304 4439 4445
subst 4303 4304 4291 4386 4446
refl 4295
law 4448
subst 4302 2306 4291 4447 4449
+ 1 2162
= 4147 4451
= 4141 1
* 1882 2070
* 1908 1874
= 4455 1
* 5 1596
* 17 4457
* 17 4297
* 104 4459
= 4460 1
* 490 1596
spec 2751 1596 2752
* 66 1596
* 443 4297
* 1 4297
= 4465 4466
refl 4464
law 4468
subst 4467 66 490 1821 4469
= 1 4465
spec 2764 1596 2765
subst 4471 4464 4458 4472 4469
subst 4461 4464 4462 4470 4473
subst 4461 4462 4289 4463 4474
* 1196 2070
* 17 4476
* 1907 1874
* 104 4478
= 4479 319
= 4478 1
* 5 1595
* 104 4482
* 17 4296
* 119 4484
= 4485 1
* 1633 1595
spec 1795 1595 1796
* 140 1595
* 138 4296
* 1 4296
= 4490 4491
refl 4489
law 4493
subst 4492 140 1633 1801 4494
= 1 4490
spec 1808 1595 1814
subst 4496 4489 4483 4497 4494
subst 4486 4489 4487 4495 4498
subst 4486 4487 4457 4488 4499
* 240 2070
* 104 4501
* 273 1874
* 119 4503
= 4504 317
= 4503 1
* 5 605
* 17 2262
= 4508 67
spec 1959 119 1960
refl 4507
law 4511
subst 4509 605 1595 4510 4512
* 1379 119
= 1616 1666
spec 1711 240 1712
spec 4515 119 4516
* 241 119
* 458 240
= 4519 1938
spec 1959 5 1960
refl 4518
law 4522
subst 4520 241 1379 4521 4523
= 1 4519
* 458 1
* 273 67
= 4526 4527
* 383 1
* 363 56
= 4529 4530
all 4531
spec 83 240 1164
spec 4532 5 4533
spec 4528 119 4534
subst 4525 4518 4501 4535 4523
subst 4506 4518 4514 4524 4536
subst 4506 4514 4507 4517 4537
subst 4506 4507 4482 4513 4538
refl 4502
law 4540
subst 4505 4501 4482 4539 4541
* 1907 1
* 119 1665
= 4543 4544
spec 1812 240 1813
spec 4545 2070 4546
subst 4481 4502 4483 4542 4547
subst 4481 4483 4457 4500 4548
refl 4477
law 4550
subst 4480 4476 4457 4549 4551
* 1908 1
* 104 4543
= 4553 4554
spec 1658 1196 1659
spec 4555 2070 4556
subst 4456 4477 4458 4552 4557
subst 4456 4458 4289 4475 4558
* 1882 244
* 1908 384
= 4561 4553
refl 4560
law 4563
subst 4562 244 2070 2078 4564
= 4141 2861
= 552 1
= 1373 1
= 4319 319
spec 1959 104 1960
refl 2062
law 4571
subst 4569 371 1196 4570 4572
* 1874 104
spec 1967 104 1968
= 4334 1785
refl 2076
law 4577
subst 4576 384 1874 2045 4578
= 1 4334
* 358 1
* 273 319
= 4581 4582
spec 4532 17 4533
spec 4583 104 4584
subst 4580 2076 1363 4585 4578
subst 4568 2076 4574 4579 4586
subst 4568 4574 2062 4575 4587
subst 4568 2062 1882 4573 4588
= 552 1665
refl 451
law 4591
subst 4590 443 1358 1788 4592
subst 4567 1363 1882 4589 4593
refl 4135
law 4595
subst 4566 451 1882 4594 4596
subst 4453 4560 4454 4565 4597
subst 4453 4454 4289 4559 4598
refl 4136
law 4600
subst 4452 4135 4289 4599 4601
subst 4294 4295 4292 4450 4602
subst 4293 4136 4292 4603 4601
+ 4291 4289
* 240 363
* 119 4606
* 104 4607
* 17 4608
+ 4609 1
+ 1 4609
= 4610 4611
spec 15 4291 1164
spec 4612 4289 4613
+ 4291 2302
+ 4609 2158
= 4616 4610
= 2158 1
* 1379 1570
* 1557 1596
= 4620 1
* 240 1570
* 5 4622
* 273 1596
* 17 4624
= 4625 67
= 4624 1
* 240 1368
* 17 4628
* 273 1595
* 104 4630
= 4631 319
= 4630 1
* 104 605
* 119 2262
= 4635 317
refl 4634
law 4637
subst 4636 605 1595 4510 4638
* 1196 119
spec 4545 119 4546
* 371 119
* 592 240
= 4643 1938
refl 4642
law 4645
subst 4644 371 1196 4570 4646
= 1 4643
* 592 1
* 273 317
= 4649 4650
spec 4532 104 4533
spec 4651 119 4652
subst 4648 4642 4628 4653 4646
subst 4633 4642 4640 4647 4654
subst 4633 4640 4634 4641 4655
subst 4633 4634 1596 4639 4656
refl 4629
law 4658
subst 4632 4628 1596 4657 4659
* 1874 1368
spec 1967 1368 1968
* 384 1368
* 358 1595
= 4664 4363
refl 4663
law 4666
subst 4665 384 1874 2045 4667
= 1 4664
spec 4583 1368 4584
subst 4669 4663 4622 4670 4667
subst 4627 4663 4661 4668 4671
subst 4627 4661 4629 4662 4672
subst 4627 4629 4288 4660 4673
refl 4623
law 4675
subst 4626 4622 4288 4674 4676
spec 4515 1570 4516
subst 4621 4623 4289 4677 4678
* 1379 2192
* 1557 2156
= 4681 1616
refl 4680
law 4683
subst 4682 2192 1570 4436 4684
= 2158 4440
refl 2302
law 4687
subst 4686 241 1379 4521 4688
subst 4618 4680 4619 4685 4689
subst 4618 4619 4289 4679 4690
refl 4615
law 4692
subst 4617 2302 4289 4691 4693
+ 1 2158
= 4286 4695
= 4143 1
* 17 1885
* 4698 2070
* 104 4328
* 4700 1874
= 4701 1
* 5 1908
* 17 4703
* 17 4607
* 104 4705
= 4706 1
* 490 1908
spec 2751 1908 2752
* 66 1908
* 443 4607
* 1 4607
= 4711 4712
refl 4710
law 4714
subst 4713 66 490 1821 4715
= 1 4711
spec 2764 1908 2765
subst 4717 4710 4704 4718 4715
subst 4707 4710 4708 4716 4719
subst 4707 4708 4291 4709 4720
* 1885 2070
* 17 4722
* 4328 1874
* 104 4724
= 4725 319
= 4724 1
* 5 1907
* 104 4728
* 17 4606
* 119 4730
= 4731 1
* 1633 1907
spec 1795 1907 1796
* 140 1907
* 138 4606
* 1 4606
= 4736 4737
refl 4735
law 4739
subst 4738 140 1633 1801 4740
= 1 4736
spec 1808 1907 1814
subst 4742 4735 4729 4743 4740
subst 4732 4735 4733 4741 4744
subst 4732 4733 4703 4734 4745
* 273 2070
* 104 4747
* 363 1874
* 119 4749
= 4750 317
= 4749 1
* 5 592
* 17 4320
= 4754 67
refl 4753
law 4756
subst 4755 592 1907 4323 4757
* 1212 119
spec 4383 119 4384
* 374 119
* 461 240
= 4762 1938
refl 4761
law 4764
subst 4763 374 1212 4442 4765
= 1 4762
* 461 1
* 363 67
= 4768 4769
spec 4348 5 4349
spec 4770 119 4771
subst 4767 4761 4747 4772 4765
subst 4752 4761 4759 4766 4773
subst 4752 4759 4753 4760 4774
subst 4752 4753 4728 4758 4775
refl 4748
law 4777
subst 4751 4747 4728 4776 4778
spec 4331 2070 4332
subst 4727 4748 4729 4779 4780
subst 4727 4729 4703 4746 4781
refl 4723
law 4783
subst 4726 4722 4703 4782 4784
* 4700 1
* 104 4329
= 4786 4787
spec 1658 1885 1659
spec 4788 2070 4789
subst 4702 4723 4704 4785 4790
subst 4702 4704 4291 4721 4791
* 4698 244
* 4700 384
= 4794 4786
refl 4793
law 4796
subst 4795 244 2070 2078 4797
= 4143 2861
= 547 1
= 1369 1
* 17 358
* 104 2481
= 4803 319
refl 4802
law 4805
subst 4804 358 1885 4337 4806
* 1557 104
spec 1678 104 1679
* 458 104
* 364 119
= 4811 1785
refl 4810
law 4813
subst 4812 458 1557 1760 4814
= 1 4811
spec 4371 104 4372
subst 4816 4810 1359 4817 4814
subst 4801 4810 4808 4815 4818
subst 4801 4808 4802 4809 4819
subst 4801 4802 4698 4807 4820
= 547 1669
refl 444
law 4823
subst 4822 443 1358 1788 4824
subst 4800 1359 4698 4821 4825
refl 4133
law 4827
subst 4799 444 4698 4826 4828
subst 4697 4793 4699 4798 4829
subst 4697 4699 4291 4792 4830
refl 4134
law 4832
subst 4696 4133 4291 4831 4833
subst 4287 4615 4605 4694 4834
subst 4287 4605 4292 4614 4835
subst 4287 4292 4136 4604 4836
mp 4137 4285 4837
mp 2450 4132 4838
mp 2308 2445 4839
* 543 119
* 4841 66
+ 4842 2290
+ 4843 1
* 537 119
* 4845 66
+ 4846 2294
= 4844 4847
imp 4848 86
all 4849
imp 4850 86
* 439 104
* 4852 56
+ 4853 2438
* 432 104
* 4855 56
+ 4856 2439
= 4854 4857
+ 4842 1
+ 4846 2157
= 4859 4860
* 601 240
* 4862 443
+ 4863 2315
+ 4864 1
* 595 240
* 4866 443
+ 4867 2320
= 4865 4868
imp 4869 86
all 4870
imp 4871 86
+ 5 2320
= 2317 4873
imp 4874 86
all 4875
imp 4876 86
imp 4872 4877
imp 4861 4878
+ 4863 1
+ 4867 5
= 4880 4881
+ 749 657
* 4883 273
* 4884 380
+ 4885 2345
+ 4886 1
+ 523 651
* 4888 273
* 4889 380
+ 4890 2351
= 4887 4891
imp 4892 86
all 4893
imp 4894 86
+ 17 2345
+ 4896 1
+ 5 2351
= 4897 4898
imp 4899 86
all 4900
imp 4901 86
imp 4895 4902
imp 4882 4903
all 4904
+ 4885 1
= 4906 18
* 637 273
+ 4908 714
* 4909 363
* 4910 605
+ 4911 2497
+ 4912 1
+ 104 2377
= 4913 4914
imp 4915 86
all 4916
imp 4917 86
+ 17 2497
+ 4919 1
+ 5 2377
= 4920 4921
imp 4922 86
all 4923
imp 4924 86
imp 4918 4925
imp 4907 4926
all 4927
all 4928
* 522 363
+ 4930 714
* 4931 356
* 4932 2262
+ 119 4933
+ 4934 1
+ 104 2510
= 4935 4936
imp 4937 86
all 4938
imp 4939 86
+ 17 4933
+ 4941 1
+ 5 2510
= 4942 4943
imp 4944 86
all 4945
imp 4946 86
imp 4940 4947
imp 272 4948
all 4949
all 4950
all 4951
* 637 361
+ 4953 697
* 4954 437
* 4955 2339
+ 104 4956
= 329 4957
imp 4958 86
all 4959
imp 4960 86
+ 5 4956
= 336 4962
imp 4963 86
all 4964
imp 4965 86
imp 4961 4966
imp 272 4967
all 4968
all 4969
all 4970
all 4971
spec 348 2301 1164
spec 4972 2305 4973
spec 4952 4853 4974
spec 4929 4856 4975
spec 4905 2439 4976
spec 4879 2438 4977
* 440 319
+ 4979 2438
* 433 319
+ 4981 2439
= 4980 4982
+ 4853 4981
+ 4856 4979
= 4984 4985
* 538 244
+ 4842 4987
* 544 244
+ 4846 4989
= 4988 4990
+ 4989 1
+ 4987 2157
= 4992 4993
imp 4994 4861
imp 4991 4995
* 595 104
* 4997 384
+ 4863 4998
* 601 104
* 5000 384
+ 4867 5001
= 4999 5002
+ 5001 1
+ 4998 5
= 5004 5005
imp 5006 4882
imp 5003 5007
all 5008
+ 4885 17
* 4883 119
* 5011 358
+ 4890 5012
= 5010 5013
+ 5012 1
= 5015 18
+ 4890 5
= 4906 5017
imp 5016 5018
imp 5014 5019
all 5020
all 5021
+ 4911 17
+ 581 708
* 5024 363
* 5025 605
+ 5026 104
= 5023 5027
+ 4911 1
+ 5026 5
= 5029 5030
imp 272 5031
imp 5028 5032
all 5033
all 5034
all 5035
* 695 363
* 414 356
+ 5037 5038
* 5039 361
* 5040 2262
+ 5041 17
= 5042 252
+ 5041 1
= 5044 297
imp 272 5045
imp 5043 5046
all 5047
all 5048
all 5049
all 5050
spec 305 4853 1164
spec 5051 4856 5052
spec 5036 4979 5053
spec 5022 4981 5054
spec 5009 2439 5055
spec 4996 2438 5056
= 4988 1
* 17 2623
* 5 5059
* 1 5060
* 104 420
* 17 5062
* 5 5063
* 1 5064
+ 5065 2544
+ 5061 5066
= 1 4990
= 4990 1
+ 5061 2539
+ 5065 2543
+ 5070 5071
* 104 2843
* 17 5073
* 5 5074
+ 5075 2559
* 119 414
* 104 5077
* 17 5078
* 5 5079
+ 5080 2568
+ 5076 5081
= 5082 1
+ 2539 5071
+ 5061 5084
+ 2559 5081
+ 5075 5086
+ 5075 1
= 5087 5088
+ 5080 1
+ 2559 5090
+ 5080 2580
= 5091 5092
spec 2591 5065 2592
spec 5093 2543 5094
refl 5085
law 5096
subst 5089 5084 5066 5095 5097
+ 5076 1
+ 5075 2580
= 5099 5100
* 240 414
* 119 5102
* 104 5103
* 17 5104
+ 5105 5
+ 5106 1
+ 5105 8
= 5107 5108
all 5109
spec 23 5061 1164
spec 5110 2539 5111
spec 5101 5071 5112
subst 5083 5085 5067 5098 5113
+ 5070 4979
+ 5076 4989
= 5116 5099
= 4989 1
* 17 420
* 5 5119
+ 5120 2646
* 5121 1644
* 104 414
* 17 5123
+ 5124 2648
* 5125 2070
= 5126 1
* 5120 1644
* 2646 1644
+ 5128 5129
* 5124 2070
* 2648 2070
+ 5131 5132
= 5133 1
+ 5065 5129
+ 5080 5132
= 5136 5090
= 5132 1
* 1 2541
* 5 5139
* 5 2566
* 17 5141
= 5142 1
* 61 2541
spec 1697 2541 1698
* 56 2541
* 66 2566
* 1 2566
= 5147 5148
refl 5146
law 5150
subst 5149 56 61 1706 5151
= 1 5147
spec 81 2541 1713
subst 5153 5146 5140 5154 5151
subst 5143 5146 5144 5152 5155
subst 5143 5144 2543 5145 5156
* 2540 1644
* 5 5158
* 2565 2070
* 17 5160
= 5161 67
= 5160 1
* 119 2620
* 240 2625
= 5165 1
* 119 1743
* 1 5167
* 240 2528
* 5 5169
= 5170 56
= 5169 1
* 1368 437
spec 4426 437 4427
* 380 437
* 605 445
= 5176 2675
refl 5175
law 5178
subst 5177 380 1368 4432 5179
= 1 5176
* 605 1
* 240 317
= 5182 5183
spec 2089 104 2090
spec 5184 437 5185
subst 5181 5175 5167 5186 5179
subst 5172 5175 5173 5180 5187
subst 5172 5173 2541 5174 5188
refl 5168
law 5190
subst 5171 5167 2541 5189 5191
* 1785 1743
spec 3097 1743 3098
* 317 1743
* 241 2528
* 1 2528
= 5196 5197
refl 5195
law 5199
subst 5198 317 1785 3104 5200
= 1 5196
spec 1811 1743 3109
subst 5202 5195 5164 5203 5200
subst 5166 5195 5193 5201 5204
subst 5166 5193 5168 5194 5205
subst 5166 5168 5139 5192 5206
* 437 1644
* 119 5208
* 240 3617
= 5210 1955
= 3617 1
* 1 453
= 3623 56
refl 5213
law 5215
subst 5214 453 1743 2973 5216
* 2880 104
spec 3881 104 3882
* 2904 104
= 3633 1785
refl 5220
law 5222
subst 5221 2904 2880 2908 5223
= 1 3633
spec 3148 104 3891
subst 5225 5220 5208 5226 5223
subst 5212 5220 5218 5224 5227
subst 5212 5218 5213 5219 5228
subst 5212 5213 2620 5217 5229
refl 5209
law 5231
subst 5211 5208 2620 5230 5232
spec 3902 1644 3903
subst 5163 5209 5164 5233 5234
subst 5163 5164 5139 5207 5235
refl 5159
law 5237
subst 5162 5158 5139 5236 5238
* 2648 1
* 17 3900
= 5240 5241
spec 1711 2540 1712
spec 5242 1644 5243
subst 5138 5159 5140 5239 5244
subst 5138 5140 2543 5157 5245
refl 5135
law 5247
subst 5137 5129 2543 5246 5248
+ 1 5132
= 5133 5250
= 5131 1
* 1 5063
* 5 5253
* 5 5078
* 17 5255
= 5256 1
* 61 5063
spec 1697 5063 1698
* 56 5063
* 66 5078
* 1 5078
= 5261 5262
refl 5260
law 5264
subst 5263 56 61 1706 5265
= 1 5261
spec 81 5063 1713
subst 5267 5260 5254 5268 5265
subst 5257 5260 5258 5266 5269
subst 5257 5258 5065 5259 5270
* 5119 1644
* 5 5272
* 5123 2070
* 17 5274
= 5275 67
= 5274 1
* 1 5062
* 17 5278
* 5 5077
* 104 5280
= 5281 1
* 1631 5062
spec 1636 5062 1638
* 67 5062
* 140 5077
* 1 5077
= 5286 5287
refl 5285
law 5289
subst 5288 67 1631 1647 5290
= 1 5286
spec 1654 5062 1660
subst 5292 5285 5279 5293 5290
subst 5282 5285 5283 5291 5294
subst 5282 5283 5253 5284 5295
* 420 1644
* 17 5297
* 414 2070
* 104 5299
= 5300 319
= 5299 1
* 1 535
* 5 415
= 5304 56
* 414 1
* 1 414
= 5306 5307
spec 63 420 1164
spec 5308 104 5309
refl 5303
law 5311
subst 5305 535 5062 5310 5312
* 1 420
* 5314 104
* 5 414
* 5316 1
* 5 5306
= 5317 5318
spec 82 420 1637
spec 5319 104 5320
* 420 1
* 5322 104
* 818 119
= 5324 1785
spec 5308 1 5309
refl 5323
law 5327
subst 5325 5322 5314 5326 5328
= 1 5324
* 818 1
* 414 56
= 5331 5332
* 863 1
* 522 56
= 5334 5335
all 5336
spec 83 420 1164
spec 5337 1 5338
spec 5333 104 5339
subst 5330 5323 5297 5340 5328
subst 5302 5323 5315 5329 5341
subst 5302 5315 5303 5321 5342
subst 5302 5303 5278 5313 5343
refl 5298
law 5345
subst 5301 5297 5278 5344 5346
* 5123 1
* 104 5306
= 5348 5349
spec 1658 420 1659
spec 5350 1644 5351
subst 5277 5298 5279 5347 5352
subst 5277 5279 5253 5296 5353
refl 5273
law 5355
subst 5276 5272 5253 5354 5356
* 5124 1
* 17 5348
= 5358 5359
spec 1711 5119 1712
spec 5360 1644 5361
subst 5252 5273 5254 5357 5362
subst 5252 5254 5065 5271 5363
refl 5130
law 5365
subst 5251 5128 5065 5364 5366
subst 5134 5135 5071 5249 5367
* 5125 1
+ 5358 5240
= 5369 5370
* 119 522
* 104 5372
+ 5373 5
* 5374 1
* 5373 1
+ 5376 56
= 5375 5377
all 5378
spec 77 5120 1164
spec 5379 2646 5380
spec 5371 1644 5381
subst 5127 5130 5071 5368 5382
* 5121 319
* 5125 244
= 5385 5369
refl 5384
law 5387
subst 5386 319 1644 2894 5388
* 1 244
= 4989 5390
= 544 1
+ 5119 2540
* 5393 5
+ 5123 2565
* 5395 17
= 5396 1
* 5119 5
+ 5398 3695
* 5123 17
* 2565 17
+ 5400 5401
= 5402 1
+ 5120 3695
+ 5124 5401
+ 5124 1
= 5405 5406
= 5401 1
* 240 446
= 5409 1955
refl 3720
law 5411
subst 5410 559 2682 2693 5412
spec 3902 5 3903
subst 5408 3720 3704 5413 5414
subst 5408 3704 2646 3849 5415
refl 5404
law 5417
subst 5407 3695 2646 5416 5418
+ 1 5401
= 5402 5420
= 5400 1
* 5 420
* 17 5423
* 17 414
* 104 5425
= 5426 1
* 490 420
spec 2751 420 2752
* 66 420
* 443 414
= 5431 5307
refl 5430
law 5433
subst 5432 66 490 1821 5434
= 1 5431
spec 2764 420 2765
subst 5436 5430 5424 5437 5434
subst 5427 5430 5428 5435 5438
subst 5427 5428 5120 5429 5439
* 17 774
* 104 667
= 5442 319
spec 5308 5 5309
refl 5441
law 5445
subst 5443 774 5423 5444 5446
spec 5350 5 5351
subst 5422 5441 5424 5447 5448
subst 5422 5424 5120 5440 5449
refl 5399
law 5451
subst 5421 5398 5120 5450 5452
subst 5403 5404 5121 5419 5453
* 5395 1
+ 5348 3900
= 5455 5456
+ 5372 5
* 5458 1
* 5372 1
+ 5460 56
= 5459 5461
all 5462
spec 77 5119 1164
spec 5463 2540 5464
spec 5457 5 5465
subst 5397 5399 5121 5454 5466
= 544 1631
= 543 1
+ 5119 438
+ 5123 542
+ 5123 1
= 5471 5472
refl 5470
law 5474
subst 5473 438 2540 2678 5475
+ 1 542
= 543 5477
spec 5308 17 5309
refl 439
law 5480
subst 5478 436 5119 5479 5481
subst 5469 5470 5393 5476 5482
refl 440
law 5484
subst 5468 439 5393 5483 5485
subst 5392 5394 5121 5467 5486
refl 4979
law 5488
subst 5391 440 5121 5487 5489
subst 5118 5384 5122 5389 5490
subst 5118 5122 5071 5383 5491
refl 5115
law 5493
subst 5117 4979 5071 5492 5494
+ 1 4989
= 4990 5496
= 4846 1
+ 5059 2537
* 5499 61
+ 5073 2557
* 5501 490
= 5502 1
* 5059 61
+ 5504 3005
* 5073 490
+ 5506 3008
= 5507 1
+ 5061 3005
+ 5075 3008
= 5510 5088
refl 5509
law 5512
subst 5511 3005 2539 3176 5513
= 5507 3180
= 5506 1
* 1 2624
* 17 5517
* 5 2844
* 104 5519
= 5520 1
* 17 2624
* 1 5522
* 104 2844
* 5 5524
= 5525 56
= 5524 1
* 490 2623
spec 2751 2623 2752
* 66 2623
* 443 2843
* 1 2843
= 5531 5532
refl 5530
law 5534
subst 5533 66 490 1821 5535
= 1 5531
spec 2764 2623 2765
subst 5537 5530 5522 5538 5535
subst 5527 5530 5528 5536 5539
subst 5527 5528 5060 5529 5540
refl 5523
law 5542
subst 5526 5522 5060 5541 5543
* 1631 2624
spec 1636 2624 1638
* 67 2624
* 140 2844
* 1 2844
= 5548 5549
refl 5547
law 5551
subst 5550 67 1631 1647 5552
= 1 5548
spec 1654 2624 1660
subst 5554 5547 5518 5555 5552
subst 5521 5547 5545 5553 5556
subst 5521 5545 5523 5546 5557
subst 5521 5523 5061 5544 5558
* 2623 61
* 17 5560
* 2843 490
* 104 5562
= 5563 319
= 5562 1
* 1 2923
* 104 5566
* 119 5120
= 5568 1
* 1 2924
* 119 5119
* 5 5571
= 5572 56
= 5571 1
* 1633 422
spec 1795 422 1796
* 138 420
= 5577 5314
refl 2929
law 5579
subst 5578 140 1633 1801 5580
= 1 5577
spec 1808 422 1814
subst 5582 2929 2924 5583 5580
subst 5574 2929 5575 5581 5584
subst 5574 5575 2624 5576 5585
refl 5570
law 5587
subst 5573 2924 2624 5586 5588
* 1644 2923
spec 2888 2923 2889
* 319 2923
* 244 5119
* 1 5119
= 5593 5594
refl 5592
law 5596
subst 5595 319 1644 2894 5597
= 1 5593
spec 1657 2923 2899
subst 5599 5592 5567 5600 5597
subst 5569 5592 5590 5598 5601
subst 5569 5590 5570 5591 5602
subst 5569 5570 5517 5589 5603
* 422 61
* 104 5605
* 420 490
* 119 5607
= 5608 317
= 5607 1
* 1 728
* 5 436
= 5612 56
= 5322 5314
spec 63 422 1164
spec 5614 5 5615
refl 5611
law 5617
subst 5613 728 2923 5616 5618
* 2780 5
* 5423 1
* 5 5322
= 5621 5622
spec 82 422 1637
spec 5623 5 5624
* 2779 5
* 774 17
= 5627 1631
spec 5614 1 5615
refl 5626
law 5630
subst 5628 2779 2780 5629 5631
= 1 5627
all 5333
spec 83 422 1164
spec 5634 1 5635
spec 2808 5 5636
subst 5633 5626 5605 5637 5631
subst 5610 5626 5620 5632 5638
subst 5610 5620 5611 5625 5639
subst 5610 5611 5566 5619 5640
refl 5606
law 5642
subst 5609 5605 5566 5641 5643
* 119 5322
= 2959 5645
spec 1812 422 1813
spec 5646 61 5647
subst 5565 5606 5567 5644 5648
subst 5565 5567 5517 5604 5649
refl 5561
law 5651
subst 5564 5560 5517 5650 5652
* 5073 1
* 104 2959
= 5654 5655
spec 1658 2623 1659
spec 5656 61 5657
subst 5516 5561 5518 5653 5658
subst 5516 5518 5061 5559 5659
refl 5505
law 5661
subst 5515 5504 5061 5660 5662
subst 5508 5509 5070 5514 5663
* 5501 1
+ 5654 3170
= 5665 5666
+ 5103 5
* 5668 1
* 5103 1
+ 5670 56
= 5669 5671
all 5672
spec 77 5059 1164
spec 5673 2537 5674
spec 5667 61 5675
subst 5503 5505 5070 5664 5676
* 5499 56
* 5501 66
= 5679 5665
refl 5678
law 5681
subst 5680 56 61 1706 5682
= 4846 3354
= 4845 1
+ 2789 2536
* 5686 104
+ 5062 2556
* 5688 119
= 5689 1
* 2789 104
* 2536 104
+ 5691 5692
* 5062 119
* 2556 119
+ 5694 5695
= 5696 1
+ 5059 5692
+ 5073 5695
+ 5073 1
= 5699 5700
= 5695 1
* 119 2017
* 240 2540
= 5704 1
* 1368 356
spec 4426 356 4427
* 380 356
* 605 437
= 5709 2880
refl 5708
law 5711
subst 5710 380 1368 4432 5712
= 1 5709
spec 5184 356 5185
subst 5714 5708 5703 5715 5712
subst 5705 5708 5706 5713 5716
subst 5705 5706 2537 5707 5717
* 119 447
* 240 438
= 5720 1955
refl 5719
law 5722
subst 5721 447 2017 3431 5723
spec 3162 104 3163
subst 5702 5719 5703 5724 5725
subst 5702 5703 2537 5718 5726
refl 5698
law 5728
subst 5701 5692 2537 5727 5729
+ 1 5695
= 5696 5731
= 5694 1
* 17 553
* 104 421
= 5735 319
spec 5614 104 5615
refl 5734
law 5738
subst 5736 553 2623 5737 5739
* 5062 1
* 104 5322
= 5741 5742
spec 1658 422 1659
spec 5743 104 5744
subst 5733 5734 5059 5740 5745
refl 5693
law 5747
subst 5732 5691 5059 5746 5748
subst 5697 5698 5499 5730 5749
* 5688 1
+ 5741 3160
= 5751 5752
+ 5077 5
* 5754 1
* 5077 1
+ 5756 56
= 5755 5757
all 5758
spec 77 2789 1164
spec 5759 2536 5760
spec 5753 104 5761
subst 5690 5693 5499 5750 5762
= 4845 1785
= 537 1
+ 2789 431
+ 5062 536
+ 5062 1
= 5767 5768
refl 5766
law 5770
subst 5769 431 2536 3378 5771
+ 1 536
= 537 5773
spec 5614 17 5615
refl 432
law 5776
subst 5774 430 2789 5775 5777
subst 5765 5766 5686 5772 5778
refl 4855
law 5780
subst 5764 432 5686 5779 5781
subst 5685 5687 5499 5763 5782
refl 4856
law 5784
subst 5684 4855 5499 5783 5785
subst 5498 5678 5500 5683 5786
subst 5498 5500 5070 5677 5787
refl 4985
law 5789
subst 5497 4856 5070 5788 5790
subst 5069 5115 5072 5495 5791
subst 5069 5072 5067 5114 5792
subst 5068 4985 5067 5793 5790
+ 5071 5070
+ 5081 5076
= 5796 1
+ 5061 2544
+ 5065 5798
+ 5080 5088
+ 5075 5090
= 5800 5801
* 240 522
* 119 5803
* 104 5804
* 17 5805
+ 5806 8
+ 5806 1
+ 5 5808
= 5807 5809
all 5810
spec 34 5065 1164
spec 5811 5061 5812
spec 5802 2544 5813
+ 2543 5070
+ 5065 5815
+ 2568 5076
+ 5080 5817
= 5818 5090
= 5817 1
+ 5061 3483
+ 5075 3485
= 5822 5088
refl 5821
law 5824
subst 5823 3483 2544 3492 5825
+ 2568 5088
+ 5075 3488
= 5827 5828
spec 3507 5061 3508
spec 5829 2539 5830
subst 5820 5821 5798 5826 5831
refl 5816
law 5833
subst 5819 5815 5798 5832 5834
+ 5081 1
+ 5080 3488
= 5836 5837
+ 5806 5
+ 5839 1
= 5840 5807
all 5841
spec 23 5065 1164
spec 5842 2543 5843
spec 5838 5070 5844
subst 5797 5816 5799 5835 5845
subst 5797 5799 5067 5814 5846
+ 5071 4981
+ 5081 4987
= 5849 5836
= 4987 1
+ 3957 3015
* 5852 1644
+ 5063 3018
* 5854 2070
= 5855 1
* 3957 1644
* 3015 1644
+ 5857 5858
* 5063 2070
* 3018 2070
+ 5860 5861
= 5862 1
+ 5061 5858
+ 5075 5861
= 5865 5088
= 5861 1
* 1 2537
* 5 5868
* 5 2557
* 17 5870
= 5871 1
* 61 2537
spec 1697 2537 1698
* 56 2537
* 66 2557
* 1 2557
= 5876 5877
refl 5875
law 5879
subst 5878 56 61 1706 5880
= 1 5876
spec 81 2537 1713
subst 5882 5875 5869 5883 5880
subst 5872 5875 5873 5881 5884
subst 5872 5873 2539 5874 5885
* 2536 1644
* 5 5887
* 2556 2070
* 17 5889
= 5890 67
= 5889 1
* 119 3532
* 240 2646
= 5894 1
* 1 5703
* 5 5704
= 5897 56
refl 5896
law 5899
subst 5898 5703 2537 5718 5900
* 1785 2017
spec 3097 2017 3098
* 317 2017
* 241 2540
* 1 2540
= 5905 5906
refl 5904
law 5908
subst 5907 317 1785 3104 5909
= 1 5905
spec 1811 2017 3109
subst 5911 5904 5893 5912 5909
subst 5895 5904 5902 5910 5913
subst 5895 5902 5896 5903 5914
subst 5895 5896 5868 5901 5915
* 356 1644
* 119 5917
* 240 2665
= 5919 1955
= 2665 1
* 1 447
= 2671 56
refl 5922
law 5924
subst 5923 447 2017 3431 5925
* 1702 104
spec 3132 104 3133
* 1722 104
= 2690 1785
refl 5929
law 5931
subst 5930 1722 1702 3138 5932
= 1 2690
spec 3145 104 3151
subst 5934 5929 5917 5935 5932
subst 5921 5929 5927 5933 5936
subst 5921 5927 5922 5928 5937
subst 5921 5922 3532 5926 5938
refl 5918
law 5940
subst 5920 5917 3532 5939 5941
spec 3162 1644 3163
subst 5892 5918 5893 5942 5943
subst 5892 5893 5868 5916 5944
refl 5888
law 5946
subst 5891 5887 5868 5945 5947
* 3018 1
* 17 3160
= 5949 5950
spec 1711 2536 1712
spec 5951 1644 5952
subst 5867 5888 5869 5948 5953
subst 5867 5869 2539 5886 5954
refl 5864
law 5956
subst 5866 5858 2539 5955 5957
+ 1 5861
= 5862 5959
= 5860 1
* 1 5059
* 5 5962
* 5 5073
* 17 5964
= 5965 1
* 61 5059
spec 1697 5059 1698
* 56 5059
* 66 5073
* 1 5073
= 5970 5971
refl 5969
law 5973
subst 5972 56 61 1706 5974
= 1 5970
spec 81 5059 1713
subst 5976 5969 5963 5977 5974
subst 5966 5969 5967 5975 5978
subst 5966 5967 5061 5968 5979
* 2789 1644
* 5 5981
* 5062 2070
* 17 5983
= 5984 67
= 5983 1
* 1 2623
* 17 5987
* 5 2843
* 104 5989
= 5990 1
* 1631 2623
spec 1636 2623 1638
* 67 2623
* 140 2843
= 5995 5532
refl 5994
law 5997
subst 5996 67 1631 1647 5998
= 1 5995
spec 1654 2623 1660
subst 6000 5994 5988 6001 5998
subst 5991 5994 5992 5999 6002
subst 5991 5992 5962 5993 6003
* 422 1644
* 17 6005
* 420 2070
* 104 6007
= 6008 319
= 6007 1
* 1 553
* 5 421
= 6012 56
refl 6011
law 6014
subst 6013 553 2623 5737 6015
* 2780 104
spec 5623 104 5624
* 2779 104
* 774 119
= 6020 1785
refl 6019
law 6022
subst 6021 2779 2780 5629 6023
= 1 6020
spec 2808 104 5636
subst 6025 6019 6005 6026 6023
subst 6010 6019 6017 6024 6027
subst 6010 6017 6011 6018 6028
subst 6010 6011 5987 6016 6029
refl 6006
law 6031
subst 6009 6005 5987 6030 6032
spec 5743 1644 5744
subst 5986 6006 5988 6033 6034
subst 5986 5988 5962 6004 6035
refl 5982
law 6037
subst 5985 5981 5962 6036 6038
* 5063 1
* 17 5741
= 6040 6041
spec 1711 2789 1712
spec 6042 1644 6043
subst 5961 5982 5963 6039 6044
subst 5961 5963 5061 5980 6045
refl 5859
law 6047
subst 5960 5857 5061 6046 6048
subst 5863 5864 5070 5958 6049
* 5854 1
+ 6040 5949
= 6051 6052
+ 5078 5
* 6054 1
* 5078 1
+ 6056 56
= 6055 6057
all 6058
spec 77 3957 1164
spec 6059 3015 6060
spec 6053 1644 6061
subst 5856 5859 5070 6050 6062
* 5852 319
* 5854 244
= 6065 6051
refl 6064
law 6067
subst 6066 319 1644 2894 6068
= 4987 5390
= 538 1
* 5686 5
* 5688 17
= 6073 1
* 2789 5
* 2536 5
+ 6075 6076
* 5062 17
* 2556 17
+ 6078 6079
= 6080 1
+ 3957 6076
+ 5063 6079
+ 5063 1
= 6083 6084
= 6079 1
* 119 370
* 240 675
= 6088 1955
refl 6087
law 6090
subst 6089 370 1691 3125 6091
spec 3162 5 3163
subst 6086 6087 3072 6092 6093
subst 6086 3072 3015 3090 6094
refl 6082
law 6096
subst 6085 6076 3015 6095 6097
+ 1 6079
= 6080 6099
= 6078 1
* 17 2923
* 104 5119
= 6103 1
* 490 422
spec 2751 422 2752
* 66 422
* 443 420
= 6108 5314
refl 6107
law 6110
subst 6109 66 490 1821 6111
= 1 6108
spec 2764 422 2765
subst 6113 6107 6102 6114 6111
subst 6104 6107 6105 6112 6115
subst 6104 6105 3957 6106 6116
* 17 728
* 104 436
= 6119 319
refl 6118
law 6121
subst 6120 728 2923 5616 6122
spec 5743 5 5744
subst 6101 6118 6102 6123 6124
subst 6101 6102 3957 6117 6125
refl 6077
law 6127
subst 6100 6075 3957 6126 6128
subst 6081 6082 5852 6098 6129
spec 5753 5 5761
subst 6074 6077 5852 6130 6131
= 538 1631
refl 433
law 6134
subst 6133 432 5686 5779 6135
subst 6071 6072 5852 6132 6136
refl 4981
law 6138
subst 6070 433 5852 6137 6139
subst 5851 6064 5853 6069 6140
subst 5851 5853 5070 6063 6141
refl 5848
law 6143
subst 5850 4981 5070 6142 6144
+ 1 4987
= 4988 6146
= 4842 1
+ 5063 2541
* 6149 61
+ 5078 2566
* 6151 490
= 6152 1
* 5063 61
+ 6154 3786
* 5078 490
+ 6156 3789
= 6157 1
+ 5065 3786
+ 5080 3789
= 6160 5090
refl 6159
law 6162
subst 6161 3786 2543 3916 6163
= 6157 3920
= 6156 1
* 5 5062
* 1 6167
* 17 6168
* 17 5077
* 5 6170
* 104 6171
= 6172 1
* 17 6167
* 1 6174
* 104 6170
* 5 6176
= 6177 56
= 6176 1
* 490 5062
spec 2751 5062 2752
* 66 5062
* 443 5077
= 6183 5287
refl 6182
law 6185
subst 6184 66 490 1821 6186
= 1 6183
spec 2764 5062 2765
subst 6188 6182 6174 6189 6186
subst 6179 6182 6180 6187 6190
subst 6179 6180 5064 6181 6191
refl 6175
law 6193
subst 6178 6174 5064 6192 6194
* 1631 6167
spec 1636 6167 1638
* 67 6167
* 140 6170
* 1 6170
= 6199 6200
refl 6198
law 6202
subst 6201 67 1631 1647 6203
= 1 6199
spec 1654 6167 1660
subst 6205 6198 6169 6206 6203
subst 6173 6198 6196 6204 6207
subst 6173 6196 6175 6197 6208
subst 6173 6175 5065 6195 6209
* 5062 61
* 17 6211
* 5077 490
* 104 6213
= 6214 319
= 6213 1
* 1 5423
* 104 6217
* 5 5425
* 119 6219
= 6220 1
* 104 5423
* 1 6222
* 119 5425
* 5 6224
= 6225 56
= 6224 1
* 1633 420
spec 1795 420 1796
* 140 420
* 138 414
= 6231 5307
refl 6230
law 6233
subst 6232 140 1633 1801 6234
= 1 6231
spec 1808 420 1814
subst 6236 6230 6222 6237 6234
subst 6227 6230 6228 6235 6238
subst 6227 6228 6167 6229 6239
refl 6223
law 6241
subst 6226 6222 6167 6240 6242
* 1644 5423
spec 2888 5423 2889
* 319 5423
* 244 5425
* 1 5425
= 6247 6248
refl 6246
law 6250
subst 6249 319 1644 2894 6251
= 1 6247
spec 1657 5423 2899
subst 6253 6246 6218 6254 6251
subst 6221 6246 6244 6252 6255
subst 6221 6244 6223 6245 6256
subst 6221 6223 6168 6243 6257
* 420 61
* 104 6259
* 414 490
* 119 6261
= 6262 317
= 6261 1
* 1 774
* 5 667
= 6266 56
refl 6265
law 6268
subst 6267 774 5423 5444 6269
* 5314 5
spec 5319 5 5320
* 5322 5
* 818 17
= 6274 1631
refl 6273
law 6276
subst 6275 5322 5314 5326 6277
= 1 6274
spec 5333 5 5339
subst 6279 6273 6259 6280 6277
subst 6264 6273 6271 6278 6281
subst 6264 6271 6265 6272 6282
subst 6264 6265 6217 6270 6283
refl 6260
law 6285
subst 6263 6259 6217 6284 6286
* 119 5306
= 5756 6288
spec 1812 420 1813
spec 6289 61 6290
subst 6216 6260 6218 6287 6291
subst 6216 6218 6168 6258 6292
refl 6212
law 6294
subst 6215 6211 6168 6293 6295
* 104 5756
= 6056 6297
spec 1658 5062 1659
spec 6298 61 6299
subst 6166 6212 6169 6296 6300
subst 6166 6169 5065 6210 6301
refl 6155
law 6303
subst 6165 6154 5065 6302 6304
subst 6158 6159 5071 6164 6305
* 6151 1
+ 6056 3910
= 6307 6308
+ 5804 5
* 6310 1
* 5804 1
+ 6312 56
= 6311 6313
all 6314
spec 77 5063 1164
spec 6315 2541 6316
spec 6309 61 6317
subst 6153 6155 5071 6306 6318
* 6149 56
* 6151 66
= 6321 6307
refl 6320
law 6323
subst 6322 56 61 1706 6324
= 4842 3354
= 4841 1
* 5393 104
* 5395 119
= 6329 1
* 5119 104
* 2540 104
+ 6331 6332
* 5123 119
* 2565 119
+ 6334 6335
= 6336 1
+ 5063 6332
+ 5078 6335
+ 5078 1
= 6339 6340
= 6335 1
* 119 453
* 240 554
= 6344 1955
refl 6343
law 6346
subst 6345 453 1743 2973 6347
spec 3902 104 3903
subst 6342 6343 5167 6348 6349
subst 6342 5167 2541 5189 6350
refl 6338
law 6352
subst 6341 6332 2541 6351 6353
+ 1 6335
= 6336 6355
= 6334 1
* 17 535
* 104 415
= 6359 319
refl 6358
law 6361
subst 6360 535 5062 5310 6362
spec 5350 104 5351
subst 6357 6358 5063 6363 6364
refl 6333
law 6366
subst 6356 6331 5063 6365 6367
subst 6337 6338 6149 6354 6368
spec 5457 104 5465
subst 6330 6333 6149 6369 6370
= 4841 1785
refl 4852
law 6373
subst 6372 439 5393 5483 6374
subst 6327 6328 6149 6371 6375
refl 4853
law 6377
subst 6326 4852 6149 6376 6378
subst 6148 6320 6150 6325 6379
subst 6148 6150 5071 6319 6380
refl 4984
law 6382
subst 6147 4853 5071 6381 6383
subst 5058 5848 5795 6145 6384
subst 5058 5795 5067 5847 6385
subst 5058 5067 4985 5794 6386
mp 4986 5057 6387
* 429 319
+ 6389 2438
* 435 319
+ 6391 2439
= 6390 6392
+ 4979 6391
+ 4981 6389
= 6394 6395
* 540 244
+ 4989 6397
* 534 244
+ 4987 6399
= 6398 6400
+ 6399 1
+ 6397 2157
= 6402 6403
imp 6404 4994
imp 6401 6405
* 598 384
+ 5001 6407
* 593 384
+ 4998 6409
= 6408 6410
+ 6409 1
+ 6407 5
= 6412 6413
imp 6414 5006
imp 6411 6415
all 6416
+ 5012 17
* 4888 119
* 6419 358
* 445 4320
* 6421 358
+ 6420 6422
= 6418 6423
+ 6422 1
= 6425 18
+ 6420 5
= 5015 6427
imp 6426 6428
imp 6424 6429
all 6430
all 6431
* 4909 240
* 6433 2481
+ 6434 17
* 5024 240
* 6436 2481
+ 6437 104
= 6435 6438
+ 6434 1
+ 6437 5
= 6440 6441
imp 272 6442
imp 6439 6443
all 6444
all 6445
all 6446
* 5039 273
* 6448 4178
+ 6449 17
= 6450 252
+ 6449 1
= 6452 297
imp 272 6453
imp 6451 6454
all 6455
all 6456
all 6457
all 6458
spec 305 4979 1164
spec 6459 4981 6460
spec 6447 6389 6461
spec 6432 6391 6462
spec 6417 2439 6463
spec 6406 2438 6464
+ 6389 4981
+ 6391 4979
= 6466 6467
+ 6397 4989
= 6402 6469
+ 1 6399
= 6398 6471
imp 6470 6472
+ 5 6407
+ 1 6409
= 6474 6475
imp 6414 6476
all 6477
+ 1 6422
= 307 6479
imp 6426 6480
all 6481
all 6482
spec 313 6389 1164
spec 6483 6391 6484
spec 6478 4979 6485
spec 6473 4981 6486
* 534 1
* 538 1
+ 6488 6489
* 540 1
* 544 1
+ 6491 6492
= 6490 6493
imp 546 6494
+ 593 5
+ 598 5000
= 6496 6497
* 593 1
+ 6499 56
* 598 1
* 5000 1
+ 6501 6502
= 6500 6503
imp 6498 6504
all 6505
+ 6421 5
* 437 4320
+ 6508 17
= 6507 6509
* 6421 1
+ 6511 56
* 6508 1
+ 6513 67
= 6512 6514
imp 6510 6515
all 6516
all 6517
* 361 273
* 416 6519
+ 6520 5
= 6521 315
* 6520 1
+ 6523 56
= 6524 320
imp 6522 6525
all 6526
all 6527
all 6528
spec 326 429 1164
spec 6529 435 6530
spec 6518 440 6531
spec 6506 433 6532
spec 6495 319 6533
mp 442 6534 1164
mp 6468 6487 6535
mp 6396 6465 6536
+ 6399 2161
= 6538 1
* 17 4700
* 1 6540
* 119 361
* 104 6542
* 17 6543
* 1 6544
+ 6541 6545
= 1 6403
= 6403 1
+ 6541 2439
* 240 361
* 119 6550
* 104 6551
* 5 6552
+ 6553 2157
+ 6553 1
= 6554 6555
= 2157 1
* 1689 1570
* 1691 1596
= 6559 1
* 361 1570
* 1 6561
* 356 1596
* 5 6563
= 6564 56
= 6563 1
* 361 1368
* 17 6567
* 356 1595
* 104 6569
= 6570 319
= 6569 1
* 361 119
* 104 6573
* 356 240
* 119 6575
= 6576 317
spec 1723 119 1724
refl 6574
law 6579
subst 6577 6573 6542 6578 6580
* 104 361
* 6582 119
* 2536 1
* 119 1722
= 6584 6585
spec 1812 361 1813
spec 6586 119 6587
* 562 119
* 431 240
= 6590 1938
spec 1723 104 1724
refl 6589
law 6593
subst 6591 562 6582 6592 6594
= 1 6590
* 431 1
* 356 317
= 6597 6598
all 3145
spec 83 361 1164
spec 6600 104 6601
spec 6599 119 6602
subst 6596 6589 6567 6603 6594
subst 6572 6589 6583 6595 6604
subst 6572 6583 6574 6588 6605
subst 6572 6574 6543 6581 6606
refl 6568
law 6608
subst 6571 6567 6543 6607 6609
* 1883 1368
= 2020 3719
spec 1658 361 1659
spec 6612 1368 6613
* 362 1368
* 447 1595
= 6616 4363
spec 1723 17 1724
refl 6615
law 6619
subst 6617 362 1883 6618 6620
= 1 6616
* 447 1
* 356 319
= 6623 6624
spec 6600 17 6601
spec 6625 1368 6626
subst 6622 6615 6561 6627 6620
subst 6566 6615 6611 6621 6628
subst 6566 6611 6568 6614 6629
subst 6566 6568 6544 6610 6630
refl 6562
law 6632
subst 6565 6561 6544 6631 6633
* 1691 1
* 5 1722
= 6635 6636
spec 82 361 1637
spec 6637 1570 6638
subst 6560 6562 6545 6634 6639
* 1689 2192
* 1691 2156
= 6642 6635
refl 6641
law 6644
subst 6643 2192 1570 4436 6645
= 2157 4440
refl 2439
law 6648
subst 6647 1718 1689 1725 6649
subst 6557 6641 6558 6646 6650
subst 6557 6558 6545 6640 6651
refl 6549
law 6653
subst 6556 2439 6545 6652 6654
+ 1 2157
= 6403 6656
= 6397 1
* 17 4328
* 6659 1644
* 104 6550
* 6661 2070
= 6662 1
* 1 4700
* 17 6664
* 5 6551
* 104 6666
= 6667 1
* 1631 4700
spec 1636 4700 1638
* 67 4700
* 140 6551
* 1 6551
= 6672 6673
refl 6671
law 6675
subst 6674 67 1631 1647 6676
= 1 6672
spec 1654 4700 1660
subst 6678 6671 6665 6679 6676
subst 6668 6671 6669 6677 6680
subst 6668 6669 6541 6670 6681
* 4328 1644
* 17 6683
* 6550 2070
* 104 6685
= 6686 319
= 6685 1
* 1 1573
* 119 6689
* 5 6542
* 240 6691
= 6692 1
* 119 1573
* 1 6694
* 240 6542
* 5 6696
= 6697 56
= 6696 1
* 1368 363
spec 4426 363 4427
* 380 363
* 605 361
= 6703 1689
refl 6702
law 6705
subst 6704 380 1368 4432 6706
= 1 6703
spec 5184 363 5185
subst 6708 6702 6694 6709 6706
subst 6699 6702 6700 6707 6710
subst 6699 6700 4700 6701 6711
refl 6695
law 6713
subst 6698 6694 4700 6712 6714
* 1785 1573
spec 3097 1573 3098
* 317 1573
* 241 6542
* 1 6542
= 6719 6720
refl 6718
law 6722
subst 6721 317 1785 3104 6723
= 1 6719
spec 1811 1573 3109
subst 6725 6718 6690 6726 6723
subst 6693 6718 6716 6724 6727
subst 6693 6716 6695 6717 6728
subst 6693 6695 6664 6715 6729
* 363 1644
* 119 6731
* 361 2070
* 240 6733
= 6734 1955
= 6733 1
* 1 364
* 5 6573
= 6738 56
spec 1997 104 1998
refl 6737
law 6741
subst 6739 364 1573 6740 6742
* 1642 104
= 1615 1719
spec 82 363 1637
spec 6745 104 6746
* 1669 104
* 379 119
= 6749 1785
refl 6748
law 6751
subst 6750 1669 1642 1999 6752
= 1 6749
* 370 1
* 356 56
= 6755 6756
all 6757
spec 83 363 1164
spec 6758 1 6759
spec 4347 104 6760
subst 6754 6748 6731 6761 6752
subst 6736 6748 6744 6753 6762
subst 6736 6744 6737 6747 6763
subst 6736 6737 6689 6743 6764
refl 6732
law 6766
subst 6735 6731 6689 6765 6767
* 6550 1
* 240 1718
= 6769 6770
spec 2089 363 2090
spec 6771 1644 6772
subst 6688 6732 6690 6768 6773
subst 6688 6690 6664 6730 6774
refl 6684
law 6776
subst 6687 6683 6664 6775 6777
* 6661 1
* 104 6769
= 6779 6780
spec 1658 4328 1659
spec 6781 1644 6782
subst 6663 6684 6665 6778 6783
subst 6663 6665 6541 6682 6784
* 6659 319
* 6661 244
= 6787 6779
refl 6786
law 6789
subst 6788 319 1644 2894 6790
= 6397 5390
= 540 1
= 1201 1
* 17 2481
* 104 4178
= 6796 319
spec 1997 119 1998
refl 6795
law 6799
subst 6797 2481 4328 6798 6800
* 4305 119
* 6582 1
* 104 1718
= 6803 6804
spec 1658 363 1659
spec 6805 119 6806
* 461 119
* 562 240
= 6809 1938
spec 1997 17 1998
refl 6808
law 6812
subst 6810 461 4305 6811 6813
= 1 6809
* 562 1
* 361 319
= 6816 6817
spec 6758 17 6759
spec 6818 119 6819
subst 6815 6808 1191 6820 6813
subst 6794 6808 6802 6814 6821
subst 6794 6802 6795 6807 6822
subst 6794 6795 6659 6801 6823
= 540 1718
refl 435
law 6826
subst 6825 138 1186 2066 6827
subst 6793 1191 6659 6824 6828
refl 6391
law 6830
subst 6792 435 6659 6829 6831
subst 6658 6786 6660 6791 6832
subst 6658 6660 6541 6785 6833
refl 6392
law 6835
subst 6657 6391 6541 6834 6836
subst 6548 6549 6546 6655 6837
subst 6547 6392 6546 6838 6836
+ 6545 6541
* 240 356
* 119 6841
* 104 6842
* 5 6843
+ 6844 1
+ 1 6844
= 6845 6846
spec 15 6545 1164
spec 6847 6541 6848
+ 6545 2438
+ 6844 2161
= 6851 6845
= 2161 1
* 1642 1570
* 1555 1596
= 6855 1
* 363 1570
* 1 6857
* 361 1596
* 5 6859
= 6860 56
= 6859 1
* 17 1369
* 361 1595
* 104 6864
= 6865 319
= 6864 1
* 119 4178
= 6868 317
refl 4803
law 6870
subst 6869 2481 4328 6798 6871
* 1573 119
* 6542 1
* 119 1718
= 6874 6875
spec 1812 363 1813
spec 6876 119 6877
* 6573 240
= 6879 1938
refl 4811
law 6881
subst 6880 364 1573 6740 6882
= 1 6879
* 6573 1
* 361 317
= 6885 6886
spec 6758 104 6759
spec 6887 119 6888
subst 6884 4811 1369 6889 6882
subst 6867 4811 6873 6883 6890
subst 6867 6873 4803 6878 6891
subst 6867 4803 4700 6872 6892
refl 6863
law 6894
subst 6866 1369 4700 6893 6895
* 4305 1368
spec 6805 1368 6806
* 461 1368
* 562 1595
= 6900 4363
refl 6899
law 6902
subst 6901 461 4305 6811 6903
= 1 6900
spec 6818 1368 6819
subst 6905 6899 6857 6906 6903
subst 6862 6899 6897 6904 6907
subst 6862 6897 6863 6898 6908
subst 6862 6863 6540 6896 6909
refl 6858
law 6911
subst 6861 6857 6540 6910 6912
spec 6745 1570 6746
subst 6856 6858 6541 6913 6914
* 1642 2192
* 1555 2156
= 6917 1615
refl 6916
law 6919
subst 6918 2192 1570 4436 6920
= 2161 4440
refl 2438
law 6923
subst 6922 1669 1642 1999 6924
subst 6853 6916 6854 6921 6925
subst 6853 6854 6541 6915 6926
refl 6850
law 6928
subst 6852 2438 6541 6927 6929
+ 1 2161
= 6538 6931
= 6399 1
* 17 6542
* 6934 1644
* 104 6841
* 6936 2070
= 6937 1
* 1 6543
* 17 6939
* 5 6842
* 104 6941
= 6942 1
* 1631 6543
spec 1636 6543 1638
* 67 6543
* 140 6842
* 1 6842
= 6947 6948
refl 6946
law 6950
subst 6949 67 1631 1647 6951
= 1 6947
spec 1654 6543 1660
subst 6953 6946 6940 6954 6951
subst 6943 6946 6944 6952 6955
subst 6943 6944 6545 6945 6956
* 6542 1644
* 17 6958
* 6841 2070
* 104 6960
= 6961 319
= 6960 1
* 1 6582
* 119 6964
* 240 3015
= 6966 1
* 119 6582
* 1 6968
* 240 2536
* 5 6970
= 6971 56
= 6970 1
* 1368 361
spec 4426 361 4427
* 380 361
* 605 356
= 6977 1702
refl 6976
law 6979
subst 6978 380 1368 4432 6980
= 1 6977
spec 5184 361 5185
subst 6982 6976 6968 6983 6980
subst 6973 6976 6974 6981 6984
subst 6973 6974 6543 6975 6985
refl 6969
law 6987
subst 6972 6968 6543 6986 6988
* 1785 6582
spec 3097 6582 3098
* 317 6582
* 241 2536
* 1 2536
= 6993 6994
refl 6992
law 6996
subst 6995 317 1785 3104 6997
= 1 6993
spec 1811 6582 3109
subst 6999 6992 6965 7000 6997
subst 6967 6992 6990 6998 7001
subst 6967 6990 6969 6991 7002
subst 6967 6969 6939 6989 7003
* 361 1644
* 119 7005
* 240 3556
= 7007 1955
= 3556 1
* 1 562
= 3562 56
refl 7010
law 7012
subst 7011 562 6582 6592 7013
* 1689 104
spec 6637 104 6638
* 1718 104
= 3574 1785
refl 7017
law 7019
subst 7018 1718 1689 1725 7020
= 1 3574
spec 6600 1 6601
spec 6757 104 7023
subst 7022 7017 7005 7024 7020
subst 7009 7017 7015 7021 7025
subst 7009 7015 7010 7016 7026
subst 7009 7010 6964 7014 7027
refl 7006
law 7029
subst 7008 7005 6964 7028 7030
* 6841 1
* 240 1722
= 7032 7033
spec 2089 361 2090
spec 7034 1644 7035
subst 6963 7006 6965 7031 7036
subst 6963 6965 6939 7004 7037
refl 6959
law 7039
subst 6962 6958 6939 7038 7040
* 6936 1
* 104 7032
= 7042 7043
spec 1658 6542 1659
spec 7044 1644 7045
subst 6938 6959 6940 7041 7046
subst 6938 6940 6545 6957 7047
* 6934 319
* 6936 244
= 7050 7042
refl 7049
law 7052
subst 7051 319 1644 2894 7053
= 6399 5390
= 534 1
= 1197 1
* 17 6573
* 104 6575
= 7059 319
refl 7058
law 7061
subst 7060 6573 6542 6578 7062
* 1883 119
spec 6612 119 6613
* 362 119
* 447 240
= 7067 1938
refl 7066
law 7069
subst 7068 362 1883 6618 7070
= 1 7067
spec 6625 119 6626
subst 7072 7066 1187 7073 7070
subst 7057 7066 7064 7071 7074
subst 7057 7064 7058 7065 7075
subst 7057 7058 6934 7063 7076
= 534 1722
refl 429
law 7079
subst 7078 138 1186 2066 7080
subst 7056 1187 6934 7077 7081
refl 6389
law 7083
subst 7055 429 6934 7082 7084
subst 6933 7049 6935 7054 7085
subst 6933 6935 6545 7048 7086
refl 6390
law 7088
subst 6932 6389 6545 7087 7089
subst 6539 6850 6840 6930 7090
subst 6539 6840 6546 6849 7091
subst 6539 6546 6392 6839 7092
mp 6393 6537 7093
mp 4983 6388 7094
mp 4858 4978 7095
+ 4841 2289
+ 7097 1
+ 4845 2293
= 7098 7099
imp 7100 86
all 7101
imp 7102 86
+ 4862 2314
+ 7104 1
+ 4866 2319
= 7105 7106
imp 7107 86
all 7108
imp 7109 86
* 4862 5
* 2314 5
+ 7111 7112
+ 7113 1
* 4866 5
* 2319 5
+ 7115 7116
= 7114 7117
imp 7118 86
all 7119
imp 7120 86
imp 7110 7121
+ 4884 17
+ 7123 1
+ 4889 2350
= 7124 7125
imp 7126 86
all 7127
imp 7128 86
* 4884 5
+ 7130 66
+ 7131 1
* 4889 5
* 2350 5
+ 7133 7134
= 7132 7135
imp 7136 86
all 7137
imp 7138 86
imp 7129 7139
all 7140
+ 4910 17
+ 7142 1
+ 5025 104
= 7143 7144
imp 7145 86
all 7146
imp 7147 86
* 4910 5
+ 7149 66
+ 7150 1
* 5025 5
+ 7152 140
= 7151 7153
imp 7154 86
all 7155
imp 7156 86
imp 7148 7157
all 7158
all 7159
+ 5040 17
+ 7161 1
= 7162 252
imp 7163 86
all 7164
imp 7165 86
* 5040 5
+ 7167 66
+ 7168 1
= 7169 245
imp 7170 86
all 7171
imp 7172 86
imp 7166 7173
all 7174
all 7175
all 7176
spec 354 4852 1164
spec 7177 4855 7178
spec 7160 2300 7179
spec 7141 2304 7180
spec 7122 56 7181
* 1227 240
* 1390 273
+ 7183 7184
+ 7185 1
* 1223 240
* 1394 273
+ 7187 7188
= 7186 7189
imp 7190 86
all 7191
imp 7192 86
imp 533 7193
+ 656 582
+ 7195 1
+ 650 586
= 7196 7197
imp 7198 86
all 7199
imp 7200 86
+ 908 657
* 7202 17
* 1410 363
+ 7203 7204
+ 7205 1
+ 863 651
* 7207 17
* 1414 363
+ 7208 7209
= 7206 7210
imp 7211 86
all 7212
imp 7213 86
imp 7201 7214
all 7215
+ 713 541
+ 7217 1
+ 656 813
= 7218 7219
imp 7220 86
all 7221
imp 7222 86
+ 1256 535
* 7224 17
* 1414 104
+ 7225 7226
+ 7227 1
+ 908 553
* 7229 17
* 1427 104
+ 7230 7231
= 7228 7232
imp 7233 86
all 7234
imp 7235 86
imp 7223 7236
all 7237
all 7238
+ 763 813
+ 7240 1
+ 713 858
= 7241 7242
imp 7243 86
all 7244
imp 7245 86
+ 1272 541
* 7247 17
+ 863 138
* 7249 104
+ 7248 7250
+ 7251 1
+ 1256 380
* 7253 17
* 1441 104
+ 7254 7255
= 7252 7256
imp 7257 86
all 7258
imp 7259 86
imp 7246 7260
all 7261
all 7262
all 7263
+ 806 858
+ 7265 1
+ 763 903
= 7266 7267
imp 7268 86
all 7269
imp 7270 86
+ 1290 371
* 7272 17
+ 908 138
* 7274 104
+ 7273 7275
+ 7276 1
+ 1272 380
* 7278 17
* 1477 104
+ 7279 7280
= 7277 7281
imp 7282 86
all 7283
imp 7284 86
imp 7271 7285
all 7286
all 7287
all 7288
all 7289
+ 851 358
+ 7291 1
+ 806 947
= 7292 7293
imp 7294 86
all 7295
imp 7296 86
+ 1311 371
* 7298 17
+ 7299 376
+ 7300 1
+ 1290 380
* 7302 17
* 1295 104
+ 7303 7304
= 7301 7305
imp 7306 86
all 7307
imp 7308 86
imp 7297 7309
all 7310
all 7311
all 7312
all 7313
all 7314
+ 897 358
+ 7316 1
+ 851 364
= 7317 7318
imp 7319 86
all 7320
imp 7321 86
+ 1330 371
* 7323 17
+ 7324 376
+ 7325 1
+ 1311 380
* 7327 17
+ 7328 386
= 7326 7329
imp 7330 86
all 7331
imp 7332 86
imp 7322 7333
all 7334
all 7335
all 7336
all 7337
all 7338
all 7339
+ 941 358
+ 7341 1
= 7342 365
imp 7343 86
all 7344
imp 7345 86
* 885 5
+ 7347 371
* 7348 17
+ 7349 376
+ 7350 1
= 7351 387
imp 7352 86
all 7353
imp 7354 86
imp 7346 7355
all 7356
all 7357
all 7358
all 7359
all 7360
all 7361
all 7362
spec 400 420 1164
spec 7363 422 7364
spec 7340 416 7365
spec 7315 445 7366
spec 7290 437 7367
spec 7264 356 7368
spec 7239 119 7369
spec 7216 104 7370
spec 7194 17 7371
mp 428 7372 1164
mp 7103 7182 7373
mp 4851 7096 7374
mp 2299 4840 7375
mp 2167 2288 7376
intro 7377
intro 7378
intro 7379
intro 7380
intro 7381
intro 7382
intro 7383
intro 7384
gen 7385
gen 7386
gen 7387
gen 7388
gen 7389
gen 7390
gen 7391
gen 7392
gen 7393
gen 7394
gen 7395
gen 7396
gen 7397
gen 7398
gen 7399
mp 489 2155 7400
intro 7401
* 359 5
* 276 104
* 7404 17
+ 7403 7405
+ 7406 1
= 7407 387
imp 7408 86
all 7409
imp 7410 86
= 378 7406
imp 7412 86
all 7413
imp 7414 86
+ 675 592
* 7416 104
+ 461 371
* 7418 119
+ 7417 7419
+ 7420 1
+ 453 2481
* 7422 17
+ 273 240
* 7424 119
* 7425 104
+ 7423 7426
= 7421 7427
imp 7428 86
all 7429
imp 7430 86
+ 7427 1
= 7432 5
imp 7433 86
all 7434
imp 7435 86
= 7421 5
imp 7437 86
all 7438
imp 7439 86
imp 7436 7440
imp 7431 7441
+ 1669 443
* 7443 5
+ 1665 244
* 7445 17
+ 7444 7446
+ 2193 4320
* 7448 119
+ 562 592
* 7450 240
+ 7449 7451
+ 7452 1
= 7453 17
imp 7454 86
all 7455
imp 7456 86
= 7453 5
imp 7458 86
all 7459
imp 7460 86
imp 100 7461
imp 7457 7462
all 7463
+ 379 384
* 7465 1
* 252 17
* 7467 5
+ 7466 7468
+ 1718 138
* 7470 5
+ 1955 140
* 7472 17
+ 7471 7473
spec 117 7474 1164
spec 7464 7469 7475
spec 7442 7447 7476
= 7474 7469
= 377 1
imp 7479 7440
spec 102 7474 1164
spec 7480 7469 7481
+ 1559 1876
+ 1875 7483
+ 1556 7484
= 1 7406
= 7406 1
+ 1556 1875
+ 7488 7483
+ 1572 1886
+ 7490 1
+ 1886 1
+ 1572 7492
= 7491 7493
* 17 1743
+ 7495 5
+ 7496 1
+ 7495 8
= 7497 7498
all 7499
spec 23 1556 1164
spec 7500 1875 7501
spec 7494 7483 7502
+ 7488 7468
+ 7490 7405
= 7505 7491
= 7405 1
+ 1358 1186
* 7508 5
+ 1368 1196
* 7510 17
= 7511 1
* 1358 5
* 1186 5
+ 7513 7514
* 1196 17
+ 4391 7516
= 7517 1
+ 1559 7514
+ 1570 7516
= 7520 1584
= 7516 1
* 17 2070
* 104 1874
= 7524 1
* 490 119
spec 2751 119 2752
* 66 119
* 443 240
= 7529 1938
refl 7528
law 7531
subst 7530 66 490 1821 7532
= 1 7529
spec 2764 119 2765
subst 7534 7528 7523 7535 7532
subst 7525 7528 7526 7533 7536
subst 7525 7526 1876 7527 7537
* 17 244
* 104 384
= 7540 319
refl 7539
law 7542
subst 7541 244 2070 2078 7543
* 1196 1
* 104 1955
= 7545 7546
spec 1658 119 1659
spec 7547 5 7548
subst 7522 7539 7523 7544 7549
subst 7522 7523 1876 7538 7550
refl 7519
law 7552
subst 7521 7514 1876 7551 7553
+ 1 7516
= 7517 7555
= 4391 1
* 17 1633
= 4394 1
* 490 104
spec 2751 104 2752
* 66 104
= 4403 1785
refl 7562
law 7564
subst 7563 66 490 1821 7565
= 1 4403
spec 2764 104 2765
subst 7567 7562 7558 7568 7565
subst 7559 7562 7560 7566 7569
subst 7559 7560 1559 7561 7570
* 17 140
= 4418 319
refl 7572
law 7574
subst 7573 140 1633 1801 7575
spec 4400 5 4401
subst 7557 7572 7558 7576 7577
subst 7557 7558 1559 7571 7578
refl 7515
law 7580
subst 7556 7513 1559 7579 7581
subst 7518 7519 7483 7554 7582
* 7510 1
+ 4398 7545
= 7584 7585
+ 1595 5
* 7587 1
+ 4424 56
= 7588 7589
all 7590
spec 77 1358 1164
spec 7591 1186 7592
spec 7586 5 7593
subst 7512 7515 7483 7583 7594
= 7405 1631
= 7404 1
+ 104 119
* 7598 17
* 328 104
= 7600 1
+ 443 138
+ 380 371
= 7603 1
+ 1358 138
+ 1368 371
+ 1368 1
= 7606 7607
refl 7605
law 7609
subst 7608 138 1186 2066 7610
+ 1 371
= 7603 7612
refl 7602
law 7614
subst 7613 443 1358 1788 7615
subst 7604 7605 7508 7611 7616
* 328 1
+ 317 1955
= 7618 7619
+ 240 5
* 7621 1
+ 1955 56
= 7622 7623
all 7624
spec 77 104 1164
spec 7625 119 7626
spec 7620 17 7627
subst 7601 7602 7508 7617 7628
= 7404 1644
+ 1 240
= 296 7631
spec 15 119 1164
spec 7632 104 7633
refl 7467
law 7635
subst 7630 252 7598 7634 7636
subst 7597 7599 7508 7629 7637
refl 7468
law 7639
subst 7596 7467 7508 7638 7640
subst 7507 7509 7483 7595 7641
refl 7504
law 7643
subst 7506 7468 7483 7642 7644
+ 1 7405
= 7406 7646
= 7403 1
+ 1555 1874
* 7649 1
+ 1571 1885
* 7651 5
= 7652 1
+ 1615 1928
+ 1618 1931
= 7655 1
+ 1556 1928
+ 1572 1931
= 7658 1582
refl 7657
law 7660
subst 7659 1928 1875 1971 7661
= 7655 1975
refl 7654
law 7664
subst 7663 1615 1556 1735 7665
subst 7656 7657 7488 7662 7666
* 7651 1
+ 1729 1965
= 7668 7669
spec 1749 1874 1750
spec 7670 1 7671
subst 7653 7654 7488 7667 7672
= 7403 61
= 359 1
+ 1555 384
+ 1571 358
= 7677 1758
refl 7676
law 7679
subst 7678 384 1874 2045 7680
= 359 2116
refl 7465
law 7683
subst 7682 379 1555 1766 7684
subst 7675 7676 7649 7681 7685
refl 7466
law 7687
subst 7674 7465 7649 7686 7688
subst 7648 7650 7488 7673 7689
refl 7469
law 7691
subst 7647 7466 7488 7690 7692
subst 7487 7504 7489 7645 7693
subst 7487 7489 7485 7503 7694
subst 7486 7469 7485 7695 7692
+ 1556 1876
+ 1875 1559
+ 7697 7698
+ 1572 1882
+ 1886 1570
+ 7700 7701
= 7702 1
+ 1876 7698
+ 1556 7704
+ 1882 7701
+ 1572 7706
= 7707 1582
= 7706 1
+ 1876 1559
+ 1875 7710
+ 1882 1570
+ 1886 7712
= 7713 7492
spec 1898 1559 1899
refl 7711
law 7716
subst 7714 7710 7483 7715 7717
+ 1882 7492
+ 1886 1896
= 7719 7720
spec 1913 1875 1914
spec 7721 1559 7722
subst 7709 7711 7484 7718 7723
refl 7705
law 7725
subst 7708 7704 7484 7724 7726
+ 7700 1
+ 1572 1896
= 7728 7729
spec 7500 1876 7501
spec 7730 7698 7731
subst 7703 7705 7485 7727 7732
+ 7697 7473
+ 7700 376
= 7735 7728
= 376 1
+ 1938 1633
* 7738 17
+ 1212 1186
* 7740 104
= 7741 1
* 1938 17
+ 7743 1792
* 1212 104
* 1186 104
+ 7745 7746
= 7747 1
+ 1875 1792
+ 1886 7746
= 7750 7492
= 7746 1
subst 7752 1782 1559 1791 1797
refl 7749
law 7754
subst 7751 1792 1559 7753 7755
+ 1 7746
= 7747 7757
= 7745 1
* 5 358
= 7760 56
refl 2861
law 7762
subst 7761 384 1874 2045 7763
* 1212 1
* 5 1665
= 7765 7766
spec 82 240 1637
spec 7767 17 7768
subst 7759 2861 1875 7764 7769
refl 7744
law 7771
subst 7758 7743 1875 7770 7772
subst 7748 7749 7698 7756 7773
* 7740 1
+ 7765 1793
= 7775 7776
+ 4305 5
* 7778 1
+ 4381 56
= 7779 7780
all 7781
spec 77 1938 1164
spec 7782 1633 7783
spec 7777 17 7784
subst 7742 7744 7698 7774 7785
= 376 1644
= 375 1
+ 1938 140
+ 1212 138
+ 1212 1
= 7790 7791
refl 7789
law 7793
subst 7792 140 1633 1801 7794
+ 1 138
= 375 7796
refl 7472
law 7798
subst 7797 1955 1938 1961 7799
subst 7788 7789 7738 7795 7800
refl 7473
law 7802
subst 7787 7472 7738 7801 7803
subst 7737 7739 7698 7786 7804
refl 7734
law 7806
subst 7736 7473 7698 7805 7807
+ 1 376
= 377 7809
= 373 1
+ 1689 1186
* 7812 5
+ 1691 1196
* 7814 17
= 7815 1
* 1689 5
+ 7817 7514
* 1691 17
+ 7819 7516
= 7820 1
+ 1556 7514
+ 1572 7516
= 7823 1582
refl 7822
law 7825
subst 7824 7514 1876 7551 7826
= 7820 7555
= 7819 1
* 1 379
* 5 357
= 7831 56
refl 7830
law 7833
subst 7832 379 1555 1766 7834
spec 6637 5 6638
subst 7829 7830 1556 7835 7836
refl 7818
law 7838
subst 7828 7817 1556 7837 7839
subst 7821 7822 7697 7827 7840
* 7814 1
+ 6635 7545
= 7842 7843
+ 3068 5
* 7845 1
+ 3569 56
= 7846 7847
all 7848
spec 77 1689 1164
spec 7849 1186 7850
spec 7844 5 7851
subst 7816 7818 7697 7841 7852
= 373 1631
= 372 1
+ 1689 138
+ 1691 371
+ 1691 1
= 7857 7858
refl 7856
law 7860
subst 7859 138 1186 2066 7861
= 372 7612
refl 7470
law 7864
subst 7863 1718 1689 1725 7865
subst 7855 7856 7812 7862 7866
refl 7471
law 7868
subst 7854 7470 7812 7867 7869
subst 7811 7813 7697 7853 7870
refl 7474
law 7872
subst 7810 7471 7697 7871 7873
subst 7479 7734 7699 7808 7874
subst 7479 7699 7485 7733 7875
subst 7479 7485 7469 7696 7876
mp 7478 7482 7877
mp 7415 7477 7878
* 365 5
+ 7880 7405
+ 7881 1
= 7882 387
imp 7883 86
all 7884
imp 7885 86
= 7407 7881
imp 7887 86
all 7888
imp 7889 86
+ 447 6573
* 7891 17
+ 7892 7426
= 7432 7893
imp 7894 86
all 7895
imp 7896 86
+ 7893 1
= 7898 5
imp 7899 86
all 7900
imp 7901 86
imp 7902 7436
imp 7897 7903
+ 554 4178
* 7905 104
+ 363 273
* 7907 240
* 7908 119
+ 7906 7909
+ 7910 1
= 7911 17
imp 7912 86
all 7913
imp 7914 86
= 7911 5
imp 7916 86
all 7917
imp 7918 86
imp 100 7919
imp 7915 7920
all 7921
+ 383 458
* 7923 1
+ 7924 7468
spec 117 7469 1164
spec 7922 7925 7926
spec 7904 7447 7927
+ 7405 1
= 7929 7405
imp 7930 86
all 7931
imp 7932 86
+ 7403 1
= 7934 7880
imp 7935 86
all 7936
imp 7937 86
+ 7423 1
= 7939 7892
imp 7940 86
all 7941
imp 7942 86
+ 7426 1
= 7944 5
imp 7945 86
all 7946
imp 7947 86
+ 7892 5
= 7432 7949
imp 7950 86
all 7951
imp 7952 86
imp 7948 7953
imp 7943 7954
+ 7906 1
+ 438 6575
* 7957 104
= 7956 7958
imp 7959 86
all 7960
imp 7961 86
+ 7906 17
+ 7963 1
+ 7958 5
= 7964 7965
imp 7966 86
all 7967
imp 7968 86
imp 100 7969
imp 7962 7970
all 7971
+ 417 4194
* 7973 119
+ 7974 1
= 7975 104
imp 7976 86
all 7977
imp 7978 86
+ 7974 17
+ 7980 1
= 7981 127
imp 7982 86
all 7983
imp 7984 86
imp 100 7985
imp 7979 7986
all 7987
all 7988
spec 136 7466 1164
spec 7989 7924 7990
spec 7972 7468 7991
spec 7955 7468 7992
+ 7422 1
= 7994 7891
imp 7995 86
all 7996
imp 7997 86
* 7891 5
= 7939 7999
imp 8000 86
all 8001
imp 8002 86
imp 100 8003
imp 7998 8004
+ 7905 1
= 8006 7957
imp 8007 86
all 8008
imp 8009 86
* 7905 17
+ 8011 1
* 7957 5
= 8012 8013
imp 8014 86
all 8015
imp 8016 86
imp 100 8017
imp 8010 8018
all 8019
+ 7973 1
= 8021 104
imp 8022 86
all 8023
imp 8024 86
* 7973 17
+ 8026 1
= 8027 140
imp 8028 86
all 8029
imp 8030 86
imp 100 8031
imp 8025 8032
all 8033
all 8034
spec 149 7465 1164
spec 8035 7923 8036
spec 8020 1 8037
spec 8005 1 8038
mp 369 8039 1164
spec 89 1 1164
mp 89 8040 8041
mp 7938 7993 8042
spec 89 7468 1164
mp 7933 8043 8044
mp 7890 7928 8045
= 7925 7447
= 7881 1
imp 8048 7902
spec 102 7925 1164
spec 8049 7447 8050
+ 1558 7483
+ 1873 8052
= 1 387
= 387 1
+ 1873 1559
+ 1558 1876
+ 8056 8057
+ 1884 1570
+ 1574 1882
+ 8059 8060
= 8061 1
+ 1559 8057
+ 1873 8063
+ 1570 8060
+ 1884 8065
= 8066 1894
+ 1574 1
+ 1570 8068
+ 1574 1584
= 8069 8070
spec 1601 1558 1602
spec 8071 1876 8072
refl 8064
law 8074
subst 8067 8063 8052 8073 8075
+ 8059 1
+ 1884 1584
= 8077 8078
* 17 2017
+ 8080 5
+ 8081 1
+ 8080 8
= 8082 8083
all 8084
spec 23 1873 1164
spec 8085 1559 8086
spec 8079 8057 8087
subst 8062 8064 8053 8076 8088
+ 8056 7446
+ 8059 386
= 8091 8077
= 386 1
+ 1626 2070
* 8094 17
* 1922 104
= 8096 1
* 1626 17
+ 8098 2071
* 1628 104
+ 8100 4574
= 8101 1
+ 1558 2071
+ 1574 4574
= 8104 8068
= 4574 1
subst 8106 2061 1876 2069 2074
refl 8103
law 8108
subst 8105 2071 1876 8107 8109
+ 1 4574
= 8101 8111
= 8100 1
* 1 458
* 5 364
= 8115 56
refl 8114
law 8117
subst 8116 458 1557 1760 8118
= 1927 1994
spec 82 273 1637
spec 8120 17 8121
subst 8113 8114 1558 8119 8122
refl 8099
law 8124
subst 8112 8098 1558 8123 8125
subst 8102 8103 8057 8110 8126
= 1923 1929
+ 1883 5
* 8129 1
+ 2003 56
= 8130 8131
all 8132
spec 77 1626 1164
spec 8133 2070 8134
spec 8128 17 8135
subst 8097 8099 8057 8127 8136
= 386 1644
= 385 1
+ 1626 244
+ 1628 1
= 2109 8141
refl 8140
law 8143
subst 8142 244 2070 2078 8144
+ 1 384
= 385 8146
refl 7445
law 8148
subst 8147 1665 1626 1672 8149
subst 8139 8140 8094 8145 8150
refl 7446
law 8152
subst 8138 7445 8094 8151 8153
subst 8093 8095 8057 8137 8154
refl 8090
law 8156
subst 8092 7446 8057 8155 8157
+ 1 386
= 387 8159
= 382 1
+ 1642 1358
* 8162 5
+ 1555 1368
* 8164 17
= 8165 1
* 1642 5
+ 8167 7513
* 1555 17
+ 8169 4391
= 8170 1
+ 1873 7513
+ 1884 4391
= 8173 1894
refl 8172
law 8175
subst 8174 7513 1559 7579 8176
+ 1 4391
= 8170 8178
= 8169 1
* 1 383
* 5 362
= 8182 56
refl 8181
law 8184
subst 8183 383 1628 2039 8185
spec 6745 5 6746
subst 8180 8181 1873 8186 8187
refl 8168
law 8189
subst 8179 8167 1873 8188 8190
subst 8171 8172 8056 8177 8191
* 8164 1
+ 1615 4398
= 8193 8194
+ 1571 5
* 8196 1
+ 1729 56
= 8197 8198
all 8199
spec 77 1642 1164
spec 8200 1358 8201
spec 8195 5 8202
subst 8166 8168 8056 8192 8203
= 382 1631
= 381 1
+ 1642 443
+ 1555 380
+ 1555 1
= 8208 8209
refl 8207
law 8211
subst 8210 443 1358 1788 8212
+ 1 380
= 381 8214
refl 7443
law 8216
subst 8215 1669 1642 1999 8217
subst 8206 8207 8162 8213 8218
refl 7444
law 8220
subst 8205 7443 8162 8219 8221
subst 8161 8163 8056 8204 8222
refl 7447
law 8224
subst 8160 7444 8056 8223 8225
subst 8055 8090 8058 8158 8226
subst 8055 8058 8053 8089 8227
subst 8054 7447 8053 8228 8225
+ 1873 1558
+ 8230 7483
+ 1884 1574
+ 8232 1
+ 1884 8068
= 8233 8234
spec 8085 1558 8086
spec 8235 7483 8236
+ 8230 7468
+ 8232 7405
= 8239 8233
refl 8238
law 8241
subst 8240 7468 7483 7642 8242
= 7881 7646
= 7880 1
+ 1628 1557
* 8246 1
+ 1883 1573
* 8248 5
= 8249 1
+ 1927 1616
+ 1930 1619
= 8252 1
+ 1873 1616
+ 1884 1619
= 8255 1894
refl 8254
law 8257
subst 8256 1616 1558 1682 8258
= 8252 1686
refl 8251
law 8261
subst 8260 1927 1873 2009 8262
subst 8253 8254 8230 8259 8263
* 8248 1
+ 2003 1676
= 8265 8266
spec 2023 1557 2024
spec 8267 1 8268
subst 8250 8251 8230 8264 8269
= 7880 61
= 365 1
+ 1628 458
+ 1883 364
= 8274 2111
refl 8273
law 8276
subst 8275 458 1557 1760 8277
= 365 1764
refl 7923
law 8280
subst 8279 383 1628 2039 8281
subst 8272 8273 8246 8278 8282
refl 7924
law 8284
subst 8271 7923 8246 8283 8285
subst 8245 8247 8230 8270 8286
refl 7925
law 8288
subst 8244 7924 8230 8287 8289
subst 8048 8238 8231 8243 8290
subst 8048 8231 8053 8237 8291
subst 8048 8053 7447 8229 8292
mp 8047 8051 8293
mp 7886 8046 8294
mp 7411 7879 8295
intro 8296
gen 8297
gen 8298
gen 8299
gen 8300
gen 8301
gen 8302
gen 8303
gen 8304
gen 8305
mp 401 7402 8306
intro 8307
* 250 5
+ 8309 1
= 8310 245
imp 8311 86
all 8312
imp 8313 86
= 243 8309
imp 8315 86
all 8316
imp 8317 86
+ 458 443
+ 8319 1
* 274 17
= 8320 8321
imp 8322 86
all 8323
imp 8324 86
+ 8321 1
= 8326 5
imp 8327 86
all 8328
imp 8329 86
= 8320 5
imp 8331 86
all 8332
imp 8333 86
imp 8330 8334
imp 8325 8335
+ 364 380
+ 8337 1
= 8338 17
imp 8339 86
all 8340
imp 8341 86
= 8338 5
imp 8343 86
all 8344
imp 8345 86
imp 100 8346
imp 8342 8347
all 8348
* 297 1
spec 117 318 1164
spec 8349 8350 8351
spec 8336 320 8352
= 318 8350
= 242 1
imp 8355 8334
spec 102 318 1164
spec 8356 8350 8357
+ 61 1785
= 1 8309
= 8309 1
+ 5 119
* 8362 1
* 335 5
= 8364 1
+ 56 317
+ 66 241
= 8367 1
+ 61 317
+ 490 241
+ 490 1
= 8370 8371
refl 8369
law 8373
subst 8372 317 1785 3104 8374
+ 1 241
= 8367 8376
refl 8366
law 8378
subst 8377 56 61 1706 8379
subst 8368 8369 8359 8375 8380
* 335 1
+ 67 1955
= 8382 8383
* 127 1
+ 319 56
= 8385 8386
all 8387
spec 77 5 1164
spec 8388 119 8389
spec 8384 1 8390
subst 8365 8366 8359 8381 8391
= 8309 61
spec 7632 5 7633
refl 8350
law 8395
subst 8393 297 8362 8394 8396
subst 8361 8363 8359 8392 8397
subst 8360 8350 8359 8398 8396
+ 1785 61
+ 1379 1
+ 1 1379
= 8401 8402
spec 15 1785 1164
spec 8403 61 8404
+ 1785 56
+ 1379 66
= 8407 8401
refl 8406
law 8409
subst 8408 56 61 1706 8410
+ 1 66
= 242 8412
refl 318
law 8414
subst 8413 317 1785 3104 8415
subst 8355 8406 8400 8411 8416
subst 8355 8400 8359 8405 8417
subst 8355 8359 8350 8399 8418
mp 8354 8358 8419
mp 8318 8353 8420
* 252 5
+ 8422 1
= 8423 245
imp 8424 86
all 8425
imp 8426 86
= 8310 8422
imp 8428 86
all 8429
imp 8430 86
* 276 17
= 8326 8432
imp 8433 86
all 8434
imp 8435 86
+ 8432 1
= 8437 5
imp 8438 86
all 8439
imp 8440 86
imp 8441 8330
imp 8436 8442
+ 363 119
* 8444 104
+ 8445 1
= 8446 17
imp 8447 86
all 8448
imp 8449 86
= 8446 5
imp 8451 86
all 8452
imp 8453 86
imp 100 8454
imp 8450 8455
all 8456
* 315 1
spec 117 8350 1164
spec 8457 8458 8459
spec 8443 320 8460
* 276 5
= 8326 8462
imp 8463 86
all 8464
imp 8465 86
imp 100 8466
imp 280 8467
+ 8444 1
= 8469 7424
imp 8470 86
all 8471
imp 8472 86
* 8444 17
+ 8474 1
* 7424 5
= 8475 8476
imp 8477 86
all 8478
imp 8479 86
imp 100 8480
imp 8473 8481
all 8482
+ 361 240
+ 8484 1
= 8485 104
imp 8486 86
all 8487
imp 8488 86
* 8484 17
+ 8490 1
= 8491 140
imp 8492 86
all 8493
imp 8494 86
imp 100 8495
imp 8489 8496
all 8497
all 8498
spec 149 297 1164
spec 8499 315 8500
spec 8483 1 8501
spec 8468 1 8502
mp 256 8503 1164
mp 89 8504 8041
mp 8431 8461 8505
= 8458 320
= 8422 1
imp 8508 8441
spec 102 8458 1164
spec 8509 320 8510
+ 1631 1644
= 1 245
= 245 1
+ 1644 1631
+ 2070 1
+ 1 2070
= 8516 8517
spec 15 1644 1164
spec 8518 1631 8519
+ 1644 67
+ 2070 140
= 8522 8516
refl 8521
law 8524
subst 8523 67 1631 1647 8525
+ 1 140
= 245 8527
refl 320
law 8529
subst 8528 319 1644 2894 8530
subst 8514 8521 8515 8526 8531
subst 8514 8515 8512 8520 8532
subst 8513 320 8512 8533 8530
+ 17 104
* 8535 1
* 7598 5
= 8537 1
+ 67 319
+ 140 244
= 8540 1
+ 1631 319
+ 1633 244
+ 1633 1
= 8543 8544
refl 8542
law 8546
subst 8545 319 1644 2894 8547
+ 1 244
= 8540 8549
refl 8539
law 8551
subst 8550 67 1631 1647 8552
subst 8541 8542 8512 8548 8553
* 7598 1
+ 319 317
= 8555 8556
= 8350 318
all 8558
spec 77 17 1164
spec 8559 104 8560
spec 8557 1 8561
subst 8538 8539 8512 8554 8562
= 8422 61
+ 1 119
= 120 8565
spec 15 104 1164
spec 8566 17 8567
refl 8458
law 8569
subst 8564 315 8535 8568 8570
subst 8508 8536 8512 8563 8571
subst 8508 8512 320 8534 8572
mp 8507 8511 8573
mp 8427 8506 8574
mp 8314 8421 8575
intro 8576
gen 8577
gen 8578
gen 8579
gen 8580
gen 8581
mp 355 8308 8582
intro 8583
+ 335 104
+ 8585 1
+ 337 104
= 8586 8587
imp 8588 86
all 8589
imp 8590 86
+ 330 5
+ 8592 1
+ 17 363
+ 8594 5
= 8593 8595
imp 8596 86
all 8597
imp 8598 86
+ 330 1
= 8600 8594
imp 8601 86
all 8602
imp 8603 86
imp 8599 8604
+ 119 363
+ 8606 5
+ 8607 1
= 8608 18
imp 8609 86
all 8610
imp 8611 86
+ 8606 1
= 8613 17
imp 8614 86
all 8615
imp 8616 86
imp 8612 8617
all 8618
spec 158 8362 1164
spec 8619 7631 8620
spec 8605 17 8621
+ 328 5
+ 8623 1
= 8624 8587
imp 8625 86
all 8626
imp 8627 86
= 8586 8623
imp 8629 86
all 8630
imp 8631 86
+ 330 119
+ 8633 1
+ 240 273
+ 8635 17
= 8634 8636
imp 8637 86
all 8638
imp 8639 86
+ 8636 1
= 8641 5
imp 8642 86
all 8643
imp 8644 86
= 8634 5
imp 8646 86
all 8647
imp 8648 86
imp 8645 8649
imp 8640 8650
+ 7631 17
+ 8606 240
+ 8653 1
= 8654 17
imp 8655 86
all 8656
imp 8657 86
= 8654 5
imp 8659 86
all 8660
imp 8661 86
imp 100 8662
imp 8658 8663
all 8664
+ 7598 1
+ 8362 17
spec 117 8667 1164
spec 8665 8666 8668
spec 8651 8652 8669
= 8667 8666
= 8585 1
imp 8672 8649
spec 102 8667 1164
spec 8673 8666 8674
+ 119 18
+ 240 315
= 8677 1
+ 119 105
+ 240 297
= 8680 1
+ 1 7598
= 1 8623
= 8623 1
+ 104 8565
+ 119 8
+ 5 120
= 8686 8687
+ 240 8
+ 5 296
= 8689 8690
all 8691
spec 34 104 1164
spec 8692 1 8693
spec 8688 119 8694
+ 104 120
+ 119 7621
= 8697 120
spec 7632 1 7633
refl 8696
law 8700
subst 8698 120 8565 8699 8701
+ 119 296
= 329 8703
+ 7621 1
= 8705 8689
all 8706
spec 23 104 1164
spec 8707 119 8708
spec 8704 1 8709
subst 8684 8696 8685 8702 8710
subst 8684 8685 8682 8695 8711
refl 8666
law 8713
subst 8683 8666 8682 8712 8714
+ 119 308
+ 240 8362
= 8717 1
+ 1 252
+ 5 276
= 8720 8
refl 8719
law 8722
subst 8721 252 7598 7634 8723
+ 273 8
+ 273 1
+ 5 8726
= 8725 8727
all 8728
spec 34 119 1164
spec 8729 1 8730
spec 8691 104 8731
subst 8718 8719 8682 8724 8732
= 8680 296
spec 8566 1 8567
refl 8679
law 8736
subst 8734 105 308 8735 8737
subst 8681 8716 8682 8733 8738
subst 8681 8682 8666 8715 8739
= 8677 296
= 1 297
refl 105
law 8743
subst 8742 105 18 1164 8744
refl 8676
law 8746
subst 8741 18 105 8745 8747
subst 8678 8679 8666 8740 8748
+ 17 119
+ 5 8750
= 1 8677
+ 119 307
+ 240 8535
= 8754 1
+ 5 125
+ 240 104
+ 17 8757
= 8758 25
spec 7632 17 7633
refl 8756
law 8761
subst 8759 125 8750 8760 8762
+ 240 25
+ 17 296
= 8764 8765
spec 8729 5 8730
spec 8766 17 8767
subst 8755 8756 8751 8763 8768
= 105 308
spec 15 17 1164
spec 8770 5 8771
subst 8741 18 307 8772 8747
subst 8678 8753 8751 8769 8773
subst 8752 8676 8751 8774 8747
= 336 8765
+ 104 8
= 151 8777
all 8778
spec 23 5 1164
spec 8779 119 8780
spec 8776 17 8781
subst 8672 8756 8751 8763 8782
subst 8672 8751 8676 8775 8783
subst 8672 8676 8666 8749 8784
mp 8671 8675 8785
mp 8632 8670 8786
= 8593 8587
imp 8788 86
all 8789
imp 8790 86
= 8624 8592
imp 8792 86
all 8793
imp 8794 86
+ 8606 17
= 8641 8796
imp 8797 86
all 8798
imp 8799 86
+ 8796 1
= 8801 5
imp 8802 86
all 8803
imp 8804 86
imp 8805 8645
imp 8800 8806
+ 273 363
+ 8808 104
+ 8809 1
= 8810 17
imp 8811 86
all 8812
imp 8813 86
= 8810 5
imp 8815 86
all 8816
imp 8817 86
imp 100 8818
imp 8814 8819
all 8820
spec 117 8666 1164
spec 8821 336 8822
spec 8807 8652 8823
+ 8635 1
= 8825 8606
imp 8826 86
all 8827
imp 8828 86
= 8641 8607
imp 8830 86
all 8831
imp 8832 86
imp 100 8833
imp 8829 8834
+ 8808 1
+ 240 361
= 8836 8837
imp 8838 86
all 8839
imp 8840 86
+ 8808 17
+ 8842 1
+ 8837 5
= 8843 8844
imp 8845 86
all 8846
imp 8847 86
imp 100 8848
imp 8841 8849
all 8850
+ 363 361
+ 8852 1
= 8853 104
imp 8854 86
all 8855
imp 8856 86
+ 8852 17
+ 8858 1
= 8859 127
imp 8860 86
all 8861
imp 8862 86
imp 100 8863
imp 8857 8864
all 8865
all 8866
spec 136 7598 1164
spec 8867 335 8868
spec 8851 1 8869
spec 8835 1 8870
mp 334 8871 1164
mp 89 8872 8041
mp 8795 8824 8873
= 336 8652
= 8592 1
imp 8876 8805
spec 102 336 1164
spec 8877 8652 8878
+ 1 335
= 1 8587
= 8587 1
+ 1 250
+ 5 274
= 8884 8
+ 1 273
= 8726 8886
spec 15 240 1164
spec 8887 17 8888
refl 8883
law 8890
subst 8885 250 335 8889 8891
+ 337 1
= 8893 8727
spec 23 1 1164
spec 22 240 8895
spec 8894 17 8896
subst 8882 8883 8880 8892 8897
refl 8652
law 8899
subst 8881 8652 8880 8898 8900
+ 17 7631
+ 5 105
= 8777 8903
all 8688
spec 34 17 1164
spec 8905 1 8906
spec 8904 240 8907
+ 104 281
= 8909 105
spec 8887 1 8888
refl 8765
law 8912
subst 8910 296 7631 8911 8913
+ 104 8726
= 8600 8915
+ 297 1
= 8917 8686
all 8918
spec 23 17 1164
spec 8919 240 8920
spec 8916 1 8921
subst 8876 8765 8902 8914 8922
subst 8876 8902 8880 8908 8923
subst 8876 8880 8652 8901 8924
mp 8875 8879 8925
mp 8791 8874 8926
mp 8628 8787 8927
mp 8591 8622 8928
intro 8929
intro 8930
gen 8931
gen 8932
gen 8933
gen 8934
gen 8935
gen 8936
mp 349 8584 8937
intro 8938
subst 8393 297 315 1164 8396
subst 8361 8458 320 8573 8940
subst 8355 8350 320 8941 8419
intro 8942
gen 8943
gen 8944
gen 8945
gen 8946
gen 8947
mp 327 8939 8948
intro 8949
= 8535 1
= 315 1
subst 8952 105 308 8735 8745
= 1 315
refl 18
law 8955
subst 8954 18 307 8772 8956
subst 8951 18 308 8953 8957
intro 8958
gen 8959
gen 8960
gen 8961
gen 8962
mp 314 8950 8963
intro 8964
+ 296 315
+ 297 315
= 8966 8967
= 282 251
= 281 250
imp 8969 8970
+ 363 17
+ 8972 1
= 8973 8
= 8972 5
imp 8974 8975
all 8976
spec 40 296 1164
spec 8977 297 8978
spec 8971 315 8979
mp 8968 8980 1164
intro 8981
+ 281 252
= 8983 1
+ 250 105
+ 274 297
= 8986 1
+ 252 18
+ 276 315
= 8989 1
+ 17 7598
+ 5 8991
+ 250 252
= 1 8993
= 8993 1
+ 8362 8535
+ 335 7598
= 8997 1
+ 119 8535
+ 5 8999
+ 240 7598
+ 17 9001
= 9002 25
= 9001 1
+ 17 252
+ 104 276
= 9006 105
refl 9005
law 9008
subst 9007 252 7598 7634 9009
+ 240 105
+ 104 296
= 9011 9012
spec 8729 17 8730
spec 9013 104 9014
subst 9004 9005 8991 9010 9015
refl 9000
law 9017
subst 9003 8999 8991 9016 9018
spec 8776 8535 8781
subst 8998 9000 8992 9019 9020
+ 8362 315
+ 335 252
= 9023 336
refl 9022
law 9025
subst 9024 315 8535 8568 9026
= 8993 8719
refl 8967
law 9029
subst 9028 297 8362 8394 9030
subst 8995 9022 8996 9027 9031
subst 8995 8996 8992 9021 9032
subst 8994 8967 8992 9033 9030
+ 7598 307
+ 328 8535
= 9036 1
+ 104 8751
+ 104 240
+ 17 9039
+ 119 9040
= 9041 1
+ 104 8750
+ 5 9043
+ 119 9039
+ 17 9045
= 9046 25
= 8679 8696
spec 8692 17 8693
spec 9048 119 9049
refl 9044
law 9051
subst 9047 9043 8991 9050 9052
+ 119 25
+ 17 120
= 9054 9055
spec 8692 5 8693
spec 9056 8750 9057
subst 9042 9044 8992 9053 9058
+ 104 8753
+ 119 8754
= 9061 120
refl 9060
law 9063
subst 9062 8753 8751 8769 9064
spec 8704 307 8709
subst 9037 9060 9038 9065 9066
subst 9037 9038 8992 9059 9067
+ 7598 18
+ 328 315
= 9070 329
refl 9069
law 9072
subst 9071 18 307 8772 9073
+ 1 315
= 8989 9075
refl 8988
law 9077
subst 9076 252 7598 7634 9078
subst 8990 9069 9035 9074 9079
subst 8990 9035 8992 9068 9080
subst 8990 8992 8967 9034 9081
+ 1 297
= 9083 8989
= 1 274
refl 250
law 9086
subst 9085 250 252 1164 9087
+ 276 1
= 9089 8989
subst 9090 18 105 8745 9078
subst 9084 252 250 9088 9091
subst 8987 8988 8967 9082 9092
+ 1 9040
= 1 8986
+ 335 308
+ 330 8362
= 9097 1
+ 1 9039
+ 17 9099
spec 8904 9039 8907
+ 240 308
+ 17 9102
+ 273 8362
+ 104 9104
= 9105 105
= 9104 1
+ 1 8757
+ 273 119
+ 5 9109
= 9110 8
spec 8887 104 8888
refl 9108
law 9113
subst 9111 8757 9039 9112 9114
+ 363 8
+ 363 1
+ 5 9117
= 9116 9118
all 9119
spec 34 240 1164
spec 9120 1 9121
spec 8728 104 9122
subst 9107 9108 9099 9115 9123
refl 9103
law 9125
subst 9106 9102 9099 9124 9126
spec 8916 308 8921
subst 9098 9103 9100 9127 9128
subst 9098 9100 9094 9101 9129
+ 335 105
+ 330 297
= 9132 8600
refl 9131
law 9134
subst 9133 105 308 8735 9135
= 8986 9083
refl 8985
law 9138
subst 9137 250 335 8889 9139
subst 8987 9131 9096 9136 9140
subst 8987 9096 9094 9130 9141
subst 9095 8985 9094 9142 9139
+ 7631 8535
+ 337 7598
= 9145 1
+ 1 8754
+ 273 7598
+ 5 9148
= 9149 8
= 9148 1
+ 104 9109
= 9152 105
refl 8758
law 9154
subst 9153 8757 9039 9112 9155
+ 273 105
= 9157 8915
spec 9120 17 9121
spec 9158 104 9159
subst 9151 8758 9040 9156 9160
refl 9147
law 9162
subst 9150 8754 9040 9161 9163
spec 8894 8535 8896
subst 9146 9147 9094 9164 9165
+ 7631 315
+ 337 252
= 9168 8893
refl 9167
law 9170
subst 9169 315 8535 8568 9171
= 8983 8719
refl 8966
law 9174
subst 9173 296 7631 8911 9175
subst 8984 9167 9144 9172 9176
subst 8984 9144 9094 9166 9177
subst 8984 9094 8985 9143 9178
subst 8984 8985 8967 9093 9179
mp 8968 8982 9180
intro 9181
intro 9182
gen 9183
gen 9184
gen 9185
gen 9186
gen 9187
gen 9188
mp 306 8965 9189
intro 9190
+ 281 104
+ 9192 1
+ 250 104
= 9193 9194
imp 9195 86
all 9196
imp 9197 86
+ 8972 5
+ 9199 1
+ 274 5
= 9200 9201
imp 9202 86
all 9203
imp 9204 86
= 8973 274
imp 9206 86
all 9207
imp 9208 86
imp 9205 9209
+ 361 104
+ 9211 5
+ 9212 1
= 9213 18
imp 9214 86
all 9215
imp 9216 86
+ 9211 1
= 9218 17
imp 9219 86
all 9220
imp 9221 86
imp 9217 9222
all 9223
spec 158 296 1164
spec 9224 297 9225
spec 9210 17 9226
+ 9201 1
= 9228 9194
imp 9229 86
all 9230
imp 9231 86
= 9193 9201
imp 9233 86
all 9234
imp 9235 86
+ 8972 119
+ 9237 1
+ 8444 17
= 9238 9239
imp 9240 86
all 9241
imp 9242 86
+ 9239 1
= 9244 5
imp 9245 86
all 9246
imp 9247 86
= 9238 5
imp 9249 86
all 9250
imp 9251 86
imp 9248 9252
imp 9243 9253
+ 297 17
+ 9211 240
+ 9256 1
= 9257 17
imp 9258 86
all 9259
imp 9260 86
= 9257 5
imp 9262 86
all 9263
imp 9264 86
imp 100 9265
imp 9261 9266
all 9267
+ 296 17
spec 117 9269 1164
spec 9268 251 9270
spec 9254 9255 9271
= 9269 251
= 9192 1
imp 9274 9252
spec 102 9269 1164
spec 9275 251 9276
= 1 9201
= 9201 1
= 9201 13
refl 251
law 9281
subst 9280 250 335 8889 9282
subst 9279 336 8880 8924 9283
subst 9278 251 8880 9284 9282
= 9192 308
refl 9269
law 9287
subst 9286 296 7631 8911 9288
subst 9274 8652 8880 8898 9289
subst 9274 8880 251 9285 9290
mp 9273 9277 9291
mp 9236 9272 9292
+ 276 5
+ 9294 1
= 9295 9194
imp 9296 86
all 9297
imp 9298 86
= 9228 9294
imp 9300 86
all 9301
imp 9302 86
+ 7424 17
= 9244 9304
imp 9305 86
all 9306
imp 9307 86
+ 9304 1
= 9309 5
imp 9310 86
all 9311
imp 9312 86
imp 9313 9248
imp 9308 9314
+ 8484 104
+ 9316 1
= 9317 17
imp 9318 86
all 9319
imp 9320 86
= 9317 5
imp 9322 86
all 9323
imp 9324 86
imp 100 9325
imp 9321 9326
all 9327
+ 252 1
spec 117 251 1164
spec 9328 9329 9330
spec 9315 9255 9331
+ 7424 5
= 9244 9333
imp 9334 86
all 9335
imp 9336 86
imp 100 9337
imp 8473 9338
= 8485 7907
imp 9340 86
all 9341
imp 9342 86
+ 8484 17
+ 9344 1
+ 7907 5
= 9345 9346
imp 9347 86
all 9348
imp 9349 86
imp 100 9350
imp 9343 9351
all 9352
+ 356 273
+ 9354 1
= 9355 104
imp 9356 86
all 9357
imp 9358 86
+ 9354 17
+ 9360 1
= 9361 127
imp 9362 86
all 9363
imp 9364 86
imp 100 9365
imp 9359 9366
all 9367
all 9368
spec 136 250 1164
spec 9369 252 9370
spec 9353 1 9371
spec 9339 1 9372
mp 280 9373 1164
mp 89 9374 8041
mp 9303 9332 9375
= 9329 9255
= 9294 1
imp 9378 9313
spec 102 9329 1164
spec 9379 9255 9380
= 1 9194
= 9194 1
= 9194 308
refl 9255
law 9385
subst 9384 297 8362 8394 9386
subst 9383 8667 8751 8783 9387
subst 9382 9255 8751 9388 9386
subst 8678 8751 9255 9389 8774
subst 8734 105 18 1164 8737
subst 8681 8676 9255 9390 9391
= 1 8680
subst 9393 8679 8682 8739 8737
= 9294 13
refl 9329
law 9396
subst 9395 252 7598 7634 9397
subst 9378 8666 8682 8712 9398
subst 9378 8682 8679 9394 9399
subst 9378 8679 9255 9392 9400
mp 9377 9381 9401
mp 9299 9376 9402
mp 9232 9293 9403
mp 9198 9227 9404
intro 9405
intro 9406
gen 9407
gen 9408
gen 9409
gen 9410
gen 9411
gen 9412
mp 294 9191 9413
intro 9414
* 51 51
+ 9416 1
= 9417 66
imp 9418 86
all 9419
imp 9420 86
= 218 9416
imp 9422 86
all 9423
imp 9424 86
= 9417 5
imp 9426 86
all 9427
imp 9428 86
imp 9429 239
imp 9425 9430
imp 100 239
imp 222 9432
all 9433
spec 117 51 1164
spec 9434 9416 9435
spec 9431 56 9436
= 51 9416
= 51 1
imp 9439 239
spec 102 51 1164
spec 9440 9416 9441
= 1 9416
spec 53 51 1164
refl 9416
law 9445
subst 9443 9416 51 9444 9446
mp 9438 9442 9447
mp 9425 9437 9448
= 9417 140
imp 9450 86
all 9451
imp 9452 86
imp 239 9453
imp 413 9454
* 51 17
+ 9456 1
= 9457 244
imp 9458 86
all 9459
imp 9460 86
imp 100 9461
imp 409 9462
all 9463
= 9457 140
imp 9465 86
all 9466
imp 9467 86
imp 100 9468
imp 413 9469
all 9470
all 9471
spec 149 51 1164
spec 9472 5 9473
spec 9464 51 9474
spec 9455 1 9475
mp 222 9476 1164
mp 239 9477 1164
mp 9421 9449 9478
intro 9479
intro 9480
gen 9481
gen 9482
mp 271 9415 9483
intro 9484
s 252
+ 9486 1
= 9487 250
imp 9488 86
all 9489
imp 9490 86
imp 9491 86
s 276
+ 9493 1
= 9494 5
imp 9495 86
all 9496
imp 9497 86
imp 9498 86
= 8 276
imp 9500 86
all 9501
imp 9502 86
imp 9499 9503
spec 210 315 1164
spec 9504 297 9505
s 8422
+ 9507 1
= 9508 8422
imp 9509 86
all 9510
imp 9511 86
spec 173 8458 1164
= 9508 8309
imp 9514 86
all 9515
imp 9516 86
s 8432
+ 9518 1
= 9519 8321
imp 9520 86
all 9521
imp 9522 86
= 9519 5
imp 9524 86
all 9525
imp 9526 86
imp 8330 9527
imp 9523 9528
* 7424 104
s 9530
+ 9531 1
= 9532 17
imp 9533 86
all 9534
imp 9535 86
= 9532 5
imp 9537 86
all 9538
imp 9539 86
imp 100 9540
imp 9536 9541
all 9542
s 8458
spec 117 9544 1164
spec 9543 8350 9545
spec 9529 8458 9546
= 9494 274
imp 9548 86
all 9549
imp 9550 86
* 274 5
= 9519 9552
imp 9553 86
all 9554
imp 9555 86
imp 100 9556
imp 222 9557
imp 9551 9558
s 7424
+ 9560 1
= 9561 8444
imp 9562 86
all 9563
imp 9564 86
* 7424 17
s 9566
+ 9567 1
* 8444 5
= 9568 9569
imp 9570 86
all 9571
imp 9572 86
imp 100 9573
imp 222 9574
imp 9565 9575
all 9576
s 7907
+ 9578 1
= 9579 104
imp 9580 86
all 9581
imp 9582 86
* 7907 17
s 9584
+ 9585 1
= 9586 140
imp 9587 86
all 9588
imp 9589 86
imp 100 9590
imp 222 9591
imp 9583 9592
all 9593
all 9594
spec 234 315 1164
spec 9595 297 9596
spec 9577 1 9597
spec 9559 1 9598
mp 9491 9599 1164
mp 239 9600 1164
mp 89 9601 8041
mp 9517 9547 9602
= 243 8422
imp 9604 86
all 9605
imp 9606 86
= 8310 242
imp 9608 86
all 9609
imp 9610 86
= 8326 8319
imp 9612 86
all 9613
imp 9614 86
imp 8334 8330
imp 9615 9616
spec 8457 318 8459
spec 9617 8458 9618
imp 8361 8330
spec 102 8350 1164
spec 9620 318 9621
= 1 242
subst 9623 318 8359 8418 8415
subst 8361 8359 318 9624 8398
mp 8558 9622 9625
mp 9611 9619 9626
+ 245 1
= 9628 8422
imp 9629 86
all 9630
imp 9631 86
+ 384 138
= 8320 9633
imp 9634 86
all 9635
imp 9636 86
+ 9633 1
= 9638 5
imp 9639 86
all 9640
imp 9641 86
imp 9642 8334
imp 9637 9643
spec 8349 320 8351
spec 9644 8458 9645
mp 249 9646 1164
= 320 8458
imp 8514 9642
spec 102 320 1164
spec 9649 8458 9650
= 1 8422
subst 9652 8458 8512 8572 8570
subst 8514 8512 8458 9653 8533
mp 9648 9651 9654
mp 9632 9647 9655
mp 9607 9627 9656
mp 8431 9603 9657
mp 9512 9513 9658
intro 9659
mp 9492 9506 9660
intro 9661
intro 9662
gen 9663
gen 9664
gen 9665
gen 9666
gen 9667
mp 263 9485 9668
intro 9669
* 212 17
+ 9671 1
= 9672 140
imp 9673 86
all 9674
imp 9675 86
= 224 9671
imp 9677 86
all 9678
imp 9679 86
s 371
+ 9681 1
s 240
* 9683 104
= 9682 9684
imp 9685 86
all 9686
imp 9687 86
+ 9684 1
= 9689 5
imp 9690 86
all 9691
imp 9692 86
= 9682 5
imp 9694 86
all 9695
imp 9696 86
imp 9693 9697
imp 9688 9698
s 592
+ 9700 1
= 9701 17
imp 9702 86
all 9703
imp 9704 86
= 9701 5
imp 9706 86
all 9707
imp 9708 86
imp 100 9709
imp 9705 9710
all 9711
s 104
* 9713 5
s 140
spec 117 9715 1164
spec 9712 9714 9716
spec 9699 67 9717
+ 138 51
+ 9719 1
= 9720 9671
imp 9721 86
all 9722
imp 9723 86
= 224 9719
imp 9725 86
all 9726
imp 9727 86
+ 371 51
= 9682 9729
imp 9730 86
all 9731
imp 9732 86
+ 9729 1
= 9734 5
imp 9735 86
all 9736
imp 9737 86
imp 9738 9697
imp 9733 9739
+ 140 51
spec 9712 9741 9716
spec 9740 9714 9742
= 9715 9741
= 223 1
imp 9745 9697
spec 102 9715 1164
spec 9746 9741 9747
+ 51 1633
= 1 9719
= 9719 1
+ 1633 51
+ 1186 1
+ 1 1186
= 9753 9754
spec 15 1633 1164
spec 9755 51 9756
+ 1 51
= 9719 9758
refl 9741
law 9760
subst 9759 140 1633 1801 9761
subst 9751 9752 9749 9757 9762
subst 9750 9741 9749 9763 9761
s 1633
+ 1186 51
= 1 9766
= 9766 1
+ 1633 0
s 9769
+ 1186 0
s 9771
= 9772 177
add0 1633
law 9774
refl 9770
law 9776
subst 9773 9769 1633 9775 9777
addS 1633 0
law 9779
subst 9768 9770 9765 9778 9780
refl 9752
law 9782
subst 9767 9752 9765 9781 9783
= 223 177
refl 9715
law 9786
subst 9785 140 1633 1801 9787
subst 9745 9765 9752 9784 9788
subst 9745 9752 9749 9757 9789
subst 9745 9749 9741 9764 9790
mp 9744 9748 9791
mp 9728 9743 9792
+ 138 17
+ 9794 1
= 9795 9671
imp 9796 86
all 9797
imp 9798 86
= 9720 9794
imp 9800 86
all 9801
imp 9802 86
+ 371 104
= 9734 9804
imp 9805 86
all 9806
imp 9807 86
+ 9804 1
= 9809 5
imp 9810 86
all 9811
imp 9812 86
imp 9813 9738
imp 9808 9814
+ 592 51
+ 9816 1
= 9817 17
imp 9818 86
all 9819
imp 9820 86
= 9817 5
imp 9822 86
all 9823
imp 9824 86
imp 100 9825
imp 9821 9826
all 9827
+ 140 5
spec 117 9741 1164
spec 9828 9829 9830
spec 9815 9714 9831
= 139 138
imp 9833 86
all 9834
imp 9835 86
+ 371 1
= 9837 371
imp 9838 86
all 9839
imp 9840 86
+ 371 5
= 9734 9842
imp 9843 86
all 9844
imp 9845 86
imp 239 9846
imp 9841 9847
+ 592 1
= 9849 592
imp 9850 86
all 9851
imp 9852 86
+ 592 17
+ 9854 1
+ 592 5
= 9855 9856
imp 9857 86
all 9858
imp 9859 86
imp 100 9860
imp 9853 9861
all 9862
+ 4320 1
= 9864 104
imp 9865 86
all 9866
imp 9867 86
+ 4320 17
+ 9869 1
= 9870 127
imp 9871 86
all 9872
imp 9873 86
imp 100 9874
imp 9868 9875
all 9876
all 9877
spec 136 140 1164
spec 9878 140 9879
spec 9863 51 9880
spec 9848 5 9881
spec 89 140 1164
mp 9836 9882 9883
mp 222 9884 1164
mp 9803 9832 9885
= 9829 9714
= 9794 1
imp 9888 9813
spec 102 9829 1164
spec 9889 9714 9890
+ 5 1633
= 1 9671
= 9671 1
+ 51 104
* 9895 5
+ 51 119
* 9897 17
= 9898 1
* 51 5
+ 9900 140
+ 9456 138
= 9902 1
+ 5 140
+ 17 138
= 9905 25
refl 9904
law 9907
subst 9906 140 1633 1801 9908
= 9902 7796
spec 53 5 1164
refl 9901
law 9912
subst 9910 9900 5 9911 9913
subst 9903 9904 9892 9909 9914
* 9897 1
+ 52 317
= 9916 9917
+ 51 5
* 9919 1
+ 52 56
= 9920 9921
all 9922
spec 77 51 1164
spec 9923 104 9924
spec 9918 5 9925
subst 9899 9901 9892 9915 9926
= 9671 1631
= 212 1
+ 104 51
spec 8566 51 8567
+ 119 51
= 1 9932
= 9932 1
+ 104 0
s 9935
+ 119 0
s 9937
= 9938 177
add0 104
law 9940
refl 9936
law 9942
subst 9939 9935 104 9941 9943
addS 104 0
law 9945
subst 9934 9936 9713 9944 9946
refl 9930
law 9948
subst 9933 9930 9713 9947 9949
subst 9929 9930 9895 9931 9950
refl 9714
law 9952
subst 9928 9713 9895 9951 9953
subst 9894 9896 9892 9927 9954
subst 9893 9714 9892 9955 9953
+ 1633 5
spec 9755 5 9756
= 9794 42
refl 9829
law 9960
subst 9959 140 1633 1801 9961
subst 9888 9957 9892 9958 9962
subst 9888 9892 9714 9956 9963
mp 9887 9891 9964
mp 9799 9886 9965
mp 9724 9793 9966
mp 9680 9718 9967
+ 9683 1
= 9969 119
imp 9970 86
all 9971
imp 9972 86
= 9689 244
imp 9974 86
all 9975
imp 9976 86
imp 113 9977
imp 9973 9978
s 273
+ 9980 1
= 9981 240
imp 9982 86
all 9983
imp 9984 86
* 9980 17
+ 9986 1
= 9987 241
imp 9988 86
all 9989
imp 9990 86
imp 100 9991
imp 9985 9992
all 9993
s 363
+ 9995 1
= 9996 104
imp 9997 86
all 9998
imp 9999 86
* 9995 17
+ 10001 1
= 10002 140
imp 10003 86
all 10004
imp 10005 86
imp 100 10006
imp 10000 10007
all 10008
all 10009
spec 149 9713 1164
spec 10010 17 10011
spec 9994 5 10012
spec 9979 1 10013
mp 217 10014 1164
mp 100 10015 1164
mp 9676 9968 10016
intro 10017
intro 10018
intro 10019
gen 10020
gen 10021
gen 10022
gen 10023
mp 235 9670 10024
intro 10025
imp 188 86
spec 206 1 1164
spec 205 5 10028
mp 10027 10029 1164
mp 196 1164 10030
intro 10031
dne 10032
intro 10033
gen 10034
gen 10035
mp 211 10026 10036
intro 10037
= 1 5
imp 10039 86
spec 199 1 1164
spec 198 5 10041
imp 113 86
= 8 104
imp 10044 86
all 10045
imp 10046 86
imp 10043 10047
spec 190 5 1164
spec 10048 1 10049
mp 184 10050 1164
mp 188 10042 10051
= 17 1
imp 10053 113
spec 102 5 1164
spec 10054 1 10055
refl 1
law 10057
subst 10039 1 5 1164 10058
mp 96 10056 10059
mp 100 1164 10060
intro 10061
mp 10040 10052 10062
intro 10063
gen 10064
gen 10065
mp 207 10038 10066
intro 10067
+ 9713 1
= 10069 17
imp 10070 86
all 10071
imp 10072 86
spec 182 1 1164
mp 176 10074 1164
spec 215 1 1164
+ 212 5
= 10077 1
= 1 104
= 1 125
refl 127
law 10081
subst 10080 127 17 1164 10082
refl 17
law 10084
subst 10079 17 127 10083 10085
= 10077 120
= 1 17
refl 5
law 10089
subst 10088 5 177 1164 10090
+ 51 308
+ 104 177
+ 119 6
= 1 10094
= 10094 1
+ 104 218
+ 119 9919
= 10098 1
+ 51 105
+ 51 297
= 10101 218
refl 10100
law 10103
subst 10102 105 308 8735 10104
+ 119 218
+ 51 120
= 10106 10107
spec 8692 51 8693
spec 10108 1 10109
subst 10099 10100 10092 10105 10110
= 10094 120
= 6 1
spec 15 1 1164
spec 14 51 10114
+ 5 51
= 1 10116
= 10116 1
+ 1 0
s 10119
+ 5 0
s 10121
= 10122 177
add0 1
law 10124
refl 10120
law 10126
subst 10123 10119 1 10125 10127
addS 1 0
law 10129
subst 10118 10120 177 10128 10130
refl 9758
law 10132
subst 10117 9758 177 10131 10133
subst 10113 9758 218 10115 10134
refl 10093
law 10136
subst 10112 177 218 10135 10137
subst 10096 10097 10092 10111 10138
subst 10095 10093 10092 10139 10137
+ 9895 1
+ 9897 5
= 10142 1
+ 9897 1
= 10144 10107
+ 9919 1
+ 51 8
= 10146 10147
all 10148
spec 23 51 1164
spec 10149 104 10150
spec 10145 1 10151
subst 10143 10100 10092 10105 10152
= 10077 13
refl 10069
law 10155
subst 10154 9713 9895 9951 10156
subst 10078 10141 10092 10153 10157
subst 10078 10092 10093 10140 10158
subst 10087 177 5 10091 10159
subst 10078 127 17 10086 10160
mp 10070 10076 10161
intro 10162
mp 217 1164 10163
intro 10164
gen 10165
mp 180 10075 10166
intro 10167
dne 10168
mp 10073 1164 10169
intro 10170
= 104 1
= 104 105
subst 10039 1 0 1164 10058
= 1 9935
+ 17 0
add0 17
law 10177
refl 10176
law 10179
subst 10175 10176 17 10178 10180
subst 10173 0 1 10174 10181
subst 10172 25 5 1164 10182
mp 37 1164 10183
intro 10184
dne 10185
mp 10073 1164 10186
intro 10187
mp 176 10171 10188
intro 10189
dne 10190
mp 10073 1164 10191
intro 10192
gen 10193
mp 99 1164 10194
intro 10195
dne 10196
intro 10197
intro 10198
gen 10199
gen 10200
mp 200 10068 10201
intro 10202
= 8 160
imp 10204 86
all 10205
imp 10206 86
imp 208 10207
all 10208
imp 190 10209
all 10210
imp 94 86
= 8 0
imp 10213 86
all 10214
imp 10215 86
imp 10212 10216
all 10217
ind 190
spec 94 1 1164
mp 94 1164 10220
intro 10221
dne 10222
intro 10223
gen 10224
mp 10218 10219 10225
= 25 9713
imp 10227 86
all 10228
imp 10229 86
= 8 212
imp 10231 86
all 10232
imp 10233 86
spec 167 1 1164
spec 166 17 10235
= 120 5
imp 10237 86
all 10238
imp 10239 86
imp 10240 86
= 8 119
imp 10242 86
all 10243
imp 10244 86
imp 10241 10245
spec 10246 1 1164
= 213 5
imp 10248 86
all 10249
imp 10250 86
= 213 6
imp 10252 86
all 10253
imp 10254 86
imp 10240 10255
spec 167 17 1164
spec 10256 1 10257
mp 113 10258 1164
subst 10251 177 5 10091 10259
mp 10073 1164 10260
intro 10261
mp 10043 10247 10262
mp 10047 10236 10263
subst 10234 177 5 10091 10264
mp 10230 1164 10265
intro 10266
gen 10267
mp 180 10075 10268
intro 10269
dne 10270
mp 10207 1164 10271
intro 10272
= 8 9713
imp 10274 86
all 10275
imp 10276 86
spec 94 6 1164
subst 10277 0 1 10174 10278
mp 10207 1164 10279
intro 10280
mp 176 10273 10281
intro 10282
dne 10283
intro 10284
gen 10285
intro 10286
gen 10287
mp 10211 10226 10288
mp 191 10203 10289
intro 10290
= 177 0
imp 10292 86
= 6 177
imp 10294 86
all 10295
imp 10296 86
imp 10293 10297
imp 182 10298
all 10299
= 0 0
imp 10301 86
= 0 177
imp 10303 86
all 10304
imp 10305 86
imp 10302 10306
ind 182
refl 0
law 10309
mp 10301 1164 10310
intro 10311
dne 10312
intro 10313
mp 10307 10308 10314
= 177 177
spec 10295 1 1164
refl 177
law 10318
mp 10316 10317 10319
intro 10320
intro 10321
intro 10322
gen 10323
mp 10300 10315 10324
mp 183 10291 10325
intro 10326
nz 1
law 10328
+ 5 177
= 10330 10121
+ 1 6
= 10332 10119
= 6 0
imp 10333 10334
+ 1 160
= 10336 13
= 160 5
imp 10337 10338
all 10339
spec 46 177 1164
spec 10340 0 10341
spec 10335 5 10342
+ 17 6
= 10344 1
+ 160 5
= 10346 1
= 1 10176
add0 5
law 10349
refl 10121
law 10351
subst 10348 10121 5 10350 10352
subst 10347 5 10121 10353 1164
+ 51 13
= 1 10346
+ 51 17
+ 10357 5
= 10358 1
+ 51 18
= 10360 218
= 25 42
spec 15 5 1164
spec 10362 1 10363
refl 10147
law 10365
subst 10361 8 13 10364 10366
+ 10357 1
+ 51 25
= 10368 10369
spec 10149 5 10150
spec 10370 1 10371
subst 10359 10147 10355 10367 10372
= 10346 13
= 160 1
spec 10362 51 10363
+ 17 51
= 1 10377
= 10377 1
s 10176
= 10380 177
refl 10122
law 10382
subst 10381 10121 5 10350 10383
addS 5 0
law 10385
subst 10379 10122 6 10384 10386
refl 10116
law 10388
subst 10378 10116 6 10387 10389
subst 10375 10116 9919 10376 10390
refl 7
law 10392
subst 10374 6 9919 10391 10393
subst 10347 10146 10355 10373 10394
subst 10356 7 10355 10395 10393
+ 5 218
+ 17 9919
= 10398 1
+ 17 218
= 10400 10369
all 8904
spec 34 5 1164
spec 10402 51 10403
spec 10401 1 10404
subst 10399 10147 10355 10367 10405
= 10344 25
refl 10330
law 10408
subst 10407 177 218 10135 10409
subst 10345 10397 10355 10406 10410
subst 10345 10355 7 10396 10411
subst 10345 7 10121 10354 10412
mp 10331 10343 10413
mp 10292 10329 10414
mp 86 1164 10415
intro 10416
gen 10417
mp 171 1164 10418
intro 10419
dne 10420
intro 10421
gen 10422
mp 174 10327 10423
intro 10424
= 10069 160
imp 10426 86
all 10427
imp 10428 86
spec 10427 1 1164
+ 9713 5
= 10431 177
= 1 127
refl 25
law 10434
subst 10433 25 5 1164 10435
subst 10088 5 25 10436 10090
= 10431 1
+ 51 42
s 25
s 127
= 1 10441
= 10441 1
+ 42 51
+ 5 104
+ 10445 51
= 10446 1
+ 1 10357
= 10397 10147
spec 34 1 1164
spec 33 51 10450
spec 10449 17 10451
+ 1 10377
+ 5 9930
= 10454 8
spec 8770 51 8771
refl 10453
law 10457
subst 10455 10377 10357 10456 10458
+ 10445 1
= 10460 8903
spec 22 17 8895
spec 10461 51 10462
subst 10447 10453 10448 10459 10463
subst 10447 10448 10439 10452 10464
s 42
= 1 10446
+ 42 0
s 10468
+ 10445 0
s 10470
= 10471 177
add0 42
law 10473
refl 10469
law 10475
subst 10472 10468 42 10474 10476
addS 42 0
law 10478
subst 10447 10469 10466 10477 10479
refl 10444
law 10481
subst 10467 10444 10466 10480 10482
= 10441 177
spec 8770 1 8771
refl 10440
law 10486
subst 10484 25 42 10485 10487
subst 10443 10466 10444 10483 10488
subst 10443 10444 10439 10465 10489
subst 10442 10440 10439 10490 10487
+ 9895 5
= 10492 1
+ 51 127
= 10494 218
refl 10369
law 10496
subst 10495 25 42 10485 10497
= 10141 10100
spec 10149 17 10150
spec 10499 1 10500
subst 10493 10369 10439 10498 10501
= 10431 13
= 9713 1
= 1 9930
= 9930 1
= 9936 177
refl 10380
law 10508
subst 10507 10176 17 10178 10509
addS 17 0
law 10511
subst 10506 10380 160 10510 10512
refl 10377
law 10514
subst 10505 10377 160 10513 10515
subst 10504 10377 10357 10456 10516
refl 161
law 10518
subst 10503 160 10357 10517 10519
subst 10438 10368 10439 10502 10520
subst 10438 10439 10440 10491 10521
subst 10432 25 5 10437 10522
mp 162 10430 10523
intro 10524
mp 10429 1164 10525
intro 10526
gen 10527
mp 99 1164 10528
intro 10529
dne 10530
intro 10531
gen 10532
gen 10533
mp 168 10425 10534
intro 10535
spec 122 1 1164
+ 105 5
= 10538 18
= 8917 105
= 297 104
imp 10540 10541
= 251 8
= 250 5
imp 10543 10544
all 10545
spec 40 105 1164
spec 10546 17 10547
spec 10542 5 10548
= 9255 1
+ 1 10445
+ 125 5
= 1 10552
= 10552 1
+ 8750 5
= 10555 1
+ 5 308
spec 10402 1 10403
spec 32 104 10558
+ 17 297
= 10560 25
refl 8903
law 10562
subst 10561 105 308 8735 10563
+ 8750 1
= 10565 9055
spec 8779 104 8780
spec 10566 1 10567
subst 10556 8903 10557 10564 10568
subst 10556 10557 10551 10559 10569
= 10552 13
spec 8566 5 8567
refl 151
law 10573
subst 10571 127 10445 10572 10574
subst 10554 10460 10551 10570 10575
subst 10553 151 10551 10576 10574
+ 308 5
= 8667 1
+ 1 127
= 8756 8
refl 10580
law 10582
subst 10581 127 10445 10572 10583
+ 8362 1
= 10585 8687
spec 22 104 8895
spec 10586 5 10587
subst 10579 10580 10551 10584 10588
= 9255 42
refl 10538
law 10591
subst 10590 105 308 8735 10592
subst 10550 10578 10551 10589 10593
subst 10550 10551 151 10577 10594
subst 10550 151 18 1164 10595
mp 10539 10549 10596
mp 106 10537 10597
intro 10598
mp 124 1164 10599
intro 10600
gen 10601
mp 154 1164 10602
intro 10603
dne 10604
intro 10605
gen 10606
gen 10607
gen 10608
mp 159 10536 10609
intro 10610
= 9837 138
imp 10612 86
all 10613
imp 10614 86
= 9849 371
imp 10616 86
all 10617
imp 10618 86
+ 1633 317
+ 371 10620
= 10621 138
spec 10617 10620 1164
+ 1186 61
+ 592 10624
= 10625 1644
= 1 240
+ 273 17
= 1 10628
refl 7621
law 10630
subst 10629 7621 119 1164 10631
refl 119
law 10633
subst 10627 119 7621 10632 10634
* 10628 5
+ 1186 10636
+ 592 10637
* 10628 1
= 10638 10639
subst 8742 105 17 1164 8744
subst 10079 17 105 10641 10085
= 10638 1
+ 1633 1196
+ 1938 10644
+ 61 10645
* 7621 105
* 10628 297
= 1 10648
= 10648 1
+ 5 240
* 10651 308
+ 17 273
* 10653 8362
= 10654 1
+ 61 1633
+ 1938 1196
+ 10656 10657
+ 490 1186
+ 1212 1907
+ 10659 10660
= 10661 1
+ 1633 10657
+ 61 10663
+ 1186 10660
+ 490 10665
= 10666 8371
+ 1186 7791
+ 1212 9753
= 10668 10669
+ 1196 8
+ 1196 1
+ 5 10672
= 10671 10673
all 10674
spec 34 1633 1164
spec 10675 1938 10676
spec 10670 1196 10677
refl 10664
law 10679
subst 10667 10663 10645 10678 10680
+ 10659 1
+ 490 9753
= 10682 10683
+ 1358 5
+ 10685 1
+ 1358 8
= 10686 10687
all 10688
spec 23 61 1164
spec 10689 1633 10690
spec 10684 10657 10691
subst 10662 10664 10646 10681 10692
* 5 308
* 240 308
+ 10694 10695
* 17 8362
* 273 8362
+ 10697 10698
= 10699 1
+ 10656 10695
+ 10659 10698
= 10702 10682
= 10698 1
+ 1955 371
+ 374 592
= 10706 1
+ 1938 371
+ 1212 592
= 10709 7791
refl 10708
law 10711
subst 10710 371 1196 4570 10712
+ 1 592
= 10706 10714
refl 10705
law 10716
subst 10715 1955 1938 1961 10717
subst 10707 10708 10657 10713 10718
* 273 8
+ 374 1665
= 10720 10721
* 363 8
+ 383 1669
= 10723 10724
all 10725
spec 71 240 1164
spec 10726 1 10727
spec 10722 104 10728
subst 10704 10705 10657 10719 10729
refl 10701
law 10731
subst 10703 10695 10657 10730 10732
+ 1 10698
= 10699 10734
= 10697 1
+ 56 1633
+ 66 1186
= 10738 9754
refl 10737
law 10740
subst 10739 56 61 1706 10741
* 104 8
+ 140 319
= 10743 10744
all 10745
spec 71 5 1164
spec 10746 1 10747
spec 69 104 10748
subst 10736 10737 10656 10742 10749
refl 10696
law 10751
subst 10735 10694 10656 10750 10752
subst 10700 10701 10658 10733 10753
* 10653 1
+ 67 1665
= 10755 10756
spec 8388 240 8389
spec 10757 308 10758
subst 10655 10696 10658 10754 10759
subst 10655 10658 10646 10693 10760
* 10651 105
* 10653 297
= 10763 10755
refl 10762
law 10765
subst 10764 105 308 8735 10766
* 1 297
= 10648 10768
spec 8887 5 8888
refl 10647
law 10771
subst 10769 7621 10651 10770 10772
subst 10650 10762 10652 10767 10773
subst 10650 10652 10646 10761 10774
subst 10649 10647 10646 10775 10772
+ 61 7738
+ 1196 10777
+ 490 7740
+ 1907 10779
= 10780 1
+ 1196 7738
+ 61 10782
+ 1907 7740
+ 490 10784
= 10785 8371
= 10784 1
+ 1196 1633
+ 1938 10788
+ 1907 1186
+ 1212 10790
= 10791 7791
+ 1907 1
+ 1 1907
= 10793 10794
spec 15 1196 1164
spec 10795 1633 10796
refl 10789
law 10798
subst 10792 10788 10644 10797 10799
+ 1907 7791
+ 1212 10793
= 10801 10802
+ 4606 8
+ 4606 1
+ 5 10805
= 10804 10806
all 10807
spec 34 1196 1164
spec 10808 1938 10809
spec 10803 1633 10810
subst 10787 10789 10645 10800 10811
refl 10783
law 10813
subst 10786 10782 10645 10812 10814
+ 1907 8371
+ 490 10793
= 10816 10817
spec 10808 61 10809
spec 10818 7738 10819
subst 10781 10783 10646 10815 10820
+ 1633 7622
+ 1196 10822
+ 1907 10637
= 10824 10793
= 10637 1
+ 61 1938
+ 1633 10827
+ 490 1212
+ 1186 10829
= 10830 1
+ 1633 1938
+ 61 10832
+ 1186 1212
+ 490 10834
= 10835 8371
spec 9755 1938 9756
refl 10833
law 10838
subst 10836 10832 7738 10837 10839
+ 1186 8371
= 10841 10683
spec 10675 61 10676
spec 10842 1938 10843
subst 10831 10833 10777 10840 10844
= 10637 9753
= 10636 1
* 10651 1
* 10653 5
= 10849 1
+ 56 1955
+ 66 374
= 10852 1
+ 61 1955
+ 490 374
= 10855 8371
refl 10854
law 10857
subst 10856 1955 1938 1961 10858
+ 1 374
= 10852 10860
refl 10851
law 10862
subst 10861 56 61 1706 10863
subst 10853 10854 10827 10859 10864
spec 10757 1 10758
subst 10850 10851 10827 10865 10866
= 10636 61
refl 7622
law 10869
subst 10868 7621 10651 10770 10870
subst 10847 10848 10827 10867 10871
refl 10822
law 10873
subst 10846 7622 10827 10872 10874
subst 10826 10828 10777 10845 10875
refl 10823
law 10877
subst 10825 10822 10777 10876 10878
+ 1 10637
= 10638 10880
+ 371 10822
refl 10882
law 10883
subst 10881 371 1196 4570 10884
subst 10643 10823 10778 10879 10885
subst 10643 10778 10646 10821 10886
subst 10643 10646 10647 10776 10887
subst 10640 105 17 10642 10888
subst 10626 7621 119 10635 10889
mp 10622 10623 10890
intro 10891
mp 10619 1164 10892
intro 10893
gen 10894
mp 108 1164 10895
intro 10896
dne 10897
mp 10615 1164 10898
intro 10899
gen 10900
mp 123 1164 10901
intro 10902
dne 10903
intro 10904
intro 10905
gen 10906
gen 10907
gen 10908
gen 10909
mp 150 10611 10910
intro 10911
+ 8757 1
= 10913 125
imp 10914 86
all 10915
imp 10916 86
+ 9109 1
= 10918 8757
imp 10919 86
all 10920
imp 10921 86
+ 8757 8
= 10923 125
spec 10920 8 1164
+ 9109 18
= 10926 308
+ 10628 1
= 10926 10928
= 10926 1
+ 5 9039
+ 1 10931
+ 7621 105
+ 10628 297
= 1 10934
= 10934 1
+ 10651 308
+ 10653 8362
= 10938 1
+ 5 9099
spec 32 9039 10558
+ 5 9102
+ 17 9104
= 10943 25
refl 10942
law 10945
subst 10944 9102 9099 9124 10946
+ 10653 1
+ 17 8726
= 10948 10949
spec 8779 240 8780
spec 10950 308 10951
subst 10939 10942 10940 10947 10952
subst 10939 10940 10932 10941 10953
+ 10651 105
+ 10653 297
= 10956 10948
refl 10955
law 10958
subst 10957 105 308 8735 10959
= 10934 9083
refl 10933
law 10962
subst 10961 7621 10651 10770 10963
subst 10936 10955 10937 10960 10964
subst 10936 10937 10932 10954 10965
subst 10935 10933 10932 10966 10963
+ 9039 13
+ 119 273
+ 10969 307
= 10970 1
+ 1 10651
+ 104 10972
+ 5 10653
+ 119 10974
= 10975 1
+ 104 10651
+ 1 10977
+ 119 10653
+ 5 10979
= 10980 8
spec 9056 240 9057
refl 10978
law 10983
subst 10981 10977 10931 10982 10984
spec 8688 10651 8694
subst 10976 10978 10932 10985 10986
+ 240 13
+ 104 10988
+ 273 307
+ 119 10990
= 10991 120
= 10990 1
+ 1 7621
+ 5 10628
= 10995 8
refl 10994
law 10997
subst 10996 7621 10651 10770 10998
spec 8728 5 9122
subst 10993 10994 10972 10999 11000
refl 10989
law 11002
subst 10992 10988 10972 11001 11003
+ 10969 1
+ 119 8726
= 11005 11006
spec 8707 240 8708
spec 11007 13 11008
subst 10971 10989 10973 11004 11009
subst 10971 10973 10932 10987 11010
+ 9039 8
+ 10969 18
= 11013 11005
refl 11012
law 11015
subst 11014 8 13 10364 11016
+ 1 18
= 10926 11018
refl 10923
law 11020
subst 11019 8757 9039 9112 11021
subst 10930 11012 10968 11017 11022
subst 10930 10968 10932 11011 11023
subst 10930 10932 10933 10967 11024
subst 10929 105 17 10642 11025
subst 10927 7621 119 10635 11026
mp 10924 10925 11027
intro 11028
mp 10922 1164 11029
intro 11030
gen 11031
mp 108 1164 11032
intro 11033
dne 11034
mp 10917 1164 11035
intro 11036
gen 11037
mp 123 1164 11038
intro 11039
dne 11040
intro 11041
intro 11042
gen 11043
gen 11044
gen 11045
gen 11046
mp 137 10912 11047
intro 11048
= 120 17
imp 11050 86
all 11051
imp 11052 86
= 296 104
imp 11054 86
all 11055
imp 11056 86
= 8686 17
spec 11055 8 1164
+ 240 18
= 11060 1
= 11060 13
= 1 119
= 1 250
refl 297
law 11065
subst 11064 297 104 1164 11066
refl 104
law 11068
subst 11063 104 297 11067 11069
+ 1 8362
+ 250 5
= 1 11072
= 11072 1
+ 335 5
= 11075 1
+ 5 8565
spec 32 119 10558
+ 17 7621
= 11079 25
refl 8687
law 11081
subst 11080 120 8565 8699 11082
spec 8776 1 8781
subst 11076 8687 11077 11083 11084
subst 11076 11077 11071 11078 11085
= 11072 13
refl 8917
law 11088
subst 11087 297 8362 8394 11089
subst 11074 10585 11071 11086 11090
subst 11073 8917 11071 11091 11089
+ 119 13
+ 240 307
= 11094 1
+ 5 250
= 11096 8
refl 9083
law 11098
subst 11097 297 8362 8394 11099
spec 8691 5 8731
subst 11095 9083 11071 11100 11101
= 11060 296
refl 8686
law 11104
subst 11103 8 13 10364 11105
subst 11061 11093 11071 11102 11106
subst 11061 11071 8917 11092 11107
subst 11062 297 104 11070 11108
subst 11061 105 17 10642 11109
mp 11058 11059 11110
intro 11111
mp 11057 1164 11112
intro 11113
gen 11114
mp 108 1164 11115
intro 11116
dne 11117
mp 11053 1164 11118
intro 11119
gen 11120
mp 108 1164 11121
intro 11122
dne 11123
intro 11124
intro 11125
gen 11126
gen 11127
gen 11128
mp 118 11049 11129
intro 11130
= 10121 1
spec 98 0 1164
= 10176 1
subst 11134 5 1 1164 10350
mp 11132 11133 11135
intro 11136
intro 11137
gen 11138
gen 11139
mp 103 11131 11140
intro 11141
spec 92 1 1164
spec 3 1 1164
mp 3 11143 11144
intro 11145
gen 11146
mp 95 11142 11147
intro 11148
= 10119 1
spec 87 0 1164
mp 11150 11151 10125
intro 11152
gen 11153
mp 90 11149 11154
intro 11155
* 66 177
* 5 177
* 17 11158
= 11157 11159
imp 81 11160
all 11161
* 56 0
* 1 0
* 5 11164
= 11163 11165
ind 81
* 66 0
= 11168 1
= 0 1
* 5 0
* 17 0
= 11172 67
= 1 11171
mul0 1
law 11175
refl 11164
law 11177
subst 11174 11164 0 11176 11178
refl 11171
law 11180
subst 11173 0 11164 11179 11181
= 1 11172
mul0 5
law 11184
subst 11183 11171 0 11185 11181
subst 11170 11171 11165 11182 11186
mul0 56
law 11188
subst 11169 0 11165 11187 11189
mp 11166 11167 11190
* 443 6
= 11192 1
+ 79 66
* 443 5
+ 11195 443
= 11196 1
+ 80 66
+ 503 443
= 11199 1
+ 56 5
* 17 11201
+ 66 17
* 104 11203
= 11204 319
* 17 6
= 1 11206
mulS 5 1
law 11208
refl 11158
law 11210
subst 11207 11158 11201 11209 11211
refl 11202
law 11213
subst 11205 11201 11158 11212 11214
= 1 11204
+ 66 1
* 104 11217
+ 503 319
= 11218 11219
* 119 8
+ 244 317
= 11221 11222
all 11223
spec 71 17 1164
spec 11224 56 11225
spec 11220 5 11226
subst 11216 11202 11198 11227 11214
subst 11200 11202 11159 11215 11228
+ 1 443
= 11196 11230
refl 11194
law 11232
subst 11231 79 80 1164 11233
subst 11197 11198 11159 11229 11234
mulS 66 1
law 11236
subst 11193 11194 11159 11235 11237
intro 11238
gen 11239
mp 11162 11191 11240
gen 11241
gen 11242
mp 84 11156 11243
intro 11244
* 315 5
= 11246 1
* 1 18
* 5 315
= 11249 1
+ 1631 61
+ 1633 490
= 11252 1
+ 67 61
+ 140 490
+ 140 1
= 11255 11256
spec 63 1 1164
spec 62 5 11258
refl 11254
law 11260
subst 11257 61 56 11259 11261
+ 1 490
= 11252 11263
spec 62 17 11258
refl 11251
law 11266
subst 11264 1631 67 11265 11267
subst 11253 11254 74 11262 11268
* 5 105
+ 1633 56
= 11270 11271
spec 71 1 1164
spec 70 17 11273
spec 11272 5 11274
subst 11250 11251 74 11269 11275
* 1 315
= 8458 11277
spec 63 18 1164
spec 11278 1 11279
subst 11247 11248 74 11276 11280
gen 11281
gen 11282
gen 11283
mp 78 11245 11284
intro 11285
* 17 10330
* 17 177
+ 66 11288
= 11287 11289
imp 69 11290
all 11291
* 5 10119
+ 56 11171
= 11293 11294
ind 69
* 17 10121
= 11297 1
= 66 1
+ 56 0
+ 66 0
= 11301 11217
refl 11300
law 11303
subst 11302 0 11171 11186 11304
= 1 11301
add0 56
law 11307
subst 11306 11300 56 11308 11304
subst 11299 11300 11294 11305 11309
= 11297 67
refl 11293
law 11312
subst 11311 10119 1 10125 11313
subst 11298 56 11294 11310 11314
mp 11295 11296 11315
* 104 10344
= 11317 1
* 17 9
s 18
* 104 11320
= 11321 1
+ 65 17
* 104 18
+ 11324 104
= 11325 1
+ 68 17
+ 443 140
+ 11328 104
= 11329 1
+ 67 17
+ 66 11331
+ 140 104
+ 443 11333
+ 443 1
= 11334 11335
* 104 6
= 1 11337
mulS 17 1
law 11339
refl 11288
law 11341
subst 11338 11288 11331 11340 11342
refl 11332
law 11344
subst 11336 11331 11288 11343 11345
+ 11328 1
+ 443 11256
= 11347 11348
+ 380 5
+ 11350 1
+ 380 8
= 11351 11352
all 11353
spec 23 66 1164
spec 11354 67 11355
spec 11349 17 11356
subst 11330 11332 11289 11346 11357
= 11325 308
refl 11323
law 11360
subst 11359 65 68 1164 11361
subst 11326 11327 11289 11358 11362
mulS 17 8
law 11364
subst 11322 11323 11289 11363 11365
= 11317 319
addS 5 1
law 11368
refl 11287
law 11370
subst 11367 10330 9 11369 11371
subst 11318 11319 11289 11366 11372
intro 11373
gen 11374
mp 11292 11316 11375
gen 11376
gen 11377
mp 72 11286 11378
intro 11379
* 177 5
= 11158 11381
imp 62 11382
all 11383
= 11164 48
ind 62
= 11171 1
* 0 5
= 1 11388
spec 49 1 1164
refl 48
law 11391
subst 11389 48 0 11390 11392
subst 11387 0 48 11393 11176
mp 11385 11386 11394
= 11206 1
= 11203 1
+ 61 5
* 6 17
= 1 11399
spec 59 1 1164
spec 58 5 11401
refl 11381
law 11403
subst 11400 11381 11398 11402 11404
= 11203 42
refl 11201
law 11407
subst 11406 56 61 1164 11408
subst 11397 11398 11381 11405 11409
subst 11396 11201 11381 11410 11209
intro 11411
gen 11412
mp 11384 11395 11413
gen 11414
mp 64 11380 11415
intro 11416
* 6 177
+ 11158 177
= 11418 11419
imp 58 11420
all 11421
* 177 0
+ 11164 0
= 11423 11424
ind 58
* 6 0
= 11427 1
+ 11171 0
= 1 11429
add0 11164
law 11431
refl 11424
law 11433
subst 11430 11424 11164 11432 11434
subst 11170 11164 11424 11435 11179
mul0 177
law 11437
subst 11428 0 11424 11436 11438
mp 11425 11426 11439
* 160 6
= 11441 1
+ 55 6
* 160 5
+ 11444 160
= 11445 1
+ 57 6
+ 66 5
+ 11448 160
= 11449 1
+ 57 5
s 11451
+ 11448 17
s 11453
= 11454 1
+ 11201 1
s 11456
+ 11203 5
s 11458
= 11459 1
+ 11201 177
+ 11203 6
= 11462 10332
refl 11461
law 11464
subst 11463 11201 11158 11212 11465
= 1 11462
addS 11201 1
law 11468
subst 11467 11461 11457 11469 11465
subst 11460 11461 11419 11466 11470
= 11454 177
+ 11448 1
+ 11217 5
= 11473 11474
+ 443 5
+ 11476 1
+ 11335 5
= 11477 11478
all 11479
spec 29 56 1164
spec 11480 1 11481
spec 11475 5 11482
refl 11452
law 11484
subst 11472 11451 11456 11483 11485
subst 11455 11457 11419 11471 11486
addS 57 5
law 11488
subst 11450 11452 11419 11487 11489
= 11445 10336
refl 11443
law 11492
subst 11491 55 57 1164 11493
subst 11446 11447 11419 11490 11494
mulS 6 1
law 11496
subst 11442 11443 11419 11495 11497
intro 11498
gen 11499
mp 11422 11440 11500
gen 11501
mp 60 11417 11502
intro 11503
* 51 177
= 11505 177
imp 53 11506
all 11507
* 51 0
= 11509 0
ind 53
mul0 51
law 11512
mp 11510 11511 11513
* 51 6
= 11515 1
+ 52 51
+ 9900 51
= 11518 1
+ 52 0
s 11520
+ 9900 0
s 11522
= 11523 1
s 52
s 9900
= 11526 177
refl 11525
law 11528
subst 11527 52 1 1164 11529
= 11523 177
add0 52
law 11532
refl 11521
law 11534
subst 11531 11520 52 11533 11535
subst 11524 11525 177 11530 11536
addS 52 0
law 11538
subst 11519 11521 177 11537 11539
mulS 51 1
law 11541
subst 11516 11517 177 11540 11542
intro 11543
gen 11544
mp 11508 11514 11545
mp 54 11504 11546
intro 11547
* 0 177
= 11549 0
imp 49 11550
all 11551
* 0 0
= 11553 0
ind 49
mul0 0
law 11556
mp 11554 11555 11557
* 0 6
= 11559 1
+ 48 0
+ 11388 0
= 11562 1
add0 48
law 11564
subst 11563 48 0 1164 11565
mulS 0 1
law 11567
subst 11560 11561 0 11566 11568
intro 11569
gen 11570
mp 11552 11558 11571
mp 50 11548 11572
intro 11573
= 105 25
= 104 17
imp 11575 11576
= 120 8
= 119 5
imp 11578 11579
all 11580
spec 40 17 1164
spec 11581 5 11582
spec 11577 1 11583
= 127 1
= 10445 1
spec 14 5 10114
subst 11586 13 8 11587 1164
subst 11585 42 8 11588 10485
mp 36 11584 11589
intro 11590
gen 11591
gen 11592
gen 11593
mp 47 11574 11594
intro 11595
+ 17 177
= 11597 10330
imp 11598 37
imp 38 11599
all 11600
= 10121 10119
imp 11602 96
ind 38
subst 11134 10119 1 10125 1164
subst 10053 10121 1 11605 10353
intro 11606
mp 11603 11604 11607
= 10440 9
inj 25 8
law 11610
+ 104 6
= 11612 1
subst 11613 10330 9 11369 1164
= 1 11612
addS 17 1
law 11616
refl 11597
law 11618
subst 11615 11597 10440 11617 11619
subst 10443 11597 9 11614 11620
mp 11609 11611 11621
mp 36 1164 11622
intro 11623
intro 11624
gen 11625
mp 11601 11608 11626
gen 11627
gen 11628
mp 41 11596 11629
intro 11630
+ 104 18
= 11632 1
+ 315 5
= 11634 1
+ 307 1
+ 8535 1
+ 17 105
= 11637 11638
spec 8779 17 8780
spec 11639 1 11640
= 11634 13
refl 19
law 11643
subst 11642 18 307 8772 11644
subst 11635 11636 31 11641 11645
= 1 11634
+ 315 1
+ 104 25
= 11648 11649
spec 8919 5 8920
spec 11650 1 11651
subst 11647 19 20 11652 11644
subst 11633 19 31 11646 11653
gen 11654
gen 11655
gen 11656
mp 35 11631 11657
intro 11658
+ 17 13
+ 127 17
= 1 11661
spec 8919 1 8920
spec 8778 5 11663
refl 26
law 11665
subst 11662 26 11660 11664 11666
= 11632 105
refl 20
law 11669
subst 11668 8 13 10364 11670
subst 11633 11660 26 11667 11671
subst 11635 20 26 11672 11652
gen 11673
gen 11674
gen 11675
mp 30 11659 11676
intro 11677
+ 18 177
+ 17 10330
= 11679 11680
imp 21 11681
all 11682
+ 8 0
+ 5 10119
= 11684 11685
ind 21
+ 18 0
= 11688 1
= 18 25
= 1 10121
refl 10119
law 11692
subst 11691 10119 1 10125 11693
refl 8
law 11695
subst 11690 1 10119 11694 11696
add0 8
law 11698
subst 11689 8 11685 11697 11699
mp 11686 11687 11700
+ 315 6
= 11702 1
s 19
s 11634
= 11705 1
s 20
s 11632
= 11708 1
+ 17 9
+ 104 11320
= 11711 105
= 1 10344
subst 11713 10330 9 11369 10409
refl 11710
law 11715
subst 11712 9 10330 11714 11716
= 1 11711
addS 17 8
law 11719
subst 11718 11710 11707 11720 11716
subst 11709 11710 11680 11717 11721
= 11705 177
refl 11704
law 11724
subst 11723 19 20 1164 11725
subst 11706 11707 11680 11722 11726
addS 18 1
law 11728
subst 11703 11704 11680 11727 11729
intro 11730
gen 11731
mp 11683 11701 11732
gen 11733
gen 11734
mp 24 11678 11735
intro 11736
+ 177 5
= 10330 11738
imp 14 11739
all 11740
= 10119 2
ind 14
+ 0 5
= 1 11744
refl 2
law 11746
subst 11745 2 1 11144 11747
subst 11132 1 2 11748 10125
mp 11742 11743 11749
= 11320 1
s 13
+ 6 17
= 1 11753
spec 11 1 1164
spec 10 5 11755
refl 11738
law 11757
subst 11754 11738 11752 11756 11758
= 11320 177
refl 9
law 11761
subst 11760 8 13 1164 11762
subst 11751 11752 11738 11759 11763
subst 10345 9 11738 11764 11369
intro 11765
gen 11766
mp 11741 11750 11767
gen 11768
mp 16 11737 11769
intro 11770
+ 6 177
s 10330
= 11772 11773
imp 10 11774
all 11775
+ 177 0
= 11777 10120
ind 10
+ 6 0
= 11780 1
subst 10294 1 10119 11694 10319
add0 177
law 11783
subst 11781 177 10120 11782 11784
mp 11778 11779 11785
+ 160 6
= 11787 1
s 7
s 10346
= 11790 1
s 9
s 11320
= 11793 177
refl 11792
law 11795
subst 11794 9 10330 11714 11796
= 11790 177
refl 11789
law 11799
subst 11798 7 9 1164 11800
subst 11791 11792 11773 11797 11801
addS 6 1
law 11803
subst 11788 11789 11773 11802 11804
intro 11805
gen 11806
mp 11776 11786 11807
gen 11808
mp 12 11771 11809
intro 11810
+ 0 177
= 11812 177
imp 3 11813
all 11814
+ 0 0
= 11816 0
ind 3
add0 0
law 11819
mp 11817 11818 11820
+ 0 6
= 11822 1
s 2
s 11744
= 11825 177
refl 11824
law 11827
subst 11826 2 1 1164 11828
addS 0 1
law 11830
subst 11823 11824 177 11829 11831
intro 11832
gen 11833
mp 11815 11821 11834
mp 4 11811 11835"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n10) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n12) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n13) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n14) → False)) → False) → (((∀ n15 : Nat, (((((n0 * n11) + (n3 * n10)) + n15) = ((n1 * n11) + (n2 * n10))) → False)) → False) → ((((n6 * (n12 * n10)) + (((n5 * n10) + (n1 * n12)) * n13)) = ((n7 * (n12 * n10)) + (((n4 * n10) + (n0 * n12)) * n13))) → ((((n8 * (n12 * n11)) + (((n5 * n11) + (n3 * n12)) * n14)) = ((n9 * (n12 * n11)) + (((n4 * n11) + (n2 * n12)) * n14))) → ((∀ n15 : Nat, (((((n6 * n14) + (n9 * n13)) + n15) = ((n7 * n14) + (n8 * n13))) → False)) → False)))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n10)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n12)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n13)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n14)) → ((∃ n15 : Nat, ((((n0 * n11) + (n3 * n10)) + n15) = ((n1 * n11) + (n2 * n10)))) → ((((n6 * (n12 * n10)) + (((n5 * n10) + (n1 * n12)) * n13)) = ((n7 * (n12 * n10)) + (((n4 * n10) + (n0 * n12)) * n13))) → ((((n8 * (n12 * n11)) + (((n5 * n11) + (n3 * n12)) * n14)) = ((n9 * (n12 * n11)) + (((n4 * n11) + (n2 * n12)) * n14))) → (∃ n15 : Nat, ((((n6 * n14) + (n9 * n13)) + n15) = ((n7 * n14) + (n8 * n13))))))))))))))))))))))))))) :=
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
