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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 4 2
v n3
= 10 11
imp 12 6
all 13
imp 14 6
v n2
= 10 16
imp 17 6
all 18
imp 19 6
= 2 1
imp 20 21
imp 15 22
all 23
= 3 16
imp 25 6
all 26
imp 27 6
v n4
= 10 29
imp 30 6
all 31
imp 32 6
imp 15 21
imp 33 34
all 35
* 4 16
s 37
+ 38 2
v n5
= 39 40
imp 41 6
all 42
imp 43 6
* 40 4
+ 45 2
* 16 29
= 46 47
+ 11 16
+ 49 2
= 50 29
imp 51 6
all 52
imp 53 6
imp 48 54
+ 47 2
= 56 45
imp 57 54
+ 45 47
= 2 59
imp 60 54
imp 61 6
imp 58 62
imp 63 6
imp 64 6
imp 55 65
imp 66 6
imp 44 67
imp 36 68
imp 28 69
all 70
all 71
all 72
imp 73 6
all 74
imp 75 6
imp 24 76
imp 9 77
all 78
all 79"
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
imp 188 123
all 246
all 247
= 7 17
imp 249 89
all 250
imp 251 89
imp 215 252
all 253
all 254
s 163
+ 256 1
= 257 69
imp 258 89
all 259
imp 260 89
s 127
+ 262 1
= 263 17
imp 264 89
all 265
imp 266 89
imp 261 267
all 268
all 269
all 270
s 142
+ 272 1
= 273 127
imp 274 89
all 275
imp 276 89
s 148
+ 278 1
= 279 150
imp 280 89
all 281
imp 282 89
imp 123 283
imp 277 284
all 285
all 286
all 287
all 288
+ 51 1
= 290 5
imp 291 89
all 292
imp 293 89
= 25 69
imp 295 89
all 296
imp 297 89
imp 294 298
all 299
all 300
= 70 5
imp 302 89
all 303
imp 304 89
imp 207 123
imp 305 306
all 307
all 308
imp 231 89
all 310
imp 311 89
imp 312 206
all 313
= 59 17
imp 315 89
all 316
imp 317 89
imp 318 318
imp 102 319
all 320
imp 321 89
imp 92 322
imp 323 89
imp 324 89
imp 102 325
imp 326 89
all 327
imp 294 212
all 329
= 290 6
imp 331 89
all 332
imp 333 89
all 334
= 7 262
imp 336 89
all 337
imp 338 89
* 262 1
+ 340 5
= 341 17
imp 342 89
all 343
imp 344 89
imp 345 89
imp 339 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
= 7 127
imp 354 89
all 355
imp 356 89
+ 69 1
= 358 127
imp 359 89
imp 357 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 294 368
all 369
all 370
= 17 0
= 1 127
imp 372 373
= 290 127
imp 375 89
all 376
imp 377 89
* 127 1
+ 379 5
= 380 142
imp 381 89
all 382
imp 383 89
imp 384 89
imp 357 385
imp 386 89
imp 378 387
imp 388 89
imp 374 389
imp 390 89
imp 362 391
all 392
all 393
all 394
all 395
= 5 0
= 1 17
imp 397 398
= 290 17
imp 400 89
all 401
imp 402 89
+ 70 5
= 404 127
imp 405 89
all 406
imp 407 89
imp 408 89
imp 252 409
imp 410 89
imp 403 411
imp 412 89
imp 399 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
= 59 127
imp 421 89
all 422
imp 423 89
= 59 142
imp 425 89
all 426
imp 427 89
imp 424 318
imp 428 429
all 430
imp 431 89
imp 318 432
imp 433 89
imp 434 89
imp 424 435
imp 436 89
imp 428 318
imp 424 438
all 439
imp 440 89
imp 424 441
imp 442 89
imp 443 89
imp 318 444
imp 445 89
imp 437 446
all 447
all 448
all 449
= 379 17
imp 451 89
all 452
imp 453 89
= 379 18
imp 455 89
all 456
imp 457 89
= 379 5
imp 459 89
all 460
imp 461 89
imp 458 462
imp 454 463
all 464
all 465
all 466
imp 458 454
imp 462 468
all 469
all 470
all 471
+ 17 163
+ 0 379
= 473 474
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 305
all 482
all 483
v n5
* 485 5
+ 142 486
* 485 1
+ 127 488
= 487 489
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
+ 127 486
+ 17 488
= 497 498
imp 499 89
all 500
imp 501 89
imp 502 89
all 503
imp 504 89
= 487 498
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 505 512
imp 496 513
all 514
all 515
all 516
all 517
* 142 5
+ 127 519
* 142 1
+ 17 521
= 520 522
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
+ 17 519
+ 127 521
= 530 531
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 529 538
all 539
all 540
all 541
= 521 127
imp 543 89
all 544
imp 545 89
imp 529 505
imp 546 547
all 548
all 549
all 550
all 551
imp 305 481
all 553
all 554
= 59 485
imp 556 89
all 557
imp 558 89
imp 559 318
imp 428 560
all 561
imp 562 89
imp 428 563
imp 564 89
imp 565 89
imp 424 566
imp 567 89
imp 424 560
all 569
imp 570 89
imp 428 571
imp 572 89
imp 573 89
imp 318 574
imp 575 89
imp 568 576
imp 496 577
all 578
all 579
all 580
all 581
imp 372 397
= 7 142
imp 584 89
all 585
imp 586 89
* 127 17
+ 588 1
= 589 142
imp 590 89
imp 587 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 378 596
imp 597 89
imp 583 598
imp 599 89
imp 362 600
all 601
all 602
all 603
all 604
imp 397 206
imp 403 365
imp 607 89
imp 606 608
imp 609 89
imp 610 89
all 611
imp 612 89
all 613
all 614
s 485
= 273 616
imp 617 89
all 618
imp 619 89
* 272 5
+ 621 127
= 622 485
* 272 1
+ 624 17
= 625 485
imp 626 219
imp 623 627
imp 620 628
all 629
all 630
all 631
all 632
all 633
all 634
= 263 485
imp 636 89
all 637
imp 638 89
* 142 127
+ 640 17
= 641 485
imp 642 89
imp 639 643
imp 644 89
= 7 485
imp 646 89
all 647
imp 648 89
+ 519 1
= 650 485
imp 651 89
imp 649 652
imp 653 89
= 127 5
= 17 1
imp 656 89
imp 655 657
imp 658 89
imp 654 659
imp 645 660
all 661
all 662
all 663
all 664
all 665
all 666
imp 391 362
imp 600 668
imp 378 669
all 670
all 671
all 672
all 673
imp 391 359
imp 600 675
all 676
all 677
all 678
all 679
+ 142 379
= 473 681
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 415 688
all 689
all 690
all 691
= 127 0
= 5 17
imp 693 694
= 290 142
imp 696 89
all 697
imp 698 89
= 184 142
imp 700 89
all 701
imp 702 89
+ 521 17
= 704 127
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 699 711
imp 712 89
imp 695 713
imp 714 89
imp 559 438
all 716
imp 717 89
imp 424 718
imp 719 89
imp 720 89
imp 428 721
imp 722 89
imp 576 723
imp 715 724
all 725
all 726
all 727
all 728
= 25 127
imp 730 89
all 731
imp 732 89
imp 437 89
all 734
imp 735 89
imp 733 736
all 737
all 738
all 739
all 736
all 741
imp 305 462
imp 454 743
all 744
all 745
all 746
* 588 1
= 748 163
imp 749 89
all 750
imp 751 89
imp 305 752
all 753
all 754
all 755
imp 372 89
imp 752 305
imp 757 758
all 759
all 760
all 761
= 379 485
imp 763 89
all 764
imp 765 89
= 379 142
imp 767 89
all 768
imp 769 89
v n6
= 59 771
imp 772 89
all 773
imp 774 89
imp 559 428
imp 775 776
all 777
imp 778 89
imp 770 779
imp 780 89
imp 781 89
imp 766 782
imp 783 89
* 17 485
= 59 785
imp 786 89
all 787
imp 788 89
* 17 142
= 59 790
imp 791 89
all 792
imp 793 89
* 17 127
= 59 795
imp 796 89
all 797
imp 798 89
imp 794 799
imp 789 800
imp 784 801
all 802
all 803
all 804
all 805
all 806
imp 119 305
all 808
all 809
= 1 51
imp 318 811
imp 424 812
all 813
= 55 17
imp 815 89
all 816
imp 817 89
= 59 51
imp 819 89
all 820
imp 821 89
imp 318 822
imp 424 823
all 824
imp 825 89
imp 97 826
imp 827 89
imp 828 89
imp 818 829
imp 830 89
imp 814 831
all 832
all 833
= 379 69
imp 835 89
all 836
imp 837 89
imp 454 838
all 839
all 840
all 841
imp 424 811
imp 318 843
all 844
= 59 588
imp 846 89
all 847
imp 848 89
imp 849 424
imp 424 849
imp 851 89
imp 850 852
imp 853 89
imp 845 854
all 855
all 856
all 857
imp 814 845
all 859
all 860
imp 428 811
imp 559 862
all 863
* 5 17
= 379 865
imp 866 398
imp 814 867
imp 864 868
imp 294 869
imp 378 870
all 871
all 872
all 873
all 874
imp 559 811
imp 775 876
all 877
imp 428 843
all 879
s 865
+ 881 1
= 882 142
imp 883 89
all 884
imp 885 89
= 650 795
+ 127 17
+ 888 1
+ 485 142
= 889 890
imp 891 89
all 892
imp 893 89
imp 887 894
imp 886 895
imp 880 896
imp 878 897
imp 403 898
imp 699 899
all 900
all 901
all 902
all 903
all 904
+ 795 1
= 906 519
imp 907 894
imp 886 908
imp 880 909
imp 878 910
imp 403 911
imp 699 912
all 913
all 914
all 915
all 916
all 917
+ 379 865
= 919 0
imp 920 866
all 921
all 922
all 923
all 924
+ 519 795
= 1 926
imp 927 894
imp 886 928
imp 880 929
imp 878 930
imp 403 931
imp 699 932
all 933
all 934
all 935
all 936
all 937
imp 928 89
imp 908 939
imp 940 89
imp 941 89
imp 895 942
imp 943 89
imp 886 944
imp 880 945
imp 403 946
all 947
all 948
all 949
= 882 485
imp 951 89
all 952
imp 953 89
+ 486 1
= 955 790
= 889 142
imp 957 89
all 958
imp 959 89
imp 956 960
+ 790 1
= 962 486
imp 963 960
+ 486 790
= 1 965
imp 966 960
imp 967 89
imp 964 968
imp 969 89
imp 970 89
imp 961 971
imp 972 89
imp 954 973
imp 880 974
imp 403 975
all 976
all 977
all 978
imp 979 89
hyp
spec 980 8 981
= 290 485
imp 983 89
all 984
imp 985 89
v n7
= 59 987
imp 988 89
all 989
imp 990 89
imp 775 811
imp 991 992
all 993
* 5 127
s 995
+ 996 1
= 997 485
imp 998 89
all 999
imp 1000 89
* 485 17
+ 1002 1
* 127 142
= 1003 1004
+ 142 127
+ 1006 1
+ 771 485
= 1007 1008
imp 1009 89
all 1010
imp 1011 89
imp 1005 1012
imp 1001 1013
imp 864 1014
imp 994 1015
imp 378 1016
imp 986 1017
= 290 771
imp 1019 89
all 1020
imp 1021 89
v n8
= 59 1023
imp 1024 89
all 1025
imp 1026 89
imp 991 811
imp 1027 1028
all 1029
imp 775 843
all 1031
= 882 771
imp 1033 89
all 1034
imp 1035 89
* 771 5
+ 1037 1
* 142 485
= 1038 1039
+ 485 17
+ 1041 1
+ 987 771
= 1042 1043
imp 1044 89
all 1045
imp 1046 89
imp 1040 1047
imp 1036 1048
imp 1032 1049
imp 1030 1050
imp 403 1051
imp 1022 1052
all 1053
= 290 987
imp 1055 89
all 1056
imp 1057 89
v n9
= 59 1059
imp 1060 89
all 1061
imp 1062 89
imp 1027 811
imp 1063 1064
all 1065
= 882 987
imp 1067 89
all 1068
imp 1069 89
* 987 5
+ 1071 1
* 17 771
= 1072 1073
+ 1023 987
= 889 1075
imp 1076 89
all 1077
imp 1078 89
imp 1074 1079
imp 1070 1080
imp 880 1081
imp 1066 1082
imp 403 1083
imp 1058 1084
all 1085
all 1086
v n10
= 59 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 876
all 1093
* 1023 5
+ 1095 1
= 1096 795
+ 1059 142
= 889 1098
imp 1099 89
all 1100
imp 1101 89
imp 1097 1102
imp 886 1103
imp 880 1104
imp 1094 1105
imp 403 1106
imp 699 1107
all 1108
all 1109
all 1110
spec 904 142 981
spec 1111 127 1112
spec 1087 17 1113
spec 1054 5 1114
spec 1018 1 1115
mp 699 1116 981
mp 403 1117 981
mp 878 1118 981
mp 880 1119 981
mp 886 1120 981
mp 887 1121 981
intro 1122
mp 895 981 1123
+ 1004 1
= 1125 1002
imp 1126 1012
imp 1001 1127
imp 864 1128
imp 994 1129
imp 378 1130
imp 986 1131
+ 1039 1
= 1133 1037
imp 1134 1047
imp 1036 1135
imp 1032 1136
imp 1030 1137
imp 403 1138
imp 1022 1139
all 1140
+ 1073 1
= 1142 1071
imp 1143 1079
imp 1070 1144
imp 880 1145
imp 1066 1146
imp 403 1147
imp 1058 1148
all 1149
all 1150
= 906 1095
imp 1152 1102
imp 886 1153
imp 880 1154
imp 1094 1155
imp 403 1156
imp 699 1157
all 1158
all 1159
all 1160
spec 917 142 981
spec 1161 127 1162
spec 1151 17 1163
spec 1141 5 1164
spec 1132 1 1165
mp 699 1166 981
mp 403 1167 981
mp 878 1168 981
mp 880 1169 981
mp 886 1170 981
mp 907 1171 981
intro 1172
mp 908 981 1173
+ 1002 1004
= 1 1175
imp 1176 1012
imp 1001 1177
imp 864 1178
imp 994 1179
imp 378 1180
imp 986 1181
+ 1037 1039
= 1 1183
imp 1184 1047
imp 1036 1185
imp 1032 1186
imp 1030 1187
imp 403 1188
imp 1022 1189
all 1190
+ 1071 1073
= 1 1192
imp 1193 1079
imp 1070 1194
imp 880 1195
imp 1066 1196
imp 403 1197
imp 1058 1198
all 1199
all 1200
+ 1095 795
= 1 1202
imp 1203 1102
imp 886 1204
imp 880 1205
imp 1094 1206
imp 403 1207
imp 699 1208
all 1209
all 1210
all 1211
spec 937 142 981
spec 1212 127 1213
spec 1201 17 1214
spec 1191 5 1215
spec 1182 1 1216
mp 699 1217 981
mp 403 1218 981
mp 878 1219 981
mp 880 1220 981
mp 886 1221 981
mp 927 1222 981
intro 1223
mp 928 1174 1224
intro 1225
mp 941 1124 1226
intro 1227
intro 1228
intro 1229
intro 1230
gen 1231
gen 1232
gen 1233
mp 950 982 1234
intro 1235
intro 1236
intro 1237
gen 1238
gen 1239
intro 1240
= 25 142
imp 1242 89
all 1243
imp 1244 89
= 128 485
imp 1246 89
all 1247
imp 1248 89
= 143 771
imp 1250 89
all 1251
imp 1252 89
+ 771 5
= 1007 1254
imp 1255 89
all 1256
imp 1257 89
imp 136 1258
imp 1253 1259
+ 485 1
= 1261 987
imp 1262 89
all 1263
imp 1264 89
+ 987 5
= 1042 1266
imp 1267 89
all 1268
imp 1269 89
imp 123 1270
imp 1265 1271
all 1272
+ 771 1
= 1274 127
imp 1275 89
all 1276
imp 1277 89
+ 771 17
+ 1279 1
= 1280 150
imp 1281 89
all 1282
imp 1283 89
imp 123 1284
imp 1278 1285
all 1286
all 1287
spec 159 17 981
spec 1288 142 1289
spec 1273 5 1290
spec 1260 127 1291
= 263 616
imp 1293 89
all 1294
imp 1295 89
= 273 6
imp 1297 89
all 1298
imp 1299 89
= 143 5
imp 1301 89
all 1302
imp 1303 89
imp 1300 1304
spec 247 17 981
spec 1305 142 1306
s 1004
+ 1308 1
* 616 142
= 1309 1310
imp 1311 89
all 1312
imp 1313 89
s 519
+ 1315 1
s 771
* 1317 5
= 1316 1318
imp 1319 89
all 1320
imp 1321 89
= 273 1317
imp 1323 89
all 1324
imp 1325 89
imp 1322 1326
s 486
+ 1328 1
= 1329 69
imp 1330 89
all 1331
imp 1332 89
+ 616 1
= 1334 17
imp 1335 89
all 1336
imp 1337 89
imp 1333 1338
all 1339
spec 270 17 981
spec 1340 272 1341
spec 1327 127 1342
+ 1002 5
s 1344
+ 1345 1
= 1346 1310
imp 1347 89
all 1348
imp 1349 89
= 1309 1345
imp 1351 89
all 1352
imp 1353 89
s 1039
+ 1355 1
* 771 127
+ 1357 17
s 1358
= 1356 1359
imp 1360 89
all 1361
imp 1362 89
+ 1359 1
= 1364 5
imp 1365 89
all 1366
imp 1367 89
= 1356 5
imp 1369 89
all 1370
imp 1371 89
imp 1368 1372
imp 1363 1373
* 272 127
* 485 771
s 1376
+ 1377 1
= 1378 17
imp 1379 89
all 1380
imp 1381 89
= 1378 5
imp 1383 89
all 1384
imp 1385 89
imp 123 1386
imp 1382 1387
all 1388
s 650
s 795
spec 140 1391 981
spec 1389 1390 1392
spec 1374 1375 1393
= 1125 1344
imp 1395 89
all 1396
imp 1397 89
= 1133 5
imp 1399 89
all 1400
imp 1401 89
= 1356 6
imp 1403 89
all 1404
imp 1405 89
imp 1402 1406
spec 190 795 981
spec 1407 650 1408
+ 0 1004
+ 1410 1
= 1411 1344
imp 1412 89
all 1413
imp 1414 89
= 1125 1410
imp 1416 89
all 1417
imp 1418 89
+ 0 1039
= 1133 1420
imp 1421 89
all 1422
imp 1423 89
+ 1420 1
= 1425 5
imp 1426 89
all 1427
imp 1428 89
imp 1429 1402
imp 1424 1430
+ 1376 1
= 1432 17
imp 1433 89
all 1434
imp 1435 89
= 1432 5
imp 1437 89
all 1438
imp 1439 89
imp 123 1440
imp 1436 1441
all 1442
+ 0 795
spec 140 795 981
spec 1443 1444 1445
spec 1431 650 1446
= 795 1444
= 1004 1
imp 1449 1402
spec 125 795 981
spec 1450 1444 1451
= 1 1410
spec 3 795 981
refl 1444
law 1455
subst 1453 1444 795 1454 1456
mp 1448 1452 1457
mp 1419 1447 1458
+ 1002 1175
+ 1460 1
= 1461 1344
imp 1462 89
all 1463
imp 1464 89
= 1411 1460
imp 1466 89
all 1467
imp 1468 89
+ 1357 1039
+ 1357 1470
= 1425 1471
imp 1472 89
all 1473
imp 1474 89
+ 1471 1
= 1476 5
imp 1477 89
all 1478
imp 1479 89
imp 1480 1429
imp 1475 1481
+ 0 1376
+ 1483 1
= 1484 17
imp 1485 89
all 1486
imp 1487 89
= 1484 5
imp 1489 89
all 1490
imp 1491 89
imp 123 1492
imp 1488 1493
all 1494
+ 519 926
spec 140 1444 981
spec 1495 1496 1497
spec 1482 650 1498
= 1125 1175
imp 1500 89
all 1501
imp 1502 89
= 2 1002
imp 1504 89
all 1505
imp 1506 89
= 2 1357
imp 1508 89
all 1509
imp 1510 89
+ 1357 5
= 1425 1512
imp 1513 89
all 1514
imp 1515 89
imp 1402 1516
imp 1511 1517
* 987 142
= 2 1519
imp 1520 89
all 1521
imp 1522 89
+ 0 17
+ 1524 1
+ 1519 5
= 1525 1526
imp 1527 89
all 1528
imp 1529 89
imp 123 1530
imp 1523 1531
all 1532
= 2 127
imp 1534 89
all 1535
imp 1536 89
= 1525 150
imp 1538 89
all 1539
imp 1540 89
imp 123 1541
imp 1537 1542
all 1543
all 1544
spec 159 0 981
spec 1545 519 1546
spec 1533 795 1547
spec 1518 926 1548
spec 112 519 981
mp 1507 1549 1550
= 1411 1175
imp 1552 89
all 1553
imp 1554 89
spec 1431 926 1446
mp 1419 1556 1458
+ 1175 1
= 1558 1175
imp 1559 89
all 1560
imp 1561 89
= 1425 1470
imp 1563 89
all 1564
imp 1565 89
+ 1470 1
= 1567 5
imp 1568 89
all 1569
imp 1570 89
imp 1571 1429
imp 1566 1572
spec 1495 926 1497
spec 1573 926 1574
= 1125 1004
imp 1576 89
all 1577
imp 1578 89
spec 1518 795 1548
mp 1507 1580 1550
spec 107 795 981
mp 1579 1581 1582
mp 1555 1575 1583
= 926 926
= 1175 1
imp 1586 1571
spec 125 926 981
spec 1587 926 1588
refl 926
law 1590
mp 1585 1589 1591
mp 1562 1584 1592
mp 1555 1557 1593
mp 1503 1551 1594
mp 1469 1499 1595
= 1496 650
= 1460 1
imp 1598 1480
spec 125 1496 981
spec 1599 650 1600
= 1460 1003
= 1 5
refl 1
law 1604
subst 1603 1 926 981 1605
refl 1496
law 1607
subst 1602 926 1 1606 1608
mp 1597 1601 1609
mp 1465 1596 1610
mp 1415 1459 1611
mp 1398 1409 1612
mp 1354 1394 1613
+ 5 1002
s 1615
+ 1616 1
= 1617 1310
imp 1618 89
all 1619
imp 1620 89
= 1346 1616
imp 1622 89
all 1623
imp 1624 89
+ 17 1357
s 1626
= 1364 1627
imp 1628 89
all 1629
imp 1630 89
+ 1627 1
= 1632 5
imp 1633 89
all 1634
imp 1635 89
imp 1636 1368
imp 1631 1637
+ 1519 127
s 1639
+ 1640 1
= 1641 17
imp 1642 89
all 1643
imp 1644 89
= 1641 5
imp 1646 89
all 1647
imp 1648 89
imp 123 1649
imp 1645 1650
all 1651
+ 1 519
s 1653
spec 140 1390 981
spec 1652 1654 1655
spec 1638 1375 1656
= 1390 1654
= 1345 1
imp 1659 1368
spec 125 1390 981
spec 1660 1654 1661
* 5 142
+ 1 1663
+ 51 1664
= 1 1616
= 1616 1
+ 1664 51
+ 5 785
+ 1669 51
= 1670 1
+ 51 1663
+ 1 1672
+ 5 290
+ 51 8
= 1674 1675
spec 34 1 981
spec 33 51 1677
spec 1676 1663 1678
+ 1663 51
+ 1 1680
+ 785 51
+ 5 1682
= 1683 8
+ 785 1
+ 1 785
= 1685 1686
spec 15 1663 981
spec 1687 51 1688
refl 1681
law 1690
subst 1684 1680 1672 1689 1691
+ 1669 1
+ 5 1685
= 1693 1694
spec 23 1 981
spec 22 1663 1696
spec 1695 51 1697
subst 1671 1681 1673 1692 1698
subst 1671 1673 1665 1679 1699
s 1664
= 1 1670
+ 1664 0
s 1703
+ 1669 0
s 1705
= 1706 208
add0 1664
law 1708
refl 1704
law 1710
subst 1707 1703 1664 1709 1711
addS 1664 0
law 1713
subst 1671 1704 1701 1712 1714
refl 1668
law 1716
subst 1702 1668 1701 1715 1717
= 1616 208
= 1615 8
* 1 485
= 488 1721
spec 66 142 981
spec 1722 5 1723
refl 1653
law 1725
subst 1720 519 1663 1724 1726
refl 1654
law 1728
subst 1719 1653 1664 1727 1729
subst 1667 1701 1668 1718 1730
subst 1667 1668 1665 1700 1731
subst 1666 1654 1665 1732 1729
= 1345 208
= 1344 1
+ 1663 1
spec 1687 1 1688
= 1344 13
refl 650
law 1739
subst 1738 519 1663 1724 1740
subst 1735 1736 1664 1737 1741
refl 1390
law 1743
subst 1734 650 1664 1742 1744
subst 1659 1701 1668 1718 1745
subst 1659 1668 1665 1700 1746
subst 1659 1665 1654 1733 1747
mp 1658 1662 1748
mp 1625 1657 1749
* 485 142
+ 142 1751
+ 1752 1
= 1753 1310
imp 1754 89
all 1755
imp 1756 89
= 1617 1752
imp 1758 89
all 1759
imp 1760 89
* 771 485
+ 485 1762
= 1632 1763
imp 1764 89
all 1765
imp 1766 89
+ 1763 1
= 1768 5
imp 1769 89
all 1770
imp 1771 89
imp 1772 1636
imp 1767 1773
+ 127 1519
s 1775
+ 1776 1
= 1777 17
imp 1778 89
all 1779
imp 1780 89
= 1777 5
imp 1782 89
all 1783
imp 1784 89
imp 123 1785
imp 1781 1786
all 1787
+ 127 640
spec 140 1654 981
spec 1788 1789 1790
spec 1774 1375 1791
= 1003 1751
imp 1793 89
all 1794
imp 1795 89
= 184 485
imp 1797 89
all 1798
imp 1799 89
+ 1357 1
= 1801 5
imp 1802 89
all 1803
imp 1804 89
+ 485 5
= 1632 1806
imp 1807 89
all 1808
imp 1809 89
imp 1805 1810
imp 1800 1811
= 263 771
imp 1813 89
all 1814
imp 1815 89
s 888
+ 1817 1
= 1818 1254
imp 1819 89
all 1820
imp 1821 89
imp 123 1822
imp 1816 1823
all 1824
spec 288 1 981
spec 287 127 1826
spec 1825 519 1827
spec 1812 640 1828
= 7 881
imp 1830 89
all 1831
imp 1832 89
= 184 1391
imp 1834 89
all 1835
imp 1836 89
+ 1391 1
= 1838 5
imp 1839 89
all 1840
imp 1841 89
imp 1842 201
imp 1837 1843
= 263 5
imp 1845 89
all 1846
imp 1847 89
imp 123 1848
imp 267 1849
all 1850
s 64
spec 140 208 981
spec 1851 1852 1853
spec 1844 127 1854
= 8 865
imp 1856 89
all 1857
imp 1858 89
spec 190 1 981
spec 189 64 1860
spec 300 1 981
spec 299 5 1862
mp 403 1863 981
mp 1859 1861 1864
mp 1833 1855 1865
mp 886 1866 981
mp 587 1829 1867
= 1261 485
imp 1869 89
all 1870
imp 1871 89
= 1274 771
imp 1873 89
all 1874
imp 1875 89
= 1801 1037
imp 1877 89
all 1878
imp 1879 89
imp 136 1880
imp 1876 1881
+ 987 1
= 1883 987
imp 1884 89
all 1885
imp 1886 89
* 987 17
+ 1888 1
= 1889 1071
imp 1890 89
all 1891
imp 1892 89
imp 123 1893
imp 1887 1894
all 1895
+ 1023 1
= 1897 127
imp 1898 89
all 1899
imp 1900 89
* 1023 17
+ 1902 1
= 1903 163
imp 1904 89
all 1905
imp 1906 89
imp 123 1907
imp 1901 1908
all 1909
all 1910
spec 172 142 981
spec 1911 142 1912
spec 1896 5 1913
spec 1882 127 1914
spec 107 142 981
mp 1872 1915 1916
= 25 183
imp 1918 89
all 1919
imp 1920 89
= 128 262
imp 1922 89
all 1923
imp 1924 89
imp 1848 136
imp 1925 1926
= 143 17
imp 1928 89
all 1929
imp 1930 89
imp 123 1304
imp 1931 1932
all 1933
spec 140 5 981
spec 1934 6 1935
spec 1927 127 1936
spec 117 5 981
mp 1921 1937 1938
= 184 881
imp 1940 89
all 1941
imp 1942 89
= 263 1391
imp 1944 89
all 1945
imp 1946 89
imp 1842 1848
imp 1947 1948
= 273 17
imp 1950 89
all 1951
imp 1952 89
= 273 5
imp 1954 89
all 1955
imp 1956 89
imp 123 1957
imp 1953 1958
all 1959
spec 140 6 981
spec 1960 1852 1961
spec 1949 127 1962
= 25 865
imp 1964 89
all 1965
imp 1966 89
= 263 6
imp 1968 89
all 1969
imp 1970 89
imp 136 1971
spec 190 5 981
spec 1972 64 1973
= 25 17
imp 1975 89
all 1976
imp 1977 89
= 128 127
imp 1979 89
all 1980
imp 1981 89
imp 136 136
imp 1982 1983
spec 1934 5 1935
spec 1984 64 1985
= 5 5
imp 656 136
spec 125 5 981
spec 1988 5 1989
refl 5
law 1991
mp 1987 1990 1992
mp 1978 1986 1993
= 358 865
imp 1995 89
all 1996
imp 1997 89
= 128 588
imp 1999 89
all 2000
imp 2001 89
= 589 5
imp 2003 89
all 2004
imp 2005 89
imp 2006 136
imp 2002 2007
spec 1934 59 1935
spec 2008 64 2009
= 128 163
imp 2011 89
all 2012
imp 2013 89
imp 294 2014
spec 300 5 981
spec 2015 1 2016
= 0 1
imp 2018 89
imp 2019 294
imp 112 2020
spec 225 0 981
spec 2021 1 2022
spec 112 1 981
mp 112 2023 2024
refl 0
law 2026
subst 206 0 1 981 2027
mp 206 981 2028
intro 2029
mp 2019 2025 2030
mp 294 2017 2031
mp 298 2010 2032
= 69 1
imp 2034 2006
spec 125 59 981
spec 2035 64 2036
* 1 17
= 70 2038
spec 66 5 981
spec 2039 1 2040
mp 65 2037 2041
mp 1998 2033 2042
mp 1967 1994 2043
mp 1967 1974 2044
mp 1943 1963 2045
mp 886 2046 981
mp 703 1939 2047
mp 1245 981 2048
intro 2049
= 5 127
spec 1988 127 1989
= 519 795
imp 559 812
all 2054
= 488 1004
= 1 142
imp 2056 2057
imp 2055 2058
imp 994 2059
imp 294 2060
imp 986 2061
* 771 1
* 5 485
= 2063 2064
= 1 485
imp 2065 2066
imp 814 2067
imp 1030 2068
imp 294 2069
imp 1022 2070
all 2071
imp 1063 862
all 2073
* 987 1
= 2075 865
imp 2076 398
imp 814 2077
imp 2074 2078
imp 294 2079
imp 378 2080
all 2081
all 2082
spec 874 142 981
spec 2083 127 2084
spec 2072 17 2085
spec 2062 5 2086
mp 699 2087 981
mp 403 2088 981
mp 878 2089 981
mp 880 2090 981
= 926 0
+ 488 1004
= 2093 0
imp 2094 2056
+ 2063 2064
= 2096 0
imp 2097 2065
all 2098
+ 2075 865
= 2100 0
imp 2101 2076
all 2102
all 2103
spec 924 142 981
spec 2104 127 2105
spec 2099 17 2106
spec 2095 5 2107
subst 1586 1 0 981 1606
mp 2092 2108 2109
mp 2053 2091 2110
mp 2051 2052 2111
mp 1245 981 2112
intro 2113
mp 207 2050 2114
intro 2115
dne 2116
mp 1245 1917 2117
mp 1796 1868 2118
mp 1761 1792 2119
= 1789 1375
= 1752 1
imp 2122 1772
spec 125 1789 981
spec 2123 1375 2124
+ 127 1004
= 1 1310
= 1310 1
+ 51 142
* 2129 127
+ 51 485
* 2131 142
= 2132 1
* 51 127
+ 2134 640
* 51 142
+ 2136 1751
= 2137 1
= 1752 143
spec 1722 127 1723
refl 1789
law 2141
subst 2139 640 1004 2140 2142
+ 1 1751
= 2137 2144
spec 56 127 981
refl 2135
law 2147
subst 2145 2134 127 2146 2148
subst 2138 1789 2126 2143 2149
* 2131 1
+ 55 488
= 2151 2152
+ 51 5
* 2154 1
+ 55 59
= 2155 2156
all 2157
spec 80 51 981
spec 2158 142 2159
spec 2153 127 2160
subst 2133 2135 2126 2150 2161
* 1 142
= 1310 2163
= 616 1
+ 142 51
+ 1 485
= 1261 2167
spec 15 142 981
spec 2168 51 2169
+ 485 51
= 1 2171
= 2171 1
+ 142 0
s 2174
+ 485 0
s 2176
= 2177 208
add0 142
law 2179
refl 2175
law 2181
subst 2178 2174 142 2180 2182
addS 142 0
law 2184
subst 2173 2175 272 2183 2185
refl 2166
law 2187
subst 2172 2166 272 2186 2188
subst 2165 2166 2129 2170 2189
refl 1375
law 2191
subst 2164 272 2129 2190 2192
subst 2128 2130 2126 2162 2193
subst 2127 1375 2126 2194 2192
subst 2122 2126 1375 2195 2143
mp 2121 2125 2196
mp 1757 2120 2197
mp 1621 1750 2198
mp 1350 1614 2199
mp 1314 1343 2200
mp 1296 1307 2201
mp 1249 1292 2202
mp 1245 2203 2117
intro 2204
intro 2205
intro 2206
intro 2207
intro 2208
intro 2209
gen 2210
gen 2211
gen 2212
gen 2213
gen 2214
mp 938 1241 2215
intro 2216
= 519 1
= 1 795
= 2 795
imp 2220 89
all 2221
imp 2222 89
= 906 0
imp 2224 89
all 2225
imp 2226 89
= 1125 5
imp 2228 89
all 2229
imp 2230 89
= 8 1004
imp 2232 89
all 2233
imp 2234 89
= 795 1
imp 2235 2236
imp 2231 2237
spec 229 865 981
spec 2238 0 2239
+ 1444 1
= 2241 0
imp 2242 89
all 2243
imp 2244 89
= 906 1444
imp 2246 89
all 2247
imp 2248 89
= 1411 5
imp 2250 89
all 2251
imp 2252 89
imp 2253 2231
imp 1419 2254
= 1133 17
imp 2256 89
all 2257
imp 2258 89
imp 123 1402
imp 2259 2260
all 2261
+ 0 865
spec 140 865 981
spec 2262 2263 2264
spec 2255 0 2265
= 865 2263
imp 2236 2231
spec 125 865 981
spec 2268 2263 2269
= 1 1444
spec 3 865 981
refl 2263
law 2273
subst 2271 2263 865 2272 2274
mp 2267 2270 2275
mp 2249 2266 2276
+ 926 1
= 2278 0
imp 2279 89
all 2280
imp 2281 89
= 2241 926
imp 2283 89
all 2284
imp 2285 89
= 1558 5
imp 2287 89
all 2288
imp 2289 89
imp 2290 2253
imp 1555 2291
= 1425 17
imp 2293 89
all 2294
imp 2295 89
imp 123 1429
imp 2296 2297
all 2298
spec 140 2263 981
spec 2299 919 2300
spec 2292 0 2301
= 906 795
imp 2303 89
all 2304
imp 2305 89
= 2 519
imp 2307 89
all 2308
imp 2309 89
imp 2231 1415
imp 1507 2311
= 1525 1512
imp 2313 89
all 2314
imp 2315 89
imp 123 2316
imp 1511 2317
all 2318
spec 1545 379 1546
spec 2319 865 2320
spec 2312 865 2321
spec 112 379 981
mp 2310 2322 2323
spec 107 865 981
mp 2306 2324 2325
mp 2286 2302 2326
= 926 1
imp 2328 2290
spec 125 919 981
spec 2329 0 2330
mp 920 2331 981
mp 2282 2327 2332
mp 2245 2277 2333
mp 2227 2240 2334
spec 112 865 981
mp 2223 2335 2336
refl 865
law 2338
subst 2219 865 0 2337 2339
= 650 0
imp 2341 89
all 2342
imp 2343 89
= 1003 5
imp 2345 89
all 2346
imp 2347 89
= 8 1002
imp 2349 89
all 2350
imp 2351 89
imp 2352 2218
imp 2348 2353
spec 229 379 981
spec 2354 0 2355
+ 519 0
+ 2357 1
= 2358 0
imp 2359 89
all 2360
imp 2361 89
= 650 2357
imp 2363 89
all 2364
imp 2365 89
+ 1002 0
= 1003 2367
imp 2368 89
all 2369
imp 2370 89
+ 2367 1
= 2372 5
imp 2373 89
all 2374
imp 2375 89
imp 2376 2348
imp 2371 2377
= 1801 17
imp 2379 89
all 2380
imp 2381 89
imp 123 1805
imp 2382 2383
all 2384
+ 379 0
spec 140 379 981
spec 2385 2386 2387
spec 2378 0 2388
= 379 2386
imp 2218 2348
spec 125 379 981
spec 2391 2386 2392
* 1 127
= 1 2357
= 2357 1
+ 2394 0
add0 2394
law 2398
+ 1 0
= 2357 2400
= 521 2163
spec 66 127 981
spec 2402 1 2403
refl 2386
law 2405
subst 2401 379 2394 2404 2406
subst 2396 2397 2394 2399 2407
subst 2395 2386 2394 2408 2406
subst 2218 2394 2386 2409 2404
mp 2390 2393 2410
mp 2366 2389 2411
= 2358 926
imp 2413 89
all 2414
imp 2415 89
= 2372 1175
imp 2417 89
all 2418
imp 2419 89
imp 2290 2376
imp 2420 2421
+ 1357 0
+ 2423 1
= 2424 17
imp 2425 89
all 2426
imp 2427 89
= 2424 5
imp 2429 89
all 2430
imp 2431 89
imp 123 2432
imp 2428 2433
all 2434
spec 140 2386 981
spec 2435 919 2436
spec 2422 0 2437
= 650 519
imp 2439 89
all 2440
imp 2441 89
= 1003 1002
imp 2443 89
all 2444
imp 2445 89
= 2372 1344
imp 2447 89
all 2448
imp 2449 89
imp 112 2450
imp 2446 2451
= 1801 1357
imp 2453 89
all 2454
imp 2455 89
+ 1358 1
= 2457 1512
imp 2458 89
all 2459
imp 2460 89
imp 123 2461
imp 2456 2462
all 2463
+ 1519 1
= 2465 127
imp 2466 89
all 2467
imp 2468 89
+ 1519 17
+ 2470 1
= 2471 150
imp 2472 89
all 2473
imp 2474 89
imp 123 2475
imp 2469 2476
all 2477
all 2478
spec 159 379 981
spec 2479 379 2480
spec 2464 0 2481
spec 2452 865 2482
spec 107 379 981
mp 2442 2483 2484
mp 2223 2485 2336
mp 2416 2438 2486
mp 2282 2487 2332
mp 2362 2412 2488
mp 2344 2356 2489
mp 2310 2490 2323
subst 2218 0 865 2340 2491
intro 2492
gen 2493
gen 2494
gen 2495
gen 2496
mp 925 2217 2497
intro 2498
= 1003 1344
imp 2500 89
all 2501
imp 2502 89
imp 1126 89
all 2504
imp 2505 89
= 1133 1357
imp 2507 89
all 2508
imp 2509 89
imp 1805 1402
imp 2510 2511
spec 1443 519 1445
spec 2512 650 2513
+ 1004 0
+ 2515 1
= 2516 1002
imp 2517 89
all 2518
imp 2519 89
= 1125 2515
imp 2521 89
all 2522
imp 2523 89
+ 1039 0
= 1133 2525
imp 2526 89
all 2527
imp 2528 89
+ 2525 1
= 2530 5
imp 2531 89
all 2532
imp 2533 89
imp 2534 1402
imp 2529 2535
+ 795 0
spec 1443 2537 1445
spec 2536 519 2538
= 795 2537
spec 1450 2537 1451
= 1 2515
add0 795
law 2543
refl 2537
law 2545
subst 2542 2537 795 2544 2546
mp 2540 2541 2547
mp 2524 2539 2548
+ 1004 5
+ 2550 1
= 2551 1002
imp 2552 89
all 2553
imp 2554 89
= 2516 2550
imp 2556 89
all 2557
imp 2558 89
+ 1039 17
= 2530 2560
imp 2561 89
all 2562
imp 2563 89
+ 2560 1
= 2565 5
imp 2566 89
all 2567
imp 2568 89
imp 2569 2534
imp 2564 2570
+ 1376 0
+ 2572 1
= 2573 17
imp 2574 89
all 2575
imp 2576 89
= 2573 5
imp 2578 89
all 2579
imp 2580 89
imp 123 2581
imp 2577 2582
all 2583
spec 140 2537 981
spec 2584 906 2585
spec 2571 519 2586
= 1133 1039
imp 2588 89
all 2589
imp 2590 89
+ 1039 5
= 2530 2592
imp 2593 89
all 2594
imp 2595 89
imp 112 2596
imp 2591 2597
= 1432 1376
imp 2599 89
all 2600
imp 2601 89
+ 1376 17
+ 2603 1
+ 1376 5
= 2604 2605
imp 2606 89
all 2607
imp 2608 89
imp 123 2609
imp 2602 2610
all 2611
* 771 987
+ 2613 1
= 2614 127
imp 2615 89
all 2616
imp 2617 89
+ 2613 17
+ 2619 1
= 2620 150
imp 2621 89
all 2622
imp 2623 89
imp 123 2624
imp 2618 2625
all 2626
all 2627
spec 159 795 981
spec 2628 795 2629
spec 2612 0 2630
spec 2598 1 2631
mp 1579 2632 1582
mp 112 2633 2024
mp 2559 2587 2634
= 2550 1
imp 2636 2569
spec 125 906 981
spec 2637 519 2638
mp 907 2639 981
mp 2555 2635 2640
mp 2520 2549 2641
mp 2506 2514 2642
= 1801 2423
imp 2644 89
all 2645
imp 2646 89
imp 2432 1805
imp 2647 2648
= 2465 17
imp 2650 89
all 2651
imp 2652 89
= 2465 5
imp 2654 89
all 2655
imp 2656 89
imp 123 2657
imp 2653 2658
all 2659
spec 140 519 981
spec 2660 2357 2661
spec 2649 650 2662
= 519 2357
= 1002 1
imp 2665 1805
spec 125 519 981
spec 2666 2357 2667
= 1 2367
= 2367 1
+ 1663 0
add0 1663
law 2672
= 2367 2400
refl 2357
law 2675
subst 2674 519 1663 1724 2676
subst 2670 2671 1663 2673 2677
subst 2669 2357 1663 2678 2676
subst 2665 1663 2357 2679 1724
mp 2664 2668 2680
mp 2371 2663 2681
+ 1344 1
= 2683 1344
imp 2684 89
all 2685
imp 2686 89
= 2424 1358
imp 2688 89
all 2689
imp 2690 89
= 2457 5
imp 2692 89
all 2693
imp 2694 89
imp 2695 2432
imp 2691 2696
+ 1519 0
+ 2698 1
= 2699 17
imp 2700 89
all 2701
imp 2702 89
= 2699 5
imp 2704 89
all 2705
imp 2706 89
imp 123 2707
imp 2703 2708
all 2709
spec 140 2357 981
spec 2710 650 2711
spec 2697 650 2712
= 2424 1512
imp 2714 89
all 2715
imp 2716 89
imp 112 2717
imp 2456 2718
= 2465 1519
imp 2720 89
all 2721
imp 2722 89
= 2471 1526
imp 2724 89
all 2725
imp 2726 89
imp 123 2727
imp 2723 2728
all 2729
* 1023 485
+ 2731 1
= 2732 127
imp 2733 89
all 2734
imp 2735 89
+ 2731 17
+ 2737 1
= 2738 150
imp 2739 89
all 2740
imp 2741 89
imp 123 2742
imp 2736 2743
all 2744
all 2745
spec 159 519 981
spec 2746 519 2747
spec 2730 0 2748
spec 2719 1 2749
spec 107 519 981
mp 2446 2750 2751
mp 112 2752 2024
mp 2450 2713 2753
= 650 650
imp 1735 2695
spec 125 650 981
spec 2756 650 2757
mp 2755 2758 1740
mp 2687 2754 2759
mp 2450 2682 2760
mp 2503 2643 2761
mp 1398 1409 2762
mp 1354 1394 2763
= 2550 1125
refl 906
law 2766
subst 2765 1 0 981 2767
subst 2636 2537 795 2544 2768
= 1 2550
subst 2770 906 519 981 2767
subst 2665 906 795 2769 2771
mp 2053 2091 2772
mp 2051 2052 2773
mp 1245 981 2774
intro 2775
mp 207 2050 2776
intro 2777
dne 2778
mp 1245 1917 2779
mp 1796 1868 2780
mp 1761 1792 2781
mp 1757 2782 2197
mp 1621 1750 2783
mp 1350 2764 2784
mp 1314 1343 2785
mp 1296 1307 2786
mp 1249 1292 2787
mp 1245 2788 2779
intro 2789
intro 2790
intro 2791
intro 2792
intro 2793
intro 2794
gen 2795
gen 2796
gen 2797
gen 2798
gen 2799
mp 918 2499 2800
intro 2801
= 795 650
spec 1450 650 1451
= 1 1344
subst 2805 650 795 981 1740
mp 2803 2804 2806
mp 1398 1409 2807
mp 1354 1394 2808
= 2367 1003
subst 1603 1 0 981 1605
subst 2810 0 1 2811 2676
subst 2670 650 795 981 2812
subst 2665 2357 795 2813 2680
mp 2053 2091 2814
mp 2051 2052 2815
mp 1245 981 2816
intro 2817
mp 207 2050 2818
intro 2819
dne 2820
mp 1245 1917 2821
mp 1796 1868 2822
mp 1761 1792 2823
mp 1757 2824 2197
mp 1621 1750 2825
mp 1350 2809 2826
mp 1314 1343 2827
mp 1296 1307 2828
mp 1249 1292 2829
mp 1245 2830 2821
intro 2831
intro 2832
intro 2833
intro 2834
intro 2835
intro 2836
gen 2837
gen 2838
gen 2839
gen 2840
gen 2841
mp 905 2802 2842
intro 2843
= 8 127
imp 2845 89
all 2846
imp 2847 89
spec 229 1 981
spec 228 17 2849
spec 308 1 981
spec 307 17 2851
imp 318 862
all 2853
= 59 640
imp 2855 89
all 2856
imp 2857 89
imp 2858 428
imp 428 2858
imp 2860 89
imp 2859 2861
imp 2862 89
imp 2854 2863
= 59 1002
imp 2865 89
all 2866
imp 2867 89
imp 2868 559
imp 559 2868
imp 2870 89
imp 2869 2871
imp 2872 89
imp 845 2873
all 2874
spec 857 17 981
spec 2875 5 2876
spec 2864 1 2877
imp 428 812
all 2879
imp 2880 2854
spec 860 5 981
spec 2881 1 2882
mp 814 2883 981
mp 845 2878 2884
mp 850 981 981
intro 2886
intro 2887
mp 853 2885 2888
intro 2889
dne 2890
= 2394 69
spec 847 127 981
= 1663 1
= 1 588
= 379 2394
spec 66 17 981
spec 2896 5 2897
refl 69
law 2899
subst 2895 69 865 2898 2900
subst 2218 865 69 2901 981
refl 379
law 2903
subst 2218 379 69 2902 2904
= 1 519
subst 2906 379 2394 2404 2904
subst 2894 379 69 2905 2907
mp 2892 2893 2908
intro 2909
mp 849 2891 2910
mp 424 2852 2911
= 0 17
imp 294 2019
spec 204 0 981
spec 2914 17 2915
mp 378 2916 981
refl 17
law 2918
subst 373 17 0 981 2919
mp 2913 2917 2920
intro 2921
mp 757 2912 2922
mp 2848 2850 2923
= 521 5
imp 2925 89
all 2926
imp 2927 89
imp 207 1304
imp 2928 2929
spec 308 17 981
spec 2930 1 2931
= 379 1663
imp 2933 89
all 2934
imp 2935 89
imp 2936 462
imp 462 2936
imp 2938 89
imp 2937 2939
imp 428 876
all 2941
imp 318 992
all 2943
imp 789 318
imp 318 789
imp 2946 89
imp 2945 2947
imp 2948 89
imp 2944 2949
spec 857 1 981
spec 856 127 2951
spec 2950 17 2952
imp 775 812
all 2954
imp 2955 2944
spec 860 127 981
spec 2956 17 2957
mp 864 2958 981
mp 2942 2953 2959
mp 2937 981 981
intro 2961
intro 2962
mp 2940 2960 2963
intro 2964
dne 2965
= 69 2394
spec 2934 5 981
= 588 1
subst 2906 379 865 981 2904
subst 2236 379 2394 2404 2970
subst 2236 865 2394 2971 2339
subst 2969 865 2394 2972 2898
mp 2967 2968 2973
intro 2974
mp 2936 2966 2975
mp 462 2932 2976
spec 2914 1 2915
mp 294 2978 981
mp 2018 2979 2811
intro 2980
mp 207 2977 2981
mp 136 2924 2982
intro 2983
intro 2984
intro 2985
intro 2986
intro 2987
gen 2988
gen 2989
gen 2990
gen 2991
mp 875 2844 2992
intro 2993
spec 879 1 981
mp 424 2995 981
mp 318 2996 981
intro 2997
intro 2998
gen 2999
intro 3000
gen 3001
gen 3002
mp 861 2994 3003
intro 3004
* 17 51
spec 53 17 981
= 59 163
imp 3008 89
all 3009
imp 3010 89
imp 424 822
imp 318 3012
all 3013
imp 3014 89
imp 818 3015
imp 3016 89
imp 3017 89
imp 97 3018
imp 3019 89
= 55 127
imp 3021 89
all 3022
imp 3023 89
imp 428 822
imp 424 3025
all 3026
imp 3027 89
imp 3024 3028
imp 3029 89
imp 3030 89
imp 818 3031
imp 3032 89
= 59 161
imp 3034 89
all 3035
imp 3036 89
* 142 51
= 59 3038
imp 3039 89
all 3040
imp 3041 89
imp 2858 3042
imp 3037 3043
imp 3033 3044
= 55 142
imp 3046 89
all 3047
imp 3048 89
imp 559 822
imp 428 3050
all 3051
imp 3052 89
imp 3049 3053
imp 3054 89
imp 3055 89
imp 3024 3056
imp 3057 89
= 59 3006
imp 3059 89
all 3060
imp 3061 89
imp 794 3062
imp 799 3063
imp 3058 3064
all 3065
imp 775 428
imp 559 3067
all 3068
imp 3069 89
imp 766 3070
imp 3071 89
imp 3072 89
imp 770 3073
imp 3074 89
imp 789 799
imp 794 3076
imp 3075 3077
all 3078
all 3079
spec 806 1 981
spec 805 5 3081
spec 3080 51 3082
spec 3066 17 3083
spec 3045 1 3084
spec 833 1 981
spec 832 5 3086
mp 845 3087 981
mp 3020 3085 3088
= 2038 70
spec 3009 17 981
= 1 163
spec 2896 1 2897
refl 70
law 3094
subst 3092 70 2038 3093 3095
mp 3090 3091 3096
intro 3097
mp 3011 3089 3098
mp 849 3099 981
subst 305 3006 17 3007 3100
intro 3101
mp 850 981 3102
= 70 142
imp 3104 89
all 3105
imp 3106 89
= 70 519
imp 3108 89
all 3109
imp 3110 89
imp 3107 3111
spec 841 1 981
spec 840 17 3113
spec 3112 5 3114
mp 424 3115 981
intro 3116
mp 851 3103 3117
intro 3118
intro 3119
gen 3120
gen 3121
gen 3122
mp 858 3005 3123
intro 3124
= 521 588
imp 3126 89
all 3127
imp 3128 89
* 127 64
= 3130 69
spec 3127 64 981
* 142 865
= 3133 1
* 379 5
* 519 17
= 3136 2038
refl 3135
law 3138
subst 3137 379 17 981 3139
= 1 3136
* 519 1
* 142 59
= 3142 3143
* 486 1
* 485 59
= 3145 3146
all 3147
spec 86 127 981
spec 3148 1 3149
spec 3144 5 3150
subst 3141 3135 3130 3151 3139
subst 3134 3135 69 3140 3152
mp 3131 3132 3153
intro 3154
mp 3129 981 3155
intro 3156
gen 3157
mp 453 981 3158
intro 3159
dne 3160
intro 3161
gen 3162
gen 3163
gen 3164
mp 842 3125 3165
intro 3166
spec 97 5 981
mp 818 981 3168
spec 97 1 981
mp 97 981 3170
spec 809 1 981
spec 808 51 3172
mp 811 3173 2997
intro 3174
intro 3175
gen 3176
mp 825 3171 3177
intro 3178
mp 828 3169 3179
intro 3180
intro 3181
gen 3182
gen 3183
mp 834 3167 3184
intro 3185
spec 92 5 981
subst 462 5 1 981 3187
intro 3188
gen 3189
gen 3190
mp 810 3186 3191
intro 3192
imp 397 89
* 127 771
= 59 3195
imp 3196 89
all 3197
imp 3198 89
* 127 485
= 59 3200
imp 3201 89
all 3202
imp 3203 89
* 142 987
= 59 3205
imp 3206 89
all 3207
imp 3208 89
* 142 771
= 59 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 318
imp 3209 3215
all 3216
imp 3217 89
imp 3204 3218
imp 3219 89
imp 3220 89
imp 3199 3221
imp 3222 89
imp 3223 89
all 3224
* 485 1023
= 59 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 429
all 3231
imp 3232 89
imp 318 3233
imp 3234 89
imp 3235 89
imp 3209 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
spec 741 1663 981
spec 3241 995 3242
= 70 1004
imp 3244 89
all 3245
imp 3246 89
= 379 3200
imp 3248 89
all 3249
imp 3250 89
= 379 3195
imp 3252 89
all 3253
imp 3254 89
mp 3220 981 981
intro 3256
intro 3257
mp 3222 981 3258
intro 3259
dne 3260
mp 3217 981 981
intro 3262
intro 3263
mp 3219 3261 3264
intro 3265
dne 3266
spec 3216 17 3267
= 785 785
spec 3253 485 981
refl 785
law 3271
mp 3269 3270 3272
intro 3273
mp 3255 3268 3274
= 790 790
spec 3249 142 981
refl 790
law 3278
mp 3276 3277 3279
intro 3280
mp 3251 3275 3281
= 379 1039
imp 3283 89
all 3284
imp 3285 89
= 70 1039
imp 3287 89
all 3288
imp 3289 89
imp 462 2928
imp 546 3291
= 488 17
imp 3293 89
all 3294
imp 3295 89
= 488 5
imp 3297 89
all 3298
imp 3299 89
imp 305 3300
imp 3296 3301
all 3302
spec 746 17 981
spec 3303 5 3304
spec 3292 1004 3305
= 379 3210
imp 3307 89
all 3308
imp 3309 89
= 379 3205
imp 3311 89
all 3312
imp 3313 89
* 485 987
= 59 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 424
imp 3230 3320
= 70 3210
imp 3322 89
all 3323
imp 3324 89
all 3321
imp 3326 89
imp 3325 3327
= 70 3205
imp 3329 89
all 3330
imp 3331 89
imp 3328 89
imp 3333 89
imp 3332 3334
mp 3333 981 981
intro 3336
intro 3337
mp 3335 981 3338
intro 3339
dne 3340
mp 3326 981 981
intro 3342
intro 3343
mp 3328 3341 3344
intro 3345
dne 3346
spec 3321 17 3347
mp 3314 3348 981
mp 3310 3349 981
mp 454 3306 3350
= 59 1376
imp 3352 89
all 3353
imp 3354 89
* 1002 1
= 3356 486
imp 3357 89
all 3358
imp 3359 89
imp 305 3360
* 771 17
* 3362 1
= 3363 1037
imp 3364 89
all 3365
imp 3366 89
imp 305 3367
all 3368
spec 755 127 981
spec 3369 1 3370
spec 3361 142 3371
imp 991 775
imp 1027 3373
= 488 771
imp 3375 89
all 3376
imp 3377 89
all 3374
imp 3379 89
imp 3378 3380
= 488 987
imp 3382 89
all 3383
imp 3384 89
imp 3381 89
imp 3386 89
imp 3385 3387
mp 3386 981 981
intro 3389
intro 3390
mp 3388 981 3391
intro 3392
dne 3393
mp 3379 981 981
intro 3395
intro 3396
mp 3381 3394 3397
intro 3398
dne 3399
spec 3374 1 3400
= 3142 3205
imp 3402 89
all 3403
imp 3404 89
imp 693 89
= 142 0
imp 3407 89
imp 3360 305
imp 3408 3409
= 485 0
imp 3411 89
imp 3367 305
imp 3412 3413
all 3414
spec 761 127 981
spec 3415 1 3416
spec 3410 771 3417
mp 3406 3418 981
subst 2906 379 5 981 2904
mp 3332 981 981
intro 3421
intro 3422
mp 3335 981 3423
intro 3424
dne 3425
subst 3230 5 379 3420 3426
mp 3405 3419 3427
mp 991 3401 3428
= 3142 3210
imp 3430 89
all 3431
imp 3432 89
spec 3410 485 3417
mp 3406 3434 981
mp 3325 981 981
intro 3436
intro 3437
mp 3328 3341 3438
intro 3439
dne 3440
subst 3319 5 379 3420 3441
mp 3433 3435 3442
mp 775 3429 3443
mp 559 3372 3444
subst 3355 379 5 981 3445
mp 3290 3351 3446
mp 3286 981 3447
intro 3448
gen 3449
mp 461 3282 3450
intro 3451
dne 3452
mp 3247 981 3453
intro 3454
gen 3455
mp 3225 3243 3456
intro 3457
dne 3458
mp 799 981 3459
intro 3460
= 2394 0
subst 398 5 0 981 1992
spec 49 17 981
subst 3462 0 5 3463 3464
subst 2219 865 0 3465 2339
spec 102 1 981
subst 305 0 865 3466 3467
mp 799 981 3468
intro 3469
mp 3194 3461 3470
intro 3471
dne 3472
intro 3473
intro 3474
intro 3475
gen 3476
gen 3477
gen 3478
gen 3479
gen 3480
mp 807 3193 3481
intro 3482
spec 452 1 981
= 142 208
imp 3485 89
all 3486
spec 213 127 981
mp 3406 3488 981
= 163 17
* 163 208
= 3491 235
* 161 208
* 127 208
= 3493 3494
= 161 127
imp 3495 3496
* 485 127
* 3498 208
= 3499 236
= 3498 5
imp 3500 3501
all 3502
spec 244 163 981
spec 3503 17 3504
spec 3497 1 3505
* 161 1
= 3507 379
* 161 485
= 3509 1
* 640 5
* 1751 17
= 3512 1
spec 1722 17 1723
subst 3513 161 790 3514 981
* 5 1004
= 1 3512
* 1004 5
* 1039 17
= 3519 1
* 127 1663
* 142 785
= 3522 1
* 995 142
* 790 1
* 17 521
= 3525 3526
* 163 1
* 127 59
= 3528 3529
all 3530
spec 86 5 981
spec 3531 127 3532
spec 3527 142 3533
* 163 142
= 3509 1721
spec 2402 5 2403
refl 3535
law 3538
subst 3536 163 995 3537 3539
= 1 3509
* 142 70
= 3507 3542
spec 3148 5 3149
spec 3543 142 3544
subst 3541 3535 3521 3545 3539
subst 3523 3535 3524 3540 3546
subst 3523 3524 3516 3534 3547
* 127 519
* 142 1002
= 3550 521
refl 3549
law 3552
subst 3551 519 1663 1724 3553
* 1039 1
* 142 488
= 3555 3556
spec 3148 142 3149
spec 3557 5 3558
subst 3520 3549 3521 3554 3559
subst 3520 3521 3516 3548 3560
= 3512 2038
refl 3511
law 3563
subst 3562 640 1004 2140 3564
subst 3513 3518 3516 3561 3565
subst 3517 3511 3516 3566 3564
subst 3510 3524 3516 3534 3540
subst 3510 3516 3511 3567 3568
subst 3510 3511 790 3515 3569
subst 3508 142 208 981 3570
mp 3492 3506 3571
mp 3490 981 3572
intro 3573
gen 3574
mp 3487 3489 3575
intro 3576
dne 3577
mp 302 3484 3578
intro 3579
mp 454 981 3580
intro 3581
gen 3582
mp 751 981 3583
intro 3584
dne 3585
intro 3586
intro 3587
gen 3588
gen 3589
gen 3590
mp 762 3483 3591
intro 3592
* 640 1
= 3594 161
imp 3595 89
all 3596
imp 3597 89
spec 3596 1 981
= 3511 1
* 127 70
* 142 163
= 3602 521
refl 3601
law 3604
subst 3603 70 5 981 3605
* 1 795
= 1 3602
= 3602 1
* 127 2038
* 142 995
= 3611 1
* 1 588
* 5 640
= 3614 59
spec 2402 17 2403
refl 3613
law 3617
subst 3615 588 795 3616 3618
* 2394 17
* 1663 1
* 5 521
= 3621 3622
spec 86 1 981
spec 85 127 3624
spec 3623 17 3625
* 379 17
* 519 127
= 3628 2394
refl 3627
law 3630
subst 3629 379 2394 2404 3631
= 1 3628
spec 3144 17 3150
subst 3633 3627 3610 3634 3631
subst 3612 3627 3620 3632 3635
subst 3612 3620 3613 3626 3636
subst 3612 3613 3607 3619 3637
subst 3603 70 2038 3093 3605
subst 3609 3610 3607 3638 3639
subst 3608 3601 3607 3640 3605
* 795 1
= 3518 1
* 17 2394
= 3521 1
* 2038 127
* 995 1
* 5 379
= 3647 3648
spec 85 17 3624
spec 3649 127 3650
* 70 127
= 3535 2163
refl 3652
law 3654
subst 3653 70 2038 3093 3655
= 1 3535
all 3144
spec 86 17 981
spec 3658 1 3659
spec 3530 127 3660
subst 3657 3652 3644 3661 3655
subst 3645 3652 3646 3656 3662
subst 3645 3646 3607 3651 3663
* 17 379
= 3549 379
refl 3665
law 3667
subst 3666 379 2394 2404 3668
* 1004 1
* 127 521
= 3670 3671
spec 3658 127 3659
spec 3672 1 3673
subst 3643 3665 3644 3669 3674
subst 3643 3644 3607 3664 3675
= 3511 64
refl 748
law 3678
subst 3677 588 795 3616 3679
subst 3600 3642 3607 3676 3680
subst 3600 3607 3601 3641 3681
subst 3600 3601 163 3606 3682
mp 749 3599 3683
intro 3684
mp 3598 981 3685
intro 3686
gen 3687
mp 304 981 3688
intro 3689
dne 3690
intro 3691
gen 3692
gen 3693
gen 3694
mp 756 3593 3695
intro 3696
= 521 17
imp 3698 89
all 3699
imp 3700 89
= 488 127
imp 3702 89
all 3703
imp 3704 89
= 3143 17
spec 3703 59 981
* 485 69
= 3708 1
* 1002 5
= 3710 1
= 3710 64
refl 3142
law 3713
subst 3712 519 127 981 3714
subst 3711 379 17 981 3715
= 1 3710
* 485 70
= 3356 3718
* 1037 1
* 771 59
= 3720 3721
all 3722
spec 86 142 981
spec 3723 5 3724
spec 3719 1 3725
subst 3717 3142 3143 3726 3714
subst 3709 3142 17 3716 3727
mp 3706 3707 3728
intro 3729
mp 3705 981 3730
intro 3731
gen 3732
mp 453 981 3733
intro 3734
dne 3735
mp 3701 981 3736
intro 3737
gen 3738
mp 453 981 3739
intro 3740
dne 3741
intro 3742
intro 3743
gen 3744
gen 3745
gen 3746
mp 747 3697 3747
intro 3748
imp 559 429
all 3750
imp 3751 89
imp 318 3752
imp 3753 89
imp 3754 89
imp 428 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 1982 3760
imp 1245 736
all 3762
spec 739 5 981
spec 3763 5 3764
spec 3761 1 3765
spec 107 5 981
mp 1978 3766 3767
gen 3768
gen 3769
mp 742 3749 3770
intro 3771
= 25 262
imp 3773 89
all 3774
imp 3775 89
imp 3776 736
all 3777
all 3778
imp 739 3779
all 3780
= 25 0
imp 3782 89
all 3783
imp 3784 89
imp 3785 736
all 3786
all 3787
ind 739
imp 424 319
all 3790
imp 3791 89
imp 92 3792
imp 3793 89
imp 3794 89
imp 318 3795
imp 3796 89
spec 734 1 981
= 70 17
imp 3799 89
all 3800
imp 3801 89
imp 424 424
imp 318 3803
all 3804
imp 3805 89
imp 3802 3806
imp 3807 89
imp 3808 89
imp 305 3809
imp 3810 89
spec 313 5 981
mp 3785 3812 981
subst 398 5 0 3813 1992
spec 327 1 981
subst 3811 0 5 3814 3815
mp 3797 3798 3816
intro 3817
intro 3818
gen 3819
gen 3820
mp 3788 3789 3821
imp 372 1603
= 380 17
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 357 3828
imp 3829 89
imp 378 3830
imp 3831 89
imp 3823 3832
imp 3833 89
imp 3834 89
all 3835
spec 419 1 981
spec 418 5 3837
imp 723 89
all 3839
imp 3840 89
imp 576 89
all 3842
= 8 142
imp 3844 89
all 3845
imp 3846 89
= 25 485
imp 3848 89
all 3849
imp 3850 89
imp 3851 736
= 25 771
imp 3853 89
all 3854
imp 3855 89
imp 3856 736
all 3857
spec 3858 1 981
spec 3852 17 3859
= 7 272
imp 3861 89
all 3862
imp 3863 89
spec 247 1 981
spec 246 127 3865
= 128 272
imp 3867 89
all 3868
imp 3869 89
imp 1304 201
imp 703 3871
spec 1851 17 1853
spec 3872 262 3873
mp 3831 981 981
intro 3875
intro 3876
mp 3833 981 3877
intro 3878
dne 3879
imp 2913 89
spec 2021 17 2022
spec 112 17 981
mp 1537 3882 3883
subst 206 0 17 981 2027
mp 372 981 3885
intro 3886
mp 3881 3884 3887
mp 378 3880 3888
mp 357 981 981
intro 3890
intro 3891
mp 3829 3889 3892
intro 3893
dne 3894
mp 357 3874 3895
mp 3870 3896 981
mp 3864 3866 3897
mp 3847 3860 3898
imp 775 560
all 3900
imp 3901 89
imp 428 3902
imp 3903 89
imp 3904 89
imp 559 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
spec 3908 1 981
= 17 127
imp 3407 3912
+ 488 127
= 3914 142
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 639 3919
imp 3920 89
imp 986 3921
imp 3922 89
imp 3913 3923
imp 3924 89
imp 775 318
imp 428 3926
all 3927
imp 3928 89
imp 559 3929
imp 3930 89
imp 3931 89
imp 424 3932
imp 3933 89
imp 3934 3907
imp 3925 3935
= 5 142
imp 3411 3937
= 184 771
imp 3939 89
all 3940
imp 3941 89
+ 2063 17
= 3943 485
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 1022 3950
imp 3951 89
imp 3938 3952
imp 3953 89
imp 991 318
imp 424 3955
all 3956
imp 3957 89
imp 775 3958
imp 3959 89
imp 3960 89
imp 318 3961
imp 3962 89
imp 991 3926
all 3964
imp 3965 89
imp 559 3966
imp 3967 89
imp 3968 89
imp 775 3969
imp 3970 89
imp 3963 3971
imp 3954 3972
all 3973
= 771 0
imp 3975 694
= 184 987
imp 3977 89
all 3978
imp 3979 89
+ 2075 17
= 3981 127
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 1058 3988
imp 3989 89
imp 3976 3990
imp 3991 89
imp 1027 318
imp 424 3993
all 3994
imp 3995 89
imp 991 3996
imp 3997 89
imp 3998 89
imp 318 3999
imp 4000 89
imp 1027 438
all 4002
imp 4003 89
imp 424 4004
imp 4005 89
imp 4006 89
imp 991 4007
imp 4008 89
imp 4001 4009
imp 3992 4010
all 4011
all 4012
spec 728 127 981
spec 4013 17 4014
spec 3974 5 4015
spec 3936 1 4016
mp 715 4017 981
mp 576 4018 981
mp 723 3911 4019
intro 4020
mp 3910 981 4021
intro 4022
gen 4023
mp 3843 3899 4024
intro 4025
dne 4026
mp 3841 981 4027
intro 4028
gen 4029
mp 3836 3838 4030
intro 4031
dne 4032
mp 736 981 4033
intro 4034
subst 3811 0 5 3463 3815
mp 3797 3798 4036
intro 4037
mp 736 981 4038
intro 4039
mp 3194 4035 4040
intro 4041
dne 4042
intro 4043
gen 4044
gen 4045
intro 4046
gen 4047
mp 3781 3822 4048
mp 740 3772 4049
intro 4050
imp 559 3926
all 4052
imp 4053 89
imp 559 4054
imp 4055 89
imp 4056 89
imp 428 4057
imp 4058 89
imp 4059 3907
imp 775 429
all 4061
imp 4062 89
imp 318 4063
imp 4064 89
imp 4065 89
imp 559 4066
imp 4067 89
imp 424 3926
all 4069
imp 4070 89
imp 559 4071
imp 4072 89
imp 4073 89
imp 318 4074
imp 4075 89
imp 4068 4076
all 4077
spec 449 17 981
spec 4078 127 4079
spec 4060 1 4080
+ 142 488
= 497 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
+ 142 1037
+ 485 2063
= 4090 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 3934 4059
imp 4098 4099
+ 485 1071
+ 127 2075
= 4101 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 559 3955
all 4110
imp 4111 89
imp 775 4112
imp 4113 89
imp 4114 89
imp 428 4115
imp 4116 89
imp 4117 3963
imp 4109 4118
all 4119
+ 142 1095
* 1023 1
+ 127 4122
= 4121 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 428 3993
all 4131
imp 4132 89
imp 991 4133
imp 4134 89
imp 4135 89
imp 424 4136
imp 4137 89
imp 4138 4001
imp 4130 4139
all 4140
all 4141
spec 581 127 981
spec 4142 5 4143
spec 4120 17 4144
spec 4100 1 4145
imp 3407 373
+ 488 5
= 4148 142
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 649 4153
imp 4154 89
imp 986 4155
imp 4156 89
imp 4147 4157
imp 4158 89
+ 17 1037
= 4160 4091
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4159 4167
imp 397 2057
= 404 485
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 252 4174
imp 4175 89
imp 403 4176
imp 4177 89
imp 4169 4178
imp 4179 89
+ 771 379
= 473 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4180 4188
all 4189
spec 691 17 981
spec 4190 127 4191
spec 4168 5 4192
mp 715 4193 981
mp 4089 4146 4194
mp 576 4195 981
mp 568 4081 4196
intro 4197
intro 4198
gen 4199
gen 4200
gen 4201
gen 4202
mp 729 4051 4203
intro 4204
imp 372 206
+ 163 1
= 4207 142
imp 4208 89
imp 587 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 378 4214
imp 4215 89
imp 4206 4216
imp 4217 89
imp 4218 89
all 4219
= 358 485
imp 4221 89
imp 357 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 403 4227
imp 4228 89
imp 606 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
spec 614 17 981
spec 4234 5 4235
+ 485 521
= 520 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
spec 4242 1 981
+ 5 70
* 17 0
+ 127 4247
= 4246 4248
spec 683 0 981
= 473 1
+ 163 17
= 4252 1
* 127 0
+ 142 4254
= 1 4255
= 4255 1
+ 127 0
add0 127
law 4259
= 4255 143
mul0 17
law 4262
refl 4248
law 4264
subst 4261 4247 0 4263 4265
subst 4257 4258 127 4260 4266
subst 4256 4248 127 4267 4265
imp 372 2051
= 184 127
imp 4270 89
all 4271
imp 4272 89
+ 379 17
= 4274 142
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4273 4279
imp 4280 89
imp 378 4281
imp 4282 89
imp 4269 4283
imp 4284 89
imp 693 397
= 162 485
imp 4287 89
imp 649 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 699 4293
imp 4294 89
imp 4286 4295
imp 4296 89
imp 693 2057
+ 521 5
= 4299 485
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 587 4304
imp 4305 89
imp 699 4306
imp 4307 89
imp 4298 4308
imp 4309 89
imp 4310 4208
imp 4297 4311
imp 3407 397
= 7 771
imp 4314 89
all 4315
imp 4316 89
= 1003 771
imp 4318 89
imp 4317 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 986 4324
imp 4325 89
imp 4313 4326
imp 4327 89
imp 3407 2066
= 4148 771
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 649 4334
imp 4335 89
imp 986 4336
imp 4337 89
imp 4329 4338
imp 4339 89
imp 4340 651
imp 4328 4341
all 4342
= 589 987
imp 4344 89
imp 587 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 378 4350
imp 4351 89
imp 583 4352
imp 4353 89
= 1 771
imp 372 4355
= 380 987
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 357 4361
imp 4362 89
imp 378 4363
imp 4364 89
imp 4356 4365
imp 4366 89
= 358 771
imp 4367 4368
imp 4354 4369
all 4370
all 4371
spec 679 127 981
spec 4372 17 4373
spec 4343 1 4374
spec 4312 5 4375
mp 4218 4376 981
mp 4285 4377 981
subst 4253 127 4248 4268 4378
+ 2038 5
= 1 4252
= 4252 42
refl 404
law 4383
subst 4382 70 2038 3093 4384
subst 4381 404 4380 4385 4384
+ 5 2038
= 25 42
spec 15 5 981
spec 4388 2038 4389
= 473 25
refl 4246
law 4392
subst 4391 70 2038 3093 4393
subst 4251 4387 4380 4390 4394
subst 4251 4380 404 4386 4395
subst 4251 404 4248 4379 4396
mp 4249 4250 4397
intro 4398
mp 685 4245 4399
intro 4400
mp 4244 981 4401
intro 4402
gen 4403
mp 4220 4236 4404
intro 4405
dne 4406
intro 4407
gen 4408
gen 4409
gen 4410
mp 692 4205 4411
intro 4412
imp 693 372
+ 640 1
= 4415 485
imp 4416 89
imp 649 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 699 4422
imp 4423 89
imp 4414 4424
imp 4425 89
imp 4310 593
imp 4426 4427
imp 699 4428
imp 4340 654
imp 4328 4430
imp 986 4431
all 4432
imp 4368 89
imp 357 4434
imp 4435 89
imp 4367 4436
imp 4354 4437
imp 378 4438
all 4439
all 4440
spec 673 127 981
spec 4441 17 4442
spec 4433 5 4443
spec 4429 1 4444
mp 378 4445 3888
mp 600 4446 981
mp 391 4447 981
mp 359 981 981
intro 4449
intro 4450
mp 361 4448 4451
intro 4452
dne 4453
mp 359 981 4454
intro 4455
+ 588 5
= 4457 1
mp 374 981 981
intro 4459
intro 4460
mp 390 981 4461
intro 4462
dne 4463
mp 372 4464 981
spec 3 1 981
= 4457 13
* 0 5
spec 49 5 981
= 588 2038
subst 4470 17 0 981 2900
subst 2969 4468 0 4469 4471
refl 358
law 4473
subst 4467 69 0 4472 4474
subst 4458 2 1 4466 4475
subst 4458 1 127 4465 4476
mp 359 981 4477
intro 4478
mp 757 4456 4479
intro 4480
dne 4481
intro 4482
intro 4483
gen 4484
gen 4485
gen 4486
gen 4487
mp 680 4413 4488
intro 4489
mp 597 981 981
intro 4491
intro 4492
mp 599 981 4493
intro 4494
dne 4495
mp 378 4496 981
= 4457 142
imp 4498 89
imp 703 4499
imp 4500 89
= 704 485
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 703 4506
imp 4507 89
imp 639 4503
imp 4509 89
+ 1751 1
= 4511 771
imp 4512 89
imp 4317 4513
imp 4514 89
= 127 1
imp 694 89
imp 4516 4517
+ 640 5
= 4519 485
imp 4520 89
imp 1800 4521
imp 4522 89
+ 1751 17
= 4524 771
imp 4525 89
imp 1816 4526
imp 4527 89
= 955 771
imp 4529 89
imp 4317 4530
imp 4531 89
= 142 5
imp 4533 657
imp 4534 89
imp 4532 4535
imp 4528 4536
= 273 987
imp 4538 89
all 4539
imp 4540 89
+ 1762 127
= 4542 987
imp 4543 89
imp 4541 4544
imp 4545 89
= 7 987
imp 4547 89
all 4548
imp 4549 89
= 1038 987
imp 4551 89
imp 4550 4552
imp 4553 89
= 485 5
imp 4516 89
imp 4555 4556
imp 4557 89
imp 4554 4558
imp 4546 4559
all 4560
= 263 1023
imp 4562 89
all 4563
imp 4564 89
* 987 771
+ 4566 17
= 4567 1023
imp 4568 89
imp 4565 4569
imp 4570 89
= 7 1023
imp 4572 89
all 4573
imp 4574 89
= 1072 1023
imp 4576 89
imp 4575 4577
imp 4578 89
= 771 5
imp 4580 657
imp 4581 89
imp 4579 4582
imp 4571 4583
all 4584
all 4585
= 263 1059
imp 4587 89
all 4588
imp 4589 89
* 1023 127
+ 4591 17
= 4592 1059
imp 4593 89
imp 4590 4594
imp 4595 89
= 7 1059
imp 4597 89
all 4598
imp 4599 89
= 1096 1059
imp 4601 89
imp 4600 4602
imp 4603 89
imp 4604 659
imp 4596 4605
all 4606
all 4607
all 4608
= 641 1088
imp 4610 89
imp 639 4611
imp 4612 89
= 650 1088
imp 4614 89
imp 649 4615
imp 4616 89
imp 4617 659
imp 4613 4618
all 4619
all 4620
all 4621
all 4622
spec 666 485 981
spec 4623 142 4624
spec 4609 127 4625
spec 4586 5 4626
spec 4561 1 4627
spec 4537 17 4628
mp 4523 4629 981
mp 4510 4630 981
mp 694 981 981
intro 4632
intro 4633
mp 4518 4631 4634
intro 4635
dne 4636
subst 4515 5 17 4637 981
intro 4638
mp 639 981 981
mp 4502 4640 981
intro 4641
mp 4510 4639 4642
mp 645 981 4643
intro 4644
gen 4645
mp 4504 981 4646
intro 4647
dne 4648
intro 4649
mp 4505 981 981
intro 4651
intro 4652
mp 4507 981 4653
intro 4654
dne 4655
mp 4505 4650 4656
intro 4657
mp 703 981 981
intro 4659
intro 4660
mp 4507 981 4661
intro 4662
dne 4663
mp 703 4658 4664
intro 4665
imp 693 3937
imp 699 4508
imp 4668 89
imp 4667 4669
mp 4668 981 981
intro 4671
intro 4672
mp 4670 981 4673
intro 4674
dne 4675
mp 699 4676 981
mp 4508 4666 4677
intro 4678
mp 590 981 981
intro 4680
intro 4681
mp 592 981 4682
intro 4683
dne 4684
mp 590 4679 4685
intro 4686
mp 587 981 981
intro 4688
intro 4689
mp 592 981 4690
intro 4691
dne 4692
mp 587 4687 4693
intro 4694
mp 593 4695 981
mp 4501 981 4696
intro 4697
gen 4698
mp 595 4497 4699
intro 4700
dne 4701
intro 4702
intro 4703
intro 4704
gen 4705
gen 4706
gen 4707
gen 4708
mp 674 4490 4709
intro 4710
= 485 208
imp 4712 89
all 4713
spec 329 142 981
= 290 262
imp 4716 89
all 4717
imp 4718 89
= 290 272
imp 4720 89
all 4721
imp 4722 89
imp 1957 294
imp 4723 4724
imp 123 294
imp 403 4726
all 4727
spec 140 51 981
spec 4728 183 4729
spec 4725 142 4730
imp 112 334
spec 190 0 981
spec 4732 17 4733
mp 1537 4734 3883
mp 4719 4731 4735
intro 4640
intro 4737
mp 644 981 4738
intro 4739
dne 4740
mp 639 4736 4741
mp 986 4715 4742
= 142 17
imp 655 89
imp 4744 4745
imp 4746 89
* 208 142
+ 4748 127
= 4749 771
imp 4750 89
imp 1300 4751
imp 4752 89
* 208 17
+ 4754 5
= 4755 771
imp 4756 89
imp 188 4757
imp 4758 89
= 1261 127
imp 4760 89
all 4761
imp 4762 89
= 1274 5
imp 4764 89
all 4765
imp 4766 89
= 8 771
imp 4768 89
all 4769
imp 4770 89
= 485 1
imp 4771 4772
imp 4767 4773
spec 229 142 981
spec 4774 17 4775
= 263 183
imp 4777 89
all 4778
imp 4779 89
* 6 127
+ 4781 17
= 4782 987
+ 58 142
= 4784 987
imp 4785 3847
imp 4783 4786
imp 4780 4787
= 273 262
imp 4789 89
all 4790
imp 4791 89
* 183 5
+ 4793 127
= 4794 1023
* 183 1
+ 4796 485
= 4797 1023
imp 4798 219
imp 4795 4799
imp 4792 4800
all 4801
= 1334 272
imp 4803 89
all 4804
imp 4805 89
* 262 5
+ 4807 142
= 4808 1059
+ 340 17
= 4810 1059
imp 4811 219
imp 4809 4812
imp 4806 4813
all 4814
all 4815
= 622 1088
= 625 1088
imp 4818 219
imp 4817 4819
imp 620 4820
all 4821
all 4822
all 4823
v n11
= 622 4825
= 625 4825
imp 4827 219
imp 4826 4828
imp 620 4829
all 4830
all 4831
all 4832
all 4833
spec 634 771 981
spec 4834 1 4835
spec 4824 5 4836
spec 4816 127 4837
spec 4802 17 4838
spec 4788 142 4839
mp 188 4840 981
mp 4756 4841 981
mp 4750 4842 981
mp 4763 4776 4843
= 1334 183
imp 4845 89
all 4846
imp 4847 89
* 6 485
+ 4849 142
= 4850 987
+ 58 17
= 4852 987
imp 4853 4771
imp 4851 4854
imp 4848 4855
+ 1317 1
= 4857 262
imp 4858 89
all 4859
imp 4860 89
+ 4793 485
= 4862 1023
+ 4796 127
= 4864 1023
imp 4865 219
imp 4863 4866
imp 4861 4867
all 4868
s 987
+ 4870 1
= 4871 272
imp 4872 89
all 4873
imp 4874 89
+ 4807 771
= 4876 1059
imp 4877 4812
imp 4875 4878
all 4879
all 4880
spec 4824 127 4836
spec 4881 5 4882
spec 4869 142 4883
spec 4856 17 4884
mp 1300 4885 981
mp 4750 4886 981
mp 4756 4887 981
mp 1249 4844 4888
mp 4744 981 4889
+ 4748 5
= 4749 4891
+ 1 142
= 4893 42
imp 4894 4744
= 2167 13
imp 4896 4555
all 4897
spec 46 127 981
spec 4898 5 4899
spec 4895 4748 4900
= 4850 1
= 987 1
= 4782 4852
refl 142
law 4905
subst 2066 142 17 4889 4906
refl 4755
law 4908
subst 4904 17 142 4907 4909
= 1 4782
subst 4911 4755 771 981 4909
subst 4903 4755 4891 4910 4912
subst 4902 771 4891 4913 981
mp 4892 4901 4914
mp 655 4890 4915
intro 4916
intro 4917
mp 4756 981 981
intro 4919
intro 4920
mp 4758 981 4921
intro 4922
dne 4923
mp 4756 4918 4924
intro 4925
mp 188 981 981
intro 4927
intro 4928
mp 4758 981 4929
intro 4930
dne 4931
mp 188 4926 4932
intro 4933
+ 2394 17
= 4935 987
imp 4936 89
imp 1848 4937
imp 4938 89
subst 4939 485 208 981 981
mp 4759 4934 4940
intro 4941
mp 4750 981 981
intro 4943
intro 4944
mp 4752 981 4945
intro 4946
dne 4947
mp 4750 4942 4948
intro 4949
mp 1300 981 981
intro 4951
intro 4952
mp 4752 981 4953
intro 4954
dne 4955
mp 1300 4950 4956
intro 4957
= 1334 5
imp 4959 89
all 4960
imp 4961 89
+ 1721 142
= 4963 987
imp 4964 89
imp 4962 4965
imp 4966 89
subst 4967 485 208 981 981
mp 4753 4958 4968
mp 4747 981 4969
intro 4970
gen 4971
mp 4714 4743 4972
intro 4973
dne 4974
intro 4975
intro 4976
gen 4977
gen 4978
gen 4979
gen 4980
gen 4981
gen 4982
mp 667 4711 4983
intro 4984
* 616 17
+ 4986 142
s 4987
+ 4988 1
= 4989 4987
imp 4990 89
all 4991
imp 4992 89
spec 196 622 981
* 616 5
+ 4995 127
+ 4996 1
= 4997 4987
imp 4998 89
all 4999
imp 5000 89
= 4989 4996
imp 5002 89
all 5003
imp 5004 89
* 1317 127
+ 5006 485
s 5007
+ 5008 1
* 1317 17
+ 5010 142
= 5009 5011
imp 5012 89
all 5013
imp 5014 89
+ 5011 1
= 5016 5
imp 5017 89
all 5018
imp 5019 89
= 5009 5
imp 5021 89
all 5022
imp 5023 89
imp 5020 5024
imp 5015 5025
* 4870 142
+ 5027 771
s 5028
+ 5029 1
= 5030 17
imp 5031 89
all 5032
imp 5033 89
= 5030 5
imp 5035 89
all 5036
imp 5037 89
imp 123 5038
imp 5034 5039
all 5040
s 622
spec 140 5042 981
spec 5041 625 5043
spec 5026 622 5044
+ 4986 616
+ 5046 1
= 5047 4996
imp 5048 89
all 5049
imp 5050 89
= 4989 5046
imp 5052 89
all 5053
imp 5054 89
+ 5006 1317
= 5009 5056
imp 5057 89
all 5058
imp 5059 89
+ 5056 1
= 5061 5
imp 5062 89
all 5063
imp 5064 89
imp 5065 5024
imp 5060 5066
+ 621 272
spec 5041 5068 5043
spec 5067 625 5069
+ 4986 272
+ 5071 1
= 5072 5046
imp 5073 89
all 5074
imp 5075 89
= 4989 5071
imp 5077 89
all 5078
imp 5079 89
+ 5006 616
= 5009 5081
imp 5082 89
all 5083
imp 5084 89
+ 5081 1
= 5086 5
imp 5087 89
all 5088
imp 5089 89
imp 5090 5024
imp 5085 5091
+ 621 262
spec 5041 5093 5043
spec 5092 5068 5094
= 5042 5093
= 4988 1
imp 5097 5024
spec 125 5042 981
spec 5098 5093 5099
= 1 5071
addS 621 127
law 5102
refl 5093
law 5104
subst 5101 5093 5042 5103 5105
mp 5096 5100 5106
mp 5080 5095 5107
+ 4986 1
= 5109 4986
imp 5110 89
all 5111
imp 5112 89
+ 5006 1
= 5114 5006
imp 5115 89
all 5116
imp 5117 89
+ 5006 5
= 5086 5119
imp 5120 89
all 5121
imp 5122 89
imp 4962 5123
imp 5118 5124
+ 5027 1
= 5126 5027
imp 5127 89
all 5128
imp 5129 89
+ 5027 17
+ 5131 1
+ 5027 5
= 5132 5133
imp 5134 89
all 5135
imp 5136 89
imp 123 5137
imp 5130 5138
all 5139
s 1023
* 5141 485
+ 5142 1
= 5143 127
imp 5144 89
all 5145
imp 5146 89
+ 5142 17
+ 5148 1
= 5149 150
imp 5150 89
all 5151
imp 5152 89
imp 123 5153
imp 5147 5154
all 5155
all 5156
spec 159 621 981
spec 5157 621 5158
spec 5140 262 5159
spec 5125 272 5160
spec 107 621 981
mp 5113 5161 5162
mp 620 5163 981
mp 5076 5108 5164
mp 5055 5070 5165
+ 4995 1
= 5167 4996
imp 5168 89
all 5169
imp 5170 89
= 5047 4995
imp 5172 89
all 5173
imp 5174 89
= 5061 5010
imp 5176 89
all 5177
imp 5178 89
+ 5010 1
= 5180 5
imp 5181 89
all 5182
imp 5183 89
imp 5184 5065
imp 5179 5185
+ 5027 4870
+ 5187 1
= 5188 17
imp 5189 89
all 5190
imp 5191 89
= 5188 5
imp 5193 89
all 5194
imp 5195 89
imp 123 5196
imp 5192 5197
all 5198
spec 140 5068 981
spec 5199 624 5200
spec 5186 625 5201
* 616 183
+ 5203 1
= 5204 4995
imp 5205 89
all 5206
imp 5207 89
= 5047 5203
imp 5209 89
all 5210
imp 5211 89
* 1317 262
= 5061 5213
imp 5214 89
all 5215
imp 5216 89
+ 5213 1
= 5218 5
imp 5219 89
all 5220
imp 5221 89
imp 5222 5065
imp 5217 5223
* 272 6
spec 5199 5225 5200
spec 5224 624 5226
= 5068 5225
= 5046 1
imp 5229 5065
spec 125 5068 981
spec 5230 5225 5231
= 1 5203
mulS 272 5
law 5234
refl 5225
law 5236
subst 5233 5225 5068 5235 5237
mp 5228 5232 5238
mp 5212 5227 5239
= 1334 616
imp 5241 89
all 5242
imp 5243 89
= 4857 1317
imp 5245 89
all 5246
imp 5247 89
= 5218 1318
imp 5249 89
all 5250
imp 5251 89
imp 1848 5252
imp 5248 5253
= 4871 4870
imp 5255 89
all 5256
imp 5257 89
* 4870 17
+ 5259 1
* 4870 5
= 5260 5261
imp 5262 89
all 5263
imp 5264 89
imp 123 5265
imp 5258 5266
all 5267
+ 5141 1
= 5269 127
imp 5270 89
all 5271
imp 5272 89
* 5141 17
+ 5274 1
= 5275 163
imp 5276 89
all 5277
imp 5278 89
imp 123 5279
imp 5273 5280
all 5281
all 5282
spec 172 272 981
spec 5283 272 5284
spec 5268 6 5285
spec 5254 1 5286
spec 107 272 981
mp 5244 5287 5288
mp 201 5289 981
mp 5208 5240 5290
mp 5175 5202 5291
= 625 625
spec 5169 17 981
refl 625
law 5295
mp 5293 5294 5296
intro 5297
mp 5171 5292 5298
mp 5051 5166 5299
mp 5005 5045 5300
= 625 622
= 4996 1
imp 5303 5020
spec 125 625 981
spec 5304 622 5305
= 1 4987
refl 622
law 5308
subst 5307 622 485 981 5309
subst 5303 485 622 5310 981
mp 5302 5306 5311
mp 5001 5301 5312
mp 4993 4994 5313
intro 5314
imp 219 89
spec 254 1 981
spec 253 5 5317
mp 5316 5318 981
mp 201 5315 5319
intro 5320
dne 5321
intro 5322
intro 5323
intro 5324
gen 5325
gen 5326
gen 5327
gen 5328
gen 5329
gen 5330
mp 635 4985 5331
intro 5332
= 358 142
imp 5334 89
imp 357 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 294 5343
spec 370 5 981
spec 5344 1 5345
mp 294 5346 2031
imp 4220 89
imp 693 206
imp 654 89
all 5350
imp 5351 89
imp 699 5352
imp 5353 89
imp 5349 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
spec 5357 5 981
imp 593 4426
imp 654 4328
all 5362
imp 4436 4354
all 5364
all 5365
spec 604 127 981
spec 5366 17 5367
spec 5363 5 5368
spec 5361 1 5369
mp 362 5370 981
mp 600 5360 5371
intro 5372
mp 5359 981 5373
intro 5374
gen 5375
mp 364 981 5376
intro 5377
dne 5378
mp 5348 981 5379
intro 5380
gen 5381
mp 367 5347 5382
intro 5383
dne 5384
mp 613 981 5385
intro 5386
= 0 0
imp 206 5388
* 5 0
+ 5390 1
= 5391 17
imp 5392 89
imp 252 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 294 5398
imp 5399 89
imp 5389 5400
imp 5401 89
spec 611 0 981
intro 2027
mp 5389 981 5404
dne 2981
intro 5406
mp 5399 5405 5407
intro 5408
mp 5402 5403 5409
intro 5410
mp 613 981 5411
intro 5412
mp 207 5387 5413
intro 5414
dne 5415
gen 5416
gen 5417
mp 615 5333 5418
intro 5419
= 290 183
imp 5421 89
all 5422
imp 5423 89
imp 201 294
imp 5424 5425
spec 4728 208 4729
spec 5426 17 5427
spec 4732 1 4733
mp 112 5429 2024
mp 334 5428 5430
mp 361 981 3892
intro 5432
dne 5433
mp 357 5431 5434
mp 378 2916 5435
mp 2913 5436 2920
intro 5437
dne 5438
intro 5439
mp 583 981 5440
spec 594 1 981
mp 362 5442 981
intro 5443
intro 5444
mp 597 5441 5445
intro 5446
intro 5447
gen 5448
gen 5449
gen 5450
gen 5451
mp 605 5420 5452
intro 5453
+ 127 69
+ 0 70
= 5455 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
spec 483 1 981
spec 482 5 5464
+ 142 69
= 5466 5456
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
+ 142 70
= 5455 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
+ 142 163
+ 485 379
= 5482 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
+ 485 163
+ 17 379
= 5491 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
= 5482 5492
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5499 5506
imp 5490 5507
+ 485 519
= 5509 531
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
= 5509 522
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 529 5523
imp 5516 5524
all 5525
spec 517 1 981
spec 516 5 5527
spec 5526 17 5528
spec 5508 0 5529
+ 127 70
= 5466 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
= 473 5483
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5499 5545
spec 541 1 981
spec 540 17 5547
spec 5546 5 5548
= 70 485
imp 5550 89
all 5551
imp 5552 89
+ 485 1037
+ 17 2063
= 5554 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 5499
imp 5553 5563
= 379 771
imp 5565 89
all 5566
imp 5567 89
+ 127 1071
+ 17 2075
= 5569 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 529
imp 5568 5578
all 5579
spec 551 1 981
spec 550 127 5581
spec 5580 17 5582
spec 5564 5 5583
mp 565 981 981
intro 5585
intro 5586
mp 567 981 5587
intro 5588
dne 5589
mp 428 981 981
intro 5591
intro 5592
mp 564 5590 5593
intro 5594
dne 5595
mp 428 5584 5596
mp 496 5597 981
mp 5538 5549 5598
mp 5481 5530 5599
spec 554 1 981
spec 553 17 5601
mp 424 981 981
intro 5603
intro 5604
mp 567 981 5605
intro 5606
dne 5607
mp 424 5602 5608
mp 5473 5600 5609
mp 5463 5465 5610
mp 318 981 5611
mp 428 981 5596
imp 775 424
imp 559 5614
all 5615
imp 5616 89
imp 5553 5617
imp 5618 89
imp 5619 89
imp 3107 5620
mp 5619 981 981
intro 5622
intro 5623
mp 5621 981 5624
intro 5625
dne 5626
mp 5616 981 981
intro 5628
intro 5629
mp 5618 5627 5630
intro 5631
dne 5632
spec 5615 1 5633
+ 485 69
= 5635 5456
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
spec 482 127 5464
= 5635 5474
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
+ 771 163
= 5651 5483
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
= 5651 5492
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5499 5665
imp 5658 5666
+ 987 519
= 5668 531
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
= 5668 522
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 529 5682
imp 5675 5683
all 5684
spec 516 127 5527
spec 5685 17 5686
spec 5667 0 5687
+ 485 70
= 5466 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
spec 5546 127 5548
= 70 771
imp 5698 89
all 5699
imp 5700 89
= 4101 5570
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 5499
imp 5701 5709
= 379 987
imp 5711 89
all 5712
imp 5713 89
+ 127 1095
+ 17 4122
= 5715 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 529
imp 5714 5724
all 5725
spec 550 142 5581
spec 5726 17 5727
spec 5710 127 5728
mp 559 5729 981
+ 142 2063
= 5554 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
+ 771 1071
= 5739 5570
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
+ 17 1071
+ 771 2075
= 5747 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5746 5755
+ 17 1095
= 5757 4123
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5723 5764
all 5765
spec 541 142 981
spec 5766 127 5767
spec 5756 17 5768
mp 5738 5769 981
mp 4098 5730 5770
mp 5696 5697 5771
mp 5650 5688 5772
mp 424 5602 981
mp 5473 5773 5774
mp 5642 5643 5775
mp 428 5634 5776
mp 559 5777 981
intro 5778
intro 5779
gen 5780
mp 570 5613 5781
intro 5782
mp 573 5612 5783
intro 5784
intro 5785
intro 5786
gen 5787
gen 5788
gen 5789
gen 5790
mp 582 5454 5791
intro 5792
+ 0 521
= 520 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
+ 17 4254
= 5802 474
imp 5803 89
all 5804
imp 5805 89
spec 5799 0 981
+ 5 4247
= 5808 5456
spec 5804 1 981
= 5802 1
= 163 1
+ 0 163
= 1 5813
= 5813 1
+ 0 2038
spec 3 2038 981
= 5813 2
refl 5456
law 5819
subst 5818 70 2038 3093 5820
subst 5815 5816 2038 5817 5821
subst 5814 5456 2038 5822 5820
subst 5812 2038 5456 5823 3093
subst 3092 70 5 981 3095
subst 656 70 5456 5824 5825
+ 5 0
add0 5
law 5828
= 5802 25
refl 5808
law 5831
subst 5830 4247 0 4263 5832
subst 5811 5827 5 5829 5833
subst 5811 5 5456 5826 5834
mp 5809 5810 5835
intro 5836
mp 5806 5807 5837
intro 5838
mp 5801 981 5839
intro 5840
gen 5841
mp 304 981 5842
intro 5843
dne 5844
intro 5845
gen 5846
gen 5847
mp 555 5793 5848
intro 5849
+ 127 2063
= 4090 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
+ 142 2075
= 4101 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
+ 771 1095
+ 485 4122
= 5867 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
* 987 588
+ 485 5876
= 5877 5859
imp 5878 89
all 5879
imp 5880 89
spec 5873 69 981
* 771 69
+ 142 5883
* 771 70
+ 127 5885
= 5884 5886
spec 5879 70 981
= 5877 1
* 3362 5
+ 142 5890
* 987 127
* 5892 17
+ 485 5893
= 5894 1
+ 485 3362
= 5896 1
= 4090 1
+ 127 3363
* 5892 5
+ 142 5900
= 5901 1
* 1 1073
+ 5903 127
* 987 163
+ 142 5905
= 1 5906
= 5906 1
+ 127 5903
= 143 4893
spec 15 127 981
spec 5910 5903 5911
= 5906 143
= 5905 1
* 771 2038
* 987 995
= 5916 1
* 1 3362
* 5 5892
= 5919 59
* 1 987
= 2075 5921
spec 66 771 981
spec 5922 17 5923
refl 5918
law 5925
subst 5920 3362 1073 5924 5926
* 1 771
* 5928 17
* 5 987
* 5930 1
* 5 2075
= 5931 5932
spec 85 771 3624
spec 5933 17 5934
* 2063 17
* 1071 127
= 5937 2394
spec 5922 1 5923
refl 5936
law 5940
subst 5938 2063 5928 5939 5941
= 1 5937
* 1071 1
* 987 59
= 5944 5945
* 1095 1
* 1023 59
= 5947 5948
all 5949
spec 86 771 981
spec 5950 1 5951
spec 5946 17 5952
subst 5943 5936 5915 5953 5941
subst 5917 5936 5929 5942 5954
subst 5917 5929 5918 5935 5955
subst 5917 5918 5903 5927 5956
= 5905 2075
refl 5885
law 5959
subst 5958 70 2038 3093 5960
subst 5914 5915 5903 5957 5961
refl 5886
law 5963
subst 5913 5885 5903 5962 5964
subst 5908 5909 5904 5912 5965
subst 5907 5886 5904 5966 5964
= 5901 143
= 5900 1
* 1073 1
* 127 987
* 5971 5
= 5972 1
* 17 5928
* 127 5930
= 5975 1
* 2038 771
spec 3649 771 3650
* 70 771
* 163 987
= 5980 5921
refl 5979
law 5982
subst 5981 70 2038 3093 5983
= 1 5980
spec 3530 771 3660
subst 5985 5979 5974 5986 5983
subst 5976 5979 5977 5984 5987
subst 5976 5977 5903 5978 5988
* 17 2063
* 127 1071
= 5991 379
refl 5990
law 5993
subst 5992 2063 5928 5939 5994
* 5971 1
* 127 2075
= 5996 5997
spec 3658 771 3659
spec 5998 1 5999
subst 5973 5990 5974 5995 6000
subst 5973 5974 5903 5989 6001
= 5900 64
refl 3363
law 6004
subst 6003 3362 1073 5924 6005
subst 5969 5970 5903 6002 6006
refl 5899
law 6008
subst 5968 3363 5903 6007 6009
subst 5902 5909 5904 5912 6010
subst 5902 5904 5886 5967 6011
+ 142 64
= 4090 6013
= 1 5892
refl 3362
law 6016
subst 6015 3362 485 981 6017
refl 489
law 6019
subst 6014 485 3362 6018 6020
subst 5898 5899 5886 6012 6021
subst 5897 489 5886 6022 981
+ 485 2038
= 5894 6024
refl 5891
law 6026
subst 6025 3362 485 981 6027
subst 5895 487 5886 6023 6028
* 5 1073
+ 6030 142
= 1 5894
+ 142 6030
spec 2168 6030 2169
= 5894 1261
= 5893 1
* 1073 5
* 5971 17
= 6038 1
* 5 771
* 17 6040
* 17 987
* 127 6042
= 6043 1
* 865 771
= 3642 3665
spec 3531 17 3532
spec 6046 771 6047
* 69 771
* 588 987
= 6050 5921
refl 6049
law 6052
subst 6051 69 865 2898 6053
= 1 6050
= 748 3601
spec 3658 5 3659
spec 6056 771 6057
subst 6055 6049 6041 6058 6053
subst 6044 6049 6045 6054 6059
subst 6044 6045 6030 6048 6060
* 17 1037
* 127 1888
= 6063 379
spec 5922 5 5923
refl 6062
law 6066
subst 6064 1037 6040 6065 6067
spec 5998 5 5999
subst 6039 6062 6041 6068 6069
subst 6039 6041 6030 6061 6070
= 5893 2038
refl 5890
law 6073
subst 6072 3362 1073 5924 6074
subst 6036 6037 6030 6071 6075
subst 6035 5890 6030 6076 6027
subst 5895 6033 6031 6034 6077
subst 6032 5891 6031 6078 6027
= 5877 1261
= 5876 1
* 771 865
* 987 795
= 6083 1
* 5 3362
* 17 5892
= 6086 70
refl 6085
law 6088
subst 6087 3362 1073 5924 6089
* 6040 17
* 6042 1
* 17 2075
= 6092 6093
spec 3531 771 3532
spec 6094 17 6095
* 1037 17
* 1888 127
= 6098 2394
refl 6097
law 6100
subst 6099 1037 6040 6065 6101
= 1 6098
* 1888 1
* 987 70
= 6104 6105
spec 5950 5 5951
spec 6106 17 6107
subst 6103 6097 6082 6108 6101
subst 6084 6097 6091 6102 6109
subst 6084 6091 6085 6096 6110
subst 6084 6085 6030 6090 6111
= 5876 2075
refl 5883
law 6114
subst 6113 69 865 2898 6115
subst 6081 6082 6030 6112 6116
refl 5884
law 6118
subst 6080 5883 6030 6117 6119
subst 5889 6033 6031 6034 6120
subst 5889 6031 5891 6079 6121
subst 5889 5891 5886 6029 6122
mp 5887 5888 6123
intro 6124
mp 5881 5882 6125
intro 6126
mp 5875 981 6127
intro 6128
gen 6129
mp 492 981 6130
intro 6131
dne 6132
mp 5866 981 6133
intro 6134
gen 6135
mp 495 981 6136
intro 6137
dne 6138
mp 5858 981 6139
intro 6140
gen 6141
mp 545 981 6142
intro 6143
dne 6144
intro 6145
intro 6146
gen 6147
gen 6148
gen 6149
gen 6150
mp 552 5850 6151
intro 6152
spec 4096 1 981
= 522 520
spec 4084 5 981
+ 142 1002
= 1 6157
refl 520
law 6159
subst 6158 520 522 981 6160
mp 6155 6156 6161
intro 6162
mp 4086 6154 6163
intro 6164
mp 4098 981 6165
intro 6166
gen 6167
mp 525 981 6168
intro 6169
dne 6170
mp 4089 981 6171
intro 6172
gen 6173
mp 528 981 6174
intro 6175
dne 6176
intro 6177
gen 6178
gen 6179
gen 6180
mp 542 6153 6181
intro 6182
= 5554 5851
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
= 5739 5859
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
+ 987 1095
= 6198 5868
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
* 1059 5
+ 1023 6206
* 1059 1
+ 771 6208
= 6207 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
* 1023 148
+ 987 6217
= 6218 5868
imp 6219 89
all 6220
imp 6221 89
spec 6214 150 981
* 987 150
+ 771 6224
* 987 25
+ 142 6226
= 6225 6227
spec 6220 25 981
= 6218 1
+ 771 5892
+ 6231 1071
* 1023 142
+ 987 6233
+ 6234 1902
= 6235 1
+ 485 1888
+ 6237 1071
+ 771 4591
+ 6239 1902
= 6240 1
+ 4101 1888
+ 771 1902
+ 6243 4591
= 6244 1
+ 5859 1888
+ 485 1095
+ 6247 4591
= 6248 1
+ 6042 142
+ 5921 6250
* 1023 150
+ 485 6252
= 1 6253
= 6253 1
+ 5921 6042
+ 142 6256
* 5 1023
* 127 1023
+ 6258 6259
+ 485 6260
= 6261 1
+ 142 6042
+ 5921 6263
+ 485 6259
+ 6258 6265
+ 6258 1
= 6266 6267
spec 2168 6042 2169
refl 6264
law 6270
subst 6268 6263 6250 6269 6271
+ 485 6267
+ 6258 1261
= 6273 6274
+ 771 8
+ 5 1274
= 6276 6277
all 6278
spec 34 142 981
spec 6279 5921 6280
spec 6275 6042 6281
subst 6262 6264 6251 6272 6282
= 6253 1261
= 6252 1
* 987 42
+ 5 127
* 1023 6287
= 6288 1
+ 2075 1888
+ 1095 4591
= 6291 1
+ 5921 1888
+ 6258 4591
= 6294 6267
* 1 1023
= 4122 6296
spec 66 987 981
spec 6297 17 6298
refl 6293
law 6300
subst 6295 1888 6042 6299 6301
+ 1 4591
= 6291 6303
spec 6297 1 6298
refl 6290
law 6306
subst 6304 2075 5921 6305 6307
subst 6292 6293 6256 6302 6308
* 1023 8
+ 1095 4122
= 6310 6311
* 1059 8
+ 6206 6208
= 6313 6314
all 6315
spec 74 987 981
spec 6316 1 6317
spec 6312 17 6318
subst 6289 6290 6256 6309 6319
= 6252 4122
+ 1 127
= 128 6322
spec 15 17 981
spec 6323 1 6324
refl 6226
law 6326
subst 6321 25 42 6325 6327
subst 6285 6286 6256 6320 6328
refl 6227
law 6330
subst 6284 6226 6256 6329 6331
subst 6255 6257 6251 6283 6332
subst 6254 6227 6251 6333 6331
+ 5921 142
+ 6335 6042
+ 6258 485
+ 6337 6259
= 6338 1
+ 6337 1
= 6340 6274
* 17 1059
+ 6342 5
+ 6343 1
+ 6342 8
= 6344 6345
all 6346
spec 23 5921 981
spec 6347 142 6348
spec 6341 6042 6349
subst 6339 6264 6251 6272 6350
+ 6335 1888
+ 6337 4591
= 6353 6340
refl 6352
law 6355
subst 6354 1888 6042 6299 6356
= 6248 6303
= 6247 1
+ 142 5921
spec 2168 5921 2169
= 6247 1261
refl 5859
law 6363
subst 6362 2075 5921 6305 6364
subst 6359 6360 6335 6361 6365
refl 6246
law 6367
subst 6358 5859 6335 6366 6368
subst 6249 6352 6336 6357 6369
subst 6249 6336 6251 6351 6370
subst 6249 6251 6227 6334 6371
= 6244 6303
refl 6242
law 6374
subst 6373 4101 5859 981 6375
subst 6245 6246 6227 6372 6376
+ 6042 485
+ 5930 6378
= 1 6244
+ 5930 485
+ 6381 6042
* 17 1023
+ 6383 771
+ 6384 6259
= 6385 1
+ 485 6042
+ 5930 6387
+ 771 6259
+ 6383 6389
+ 6383 1
= 6390 6391
+ 1 771
= 1274 6393
spec 15 485 981
spec 6394 6042 6395
refl 6388
law 6397
subst 6392 6387 6378 6396 6398
+ 6384 1
+ 6383 1274
= 6400 6401
* 127 1059
+ 6403 5
+ 6404 1
+ 6403 8
= 6405 6406
all 6407
spec 23 5930 981
spec 6408 485 6409
spec 6402 6042 6410
subst 6386 6388 6379 6399 6411
+ 6381 1888
+ 6384 4591
= 6414 6400
refl 6413
law 6416
subst 6415 1888 6042 6299 6417
= 6243 1
+ 485 5930
spec 6394 5930 6395
= 6243 1274
spec 6297 5 6298
refl 4101
law 6424
subst 6422 1071 5930 6423 6425
subst 6419 6420 6381 6421 6426
subst 6373 4101 6381 6427 6375
subst 6245 6413 6382 6418 6428
subst 6245 6382 6379 6412 6429
subst 6380 6242 6379 6430 6375
+ 6378 5930
+ 6259 771
+ 6433 6383
= 6434 1
+ 6042 6381
+ 6259 6391
+ 6259 1
+ 6383 6438
= 6437 6439
* 142 1059
+ 6441 8
+ 6441 1
+ 5 6443
= 6442 6444
all 6445
spec 34 6042 981
spec 6446 5930 6447
spec 6440 485 6448
+ 6042 6420
+ 771 6383
+ 6259 6451
= 6452 6438
refl 6450
law 6454
subst 6453 6420 6381 6421 6455
+ 6433 1
+ 6259 1274
= 6457 6458
+ 6441 5
+ 6460 1
= 6461 6442
all 6462
spec 23 6042 981
spec 6463 485 6464
spec 6459 5930 6465
subst 6435 6450 6436 6456 6466
subst 6435 6436 6379 6449 6467
+ 6378 1071
+ 6433 1902
= 6470 6457
refl 6469
law 6472
subst 6471 1071 5930 6423 6473
+ 1 1902
= 6240 6475
= 6239 1
= 6239 1274
refl 6237
law 6479
subst 6478 1888 6042 6299 6480
subst 6477 6387 6378 6396 6481
refl 6238
law 6483
subst 6476 6237 6378 6482 6484
subst 6241 6469 6432 6474 6485
subst 6241 6432 6379 6468 6486
subst 6241 6379 6242 6431 6487
subst 6241 6242 6227 6377 6488
= 6235 6475
refl 6232
law 6491
subst 6490 6231 6237 981 6492
subst 6236 6238 6227 6489 6493
+ 5971 771
+ 5930 6495
= 1 6235
+ 6495 5930
* 142 1023
+ 6499 987
+ 6500 6383
= 6501 1
+ 5930 771
+ 5971 6503
+ 6499 6391
+ 6499 1
+ 6383 6506
= 6505 6507
* 485 1059
+ 6509 8
+ 6509 1
+ 5 6511
= 6510 6512
all 6513
spec 34 5971 981
spec 6514 5930 6515
spec 6508 771 6516
+ 771 5930
+ 5971 6518
+ 987 6383
+ 6499 6520
= 6521 6506
+ 1 987
= 1883 6523
spec 15 771 981
spec 6524 5930 6525
refl 6519
law 6527
subst 6522 6518 6503 6526 6528
+ 6500 1
+ 6499 1883
= 6530 6531
+ 6509 5
+ 6533 1
= 6534 6510
all 6535
spec 23 5971 981
spec 6536 771 6537
spec 6532 5930 6538
subst 6502 6519 6504 6529 6539
subst 6502 6504 6496 6517 6540
+ 6495 1071
+ 6500 1902
= 6543 6530
refl 6542
law 6545
subst 6544 1071 5930 6423 6546
= 6234 1
+ 771 5971
spec 6524 5971 6525
= 6234 1883
spec 6297 127 6298
refl 6231
law 6553
subst 6551 5892 5971 6552 6554
subst 6548 6549 6495 6550 6555
subst 6490 6231 6495 6556 6492
subst 6236 6542 6498 6547 6557
subst 6236 6498 6496 6541 6558
subst 6497 6232 6496 6559 6492
+ 5930 5971
+ 771 6561
+ 6383 6499
+ 987 6563
= 6564 1
+ 5930 6549
+ 987 6499
+ 6383 6567
= 6568 6391
refl 6566
law 6570
subst 6569 6549 6495 6550 6571
+ 987 6391
+ 6383 1883
= 6573 6574
+ 1023 8
+ 5 1897
= 6576 6577
all 6578
spec 34 771 981
spec 6579 5930 6580
spec 6575 5971 6581
subst 6565 6566 6496 6572 6582
= 6218 1883
= 6217 1
* 987 6287
+ 17 142
* 1023 6587
= 6588 1
+ 1071 5892
+ 1902 6233
= 6591 1
+ 5930 5892
+ 6383 6233
= 6594 6391
refl 6593
law 6596
subst 6595 5892 5971 6552 6597
+ 1 6233
= 6591 6599
refl 6590
law 6601
subst 6600 1071 5930 6423 6602
subst 6592 6593 6561 6598 6603
* 1023 25
+ 1902 4122
= 6605 6606
spec 6316 5 6317
spec 6607 127 6608
subst 6589 6590 6561 6604 6609
= 6217 4122
spec 5910 5 5911
refl 6224
law 6613
subst 6611 150 6287 6612 6614
subst 6585 6586 6561 6610 6615
refl 6225
law 6617
subst 6584 6224 6561 6616 6618
subst 6230 6562 6496 6583 6619
subst 6230 6496 6232 6560 6620
subst 6230 6232 6227 6494 6621
mp 6228 6229 6622
intro 6623
mp 6222 6223 6624
intro 6625
mp 6216 981 6626
intro 6627
gen 6628
mp 5862 981 6629
intro 6630
dne 6631
mp 6205 981 6632
intro 6633
gen 6634
mp 5865 981 6635
intro 6636
dne 6637
mp 6197 981 6638
intro 6639
gen 6640
mp 492 981 6641
intro 6642
dne 6643
mp 6190 981 6644
intro 6645
gen 6646
mp 495 981 6647
intro 6648
dne 6649
intro 6650
intro 6651
gen 6652
gen 6653
gen 6654
gen 6655
mp 518 6183 6656
intro 6657
+ 127 161
= 521 6659
imp 6660 89
all 6661
imp 6662 89
= 521 161
imp 6664 89
all 6665
imp 6666 89
+ 142 5
= 488 6668
imp 6669 89
all 6670
imp 6671 89
= 488 142
imp 6673 89
all 6674
imp 6675 89
imp 6672 6676
imp 3300 6677
= 2063 5
imp 6679 89
all 6680
imp 6681 89
= 2063 18
imp 6683 89
all 6684
imp 6685 89
= 2063 17
imp 6687 89
all 6688
imp 6689 89
imp 6686 6690
imp 6682 6691
all 6692
spec 471 127 981
spec 6693 17 6694
spec 6678 163 6695
= 163 163
spec 6665 5 981
refl 163
law 6699
mp 6697 6698 6700
intro 6701
mp 6667 6696 6702
= 379 473
spec 6661 1 981
= 1 6659
refl 473
law 6707
subst 6706 473 474 981 6708
+ 0 519
= 1 6710
= 6710 1
+ 0 2394
spec 3 2394 981
= 6710 2
refl 474
law 6716
subst 6715 379 2394 2404 6717
subst 6712 6713 2394 6714 6718
subst 6711 474 2394 6719 6717
subst 2218 2394 474 6720 2404
subst 2218 474 473 6709 6721
mp 6704 6705 6722
intro 6723
mp 6663 6703 6724
mp 546 981 6725
intro 6726
gen 6727
mp 477 981 6728
intro 6729
dne 6730
mp 454 981 6731
intro 6732
gen 6733
mp 480 981 6734
intro 6735
dne 6736
intro 6737
gen 6738
gen 6739
mp 484 6658 6740
intro 6741
+ 5 17
= 379 6743
imp 6744 89
all 6745
imp 6746 89
= 521 18
imp 6748 89
all 6749
imp 6750 89
imp 6751 2928
imp 3701 6752
= 488 18
imp 6754 89
all 6755
imp 6756 89
imp 6757 3300
imp 3296 6758
all 6759
spec 466 17 981
spec 6760 1 6761
spec 6753 5 6762
mp 462 6763 981
spec 4388 1 4389
subst 2928 8 13 6765 981
mp 6747 6764 6766
intro 6767
intro 6768
gen 6769
gen 6770
gen 6771
mp 472 6742 6772
intro 6773
= 521 888
imp 6775 89
all 6776
= 1007 142
imp 6778 89
all 6779
imp 6780 89
spec 102 142 981
subst 6682 0 17 2920 6782
intro 6783
= 128 0
imp 6785 89
all 6786
imp 6787 89
spec 313 17 981
+ 127 142
+ 6790 1
+ 0 142
= 6791 6792
imp 6793 89
all 6794
imp 6795 89
+ 6668 1
+ 0 5
= 6797 6798
imp 6799 89
all 6800
imp 6801 89
= 143 0
imp 6803 89
all 6804
imp 6805 89
imp 6802 6806
+ 1806 1
= 6808 18
imp 6809 89
all 6810
imp 6811 89
= 1261 17
imp 6813 89
all 6814
imp 6815 89
imp 6812 6816
all 6817
spec 181 17 981
spec 6818 0 6819
spec 6807 127 6820
= 1007 6792
imp 6822 89
all 6823
imp 6824 89
= 6791 1006
imp 6826 89
all 6827
imp 6828 89
+ 142 485
+ 6830 1
= 6831 890
imp 6832 89
all 6833
imp 6834 89
+ 890 1
= 6836 5
imp 6837 89
all 6838
imp 6839 89
= 6831 5
imp 6841 89
all 6842
imp 6843 89
imp 6840 6844
imp 6835 6845
+ 0 127
+ 485 771
+ 6848 1
= 6849 17
imp 6850 89
all 6851
imp 6852 89
= 6849 5
imp 6854 89
all 6855
imp 6856 89
imp 123 6857
imp 6853 6858
all 6859
+ 17 127
spec 140 6861 981
spec 6860 888 6862
spec 6846 6847 6863
= 6861 888
= 6790 1
imp 6866 6844
spec 125 6861 981
spec 6867 888 6868
= 1 1006
spec 5910 17 5911
refl 888
law 6872
subst 6870 888 6861 6871 6873
mp 6865 6869 6874
mp 6829 6864 6875
= 143 6792
imp 6877 89
all 6878
imp 6879 89
= 6836 485
imp 6881 89
all 6882
imp 6883 89
= 1261 5
imp 6885 89
all 6886
imp 6887 89
imp 6888 6840
imp 6884 6889
+ 1008 1
= 6891 17
imp 6892 89
all 6893
imp 6894 89
= 6891 5
imp 6896 89
all 6897
imp 6898 89
imp 123 6899
imp 6895 6900
all 6901
spec 140 888 981
spec 6902 127 6903
spec 6890 6847 6904
mp 6781 6905 981
= 127 6847
= 142 1
imp 6908 6888
spec 125 127 981
spec 6909 6847 6910
= 1 6792
spec 3 127 981
refl 6847
law 6914
subst 6912 6847 127 6913 6915
mp 6907 6911 6916
mp 6880 6906 6917
mp 6825 6876 6918
mp 6796 6821 6919
mp 6788 6789 6920
mp 372 6784 6921
intro 6922
= 955 142
imp 6924 89
all 6925
imp 6926 89
= 1007 486
imp 6928 89
all 6929
imp 6930 89
= 6836 3362
imp 6932 89
all 6933
imp 6934 89
+ 3362 1
= 6936 5
imp 6937 89
all 6938
imp 6939 89
imp 6940 6840
imp 6935 6941
spec 6902 521 6903
spec 6942 127 6943
= 888 521
= 1006 1
imp 6946 6840
spec 125 888 981
spec 6947 521 6948
= 1 486
refl 521
law 6951
subst 6950 521 888 981 6952
mp 6945 6949 6953
mp 6931 6944 6954
= 1003 142
imp 6956 89
all 6957
imp 6958 89
= 955 1002
imp 6960 89
all 6961
imp 6962 89
= 6936 1357
imp 6964 89
all 6965
imp 6966 89
imp 1805 6940
imp 6967 6968
+ 5892 1
= 6970 17
imp 6971 89
all 6972
imp 6973 89
= 6970 5
imp 6975 89
all 6976
imp 6977 89
imp 123 6978
imp 6974 6979
all 6980
spec 140 521 981
spec 6981 519 6982
spec 6969 127 6983
= 6936 1037
imp 6985 89
all 6986
imp 6987 89
imp 123 6988
imp 1876 6989
spec 1896 1 1913
spec 6990 5 6991
mp 1872 6992 1916
imp 136 89
imp 6994 2848
spec 221 5 981
spec 6995 1 6996
mp 215 6997 981
mp 219 6993 6998
mp 6963 6984 6999
= 519 127
spec 2666 127 2667
mp 7001 7002 981
mp 6959 7000 7003
mp 6927 6955 7004
mp 6781 6923 7005
mp 3705 981 7006
intro 7007
= 2063 142
imp 7009 89
all 7010
imp 7011 89
spec 7010 1 981
= 4082 1006
+ 1 1037
= 7015 4893
= 1037 142
imp 7016 7017
+ 1 1888
= 7019 13
= 1888 5
imp 7020 7021
all 7022
spec 46 488 981
spec 7023 127 7024
spec 7018 142 7025
= 5554 1
+ 1002 488
+ 1357 1037
= 7029 1
* 485 25
* 771 150
= 7032 1
= 7032 2063
refl 7031
law 7035
subst 7034 25 5 981 7036
subst 7033 486 1006 981 7037
= 1 7032
* 771 128
+ 1357 2063
= 7040 7041
* 987 8
+ 1071 2075
= 7043 7044
all 7045
spec 74 485 981
spec 7046 17 7047
spec 7042 1 7048
subst 7039 7031 7028 7049 7036
subst 7030 7031 1006 7038 7050
= 5554 7015
= 1 1357
refl 1002
law 7054
subst 7053 1002 142 981 7055
refl 4082
law 7057
subst 7052 142 1002 7056 7058
subst 7027 7028 1006 7051 7059
mp 7014 7026 7060
mp 3702 7013 7061
intro 7062
mp 7012 981 7063
intro 7064
gen 7065
mp 122 981 7066
intro 7067
dne 7068
mp 3705 981 7069
intro 7070
mp 215 7008 7071
intro 7072
dne 7073
mp 3705 981 7074
intro 7075
gen 7076
mp 6777 981 7077
intro 7078
dne 7079
mp 3701 981 7080
intro 7081
gen 7082
mp 453 981 7083
intro 7084
dne 7085
intro 7086
intro 7087
gen 7088
gen 7089
gen 7090
mp 467 6774 7091
intro 7092
mp 434 981 981
intro 7094
intro 7095
mp 436 981 7096
intro 7097
dne 7098
mp 318 981 981
intro 7100
intro 7101
mp 433 7099 7102
intro 7103
dne 7104
mp 318 981 7105
mp 436 981 5605
intro 7107
dne 7108
mp 424 981 7109
imp 428 424
imp 559 7111
= 70 127
imp 7113 89
all 7114
imp 7115 89
all 7112
imp 7117 89
imp 7116 7118
imp 7119 89
imp 7120 89
imp 3107 7121
mp 7120 981 981
intro 7123
intro 7124
mp 7122 981 7125
intro 7126
dne 7127
mp 7117 981 981
intro 7129
intro 7130
mp 7119 7128 7131
intro 7132
dne 7133
spec 7112 1 7134
mp 428 7135 981
mp 424 7136 981
intro 7137
intro 7138
gen 7139
mp 440 7110 7140
intro 7141
mp 443 7106 7142
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
mp 450 7093 7148
intro 7149
imp 391 89
all 7151
imp 7152 89
imp 4310 89
all 7154
imp 7155 89
spec 7154 1 981
imp 593 4310
imp 654 4340
all 7159
imp 4436 4367
all 7161
all 7162
spec 395 127 981
spec 7163 17 7164
spec 7160 5 7165
spec 7158 1 7166
mp 362 7167 981
mp 391 7157 7168
intro 7169
mp 7156 981 7170
intro 7171
gen 7172
mp 364 981 7173
intro 7174
dne 7175
mp 7153 981 7176
intro 7177
gen 7178
mp 367 5347 7179
intro 7180
dne 7181
mp 418 981 7182
intro 7183
imp 206 1987
+ 59 17
= 7186 17
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 201 7191
imp 7192 89
imp 294 7193
imp 7194 89
imp 7185 7195
imp 7196 89
spec 416 5 981
intro 1992
mp 7185 981 7199
mp 7194 7200 5407
intro 7201
mp 7197 7198 7202
intro 7203
mp 418 981 7204
intro 7205
mp 207 7184 7206
intro 7207
dne 7208
gen 7209
gen 7210
mp 420 7150 7211
intro 7212
mp 374 981 5440
mp 357 981 5434
spec 382 5 981
mp 361 981 4451
intro 7217
dne 7218
mp 359 7216 7219
intro 7220
mp 384 7215 7221
intro 7222
intro 7223
mp 388 7214 7224
intro 7225
intro 7226
gen 7227
gen 7228
gen 7229
gen 7230
mp 396 7213 7231
intro 7232
spec 329 1 981
mp 294 7234 981
imp 4214 89
all 7236
imp 7237 89
imp 4227 89
all 7239
imp 7240 89
subst 398 5 208 981 1992
= 7 183
imp 7243 89
all 7244
imp 7245 89
+ 4796 5
= 7247 142
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7246 7252
imp 7253 89
imp 7254 89
all 7255
spec 352 1 981
spec 351 17 7257
+ 4807 1
= 7259 485
imp 7260 89
imp 3864 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
= 7 616
imp 7270 89
all 7271
imp 7272 89
+ 621 1
= 7274 771
imp 7275 89
imp 7273 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
spec 7282 1 981
= 184 262
imp 7286 89
all 7287
imp 7288 89
imp 7289 7249
imp 7290 89
spec 7264 5 981
mp 7289 981 981
mp 7248 7293 981
intro 7294
mp 7291 7292 7295
intro 7296
mp 7266 7285 7297
intro 7298
mp 7284 981 7299
intro 7300
gen 7301
mp 7250 981 7302
intro 7303
dne 7304
intro 7305
mp 7251 981 981
intro 7307
intro 7308
mp 7253 981 7309
intro 7310
dne 7311
mp 7251 7306 7312
intro 7313
mp 7246 981 981
intro 7315
intro 7316
mp 7253 981 7317
intro 7318
dne 7319
mp 7246 7314 7320
intro 7321
mp 7254 7322 981
mp 7269 981 7323
intro 7324
gen 7325
mp 7256 7258 7326
intro 7327
dne 7328
subst 7241 208 5 7242 7329
mp 7238 981 7330
intro 7331
gen 7332
mp 211 7235 7333
intro 7334
dne 7335
intro 7336
gen 7337
gen 7338
mp 371 7233 7339
intro 7340
= 341 183
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 339 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 351 7351
all 7352
= 7247 0
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7246 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
ind 351
+ 58 0
= 7365 0
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 334 7370
imp 7371 89
spec 7361 0 981
spec 334 1 981
mp 334 981 7374
* 208 0
+ 7376 0
= 7377 0
spec 7367 0 981
* 6 0
+ 7380 0
= 7381 1
mul0 208
law 7383
add0 7376
law 7385
subst 7382 7376 0 7384 7386
mp 7378 7379 7387
intro 7388
mp 7369 7375 7389
intro 7390
mp 7372 7373 7391
intro 7392
mp 7363 7364 7393
+ 624 5
= 7395 262
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 3864 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
mp 345 981 981
intro 7406
intro 7407
mp 347 981 7408
intro 7409
dne 7410
* 616 1
+ 7412 5
= 7413 272
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7273 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
= 6 262
imp 7424 89
s 183
+ 7426 1
= 7427 272
imp 7428 89
all 7429
imp 7430 89
+ 624 183
= 7432 262
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7431 7437
imp 7438 89
spec 7421 6 981
= 184 272
imp 7441 89
all 7442
imp 7443 89
= 183 1
imp 7445 89
s 262
+ 7447 1
= 7448 5
imp 7449 89
all 7450
imp 7451 89
imp 7446 7452
imp 1848 7453
spec 225 6 981
spec 7454 262 7455
mp 7444 7456 981
mp 7425 7457 981
mp 7431 981 7458
+ 340 6
= 7460 183
spec 7434 1 981
+ 621 183
= 7463 1
s 341
+ 621 17
s 7466
= 7467 208
refl 7465
law 7469
subst 7468 341 17 981 7470
addS 340 5
law 7472
subst 7464 7465 183 7471 7473
mp 7461 7462 7474
intro 7475
mp 7436 7459 7476
intro 7477
mp 7439 7440 7478
intro 7479
mp 7423 981 7480
intro 7481
+ 624 0
= 7483 262
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 4723 7488
imp 7489 89
spec 7421 0 981
spec 334 127 981
mp 4723 981 7492
* 262 208
+ 7494 0
= 7495 183
spec 7485 208 981
+ 5225 0
= 7498 1
+ 340 262
= 5068 1
+ 64 1
+ 64 183
= 7502 7503
= 1 272
= 1 183
refl 6
law 7507
subst 7506 6 262 981 7508
refl 262
law 7510
subst 7505 262 6 7509 7511
+ 58 6
refl 7513
law 7514
subst 7504 6 262 7512 7515
subst 7501 7460 183 7474 7516
mulS 262 1
law 7518
add0 7494
law 7520
subst 7499 7494 7500 7519 7521
subst 7499 7500 183 7517 7522
mp 7496 7497 7523
intro 7524
mp 7487 7493 7525
intro 7526
mp 7490 7491 7527
intro 7528
mp 7423 981 7529
intro 7530
mp 7425 7482 7531
intro 7532
dne 7533
mp 7423 981 7534
intro 7535
gen 7536
mp 344 7411 7537
intro 7538
dne 7539
intro 7540
mp 339 981 981
intro 7542
intro 7543
mp 347 981 7544
intro 7545
dne 7546
mp 339 7541 7547
mp 7405 981 7548
intro 7549
gen 7550
mp 350 981 7551
intro 7552
dne 7553
intro 7554
gen 7555
mp 7353 7394 7556
gen 7557
mp 353 7341 7558
intro 7559
gen 5430
mp 335 7560 7561
intro 7562
spec 213 1 981
mp 207 7564 2981
intro 7565
gen 7566
mp 330 7563 7567
intro 7568
mp 102 981 3467
spec 92 1 981
mp 92 981 7571
intro 981
intro 7573
gen 7574
mp 321 7572 7575
intro 7576
mp 324 7570 7577
intro 7578
gen 7579
mp 328 7569 7580
intro 7581
spec 228 0 2849
mp 312 7583 981
mp 112 7584 2024
intro 7585
gen 7586
mp 314 7582 7587
intro 7588
= 4207 17
imp 7590 89
all 7591
imp 7592 89
= 143 161
imp 7594 89
all 7595
imp 7596 89
= 162 5
imp 7598 89
all 7599
imp 7600 89
imp 7601 1304
imp 7597 7602
imp 123 6888
imp 6816 7604
all 7605
spec 140 17 981
spec 7606 70 7607
spec 7603 5 7608
= 143 519
imp 7610 89
all 7611
imp 7612 89
imp 294 7613
spec 300 17 981
spec 7614 1 7615
mp 294 7616 2031
mp 2014 7609 7617
imp 5812 7601
spec 125 70 981
spec 7619 5 7620
mp 302 7621 981
mp 7593 7618 7622
intro 7623
= 163 379
subst 7625 1 0 981 3095
subst 5812 4247 0 4263 7626
subst 656 70 0 7627 5825
mp 397 981 7628
intro 7629
mp 207 7624 7630
mp 132 981 7631
intro 7632
gen 7633
mp 304 981 7634
intro 7635
dne 7636
intro 7637
intro 7638
gen 7639
gen 7640
mp 309 7589 7641
intro 7642
+ 3006 1
= 7644 69
imp 7645 89
all 7646
imp 7647 89
= 25 3006
imp 7649 89
all 7650
imp 7651 89
* 127 51
= 128 7653
imp 7654 89
all 7655
imp 7656 89
+ 7653 1
= 7658 5
imp 7659 89
all 7660
imp 7661 89
imp 7662 136
imp 7657 7663
* 5 51
spec 1934 7665 1935
spec 7664 59 7666
= 5 7665
spec 1988 7665 1989
= 1 3006
spec 53 5 981
refl 7665
law 7672
subst 7670 7665 5 7671 7673
mp 7668 7669 7674
mp 7652 7667 7675
= 7658 163
imp 7677 89
all 7678
imp 7679 89
imp 294 7680
imp 1982 7681
= 143 142
imp 7683 89
all 7684
imp 7685 89
= 162 519
imp 7687 89
all 7688
imp 7689 89
imp 123 7690
imp 7686 7691
all 7692
= 1003 163
imp 7694 89
all 7695
imp 7696 89
imp 123 7697
imp 4763 7698
all 7699
all 7700
spec 172 5 981
spec 7701 5 7702
spec 7693 51 7703
spec 7682 1 7704
mp 1978 7705 3767
mp 294 7706 981
mp 7648 7676 7707
intro 7708
gen 7709
gen 7710
mp 301 7643 7711
intro 7712
+ 272 17
+ 7714 1
= 7715 150
imp 7716 89
all 7717
imp 7718 89
= 279 7714
imp 7720 89
all 7721
imp 7722 89
+ 485 127
s 7724
+ 7725 1
+ 616 127
= 7726 7727
imp 7728 89
all 7729
imp 7730 89
+ 7727 1
= 7732 5
imp 7733 89
all 7734
imp 7735 89
= 7726 5
imp 7737 89
all 7738
imp 7739 89
imp 7736 7740
imp 7731 7741
+ 771 142
s 7743
+ 7744 1
= 7745 17
imp 7746 89
all 7747
imp 7748 89
= 7745 5
imp 7750 89
all 7751
imp 7752 89
imp 123 7753
imp 7749 7754
all 7755
+ 262 5
s 150
spec 140 7758 981
spec 7756 7757 7759
spec 7742 25 7760
= 7758 7757
= 278 1
imp 7763 7740
spec 125 7758 981
spec 7764 7757 7765
= 1 7714
s 143
= 273 7768
spec 11 127 981
spec 7769 5 7770
refl 7757
law 7772
subst 7767 7757 7758 7771 7773
mp 7762 7766 7774
mp 7723 7761 7775
= 1334 142
imp 7777 89
all 7778
imp 7779 89
= 7732 6668
imp 7781 89
all 7782
imp 7783 89
imp 136 7784
imp 7780 7785
= 4857 485
imp 7787 89
all 7788
imp 7789 89
+ 1317 17
+ 7791 1
= 7792 1806
imp 7793 89
all 7794
imp 7795 89
imp 123 7796
imp 7790 7797
all 7798
= 4871 127
imp 7800 89
all 7801
imp 7802 89
+ 4870 17
+ 7804 1
= 7805 150
imp 7806 89
all 7807
imp 7808 89
imp 123 7809
imp 7803 7810
all 7811
all 7812
spec 159 262 981
spec 7813 17 7814
spec 7799 5 7815
spec 7786 1 7816
mp 277 7817 981
mp 123 7818 981
mp 7719 7776 7819
intro 7820
intro 7821
gen 7822
gen 7823
gen 7824
gen 7825
mp 289 7713 7826
intro 7827
imp 733 89
imp 6994 357
spec 254 5 981
spec 7830 17 7831
= 257 163
imp 7833 89
all 7834
imp 7835 89
spec 196 70 981
= 358 163
imp 7838 89
all 7839
imp 7840 89
s 161
+ 7842 1
= 7843 588
imp 7844 89
all 7845
imp 7846 89
= 7843 5
imp 7848 89
all 7849
imp 7850 89
imp 2006 7851
imp 7847 7852
s 3498
+ 7854 1
= 7855 17
imp 7856 89
all 7857
imp 7858 89
= 7855 5
imp 7860 89
all 7861
imp 7862 89
imp 123 7863
imp 7859 7864
all 7865
s 70
spec 140 7867 981
spec 7866 59 7868
spec 7853 70 7869
mp 261 7870 981
= 128 142
imp 7872 89
all 7873
imp 7874 89
= 589 519
imp 7876 89
all 7877
imp 7878 89
imp 123 7879
imp 7875 7880
= 143 485
imp 7882 89
all 7883
imp 7884 89
= 162 486
imp 7886 89
all 7887
imp 7888 89
imp 123 7889
imp 7885 7890
all 7891
spec 7701 17 7702
spec 7892 1 7893
spec 7881 1 7894
mp 733 7895 981
spec 107 1 981
mp 107 7896 7897
mp 7841 7871 7898
mp 7836 7837 7899
intro 7900
mp 7829 7832 7901
intro 7902
gen 7903
gen 7904
gen 7905
mp 271 7828 7906
intro 7907
imp 1603 89
spec 225 1 981
spec 224 5 7910
mp 219 7911 6998
spec 1988 1 1989
subst 1603 1 5 981 1605
mp 119 7913 7914
mp 123 981 7915
intro 7916
mp 7909 7912 7917
intro 7918
gen 7919
gen 7920
mp 255 7908 7921
intro 7922
+ 17 51
+ 7924 1
+ 5 51
= 7925 7926
imp 7927 89
all 7928
imp 7929 89
= 6797 18
imp 7931 89
all 7932
imp 7933 89
imp 7934 1931
all 7935
spec 181 5 981
spec 7936 1 7937
spec 179 51 7938
= 184 7926
imp 7940 89
all 7941
imp 7942 89
= 7925 183
imp 7944 89
all 7945
imp 7946 89
+ 127 51
+ 7948 1
= 7949 262
imp 7950 89
all 7951
imp 7952 89
= 7949 5
imp 7954 89
all 7955
imp 7956 89
imp 1848 7957
imp 7953 7958
+ 1 51
+ 2166 1
= 7961 17
imp 7962 89
all 7963
imp 7964 89
= 7961 5
imp 7966 89
all 7967
imp 7968 89
imp 123 7969
imp 7965 7970
all 7971
spec 140 7926 981
spec 7972 6 7973
spec 7959 7960 7974
= 7926 6
= 7924 1
imp 7977 7957
spec 125 7926 981
spec 7978 6 7979
spec 4388 51 4389
= 1 7924
s 5827
+ 17 0
s 7984
= 7985 208
refl 7983
law 7987
subst 7986 5827 5 5829 7988
addS 5 0
law 7990
subst 7977 7983 6 7989 7991
refl 7926
law 7993
subst 7982 7926 6 7992 7994
subst 7445 7926 2154 7981 7995
subst 7506 6 2154 7996 7508
subst 7977 2154 6 7997 7981
mp 7976 7980 7998
mp 7947 7975 7999
= 7 7926
imp 8001 89
all 8002
imp 8003 89
imp 201 1848
imp 4780 8005
spec 1960 208 1961
spec 8006 7960 8007
mp 188 8008 981
= 208 7960
= 6 1
imp 8011 201
spec 125 208 981
spec 8012 7960 8013
= 1 7926
spec 15 1 981
spec 14 51 8016
refl 7960
law 8018
subst 8015 7960 290 8017 8019
= 7926 1
s 2400
= 7983 208
add0 1
law 8024
refl 8022
law 8026
subst 8023 2400 1 8025 8027
addS 1 0
law 8029
subst 8021 8022 208 8028 8030
subst 8015 7960 208 8031 8019
subst 8011 7960 290 8017 8032
subst 8011 290 7960 8020 8033
mp 8010 8014 8034
mp 8004 8009 8035
mp 7943 8000 8036
mp 7930 7939 8037
intro 8038
gen 8039
gen 8040
mp 248 7923 8041
intro 8042
imp 132 89
= 236 235
= 235 3494
imp 8046 3912
imp 7875 8047
= 3494 236
imp 8049 655
imp 1931 8050
all 8051
spec 241 5 981
spec 8052 17 8053
spec 8048 1 8054
imp 1304 89
imp 8056 3847
spec 221 17 981
spec 8057 5 8058
mp 8044 8059 981
mp 733 8055 8060
* 127 6
= 1 8062
refl 235
law 8064
subst 8063 235 236 981 8065
mp 8045 8061 8066
subst 398 5 17 8067 1992
mp 37 981 8068
intro 8069
= 3494 235
= 127 17
imp 8071 8072
imp 147 8073
* 142 208
= 8075 236
imp 8076 4533
imp 6816 8077
all 8078
spec 241 17 981
spec 8079 5 8080
spec 8074 1 8081
mp 132 8082 981
mp 237 8083 981
mp 37 981 8084
intro 8085
mp 8044 8070 8086
intro 8087
dne 8088
intro 8089
gen 8090
gen 8091
gen 8092
mp 245 8043 8093
intro 8094
* 1 6
= 8096 0
= 142 143
= 1 2174
refl 4258
law 8100
subst 8099 4258 127 4260 8101
subst 8098 0 1 2811 8102
subst 6908 128 17 981 8103
intro 8104
= 7502 0
+ 865 1
= 8107 0
imp 8108 206
spec 233 64 981
spec 8109 1 8110
+ 865 5
= 8112 1
* 5 183
= 1 8114
mulS 1 5
law 8116
refl 8096
law 8118
subst 8115 8096 7502 8117 8119
subst 8113 8096 0 981 8120
mp 8106 8111 8121
mp 206 8105 8122
intro 8123
+ 8062 8096
+ 8062 0
= 8125 8126
+ 1 8114
= 8128 2400
= 8114 0
imp 8129 8130
* 17 262
+ 1 8132
= 8133 13
= 8132 5
imp 8134 8135
all 8136
spec 46 8096 981
spec 8137 0 8138
spec 8131 8062 8139
* 142 183
+ 8141 8114
= 8142 1
* 128 6
* 6668 183
= 8145 1
* 17 6
* 127 183
= 8148 1
+ 8141 0
= 1 8150
add0 8062
law 8152
refl 8126
law 8154
subst 8151 8126 8062 8153 8155
= 1 8141
refl 8062
law 8158
subst 8157 8062 8147 981 8159
subst 8149 8062 8126 8156 8160
* 1 183
= 8145 8162
refl 8144
law 8164
subst 8163 128 17 981 8165
subst 8146 8147 8126 8161 8166
+ 995 127
+ 64 8168
+ 1 8169
= 1 8145
* 6322 2154
+ 5 142
+ 51 17
* 8173 8174
= 8175 1
+ 1 64
+ 8177 8168
+ 5 865
+ 8179 1
+ 5 8107
= 8180 8181
spec 22 64 1696
spec 8182 8168 8183
* 1 2154
* 127 2154
+ 8185 8186
* 5 8174
* 142 8174
+ 8188 8189
= 8190 1
+ 8177 8186
+ 8179 8189
= 8193 8180
= 8189 1
+ 127 995
spec 5910 995 5911
+ 7653 163
+ 3038 161
= 8199 1
+ 127 163
+ 142 161
= 8202 143
refl 8201
law 8204
subst 8203 163 995 3537 8205
+ 1 161
= 8199 8207
spec 53 127 981
refl 8198
law 8210
subst 8208 7653 127 8209 8211
subst 8200 8201 8196 8206 8212
* 142 290
+ 3038 521
= 8214 8215
* 485 8
+ 486 488
= 8217 8218
all 8219
spec 74 127 981
spec 8220 51 8221
spec 8216 5 8222
subst 8195 8198 8196 8213 8223
subst 8195 8196 8168 8197 8224
refl 8192
law 8226
subst 8194 8186 8168 8225 8227
+ 1 8189
= 8190 8229
= 8188 1
+ 52 64
+ 7665 865
+ 1 865
= 8233 8234
spec 53 1 981
refl 8232
law 8237
subst 8235 52 1 8236 8238
* 5 290
+ 7665 59
= 8240 8241
spec 74 1 981
spec 73 51 8243
spec 8242 5 8244
subst 8231 8232 8177 8239 8245
refl 8187
law 8247
subst 8230 8185 8177 8246 8248
subst 8191 8192 8178 8228 8249
* 8173 1
+ 59 521
= 8251 8252
spec 80 1 981
spec 79 127 8254
spec 8253 2154 8255
subst 8176 8187 8178 8250 8256
subst 8176 8178 8170 8184 8257
* 6322 6
* 8173 183
= 8260 8251
refl 8259
law 8262
subst 8261 6 2154 7996 8263
spec 5910 1 5911
subst 8163 128 6322 8265 8165
subst 8146 8259 8172 8264 8266
subst 8146 8172 8170 8258 8267
subst 8171 8144 8170 8268 8165
+ 8168 8177
+ 790 142
+ 8271 8179
= 8272 1
+ 64 127
+ 1 8274
+ 995 8275
+ 865 142
+ 5 8277
+ 790 8278
= 8279 1
+ 995 8274
+ 1 8281
+ 790 8277
+ 5 8283
= 8284 8
+ 790 8107
+ 865 962
= 8286 8287
+ 3200 8
+ 3200 1
+ 5 8290
= 8289 8291
all 8292
spec 34 995 981
spec 8293 64 8294
spec 8288 127 8295
refl 8282
law 8297
subst 8285 8281 8169 8296 8298
+ 790 8
+ 5 962
= 8300 8301
spec 8293 1 8294
spec 8302 8274 8303
subst 8280 8282 8170 8299 8304
+ 127 8177
+ 995 8306
+ 142 8179
+ 790 8308
= 8309 962
= 8308 1
+ 127 64
+ 1 8312
+ 142 865
+ 5 8314
= 8315 8
spec 5910 64 5911
refl 8313
law 8318
subst 8316 8312 8274 8317 8319
+ 142 8
+ 5 143
= 8321 8322
+ 485 8
+ 5 1261
= 8324 8325
all 8326
spec 34 127 981
spec 8327 1 8328
spec 8323 64 8329
subst 8311 8313 8275 8320 8330
refl 8307
law 8332
subst 8310 8306 8275 8331 8333
+ 8271 1
+ 790 143
= 8335 8336
+ 3200 5
+ 8338 1
= 8339 8289
all 8340
spec 23 995 981
spec 8341 127 8342
spec 8337 8177 8343
subst 8273 8307 8276 8334 8344
subst 8273 8276 8170 8305 8345
+ 8168 8096
+ 8271 8114
= 8348 8335
= 8114 1
= 8114 59
subst 8351 6 2154 7996 8119
subst 8350 8185 8177 8246 8352
refl 8347
law 8354
subst 8349 8096 8177 8353 8355
= 8142 8128
= 8141 1
= 8141 521
subst 8359 6 2154 7996 8159
subst 8358 8186 8168 8225 8360
refl 8125
law 8362
subst 8357 8062 8168 8361 8363
subst 8143 8347 8270 8356 8364
subst 8143 8270 8170 8346 8365
subst 8143 8170 8144 8269 8366
subst 8143 8144 8126 8167 8367
mp 8127 8140 8368
mp 8097 8124 8369
mp 8072 981 8370
intro 8371
gen 8372
mp 131 981 8373
intro 8374
dne 8375
intro 8376
intro 8377
gen 8378
gen 8379
gen 8380
mp 242 8095 8381
intro 8382
+ 5 208
= 8384 0
= 208 0
imp 8385 8386
imp 232 8387
all 8388
= 2400 0
imp 8390 5388
ind 232
mp 8391 8392 5404
= 9 0
nz 8
law 8395
s 18
= 8397 1
+ 17 6
= 1 8399
addS 5 1
law 8401
refl 8384
law 8403
subst 8400 8384 9 8402 8404
subst 8398 8384 0 981 8405
mp 8394 8396 8406
intro 8407
dne 8408
intro 8409
intro 8410
gen 8411
mp 8389 8393 8412
gen 8413
mp 234 8383 8414
intro 8415
= 184 17
imp 8417 89
all 8418
imp 8419 89
spec 196 5 981
spec 1960 1 1961
spec 1850 5 8422
imp 657 1848
imp 136 8424
spec 225 5 981
spec 8425 1 8426
mp 123 8427 981
mp 202 8428 981
mp 201 8423 8429
mp 219 8430 981
mp 8420 8421 8431
intro 8432
dne 8433
intro 8434
intro 8435
gen 8436
gen 8437
mp 230 8416 8438
intro 8439
mp 207 7564 981
spec 275 1 981
+ 272 5
= 8443 1
= 1 148
refl 150
law 8446
subst 8445 150 17 981 8447
subst 373 17 150 8448 2919
= 8443 143
+ 51 6322
+ 127 208
+ 142 6
= 1 8453
= 8453 1
+ 127 290
+ 142 2154
= 8457 1
+ 51 128
+ 51 6668
= 8460 290
refl 8459
law 8462
subst 8461 128 6322 8265 8463
+ 142 290
+ 51 143
= 8465 8466
spec 8327 51 8328
spec 8467 1 8468
subst 8458 8459 8451 8464 8469
= 8453 143
refl 8452
law 8472
subst 8471 208 290 8033 8473
subst 8455 8456 8451 8470 8474
subst 8454 8452 8451 8475 8473
+ 51 127
+ 8477 1
+ 2129 5
= 8479 1
+ 2129 1
= 8481 8466
+ 2154 1
= 8483 1675
all 8484
spec 23 51 981
spec 8485 127 8486
spec 8482 1 8487
subst 8480 8459 8451 8464 8488
= 8443 13
= 272 1
spec 5910 51 5911
= 1 2166
= 2166 1
s 4258
= 2175 208
refl 8495
law 8497
subst 8496 4258 127 4260 8498
addS 127 0
law 8500
subst 8494 8495 262 8499 8501
refl 7948
law 8503
subst 8493 7948 262 8502 8504
subst 8491 7948 8477 8492 8505
refl 263
law 8507
subst 8490 262 8477 8506 8508
subst 8444 8478 8451 8489 8509
subst 8444 8451 8452 8476 8510
subst 8450 208 5 7242 8511
subst 8444 150 17 8449 8512
mp 264 8442 8513
intro 8514
mp 277 981 8515
intro 8516
gen 8517
mp 211 8441 8518
intro 8519
dne 8520
mp 267 981 8521
intro 8522
= 127 128
= 1 4258
add0 17
law 8526
refl 7984
law 8528
subst 8525 7984 17 8527 8529
subst 8524 0 1 2811 8530
subst 4516 25 5 981 8531
mp 37 981 8532
intro 8533
dne 8534
mp 267 981 8535
intro 8536
mp 207 8523 8537
intro 8538
dne 8539
mp 267 981 8540
intro 8541
gen 8542
mp 122 981 8543
intro 8544
dne 8545
intro 8546
intro 8547
gen 8548
gen 8549
mp 226 8440 8550
intro 8551
imp 201 89
= 8 183
imp 8554 89
all 8555
imp 8556 89
imp 8553 8557
all 8558
imp 221 8559
all 8560
imp 112 89
imp 8562 312
all 8563
ind 221
mp 112 981 2024
intro 8566
dne 8567
intro 8568
gen 8569
mp 8564 8565 8570
= 8 272
imp 8572 89
all 8573
imp 8574 89
spec 189 17 1860
spec 8057 1 981
imp 1304 1300
spec 190 17 981
spec 8578 1 8579
mp 136 8580 981
subst 1957 208 5 7242 8581
mp 267 981 8582
intro 8583
mp 6994 8577 8584
mp 2848 8576 8585
subst 8575 208 5 7242 8586
mp 3776 981 8587
intro 8588
gen 8589
mp 211 8441 8590
intro 8591
dne 8592
mp 8557 981 8593
intro 8594
= 8 262
imp 8596 89
all 8597
imp 8598 89
spec 112 6 981
subst 8599 0 1 2811 8600
mp 8557 981 8601
intro 8602
mp 207 8595 8603
intro 8604
dne 8605
intro 8606
gen 8607
intro 8608
gen 8609
mp 8561 8571 8610
mp 222 8552 8611
intro 8612
imp 8386 89
= 6 208
imp 8615 89
all 8616
imp 8617 89
imp 8614 8618
imp 213 8619
all 8620
imp 5388 89
= 0 208
imp 8623 89
all 8624
imp 8625 89
imp 8622 8626
ind 213
mp 5388 981 2027
intro 8629
dne 8630
intro 8631
mp 8627 8628 8632
= 208 208
spec 8616 1 981
refl 208
law 8636
mp 8634 8635 8637
intro 8638
intro 8639
intro 8640
gen 8641
mp 8621 8633 8642
mp 214 8613 8643
intro 8644
mp 201 8423 981
spec 125 1 981
spec 124 5 8647
subst 398 5 1 981 1992
mp 1603 8648 8649
mp 219 8646 8650
mp 8420 8421 8651
intro 8652
intro 8653
gen 8654
gen 8655
mp 205 8645 8656
intro 8657
nz 1
law 8659
= 8384 5827
+ 1 6
= 8662 2400
= 6 0
imp 8663 8664
+ 1 183
= 8666 13
= 183 5
imp 8667 8668
all 8669
spec 46 208 981
spec 8670 0 8671
spec 8665 5 8672
= 8399 1
+ 183 5
= 8675 1
= 1 7984
refl 5827
law 8678
subst 8677 5827 5 5829 8679
subst 8676 5 5827 8680 981
+ 51 13
= 1 8675
+ 8174 5
= 8684 1
+ 51 18
= 8686 290
refl 1675
law 8688
subst 8687 8 13 6765 8689
+ 8174 1
+ 51 25
= 8691 8692
spec 8485 5 8486
spec 8693 1 8694
subst 8685 1675 8682 8690 8695
= 8675 13
refl 7
law 8698
subst 8697 6 2154 7996 8699
subst 8676 8483 8682 8696 8700
subst 8683 7 8682 8701 8699
+ 17 2154
= 8703 1
+ 17 290
= 8705 8692
+ 127 8
+ 5 128
= 8707 8708
all 8709
spec 34 5 981
spec 8710 51 8711
spec 8706 1 8712
subst 8704 1675 8682 8690 8713
= 8399 25
subst 8715 208 290 8033 8404
subst 8674 1674 8682 8714 8716
subst 8674 8682 7 8702 8717
subst 8674 7 5827 8681 8718
mp 8661 8673 8719
mp 8386 8660 8720
mp 89 981 8721
intro 8722
gen 8723
mp 194 981 8724
intro 8725
dne 8726
intro 8727
gen 8728
mp 197 8658 8729
intro 8730
spec 4778 1 981
= 7757 208
= 1 150
refl 25
law 8735
subst 8734 25 5 981 8736
subst 398 5 25 8737 1992
= 7757 1
+ 51 42
s 25
= 1 7758
= 7758 1
+ 42 51
+ 6287 51
= 8745 1
+ 1 8174
spec 1676 17 1678
+ 1 7924
+ 5 7948
= 8750 8
spec 6323 51 6324
refl 8749
law 8753
subst 8751 7924 8174 8752 8754
+ 6287 1
= 8756 8708
spec 22 17 1696
spec 8757 51 8758
subst 8746 8749 8747 8755 8759
subst 8746 8747 8740 8748 8760
s 42
= 1 8745
+ 42 0
s 8764
+ 6287 0
s 8766
= 8767 208
add0 42
law 8769
refl 8765
law 8771
subst 8768 8764 42 8770 8772
addS 42 0
law 8774
subst 8746 8765 8762 8773 8775
refl 8744
law 8777
subst 8763 8744 8762 8776 8778
= 7758 208
refl 8741
law 8781
subst 8780 25 42 6325 8782
subst 8743 8762 8744 8779 8783
subst 8743 8744 8740 8761 8784
subst 8742 8741 8740 8785 8782
+ 8477 5
= 8787 1
+ 51 150
= 8789 290
refl 8692
law 8791
subst 8790 25 42 6325 8792
= 8478 8459
spec 8485 17 8486
spec 8794 1 8795
subst 8788 8692 8740 8793 8796
= 7757 13
= 262 1
= 1 7948
= 7948 1
= 8495 208
refl 7985
law 8803
subst 8802 7984 17 8527 8804
addS 17 0
law 8806
subst 8801 7985 183 8805 8807
refl 7924
law 8809
subst 8800 7924 183 8808 8810
subst 8799 7924 8174 8752 8811
refl 184
law 8813
subst 8798 183 8174 8812 8814
subst 8739 8691 8740 8797 8815
subst 8739 8740 8741 8786 8816
subst 8733 25 5 8738 8817
mp 185 8732 8818
intro 8819
mp 4780 981 8820
intro 8821
gen 8822
mp 122 981 8823
intro 8824
dne 8825
intro 8826
gen 8827
gen 8828
mp 191 8731 8829
intro 8830
spec 145 1 981
+ 128 5
= 8833 18
= 6797 128
= 6668 127
imp 8835 8836
= 1042 8
= 1041 5
imp 8838 8839
all 8840
spec 40 128 981
spec 8841 17 8842
spec 8837 5 8843
+ 6668 17
= 8845 1
+ 1 6287
+ 148 5
= 1 8848
= 8848 1
+ 6587 5
= 8851 1
+ 5 6322
spec 8710 1 8711
spec 32 127 8854
+ 17 6668
= 8856 25
refl 8708
law 8858
subst 8857 128 6322 8265 8859
+ 6587 1
+ 17 143
= 8861 8862
= 174 8707
all 8864
spec 23 5 981
spec 8865 127 8866
spec 8863 1 8867
subst 8852 8708 8853 8860 8868
subst 8852 8853 8847 8855 8869
= 8848 13
refl 174
law 8872
subst 8871 150 6287 6612 8873
subst 8850 8756 8847 8870 8874
subst 8849 174 8847 8875 8873
+ 6322 5
+ 8173 17
= 8878 1
+ 1 150
+ 5 148
= 8881 8
refl 8880
law 8883
subst 8882 150 6287 6612 8884
+ 8173 1
= 8886 8322
spec 22 127 1696
spec 8887 5 8888
subst 8879 8880 8847 8885 8889
= 8845 42
refl 8833
law 8892
subst 8891 128 6322 8265 8893
subst 8846 8877 8847 8890 8894
subst 8846 8847 174 8876 8895
subst 8846 174 18 981 8896
mp 8834 8844 8897
mp 129 8832 8898
intro 8899
mp 147 981 8900
intro 8901
gen 8902
mp 177 981 8903
intro 8904
dne 8905
intro 8906
gen 8907
gen 8908
gen 8909
mp 182 8831 8910
intro 8911
+ 3498 1
= 8913 161
imp 8914 89
all 8915
imp 8916 89
* 771 142
+ 8918 1
= 8919 3498
imp 8920 89
all 8921
imp 8922 89
+ 995 521
+ 3498 8924
= 8925 161
spec 8921 8924 981
+ 790 64
+ 8918 8928
= 8929 2394
= 1 1279
refl 1806
law 8932
subst 8931 1806 142 981 8933
subst 2066 142 1806 8934 4906
* 1279 5
+ 790 8936
+ 8918 8937
* 1279 1
= 8938 8939
= 1 6668
refl 128
law 8942
subst 8941 128 17 981 8943
subst 373 17 128 8944 2919
= 8938 1
+ 995 3200
+ 1721 8947
+ 64 8948
* 1806 128
* 1279 6668
= 1 8951
= 8951 1
+ 5 485
* 8954 6322
+ 17 771
* 8956 8173
= 8957 1
+ 64 995
+ 1721 3200
+ 8959 8960
+ 865 790
+ 6040 3210
+ 8962 8963
= 8964 1
+ 995 8960
+ 64 8966
+ 790 8963
+ 865 8968
= 8969 8107
+ 6040 1
+ 790 8971
+ 6040 962
= 8972 8973
spec 8293 1721 8294
spec 8974 3200 8975
refl 8967
law 8977
subst 8970 8966 8948 8976 8978
+ 8962 1
= 8980 8287
+ 795 5
+ 8982 1
+ 795 8
= 8983 8984
all 8985
spec 23 64 981
spec 8986 995 8987
spec 8981 8960 8988
subst 8965 8967 8949 8979 8989
* 5 6322
* 485 6322
+ 8991 8992
* 17 8173
* 771 8173
+ 8994 8995
= 8996 1
+ 8959 8992
+ 8962 8995
= 8999 8980
= 8995 1
+ 488 3498
+ 1037 8918
= 9003 1
+ 1721 3498
+ 6040 8918
= 9006 8971
= 2063 5928
spec 66 485 981
spec 9008 127 9009
refl 9005
law 9011
subst 9007 3498 3200 9010 9012
+ 1 8918
= 9003 9014
spec 9008 1 9009
refl 9002
law 9017
subst 9015 488 1721 9016 9018
subst 9004 9005 8960 9013 9019
* 771 8
+ 1037 2063
= 9021 9022
spec 7046 1 7047
spec 9023 127 9024
subst 9001 9002 8960 9020 9025
refl 8998
law 9027
subst 9000 8992 8960 9026 9028
+ 1 8995
= 8996 9030
= 8994 1
+ 59 995
+ 69 790
+ 1 790
= 9034 9035
refl 9033
law 9037
subst 9036 59 64 2041 9038
* 127 8
+ 163 379
= 9040 9041
all 9042
spec 74 5 981
spec 9043 1 9044
spec 72 127 9045
subst 9032 9033 8959 9039 9046
refl 8993
law 9048
subst 9031 8991 8959 9047 9049
subst 8997 8998 8961 9029 9050
* 8956 1
+ 70 2063
= 9052 9053
* 150 1
+ 379 59
= 9055 9056
all 9057
spec 80 5 981
spec 9058 485 9059
spec 9054 6322 9060
subst 8958 8993 8961 9051 9061
subst 8958 8961 8949 8990 9062
* 8954 128
* 8956 6668
= 9065 9052
refl 9064
law 9067
subst 9066 128 6322 8265 9068
* 1 6668
= 8951 9070
spec 6394 5 6395
refl 8950
law 9073
subst 9071 1806 8954 9072 9074
subst 8953 9064 8955 9069 9075
subst 8953 8955 8949 9063 9076
subst 8952 8950 8949 9077 9074
+ 1721 995
+ 64 9079
+ 3200 9080
+ 6040 790
+ 865 9082
+ 3210 9083
= 9084 1
+ 3200 9079
+ 64 9086
+ 3210 9082
+ 865 9088
= 9089 8107
= 9088 1
+ 3200 995
+ 1721 9092
+ 3210 790
+ 6040 9094
= 9095 8971
+ 3210 1
+ 1 3210
= 9097 9098
spec 15 3200 981
spec 9099 995 9100
refl 9093
law 9102
subst 9096 9092 8947 9101 9103
+ 3210 8971
+ 6040 9097
= 9105 9106
+ 3315 8
+ 3315 1
+ 5 9109
= 9108 9110
all 9111
spec 34 3200 981
spec 9112 1721 9113
spec 9107 995 9114
subst 9091 9093 8948 9104 9115
refl 9087
law 9117
subst 9090 9086 8948 9116 9118
+ 3210 8107
+ 865 9097
= 9120 9121
spec 9112 64 9113
spec 9122 9079 9123
subst 9085 9087 8949 9119 9124
* 1806 1
+ 995 9126
+ 3200 9127
+ 3210 8937
= 9129 9097
= 8937 1
+ 64 1721
+ 995 9132
+ 865 6040
+ 790 9134
= 9135 1
+ 995 1721
+ 64 9137
+ 790 6040
+ 865 9139
= 9140 8107
= 962 9035
spec 15 995 981
spec 9142 1721 9143
refl 9138
law 9145
subst 9141 9137 9079 9144 9146
spec 8288 1721 8295
subst 9136 9138 9080 9147 9148
= 8937 962
= 8936 1
* 8954 1
* 8956 5
= 9153 1
+ 59 488
+ 69 1037
= 9156 1
+ 64 488
+ 865 1037
= 9159 8107
refl 9158
law 9161
subst 9160 488 1721 9016 9162
= 9156 7015
refl 9155
law 9165
subst 9164 59 64 2041 9166
subst 9157 9158 9132 9163 9167
spec 9054 1 9060
subst 9154 9155 9132 9168 9169
= 8936 64
refl 9126
law 9172
subst 9171 1806 8954 9072 9173
subst 9151 9152 9132 9170 9174
refl 9127
law 9176
subst 9150 9126 9132 9175 9177
subst 9131 9133 9080 9149 9178
refl 9128
law 9180
subst 9130 9127 9080 9179 9181
+ 1 8937
= 8938 9183
+ 3498 9127
refl 9185
law 9186
subst 9184 3498 3200 9010 9187
subst 8946 9128 9081 9182 9188
subst 8946 9081 8949 9125 9189
subst 8946 8949 8950 9078 9190
subst 8940 128 17 8945 9191
subst 8930 1806 142 8935 9192
mp 8926 8927 9193
intro 9194
mp 8923 981 9195
intro 9196
gen 9197
mp 131 981 9198
intro 9199
dne 9200
mp 8917 981 9201
intro 9202
gen 9203
mp 146 981 9204
intro 9205
dne 9206
intro 9207
intro 9208
gen 9209
gen 9210
gen 9211
gen 9212
mp 173 8912 9213
intro 9214
+ 7724 1
= 9216 148
imp 9217 89
all 9218
imp 9219 89
+ 7743 1
= 9221 7724
imp 9222 89
all 9223
imp 9224 89
+ 7724 8
= 9226 148
spec 9223 8 981
+ 7743 18
= 9229 6322
= 9229 1280
= 9229 1
+ 127 485
+ 5 9233
+ 1 9234
+ 1806 128
+ 1279 6668
= 1 9237
= 9237 1
+ 8954 6322
+ 8956 8173
= 9241 1
+ 1 9233
+ 5 9243
spec 32 9233 8854
+ 485 6322
+ 5 9246
+ 771 8173
+ 17 9248
= 9249 25
= 9248 1
+ 1 7724
+ 5 7743
= 9253 8
spec 6394 127 6395
refl 9252
law 9256
subst 9254 7724 9233 9255 9257
+ 987 8
+ 5 1883
= 9259 9260
all 9261
spec 34 485 981
spec 9262 1 9263
spec 6278 127 9264
subst 9251 9252 9243 9258 9265
refl 9247
law 9267
subst 9250 9246 9243 9266 9268
+ 8956 1
+ 17 1274
= 9270 9271
spec 8865 485 8866
spec 9272 6322 9273
subst 9242 9247 9244 9269 9274
subst 9242 9244 9235 9245 9275
+ 8954 128
+ 8956 6668
= 9278 9270
refl 9277
law 9280
subst 9279 128 6322 8265 9281
+ 1 6668
= 9237 9283
refl 9236
law 9285
subst 9284 1806 8954 9072 9286
subst 9239 9277 9240 9282 9287
subst 9239 9240 9235 9276 9288
subst 9238 9236 9235 9289 9286
+ 9233 13
+ 142 771
+ 9292 6743
= 9293 1
+ 1 8954
+ 127 9295
+ 5 8956
+ 142 9297
= 9298 1
+ 127 8954
+ 1 9300
+ 142 8956
+ 5 9302
= 9303 8
+ 142 25
= 9305 8862
spec 8327 5 8328
spec 9306 485 9307
refl 9301
law 9309
subst 9304 9300 9234 9308 9310
spec 8323 8954 8329
subst 9299 9301 9235 9311 9312
+ 485 13
+ 127 9314
+ 771 6743
+ 142 9316
= 9317 143
= 9316 1
+ 1 1806
+ 5 1279
= 9321 8
refl 9320
law 9323
subst 9322 1806 8954 9072 9324
spec 6278 5 9264
subst 9319 9320 9295 9325 9326
refl 9315
law 9328
subst 9318 9314 9295 9327 9329
+ 9292 1
+ 142 1274
= 9331 9332
= 6808 8324
all 9334
spec 23 127 981
spec 9335 485 9336
spec 9333 13 9337
subst 9294 9315 9296 9330 9338
subst 9294 9296 9235 9313 9339
+ 9233 8
+ 9292 18
= 9342 9331
refl 9341
law 9344
subst 9343 8 13 6765 9345
+ 1 18
= 9229 9347
refl 9226
law 9349
subst 9348 7724 9233 9255 9350
subst 9232 9341 9291 9346 9351
subst 9232 9291 9235 9340 9352
subst 9232 9235 9236 9290 9353
subst 9231 128 17 8945 9354
subst 9230 1806 142 8935 9355
mp 9227 9228 9356
intro 9357
mp 9225 981 9358
intro 9359
gen 9360
mp 131 981 9361
intro 9362
dne 9363
mp 9220 981 9364
intro 9365
gen 9366
mp 146 981 9367
intro 9368
dne 9369
intro 9370
intro 9371
gen 9372
gen 9373
gen 9374
gen 9375
mp 160 9215 9376
intro 9377
= 8321 17
spec 4761 8 981
+ 485 18
= 9381 1
= 9381 13
= 1 1041
refl 6668
law 9385
subst 9384 6668 127 981 9386
refl 127
law 9388
subst 2057 127 6668 9387 9389
+ 1 8173
+ 1041 5
= 1 9392
= 9392 1
+ 17 485
+ 9395 5
= 9396 1
+ 5 4893
spec 32 142 8854
+ 17 1806
= 9400 25
spec 2168 1 2169
refl 8322
law 9403
subst 9401 143 4893 9402 9404
+ 9395 1
+ 17 1261
= 9406 9407
spec 8865 142 8866
spec 9408 1 9409
subst 9397 8322 9398 9405 9410
subst 9397 9398 9391 9399 9411
= 9392 13
spec 2168 5 2169
refl 6797
law 9415
subst 9413 6668 8173 9414 9416
subst 9394 8886 9391 9412 9417
subst 9393 6797 9391 9418 9416
+ 142 13
+ 485 6743
= 9421 1
+ 5 1041
= 9423 8
refl 9283
law 9425
subst 9424 6668 8173 9414 9426
spec 6279 1 6280
spec 8326 5 9428
subst 9422 9283 9391 9427 9429
= 9381 1261
refl 8321
law 9432
subst 9431 8 13 6765 9433
subst 9382 9420 9391 9430 9434
subst 9382 9391 6797 9419 9435
subst 9383 6668 127 9390 9436
subst 9382 128 17 8945 9437
mp 9379 9380 9438
intro 9439
mp 4763 981 9440
intro 9441
gen 9442
mp 131 981 9443
intro 9444
dne 9445
mp 1931 981 9446
intro 9447
gen 9448
mp 131 981 9449
intro 9450
dne 9451
intro 9452
intro 9453
gen 9454
gen 9455
gen 9456
mp 141 9378 9457
intro 9458
= 5827 1
spec 121 0 981
= 7984 1
subst 9462 5 1 981 5829
mp 9460 9461 9463
intro 9464
intro 9465
gen 9466
gen 9467
mp 126 9459 9468
intro 9469
= 7960 208
spec 115 51 981
= 1 6
subst 9473 208 290 8033 8637
subst 8021 290 208 9474 8017
mp 9471 9472 9475
intro 9476
gen 9477
mp 118 9470 9478
intro 9479
spec 110 1 981
mp 3 9481 4466
intro 9482
gen 9483
mp 113 9480 9484
intro 9485
= 2400 1
spec 105 0 981
mp 9487 9488 8025
intro 9489
gen 9490
mp 108 9486 9491
intro 9492
* 1 0
= 9494 0
spec 100 0 981
mul0 1
law 9497
mp 9495 9496 9498
intro 9499
gen 9500
mp 103 9493 9501
intro 9502
spec 95 1 981
spec 56 1 981
mp 56 9504 9505
intro 9506
gen 9507
mp 98 9503 9508
intro 9509
spec 90 51 981
mp 53 9511 8236
intro 9512
gen 9513
mp 93 9510 9514
intro 9515
* 69 208
* 17 236
= 9517 9518
imp 84 9519
all 9520
* 59 0
* 5 9494
= 9522 9523
ind 84
* 69 0
= 9526 1
= 4247 70
= 1 5390
refl 9494
law 9530
subst 9529 9494 0 9498 9531
refl 5390
law 9533
subst 9528 0 9494 9532 9534
= 1 4247
mul0 5
law 9537
subst 9536 5390 0 9538 9534
subst 2018 5390 9523 9535 9539
mul0 59
law 9541
subst 9527 0 9523 9540 9542
mp 9524 9525 9543
* 588 6
= 9545 1
+ 82 69
* 588 5
+ 9548 588
= 9549 1
+ 83 69
* 127 69
+ 9552 588
= 9553 1
+ 59 5
* 17 9555
+ 69 17
* 127 9557
= 9558 379
= 1 8147
mulS 5 1
law 9561
refl 236
law 9563
subst 9560 236 9555 9562 9564
refl 9556
law 9566
subst 9559 9555 236 9565 9567
= 1 9558
* 127 358
+ 9552 379
= 9570 9571
* 142 8
+ 519 521
= 9573 9574
all 9575
spec 74 17 981
spec 9576 59 9577
spec 9572 5 9578
subst 9569 9556 9551 9579 9567
subst 9554 9556 9518 9568 9580
+ 1 588
= 9549 9582
refl 9547
law 9584
subst 9583 82 83 981 9585
subst 9550 9551 9518 9581 9586
mulS 69 1
law 9588
subst 9546 9547 9518 9587 9589
intro 9590
gen 9591
mp 9521 9544 9592
gen 9593
gen 9594
mp 87 9516 9595
intro 9596
* 888 5
= 9598 1
* 1 18
* 5 888
= 9601 1
+ 2038 64
+ 995 865
= 9604 1
+ 70 64
+ 163 865
= 9607 4207
spec 66 1 981
spec 65 5 9609
refl 9606
law 9611
subst 9608 64 59 9610 9612
= 9604 8234
spec 65 17 9609
refl 9603
law 9616
subst 9614 2038 70 9615 9617
subst 9605 9606 77 9613 9618
* 5 128
+ 995 59
= 9620 9621
spec 73 17 8243
spec 9622 5 9623
subst 9602 9603 77 9619 9624
* 888 1
* 1 888
= 9626 9627
spec 66 18 981
spec 9628 1 9629
subst 9599 9600 77 9625 9630
gen 9631
gen 9632
gen 9633
mp 81 9597 9634
intro 9635
* 17 8384
+ 69 235
= 9637 9638
imp 72 9639
all 9640
* 5 2400
+ 59 5390
= 9642 9643
ind 72
* 17 5827
= 9646 1
+ 59 0
+ 69 0
= 9649 358
refl 9648
law 9651
subst 9650 0 5390 9539 9652
= 1 9649
add0 59
law 9655
subst 9654 9648 59 9656 9652
subst 2034 9648 9643 9653 9657
= 9646 70
refl 9642
law 9660
subst 9659 2400 1 8025 9661
subst 9647 59 9643 9658 9662
mp 9644 9645 9663
* 127 8399
= 9665 1
* 17 9
* 127 8397
= 9668 1
+ 68 17
* 127 18
+ 9671 127
= 9672 1
+ 71 17
+ 588 163
+ 9675 127
= 9676 1
+ 70 17
+ 69 9678
+ 163 127
+ 588 9680
= 9681 589
mulS 17 1
law 9683
subst 8063 235 9678 9684 8065
refl 9679
law 9686
subst 9682 9678 235 9685 9687
+ 9675 1
+ 588 4207
= 9689 9690
+ 4519 1
+ 640 8
= 9692 9693
all 9694
spec 23 69 981
spec 9695 70 9696
spec 9691 17 9697
subst 9677 9679 9638 9688 9698
= 9672 6322
refl 9670
law 9701
subst 9700 68 71 981 9702
subst 9673 9674 9638 9699 9703
mulS 17 8
law 9705
subst 9669 9670 9638 9704 9706
= 9665 379
refl 9637
law 9709
subst 9708 8384 9 8402 9710
subst 9666 9667 9638 9707 9711
intro 9712
gen 9713
mp 9641 9664 9714
gen 9715
gen 9716
mp 75 9636 9717
intro 9718
* 208 5
= 236 9720
imp 65 9721
all 9722
= 9494 48
ind 65
= 5390 1
= 1 4468
spec 49 1 981
refl 48
law 9729
subst 9727 48 0 9728 9730
subst 9726 0 48 9731 9498
mp 9724 9725 9732
= 8147 1
= 9557 1
+ 64 5
* 6 17
= 1 9737
spec 62 1 981
spec 61 5 9739
refl 9720
law 9741
subst 9738 9720 9736 9740 9742
= 9557 42
refl 9555
law 9745
subst 9744 59 64 981 9746
subst 9735 9736 9720 9743 9747
subst 9734 9555 9720 9748 9562
intro 9749
gen 9750
mp 9723 9733 9751
gen 9752
mp 67 9719 9753
intro 9754
* 6 208
+ 236 208
= 9756 9757
imp 61 9758
all 9759
+ 9494 0
= 7376 9761
ind 61
= 7380 1
+ 5390 0
= 1 9765
add0 9494
law 9767
refl 9761
law 9769
subst 9766 9761 9494 9768 9770
subst 2018 9494 9761 9771 9532
subst 9764 0 9761 9772 7384
mp 9762 9763 9773
* 183 6
= 9775 1
+ 4793 183
= 9777 1
+ 60 6
+ 69 5
+ 9780 183
= 9781 1
+ 60 5
s 9783
+ 9780 17
s 9785
= 9786 1
+ 9555 1
s 9788
+ 9557 5
s 9790
= 9791 1
+ 9555 208
+ 9557 6
= 9794 8662
refl 9793
law 9796
subst 9795 9555 236 9565 9797
= 1 9794
addS 9555 1
law 9800
subst 9799 9793 9789 9801 9797
subst 9792 9793 9757 9798 9802
= 9786 208
+ 9780 1
+ 358 5
= 9805 9806
+ 4457 1
+ 589 5
= 9808 9809
all 9810
spec 29 59 981
spec 9811 1 9812
spec 9807 5 9813
refl 9784
law 9815
subst 9804 9783 9788 9814 9816
subst 9787 9789 9757 9803 9817
addS 60 5
law 9819
subst 9782 9784 9757 9818 9820
= 9777 8666
subst 9822 58 60 981 7515
subst 9778 9779 9757 9821 9823
mulS 6 1
law 9825
subst 9776 7513 9757 9824 9826
intro 9827
gen 9828
mp 9760 9774 9829
gen 9830
mp 63 9755 9831
intro 9832
* 51 208
= 9834 208
imp 56 9835
all 9836
* 51 0
= 9838 0
ind 56
mul0 51
law 9841
mp 9839 9840 9842
* 51 6
= 9844 1
+ 55 51
* 51 5
+ 9847 51
= 9848 1
+ 55 0
s 9850
+ 9847 0
s 9852
= 9853 1
s 55
s 9847
= 9856 208
refl 9855
law 9858
subst 9857 55 1 981 9859
= 9853 208
add0 55
law 9862
refl 9851
law 9864
subst 9861 9850 55 9863 9865
subst 9854 9855 208 9860 9866
addS 55 0
law 9868
subst 9849 9851 208 9867 9869
mulS 51 1
law 9871
subst 9845 9846 208 9870 9872
intro 9873
gen 9874
mp 9837 9843 9875
mp 57 9833 9876
intro 9877
= 7665 1
+ 9494 1
+ 5390 5
= 9881 1
= 9881 13
refl 9880
law 9884
subst 9883 9494 0 9498 9885
subst 9882 2 1 4466 9886
mulS 1 0
law 9888
subst 9879 9880 1 9887 9889
gen 9890
mp 54 9878 9891
intro 9892
* 0 208
= 9894 0
imp 49 9895
all 9896
* 0 0
= 9898 0
ind 49
mul0 0
law 9901
mp 9899 9900 9902
* 0 6
= 9904 1
+ 48 0
+ 4468 0
= 9907 1
add0 48
law 9909
subst 9908 48 0 981 9910
mulS 0 1
law 9912
subst 9905 9906 0 9911 9913
intro 9914
gen 9915
mp 9897 9903 9916
mp 50 9893 9917
intro 9918
= 128 25
imp 9920 8072
= 143 8
imp 9922 4533
all 9923
spec 40 17 981
spec 9924 5 9925
spec 9921 1 9926
= 150 1
= 6287 1
spec 14 5 8016
subst 9929 13 8 9930 981
subst 9928 42 8 9931 6325
mp 36 9927 9932
intro 9933
gen 9934
gen 9935
gen 9936
mp 47 9919 9937
intro 9938
+ 17 208
= 9940 8384
imp 9941 37
imp 38 9942
all 9943
= 5827 2400
imp 9945 119
ind 38
subst 9462 2400 1 8025 981
subst 656 5827 1 9948 8680
intro 9949
mp 9946 9947 9950
= 8741 9
inj 25 8
law 9953
+ 127 6
= 9955 1
subst 9956 8384 9 8402 981
= 1 9955
addS 17 1
law 9959
refl 9940
law 9961
subst 9958 9940 8741 9960 9962
subst 8743 9940 9 9957 9963
mp 9952 9954 9964
mp 36 981 9965
intro 9966
intro 9967
gen 9968
mp 9944 9951 9969
gen 9970
gen 9971
mp 41 9939 9972
intro 9973
+ 127 18
= 9975 1
+ 888 5
= 9977 1
+ 6743 1
+ 6861 1
+ 17 128
= 9980 9981
spec 8865 17 8866
spec 9982 1 9983
= 9977 13
spec 6323 5 6324
refl 19
law 9987
subst 9985 18 6743 9986 9988
subst 9978 9979 31 9984 9989
= 1 9977
+ 127 25
= 889 9992
= 6797 8321
all 9994
spec 23 17 981
spec 9995 5 9996
spec 9993 1 9997
subst 9991 19 20 9998 9988
subst 9976 19 31 9990 9999
gen 10000
gen 10001
gen 10002
mp 35 9974 10003
intro 10004
+ 17 13
+ 150 17
= 1 10007
spec 9995 1 9996
spec 8864 5 10009
refl 26
law 10011
subst 10008 26 10006 10010 10012
= 9975 128
refl 20
law 10015
subst 10014 8 13 6765 10016
subst 9976 10006 26 10013 10017
subst 9978 20 26 10018 9998
gen 10019
gen 10020
gen 10021
mp 30 10005 10022
intro 10023
+ 18 208
+ 17 8384
= 10025 10026
imp 21 10027
all 10028
+ 8 0
+ 5 2400
= 10030 10031
ind 21
+ 18 0
= 10034 1
= 18 25
= 1 5827
refl 2400
law 10038
subst 10037 2400 1 8025 10039
refl 8
law 10041
subst 10036 1 2400 10040 10042
add0 8
law 10044
subst 10035 8 10031 10043 10045
mp 10032 10033 10046
+ 888 6
= 10048 1
s 19
s 9977
= 10051 1
s 20
s 9975
= 10054 1
+ 17 9
+ 127 8397
= 10057 128
refl 10056
law 10059
subst 10058 9 8384 8405 10060
= 1 10057
addS 17 8
law 10063
subst 10062 10056 10053 10064 10060
subst 10055 10056 10026 10061 10065
= 10051 208
refl 10050
law 10068
subst 10067 19 20 981 10069
subst 10052 10053 10026 10066 10070
addS 18 1
law 10072
subst 10049 10050 10026 10071 10073
intro 10074
gen 10075
mp 10029 10047 10076
gen 10077
gen 10078
mp 24 10024 10079
intro 10080
+ 208 5
= 8384 10082
imp 14 10083
all 10084
= 2400 2
ind 14
= 1 6798
refl 2
law 10089
subst 10088 2 1 4466 10090
subst 9460 1 2 10091 8025
mp 10086 10087 10092
s 13
+ 6 17
= 1 10095
spec 11 1 981
spec 10 5 10097
refl 10082
law 10099
subst 10096 10082 10094 10098 10100
= 8397 208
refl 9
law 10103
subst 10102 8 13 981 10104
subst 8398 10094 10082 10101 10105
subst 8674 9 10082 10106 8402
intro 10107
gen 10108
mp 10085 10093 10109
gen 10110
mp 16 10081 10111
intro 10112
+ 6 208
s 8384
= 10114 10115
imp 10 10116
all 10117
+ 208 0
= 10119 8022
ind 10
+ 6 0
= 10122 1
subst 8615 1 2400 10040 8637
add0 208
law 10125
subst 10123 208 8022 10124 10126
mp 10120 10121 10127
+ 183 6
= 10129 1
s 7
s 8675
= 10132 1
s 9
s 8397
= 10135 208
refl 10134
law 10137
subst 10136 9 8384 8405 10138
= 10132 208
refl 10131
law 10141
subst 10140 7 9 981 10142
subst 10133 10134 10115 10139 10143
addS 6 1
law 10145
subst 10130 10131 10115 10144 10146
intro 10147
gen 10148
mp 10118 10128 10149
gen 10150
mp 12 10113 10151
intro 10152
+ 0 208
= 10154 208
imp 3 10155
all 10156
+ 0 0
= 10158 0
ind 3
add0 0
law 10161
mp 10159 10160 10162
+ 0 6
= 10164 1
s 2
s 6798
= 10167 208
refl 10166
law 10169
subst 10168 2 1 981 10170
addS 0 1
law 10172
subst 10165 10166 208 10171 10173
intro 10174
gen 10175
mp 10157 10163 10176
mp 4 10153 10177"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, ((((Nat.succ (n5 * n4)) + n6) = n1) → False)) → False) → ((((((n0 * n4) + n5) = (n3 * n1)) → ((∀ n6 : Nat, ((((n3 + n4) + n6) = n2) → False)) → False)) → (((((((n3 * n1) + n5) = (n0 * n4)) → ((∀ n6 : Nat, ((((n3 + n4) + n6) = n2) → False)) → False)) → (((n5 = ((n0 * n4) + (n3 * n1))) → ((∀ n6 : Nat, ((((n3 + n4) + n6) = n2) → False)) → False)) → False)) → False) → False)) → False))))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∃ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n3)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n4)) + n6) = n1)) → (((((n0 * n4) + n5) = (n3 * n1)) → (∃ n6 : Nat, (((n3 + n4) + n6) = n2))) ∧ (((((n3 * n1) + n5) = (n0 * n4)) → (∃ n6 : Nat, (((n3 + n4) + n6) = n2))) ∧ ((n5 = ((n0 * n4) + (n3 * n1))) → (∃ n6 : Nat, (((n3 + n4) + n6) = n2)))))))))))))))) :=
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
