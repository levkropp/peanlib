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
v n3
+ 0 1
s 2
v n0
+ 3 4
v n4
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n8
v n1
+ 13 14
+ 15 4
v n7
v n2
+ 17 18
= 16 19
imp 20 9
all 21
imp 22 9
v n5
+ 18 24
s 25
+ 26 4
v n6
+ 14 28
= 27 29
imp 30 9
all 31
imp 32 9
imp 33 9
imp 23 34
imp 35 9
* 6 14
* 24 4
+ 37 38
+ 1 39
* 24 14
* 6 4
+ 41 42
+ 18 43
= 40 44
imp 45 9
all 46
imp 47 9
imp 48 9
all 49
imp 50 9
imp 51 9
imp 36 52
imp 53 9
v n10
* 24 18
* 28 14
+ 56 57
+ 55 58
+ 59 4
v n9
* 28 18
+ 62 41
+ 61 63
= 60 64
imp 65 9
all 66
imp 67 9
+ 63 17
s 69
+ 70 4
+ 58 13
= 71 72
imp 73 9
all 74
imp 75 9
imp 76 9
imp 68 77
imp 78 9
imp 79 46
imp 80 9
imp 81 9
all 82
imp 83 9
imp 84 9
all 85
imp 86 9
imp 54 87
imp 87 54
imp 89 9
imp 88 90
imp 91 9
imp 12 92
all 93
all 94
all 95
all 96
all 97
all 98
all 99
all 100"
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
= 5 1
= 25 5
imp 44 38
all 45
imp 46 38
imp 43 47
all 48
all 49
v n3
+ 51 1
= 52 17
imp 53 38
all 54
imp 55 38
= 52 5
imp 57 38
all 58
imp 59 38
imp 47 60
imp 56 61
all 62
all 63
all 64
v n4
+ 66 1
= 67 51
imp 68 38
all 69
imp 70 38
+ 66 17
+ 72 1
+ 51 5
= 73 74
imp 75 38
all 76
imp 77 38
imp 47 78
imp 71 79
all 80
all 81
all 82
all 83
+ 74 1
= 85 18
imp 86 38
all 87
imp 88 38
imp 89 56
all 90
all 91
all 92
= 52 18
v n6
+ 95 51
+ 96 1
v n5
+ 98 66
= 97 99
imp 100 38
all 101
imp 102 38
+ 95 5
+ 104 1
+ 98 17
= 105 106
imp 107 38
all 108
imp 109 38
imp 103 110
imp 94 111
all 112
all 113
all 114
all 115
all 116
all 117
s 74
+ 119 1
= 120 18
imp 121 38
all 122
imp 123 38
s 51
+ 125 1
= 126 17
imp 127 38
all 128
imp 129 38
imp 124 130
all 131
all 132
all 133
s 66
+ 135 1
= 136 51
imp 137 38
all 138
imp 139 38
s 72
+ 141 1
= 142 74
imp 143 38
all 144
imp 145 38
imp 47 146
imp 140 147
all 148
all 149
all 150
all 151
+ 66 98
s 153
+ 154 1
+ 51 95
= 155 156
imp 157 38
all 158
imp 159 38
+ 17 98
s 161
+ 162 1
+ 5 95
= 163 164
imp 165 38
all 166
imp 167 38
imp 160 168
imp 94 169
all 170
all 171
all 172
all 173
all 174
all 175
+ 5 17
+ 1 51
= 177 178
imp 94 179
all 180
all 181
all 182
all 183
v n10
* 98 17
* 95 5
+ 186 187
+ 185 188
+ 189 1
v n9
* 95 17
* 98 5
+ 192 193
+ 191 194
= 190 195
imp 196 38
all 197
imp 198 38
v n7
+ 194 200
s 201
+ 202 1
v n8
+ 188 204
= 203 205
imp 206 38
all 207
imp 208 38
imp 209 38
imp 199 210
imp 211 38
* 66 5
* 98 1
+ 213 214
+ 51 215
* 66 1
+ 193 217
+ 17 218
= 216 219
imp 220 38
imp 212 221
imp 222 38
imp 223 38
all 224
imp 225 38
imp 226 38
all 227
imp 228 38
+ 204 5
+ 230 1
+ 200 17
= 231 232
imp 233 38
all 234
imp 235 38
imp 168 38
imp 236 237
imp 238 38
all 221
imp 240 38
imp 241 38
all 242
imp 243 38
imp 244 38
imp 239 245
imp 246 38
imp 229 247
imp 247 229
hyp
v n11
* 200 5
+ 192 252
+ 251 253
+ 254 1
* 200 17
+ 256 187
+ 185 257
= 255 258
imp 259 38
all 260
imp 261 38
+ 257 204
s 263
+ 264 1
+ 253 191
= 265 266
imp 267 38
all 268
imp 269 38
imp 270 38
imp 262 271
imp 272 38
* 95 1
+ 193 274
+ 66 275
+ 187 214
+ 51 277
= 276 278
imp 279 38
imp 273 280
imp 281 38
imp 282 38
all 283
imp 284 38
imp 285 38
all 286
imp 287 38
v n12
* 204 5
+ 256 290
+ 289 291
+ 292 1
* 204 17
+ 294 252
+ 251 295
= 293 296
imp 297 38
all 298
imp 299 38
+ 295 191
s 301
+ 302 1
+ 291 185
= 303 304
imp 305 38
all 306
imp 307 38
imp 308 38
imp 300 309
imp 310 38
* 200 1
+ 187 312
+ 98 313
+ 252 274
+ 66 315
= 314 316
imp 317 38
imp 311 318
imp 319 38
imp 320 38
all 321
imp 322 38
imp 323 38
all 324
imp 325 38
* 95 51
+ 327 252
+ 251 328
+ 329 1
* 200 51
+ 331 187
+ 185 332
= 330 333
imp 334 38
all 335
imp 336 38
+ 332 204
s 338
+ 339 1
+ 328 191
= 340 341
imp 342 38
all 343
imp 344 38
imp 345 38
imp 337 346
imp 347 38
+ 186 274
+ 66 349
+ 192 214
+ 51 351
= 350 352
imp 353 38
imp 348 354
imp 355 38
imp 356 38
all 357
imp 358 38
spec 324 5 250
spec 357 1 250
+ 185 51
+ 362 1
+ 191 66
= 363 364
imp 365 38
all 366
imp 367 38
+ 51 194
= 67 369
+ 251 66
+ 371 1
+ 185 98
= 372 373
imp 374 38
all 375
imp 376 38
+ 251 5
+ 378 1
+ 331 192
+ 185 380
= 379 381
imp 382 38
all 383
imp 384 38
imp 377 385
imp 370 386
+ 98 1
+ 66 5
= 388 389
+ 289 98
+ 391 1
+ 251 95
= 392 393
imp 394 38
all 395
imp 396 38
+ 289 5
+ 398 1
+ 251 17
= 399 400
imp 401 38
all 402
imp 403 38
imp 397 404
imp 390 405
all 406
+ 95 1
= 408 18
v n13
+ 410 51
+ 411 1
+ 289 200
= 412 413
imp 414 38
all 415
imp 416 38
+ 410 5
+ 418 1
+ 289 17
= 419 420
imp 421 38
all 422
imp 423 38
imp 417 424
imp 409 425
all 426
all 427
v n14
+ 429 51
+ 430 1
+ 410 66
= 431 432
imp 433 38
all 434
imp 435 38
+ 429 5
+ 437 1
+ 410 17
= 438 439
imp 440 38
all 441
imp 442 38
imp 436 443
imp 94 444
all 445
all 446
all 447
v n15
+ 449 51
+ 450 1
= 451 99
imp 452 38
all 453
imp 454 38
+ 449 5
+ 456 1
= 457 106
imp 458 38
all 459
imp 460 38
imp 455 461
imp 94 462
all 463
all 464
all 465
all 466
spec 117 191 250
spec 467 204 468
spec 448 51 469
spec 428 17 470
spec 407 218 471
spec 387 215 472
mp 220 473 250
mp 368 474 250
mp 199 250 475
+ 66 200
s 477
+ 478 1
+ 51 204
= 479 480
imp 481 38
all 482
imp 483 38
+ 98 204
s 485
+ 486 1
+ 66 191
= 487 488
imp 489 38
all 490
imp 491 38
+ 380 204
s 493
+ 494 1
+ 5 191
= 495 496
imp 497 38
all 498
imp 499 38
imp 492 500
imp 370 501
+ 95 191
s 503
+ 504 1
+ 98 185
= 505 506
imp 507 38
all 508
imp 509 38
+ 17 191
s 511
+ 512 1
+ 5 185
= 513 514
imp 515 38
all 516
imp 517 38
imp 510 518
imp 390 519
all 520
+ 200 185
s 522
+ 523 1
+ 51 251
= 524 525
imp 526 38
all 527
imp 528 38
+ 17 185
s 530
+ 531 1
+ 5 251
= 532 533
imp 534 38
all 535
imp 536 38
imp 529 537
imp 409 538
all 539
all 540
+ 66 251
s 542
+ 543 1
+ 51 289
= 544 545
imp 546 38
all 547
imp 548 38
+ 17 251
s 550
+ 551 1
+ 5 289
= 552 553
imp 554 38
all 555
imp 556 38
imp 549 557
imp 94 558
all 559
all 560
all 561
+ 51 410
= 155 563
imp 564 38
all 565
imp 566 38
+ 5 410
= 163 568
imp 569 38
all 570
imp 571 38
imp 567 572
imp 94 573
all 574
all 575
all 576
all 577
spec 175 200 250
spec 578 95 579
spec 562 51 580
spec 541 17 581
spec 521 218 582
spec 502 215 583
mp 220 584 250
mp 484 585 250
mp 209 476 586
intro 587
mp 212 250 588
mp 220 589 250
intro 590
mp 223 361 591
intro 592
mp 359 360 593
intro 594
mp 326 250 595
intro 596
gen 597
mp 240 250 598
intro 599
dne 600
mp 288 250 601
intro 602
gen 603
mp 243 250 604
intro 605
dne 606
intro 607
mp 168 250 250
intro 609
intro 610
mp 238 250 611
intro 612
dne 613
mp 168 608 614
intro 615
mp 236 250 250
intro 617
intro 618
mp 238 250 619
intro 620
dne 621
mp 236 616 622
intro 623
mp 239 624 250
intro 625
mp 244 250 250
intro 627
intro 628
mp 246 250 629
intro 630
dne 631
mp 244 626 632
intro 633
mp 239 250 250
intro 635
intro 636
mp 246 250 637
intro 638
dne 639
mp 239 634 640
intro 641
mp 247 642 250
intro 643
mp 249 250 644
+ 191 17
+ 646 1
+ 204 51
= 647 648
imp 649 38
all 650
imp 651 38
s 156
+ 653 1
+ 17 200
= 654 655
imp 656 38
all 657
imp 658 38
imp 659 38
imp 652 660
imp 661 38
all 280
imp 663 38
imp 664 38
all 665
imp 666 38
imp 667 38
imp 662 668
imp 669 38
imp 484 38
imp 368 671
imp 672 38
all 318
imp 674 38
imp 675 38
all 676
imp 677 38
imp 678 38
imp 673 679
imp 680 38
+ 218 17
+ 215 51
= 682 683
+ 194 1
+ 188 66
= 685 686
+ 327 256
+ 251 688
+ 689 1
= 690 381
imp 691 38
all 692
imp 693 38
= 379 373
imp 695 38
all 696
imp 697 38
imp 694 698
imp 687 699
+ 380 1
+ 688 5
= 701 702
* 200 66
* 204 51
+ 704 705
+ 289 706
+ 707 1
* 204 66
+ 709 331
+ 251 710
= 708 711
imp 712 38
all 713
imp 714 38
imp 715 404
imp 703 716
all 717
+ 710 1
= 719 18
* 191 98
+ 721 709
+ 289 722
= 412 723
imp 724 38
all 725
imp 726 38
imp 727 424
imp 720 728
all 729
all 730
spec 448 218 469
spec 731 215 732
spec 718 51 733
spec 700 17 734
+ 194 51
+ 1 66
= 736 737
imp 370 738
+ 5 66
+ 1 98
= 740 741
imp 390 742
all 743
+ 1 95
= 177 745
imp 409 746
all 747
all 748
spec 183 51 250
spec 749 17 750
spec 744 218 751
spec 739 215 752
mp 220 753 250
mp 684 735 754
mp 199 755 250
mp 368 250 756
+ 688 191
= 495 758
imp 759 38
all 760
imp 761 38
= 487 496
imp 763 38
all 764
imp 765 38
imp 762 766
imp 687 767
+ 710 191
s 769
+ 770 1
+ 706 185
= 771 772
imp 773 38
all 774
imp 775 38
imp 776 518
imp 703 777
all 778
+ 722 185
s 780
+ 781 1
= 782 525
imp 783 38
all 784
imp 785 38
imp 786 537
imp 720 787
all 788
all 789
spec 562 218 580
spec 790 215 791
spec 779 51 792
spec 768 17 793
mp 684 794 754
mp 209 795 250
mp 484 757 796
intro 797
mp 673 250 798
all 354
imp 800 38
spec 676 5 250
spec 354 1 250
mp 220 803 250
intro 804
mp 801 802 805
intro 806
mp 678 799 807
intro 808
intro 809
mp 209 250 250
intro 811
intro 812
mp 211 250 813
intro 814
dne 815
mp 209 810 816
intro 817
mp 199 250 250
intro 819
intro 820
mp 211 250 821
intro 822
dne 823
mp 199 818 824
intro 825
mp 212 826 250
intro 827
mp 220 250 250
intro 829
intro 830
mp 222 250 831
intro 832
dne 833
mp 220 828 834
intro 835
mp 212 250 250
intro 837
intro 838
mp 222 250 839
intro 840
dne 841
mp 212 836 842
intro 843
mp 223 844 250
mp 681 250 845
intro 846
gen 847
mp 225 250 848
intro 849
dne 850
mp 670 250 851
intro 852
gen 853
mp 228 250 854
intro 855
dne 856
intro 857
mp 248 645 858
intro 859
intro 860
gen 861
gen 862
gen 863
gen 864
gen 865
gen 866
gen 867
gen 868
intro 869
+ 17 51
= 871 1
+ 51 17
= 873 1
= 67 737
spec 15 51 250
spec 875 1 876
= 1 389
refl 52
law 879
subst 878 52 18 250 880
subst 874 52 178 877 881
= 1 873
= 52 178
spec 15 17 250
spec 884 5 885
refl 18
law 887
subst 883 18 177 886 888
subst 872 18 178 882 889
intro 890
gen 891
gen 892
gen 893
gen 894
mp 184 870 895
intro 896
+ 161 51
s 898
+ 899 1
+ 164 51
= 900 901
imp 902 38
all 903
imp 904 38
+ 156 5
s 906
+ 907 1
+ 655 5
= 908 909
imp 910 38
all 911
imp 912 38
imp 913 659
+ 477 5
s 915
+ 916 1
= 917 18
imp 918 38
all 919
imp 920 38
= 479 17
imp 922 38
all 923
imp 924 38
imp 921 925
all 926
spec 133 740 250
spec 927 741 928
spec 914 17 929
+ 153 5
s 931
+ 932 1
= 933 901
imp 934 38
all 935
imp 936 38
= 900 932
imp 938 38
all 939
imp 940 38
+ 156 66
s 942
+ 943 1
+ 98 95
+ 945 17
s 946
= 944 947
imp 948 38
all 949
imp 950 38
+ 947 1
= 952 5
imp 953 38
all 954
imp 955 38
= 944 5
imp 957 38
all 958
imp 959 38
imp 956 960
imp 951 961
+ 741 17
+ 477 98
s 964
+ 965 1
= 966 17
imp 967 38
all 968
imp 969 38
= 966 5
imp 971 38
all 972
imp 973 38
imp 47 974
imp 970 975
all 976
+ 51 66
+ 978 1
s 979
+ 740 17
s 981
spec 64 982 250
spec 977 980 983
spec 962 963 984
= 982 980
= 899 1
imp 987 960
spec 49 982 250
spec 988 980 989
s 1
= 899 991
= 898 1
+ 66 18
+ 98 873
= 995 1
+ 66 52
+ 98 389
= 998 1
+ 1 978
= 1 931
= 931 1
+ 51 737
+ 66 8
+ 5 67
= 1004 1005
+ 98 8
+ 5 388
= 1007 1008
all 1009
spec 29 51 250
spec 1010 1 1011
spec 1006 66 1012
+ 51 67
+ 98 5
+ 66 1015
= 1016 67
= 388 741
spec 15 66 250
spec 1018 1 1019
refl 1014
law 1021
subst 1017 67 737 1020 1022
+ 153 1
+ 66 388
= 1024 1025
+ 1015 1
= 1027 1007
all 1028
spec 23 51 250
spec 1029 66 1030
spec 1026 1 1031
subst 1002 1014 1003 1023 1032
subst 1002 1003 1000 1013 1033
refl 979
law 1035
subst 1001 979 1000 1034 1036
+ 66 178
+ 98 740
= 1039 1
+ 66 51
+ 1 1041
+ 5 99
= 1043 8
spec 1018 51 1019
refl 1042
law 1046
subst 1044 1041 978 1045 1047
+ 95 8
+ 5 408
= 1049 1050
all 1051
spec 29 66 250
spec 1052 1 1053
spec 1009 51 1054
subst 1040 1042 1000 1048 1055
= 998 388
refl 997
law 1058
subst 1057 52 178 877 1059
subst 999 1038 1000 1056 1060
subst 999 1000 979 1037 1061
= 995 388
refl 994
law 1064
subst 1063 18 52 881 1065
subst 996 997 979 1062 1066
+ 17 66
+ 5 1068
= 1 995
+ 66 177
+ 98 871
= 1072 1
+ 5 72
+ 98 51
+ 17 1075
= 1076 25
spec 1018 17 1019
refl 1074
law 1079
subst 1077 72 1068 1078 1080
+ 98 25
+ 17 388
= 1082 1083
spec 1052 5 1053
spec 1084 17 1085
subst 1073 1074 1069 1081 1086
subst 1063 18 177 886 1065
subst 996 1071 1069 1087 1088
subst 1070 994 1069 1089 1065
+ 161 1
= 1091 1083
+ 51 8
= 85 1093
all 1094
spec 23 5 250
spec 1095 66 1096
spec 1092 17 1097
subst 993 1074 1069 1081 1098
subst 993 1069 994 1090 1099
subst 993 994 979 1067 1100
refl 982
law 1102
subst 992 981 979 1101 1103
mp 986 990 1104
mp 941 985 1105
+ 906 1
= 1107 901
imp 1108 38
all 1109
imp 1110 38
= 933 906
imp 1112 38
all 1113
imp 1114 38
+ 477 17
= 952 1116
imp 1117 38
all 1118
imp 1119 38
+ 1116 1
= 1121 5
imp 1122 38
all 1123
imp 1124 38
imp 1125 956
imp 1120 1126
+ 95 200
+ 1128 51
s 1129
+ 1130 1
= 1131 17
imp 1132 38
all 1133
imp 1134 38
= 1131 5
imp 1136 38
all 1137
imp 1138 38
imp 47 1139
imp 1135 1140
all 1141
spec 64 980 250
spec 1142 1091 1143
spec 1127 963 1144
s 945
+ 1146 1
= 1147 477
imp 1148 38
all 1149
imp 1150 38
= 952 915
imp 1152 38
all 1153
imp 1154 38
imp 47 1155
imp 1151 1156
s 1128
+ 1158 1
= 1159 485
imp 1160 38
all 1161
imp 1162 38
+ 1128 17
s 1164
+ 1165 1
+ 485 5
= 1166 1167
imp 1168 38
all 1169
imp 1170 38
imp 47 1171
imp 1163 1172
all 1173
+ 200 204
s 1175
+ 1176 1
= 1177 51
imp 1178 38
all 1179
imp 1180 38
+ 1175 17
s 1182
+ 1183 1
= 1184 74
imp 1185 38
all 1186
imp 1187 38
imp 47 1188
imp 1181 1189
all 1190
all 1191
spec 151 978 250
spec 1192 161 1193
spec 1174 1 1194
spec 1157 1 1195
mp 160 1196 250
spec 41 1 250
mp 41 1197 1198
mp 1115 1145 1199
= 1091 963
= 906 1
imp 1202 1125
spec 49 1091 250
spec 1203 963 1204
+ 1 161
= 1 901
= 901 1
+ 1 106
+ 5 96
= 1210 8
= 408 745
spec 15 98 250
spec 1212 17 1213
refl 1209
law 1215
subst 1211 106 161 1214 1216
+ 164 1
= 1218 1050
spec 23 1 250
spec 22 98 1220
spec 1219 17 1221
subst 1208 1209 1206 1217 1222
refl 963
law 1224
subst 1207 963 1206 1223 1225
+ 17 741
+ 5 52
= 1093 1228
all 1006
spec 29 17 250
spec 1230 1 1231
spec 1229 98 1232
+ 51 104
= 1234 52
spec 1212 1 1213
refl 1083
law 1237
subst 1235 388 741 1236 1238
+ 156 1
+ 51 408
= 1240 1241
+ 389 1
= 1243 1004
all 1244
spec 23 17 250
spec 1245 98 1246
spec 1242 1 1247
subst 1202 1083 1227 1239 1248
subst 1202 1227 1206 1233 1249
subst 1202 1206 963 1226 1250
mp 1201 1205 1251
mp 1111 1200 1252
mp 937 1106 1253
mp 905 930 1254
intro 1255
intro 1256
gen 1257
gen 1258
gen 1259
gen 1260
gen 1261
gen 1262
mp 176 897 1263
intro 1264
+ 135 17
+ 1266 1
= 1267 74
imp 1268 38
all 1269
imp 1270 38
= 142 1266
imp 1272 38
all 1273
imp 1274 38
s 1075
+ 1276 1
s 98
+ 1278 51
= 1277 1279
imp 1280 38
all 1281
imp 1282 38
+ 1279 1
= 1284 5
imp 1285 38
all 1286
imp 1287 38
= 1277 5
imp 1289 38
all 1290
imp 1291 38
imp 1288 1292
imp 1283 1293
+ 95 66
s 1295
+ 1296 1
= 1297 17
imp 1298 38
all 1299
imp 1300 38
= 1297 5
imp 1302 38
all 1303
imp 1304 38
imp 47 1305
imp 1301 1306
all 1307
+ 125 5
spec 64 119 250
spec 1308 1309 1310
spec 1294 25 1311
= 119 1309
= 141 1
imp 1314 1292
spec 49 119 250
spec 1315 1309 1316
= 1 1266
s 67
= 136 1319
spec 11 51 250
spec 1320 5 1321
refl 1309
law 1323
subst 1318 1309 119 1322 1324
mp 1313 1317 1325
mp 1275 1312 1326
+ 1278 1
= 1328 66
imp 1329 38
all 1330
imp 1331 38
= 1284 389
imp 1333 38
all 1334
imp 1335 38
imp 60 1336
imp 1332 1337
s 95
+ 1339 1
= 1340 98
imp 1341 38
all 1342
imp 1343 38
+ 1339 17
+ 1345 1
= 1346 1015
imp 1347 38
all 1348
imp 1349 38
imp 47 1350
imp 1344 1351
all 1352
s 200
+ 1354 1
= 1355 51
imp 1356 38
all 1357
imp 1358 38
+ 1354 17
+ 1360 1
= 1361 74
imp 1362 38
all 1363
imp 1364 38
imp 47 1365
imp 1359 1366
all 1367
all 1368
spec 83 125 250
spec 1369 17 1370
spec 1353 5 1371
spec 1338 1 1372
mp 140 1373 250
mp 47 1374 250
mp 1271 1327 1375
intro 1376
intro 1377
gen 1378
gen 1379
gen 1380
gen 1381
mp 152 1265 1382
intro 1383
+ 1309 1
= 1385 18
imp 1386 38
all 1387
imp 1388 38
+ 135 5
+ 1390 1
= 1391 74
imp 1392 38
all 1393
imp 1394 38
imp 1395 140
+ 1278 5
+ 1397 1
= 1398 18
imp 1399 38
all 1400
imp 1401 38
= 1328 17
imp 1403 38
all 1404
imp 1405 38
imp 1402 1406
all 1407
s 17
spec 92 1409 250
spec 1408 5 1410
spec 1396 1 1411
= 1385 119
imp 1413 38
all 1414
imp 1415 38
= 1267 141
imp 1417 38
all 1418
imp 1419 38
= 142 5
imp 1421 38
all 1422
imp 1423 38
= 1267 5
imp 1425 38
all 1426
imp 1427 38
imp 1424 1428
imp 1420 1429
= 1284 17
imp 1431 38
all 1432
imp 1433 38
imp 47 1288
imp 1434 1435
all 1436
s 25
+ 1409 1
spec 64 1439 250
spec 1437 1438 1440
spec 1430 8 1441
= 1439 1438
= 1309 1
imp 1444 1428
spec 49 1439 250
spec 1445 1438 1446
s 52
= 126 1448
spec 11 17 250
spec 1449 1 1450
mp 1443 1447 1451
mp 1416 1442 1452
mp 124 1453 250
mp 1389 1412 1454
intro 1455
gen 1456
gen 1457
gen 1458
mp 134 1384 1459
intro 1460
+ 104 51
+ 1462 1
+ 106 51
= 1463 1464
imp 1465 38
all 1466
imp 1467 38
+ 232 5
+ 1469 1
+ 96 5
= 1470 1471
imp 1472 38
all 1473
imp 1474 38
+ 232 1
= 1476 96
imp 1477 38
all 1478
imp 1479 38
imp 1475 1480
+ 648 5
+ 1482 1
= 1483 18
imp 1484 38
all 1485
imp 1486 38
+ 648 1
= 1488 17
imp 1489 38
all 1490
imp 1491 38
imp 1487 1492
all 1493
spec 92 388 250
spec 1494 389 1495
spec 1481 17 1496
+ 1471 1
= 1498 1464
imp 1499 38
all 1500
imp 1501 38
= 1463 1471
imp 1503 38
all 1504
imp 1505 38
+ 232 66
+ 1507 1
+ 200 66
+ 1509 17
= 1508 1510
imp 1511 38
all 1512
imp 1513 38
+ 1510 1
= 1515 5
imp 1516 38
all 1517
imp 1518 38
= 1508 5
imp 1520 38
all 1521
imp 1522 38
imp 1519 1523
imp 1514 1524
+ 389 17
+ 648 98
+ 1527 1
= 1528 17
imp 1529 38
all 1530
imp 1531 38
= 1528 5
imp 1533 38
all 1534
imp 1535 38
imp 47 1536
imp 1532 1537
all 1538
+ 106 1
+ 388 17
spec 64 1541 250
spec 1539 1540 1542
spec 1525 1526 1543
= 1541 1540
= 1462 1
imp 1546 1523
spec 49 1541 250
spec 1547 1540 1548
= 1 1471
= 1471 1
= 1471 13
refl 1540
law 1553
subst 1552 106 161 1214 1554
subst 1551 1091 1206 1250 1555
subst 1550 1540 1206 1556 1554
= 1462 178
refl 1541
law 1559
subst 1558 388 741 1236 1560
subst 1546 963 1206 1223 1561
subst 1546 1206 1540 1557 1562
mp 1545 1549 1563
mp 1506 1544 1564
+ 99 5
+ 1566 1
= 1567 1464
imp 1568 38
all 1569
imp 1570 38
= 1498 1566
imp 1572 38
all 1573
imp 1574 38
+ 95 98
+ 1576 17
= 1515 1577
imp 1578 38
all 1579
imp 1580 38
+ 1577 1
= 1582 5
imp 1583 38
all 1584
imp 1585 38
imp 1586 1519
imp 1581 1587
+ 204 98
+ 1589 51
+ 1590 1
= 1591 17
imp 1592 38
all 1593
imp 1594 38
= 1591 5
imp 1596 38
all 1597
imp 1598 38
imp 47 1599
imp 1595 1600
all 1601
+ 1041 1
spec 64 1540 250
spec 1602 1603 1604
spec 1588 1526 1605
+ 1509 1
= 1607 1576
imp 1608 38
all 1609
imp 1610 38
+ 1576 5
= 1515 1612
imp 1613 38
all 1614
imp 1615 38
imp 47 1616
imp 1611 1617
+ 1589 1
+ 200 95
= 1619 1620
imp 1621 38
all 1622
imp 1623 38
+ 1589 17
+ 1625 1
+ 1620 5
= 1626 1627
imp 1628 38
all 1629
imp 1630 38
imp 47 1631
imp 1624 1632
all 1633
+ 191 95
+ 1635 1
= 1636 51
imp 1637 38
all 1638
imp 1639 38
+ 1635 17
+ 1641 1
= 1642 74
imp 1643 38
all 1644
imp 1645 38
imp 47 1646
imp 1640 1647
all 1648
all 1649
spec 83 106 250
spec 1650 1041 1651
spec 1634 1 1652
spec 1618 1 1653
mp 103 1654 250
mp 41 1655 1198
mp 1575 1606 1656
= 1603 1526
= 1566 1
imp 1659 1586
spec 49 1603 250
spec 1660 1526 1661
= 1 1464
= 1464 1
= 1464 178
spec 1018 5 1019
refl 1526
law 1667
subst 1665 389 740 1666 1668
subst 1664 981 1069 1099 1669
subst 1663 1526 1069 1670 1668
subst 996 1069 1526 1671 1089
subst 1057 52 18 250 1059
subst 999 994 1526 1672 1673
= 1 998
subst 1675 997 1000 1061 1059
= 1566 13
refl 1603
law 1678
subst 1677 1041 978 1045 1679
subst 1659 979 1000 1034 1680
subst 1659 1000 997 1676 1681
subst 1659 997 1526 1674 1682
mp 1658 1662 1683
mp 1571 1657 1684
mp 1502 1565 1685
mp 1468 1497 1686
intro 1687
intro 1688
gen 1689
gen 1690
gen 1691
gen 1692
gen 1693
gen 1694
mp 118 1461 1695
intro 1696
spec 69 1 250
+ 52 5
= 1699 18
= 1243 52
= 389 51
imp 1701 1702
= 1540 8
= 106 5
imp 1704 1705
all 1706
spec 35 52 250
spec 1707 17 1708
spec 1703 5 1709
= 1526 1
+ 5 51
+ 1 1712
+ 72 5
= 1 1714
= 1714 1
+ 1712 1
+ 1068 5
= 1718 1
+ 5 178
all 1229
spec 29 5 250
spec 1721 1 1722
spec 27 51 1723
+ 17 389
= 1725 25
refl 1228
law 1727
subst 1726 52 178 877 1728
+ 1068 1
+ 17 67
= 1730 1731
spec 1095 51 1096
spec 1732 1 1733
subst 1719 1228 1720 1729 1734
subst 1719 1720 1713 1724 1735
= 1714 13
spec 875 5 876
refl 85
law 1739
subst 1737 74 1712 1738 1740
subst 1716 1717 1713 1736 1741
subst 1715 85 1713 1742 1740
+ 178 5
= 981 1
+ 1 74
= 1074 8
refl 1746
law 1748
subst 1747 74 1712 1738 1749
+ 740 1
= 1751 1005
spec 22 51 1220
spec 1752 5 1753
subst 1745 1746 1713 1750 1754
+ 1 17
= 1526 1756
refl 1699
law 1758
subst 1757 52 178 877 1759
subst 1711 1744 1713 1755 1760
subst 1711 1713 85 1743 1761
subst 1711 85 18 250 1762
mp 1700 1710 1763
mp 53 1698 1764
intro 1765
mp 71 250 1766
intro 1767
gen 1768
mp 88 250 1769
intro 1770
dne 1771
intro 1772
gen 1773
gen 1774
gen 1775
mp 93 1697 1776
intro 1777
+ 1075 1
= 1779 72
imp 1780 38
all 1781
imp 1782 38
+ 1295 1
= 1784 1075
imp 1785 38
all 1786
imp 1787 38
+ 1075 8
= 1789 72
spec 1786 8 250
+ 1295 18
= 1792 178
= 1 98
+ 95 17
= 1 1795
refl 1015
law 1797
subst 1796 1015 66 250 1798
refl 66
law 1800
subst 1794 66 1015 1799 1801
+ 1795 1
= 1792 1803
= 1 51
subst 878 52 17 250 880
refl 17
law 1807
subst 1805 17 52 1806 1808
= 1792 1
+ 51 98
+ 5 1811
+ 1 1812
+ 1015 52
+ 1795 389
= 1 1815
= 1815 1
+ 5 98
+ 1818 178
+ 17 95
+ 1820 740
= 1821 1
+ 1 1811
+ 5 1823
spec 27 1811 1723
+ 98 178
+ 5 1826
+ 95 740
+ 17 1828
= 1829 25
= 1828 1
+ 1 1075
+ 5 1295
= 1833 8
spec 1212 51 1213
refl 1832
law 1836
subst 1834 1075 1811 1835 1837
+ 200 8
+ 200 1
+ 5 1840
= 1839 1841
all 1842
spec 29 98 250
spec 1843 1 1844
spec 1051 51 1845
subst 1831 1832 1823 1838 1846
refl 1827
law 1848
subst 1830 1826 1823 1847 1849
+ 1820 1
+ 17 408
= 1851 1852
spec 1095 98 1096
spec 1853 178 1854
subst 1822 1827 1824 1850 1855
subst 1822 1824 1813 1825 1856
+ 1818 52
+ 1820 389
= 1859 1851
refl 1858
law 1861
subst 1860 52 178 877 1862
+ 1 389
= 1815 1864
spec 1212 5 1213
refl 1814
law 1867
subst 1865 1015 1818 1866 1868
subst 1817 1858 1819 1863 1869
subst 1817 1819 1813 1857 1870
subst 1816 1814 1813 1871 1868
+ 1811 13
+ 66 95
+ 1874 177
= 1875 1
+ 1 1818
+ 51 1877
+ 5 1820
+ 66 1879
= 1880 1
+ 51 1818
+ 1 1882
+ 66 1820
+ 5 1884
= 1885 8
+ 66 25
= 1887 1731
spec 1010 5 1011
spec 1888 98 1889
refl 1883
law 1891
subst 1886 1882 1812 1890 1892
spec 1006 1818 1012
subst 1881 1883 1813 1893 1894
+ 98 13
+ 51 1896
+ 95 177
+ 66 1898
= 1899 67
= 1898 1
+ 1 1015
+ 5 1795
= 1903 8
refl 1902
law 1905
subst 1904 1015 1818 1866 1906
spec 1051 5 1845
subst 1901 1902 1877 1907 1908
refl 1897
law 1910
subst 1900 1896 1877 1909 1911
+ 1874 1
+ 66 408
= 1913 1914
spec 1029 98 1030
spec 1915 13 1916
subst 1876 1897 1878 1912 1917
subst 1876 1878 1813 1895 1918
+ 1811 8
+ 1874 18
= 1921 1913
= 25 1756
spec 15 5 250
spec 1923 1 1924
refl 1920
law 1926
subst 1922 8 13 1925 1927
+ 1 18
= 1792 1929
refl 1789
law 1931
subst 1930 1075 1811 1835 1932
subst 1810 1920 1873 1928 1933
subst 1810 1873 1813 1919 1934
subst 1810 1813 1814 1872 1935
subst 1804 52 17 1809 1936
subst 1793 1015 66 1802 1937
mp 1790 1791 1938
intro 1939
mp 1788 250 1940
intro 1941
gen 1942
mp 55 250 1943
intro 1944
dne 1945
mp 1783 250 1946
intro 1947
gen 1948
mp 70 250 1949
intro 1950
dne 1951
intro 1952
intro 1953
gen 1954
gen 1955
gen 1956
gen 1957
mp 84 1778 1958
intro 1959
= 67 17
imp 1961 38
all 1962
imp 1963 38
= 388 51
imp 1965 38
all 1966
imp 1967 38
= 1004 17
spec 1966 8 250
+ 98 18
= 1971 1
= 1971 13
= 1 66
= 1 106
refl 389
law 1976
subst 1975 389 51 250 1977
refl 51
law 1979
subst 1974 51 389 1978 1980
+ 1 740
+ 106 5
= 1 1983
= 1983 1
+ 161 5
= 1986 1
+ 5 737
spec 27 66 1723
+ 17 1015
= 1990 25
refl 1005
law 1992
subst 1991 67 737 1020 1993
spec 1092 1 1097
subst 1987 1005 1988 1994 1995
subst 1987 1988 1982 1989 1996
= 1983 13
refl 1243
law 1999
subst 1998 389 740 1666 2000
subst 1985 1751 1982 1997 2001
subst 1984 1243 1982 2002 2000
+ 66 13
+ 98 177
= 2005 1
+ 5 106
= 2007 8
refl 1864
law 2009
subst 2008 389 740 1666 2010
spec 1009 5 1054
subst 2006 1864 1982 2011 2012
= 1971 388
refl 1004
law 2015
subst 2014 8 13 1925 2016
subst 1972 2004 1982 2013 2017
subst 1972 1982 1243 2003 2018
subst 1973 389 51 1981 2019
subst 1972 52 17 1809 2020
mp 1969 1970 2021
intro 2022
mp 1968 250 2023
intro 2024
gen 2025
mp 55 250 2026
intro 2027
dne 2028
mp 1964 250 2029
intro 2030
gen 2031
mp 55 250 2032
intro 2033
dne 2034
intro 2035
intro 2036
gen 2037
gen 2038
gen 2039
mp 65 1960 2040
intro 2041
+ 5 0
= 2043 1
spec 45 0 250
+ 17 0
= 2046 1
add0 5
law 2048
subst 2047 5 1 250 2049
mp 2044 2045 2050
intro 2051
intro 2052
gen 2053
gen 2054
mp 50 2042 2055
intro 2056
+ 1 0
= 2058 1
spec 39 0 250
add0 1
law 2061
mp 2059 2060 2062
intro 2063
gen 2064
mp 42 2057 2065
intro 2066
+ 17 991
+ 5 991
= 2068 2069
imp 2070 32
imp 33 2071
all 2072
= 2043 2058
imp 2074 43
ind 33
= 17 1
subst 2047 2058 1 2062 250
= 1 2046
refl 2043
law 2080
subst 2079 2043 5 2049 2081
subst 2077 2043 1 2078 2082
intro 2083
mp 2075 2076 2084
= 1438 9
inj 25 8
law 2087
= 119 1
+ 51 6
= 2090 1
addS 5 1
law 2092
subst 2091 2069 9 2093 250
= 1 2090
addS 17 1
law 2096
refl 2068
law 2098
subst 2095 2068 1438 2097 2099
subst 2089 2068 9 2094 2100
mp 2086 2088 2101
mp 31 250 2102
intro 2103
intro 2104
gen 2105
mp 2073 2085 2106
gen 2107
gen 2108
mp 36 2067 2109
intro 2110
+ 51 18
= 2112 1
+ 873 5
= 2114 1
+ 177 1
+ 871 1
+ 17 52
= 2117 2118
spec 1095 17 1096
spec 2119 1 2120
= 2114 13
refl 19
law 2123
subst 2122 18 177 886 2124
subst 2115 2116 26 2121 2125
= 1 2114
+ 873 1
+ 51 25
= 2128 2129
spec 1245 5 1246
spec 2130 1 2131
subst 2127 19 20 2132 2124
subst 2113 19 26 2126 2133
gen 2134
gen 2135
gen 2136
mp 30 2111 2137
intro 2138
+ 18 991
+ 17 2069
= 2140 2141
imp 21 2142
all 2143
+ 8 0
+ 5 2058
= 2145 2146
ind 21
+ 18 0
= 2149 1
= 18 25
= 1 2043
refl 2058
law 2153
subst 2152 2058 1 2062 2154
refl 8
law 2156
subst 2151 1 2058 2155 2157
add0 8
law 2159
subst 2150 8 2146 2158 2160
mp 2147 2148 2161
+ 873 6
= 2163 1
s 19
s 2114
= 2166 1
s 20
s 2112
= 2169 1
+ 17 9
s 18
+ 51 2172
= 2173 52
+ 17 6
= 1 2175
refl 2069
law 2177
subst 2176 2069 9 2093 2178
refl 2171
law 2180
subst 2174 9 2069 2179 2181
= 1 2173
addS 17 8
law 2184
subst 2183 2171 2168 2185 2181
subst 2170 2171 2141 2182 2186
= 2166 991
refl 2165
law 2189
subst 2188 19 20 250 2190
subst 2167 2168 2141 2187 2191
addS 18 1
law 2193
subst 2164 2165 2141 2192 2194
intro 2195
gen 2196
mp 2144 2162 2197
gen 2198
gen 2199
mp 24 2139 2200
intro 2201
+ 991 5
= 2069 2203
imp 14 2204
all 2205
= 2058 2
ind 14
+ 0 5
= 1 2209
spec 3 1 250
refl 2
law 2212
subst 2210 2 1 2211 2213
subst 2044 1 2 2214 2062
mp 2207 2208 2215
= 2175 1
= 2172 1
s 13
+ 6 17
= 1 2220
spec 11 1 250
spec 10 5 2222
refl 2203
law 2224
subst 2221 2203 2219 2223 2225
= 2172 991
refl 9
law 2228
subst 2227 8 13 250 2229
subst 2218 2219 2203 2226 2230
subst 2217 9 2203 2231 2093
intro 2232
gen 2233
mp 2206 2216 2234
gen 2235
mp 16 2202 2236
intro 2237
+ 6 991
s 2069
= 2239 2240
imp 10 2241
all 2242
+ 991 0
s 2058
= 2244 2245
ind 10
+ 6 0
= 2248 1
= 6 991
refl 991
law 2251
subst 2250 1 2058 2155 2252
add0 991
law 2254
subst 2249 991 2245 2253 2255
mp 2246 2247 2256
+ 1409 6
= 2258 1
s 7
+ 1409 5
s 2261
= 2262 1
s 9
s 2172
= 2265 991
refl 2264
law 2267
subst 2266 9 2069 2179 2268
= 2262 991
refl 2260
law 2271
subst 2270 7 9 250 2272
subst 2263 2264 2240 2269 2273
addS 6 1
law 2275
subst 2259 2260 2240 2274 2276
intro 2277
gen 2278
mp 2243 2257 2279
gen 2280
mp 12 2238 2281
intro 2282
+ 0 991
= 2284 991
imp 3 2285
all 2286
+ 0 0
= 2288 0
ind 3
add0 0
law 2291
mp 2289 2290 2292
+ 0 6
= 2294 1
s 2
s 2209
= 2297 991
refl 2296
law 2299
subst 2298 2 1 250 2300
addS 0 1
law 2302
subst 2295 2296 991 2301 2303
intro 2304
gen 2305
mp 2287 2293 2306
mp 4 2283 2307"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (0 + n5)) + n8) = (0 + n4)) → False)) → False) → (((((((((∀ n8 : Nat, ((((n0 + n7) + n8) = (n1 + n6)) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ (n6 + n3)) + n8) = (n7 + n2)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((n0 + ((n5 * n8) + (n4 * n9))) + n10) = (n1 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (((n4 * n8) + (n5 * n9)) + n3)) + n10) = (((n5 * n8) + (n4 * n9)) + n2)) → False)) → False) → False)) → False) → (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((n0 + ((n5 * n8) + (n4 * n9))) + n10) = (n1 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (((n4 * n8) + (n5 * n9)) + n3)) + n10) = (((n5 * n8) + (n4 * n9)) + n2)) → False)) → False) → False)) → False) → (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((n0 + n7) + n8) = (n1 + n6)) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ (n6 + n3)) + n8) = (n7 + n2)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (0 + n5)) + n8) = (0 + n4))) → (((((∃ n8 : Nat, (((n0 + n7) + n8) = (n1 + n6))) ∧ (∃ n8 : Nat, (((Nat.succ (n6 + n3)) + n8) = (n7 + n2)))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((n0 + ((n5 * n8) + (n4 * n9))) + n10) = (n1 + ((n4 * n8) + (n5 * n9))))) ∧ (∃ n10 : Nat, (((Nat.succ (((n4 * n8) + (n5 * n9)) + n3)) + n10) = (((n5 * n8) + (n4 * n9)) + n2)))) ∧ ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((n0 + ((n5 * n8) + (n4 * n9))) + n10) = (n1 + ((n4 * n8) + (n5 * n9))))) ∧ (∃ n10 : Nat, (((Nat.succ (((n4 * n8) + (n5 * n9)) + n3)) + n10) = (((n5 * n8) + (n4 * n9)) + n2)))) ∧ ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9))))))) → (((∃ n8 : Nat, (((n0 + n7) + n8) = (n1 + n6))) ∧ (∃ n8 : Nat, (((Nat.succ (n6 + n3)) + n8) = (n7 + n2)))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))))))))))))))))) :=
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
