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
s 15
+ 16 4
v n7
v n2
+ 18 19
= 17 20
imp 21 9
all 22
imp 23 9
v n5
+ 19 25
+ 26 4
v n6
+ 14 28
= 27 29
imp 30 9
all 31
imp 32 9
imp 33 9
imp 24 34
imp 35 9
* 6 14
* 25 4
+ 37 38
+ 1 39
* 25 14
* 6 4
+ 41 42
+ 19 43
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
* 25 19
* 28 14
+ 56 57
+ 55 58
s 59
+ 60 4
v n9
* 28 19
+ 63 41
+ 62 64
= 61 65
imp 66 9
all 67
imp 68 9
+ 64 18
+ 70 4
+ 58 13
= 71 72
imp 73 9
all 74
imp 75 9
imp 76 9
imp 69 77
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
s 74
+ 94 1
= 95 18
imp 96 38
all 97
imp 98 38
s 51
+ 100 1
= 101 17
imp 102 38
all 103
imp 104 38
imp 99 105
all 106
all 107
all 108
s 66
+ 110 1
= 111 51
imp 112 38
all 113
imp 114 38
s 72
+ 116 1
= 117 74
imp 118 38
all 119
imp 120 38
imp 47 121
imp 115 122
all 123
all 124
all 125
all 126
= 52 18
v n6
+ 129 51
s 130
+ 131 1
v n5
+ 133 66
= 132 134
imp 135 38
all 136
imp 137 38
+ 129 5
s 139
+ 140 1
+ 133 17
= 141 142
imp 143 38
all 144
imp 145 38
imp 138 146
imp 128 147
all 148
all 149
all 150
all 151
all 152
all 153
+ 66 133
+ 155 1
+ 51 129
= 156 157
imp 158 38
all 159
imp 160 38
+ 17 133
+ 162 1
+ 5 129
= 163 164
imp 165 38
all 166
imp 167 38
imp 161 168
imp 128 169
all 170
all 171
all 172
all 173
all 174
all 175
+ 5 17
+ 1 51
= 177 178
imp 128 179
all 180
all 181
all 182
all 183
v n10
* 133 17
* 129 5
+ 186 187
+ 185 188
s 189
+ 190 1
v n9
* 129 17
* 133 5
+ 193 194
+ 192 195
= 191 196
imp 197 38
all 198
imp 199 38
v n7
+ 195 201
+ 202 1
v n8
+ 188 204
= 203 205
imp 206 38
all 207
imp 208 38
imp 209 38
imp 200 210
imp 211 38
* 66 5
* 133 1
+ 213 214
+ 51 215
* 66 1
+ 194 217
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
s 230
+ 231 1
+ 201 17
= 232 233
imp 234 38
all 235
imp 236 38
imp 168 38
imp 237 238
imp 239 38
all 221
imp 241 38
imp 242 38
all 243
imp 244 38
imp 245 38
imp 240 246
imp 247 38
imp 229 248
imp 248 229
hyp
v n11
* 201 5
+ 193 253
+ 252 254
s 255
+ 256 1
* 201 17
+ 258 187
+ 185 259
= 257 260
imp 261 38
all 262
imp 263 38
+ 259 204
+ 265 1
+ 254 192
= 266 267
imp 268 38
all 269
imp 270 38
imp 271 38
imp 264 272
imp 273 38
* 129 1
+ 194 275
+ 66 276
+ 187 214
+ 51 278
= 277 279
imp 280 38
imp 274 281
imp 282 38
imp 283 38
all 284
imp 285 38
imp 286 38
all 287
imp 288 38
v n12
* 204 5
+ 258 291
+ 290 292
s 293
+ 294 1
* 204 17
+ 296 253
+ 252 297
= 295 298
imp 299 38
all 300
imp 301 38
+ 297 192
+ 303 1
+ 292 185
= 304 305
imp 306 38
all 307
imp 308 38
imp 309 38
imp 302 310
imp 311 38
* 201 1
+ 187 313
+ 133 314
+ 253 275
+ 66 316
= 315 317
imp 318 38
imp 312 319
imp 320 38
imp 321 38
all 322
imp 323 38
imp 324 38
all 325
imp 326 38
* 129 51
+ 328 253
+ 252 329
s 330
+ 331 1
* 201 51
+ 333 187
+ 185 334
= 332 335
imp 336 38
all 337
imp 338 38
+ 334 204
+ 340 1
+ 329 192
= 341 342
imp 343 38
all 344
imp 345 38
imp 346 38
imp 339 347
imp 348 38
+ 186 275
+ 66 350
+ 193 214
+ 51 352
= 351 353
imp 354 38
imp 349 355
imp 356 38
imp 357 38
all 358
imp 359 38
spec 325 5 251
spec 358 1 251
+ 185 51
s 363
+ 364 1
+ 192 66
= 365 366
imp 367 38
all 368
imp 369 38
+ 51 195
= 67 371
+ 252 66
s 373
+ 374 1
+ 185 133
= 375 376
imp 377 38
all 378
imp 379 38
+ 252 5
s 381
+ 382 1
+ 333 193
+ 185 384
= 383 385
imp 386 38
all 387
imp 388 38
imp 380 389
imp 372 390
+ 133 1
+ 66 5
= 392 393
+ 290 133
s 395
+ 396 1
+ 252 129
= 397 398
imp 399 38
all 400
imp 401 38
+ 290 5
s 403
+ 404 1
+ 252 17
= 405 406
imp 407 38
all 408
imp 409 38
imp 402 410
imp 394 411
all 412
+ 129 1
= 414 18
v n13
+ 416 51
s 417
+ 418 1
+ 290 201
= 419 420
imp 421 38
all 422
imp 423 38
+ 416 5
s 425
+ 426 1
+ 290 17
= 427 428
imp 429 38
all 430
imp 431 38
imp 424 432
imp 415 433
all 434
all 435
v n14
+ 437 51
s 438
+ 439 1
+ 416 66
= 440 441
imp 442 38
all 443
imp 444 38
+ 437 5
s 446
+ 447 1
+ 416 17
= 448 449
imp 450 38
all 451
imp 452 38
imp 445 453
imp 128 454
all 455
all 456
all 457
v n15
+ 459 51
s 460
+ 461 1
= 462 134
imp 463 38
all 464
imp 465 38
+ 459 5
s 467
+ 468 1
= 469 142
imp 470 38
all 471
imp 472 38
imp 466 473
imp 128 474
all 475
all 476
all 477
all 478
spec 153 192 251
spec 479 204 480
spec 458 51 481
spec 436 17 482
spec 413 218 483
spec 391 215 484
mp 220 485 251
mp 370 486 251
mp 200 251 487
+ 66 201
+ 489 1
+ 51 204
= 490 491
imp 492 38
all 493
imp 494 38
+ 133 204
+ 496 1
+ 66 192
= 497 498
imp 499 38
all 500
imp 501 38
+ 384 204
+ 503 1
+ 5 192
= 504 505
imp 506 38
all 507
imp 508 38
imp 502 509
imp 372 510
+ 129 192
+ 512 1
+ 133 185
= 513 514
imp 515 38
all 516
imp 517 38
+ 17 192
+ 519 1
+ 5 185
= 520 521
imp 522 38
all 523
imp 524 38
imp 518 525
imp 394 526
all 527
+ 201 185
+ 529 1
+ 51 252
= 530 531
imp 532 38
all 533
imp 534 38
+ 17 185
+ 536 1
+ 5 252
= 537 538
imp 539 38
all 540
imp 541 38
imp 535 542
imp 415 543
all 544
all 545
+ 66 252
+ 547 1
+ 51 290
= 548 549
imp 550 38
all 551
imp 552 38
+ 17 252
+ 554 1
+ 5 290
= 555 556
imp 557 38
all 558
imp 559 38
imp 553 560
imp 128 561
all 562
all 563
all 564
+ 51 416
= 156 566
imp 567 38
all 568
imp 569 38
+ 5 416
= 163 571
imp 572 38
all 573
imp 574 38
imp 570 575
imp 128 576
all 577
all 578
all 579
all 580
spec 175 201 251
spec 581 129 582
spec 565 51 583
spec 546 17 584
spec 528 218 585
spec 511 215 586
mp 220 587 251
mp 495 588 251
mp 209 488 589
intro 590
mp 212 251 591
mp 220 592 251
intro 593
mp 223 362 594
intro 595
mp 360 361 596
intro 597
mp 327 251 598
intro 599
gen 600
mp 241 251 601
intro 602
dne 603
mp 289 251 604
intro 605
gen 606
mp 244 251 607
intro 608
dne 609
intro 610
mp 168 251 251
intro 612
intro 613
mp 239 251 614
intro 615
dne 616
mp 168 611 617
intro 618
mp 237 251 251
intro 620
intro 621
mp 239 251 622
intro 623
dne 624
mp 237 619 625
intro 626
mp 240 627 251
intro 628
mp 245 251 251
intro 630
intro 631
mp 247 251 632
intro 633
dne 634
mp 245 629 635
intro 636
mp 240 251 251
intro 638
intro 639
mp 247 251 640
intro 641
dne 642
mp 240 637 643
intro 644
mp 248 645 251
intro 646
mp 250 251 647
+ 192 17
s 649
+ 650 1
+ 204 51
= 651 652
imp 653 38
all 654
imp 655 38
+ 157 1
+ 17 201
= 657 658
imp 659 38
all 660
imp 661 38
imp 662 38
imp 656 663
imp 664 38
all 281
imp 666 38
imp 667 38
all 668
imp 669 38
imp 670 38
imp 665 671
imp 672 38
imp 495 38
imp 370 674
imp 675 38
all 319
imp 677 38
imp 678 38
all 679
imp 680 38
imp 681 38
imp 676 682
imp 683 38
+ 218 17
+ 215 51
= 685 686
+ 195 1
+ 188 66
= 688 689
+ 328 258
+ 252 691
s 692
+ 693 1
= 694 385
imp 695 38
all 696
imp 697 38
= 383 376
imp 699 38
all 700
imp 701 38
imp 698 702
imp 690 703
+ 384 1
+ 691 5
= 705 706
* 201 66
* 204 51
+ 708 709
+ 290 710
s 711
+ 712 1
* 204 66
+ 714 333
+ 252 715
= 713 716
imp 717 38
all 718
imp 719 38
imp 720 410
imp 707 721
all 722
+ 715 1
= 724 18
* 192 133
+ 726 714
+ 290 727
= 419 728
imp 729 38
all 730
imp 731 38
imp 732 432
imp 725 733
all 734
all 735
spec 458 218 481
spec 736 215 737
spec 723 51 738
spec 704 17 739
+ 195 51
+ 1 66
= 741 742
imp 372 743
+ 5 66
+ 1 133
= 745 746
imp 394 747
all 748
+ 1 129
= 177 750
imp 415 751
all 752
all 753
spec 183 51 251
spec 754 17 755
spec 749 218 756
spec 744 215 757
mp 220 758 251
mp 687 740 759
mp 200 760 251
mp 370 251 761
+ 691 192
= 504 763
imp 764 38
all 765
imp 766 38
= 497 505
imp 768 38
all 769
imp 770 38
imp 767 771
imp 690 772
+ 715 192
+ 774 1
+ 710 185
= 775 776
imp 777 38
all 778
imp 779 38
imp 780 525
imp 707 781
all 782
+ 727 185
+ 784 1
= 785 531
imp 786 38
all 787
imp 788 38
imp 789 542
imp 725 790
all 791
all 792
spec 565 218 583
spec 793 215 794
spec 783 51 795
spec 773 17 796
mp 687 797 759
mp 209 798 251
mp 495 762 799
intro 800
mp 676 251 801
all 355
imp 803 38
spec 679 5 251
spec 355 1 251
mp 220 806 251
intro 807
mp 804 805 808
intro 809
mp 681 802 810
intro 811
intro 812
mp 209 251 251
intro 814
intro 815
mp 211 251 816
intro 817
dne 818
mp 209 813 819
intro 820
mp 200 251 251
intro 822
intro 823
mp 211 251 824
intro 825
dne 826
mp 200 821 827
intro 828
mp 212 829 251
intro 830
mp 220 251 251
intro 832
intro 833
mp 222 251 834
intro 835
dne 836
mp 220 831 837
intro 838
mp 212 251 251
intro 840
intro 841
mp 222 251 842
intro 843
dne 844
mp 212 839 845
intro 846
mp 223 847 251
mp 684 251 848
intro 849
gen 850
mp 225 251 851
intro 852
dne 853
mp 673 251 854
intro 855
gen 856
mp 228 251 857
intro 858
dne 859
intro 860
mp 249 648 861
intro 862
intro 863
gen 864
gen 865
gen 866
gen 867
gen 868
gen 869
gen 870
gen 871
intro 872
+ 17 51
= 874 1
+ 51 17
= 876 1
= 67 742
spec 15 51 251
spec 878 1 879
= 1 393
refl 52
law 882
subst 881 52 18 251 883
subst 877 52 178 880 884
= 1 876
= 52 178
spec 15 17 251
spec 887 5 888
refl 18
law 890
subst 886 18 177 889 891
subst 875 18 178 885 892
intro 893
gen 894
gen 895
gen 896
gen 897
mp 184 873 898
intro 899
+ 162 51
+ 901 1
+ 164 51
= 902 903
imp 904 38
all 905
imp 906 38
+ 157 5
+ 908 1
+ 658 5
= 909 910
imp 911 38
all 912
imp 913 38
imp 914 662
+ 489 5
+ 916 1
= 917 18
imp 918 38
all 919
imp 920 38
= 490 17
imp 922 38
all 923
imp 924 38
imp 921 925
all 926
spec 92 745 251
spec 927 746 928
spec 915 17 929
+ 155 5
+ 931 1
= 932 903
imp 933 38
all 934
imp 935 38
= 902 931
imp 937 38
all 938
imp 939 38
+ 157 66
+ 941 1
+ 133 129
+ 943 17
= 942 944
imp 945 38
all 946
imp 947 38
+ 944 1
= 949 5
imp 950 38
all 951
imp 952 38
= 942 5
imp 954 38
all 955
imp 956 38
imp 953 957
imp 948 958
+ 746 17
+ 489 133
+ 961 1
= 962 17
imp 963 38
all 964
imp 965 38
= 962 5
imp 967 38
all 968
imp 969 38
imp 47 970
imp 966 971
all 972
+ 51 66
+ 974 1
+ 745 17
spec 64 976 251
spec 973 975 977
spec 959 960 978
= 976 975
= 901 1
imp 981 957
spec 49 976 251
spec 982 975 983
+ 66 18
+ 133 876
= 986 1
+ 66 52
+ 133 393
= 989 1
+ 1 974
= 1 931
= 931 1
+ 51 742
+ 66 8
+ 5 67
= 995 996
+ 133 8
+ 5 392
= 998 999
all 1000
spec 29 51 251
spec 1001 1 1002
spec 997 66 1003
+ 51 67
+ 133 5
+ 66 1006
= 1007 67
= 392 746
spec 15 66 251
spec 1009 1 1010
refl 1005
law 1012
subst 1008 67 742 1011 1013
+ 66 392
= 156 1015
+ 1006 1
= 1017 998
all 1018
spec 23 51 251
spec 1019 66 1020
spec 1016 1 1021
subst 993 1005 994 1014 1022
subst 993 994 991 1004 1023
refl 975
law 1025
subst 992 975 991 1024 1026
+ 66 178
+ 133 745
= 1029 1
+ 66 51
+ 1 1031
+ 5 134
= 1033 8
spec 1009 51 1010
refl 1032
law 1036
subst 1034 1031 974 1035 1037
+ 129 8
+ 5 414
= 1039 1040
all 1041
spec 29 66 251
spec 1042 1 1043
spec 1000 51 1044
subst 1030 1032 991 1038 1045
= 989 392
refl 988
law 1048
subst 1047 52 178 880 1049
subst 990 1028 991 1046 1050
subst 990 991 975 1027 1051
= 986 392
refl 985
law 1054
subst 1053 18 52 884 1055
subst 987 988 975 1052 1056
+ 17 66
+ 5 1058
= 1 986
+ 66 177
+ 133 874
= 1062 1
+ 5 72
+ 133 51
+ 17 1065
= 1066 25
spec 1009 17 1010
refl 1064
law 1069
subst 1067 72 1058 1068 1070
+ 133 25
+ 17 392
= 1072 1073
spec 1042 5 1043
spec 1074 17 1075
subst 1063 1064 1059 1071 1076
subst 1053 18 177 889 1055
subst 987 1061 1059 1077 1078
subst 1060 985 1059 1079 1055
= 163 1073
+ 51 8
= 85 1082
all 1083
spec 23 5 251
spec 1084 66 1085
spec 1081 17 1086
subst 981 1064 1059 1071 1087
subst 981 1059 985 1080 1088
subst 981 985 975 1057 1089
mp 980 984 1090
mp 940 979 1091
= 909 903
imp 1093 38
all 1094
imp 1095 38
= 932 908
imp 1097 38
all 1098
imp 1099 38
+ 489 17
= 949 1101
imp 1102 38
all 1103
imp 1104 38
+ 1101 1
= 1106 5
imp 1107 38
all 1108
imp 1109 38
imp 1110 953
imp 1105 1111
+ 129 201
+ 1113 51
+ 1114 1
= 1115 17
imp 1116 38
all 1117
imp 1118 38
= 1115 5
imp 1120 38
all 1121
imp 1122 38
imp 47 1123
imp 1119 1124
all 1125
spec 64 975 251
spec 1126 163 1127
spec 1112 960 1128
+ 943 1
= 1130 489
imp 1131 38
all 1132
imp 1133 38
= 949 916
imp 1135 38
all 1136
imp 1137 38
imp 47 1138
imp 1134 1139
+ 1113 1
= 1141 496
imp 1142 38
all 1143
imp 1144 38
+ 1113 17
+ 1146 1
+ 496 5
= 1147 1148
imp 1149 38
all 1150
imp 1151 38
imp 47 1152
imp 1145 1153
all 1154
+ 201 204
+ 1156 1
= 1157 51
imp 1158 38
all 1159
imp 1160 38
+ 1156 17
+ 1162 1
= 1163 74
imp 1164 38
all 1165
imp 1166 38
imp 47 1167
imp 1161 1168
all 1169
all 1170
spec 83 974 251
spec 1171 162 1172
spec 1155 1 1173
spec 1140 1 1174
mp 161 1175 251
spec 41 1 251
mp 41 1176 1177
mp 1100 1129 1178
= 163 960
= 908 1
imp 1181 1110
spec 49 163 251
spec 1182 960 1183
+ 1 162
= 1 903
= 903 1
+ 1 142
+ 5 130
= 1189 8
= 414 750
spec 15 133 251
spec 1191 17 1192
refl 1188
law 1194
subst 1190 142 162 1193 1195
+ 164 1
= 1197 1040
spec 23 1 251
spec 22 133 1199
spec 1198 17 1200
subst 1187 1188 1185 1196 1201
refl 960
law 1203
subst 1186 960 1185 1202 1204
+ 17 746
+ 5 52
= 1082 1207
all 997
spec 29 17 251
spec 1209 1 1210
spec 1208 133 1211
+ 51 139
= 1213 52
spec 1191 1 1192
refl 1073
law 1216
subst 1214 392 746 1215 1217
+ 51 414
= 657 1219
+ 393 1
= 1221 995
all 1222
spec 23 17 251
spec 1223 133 1224
spec 1220 1 1225
subst 1181 1073 1206 1218 1226
subst 1181 1206 1185 1212 1227
subst 1181 1185 960 1205 1228
mp 1180 1184 1229
mp 1096 1179 1230
mp 936 1092 1231
mp 907 930 1232
intro 1233
intro 1234
gen 1235
gen 1236
gen 1237
gen 1238
gen 1239
gen 1240
mp 176 900 1241
intro 1242
+ 139 51
s 1244
+ 1245 1
+ 142 51
= 1246 1247
imp 1248 38
all 1249
imp 1250 38
+ 233 5
s 1252
+ 1253 1
+ 130 5
= 1254 1255
imp 1256 38
all 1257
imp 1258 38
s 233
+ 1260 1
= 1261 130
imp 1262 38
all 1263
imp 1264 38
imp 1259 1265
+ 652 5
s 1267
+ 1268 1
= 1269 18
imp 1270 38
all 1271
imp 1272 38
s 652
+ 1274 1
= 1275 17
imp 1276 38
all 1277
imp 1278 38
imp 1273 1279
all 1280
spec 108 392 251
spec 1281 393 1282
spec 1266 17 1283
s 1255
+ 1285 1
= 1286 1247
imp 1287 38
all 1288
imp 1289 38
= 1246 1285
imp 1291 38
all 1292
imp 1293 38
+ 233 66
s 1295
+ 1296 1
+ 201 66
+ 1298 17
s 1299
= 1297 1300
imp 1301 38
all 1302
imp 1303 38
+ 1300 1
= 1305 5
imp 1306 38
all 1307
imp 1308 38
= 1297 5
imp 1310 38
all 1311
imp 1312 38
imp 1309 1313
imp 1304 1314
+ 393 17
+ 652 133
s 1317
+ 1318 1
= 1319 17
imp 1320 38
all 1321
imp 1322 38
= 1319 5
imp 1324 38
all 1325
imp 1326 38
imp 47 1327
imp 1323 1328
all 1329
+ 142 1
s 1331
+ 392 17
s 1333
spec 64 1334 251
spec 1330 1332 1335
spec 1315 1316 1336
= 1334 1332
= 1245 1
imp 1339 1313
spec 49 1334 251
spec 1340 1332 1341
s 0
+ 1343 1185
= 1 1285
= 1285 1
+ 1185 1343
+ 5 157
+ 1348 1343
= 1349 1
+ 1343 162
+ 1 1351
+ 1343 1
+ 5 1353
+ 1343 8
= 1354 1355
spec 29 1 251
spec 28 1343 1357
spec 1356 162 1358
+ 162 1343
+ 1 1360
+ 157 1343
+ 5 1362
= 1363 8
= 1362 1
+ 1343 133
+ 17 1366
+ 51 1353
+ 1343 52
= 1368 1369
spec 1209 1343 1210
spec 1370 133 1371
+ 133 1343
+ 17 1373
+ 129 1343
+ 51 1375
= 1376 52
spec 1191 1343 1192
refl 1374
law 1379
subst 1377 1373 1366 1378 1380
spec 1220 1343 1225
subst 1365 1374 1367 1381 1382
subst 1365 1367 1351 1372 1383
refl 1361
law 1385
subst 1364 1360 1351 1384 1386
+ 1348 1
+ 5 657
= 1388 1389
spec 22 162 1199
spec 1390 1343 1391
subst 1350 1361 1352 1387 1392
subst 1350 1352 1344 1359 1393
s 1185
= 1 1349
+ 1185 0
s 1397
+ 1348 0
s 1399
s 1
= 1400 1401
add0 1185
law 1403
refl 1398
law 1405
subst 1402 1397 1185 1404 1406
addS 1185 0
law 1408
subst 1350 1398 1395 1407 1409
refl 1347
law 1411
subst 1396 1347 1395 1410 1412
= 1285 1401
= 1255 1
= 1255 13
refl 1331
law 1417
subst 1416 142 162 1193 1418
subst 1415 163 1185 1228 1419
refl 1332
law 1421
subst 1414 1331 1185 1420 1422
subst 1346 1395 1347 1413 1423
subst 1346 1347 1344 1394 1424
subst 1345 1332 1344 1425 1422
= 1245 1401
= 1244 1
= 1244 178
refl 1333
law 1430
subst 1429 392 746 1215 1431
subst 1428 960 1185 1202 1432
refl 1334
law 1434
subst 1427 1333 1185 1433 1435
subst 1339 1395 1347 1413 1436
subst 1339 1347 1344 1394 1437
subst 1339 1344 1332 1426 1438
mp 1338 1342 1439
mp 1294 1337 1440
+ 134 5
+ 1442 1
= 1443 1247
imp 1444 38
all 1445
imp 1446 38
= 1286 1442
imp 1448 38
all 1449
imp 1450 38
+ 129 133
+ 1452 17
= 1305 1453
imp 1454 38
all 1455
imp 1456 38
+ 1453 1
= 1458 5
imp 1459 38
all 1460
imp 1461 38
imp 1462 1309
imp 1457 1463
+ 204 133
+ 1465 51
s 1466
+ 1467 1
= 1468 17
imp 1469 38
all 1470
imp 1471 38
= 1468 5
imp 1473 38
all 1474
imp 1475 38
imp 47 1476
imp 1472 1477
all 1478
+ 1031 1
spec 64 1332 251
spec 1479 1480 1481
spec 1464 1316 1482
s 1298
+ 1484 1
= 1485 1452
imp 1486 38
all 1487
imp 1488 38
+ 1452 5
= 1305 1490
imp 1491 38
all 1492
imp 1493 38
imp 47 1494
imp 1489 1495
s 1465
+ 1497 1
+ 201 129
= 1498 1499
imp 1500 38
all 1501
imp 1502 38
+ 1465 17
s 1504
+ 1505 1
+ 1499 5
= 1506 1507
imp 1508 38
all 1509
imp 1510 38
imp 47 1511
imp 1503 1512
all 1513
+ 192 129
s 1515
+ 1516 1
= 1517 51
imp 1518 38
all 1519
imp 1520 38
+ 1515 17
s 1522
+ 1523 1
= 1524 74
imp 1525 38
all 1526
imp 1527 38
imp 47 1528
imp 1521 1529
all 1530
all 1531
spec 126 142 251
spec 1532 1031 1533
spec 1514 1 1534
spec 1496 1 1535
mp 138 1536 251
mp 41 1537 1177
mp 1451 1483 1538
= 1480 1316
= 1442 1
imp 1541 1462
spec 49 1480 251
spec 1542 1316 1543
= 1 1247
= 1247 1
= 1247 178
spec 1009 5 1010
refl 1316
law 1549
subst 1547 393 745 1548 1550
subst 1546 976 1059 1088 1551
subst 1545 1316 1059 1552 1550
subst 987 1059 1316 1553 1079
subst 1047 52 18 251 1049
subst 990 985 1316 1554 1555
= 1 989
subst 1557 988 991 1051 1049
= 1442 13
refl 1480
law 1560
subst 1559 1031 974 1035 1561
subst 1541 975 991 1024 1562
subst 1541 991 988 1558 1563
subst 1541 988 1316 1556 1564
mp 1540 1544 1565
mp 1447 1539 1566
mp 1290 1441 1567
mp 1251 1284 1568
intro 1569
intro 1570
gen 1571
gen 1572
gen 1573
gen 1574
gen 1575
gen 1576
mp 154 1243 1577
intro 1578
+ 110 17
+ 1580 1
= 1581 74
imp 1582 38
all 1583
imp 1584 38
= 117 1580
imp 1586 38
all 1587
imp 1588 38
s 1065
+ 1590 1
s 133
+ 1592 51
= 1591 1593
imp 1594 38
all 1595
imp 1596 38
+ 1593 1
= 1598 5
imp 1599 38
all 1600
imp 1601 38
= 1591 5
imp 1603 38
all 1604
imp 1605 38
imp 1602 1606
imp 1597 1607
+ 129 66
s 1609
+ 1610 1
= 1611 17
imp 1612 38
all 1613
imp 1614 38
= 1611 5
imp 1616 38
all 1617
imp 1618 38
imp 47 1619
imp 1615 1620
all 1621
+ 100 5
spec 64 94 251
spec 1622 1623 1624
spec 1608 25 1625
= 94 1623
= 116 1
imp 1628 1606
spec 49 94 251
spec 1629 1623 1630
= 1 1580
s 67
= 111 1633
spec 11 51 251
spec 1634 5 1635
refl 1623
law 1637
subst 1632 1623 94 1636 1638
mp 1627 1631 1639
mp 1589 1626 1640
+ 1592 1
= 1642 66
imp 1643 38
all 1644
imp 1645 38
= 1598 393
imp 1647 38
all 1648
imp 1649 38
imp 60 1650
imp 1646 1651
s 129
+ 1653 1
= 1654 133
imp 1655 38
all 1656
imp 1657 38
+ 1653 17
+ 1659 1
= 1660 1006
imp 1661 38
all 1662
imp 1663 38
imp 47 1664
imp 1658 1665
all 1666
s 201
+ 1668 1
= 1669 51
imp 1670 38
all 1671
imp 1672 38
+ 1668 17
+ 1674 1
= 1675 74
imp 1676 38
all 1677
imp 1678 38
imp 47 1679
imp 1673 1680
all 1681
all 1682
spec 83 100 251
spec 1683 17 1684
spec 1667 5 1685
spec 1652 1 1686
mp 115 1687 251
mp 47 1688 251
mp 1585 1641 1689
intro 1690
intro 1691
gen 1692
gen 1693
gen 1694
gen 1695
mp 127 1579 1696
intro 1697
+ 1623 1
= 1699 18
imp 1700 38
all 1701
imp 1702 38
+ 110 5
+ 1704 1
= 1705 74
imp 1706 38
all 1707
imp 1708 38
imp 1709 115
+ 1592 5
+ 1711 1
= 1712 18
imp 1713 38
all 1714
imp 1715 38
= 1642 17
imp 1717 38
all 1718
imp 1719 38
imp 1716 1720
all 1721
s 17
spec 92 1723 251
spec 1722 5 1724
spec 1710 1 1725
= 1699 94
imp 1727 38
all 1728
imp 1729 38
= 1581 116
imp 1731 38
all 1732
imp 1733 38
= 117 5
imp 1735 38
all 1736
imp 1737 38
= 1581 5
imp 1739 38
all 1740
imp 1741 38
imp 1738 1742
imp 1734 1743
= 1598 17
imp 1745 38
all 1746
imp 1747 38
imp 47 1602
imp 1748 1749
all 1750
s 25
+ 1723 1
spec 64 1753 251
spec 1751 1752 1754
spec 1744 8 1755
= 1753 1752
= 1623 1
imp 1758 1742
spec 49 1753 251
spec 1759 1752 1760
s 52
= 101 1762
spec 11 17 251
spec 1763 1 1764
mp 1757 1761 1765
mp 1730 1756 1766
mp 99 1767 251
mp 1703 1726 1768
intro 1769
gen 1770
gen 1771
gen 1772
mp 109 1698 1773
intro 1774
spec 69 1 251
+ 52 5
= 1777 18
= 1221 52
= 393 51
imp 1779 1780
= 1331 8
= 142 5
imp 1782 1783
all 1784
spec 35 52 251
spec 1785 17 1786
spec 1781 5 1787
= 1316 1
+ 5 51
+ 1 1790
+ 72 5
= 1 1792
= 1792 1
+ 1790 1
+ 1058 5
= 1796 1
+ 5 178
all 1208
spec 29 5 251
spec 1799 1 1800
spec 27 51 1801
+ 17 393
= 1803 25
refl 1207
law 1805
subst 1804 52 178 880 1806
+ 1058 1
+ 17 67
= 1808 1809
spec 1084 51 1085
spec 1810 1 1811
subst 1797 1207 1798 1807 1812
subst 1797 1798 1791 1802 1813
= 1792 13
spec 878 5 879
refl 85
law 1817
subst 1815 74 1790 1816 1818
subst 1794 1795 1791 1814 1819
subst 1793 85 1791 1820 1818
+ 178 5
= 976 1
+ 1 74
= 1064 8
refl 1824
law 1826
subst 1825 74 1790 1816 1827
+ 745 1
= 1829 996
spec 22 51 1199
spec 1830 5 1831
subst 1823 1824 1791 1828 1832
+ 1 17
= 1316 1834
refl 1777
law 1836
subst 1835 52 178 880 1837
subst 1789 1822 1791 1833 1838
subst 1789 1791 85 1821 1839
subst 1789 85 18 251 1840
mp 1778 1788 1841
mp 53 1776 1842
intro 1843
mp 71 251 1844
intro 1845
gen 1846
mp 88 251 1847
intro 1848
dne 1849
intro 1850
gen 1851
gen 1852
gen 1853
mp 93 1775 1854
intro 1855
+ 1065 1
= 1857 72
imp 1858 38
all 1859
imp 1860 38
+ 1609 1
= 1862 1065
imp 1863 38
all 1864
imp 1865 38
+ 1065 8
= 1867 72
spec 1864 8 251
+ 1609 18
= 1870 178
= 1 133
+ 129 17
= 1 1873
refl 1006
law 1875
subst 1874 1006 66 251 1876
refl 66
law 1878
subst 1872 66 1006 1877 1879
+ 1873 1
= 1870 1881
= 1 51
subst 881 52 17 251 883
refl 17
law 1885
subst 1883 17 52 1884 1886
= 1870 1
+ 51 133
+ 5 1889
+ 1 1890
+ 1006 52
+ 1873 393
= 1 1893
= 1893 1
+ 5 133
+ 1896 178
+ 17 129
+ 1898 745
= 1899 1
+ 1 1889
+ 5 1901
spec 27 1889 1801
+ 133 178
+ 5 1904
+ 129 745
+ 17 1906
= 1907 25
= 1906 1
+ 1 1065
+ 5 1609
= 1911 8
spec 1191 51 1192
refl 1910
law 1914
subst 1912 1065 1889 1913 1915
+ 201 8
+ 201 1
+ 5 1918
= 1917 1919
all 1920
spec 29 133 251
spec 1921 1 1922
spec 1041 51 1923
subst 1909 1910 1901 1916 1924
refl 1905
law 1926
subst 1908 1904 1901 1925 1927
+ 1898 1
+ 17 414
= 1929 1930
spec 1084 133 1085
spec 1931 178 1932
subst 1900 1905 1902 1928 1933
subst 1900 1902 1891 1903 1934
+ 1896 52
+ 1898 393
= 1937 1929
refl 1936
law 1939
subst 1938 52 178 880 1940
+ 1 393
= 1893 1942
spec 1191 5 1192
refl 1892
law 1945
subst 1943 1006 1896 1944 1946
subst 1895 1936 1897 1941 1947
subst 1895 1897 1891 1935 1948
subst 1894 1892 1891 1949 1946
+ 1889 13
+ 66 129
+ 1952 177
= 1953 1
+ 1 1896
+ 51 1955
+ 5 1898
+ 66 1957
= 1958 1
+ 51 1896
+ 1 1960
+ 66 1898
+ 5 1962
= 1963 8
+ 66 25
= 1965 1809
spec 1001 5 1002
spec 1966 133 1967
refl 1961
law 1969
subst 1964 1960 1890 1968 1970
spec 997 1896 1003
subst 1959 1961 1891 1971 1972
+ 133 13
+ 51 1974
+ 129 177
+ 66 1976
= 1977 67
= 1976 1
+ 1 1006
+ 5 1873
= 1981 8
refl 1980
law 1983
subst 1982 1006 1896 1944 1984
spec 1041 5 1923
subst 1979 1980 1955 1985 1986
refl 1975
law 1988
subst 1978 1974 1955 1987 1989
+ 1952 1
+ 66 414
= 1991 1992
spec 1019 133 1020
spec 1993 13 1994
subst 1954 1975 1956 1990 1995
subst 1954 1956 1891 1973 1996
+ 1889 8
+ 1952 18
= 1999 1991
= 25 1834
spec 15 5 251
spec 2001 1 2002
refl 1998
law 2004
subst 2000 8 13 2003 2005
+ 1 18
= 1870 2007
refl 1867
law 2009
subst 2008 1065 1889 1913 2010
subst 1888 1998 1951 2006 2011
subst 1888 1951 1891 1997 2012
subst 1888 1891 1892 1950 2013
subst 1882 52 17 1887 2014
subst 1871 1006 66 1880 2015
mp 1868 1869 2016
intro 2017
mp 1866 251 2018
intro 2019
gen 2020
mp 55 251 2021
intro 2022
dne 2023
mp 1861 251 2024
intro 2025
gen 2026
mp 70 251 2027
intro 2028
dne 2029
intro 2030
intro 2031
gen 2032
gen 2033
gen 2034
gen 2035
mp 84 1856 2036
intro 2037
= 67 17
imp 2039 38
all 2040
imp 2041 38
= 392 51
imp 2043 38
all 2044
imp 2045 38
= 995 17
spec 2044 8 251
+ 133 18
= 2049 1
= 2049 13
= 1 66
= 1 142
refl 393
law 2054
subst 2053 393 51 251 2055
refl 51
law 2057
subst 2052 51 393 2056 2058
+ 1 745
+ 142 5
= 1 2061
= 2061 1
+ 162 5
= 2064 1
+ 5 742
spec 27 66 1801
+ 17 1006
= 2068 25
refl 996
law 2070
subst 2069 67 742 1011 2071
spec 1081 1 1086
subst 2065 996 2066 2072 2073
subst 2065 2066 2060 2067 2074
= 2061 13
refl 1221
law 2077
subst 2076 393 745 1548 2078
subst 2063 1829 2060 2075 2079
subst 2062 1221 2060 2080 2078
+ 66 13
+ 133 177
= 2083 1
+ 5 142
= 2085 8
refl 1942
law 2087
subst 2086 393 745 1548 2088
spec 1000 5 1044
subst 2084 1942 2060 2089 2090
= 2049 392
refl 995
law 2093
subst 2092 8 13 2003 2094
subst 2050 2082 2060 2091 2095
subst 2050 2060 1221 2081 2096
subst 2051 393 51 2059 2097
subst 2050 52 17 1887 2098
mp 2047 2048 2099
intro 2100
mp 2046 251 2101
intro 2102
gen 2103
mp 55 251 2104
intro 2105
dne 2106
mp 2042 251 2107
intro 2108
gen 2109
mp 55 251 2110
intro 2111
dne 2112
intro 2113
intro 2114
gen 2115
gen 2116
gen 2117
mp 65 2038 2118
intro 2119
+ 5 0
= 2121 1
spec 45 0 251
+ 17 0
= 2124 1
add0 5
law 2126
subst 2125 5 1 251 2127
mp 2122 2123 2128
intro 2129
intro 2130
gen 2131
gen 2132
mp 50 2120 2133
intro 2134
+ 1 0
= 2136 1
spec 39 0 251
add0 1
law 2139
mp 2137 2138 2140
intro 2141
gen 2142
mp 42 2135 2143
intro 2144
+ 17 1401
+ 5 1401
= 2146 2147
imp 2148 32
imp 33 2149
all 2150
= 2121 2136
imp 2152 43
ind 33
= 17 1
subst 2125 2136 1 2140 251
= 1 2124
refl 2121
law 2158
subst 2157 2121 5 2127 2159
subst 2155 2121 1 2156 2160
intro 2161
mp 2153 2154 2162
= 1752 9
inj 25 8
law 2165
= 94 1
+ 51 6
= 2168 1
addS 5 1
law 2170
subst 2169 2147 9 2171 251
= 1 2168
addS 17 1
law 2174
refl 2146
law 2176
subst 2173 2146 1752 2175 2177
subst 2167 2146 9 2172 2178
mp 2164 2166 2179
mp 31 251 2180
intro 2181
intro 2182
gen 2183
mp 2151 2163 2184
gen 2185
gen 2186
mp 36 2145 2187
intro 2188
+ 51 18
= 2190 1
+ 876 5
= 2192 1
+ 177 1
+ 874 1
+ 17 52
= 2195 2196
spec 1084 17 1085
spec 2197 1 2198
= 2192 13
refl 19
law 2201
subst 2200 18 177 889 2202
subst 2193 2194 26 2199 2203
= 1 2192
+ 876 1
+ 51 25
= 2206 2207
spec 1223 5 1224
spec 2208 1 2209
subst 2205 19 20 2210 2202
subst 2191 19 26 2204 2211
gen 2212
gen 2213
gen 2214
mp 30 2189 2215
intro 2216
+ 18 1401
+ 17 2147
= 2218 2219
imp 21 2220
all 2221
+ 8 0
+ 5 2136
= 2223 2224
ind 21
+ 18 0
= 2227 1
= 18 25
= 1 2121
refl 2136
law 2231
subst 2230 2136 1 2140 2232
refl 8
law 2234
subst 2229 1 2136 2233 2235
add0 8
law 2237
subst 2228 8 2224 2236 2238
mp 2225 2226 2239
+ 876 6
= 2241 1
s 19
s 2192
= 2244 1
s 20
s 2190
= 2247 1
+ 17 9
s 18
+ 51 2250
= 2251 52
+ 17 6
= 1 2253
refl 2147
law 2255
subst 2254 2147 9 2171 2256
refl 2249
law 2258
subst 2252 9 2147 2257 2259
= 1 2251
addS 17 8
law 2262
subst 2261 2249 2246 2263 2259
subst 2248 2249 2219 2260 2264
= 2244 1401
refl 2243
law 2267
subst 2266 19 20 251 2268
subst 2245 2246 2219 2265 2269
addS 18 1
law 2271
subst 2242 2243 2219 2270 2272
intro 2273
gen 2274
mp 2222 2240 2275
gen 2276
gen 2277
mp 24 2217 2278
intro 2279
+ 1401 5
= 2147 2281
imp 14 2282
all 2283
= 2136 2
ind 14
+ 0 5
= 1 2287
spec 3 1 251
refl 2
law 2290
subst 2288 2 1 2289 2291
subst 2122 1 2 2292 2140
mp 2285 2286 2293
= 2253 1
= 2250 1
s 13
+ 6 17
= 1 2298
spec 11 1 251
spec 10 5 2300
refl 2281
law 2302
subst 2299 2281 2297 2301 2303
= 2250 1401
refl 9
law 2306
subst 2305 8 13 251 2307
subst 2296 2297 2281 2304 2308
subst 2295 9 2281 2309 2171
intro 2310
gen 2311
mp 2284 2294 2312
gen 2313
mp 16 2280 2314
intro 2315
+ 6 1401
s 2147
= 2317 2318
imp 10 2319
all 2320
+ 1401 0
s 2136
= 2322 2323
ind 10
+ 6 0
= 2326 1
= 6 1401
refl 1401
law 2329
subst 2328 1 2136 2233 2330
add0 1401
law 2332
subst 2327 1401 2323 2331 2333
mp 2324 2325 2334
+ 1723 6
= 2336 1
s 7
+ 1723 5
s 2339
= 2340 1
s 9
s 2250
= 2343 1401
refl 2342
law 2345
subst 2344 9 2147 2257 2346
= 2340 1401
refl 2338
law 2349
subst 2348 7 9 251 2350
subst 2341 2342 2318 2347 2351
addS 6 1
law 2353
subst 2337 2338 2318 2352 2354
intro 2355
gen 2356
mp 2321 2335 2357
gen 2358
mp 12 2316 2359
intro 2360
+ 0 1401
= 2362 1401
imp 3 2363
all 2364
+ 0 0
= 2366 0
ind 3
add0 0
law 2369
mp 2367 2368 2370
+ 0 6
= 2372 1
s 2
s 2287
= 2375 1401
refl 2374
law 2377
subst 2376 2 1 251 2378
addS 0 1
law 2380
subst 2373 2374 1401 2379 2381
intro 2382
gen 2383
mp 2365 2371 2384
mp 4 2361 2385"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (0 + n5)) + n8) = (0 + n4)) → False)) → False) → (((((((((∀ n8 : Nat, ((((Nat.succ (n0 + n7)) + n8) = (n1 + n6)) → False)) → False) → (((∀ n8 : Nat, ((((n6 + n3) + n8) = (n7 + n2)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (n0 + ((n5 * n8) + (n4 * n9)))) + n10) = (n1 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → (((∀ n10 : Nat, ((((((n4 * n8) + (n5 * n9)) + n3) + n10) = (((n5 * n8) + (n4 * n9)) + n2)) → False)) → False) → False)) → False) → (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (n0 + ((n5 * n8) + (n4 * n9)))) + n10) = (n1 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → (((∀ n10 : Nat, ((((((n4 * n8) + (n5 * n9)) + n3) + n10) = (((n5 * n8) + (n4 * n9)) + n2)) → False)) → False) → False)) → False) → (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (n0 + n7)) + n8) = (n1 + n6)) → False)) → False) → (((∀ n8 : Nat, ((((n6 + n3) + n8) = (n7 + n2)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (0 + n5)) + n8) = (0 + n4))) → (((((∃ n8 : Nat, (((Nat.succ (n0 + n7)) + n8) = (n1 + n6))) ∧ (∃ n8 : Nat, (((n6 + n3) + n8) = (n7 + n2)))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (n0 + ((n5 * n8) + (n4 * n9)))) + n10) = (n1 + ((n4 * n8) + (n5 * n9))))) ∧ (∃ n10 : Nat, (((((n4 * n8) + (n5 * n9)) + n3) + n10) = (((n5 * n8) + (n4 * n9)) + n2)))) ∧ ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (n0 + ((n5 * n8) + (n4 * n9)))) + n10) = (n1 + ((n4 * n8) + (n5 * n9))))) ∧ (∃ n10 : Nat, (((((n4 * n8) + (n5 * n9)) + n3) + n10) = (((n5 * n8) + (n4 * n9)) + n2)))) ∧ ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9))))))) → (((∃ n8 : Nat, (((Nat.succ (n0 + n7)) + n8) = (n1 + n6))) ∧ (∃ n8 : Nat, (((n6 + n3) + n8) = (n7 + n2)))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + ((n5 * n8) + (n4 * n9))) = (n7 + ((n4 * n8) + (n5 * n9)))))))))))))))))) :=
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
