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
  peanis_table% "v n7
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 3
+ 9 1
v n6
= 10 11
imp 12 5
all 13
imp 14 5
imp 15 5
imp 8 16
imp 17 5
v n2
* 11 3
+ 19 20
v n5
* 11 1
+ 22 23
= 21 24
imp 25 5
all 26
imp 27 5
imp 28 5
all 29
imp 30 5
z
+ 19 32
+ 3 1
= 33 34
imp 35 5
imp 31 36
imp 37 5
imp 38 5
imp 18 39
imp 40 5
imp 41 5
all 42
imp 43 5
+ 11 3
+ 45 1
+ 32 19
= 46 47
imp 48 5
all 49
imp 50 5
s 33
+ 52 1
+ 3 22
= 53 54
imp 55 5
all 56
imp 57 5
imp 58 5
imp 51 59
imp 60 5
v n3
* 32 3
* 22 1
+ 63 64
+ 32 65
+ 62 66
v n4
* 22 3
* 32 1
+ 69 70
+ 68 71
+ 19 72
= 67 73
imp 74 5
all 75
imp 76 5
imp 77 5
all 78
imp 79 5
imp 80 5
imp 61 81
imp 82 5
imp 44 83
imp 83 44
imp 85 5
imp 84 86
imp 87 5
all 88
all 89
all 90
all 91
all 92
all 93"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
= 8 5
bot
imp 55 56
all 57
imp 58 56
all 59
= 2 5
imp 61 56
all 62
imp 63 56
all 64
= 5 1
= 25 5
imp 67 56
all 68
imp 69 56
imp 66 70
all 71
all 72
v n3
+ 74 1
= 75 17
imp 76 56
all 77
imp 78 56
= 75 5
imp 80 56
all 81
imp 82 56
imp 70 83
imp 79 84
all 85
all 86
all 87
v n4
+ 89 1
= 90 74
imp 91 56
all 92
imp 93 56
+ 89 17
+ 95 1
+ 74 5
= 96 97
imp 98 56
all 99
imp 100 56
imp 70 101
imp 94 102
all 103
all 104
all 105
all 106
+ 97 1
= 108 18
imp 109 56
all 110
imp 111 56
imp 112 79
all 113
all 114
all 115
= 75 18
v n6
+ 118 74
+ 119 1
v n5
+ 121 89
= 120 122
imp 123 56
all 124
imp 125 56
+ 118 5
+ 127 1
+ 121 17
= 128 129
imp 130 56
all 131
imp 132 56
imp 126 133
imp 117 134
all 135
all 136
all 137
all 138
all 139
all 140
+ 5 17
+ 1 74
= 142 143
imp 117 144
all 145
all 146
all 147
all 148
s 97
+ 150 1
= 151 18
imp 152 56
all 153
imp 154 56
s 74
+ 156 1
= 157 17
imp 158 56
all 159
imp 160 56
imp 155 161
all 162
all 163
all 164
s 89
+ 166 1
= 167 74
imp 168 56
all 169
imp 170 56
s 95
+ 172 1
= 173 97
imp 174 56
all 175
imp 176 56
imp 70 177
imp 171 178
all 179
all 180
all 181
all 182
+ 89 121
s 184
+ 185 1
+ 74 118
= 186 187
imp 188 56
all 189
imp 190 56
+ 17 121
s 192
+ 193 1
+ 5 118
= 194 195
imp 196 56
all 197
imp 198 56
imp 191 199
imp 117 200
all 201
all 202
all 203
all 204
all 205
all 206
+ 89 74
= 129 208
+ 121 1
+ 89 5
= 210 211
imp 117 212
imp 209 213
all 214
all 215
all 216
all 217
all 218
all 219
+ 0 17
= 128 221
imp 222 56
all 223
imp 224 56
+ 17 0
s 226
+ 227 1
+ 5 121
= 228 229
imp 230 56
all 231
imp 232 56
imp 233 56
imp 225 234
imp 235 56
* 0 5
* 121 1
+ 237 238
+ 0 239
+ 74 240
* 121 5
+ 242 42
+ 89 243
+ 17 244
= 241 245
imp 246 56
all 247
imp 248 56
imp 249 56
all 250
imp 251 56
imp 252 56
imp 236 253
imp 254 56
v n7
+ 256 1
= 257 5
imp 258 56
all 259
imp 260 56
= 7 118
imp 262 56
all 263
imp 264 56
imp 265 56
imp 261 266
imp 267 56
* 118 5
+ 17 269
* 118 1
+ 121 271
= 270 272
imp 273 56
all 274
imp 275 56
imp 276 56
all 277
imp 278 56
= 226 8
imp 280 56
imp 279 281
imp 282 56
imp 283 56
imp 268 284
imp 285 56
imp 286 56
all 287
imp 288 56
imp 255 289
imp 289 255
hyp
+ 256 17
+ 293 1
+ 0 74
= 294 295
imp 296 56
all 297
imp 298 56
+ 74 0
s 300
+ 301 1
+ 17 118
= 302 303
imp 304 56
all 305
imp 306 56
imp 307 56
imp 299 308
imp 309 56
+ 237 271
+ 0 311
+ 89 312
+ 269 42
+ 121 314
+ 74 315
= 313 316
imp 317 56
all 318
imp 319 56
imp 320 56
all 321
imp 322 56
imp 323 56
imp 310 324
imp 325 56
+ 256 0
+ 327 1
+ 0 5
= 328 329
imp 330 56
all 331
imp 332 56
= 13 221
= 8 295
v n8
+ 336 0
+ 337 1
= 338 221
imp 339 56
all 340
imp 341 56
+ 336 5
+ 343 1
+ 0 89
= 344 345
imp 346 56
all 347
imp 348 56
imp 342 349
imp 335 350
= 25 329
v n9
+ 353 0
+ 354 1
= 355 295
imp 356 56
all 357
imp 358 56
+ 353 5
+ 360 1
= 361 221
imp 362 56
all 363
imp 364 56
imp 359 365
imp 352 366
all 367
v n10
+ 369 74
+ 370 1
= 371 345
imp 372 56
all 373
imp 374 56
+ 369 5
+ 376 1
= 377 221
imp 378 56
all 379
imp 380 56
imp 375 381
imp 117 382
all 383
all 384
v n11
+ 386 74
+ 387 1
= 388 345
imp 389 56
all 390
imp 391 56
+ 386 5
+ 393 1
= 394 221
imp 395 56
all 396
imp 397 56
imp 392 398
imp 117 399
all 400
all 401
all 402
v n12
+ 404 74
+ 405 1
= 406 122
imp 407 56
all 408
imp 409 56
+ 404 5
+ 411 1
= 412 129
imp 413 56
all 414
imp 415 56
imp 410 416
imp 117 417
all 418
all 419
all 420
all 421
spec 140 118 292
spec 422 0 423
spec 403 1 424
spec 385 0 425
spec 368 17 426
spec 351 5 427
= 90 97
+ 5 74
+ 1 89
= 430 431
imp 429 432
all 433
= 210 18
+ 1 121
= 142 436
imp 435 437
all 438
all 439
spec 148 17 292
spec 440 5 441
spec 434 1 442
spec 145 0 443
mp 280 444 292
mp 334 428 445
= 257 329
imp 447 56
all 448
imp 449 56
= 328 256
imp 451 56
all 452
imp 453 56
= 338 336
imp 455 56
all 456
imp 457 56
+ 336 1
= 459 5
imp 460 56
all 461
imp 462 56
= 338 5
imp 464 56
all 465
imp 466 56
imp 463 467
imp 458 468
= 355 17
imp 470 56
all 471
imp 472 56
= 355 5
imp 474 56
all 475
imp 476 56
imp 70 477
imp 473 478
all 479
+ 118 0
spec 87 481 292
spec 480 118 482
spec 469 2 483
= 481 118
= 327 1
imp 486 467
spec 72 481 292
spec 487 118 488
add0 118
law 490
mp 485 489 491
mp 454 484 492
= 8 329
imp 494 56
all 495
imp 496 56
= 459 17
imp 498 56
all 499
imp 500 56
imp 70 463
imp 501 502
+ 353 1
= 504 17
imp 505 56
all 506
imp 507 56
= 504 5
imp 509 56
all 510
imp 511 56
imp 70 512
imp 508 513
all 514
spec 87 118 292
spec 515 1 516
spec 503 2 517
mp 261 518 292
= 1 2
spec 72 1 292
spec 71 2 521
= 1 329
spec 3 1 292
refl 2
law 525
subst 523 2 1 524 526
mp 520 522 527
mp 497 519 528
mp 450 493 529
mp 333 446 530
mp 299 292 531
+ 5 0
s 533
+ 534 1
+ 0 118
= 535 536
imp 537 56
all 538
imp 539 56
+ 0 256
= 228 541
imp 542 56
all 543
imp 544 56
+ 89 0
s 546
+ 547 1
+ 5 256
= 548 549
imp 550 56
all 551
imp 552 56
imp 545 553
imp 335 554
+ 0 336
= 302 556
imp 557 56
all 558
imp 559 56
+ 5 336
= 228 561
imp 562 56
all 563
imp 564 56
imp 560 565
imp 352 566
all 567
+ 74 353
= 548 569
imp 570 56
all 571
imp 572 56
+ 5 353
= 228 574
imp 575 56
all 576
imp 577 56
imp 573 578
imp 117 579
all 580
all 581
+ 74 369
= 548 583
imp 584 56
all 585
imp 586 56
+ 5 369
= 228 588
imp 589 56
all 590
imp 591 56
imp 587 592
imp 117 593
all 594
all 595
all 596
+ 74 386
= 186 598
imp 599 56
all 600
imp 601 56
+ 5 386
= 194 603
imp 604 56
all 605
imp 606 56
imp 602 607
imp 117 608
all 609
all 610
all 611
all 612
spec 206 121 292
spec 613 0 614
spec 597 1 615
spec 582 0 616
spec 568 17 617
spec 555 5 618
mp 334 619 445
= 7 536
imp 621 56
all 622
imp 623 56
= 535 6
imp 625 56
all 626
imp 627 56
s 17
= 228 629
imp 630 56
all 631
imp 632 56
+ 629 1
= 634 5
imp 635 56
all 636
imp 637 56
= 228 5
imp 639 56
all 640
imp 641 56
imp 638 642
imp 633 643
+ 0 121
= 302 17
imp 646 56
all 647
imp 648 56
= 302 5
imp 650 56
all 651
imp 652 56
imp 70 653
imp 649 654
all 655
s 1
+ 1 0
s 658
spec 87 659 292
spec 656 657 660
spec 644 645 661
= 659 657
= 534 1
imp 664 642
spec 72 659 292
spec 665 657 666
s 0
+ 668 1
= 1 6
= 6 1
+ 1 668
spec 15 1 292
spec 14 668 673
+ 5 668
= 1 675
= 675 1
= 534 657
add0 1
law 679
refl 659
law 681
subst 678 658 1 680 682
addS 1 0
law 684
subst 677 659 657 683 685
refl 672
law 687
subst 676 672 657 686 688
subst 671 672 669 674 689
refl 657
law 691
subst 670 657 669 690 692
subst 664 657 672 689 683
subst 664 672 669 674 694
subst 664 669 657 693 695
mp 663 667 696
mp 628 662 697
+ 118 1
= 699 536
imp 700 56
all 701
imp 702 56
= 634 256
imp 704 56
all 705
imp 706 56
imp 261 638
imp 707 708
= 157 5
imp 710 56
all 711
imp 712 56
imp 70 713
imp 161 714
all 715
spec 87 657 292
spec 716 121 717
spec 709 645 718
mp 265 719 292
= 121 645
= 118 1
imp 722 261
spec 72 121 292
spec 723 645 724
= 1 536
spec 3 121 292
refl 645
law 728
subst 726 645 121 727 729
mp 721 725 730
mp 703 720 731
mp 624 698 732
mp 540 620 733
mp 307 532 734
intro 735
mp 310 292 736
+ 17 312
+ 0 315
= 738 739
imp 740 56
all 741
imp 742 56
imp 743 56
all 744
* 256 1
+ 237 746
+ 0 747
+ 74 748
* 256 5
+ 750 42
+ 118 751
+ 0 752
= 749 753
imp 754 56
all 755
imp 756 56
imp 757 56
all 758
imp 759 56
* 336 1
+ 237 761
+ 0 762
+ 89 763
* 336 5
+ 765 42
+ 256 766
+ 0 767
= 764 768
imp 769 56
all 770
imp 771 56
imp 772 56
all 773
imp 774 56
spec 773 1 292
+ 42 269
+ 0 777
+ 17 778
+ 271 237
+ 121 780
+ 0 781
= 779 782
spec 755 5 292
* 256 17
+ 237 785
+ 0 786
+ 74 787
= 788 1
+ 74 785
= 790 1
+ 118 750
= 792 1
* 1 118
+ 794 121
* 0 17
+ 750 796
+ 118 797
+ 0 798
= 1 799
= 799 1
+ 0 795
spec 3 795 292
= 799 2
= 798 1
+ 121 794
+ 1 118
= 699 807
spec 15 121 292
spec 808 794 809
= 798 699
= 797 1
+ 794 0
add0 794
law 814
+ 794 237
* 5 256
+ 817 796
+ 817 1
= 818 819
spec 43 5 292
refl 816
law 822
subst 820 237 0 821 823
+ 1 796
= 797 825
* 1 256
= 746 827
spec 53 118 292
spec 828 1 829
refl 780
law 831
subst 826 271 794 830 832
subst 812 816 813 824 833
subst 812 813 794 815 834
refl 781
law 836
subst 811 780 794 835 837
subst 805 806 795 810 838
refl 782
law 840
subst 804 781 795 839 841
subst 801 802 795 803 842
subst 800 782 795 843 841
= 792 699
refl 272
law 846
subst 845 271 794 830 847
subst 793 806 795 810 848
subst 793 795 782 844 849
subst 791 272 782 850 292
* 5 118
+ 852 17
= 1 790
+ 17 852
= 75 143
spec 15 17 292
spec 856 852 857
= 790 75
spec 828 5 829
refl 270
law 861
subst 859 269 852 860 862
subst 791 855 853 858 863
subst 854 270 853 864 862
= 788 75
= 787 1
+ 0 852
spec 3 852 292
= 787 2
= 786 1
+ 0 269
+ 0 785
= 873 2
refl 872
law 875
subst 874 269 852 860 876
+ 1 785
= 786 878
spec 43 1 292
refl 777
law 881
subst 879 42 0 880 882
subst 871 872 868 877 883
subst 871 868 852 869 884
refl 778
law 886
subst 870 777 852 885 887
subst 867 868 852 869 888
refl 779
law 890
subst 866 778 852 889 891
subst 789 855 853 858 892
subst 789 853 270 865 893
subst 789 270 782 851 894
mp 783 784 895
intro 896
mp 757 776 897
intro 898
mp 775 292 899
intro 900
gen 901
mp 275 292 902
intro 903
dne 904
mp 760 292 905
intro 906
gen 907
mp 278 292 908
intro 909
dne 910
+ 121 748
+ 89 752
= 912 913
imp 914 56
all 915
imp 916 56
imp 917 56
all 918
imp 919 56
+ 118 763
+ 121 767
= 921 922
imp 923 56
all 924
imp 925 56
imp 926 56
all 927
imp 928 56
+ 796 746
+ 0 930
+ 121 931
+ 785 42
+ 118 933
+ 89 934
= 932 935
imp 936 56
all 937
imp 938 56
spec 927 5 292
spec 937 1 292
+ 74 17
= 546 942
+ 121 0
= 944 208
+ 785 237
+ 118 946
+ 0 947
= 75 948
+ 89 947
= 210 950
imp 949 951
imp 945 952
= 481 122
= 90 329
+ 121 5
= 699 956
imp 955 957
imp 954 958
all 959
+ 118 121
= 293 961
= 257 127
imp 435 963
imp 962 964
all 965
all 966
+ 336 17
+ 256 74
= 968 969
+ 256 5
= 459 971
imp 117 972
imp 970 973
all 974
all 975
all 976
+ 353 17
= 978 208
= 504 211
imp 117 980
imp 979 981
all 982
all 983
all 984
all 985
spec 219 89 292
spec 986 74 987
spec 977 17 988
spec 967 0 989
spec 960 315 990
spec 953 312 991
mp 943 992 292
mp 740 993 292
mp 317 941 994
intro 995
mp 939 940 996
intro 997
mp 929 292 998
intro 999
gen 1000
mp 742 292 1001
intro 1002
dne 1003
mp 920 292 1004
intro 1005
gen 1006
mp 745 911 1007
intro 1008
dne 1009
mp 323 737 1010
intro 1011
intro 1012
mp 265 292 292
intro 1014
intro 1015
mp 267 292 1016
intro 1017
dne 1018
mp 265 1013 1019
intro 1020
mp 261 292 292
intro 1022
intro 1023
mp 267 292 1024
intro 1025
dne 1026
mp 261 1021 1027
intro 1028
mp 268 1029 292
intro 1030
mp 280 292 292
intro 1032
intro 1033
mp 282 292 1034
intro 1035
dne 1036
mp 280 1031 1037
intro 1038
mp 279 292 292
intro 1040
intro 1041
mp 282 292 1042
intro 1043
dne 1044
mp 279 1039 1045
intro 1046
mp 283 292 292
intro 1048
intro 1049
mp 285 292 1050
intro 1051
dne 1052
mp 283 1047 1053
intro 1054
mp 268 292 292
intro 1056
intro 1057
mp 285 292 1058
intro 1059
dne 1060
mp 268 1055 1061
intro 1062
mp 286 1063 292
mp 326 292 1064
intro 1065
gen 1066
mp 288 292 1067
intro 1068
dne 1069
intro 1070
mp 291 292 1071
= 8 17
imp 1073 56
all 1074
= 128 17
imp 1076 56
all 1077
imp 1078 56
= 8 127
imp 1080 56
all 1081
imp 1082 56
= 25 293
imp 1084 56
all 1085
imp 1086 56
= 294 5
imp 1088 56
all 1089
imp 1090 56
imp 1091 70
imp 1087 1092
spec 87 1 292
spec 86 210 1094
spec 1093 5 1095
+ 329 1
= 1097 127
imp 1098 56
all 1099
imp 1100 56
= 25 221
imp 1102 56
all 1103
imp 1104 56
+ 221 1
= 1106 5
imp 1107 56
all 1108
imp 1109 56
imp 1110 70
imp 1105 1111
spec 86 2 1094
spec 1112 210 1113
mp 497 1114 528
= 128 127
imp 1116 56
all 1117
imp 1118 56
= 1106 293
imp 1120 56
all 1121
imp 1122 56
imp 1091 1110
imp 1123 1124
+ 295 1
= 1126 17
imp 1127 56
all 1128
imp 1129 56
= 1126 5
imp 1131 56
all 1132
imp 1133 56
imp 70 1134
imp 1130 1135
all 1136
spec 87 2 292
spec 1137 210 1138
spec 1125 210 1139
= 2 118
imp 1141 56
all 1142
imp 1143 56
= 2 256
imp 1145 56
all 1146
imp 1147 56
= 1106 971
imp 1149 56
all 1150
imp 1151 56
imp 70 1152
imp 1148 1153
= 2 336
imp 1155 56
all 1156
imp 1157 56
= 1106 343
imp 1159 56
all 1160
imp 1161 56
imp 70 1162
imp 1158 1163
all 1164
= 2 74
imp 1166 56
all 1167
imp 1168 56
= 1106 97
imp 1170 56
all 1171
imp 1172 56
imp 70 1173
imp 1169 1174
all 1175
all 1176
spec 106 0 292
spec 1177 121 1178
spec 1165 1 1179
spec 1154 1 1180
spec 64 121 292
mp 1144 1181 1182
spec 59 1 292
mp 59 1183 1184
mp 1101 1140 1185
= 210 210
= 127 1
imp 1188 1091
spec 72 210 292
spec 1189 210 1190
refl 210
law 1192
mp 1187 1191 1193
mp 1119 1186 1194
mp 1101 1115 1195
mp 1083 1096 1196
= 294 293
imp 1198 56
all 1199
imp 1200 56
imp 1091 1091
imp 1201 1202
+ 336 74
+ 1204 1
= 1205 17
imp 1206 56
all 1207
imp 1208 56
= 1205 5
imp 1210 56
all 1211
imp 1212 56
imp 70 1213
imp 1209 1214
all 1215
spec 87 210 292
spec 1216 210 1217
spec 1203 5 1218
mp 1119 1219 1194
= 1106 17
imp 1221 56
all 1222
imp 1223 56
imp 1134 1091
imp 299 1225
spec 1216 329 1217
spec 1226 5 1227
mp 225 1228 292
= 329 5
= 221 1
imp 1231 1134
spec 72 329 292
spec 1232 5 1233
spec 3 5 292
mp 1230 1234 1235
mp 1224 1229 1236
mp 1079 1220 1237
mp 1079 1197 1238
= 7 256
imp 1240 56
all 1241
imp 1242 56
imp 1243 56
imp 463 1244
imp 1245 56
+ 17 750
+ 118 746
= 1247 1248
imp 1249 56
all 1250
imp 1251 56
imp 1252 56
all 1253
imp 1254 56
= 300 25
imp 1256 56
imp 1255 1257
imp 1258 56
imp 1259 56
imp 1246 1260
imp 1261 56
imp 1262 56
all 1263
imp 1264 56
spec 1263 1 292
= 328 5
imp 1267 56
all 1268
imp 1269 56
= 257 327
imp 1271 56
all 1272
imp 1273 56
= 459 337
imp 1275 56
all 1276
imp 1277 56
imp 467 463
imp 1278 1279
spec 515 481 516
spec 1280 1 1281
= 118 481
= 256 1
imp 1284 463
spec 72 118 292
spec 1285 481 1286
= 1 327
refl 481
law 1289
subst 1288 481 118 491 1290
mp 1283 1287 1291
mp 1274 1282 1292
= 1097 5
imp 1294 56
all 1295
imp 1296 56
imp 1110 467
imp 342 1298
spec 480 2 482
spec 1299 1 1300
= 1205 345
imp 1302 56
all 1303
imp 1304 56
= 344 221
imp 1306 56
all 1307
imp 1308 56
imp 1305 1309
imp 117 1310
+ 353 89
+ 1312 1
= 1313 645
imp 1314 56
all 1315
imp 1316 56
imp 1317 365
imp 429 1318
all 1319
= 371 536
imp 1321 56
all 1322
imp 1323 56
imp 1324 381
imp 435 1325
all 1326
all 1327
spec 403 17 424
spec 1328 5 1329
spec 1320 1 1330
spec 1311 0 1331
mp 280 1332 292
mp 299 1333 292
mp 333 1301 1334
= 329 1
imp 1336 1110
spec 72 2 292
spec 1337 1 1338
mp 3 1339 524
mp 1297 1335 1340
mp 1270 1293 1341
mp 261 292 1342
= 535 118
imp 1344 56
all 1345
imp 1346 56
= 7 534
imp 1348 56
all 1349
imp 1350 56
= 634 227
imp 1352 56
all 1353
imp 1354 56
imp 642 638
imp 1355 1356
spec 716 659 717
spec 1357 121 1358
= 657 659
imp 671 638
spec 72 657 292
spec 1361 659 1362
= 1 534
subst 1364 659 669 695 682
subst 671 669 659 1365 690
mp 1360 1363 1366
mp 1351 1359 1367
+ 536 1
= 1369 118
imp 1370 56
all 1371
imp 1372 56
+ 541 1
= 1374 5
imp 1375 56
all 1376
imp 1377 56
imp 1378 642
imp 545 1379
spec 656 645 660
spec 1380 121 1381
+ 74 256
= 548 1383
imp 1384 56
all 1385
imp 1386 56
= 228 549
imp 1388 56
all 1389
imp 1390 56
imp 1387 1391
imp 117 1392
s 944
+ 1394 1
+ 89 336
= 1395 1396
imp 1397 56
all 1398
imp 1399 56
imp 1400 565
imp 429 1401
all 1402
s 481
+ 1404 1
= 1405 569
imp 1406 56
all 1407
imp 1408 56
imp 1409 578
imp 435 1410
all 1411
all 1412
spec 597 17 615
spec 1413 5 1414
spec 1403 1 1415
spec 1393 0 1416
mp 280 1417 292
mp 307 1418 292
mp 540 1382 1419
= 645 121
= 536 1
imp 1422 1378
spec 72 645 292
spec 1423 121 1424
mp 1421 1425 727
mp 1373 1420 1426
mp 1347 1368 1427
mp 265 1343 1428
intro 1429
mp 268 292 1430
+ 74 750
= 1432 1248
imp 1433 56
all 1434
imp 1435 56
imp 1436 56
all 1437
imp 1438 56
+ 89 765
+ 256 761
= 1440 1441
imp 1442 56
all 1443
imp 1444 56
imp 1445 56
all 1446
imp 1447 56
spec 1446 1 292
+ 17 271
+ 121 269
= 1450 1451
spec 1434 5 292
= 1432 1
+ 780 0
+ 17 1455
+ 797 0
+ 74 1457
= 1458 1
+ 796 750
+ 0 1460
+ 74 1461
= 1462 1
= 948 1
+ 852 121
+ 118 785
= 1 1466
= 1466 1
+ 121 852
spec 808 852 809
= 1466 699
refl 1451
law 1472
subst 1471 269 852 860 1473
subst 1468 1469 1465 1470 1474
subst 1467 1451 1465 1475 1473
+ 0 1465
spec 3 1465 292
= 948 2
= 947 1
= 947 699
= 946 1
+ 852 0
add0 852
law 1484
+ 852 42
* 17 256
+ 1487 237
+ 1487 1
= 1488 1489
refl 1486
law 1491
subst 1490 42 0 880 1492
+ 1 237
= 946 1494
refl 314
law 1496
subst 1495 269 852 860 1497
subst 1482 1486 1483 1493 1498
subst 1482 1483 852 1485 1499
refl 315
law 1501
subst 1481 314 852 1500 1502
subst 1480 1469 1465 1470 1503
refl 739
law 1505
subst 1479 315 1465 1504 1506
subst 1464 1477 1465 1478 1507
subst 1464 1465 1451 1476 1508
subst 1463 739 1451 1509 292
+ 794 17
= 1 1462
+ 17 794
spec 856 794 857
= 1462 75
= 1461 1
+ 0 794
spec 3 794 292
= 1461 2
= 1460 1
+ 0 271
+ 0 750
= 1522 2
refl 1521
law 1524
subst 1523 271 794 830 1525
+ 1 750
= 1460 1527
refl 311
law 1529
subst 1528 237 0 821 1530
subst 1520 1521 1517 1526 1531
subst 1520 1517 794 1518 1532
refl 312
law 1534
subst 1519 311 794 1533 1535
subst 1516 1517 794 1518 1536
refl 738
law 1538
subst 1515 312 794 1537 1539
subst 1463 1513 1511 1514 1540
subst 1512 738 1511 1541 1539
= 1458 75
= 1457 1
= 1457 658
refl 1455
law 1546
subst 1545 780 794 835 1547
subst 1544 813 794 815 1548
refl 1456
law 1550
subst 1543 1455 794 1549 1551
subst 1459 1513 1511 1514 1552
subst 1459 1511 738 1542 1553
subst 1459 738 1451 1510 1554
= 1 1458
subst 1556 1456 1511 1553 1551
= 1432 75
refl 1450
law 1559
subst 1558 271 794 830 1560
subst 1454 1513 1511 1514 1561
subst 1454 1511 1456 1557 1562
subst 1454 1456 1451 1555 1563
mp 1452 1453 1564
intro 1565
mp 1436 1449 1566
intro 1567
intro 1568
+ 17 74
= 1570 345
+ 74 89
= 1572 645
imp 951 949
imp 1573 1574
= 184 536
imp 957 955
imp 1576 1577
all 1578
= 129 541
= 257 18
= 210 329
imp 1581 1582
imp 1580 1583
all 1584
all 1585
+ 118 17
= 1587 295
= 699 329
imp 117 1589
imp 1588 1590
all 1591
all 1592
all 1593
= 293 208
= 257 211
imp 117 1596
imp 1595 1597
all 1598
all 1599
all 1600
all 1601
spec 219 17 292
spec 1602 0 1603
spec 1594 89 1604
spec 1586 74 1605
spec 1579 315 1606
spec 1575 312 1607
= 210 208
= 1572 436
imp 1609 1610
= 229 807
imp 957 1612
all 1613
+ 1 256
= 142 1615
imp 1581 1616
all 1617
all 1618
spec 148 89 292
spec 1619 74 1620
spec 1614 17 1621
spec 1611 0 1622
mp 943 1623 292
mp 1571 1608 1624
mp 317 1625 292
mp 740 1569 1626
mp 1448 292 1627
intro 1628
gen 1629
mp 319 292 1630
intro 1631
dne 1632
mp 1439 292 1633
intro 1634
gen 1635
mp 322 292 1636
intro 1637
dne 1638
mp 279 292 1639
mp 280 1640 292
intro 1641
mp 283 1431 1642
intro 1643
mp 286 1266 1644
intro 1645
intro 1646
= 300 1
= 74 1
refl 8
law 1650
= 1 18
subst 1652 8 17 292 1651
subst 1649 8 8 1651 1653
add0 17
law 1655
subst 1648 17 8 1654 1656
mp 280 1647 1657
mp 1265 292 1658
intro 1659
gen 1660
mp 1075 1239 1661
intro 1662
dne 1663
intro 1664
mp 233 292 292
intro 1666
intro 1667
mp 235 292 1668
intro 1669
dne 1670
mp 233 1665 1671
intro 1672
mp 225 292 292
intro 1674
intro 1675
mp 235 292 1676
intro 1677
dne 1678
mp 225 1673 1679
intro 1680
mp 236 1681 292
intro 1682
mp 252 292 292
intro 1684
intro 1685
mp 254 292 1686
intro 1687
dne 1688
mp 252 1683 1689
intro 1690
mp 236 292 292
intro 1692
intro 1693
mp 254 292 1694
intro 1695
dne 1696
mp 236 1691 1697
intro 1698
mp 255 1699 292
intro 1700
mp 290 1072 1701
intro 1702
gen 1703
gen 1704
gen 1705
gen 1706
gen 1707
gen 1708
intro 1709
+ 210 942
+ 211 942
= 1711 1712
+ 129 1
= 128 1714
= 127 129
imp 1715 1716
= 294 8
= 293 5
imp 1718 1719
all 1720
spec 40 210 292
spec 1721 211 1722
spec 1717 942 1723
mp 1713 1724 292
intro 1725
+ 127 208
= 1727 1
+ 129 75
+ 119 211
= 1730 1
+ 208 18
+ 122 942
= 1733 1
+ 17 1572
+ 5 1735
+ 129 208
= 1 1737
= 1737 1
+ 5 89
+ 1740 1570
+ 192 1572
= 1742 1
+ 89 1570
+ 5 1744
+ 121 1572
+ 17 1746
= 1747 25
= 1746 1
+ 17 208
+ 74 122
= 1751 75
= 210 436
spec 15 89 292
spec 1753 74 1754
refl 1750
law 1756
subst 1752 208 1572 1755 1757
+ 121 75
+ 74 210
= 1759 1760
+ 118 8
+ 5 699
= 1762 1763
all 1764
spec 34 89 292
spec 1765 17 1766
spec 1761 74 1767
subst 1749 1750 1735 1758 1768
refl 1745
law 1770
subst 1748 1744 1735 1769 1771
+ 192 1
+ 17 210
= 1773 1774
+ 74 8
= 108 1776
all 1777
spec 23 5 292
spec 1778 89 1779
spec 1775 1570 1780
subst 1743 1745 1736 1772 1781
+ 1740 942
+ 192 208
= 1784 1773
= 90 431
spec 15 74 292
spec 1786 17 1787
refl 1783
law 1789
subst 1785 942 1570 1788 1790
+ 1 208
= 1737 1792
spec 1753 5 1754
refl 1712
law 1795
subst 1793 211 1740 1794 1796
subst 1739 1783 1741 1791 1797
subst 1739 1741 1736 1782 1798
subst 1738 1712 1736 1799 1796
+ 1572 142
+ 184 1570
= 1802 1
+ 17 89
+ 5 1804
+ 74 1805
+ 74 121
+ 17 1807
+ 89 1808
= 1809 1
+ 74 1804
+ 5 1811
+ 89 1807
+ 17 1813
= 1814 25
+ 89 75
+ 74 90
= 1816 1817
+ 121 8
+ 5 210
= 1819 1820
all 1821
spec 34 74 292
spec 1822 17 1823
spec 1818 89 1824
refl 1812
law 1826
subst 1815 1811 1735 1825 1827
+ 89 25
+ 17 90
= 1829 1830
spec 1822 5 1823
spec 1831 1804 1832
subst 1810 1812 1736 1828 1833
+ 89 142
+ 74 1835
+ 121 1570
+ 89 1837
= 1838 90
= 1837 1
+ 5 95
+ 121 74
+ 17 1842
= 1843 25
spec 1753 17 1754
refl 1841
law 1846
subst 1844 95 1804 1845 1847
+ 121 25
= 1849 1774
spec 1765 5 1766
spec 1850 17 1851
subst 1840 1841 1805 1848 1852
refl 1836
law 1854
subst 1839 1835 1805 1853 1855
+ 184 1
+ 89 210
= 1857 1858
+ 956 1
= 1860 1819
all 1861
spec 23 74 292
spec 1862 89 1863
spec 1859 142 1864
subst 1803 1836 1806 1856 1865
subst 1803 1806 1736 1834 1866
+ 1572 18
+ 184 942
= 1869 1857
spec 856 5 857
refl 1868
law 1872
subst 1870 18 142 1871 1873
+ 1 942
= 1733 1875
refl 1732
law 1877
subst 1876 208 1572 1755 1878
subst 1734 1868 1801 1874 1879
subst 1734 1801 1736 1867 1880
subst 1734 1736 1712 1800 1881
+ 1 211
= 1883 1733
= 1 119
refl 129
law 1886
subst 1885 129 208 292 1887
+ 122 1
= 1889 1733
= 1 211
refl 75
law 1892
subst 1891 75 18 292 1893
subst 1890 18 75 1894 1878
subst 1884 208 129 1888 1895
subst 1731 1732 1712 1882 1896
+ 1 1808
= 1 1730
+ 192 143
+ 187 1740
= 1901 1
+ 1 1807
+ 17 1903
+ 5 75
= 1776 1905
+ 89 8
+ 5 90
= 1907 1908
all 1909
spec 34 17 292
spec 1910 1 1911
spec 1906 1807 1912
+ 121 143
+ 17 1914
+ 118 1740
+ 74 1916
= 1917 75
= 1916 1
+ 1 1842
+ 118 89
+ 5 1921
= 1922 8
spec 808 74 809
refl 1920
law 1925
subst 1923 1842 1807 1924 1926
+ 256 8
+ 5 257
= 1928 1929
all 1930
spec 34 121 292
spec 1931 1 1932
spec 1764 74 1933
subst 1919 1920 1903 1927 1934
refl 1915
law 1936
subst 1918 1914 1903 1935 1937
+ 187 1
+ 74 699
= 1939 1940
+ 211 1
= 1942 1907
all 1943
spec 23 17 292
spec 1944 121 1945
spec 1941 143 1946
subst 1902 1915 1904 1938 1947
subst 1902 1904 1898 1913 1948
+ 192 75
+ 187 211
= 1951 1939
spec 1786 1 1787
refl 1950
law 1954
subst 1952 75 143 1953 1955
= 1730 1883
spec 808 17 809
refl 1729
law 1959
subst 1957 129 192 1958 1960
subst 1731 1950 1900 1956 1961
subst 1731 1900 1898 1949 1962
subst 1899 1729 1898 1963 1960
+ 436 1570
+ 195 1572
= 1966 1
+ 1 1837
+ 118 1572
+ 5 1969
= 1970 8
= 1969 1
+ 74 1921
= 1973 75
refl 1843
law 1975
subst 1974 1842 1807 1924 1976
+ 118 75
= 1978 1940
spec 1931 17 1932
spec 1979 74 1980
subst 1972 1843 1808 1977 1981
refl 1968
law 1983
subst 1971 1837 1808 1982 1984
+ 195 1
= 1986 1763
spec 23 1 292
spec 22 121 1988
spec 1987 1570 1989
subst 1967 1968 1898 1985 1990
+ 436 942
+ 195 208
= 1993 1986
refl 1992
law 1995
subst 1994 942 1570 1788 1996
= 1727 1792
spec 808 1 809
refl 1711
law 2000
subst 1998 210 436 1999 2001
subst 1728 1992 1965 1997 2002
subst 1728 1965 1898 1991 2003
subst 1728 1898 1729 1964 2004
subst 1728 1729 1712 1897 2005
mp 1713 1726 2006
intro 2007
intro 2008
gen 2009
gen 2010
gen 2011
gen 2012
gen 2013
gen 2014
mp 220 1710 2015
intro 2016
+ 192 74
s 2018
+ 2019 1
+ 195 74
= 2020 2021
imp 2022 56
all 2023
imp 2024 56
+ 187 5
s 2026
+ 2027 1
+ 17 256
+ 2029 5
= 2028 2030
imp 2031 56
all 2032
imp 2033 56
s 187
+ 2035 1
= 2036 2029
imp 2037 56
all 2038
imp 2039 56
imp 2034 2040
+ 89 256
+ 2042 5
s 2043
+ 2044 1
= 2045 18
imp 2046 56
all 2047
imp 2048 56
s 2042
+ 2050 1
= 2051 17
imp 2052 56
all 2053
imp 2054 56
imp 2049 2055
all 2056
spec 164 1740 292
spec 2057 436 2058
spec 2041 17 2059
+ 184 5
s 2061
+ 2062 1
= 2063 2021
imp 2064 56
all 2065
imp 2066 56
= 2020 2062
imp 2068 56
all 2069
imp 2070 56
+ 187 89
s 2072
+ 2073 1
+ 121 118
+ 2075 17
s 2076
= 2074 2077
imp 2078 56
all 2079
imp 2080 56
+ 2077 1
= 2082 5
imp 2083 56
all 2084
imp 2085 56
= 2074 5
imp 2087 56
all 2088
imp 2089 56
imp 2086 2090
imp 2081 2091
+ 436 17
+ 2042 121
s 2094
+ 2095 1
= 2096 17
imp 2097 56
all 2098
imp 2099 56
= 2096 5
imp 2101 56
all 2102
imp 2103 56
imp 70 2104
imp 2100 2105
all 2106
+ 1572 1
s 2108
+ 1740 17
s 2110
spec 87 2111 292
spec 2107 2109 2112
spec 2092 2093 2113
= 2111 2109
= 2019 1
imp 2116 2090
spec 72 2111 292
spec 2117 2109 2118
= 2019 657
= 2018 1
+ 89 18
+ 121 942
= 2123 1
+ 121 211
= 2125 1
+ 1 1572
= 1 2061
= 2061 1
+ 74 431
spec 1822 1 1823
spec 1909 89 2131
+ 89 956
= 2133 90
spec 1753 1 1754
refl 1817
law 2136
subst 2134 90 431 2135 2137
spec 1859 1 1864
subst 2129 1817 2130 2138 2139
subst 2129 2130 2127 2132 2140
refl 2108
law 2142
subst 2128 2108 2127 2141 2143
+ 89 143
+ 121 1740
= 2146 1
+ 5 122
= 2148 8
refl 1792
law 2150
subst 2149 208 1572 1755 2151
spec 1765 1 1766
spec 1821 74 2153
subst 2147 1792 2127 2152 2154
= 2125 210
refl 1816
law 2157
subst 2156 75 143 1953 2158
subst 2126 2145 2127 2155 2159
subst 2126 2127 2108 2144 2160
= 2123 210
refl 2122
law 2163
subst 2162 18 75 1894 2164
subst 2124 1816 2108 2161 2165
= 1 2123
subst 2162 18 142 1871 2164
subst 2124 1835 1805 1853 2168
subst 2167 2122 1805 2169 2164
spec 1775 17 1780
subst 2121 1841 1805 1848 2171
subst 2121 1805 2122 2170 2172
subst 2121 2122 2108 2166 2173
refl 2111
law 2175
subst 2120 2110 2108 2174 2176
mp 2115 2119 2177
mp 2071 2114 2178
+ 2026 1
= 2180 2021
imp 2181 56
all 2182
imp 2183 56
= 2063 2026
imp 2185 56
all 2186
imp 2187 56
+ 2042 17
= 2082 2189
imp 2190 56
all 2191
imp 2192 56
+ 2189 1
= 2194 5
imp 2195 56
all 2196
imp 2197 56
imp 2198 2086
imp 2193 2199
+ 118 256
+ 2201 74
s 2202
+ 2203 1
= 2204 17
imp 2205 56
all 2206
imp 2207 56
= 2204 5
imp 2209 56
all 2210
imp 2211 56
imp 70 2212
imp 2208 2213
all 2214
spec 87 2109 292
spec 2215 1773 2216
spec 2200 2093 2217
s 2075
+ 2219 1
= 2220 2042
imp 2221 56
all 2222
imp 2223 56
= 2082 2043
imp 2225 56
all 2226
imp 2227 56
imp 70 2228
imp 2224 2229
s 2201
+ 2231 1
+ 121 336
= 2232 2233
imp 2234 56
all 2235
imp 2236 56
+ 2201 17
s 2238
+ 2239 1
+ 2233 5
= 2240 2241
imp 2242 56
all 2243
imp 2244 56
imp 70 2245
imp 2237 2246
all 2247
+ 256 336
s 2249
+ 2250 1
= 2251 74
imp 2252 56
all 2253
imp 2254 56
+ 2249 17
s 2256
+ 2257 1
= 2258 97
imp 2259 56
all 2260
imp 2261 56
imp 70 2262
imp 2255 2263
all 2264
all 2265
spec 182 1572 292
spec 2266 192 2267
spec 2248 1 2268
spec 2230 1 2269
mp 191 2270 292
mp 59 2271 1184
mp 2188 2218 2272
= 1773 2093
= 2026 1
imp 2275 2198
spec 72 1773 292
spec 2276 2093 2277
+ 1 192
= 1 2021
= 2021 1
+ 1 129
+ 5 119
= 2283 8
refl 2282
law 2285
subst 2284 129 192 1958 2286
spec 1987 17 1989
subst 2281 2282 2279 2287 2288
refl 2093
law 2290
subst 2280 2093 2279 2289 2291
+ 17 436
spec 1906 121 1912
+ 74 127
= 2295 75
refl 1774
law 2297
subst 2296 210 436 1999 2298
spec 1941 1 1946
subst 2275 1774 2293 2299 2300
subst 2275 2293 2279 2294 2301
subst 2275 2279 2093 2292 2302
mp 2274 2278 2303
mp 2184 2273 2304
mp 2067 2179 2305
mp 2025 2060 2306
intro 2307
intro 2308
gen 2309
gen 2310
gen 2311
gen 2312
gen 2313
gen 2314
mp 207 2017 2315
intro 2316
+ 166 17
+ 2318 1
= 2319 97
imp 2320 56
all 2321
imp 2322 56
= 173 2318
imp 2324 56
all 2325
imp 2326 56
s 1842
+ 2328 1
s 121
+ 2330 74
= 2329 2331
imp 2332 56
all 2333
imp 2334 56
+ 2331 1
= 2336 5
imp 2337 56
all 2338
imp 2339 56
= 2329 5
imp 2341 56
all 2342
imp 2343 56
imp 2340 2344
imp 2335 2345
s 1921
+ 2347 1
= 2348 17
imp 2349 56
all 2350
imp 2351 56
= 2348 5
imp 2353 56
all 2354
imp 2355 56
imp 70 2356
imp 2352 2357
all 2358
+ 156 5
spec 87 150 292
spec 2359 2360 2361
spec 2346 25 2362
= 150 2360
= 172 1
imp 2365 2344
spec 72 150 292
spec 2366 2360 2367
= 1 2318
s 90
= 167 2370
spec 11 74 292
spec 2371 5 2372
refl 2360
law 2374
subst 2369 2360 150 2373 2375
mp 2364 2368 2376
mp 2327 2363 2377
+ 2330 1
= 2379 89
imp 2380 56
all 2381
imp 2382 56
= 2336 211
imp 2384 56
all 2385
imp 2386 56
imp 83 2387
imp 2383 2388
s 118
+ 2390 1
= 2391 121
imp 2392 56
all 2393
imp 2394 56
+ 2390 17
+ 2396 1
= 2397 956
imp 2398 56
all 2399
imp 2400 56
imp 70 2401
imp 2395 2402
all 2403
s 256
+ 2405 1
= 2406 74
imp 2407 56
all 2408
imp 2409 56
+ 2405 17
+ 2411 1
= 2412 97
imp 2413 56
all 2414
imp 2415 56
imp 70 2416
imp 2410 2417
all 2418
all 2419
spec 106 156 292
spec 2420 17 2421
spec 2404 5 2422
spec 2389 1 2423
mp 171 2424 292
mp 70 2425 292
mp 2323 2378 2426
intro 2427
intro 2428
gen 2429
gen 2430
gen 2431
gen 2432
mp 183 2317 2433
intro 2434
+ 2360 1
= 2436 18
imp 2437 56
all 2438
imp 2439 56
+ 166 5
+ 2441 1
= 2442 97
imp 2443 56
all 2444
imp 2445 56
imp 2446 171
+ 2330 5
+ 2448 1
= 2449 18
imp 2450 56
all 2451
imp 2452 56
= 2379 17
imp 2454 56
all 2455
imp 2456 56
imp 2453 2457
all 2458
spec 115 629 292
spec 2459 5 2460
spec 2447 1 2461
= 2436 150
imp 2463 56
all 2464
imp 2465 56
= 2319 172
imp 2467 56
all 2468
imp 2469 56
= 173 5
imp 2471 56
all 2472
imp 2473 56
= 2319 5
imp 2475 56
all 2476
imp 2477 56
imp 2474 2478
imp 2470 2479
= 2336 17
imp 2481 56
all 2482
imp 2483 56
imp 70 2340
imp 2484 2485
all 2486
s 25
spec 87 634 292
spec 2487 2488 2489
spec 2480 8 2490
= 634 2488
= 2360 1
imp 2493 2478
spec 72 634 292
spec 2494 2488 2495
s 75
= 157 2497
spec 11 17 292
spec 2498 1 2499
mp 2492 2496 2500
mp 2466 2491 2501
mp 155 2502 292
mp 2440 2462 2503
intro 2504
gen 2505
gen 2506
gen 2507
mp 165 2435 2508
intro 2509
= 1570 1
= 942 1
subst 2512 75 143 1953 1894
= 1 942
refl 18
law 2515
subst 2514 18 142 1871 2516
subst 2511 18 143 2513 2517
intro 2518
gen 2519
gen 2520
gen 2521
gen 2522
mp 149 2510 2523
intro 2524
+ 127 74
+ 2526 1
+ 129 74
= 2527 2528
imp 2529 56
all 2530
imp 2531 56
+ 293 5
+ 2533 1
+ 119 5
= 2534 2535
imp 2536 56
all 2537
imp 2538 56
= 294 119
imp 2540 56
all 2541
imp 2542 56
imp 2539 2543
+ 1204 5
+ 2545 1
= 2546 18
imp 2547 56
all 2548
imp 2549 56
imp 2550 1209
all 2551
spec 115 210 292
spec 2552 211 2553
spec 2544 17 2554
+ 2535 1
= 2556 2528
imp 2557 56
all 2558
imp 2559 56
= 2527 2535
imp 2561 56
all 2562
imp 2563 56
+ 293 89
+ 2565 1
+ 256 89
+ 2567 17
= 2566 2568
imp 2569 56
all 2570
imp 2571 56
+ 2568 1
= 2573 5
imp 2574 56
all 2575
imp 2576 56
= 2566 5
imp 2578 56
all 2579
imp 2580 56
imp 2577 2581
imp 2572 2582
+ 211 17
+ 1204 121
+ 2585 1
= 2586 17
imp 2587 56
all 2588
imp 2589 56
= 2586 5
imp 2591 56
all 2592
imp 2593 56
imp 70 2594
imp 2590 2595
all 2596
+ 210 17
spec 87 2598 292
spec 2597 1714 2599
spec 2583 2584 2600
= 2598 1714
= 2526 1
imp 2603 2581
spec 72 2598 292
spec 2604 1714 2605
= 1 2535
= 2535 1
= 2535 13
refl 1714
law 2610
subst 2609 129 192 1958 2611
subst 2608 1773 2279 2302 2612
subst 2607 1714 2279 2613 2611
= 2526 143
refl 2598
law 2616
subst 2615 210 436 1999 2617
subst 2603 2093 2279 2289 2618
subst 2603 2279 1714 2614 2619
mp 2602 2606 2620
mp 2564 2601 2621
+ 122 5
+ 2623 1
= 2624 2528
imp 2625 56
all 2626
imp 2627 56
= 2556 2623
imp 2629 56
all 2630
imp 2631 56
+ 961 17
= 2573 2633
imp 2634 56
all 2635
imp 2636 56
+ 2633 1
= 2638 5
imp 2639 56
all 2640
imp 2641 56
imp 2642 2577
imp 2637 2643
+ 336 121
+ 2645 74
+ 2646 1
= 2647 17
imp 2648 56
all 2649
imp 2650 56
= 2647 5
imp 2652 56
all 2653
imp 2654 56
imp 70 2655
imp 2651 2656
all 2657
+ 208 1
spec 87 1714 292
spec 2658 2659 2660
spec 2644 2584 2661
+ 2567 1
= 2663 961
imp 2664 56
all 2665
imp 2666 56
+ 961 5
= 2573 2668
imp 2669 56
all 2670
imp 2671 56
imp 70 2672
imp 2667 2673
+ 2645 1
+ 256 118
= 2675 2676
imp 2677 56
all 2678
imp 2679 56
+ 2645 17
+ 2681 1
+ 2676 5
= 2682 2683
imp 2684 56
all 2685
imp 2686 56
imp 70 2687
imp 2680 2688
all 2689
+ 353 118
+ 2691 1
= 2692 74
imp 2693 56
all 2694
imp 2695 56
+ 2691 17
+ 2697 1
= 2698 97
imp 2699 56
all 2700
imp 2701 56
imp 70 2702
imp 2696 2703
all 2704
all 2705
spec 106 129 292
spec 2706 208 2707
spec 2690 1 2708
spec 2674 1 2709
mp 126 2710 292
mp 59 2711 1184
mp 2632 2662 2712
= 2659 2584
= 2623 1
imp 2715 2642
spec 72 2659 292
spec 2716 2584 2717
= 1 2528
= 2528 1
= 2528 143
refl 2584
law 2722
subst 2721 211 1740 1794 2723
subst 2720 2110 1805 2172 2724
subst 2719 2584 1805 2725 2723
subst 2124 1805 2584 2726 2169
subst 2156 75 18 292 2158
subst 2126 2122 2584 2727 2728
= 1 2125
subst 2730 1816 2127 2160 2158
= 2623 13
refl 2659
law 2733
subst 2732 208 1572 1755 2734
subst 2715 2108 2127 2141 2735
subst 2715 2127 1816 2731 2736
subst 2715 1816 2584 2729 2737
mp 2714 2718 2738
mp 2628 2713 2739
mp 2560 2622 2740
mp 2532 2555 2741
intro 2742
intro 2743
gen 2744
gen 2745
gen 2746
gen 2747
gen 2748
gen 2749
mp 141 2525 2750
intro 2751
spec 92 1 292
+ 75 5
= 2754 18
= 1942 75
= 211 74
imp 2756 2757
= 1714 8
= 129 5
imp 2759 2760
all 2761
spec 40 75 292
spec 2762 17 2763
spec 2758 5 2764
= 2584 1
+ 1 430
+ 95 5
= 1 2768
= 2768 1
+ 430 1
+ 1804 5
= 2772 1
+ 5 143
all 1906
spec 34 5 292
spec 2775 1 2776
spec 32 74 2777
+ 17 211
= 2779 25
refl 1905
law 2781
subst 2780 75 143 1953 2782
+ 1804 1
= 2784 1830
spec 1778 74 1779
spec 2785 1 2786
subst 2773 1905 2774 2783 2787
subst 2773 2774 2767 2778 2788
= 2768 13
spec 1786 5 1787
refl 108
law 2792
subst 2790 97 430 2791 2793
subst 2770 2771 2767 2789 2794
subst 2769 108 2767 2795 2793
+ 143 5
= 2110 1
+ 1 97
= 1841 8
refl 2799
law 2801
subst 2800 97 430 2791 2802
+ 1740 1
= 2804 1908
spec 22 74 1988
spec 2805 5 2806
subst 2798 2799 2767 2803 2807
+ 1 17
= 2584 2809
refl 2754
law 2811
subst 2810 75 143 1953 2812
subst 2766 2797 2767 2808 2813
subst 2766 2767 108 2796 2814
subst 2766 108 18 292 2815
mp 2755 2765 2816
mp 76 2753 2817
intro 2818
mp 94 292 2819
intro 2820
gen 2821
mp 111 292 2822
intro 2823
dne 2824
intro 2825
gen 2826
gen 2827
gen 2828
mp 116 2752 2829
intro 2830
+ 1842 1
= 2832 95
imp 2833 56
all 2834
imp 2835 56
+ 1921 1
= 2837 1842
imp 2838 56
all 2839
imp 2840 56
+ 1842 8
= 2842 95
spec 2839 8 292
+ 1921 18
= 2845 143
= 1 121
= 1 1587
refl 956
law 2849
subst 2848 956 89 292 2850
refl 89
law 2852
subst 2847 89 956 2851 2853
+ 1587 1
= 2845 2855
= 1 74
subst 1891 75 17 292 1893
refl 17
law 2859
subst 2857 17 75 2858 2860
= 2845 1
+ 5 1807
+ 1 2863
+ 956 75
+ 1587 211
= 1 2866
= 2866 1
+ 229 143
+ 303 1740
= 2870 1
+ 5 1903
spec 32 1807 2777
+ 5 1914
+ 17 1916
= 2875 25
refl 2874
law 2877
subst 2876 1914 1903 1935 2878
+ 303 1
+ 17 699
= 2880 2881
spec 1778 121 1779
spec 2882 143 2883
subst 2871 2874 2872 2879 2884
subst 2871 2872 2864 2873 2885
+ 229 75
+ 303 211
= 2888 2880
refl 2887
law 2890
subst 2889 75 143 1953 2891
= 2866 1883
spec 808 5 809
refl 2865
law 2895
subst 2893 956 229 2894 2896
subst 2868 2887 2869 2892 2897
subst 2868 2869 2864 2886 2898
subst 2867 2865 2864 2899 2896
+ 1807 13
+ 89 118
+ 2902 142
= 2903 1
+ 1 229
+ 74 2905
+ 5 303
+ 89 2907
= 2908 1
+ 74 229
+ 1 2910
+ 89 303
+ 5 2912
= 2913 8
spec 1831 121 1832
refl 2911
law 2916
subst 2914 2910 2863 2915 2917
spec 1909 229 2131
subst 2909 2911 2864 2918 2919
+ 121 13
+ 74 2921
+ 118 142
+ 89 2923
= 2924 90
= 2923 1
+ 1 956
+ 5 1587
= 2928 8
refl 2927
law 2930
subst 2929 956 229 2894 2931
spec 1764 5 1933
subst 2926 2927 2905 2932 2933
refl 2922
law 2935
subst 2925 2921 2905 2934 2936
+ 2902 1
+ 89 699
= 2938 2939
spec 1862 121 1863
spec 2940 13 2941
subst 2904 2922 2906 2937 2942
subst 2904 2906 2864 2920 2943
+ 1807 8
+ 2902 18
= 2946 2938
= 25 2809
spec 15 5 292
spec 2948 1 2949
refl 2945
law 2951
subst 2947 8 13 2950 2952
+ 1 18
= 2845 2954
refl 2842
law 2956
subst 2955 1842 1807 1924 2957
subst 2862 2945 2901 2953 2958
subst 2862 2901 2864 2944 2959
subst 2862 2864 2865 2900 2960
subst 2856 75 17 2861 2961
subst 2846 956 89 2854 2962
mp 2843 2844 2963
intro 2964
mp 2841 292 2965
intro 2966
gen 2967
mp 78 292 2968
intro 2969
dne 2970
mp 2836 292 2971
intro 2972
gen 2973
mp 93 292 2974
intro 2975
dne 2976
intro 2977
intro 2978
gen 2979
gen 2980
gen 2981
gen 2982
mp 107 2831 2983
intro 2984
= 90 17
imp 2986 56
all 2987
imp 2988 56
= 210 74
imp 2990 56
all 2991
imp 2992 56
= 1907 17
spec 2991 8 292
+ 121 18
= 2996 1
= 2996 13
= 1 89
= 1 129
refl 211
law 3001
subst 3000 211 74 292 3002
refl 74
law 3004
subst 2999 74 211 3003 3005
+ 1 1740
+ 129 5
= 1 3008
= 3008 1
+ 192 5
= 3011 1
+ 5 431
spec 32 89 2777
+ 17 956
= 3015 25
refl 1908
law 3017
subst 3016 90 431 2135 3018
spec 1775 1 1780
subst 3012 1908 3013 3019 3020
subst 3012 3013 3007 3014 3021
= 3008 13
refl 1942
law 3024
subst 3023 211 1740 1794 3025
subst 3010 2804 3007 3022 3026
subst 3009 1942 3007 3027 3025
+ 89 13
+ 121 142
= 3030 1
+ 5 129
= 3032 8
refl 1883
law 3034
subst 3033 211 1740 1794 3035
spec 1821 5 2153
subst 3031 1883 3007 3036 3037
= 2996 210
refl 1907
law 3040
subst 3039 8 13 2950 3041
subst 2997 3029 3007 3038 3042
subst 2997 3007 1942 3028 3043
subst 2998 211 74 3006 3044
subst 2997 75 17 2861 3045
mp 2994 2995 3046
intro 3047
mp 2993 292 3048
intro 3049
gen 3050
mp 78 292 3051
intro 3052
dne 3053
mp 2989 292 3054
intro 3055
gen 3056
mp 78 292 3057
intro 3058
dne 3059
intro 3060
intro 3061
gen 3062
gen 3063
gen 3064
mp 88 2985 3065
intro 3066
= 533 1
spec 68 0 292
= 226 1
add0 5
law 3071
subst 3070 5 1 292 3072
mp 3068 3069 3073
intro 3074
intro 3075
gen 3076
gen 3077
mp 73 3067 3078
intro 3079
spec 62 1 292
mp 3 3081 524
intro 3082
gen 3083
mp 65 3080 3084
intro 3085
= 658 1
spec 57 0 292
mp 3087 3088 680
intro 3089
gen 3090
mp 60 3086 3091
intro 3092
* 5 657
* 657 5
= 3094 3095
imp 52 3096
all 3097
* 1 0
= 3099 42
ind 52
* 5 0
= 3102 1
= 1 237
refl 42
law 3105
subst 3104 42 0 880 3106
mul0 1
law 3108
subst 3103 0 42 3107 3109
mp 3100 3101 3110
* 17 6
= 3112 1
+ 46 5
* 17 5
+ 3115 17
= 3116 1
+ 51 5
* 6 17
= 1 3119
spec 49 1 292
spec 48 5 3121
refl 3095
law 3123
subst 3120 3095 3118 3122 3124
= 3116 2809
refl 3114
law 3127
subst 3126 46 51 292 3128
subst 3117 3118 3095 3125 3129
mulS 5 1
law 3131
subst 3113 3114 3095 3130 3132
intro 3133
gen 3134
mp 3098 3111 3135
gen 3136
mp 54 3093 3137
intro 3138
* 6 657
+ 3094 657
= 3140 3141
imp 48 3142
all 3143
* 657 0
+ 3099 0
= 3145 3146
ind 48
* 6 0
= 3149 1
= 0 1
+ 3102 0
= 1 3152
add0 3099
law 3154
refl 3146
law 3156
subst 3153 3146 3099 3155 3157
= 1 3102
refl 3099
law 3160
subst 3159 3099 0 3109 3161
subst 3151 3099 3146 3158 3162
mul0 657
law 3164
subst 3150 0 3146 3163 3165
mp 3147 3148 3166
* 629 6
= 3168 1
+ 45 6
* 629 5
+ 3171 629
= 3172 1
+ 47 6
+ 3115 5
+ 3175 629
= 3176 1
+ 47 5
s 3178
+ 3175 17
s 3180
= 3181 1
+ 3114 1
s 3183
+ 3116 5
s 3185
= 3186 1
+ 3114 657
+ 3116 6
+ 1 6
= 3189 3190
= 1 3112
refl 3094
law 3193
subst 3192 3094 3114 3132 3194
refl 3188
law 3196
subst 3191 3114 3094 3195 3197
= 1 3189
addS 3114 1
law 3200
subst 3199 3188 3184 3201 3197
subst 3187 3188 3141 3198 3202
= 3181 657
+ 3175 1
+ 3115 1
+ 3206 5
= 3205 3207
* 74 17
+ 3209 5
+ 3210 1
+ 3209 1
+ 3212 5
= 3211 3213
all 3214
spec 29 46 292
spec 3215 1 3216
spec 3208 5 3217
refl 3179
law 3219
subst 3204 3178 3183 3218 3220
subst 3182 3184 3141 3203 3221
addS 47 5
law 3223
subst 3177 3179 3141 3222 3224
+ 1 629
= 3172 3226
refl 3170
law 3228
subst 3227 45 47 292 3229
subst 3173 3174 3141 3225 3230
mulS 6 1
law 3232
subst 3169 3170 3141 3231 3233
intro 3234
gen 3235
mp 3144 3167 3236
gen 3237
mp 50 3139 3238
intro 3239
* 0 657
= 3241 0
imp 43 3242
all 3243
* 0 0
= 3245 0
ind 43
mul0 0
law 3248
mp 3246 3247 3249
* 0 6
= 3251 1
+ 42 0
+ 237 0
= 3254 1
add0 42
law 3256
subst 3255 42 0 292 3257
mulS 0 1
law 3259
subst 3252 3253 0 3258 3260
intro 3261
gen 3262
mp 3244 3250 3263
mp 44 3240 3264
intro 3265
+ 17 657
+ 5 657
= 3267 3268
imp 3269 37
imp 38 3270
all 3271
= 533 658
imp 3273 66
ind 38
= 17 1
subst 3070 658 1 680 292
= 1 226
refl 533
law 3279
subst 3278 533 5 3072 3280
subst 3276 533 1 3277 3281
intro 3282
mp 3274 3275 3283
= 2488 9
inj 25 8
law 3286
= 150 1
+ 74 6
= 3289 1
addS 5 1
law 3291
subst 3290 3268 9 3292 292
= 1 3289
addS 17 1
law 3295
refl 3267
law 3297
subst 3294 3267 2488 3296 3298
subst 3288 3267 9 3293 3299
mp 3285 3287 3300
mp 36 292 3301
intro 3302
intro 3303
gen 3304
mp 3272 3284 3305
gen 3306
gen 3307
mp 41 3266 3308
intro 3309
+ 74 18
= 3311 1
+ 942 5
= 3313 1
+ 142 1
+ 1570 1
+ 17 75
= 3316 3317
spec 1778 17 1779
spec 3318 1 3319
= 3313 13
refl 19
law 3322
subst 3321 18 142 1871 3323
subst 3314 3315 31 3320 3324
= 1 3313
+ 942 1
+ 74 25
= 3327 3328
spec 1944 5 1945
spec 3329 1 3330
subst 3326 19 20 3331 3323
subst 3312 19 31 3325 3332
gen 3333
gen 3334
gen 3335
mp 35 3310 3336
intro 3337
+ 17 13
+ 97 17
= 1 3340
spec 1944 1 1945
spec 1777 5 3342
refl 26
law 3344
subst 3341 26 3339 3343 3345
= 3311 75
refl 20
law 3348
subst 3347 8 13 2950 3349
subst 3312 3339 26 3346 3350
subst 3314 20 26 3351 3331
gen 3352
gen 3353
gen 3354
mp 30 3338 3355
intro 3356
+ 18 657
+ 17 3268
= 3358 3359
imp 21 3360
all 3361
+ 8 0
+ 5 658
= 3363 3364
ind 21
+ 18 0
= 3367 1
= 18 25
= 1 533
refl 658
law 3371
subst 3370 658 1 680 3372
subst 3369 1 658 3373 1651
add0 8
law 3375
subst 3368 8 3364 3374 3376
mp 3365 3366 3377
+ 942 6
= 3379 1
s 19
s 3313
= 3382 1
s 20
s 3311
= 3385 1
+ 17 9
s 18
+ 74 3388
= 3389 75
+ 17 6
= 1 3391
refl 3268
law 3393
subst 3392 3268 9 3292 3394
refl 3387
law 3396
subst 3390 9 3268 3395 3397
= 1 3389
addS 17 8
law 3400
subst 3399 3387 3384 3401 3397
subst 3386 3387 3359 3398 3402
= 3382 657
refl 3381
law 3405
subst 3404 19 20 292 3406
subst 3383 3384 3359 3403 3407
addS 18 1
law 3409
subst 3380 3381 3359 3408 3410
intro 3411
gen 3412
mp 3362 3378 3413
gen 3414
gen 3415
mp 24 3357 3416
intro 3417
+ 657 5
= 3268 3419
imp 14 3420
all 3421
= 658 2
ind 14
subst 3068 1 2 527 680
mp 3423 3424 3425
= 3391 1
= 3388 1
s 13
+ 6 17
= 1 3430
spec 11 1 292
spec 10 5 3432
refl 3419
law 3434
subst 3431 3419 3429 3433 3435
= 3388 657
refl 9
law 3438
subst 3437 8 13 292 3439
subst 3428 3429 3419 3436 3440
subst 3427 9 3419 3441 3292
intro 3442
gen 3443
mp 3422 3426 3444
gen 3445
mp 16 3418 3446
intro 3447
+ 6 657
s 3268
= 3449 3450
imp 10 3451
all 3452
+ 657 0
= 3454 659
ind 10
+ 6 0
= 3457 1
= 6 657
subst 3459 1 658 3373 692
add0 657
law 3461
subst 3458 657 659 3460 3462
mp 3455 3456 3463
+ 629 6
= 3465 1
s 7
+ 629 5
s 3468
= 3469 1
s 9
s 3388
= 3472 657
refl 3471
law 3474
subst 3473 9 3268 3395 3475
= 3469 657
refl 3467
law 3478
subst 3477 7 9 292 3479
subst 3470 3471 3450 3476 3480
addS 6 1
law 3482
subst 3466 3467 3450 3481 3483
intro 3484
gen 3485
mp 3453 3464 3486
gen 3487
mp 12 3448 3488
intro 3489
+ 0 657
= 3491 657
imp 3 3492
all 3493
+ 0 0
= 3495 0
ind 3
add0 0
law 3498
mp 3496 3497 3499
+ 0 6
= 3501 1
s 2
s 329
= 3504 657
refl 3503
law 3506
subst 3505 2 1 292 3507
addS 0 1
law 3509
subst 3502 3503 657 3508 3510
intro 3511
gen 3512
mp 3494 3500 3513
mp 4 3490 3514"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((((((∀ n7 : Nat, (((n0 + n7) = n6) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n2 * n7)) = (n3 + (n2 * n8))) → False)) → False) → False)) → False) → (((n4 + 0) = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + n5) + n6) = (0 + n4)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n4 + 0)) + n6) = (n5 + n1)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7))))) → False)) → False) → False)) → False) → False)) → False)) → ((((((((∀ n6 : Nat, ((((n0 + n5) + n6) = (0 + n4)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n4 + 0)) + n6) = (n5 + n1)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((((∀ n7 : Nat, (((n0 + n7) = n6) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n2 * n7)) = (n3 + (n2 * n8))) → False)) → False) → False)) → False) → (((n4 + 0) = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = n6)) ∧ (∃ n7 : Nat, (((Nat.succ n6) + n7) = n1))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n2 * n7)) = (n3 + (n2 * n8))))) ∧ ((n4 + 0) = (n5 + n6))))) → (((∃ n6 : Nat, (((n0 + n5) + n6) = (0 + n4))) ∧ (∃ n6 : Nat, (((Nat.succ (n4 + 0)) + n6) = (n5 + n1)))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7))))))))) ∧ ((((∃ n6 : Nat, (((n0 + n5) + n6) = (0 + n4))) ∧ (∃ n6 : Nat, (((Nat.succ (n4 + 0)) + n6) = (n5 + n1)))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7)))))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = n6)) ∧ (∃ n7 : Nat, (((Nat.succ n6) + n7) = n1))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n2 * n7)) = (n3 + (n2 * n8))))) ∧ ((n4 + 0) = (n5 + n6))))))))))))) :=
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
