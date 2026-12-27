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
  peanis_table% "v n1
v n0
+ 0 1
z
s 3
s 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
= 1 3
imp 11 7
= 1 4
imp 13 7
= 1 5
imp 14 15
imp 12 16
imp 10 17
all 18
+ 4 1
= 20 0
imp 21 7
all 22
imp 23 7
imp 24 16
imp 16 24
imp 26 7
imp 25 27
imp 28 7
imp 10 29
all 30
imp 24 12
imp 12 24
imp 33 7
imp 32 34
imp 35 7
imp 10 36
all 37
imp 24 24
imp 39 7
imp 39 40
imp 41 7
imp 10 42
all 43
= 2 4
imp 45 7
all 46
imp 47 7
imp 12 13
imp 48 49
imp 49 48
imp 51 7
imp 50 52
imp 53 7
imp 10 54
all 55
imp 15 7
imp 48 57
imp 57 48
imp 59 7
imp 58 60
imp 61 7
imp 10 62
all 63
s 0
+ 65 1
= 66 5
imp 67 7
all 68
imp 69 7
imp 70 48
imp 48 70
imp 72 7
imp 71 73
imp 74 7
imp 10 75
all 76
= 66 4
imp 78 7
all 79
imp 80 7
imp 81 11
imp 11 81
imp 83 7
imp 82 84
imp 85 7
imp 10 86
all 87
= 2 3
imp 89 7
all 90
imp 91 7
imp 92 11
imp 11 92
imp 94 7
imp 93 95
imp 96 7
imp 10 97
all 98
+ 5 1
= 100 0
imp 101 7
all 102
imp 103 7
imp 104 15
imp 15 104
imp 106 7
imp 105 107
imp 108 7
imp 10 109
all 110
+ 3 1
= 112 0
imp 113 7
all 114
imp 115 7
imp 10 116
all 117
imp 10 10
all 119
= 66 3
imp 121 7
all 122
imp 123 7
imp 124 7
imp 10 125
all 126
s 5
+ 128 1
= 129 0
imp 130 7
all 131
imp 132 7
imp 133 7
imp 10 134
all 135
v n2
+ 137 1
= 138 5
imp 139 7
all 140
imp 141 7
= 0 1
= 0 4
imp 143 144
imp 144 143
imp 146 7
imp 145 147
imp 148 7
imp 6 149
imp 10 150
imp 142 151
all 152
all 153
= 1 0
imp 155 144
imp 144 155
imp 157 7
imp 156 158
imp 159 7
imp 6 160
imp 10 161
imp 142 162
all 163
all 164
imp 13 144
imp 144 13
imp 167 7
imp 166 168
imp 169 7
imp 6 170
imp 10 171
imp 142 172
all 173
all 174
= 20 5
imp 176 7
all 177
imp 178 7
v n3
+ 180 0
= 181 5
= 138 0
imp 183 7
all 184
imp 185 7
+ 180 1
v n4
= 187 188
imp 189 7
all 190
imp 191 7
imp 186 192
imp 192 186
imp 194 7
imp 193 195
imp 196 7
imp 139 197
imp 182 198
all 199
all 200
all 201
all 202
s 137
+ 204 1
= 205 0
imp 206 7
all 207
imp 208 7
s 180
+ 210 1
= 211 188
imp 212 7
all 213
imp 214 7
imp 209 215
imp 215 209
imp 217 7
imp 216 218
imp 219 7
imp 139 220
imp 182 221
all 222
all 223
all 224
all 225
imp 226 7
imp 203 227
imp 228 7
imp 229 7
imp 179 230
imp 231 7
imp 232 7
imp 175 233
imp 234 7
imp 235 7
imp 165 236
imp 237 7
imp 238 7
imp 154 239
imp 240 7
imp 241 7
imp 136 242
imp 243 7
imp 244 7
imp 127 245
imp 246 7
imp 247 7
imp 120 248
imp 249 7
imp 250 7
imp 118 251
imp 252 7
imp 253 7
imp 111 254
imp 255 7
imp 256 7
imp 111 257
imp 258 7
imp 259 7
imp 99 260
imp 261 7
imp 262 7
imp 88 263
imp 264 7
imp 265 7
imp 77 266
imp 267 7
imp 268 7
imp 64 269
imp 270 7
imp 271 7
imp 56 272
imp 273 7
imp 274 7
imp 44 275
imp 276 7
imp 277 7
imp 38 278
imp 279 7
imp 280 7
imp 31 281
imp 282 7
imp 283 7
imp 19 284
imp 285 7"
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
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
v n4
+ 77 1
= 78 62
imp 79 44
all 80
imp 81 44
+ 77 17
+ 83 1
+ 62 5
= 84 85
imp 86 44
all 87
imp 88 44
imp 58 89
imp 82 90
all 91
all 92
all 93
all 94
+ 85 1
= 96 18
imp 97 44
all 98
imp 99 44
imp 100 67
all 101
all 102
all 103
= 7 5
imp 105 44
all 106
imp 107 44
imp 108 44
all 109
s 17
+ 111 1
= 112 5
imp 113 44
all 114
imp 115 44
imp 54 44
imp 116 117
all 118
all 119
= 1 0
imp 121 44
s 1
= 5 123
imp 124 44
all 125
imp 126 44
imp 122 127
all 128
imp 117 116
imp 58 130
all 131
all 132
= 8 17
imp 134 44
all 135
imp 136 44
imp 137 54
imp 58 138
all 139
all 140
= 112 6
imp 142 44
all 143
imp 144 44
imp 145 58
all 146
all 147
s 0
s 149
= 8 150
imp 151 44
all 152
imp 153 44
= 1 149
imp 155 44
= 1 150
imp 156 157
imp 122 158
imp 154 159
all 160
+ 149 1
= 162 5
imp 163 44
all 164
imp 165 44
imp 166 158
imp 158 166
imp 168 44
imp 167 169
imp 170 44
imp 154 171
all 172
imp 166 122
imp 122 166
imp 175 44
imp 174 176
imp 177 44
imp 154 178
all 179
imp 166 166
imp 181 44
imp 181 182
imp 183 44
imp 154 184
all 185
= 8 149
imp 187 44
all 188
imp 189 44
imp 122 155
imp 190 191
imp 191 190
imp 193 44
imp 192 194
imp 195 44
imp 154 196
all 197
imp 157 44
imp 190 199
imp 199 190
imp 201 44
imp 200 202
imp 203 44
imp 154 204
all 205
= 7 150
imp 207 44
all 208
imp 209 44
imp 210 190
imp 190 210
imp 212 44
imp 211 213
imp 214 44
imp 154 215
all 216
= 7 149
imp 218 44
all 219
imp 220 44
imp 221 121
imp 121 221
imp 223 44
imp 222 224
imp 225 44
imp 154 226
all 227
= 8 0
imp 229 44
all 230
imp 231 44
imp 232 121
imp 121 232
imp 234 44
imp 233 235
imp 236 44
imp 154 237
all 238
+ 150 1
= 240 5
imp 241 44
all 242
imp 243 44
imp 244 157
imp 157 244
imp 246 44
imp 245 247
imp 248 44
imp 154 249
all 250
imp 154 52
all 252
imp 154 154
all 254
= 7 0
imp 256 44
all 257
imp 258 44
imp 259 44
imp 154 260
all 261
s 150
+ 263 1
= 264 5
imp 265 44
all 266
imp 267 44
imp 268 44
imp 154 269
all 270
= 25 150
imp 272 44
all 273
imp 274 44
= 5 149
imp 54 276
imp 276 54
imp 278 44
imp 277 279
imp 280 44
imp 151 281
imp 154 282
imp 275 283
all 284
all 285
= 1 5
imp 287 276
imp 276 287
imp 289 44
imp 288 290
imp 291 44
imp 151 292
imp 154 293
imp 275 294
all 295
all 296
imp 155 276
imp 276 155
imp 299 44
imp 298 300
imp 301 44
imp 151 302
imp 154 303
imp 275 304
all 305
all 306
= 162 150
imp 308 44
all 309
imp 310 44
= 85 150
= 63 77
imp 313 44
all 314
imp 315 44
imp 58 316
imp 316 58
imp 318 44
imp 317 319
imp 320 44
imp 272 321
imp 312 322
all 323
all 324
all 325
all 326
s 85
+ 328 1
= 329 18
imp 330 44
all 331
imp 332 44
s 62
+ 334 1
= 335 17
imp 336 44
all 337
imp 338 44
imp 333 339
all 340
all 341
all 342
s 77
+ 344 1
= 345 62
imp 346 44
all 347
imp 348 44
s 83
+ 350 1
= 351 85
imp 352 44
all 353
imp 354 44
imp 58 355
imp 349 356
all 357
all 358
all 359
all 360
= 335 77
imp 362 44
all 363
imp 364 44
imp 116 365
imp 365 116
imp 367 44
imp 366 368
imp 369 44
imp 272 370
imp 312 371
all 372
all 373
all 374
all 375
imp 376 44
imp 327 377
imp 378 44
imp 379 44
imp 311 380
imp 381 44
imp 382 44
imp 307 383
imp 384 44
imp 385 44
imp 297 386
imp 387 44
imp 388 44
imp 286 389
imp 390 44
imp 391 44
imp 271 392
imp 393 44
imp 394 44
imp 262 395
imp 396 44
imp 397 44
imp 255 398
imp 399 44
imp 400 44
imp 253 401
imp 402 44
imp 403 44
imp 251 404
imp 405 44
imp 406 44
imp 251 407
imp 408 44
imp 409 44
imp 239 410
imp 411 44
imp 412 44
imp 228 413
imp 414 44
imp 415 44
imp 217 416
imp 417 44
imp 418 44
imp 206 419
imp 420 44
imp 421 44
imp 198 422
imp 423 44
imp 424 44
imp 186 425
imp 426 44
imp 427 44
imp 180 428
imp 429 44
imp 430 44
imp 173 431
imp 432 44
hyp
mp 161 434 434
mp 173 434 434
mp 180 434 434
mp 186 434 434
mp 198 434 434
mp 206 434 434
mp 217 434 434
mp 228 434 434
mp 239 434 434
mp 251 434 434
mp 253 434 434
mp 255 434 434
mp 262 434 434
mp 271 434 434
mp 286 434 434
mp 297 434 434
mp 307 434 434
mp 311 434 434
mp 327 434 434
mp 376 453 434
intro 454
mp 379 452 455
intro 456
mp 382 451 457
intro 458
mp 385 450 459
intro 460
mp 388 449 461
intro 462
mp 391 448 463
intro 464
mp 394 447 465
intro 466
mp 397 446 467
intro 468
mp 400 445 469
intro 470
mp 403 444 471
intro 472
mp 406 444 473
intro 474
mp 409 443 475
intro 476
mp 412 442 477
intro 478
mp 415 441 479
intro 480
mp 418 440 481
intro 482
mp 421 439 483
intro 484
mp 424 438 485
intro 486
mp 427 437 487
intro 488
mp 430 436 489
intro 490
mp 433 435 491
intro 492
intro 493
+ 62 17
s 495
+ 496 1
= 497 83
imp 498 44
all 499
imp 500 44
+ 77 5
s 502
+ 503 1
v n5
+ 505 5
= 504 506
imp 507 44
all 508
imp 509 44
= 345 505
imp 511 44
all 512
imp 513 44
imp 510 514
s 506
+ 516 1
= 517 18
imp 518 44
all 519
imp 520 44
s 505
+ 522 1
= 523 17
imp 524 44
all 525
imp 526 44
imp 521 527
all 528
spec 342 17 434
spec 529 62 530
spec 515 5 531
+ 77 62
s 533
+ 534 1
= 535 5
imp 536 44
all 537
imp 538 44
+ 5 62
= 540 1
= 85 1
= 1 83
refl 85
law 544
subst 543 85 150 434 545
subst 542 150 85 546 434
= 1 85
+ 1 62
= 63 549
spec 15 17 434
spec 550 1 551
refl 25
law 553
subst 548 25 37 552 554
subst 541 25 85 547 555
+ 17 77
= 7 557
imp 558 44
all 559
imp 560 44
+ 5 17
= 1 495
spec 550 5 551
refl 18
law 565
subst 563 18 562 564 566
= 63 62
imp 568 44
all 569
imp 570 44
= 78 5
imp 572 44
all 573
imp 574 44
+ 62 77
s 576
+ 577 1
= 578 18
imp 579 44
all 580
imp 581 44
imp 575 582
imp 339 583
= 523 62
imp 585 44
all 586
imp 587 44
+ 505 17
s 589
+ 590 1
= 591 85
imp 592 44
all 593
imp 594 44
imp 58 595
imp 588 596
all 597
all 598
spec 360 5 434
spec 599 1 600
spec 358 17 601
spec 584 17 602
mp 116 603 434
spec 47 17 434
mp 571 604 605
subst 561 562 18 567 606
subst 539 37 85 556 607
mp 501 532 608
intro 609
mp 366 434 610
+ 17 62
s 612
+ 613 1
= 614 540
imp 615 44
all 616
imp 617 44
= 504 18
imp 619 44
all 620
imp 621 44
= 345 17
imp 623 44
all 624
imp 625 44
imp 622 626
all 627
spec 342 5 434
spec 628 1 629
spec 340 17 630
= 578 5
imp 632 44
all 633
imp 634 44
= 83 1
= 150 1
subst 548 25 150 434 554
subst 637 25 37 552 638
subst 636 150 37 639 434
+ 505 62
= 7 641
imp 642 44
all 643
imp 644 44
= 1 612
refl 562
law 647
subst 646 562 18 567 648
= 25 17
imp 650 44
all 651
imp 652 44
= 535 506
imp 654 44
all 655
imp 656 44
imp 71 657
imp 514 658
v n6
= 523 660
imp 661 44
all 662
imp 663 44
+ 660 5
= 591 665
imp 666 44
all 667
imp 668 44
imp 58 669
imp 664 670
all 671
s 660
+ 673 1
= 674 62
imp 675 44
all 676
imp 677 44
+ 660 17
s 679
+ 680 1
= 681 85
imp 682 44
all 683
imp 684 44
imp 58 685
imp 678 686
all 687
all 688
spec 360 17 434
spec 689 62 690
spec 672 5 691
spec 659 5 692
mp 365 693 434
spec 47 5 434
mp 653 694 695
subst 645 18 562 649 696
subst 635 85 37 640 697
mp 618 631 698
intro 699
mp 367 611 700
intro 701
intro 702
intro 703
gen 704
gen 705
gen 706
gen 707
mp 376 494 708
intro 709
+ 344 17
+ 711 1
= 712 85
imp 713 44
all 714
imp 715 44
= 351 711
imp 717 44
all 718
imp 719 44
s 641
+ 721 1
+ 522 62
= 722 723
imp 724 44
all 725
imp 726 44
+ 723 1
= 728 5
imp 729 44
all 730
imp 731 44
= 722 5
imp 733 44
all 734
imp 735 44
imp 732 736
imp 727 737
+ 660 77
s 739
+ 740 1
= 741 17
imp 742 44
all 743
imp 744 44
= 741 5
imp 746 44
all 747
imp 748 44
imp 58 749
imp 745 750
all 751
+ 334 5
spec 75 328 434
spec 752 753 754
spec 738 25 755
= 328 753
= 350 1
imp 758 736
spec 60 328 434
spec 759 753 760
= 1 711
s 78
= 345 763
spec 11 62 434
spec 764 5 765
refl 753
law 767
subst 762 753 328 766 768
mp 757 761 769
mp 720 756 770
= 523 77
imp 772 44
all 773
imp 774 44
= 728 502
imp 776 44
all 777
imp 778 44
imp 71 779
imp 775 780
= 674 505
imp 782 44
all 783
imp 784 44
+ 673 17
+ 786 1
= 787 506
imp 788 44
all 789
imp 790 44
imp 58 791
imp 785 792
all 793
v n7
s 795
+ 796 1
= 797 62
imp 798 44
all 799
imp 800 44
+ 796 17
+ 802 1
= 803 85
imp 804 44
all 805
imp 806 44
imp 58 807
imp 801 808
all 809
all 810
spec 94 334 434
spec 811 17 812
spec 794 5 813
spec 781 1 814
mp 349 815 434
mp 58 816 434
mp 716 771 817
intro 818
intro 819
gen 820
gen 821
gen 822
gen 823
mp 361 710 824
intro 825
+ 753 1
= 827 18
imp 828 44
all 829
imp 830 44
+ 344 5
+ 832 1
= 833 85
imp 834 44
all 835
imp 836 44
imp 837 349
+ 522 5
+ 839 1
= 840 18
imp 841 44
all 842
imp 843 44
imp 844 527
all 845
spec 103 111 434
spec 846 5 847
spec 838 1 848
= 827 328
imp 850 44
all 851
imp 852 44
= 712 350
imp 854 44
all 855
imp 856 44
= 351 5
imp 858 44
all 859
imp 860 44
= 712 5
imp 862 44
all 863
imp 864 44
imp 861 865
imp 857 866
= 728 17
imp 868 44
all 869
imp 870 44
imp 58 732
imp 871 872
all 873
s 25
spec 75 112 434
spec 874 875 876
spec 867 8 877
= 112 875
= 753 1
imp 880 865
spec 60 112 434
spec 881 875 882
s 63
= 335 884
spec 11 17 434
spec 885 1 886
mp 879 883 887
mp 853 878 888
mp 333 889 434
mp 831 849 890
intro 891
gen 892
gen 893
gen 894
mp 343 826 895
intro 896
+ 495 1
= 898 83
imp 899 44
all 900
imp 901 44
+ 502 1
= 903 506
imp 904 44
all 905
imp 906 44
= 78 505
imp 908 44
all 909
imp 910 44
imp 907 911
+ 506 1
= 913 18
imp 914 44
all 915
imp 916 44
+ 505 1
= 918 17
imp 919 44
all 920
imp 921 44
imp 917 922
all 923
spec 103 17 434
spec 924 62 925
spec 912 5 926
+ 533 1
= 928 5
imp 929 44
all 930
imp 931 44
= 8 557
imp 933 44
all 934
imp 935 44
+ 576 1
= 937 18
imp 938 44
all 939
imp 940 44
imp 575 941
imp 67 942
= 918 62
imp 944 44
all 945
imp 946 44
+ 589 1
= 948 85
imp 949 44
all 950
imp 951 44
imp 58 952
imp 947 953
all 954
all 955
spec 94 5 434
spec 956 1 957
spec 92 17 958
spec 943 17 959
mp 58 960 434
mp 571 961 605
subst 936 562 18 567 962
subst 932 37 85 556 963
mp 902 927 964
intro 965
mp 317 434 966
+ 612 1
= 968 540
imp 969 44
all 970
imp 971 44
= 903 18
imp 973 44
all 974
imp 975 44
= 78 17
imp 977 44
all 978
imp 979 44
imp 976 980
all 981
spec 103 5 434
spec 982 1 983
spec 101 17 984
= 937 5
imp 986 44
all 987
imp 988 44
= 8 641
imp 990 44
all 991
imp 992 44
= 928 506
imp 994 44
all 995
imp 996 44
imp 71 997
imp 911 998
= 918 660
imp 1000 44
all 1001
imp 1002 44
= 948 665
imp 1004 44
all 1005
imp 1006 44
imp 58 1007
imp 1003 1008
all 1009
+ 660 1
= 1011 62
imp 1012 44
all 1013
imp 1014 44
+ 679 1
= 1016 85
imp 1017 44
all 1018
imp 1019 44
imp 58 1020
imp 1015 1021
all 1022
all 1023
spec 94 17 434
spec 1024 62 1025
spec 1010 5 1026
spec 999 5 1027
mp 316 1028 434
mp 653 1029 695
subst 993 18 562 649 1030
subst 989 85 37 640 1031
mp 972 985 1032
intro 1033
mp 318 967 1034
intro 1035
intro 1036
intro 1037
gen 1038
gen 1039
gen 1040
gen 1041
mp 327 897 1042
intro 1043
+ 149 149
= 1045 150
spec 309 149 434
= 1 1045
= 1045 1
+ 149 0
s 1050
= 1051 123
add0 149
law 1053
refl 1051
law 1055
subst 1052 1050 149 1054 1056
addS 149 0
law 1058
subst 1049 1051 150 1057 1059
refl 1045
law 1061
subst 1048 1045 150 1060 1062
refl 150
law 1064
subst 157 150 1045 1063 1065
mp 1046 1047 1066
intro 1067
mp 311 1044 1068
intro 1069
= 5 0
imp 1071 44
imp 276 44
= 5 150
imp 1074 44
= 2 17
imp 1076 44
all 1077
imp 1078 44
= 25 0
imp 1080 44
all 1081
imp 1082 44
= 8 62
imp 1084 44
all 1085
imp 1086 44
= 17 1
imp 1087 1088
imp 71 1089
spec 140 5 434
spec 1090 0 1091
= 112 149
imp 1093 44
all 1094
imp 1095 44
= 335 6
imp 1097 44
all 1098
imp 1099 44
imp 1100 71
spec 147 5 434
spec 1101 0 1102
= 25 149
imp 1104 44
all 1105
imp 1106 44
imp 1088 44
= 335 5
imp 1109 44
all 1110
imp 1111 44
imp 1108 1112
imp 71 1113
spec 132 5 434
spec 1114 149 1115
= 112 150
imp 1117 44
all 1118
imp 1119 44
spec 1101 149 1102
spec 1114 150 1115
mp 275 1122 434
mp 1075 1123 434
mp 1120 1121 1124
mp 1107 1116 1125
mp 1073 1126 434
mp 1096 1103 1127
mp 1083 1092 1128
spec 52 5 434
mp 1079 1129 1130
mp 1071 434 1131
intro 1132
dne 1133
mp 303 434 1134
intro 1135
= 13 150
imp 298 44
imp 299 1138
imp 1139 44
imp 1137 1140
= 1 17
refl 5
law 1143
subst 1142 5 150 434 1144
= 240 150
= 150 149
imp 155 1147
imp 1147 155
imp 1149 44
imp 1148 1150
imp 1151 44
imp 1146 1152
spec 140 1 434
spec 139 0 1154
spec 147 1 434
spec 146 0 1156
spec 132 1 434
spec 131 149 1158
spec 146 149 1156
spec 131 150 1158
mp 154 1161 434
mp 199 1162 434
mp 210 1160 1163
mp 190 1159 1164
mp 156 1165 434
mp 221 1157 1166
mp 232 1155 1167
spec 52 1 434
mp 52 1168 1169
mp 121 434 1170
intro 1171
dne 1172
mp 1153 434 1173
intro 1174
refl 1
law 1176
subst 287 1 150 434 1177
imp 1147 1147
= 149 150
imp 1146 44
all 1181
imp 1182 44
= 149 1
imp 1184 44
imp 244 1185
spec 119 149 434
spec 1186 150 1187
+ 150 0
= 1189 150
spec 1181 0 434
= 1189 1
+ 1045 0
add0 1045
law 1194
+ 1 0
= 1189 1196
refl 1189
law 1198
subst 1197 150 1045 1063 1199
subst 1192 1193 1045 1195 1200
subst 1192 1045 150 1066 1201
mp 1190 1191 1202
intro 1203
mp 1183 1188 1204
subst 157 150 149 434 1065
mp 1180 1205 1206
intro 1207
mp 1147 1208 434
intro 1209
dne 1210
intro 1211
mp 1179 434 1212
mp 1179 1213 1212
intro 1214
intro 1215
subst 1153 150 1 1178 1216
mp 1153 434 1217
intro 1218
mp 199 1175 1219
intro 1220
dne 1221
mp 1153 434 1222
intro 1223
subst 287 1 149 434 1177
+ 150 149
= 1226 150
= 150 1226
= 264 1226
imp 1229 44
all 1230
imp 1231 44
imp 637 44
imp 268 1233
spec 119 150 434
spec 1234 1226 1235
+ 263 0
= 1237 1226
spec 1230 0 434
= 1237 1
+ 149 1045
= 1 1226
= 1226 1
+ 1045 149
+ 1045 1
+ 149 162
= 1245 1246
+ 149 5
+ 1248 1
+ 149 8
= 1249 1250
all 1251
spec 23 149 434
spec 1252 149 1253
spec 1247 149 1254
+ 1 149
= 1226 1256
refl 1226
law 1258
subst 1257 150 1045 1063 1259
subst 1243 1244 1241 1255 1260
subst 1242 1226 1241 1261 1259
+ 1241 0
add0 1241
law 1264
= 1237 1196
= 263 1
s 1045
= 1 1244
= 1244 1
s 1193
= 1271 123
refl 1271
law 1273
subst 1272 1193 1045 1195 1274
addS 1045 0
law 1276
subst 1270 1271 1268 1275 1277
refl 1244
law 1279
subst 1269 1244 1268 1278 1280
= 263 123
refl 263
law 1283
subst 1282 150 1045 1063 1284
subst 1267 1268 1244 1281 1285
subst 1267 1244 1241 1255 1286
refl 1237
law 1288
subst 1266 263 1241 1287 1289
subst 1240 1263 1241 1265 1290
subst 1240 1241 1226 1262 1291
mp 1238 1239 1292
intro 1293
mp 1232 1236 1294
subst 1242 1226 150 434 1259
mp 1228 1295 1296
intro 1297
mp 1227 1298 434
intro 1299
dne 1300
intro 1301
subst 1153 149 1 1225 1302
mp 1153 434 1303
intro 1304
mp 156 1224 1305
intro 1306
dne 1307
mp 1153 434 1308
intro 1309
subst 287 1 0 434 1177
= 0 149
imp 1147 1312
imp 1312 1147
= 162 149
imp 1315 44
all 1316
imp 1317 44
= 0 1
imp 1319 44
imp 166 1320
spec 119 0 434
spec 1321 149 1322
= 1050 149
spec 1316 0 434
mp 1324 1325 1054
intro 1326
mp 1318 1323 1327
mp 1312 1328 434
intro 1329
dne 1330
intro 1331
mp 1314 434 1332
mp 1190 1191 434
intro 1334
mp 1183 1188 1335
mp 1180 1336 1206
intro 1337
mp 1147 1338 434
intro 1339
dne 1340
intro 1341
mp 1313 1333 1342
intro 1343
intro 1344
subst 1153 0 1 1311 1345
mp 1153 434 1346
intro 1347
mp 122 1310 1348
intro 1349
dne 1350
subst 1141 150 5 1145 1351
mp 303 434 1352
intro 1353
mp 1075 1136 1354
intro 1355
dne 1356
mp 303 434 1357
intro 1358
subst 1142 5 149 434 1144
= 149 149
imp 155 1361
imp 1361 155
imp 1363 44
imp 1362 1364
imp 1365 44
imp 308 1366
mp 1367 434 1173
intro 1368
+ 149 150
= 1370 150
= 150 1370
= 264 1370
imp 1373 44
all 1374
imp 1375 44
spec 1234 1370 1235
= 1237 1370
spec 1374 0 434
= 1 1370
= 1370 162
refl 1370
law 1382
subst 1381 150 1045 1063 1383
subst 1380 1370 1241 1384 1383
subst 1240 1241 1370 1385 1291
mp 1378 1379 1386
intro 1387
mp 1376 1377 1388
subst 1380 1370 150 434 1383
mp 1372 1389 1390
intro 1391
mp 1371 1392 434
intro 1393
dne 1394
intro 1395
subst 1367 150 1 1178 1396
mp 1367 434 1397
intro 1398
mp 199 1369 1399
intro 1400
dne 1401
mp 1367 434 1402
intro 1403
imp 1361 1361
intro 434
mp 1405 434 1406
mp 1405 1407 1406
intro 1408
intro 1409
subst 1367 149 1 1225 1410
mp 1367 434 1411
intro 1412
mp 156 1404 1413
intro 1414
dne 1415
mp 1367 434 1416
intro 1417
= 1050 150
+ 1051 1
= 1420 150
imp 1421 44
all 1422
imp 1423 44
= 1420 5
imp 1425 44
all 1426
imp 1427 44
= 1050 1
imp 1429 44
imp 1428 1430
spec 119 1050 434
spec 1431 150 1432
+ 1051 0
= 1434 150
spec 1422 0 434
= 1434 1
= 1434 1196
= 1051 1
subst 1439 150 1045 1063 1057
refl 1434
law 1441
subst 1438 1051 1045 1440 1442
subst 1437 1193 1045 1195 1443
subst 1437 1045 150 1066 1444
mp 1435 1436 1445
intro 1446
mp 1424 1433 1447
mp 1419 1448 434
intro 1449
dne 1450
intro 1451
subst 1367 0 1 1311 1452
mp 1367 434 1453
intro 1454
mp 122 1418 1455
intro 1456
dne 1457
subst 1141 149 5 1360 1458
mp 303 434 1459
intro 1460
mp 1073 1359 1461
intro 1462
dne 1463
mp 303 434 1464
intro 1465
subst 1142 5 0 434 1144
= 2 150
imp 155 1312
imp 1312 155
imp 1470 44
imp 1469 1471
imp 1472 44
imp 1468 1473
mp 1474 434 1173
intro 1475
mp 1313 434 1212
mp 1314 1477 1332
intro 1478
intro 1479
subst 1474 150 1 1178 1480
mp 1474 434 1481
intro 1482
mp 199 1476 1483
intro 1484
dne 1485
mp 1474 434 1486
intro 1487
+ 0 149
= 1489 150
s 1489
+ 1491 1
= 1492 150
imp 1493 44
all 1494
imp 1495 44
= 1492 5
imp 1497 44
all 1498
imp 1499 44
= 1489 1
imp 1501 44
imp 1500 1502
spec 119 1489 434
spec 1503 150 1504
+ 1491 0
= 1506 150
spec 1494 0 434
= 1506 1
= 1506 1196
= 1491 1
= 1491 123
spec 3 149 434
refl 1491
law 1514
subst 1512 1489 149 1513 1515
subst 1511 150 1045 1063 1516
refl 1506
law 1518
subst 1510 1491 1045 1517 1519
subst 1509 1193 1045 1195 1520
subst 1509 1045 150 1066 1521
mp 1507 1508 1522
intro 1523
mp 1496 1505 1524
mp 1490 1525 434
intro 1526
dne 1527
intro 1528
subst 1474 149 1 1225 1529
mp 1474 434 1530
intro 1531
mp 156 1488 1532
intro 1533
dne 1534
mp 1474 434 1535
intro 1536
imp 1312 1312
mp 1538 434 1332
mp 1538 1539 1332
intro 1540
intro 1541
subst 1474 0 1 1311 1542
mp 1474 434 1543
intro 1544
mp 122 1537 1545
intro 1546
dne 1547
subst 1141 0 5 1467 1548
mp 303 434 1549
intro 1550
mp 1072 1466 1551
intro 1552
dne 1553
intro 1554
intro 1555
gen 1556
gen 1557
mp 307 1070 1558
intro 1559
mp 293 434 1134
intro 1561
imp 54 155
imp 155 54
imp 1564 44
imp 1563 1565
imp 1566 44
imp 1137 1567
imp 157 1147
imp 1147 157
imp 1570 44
imp 1569 1571
imp 1572 44
imp 1146 1573
mp 1574 434 1173
intro 1575
+ 150 150
= 1577 150
= 150 1577
= 264 1577
imp 1580 44
all 1581
imp 1582 44
spec 1234 1577 1235
+ 263 149
= 1585 1577
spec 1581 149 434
= 1585 1
+ 149 1241
= 1 1577
= 1577 1
+ 1045 1045
spec 1247 1045 1254
+ 1045 150
= 1594 1245
refl 1594
law 1596
subst 1595 150 1045 1063 1597
+ 1 150
= 1577 1599
refl 1577
law 1601
subst 1600 150 1045 1063 1602
subst 1591 1594 1592 1598 1603
subst 1591 1592 1589 1593 1604
subst 1590 1577 1589 1605 1602
+ 1241 149
= 1607 1
+ 149 1244
= 1609 162
refl 1609
law 1611
subst 1610 1244 1241 1255 1612
+ 1241 1
+ 149 1245
= 1614 1615
spec 1252 1045 1253
spec 1616 149 1617
subst 1608 1609 1589 1613 1618
= 1585 1256
refl 1585
law 1621
subst 1620 263 1241 1287 1622
subst 1588 1607 1589 1619 1623
subst 1588 1589 1577 1606 1624
mp 1586 1587 1625
intro 1626
mp 1583 1584 1627
subst 1590 1577 150 434 1602
mp 1579 1628 1629
intro 1630
mp 1578 1631 434
intro 1632
dne 1633
intro 1634
subst 1574 150 1 1178 1635
mp 1574 434 1636
intro 1637
mp 199 1576 1638
intro 1639
dne 1640
mp 1574 434 1641
intro 1642
imp 1147 1180
imp 1180 1147
mp 1180 1205 434
intro 1646
dne 1647
intro 1648
mp 1645 434 1649
mp 1644 1650 1212
intro 1651
intro 1652
subst 1574 149 1 1225 1653
mp 1574 434 1654
intro 1655
mp 156 1643 1656
intro 1657
dne 1658
mp 1574 434 1659
intro 1660
= 0 150
imp 1147 1662
imp 1662 1147
spec 1321 150 1322
mp 311 1665 1068
mp 1662 1666 434
intro 1667
dne 1668
intro 1669
mp 1664 434 1670
mp 1663 1671 1342
intro 1672
intro 1673
subst 1574 0 1 1311 1674
mp 1574 434 1675
intro 1676
mp 122 1661 1677
intro 1678
dne 1679
subst 1568 150 5 1145 1680
mp 293 434 1681
intro 1682
mp 1075 1562 1683
intro 1684
dne 1685
mp 293 434 1686
intro 1687
subst 1568 149 5 1360 1458
mp 293 434 1689
intro 1690
mp 1073 1688 1691
intro 1692
dne 1693
mp 293 434 1694
intro 1695
imp 121 1312
imp 1312 121
imp 1698 44
imp 1697 1699
imp 1700 44
imp 1468 1701
mp 1702 434 1173
intro 1703
= 150 0
imp 1312 1705
imp 1705 1312
subst 157 150 0 434 1065
mp 1662 1666 1708
intro 1709
mp 1705 1710 434
intro 1711
dne 1712
intro 1713
mp 1707 434 1714
mp 1706 1715 1332
intro 1716
intro 1717
subst 1702 150 1 1178 1718
mp 1702 434 1719
intro 1720
mp 199 1704 1721
intro 1722
dne 1723
mp 1702 434 1724
intro 1725
= 149 0
imp 1312 1727
imp 1727 1312
refl 149
law 1730
subst 155 149 0 434 1731
mp 1312 1328 1732
intro 1733
mp 1727 1734 434
intro 1735
dne 1736
intro 1737
mp 1729 434 1738
mp 1728 1739 1332
intro 1740
intro 1741
subst 1702 149 1 1225 1742
mp 1702 434 1743
intro 1744
mp 156 1726 1745
intro 1746
dne 1747
mp 1702 434 1748
intro 1749
+ 0 0
= 1751 150
s 1751
+ 1753 1
= 1754 150
imp 1755 44
all 1756
imp 1757 44
= 1754 5
imp 1759 44
all 1760
imp 1761 44
= 1751 1
imp 1763 44
imp 1762 1764
spec 119 1751 434
spec 1765 150 1766
+ 1753 149
= 1768 150
spec 1756 149 434
= 1768 1
= 1768 1256
= 1753 123
add0 0
law 1774
refl 1753
law 1776
subst 1773 1751 0 1775 1777
refl 1768
law 1779
subst 1772 1753 149 1778 1780
subst 1771 1045 150 1066 1781
mp 1769 1770 1782
intro 1783
mp 1758 1767 1784
mp 1752 1785 434
intro 1786
dne 1787
intro 1788
subst 1702 0 1 1311 1789
mp 1702 434 1790
intro 1791
mp 122 1750 1792
intro 1793
dne 1794
subst 1568 0 5 1467 1795
mp 293 434 1796
intro 1797
mp 1072 1696 1798
intro 1799
dne 1800
intro 1801
intro 1802
gen 1803
gen 1804
mp 297 1560 1805
intro 1806
mp 282 434 1134
intro 1808
imp 287 155
imp 155 287
imp 1811 44
imp 1810 1812
imp 1813 44
imp 1137 1814
imp 637 1147
imp 1147 637
imp 1817 44
imp 1816 1818
imp 1819 44
imp 1146 1820
mp 1821 434 1173
intro 1822
subst 1821 150 1 1178 1635
mp 1821 434 1824
intro 1825
mp 199 1823 1826
intro 1827
dne 1828
mp 1821 434 1829
intro 1830
subst 1821 149 1 1225 1216
mp 1821 434 1832
intro 1833
mp 156 1831 1834
intro 1835
dne 1836
mp 1821 434 1837
intro 1838
imp 1147 1705
imp 1705 1147
mp 1841 434 1714
mp 1840 1842 1342
intro 1843
intro 1844
subst 1821 0 1 1311 1845
mp 1821 434 1846
intro 1847
mp 122 1839 1848
intro 1849
dne 1850
subst 1815 150 5 1145 1851
mp 282 434 1852
intro 1853
mp 1075 1809 1854
intro 1855
dne 1856
mp 282 434 1857
intro 1858
imp 1184 1361
imp 1361 1184
imp 1861 44
imp 1860 1862
imp 1863 44
imp 308 1864
mp 1865 434 1173
intro 1866
subst 1865 150 1 1178 1396
mp 1865 434 1868
intro 1869
mp 199 1867 1870
intro 1871
dne 1872
mp 1865 434 1873
intro 1874
subst 1865 149 1 1225 1410
mp 1865 434 1876
intro 1877
mp 156 1875 1878
intro 1879
dne 1880
mp 1865 434 1881
intro 1882
subst 1865 0 1 1311 1452
mp 1865 434 1884
intro 1885
mp 122 1883 1886
intro 1887
dne 1888
subst 1815 149 5 1360 1889
mp 282 434 1890
intro 1891
mp 1073 1859 1892
intro 1893
dne 1894
mp 282 434 1895
intro 1896
imp 1319 1312
imp 1312 1319
imp 1899 44
imp 1898 1900
imp 1901 44
imp 1468 1902
mp 1903 434 1173
intro 1904
imp 1312 1662
imp 1662 1312
mp 1907 434 1670
mp 1906 1908 1332
intro 1909
intro 1910
subst 1903 150 1 1178 1911
mp 1903 434 1912
intro 1913
mp 199 1905 1914
intro 1915
dne 1916
mp 1903 434 1917
intro 1918
subst 1903 149 1 1225 1542
mp 1903 434 1920
intro 1921
mp 156 1919 1922
intro 1923
dne 1924
mp 1903 434 1925
intro 1926
subst 1903 0 1 1311 1789
mp 1903 434 1928
intro 1929
mp 122 1927 1930
intro 1931
dne 1932
subst 1815 0 5 1467 1933
mp 282 434 1934
intro 1935
mp 1072 1897 1936
intro 1937
dne 1938
intro 1939
intro 1940
gen 1941
gen 1942
mp 286 1807 1943
intro 1944
mp 269 434 1173
intro 1946
= 264 150
imp 1948 44
all 1949
imp 1950 44
spec 109 150 434
imp 244 268
imp 1951 1953
= 264 17
imp 1955 44
all 1956
imp 1957 44
imp 58 268
imp 1958 1959
all 1960
spec 75 263 434
spec 1961 150 1962
spec 1954 150 1963
mp 1951 1964 434
mp 1183 1965 1204
mp 1951 1952 1966
intro 1967
subst 269 150 1 1178 1968
mp 269 434 1969
intro 1970
mp 199 1947 1971
intro 1972
dne 1973
mp 269 434 1974
intro 1975
= 264 149
imp 1977 44
all 1978
imp 1979 44
imp 166 268
imp 1980 1981
spec 1961 149 1962
spec 1982 150 1983
mp 1980 1984 434
mp 311 1985 1068
mp 1951 1952 1986
intro 1987
subst 269 149 1 1225 1988
mp 269 434 1989
intro 1990
mp 156 1976 1991
intro 1992
dne 1993
mp 269 434 1994
intro 1995
imp 1468 44
all 1997
imp 1998 44
= 264 0
imp 2000 44
all 2001
imp 2002 44
imp 52 268
imp 2003 2004
spec 1961 0 1962
spec 2005 150 2006
mp 2003 2007 434
+ 0 150
= 2009 150
spec 1997 150 434
= 2009 1
+ 0 1045
spec 3 1045 434
= 2009 2
refl 2009
law 2016
subst 2015 150 1045 1063 2017
subst 2012 2013 1045 2014 2018
subst 2012 1045 150 1066 2019
mp 2010 2011 2020
intro 2021
mp 1999 2008 2022
mp 1951 1952 2023
intro 2024
subst 269 0 1 1311 2025
mp 269 434 2026
intro 2027
mp 122 1996 2028
intro 2029
dne 2030
intro 2031
gen 2032
mp 271 1945 2033
intro 2034
mp 260 434 1173
intro 2036
subst 260 150 1 1178 2025
mp 260 434 2038
intro 2039
mp 199 2037 2040
intro 2041
dne 2042
mp 260 434 2043
intro 2044
= 240 149
imp 2046 44
all 2047
imp 2048 44
spec 109 149 434
= 2 149
imp 2051 44
all 2052
imp 2053 44
= 240 0
imp 2055 44
all 2056
imp 2057 44
imp 52 244
imp 2058 2059
= 240 17
imp 2061 44
all 2062
imp 2063 44
imp 58 244
imp 2064 2065
all 2066
spec 75 150 434
spec 2067 0 2068
spec 2060 149 2069
mp 2058 2070 434
= 1489 149
spec 2052 149 434
mp 2072 2073 1513
intro 2074
mp 2054 2071 2075
mp 2049 2050 2076
intro 2077
subst 260 149 1 1225 2078
mp 260 434 2079
intro 2080
mp 156 2045 2081
intro 2082
dne 2083
mp 260 434 2084
intro 2085
= 162 0
imp 2087 44
all 2088
imp 2089 44
spec 109 0 434
= 2 0
imp 2092 44
all 2093
imp 2094 44
imp 52 166
imp 2090 2096
= 162 17
imp 2098 44
all 2099
imp 2100 44
imp 58 166
imp 2101 2102
all 2103
spec 75 149 434
spec 2104 0 2105
spec 2097 0 2106
mp 2090 2107 434
= 1751 0
spec 2093 0 434
mp 2109 2110 1775
intro 2111
mp 2095 2108 2112
mp 2090 2091 2113
intro 2114
subst 260 0 1 1311 2115
mp 260 434 2116
intro 2117
mp 122 2086 2118
intro 2119
dne 2120
intro 2121
gen 2122
mp 262 2035 2123
intro 2124
mp 154 434 1173
intro 2126
subst 154 150 1 1178 1204
mp 154 434 2128
intro 2129
mp 199 2127 2130
intro 2131
dne 2132
mp 154 434 2133
intro 2134
subst 154 149 1 1225 1068
mp 154 434 2136
intro 2137
mp 156 2135 2138
intro 2139
dne 2140
mp 154 434 2141
intro 2142
subst 154 0 1 1311 2022
mp 154 434 2144
intro 2145
mp 122 2143 2146
intro 2147
dne 2148
intro 2149
gen 2150
mp 255 2125 2151
intro 2152
mp 52 434 1173
intro 2154
subst 52 150 1 1178 2022
mp 52 434 2156
intro 2157
mp 199 2155 2158
intro 2159
dne 2160
mp 52 434 2161
intro 2162
subst 52 149 1 1225 2075
mp 52 434 2164
intro 2165
mp 156 2163 2166
intro 2167
dne 2168
mp 52 434 2169
intro 2170
subst 52 0 1 1311 2112
mp 52 434 2172
intro 2173
mp 122 2171 2174
intro 2175
dne 2176
intro 2177
gen 2178
mp 253 2153 2179
intro 2180
mp 249 434 1173
intro 2182
= 150 150
imp 2184 1183
imp 1183 2184
intro 1065
mp 2186 434 2187
intro 1204
mp 2185 2188 2189
intro 2190
subst 249 150 1 1178 2191
mp 249 434 2192
intro 2193
mp 199 2183 2194
intro 2195
dne 2196
mp 249 434 2197
intro 2198
imp 1180 2049
imp 2049 1180
imp 244 244
imp 1183 2202
spec 2067 150 2068
spec 2203 149 2204
mp 1183 2205 1204
mp 2049 2206 434
mp 2049 2050 2207
intro 2208
mp 2049 2209 434
intro 2210
dne 2211
intro 2212
mp 2201 434 2213
mp 2200 2214 1649
intro 2215
subst 249 149 1 1225 2216
mp 249 434 2217
intro 2218
mp 156 2199 2219
intro 2220
dne 2221
mp 249 434 2222
intro 2223
imp 1662 2058
imp 2058 1662
imp 244 166
imp 311 2227
spec 2104 150 2105
spec 2228 0 2229
mp 311 2230 1068
mp 2058 2231 434
mp 2090 2091 2232
intro 2233
mp 2058 2234 434
intro 2235
dne 2236
intro 2237
mp 2226 434 2238
mp 2225 2239 1670
intro 2240
subst 249 0 1 1311 2241
mp 249 434 2242
intro 2243
mp 122 2224 2244
intro 2245
dne 2246
intro 2247
gen 2248
mp 251 2181 2249
intro 2250
imp 166 244
imp 2049 2252
spec 2067 149 2068
spec 2253 149 2254
mp 2049 2255 434
mp 1318 2256 1327
mp 2049 2050 2257
intro 2258
mp 2049 2259 434
intro 2260
dne 2261
intro 2262
mp 2201 434 2263
mp 2200 2264 1649
intro 2265
subst 249 149 1 1225 2266
mp 249 434 2267
intro 2268
mp 156 2199 2269
intro 2270
dne 2271
mp 249 434 2272
intro 2273
mp 2058 2078 434
intro 2275
dne 2276
intro 2277
mp 2226 434 2278
mp 2225 2279 1670
intro 2280
subst 249 0 1 1311 2281
mp 249 434 2282
intro 2283
mp 122 2274 2284
intro 2285
dne 2286
intro 2287
gen 2288
mp 251 2251 2289
intro 2290
mp 237 434 1173
intro 2292
imp 1705 2058
imp 2058 1705
mp 2295 434 2238
mp 2294 2296 1714
intro 2297
subst 237 150 1 1178 2298
mp 237 434 2299
intro 2300
mp 199 2293 2301
intro 2302
dne 2303
mp 237 434 2304
intro 2305
imp 1727 2090
imp 2090 1727
imp 1318 181
spec 2104 149 2105
spec 2309 0 2310
mp 1318 2311 1327
mp 2090 2312 434
mp 2090 2091 2313
intro 2314
mp 2090 2315 434
intro 2316
dne 2317
intro 2318
mp 2308 434 2319
mp 2307 2320 1738
intro 2321
subst 237 149 1 1225 2322
mp 237 434 2323
intro 2324
mp 156 2306 2325
intro 2326
dne 2327
mp 237 434 2328
intro 2329
= 0 0
imp 2331 2095
imp 2095 2331
refl 0
law 2334
intro 2335
mp 2333 434 2336
intro 2112
mp 2332 2337 2338
intro 2339
subst 237 0 1 1311 2340
mp 237 434 2341
intro 2342
mp 122 2330 2343
intro 2344
dne 2345
intro 2346
gen 2347
mp 239 2291 2348
intro 2349
mp 226 434 1173
intro 2351
imp 1705 1980
imp 1980 1705
mp 1980 1988 434
intro 2355
dne 2356
intro 2357
mp 2354 434 2358
mp 2353 2359 1714
intro 2360
subst 226 150 1 1178 2361
mp 226 434 2362
intro 2363
mp 199 2352 2364
intro 2365
dne 2366
mp 226 434 2367
intro 2368
imp 1727 2049
imp 2049 1727
mp 2371 434 2263
mp 2370 2372 1738
intro 2373
subst 226 149 1 1225 2374
mp 226 434 2375
intro 2376
mp 156 2369 2377
intro 2378
dne 2379
mp 226 434 2380
intro 2381
imp 2331 1318
imp 1318 2331
mp 2384 434 2336
intro 1327
mp 2383 2385 2386
intro 2387
subst 226 0 1 1311 2388
mp 226 434 2389
intro 2390
mp 122 2382 2391
intro 2392
dne 2393
intro 2394
gen 2395
mp 228 2350 2396
intro 2397
mp 215 434 1173
intro 2399
imp 2049 1951
imp 1951 2049
mp 1951 1968 434
intro 2403
dne 2404
intro 2405
mp 2402 434 2406
mp 2401 2407 2213
intro 2408
subst 215 150 1 1178 2409
mp 215 434 2410
intro 2411
mp 199 2400 2412
intro 2413
dne 2414
mp 215 434 2415
intro 2416
imp 1318 1183
imp 1183 1318
mp 2419 434 2386
mp 2418 2420 2189
intro 2421
subst 215 149 1 1225 2422
mp 215 434 2423
intro 2424
mp 156 2417 2425
intro 2426
dne 2427
mp 215 434 2428
intro 2429
imp 2054 311
imp 311 2054
intro 2075
mp 2432 434 2433
intro 1068
mp 2431 2434 2435
intro 2436
subst 215 0 1 1311 2437
mp 215 434 2438
intro 2439
mp 122 2430 2440
intro 2441
dne 2442
intro 2443
gen 2444
mp 217 2398 2445
intro 2446
mp 204 434 1173
intro 2448
imp 2184 44
imp 2450 2049
imp 2049 2450
mp 2452 434 2213
mp 2184 434 1065
intro 2454
mp 2450 2455 434
intro 2456
dne 2457
intro 2458
mp 2451 2453 2459
intro 2460
subst 204 150 1 1178 2461
mp 204 434 2462
intro 2463
mp 199 2449 2464
intro 2465
dne 2466
mp 204 434 2467
intro 2468
imp 1180 44
imp 2470 1318
imp 1318 2470
intro 1205
mp 2472 434 2473
mp 2471 2474 2386
intro 2475
subst 204 149 1 1225 2476
mp 204 434 2477
intro 2478
mp 156 2469 2479
intro 2480
dne 2481
mp 204 434 2482
intro 2483
imp 1662 44
imp 2485 2054
imp 2054 2485
intro 1666
mp 2487 434 2488
mp 2486 2489 2433
intro 2490
subst 204 0 1 1311 2491
mp 204 434 2492
intro 2493
mp 122 2484 2494
intro 2495
dne 2496
intro 2497
gen 2498
mp 206 2447 2499
intro 2500
mp 196 434 1173
intro 2502
imp 1705 44
imp 2504 1147
imp 2505 2049
imp 2049 2505
mp 2507 434 2213
mp 2504 434 1710
mp 1147 1208 2509
intro 2510
mp 2505 2511 434
intro 2512
dne 2513
intro 2514
mp 2506 2508 2515
intro 2516
subst 196 150 1 1178 2517
mp 196 434 2518
intro 2519
mp 199 2503 2520
intro 2521
dne 2522
mp 196 434 2523
intro 2524
imp 1727 44
imp 2526 1361
imp 2527 1318
imp 1318 2527
intro 1731
intro 2530
mp 2529 434 2531
mp 2528 2532 2386
intro 2533
subst 196 149 1 1225 2534
mp 196 434 2535
intro 2536
mp 156 2525 2537
intro 2538
dne 2539
mp 196 434 2540
intro 2541
imp 2331 44
imp 2543 1312
imp 2544 2054
imp 2054 2544
mp 2331 434 2335
intro 2547
mp 2543 2548 434
intro 2549
dne 2550
intro 2551
intro 2552
mp 2546 434 2553
mp 2545 2554 2433
intro 2555
subst 196 0 1 1311 2556
mp 196 434 2557
intro 2558
mp 122 2542 2559
intro 2560
dne 2561
intro 2562
gen 2563
mp 198 2501 2564
intro 2565
mp 184 434 1173
intro 2567
imp 311 311
mp 2569 434 2435
mp 2569 2570 2435
intro 2571
subst 184 150 1 1178 2572
mp 184 434 2573
intro 2574
mp 199 2568 2575
intro 2576
dne 2577
mp 184 434 2578
intro 2579
imp 1318 1318
mp 2581 434 2386
mp 2581 2582 2386
intro 2583
subst 184 149 1 1225 2584
mp 184 434 2585
intro 2586
mp 156 2580 2587
intro 2588
dne 2589
mp 184 434 2590
intro 2591
imp 2090 2090
mp 2090 2115 434
intro 2594
dne 2595
intro 2596
mp 2593 434 2597
mp 2593 2598 2319
intro 2599
subst 184 0 1 1311 2600
mp 184 434 2601
intro 2602
mp 122 2592 2603
intro 2604
dne 2605
intro 2606
gen 2607
mp 186 2566 2608
intro 2609
mp 178 434 1173
intro 2611
imp 2504 311
imp 311 2504
intro 1710
mp 2614 434 2615
mp 2613 2616 2435
intro 2617
subst 178 150 1 1178 2618
mp 178 434 2619
intro 2620
mp 199 2612 2621
intro 2622
dne 2623
mp 178 434 2624
intro 2625
imp 2526 1318
imp 1318 2526
intro 1734
mp 2628 434 2629
mp 2627 2630 2386
intro 2631
subst 178 149 1 1225 2632
mp 178 434 2633
intro 2634
mp 156 2626 2635
intro 2636
dne 2637
mp 178 434 2638
intro 2639
imp 2543 2090
imp 2090 2543
mp 2642 434 2319
mp 2641 2643 2552
intro 2644
subst 178 0 1 1311 2645
mp 178 434 2646
intro 2647
mp 122 2640 2648
intro 2649
dne 2650
intro 2651
gen 2652
mp 180 2610 2653
intro 2654
mp 171 434 1173
intro 2656
imp 1147 44
imp 2658 2184
imp 2659 311
imp 311 2659
intro 2187
mp 2661 434 2662
mp 2660 2663 2435
intro 2664
subst 171 150 1 1178 2665
mp 171 434 2666
intro 2667
mp 199 2657 2668
intro 2669
dne 2670
mp 171 434 2671
intro 2672
imp 1361 44
imp 2674 1180
imp 2675 1318
imp 1318 2675
mp 1361 434 1731
intro 2678
mp 2674 2679 434
intro 2680
dne 2681
intro 2682
intro 2683
mp 2677 434 2684
mp 2676 2685 2386
intro 2686
subst 171 149 1 1225 2687
mp 171 434 2688
intro 2689
mp 156 2673 2690
intro 2691
dne 2692
mp 171 434 2693
intro 2694
imp 1312 44
imp 2696 1662
imp 2697 2090
imp 2090 2697
mp 2699 434 2319
mp 2696 434 1328
mp 1662 1666 2701
intro 2702
mp 2697 2703 434
intro 2704
dne 2705
intro 2706
mp 2698 2700 2707
intro 2708
subst 171 0 1 1311 2709
mp 171 434 2710
intro 2711
mp 122 2695 2712
intro 2713
dne 2714
intro 2715
gen 2716
mp 173 2655 2717
intro 2718
mp 159 434 1173
intro 2720
subst 159 150 1 1178 2662
mp 159 434 2722
intro 2723
mp 199 2721 2724
intro 2725
dne 2726
mp 159 434 2727
intro 2728
subst 159 149 1 1225 2684
mp 159 434 2730
intro 2731
mp 156 2729 2732
intro 2733
dne 2734
mp 159 434 2735
intro 2736
subst 159 0 1 1311 2552
mp 159 434 2738
intro 2739
mp 122 2737 2740
intro 2741
dne 2742
intro 2743
gen 2744
mp 161 2719 2745
intro 2746
+ 17 149
+ 2748 1
+ 5 149
= 2749 2750
imp 2751 44
all 2752
imp 2753 44
spec 101 149 984
= 112 2750
imp 2756 44
all 2757
imp 2758 44
= 2749 111
imp 2760 44
all 2761
imp 2762 44
+ 62 149
+ 2764 1
= 2765 334
imp 2766 44
all 2767
imp 2768 44
= 2765 5
imp 2770 44
all 2771
imp 2772 44
imp 1112 2773
imp 2769 2774
+ 77 149
+ 2776 1
= 2777 17
imp 2778 44
all 2779
imp 2780 44
= 2777 5
imp 2782 44
all 2783
imp 2784 44
imp 58 2785
imp 2781 2786
all 2787
spec 75 2750 434
spec 2788 6 2789
spec 2775 1256 2790
= 2750 6
= 2748 1
imp 2793 2773
spec 60 2750 434
spec 2794 6 2795
= 1 111
= 111 1
= 25 37
spec 15 5 434
spec 2799 149 2800
= 1 2748
+ 5 0
s 2803
+ 17 0
s 2805
= 2806 123
add0 5
law 2808
refl 2804
law 2810
subst 2807 2803 5 2809 2811
addS 5 0
law 2813
subst 2793 2804 6 2812 2814
refl 2750
law 2816
subst 2802 2750 6 2815 2817
subst 2798 2750 1248 2801 2818
refl 6
law 2820
subst 2797 6 1248 2819 2821
subst 2793 1248 6 2822 2801
mp 2792 2796 2823
mp 2763 2791 2824
= 7 2750
imp 2826 44
all 2827
imp 2828 44
= 335 111
imp 2830 44
all 2831
imp 2832 44
imp 116 1112
imp 2833 2834
= 345 5
imp 2836 44
all 2837
imp 2838 44
imp 58 2839
imp 626 2840
all 2841
spec 75 6 434
spec 2842 123 2843
spec 2835 1256 2844
mp 145 2845 434
= 123 1256
= 6 1
imp 2848 116
spec 60 123 434
spec 2849 1256 2850
= 1 2750
spec 15 1 434
spec 14 149 2853
refl 1256
law 2855
subst 2852 1256 162 2854 2856
= 2750 1
s 1196
= 2804 123
add0 1
law 2861
refl 2859
law 2863
subst 2860 1196 1 2862 2864
addS 1 0
law 2866
subst 2858 2859 123 2865 2867
subst 2852 1256 123 2868 2856
subst 2848 1256 162 2854 2869
subst 2848 162 1256 2857 2870
mp 2847 2851 2871
mp 2829 2846 2872
mp 2759 2825 2873
mp 2754 2755 2874
intro 2875
gen 2876
gen 2877
mp 148 2747 2878
intro 2879
= 112 17
imp 2881 44
all 2882
imp 2883 44
spec 109 5 434
imp 58 1112
imp 339 2886
spec 2842 1 2843
spec 2887 5 2888
spec 1114 1 1115
mp 58 2890 434
mp 117 2891 434
mp 116 2889 2892
mp 137 2893 434
mp 2884 2885 2894
intro 2895
dne 2896
intro 2897
intro 2898
gen 2899
gen 2900
mp 141 2880 2901
intro 2902
spec 128 1 434
mp 122 2904 434
spec 347 1 434
= 832 1
= 1 62
subst 543 85 17 434 545
refl 17
law 2910
subst 2908 17 85 2909 2911
= 832 78
subst 1142 5 123 434 1144
+ 149 549
+ 62 123
+ 77 6
= 1 2917
= 2917 1
+ 62 162
+ 77 1248
= 2921 1
+ 149 63
+ 149 502
= 2924 162
+ 1 77
= 78 2926
spec 15 62 434
spec 2927 1 2928
refl 2923
law 2930
subst 2925 63 549 2929 2931
+ 77 162
+ 149 78
= 2933 2934
+ 505 8
+ 5 918
= 2936 2937
all 2938
spec 29 62 434
spec 2939 149 2940
spec 2935 1 2941
subst 2922 2923 2915 2932 2942
= 2917 78
refl 2916
law 2945
subst 2944 123 162 2870 2946
subst 2919 2920 2915 2943 2947
subst 2918 2916 2915 2948 2946
+ 149 62
+ 2950 1
+ 149 77
+ 2952 5
= 2953 1
+ 2952 1
= 2955 2934
spec 1252 62 1253
spec 2956 1 2957
subst 2954 2923 2915 2932 2958
= 832 13
= 344 1
spec 2927 149 2928
= 1 2776
= 2776 1
+ 62 0
s 2965
+ 77 0
s 2967
= 2968 123
add0 62
law 2970
refl 2966
law 2972
subst 2969 2965 62 2971 2973
addS 62 0
law 2975
subst 2964 2966 334 2974 2976
refl 2764
law 2978
subst 2963 2764 334 2977 2979
subst 2961 2764 2950 2962 2980
refl 335
law 2982
subst 2960 334 2950 2981 2983
subst 2907 2951 2915 2959 2984
subst 2907 2915 2916 2949 2985
subst 2913 123 5 2914 2986
subst 2907 85 17 2912 2987
mp 336 2906 2988
intro 2989
mp 349 434 2990
intro 2991
gen 2992
mp 126 2905 2993
intro 2994
dne 2995
mp 339 434 2996
intro 2997
= 62 1
= 62 63
= 1 2965
add0 17
law 3002
refl 2805
law 3004
subst 3001 2805 17 3003 3005
subst 3000 0 1 1311 3006
subst 2999 25 5 434 3007
mp 32 434 3008
intro 3009
dne 3010
mp 339 434 3011
intro 3012
mp 122 2998 3013
intro 3014
dne 3015
mp 339 434 3016
intro 3017
gen 3018
mp 57 434 3019
intro 3020
dne 3021
intro 3022
intro 3023
gen 3024
gen 3025
mp 133 2903 3026
intro 3027
= 123 0
imp 3029 44
= 6 123
imp 3031 44
all 3032
imp 3033 44
imp 3030 3034
imp 128 3035
all 3036
= 0 123
imp 3038 44
all 3039
imp 3040 44
imp 2543 3041
ind 128
dne 2548
intro 3044
mp 3042 3043 3045
= 123 123
spec 3032 1 434
refl 123
law 3049
mp 3047 3048 3050
intro 3051
intro 3052
intro 3053
gen 3054
mp 3037 3046 3055
mp 129 3028 3056
intro 3057
mp 116 2889 434
spec 60 1 434
spec 59 5 3060
subst 1142 5 1 434 1144
mp 287 3061 3062
mp 137 3059 3063
mp 2884 2885 3064
intro 3065
intro 3066
gen 3067
gen 3068
mp 120 3058 3069
intro 3070
nz 1
law 3072
+ 5 123
= 3074 2803
+ 1 6
= 3076 1196
= 6 0
imp 3077 3078
+ 1 111
= 3080 13
= 111 5
imp 3081 3082
all 3083
spec 41 123 434
spec 3084 0 3085
spec 3079 5 3086
+ 17 6
= 3088 1
+ 111 5
= 3090 1
= 1 2805
refl 2803
law 3093
subst 3092 2803 5 2809 3094
subst 3091 5 2803 3095 434
+ 149 13
= 1 3090
+ 149 17
+ 3099 5
= 3100 1
+ 149 18
= 3102 162
spec 2799 1 2800
refl 1250
law 3105
subst 3103 8 13 3104 3106
+ 3099 1
+ 149 25
= 3108 3109
spec 1252 5 1253
spec 3110 1 3111
subst 3101 1250 3097 3107 3112
= 3090 13
refl 7
law 3115
subst 3114 6 1248 2819 3116
subst 3091 1249 3097 3113 3117
subst 3098 7 3097 3118 3116
+ 5 162
+ 17 1248
= 3121 1
+ 17 162
= 3123 3109
+ 62 8
+ 5 63
= 3125 3126
all 3127
spec 29 5 434
spec 3128 149 3129
spec 3124 1 3130
subst 3122 1250 3097 3107 3131
= 3088 25
refl 3074
law 3134
subst 3133 123 162 2870 3135
subst 3089 3120 3097 3132 3136
subst 3089 3097 7 3119 3137
subst 3089 7 2803 3096 3138
mp 3075 3087 3139
mp 3029 3073 3140
mp 44 434 3141
intro 3142
gen 3143
mp 107 434 3144
intro 3145
dne 3146
intro 3147
gen 3148
mp 110 3071 3149
intro 3150
spec 80 1 434
+ 63 5
= 3153 18
= 903 63
= 502 62
imp 3155 3156
= 948 8
= 589 5
imp 3158 3159
all 3160
spec 35 63 434
spec 3161 17 3162
spec 3157 5 3163
+ 502 17
= 3165 1
+ 1 540
+ 83 5
= 1 3168
= 3168 1
+ 540 1
+ 557 5
= 3172 1
+ 5 549
spec 3128 1 3129
spec 27 62 3175
+ 17 502
= 3177 25
refl 3126
law 3179
subst 3178 63 549 2929 3180
+ 557 1
+ 17 78
= 3182 3183
= 96 3125
all 3185
spec 23 5 434
spec 3186 62 3187
spec 3184 1 3188
subst 3173 3126 3174 3181 3189
subst 3173 3174 3167 3176 3190
= 3168 13
spec 2927 5 2928
refl 96
law 3194
subst 3192 85 540 3193 3195
subst 3170 3171 3167 3191 3196
subst 3169 96 3167 3197 3195
+ 549 5
+ 5 77
+ 3200 17
= 3201 1
+ 1 85
+ 5 83
= 3204 8
refl 3203
law 3206
subst 3205 85 540 3193 3207
+ 3200 1
+ 5 78
= 3209 3210
spec 23 1 434
spec 22 62 3212
spec 3211 5 3213
subst 3202 3203 3167 3208 3214
= 3165 37
refl 3153
law 3217
subst 3216 63 549 2929 3218
subst 3166 3199 3167 3215 3219
subst 3166 3167 96 3198 3220
subst 3166 96 18 434 3221
mp 3154 3164 3222
mp 64 3152 3223
intro 3224
mp 82 434 3225
intro 3226
gen 3227
mp 99 434 3228
intro 3229
dne 3230
intro 3231
gen 3232
gen 3233
gen 3234
mp 104 3151 3235
intro 3236
+ 641 1
= 3238 83
imp 3239 44
all 3240
imp 3241 44
+ 739 1
= 3243 641
imp 3244 44
all 3245
imp 3246 44
+ 641 8
= 3248 83
spec 3245 8 434
+ 739 18
= 3251 549
= 1 505
= 1 679
refl 506
law 3255
subst 3254 506 77 434 3256
refl 77
law 3258
subst 3253 77 506 3257 3259
= 3251 1016
= 1 502
refl 63
law 3263
subst 3262 63 17 434 3264
subst 2908 17 63 3265 2911
= 3251 1
+ 62 505
+ 5 3268
+ 1 3269
+ 506 63
+ 679 502
= 1 3272
= 3272 1
+ 5 505
+ 3275 549
+ 17 660
+ 3277 3200
= 3278 1
+ 1 3268
+ 5 3280
spec 27 3268 3175
+ 505 549
+ 5 3283
+ 660 3200
+ 17 3285
= 3286 25
= 3285 1
+ 1 641
+ 5 739
= 3290 8
+ 1 660
= 1011 3292
spec 15 505 434
spec 3293 62 3294
refl 3289
law 3296
subst 3291 641 3268 3295 3297
+ 660 8
+ 5 1011
= 3299 3300
+ 795 8
+ 795 1
+ 5 3303
= 3302 3304
all 3305
spec 29 505 434
spec 3306 1 3307
spec 3301 62 3308
subst 3288 3289 3280 3298 3309
refl 3284
law 3311
subst 3287 3283 3280 3310 3312
+ 3277 1
+ 17 1011
= 3314 3315
spec 3186 505 3187
spec 3316 549 3317
subst 3279 3284 3281 3313 3318
subst 3279 3281 3270 3282 3319
+ 3275 63
+ 3277 502
= 3322 3314
refl 3321
law 3324
subst 3323 63 549 2929 3325
+ 1 502
= 3272 3327
spec 3293 5 3294
refl 3271
law 3330
subst 3328 506 3275 3329 3331
subst 3274 3321 3276 3326 3332
subst 3274 3276 3270 3320 3333
subst 3273 3271 3270 3334 3331
+ 3268 13
+ 77 660
+ 3337 562
= 3338 1
+ 1 3275
+ 62 3340
+ 5 3277
+ 77 3342
= 3343 1
+ 62 3275
+ 1 3345
+ 77 3277
+ 5 3347
= 3348 8
+ 77 25
= 3350 3183
spec 2939 5 2940
spec 3351 505 3352
refl 3346
law 3354
subst 3349 3345 3269 3353 3355
+ 77 8
= 3357 3210
spec 2939 1 2940
spec 3358 3275 3359
subst 3344 3346 3270 3356 3360
+ 505 13
+ 62 3362
+ 660 562
+ 77 3364
= 3365 78
= 3364 1
+ 1 506
+ 5 679
= 3369 8
refl 3368
law 3371
subst 3370 506 3275 3329 3372
spec 3301 5 3308
subst 3367 3368 3340 3373 3374
refl 3363
law 3376
subst 3366 3362 3340 3375 3377
+ 3337 1
+ 77 1011
= 3379 3380
= 913 2936
all 3382
spec 23 62 434
spec 3383 505 3384
spec 3381 13 3385
subst 3339 3363 3341 3378 3386
subst 3339 3341 3270 3361 3387
+ 3268 8
+ 3337 18
= 3390 3379
refl 3389
law 3392
subst 3391 8 13 3104 3393
+ 1 18
= 3251 3395
refl 3248
law 3397
subst 3396 641 3268 3295 3398
subst 3267 3389 3336 3394 3399
subst 3267 3336 3270 3388 3400
subst 3267 3270 3271 3335 3401
subst 3261 63 17 3266 3402
subst 3252 506 77 3260 3403
mp 3249 3250 3404
intro 3405
mp 3247 434 3406
intro 3407
gen 3408
mp 66 434 3409
intro 3410
dne 3411
mp 3242 434 3412
intro 3413
gen 3414
mp 81 434 3415
intro 3416
dne 3417
intro 3418
intro 3419
gen 3420
gen 3421
gen 3422
gen 3423
mp 95 3237 3424
intro 3425
= 3357 17
spec 945 8 434
+ 505 18
= 3429 1
= 3429 13
= 1 77
= 1 589
refl 502
law 3434
subst 3433 502 62 434 3435
refl 62
law 3437
subst 3432 62 502 3436 3438
+ 1 3200
+ 589 5
= 1 3441
= 3441 1
+ 17 505
+ 3444 5
= 3445 1
+ 5 2926
spec 27 77 3175
+ 17 506
= 3449 25
+ 1 505
= 918 3451
spec 15 77 434
spec 3452 1 3453
refl 3210
law 3455
subst 3450 78 2926 3454 3456
+ 3444 1
+ 17 918
= 3458 3459
spec 3186 77 3187
spec 3460 1 3461
subst 3446 3210 3447 3457 3462
subst 3446 3447 3440 3448 3463
= 3441 13
spec 3452 5 3453
refl 903
law 3467
subst 3465 502 3200 3466 3468
subst 3443 3209 3440 3464 3469
subst 3442 903 3440 3470 3468
+ 77 13
+ 505 562
= 3473 1
+ 5 589
= 3475 8
refl 3327
law 3477
subst 3476 502 3200 3466 3478
all 3301
spec 29 77 434
spec 3480 1 3481
spec 2938 5 3482
subst 3474 3327 3440 3479 3483
= 3429 918
refl 3357
law 3486
subst 3485 8 13 3104 3487
subst 3430 3472 3440 3484 3488
subst 3430 3440 903 3471 3489
subst 3431 502 62 3439 3490
subst 3430 63 17 3266 3491
mp 3427 3428 3492
intro 3493
mp 947 434 3494
intro 3495
gen 3496
mp 66 434 3497
intro 3498
dne 3499
mp 980 434 3500
intro 3501
gen 3502
mp 66 434 3503
intro 3504
dne 3505
intro 3506
intro 3507
gen 3508
gen 3509
gen 3510
mp 76 3426 3511
intro 3512
= 2803 1
spec 56 0 434
= 2805 1
subst 3516 5 1 434 2809
mp 3514 3515 3517
intro 3518
intro 3519
gen 3520
gen 3521
mp 61 3513 3522
intro 3523
spec 50 1 434
spec 3 1 434
mp 3 3525 3526
intro 3527
gen 3528
mp 53 3524 3529
intro 3530
= 1196 1
spec 45 0 434
mp 3532 3533 2862
intro 3534
gen 3535
mp 48 3531 3536
intro 3537
= 63 25
= 62 17
imp 3539 3540
= 78 8
= 77 5
imp 3542 3543
all 3544
spec 35 17 434
spec 3545 5 3546
spec 3541 1 3547
spec 14 5 2853
subst 541 13 8 3549 434
subst 542 37 8 3550 552
mp 31 3548 3551
intro 3552
gen 3553
gen 3554
gen 3555
mp 42 3538 3556
intro 3557
+ 17 123
= 3559 3074
imp 3560 32
imp 33 3561
all 3562
= 2803 1196
imp 3564 54
ind 33
subst 3516 1196 1 2862 434
subst 1088 2803 1 3567 3095
intro 3568
mp 3565 3566 3569
= 875 9
inj 25 8
law 3572
= 328 1
+ 62 6
= 3575 1
addS 5 1
law 3577
subst 3576 3074 9 3578 434
= 1 3575
addS 17 1
law 3581
refl 3559
law 3583
subst 3580 3559 875 3582 3584
subst 3574 3559 9 3579 3585
mp 3571 3573 3586
mp 31 434 3587
intro 3588
intro 3589
gen 3590
mp 3563 3570 3591
gen 3592
gen 3593
mp 36 3558 3594
intro 3595
+ 62 18
= 3597 1
+ 495 5
= 3599 1
+ 562 1
+ 17 63
= 968 3602
spec 3186 17 3187
spec 3603 1 3604
= 3599 13
refl 19
law 3607
subst 3606 18 562 564 3608
subst 3600 3601 26 3605 3609
= 1 3599
+ 62 25
= 898 3612
= 903 3357
all 3614
spec 23 17 434
spec 3615 5 3616
spec 3613 1 3617
subst 3611 19 20 3618 3608
subst 3598 19 26 3610 3619
gen 3620
gen 3621
gen 3622
mp 30 3596 3623
intro 3624
+ 18 123
+ 17 3074
= 3626 3627
imp 21 3628
all 3629
+ 8 0
+ 5 1196
= 3631 3632
ind 21
+ 18 0
= 3635 1
= 18 25
= 1 2803
refl 1196
law 3639
subst 3638 1196 1 2862 3640
refl 8
law 3642
subst 3637 1 1196 3641 3643
add0 8
law 3645
subst 3636 8 3632 3644 3646
mp 3633 3634 3647
+ 495 6
= 3649 1
s 19
s 3599
= 3652 1
s 20
s 3597
= 3655 1
+ 17 9
s 18
+ 62 3658
= 3659 63
= 1 3088
subst 3661 3074 9 3578 3135
refl 3657
law 3663
subst 3660 9 3074 3662 3664
= 1 3659
addS 17 8
law 3667
subst 3666 3657 3654 3668 3664
subst 3656 3657 3627 3665 3669
= 3652 123
refl 3651
law 3672
subst 3671 19 20 434 3673
subst 3653 3654 3627 3670 3674
addS 18 1
law 3676
subst 3650 3651 3627 3675 3677
intro 3678
gen 3679
mp 3630 3648 3680
gen 3681
gen 3682
mp 24 3625 3683
intro 3684
+ 123 5
= 3074 3686
imp 14 3687
all 3688
= 1196 2
ind 14
+ 0 5
= 1 3692
refl 2
law 3694
subst 3693 2 1 3526 3695
subst 3514 1 2 3696 2862
mp 3690 3691 3697
= 3658 1
s 13
+ 6 17
= 1 3701
spec 11 1 434
spec 10 5 3703
refl 3686
law 3705
subst 3702 3686 3700 3704 3706
= 3658 123
refl 9
law 3709
subst 3708 8 13 434 3710
subst 3699 3700 3686 3707 3711
subst 3089 9 3686 3712 3578
intro 3713
gen 3714
mp 3689 3698 3715
gen 3716
mp 16 3685 3717
intro 3718
+ 6 123
s 3074
= 3720 3721
imp 10 3722
all 3723
+ 123 0
= 3725 2859
ind 10
+ 6 0
= 3728 1
subst 3031 1 1196 3641 3050
add0 123
law 3731
subst 3729 123 2859 3730 3732
mp 3726 3727 3733
+ 111 6
= 3735 1
s 7
s 3090
= 3738 1
s 9
s 3658
= 3741 123
refl 3740
law 3743
subst 3742 9 3074 3662 3744
= 3738 123
refl 3737
law 3747
subst 3746 7 9 434 3748
subst 3739 3740 3721 3745 3749
addS 6 1
law 3751
subst 3736 3737 3721 3750 3752
intro 3753
gen 3754
mp 3724 3734 3755
gen 3756
mp 12 3719 3757
intro 3758
+ 0 123
= 3760 123
imp 3 3761
all 3762
ind 3
mp 2109 3764 1775
+ 0 6
= 3766 1
s 2
s 3692
= 3769 123
refl 3768
law 3771
subst 3770 2 1 434 3772
addS 0 1
law 3774
subst 3767 3768 123 3773 3775
intro 3776
gen 3777
mp 3763 3765 3778
mp 4 3759 3779"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) → (((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((n0 = 0) → False)) → ((((n0 = 0) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) → (((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → ((n0 = (Nat.succ (Nat.succ 0))) → False)) → ((((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False)) → ((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0)) → (((n0 = 0) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0)) → (((n0 = 0) → ((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ (Nat.succ 0))) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ (Nat.succ 0))) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((0 + n1) = n0) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = 0) → False)) → False) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 + n1) = (Nat.succ (Nat.succ 0))) → ((((n0 = n1) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → (n0 = n1)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 + n1) = (Nat.succ (Nat.succ 0))) → ((((n1 = n0) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → (n1 = n0)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 + n1) = (Nat.succ (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → False)) → False)))))) → (((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) = (Nat.succ (Nat.succ 0))) → (((n1 + n3) = (Nat.succ (Nat.succ 0))) → (((((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) = (Nat.succ (Nat.succ 0))) → (((n1 + n3) = (Nat.succ (Nat.succ 0))) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) ∧ ((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((n0 = 0) → False)) ∧ (((n0 = 0) → False) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) ∧ ((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → ((n0 = (Nat.succ (Nat.succ 0))) → False)) ∧ (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0)))) ∧ ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0)) ∧ ((n0 = 0) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0)) ∧ ((n0 = 0) → (∃ n1 : Nat, ((n0 + n1) = 0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (n0 = (Nat.succ (Nat.succ 0)))) ∧ ((n0 = (Nat.succ (Nat.succ 0))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (n0 = (Nat.succ (Nat.succ 0)))) ∧ ((n0 = (Nat.succ (Nat.succ 0))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((0 + n1) = n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = 0)) → False))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)) → False))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ (Nat.succ 0)))) → (((n0 + n1) = (Nat.succ (Nat.succ 0))) → (((n0 = n1) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (n0 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ (Nat.succ 0)))) → (((n0 + n1) = (Nat.succ (Nat.succ 0))) → (((n1 = n0) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (n1 = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ (Nat.succ 0)))) → (((n0 + n1) = (Nat.succ (Nat.succ 0))) → (((n1 = (Nat.succ 0)) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))))))))) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ (Nat.succ 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) = (Nat.succ (Nat.succ 0))) → (((n1 + n3) = (Nat.succ (Nat.succ 0))) → (((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, ((n1 + n4) = n0))) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) = (Nat.succ (Nat.succ 0))) → (((n1 + n3) = (Nat.succ (Nat.succ 0))) → (((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))))))))))))))))))))))) :=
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
