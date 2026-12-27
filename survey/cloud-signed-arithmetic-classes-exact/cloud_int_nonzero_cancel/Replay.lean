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
z
+ 0 1
v n0
+ 3 1
= 2 4
bot
imp 5 6
v n5
* 8 0
v n4
* 10 3
+ 9 11
v n2
* 13 0
v n3
* 15 3
+ 14 16
+ 12 17
* 10 0
* 8 3
+ 19 20
* 15 0
* 13 3
+ 22 23
+ 21 24
= 18 25
+ 8 13
+ 10 15
= 27 28
imp 26 29
imp 7 30
all 31
all 32
all 33
all 34
all 35
all 36"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 25 5
imp 85 80
all 86
imp 87 80
s 17
+ 89 1
= 90 6
imp 91 80
all 92
imp 93 80
imp 88 94
all 95
all 96
= 1 0
imp 98 80
s 1
= 5 100
imp 101 80
all 102
imp 103 80
imp 99 104
all 105
imp 88 80
= 8 17
imp 108 80
all 109
imp 110 80
imp 107 111
all 112
all 113
= 8 0
imp 115 98
all 116
all 117
v n3
+ 119 1
= 120 17
imp 121 80
all 122
imp 123 80
* 17 100
* 5 100
= 125 126
imp 127 37
imp 124 128
all 129
all 130
all 131
all 128
all 133
all 134
imp 111 80
v n5
+ 137 17
v n4
+ 139 119
= 138 140
hyp
spec 113 1 142
spec 112 5 143
mp 136 144 142
v n6
+ 146 119
+ 137 139
= 147 148
* 17 147
* 5 148
+ 150 151
* 17 148
* 5 147
+ 153 154
= 152 155
* 25 148
+ 150 157
* 25 147
+ 153 159
= 158 160
* 147 1
* 148 1
= 162 163
spec 105 1 142
mp 99 165 142
v n7
+ 167 139
+ 146 137
= 168 169
* 168 100
* 169 100
= 171 172
v n8
+ 174 137
* 175 100
+ 167 146
* 177 100
= 176 178
= 175 177
imp 179 180
v n9
+ 182 146
* 183 100
= 184 126
= 183 5
imp 185 186
all 187
spec 134 168 142
spec 188 169 189
spec 181 1 190
* 175 1
* 177 1
= 192 193
subst 194 5 100 142 142
mp 173 191 195
mp 170 142 196
intro 197
gen 198
mp 103 166 199
intro 200
dne 201
intro 202
+ 147 148
* 17 204
+ 205 162
+ 205 163
= 206 207
* 168 5
+ 1 209
* 169 5
+ 1 211
= 210 212
= 209 211
imp 213 214
* 175 17
+ 1 216
= 217 13
= 216 5
imp 218 219
all 220
spec 46 162 142
spec 221 163 222
spec 215 205 223
+ 168 169
* 119 225
+ 226 209
= 227 1
* 119 169
+ 119 5
* 230 168
+ 229 231
= 232 1
* 119 168
* 230 169
+ 234 235
= 236 1
* 1 139
* 1 137
* 17 119
* 17 139
* 17 137
* 17 146
+ 242 243
+ 241 244
+ 240 245
+ 239 246
+ 238 247
+ 226 211
= 1 249
= 249 1
+ 238 239
+ 246 252
* 119 139
* 119 137
* 119 146
* 119 167
+ 256 257
+ 255 258
+ 254 259
* 5 137
* 5 146
+ 261 262
+ 260 263
= 264 1
+ 239 245
+ 238 266
+ 240 267
+ 262 259
+ 261 269
+ 254 270
= 271 1
+ 240 266
+ 238 273
+ 254 269
+ 261 275
+ 261 1
= 276 277
+ 262 1
+ 254 279
+ 254 1
+ 262 281
= 280 282
* 139 137
+ 284 8
+ 284 1
+ 5 286
= 285 287
all 288
spec 34 240 142
spec 289 239 290
spec 283 245 291
refl 274
law 293
subst 278 273 247 292 294
+ 254 277
+ 261 281
= 296 297
spec 289 238 290
spec 298 266 299
subst 272 274 248 295 300
+ 245 252
+ 240 302
+ 259 263
+ 254 304
= 305 281
= 304 1
+ 239 244
+ 238 308
+ 241 309
+ 262 258
+ 261 311
+ 255 312
= 313 1
+ 241 308
+ 238 315
+ 255 311
+ 261 317
= 318 277
+ 255 279
+ 255 1
+ 262 321
= 320 322
* 139 146
+ 324 8
+ 324 1
+ 5 326
= 325 327
all 328
spec 34 241 142
spec 329 239 330
spec 323 244 331
refl 316
law 333
subst 319 315 266 332 334
+ 255 277
+ 261 321
= 336 337
spec 329 238 330
spec 338 308 339
subst 314 316 267 335 340
+ 244 252
+ 241 342
+ 258 263
+ 255 344
= 345 321
= 344 1
+ 239 243
+ 238 348
+ 242 349
+ 262 257
+ 261 351
+ 256 352
= 353 1
+ 242 348
+ 238 355
+ 256 351
+ 261 357
= 358 277
+ 256 279
+ 256 1
+ 262 361
= 360 362
* 139 167
+ 364 8
+ 364 1
+ 5 366
= 365 367
all 368
spec 34 242 142
spec 369 239 370
spec 363 243 371
refl 356
law 373
subst 359 355 308 372 374
+ 256 277
+ 261 361
= 376 377
spec 369 238 370
spec 378 348 379
subst 354 356 309 375 380
+ 243 252
+ 242 382
+ 257 263
+ 256 384
= 385 361
= 384 1
+ 243 239
+ 238 388
+ 257 262
+ 261 390
= 391 277
+ 257 1
+ 1 257
= 393 394
spec 15 243 142
spec 395 239 396
refl 389
law 398
subst 392 388 348 397 399
+ 257 277
+ 261 393
= 401 402
* 139 174
+ 404 8
+ 404 1
+ 5 406
= 405 407
all 408
spec 34 243 142
spec 409 238 410
spec 403 239 411
subst 387 389 349 400 412
refl 383
law 414
subst 386 382 349 413 415
+ 258 1
+ 256 393
= 417 418
+ 364 5
+ 420 1
= 421 365
all 422
spec 23 242 142
spec 423 243 424
spec 419 252 425
subst 347 383 350 416 426
subst 347 350 309 381 427
refl 343
law 429
subst 346 342 309 428 430
+ 259 1
+ 255 417
= 432 433
+ 324 5
+ 435 1
= 436 325
all 437
spec 23 241 142
spec 438 244 439
spec 434 252 440
subst 307 343 310 431 441
subst 307 310 267 341 442
refl 303
law 444
subst 306 302 267 443 445
+ 260 1
+ 254 432
= 447 448
+ 284 5
+ 450 1
= 451 285
all 452
spec 23 240 142
spec 453 245 454
spec 449 252 455
subst 265 303 268 446 456
subst 265 268 248 301 457
+ 246 163
+ 260 211
= 460 447
= 211 1
+ 139 137
* 463 1
+ 137 146
* 465 5
= 466 1
* 139 1
* 137 1
+ 468 469
* 137 5
* 146 5
+ 471 472
= 473 1
+ 238 469
+ 261 472
= 476 277
* 146 1
* 1 146
= 478 479
spec 63 137 142
spec 480 1 481
refl 475
law 483
subst 477 469 239 482 484
+ 1 472
= 473 486
= 469 239
spec 63 139 142
spec 488 1 489
refl 470
law 491
subst 487 468 238 490 492
subst 474 475 252 485 493
* 465 1
+ 469 478
= 495 496
+ 146 5
* 498 1
+ 478 56
= 499 500
all 501
spec 77 139 142
spec 502 137 503
spec 497 1 504
subst 467 470 252 494 505
= 211 61
+ 146 1
+ 1 146
= 508 509
spec 15 137 142
spec 510 139 511
refl 163
law 513
subst 507 148 463 512 514
subst 462 464 252 506 515
refl 459
law 517
subst 461 163 252 516 518
= 249 212
= 226 1
+ 139 465
+ 119 522
* 17 523
+ 146 167
+ 137 525
+ 139 526
* 119 527
= 528 1
* 17 522
+ 240 530
* 119 526
+ 254 532
= 533 281
= 532 1
* 17 465
+ 241 536
* 119 525
+ 255 538
= 539 321
* 119 508
* 119 1
+ 256 542
= 541 543
* 139 8
* 139 5
+ 546 468
= 545 547
all 548
spec 71 17 142
spec 549 137 550
spec 544 146 551
refl 537
law 553
subst 540 536 244 552 554
+ 137 1
* 119 556
+ 255 542
= 557 558
spec 549 139 550
spec 559 465 560
subst 535 537 245 555 561
refl 531
law 563
subst 534 530 245 562 564
+ 139 1
* 119 566
+ 254 542
= 567 568
spec 549 119 550
spec 569 522 570
subst 529 531 246 565 571
= 226 542
= 225 1
+ 119 146
+ 575 463
+ 139 167
+ 577 465
= 578 1
+ 146 463
+ 119 580
+ 167 465
+ 139 582
= 583 566
= 582 1
+ 139 169
+ 137 177
= 587 556
+ 167 1
+ 1 167
= 589 590
spec 15 146 142
spec 591 137 592
refl 586
law 594
subst 588 169 465 593 595
+ 167 556
+ 137 589
= 597 598
+ 174 8
+ 174 1
+ 5 601
= 600 602
all 603
spec 34 146 142
spec 604 139 605
spec 599 137 606
subst 585 586 522 596 607
refl 581
law 609
subst 584 580 522 608 610
+ 577 1
+ 139 589
= 612 613
+ 137 5
+ 615 1
+ 137 8
= 616 617
all 618
spec 23 119 142
spec 619 146 620
spec 614 463 621
subst 579 581 523 611 622
+ 575 148
+ 577 169
= 625 612
refl 624
law 627
subst 626 148 463 512 628
+ 1 169
= 225 630
spec 591 119 592
refl 204
law 633
subst 631 147 575 632 634
subst 574 624 576 629 635
subst 574 576 523 623 636
refl 205
law 638
subst 573 204 523 637 639
subst 521 524 246 572 640
refl 207
law 642
subst 520 205 246 641 643
subst 251 459 253 519 644
subst 251 253 248 458 645
subst 250 207 248 646 643
+ 240 243
+ 241 242
+ 239 649
+ 238 650
+ 648 651
+ 254 257
+ 255 256
+ 262 654
+ 261 655
+ 653 656
= 657 1
+ 243 651
+ 240 659
+ 257 656
+ 254 661
= 662 281
= 661 1
+ 243 650
+ 238 665
+ 257 655
+ 261 667
= 668 277
= 667 1
+ 243 649
+ 239 671
+ 257 654
+ 262 673
= 674 279
= 673 1
+ 243 242
+ 241 677
+ 257 256
+ 255 679
= 680 321
spec 395 242 396
refl 678
law 683
subst 681 677 244 682 684
+ 257 321
+ 255 393
= 686 687
spec 409 241 410
spec 688 242 689
subst 676 678 245 685 690
refl 672
law 692
subst 675 671 245 691 693
+ 257 279
+ 262 393
= 695 696
spec 409 239 410
spec 697 649 698
subst 670 672 266 694 699
refl 666
law 701
subst 669 665 266 700 702
spec 403 650 411
subst 664 666 267 703 704
refl 660
law 706
subst 663 659 267 705 707
+ 653 1
+ 254 393
= 709 710
spec 453 243 454
spec 711 651 712
subst 658 660 268 708 713
subst 658 268 248 301 714
+ 648 157
+ 653 235
= 717 709
= 235 1
* 42 463
+ 5 119
* 721 465
= 722 1
+ 252 649
+ 263 1
+ 261 279
= 725 726
+ 243 5
+ 728 1
+ 243 8
= 729 730
all 731
spec 23 238 142
spec 732 239 733
spec 727 649 734
* 1 463
* 17 463
+ 736 737
* 5 465
* 119 465
+ 739 740
= 741 1
+ 252 737
+ 263 740
= 744 725
spec 559 137 560
refl 743
law 747
subst 745 737 649 746 748
+ 1 740
= 741 750
* 5 556
+ 261 56
= 752 753
spec 71 1 142
spec 70 139 755
spec 754 137 756
refl 738
law 758
subst 751 736 252 757 759
subst 742 743 724 749 760
* 721 1
+ 56 542
= 762 763
spec 77 1 142
spec 76 17 765
spec 764 463 766
subst 723 738 724 761 767
subst 723 724 651 735 768
* 42 148
* 721 169
= 771 762
refl 770
law 773
subst 772 148 463 512 774
* 1 169
= 235 776
+ 1 119
= 120 778
spec 15 17 142
spec 779 1 780
refl 157
law 782
subst 777 25 42 781 783
subst 719 770 720 775 784
subst 719 720 651 769 785
refl 716
law 787
subst 718 157 651 786 788
+ 1 235
= 236 790
= 234 1
* 17 575
spec 569 146 570
= 234 542
refl 150
law 796
subst 795 147 575 632 797
subst 792 793 648 794 798
refl 158
law 800
subst 791 150 648 799 801
subst 237 716 652 789 802
subst 237 652 248 715 803
subst 237 248 207 647 804
= 1 236
subst 806 158 160 142 801
subst 233 158 207 805 807
* 1 119
+ 479 246
+ 809 810
= 1 232
+ 479 648
+ 809 813
+ 649 814
* 5 139
* 5 167
+ 817 653
+ 816 818
+ 654 819
= 820 1
+ 240 244
+ 479 822
+ 809 823
+ 241 824
+ 254 258
+ 817 826
+ 816 827
+ 255 828
= 829 1
+ 241 823
+ 809 831
+ 255 827
+ 816 833
+ 816 1
= 834 835
= 833 1
+ 241 822
+ 479 838
+ 255 826
+ 817 840
+ 817 1
= 841 842
+ 255 281
+ 254 321
= 844 845
spec 329 240 330
spec 846 244 847
refl 839
law 849
subst 843 838 246 848 850
+ 255 842
+ 817 321
= 852 853
spec 329 479 330
spec 854 822 855
subst 837 839 810 851 856
refl 832
law 858
subst 836 831 810 857 859
+ 255 835
+ 816 321
= 861 862
spec 329 809 330
spec 863 823 864
subst 830 832 811 860 865
+ 242 814
+ 241 867
+ 256 819
+ 255 869
= 870 321
= 869 1
+ 242 813
+ 809 873
+ 256 818
+ 816 875
= 876 835
= 875 1
+ 242 648
+ 479 879
+ 256 653
+ 817 881
= 882 842
+ 256 281
+ 254 361
= 884 885
spec 369 240 370
spec 886 243 887
refl 880
law 889
subst 883 879 822 888 890
+ 256 842
+ 817 361
= 892 893
spec 369 479 370
spec 894 648 895
subst 878 880 823 891 896
refl 874
law 898
subst 877 873 823 897 899
+ 256 835
+ 816 361
= 901 902
spec 369 809 370
spec 903 813 904
subst 872 874 824 900 905
refl 868
law 907
subst 871 867 824 906 908
+ 654 1
+ 255 361
= 910 911
spec 438 242 439
spec 912 814 913
subst 821 868 825 909 914
subst 821 825 811 866 915
+ 649 159
+ 654 231
= 918 910
= 231 1
* 42 575
* 721 577
= 922 1
+ 809 479
+ 924 648
+ 816 817
+ 926 1
+ 816 842
= 927 928
+ 242 5
+ 930 1
+ 242 8
= 931 932
all 933
spec 23 809 142
spec 934 479 935
spec 929 648 936
* 1 575
+ 938 793
* 5 577
* 119 577
+ 940 941
= 942 1
+ 924 793
+ 926 941
= 945 927
refl 944
law 947
subst 946 793 648 794 948
+ 1 941
= 942 950
* 5 566
+ 816 56
= 952 953
spec 70 119 755
spec 954 146 955
refl 939
law 957
subst 951 938 924 956 958
subst 943 944 925 949 959
spec 764 575 766
subst 923 939 925 960 961
subst 923 925 814 937 962
* 42 147
* 721 168
= 965 762
refl 964
law 967
subst 966 147 575 632 968
* 1 168
= 231 970
refl 159
law 972
subst 971 25 42 781 973
subst 920 964 921 969 974
subst 920 921 814 963 975
refl 917
law 977
subst 919 159 814 976 978
+ 1 231
= 232 980
= 229 1
= 229 542
refl 153
law 984
subst 983 148 463 512 985
subst 982 737 649 746 986
refl 160
law 988
subst 981 153 649 987 989
subst 233 917 815 979 990
subst 233 815 811 916 991
subst 812 160 811 992 989
+ 246 924
+ 260 926
= 995 1
+ 479 245
+ 809 997
+ 240 998
+ 817 259
+ 816 1000
+ 254 1001
= 1002 1
+ 240 997
+ 809 1004
+ 254 1000
+ 816 1006
= 1007 835
+ 254 842
+ 817 281
= 1009 1010
spec 289 479 290
spec 1011 245 1012
refl 1005
law 1014
subst 1008 1004 810 1013 1015
+ 254 835
+ 816 281
= 1017 1018
spec 289 809 290
spec 1019 997 1020
subst 1003 1005 811 1016 1021
+ 245 924
+ 240 1023
+ 259 926
+ 254 1025
= 1026 281
= 1025 1
+ 479 244
+ 809 1029
+ 241 1030
+ 817 258
+ 816 1032
+ 255 1033
= 1034 1
+ 241 1029
+ 809 1036
+ 255 1032
+ 816 1038
= 1039 835
spec 854 244 855
refl 1037
law 1042
subst 1040 1036 997 1041 1043
spec 863 1029 864
subst 1035 1037 998 1044 1045
+ 244 924
+ 241 1047
+ 258 926
+ 255 1049
= 1050 321
= 1049 1
+ 479 243
+ 809 1053
+ 242 1054
+ 817 257
+ 816 1056
+ 256 1057
= 1058 1
+ 242 1053
+ 809 1060
+ 256 1056
+ 816 1062
= 1063 835
spec 894 243 895
refl 1061
law 1066
subst 1064 1060 1029 1065 1067
spec 903 1053 904
subst 1059 1061 1030 1068 1069
+ 243 924
+ 242 1071
+ 257 926
+ 256 1073
= 1074 361
= 1073 1
+ 243 479
+ 809 1077
+ 257 817
+ 816 1079
= 1080 835
spec 395 479 396
refl 1078
law 1083
subst 1081 1077 1053 1082 1084
+ 257 835
+ 816 393
= 1086 1087
spec 409 809 410
spec 1088 479 1089
subst 1076 1078 1054 1085 1090
refl 1072
law 1092
subst 1075 1071 1054 1091 1093
spec 419 924 425
subst 1052 1072 1055 1094 1095
subst 1052 1055 1030 1070 1096
refl 1048
law 1098
subst 1051 1047 1030 1097 1099
spec 434 924 440
subst 1028 1048 1031 1100 1101
subst 1028 1031 998 1046 1102
refl 1024
law 1104
subst 1027 1023 998 1103 1105
spec 449 924 455
subst 996 1024 999 1106 1107
subst 996 999 811 1022 1108
+ 246 162
+ 260 209
= 1111 447
= 209 1
* 575 1
* 577 5
= 1115 1
+ 542 478
* 167 5
+ 546 1118
= 1119 1
+ 809 478
+ 816 1118
= 1122 835
* 167 1
* 1 167
= 1124 1125
spec 63 146 142
spec 1126 1 1127
refl 1121
law 1129
subst 1123 478 479 1128 1130
+ 1 1118
= 1119 1132
= 468 238
spec 63 119 142
spec 1134 1 1135
refl 1117
law 1137
subst 1133 542 809 1136 1138
subst 1120 1121 924 1131 1139
* 577 1
+ 468 1124
= 1141 1142
* 615 1
+ 469 56
= 1144 1145
all 1146
spec 77 119 142
spec 1147 146 1148
spec 1143 1 1149
subst 1116 1117 924 1140 1150
= 209 61
refl 162
law 1153
subst 1152 147 575 632 1154
subst 1113 1114 924 1151 1155
refl 1110
law 1157
subst 1112 162 924 1156 1158
= 227 210
refl 206
law 1161
subst 1160 205 246 641 1162
subst 228 1110 994 1159 1163
subst 228 994 811 1109 1164
subst 228 811 160 993 1165
subst 228 160 207 808 1166
mp 208 224 1167
mp 164 203 1168
intro 1169
+ 234 776
+ 229 970
= 1171 1172
= 1 230
refl 25
law 1175
subst 1174 25 5 142 1176
subst 1173 5 25 1177 142
mp 161 1170 1178
intro 1179
* 17 169
+ 234 1181
= 1182 1
* 146 17
+ 1184 471
* 119 17
+ 1186 546
+ 1185 1187
* 167 119
+ 1189 1184
* 139 119
* 137 17
+ 1191 1192
+ 1190 1193
= 1194 1
+ 1192 472
* 139 17
* 119 5
+ 1197 1198
+ 1196 1199
* 146 119
* 167 17
+ 1201 1202
* 137 119
+ 1204 1197
+ 1203 1205
= 1206 1
* 5 119
+ 262 649
+ 1208 1209
* 17 168
+ 229 1211
= 1 1212
= 1212 1
+ 1208 262
+ 649 1215
* 17 167
+ 241 1217
+ 654 1218
= 1219 1
+ 262 242
+ 1208 1221
+ 241 1222
+ 1217 256
+ 241 1224
+ 255 1225
= 1226 1
+ 241 1221
+ 1208 1228
+ 255 1224
+ 241 1230
+ 241 1
= 1231 1232
+ 1217 1
+ 255 1234
+ 1217 321
= 1235 1236
spec 329 262 330
spec 1237 242 1238
refl 1229
law 1240
subst 1233 1228 1209 1239 1241
+ 255 1232
+ 241 321
= 1243 1244
spec 329 1208 330
spec 1245 1221 1246
subst 1227 1229 1210 1242 1247
+ 242 1215
+ 241 1249
+ 256 1218
+ 255 1251
= 1252 321
= 1251 1
+ 242 262
+ 1208 1255
+ 256 1217
+ 241 1257
= 1258 1232
+ 1 256
= 361 1260
spec 15 242 142
spec 1261 262 1262
refl 1256
law 1264
subst 1259 1255 1221 1263 1265
+ 256 1232
+ 241 361
= 1267 1268
spec 369 1208 370
spec 1269 262 1270
subst 1254 1256 1222 1266 1271
refl 1250
law 1273
subst 1253 1249 1222 1272 1274
spec 912 1215 913
subst 1220 1250 1223 1275 1276
subst 1220 1223 1210 1248 1277
+ 649 154
+ 654 1211
= 1280 910
= 1211 1
* 5 575
* 17 566
+ 241 67
= 1284 1285
* 119 8
+ 1198 542
= 1287 1288
all 1289
spec 71 5 142
spec 1290 119 1291
spec 1286 146 1292
= 1211 67
refl 154
law 1295
subst 1294 147 575 632 1296
subst 1282 1283 1215 1293 1297
refl 1279
law 1299
subst 1281 154 1215 1298 1300
+ 1 1211
= 1212 1302
refl 155
law 1304
subst 1303 153 649 987 1305
subst 1214 1279 1216 1301 1306
subst 1214 1216 1210 1278 1307
subst 1213 155 1210 1308 1305
+ 1208 241
+ 1221 1310
+ 241 255
+ 1224 1312
= 1313 1
+ 1208 649
+ 262 1315
+ 1217 1232
+ 241 1234
= 1317 1318
* 119 174
+ 1320 8
+ 1320 1
+ 5 1322
= 1321 1323
all 1324
spec 34 262 142
spec 1325 1208 1326
spec 1319 649 1327
+ 242 1310
+ 262 1329
+ 256 1312
+ 1217 1331
= 1332 1234
= 1331 1
+ 242 241
+ 1208 1335
+ 256 255
+ 241 1337
= 1338 1232
spec 1261 241 1262
refl 1336
law 1341
subst 1339 1335 649 1340 1342
spec 1269 241 1270
subst 1334 1336 1315 1343 1344
refl 1330
law 1346
subst 1333 1329 1315 1345 1347
+ 1224 1
+ 1217 361
= 1349 1350
+ 1320 5
+ 1352 1
= 1353 1321
all 1354
spec 23 262 142
spec 1355 242 1356
spec 1351 1310 1357
subst 1314 1330 1316 1348 1358
subst 1314 1316 1210 1328 1359
+ 1221 1199
+ 1224 1205
= 1362 1349
= 1205 1
+ 241 1208
+ 1 255
= 321 1366
spec 15 241 142
spec 1367 1208 1368
+ 241 1198
+ 255 1197
= 1371 321
spec 1134 5 1135
refl 1370
law 1374
subst 1372 1198 1208 1373 1375
+ 1 1197
= 1205 1377
spec 488 17 489
refl 1199
law 1380
subst 1378 1197 241 1379 1381
subst 1364 1370 1365 1376 1382
subst 1364 1365 1310 1369 1383
refl 1361
law 1385
subst 1363 1199 1310 1384 1386
+ 1 1205
= 1206 1388
= 1203 1
+ 242 472
+ 256 1202
= 1392 361
spec 1126 5 1127
refl 1391
law 1395
subst 1393 472 262 1394 1396
+ 1 1202
= 1203 1398
spec 480 17 481
refl 1196
law 1401
subst 1399 1192 242 1400 1402
subst 1390 1391 1255 1397 1403
subst 1390 1255 1221 1263 1404
refl 1200
law 1406
subst 1389 1196 1221 1405 1407
subst 1207 1361 1311 1387 1408
subst 1207 1311 1210 1360 1409
subst 1207 1210 155 1309 1410
subst 1195 1200 155 1411 142
+ 261 648
+ 816 1413
= 1 1194
+ 261 243
+ 816 240
+ 1416 1417
+ 243 257
+ 242 254
+ 1419 1420
= 1421 1
+ 816 648
+ 261 1423
+ 242 1
+ 243 1425
+ 243 1
+ 242 1427
= 1426 1428
+ 257 8
+ 5 393
= 1430 1431
all 1432
spec 34 261 142
spec 1433 816 1434
spec 1429 648 1435
+ 243 1417
+ 261 1437
+ 257 1420
+ 243 1439
= 1440 1427
= 1439 1
+ 243 240
+ 816 1443
+ 257 254
+ 242 1445
= 1446 1425
spec 395 240 396
refl 1444
law 1449
subst 1447 1443 648 1448 1450
+ 257 1425
+ 242 393
= 1452 1453
spec 409 816 410
spec 1454 240 1455
subst 1442 1444 1423 1451 1456
refl 1438
law 1458
subst 1441 1437 1423 1457 1459
+ 1419 1
+ 243 393
= 1461 1462
+ 257 5
+ 1464 1
= 1465 1430
all 1466
spec 23 261 142
spec 1467 243 1468
spec 1463 1417 1469
subst 1422 1438 1424 1460 1470
subst 1422 1424 1414 1436 1471
+ 1416 1187
+ 1419 1193
= 1474 1461
= 1193 1
+ 240 816
+ 1 254
= 281 1478
spec 15 240 142
spec 1479 816 1480
+ 240 546
+ 254 1192
= 1483 281
spec 488 5 489
refl 1482
law 1486
subst 1484 546 816 1485 1487
+ 1 1192
= 1193 1489
spec 1134 17 1135
refl 1187
law 1492
subst 1490 1186 240 1491 1493
subst 1476 1482 1477 1488 1494
subst 1476 1477 1417 1481 1495
refl 1473
law 1497
subst 1475 1187 1417 1496 1498
+ 1 1193
= 1194 1500
= 1190 1
+ 243 261
spec 395 261 396
+ 243 471
+ 257 1184
= 1506 393
spec 480 5 481
refl 1505
law 1509
subst 1507 471 261 1508 1510
+ 1 1184
= 1190 1512
spec 1126 17 1127
refl 1185
law 1515
subst 1513 1184 243 1514 1516
subst 1502 1505 1503 1511 1517
subst 1502 1503 1416 1504 1518
refl 1188
law 1520
subst 1501 1185 1416 1519 1521
subst 1195 1473 1418 1499 1522
subst 1195 1418 1414 1472 1523
subst 1415 1188 1414 1524 1521
+ 816 261
+ 648 1526
+ 653 244
= 1528 1
+ 816 1416
+ 240 1530
+ 242 1419
+ 254 1532
= 1533 1
+ 240 1416
+ 816 1535
+ 254 1419
+ 242 1537
= 1538 1425
+ 254 1427
+ 243 281
= 1540 1541
spec 289 261 290
spec 1542 243 1543
refl 1536
law 1545
subst 1539 1535 1413 1544 1546
+ 254 1425
+ 242 281
= 1548 1549
spec 289 816 290
spec 1550 1416 1551
subst 1534 1536 1414 1547 1552
+ 243 1526
+ 240 1554
+ 257 244
+ 254 1556
= 1557 281
= 1556 1
+ 816 1503
+ 257 243
+ 242 1561
= 1562 1425
refl 1560
law 1564
subst 1563 1503 1416 1504 1565
spec 1454 261 1455
subst 1559 1560 1530 1566 1567
refl 1555
law 1569
subst 1558 1554 1530 1568 1570
spec 711 1526 712
subst 1529 1555 1531 1571 1572
subst 1529 1531 1414 1553 1573
+ 648 151
+ 653 1181
= 1576 709
= 1181 1
* 5 463
* 17 556
+ 242 67
= 1580 1581
spec 1290 139 1291
spec 1582 137 1583
= 1181 67
refl 151
law 1586
subst 1585 148 463 512 1587
subst 1578 1579 1526 1584 1588
refl 1575
law 1590
subst 1577 151 1526 1589 1591
+ 1 1181
= 1182 1593
refl 152
law 1595
subst 1594 150 648 799 1596
subst 1183 1575 1527 1592 1597
subst 1183 1527 1414 1574 1598
subst 1183 1414 1188 1525 1599
subst 1183 1188 155 1412 1600
mp 156 1180 1601
intro 1602
+ 17 0
+ 5 0
= 1604 1605
+ 119 0
= 1607 1
= 230 1
= 1 1604
add0 5
law 1611
refl 1605
law 1613
subst 1610 1605 5 1612 1614
subst 1609 5 1605 1615 142
= 1607 120
= 1 5
refl 1
law 1619
subst 1618 1 0 142 1620
refl 1604
law 1622
subst 1617 0 1 1621 1623
subst 1608 25 1605 1616 1624
subst 1608 1604 1605 1625 1623
mp 1606 142 1626
intro 1627
dne 1628
intro 1629
mp 99 1603 1630
mp 149 142 1631
intro 1632
gen 1633
mp 87 145 1634
intro 1635
dne 1636
mp 141 142 1637
intro 1638
* 8 147
+ 1640 151
* 8 148
+ 1642 154
= 1641 1643
* 5 204
+ 1645 162
+ 1645 163
= 1646 1647
spec 215 1645 223
* 17 225
+ 1650 209
= 1651 1
* 18 168
+ 1653 1181
= 1654 1
* 18 169
+ 1656 1211
= 1657 1
+ 816 263
+ 1208 1659
+ 239 1660
+ 238 1661
+ 1650 211
= 1 1663
= 1663 1
+ 1660 252
+ 243 1217
+ 242 1667
+ 241 1668
+ 1669 263
= 1670 1
+ 239 1659
+ 238 1672
+ 1208 1673
+ 262 1668
+ 261 1675
+ 241 1676
= 1677 1
+ 1208 1672
+ 238 1679
+ 241 1675
+ 261 1681
= 1682 277
+ 241 279
+ 262 1232
= 1684 1685
+ 255 8
+ 5 321
= 1687 1688
all 1689
spec 34 1208 142
spec 1690 239 1691
spec 1686 1659 1692
refl 1680
law 1694
subst 1683 1679 1661 1693 1695
+ 241 277
+ 261 1232
= 1697 1698
spec 1690 238 1691
spec 1699 1672 1700
subst 1678 1680 1662 1696 1701
+ 1659 252
+ 1208 1703
+ 1668 263
+ 241 1705
= 1706 1232
= 1705 1
+ 239 263
+ 238 1709
+ 816 1710
+ 262 1667
+ 261 1712
+ 242 1713
= 1714 1
+ 816 1709
+ 238 1716
+ 242 1712
+ 261 1718
= 1719 277
+ 242 279
+ 262 1425
= 1721 1722
+ 256 8
+ 5 361
= 1724 1725
all 1726
spec 34 816 142
spec 1727 239 1728
spec 1723 263 1729
refl 1717
law 1731
subst 1720 1716 1672 1730 1732
+ 242 277
+ 261 1425
= 1734 1735
spec 1727 238 1728
spec 1736 1709 1737
subst 1715 1717 1673 1733 1738
+ 263 252
+ 816 1740
+ 1667 263
+ 242 1742
= 1743 1425
= 1742 1
+ 239 262
+ 238 1746
+ 261 1747
+ 262 1217
+ 261 1749
+ 243 1750
= 1751 1
+ 261 1746
+ 238 1753
+ 243 1749
+ 261 1755
= 1756 277
+ 243 279
+ 262 1427
= 1758 1759
spec 1433 239 1434
spec 1760 262 1761
refl 1754
law 1763
subst 1757 1753 1709 1762 1764
+ 243 277
+ 261 1427
= 1766 1767
spec 1433 238 1434
spec 1768 1746 1769
subst 1752 1754 1710 1765 1770
+ 262 252
+ 261 1772
+ 1217 263
+ 243 1774
= 1775 1427
= 1774 1
+ 262 239
+ 238 1778
+ 1217 262
+ 261 1780
= 1781 277
+ 1 1217
= 1234 1783
spec 15 262 142
spec 1784 239 1785
refl 1779
law 1787
subst 1782 1778 1746 1786 1788
+ 1217 277
+ 261 1234
= 1790 1791
spec 1325 238 1326
spec 1792 239 1793
subst 1777 1779 1747 1789 1794
refl 1773
law 1796
subst 1776 1772 1747 1795 1797
+ 1667 1
+ 243 1234
= 1799 1800
spec 1467 262 1468
spec 1801 252 1802
subst 1745 1773 1748 1798 1803
subst 1745 1748 1710 1771 1804
refl 1741
law 1806
subst 1744 1740 1710 1805 1807
+ 1668 1
+ 242 1799
= 1809 1810
+ 256 5
+ 1812 1
= 1813 1724
all 1814
spec 23 816 142
spec 1815 263 1816
spec 1811 252 1817
subst 1708 1741 1711 1808 1818
subst 1708 1711 1673 1739 1819
refl 1704
law 1821
subst 1707 1703 1673 1820 1822
+ 1669 1
+ 241 1809
= 1824 1825
+ 255 5
+ 1827 1
= 1828 1687
all 1829
spec 23 1208 142
spec 1830 1659 1831
spec 1826 252 1832
subst 1671 1704 1674 1823 1833
subst 1671 1674 1662 1702 1834
+ 1660 163
+ 1669 211
= 1837 1824
refl 1836
law 1839
subst 1838 163 252 516 1840
= 1663 212
= 1650 1
* 5 523
* 17 527
= 1845 1
* 5 522
+ 1208 1847
* 17 526
+ 241 1849
= 1850 1232
= 1849 1
+ 816 739
* 17 525
+ 242 1854
= 1855 1425
* 17 508
+ 243 67
= 1857 1858
spec 1290 137 1291
spec 1859 146 1860
refl 1853
law 1862
subst 1856 739 263 1861 1863
spec 1582 465 1583
subst 1852 1853 1659 1864 1865
refl 1848
law 1867
subst 1851 1847 1659 1866 1868
spec 1286 522 1292
subst 1846 1848 1660 1869 1870
= 1650 67
refl 1645
law 1873
subst 1872 204 523 637 1874
subst 1843 1844 1660 1871 1875
refl 1647
law 1877
subst 1842 1645 1660 1876 1878
subst 1665 1836 1666 1841 1879
subst 1665 1666 1662 1835 1880
subst 1664 1647 1662 1881 1878
+ 239 1526
+ 238 1883
+ 1884 1215
+ 262 244
+ 261 1886
+ 1887 1218
= 1888 1
+ 1883 1215
+ 238 1890
+ 1886 1218
+ 261 1892
= 1893 277
= 1892 1
+ 1526 1215
+ 239 1896
+ 244 1218
+ 262 1898
= 1899 279
= 1898 1
+ 1208 263
+ 816 1902
+ 242 1232
+ 241 1425
= 1904 1905
spec 1727 1208 1728
spec 1906 263 1907
+ 261 1215
+ 816 1909
+ 243 1218
+ 242 1911
= 1912 1425
+ 243 1232
+ 241 1427
= 1914 1915
spec 1433 1208 1434
spec 1916 262 1917
refl 1910
law 1919
subst 1913 1909 1902 1918 1920
+ 244 1
= 1922 1428
spec 1815 261 1816
spec 1923 1215 1924
subst 1901 1910 1903 1921 1925
subst 1901 1903 1660 1908 1926
refl 1897
law 1928
subst 1900 1896 1660 1927 1929
+ 1886 1
+ 262 1922
= 1931 1932
+ 1217 5
+ 1934 1
+ 1217 8
= 1935 1936
all 1937
spec 23 239 142
spec 1938 1526 1939
spec 1933 1215 1940
subst 1895 1897 1661 1930 1941
refl 1891
law 1943
subst 1894 1890 1661 1942 1944
+ 1887 1
+ 261 1931
= 1946 1947
spec 732 1883 733
spec 1948 1215 1949
subst 1889 1891 1662 1945 1950
+ 1884 154
+ 1887 1211
= 1953 1946
refl 1952
law 1955
subst 1954 154 1215 1298 1956
= 1657 1302
= 1656 1
* 13 463
+ 5 17
* 1961 465
= 1962 1
+ 252 1526
spec 727 1526 734
+ 736 1579
+ 739 536
= 1967 1
+ 252 1579
+ 263 536
= 1970 725
refl 1969
law 1972
subst 1971 1579 1526 1584 1973
+ 1 536
= 1967 1975
refl 1966
law 1977
subst 1976 736 252 757 1978
subst 1968 1969 1964 1974 1979
* 1961 1
+ 56 67
= 1981 1982
spec 76 5 765
spec 1983 463 1984
subst 1963 1966 1964 1980 1985
subst 1963 1964 1884 1965 1986
* 13 148
* 1961 169
= 1989 1981
refl 1988
law 1991
subst 1990 148 463 512 1992
= 1656 776
= 25 42
spec 15 5 142
spec 1995 1 1996
refl 1642
law 1998
subst 1994 8 13 1997 1999
subst 1959 1988 1960 1993 2000
subst 1959 1960 1884 1987 2001
refl 1643
law 2003
subst 1958 1642 1884 2002 2004
subst 1658 1952 1885 1957 2005
subst 1658 1885 1662 1951 2006
subst 1658 1662 1647 1882 2007
subst 1655 1643 1647 2008 142
+ 479 1660
+ 809 2010
= 1 1654
+ 479 1215
+ 809 2013
+ 2014 1526
+ 817 1218
+ 816 2016
+ 2017 244
= 2018 1
+ 2013 1526
+ 809 2020
+ 2016 244
+ 816 2022
= 2023 835
= 2022 1
+ 1215 1526
+ 479 2026
+ 1218 244
+ 817 2028
= 2029 842
= 2028 1
+ 262 1526
+ 1208 2032
+ 1217 244
+ 241 2034
= 2035 1232
= 2034 1
+ 262 261
+ 816 2038
+ 1217 243
+ 242 2040
= 2041 1425
spec 1784 261 1785
refl 2039
law 2044
subst 2042 2038 263 2043 2045
+ 1217 1425
+ 242 1234
= 2047 2048
spec 1325 816 1326
spec 2049 261 2050
subst 2037 2039 1659 2046 2051
refl 2033
law 2053
subst 2036 2032 1659 2052 2054
+ 1218 1
= 2056 1318
spec 1830 262 1831
spec 2057 1526 2058
subst 2031 2033 1660 2055 2059
refl 2027
law 2061
subst 2030 2026 1660 2060 2062
+ 2016 1
+ 817 2056
= 2064 2065
* 17 174
+ 2067 5
+ 2068 1
+ 2067 8
= 2069 2070
all 2071
spec 23 479 142
spec 2072 1215 2073
spec 2066 1526 2074
subst 2025 2027 2010 2063 2075
refl 2021
law 2077
subst 2024 2020 2010 2076 2078
+ 2017 1
+ 816 2064
= 2080 2081
spec 934 2013 935
spec 2082 1526 2083
subst 2019 2021 2011 2079 2084
+ 2014 151
+ 2017 1181
= 2087 2080
refl 2086
law 2089
subst 2088 151 1526 1589 2090
= 1654 1593
= 1653 1
* 13 575
* 1961 577
= 2095 1
+ 924 1215
spec 929 1215 936
+ 938 1283
* 17 577
+ 940 2100
= 2101 1
+ 924 1283
+ 926 2100
= 2104 927
refl 2103
law 2106
subst 2105 1283 1215 1293 2107
+ 1 2100
= 2101 2109
refl 2099
law 2111
subst 2110 938 924 956 2112
subst 2102 2103 2097 2108 2113
spec 1983 575 1984
subst 2096 2099 2097 2114 2115
subst 2096 2097 2014 2098 2116
* 13 147
* 1961 168
= 2119 1981
refl 2118
law 2121
subst 2120 147 575 632 2122
= 1653 970
refl 1640
law 2125
subst 2124 8 13 1997 2126
subst 2093 2118 2094 2123 2127
subst 2093 2094 2014 2117 2128
refl 1641
law 2130
subst 2092 1640 2014 2129 2131
subst 1655 2086 2015 2091 2132
subst 1655 2015 2011 2085 2133
subst 2012 1641 2011 2134 2131
+ 1660 924
+ 1669 926
= 2137 1
+ 479 1659
+ 809 2139
+ 1208 2140
+ 817 1668
+ 816 2142
+ 241 2143
= 2144 1
+ 1208 2139
+ 809 2146
+ 241 2142
+ 816 2148
= 2149 835
+ 241 842
+ 817 1232
= 2151 2152
spec 1690 479 1691
spec 2153 1659 2154
refl 2147
law 2156
subst 2150 2146 2010 2155 2157
+ 241 835
+ 816 1232
= 2159 2160
spec 1690 809 1691
spec 2161 2139 2162
subst 2145 2147 2011 2158 2163
+ 1659 924
+ 1208 2165
+ 1668 926
+ 241 2167
= 2168 1232
= 2167 1
+ 479 263
+ 809 2171
+ 816 2172
+ 817 1667
+ 816 2174
+ 242 2175
= 2176 1
+ 816 2171
+ 809 2178
+ 242 2174
+ 816 2180
= 2181 835
+ 242 842
+ 817 1425
= 2183 2184
spec 1727 479 1728
spec 2185 263 2186
refl 2179
law 2188
subst 2182 2178 2139 2187 2189
+ 242 835
+ 816 1425
= 2191 2192
spec 1727 809 1728
spec 2193 2171 2194
subst 2177 2179 2140 2190 2195
+ 263 924
+ 816 2197
+ 1667 926
+ 242 2199
= 2200 1425
= 2199 1
+ 479 262
+ 809 2203
+ 261 2204
+ 817 1217
+ 816 2206
+ 243 2207
= 2208 1
+ 261 2203
+ 809 2210
+ 243 2206
+ 816 2212
= 2213 835
+ 243 842
+ 817 1427
= 2215 2216
spec 1433 479 1434
spec 2217 262 2218
refl 2211
law 2220
subst 2214 2210 2171 2219 2221
+ 243 835
+ 816 1427
= 2223 2224
spec 1433 809 1434
spec 2225 2203 2226
subst 2209 2211 2172 2222 2227
+ 262 924
+ 261 2229
+ 1217 926
+ 243 2231
= 2232 1427
= 2231 1
+ 262 479
+ 809 2235
+ 1217 817
+ 816 2237
= 2238 835
spec 1784 479 1785
refl 2236
law 2241
subst 2239 2235 2203 2240 2242
+ 1217 835
+ 816 1234
= 2244 2245
spec 1325 809 1326
spec 2246 479 2247
subst 2234 2236 2204 2243 2248
refl 2230
law 2250
subst 2233 2229 2204 2249 2251
spec 1801 924 1802
subst 2202 2230 2205 2252 2253
subst 2202 2205 2172 2228 2254
refl 2198
law 2256
subst 2201 2197 2172 2255 2257
spec 1811 924 1817
subst 2170 2198 2173 2258 2259
subst 2170 2173 2140 2196 2260
refl 2166
law 2262
subst 2169 2165 2140 2261 2263
spec 1826 924 1832
subst 2138 2166 2141 2264 2265
subst 2138 2141 2011 2164 2266
+ 1660 162
+ 1669 209
= 2269 1824
refl 2268
law 2271
subst 2270 162 924 1156 2272
= 1651 210
refl 1646
law 2275
subst 2274 1645 1660 1876 2276
subst 1652 2268 2136 2273 2277
subst 1652 2136 2011 2267 2278
subst 1652 2011 1641 2135 2279
subst 1652 1641 1647 2009 2280
mp 1648 1649 2281
mp 164 203 2282
intro 2283
+ 970 1181
+ 776 1211
= 2285 2286
= 1 18
refl 8
law 2289
subst 2288 8 17 142 2290
subst 2287 17 8 2291 142
mp 1644 2284 2292
intro 2293
mp 156 2294 1601
intro 2295
= 119 1
= 18 1
= 18 25
subst 2299 1 0 142 2290
subst 2298 1605 1605 1614 2300
subst 2297 8 1605 2301 2291
add0 17
law 2303
subst 1608 17 1605 2302 2304
mp 1606 142 2305
intro 2306
dne 2307
intro 2308
mp 99 2296 2309
mp 149 142 2310
intro 2311
gen 2312
mp 110 142 2313
intro 2314
dne 2315
mp 141 142 2316
intro 2317
mp 136 1639 2318
intro 2319
dne 2320
intro 2321
intro 2322
gen 2323
gen 2324
gen 2325
gen 2326
gen 2327
gen 2328
intro 2329
imp 124 80
= 1 17
= 126 125
= 25 119
imp 2334 80
all 2335
imp 2336 80
= 120 139
imp 2338 80
all 2339
imp 2340 80
* 119 100
= 125 2342
= 17 119
imp 2343 2344
imp 2341 2345
= 566 17
imp 2347 80
all 2348
imp 2349 80
= 2342 126
= 119 5
imp 2351 2352
imp 2350 2353
all 2354
spec 131 5 142
spec 2355 17 2356
spec 2346 1 2357
= 566 5
imp 2359 80
all 2360
imp 2361 80
imp 2362 80
= 8 139
imp 2364 80
all 2365
imp 2366 80
imp 2363 2367
spec 113 17 142
spec 2368 5 2369
mp 2331 2370 142
mp 2337 2358 2371
* 119 6
= 1 2373
refl 125
law 2375
subst 2374 125 126 142 2376
mp 2333 2372 2377
refl 5
law 2379
subst 2332 5 17 2378 2380
mp 37 142 2381
intro 2382
= 566 119
imp 2384 80
all 2385
imp 2386 80
= 2342 125
= 119 17
imp 2388 2389
imp 2387 2390
= 556 17
imp 2392 80
all 2393
imp 2394 80
* 139 100
= 2396 126
= 139 5
imp 2397 2398
imp 2395 2399
all 2400
spec 131 17 142
spec 2401 5 2402
spec 2391 1 2403
mp 124 2404 142
mp 127 2405 142
mp 37 142 2406
intro 2407
mp 2331 2383 2408
intro 2409
dne 2410
intro 2411
gen 2412
gen 2413
gen 2414
mp 135 2330 2415
intro 2416
* 1 6
= 2418 0
= 139 1
= 139 566
+ 139 0
= 1 2422
add0 119
law 2424
refl 1607
law 2426
subst 2423 1607 119 2425 2427
subst 2421 0 1 1621 2428
subst 2420 120 17 142 2429
intro 2430
+ 61 1
= 2432 0
* 5 17
+ 2434 1
= 2435 0
imp 2436 98
spec 117 61 142
spec 2437 1 2438
+ 2434 5
= 2440 1
* 5 89
= 1 2442
mulS 1 5
law 2444
refl 2418
law 2446
subst 2443 2418 2432 2445 2447
subst 2441 2418 0 142 2448
mp 2433 2439 2449
mp 98 2431 2450
intro 2451
+ 2373 2418
+ 2373 0
= 2453 2454
+ 1 2442
+ 1 0
= 2456 2457
= 2442 0
imp 2458 2459
s 119
* 17 2461
+ 1 2462
= 2463 13
= 2462 5
imp 2464 2465
all 2466
spec 46 2418 142
spec 2467 0 2468
spec 2460 2373 2469
* 139 89
+ 2471 2442
= 2472 1
* 120 6
+ 139 5
* 2475 89
= 2476 1
* 17 6
* 119 89
= 2479 1
+ 2471 0
= 1 2481
add0 2373
law 2483
refl 2454
law 2485
subst 2482 2454 2373 2484 2486
= 1 2471
refl 2373
law 2489
subst 2488 2373 2478 142 2490
subst 2480 2373 2454 2487 2491
* 1 89
= 2476 2493
refl 2474
law 2495
subst 2494 120 17 142 2496
subst 2477 2478 2454 2492 2497
+ 1208 119
+ 61 2499
+ 1 2500
= 1 2476
+ 51 5
* 778 2503
+ 5 139
+ 51 17
* 2505 2506
= 2507 1
+ 1 61
+ 2509 2499
+ 5 2434
+ 2511 1
+ 5 2435
= 2512 2513
spec 23 1 142
spec 22 61 2515
spec 2514 2499 2516
* 1 2503
* 119 2503
+ 2518 2519
* 5 2506
* 139 2506
+ 2521 2522
= 2523 1
+ 2509 2519
+ 2511 2522
= 2526 2512
= 2522 1
+ 119 1208
+ 1 139
= 566 2530
spec 15 119 142
spec 2531 1208 2532
* 119 51
+ 2534 1198
* 139 51
+ 2536 1197
= 2537 1
+ 119 1198
+ 139 1197
= 2540 566
refl 2539
law 2542
subst 2541 1198 1208 1373 2543
= 2537 1377
spec 53 119 142
refl 2535
law 2547
subst 2545 2534 119 2546 2548
subst 2538 2539 2529 2544 2549
+ 51 1
* 139 2551
+ 2536 468
= 2552 2553
* 137 8
+ 471 469
= 2555 2556
all 2557
spec 71 119 142
spec 2558 51 2559
spec 2554 5 2560
subst 2528 2535 2529 2550 2561
subst 2528 2529 2499 2533 2562
refl 2525
law 2564
subst 2527 2519 2499 2563 2565
+ 1 2522
= 2523 2567
= 2521 1
+ 52 61
* 5 51
+ 2571 2434
+ 1 2434
= 2572 2573
spec 53 1 142
refl 2570
law 2576
subst 2574 52 1 2575 2577
* 5 2551
+ 2571 56
= 2579 2580
spec 70 51 755
spec 2581 5 2582
subst 2569 2570 2509 2578 2583
refl 2520
law 2585
subst 2568 2518 2509 2584 2586
subst 2524 2525 2510 2566 2587
* 2505 1
+ 56 468
= 2589 2590
spec 76 119 765
spec 2591 2503 2592
subst 2508 2520 2510 2588 2593
subst 2508 2510 2501 2517 2594
* 778 6
* 2505 89
= 2597 2589
= 89 1
+ 5 51
spec 1995 51 1996
+ 17 51
= 1 2602
= 2602 1
s 1605
s 1604
= 2606 100
refl 2605
law 2608
subst 2607 1605 5 1612 2609
addS 5 0
law 2611
subst 2604 2605 6 2610 2612
refl 2600
law 2614
subst 2603 2600 6 2613 2615
subst 2599 2600 2503 2601 2616
refl 2596
law 2618
subst 2598 6 2503 2617 2619
spec 2531 1 2532
subst 2494 120 778 2621 2496
subst 2477 2596 2504 2620 2622
subst 2477 2504 2501 2595 2623
subst 2502 2474 2501 2624 2496
+ 2499 2509
+ 241 139
+ 2627 2511
= 2628 1
+ 61 119
+ 1 2630
+ 1208 2631
+ 2434 139
+ 5 2633
+ 241 2634
= 2635 1
+ 1208 2630
+ 1 2637
+ 241 2633
+ 5 2639
= 2640 8
+ 241 2435
+ 2434 1232
= 2642 2643
spec 1690 61 1691
spec 2644 119 2645
refl 2638
law 2647
subst 2641 2637 2500 2646 2648
+ 241 8
+ 5 1232
= 2650 2651
spec 1690 1 1691
spec 2652 2630 2653
subst 2636 2638 2501 2649 2654
+ 119 2509
+ 1208 2656
+ 139 2511
+ 241 2658
= 2659 1232
= 2658 1
+ 119 61
+ 1 2662
+ 139 2434
+ 5 2664
= 2665 8
spec 2531 61 2532
refl 2663
law 2668
subst 2666 2662 2630 2667 2669
+ 139 8
+ 5 566
= 2671 2672
+ 5 556
= 617 2674
all 2675
spec 34 119 142
spec 2676 1 2677
spec 2673 61 2678
subst 2661 2663 2631 2670 2679
refl 2657
law 2681
subst 2660 2656 2631 2680 2682
+ 2627 1
+ 241 566
= 2684 2685
spec 1830 119 1831
spec 2686 2509 2687
subst 2629 2657 2632 2683 2688
subst 2629 2632 2501 2655 2689
+ 2499 2418
+ 2627 2442
= 2692 2684
= 2442 1
= 2442 56
subst 2695 6 2503 2617 2447
subst 2694 2518 2509 2584 2696
refl 2691
law 2698
subst 2693 2418 2509 2697 2699
= 2472 2456
= 2471 1
= 2471 468
subst 2703 6 2503 2617 2490
subst 2702 2519 2499 2563 2704
refl 2453
law 2706
subst 2701 2373 2499 2705 2707
subst 2473 2691 2626 2700 2708
subst 2473 2626 2501 2690 2709
subst 2473 2501 2474 2625 2710
subst 2473 2474 2454 2498 2711
mp 2455 2470 2712
mp 2419 2452 2713
mp 2389 142 2714
intro 2715
gen 2716
mp 123 142 2717
intro 2718
dne 2719
intro 2720
intro 2721
gen 2722
gen 2723
gen 2724
mp 132 2417 2725
intro 2726
+ 5 100
= 2728 0
= 100 0
imp 2729 2730
imp 116 2731
all 2732
= 2457 0
= 0 0
imp 2734 2735
ind 116
refl 0
law 2738
intro 2739
mp 2736 2737 2740
= 9 0
nz 8
law 2743
s 18
= 2745 1
+ 17 6
= 1 2747
addS 5 1
law 2749
refl 2728
law 2751
subst 2748 2728 9 2750 2752
subst 2746 2728 0 142 2753
mp 2742 2744 2754
intro 2755
dne 2756
intro 2757
intro 2758
gen 2759
mp 2733 2741 2760
gen 2761
mp 118 2727 2762
intro 2763
= 90 5
imp 2765 80
all 2766
imp 2767 80
imp 2768 80
= 8 89
imp 2770 80
all 2771
imp 2772 80
imp 2769 2773
all 2774
imp 113 2775
all 2776
imp 83 80
imp 115 80
all 2779
imp 2780 80
imp 2778 2781
all 2782
ind 113
spec 83 1 142
mp 83 142 2785
intro 2786
dne 2787
intro 2788
gen 2789
mp 2783 2784 2790
= 25 2461
imp 2792 80
all 2793
imp 2794 80
s 139
= 8 2796
imp 2797 80
all 2798
imp 2799 80
subst 2332 5 100 142 2380
= 8 119
imp 2802 80
all 2803
imp 2804 80
spec 96 1 142
spec 95 17 2806
= 120 5
imp 2808 80
all 2809
imp 2810 80
imp 2811 80
spec 2368 1 142
+ 2461 1
= 2814 17
imp 2815 80
all 2816
imp 2817 80
+ 2796 1
= 2819 5
imp 2820 80
all 2821
imp 2822 80
= 2819 6
imp 2824 80
all 2825
imp 2826 80
imp 2362 2827
spec 96 17 142
spec 2828 1 2829
mp 2811 2830 142
subst 2823 100 5 2801 2831
mp 2818 142 2832
intro 2833
mp 2812 2813 2834
mp 2805 2807 2835
subst 2800 100 5 2801 2836
mp 2795 142 2837
intro 2838
gen 2839
mp 103 166 2840
intro 2841
dne 2842
mp 2773 142 2843
intro 2844
= 8 2461
imp 2846 80
all 2847
imp 2848 80
spec 83 6 142
subst 2849 0 1 1621 2850
mp 2773 142 2851
intro 2852
mp 99 2845 2853
intro 2854
dne 2855
intro 2856
gen 2857
intro 2858
gen 2859
mp 2777 2791 2860
mp 114 2764 2861
intro 2862
imp 2730 80
= 6 100
imp 2865 80
all 2866
imp 2867 80
imp 2864 2868
imp 105 2869
all 2870
imp 2735 80
= 0 100
imp 2873 80
all 2874
imp 2875 80
imp 2872 2876
ind 105
mp 2735 142 2739
intro 2879
dne 2880
intro 2881
mp 2877 2878 2882
= 100 100
spec 2866 1 142
refl 100
law 2886
mp 2884 2885 2887
intro 2888
intro 2889
intro 2890
gen 2891
mp 2871 2883 2892
mp 106 2863 2893
intro 2894
= 2814 89
imp 2896 80
all 2897
imp 2898 80
spec 2897 1 142
+ 2461 5
= 2901 100
subst 2332 5 25 1177 2380
= 2901 1
+ 51 42
s 25
s 230
= 1 2907
= 2907 1
+ 42 51
+ 721 51
= 2911 1
+ 1 2506
+ 5 2551
+ 51 8
= 2914 2915
spec 34 1 142
spec 33 51 2917
spec 2916 17 2918
+ 1 2602
+ 119 51
+ 5 2921
= 2922 8
spec 779 51 780
refl 2920
law 2925
subst 2923 2602 2506 2924 2926
+ 721 1
+ 5 120
= 2928 2929
spec 22 17 2515
spec 2930 51 2931
subst 2912 2920 2913 2927 2932
subst 2912 2913 2905 2919 2933
s 42
= 1 2911
+ 42 0
s 2937
+ 721 0
s 2939
= 2940 100
add0 42
law 2942
refl 2938
law 2944
subst 2941 2937 42 2943 2945
addS 42 0
law 2947
subst 2912 2938 2935 2946 2948
refl 2910
law 2950
subst 2936 2910 2935 2949 2951
= 2907 100
refl 2906
law 2954
subst 2953 25 42 781 2955
subst 2909 2935 2910 2952 2956
subst 2909 2910 2905 2934 2957
subst 2908 2906 2905 2958 2955
+ 2506 1
+ 51 119
+ 2961 5
= 2962 1
+ 51 25
+ 51 230
= 2965 2551
refl 2964
law 2967
subst 2966 25 42 781 2968
+ 2961 1
+ 51 120
= 2970 2971
+ 2503 1
= 2973 2915
all 2974
spec 23 51 142
spec 2975 17 2976
spec 2972 1 2977
subst 2963 2964 2905 2969 2978
= 2901 13
= 2461 1
= 1 2921
= 2921 1
s 1607
= 2984 100
refl 2606
law 2986
subst 2985 1604 17 2304 2987
addS 17 0
law 2989
subst 2983 2606 89 2988 2990
refl 2602
law 2992
subst 2982 2602 89 2991 2993
subst 2981 2602 2506 2924 2994
refl 90
law 2996
subst 2980 89 2506 2995 2997
subst 2904 2960 2905 2979 2998
subst 2904 2905 2906 2959 2999
subst 2902 25 5 2903 3000
mp 91 2900 3001
intro 3002
mp 2899 142 3003
intro 3004
gen 3005
mp 87 142 3006
intro 3007
dne 3008
intro 3009
gen 3010
gen 3011
mp 97 2895 3012
intro 3013
spec 81 1 142
spec 3 1 142
mp 3 3015 3016
intro 3017
gen 3018
mp 84 3014 3019
intro 3020
+ 119 17
* 3022 5
= 3023 1
* 1 18
* 5 3022
= 3026 1
* 1 17
+ 3028 61
+ 1208 2434
= 3030 1
+ 67 61
+ 1198 2434
+ 1198 1
= 3033 3034
spec 63 1 142
spec 62 5 3036
refl 3032
law 3038
subst 3035 61 56 3037 3039
= 3030 2573
spec 62 17 3036
refl 3029
law 3043
subst 3041 3028 67 3042 3044
subst 3031 3032 74 3040 3045
* 5 120
+ 1208 56
= 3047 3048
spec 70 17 755
spec 3049 5 3050
subst 3027 3029 74 3046 3051
* 3022 1
* 1 3022
= 3053 3054
spec 63 18 142
spec 3055 1 3056
subst 3024 3025 74 3052 3057
gen 3058
gen 3059
gen 3060
mp 78 3021 3061
intro 3062
* 17 2728
+ 66 125
= 3064 3065
imp 69 3066
all 3067
* 5 2457
* 5 0
+ 56 3070
= 3069 3071
ind 69
* 17 1605
= 3074 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3078 3079
* 17 0
= 1 3081
mul0 5
law 3083
refl 3070
law 3085
subst 3082 3070 0 3084 3086
refl 3077
law 3088
subst 3080 0 3070 3087 3089
= 1 3078
add0 56
law 3092
subst 3091 3077 56 3093 3089
subst 3076 3077 3071 3090 3094
= 3074 67
add0 1
law 3097
refl 3069
law 3099
subst 3096 2457 1 3098 3100
subst 3075 56 3071 3095 3101
mp 3072 3073 3102
* 119 2747
= 3104 1
* 17 9
* 119 2745
= 3107 1
+ 65 17
* 119 18
+ 3110 119
= 3111 1
+ 68 17
+ 1186 1198
+ 3114 119
= 3115 1
+ 67 17
+ 66 3117
+ 1198 119
+ 1186 3119
+ 1186 1
= 3120 3121
mulS 17 1
law 3123
subst 2374 125 3117 3124 2376
refl 3118
law 3126
subst 3122 3117 125 3125 3127
+ 3114 1
+ 1186 3034
= 3129 3130
+ 1191 5
+ 3132 1
+ 1191 8
= 3133 3134
all 3135
spec 23 66 142
spec 3136 67 3137
spec 3131 17 3138
subst 3116 3118 3065 3128 3139
= 3111 778
refl 3109
law 3142
subst 3141 65 68 142 3143
subst 3112 3113 3065 3140 3144
mulS 17 8
law 3146
subst 3108 3109 3065 3145 3147
= 3104 542
refl 3064
law 3150
subst 3149 2728 9 2750 3151
subst 3105 3106 3065 3148 3152
intro 3153
gen 3154
mp 3068 3103 3155
gen 3156
gen 3157
mp 72 3063 3158
intro 3159
* 100 5
= 126 3161
imp 62 3162
all 3163
* 1 0
= 3165 48
ind 62
= 3070 1
* 0 5
= 1 3169
spec 49 1 142
refl 48
law 3172
subst 3170 48 0 3171 3173
mul0 1
law 3175
subst 3168 0 48 3174 3176
mp 3166 3167 3177
= 2478 1
+ 56 5
+ 66 17
= 3181 1
+ 61 5
* 6 17
= 1 3184
spec 59 1 142
spec 58 5 3186
refl 3161
law 3188
subst 3185 3161 3183 3187 3189
= 3181 42
refl 3180
law 3192
subst 3191 56 61 142 3193
subst 3182 3183 3161 3190 3194
mulS 5 1
law 3196
subst 3179 3180 3161 3195 3197
intro 3198
gen 3199
mp 3164 3178 3200
gen 3201
mp 64 3160 3202
intro 3203
* 6 100
+ 126 100
= 3205 3206
imp 58 3207
all 3208
* 100 0
+ 3165 0
= 3210 3211
ind 58
* 6 0
= 3214 1
= 0 1
+ 3070 0
= 1 3217
add0 3165
law 3219
refl 3211
law 3221
subst 3218 3211 3165 3220 3222
= 1 3070
refl 3165
law 3225
subst 3224 3165 0 3176 3226
subst 3216 3165 3211 3223 3227
mul0 100
law 3229
subst 3215 0 3211 3228 3230
mp 3212 3213 3231
* 89 6
= 3233 1
+ 55 6
* 89 5
+ 3236 89
= 3237 1
+ 57 6
+ 66 5
+ 3240 89
= 3241 1
+ 57 5
s 3243
+ 3240 17
s 3245
= 3246 1
+ 3180 1
s 3248
+ 3181 5
s 3250
= 3251 1
+ 3180 100
+ 3181 6
+ 1 6
= 3254 3255
= 1 2478
refl 126
law 3258
subst 3257 126 3180 3197 3259
refl 3253
law 3261
subst 3256 3180 126 3260 3262
= 1 3254
addS 3180 1
law 3265
subst 3264 3253 3249 3266 3262
subst 3252 3253 3206 3263 3267
= 3246 100
+ 3240 1
+ 3079 5
= 3270 3271
+ 1186 5
+ 3273 1
+ 3121 5
= 3274 3275
all 3276
spec 29 56 142
spec 3277 1 3278
spec 3272 5 3279
refl 3244
law 3281
subst 3269 3243 3248 3280 3282
subst 3247 3249 3206 3268 3283
addS 57 5
law 3285
subst 3242 3244 3206 3284 3286
+ 1 89
= 3237 3288
refl 3235
law 3290
subst 3289 55 57 142 3291
subst 3238 3239 3206 3287 3292
mulS 6 1
law 3294
subst 3234 3235 3206 3293 3295
intro 3296
gen 3297
mp 3209 3232 3298
gen 3299
mp 60 3204 3300
intro 3301
= 2571 1
+ 3165 1
+ 3070 5
= 3305 1
= 3305 13
refl 3304
law 3308
subst 3307 3165 0 3176 3309
subst 3306 2 1 3016 3310
mulS 1 0
law 3312
subst 3303 3304 1 3311 3313
gen 3314
mp 54 3302 3315
intro 3316
* 0 100
= 3318 0
imp 49 3319
all 3320
* 0 0
= 3322 0
ind 49
mul0 0
law 3325
mp 3323 3324 3326
* 0 6
= 3328 1
+ 48 0
+ 3169 0
= 3331 1
add0 48
law 3333
subst 3332 48 0 142 3334
mulS 0 1
law 3336
subst 3329 3330 0 3335 3337
intro 3338
gen 3339
mp 3321 3327 3340
mp 50 3317 3341
intro 3342
= 120 25
imp 3344 2389
= 566 8
imp 3346 2398
all 3347
spec 40 17 142
spec 3348 5 3349
spec 3345 1 3350
= 721 1
spec 15 1 142
spec 14 5 3353
subst 3352 13 8 3354 142
subst 1609 42 8 3355 781
mp 36 3351 3356
intro 3357
gen 3358
gen 3359
gen 3360
mp 47 3343 3361
intro 3362
+ 17 100
= 3364 2728
imp 3365 37
imp 38 3366
all 3367
= 1605 2457
= 5 1
imp 3369 3370
ind 38
= 17 1
= 1604 1
subst 3374 2457 1 3098 142
subst 3373 1605 1 3375 1615
intro 3376
mp 3371 3372 3377
= 2906 9
inj 25 8
law 3380
+ 119 6
= 3382 1
subst 3383 2728 9 2750 142
= 1 3382
addS 17 1
law 3386
refl 3364
law 3388
subst 3385 3364 2906 3387 3389
subst 2909 3364 9 3384 3390
mp 3379 3381 3391
mp 36 142 3392
intro 3393
intro 3394
gen 3395
mp 3368 3378 3396
gen 3397
gen 3398
mp 41 3363 3399
intro 3400
+ 119 18
= 3402 1
+ 3022 5
= 3404 1
+ 1961 1
+ 17 119
+ 3407 1
+ 17 120
= 3408 3409
+ 230 1
+ 119 8
= 3411 3412
all 3413
spec 23 5 142
spec 3414 17 3415
spec 3410 1 3416
= 3404 13
spec 779 5 780
refl 19
law 3420
subst 3418 18 1961 3419 3421
subst 3405 3406 31 3417 3422
= 1 3404
+ 3022 1
+ 119 25
= 3425 3426
+ 2475 1
= 3428 2671
all 3429
spec 23 17 142
spec 3430 5 3431
spec 3427 1 3432
subst 3424 19 20 3433 3421
subst 3403 19 31 3423 3434
gen 3435
gen 3436
gen 3437
mp 35 3401 3438
intro 3439
+ 17 13
+ 230 17
= 1 3442
spec 3430 1 3431
spec 3413 5 3444
refl 26
law 3446
subst 3443 26 3441 3445 3447
= 3402 120
refl 20
law 3450
subst 3449 8 13 1997 3451
subst 3403 3441 26 3448 3452
subst 3405 20 26 3453 3433
gen 3454
gen 3455
gen 3456
mp 30 3440 3457
intro 3458
+ 18 100
+ 17 2728
= 3460 3461
imp 21 3462
all 3463
+ 8 0
+ 5 2457
= 3465 3466
ind 21
+ 18 0
= 3469 1
= 1 1605
refl 2457
law 3472
subst 3471 2457 1 3098 3473
subst 2299 1 2457 3474 2290
add0 8
law 3476
subst 3470 8 3466 3475 3477
mp 3467 3468 3478
+ 3022 6
= 3480 1
s 19
s 3404
= 3483 1
s 20
s 3402
= 3486 1
+ 17 9
+ 119 2745
= 3489 120
refl 3488
law 3491
subst 3490 9 2728 2753 3492
= 1 3489
addS 17 8
law 3495
subst 3494 3488 3485 3496 3492
subst 3487 3488 3461 3493 3497
= 3483 100
refl 3482
law 3500
subst 3499 19 20 142 3501
subst 3484 3485 3461 3498 3502
addS 18 1
law 3504
subst 3481 3482 3461 3503 3505
intro 3506
gen 3507
mp 3464 3479 3508
gen 3509
gen 3510
mp 24 3459 3511
intro 3512
+ 100 5
= 2728 3514
imp 14 3515
all 3516
= 2457 2
ind 14
= 1605 1
+ 0 5
= 1 3521
refl 2
law 3523
subst 3522 2 1 3016 3524
subst 3520 1 2 3525 3098
mp 3518 3519 3526
= 2747 1
s 13
+ 6 17
= 1 3530
spec 11 1 142
spec 10 5 3532
refl 3514
law 3534
subst 3531 3514 3529 3533 3535
= 2745 100
refl 9
law 3538
subst 3537 8 13 142 3539
subst 2746 3529 3514 3536 3540
subst 3528 9 3514 3541 2750
intro 3542
gen 3543
mp 3517 3527 3544
gen 3545
mp 16 3513 3546
intro 3547
+ 6 100
s 2728
= 3549 3550
imp 10 3551
all 3552
+ 100 0
s 2457
= 3554 3555
ind 10
+ 6 0
= 3558 1
subst 2865 1 2457 3474 2887
add0 100
law 3561
subst 3559 100 3555 3560 3562
mp 3556 3557 3563
+ 89 6
= 3565 1
s 7
+ 89 5
s 3568
= 3569 1
s 9
s 2745
= 3572 100
refl 3571
law 3574
subst 3573 9 2728 2753 3575
= 3569 100
refl 3567
law 3578
subst 3577 7 9 142 3579
subst 3570 3571 3550 3576 3580
addS 6 1
law 3582
subst 3566 3567 3550 3581 3583
intro 3584
gen 3585
mp 3553 3564 3586
gen 3587
mp 12 3548 3588
intro 3589
+ 0 100
= 3591 100
imp 3 3592
all 3593
+ 0 0
= 3595 0
ind 3
add0 0
law 3598
mp 3596 3597 3599
+ 0 6
= 3601 1
s 2
s 3521
= 3604 100
refl 3603
law 3606
subst 3605 2 1 142 3607
addS 0 1
law 3609
subst 3602 3603 100 3608 3610
intro 3611
gen 3612
mp 3594 3600 3613
mp 4 3590 3614"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n4 + 0) = (n5 + 0)) → False) → (((((n0 * n4) + (n1 * n5)) + ((n3 * n4) + (n2 * n5))) = (((n1 * n4) + (n0 * n5)) + ((n2 * n4) + (n3 * n5)))) → ((n0 + n3) = (n1 + n2)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n4 + 0) = (n5 + 0)) → False) → (((((n0 * n4) + (n1 * n5)) + ((n3 * n4) + (n2 * n5))) = (((n1 * n4) + (n0 * n5)) + ((n2 * n4) + (n3 * n5)))) → ((n0 + n3) = (n1 + n2)))))))))) :=
  exportedNegative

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
