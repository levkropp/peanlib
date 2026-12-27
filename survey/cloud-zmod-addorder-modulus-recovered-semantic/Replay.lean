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
z
= 0 1
bot
imp 2 3
v n2
v n0
* 5 6
v n4
= 7 8
imp 9 3
all 10
imp 11 3
= 7 0
imp 13 3
all 14
imp 15 3
v n1
* 17 6
v n5
= 18 19
imp 20 3
all 21
imp 22 3
= 18 8
imp 24 3
all 25
imp 26 3
= 18 0
imp 28 3
all 29
imp 30 3
imp 27 31
imp 23 32
all 33
imp 34 3
imp 16 35
imp 36 3
imp 37 3
imp 12 38
imp 39 3
= 17 1
= 6 1
imp 41 42
s 1
+ 44 6
= 45 5
imp 46 3
all 47
imp 48 3
s 17
+ 50 6
= 51 0
imp 52 3
all 53
imp 54 3
* 5 17
+ 56 6
= 57 8
imp 58 3
imp 55 59
imp 60 3
imp 61 3
all 62
imp 63 3
imp 49 64
imp 65 3
imp 43 66
imp 67 3
* 19 6
* 17 8
= 69 70
imp 71 3
all 72
imp 73 3
= 7 17
imp 75 3
all 76
imp 77 3
imp 74 78
imp 78 74
imp 80 3
imp 79 81
imp 82 3
all 83
imp 68 84
imp 40 85
imp 4 86
all 87
all 88
all 89
all 90"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
= 17 0
imp 233 86
* 114 17
* 235 1
= 236 150
imp 237 86
all 238
imp 239 86
= 67 5
imp 241 86
all 242
imp 243 86
imp 240 244
imp 234 245
all 246
all 247
all 248
+ 51 1
= 250 5
imp 251 86
all 252
imp 253 86
imp 254 199
all 255
= 7 17
imp 257 86
all 258
imp 259 86
imp 202 260
all 261
all 262
s 129
+ 264 1
v n5
s 266
= 265 267
imp 268 86
all 269
imp 270 86
* 264 5
+ 272 114
= 273 266
* 264 1
+ 275 17
= 276 266
imp 277 206
imp 274 278
imp 271 279
all 280
all 281
all 282
all 283
all 284
all 285
s 114
+ 287 1
= 288 266
imp 289 86
all 290
imp 291 86
* 129 114
+ 293 17
= 294 266
imp 295 86
imp 292 296
imp 297 86
= 7 266
imp 299 86
all 300
imp 301 86
* 129 5
+ 303 1
= 304 266
imp 305 86
imp 302 306
imp 307 86
= 114 5
= 17 1
imp 310 86
imp 309 311
imp 312 86
imp 308 313
imp 298 314
all 315
all 316
all 317
all 318
all 319
all 320
= 5 0
imp 233 322
= 250 114
imp 324 86
all 325
imp 326 86
= 7 129
imp 328 86
all 329
imp 330 86
+ 235 1
= 332 129
imp 333 86
imp 331 334
imp 335 86
imp 336 86
all 337
imp 338 86
imp 327 339
imp 340 86
imp 323 341
imp 342 86
imp 233 193
+ 150 1
= 345 129
imp 346 86
imp 331 347
imp 348 86
imp 349 86
all 350
imp 351 86
imp 327 352
imp 353 86
imp 344 354
imp 355 86
imp 356 106
imp 343 357
all 358
all 359
all 360
all 361
= 7 114
imp 363 86
all 364
imp 365 86
+ 66 1
= 367 114
imp 368 86
imp 366 369
imp 370 86
imp 371 343
all 372
all 373
all 374
all 375
* 114 1
= 377 17
imp 378 86
all 379
imp 380 86
= 345 17
imp 382 86
imp 331 383
imp 384 86
imp 385 86
all 386
imp 387 86
imp 327 388
imp 389 86
imp 344 390
imp 391 86
imp 392 241
imp 381 393
all 394
all 395
all 396
imp 218 86
all 398
imp 399 86
imp 400 193
all 401
= 56 17
imp 403 86
all 404
imp 405 86
imp 406 406
imp 94 407
all 408
imp 409 86
imp 89 410
imp 411 86
imp 412 86
imp 94 413
imp 414 86
all 415
= 250 6
imp 417 86
all 418
imp 419 86
all 420
= 7 287
imp 422 86
all 423
imp 424 86
* 287 1
+ 426 5
= 427 17
imp 428 86
all 429
imp 430 86
imp 431 86
imp 425 432
imp 433 86
imp 434 86
all 435
imp 436 86
all 437
all 438
imp 371 86
all 440
imp 441 86
imp 442 86
all 443
imp 444 86
imp 254 445
all 446
all 447
= 1 114
imp 233 449
+ 377 5
= 451 129
imp 452 86
all 453
imp 454 86
imp 455 86
imp 366 456
imp 457 86
imp 327 458
imp 459 86
imp 450 460
imp 461 86
imp 371 462
all 463
all 464
all 465
all 466
= 1 17
imp 322 468
= 250 17
imp 470 86
all 471
imp 472 86
+ 67 5
= 474 114
imp 475 86
all 476
imp 477 86
imp 478 86
imp 260 479
imp 480 86
imp 473 481
imp 482 86
imp 469 483
imp 484 86
imp 485 86
all 486
imp 487 86
all 488
all 489
imp 175 110
all 491
all 492
= 56 114
imp 494 86
all 495
imp 496 86
= 56 129
imp 498 86
all 499
imp 500 86
imp 497 406
imp 501 502
all 503
imp 504 86
imp 406 505
imp 506 86
imp 507 86
imp 497 508
imp 509 86
imp 501 406
imp 497 511
all 512
imp 513 86
imp 497 514
imp 515 86
imp 516 86
imp 406 517
imp 518 86
imp 510 519
all 520
all 521
all 522
= 377 18
imp 524 86
all 525
imp 526 86
= 377 5
imp 528 86
all 529
imp 530 86
imp 527 531
imp 381 532
all 533
all 534
all 535
imp 527 381
imp 531 537
all 538
all 539
all 540
+ 17 150
+ 0 377
= 542 543
imp 544 86
all 545
imp 546 86
imp 547 86
all 548
imp 549 86
imp 550 244
all 551
all 552
* 266 5
+ 129 554
* 266 1
+ 114 556
= 555 557
imp 558 86
all 559
imp 560 86
imp 561 86
all 562
imp 563 86
+ 114 554
+ 17 556
= 565 566
imp 567 86
all 568
imp 569 86
imp 570 86
all 571
imp 572 86
= 555 566
imp 574 86
all 575
imp 576 86
imp 577 86
all 578
imp 579 86
imp 573 580
imp 564 581
all 582
all 583
all 584
all 585
+ 114 303
* 129 1
+ 17 588
= 587 589
imp 590 86
all 591
imp 592 86
imp 593 86
all 594
imp 595 86
+ 17 303
+ 114 588
= 597 598
imp 599 86
all 600
imp 601 86
imp 602 86
all 603
imp 604 86
imp 596 605
all 606
all 607
all 608
= 588 114
imp 610 86
all 611
imp 612 86
imp 596 573
imp 613 614
all 615
all 616
all 617
all 618
imp 244 550
all 620
all 621
= 56 266
imp 623 86
all 624
imp 625 86
imp 626 406
imp 501 627
all 628
imp 629 86
imp 501 630
imp 631 86
imp 632 86
imp 497 633
imp 634 86
imp 497 627
all 636
imp 637 86
imp 501 638
imp 639 86
imp 640 86
imp 406 641
imp 642 86
imp 635 643
imp 564 644
all 645
all 646
all 647
all 648
imp 322 193
imp 473 442
imp 651 86
imp 650 652
imp 653 86
imp 654 86
all 655
imp 656 86
all 657
all 658
imp 462 371
imp 343 660
imp 327 661
all 662
all 663
all 664
all 665
imp 462 368
imp 343 667
all 668
all 669
all 670
all 671
+ 129 377
= 542 673
imp 674 86
all 675
imp 676 86
imp 677 86
all 678
imp 679 86
imp 485 680
all 681
all 682
all 683
= 114 0
= 5 17
imp 685 686
= 250 129
imp 688 86
all 689
imp 690 86
= 171 129
imp 692 86
all 693
imp 694 86
+ 588 17
= 696 114
imp 697 86
all 698
imp 699 86
imp 700 86
imp 695 701
imp 702 86
imp 691 703
imp 704 86
imp 687 705
imp 706 86
imp 626 511
all 708
imp 709 86
imp 497 710
imp 711 86
imp 712 86
imp 501 713
imp 714 86
imp 643 715
imp 707 716
all 717
all 718
all 719
all 720
= 25 114
imp 722 86
all 723
imp 724 86
imp 510 86
all 726
imp 727 86
imp 725 728
all 729
all 730
all 731
all 728
all 733
imp 244 531
imp 381 735
all 736
all 737
all 738
imp 244 240
all 740
all 741
all 742
= 377 266
imp 744 86
all 745
imp 746 86
= 377 129
imp 748 86
all 749
imp 750 86
v n6
= 56 752
imp 753 86
all 754
imp 755 86
imp 626 501
imp 756 757
all 758
imp 759 86
imp 751 760
imp 761 86
imp 762 86
imp 747 763
imp 764 86
* 17 266
= 56 766
imp 767 86
all 768
imp 769 86
* 17 129
= 56 771
imp 772 86
all 773
imp 774 86
* 17 114
= 56 776
imp 777 86
all 778
imp 779 86
imp 775 780
imp 770 781
imp 765 782
all 783
all 784
all 785
all 786
all 787
= 332 266
imp 789 86
imp 331 790
imp 791 86
imp 792 86
all 793
imp 794 86
imp 327 795
imp 796 86
imp 323 797
imp 798 86
* 5 129
= 556 800
imp 801 86
all 802
imp 803 86
imp 804 244
imp 244 804
imp 806 86
imp 805 807
imp 808 86
imp 234 809
imp 799 810
imp 765 811
all 812
all 813
all 814
all 815
all 816
= 48 5
imp 818 86
all 819
imp 820 86
imp 821 193
all 822
= 588 752
imp 824 86
all 825
imp 826 86
= 588 266
imp 828 86
all 829
imp 830 86
v n7
= 56 832
imp 833 86
all 834
imp 835 86
imp 756 626
imp 836 837
all 838
imp 839 86
imp 831 840
imp 841 86
imp 842 86
imp 827 843
imp 844 86
imp 685 233
+ 293 1
= 847 752
imp 848 86
imp 302 849
imp 850 86
imp 851 86
all 852
imp 853 86
imp 691 854
imp 855 86
imp 846 856
imp 857 86
imp 685 86
* 752 1
* 5 266
= 860 861
imp 862 86
all 863
imp 864 86
imp 865 531
imp 531 865
imp 867 86
imp 866 868
imp 869 86
imp 859 870
imp 858 871
imp 845 872
= 556 832
imp 874 86
all 875
imp 876 86
= 556 752
imp 878 86
all 879
imp 880 86
v n8
= 56 882
imp 883 86
all 884
imp 885 86
imp 836 756
imp 886 887
all 888
imp 889 86
imp 881 890
imp 891 86
imp 892 86
imp 877 893
imp 894 86
= 129 0
imp 896 322
= 250 266
imp 898 86
all 899
imp 900 86
= 7 752
imp 902 86
all 903
imp 904 86
* 266 17
+ 906 1
= 907 832
imp 908 86
imp 905 909
imp 910 86
imp 911 86
all 912
imp 913 86
imp 901 914
imp 915 86
imp 897 916
imp 917 86
imp 896 86
* 832 1
* 5 752
= 920 921
imp 922 86
all 923
imp 924 86
imp 925 244
imp 244 925
imp 927 86
imp 926 928
imp 929 86
imp 919 930
imp 918 931
imp 895 932
all 933
= 377 882
imp 935 86
all 936
imp 937 86
= 377 832
imp 939 86
all 940
imp 941 86
v n9
= 56 943
imp 944 86
all 945
imp 946 86
imp 886 501
imp 947 948
all 949
imp 950 86
imp 942 951
imp 952 86
imp 953 86
imp 938 954
imp 955 86
= 332 882
imp 957 86
imp 331 958
imp 959 86
imp 960 86
all 961
imp 962 86
imp 327 963
imp 964 86
imp 323 965
imp 966 86
* 882 1
* 5 832
= 968 969
imp 970 86
all 971
imp 972 86
imp 973 244
imp 244 973
imp 975 86
imp 974 976
imp 977 86
imp 234 978
imp 967 979
imp 956 980
all 981
all 982
= 377 943
imp 984 86
all 985
imp 986 86
v n10
= 56 988
imp 989 86
all 990
imp 991 86
imp 992 757
all 993
imp 994 86
imp 751 995
imp 996 86
imp 997 86
imp 987 998
imp 999 86
= 332 943
imp 1001 86
imp 331 1002
imp 1003 86
imp 1004 86
all 1005
imp 1006 86
imp 327 1007
imp 1008 86
imp 323 1009
imp 1010 86
* 943 1
= 1012 800
imp 1013 86
all 1014
imp 1015 86
imp 1016 244
imp 244 1016
imp 1018 86
imp 1017 1019
imp 1020 86
imp 234 1021
imp 1011 1022
imp 1000 1023
all 1024
all 1025
all 1026
hyp
spec 816 129 1028
spec 1027 114 1029
spec 983 17 1030
spec 934 5 1031
spec 873 1 1032
mp 765 1033 1028
mp 799 1034 1028
= 48 266
imp 1036 86
all 1037
imp 1038 86
spec 822 129 1028
mp 747 1028 1028
intro 1041
intro 1042
mp 764 1028 1043
intro 1044
dne 1045
subst 756 17 0 1028 1046
mp 1039 1040 1047
mp 896 1028 1048
intro 1049
mp 234 1035 1050
gen 1051
intro 1052
intro 1053
intro 1054
gen 1055
gen 1056
gen 1057
gen 1058
intro 1059
spec 49 1 1028
* 0 5
= 1 1062
refl 48
law 1064
subst 1063 48 5 1028 1065
subst 310 48 0 1061 1066
mp 322 1028 1067
intro 1068
gen 1069
mp 820 1028 1070
intro 1071
dne 1072
intro 1073
gen 1074
mp 823 1060 1075
intro 1076
* 293 1
= 1078 303
imp 1079 86
all 1080
imp 1081 86
imp 1082 531
imp 859 1083
* 906 1
= 1085 554
imp 1086 86
all 1087
imp 1088 86
imp 1089 244
imp 919 1090
all 1091
spec 248 17 1028
spec 1092 5 1093
spec 1084 1 1094
mp 234 1095 1028
= 56 148
imp 1097 86
all 1098
imp 1099 86
= 1 235
imp 685 193
= 304 752
imp 1103 86
imp 302 1104
imp 1105 86
imp 1106 86
all 1107
imp 1108 86
imp 691 1109
imp 1110 86
imp 1102 1111
imp 1112 86
imp 1113 744
imp 827 1114
= 556 17
imp 1116 86
all 1117
imp 1118 86
imp 896 193
+ 554 1
= 1121 17
imp 1122 86
imp 905 1123
imp 1124 86
imp 1125 86
all 1126
imp 1127 86
imp 901 1128
imp 1129 86
imp 1120 1130
imp 1131 86
= 588 5
imp 1132 1133
imp 1119 1134
all 1135
spec 396 17 1028
spec 1136 129 1137
spec 1115 5 1138
mp 747 1139 1046
mp 799 1140 1028
refl 66
law 1142
subst 1101 66 129 1141 1143
= 860 5
imp 1145 86
all 1146
imp 1147 86
* 1 17
= 1 150
* 1 114
= 377 1151
spec 63 17 1028
spec 1152 1 1153
refl 67
law 1155
subst 1150 67 1149 1154 1156
= 556 861
imp 1158 86
all 1159
imp 1160 86
* 17 752
= 56 1162
imp 1163 86
all 1164
imp 1165 86
imp 770 775
imp 1166 1167
imp 845 1168
* 17 832
= 56 1170
imp 1171 86
all 1172
imp 1173 86
imp 1166 770
imp 1174 1175
imp 895 1176
all 1177
* 17 882
= 56 1179
imp 1180 86
all 1181
imp 1182 86
imp 1174 780
imp 1183 1184
imp 956 1185
all 1186
all 1187
* 17 943
= 56 1189
imp 1190 86
all 1191
imp 1192 86
imp 1193 781
imp 1000 1194
all 1195
all 1196
all 1197
spec 787 129 1028
spec 1198 114 1199
spec 1188 17 1200
spec 1178 1 1201
spec 1169 129 1202
mp 765 1203 1028
* 1 129
= 588 1205
spec 1159 1 1028
* 1 266
= 556 1208
spec 63 129 1028
spec 1209 1 1210
mp 1206 1207 1211
intro 1212
mp 1161 1204 1213
mp 804 1214 1028
subst 1148 1149 67 1157 1215
subst 1100 129 66 1144 1216
mp 240 1096 1217
intro 1218
mp 805 1028 1219
= 860 766
imp 1221 86
all 1222
imp 1223 86
mp 842 1028 1028
intro 1225
intro 1226
mp 844 1028 1227
intro 1228
dne 1229
mp 831 1028 1028
intro 1231
intro 1232
mp 841 1230 1233
intro 1234
dne 1235
* 114 752
= 920 1237
imp 1238 86
all 1239
imp 1240 86
* 752 56
= 1242 766
spec 1239 56 1028
* 832 66
= 1245 1
* 293 56
* 266 129
* 1248 66
= 1249 1
* 150 588
* 148 554
= 1252 1
* 17 588
* 114 554
= 1255 377
refl 1254
law 1257
subst 1256 588 266 1028 1258
* 1 554
= 1252 1260
refl 1251
law 1262
subst 1261 150 17 1028 1263
subst 1253 1254 766 1259 1264
* 114 129
* 5 1266
* 1 1267
= 1 1252
* 5 114
* 1270 1205
* 771 861
= 1272 1
* 1 1266
* 5 1274
* 129 266
* 5 1276
* 17 1277
= 1278 1
* 61 1266
* 5 17
* 1281 1
* 5 67
= 1282 1283
spec 83 1 1028
spec 82 5 1285
spec 1284 1266 1286
* 56 1266
* 66 1276
* 1 1276
= 1289 1290
= 67 1149
spec 63 5 1028
spec 1292 1 1293
refl 1288
law 1295
subst 1291 56 61 1294 1296
= 1 1289
* 150 1
* 114 56
= 1299 1300
all 1301
spec 83 5 1028
spec 1302 1 1303
spec 81 1266 1304
subst 1298 1288 1275 1305 1296
subst 1279 1288 1280 1297 1306
subst 1279 1280 1268 1287 1307
* 114 1205
* 5 1309
* 129 861
* 17 1311
= 1312 67
= 1311 1
* 1151 129
* 800 1
* 5 588
= 1316 1317
spec 82 114 1285
spec 1318 129 1319
* 377 129
* 303 266
= 1322 1208
spec 63 114 1028
spec 1206 1 1324
refl 1321
law 1326
subst 1323 377 1151 1325 1327
= 1 1322
* 303 1
* 129 56
= 1330 1331
* 554 1
* 266 56
= 1333 1334
all 1335
spec 83 114 1028
spec 1336 1 1337
spec 1332 129 1338
subst 1329 1321 1309 1339 1327
subst 1314 1321 1315 1328 1340
subst 1314 1315 1274 1320 1341
refl 1310
law 1343
subst 1313 1309 1274 1342 1344
* 771 1
= 1346 1254
spec 1302 114 1303
spec 1347 1205 1348
subst 1273 1310 1275 1345 1349
subst 1273 1275 1268 1308 1350
* 1270 588
* 771 554
= 1353 1346
refl 1352
law 1355
subst 1354 588 1205 1211 1356
spec 1206 5 1324
subst 1261 150 1270 1358 1263
subst 1253 1352 1271 1357 1359
subst 1253 1271 1268 1351 1360
subst 1269 1251 1268 1361 1263
* 1266 61
* 1276 1281
= 1364 1
* 1 800
* 114 1366
* 5 766
* 129 1368
= 1369 1
* 114 800
* 1 1371
* 129 766
* 5 1373
= 1374 56
= 1373 1
* 1270 129
spec 1347 129 1348
* 150 129
* 148 266
= 1380 1208
refl 1379
law 1382
subst 1381 150 1270 1358 1383
= 1 1380
* 148 1
* 129 67
= 1386 1387
spec 1336 5 1337
spec 1388 129 1389
subst 1385 1379 1371 1390 1383
subst 1376 1379 1377 1384 1391
subst 1376 1377 1267 1378 1392
refl 1372
law 1394
subst 1375 1371 1267 1393 1395
* 1151 800
spec 1318 800 1319
* 377 800
* 303 766
* 1 766
= 1400 1401
refl 1399
law 1403
subst 1402 377 1151 1325 1404
= 1 1400
spec 1332 800 1338
subst 1406 1399 1367 1407 1404
subst 1370 1399 1397 1405 1408
subst 1370 1397 1372 1398 1409
subst 1370 1372 1268 1396 1410
* 129 61
* 114 1412
* 266 1281
* 129 1414
= 1415 588
= 1414 1
* 1 303
* 5 906
= 1419 56
spec 1209 5 1210
refl 1418
law 1422
subst 1420 303 800 1421 1423
* 1205 5
* 861 1
* 5 556
= 1426 1427
spec 82 129 1285
spec 1428 5 1429
* 588 5
* 554 17
= 1432 1149
refl 1431
law 1434
subst 1433 588 1205 1211 1435
= 1 1432
* 752 5
* 1438 1
= 1439 1242
all 1440
spec 83 129 1028
spec 1441 1 1442
spec 1335 5 1443
subst 1437 1431 1412 1444 1435
subst 1417 1431 1425 1436 1445
subst 1417 1425 1418 1430 1446
subst 1417 1418 1366 1424 1447
refl 1413
law 1449
subst 1416 1412 1366 1448 1450
* 1276 1
* 129 556
= 1452 1453
spec 1336 129 1337
spec 1454 61 1455
subst 1365 1413 1367 1451 1456
subst 1365 1367 1268 1411 1457
* 1266 56
* 1276 66
= 1460 1452
refl 1459
law 1462
subst 1461 56 61 1294 1463
* 1 66
= 1249 1465
spec 1209 114 1210
refl 1247
law 1468
subst 1466 293 1266 1467 1469
subst 1250 1459 1363 1464 1470
subst 1250 1363 1268 1458 1471
subst 1250 1268 1251 1362 1472
subst 1250 1251 766 1265 1473
= 1245 1465
= 1 1248
imp 896 685
+ 1248 1
= 1478 832
imp 1479 86
imp 905 1480
imp 1481 86
imp 1482 86
all 1483
imp 1484 86
imp 901 1485
imp 1486 86
imp 1477 1487
imp 1488 86
= 860 882
imp 1490 86
all 1491
imp 1492 86
= 266 0
imp 1494 193
= 250 752
imp 1496 86
all 1497
imp 1498 86
= 7 832
imp 1500 86
all 1501
imp 1502 86
+ 1438 1
= 1504 882
imp 1505 86
imp 1503 1506
imp 1507 86
imp 1508 86
all 1509
imp 1510 86
imp 1499 1511
imp 1512 86
imp 1495 1513
imp 1514 86
imp 1515 874
imp 1493 1516
= 920 17
imp 1518 86
all 1519
imp 1520 86
= 752 0
imp 1522 193
= 250 832
imp 1524 86
all 1525
imp 1526 86
= 7 882
imp 1528 86
all 1529
imp 1530 86
* 832 5
+ 1532 1
= 1533 17
imp 1534 86
imp 1531 1535
imp 1536 86
imp 1537 86
all 1538
imp 1539 86
imp 1527 1540
imp 1541 86
imp 1523 1542
imp 1543 86
imp 1544 1145
imp 1521 1545
all 1546
spec 396 129 1028
spec 1547 752 1548
spec 1517 114 1549
mp 877 1028 1028
intro 1551
intro 1552
mp 894 1028 1553
intro 1554
dne 1555
mp 877 1550 1556
mp 1489 1557 1028
refl 293
law 1559
subst 1476 293 752 1558 1560
refl 1242
law 1562
subst 1475 752 293 1561 1563
subst 1246 1247 766 1474 1564
mp 1243 1244 1565
intro 1566
mp 1241 1028 1567
intro 1568
gen 1569
mp 830 1236 1570
intro 1571
dne 1572
mp 1224 1028 1573
intro 1574
gen 1575
mp 243 1028 1576
intro 1577
dne 1578
intro 1579
mp 806 1220 1580
intro 1581
intro 1582
intro 1583
intro 1584
gen 1585
gen 1586
gen 1587
gen 1588
gen 1589
mp 817 1077 1590
intro 1591
imp 322 86
= 56 1237
imp 1594 86
all 1595
imp 1596 86
* 114 266
= 56 1598
imp 1599 86
all 1600
imp 1601 86
* 129 832
= 56 1603
imp 1604 86
all 1605
imp 1606 86
* 129 752
= 56 1608
imp 1609 86
all 1610
imp 1611 86
imp 1612 406
imp 1607 1613
all 1614
imp 1615 86
imp 1602 1616
imp 1617 86
imp 1618 86
imp 1597 1619
imp 1620 86
imp 1621 86
all 1622
* 266 882
= 56 1624
imp 1625 86
all 1626
imp 1627 86
imp 1628 502
all 1629
imp 1630 86
imp 406 1631
imp 1632 86
imp 1633 86
imp 1607 1634
imp 1635 86
imp 1636 86
all 1637
imp 1638 86
spec 733 800 1028
spec 1639 1270 1640
= 67 1266
imp 1642 86
all 1643
imp 1644 86
= 377 1598
imp 1646 86
all 1647
imp 1648 86
= 377 1237
imp 1650 86
all 1651
imp 1652 86
mp 1618 1028 1028
intro 1654
intro 1655
mp 1620 1028 1656
intro 1657
dne 1658
mp 1615 1028 1028
intro 1660
intro 1661
mp 1617 1659 1662
intro 1663
dne 1664
spec 1614 17 1665
= 766 766
spec 1651 266 1028
refl 766
law 1669
mp 1667 1668 1670
intro 1671
mp 1653 1666 1672
= 771 771
spec 1647 129 1028
refl 771
law 1676
mp 1674 1675 1677
intro 1678
mp 1649 1673 1679
= 377 1276
imp 1681 86
all 1682
imp 1683 86
= 67 1276
imp 1685 86
all 1686
imp 1687 86
imp 1133 86
all 1689
imp 1690 86
imp 531 1691
imp 613 1692
= 556 5
imp 1694 86
all 1695
imp 1696 86
imp 244 1697
imp 1119 1698
all 1699
spec 738 17 1028
spec 1700 5 1701
spec 1693 1266 1702
= 377 1608
imp 1704 86
all 1705
imp 1706 86
= 377 1603
imp 1708 86
all 1709
imp 1710 86
* 266 832
= 56 1712
imp 1713 86
all 1714
imp 1715 86
imp 1716 497
imp 1628 1717
= 67 1608
imp 1719 86
all 1720
imp 1721 86
all 1718
imp 1723 86
imp 1722 1724
= 67 1603
imp 1726 86
all 1727
imp 1728 86
imp 1725 86
imp 1730 86
imp 1729 1731
mp 1730 1028 1028
intro 1733
intro 1734
mp 1732 1028 1735
intro 1736
dne 1737
mp 1723 1028 1028
intro 1739
intro 1740
mp 1725 1738 1741
intro 1742
dne 1743
spec 1718 17 1744
mp 1711 1745 1028
mp 1707 1746 1028
mp 381 1703 1747
* 266 752
= 56 1749
imp 1750 86
all 1751
imp 1752 86
imp 244 1089
* 752 17
* 1755 1
= 1756 1438
imp 1757 86
all 1758
imp 1759 86
imp 244 1760
all 1761
spec 742 114 1028
spec 1762 1 1763
spec 1754 129 1764
mp 892 1028 1028
intro 1766
intro 1767
mp 894 1028 1768
intro 1769
dne 1770
mp 889 1028 1028
intro 1772
intro 1773
mp 891 1771 1774
intro 1775
dne 1776
spec 888 1 1777
= 1330 1603
imp 1779 86
all 1780
imp 1781 86
imp 1494 86
imp 1760 244
imp 1783 1784
all 1785
spec 248 114 1028
spec 1786 1 1787
spec 1091 752 1788
mp 859 1789 1028
= 1 303
refl 377
law 1792
subst 1791 377 5 1028 1793
mp 1729 1028 1028
intro 1795
intro 1796
mp 1732 1028 1797
intro 1798
dne 1799
subst 1628 5 377 1794 1800
mp 1782 1790 1801
mp 836 1778 1802
= 1330 1608
imp 1804 86
all 1805
imp 1806 86
spec 1091 266 1788
mp 859 1808 1028
mp 1722 1028 1028
intro 1810
intro 1811
mp 1725 1738 1812
intro 1813
dne 1814
subst 1716 5 377 1794 1815
mp 1807 1809 1816
mp 756 1803 1817
mp 626 1765 1818
subst 1753 377 5 1028 1819
mp 1688 1748 1820
mp 1684 1028 1821
intro 1822
gen 1823
mp 530 1680 1824
intro 1825
dne 1826
mp 1645 1028 1827
intro 1828
gen 1829
mp 1623 1641 1830
intro 1831
dne 1832
mp 780 1028 1833
intro 1834
= 1 776
= 1151 0
refl 5
law 1838
subst 468 5 0 1028 1839
spec 49 17 1028
subst 1837 0 5 1840 1841
refl 1281
law 1843
subst 1836 1281 0 1842 1844
spec 94 1 1028
subst 244 0 1281 1845 1846
mp 780 1028 1847
intro 1848
mp 1593 1835 1849
intro 1850
dne 1851
intro 1852
intro 1853
intro 1854
gen 1855
gen 1856
gen 1857
gen 1858
gen 1859
mp 788 1592 1860
intro 1861
= 1078 148
imp 1863 86
all 1864
imp 1865 86
spec 1864 1 1028
* 293 5
= 1868 1
* 114 67
* 129 150
= 1871 588
refl 1870
law 1873
subst 1872 67 5 1028 1874
* 1 776
= 1 1871
= 1871 1
* 114 1149
* 129 1270
= 1880 1
* 1 235
* 5 293
= 1883 56
spec 1206 17 1324
refl 1882
law 1886
subst 1884 235 776 1885 1887
* 1151 17
spec 1318 17 1319
* 377 17
* 303 114
= 1892 1151
refl 1891
law 1894
subst 1893 377 1151 1325 1895
= 1 1892
spec 1332 17 1338
subst 1897 1891 1879 1898 1895
subst 1881 1891 1889 1896 1899
subst 1881 1889 1882 1890 1900
subst 1881 1882 1876 1888 1901
subst 1872 67 1149 1154 1874
subst 1878 1879 1876 1902 1903
subst 1877 1870 1876 1904 1874
* 776 1
* 1266 5
= 1907 1
* 17 1151
= 1371 1
* 1149 114
* 1270 1
* 5 377
= 1912 1913
spec 82 17 1285
spec 1914 114 1915
* 67 114
= 1379 1205
refl 1917
law 1919
subst 1918 67 1149 1154 1920
= 1 1379
all 1332
spec 83 17 1028
spec 1923 1 1924
spec 1301 114 1925
subst 1922 1917 1909 1926 1920
subst 1910 1917 1911 1921 1927
subst 1910 1911 1876 1916 1928
* 17 377
* 114 303
= 1931 377
refl 1930
law 1933
subst 1932 377 1151 1325 1934
* 1266 1
* 114 588
= 1936 1937
spec 1923 114 1924
spec 1938 1 1939
subst 1908 1930 1909 1935 1940
subst 1908 1909 1876 1929 1941
= 1868 61
refl 236
law 1944
subst 1943 235 776 1885 1945
subst 1869 1906 1876 1942 1946
subst 1869 1876 1870 1905 1947
subst 1869 1870 150 1875 1948
mp 237 1867 1949
intro 1950
mp 1866 1028 1951
intro 1952
gen 1953
mp 243 1028 1954
intro 1955
dne 1956
intro 1957
gen 1958
gen 1959
gen 1960
mp 743 1862 1961
intro 1962
= 588 17
imp 1964 86
all 1965
imp 1966 86
= 556 114
imp 1968 86
all 1969
imp 1970 86
= 1331 17
spec 1969 56 1028
* 266 66
= 1974 1
* 906 5
= 1976 1
= 1976 61
refl 1330
law 1979
subst 1978 303 114 1028 1980
subst 1977 377 17 1028 1981
= 1 1976
* 266 67
= 1085 1984
spec 1441 5 1442
spec 1985 1 1986
subst 1983 1330 1331 1987 1980
subst 1975 1330 17 1982 1988
mp 1972 1973 1989
intro 1990
mp 1971 1028 1991
intro 1992
gen 1993
mp 380 1028 1994
intro 1995
dne 1996
mp 1967 1028 1997
intro 1998
gen 1999
mp 380 1028 2000
intro 2001
dne 2002
intro 2003
intro 2004
gen 2005
gen 2006
gen 2007
mp 739 1963 2008
intro 2009
= 25 17
imp 2011 86
all 2012
imp 2013 86
= 115 114
imp 2015 86
all 2016
imp 2017 86
imp 626 502
all 2019
imp 2020 86
imp 406 2021
imp 2022 86
imp 2023 86
imp 501 2024
imp 2025 86
imp 2026 86
all 2027
imp 2028 86
imp 2018 2029
= 25 129
imp 2031 86
all 2032
imp 2033 86
imp 2034 728
all 2035
spec 731 5 1028
spec 2036 5 2037
spec 2030 1 2038
spec 99 5 1028
mp 2014 2039 2040
gen 2041
gen 2042
mp 734 2010 2043
intro 2044
= 25 287
imp 2046 86
all 2047
imp 2048 86
imp 2049 728
all 2050
all 2051
imp 731 2052
all 2053
= 25 0
imp 2055 86
all 2056
imp 2057 86
imp 2058 728
all 2059
all 2060
ind 731
imp 497 407
all 2063
imp 2064 86
imp 89 2065
imp 2066 86
imp 2067 86
imp 406 2068
imp 2069 86
spec 726 1 1028
= 67 17
imp 2072 86
all 2073
imp 2074 86
imp 497 497
imp 406 2076
all 2077
imp 2078 86
imp 2075 2079
imp 2080 86
imp 2081 86
imp 244 2082
imp 2083 86
spec 401 5 1028
mp 2058 2085 1028
subst 468 5 0 2086 1839
spec 415 1 1028
subst 2084 0 5 2087 2088
mp 2070 2071 2089
intro 2090
intro 2091
gen 2092
gen 2093
mp 2061 2062 2094
= 1 5
imp 233 2096
= 451 17
imp 2098 86
all 2099
imp 2100 86
imp 2101 86
imp 366 2102
imp 2103 86
imp 327 2104
imp 2105 86
imp 2097 2106
imp 2107 86
imp 2108 86
all 2109
spec 489 1 1028
spec 488 5 2111
imp 715 86
all 2113
imp 2114 86
imp 643 86
all 2116
= 8 129
imp 2118 86
all 2119
imp 2120 86
= 25 266
imp 2122 86
all 2123
imp 2124 86
imp 2125 728
= 25 752
imp 2127 86
all 2128
imp 2129 86
imp 2130 728
all 2131
spec 2132 1 1028
spec 2126 17 2133
= 7 264
imp 2135 86
all 2136
imp 2137 86
spec 492 1 1028
spec 491 114 2139
= 115 264
imp 2141 86
all 2142
imp 2143 86
= 130 5
imp 2145 86
all 2146
imp 2147 86
imp 2148 188
imp 695 2149
= 288 17
imp 2151 86
all 2152
imp 2153 86
= 288 5
imp 2155 86
all 2156
imp 2157 86
imp 110 2158
imp 2154 2159
all 2160
spec 127 195 1028
spec 2161 17 2162
spec 2150 287 2163
mp 2105 1028 1028
intro 2165
intro 2166
mp 2107 1028 2167
intro 2168
dne 2169
= 0 17
imp 2171 86
= 2 114
imp 2173 86
all 2174
imp 2175 86
= 0 1
imp 2177 86
imp 2178 254
imp 104 2179
spec 212 0 1028
spec 2180 17 2181
spec 104 17 1028
mp 2176 2182 2183
refl 0
law 2185
subst 193 0 17 1028 2186
mp 233 1028 2187
intro 2188
mp 2172 2184 2189
mp 327 2170 2190
mp 366 1028 1028
intro 2192
intro 2193
mp 2103 2191 2194
intro 2195
dne 2196
mp 366 2164 2197
mp 2144 2198 1028
mp 2138 2140 2199
mp 2121 2134 2200
imp 756 627
all 2202
imp 2203 86
imp 501 2204
imp 2205 86
imp 2206 86
imp 626 2207
imp 2208 86
imp 2209 86
all 2210
imp 2211 86
spec 2210 1 1028
= 17 114
imp 896 2214
+ 556 114
= 2216 129
imp 2217 86
all 2218
imp 2219 86
imp 2220 86
imp 292 2221
imp 2222 86
imp 901 2223
imp 2224 86
imp 2215 2225
imp 2226 86
imp 756 406
imp 501 2228
all 2229
imp 2230 86
imp 626 2231
imp 2232 86
imp 2233 86
imp 497 2234
imp 2235 86
imp 2236 2209
imp 2227 2237
= 5 129
imp 1494 2239
= 171 752
imp 2241 86
all 2242
imp 2243 86
+ 860 17
= 2245 266
imp 2246 86
all 2247
imp 2248 86
imp 2249 86
imp 2244 2250
imp 2251 86
imp 1499 2252
imp 2253 86
imp 2240 2254
imp 2255 86
imp 836 406
imp 497 2257
all 2258
imp 2259 86
imp 756 2260
imp 2261 86
imp 2262 86
imp 406 2263
imp 2264 86
imp 836 2228
all 2266
imp 2267 86
imp 626 2268
imp 2269 86
imp 2270 86
imp 756 2271
imp 2272 86
imp 2265 2273
imp 2256 2274
all 2275
imp 1522 686
= 171 832
imp 2278 86
all 2279
imp 2280 86
+ 920 17
= 2282 114
imp 2283 86
all 2284
imp 2285 86
imp 2286 86
imp 2281 2287
imp 2288 86
imp 1527 2289
imp 2290 86
imp 2277 2291
imp 2292 86
imp 886 406
imp 497 2294
all 2295
imp 2296 86
imp 836 2297
imp 2298 86
imp 2299 86
imp 406 2300
imp 2301 86
imp 886 511
all 2303
imp 2304 86
imp 497 2305
imp 2306 86
imp 2307 86
imp 836 2308
imp 2309 86
imp 2302 2310
imp 2293 2311
all 2312
all 2313
spec 720 114 1028
spec 2314 17 2315
spec 2276 5 2316
spec 2238 1 2317
mp 707 2318 1028
mp 643 2319 1028
mp 715 2213 2320
intro 2321
mp 2212 1028 2322
intro 2323
gen 2324
mp 2117 2201 2325
intro 2326
dne 2327
mp 2115 1028 2328
intro 2329
gen 2330
mp 2110 2112 2331
intro 2332
dne 2333
mp 728 1028 2334
intro 2335
subst 2084 0 5 1840 2088
mp 2070 2071 2337
intro 2338
mp 728 1028 2339
intro 2340
mp 1593 2336 2341
intro 2342
dne 2343
intro 2344
gen 2345
gen 2346
intro 2347
gen 2348
mp 2054 2095 2349
mp 732 2045 2350
intro 2351
imp 626 2228
all 2353
imp 2354 86
imp 626 2355
imp 2356 86
imp 2357 86
imp 501 2358
imp 2359 86
imp 2360 2209
imp 756 502
all 2362
imp 2363 86
imp 406 2364
imp 2365 86
imp 2366 86
imp 626 2367
imp 2368 86
imp 497 2228
all 2370
imp 2371 86
imp 626 2372
imp 2373 86
imp 2374 86
imp 406 2375
imp 2376 86
imp 2369 2377
all 2378
spec 522 17 1028
spec 2379 114 2380
spec 2361 1 2381
+ 129 556
= 565 2383
imp 2384 86
all 2385
imp 2386 86
imp 2387 86
all 2388
imp 2389 86
+ 129 1438
+ 266 860
= 2391 2392
imp 2393 86
all 2394
imp 2395 86
imp 2396 86
all 2397
imp 2398 86
imp 2236 2360
imp 2399 2400
+ 266 1532
+ 114 920
= 2402 2403
imp 2404 86
all 2405
imp 2406 86
imp 2407 86
all 2408
imp 2409 86
imp 626 2257
all 2411
imp 2412 86
imp 756 2413
imp 2414 86
imp 2415 86
imp 501 2416
imp 2417 86
imp 2418 2265
imp 2410 2419
all 2420
* 882 5
+ 129 2422
+ 114 968
= 2423 2424
imp 2425 86
all 2426
imp 2427 86
imp 2428 86
all 2429
imp 2430 86
imp 501 2294
all 2432
imp 2433 86
imp 836 2434
imp 2435 86
imp 2436 86
imp 497 2437
imp 2438 86
imp 2439 2302
imp 2431 2440
all 2441
all 2442
spec 648 114 1028
spec 2443 5 2444
spec 2421 17 2445
spec 2401 1 2446
imp 896 449
+ 556 5
= 2449 129
imp 2450 86
all 2451
imp 2452 86
imp 2453 86
imp 302 2454
imp 2455 86
imp 901 2456
imp 2457 86
imp 2448 2458
imp 2459 86
+ 17 1438
= 2461 2392
imp 2462 86
all 2463
imp 2464 86
imp 2465 86
all 2466
imp 2467 86
imp 2460 2468
= 1 129
imp 322 2470
= 474 266
imp 2472 86
all 2473
imp 2474 86
imp 2475 86
imp 260 2476
imp 2477 86
imp 473 2478
imp 2479 86
imp 2471 2480
imp 2481 86
+ 752 377
= 542 2483
imp 2484 86
all 2485
imp 2486 86
imp 2487 86
all 2488
imp 2489 86
imp 2482 2490
all 2491
spec 683 17 1028
spec 2492 114 2493
spec 2469 5 2494
mp 707 2495 1028
mp 2390 2447 2496
mp 643 2497 1028
mp 635 2382 2498
intro 2499
intro 2500
gen 2501
gen 2502
gen 2503
gen 2504
mp 721 2352 2505
intro 2506
imp 356 86
all 2508
= 367 266
imp 2510 86
imp 366 2511
imp 2512 86
imp 2513 86
all 2514
imp 2515 86
imp 473 2516
imp 2517 86
imp 650 2518
imp 2519 86
imp 2520 86
all 2521
imp 2522 86
spec 658 17 1028
spec 2523 5 2524
+ 266 588
= 587 2526
imp 2527 86
all 2528
imp 2529 86
imp 2530 86
all 2531
imp 2532 86
spec 2531 1 1028
+ 5 67
* 17 0
+ 114 2536
= 2535 2537
spec 675 0 1028
= 542 1
+ 150 17
= 2541 1
* 114 0
+ 129 2543
= 1 2544
= 2544 1
+ 114 0
add0 114
law 2548
= 2544 130
mul0 17
law 2551
refl 2537
law 2553
subst 2550 2536 0 2552 2554
subst 2546 2547 114 2549 2555
subst 2545 2537 114 2556 2554
= 5 114
imp 233 2558
= 171 114
imp 2560 86
all 2561
imp 2562 86
+ 377 17
= 2564 129
imp 2565 86
all 2566
imp 2567 86
imp 2568 86
imp 2563 2569
imp 2570 86
imp 327 2571
imp 2572 86
imp 2559 2573
imp 2574 86
imp 685 322
= 149 266
imp 2577 86
imp 302 2578
imp 2579 86
imp 2580 86
all 2581
imp 2582 86
imp 691 2583
imp 2584 86
imp 2576 2585
imp 2586 86
imp 685 2470
+ 588 5
= 2589 266
imp 2590 86
all 2591
imp 2592 86
imp 2593 86
imp 331 2594
imp 2595 86
imp 691 2596
imp 2597 86
imp 2588 2598
imp 2599 86
imp 2600 346
imp 2587 2601
= 907 752
imp 2603 86
imp 905 2604
imp 2605 86
imp 2606 86
all 2607
imp 2608 86
imp 901 2609
imp 2610 86
imp 897 2611
imp 2612 86
= 1 266
imp 896 2614
= 2449 752
imp 2616 86
all 2617
imp 2618 86
imp 2619 86
imp 302 2620
imp 2621 86
imp 901 2622
imp 2623 86
imp 2615 2624
imp 2625 86
imp 2626 305
imp 2613 2627
all 2628
= 332 832
imp 2630 86
imp 331 2631
imp 2632 86
imp 2633 86
all 2634
imp 2635 86
imp 327 2636
imp 2637 86
imp 323 2638
imp 2639 86
= 1 752
imp 233 2641
= 451 832
imp 2643 86
all 2644
imp 2645 86
imp 2646 86
imp 366 2647
imp 2648 86
imp 327 2649
imp 2650 86
imp 2642 2651
imp 2652 86
= 367 752
imp 2653 2654
imp 2640 2655
all 2656
all 2657
spec 671 114 1028
spec 2658 17 2659
spec 2629 1 2660
spec 2602 5 2661
mp 356 2662 1028
mp 2575 2663 1028
subst 2542 114 2537 2557 2664
+ 1149 5
= 1 2541
= 2541 42
refl 474
law 2669
subst 2668 67 1149 1154 2670
subst 2667 474 2666 2671 2670
+ 5 1149
= 25 42
spec 15 5 1028
spec 2674 1149 2675
= 542 25
refl 2535
law 2678
subst 2677 67 1149 1154 2679
subst 2540 2673 2666 2676 2680
subst 2540 2666 474 2672 2681
subst 2540 474 2537 2665 2682
mp 2538 2539 2683
intro 2684
mp 677 2534 2685
intro 2686
mp 2533 1028 2687
intro 2688
gen 2689
mp 2509 2525 2690
intro 2691
dne 2692
intro 2693
gen 2694
gen 2695
gen 2696
mp 684 2507 2697
intro 2698
= 847 266
imp 2700 86
imp 302 2701
imp 2702 86
imp 2703 86
all 2704
imp 2705 86
imp 691 2706
imp 2707 86
imp 846 2708
imp 2709 86
imp 2600 336
imp 2710 2711
imp 691 2712
imp 2626 308
imp 2613 2714
imp 901 2715
all 2716
imp 2654 86
imp 366 2718
imp 2719 86
imp 2653 2720
imp 2640 2721
imp 327 2722
all 2723
all 2724
spec 665 114 1028
spec 2725 17 2726
spec 2717 5 2727
spec 2713 1 2728
mp 327 2729 2190
mp 343 2730 1028
mp 462 2731 1028
mp 368 1028 1028
intro 2733
intro 2734
mp 370 2732 2735
intro 2736
dne 2737
mp 368 1028 2738
intro 2739
+ 235 5
= 2741 1
mp 450 1028 1028
intro 2743
intro 2744
mp 461 1028 2745
intro 2746
dne 2747
mp 233 2748 1028
spec 3 1 1028
= 2741 13
= 235 1
spec 49 5 1028
= 235 1149
subst 2754 17 0 1028 1143
subst 2752 1062 0 2753 2755
refl 367
law 2757
subst 2751 66 0 2756 2758
subst 2742 2 1 2750 2759
subst 2742 1 114 2749 2760
mp 368 1028 2761
intro 2762
mp 234 2740 2763
intro 2764
dne 2765
intro 2766
intro 2767
gen 2768
gen 2769
gen 2770
gen 2771
mp 672 2699 2772
intro 2773
mp 340 1028 1028
intro 2775
intro 2776
mp 342 1028 2777
intro 2778
dne 2779
mp 327 2780 1028
= 2741 129
imp 2782 86
imp 695 2783
imp 2784 86
= 696 266
imp 2786 86
all 2787
imp 2788 86
imp 2789 86
imp 695 2790
imp 2791 86
imp 292 2787
imp 2793 86
= 1478 752
imp 2795 86
imp 905 2796
imp 2797 86
= 114 1
imp 686 86
imp 2799 2800
= 171 266
imp 2802 86
all 2803
imp 2804 86
+ 293 5
= 2806 266
imp 2807 86
imp 2805 2808
imp 2809 86
= 288 752
imp 2811 86
all 2812
imp 2813 86
+ 1248 17
= 2815 752
imp 2816 86
imp 2814 2817
imp 2818 86
= 1121 752
imp 2820 86
imp 905 2821
imp 2822 86
= 129 5
imp 2824 311
imp 2825 86
imp 2823 2826
imp 2819 2827
= 265 832
imp 2829 86
all 2830
imp 2831 86
* 752 266
+ 2833 114
= 2834 832
imp 2835 86
imp 2832 2836
imp 2837 86
= 1504 832
imp 2839 86
imp 1503 2840
imp 2841 86
= 266 5
imp 2799 86
imp 2843 2844
imp 2845 86
imp 2842 2846
imp 2838 2847
all 2848
= 288 882
imp 2850 86
all 2851
imp 2852 86
* 832 752
+ 2854 17
= 2855 882
imp 2856 86
imp 2853 2857
imp 2858 86
= 1533 882
imp 2860 86
imp 1531 2861
imp 2862 86
= 752 5
imp 2864 311
imp 2865 86
imp 2863 2866
imp 2859 2867
all 2868
all 2869
= 288 943
imp 2871 86
all 2872
imp 2873 86
* 882 114
+ 2875 17
= 2876 943
imp 2877 86
imp 2874 2878
imp 2879 86
= 7 943
imp 2881 86
all 2882
imp 2883 86
+ 2422 1
= 2885 943
imp 2886 86
imp 2884 2887
imp 2888 86
imp 2889 313
imp 2880 2890
all 2891
all 2892
all 2893
= 294 988
imp 2895 86
imp 292 2896
imp 2897 86
= 304 988
imp 2899 86
imp 302 2900
imp 2901 86
imp 2902 313
imp 2898 2903
all 2904
all 2905
all 2906
all 2907
spec 320 266 1028
spec 2908 129 2909
spec 2894 114 2910
spec 2870 5 2911
spec 2849 1 2912
spec 2828 17 2913
mp 2810 2914 1028
mp 2794 2915 1028
mp 686 1028 1028
intro 2917
intro 2918
mp 2801 2916 2919
intro 2920
dne 2921
subst 2798 5 17 2922 1028
intro 2923
mp 292 1028 1028
mp 2786 2925 1028
intro 2926
mp 2794 2924 2927
mp 298 1028 2928
intro 2929
gen 2930
mp 2788 1028 2931
intro 2932
dne 2933
intro 2934
mp 2789 1028 1028
intro 2936
intro 2937
mp 2791 1028 2938
intro 2939
dne 2940
mp 2789 2935 2941
intro 2942
mp 695 1028 1028
intro 2944
intro 2945
mp 2791 1028 2946
intro 2947
dne 2948
mp 695 2943 2949
intro 2950
imp 685 2239
imp 691 2792
imp 2953 86
imp 2952 2954
mp 2953 1028 1028
intro 2956
intro 2957
mp 2955 1028 2958
intro 2959
dne 2960
mp 691 2961 1028
mp 2792 2951 2962
intro 2963
mp 333 1028 1028
intro 2965
intro 2966
mp 335 1028 2967
intro 2968
dne 2969
mp 333 2964 2970
intro 2971
mp 331 1028 1028
intro 2973
intro 2974
mp 335 1028 2975
intro 2976
dne 2977
mp 331 2972 2978
intro 2979
mp 336 2980 1028
mp 2785 1028 2981
intro 2982
gen 2983
mp 338 2781 2984
intro 2985
dne 2986
intro 2987
intro 2988
intro 2989
gen 2990
gen 2991
gen 2992
gen 2993
mp 666 2774 2994
intro 2995
= 367 129
imp 2997 86
imp 366 2998
imp 2999 86
imp 3000 86
all 3001
imp 3002 86
imp 3003 86
all 3004
imp 3005 86
imp 254 3006
spec 447 5 1028
spec 3007 1 3008
spec 2180 1 2181
spec 104 1 1028
mp 104 3010 3011
subst 193 0 1 1028 2186
mp 193 1028 3013
intro 3014
mp 2178 3012 3015
mp 254 3009 3016
imp 2509 86
imp 308 86
all 3019
imp 3020 86
imp 691 3021
imp 3022 86
imp 1102 3023
imp 3024 86
imp 3025 86
all 3026
imp 3027 86
spec 3026 5 1028
imp 336 2710
imp 308 2613
all 3031
imp 2720 2640
all 3033
all 3034
spec 375 114 1028
spec 3035 17 3036
spec 3032 5 3037
spec 3030 1 3038
mp 371 3039 1028
mp 343 3029 3040
intro 3041
mp 3028 1028 3042
intro 3043
gen 3044
mp 441 1028 3045
intro 3046
dne 3047
mp 3018 1028 3048
intro 3049
gen 3050
mp 444 3017 3051
intro 3052
dne 3053
mp 657 1028 3054
intro 3055
= 0 0
imp 193 3057
* 5 0
+ 3059 1
= 3060 17
imp 3061 86
imp 260 3062
imp 3063 86
imp 3064 86
all 3065
imp 3066 86
imp 254 3067
imp 3068 86
imp 3058 3069
imp 3070 86
spec 655 0 1028
intro 2186
mp 3058 1028 3073
imp 254 2178
spec 191 0 1028
spec 3075 1 3076
mp 254 3077 1028
refl 1
law 3079
subst 2096 1 0 1028 3080
mp 2177 3078 3081
intro 3082
dne 3083
intro 3084
mp 3068 3074 3085
intro 3086
mp 3071 3072 3087
intro 3088
mp 657 1028 3089
intro 3090
mp 194 3056 3091
intro 3092
dne 3093
gen 3094
gen 3095
mp 659 2996 3096
intro 3097
+ 114 66
+ 0 67
= 3099 3100
imp 3101 86
all 3102
imp 3103 86
imp 3104 86
all 3105
imp 3106 86
spec 552 1 1028
spec 551 5 3108
+ 129 66
= 3110 3100
imp 3111 86
all 3112
imp 3113 86
imp 3114 86
all 3115
imp 3116 86
+ 129 67
= 3099 3118
imp 3119 86
all 3120
imp 3121 86
imp 3122 86
all 3123
imp 3124 86
+ 129 150
+ 266 377
= 3126 3127
imp 3128 86
all 3129
imp 3130 86
imp 3131 86
all 3132
imp 3133 86
+ 266 150
+ 17 377
= 3135 3136
imp 3137 86
all 3138
imp 3139 86
imp 3140 86
all 3141
imp 3142 86
= 3126 3136
imp 3144 86
all 3145
imp 3146 86
imp 3147 86
all 3148
imp 3149 86
imp 3143 3150
imp 3134 3151
+ 266 303
= 3153 598
imp 3154 86
all 3155
imp 3156 86
imp 3157 86
all 3158
imp 3159 86
= 3153 589
imp 3161 86
all 3162
imp 3163 86
imp 3164 86
all 3165
imp 3166 86
imp 596 3167
imp 3160 3168
all 3169
spec 585 1 1028
spec 584 5 3171
spec 3170 17 3172
spec 3152 0 3173
+ 114 67
= 3110 3175
imp 3176 86
all 3177
imp 3178 86
imp 3179 86
all 3180
imp 3181 86
= 542 3127
imp 3183 86
all 3184
imp 3185 86
imp 3186 86
all 3187
imp 3188 86
imp 3143 3189
spec 608 1 1028
spec 607 17 3191
spec 3190 5 3192
= 67 266
imp 3194 86
all 3195
imp 3196 86
+ 266 1438
+ 17 860
= 3198 3199
imp 3200 86
all 3201
imp 3202 86
imp 3203 86
all 3204
imp 3205 86
imp 3206 3143
imp 3197 3207
= 377 752
imp 3209 86
all 3210
imp 3211 86
+ 114 1532
+ 17 920
= 3213 3214
imp 3215 86
all 3216
imp 3217 86
imp 3218 86
all 3219
imp 3220 86
imp 3221 596
imp 3212 3222
all 3223
spec 618 1 1028
spec 617 114 3225
spec 3224 17 3226
spec 3208 5 3227
mp 632 1028 1028
intro 3229
intro 3230
mp 634 1028 3231
intro 3232
dne 3233
mp 501 1028 1028
intro 3235
intro 3236
mp 631 3234 3237
intro 3238
dne 3239
mp 501 3228 3240
mp 564 3241 1028
mp 3182 3193 3242
mp 3125 3174 3243
spec 621 1 1028
spec 620 17 3245
mp 497 1028 1028
intro 3247
intro 3248
mp 634 1028 3249
intro 3250
dne 3251
mp 497 3246 3252
mp 3117 3244 3253
mp 3107 3109 3254
mp 406 1028 3255
mp 501 1028 3240
imp 756 497
imp 626 3258
all 3259
imp 3260 86
imp 3197 3261
= 67 129
imp 3263 86
all 3264
imp 3265 86
imp 3262 86
imp 3267 86
imp 3266 3268
mp 3267 1028 1028
intro 3270
intro 3271
mp 3269 1028 3272
intro 3273
dne 3274
mp 3260 1028 1028
intro 3276
intro 3277
mp 3262 3275 3278
intro 3279
dne 3280
spec 3259 1 3281
+ 266 66
= 3283 3100
imp 3284 86
all 3285
imp 3286 86
imp 3287 86
all 3288
imp 3289 86
spec 551 114 3108
= 3283 3118
imp 3292 86
all 3293
imp 3294 86
imp 3295 86
all 3296
imp 3297 86
+ 752 150
= 3299 3127
imp 3300 86
all 3301
imp 3302 86
imp 3303 86
all 3304
imp 3305 86
= 3299 3136
imp 3307 86
all 3308
imp 3309 86
imp 3310 86
all 3311
imp 3312 86
imp 3143 3313
imp 3306 3314
+ 832 303
= 3316 598
imp 3317 86
all 3318
imp 3319 86
imp 3320 86
all 3321
imp 3322 86
= 3316 589
imp 3324 86
all 3325
imp 3326 86
imp 3327 86
all 3328
imp 3329 86
imp 596 3330
imp 3323 3331
all 3332
spec 584 114 3171
spec 3333 17 3334
spec 3315 0 3335
+ 266 67
= 3110 3337
imp 3338 86
all 3339
imp 3340 86
imp 3341 86
all 3342
imp 3343 86
spec 3190 114 3192
= 67 752
imp 3346 86
all 3347
imp 3348 86
= 2402 3214
imp 3350 86
all 3351
imp 3352 86
imp 3353 86
all 3354
imp 3355 86
imp 3356 3143
imp 3349 3357
+ 114 2422
+ 17 968
= 3359 3360
imp 3361 86
all 3362
imp 3363 86
imp 3364 86
all 3365
imp 3366 86
imp 3367 596
imp 942 3368
all 3369
spec 617 129 3225
spec 3370 17 3371
spec 3358 114 3372
mp 626 3373 1028
+ 129 860
= 3198 3375
imp 3376 86
all 3377
imp 3378 86
imp 3379 86
all 3380
imp 3381 86
+ 752 1532
= 3383 3214
imp 3384 86
all 3385
imp 3386 86
imp 3387 86
all 3388
imp 3389 86
+ 17 1532
+ 752 920
= 3391 3392
imp 3393 86
all 3394
imp 3395 86
imp 3396 86
all 3397
imp 3398 86
imp 3390 3399
+ 17 2422
= 3401 2424
imp 3402 86
all 3403
imp 3404 86
imp 3405 86
all 3406
imp 3407 86
imp 3367 3408
all 3409
spec 608 129 1028
spec 3410 114 3411
spec 3400 17 3412
mp 3382 3413 1028
mp 2399 3374 3414
mp 3344 3345 3415
mp 3298 3336 3416
mp 497 3246 1028
mp 3117 3417 3418
mp 3290 3291 3419
mp 501 3282 3420
mp 626 3421 1028
intro 3422
intro 3423
gen 3424
mp 637 3257 3425
intro 3426
mp 640 3256 3427
intro 3428
intro 3429
intro 3430
gen 3431
gen 3432
gen 3433
gen 3434
mp 649 3098 3435
intro 3436
+ 0 588
= 587 3438
imp 3439 86
all 3440
imp 3441 86
imp 3442 86
all 3443
imp 3444 86
+ 17 2543
= 3446 543
imp 3447 86
all 3448
imp 3449 86
spec 3443 0 1028
+ 5 2536
= 3452 3100
spec 3448 1 1028
= 3446 1
= 150 1
+ 0 150
= 1 3457
= 3457 1
+ 0 1149
spec 3 1149 1028
= 3457 2
refl 3100
law 3463
subst 3462 67 1149 1154 3464
subst 3459 3460 1149 3461 3465
subst 3458 3100 1149 3466 3464
subst 3456 1149 3100 3467 1154
subst 1150 67 5 1028 1156
subst 310 67 3100 3468 3469
+ 5 0
add0 5
law 3472
= 3446 25
refl 3452
law 3475
subst 3474 2536 0 2552 3476
subst 3455 3471 5 3473 3477
subst 3455 5 3100 3470 3478
mp 3453 3454 3479
intro 3480
mp 3450 3451 3481
intro 3482
mp 3445 1028 3483
intro 3484
gen 3485
mp 243 1028 3486
intro 3487
dne 3488
intro 3489
gen 3490
gen 3491
mp 622 3437 3492
intro 3493
+ 114 860
= 2391 3495
imp 3496 86
all 3497
imp 3498 86
imp 3499 86
all 3500
imp 3501 86
+ 129 920
= 2402 3503
imp 3504 86
all 3505
imp 3506 86
imp 3507 86
all 3508
imp 3509 86
+ 752 2422
+ 266 968
= 3511 3512
imp 3513 86
all 3514
imp 3515 86
imp 3516 86
all 3517
imp 3518 86
* 832 235
+ 266 3520
= 3521 3503
imp 3522 86
all 3523
imp 3524 86
spec 3517 66 1028
* 752 66
+ 129 3527
* 752 67
+ 114 3529
= 3528 3530
spec 3523 67 1028
= 3521 1
* 1755 5
+ 129 3534
* 832 114
* 3536 17
+ 266 3537
= 3538 1
+ 266 1755
= 3540 1
= 2391 1
+ 114 1756
* 3536 5
+ 129 3544
= 3545 1
* 1 1162
+ 3547 114
* 832 150
+ 129 3549
= 1 3550
= 3550 1
+ 114 3547
+ 1 129
= 130 3554
spec 15 114 1028
spec 3555 3547 3556
= 3550 130
= 3549 1
* 752 1149
* 832 1270
= 3561 1
* 1 1755
* 5 3536
= 3564 56
* 1 832
= 920 3566
spec 63 752 1028
spec 3567 17 3568
refl 3563
law 3570
subst 3565 1755 1162 3569 3571
* 1 752
* 3573 17
* 969 1
* 5 920
= 3575 3576
spec 82 752 1285
spec 3577 17 3578
* 860 17
* 1532 114
= 3581 1151
spec 3567 1 3568
refl 3580
law 3584
subst 3582 860 3573 3583 3585
= 1 3581
* 1532 1
* 832 56
= 3588 3589
* 2422 1
* 882 56
= 3591 3592
all 3593
spec 83 752 1028
spec 3594 1 3595
spec 3590 17 3596
subst 3587 3580 3560 3597 3585
subst 3562 3580 3574 3586 3598
subst 3562 3574 3563 3579 3599
subst 3562 3563 3547 3572 3600
= 3549 920
refl 3529
law 3603
subst 3602 67 1149 1154 3604
subst 3559 3560 3547 3601 3605
refl 3530
law 3607
subst 3558 3529 3547 3606 3608
subst 3552 3553 3548 3557 3609
subst 3551 3530 3548 3610 3608
= 3545 130
= 3544 1
* 1162 1
* 114 832
* 3615 5
= 3616 1
* 17 3573
* 114 969
= 3619 1
* 1149 752
spec 1914 752 1915
* 67 752
* 150 832
= 3624 3566
refl 3623
law 3626
subst 3625 67 1149 1154 3627
= 1 3624
spec 1301 752 1925
subst 3629 3623 3618 3630 3627
subst 3620 3623 3621 3628 3631
subst 3620 3621 3547 3622 3632
* 17 860
* 114 1532
= 3635 377
refl 3634
law 3637
subst 3636 860 3573 3583 3638
* 3615 1
* 114 920
= 3640 3641
spec 1923 752 1924
spec 3642 1 3643
subst 3617 3634 3618 3639 3644
subst 3617 3618 3547 3633 3645
= 3544 61
refl 1756
law 3648
subst 3647 1755 1162 3569 3649
subst 3613 3614 3547 3646 3650
refl 3543
law 3652
subst 3612 1756 3547 3651 3653
subst 3546 3553 3548 3557 3654
subst 3546 3548 3530 3611 3655
+ 129 61
= 2391 3657
= 1 3536
refl 1755
law 3660
subst 3659 1755 266 1028 3661
refl 557
law 3663
subst 3658 266 1755 3662 3664
subst 3542 3543 3530 3656 3665
subst 3541 557 3530 3666 1028
+ 266 1149
= 3538 3668
refl 3535
law 3670
subst 3669 1755 266 1028 3671
subst 3539 555 3530 3667 3672
* 5 1162
+ 3674 129
= 1 3538
+ 129 3674
+ 266 1
+ 1 266
= 3678 3679
spec 15 129 1028
spec 3680 3674 3681
= 3538 3678
= 3537 1
* 1162 5
* 3615 17
= 3686 1
* 17 921
* 114 1170
= 3689 1
* 1281 752
= 1906 1930
spec 1302 17 1303
spec 3692 752 3693
* 66 752
* 235 832
= 3696 3566
spec 1152 5 1153
refl 3695
law 3699
subst 3697 66 1281 3698 3700
= 1 3696
= 236 1870
spec 1923 5 1924
spec 3703 752 3704
subst 3702 3695 3688 3705 3700
subst 3690 3695 3691 3701 3706
subst 3690 3691 3674 3694 3707
* 17 1438
* 832 17
* 114 3710
= 3711 377
spec 3567 5 3568
refl 3709
law 3714
subst 3712 1438 921 3713 3715
spec 3642 5 3643
subst 3687 3709 3688 3716 3717
subst 3687 3688 3674 3708 3718
= 3537 1149
refl 3534
law 3721
subst 3720 1755 1162 3569 3722
subst 3684 3685 3674 3719 3723
subst 3683 3534 3674 3724 3671
subst 3539 3677 3675 3682 3725
subst 3676 3535 3675 3726 3671
= 3521 3678
= 3520 1
* 752 1281
* 832 776
= 3731 1
* 5 1755
* 17 3536
= 3734 67
refl 3733
law 3736
subst 3735 1755 1162 3569 3737
* 921 17
* 1170 1
* 17 920
= 3740 3741
spec 1302 752 1303
spec 3742 17 3743
* 1438 17
* 3710 114
= 3746 1151
refl 3745
law 3748
subst 3747 1438 921 3713 3749
= 1 3746
* 3710 1
* 832 67
= 3752 3753
spec 3594 5 3595
spec 3754 17 3755
subst 3751 3745 3730 3756 3749
subst 3732 3745 3739 3750 3757
subst 3732 3739 3733 3744 3758
subst 3732 3733 3674 3738 3759
= 3520 920
refl 3527
law 3762
subst 3761 66 1281 3698 3763
subst 3729 3730 3674 3760 3764
refl 3528
law 3766
subst 3728 3527 3674 3765 3767
subst 3533 3677 3675 3682 3768
subst 3533 3675 3535 3727 3769
subst 3533 3535 3530 3673 3770
mp 3531 3532 3771
intro 3772
mp 3525 3526 3773
intro 3774
mp 3519 1028 3775
intro 3776
gen 3777
mp 560 1028 3778
intro 3779
dne 3780
mp 3510 1028 3781
intro 3782
gen 3783
mp 563 1028 3784
intro 3785
dne 3786
mp 3502 1028 3787
intro 3788
gen 3789
mp 612 1028 3790
intro 3791
dne 3792
intro 3793
intro 3794
gen 3795
gen 3796
gen 3797
gen 3798
mp 619 3494 3799
intro 3800
spec 2397 1 1028
= 589 587
spec 2385 5 1028
+ 129 906
= 1 3805
refl 587
law 3807
subst 3806 587 589 1028 3808
mp 3803 3804 3809
intro 3810
mp 2387 3802 3811
intro 3812
mp 2399 1028 3813
intro 3814
gen 3815
mp 592 1028 3816
intro 3817
dne 3818
mp 2390 1028 3819
intro 3820
gen 3821
mp 595 1028 3822
intro 3823
dne 3824
intro 3825
gen 3826
gen 3827
gen 3828
mp 609 3801 3829
intro 3830
= 3198 3495
imp 3832 86
all 3833
imp 3834 86
imp 3835 86
all 3836
imp 3837 86
= 3383 3503
imp 3839 86
all 3840
imp 3841 86
imp 3842 86
all 3843
imp 3844 86
+ 832 2422
= 3846 3512
imp 3847 86
all 3848
imp 3849 86
imp 3850 86
all 3851
imp 3852 86
* 943 5
+ 882 3854
+ 752 1012
= 3855 3856
imp 3857 86
all 3858
imp 3859 86
imp 3860 86
all 3861
imp 3862 86
* 882 135
+ 832 3864
= 3865 3512
imp 3866 86
all 3867
imp 3868 86
spec 3861 137 1028
* 832 137
+ 752 3871
* 832 25
+ 129 3873
= 3872 3874
spec 3867 25 1028
= 3865 1
+ 752 3536
+ 3878 1532
* 882 129
+ 832 3880
* 882 17
+ 3881 3882
= 3883 1
+ 266 3710
+ 3885 1532
+ 752 2875
+ 3887 3882
= 3888 1
+ 2402 3710
+ 752 3882
+ 3891 2875
= 3892 1
+ 3503 3710
+ 266 2422
+ 3895 2875
= 3896 1
+ 1170 129
+ 3566 3898
* 882 137
+ 266 3900
= 1 3901
= 3901 1
+ 3566 1170
+ 129 3904
* 5 882
* 114 882
+ 3906 3907
+ 266 3908
= 3909 1
+ 129 1170
+ 3566 3911
+ 266 3907
+ 3906 3913
+ 3906 1
= 3914 3915
spec 3680 1170 3681
refl 3912
law 3918
subst 3916 3911 3898 3917 3919
+ 266 3915
+ 3906 3678
= 3921 3922
+ 752 8
+ 752 1
+ 5 3925
= 3924 3926
all 3927
spec 34 129 1028
spec 3928 3566 3929
spec 3923 1170 3930
subst 3910 3912 3899 3920 3931
= 3901 3678
= 3900 1
* 832 42
+ 5 114
* 882 3936
= 3937 1
+ 920 3710
+ 2422 2875
= 3940 1
+ 3566 3710
+ 3906 2875
= 3943 3915
* 1 882
= 968 3945
spec 63 832 1028
spec 3946 17 3947
refl 3942
law 3949
subst 3944 3710 1170 3948 3950
+ 1 2875
= 3940 3952
spec 3946 1 3947
refl 3939
law 3955
subst 3953 920 3566 3954 3956
subst 3941 3942 3904 3951 3957
* 882 8
+ 2422 968
= 3959 3960
* 943 8
+ 3854 1012
= 3962 3963
all 3964
spec 71 832 1028
spec 3965 1 3966
spec 3961 17 3967
subst 3938 3939 3904 3958 3968
= 3900 968
+ 1 114
= 115 3971
spec 15 17 1028
spec 3972 1 3973
refl 3873
law 3975
subst 3970 25 42 3974 3976
subst 3934 3935 3904 3969 3977
refl 3874
law 3979
subst 3933 3873 3904 3978 3980
subst 3903 3905 3899 3932 3981
subst 3902 3874 3899 3982 3980
+ 3566 129
+ 3984 1170
+ 3906 266
+ 3986 3907
= 3987 1
+ 3986 1
= 3989 3922
+ 1189 5
+ 3991 1
+ 1189 8
= 3992 3993
all 3994
spec 23 3566 1028
spec 3995 129 3996
spec 3990 1170 3997
subst 3988 3912 3899 3920 3998
+ 3984 3710
+ 3986 2875
= 4001 3989
refl 4000
law 4003
subst 4002 3710 1170 3948 4004
= 3896 3952
= 3895 1
+ 129 3566
spec 3680 3566 3681
= 3895 3678
refl 3503
law 4011
subst 4010 920 3566 3954 4012
subst 4007 4008 3984 4009 4013
refl 3894
law 4015
subst 4006 3503 3984 4014 4016
subst 3897 4000 3985 4005 4017
subst 3897 3985 3899 3999 4018
subst 3897 3899 3874 3983 4019
= 3892 3952
refl 3890
law 4022
subst 4021 2402 3503 1028 4023
subst 3893 3894 3874 4020 4024
+ 1170 266
+ 969 4026
= 1 3892
+ 969 266
+ 4029 1170
+ 1179 752
+ 4031 3907
= 4032 1
+ 266 1170
+ 969 4034
+ 752 3907
+ 1179 4036
+ 1179 1
= 4037 4038
+ 1 752
= 3925 4040
spec 15 266 1028
spec 4041 1170 4042
refl 4035
law 4044
subst 4039 4034 4026 4043 4045
+ 4031 1
+ 1179 3925
= 4047 4048
* 114 943
+ 4050 5
+ 4051 1
+ 4050 8
= 4052 4053
all 4054
spec 23 969 1028
spec 4055 266 4056
spec 4049 1170 4057
subst 4033 4035 4027 4046 4058
+ 4029 3710
+ 4031 2875
= 4061 4047
refl 4060
law 4063
subst 4062 3710 1170 3948 4064
= 3891 1
+ 266 969
spec 4041 969 4042
= 3891 3925
spec 3946 5 3947
refl 2402
law 4071
subst 4069 1532 969 4070 4072
subst 4066 4067 4029 4068 4073
subst 4021 2402 4029 4074 4023
subst 3893 4060 4030 4065 4075
subst 3893 4030 4027 4059 4076
subst 4028 3890 4027 4077 4023
+ 4026 969
+ 3907 752
+ 4080 1179
= 4081 1
+ 1170 4029
+ 3907 4038
+ 3907 1
+ 1179 4085
= 4084 4086
* 129 943
+ 4088 8
+ 4088 1
+ 5 4090
= 4089 4091
all 4092
spec 34 1170 1028
spec 4093 969 4094
spec 4087 266 4095
+ 1170 4067
+ 752 1179
+ 3907 4098
= 4099 4085
refl 4097
law 4101
subst 4100 4067 4029 4068 4102
+ 4080 1
+ 3907 3925
= 4104 4105
+ 4088 5
+ 4107 1
= 4108 4089
all 4109
spec 23 1170 1028
spec 4110 266 4111
spec 4106 969 4112
subst 4082 4097 4083 4103 4113
subst 4082 4083 4027 4096 4114
+ 4026 1532
+ 4080 3882
= 4117 4104
refl 4116
law 4119
subst 4118 1532 969 4070 4120
+ 1 3882
= 3888 4122
= 3887 1
= 3887 3925
refl 3885
law 4126
subst 4125 3710 1170 3948 4127
subst 4124 4034 4026 4043 4128
refl 3886
law 4130
subst 4123 3885 4026 4129 4131
subst 3889 4116 4079 4121 4132
subst 3889 4079 4027 4115 4133
subst 3889 4027 3890 4078 4134
subst 3889 3890 3874 4025 4135
= 3883 4122
refl 3879
law 4138
subst 4137 3878 3885 1028 4139
subst 3884 3886 3874 4136 4140
+ 3615 752
+ 969 4142
= 1 3883
+ 4142 969
* 129 882
+ 4146 832
+ 4147 1179
= 4148 1
+ 969 752
+ 3615 4150
+ 4146 4038
+ 4146 1
+ 1179 4153
= 4152 4154
* 266 943
+ 4156 8
+ 4156 1
+ 5 4158
= 4157 4159
all 4160
spec 34 3615 1028
spec 4161 969 4162
spec 4155 752 4163
+ 752 969
+ 3615 4165
+ 832 1179
+ 4146 4167
= 4168 4153
+ 832 1
+ 1 832
= 4170 4171
spec 15 752 1028
spec 4172 969 4173
refl 4166
law 4175
subst 4169 4165 4150 4174 4176
+ 4147 1
+ 4146 4170
= 4178 4179
+ 4156 5
+ 4181 1
= 4182 4157
all 4183
spec 23 3615 1028
spec 4184 752 4185
spec 4180 969 4186
subst 4149 4166 4151 4177 4187
subst 4149 4151 4143 4164 4188
+ 4142 1532
+ 4147 3882
= 4191 4178
refl 4190
law 4193
subst 4192 1532 969 4070 4194
= 3881 1
+ 752 3615
spec 4172 3615 4173
= 3881 4170
spec 3946 114 3947
refl 3878
law 4201
subst 4199 3536 3615 4200 4202
subst 4196 4197 4142 4198 4203
subst 4137 3878 4142 4204 4139
subst 3884 4190 4145 4195 4205
subst 3884 4145 4143 4189 4206
subst 4144 3879 4143 4207 4139
+ 969 3615
+ 752 4209
+ 1179 4146
+ 832 4211
= 4212 1
+ 969 4197
+ 832 4146
+ 1179 4215
= 4216 4038
refl 4214
law 4218
subst 4217 4197 4142 4198 4219
+ 832 4038
+ 1179 4170
= 4221 4222
+ 882 8
+ 882 1
+ 5 4225
= 4224 4226
all 4227
spec 34 752 1028
spec 4228 969 4229
spec 4223 3615 4230
subst 4213 4214 4143 4220 4231
= 3865 4170
= 3864 1
* 832 3936
+ 17 129
* 882 4236
= 4237 1
+ 1532 3536
+ 3882 3880
= 4240 1
+ 969 3536
+ 1179 3880
= 4243 4038
refl 4242
law 4245
subst 4244 3536 3615 4200 4246
+ 1 3880
= 4240 4248
refl 4239
law 4250
subst 4249 1532 969 4070 4251
subst 4241 4242 4209 4247 4252
* 882 25
+ 3882 968
= 4254 4255
spec 3965 5 3966
spec 4256 114 4257
subst 4238 4239 4209 4253 4258
= 3864 968
spec 3555 5 3556
refl 3871
law 4262
subst 4260 137 3936 4261 4263
subst 4234 4235 4209 4259 4264
refl 3872
law 4266
subst 4233 3871 4209 4265 4267
subst 3877 4210 4143 4232 4268
subst 3877 4143 3879 4208 4269
subst 3877 3879 3874 4141 4270
mp 3875 3876 4271
intro 4272
mp 3869 3870 4273
intro 4274
mp 3863 1028 4275
intro 4276
gen 4277
mp 3506 1028 4278
intro 4279
dne 4280
mp 3853 1028 4281
intro 4282
gen 4283
mp 3509 1028 4284
intro 4285
dne 4286
mp 3845 1028 4287
intro 4288
gen 4289
mp 560 1028 4290
intro 4291
dne 4292
mp 3838 1028 4293
intro 4294
gen 4295
mp 563 1028 4296
intro 4297
dne 4298
intro 4299
intro 4300
gen 4301
gen 4302
gen 4303
gen 4304
mp 586 3831 4305
intro 4306
+ 114 148
= 588 4308
imp 4309 86
all 4310
imp 4311 86
= 588 148
imp 4313 86
all 4314
imp 4315 86
+ 129 5
= 556 4317
imp 4318 86
all 4319
imp 4320 86
= 556 129
imp 4322 86
all 4323
imp 4324 86
imp 4321 4325
imp 1697 4326
= 860 18
imp 4328 86
all 4329
imp 4330 86
= 860 17
imp 4332 86
all 4333
imp 4334 86
imp 4331 4335
imp 1148 4336
all 4337
spec 540 114 1028
spec 4338 17 4339
spec 4327 150 4340
= 150 150
spec 4314 5 1028
refl 150
law 4344
mp 4342 4343 4345
intro 4346
mp 4316 4341 4347
= 377 542
spec 4310 1 1028
= 303 1
= 1 4308
refl 542
law 4353
subst 4352 542 543 1028 4354
+ 0 303
= 1 4356
= 4356 1
+ 0 1151
spec 3 1151 1028
= 4356 2
refl 543
law 4362
subst 4361 377 1151 1325 4363
subst 4358 4359 1151 4360 4364
subst 4357 543 1151 4365 4363
subst 4351 1151 543 4366 1325
subst 4351 543 542 4355 4367
mp 4349 4350 4368
intro 4369
mp 4312 4348 4370
mp 613 1028 4371
intro 4372
gen 4373
mp 546 1028 4374
intro 4375
dne 4376
mp 381 1028 4377
intro 4378
gen 4379
mp 549 1028 4380
intro 4381
dne 4382
intro 4383
gen 4384
gen 4385
mp 553 4307 4386
intro 4387
+ 5 17
= 377 4389
imp 4390 86
all 4391
imp 4392 86
= 588 18
imp 4394 86
all 4395
imp 4396 86
imp 4397 1691
imp 1967 4398
= 556 18
imp 4400 86
all 4401
imp 4402 86
imp 4403 1697
imp 1119 4404
all 4405
spec 535 17 1028
spec 4406 1 4407
spec 4399 5 4408
mp 531 4409 1028
spec 2674 1 2675
subst 1691 8 13 4411 1028
mp 4393 4410 4412
intro 4413
intro 4414
gen 4415
gen 4416
gen 4417
mp 541 4388 4418
intro 4419
+ 114 17
= 588 4421
imp 4422 86
all 4423
+ 129 114
+ 4425 1
= 4426 129
imp 4427 86
all 4428
imp 4429 86
refl 17
law 4431
subst 449 17 0 1028 4432
spec 94 129 1028
subst 1148 0 17 4433 4434
intro 4435
= 115 0
imp 4437 86
all 4438
imp 4439 86
spec 401 17 1028
+ 114 129
+ 4442 1
+ 0 129
= 4443 4444
imp 4445 86
all 4446
imp 4447 86
+ 4317 1
+ 0 5
= 4449 4450
imp 4451 86
all 4452
imp 4453 86
= 130 0
imp 4455 86
all 4456
imp 4457 86
imp 4454 4458
+ 266 5
+ 4460 1
= 4461 18
imp 4462 86
all 4463
imp 4464 86
= 3678 17
imp 4466 86
all 4467
imp 4468 86
imp 4465 4469
all 4470
spec 168 17 1028
spec 4471 0 4472
spec 4459 114 4473
= 4426 4444
imp 4475 86
all 4476
imp 4477 86
= 4443 4425
imp 4479 86
all 4480
imp 4481 86
+ 129 266
+ 4483 1
+ 266 129
= 4484 4485
imp 4486 86
all 4487
imp 4488 86
+ 4485 1
= 4490 5
imp 4491 86
all 4492
imp 4493 86
= 4484 5
imp 4495 86
all 4496
imp 4497 86
imp 4494 4498
imp 4489 4499
+ 0 114
+ 266 752
+ 4502 1
= 4503 17
imp 4504 86
all 4505
imp 4506 86
= 4503 5
imp 4508 86
all 4509
imp 4510 86
imp 110 4511
imp 4507 4512
all 4513
+ 17 114
spec 127 4515 1028
spec 4514 4421 4516
spec 4500 4501 4517
= 4515 4421
= 4442 1
imp 4520 4498
spec 112 4515 1028
spec 4521 4421 4522
= 1 4425
spec 3555 17 3556
refl 4421
law 4526
subst 4524 4421 4515 4525 4527
mp 4519 4523 4528
mp 4482 4518 4529
= 130 4444
imp 4531 86
all 4532
imp 4533 86
= 4490 266
imp 4535 86
all 4536
imp 4537 86
= 3678 5
imp 4539 86
all 4540
imp 4541 86
imp 4542 4494
imp 4538 4543
+ 752 266
+ 4545 1
= 4546 17
imp 4547 86
all 4548
imp 4549 86
= 4546 5
imp 4551 86
all 4552
imp 4553 86
imp 110 4554
imp 4550 4555
all 4556
spec 127 4421 1028
spec 4557 114 4558
spec 4544 4501 4559
mp 4430 4560 1028
= 114 4501
= 129 1
imp 4563 4542
spec 112 114 1028
spec 4564 4501 4565
= 1 4444
spec 3 114 1028
refl 4501
law 4569
subst 4567 4501 114 4568 4570
mp 4562 4566 4571
mp 4534 4561 4572
mp 4478 4530 4573
mp 4448 4474 4574
mp 4440 4441 4575
mp 233 4436 4576
intro 4577
= 1121 129
imp 4579 86
all 4580
imp 4581 86
= 4426 554
imp 4583 86
all 4584
imp 4585 86
= 4490 1755
imp 4587 86
all 4588
imp 4589 86
+ 1755 1
= 4591 5
imp 4592 86
all 4593
imp 4594 86
imp 4595 4494
imp 4590 4596
spec 4557 588 4558
spec 4597 114 4598
= 4421 588
= 4425 1
imp 4601 4494
spec 112 4421 1028
spec 4602 588 4603
= 1 554
refl 588
law 4606
subst 4605 588 4421 1028 4607
mp 4600 4604 4608
mp 4586 4599 4609
= 907 129
imp 4611 86
all 4612
imp 4613 86
= 1121 906
imp 4615 86
all 4616
imp 4617 86
* 752 114
= 4591 4619
imp 4620 86
all 4621
imp 4622 86
+ 4619 1
= 4624 5
imp 4625 86
all 4626
imp 4627 86
imp 4628 4595
imp 4623 4629
+ 3536 1
= 4631 17
imp 4632 86
all 4633
imp 4634 86
= 4631 5
imp 4636 86
all 4637
imp 4638 86
imp 110 4639
imp 4635 4640
all 4641
spec 127 588 1028
spec 4642 303 4643
spec 4630 114 4644
= 3678 266
imp 4646 86
all 4647
imp 4648 86
= 3925 752
imp 4650 86
all 4651
imp 4652 86
= 4591 1438
imp 4654 86
all 4655
imp 4656 86
imp 110 4657
imp 4653 4658
= 4170 832
imp 4660 86
all 4661
imp 4662 86
+ 3710 1
= 4664 1532
imp 4665 86
all 4666
imp 4667 86
imp 110 4668
imp 4663 4669
all 4670
= 4225 114
imp 4672 86
all 4673
imp 4674 86
+ 3882 1
= 4676 150
imp 4677 86
all 4678
imp 4679 86
imp 110 4680
imp 4675 4681
all 4682
all 4683
spec 159 129 1028
spec 4684 129 4685
spec 4671 1 4686
spec 4659 5 4687
spec 99 129 1028
mp 4649 4688 4689
imp 123 86
= 8 114
imp 4692 86
all 4693
imp 4694 86
imp 4691 4695
spec 208 5 1028
spec 4696 1 4697
mp 202 4698 1028
mp 206 4690 4699
mp 4618 4645 4700
= 303 114
= 906 1
imp 4703 4628
spec 112 303 1028
spec 4704 114 4705
mp 4702 4706 1028
mp 4614 4701 4707
mp 4582 4610 4708
mp 4430 4578 4709
mp 1971 1028 4710
intro 4711
= 860 129
imp 4713 86
all 4714
imp 4715 86
spec 4714 1 1028
= 2383 4425
+ 1 1438
= 4719 3554
= 1438 129
imp 4720 4721
+ 1 3710
= 4723 13
= 3710 5
imp 4724 4725
all 4726
spec 46 556 1028
spec 4727 114 4728
spec 4722 129 4729
= 3198 1
+ 906 556
+ 4619 1438
= 4733 1
* 266 25
* 752 137
= 4736 1
= 4736 860
refl 4735
law 4739
subst 4738 25 5 1028 4740
subst 4737 554 4425 1028 4741
= 1 4736
* 752 115
+ 4619 860
= 4744 4745
* 832 8
+ 1532 920
= 4747 4748
all 4749
spec 71 266 1028
spec 4750 17 4751
spec 4746 1 4752
subst 4743 4735 4732 4753 4740
subst 4734 4735 4425 4742 4754
= 3198 4719
= 1 4619
refl 906
law 4758
subst 4757 906 129 1028 4759
refl 2383
law 4761
subst 4756 129 906 4760 4762
subst 4731 4732 4425 4755 4763
mp 4718 4730 4764
mp 1968 4717 4765
intro 4766
mp 4716 1028 4767
intro 4768
gen 4769
mp 109 1028 4770
intro 4771
dne 4772
mp 1971 1028 4773
intro 4774
mp 202 4712 4775
intro 4776
dne 4777
mp 1971 1028 4778
intro 4779
gen 4780
mp 4424 1028 4781
intro 4782
dne 4783
mp 1967 1028 4784
intro 4785
gen 4786
mp 380 1028 4787
intro 4788
dne 4789
intro 4790
intro 4791
gen 4792
gen 4793
gen 4794
mp 536 4420 4795
intro 4796
mp 507 1028 1028
intro 4798
intro 4799
mp 509 1028 4800
intro 4801
dne 4802
mp 406 1028 1028
intro 4804
intro 4805
mp 506 4803 4806
intro 4807
dne 4808
mp 406 1028 4809
mp 509 1028 3249
intro 4811
dne 4812
mp 497 1028 4813
imp 501 497
imp 626 4815
= 67 114
imp 4817 86
all 4818
imp 4819 86
all 4816
imp 4821 86
imp 4820 4822
imp 4823 86
imp 4824 86
imp 3266 4825
mp 4824 1028 1028
intro 4827
intro 4828
mp 4826 1028 4829
intro 4830
dne 4831
mp 4821 1028 1028
intro 4833
intro 4834
mp 4823 4832 4835
intro 4836
dne 4837
spec 4816 1 4838
mp 501 4839 1028
mp 497 4840 1028
intro 4841
intro 4842
gen 4843
mp 513 4814 4844
intro 4845
mp 516 4810 4846
intro 4847
intro 4848
gen 4849
gen 4850
gen 4851
mp 523 4797 4852
intro 4853
+ 17 51
+ 4855 1
+ 5 51
= 4856 4857
imp 4858 86
all 4859
imp 4860 86
= 4449 18
imp 4862 86
all 4863
imp 4864 86
= 130 17
imp 4866 86
all 4867
imp 4868 86
imp 4865 4869
all 4870
spec 168 5 1028
spec 4871 1 4872
spec 166 51 4873
= 171 4857
imp 4875 86
all 4876
imp 4877 86
= 4856 170
imp 4879 86
all 4880
imp 4881 86
+ 114 51
+ 4883 1
= 4884 287
imp 4885 86
all 4886
imp 4887 86
= 4884 5
imp 4889 86
all 4890
imp 4891 86
imp 2158 4892
imp 4888 4893
+ 1 51
+ 129 51
+ 4896 1
= 4897 17
imp 4898 86
all 4899
imp 4900 86
= 4897 5
imp 4902 86
all 4903
imp 4904 86
imp 110 4905
imp 4901 4906
all 4907
spec 127 4857 1028
spec 4908 6 4909
spec 4894 4895 4910
= 4857 6
= 4855 1
imp 4913 4892
spec 112 4857 1028
spec 4914 6 4915
+ 51 5
= 1 170
= 170 1
spec 2674 51 2675
= 1 4855
s 3471
+ 17 0
s 4923
= 4924 195
refl 4922
law 4926
subst 4925 3471 5 3473 4927
addS 5 0
law 4929
subst 4913 4922 6 4928 4930
refl 4857
law 4932
subst 4921 4857 6 4931 4933
subst 4919 4857 4917 4920 4934
refl 6
law 4936
subst 4918 6 4917 4935 4937
subst 4913 4917 6 4938 4920
mp 4912 4916 4939
mp 4882 4911 4940
= 7 4857
imp 4942 86
all 4943
imp 4944 86
= 288 170
imp 4946 86
all 4947
imp 4948 86
imp 188 2158
imp 4949 4950
= 265 17
imp 4952 86
all 4953
imp 4954 86
= 265 5
imp 4956 86
all 4957
imp 4958 86
imp 110 4959
imp 4955 4960
all 4961
spec 127 6 1028
spec 4962 195 4963
spec 4951 4895 4964
mp 175 4965 1028
= 195 4895
= 6 1
imp 4968 188
spec 112 195 1028
spec 4969 4895 4970
= 1 4857
spec 15 1 1028
spec 14 51 4973
refl 4895
law 4975
subst 4972 4895 250 4974 4976
= 4857 1
+ 1 0
s 4979
= 4922 195
add0 1
law 4982
refl 4980
law 4984
subst 4981 4979 1 4983 4985
addS 1 0
law 4987
subst 4978 4980 195 4986 4988
subst 4972 4895 195 4989 4976
subst 4968 4895 250 4974 4990
subst 4968 250 4895 4977 4991
mp 4967 4971 4992
mp 4945 4966 4993
mp 4878 4941 4994
mp 4861 4874 4995
intro 4996
gen 4997
gen 4998
mp 493 4854 4999
intro 5000
imp 462 86
all 5002
imp 5003 86
imp 2600 86
all 5005
imp 5006 86
spec 5005 1 1028
imp 336 2600
imp 308 2626
all 5010
imp 2720 2653
all 5012
all 5013
spec 466 114 1028
spec 5014 17 5015
spec 5011 5 5016
spec 5009 1 5017
mp 371 5018 1028
mp 462 5008 5019
intro 5020
mp 5007 1028 5021
intro 5022
gen 5023
mp 441 1028 5024
intro 5025
dne 5026
mp 5004 1028 5027
intro 5028
gen 5029
mp 444 3017 5030
intro 5031
dne 5032
mp 488 1028 5033
intro 5034
= 5 5
imp 193 5036
+ 56 17
= 5038 17
imp 5039 86
all 5040
imp 5041 86
imp 5042 86
imp 188 5043
imp 5044 86
imp 254 5045
imp 5046 86
imp 5037 5047
imp 5048 86
spec 486 5 1028
intro 1839
mp 5037 1028 5051
mp 5046 5052 3085
intro 5053
mp 5049 5050 5054
intro 5055
mp 488 1028 5056
intro 5057
mp 194 5035 5058
intro 5059
dne 5060
gen 5061
gen 5062
mp 490 5001 5063
intro 5064
spec 3075 17 3076
= 250 170
imp 5067 86
all 5068
imp 5069 86
imp 188 254
imp 5070 5071
imp 110 254
imp 473 5073
all 5074
spec 127 51 1028
spec 5075 195 5076
spec 5072 17 5077
imp 104 420
spec 177 0 1028
spec 5079 1 5080
mp 104 5081 3011
mp 420 5078 5082
mp 370 1028 2194
intro 5084
dne 5085
mp 366 5083 5086
mp 327 5066 5087
mp 2171 5088 4433
intro 5089
dne 5090
intro 5091
mp 450 1028 5092
mp 366 1028 5086
spec 453 5 1028
mp 370 1028 2735
intro 5096
dne 5097
mp 368 5095 5098
intro 5099
mp 455 5094 5100
intro 5101
intro 5102
mp 459 5093 5103
intro 5104
intro 5105
gen 5106
gen 5107
gen 5108
gen 5109
mp 467 5065 5110
intro 5111
spec 255 1 1028
mp 254 5113 1028
imp 352 86
all 5115
imp 5116 86
imp 2516 86
all 5118
imp 5119 86
subst 468 5 195 1028 1839
= 7 170
imp 5122 86
all 5123
imp 5124 86
* 170 1
+ 5126 5
= 5127 129
imp 5128 86
all 5129
imp 5130 86
imp 5131 86
imp 5125 5132
imp 5133 86
imp 5134 86
all 5135
spec 438 1 1028
spec 437 17 5137
* 287 5
+ 5139 1
= 5140 266
imp 5141 86
imp 2138 5142
imp 5143 86
imp 5144 86
all 5145
imp 5146 86
imp 5147 86
all 5148
imp 5149 86
= 7 267
imp 5151 86
all 5152
imp 5153 86
+ 272 1
= 5155 752
imp 5156 86
imp 5154 5157
imp 5158 86
imp 5159 86
all 5160
imp 5161 86
imp 5162 86
all 5163
imp 5164 86
spec 5163 1 1028
= 171 287
imp 5167 86
all 5168
imp 5169 86
imp 5170 5129
imp 5171 86
spec 5145 5 1028
mp 5170 1028 1028
mp 5128 5174 1028
intro 5175
mp 5172 5173 5176
intro 5177
mp 5147 5166 5178
intro 5179
mp 5165 1028 5180
intro 5181
gen 5182
mp 5130 1028 5183
intro 5184
dne 5185
intro 5186
mp 5131 1028 1028
intro 5188
intro 5189
mp 5133 1028 5190
intro 5191
dne 5192
mp 5131 5187 5193
intro 5194
mp 5125 1028 1028
intro 5196
intro 5197
mp 5133 1028 5198
intro 5199
dne 5200
mp 5125 5195 5201
intro 5202
mp 5134 5203 1028
mp 5150 1028 5204
intro 5205
gen 5206
mp 5136 5138 5207
intro 5208
dne 5209
subst 5120 195 5 5121 5210
mp 5117 1028 5211
intro 5212
gen 5213
mp 198 5114 5214
intro 5215
dne 5216
intro 5217
gen 5218
gen 5219
mp 448 5112 5220
intro 5221
= 427 170
imp 5223 86
all 5224
imp 5225 86
imp 5226 86
imp 425 5227
imp 5228 86
imp 5229 86
all 5230
imp 5231 86
imp 437 5232
all 5233
= 5127 0
imp 5235 86
all 5236
imp 5237 86
imp 5238 86
imp 5125 5239
imp 5240 86
imp 5241 86
all 5242
imp 5243 86
ind 437
+ 55 0
= 5246 0
imp 5247 86
all 5248
imp 5249 86
imp 5250 86
imp 420 5251
imp 5252 86
spec 5242 0 1028
spec 420 1 1028
mp 420 1028 5255
* 195 0
+ 5257 0
= 5258 0
spec 5248 0 1028
* 6 0
+ 5261 0
= 5262 1
mul0 195
law 5264
add0 5257
law 5266
subst 5263 5257 0 5265 5267
mp 5259 5260 5268
intro 5269
mp 5250 5256 5270
intro 5271
mp 5253 5254 5272
intro 5273
mp 5244 5245 5274
+ 275 5
= 5276 287
imp 5277 86
all 5278
imp 5279 86
imp 5280 86
imp 2138 5281
imp 5282 86
imp 5283 86
all 5284
imp 5285 86
mp 431 1028 1028
intro 5287
intro 5288
mp 433 1028 5289
intro 5290
dne 5291
* 267 1
+ 5293 5
= 5294 264
imp 5295 86
all 5296
imp 5297 86
imp 5298 86
imp 5154 5299
imp 5300 86
imp 5301 86
all 5302
imp 5303 86
= 6 287
imp 5305 86
s 170
+ 5307 1
= 5308 264
imp 5309 86
all 5310
imp 5311 86
+ 275 170
= 5313 287
imp 5314 86
all 5315
imp 5316 86
imp 5317 86
imp 5312 5318
imp 5319 86
spec 5302 6 1028
= 171 264
imp 5322 86
all 5323
imp 5324 86
imp 4919 86
s 287
+ 5327 1
= 5328 5
imp 5329 86
all 5330
imp 5331 86
imp 5326 5332
imp 2158 5333
spec 212 6 1028
spec 5334 287 5335
mp 5325 5336 1028
mp 5306 5337 1028
mp 5312 1028 5338
+ 426 6
= 5340 170
spec 5315 1 1028
+ 272 170
= 5343 1
s 427
+ 272 17
s 5346
= 5347 195
refl 5345
law 5349
subst 5348 427 17 1028 5350
addS 426 5
law 5352
subst 5344 5345 170 5351 5353
mp 5341 5342 5354
intro 5355
mp 5317 5339 5356
intro 5357
mp 5320 5321 5358
intro 5359
mp 5304 1028 5360
intro 5361
= 250 264
imp 5363 86
all 5364
imp 5365 86
+ 275 0
= 5367 287
imp 5368 86
all 5369
imp 5370 86
imp 5371 86
imp 5366 5372
imp 5373 86
spec 5302 0 1028
spec 420 114 1028
mp 5366 1028 5376
* 287 195
+ 5378 0
= 5379 170
spec 5369 195 1028
* 264 6
+ 5382 0
= 5383 1
+ 426 287
+ 272 264
= 5386 1
+ 61 1
+ 61 170
= 5388 5389
= 1 264
subst 4918 6 287 1028 4937
refl 287
law 5393
subst 5391 287 6 5392 5394
+ 55 6
refl 5396
law 5397
subst 5390 6 287 5395 5398
subst 5387 5340 170 5354 5399
mulS 287 1
law 5401
add0 5378
law 5403
subst 5384 5378 5385 5402 5404
subst 5384 5385 170 5400 5405
mp 5380 5381 5406
intro 5407
mp 5371 5377 5408
intro 5409
mp 5374 5375 5410
intro 5411
mp 5304 1028 5412
intro 5413
mp 5306 5362 5414
intro 5415
dne 5416
mp 5304 1028 5417
intro 5418
gen 5419
mp 430 5292 5420
intro 5421
dne 5422
intro 5423
mp 425 1028 1028
intro 5425
intro 5426
mp 433 1028 5427
intro 5428
dne 5429
mp 425 5424 5430
mp 5286 1028 5431
intro 5432
gen 5433
mp 436 1028 5434
intro 5435
dne 5436
intro 5437
gen 5438
mp 5234 5275 5439
gen 5440
mp 439 5222 5441
intro 5442
gen 5082
mp 421 5443 5444
intro 5445
mp 94 1028 1846
spec 89 1 1028
mp 89 1028 5448
intro 1028
intro 5450
gen 5451
mp 409 5449 5452
intro 5453
mp 412 5447 5454
intro 5455
gen 5456
mp 416 5446 5457
intro 5458
spec 216 1 1028
spec 215 0 5460
mp 400 5461 1028
mp 104 5462 3011
intro 5463
gen 5464
mp 402 5459 5465
intro 5466
= 150 17
= 148 1
= 148 588
= 304 114
imp 5471 86
imp 302 5472
imp 5473 86
imp 5474 86
all 5475
imp 5476 86
imp 691 5477
imp 5478 86
imp 1102 5479
imp 5480 86
= 149 114
imp 5482 86
imp 302 5483
imp 5484 86
imp 5485 86
all 5486
imp 5487 86
imp 691 5488
imp 5489 86
imp 2576 5490
imp 5491 86
imp 896 233
* 266 114
+ 5494 1
= 5495 129
imp 5496 86
imp 905 5497
imp 5498 86
imp 5499 86
all 5500
imp 5501 86
imp 901 5502
imp 5503 86
imp 5493 5504
imp 5505 86
imp 905 4580
imp 5507 86
imp 5508 86
all 5509
imp 5510 86
imp 901 5511
imp 5512 86
imp 1120 5513
imp 5514 86
imp 5515 310
imp 5506 5516
imp 1494 322
= 4591 266
imp 5519 86
imp 1503 5520
imp 5521 86
imp 5522 86
all 5523
imp 5524 86
imp 1499 5525
imp 5526 86
imp 5518 5527
imp 5528 86
= 1504 266
imp 5530 86
imp 1503 5531
imp 5532 86
imp 5533 86
all 5534
imp 5535 86
imp 1499 5536
imp 5537 86
imp 1495 5538
imp 5539 86
imp 5540 106
imp 5529 5541
all 5542
= 332 752
imp 5544 86
imp 331 5545
imp 5546 86
imp 5547 86
all 5548
imp 5549 86
imp 327 5550
imp 5551 86
imp 323 5552
imp 5553 86
= 345 752
imp 5555 86
imp 331 5556
imp 5557 86
imp 5558 86
all 5559
imp 5560 86
imp 327 5561
imp 5562 86
imp 344 5563
imp 5564 86
imp 5565 106
imp 5554 5566
all 5567
all 5568
spec 361 17 1028
spec 5569 114 5570
spec 5543 5 5571
spec 5517 1 5572
mp 5492 5573 1028
+ 377 0
= 5575 17
imp 5576 86
imp 691 5577
imp 5578 86
imp 905 4612
imp 5580 86
imp 5581 86
all 5582
imp 5583 86
imp 901 5584
imp 5585 86
imp 897 5586
imp 5587 86
imp 5474 5588
imp 5508 5529
all 5590
imp 2513 5554
all 5592
all 5593
spec 375 17 1028
spec 5594 114 5595
spec 5591 1 5596
spec 5589 0 5597
= 0 114
imp 5599 86
= 2 129
imp 5601 86
all 5602
imp 5603 86
spec 2180 114 2181
spec 104 114 1028
mp 5604 5605 5606
subst 193 0 114 1028 2186
mp 685 1028 5608
intro 5609
mp 5600 5607 5610
mp 691 1028 5611
+ 303 0
= 5613 1
subst 1791 377 1151 1325 1793
+ 1151 0
add0 1151
law 5617
= 5613 4979
refl 5575
law 5620
subst 5619 377 1151 1325 5621
subst 5614 5616 1151 5618 5622
subst 5614 1151 377 5615 5623
subst 5614 377 17 1028 5624
mp 5576 5612 5625
intro 5626
mp 5579 5598 5627
mp 5481 5574 5628
subst 5470 5 1 5629 4345
subst 5469 377 17 1028 5630
mp 5468 1028 5631
intro 5632
* 0 17
= 5634 1
= 1062 1
= 1062 61
refl 114
law 5638
subst 2470 114 0 1028 5639
subst 5637 0 114 5640 1065
subst 5636 377 17 1028 5641
subst 1063 48 0 1061 1065
subst 5635 0 48 5643 2753
subst 5635 48 17 5642 5644
= 148 1149
subst 5646 114 0 1028 4345
subst 5469 1062 17 5645 5647
mp 5468 1028 5648
intro 5649
mp 859 5633 5650
intro 5651
dne 5652
mp 5468 1028 5653
intro 5654
gen 5655
mp 380 1028 5656
intro 5657
dne 5658
intro 5659
intro 5660
gen 5661
gen 5662
gen 5663
mp 397 5467 5664
intro 5665
mp 323 1028 5092
spec 337 1 1028
mp 371 5668 1028
intro 5669
intro 5670
mp 340 5667 5671
intro 5672
intro 5673
gen 5674
gen 5675
gen 5676
gen 5677
mp 376 5666 5678
intro 5679
mp 327 2780 2190
mp 2584 1028 1028
intro 5682
intro 5683
mp 2586 1028 5684
intro 5685
dne 5686
mp 691 5687 5611
= 114 17
imp 5689 189
= 5495 752
imp 5691 86
imp 905 5692
imp 5693 86
= 129 114
imp 5695 311
imp 5696 86
imp 5694 5697
imp 2819 5698
spec 2849 17 2912
spec 5699 1 5700
mp 2810 5701 1028
mp 2580 5702 1028
mp 5689 1028 1028
intro 5704
intro 5705
mp 5690 5703 5706
intro 5707
dne 5708
intro 5709
mp 2577 1028 1028
intro 5711
intro 5712
mp 2579 1028 5713
intro 5714
dne 5715
mp 2577 5710 5716
intro 5717
mp 302 1028 1028
intro 5719
intro 5720
mp 2579 1028 5721
intro 5722
dne 5723
mp 302 5718 5724
intro 5725
mp 2580 5726 1028
mp 5689 1028 5727
intro 5728
gen 5729
mp 2582 5688 5730
intro 5731
dne 5732
intro 5733
mp 333 5734 2970
intro 5735
mp 331 5736 2978
intro 5737
mp 336 5738 1028
mp 37 1028 5739
intro 5740
gen 5741
mp 338 5681 5742
intro 5743
dne 5744
mp 106 1028 5745
intro 5746
mp 344 1028 1028
intro 5748
intro 5749
mp 355 1028 5750
intro 5751
dne 5752
mp 233 5753 1028
subst 2096 1 0 5754 3080
mp 323 1028 1028
intro 5756
intro 5757
mp 342 1028 5758
intro 5759
dne 5760
mp 233 5761 1028
subst 310 0 1 5755 5762
mp 106 1028 5763
intro 5764
mp 234 5747 5765
intro 5766
dne 5767
intro 5768
intro 5769
gen 5770
gen 5771
gen 5772
gen 5773
mp 362 5680 5774
intro 5775
= 266 195
imp 5777 86
all 5778
spec 255 129 1028
= 250 287
imp 5781 86
all 5782
imp 5783 86
imp 4959 254
imp 5366 5785
spec 5075 170 5076
spec 5786 129 5787
spec 5079 17 5080
mp 2176 5789 2183
mp 5784 5788 5790
intro 2925
intro 5792
mp 297 1028 5793
intro 5794
dne 5795
mp 292 5791 5796
mp 901 5780 5797
= 129 17
imp 309 86
imp 5799 5800
imp 5801 86
= 265 6
imp 5803 86
all 5804
imp 5805 86
* 195 129
+ 5807 114
= 5808 752
imp 5809 86
imp 5806 5810
imp 5811 86
* 195 17
+ 5813 5
= 5814 752
imp 5815 86
imp 175 5816
imp 5817 86
= 115 266
imp 5819 86
all 5820
imp 5821 86
= 3678 114
imp 5823 86
all 5824
imp 5825 86
= 3925 5
imp 5827 86
all 5828
imp 5829 86
= 8 752
imp 5831 86
all 5832
imp 5833 86
= 266 1
imp 5834 5835
imp 5830 5836
spec 216 129 1028
spec 5837 17 5838
* 6 114
+ 5840 17
= 5841 832
+ 55 129
= 5843 832
imp 5844 2121
imp 5842 5845
imp 4949 5846
= 265 287
imp 5848 86
all 5849
imp 5850 86
* 170 5
+ 5852 114
= 5853 882
+ 5126 266
= 5855 882
imp 5856 206
imp 5854 5857
imp 5851 5858
all 5859
+ 267 1
= 5861 264
imp 5862 86
all 5863
imp 5864 86
+ 5139 129
= 5866 943
+ 426 17
= 5868 943
imp 5869 206
imp 5867 5870
imp 5865 5871
all 5872
all 5873
= 273 988
= 276 988
imp 5876 206
imp 5875 5877
imp 271 5878
all 5879
all 5880
all 5881
v n11
= 273 5883
= 276 5883
imp 5885 206
imp 5884 5886
imp 271 5887
all 5888
all 5889
all 5890
all 5891
spec 285 752 1028
spec 5892 1 5893
spec 5882 5 5894
spec 5874 114 5895
spec 5860 17 5896
spec 5847 129 5897
mp 175 5898 1028
mp 5815 5899 1028
mp 5809 5900 1028
mp 5826 5839 5901
= 5861 170
imp 5903 86
all 5904
imp 5905 86
* 6 266
+ 5907 129
= 5908 832
+ 55 17
= 5910 832
imp 5911 5834
imp 5909 5912
imp 5906 5913
s 752
+ 5915 1
= 5916 287
imp 5917 86
all 5918
imp 5919 86
+ 5852 266
= 5921 882
+ 5126 114
= 5923 882
imp 5924 206
imp 5922 5925
imp 5920 5926
all 5927
s 832
+ 5929 1
= 5930 264
imp 5931 86
all 5932
imp 5933 86
+ 5139 752
= 5935 943
imp 5936 5870
imp 5934 5937
all 5938
all 5939
spec 5882 114 5894
spec 5940 5 5941
spec 5928 129 5942
spec 5914 17 5943
mp 5806 5944 1028
mp 5809 5945 1028
mp 5815 5946 1028
mp 5822 5902 5947
mp 5799 1028 5948
+ 5807 5
= 5808 5950
= 3554 42
imp 5952 5799
= 3679 13
imp 5954 2843
all 5955
spec 46 114 1028
spec 5956 5 5957
spec 5953 5807 5958
= 5908 1
= 832 1
= 5841 5910
refl 129
law 5963
subst 2614 129 17 5948 5964
refl 5814
law 5966
subst 5962 17 129 5965 5967
= 1 5841
subst 5969 5814 752 1028 5967
subst 5961 5814 5950 5968 5970
subst 5960 752 5950 5971 1028
mp 5951 5959 5972
mp 309 5949 5973
intro 5974
intro 5975
mp 5815 1028 1028
intro 5977
intro 5978
mp 5817 1028 5979
intro 5980
dne 5981
mp 5815 5976 5982
intro 5983
mp 175 1028 1028
intro 5985
intro 5986
mp 5817 1028 5987
intro 5988
dne 5989
mp 175 5984 5990
intro 5991
+ 1151 17
= 5993 832
imp 5994 86
imp 2158 5995
imp 5996 86
subst 5997 266 195 1028 1028
mp 5818 5992 5998
intro 5999
mp 5809 1028 1028
intro 6001
intro 6002
mp 5811 1028 6003
intro 6004
dne 6005
mp 5809 6000 6006
intro 6007
mp 5806 1028 1028
intro 6009
intro 6010
mp 5811 1028 6011
intro 6012
dne 6013
mp 5806 6008 6014
intro 6015
= 5861 5
imp 6017 86
all 6018
imp 6019 86
+ 1208 129
= 6021 832
imp 6022 86
imp 6020 6023
imp 6024 86
subst 6025 266 195 1028 1028
mp 5812 6016 6026
mp 5802 1028 6027
intro 6028
gen 6029
mp 5779 5798 6030
intro 6031
dne 6032
intro 6033
intro 6034
gen 6035
gen 6036
gen 6037
gen 6038
gen 6039
gen 6040
mp 321 5776 6041
intro 6042
* 267 17
+ 6044 129
s 6045
+ 6046 1
= 6047 6045
imp 6048 86
all 6049
imp 6050 86
spec 183 273 1028
* 267 5
+ 6053 114
+ 6054 1
= 6055 6045
imp 6056 86
all 6057
imp 6058 86
= 6047 6054
imp 6060 86
all 6061
imp 6062 86
* 5915 114
+ 6064 266
s 6065
+ 6066 1
* 5915 17
+ 6068 129
= 6067 6069
imp 6070 86
all 6071
imp 6072 86
+ 6069 1
= 6074 5
imp 6075 86
all 6076
imp 6077 86
= 6067 5
imp 6079 86
all 6080
imp 6081 86
imp 6078 6082
imp 6073 6083
* 5929 129
+ 6085 752
s 6086
+ 6087 1
= 6088 17
imp 6089 86
all 6090
imp 6091 86
= 6088 5
imp 6093 86
all 6094
imp 6095 86
imp 110 6096
imp 6092 6097
all 6098
s 273
spec 127 6100 1028
spec 6099 276 6101
spec 6084 273 6102
+ 6044 267
+ 6104 1
= 6105 6054
imp 6106 86
all 6107
imp 6108 86
= 6047 6104
imp 6110 86
all 6111
imp 6112 86
+ 6064 5915
= 6067 6114
imp 6115 86
all 6116
imp 6117 86
+ 6114 1
= 6119 5
imp 6120 86
all 6121
imp 6122 86
imp 6123 6082
imp 6118 6124
spec 6099 5386 6101
spec 6125 276 6126
+ 6044 264
+ 6128 1
= 6129 6104
imp 6130 86
all 6131
imp 6132 86
= 6047 6128
imp 6134 86
all 6135
imp 6136 86
+ 6064 267
= 6067 6138
imp 6139 86
all 6140
imp 6141 86
+ 6138 1
= 6143 5
imp 6144 86
all 6145
imp 6146 86
imp 6147 6082
imp 6142 6148
+ 272 287
spec 6099 6150 6101
spec 6149 5386 6151
= 6100 6150
= 6046 1
imp 6154 6082
spec 112 6100 1028
spec 6155 6150 6156
= 1 6128
addS 272 114
law 6159
refl 6150
law 6161
subst 6158 6150 6100 6160 6162
mp 6153 6157 6163
mp 6137 6152 6164
+ 6044 1
= 6166 6044
imp 6167 86
all 6168
imp 6169 86
+ 6064 1
= 6171 6064
imp 6172 86
all 6173
imp 6174 86
+ 6064 5
= 6143 6176
imp 6177 86
all 6178
imp 6179 86
imp 6020 6180
imp 6175 6181
+ 6085 1
= 6183 6085
imp 6184 86
all 6185
imp 6186 86
+ 6085 17
+ 6188 1
+ 6085 5
= 6189 6190
imp 6191 86
all 6192
imp 6193 86
imp 110 6194
imp 6187 6195
all 6196
s 882
* 6198 266
+ 6199 1
= 6200 114
imp 6201 86
all 6202
imp 6203 86
+ 6199 17
+ 6205 1
= 6206 137
imp 6207 86
all 6208
imp 6209 86
imp 110 6210
imp 6204 6211
all 6212
all 6213
spec 146 272 1028
spec 6214 272 6215
spec 6197 287 6216
spec 6182 264 6217
spec 99 272 1028
mp 6170 6218 6219
mp 271 6220 1028
mp 6133 6165 6221
mp 6113 6127 6222
+ 6053 1
= 6224 6054
imp 6225 86
all 6226
imp 6227 86
= 6105 6053
imp 6229 86
all 6230
imp 6231 86
= 6119 6068
imp 6233 86
all 6234
imp 6235 86
+ 6068 1
= 6237 5
imp 6238 86
all 6239
imp 6240 86
imp 6241 6123
imp 6236 6242
+ 6085 5929
+ 6244 1
= 6245 17
imp 6246 86
all 6247
imp 6248 86
= 6245 5
imp 6250 86
all 6251
imp 6252 86
imp 110 6253
imp 6249 6254
all 6255
spec 127 5386 1028
spec 6256 275 6257
spec 6243 276 6258
* 267 170
+ 6260 1
= 6261 6053
imp 6262 86
all 6263
imp 6264 86
= 6105 6260
imp 6266 86
all 6267
imp 6268 86
* 5915 287
= 6119 6270
imp 6271 86
all 6272
imp 6273 86
+ 6270 1
= 6275 5
imp 6276 86
all 6277
imp 6278 86
imp 6279 6123
imp 6274 6280
spec 6256 5382 6257
spec 6281 275 6282
= 5386 5382
= 6104 1
imp 6285 6123
spec 112 5386 1028
spec 6286 5382 6287
= 1 6260
mulS 264 5
law 6290
refl 5382
law 6292
subst 6289 5382 5386 6291 6293
mp 6284 6288 6294
mp 6269 6283 6295
= 5861 267
imp 6297 86
all 6298
imp 6299 86
= 5916 5915
imp 6301 86
all 6302
imp 6303 86
* 5915 5
= 6275 6305
imp 6306 86
all 6307
imp 6308 86
imp 2158 6309
imp 6304 6310
= 5930 5929
imp 6312 86
all 6313
imp 6314 86
* 5929 17
+ 6316 1
* 5929 5
= 6317 6318
imp 6319 86
all 6320
imp 6321 86
imp 110 6322
imp 6315 6323
all 6324
+ 6198 1
= 6326 114
imp 6327 86
all 6328
imp 6329 86
* 6198 17
+ 6331 1
= 6332 150
imp 6333 86
all 6334
imp 6335 86
imp 110 6336
imp 6330 6337
all 6338
all 6339
spec 159 264 1028
spec 6340 264 6341
spec 6325 6 6342
spec 6311 1 6343
spec 99 264 1028
mp 6300 6344 6345
mp 188 6346 1028
mp 6265 6296 6347
mp 6232 6259 6348
= 276 276
spec 6226 17 1028
refl 276
law 6352
mp 6350 6351 6353
intro 6354
mp 6228 6349 6355
mp 6109 6223 6356
mp 6063 6103 6357
= 276 273
= 6054 1
imp 6360 6078
spec 112 276 1028
spec 6361 273 6362
= 1 6045
refl 273
law 6365
subst 6364 273 266 1028 6366
subst 6360 266 273 6367 1028
mp 6359 6363 6368
mp 6059 6358 6369
mp 6051 6052 6370
intro 6371
imp 206 86
spec 262 1 1028
spec 261 5 6374
mp 6373 6375 1028
mp 188 6372 6376
intro 6377
dne 6378
intro 6379
intro 6380
intro 6381
gen 6382
gen 6383
gen 6384
gen 6385
gen 6386
gen 6387
mp 286 6043 6388
intro 6389
imp 2096 86
spec 212 1 1028
spec 211 5 6392
mp 206 6393 4699
imp 310 123
spec 112 5 1028
spec 6395 1 6396
subst 2096 1 5 1028 3080
mp 106 6397 6398
mp 110 1028 6399
intro 6400
mp 6391 6394 6401
intro 6402
gen 6403
gen 6404
mp 263 6390 6405
intro 6406
spec 200 1 1028
mp 194 6408 3083
intro 6409
gen 6410
mp 256 6407 6411
intro 6412
spec 379 1 1028
= 129 195
imp 6415 86
all 6416
spec 200 114 1028
mp 859 6418 1028
* 150 195
= 6420 222
* 148 195
* 114 195
= 6422 6423
= 148 114
imp 6424 6425
* 5494 195
= 6427 223
= 5494 5
imp 6428 6429
all 6430
spec 231 150 1028
spec 6431 17 6432
spec 6426 1 6433
= 1386 377
= 1380 1
* 1248 17
= 6437 1
spec 1209 17 1210
subst 6438 148 771 6439 1028
= 1 6437
* 1276 17
= 6442 1
* 129 906
= 6444 588
refl 1931
law 6446
subst 6445 303 800 1421 6447
spec 1454 5 1455
subst 6443 1931 1371 6448 6449
subst 6443 1371 1267 1393 6450
= 6437 1149
refl 1868
law 6453
subst 6452 293 1266 1467 6454
subst 6438 1907 1267 6451 6455
subst 6441 1868 1267 6456 6454
subst 6436 1377 1267 1378 1384
subst 6436 1267 1868 6457 6458
subst 6436 1868 771 6440 6459
subst 6435 129 195 1028 6460
mp 6421 6434 6461
mp 5468 1028 6462
intro 6463
gen 6464
mp 6417 6419 6465
intro 6466
dne 6467
mp 241 6414 6468
intro 6469
mp 381 1028 6470
intro 6471
gen 6472
mp 239 1028 6473
intro 6474
dne 6475
intro 6476
intro 6477
gen 6478
gen 6479
gen 6480
mp 249 6413 6481
intro 6482
imp 119 86
= 223 222
= 115 129
imp 6486 86
all 6487
imp 6488 86
= 222 6423
imp 6490 2214
imp 6489 6491
= 6423 223
imp 6493 309
imp 4869 6494
all 6495
spec 228 5 1028
spec 6496 17 6497
spec 6492 1 6498
imp 2148 86
imp 6500 2121
spec 208 17 1028
spec 6501 5 6502
mp 6484 6503 1028
mp 725 6499 6504
* 114 6
= 1 6506
refl 222
law 6508
subst 6507 222 223 1028 6509
mp 6485 6505 6510
subst 468 5 17 6511 1839
mp 37 1028 6512
intro 6513
= 6423 222
imp 6515 5689
imp 134 6516
* 129 195
= 6518 223
imp 6519 2824
imp 4469 6520
all 6521
spec 228 17 1028
spec 6522 5 6523
spec 6517 1 6524
mp 119 6525 1028
mp 224 6526 1028
mp 37 1028 6527
intro 6528
mp 6484 6514 6529
intro 6530
dne 6531
intro 6532
gen 6533
gen 6534
gen 6535
mp 232 6483 6536
intro 6537
* 1 6
= 6539 0
= 129 130
+ 129 0
= 1 6542
refl 2547
law 6544
subst 6543 2547 114 2549 6545
subst 6541 0 1 3081 6546
subst 4563 115 17 1028 6547
intro 6548
= 5388 0
+ 1281 1
= 6551 0
imp 6552 193
spec 220 61 1028
spec 6553 1 6554
+ 1281 5
= 6556 1
* 5 170
= 1 6558
mulS 1 5
law 6560
refl 6539
law 6562
subst 6559 6539 5388 6561 6563
subst 6557 6539 0 1028 6564
mp 6550 6555 6565
mp 193 6549 6566
intro 6567
+ 6506 6539
+ 6506 0
= 6569 6570
+ 1 6558
= 6572 4979
= 6558 0
imp 6573 6574
* 17 287
+ 1 6576
= 6577 13
= 6576 5
imp 6578 6579
all 6580
spec 46 6539 1028
spec 6581 0 6582
spec 6575 6506 6583
* 129 170
+ 6585 6558
= 6586 1
* 115 6
* 4317 170
= 6589 1
* 17 6
* 114 170
= 6592 1
+ 6585 0
= 1 6594
add0 6506
law 6596
refl 6570
law 6598
subst 6595 6570 6506 6597 6599
= 1 6585
refl 6506
law 6602
subst 6601 6506 6591 1028 6603
subst 6593 6506 6570 6600 6604
* 1 170
= 6589 6606
refl 6588
law 6608
subst 6607 115 17 1028 6609
subst 6590 6591 6570 6605 6610
+ 1270 114
+ 61 6612
+ 1 6613
= 1 6589
* 3971 4917
+ 5 129
+ 51 17
* 6617 6618
= 6619 1
+ 1 61
+ 6621 6612
+ 5 1281
+ 6623 1
+ 5 6551
= 6624 6625
spec 23 1 1028
spec 22 61 6627
spec 6626 6612 6628
* 1 4917
* 114 4917
+ 6630 6631
* 5 6618
* 129 6618
+ 6633 6634
= 6635 1
+ 6621 6631
+ 6623 6634
= 6638 6624
= 6634 1
+ 114 1270
spec 3555 1270 3556
* 114 51
+ 6643 150
* 129 51
+ 6645 148
= 6646 1
+ 114 150
+ 129 148
= 6649 130
refl 6648
law 6651
subst 6650 150 1270 1358 6652
+ 1 148
= 6646 6654
spec 53 114 1028
refl 6644
law 6657
subst 6655 6643 114 6656 6658
subst 6647 6648 6641 6653 6659
* 129 250
+ 6645 588
= 6661 6662
* 266 8
+ 554 556
= 6664 6665
all 6666
spec 71 114 1028
spec 6667 51 6668
spec 6663 5 6669
subst 6640 6644 6641 6660 6670
subst 6640 6641 6612 6642 6671
refl 6637
law 6673
subst 6639 6631 6612 6672 6674
+ 1 6634
= 6635 6676
= 6633 1
+ 52 61
* 5 51
+ 6680 1281
+ 1 1281
= 6681 6682
spec 53 1 1028
refl 6679
law 6685
subst 6683 52 1 6684 6686
* 5 250
+ 6680 56
= 6688 6689
spec 71 1 1028
spec 70 51 6691
spec 6690 5 6692
subst 6678 6679 6621 6687 6693
refl 6632
law 6695
subst 6677 6630 6621 6694 6696
subst 6636 6637 6622 6675 6697
* 6617 1
+ 56 588
= 6699 6700
spec 77 1 1028
spec 76 114 6702
spec 6701 4917 6703
subst 6620 6632 6622 6698 6704
subst 6620 6622 6614 6629 6705
* 3971 6
* 6617 170
= 6708 6699
refl 6707
law 6710
subst 6709 6 4917 4935 6711
spec 3555 1 3556
subst 6607 115 3971 6713 6609
subst 6590 6707 6616 6712 6714
subst 6590 6616 6614 6706 6715
subst 6615 6588 6614 6716 6609
+ 6612 6621
+ 771 129
+ 6719 6623
= 6720 1
+ 61 114
+ 1 6722
+ 1270 6723
+ 1281 129
+ 5 6725
+ 771 6726
= 6727 1
+ 1270 6722
+ 1 6729
+ 771 6725
+ 5 6731
= 6732 8
+ 771 6551
+ 771 1
+ 1281 6735
= 6734 6736
+ 1598 8
+ 1598 1
+ 5 6739
= 6738 6740
all 6741
spec 34 1270 1028
spec 6742 61 6743
spec 6737 114 6744
refl 6730
law 6746
subst 6733 6729 6613 6745 6747
+ 771 8
+ 5 6735
= 6749 6750
spec 6742 1 6743
spec 6751 6722 6752
subst 6728 6730 6614 6748 6753
+ 114 6621
+ 1270 6755
+ 129 6623
+ 771 6757
= 6758 6735
= 6757 1
+ 114 61
+ 1 6761
+ 129 1281
+ 5 6763
= 6764 8
spec 3555 61 3556
refl 6762
law 6767
subst 6765 6761 6722 6766 6768
+ 129 8
+ 5 130
= 6770 6771
+ 266 8
+ 5 3678
= 6773 6774
all 6775
spec 34 114 1028
spec 6776 1 6777
spec 6772 61 6778
subst 6760 6762 6723 6769 6779
refl 6756
law 6781
subst 6759 6755 6723 6780 6782
+ 6719 1
+ 771 130
= 6784 6785
+ 1598 5
+ 6787 1
= 6788 6738
all 6789
spec 23 1270 1028
spec 6790 114 6791
spec 6786 6621 6792
subst 6721 6756 6724 6783 6793
subst 6721 6724 6614 6754 6794
+ 6612 6539
+ 6719 6558
= 6797 6784
= 6558 1
= 6558 56
subst 6800 6 4917 4935 6563
subst 6799 6630 6621 6694 6801
refl 6796
law 6803
subst 6798 6539 6621 6802 6804
= 6586 6572
= 6585 1
= 6585 588
subst 6808 6 4917 4935 6603
subst 6807 6631 6612 6672 6809
refl 6569
law 6811
subst 6806 6506 6612 6810 6812
subst 6587 6796 6718 6805 6813
subst 6587 6718 6614 6795 6814
subst 6587 6614 6588 6717 6815
subst 6587 6588 6570 6611 6816
mp 6571 6584 6817
mp 6540 6568 6818
mp 5689 1028 6819
intro 6820
gen 6821
mp 118 1028 6822
intro 6823
dne 6824
intro 6825
intro 6826
gen 6827
gen 6828
gen 6829
mp 229 6538 6830
intro 6831
+ 5 195
= 6833 0
= 195 0
imp 6834 6835
imp 219 6836
all 6837
= 4979 0
imp 6839 3057
ind 219
mp 6840 6841 3073
= 9 0
nz 8
law 6844
s 18
= 6846 1
+ 17 6
= 1 6848
addS 5 1
law 6850
refl 6833
law 6852
subst 6849 6833 9 6851 6853
subst 6847 6833 0 1028 6854
mp 6843 6845 6855
intro 6856
dne 6857
intro 6858
intro 6859
gen 6860
mp 6838 6842 6861
gen 6862
mp 221 6832 6863
intro 6864
= 171 17
imp 6866 86
all 6867
imp 6868 86
spec 183 5 1028
spec 4962 1 4963
spec 2160 5 6871
imp 311 2158
imp 123 6873
spec 212 5 1028
spec 6874 1 6875
mp 110 6876 1028
mp 189 6877 1028
mp 188 6872 6878
mp 206 6879 1028
mp 6869 6870 6880
intro 6881
dne 6882
intro 6883
intro 6884
gen 6885
gen 6886
mp 217 6865 6887
intro 6888
mp 194 6408 1028
= 265 114
imp 6891 86
all 6892
imp 6893 86
spec 6892 1 1028
+ 264 5
= 6896 1
= 1 135
refl 137
law 6899
subst 6898 137 17 1028 6900
subst 449 17 137 6901 4432
= 6896 130
+ 51 3971
+ 114 195
+ 129 6
= 1 6906
= 6906 1
+ 114 250
+ 129 4917
= 6910 1
+ 51 115
+ 51 4317
= 6913 250
refl 6912
law 6915
subst 6914 115 3971 6713 6916
+ 129 250
+ 51 130
= 6918 6919
spec 6776 51 6777
spec 6920 1 6921
subst 6911 6912 6904 6917 6922
= 6906 130
refl 6905
law 6925
subst 6924 195 250 4991 6926
subst 6908 6909 6904 6923 6927
subst 6907 6905 6904 6928 6926
+ 51 114
+ 6930 1
+ 51 129
+ 6932 5
= 6933 1
+ 6932 1
= 6935 6919
+ 4917 1
+ 51 8
= 6937 6938
all 6939
spec 23 51 1028
spec 6940 114 6941
spec 6936 1 6942
subst 6934 6912 6904 6917 6943
= 6896 13
= 264 1
spec 3555 51 3556
= 1 4896
= 4896 1
s 2547
s 6542
= 6951 195
refl 6950
law 6953
subst 6952 2547 114 2549 6954
addS 114 0
law 6956
subst 6949 6950 287 6955 6957
refl 4883
law 6959
subst 6948 4883 287 6958 6960
subst 6946 4883 6930 6947 6961
refl 288
law 6963
subst 6945 287 6930 6962 6964
subst 6897 6931 6904 6944 6965
subst 6897 6904 6905 6929 6966
subst 6903 195 5 5121 6967
subst 6897 137 17 6902 6968
mp 2151 6895 6969
intro 6970
mp 6894 1028 6971
intro 6972
gen 6973
mp 198 6890 6974
intro 6975
dne 6976
mp 2154 1028 6977
intro 6978
= 114 115
= 1 2547
add0 17
law 6982
refl 4923
law 6984
subst 6981 4923 17 6983 6985
subst 6980 0 1 3081 6986
subst 2799 25 5 1028 6987
mp 37 1028 6988
intro 6989
dne 6990
mp 2154 1028 6991
intro 6992
mp 194 6979 6993
intro 6994
dne 6995
mp 2154 1028 6996
intro 6997
gen 6998
mp 109 1028 6999
intro 7000
dne 7001
intro 7002
intro 7003
gen 7004
gen 7005
mp 213 6889 7006
intro 7007
imp 188 86
= 8 170
imp 7010 86
all 7011
imp 7012 86
imp 7009 7013
all 7014
imp 208 7015
all 7016
imp 104 86
imp 7018 400
all 7019
ind 208
mp 104 1028 3011
intro 7022
dne 7023
intro 7024
gen 7025
mp 7020 7021 7026
= 8 264
imp 7028 86
all 7029
imp 7030 86
spec 177 1 1028
spec 176 17 7032
spec 6501 1 1028
imp 2148 5806
spec 177 17 1028
spec 7035 1 7036
mp 123 7037 1028
subst 4959 195 5 5121 7038
mp 2154 1028 7039
intro 7040
mp 4691 7034 7041
mp 4695 7033 7042
subst 7031 195 5 5121 7043
mp 2049 1028 7044
intro 7045
gen 7046
mp 198 6890 7047
intro 7048
dne 7049
mp 7013 1028 7050
intro 7051
= 8 287
imp 7053 86
all 7054
imp 7055 86
spec 104 6 1028
subst 7056 0 1 3081 7057
mp 7013 1028 7058
intro 7059
mp 194 7052 7060
intro 7061
dne 7062
intro 7063
gen 7064
intro 7065
gen 7066
mp 7017 7027 7067
mp 209 7008 7068
intro 7069
imp 6835 86
= 6 195
imp 7072 86
all 7073
imp 7074 86
imp 7071 7075
imp 200 7076
all 7077
imp 3057 86
= 0 195
imp 7080 86
all 7081
imp 7082 86
imp 7079 7083
ind 200
mp 3057 1028 2186
intro 7086
dne 7087
intro 7088
mp 7084 7085 7089
= 195 195
spec 7073 1 1028
refl 195
law 7093
mp 7091 7092 7094
intro 7095
intro 7096
intro 7097
gen 7098
mp 7078 7090 7099
mp 201 7070 7100
intro 7101
mp 188 6872 1028
spec 112 1 1028
spec 111 5 7104
subst 468 5 1 1028 1839
mp 2096 7105 7106
mp 206 7103 7107
mp 6869 6870 7108
intro 7109
intro 7110
gen 7111
gen 7112
mp 192 7102 7113
intro 7114
nz 1
law 7116
= 6833 3471
+ 1 6
= 7119 4979
= 6 0
imp 7120 7121
+ 1 170
= 7123 13
= 170 5
imp 7124 7125
all 7126
spec 46 195 1028
spec 7127 0 7128
spec 7122 5 7129
= 6848 1
+ 170 5
= 7132 1
= 1 4923
refl 3471
law 7135
subst 7134 3471 5 3473 7136
subst 7133 5 3471 7137 1028
+ 51 13
= 1 7132
+ 6618 5
= 7141 1
+ 51 18
= 7143 250
refl 6938
law 7145
subst 7144 8 13 4411 7146
+ 6618 1
+ 51 25
= 7148 7149
spec 6940 5 6941
spec 7150 1 7151
subst 7142 6938 7139 7147 7152
= 7132 13
refl 7
law 7155
subst 7154 6 4917 4935 7156
subst 7133 6937 7139 7153 7157
subst 7140 7 7139 7158 7156
+ 5 250
+ 17 4917
= 7161 1
+ 17 250
= 7163 7149
+ 114 8
+ 5 115
= 7165 7166
all 7167
spec 34 5 1028
spec 7168 51 7169
spec 7164 1 7170
subst 7162 6938 7139 7147 7171
= 6848 25
subst 7173 195 250 4991 6853
subst 7131 7160 7139 7172 7174
subst 7131 7139 7 7159 7175
subst 7131 7 3471 7138 7176
mp 7118 7130 7177
mp 6835 7117 7178
mp 86 1028 7179
intro 7180
gen 7181
mp 181 1028 7182
intro 7183
dne 7184
intro 7185
gen 7186
mp 184 7115 7187
intro 7188
spec 4947 1 1028
+ 287 5
= 7191 195
= 1 137
refl 25
law 7194
subst 7193 25 5 1028 7195
subst 468 5 25 7196 1839
= 7191 1
+ 51 42
s 25
s 137
= 1 7201
= 7201 1
+ 42 51
+ 3936 51
= 7205 1
+ 1 6618
= 7160 6938
spec 34 1 1028
spec 33 51 7209
spec 7208 17 7210
+ 1 4855
+ 5 4883
= 7213 8
spec 3972 51 3973
refl 7212
law 7216
subst 7214 4855 6618 7215 7217
+ 3936 1
= 7219 7166
spec 22 17 6627
spec 7220 51 7221
subst 7206 7212 7207 7218 7222
subst 7206 7207 7199 7211 7223
s 42
= 1 7205
+ 42 0
s 7227
+ 3936 0
s 7229
= 7230 195
add0 42
law 7232
refl 7228
law 7234
subst 7231 7227 42 7233 7235
addS 42 0
law 7237
subst 7206 7228 7225 7236 7238
refl 7204
law 7240
subst 7226 7204 7225 7239 7241
= 7201 195
refl 7200
law 7244
subst 7243 25 42 3974 7245
subst 7203 7225 7204 7242 7246
subst 7203 7204 7199 7224 7247
subst 7202 7200 7199 7248 7245
+ 6930 5
= 7250 1
+ 51 137
= 7252 250
refl 7149
law 7254
subst 7253 25 42 3974 7255
= 6931 6912
spec 6940 17 6941
spec 7257 1 7258
subst 7251 7149 7199 7256 7259
= 7191 13
= 287 1
= 1 4883
= 4883 1
= 6950 195
refl 4924
law 7266
subst 7265 4923 17 6983 7267
addS 17 0
law 7269
subst 7264 4924 170 7268 7270
refl 4855
law 7272
subst 7263 4855 170 7271 7273
subst 7262 4855 6618 7215 7274
refl 171
law 7276
subst 7261 170 6618 7275 7277
subst 7198 7148 7199 7260 7278
subst 7198 7199 7200 7249 7279
subst 7192 25 5 7197 7280
mp 172 7190 7281
intro 7282
mp 4949 1028 7283
intro 7284
gen 7285
mp 109 1028 7286
intro 7287
dne 7288
intro 7289
gen 7290
gen 7291
mp 178 7189 7292
intro 7293
spec 132 1 1028
+ 115 5
= 7296 18
= 4449 115
= 4317 114
imp 7298 7299
+ 266 17
+ 7301 1
= 7302 8
= 7301 5
imp 7303 7304
all 7305
spec 40 115 1028
spec 7306 17 7307
spec 7300 5 7308
+ 4317 17
= 7310 1
+ 1 3936
+ 135 5
= 1 7313
= 7313 1
+ 4236 5
= 7316 1
+ 5 3971
spec 7168 1 7169
spec 32 114 7319
+ 17 4317
= 7321 25
refl 7166
law 7323
subst 7322 115 3971 6713 7324
+ 4236 1
+ 17 130
= 7326 7327
= 161 7165
all 7329
spec 23 5 1028
spec 7330 114 7331
spec 7328 1 7332
subst 7317 7166 7318 7325 7333
subst 7317 7318 7312 7320 7334
= 7313 13
refl 161
law 7337
subst 7336 137 3936 4261 7338
subst 7315 7219 7312 7335 7339
subst 7314 161 7312 7340 7338
+ 3971 5
+ 6617 17
= 7343 1
+ 1 137
+ 5 135
= 7346 8
refl 7345
law 7348
subst 7347 137 3936 4261 7349
+ 6617 1
= 7351 6771
spec 22 114 6627
spec 7352 5 7353
subst 7344 7345 7312 7350 7354
= 7310 42
refl 7296
law 7357
subst 7356 115 3971 6713 7358
subst 7311 7342 7312 7355 7359
subst 7311 7312 161 7341 7360
subst 7311 161 18 1028 7361
mp 7297 7309 7362
mp 116 7295 7363
intro 7364
mp 134 1028 7365
intro 7366
gen 7367
mp 164 1028 7368
intro 7369
dne 7370
intro 7371
gen 7372
gen 7373
gen 7374
mp 169 7294 7375
intro 7376
= 5495 148
imp 7378 86
all 7379
imp 7380 86
* 752 129
+ 7382 1
= 7383 5494
imp 7384 86
all 7385
imp 7386 86
+ 1270 588
+ 5494 7388
= 7389 148
spec 7385 7388 1028
+ 771 61
+ 7382 7392
= 7393 1151
+ 752 17
= 1 7395
refl 4460
law 7397
subst 7396 4460 129 1028 7398
subst 2614 129 4460 7399 5964
* 7395 5
+ 771 7401
+ 7382 7402
* 7395 1
= 7403 7404
= 1 4317
refl 115
law 7407
subst 7406 115 17 1028 7408
subst 449 17 115 7409 4432
= 7403 1
+ 1270 1598
+ 1208 7412
+ 61 7413
* 4460 115
* 7395 4317
= 1 7416
= 7416 1
+ 5 266
* 7419 3971
+ 17 752
* 7421 6617
= 7422 1
+ 61 1270
+ 1208 1598
+ 7424 7425
+ 1281 771
+ 921 1608
+ 7427 7428
= 7429 1
+ 1270 7425
+ 61 7431
+ 771 7428
+ 1281 7433
= 7434 6551
+ 921 1
+ 771 7436
+ 921 6735
= 7437 7438
spec 6742 1208 6743
spec 7439 1598 7440
refl 7432
law 7442
subst 7435 7431 7413 7441 7443
+ 7427 1
= 7445 6736
+ 776 5
+ 7447 1
+ 776 8
= 7448 7449
all 7450
spec 23 61 1028
spec 7451 1270 7452
spec 7446 7425 7453
subst 7430 7432 7414 7444 7454
* 5 3971
* 266 3971
+ 7456 7457
* 17 6617
* 752 6617
+ 7459 7460
= 7461 1
+ 7424 7457
+ 7427 7460
= 7464 7445
= 7460 1
+ 556 5494
+ 1438 7382
= 7468 1
+ 1208 5494
+ 921 7382
= 7471 7436
= 860 3573
spec 63 266 1028
spec 7473 114 7474
refl 7470
law 7476
subst 7472 5494 1598 7475 7477
+ 1 7382
= 7468 7479
spec 7473 1 7474
refl 7467
law 7482
subst 7480 556 1208 7481 7483
subst 7469 7470 7425 7478 7484
* 752 8
+ 1438 860
= 7486 7487
spec 4750 1 4751
spec 7488 114 7489
subst 7466 7467 7425 7485 7490
refl 7463
law 7492
subst 7465 7457 7425 7491 7493
+ 1 7460
= 7461 7495
= 7459 1
+ 56 1270
+ 66 771
+ 1 771
= 7499 7500
refl 7498
law 7502
subst 7501 56 61 1294 7503
* 114 8
+ 150 377
= 7505 7506
all 7507
spec 71 5 1028
spec 7508 1 7509
spec 69 114 7510
subst 7497 7498 7424 7504 7511
refl 7458
law 7513
subst 7496 7456 7424 7512 7514
subst 7462 7463 7426 7494 7515
* 7421 1
+ 67 860
= 7517 7518
* 137 1
+ 377 56
= 7520 7521
all 7522
spec 77 5 1028
spec 7523 266 7524
spec 7519 3971 7525
subst 7423 7458 7426 7516 7526
subst 7423 7426 7414 7455 7527
* 7419 115
* 7421 4317
= 7530 7517
refl 7529
law 7532
subst 7531 115 3971 6713 7533
* 1 4317
= 7416 7535
spec 4041 5 4042
refl 7415
law 7538
subst 7536 4460 7419 7537 7539
subst 7418 7529 7420 7534 7540
subst 7418 7420 7414 7528 7541
subst 7417 7415 7414 7542 7539
+ 1208 1270
+ 61 7544
+ 1598 7545
+ 921 771
+ 1281 7547
+ 1608 7548
= 7549 1
+ 1598 7544
+ 61 7551
+ 1608 7547
+ 1281 7553
= 7554 6551
= 7553 1
+ 1598 1270
+ 1208 7557
+ 1608 771
+ 921 7559
= 7560 7436
+ 1608 1
+ 1 1608
= 7562 7563
spec 15 1598 1028
spec 7564 1270 7565
refl 7558
law 7567
subst 7561 7557 7412 7566 7568
+ 1608 7436
+ 921 7562
= 7570 7571
+ 1712 8
+ 1712 1
+ 5 7574
= 7573 7575
all 7576
spec 34 1598 1028
spec 7577 1208 7578
spec 7572 1270 7579
subst 7556 7558 7413 7569 7580
refl 7552
law 7582
subst 7555 7551 7413 7581 7583
+ 1608 6551
+ 1281 7562
= 7585 7586
spec 7577 61 7578
spec 7587 7544 7588
subst 7550 7552 7414 7584 7589
* 4460 1
+ 1270 7591
+ 1598 7592
+ 1608 7402
= 7594 7562
= 7402 1
+ 61 1208
+ 1270 7597
+ 1281 921
+ 771 7599
= 7600 1
+ 1270 1208
+ 61 7602
+ 771 921
+ 1281 7604
= 7605 6551
= 6735 7500
spec 15 1270 1028
spec 7607 1208 7608
refl 7603
law 7610
subst 7606 7602 7544 7609 7611
spec 6737 1208 6744
subst 7601 7603 7545 7612 7613
= 7402 6735
= 7401 1
* 7419 1
* 7421 5
= 7618 1
+ 56 556
+ 66 1438
= 7621 1
+ 61 556
+ 1281 1438
= 7624 6551
refl 7623
law 7626
subst 7625 556 1208 7481 7627
= 7621 4719
refl 7620
law 7630
subst 7629 56 61 1294 7631
subst 7622 7623 7597 7628 7632
spec 7519 1 7525
subst 7619 7620 7597 7633 7634
= 7401 61
refl 7591
law 7637
subst 7636 4460 7419 7537 7638
subst 7616 7617 7597 7635 7639
refl 7592
law 7641
subst 7615 7591 7597 7640 7642
subst 7596 7598 7545 7614 7643
refl 7593
law 7645
subst 7595 7592 7545 7644 7646
+ 1 7402
= 7403 7648
+ 5494 7592
refl 7650
law 7651
subst 7649 5494 1598 7475 7652
subst 7411 7593 7546 7647 7653
subst 7411 7546 7414 7590 7654
subst 7411 7414 7415 7543 7655
subst 7405 115 17 7410 7656
subst 7394 4460 129 7400 7657
mp 7390 7391 7658
intro 7659
mp 7387 1028 7660
intro 7661
gen 7662
mp 118 1028 7663
intro 7664
dne 7665
mp 7381 1028 7666
intro 7667
gen 7668
mp 133 1028 7669
intro 7670
dne 7671
intro 7672
intro 7673
gen 7674
gen 7675
gen 7676
gen 7677
mp 160 7377 7678
intro 7679
+ 266 114
+ 7681 1
= 7682 135
imp 7683 86
all 7684
imp 7685 86
+ 752 129
+ 7687 1
= 7688 7681
imp 7689 86
all 7690
imp 7691 86
+ 7681 8
= 7693 135
spec 7690 8 1028
+ 7687 18
= 7696 3971
+ 7395 1
= 7696 7698
= 7696 1
+ 114 266
+ 5 7701
+ 1 7702
+ 4460 115
+ 7395 4317
= 1 7705
= 7705 1
+ 7419 3971
+ 7421 6617
= 7709 1
+ 1 7701
+ 5 7711
spec 32 7701 7319
+ 266 3971
+ 5 7714
+ 752 6617
+ 17 7716
= 7717 25
= 7716 1
+ 1 7681
+ 5 7687
= 7721 8
spec 4041 114 4042
refl 7720
law 7724
subst 7722 7681 7701 7723 7725
+ 832 8
+ 5 4170
= 7727 7728
all 7729
spec 34 266 1028
spec 7730 1 7731
spec 3927 114 7732
subst 7719 7720 7711 7726 7733
refl 7715
law 7735
subst 7718 7714 7711 7734 7736
+ 7421 1
+ 17 3925
= 7738 7739
spec 7330 266 7331
spec 7740 3971 7741
subst 7710 7715 7712 7737 7742
subst 7710 7712 7703 7713 7743
+ 7419 115
+ 7421 4317
= 7746 7738
refl 7745
law 7748
subst 7747 115 3971 6713 7749
+ 1 4317
= 7705 7751
refl 7704
law 7753
subst 7752 4460 7419 7537 7754
subst 7707 7745 7708 7750 7755
subst 7707 7708 7703 7744 7756
subst 7706 7704 7703 7757 7754
+ 7701 13
+ 129 752
+ 7760 4389
= 7761 1
+ 1 7419
+ 114 7763
+ 5 7421
+ 129 7765
= 7766 1
+ 114 7419
+ 1 7768
+ 129 7421
+ 5 7770
= 7771 8
+ 129 25
= 7773 7327
spec 6776 5 6777
spec 7774 266 7775
refl 7769
law 7777
subst 7772 7768 7702 7776 7778
spec 6772 7419 6778
subst 7767 7769 7703 7779 7780
+ 266 13
+ 114 7782
+ 752 4389
+ 129 7784
= 7785 130
= 7784 1
+ 1 4460
+ 5 7395
= 7789 8
refl 7788
law 7791
subst 7790 4460 7419 7537 7792
spec 3927 5 7732
subst 7787 7788 7763 7793 7794
refl 7783
law 7796
subst 7786 7782 7763 7795 7797
+ 7760 1
+ 129 3925
= 7799 7800
= 4461 6773
all 7802
spec 23 114 1028
spec 7803 266 7804
spec 7801 13 7805
subst 7762 7783 7764 7798 7806
subst 7762 7764 7703 7781 7807
+ 7701 8
+ 7760 18
= 7810 7799
refl 7809
law 7812
subst 7811 8 13 4411 7813
+ 1 18
= 7696 7815
refl 7693
law 7817
subst 7816 7681 7701 7723 7818
subst 7700 7809 7759 7814 7819
subst 7700 7759 7703 7808 7820
subst 7700 7703 7704 7758 7821
subst 7699 115 17 7410 7822
subst 7697 4460 129 7400 7823
mp 7694 7695 7824
intro 7825
mp 7692 1028 7826
intro 7827
gen 7828
mp 118 1028 7829
intro 7830
dne 7831
mp 7686 1028 7832
intro 7833
gen 7834
mp 133 1028 7835
intro 7836
dne 7837
intro 7838
intro 7839
gen 7840
gen 7841
gen 7842
gen 7843
mp 147 7680 7844
intro 7845
= 6770 17
spec 5824 8 1028
+ 266 18
= 7849 1
= 7849 13
= 1 7301
refl 4317
law 7853
subst 7852 4317 114 1028 7854
subst 2470 114 4317 7855 5639
+ 1 6617
+ 7301 5
= 1 7858
= 7858 1
+ 17 266
+ 7861 5
= 7862 1
+ 5 3554
spec 32 129 7319
+ 17 4460
= 7866 25
spec 3680 1 3681
refl 6771
law 7869
subst 7867 130 3554 7868 7870
+ 7861 1
+ 17 3678
= 7872 7873
spec 7330 129 7331
spec 7874 1 7875
subst 7863 6771 7864 7871 7876
subst 7863 7864 7857 7865 7877
= 7858 13
spec 3680 5 3681
refl 4449
law 7881
subst 7879 4317 6617 7880 7882
subst 7860 7351 7857 7878 7883
subst 7859 4449 7857 7884 7882
+ 129 13
+ 266 4389
= 7887 1
+ 5 7301
= 7889 8
refl 7751
law 7891
subst 7890 4317 6617 7880 7892
spec 3928 1 3929
spec 6775 5 7894
subst 7888 7751 7857 7893 7895
= 7849 3678
refl 6770
law 7898
subst 7897 8 13 4411 7899
subst 7850 7886 7857 7896 7900
subst 7850 7857 4449 7885 7901
subst 7851 4317 114 7856 7902
subst 7850 115 17 7410 7903
mp 7847 7848 7904
intro 7905
mp 5826 1028 7906
intro 7907
gen 7908
mp 118 1028 7909
intro 7910
dne 7911
mp 4869 1028 7912
intro 7913
gen 7914
mp 118 1028 7915
intro 7916
dne 7917
intro 7918
intro 7919
gen 7920
gen 7921
gen 7922
mp 128 7846 7923
intro 7924
= 3471 1
spec 108 0 1028
= 4923 1
subst 7928 5 1 1028 3473
mp 7926 7927 7929
intro 7930
intro 7931
gen 7932
gen 7933
mp 113 7925 7934
intro 7935
spec 102 1 1028
mp 3 7937 2750
intro 7938
gen 7939
mp 105 7936 7940
intro 7941
= 4979 1
spec 97 0 1028
mp 7943 7944 4983
intro 7945
gen 7946
mp 100 7942 7947
intro 7948
* 1 0
= 7950 0
spec 92 0 1028
mul0 1
law 7953
mp 7951 7952 7954
intro 7955
gen 7956
mp 95 7949 7957
intro 7958
spec 87 51 1028
mp 53 7960 6684
intro 7961
gen 7962
mp 90 7959 7963
intro 7964
* 66 195
* 17 223
= 7966 7967
imp 81 7968
all 7969
* 56 0
* 5 7950
= 7971 7972
ind 81
* 66 0
= 7975 1
= 2536 67
= 1 3059
refl 7950
law 7979
subst 7978 7950 0 7954 7980
refl 3059
law 7982
subst 7977 0 7950 7981 7983
= 1 2536
mul0 5
law 7986
subst 7985 3059 0 7987 7983
subst 2177 3059 7972 7984 7988
mul0 56
law 7990
subst 7976 0 7972 7989 7991
mp 7973 7974 7992
* 235 6
= 7994 1
+ 79 66
* 235 5
+ 7997 235
= 7998 1
+ 80 66
* 114 66
+ 8001 235
= 8002 1
+ 56 5
* 17 8004
+ 66 17
* 114 8006
= 8007 377
= 1 6591
mulS 5 1
law 8010
refl 223
law 8012
subst 8009 223 8004 8011 8013
refl 8005
law 8015
subst 8008 8004 223 8014 8016
= 1 8007
* 114 367
+ 8001 377
= 8019 8020
* 129 8
+ 303 588
= 8022 8023
all 8024
spec 71 17 1028
spec 8025 56 8026
spec 8021 5 8027
subst 8018 8005 8000 8028 8016
subst 8003 8005 7967 8017 8029
+ 1 235
= 7998 8031
refl 7996
law 8033
subst 8032 79 80 1028 8034
subst 7999 8000 7967 8030 8035
mulS 66 1
law 8037
subst 7995 7996 7967 8036 8038
intro 8039
gen 8040
mp 7970 7993 8041
gen 8042
gen 8043
mp 84 7965 8044
intro 8045
* 4421 5
= 8047 1
* 1 18
* 5 4421
= 8050 1
+ 1149 61
+ 1270 1281
= 8053 1
+ 67 61
+ 150 1281
= 8056 345
spec 63 1 1028
spec 62 5 8058
refl 8055
law 8060
subst 8057 61 56 8059 8061
= 8053 6682
spec 62 17 8058
refl 8052
law 8065
subst 8063 1149 67 8064 8066
subst 8054 8055 74 8062 8067
* 5 115
+ 1270 56
= 8069 8070
spec 70 17 6691
spec 8071 5 8072
subst 8051 8052 74 8068 8073
* 4421 1
* 1 4421
= 8075 8076
spec 63 18 1028
spec 8077 1 8078
subst 8048 8049 74 8074 8079
gen 8080
gen 8081
gen 8082
mp 78 8046 8083
intro 8084
* 17 6833
+ 66 222
= 8086 8087
imp 69 8088
all 8089
* 5 4979
+ 56 3059
= 8091 8092
ind 69
* 17 3471
= 8095 1
= 66 1
+ 56 0
+ 66 0
= 8099 367
refl 8098
law 8101
subst 8100 0 3059 7988 8102
= 1 8099
add0 56
law 8105
subst 8104 8098 56 8106 8102
subst 8097 8098 8092 8103 8107
= 8095 67
refl 8091
law 8110
subst 8109 4979 1 4983 8111
subst 8096 56 8092 8108 8112
mp 8093 8094 8113
* 114 6848
= 8115 1
* 17 9
* 114 6846
= 8118 1
+ 65 17
* 114 18
+ 8121 114
= 8122 1
+ 68 17
+ 235 150
+ 8125 114
= 8126 1
+ 67 17
+ 66 8128
+ 150 114
+ 235 8130
= 8131 332
mulS 17 1
law 8133
subst 6507 222 8128 8134 6509
refl 8129
law 8136
subst 8132 8128 222 8135 8137
+ 8125 1
+ 235 345
= 8139 8140
+ 2806 1
+ 293 8
= 8142 8143
all 8144
spec 23 66 1028
spec 8145 67 8146
spec 8141 17 8147
subst 8127 8129 8087 8138 8148
= 8122 3971
refl 8120
law 8151
subst 8150 65 68 1028 8152
subst 8123 8124 8087 8149 8153
mulS 17 8
law 8155
subst 8119 8120 8087 8154 8156
= 8115 377
refl 8086
law 8159
subst 8158 6833 9 6851 8160
subst 8116 8117 8087 8157 8161
intro 8162
gen 8163
mp 8090 8114 8164
gen 8165
gen 8166
mp 72 8085 8167
intro 8168
* 195 5
= 223 8170
imp 62 8171
all 8172
= 7950 48
ind 62
= 3059 1
subst 8176 0 48 5643 7954
mp 8174 8175 8177
= 6591 1
= 8006 1
+ 61 5
* 6 17
= 1 8182
spec 59 1 1028
spec 58 5 8184
refl 8170
law 8186
subst 8183 8170 8181 8185 8187
= 8006 42
refl 8004
law 8190
subst 8189 56 61 1028 8191
subst 8180 8181 8170 8188 8192
subst 8179 8004 8170 8193 8011
intro 8194
gen 8195
mp 8173 8178 8196
gen 8197
mp 64 8169 8198
intro 8199
* 6 195
+ 223 195
= 8201 8202
imp 58 8203
all 8204
+ 7950 0
= 5257 8206
ind 58
= 5261 1
+ 3059 0
= 1 8210
add0 7950
law 8212
refl 8206
law 8214
subst 8211 8206 7950 8213 8215
subst 2177 7950 8206 8216 7981
subst 8209 0 8206 8217 5265
mp 8207 8208 8218
* 170 6
= 8220 1
+ 5852 170
= 8222 1
+ 57 6
+ 66 5
+ 8225 170
= 8226 1
+ 57 5
s 8228
+ 8225 17
s 8230
= 8231 1
+ 8004 1
s 8233
+ 8006 5
s 8235
= 8236 1
+ 8004 195
+ 8006 6
= 8239 7119
refl 8238
law 8241
subst 8240 8004 223 8014 8242
= 1 8239
addS 8004 1
law 8245
subst 8244 8238 8234 8246 8242
subst 8237 8238 8202 8243 8247
= 8231 195
+ 8225 1
+ 367 5
= 8250 8251
+ 2741 1
+ 332 5
= 8253 8254
all 8255
spec 29 56 1028
spec 8256 1 8257
spec 8252 5 8258
refl 8229
law 8260
subst 8249 8228 8233 8259 8261
subst 8232 8234 8202 8248 8262
addS 57 5
law 8264
subst 8227 8229 8202 8263 8265
= 8222 7123
subst 8267 55 57 1028 5398
subst 8223 8224 8202 8266 8268
mulS 6 1
law 8270
subst 8221 5396 8202 8269 8271
intro 8272
gen 8273
mp 8205 8219 8274
gen 8275
mp 60 8200 8276
intro 8277
= 6680 1
+ 7950 1
+ 3059 5
= 8281 1
= 8281 13
refl 8280
law 8284
subst 8283 7950 0 7954 8285
subst 8282 2 1 2750 8286
mulS 1 0
law 8288
subst 8279 8280 1 8287 8289
gen 8290
mp 54 8278 8291
intro 8292
* 0 195
= 8294 0
imp 49 8295
all 8296
* 0 0
= 8298 0
ind 49
mul0 0
law 8301
mp 8299 8300 8302
* 0 6
= 8304 1
+ 48 0
+ 1062 0
= 8307 1
add0 48
law 8309
subst 8308 48 0 1028 8310
mulS 0 1
law 8312
subst 8305 8306 0 8311 8313
intro 8314
gen 8315
mp 8297 8303 8316
mp 50 8293 8317
intro 8318
= 115 25
imp 8320 5689
= 130 8
imp 8322 2824
all 8323
spec 40 17 1028
spec 8324 5 8325
spec 8321 1 8326
= 137 1
= 3936 1
spec 14 5 4973
subst 8329 13 8 8330 1028
subst 8328 42 8 8331 3974
mp 36 8327 8332
intro 8333
gen 8334
gen 8335
gen 8336
mp 47 8319 8337
intro 8338
+ 17 195
= 8340 6833
imp 8341 37
imp 38 8342
all 8343
= 3471 4979
imp 8345 106
ind 38
subst 7928 4979 1 4983 1028
subst 310 3471 1 8348 7137
intro 8349
mp 8346 8347 8350
= 7200 9
inj 25 8
law 8353
+ 114 6
= 8355 1
subst 8356 6833 9 6851 1028
= 1 8355
addS 17 1
law 8359
refl 8340
law 8361
subst 8358 8340 7200 8360 8362
subst 7203 8340 9 8357 8363
mp 8352 8354 8364
mp 36 1028 8365
intro 8366
intro 8367
gen 8368
mp 8344 8351 8369
gen 8370
gen 8371
mp 41 8339 8372
intro 8373
+ 114 18
= 8375 1
+ 4421 5
= 8377 1
+ 4389 1
+ 4515 1
+ 17 115
= 8380 8381
spec 7330 17 7331
spec 8382 1 8383
= 8377 13
spec 3972 5 3973
refl 19
law 8387
subst 8385 18 4389 8386 8388
subst 8378 8379 31 8384 8389
= 1 8377
+ 4421 1
+ 114 25
= 8392 8393
= 4449 6770
all 8395
spec 23 17 1028
spec 8396 5 8397
spec 8394 1 8398
subst 8391 19 20 8399 8388
subst 8376 19 31 8390 8400
gen 8401
gen 8402
gen 8403
mp 35 8374 8404
intro 8405
+ 17 13
+ 137 17
= 1 8408
spec 8396 1 8397
spec 7329 5 8410
refl 26
law 8412
subst 8409 26 8407 8411 8413
= 8375 115
refl 20
law 8416
subst 8415 8 13 4411 8417
subst 8376 8407 26 8414 8418
subst 8378 20 26 8419 8399
gen 8420
gen 8421
gen 8422
mp 30 8406 8423
intro 8424
+ 18 195
+ 17 6833
= 8426 8427
imp 21 8428
all 8429
+ 8 0
+ 5 4979
= 8431 8432
ind 21
+ 18 0
= 8435 1
= 18 25
= 1 3471
refl 4979
law 8439
subst 8438 4979 1 4983 8440
refl 8
law 8442
subst 8437 1 4979 8441 8443
add0 8
law 8445
subst 8436 8 8432 8444 8446
mp 8433 8434 8447
+ 4421 6
= 8449 1
s 19
s 8377
= 8452 1
s 20
s 8375
= 8455 1
+ 17 9
+ 114 6846
= 8458 115
refl 8457
law 8460
subst 8459 9 6833 6854 8461
= 1 8458
addS 17 8
law 8464
subst 8463 8457 8454 8465 8461
subst 8456 8457 8427 8462 8466
= 8452 195
refl 8451
law 8469
subst 8468 19 20 1028 8470
subst 8453 8454 8427 8467 8471
addS 18 1
law 8473
subst 8450 8451 8427 8472 8474
intro 8475
gen 8476
mp 8430 8448 8477
gen 8478
gen 8479
mp 24 8425 8480
intro 8481
+ 195 5
= 6833 8483
imp 14 8484
all 8485
= 4979 2
ind 14
= 1 4450
refl 2
law 8490
subst 8489 2 1 2750 8491
subst 7926 1 2 8492 4983
mp 8487 8488 8493
s 13
+ 6 17
= 1 8496
spec 11 1 1028
spec 10 5 8498
refl 8483
law 8500
subst 8497 8483 8495 8499 8501
= 6846 195
refl 9
law 8504
subst 8503 8 13 1028 8505
subst 6847 8495 8483 8502 8506
subst 7131 9 8483 8507 6851
intro 8508
gen 8509
mp 8486 8494 8510
gen 8511
mp 16 8482 8512
intro 8513
+ 6 195
s 6833
= 8515 8516
imp 10 8517
all 8518
+ 195 0
= 8520 4980
ind 10
+ 6 0
= 8523 1
subst 7072 1 4979 8441 7094
add0 195
law 8526
subst 8524 195 4980 8525 8527
mp 8521 8522 8528
+ 170 6
= 8530 1
s 7
s 7132
= 8533 1
s 9
s 6846
= 8536 195
refl 8535
law 8538
subst 8537 9 6833 6854 8539
= 8533 195
refl 8532
law 8542
subst 8541 7 9 1028 8543
subst 8534 8535 8516 8540 8544
addS 6 1
law 8546
subst 8531 8532 8516 8545 8547
intro 8548
gen 8549
mp 8519 8529 8550
gen 8551
mp 12 8514 8552
intro 8553
+ 0 195
= 8555 195
imp 3 8556
all 8557
+ 0 0
= 8559 0
ind 3
add0 0
law 8562
mp 8560 8561 8563
+ 0 6
= 8565 1
s 2
s 4450
= 8568 195
refl 8567
law 8570
subst 8569 2 1 1028 8571
addS 0 1
law 8573
subst 8566 8567 195 8572 8574
intro 8575
gen 8576
mp 8558 8564 8577
mp 4 8554 8578"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (∀ n4 : Nat, (((((∀ n5 : Nat, (((n0 * n5) = (n4 * n1)) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n0 * n5) = (n4 * n1)) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n0))))) → (∀ n4 : Nat, (((∃ n5 : Nat, ((n0 * n5) = (n4 * n1))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((n0 * n5) = (n4 * n1))))))))))))) :=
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
