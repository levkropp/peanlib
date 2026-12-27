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
  peanis_table% "v n2
v n3
v n1
* 1 2
+ 0 3
z
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
* 0 6
= 17 2
imp 18 10
all 19
imp 20 10
imp 16 21
imp 21 16
imp 23 10
imp 22 24
imp 25 10
all 26
all 27"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
+ 17 122
+ 0 194
= 217 218
imp 219 76
all 220
imp 221 76
imp 222 76
all 223
imp 224 76
= 63 5
imp 226 76
all 227
imp 228 76
imp 225 229
all 230
all 231
imp 229 225
all 233
all 234
hyp
* 114 5
+ 17 237
* 114 1
+ 0 239
= 238 240
imp 241 76
all 242
imp 243 76
imp 244 76
all 245
imp 246 76
imp 247 206
spec 231 5 236
spec 248 1 249
mp 230 236 250
imp 206 247
spec 234 5 236
spec 252 1 253
mp 233 251 254
intro 255
gen 256
gen 257
intro 258
+ 99 237
= 260 240
imp 261 76
all 262
imp 263 76
imp 264 76
all 265
imp 266 76
* 99 0
+ 17 268
= 269 218
imp 270 76
all 271
imp 272 76
spec 265 0 236
* 17 0
+ 5 275
+ 0 63
= 276 277
spec 271 1 236
= 269 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 284
= 284 1
+ 0 283
spec 3 283 236
= 284 2
* 1 99
= 194 290
spec 59 17 236
spec 291 1 292
refl 277
law 294
subst 289 63 283 293 295
subst 286 287 283 288 296
subst 285 277 283 297 295
subst 282 283 277 298 293
= 1 122
refl 63
law 301
subst 300 63 5 236 302
subst 281 63 277 299 303
+ 5 0
add0 5
law 306
= 269 25
mul0 17
law 309
refl 276
law 311
subst 308 275 0 310 312
subst 280 305 5 307 313
subst 280 5 277 304 314
mp 278 279 315
intro 316
mp 273 274 317
intro 318
mp 267 236 319
intro 320
gen 321
mp 228 236 322
intro 323
dne 324
intro 325
gen 326
gen 327
mp 235 259 328
intro 329
= 239 99
imp 331 76
all 332
imp 333 76
+ 99 120
= 239 335
imp 336 76
all 337
imp 338 76
= 239 120
imp 340 76
all 341
imp 342 76
v n5
* 344 1
= 345 5
imp 346 76
all 347
imp 348 76
+ 114 5
= 345 350
imp 351 76
all 352
imp 353 76
= 345 114
imp 355 76
all 356
imp 357 76
imp 354 358
imp 349 359
v n6
* 361 1
= 362 5
imp 363 76
all 364
imp 365 76
= 362 18
imp 367 76
all 368
imp 369 76
= 362 17
imp 371 76
all 372
imp 373 76
imp 370 374
imp 366 375
all 376
spec 215 99 236
spec 377 17 378
spec 360 122 379
= 122 122
spec 341 5 236
refl 122
law 383
mp 381 382 384
intro 385
mp 343 380 386
= 194 217
spec 337 1 236
= 237 1
= 1 335
refl 217
law 392
subst 391 217 218 236 393
+ 0 237
= 1 395
= 395 1
+ 0 290
spec 3 290 236
= 395 2
* 1 114
= 239 401
spec 59 99 236
spec 402 1 403
refl 218
law 405
subst 400 194 290 404 406
subst 397 398 290 399 407
subst 396 218 290 408 406
subst 390 290 218 409 404
subst 390 218 217 394 410
mp 388 389 411
intro 412
mp 339 387 413
mp 334 236 414
intro 415
gen 416
mp 221 236 417
intro 418
dne 419
mp 198 236 420
intro 421
gen 422
mp 224 236 423
intro 424
dne 425
intro 426
gen 427
gen 428
mp 232 330 429
intro 430
+ 5 17
= 194 432
imp 433 76
all 434
imp 435 76
= 239 17
imp 437 76
all 438
imp 439 76
= 239 18
imp 441 76
all 442
imp 443 76
= 239 5
imp 445 76
all 446
imp 447 76
imp 444 448
imp 440 449
= 345 17
imp 451 76
all 452
imp 453 76
= 345 18
imp 455 76
all 456
imp 457 76
imp 458 349
imp 454 459
all 460
spec 210 17 236
spec 461 1 462
spec 450 5 463
mp 206 464 236
= 25 42
spec 15 5 236
spec 466 1 467
subst 448 8 13 468 236
mp 436 465 469
intro 470
intro 471
gen 472
gen 473
gen 474
mp 216 431 475
intro 476
+ 99 17
= 239 478
imp 479 76
all 480
= 345 99
imp 482 76
all 483
imp 484 76
+ 114 99
+ 486 1
= 487 114
imp 488 76
all 489
imp 490 76
= 17 0
= 1 99
refl 17
law 494
subst 493 17 0 236 495
spec 79 114 236
subst 366 0 17 496 497
intro 498
= 100 0
imp 500 76
all 501
imp 502 76
spec 192 17 236
+ 99 114
+ 505 1
+ 0 114
= 506 507
imp 508 76
all 509
imp 510 76
+ 350 1
+ 0 5
= 512 513
imp 514 76
all 515
imp 516 76
= 115 0
imp 518 76
all 519
imp 520 76
imp 517 521
+ 344 5
+ 523 1
= 524 18
imp 525 76
all 526
imp 527 76
+ 344 1
= 529 17
imp 530 76
all 531
imp 532 76
imp 528 533
all 534
spec 141 17 236
spec 535 0 536
spec 522 99 537
= 487 507
imp 539 76
all 540
imp 541 76
= 506 486
imp 543 76
all 544
imp 545 76
+ 114 344
+ 547 1
+ 344 114
= 548 549
imp 550 76
all 551
imp 552 76
+ 549 1
= 554 5
imp 555 76
all 556
imp 557 76
= 548 5
imp 559 76
all 560
imp 561 76
imp 558 562
imp 553 563
+ 0 99
+ 344 361
+ 566 1
= 567 17
imp 568 76
all 569
imp 570 76
= 567 5
imp 572 76
all 573
imp 574 76
imp 95 575
imp 571 576
all 577
+ 17 99
spec 112 579 236
spec 578 478 580
spec 564 565 581
= 579 478
= 505 1
imp 584 562
spec 97 579 236
spec 585 478 586
= 1 486
+ 1 114
= 115 589
spec 15 99 236
spec 590 17 591
refl 478
law 593
subst 588 478 579 592 594
mp 583 587 595
mp 546 582 596
= 115 507
imp 598 76
all 599
imp 600 76
= 554 344
imp 602 76
all 603
imp 604 76
= 529 5
imp 606 76
all 607
imp 608 76
imp 609 558
imp 605 610
+ 361 344
+ 612 1
= 613 17
imp 614 76
all 615
imp 616 76
= 613 5
imp 618 76
all 619
imp 620 76
imp 95 621
imp 617 622
all 623
spec 112 478 236
spec 624 99 625
spec 611 565 626
mp 491 627 236
= 99 565
= 114 1
imp 630 609
spec 97 99 236
spec 631 565 632
= 1 507
spec 3 99 236
refl 565
law 636
subst 634 565 99 635 637
mp 629 633 638
mp 601 628 639
mp 542 597 640
mp 511 538 641
mp 503 504 642
mp 492 499 643
intro 644
* 344 5
+ 646 1
= 647 114
imp 648 76
all 649
imp 650 76
= 487 646
imp 652 76
all 653
imp 654 76
* 361 17
= 554 656
imp 657 76
all 658
imp 659 76
+ 656 1
= 661 5
imp 662 76
all 663
imp 664 76
imp 665 558
imp 660 666
spec 624 239 625
spec 667 99 668
= 478 239
= 486 1
imp 671 558
spec 97 478 236
spec 672 239 673
= 1 646
refl 239
law 676
subst 675 239 478 236 677
mp 670 674 678
mp 655 669 679
* 344 17
+ 681 1
= 682 114
imp 683 76
all 684
imp 685 76
= 647 681
imp 687 76
all 688
imp 689 76
* 361 99
= 661 691
imp 692 76
all 693
imp 694 76
+ 691 1
= 696 5
imp 697 76
all 698
imp 699 76
imp 700 665
imp 695 701
v n7
* 703 99
+ 704 1
= 705 17
imp 706 76
all 707
imp 708 76
= 705 5
imp 710 76
all 711
imp 712 76
imp 95 713
imp 709 714
all 715
spec 112 239 236
spec 716 237 717
spec 702 99 718
= 529 344
imp 720 76
all 721
imp 722 76
+ 361 1
= 724 361
imp 725 76
all 726
imp 727 76
* 361 5
= 661 729
imp 730 76
all 731
imp 732 76
imp 95 733
imp 728 734
+ 703 1
= 736 703
imp 737 76
all 738
imp 739 76
* 703 17
+ 741 1
* 703 5
= 742 743
imp 744 76
all 745
imp 746 76
imp 95 747
imp 740 748
all 749
v n8
+ 751 1
= 752 99
imp 753 76
all 754
imp 755 76
* 751 17
+ 757 1
= 758 122
imp 759 76
all 760
imp 761 76
imp 95 762
imp 756 763
all 764
all 765
spec 131 114 236
spec 766 114 767
spec 750 1 768
spec 735 5 769
spec 84 114 236
mp 723 770 771
imp 108 76
= 8 99
imp 774 76
all 775
imp 776 76
imp 773 777
spec 173 5 236
spec 778 1 779
mp 167 780 236
mp 171 772 781
mp 690 719 782
= 237 99
= 681 1
imp 785 700
spec 97 237 236
spec 786 99 787
mp 784 788 236
mp 686 783 789
mp 651 680 790
mp 491 645 791
mp 485 236 792
intro 793
= 362 114
imp 795 76
all 796
imp 797 76
spec 796 1 236
+ 114 345
= 800 486
+ 1 729
= 802 589
= 729 114
imp 803 804
+ 1 741
= 806 13
= 741 5
imp 807 808
all 809
spec 46 345 236
spec 810 99 811
spec 805 114 812
+ 344 729
= 814 1
+ 681 345
+ 691 729
= 817 1
* 344 25
* 361 133
= 820 1
= 820 362
refl 819
law 823
subst 822 25 5 236 824
subst 821 646 486 236 825
= 1 820
* 361 100
+ 691 362
= 828 829
* 703 8
* 703 1
+ 743 832
= 831 833
all 834
spec 67 344 236
spec 835 17 836
spec 830 1 837
subst 827 819 816 838 824
subst 818 819 486 826 839
= 814 802
= 1 691
refl 681
law 843
subst 842 681 114 236 844
refl 800
law 846
subst 841 114 681 845 847
subst 815 816 486 840 848
mp 801 813 849
mp 482 799 850
intro 851
mp 798 236 852
intro 853
gen 854
mp 94 236 855
intro 856
dne 857
mp 485 236 858
intro 859
mp 167 794 860
intro 861
dne 862
mp 485 236 863
intro 864
gen 865
mp 481 236 866
intro 867
dne 868
mp 440 236 869
intro 870
gen 871
mp 197 236 872
intro 873
dne 874
intro 875
intro 876
gen 877
gen 878
gen 879
mp 211 477 880
intro 881
spec 186 1 236
spec 185 0 883
mp 191 884 236
spec 89 1 236
mp 89 885 886
intro 887
gen 888
mp 193 882 889
intro 890
= 144 17
imp 892 76
all 893
imp 894 76
spec 156 5 236
s 99
+ 897 1
= 898 17
imp 899 76
all 900
imp 901 76
= 898 5
imp 903 76
all 904
imp 905 76
imp 95 906
imp 902 907
s 114
+ 909 1
= 910 17
imp 911 76
all 912
imp 913 76
= 910 5
imp 915 76
all 916
imp 917 76
imp 95 918
imp 914 919
all 920
spec 112 6 236
spec 921 1 922
spec 908 5 923
imp 281 76
imp 925 906
imp 108 926
spec 182 5 236
spec 927 1 928
mp 95 929 236
mp 175 930 236
mp 179 924 931
mp 171 932 236
mp 895 896 933
intro 934
dne 935
intro 936
intro 937
gen 938
gen 939
mp 187 891 940
intro 941
spec 165 1 236
mp 159 943 236
= 910 99
imp 945 76
all 946
imp 947 76
spec 946 1 236
+ 909 5
= 950 1
+ 114 17
= 1 952
refl 133
law 954
subst 953 133 17 236 955
subst 493 17 133 956 495
= 950 115
= 1 17
refl 5
law 960
subst 959 5 160 236 961
s 0
+ 1 99
+ 963 964
+ 99 160
+ 114 6
= 1 967
= 967 1
+ 963 1
+ 99 970
+ 963 5
+ 114 972
= 973 1
+ 963 100
+ 963 350
= 976 970
spec 590 1 591
refl 975
law 979
subst 977 100 964 978 980
+ 114 970
+ 963 115
= 982 983
+ 344 8
+ 5 529
= 985 986
all 987
spec 34 99 236
spec 988 963 989
spec 984 1 990
subst 974 975 965 981 991
= 967 115
= 6 1
+ 1 963
spec 15 1 236
spec 14 963 996
+ 5 963
= 1 998
= 998 1
+ 1 0
s 1001
s 305
= 1003 160
add0 1
law 1005
refl 1002
law 1007
subst 1004 1001 1 1006 1008
addS 1 0
law 1010
subst 1000 1002 160 1009 1011
refl 995
law 1013
subst 999 995 160 1012 1014
subst 994 995 970 997 1015
refl 966
law 1017
subst 993 160 970 1016 1018
subst 969 971 965 992 1019
subst 968 966 965 1020 1018
+ 963 99
+ 1022 1
+ 963 114
+ 1024 5
= 1025 1
+ 1024 1
= 1027 983
+ 972 1
+ 963 8
= 1029 1030
all 1031
spec 23 963 236
spec 1032 99 1033
spec 1028 1 1034
subst 1026 975 965 981 1035
= 950 13
= 909 1
+ 99 963
spec 590 963 591
+ 114 963
= 1 1041
= 1041 1
+ 99 0
s 1044
+ 114 0
s 1046
= 1047 160
add0 99
law 1049
refl 1045
law 1051
subst 1048 1044 99 1050 1052
addS 99 0
law 1054
subst 1043 1045 897 1053 1055
refl 1039
law 1057
subst 1042 1039 897 1056 1058
subst 1038 1039 1022 1040 1059
refl 898
law 1061
subst 1037 897 1022 1060 1062
subst 951 1023 965 1036 1063
subst 951 965 966 1021 1064
subst 958 160 5 962 1065
subst 951 133 17 957 1066
mp 899 949 1067
intro 1068
mp 948 236 1069
intro 1070
gen 1071
mp 163 944 1072
intro 1073
dne 1074
mp 902 236 1075
intro 1076
= 99 1
= 99 100
= 1 5
refl 1
law 1081
subst 1080 1 0 236 1082
= 1 1044
+ 17 0
add0 17
law 1086
refl 1085
law 1088
subst 1084 1085 17 1087 1089
subst 1079 0 1 1083 1090
subst 1078 25 5 236 1091
mp 37 236 1092
intro 1093
dne 1094
mp 902 236 1095
intro 1096
mp 159 1077 1097
intro 1098
dne 1099
mp 902 236 1100
intro 1101
gen 1102
mp 94 236 1103
intro 1104
dne 1105
intro 1106
intro 1107
gen 1108
gen 1109
mp 183 942 1110
intro 1111
imp 179 76
= 8 143
imp 1114 76
all 1115
imp 1116 76
imp 1113 1117
all 1118
imp 173 1119
all 1120
imp 89 76
imp 1122 191
all 1123
ind 173
mp 89 236 886
intro 1126
dne 1127
intro 1128
gen 1129
mp 1124 1125 1130
= 25 897
imp 1132 76
all 1133
imp 1134 76
= 8 909
imp 1136 76
all 1137
imp 1138 76
spec 150 1 236
spec 149 17 1140
= 115 5
imp 1142 76
all 1143
imp 1144 76
imp 1145 76
= 8 114
imp 1147 76
all 1148
imp 1149 76
imp 1146 1150
spec 1151 1 236
= 910 6
imp 1153 76
all 1154
imp 1155 76
imp 1145 1156
spec 150 17 236
spec 1157 1 1158
mp 108 1159 236
subst 918 160 5 962 1160
mp 902 236 1161
intro 1162
mp 773 1152 1163
mp 777 1141 1164
subst 1139 160 5 962 1165
mp 1135 236 1166
intro 1167
gen 1168
mp 163 944 1169
intro 1170
dne 1171
mp 1117 236 1172
intro 1173
= 8 897
imp 1175 76
all 1176
imp 1177 76
spec 89 6 236
subst 1178 0 1 1083 1179
mp 1117 236 1180
intro 1181
mp 159 1174 1182
intro 1183
dne 1184
intro 1185
gen 1186
intro 1187
gen 1188
mp 1121 1131 1189
mp 174 1112 1190
intro 1191
= 160 0
imp 1193 76
= 6 160
imp 1195 76
all 1196
imp 1197 76
imp 1194 1198
imp 165 1199
all 1200
= 0 0
imp 1202 76
= 0 160
imp 1204 76
all 1205
imp 1206 76
imp 1203 1207
ind 165
refl 0
law 1210
mp 1202 236 1211
intro 1212
dne 1213
intro 1214
mp 1208 1209 1215
= 160 160
spec 1196 1 236
refl 160
law 1219
mp 1217 1218 1220
intro 1221
intro 1222
intro 1223
gen 1224
mp 1201 1216 1225
mp 166 1192 1226
intro 1227
nz 1
law 1229
+ 5 160
= 1231 305
+ 1 6
= 1233 1001
= 6 0
imp 1234 1235
+ 1 143
= 1237 13
= 143 5
imp 1238 1239
all 1240
spec 46 160 236
spec 1241 0 1242
spec 1236 5 1243
+ 17 6
= 1245 1
+ 143 5
= 1247 1
= 1 1085
refl 305
law 1250
subst 1249 305 5 307 1251
subst 1248 5 305 1252 236
+ 963 13
= 1 1247
+ 963 17
+ 1256 5
= 1257 1
+ 963 18
= 1259 970
refl 1030
law 1261
subst 1260 8 13 468 1262
+ 1256 1
+ 963 25
= 1264 1265
spec 1032 5 1033
spec 1266 1 1267
subst 1258 1030 1254 1263 1268
= 1247 13
= 143 1
spec 466 963 467
+ 17 963
= 1 1273
= 1273 1
s 1085
= 1276 160
refl 1003
law 1278
subst 1277 305 5 307 1279
addS 5 0
law 1281
subst 1275 1003 6 1280 1282
refl 998
law 1284
subst 1274 998 6 1283 1285
subst 1271 998 972 1272 1286
refl 7
law 1288
subst 1270 6 972 1287 1289
subst 1248 1029 1254 1269 1290
subst 1255 7 1254 1291 1289
+ 5 970
+ 17 972
= 1294 1
+ 17 970
= 1296 1265
+ 99 8
+ 5 100
= 1298 1299
all 1300
spec 34 5 236
spec 1301 963 1302
spec 1297 1 1303
subst 1295 1030 1254 1263 1304
= 1245 25
refl 1231
law 1307
subst 1306 160 970 1016 1308
subst 1246 1293 1254 1305 1309
subst 1246 1254 7 1292 1310
subst 1246 7 305 1253 1311
mp 1232 1244 1312
mp 1193 1230 1313
mp 76 236 1314
intro 1315
gen 1316
mp 154 236 1317
intro 1318
dne 1319
intro 1320
gen 1321
mp 157 1228 1322
intro 1323
= 898 143
imp 1325 76
all 1326
imp 1327 76
spec 1326 1 236
+ 897 5
= 1330 160
= 1 133
refl 25
law 1333
subst 1332 25 5 236 1334
subst 959 5 25 1335 961
= 1330 1
+ 963 42
s 25
s 133
= 1 1340
= 1340 1
+ 42 963
+ 5 99
+ 1344 963
= 1345 1
+ 1 1256
= 1293 1030
spec 34 1 236
spec 33 963 1349
spec 1348 17 1350
+ 1 1273
+ 5 1039
= 1353 8
= 100 964
spec 15 17 236
spec 1355 963 1356
refl 1352
law 1358
subst 1354 1273 1256 1357 1359
+ 1344 1
= 1361 1299
spec 23 1 236
spec 22 17 1363
spec 1362 963 1364
subst 1346 1352 1347 1360 1365
subst 1346 1347 1338 1351 1366
s 42
= 1 1345
+ 42 0
s 1370
+ 1344 0
s 1372
= 1373 160
add0 42
law 1375
refl 1371
law 1377
subst 1374 1370 42 1376 1378
addS 42 0
law 1380
subst 1346 1371 1368 1379 1381
refl 1343
law 1383
subst 1369 1343 1368 1382 1384
= 1340 160
spec 1355 1 1356
refl 1339
law 1388
subst 1386 25 42 1387 1389
subst 1342 1368 1343 1385 1390
subst 1342 1343 1338 1367 1391
subst 1341 1339 1338 1392 1389
+ 1022 5
= 1394 1
+ 963 133
= 1396 970
refl 1265
law 1398
subst 1397 25 42 1387 1399
= 1023 975
spec 1032 17 1033
spec 1401 1 1402
subst 1395 1265 1338 1400 1403
= 1330 13
= 897 1
= 1 1039
= 1039 1
= 1045 160
refl 1276
law 1410
subst 1409 1085 17 1087 1411
addS 17 0
law 1413
subst 1408 1276 143 1412 1414
refl 1273
law 1416
subst 1407 1273 143 1415 1417
subst 1406 1273 1256 1357 1418
refl 144
law 1420
subst 1405 143 1256 1419 1421
subst 1337 1264 1338 1404 1422
subst 1337 1338 1339 1393 1423
subst 1331 25 5 1336 1424
mp 145 1329 1425
intro 1426
mp 1328 236 1427
intro 1428
gen 1429
mp 94 236 1430
intro 1431
dne 1432
intro 1433
gen 1434
gen 1435
mp 151 1324 1436
intro 1437
spec 117 1 236
+ 100 5
= 1440 18
= 512 100
= 350 99
imp 1442 1443
+ 344 17
+ 1445 1
= 1446 8
= 1445 5
imp 1447 1448
all 1449
spec 40 100 236
spec 1450 17 1451
spec 1444 5 1452
+ 350 17
= 1454 1
+ 1 1344
+ 952 5
= 1 1457
= 1457 1
+ 17 114
+ 1460 5
= 1461 1
+ 5 964
spec 1301 1 1302
spec 32 99 1464
+ 17 350
= 1466 25
refl 1299
law 1468
subst 1467 100 964 978 1469
+ 1460 1
+ 17 115
= 1471 1472
= 134 1298
all 1474
spec 23 5 236
spec 1475 99 1476
spec 1473 1 1477
subst 1462 1299 1463 1470 1478
subst 1462 1463 1456 1465 1479
= 1457 13
spec 590 5 591
refl 134
law 1483
subst 1481 133 1344 1482 1484
subst 1459 1361 1456 1480 1485
subst 1458 134 1456 1486 1484
+ 964 5
+ 5 114
+ 1489 17
= 1490 1
+ 1 133
+ 5 952
= 1493 8
refl 1492
law 1495
subst 1494 133 1344 1482 1496
+ 1489 1
+ 5 115
= 1498 1499
spec 22 99 1363
spec 1500 5 1501
subst 1491 1492 1456 1497 1502
= 1454 42
refl 1440
law 1505
subst 1504 100 964 978 1506
subst 1455 1488 1456 1503 1507
subst 1455 1456 134 1487 1508
subst 1455 134 18 236 1509
mp 1441 1453 1510
mp 101 1439 1511
intro 1512
mp 119 236 1513
intro 1514
gen 1515
mp 137 236 1516
intro 1517
dne 1518
intro 1519
gen 1520
gen 1521
gen 1522
mp 142 1438 1523
intro 1524
* 344 99
+ 1526 1
= 1527 120
imp 1528 76
all 1529
imp 1530 76
* 361 114
+ 1532 1
= 1533 1526
imp 1534 76
all 1535
imp 1536 76
* 5 99
+ 1538 239
+ 1526 1539
= 1540 120
spec 1535 1539 236
* 17 114
+ 1543 57
+ 1532 1544
= 1545 290
= 1 344
+ 361 17
= 1 1548
refl 523
law 1550
subst 1549 523 114 236 1551
refl 114
law 1553
subst 1547 114 523 1552 1554
* 1548 5
+ 1543 1556
+ 1532 1557
* 1548 1
= 1558 1559
= 1 350
refl 100
law 1562
subst 1561 100 17 236 1563
subst 493 17 100 1564 495
= 1558 1
* 1 344
* 99 344
+ 1538 1568
+ 1567 1569
+ 57 1570
* 523 100
* 1548 350
= 1 1573
= 1573 1
+ 5 344
* 1576 964
+ 17 361
* 1578 1489
= 1579 1
+ 57 1538
+ 1567 1568
+ 1581 1582
* 5 17
+ 1584 1543
* 5 361
* 114 361
+ 1586 1587
+ 1585 1588
= 1589 1
+ 1538 1582
+ 57 1591
+ 1543 1588
+ 1584 1593
+ 1584 1
= 1594 1595
+ 1586 1
+ 1543 1597
+ 1543 1
+ 1586 1599
= 1598 1600
+ 1568 8
+ 1568 1
+ 5 1603
= 1602 1604
all 1605
spec 34 1538 236
spec 1606 1567 1607
spec 1601 1568 1608
refl 1592
law 1610
subst 1596 1591 1570 1609 1611
+ 1585 1
+ 1584 1599
= 1613 1614
* 17 99
+ 1616 5
+ 1617 1
+ 1616 8
= 1618 1619
all 1620
spec 23 57 236
spec 1621 1538 1622
spec 1615 1582 1623
subst 1590 1592 1571 1612 1624
* 5 964
* 344 964
+ 1626 1627
* 17 1489
* 361 1489
+ 1629 1630
= 1631 1
+ 1581 1627
+ 1585 1630
= 1634 1613
= 1630 1
+ 345 1526
+ 729 1532
= 1638 1
+ 1567 1526
+ 1586 1532
= 1641 1597
* 1 361
= 362 1643
spec 59 344 236
spec 1644 99 1645
refl 1640
law 1647
subst 1642 1526 1568 1646 1648
+ 1 1532
= 1638 1650
spec 1644 1 1645
refl 1637
law 1653
subst 1651 345 1567 1652 1654
subst 1639 1640 1582 1649 1655
* 361 8
+ 729 362
= 1657 1658
spec 835 1 836
spec 1659 99 1660
subst 1636 1637 1582 1656 1661
refl 1633
law 1663
subst 1635 1627 1582 1662 1664
+ 1 1630
= 1631 1666
= 1629 1
+ 52 1538
+ 62 1543
+ 1 1543
= 1670 1671
= 63 283
spec 59 5 236
spec 1673 1 1674
refl 1669
law 1676
subst 1672 52 57 1675 1677
* 99 8
+ 122 194
= 1679 1680
all 1681
spec 67 5 236
spec 1682 1 1683
spec 65 99 1684
subst 1668 1669 1581 1678 1685
refl 1628
law 1687
subst 1667 1626 1581 1686 1688
subst 1632 1633 1583 1665 1689
* 1578 1
+ 63 362
= 1691 1692
* 133 1
+ 194 52
= 1694 1695
all 1696
spec 73 5 236
spec 1697 344 1698
spec 1693 964 1699
subst 1580 1628 1583 1690 1700
subst 1580 1583 1571 1625 1701
* 1576 100
* 1578 350
= 1704 1691
refl 1703
law 1706
subst 1705 100 964 978 1707
* 1 350
= 1573 1709
+ 1 361
= 724 1711
spec 15 344 236
spec 1712 5 1713
refl 1572
law 1715
subst 1710 523 1576 1714 1716
subst 1575 1703 1577 1708 1717
subst 1575 1577 1571 1702 1718
subst 1574 1572 1571 1719 1716
+ 1567 1538
+ 57 1721
+ 1568 1722
+ 1586 1543
+ 1584 1724
+ 1587 1725
= 1726 1
+ 1568 1721
+ 57 1728
+ 1587 1724
+ 1584 1730
= 1731 1595
= 1730 1
+ 1568 1538
+ 1567 1734
+ 1587 1543
+ 1586 1736
= 1737 1597
+ 1587 1
+ 1 1587
= 1739 1740
spec 15 1568 236
spec 1741 1538 1742
refl 1735
law 1744
subst 1738 1734 1569 1743 1745
+ 1587 1597
+ 1586 1739
= 1747 1748
* 344 703
+ 1750 8
+ 1750 1
+ 5 1752
= 1751 1753
all 1754
spec 34 1568 236
spec 1755 1567 1756
spec 1749 1538 1757
subst 1733 1735 1570 1746 1758
refl 1729
law 1760
subst 1732 1728 1570 1759 1761
+ 1587 1595
+ 1584 1739
= 1763 1764
spec 1755 57 1756
spec 1765 1721 1766
subst 1727 1729 1571 1762 1767
* 523 1
+ 1538 1769
+ 1568 1770
+ 1587 1557
= 1772 1739
= 1557 1
+ 57 1567
+ 1538 1775
+ 1584 1586
+ 1543 1777
= 1778 1
+ 1538 1567
+ 57 1780
+ 1543 1586
+ 1584 1782
= 1783 1595
= 1599 1671
spec 15 1538 236
spec 1785 1567 1786
refl 1781
law 1788
subst 1784 1780 1721 1787 1789
+ 1543 1595
= 1791 1614
spec 1606 57 1607
spec 1792 1567 1793
subst 1779 1781 1722 1790 1794
= 1557 1599
= 1556 1
* 1576 1
* 1578 5
= 1799 1
+ 52 345
+ 62 729
= 1802 1
+ 57 345
+ 1584 729
= 1805 1595
refl 1804
law 1807
subst 1806 345 1567 1652 1808
= 1802 802
refl 1801
law 1811
subst 1810 52 57 1675 1812
subst 1803 1804 1775 1809 1813
spec 1693 1 1699
subst 1800 1801 1775 1814 1815
= 1556 57
refl 1769
law 1818
subst 1817 523 1576 1714 1819
subst 1797 1798 1775 1816 1820
refl 1770
law 1822
subst 1796 1769 1775 1821 1823
subst 1774 1776 1722 1795 1824
refl 1771
law 1826
subst 1773 1770 1722 1825 1827
+ 1 1557
= 1558 1829
+ 1526 1770
refl 1831
law 1832
subst 1830 1526 1568 1646 1833
subst 1566 1771 1723 1828 1834
subst 1566 1723 1571 1768 1835
subst 1566 1571 1572 1720 1836
subst 1560 100 17 1565 1837
subst 1546 523 114 1555 1838
mp 1541 1542 1839
intro 1840
mp 1537 236 1841
intro 1842
gen 1843
mp 103 236 1844
intro 1845
dne 1846
mp 1531 236 1847
intro 1848
gen 1849
mp 118 236 1850
intro 1851
dne 1852
intro 1853
intro 1854
gen 1855
gen 1856
gen 1857
gen 1858
mp 132 1525 1859
intro 1860
= 115 17
imp 1862 76
all 1863
imp 1864 76
= 529 99
imp 1866 76
all 1867
imp 1868 76
+ 114 8
= 1870 17
spec 1867 8 236
+ 344 18
= 1873 1
= 1873 13
= 1 114
= 1 1445
refl 350
law 1878
subst 1877 350 99 236 1879
refl 99
law 1881
subst 1876 99 350 1880 1882
+ 1 1489
+ 1445 5
= 1 1885
= 1885 1
+ 17 344
+ 1888 5
= 1889 1
+ 5 589
spec 32 114 1464
+ 17 523
= 1893 25
+ 1 344
= 529 1895
spec 15 114 236
spec 1896 1 1897
refl 1499
law 1899
subst 1894 115 589 1898 1900
+ 1888 1
+ 17 529
= 1902 1903
spec 1475 114 1476
spec 1904 1 1905
subst 1890 1499 1891 1901 1906
subst 1890 1891 1884 1892 1907
= 1885 13
spec 1896 5 1897
refl 512
law 1911
subst 1909 350 1489 1910 1912
subst 1887 1498 1884 1908 1913
subst 1886 512 1884 1914 1912
+ 114 13
+ 344 432
= 1917 1
+ 1 350
+ 5 1445
= 1920 8
refl 1919
law 1922
subst 1921 350 1489 1910 1923
+ 361 8
+ 5 724
= 1925 1926
all 1927
spec 34 114 236
spec 1928 1 1929
spec 987 5 1930
subst 1918 1919 1884 1924 1931
= 1873 529
refl 1870
law 1934
subst 1933 8 13 468 1935
subst 1874 1916 1884 1932 1936
subst 1874 1884 512 1915 1937
subst 1875 350 99 1883 1938
subst 1874 100 17 1565 1939
mp 1871 1872 1940
intro 1941
mp 1869 236 1942
intro 1943
gen 1944
mp 103 236 1945
intro 1946
dne 1947
mp 1865 236 1948
intro 1949
gen 1950
mp 103 236 1951
intro 1952
dne 1953
intro 1954
intro 1955
gen 1956
gen 1957
gen 1958
mp 113 1861 1959
intro 1960
= 305 1
spec 93 0 236
= 1085 1
subst 1964 5 1 236 307
mp 1962 1963 1965
intro 1966
intro 1967
gen 1968
gen 1969
mp 98 1961 1970
intro 1971
spec 87 1 236
spec 3 1 236
mp 3 1973 1974
intro 1975
gen 1976
mp 90 1972 1977
intro 1978
= 1001 1
spec 82 0 236
mp 1980 1981 1006
intro 1982
gen 1983
mp 85 1979 1984
intro 1985
* 1 0
= 1987 0
spec 77 0 236
mul0 1
law 1990
mp 1988 1989 1991
intro 1992
gen 1993
mp 80 1986 1994
intro 1995
* 478 5
= 1997 1
* 1 18
* 5 478
= 2000 1
+ 283 57
+ 1538 1584
= 2003 1
+ 63 57
+ 122 1584
+ 122 1
= 2006 2007
spec 59 1 236
spec 58 5 2009
refl 2005
law 2011
subst 2008 57 52 2010 2012
+ 1 1584
= 2003 2014
spec 58 17 2009
refl 2002
law 2017
subst 2015 283 63 2016 2018
subst 2004 2005 70 2013 2019
* 5 100
+ 1538 52
= 2021 2022
spec 67 1 236
spec 66 17 2024
spec 2023 5 2025
subst 2001 2002 70 2020 2026
* 478 1
* 1 478
= 2028 2029
spec 59 18 236
spec 2030 1 2031
subst 1998 1999 70 2027 2032
gen 2033
gen 2034
gen 2035
mp 74 1996 2036
intro 2037
* 17 1231
* 17 160
+ 62 2040
= 2039 2041
imp 65 2042
all 2043
* 5 1001
* 5 0
+ 52 2046
= 2045 2047
ind 65
* 17 305
= 2050 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2054 2055
= 1 275
mul0 5
law 2058
refl 2046
law 2060
subst 2057 2046 0 2059 2061
refl 2053
law 2063
subst 2056 0 2046 2062 2064
= 1 2054
add0 52
law 2067
subst 2066 2053 52 2068 2064
subst 2052 2053 2047 2065 2069
= 2050 63
refl 2045
law 2072
subst 2071 1001 1 1006 2073
subst 2051 52 2047 2070 2074
mp 2048 2049 2075
* 99 1245
= 2077 1
* 17 9
s 18
* 99 2080
= 2081 1
+ 61 17
* 99 18
+ 2084 99
= 2085 1
+ 64 17
* 99 17
+ 2088 122
+ 2089 99
= 2090 1
+ 63 17
+ 62 2092
+ 122 99
+ 2088 2094
+ 2088 1
= 2095 2096
* 99 6
= 1 2098
mulS 17 1
law 2100
refl 2040
law 2102
subst 2099 2040 2092 2101 2103
refl 2093
law 2105
subst 2097 2092 2040 2104 2106
+ 2089 1
+ 2088 2007
= 2108 2109
* 114 99
+ 2111 5
+ 2112 1
+ 2111 8
= 2113 2114
all 2115
spec 23 62 236
spec 2116 63 2117
spec 2110 17 2118
subst 2091 2093 2041 2107 2119
= 2085 964
refl 2083
law 2122
subst 2121 61 64 236 2123
subst 2086 2087 2041 2120 2124
mulS 17 8
law 2126
subst 2082 2083 2041 2125 2127
= 2077 194
addS 5 1
law 2130
refl 2039
law 2132
subst 2129 1231 9 2131 2133
subst 2078 2079 2041 2128 2134
intro 2135
gen 2136
mp 2044 2076 2137
gen 2138
gen 2139
mp 68 2038 2140
intro 2141
* 5 160
* 160 5
= 2143 2144
imp 58 2145
all 2146
= 1987 48
ind 58
= 2046 1
* 0 5
= 1 2151
spec 49 1 236
refl 48
law 2154
subst 2152 48 0 2153 2155
subst 2150 0 48 2156 1991
mp 2148 2149 2157
* 17 6
= 2159 1
+ 52 5
+ 62 17
= 2162 1
+ 57 5
* 6 17
= 1 2165
spec 55 1 236
spec 54 5 2167
refl 2144
law 2169
subst 2166 2144 2164 2168 2170
= 2162 42
refl 2161
law 2173
subst 2172 52 57 236 2174
subst 2163 2164 2144 2171 2175
mulS 5 1
law 2177
subst 2160 2161 2144 2176 2178
intro 2179
gen 2180
mp 2147 2158 2181
gen 2182
mp 60 2142 2183
intro 2184
* 6 160
+ 2143 160
= 2186 2187
imp 54 2188
all 2189
* 160 0
+ 1987 0
= 2191 2192
ind 54
* 6 0
= 2195 1
= 0 1
+ 2046 0
= 1 2198
add0 1987
law 2200
refl 2192
law 2202
subst 2199 2192 1987 2201 2203
= 1 2046
refl 1987
law 2206
subst 2205 1987 0 1991 2207
subst 2197 1987 2192 2204 2208
mul0 160
law 2210
subst 2196 0 2192 2209 2211
mp 2193 2194 2212
* 143 6
= 2214 1
+ 51 6
* 143 5
+ 2217 143
= 2218 1
+ 53 6
+ 62 5
+ 2221 143
= 2222 1
+ 53 5
s 2224
+ 2221 17
s 2226
= 2227 1
+ 2161 1
s 2229
+ 2162 5
s 2231
= 2232 1
+ 2161 160
+ 2162 6
= 2235 1233
= 1 2159
refl 2143
law 2238
subst 2237 2143 2161 2178 2239
refl 2234
law 2241
subst 2236 2161 2143 2240 2242
= 1 2235
addS 2161 1
law 2245
subst 2244 2234 2230 2246 2242
subst 2233 2234 2187 2243 2247
= 2227 160
+ 2221 1
+ 2055 5
= 2250 2251
+ 2088 5
+ 2253 1
+ 2096 5
= 2254 2255
all 2256
spec 29 52 236
spec 2257 1 2258
spec 2252 5 2259
refl 2225
law 2261
subst 2249 2224 2229 2260 2262
subst 2228 2230 2187 2248 2263
addS 53 5
law 2265
subst 2223 2225 2187 2264 2266
= 2218 1237
refl 2216
law 2269
subst 2268 51 53 236 2270
subst 2219 2220 2187 2267 2271
mulS 6 1
law 2273
subst 2215 2216 2187 2272 2274
intro 2275
gen 2276
mp 2190 2213 2277
gen 2278
mp 56 2185 2279
intro 2280
* 0 160
= 2282 0
imp 49 2283
all 2284
* 0 0
= 2286 0
ind 49
mul0 0
law 2289
mp 2287 2288 2290
* 0 6
= 2292 1
+ 48 0
+ 2151 0
= 2295 1
add0 48
law 2297
subst 2296 48 0 236 2298
mulS 0 1
law 2300
subst 2293 2294 0 2299 2301
intro 2302
gen 2303
mp 2285 2291 2304
mp 50 2281 2305
intro 2306
= 100 25
= 99 17
imp 2308 2309
= 115 8
= 114 5
imp 2311 2312
all 2313
spec 40 17 236
spec 2314 5 2315
spec 2310 1 2316
= 133 1
= 1344 1
spec 14 5 996
subst 2319 13 8 2320 236
subst 2318 42 8 2321 1387
mp 36 2317 2322
intro 2323
gen 2324
gen 2325
gen 2326
mp 47 2307 2327
intro 2328
+ 17 160
= 2330 1231
imp 2331 37
imp 38 2332
all 2333
= 305 1001
imp 2335 91
ind 38
subst 1964 1001 1 1006 236
subst 281 305 1 2338 1252
intro 2339
mp 2336 2337 2340
= 1339 9
inj 25 8
law 2343
+ 99 6
= 2345 1
subst 2346 1231 9 2131 236
= 1 2345
addS 17 1
law 2349
refl 2330
law 2351
subst 2348 2330 1339 2350 2352
subst 1342 2330 9 2347 2353
mp 2342 2344 2354
mp 36 236 2355
intro 2356
intro 2357
gen 2358
mp 2334 2341 2359
gen 2360
gen 2361
mp 41 2329 2362
intro 2363
+ 99 18
= 2365 1
+ 478 5
= 2367 1
+ 432 1
+ 579 1
+ 17 100
= 2370 2371
spec 1475 17 1476
spec 2372 1 2373
= 2367 13
spec 1355 5 1356
refl 19
law 2377
subst 2375 18 432 2376 2378
subst 2368 2369 31 2374 2379
= 1 2367
+ 478 1
+ 99 25
= 2382 2383
= 512 1870
all 2385
spec 23 17 236
spec 2386 5 2387
spec 2384 1 2388
subst 2381 19 20 2389 2378
subst 2366 19 31 2380 2390
gen 2391
gen 2392
gen 2393
mp 35 2364 2394
intro 2395
+ 17 13
+ 133 17
= 1 2398
spec 2386 1 2387
spec 1474 5 2400
refl 26
law 2402
subst 2399 26 2397 2401 2403
= 2365 100
refl 20
law 2406
subst 2405 8 13 468 2407
subst 2366 2397 26 2404 2408
subst 2368 20 26 2409 2389
gen 2410
gen 2411
gen 2412
mp 30 2396 2413
intro 2414
+ 18 160
+ 17 1231
= 2416 2417
imp 21 2418
all 2419
+ 8 0
+ 5 1001
= 2421 2422
ind 21
+ 18 0
= 2425 1
= 18 25
= 1 305
refl 1001
law 2429
subst 2428 1001 1 1006 2430
refl 8
law 2432
subst 2427 1 1001 2431 2433
add0 8
law 2435
subst 2426 8 2422 2434 2436
mp 2423 2424 2437
+ 478 6
= 2439 1
s 19
s 2367
= 2442 1
s 20
s 2365
= 2445 1
+ 17 9
+ 99 2080
= 2448 100
= 1 1245
subst 2450 1231 9 2131 1308
refl 2447
law 2452
subst 2449 9 1231 2451 2453
= 1 2448
addS 17 8
law 2456
subst 2455 2447 2444 2457 2453
subst 2446 2447 2417 2454 2458
= 2442 160
refl 2441
law 2461
subst 2460 19 20 236 2462
subst 2443 2444 2417 2459 2463
addS 18 1
law 2465
subst 2440 2441 2417 2464 2466
intro 2467
gen 2468
mp 2420 2438 2469
gen 2470
gen 2471
mp 24 2415 2472
intro 2473
+ 160 5
= 1231 2475
imp 14 2476
all 2477
= 1001 2
ind 14
= 1 513
refl 2
law 2482
subst 2481 2 1 1974 2483
subst 1962 1 2 2484 1006
mp 2479 2480 2485
= 2080 1
s 13
+ 6 17
= 1 2489
spec 11 1 236
spec 10 5 2491
refl 2475
law 2493
subst 2490 2475 2488 2492 2494
= 2080 160
refl 9
law 2497
subst 2496 8 13 236 2498
subst 2487 2488 2475 2495 2499
subst 1246 9 2475 2500 2131
intro 2501
gen 2502
mp 2478 2486 2503
gen 2504
mp 16 2474 2505
intro 2506
+ 6 160
s 1231
= 2508 2509
imp 10 2510
all 2511
+ 160 0
= 2513 1002
ind 10
+ 6 0
= 2516 1
subst 1195 1 1001 2431 1220
add0 160
law 2519
subst 2517 160 1002 2518 2520
mp 2514 2515 2521
+ 143 6
= 2523 1
s 7
s 1247
= 2526 1
s 9
s 2080
= 2529 160
refl 2528
law 2531
subst 2530 9 1231 2451 2532
= 2526 160
refl 2525
law 2535
subst 2534 7 9 236 2536
subst 2527 2528 2509 2533 2537
addS 6 1
law 2539
subst 2524 2525 2509 2538 2540
intro 2541
gen 2542
mp 2512 2522 2543
gen 2544
mp 12 2507 2545
intro 2546
+ 0 160
= 2548 160
imp 3 2549
all 2550
+ 0 0
= 2552 0
ind 3
add0 0
law 2555
mp 2553 2554 2556
+ 0 6
= 2558 1
s 2
s 513
= 2561 160
refl 2560
law 2563
subst 2562 2 1 236 2564
addS 0 1
law 2566
subst 2559 2560 160 2565 2567
intro 2568
gen 2569
mp 2551 2557 2570
mp 4 2547 2571"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))))))) :=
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
