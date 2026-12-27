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
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
* 9 1
= 10 3
imp 11 5
all 12
imp 13 5
imp 8 14
imp 14 8
imp 16 5
imp 15 17
imp 18 5
all 19
= 1 3
imp 20 21
all 22
all 23"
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
hyp
spec 212 1 214
spec 211 5 215
= 70 17
imp 217 89
all 218
imp 219 89
imp 209 220
imp 220 209
imp 222 89
imp 221 223
* 112 1
= 225 5
imp 226 89
all 227
imp 228 89
imp 195 229
imp 229 195
imp 231 89
imp 230 232
imp 233 89
spec 234 5 214
mp 222 214 214
intro 236
intro 237
mp 224 235 238
intro 239
dne 240
spec 92 5 214
mp 220 241 242
mp 209 216 243
imp 92 195
imp 195 92
imp 246 89
imp 245 247
spec 234 1 214
mp 245 214 214
intro 250
intro 251
mp 248 249 252
intro 253
dne 254
spec 92 1 214
mp 92 255 256
mp 195 244 257
intro 258
gen 259
gen 260
intro 261
= 5 0
imp 263 89
= 8 112
imp 265 89
all 266
imp 267 89
= 17 1
imp 268 269
imp 121 270
spec 178 5 214
spec 271 1 272
imp 153 121
imp 229 274
spec 198 5 214
spec 275 1 276
mp 195 277 214
mp 153 278 214
mp 108 273 279
spec 198 1 214
spec 197 5 281
mp 209 282 214
mp 264 283 214
mp 175 280 284
mp 104 214 285
intro 286
= 1 5
= 1 17
refl 5
law 290
subst 289 5 0 214 291
subst 104 0 5 292 214
intro 293
= 48 17
imp 295 89
all 296
imp 297 89
spec 204 5 214
= 59 112
imp 300 89
all 301
imp 302 89
subst 303 1 0 214 214
mp 298 299 304
mp 263 294 305
refl 1
law 307
subst 288 1 5 306 308
mp 104 214 309
intro 310
mp 153 287 311
intro 312
dne 313
mp 104 214 314
intro 315
subst 288 1 0 214 308
subst 269 0 1 317 214
intro 318
spec 204 1 214
subst 209 5 0 214 214
mp 203 320 321
mp 152 319 322
mp 104 214 323
intro 324
mp 264 316 325
intro 326
dne 327
intro 328
intro 329
gen 330
gen 331
mp 213 262 332
intro 333
spec 49 1 214
* 0 5
= 1 336
refl 48
law 338
subst 337 48 5 214 339
subst 269 48 0 335 340
mp 263 214 341
intro 342
gen 343
mp 202 214 344
intro 345
dne 346
intro 347
gen 348
mp 205 334 349
intro 350
+ 135 1
= 352 17
imp 353 89
all 354
imp 355 89
= 113 135
imp 357 89
all 358
imp 359 89
= 128 133
imp 361 89
all 362
imp 363 89
= 134 5
imp 365 89
all 366
imp 367 89
= 128 5
imp 369 89
all 370
imp 371 89
imp 368 372
imp 364 373
v n5
+ 375 1
= 376 17
imp 377 89
all 378
imp 379 89
= 376 5
imp 381 89
all 382
imp 383 89
imp 108 384
imp 380 385
all 386
spec 125 17 214
spec 387 70 388
spec 374 5 389
* 127 5
= 128 391
imp 392 89
all 393
imp 394 89
imp 184 395
spec 190 17 214
spec 396 1 397
= 0 1
imp 399 89
imp 400 184
imp 102 401
spec 170 0 214
spec 402 1 403
spec 102 1 214
mp 102 404 405
refl 0
law 407
subst 152 0 1 214 408
mp 152 214 409
intro 410
mp 400 406 411
mp 184 398 412
mp 360 390 413
= 135 1
imp 415 368
spec 110 70 214
spec 416 5 417
mp 192 418 214
mp 356 414 419
intro 420
* 17 0
mul0 17
law 423
= 135 225
refl 70
law 426
subst 425 1 0 214 427
subst 415 422 0 424 428
= 1 135
subst 430 70 5 214 427
subst 269 70 0 429 431
mp 263 214 432
intro 433
mp 153 421 434
mp 117 214 435
intro 436
gen 437
mp 194 214 438
intro 439
dne 440
intro 441
intro 442
gen 443
gen 444
mp 199 351 445
intro 446
* 17 51
+ 448 1
= 449 69
imp 450 89
all 451
imp 452 89
= 25 448
imp 454 89
all 455
imp 456 89
* 112 51
= 113 458
imp 459 89
all 460
imp 461 89
+ 458 1
= 463 5
imp 464 89
all 465
imp 466 89
imp 467 121
imp 462 468
= 128 17
imp 470 89
all 471
imp 472 89
imp 108 372
imp 473 474
all 475
* 5 51
spec 125 5 214
spec 476 477 478
spec 469 59 479
= 5 477
imp 269 121
spec 110 5 214
spec 482 477 483
= 1 448
spec 53 5 214
refl 477
law 487
subst 485 477 5 486 488
mp 481 484 489
mp 457 480 490
= 25 17
imp 492 89
all 493
imp 494 89
= 113 112
imp 496 89
all 497
imp 498 89
= 463 135
imp 500 89
all 501
imp 502 89
imp 184 503
imp 499 504
= 128 127
imp 506 89
all 507
imp 508 89
= 134 391
imp 510 89
all 511
imp 512 89
imp 108 513
imp 509 514
all 515
= 376 112
imp 517 89
all 518
imp 519 89
* 375 17
+ 521 1
= 522 135
imp 523 89
all 524
imp 525 89
imp 108 526
imp 520 527
all 528
all 529
spec 144 5 214
spec 530 5 531
spec 516 51 532
spec 505 1 533
spec 97 5 214
mp 495 534 535
mp 184 536 214
mp 453 491 537
intro 538
gen 539
gen 540
mp 191 447 541
intro 542
= 163 17
imp 544 89
all 545
imp 546 89
spec 150 5 214
s 112
+ 549 1
= 550 17
imp 551 89
all 552
imp 553 89
= 550 5
imp 555 89
all 556
imp 557 89
imp 108 558
imp 554 559
s 127
+ 561 1
= 562 17
imp 563 89
all 564
imp 565 89
= 562 5
imp 567 89
all 568
imp 569 89
imp 108 570
imp 566 571
all 572
spec 125 6 214
spec 573 1 574
spec 560 5 575
imp 269 89
imp 577 558
imp 121 578
spec 170 5 214
spec 579 1 580
mp 108 581 214
mp 161 582 214
mp 167 576 583
mp 175 584 214
mp 547 548 585
intro 586
dne 587
intro 588
intro 589
gen 590
gen 591
mp 179 543 592
intro 593
spec 159 1 214
mp 153 595 214
= 562 112
imp 597 89
all 598
imp 599 89
spec 598 1 214
+ 561 5
= 602 1
+ 112 5
= 1 112
+ 127 17
= 1 606
refl 604
law 608
subst 607 604 17 214 609
refl 17
law 611
subst 605 17 604 610 612
= 602 128
subst 289 5 154 214 291
+ 1 112
+ 51 616
+ 112 154
+ 127 6
= 1 619
= 619 1
+ 112 180
+ 51 5
+ 127 623
= 624 1
+ 51 113
+ 127 5
+ 51 627
= 628 180
+ 1 127
= 128 630
spec 15 112 214
spec 631 1 632
refl 626
law 634
subst 629 113 616 633 635
+ 127 180
+ 51 128
= 637 638
+ 375 8
+ 5 376
= 640 641
all 642
spec 34 112 214
spec 643 51 644
spec 639 1 645
subst 625 626 617 636 646
= 619 128
= 6 1
+ 1 51
spec 15 1 214
spec 14 51 651
+ 5 51
= 1 653
= 653 1
+ 1 0
s 656
+ 5 0
s 658
= 659 154
add0 1
law 661
refl 657
law 663
subst 660 656 1 662 664
addS 1 0
law 666
subst 655 657 154 665 667
refl 650
law 669
subst 654 650 154 668 670
subst 649 650 180 652 671
refl 618
law 673
subst 648 154 180 672 674
subst 621 622 617 647 675
subst 620 618 617 676 674
+ 51 112
+ 678 1
+ 51 127
+ 680 5
= 681 1
+ 680 1
= 683 638
+ 623 1
+ 51 8
= 685 686
all 687
spec 23 51 214
spec 688 112 689
spec 684 1 690
subst 682 626 617 636 691
= 602 13
= 561 1
+ 112 51
spec 631 51 632
+ 127 51
= 1 697
= 697 1
+ 112 0
s 700
+ 127 0
s 702
= 703 154
add0 112
law 705
refl 701
law 707
subst 704 700 112 706 708
addS 112 0
law 710
subst 699 701 549 709 711
refl 695
law 713
subst 698 695 549 712 714
subst 694 695 678 696 715
refl 550
law 717
subst 693 549 678 716 718
subst 603 679 617 692 719
subst 603 617 618 677 720
subst 614 154 5 615 721
subst 603 604 17 613 722
mp 551 601 723
intro 724
mp 600 214 725
intro 726
gen 727
mp 157 596 728
intro 729
dne 730
mp 554 214 731
intro 732
= 112 1
= 112 113
= 1 700
+ 17 0
add0 17
law 738
refl 737
law 740
subst 736 737 17 739 741
subst 735 0 1 317 742
subst 734 25 5 214 743
mp 37 214 744
intro 745
dne 746
mp 554 214 747
intro 748
mp 153 733 749
intro 750
dne 751
mp 554 214 752
intro 753
gen 754
mp 107 214 755
intro 756
dne 757
intro 758
intro 759
gen 760
gen 761
mp 171 594 762
intro 763
= 154 0
imp 765 89
= 6 154
imp 767 89
all 768
imp 769 89
imp 766 770
imp 159 771
all 772
= 0 0
imp 774 89
= 0 154
imp 776 89
all 777
imp 778 89
imp 775 779
ind 159
mp 774 214 408
intro 782
dne 783
intro 784
mp 780 781 785
= 154 154
spec 768 1 214
refl 154
law 789
mp 787 788 790
intro 791
intro 792
intro 793
gen 794
mp 773 786 795
mp 160 764 796
intro 797
nz 1
law 799
+ 5 154
= 801 658
+ 1 6
= 803 656
= 6 0
imp 804 805
+ 1 162
= 807 13
= 162 5
imp 808 809
all 810
spec 46 154 214
spec 811 0 812
spec 806 5 813
+ 17 6
= 815 1
+ 162 5
= 817 1
= 1 737
add0 5
law 820
refl 658
law 822
subst 819 658 5 821 823
subst 818 5 658 824 214
+ 51 13
= 1 817
+ 51 17
+ 828 5
= 829 1
+ 51 18
= 831 180
= 25 42
spec 15 5 214
spec 833 1 834
refl 686
law 836
subst 832 8 13 835 837
+ 828 1
+ 51 25
= 839 840
spec 688 5 689
spec 841 1 842
subst 830 686 826 838 843
= 817 13
= 162 1
spec 833 51 834
+ 17 51
= 1 848
= 848 1
s 737
= 851 154
refl 659
law 853
subst 852 658 5 821 854
addS 5 0
law 856
subst 850 659 6 855 857
refl 653
law 859
subst 849 653 6 858 860
subst 846 653 623 847 861
refl 7
law 863
subst 845 6 623 862 864
subst 818 685 826 844 865
subst 827 7 826 866 864
+ 5 180
+ 17 623
= 869 1
+ 17 180
= 871 840
+ 112 8
+ 5 113
= 873 874
all 875
spec 34 5 214
spec 876 51 877
spec 872 1 878
subst 870 686 826 838 879
= 815 25
refl 801
law 882
subst 881 154 180 672 883
subst 816 868 826 880 884
subst 816 826 7 867 885
subst 816 7 658 825 886
mp 802 814 887
mp 765 800 888
mp 89 214 889
intro 890
gen 891
mp 148 214 892
intro 893
dne 894
intro 895
gen 896
mp 151 798 897
intro 898
* 375 112
+ 900 1
= 901 133
imp 902 89
all 903
imp 904 89
v n6
* 906 127
+ 907 1
= 908 900
imp 909 89
all 910
imp 911 89
* 5 112
* 127 1
+ 913 914
+ 900 915
= 916 133
spec 910 915 214
* 17 127
+ 919 64
+ 907 920
* 1 112
= 921 922
+ 375 5
= 1 375
+ 906 17
= 1 926
refl 924
law 928
subst 927 924 127 214 929
refl 127
law 931
subst 925 127 924 930 932
* 926 5
+ 919 934
+ 907 935
* 926 1
= 936 937
= 1 627
refl 113
law 940
subst 939 113 17 214 941
subst 605 17 113 942 612
= 936 1
* 1 375
* 112 375
+ 913 946
+ 945 947
+ 64 948
* 924 113
* 926 627
= 1 951
= 951 1
+ 5 375
* 954 616
+ 17 906
+ 5 127
* 956 957
= 958 1
+ 64 913
+ 945 946
+ 960 961
* 5 17
+ 963 919
* 5 906
* 127 906
+ 965 966
+ 964 967
= 968 1
+ 913 961
+ 64 970
+ 919 967
+ 963 972
+ 963 1
= 973 974
+ 965 1
+ 919 976
+ 919 1
+ 965 978
= 977 979
+ 946 8
+ 946 1
+ 5 982
= 981 983
all 984
spec 34 913 214
spec 985 945 986
spec 980 946 987
refl 971
law 989
subst 975 970 948 988 990
+ 964 1
+ 963 978
= 992 993
* 17 112
+ 995 5
+ 996 1
+ 995 8
= 997 998
all 999
spec 23 64 214
spec 1000 913 1001
spec 994 961 1002
subst 969 971 949 991 1003
* 5 616
* 375 616
+ 1005 1006
* 17 957
* 906 957
+ 1008 1009
= 1010 1
+ 960 1006
+ 964 1009
= 1013 992
= 1009 1
* 375 1
+ 1016 900
* 906 5
+ 1018 907
= 1019 1
+ 945 900
+ 965 907
= 1022 976
* 906 1
* 1 906
= 1024 1025
spec 66 375 214
spec 1026 112 1027
refl 1021
law 1029
subst 1023 900 946 1028 1030
+ 1 907
= 1019 1032
spec 1026 1 1027
refl 1017
law 1035
subst 1033 1016 945 1034 1036
subst 1020 1021 961 1031 1037
* 906 8
+ 1018 1024
= 1039 1040
v n7
* 1042 8
* 1042 5
* 1042 1
+ 1044 1045
= 1043 1046
all 1047
spec 74 375 214
spec 1048 1 1049
spec 1041 112 1050
subst 1015 1017 961 1038 1051
refl 1012
law 1053
subst 1014 1006 961 1052 1054
+ 1 1009
= 1010 1056
= 1008 1
+ 59 913
+ 69 919
+ 1 919
= 1060 1061
* 1 17
= 70 1063
spec 66 5 214
spec 1064 1 1065
refl 1059
law 1067
subst 1062 59 64 1066 1068
* 112 8
+ 135 225
= 1070 1071
all 1072
spec 74 5 214
spec 1073 1 1074
spec 72 112 1075
subst 1058 1059 960 1069 1076
refl 1007
law 1078
subst 1057 1005 960 1077 1079
subst 1011 1012 962 1055 1080
* 956 1
+ 70 1024
= 1082 1083
* 604 1
+ 225 59
= 1085 1086
all 1087
spec 80 5 214
spec 1088 375 1089
spec 1084 616 1090
subst 959 1007 962 1081 1091
subst 959 962 949 1004 1092
* 954 113
* 956 627
= 1095 1082
refl 1094
law 1097
subst 1096 113 616 633 1098
* 1 627
= 951 1100
+ 906 1
+ 1 906
= 1102 1103
spec 15 375 214
spec 1104 5 1105
refl 950
law 1107
subst 1101 924 954 1106 1108
subst 953 1094 955 1099 1109
subst 953 955 949 1093 1110
subst 952 950 949 1111 1108
+ 945 913
+ 64 1113
+ 946 1114
+ 965 919
+ 963 1116
+ 966 1117
= 1118 1
+ 946 1113
+ 64 1120
+ 966 1116
+ 963 1122
= 1123 974
= 1122 1
+ 946 913
+ 945 1126
+ 966 919
+ 965 1128
= 1129 976
+ 966 1
+ 1 966
= 1131 1132
spec 15 946 214
spec 1133 913 1134
refl 1127
law 1136
subst 1130 1126 947 1135 1137
+ 966 976
+ 965 1131
= 1139 1140
* 375 1042
+ 1142 8
+ 1142 1
+ 5 1144
= 1143 1145
all 1146
spec 34 946 214
spec 1147 945 1148
spec 1141 913 1149
subst 1125 1127 948 1138 1150
refl 1121
law 1152
subst 1124 1120 948 1151 1153
+ 966 974
+ 963 1131
= 1155 1156
spec 1147 64 1148
spec 1157 1113 1158
subst 1119 1121 949 1154 1159
* 924 1
+ 913 1161
+ 946 1162
+ 966 935
= 1164 1131
= 935 1
+ 64 945
+ 913 1167
+ 963 965
+ 919 1169
= 1170 1
+ 913 945
+ 64 1172
+ 919 965
+ 963 1174
= 1175 974
= 978 1061
spec 15 913 214
spec 1177 945 1178
refl 1173
law 1180
subst 1176 1172 1113 1179 1181
+ 919 974
= 1183 993
spec 985 64 986
spec 1184 945 1185
subst 1171 1173 1114 1182 1186
= 935 978
= 934 1
* 954 1
* 956 5
= 1191 1
+ 59 1016
+ 69 1018
= 1194 1
+ 64 1016
+ 963 1018
= 1197 974
refl 1196
law 1199
subst 1198 1016 945 1034 1200
+ 1 1018
= 1194 1202
refl 1193
law 1204
subst 1203 59 64 1066 1205
subst 1195 1196 1167 1201 1206
spec 1084 1 1090
subst 1192 1193 1167 1207 1208
= 934 64
refl 1161
law 1211
subst 1210 924 954 1106 1212
subst 1189 1190 1167 1209 1213
refl 1162
law 1215
subst 1188 1161 1167 1214 1216
subst 1166 1168 1114 1187 1217
refl 1163
law 1219
subst 1165 1162 1114 1218 1220
+ 1 935
= 936 1222
+ 900 1162
refl 1224
law 1225
subst 1223 900 946 1028 1226
subst 944 1163 1115 1221 1227
subst 944 1115 949 1160 1228
subst 944 949 950 1112 1229
subst 938 113 17 943 1230
subst 923 924 127 933 1231
mp 917 918 1232
intro 1233
mp 912 214 1234
intro 1235
gen 1236
mp 116 214 1237
intro 1238
dne 1239
mp 905 214 1240
intro 1241
gen 1242
mp 131 214 1243
intro 1244
dne 1245
intro 1246
intro 1247
gen 1248
gen 1249
gen 1250
gen 1251
mp 145 899 1252
intro 1253
+ 127 8
= 1255 17
spec 518 8 214
+ 375 18
= 1258 1
= 1258 13
= 1 127
+ 375 17
= 1 1262
refl 627
law 1264
subst 1263 627 112 214 1265
refl 112
law 1267
subst 1261 112 627 1266 1268
+ 1 957
+ 627 1
+ 1262 5
= 1 1272
= 1272 1
+ 957 1
+ 17 375
+ 1276 5
= 1277 1
+ 5 630
spec 876 1 877
spec 32 127 1280
+ 5 128
+ 17 924
= 1283 25
+ 1 375
= 376 1285
spec 15 127 214
spec 1286 1 1287
refl 1282
law 1289
subst 1284 128 630 1288 1290
+ 1276 1
+ 17 376
= 1292 1293
+ 604 1
= 1295 873
all 1296
spec 23 5 214
spec 1297 127 1298
spec 1294 1 1299
subst 1278 1282 1279 1291 1300
subst 1278 1279 1270 1281 1301
= 1272 13
spec 1286 5 1287
refl 1271
law 1305
subst 1303 627 957 1304 1306
subst 1274 1275 1270 1302 1307
subst 1273 1271 1270 1308 1306
+ 127 13
+ 5 17
+ 375 1311
= 1312 1
+ 1 627
+ 5 1262
= 1315 8
refl 1314
law 1317
subst 1316 627 957 1304 1318
+ 906 8
+ 5 1102
= 1320 1321
all 1322
spec 34 127 214
spec 1323 1 1324
spec 642 5 1325
subst 1313 1314 1270 1319 1326
= 1258 376
refl 1255
law 1329
subst 1328 8 13 835 1330
subst 1259 1310 1270 1327 1331
subst 1259 1270 1271 1309 1332
subst 1260 627 112 1269 1333
subst 1259 113 17 943 1334
mp 1256 1257 1335
intro 1336
mp 520 214 1337
intro 1338
gen 1339
mp 116 214 1340
intro 1341
dne 1342
mp 473 214 1343
intro 1344
gen 1345
mp 116 214 1346
intro 1347
dne 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
mp 126 1254 1354
intro 1355
= 658 1
spec 106 0 214
= 737 1
subst 1359 5 1 214 821
mp 1357 1358 1360
intro 1361
intro 1362
gen 1363
gen 1364
mp 111 1356 1365
intro 1366
spec 100 1 214
spec 3 1 214
mp 3 1368 1369
intro 1370
gen 1371
mp 103 1367 1372
intro 1373
= 656 1
spec 95 0 214
mp 1375 1376 662
intro 1377
gen 1378
mp 98 1374 1379
intro 1380
spec 90 51 214
spec 53 1 214
mp 53 1382 1383
intro 1384
gen 1385
mp 93 1381 1386
intro 1387
* 69 154
* 5 154
* 17 1390
= 1389 1391
imp 84 1392
all 1393
* 59 0
* 1 0
* 5 1396
= 1395 1397
ind 84
* 69 0
= 1400 1
* 5 0
= 422 70
= 1 1402
mul0 1
law 1405
refl 1396
law 1407
subst 1404 1396 0 1406 1408
refl 1402
law 1410
subst 1403 0 1396 1409 1411
= 1 422
mul0 5
law 1414
subst 1413 1402 0 1415 1411
subst 399 1402 1397 1412 1416
mul0 59
law 1418
subst 1401 0 1397 1417 1419
mp 1398 1399 1420
* 112 17
* 1422 6
= 1423 1
+ 82 69
* 1422 5
+ 1426 1422
= 1427 1
+ 83 69
* 112 69
+ 1430 1422
= 1431 1
+ 59 5
* 17 1433
+ 69 17
* 112 1435
= 1436 225
* 17 6
= 1 1438
mulS 5 1
law 1440
refl 1390
law 1442
subst 1439 1390 1433 1441 1443
refl 1434
law 1445
subst 1437 1433 1390 1444 1446
= 1 1436
+ 69 1
* 112 1449
+ 1430 225
= 1450 1451
* 127 8
+ 391 914
= 1453 1454
all 1455
spec 74 17 214
spec 1456 59 1457
spec 1452 5 1458
subst 1448 1434 1429 1459 1446
subst 1432 1434 1391 1447 1460
+ 1 1422
= 1427 1462
refl 1425
law 1464
subst 1463 82 83 214 1465
subst 1428 1429 1391 1461 1466
mulS 69 1
law 1468
subst 1424 1425 1391 1467 1469
intro 1470
gen 1471
mp 1394 1421 1472
gen 1473
gen 1474
mp 87 1388 1475
intro 1476
+ 112 17
* 1478 5
= 1479 1
* 1 18
* 5 1478
= 1482 1
+ 1063 64
+ 913 963
= 1485 1
+ 70 64
+ 135 963
= 1488 352
spec 66 1 214
spec 65 5 1490
refl 1487
law 1492
subst 1489 64 59 1491 1493
+ 1 963
= 1485 1495
spec 65 17 1490
refl 1484
law 1498
subst 1496 1063 70 1497 1499
subst 1486 1487 77 1494 1500
* 5 113
+ 913 59
= 1502 1503
spec 74 1 214
spec 73 17 1505
spec 1504 5 1506
subst 1483 1484 77 1501 1507
* 1478 1
* 1 1478
= 1509 1510
spec 66 18 214
spec 1511 1 1512
subst 1480 1481 77 1508 1513
gen 1514
gen 1515
gen 1516
mp 81 1477 1517
intro 1518
* 17 801
* 17 154
+ 69 1521
= 1520 1522
imp 72 1523
all 1524
* 5 656
+ 59 1402
= 1526 1527
ind 72
* 17 658
= 1530 1
= 69 1
+ 59 0
+ 69 0
= 1534 1449
refl 1533
law 1536
subst 1535 0 1402 1416 1537
= 1 1534
add0 59
law 1540
subst 1539 1533 59 1541 1537
subst 1532 1533 1527 1538 1542
= 1530 70
refl 1526
law 1545
subst 1544 656 1 662 1546
subst 1531 59 1527 1543 1547
mp 1528 1529 1548
* 112 815
= 1550 1
* 17 9
s 18
* 112 1553
= 1554 1
+ 68 17
* 112 18
+ 1557 112
= 1558 1
+ 71 17
+ 1422 135
+ 1561 112
= 1562 1
+ 70 17
+ 69 1564
+ 135 112
+ 1422 1566
+ 1422 1
= 1567 1568
* 112 6
= 1 1570
mulS 17 1
law 1572
refl 1521
law 1574
subst 1571 1521 1564 1573 1575
refl 1565
law 1577
subst 1569 1564 1521 1576 1578
+ 1561 1
+ 1422 352
= 1580 1581
* 127 112
+ 1583 5
+ 1584 1
+ 1583 8
= 1585 1586
all 1587
spec 23 69 214
spec 1588 70 1589
spec 1582 17 1590
subst 1563 1565 1522 1579 1591
= 1558 616
refl 1556
law 1594
subst 1593 68 71 214 1595
subst 1559 1560 1522 1592 1596
mulS 17 8
law 1598
subst 1555 1556 1522 1597 1599
= 1550 225
addS 5 1
law 1602
refl 1520
law 1604
subst 1601 801 9 1603 1605
subst 1551 1552 1522 1600 1606
intro 1607
gen 1608
mp 1525 1549 1609
gen 1610
gen 1611
mp 75 1519 1612
intro 1613
* 154 5
= 1390 1615
imp 65 1616
all 1617
= 1396 48
ind 65
= 1402 1
subst 337 48 0 335 339
subst 1621 0 48 1622 1406
mp 1619 1620 1623
= 1438 1
= 1435 1
+ 64 5
* 6 17
= 1 1628
spec 62 1 214
spec 61 5 1630
refl 1615
law 1632
subst 1629 1615 1627 1631 1633
= 1435 42
refl 1433
law 1636
subst 1635 59 64 214 1637
subst 1626 1627 1615 1634 1638
subst 1625 1433 1615 1639 1441
intro 1640
gen 1641
mp 1618 1624 1642
gen 1643
mp 67 1614 1644
intro 1645
* 6 154
+ 1390 154
= 1647 1648
imp 61 1649
all 1650
* 154 0
+ 1396 0
= 1652 1653
ind 61
* 6 0
= 1656 1
+ 1402 0
= 1 1658
add0 1396
law 1660
refl 1653
law 1662
subst 1659 1653 1396 1661 1663
subst 399 1396 1653 1664 1409
mul0 154
law 1666
subst 1657 0 1653 1665 1667
mp 1654 1655 1668
* 162 6
= 1670 1
+ 58 6
* 162 5
+ 1673 162
= 1674 1
+ 60 6
+ 69 5
+ 1677 162
= 1678 1
+ 60 5
s 1680
+ 1677 17
s 1682
= 1683 1
+ 1433 1
s 1685
+ 1435 5
s 1687
= 1688 1
+ 1433 154
+ 1435 6
= 1691 803
refl 1690
law 1693
subst 1692 1433 1390 1444 1694
= 1 1691
addS 1433 1
law 1697
subst 1696 1690 1686 1698 1694
subst 1689 1690 1648 1695 1699
= 1683 154
+ 1677 1
+ 1449 5
= 1702 1703
+ 1422 5
+ 1705 1
+ 1568 5
= 1706 1707
all 1708
spec 29 59 214
spec 1709 1 1710
spec 1704 5 1711
refl 1681
law 1713
subst 1701 1680 1685 1712 1714
subst 1684 1686 1648 1700 1715
addS 60 5
law 1717
subst 1679 1681 1648 1716 1718
= 1674 807
refl 1672
law 1721
subst 1720 58 60 214 1722
subst 1675 1676 1648 1719 1723
mulS 6 1
law 1725
subst 1671 1672 1648 1724 1726
intro 1727
gen 1728
mp 1651 1669 1729
gen 1730
mp 63 1646 1731
intro 1732
* 51 154
= 1734 154
imp 56 1735
all 1736
* 51 0
= 1738 0
ind 56
mul0 51
law 1741
mp 1739 1740 1742
* 51 6
= 1744 1
+ 55 51
* 51 5
+ 1747 51
= 1748 1
+ 55 0
s 1750
+ 1747 0
s 1752
= 1753 1
s 55
s 1747
= 1756 154
refl 1755
law 1758
subst 1757 55 1 214 1759
= 1753 154
add0 55
law 1762
refl 1751
law 1764
subst 1761 1750 55 1763 1765
subst 1754 1755 154 1760 1766
addS 55 0
law 1768
subst 1749 1751 154 1767 1769
mulS 51 1
law 1771
subst 1745 1746 154 1770 1772
intro 1773
gen 1774
mp 1737 1743 1775
mp 57 1733 1776
intro 1777
= 477 1
+ 1396 1
+ 1402 5
= 1781 1
= 1781 13
refl 1780
law 1784
subst 1783 1396 0 1406 1785
subst 1782 2 1 1369 1786
mulS 1 0
law 1788
subst 1779 1780 1 1787 1789
gen 1790
mp 54 1778 1791
intro 1792
* 0 154
= 1794 0
imp 49 1795
all 1796
* 0 0
= 1798 0
ind 49
mul0 0
law 1801
mp 1799 1800 1802
* 0 6
= 1804 1
+ 48 0
+ 336 0
= 1807 1
add0 48
law 1809
subst 1808 48 0 214 1810
mulS 0 1
law 1812
subst 1805 1806 0 1811 1813
intro 1814
gen 1815
mp 1797 1803 1816
mp 50 1793 1817
intro 1818
= 113 25
= 112 17
imp 1820 1821
= 128 8
= 127 5
imp 1823 1824
all 1825
spec 40 17 214
spec 1826 5 1827
spec 1822 1 1828
= 604 1
+ 5 112
= 1831 1
spec 14 5 651
subst 1832 13 8 1833 214
= 113 616
spec 15 17 214
spec 1835 1 1836
subst 1830 42 8 1834 1837
mp 36 1829 1838
intro 1839
gen 1840
gen 1841
gen 1842
mp 47 1819 1843
intro 1844
+ 17 154
= 1846 801
imp 1847 37
imp 38 1848
all 1849
= 658 656
imp 1851 104
ind 38
subst 1359 656 1 662 214
subst 269 658 1 1854 824
intro 1855
mp 1852 1853 1856
s 25
= 1858 9
inj 25 8
law 1860
s 604
= 1862 1
+ 112 6
= 1864 1
subst 1865 801 9 1603 214
= 1 1864
addS 17 1
law 1868
refl 1846
law 1870
subst 1867 1846 1858 1869 1871
subst 1863 1846 9 1866 1872
mp 1859 1861 1873
mp 36 214 1874
intro 1875
intro 1876
gen 1877
mp 1850 1857 1878
gen 1879
gen 1880
mp 41 1845 1881
intro 1882
+ 112 18
= 1884 1
+ 1478 5
= 1886 1
+ 1311 1
+ 17 112
+ 1889 1
+ 17 113
= 1890 1891
spec 1297 17 1298
spec 1892 1 1893
= 1886 13
spec 1835 5 1836
refl 19
law 1897
subst 1895 18 1311 1896 1898
subst 1887 1888 31 1894 1899
= 1 1886
+ 1478 1
+ 112 25
= 1902 1903
= 1271 1255
all 1905
spec 23 17 214
spec 1906 5 1907
spec 1904 1 1908
subst 1901 19 20 1909 1898
subst 1885 19 31 1900 1910
gen 1911
gen 1912
gen 1913
mp 35 1883 1914
intro 1915
+ 17 13
+ 604 17
= 1 1918
spec 1906 1 1907
spec 1296 5 1920
refl 26
law 1922
subst 1919 26 1917 1921 1923
= 1884 113
refl 20
law 1926
subst 1925 8 13 835 1927
subst 1885 1917 26 1924 1928
subst 1887 20 26 1929 1909
gen 1930
gen 1931
gen 1932
mp 30 1916 1933
intro 1934
+ 18 154
+ 17 801
= 1936 1937
imp 21 1938
all 1939
+ 8 0
+ 5 656
= 1941 1942
ind 21
+ 18 0
= 1945 1
= 18 25
= 1 658
refl 656
law 1949
subst 1948 656 1 662 1950
refl 8
law 1952
subst 1947 1 656 1951 1953
add0 8
law 1955
subst 1946 8 1942 1954 1956
mp 1943 1944 1957
+ 1478 6
= 1959 1
s 19
s 1886
= 1962 1
s 20
s 1884
= 1965 1
+ 17 9
+ 112 1553
= 1968 113
= 1 815
subst 1970 801 9 1603 883
refl 1967
law 1972
subst 1969 9 801 1971 1973
= 1 1968
addS 17 8
law 1976
subst 1975 1967 1964 1977 1973
subst 1966 1967 1937 1974 1978
= 1962 154
refl 1961
law 1981
subst 1980 19 20 214 1982
subst 1963 1964 1937 1979 1983
addS 18 1
law 1985
subst 1960 1961 1937 1984 1986
intro 1987
gen 1988
mp 1940 1958 1989
gen 1990
gen 1991
mp 24 1935 1992
intro 1993
+ 154 5
= 801 1995
imp 14 1996
all 1997
= 656 2
ind 14
+ 0 5
= 1 2001
refl 2
law 2003
subst 2002 2 1 1369 2004
subst 1357 1 2 2005 662
mp 1999 2000 2006
= 1553 1
s 13
+ 6 17
= 1 2010
spec 11 1 214
spec 10 5 2012
refl 1995
law 2014
subst 2011 1995 2009 2013 2015
= 1553 154
refl 9
law 2018
subst 2017 8 13 214 2019
subst 2008 2009 1995 2016 2020
subst 816 9 1995 2021 1603
intro 2022
gen 2023
mp 1998 2007 2024
gen 2025
mp 16 1994 2026
intro 2027
+ 6 154
s 801
= 2029 2030
imp 10 2031
all 2032
+ 154 0
= 2034 657
ind 10
+ 6 0
= 2037 1
subst 767 1 656 1951 790
add0 154
law 2040
subst 2038 154 657 2039 2041
mp 2035 2036 2042
+ 162 6
= 2044 1
s 7
s 817
= 2047 1
s 9
s 1553
= 2050 154
refl 2049
law 2052
subst 2051 9 801 1971 2053
= 2047 154
refl 2046
law 2056
subst 2055 7 9 214 2057
subst 2048 2049 2030 2054 2058
addS 6 1
law 2060
subst 2045 2046 2030 2059 2061
intro 2062
gen 2063
mp 2033 2043 2064
gen 2065
mp 12 2028 2066
intro 2067
+ 0 154
= 2069 154
imp 3 2070
all 2071
+ 0 0
= 2073 0
ind 3
add0 0
law 2076
mp 2074 2075 2077
+ 0 6
= 2079 1
s 2
s 2001
= 2082 154
refl 2081
law 2084
subst 2083 2 1 214 2085
addS 0 1
law 2087
subst 2080 2081 154 2086 2088
intro 2089
gen 2090
mp 2072 2078 2091
mp 4 2068 2092"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)) → False)) → False)) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, ((n1 * n3) = n2))))) → (n1 = n0)))) :=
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
