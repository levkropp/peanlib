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
v n0
+ 0 1
s 0
= 2 3
bot
imp 4 5
all 6
imp 7 5
= 0 3
imp 9 5
v n6
v n3
+ 11 12
+ 13 1
v n5
v n4
+ 15 16
= 14 17
imp 18 5
all 19
imp 20 5
v n2
+ 11 22
v n1
+ 12 24
+ 23 25
+ 26 1
+ 15 24
+ 16 22
+ 28 29
= 27 30
imp 31 5
all 32
imp 33 5
imp 21 34
imp 34 21
imp 36 5
imp 35 37
imp 38 5
all 39
all 40
all 41
all 42
all 43
all 44
s 24
+ 46 1
= 47 22
imp 48 5
all 49
imp 50 5
s 13
+ 52 1
= 53 17
imp 54 5
all 55
imp 56 5
* 11 22
* 15 24
+ 58 59
* 12 22
* 16 24
+ 61 62
+ 60 63
s 64
+ 65 1
* 15 22
* 11 24
+ 67 68
* 16 22
* 12 24
+ 70 71
+ 69 72
= 66 73
imp 74 5
all 75
imp 76 5
imp 57 77
imp 51 78
all 79
all 80
all 81
all 82
all 83
all 84
+ 24 0
+ 1 0
= 86 87
imp 88 5
* 16 1
+ 59 90
* 22 24
* 12 1
+ 92 93
+ 91 94
* 15 1
+ 62 96
* 22 1
+ 71 98
+ 97 99
= 95 100
+ 15 22
+ 16 12
= 102 103
imp 101 104
imp 89 105
all 106
all 107
all 108
all 109
all 110
all 111
imp 112 5
imp 85 113
imp 114 5
imp 115 5
imp 45 116
imp 117 5
imp 118 5
imp 10 119
imp 120 5
imp 121 5
imp 8 122
imp 123 5"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 163 5
imp 177 83
all 178
imp 179 83
imp 98 83
imp 180 181
all 182
all 183
= 1 0
imp 185 83
s 1
= 5 187
imp 188 83
all 189
imp 190 83
imp 186 191
all 192
imp 102 83
= 8 17
imp 195 83
all 196
imp 197 83
imp 194 198
all 199
all 200
imp 181 180
imp 102 202
all 203
all 204
= 8 0
imp 206 185
all 207
all 208
* 17 187
* 5 187
= 210 211
imp 212 37
imp 111 213
all 214
all 215
all 216
all 213
all 218
all 219
+ 51 1
= 221 6
imp 222 83
all 223
imp 224 83
all 225
v n6
+ 227 106
+ 228 1
v n5
+ 230 121
= 229 231
imp 232 83
all 233
imp 234 83
+ 227 17
+ 236 129
+ 237 1
+ 230 5
+ 239 127
= 238 240
imp 241 83
all 242
imp 243 83
imp 235 244
imp 244 235
imp 246 83
imp 245 247
imp 248 83
all 249
all 250
all 251
all 252
all 253
all 254
s 121
+ 256 1
= 257 106
imp 258 83
all 259
imp 260 83
s 127
+ 262 1
= 263 129
imp 264 83
all 265
imp 266 83
imp 102 267
imp 261 268
all 269
all 270
all 271
all 272
= 221 17
imp 274 83
all 275
imp 276 83
s 140
+ 278 1
= 279 142
imp 280 83
all 281
imp 282 83
imp 102 283
imp 277 284
imp 261 285
all 286
all 287
all 288
all 289
= 7 17
imp 291 83
all 292
imp 293 83
s 228
+ 295 1
= 296 231
imp 297 83
all 298
imp 299 83
* 227 17
* 230 5
+ 301 302
* 106 17
* 121 5
+ 304 305
+ 303 306
s 307
+ 308 1
* 230 17
* 227 5
+ 310 311
+ 140 142
+ 312 313
= 309 314
imp 315 83
all 316
imp 317 83
imp 300 318
imp 294 319
all 320
all 321
all 322
all 323
all 324
all 325
+ 5 0
+ 1 0
= 327 328
imp 329 83
* 121 1
+ 302 331
* 106 1
+ 69 333
+ 332 334
* 230 1
+ 305 336
+ 142 70
+ 337 338
= 335 339
+ 230 17
+ 121 106
= 341 342
imp 340 343
imp 330 344
all 345
all 346
all 347
all 348
all 349
all 350
= 0 51
imp 352 83
imp 351 83
imp 326 354
imp 355 83
imp 356 83
imp 255 357
imp 358 83
imp 359 83
imp 353 360
imp 361 83
= 2 51
imp 363 83
all 364
imp 365 83
hyp
spec 91 51 367
mp 366 367 368
= 221 51
imp 370 83
all 371
imp 372 83
= 221 5
imp 374 83
all 375
imp 376 83
= 0 1
imp 378 83
imp 377 379
spec 183 0 367
spec 380 51 381
spec 225 0 367
mp 373 382 383
mp 353 367 384
v n7
+ 386 121
+ 387 1
+ 227 230
= 388 389
imp 390 83
all 391
imp 392 83
+ 386 106
+ 121 5
+ 394 395
+ 396 1
+ 227 5
+ 230 106
+ 398 399
= 397 400
imp 401 83
all 402
imp 403 83
imp 393 404
imp 404 393
imp 406 83
imp 405 407
imp 408 83
v n8
+ 410 230
+ 411 1
+ 386 227
= 412 413
imp 414 83
all 415
imp 416 83
+ 410 17
+ 418 239
+ 419 1
+ 386 5
+ 421 236
= 420 422
imp 423 83
all 424
imp 425 83
imp 417 426
imp 426 417
imp 428 83
imp 427 429
imp 430 83
all 431
v n9
+ 433 106
+ 434 1
+ 410 386
= 435 436
imp 437 83
all 438
imp 439 83
+ 433 17
+ 441 129
+ 442 1
+ 410 5
+ 386 17
+ 444 445
= 443 446
imp 447 83
all 448
imp 449 83
imp 440 450
imp 450 440
imp 452 83
imp 451 453
imp 454 83
all 455
all 456
v n10
+ 458 106
+ 459 1
+ 433 121
= 460 461
imp 462 83
all 463
imp 464 83
+ 458 17
+ 466 129
+ 467 1
+ 433 5
+ 469 127
= 468 470
imp 471 83
all 472
imp 473 83
imp 465 474
imp 474 465
imp 476 83
imp 475 477
imp 478 83
all 479
all 480
all 481
v n11
+ 483 106
+ 484 1
= 485 231
imp 486 83
all 487
imp 488 83
+ 483 17
+ 490 129
+ 491 1
= 492 240
imp 493 83
all 494
imp 495 83
imp 489 496
imp 496 489
imp 498 83
imp 497 499
imp 500 83
all 501
all 502
all 503
all 504
spec 254 230 367
spec 505 121 506
spec 482 106 507
spec 457 17 508
spec 432 5 509
spec 409 1 510
gen 511
gen 512
gen 513
gen 514
gen 515
gen 516
mp 255 367 517
= 7 106
imp 519 83
all 520
imp 521 83
s 387
+ 523 1
= 524 389
imp 525 83
all 526
imp 527 83
* 386 106
+ 529 311
* 121 106
+ 531 302
+ 530 532
s 533
+ 534 1
* 227 106
* 386 5
+ 536 537
* 230 106
+ 539 305
+ 538 540
= 535 541
imp 542 83
all 543
imp 544 83
imp 528 545
imp 522 546
s 411
+ 548 1
= 549 413
imp 550 83
all 551
imp 552 83
* 410 17
+ 554 537
+ 555 312
s 556
+ 557 1
* 386 17
* 410 5
+ 559 560
+ 561 303
= 558 562
imp 563 83
all 564
imp 565 83
imp 553 566
imp 294 567
all 568
s 434
+ 570 1
= 571 436
imp 572 83
all 573
imp 574 83
* 433 17
+ 576 560
+ 304 537
+ 577 578
s 579
+ 580 1
* 433 5
+ 554 582
+ 559 142
+ 583 584
= 581 585
imp 586 83
all 587
imp 588 83
imp 575 589
imp 294 590
all 591
all 592
s 459
+ 594 1
= 595 461
imp 596 83
all 597
imp 598 83
* 458 17
+ 600 582
+ 601 306
s 602
+ 603 1
* 458 5
+ 576 605
+ 606 313
= 604 607
imp 608 83
all 609
imp 610 83
imp 599 611
imp 294 612
all 613
all 614
all 615
s 484
+ 617 1
= 618 231
imp 619 83
all 620
imp 621 83
* 483 17
+ 623 302
+ 624 306
s 625
+ 626 1
* 483 5
+ 310 628
+ 629 313
= 627 630
imp 631 83
all 632
imp 633 83
imp 622 634
imp 294 635
all 636
all 637
all 638
all 639
spec 325 230 367
spec 640 121 641
spec 616 106 642
spec 593 17 643
spec 569 5 644
spec 547 1 645
mp 294 646 367
mp 300 647 367
intro 648
intro 649
gen 650
gen 651
gen 652
gen 653
gen 654
gen 655
mp 326 367 656
+ 17 0
= 658 328
imp 659 83
+ 301 336
+ 304 331
+ 661 662
* 227 1
+ 310 664
+ 140 333
+ 665 666
= 663 667
= 228 231
imp 668 669
imp 660 670
+ 537 664
+ 672 337
* 386 1
+ 311 674
+ 675 332
= 673 676
= 387 389
imp 677 678
imp 330 679
all 680
+ 560 674
+ 69 664
+ 682 683
* 410 1
+ 537 685
+ 311 70
+ 686 687
= 684 688
= 418 413
imp 689 690
imp 330 691
all 692
all 693
+ 582 685
+ 695 334
* 433 1
+ 560 697
+ 698 338
= 696 699
+ 410 106
= 441 701
imp 700 702
imp 330 703
all 704
all 705
all 706
+ 605 331
+ 708 334
* 458 1
+ 305 710
+ 711 338
= 709 712
= 466 342
imp 713 714
imp 330 715
all 716
all 717
all 718
all 719
spec 350 230 367
spec 720 121 721
spec 707 106 722
spec 694 17 723
spec 681 5 724
spec 671 1 725
mp 330 726 367
mp 340 727 367
intro 728
intro 729
gen 730
gen 731
gen 732
gen 733
gen 734
gen 735
mp 351 657 736
intro 737
mp 356 518 738
intro 739
mp 359 385 740
intro 741
mp 362 369 742
intro 743
intro 744
imp 198 83
spec 200 1 367
spec 199 5 747
mp 746 748 367
* 17 228
* 5 231
+ 750 751
* 17 231
* 5 228
+ 753 754
= 752 755
* 25 231
+ 750 757
* 25 228
+ 753 759
= 758 760
* 228 1
* 231 1
= 762 763
spec 192 1 367
mp 186 765 367
* 387 187
* 389 187
= 767 768
* 411 187
* 413 187
= 770 771
= 411 413
imp 772 773
+ 433 227
* 775 187
= 776 211
= 775 5
imp 777 778
all 779
spec 219 387 367
spec 780 389 781
spec 774 1 782
* 411 1
* 413 1
= 784 785
subst 786 5 187 367 367
mp 769 783 787
mp 678 367 788
intro 789
gen 790
mp 190 766 791
intro 792
dne 793
intro 794
+ 228 231
* 17 796
+ 797 762
+ 797 763
= 798 799
* 387 5
+ 1 801
* 389 5
+ 1 803
= 802 804
= 801 803
imp 805 806
* 411 17
+ 1 808
= 809 13
= 808 5
imp 810 811
all 812
spec 46 762 367
spec 813 763 814
spec 807 797 815
+ 387 389
* 106 817
+ 818 801
= 819 1
* 106 389
* 129 387
+ 821 822
= 823 1
* 106 387
* 129 389
+ 825 826
= 827 1
* 1 121
* 1 230
* 17 106
* 17 121
* 17 230
* 17 227
+ 833 834
+ 832 835
+ 831 836
+ 830 837
+ 829 838
+ 818 803
= 1 840
= 840 1
+ 829 830
+ 837 843
* 106 121
* 106 230
* 106 227
* 106 386
+ 847 848
+ 846 849
+ 845 850
* 5 230
* 5 227
+ 852 853
+ 851 854
= 855 1
+ 830 836
+ 829 857
+ 831 858
+ 853 850
+ 852 860
+ 845 861
= 862 1
+ 831 857
+ 829 864
+ 845 860
+ 852 866
+ 852 1
= 867 868
+ 853 1
+ 845 870
+ 845 1
+ 853 872
= 871 873
* 121 230
+ 875 8
+ 875 1
+ 5 877
= 876 878
all 879
spec 34 831 367
spec 880 830 881
spec 874 836 882
refl 865
law 884
subst 869 864 838 883 885
+ 845 868
+ 852 872
= 887 888
spec 880 829 881
spec 889 857 890
subst 863 865 839 886 891
+ 836 843
+ 831 893
+ 850 854
+ 845 895
= 896 872
= 895 1
+ 830 835
+ 829 899
+ 832 900
+ 853 849
+ 852 902
+ 846 903
= 904 1
+ 832 899
+ 829 906
+ 846 902
+ 852 908
= 909 868
+ 846 870
+ 846 1
+ 853 912
= 911 913
* 121 227
+ 915 8
+ 915 1
+ 5 917
= 916 918
all 919
spec 34 832 367
spec 920 830 921
spec 914 835 922
refl 907
law 924
subst 910 906 857 923 925
+ 846 868
+ 852 912
= 927 928
spec 920 829 921
spec 929 899 930
subst 905 907 858 926 931
+ 835 843
+ 832 933
+ 849 854
+ 846 935
= 936 912
= 935 1
+ 830 834
+ 829 939
+ 833 940
+ 853 848
+ 852 942
+ 847 943
= 944 1
+ 833 939
+ 829 946
+ 847 942
+ 852 948
= 949 868
+ 847 870
+ 847 1
+ 853 952
= 951 953
* 121 386
+ 955 8
+ 955 1
+ 5 957
= 956 958
all 959
spec 34 833 367
spec 960 830 961
spec 954 834 962
refl 947
law 964
subst 950 946 899 963 965
+ 847 868
+ 852 952
= 967 968
spec 960 829 961
spec 969 939 970
subst 945 947 900 966 971
+ 834 843
+ 833 973
+ 848 854
+ 847 975
= 976 952
= 975 1
+ 834 830
+ 829 979
+ 848 853
+ 852 981
= 982 868
+ 848 1
+ 1 848
= 984 985
spec 15 834 367
spec 986 830 987
refl 980
law 989
subst 983 979 939 988 990
+ 848 868
+ 852 984
= 992 993
* 121 410
+ 995 8
+ 995 1
+ 5 997
= 996 998
all 999
spec 34 834 367
spec 1000 829 1001
spec 994 830 1002
subst 978 980 940 991 1003
refl 974
law 1005
subst 977 973 940 1004 1006
+ 849 1
+ 847 984
= 1008 1009
+ 955 5
+ 1011 1
= 1012 956
all 1013
spec 23 833 367
spec 1014 834 1015
spec 1010 843 1016
subst 938 974 941 1007 1017
subst 938 941 900 972 1018
refl 934
law 1020
subst 937 933 900 1019 1021
+ 850 1
+ 846 1008
= 1023 1024
+ 915 5
+ 1026 1
= 1027 916
all 1028
spec 23 832 367
spec 1029 835 1030
spec 1025 843 1031
subst 898 934 901 1022 1032
subst 898 901 858 932 1033
refl 894
law 1035
subst 897 893 858 1034 1036
+ 851 1
+ 845 1023
= 1038 1039
+ 875 5
+ 1041 1
= 1042 876
all 1043
spec 23 831 367
spec 1044 836 1045
spec 1040 843 1046
subst 856 894 859 1037 1047
subst 856 859 839 892 1048
+ 837 763
+ 851 803
= 1051 1038
= 803 1
+ 121 230
* 1054 1
+ 230 227
* 1056 5
= 1057 1
+ 331 336
+ 302 311
= 1060 1
+ 829 336
+ 852 311
= 1063 868
* 1 227
= 664 1065
spec 66 230 367
spec 1066 1 1067
refl 1062
law 1069
subst 1064 336 830 1068 1070
+ 1 311
= 1060 1072
= 336 830
spec 66 121 367
spec 1074 1 1075
refl 1059
law 1077
subst 1073 331 829 1076 1078
subst 1061 1062 843 1071 1079
* 1056 1
+ 336 664
= 1081 1082
* 398 1
+ 664 59
= 1084 1085
all 1086
spec 80 121 367
spec 1087 230 1088
spec 1083 1 1089
subst 1058 1059 843 1080 1090
= 803 64
+ 227 1
+ 1 227
= 1093 1094
spec 15 230 367
spec 1095 121 1096
refl 763
law 1098
subst 1092 231 1054 1097 1099
subst 1053 1055 843 1091 1100
refl 1050
law 1102
subst 1052 763 843 1101 1103
= 840 804
= 818 1
+ 121 1056
+ 106 1107
* 17 1108
+ 227 386
+ 230 1110
+ 121 1111
* 106 1112
= 1113 1
* 17 1107
+ 831 1115
* 106 1111
+ 845 1117
= 1118 872
= 1117 1
* 17 1056
+ 832 1121
* 106 1110
+ 846 1123
= 1124 912
* 106 1093
+ 847 333
= 1126 1127
* 121 8
+ 305 331
= 1129 1130
all 1131
spec 74 17 367
spec 1132 230 1133
spec 1128 227 1134
refl 1122
law 1136
subst 1125 1121 835 1135 1137
+ 230 1
* 106 1139
+ 846 333
= 1140 1141
spec 1132 121 1133
spec 1142 1056 1143
subst 1120 1122 836 1138 1144
refl 1116
law 1146
subst 1119 1115 836 1145 1147
* 106 122
+ 845 333
= 1149 1150
spec 1132 106 1133
spec 1151 1107 1152
subst 1114 1116 837 1148 1153
= 818 333
= 817 1
+ 106 227
+ 1157 1054
+ 121 386
+ 1159 1056
= 1160 1
+ 227 1054
+ 106 1162
+ 386 1056
+ 121 1164
= 1165 122
= 1164 1
+ 121 389
+ 230 413
= 1169 1139
+ 386 1
+ 1 386
= 1171 1172
spec 15 227 367
spec 1173 230 1174
refl 1168
law 1176
subst 1170 389 1056 1175 1177
+ 386 1139
+ 230 1171
= 1179 1180
+ 410 8
+ 410 1
+ 5 1183
= 1182 1184
all 1185
spec 34 227 367
spec 1186 121 1187
spec 1181 230 1188
subst 1167 1168 1107 1178 1189
refl 1163
law 1191
subst 1166 1162 1107 1190 1192
+ 1159 1
+ 121 1171
= 1194 1195
+ 239 1
+ 230 8
= 1197 1198
all 1199
spec 23 106 367
spec 1200 227 1201
spec 1196 1054 1202
subst 1161 1163 1108 1193 1203
+ 1157 231
+ 1159 389
= 1206 1194
refl 1205
law 1208
subst 1207 231 1054 1097 1209
+ 1 389
= 817 1211
spec 1173 106 1174
refl 796
law 1214
subst 1212 228 1157 1213 1215
subst 1156 1205 1158 1210 1216
subst 1156 1158 1108 1204 1217
refl 797
law 1219
subst 1155 796 1108 1218 1220
subst 1106 1109 837 1154 1221
refl 799
law 1223
subst 1105 797 837 1222 1224
subst 842 1050 844 1104 1225
subst 842 844 839 1049 1226
subst 841 799 839 1227 1224
+ 831 834
+ 832 833
+ 830 1230
+ 829 1231
+ 1229 1232
+ 845 848
+ 846 847
+ 853 1235
+ 852 1236
+ 1234 1237
= 1238 1
+ 834 1232
+ 831 1240
+ 848 1237
+ 845 1242
= 1243 872
= 1242 1
+ 834 1231
+ 829 1246
+ 848 1236
+ 852 1248
= 1249 868
= 1248 1
+ 834 1230
+ 830 1252
+ 848 1235
+ 853 1254
= 1255 870
= 1254 1
+ 834 833
+ 832 1258
+ 848 847
+ 846 1260
= 1261 912
spec 986 833 987
refl 1259
law 1264
subst 1262 1258 835 1263 1265
+ 848 912
+ 846 984
= 1267 1268
spec 1000 832 1001
spec 1269 833 1270
subst 1257 1259 836 1266 1271
refl 1253
law 1273
subst 1256 1252 836 1272 1274
+ 848 870
+ 853 984
= 1276 1277
spec 1000 830 1001
spec 1278 1230 1279
subst 1251 1253 857 1275 1280
refl 1247
law 1282
subst 1250 1246 857 1281 1283
spec 994 1231 1002
subst 1245 1247 858 1284 1285
refl 1241
law 1287
subst 1244 1240 858 1286 1288
+ 1234 1
+ 845 984
= 1290 1291
spec 1044 834 1045
spec 1292 1232 1293
subst 1239 1241 859 1289 1294
subst 1239 859 839 892 1295
+ 1229 757
+ 1234 826
= 1298 1290
= 826 1
* 42 1054
+ 5 106
* 1302 1056
= 1303 1
+ 843 1230
+ 854 1
+ 852 870
= 1306 1307
+ 834 5
+ 1309 1
+ 834 8
= 1310 1311
all 1312
spec 23 829 367
spec 1313 830 1314
spec 1308 1230 1315
* 1 1054
* 17 1054
+ 1317 1318
* 5 1056
* 106 1056
+ 1320 1321
= 1322 1
+ 843 1318
+ 854 1321
= 1325 1306
spec 1142 230 1143
refl 1324
law 1328
subst 1326 1318 1230 1327 1329
+ 1 1321
= 1322 1331
* 5 1139
+ 852 59
= 1333 1334
spec 74 1 367
spec 73 121 1336
spec 1335 230 1337
refl 1319
law 1339
subst 1332 1317 843 1338 1340
subst 1323 1324 1305 1330 1341
* 1302 1
+ 59 333
= 1343 1344
spec 80 1 367
spec 79 17 1346
spec 1345 1054 1347
subst 1304 1319 1305 1342 1348
subst 1304 1305 1232 1316 1349
* 42 231
* 1302 389
= 1352 1343
refl 1351
law 1354
subst 1353 231 1054 1097 1355
* 1 389
= 826 1357
+ 1 106
= 107 1359
spec 15 17 367
spec 1360 1 1361
refl 757
law 1363
subst 1358 25 42 1362 1364
subst 1300 1351 1301 1356 1365
subst 1300 1301 1232 1350 1366
refl 1297
law 1368
subst 1299 757 1232 1367 1369
+ 1 826
= 827 1371
= 825 1
* 17 1157
spec 1151 227 1152
= 825 333
refl 750
law 1377
subst 1376 228 1157 1213 1378
subst 1373 1374 1229 1375 1379
refl 758
law 1381
subst 1372 750 1229 1380 1382
subst 828 1297 1233 1370 1383
subst 828 1233 839 1296 1384
subst 828 839 799 1228 1385
= 1 827
subst 1387 758 760 367 1382
subst 824 758 799 1386 1388
* 1 106
+ 1065 837
+ 1390 1391
= 1 823
+ 1065 1229
+ 1390 1394
+ 1230 1395
* 5 121
* 5 386
+ 1398 1234
+ 1397 1399
+ 1235 1400
= 1401 1
+ 831 835
+ 1065 1403
+ 1390 1404
+ 832 1405
+ 845 849
+ 1398 1407
+ 1397 1408
+ 846 1409
= 1410 1
+ 832 1404
+ 1390 1412
+ 846 1408
+ 1397 1414
+ 1397 1
= 1415 1416
= 1414 1
+ 832 1403
+ 1065 1419
+ 846 1407
+ 1398 1421
+ 1398 1
= 1422 1423
+ 846 872
+ 845 912
= 1425 1426
spec 920 831 921
spec 1427 835 1428
refl 1420
law 1430
subst 1424 1419 837 1429 1431
+ 846 1423
+ 1398 912
= 1433 1434
spec 920 1065 921
spec 1435 1403 1436
subst 1418 1420 1391 1432 1437
refl 1413
law 1439
subst 1417 1412 1391 1438 1440
+ 846 1416
+ 1397 912
= 1442 1443
spec 920 1390 921
spec 1444 1404 1445
subst 1411 1413 1392 1441 1446
+ 833 1395
+ 832 1448
+ 847 1400
+ 846 1450
= 1451 912
= 1450 1
+ 833 1394
+ 1390 1454
+ 847 1399
+ 1397 1456
= 1457 1416
= 1456 1
+ 833 1229
+ 1065 1460
+ 847 1234
+ 1398 1462
= 1463 1423
+ 847 872
+ 845 952
= 1465 1466
spec 960 831 961
spec 1467 834 1468
refl 1461
law 1470
subst 1464 1460 1403 1469 1471
+ 847 1423
+ 1398 952
= 1473 1474
spec 960 1065 961
spec 1475 1229 1476
subst 1459 1461 1404 1472 1477
refl 1455
law 1479
subst 1458 1454 1404 1478 1480
+ 847 1416
+ 1397 952
= 1482 1483
spec 960 1390 961
spec 1484 1394 1485
subst 1453 1455 1405 1481 1486
refl 1449
law 1488
subst 1452 1448 1405 1487 1489
+ 1235 1
+ 846 952
= 1491 1492
spec 1029 833 1030
spec 1493 1395 1494
subst 1402 1449 1406 1490 1495
subst 1402 1406 1392 1447 1496
+ 1230 759
+ 1235 822
= 1499 1491
= 822 1
* 42 1157
* 1302 1159
= 1503 1
+ 1390 1065
+ 1505 1229
+ 1397 1398
+ 1507 1
+ 1397 1423
= 1508 1509
+ 833 5
+ 1511 1
+ 833 8
= 1512 1513
all 1514
spec 23 1390 367
spec 1515 1065 1516
spec 1510 1229 1517
* 1 1157
+ 1519 1374
* 5 1159
* 106 1159
+ 1521 1522
= 1523 1
+ 1505 1374
+ 1507 1522
= 1526 1508
refl 1525
law 1528
subst 1527 1374 1229 1375 1529
+ 1 1522
= 1523 1531
* 5 122
+ 1397 59
= 1533 1534
spec 73 106 1336
spec 1535 227 1536
refl 1520
law 1538
subst 1532 1519 1505 1537 1539
subst 1524 1525 1506 1530 1540
spec 1345 1157 1347
subst 1504 1520 1506 1541 1542
subst 1504 1506 1395 1518 1543
* 42 228
* 1302 387
= 1546 1343
refl 1545
law 1548
subst 1547 228 1157 1213 1549
* 1 387
= 822 1551
refl 759
law 1553
subst 1552 25 42 1362 1554
subst 1501 1545 1502 1550 1555
subst 1501 1502 1395 1544 1556
refl 1498
law 1558
subst 1500 759 1395 1557 1559
+ 1 822
= 823 1561
= 821 1
= 821 333
refl 753
law 1565
subst 1564 231 1054 1097 1566
subst 1563 1318 1230 1327 1567
refl 760
law 1569
subst 1562 753 1230 1568 1570
subst 824 1498 1396 1560 1571
subst 824 1396 1392 1497 1572
subst 1393 760 1392 1573 1570
+ 837 1505
+ 851 1507
= 1576 1
+ 1065 836
+ 1390 1578
+ 831 1579
+ 1398 850
+ 1397 1581
+ 845 1582
= 1583 1
+ 831 1578
+ 1390 1585
+ 845 1581
+ 1397 1587
= 1588 1416
+ 845 1423
+ 1398 872
= 1590 1591
spec 880 1065 881
spec 1592 836 1593
refl 1586
law 1595
subst 1589 1585 1391 1594 1596
+ 845 1416
+ 1397 872
= 1598 1599
spec 880 1390 881
spec 1600 1578 1601
subst 1584 1586 1392 1597 1602
+ 836 1505
+ 831 1604
+ 850 1507
+ 845 1606
= 1607 872
= 1606 1
+ 1065 835
+ 1390 1610
+ 832 1611
+ 1398 849
+ 1397 1613
+ 846 1614
= 1615 1
+ 832 1610
+ 1390 1617
+ 846 1613
+ 1397 1619
= 1620 1416
spec 1435 835 1436
refl 1618
law 1623
subst 1621 1617 1578 1622 1624
spec 1444 1610 1445
subst 1616 1618 1579 1625 1626
+ 835 1505
+ 832 1628
+ 849 1507
+ 846 1630
= 1631 912
= 1630 1
+ 1065 834
+ 1390 1634
+ 833 1635
+ 1398 848
+ 1397 1637
+ 847 1638
= 1639 1
+ 833 1634
+ 1390 1641
+ 847 1637
+ 1397 1643
= 1644 1416
spec 1475 834 1476
refl 1642
law 1647
subst 1645 1641 1610 1646 1648
spec 1484 1634 1485
subst 1640 1642 1611 1649 1650
+ 834 1505
+ 833 1652
+ 848 1507
+ 847 1654
= 1655 952
= 1654 1
+ 834 1065
+ 1390 1658
+ 848 1398
+ 1397 1660
= 1661 1416
spec 986 1065 987
refl 1659
law 1664
subst 1662 1658 1634 1663 1665
+ 848 1416
+ 1397 984
= 1667 1668
spec 1000 1390 1001
spec 1669 1065 1670
subst 1657 1659 1635 1666 1671
refl 1653
law 1673
subst 1656 1652 1635 1672 1674
spec 1010 1505 1016
subst 1633 1653 1636 1675 1676
subst 1633 1636 1611 1651 1677
refl 1629
law 1679
subst 1632 1628 1611 1678 1680
spec 1025 1505 1031
subst 1609 1629 1612 1681 1682
subst 1609 1612 1579 1627 1683
refl 1605
law 1685
subst 1608 1604 1579 1684 1686
spec 1040 1505 1046
subst 1577 1605 1580 1687 1688
subst 1577 1580 1392 1603 1689
+ 837 762
+ 851 801
= 1692 1038
= 801 1
* 1157 1
* 1159 5
= 1696 1
+ 333 664
+ 305 537
= 1699 1
+ 1390 664
+ 1397 537
= 1702 1416
* 1 386
= 674 1704
spec 66 227 367
spec 1705 1 1706
refl 1701
law 1708
subst 1703 664 1065 1707 1709
+ 1 537
= 1699 1711
= 331 829
spec 66 106 367
spec 1713 1 1714
refl 1698
law 1716
subst 1712 333 1390 1715 1717
subst 1700 1701 1505 1710 1718
* 1159 1
+ 331 674
= 1720 1721
* 239 1
+ 336 59
= 1723 1724
all 1725
spec 80 106 367
spec 1726 227 1727
spec 1722 1 1728
subst 1697 1698 1505 1719 1729
= 801 64
refl 762
law 1732
subst 1731 228 1157 1213 1733
subst 1694 1695 1505 1730 1734
refl 1691
law 1736
subst 1693 762 1505 1735 1737
= 819 802
refl 798
law 1740
subst 1739 797 837 1222 1741
subst 820 1691 1575 1738 1742
subst 820 1575 1392 1690 1743
subst 820 1392 760 1574 1744
subst 820 760 799 1389 1745
mp 800 816 1746
mp 764 795 1747
intro 1748
+ 825 1357
+ 821 1551
= 1750 1751
= 1 129
refl 25
law 1754
subst 1753 25 5 367 1755
subst 1752 5 25 1756 367
mp 761 1749 1757
intro 1758
* 17 389
+ 825 1760
= 1761 1
+ 529 301
+ 531 310
+ 1763 1764
= 1765 1
+ 536 559
+ 539 140
+ 1767 1768
= 1769 1
* 5 106
+ 853 1230
+ 1771 1772
* 17 387
+ 821 1774
= 1 1775
= 1775 1
+ 1771 853
+ 1230 1778
* 17 386
+ 832 1780
+ 1235 1781
= 1782 1
+ 853 833
+ 1771 1784
+ 832 1785
+ 1780 847
+ 832 1787
+ 846 1788
= 1789 1
+ 832 1784
+ 1771 1791
+ 846 1787
+ 832 1793
+ 832 1
= 1794 1795
+ 1780 1
+ 846 1797
+ 1780 912
= 1798 1799
spec 920 853 921
spec 1800 833 1801
refl 1792
law 1803
subst 1796 1791 1772 1802 1804
+ 846 1795
+ 832 912
= 1806 1807
spec 920 1771 921
spec 1808 1784 1809
subst 1790 1792 1773 1805 1810
+ 833 1778
+ 832 1812
+ 847 1781
+ 846 1814
= 1815 912
= 1814 1
+ 833 853
+ 1771 1818
+ 847 1780
+ 832 1820
= 1821 1795
+ 1 847
= 952 1823
spec 15 833 367
spec 1824 853 1825
refl 1819
law 1827
subst 1822 1818 1784 1826 1828
+ 847 1795
+ 832 952
= 1830 1831
spec 960 1771 961
spec 1832 853 1833
subst 1817 1819 1785 1829 1834
refl 1813
law 1836
subst 1816 1812 1785 1835 1837
spec 1493 1778 1494
subst 1783 1813 1786 1838 1839
subst 1783 1786 1773 1811 1840
+ 1230 754
+ 1235 1774
= 1843 1491
= 1774 1
* 5 1157
* 17 122
+ 832 70
= 1847 1848
* 106 8
+ 142 333
= 1850 1851
all 1852
spec 74 5 367
spec 1853 106 1854
spec 1849 227 1855
= 1774 70
refl 754
law 1858
subst 1857 228 1157 1213 1859
subst 1845 1846 1778 1856 1860
refl 1842
law 1862
subst 1844 754 1778 1861 1863
+ 1 1774
= 1775 1865
refl 755
law 1867
subst 1866 753 1230 1568 1868
subst 1777 1842 1779 1864 1869
subst 1777 1779 1773 1841 1870
subst 1776 755 1773 1871 1868
+ 1771 832
+ 1784 1873
+ 832 846
+ 1787 1875
= 1876 1
+ 1771 1230
+ 853 1878
+ 1780 1795
+ 832 1797
= 1880 1881
* 106 410
+ 1883 8
+ 1883 1
+ 5 1885
= 1884 1886
all 1887
spec 34 853 367
spec 1888 1771 1889
spec 1882 1230 1890
+ 833 1873
+ 853 1892
+ 847 1875
+ 1780 1894
= 1895 1797
= 1894 1
+ 833 832
+ 1771 1898
+ 847 846
+ 832 1900
= 1901 1795
spec 1824 832 1825
refl 1899
law 1904
subst 1902 1898 1230 1903 1905
spec 1832 832 1833
subst 1897 1899 1878 1906 1907
refl 1893
law 1909
subst 1896 1892 1878 1908 1910
+ 1787 1
+ 1780 952
= 1912 1913
+ 1883 5
+ 1915 1
= 1916 1884
all 1917
spec 23 853 367
spec 1918 833 1919
spec 1914 1873 1920
subst 1877 1893 1879 1911 1921
subst 1877 1879 1773 1891 1922
+ 1784 313
+ 1787 1768
= 1925 1912
= 1768 1
+ 832 1771
+ 1 846
= 912 1929
spec 15 832 367
spec 1930 1771 1931
+ 832 142
+ 846 140
= 1934 912
spec 1713 5 1714
refl 1933
law 1937
subst 1935 142 1771 1936 1938
+ 1 140
= 1768 1940
spec 1074 17 1075
refl 313
law 1943
subst 1941 140 832 1942 1944
subst 1927 1933 1928 1939 1945
subst 1927 1928 1873 1932 1946
refl 1924
law 1948
subst 1926 313 1873 1947 1949
+ 1 1768
= 1769 1951
= 1767 1
+ 833 311
+ 847 559
= 1955 952
spec 1705 5 1706
refl 1954
law 1958
subst 1956 311 853 1957 1959
+ 1 559
= 1767 1961
spec 1066 17 1067
refl 312
law 1964
subst 1962 310 833 1963 1965
subst 1953 1954 1818 1960 1966
subst 1953 1818 1784 1826 1967
refl 314
law 1969
subst 1952 312 1784 1968 1970
subst 1770 1924 1874 1950 1971
subst 1770 1874 1773 1923 1972
subst 1770 1773 755 1872 1973
subst 1766 314 755 1974 367
+ 852 1229
+ 1397 1976
= 1 1765
+ 852 834
+ 1397 831
+ 1979 1980
+ 834 848
+ 833 845
+ 1982 1983
= 1984 1
+ 1397 1229
+ 852 1986
+ 833 1
+ 834 1988
+ 834 1
+ 833 1990
= 1989 1991
+ 848 8
+ 5 984
= 1993 1994
all 1995
spec 34 852 367
spec 1996 1397 1997
spec 1992 1229 1998
+ 834 1980
+ 852 2000
+ 848 1983
+ 834 2002
= 2003 1990
= 2002 1
+ 834 831
+ 1397 2006
+ 848 845
+ 833 2008
= 2009 1988
spec 986 831 987
refl 2007
law 2012
subst 2010 2006 1229 2011 2013
+ 848 1988
+ 833 984
= 2015 2016
spec 1000 1397 1001
spec 2017 831 2018
subst 2005 2007 1986 2014 2019
refl 2001
law 2021
subst 2004 2000 1986 2020 2022
+ 1982 1
+ 834 984
= 2024 2025
+ 848 5
+ 2027 1
= 2028 1993
all 2029
spec 23 852 367
spec 2030 834 2031
spec 2026 1980 2032
subst 1985 2001 1987 2023 2033
subst 1985 1987 1977 1999 2034
+ 1979 306
+ 1982 1764
= 2037 2024
= 1764 1
+ 831 1397
+ 1 845
= 872 2041
spec 15 831 367
spec 2042 1397 2043
+ 831 305
+ 845 310
= 2046 872
spec 1074 5 1075
refl 2045
law 2049
subst 2047 305 1397 2048 2050
+ 1 310
= 1764 2052
spec 1713 17 1714
refl 306
law 2055
subst 2053 304 831 2054 2056
subst 2039 2045 2040 2051 2057
subst 2039 2040 1980 2044 2058
refl 2036
law 2060
subst 2038 306 1980 2059 2061
+ 1 1764
= 1765 2063
= 1763 1
+ 834 852
spec 986 852 987
+ 834 302
+ 848 301
= 2069 984
spec 1066 5 1067
refl 2068
law 2072
subst 2070 302 852 2071 2073
+ 1 301
= 1763 2075
spec 1705 17 1706
refl 303
law 2078
subst 2076 301 834 2077 2079
subst 2065 2068 2066 2074 2080
subst 2065 2066 1979 2067 2081
refl 307
law 2083
subst 2064 303 1979 2082 2084
subst 1766 2036 1981 2062 2085
subst 1766 1981 1977 2035 2086
subst 1978 307 1977 2087 2084
+ 1397 852
+ 1229 2089
+ 1234 835
= 2091 1
+ 1397 1979
+ 831 2093
+ 833 1982
+ 845 2095
= 2096 1
+ 831 1979
+ 1397 2098
+ 845 1982
+ 833 2100
= 2101 1988
+ 845 1990
+ 834 872
= 2103 2104
spec 880 852 881
spec 2105 834 2106
refl 2099
law 2108
subst 2102 2098 1976 2107 2109
+ 845 1988
+ 833 872
= 2111 2112
spec 880 1397 881
spec 2113 1979 2114
subst 2097 2099 1977 2110 2115
+ 834 2089
+ 831 2117
+ 848 835
+ 845 2119
= 2120 872
= 2119 1
+ 1397 2066
+ 848 834
+ 833 2124
= 2125 1988
refl 2123
law 2127
subst 2126 2066 1979 2067 2128
spec 2017 852 2018
subst 2122 2123 2093 2129 2130
refl 2118
law 2132
subst 2121 2117 2093 2131 2133
spec 1292 2089 1293
subst 2092 2118 2094 2134 2135
subst 2092 2094 1977 2116 2136
+ 1229 751
+ 1234 1760
= 2139 1290
= 1760 1
* 5 1054
* 17 1139
+ 833 70
= 2143 2144
spec 1853 121 1854
spec 2145 230 2146
= 1760 70
refl 751
law 2149
subst 2148 231 1054 1097 2150
subst 2141 2142 2089 2147 2151
refl 2138
law 2153
subst 2140 751 2089 2152 2154
+ 1 1760
= 1761 2156
refl 752
law 2158
subst 2157 750 1229 1380 2159
subst 1762 2138 2090 2155 2160
subst 1762 2090 1977 2137 2161
subst 1762 1977 307 2088 2162
subst 1762 307 755 1975 2163
mp 756 1759 2164
intro 2165
= 658 327
+ 106 0
= 2168 1
= 129 1
= 1 658
add0 5
law 2172
refl 327
law 2174
subst 2171 327 5 2173 2175
subst 2170 5 327 2176 367
= 2168 107
= 1 5
refl 1
law 2180
subst 2179 1 0 367 2181
refl 658
law 2183
subst 2178 0 1 2182 2184
subst 2169 25 327 2177 2185
subst 2169 658 327 2186 2184
mp 2167 367 2187
intro 2188
dne 2189
intro 2190
mp 186 2166 2191
mp 669 367 2192
intro 2193
gen 2194
mp 101 749 2195
intro 2196
dne 2197
mp 343 367 2198
intro 2199
* 8 228
+ 2201 751
* 8 231
+ 2203 754
= 2202 2204
* 5 796
+ 2206 762
+ 2206 763
= 2207 2208
spec 807 2206 815
* 17 817
+ 2211 801
= 2212 1
* 18 387
+ 2214 1760
= 2215 1
* 18 389
+ 2217 1774
= 2218 1
+ 1397 854
+ 1771 2220
+ 830 2221
+ 829 2222
+ 2211 803
= 1 2224
= 2224 1
+ 2221 843
+ 834 1780
+ 833 2228
+ 832 2229
+ 2230 854
= 2231 1
+ 830 2220
+ 829 2233
+ 1771 2234
+ 853 2229
+ 852 2236
+ 832 2237
= 2238 1
+ 1771 2233
+ 829 2240
+ 832 2236
+ 852 2242
= 2243 868
+ 832 870
+ 853 1795
= 2245 2246
+ 846 8
+ 5 912
= 2248 2249
all 2250
spec 34 1771 367
spec 2251 830 2252
spec 2247 2220 2253
refl 2241
law 2255
subst 2244 2240 2222 2254 2256
+ 832 868
+ 852 1795
= 2258 2259
spec 2251 829 2252
spec 2260 2233 2261
subst 2239 2241 2223 2257 2262
+ 2220 843
+ 1771 2264
+ 2229 854
+ 832 2266
= 2267 1795
= 2266 1
+ 830 854
+ 829 2270
+ 1397 2271
+ 853 2228
+ 852 2273
+ 833 2274
= 2275 1
+ 1397 2270
+ 829 2277
+ 833 2273
+ 852 2279
= 2280 868
+ 833 870
+ 853 1988
= 2282 2283
+ 847 8
+ 5 952
= 2285 2286
all 2287
spec 34 1397 367
spec 2288 830 2289
spec 2284 854 2290
refl 2278
law 2292
subst 2281 2277 2233 2291 2293
+ 833 868
+ 852 1988
= 2295 2296
spec 2288 829 2289
spec 2297 2270 2298
subst 2276 2278 2234 2294 2299
+ 854 843
+ 1397 2301
+ 2228 854
+ 833 2303
= 2304 1988
= 2303 1
+ 830 853
+ 829 2307
+ 852 2308
+ 853 1780
+ 852 2310
+ 834 2311
= 2312 1
+ 852 2307
+ 829 2314
+ 834 2310
+ 852 2316
= 2317 868
+ 834 870
+ 853 1990
= 2319 2320
spec 1996 830 1997
spec 2321 853 2322
refl 2315
law 2324
subst 2318 2314 2270 2323 2325
+ 834 868
+ 852 1990
= 2327 2328
spec 1996 829 1997
spec 2329 2307 2330
subst 2313 2315 2271 2326 2331
+ 853 843
+ 852 2333
+ 1780 854
+ 834 2335
= 2336 1990
= 2335 1
+ 853 830
+ 829 2339
+ 1780 853
+ 852 2341
= 2342 868
+ 1 1780
= 1797 2344
spec 15 853 367
spec 2345 830 2346
refl 2340
law 2348
subst 2343 2339 2307 2347 2349
+ 1780 868
+ 852 1797
= 2351 2352
spec 1888 829 1889
spec 2353 830 2354
subst 2338 2340 2308 2350 2355
refl 2334
law 2357
subst 2337 2333 2308 2356 2358
+ 2228 1
+ 834 1797
= 2360 2361
spec 2030 853 2031
spec 2362 843 2363
subst 2306 2334 2309 2359 2364
subst 2306 2309 2271 2332 2365
refl 2302
law 2367
subst 2305 2301 2271 2366 2368
+ 2229 1
+ 833 2360
= 2370 2371
+ 847 5
+ 2373 1
= 2374 2285
all 2375
spec 23 1397 367
spec 2376 854 2377
spec 2372 843 2378
subst 2269 2302 2272 2369 2379
subst 2269 2272 2234 2300 2380
refl 2265
law 2382
subst 2268 2264 2234 2381 2383
+ 2230 1
+ 832 2370
= 2385 2386
+ 846 5
+ 2388 1
= 2389 2248
all 2390
spec 23 1771 367
spec 2391 2220 2392
spec 2387 843 2393
subst 2232 2265 2235 2384 2394
subst 2232 2235 2223 2263 2395
+ 2221 763
+ 2230 803
= 2398 2385
refl 2397
law 2400
subst 2399 763 843 1101 2401
= 2224 804
= 2211 1
* 5 1108
* 17 1112
= 2406 1
* 5 1107
+ 1771 2408
* 17 1111
+ 832 2410
= 2411 1795
= 2410 1
+ 1397 1320
* 17 1110
+ 833 2415
= 2416 1988
* 17 1093
+ 834 70
= 2418 2419
spec 1853 230 1854
spec 2420 227 2421
refl 2414
law 2423
subst 2417 1320 854 2422 2424
spec 2145 1056 2146
subst 2413 2414 2220 2425 2426
refl 2409
law 2428
subst 2412 2408 2220 2427 2429
spec 1849 1107 1855
subst 2407 2409 2221 2430 2431
= 2211 70
refl 2206
law 2434
subst 2433 796 1108 1218 2435
subst 2404 2405 2221 2432 2436
refl 2208
law 2438
subst 2403 2206 2221 2437 2439
subst 2226 2397 2227 2402 2440
subst 2226 2227 2223 2396 2441
subst 2225 2208 2223 2442 2439
+ 830 2089
+ 829 2444
+ 2445 1778
+ 853 835
+ 852 2447
+ 2448 1781
= 2449 1
+ 2444 1778
+ 829 2451
+ 2447 1781
+ 852 2453
= 2454 868
= 2453 1
+ 2089 1778
+ 830 2457
+ 835 1781
+ 853 2459
= 2460 870
= 2459 1
+ 1771 854
+ 1397 2463
+ 833 1795
+ 832 1988
= 2465 2466
spec 2288 1771 2289
spec 2467 854 2468
+ 852 1778
+ 1397 2470
+ 834 1781
+ 833 2472
= 2473 1988
+ 834 1795
+ 832 1990
= 2475 2476
spec 1996 1771 1997
spec 2477 853 2478
refl 2471
law 2480
subst 2474 2470 2463 2479 2481
+ 835 1
= 2483 1991
spec 2376 852 2377
spec 2484 1778 2485
subst 2462 2471 2464 2482 2486
subst 2462 2464 2221 2469 2487
refl 2458
law 2489
subst 2461 2457 2221 2488 2490
+ 2447 1
+ 853 2483
= 2492 2493
+ 1780 5
+ 2495 1
+ 1780 8
= 2496 2497
all 2498
spec 23 830 367
spec 2499 2089 2500
spec 2494 1778 2501
subst 2456 2458 2222 2491 2502
refl 2452
law 2504
subst 2455 2451 2222 2503 2505
+ 2448 1
+ 852 2492
= 2507 2508
spec 1313 2444 1314
spec 2509 1778 2510
subst 2450 2452 2223 2506 2511
+ 2445 754
+ 2448 1774
= 2514 2507
refl 2513
law 2516
subst 2515 754 1778 1861 2517
= 2218 1865
= 2217 1
* 13 1054
+ 5 17
* 2522 1056
= 2523 1
+ 843 2089
spec 1308 2089 1315
+ 1317 2142
+ 1320 1121
= 2528 1
+ 843 2142
+ 854 1121
= 2531 1306
refl 2530
law 2533
subst 2532 2142 2089 2147 2534
+ 1 1121
= 2528 2536
refl 2527
law 2538
subst 2537 1317 843 1338 2539
subst 2529 2530 2525 2535 2540
* 2522 1
+ 59 70
= 2542 2543
spec 79 5 1346
spec 2544 1054 2545
subst 2524 2527 2525 2541 2546
subst 2524 2525 2445 2526 2547
* 13 231
* 2522 389
= 2550 2542
refl 2549
law 2552
subst 2551 231 1054 1097 2553
= 2217 1357
= 25 42
spec 15 5 367
spec 2556 1 2557
refl 2203
law 2559
subst 2555 8 13 2558 2560
subst 2520 2549 2521 2554 2561
subst 2520 2521 2445 2548 2562
refl 2204
law 2564
subst 2519 2203 2445 2563 2565
subst 2219 2513 2446 2518 2566
subst 2219 2446 2223 2512 2567
subst 2219 2223 2208 2443 2568
subst 2216 2204 2208 2569 367
+ 1065 2221
+ 1390 2571
= 1 2215
+ 1065 1778
+ 1390 2574
+ 2575 2089
+ 1398 1781
+ 1397 2577
+ 2578 835
= 2579 1
+ 2574 2089
+ 1390 2581
+ 2577 835
+ 1397 2583
= 2584 1416
= 2583 1
+ 1778 2089
+ 1065 2587
+ 1781 835
+ 1398 2589
= 2590 1423
= 2589 1
+ 853 2089
+ 1771 2593
+ 1780 835
+ 832 2595
= 2596 1795
= 2595 1
+ 853 852
+ 1397 2599
+ 1780 834
+ 833 2601
= 2602 1988
spec 2345 852 2346
refl 2600
law 2605
subst 2603 2599 854 2604 2606
+ 1780 1988
+ 833 1797
= 2608 2609
spec 1888 1397 1889
spec 2610 852 2611
subst 2598 2600 2220 2607 2612
refl 2594
law 2614
subst 2597 2593 2220 2613 2615
+ 1781 1
= 2617 1881
spec 2391 853 2392
spec 2618 2089 2619
subst 2592 2594 2221 2616 2620
refl 2588
law 2622
subst 2591 2587 2221 2621 2623
+ 2577 1
+ 1398 2617
= 2625 2626
* 17 410
+ 2628 5
+ 2629 1
+ 2628 8
= 2630 2631
all 2632
spec 23 1065 367
spec 2633 1778 2634
spec 2627 2089 2635
subst 2586 2588 2571 2624 2636
refl 2582
law 2638
subst 2585 2581 2571 2637 2639
+ 2578 1
+ 1397 2625
= 2641 2642
spec 1515 2574 1516
spec 2643 2089 2644
subst 2580 2582 2572 2640 2645
+ 2575 751
+ 2578 1760
= 2648 2641
refl 2647
law 2650
subst 2649 751 2089 2152 2651
= 2215 2156
= 2214 1
* 13 1157
* 2522 1159
= 2656 1
+ 1505 1778
spec 1510 1778 1517
+ 1519 1846
* 17 1159
+ 1521 2661
= 2662 1
+ 1505 1846
+ 1507 2661
= 2665 1508
refl 2664
law 2667
subst 2666 1846 1778 1856 2668
+ 1 2661
= 2662 2670
refl 2660
law 2672
subst 2671 1519 1505 1537 2673
subst 2663 2664 2658 2669 2674
spec 2544 1157 2545
subst 2657 2660 2658 2675 2676
subst 2657 2658 2575 2659 2677
* 13 228
* 2522 387
= 2680 2542
refl 2679
law 2682
subst 2681 228 1157 1213 2683
= 2214 1551
refl 2201
law 2686
subst 2685 8 13 2558 2687
subst 2654 2679 2655 2684 2688
subst 2654 2655 2575 2678 2689
refl 2202
law 2691
subst 2653 2201 2575 2690 2692
subst 2216 2647 2576 2652 2693
subst 2216 2576 2572 2646 2694
subst 2573 2202 2572 2695 2692
+ 2221 1505
+ 2230 1507
= 2698 1
+ 1065 2220
+ 1390 2700
+ 1771 2701
+ 1398 2229
+ 1397 2703
+ 832 2704
= 2705 1
+ 1771 2700
+ 1390 2707
+ 832 2703
+ 1397 2709
= 2710 1416
+ 832 1423
+ 1398 1795
= 2712 2713
spec 2251 1065 2252
spec 2714 2220 2715
refl 2708
law 2717
subst 2711 2707 2571 2716 2718
+ 832 1416
+ 1397 1795
= 2720 2721
spec 2251 1390 2252
spec 2722 2700 2723
subst 2706 2708 2572 2719 2724
+ 2220 1505
+ 1771 2726
+ 2229 1507
+ 832 2728
= 2729 1795
= 2728 1
+ 1065 854
+ 1390 2732
+ 1397 2733
+ 1398 2228
+ 1397 2735
+ 833 2736
= 2737 1
+ 1397 2732
+ 1390 2739
+ 833 2735
+ 1397 2741
= 2742 1416
+ 833 1423
+ 1398 1988
= 2744 2745
spec 2288 1065 2289
spec 2746 854 2747
refl 2740
law 2749
subst 2743 2739 2700 2748 2750
+ 833 1416
+ 1397 1988
= 2752 2753
spec 2288 1390 2289
spec 2754 2732 2755
subst 2738 2740 2701 2751 2756
+ 854 1505
+ 1397 2758
+ 2228 1507
+ 833 2760
= 2761 1988
= 2760 1
+ 1065 853
+ 1390 2764
+ 852 2765
+ 1398 1780
+ 1397 2767
+ 834 2768
= 2769 1
+ 852 2764
+ 1390 2771
+ 834 2767
+ 1397 2773
= 2774 1416
+ 834 1423
+ 1398 1990
= 2776 2777
spec 1996 1065 1997
spec 2778 853 2779
refl 2772
law 2781
subst 2775 2771 2732 2780 2782
+ 834 1416
+ 1397 1990
= 2784 2785
spec 1996 1390 1997
spec 2786 2764 2787
subst 2770 2772 2733 2783 2788
+ 853 1505
+ 852 2790
+ 1780 1507
+ 834 2792
= 2793 1990
= 2792 1
+ 853 1065
+ 1390 2796
+ 1780 1398
+ 1397 2798
= 2799 1416
spec 2345 1065 2346
refl 2797
law 2802
subst 2800 2796 2764 2801 2803
+ 1780 1416
+ 1397 1797
= 2805 2806
spec 1888 1390 1889
spec 2807 1065 2808
subst 2795 2797 2765 2804 2809
refl 2791
law 2811
subst 2794 2790 2765 2810 2812
spec 2362 1505 2363
subst 2763 2791 2766 2813 2814
subst 2763 2766 2733 2789 2815
refl 2759
law 2817
subst 2762 2758 2733 2816 2818
spec 2372 1505 2378
subst 2731 2759 2734 2819 2820
subst 2731 2734 2701 2757 2821
refl 2727
law 2823
subst 2730 2726 2701 2822 2824
spec 2387 1505 2393
subst 2699 2727 2702 2825 2826
subst 2699 2702 2572 2725 2827
+ 2221 762
+ 2230 801
= 2830 2385
refl 2829
law 2832
subst 2831 762 1505 1735 2833
= 2212 802
refl 2207
law 2836
subst 2835 2206 2221 2437 2837
subst 2213 2829 2697 2834 2838
subst 2213 2697 2572 2828 2839
subst 2213 2572 2202 2696 2840
subst 2213 2202 2208 2570 2841
mp 2209 2210 2842
mp 764 795 2843
intro 2844
+ 1551 1760
+ 1357 1774
= 2846 2847
= 1 18
refl 8
law 2850
subst 2849 8 17 367 2851
subst 2848 17 8 2852 367
mp 2205 2845 2853
intro 2854
mp 756 2855 2164
intro 2856
= 106 1
= 18 1
= 18 25
subst 2860 1 0 367 2851
subst 2859 327 327 2175 2861
subst 2858 8 327 2862 2852
add0 17
law 2864
subst 2169 17 327 2863 2865
mp 2167 367 2866
intro 2867
dne 2868
intro 2869
mp 186 2857 2870
mp 669 367 2871
intro 2872
gen 2873
mp 197 367 2874
intro 2875
dne 2876
mp 343 367 2877
intro 2878
mp 746 2200 2879
intro 2880
dne 2881
intro 2882
intro 2883
gen 2884
gen 2885
gen 2886
gen 2887
gen 2888
gen 2889
mp 351 745 2890
intro 2891
= 25 162
imp 2893 83
all 2894
imp 2895 83
imp 180 102
imp 2896 2897
spec 119 1 367
spec 118 187 2899
spec 2898 5 2900
spec 96 1 367
mp 96 2901 2902
mp 294 2903 367
s 1765
+ 2905 1
= 2906 1769
imp 2907 83
all 2908
imp 2909 83
s 1761
+ 2911 1
= 2912 1769
imp 2913 83
all 2914
imp 2915 83
= 2906 2911
imp 2917 83
all 2918
imp 2919 83
* 410 121
+ 2921 529
* 230 121
+ 2923 536
+ 2922 2924
s 2925
+ 2926 1
* 121 411
* 106 413
+ 2928 2929
s 2930
= 2927 2931
imp 2932 83
all 2933
imp 2934 83
+ 2931 1
= 2936 5
imp 2937 83
all 2938
imp 2939 83
= 2927 5
imp 2941 83
all 2942
imp 2943 83
imp 2940 2944
imp 2935 2945
* 433 230
+ 2947 2921
* 227 230
* 386 121
+ 2949 2950
+ 2948 2951
s 2952
+ 2953 1
= 2954 17
imp 2955 83
all 2956
imp 2957 83
= 2954 5
imp 2959 83
all 2960
imp 2961 83
imp 102 2962
imp 2958 2963
all 2964
s 752
spec 119 308 367
spec 2965 2966 2967
spec 2946 314 2968
= 308 2966
= 2905 1
imp 2971 2944
spec 104 308 367
spec 2972 2966 2973
+ 51 1977
= 1 2911
= 2911 1
+ 1977 51
+ 834 1234
+ 833 2979
+ 2980 51
= 2981 1
+ 51 1976
+ 1397 2983
+ 833 221
+ 51 1988
= 2985 2986
spec 2288 51 2289
spec 2987 1976 2988
+ 1976 51
+ 1397 2990
+ 2979 51
+ 833 2992
= 2993 1988
= 2992 1
+ 51 1229
+ 852 2996
+ 834 221
+ 51 1990
= 2998 2999
spec 1996 51 1997
spec 3000 1229 3001
+ 1229 51
+ 852 3003
+ 1234 51
+ 834 3005
= 3006 1990
= 3005 1
+ 51 834
+ 831 3009
+ 845 221
+ 51 872
= 3011 3012
spec 880 51 881
spec 3013 834 3014
+ 834 51
+ 831 3016
+ 848 51
+ 845 3018
= 3019 872
spec 986 51 987
refl 3017
law 3022
subst 3020 3016 3009 3021 3023
spec 1292 51 1293
subst 3008 3017 3010 3024 3025
subst 3008 3010 2996 3015 3026
refl 3004
law 3028
subst 3007 3003 2996 3027 3029
+ 2979 1
+ 834 1290
= 3031 3032
spec 2030 1229 2031
spec 3033 51 3034
subst 2995 3004 2997 3030 3035
subst 2995 2997 2983 3002 3036
refl 2991
law 3038
subst 2994 2990 2983 3037 3039
+ 2980 1
+ 833 3031
= 3041 3042
spec 2376 1976 2377
spec 3043 51 3044
subst 2982 2991 2984 3040 3045
subst 2982 2984 2975 2989 3046
s 1977
= 1 2981
+ 1977 0
s 3050
+ 2980 0
s 3052
= 3053 187
add0 1977
law 3055
refl 3051
law 3057
subst 3054 3050 1977 3056 3058
addS 1977 0
law 3060
subst 2982 3051 3048 3059 3061
refl 2978
law 3063
subst 3049 2978 3048 3062 3064
= 2911 187
refl 2966
law 3067
subst 3066 752 1977 2162 3068
subst 2977 3048 2978 3065 3069
subst 2977 2978 2975 3047 3070
subst 2976 2966 2975 3071 3068
= 2905 187
refl 308
law 3074
subst 3073 307 1977 2087 3075
subst 2971 3048 2978 3065 3076
subst 2971 2978 2975 3047 3077
subst 2971 2975 2966 3072 3078
mp 2970 2974 3079
mp 2920 2969 3080
+ 1775 1
= 3082 1769
imp 3083 83
all 3084
imp 3085 83
= 2912 1775
imp 3087 83
all 3088
imp 3089 83
* 121 413
* 106 411
+ 3091 3092
= 2936 3093
imp 3094 83
all 3095
imp 3096 83
+ 3093 1
= 3098 5
imp 3099 83
all 3100
imp 3101 83
imp 3102 2940
imp 3097 3103
* 230 775
* 121 436
+ 3105 3106
s 3107
+ 3108 1
= 3109 17
imp 3110 83
all 3111
imp 3112 83
= 3109 5
imp 3114 83
all 3115
imp 3116 83
imp 102 3117
imp 3113 3118
all 3119
spec 119 2966 367
spec 3120 755 3121
spec 3104 314 3122
s 2215
+ 3124 1
= 3125 2218
imp 3126 83
all 3127
imp 3128 83
* 5 411
+ 3130 2929
s 3131
+ 3132 1
* 5 413
+ 3134 3092
= 3133 3135
imp 3136 83
all 3137
imp 3138 83
subst 3139 8 17 367 367
intro 3140
+ 801 2211
s 3142
+ 3143 1
= 3144 2218
imp 3145 83
all 3146
imp 3147 83
= 3125 3143
imp 3149 83
all 3150
imp 3151 83
+ 106 17
* 3153 411
+ 3154 2929
s 3155
+ 3156 1
+ 411 413
* 106 3158
+ 808 3159
s 3160
= 3157 3161
imp 3162 83
all 3163
imp 3164 83
+ 3161 1
= 3166 5
imp 3167 83
all 3168
imp 3169 83
= 3157 5
imp 3171 83
all 3172
imp 3173 83
imp 3170 3174
imp 3165 3175
* 342 775
+ 3177 3106
s 3178
+ 3179 1
= 3180 17
imp 3181 83
all 3182
imp 3183 83
= 3180 5
imp 3185 83
all 3186
imp 3187 83
imp 102 3188
imp 3184 3189
all 3190
+ 762 2206
s 3192
s 2202
spec 119 3194 367
spec 3191 3193 3195
spec 3176 2204 3196
= 3194 3193
= 3124 1
imp 3199 3174
spec 104 3194 367
spec 3200 3193 3201
+ 51 2572
= 1 3143
= 3143 1
+ 2572 51
+ 1398 2230
+ 1397 3207
+ 3208 51
= 3209 1
+ 51 2571
+ 1390 3211
+ 1397 221
+ 51 1416
= 3213 3214
+ 5 1988
= 1513 3216
all 3217
spec 34 1390 367
spec 3218 51 3219
spec 3215 2571 3220
+ 2571 51
+ 1390 3222
+ 3207 51
+ 1397 3224
= 3225 1416
= 3224 1
+ 51 2221
+ 1065 3228
+ 1398 221
+ 51 1423
= 3230 3231
+ 2628 1
+ 5 3233
= 2631 3234
all 3235
spec 34 1065 367
spec 3236 51 3237
spec 3232 2221 3238
+ 2221 51
+ 1065 3240
+ 2230 51
+ 1398 3242
= 3243 1423
= 3242 1
+ 51 2220
+ 1771 3246
+ 832 221
+ 51 1795
= 3248 3249
spec 2251 51 2252
spec 3250 2220 3251
+ 2220 51
+ 1771 3253
+ 2229 51
+ 832 3255
= 3256 1795
= 3255 1
+ 51 854
+ 1397 3259
spec 2987 854 2988
+ 854 51
+ 1397 3262
+ 2228 51
+ 833 3264
= 3265 1988
= 3264 1
+ 51 853
+ 852 3268
spec 3000 853 3001
+ 853 51
+ 852 3271
+ 1780 51
+ 834 3273
= 3274 1990
spec 2345 51 2346
refl 3272
law 3277
subst 3275 3271 3268 3276 3278
spec 2362 51 2363
subst 3267 3272 3269 3279 3280
subst 3267 3269 3259 3270 3281
refl 3263
law 3283
subst 3266 3262 3259 3282 3284
spec 2372 51 2378
subst 3258 3263 3260 3285 3286
subst 3258 3260 3246 3261 3287
refl 3254
law 3289
subst 3257 3253 3246 3288 3290
spec 2387 51 2393
subst 3245 3254 3247 3291 3292
subst 3245 3247 3228 3252 3293
refl 3241
law 3295
subst 3244 3240 3228 3294 3296
+ 3207 1
+ 1398 2385
= 3298 3299
spec 2633 2221 2634
spec 3300 51 3301
subst 3227 3241 3229 3297 3302
subst 3227 3229 3211 3239 3303
refl 3223
law 3305
subst 3226 3222 3211 3304 3306
+ 3208 1
+ 1397 3298
= 3308 3309
spec 1515 2571 1516
spec 3310 51 3311
subst 3210 3223 3212 3307 3312
subst 3210 3212 3203 3221 3313
s 2572
= 1 3209
+ 2572 0
s 3317
+ 3208 0
s 3319
= 3320 187
add0 2572
law 3322
refl 3318
law 3324
subst 3321 3317 2572 3323 3325
addS 2572 0
law 3327
subst 3210 3318 3315 3326 3328
refl 3206
law 3330
subst 3316 3206 3315 3329 3331
= 3143 187
= 3142 1
+ 1505 2221
spec 1510 2221 1517
+ 1505 2206
+ 1507 2211
= 3338 1508
refl 3337
law 3340
subst 3339 2206 2221 2437 3341
+ 1 2211
= 3142 3343
refl 3192
law 3345
subst 3344 762 1505 1735 3346
subst 3334 3337 3335 3342 3347
subst 3334 3335 2572 3336 3348
refl 3193
law 3350
subst 3333 3192 2572 3349 3351
subst 3205 3315 3206 3332 3352
subst 3205 3206 3203 3314 3353
subst 3204 3193 3203 3354 3351
= 3124 187
refl 3194
law 3357
subst 3356 2202 2572 2695 3358
subst 3199 3315 3206 3332 3359
subst 3199 3206 3203 3314 3360
subst 3199 3203 3193 3355 3361
mp 3198 3202 3362
mp 3152 3197 3363
+ 803 2211
+ 3365 1
= 3366 2218
imp 3367 83
all 3368
imp 3369 83
= 3144 3365
imp 3371 83
all 3372
imp 3373 83
* 413 17
+ 3375 3159
= 3166 3376
imp 3377 83
all 3378
imp 3379 83
+ 3376 1
= 3381 5
imp 3382 83
all 3383
imp 3384 83
imp 3385 3170
imp 3380 3386
* 775 106
+ 775 436
* 121 3389
+ 3388 3390
s 3391
+ 3392 1
= 3393 17
imp 3394 83
all 3395
imp 3396 83
= 3393 5
imp 3398 83
all 3399
imp 3400 83
imp 102 3401
imp 3397 3402
all 3403
+ 763 2206
spec 119 3193 367
spec 3404 3405 3406
spec 3387 2204 3407
+ 2211 1
= 3409 2211
imp 3410 83
all 3411
imp 3412 83
s 801
+ 3414 1
= 3415 803
imp 3416 83
all 3417
imp 3418 83
s 808
+ 3420 1
= 3421 3375
imp 3422 83
all 3423
imp 3424 83
+ 3159 1
= 3426 5
imp 3427 83
all 3428
imp 3429 83
+ 3375 5
= 3166 3431
imp 3432 83
all 3433
imp 3434 83
imp 3430 3435
imp 3425 3436
s 3388
+ 3438 1
* 436 106
= 3439 3440
imp 3441 83
all 3442
imp 3443 83
+ 3388 17
s 3445
+ 3446 1
+ 3440 5
= 3447 3448
imp 3449 83
all 3450
imp 3451 83
imp 102 3452
imp 3444 3453
all 3454
+ 458 386
* 3456 121
s 3457
+ 3458 1
= 3459 106
imp 3460 83
all 3461
imp 3462 83
+ 3457 17
s 3464
+ 3465 1
= 3466 129
imp 3467 83
all 3468
imp 3469 83
imp 102 3470
imp 3463 3471
all 3472
all 3473
spec 272 762 367
spec 3474 763 3475
spec 3455 2206 3476
spec 3437 2206 3477
* 413 5
= 3421 3479
imp 3480 83
all 3481
imp 3482 83
imp 102 3483
imp 277 3484
imp 553 3485
s 775
+ 3487 1
= 3488 436
imp 3489 83
all 3490
imp 3491 83
* 775 17
s 3493
+ 3494 1
* 436 5
= 3495 3496
imp 3497 83
all 3498
imp 3499 83
imp 102 3500
imp 277 3501
imp 3492 3502
all 3503
s 3456
+ 3505 1
= 3506 106
imp 3507 83
all 3508
imp 3509 83
* 3456 17
s 3511
+ 3512 1
= 3513 142
imp 3514 83
all 3515
imp 3516 83
imp 102 3517
imp 277 3518
imp 3510 3519
all 3520
all 3521
spec 289 228 367
spec 3522 231 3523
spec 3504 1 3524
spec 3486 1 3525
mp 528 3526 367
imp 379 377
imp 91 3528
spec 204 0 367
spec 3529 1 3530
spec 91 1 367
mp 91 3531 3532
refl 0
law 3534
subst 185 0 1 367 3535
mp 185 367 3536
intro 3537
mp 379 3533 3538
intro 3539
= 5 17
= 163 106
imp 3542 83
all 3543
imp 3544 83
s 106
+ 3546 1
= 3547 5
imp 3548 83
all 3549
imp 3550 83
= 17 1
imp 3552 83
imp 3551 3553
spec 183 5 367
spec 3554 17 3555
mp 3545 3556 367
= 658 1
= 658 25
subst 3559 0 1 2182 2175
subst 3558 8 17 367 3560
subst 3552 327 17 3561 2176
mp 3541 3557 3562
intro 3563
dne 3564
intro 3565
mp 186 3540 3566
mp 377 3527 3567
spec 86 1 367
mp 86 3568 3569
mp 3419 3478 3570
spec 86 2206 367
mp 3413 3571 3572
mp 3374 3408 3573
= 3405 2204
= 3365 1
imp 3576 3385
spec 104 3405 367
spec 3577 2204 3578
= 1 2218
subst 3580 2204 2223 2568 2565
+ 843 2221
spec 1308 2221 1315
+ 843 2206
+ 854 2211
= 3585 1306
refl 3584
law 3587
subst 3586 2206 2221 2437 3588
= 3365 3343
refl 3405
law 3591
subst 3590 763 843 1101 3592
subst 3576 3584 3582 3589 3593
subst 3576 3582 2223 3583 3594
subst 3576 2223 2204 3581 3595
mp 3575 3579 3596
mp 3370 3574 3597
mp 3148 3364 3598
mp 3129 3141 3599
mp 3090 3123 3600
= 755 314
imp 1777 3102
spec 104 755 367
spec 3603 314 3604
= 1 1769
subst 3606 314 1773 1973 1970
subst 1777 1773 314 3607 1871
mp 3602 3605 3608
mp 3086 3601 3609
mp 2916 3081 3610
mp 2910 367 3611
intro 3612
gen 3613
mp 197 2904 3614
intro 3615
dne 3616
intro 3617
intro 3618
gen 3619
gen 3620
gen 3621
gen 3622
gen 3623
gen 3624
mp 326 2892 3625
intro 3626
* 256 17
+ 3628 1
= 3629 142
imp 3630 83
all 3631
imp 3632 83
= 279 3628
imp 3634 83
all 3635
imp 3636 83
s 539
+ 3638 1
s 230
* 3640 106
= 3639 3641
imp 3642 83
all 3643
imp 3644 83
+ 3641 1
= 3646 5
imp 3647 83
all 3648
imp 3649 83
= 3639 5
imp 3651 83
all 3652
imp 3653 83
imp 3650 3654
imp 3645 3655
* 227 121
s 3657
+ 3658 1
= 3659 17
imp 3660 83
all 3661
imp 3662 83
= 3659 5
imp 3664 83
all 3665
imp 3666 83
imp 102 3667
imp 3663 3668
all 3669
* 3546 5
s 142
spec 119 3672 367
spec 3670 3671 3673
spec 3656 70 3674
+ 140 51
+ 3676 1
= 3677 3628
imp 3678 83
all 3679
imp 3680 83
= 279 3676
imp 3682 83
all 3683
imp 3684 83
+ 539 51
= 3639 3686
imp 3687 83
all 3688
imp 3689 83
+ 3686 1
= 3691 5
imp 3692 83
all 3693
imp 3694 83
imp 3695 3654
imp 3690 3696
+ 142 51
spec 3670 3698 3673
spec 3697 3671 3699
= 3672 3698
= 278 1
imp 3702 3654
spec 104 3672 367
spec 3703 3698 3704
+ 51 1771
= 1 3676
= 3676 1
+ 1771 51
+ 1 832
= 1795 3710
spec 15 1771 367
spec 3711 51 3712
+ 1 51
= 3676 3714
refl 3698
law 3716
subst 3715 142 1771 1936 3717
subst 3708 3709 3706 3713 3718
subst 3707 3698 3706 3719 3717
s 1771
+ 832 51
= 1 3722
= 3722 1
+ 1771 0
s 3725
+ 832 0
s 3727
= 3728 187
add0 1771
law 3730
refl 3726
law 3732
subst 3729 3725 1771 3731 3733
addS 1771 0
law 3735
subst 3724 3726 3721 3734 3736
refl 3709
law 3738
subst 3723 3709 3721 3737 3739
= 278 187
refl 3672
law 3742
subst 3741 142 1771 1936 3743
subst 3702 3721 3709 3740 3744
subst 3702 3709 3706 3713 3745
subst 3702 3706 3698 3720 3746
mp 3701 3705 3747
mp 3685 3700 3748
+ 140 17
+ 3750 1
= 3751 3628
imp 3752 83
all 3753
imp 3754 83
= 3677 3750
imp 3756 83
all 3757
imp 3758 83
+ 539 106
= 3691 3760
imp 3761 83
all 3762
imp 3763 83
+ 3760 1
= 3765 5
imp 3766 83
all 3767
imp 3768 83
imp 3769 3695
imp 3764 3770
+ 3657 51
+ 3772 1
= 3773 17
imp 3774 83
all 3775
imp 3776 83
= 3773 5
imp 3778 83
all 3779
imp 3780 83
imp 102 3781
imp 3777 3782
all 3783
+ 142 5
spec 119 3698 367
spec 3784 3785 3786
spec 3771 3671 3787
= 141 140
imp 3789 83
all 3790
imp 3791 83
+ 539 1
= 3793 539
imp 3794 83
all 3795
imp 3796 83
+ 539 5
= 3691 3798
imp 3799 83
all 3800
imp 3801 83
imp 377 3802
imp 3797 3803
+ 3657 1
= 3805 3657
imp 3806 83
all 3807
imp 3808 83
+ 3657 17
+ 3810 1
+ 3657 5
= 3811 3812
imp 3813 83
all 3814
imp 3815 83
imp 102 3816
imp 3809 3817
all 3818
* 386 230
+ 3820 1
= 3821 106
imp 3822 83
all 3823
imp 3824 83
+ 3820 17
+ 3826 1
= 3827 129
imp 3828 83
all 3829
imp 3830 83
imp 102 3831
imp 3825 3832
all 3833
all 3834
spec 138 142 367
spec 3835 142 3836
spec 3819 51 3837
spec 3804 5 3838
spec 86 142 367
mp 3792 3839 3840
mp 277 3841 367
mp 3759 3788 3842
= 3785 3671
= 3750 1
imp 3845 3769
spec 104 3785 367
spec 3846 3671 3847
+ 5 1771
= 1 3628
= 3628 1
+ 51 106
* 3852 5
+ 51 121
* 3854 17
= 3855 1
* 51 5
+ 3857 142
* 51 17
+ 3859 140
= 3860 1
+ 5 142
+ 17 140
= 3863 25
refl 3862
law 3865
subst 3864 142 1771 1936 3866
= 3860 1940
spec 56 5 367
refl 3858
law 3870
subst 3868 3857 5 3869 3871
subst 3861 3862 3849 3867 3872
* 3854 1
+ 55 331
= 3874 3875
+ 51 5
* 3877 1
+ 55 59
= 3878 3879
all 3880
spec 80 51 367
spec 3881 106 3882
spec 3876 5 3883
subst 3856 3858 3849 3873 3884
* 1 17
= 3628 3886
= 256 1
+ 106 51
+ 1 121
= 122 3890
spec 15 106 367
spec 3891 51 3892
+ 121 51
= 1 3894
= 3894 1
s 2168
+ 121 0
s 3898
= 3899 187
add0 106
law 3901
refl 3897
law 3903
subst 3900 2168 106 3902 3904
addS 106 0
law 3906
subst 3896 3897 3546 3905 3907
refl 3889
law 3909
subst 3895 3889 3546 3908 3910
subst 3888 3889 3852 3893 3911
refl 3671
law 3913
subst 3887 3546 3852 3912 3914
subst 3851 3853 3849 3885 3915
subst 3850 3671 3849 3916 3914
+ 1771 5
spec 3711 5 3712
= 3750 42
refl 3785
law 3921
subst 3920 142 1771 1936 3922
subst 3845 3918 3849 3919 3923
subst 3845 3849 3671 3917 3924
mp 3844 3848 3925
mp 3755 3843 3926
mp 3681 3749 3927
mp 3637 3675 3928
+ 3640 1
= 3930 121
imp 3931 83
all 3932
imp 3933 83
= 3646 305
imp 3935 83
all 3936
imp 3937 83
imp 115 3938
imp 3934 3939
s 227
+ 3941 1
= 3942 230
imp 3943 83
all 3944
imp 3945 83
* 3941 17
+ 3947 1
= 3948 302
imp 3949 83
all 3950
imp 3951 83
imp 102 3952
imp 3946 3953
all 3954
s 386
+ 3956 1
= 3957 106
imp 3958 83
all 3959
imp 3960 83
* 3956 17
+ 3962 1
= 3963 142
imp 3964 83
all 3965
imp 3966 83
imp 102 3967
imp 3961 3968
all 3969
all 3970
spec 151 3546 367
spec 3971 17 3972
spec 3955 5 3973
spec 3940 1 3974
mp 261 3975 367
mp 102 3976 367
mp 3633 3929 3977
intro 3978
intro 3979
intro 3980
gen 3981
gen 3982
gen 3983
gen 3984
mp 290 3627 3985
intro 3986
+ 256 17
+ 3988 1
= 3989 129
imp 3990 83
all 3991
imp 3992 83
= 263 3988
imp 3994 83
all 3995
imp 3996 83
s 399
+ 3998 1
+ 3640 106
= 3999 4000
imp 4001 83
all 4002
imp 4003 83
+ 4000 1
= 4005 5
imp 4006 83
all 4007
imp 4008 83
= 3999 5
imp 4010 83
all 4011
imp 4012 83
imp 4009 4013
imp 4004 4014
+ 227 121
s 4016
+ 4017 1
= 4018 17
imp 4019 83
all 4020
imp 4021 83
= 4018 5
imp 4023 83
all 4024
imp 4025 83
imp 102 4026
imp 4022 4027
all 4028
+ 3546 5
s 129
spec 119 4031 367
spec 4029 4030 4032
spec 4015 25 4033
= 4031 4030
= 262 1
imp 4036 4013
spec 104 4031 367
spec 4037 4030 4038
= 1 3988
s 122
= 257 4041
spec 11 106 367
spec 4042 5 4043
refl 4030
law 4045
subst 4040 4030 4031 4044 4046
mp 4035 4039 4047
mp 3997 4034 4048
= 4005 395
imp 4050 83
all 4051
imp 4052 83
imp 115 4053
imp 3934 4054
+ 3941 17
+ 4056 1
= 4057 239
imp 4058 83
all 4059
imp 4060 83
imp 102 4061
imp 3946 4062
all 4063
+ 3956 17
+ 4065 1
= 4066 129
imp 4067 83
all 4068
imp 4069 83
imp 102 4070
imp 3961 4071
all 4072
all 4073
spec 138 3546 367
spec 4074 17 4075
spec 4064 5 4076
spec 4055 1 4077
mp 261 4078 367
mp 102 4079 367
mp 3993 4049 4080
intro 4081
intro 4082
gen 4083
gen 4084
gen 4085
gen 4086
mp 273 3987 4087
intro 4088
+ 228 18
+ 4090 1
= 4091 240
imp 4092 83
all 4093
imp 4094 83
= 238 4090
imp 4096 83
all 4097
imp 4098 83
+ 394 127
+ 4100 1
+ 387 3153
= 4101 4102
imp 4103 83
all 4104
imp 4105 83
+ 4102 1
= 4107 5
imp 4108 83
all 4109
imp 4110 83
= 4101 5
imp 4112 83
all 4113
imp 4114 83
imp 4111 4115
imp 4106 4116
+ 122 129
+ 410 121
+ 4119 399
+ 4120 1
= 4121 17
imp 4122 83
all 4123
imp 4124 83
= 4121 5
imp 4126 83
all 4127
imp 4128 83
imp 102 4129
imp 4125 4130
all 4131
+ 341 8
+ 239 25
spec 119 4134 367
spec 4132 4133 4135
spec 4117 4118 4136
= 4134 4133
= 237 1
imp 4139 4115
spec 104 4134 367
spec 4140 4133 4141
+ 17 230
+ 5 4143
+ 1 4144
= 1 4090
= 4090 1
+ 4143 13
+ 1157 2522
= 4149 1
+ 5 230
+ 1 4151
+ 17 4152
+ 17 227
+ 5 4154
+ 106 4155
= 4156 1
+ 17 4151
+ 1 4158
+ 106 4154
+ 5 4160
= 4161 8
+ 106 25
+ 17 107
= 4163 4164
+ 121 8
+ 5 122
= 4166 4167
all 4168
spec 34 17 367
spec 4169 5 4170
spec 4165 230 4171
refl 4159
law 4173
subst 4162 4158 4144 4172 4174
+ 106 8
+ 5 107
= 4176 4177
spec 4169 1 4170
spec 4178 4151 4179
subst 4157 4159 4145 4175 4180
+ 230 13
+ 17 4182
+ 227 2522
+ 106 4184
= 4185 107
= 4184 1
+ 1 239
+ 5 236
= 4189 8
spec 1095 5 1096
refl 4188
law 4192
subst 4190 239 4151 4191 4193
+ 227 8
+ 5 1093
= 4195 4196
+ 386 8
+ 5 1171
= 4198 4199
all 4200
spec 34 230 367
spec 4201 1 4202
spec 4197 5 4203
subst 4187 4188 4152 4194 4204
refl 4183
law 4206
subst 4186 4182 4152 4205 4207
+ 1157 1
+ 106 1093
= 4209 4210
+ 395 1
= 4212 4166
all 4213
spec 23 17 367
spec 4214 230 4215
spec 4211 13 4216
subst 4150 4183 4153 4208 4217
subst 4150 4153 4145 4181 4218
+ 4143 8
+ 1157 18
= 4221 4209
refl 4220
law 4223
subst 4222 8 13 2558 4224
+ 1 18
= 4090 4226
spec 1095 17 1096
refl 4133
law 4229
subst 4227 341 4143 4228 4230
subst 4147 4220 4148 4225 4231
subst 4147 4148 4145 4219 4232
subst 4146 4133 4145 4233 4230
+ 4151 42
+ 4154 1302
= 4236 1
+ 1 4143
+ 5 4238
all 4178
spec 34 5 367
spec 4240 1 4241
spec 32 4143 4242
+ 230 42
+ 5 4244
+ 227 1302
+ 17 4246
= 4247 25
= 4246 1
+ 1 341
+ 5 228
= 4251 8
refl 4250
law 4253
subst 4252 341 4143 4228 4254
spec 4197 17 4203
subst 4249 4250 4238 4255 4256
refl 4245
law 4258
subst 4248 4244 4238 4257 4259
+ 4154 1
+ 17 1093
= 4261 4262
= 153 4176
all 4264
spec 23 5 367
spec 4265 230 4266
spec 4263 42 4267
subst 4237 4245 4239 4260 4268
subst 4237 4239 4145 4243 4269
+ 4151 25
+ 4154 129
= 4272 4261
refl 4271
law 4274
subst 4273 25 42 1362 4275
+ 1 129
= 237 4277
refl 4134
law 4279
subst 4278 239 4151 4191 4280
subst 4139 4271 4235 4276 4281
subst 4139 4235 4145 4270 4282
subst 4139 4145 4133 4234 4283
mp 4138 4142 4284
mp 4099 4137 4285
+ 231 18
+ 4287 1
= 4288 240
imp 4289 83
all 4290
imp 4291 83
= 4091 4287
imp 4293 83
all 4294
imp 4295 83
+ 389 3153
= 4107 4297
imp 4298 83
all 4299
imp 4300 83
+ 4297 1
= 4302 5
imp 4303 83
all 4304
imp 4305 83
imp 4306 4111
imp 4301 4307
+ 411 342
+ 4309 1
= 4310 17
imp 4311 83
all 4312
imp 4313 83
= 4310 5
imp 4315 83
all 4316
imp 4317 83
imp 102 4318
imp 4314 4319
all 4320
+ 342 8
spec 119 4133 367
spec 4321 4322 4323
spec 4308 4118 4324
= 19 18
imp 4326 83
all 4327
imp 4328 83
+ 3153 1
= 4330 5
imp 4331 83
all 4332
imp 4333 83
+ 389 5
= 4107 4335
imp 4336 83
all 4337
imp 4338 83
imp 4334 4339
imp 393 4340
+ 411 17
+ 4342 1
+ 413 5
= 4343 4344
imp 4345 83
all 4346
imp 4347 83
imp 102 4348
imp 417 4349
all 4350
+ 775 1
= 4352 106
imp 4353 83
all 4354
imp 4355 83
+ 775 17
+ 4357 1
= 4358 129
imp 4359 83
all 4360
imp 4361 83
imp 102 4362
imp 4356 4363
all 4364
all 4365
spec 138 341 367
spec 4366 342 4367
spec 4351 8 4368
spec 4341 8 4369
mp 235 4370 367
spec 86 8 367
mp 4329 4371 4372
mp 4296 4325 4373
= 4322 4118
= 4287 1
imp 4376 4306
spec 104 4322 367
spec 4377 4118 4378
+ 106 121
+ 5 4380
+ 1 4381
= 1 240
= 240 1
+ 3890 1302
+ 17 121
+ 4151 4386
= 4387 1
+ 121 1302
+ 1 4389
+ 230 4386
+ 5 4391
= 4392 8
= 4391 1
+ 5 342
+ 17 231
= 4396 25
+ 1 230
= 1139 4398
spec 15 121 367
spec 4399 106 4400
refl 4395
law 4402
subst 4397 342 4380 4401 4403
+ 230 25
+ 17 1139
= 4405 4406
all 4197
spec 34 121 367
spec 4408 5 4409
spec 4407 106 4410
subst 4394 4395 4381 4404 4411
refl 4390
law 4413
subst 4393 4389 4381 4412 4414
+ 4151 1
+ 5 1139
= 4416 4417
spec 23 1 367
spec 22 121 4419
spec 4418 1302 4420
subst 4388 4390 4382 4415 4421
+ 3890 129
+ 4151 127
= 4424 4416
spec 3891 5 3892
refl 4423
law 4427
subst 4425 129 1302 4426 4428
+ 1 127
= 240 4430
spec 4399 1 4400
refl 4118
law 4433
subst 4431 122 3890 4432 4434
subst 4384 4423 4385 4429 4435
subst 4384 4385 4382 4422 4436
subst 4383 4118 4382 4437 4434
+ 4380 13
+ 1054 2522
= 4440 1
+ 5 121
+ 1 4442
+ 106 4443
+ 121 4144
= 4445 1
+ 106 4442
+ 1 4447
+ 121 4143
+ 5 4449
= 4450 8
+ 121 25
+ 17 122
= 4452 4453
= 1198 4417
all 4455
spec 34 106 367
spec 4456 5 4457
spec 4454 121 4458
refl 4448
law 4460
subst 4451 4447 4381 4459 4461
spec 4456 1 4457
spec 4168 4442 4463
subst 4446 4448 4382 4462 4464
+ 121 13
+ 106 4466
+ 230 2522
+ 121 4468
= 4469 122
= 4468 1
+ 1 395
+ 5 341
= 4473 8
spec 4399 5 4400
refl 4472
law 4476
subst 4474 395 4442 4475 4477
spec 4408 1 4409
spec 4455 5 4479
subst 4471 4472 4443 4478 4480
refl 4467
law 4482
subst 4470 4466 4443 4481 4483
+ 1054 1
+ 121 1139
= 4485 4486
spec 1200 121 1201
spec 4487 13 4488
subst 4441 4467 4444 4484 4489
subst 4441 4444 4382 4465 4490
+ 4380 8
+ 1054 18
= 4493 4485
refl 4492
law 4495
subst 4494 8 13 2558 4496
= 4287 4226
refl 4322
law 4499
subst 4498 342 4380 4401 4500
subst 4376 4492 4439 4497 4501
subst 4376 4439 4382 4491 4502
subst 4376 4382 4118 4438 4503
mp 4375 4379 4504
mp 4292 4374 4505
mp 4095 4286 4506
intro 4507
mp 245 367 4508
+ 387 5
+ 4510 1
= 4511 4335
imp 4512 83
all 4513
imp 4514 83
imp 4515 393
+ 411 5
+ 4517 1
= 4518 18
imp 4519 83
all 4520
imp 4521 83
= 412 17
imp 4523 83
all 4524
imp 4525 83
imp 4522 4526
all 4527
spec 160 341 367
spec 4528 342 4529
spec 4516 8 4530
= 238 4287
imp 4532 83
all 4533
imp 4534 83
= 4091 237
imp 4536 83
all 4537
imp 4538 83
= 4107 4100
imp 4540 83
all 4541
imp 4542 83
imp 4115 4111
imp 4543 4544
spec 4321 4134 4323
spec 4545 4322 4546
= 4133 4134
imp 4147 4111
spec 104 4133 367
spec 4549 4134 4550
= 1 237
subst 4552 4134 4145 4283 4280
subst 4147 4145 4134 4553 4233
mp 4548 4551 4554
mp 4539 4547 4555
+ 240 1
= 4557 4287
imp 4558 83
all 4559
imp 4560 83
+ 236 399
= 4101 4562
imp 4563 83
all 4564
imp 4565 83
+ 4562 1
= 4567 5
imp 4568 83
all 4569
imp 4570 83
imp 4571 4115
imp 4566 4572
spec 4132 4118 4135
spec 4573 4322 4574
mp 244 4575 367
= 4118 4322
imp 4384 4571
spec 104 4118 367
spec 4578 4322 4579
= 1 4287
subst 4581 4322 4382 4503 4500
subst 4384 4382 4322 4582 4437
mp 4577 4580 4583
mp 4561 4576 4584
mp 4535 4556 4585
mp 4296 4531 4586
intro 4587
mp 246 4509 4588
intro 4589
gen 4590
gen 4591
gen 4592
gen 4593
gen 4594
gen 4595
mp 255 4089 4596
intro 4597
imp 91 225
spec 169 0 367
spec 4599 1 4600
mp 91 4601 3532
gen 4602
mp 226 4598 4603
intro 4604
imp 111 83
= 1 17
= 211 210
= 25 106
imp 4609 83
all 4610
imp 4611 83
= 107 121
imp 4613 83
all 4614
imp 4615 83
* 106 187
= 210 4617
= 17 106
imp 4618 4619
imp 4616 4620
= 122 17
imp 4622 83
all 4623
imp 4624 83
= 4617 211
= 106 5
imp 4626 4627
imp 4625 4628
all 4629
spec 216 5 367
spec 4630 17 4631
spec 4621 1 4632
= 122 5
imp 4634 83
all 4635
imp 4636 83
imp 4637 83
= 8 121
imp 4639 83
all 4640
imp 4641 83
imp 4638 4642
spec 200 17 367
spec 4643 5 4644
mp 4606 4645 367
mp 4612 4633 4646
* 106 6
= 1 4648
refl 210
law 4650
subst 4649 210 211 367 4651
mp 4608 4647 4652
refl 5
law 4654
subst 4607 5 17 4653 4655
mp 37 367 4656
intro 4657
= 4617 210
= 106 17
imp 4659 4660
imp 126 4661
= 1139 17
imp 4663 83
all 4664
imp 4665 83
* 121 187
= 4667 211
= 121 5
imp 4668 4669
imp 4666 4670
all 4671
spec 216 17 367
spec 4672 5 4673
spec 4662 1 4674
mp 111 4675 367
mp 212 4676 367
mp 37 367 4677
intro 4678
mp 4606 4658 4679
intro 4680
dne 4681
intro 4682
gen 4683
gen 4684
gen 4685
mp 220 4605 4686
intro 4687
* 1 6
= 4689 0
= 121 1
= 121 122
= 1 3898
refl 2168
law 4694
subst 4693 2168 106 3902 4695
subst 4692 0 1 2182 4696
subst 4691 107 17 367 4697
intro 4698
+ 64 1
= 4700 0
* 5 17
+ 4702 1
= 4703 0
imp 4704 185
spec 208 64 367
spec 4705 1 4706
+ 4702 5
= 4708 1
* 5 162
= 1 4710
mulS 1 5
law 4712
refl 4689
law 4714
subst 4711 4689 4700 4713 4715
subst 4709 4689 0 367 4716
mp 4701 4707 4717
mp 185 4699 4718
intro 4719
+ 4648 4689
+ 4648 0
= 4721 4722
+ 1 4710
= 4724 328
= 4710 0
imp 4725 4726
* 17 3546
+ 1 4728
= 4729 13
= 4728 5
imp 4730 4731
all 4732
spec 46 4689 367
spec 4733 0 4734
spec 4727 4648 4735
* 121 162
+ 4737 4710
= 4738 1
* 107 6
* 395 162
= 4741 1
* 17 6
* 106 162
= 4744 1
+ 4737 0
= 1 4746
add0 4648
law 4748
refl 4722
law 4750
subst 4747 4722 4648 4749 4751
= 1 4737
refl 4648
law 4754
subst 4753 4648 4743 367 4755
subst 4745 4648 4722 4752 4756
* 1 162
= 4741 4758
refl 4740
law 4760
subst 4759 107 17 367 4761
subst 4742 4743 4722 4757 4762
+ 1771 106
+ 64 4764
+ 1 4765
= 1 4741
* 1359 3877
+ 51 17
* 4442 4769
= 4770 1
+ 1 64
+ 4772 4764
+ 5 4702
+ 4774 1
+ 5 4703
= 4775 4776
spec 22 64 4419
spec 4777 4764 4778
* 1 3877
* 106 3877
+ 4780 4781
* 5 4769
* 121 4769
+ 4783 4784
= 4785 1
+ 4772 4781
+ 4774 4784
= 4788 4775
= 4784 1
+ 106 1771
spec 3891 1771 3892
* 106 51
+ 4793 142
* 121 51
+ 4795 140
= 4796 1
+ 106 142
+ 121 140
= 4799 122
refl 4798
law 4801
subst 4800 142 1771 1936 4802
= 4796 1940
spec 53 106 367
refl 4794
law 4806
subst 4804 4793 106 4805 4807
subst 4797 4798 4791 4803 4808
* 121 221
+ 4795 331
= 4810 4811
* 230 8
+ 302 336
= 4813 4814
all 4815
spec 74 106 367
spec 4816 51 4817
spec 4812 5 4818
subst 4790 4794 4791 4809 4819
subst 4790 4791 4764 4792 4820
refl 4787
law 4822
subst 4789 4781 4764 4821 4823
+ 1 4784
= 4785 4825
= 4783 1
+ 52 64
* 5 51
+ 4829 4702
+ 1 4702
= 4830 4831
spec 53 1 367
refl 4828
law 4834
subst 4832 52 1 4833 4835
* 5 221
+ 4829 59
= 4837 4838
spec 73 51 1336
spec 4839 5 4840
subst 4827 4828 4772 4836 4841
refl 4782
law 4843
subst 4826 4780 4772 4842 4844
subst 4786 4787 4773 4824 4845
* 4442 1
+ 59 331
= 4847 4848
spec 79 106 1346
spec 4849 3877 4850
subst 4771 4782 4773 4846 4851
subst 4771 4773 4766 4779 4852
* 1359 6
* 4442 162
= 4855 4847
= 162 1
+ 5 51
spec 2556 51 2557
+ 17 51
= 1 4860
= 4860 1
s 327
s 658
= 4864 187
refl 4863
law 4866
subst 4865 327 5 2173 4867
addS 5 0
law 4869
subst 4862 4863 6 4868 4870
refl 4858
law 4872
subst 4861 4858 6 4871 4873
subst 4857 4858 3877 4859 4874
refl 4854
law 4876
subst 4856 6 3877 4875 4877
spec 3891 1 3892
subst 4759 107 1359 4879 4761
subst 4742 4854 4768 4878 4880
subst 4742 4768 4766 4853 4881
subst 4767 4740 4766 4882 4761
+ 4764 4772
+ 832 121
+ 4885 4774
= 4886 1
+ 64 106
+ 1 4888
+ 1771 4889
+ 4702 121
+ 5 4891
+ 832 4892
= 4893 1
+ 1771 4888
+ 1 4895
+ 832 4891
+ 5 4897
= 4898 8
+ 832 4703
+ 4702 1795
= 4900 4901
spec 2251 64 2252
spec 4902 106 4903
refl 4896
law 4905
subst 4899 4895 4765 4904 4906
+ 832 8
+ 5 1795
= 4908 4909
spec 2251 1 2252
spec 4910 4888 4911
subst 4894 4896 4766 4907 4912
+ 106 4772
+ 1771 4914
+ 121 4774
+ 832 4916
= 4917 1795
= 4916 1
+ 106 64
+ 1 4920
+ 121 4702
+ 5 4922
= 4923 8
spec 3891 64 3892
refl 4921
law 4926
subst 4924 4920 4888 4925 4927
spec 4168 64 4463
subst 4919 4921 4889 4928 4929
refl 4915
law 4931
subst 4918 4914 4889 4930 4932
+ 4885 1
+ 832 122
= 4934 4935
spec 2391 106 2392
spec 4936 4772 4937
subst 4887 4915 4890 4933 4938
subst 4887 4890 4766 4913 4939
+ 4764 4689
+ 4885 4710
= 4942 4934
= 4710 1
= 4710 59
subst 4945 6 3877 4875 4715
subst 4944 4780 4772 4842 4946
refl 4941
law 4948
subst 4943 4689 4772 4947 4949
= 4738 4724
= 4737 1
= 4737 331
subst 4953 6 3877 4875 4755
subst 4952 4781 4764 4821 4954
refl 4721
law 4956
subst 4951 4648 4764 4955 4957
subst 4739 4941 4884 4950 4958
subst 4739 4884 4766 4940 4959
subst 4739 4766 4740 4883 4960
subst 4739 4740 4722 4763 4961
mp 4723 4736 4962
mp 4690 4720 4963
mp 4660 367 4964
intro 4965
gen 4966
mp 110 367 4967
intro 4968
dne 4969
intro 4970
intro 4971
gen 4972
gen 4973
gen 4974
mp 217 4688 4975
intro 4976
+ 5 187
= 4978 0
= 187 0
imp 4979 4980
imp 207 4981
all 4982
= 328 0
= 0 0
imp 4984 4985
ind 207
intro 3535
mp 4986 4987 4988
= 9 0
nz 8
law 4991
s 18
= 4993 1
+ 17 6
= 1 4995
addS 5 1
law 4997
refl 4978
law 4999
subst 4996 4978 9 4998 5000
subst 4994 4978 0 367 5001
mp 4990 4992 5002
intro 5003
dne 5004
intro 5005
intro 5006
gen 5007
mp 4983 4989 5008
gen 5009
mp 209 4977 5010
intro 5011
= 3547 17
imp 5013 83
all 5014
imp 5015 83
spec 259 1 367
+ 256 5
= 5018 1
= 1 106
= 1 127
refl 129
law 5022
subst 5021 129 17 367 5023
refl 17
law 5025
subst 5020 17 129 5024 5026
= 5018 122
subst 4607 5 187 367 4655
+ 51 1359
+ 106 187
+ 121 6
= 1 5032
= 5032 1
+ 106 221
+ 121 3877
= 5036 1
+ 51 107
+ 51 395
= 5039 221
refl 5038
law 5041
subst 5040 107 1359 4879 5042
+ 121 221
+ 51 122
= 5044 5045
spec 4456 51 4457
spec 5046 1 5047
subst 5037 5038 5030 5043 5048
= 5032 122
= 6 1
spec 15 1 367
spec 14 51 5052
= 1 4858
= 4858 1
s 328
= 4863 187
add0 1
law 5058
refl 5056
law 5060
subst 5057 328 1 5059 5061
addS 1 0
law 5063
subst 5055 5056 187 5062 5064
refl 3714
law 5066
subst 5054 3714 187 5065 5067
subst 5051 3714 221 5053 5068
refl 5031
law 5070
subst 5050 187 221 5069 5071
subst 5034 5035 5030 5049 5072
subst 5033 5031 5030 5073 5071
+ 3852 1
+ 3854 5
= 5076 1
+ 3854 1
= 5078 5045
+ 3877 1
+ 51 8
= 5080 5081
all 5082
spec 23 51 367
spec 5083 106 5084
spec 5079 1 5085
subst 5077 5038 5030 5043 5086
= 5018 13
refl 3547
law 5089
subst 5088 3546 3852 3912 5090
subst 5019 5075 5030 5087 5091
subst 5019 5030 5031 5074 5092
subst 5028 187 5 5029 5093
subst 5019 129 17 5027 5094
mp 5013 5017 5095
intro 5096
mp 261 367 5097
intro 5098
gen 5099
mp 190 766 5100
intro 5101
dne 5102
mp 5016 367 5103
intro 5104
= 106 107
= 1 2168
subst 5107 658 17 2865 2184
subst 5106 0 1 2182 5108
subst 2858 25 5 367 5109
mp 37 367 5110
intro 5111
dne 5112
mp 5016 367 5113
intro 5114
mp 186 5105 5115
intro 5116
dne 5117
mp 5016 367 5118
intro 5119
gen 5120
mp 101 367 5121
intro 5122
dne 5123
intro 5124
intro 5125
gen 5126
gen 5127
mp 205 5012 5128
intro 5129
imp 180 83
= 8 162
imp 5132 83
all 5133
imp 5134 83
imp 5131 5135
all 5136
imp 200 5137
all 5138
imp 91 83
imp 206 83
all 5141
imp 5142 83
imp 5140 5143
all 5144
ind 200
mp 91 367 3532
intro 5147
dne 5148
intro 5149
gen 5150
mp 5145 5146 5151
= 25 3546
imp 5153 83
all 5154
imp 5155 83
= 8 256
imp 5157 83
all 5158
imp 5159 83
= 8 106
imp 5161 83
all 5162
imp 5163 83
spec 169 1 367
spec 168 17 5165
imp 115 83
spec 4643 1 367
= 257 5
imp 5169 83
all 5170
imp 5171 83
= 257 6
imp 5173 83
all 5174
imp 5175 83
imp 4637 5176
spec 169 17 367
spec 5177 1 5178
mp 115 5179 367
subst 5172 187 5 5029 5180
mp 5016 367 5181
intro 5182
mp 5167 5168 5183
mp 5164 5166 5184
subst 5160 187 5 5029 5185
mp 5156 367 5186
intro 5187
gen 5188
mp 190 766 5189
intro 5190
dne 5191
mp 5135 367 5192
intro 5193
= 8 3546
imp 5195 83
all 5196
imp 5197 83
spec 91 6 367
subst 5198 0 1 2182 5199
mp 5135 367 5200
intro 5201
mp 186 5194 5202
intro 5203
dne 5204
intro 5205
gen 5206
intro 5207
gen 5208
mp 5139 5152 5209
mp 201 5130 5210
intro 5211
imp 4980 83
= 6 187
imp 5214 83
all 5215
imp 5216 83
imp 5213 5217
imp 192 5218
all 5219
imp 4985 83
= 0 187
imp 5222 83
all 5223
imp 5224 83
imp 5221 5225
ind 192
mp 4985 367 3535
intro 5228
dne 5229
intro 5230
mp 5226 5227 5231
= 187 187
spec 5215 1 367
refl 187
law 5235
mp 5233 5234 5236
intro 5237
intro 5238
intro 5239
gen 5240
mp 5220 5232 5241
mp 193 5212 5242
intro 5243
= 163 17
imp 5245 83
all 5246
imp 5247 83
spec 175 5 367
imp 102 3551
imp 5016 5250
= 257 17
imp 5252 83
all 5253
imp 5254 83
imp 102 5172
imp 5255 5256
all 5257
spec 119 6 367
spec 5258 1 5259
spec 5251 5 5260
mp 180 5261 367
spec 104 1 367
spec 103 5 5263
subst 4607 5 1 367 4655
mp 2179 5264 5265
mp 198 5262 5266
mp 5248 5249 5267
intro 5268
intro 5269
gen 5270
gen 5271
mp 184 5244 5272
intro 5273
nz 1
law 5275
= 4978 327
+ 1 6
= 5278 328
= 6 0
imp 5279 5280
+ 1 162
= 5282 13
= 162 5
imp 5283 5284
all 5285
spec 46 187 367
spec 5286 0 5287
spec 5281 5 5288
= 4995 1
+ 162 5
= 5291 1
subst 5292 5 327 2176 367
+ 51 13
= 1 5291
+ 4769 5
= 5296 1
+ 51 18
= 5298 221
refl 5081
law 5300
subst 5299 8 13 2558 5301
+ 4769 1
+ 51 25
= 5303 5304
spec 5083 5 5084
spec 5305 1 5306
subst 5297 5081 5294 5302 5307
= 5291 13
refl 7
law 5310
subst 5309 6 3877 4875 5311
subst 5292 5080 5294 5308 5312
subst 5295 7 5294 5313 5311
+ 5 221
+ 17 3877
= 5316 1
+ 17 221
= 5318 5304
spec 4240 51 4241
spec 5319 1 5320
subst 5317 5081 5294 5302 5321
= 4995 25
subst 5323 187 221 5069 5000
subst 5290 5315 5294 5322 5324
subst 5290 5294 7 5314 5325
subst 5290 7 327 5293 5326
mp 5277 5289 5327
mp 4980 5276 5328
mp 83 367 5329
intro 5330
gen 5331
mp 173 367 5332
intro 5333
dne 5334
intro 5335
gen 5336
mp 176 5274 5337
intro 5338
= 3547 162
imp 5340 83
all 5341
imp 5342 83
spec 5341 1 367
= 4030 187
subst 4607 5 25 1756 4655
= 4030 1
+ 51 42
s 25
= 1 4031
= 4031 1
+ 42 51
+ 1302 51
= 5353 1
+ 1 4769
= 5315 5081
spec 34 1 367
spec 33 51 5357
spec 5356 17 5358
+ 1 4860
+ 5 3889
= 5361 8
spec 1360 51 1361
refl 5360
law 5364
subst 5362 4860 4769 5363 5365
+ 1302 1
= 5367 4177
spec 22 17 4419
spec 5368 51 5369
subst 5354 5360 5355 5366 5370
subst 5354 5355 5348 5359 5371
s 42
= 1 5353
+ 42 0
s 5375
+ 1302 0
s 5377
= 5378 187
add0 42
law 5380
refl 5376
law 5382
subst 5379 5375 42 5381 5383
addS 42 0
law 5385
subst 5354 5376 5373 5384 5386
refl 5352
law 5388
subst 5374 5352 5373 5387 5389
= 4031 187
refl 5349
law 5392
subst 5391 25 42 1362 5393
subst 5351 5373 5352 5390 5394
subst 5351 5352 5348 5372 5395
subst 5350 5349 5348 5396 5393
+ 3852 5
= 5398 1
+ 51 129
= 5400 221
refl 5304
law 5402
subst 5401 25 42 1362 5403
= 5075 5038
spec 5083 17 5084
spec 5405 1 5406
subst 5399 5304 5348 5404 5407
= 4030 13
= 3546 1
= 1 3889
= 3889 1
= 3897 187
refl 4864
law 5414
subst 5413 658 17 2865 5415
addS 17 0
law 5417
subst 5412 4864 162 5416 5418
refl 4860
law 5420
subst 5411 4860 162 5419 5421
subst 5410 4860 4769 5363 5422
refl 163
law 5424
subst 5409 162 4769 5423 5425
subst 5347 5303 5348 5408 5426
subst 5347 5348 5349 5397 5427
subst 5345 25 5 5346 5428
mp 164 5344 5429
intro 5430
mp 5343 367 5431
intro 5432
gen 5433
mp 101 367 5434
intro 5435
dne 5436
intro 5437
gen 5438
gen 5439
mp 170 5339 5440
intro 5441
spec 124 1 367
+ 107 5
= 5444 18
= 4212 107
= 395 106
imp 5446 5447
+ 341 1
= 5449 8
= 341 5
imp 5450 5451
all 5452
spec 40 107 367
spec 5453 17 5454
spec 5448 5 5455
+ 395 17
= 5457 1
+ 1 1302
+ 127 5
= 1 5460
= 5460 1
+ 4386 5
= 5463 1
+ 5 1359
spec 32 106 4242
+ 17 395
= 5467 25
refl 4177
law 5469
subst 5468 107 1359 4879 5470
+ 4386 1
= 5472 4453
spec 4265 106 4266
spec 5473 1 5474
subst 5464 4177 5465 5471 5475
subst 5464 5465 5459 5466 5476
= 5460 13
refl 153
law 5479
subst 5478 129 1302 4426 5480
subst 5462 5367 5459 5477 5481
subst 5461 153 5459 5482 5480
+ 1359 5
+ 4442 17
= 5485 1
+ 5 127
= 5487 8
refl 4277
law 5489
subst 5488 129 1302 4426 5490
+ 4442 1
= 5492 4167
spec 22 106 4419
spec 5493 5 5494
subst 5486 4277 5459 5491 5495
= 5457 42
refl 5444
law 5498
subst 5497 107 1359 4879 5499
subst 5458 5484 5459 5496 5500
subst 5458 5459 153 5483 5501
subst 5458 153 18 367 5502
mp 5445 5456 5503
mp 108 5443 5504
intro 5505
mp 126 367 5506
intro 5507
gen 5508
mp 156 367 5509
intro 5510
dne 5511
intro 5512
gen 5513
gen 5514
gen 5515
mp 161 5442 5516
intro 5517
= 3793 140
imp 5519 83
all 5520
imp 5521 83
= 3805 539
imp 5523 83
all 5524
imp 5525 83
+ 1771 331
+ 539 5527
= 5528 140
spec 5524 5527 367
+ 832 64
+ 3657 5531
= 5532 1390
= 1 230
= 1 236
refl 239
law 5536
subst 5535 239 121 367 5537
refl 121
law 5539
subst 5534 121 239 5538 5540
* 236 5
+ 832 5542
+ 3657 5543
* 236 1
= 5544 5545
= 1 395
refl 107
law 5548
subst 5547 107 17 367 5549
subst 5020 17 107 5550 5026
= 5544 1
+ 1771 846
+ 830 5553
+ 64 5554
* 239 107
* 236 395
= 1 5557
= 5557 1
* 4151 1359
* 4154 4442
= 5561 1
+ 64 1771
+ 830 846
+ 5563 5564
+ 4702 832
+ 853 915
+ 5566 5567
= 5568 1
+ 1771 5564
+ 64 5570
+ 832 5567
+ 4702 5572
= 5573 4703
spec 2247 846 2253
refl 5571
law 5576
subst 5574 5570 5554 5575 5577
+ 5566 1
= 5579 4901
+ 831 5
+ 5581 1
+ 831 8
= 5582 5583
all 5584
spec 23 64 367
spec 5585 1771 5586
spec 5580 5564 5587
subst 5569 5571 5555 5578 5588
* 5 1359
* 230 1359
+ 5590 5591
* 17 4442
* 227 4442
+ 5593 5594
= 5595 1
+ 5563 5591
+ 5566 5594
= 5598 5579
= 5594 1
+ 336 539
+ 311 3657
= 5602 1
+ 830 539
+ 853 3657
= 5605 870
spec 1066 106 1067
refl 5604
law 5608
subst 5606 539 846 5607 5609
+ 1 3657
= 5602 5611
refl 5601
law 5613
subst 5612 336 830 1068 5614
subst 5603 5604 5564 5610 5615
* 227 8
+ 311 664
= 5617 5618
* 386 8
+ 537 674
= 5620 5621
all 5622
spec 74 230 367
spec 5623 1 5624
spec 5619 106 5625
subst 5600 5601 5564 5616 5626
refl 5597
law 5628
subst 5599 5591 5564 5627 5629
+ 1 5594
= 5595 5631
= 5593 1
+ 59 1771
+ 69 832
= 5635 3710
= 70 3886
spec 66 5 367
spec 5637 1 5638
refl 5634
law 5640
subst 5636 59 64 5639 5641
spec 1853 1 1854
spec 72 106 5643
subst 5633 5634 5563 5642 5644
refl 5592
law 5646
subst 5632 5590 5563 5645 5647
subst 5596 5597 5565 5630 5648
* 4154 1
+ 70 664
= 5650 5651
* 129 1
+ 333 59
= 5653 5654
all 5655
spec 80 5 367
spec 5656 230 5657
spec 5652 1359 5658
subst 5562 5592 5565 5649 5659
subst 5562 5565 5555 5589 5660
* 4151 107
* 4154 395
= 5663 5650
refl 5662
law 5665
subst 5664 107 1359 4879 5666
* 1 395
= 5557 5668
refl 5556
law 5670
subst 5669 239 4151 4191 5671
subst 5559 5662 5560 5667 5672
subst 5559 5560 5555 5661 5673
subst 5558 5556 5555 5674 5671
+ 830 1771
+ 64 5676
+ 846 5677
+ 853 832
+ 4702 5679
+ 915 5680
= 5681 1
+ 846 5676
+ 64 5683
+ 915 5679
+ 4702 5685
= 5686 4703
= 5685 1
+ 846 1771
+ 830 5689
+ 915 832
+ 853 5691
= 5692 870
+ 1 915
= 917 5694
spec 15 846 367
spec 5695 1771 5696
refl 5690
law 5698
subst 5693 5689 5553 5697 5699
+ 915 870
+ 853 917
= 5701 5702
* 230 386
+ 5704 8
+ 5704 1
+ 5 5706
= 5705 5707
all 5708
spec 34 846 367
spec 5709 830 5710
spec 5703 1771 5711
subst 5688 5690 5554 5700 5712
refl 5684
law 5714
subst 5687 5683 5554 5713 5715
+ 915 4703
+ 4702 917
= 5717 5718
spec 5709 64 5710
spec 5719 5676 5720
subst 5682 5684 5555 5716 5721
+ 1771 1723
+ 846 5723
+ 915 5543
= 5725 917
= 5543 1
+ 64 830
+ 1771 5728
+ 4702 853
+ 832 5730
= 5731 1
+ 1771 830
+ 64 5733
+ 832 853
+ 4702 5735
= 5736 4703
spec 3711 830 3712
refl 5734
law 5739
subst 5737 5733 5676 5738 5740
spec 4902 830 4903
subst 5732 5734 5677 5741 5742
= 5543 1795
= 5542 1
* 4151 1
* 4154 5
= 5747 1
+ 59 336
+ 69 311
= 5750 1
+ 64 336
+ 4702 311
= 5753 4703
refl 5752
law 5755
subst 5754 336 830 1068 5756
= 5750 1072
refl 5749
law 5759
subst 5758 59 64 5639 5760
subst 5751 5752 5728 5757 5761
spec 5652 1 5658
subst 5748 5749 5728 5762 5763
= 5542 64
refl 1723
law 5766
subst 5765 239 4151 4191 5767
subst 5745 5746 5728 5764 5768
refl 5723
law 5770
subst 5744 1723 5728 5769 5771
subst 5727 5729 5677 5743 5772
refl 5724
law 5774
subst 5726 5723 5677 5773 5775
+ 1 5543
= 5544 5777
+ 539 5723
refl 5779
law 5780
subst 5778 539 846 5607 5781
subst 5552 5724 5678 5776 5782
subst 5552 5678 5555 5722 5783
subst 5552 5555 5556 5675 5784
subst 5546 107 17 5551 5785
subst 5533 239 121 5541 5786
mp 5529 5530 5787
intro 5788
mp 5526 367 5789
intro 5790
gen 5791
mp 110 367 5792
intro 5793
dne 5794
mp 5522 367 5795
intro 5796
gen 5797
mp 125 367 5798
intro 5799
dne 5800
intro 5801
intro 5802
gen 5803
gen 5804
gen 5805
gen 5806
mp 152 5518 5807
intro 5808
+ 399 1
= 5810 127
imp 5811 83
all 5812
imp 5813 83
+ 4016 1
= 5815 399
imp 5816 83
all 5817
imp 5818 83
+ 399 8
= 5820 127
spec 5817 8 367
+ 4016 18
= 5823 1359
+ 236 1
= 5823 5825
= 5823 1
+ 106 230
+ 5 5828
+ 1 5829
+ 239 107
+ 236 395
= 1 5832
= 5832 1
+ 4151 1359
+ 4154 4442
= 5836 1
+ 1 5828
+ 5 5838
spec 32 5828 4242
+ 230 1359
+ 5 5841
+ 227 4442
+ 17 5843
= 5844 25
= 5843 1
+ 1 399
+ 5 4016
= 5848 8
spec 1095 106 1096
refl 5847
law 5851
subst 5849 399 5828 5850 5852
spec 4197 106 4203
subst 5846 5847 5838 5853 5854
refl 5842
law 5856
subst 5845 5841 5838 5855 5857
spec 4263 1359 4267
subst 5837 5842 5839 5858 5859
subst 5837 5839 5830 5840 5860
+ 4151 107
+ 4154 395
= 5863 4261
refl 5862
law 5865
subst 5864 107 1359 4879 5866
= 5832 4472
refl 5831
law 5869
subst 5868 239 4151 4191 5870
subst 5834 5862 5835 5867 5871
subst 5834 5835 5830 5861 5872
subst 5833 5831 5830 5873 5870
+ 5828 13
+ 121 227
+ 5876 2522
= 5877 1
+ 106 4152
+ 121 4155
= 5880 1
+ 106 4151
+ 1 5882
+ 121 4154
+ 5 5884
= 5885 8
spec 4454 230 4458
refl 5883
law 5888
subst 5886 5882 5829 5887 5889
spec 4168 4151 4463
subst 5881 5883 5830 5890 5891
+ 106 4182
+ 121 4184
= 5894 122
refl 5893
law 5896
subst 5895 4182 4152 4205 5897
+ 5876 1
+ 121 1093
= 5899 5900
spec 1200 230 1201
spec 5901 13 5902
subst 5878 5893 5879 5898 5903
subst 5878 5879 5830 5892 5904
+ 5828 8
+ 5876 18
= 5907 5899
refl 5906
law 5909
subst 5908 8 13 2558 5910
= 5823 4226
refl 5820
law 5913
subst 5912 399 5828 5850 5914
subst 5827 5906 5875 5911 5915
subst 5827 5875 5830 5905 5916
subst 5827 5830 5831 5874 5917
subst 5826 107 17 5551 5918
subst 5824 239 121 5541 5919
mp 5821 5822 5920
intro 5921
mp 5819 367 5922
intro 5923
gen 5924
mp 110 367 5925
intro 5926
dne 5927
mp 5814 367 5928
intro 5929
gen 5930
mp 125 367 5931
intro 5932
dne 5933
intro 5934
intro 5935
gen 5936
gen 5937
gen 5938
gen 5939
mp 139 5809 5940
intro 5941
= 1139 106
imp 5943 83
all 5944
imp 5945 83
= 4166 17
spec 5944 8 367
+ 230 18
= 5949 1
= 5949 13
= 1 121
= 1 341
refl 395
law 5954
subst 5953 395 106 367 5955
refl 106
law 5957
subst 5952 106 395 5956 5958
+ 341 5
= 1 5960
= 5960 1
+ 4143 5
= 5963 1
+ 5 3890
spec 32 121 4242
+ 17 239
= 5967 25
refl 4167
law 5969
subst 5968 122 3890 4432 5970
+ 4143 1
= 5972 4406
spec 4265 121 4266
spec 5973 1 5974
subst 5964 4167 5965 5971 5975
subst 5964 5965 4443 5966 5976
= 5960 13
refl 4212
law 5979
subst 5978 395 4442 4475 5980
subst 5962 5492 4443 5977 5981
subst 5961 4212 4443 5982 5980
= 5949 1139
refl 4166
law 5985
subst 5984 8 13 2558 5986
subst 5950 4466 4443 4481 5987
subst 5950 4443 4212 5983 5988
subst 5951 395 106 5959 5989
subst 5950 107 17 5551 5990
mp 5947 5948 5991
intro 5992
mp 5946 367 5993
intro 5994
gen 5995
mp 110 367 5996
intro 5997
dne 5998
mp 4625 367 5999
intro 6000
gen 6001
mp 110 367 6002
intro 6003
dne 6004
intro 6005
intro 6006
gen 6007
gen 6008
gen 6009
mp 120 5942 6010
intro 6011
= 327 1
spec 100 0 367
subst 3558 5 1 367 2173
mp 6013 6014 6015
intro 6016
intro 6017
gen 6018
gen 6019
mp 105 6012 6020
intro 6021
= 3714 187
spec 94 51 367
= 1 6
subst 6025 187 221 5069 5236
subst 5055 221 187 6026 5053
mp 6023 6024 6027
intro 6028
gen 6029
mp 97 6022 6030
intro 6031
spec 89 1 367
spec 3 1 367
mp 3 6033 6034
intro 6035
gen 6036
mp 92 6032 6037
intro 6038
= 328 1
spec 84 0 367
mp 6040 6041 5059
intro 6042
gen 6043
mp 87 6039 6044
intro 6045
* 3153 5
= 6047 1
* 1 18
* 5 3153
= 6050 1
+ 3886 64
+ 1771 4702
= 6053 1
+ 70 64
+ 142 4702
+ 142 1
= 6056 6057
spec 66 1 367
spec 65 5 6059
refl 6055
law 6061
subst 6058 64 59 6060 6062
= 6053 4831
spec 65 17 6059
refl 6052
law 6066
subst 6064 3886 70 6065 6067
subst 6054 6055 77 6063 6068
* 5 107
+ 1771 59
= 6070 6071
spec 73 17 1336
spec 6072 5 6073
subst 6051 6052 77 6069 6074
* 3153 1
* 1 3153
= 6076 6077
spec 66 18 367
spec 6078 1 6079
subst 6048 6049 77 6075 6080
gen 6081
gen 6082
gen 6083
mp 81 6046 6084
intro 6085
* 17 4978
+ 69 210
= 6087 6088
imp 72 6089
all 6090
* 5 328
* 5 0
+ 59 6093
= 6092 6094
ind 72
* 17 327
= 6097 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 6101 6102
* 17 0
= 1 6104
mul0 5
law 6106
refl 6093
law 6108
subst 6105 6093 0 6107 6109
refl 6100
law 6111
subst 6103 0 6093 6110 6112
= 1 6101
add0 59
law 6115
subst 6114 6100 59 6116 6112
subst 6099 6100 6094 6113 6117
= 6097 70
refl 6092
law 6120
subst 6119 328 1 5059 6121
subst 6098 59 6094 6118 6122
mp 6095 6096 6123
* 106 4995
= 6125 1
* 17 9
* 106 4993
= 6128 1
+ 68 17
* 106 18
+ 6131 106
= 6132 1
+ 71 17
+ 304 142
+ 6135 106
= 6136 1
+ 70 17
+ 69 6138
+ 142 106
+ 304 6140
+ 304 1
= 6141 6142
mulS 17 1
law 6144
subst 4649 210 6138 6145 4651
refl 6139
law 6147
subst 6143 6138 210 6146 6148
+ 6135 1
+ 304 6057
= 6150 6151
+ 531 5
+ 6153 1
+ 531 8
= 6154 6155
all 6156
spec 23 69 367
spec 6157 70 6158
spec 6152 17 6159
subst 6137 6139 6088 6149 6160
= 6132 1359
refl 6130
law 6163
subst 6162 68 71 367 6164
subst 6133 6134 6088 6161 6165
mulS 17 8
law 6167
subst 6129 6130 6088 6166 6168
= 6125 333
refl 6087
law 6171
subst 6170 4978 9 4998 6172
subst 6126 6127 6088 6169 6173
intro 6174
gen 6175
mp 6091 6124 6176
gen 6177
gen 6178
mp 75 6086 6179
intro 6180
* 187 5
= 211 6182
imp 65 6183
all 6184
* 1 0
= 6186 48
ind 65
= 6093 1
* 0 5
= 1 6190
spec 49 1 367
refl 48
law 6193
subst 6191 48 0 6192 6194
mul0 1
law 6196
subst 6189 0 48 6195 6197
mp 6187 6188 6198
= 4743 1
+ 59 5
+ 69 17
= 6202 1
+ 64 5
* 6 17
= 1 6205
spec 62 1 367
spec 61 5 6207
refl 6182
law 6209
subst 6206 6182 6204 6208 6210
= 6202 42
refl 6201
law 6213
subst 6212 59 64 367 6214
subst 6203 6204 6182 6211 6215
mulS 5 1
law 6217
subst 6200 6201 6182 6216 6218
intro 6219
gen 6220
mp 6185 6199 6221
gen 6222
mp 67 6181 6223
intro 6224
* 6 187
+ 211 187
= 6226 6227
imp 61 6228
all 6229
* 187 0
+ 6186 0
= 6231 6232
ind 61
* 6 0
= 6235 1
+ 6093 0
= 1 6237
add0 6186
law 6239
refl 6232
law 6241
subst 6238 6232 6186 6240 6242
= 1 6093
refl 6186
law 6245
subst 6244 6186 0 6197 6246
subst 378 6186 6232 6243 6247
mul0 187
law 6249
subst 6236 0 6232 6248 6250
mp 6233 6234 6251
* 162 6
= 6253 1
+ 58 6
* 162 5
+ 6256 162
= 6257 1
+ 60 6
+ 69 5
+ 6260 162
= 6261 1
+ 60 5
s 6263
+ 6260 17
s 6265
= 6266 1
+ 6201 1
s 6268
+ 6202 5
s 6270
= 6271 1
+ 6201 187
+ 6202 6
= 6274 5278
= 1 4743
refl 211
law 6277
subst 6276 211 6201 6218 6278
refl 6273
law 6280
subst 6275 6201 211 6279 6281
= 1 6274
addS 6201 1
law 6284
subst 6283 6273 6269 6285 6281
subst 6272 6273 6227 6282 6286
= 6266 187
+ 6260 1
+ 6102 5
= 6289 6290
+ 304 5
+ 6292 1
+ 6142 5
= 6293 6294
all 6295
spec 29 59 367
spec 6296 1 6297
spec 6291 5 6298
refl 6264
law 6300
subst 6288 6263 6268 6299 6301
subst 6267 6269 6227 6287 6302
addS 60 5
law 6304
subst 6262 6264 6227 6303 6305
= 6257 5282
refl 6255
law 6308
subst 6307 58 60 367 6309
subst 6258 6259 6227 6306 6310
mulS 6 1
law 6312
subst 6254 6255 6227 6311 6313
intro 6314
gen 6315
mp 6230 6252 6316
gen 6317
mp 63 6225 6318
intro 6319
* 51 187
= 6321 187
imp 56 6322
all 6323
* 51 0
= 6325 0
ind 56
mul0 51
law 6328
mp 6326 6327 6329
* 51 6
= 6331 1
+ 55 51
+ 3857 51
= 6334 1
+ 55 0
s 6336
+ 3857 0
s 6338
= 6339 1
s 55
s 3857
= 6342 187
refl 6341
law 6344
subst 6343 55 1 367 6345
= 6339 187
add0 55
law 6348
refl 6337
law 6350
subst 6347 6336 55 6349 6351
subst 6340 6341 187 6346 6352
addS 55 0
law 6354
subst 6335 6337 187 6353 6355
mulS 51 1
law 6357
subst 6332 6333 187 6356 6358
intro 6359
gen 6360
mp 6324 6330 6361
mp 57 6320 6362
intro 6363
= 4829 1
+ 6186 1
+ 6093 5
= 6367 1
= 6367 13
refl 6366
law 6370
subst 6369 6186 0 6197 6371
subst 6368 2 1 6034 6372
mulS 1 0
law 6374
subst 6365 6366 1 6373 6375
gen 6376
mp 54 6364 6377
intro 6378
* 0 187
= 6380 0
imp 49 6381
all 6382
* 0 0
= 6384 0
ind 49
mul0 0
law 6387
mp 6385 6386 6388
* 0 6
= 6390 1
+ 48 0
+ 6190 0
= 6393 1
add0 48
law 6395
subst 6394 48 0 367 6396
mulS 0 1
law 6398
subst 6391 6392 0 6397 6399
intro 6400
gen 6401
mp 6383 6389 6402
mp 50 6379 6403
intro 6404
= 107 25
imp 6406 4660
= 122 8
imp 6408 4669
all 6409
spec 40 17 367
spec 6410 5 6411
spec 6407 1 6412
= 1302 1
spec 14 5 5052
subst 6414 13 8 6415 367
subst 2170 42 8 6416 1362
mp 36 6413 6417
intro 6418
gen 6419
gen 6420
gen 6421
mp 47 6405 6422
intro 6423
+ 17 187
= 6425 4978
imp 6426 37
imp 38 6427
all 6428
imp 329 98
ind 38
subst 3558 328 1 5059 367
subst 3552 327 1 6432 2176
intro 6433
mp 6430 6431 6434
= 5349 9
inj 25 8
law 6437
+ 106 6
= 6439 1
subst 6440 4978 9 4998 367
= 1 6439
addS 17 1
law 6443
refl 6425
law 6445
subst 6442 6425 5349 6444 6446
subst 5351 6425 9 6441 6447
mp 6436 6438 6448
mp 36 367 6449
intro 6450
intro 6451
gen 6452
mp 6429 6435 6453
gen 6454
gen 6455
mp 41 6424 6456
intro 6457
+ 106 18
= 6459 1
+ 3153 5
= 6461 1
+ 2522 1
+ 17 106
+ 6464 1
= 6465 4164
spec 4265 17 4266
spec 6466 1 6467
= 6461 13
spec 1360 5 1361
refl 19
law 6471
subst 6469 18 2522 6470 6472
subst 6462 6463 31 6468 6473
= 1 6461
= 4330 4163
spec 4214 5 4215
spec 6476 1 6477
subst 6475 19 20 6478 6472
subst 6460 19 31 6474 6479
gen 6480
gen 6481
gen 6482
mp 35 6458 6483
intro 6484
+ 17 13
+ 129 17
= 1 6487
spec 4214 1 4215
spec 4264 5 6489
refl 26
law 6491
subst 6488 26 6486 6490 6492
= 6459 107
refl 20
law 6495
subst 6494 8 13 2558 6496
subst 6460 6486 26 6493 6497
subst 6462 20 26 6498 6478
gen 6499
gen 6500
gen 6501
mp 30 6485 6502
intro 6503
+ 18 187
+ 17 4978
= 6505 6506
imp 21 6507
all 6508
+ 8 0
+ 5 328
= 6510 6511
ind 21
+ 18 0
= 6514 1
= 1 327
refl 328
law 6517
subst 6516 328 1 5059 6518
subst 2860 1 328 6519 2851
add0 8
law 6521
subst 6515 8 6511 6520 6522
mp 6512 6513 6523
+ 3153 6
= 6525 1
s 19
s 6461
= 6528 1
s 20
s 6459
= 6531 1
+ 17 9
+ 106 4993
= 6534 107
refl 6533
law 6536
subst 6535 9 4978 5001 6537
= 1 6534
addS 17 8
law 6540
subst 6539 6533 6530 6541 6537
subst 6532 6533 6506 6538 6542
= 6528 187
refl 6527
law 6545
subst 6544 19 20 367 6546
subst 6529 6530 6506 6543 6547
addS 18 1
law 6549
subst 6526 6527 6506 6548 6550
intro 6551
gen 6552
mp 6509 6524 6553
gen 6554
gen 6555
mp 24 6504 6556
intro 6557
+ 187 5
= 4978 6559
imp 14 6560
all 6561
= 328 2
ind 14
+ 0 5
= 1 6565
refl 2
law 6567
subst 6566 2 1 6034 6568
subst 6013 1 2 6569 5059
mp 6563 6564 6570
s 13
+ 6 17
= 1 6573
spec 11 1 367
spec 10 5 6575
refl 6559
law 6577
subst 6574 6559 6572 6576 6578
= 4993 187
refl 9
law 6581
subst 6580 8 13 367 6582
subst 4994 6572 6559 6579 6583
subst 5290 9 6559 6584 4998
intro 6585
gen 6586
mp 6562 6571 6587
gen 6588
mp 16 6558 6589
intro 6590
+ 6 187
s 4978
= 6592 6593
imp 10 6594
all 6595
+ 187 0
= 6597 5056
ind 10
+ 6 0
= 6600 1
subst 5214 1 328 6519 5236
add0 187
law 6603
subst 6601 187 5056 6602 6604
mp 6598 6599 6605
+ 162 6
= 6607 1
s 7
s 5291
= 6610 1
s 9
s 4993
= 6613 187
refl 6612
law 6615
subst 6614 9 4978 5001 6616
= 6610 187
refl 6609
law 6619
subst 6618 7 9 367 6620
subst 6611 6612 6593 6617 6621
addS 6 1
law 6623
subst 6608 6609 6593 6622 6624
intro 6625
gen 6626
mp 6596 6606 6627
gen 6628
mp 12 6591 6629
intro 6630
+ 0 187
= 6632 187
imp 3 6633
all 6634
+ 0 0
= 6636 0
ind 3
add0 0
law 6639
mp 6637 6638 6640
+ 0 6
= 6642 1
s 2
s 6565
= 6645 187
refl 6644
law 6647
subst 6646 2 1 367 6648
addS 0 1
law 6650
subst 6643 6644 187 6649 6651
intro 6652
gen 6653
mp 6635 6641 6654
mp 4 6631 6655"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (((0 + n0) = (Nat.succ 0)) → False)) → False) → (((((0 = (Nat.succ 0)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False) → ((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False)) → ((((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False) → ((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n0 + n3)) + n6) = (n1 + n2)) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ (((n0 * n4) + (n1 * n5)) + ((n3 * n4) + (n2 * n5)))) + n6) = (((n1 * n4) + (n0 * n5)) + ((n2 * n4) + (n3 * n5)))) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n4 + 0) = (n5 + 0)) → False) → (((((n0 * n4) + (n1 * n5)) + ((n3 * n4) + (n2 * n5))) = (((n1 * n4) + (n0 * n5)) + ((n2 * n4) + (n3 * n5)))) → ((n0 + n3) = (n1 + n2)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, ((0 + n0) = (Nat.succ 0))) ∧ (((0 = (Nat.succ 0)) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2))) → (∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))))) ∧ ((∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4)))) → (∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ (n0 + n3)) + n6) = (n1 + n2))) → (∃ n6 : Nat, (((Nat.succ (((n0 * n4) + (n1 * n5)) + ((n3 * n4) + (n2 * n5)))) + n6) = (((n1 * n4) + (n0 * n5)) + ((n2 * n4) + (n3 * n5))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n4 + 0) = (n5 + 0)) → False) → (((((n0 * n4) + (n1 * n5)) + ((n3 * n4) + (n2 * n5))) = (((n1 * n4) + (n0 * n5)) + ((n2 * n4) + (n3 * n5)))) → ((n0 + n3) = (n1 + n2)))))))))))))) :=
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
