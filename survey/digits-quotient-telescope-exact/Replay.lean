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
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
v n10
* 83 84
s 85
= 3 86
imp 87 10
all 88
imp 89 10
v n11
* 2 86
+ 92 0
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
+ 83 2
v n5
s 102
* 103 84
s 104
= 101 105
imp 106 10
all 107
imp 108 10
* 2 105
+ 110 82
= 91 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 109 116
imp 117 10
* 83 40
s 119
= 101 120
imp 121 10
all 122
imp 123 10
v n9
* 2 120
+ 126 82
= 125 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 124 132
imp 133 10
* 103 40
s 135
= 25 136
imp 137 10
all 138
imp 139 10
* 2 136
+ 141 14
= 125 142
imp 143 10
all 144
imp 145 10
imp 146 10
imp 140 147
imp 148 10
* 83 26
s 150
= 101 151
imp 152 10
all 153
imp 154 10
* 2 151
+ 156 82
= 33 157
imp 158 10
all 159
imp 160 10
imp 161 10
imp 155 162
imp 163 10
* 103 26
s 165
= 32 166
imp 167 10
all 168
imp 169 10
* 2 166
+ 171 6
= 33 172
imp 173 10
all 174
imp 175 10
imp 176 10
imp 170 177
imp 178 10
+ 5 2
= 180 125
imp 181 10
all 182
imp 183 10
v n14
* 5 185
s 186
= 3 187
imp 188 10
all 189
imp 190 10
v n15
* 2 187
+ 193 0
= 192 194
imp 195 10
all 196
imp 197 10
imp 198 10
imp 191 199
imp 200 10
v n12
* 5 202
s 203
= 25 204
imp 205 10
all 206
imp 207 10
v n13
* 2 204
+ 210 14
= 209 211
imp 212 10
all 213
imp 214 10
imp 215 10
imp 208 216
imp 217 10
* 5 84
s 219
= 32 220
imp 221 10
all 222
imp 223 10
* 2 220
+ 225 6
= 91 226
imp 227 10
all 228
imp 229 10
imp 230 10
imp 224 231
imp 232 10
s 125
* 234 6
+ 235 2
= 4 236
s 26
s 238
v n16
* 239 240
s 241
= 25 242
imp 243 10
all 244
imp 245 10
v n17
* 2 242
+ 248 14
= 247 249
imp 250 10
all 251
imp 252 10
imp 253 10
imp 246 254
imp 255 10
+ 4 14
s 257
+ 258 2
* 239 185
s 260
= 259 261
imp 262 10
all 263
imp 264 10
* 2 261
+ 266 257
= 192 267
imp 268 10
all 269
imp 270 10
imp 271 10
imp 265 272
imp 273 10
+ 0 6
s 275
+ 276 2
* 239 202
s 278
= 277 279
imp 280 10
all 281
imp 282 10
* 2 279
+ 284 275
= 209 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 283 290
imp 291 10
imp 292 10
imp 274 293
imp 294 10
imp 295 10
imp 256 296
imp 297 10
imp 298 10
imp 237 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 10
all 305
imp 306 10
imp 233 307
imp 218 308
imp 201 309
imp 184 310
all 311
all 312
all 313
all 314
* 0 6
+ 316 2
= 317 14
imp 315 318
imp 179 319
imp 164 320
imp 149 321
imp 134 322
imp 118 323
imp 100 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334
all 335
imp 336 10
imp 81 337
imp 338 10"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
v n10
* 51 717
s 718
= 665 719
imp 720 89
all 721
imp 722 89
v n11
* 1 719
+ 725 112
= 724 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 723 731
imp 732 89
* 563 717
s 734
= 216 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 0
= 724 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
* 51 690
s 749
= 216 750
imp 751 89
all 752
imp 753 89
v n9
* 1 750
+ 756 0
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
* 563 690
s 765
= 169 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 17
= 755 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
* 51 512
s 780
= 216 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 0
= 519 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
* 563 512
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 519 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
= 562 755
imp 810 89
all 811
imp 812 89
v n14
* 561 814
s 815
= 665 816
imp 817 89
all 818
imp 819 89
v n15
* 1 816
+ 822 112
= 821 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 820 828
imp 829 89
v n12
* 561 831
s 832
= 169 833
imp 834 89
all 835
imp 836 89
v n13
* 1 833
+ 839 17
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
* 561 717
s 848
= 7 849
imp 850 89
all 851
imp 852 89
* 1 849
+ 854 5
= 724 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 853 860
imp 861 89
s 755
* 863 5
+ 864 1
= 127 865
s 512
s 867
v n16
* 868 869
s 870
= 169 871
imp 872 89
all 873
imp 874 89
v n17
* 1 871
+ 877 17
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
s 133
+ 886 1
* 868 814
s 888
= 887 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 133
= 821 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
s 135
+ 903 1
* 868 831
s 905
= 904 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 135
= 838 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 902 920
imp 921 89
imp 922 89
imp 885 923
imp 924 89
imp 925 89
imp 866 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 862 934
imp 847 935
imp 830 936
imp 813 937
all 938
all 939
all 940
all 941
+ 148 1
= 943 17
imp 942 944
imp 809 945
imp 794 946
imp 779 947
imp 764 948
imp 748 949
imp 733 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
hyp
mp 716 963 963
mp 962 964 963
intro 965
intro 966
= 8 512
imp 968 89
all 969
imp 970 89
* 519 5
+ 17 972
+ 973 1
= 974 512
imp 862 975
imp 847 976
imp 830 977
all 978
all 979
all 980
imp 971 981
all 982
+ 146 5
= 984 1
+ 0 148
+ 986 1
* 867 724
s 988
= 216 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 0
= 831 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
* 867 755
s 1003
= 665 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 717 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
* 867 519
s 1018
= 7 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 5
= 690 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
+ 0 146
+ 1033 1
= 1034 112
imp 1032 1035
imp 1017 1036
imp 1002 1037
s 519
* 1039 831
s 1040
= 216 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 0
= 838 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
* 1039 717
s 1055
= 169 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 17
= 724 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
* 1039 690
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 755 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
* 364 5
+ 0 1085
+ 1086 1
= 1087 127
imp 1084 1088
imp 1069 1089
imp 1054 1090
all 1091
s 690
* 1093 838
s 1094
= 665 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 112
= 814 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
* 1093 724
s 1109
= 169 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 17
= 831 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
* 1093 755
s 1124
= 7 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 5
= 717 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
* 512 5
+ 17 1139
+ 1140 1
= 1141 364
imp 1138 1142
imp 1123 1143
imp 1108 1144
all 1145
all 1146
+ 364 1
= 1148 364
imp 1149 89
all 1150
imp 1151 89
spec 982 127 963
spec 92 127 963
mp 1152 1153 1154
spec 1147 0 1155
spec 1092 5 1156
spec 1038 1 1157
mp 748 1158 963
mp 779 1159 963
mp 809 1160 963
* 5 112
+ 1 1162
+ 1033 5
= 1 1164
= 1164 1
+ 1162 1
* 17 127
+ 1168 1
+ 1 1168
= 1169 1170
spec 15 1162 963
spec 1171 1 1172
= 1164 13
= 1033 1
+ 0 1162
spec 3 1162 963
= 1033 2
* 127 1
* 1 127
= 1179 1180
spec 66 112 963
spec 1181 5 1182
refl 986
law 1184
subst 1178 148 1162 1183 1185
subst 1175 1176 1162 1177 1186
refl 987
law 1188
subst 1174 986 1162 1187 1189
subst 1166 1167 1163 1173 1190
subst 1165 987 1163 1191 1189
= 984 13
refl 943
law 1194
subst 1193 148 1162 1183 1195
subst 985 1167 1163 1173 1196
subst 985 1163 987 1192 1197
subst 985 987 17 1161 1198
intro 1199
= 7 512
imp 1201 89
all 1202
imp 1203 89
s 561
* 1205 814
s 1206
= 665 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 112
= 821 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
* 1205 831
s 1221
= 169 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 17
= 838 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
* 1205 717
s 1236
= 7 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 5
= 724 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 975
imp 1235 1251
imp 1220 1252
all 1253
all 1254
all 1255
imp 1204 1256
imp 982 1257
all 1258
= 2 364
imp 1260 89
all 1261
imp 1262 89
* 51 838
s 1264
= 665 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 112
= 814 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
* 51 724
s 1279
= 169 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 17
= 831 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
* 51 755
s 1294
= 7 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 5
= 717 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 1142
imp 1293 1309
imp 1278 1310
all 1311
all 1312
all 1313
imp 1263 1314
ind 982
* 519 17
+ 112 1317
+ 1318 5
= 1319 1
* 512 0
+ 364 1321
+ 1322 0
* 519 0
+ 512 1324
+ 1325 0
= 1326 1
+ 364 0
add0 364
law 1329
+ 1 0
= 1326 1331
= 1325 1
+ 512 1
= 1325 1334
mul0 512
law 1336
refl 1322
law 1338
subst 1335 1321 0 1337 1339
subst 1333 1328 364 1330 1340
refl 1323
law 1342
subst 1332 1322 364 1341 1343
subst 1327 1328 364 1330 1344
+ 1 1317
+ 1346 5
= 1347 1326
= 1 112
+ 867 1
= 1350 1265
imp 1351 89
all 1352
imp 1353 89
+ 1270 512
= 814 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
* 51 814
s 1363
= 562 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 127
= 821 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
= 7 1364
imp 1378 89
all 1379
imp 1380 89
+ 1369 5
= 821 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1381 1387
imp 1388 89
= 112 1
imp 1389 1390
imp 1377 1391
* 51 821
s 1393
= 169 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 17
= 869 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
= 7 1394
imp 1408 89
all 1409
imp 1410 89
+ 1399 5
= 869 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1419 104
imp 1407 1420
all 1421
* 283 869
s 1423
= 169 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 17
= 876 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
= 7 1424
imp 1438 89
all 1439
imp 1440 89
+ 1429 5
= 876 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 104
imp 1437 1450
all 1451
all 1452
v n18
= 1454 462
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 460 1459
imp 1460 89
= 1454 617
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 616 1466
imp 1467 89
imp 1468 104
imp 1461 1469
all 1470
all 1471
all 1472
spec 630 838 963
spec 1473 831 1474
spec 1453 0 1475
spec 1422 17 1476
spec 1392 364 1477
mp 1278 1478 963
mp 1362 1479 963
refl 17
law 1481
subst 1349 17 364 1480 1482
* 519 1
+ 512 1484
+ 1485 5
= 1486 1326
= 1 17
= 216 1280
imp 1489 89
all 1490
imp 1491 89
+ 1285 0
= 831 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
* 51 831
s 1501
= 665 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 112
= 838 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
= 7 1502
imp 1516 89
all 1517
imp 1518 89
+ 1507 5
= 838 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1519 1525
imp 1526 89
= 17 1
imp 1527 1528
imp 1515 1529
= 169 1265
imp 1531 89
all 1532
imp 1533 89
+ 1270 17
= 814 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1534 1540
imp 1541 89
= 7 1265
imp 1543 89
all 1544
imp 1545 89
+ 1270 5
= 814 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 1554 104
imp 1542 1555
all 1556
* 283 814
s 1558
= 169 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 17
= 821 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
= 7 1559
imp 1573 89
all 1574
imp 1575 89
+ 1564 5
= 821 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 104
imp 1572 1585
all 1586
all 1587
= 869 462
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 460 1593
imp 1594 89
= 869 617
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 616 1600
imp 1601 89
imp 1602 104
imp 1595 1603
all 1604
all 1605
all 1606
spec 630 724 963
spec 1607 717 1608
spec 1588 0 1609
spec 1557 5 1610
spec 1530 0 1611
mp 1293 1612 963
mp 1500 1613 963
refl 5
law 1615
subst 1488 5 0 1614 1616
+ 1325 1
= 1618 1326
= 1 5
= 216 1295
imp 1621 89
all 1622
imp 1623 89
+ 1300 0
= 717 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1624 1630
imp 1631 89
= 169 719
imp 1633 89
all 1634
imp 1635 89
+ 725 17
= 724 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1636 1642
imp 1643 89
= 7 719
imp 1645 89
all 1646
imp 1647 89
+ 725 5
= 724 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 104
imp 1644 1657
= 7 1280
imp 1659 89
all 1660
imp 1661 89
+ 1285 5
= 831 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 104
imp 1293 1671
all 1672
* 283 831
s 1674
= 169 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 17
= 838 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
= 7 1675
imp 1689 89
all 1690
imp 1691 89
+ 1680 5
= 838 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 104
imp 1688 1701
all 1702
all 1703
= 814 462
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 460 1709
imp 1710 89
= 814 617
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 616 1716
imp 1717 89
imp 1718 104
imp 1711 1719
all 1720
all 1721
all 1722
spec 630 755 963
spec 1723 690 1724
spec 1704 0 1725
spec 1673 1 1726
spec 1658 0 1727
mp 1308 1728 963
mp 1632 1729 963
refl 1
law 1731
subst 1620 1 0 1730 1732
subst 1619 0 1 1733 1343
subst 1487 0 5 1617 1734
subst 1348 364 17 1483 1735
subst 1320 1323 364 1345 1736
intro 1737
intro 1738
intro 1739
gen 1740
gen 1741
gen 1742
intro 1743
mp 1315 1316 1744
* 563 821
s 1746
= 7 1747
imp 1748 89
all 1749
imp 1750 89
* 1 1747
+ 1752 5
= 869 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1751 1758
imp 1759 89
imp 1760 89
all 1761
* 168 869
s 1763
= 7 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 5
= 876 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
= 1454 318
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 307 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
all 1790
spec 335 814 963
spec 1791 838 1792
spec 1780 112 1793
* 690 17
+ 112 1795
+ 1796 5
= 1797 519
* 867 814
s 1799
= 7 1800
imp 1801 89
all 1802
imp 1803 89
* 1 1800
+ 1805 5
= 821 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1804 1811
imp 1812 89
imp 1813 89
all 1814
* 168 821
s 1816
= 7 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 5
= 869 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
= 876 318
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 307 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
all 1843
spec 335 838 963
spec 1844 831 1845
spec 1833 127 1846
* 755 112
+ 127 1848
+ 1849 17
= 1850 690
* 1039 838
s 1852
= 7 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 5
= 814 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 89
all 1867
* 168 814
s 1869
= 7 1870
imp 1871 89
all 1872
imp 1873 89
* 1 1870
+ 1875 5
= 821 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1874 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
= 869 318
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 307 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
all 1896
spec 335 831 963
spec 1897 724 1898
spec 1886 364 1899
* 717 127
+ 364 1901
+ 1902 112
= 1903 755
s 831
* 1905 5
+ 1906 1
= 127 1907
s 863
v n19
* 1909 1910
s 1911
= 169 1912
imp 1913 89
all 1914
imp 1915 89
v n20
* 1 1912
+ 1918 17
= 1917 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1916 1924
imp 1925 89
* 1909 876
s 1927
= 887 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 133
= 1454 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
* 1909 821
s 1942
= 904 1943
imp 1944 89
all 1945
imp 1946 89
* 1 1943
+ 1948 135
= 869 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1947 1954
imp 1955 89
imp 1956 89
imp 1941 1957
imp 1958 89
imp 1959 89
imp 1926 1960
imp 1961 89
imp 1962 89
imp 1908 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
* 1039 821
s 1971
= 169 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 17
= 869 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
* 1039 876
s 1986
= 665 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 112
= 1454 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
+ 1039 1
= 2001 831
imp 2002 89
all 2003
imp 2004 89
+ 1093 1
= 2006 838
imp 2007 89
all 2008
imp 2009 89
* 1093 1454
s 2011
= 562 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 127
= 1910 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
* 1093 869
s 2026
= 665 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 112
= 876 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
* 1093 814
s 2041
= 7 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 5
= 821 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
s 838
* 2056 5
+ 2057 1
= 364 2058
s 717
s 2060
* 2061 1917
s 2062
= 169 2063
imp 2064 89
all 2065
imp 2066 89
v n21
* 1 2063
+ 2069 17
= 2068 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2067 2075
imp 2076 89
+ 364 17
s 2078
+ 2079 1
* 2061 1454
s 2081
= 2080 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 2078
= 1910 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
* 2061 869
s 2096
= 904 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 135
= 876 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
imp 2110 89
imp 2095 2111
imp 2112 89
imp 2113 89
imp 2077 2114
imp 2115 89
imp 2116 89
imp 2059 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2055 2125
imp 2040 2126
imp 2025 2127
imp 2010 2128
+ 863 1
= 2130 814
imp 2131 89
all 2132
imp 2133 89
+ 563 1
* 863 1910
s 2136
= 2135 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 364
= 1917 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
* 863 876
s 2151
= 169 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 17
= 1454 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
* 863 821
s 2166
= 7 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 5
= 869 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
s 814
* 2181 5
+ 2182 1
= 512 2183
s 724
s 2185
* 2186 2068
s 2187
= 169 2188
imp 2189 89
all 2190
imp 2191 89
v n22
* 1 2188
+ 2194 17
= 2193 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2192 2200
imp 2201 89
* 2186 1910
s 2203
= 887 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 133
= 1917 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
* 2186 876
s 2218
= 904 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 135
= 1454 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2217 2233
imp 2234 89
imp 2235 89
imp 2202 2236
imp 2237 89
imp 2238 89
imp 2184 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2180 2247
imp 2165 2248
imp 2150 2249
imp 2134 2250
all 2251
+ 2060 1
= 2253 821
imp 2254 89
all 2255
imp 2256 89
* 2060 1917
s 2258
= 665 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 112
= 2068 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
* 2060 1454
s 2273
= 169 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 17
= 1910 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
* 2060 869
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 876 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
s 821
* 2303 5
+ 2304 1
= 127 2305
s 1905
* 2307 2193
s 2308
= 169 2309
imp 2310 89
all 2311
imp 2312 89
v n23
* 1 2309
+ 2315 17
= 2314 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2313 2321
imp 2322 89
* 2307 1917
s 2324
= 887 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 133
= 2068 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
* 2307 1454
s 2339
= 904 2340
imp 2341 89
all 2342
imp 2343 89
* 1 2340
+ 2345 135
= 1910 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2344 2351
imp 2352 89
imp 2353 89
imp 2338 2354
imp 2355 89
imp 2356 89
imp 2323 2357
imp 2358 89
imp 2359 89
imp 2306 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2302 2368
imp 2287 2369
imp 2272 2370
imp 2257 2371
all 2372
all 2373
= 562 869
imp 2375 89
all 2376
imp 2377 89
* 561 2068
s 2379
= 665 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 112
= 2193 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
* 561 1910
s 2394
= 169 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 17
= 1917 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
* 561 876
s 2409
= 7 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 5
= 1454 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
s 869
* 2424 5
+ 2425 1
= 127 2426
* 868 2314
s 2428
= 169 2429
imp 2430 89
all 2431
imp 2432 89
v n24
* 1 2429
+ 2435 17
= 2434 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2433 2441
imp 2442 89
* 868 2068
s 2444
= 887 2445
imp 2446 89
all 2447
imp 2448 89
* 1 2445
+ 2450 133
= 2193 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2449 2456
imp 2457 89
* 868 1910
s 2459
= 904 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 135
= 1917 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2458 2474
imp 2475 89
imp 2476 89
imp 2443 2477
imp 2478 89
imp 2479 89
imp 2427 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2423 2488
imp 2408 2489
imp 2393 2490
imp 2378 2491
all 2492
all 2493
all 2494
spec 2495 512 963
spec 2374 17 2496
spec 2252 5 2497
spec 2129 1 2498
mp 2005 2499 963
mp 2000 2500 963
mp 1985 2501 963
mp 1866 2502 963
* 724 364
+ 512 2504
+ 2505 127
= 2506 717
* 831 512
+ 519 2508
+ 2509 364
= 2510 724
* 838 519
+ 690 2512
+ 2513 512
= 2514 1
* 831 135
+ 5 2516
+ 2517 25
* 838 133
+ 17 2519
+ 2520 135
= 2521 1
* 831 112
+ 1907 2523
+ 2524 17
* 2056 17
+ 2526 5
* 838 127
+ 2527 2528
+ 2529 112
= 2530 1
+ 127 2523
+ 2532 17
= 665 2167
imp 2534 89
all 2535
imp 2536 89
+ 2172 112
= 869 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2537 2543
imp 2544 89
= 562 2152
imp 2546 89
all 2547
imp 2548 89
+ 2157 127
= 1454 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
= 1350 2259
imp 2558 89
all 2559
imp 2560 89
+ 2264 512
= 2068 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
= 2135 2274
imp 2570 89
all 2571
imp 2572 89
+ 2279 364
= 1910 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
+ 364 2528
+ 2582 1
= 2583 831
imp 2302 2584
imp 2581 2585
imp 2569 2586
* 2185 2068
s 2588
= 2001 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 519
= 2193 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
* 2185 1910
s 2603
= 169 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 17
= 1917 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
* 2185 876
s 2618
= 7 2619
imp 2620 89
all 2621
imp 2622 89
* 1 2619
+ 2624 5
= 1454 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2623 2630
imp 2631 89
* 814 5
+ 512 2633
+ 2634 1
= 2635 838
imp 2632 2636
imp 2617 2637
imp 2602 2638
all 2639
* 1905 2193
s 2641
= 665 2642
imp 2643 89
all 2644
imp 2645 89
* 1 2642
+ 2647 112
= 2314 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2646 2653
imp 2654 89
* 1905 1917
s 2656
= 169 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 17
= 2068 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
* 1905 1454
s 2671
= 7 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 5
= 1910 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
* 821 5
+ 17 2686
+ 2687 1
= 2688 814
imp 2685 2689
imp 2670 2690
imp 2655 2691
all 2692
all 2693
+ 755 1
= 2695 814
imp 2696 89
all 2697
imp 2698 89
= 2695 863
imp 2700 89
all 2701
imp 2702 89
+ 717 1
= 2704 2060
imp 2705 89
all 2706
imp 2707 89
= 2253 5
imp 2709 89
all 2710
imp 2711 89
= 2704 5
imp 2713 89
all 2714
imp 2715 89
imp 2712 2716
imp 2708 2717
+ 724 1
= 2719 17
imp 2720 89
all 2721
imp 2722 89
= 2719 5
imp 2724 89
all 2725
imp 2726 89
imp 108 2727
imp 2723 2728
all 2729
spec 125 690 963
spec 2730 1093 2731
spec 2718 838 2732
spec 102 690 963
mp 2703 2733 2734
mp 2134 2735 963
mp 2699 963 2736
spec 2694 127 2737
spec 2640 112 2738
spec 2587 17 2739
mp 2150 2740 963
mp 2557 2741 963
mp 2545 2742 963
+ 1 2528
+ 2744 112
+ 2582 112
= 2745 2746
= 1 2527
= 1 364
refl 127
law 2750
subst 2749 127 1907 963 2751
refl 1907
law 2753
subst 2748 1907 127 2752 2754
refl 2533
law 2756
subst 2747 127 1907 2755 2757
subst 2531 2533 724 2743 2758
* 5 831
* 112 831
+ 17 2761
+ 2760 2762
+ 5 2763
+ 1 2764
= 1 2530
+ 2760 2761
+ 5 2767
+ 1 2768
+ 2769 17
* 17 838
* 127 838
+ 2771 2772
+ 17 2773
+ 5 2774
+ 2775 112
= 2776 1
+ 2768 17
+ 1 2778
+ 2774 112
+ 5 2780
= 2781 8
= 2780 1
+ 2767 17
+ 5 2784
+ 2773 112
+ 17 2786
= 2787 25
= 2786 1
+ 2761 17
+ 2760 2790
+ 2772 112
+ 2771 2792
+ 2771 1
= 2793 2794
+ 2772 1
+ 1 2772
= 2796 2797
spec 15 2761 963
spec 2798 17 2799
refl 2791
law 2801
subst 2795 2790 2762 2800 2802
+ 2773 1
+ 2771 2796
= 2804 2805
* 112 814
+ 2807 5
+ 2808 1
+ 2807 8
= 2809 2810
all 2811
spec 23 2760 963
spec 2812 2761 2813
spec 2806 17 2814
subst 2789 2791 2763 2803 2815
refl 2785
law 2817
subst 2788 2784 2763 2816 2818
+ 2774 1
+ 17 2804
= 2820 2821
+ 112 8
= 159 2823
all 2824
spec 23 5 963
spec 2825 2767 2826
spec 2822 17 2827
subst 2783 2785 2764 2819 2828
refl 2779
law 2830
subst 2782 2778 2764 2829 2831
+ 2775 1
+ 5 2820
= 2833 2834
spec 23 1 963
spec 22 2768 2836
spec 2835 17 2837
subst 2777 2779 2765 2832 2838
+ 1 112
= 2530 2840
= 2529 1
+ 5 2760
+ 1 2843
+ 2844 2761
+ 17 2771
+ 5 2846
+ 2847 2772
= 2848 1
+ 2843 2761
+ 1 2850
+ 2846 2772
+ 5 2852
= 2853 8
+ 2846 1
+ 17 2794
= 2855 2856
spec 2825 2760 2826
spec 2857 2761 2858
refl 2851
law 2860
subst 2854 2850 2768 2859 2861
+ 2847 1
+ 5 2855
= 2863 2864
spec 22 2843 2836
spec 2865 2761 2866
subst 2849 2851 2769 2862 2867
+ 2844 2523
+ 2847 2528
= 2870 2863
* 838 1
* 1 838
= 2872 2873
spec 66 831 963
spec 2874 112 2875
refl 2869
law 2877
subst 2871 2523 2761 2876 2878
= 2529 2744
= 2527 1
+ 2843 1
+ 2846 5
= 2883 1
+ 1 2760
+ 5 2885
+ 5 113
= 2823 2887
all 2888
spec 34 5 963
spec 2889 1 2890
spec 32 2760 2891
+ 2760 1
+ 5 2893
+ 2771 5
+ 17 2895
= 2896 25
+ 1 2771
= 2794 2898
spec 15 2760 963
spec 2899 1 2900
refl 2894
law 2902
subst 2897 2893 2885 2901 2903
spec 2857 1 2858
subst 2884 2894 2886 2904 2905
subst 2884 2886 2844 2892 2906
= 2527 13
= 2526 1
+ 51 831
* 2910 5
+ 51 838
* 2912 17
= 2913 1
* 51 5
* 831 5
+ 2915 2916
* 51 17
* 838 17
+ 2918 2919
= 2920 1
+ 5 2916
+ 17 2919
= 2923 25
spec 2874 5 2875
refl 2922
law 2926
subst 2924 2916 2760 2925 2927
+ 1 2919
= 2920 2929
spec 56 5 963
refl 2917
law 2932
subst 2930 2915 5 2931 2933
subst 2921 2922 2843 2928 2934
* 2912 1
+ 55 2872
= 2936 2937
+ 51 5
* 2939 1
+ 55 59
= 2940 2941
all 2942
spec 80 51 963
spec 2943 831 2944
spec 2938 5 2945
subst 2914 2917 2843 2935 2946
* 1 17
= 2526 2948
= 2056 1
+ 831 51
+ 838 1
+ 1 838
= 2952 2953
spec 15 831 963
spec 2954 51 2955
+ 838 51
= 1 2957
= 2957 1
+ 831 0
s 2960
+ 838 0
s 2962
= 2963 193
add0 831
law 2965
refl 2961
law 2967
subst 2964 2960 831 2966 2968
addS 831 0
law 2970
subst 2959 2961 1905 2969 2971
refl 2951
law 2973
subst 2958 2951 1905 2972 2974
subst 2950 2951 2910 2956 2975
refl 1906
law 2977
subst 2949 1905 2910 2976 2978
subst 2909 2911 2843 2947 2979
subst 2908 1906 2843 2980 2754
subst 2881 2882 2844 2907 2981
refl 2524
law 2983
subst 2880 1907 2844 2982 2984
subst 2842 2869 2845 2879 2985
subst 2842 2845 2769 2868 2986
refl 2525
law 2988
subst 2841 2524 2769 2987 2989
subst 2531 2770 2765 2839 2990
subst 2766 2525 2765 2991 2989
+ 2768 42
+ 5 112
+ 2774 2994
= 2995 1
+ 1 2763
+ 5 2997
spec 32 2763 2891
+ 2767 42
+ 5 3000
+ 2773 2994
+ 17 3002
= 3003 25
= 3002 1
+ 1 2762
+ 2760 3006
+ 2771 8
+ 5 2794
= 3008 3009
+ 2807 1
+ 5 3011
= 2810 3012
all 3013
spec 34 2760 963
spec 3014 1 3015
spec 3010 2762 3016
+ 2761 42
+ 2760 3018
+ 2772 2994
+ 2771 3020
= 3021 2794
= 3020 1
+ 1 2790
+ 5 2792
= 3025 8
refl 3024
law 3027
subst 3026 2790 2762 2800 3028
+ 2772 8
+ 5 2796
= 3030 3031
* 364 814
+ 3033 8
+ 3033 1
+ 5 3035
= 3034 3036
all 3037
spec 34 2761 963
spec 3038 1 3039
spec 3032 17 3040
subst 3023 3024 3006 3029 3041
refl 3019
law 3043
subst 3022 3018 3006 3042 3044
spec 2806 42 2814
subst 3005 3019 3007 3045 3046
subst 3005 3007 2997 3017 3047
refl 3001
law 3049
subst 3004 3000 2997 3048 3050
spec 2822 42 2827
subst 2996 3001 2998 3051 3052
subst 2996 2998 2765 2999 3053
+ 2768 25
+ 2774 135
= 3056 2820
= 113 2840
spec 15 17 963
spec 3058 1 3059
refl 3055
law 3061
subst 3057 25 42 3060 3062
+ 1 135
= 2521 3064
= 2520 25
= 2519 1
* 831 2994
+ 17 127
* 838 3069
= 3070 1
+ 2916 2523
+ 2919 2528
= 3073 1
+ 2760 2523
+ 2771 2528
= 3076 2794
refl 3075
law 3078
subst 3077 2523 2761 2876 3079
= 3073 2744
refl 3072
law 3082
subst 3081 2916 2760 2925 3083
subst 3074 3075 2767 3080 3084
* 838 25
+ 2919 2872
= 3086 3087
* 814 8
* 814 1
+ 2633 3090
= 3089 3091
all 3092
spec 74 831 963
spec 3093 5 3094
spec 3088 112 3095
subst 3071 3072 2767 3085 3096
= 2519 2872
+ 1 127
= 128 3099
spec 15 112 963
spec 3100 5 3101
refl 2516
law 3103
subst 3098 135 2994 3102 3104
subst 3067 3068 2767 3097 3105
refl 2517
law 3107
subst 3066 2516 2767 3106 3108
refl 2518
law 3110
subst 3065 2517 2768 3109 3111
subst 2522 3055 2993 3063 3112
subst 2522 2993 2765 3054 3113
subst 2522 2765 2525 2992 3114
subst 2522 2525 724 2759 3115
+ 1 2512
+ 3117 512
= 3118 2521
= 1 690
= 2006 1912
imp 3121 89
all 3122
imp 3123 89
+ 1918 690
= 1917 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
= 2130 2063
imp 3133 89
all 3134
imp 3135 89
+ 2069 755
= 2068 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3136 3142
imp 3143 89
= 7 2063
imp 3145 89
all 3146
imp 3147 89
+ 2069 5
= 2068 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
= 690 1
imp 3156 3157
imp 3144 3158
= 7 2188
imp 3160 89
all 3161
imp 3162 89
+ 2194 5
= 2193 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 104
imp 2202 3172
all 3173
* 283 2193
s 3175
= 169 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 17
= 2314 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
= 7 3176
imp 3190 89
all 3191
imp 3192 89
+ 3181 5
= 2314 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3201 104
imp 3189 3202
all 3203
all 3204
= 2434 462
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 460 3210
imp 3211 89
= 2434 617
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 616 3217
imp 3218 89
imp 3219 104
imp 3212 3220
all 3221
all 3222
all 3223
spec 630 1910 963
spec 3224 1454 3225
spec 3205 1093 3226
spec 3174 519 3227
spec 3159 5 3228
mp 3132 3229 963
mp 1926 3230 963
refl 519
law 3232
subst 3120 519 5 3231 3233
+ 17 2872
+ 3235 512
= 3236 2521
= 1 519
= 2001 1928
imp 3239 89
all 3240
imp 3241 89
+ 1933 519
= 1454 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
= 2006 2082
imp 3251 89
all 3252
imp 3253 89
+ 2087 690
= 1910 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
= 7 2082
imp 3263 89
all 3264
imp 3265 89
+ 2087 5
= 1910 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
= 519 1
imp 3274 3275
imp 3262 3276
= 169 2204
imp 3278 89
all 3279
imp 3280 89
+ 2209 17
= 1917 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3281 3287
imp 3288 89
= 7 2204
imp 3290 89
all 3291
imp 3292 89
+ 2209 5
= 1917 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 104
imp 3289 3302
all 3303
* 283 1917
s 3305
= 169 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 17
= 2068 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
= 7 3306
imp 3320 89
all 3321
imp 3322 89
+ 3311 5
= 2068 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3323 3329
imp 3330 89
imp 3331 104
imp 3319 3332
all 3333
all 3334
= 2193 462
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 460 3340
imp 3341 89
= 2193 617
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 616 3347
imp 3348 89
imp 3349 104
imp 3342 3350
all 3351
all 3352
all 3353
spec 630 876 963
spec 3354 869 3355
spec 3335 1093 3356
spec 3304 512 3357
spec 3277 135 3358
mp 3250 3359 963
mp 1941 3360 963
refl 512
law 3362
subst 3238 512 135 3361 3363
+ 2520 1
= 3365 2521
= 1 512
= 1350 1943
imp 3368 89
all 3369
imp 3370 89
+ 1948 512
= 869 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
= 2001 2097
imp 3380 89
all 3381
imp 3382 89
+ 2102 519
= 876 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
= 7 2097
imp 3392 89
all 3393
imp 3394 89
+ 2102 5
= 876 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
= 512 1
imp 3403 3404
imp 3391 3405
= 169 2219
imp 3407 89
all 3408
imp 3409 89
+ 2224 17
= 1454 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3410 3416
imp 3417 89
= 7 2219
imp 3419 89
all 3420
imp 3421 89
+ 2224 5
= 1454 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3422 3428
imp 3429 89
imp 3430 104
imp 3418 3431
all 3432
* 283 1454
s 3434
= 169 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 17
= 1910 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
= 7 3435
imp 3449 89
all 3450
imp 3451 89
+ 3440 5
= 1910 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 3460 104
imp 3448 3461
all 3462
all 3463
= 1917 462
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 460 3469
imp 3470 89
= 1917 617
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 616 3476
imp 3477 89
imp 3478 104
imp 3471 3479
all 3480
all 3481
all 3482
spec 630 821 963
spec 3483 814 3484
spec 3464 1093 3485
spec 3433 364 3486
spec 3406 25 3487
mp 3379 3488 963
mp 1956 3489 963
refl 364
law 3491
subst 3367 364 25 3490 3492
subst 3366 25 364 3493 3111
subst 3237 135 512 3364 3494
subst 3119 5 519 3234 3495
subst 2515 2518 724 3116 3496
intro 3497
mp 1956 963 963
intro 3499
intro 3500
mp 1958 963 3501
intro 3502
dne 3503
mp 1956 3498 3504
intro 3505
mp 1941 963 963
intro 3507
intro 3508
mp 1958 963 3509
intro 3510
dne 3511
mp 1941 3506 3512
intro 3513
mp 1959 963 963
intro 3515
intro 3516
mp 1961 963 3517
intro 3518
dne 3519
mp 1959 3514 3520
intro 3521
mp 1926 963 963
intro 3523
intro 3524
mp 1961 963 3525
intro 3526
dne 3527
mp 1926 3522 3528
intro 3529
mp 1962 963 963
intro 3531
intro 3532
mp 1964 963 3533
intro 3534
dne 3535
mp 1962 3530 3536
intro 3537
mp 1908 963 963
intro 3539
intro 3540
mp 1964 963 3541
intro 3542
dne 3543
mp 1908 3538 3544
intro 3545
mp 1965 3546 963
mp 2511 963 3547
intro 3548
gen 3549
mp 1967 963 3550
intro 3551
dne 3552
mp 2507 963 3553
intro 3554
gen 3555
mp 1970 2503 3556
intro 3557
dne 3558
mp 1904 963 3559
intro 3560
gen 3561
mp 1868 1900 3562
intro 3563
dne 3564
mp 1851 963 3565
intro 3566
gen 3567
mp 1815 1847 3568
intro 3569
dne 3570
mp 1798 963 3571
intro 3572
gen 3573
mp 1762 1794 3574
intro 3575
dne 3576
intro 3577
intro 3578
intro 3579
gen 3580
gen 3581
gen 3582
intro 3583
intro 3584
gen 3585
mp 1259 1745 3586
mp 983 1200 3587
intro 3588
intro 3589
intro 3590
intro 3591
intro 3592
intro 3593
intro 3594
gen 3595
gen 3596
gen 3597
gen 3598
gen 3599
gen 3600
gen 3601
gen 3602
gen 3603
gen 3604
gen 3605
mp 962 967 3606
intro 3607
imp 363 268
imp 229 3609
all 3610
+ 2078 1
= 3612 5
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
imp 3619 89
imp 229 3620
imp 3621 89
imp 3622 89
all 3623
+ 512 112
+ 3625 1
= 3626 5
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 271 3631
imp 3632 89
imp 3633 89
imp 229 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
spec 281 113 963
spec 3639 5 3640
* 563 5
s 3642
= 562 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 127
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
= 169 519
imp 3657 89
all 3658
imp 3659 89
* 168 690
s 3661
= 7 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 5
= 755 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
imp 3675 325
imp 3660 3676
all 3677
all 3678
imp 3679 89
imp 3656 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 699 650
imp 683 3689
all 3690
all 3691
imp 3692 89
all 3693
= 1148 5
imp 3695 89
all 3696
imp 3697 89
= 8 364
imp 3699 89
all 3700
imp 3701 89
imp 3702 268
imp 229 3703
all 3704
= 1334 5
imp 3706 89
all 3707
imp 3708 89
imp 3675 650
imp 3660 3710
all 3711
all 3712
imp 3713 89
all 3714
imp 3715 89
imp 3709 3716
imp 3705 3717
imp 229 3718
+ 519 1
= 3720 5
imp 3721 89
all 3722
imp 3723 89
* 168 755
s 3725
= 7 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 5
= 717 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 650
imp 511 3740
all 3741
all 3742
imp 3743 89
all 3744
imp 3745 89
imp 3724 3746
imp 271 3747
imp 229 3748
all 3749
+ 690 1
= 3751 5
imp 3752 89
all 3753
imp 3754 89
= 724 521
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 518 3760
imp 3761 89
imp 3762 650
imp 511 3763
all 3764
all 3765
imp 3766 89
all 3767
imp 3768 89
imp 3755 3769
imp 271 3770
imp 229 3771
all 3772
all 3773
spec 663 127 963
spec 3774 112 3775
spec 3750 17 3776
spec 3719 1 3777
mp 229 3778 963
mp 3611 3779 963
= 1148 2078
imp 3781 89
all 3782
imp 3783 89
= 1334 3625
imp 3785 89
all 3786
imp 3787 89
imp 3630 3709
imp 3788 3789
= 3720 17
imp 3791 89
all 3792
imp 3793 89
imp 108 3724
imp 3794 3795
all 3796
+ 127 5
spec 125 127 963
spec 3797 3798 3799
spec 3790 1 3800
= 3798 3798
spec 3782 5 963
refl 3798
law 3804
mp 3802 3803 3805
intro 3806
mp 3784 3801 3807
mp 3616 3808 963
mp 3698 3780 3809
* 867 5
s 3811
= 2135 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 364
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
= 169 690
imp 3826 89
all 3827
imp 3828 89
imp 3739 325
imp 3829 3830
all 3831
all 3832
imp 3833 89
imp 3825 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
* 563 112
s 3843
= 562 3844
imp 3845 89
all 3846
imp 3847 89
* 1 3844
+ 3849 127
= 5 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3848 3855
imp 3856 89
= 7 381
imp 3858 89
all 3859
imp 3860 89
* 1 381
+ 3862 5
= 127 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
= 112 3863
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3861 3875
imp 3876 89
imp 3870 3877
imp 3660 3878
all 3879
all 3880
imp 3881 89
imp 3857 3882
imp 3883 89
imp 3884 89
all 3885
imp 3702 416
imp 229 3887
all 3888
imp 971 497
imp 229 3890
all 3891
* 867 127
s 3893
= 169 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 17
= 5 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
= 364 521
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 518 3912
imp 3913 89
imp 3914 535
imp 3829 3915
all 3916
all 3917
imp 3918 89
imp 3907 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 264 3924
imp 3892 3925
imp 493 3926
imp 264 368
imp 229 3928
all 3929
= 169 384
imp 3931 89
all 3932
imp 3933 89
* 1 384
+ 3935 17
= 5 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
= 512 692
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 689 3948
imp 3949 89
= 112 692
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 689 3955
imp 3956 89
imp 3950 3957
imp 511 3958
all 3959
all 3960
imp 3961 89
imp 3943 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 363 3967
imp 3930 3968
imp 359 3969
all 3970
spec 551 1 963
spec 550 5 3972
spec 3971 112 3973
spec 3927 17 3974
mp 225 3975 963
mp 3889 3976 963
= 3626 17
imp 3978 89
all 3979
imp 3980 89
= 113 3625
imp 3982 89
all 3983
imp 3984 89
+ 519 127
= 128 3986
imp 3987 89
all 3988
imp 3989 89
+ 3986 1
= 3991 5
imp 3992 89
all 3993
imp 3994 89
imp 3995 635
imp 3990 3996
= 1148 17
imp 3998 89
all 3999
imp 4000 89
imp 108 3698
imp 4001 4002
all 4003
spec 125 17 963
spec 4004 2078 4005
spec 3997 5 4006
+ 17 364
= 4008 2078
spec 3983 364 963
spec 3058 364 3059
mp 4009 4010 4011
intro 4012
mp 3985 4007 4013
mp 3981 4014 963
mp 117 3977 4015
* 1039 5
s 4017
= 1350 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 512
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
= 169 755
imp 4032 89
all 4033
imp 4034 89
* 168 717
s 4036
= 7 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 5
= 724 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4050 325
imp 4035 4051
all 4052
all 4053
imp 4054 89
imp 4031 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
spec 4061 1 963
imp 3675 3877
imp 3660 4065
all 4066
all 4067
imp 4068 89
imp 3857 4069
imp 4070 89
spec 3837 17 963
mp 3857 963 963
= 665 690
imp 4074 89
all 4075
imp 4076 89
* 283 512
s 4078
= 7 4079
imp 4080 89
all 4081
imp 4082 89
* 1 4079
+ 4084 5
= 364 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4083 4090
imp 4091 89
= 127 4085
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4083 4097
imp 4098 89
imp 4092 4099
imp 4077 4100
= 364 692
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 689 4106
imp 4107 89
imp 3950 4108
imp 4035 4109
all 4110
spec 4111 5 963
spec 4101 1 4112
mp 3660 4113 963
* 283 755
s 4115
= 7 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 5
= 717 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 4092
imp 4077 4130
imp 4050 3950
imp 4035 4132
all 4133
spec 4134 5 963
spec 4131 1 4135
mp 3660 4136 963
mp 3675 4137 963
mp 3870 4114 4138
intro 4139
intro 4140
gen 4141
gen 4142
mp 4068 4073 4143
intro 4144
mp 4071 4072 4145
intro 4146
mp 3839 4064 4147
intro 4148
intro 4149
mp 3881 963 963
intro 4151
intro 4152
mp 3883 963 4153
intro 4154
dne 4155
mp 3881 4150 4156
intro 4157
intro 4073
intro 4159
mp 3883 963 4160
intro 4161
dne 4162
mp 3857 4158 4163
intro 4164
mp 3884 4165 963
mp 4063 963 4166
intro 4167
gen 4168
mp 3886 4016 4169
intro 4170
dne 4171
mp 3842 963 4172
intro 4173
gen 4174
mp 3694 3810 4175
intro 4176
dne 4177
intro 4178
mp 3616 963 963
intro 4180
intro 4181
mp 3618 963 4182
intro 4183
dne 4184
mp 3616 4179 4185
intro 4186
mp 3611 963 963
intro 4188
intro 4189
mp 3618 963 4190
intro 4191
dne 4192
mp 3611 4187 4193
intro 4194
mp 3619 963 963
intro 4196
intro 4197
mp 3621 963 4198
intro 4199
dne 4200
mp 3619 4195 4201
intro 4202
mp 229 963 963
intro 4204
intro 4205
mp 3621 963 4206
intro 4207
dne 4208
mp 229 4203 4209
intro 4210
mp 3622 4211 963
mp 3688 963 4212
intro 4213
gen 4214
mp 3624 3641 4215
intro 4216
dne 4217
gen 4218
gen 4219
gen 4220
gen 4221
mp 716 3608 4222
intro 4223
= 169 127
imp 4225 89
all 4226
imp 4227 89
imp 699 3877
imp 4228 4229
all 4230
all 4231
imp 4232 89
all 4233
imp 4234 89
imp 264 4235
all 4236
= 25 17
imp 4238 89
all 4239
imp 4240 89
spec 4236 5 963
spec 92 5 963
mp 4241 4242 4243
intro 4244
= 169 561
imp 4246 89
all 4247
imp 4248 89
imp 4249 4229
all 4250
all 4251
imp 4252 89
all 4253
imp 4254 89
imp 423 4255
imp 4236 4256
all 4257
= 2 17
imp 4259 89
all 4260
imp 4261 89
= 169 0
imp 4263 89
all 4264
imp 4265 89
imp 4266 651
all 4267
all 4268
imp 4269 89
all 4270
imp 4271 89
imp 4262 4272
ind 4236
= 512 3863
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 3861 4279
imp 4280 89
= 0 318
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 307 4286
imp 4287 89
imp 4281 4288
imp 4266 4289
all 4290
all 4291
spec 4270 0 963
= 169 17
imp 4294 89
all 4295
imp 4296 89
spec 181 5 963
= 665 0
imp 4299 89
all 4300
imp 4301 89
= 665 5
imp 4303 89
all 4304
imp 4305 89
imp 97 4306
imp 4302 4307
= 562 17
imp 4309 89
all 4310
imp 4311 89
= 562 5
imp 4313 89
all 4314
imp 4315 89
imp 108 4316
imp 4312 4317
all 4318
spec 125 6 963
spec 4319 0 4320
spec 4308 5 4321
mp 4266 4322 963
spec 97 5 963
mp 4262 4323 4324
mp 4297 4298 4325
intro 4326
dne 4327
intro 4328
intro 4329
gen 4330
gen 4331
mp 4292 4293 4332
intro 4333
intro 4334
mp 4273 4274 4335
mp 264 963 963
= 169 563
imp 4338 89
all 4339
imp 4340 89
imp 3675 535
imp 4341 4342
all 4343
all 4344
imp 4345 89
all 4346
imp 4347 89
= 519 4085
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4083 4353
imp 4354 89
imp 4355 89
all 4356
imp 699 89
all 4358
imp 4359 89
= 755 318
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 307 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
all 4370
spec 335 364 963
spec 4371 127 4372
spec 4360 5 4373
= 169 867
imp 4375 89
all 4376
imp 4377 89
imp 3739 3957
imp 4378 4379
all 4380
all 4381
imp 4382 89
all 4383
imp 4384 89
* 561 364
s 4386
= 169 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 17
= 5 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 4108 3957
imp 683 4401
all 4402
all 4403
imp 4404 89
imp 4400 4405
imp 4406 89
imp 4407 89
all 4408
= 216 364
imp 4410 89
all 4411
imp 4412 89
= 59 512
imp 4414 89
all 4415
imp 4416 89
imp 3702 4417
imp 229 4418
all 4419
= 169 796
imp 4421 89
all 4422
imp 4423 89
+ 801 17
= 5 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
= 512 3668
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 3666 4437
imp 4438 89
= 112 3668
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 3666 4444
imp 4445 89
imp 4439 4446
imp 3660 4447
all 4448
all 4449
imp 4450 89
imp 4432 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 3702 4456
imp 4420 4457
imp 4413 4458
= 216 512
imp 4460 89
all 4461
imp 4462 89
= 59 519
imp 4464 89
all 4465
imp 4466 89
imp 264 4467
imp 229 4468
all 4469
* 283 519
s 4471
= 169 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 17
= 5 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
= 519 3732
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 3730 4490
imp 4491 89
= 112 3732
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 3730 4497
imp 4498 89
imp 4492 4499
imp 511 4500
all 4501
all 4502
imp 4503 89
imp 4485 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 971 4509
imp 4470 4510
imp 4463 4511
all 4512
= 690 521
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 518 4518
imp 4519 89
imp 4520 535
imp 511 4521
all 4522
all 4523
imp 4524 89
imp 507 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 264 4530
imp 500 4531
imp 493 4532
all 4533
all 4534
spec 551 5 963
spec 4535 112 4536
spec 4513 17 4537
spec 4459 1 4538
mp 359 4539 963
= 8 519
imp 4541 89
all 4542
imp 4543 89
imp 4544 4417
imp 229 4545
spec 4546 1 963
mp 229 4547 963
= 128 512
imp 4549 89
all 4550
imp 4551 89
= 25 364
imp 4553 89
all 4554
imp 4555 89
imp 3698 108
imp 4556 4557
spec 125 1 963
spec 124 112 4559
spec 4558 364 4560
mp 363 4561 963
mp 4552 4562 963
mp 971 4548 4563
intro 4564
intro 4565
gen 4566
mp 371 4540 4567
= 3720 127
imp 4569 89
all 4570
imp 4571 89
= 25 690
imp 4573 89
all 4574
imp 4575 89
imp 3755 108
imp 4576 4577
spec 124 512 4559
spec 4578 112 4579
* 561 519
s 4581
= 7 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 5
= 690 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
= 8 690
imp 4596 89
all 4597
imp 4598 89
imp 4595 4599
= 8 755
imp 4601 89
all 4602
imp 4603 89
imp 3675 4604
all 4605
= 717 318
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 307 4611
imp 4612 89
= 8 717
imp 4614 89
all 4615
imp 4616 89
imp 4613 4617
all 4618
all 4619
spec 556 512 963
spec 4620 364 4621
spec 4606 17 4622
spec 4600 1 4623
mp 4355 4624 963
mp 4544 4580 4625
mp 4572 4626 963
mp 363 4568 4627
= 169 1039
imp 4629 89
all 4630
imp 4631 89
imp 4050 4446
imp 4632 4633
all 4634
all 4635
imp 4636 89
all 4637
imp 4638 89
spec 4637 1 963
= 5 364
imp 4641 89
= 665 519
imp 4643 89
all 4644
imp 4645 89
* 283 690
s 4647
= 7 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 5
= 512 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
= 127 4654
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4652 4666
imp 4667 89
imp 4661 4668
imp 4646 4669
= 364 3732
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 3730 4675
imp 4676 89
imp 4492 4677
imp 3829 4678
all 4679
spec 4680 5 963
spec 4670 1 4681
mp 683 4682 963
* 283 717
s 4684
= 7 4685
imp 4686 89
all 4687
imp 4688 89
* 1 4685
+ 4690 5
= 724 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4689 4696
imp 4697 89
imp 4698 4661
imp 4646 4699
* 168 724
s 4701
= 7 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 5
= 831 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
imp 4715 4492
imp 3829 4716
all 4717
spec 4718 5 963
spec 4700 1 4719
mp 683 4720 963
mp 3739 4721 963
mp 4108 4683 4722
intro 4723
= 25 512
imp 4725 89
all 4726
imp 4727 89
imp 1528 89
imp 4729 4306
imp 121 4730
spec 210 5 963
spec 4731 364 4732
= 665 6
imp 4734 89
all 4735
imp 4736 89
imp 4737 121
spec 252 5 963
spec 4738 364 4739
mp 4378 4740 963
mp 4728 4733 4741
mp 4642 4742 963
mp 683 4724 4743
mp 3957 963 4744
intro 4745
* 6 690
s 4747
= 169 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 17
= 127 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
subst 1488 5 364 963 1616
= 7 1004
imp 4763 89
all 4764
imp 4765 89
+ 1009 5
= 717 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
= 127 1077
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 1075 4779
imp 4780 89
= 562 1004
imp 4782 89
all 4783
imp 4784 89
+ 1009 127
= 717 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4785 4791
imp 4792 89
= 2135 1056
imp 4794 89
all 4795
imp 4796 89
+ 1061 364
= 724 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4797 4803
imp 4804 89
= 7 1056
imp 4806 89
all 4807
imp 4808 89
+ 1061 5
= 724 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4809 4815
imp 4816 89
= 127 1
imp 4817 4818
imp 4805 4819
= 7 1110
imp 4821 89
all 4822
imp 4823 89
+ 1115 5
= 831 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4824 4830
imp 4831 89
imp 4832 104
imp 1123 4833
all 4834
spec 1704 364 1725
spec 4835 112 4836
spec 4820 1 4837
mp 4793 4838 963
mp 4774 4839 963
subst 4781 112 1 4840 963
intro 4841
* 6 717
s 4843
= 169 4844
imp 4845 89
all 4846
imp 4847 89
* 1 4844
+ 4849 17
= 724 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4848 4855
imp 4856 89
subst 3367 364 5 4762 3492
subst 4857 5 364 4858 963
mp 4774 4842 4859
subst 4761 364 5 4762 4860
mp 3957 963 4861
intro 4862
mp 4642 4746 4863
intro 4864
dne 4865
intro 4866
intro 4867
gen 4868
gen 4869
mp 4382 4640 4870
intro 4871
intro 4872
mp 4404 963 963
intro 4874
intro 4875
mp 4406 963 4876
intro 4877
dne 4878
mp 4404 4873 4879
intro 4880
mp 4400 963 963
intro 4882
intro 4883
mp 4406 963 4884
intro 4885
dne 4886
mp 4400 4881 4887
intro 4888
mp 4407 4889 963
mp 4639 963 4890
intro 4891
gen 4892
mp 4409 4628 4893
intro 4894
dne 4895
mp 4385 963 4896
intro 4897
gen 4898
mp 4357 4374 4899
intro 4900
dne 4901
mp 4348 963 4902
intro 4903
gen 4904
mp 4234 4337 4905
intro 4906
dne 4907
intro 4908
= 25 168
imp 4910 89
all 4911
imp 4912 89
imp 186 108
imp 4913 4914
spec 124 193 4559
spec 4915 17 4916
spec 102 1 963
mp 102 4917 4918
mp 423 4919 963
mp 264 4909 4920
intro 4921
intro 4922
gen 4923
mp 4258 4336 4924
mp 4237 4245 4925
intro 4926
intro 4927
intro 4928
gen 4929
gen 4930
gen 4931
gen 4932
mp 664 4224 4933
intro 4934
+ 470 5
= 4936 364
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 616 4941
imp 4942 89
+ 470 17
= 4944 364
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 460 4949
imp 4950 89
= 665 4387
imp 4952 89
all 4953
imp 4954 89
* 4387 1
+ 4956 112
= 4957 512
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4955 4962
imp 4963 89
= 7 4387
imp 4965 89
all 4966
imp 4967 89
+ 4956 5
= 4969 512
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4968 4974
imp 4975 89
imp 4976 1528
imp 4964 4977
* 796 1
+ 4979 17
= 4980 519
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4424 4985
imp 4986 89
+ 4979 5
= 4988 519
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 800 4993
imp 4994 89
imp 4995 104
imp 4987 4996
all 4997
= 587 690
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 586 5003
imp 5004 89
= 289 690
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 287 5010
imp 5011 89
imp 5012 104
imp 5005 5013
all 5014
all 5015
spec 606 127 963
spec 5016 302 5017
spec 4998 5 5018
spec 4978 1 5019
+ 4392 5
= 512 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 4968 5026
imp 5027 89
imp 5028 4976
* 514 1
+ 5030 5
= 5031 519
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 518 5036
imp 5037 89
imp 528 5038
all 5039
= 690 318
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 307 5045
imp 5046 89
= 309 690
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 307 5052
imp 5053 89
imp 5047 5054
all 5055
all 5056
spec 611 127 963
spec 5057 112 5058
spec 5040 17 5059
spec 5029 5 5060
mp 469 5061 963
mp 4951 5020 5062
spec 5029 1 5060
mp 624 5064 963
mp 4943 5063 5065
intro 5066
intro 5067
gen 5068
gen 5069
gen 5070
gen 5071
gen 5072
mp 631 4935 5073
intro 5074
mp 307 963 963
intro 5076
intro 5077
mp 324 963 5078
intro 5079
dne 5080
mp 307 963 5081
mp 322 963 963
intro 5083
intro 5084
mp 324 963 5085
intro 5086
dne 5087
spec 4946 1 963
* 428 5
+ 5090 17
= 5091 1
subst 2749 127 318 963 2751
= 5091 42
= 470 461
spec 66 303 963
spec 5095 1 5096
refl 309
law 5098
subst 5094 308 317 5097 5099
subst 5092 318 127 5093 5100
mp 310 5089 5101
intro 5102
mp 4948 963 5103
intro 5104
gen 5105
mp 321 5088 5106
intro 5107
dne 5108
mp 313 5082 5109
intro 5110
intro 5111
gen 5112
gen 5113
gen 5114
gen 5115
mp 612 5075 5116
intro 5117
imp 573 89
all 5119
= 112 17
+ 568 17
= 569 5122
= 3099 2840
= 127 112
imp 5124 5125
+ 1 364
= 5127 13
= 364 5
imp 5128 5129
all 5130
spec 46 112 963
spec 5131 17 5132
spec 5126 568 5133
* 563 17
+ 5135 127
= 5136 1
* 563 1
+ 5138 112
+ 5135 112
= 5139 5140
imp 264 1528
imp 121 5142
spec 214 5 963
spec 5143 1 5144
= 665 563
imp 5146 89
all 5147
imp 5148 89
= 562 867
imp 5150 89
all 5151
imp 5152 89
+ 3642 112
= 5154 512
+ 5138 127
= 5156 512
imp 5157 204
imp 5155 5158
imp 5153 5159
= 2135 1039
imp 5161 89
all 5162
imp 5163 89
+ 3811 127
= 5165 519
* 867 1
+ 5167 364
= 5168 519
imp 5169 204
imp 5166 5170
imp 5164 5171
all 5172
= 1350 1093
imp 5174 89
all 5175
imp 5176 89
+ 4017 364
= 5178 690
* 1039 1
+ 5180 17
= 5181 690
imp 5182 204
imp 5179 5183
imp 5177 5184
all 5185
all 5186
= 562 863
imp 5188 89
all 5189
imp 5190 89
* 1093 5
+ 5192 112
= 5193 755
* 1093 1
+ 5195 17
= 5196 755
imp 5197 204
imp 5194 5198
imp 5191 5199
all 5200
all 5201
all 5202
= 569 717
= 572 717
imp 5205 204
imp 5204 5206
imp 567 5207
all 5208
all 5209
all 5210
all 5211
spec 581 364 963
spec 5212 127 5213
spec 5203 17 5214
spec 5187 112 5215
spec 5173 1 5216
spec 5160 5 5217
mp 5149 5218 963
mp 573 5219 963
mp 570 5220 963
mp 108 5145 5221
= 2135 867
imp 5223 89
all 5224
imp 5225 89
= 5136 512
= 5139 512
imp 5228 264
imp 5227 5229
imp 5226 5230
= 1350 1039
imp 5232 89
all 5233
imp 5234 89
+ 3811 364
= 5236 519
+ 5167 127
= 5238 519
imp 5239 204
imp 5237 5240
imp 5235 5241
all 5242
= 2001 1093
imp 5244 89
all 5245
imp 5246 89
+ 4017 512
= 5248 690
imp 5249 5183
imp 5247 5250
all 5251
all 5252
spec 5203 112 5214
spec 5253 17 5254
spec 5243 5 5255
spec 5231 1 5256
mp 567 5257 963
mp 570 5258 963
mp 573 5259 963
mp 204 5222 5260
subst 1488 5 1 5261 1616
subst 1620 1 5 5262 1732
refl 5122
law 5264
subst 5141 5 1 5263 5265
= 1 5154
refl 572
law 5268
subst 5267 572 364 963 5269
subst 3404 572 5122 5266 5270
subst 5137 364 5122 5271 963
mp 5123 5134 5272
mp 5121 963 5273
intro 5274
gen 5275
mp 5120 963 5276
intro 5277
dne 5278
mp 37 963 5279
intro 5280
gen 5281
mp 590 963 5282
intro 5283
dne 5284
intro 5285
mp 598 963 963
intro 5287
intro 5288
mp 600 963 5289
intro 5290
dne 5291
mp 598 5286 5292
intro 5293
mp 287 963 963
intro 5295
intro 5296
mp 600 963 5297
intro 5298
dne 5299
mp 287 5294 5300
intro 5301
mp 601 5302 963
intro 5303
mp 591 963 963
intro 5305
intro 5306
mp 593 963 5307
intro 5308
dne 5309
mp 591 5304 5310
intro 5311
mp 586 963 963
intro 5313
intro 5314
mp 593 963 5315
intro 5316
dne 5317
mp 586 5312 5318
intro 5319
mp 594 5320 963
intro 5321
intro 5322
gen 5323
gen 5324
gen 5325
gen 5326
mp 607 5118 5327
intro 5328
s 5136
+ 5330 1
= 5331 5136
imp 5332 89
all 5333
imp 5334 89
spec 181 569 963
+ 5154 1
= 5337 5136
imp 5338 89
all 5339
imp 5340 89
= 5331 5154
imp 5342 89
all 5343
imp 5344 89
* 867 112
+ 5346 364
s 5347
+ 5348 1
* 867 17
+ 5350 127
= 5349 5351
imp 5352 89
all 5353
imp 5354 89
+ 5351 1
= 5356 5
imp 5357 89
all 5358
imp 5359 89
= 5349 5
imp 5361 89
all 5362
imp 5363 89
imp 5360 5364
imp 5355 5365
* 1039 127
+ 5367 512
s 5368
+ 5369 1
= 5370 17
imp 5371 89
all 5372
imp 5373 89
= 5370 5
imp 5375 89
all 5376
imp 5377 89
imp 108 5378
imp 5374 5379
all 5380
s 569
spec 125 5382 963
spec 5381 572 5383
spec 5366 569 5384
+ 5135 563
+ 5386 1
= 5387 5154
imp 5388 89
all 5389
imp 5390 89
= 5331 5386
imp 5392 89
all 5393
imp 5394 89
+ 5346 867
= 5349 5396
imp 5397 89
all 5398
imp 5399 89
+ 5396 1
= 5401 5
imp 5402 89
all 5403
imp 5404 89
imp 5405 5364
imp 5400 5406
+ 568 561
spec 5381 5408 5383
spec 5407 572 5409
+ 5135 561
+ 5411 1
= 5412 5386
imp 5413 89
all 5414
imp 5415 89
= 5331 5411
imp 5417 89
all 5418
imp 5419 89
+ 5346 563
= 5349 5421
imp 5422 89
all 5423
imp 5424 89
+ 5421 1
= 5426 5
imp 5427 89
all 5428
imp 5429 89
imp 5430 5364
imp 5425 5431
+ 568 283
spec 5381 5433 5383
spec 5432 5408 5434
= 5382 5433
= 5330 1
imp 5437 5364
spec 110 5382 963
spec 5438 5433 5439
= 1 5411
addS 568 112
law 5442
refl 5433
law 5444
subst 5441 5433 5382 5443 5445
mp 5436 5440 5446
mp 5420 5435 5447
+ 5135 1
= 5449 5135
imp 5450 89
all 5451
imp 5452 89
+ 5346 1
= 5454 5346
imp 5455 89
all 5456
imp 5457 89
= 2135 5
imp 5459 89
all 5460
imp 5461 89
+ 5346 5
= 5426 5463
imp 5464 89
all 5465
imp 5466 89
imp 5462 5467
imp 5458 5468
+ 5367 1
= 5470 5367
imp 5471 89
all 5472
imp 5473 89
+ 5367 17
+ 5475 1
+ 5367 5
= 5476 5477
imp 5478 89
all 5479
imp 5480 89
imp 108 5481
imp 5474 5482
all 5483
* 1093 364
+ 5485 1
= 5486 112
imp 5487 89
all 5488
imp 5489 89
+ 5485 17
+ 5491 1
= 5492 135
imp 5493 89
all 5494
imp 5495 89
imp 108 5496
imp 5490 5497
all 5498
all 5499
spec 144 568 963
spec 5500 568 5501
spec 5484 283 5502
spec 5469 561 5503
spec 92 568 963
mp 5453 5504 5505
mp 567 5506 963
mp 5416 5448 5507
mp 5395 5410 5508
+ 3642 1
= 5510 5154
imp 5511 89
all 5512
imp 5513 89
= 5387 3642
imp 5515 89
all 5516
imp 5517 89
= 5401 5350
imp 5519 89
all 5520
imp 5521 89
+ 5350 1
= 5523 5
imp 5524 89
all 5525
imp 5526 89
imp 5527 5405
imp 5522 5528
+ 5367 1039
+ 5530 1
= 5531 17
imp 5532 89
all 5533
imp 5534 89
= 5531 5
imp 5536 89
all 5537
imp 5538 89
imp 108 5539
imp 5535 5540
all 5541
spec 125 5408 963
spec 5542 571 5543
spec 5529 572 5544
* 563 168
+ 5546 1
= 5547 3642
imp 5548 89
all 5549
imp 5550 89
= 5387 5546
imp 5552 89
all 5553
imp 5554 89
* 867 283
= 5401 5556
imp 5557 89
all 5558
imp 5559 89
+ 5556 1
= 5561 5
imp 5562 89
all 5563
imp 5564 89
imp 5565 5405
imp 5560 5566
* 561 6
spec 5542 5568 5543
spec 5567 571 5569
= 5408 5568
= 5386 1
imp 5572 5405
spec 110 5408 963
spec 5573 5568 5574
= 1 5546
mulS 561 5
law 5577
refl 5568
law 5579
subst 5576 5568 5408 5578 5580
mp 5571 5575 5581
mp 5555 5570 5582
= 2135 563
imp 5584 89
all 5585
imp 5586 89
= 1350 867
imp 5588 89
all 5589
imp 5590 89
= 5561 3811
imp 5592 89
all 5593
imp 5594 89
imp 4306 5595
imp 5591 5596
= 2001 1039
imp 5598 89
all 5599
imp 5600 89
* 1039 17
+ 5602 1
= 5603 4017
imp 5604 89
all 5605
imp 5606 89
imp 108 5607
imp 5601 5608
all 5609
= 2006 112
imp 5611 89
all 5612
imp 5613 89
* 1093 17
+ 5615 1
= 5616 148
imp 5617 89
all 5618
imp 5619 89
imp 108 5620
imp 5614 5621
all 5622
all 5623
spec 157 561 963
spec 5624 561 5625
spec 5610 6 5626
spec 5597 1 5627
spec 92 561 963
mp 5587 5628 5629
mp 186 5630 963
mp 5551 5583 5631
mp 5518 5545 5632
= 572 572
spec 5512 17 963
mp 5634 5635 5269
intro 5636
mp 5514 5633 5637
mp 5391 5509 5638
mp 5345 5385 5639
= 572 569
= 5154 1
imp 5642 5360
spec 110 572 963
spec 5643 569 5644
= 1 5136
refl 569
law 5647
subst 5646 569 364 963 5648
subst 5642 364 569 5649 963
mp 5641 5645 5650
mp 5341 5640 5651
mp 5335 5336 5652
intro 5653
imp 204 89
spec 559 1 963
spec 558 5 5656
mp 5655 5657 963
mp 186 5654 5658
intro 5659
dne 5660
intro 5661
intro 5662
intro 5663
gen 5664
gen 5665
gen 5666
gen 5667
gen 5668
gen 5669
mp 582 5329 5670
intro 5671
imp 1620 89
spec 210 1 963
spec 209 5 5674
imp 272 264
spec 206 5 963
spec 5676 1 5677
mp 200 5678 963
mp 204 5675 5679
imp 1528 121
spec 110 5 963
spec 5681 1 5682
subst 1620 1 5 963 1732
mp 104 5683 5684
mp 108 963 5685
intro 5686
mp 5673 5680 5687
intro 5688
gen 5689
gen 5690
mp 560 5672 5691
intro 5692
+ 5 317
= 5694 127
spec 4554 317 963
* 5 428
+ 17 5697
= 5698 1
= 25 42
spec 15 5 963
spec 5700 317 5701
subst 5699 318 127 5093 5702
mp 5695 5696 5703
intro 5704
mp 4556 963 5705
intro 5706
gen 5707
mp 321 5088 5708
intro 5709
dne 5710
intro 5711
gen 5712
gen 5713
gen 5714
gen 5715
mp 557 5693 5716
intro 5717
= 7 127
imp 5719 89
all 5720
imp 5721 89
* 6 364
s 5723
* 5724 1
* 4387 17
s 5726
= 5725 5727
imp 5728 89
all 5729
imp 5730 89
imp 5722 5731
all 5732
imp 5733 89
all 5734
imp 204 368
imp 229 5736
all 5737
* 6 512
s 5739
* 5740 1
* 4079 17
s 5742
= 5741 5743
imp 5744 89
all 5745
imp 5746 89
imp 423 5747
all 5748
imp 5749 89
all 5750
imp 5751 89
imp 5738 5752
imp 359 5753
spec 442 17 963
spec 5754 5 5755
mp 493 5756 963
mp 500 5757 963
+ 4392 112
= 5 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 4955 5764
imp 5765 89
imp 699 3957
imp 683 5767
all 5768
all 5769
imp 5770 89
imp 5766 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
s 5090
* 427 364
+ 5778 17
* 5777 5779
+ 364 5780
= 5781 462
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 460 5786
imp 5787 89
* 796 112
s 5789
* 795 519
+ 5791 127
* 5790 5792
+ 519 5793
= 5794 521
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 518 5799
imp 5800 89
imp 528 5801
imp 511 5802
all 5803
all 5804
imp 5805 89
imp 5788 5806
imp 5807 89
s 308
* 302 127
+ 5810 5
* 5809 5811
+ 127 5812
spec 5774 5813 963
= 25 427
imp 5815 89
all 5816
imp 5817 89
imp 121 4737
spec 175 5 963
spec 5819 302 5820
= 128 427
imp 5822 89
all 5823
imp 5824 89
= 25 127
imp 5826 89
all 5827
imp 5828 89
= 113 364
imp 5830 89
all 5831
imp 5832 89
imp 3698 121
imp 5833 5834
= 128 17
imp 5836 89
all 5837
imp 5838 89
imp 108 635
imp 5839 5840
all 5841
spec 125 5 963
spec 5842 112 5843
spec 5835 302 5844
mp 5829 5845 963
* 51 127
+ 5847 1
= 5848 427
imp 5849 89
all 5850
imp 5851 89
= 128 5847
imp 5853 89
all 5854
imp 5855 89
* 51 364
= 1148 5857
imp 5858 89
all 5859
imp 5860 89
+ 5857 1
= 5862 5
imp 5863 89
all 5864
imp 5865 89
imp 5866 3698
imp 5861 5867
= 1334 17
imp 5869 89
all 5870
imp 5871 89
imp 108 3709
imp 5872 5873
all 5874
* 51 112
spec 125 112 963
spec 5875 5876 5877
spec 5868 302 5878
= 112 5876
imp 4818 3698
spec 110 112 963
spec 5881 5876 5882
= 1 5847
spec 56 112 963
refl 5876
law 5886
subst 5884 5876 112 5885 5887
mp 5880 5883 5888
mp 5856 5879 5889
= 128 127
imp 5891 89
all 5892
imp 5893 89
= 216 283
imp 5895 89
all 5896
imp 5897 89
= 216 561
imp 5899 89
all 5900
imp 5901 89
= 5862 568
imp 5903 89
all 5904
imp 5905 89
imp 3698 5906
imp 5902 5907
= 216 563
imp 5909 89
all 5910
imp 5911 89
+ 2918 1
= 5913 3642
imp 5914 89
all 5915
imp 5916 89
imp 108 5917
imp 5912 5918
all 5919
= 5913 148
imp 5921 89
all 5922
imp 5923 89
imp 108 5924
imp 493 5925
all 5926
all 5927
spec 157 51 963
spec 5928 168 5929
spec 5920 112 5930
spec 5908 112 5931
spec 220 17 963
mp 5898 5932 5933
spec 92 112 963
mp 5894 5934 5935
mp 5852 5890 5936
mp 5825 5846 5937
mp 5818 5821 5938
mp 460 963 5939
* 1 5811
+ 5941 127
* 5942 303
+ 5943 5
= 5813 5944
spec 5783 5942 963
s 470
* 5947 5779
+ 364 5948
* 1 5779
+ 5950 364
* 5951 428
+ 5952 17
= 5949 5953
s 4956
* 4386 512
+ 5956 5
* 5955 5957
+ 512 5958
* 1 5957
+ 5960 512
* 5961 4387
+ 5962 5
= 5959 5963
all 5964
s 4979
* 795 17
+ 5967 5
* 5966 5968
+ 17 5969
* 1 5968
+ 5971 17
* 5972 796
+ 5973 5
= 5970 5974
all 5975
all 5976
spec 455 302 963
spec 5977 127 5978
spec 5965 5 5979
spec 5954 1 5980
mp 5945 5946 5981
intro 5982
mp 5785 5940 5983
intro 5984
mp 5788 963 5985
= 5030 5793
imp 5987 89
all 5988
imp 5989 89
= 690 4478
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 4476 5995
imp 5996 89
* 4472 1
= 5998 5
imp 5999 89
all 6000
imp 6001 89
+ 690 5
= 6003 4478
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 4476 6008
imp 6009 89
imp 6002 6010
imp 5997 6011
+ 5956 112
* 5727 6013
* 561 690
s 6015
= 169 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 17
= 755 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
* 6016 1
= 6030 5
imp 6031 89
all 6032
imp 6033 89
+ 755 5
= 6035 6022
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6020 6040
imp 6041 89
imp 6034 6042
imp 6029 6043
all 6044
= 169 4116
imp 6046 89
all 6047
imp 6048 89
+ 4121 17
= 717 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6049 6055
imp 6056 89
* 4116 1
= 6058 5
imp 6059 89
all 6060
imp 6061 89
+ 717 5
= 6063 6050
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6049 6068
imp 6069 89
imp 6062 6070
imp 6057 6071
all 6072
all 6073
= 724 462
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 460 6079
imp 6080 89
+ 724 5
= 6082 462
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 460 6087
imp 6088 89
imp 474 6089
imp 6081 6090
all 6091
all 6092
all 6093
spec 488 512 963
spec 6094 364 6095
spec 6074 5 6096
spec 6045 1 6097
spec 6012 6014 6098
mp 528 6099 963
= 5030 5790
imp 6101 89
all 6102
imp 6103 89
* 1019 127
s 6105
= 5998 6106
imp 6107 89
all 6108
imp 6109 89
* 6106 5
= 5998 6111
imp 6112 89
all 6113
imp 6114 89
imp 6110 6115
= 6030 17
imp 6117 89
all 6118
imp 6119 89
= 6030 69
imp 6121 89
all 6122
imp 6123 89
imp 6120 6124
all 6125
spec 249 5724 963
spec 6126 5727 6127
spec 6116 6013 6128
* 6 519
s 6130
* 6131 1
= 6132 6106
imp 6133 89
all 6134
imp 6135 89
imp 1204 6136
spec 6137 5 963
mp 511 6138 963
mp 6104 6129 6139
mp 5990 6100 6140
intro 6141
intro 6142
gen 6143
gen 6144
mp 5805 5986 6145
intro 6146
mp 5808 5814 6147
intro 6148
mp 5776 963 6149
intro 6150
gen 6151
mp 5735 5758 6152
intro 6153
dne 6154
intro 6155
intro 6156
intro 6157
gen 6158
gen 6159
gen 6160
gen 6161
mp 552 5718 6162
intro 6163
mp 460 963 963
intro 6165
intro 6166
mp 468 963 6167
intro 6168
dne 6169
mp 460 963 6170
mp 466 963 963
intro 6172
intro 6173
mp 468 963 6174
intro 6175
dne 6176
+ 512 17
= 6178 5759
imp 6179 89
all 6180
imp 6181 89
= 4956 17
imp 6183 89
all 6184
+ 519 112
+ 801 127
= 6186 6187
imp 6188 89
all 6189
imp 6190 89
* 8 4387
+ 6192 112
= 6178 6193
spec 6189 8 963
* 18 796
+ 6196 127
= 2840 6197
* 5 4387
+ 6199 112
subst 3238 512 6200 963 3363
* 17 796
+ 6202 127
+ 6203 1
= 6204 6197
* 796 5
= 1 6206
refl 4956
law 6208
subst 6207 4956 17 963 6209
subst 1349 17 4956 6210 1482
+ 6203 6206
= 6212 1
* 127 364
* 1 6214
* 1 364
* 5 6214
* 5 364
+ 6218 112
+ 6217 6219
+ 5 6220
+ 6216 6221
+ 6215 6222
+ 1 6223
= 1 6197
= 6197 1
+ 6217 6218
+ 5 6227
+ 6216 6228
+ 6215 6229
+ 1 6230
+ 6231 112
* 364 512
* 5 6233
* 5 512
* 17 6233
* 17 512
+ 6236 6237
+ 17 6238
+ 6235 6239
+ 6234 6240
+ 5 6241
+ 6242 127
= 6243 1
+ 6230 112
+ 1 6245
+ 6241 127
+ 5 6247
= 6248 8
= 6247 1
+ 6229 112
+ 6215 6251
+ 6240 127
+ 6234 6253
+ 6234 1
= 6254 6255
= 6253 1
+ 6228 112
+ 6216 6258
+ 6239 127
+ 6235 6260
+ 6235 1
= 6261 6262
= 6260 1
+ 6227 112
+ 5 6265
+ 6238 127
+ 17 6267
= 6268 25
+ 6238 1
+ 6237 1
+ 6236 6271
= 6270 6272
* 512 519
* 112 6274
+ 6275 5
+ 6276 1
+ 6275 8
= 6277 6278
all 6279
spec 23 6217 963
spec 6280 6218 6281
spec 6273 112 6282
refl 6266
law 6284
subst 6269 6265 6220 6283 6285
+ 6239 1
+ 17 6270
= 6287 6288
spec 2825 6227 2826
spec 6289 112 6290
subst 6264 6266 6221 6286 6291
refl 6259
law 6293
subst 6263 6258 6221 6292 6294
+ 6240 1
+ 6235 6287
= 6296 6297
* 17 519
+ 6299 5
+ 6300 1
+ 6299 8
= 6301 6302
all 6303
spec 23 6216 963
spec 6304 6228 6305
spec 6298 112 6306
subst 6257 6259 6222 6295 6307
refl 6252
law 6309
subst 6256 6251 6222 6308 6310
+ 6241 1
+ 6234 6296
= 6312 6313
* 17 6274
+ 6315 5
+ 6316 1
+ 6315 8
= 6317 6318
all 6319
spec 23 6215 963
spec 6320 6229 6321
spec 6314 112 6322
subst 6250 6252 6223 6311 6323
refl 6246
law 6325
subst 6249 6245 6223 6324 6326
+ 6242 1
+ 5 6312
= 6328 6329
spec 22 6230 2836
spec 6330 112 6331
subst 6244 6246 6224 6327 6332
= 6197 3099
= 6196 1
+ 6214 364
+ 51 6336
* 13 6337
+ 5 17
+ 6233 512
+ 51 6340
* 6339 6341
= 6342 1
+ 6215 6216
+ 1 6344
+ 6345 6228
+ 6234 6235
+ 5 6347
+ 6348 6239
= 6349 1
+ 6344 6228
+ 1 6351
+ 6347 6239
+ 5 6353
= 6354 8
+ 6347 1
+ 6234 6262
= 6356 6357
spec 6320 6216 6321
spec 6358 6228 6359
refl 6352
law 6361
subst 6355 6351 6230 6360 6362
+ 6348 1
+ 5 6356
= 6364 6365
spec 22 6344 2836
spec 6366 6228 6367
subst 6350 6352 6231 6363 6368
* 1 6337
* 5 6337
+ 6370 6371
* 5 6341
* 17 6341
+ 6373 6374
= 6375 1
+ 6345 6371
+ 6348 6374
= 6378 6364
= 6374 1
* 5 51
* 5 6336
+ 6381 6382
* 17 51
* 17 6340
+ 6384 6385
= 6386 1
+ 5 6382
+ 17 6385
= 6389 25
+ 6233 1
* 17 6391
+ 6236 70
= 6392 6393
* 112 8
+ 148 238
= 6395 6396
all 6397
spec 74 5 963
spec 6398 6214 6399
spec 6394 364 6400
refl 6388
law 6402
subst 6390 6382 6227 6401 6403
+ 1 6385
= 6386 6405
spec 53 5 963
refl 6383
law 6408
subst 6406 6381 5 6407 6409
subst 6387 6388 6228 6404 6410
* 17 216
+ 6384 70
= 6412 6413
spec 6398 51 6399
spec 6414 6336 6415
subst 6380 6383 6228 6411 6416
refl 6377
law 6418
subst 6379 6371 6228 6417 6419
+ 1 6374
= 6375 6421
= 6373 1
* 1 6336
+ 52 6424
* 5 6340
+ 6381 6426
= 6427 1
+ 1 6424
+ 5 6426
= 6430 8
* 5 6391
+ 6234 59
= 6432 6433
spec 74 1 963
spec 73 6214 6435
spec 6434 364 6436
refl 6429
law 6438
subst 6431 6424 6344 6437 6439
+ 1 6426
= 6427 6441
spec 53 1 963
refl 6425
law 6444
subst 6442 52 1 6443 6445
subst 6428 6429 6345 6440 6446
* 5 216
+ 6381 59
= 6448 6449
spec 73 51 6435
spec 6450 6336 6451
subst 6423 6425 6345 6447 6452
refl 6372
law 6454
subst 6422 6370 6345 6453 6455
subst 6376 6377 6346 6420 6456
* 6339 1
+ 59 70
= 6458 6459
spec 80 1 963
spec 79 5 6461
spec 6460 6337 6462
subst 6343 6372 6346 6457 6463
subst 6343 6346 6231 6369 6464
* 13 4387
* 6339 796
= 6467 6458
= 796 1
+ 6336 51
+ 6340 51
= 6471 1
+ 51 364
+ 6214 6473
+ 6233 216
+ 51 6391
= 6475 6476
+ 6274 8
+ 6274 1
+ 5 6479
= 6478 6480
all 6481
spec 34 6214 963
spec 6482 51 6483
spec 6477 364 6484
+ 364 51
+ 6214 6486
+ 512 51
+ 6233 6488
= 6489 6391
+ 1 512
= 1334 6491
spec 15 364 963
spec 6492 51 6493
refl 6487
law 6495
subst 6490 6486 6473 6494 6496
+ 6340 1
+ 6233 1334
= 6498 6499
+ 6274 5
+ 6501 1
= 6502 6478
all 6503
spec 23 6214 963
spec 6504 364 6505
spec 6500 51 6506
subst 6472 6487 6474 6497 6507
subst 6472 6474 6337 6485 6508
s 6336
= 1 6471
+ 6336 0
s 6512
+ 6340 0
s 6514
= 6515 193
add0 6336
law 6517
refl 6513
law 6519
subst 6516 6512 6336 6518 6520
addS 6336 0
law 6522
subst 6472 6513 6510 6521 6523
refl 6470
law 6525
subst 6511 6470 6510 6524 6526
= 796 193
= 795 1
+ 51 127
* 6530 364
* 6473 512
= 6532 1
+ 364 6214
spec 6492 6214 6493
+ 5857 6214
+ 780 6233
+ 1 6233
= 6537 6538
spec 56 364 963
refl 6536
law 6541
subst 6539 5857 364 6540 6542
* 6473 1
* 364 1
+ 55 6545
= 6544 6546
spec 2943 127 2944
spec 6547 364 6548
subst 6533 6536 6534 6543 6549
subst 6533 6534 6336 6535 6550
* 1 512
= 795 6552
= 563 1
+ 127 51
= 1148 5127
spec 15 127 963
spec 6556 51 6557
= 1 6486
= 6486 1
+ 127 0
s 6561
s 1328
= 6563 193
add0 127
law 6565
refl 6562
law 6567
subst 6564 6561 127 6566 6568
addS 127 0
law 6570
subst 6560 6562 561 6569 6571
refl 6555
law 6573
subst 6559 6555 561 6572 6574
subst 6554 6555 6530 6558 6575
refl 4386
law 6577
subst 6553 561 6530 6576 6578
subst 6529 6531 6336 6551 6579
refl 4387
law 6581
subst 6528 4386 6336 6580 6582
subst 6469 6510 6470 6527 6583
subst 6469 6470 6337 6509 6584
refl 6466
law 6586
subst 6468 4387 6337 6585 6587
= 6196 801
spec 5700 1 5701
refl 6192
law 6591
subst 6589 8 13 6590 6592
subst 6335 6466 6338 6588 6593
subst 6335 6338 6231 6465 6594
refl 6193
law 6596
subst 6334 6192 6231 6595 6597
subst 6226 6232 6224 6333 6598
subst 6225 6193 6224 6599 6597
+ 6221 6345
+ 6237 127
+ 6236 6602
+ 17 6603
+ 6604 6348
= 6605 1
+ 6216 6220
+ 6215 6607
+ 1 6608
+ 5 6609
+ 6235 6603
+ 6234 6611
+ 5 6612
+ 17 6613
= 6614 1
+ 5 6608
+ 1 6616
+ 17 6612
+ 5 6618
= 6619 8
= 6618 1
+ 5 6607
+ 6215 6622
+ 17 6611
+ 6234 6624
= 6625 6255
+ 17 6262
+ 6235 25
= 6627 6628
spec 2889 6216 2890
spec 6629 6220 6630
refl 6623
law 6632
subst 6626 6622 6222 6631 6633
+ 17 6255
+ 6234 25
= 6635 6636
spec 2889 6215 2890
spec 6637 6607 6638
subst 6621 6623 6223 6634 6639
refl 6617
law 6641
subst 6620 6616 6223 6640 6642
spec 32 6608 2891
subst 6615 6617 6224 6643 6644
+ 6220 6345
+ 5 6646
+ 6603 6348
+ 17 6648
= 6649 25
= 6648 1
+ 6216 6219
+ 6215 6652
+ 1 6653
+ 6217 6654
+ 6235 6602
+ 6234 6656
+ 5 6657
+ 6236 6658
= 6659 1
+ 6217 6653
+ 1 6661
+ 6236 6657
+ 5 6663
= 6664 8
= 6663 1
+ 6217 6652
+ 6215 6667
+ 6236 6656
+ 6234 6669
= 6670 6255
+ 6236 6262
+ 6236 1
+ 6235 6673
= 6672 6674
+ 6275 1
+ 5 6676
= 6278 6677
all 6678
spec 34 6217 963
spec 6679 6216 6680
spec 6675 6219 6681
refl 6668
law 6683
subst 6671 6667 6607 6682 6684
+ 6236 6255
+ 6234 6673
= 6686 6687
spec 6679 6215 6680
spec 6688 6652 6689
subst 6666 6668 6608 6685 6690
refl 6662
law 6692
subst 6665 6661 6608 6691 6693
+ 6236 8
+ 5 6673
= 6695 6696
spec 6679 1 6680
spec 6697 6653 6698
subst 6660 6662 6609 6694 6699
+ 6219 6345
+ 6217 6701
+ 6602 6348
+ 6236 6703
= 6704 6673
= 6703 1
+ 6216 112
+ 6215 6707
+ 1 6708
+ 6218 6709
+ 6235 127
+ 6234 6711
+ 5 6712
+ 6237 6713
= 6714 1
+ 6218 6708
+ 1 6716
+ 6237 6712
+ 5 6718
= 6719 8
= 6718 1
+ 6218 6707
+ 6215 6722
+ 6237 6711
+ 6234 6724
= 6725 6255
+ 6237 6262
+ 6235 6271
= 6727 6728
* 112 519
+ 6730 8
+ 6730 1
+ 5 6732
= 6731 6733
all 6734
spec 34 6218 963
spec 6735 6216 6736
spec 6729 112 6737
refl 6723
law 6739
subst 6726 6722 6652 6738 6740
+ 6237 6255
+ 6234 6271
= 6742 6743
spec 6735 6215 6736
spec 6744 6707 6745
subst 6721 6723 6653 6741 6746
refl 6717
law 6748
subst 6720 6716 6653 6747 6749
+ 6237 8
+ 5 6271
= 6751 6752
spec 6735 1 6736
spec 6753 6708 6754
subst 6715 6717 6654 6750 6755
+ 112 6345
+ 6218 6757
+ 127 6348
+ 6237 6759
= 6760 6271
= 6759 1
+ 112 6344
+ 1 6763
+ 127 6347
+ 5 6765
= 6766 8
= 6765 1
+ 112 6216
+ 6215 6769
+ 127 6235
+ 6234 6771
= 6772 6255
spec 3100 6216 3101
refl 6770
law 6775
subst 6773 6769 6707 6774 6776
+ 127 6255
+ 6234 128
= 6778 6779
+ 364 8
+ 5 1148
= 6781 6782
all 6783
spec 34 112 963
spec 6784 6215 6785
spec 6780 6216 6786
subst 6768 6770 6708 6777 6787
refl 6764
law 6789
subst 6767 6763 6708 6788 6790
+ 127 8
+ 5 128
= 6792 6793
spec 6784 1 6785
spec 6794 6344 6795
subst 6762 6764 6709 6791 6796
refl 6758
law 6798
subst 6761 6757 6709 6797 6799
+ 6602 1
+ 6237 128
= 6801 6802
+ 6730 5
+ 6804 1
= 6805 6731
all 6806
spec 23 6218 963
spec 6807 112 6808
spec 6803 6345 6809
subst 6706 6758 6710 6800 6810
subst 6706 6710 6654 6756 6811
refl 6702
law 6813
subst 6705 6701 6654 6812 6814
+ 6603 1
+ 6236 6801
= 6816 6817
spec 6280 6219 6281
spec 6818 6345 6819
subst 6651 6702 6655 6815 6820
subst 6651 6655 6609 6700 6821
refl 6647
law 6823
subst 6650 6646 6609 6822 6824
+ 6604 1
+ 17 6816
= 6826 6827
spec 2825 6220 2826
spec 6828 6345 6829
subst 6606 6647 6610 6825 6830
subst 6606 6610 6224 6645 6831
+ 6221 4956
+ 6604 6206
= 6834 6826
= 6206 1
* 6337 1
* 6341 5
= 6838 1
* 6336 1
+ 55 6840
* 6340 5
+ 2915 6842
= 6843 1
+ 1 6840
+ 5 6842
= 6846 8
= 6842 1
* 6214 1
+ 6849 6545
* 6233 5
+ 6851 1139
= 6852 1
+ 6215 6545
+ 6234 1139
= 6855 6255
* 512 1
= 6857 6552
spec 66 364 963
spec 6858 1 6859
refl 6854
law 6861
subst 6856 6545 6216 6860 6862
+ 1 1139
= 6852 6864
= 6851 1
* 127 6216
* 364 6235
= 6868 1
* 1180 364
* 6218 1
* 5 6545
= 6871 6872
spec 86 1 963
spec 85 127 6874
spec 6873 364 6875
* 1179 364
* 1085 512
= 6878 6552
= 6545 6216
spec 66 127 963
spec 6880 1 6881
refl 6877
law 6883
subst 6879 1179 1180 6882 6884
= 1 6878
* 1085 1
* 364 59
= 6887 6888
* 1139 1
* 512 59
= 6890 6891
all 6892
spec 86 127 963
spec 6893 1 6894
spec 6889 364 6895
subst 6886 6877 6867 6896 6884
subst 6869 6877 6870 6885 6897
subst 6869 6870 6215 6876 6898
* 127 6545
* 364 1139
= 6901 6545
refl 6900
law 6903
subst 6902 6545 6216 6860 6904
* 6233 1
* 364 6857
= 6906 6907
spec 6893 364 6894
spec 6908 1 6909
subst 6866 6900 6867 6905 6910
subst 6866 6867 6215 6899 6911
refl 6850
law 6913
subst 6865 6849 6215 6912 6914
subst 6853 6854 6344 6863 6915
* 6340 1
+ 6906 6857
= 6917 6918
* 6501 1
* 6274 1
+ 6921 59
= 6920 6922
all 6923
spec 80 6214 963
spec 6924 364 6925
spec 6919 1 6926
subst 6848 6850 6344 6916 6927
refl 6845
law 6929
subst 6847 6840 6344 6928 6930
+ 1 6842
= 6843 6932
spec 56 1 963
refl 6841
law 6935
subst 6933 55 1 6934 6936
subst 6844 6845 6345 6931 6937
* 6341 1
+ 55 6917
= 6939 6940
spec 2943 6336 2944
spec 6941 1 6942
subst 6839 6841 6345 6938 6943
= 6206 64
subst 6945 4387 6337 6585 6209
subst 6836 6837 6345 6944 6946
refl 6833
law 6948
subst 6835 4956 6345 6947 6949
+ 1 6206
= 6212 6951
= 6203 1
= 6203 3099
= 6202 1
= 6202 70
refl 6199
law 6957
subst 6956 4387 6337 6585 6958
subst 6955 6371 6228 6417 6959
refl 6200
law 6961
subst 6954 6199 6228 6960 6962
subst 6953 6258 6221 6292 6963
+ 6200 4956
refl 6965
law 6966
subst 6952 6200 6221 6964 6967
subst 6213 6833 6601 6950 6968
subst 6213 6601 6224 6832 6969
subst 6213 6224 6193 6600 6970
subst 6205 4956 17 6211 6971
subst 6198 6200 512 6201 6972
mp 6194 6195 6973
intro 6974
mp 6191 963 6975
intro 6976
gen 6977
mp 6185 963 6978
intro 6979
dne 6980
mp 6182 963 6981
intro 6982
gen 6983
mp 465 6177 6984
intro 6985
dne 6986
mp 479 6171 6987
intro 6988
intro 6989
intro 6990
gen 6991
gen 6992
gen 6993
gen 6994
gen 6995
mp 489 6164 6996
intro 6997
* 127 112
+ 6999 17
* 666 7000
+ 112 7001
= 7002 1
* 1 1162
* 17 112
* 1 7005
* 112 112
* 17 7007
* 1 7008
+ 17 7005
+ 5 7010
+ 7009 7011
+ 7006 7012
+ 7004 7013
+ 64 7014
* 5 7000
+ 7016 112
* 7017 561
+ 7018 17
= 1 7019
= 7019 1
+ 7009 7010
+ 7006 7022
+ 7004 7023
+ 64 7024
+ 7025 5
* 5 17
* 5 1168
* 112 127
* 5 7029
* 127 127
* 112 7031
* 5 7032
+ 112 7029
+ 7033 7034
+ 7030 7035
+ 7028 7036
+ 7027 7037
+ 7038 17
= 7039 1
+ 7024 5
+ 64 7041
+ 7037 17
+ 7027 7043
+ 7027 1
= 7044 7045
= 7043 1
+ 7023 5
+ 7004 7048
+ 7036 17
+ 7028 7050
+ 7028 1
= 7051 7052
= 7050 1
+ 7022 5
+ 7006 7055
+ 7035 17
+ 7030 7057
+ 7030 1
= 7058 7059
= 7057 1
+ 7010 5
+ 7009 7062
+ 7034 17
+ 7033 7064
+ 7033 1
= 7065 7066
= 7064 1
+ 5 7005
+ 17 7069
+ 112 25
+ 17 113
= 7071 7072
all 6794
spec 34 17 963
spec 7074 5 7075
spec 7073 7005 7076
+ 7005 5
+ 17 7078
+ 7029 17
+ 112 7080
= 7081 113
+ 7029 1
+ 1 7029
= 7083 7084
spec 15 7005 963
spec 7085 5 7086
refl 7079
law 7088
subst 7082 7078 7069 7087 7089
+ 7034 1
+ 112 7083
= 7091 7092
+ 3798 1
= 7094 6792
all 7095
spec 23 17 963
spec 7096 7005 7097
spec 7093 5 7098
subst 7068 7079 7070 7090 7099
subst 7068 7070 7011 7077 7100
refl 7063
law 7102
subst 7067 7062 7011 7101 7103
+ 7035 1
+ 7033 7091
= 7105 7106
* 364 364
* 127 7108
* 17 7109
+ 7110 5
+ 7111 1
+ 7110 8
= 7112 7113
all 7114
spec 23 7009 963
spec 7115 7010 7116
spec 7107 5 7117
subst 7061 7063 7012 7104 7118
refl 7056
law 7120
subst 7060 7055 7012 7119 7121
+ 7036 1
+ 7030 7105
= 7123 7124
* 17 6214
+ 7126 5
+ 7127 1
+ 7126 8
= 7128 7129
all 7130
spec 23 7006 963
spec 7131 7022 7132
spec 7125 5 7133
subst 7054 7056 7013 7122 7134
refl 7049
law 7136
subst 7053 7048 7013 7135 7137
+ 7037 1
+ 7028 7123
= 7139 7140
* 112 364
* 17 7142
+ 7143 5
+ 7144 1
+ 7143 8
= 7145 7146
all 7147
spec 23 7004 963
spec 7148 7023 7149
spec 7141 5 7150
subst 7047 7049 7014 7138 7151
refl 7042
law 7153
subst 7046 7041 7014 7152 7154
+ 7038 1
+ 7027 7139
= 7156 7157
+ 7078 1
+ 7005 8
= 7159 7160
all 7161
spec 23 64 963
spec 7162 7024 7163
spec 7158 5 7164
subst 7040 7042 7015 7155 7165
= 7019 42
= 7018 1
+ 7006 17
+ 64 7169
+ 51 112
* 7170 7171
+ 7030 112
+ 7027 7173
* 7174 6530
= 7175 1
+ 64 7004
+ 7177 7023
+ 7027 7028
+ 7179 1
+ 7027 7052
= 7180 7181
spec 7162 7004 7163
spec 7182 7023 7183
* 64 7171
* 7169 7171
+ 7185 7186
* 7027 6530
* 7173 6530
+ 7188 7189
= 7190 1
+ 7177 7186
+ 7179 7189
= 7193 7180
= 7189 1
+ 7006 7009
+ 7196 7010
+ 7030 7033
+ 7198 1
+ 7030 7066
= 7199 7200
spec 7131 7009 7132
spec 7201 7010 7202
* 7006 7171
* 17 7171
+ 7204 7205
* 7030 6530
* 112 6530
+ 7207 7208
= 7209 1
+ 7196 7205
+ 7198 7208
= 7212 7199
= 7208 1
+ 6384 7005
* 112 51
+ 7216 7029
= 7217 7084
spec 53 17 963
refl 7215
law 7220
subst 7218 6384 17 7219 7221
* 112 216
+ 7216 238
= 7223 7224
* 127 8
* 127 5
+ 7227 1179
= 7226 7228
all 7229
spec 74 17 963
spec 7230 51 7231
spec 7225 112 7232
subst 7214 7215 7010 7222 7233
refl 7211
law 7235
subst 7213 7205 7010 7234 7236
+ 1 7208
= 7209 7238
= 7207 1
* 7006 51
* 7006 112
+ 7241 7242
* 7030 51
* 7030 127
+ 7244 7245
= 7246 1
+ 7006 7242
+ 7030 7245
= 7249 7059
= 7245 1
* 7005 112
* 1 7252
* 7029 127
* 5 7254
= 7255 59
* 7029 1
* 112 1179
= 7257 7258
* 7227 1
* 127 59
= 7260 7261
all 7262
spec 86 17 963
spec 7263 112 7264
spec 7259 112 7265
refl 7253
law 7267
subst 7256 7252 7008 7266 7268
* 7030 1
* 5 7257
= 7270 7271
spec 85 7005 6874
spec 7272 112 7273
subst 7251 7253 7009 7269 7274
refl 7248
law 7276
subst 7250 7242 7009 7275 7277
+ 1 7245
= 7246 7279
spec 53 7006 963
refl 7243
law 7282
subst 7280 7241 7006 7281 7283
subst 7247 7248 7196 7278 7284
* 7030 216
+ 7244 7270
= 7286 7287
* 7126 8
* 7126 5
* 7126 1
+ 7290 7291
= 7289 7292
all 7293
spec 74 7006 963
spec 7294 51 7295
spec 7288 112 7296
subst 7240 7243 7196 7285 7297
refl 7206
law 7299
subst 7239 7204 7196 7298 7300
subst 7210 7211 7197 7237 7301
* 7173 1
+ 7270 238
= 7303 7304
* 7127 1
+ 7291 59
= 7306 7307
all 7308
spec 80 7006 963
spec 7309 17 7310
spec 7305 7171 7311
subst 7195 7206 7197 7302 7312
subst 7195 7197 7023 7203 7313
refl 7192
law 7315
subst 7194 7186 7023 7314 7316
+ 1 7189
= 7190 7318
= 7188 1
* 64 51
* 64 112
+ 7321 7322
* 7027 51
* 7027 127
+ 7324 7325
= 7326 1
+ 64 7322
+ 7027 7325
= 7329 7045
* 7027 1
* 5 70
= 7331 7332
spec 85 5 6874
spec 7333 112 7334
refl 7328
law 7336
subst 7330 7322 7004 7335 7337
+ 1 7325
= 7326 7339
spec 53 64 963
refl 7323
law 7342
subst 7340 7321 64 7341 7343
subst 7327 7328 7177 7338 7344
* 7027 216
+ 7324 7331
= 7346 7347
* 7005 8
* 7005 5
* 7005 1
+ 7350 7351
= 7349 7352
all 7353
spec 74 64 963
spec 7354 51 7355
spec 7348 112 7356
subst 7320 7323 7177 7345 7357
refl 7187
law 7359
subst 7319 7185 7177 7358 7360
subst 7191 7192 7178 7317 7361
* 7174 1
+ 7331 7303
= 7363 7364
* 7078 1
+ 7351 59
= 7366 7367
all 7368
spec 80 64 963
spec 7369 7169 7370
spec 7365 7171 7371
subst 7176 7187 7178 7362 7372
subst 7176 7178 7025 7184 7373
* 7170 283
* 7174 561
= 7376 7363
= 561 1
+ 112 51
spec 3100 51 3101
= 1 6555
= 6555 1
+ 112 0
s 7383
= 6562 193
add0 112
law 7386
refl 7384
law 7388
subst 7385 7383 112 7387 7389
addS 112 0
law 7391
subst 7382 7384 283 7390 7392
refl 7379
law 7394
subst 7381 7379 283 7393 7395
subst 7378 7379 7171 7380 7396
refl 7375
law 7398
subst 7377 283 7171 7397 7399
* 1 561
= 7018 7401
= 7017 1
+ 64 7006
+ 7404 17
+ 7027 7030
+ 7406 1
+ 7027 7059
= 7407 7408
spec 7162 7006 7163
spec 7409 17 7410
= 7017 2840
= 7016 1
* 1 7069
* 5 25
+ 7027 59
= 7415 7416
spec 73 5 6435
spec 7417 7005 7418
= 7016 59
= 7000 1
= 7000 42
spec 1181 17 1182
refl 445
law 7424
subst 7422 348 7005 7423 7425
subst 7421 7078 7069 7087 7426
refl 448
law 7428
subst 7420 445 7069 7427 7429
subst 7413 7414 7404 7419 7430
refl 449
law 7432
subst 7412 448 7404 7431 7433
subst 7403 7405 7170 7411 7434
refl 450
law 7436
subst 7402 449 7170 7435 7437
subst 7168 7375 7172 7400 7438
subst 7168 7172 7025 7374 7439
refl 451
law 7441
subst 7167 450 7025 7440 7442
subst 7021 7026 7015 7166 7443
subst 7020 451 7015 7444 7442
+ 7009 7069
+ 7006 7446
+ 7004 7447
+ 64 7448
+ 17 7449
+ 17 7029
+ 7033 7451
+ 7030 7452
+ 7028 7453
+ 7027 7454
+ 112 7455
= 7456 1
+ 17 7448
+ 64 7458
+ 112 7454
+ 7027 7460
= 7461 7045
= 7460 1
+ 17 7447
+ 7004 7464
+ 112 7453
+ 7028 7466
= 7467 7052
= 7466 1
+ 17 7446
+ 7006 7470
+ 112 7452
+ 7030 7472
= 7473 7059
= 7472 1
+ 7009 7070
+ 112 7451
+ 7033 7477
= 7478 7066
refl 7476
law 7480
subst 7479 7070 7011 7077 7481
+ 112 7066
+ 7033 113
= 7483 7484
spec 7074 7009 7075
spec 7485 7069 7486
subst 7475 7476 7012 7482 7487
refl 7471
law 7489
subst 7474 7470 7012 7488 7490
+ 112 7059
+ 7030 113
= 7492 7493
spec 7074 7006 7075
spec 7494 7446 7495
subst 7469 7471 7013 7491 7496
refl 7465
law 7498
subst 7468 7464 7013 7497 7499
+ 112 7052
+ 7028 113
= 7501 7502
spec 7074 7004 7075
spec 7503 7447 7504
subst 7463 7465 7014 7500 7505
refl 7459
law 7507
subst 7462 7458 7014 7506 7508
+ 112 7045
+ 7027 113
= 7510 7511
spec 7074 64 7075
spec 7512 7448 7513
subst 7457 7459 7015 7509 7514
= 7002 113
= 7001 1
* 1 112
+ 1 7518
+ 51 7519
* 7520 7069
* 5 127
+ 5 7522
+ 51 7523
* 7524 7451
= 7525 1
+ 7004 7196
+ 64 7527
+ 7069 7528
+ 7028 7198
+ 7027 7530
+ 7451 7531
= 7532 1
+ 7009 7005
+ 7006 7534
+ 7004 7535
+ 64 7536
+ 5 7537
+ 7033 7029
+ 7030 7539
+ 7028 7540
+ 7027 7541
+ 17 7542
= 7543 1
+ 5 7536
+ 64 7545
+ 17 7541
+ 7027 7547
= 7548 7045
= 7547 1
+ 5 7535
+ 7004 7551
+ 17 7540
+ 7028 7553
= 7554 7052
= 7553 1
+ 5 7534
+ 7006 7557
+ 17 7539
+ 7030 7559
= 7560 7059
+ 17 7066
+ 7033 25
= 7562 7563
spec 2889 7009 2890
spec 7564 7005 7565
refl 7558
law 7567
subst 7561 7557 7446 7566 7568
+ 17 7059
+ 7030 25
= 7570 7571
spec 2889 7006 2890
spec 7572 7534 7573
subst 7556 7558 7447 7569 7574
refl 7552
law 7576
subst 7555 7551 7447 7575 7577
+ 17 7052
+ 7028 25
= 7579 7580
spec 2889 7004 2890
spec 7581 7535 7582
subst 7550 7552 7448 7578 7583
refl 7546
law 7585
subst 7549 7545 7448 7584 7586
+ 17 7045
+ 7027 25
= 7588 7589
spec 2889 64 2890
spec 7590 7536 7591
subst 7544 7546 7449 7587 7592
+ 7005 7528
+ 5 7594
+ 7029 7531
+ 17 7596
= 7597 25
= 7596 1
+ 7005 7527
+ 64 7600
+ 7029 7530
+ 7027 7602
= 7603 7045
= 7602 1
+ 7005 7196
+ 7004 7606
+ 7029 7198
+ 7028 7608
= 7609 7052
= 7608 1
+ 7005 7009
+ 7006 7612
+ 7029 7033
+ 7030 7614
= 7615 7059
spec 7085 7009 7086
refl 7613
law 7618
subst 7616 7612 7534 7617 7619
+ 7029 7059
+ 7030 7083
= 7621 7622
+ 6214 8
+ 6214 1
+ 5 7625
= 7624 7626
all 7627
spec 34 7005 963
spec 7628 7006 7629
spec 7623 7009 7630
subst 7611 7613 7535 7620 7631
refl 7607
law 7633
subst 7610 7606 7535 7632 7634
+ 7029 7052
+ 7028 7083
= 7636 7637
spec 7628 7004 7629
spec 7638 7196 7639
subst 7605 7607 7536 7635 7640
refl 7601
law 7642
subst 7604 7600 7536 7641 7643
+ 7029 7045
+ 7027 7083
= 7645 7646
spec 7628 64 7629
spec 7647 7527 7648
subst 7599 7601 7537 7644 7649
refl 7595
law 7651
subst 7598 7594 7537 7650 7652
+ 7451 1
+ 17 7083
= 7654 7655
spec 2825 7005 2826
spec 7656 7528 7657
subst 7533 7595 7538 7653 7658
subst 7533 7538 7449 7593 7659
* 51 7069
* 7519 7069
+ 7661 7662
* 51 7451
* 7523 7451
+ 7664 7665
= 7666 1
+ 7069 7662
+ 7451 7665
= 7669 7654
= 7665 1
+ 7004 7009
+ 7404 7672
+ 7028 7033
+ 7406 7674
= 7675 1
+ 7006 7672
+ 64 7677
+ 7030 7674
+ 7027 7679
= 7680 7045
+ 7030 7052
+ 7028 7059
= 7682 7683
+ 7126 1
+ 5 7685
= 7129 7686
all 7687
spec 34 7006 963
spec 7688 7004 7689
spec 7684 7009 7690
refl 7678
law 7692
subst 7681 7677 7527 7691 7693
spec 7409 7672 7410
subst 7676 7678 7528 7694 7695
* 7518 7069
+ 7414 7697
* 5 7451
* 7522 7451
+ 7699 7700
= 7701 1
+ 7404 7697
+ 7406 7700
= 7704 7407
= 7700 1
* 7518 5
* 7518 7005
+ 7707 7708
* 7522 17
* 7522 7029
+ 7710 7711
= 7712 1
+ 7004 7708
+ 7028 7711
= 7715 7052
= 7711 1
* 112 7005
* 1 7718
* 127 7029
* 5 7720
= 7721 59
= 7720 1
* 348 112
* 6999 127
= 7725 1180
refl 7724
law 7727
subst 7726 348 7005 7423 7728
= 1 7725
* 6999 1
* 127 238
= 7731 7732
all 6889
spec 86 112 963
spec 7734 17 7735
spec 7733 112 7736
subst 7730 7724 7718 7737 7728
subst 7723 7724 7252 7729 7738
subst 7723 7252 7008 7266 7739
refl 7719
law 7741
subst 7722 7718 7008 7740 7742
* 7522 1
* 5 1179
= 7744 7745
spec 85 112 6874
spec 7746 7005 7747
subst 7717 7719 7009 7743 7748
refl 7714
law 7750
subst 7716 7708 7009 7749 7751
+ 1 7711
= 7712 7753
= 7710 1
* 1 148
* 5 146
= 7757 59
refl 7756
law 7759
subst 7758 148 1162 1183 7760
spec 7746 5 7747
subst 7755 7756 7004 7761 7762
refl 7709
law 7764
subst 7754 7707 7004 7763 7765
subst 7713 7714 7672 7752 7766
* 7522 25
+ 7710 7744
= 7768 7769
* 17 364
* 7771 8
* 7771 5
* 7771 1
+ 7773 7774
= 7772 7775
all 7776
spec 74 7518 963
spec 7777 5 7778
spec 7770 7005 7779
subst 7706 7709 7672 7767 7780
refl 7703
law 7782
subst 7705 7697 7672 7781 7783
+ 1 7700
= 7701 7785
refl 7698
law 7787
subst 7786 7414 7404 7419 7788
subst 7702 7703 7673 7784 7789
* 7523 1
+ 59 7744
= 7791 7792
spec 79 7518 6461
spec 7793 7069 7794
subst 7671 7698 7673 7790 7795
subst 7671 7673 7528 7696 7796
refl 7668
law 7798
subst 7670 7662 7528 7797 7799
+ 1 7665
= 7666 7801
= 7664 1
* 51 7005
+ 2915 7804
* 51 7029
+ 2918 7806
= 7807 1
+ 5 7804
+ 17 7806
= 7810 25
spec 56 7005 963
refl 7809
law 7813
subst 7811 7804 7005 7812 7814
+ 1 7806
= 7807 7816
refl 7805
law 7818
subst 7817 2915 5 2931 7819
subst 7808 7809 7069 7815 7820
* 51 25
+ 2918 55
= 7822 7823
* 51 8
+ 2915 55
= 7825 7826
all 7827
spec 74 51 963
spec 7828 5 7829
spec 7824 7005 7830
subst 7803 7805 7069 7821 7831
refl 7663
law 7833
subst 7802 7661 7069 7832 7834
subst 7667 7668 7529 7800 7835
* 7524 1
+ 55 7791
= 7837 7838
spec 2943 7519 2944
spec 7839 7069 7840
subst 7526 7663 7529 7836 7841
subst 7526 7529 7449 7660 7842
* 7520 445
* 7524 7000
= 7845 7837
refl 7844
law 7847
subst 7846 445 7069 7427 7848
* 1 7000
= 7001 7850
= 666 1
+ 7519 51
+ 7523 51
= 7854 1
+ 51 7518
+ 1 7856
+ 5 216
+ 51 8
= 7858 7859
spec 34 1 963
spec 33 51 7861
spec 7860 7518 7862
+ 7518 51
+ 1 7864
+ 7522 51
+ 5 7866
= 7867 8
+ 7522 1
+ 1 7522
= 7869 7870
spec 15 7518 963
spec 7871 51 7872
refl 7865
law 7874
subst 7868 7864 7856 7873 7875
+ 7523 1
+ 5 7869
= 7877 7878
spec 22 7518 2836
spec 7879 51 7880
subst 7855 7865 7857 7876 7881
subst 7855 7857 7520 7863 7882
s 7519
= 1 7854
+ 7519 0
s 7886
+ 7523 0
s 7888
= 7889 193
add0 7519
law 7891
refl 7887
law 7893
subst 7890 7886 7519 7892 7894
addS 7519 0
law 7896
subst 7855 7887 7884 7895 7897
refl 7853
law 7899
subst 7885 7853 7884 7898 7900
= 666 193
= 568 1
* 7171 1
* 6530 5
= 7905 1
+ 55 238
+ 2915 7227
= 7908 1
+ 1 238
+ 5 7227
= 7911 8
spec 1181 1 1182
refl 7910
law 7914
subst 7912 238 7518 7913 7915
+ 1 7227
= 7908 7917
refl 7907
law 7919
subst 7918 55 1 6934 7920
subst 7909 7910 7519 7916 7921
* 6530 1
+ 55 1179
= 7923 7924
spec 2943 112 2944
spec 7925 1 7926
subst 7906 7907 7519 7922 7927
= 568 64
refl 288
law 7930
subst 7929 283 7171 7397 7931
subst 7903 7904 7519 7928 7932
refl 444
law 7934
subst 7902 288 7519 7933 7935
subst 7852 7884 7853 7901 7936
subst 7852 7853 7520 7883 7937
refl 446
law 7939
subst 7851 444 7520 7938 7940
subst 7517 7844 7521 7849 7941
subst 7517 7521 7449 7843 7942
refl 447
law 7944
subst 7516 446 7449 7943 7945
subst 7003 7450 7015 7515 7946
subst 7003 7015 451 7445 7947
gen 7948
gen 7949
gen 7950
gen 7951
mp 456 6998 7952
intro 7953
imp 423 5731
all 7955
imp 7956 89
all 7957
imp 7958 89
imp 204 7959
all 7960
spec 7960 1 963
spec 92 1 963
mp 92 7962 7963
intro 7964
imp 287 5731
all 7966
imp 7967 89
all 7968
imp 7969 89
imp 379 7970
imp 7960 7971
all 7972
= 7 0
imp 7974 89
all 7975
imp 7976 89
imp 7977 434
all 7978
imp 7979 89
all 7980
imp 7981 89
imp 97 7982
ind 7960
* 6 112
s 7985
* 7986 1
* 303 0
s 7988
= 7987 7989
imp 7990 89
all 7991
imp 7992 89
imp 7977 7993
all 7994
spec 7980 0 963
spec 181 1 963
imp 97 186
imp 4266 7998
= 665 17
imp 8000 89
all 8001
imp 8002 89
imp 108 4306
imp 8003 8004
all 8005
spec 125 193 963
spec 8006 0 8007
spec 7999 1 8008
mp 7977 8009 963
spec 97 1 963
mp 97 8010 8011
mp 180 7997 8012
intro 8013
dne 8014
intro 8015
gen 8016
mp 7995 7996 8017
intro 8018
intro 8019
mp 7983 7984 8020
spec 4915 5 4916
mp 102 8022 4918
mp 379 8023 963
mp 204 963 8024
= 7 561
imp 8026 89
all 8027
imp 8028 89
* 796 17
s 8030
= 5741 8031
imp 8032 89
all 8033
imp 8034 89
imp 8029 8035
all 8036
imp 8037 89
all 8038
imp 8039 89
* 384 5
= 8041 5955
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
= 169 112
imp 8048 89
all 8049
imp 8050 89
= 113 112
imp 8052 89
all 8053
imp 8054 89
* 514 5
= 8056 5966
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 5722 8063
imp 5894 8064
imp 4420 8065
imp 4413 8066
imp 971 4467
imp 229 8068
all 8069
* 685 5
s 5998
= 8071 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 379 8079
imp 4556 8080
imp 8070 8081
imp 4463 8082
all 8083
= 216 519
imp 8085 89
all 8086
imp 8087 89
= 59 690
imp 8089 89
all 8090
imp 8091 89
imp 363 8092
imp 229 8093
all 8094
* 3662 5
* 4648 1
s 8097
= 8096 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 379 8105
imp 375 8106
imp 8095 8107
imp 8088 8108
all 8109
all 8110
spec 400 112 963
spec 8111 17 8112
spec 8084 17 8113
spec 8067 5 8114
mp 359 8115 963
mp 371 8116 963
spec 92 17 963
mp 8055 8117 8118
mp 8051 8119 963
= 7 563
imp 8121 89
all 8122
imp 8123 89
* 1019 17
s 8125
= 6132 8126
imp 8127 89
all 8128
imp 8129 89
imp 8124 8130
all 8131
imp 8132 89
all 8133
imp 8134 89
= 7 867
imp 8136 89
all 8137
imp 8138 89
* 4748 1
* 1071 17
s 8141
= 8140 8142
imp 8143 89
all 8144
imp 8145 89
imp 8139 8146
all 8147
imp 8148 89
all 8149
imp 8150 89
* 127 8126
+ 8152 17
* 1019 8153
s 8154
= 6132 8155
imp 8156 89
all 8157
imp 8158 89
imp 8124 8159
all 8160
* 17 5955
+ 8162 1
spec 8149 8163 963
* 3662 1
= 8165 5
imp 8166 89
all 8167
imp 8168 89
s 6206
* 5790 8170
* 112 8170
+ 8172 5
* 796 8173
s 8174
= 1 8155
* 1019 1
s 8177
* 127 8178
+ 8179 1
* 1019 8180
s 8181
* 6106 8178
= 8182 8183
* 1071 1
s 8185
* 5 8186
+ 8187 1
* 1071 8188
s 8189
* 1071 5
s 8191
* 8192 8186
= 8190 8193
all 8194
spec 411 796 963
spec 8195 112 8196
spec 8184 5 8197
refl 8175
law 8199
subst 8176 8175 8171 8198 8200
= 1 127
imp 8202 89
* 6106 8126
= 6132 8204
imp 8205 89
all 8206
imp 8207 89
* 1071 364
s 8209
= 8165 8210
imp 8211 89
all 8212
imp 8213 89
* 8210 5
= 8165 8215
imp 8216 89
all 8217
imp 8218 89
imp 8214 8219
= 6058 17
imp 8221 89
all 8222
imp 8223 89
= 6058 69
imp 8225 89
all 8226
imp 8227 89
imp 8224 8228
all 8229
* 193 512
s 8231
spec 249 8232 963
spec 8230 5790 8233
spec 8220 8170 8234
= 7 364
imp 8236 89
all 8237
imp 8238 89
= 8140 8210
imp 8240 89
all 8241
imp 8242 89
imp 1204 8243
spec 8244 1 963
spec 209 127 5674
spec 252 1 963
spec 251 127 8247
mp 8124 8248 963
mp 3702 8246 8249
mp 8203 8250 963
mp 8239 8245 8251
mp 6136 8235 8252
mp 8208 963 8253
intro 8254
* 1071 112
s 8256
* 8210 8257
= 8140 8258
imp 8259 89
all 8260
imp 8261 89
subst 1620 1 127 963 1732
* 867 690
s 8264
* 8265 1
= 8266 5
imp 8267 89
all 8268
imp 8269 89
* 8170 5790
= 1 8204
* 6106 1
* 1 6106
= 8273 8274
spec 66 5790 963
spec 8275 8170 8276
refl 8171
law 8278
subst 8272 8171 8271 8277 8279
* 563 519
s 8281
* 8282 1
= 8283 8126
imp 8284 89
all 8285
imp 8286 89
= 8266 8257
imp 8288 89
all 8289
imp 8290 89
* 8257 5
= 8266 8292
imp 8293 89
all 8294
imp 8295 89
imp 8291 8296
* 1039 755
s 8298
* 8299 1
= 8300 17
imp 8301 89
all 8302
imp 8303 89
= 8300 69
imp 8305 89
all 8306
imp 8307 89
imp 8304 8308
all 8309
* 561 512
s 8311
spec 249 8312 963
spec 8310 8170 8313
spec 8297 5790 8314
* 8312 17
= 8316 8170
spec 8285 17 963
mp 8317 8318 963
intro 8319
mp 8287 8315 8320
subst 8270 8271 8171 8280 8321
subst 8262 127 1 8263 8322
mp 8208 963 8323
intro 8324
mp 8203 8255 8325
intro 8326
dne 8327
subst 8169 8171 8175 8201 8328
intro 8329
gen 8330
mp 8161 8164 8331
intro 8332
mp 8151 963 8333
intro 8334
gen 8335
mp 8044 963 8336
intro 8337
dne 8338
mp 8135 963 8339
intro 8340
gen 8341
mp 8047 8120 8342
intro 8343
dne 8344
mp 8040 963 8345
intro 8346
gen 8347
mp 7958 8025 8348
intro 8349
dne 8350
intro 8351
intro 8352
gen 8353
mp 7973 8021 8354
mp 7961 7965 8355
intro 8356
intro 8357
gen 8358
gen 8359
mp 443 7954 8360
intro 8361
s 148
* 17 8363
+ 8364 5
* 112 8365
s 8366
= 8367 1
* 17 17
* 5 8369
* 1 8370
+ 2948 7027
+ 8371 8372
+ 51 8373
s 348
* 8375 8363
= 1 8376
= 8376 1
+ 51 7027
+ 51 2948
* 8379 8380
+ 51 7005
+ 51 1162
* 8382 8383
= 8384 1
+ 8371 7027
+ 8380 8386
* 5 7008
+ 8388 7005
+ 8383 8389
= 8390 1
+ 2948 8386
+ 51 8392
+ 1162 8389
+ 51 8394
= 8395 216
+ 8388 1
+ 1162 8397
+ 8388 1167
= 8398 8399
+ 1168 8
+ 5 1169
= 8401 8402
all 8403
spec 34 2948 963
spec 8404 8371 8405
spec 8400 7027 8406
refl 8393
law 8408
subst 8396 8392 8373 8407 8409
+ 8383 1
+ 51 1167
= 8411 8412
+ 2939 1
= 8414 7859
all 8415
spec 23 51 963
spec 8416 2948 8417
spec 8413 8386 8418
subst 8391 8393 8374 8410 8419
* 51 8380
* 7027 8380
+ 8421 8422
* 51 8383
* 7005 8383
+ 8424 8425
= 8426 1
+ 8380 8422
+ 8383 8425
= 8429 8411
= 8425 1
+ 7027 8371
+ 7005 1
+ 1 7005
= 8433 8434
spec 15 7027 963
spec 8435 8371 8436
* 7027 2948
+ 7324 8438
* 7005 51
* 7005 1162
+ 8440 8441
= 8442 1
+ 7027 8438
+ 7005 8441
= 8445 8433
= 8441 1
* 1 8369
* 5 8448
* 5 7007
* 17 8450
= 8451 1
* 64 8369
spec 7333 8369 7334
* 59 8369
* 69 7007
* 1 7007
= 8456 8457
= 70 2948
spec 66 5 963
spec 8459 1 8460
refl 8455
law 8462
subst 8458 59 64 8461 8463
= 1 8456
* 148 1
* 112 59
= 8466 8467
all 8468
spec 86 5 963
spec 8469 1 8470
spec 84 8369 8471
subst 8465 8455 8449 8472 8463
subst 8452 8455 8453 8464 8473
subst 8452 8453 8371 8454 8474
* 17 2948
* 5 8476
* 112 1162
* 17 8478
= 8479 70
= 8478 1
* 2948 17
* 1162 1
* 5 238
= 8483 8484
spec 85 17 6874
spec 8485 17 8486
* 70 17
* 148 112
= 8489 7518
= 238 7518
spec 66 17 963
spec 8491 1 8492
refl 8488
law 8494
subst 8490 70 2948 8493 8495
= 1 8489
spec 7263 1 7264
spec 8468 17 8498
subst 8497 8488 8476 8499 8495
subst 8481 8488 8482 8496 8500
subst 8481 8482 8448 8487 8501
refl 8477
law 8503
subst 8480 8476 8448 8502 8504
* 17 238
= 7351 8506
spec 8469 17 8470
spec 8507 2948 8508
subst 8447 8477 8449 8505 8509
subst 8447 8449 8371 8475 8510
refl 8444
law 8512
subst 8446 8438 8371 8511 8513
+ 1 8441
= 8442 8515
spec 53 7027 963
refl 8439
law 8518
subst 8516 7324 7027 8517 8519
subst 8443 8444 8432 8514 8520
* 7005 216
+ 8440 7351
= 8522 8523
* 7029 8
* 7029 5
+ 8526 7257
= 8525 8527
all 8528
spec 74 7027 963
spec 8529 51 8530
spec 8524 2948 8531
subst 8431 8439 8432 8521 8532
subst 8431 8432 8386 8437 8533
refl 8428
law 8535
subst 8430 8422 8386 8534 8536
+ 1 8425
= 8426 8538
= 8424 1
* 51 51
* 51 2948
+ 8541 8542
* 51 1162
+ 8541 8544
= 8545 1
+ 51 8542
+ 51 8544
= 8548 216
spec 56 2948 963
refl 8547
law 8551
subst 8549 8542 2948 8550 8552
+ 1 8544
= 8545 8554
spec 56 51 963
refl 8543
law 8557
subst 8555 8541 51 8556 8558
subst 8546 8547 8380 8553 8559
* 51 216
+ 8541 55
= 8561 8562
spec 7828 51 7829
spec 8563 2948 8564
subst 8540 8543 8380 8560 8565
refl 8423
law 8567
subst 8539 8421 8380 8566 8568
subst 8427 8428 8387 8537 8569
* 8382 1
+ 55 7351
= 8571 8572
spec 2943 7027 2944
spec 8573 8380 8574
subst 8385 8423 8387 8570 8575
subst 8385 8387 8374 8420 8576
* 8379 402
* 8382 8363
= 8579 8571
= 8363 1
+ 2948 51
= 1167 1163
spec 15 2948 963
spec 8583 51 8584
s 2948
+ 1162 51
= 1 8587
= 8587 1
+ 2948 0
s 8590
+ 1162 0
s 8592
= 8593 193
add0 2948
law 8595
refl 8591
law 8597
subst 8594 8590 2948 8596 8598
addS 2948 0
law 8600
subst 8589 8591 8586 8599 8601
refl 8582
law 8603
subst 8588 8582 8586 8602 8604
= 8363 193
refl 402
law 8607
subst 8606 70 2948 8493 8608
subst 8581 8586 8582 8605 8609
subst 8581 8582 8380 8585 8610
refl 8578
law 8612
subst 8580 402 8380 8611 8613
* 1 8363
= 8376 8615
= 8375 1
+ 7027 51
spec 8435 51 8436
s 7027
+ 7005 51
= 1 8621
= 8621 1
+ 7027 0
s 8624
+ 7005 0
s 8626
= 8627 193
add0 7027
law 8629
refl 8625
law 8631
subst 8628 8624 7027 8630 8632
addS 7027 0
law 8634
subst 8623 8625 8620 8633 8635
refl 8618
law 8637
subst 8622 8618 8620 8636 8638
= 8375 193
spec 8491 5 8492
refl 407
law 8642
subst 8640 69 7027 8641 8643
subst 8617 8620 8618 8639 8644
subst 8617 8618 8379 8619 8645
refl 408
law 8647
subst 8616 407 8379 8646 8648
subst 8378 8578 8381 8614 8649
subst 8378 8381 8374 8577 8650
subst 8377 408 8374 8651 8648
+ 8373 51
+ 1162 7005
+ 8388 8654
+ 8655 51
= 8656 1
+ 51 8372
+ 8371 8658
+ 8388 216
+ 51 8397
= 8660 8661
* 17 7032
+ 8663 8
+ 8663 1
+ 5 8665
= 8664 8666
all 8667
spec 34 8371 963
spec 8668 51 8669
spec 8662 8372 8670
+ 8372 51
+ 8371 8672
+ 8654 51
+ 8388 8674
= 8675 8397
= 8674 1
+ 2948 8379
+ 1162 216
= 8679 8412
spec 8404 51 8405
spec 8680 7027 8681
+ 2948 8618
+ 1162 8621
= 8684 1167
refl 8683
law 8686
subst 8685 8618 8379 8619 8687
+ 8654 1
+ 1162 8433
= 8689 8690
+ 1168 5
+ 8692 1
= 8693 8401
all 8694
spec 23 2948 963
spec 8695 7027 8696
spec 8691 51 8697
subst 8677 8683 8678 8688 8698
subst 8677 8678 8658 8682 8699
refl 8673
law 8701
subst 8676 8672 8658 8700 8702
+ 8655 1
+ 8388 8689
= 8704 8705
+ 8663 5
+ 8707 1
= 8708 8664
all 8709
spec 23 8371 963
spec 8710 8372 8711
spec 8706 51 8712
subst 8657 8673 8659 8703 8713
subst 8657 8659 8374 8671 8714
s 8373
= 1 8656
+ 8373 0
s 8718
+ 8655 0
s 8720
= 8721 193
add0 8373
law 8723
refl 8719
law 8725
subst 8722 8718 8373 8724 8726
addS 8373 0
law 8728
subst 8657 8719 8716 8727 8729
refl 8653
law 8731
subst 8717 8653 8716 8730 8732
= 8367 193
= 8366 1
* 1 7027
+ 8736 5
+ 1 8737
* 17 8738
* 5 7005
+ 8740 17
+ 5 8741
* 112 8742
= 8743 1
* 17 8737
+ 70 8745
* 112 8741
+ 148 8747
= 8748 1
+ 2948 8745
+ 1162 8747
= 8751 1167
= 8747 1
* 17 8736
+ 8754 69
* 112 8740
+ 8756 348
= 8757 1
+ 8371 69
+ 8388 348
= 8760 8397
refl 8759
law 8762
subst 8761 69 7027 8641 8763
+ 1 348
= 8757 8765
= 8756 1
* 17 7027
* 1 8768
* 5 7718
= 8770 59
= 7718 1
* 7027 17
spec 8507 17 8508
* 69 17
= 7724 7518
refl 8775
law 8777
subst 8776 69 7027 8641 8778
= 1 7724
* 348 1
* 112 70
= 8781 8782
spec 7263 5 7264
spec 8783 17 8784
subst 8780 8775 8768 8785 8778
subst 8772 8775 8773 8779 8786
subst 8772 8773 8370 8774 8787
refl 8769
law 8789
subst 8771 8768 8370 8788 8790
* 2948 7027
spec 8485 7027 8486
* 70 7027
* 148 7005
= 8795 7006
refl 8794
law 8797
subst 8796 70 2948 8493 8798
= 1 8795
spec 8468 7027 8498
subst 8800 8794 8754 8801 8798
subst 8767 8794 8792 8799 8802
subst 8767 8792 8769 8793 8803
subst 8767 8769 8371 8791 8804
refl 8755
law 8806
subst 8766 8754 8371 8805 8807
subst 8758 8759 8386 8764 8808
+ 8740 1
* 112 8810
+ 8756 238
= 8811 8812
spec 7230 8736 7231
spec 8813 5 8814
subst 8753 8755 8386 8809 8815
refl 8750
law 8817
subst 8752 8745 8386 8816 8818
+ 1 8747
= 8748 8820
refl 8746
law 8822
subst 8821 70 2948 8493 8823
subst 8749 8750 8392 8819 8824
spec 7230 1 7231
spec 6397 8737 8826
subst 8744 8746 8392 8825 8827
subst 8744 8392 8373 8407 8828
= 8366 238
= 8365 1
+ 8737 1
+ 8741 5
= 8833 1
+ 8736 13
+ 8740 8
+ 5 8810
= 8836 8837
* 17 7029
+ 8839 8
+ 8839 1
+ 5 8841
= 8840 8842
all 8843
spec 34 8736 963
spec 8844 1 8845
spec 8838 5 8846
+ 8736 8
+ 8740 18
= 8849 8810
refl 8848
law 8851
subst 8850 8 13 6590 8852
+ 8741 1
+ 8740 25
= 8854 8855
+ 8839 5
+ 8857 1
= 8858 8840
all 8859
spec 23 8736 963
spec 8860 5 8861
spec 8856 1 8862
subst 8834 8848 8835 8853 8863
subst 8834 8835 8738 8847 8864
= 8365 13
= 8364 1
* 5 8380
* 17 8383
= 8869 1
+ 5 8736
spec 5700 8736 5701
* 5 2948
+ 6381 8873
* 17 1162
+ 6384 8875
= 8876 1
+ 5 8873
+ 17 8875
= 8879 25
= 8875 1
* 64 17
spec 7333 17 7334
* 59 17
* 69 112
= 8885 7518
refl 8884
law 8887
subst 8886 59 64 8461 8888
= 1 8885
spec 84 17 8471
subst 8890 8884 8873 8891 8888
subst 8881 8884 8882 8889 8892
subst 8881 8882 8736 8883 8893
refl 8878
law 8895
subst 8880 8873 8736 8894 8896
+ 1 8875
= 8876 8898
refl 8874
law 8900
subst 8899 6381 5 6407 8901
subst 8877 8878 8871 8897 8902
spec 6414 2948 6415
subst 8870 8874 8871 8903 8904
subst 8870 8871 8737 8872 8905
= 8364 70
refl 403
law 8908
subst 8907 402 8380 8611 8909
subst 8867 8868 8737 8906 8910
refl 404
law 8912
subst 8866 403 8737 8911 8913
subst 8831 8832 8738 8865 8914
refl 405
law 8916
subst 8830 404 8738 8915 8917
subst 8735 8739 8373 8829 8918
refl 406
law 8920
subst 8734 405 8373 8919 8921
subst 8368 8716 8653 8733 8922
subst 8368 8653 8374 8715 8923
subst 8368 8374 408 8652 8924
gen 8925
gen 8926
gen 8927
mp 412 8362 8928
intro 8929
* 4079 5
* 8312 1
s 8932
= 8931 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
= 58 364
imp 8941 89
all 8942
spec 4419 193 963
spec 220 1 963
mp 220 8944 8945
= 113 127
imp 8947 89
all 8948
imp 8949 89
imp 635 186
imp 4228 8951
spec 8006 17 8007
spec 8952 112 8953
+ 193 5
= 8955 17
spec 421 5 963
+ 6 17
= 8958 1
+ 51 13
+ 168 5
= 1 8961
= 8961 1
+ 51 17
+ 8964 5
= 8965 1
+ 51 18
= 8967 216
refl 7859
law 8969
subst 8968 8 13 6590 8970
+ 8964 1
+ 51 25
= 8972 8973
spec 8416 5 8417
spec 8974 1 8975
subst 8966 7859 8960 8971 8976
= 8961 13
= 168 1
+ 5 51
spec 5700 51 5701
+ 17 51
= 1 8982
= 8982 1
+ 5 0
s 8985
+ 17 0
s 8987
= 8988 193
add0 5
law 8990
refl 8986
law 8992
subst 8989 8985 5 8991 8993
addS 5 0
law 8995
subst 8984 8986 6 8994 8996
refl 8980
law 8998
subst 8983 8980 6 8997 8999
subst 8979 8980 2939 8981 9000
refl 7
law 9002
subst 8978 6 2939 9001 9003
subst 8963 8414 8960 8977 9004
subst 8962 7 8960 9005 9003
+ 216 5
spec 8416 1 8417
spec 8415 5 9008
= 8958 42
= 6 1
+ 1 51
spec 15 1 963
spec 14 51 9013
= 1 8980
= 8980 1
s 1331
= 8986 193
add0 1
law 9019
refl 9017
law 9021
subst 9018 1331 1 9020 9022
addS 1 0
law 9024
subst 9016 9017 193 9023 9025
refl 9012
law 9027
subst 9015 9012 193 9026 9028
subst 9011 9012 216 9014 9029
refl 8955
law 9031
subst 9010 193 216 9030 9032
subst 8959 9007 8960 9009 9033
subst 8959 8960 7 9006 9034
subst 8959 7 17 963 9035
mp 8956 8957 9036
intro 9037
mp 423 8954 9038
mp 8950 9039 963
mp 5722 8946 9040
* 4582 5
s 8283
= 9042 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
* 4079 1
* 4078 4078
* 4078 9052
s 9053
= 9051 9054
imp 9055 89
all 9056
= 216 4078
imp 9058 89
all 9059
imp 9060 89
spec 346 380 963
= 216 568
imp 9063 89
all 9064
imp 9065 89
imp 229 9066
imp 5902 9067
spec 236 168 963
spec 9068 364 9069
mp 5898 9070 5933
mp 4463 9071 963
mp 9061 9062 9072
* 766 5
s 8266
= 9074 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
* 561 17
* 561 4581
* 9083 9084
+ 9085 5
* 4582 9086
= 9087 9043
imp 9088 89
all 9089
imp 9090 89
* 283 5
* 283 4078
* 9092 9093
+ 9094 1
spec 9080 9095 963
* 4079 9095
* 8312 9094
s 9098
= 9097 9099
spec 9089 9094 963
= 9087 1
* 4079 9094
+ 9103 9051
* 4582 9085
+ 9105 9042
= 9106 1
+ 9103 9054
* 4581 4581
* 4581 9109
s 9110
+ 9105 9111
= 9112 1
* 513 9094
s 9114
+ 9103 9115
* 4471 9085
s 9117
+ 9105 9118
= 9119 1
+ 4079 513
* 9121 9094
s 9122
+ 4582 4471
* 9124 9085
s 9125
* 1 9085
s 9127
= 9126 9128
= 1 8282
= 8282 1
+ 283 168
* 9132 512
s 9133
+ 561 283
* 9135 519
s 9136
= 9137 1
+ 4078 513
s 9139
= 1 9124
+ 4582 1
+ 4581 1
s 9143
= 9142 9144
spec 11 4078 963
spec 9145 513 9146
refl 9121
law 9148
subst 9141 9121 9140 9147 9149
= 9137 193
* 9135 1
+ 571 288
= 9152 9153
+ 563 5
* 9155 1
+ 5138 59
= 9156 9157
all 9158
spec 80 283 963
spec 9159 168 9160
spec 9154 512 9161
refl 9134
law 9163
subst 9151 9133 9139 9162 9164
subst 9138 9140 9121 9150 9165
* 1 519
s 9167
= 8282 9168
+ 283 17
s 9170
= 1 9135
addS 283 17
law 9173
refl 9132
law 9175
subst 9172 9132 9171 9174 9176
= 563 193
+ 561 112
= 1 9179
refl 9170
law 9181
subst 9180 9170 127 963 9182
refl 561
law 9184
subst 9178 127 9170 9183 9185
subst 6554 9171 9132 9177 9186
refl 8312
law 9188
subst 9169 561 9132 9187 9189
subst 9131 9134 9121 9166 9190
subst 9130 8312 9121 9191 9189
refl 9123
law 9193
subst 9129 9121 8312 9192 9194
+ 9103 9114
s 9196
+ 9105 9117
s 9198
= 9199 193
= 1 9125
* 9124 1
* 4582 1
* 4471 1
+ 9203 9204
= 9202 9205
+ 766 5
* 9207 1
* 766 1
+ 9209 59
= 9208 9210
all 9211
spec 80 4079 963
spec 9212 513 9213
spec 9206 9094 9214
refl 9122
law 9216
subst 9201 9122 9196 9215 9217
refl 9197
law 9219
subst 9200 9196 9122 9218 9220
addS 9103 9114
law 9222
subst 9120 9197 9123 9221 9223
subst 9120 9123 9099 9195 9224
+ 9105 193
= 9112 9226
= 1 9117
= 9117 1
* 168 9092
* 512 9093
* 9230 9231
* 519 9084
* 1 9233
= 9234 9110
* 283 9083
= 1 9236
= 9236 1
* 168 5
* 283 9239
* 283 17
* 561 9241
= 9242 571
refl 9240
law 9244
subst 9243 9239 512 963 9245
+ 8740 1162
+ 7027 9247
+ 5 9248
= 1 9242
= 9242 1
+ 5 7027
* 7171 9252
* 6530 7010
= 9254 1
+ 9252 9247
+ 7010 1
+ 17 8433
= 9257 9258
spec 2825 7027 2826
spec 9259 9247 9260
* 51 9252
* 112 9252
+ 9262 9263
* 51 7010
* 127 7010
+ 9265 9266
= 9267 1
+ 9252 9263
+ 7010 9266
= 9270 9257
= 9266 1
+ 1162 8740
spec 1171 8740 1172
* 112 7027
+ 148 9275
* 127 7005
+ 146 9277
= 9278 1
+ 1162 9275
+ 1168 9277
= 9281 1169
= 9277 1
* 5 348
* 17 6999
= 9285 70
refl 9284
law 9287
subst 9286 348 7005 7423 9288
* 1162 17
* 1168 1
* 17 1179
= 9291 9292
spec 8469 112 8470
spec 9293 17 9294
* 148 17
* 146 112
= 9297 7518
refl 9296
law 9299
subst 9298 148 1162 1183 9300
= 1 9297
* 146 1
* 127 70
= 9303 9304
spec 7734 5 7735
spec 9305 17 9306
subst 9302 9296 9275 9307 9300
subst 9283 9296 9290 9301 9308
subst 9283 9290 9284 9295 9309
subst 9283 9284 8740 9289 9310
refl 9280
law 9312
subst 9282 9275 8740 9311 9313
+ 1 9277
= 9278 9315
refl 9276
law 9317
subst 9316 148 1162 1183 9318
subst 9279 9280 9273 9314 9319
* 127 25
+ 146 1179
= 9321 9322
* 364 8
+ 1085 6545
= 9324 9325
all 9326
spec 74 112 963
spec 9327 5 9328
spec 9323 7027 9329
subst 9272 9276 9273 9320 9330
subst 9272 9273 9247 9274 9331
refl 9269
law 9333
subst 9271 9263 9247 9332 9334
+ 1 9266
= 9267 9336
= 9265 1
* 51 7027
+ 2915 9339
+ 2918 7804
= 9341 1
+ 5 9339
+ 17 7804
= 9344 25
spec 56 7027 963
refl 9343
law 9347
subst 9345 9339 7027 9346 9348
+ 1 7804
= 9341 9350
refl 9340
law 9352
subst 9351 2915 5 2931 9353
subst 9342 9343 9252 9349 9354
spec 7824 7027 7830
subst 9338 9340 9252 9355 9356
refl 9264
law 9358
subst 9337 9262 9252 9357 9359
subst 9268 9269 9256 9335 9360
spec 7925 9252 7926
subst 9255 9264 9256 9361 9362
subst 9255 9256 9249 9261 9363
* 7171 9239
* 6530 9241
= 9366 7923
= 9241 1
* 8964 5
* 7171 17
= 9370 1
+ 2915 69
+ 2918 348
= 9373 1
+ 5 69
+ 17 348
= 9376 25
refl 9375
law 9378
subst 9377 69 7027 8641 9379
= 9373 8765
refl 9372
law 9382
subst 9381 2915 5 2931 9383
subst 9374 9375 9252 9380 9384
= 7904 7907
spec 2943 17 2944
spec 9386 5 9387
subst 9371 9372 9252 9385 9388
= 9241 2948
= 283 1
spec 3058 51 3059
= 1 7379
= 7379 1
= 7384 193
add0 17
law 9396
refl 8988
law 9398
subst 9395 8987 17 9397 9399
addS 17 0
law 9401
subst 9394 8988 168 9400 9402
refl 8982
law 9404
subst 9393 8982 168 9403 9405
subst 9391 8982 8964 9392 9406
refl 9239
law 9408
subst 9390 168 8964 9407 9409
subst 9368 9369 9252 9389 9410
refl 9365
law 9412
subst 9367 9239 9252 9411 9413
* 1 9241
= 9242 9415
subst 9416 283 7171 7397 9245
subst 9251 9365 9253 9414 9417
subst 9251 9253 9249 9364 9418
subst 9250 9240 9249 9419 9245
+ 5 1162
* 8964 9421
+ 17 1168
* 7171 9423
= 9424 1
+ 7027 8740
+ 9421 9426
+ 7005 8839
+ 9423 9428
= 9429 1
+ 1162 9426
+ 5 9431
+ 1168 9428
+ 17 9433
= 9434 25
= 9433 1
+ 7027 9273
+ 1168 8839
+ 7005 9438
= 9439 8433
refl 9437
law 9441
subst 9440 9273 9247 9274 9442
+ 1168 8433
+ 7005 1169
= 9444 9445
+ 7142 8
+ 7142 1
+ 5 9448
= 9447 9449
all 9450
spec 34 1162 963
spec 9451 7027 9452
spec 9446 8740 9453
subst 9436 9437 9248 9443 9454
refl 9432
law 9456
subst 9435 9431 9248 9455 9457
+ 9423 1
+ 17 1169
= 9459 9460
spec 2825 1162 2826
spec 9461 9426 9462
subst 9430 9432 9249 9458 9463
* 51 9421
* 17 9421
+ 9465 9466
* 51 9423
* 112 9423
+ 9468 9469
= 9470 1
+ 9421 9466
+ 9423 9469
= 9473 9459
= 9469 1
+ 69 8875
* 112 1168
+ 348 9477
= 9478 1
+ 7027 8875
+ 7005 9477
= 9481 8433
= 9477 1
* 7027 112
spec 8507 112 8508
* 348 127
= 9486 1180
refl 8885
law 9488
subst 9487 69 7027 8641 9489
= 1 9486
spec 8783 112 8784
subst 9491 8885 8875 9492 9489
subst 9483 8885 9484 9490 9493
subst 9483 9484 8740 9485 9494
refl 9480
law 9496
subst 9482 8875 8740 9495 9497
+ 1 9477
= 9478 9499
refl 9476
law 9501
subst 9500 69 7027 8641 9502
subst 9479 9480 9426 9498 9503
* 112 25
+ 348 238
= 9505 9506
spec 7230 5 7231
spec 9507 1162 9508
subst 9475 9476 9426 9504 9509
refl 9472
law 9511
subst 9474 9466 9426 9510 9512
+ 1 9469
= 9470 9514
= 9468 1
+ 2915 8544
* 51 1168
+ 2918 9518
= 9519 1
+ 5 8544
+ 17 9518
= 9522 25
spec 56 1162 963
refl 9521
law 9525
subst 9523 8544 1162 9524 9526
+ 1 9518
= 9519 9528
refl 9517
law 9530
subst 9529 2915 5 2931 9531
subst 9520 9521 9421 9527 9532
spec 7824 1162 7830
subst 9516 9517 9421 9533 9534
refl 9467
law 9536
subst 9515 9465 9421 9535 9537
subst 9471 9472 9427 9513 9538
spec 9386 9421 9387
subst 9425 9467 9427 9539 9540
subst 9425 9427 9249 9464 9541
* 8964 9092
* 7171 9083
= 9544 7904
= 9083 1
* 7171 5
* 6530 17
= 9548 1
+ 2915 148
+ 2918 146
= 9551 1
+ 5 148
+ 17 146
= 9554 25
refl 9553
law 9556
subst 9555 148 1162 1183 9557
+ 1 146
= 9551 9559
refl 9550
law 9561
subst 9560 2915 5 2931 9562
subst 9552 9553 9421 9558 9563
spec 7925 5 7926
subst 9549 9550 9421 9564 9565
= 9083 2948
refl 9092
law 9568
subst 9567 283 7171 7397 9569
subst 9546 9547 9421 9566 9570
refl 9543
law 9572
subst 9545 9092 9421 9571 9573
* 1 9083
= 9236 9575
refl 9230
law 9577
subst 9576 168 8964 9407 9578
subst 9238 9543 9422 9574 9579
subst 9238 9422 9249 9542 9580
subst 9238 9249 9240 9420 9581
subst 9238 9240 4078 9246 9582
subst 9237 9230 4078 9583 9578
* 4581 1
= 9585 9110
= 1 9233
= 9233 1
* 512 283
* 9589 4078
* 519 561
* 9591 4581
* 1 4581
= 9592 9593
= 1484 9167
spec 66 512 963
spec 9595 283 9596
refl 9590
law 9598
subst 9594 9589 4078 9597 9599
= 1 9592
* 9591 1
* 519 571
= 9602 9603
* 690 5
* 9605 1
* 690 59
= 9606 9607
all 9608
spec 86 512 963
spec 9609 283 9610
spec 9604 4078 9611
subst 9601 9590 9231 9612 9599
subst 9588 9590 9052 9600 9613
refl 9231
law 9615
subst 9587 9231 9052 9614 9616
refl 9053
law 9618
subst 9586 9052 9231 9617 9619
subst 9235 4078 9230 9584 9620
* 9083 1
* 4471 9622
* 9236 1484
= 9623 9624
* 6015 59
* 690 1
* 568 9627
= 9626 9628
all 9629
* 5135 59
* 3642 70
= 9631 9632
all 9633
all 9634
spec 354 168 963
spec 9635 512 9636
spec 9630 9092 9637
spec 9625 9093 9638
subst 9229 9232 9053 9621 9639
refl 9114
law 9641
subst 9228 9114 9053 9640 9642
refl 9108
law 9644
subst 9227 9053 9114 9643 9645
subst 9113 9116 9099 9225 9646
+ 9105 1
= 9106 9648
refl 9104
law 9650
subst 9649 9051 9054 963 9651
subst 9107 9108 9099 9647 9652
+ 9085 1
* 4582 9654
+ 9105 9203
= 9655 9656
* 766 8
+ 9074 9209
= 9658 9659
all 9660
spec 74 4079 963
spec 9661 9094 9662
spec 9657 1 9663
subst 9102 9104 9099 9653 9664
mp 9100 9101 9665
intro 9666
mp 9091 9096 9667
intro 9668
mp 9082 963 9669
intro 9670
gen 9671
mp 9057 9073 9672
intro 9673
dne 9674
mp 9050 963 9675
intro 9676
gen 9677
mp 8943 9041 9678
intro 9679
dne 9680
mp 8940 963 9681
intro 9682
gen 9683
mp 378 963 9684
intro 9685
dne 9686
intro 9687
intro 9688
intro 9689
intro 9690
gen 9691
gen 9692
gen 9693
gen 9694
mp 401 8930 9695
intro 9696
* 6999 69
= 9698 1
* 112 83
* 112 69
* 127 9701
= 9702 1
* 112 7332
* 146 148
= 1 9705
spec 9305 70 9306
refl 350
law 9708
subst 9706 350 9704 9707 9709
= 9702 1179
= 9701 1
* 17 148
= 1 9713
= 9713 1
= 9713 70
refl 7332
law 9717
subst 9716 70 2948 8493 9718
subst 9715 8873 8736 8894 9719
subst 9714 7332 8736 9720 9718
* 17 64
= 9275 1
* 1 69
= 9284 59
refl 9724
law 9726
subst 9725 69 7027 8641 9727
* 2948 5
spec 8485 5 8486
* 70 5
= 9296 2948
refl 9731
law 9733
subst 9732 70 2948 8493 9734
= 1 9296
spec 8468 5 8498
subst 9736 9731 9722 9737 9734
subst 9723 9731 9729 9735 9738
subst 9723 9729 9724 9730 9739
subst 9723 9724 8736 9728 9740
= 9701 238
refl 83
law 9743
subst 9742 59 64 8461 9744
subst 9712 9722 8736 9741 9745
subst 9712 8736 7332 9721 9746
refl 9700
law 9748
subst 9711 83 7332 9747 9749
subst 9703 9704 350 9710 9750
spec 7733 59 7736
subst 9699 9700 350 9751 9752
gen 9753
gen 9754
gen 9755
gen 9756
mp 355 9697 9757
intro 9758
spec 337 1 963
mp 229 9760 963
* 168 1
* 17 8369
s 9763
= 9762 9764
imp 9765 89
all 9766
imp 9767 89
s 59
* 6 9769
= 9770 341
spec 9766 9769 963
s 64
* 193 9773
* 1 1
* 1 9775
s 9776
= 9774 9777
subst 1488 5 193 963 1616
s 6
* 6 5
s 9781
* 9780 9782
= 9783 1
+ 9775 9776
+ 9775 9785
+ 9775 9786
+ 1 9787
+ 1 9788
+ 1 9789
+ 51 9790
+ 51 9791
* 193 193
* 193 9793
s 9794
* 6 6
* 6 9796
s 9797
= 1 9798
= 9798 1
+ 9791 51
+ 339 340
+ 339 9802
+ 339 9803
+ 5 9804
+ 5 9805
+ 5 9806
+ 51 9807
+ 9808 51
= 9809 1
+ 9790 51
+ 51 9811
+ 9807 51
+ 51 9813
= 9814 216
= 9813 1
+ 51 9789
+ 1 9817
spec 7860 9789 7862
+ 9789 51
+ 1 9820
+ 9806 51
+ 5 9822
= 9823 8
= 9822 1
+ 51 9788
+ 1 9826
spec 7860 9788 7862
+ 9788 51
+ 1 9829
+ 9805 51
+ 5 9831
= 9832 8
= 9831 1
+ 51 9787
+ 1 9835
spec 7860 9787 7862
+ 9787 51
+ 1 9838
+ 9804 51
+ 5 9840
= 9841 8
= 9840 1
+ 51 9786
+ 9775 9844
+ 339 216
+ 339 1
+ 51 9847
= 9846 9848
+ 8369 8
+ 8369 1
+ 5 9851
= 9850 9852
all 9853
spec 34 9775 963
spec 9854 51 9855
spec 9849 9786 9856
+ 9786 51
+ 9775 9858
+ 9803 51
+ 339 9860
= 9861 9847
= 9860 1
+ 51 9785
+ 9775 9864
spec 9849 9785 9856
+ 9785 51
+ 9775 9867
+ 9802 51
+ 339 9869
= 9870 9847
= 9869 1
+ 51 9776
+ 9775 9873
spec 9849 9776 9856
+ 9776 51
+ 9775 9876
+ 340 51
+ 339 9878
= 9879 9847
+ 340 1
+ 1 340
= 9881 9882
spec 15 9776 963
spec 9883 51 9884
refl 9877
law 9886
subst 9880 9876 9873 9885 9887
+ 9802 1
+ 339 9881
= 9889 9890
+ 8369 5
+ 9892 1
= 9893 9850
all 9894
spec 23 9775 963
spec 9895 9776 9896
spec 9891 51 9897
subst 9872 9877 9874 9888 9898
subst 9872 9874 9864 9875 9899
refl 9868
law 9901
subst 9871 9867 9864 9900 9902
+ 9803 1
+ 339 9889
= 9904 9905
spec 9895 9785 9896
spec 9906 51 9907
subst 9863 9868 9865 9903 9908
subst 9863 9865 9844 9866 9909
refl 9859
law 9911
subst 9862 9858 9844 9910 9912
+ 9804 1
+ 339 9904
= 9914 9915
spec 9895 9786 9896
spec 9916 51 9917
subst 9843 9859 9845 9913 9918
subst 9843 9845 9835 9857 9919
refl 9839
law 9921
subst 9842 9838 9835 9920 9922
+ 9805 1
+ 5 9914
= 9924 9925
spec 22 9787 2836
spec 9926 51 9927
subst 9834 9839 9836 9923 9928
subst 9834 9836 9826 9837 9929
refl 9830
law 9931
subst 9833 9829 9826 9930 9932
+ 9806 1
+ 5 9924
= 9934 9935
spec 22 9788 2836
spec 9936 51 9937
subst 9825 9830 9827 9933 9938
subst 9825 9827 9817 9828 9939
refl 9821
law 9941
subst 9824 9820 9817 9940 9942
+ 9807 1
+ 5 9934
= 9944 9945
spec 22 9789 2836
spec 9946 51 9947
subst 9816 9821 9818 9943 9948
subst 9816 9818 9791 9819 9949
refl 9812
law 9951
subst 9815 9811 9791 9950 9952
+ 9808 1
+ 51 9944
= 9954 9955
spec 8416 9790 8417
spec 9956 51 9957
subst 9810 9812 9792 9953 9958
s 9791
= 1 9809
+ 9791 0
s 9962
+ 9808 0
s 9964
= 9965 193
add0 9791
law 9967
refl 9963
law 9969
subst 9966 9962 9791 9968 9970
addS 9791 0
law 9972
subst 9810 9963 9960 9971 9973
refl 9801
law 9975
subst 9961 9801 9960 9974 9976
= 9798 193
= 9797 1
+ 1 9775
+ 1 9980
+ 51 9981
* 216 9982
+ 5 339
+ 5 9984
+ 51 9985
* 2939 9986
= 9987 1
+ 1 9786
+ 9982 9989
+ 5 9803
+ 9986 9991
= 9992 1
+ 9981 9989
+ 51 9994
+ 9985 9991
+ 51 9996
= 9997 216
= 9996 1
+ 9980 9989
+ 1 10000
+ 9984 9991
+ 5 10002
= 10003 8
= 10002 1
+ 9775 9989
+ 1 10006
+ 339 9991
+ 5 10008
= 10009 8
+ 339 8
+ 5 9847
= 10011 10012
spec 9854 1 9855
spec 10013 9786 10014
refl 10007
law 10016
subst 10010 10006 9788 10015 10017
+ 9984 1
= 10019 10012
spec 22 9775 2836
spec 10020 9989 10021
subst 10005 10007 9789 10018 10022
refl 10001
law 10024
subst 10004 10000 9789 10023 10025
+ 9985 1
+ 5 10019
= 10027 10028
spec 22 9980 2836
spec 10029 9989 10030
subst 9999 10001 9790 10026 10031
refl 9995
law 10033
subst 9998 9994 9790 10032 10034
+ 9986 1
+ 51 10027
= 10036 10037
spec 8416 9981 8417
spec 10038 9989 10039
subst 9993 9995 9791 10035 10040
* 51 9982
* 1 9982
+ 10042 10043
* 51 9986
* 5 9986
+ 10045 10046
= 10047 1
+ 9982 10043
+ 9986 10046
= 10050 10036
= 10046 1
* 1 9981
+ 52 10053
* 5 9985
+ 6381 10055
= 10056 1
+ 1 10053
+ 5 10055
= 10059 8
= 10055 1
* 1 9980
+ 9775 10062
* 5 9984
+ 339 10064
= 10065 9847
* 5 8
+ 339 59
= 10067 10068
spec 73 1 6435
spec 10069 9775 10070
refl 10063
law 10072
subst 10066 10062 9785 10071 10073
spec 10069 9980 10070
subst 10061 10063 9786 10074 10075
refl 10058
law 10077
subst 10060 10053 9786 10076 10078
+ 1 10055
= 10056 10080
refl 10054
law 10082
subst 10081 52 1 6443 10083
subst 10057 10058 9989 10079 10084
spec 6450 9981 6451
subst 10052 10054 9989 10085 10086
refl 10049
law 10088
subst 10051 10043 9989 10087 10089
+ 1 10046
= 10047 10091
= 10045 1
* 51 9981
+ 8541 10094
* 51 9985
+ 8541 10096
= 10097 1
+ 51 10094
+ 51 10096
= 10100 216
= 10096 1
* 51 9980
+ 55 10103
* 51 9984
+ 2915 10105
= 10106 1
+ 1 10103
+ 5 10105
= 10109 8
= 10105 1
* 51 9775
+ 55 10112
* 51 339
+ 2915 10114
= 10115 1
+ 1 10112
+ 5 10114
= 10118 8
spec 56 9775 963
refl 10117
law 10121
subst 10119 10112 9775 10120 10122
+ 1 10114
= 10115 10124
refl 10113
law 10126
subst 10125 55 1 6934 10127
subst 10116 10117 9980 10123 10128
spec 7828 1 7829
spec 7827 9775 10130
subst 10111 10113 9980 10129 10131
refl 10108
law 10133
subst 10110 10103 9980 10132 10134
+ 1 10105
= 10106 10136
refl 10104
law 10138
subst 10137 55 1 6934 10139
subst 10107 10108 9981 10135 10140
spec 7827 9980 10130
subst 10102 10104 9981 10141 10142
refl 10099
law 10144
subst 10101 10094 9981 10143 10145
+ 1 10096
= 10097 10147
refl 10095
law 10149
subst 10148 8541 51 8556 10150
subst 10098 10099 9982 10146 10151
spec 8563 9981 8564
subst 10093 10095 9982 10152 10153
refl 10044
law 10155
subst 10092 10042 9982 10154 10156
subst 10048 10049 9990 10090 10157
spec 2943 1 2944
spec 2942 9982 10159
subst 9988 10044 9990 10158 10160
subst 9988 9990 9791 10041 10161
* 216 9793
* 2939 9796
= 10164 2940
= 9796 1
* 216 216
* 2939 2939
= 10168 1
+ 216 9980
spec 8415 9980 9008
* 1 216
+ 8561 10172
* 51 2939
* 5 2939
+ 10174 10175
= 10176 1
+ 216 10172
+ 2939 10175
= 10179 8414
= 10175 1
+ 52 9775
+ 6381 339
+ 1 339
= 10183 10184
refl 10182
law 10186
subst 10185 52 1 6443 10187
spec 6450 1 6451
subst 10181 10182 9980 10188 10189
refl 10178
law 10191
subst 10180 10172 9980 10190 10192
+ 1 10175
= 10176 10194
= 10174 1
+ 8541 2915
= 10197 1
+ 51 55
+ 51 2915
= 10200 216
refl 10199
law 10202
subst 10201 55 1 6934 10203
+ 1 2915
= 10197 10205
refl 8562
law 10207
subst 10206 8541 51 8556 10208
subst 10198 10199 216 10204 10209
spec 8563 1 8564
subst 10196 8562 216 10210 10211
refl 10173
law 10213
subst 10195 8561 216 10212 10214
subst 10177 10178 10170 10193 10215
spec 2942 216 10159
subst 10169 10173 10170 10216 10217
subst 10169 10170 9982 10171 10218
* 216 193
* 2939 6
= 10221 2940
refl 10220
law 10223
subst 10222 193 216 9030 10224
* 1 6
= 9796 10226
refl 9793
law 10228
subst 10227 193 216 9030 10229
subst 10166 10220 10167 10225 10230
subst 10166 10167 9982 10219 10231
refl 10163
law 10233
subst 10165 9793 9982 10232 10234
* 1 9796
= 9797 10236
refl 9794
law 10238
subst 10237 193 216 9030 10239
subst 9979 10163 9983 10235 10240
subst 9979 9983 9791 10162 10241
refl 9795
law 10243
subst 9978 9794 9791 10242 10244
subst 9800 9960 9801 9977 10245
subst 9800 9801 9792 9959 10246
subst 9799 9795 9792 10247 10244
+ 51 216
+ 51 9980
* 10249 10250
+ 51 2939
+ 51 9984
* 10252 10253
= 10254 1
+ 1 9989
+ 51 10256
+ 10250 10257
+ 5 9991
+ 51 10259
+ 10253 10260
= 10261 1
+ 9980 10257
+ 51 10263
+ 9984 10260
+ 51 10265
= 10266 216
= 10265 1
+ 9775 10257
+ 1 10269
+ 339 10260
+ 5 10271
= 10272 8
= 10271 1
+ 9775 10256
+ 51 10275
+ 339 10259
+ 51 10277
= 10278 216
= 10277 1
spec 10013 9989 10014
subst 10280 10007 9789 10018 10281
refl 10276
law 10283
subst 10279 10275 9789 10282 10284
spec 9849 10256 9856
subst 10274 10276 9817 10285 10286
refl 10270
law 10288
subst 10273 10269 9817 10287 10289
spec 10020 10257 10021
subst 10268 10270 9818 10290 10291
subst 10268 9818 9791 9819 10292
refl 10264
law 10294
subst 10267 10263 9791 10293 10295
+ 10253 1
+ 51 10019
= 10297 10298
spec 8416 9980 8417
spec 10299 10257 10300
subst 10262 10264 9792 10296 10301
* 51 10250
* 216 10250
+ 10303 10304
* 51 10253
* 2939 10253
+ 10306 10307
= 10308 1
+ 10250 10304
+ 10253 10307
= 10311 10297
= 10307 1
+ 1 9785
+ 10250 10314
+ 5 9802
+ 10253 10316
= 10317 1
+ 9980 10314
+ 51 10319
+ 9984 10316
+ 51 10321
= 10322 216
= 10321 1
+ 9775 10314
+ 1 10325
+ 339 10316
+ 5 10327
= 10328 8
spec 10013 9785 10014
refl 10326
law 10331
subst 10329 10325 9989 10330 10332
spec 10020 10314 10021
subst 10324 10326 10256 10333 10334
refl 10320
law 10336
subst 10323 10319 10256 10335 10337
spec 10299 10314 10300
subst 10318 10320 10257 10338 10339
* 1 10250
+ 10303 10341
* 5 10253
+ 10306 10343
= 10344 1
+ 10250 10341
+ 10253 10343
= 10347 10297
= 10343 1
+ 52 10062
+ 6381 10064
= 10351 1
+ 1 10062
+ 5 10064
= 10354 8
refl 10353
law 10356
subst 10355 10062 9785 10071 10357
+ 1 10064
= 10351 10359
refl 10350
law 10361
subst 10360 52 1 6443 10362
subst 10352 10353 10314 10358 10363
spec 6450 9980 6451
subst 10349 10350 10314 10364 10365
refl 10346
law 10367
subst 10348 10341 10314 10366 10368
+ 1 10343
= 10344 10370
= 10306 1
+ 8541 10103
+ 8541 10105
= 10374 1
+ 51 10103
+ 51 10105
= 10377 216
refl 10376
law 10379
subst 10378 10103 9980 10132 10380
= 10374 10136
refl 10373
law 10383
subst 10382 8541 51 8556 10384
subst 10375 10376 10250 10381 10385
spec 8563 9980 8564
subst 10372 10373 10250 10386 10387
refl 10342
law 10389
subst 10371 10303 10250 10388 10390
subst 10345 10346 10315 10369 10391
spec 2942 10250 10159
subst 10313 10342 10315 10392 10393
subst 10313 10315 10257 10340 10394
refl 10310
law 10396
subst 10312 10304 10257 10395 10397
+ 1 10307
= 10308 10399
refl 10305
law 10401
subst 10400 10303 10250 10388 10402
subst 10309 10310 10258 10398 10403
* 10252 1
+ 55 2940
= 10405 10406
spec 2943 216 2944
spec 10407 10250 10408
subst 10255 10305 10258 10404 10409
subst 10255 10258 9792 10302 10410
* 193 1
s 10412
* 10249 10413
* 10252 9782
= 10415 10405
= 9782 1
+ 9980 51
+ 9984 51
= 10419 1
+ 51 9775
+ 1 10421
spec 7860 9775 7862
+ 9775 51
+ 1 10424
+ 339 51
+ 5 10426
= 10427 8
= 9847 10184
spec 15 9775 963
spec 10429 51 10430
refl 10425
law 10432
subst 10428 10424 10421 10431 10433
spec 10020 51 10021
subst 10420 10425 10422 10434 10435
subst 10420 10422 10250 10423 10436
s 9980
= 1 10419
+ 9980 0
s 10440
+ 9984 0
s 10442
= 10443 193
add0 9980
law 10445
refl 10441
law 10447
subst 10444 10440 9980 10446 10448
addS 9980 0
law 10450
subst 10420 10441 10438 10449 10451
refl 10418
law 10453
subst 10439 10418 10438 10452 10454
= 9782 193
= 9781 1
* 216 1
* 2939 5
= 10459 1
+ 55 9775
+ 2915 339
= 10462 10184
refl 10461
law 10464
subst 10463 55 1 6934 10465
spec 2942 1 10159
subst 10460 10461 9980 10466 10467
= 9781 64
refl 10412
law 10470
subst 10469 193 216 9030 10471
subst 10457 10458 9980 10468 10472
refl 10413
law 10474
subst 10456 10412 9980 10473 10475
subst 10417 10438 10418 10455 10476
subst 10417 10418 10250 10437 10477
refl 10414
law 10479
subst 10416 10413 10250 10478 10480
* 1 9782
= 9783 10482
s 193
= 9780 1
+ 216 51
+ 2939 51
= 10487 1
+ 51 9012
+ 51 8980
= 10490 216
refl 10489
law 10492
subst 10491 9012 216 9014 10493
spec 8415 51 9008
subst 10488 10489 10249 10494 10495
s 216
= 1 10487
+ 216 0
s 10499
+ 2939 0
s 10501
= 10502 193
add0 216
law 10504
refl 10500
law 10506
subst 10503 10499 216 10505 10507
addS 216 0
law 10509
subst 10488 10500 10497 10508 10510
refl 10486
law 10512
subst 10498 10486 10497 10511 10513
= 9780 193
refl 10484
law 10516
subst 10515 193 216 9030 10517
subst 10485 10497 10486 10514 10518
subst 10485 10486 10249 10496 10519
* 10484 10413
refl 10521
law 10522
subst 10483 10484 10249 10520 10523
subst 9784 10414 10251 10481 10524
subst 9784 10251 9792 10411 10525
subst 9784 9792 9795 10248 10526
subst 9778 193 5 9779 10527
mp 9771 9772 10528
intro 10529
mp 9768 963 10530
intro 10531
gen 10532
mp 196 9761 10533
intro 10534
dne 10535
intro 10536
gen 10537
mp 347 9759 10538
intro 10539
spec 198 1 963
= 0 1
imp 10542 89
imp 229 10543
spec 189 0 963
spec 10544 1 10545
mp 229 10546 963
subst 1620 1 0 963 1732
mp 10542 10547 10548
intro 10549
mp 192 10541 10550
intro 10551
gen 10552
mp 338 10540 10553
intro 10554
imp 316 89
all 10556
= 4936 17
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 616 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
* 193 5
spec 300 10568 963
spec 10567 17 10569
imp 624 89
all 10571
imp 10572 89
spec 10571 1 963
imp 4943 624
* 381 1
+ 10576 5
= 10577 512
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 3861 10582
imp 10583 89
imp 10584 4281
all 10585
= 309 519
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 307 10591
imp 10592 89
= 519 318
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 307 10598
imp 10599 89
imp 10593 10600
all 10601
all 10602
spec 329 112 963
spec 10603 17 10604
spec 10586 5 10605
spec 10575 1 10606
mp 316 10607 963
mp 325 10574 10608
intro 10609
mp 10573 963 10610
intro 10611
gen 10612
mp 10557 10570 10613
intro 10614
dne 10615
gen 10616
gen 10617
gen 10618
mp 336 10555 10619
intro 10620
mp 315 963 5078
intro 10622
dne 10623
mp 307 963 10624
mp 313 963 963
intro 10626
intro 10627
mp 315 963 10628
intro 10629
dne 10630
spec 464 1 963
= 364 1
= 1 5091
subst 10634 309 127 963 5099
subst 10633 309 318 5100 10635
mp 319 10632 10636
intro 10637
mp 466 963 10638
intro 10639
gen 10640
mp 312 10631 10641
intro 10642
dne 10643
mp 322 10625 10644
intro 10645
intro 10646
gen 10647
gen 10648
gen 10649
gen 10650
mp 330 10621 10651
intro 10652
= 289 168
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 287 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 299 10663
all 10664
= 7 168
imp 10666 89
all 10667
imp 10668 89
+ 9762 5
= 10670 0
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10669 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
ind 299
+ 58 0
= 10682 0
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 220 10687
imp 10688 89
spec 10678 0 963
mp 220 963 8945
* 193 0
+ 10692 0
= 10693 0
spec 10684 0 963
* 6 0
+ 10696 0
= 10697 1
mul0 193
law 10699
add0 10692
law 10701
subst 10698 10692 0 10700 10702
mp 10694 10695 10703
intro 10704
mp 10686 10691 10705
intro 10706
mp 10689 10690 10707
intro 10708
mp 10680 10681 10709
+ 571 5
= 10711 283
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 8029 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
mp 293 963 963
intro 10722
intro 10723
mp 295 963 10724
intro 10725
dne 10726
+ 5138 5
= 10728 561
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 8124 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
= 6 283
imp 10739 89
s 168
+ 10741 1
= 10742 561
imp 10743 89
all 10744
imp 10745 89
+ 571 168
= 10747 283
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10746 10752
imp 10753 89
spec 10736 6 963
imp 8979 89
s 283
+ 10757 1
= 10758 5
imp 10759 89
all 10760
imp 10761 89
imp 10756 10762
imp 4306 10763
spec 210 6 963
spec 10764 283 10765
mp 4249 10766 963
mp 10740 10767 963
mp 10746 963 10768
+ 288 6
= 10770 168
spec 10749 1 963
+ 568 168
= 10773 1
s 289
s 5122
= 10776 193
refl 10775
law 10778
subst 10777 289 17 963 10779
addS 288 5
law 10781
subst 10774 10775 168 10780 10782
mp 10771 10772 10783
intro 10784
mp 10751 10769 10785
intro 10786
mp 10754 10755 10787
intro 10788
mp 10738 963 10789
intro 10790
+ 571 0
= 10792 283
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 5902 10797
imp 10798 89
spec 10736 0 963
spec 220 112 963
mp 5902 963 10801
* 283 193
+ 10803 0
= 10804 168
spec 10794 193 963
+ 5568 0
= 10807 1
+ 288 283
= 5408 1
+ 64 1
+ 64 168
= 10811 10812
= 1 561
= 1 168
refl 6
law 10816
subst 10815 6 283 963 10817
refl 283
law 10819
subst 10814 283 6 10818 10820
+ 58 6
refl 10822
law 10823
subst 10813 6 283 10821 10824
subst 10810 10770 168 10783 10825
mulS 283 1
law 10827
add0 10803
law 10829
subst 10808 10803 10809 10828 10830
subst 10808 10809 168 10826 10831
mp 10805 10806 10832
intro 10833
mp 10796 10802 10834
intro 10835
mp 10799 10800 10836
intro 10837
mp 10738 963 10838
intro 10839
mp 10740 10791 10840
intro 10841
dne 10842
mp 10738 963 10843
intro 10844
gen 10845
mp 292 10727 10846
intro 10847
dne 10848
intro 10849
mp 295 963 5297
intro 10851
dne 10852
mp 287 10850 10853
mp 10721 963 10854
intro 10855
gen 10856
mp 298 963 10857
intro 10858
dne 10859
intro 10860
gen 10861
mp 10665 10710 10862
gen 10863
mp 301 10653 10864
intro 10865
= 8 283
imp 10867 89
all 10868
imp 10869 89
imp 10870 268
imp 229 10871
all 10872
imp 10873 272
imp 10874 89
imp 10875 89
imp 229 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 280 10881
all 10882
= 8 0
imp 10884 89
all 10885
imp 10886 89
imp 10887 268
imp 229 10888
all 10889
imp 10890 200
imp 10891 89
imp 10892 89
imp 229 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
ind 280
= 59 168
imp 10900 89
all 10901
imp 10902 89
imp 10887 10903
imp 229 10904
all 10905
imp 102 89
imp 10906 10907
imp 10908 89
imp 10909 89
imp 220 10910
imp 10911 89
spec 10896 193 963
= 216 0
imp 10914 89
all 10915
imp 10916 89
spec 181 0 963
imp 108 229
imp 225 10919
all 10920
spec 125 51 963
spec 10921 1 10922
spec 10920 0 10923
mp 229 10924 963
mp 10887 10925 963
mp 10917 10918 10926
intro 10927
dne 10928
intro 10929
intro 10930
gen 10931
mp 10906 963 10932
mp 102 10933 4918
intro 10934
mp 10909 10691 10935
intro 10936
mp 10912 10913 10937
intro 10938
mp 10898 10899 10939
= 8 561
imp 10941 89
all 10942
imp 10943 89
imp 10944 268
imp 229 10945
all 10946
imp 635 89
imp 10947 10948
imp 10949 89
imp 10950 89
imp 229 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
* 5 168
= 216 10957
imp 10958 89
all 10959
imp 10960 89
* 17 283
= 59 10962
imp 10963 89
all 10964
imp 10965 89
imp 10870 10966
imp 229 10967
all 10968
= 113 10957
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10969 10974
imp 10975 89
imp 10976 89
imp 10961 10977
imp 10978 89
spec 10954 10226 963
= 216 168
imp 10981 89
all 10982
imp 10983 89
spec 236 1 963
spec 235 6 10985
mp 229 10986 963
spec 220 5 963
mp 10984 10987 10988
mp 10961 963 10989
imp 10815 89
= 70 112
imp 10992 89
all 10993
imp 10994 89
= 70 148
imp 10996 89
all 10997
imp 10998 89
imp 10995 10999
spec 249 1 963
spec 248 5 11001
spec 11000 168 11002
imp 363 416
imp 229 11004
spec 11005 1 963
mp 229 11006 963
spec 251 17 8247
spec 209 168 5674
mp 10870 11009 963
mp 10991 11010 963
mp 287 11008 11011
mp 264 11007 11012
mp 268 11003 11013
mp 10966 963 11014
intro 11015
= 64 10957
spec 10964 5 963
= 2948 10962
subst 1620 1 168 963 1732
* 1 283
= 288 11021
spec 66 168 963
spec 11022 5 11023
subst 11019 168 1 11020 11024
mp 11017 11018 11025
intro 11026
mp 10966 963 11027
intro 11028
mp 10991 11016 11029
intro 11030
dne 11031
intro 11032
intro 11033
gen 11034
mp 10969 963 11035
= 8 10957
imp 11037 89
all 11038
imp 11039 89
spec 4004 1 4005
spec 5841 10226 11041
mp 121 11042 963
spec 259 1 963
spec 258 6 11044
mp 10984 11045 10988
mp 11040 11043 11046
mp 10973 11036 11047
intro 11048
mp 10976 10990 11049
intro 11050
mp 10979 10980 11051
intro 11052
intro 11053
mp 121 963 963
intro 11055
intro 11056
mp 273 963 11057
intro 11058
dne 11059
mp 121 11054 11060
intro 11061
mp 271 963 963
intro 11063
intro 11064
mp 273 963 11065
intro 11066
dne 11067
mp 271 11062 11068
intro 11069
mp 274 963 963
intro 11071
intro 11072
mp 276 963 11073
intro 11074
dne 11075
mp 274 11070 11076
intro 11077
mp 276 963 4206
intro 11079
dne 11080
mp 229 11078 11081
intro 11082
mp 277 11083 963
mp 10956 963 11084
intro 11085
gen 11086
mp 279 963 11087
intro 11088
dne 11089
intro 11090
gen 11091
mp 10883 10940 11092
gen 11093
mp 282 10866 11094
intro 11095
+ 6384 1
= 11097 69
imp 11098 89
all 11099
imp 11100 89
= 25 6384
imp 11102 89
all 11103
imp 11104 89
= 113 7216
imp 11106 89
all 11107
imp 11108 89
+ 7216 1
= 11110 5
imp 11111 89
all 11112
imp 11113 89
imp 11114 121
imp 11109 11115
spec 5842 6381 5843
spec 11116 59 11117
= 5 6381
spec 5681 6381 5682
= 1 6384
refl 6381
law 11122
subst 11121 6381 5 6407 11123
mp 11119 11120 11124
mp 11105 11118 11125
= 11110 148
imp 11127 89
all 11128
imp 11129 89
imp 229 11130
imp 8055 11131
= 147 7227
imp 11133 89
all 11134
imp 11135 89
imp 108 11136
imp 5894 11137
all 11138
= 1148 112
imp 11140 89
all 11141
imp 11142 89
* 364 17
+ 11144 1
= 11145 148
imp 11146 89
all 11147
imp 11148 89
imp 108 11149
imp 11143 11150
all 11151
all 11152
spec 157 5 963
spec 11153 5 11154
spec 11139 51 11155
spec 11132 1 11156
mp 4241 11157 4243
mp 229 11158 963
mp 11101 11126 11159
intro 11160
gen 11161
gen 11162
mp 260 11096 11163
intro 11164
+ 8982 1
= 11166 8980
imp 11167 89
all 11168
imp 11169 89
= 7094 18
imp 11171 89
all 11172
imp 11173 89
imp 11174 5839
all 11175
spec 166 5 963
spec 11176 1 11177
spec 164 51 11178
= 169 8980
imp 11180 89
all 11181
imp 11182 89
= 11166 168
imp 11184 89
all 11185
imp 11186 89
+ 7379 1
= 11188 283
imp 11189 89
all 11190
imp 11191 89
= 11188 5
imp 11193 89
all 11194
imp 11195 89
imp 4306 11196
imp 11192 11197
+ 6555 1
= 11199 17
imp 11200 89
all 11201
imp 11202 89
= 11199 5
imp 11204 89
all 11205
imp 11206 89
imp 108 11207
imp 11203 11208
all 11209
spec 125 8980 963
spec 11210 6 11211
spec 11198 9012 11212
= 8980 6
imp 8984 11196
spec 110 8980 963
spec 11215 6 11216
subst 10815 6 2939 9001 10817
subst 8984 2939 6 11218 8981
mp 11214 11217 11219
mp 11187 11213 11220
= 7 8980
imp 11222 89
all 11223
imp 11224 89
= 665 168
imp 11226 89
all 11227
imp 11228 89
imp 186 4306
imp 11229 11230
spec 4319 193 4320
spec 11231 9012 11232
mp 173 11233 963
= 193 9012
imp 9011 186
spec 110 193 963
spec 11236 9012 11237
subst 9015 9012 216 9014 9028
subst 9011 216 9012 11239 9030
mp 11235 11238 11240
mp 11225 11234 11241
mp 11183 11221 11242
mp 11170 11179 11243
intro 11244
gen 11245
gen 11246
mp 253 11165 11247
intro 11248
= 1179 348
imp 11250 89
all 11251
imp 11252 89
* 112 64
= 11254 69
spec 11251 64 963
* 127 7027
= 11257 1
* 238 5
* 7227 17
= 11260 2948
refl 11259
law 11262
subst 11261 238 17 963 11263
= 1 11260
spec 7734 1 7735
spec 7262 5 11266
subst 11265 11259 11254 11267 11263
subst 11258 11259 69 11264 11268
mp 11255 11256 11269
intro 11270
mp 11253 963 11271
intro 11272
gen 11273
mp 241 963 11274
intro 11275
dne 11276
intro 11277
gen 11278
gen 11279
gen 11280
mp 250 11249 11281
intro 11282
+ 8541 1
= 11284 69
imp 11285 89
all 11286
imp 11287 89
= 216 8541
imp 11289 89
all 11290
imp 11291 89
= 11284 5
imp 11293 89
all 11294
imp 11295 89
imp 11296 229
imp 11292 11297
spec 10921 8541 10922
spec 11298 59 11299
= 51 8541
= 51 1
imp 11302 229
spec 110 51 963
spec 11303 8541 11304
= 1 8541
refl 8541
law 11307
subst 11306 8541 51 8556 11308
mp 11301 11305 11309
mp 11292 11300 11310
= 11284 148
imp 11312 89
all 11313
imp 11314 89
imp 229 11315
imp 493 11316
= 5913 7227
imp 11318 89
all 11319
imp 11320 89
imp 108 11321
imp 359 11322
all 11323
spec 5928 5 5929
spec 11324 51 11325
spec 11317 1 11326
mp 225 11327 963
mp 229 11328 963
mp 11288 11311 11329
intro 11330
intro 11331
gen 11332
gen 11333
mp 237 11283 11334
intro 11335
imp 97 220
spec 175 0 963
spec 11337 1 11338
mp 97 11339 8011
gen 11340
mp 221 11336 11341
intro 11342
spec 4319 1 4320
spec 8005 5 11344
spec 4731 1 4732
mp 108 11346 963
mp 187 11347 963
mp 186 11345 11348
mp 204 11349 963
mp 4297 4298 11350
intro 11351
dne 11352
intro 11353
intro 11354
gen 11355
gen 11356
mp 215 11343 11357
intro 11358
mp 192 10541 963
= 562 112
imp 11361 89
all 11362
imp 11363 89
spec 11362 1 963
+ 561 5
= 11366 1
= 1 133
refl 135
law 11369
subst 11368 135 17 963 11370
subst 1349 17 135 11371 1482
= 11366 128
+ 51 2840
+ 112 193
+ 127 6
= 1 11376
= 11376 1
+ 112 216
+ 127 2939
= 11380 1
+ 51 113
+ 51 3798
= 11383 216
spec 3100 1 3101
refl 11382
law 11386
subst 11384 113 2840 11385 11387
+ 127 216
+ 51 128
= 11389 11390
spec 6784 51 6785
spec 11391 1 11392
subst 11381 11382 11374 11388 11393
= 11376 128
refl 11375
law 11396
subst 11395 193 216 9030 11397
subst 11378 11379 11374 11394 11398
subst 11377 11375 11374 11399 11397
+ 7171 1
+ 6530 5
= 11402 1
+ 6530 1
= 11404 11390
spec 8416 112 8417
spec 11405 1 11406
subst 11403 11382 11374 11388 11407
= 11366 13
refl 665
law 11410
subst 11409 283 7171 7397 11411
subst 11367 11401 11374 11408 11412
subst 11367 11374 11375 11400 11413
subst 11373 193 5 9779 11414
subst 11367 135 17 11372 11415
mp 8000 11365 11416
intro 11417
mp 11364 963 11418
intro 11419
gen 11420
mp 196 11360 11421
intro 11422
dne 11423
mp 8003 963 11424
intro 11425
= 112 113
= 1 7383
refl 8987
law 11429
subst 11428 8987 17 9397 11430
subst 11427 0 1 10548 11431
subst 1390 25 5 963 11432
mp 37 963 11433
intro 11434
dne 11435
mp 8003 963 11436
intro 11437
mp 192 11426 11438
intro 11439
dne 11440
mp 8003 963 11441
intro 11442
gen 11443
mp 107 963 11444
intro 11445
dne 11446
intro 11447
intro 11448
gen 11449
gen 11450
mp 211 11359 11451
intro 11452
imp 186 89
= 8 168
imp 11455 89
all 11456
imp 11457 89
imp 11454 11458
all 11459
imp 206 11460
all 11461
imp 97 89
imp 11463 10887
all 11464
ind 206
mp 97 963 8011
intro 11467
dne 11468
intro 11469
gen 11470
mp 11465 11466 11471
= 25 283
imp 11473 89
all 11474
imp 11475 89
spec 175 1 963
spec 174 17 11477
imp 10948 363
spec 11479 1 963
= 562 6
imp 11481 89
all 11482
imp 11483 89
imp 635 11484
spec 175 17 963
spec 11485 1 11486
mp 121 11487 963
subst 4316 193 5 9779 11488
mp 8003 963 11489
intro 11490
mp 272 11480 11491
mp 264 11478 11492
subst 10944 193 5 9779 11493
mp 11476 963 11494
intro 11495
gen 11496
mp 196 11360 11497
intro 11498
dne 11499
mp 11458 963 11500
intro 11501
spec 97 6 963
subst 10870 0 1 10548 11503
mp 11458 963 11504
intro 11505
mp 192 11502 11506
intro 11507
dne 11508
intro 11509
gen 11510
intro 11511
gen 11512
mp 11462 11472 11513
mp 207 11453 11514
intro 11515
= 193 0
imp 11517 89
= 6 193
imp 11519 89
all 11520
imp 11521 89
imp 11518 11522
imp 198 11523
all 11524
= 0 0
imp 11526 89
= 0 193
imp 11528 89
all 11529
imp 11530 89
imp 11527 11531
ind 198
refl 0
law 11534
mp 11526 963 11535
intro 11536
dne 11537
intro 11538
mp 11532 11533 11539
= 193 193
spec 11520 1 963
refl 193
law 11543
mp 11541 11542 11544
intro 11545
intro 11546
intro 11547
gen 11548
mp 11525 11540 11549
mp 199 11516 11550
intro 11551
mp 186 11345 963
spec 110 1 963
spec 109 5 11554
subst 1488 5 1 963 1616
mp 1620 11555 11556
mp 204 11553 11557
mp 4297 4298 11558
intro 11559
intro 11560
gen 11561
gen 11562
mp 190 11552 11563
intro 11564
nz 1
law 11566
+ 5 193
= 11568 8985
+ 1 6
= 11570 1331
= 6 0
imp 11571 11572
+ 1 168
= 11574 13
= 168 5
imp 11575 11576
all 11577
spec 46 193 963
spec 11578 0 11579
spec 11573 5 11580
+ 17 6
= 11582 1
= 1 8987
refl 8985
law 11585
subst 11584 8985 5 8991 11586
subst 8963 5 8985 11587 963
+ 17 2939
= 11589 1
+ 17 216
= 11591 8973
spec 2889 51 2890
spec 11592 1 11593
subst 11590 7859 8960 8971 11594
= 11582 25
refl 11568
law 11597
subst 11596 193 216 9030 11598
subst 11583 7858 8960 11595 11599
subst 11583 8960 7 9006 11600
subst 11583 7 8985 11588 11601
mp 11569 11581 11602
mp 11517 11567 11603
mp 89 963 11604
intro 11605
gen 11606
mp 179 963 11607
intro 11608
dne 11609
intro 11610
gen 11611
mp 182 11565 11612
intro 11613
spec 11227 1 963
+ 283 5
= 11616 193
= 1 135
refl 25
law 11619
subst 11618 25 5 963 11620
subst 1488 5 25 11621 1616
= 11616 1
+ 51 42
s 25
= 1 903
= 903 1
+ 42 51
+ 2994 51
= 11629 1
+ 1 8964
spec 7860 17 7862
+ 1 8982
+ 5 7379
= 11634 8
refl 11633
law 11636
subst 11635 8982 8964 9392 11637
+ 2994 1
= 11639 2887
spec 22 17 2836
spec 11640 51 11641
subst 11630 11633 11631 11638 11642
subst 11630 11631 11624 11632 11643
s 42
= 1 11629
+ 42 0
s 11647
+ 2994 0
s 11649
= 11650 193
add0 42
law 11652
refl 11648
law 11654
subst 11651 11647 42 11653 11655
addS 42 0
law 11657
subst 11630 11648 11645 11656 11658
refl 11628
law 11660
subst 11646 11628 11645 11659 11661
= 903 193
refl 11625
law 11664
subst 11663 25 42 3060 11665
subst 11627 11645 11628 11662 11666
subst 11627 11628 11624 11644 11667
subst 11626 11625 11624 11668 11665
+ 7171 5
= 11670 1
+ 51 135
= 11672 216
refl 8973
law 11674
subst 11673 25 42 3060 11675
= 11401 11382
spec 8416 17 8417
spec 11677 1 11678
subst 11671 8973 11624 11676 11679
= 11616 13
refl 169
law 11682
subst 11681 168 8964 9407 11683
subst 11623 8972 11624 11680 11684
subst 11623 11624 11625 11669 11685
subst 11617 25 5 11622 11686
mp 170 11615 11687
intro 11688
mp 11229 963 11689
intro 11690
gen 11691
mp 107 963 11692
intro 11693
dne 11694
intro 11695
gen 11696
gen 11697
mp 176 11614 11698
intro 11699
spec 130 1 963
+ 113 5
= 11702 18
= 7094 113
= 3798 112
imp 11704 11705
= 3612 8
= 2078 5
imp 11707 11708
all 11709
spec 40 113 963
spec 11710 17 11711
spec 11706 5 11712
+ 3798 17
= 11714 1
+ 1 2994
+ 133 5
= 1 11717
= 11717 1
+ 3069 5
= 11720 1
+ 5 2840
spec 32 112 2891
+ 17 3798
= 11724 25
refl 2887
law 11726
subst 11725 113 2840 11385 11727
+ 3069 1
+ 17 128
= 11729 11730
spec 2825 112 2826
spec 11731 1 11732
subst 11721 2887 11722 11728 11733
subst 11721 11722 11716 11723 11734
= 11717 13
refl 159
law 11737
subst 11736 135 2994 3102 11738
subst 11719 11639 11716 11735 11739
subst 11718 159 11716 11740 11738
+ 2840 5
+ 5 127
+ 11743 17
= 11744 1
+ 5 133
= 11746 8
refl 3064
law 11748
subst 11747 135 2994 3102 11749
+ 11743 1
= 11751 6793
spec 22 112 2836
spec 11752 5 11753
subst 11745 3064 11716 11750 11754
= 11714 42
refl 11702
law 11757
subst 11756 113 2840 11385 11758
subst 11715 11742 11716 11755 11759
subst 11715 11716 159 11741 11760
subst 11715 159 18 963 11761
mp 11703 11713 11762
mp 114 11701 11763
intro 11764
mp 132 963 11765
intro 11766
gen 11767
mp 162 963 11768
intro 11769
dne 11770
intro 11771
gen 11772
gen 11773
gen 11774
mp 167 11700 11775
intro 11776
* 364 112
+ 11778 1
= 11779 146
imp 11780 89
all 11781
imp 11782 89
* 512 127
+ 11784 1
= 11785 11778
imp 11786 89
all 11787
imp 11788 89
+ 1162 1179
+ 11778 11790
= 11791 146
spec 11787 11790 963
+ 1168 64
+ 11784 11794
= 11795 7518
= 1 6178
refl 475
law 11798
subst 11797 475 127 963 11799
subst 2749 127 475 11800 2751
* 6178 5
+ 1168 11802
+ 11784 11803
* 6178 1
= 11804 11805
= 1 3798
refl 113
law 11808
subst 11807 113 17 963 11809
subst 1349 17 113 11810 1482
= 11804 1
+ 1162 7142
+ 6216 11813
+ 64 11814
* 475 113
* 6178 3798
= 1 11817
= 11817 1
+ 5 364
* 11820 2840
+ 17 512
* 11822 11743
= 11823 1
+ 64 1162
+ 6216 7142
+ 11825 11826
+ 7027 1168
* 127 512
+ 6235 11829
+ 11828 11830
= 11831 1
+ 1162 11826
+ 64 11833
+ 1168 11830
+ 7027 11835
= 11836 7045
+ 1168 6262
+ 6235 1169
= 11838 11839
spec 9451 6216 9452
spec 11840 7142 11841
refl 11834
law 11843
subst 11837 11833 11814 11842 11844
+ 11828 1
+ 7027 1169
= 11846 11847
spec 7162 1162 7163
spec 11848 11826 11849
subst 11832 11834 11815 11845 11850
* 5 2840
* 364 2840
+ 11852 11853
* 17 11743
* 512 11743
+ 11855 11856
= 11857 1
+ 11825 11853
+ 11828 11856
= 11860 11846
= 11856 1
+ 6545 11778
+ 1139 11784
= 11864 1
+ 6216 11778
+ 6235 11784
= 11867 6262
spec 6858 112 6859
refl 11866
law 11870
subst 11868 11778 7142 11869 11871
+ 1 11784
= 11864 11873
refl 11863
law 11875
subst 11874 6545 6216 6860 11876
subst 11865 11866 11826 11872 11877
* 512 8
+ 1139 6857
= 11879 11880
* 519 8
+ 972 1484
= 11882 11883
all 11884
spec 74 364 963
spec 11885 1 11886
spec 11881 112 11887
subst 11862 11863 11826 11878 11888
refl 11859
law 11890
subst 11861 11853 11826 11889 11891
+ 1 11856
= 11857 11893
= 11855 1
+ 59 1162
+ 69 1168
= 11897 1170
refl 11896
law 11899
subst 11898 59 64 8461 11900
spec 6398 1 6399
spec 72 112 11902
subst 11895 11896 11825 11901 11903
refl 11854
law 11905
subst 11894 11852 11825 11904 11906
subst 11858 11859 11827 11892 11907
* 11822 1
+ 70 6857
= 11909 11910
* 135 1
+ 238 59
= 11912 11913
all 11914
spec 80 5 963
spec 11915 364 11916
spec 11911 2840 11917
subst 11824 11854 11827 11908 11918
subst 11824 11827 11815 11851 11919
* 11820 113
* 11822 3798
= 11922 11909
refl 11921
law 11924
subst 11923 113 2840 11385 11925
* 1 3798
= 11817 11927
spec 6492 5 6493
refl 11816
law 11930
subst 11928 475 11820 11929 11931
subst 11819 11921 11821 11926 11932
subst 11819 11821 11815 11920 11933
subst 11818 11816 11815 11934 11931
+ 6216 1162
+ 64 11936
+ 7142 11937
+ 6235 1168
+ 7027 11939
+ 11829 11940
= 11941 1
+ 7142 11936
+ 64 11943
+ 11829 11939
+ 7027 11945
= 11946 7045
= 11945 1
+ 7142 1162
+ 6216 11949
+ 11829 1168
+ 6235 11951
= 11952 6262
+ 11829 1
+ 1 11829
= 11954 11955
spec 15 7142 963
spec 11956 1162 11957
refl 11950
law 11959
subst 11953 11949 11813 11958 11960
+ 11829 6262
+ 6235 11954
= 11962 11963
* 364 519
+ 11965 8
+ 11965 1
+ 5 11967
= 11966 11968
all 11969
spec 34 7142 963
spec 11970 6216 11971
spec 11964 1162 11972
subst 11948 11950 11814 11961 11973
refl 11944
law 11975
subst 11947 11943 11814 11974 11976
+ 11829 7045
+ 7027 11954
= 11978 11979
spec 11970 64 11971
spec 11980 11936 11981
subst 11942 11944 11815 11977 11982
* 475 1
+ 1162 11984
+ 7142 11985
+ 11829 11803
= 11987 11954
= 11803 1
+ 64 6216
+ 1162 11990
+ 7027 6235
+ 1168 11992
= 11993 1
+ 1162 6216
+ 64 11995
+ 1168 6235
+ 7027 11997
= 11998 7045
spec 1171 6216 1172
refl 11996
law 12001
subst 11999 11995 11936 12000 12002
+ 1168 7045
= 12004 11847
spec 9451 64 9452
spec 12005 6216 12006
subst 11994 11996 11937 12003 12007
= 11803 1169
= 11802 1
* 11820 1
* 11822 5
= 12012 1
+ 59 6545
+ 69 1139
= 12015 1
+ 64 6545
+ 7027 1139
= 12018 7045
refl 12017
law 12020
subst 12019 6545 6216 6860 12021
= 12015 6864
refl 12014
law 12024
subst 12023 59 64 8461 12025
subst 12016 12017 11990 12022 12026
spec 11911 1 11917
subst 12013 12014 11990 12027 12028
= 11802 64
refl 11984
law 12031
subst 12030 475 11820 11929 12032
subst 12010 12011 11990 12029 12033
refl 11985
law 12035
subst 12009 11984 11990 12034 12036
subst 11989 11991 11937 12008 12037
refl 11986
law 12039
subst 11988 11985 11937 12038 12040
+ 1 11803
= 11804 12042
+ 11778 11985
refl 12044
law 12045
subst 12043 11778 7142 11869 12046
subst 11812 11986 11938 12041 12047
subst 11812 11938 11815 11983 12048
subst 11812 11815 11816 11935 12049
subst 11806 113 17 11811 12050
subst 11796 475 127 11801 12051
mp 11792 11793 12052
intro 12053
mp 11789 963 12054
intro 12055
gen 12056
mp 116 963 12057
intro 12058
dne 12059
mp 11783 963 12060
intro 12061
gen 12062
mp 131 963 12063
intro 12064
dne 12065
intro 12066
intro 12067
gen 12068
gen 12069
gen 12070
gen 12071
mp 158 11777 12072
intro 12073
+ 364 112
+ 12075 1
= 12076 133
imp 12077 89
all 12078
imp 12079 89
+ 512 127
+ 12081 1
= 12082 12075
imp 12083 89
all 12084
imp 12085 89
+ 12075 8
= 12087 133
spec 12084 8 963
+ 12081 18
= 12090 2840
+ 6178 1
= 12090 12092
= 12090 1
+ 112 364
+ 5 12095
+ 1 12096
+ 475 113
+ 6178 3798
= 1 12099
= 12099 1
+ 11820 2840
+ 11822 11743
= 12103 1
+ 1 12095
+ 5 12105
spec 32 12095 2891
+ 364 2840
+ 5 12108
+ 512 11743
+ 17 12110
= 12111 25
= 12110 1
+ 1 12075
+ 5 12081
= 12115 8
spec 6492 112 6493
refl 12114
law 12118
subst 12116 12075 12095 12117 12119
+ 512 8
+ 5 1334
= 12121 12122
+ 519 8
+ 5 3720
= 12124 12125
all 12126
spec 34 364 963
spec 12127 1 12128
spec 12123 112 12129
subst 12113 12114 12105 12120 12130
refl 12109
law 12132
subst 12112 12108 12105 12131 12133
+ 11822 1
+ 17 1334
= 12135 12136
spec 2825 364 2826
spec 12137 2840 12138
subst 12104 12109 12106 12134 12139
subst 12104 12106 12097 12107 12140
+ 11820 113
+ 11822 3798
= 12143 12135
refl 12142
law 12145
subst 12144 113 2840 11385 12146
+ 1 3798
= 12099 12148
refl 12098
law 12150
subst 12149 475 11820 11929 12151
subst 12101 12142 12102 12147 12152
subst 12101 12102 12097 12141 12153
subst 12100 12098 12097 12154 12151
+ 12095 13
+ 127 512
+ 12157 6339
= 12158 1
+ 1 11820
+ 112 12160
+ 5 11822
+ 127 12162
= 12163 1
+ 112 11820
+ 1 12165
+ 127 11822
+ 5 12167
= 12168 8
+ 127 25
= 12170 11730
spec 6784 5 6785
spec 12171 364 12172
refl 12166
law 12174
subst 12169 12165 12096 12173 12175
spec 6794 11820 6795
subst 12164 12166 12097 12176 12177
+ 364 13
+ 112 12179
+ 512 6339
+ 127 12181
= 12182 128
= 12181 1
+ 1 475
+ 5 6178
= 12186 8
refl 12185
law 12188
subst 12187 475 11820 11929 12189
spec 12123 5 12129
subst 12184 12185 12160 12190 12191
refl 12180
law 12193
subst 12183 12179 12160 12192 12194
+ 12157 1
+ 127 1334
= 12196 12197
+ 475 1
= 12199 6781
all 12200
spec 23 112 963
spec 12201 364 12202
spec 12198 13 12203
subst 12159 12180 12161 12195 12204
subst 12159 12161 12097 12178 12205
+ 12095 8
+ 12157 18
= 12208 12196
refl 12207
law 12210
subst 12209 8 13 6590 12211
+ 1 18
= 12090 12213
refl 12087
law 12215
subst 12214 12075 12095 12117 12216
subst 12094 12207 12156 12212 12217
subst 12094 12156 12097 12206 12218
subst 12094 12097 12098 12155 12219
subst 12093 113 17 11811 12220
subst 12091 475 127 11801 12221
mp 12088 12089 12222
intro 12223
mp 12086 963 12224
intro 12225
gen 12226
mp 116 963 12227
intro 12228
dne 12229
mp 12080 963 12230
intro 12231
gen 12232
mp 131 963 12233
intro 12234
dne 12235
intro 12236
intro 12237
gen 12238
gen 12239
gen 12240
gen 12241
mp 145 12074 12242
intro 12243
= 6792 17
spec 11141 8 963
+ 364 18
= 12247 1
= 12247 13
= 1 2078
subst 12250 3798 112 963 3805
refl 112
law 12252
subst 8202 112 3798 12251 12253
+ 1 11743
+ 2078 5
= 1 12256
= 12256 1
+ 4008 5
= 12259 1
+ 5 3099
spec 32 127 2891
+ 17 475
= 12263 25
spec 6556 1 6557
refl 6793
law 12266
subst 12264 128 3099 12265 12267
+ 4008 1
+ 17 1148
= 12269 12270
spec 2825 127 2826
spec 12271 1 12272
subst 12260 6793 12261 12268 12273
subst 12260 12261 12255 12262 12274
= 12256 13
spec 6556 5 6557
refl 7094
law 12278
subst 12276 3798 11743 12277 12279
subst 12258 11751 12255 12275 12280
subst 12257 7094 12255 12281 12279
+ 127 13
+ 364 6339
= 12284 1
+ 5 2078
= 12286 8
refl 12148
law 12288
subst 12287 3798 11743 12277 12289
all 12123
spec 34 127 963
spec 12291 1 12292
spec 6783 5 12293
subst 12285 12148 12255 12290 12294
= 12247 1148
refl 6792
law 12297
subst 12296 8 13 6590 12298
subst 12248 12283 12255 12295 12299
subst 12248 12255 7094 12282 12300
subst 12249 3798 112 12254 12301
subst 12248 113 17 11811 12302
mp 12245 12246 12303
intro 12304
mp 11143 963 12305
intro 12306
gen 12307
mp 116 963 12308
intro 12309
dne 12310
mp 5839 963 12311
intro 12312
gen 12313
mp 116 963 12314
intro 12315
dne 12316
intro 12317
intro 12318
gen 12319
gen 12320
gen 12321
mp 126 12244 12322
intro 12323
= 8985 1
spec 106 0 963
= 8987 1
subst 12327 5 1 963 8991
mp 12325 12326 12328
intro 12329
intro 12330
gen 12331
gen 12332
mp 111 12324 12333
intro 12334
= 9012 193
spec 100 51 963
= 1 6
subst 12338 193 216 9030 11544
subst 9016 216 193 12339 9014
mp 12336 12337 12340
intro 12341
gen 12342
mp 103 12335 12343
intro 12344
spec 95 1 963
spec 3 1 963
mp 3 12346 12347
intro 12348
gen 12349
mp 98 12345 12350
intro 12351
= 1331 1
spec 90 0 963
mp 12353 12354 9020
intro 12355
gen 12356
mp 93 12352 12357
intro 12358
* 69 193
* 5 193
* 17 12361
= 12360 12362
imp 84 12363
all 12364
* 59 0
* 1 0
* 5 12367
= 12366 12368
ind 84
* 69 0
= 12371 1
* 5 0
* 17 0
= 12374 70
= 1 12373
mul0 1
law 12377
refl 12367
law 12379
subst 12376 12367 0 12378 12380
refl 12373
law 12382
subst 12375 0 12367 12381 12383
= 1 12374
mul0 5
law 12386
subst 12385 12373 0 12387 12383
subst 10542 12373 12368 12384 12388
mul0 59
law 12390
subst 12372 0 12368 12389 12391
mp 12369 12370 12392
* 348 6
= 12394 1
+ 82 69
* 348 5
+ 12397 348
= 12398 1
+ 83 69
+ 9701 348
= 12401 1
+ 59 5
* 17 12403
+ 69 17
* 112 12405
= 12406 238
* 17 6
= 1 12408
mulS 5 1
law 12410
refl 12361
law 12412
subst 12409 12361 12403 12411 12413
refl 12404
law 12415
subst 12407 12403 12361 12414 12416
= 1 12406
+ 69 1
* 112 12419
+ 9701 238
= 12420 12421
spec 7230 59 7231
spec 12422 5 12423
subst 12418 12404 12400 12424 12416
subst 12402 12404 12362 12417 12425
= 12398 8765
refl 12396
law 12428
subst 12427 82 83 963 12429
subst 12399 12400 12362 12426 12430
mulS 69 1
law 12432
subst 12395 12396 12362 12431 12433
intro 12434
gen 12435
mp 12365 12393 12436
gen 12437
gen 12438
mp 87 12359 12439
intro 12440
+ 112 17
* 12442 5
= 12443 1
* 1 18
* 5 12442
= 12446 1
+ 2948 64
+ 1162 7027
= 12449 1
+ 70 64
+ 148 7027
= 12452 943
spec 66 1 963
spec 65 5 12454
refl 12451
law 12456
subst 12453 64 59 12455 12457
+ 1 7027
= 12449 12459
spec 65 17 12454
refl 12448
law 12462
subst 12460 2948 70 12461 12463
subst 12450 12451 77 12458 12464
* 5 113
+ 1162 59
= 12466 12467
spec 73 17 6435
spec 12468 5 12469
subst 12447 12448 77 12465 12470
* 12442 1
* 1 12442
= 12472 12473
spec 66 18 963
spec 12474 1 12475
subst 12444 12445 77 12471 12476
gen 12477
gen 12478
gen 12479
mp 81 12441 12480
intro 12481
* 17 11568
* 17 193
+ 69 12484
= 12483 12485
imp 72 12486
all 12487
* 5 1331
+ 59 12373
= 12489 12490
ind 72
* 17 8985
= 12493 1
= 69 1
+ 59 0
+ 69 0
= 12497 12419
refl 12496
law 12499
subst 12498 0 12373 12388 12500
= 1 12497
add0 59
law 12503
subst 12502 12496 59 12504 12500
subst 12495 12496 12490 12501 12505
= 12493 70
refl 12489
law 12508
subst 12507 1331 1 9020 12509
subst 12494 59 12490 12506 12510
mp 12491 12492 12511
* 112 11582
= 12513 1
* 17 9
s 18
* 112 12516
= 12517 1
+ 68 17
* 112 18
+ 12520 112
= 12521 1
+ 71 17
+ 348 148
+ 12524 112
= 12525 1
+ 70 17
+ 69 12527
+ 148 112
+ 348 12529
+ 348 1
= 12530 12531
* 112 6
= 1 12533
mulS 17 1
law 12535
refl 12484
law 12537
subst 12534 12484 12527 12536 12538
refl 12528
law 12540
subst 12532 12527 12484 12539 12541
+ 12524 1
+ 348 943
= 12543 12544
+ 6999 5
+ 12546 1
+ 6999 8
= 12547 12548
all 12549
spec 23 69 963
spec 12550 70 12551
spec 12545 17 12552
subst 12526 12528 12485 12542 12553
= 12521 2840
refl 12519
law 12556
subst 12555 68 71 963 12557
subst 12522 12523 12485 12554 12558
mulS 17 8
law 12560
subst 12518 12519 12485 12559 12561
= 12513 238
addS 5 1
law 12564
refl 12483
law 12566
subst 12563 11568 9 12565 12567
subst 12514 12515 12485 12562 12568
intro 12569
gen 12570
mp 12488 12512 12571
gen 12572
gen 12573
mp 75 12482 12574
intro 12575
= 12361 10568
imp 65 12577
all 12578
= 12367 48
ind 65
= 12373 1
* 0 5
= 1 12583
spec 49 1 963
refl 48
law 12586
subst 12584 48 0 12585 12587
subst 12582 0 48 12588 12378
mp 12580 12581 12589
= 12408 1
= 12405 1
+ 64 5
* 6 17
= 1 12594
spec 62 1 963
spec 61 5 12596
refl 10568
law 12598
subst 12595 10568 12593 12597 12599
= 12405 42
refl 12403
law 12602
subst 12601 59 64 963 12603
subst 12592 12593 10568 12600 12604
subst 12591 12403 10568 12605 12411
intro 12606
gen 12607
mp 12579 12590 12608
gen 12609
mp 67 12576 12610
intro 12611
* 6 193
+ 12361 193
= 12613 12614
imp 61 12615
all 12616
+ 12367 0
= 10692 12618
ind 61
= 10696 1
+ 12373 0
= 1 12622
add0 12367
law 12624
refl 12618
law 12626
subst 12623 12618 12367 12625 12627
subst 10542 12367 12618 12628 12381
subst 12621 0 12618 12629 10700
mp 12619 12620 12630
* 168 6
= 12632 1
+ 9239 168
= 12634 1
+ 60 6
+ 69 5
+ 12637 168
= 12638 1
+ 60 5
s 12640
+ 12637 17
s 12642
= 12643 1
+ 12403 1
s 12645
+ 12405 5
s 12647
= 12648 1
+ 12403 193
+ 12405 6
= 12651 11570
refl 12650
law 12653
subst 12652 12403 12361 12414 12654
= 1 12651
addS 12403 1
law 12657
subst 12656 12650 12646 12658 12654
subst 12649 12650 12614 12655 12659
= 12643 193
+ 12637 1
+ 12419 5
= 12662 12663
+ 445 1
+ 12531 5
= 12665 12666
all 12667
spec 29 59 963
spec 12668 1 12669
spec 12664 5 12670
refl 12641
law 12672
subst 12661 12640 12645 12671 12673
subst 12644 12646 12614 12660 12674
addS 60 5
law 12676
subst 12639 12641 12614 12675 12677
= 12634 11574
subst 12679 58 60 963 10824
subst 12635 12636 12614 12678 12680
mulS 6 1
law 12682
subst 12633 10822 12614 12681 12683
intro 12684
gen 12685
mp 12617 12631 12686
gen 12687
mp 63 12612 12688
intro 12689
* 51 193
= 12691 193
imp 56 12692
all 12693
* 51 0
= 12695 0
ind 56
mul0 51
law 12698
mp 12696 12697 12699
* 51 6
= 12701 1
+ 55 51
+ 2915 51
= 12704 1
+ 55 0
s 12706
+ 2915 0
s 12708
= 12709 1
s 55
s 2915
= 12712 193
refl 12711
law 12714
subst 12713 55 1 963 12715
= 12709 193
add0 55
law 12718
refl 12707
law 12720
subst 12717 12706 55 12719 12721
subst 12710 12711 193 12716 12722
addS 55 0
law 12724
subst 12705 12707 193 12723 12725
mulS 51 1
law 12727
subst 12702 12703 193 12726 12728
intro 12729
gen 12730
mp 12694 12700 12731
mp 57 12690 12732
intro 12733
= 6381 1
+ 12367 1
+ 12373 5
= 12737 1
= 12737 13
refl 12736
law 12740
subst 12739 12367 0 12378 12741
subst 12738 2 1 12347 12742
mulS 1 0
law 12744
subst 12735 12736 1 12743 12745
gen 12746
mp 54 12734 12747
intro 12748
* 0 193
= 12750 0
imp 49 12751
all 12752
* 0 0
= 12754 0
ind 49
mul0 0
law 12757
mp 12755 12756 12758
* 0 6
= 12760 1
+ 48 0
+ 12583 0
= 12763 1
add0 48
law 12765
subst 12764 48 0 963 12766
mulS 0 1
law 12768
subst 12761 12762 0 12767 12769
intro 12770
gen 12771
mp 12753 12759 12772
mp 50 12749 12773
intro 12774
= 113 25
imp 12776 5121
= 128 8
= 127 5
imp 12778 12779
all 12780
spec 40 17 963
spec 12781 5 12782
spec 12777 1 12783
= 135 1
= 2994 1
spec 14 5 9013
subst 12786 13 8 12787 963
subst 12785 42 8 12788 3060
mp 36 12784 12789
intro 12790
gen 12791
gen 12792
gen 12793
mp 47 12775 12794
intro 12795
+ 17 193
= 12797 11568
imp 12798 37
imp 38 12799
all 12800
= 8985 1331
imp 12802 104
ind 38
subst 12327 1331 1 9020 963
subst 1528 8985 1 12805 11587
intro 12806
mp 12803 12804 12807
= 11625 9
inj 25 8
law 12810
+ 112 6
= 12812 1
subst 12813 11568 9 12565 963
= 1 12812
addS 17 1
law 12816
refl 12797
law 12818
subst 12815 12797 11625 12817 12819
subst 11627 12797 9 12814 12820
mp 12809 12811 12821
mp 36 963 12822
intro 12823
intro 12824
gen 12825
mp 12801 12808 12826
gen 12827
gen 12828
mp 41 12796 12829
intro 12830
+ 112 18
= 12832 1
+ 12442 5
= 12834 1
+ 6339 1
+ 17 112
+ 12837 1
= 12838 7072
spec 2825 17 2826
spec 12839 1 12840
= 12834 13
spec 3058 5 3059
refl 19
law 12844
subst 12842 18 6339 12843 12845
subst 12835 12836 31 12841 12846
= 1 12834
+ 12442 1
= 12849 7071
spec 7096 5 7097
spec 12850 1 12851
subst 12848 19 20 12852 12845
subst 12833 19 31 12847 12853
gen 12854
gen 12855
gen 12856
mp 35 12831 12857
intro 12858
+ 17 13
+ 135 17
= 1 12861
spec 7096 1 7097
spec 2824 5 12863
refl 26
law 12865
subst 12862 26 12860 12864 12866
= 12832 113
refl 20
law 12869
subst 12868 8 13 6590 12870
subst 12833 12860 26 12867 12871
subst 12835 20 26 12872 12852
gen 12873
gen 12874
gen 12875
mp 30 12859 12876
intro 12877
+ 18 193
+ 17 11568
= 12879 12880
imp 21 12881
all 12882
+ 8 0
+ 5 1331
= 12884 12885
ind 21
+ 18 0
= 12888 1
= 18 25
= 1 8985
refl 1331
law 12892
subst 12891 1331 1 9020 12893
refl 8
law 12895
subst 12890 1 1331 12894 12896
add0 8
law 12898
subst 12889 8 12885 12897 12899
mp 12886 12887 12900
+ 12442 6
= 12902 1
s 19
s 12834
= 12905 1
s 20
s 12832
= 12908 1
+ 17 9
+ 112 12516
= 12911 113
= 1 11582
subst 12913 11568 9 12565 11598
refl 12910
law 12915
subst 12912 9 11568 12914 12916
= 1 12911
addS 17 8
law 12919
subst 12918 12910 12907 12920 12916
subst 12909 12910 12880 12917 12921
= 12905 193
refl 12904
law 12924
subst 12923 19 20 963 12925
subst 12906 12907 12880 12922 12926
addS 18 1
law 12928
subst 12903 12904 12880 12927 12929
intro 12930
gen 12931
mp 12883 12901 12932
gen 12933
gen 12934
mp 24 12878 12935
intro 12936
= 11568 8955
imp 14 12938
all 12939
= 1331 2
ind 14
+ 0 5
= 1 12943
refl 2
law 12945
subst 12944 2 1 12347 12946
subst 12325 1 2 12947 9020
mp 12941 12942 12948
= 12516 1
s 13
= 1 8958
spec 11 1 963
spec 10 5 12953
subst 12952 8955 12951 12954 9032
= 12516 193
refl 9
law 12957
subst 12956 8 13 963 12958
subst 12950 12951 8955 12955 12959
subst 11583 9 8955 12960 12565
intro 12961
gen 12962
mp 12940 12949 12963
gen 12964
mp 16 12937 12965
intro 12966
+ 6 193
s 11568
= 12968 12969
imp 10 12970
all 12971
+ 193 0
= 12973 9017
ind 10
+ 6 0
= 12976 1
subst 11519 1 1331 12894 11544
add0 193
law 12979
subst 12977 193 9017 12978 12980
mp 12974 12975 12981
+ 168 6
= 12983 1
s 7
s 8961
= 12986 1
s 9
s 12516
= 12989 193
refl 12988
law 12991
subst 12990 9 11568 12914 12992
= 12986 193
refl 12985
law 12995
subst 12994 7 9 963 12996
subst 12987 12988 12969 12993 12997
addS 6 1
law 12999
subst 12984 12985 12969 12998 13000
intro 13001
gen 13002
mp 12972 12982 13003
gen 13004
mp 12 12967 13005
intro 13006
+ 0 193
= 13008 193
imp 3 13009
all 13010
+ 0 0
= 13012 0
ind 3
add0 0
law 13015
mp 13013 13014 13016
+ 0 6
= 13018 1
s 2
s 12943
= 13021 193
refl 13020
law 13023
subst 13022 2 1 963 13024
addS 0 1
law 13026
subst 13019 13020 193 13025 13027
intro 13028
gen 13029
mp 13011 13017 13030
mp 4 13007 13031"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((n12 = (((Nat.succ n7) * n15) + n16)) → (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ (n13 + n15)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n15))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n14 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (((n7 * n9) + n10) = n8))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, ((n12 = (((Nat.succ n7) * n15) + n16)) ∧ (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ (n13 + n15)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n15))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n14 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 + n16)))))))))))))))))) → (((n7 * n9) + n10) = n8)))))))))))))))))))) :=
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
