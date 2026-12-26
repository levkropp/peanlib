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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
v n1
* 5 8
s 9
= 7 10
imp 11 3
all 12
imp 13 3
v n2
* 0 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 0
v n7
= 26 27
imp 28 3
all 29
imp 30 3
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 0 36
+ 42 8
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
* 8 6
s 51
+ 52 0
s 25
* 54 34
s 55
= 53 56
imp 57 3
all 58
imp 59 3
* 0 56
+ 61 51
= 41 62
imp 63 3
all 64
imp 65 3
imp 66 3
imp 60 67
imp 68 3
imp 50 69
imp 31 70
all 71
all 72
s 41
+ 74 0
v n5
s 76
* 77 8
s 78
= 75 79
imp 80 3
all 81
imp 82 3
* 0 79
+ 84 41
= 15 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
imp 92 3
imp 73 93
imp 94 3
imp 95 3
imp 24 96
imp 97 3
imp 98 3
all 99
imp 100 3
imp 101 3
all 102
imp 103 3
* 6 0
+ 105 5
= 8 106
imp 107 3
all 108
imp 109 3
* 8 0
= 34 111
imp 112 3
imp 110 113
imp 114 3
imp 115 3
imp 104 116
imp 117 3
imp 118 3
all 119
imp 120 3
imp 121 3
all 122
imp 123 3
imp 124 3
all 125
imp 126 3
imp 4 127
all 128
= 15 106
imp 130 3
all 131
imp 132 3
+ 5 0
= 134 10
imp 135 3
all 136
imp 137 3
+ 16 1
= 15 139
imp 140 3
all 141
imp 142 3
imp 143 3
imp 138 144
imp 145 3
s 34
+ 147 0
* 74 8
s 149
= 148 150
imp 151 3
all 152
imp 153 3
* 0 150
+ 155 34
= 15 156
imp 157 3
all 158
imp 159 3
imp 160 3
imp 154 161
imp 162 3
= 148 27
imp 164 3
all 165
imp 166 3
* 147 41
s 168
= 26 169
imp 170 3
all 171
imp 172 3
* 0 169
+ 174 15
= 76 175
imp 176 3
all 177
imp 178 3
imp 179 3
imp 173 180
imp 181 3
s 147
* 183 41
s 184
= 33 185
imp 186 3
all 187
imp 188 3
* 0 185
+ 190 8
= 76 191
imp 192 3
all 193
imp 194 3
imp 195 3
imp 189 196
imp 197 3
* 147 0
= 199 27
imp 200 3
all 201
imp 202 3
+ 8 25
= 0 204
imp 203 205
imp 203 3
= 0 8
imp 207 208
imp 209 3
imp 206 210
imp 211 3
imp 198 212
imp 182 213
imp 167 214
all 215
all 216
all 217
imp 218 3
imp 163 219
imp 220 3
imp 221 3
imp 146 222
imp 223 3
imp 224 3
all 225
imp 226 3
imp 227 3
all 228
imp 229 3
* 41 27
s 231
* 232 8
s 233
= 148 234
imp 235 3
all 236
imp 237 3
* 0 234
+ 239 34
= 15 240
imp 241 3
all 242
imp 243 3
imp 244 3
imp 238 245
imp 246 3
v n10
* 27 248
= 148 249
imp 250 3
all 251
imp 252 3
= 199 249
imp 254 3
all 255
imp 256 3
imp 257 205
imp 257 3
imp 259 208
imp 260 3
imp 258 261
imp 262 3
imp 198 263
imp 182 264
imp 253 265
all 266
all 267
all 268
imp 269 3
imp 247 270
imp 271 3
imp 272 3
imp 146 273
imp 274 3
imp 275 3
all 276
imp 277 3
imp 278 3
all 279
imp 280 3
+ 0 34
* 6 8
* 283 34
= 282 284
v n6
s 286
+ 287 0
= 288 234
imp 289 3
all 290
imp 291 3
+ 239 286
= 15 293
imp 294 3
all 295
imp 296 3
imp 297 3
imp 292 298
imp 299 3
= 147 106
imp 301 3
all 302
imp 303 3
imp 304 3
imp 257 305
imp 306 3
imp 307 205
imp 307 3
imp 309 208
imp 310 3
imp 308 311
imp 312 3
imp 198 313
imp 182 314
imp 253 315
all 316
all 317
all 318
imp 319 3
imp 300 320
imp 321 3
imp 322 3
imp 146 323
imp 324 3
imp 325 3
all 326
imp 327 3
imp 328 3
all 329
imp 330 3
imp 331 3
imp 285 332
imp 333 3
imp 281 334
imp 104 335
all 336
all 337
all 338
imp 230 339
imp 133 340
all 341
all 342
s 0
= 344 283
imp 230 345
imp 104 346
all 347
all 348
all 349
imp 350 3
imp 343 351
imp 352 3
imp 353 3
imp 129 354
imp 355 3"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 62 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 8
imp 97 92
all 98
imp 99 92
all 100
= 62 1
imp 102 92
all 103
imp 104 92
all 105
= 11 8
imp 107 92
all 108
imp 109 92
all 110
= 5 8
imp 112 92
all 113
imp 114 92
all 115
= 11 9
imp 117 92
all 118
imp 119 92
all 120
= 8 0
= 28 8
imp 123 92
all 124
imp 125 92
imp 122 126
all 127
all 128
v n3
+ 130 0
= 131 20
imp 132 92
all 133
imp 134 92
= 131 8
imp 136 92
all 137
imp 138 92
imp 126 139
imp 135 140
all 141
all 142
all 143
v n4
+ 145 0
= 146 130
imp 147 92
all 148
imp 149 92
+ 145 20
+ 151 0
+ 130 8
= 152 153
imp 154 92
all 155
imp 156 92
imp 126 157
imp 150 158
all 159
all 160
all 161
all 162
* 145 20
+ 164 0
* 130 8
= 165 166
imp 167 92
all 168
imp 169 92
imp 126 170
imp 150 171
all 172
all 173
all 174
all 175
+ 153 0
= 177 21
imp 178 92
all 179
imp 180 92
imp 181 135
all 182
all 183
all 184
s 20
+ 186 0
= 187 9
imp 188 92
all 189
imp 190 92
imp 126 191
all 192
all 193
= 10 8
imp 195 92
all 196
imp 197 92
imp 198 92
all 199
= 187 8
imp 201 92
all 202
imp 203 92
imp 122 92
imp 204 205
all 206
all 207
= 0 1
imp 209 92
s 0
= 8 211
imp 212 92
all 213
imp 214 92
imp 210 215
all 216
imp 126 92
= 11 20
imp 219 92
all 220
imp 221 92
imp 218 222
all 223
all 224
imp 205 204
imp 126 226
all 227
all 228
imp 222 122
imp 126 230
all 231
all 232
= 11 1
imp 234 209
all 235
all 236
* 20 211
* 8 211
= 238 239
imp 240 40
imp 135 241
all 242
all 243
all 244
all 241
all 246
all 247
imp 191 126
all 249
all 250
+ 54 0
= 252 8
imp 253 92
all 254
imp 255 92
imp 256 215
all 257
= 252 9
imp 259 92
all 260
imp 261 92
all 262
s 130
= 10 264
imp 265 92
all 266
imp 267 92
* 264 0
+ 269 8
= 270 20
imp 271 92
all 272
imp 273 92
imp 274 92
imp 268 275
imp 276 92
imp 277 92
all 278
imp 279 92
all 280
all 281
= 10 130
imp 283 92
all 284
imp 285 92
+ 72 0
= 287 130
imp 288 92
imp 286 289
imp 290 92
imp 291 92
all 292
imp 293 92
imp 294 92
all 295
imp 296 92
imp 256 297
all 298
all 299
= 20 1
= 8 1
imp 301 302
= 252 130
imp 304 92
all 305
imp 306 92
= 10 145
imp 308 92
all 309
imp 310 92
* 130 20
+ 312 0
= 313 145
imp 314 92
imp 311 315
imp 316 92
imp 317 92
all 318
imp 319 92
imp 307 320
imp 321 92
imp 303 322
imp 323 92
imp 291 324
all 325
all 326
all 327
all 328
imp 302 209
= 252 20
imp 331 92
all 332
imp 333 92
imp 334 294
imp 335 92
imp 330 336
imp 337 92
imp 338 92
all 339
imp 340 92
all 341
all 342
= 0 130
imp 301 344
* 130 0
+ 346 8
= 347 145
imp 348 92
all 349
imp 350 92
imp 351 92
imp 286 352
imp 353 92
imp 307 354
imp 355 92
imp 345 356
imp 357 92
imp 291 358
all 359
all 360
all 361
all 362
= 0 20
imp 302 364
= 10 20
imp 366 92
all 367
imp 368 92
+ 73 8
= 370 130
imp 371 92
all 372
imp 373 92
imp 374 92
imp 369 375
imp 376 92
imp 334 377
imp 378 92
imp 365 379
imp 380 92
imp 381 92
all 382
imp 383 92
all 384
all 385
s 54
= 387 1
= 0 8
imp 388 389
= 252 387
imp 391 92
all 392
imp 393 92
= 10 387
imp 395 92
all 396
imp 397 92
* 387 0
+ 399 8
= 400 20
imp 401 92
all 402
imp 403 92
imp 404 92
imp 398 405
imp 406 92
imp 394 407
imp 408 92
imp 390 409
imp 410 92
= 0 54
imp 210 412
imp 411 413
all 414
all 415
+ 0 0
= 8 417
imp 418 92
all 419
imp 420 92
= 399 8
imp 422 92
all 423
imp 424 92
imp 421 425
imp 425 421
imp 427 92
imp 426 428
imp 429 92
all 430
imp 234 92
all 432
imp 433 92
imp 434 209
all 435
= 346 20
imp 437 92
all 438
imp 439 92
= 346 21
imp 441 92
all 442
imp 443 92
= 346 8
imp 445 92
all 446
imp 447 92
imp 444 448
imp 440 449
all 450
all 451
all 452
imp 444 440
imp 448 454
all 455
all 456
all 457
+ 20 166
+ 1 346
= 459 460
imp 461 92
all 462
imp 463 92
imp 464 92
all 465
imp 466 92
= 73 8
imp 468 92
all 469
imp 470 92
imp 467 471
all 472
all 473
* 145 8
+ 130 475
* 145 0
+ 20 477
= 476 478
imp 479 92
all 480
imp 481 92
imp 482 92
all 483
imp 484 92
+ 20 475
+ 130 477
= 486 487
imp 488 92
all 489
imp 490 92
imp 491 92
all 492
imp 493 92
imp 485 494
all 495
all 496
all 497
imp 218 369
all 499
all 500
s 145
+ 502 0
v n5
s 504
= 503 505
imp 506 92
all 507
imp 508 92
* 502 8
+ 510 130
= 511 504
* 502 0
+ 513 20
= 514 504
imp 515 222
imp 512 516
imp 509 517
all 518
all 519
all 520
all 521
all 522
all 523
+ 264 0
= 525 504
imp 526 92
all 527
imp 528 92
* 145 130
+ 530 20
= 531 504
imp 532 92
imp 529 533
imp 534 92
= 10 504
imp 536 92
all 537
imp 538 92
+ 475 0
= 540 504
imp 541 92
imp 539 542
imp 543 92
= 130 8
= 20 0
imp 546 92
imp 545 547
imp 548 92
imp 544 549
imp 535 550
all 551
all 552
all 553
all 554
all 555
all 556
imp 358 291
imp 324 558
imp 307 559
all 560
all 561
all 562
all 563
imp 358 288
imp 324 565
all 566
all 567
all 568
all 569
+ 145 346
= 459 571
imp 572 92
all 573
imp 574 92
imp 575 92
all 576
imp 577 92
imp 381 578
all 579
all 580
all 581
= 28 72
imp 583 92
all 584
imp 585 92
imp 256 586
all 587
all 588
imp 210 126
imp 471 590
all 591
all 592
+ 20 145
* 504 8
+ 594 595
+ 20 130
* 504 0
+ 597 598
= 596 599
imp 600 92
all 601
imp 602 92
imp 603 92
all 604
imp 605 92
+ 145 595
+ 130 598
= 607 608
imp 609 92
all 610
imp 611 92
imp 612 92
all 613
imp 614 92
imp 606 615
all 616
all 617
all 618
all 619
imp 615 606
all 621
all 622
all 623
all 624
imp 471 467
all 626
all 627
+ 130 20
+ 629 477
= 476 630
imp 631 92
all 632
imp 633 92
imp 634 92
all 635
imp 636 92
imp 637 448
imp 448 637
imp 639 92
imp 638 640
imp 641 92
all 642
all 643
all 644
+ 597 0
= 646 8
imp 647 92
all 648
imp 649 92
imp 204 650
imp 485 651
all 652
all 653
all 654
+ 8 130
= 187 656
imp 657 92
all 658
imp 659 92
imp 660 126
imp 485 661
all 662
all 663
all 664
= 187 130
imp 666 92
all 667
imp 668 92
imp 286 122
imp 669 670
imp 485 671
all 672
all 673
all 674
+ 130 595
+ 20 598
= 676 677
imp 678 92
all 679
imp 680 92
imp 681 92
all 682
imp 683 92
= 607 677
imp 685 92
all 686
imp 687 92
imp 688 92
all 689
imp 690 92
imp 684 691
imp 615 692
all 693
all 694
all 695
all 696
+ 20 346
= 459 698
imp 699 92
all 700
imp 701 92
imp 702 92
all 703
imp 704 92
all 705
all 706
* 1 8
+ 130 708
+ 20 51
= 709 710
imp 711 92
all 712
imp 713 92
imp 714 92
all 715
imp 716 92
imp 717 122
imp 122 717
imp 719 92
imp 718 720
imp 721 92
all 722
all 723
= 145 1
= 8 130
imp 725 726
= 252 504
imp 728 92
all 729
imp 730 92
= 187 504
imp 732 92
all 733
imp 734 92
+ 598 20
= 736 145
imp 737 92
all 738
imp 739 92
imp 740 92
imp 735 741
imp 742 92
imp 731 743
imp 744 92
imp 727 745
imp 746 92
imp 725 364
+ 598 8
= 749 130
imp 750 92
all 751
imp 752 92
imp 753 92
imp 539 754
imp 755 92
imp 731 756
imp 757 92
imp 748 758
imp 759 92
v n6
* 761 8
+ 504 762
* 761 0
+ 145 764
= 763 765
imp 766 92
all 767
imp 768 92
imp 769 92
all 770
imp 771 92
imp 772 122
imp 122 772
imp 774 92
imp 773 775
imp 776 92
imp 760 777
imp 747 778
all 779
all 780
all 781
all 782
all 783
imp 301 726
+ 346 20
= 786 145
imp 787 92
all 788
imp 789 92
imp 790 92
imp 669 791
imp 792 92
imp 307 793
imp 794 92
imp 785 795
imp 796 92
imp 358 122
imp 797 798
all 799
all 800
all 801
all 802
= 370 1
imp 804 92
all 805
imp 806 92
imp 807 92
imp 369 808
imp 809 92
imp 334 810
imp 811 92
imp 330 812
imp 813 92
imp 814 209
all 815
all 816
= 73 130
imp 818 92
all 819
imp 820 92
imp 209 821
imp 821 209
imp 823 92
imp 822 824
imp 825 92
imp 381 826
all 827
all 828
all 829
+ 145 72
+ 130 73
= 831 832
imp 833 92
all 834
imp 835 92
imp 836 92
all 837
imp 838 92
imp 302 344
= 370 145
imp 841 92
all 842
imp 843 92
imp 844 92
imp 369 845
imp 846 92
imp 334 847
imp 848 92
imp 840 849
imp 850 92
imp 851 364
all 852
imp 204 853
imp 839 854
all 855
all 856
all 857
imp 411 209
all 859
imp 421 860
imp 860 421
imp 862 92
imp 861 863
imp 864 92
all 865
imp 421 92
imp 411 412
all 868
imp 867 869
imp 869 867
imp 871 92
imp 870 872
imp 873 92
all 874
* 387 8
+ 876 54
= 399 877
imp 878 92
all 879
all 880
imp 880 92
imp 882 92
all 883
= 877 417
imp 885 92
all 886
imp 887 92
imp 888 92
all 889
+ 399 54
= 8 891
imp 892 92
all 893
imp 894 92
imp 867 895
imp 895 867
imp 897 92
imp 896 898
imp 899 92
all 900
imp 895 92
imp 902 421
imp 421 902
imp 904 92
imp 903 905
imp 906 92
all 907
= 252 72
imp 909 92
all 910
imp 911 92
imp 256 912
imp 334 913
all 914
all 915
= 346 72
imp 917 92
all 918
imp 919 92
imp 440 920
all 921
all 922
all 923
= 11 130
imp 925 92
all 926
imp 927 92
= 62 20
imp 929 92
all 930
imp 931 92
imp 928 932
imp 256 933
all 934
imp 139 92
imp 935 936
imp 937 92
imp 938 92
imp 256 939
imp 940 92
imp 941 92
all 942
imp 943 92
all 944
all 945
* 186 130
s 947
= 10 948
imp 949 92
all 950
imp 951 92
* 948 0
+ 953 8
= 954 145
imp 955 92
all 956
imp 957 92
imp 958 92
imp 952 959
imp 960 92
* 0 948
+ 962 8
= 145 963
imp 964 92
all 965
imp 966 92
imp 967 92
imp 952 968
imp 969 92
imp 961 970
all 971
all 972
all 973
all 974
imp 970 92
all 976
imp 977 92
all 978
all 979
all 980
* 8 8
* 8 982
s 983
= 61 984
imp 985 92
all 986
imp 987 92
imp 256 988
all 989
* 312 62
* 166 73
= 991 992
all 993
all 994
all 995
all 996
= 252 145
imp 998 92
all 999
imp 1000 92
= 11 145
imp 1002 92
all 1003
imp 1004 92
= 62 504
imp 1006 92
all 1007
imp 1008 92
imp 1005 1009
imp 256 1010
all 1011
= 28 130
imp 1013 92
all 1014
imp 1015 92
* 186 504
s 1017
* 1018 8
* 264 504
s 1020
* 1021 0
s 1022
= 1019 1023
imp 1024 92
all 1025
imp 1026 92
imp 1027 92
all 1028
imp 1029 92
imp 369 1030
imp 1016 1031
imp 1012 1032
imp 1001 1033
all 1034
all 1035
all 1036
all 1037
s 73
* 8 1039
+ 1040 0
* 20 1041
s 1042
s 72
* 1044 1039
= 1043 1045
all 1046
all 1047
all 1048
= 62 130
imp 1050 92
all 1051
imp 1052 92
imp 222 1053
imp 256 1054
all 1055
* 9 145
s 1057
* 1058 0
* 264 145
s 1060
* 1061 20
s 1062
= 1059 1063
imp 1064 92
all 1065
imp 1066 92
imp 286 1067
all 1068
imp 1069 92
all 1070
imp 1071 92
imp 1056 1072
imp 334 1073
all 1074
all 1075
s 269
+ 312 8
* 1077 1078
+ 20 1079
* 0 1078
+ 1081 20
* 1082 264
+ 1083 8
= 1080 1084
all 1085
all 1086
all 1087
all 1088
= 187 1061
imp 1090 92
all 1091
imp 1092 92
* 0 1061
+ 1094 20
= 504 1095
imp 1096 92
all 1097
imp 1098 92
imp 1099 92
imp 1093 1100
imp 1101 92
* 1061 0
= 1103 8
imp 1104 92
all 1105
imp 1106 92
+ 504 8
= 1108 1095
imp 1109 92
all 1110
imp 1111 92
imp 1112 92
imp 1093 1113
imp 1114 92
imp 1107 1115
imp 1102 1116
all 1117
all 1118
all 1119
all 1120
all 1121
= 62 145
imp 1123 92
all 1124
imp 1125 92
imp 928 1126
imp 256 1127
all 1128
= 8 1095
imp 1130 92
all 1131
imp 1132 92
imp 1133 92
imp 1093 1134
imp 1135 92
* 186 761
s 1137
= 10 1138
imp 1139 92
all 1140
imp 1141 92
v n7
* 0 1138
+ 1144 8
= 1143 1145
imp 1146 92
all 1147
imp 1148 92
imp 1149 92
imp 1142 1150
imp 1151 92
= 130 1145
imp 1153 92
all 1154
imp 1155 92
imp 1156 92
imp 1142 1157
imp 1158 92
imp 1152 1159
imp 735 1160
all 1161
all 1162
imp 1163 92
imp 1136 1164
imp 1165 92
imp 1166 92
all 1167
imp 1168 92
imp 928 1169
imp 1129 1170
imp 307 1171
all 1172
all 1173
all 1174
all 1175
imp 970 1005
all 1177
all 1178
all 1179
all 1180
= 187 264
imp 1182 92
all 1183
imp 1184 92
+ 269 20
= 1186 145
imp 1187 92
all 1188
imp 1189 92
imp 1190 92
imp 1185 1191
imp 1192 92
= 270 145
imp 1194 92
all 1195
imp 1196 92
imp 1197 92
imp 268 1198
imp 1199 92
imp 1200 122
imp 1193 1201
all 1202
all 1203
all 1204
all 1205
imp 970 961
all 1207
all 1208
all 1209
all 1210
= 10 1061
imp 1212 92
all 1213
imp 1214 92
+ 1094 8
= 504 1216
imp 1217 92
all 1218
imp 1219 92
imp 1220 92
imp 1215 1221
imp 1222 92
imp 1223 122
imp 1102 1224
all 1225
all 1226
all 1227
all 1228
all 1229
= 146 8
imp 1231 92
all 1232
imp 1233 92
* 186 145
s 1235
= 10 1236
imp 1237 92
all 1238
imp 1239 92
* 0 1236
+ 1241 8
= 130 1242
imp 1243 92
all 1244
imp 1245 92
imp 1246 92
imp 1240 1247
imp 1248 92
imp 1152 1249
imp 735 1250
all 1251
all 1252
imp 1253 92
all 1254
imp 1255 92
imp 1234 1256
imp 935 1257
imp 256 1258
all 1259
all 1260
all 1261
all 1262
s 510
= 525 1264
imp 1265 92
all 1266
imp 1267 92
* 0 1264
+ 1269 130
= 20 1270
imp 1271 92
all 1272
imp 1273 92
imp 1274 92
imp 1268 1275
imp 1276 92
= 187 761
imp 1278 92
all 1279
imp 1280 92
* 186 1143
s 1282
= 10 1283
imp 1284 92
all 1285
imp 1286 92
v n8
* 0 1283
+ 1289 8
= 1288 1290
imp 1291 92
all 1292
imp 1293 92
imp 1294 92
imp 1287 1295
imp 1296 92
imp 1297 970
imp 1281 1298
all 1299
all 1300
imp 1301 92
imp 1277 1302
imp 1303 92
imp 1304 92
all 1305
imp 1306 92
imp 1307 92
all 1308
imp 1309 92
all 1310
all 1311
all 1312
all 1313
* 186 1288
s 1315
= 10 1316
imp 1317 92
all 1318
imp 1319 92
v n9
* 0 1316
+ 1322 8
= 1321 1323
imp 1324 92
all 1325
imp 1326 92
imp 1327 92
imp 1320 1328
imp 1329 92
imp 1330 1152
imp 735 1331
all 1332
all 1333
= 504 1242
imp 1335 92
all 1336
imp 1337 92
imp 1338 92
imp 1240 1339
imp 1340 92
imp 1341 1152
imp 669 1342
imp 1334 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
+ 387 0
* 54 8
s 1353
= 1352 1354
imp 1355 92
all 1356
imp 1357 92
* 0 1354
+ 1359 54
= 20 1360
imp 1361 92
all 1362
imp 1363 92
imp 1364 92
imp 1358 1365
imp 1366 92
* 8 1143
s 1368
+ 1369 0
s 186
* 1371 130
s 1372
= 1370 1373
imp 1374 92
all 1375
imp 1376 92
* 0 1373
+ 1378 1368
= 145 1379
imp 1380 92
all 1381
imp 1382 92
imp 1383 92
imp 1377 1384
imp 1385 92
imp 970 1386
imp 1281 1387
all 1388
all 1389
imp 1277 92
imp 1390 1391
imp 1392 92
imp 1393 92
imp 1367 1394
imp 1395 92
imp 1396 92
all 1397
imp 1398 92
imp 1399 92
all 1400
imp 1401 92
s 761
= 187 1403
imp 1404 92
all 1405
imp 1406 92
imp 1407 1387
all 1408
all 1409
* 130 504
s 1411
+ 1412 0
s 502
* 1414 8
s 1415
= 1413 1416
imp 1417 92
all 1418
imp 1419 92
* 0 1416
+ 1421 1411
= 20 1422
imp 1423 92
all 1424
imp 1425 92
imp 1426 92
imp 1420 1427
imp 1428 92
imp 1429 92
imp 1410 1430
imp 1431 92
imp 1432 92
imp 1367 1433
imp 1434 92
imp 1435 92
all 1436
imp 1437 92
imp 1438 92
all 1439
imp 1440 92
imp 1402 1441
all 1442
all 1443
all 1444
= 187 1
imp 1446 92
all 1447
imp 1448 92
* 8 504
s 1450
+ 1451 0
= 1452 1373
imp 1453 92
all 1454
imp 1455 92
+ 1378 1450
= 145 1457
imp 1458 92
all 1459
imp 1460 92
imp 1461 92
imp 1456 1462
imp 1463 92
imp 970 1464
imp 1449 1465
all 1466
all 1467
imp 1367 92
imp 1468 1469
imp 1470 92
imp 1471 92
imp 1367 1472
imp 1473 92
imp 1474 92
all 1475
imp 1476 92
imp 1477 92
all 1478
imp 1479 92
all 1480
= 187 1143
imp 1482 92
all 1483
imp 1484 92
* 8 387
s 1486
+ 1487 0
= 1488 1373
imp 1489 92
all 1490
imp 1491 92
+ 1378 1486
= 145 1493
imp 1494 92
all 1495
imp 1496 92
imp 1497 92
imp 1492 1498
imp 1499 92
imp 970 1500
imp 1485 1501
all 1502
all 1503
* 505 8
s 1505
= 503 1506
imp 1507 92
all 1508
imp 1509 92
* 0 1506
+ 1511 145
= 20 1512
imp 1513 92
all 1514
imp 1515 92
imp 1516 92
imp 1510 1517
imp 1518 92
imp 1519 92
imp 1504 1520
imp 1521 92
imp 1522 92
imp 1367 1523
imp 1524 92
imp 1525 92
all 1526
imp 1527 92
imp 1528 92
all 1529
imp 1530 92
= 130 62
imp 1532 92
imp 895 1533
imp 1534 92
imp 1535 92
imp 1531 1536
imp 1537 92
imp 1538 92
all 1539
imp 1540 92
imp 1541 92
all 1542
imp 1543 92
imp 1544 92
all 1545
imp 1546 92
imp 210 1547
all 1548
= 252 1354
imp 1550 92
all 1551
imp 1552 92
+ 1359 1
= 20 1554
imp 1555 92
all 1556
imp 1557 92
imp 1558 92
imp 1553 1559
imp 1560 92
= 525 1288
imp 1562 92
all 1563
imp 1564 92
s 264
* 1566 145
s 1567
= 10 1568
imp 1569 92
all 1570
imp 1571 92
* 0 1568
+ 1573 8
= 504 1574
imp 1575 92
all 1576
imp 1577 92
imp 1578 92
imp 1572 1579
imp 1580 92
= 269 1321
imp 1582 92
all 1583
imp 1584 92
+ 8 186
= 0 1586
imp 1585 1587
imp 1585 92
imp 1589 389
imp 1590 92
imp 1588 1591
imp 1592 92
imp 1581 1593
imp 1102 1594
imp 1565 1595
all 1596
all 1597
all 1598
imp 1599 92
imp 1519 1600
imp 1601 92
imp 1602 92
imp 1561 1603
imp 1604 92
imp 1605 92
all 1606
imp 1607 92
imp 1608 92
all 1609
imp 1610 92
= 525 1506
imp 1612 92
all 1613
imp 1614 92
+ 1511 130
= 20 1616
imp 1617 92
all 1618
imp 1619 92
imp 1620 92
imp 1615 1621
imp 1622 92
imp 1623 1600
imp 1624 92
imp 1625 92
imp 1561 1626
imp 1627 92
imp 1628 92
all 1629
imp 1630 92
imp 1631 92
all 1632
imp 1633 92
imp 1634 122
imp 1611 1635
all 1636
all 1637
all 1638
all 1639
* 8 761
s 1641
+ 1642 0
= 1643 1373
imp 1644 92
all 1645
imp 1646 92
+ 1378 1641
= 145 1648
imp 1649 92
all 1650
imp 1651 92
imp 1652 92
imp 1647 1653
imp 1654 92
imp 970 1655
imp 1449 1656
all 1657
all 1658
= 525 1354
imp 1660 92
all 1661
imp 1662 92
+ 1359 130
= 20 1664
imp 1665 92
all 1666
imp 1667 92
imp 1668 92
imp 1663 1669
imp 1670 92
imp 1671 92
imp 1659 1672
imp 1673 92
imp 1674 92
imp 1367 1675
imp 1676 92
imp 1677 92
all 1678
imp 1679 92
imp 1680 92
all 1681
imp 1682 92
imp 1683 412
all 1684
all 1685
= 525 1
imp 1687 92
all 1688
imp 1689 92
= 269 761
imp 1691 92
all 1692
imp 1693 92
= 264 891
imp 1695 92
all 1696
imp 1697 92
imp 1698 92
imp 1694 1699
imp 1700 92
imp 1701 1587
imp 1701 92
imp 1703 389
imp 1704 92
imp 1702 1705
imp 1706 92
imp 1581 1707
imp 1102 1708
imp 1690 1709
all 1710
all 1711
all 1712
imp 1713 92
imp 1561 1714
imp 1715 92
imp 1716 92
imp 1561 1717
imp 1718 92
imp 1719 92
all 1720
imp 1721 92
imp 1722 92
all 1723
imp 1724 92
all 1725
imp 1585 1699
imp 1727 92
imp 1728 1587
imp 1728 92
imp 1730 389
imp 1731 92
imp 1729 1732
imp 1733 92
imp 1581 1734
imp 1102 1735
imp 1565 1736
all 1737
all 1738
all 1739
imp 1740 92
imp 1519 1741
imp 1742 92
imp 1743 92
imp 1561 1744
imp 1745 92
imp 1746 92
all 1747
imp 1748 92
imp 1749 92
all 1750
imp 1751 92
= 269 145
imp 1753 92
all 1754
imp 1755 92
imp 1756 1699
imp 1757 92
imp 1758 1587
imp 1758 92
imp 1760 389
imp 1761 92
imp 1759 1762
imp 1763 92
s 505
* 1765 8
s 1766
= 525 1767
imp 1768 92
all 1769
imp 1770 92
* 0 1767
+ 1772 130
= 20 1773
imp 1774 92
all 1775
imp 1776 92
imp 1777 92
imp 1771 1778
imp 1779 92
s 1288
= 525 1781
imp 1782 92
all 1783
imp 1784 92
imp 1785 1736
all 1786
all 1787
all 1788
imp 1789 92
imp 1780 1790
imp 1791 92
imp 1792 92
imp 1561 1793
imp 1794 92
imp 1795 92
all 1796
imp 1797 92
imp 1798 92
all 1799
imp 1800 92
imp 1764 1801
imp 1752 1802
all 1803
all 1804
all 1805
all 1806
= 525 1143
imp 1808 92
all 1809
imp 1810 92
= 269 1288
imp 1812 92
all 1813
imp 1814 92
imp 1815 1699
imp 1816 92
imp 1817 1587
imp 1817 92
imp 1819 389
imp 1820 92
imp 1818 1821
imp 1822 92
imp 1581 1823
imp 1102 1824
imp 1811 1825
all 1826
all 1827
all 1828
imp 1829 92
imp 1277 1830
imp 1831 92
imp 1832 92
imp 1561 1833
imp 1834 92
imp 1835 92
all 1836
imp 1837 92
imp 1838 92
all 1839
imp 1840 92
imp 1841 92
all 1842
imp 1843 92
all 1844
all 1845
imp 425 92
imp 895 1847
all 1848
imp 471 448
imp 440 1850
all 1851
all 1852
all 1853
= 20 891
imp 1855 92
all 1856
imp 1857 92
imp 471 1858
imp 895 1859
all 1860
all 1861
= 145 891
imp 1863 92
all 1864
imp 1865 92
imp 1623 1741
imp 1867 92
imp 1868 92
imp 1561 1869
imp 1870 92
imp 1871 92
all 1872
imp 1873 92
imp 1874 92
all 1875
imp 1876 92
imp 1877 122
imp 1611 1878
imp 1866 1879
all 1880
all 1881
all 1882
all 1883
= 269 1143
imp 1885 92
all 1886
imp 1887 92
imp 1888 1587
imp 1888 92
imp 1890 389
imp 1891 92
imp 1889 1892
imp 1893 92
imp 1581 1894
imp 1102 1895
imp 1811 1896
all 1897
all 1898
all 1899
imp 1900 92
imp 1277 1901
imp 1902 92
imp 1903 92
imp 1561 1904
imp 1905 92
imp 1906 92
all 1907
imp 1908 92
imp 1909 92
all 1910
imp 1911 92
imp 1888 1699
imp 1913 92
imp 1914 1587
imp 1914 92
imp 1916 389
imp 1917 92
imp 1915 1918
imp 1919 92
imp 1581 1920
imp 1102 1921
imp 1811 1922
all 1923
all 1924
all 1925
imp 1926 92
imp 1277 1927
imp 1928 92
imp 1929 92
imp 1561 1930
imp 1931 92
imp 1932 92
all 1933
imp 1934 92
imp 1935 92
all 1936
imp 1937 92
imp 1912 1938
imp 1858 1939
all 1940
all 1941
imp 1402 92
all 1943
imp 1944 92
all 1945
all 1946
imp 1694 1587
imp 1694 92
imp 1949 389
imp 1950 92
imp 1948 1951
imp 1952 92
imp 1581 1953
imp 1102 1954
imp 1690 1955
all 1956
all 1957
all 1958
imp 1959 92
imp 1561 1960
imp 1961 92
imp 1962 92
imp 1561 1963
imp 1964 92
imp 1965 92
all 1966
imp 1967 92
imp 1968 92
all 1969
imp 1970 92
all 1971
imp 1756 1587
imp 1756 92
imp 1974 389
imp 1975 92
imp 1973 1976
imp 1977 92
imp 1785 1595
all 1979
all 1980
all 1981
imp 1982 92
imp 1780 1983
imp 1984 92
imp 1985 92
imp 1561 1986
imp 1987 92
imp 1988 92
all 1989
imp 1990 92
imp 1991 92
all 1992
imp 1993 92
imp 1978 1994
imp 1611 1995
all 1996
all 1997
all 1998
all 1999
imp 1815 1587
imp 1815 92
imp 2002 389
imp 2003 92
imp 2001 2004
imp 2005 92
imp 1581 2006
imp 1102 2007
imp 1811 2008
all 2009
all 2010
all 2011
imp 2012 92
imp 1277 2013
imp 2014 92
imp 2015 92
imp 1561 2016
imp 2017 92
imp 2018 92
all 2019
imp 2020 92
imp 2021 92
all 2022
imp 2023 92
imp 2024 92
all 2025
imp 2026 92
all 2027
all 2028
imp 301 92
* 312 0
= 2031 166
imp 2032 92
all 2033
imp 2034 92
imp 2035 471
imp 2030 2036
all 2037
all 2038
all 2039
imp 471 2035
all 2041
all 2042
all 2043
+ 505 0
* 387 761
s 2046
* 2047 8
s 2048
= 2045 2049
imp 2050 92
all 2051
imp 2052 92
* 0 2049
+ 2054 504
= 20 2055
imp 2056 92
all 2057
imp 2058 92
imp 2059 92
imp 2053 2060
imp 2061 92
* 387 1321
= 525 2063
imp 2064 92
all 2065
imp 2066 92
= 269 2063
imp 2068 92
all 2069
imp 2070 92
imp 2071 1587
imp 2071 92
imp 2073 389
imp 2074 92
imp 2072 2075
imp 2076 92
imp 1581 2077
imp 1102 2078
imp 2067 2079
all 2080
all 2081
all 2082
imp 2083 92
imp 2062 2084
imp 2085 92
imp 2086 92
imp 1561 2087
imp 2088 92
imp 2089 92
all 2090
imp 2091 92
imp 2092 92
all 2093
imp 2094 92
* 1403 8
s 2096
= 503 2097
imp 2098 92
all 2099
imp 2100 92
* 0 2097
+ 2102 145
= 20 2103
imp 2104 92
all 2105
imp 2106 92
imp 2107 92
imp 2101 2108
imp 2109 92
= 525 1321
imp 2111 92
all 2112
imp 2113 92
imp 2114 1595
all 2115
all 2116
all 2117
imp 2118 92
imp 2110 2119
imp 2120 92
imp 2121 92
imp 1561 2122
imp 2123 92
imp 2124 92
all 2125
imp 2126 92
imp 2127 92
all 2128
imp 2129 92
= 525 2049
imp 2131 92
all 2132
imp 2133 92
+ 2054 130
= 20 2135
imp 2136 92
all 2137
imp 2138 92
imp 2139 92
imp 2134 2140
imp 2141 92
imp 2071 1699
imp 2143 92
imp 2144 1587
imp 2144 92
imp 2146 389
imp 2147 92
imp 2145 2148
imp 2149 92
imp 1581 2150
imp 1102 2151
imp 2067 2152
all 2153
all 2154
all 2155
imp 2156 92
imp 2142 2157
imp 2158 92
imp 2159 92
imp 1561 2160
imp 2161 92
imp 2162 92
all 2163
imp 2164 92
imp 2165 92
all 2166
imp 2167 92
+ 876 0
= 20 2169
imp 2168 2170
imp 2130 2171
imp 2095 2172
all 2173
all 2174
all 2175
all 2176
imp 932 932
imp 105 2178
all 2179
imp 2180 92
imp 95 2181
imp 2182 92
imp 2183 92
imp 105 2184
imp 2185 92
all 2186
imp 1053 932
imp 1126 2188
all 2189
imp 2190 92
imp 932 2191
imp 2192 92
imp 2193 92
imp 1053 2194
imp 2195 92
imp 1126 932
imp 1053 2197
all 2198
imp 2199 92
imp 1053 2200
imp 2201 92
imp 2202 92
imp 932 2203
imp 2204 92
imp 2196 2205
all 2206
all 2207
all 2208
= 477 130
imp 2210 92
all 2211
imp 2212 92
imp 485 684
imp 2213 2214
all 2215
all 2216
all 2217
all 2218
imp 1009 932
imp 1126 2220
all 2221
imp 2222 92
imp 1126 2223
imp 2224 92
imp 2225 92
imp 1053 2226
imp 2227 92
imp 1053 2220
all 2229
imp 2230 92
imp 1126 2231
imp 2232 92
imp 2233 92
imp 932 2234
imp 2235 92
imp 2228 2236
imp 615 2237
all 2238
all 2239
all 2240
all 2241
= 130 1
= 8 20
imp 2243 2244
= 187 145
imp 2246 92
all 2247
imp 2248 92
+ 477 20
= 2250 130
imp 2251 92
all 2252
imp 2253 92
imp 2254 92
imp 2249 2255
imp 2256 92
imp 1001 2257
imp 2258 92
imp 2245 2259
imp 2260 92
imp 1009 2197
all 2262
imp 2263 92
imp 1053 2264
imp 2265 92
imp 2266 92
imp 1126 2267
imp 2268 92
imp 2236 2269
imp 2261 2270
all 2271
all 2272
all 2273
all 2274
imp 2196 92
all 2276
imp 2277 92
imp 1016 2278
all 2279
all 2280
all 2281
all 2278
all 2283
= 346 504
imp 2285 92
all 2286
imp 2287 92
= 346 145
imp 2289 92
all 2290
imp 2291 92
= 62 761
imp 2293 92
all 2294
imp 2295 92
imp 1009 1126
imp 2296 2297
all 2298
imp 2299 92
imp 2292 2300
imp 2301 92
imp 2302 92
imp 2288 2303
imp 2304 92
* 20 504
= 62 2306
imp 2307 92
all 2308
imp 2309 92
* 20 145
= 62 2311
imp 2312 92
all 2313
imp 2314 92
* 20 130
= 62 2316
imp 2317 92
all 2318
imp 2319 92
imp 2315 2320
imp 2310 2321
imp 2305 2322
all 2323
all 2324
all 2325
all 2326
all 2327
imp 122 471
all 2329
all 2330
imp 932 412
imp 1053 2332
all 2333
= 58 20
imp 2335 92
all 2336
imp 2337 92
= 62 54
imp 2339 92
all 2340
imp 2341 92
imp 932 2342
imp 1053 2343
all 2344
imp 2345 92
imp 100 2346
imp 2347 92
imp 2348 92
imp 2338 2349
imp 2350 92
imp 2334 2351
all 2352
all 2353
imp 1053 412
imp 932 2355
all 2356
= 62 312
imp 2358 92
all 2359
imp 2360 92
imp 2361 1053
imp 1053 2361
imp 2363 92
imp 2362 2364
imp 2365 92
imp 2357 2366
all 2367
all 2368
all 2369
imp 2334 2357
all 2371
all 2372
= 51 8
imp 2374 92
all 2375
imp 2376 92
imp 2377 209
all 2378
imp 932 122
imp 471 2380
all 2381
all 2382
imp 2342 412
all 2384
+ 312 54
= 62 2386
imp 2387 92
all 2388
imp 2389 92
imp 2390 2332
all 2391
all 2392
all 2393
= 62 387
imp 2395 92
all 2396
imp 2397 92
imp 2398 2332
all 2399
imp 2400 895
imp 895 2400
imp 2402 92
imp 2401 2403
imp 2404 92
all 2405
imp 2398 412
imp 932 2407
all 2408
imp 2409 895
imp 895 2409
imp 2411 92
imp 2410 2412
imp 2413 92
all 2414
* 387 20
= 62 2416
imp 2417 92
all 2418
imp 2419 92
imp 2420 932
imp 932 2420
imp 2422 92
imp 2421 2423
imp 2424 92
imp 895 2425
all 2426
all 2427
imp 1565 2152
all 2429
all 2430
all 2431
imp 2432 92
imp 1519 2433
imp 2434 92
imp 2435 92
imp 1561 2436
imp 2437 92
imp 2438 92
all 2439
imp 2440 92
imp 2441 92
all 2442
imp 2443 92
imp 2444 1878
all 2445
all 2446
all 2447
all 2448
imp 302 92
+ 504 130
s 2451
* 2452 8
s 2453
= 503 2454
imp 2455 92
all 2456
imp 2457 92
* 0 2454
+ 2459 145
= 20 2460
imp 2461 92
all 2462
imp 2463 92
imp 2464 92
imp 2458 2465
imp 2466 92
+ 1288 761
= 525 2468
imp 2469 92
all 2470
imp 2471 92
imp 2472 1825
all 2473
all 2474
all 2475
imp 2476 92
imp 2467 2477
imp 2478 92
imp 2479 92
imp 1561 2480
imp 2481 92
imp 2482 92
all 2483
imp 2484 92
imp 2485 92
all 2486
imp 2487 92
all 2488
imp 1938 2489
imp 2450 2490
all 2491
all 2492
imp 1565 1825
all 2494
all 2495
all 2496
imp 2497 92
imp 1519 2498
imp 2499 92
imp 2500 92
imp 1561 2501
imp 2502 92
imp 2503 92
all 2504
imp 2505 92
imp 2506 92
all 2507
imp 2508 92
* 387 504
s 2510
* 2511 8
s 2512
= 525 2513
imp 2514 92
all 2515
imp 2516 92
* 0 2513
+ 2518 130
= 20 2519
imp 2520 92
all 2521
imp 2522 92
imp 2523 92
imp 2517 2524
imp 2525 92
* 387 1288
= 525 2527
imp 2528 92
all 2529
imp 2530 92
= 269 2527
imp 2532 92
all 2533
imp 2534 92
imp 2535 1699
imp 2536 92
imp 2537 1587
imp 2537 92
imp 2539 389
imp 2540 92
imp 2538 2541
imp 2542 92
imp 1581 2543
imp 1102 2544
imp 2531 2545
all 2546
all 2547
all 2548
imp 2549 92
imp 2526 2550
imp 2551 92
imp 2552 92
imp 1561 2553
imp 2554 92
imp 2555 92
all 2556
imp 2557 92
imp 2558 92
all 2559
imp 2560 92
imp 2561 389
imp 2509 2562
imp 2030 2563
all 2564
all 2565
all 2566
imp 2243 92
= 525 2097
imp 2569 92
all 2570
imp 2571 92
+ 2102 130
= 20 2573
imp 2574 92
all 2575
imp 2576 92
imp 2577 92
imp 2572 2578
imp 2579 92
imp 2114 1736
all 2581
all 2582
all 2583
imp 2584 92
imp 2580 2585
imp 2586 92
imp 2587 92
imp 1561 2588
imp 2589 92
imp 2590 92
all 2591
imp 2592 92
imp 2593 92
all 2594
imp 2595 92
imp 2596 2170
imp 2130 2597
imp 2095 2598
imp 2568 2599
all 2600
all 2601
all 2602
all 2603
= 525 1416
imp 2605 92
all 2606
imp 2607 92
+ 1421 130
= 20 2609
imp 2610 92
all 2611
imp 2612 92
imp 2613 92
imp 2608 2614
imp 2615 92
imp 2616 92
imp 1410 2617
imp 2618 92
imp 2619 92
imp 1367 2620
imp 2621 92
imp 2622 92
all 2623
imp 2624 92
imp 2625 92
all 2626
imp 2627 92
* 8 1288
s 2629
+ 2630 0
= 2631 1373
imp 2632 92
all 2633
imp 2634 92
+ 1378 2629
= 145 2636
imp 2637 92
all 2638
imp 2639 92
imp 2640 92
imp 2635 2641
imp 2642 92
imp 970 2643
imp 1485 2644
all 2645
all 2646
imp 1623 92
imp 2647 2648
imp 2649 92
imp 2650 92
imp 1367 2651
imp 2652 92
imp 2653 92
all 2654
imp 2655 92
imp 2656 92
all 2657
imp 2658 92
* 0 130
= 8 2660
imp 2661 92
imp 2659 2662
imp 2663 92
imp 2664 92
all 2665
imp 2666 92
imp 2628 2667
all 2668
all 2669
all 2670
imp 1402 256
all 2672
all 2673
imp 256 2674
all 2675
= 1 891
imp 2677 92
all 2678
imp 2679 92
imp 2680 92
imp 2647 1520
imp 2682 92
imp 2683 92
imp 1367 2684
imp 2685 92
imp 2686 92
all 2687
imp 2688 92
imp 2689 92
all 2690
imp 2691 92
imp 2659 122
imp 2692 2693
all 2694
all 2695
all 2696
all 2697
* 145 1143
s 2699
* 2700 8
s 2701
= 525 2702
imp 2703 92
all 2704
imp 2705 92
* 0 2702
+ 2707 130
= 20 2708
imp 2709 92
all 2710
imp 2711 92
imp 2712 92
imp 2706 2713
imp 2714 92
v n10
* 1143 2716
= 525 2717
imp 2718 92
all 2719
imp 2720 92
= 269 2717
imp 2722 92
all 2723
imp 2724 92
imp 2725 1587
imp 2725 92
imp 2727 389
imp 2728 92
imp 2726 2729
imp 2730 92
imp 1581 2731
imp 1102 2732
imp 2721 2733
all 2734
all 2735
all 2736
imp 2737 92
imp 2715 2738
imp 2739 92
imp 2740 92
imp 1561 2741
imp 2742 92
imp 2743 92
all 2744
imp 2745 92
imp 2746 92
all 2747
imp 2748 92
+ 0 130
* 876 130
= 2750 2751
+ 1403 0
= 2753 2702
imp 2754 92
all 2755
imp 2756 92
+ 2707 761
= 20 2758
imp 2759 92
all 2760
imp 2761 92
imp 2762 92
imp 2757 2763
imp 2764 92
imp 2725 1699
imp 2766 92
imp 2767 1587
imp 2767 92
imp 2769 389
imp 2770 92
imp 2768 2771
imp 2772 92
imp 1581 2773
imp 1102 2774
imp 2721 2775
all 2776
all 2777
all 2778
imp 2779 92
imp 2765 2780
imp 2781 92
imp 2782 92
imp 1561 2783
imp 2784 92
imp 2785 92
all 2786
imp 2787 92
imp 2788 92
all 2789
imp 2790 92
imp 2791 92
imp 2752 2792
imp 2793 92
imp 2749 2794
imp 1531 2795
all 2796
all 2797
all 2798
imp 1912 2799
imp 1858 2800
all 2801
all 2802
= 211 876
imp 1912 2804
imp 1531 2805
all 2806
all 2807
all 2808
imp 2809 92
imp 2803 2810
imp 2811 92
hyp
mp 1549 2813 2813
mp 2803 2813 2813
mp 2809 2815 2813
intro 2816
mp 2812 2814 2817
intro 2818
intro 2819
= 9 0
+ 0 54
+ 8 54
= 2823 0
* 876 54
spec 56 876 2813
= 2822 2825
* 145 54
s 2828
* 2829 8
s 2830
= 1352 2831
imp 2832 92
all 2833
imp 2834 92
* 0 2831
+ 2836 54
= 20 2837
imp 2838 92
all 2839
imp 2840 92
imp 2841 92
imp 2835 2842
imp 2843 92
* 1143 54
= 525 2845
imp 2846 92
all 2847
imp 2848 92
= 269 2845
imp 2850 92
all 2851
imp 2852 92
imp 2853 1699
imp 2854 92
imp 2855 1587
imp 2855 92
imp 2857 389
imp 2858 92
imp 2856 2859
imp 2860 92
imp 1581 2861
imp 1102 2862
imp 2849 2863
all 2864
all 2865
all 2866
imp 2867 92
imp 2844 2868
imp 2869 92
imp 2870 92
imp 1561 2871
imp 2872 92
imp 2873 92
all 2874
imp 2875 92
imp 2876 92
all 2877
imp 2878 92
imp 2879 92
imp 2827 2880
= 525 2831
imp 2882 92
all 2883
imp 2884 92
+ 2836 130
= 20 2886
imp 2887 92
all 2888
imp 2889 92
imp 2890 92
imp 2885 2891
imp 2892 92
imp 2853 1587
imp 2853 92
imp 2895 389
imp 2896 92
imp 2894 2897
imp 2898 92
imp 1581 2899
imp 1102 2900
imp 2849 2901
all 2902
all 2903
all 2904
imp 2905 92
imp 2893 2906
imp 2907 92
imp 2908 92
imp 1561 2909
imp 2910 92
imp 2911 92
all 2912
imp 2913 92
imp 2914 92
all 2915
imp 2916 92
= 187 1288
imp 2918 92
all 2919
imp 2920 92
imp 2921 1501
all 2922
all 2923
= 2045 2097
imp 2925 92
all 2926
imp 2927 92
+ 2102 504
= 20 2929
imp 2930 92
all 2931
imp 2932 92
imp 2933 92
imp 2928 2934
imp 2935 92
imp 2936 92
imp 2924 2937
imp 2938 92
imp 2939 92
imp 1367 2940
imp 2941 92
imp 2942 92
all 2943
imp 2944 92
imp 2945 92
all 2946
imp 2947 92
* 504 54
s 2949
* 2950 8
s 2951
= 525 2952
imp 2953 92
all 2954
imp 2955 92
* 0 2952
+ 2957 130
= 20 2958
imp 2959 92
all 2960
imp 2961 92
imp 2962 92
imp 2956 2963
imp 2964 92
* 1288 54
= 525 2966
imp 2967 92
all 2968
imp 2969 92
= 269 2966
imp 2971 92
all 2972
imp 2973 92
imp 2974 1587
imp 2974 92
imp 2976 389
imp 2977 92
imp 2975 2978
imp 2979 92
imp 1581 2980
imp 1102 2981
imp 2970 2982
all 2983
all 2984
all 2985
imp 2986 92
imp 2965 2987
imp 2988 92
imp 2989 92
imp 1561 2990
imp 2991 92
imp 2992 92
all 2993
imp 2994 92
imp 2995 92
all 2996
imp 2997 92
* 2416 54
= 2822 2999
= 1352 2952
imp 3001 92
all 3002
imp 3003 92
+ 2957 54
= 20 3005
imp 3006 92
all 3007
imp 3008 92
imp 3009 92
imp 3004 3010
imp 3011 92
imp 2974 1699
imp 3013 92
imp 3014 1587
imp 3014 92
imp 3016 389
imp 3017 92
imp 3015 3018
imp 3019 92
imp 1581 3020
imp 1102 3021
imp 2970 3022
all 3023
all 3024
all 3025
imp 3026 92
imp 3012 3027
imp 3028 92
imp 3029 92
imp 1561 3030
imp 3031 92
imp 3032 92
all 3033
imp 3034 92
imp 3035 92
all 3036
imp 3037 92
imp 3038 92
imp 3000 3039
imp 3040 92
imp 2998 3041
imp 2948 3042
= 187 1321
imp 3044 92
all 3045
imp 3046 92
imp 3047 1501
all 3048
all 3049
s 1143
* 3051 8
s 3052
= 503 3053
imp 3054 92
all 3055
imp 3056 92
* 0 3053
+ 3058 145
= 20 3059
imp 3060 92
all 3061
imp 3062 92
imp 3063 92
imp 3057 3064
imp 3065 92
imp 3066 92
imp 3050 3067
imp 3068 92
imp 3069 92
imp 1367 3070
imp 3071 92
imp 3072 92
all 3073
imp 3074 92
imp 3075 92
all 3076
imp 3077 92
imp 2881 92
imp 2917 3079
imp 3078 3080
all 3081
imp 1531 3080
all 3083
all 3084
s 876
= 1352 3086
imp 3087 92
all 3088
imp 3089 92
* 0 3086
+ 3091 54
= 20 3092
imp 3093 92
all 3094
imp 3095 92
imp 3096 92
imp 3090 3097
imp 3098 92
= 525 54
imp 3100 92
all 3101
imp 3102 92
= 269 54
imp 3104 92
all 3105
imp 3106 92
imp 3107 1587
imp 3107 92
imp 3109 389
imp 3110 92
imp 3108 3111
imp 3112 92
imp 1581 3113
imp 1102 3114
imp 3103 3115
all 3116
all 3117
all 3118
imp 3119 92
imp 3099 3120
imp 3121 92
imp 3122 92
imp 1561 3123
imp 3124 92
imp 3125 92
all 3126
imp 3127 92
imp 3128 92
all 3129
imp 3130 92
= 54 891
imp 3132 92
all 3133
imp 3134 92
= 525 3086
imp 3136 92
all 3137
imp 3138 92
+ 3091 130
= 20 3140
imp 3141 92
all 3142
imp 3143 92
imp 3144 92
imp 3139 3145
imp 3146 92
imp 3147 3120
imp 3148 92
imp 3149 92
imp 1561 3150
imp 3151 92
imp 3152 92
all 3153
imp 3154 92
imp 3155 92
all 3156
imp 3157 92
= 2753 2831
imp 3159 92
all 3160
imp 3161 92
+ 2836 761
= 20 3163
imp 3164 92
all 3165
imp 3166 92
imp 3167 92
imp 3162 3168
imp 3169 92
imp 3170 2868
imp 3171 92
imp 3172 92
imp 1561 3173
imp 3174 92
imp 3175 92
all 3176
imp 3177 92
imp 3178 92
all 3179
imp 3180 92
imp 3181 92
imp 2752 3182
imp 3183 92
imp 2917 3184
imp 1531 3185
all 3186
all 3187
all 3188
imp 3158 3189
imp 3135 3190
spec 2802 54 2813
spec 3191 54 3192
* 387 1
+ 3194 54
= 54 3195
spec 3133 1 2813
= 0 3195
= 3195 0
+ 1 54
spec 6 54 2813
= 3195 2822
= 3194 0
+ 54 54
* 3204 1
mul0 3204
law 3206
* 0 1
= 3194 3208
= 0 3204
= 3204 0
+ 54 1
s 3212
= 3213 211
add0 54
law 3215
refl 3213
law 3217
subst 3214 3212 54 3216 3218
addS 54 1
law 3220
subst 3211 3213 387 3219 3221
refl 3204
law 3223
subst 3210 3204 387 3222 3224
refl 3194
law 3226
subst 3209 387 3204 3225 3227
subst 3203 3205 1 3207 3228
refl 3195
law 3230
subst 3202 3194 1 3229 3231
subst 3199 3200 54 3201 3232
subst 3198 3195 54 3233 3231
mp 3196 3197 3234
intro 3235
mp 3135 3193 3236
= 58 54
imp 3238 92
all 3239
imp 3240 92
= 54 3200
imp 3241 3242
imp 3241 92
= 54 1
imp 3244 3245
imp 3246 92
imp 3243 3247
imp 3248 92
imp 1690 3115
all 3250
all 3251
all 3252
imp 3253 92
imp 1561 3254
imp 3255 92
imp 3256 92
imp 1561 3257
imp 3258 92
imp 3259 92
all 3260
imp 3261 92
imp 3262 92
all 3263
imp 3264 92
= 0 3200
imp 3241 3266
imp 3244 209
imp 3268 92
imp 3267 3269
imp 3270 92
imp 3271 3158
imp 3265 3272
= 503 1354
imp 3274 92
all 3275
imp 3276 92
+ 1359 145
= 20 3278
imp 3279 92
all 3280
imp 3281 92
imp 3282 92
imp 3277 3283
imp 3284 92
imp 3285 3254
imp 3286 92
imp 3287 92
imp 1561 3288
imp 3289 92
imp 3290 92
all 3291
imp 3292 92
imp 3293 92
all 3294
imp 3295 92
= 0 2823
imp 3241 3297
imp 3244 389
imp 3299 92
imp 3298 3300
imp 3301 92
imp 3302 3158
imp 3296 3303
all 3304
imp 1565 3115
all 3306
all 3307
all 3308
imp 3309 92
imp 1519 3310
imp 3311 92
imp 3312 92
imp 1561 3313
imp 3314 92
imp 3315 92
all 3316
imp 3317 92
imp 3318 92
all 3319
imp 3320 92
imp 1785 3115
all 3322
all 3323
all 3324
imp 3325 92
imp 1780 3326
imp 3327 92
imp 3328 92
imp 1561 3329
imp 3330 92
imp 3331 92
all 3332
imp 3333 92
imp 3334 92
all 3335
imp 3336 92
imp 3113 3337
imp 3321 3338
all 3339
all 3340
spec 1999 54 2813
spec 3341 1 3342
spec 3305 1 3343
spec 3273 54 3344
spec 1971 54 2813
mp 3265 3345 3346
refl 3200
law 3348
subst 3266 3200 54 3201 3349
intro 3350
mp 3243 2813 3351
spec 100 54 2813
mp 3241 2813 3353
intro 3354
dne 3355
intro 3356
mp 3246 3352 3357
intro 3358
mp 3249 3347 3359
mp 3131 3237 3360
spec 3085 20 3361
spec 3082 8 3362
spec 3043 0 3363
mp 1531 3364 2813
* 264 8
s 3366
= 503 3367
imp 3368 92
all 3369
imp 3370 92
* 0 3367
+ 3372 145
= 20 3373
imp 3374 92
all 3375
imp 3376 92
imp 3377 92
imp 3371 3378
imp 3379 92
= 525 761
imp 3381 92
all 3382
imp 3383 92
imp 3384 1955
all 3385
all 3386
all 3387
imp 3388 92
imp 3380 3389
imp 3390 92
imp 3391 92
imp 1561 3392
imp 3393 92
imp 3394 92
all 3395
imp 3396 92
imp 3397 92
all 3398
imp 3399 92
* 8 54
* 20 54
= 0 3402
spec 56 8 2813
refl 3401
law 3405
subst 3403 3401 8 3404 3406
subst 3400 8 3401 3407 2813
mp 2917 3365 3408
mp 2827 2813 2813
intro 3410
intro 3411
mp 2881 3409 3412
intro 3413
dne 3414
subst 2824 2825 876 2826 3415
spec 18 0 2813
spec 17 54 3417
refl 2822
law 3419
subst 3297 2822 252 3418 3420
s 2
+ 8 1
s 3423
= 3424 211
add0 0
law 3426
refl 3422
law 3428
subst 3425 2 0 3427 3429
addS 0 1
law 3431
subst 2824 3422 211 3430 3432
subst 3297 2822 211 3433 3420
subst 2821 2822 252 3418 3434
subst 2821 252 2822 3421 3435
subst 2821 2822 876 3416 3436
intro 3437
intro 3438
gen 3439
gen 3440
gen 3441
mp 2809 2820 3442
intro 3443
= 187 3051
imp 3445 92
all 3446
imp 3447 92
imp 3448 1501
all 3449
all 3450
= 503 1767
imp 3452 92
all 3453
imp 3454 92
+ 1772 145
= 20 3456
imp 3457 92
all 3458
imp 3459 92
imp 3460 92
imp 3455 3461
imp 3462 92
imp 3463 92
imp 3451 3464
imp 3465 92
imp 3466 92
imp 1367 3467
imp 3468 92
imp 3469 92
all 3470
imp 3471 92
imp 3472 92
all 3473
imp 3474 92
imp 3475 2795
all 3476
all 3477
imp 2798 3478
all 3479
imp 1449 1501
all 3481
all 3482
imp 3285 92
imp 3483 3484
imp 3485 92
imp 3486 92
imp 1367 3487
imp 3488 92
imp 3489 92
all 3490
imp 3491 92
imp 3492 92
all 3493
imp 3494 92
* 145 761
s 3496
* 3497 8
s 3498
= 525 3499
imp 3500 92
all 3501
imp 3502 92
* 0 3499
+ 3504 130
= 20 3505
imp 3506 92
all 3507
imp 3508 92
imp 3509 92
imp 3503 3510
imp 3511 92
* 1143 1321
= 525 3513
imp 3514 92
all 3515
imp 3516 92
= 269 3513
imp 3518 92
all 3519
imp 3520 92
imp 3521 1587
imp 3521 92
imp 3523 389
imp 3524 92
imp 3522 3525
imp 3526 92
imp 1581 3527
imp 1102 3528
imp 3517 3529
all 3530
all 3531
all 3532
imp 3533 92
imp 3512 3534
imp 3535 92
imp 3536 92
imp 1561 3537
imp 3538 92
imp 3539 92
all 3540
imp 3541 92
imp 3542 92
all 3543
imp 3544 92
* 876 20
= 45 3546
= 2045 3499
imp 3548 92
all 3549
imp 3550 92
+ 3504 504
= 20 3552
imp 3553 92
all 3554
imp 3555 92
imp 3556 92
imp 3551 3557
imp 3558 92
imp 3521 1699
imp 3560 92
imp 3561 1587
imp 3561 92
imp 3563 389
imp 3564 92
imp 3562 3565
imp 3566 92
imp 1581 3567
imp 1102 3568
imp 3517 3569
all 3570
all 3571
all 3572
imp 3573 92
imp 3559 3574
imp 3575 92
imp 3576 92
imp 1561 3577
imp 3578 92
imp 3579 92
all 3580
imp 3581 92
imp 3582 92
all 3583
imp 3584 92
imp 3585 92
imp 3547 3586
imp 3587 92
imp 3545 3588
imp 3495 3589
all 3590
all 3591
ind 2798
= 656 0
+ 20 20
+ 130 130
= 3596 0
* 387 130
= 3598 0
* 387 54
* 3600 20
* 3600 130
* 399 130
= 3602 3603
imp 3483 1672
imp 3605 92
imp 3606 92
imp 1367 3607
imp 3608 92
imp 3609 92
all 3610
imp 3611 92
imp 3612 92
all 3613
imp 3614 92
imp 3615 412
spec 1685 387 2813
spec 3616 8 3617
mp 3495 3618 2813
refl 8
law 3620
subst 364 8 54 3619 3621
refl 3601
law 3623
subst 3604 54 8 3622 3624
= 0 3602
= 3602 0
* 3204 20
* 3204 130
= 3629 0
* 54 20
+ 3631 3631
* 54 130
+ 3633 3633
= 3634 0
+ 20 3631
+ 130 3633
= 3637 131
spec 59 20 2813
refl 3636
law 3640
subst 3638 3631 20 3639 3641
+ 0 3633
= 3634 3643
refl 3632
law 3645
subst 3644 3631 20 3639 3646
subst 3635 3636 3595 3642 3647
* 3204 0
+ 58 58
= 3649 3650
+ 54 8
* 3652 0
+ 58 62
= 3653 3654
all 3655
spec 83 54 2813
spec 3656 54 3657
spec 3651 20 3658
subst 3630 3632 3595 3648 3659
= 3602 2660
= 3600 0
* 3204 54
= 3663 0
* 54 54
+ 3665 3665
= 3666 0
+ 54 3665
= 3668 252
spec 59 54 2813
refl 3668
law 3671
subst 3669 3665 54 3670 3672
+ 0 3665
= 3666 3674
refl 3666
law 3676
subst 3675 3665 54 3670 3677
subst 3667 3668 3204 3673 3678
spec 3651 54 3658
subst 3664 3666 3204 3679 3680
= 3600 55
refl 3600
law 3683
subst 3682 387 3204 3225 3684
subst 3662 3663 3204 3681 3685
subst 3661 3600 3204 3686 3624
subst 3627 3628 3595 3660 3687
subst 3626 3601 3595 3688 3624
= 3598 2660
refl 2416
law 3691
subst 3690 387 3204 3225 3692
subst 3599 3628 3595 3660 3693
subst 3599 3595 3601 3689 3694
subst 3599 3601 3546 3625 3695
= 0 3598
subst 3697 2416 3595 3694 3692
subst 3597 2416 3546 3696 3698
= 656 2750
imp 2936 2119
imp 3701 92
imp 3702 92
imp 1561 3703
imp 3704 92
imp 3705 92
all 3706
imp 3707 92
imp 3708 92
all 3709
imp 3710 92
imp 2580 2119
imp 3712 92
imp 3713 92
imp 1561 3714
imp 3715 92
imp 3716 92
all 3717
imp 3718 92
imp 3719 92
all 3720
imp 3721 92
= 525 2716
imp 3723 92
all 3724
imp 3725 92
= 269 2716
imp 3727 92
all 3728
imp 3729 92
imp 3730 1587
imp 3730 92
imp 3732 389
imp 3733 92
imp 3731 3734
imp 3735 92
imp 1581 3736
imp 1102 3737
imp 3726 3738
all 3739
all 3740
all 3741
imp 3742 92
imp 3066 3743
imp 3744 92
imp 3745 92
imp 1561 3746
imp 3747 92
imp 3748 92
all 3749
imp 3750 92
imp 3751 92
all 3752
imp 3753 92
= 525 3053
imp 3755 92
all 3756
imp 3757 92
+ 3058 130
= 20 3759
imp 3760 92
all 3761
imp 3762 92
imp 3763 92
imp 3758 3764
imp 3765 92
imp 3766 3743
imp 3767 92
imp 3768 92
imp 1561 3769
imp 3770 92
imp 3771 92
all 3772
imp 3773 92
imp 3774 92
all 3775
imp 3776 92
imp 3777 122
imp 3754 3778
* 1781 8
s 3780
= 503 3781
imp 3782 92
all 3783
imp 3784 92
* 0 3781
+ 3786 145
= 20 3787
imp 3788 92
all 3789
imp 3790 92
imp 3791 92
imp 3785 3792
imp 3793 92
v n11
= 525 3795
imp 3796 92
all 3797
imp 3798 92
= 269 3795
imp 3800 92
all 3801
imp 3802 92
imp 3803 1587
imp 3803 92
imp 3805 389
imp 3806 92
imp 3804 3807
imp 3808 92
imp 1581 3809
imp 1102 3810
imp 3799 3811
all 3812
all 3813
all 3814
imp 3815 92
imp 3794 3816
imp 3817 92
imp 3818 92
imp 1561 3819
imp 3820 92
imp 3821 92
all 3822
imp 3823 92
imp 3824 92
all 3825
imp 3826 92
= 525 3781
imp 3828 92
all 3829
imp 3830 92
+ 3786 130
= 20 3832
imp 3833 92
all 3834
imp 3835 92
imp 3836 92
imp 3831 3837
imp 3838 92
imp 3839 3816
imp 3840 92
imp 3841 92
imp 1561 3842
imp 3843 92
imp 3844 92
all 3845
imp 3846 92
imp 3847 92
all 3848
imp 3849 92
imp 3850 122
imp 3827 3851
all 3852
v n12
= 269 3854
imp 3855 92
all 3856
imp 3857 92
imp 3858 1587
imp 3858 92
imp 3860 389
imp 3861 92
imp 3859 3862
imp 3863 92
imp 1581 3864
imp 1102 3865
imp 1565 3866
all 3867
all 3868
all 3869
imp 3870 92
imp 1519 3871
imp 3872 92
imp 3873 92
imp 1561 3874
imp 3875 92
imp 3876 92
all 3877
imp 3878 92
imp 3879 92
all 3880
imp 3881 92
imp 1623 3871
imp 3883 92
imp 3884 92
imp 1561 3885
imp 3886 92
imp 3887 92
all 3888
imp 3889 92
imp 3890 92
all 3891
imp 3892 92
imp 3893 122
imp 3882 3894
all 3895
all 3896
spec 1639 130 2813
spec 3897 130 3898
spec 3853 0 3899
spec 3779 20 3900
* 8 130
= 2311 0
spec 59 130 2813
* 0 145
= 2311 3905
refl 3902
law 3907
subst 3906 8 54 3619 3908
subst 3903 3633 130 3904 3909
subst 3400 3902 130 3910 2813
mp 3722 3901 3911
mp 3711 3912 2813
refl 45
law 3914
subst 3700 0 20 3913 3915
subst 3594 3595 3546 3699 3916
mp 3547 2813 3917
= 2753 3367
imp 3919 92
all 3920
imp 3921 92
+ 3372 761
= 20 3923
imp 3924 92
all 3925
imp 3926 92
imp 3927 92
imp 3922 3928
imp 3929 92
imp 3384 1709
all 3931
all 3932
all 3933
imp 3934 92
imp 3930 3935
imp 3936 92
imp 3937 92
imp 1561 3938
imp 3939 92
imp 3940 92
all 3941
imp 3942 92
imp 3943 92
all 3944
imp 3945 92
= 0 2311
subst 3947 3902 130 3910 3908
= 504 891
imp 3949 92
all 3950
imp 3951 92
imp 3730 1699
imp 3953 92
imp 3954 1587
imp 3954 92
imp 3956 389
imp 3957 92
imp 3955 3958
imp 3959 92
imp 1581 3960
imp 1102 3961
imp 3726 3962
all 3963
all 3964
all 3965
imp 3966 92
imp 3766 3967
imp 3968 92
imp 3969 92
imp 1561 3970
imp 3971 92
imp 3972 92
all 3973
imp 3974 92
imp 3975 92
all 3976
imp 3977 92
imp 3777 3978
imp 3952 3979
spec 1941 130 2813
spec 3980 20 3981
mp 1866 3982 2813
mp 3711 3983 2813
subst 3946 130 3902 3948 3984
mp 3585 3918 3985
intro 3986
intro 3987
intro 3988
gen 3989
gen 3990
mp 3592 3593 3991
imp 2580 92
imp 2924 3993
imp 3994 92
imp 3995 92
imp 1367 3996
imp 3997 92
imp 3998 92
all 3999
imp 4000 92
imp 4001 92
all 4002
imp 4003 92
imp 4004 92
all 4005
imp 1281 1501
all 4007
all 4008
imp 4009 1391
imp 4010 92
imp 4011 92
imp 1367 4012
imp 4013 92
imp 4014 92
all 4015
imp 4016 92
imp 4017 92
all 4018
imp 4019 92
imp 4020 92
all 4021
imp 4022 92
spec 1946 387 2813
spec 4023 20 4024
+ 8 145
* 2416 145
= 4026 4027
+ 3051 0
* 504 1288
s 4030
* 4031 8
s 4032
= 4029 4033
imp 4034 92
all 4035
imp 4036 92
* 0 4033
+ 4038 1143
= 20 4039
imp 4040 92
all 4041
imp 4042 92
imp 4043 92
imp 4037 4044
imp 4045 92
* 1288 3795
= 525 4047
imp 4048 92
all 4049
imp 4050 92
= 269 4047
imp 4052 92
all 4053
imp 4054 92
imp 4055 1699
imp 4056 92
imp 4057 1587
imp 4057 92
imp 4059 389
imp 4060 92
imp 4058 4061
imp 4062 92
imp 1581 4063
imp 1102 4064
imp 4051 4065
all 4066
all 4067
all 4068
imp 4069 92
imp 4046 4070
imp 4071 92
imp 4072 92
imp 1561 4073
imp 4074 92
imp 4075 92
all 4076
imp 4077 92
imp 4078 92
all 4079
imp 4080 92
imp 4081 92
imp 4028 4082
imp 4083 92
* 145 1321
s 4085
* 4086 8
s 4087
= 525 4088
imp 4089 92
all 4090
imp 4091 92
* 0 4088
+ 4093 130
= 20 4094
imp 4095 92
all 4096
imp 4097 92
imp 4098 92
imp 4092 4099
imp 4100 92
* 1143 3854
= 525 4102
imp 4103 92
all 4104
imp 4105 92
= 269 4102
imp 4107 92
all 4108
imp 4109 92
imp 4110 1587
imp 4110 92
imp 4112 389
imp 4113 92
imp 4111 4114
imp 4115 92
imp 1581 4116
imp 1102 4117
imp 4106 4118
all 4119
all 4120
all 4121
imp 4122 92
imp 4101 4123
imp 4124 92
imp 4125 92
imp 1561 4126
imp 4127 92
imp 4128 92
all 4129
imp 4130 92
imp 4131 92
all 4132
imp 4133 92
imp 4134 92
all 4135
v n13
* 1288 4137
= 269 4138
imp 4139 92
all 4140
imp 4141 92
imp 4142 1587
imp 4142 92
imp 4144 389
imp 4145 92
imp 4143 4146
imp 4147 92
imp 1581 4148
imp 1102 4149
imp 1811 4150
all 4151
all 4152
all 4153
imp 4154 92
imp 1277 4155
imp 4156 92
imp 4157 92
imp 1561 4158
imp 4159 92
imp 4160 92
all 4161
imp 4162 92
imp 4163 92
all 4164
imp 4165 92
imp 4166 92
all 4167
imp 4168 92
* 0 504
spec 2028 4170 2813
spec 4169 4170 4171
+ 20 504
* 3598 504
= 4173 4174
+ 1781 0
* 761 1321
s 4177
* 4178 8
s 4179
= 4176 4180
imp 4181 92
all 4182
imp 4183 92
* 0 4180
+ 4185 1288
= 20 4186
imp 4187 92
all 4188
imp 4189 92
imp 4190 92
imp 4184 4191
imp 4192 92
* 1321 3854
= 525 4194
imp 4195 92
all 4196
imp 4197 92
= 269 4194
imp 4199 92
all 4200
imp 4201 92
imp 4202 1699
imp 4203 92
imp 4204 1587
imp 4204 92
imp 4206 389
imp 4207 92
imp 4205 4208
imp 4209 92
imp 1581 4210
imp 1102 4211
imp 4198 4212
all 4213
all 4214
all 4215
imp 4216 92
imp 4193 4217
imp 4218 92
imp 4219 92
imp 1561 4220
imp 4221 92
imp 4222 92
all 4223
imp 4224 92
imp 4225 92
all 4226
imp 4227 92
imp 4228 92
imp 4175 4229
imp 4230 92
+ 0 504
* 876 504
= 4232 4233
= 4176 4088
imp 4235 92
all 4236
imp 4237 92
+ 4093 1288
= 20 4239
imp 4240 92
all 4241
imp 4242 92
imp 4243 92
imp 4238 4244
imp 4245 92
imp 4110 1699
imp 4247 92
imp 4248 1587
imp 4248 92
imp 4250 389
imp 4251 92
imp 4249 4252
imp 4253 92
imp 1581 4254
imp 1102 4255
imp 4106 4256
all 4257
all 4258
all 4259
imp 4260 92
imp 4246 4261
imp 4262 92
imp 4263 92
imp 1561 4264
imp 4265 92
imp 4266 92
all 4267
imp 4268 92
imp 4269 92
all 4270
imp 4271 92
imp 4272 92
imp 4234 4273
imp 4274 92
+ 130 761
= 4276 0
+ 399 504
+ 4278 504
+ 876 761
+ 4280 761
= 4281 0
* 387 4232
+ 8 761
* 387 4284
= 4285 0
* 387 4233
* 2416 761
* 387 4288
= 4289 0
* 387 1486
* 4291 504
* 20 387
* 387 4293
* 4294 761
* 399 761
= 4295 4296
= 0 145
s 1321
= 187 4299
imp 4300 92
all 4301
imp 4302 92
imp 4303 1501
all 4304
all 4305
* 145 387
s 4307
+ 4308 0
s 3051
* 4310 8
s 4311
= 4309 4312
imp 4313 92
all 4314
imp 4315 92
* 0 4312
+ 4317 4307
= 20 4318
imp 4319 92
all 4320
imp 4321 92
imp 4322 92
imp 4316 4323
imp 4324 92
imp 4325 92
imp 4306 4326
imp 4327 92
imp 4328 92
imp 1367 4329
imp 4330 92
imp 4331 92
all 4332
imp 4333 92
imp 4334 92
all 4335
imp 4336 92
= 2753 4312
imp 4338 92
all 4339
imp 4340 92
+ 4317 761
= 20 4342
imp 4343 92
all 4344
imp 4345 92
imp 4346 92
imp 4341 4347
imp 4348 92
imp 4349 92
imp 4306 4350
imp 4351 92
imp 4352 92
imp 1367 4353
imp 4354 92
imp 4355 92
all 4356
imp 4357 92
imp 4358 92
all 4359
imp 4360 92
s 2716
= 187 4362
imp 4363 92
all 4364
imp 4365 92
imp 4366 1501
all 4367
all 4368
s 1781
* 4370 8
s 4371
= 4029 4372
imp 4373 92
all 4374
imp 4375 92
* 0 4372
+ 4377 1143
= 20 4378
imp 4379 92
all 4380
imp 4381 92
imp 4382 92
imp 4376 4383
imp 4384 92
imp 4385 92
imp 4369 4386
imp 4387 92
imp 4388 92
imp 1367 4389
imp 4390 92
imp 4391 92
all 4392
imp 4393 92
imp 4394 92
all 4395
imp 4396 92
= 525 4372
imp 4398 92
all 4399
imp 4400 92
+ 4377 130
= 20 4402
imp 4403 92
all 4404
imp 4405 92
imp 4406 92
imp 4401 4407
imp 4408 92
imp 4409 92
imp 4369 4410
imp 4411 92
imp 4412 92
imp 1367 4413
imp 4414 92
imp 4415 92
all 4416
imp 4417 92
imp 4418 92
all 4419
imp 4420 92
= 145 0
imp 4421 4422
imp 4397 4423
s 3795
= 187 4425
imp 4426 92
all 4427
imp 4428 92
imp 4429 1501
all 4430
all 4431
s 4299
* 4433 8
s 4434
= 503 4435
imp 4436 92
all 4437
imp 4438 92
* 0 4435
+ 4440 145
= 20 4441
imp 4442 92
all 4443
imp 4444 92
imp 4445 92
imp 4439 4446
imp 4447 92
imp 4448 92
imp 4432 4449
imp 4450 92
imp 4451 92
imp 1367 4452
imp 4453 92
imp 4454 92
all 4455
imp 4456 92
imp 4457 92
all 4458
imp 4459 92
= 525 4435
imp 4461 92
all 4462
imp 4463 92
+ 4440 130
= 20 4465
imp 4466 92
all 4467
imp 4468 92
imp 4469 92
imp 4464 4470
imp 4471 92
imp 4472 92
imp 4432 4473
imp 4474 92
imp 4475 92
imp 1367 4476
imp 4477 92
imp 4478 92
all 4479
imp 4480 92
imp 4481 92
all 4482
imp 4483 92
imp 4484 122
imp 4460 4485
all 4486
imp 1504 2648
imp 4488 92
imp 4489 92
imp 1367 4490
imp 4491 92
imp 4492 92
all 4493
imp 4494 92
imp 4495 92
all 4496
imp 4497 92
imp 4498 122
imp 1531 4499
all 4500
all 4501
spec 2697 387 2813
spec 4502 502 4503
spec 4487 130 4504
spec 4424 1486 4505
mp 4361 4506 2813
= 187 2716
imp 4508 92
all 4509
imp 4510 92
imp 4511 1501
all 4512
all 4513
imp 3839 92
imp 4514 4515
imp 4516 92
imp 4517 92
imp 1367 4518
imp 4519 92
imp 4520 92
all 4521
imp 4522 92
imp 4523 92
all 4524
imp 4525 92
* 130 387
s 4527
+ 4528 0
= 4529 4372
imp 4530 92
all 4531
imp 4532 92
+ 4377 4527
= 20 4534
imp 4535 92
all 4536
imp 4537 92
imp 4538 92
imp 4533 4539
imp 4540 92
imp 4541 92
imp 4369 4542
imp 4543 92
imp 4544 92
imp 1367 4545
imp 4546 92
imp 4547 92
all 4548
imp 4549 92
imp 4550 92
all 4551
imp 4552 92
imp 4526 4553
imp 1407 1501
all 4555
all 4556
= 4529 1416
imp 4558 92
all 4559
imp 4560 92
+ 1421 4527
= 20 4562
imp 4563 92
all 4564
imp 4565 92
imp 4566 92
imp 4561 4567
imp 4568 92
imp 4569 92
imp 4557 4570
imp 4571 92
imp 4572 92
imp 1367 4573
imp 4574 92
imp 4575 92
all 4576
imp 4577 92
imp 4578 92
all 4579
imp 4580 92
imp 4020 4581
all 4582
spec 1444 387 2813
spec 4583 145 4584
spec 4554 8 4585
mp 3078 4586 2813
mp 4337 4507 4587
refl 130
law 4589
subst 4298 130 1486 4588 4590
refl 4292
law 4592
subst 4297 1486 130 4591 4593
+ 1450 1450
+ 1450 4595
+ 1450 4596
= 0 4295
= 4295 0
+ 8 8
+ 8 4600
+ 8 4601
* 4602 504
+ 20 3595
+ 20 4604
* 4605 761
= 4606 0
* 4601 504
+ 1450 4608
* 20 761
* 4604 761
+ 4610 4611
+ 4610 0
= 4612 4613
= 4611 0
* 4600 504
+ 1450 4616
* 3595 761
+ 4610 4618
= 4619 4613
* 3595 0
+ 73 73
= 4621 4622
* 153 0
+ 346 62
= 4624 4625
all 4626
spec 83 8 2813
spec 4627 8 4628
spec 4623 504 4629
refl 4617
law 4631
subst 4620 4616 4595 4630 4632
* 4604 0
+ 73 4621
= 4634 4635
spec 4627 4600 4628
spec 4636 504 4637
subst 4615 4617 4596 4633 4638
refl 4609
law 4640
subst 4614 4608 4596 4639 4641
* 4605 0
+ 73 4634
= 4643 4644
spec 4627 4601 4628
spec 4645 504 4646
subst 4607 4609 4597 4642 4647
* 0 761
= 4295 4649
= 4294 0
* 3204 4600
* 3204 3595
= 4653 0
+ 4600 4600
+ 3595 0
+ 20 28
= 4656 4657
+ 130 11
= 177 4659
all 4660
spec 26 8 2813
spec 4661 8 4662
spec 4658 4600 4663
* 54 4600
+ 4665 4665
* 54 3595
+ 4667 4667
= 4668 0
+ 4600 4665
+ 3595 4667
= 4671 4656
= 4667 0
+ 1353 1353
= 3632 0
+ 8 1353
= 3636 28
spec 59 8 2813
refl 4676
law 4679
subst 4677 1353 8 4678 4680
+ 0 3631
= 3632 4682
refl 4674
law 4684
subst 4683 1353 8 4678 4685
subst 4675 4676 4600 4681 4686
* 54 28
+ 3631 58
= 4688 4689
* 54 11
+ 1353 58
= 4691 4692
all 4693
spec 77 54 2813
spec 4694 8 4695
spec 4690 8 4696
subst 4673 4674 4600 4687 4697
refl 4670
law 4699
subst 4672 4665 4600 4698 4700
+ 0 4667
= 4668 4702
refl 4666
law 4704
subst 4703 4665 4600 4698 4705
subst 4669 4670 4655 4701 4706
spec 3651 4600 3658
subst 4654 4666 4655 4707 4708
subst 4654 4655 4602 4664 4709
* 3204 1486
* 3204 4293
= 4712 3649
= 4293 0
* 8 3204
* 20 3204
= 4716 0
+ 3401 3401
+ 3402 3402
= 4719 0
+ 8 3401
+ 20 3402
= 4722 28
refl 4721
law 4724
subst 4723 3401 8 3404 4725
+ 0 3402
= 4719 4727
refl 4718
law 4729
subst 4728 3401 8 3404 4730
subst 4720 4721 4600 4726 4731
* 20 252
+ 3402 73
= 4733 4734
* 130 11
+ 166 346
= 4736 4737
all 4738
spec 77 8 2813
spec 4739 54 4740
spec 4735 54 4741
subst 4717 4718 4600 4732 4742
= 4293 73
refl 1486
law 4745
subst 4744 387 3204 3225 4746
subst 4714 4715 4600 4743 4747
refl 4711
law 4749
subst 4713 1486 4600 4748 4750
* 0 4293
= 4294 4752
refl 4291
law 4754
subst 4753 387 3204 3225 4755
subst 4651 4711 4652 4751 4756
subst 4651 4652 4602 4710 4757
subst 4650 4291 4602 4758 4593
subst 4599 4603 4597 4648 4759
subst 4598 4292 4597 4760 4593
* 3204 4595
+ 4610 4610
* 3204 4763
= 4764 0
+ 4595 4595
+ 4763 0
+ 4610 4613
= 4767 4768
* 130 1143
+ 4770 8
+ 4771 0
+ 4770 11
= 4772 4773
all 4774
spec 26 1450 2813
spec 4775 1450 4776
spec 4769 4595 4777
* 54 4595
+ 4779 4779
* 54 4763
+ 4781 4781
= 4782 0
+ 4595 4779
+ 4763 4781
= 4785 4767
= 4781 0
* 54 1450
+ 4788 4788
* 54 4610
+ 4790 4790
= 4791 0
+ 1450 4788
+ 4610 4790
= 4794 4613
spec 59 1450 2813
refl 4793
law 4797
subst 4795 4788 1450 4796 4798
+ 0 4790
= 4791 4800
refl 4789
law 4802
subst 4801 4788 1450 4796 4803
subst 4792 4793 4595 4799 4804
* 54 4613
+ 4790 58
= 4806 4807
spec 4694 1450 4695
spec 4808 1450 4809
subst 4787 4789 4595 4805 4810
refl 4784
law 4812
subst 4786 4779 4595 4811 4813
+ 0 4781
= 4782 4815
refl 4780
law 4817
subst 4816 4779 4595 4811 4818
subst 4783 4784 4766 4814 4819
spec 3651 4595 3658
subst 4765 4780 4766 4820 4821
subst 4765 4766 4597 4778 4822
* 3204 4233
* 3204 4288
= 4825 3649
= 4288 0
= 4288 4649
= 2416 0
* 3204 8
= 3628 0
spec 3651 8 3658
subst 4831 4674 4600 4687 4832
* 0 20
= 2416 4834
refl 876
law 4836
subst 4835 387 3204 3225 4837
subst 4829 4830 4600 4833 4838
refl 4233
law 4840
subst 4828 876 4600 4839 4841
subst 4827 4616 4595 4630 4842
refl 4824
law 4844
subst 4826 4233 4595 4843 4845
* 0 4288
= 4289 4847
refl 4287
law 4849
subst 4848 387 3204 3225 4850
subst 4290 4824 4762 4846 4851
subst 4290 4762 4597 4823 4852
subst 4290 4597 4292 4761 4853
subst 4290 4292 4174 4594 4854
= 4285 399
refl 4283
law 4857
subst 4856 4232 4233 2813 4858
subst 4286 4287 4174 4855 4859
+ 504 504
+ 0 4861
+ 0 4862
= 0 4285
* 3204 4232
* 3204 4284
= 4866 0
+ 4232 4232
+ 4284 4284
= 4869 0
+ 504 4232
+ 0 4871
+ 761 4284
+ 8 4873
= 4874 11
+ 761 11
+ 761 0
+ 8 4877
= 4876 4878
+ 1143 11
+ 1143 0
+ 8 4881
= 4880 4882
all 4883
spec 37 504 2813
spec 4884 0 4885
spec 4879 504 4886
refl 4872
law 4888
subst 4875 4871 4862 4887 4889
+ 4284 0
= 4891 4878
spec 26 0 2813
spec 25 504 4893
spec 4892 4232 4894
subst 4870 4872 4863 4890 4895
* 54 4232
+ 4897 4897
* 54 4284
+ 4899 4899
= 4900 0
+ 4232 4897
+ 4284 4899
= 4903 4891
= 4899 0
* 54 504
+ 58 4906
* 54 761
+ 1353 4908
= 4909 0
+ 0 4906
+ 8 4908
= 4912 11
spec 59 504 2813
refl 4911
law 4915
subst 4913 4906 504 4914 4916
+ 0 4908
= 4909 4918
spec 59 0 2813
refl 4907
law 4921
subst 4919 58 0 4920 4922
subst 4910 4911 4232 4917 4923
spec 4694 0 4695
spec 4693 504 4925
subst 4905 4907 4232 4924 4926
refl 4902
law 4928
subst 4904 4897 4232 4927 4929
+ 0 4899
= 4900 4931
refl 4898
law 4933
subst 4932 4897 4232 4927 4934
subst 4901 4902 4868 4930 4935
spec 3651 4232 3658
subst 4867 4898 4868 4936 4937
subst 4867 4868 4863 4896 4938
* 0 4284
= 4285 4940
subst 4941 387 3204 3225 4858
subst 4286 4865 4863 4939 4942
subst 4864 4283 4863 4943 4858
+ 0 4232
+ 4945 504
+ 8 4284
+ 4947 761
= 4948 0
+ 4232 504
+ 0 4950
+ 4284 761
+ 8 4952
= 4953 11
spec 4892 504 4894
refl 4951
law 4956
subst 4954 4950 4862 4955 4957
+ 4947 0
+ 8 4891
= 4959 4960
spec 25 4232 4893
spec 4961 504 4962
subst 4949 4951 4863 4958 4963
+ 0 761
= 4281 4965
= 4280 0
+ 417 504
+ 4600 0
+ 8 11
= 4969 4970
spec 25 0 4893
spec 4971 504 4972
= 4280 4965
= 876 0
= 4830 0
= 4674 0
+ 0 58
= 4676 11
refl 4978
law 4980
subst 4979 58 0 4920 4981
+ 0 1353
= 4674 4983
refl 3650
law 4985
subst 4984 58 0 4920 4986
subst 4977 4978 417 4982 4987
spec 3651 0 3658
subst 4976 3650 417 4988 4989
= 876 67
refl 399
law 4992
subst 4991 387 3204 3225 4993
subst 4975 3649 417 4990 4994
refl 4278
law 4996
subst 4974 399 417 4995 4997
subst 4967 4968 4945 4973 4998
refl 4279
law 5000
subst 4966 4278 4945 4999 5001
subst 4282 4946 4863 4964 5002
subst 4282 4863 4283 4944 5003
subst 4282 4283 4174 4860 5004
= 4276 4965
* 387 4085
s 5007
* 5008 8
s 5009
= 2045 5010
imp 5011 92
all 5012
imp 5013 92
* 0 5010
+ 5015 504
= 20 5016
imp 5017 92
all 5018
imp 5019 92
imp 5020 92
imp 5014 5021
imp 5022 92
* 387 4102
= 525 5024
imp 5025 92
all 5026
imp 5027 92
= 269 5024
imp 5029 92
all 5030
imp 5031 92
imp 5032 1587
imp 5032 92
imp 5034 389
imp 5035 92
imp 5033 5036
imp 5037 92
imp 1581 5038
imp 1102 5039
imp 5028 5040
all 5041
all 5042
all 5043
imp 5044 92
imp 5023 5045
imp 5046 92
imp 5047 92
imp 1561 5048
imp 5049 92
imp 5050 92
all 5051
imp 5052 92
imp 5053 92
all 5054
imp 5055 92
= 1641 1
imp 5057 92
* 20 1143
= 5059 1
imp 5060 92
* 504 2716
* 387 5062
s 5063
* 5064 8
s 5065
= 2753 5066
imp 5067 92
all 5068
imp 5069 92
* 0 5066
+ 5071 761
= 20 5072
imp 5073 92
all 5074
imp 5075 92
imp 5076 92
imp 5070 5077
imp 5078 92
* 387 4138
= 525 5080
imp 5081 92
all 5082
imp 5083 92
= 269 5080
imp 5085 92
all 5086
imp 5087 92
imp 5088 1587
imp 5088 92
imp 5090 389
imp 5091 92
imp 5089 5092
imp 5093 92
imp 1581 5094
imp 1102 5095
imp 5084 5096
all 5097
all 5098
all 5099
imp 5100 92
imp 5079 5101
imp 5102 92
imp 5103 92
imp 1561 5104
imp 5105 92
imp 5106 92
all 5107
imp 5108 92
imp 5109 92
all 5110
imp 5111 92
s 5062
* 5113 8
s 5114
= 503 5115
imp 5116 92
all 5117
imp 5118 92
* 0 5115
+ 5120 145
= 20 5121
imp 5122 92
all 5123
imp 5124 92
imp 5125 92
imp 5119 5126
imp 5127 92
= 525 4138
imp 5129 92
all 5130
imp 5131 92
imp 5132 4150
all 5133
all 5134
all 5135
imp 5136 92
imp 5128 5137
imp 5138 92
imp 5139 92
imp 1561 5140
imp 5141 92
imp 5142 92
all 5143
imp 5144 92
imp 5145 92
all 5146
imp 5147 92
= 525 5115
imp 5149 92
all 5150
imp 5151 92
+ 5120 130
= 20 5153
imp 5154 92
all 5155
imp 5156 92
imp 5157 92
imp 5152 5158
imp 5159 92
imp 4142 1699
imp 5161 92
imp 5162 1587
imp 5162 92
imp 5164 389
imp 5165 92
imp 5163 5166
imp 5167 92
imp 1581 5168
imp 1102 5169
imp 5132 5170
all 5171
all 5172
all 5173
imp 5174 92
imp 5160 5175
imp 5176 92
imp 5177 92
imp 1561 5178
imp 5179 92
imp 5180 92
all 5181
imp 5182 92
imp 5183 92
all 5184
imp 5185 92
= 130 2169
imp 5186 5187
imp 5148 5188
imp 5112 5189
imp 5061 5190
* 130 1288
= 5192 1
imp 5193 92
* 761 3795
* 387 5195
s 5196
* 5197 8
s 5198
= 4029 5199
imp 5200 92
all 5201
imp 5202 92
* 0 5199
+ 5204 1143
= 20 5205
imp 5206 92
all 5207
imp 5208 92
imp 5209 92
imp 5203 5210
imp 5211 92
v n14
* 1321 5213
* 387 5214
= 525 5215
imp 5216 92
all 5217
imp 5218 92
= 269 5215
imp 5220 92
all 5221
imp 5222 92
imp 5223 1587
imp 5223 92
imp 5225 389
imp 5226 92
imp 5224 5227
imp 5228 92
imp 1581 5229
imp 1102 5230
imp 5219 5231
all 5232
all 5233
all 5234
imp 5235 92
imp 5212 5236
imp 5237 92
imp 5238 92
imp 1561 5239
imp 5240 92
imp 5241 92
all 5242
imp 5243 92
imp 5244 92
all 5245
imp 5246 92
s 5195
* 5248 8
s 5249
= 503 5250
imp 5251 92
all 5252
imp 5253 92
* 0 5250
+ 5255 145
= 20 5256
imp 5257 92
all 5258
imp 5259 92
imp 5260 92
imp 5254 5261
imp 5262 92
= 525 5214
imp 5264 92
all 5265
imp 5266 92
= 269 5214
imp 5268 92
all 5269
imp 5270 92
imp 5271 1587
imp 5271 92
imp 5273 389
imp 5274 92
imp 5272 5275
imp 5276 92
imp 1581 5277
imp 1102 5278
imp 5267 5279
all 5280
all 5281
all 5282
imp 5283 92
imp 5263 5284
imp 5285 92
imp 5286 92
imp 1561 5287
imp 5288 92
imp 5289 92
all 5290
imp 5291 92
imp 5292 92
all 5293
imp 5294 92
= 525 5250
imp 5296 92
all 5297
imp 5298 92
+ 5255 130
= 20 5300
imp 5301 92
all 5302
imp 5303 92
imp 5304 92
imp 5299 5305
imp 5306 92
imp 5271 1699
imp 5308 92
imp 5309 1587
imp 5309 92
imp 5311 389
imp 5312 92
imp 5310 5313
imp 5314 92
imp 1581 5315
imp 1102 5316
imp 5267 5317
all 5318
all 5319
all 5320
imp 5321 92
imp 5307 5322
imp 5323 92
imp 5324 92
imp 1561 5325
imp 5326 92
imp 5327 92
all 5328
imp 5329 92
imp 5330 92
all 5331
imp 5332 92
= 145 2169
imp 5333 5334
imp 5295 5335
imp 5247 5336
imp 5194 5337
all 5338
= 4085 1
imp 5340 92
s 5024
* 5342 8
s 5343
= 2045 5344
imp 5345 92
all 5346
imp 5347 92
* 0 5344
+ 5349 504
= 20 5350
imp 5351 92
all 5352
imp 5353 92
imp 5354 92
imp 5348 5355
imp 5356 92
v n15
* 2716 5358
* 387 5359
= 525 5360
imp 5361 92
all 5362
imp 5363 92
= 269 5360
imp 5365 92
all 5366
imp 5367 92
imp 5368 1587
imp 5368 92
imp 5370 389
imp 5371 92
imp 5369 5372
imp 5373 92
imp 1581 5374
imp 1102 5375
imp 5364 5376
all 5377
all 5378
all 5379
imp 5380 92
imp 5357 5381
imp 5382 92
imp 5383 92
imp 1561 5384
imp 5385 92
imp 5386 92
all 5387
imp 5388 92
imp 5389 92
all 5390
imp 5391 92
s 4102
* 5393 8
s 5394
= 503 5395
imp 5396 92
all 5397
imp 5398 92
* 0 5395
+ 5400 145
= 20 5401
imp 5402 92
all 5403
imp 5404 92
imp 5405 92
imp 5399 5406
imp 5407 92
= 525 5359
imp 5409 92
all 5410
imp 5411 92
= 269 5359
imp 5413 92
all 5414
imp 5415 92
imp 5416 1587
imp 5416 92
imp 5418 389
imp 5419 92
imp 5417 5420
imp 5421 92
imp 1581 5422
imp 1102 5423
imp 5412 5424
all 5425
all 5426
all 5427
imp 5428 92
imp 5408 5429
imp 5430 92
imp 5431 92
imp 1561 5432
imp 5433 92
imp 5434 92
all 5435
imp 5436 92
imp 5437 92
all 5438
imp 5439 92
= 525 5395
imp 5441 92
all 5442
imp 5443 92
+ 5400 130
= 20 5445
imp 5446 92
all 5447
imp 5448 92
imp 5449 92
imp 5444 5450
imp 5451 92
imp 5416 1699
imp 5453 92
imp 5454 1587
imp 5454 92
imp 5456 389
imp 5457 92
imp 5455 5458
imp 5459 92
imp 1581 5460
imp 1102 5461
imp 5412 5462
all 5463
all 5464
all 5465
imp 5466 92
imp 5452 5467
imp 5468 92
imp 5469 92
imp 1561 5470
imp 5471 92
imp 5472 92
all 5473
imp 5474 92
imp 5475 92
all 5476
imp 5477 92
imp 5478 2170
imp 5440 5479
imp 5392 5480
imp 5341 5481
all 5482
all 5483
spec 2603 1641 2813
spec 5484 20 5485
spec 5339 0 5486
spec 5191 504 5487
= 1 1641
= 252 5059
imp 5490 92
all 5491
imp 5492 92
= 1 0
imp 5494 92
imp 256 5495
spec 207 1 2813
spec 5496 1641 5497
= 252 1143
imp 5499 92
all 5500
imp 5501 92
= 252 166
imp 5503 92
all 5504
imp 5505 92
imp 256 5506
imp 307 5507
spec 915 8 2813
spec 5508 761 5509
imp 4526 256
imp 4020 256
all 5512
spec 2675 387 2813
spec 262 54 2813
mp 394 5514 5515
spec 5513 145 5516
spec 5511 8 5517
mp 3078 5518 2813
mp 334 5510 5519
= 1 761
imp 5521 92
= 5 1143
imp 5523 92
all 5524
imp 5525 92
imp 5495 256
imp 115 5527
spec 228 1 2813
spec 5528 761 5529
spec 115 761 2813
mp 5526 5530 5531
= 761 1
subst 895 761 1 2813 2813
mp 2680 2813 5534
intro 5535
refl 1
law 5537
subst 209 1 761 2813 5538
mp 5533 5536 5539
intro 5540
mp 5522 5532 5541
mp 5502 5520 5542
mp 5493 5498 5543
= 0 5059
refl 1641
law 5546
subst 5545 1641 1 2813 5547
mp 5489 5544 5548
intro 5549
mp 5058 5488 5550
imp 3930 3389
imp 5552 92
imp 5553 92
imp 1561 5554
imp 5555 92
imp 5556 92
all 5557
imp 5558 92
imp 5559 92
all 5560
imp 5561 92
* 130 761
* 387 1641
= 2699 0
* 1486 761
* 4293 1143
= 5567 0
+ 1641 1641
* 387 5059
= 0 5570
= 5570 0
* 3204 1641
* 3204 5059
= 5574 0
* 54 1641
+ 5576 5576
* 54 5059
+ 5578 5578
= 5579 0
+ 1641 5576
+ 5059 5578
+ 5059 0
= 5582 5583
spec 59 1641 2813
refl 5581
law 5586
subst 5584 5576 1641 5585 5587
+ 0 5578
= 5579 5589
refl 5577
law 5591
subst 5590 5576 1641 5585 5592
subst 5580 5581 5569 5588 5593
spec 3651 1641 3658
subst 5575 5577 5569 5594 5595
* 0 5059
= 5570 5597
refl 5564
law 5599
subst 5598 387 3204 3225 5600
subst 5572 5573 5569 5596 5601
subst 5571 5564 5569 5602 5600
* 4600 761
spec 4623 761 4629
* 0 1143
= 5567 5606
refl 5566
law 5608
subst 5607 1486 4600 4748 5609
subst 5568 5604 5569 5605 5610
subst 5568 5569 5564 5603 5611
= 2699 5606
refl 5563
law 5614
subst 5613 130 1486 4588 5615
subst 5565 5566 5564 5612 5616
subst 5562 5563 5564 5617 2813
mp 5056 5551 5618
mp 4134 5619 2813
mp 4272 5620 2813
refl 4173
law 5622
subst 5006 20 4278 5621 5623
subst 4277 4279 4174 5005 5624
mp 4175 2813 5625
= 525 5066
imp 5627 92
all 5628
imp 5629 92
+ 5071 130
= 20 5631
imp 5632 92
all 5633
imp 5634 92
imp 5635 92
imp 5630 5636
imp 5637 92
imp 5088 1699
imp 5639 92
imp 5640 1587
imp 5640 92
imp 5642 389
imp 5643 92
imp 5641 5644
imp 5645 92
imp 1581 5646
imp 1102 5647
imp 5084 5648
all 5649
all 5650
all 5651
imp 5652 92
imp 5638 5653
imp 5654 92
imp 5655 92
imp 1561 5656
imp 5657 92
imp 5658 92
all 5659
imp 5660 92
imp 5661 92
all 5662
imp 5663 92
imp 5664 92
all 5665
imp 5223 1699
imp 5667 92
imp 5668 1587
imp 5668 92
imp 5670 389
imp 5671 92
imp 5669 5672
imp 5673 92
imp 1581 5674
imp 1102 5675
imp 1811 5676
all 5677
all 5678
all 5679
imp 5680 92
imp 1277 5681
imp 5682 92
imp 5683 92
imp 1561 5684
imp 5685 92
imp 5686 92
all 5687
imp 5688 92
imp 5689 92
all 5690
imp 5691 92
imp 5692 92
all 5693
imp 5694 92
spec 1845 5564 2813
spec 5695 5564 5696
+ 4299 0
s 2717
* 5699 8
s 5700
= 5698 5701
imp 5702 92
all 5703
imp 5704 92
* 0 5701
+ 5706 1321
= 20 5707
imp 5708 92
all 5709
imp 5710 92
imp 5711 92
imp 5705 5712
imp 5713 92
* 2716 4137
= 525 5715
imp 5716 92
all 5717
imp 5718 92
= 269 5715
imp 5720 92
all 5721
imp 5722 92
imp 5723 1699
imp 5724 92
imp 5725 1587
imp 5725 92
imp 5727 389
imp 5728 92
imp 5726 5729
imp 5730 92
imp 1581 5731
imp 1102 5732
imp 5719 5733
all 5734
all 5735
all 5736
imp 5737 92
imp 5714 5738
imp 5739 92
imp 5740 92
imp 1561 5741
imp 5742 92
imp 5743 92
all 5744
imp 5745 92
imp 5746 92
all 5747
imp 5748 92
+ 4362 0
= 5750 3367
imp 5751 92
all 5752
imp 5753 92
+ 3372 2716
= 20 5755
imp 5756 92
all 5757
imp 5758 92
imp 5759 92
imp 5754 5760
imp 5761 92
imp 5762 3935
imp 5763 92
imp 5764 92
imp 1561 5765
imp 5766 92
imp 5767 92
all 5768
imp 5769 92
imp 5770 92
all 5771
imp 5772 92
= 0 4030
= 4030 0
* 4527 1288
= 5776 0
+ 5059 5059
* 387 5192
= 0 5779
= 5779 0
* 3204 5192
= 5782 0
* 54 5192
+ 5784 5784
= 5785 0
+ 5192 5784
+ 5192 0
= 5787 5788
spec 59 5059 2813
refl 5582
law 5791
subst 5789 5578 5059 5790 5792
+ 0 5784
= 5785 5794
refl 5579
law 5796
subst 5795 5578 5059 5790 5797
subst 5786 5582 5778 5793 5798
spec 3651 5059 3658
subst 5783 5579 5778 5799 5800
* 0 5192
= 5779 5802
refl 5570
law 5804
subst 5803 387 3204 3225 5805
subst 5781 5574 5778 5801 5806
subst 5780 5570 5778 5807 5805
* 3595 1143
* 3596 0
+ 346 346
= 5810 5811
+ 145 8
* 5813 0
+ 477 62
= 5814 5815
all 5816
spec 83 20 2813
spec 5817 20 5818
spec 5812 1143 5819
* 0 1288
= 5776 5821
= 4527 0
* 130 3204
= 5824 0
* 130 54
+ 5826 5826
= 5827 0
+ 130 5826
= 5829 131
spec 56 20 2813
refl 4722
law 5832
subst 5830 3402 20 5831 5833
+ 0 5826
= 5827 5835
refl 4719
law 5837
subst 5836 3402 20 5831 5838
subst 5828 4722 3595 5834 5839
* 130 252
+ 5826 346
= 5841 5842
* 145 11
+ 475 477
= 5844 5845
all 5846
spec 77 20 2813
spec 5847 54 5848
spec 5843 54 5849
subst 5825 4719 3595 5840 5850
= 4527 346
refl 4293
law 5853
subst 5852 387 3204 3225 5854
subst 5823 4716 3595 5851 5855
refl 5567
law 5857
subst 5822 4293 3595 5856 5858
subst 5777 5809 5778 5820 5859
subst 5777 5778 5570 5808 5860
= 4030 5821
* 504 387
s 5863
+ 5864 0
= 5865 4372
imp 5866 92
all 5867
imp 5868 92
+ 4377 5863
= 20 5870
imp 5871 92
all 5872
imp 5873 92
imp 5874 92
imp 5869 5875
imp 5876 92
imp 5877 92
imp 4369 5878
imp 5879 92
imp 5880 92
imp 1367 5881
imp 5882 92
imp 5883 92
all 5884
imp 5885 92
imp 5886 92
all 5887
imp 5888 92
= 4176 4435
imp 5890 92
all 5891
imp 5892 92
+ 4440 1288
= 20 5894
imp 5895 92
all 5896
imp 5897 92
imp 5898 92
imp 5893 5899
imp 5900 92
imp 5901 92
imp 4432 5902
imp 5903 92
imp 5904 92
imp 1367 5905
imp 5906 92
imp 5907 92
all 5908
imp 5909 92
imp 5910 92
all 5911
imp 5912 92
= 504 0
imp 4484 5914
imp 5913 5915
s 3854
= 187 5917
imp 5918 92
all 5919
imp 5920 92
imp 5921 1501
all 5922
all 5923
s 4362
* 5925 8
s 5926
= 503 5927
imp 5928 92
all 5929
imp 5930 92
* 0 5927
+ 5932 145
= 20 5933
imp 5934 92
all 5935
imp 5936 92
imp 5937 92
imp 5931 5938
imp 5939 92
imp 5940 92
imp 5924 5941
imp 5942 92
imp 5943 92
imp 1367 5944
imp 5945 92
imp 5946 92
all 5947
imp 5948 92
imp 5949 92
all 5950
imp 5951 92
= 525 5927
imp 5953 92
all 5954
imp 5955 92
+ 5932 130
= 20 5957
imp 5958 92
all 5959
imp 5960 92
imp 5961 92
imp 5956 5962
imp 5963 92
imp 5964 92
imp 5924 5965
imp 5966 92
imp 5967 92
imp 1367 5968
imp 5969 92
imp 5970 92
all 5971
imp 5972 92
imp 5973 92
all 5974
imp 5975 92
imp 5976 122
imp 5952 5977
all 5978
spec 4502 505 4503
spec 5979 145 5980
spec 5916 4293 5981
mp 4397 5982 2813
= 2045 3781
imp 5984 92
all 5985
imp 5986 92
+ 3786 504
= 20 5988
imp 5989 92
all 5990
imp 5991 92
imp 5992 92
imp 5987 5993
imp 5994 92
imp 5995 92
imp 4514 5996
imp 5997 92
imp 5998 92
imp 1367 5999
imp 6000 92
imp 6001 92
all 6002
imp 6003 92
imp 6004 92
all 6005
imp 6006 92
= 187 3795
imp 6008 92
all 6009
imp 6010 92
imp 6011 1501
all 6012
all 6013
* 4299 8
s 6015
= 525 6016
imp 6017 92
all 6018
imp 6019 92
* 0 6016
+ 6021 130
= 20 6022
imp 6023 92
all 6024
imp 6025 92
imp 6026 92
imp 6020 6027
imp 6028 92
imp 6029 92
imp 6014 6030
imp 6031 92
imp 6032 92
imp 1367 6033
imp 6034 92
imp 6035 92
all 6036
imp 6037 92
imp 6038 92
all 6039
imp 6040 92
= 4529 4435
imp 6042 92
all 6043
imp 6044 92
+ 4440 4527
= 20 6046
imp 6047 92
all 6048
imp 6049 92
imp 6050 92
imp 6045 6051
imp 6052 92
imp 6053 92
imp 4432 6054
imp 6055 92
imp 6056 92
imp 1367 6057
imp 6058 92
imp 6059 92
all 6060
imp 6061 92
imp 6062 92
all 6063
imp 6064 92
imp 6041 6065
spec 4583 504 4584
spec 6066 20 6067
mp 6007 6068 2813
mp 5889 5983 6069
refl 2699
law 6071
subst 5862 145 4293 6070 6072
subst 5775 5567 5570 5861 6073
subst 5774 2699 5570 6074 6072
= 525 5199
imp 6076 92
all 6077
imp 6078 92
+ 5204 130
= 20 6080
imp 6081 92
all 6082
imp 6083 92
imp 6084 92
imp 6079 6085
imp 6086 92
imp 5219 5676
all 6088
all 6089
all 6090
imp 6091 92
imp 6087 6092
imp 6093 92
imp 6094 92
imp 1561 6095
imp 6096 92
imp 6097 92
all 6098
imp 6099 92
imp 6100 92
all 6101
imp 6102 92
= 5698 5115
imp 6104 92
all 6105
imp 6106 92
+ 5120 1321
= 20 6108
imp 6109 92
all 6110
imp 6111 92
imp 6112 92
imp 6107 6113
imp 6114 92
imp 6115 5175
imp 6116 92
imp 6117 92
imp 1561 6118
imp 6119 92
imp 6120 92
all 6121
imp 6122 92
imp 6123 92
all 6124
imp 6125 92
= 5750 5250
imp 6127 92
all 6128
imp 6129 92
+ 5255 2716
= 20 6131
imp 6132 92
all 6133
imp 6134 92
imp 6135 92
imp 6130 6136
imp 6137 92
imp 6138 5322
imp 6139 92
imp 6140 92
imp 1561 6141
imp 6142 92
imp 6143 92
all 6144
imp 6145 92
imp 6146 92
all 6147
imp 6148 92
= 0 1143
imp 6103 6150
imp 6149 6151
imp 5194 6152
imp 5408 5467
imp 6154 92
imp 6155 92
imp 1561 6156
imp 6157 92
imp 6158 92
all 6159
imp 6160 92
imp 6161 92
all 6162
imp 6163 92
= 525 5344
imp 6165 92
all 6166
imp 6167 92
+ 5349 130
= 20 6169
imp 6170 92
all 6171
imp 6172 92
imp 6173 92
imp 6168 6174
imp 6175 92
imp 5368 1699
imp 6177 92
imp 6178 1587
imp 6178 92
imp 6180 389
imp 6181 92
imp 6179 6182
imp 6183 92
imp 1581 6184
imp 1102 6185
imp 5364 6186
all 6187
all 6188
all 6189
imp 6190 92
imp 6176 6191
imp 6192 92
imp 6193 92
imp 1561 6194
imp 6195 92
imp 6196 92
all 6197
imp 6198 92
imp 6199 92
all 6200
imp 6201 92
imp 6202 389
imp 6164 6203
imp 5341 6204
all 6205
spec 2566 5059 2813
spec 6206 761 6207
spec 6153 0 6208
= 1 5059
= 252 5192
imp 6211 92
all 6212
imp 6213 92
spec 5496 5059 5497
= 252 1288
imp 6216 92
all 6217
imp 6218 92
= 252 475
imp 6220 92
all 6221
imp 6222 92
imp 256 6223
imp 1001 6224
spec 915 20 2813
spec 6225 1143 6226
imp 6041 256
spec 5513 504 5516
spec 6228 20 6229
mp 6007 6230 2813
mp 307 6227 6231
= 1 1143
imp 6233 92
= 5 1288
imp 6235 92
all 6236
imp 6237 92
spec 5528 1143 5529
spec 115 1143 2813
mp 6238 6239 6240
= 1143 1
subst 895 1143 1 2813 2813
mp 2680 2813 6243
intro 6244
subst 209 1 1143 2813 5538
mp 6242 6245 6246
intro 6247
mp 6234 6241 6248
mp 6219 6232 6249
mp 6214 6215 6250
= 0 5192
refl 5059
law 6253
subst 6252 5059 1 2813 6254
mp 6210 6251 6255
intro 6256
mp 5061 6209 6257
mp 6126 6258 2813
mp 5664 6259 2813
subst 6103 0 761 6260 2813
subst 5773 5570 2699 6075 6261
mp 5749 2813 6262
intro 6263
gen 6264
mp 5666 5697 6265
intro 6266
dne 6267
mp 4228 5626 6268
intro 6269
intro 6270
mp 4272 2813 2813
intro 6272
intro 6273
mp 4274 2813 6274
intro 6275
dne 6276
mp 4272 6271 6277
intro 6278
mp 4234 2813 2813
intro 6280
intro 6281
mp 4274 2813 6282
intro 6283
dne 6284
mp 4234 6279 6285
intro 6286
imp 5160 5137
imp 6288 92
imp 6289 92
imp 1561 6290
imp 6291 92
imp 6292 92
all 6293
imp 6294 92
imp 6295 92
all 6296
imp 6297 92
= 4965 4288
imp 6126 92
imp 6299 6300
imp 6301 92
imp 6298 6302
imp 6007 6303
= 503 6016
imp 6305 92
all 6306
imp 6307 92
+ 6021 145
= 20 6309
imp 6310 92
all 6311
imp 6312 92
imp 6313 92
imp 6308 6314
imp 6315 92
imp 6316 92
imp 6014 6317
imp 6318 92
imp 6319 92
imp 1367 6320
imp 6321 92
imp 6322 92
all 6323
imp 6324 92
imp 6325 92
all 6326
imp 6327 92
* 145 3795
s 6329
* 6330 8
s 6331
= 525 6332
imp 6333 92
all 6334
imp 6335 92
* 0 6332
+ 6337 130
= 20 6338
imp 6339 92
all 6340
imp 6341 92
imp 6342 92
imp 6336 6343
imp 6344 92
* 1143 5213
= 525 6346
imp 6347 92
all 6348
imp 6349 92
= 269 6346
imp 6351 92
all 6352
imp 6353 92
imp 6354 1587
imp 6354 92
imp 6356 389
imp 6357 92
imp 6355 6358
imp 6359 92
imp 1581 6360
imp 1102 6361
imp 6350 6362
all 6363
all 6364
all 6365
imp 6366 92
imp 6345 6367
imp 6368 92
imp 6369 92
imp 1561 6370
imp 6371 92
imp 6372 92
all 6373
imp 6374 92
imp 6375 92
all 6376
imp 6377 92
+ 0 1143
* 876 1143
= 6379 6380
= 5750 6332
imp 6382 92
all 6383
imp 6384 92
+ 6337 2716
= 20 6386
imp 6387 92
all 6388
imp 6389 92
imp 6390 92
imp 6385 6391
imp 6392 92
imp 6354 1699
imp 6394 92
imp 6395 1587
imp 6395 92
imp 6397 389
imp 6398 92
imp 6396 6399
imp 6400 92
imp 1581 6401
imp 1102 6402
imp 6350 6403
all 6404
all 6405
all 6406
imp 6407 92
imp 6393 6408
imp 6409 92
imp 6410 92
imp 1561 6411
imp 6412 92
imp 6413 92
all 6414
imp 6415 92
imp 6416 92
all 6417
imp 6418 92
imp 6419 92
imp 6381 6420
imp 6421 92
imp 6378 6422
imp 6328 6423
all 6424
spec 6425 8 2813
spec 6304 0 6426
mp 3078 6427 2813
mp 4134 6428 2813
mp 4275 6287 6429
mp 4231 2813 6430
intro 6431
gen 6432
mp 4136 4172 6433
intro 6434
dne 6435
mp 4084 2813 6436
intro 6437
gen 6438
mp 4006 4025 6439
intro 6440
dne 6441
intro 6442
intro 6443
gen 6444
gen 6445
intro 6446
gen 6447
mp 3480 3992 6448
intro 6449
intro 6450
gen 6451
gen 6452
mp 2803 3444 6453
intro 6454
imp 3448 2644
all 6456
all 6457
imp 6458 3464
imp 6459 92
imp 6460 92
imp 1367 6461
imp 6462 92
imp 6463 92
all 6464
imp 6465 92
imp 6466 92
all 6467
imp 6468 92
imp 1780 92
imp 6458 6470
imp 6471 92
imp 6472 92
imp 1367 6473
imp 6474 92
imp 6475 92
all 6476
imp 6477 92
imp 6478 92
all 6479
imp 6480 92
imp 6481 122
imp 6469 6482
all 6483
all 6484
imp 2696 6485
all 6486
imp 1449 1387
all 6488
all 6489
imp 6490 3484
imp 6491 92
imp 6492 92
imp 1367 6493
imp 6494 92
imp 6495 92
all 6496
imp 6497 92
imp 6498 92
all 6499
imp 6500 92
imp 6490 1672
imp 6502 92
imp 6503 92
imp 1367 6504
imp 6505 92
imp 6506 92
all 6507
imp 6508 92
imp 6509 92
all 6510
imp 6511 92
imp 6512 122
imp 6501 6513
all 6514
all 6515
ind 2696
imp 1449 2644
all 6518
all 6519
imp 6520 1672
imp 6521 92
imp 6522 92
imp 1367 6523
imp 6524 92
imp 6525 92
all 6526
imp 6527 92
imp 6528 92
all 6529
imp 6530 92
imp 6531 412
spec 1685 20 2813
spec 6532 0 6533
mp 6512 6534 2813
refl 0
law 6536
subst 389 0 54 6535 6537
spec 6532 8 6533
mp 6501 6539 2813
subst 546 54 0 6538 6540
intro 6541
intro 6542
gen 6543
gen 6544
mp 6516 6517 6545
* 8 1321
s 6547
+ 6548 0
= 6549 1373
imp 6550 92
all 6551
imp 6552 92
+ 1378 6547
= 145 6554
imp 6555 92
all 6556
imp 6557 92
imp 6558 92
imp 6553 6559
imp 6560 92
imp 970 6561
imp 2921 6562
all 6563
all 6564
imp 6565 3993
imp 6566 92
imp 6567 92
imp 1367 6568
imp 6569 92
imp 6570 92
all 6571
imp 6572 92
imp 6573 92
all 6574
imp 6575 92
= 20 3905
imp 6577 92
imp 6576 6578
imp 6579 92
imp 6580 92
all 6581
= 187 1781
imp 6583 92
all 6584
imp 6585 92
imp 6586 6562
all 6587
all 6588
s 1403
* 6590 8
s 6591
= 525 6592
imp 6593 92
all 6594
imp 6595 92
* 0 6592
+ 6597 130
= 20 6598
imp 6599 92
all 6600
imp 6601 92
imp 6602 92
imp 6596 6603
imp 6604 92
imp 6605 92
imp 6589 6606
imp 6607 92
imp 6608 92
imp 1367 6609
imp 6610 92
imp 6611 92
all 6612
imp 6613 92
imp 6614 92
all 6615
imp 6616 92
* 8 2716
s 6618
+ 6619 0
= 6620 1373
imp 6621 92
all 6622
imp 6623 92
+ 1378 6618
= 145 6625
imp 6626 92
all 6627
imp 6628 92
imp 6629 92
imp 6624 6630
imp 6631 92
imp 970 6632
imp 3047 6633
all 6634
all 6635
imp 3766 92
imp 6636 6637
imp 6638 92
imp 6639 92
imp 1367 6640
imp 6641 92
imp 6642 92
all 6643
imp 6644 92
imp 6645 92
all 6646
imp 6647 92
= 8 4170
imp 6649 92
imp 6648 6650
imp 6651 92
imp 6652 92
all 6653
imp 6654 92
imp 6617 6655
imp 1407 6633
all 6657
all 6658
imp 6659 2617
imp 6660 92
imp 6661 92
imp 1367 6662
imp 6663 92
imp 6664 92
all 6665
imp 6666 92
imp 6667 92
all 6668
imp 6669 92
* 8 3795
s 6671
+ 6672 0
= 6673 1373
imp 6674 92
all 6675
imp 6676 92
+ 1378 6671
= 145 6678
imp 6679 92
all 6680
imp 6681 92
imp 6682 92
imp 6677 6683
imp 6684 92
imp 970 6685
imp 1485 6686
all 6687
all 6688
imp 6689 2648
imp 6690 92
imp 6691 92
imp 1367 6692
imp 6693 92
imp 6694 92
all 6695
imp 6696 92
imp 6697 92
all 6698
imp 6699 92
= 8 4649
imp 6701 92
imp 6700 6702
imp 6703 92
imp 6704 92
all 6705
imp 6706 92
imp 6670 6707
all 6708
spec 2670 130 2813
spec 6709 20 6710
spec 6656 8 6711
mp 6469 6712 2813
= 20 4170
imp 6714 92
imp 6648 6715
imp 6716 92
imp 6717 92
all 6718
= 503 6592
imp 6720 92
all 6721
imp 6722 92
+ 6597 145
= 20 6724
imp 6725 92
all 6726
imp 6727 92
imp 6728 92
imp 6723 6729
imp 6730 92
imp 6731 92
imp 6589 6732
imp 6733 92
imp 6734 92
imp 1367 6735
imp 6736 92
imp 6737 92
all 6738
imp 6739 92
imp 6740 92
all 6741
imp 6742 92
imp 4303 6633
all 6744
all 6745
= 525 4312
imp 6747 92
all 6748
imp 6749 92
+ 4317 130
= 20 6751
imp 6752 92
all 6753
imp 6754 92
imp 6755 92
imp 6750 6756
imp 6757 92
imp 6758 92
imp 6746 6759
imp 6760 92
imp 6761 92
imp 1367 6762
imp 6763 92
imp 6764 92
all 6765
imp 6766 92
imp 6767 92
all 6768
imp 6769 92
imp 4511 6686
all 6771
all 6772
imp 6773 4515
imp 6774 92
imp 6775 92
imp 1367 6776
imp 6777 92
imp 6778 92
all 6779
imp 6780 92
imp 6781 92
all 6782
imp 6783 92
imp 6784 6702
imp 6785 92
imp 6786 92
all 6787
imp 6788 92
imp 6770 6789
imp 1407 6686
all 6791
all 6792
imp 6793 2617
imp 6794 92
imp 6795 92
imp 1367 6796
imp 6797 92
imp 6798 92
all 6799
imp 6800 92
imp 6801 92
all 6802
imp 6803 92
* 8 3854
s 6805
+ 6806 0
= 6807 1373
imp 6808 92
all 6809
imp 6810 92
+ 1378 6805
= 145 6812
imp 6813 92
all 6814
imp 6815 92
imp 6816 92
imp 6811 6817
imp 6818 92
imp 970 6819
imp 1485 6820
all 6821
all 6822
imp 6823 2648
imp 6824 92
imp 6825 92
imp 1367 6826
imp 6827 92
imp 6828 92
all 6829
imp 6830 92
imp 6831 92
all 6832
imp 6833 92
= 8 5606
imp 6835 92
imp 6834 6836
imp 6837 92
imp 6838 92
all 6839
imp 6840 92
imp 6804 6841
all 6842
spec 2670 145 2813
spec 6843 130 6844
spec 6790 8 6845
mp 6743 6846 2813
= 130 20
= 4610 0
mp 6714 2813 2813
intro 6850
intro 6851
mp 6716 2813 6852
intro 6853
dne 6854
refl 20
law 6856
subst 344 20 4170 6855 6857
= 4610 4649
imp 6636 3067
imp 6860 92
imp 6861 92
imp 1367 6862
imp 6863 92
imp 6864 92
all 6865
imp 6866 92
imp 6867 92
all 6868
imp 6869 92
imp 6773 5996
imp 6871 92
imp 6872 92
imp 1367 6873
imp 6874 92
imp 6875 92
all 6876
imp 6877 92
imp 6878 92
all 6879
imp 6880 92
imp 6784 546
imp 6881 6882
imp 6011 6820
all 6884
all 6885
imp 6886 6317
imp 6887 92
imp 6888 92
imp 1367 6889
imp 6890 92
imp 6891 92
all 6892
imp 6893 92
imp 6894 92
all 6895
imp 6896 92
imp 6886 6030
imp 6898 92
imp 6899 92
imp 1367 6900
imp 6901 92
imp 6902 92
all 6903
imp 6904 92
imp 6905 92
all 6906
imp 6907 92
imp 6908 122
imp 6897 6909
all 6910
spec 6911 8 2813
spec 6883 0 6912
= 130 1450
imp 6914 92
imp 6870 6915
mp 6870 2813 2813
intro 6917
intro 6918
mp 6916 2813 6919
intro 6920
dne 6921
mp 6870 6913 6922
mp 6648 2813 2813
intro 6924
intro 6925
mp 6716 2813 6926
intro 6927
dne 6928
mp 6648 6923 6929
refl 1450
law 6931
subst 6859 8 0 6930 6932
subst 6849 4170 20 6858 6933
mp 6914 2813 2813
intro 6935
intro 6936
mp 6916 2813 6937
intro 6938
dne 6939
subst 4422 1450 20 6934 6940
mp 6848 2813 6941
intro 6942
gen 6943
mp 6719 6847 6944
intro 6945
dne 6946
mp 40 2813 6947
intro 6948
gen 6949
mp 6582 6713 6950
intro 6951
dne 6952
intro 6953
intro 6954
gen 6955
gen 6956
intro 6957
gen 6958
mp 6487 6546 6959
gen 6960
mp 2698 6455 6961
intro 6962
= 1 417
imp 6964 92
all 6965
imp 6966 92
imp 6967 92
imp 6968 2680
imp 2680 6968
imp 6970 92
imp 6969 6971
spec 900 1 2813
mp 6970 2813 2813
intro 6974
intro 6975
mp 6972 6973 6976
intro 6977
dne 6978
mp 2680 6979 2813
+ 1 1
= 1 6981
spec 6965 1 2813
= 0 6981
add0 1
law 6985
refl 6981
law 6987
subst 6984 6981 1 6986 6988
mp 6982 6983 6989
intro 6990
mp 6967 6980 6991
intro 6992
mp 2681 6963 6993
intro 6994
imp 2628 256
all 6996
imp 2673 6997
all 6998
imp 1683 256
all 7000
ind 2673
imp 6512 412
spec 1685 8 2813
spec 7003 0 7004
mp 1683 7005 2813
subst 389 0 54 7006 6537
spec 110 54 2813
subst 256 54 0 7007 7008
intro 7009
gen 7010
mp 7001 7002 7011
= 8 3905
imp 7013 92
imp 6576 7014
imp 7015 92
imp 7016 92
all 7017
imp 7018 92
imp 6481 7019
imp 1407 6562
all 7021
all 7022
imp 7023 2617
imp 7024 92
imp 7025 92
imp 1367 7026
imp 7027 92
imp 7028 92
all 7029
imp 7030 92
imp 7031 92
all 7032
imp 7033 92
imp 1485 6633
all 7035
all 7036
imp 7037 2648
imp 7038 92
imp 7039 92
imp 1367 7040
imp 7041 92
imp 7042 92
all 7043
imp 7044 92
imp 7045 92
all 7046
imp 7047 92
imp 7048 6650
imp 7049 92
imp 7050 92
all 7051
imp 7052 92
imp 7034 7053
all 7054
spec 2670 20 2813
spec 7055 8 7056
spec 7020 0 7057
mp 2628 7058 2813
mp 2661 2813 2813
intro 7060
intro 7061
mp 2663 2813 7062
intro 7063
dne 7064
subst 364 8 2660 7065 3621
spec 915 0 2813
spec 914 130 7067
imp 6576 256
spec 7069 0 2813
mp 2659 2813 2813
intro 7071
intro 7072
mp 2663 2813 7073
intro 7074
dne 7075
mp 2659 7070 7076
mp 256 7068 7077
mp 1001 7078 2813
subst 256 2660 8 7066 7079
mp 334 2813 7080
intro 7081
gen 7082
mp 2666 7059 7083
intro 7084
dne 7085
intro 7086
gen 7087
intro 7088
gen 7089
mp 6999 7012 7090
intro 7091
gen 7092
mp 2676 6995 7093
intro 7094
imp 6582 92
= 130 4170
imp 7097 92
imp 6648 7098
imp 7099 92
imp 7100 92
all 7101
imp 7102 92
* 505 20
s 7104
= 10 7105
imp 7106 92
all 7107
imp 7108 92
* 0 7105
+ 7110 8
= 130 7111
imp 7112 92
all 7113
imp 7114 92
imp 7115 92
imp 7109 7116
imp 7117 92
imp 7118 92
all 7119
= 504 963
imp 7121 92
all 7122
imp 7123 92
imp 7124 92
imp 952 7125
imp 7126 92
imp 7127 92
all 7128
imp 7129 92
all 7130
spec 980 8 2813
spec 7131 0 7132
spec 978 130 7133
= 145 4649
imp 7135 92
imp 6784 7136
imp 7137 92
imp 7138 92
all 7139
imp 7140 92
spec 7139 0 2813
= 145 1360
imp 7143 92
all 7144
imp 7145 92
imp 7146 92
imp 1358 7147
imp 7148 92
= 761 963
imp 7150 92
all 7151
imp 7152 92
imp 7153 92
imp 952 7154
imp 7155 92
= 761 6554
imp 7157 92
all 7158
imp 7159 92
imp 7160 92
imp 6553 7161
imp 7162 92
imp 7156 7163
imp 2921 7164
all 7165
all 7166
= 187 2097
imp 7168 92
all 7169
imp 7170 92
+ 2102 20
= 145 7172
imp 7173 92
all 7174
imp 7175 92
imp 7176 92
imp 7171 7177
imp 7178 92
imp 7179 92
imp 7167 7180
imp 7181 92
imp 7182 92
imp 7149 7183
imp 7184 92
imp 7185 92
all 7186
imp 7187 92
spec 6646 20 2813
s 3631
= 1352 7190
imp 7191 92
all 7192
imp 7193 92
* 0 7190
+ 7195 54
= 130 7196
imp 7197 92
all 7198
imp 7199 92
imp 7200 92
imp 7194 7201
imp 7202 92
* 1371 145
s 7204
= 2631 7205
imp 7206 92
all 7207
imp 7208 92
* 0 7205
+ 7210 2629
= 504 7211
imp 7212 92
all 7213
imp 7214 92
imp 7215 92
imp 7209 7216
imp 7217 92
imp 1341 7218
imp 1485 7219
all 7220
all 7221
imp 7222 7119
imp 7223 92
imp 7224 92
imp 7203 7225
imp 7226 92
spec 7186 8 2813
mp 7203 2813 2813
= 10 1021
imp 7230 92
all 7231
imp 7232 92
* 0 1021
+ 7234 8
= 761 7235
imp 7236 92
all 7237
imp 7238 92
imp 7239 92
imp 7233 7240
imp 7241 92
* 1566 504
s 7243
= 6549 7244
imp 7245 92
all 7246
imp 7247 92
* 0 7244
+ 7249 6547
= 761 7250
imp 7251 92
all 7252
imp 7253 92
imp 7254 92
imp 7248 7255
imp 7256 92
imp 7242 7257
imp 1785 7258
* 1371 761
s 7260
= 6620 7261
imp 7262 92
all 7263
imp 7264 92
* 0 7261
+ 7266 6618
= 1143 7267
imp 7268 92
all 7269
imp 7270 92
imp 7271 92
imp 7265 7272
imp 7273 92
imp 1152 7274
imp 4303 7275
all 7276
spec 7277 8 2813
spec 7259 0 7278
= 4881 3051
imp 7280 92
all 7281
imp 7282 92
+ 1288 0
= 7284 8
imp 7285 92
all 7286
imp 7287 92
= 525 8
imp 7289 92
all 7290
imp 7291 92
imp 7288 7292
imp 1565 7293
= 503 20
imp 7295 92
all 7296
imp 7297 92
= 503 8
imp 7299 92
all 7300
imp 7301 92
imp 126 7302
imp 7298 7303
all 7304
spec 143 9 2813
spec 7305 761 7306
spec 7294 1403 7307
mp 1485 7308 2813
spec 120 761 2813
mp 7283 7309 7310
mp 3448 7279 7311
mp 1341 7312 2813
intro 7313
intro 7314
gen 7315
gen 7316
mp 7222 2813 7317
mp 7118 7318 2813
intro 7319
mp 7224 7229 7320
intro 7321
mp 7227 7228 7322
intro 7323
mp 7188 7189 7324
intro 7325
mp 6648 2813 7326
* 1765 20
s 7328
= 1643 7329
imp 7330 92
all 7331
imp 7332 92
* 0 7329
+ 7334 1641
= 130 7335
imp 7336 92
all 7337
imp 7338 92
imp 7339 92
imp 7333 7340
imp 7341 92
= 503 7329
imp 7343 92
all 7344
imp 7345 92
+ 7334 145
= 130 7347
imp 7348 92
all 7349
imp 7350 92
imp 7351 92
imp 7346 7352
imp 7353 92
* 6590 130
s 7355
= 2045 7356
imp 7357 92
all 7358
imp 7359 92
* 0 7356
+ 7361 504
= 145 7362
imp 7363 92
all 7364
imp 7365 92
imp 7366 92
imp 7360 7367
imp 7368 92
= 10 7356
imp 7370 92
all 7371
imp 7372 92
+ 7361 8
= 145 7374
imp 7375 92
all 7376
imp 7377 92
imp 7378 92
imp 7373 7379
imp 7380 92
imp 7381 4422
imp 7369 7382
* 4310 145
s 7384
= 187 7385
imp 7386 92
all 7387
imp 7388 92
* 0 7385
+ 7390 20
= 504 7391
imp 7392 92
all 7393
imp 7394 92
imp 7395 92
imp 7389 7396
imp 7397 92
= 10 7385
imp 7399 92
all 7400
imp 7401 92
+ 7390 8
= 504 7403
imp 7404 92
all 7405
imp 7406 92
imp 7407 92
imp 7402 7408
imp 7409 92
imp 7410 122
imp 7398 7411
all 7412
= 187 1021
imp 7414 92
all 7415
imp 7416 92
+ 7234 20
= 761 7418
imp 7419 92
all 7420
imp 7421 92
imp 7422 92
imp 7417 7423
imp 7424 92
imp 7242 122
imp 7425 7426
all 7427
all 7428
= 1143 1095
imp 7430 92
all 7431
imp 7432 92
imp 7433 92
imp 1093 7434
imp 7435 92
= 1143 1216
imp 7437 92
all 7438
imp 7439 92
imp 7440 92
imp 1215 7441
imp 7442 92
imp 7443 122
imp 7436 7444
all 7445
all 7446
all 7447
spec 1229 20 2813
spec 7448 8 7449
spec 7429 502 7450
spec 7413 130 7451
spec 7383 4170 7452
mp 7354 7453 2813
= 2045 505
imp 7455 92
all 7456
imp 7457 92
= 2753 1403
imp 7459 92
all 7460
imp 7461 92
* 1403 130
s 7463
= 10 7464
imp 7465 92
all 7466
imp 7467 92
* 0 7464
+ 7469 8
= 145 7470
imp 7471 92
all 7472
imp 7473 92
imp 7474 92
imp 7468 7475
imp 7476 92
= 1370 7356
imp 7478 92
all 7479
imp 7480 92
+ 7361 1368
= 145 7482
imp 7483 92
all 7484
imp 7485 92
imp 7486 92
imp 7481 7487
imp 7488 92
imp 7477 7489
imp 7462 7490
imp 3448 7219
all 7492
spec 7493 145 2813
spec 7491 0 7494
spec 110 502 2813
mp 7458 7495 7496
mp 7118 7497 2813
mp 7342 7454 7498
mp 7097 7327 7499
intro 7500
mp 7100 7142 7501
intro 7502
mp 7141 2813 7503
intro 7504
gen 7505
mp 7120 7134 7506
intro 7507
dne 7508
intro 7509
mp 2616 2813 2813
intro 7511
intro 7512
mp 2618 2813 7513
intro 7514
dne 7515
mp 2616 7510 7516
intro 7517
mp 1410 2813 2813
intro 7519
intro 7520
mp 2618 2813 7521
intro 7522
dne 7523
mp 1410 7518 7524
intro 7525
mp 2619 2813 2813
intro 7527
intro 7528
mp 2621 2813 7529
intro 7530
dne 7531
mp 2619 7526 7532
intro 7533
mp 1367 2813 2813
intro 7535
intro 7536
mp 2621 2813 7537
intro 7538
dne 7539
mp 1367 7534 7540
intro 7541
mp 2622 7542 2813
mp 7103 2813 7543
intro 7544
gen 7545
mp 2624 2813 7546
intro 7547
dne 7548
mp 7096 2813 7549
intro 7550
gen 7551
mp 2627 2813 7552
intro 7553
dne 7554
intro 7555
gen 7556
gen 7557
gen 7558
mp 2671 7095 7559
intro 7560
* 387 1143
s 7562
* 7563 8
s 7564
= 525 7565
imp 7566 92
all 7567
imp 7568 92
* 0 7565
+ 7570 130
= 20 7571
imp 7572 92
all 7573
imp 7574 92
imp 7575 92
imp 7569 7576
imp 7577 92
* 387 2716
= 525 7579
imp 7580 92
all 7581
imp 7582 92
= 269 7579
imp 7584 92
all 7585
imp 7586 92
imp 7587 1699
imp 7588 92
imp 7589 1587
imp 7589 92
imp 7591 389
imp 7592 92
imp 7590 7593
imp 7594 92
imp 1581 7595
imp 1102 7596
imp 7583 7597
all 7598
all 7599
all 7600
imp 7601 92
imp 7578 7602
imp 7603 92
imp 7604 92
imp 1561 7605
imp 7606 92
imp 7607 92
all 7608
imp 7609 92
imp 7610 92
all 7611
imp 7612 92
imp 7613 92
all 7614
* 387 3795
= 269 7616
imp 7617 92
all 7618
imp 7619 92
imp 7620 1699
imp 7621 92
imp 7622 1587
imp 7622 92
imp 7624 389
imp 7625 92
imp 7623 7626
imp 7627 92
imp 1581 7628
imp 1102 7629
imp 1811 7630
all 7631
all 7632
all 7633
imp 7634 92
imp 1277 7635
imp 7636 92
imp 7637 92
imp 1561 7638
imp 7639 92
imp 7640 92
all 7641
imp 7642 92
imp 7643 92
all 7644
imp 7645 92
imp 7646 92
all 7647
imp 7648 92
spec 1845 3598 2813
spec 7649 3598 7650
+ 2416 8
= 130 7652
+ 2416 0
+ 3598 8
+ 3598 0
= 7655 7656
imp 3066 3967
imp 7658 92
imp 7659 92
imp 1561 7660
imp 7661 92
imp 7662 92
all 7663
imp 7664 92
imp 7665 92
all 7666
imp 7667 92
imp 725 92
= 504 1
imp 7670 92
imp 3803 1699
imp 7672 92
imp 7673 1587
imp 7673 92
imp 7675 389
imp 7676 92
imp 7674 7677
imp 7678 92
imp 1581 7679
imp 1102 7680
imp 3799 7681
all 7682
all 7683
all 7684
imp 7685 92
imp 5995 7686
imp 7687 92
imp 7688 92
imp 1561 7689
imp 7690 92
imp 7691 92
all 7692
imp 7693 92
imp 7694 92
all 7695
imp 7696 92
s 2527
* 7698 8
s 7699
= 525 7700
imp 7701 92
all 7702
imp 7703 92
* 0 7700
+ 7705 130
= 20 7706
imp 7707 92
all 7708
imp 7709 92
imp 7710 92
imp 7704 7711
imp 7712 92
= 525 7616
imp 7714 92
all 7715
imp 7716 92
imp 7717 7630
all 7718
all 7719
all 7720
imp 7721 92
imp 7713 7722
imp 7723 92
imp 7724 92
imp 1561 7725
imp 7726 92
imp 7727 92
all 7728
imp 7729 92
imp 7730 92
all 7731
imp 7732 92
imp 7733 364
imp 7697 7734
imp 7671 7735
imp 5533 92
= 525 3854
imp 7738 92
all 7739
imp 7740 92
imp 3858 1699
imp 7742 92
imp 7743 1587
imp 7743 92
imp 7745 389
imp 7746 92
imp 7744 7747
imp 7748 92
imp 1581 7749
imp 1102 7750
imp 7741 7751
all 7752
all 7753
all 7754
imp 7755 92
imp 6316 7756
imp 7757 92
imp 7758 92
imp 1561 7759
imp 7760 92
imp 7761 92
all 7762
imp 7763 92
imp 7764 92
all 7765
imp 7766 92
s 2063
* 7768 8
s 7769
= 525 7770
imp 7771 92
all 7772
imp 7773 92
* 0 7770
+ 7775 130
= 20 7776
imp 7777 92
all 7778
imp 7779 92
imp 7780 92
imp 7774 7781
imp 7782 92
* 387 3854
= 525 7784
imp 7785 92
all 7786
imp 7787 92
= 269 7784
imp 7789 92
all 7790
imp 7791 92
imp 7792 1699
imp 7793 92
imp 7794 1587
imp 7794 92
imp 7796 389
imp 7797 92
imp 7795 7798
imp 7799 92
imp 1581 7800
imp 1102 7801
imp 7788 7802
all 7803
all 7804
all 7805
imp 7806 92
imp 7783 7807
imp 7808 92
imp 7809 92
imp 1561 7810
imp 7811 92
imp 7812 92
all 7813
imp 7814 92
imp 7815 92
all 7816
imp 7817 92
imp 7818 389
imp 7767 7819
imp 7737 7820
all 7821
spec 2566 145 2813
spec 7822 8 7823
spec 7736 0 7824
mp 7669 7825 2813
mp 7668 7826 2813
mp 7613 7827 2813
refl 7654
law 7829
subst 7657 0 8 7828 7830
= 2045 3053
imp 7832 92
all 7833
imp 7834 92
+ 3058 504
= 20 7836
imp 7837 92
all 7838
imp 7839 92
imp 7840 92
imp 7835 7841
imp 7842 92
imp 7843 3743
imp 7844 92
imp 7845 92
imp 1561 7846
imp 7847 92
imp 7848 92
all 7849
imp 7850 92
imp 7851 92
all 7852
imp 7853 92
= 2753 7565
imp 7855 92
all 7856
imp 7857 92
+ 7570 761
= 20 7859
imp 7860 92
all 7861
imp 7862 92
imp 7863 92
imp 7858 7864
imp 7865 92
imp 7587 1587
imp 7587 92
imp 7868 389
imp 7869 92
imp 7867 7870
imp 7871 92
imp 1581 7872
imp 1102 7873
imp 7583 7874
all 7875
all 7876
all 7877
imp 7878 92
imp 7866 7879
imp 7880 92
imp 7881 92
imp 1561 7882
imp 7883 92
imp 7884 92
all 7885
imp 7886 92
imp 7887 92
all 7888
imp 7889 92
= 4029 7700
imp 7891 92
all 7892
imp 7893 92
+ 7705 1143
= 20 7895
imp 7896 92
all 7897
imp 7898 92
imp 7899 92
imp 7894 7900
imp 7901 92
imp 7620 1587
imp 7620 92
imp 7904 389
imp 7905 92
imp 7903 7906
imp 7907 92
imp 1581 7908
imp 1102 7909
imp 7717 7910
all 7911
all 7912
all 7913
imp 7914 92
imp 7902 7915
imp 7916 92
imp 7917 92
imp 1561 7918
imp 7919 92
imp 7920 92
all 7921
imp 7922 92
imp 7923 92
all 7924
imp 7925 92
= 2753 3781
imp 7927 92
all 7928
imp 7929 92
+ 3786 761
= 20 7931
imp 7932 92
all 7933
imp 7934 92
imp 7935 92
imp 7930 7936
imp 7937 92
imp 7938 3816
imp 7939 92
imp 7940 92
imp 1561 7941
imp 7942 92
imp 7943 92
all 7944
imp 7945 92
imp 7946 92
all 7947
imp 7948 92
= 145 7656
imp 7733 7950
imp 7949 7951
imp 7926 7952
= 4176 7770
imp 7954 92
all 7955
imp 7956 92
+ 7775 1288
= 20 7958
imp 7959 92
all 7960
imp 7961 92
imp 7962 92
imp 7957 7963
imp 7964 92
imp 7792 1587
imp 7792 92
imp 7967 389
imp 7968 92
imp 7966 7969
imp 7970 92
imp 1581 7971
imp 1102 7972
imp 7788 7973
all 7974
all 7975
all 7976
imp 7977 92
imp 7965 7978
imp 7979 92
imp 7980 92
imp 1561 7981
imp 7982 92
imp 7983 92
all 7984
imp 7985 92
imp 7986 92
all 7987
imp 7988 92
imp 7741 3866
all 7990
all 7991
all 7992
imp 7993 92
imp 6316 7994
imp 7995 92
imp 7996 92
imp 1561 7997
imp 7998 92
imp 7999 92
all 8000
imp 8001 92
imp 8002 92
all 8003
imp 8004 92
= 504 2169
imp 7818 8006
imp 8005 8007
imp 7989 8008
all 8009
s 7579
* 8011 8
s 8012
= 2045 8013
imp 8014 92
all 8015
imp 8016 92
* 0 8013
+ 8018 504
= 20 8019
imp 8020 92
all 8021
imp 8022 92
imp 8023 92
imp 8017 8024
imp 8025 92
* 387 4137
= 525 8027
imp 8028 92
all 8029
imp 8030 92
= 269 8027
imp 8032 92
all 8033
imp 8034 92
imp 8035 1587
imp 8035 92
imp 8037 389
imp 8038 92
imp 8036 8039
imp 8040 92
imp 1581 8041
imp 1102 8042
imp 8031 8043
all 8044
all 8045
all 8046
imp 8047 92
imp 8026 8048
imp 8049 92
imp 8050 92
imp 1561 8051
imp 8052 92
imp 8053 92
all 8054
imp 8055 92
imp 8056 92
all 8057
imp 8058 92
* 4362 8
s 8060
= 503 8061
imp 8062 92
all 8063
imp 8064 92
* 0 8061
+ 8066 145
= 20 8067
imp 8068 92
all 8069
imp 8070 92
imp 8071 92
imp 8065 8072
imp 8073 92
= 525 4137
imp 8075 92
all 8076
imp 8077 92
= 269 4137
imp 8079 92
all 8080
imp 8081 92
imp 8082 1587
imp 8082 92
imp 8084 389
imp 8085 92
imp 8083 8086
imp 8087 92
imp 1581 8088
imp 1102 8089
imp 8078 8090
all 8091
all 8092
all 8093
imp 8094 92
imp 8074 8095
imp 8096 92
imp 8097 92
imp 1561 8098
imp 8099 92
imp 8100 92
all 8101
imp 8102 92
imp 8103 92
all 8104
imp 8105 92
= 525 8013
imp 8107 92
all 8108
imp 8109 92
+ 8018 130
= 20 8111
imp 8112 92
all 8113
imp 8114 92
imp 8115 92
imp 8110 8116
imp 8117 92
imp 8035 1699
imp 8119 92
imp 8120 1587
imp 8120 92
imp 8122 389
imp 8123 92
imp 8121 8124
imp 8125 92
imp 1581 8126
imp 1102 8127
imp 8031 8128
all 8129
all 8130
all 8131
imp 8132 92
imp 8118 8133
imp 8134 92
imp 8135 92
imp 1561 8136
imp 8137 92
imp 8138 92
all 8139
imp 8140 92
imp 8141 92
all 8142
imp 8143 92
imp 8144 2170
imp 8106 8145
imp 8059 8146
all 8147
all 8148
spec 2176 145 2813
spec 8149 130 8150
spec 8010 20 8151
spec 7953 0 8152
mp 7890 8153 2813
mp 7854 8154 2813
mp 7613 8155 2813
subst 4422 7654 7652 7831 8156
mp 7653 2813 8157
intro 8158
gen 8159
mp 7615 7651 8160
intro 8161
dne 8162
intro 8163
intro 8164
intro 8165
intro 8166
gen 8167
gen 8168
gen 8169
gen 8170
mp 2604 7561 8171
intro 8172
= 503 2513
imp 8174 92
all 8175
imp 8176 92
+ 2518 145
= 20 8178
imp 8179 92
all 8180
imp 8181 92
imp 8182 92
imp 8177 8183
imp 8184 92
imp 2531 1825
all 8186
all 8187
all 8188
imp 8189 92
imp 8185 8190
imp 8191 92
imp 8192 92
imp 1561 8193
imp 8194 92
imp 8195 92
all 8196
imp 8197 92
imp 8198 92
all 8199
imp 8200 92
= 503 2049
imp 8202 92
all 8203
imp 8204 92
+ 2054 145
= 20 8206
imp 8207 92
all 8208
imp 8209 92
imp 8210 92
imp 8205 8211
imp 8212 92
imp 8213 2157
imp 8214 92
imp 8215 92
imp 1561 8216
imp 8217 92
imp 8218 92
all 8219
imp 8220 92
imp 8221 92
all 8222
imp 8223 92
imp 2067 1736
all 8225
all 8226
all 8227
imp 8228 92
imp 2142 8229
imp 8230 92
imp 8231 92
imp 1561 8232
imp 8233 92
imp 8234 92
all 8235
imp 8236 92
imp 8237 92
all 8238
imp 8239 92
imp 8240 122
imp 8224 8241
= 503 7565
imp 8243 92
all 8244
imp 8245 92
+ 7570 145
= 20 8247
imp 8248 92
all 8249
imp 8250 92
imp 8251 92
imp 8246 8252
imp 8253 92
imp 8254 7602
imp 8255 92
imp 8256 92
imp 1561 8257
imp 8258 92
imp 8259 92
all 8260
imp 8261 92
imp 8262 92
all 8263
imp 8264 92
imp 7583 3962
all 8266
all 8267
all 8268
imp 8269 92
imp 7578 8270
imp 8271 92
imp 8272 92
imp 1561 8273
imp 8274 92
imp 8275 92
all 8276
imp 8277 92
imp 8278 92
all 8279
imp 8280 92
imp 8281 122
imp 8265 8282
all 8283
imp 1565 7630
all 8285
all 8286
all 8287
imp 8288 92
imp 1519 8289
imp 8290 92
imp 8291 92
imp 1561 8292
imp 8293 92
imp 8294 92
all 8295
imp 8296 92
imp 8297 92
all 8298
imp 8299 92
imp 1565 7681
all 8301
all 8302
all 8303
imp 8304 92
imp 1623 8305
imp 8306 92
imp 8307 92
imp 1561 8308
imp 8309 92
imp 8310 92
all 8311
imp 8312 92
imp 8313 92
all 8314
imp 8315 92
imp 8316 122
imp 8300 8317
all 8318
all 8319
spec 2448 20 2813
spec 8320 2416 8321
spec 8284 0 8322
spec 8242 8 8323
mp 2561 8324 2813
= 2045 3367
imp 8326 92
all 8327
imp 8328 92
+ 3372 504
= 20 8330
imp 8331 92
all 8332
imp 8333 92
imp 8334 92
imp 8329 8335
imp 8336 92
imp 3384 1736
all 8338
all 8339
all 8340
imp 8341 92
imp 8337 8342
imp 8343 92
imp 8344 92
imp 1561 8345
imp 8346 92
imp 8347 92
all 8348
imp 8349 92
imp 8350 92
all 8351
imp 8352 92
+ 761 130
s 8354
* 8355 8
s 8356
= 2045 8357
imp 8358 92
all 8359
imp 8360 92
* 0 8357
+ 8362 504
= 20 8363
imp 8364 92
all 8365
imp 8366 92
imp 8367 92
imp 8361 8368
imp 8369 92
+ 1321 761
= 525 8371
imp 8372 92
all 8373
imp 8374 92
imp 8375 1736
all 8376
all 8377
all 8378
imp 8379 92
imp 8370 8380
imp 8381 92
imp 8382 92
imp 1561 8383
imp 8384 92
imp 8385 92
all 8386
imp 8387 92
imp 8388 92
all 8389
imp 8390 92
+ 1143 130
s 8392
* 8393 8
s 8394
= 503 8395
imp 8396 92
all 8397
imp 8398 92
* 0 8395
+ 8400 145
= 20 8401
imp 8402 92
all 8403
imp 8404 92
imp 8405 92
imp 8399 8406
imp 8407 92
+ 2716 761
= 525 8409
imp 8410 92
all 8411
imp 8412 92
imp 8413 3962
all 8414
all 8415
all 8416
imp 8417 92
imp 8408 8418
imp 8419 92
imp 8420 92
imp 1561 8421
imp 8422 92
imp 8423 92
all 8424
imp 8425 92
imp 8426 92
all 8427
imp 8428 92
all 8429
imp 2596 8430
imp 2568 8431
spec 2492 20 2813
spec 8432 8 8433
mp 2030 8434 2813
mp 2509 8435 2813
spec 8391 20 8436
subst 8353 3595 2416 3698 8437
mp 8201 8325 8438
intro 8439
intro 8440
intro 8441
gen 8442
gen 8443
gen 8444
mp 2567 8173 8445
intro 8446
+ 504 264
s 8448
* 8449 8
s 8450
= 503 8451
imp 8452 92
all 8453
imp 8454 92
* 0 8451
+ 8456 145
= 20 8457
imp 8458 92
all 8459
imp 8460 92
imp 8461 92
imp 8455 8462
imp 8463 92
+ 1288 1403
= 525 8465
imp 8466 92
all 8467
imp 8468 92
imp 8469 1825
all 8470
all 8471
all 8472
imp 8473 92
imp 8464 8474
imp 8475 92
imp 8476 92
imp 1561 8477
imp 8478 92
imp 8479 92
all 8480
imp 8481 92
imp 8482 92
all 8483
imp 8484 92
imp 2488 8485
all 8486
+ 145 1
s 8488
* 8489 8
s 8490
= 525 8491
imp 8492 92
all 8493
imp 8494 92
* 0 8491
+ 8496 130
= 20 8497
imp 8498 92
all 8499
imp 8500 92
imp 8501 92
imp 8495 8502
imp 8503 92
+ 1143 1
= 525 8505
imp 8506 92
all 8507
imp 8508 92
imp 8509 1922
all 8510
all 8511
all 8512
imp 8513 92
imp 8504 8514
imp 8515 92
imp 8516 92
imp 1561 8517
imp 8518 92
imp 8519 92
all 8520
imp 8521 92
imp 8522 92
all 8523
imp 8524 92
ind 2488
imp 3384 1825
all 8527
all 8528
all 8529
imp 8530 92
imp 3380 8531
imp 8532 92
imp 8533 92
imp 1561 8534
imp 8535 92
imp 8536 92
all 8537
imp 8538 92
imp 8539 92
all 8540
imp 8541 92
+ 20 1
= 0 8543
spec 3 8 2813
refl 3423
law 8546
subst 8544 3423 8 8545 8547
subst 8542 8 3423 8548 2813
mp 8525 8526 8549
s 28
+ 20 211
s 153
= 8553 0
+ 54 45
+ 130 9
= 0 8556
= 8556 0
+ 20 252
+ 130 3652
= 8560 0
+ 54 28
+ 54 153
= 8563 252
= 131 2750
spec 18 20 2813
spec 8565 0 8566
refl 8562
law 8568
subst 8564 28 45 8567 8569
+ 130 252
+ 54 131
= 8571 8572
+ 145 11
+ 8 146
= 8574 8575
all 8576
spec 37 20 2813
spec 8577 54 8578
spec 8573 0 8579
subst 8561 8562 8555 8570 8580
= 8556 131
refl 8552
law 8583
subst 8582 211 252 3435 8584
subst 8558 8559 8555 8581 8585
subst 8557 8552 8555 8586 8584
+ 45 54
+ 656 54
= 8589 0
+ 54 20
+ 0 8591
+ 8 252
+ 54 11
= 8593 8594
spec 37 0 2813
spec 36 54 8596
spec 8595 20 8597
+ 20 54
+ 0 8599
+ 130 54
+ 8 8601
= 8602 11
spec 8565 54 8566
refl 8600
law 8605
subst 8603 8599 8591 8604 8606
+ 656 0
+ 8 131
= 8608 8609
spec 25 20 4893
spec 8610 54 8611
subst 8590 8600 8592 8607 8612
subst 8590 8592 8555 8598 8613
s 45
= 0 8589
+ 45 1
s 8617
+ 656 1
s 8619
= 8620 211
add0 45
law 8622
refl 8618
law 8624
subst 8621 8617 45 8623 8625
addS 45 1
law 8627
subst 8590 8618 8615 8626 8628
refl 8588
law 8630
subst 8616 8588 8615 8629 8631
= 8553 211
refl 8551
law 8634
subst 8633 28 45 8567 8635
subst 8554 8615 8588 8632 8636
subst 8554 8588 8555 8614 8637
subst 8554 8555 8552 8587 8638
* 8553 0
= 8640 130
imp 8641 92
all 8642
imp 8643 92
= 8553 891
imp 8645 92
all 8646
imp 8647 92
imp 8648 92
imp 8644 8649
imp 8650 92
+ 8 8551
= 8 8652
imp 8651 8653
imp 8651 92
= 8 8
imp 8655 8656
imp 8657 92
imp 8654 8658
imp 8659 92
+ 761 145
s 8661
* 8662 8
s 8663
= 2045 8664
imp 8665 92
all 8666
imp 8667 92
* 0 8664
+ 8669 504
= 20 8670
imp 8671 92
all 8672
imp 8673 92
imp 8674 92
imp 8668 8675
imp 8676 92
+ 1321 1143
= 525 8678
imp 8679 92
all 8680
imp 8681 92
imp 8682 1736
all 8683
all 8684
all 8685
imp 8686 92
imp 8677 8687
imp 8688 92
imp 8689 92
imp 1561 8690
imp 8691 92
imp 8692 92
all 8693
imp 8694 92
imp 8695 92
all 8696
imp 8697 92
s 151
* 8699 0
= 8700 145
imp 8701 92
all 8702
imp 8703 92
= 8699 891
imp 8705 92
all 8706
imp 8707 92
imp 8708 92
imp 8704 8709
imp 8710 92
+ 20 8553
= 0 8712
imp 8711 8713
imp 8711 92
imp 8715 364
imp 8716 92
imp 8714 8717
imp 8718 92
s 8662
* 8720 8
s 8721
= 525 8722
imp 8723 92
all 8724
imp 8725 92
* 0 8722
+ 8727 130
= 20 8728
imp 8729 92
all 8730
imp 8731 92
imp 8732 92
imp 8726 8733
imp 8734 92
s 8678
= 525 8736
imp 8737 92
all 8738
imp 8739 92
imp 8740 1736
all 8741
all 8742
all 8743
imp 8744 92
imp 8735 8745
imp 8746 92
imp 8747 92
imp 1561 8748
imp 8749 92
imp 8750 92
all 8751
imp 8752 92
imp 8753 92
all 8754
imp 8755 92
imp 8719 8756
imp 8698 8757
+ 1143 504
s 8759
* 8760 8
s 8761
= 503 8762
imp 8763 92
all 8764
imp 8765 92
* 0 8762
+ 8767 145
= 20 8768
imp 8769 92
all 8770
imp 8771 92
imp 8772 92
imp 8766 8773
imp 8774 92
+ 2716 1288
= 525 8776
imp 8777 92
all 8778
imp 8779 92
imp 8780 3962
all 8781
all 8782
all 8783
imp 8784 92
imp 8775 8785
imp 8786 92
imp 8787 92
imp 1561 8788
imp 8789 92
imp 8790 92
all 8791
imp 8792 92
imp 8793 92
all 8794
imp 8795 92
* 2452 0
= 8797 504
imp 8798 92
all 8799
imp 8800 92
= 2452 891
imp 8802 92
all 8803
imp 8804 92
imp 8805 92
imp 8801 8806
imp 8807 92
+ 8 8699
= 0 8809
imp 8808 8810
imp 8808 92
imp 8812 389
imp 8813 92
imp 8811 8814
imp 8815 92
s 8760
* 8817 8
s 8818
= 525 8819
imp 8820 92
all 8821
imp 8822 92
* 0 8819
+ 8824 130
= 20 8825
imp 8826 92
all 8827
imp 8828 92
imp 8829 92
imp 8823 8830
imp 8831 92
s 8776
= 525 8833
imp 8834 92
all 8835
imp 8836 92
imp 8837 3962
all 8838
all 8839
all 8840
imp 8841 92
imp 8832 8842
imp 8843 92
imp 8844 92
imp 1561 8845
imp 8846 92
imp 8847 92
all 8848
imp 8849 92
imp 8850 92
all 8851
imp 8852 92
imp 8816 8853
imp 8796 8854
all 8855
imp 1519 8305
imp 8857 92
imp 8858 92
imp 1561 8859
imp 8860 92
imp 8861 92
all 8862
imp 8863 92
imp 8864 92
all 8865
imp 8866 92
imp 1785 7681
all 8868
all 8869
all 8870
imp 8871 92
imp 1780 8872
imp 8873 92
imp 8874 92
imp 1561 8875
imp 8876 92
imp 8877 92
all 8878
imp 8879 92
imp 8880 92
all 8881
imp 8882 92
imp 1707 8883
imp 8867 8884
all 8885
all 8886
spec 1806 20 2813
spec 8887 28 8888
spec 8856 8 8889
spec 8758 8 8890
mp 2488 8891 2813
+ 8553 0
= 8893 153
imp 8894 92
all 8895
imp 8896 92
spec 199 28 2813
= 131 153
imp 8899 92
all 8900
imp 8901 92
= 8893 130
imp 8903 92
all 8904
imp 8905 92
+ 8699 0
= 8907 145
imp 8908 92
all 8909
imp 8910 92
= 8907 8
imp 8912 92
all 8913
imp 8914 92
imp 1234 8915
imp 8911 8916
+ 2452 0
= 8918 20
imp 8919 92
all 8920
imp 8921 92
= 8918 8
imp 8923 92
all 8924
imp 8925 92
imp 126 8926
imp 8922 8927
all 8928
spec 143 8551 2813
spec 8929 20 8930
spec 8917 28 8931
= 8700 8
imp 8933 92
all 8934
imp 8935 92
imp 210 8915
imp 8936 8937
spec 592 8551 2813
spec 8938 20 8939
mp 8644 2813 2813
intro 8941
intro 8942
mp 8650 2813 8943
intro 8944
dne 8945
mp 8644 8940 8946
mp 2030 8947 2813
mp 8906 8932 8948
= 28 28
spec 8900 0 2813
refl 28
law 8952
mp 8950 8951 8953
intro 8954
mp 8902 8949 8955
mp 8897 8898 8956
intro 8957
mp 8651 8958 2813
intro 8959
dne 8960
intro 8961
mp 8654 2813 8962
intro 3621
mp 8657 8963 8964
intro 8965
mp 8660 8892 8966
subst 8353 8551 8552 8639 8967
intro 8968
gen 8969
mp 8487 8550 8970
intro 8971
intro 8972
gen 8973
gen 8974
mp 2493 8447 8975
intro 8976
imp 3726 7681
all 8978
all 8979
all 8980
imp 8981 92
imp 7843 8982
imp 8983 92
imp 8984 92
imp 1561 8985
imp 8986 92
imp 8987 92
all 8988
imp 8989 92
imp 8990 92
all 8991
= 145 130
= 504 145
* 3051 130
s 8995
= 2753 8996
imp 8997 92
all 8998
imp 8999 92
* 0 8996
+ 9001 761
= 145 9002
imp 9003 92
all 9004
imp 9005 92
imp 9006 92
imp 9000 9007
imp 9008 92
= 4881 1143
imp 9010 92
all 9011
imp 9012 92
= 7284 1288
imp 9014 92
all 9015
imp 9016 92
* 1781 145
s 9018
= 4029 9019
imp 9020 92
all 9021
imp 9022 92
* 0 9019
+ 9024 1143
= 504 9025
imp 9026 92
all 9027
imp 9028 92
imp 9029 92
imp 9023 9030
imp 9031 92
* 1781 20
s 9033
= 10 9034
imp 9035 92
all 9036
imp 9037 92
* 0 9034
+ 9039 8
= 130 9040
imp 9041 92
all 9042
imp 9043 92
imp 9044 92
imp 9038 9045
imp 9046 92
= 761 0
imp 9047 9048
imp 9032 9049
imp 9017 9050
+ 1321 0
= 9052 1321
imp 9053 92
all 9054
imp 9055 92
* 4299 504
s 9057
= 187 9058
imp 9059 92
all 9060
imp 9061 92
* 0 9058
+ 9063 20
= 761 9064
imp 9065 92
all 9066
imp 9067 92
imp 9068 92
imp 9062 9069
imp 9070 92
* 4299 130
s 9072
= 10 9073
imp 9074 92
all 9075
imp 9076 92
* 0 9073
+ 9078 8
= 145 9079
imp 9080 92
all 9081
imp 9082 92
imp 9083 92
imp 9077 9084
imp 9085 92
imp 9086 122
imp 9071 9087
imp 9056 9088
all 9089
= 131 2716
imp 9091 92
all 9092
imp 9093 92
* 264 761
s 9095
= 187 9096
imp 9097 92
all 9098
imp 9099 92
* 0 9096
+ 9101 20
= 1143 9102
imp 9103 92
all 9104
imp 9105 92
imp 9106 92
imp 9100 9107
imp 9108 92
imp 9109 1224
imp 9094 9110
all 9111
all 9112
* 1566 761
s 9114
= 187 9115
imp 9116 92
all 9117
imp 9118 92
* 0 9115
+ 9120 20
= 1143 9121
imp 9122 92
all 9123
imp 9124 92
imp 9125 92
imp 9119 9126
imp 9127 92
imp 1581 122
imp 9128 9129
imp 3726 9130
all 9131
all 9132
imp 9113 9133
all 9134
= 5 1321
imp 9136 92
all 9137
imp 9138 92
s 4906
= 187 9140
imp 9141 92
all 9142
imp 9143 92
* 0 9140
+ 9145 20
= 761 9146
imp 9147 92
all 9148
imp 9149 92
imp 9150 92
imp 9144 9151
imp 9152 92
s 3633
= 10 9154
imp 9155 92
all 9156
imp 9157 92
* 0 9154
+ 9159 8
= 145 9160
imp 9161 92
all 9162
imp 9163 92
imp 9164 92
imp 9158 9165
imp 9166 92
imp 9167 122
imp 9153 9168
imp 9139 9169
all 9170
all 9171
ind 9113
= 252 9154
imp 9174 92
all 9175
imp 9176 92
+ 9159 1
= 145 9178
imp 9179 92
all 9180
imp 9181 92
imp 9182 92
imp 9177 9183
imp 9184 92
* 54 145
s 9186
= 187 9187
imp 9188 92
all 9189
imp 9190 92
* 0 9187
+ 9192 20
= 504 9193
imp 9194 92
all 9195
imp 9196 92
imp 9197 92
imp 9191 9198
imp 9199 92
= 10 9187
imp 9201 92
all 9202
imp 9203 92
+ 9192 8
= 504 9205
imp 9206 92
all 9207
imp 9208 92
imp 9209 92
imp 9204 9210
imp 9211 92
imp 9212 122
imp 9200 9213
= 10 9140
imp 9215 92
all 9216
imp 9217 92
+ 9145 8
= 761 9219
imp 9220 92
all 9221
imp 9222 92
imp 9223 92
imp 9218 9224
imp 9225 92
imp 9226 122
imp 9153 9227
all 9228
= 10 9096
imp 9230 92
all 9231
imp 9232 92
+ 9101 8
= 1143 9234
imp 9235 92
all 9236
imp 9237 92
imp 9238 92
imp 9233 9239
imp 9240 92
imp 9241 122
imp 9109 9242
all 9243
all 9244
= 1288 1095
imp 9246 92
all 9247
imp 9248 92
imp 9249 92
imp 1093 9250
imp 9251 92
= 1288 1216
imp 9253 92
all 9254
imp 9255 92
imp 9256 92
imp 1215 9257
imp 9258 92
imp 9259 122
imp 9252 9260
all 9261
all 9262
all 9263
spec 1229 130 2813
spec 9264 20 9265
spec 9245 1 9266
spec 9229 0 9267
spec 9214 1 9268
mp 9167 9269 2813
mp 9185 9270 2813
subst 389 0 1 9271 6537
= 252 9140
imp 9273 92
all 9274
imp 9275 92
+ 9145 1
= 761 9277
imp 9278 92
all 9279
imp 9280 92
imp 9281 92
imp 9276 9282
imp 9283 92
s 4908
= 525 9285
imp 9286 92
all 9287
imp 9288 92
* 0 9285
+ 9290 130
= 1143 9291
imp 9292 92
all 9293
imp 9294 92
imp 9295 92
imp 9289 9296
imp 9297 92
= 10 9285
imp 9299 92
all 9300
imp 9301 92
+ 9290 8
= 1143 9303
imp 9304 92
all 9305
imp 9306 92
imp 9307 92
imp 9302 9308
imp 9309 92
imp 9310 546
imp 9298 9311
* 54 1143
s 9313
= 187 9314
imp 9315 92
all 9316
imp 9317 92
* 0 9314
+ 9319 20
= 1288 9320
imp 9321 92
all 9322
imp 9323 92
imp 9324 92
imp 9318 9325
imp 9326 92
= 10 9314
imp 9328 92
all 9329
imp 9330 92
+ 9319 8
= 1288 9332
imp 9333 92
all 9334
imp 9335 92
imp 9336 92
imp 9331 9337
imp 9338 92
imp 9339 122
imp 9327 9340
all 9341
* 264 1288
s 9343
= 187 9344
imp 9345 92
all 9346
imp 9347 92
* 0 9344
+ 9349 20
= 1321 9350
imp 9351 92
all 9352
imp 9353 92
imp 9354 92
imp 9348 9355
imp 9356 92
= 10 9344
imp 9358 92
all 9359
imp 9360 92
+ 9349 8
= 1321 9362
imp 9363 92
all 9364
imp 9365 92
imp 9366 92
imp 9361 9367
imp 9368 92
imp 9369 122
imp 9357 9370
all 9371
all 9372
= 2716 1095
imp 9374 92
all 9375
imp 9376 92
imp 9377 92
imp 1093 9378
imp 9379 92
= 2716 1216
imp 9381 92
all 9382
imp 9383 92
imp 9384 92
imp 1215 9385
imp 9386 92
imp 9387 122
imp 9380 9388
all 9389
all 9390
all 9391
spec 1229 504 2813
spec 9392 145 9393
spec 9373 1 9394
spec 9342 8 9395
spec 9312 1 9396
mp 9153 9397 2813
mp 9284 9398 2813
subst 546 1 0 9272 9399
intro 9400
intro 9401
intro 9402
gen 9403
gen 9404
mp 9172 9173 9405
* 502 1143
s 9407
= 10 9408
imp 9409 92
all 9410
imp 9411 92
* 0 9408
+ 9413 8
= 1288 9414
imp 9415 92
all 9416
imp 9417 92
imp 9418 92
imp 9412 9419
imp 9420 92
imp 9421 92
all 9422
imp 1330 92
all 9424
imp 9425 92
= 2716 963
imp 9427 92
all 9428
imp 9429 92
imp 9430 92
imp 952 9431
imp 9432 92
imp 9433 92
all 9434
imp 9435 92
all 9436
spec 980 761 2813
spec 9437 504 9438
spec 9426 20 9439
* 505 761
s 9441
= 10 9442
imp 9443 92
all 9444
imp 9445 92
* 0 9442
+ 9447 8
= 1143 9448
imp 9449 92
all 9450
imp 9451 92
imp 9452 92
imp 9446 9453
imp 9454 92
imp 9455 92
all 9456
imp 1297 92
all 9458
imp 9459 92
= 1321 963
imp 9461 92
all 9462
imp 9463 92
imp 9464 92
imp 952 9465
imp 9466 92
imp 9467 92
all 9468
imp 9469 92
all 9470
spec 980 504 2813
spec 9471 145 9472
spec 9460 130 9473
* 505 0
= 9475 8027
imp 9476 92
all 9477
imp 9478 92
= 505 891
imp 9480 92
all 9481
imp 9482 92
imp 9483 92
imp 9479 9484
imp 9485 92
imp 9486 92
= 9475 4137
imp 9488 92
all 9489
imp 9490 92
imp 9491 9484
imp 9492 92
imp 9493 92
+ 0 502
= 20 9495
imp 9493 9496
imp 9494 546
imp 9498 92
imp 9497 9499
* 1765 761
s 9501
= 525 9502
imp 9503 92
all 9504
imp 9505 92
* 0 9502
+ 9507 130
= 1143 9508
imp 9509 92
all 9510
imp 9511 92
imp 9512 92
imp 9506 9513
imp 9514 92
= 2045 3854
imp 9516 92
all 9517
imp 9518 92
= 2753 4137
imp 9520 92
all 9521
imp 9522 92
* 1403 1143
s 9524
= 187 9525
imp 9526 92
all 9527
imp 9528 92
* 0 9525
+ 9530 20
= 1288 9531
imp 9532 92
all 9533
imp 9534 92
imp 9535 92
imp 9529 9536
imp 9537 92
* 6590 1143
s 9539
= 10 9540
imp 9541 92
all 9542
imp 9543 92
* 0 9540
+ 9545 8
= 1288 9546
imp 9547 92
all 9548
imp 9549 92
imp 9550 92
imp 9544 9551
imp 9552 92
* 1403 0
= 9554 5213
imp 9555 92
all 9556
imp 9557 92
= 1403 891
imp 9559 92
all 9560
imp 9561 92
imp 9562 92
imp 9558 9563
imp 9564 92
+ 8 505
= 0 9566
imp 9565 9567
imp 9565 92
imp 9569 389
imp 9570 92
imp 9568 9571
imp 9572 92
imp 9553 9573
imp 9538 9574
imp 9523 9575
= 4029 5213
imp 9577 92
all 9578
imp 9579 92
* 3051 1288
s 9581
= 187 9582
imp 9583 92
all 9584
imp 9585 92
* 0 9582
+ 9587 20
= 1321 9588
imp 9589 92
all 9590
imp 9591 92
imp 9592 92
imp 9586 9593
imp 9594 92
* 4310 1288
s 9596
= 10 9597
imp 9598 92
all 9599
imp 9600 92
* 0 9597
+ 9602 8
= 1321 9603
imp 9604 92
all 9605
imp 9606 92
imp 9607 92
imp 9601 9608
imp 9609 92
* 3051 0
= 9611 5358
imp 9612 92
all 9613
imp 9614 92
= 3051 891
imp 9616 92
all 9617
imp 9618 92
imp 9619 92
imp 9615 9620
imp 9621 92
+ 8 1403
= 0 9623
imp 9622 9624
imp 9622 92
imp 9626 389
imp 9627 92
imp 9625 9628
imp 9629 92
imp 9610 9630
imp 9595 9631
imp 9580 9632
all 9633
= 525 5358
imp 9635 92
all 9636
imp 9637 92
* 264 1321
s 9639
= 187 9640
imp 9641 92
all 9642
imp 9643 92
* 0 9640
+ 9645 20
= 2716 9646
imp 9647 92
all 9648
imp 9649 92
imp 9650 92
imp 9644 9651
imp 9652 92
* 1566 1321
s 9654
= 10 9655
imp 9656 92
all 9657
imp 9658 92
* 0 9655
+ 9660 8
= 2716 9661
imp 9662 92
all 9663
imp 9664 92
imp 9665 92
imp 9659 9666
imp 9667 92
v n16
= 269 9669
imp 9670 92
all 9671
imp 9672 92
imp 9673 1699
imp 9674 92
imp 9675 1587
imp 9675 92
imp 9677 389
imp 9678 92
imp 9676 9679
imp 9680 92
imp 9668 9681
imp 9653 9682
imp 9638 9683
all 9684
all 9685
spec 9686 145 2813
spec 9634 0 9687
spec 9576 20 9688
mp 9519 9689 2813
mp 9455 9690 2813
mp 9515 9691 2813
mp 9498 2813 2813
intro 9693
intro 9694
mp 9500 9692 9695
intro 9696
dne 9697
imp 9479 9491
imp 9491 9479
imp 9700 92
imp 9699 9701
* 387 5213
= 62 9703
imp 9704 92
all 9705
imp 9706 92
= 62 5213
imp 9708 92
all 9709
imp 9710 92
imp 9707 9711
imp 9711 9707
imp 9713 92
imp 9712 9714
imp 9715 92
imp 895 9716
spec 2427 3854 2813
spec 9717 502 9718
mp 9483 2813 2813
intro 9720
intro 9721
mp 9492 2813 9722
intro 9723
dne 9724
mp 9483 9719 9725
mp 9700 2813 2813
intro 9727
intro 9728
mp 9702 9726 9729
intro 9730
dne 9731
mp 9491 2813 2813
intro 9733
intro 9734
mp 9492 2813 9735
intro 9736
dne 9737
mp 9491 9732 9738
mp 9479 2813 9739
mp 9483 9740 9725
intro 9741
mp 9486 2813 9742
intro 9743
mp 9494 9698 9744
subst 344 20 0 9745 6857
* 505 1288
s 9747
= 187 9748
imp 9749 92
all 9750
imp 9751 92
* 0 9748
+ 9753 20
= 1321 9754
imp 9755 92
all 9756
imp 9757 92
imp 9758 92
imp 9752 9759
imp 9760 92
+ 504 0
= 9762 3854
imp 9763 92
all 9764
imp 9765 92
= 4877 4137
imp 9767 92
all 9768
imp 9769 92
* 1403 1321
s 9771
= 525 9772
imp 9773 92
all 9774
imp 9775 92
* 0 9772
+ 9777 130
= 2716 9778
imp 9779 92
all 9780
imp 9781 92
imp 9782 92
imp 9776 9783
imp 9784 92
= 10 9525
imp 9786 92
all 9787
imp 9788 92
+ 9530 8
= 1288 9790
imp 9791 92
all 9792
imp 9793 92
imp 9794 92
imp 9789 9795
imp 9796 92
imp 9797 546
imp 9785 9798
imp 9770 9799
= 4881 5213
imp 9801 92
all 9802
imp 9803 92
* 3051 2716
s 9805
= 187 9806
imp 9807 92
all 9808
imp 9809 92
* 0 9806
+ 9811 20
= 3795 9812
imp 9813 92
all 9814
imp 9815 92
imp 9816 92
imp 9810 9817
imp 9818 92
= 10 9582
imp 9820 92
all 9821
imp 9822 92
+ 9587 8
= 1321 9824
imp 9825 92
all 9826
imp 9827 92
imp 9828 92
imp 9823 9829
imp 9830 92
imp 9831 122
imp 9819 9832
imp 9804 9833
all 9834
spec 9835 8 2813
spec 9800 0 9836
= 9762 505
imp 9838 92
all 9839
imp 9840 92
= 4877 1403
imp 9842 92
all 9843
imp 9844 92
= 2753 8
imp 9846 92
all 9847
imp 9848 92
= 4877 8
imp 9850 92
all 9851
imp 9852 92
imp 9849 9853
imp 9845 9854
= 4881 20
imp 9856 92
all 9857
imp 9858 92
= 4881 8
imp 9860 92
all 9861
imp 9862 92
imp 126 9863
imp 9859 9864
all 9865
spec 143 145 2813
spec 9866 502 9867
spec 9855 3795 9868
spec 120 145 2813
mp 9841 9869 9870
mp 9519 9871 2813
mp 9766 9837 9872
mp 9761 9873 2813
mp 9455 9874 2813
subst 546 0 20 9746 9875
+ 8 502
= 130 9877
imp 9486 9878
imp 9487 545
imp 9880 92
imp 9879 9881
* 1765 1288
s 9883
= 503 9884
imp 9885 92
all 9886
imp 9887 92
* 0 9884
+ 9889 145
= 1321 9890
imp 9891 92
all 9892
imp 9893 92
imp 9894 92
imp 9888 9895
imp 9896 92
* 6590 1321
s 9898
= 10 9899
imp 9900 92
all 9901
imp 9902 92
* 0 9899
+ 9904 8
= 2716 9905
imp 9906 92
all 9907
imp 9908 92
imp 9909 92
imp 9903 9910
imp 9911 92
= 9554 9703
imp 9913 92
all 9914
imp 9915 92
imp 9916 9563
imp 9917 92
+ 20 505
= 0 9919
imp 9918 9920
imp 9918 92
imp 9922 364
imp 9923 92
imp 9921 9924
imp 9925 92
imp 9912 9926
imp 9785 9927
imp 9523 9928
* 4310 2716
s 9930
= 10 9931
imp 9932 92
all 9933
imp 9934 92
* 0 9931
+ 9936 8
= 3795 9937
imp 9938 92
all 9939
imp 9940 92
imp 9941 92
imp 9935 9942
imp 9943 92
* 387 5358
= 9611 9945
imp 9946 92
all 9947
imp 9948 92
imp 9949 9620
imp 9950 92
imp 9951 9624
imp 9951 92
imp 9953 389
imp 9954 92
imp 9952 9955
imp 9956 92
imp 9944 9957
imp 9819 9958
imp 9580 9959
all 9960
* 264 3795
s 9962
= 187 9963
imp 9964 92
all 9965
imp 9966 92
* 0 9963
+ 9968 20
= 3854 9969
imp 9970 92
all 9971
imp 9972 92
imp 9973 92
imp 9967 9974
imp 9975 92
* 1566 3795
s 9977
= 10 9978
imp 9979 92
all 9980
imp 9981 92
* 0 9978
+ 9983 8
= 3854 9984
imp 9985 92
all 9986
imp 9987 92
imp 9988 92
imp 9982 9989
imp 9990 92
* 387 9669
= 269 9992
imp 9993 92
all 9994
imp 9995 92
imp 9996 1699
imp 9997 92
imp 9998 1587
imp 9998 92
imp 10000 389
imp 10001 92
imp 9999 10002
imp 10003 92
imp 9991 10004
imp 9976 10005
imp 9638 10006
all 10007
all 10008
spec 10009 145 2813
spec 9961 8 10010
spec 9929 130 10011
mp 9519 10012 2813
mp 9761 10013 2813
mp 9897 10014 2813
mp 9880 2813 2813
intro 10016
intro 10017
mp 9882 10015 10018
intro 10019
dne 10020
mp 9487 10021 2813
subst 4422 8 20 9876 10022
mp 6848 2813 10023
intro 10024
= 9919 0
mp 9497 2813 2813
intro 10027
intro 10028
mp 9500 9692 10029
intro 10030
dne 10031
mp 9485 2813 9722
intro 10033
dne 10034
mp 9483 9719 10035
mp 9699 2813 2813
intro 10037
intro 10038
mp 9702 10036 10039
intro 10040
dne 10041
mp 9479 2813 2813
intro 10043
intro 10044
mp 9485 2813 10045
intro 10046
dne 10047
mp 9479 10042 10048
mp 9491 2813 10049
mp 9483 10050 10035
intro 10051
mp 9493 10032 10052
subst 344 20 9495 10053 6857
+ 0 505
= 9919 10055
refl 9877
law 10057
subst 10056 8 0 9875 10058
subst 10026 9495 20 10054 10059
mp 9879 2813 2813
intro 10061
intro 10062
mp 9882 10015 10063
intro 10064
dne 10065
mp 9486 10066 2813
subst 4422 9877 20 10060 10067
mp 6848 2813 10068
intro 10069
mp 9487 10025 10070
intro 10071
dne 10072
mp 6848 2813 10073
intro 10074
gen 10075
mp 9457 9474 10076
intro 10077
dne 10078
mp 40 2813 10079
intro 10080
gen 10081
mp 9423 9440 10082
intro 10083
dne 10084
intro 10085
intro 10086
intro 10087
gen 10088
gen 10089
intro 10090
gen 10091
mp 9135 9406 10092
spec 9113 761 10093
spec 9090 504 10094
spec 9051 145 10095
spec 110 761 2813
mp 9013 10096 10097
mp 9009 10098 2813
mp 7843 10099 2813
intro 10100
mp 8981 2813 2813
intro 10102
intro 10103
mp 8983 2813 10104
intro 10105
dne 10106
mp 8981 10101 10107
intro 10108
mp 7843 2813 2813
intro 10110
intro 10111
mp 8983 2813 10112
intro 10113
dne 10114
mp 7843 10109 10115
intro 10116
mp 8984 2813 2813
intro 10118
intro 10119
mp 8986 2813 10120
intro 10121
dne 10122
mp 8984 10117 10123
intro 10124
mp 1561 2813 2813
intro 10126
intro 10127
mp 8986 2813 10128
intro 10129
dne 10130
mp 1561 10125 10131
intro 10132
mp 8987 10133 2813
mp 8994 2813 10134
intro 10135
gen 10136
mp 8989 2813 10137
intro 10138
dne 10139
mp 8993 2813 10140
intro 10141
gen 10142
mp 8992 2813 10143
intro 10144
dne 10145
intro 10146
mp 2432 2813 2813
intro 10148
intro 10149
mp 2434 2813 10150
intro 10151
dne 10152
mp 2432 10147 10153
intro 10154
mp 1519 2813 2813
intro 10156
intro 10157
mp 2434 2813 10158
intro 10159
dne 10160
mp 1519 10155 10161
intro 10162
mp 2435 2813 2813
intro 10164
intro 10165
mp 2437 2813 10166
intro 10167
dne 10168
mp 2435 10163 10169
intro 10170
mp 2437 2813 10128
intro 10172
dne 10173
mp 1561 10171 10174
intro 10175
mp 2438 10176 2813
mp 6848 2813 10177
intro 10178
gen 10179
mp 2440 2813 10180
intro 10181
dne 10182
mp 40 2813 10183
intro 10184
gen 10185
mp 2443 2813 10186
intro 10187
dne 10188
intro 10189
intro 10190
gen 10191
gen 10192
gen 10193
gen 10194
mp 2449 8977 10195
intro 10196
= 62 4293
imp 10198 92
all 10199
imp 10200 92
imp 10201 932
imp 932 10201
imp 10203 92
imp 10202 10204
= 62 4527
imp 10206 92
all 10207
imp 10208 92
imp 10209 1053
imp 1053 10209
imp 10211 92
imp 10210 10212
imp 10213 92
imp 2409 10214
= 62 164
imp 10216 92
all 10217
imp 10218 92
imp 10219 1126
imp 1126 10219
imp 10221 92
imp 10220 10222
imp 10223 92
imp 2357 10224
all 10225
spec 2369 8 2813
spec 10226 387 10227
spec 10215 0 10228
spec 2414 0 2813
mp 2411 2813 2813
intro 10231
intro 10232
mp 2413 10230 10233
intro 10234
dne 10235
mp 895 10236 2813
mp 2409 10229 10237
mp 10202 2813 2813
intro 10239
intro 10240
mp 10205 10238 10241
intro 10242
dne 10243
= 0 4293
subst 10245 1486 4600 4748 4746
subst 4829 4600 1486 10246 4839
subst 471 876 1486 10247 2813
mp 10201 10244 10248
intro 10249
mp 2421 2813 10250
= 0 2416
subst 10252 876 4600 4839 4837
subst 4714 4600 876 10253 4748
= 73 166
imp 10255 92
all 10256
imp 10257 92
imp 821 10258
spec 923 0 2813
spec 922 8 10260
spec 10259 387 10261
mp 932 10262 2813
subst 471 1486 876 10254 10263
intro 10264
mp 2422 10251 10265
intro 10266
intro 10267
gen 10268
gen 10269
mp 2428 10197 10270
intro 10271
spec 2405 0 2813
mp 2401 2813 2813
intro 10274
intro 10275
mp 2404 10273 10276
intro 10277
dne 10278
spec 2372 0 2813
spec 2371 387 10280
mp 2409 10281 2813
mp 2400 10279 10282
intro 10283
mp 2410 2813 10284
imp 2400 2409
spec 2372 387 2813
spec 10286 0 10287
mp 2402 2813 2813
intro 10289
intro 10290
mp 2404 10273 10291
intro 10292
dne 10293
mp 895 10294 2813
mp 2400 10288 10295
intro 10296
mp 2411 10285 10297
intro 10298
gen 10299
mp 2415 10272 10300
intro 10301
spec 900 0 2813
mp 896 2813 2813
intro 10304
intro 10305
mp 899 10303 10306
intro 10307
dne 10308
= 54 387
= 1352 387
imp 10311 92
all 10312
imp 10313 92
= 1352 8
imp 10315 92
all 10316
imp 10317 92
= 54 0
imp 10319 92
imp 10318 10320
spec 207 54 2813
spec 10321 387 10322
+ 387 1
= 10324 387
spec 10312 1 2813
= 10324 0
= 0 387
refl 387
law 10329
subst 10328 387 3204 3225 10330
+ 3204 1
add0 3204
law 10333
= 10324 2
refl 10324
law 10336
subst 10335 387 3204 3225 10337
subst 10327 10332 3204 10334 10338
subst 10327 3204 387 10331 10339
mp 10325 10326 10340
intro 10341
mp 10314 10323 10342
= 399 387
imp 10344 92
all 10345
imp 10346 92
spec 2399 387 2813
spec 95 387 2813
mp 10347 10348 10349
spec 430 0 2813
mp 426 2813 2813
intro 10352
intro 10353
mp 429 10351 10354
intro 10355
dne 10356
mp 421 10357 2813
mp 425 10350 10358
subst 10328 387 54 10359 10330
mp 10310 10343 10360
intro 10361
mp 867 10309 10362
intro 10363
mp 2401 2813 10364
imp 2398 2355
all 10366
* 0 387
+ 10368 54
+ 1486 54
= 10370 0
subst 364 8 891 2813 3621
+ 54 417
= 0 877
= 877 0
+ 417 54
+ 4600 54
= 10377 0
+ 0 252
spec 8595 0 8597
+ 0 2822
+ 8 2823
= 10382 11
refl 10381
law 10384
subst 10383 2822 252 3418 10385
spec 4971 54 4972
subst 10378 10381 10379 10386 10387
subst 10378 10379 10373 10380 10388
= 877 2822
refl 891
law 10391
subst 10390 399 417 4995 10392
subst 10375 10376 10373 10389 10393
subst 10374 891 10373 10394 10392
= 10370 2822
= 1486 0
* 0 3204
= 4715 0
+ 55 55
= 4718 0
+ 0 55
= 4721 11
spec 56 0 2813
refl 10402
law 10405
subst 10403 55 0 10404 10406
+ 0 3401
= 4718 10408
refl 10400
law 10410
subst 10409 55 0 10404 10411
subst 10401 10402 417 10407 10412
* 8 252
+ 3401 62
= 10414 10415
spec 77 0 2813
spec 76 54 10417
spec 10416 54 10418
subst 10399 10400 417 10413 10419
= 1486 62
refl 10368
law 10422
subst 10421 387 3204 3225 10423
subst 10397 10398 417 10420 10424
refl 10369
law 10426
subst 10396 10368 417 10425 10427
subst 10371 10376 10373 10389 10428
subst 10371 10373 891 10395 10429
subst 10371 891 8 10372 10430
+ 4293 54
= 62 10432
imp 10433 92
all 10434
imp 10435 92
imp 10436 2407
all 10437
+ 4527 54
= 62 10439
imp 10440 92
all 10441
imp 10442 92
imp 10443 2332
all 10444
imp 10443 412
imp 932 10446
all 10447
imp 10445 10448
spec 2372 10369 2813
spec 10449 387 10450
spec 2393 0 2813
spec 2392 387 10452
mp 10438 10451 10453
subst 2400 10369 8 10431 10454
mp 10367 2813 10455
intro 10456
gen 10457
mp 894 2813 10458
intro 10459
dne 10460
intro 10461
mp 2402 10365 10462
intro 10463
gen 10464
mp 2406 10302 10465
intro 10466
spec 2384 0 2813
= 73 530
imp 10469 92
all 10470
imp 10471 92
+ 530 8
= 73 10473
imp 10474 92
all 10475
imp 10476 92
imp 10477 471
imp 10472 10478
spec 452 0 2813
spec 451 72 10480
spec 10479 54 10481
* 8 20
= 0 312
= 346 2660
spec 69 20 2813
spec 10485 8 10486
refl 72
law 10488
subst 10484 72 10483 10487 10489
spec 10259 20 10261
mp 932 10491 2813
subst 471 10483 72 10490 10492
mp 2361 10482 10493
mp 2390 10494 2813
mp 2342 10468 10495
intro 10496
intro 10497
gen 10498
gen 10499
gen 10500
mp 2394 10467 10501
intro 10502
spec 2382 0 2813
spec 2381 54 10504
mp 2342 10505 2813
spec 100 0 2813
mp 100 10506 10507
intro 10508
gen 10509
mp 2385 10503 10510
intro 10511
imp 928 546
imp 139 10513
spec 232 8 2813
spec 10514 0 10515
imp 210 139
imp 448 10517
spec 592 8 2813
spec 10518 0 10519
mp 471 10520 2813
mp 210 10521 2813
mp 126 10516 10522
spec 592 0 2813
spec 591 8 10524
mp 932 10525 2813
mp 2450 10526 2813
mp 222 10523 10527
mp 122 2813 10528
intro 10529
subst 364 8 1 2813 3621
subst 122 1 8 10531 2813
intro 10532
= 51 20
imp 10534 92
all 10535
imp 10536 92
spec 2378 8 2813
subst 1053 0 1 2813 2813
mp 10537 10538 10539
mp 302 10533 10540
subst 389 0 8 10541 6537
mp 122 2813 10542
intro 10543
mp 210 10530 10544
intro 10545
dne 10546
mp 122 2813 10547
intro 10548
subst 389 0 1 2813 6537
subst 546 1 0 10550 2813
intro 10551
spec 2378 0 2813
subst 932 8 1 2813 2813
mp 2377 10553 10554
mp 209 10552 10555
mp 122 2813 10556
intro 10557
mp 2450 10549 10558
intro 10559
dne 10560
intro 10561
intro 10562
gen 10563
gen 10564
mp 2383 10512 10565
intro 10566
spec 52 0 2813
= 0 708
refl 51
law 10570
subst 10569 51 8 2813 10571
subst 546 51 1 10568 10572
mp 302 2813 10573
intro 10574
gen 10575
mp 2376 2813 10576
intro 10577
dne 10578
intro 10579
gen 10580
mp 2379 10567 10581
intro 10582
imp 1126 2355
spec 10584 0 2813
mp 1053 10585 2813
mp 932 10586 2813
intro 10587
intro 10588
gen 10589
intro 10590
gen 10591
gen 10592
mp 2373 10583 10593
intro 10594
= 62 166
imp 10596 92
all 10597
imp 10598 92
imp 1053 2342
imp 932 10600
all 10601
imp 10602 92
imp 2338 10603
imp 10604 92
imp 10605 92
imp 100 10606
imp 10607 92
= 58 130
imp 10609 92
all 10610
imp 10611 92
imp 1126 2342
imp 1053 10613
all 10614
imp 10615 92
imp 10612 10616
imp 10617 92
imp 10618 92
imp 2338 10619
imp 10620 92
= 62 530
imp 10622 92
all 10623
imp 10624 92
= 62 2828
imp 10626 92
all 10627
imp 10628 92
imp 10625 10629
imp 10219 10630
imp 10621 10631
= 58 145
imp 10633 92
all 10634
imp 10635 92
imp 1009 2342
imp 1126 10637
all 10638
imp 10639 92
imp 10636 10640
imp 10641 92
imp 10642 92
imp 10612 10643
imp 10644 92
= 62 3402
imp 10646 92
all 10647
imp 10648 92
imp 2315 10649
imp 2320 10650
imp 10645 10651
all 10652
imp 2296 1126
imp 1009 10654
all 10655
imp 10656 92
imp 2288 10657
imp 10658 92
imp 10659 92
imp 2292 10660
imp 10661 92
imp 2310 2320
imp 2315 10663
imp 10662 10664
all 10665
all 10666
spec 2327 0 2813
spec 2326 8 10668
spec 10667 54 10669
spec 10653 20 10670
spec 10632 0 10671
spec 2353 0 2813
spec 2352 8 10673
mp 2357 10674 2813
mp 10608 10672 10675
= 4834 73
spec 10597 20 2813
= 0 166
spec 10485 0 10486
refl 73
law 10681
subst 10679 73 4834 10680 10682
mp 10677 10678 10683
intro 10684
mp 10599 10676 10685
mp 2361 10686 2813
subst 471 3402 20 5831 10687
intro 10688
mp 2362 2813 10689
= 73 145
imp 10691 92
all 10692
imp 10693 92
= 73 475
imp 10695 92
all 10696
imp 10697 92
imp 10694 10698
spec 922 20 10260
spec 10699 8 10700
mp 1053 10701 2813
intro 10702
mp 2363 10690 10703
intro 10704
intro 10705
gen 10706
gen 10707
gen 10708
mp 2370 10595 10709
intro 10710
spec 100 8 2813
mp 2338 2813 10712
mp 100 2813 10507
spec 2330 0 2813
spec 2329 54 10715
mp 412 10716 10587
intro 10717
intro 10718
gen 10719
mp 2345 10714 10720
intro 10721
mp 2348 10713 10722
intro 10723
intro 10724
gen 10725
gen 10726
mp 2354 10711 10727
intro 10728
spec 95 8 2813
subst 448 8 0 2813 10730
intro 10731
gen 10732
gen 10733
mp 2331 10729 10734
intro 10735
= 62 5563
imp 10737 92
all 10738
imp 10739 92
= 62 1411
imp 10741 92
all 10742
imp 10743 92
= 62 2699
imp 10745 92
all 10746
imp 10747 92
= 62 3496
imp 10749 92
all 10750
imp 10751 92
imp 10752 932
imp 10748 10753
all 10754
imp 10755 92
imp 10744 10756
imp 10757 92
imp 10758 92
imp 10740 10759
imp 10760 92
imp 10761 92
all 10762
= 62 4030
imp 10764 92
all 10765
imp 10766 92
imp 10767 2188
all 10768
imp 10769 92
imp 932 10770
imp 10771 92
imp 10772 92
imp 10748 10773
imp 10774 92
imp 10775 92
all 10776
imp 10777 92
* 8 145
spec 2283 10779 2813
spec 10778 3902 10780
* 130 145
= 73 10782
imp 10783 92
all 10784
imp 10785 92
= 346 1411
imp 10787 92
all 10788
imp 10789 92
= 346 5563
imp 10791 92
all 10792
imp 10793 92
mp 10758 2813 2813
intro 10795
intro 10796
mp 10760 2813 10797
intro 10798
dne 10799
mp 10755 2813 2813
intro 10801
intro 10802
mp 10757 10800 10803
intro 10804
dne 10805
spec 10754 20 10806
= 2306 2306
spec 10792 504 2813
refl 2306
law 10810
mp 10808 10809 10811
intro 10812
mp 10794 10807 10813
= 2311 2311
spec 10788 145 2813
refl 2311
law 10817
mp 10815 10816 10818
intro 10819
mp 10790 10814 10820
* 145 504
= 346 10822
imp 10823 92
all 10824
imp 10825 92
= 73 10822
imp 10827 92
all 10828
imp 10829 92
= 477 8
imp 10831 92
all 10832
imp 10833 92
imp 448 10834
imp 2213 10835
= 598 20
imp 10837 92
all 10838
imp 10839 92
= 598 8
imp 10841 92
all 10842
imp 10843 92
imp 471 10844
imp 10840 10845
all 10846
spec 1853 20 2813
spec 10847 8 10848
spec 10836 10782 10849
= 346 3496
imp 10851 92
all 10852
imp 10853 92
= 346 2699
imp 10855 92
all 10856
imp 10857 92
* 504 1143
= 62 10859
imp 10860 92
all 10861
imp 10862 92
imp 10863 1053
imp 10767 10864
= 73 3496
imp 10866 92
all 10867
imp 10868 92
all 10865
imp 10870 92
imp 10869 10871
= 73 2699
imp 10873 92
all 10874
imp 10875 92
imp 10872 92
imp 10877 92
imp 10876 10878
mp 10877 2813 2813
intro 10880
intro 10881
mp 10879 2813 10882
intro 10883
dne 10884
mp 10870 2813 2813
intro 10886
intro 10887
mp 10872 10885 10888
intro 10889
dne 10890
spec 10865 20 10891
mp 10858 10892 2813
mp 10854 10893 2813
mp 440 10850 10894
* 504 761
= 62 10896
imp 10897 92
all 10898
imp 10899 92
* 504 20
* 10901 0
= 10902 595
imp 10903 92
all 10904
imp 10905 92
imp 471 10906
* 761 20
* 10908 0
= 10909 762
imp 10910 92
all 10911
imp 10912 92
imp 471 10913
all 10914
spec 2043 130 2813
spec 10915 0 10916
spec 10907 145 10917
= 62 1143
imp 10919 92
all 10920
imp 10921 92
= 62 1288
imp 10923 92
all 10924
imp 10925 92
imp 10922 2296
imp 10926 10927
= 598 761
imp 10929 92
all 10930
imp 10931 92
all 10928
imp 10933 92
imp 10932 10934
= 598 1143
imp 10936 92
all 10937
imp 10938 92
imp 10935 92
imp 10940 92
imp 10939 10941
mp 10940 2813 2813
intro 10943
intro 10944
mp 10942 2813 10945
intro 10946
dne 10947
mp 10933 2813 2813
intro 10949
intro 10950
mp 10935 10948 10951
intro 10952
dne 10953
spec 10928 0 10954
* 475 0
= 10956 2699
imp 10957 92
all 10958
imp 10959 92
imp 10906 471
imp 7669 10961
imp 10913 471
imp 7671 10963
all 10964
spec 2039 130 2813
spec 10965 0 10966
spec 10962 761 10967
mp 2568 10968 2813
= 0 475
refl 346
law 10971
subst 10970 346 8 2813 10972
mp 10876 2813 2813
intro 10974
intro 10975
mp 10879 2813 10976
intro 10977
dne 10978
subst 10767 8 346 10973 10979
mp 10960 10969 10980
mp 10922 10955 10981
= 10956 3496
imp 10983 92
all 10984
imp 10985 92
spec 10962 504 10967
mp 2568 10987 2813
mp 10869 2813 2813
intro 10989
intro 10990
mp 10872 10885 10991
intro 10992
dne 10993
subst 10863 8 346 10973 10994
mp 10986 10988 10995
mp 2296 10982 10996
mp 1009 10918 10997
subst 10900 346 8 2813 10998
mp 10830 10895 10999
mp 10826 2813 11000
intro 11001
gen 11002
mp 447 10821 11003
intro 11004
dne 11005
mp 10786 2813 11006
intro 11007
gen 11008
mp 10763 10781 11009
intro 11010
dne 11011
mp 2320 2813 11012
intro 11013
= 0 2316
= 2660 1
spec 52 20 2813
subst 11016 1 8 10531 11017
refl 10483
law 11019
subst 11015 10483 1 11018 11020
spec 105 0 2813
subst 471 1 10483 11021 11022
mp 2320 2813 11023
intro 11024
mp 2450 11014 11025
intro 11026
dne 11027
intro 11028
intro 11029
intro 11030
gen 11031
gen 11032
gen 11033
gen 11034
gen 11035
mp 2328 10736 11036
intro 11037
= 28 20
imp 11039 92
all 11040
imp 11041 92
= 131 130
imp 11043 92
all 11044
imp 11045 92
imp 1009 2188
all 11047
imp 11048 92
imp 932 11049
imp 11050 92
imp 11051 92
imp 1126 11052
imp 11053 92
imp 11054 92
all 11055
imp 11056 92
imp 11046 11057
= 28 145
imp 11059 92
all 11060
imp 11061 92
imp 11062 2278
all 11063
spec 2281 8 2813
spec 11064 8 11065
spec 11058 0 11066
spec 110 8 2813
mp 11042 11067 11068
gen 11069
gen 11070
mp 2284 11038 11071
intro 11072
= 28 264
imp 11074 92
all 11075
imp 11076 92
imp 11077 2278
all 11078
all 11079
imp 2281 11080
all 11081
= 28 1
imp 11083 92
all 11084
imp 11085 92
imp 11086 2278
all 11087
all 11088
ind 2281
imp 1053 2178
all 11091
imp 11092 92
imp 95 11093
imp 11094 92
imp 11095 92
imp 932 11096
imp 11097 92
spec 2276 0 2813
= 73 20
imp 11100 92
all 11101
imp 11102 92
imp 1053 1053
imp 932 11104
all 11105
imp 11106 92
imp 11103 11107
imp 11108 92
imp 11109 92
imp 471 11110
imp 11111 92
spec 435 8 2813
mp 11086 11113 2813
subst 364 8 1 11114 3621
spec 2186 0 2813
subst 11112 1 8 11115 11116
mp 11098 11099 11117
intro 11118
intro 11119
gen 11120
gen 11121
mp 11089 11090 11122
imp 301 389
= 347 20
imp 11125 92
all 11126
imp 11127 92
imp 11128 92
imp 286 11129
imp 11130 92
imp 307 11131
imp 11132 92
imp 11124 11133
imp 11134 92
imp 11135 92
all 11136
spec 385 0 2813
spec 384 8 11138
imp 2269 92
all 11140
imp 11141 92
imp 2236 92
all 11143
= 28 504
imp 11145 92
all 11146
imp 11147 92
imp 11148 2278
= 28 761
imp 11150 92
all 11151
imp 11152 92
imp 11153 2278
all 11154
spec 11155 0 2813
spec 11149 20 11156
= 10 502
imp 11158 92
all 11159
imp 11160 92
spec 250 0 2813
spec 249 130 11162
= 131 502
imp 11164 92
all 11165
imp 11166 92
imp 1234 204
imp 2249 11168
= 525 20
imp 11170 92
all 11171
imp 11172 92
imp 126 7292
imp 11173 11174
all 11175
spec 143 211 2813
spec 11176 20 11177
spec 11169 264 11178
mp 11132 2813 2813
intro 11180
intro 11181
mp 11134 2813 11182
intro 11183
dne 11184
= 1 20
imp 11186 92
= 5 130
imp 11188 92
all 11189
imp 11190 92
spec 5528 20 5529
spec 115 20 2813
mp 11191 11192 11193
subst 209 1 20 2813 5538
mp 301 2813 11195
intro 11196
mp 11187 11194 11197
mp 307 11185 11198
mp 286 2813 2813
intro 11200
intro 11201
mp 11130 11199 11202
intro 11203
dne 11204
mp 286 11179 11205
mp 11167 11206 2813
mp 11161 11163 11207
mp 1005 11157 11208
imp 2296 2220
all 11210
imp 11211 92
imp 1126 11212
imp 11213 92
imp 11214 92
imp 1009 11215
imp 11216 92
imp 11217 92
all 11218
imp 11219 92
spec 11218 0 2813
= 20 130
imp 725 11222
+ 598 130
= 11224 145
imp 11225 92
all 11226
imp 11227 92
imp 11228 92
imp 529 11229
imp 11230 92
imp 731 11231
imp 11232 92
imp 11223 11233
imp 11234 92
imp 2296 932
imp 1126 11236
all 11237
imp 11238 92
imp 1009 11239
imp 11240 92
imp 11241 92
imp 1053 11242
imp 11243 92
imp 11244 11217
imp 11235 11245
= 8 145
imp 7670 11247
= 252 761
imp 11249 92
all 11250
imp 11251 92
+ 764 20
= 11253 504
imp 11254 92
all 11255
imp 11256 92
imp 11257 92
imp 1281 11258
imp 11259 92
imp 11252 11260
imp 11261 92
imp 11248 11262
imp 11263 92
imp 10922 932
imp 1053 11265
all 11266
imp 11267 92
imp 2296 11268
imp 11269 92
imp 11270 92
imp 932 11271
imp 11272 92
imp 10922 11236
all 11274
imp 11275 92
imp 1009 11276
imp 11277 92
imp 11278 92
imp 2296 11279
imp 11280 92
imp 11273 11281
imp 11264 11282
all 11283
imp 5533 2244
* 1143 0
+ 11286 20
= 11287 130
imp 11288 92
all 11289
imp 11290 92
imp 11291 92
imp 1485 11292
imp 11293 92
imp 5502 11294
imp 11295 92
imp 11285 11296
imp 11297 92
imp 10926 932
imp 1053 11299
all 11300
imp 11301 92
imp 10922 11302
imp 11303 92
imp 11304 92
imp 932 11305
imp 11306 92
imp 10926 2197
all 11308
imp 11309 92
imp 1053 11310
imp 11311 92
imp 11312 92
imp 10922 11313
imp 11314 92
imp 11307 11315
imp 11298 11316
all 11317
all 11318
spec 2274 130 2813
spec 11319 20 11320
spec 11284 8 11321
spec 11246 0 11322
mp 2261 11323 2813
mp 2236 11324 2813
mp 2269 11221 11325
intro 11326
mp 11220 2813 11327
intro 11328
gen 11329
mp 11144 11209 11330
intro 11331
dne 11332
mp 11142 2813 11333
intro 11334
gen 11335
mp 11137 11139 11336
intro 11337
dne 11338
mp 2278 2813 11339
intro 11340
subst 11112 1 8 10531 11116
mp 11098 11099 11342
intro 11343
mp 2278 2813 11344
intro 11345
mp 2450 11341 11346
intro 11347
dne 11348
intro 11349
gen 11350
gen 11351
intro 11352
gen 11353
mp 11082 11123 11354
mp 2282 11073 11355
intro 11356
imp 1009 11236
all 11358
imp 11359 92
imp 1009 11360
imp 11361 92
imp 11362 92
imp 1126 11363
imp 11364 92
imp 11365 11217
imp 2296 2188
all 11367
imp 11368 92
imp 932 11369
imp 11370 92
imp 11371 92
imp 1009 11372
imp 11373 92
imp 1053 11236
all 11375
imp 11376 92
imp 1009 11377
imp 11378 92
imp 11379 92
imp 932 11380
imp 11381 92
imp 11374 11382
all 11383
spec 2208 20 2813
spec 11384 130 11385
spec 11366 0 11386
+ 145 598
= 676 11388
imp 11389 92
all 11390
imp 11391 92
imp 11392 92
all 11393
imp 11394 92
+ 145 762
+ 504 764
= 11396 11397
imp 11398 92
all 11399
imp 11400 92
imp 11401 92
all 11402
imp 11403 92
imp 11244 11365
imp 11404 11405
* 1143 8
+ 504 11407
+ 130 11286
= 11408 11409
imp 11410 92
all 11411
imp 11412 92
imp 11413 92
all 11414
imp 11415 92
imp 1009 11265
all 11417
imp 11418 92
imp 2296 11419
imp 11420 92
imp 11421 92
imp 1126 11422
imp 11423 92
imp 11424 11273
imp 11416 11425
all 11426
* 1288 8
+ 145 11428
* 1288 0
+ 130 11430
= 11429 11431
imp 11432 92
all 11433
imp 11434 92
imp 11435 92
all 11436
imp 11437 92
imp 1126 11299
all 11439
imp 11440 92
imp 10922 11441
imp 11442 92
imp 11443 92
imp 1053 11444
imp 11445 92
imp 11446 11307
imp 11438 11447
all 11448
all 11449
spec 2241 130 2813
spec 11450 8 11451
spec 11427 20 11452
spec 11406 0 11453
imp 725 344
= 749 145
imp 11456 92
all 11457
imp 11458 92
imp 11459 92
imp 539 11460
imp 11461 92
imp 731 11462
imp 11463 92
imp 11455 11464
imp 11465 92
+ 20 762
= 11467 11397
imp 11468 92
all 11469
imp 11470 92
imp 11471 92
all 11472
imp 11473 92
imp 11466 11474
imp 302 4298
= 370 504
imp 11477 92
all 11478
imp 11479 92
imp 11480 92
imp 369 11481
imp 11482 92
imp 334 11483
imp 11484 92
imp 11476 11485
imp 11486 92
+ 761 346
= 459 11488
imp 11489 92
all 11490
imp 11491 92
imp 11492 92
all 11493
imp 11494 92
imp 11487 11495
all 11496
spec 581 20 2813
spec 11497 130 11498
spec 11475 8 11499
mp 2261 11500 2813
mp 11395 11454 11501
mp 2236 11502 2813
mp 2228 11387 11503
intro 11504
intro 11505
gen 11506
gen 11507
gen 11508
gen 11509
mp 2275 11357 11510
intro 11511
+ 130 72
+ 1 73
= 11513 11514
imp 11515 92
all 11516
imp 11517 92
imp 11518 92
all 11519
imp 11520 92
spec 473 0 2813
spec 472 8 11522
= 831 11514
imp 11524 92
all 11525
imp 11526 92
imp 11527 92
all 11528
imp 11529 92
+ 145 73
= 11513 11531
imp 11532 92
all 11533
imp 11534 92
imp 11535 92
all 11536
imp 11537 92
+ 145 166
+ 504 346
= 11539 11540
imp 11541 92
all 11542
imp 11543 92
imp 11544 92
all 11545
imp 11546 92
+ 504 166
= 11548 698
imp 11549 92
all 11550
imp 11551 92
imp 11552 92
all 11553
imp 11554 92
= 11539 698
imp 11556 92
all 11557
imp 11558 92
imp 11559 92
all 11560
imp 11561 92
imp 11555 11562
imp 11547 11563
+ 504 475
= 11565 487
imp 11566 92
all 11567
imp 11568 92
imp 11569 92
all 11570
imp 11571 92
= 11565 478
imp 11573 92
all 11574
imp 11575 92
imp 11576 92
all 11577
imp 11578 92
imp 485 11579
imp 11572 11580
all 11581
spec 696 0 2813
spec 695 8 11583
spec 11582 20 11584
spec 11564 1 11585
= 459 11540
imp 11587 92
all 11588
imp 11589 92
imp 11590 92
all 11591
imp 11592 92
imp 11555 11593
spec 497 0 2813
spec 496 20 11595
spec 11594 8 11596
= 73 504
imp 11598 92
all 11599
imp 11600 92
+ 20 764
= 763 11602
imp 11603 92
all 11604
imp 11605 92
imp 11606 92
all 11607
imp 11608 92
imp 11609 11555
imp 11601 11610
= 346 761
imp 11612 92
all 11613
imp 11614 92
+ 130 11407
+ 20 11286
= 11616 11617
imp 11618 92
all 11619
imp 11620 92
imp 11621 92
all 11622
imp 11623 92
imp 11624 485
imp 11615 11625
all 11626
spec 2218 0 2813
spec 2217 130 11628
spec 11627 20 11629
spec 11611 8 11630
mp 2225 2813 2813
intro 11632
intro 11633
mp 2227 2813 11634
intro 11635
dne 11636
mp 1126 2813 2813
intro 11638
intro 11639
mp 2224 11637 11640
intro 11641
dne 11642
mp 1126 11631 11643
mp 615 11644 2813
mp 839 11597 11645
mp 11538 11586 11646
spec 627 0 2813
spec 626 20 11648
mp 1053 2813 2813
intro 11650
intro 11651
mp 2227 2813 11652
intro 11653
dne 11654
mp 1053 11649 11655
mp 11530 11647 11656
mp 11521 11523 11657
mp 932 2813 11658
mp 1126 2813 11643
imp 2296 1053
imp 1009 11661
all 11662
imp 11663 92
imp 11601 11664
imp 11665 92
imp 11666 92
imp 10694 11667
mp 11666 2813 2813
intro 11669
intro 11670
mp 11668 2813 11671
intro 11672
dne 11673
mp 11663 2813 2813
intro 11675
intro 11676
mp 11665 11674 11677
intro 11678
dne 11679
spec 11662 0 11680
+ 504 72
= 11682 11514
imp 11683 92
all 11684
imp 11685 92
imp 11686 92
all 11687
imp 11688 92
spec 472 130 11522
= 11682 11531
imp 11691 92
all 11692
imp 11693 92
imp 11694 92
all 11695
imp 11696 92
+ 761 166
= 11698 11540
imp 11699 92
all 11700
imp 11701 92
imp 11702 92
all 11703
imp 11704 92
= 11698 698
imp 11706 92
all 11707
imp 11708 92
imp 11709 92
all 11710
imp 11711 92
imp 11555 11712
imp 11705 11713
+ 1143 475
= 11715 487
imp 11716 92
all 11717
imp 11718 92
imp 11719 92
all 11720
imp 11721 92
= 11715 478
imp 11723 92
all 11724
imp 11725 92
imp 11726 92
all 11727
imp 11728 92
imp 485 11729
imp 11722 11730
all 11731
spec 695 130 11583
spec 11732 20 11733
spec 11714 1 11734
+ 504 73
= 831 11736
imp 11737 92
all 11738
imp 11739 92
imp 11740 92
all 11741
imp 11742 92
spec 11594 130 11596
= 73 761
imp 11745 92
all 11746
imp 11747 92
= 11408 11617
imp 11749 92
all 11750
imp 11751 92
imp 11752 92
all 11753
imp 11754 92
imp 11755 11555
imp 11748 11756
= 346 1143
imp 11758 92
all 11759
imp 11760 92
+ 130 11428
+ 20 11430
= 11762 11763
imp 11764 92
all 11765
imp 11766 92
imp 11767 92
all 11768
imp 11769 92
imp 11770 485
imp 11761 11771
all 11772
spec 2217 145 11628
spec 11773 20 11774
spec 11757 130 11775
mp 1009 11776 2813
+ 761 11407
= 11778 11617
imp 11779 92
all 11780
imp 11781 92
imp 11782 92
all 11783
imp 11784 92
+ 20 11407
+ 761 11286
= 11786 11787
imp 11788 92
all 11789
imp 11790 92
imp 11791 92
all 11792
imp 11793 92
imp 11785 11794
+ 20 11428
= 11796 11431
imp 11797 92
all 11798
imp 11799 92
imp 11800 92
all 11801
imp 11802 92
imp 11770 11803
all 11804
spec 497 145 2813
spec 11805 130 11806
spec 11795 20 11807
mp 772 11808 2813
mp 11404 11777 11809
mp 11743 11744 11810
mp 11697 11735 11811
mp 1053 11649 2813
mp 11530 11812 11813
mp 11689 11690 11814
mp 1126 11681 11815
mp 1009 11816 2813
intro 11817
intro 11818
gen 11819
mp 2230 11660 11820
intro 11821
mp 2233 11659 11822
intro 11823
intro 11824
intro 11825
gen 11826
gen 11827
gen 11828
gen 11829
mp 2242 11512 11830
intro 11831
+ 130 764
= 11396 11833
imp 11834 92
all 11835
imp 11836 92
imp 11837 92
all 11838
imp 11839 92
+ 145 11286
= 11408 11841
imp 11842 92
all 11843
imp 11844 92
imp 11845 92
all 11846
imp 11847 92
+ 761 11428
+ 504 11430
= 11849 11850
imp 11851 92
all 11852
imp 11853 92
imp 11854 92
all 11855
imp 11856 92
* 1143 312
+ 504 11858
= 11859 11841
imp 11860 92
all 11861
imp 11862 92
spec 11855 72 2813
* 761 72
+ 145 11865
* 761 73
+ 130 11867
= 11866 11868
spec 11861 73 2813
= 11859 0
* 10908 8
+ 145 11872
* 1143 130
* 11874 20
+ 504 11875
= 11876 0
+ 504 10908
= 11878 0
= 11396 0
+ 130 10909
* 11874 8
+ 145 11882
= 11883 0
* 0 4610
+ 11885 130
* 1143 166
+ 145 11887
= 0 11888
= 11888 0
+ 130 11885
+ 0 145
= 146 11892
spec 18 130 2813
spec 11893 11885 11894
= 11888 146
= 11887 0
* 761 4834
* 1143 3902
= 11899 0
* 0 10908
* 8 11874
= 11902 62
= 11286 5606
spec 69 761 2813
spec 11904 20 11905
refl 11901
law 11907
subst 11903 10908 4610 11906 11908
* 4649 20
* 1368 0
* 8 11286
= 11911 11912
spec 89 0 2813
spec 88 761 11914
spec 11913 20 11915
* 764 20
* 11407 130
= 11918 2660
spec 11904 0 11905
refl 11917
law 11921
subst 11919 764 4649 11920 11922
= 0 11918
* 11407 0
* 1143 62
= 11925 11926
* 11428 0
* 1288 62
= 11928 11929
all 11930
spec 89 761 2813
spec 11931 0 11932
spec 11927 20 11933
subst 11924 11917 11898 11934 11922
subst 11900 11917 11910 11923 11935
subst 11900 11910 11901 11916 11936
subst 11900 11901 11885 11909 11937
= 11887 11286
refl 11867
law 11940
subst 11939 73 4834 10680 11941
subst 11897 11898 11885 11938 11942
refl 11868
law 11944
subst 11896 11867 11885 11943 11945
subst 11890 11891 11886 11895 11946
subst 11889 11868 11886 11947 11945
= 11883 146
= 11882 0
* 4610 0
* 4770 8
= 11952 0
* 20 4649
* 130 1368
= 11955 0
* 4834 761
* 3902 0
* 8 346
= 11958 11959
spec 88 20 11914
spec 11960 761 11961
* 73 761
* 166 1143
= 11964 5606
refl 11963
law 11966
subst 11965 73 4834 10680 11967
= 0 11964
* 166 0
* 130 62
= 11970 11971
* 145 62
= 10956 11973
all 11974
spec 89 20 2813
spec 11975 0 11976
spec 11972 761 11977
subst 11969 11963 11954 11978 11967
subst 11956 11963 11957 11968 11979
subst 11956 11957 11885 11962 11980
* 20 764
* 130 11407
= 11983 346
refl 11982
law 11985
subst 11984 764 4649 11920 11986
* 4770 0
* 130 11286
= 11988 11989
spec 11975 761 11976
spec 11990 0 11991
subst 11953 11982 11954 11987 11992
subst 11953 11954 11885 11981 11993
= 11882 67
refl 10909
law 11996
subst 11995 10908 4610 11906 11997
subst 11950 11951 11885 11994 11998
refl 11881
law 12000
subst 11949 10909 11885 11999 12001
subst 11884 11891 11886 11895 12002
subst 11884 11886 11868 11948 12003
+ 145 67
= 11396 12005
= 0 11874
refl 10908
law 12008
subst 12007 10908 504 2813 12009
refl 608
law 12011
subst 12006 504 10908 12010 12012
subst 11880 11881 11868 12004 12013
subst 11879 608 11868 12014 2813
+ 504 4834
= 11876 12016
refl 11873
law 12018
subst 12017 10908 504 2813 12019
subst 11877 607 11868 12015 12020
* 8 4610
+ 12022 145
= 0 11876
+ 145 12022
= 9762 4232
spec 18 145 2813
spec 12026 12022 12027
= 11876 9762
= 11875 0
* 4610 8
* 4770 20
= 12032 0
* 20 1641
* 130 5059
= 12035 0
* 10483 761
* 2316 0
* 20 346
= 12038 12039
all 11972
spec 89 8 2813
spec 12041 20 12042
spec 12040 761 12043
* 72 761
* 312 1143
= 12046 5606
refl 12045
law 12048
subst 12047 72 10483 10487 12049
= 0 12046
* 130 73
= 2031 12052
spec 11975 8 11976
spec 12053 761 12054
subst 12051 12045 12034 12055 12049
subst 12036 12045 12037 12050 12056
subst 12036 12037 12022 12044 12057
* 20 762
* 1143 20
* 130 12060
= 12061 346
spec 11904 8 11905
refl 12059
law 12064
subst 12062 762 1641 12063 12065
spec 11990 8 11991
subst 12033 12059 12034 12066 12067
subst 12033 12034 12022 12058 12068
= 11875 4834
refl 11872
law 12071
subst 12070 10908 4610 11906 12072
subst 12030 12031 12022 12069 12073
subst 12029 11872 12022 12074 12019
subst 11877 12025 12023 12028 12075
subst 12024 11873 12023 12076 12019
= 11859 9762
= 11858 0
* 761 10483
* 1143 2316
= 12081 0
* 8 10908
* 20 11874
= 12084 73
refl 12083
law 12086
subst 12085 10908 4610 11906 12087
* 1641 20
* 5059 0
* 20 11286
= 12090 12091
spec 12041 761 12042
spec 12092 20 12093
* 762 20
* 12060 130
= 12096 2660
refl 12095
law 12098
subst 12097 762 1641 12063 12099
= 0 12096
* 12060 0
* 1143 73
= 12102 12103
spec 11931 8 11932
spec 12104 20 12105
subst 12101 12095 12080 12106 12099
subst 12082 12095 12089 12100 12107
subst 12082 12089 12083 12094 12108
subst 12082 12083 12022 12088 12109
= 11858 11286
refl 11865
law 12112
subst 12111 72 10483 10487 12113
subst 12079 12080 12022 12110 12114
refl 11866
law 12116
subst 12078 11865 12022 12115 12117
subst 11871 12025 12023 12028 12118
subst 11871 12023 11873 12077 12119
subst 11871 11873 11868 12021 12120
mp 11869 11870 12121
intro 12122
mp 11863 11864 12123
intro 12124
mp 11857 2813 12125
intro 12126
gen 12127
mp 611 2813 12128
intro 12129
dne 12130
mp 11848 2813 12131
intro 12132
gen 12133
mp 614 2813 12134
intro 12135
dne 12136
mp 11840 2813 12137
intro 12138
gen 12139
mp 2212 2813 12140
intro 12141
dne 12142
intro 12143
intro 12144
gen 12145
gen 12146
gen 12147
gen 12148
mp 2219 11832 12149
intro 12150
mp 2193 2813 2813
intro 12152
intro 12153
mp 2195 2813 12154
intro 12155
dne 12156
mp 932 2813 2813
intro 12158
intro 12159
mp 2192 12157 12160
intro 12161
dne 12162
mp 932 2813 12163
mp 2195 2813 11652
intro 12165
dne 12166
mp 1053 2813 12167
imp 1126 1053
imp 1009 12169
all 12170
imp 12171 92
imp 821 12172
imp 12173 92
imp 12174 92
imp 10694 12175
mp 12174 2813 2813
intro 12177
intro 12178
mp 12176 2813 12179
intro 12180
dne 12181
mp 12171 2813 2813
intro 12183
intro 12184
mp 12173 12182 12185
intro 12186
dne 12187
spec 12170 0 12188
mp 1126 12189 2813
mp 1053 12190 2813
intro 12191
intro 12192
gen 12193
mp 2199 12168 12194
intro 12195
mp 2202 12164 12196
intro 12197
intro 12198
gen 12199
gen 12200
gen 12201
mp 2209 12151 12202
intro 12203
mp 105 2813 11022
spec 95 0 2813
mp 95 2813 12206
intro 2813
intro 12208
gen 12209
mp 2180 12207 12210
intro 12211
mp 2183 12205 12212
intro 12213
gen 12214
mp 2187 12204 12215
intro 12216
+ 3598 20
= 145 12218
* 387 145
+ 12220 130
= 504 12221
+ 2510 145
= 761 12223
= 4029 8013
imp 12225 92
all 12226
imp 12227 92
+ 8018 1143
= 20 12229
imp 12230 92
all 12231
imp 12232 92
imp 12233 92
imp 12228 12234
imp 12235 92
imp 12236 8133
imp 12237 92
imp 12238 92
imp 1561 12239
imp 12240 92
imp 12241 92
all 12242
imp 12243 92
imp 12244 92
all 12245
+ 2046 504
= 1143 12247
+ 7562 761
= 1288 12249
* 4362 130
s 12251
= 4176 12252
imp 12253 92
all 12254
imp 12255 92
* 0 12252
+ 12257 1288
= 145 12258
imp 12259 92
all 12260
imp 12261 92
imp 12262 92
imp 12256 12263
imp 12264 92
* 8011 504
s 12266
= 5698 12267
imp 12268 92
all 12269
imp 12270 92
* 0 12267
+ 12272 1321
= 761 12273
imp 12274 92
all 12275
imp 12276 92
imp 12277 92
imp 12271 12278
imp 12279 92
+ 2716 0
= 12281 2716
imp 12282 92
all 12283
imp 12284 92
+ 3795 0
= 12286 3795
imp 12287 92
all 12288
imp 12289 92
s 7616
* 12291 761
s 12292
= 5750 12293
imp 12294 92
all 12295
imp 12296 92
* 0 12293
+ 12298 2716
= 1143 12299
imp 12300 92
all 12301
imp 12302 92
imp 12303 92
imp 12297 12304
imp 12305 92
* 4425 145
s 12307
= 5698 12308
imp 12309 92
all 12310
imp 12311 92
* 0 12308
+ 12313 1321
= 504 12314
imp 12315 92
all 12316
imp 12317 92
imp 12318 92
imp 12312 12319
imp 12320 92
* 12291 20
s 12322
= 10 12323
imp 12324 92
all 12325
imp 12326 92
* 0 12323
+ 12328 8
= 130 12329
imp 12330 92
all 12331
imp 12332 92
imp 12333 92
imp 12327 12334
imp 12335 92
+ 2527 0
= 1321 12337
imp 12336 12338
imp 12321 12339
imp 12306 12340
imp 12290 12341
+ 3854 0
= 12343 3854
imp 12344 92
all 12345
imp 12346 92
+ 4425 0
s 7784
* 12349 1143
s 12350
= 12348 12351
imp 12352 92
all 12353
imp 12354 92
* 0 12351
+ 12356 3795
= 1288 12357
imp 12358 92
all 12359
imp 12360 92
imp 12361 92
imp 12355 12362
imp 12363 92
* 5917 504
s 12365
= 187 12366
imp 12367 92
all 12368
imp 12369 92
* 0 12366
+ 12371 20
= 761 12372
imp 12373 92
all 12374
imp 12375 92
imp 12376 92
imp 12370 12377
imp 12378 92
* 12349 130
s 12380
= 10 12381
imp 12382 92
all 12383
imp 12384 92
* 0 12381
+ 12386 8
= 145 12387
imp 12388 92
all 12389
imp 12390 92
imp 12391 92
imp 12385 12392
imp 12393 92
= 2716 2169
imp 12394 12395
imp 12379 12396
imp 12364 12397
imp 12347 12398
all 12399
+ 4137 0
= 12401 4137
imp 12402 92
all 12403
imp 12404 92
s 8027
* 12406 1288
s 12407
= 525 12408
imp 12409 92
all 12410
imp 12411 92
* 0 12408
+ 12413 130
= 1321 12414
imp 12415 92
all 12416
imp 12417 92
imp 12418 92
imp 12412 12419
imp 12420 92
s 4137
* 12422 761
s 12423
= 187 12424
imp 12425 92
all 12426
imp 12427 92
* 0 12424
+ 12429 20
= 1143 12430
imp 12431 92
all 12432
imp 12433 92
imp 12434 92
imp 12428 12435
imp 12436 92
* 12406 145
s 12438
= 10 12439
imp 12440 92
all 12441
imp 12442 92
* 0 12439
+ 12444 8
= 504 12445
imp 12446 92
all 12447
imp 12448 92
imp 12449 92
imp 12443 12450
imp 12451 92
imp 12452 2170
imp 12437 12453
imp 12421 12454
imp 12405 12455
all 12456
all 12457
= 146 5213
imp 12459 92
all 12460
imp 12461 92
s 12220
* 12463 1321
s 12464
= 525 12465
imp 12466 92
all 12467
imp 12468 92
* 0 12465
+ 12470 130
= 2716 12471
imp 12472 92
all 12473
imp 12474 92
imp 12475 92
imp 12469 12476
imp 12477 92
= 187 9408
imp 12479 92
all 12480
imp 12481 92
+ 9413 20
= 1288 12483
imp 12484 92
all 12485
imp 12486 92
imp 12487 92
imp 12482 12488
imp 12489 92
* 12463 504
s 12491
= 10 12492
imp 12493 92
all 12494
imp 12495 92
* 0 12492
+ 12497 8
= 761 12498
imp 12499 92
all 12500
imp 12501 92
imp 12502 92
imp 12496 12503
imp 12504 92
imp 12505 2170
imp 12490 12506
imp 12478 12507
imp 12462 12508
all 12509
all 12510
all 12511
= 503 5213
imp 12513 92
all 12514
imp 12515 92
* 387 502
s 12517
* 12518 1321
s 12519
= 525 12520
imp 12521 92
all 12522
imp 12523 92
* 0 12520
+ 12525 130
= 2716 12526
imp 12527 92
all 12528
imp 12529 92
imp 12530 92
imp 12524 12531
imp 12532 92
* 1414 1143
s 12534
= 187 12535
imp 12536 92
all 12537
imp 12538 92
* 0 12535
+ 12540 20
= 1288 12541
imp 12542 92
all 12543
imp 12544 92
imp 12545 92
imp 12539 12546
imp 12547 92
* 12518 504
s 12549
= 10 12550
imp 12551 92
all 12552
imp 12553 92
* 0 12550
+ 12555 8
= 761 12556
imp 12557 92
all 12558
imp 12559 92
imp 12560 92
imp 12554 12561
imp 12562 92
imp 12563 2170
imp 12548 12564
imp 12533 12565
imp 12516 12566
all 12567
all 12568
all 12569
imp 12512 12570
all 12571
= 5 4137
imp 12573 92
all 12574
imp 12575 92
s 3194
* 12577 1288
s 12578
= 525 12579
imp 12580 92
all 12581
imp 12582 92
* 0 12579
+ 12584 130
= 1321 12585
imp 12586 92
all 12587
imp 12588 92
imp 12589 92
imp 12583 12590
imp 12591 92
= 187 9285
imp 12593 92
all 12594
imp 12595 92
+ 9290 20
= 1143 12597
imp 12598 92
all 12599
imp 12600 92
imp 12601 92
imp 12596 12602
imp 12603 92
* 12577 145
s 12605
= 10 12606
imp 12607 92
all 12608
imp 12609 92
* 0 12606
+ 12611 8
= 504 12612
imp 12613 92
all 12614
imp 12615 92
imp 12616 92
imp 12610 12617
imp 12618 92
imp 12619 2170
imp 12604 12620
imp 12592 12621
imp 12576 12622
all 12623
all 12624
all 12625
ind 12512
= 130 0
+ 3194 1
= 12629 0
+ 876 1
+ 2416 1
= 12632 7654
= 252 9187
imp 12634 92
all 12635
imp 12636 92
+ 9192 1
= 504 12638
imp 12639 92
all 12640
imp 12641 92
imp 12642 92
imp 12637 12643
imp 12644 92
imp 9310 122
imp 12604 12646
all 12647
* 264 1143
s 12649
= 187 12650
imp 12651 92
all 12652
imp 12653 92
* 0 12650
+ 12655 20
= 1288 12656
imp 12657 92
all 12658
imp 12659 92
imp 12660 92
imp 12654 12661
imp 12662 92
= 10 12650
imp 12664 92
all 12665
imp 12666 92
+ 12655 8
= 1288 12668
imp 12669 92
all 12670
imp 12671 92
imp 12672 92
imp 12667 12673
imp 12674 92
imp 12675 122
imp 12663 12676
all 12677
all 12678
= 1321 1095
imp 12680 92
all 12681
imp 12682 92
imp 12683 92
imp 1093 12684
imp 12685 92
= 1321 1216
imp 12687 92
all 12688
imp 12689 92
imp 12690 92
imp 1215 12691
imp 12692 92
imp 12693 122
imp 12686 12694
all 12695
all 12696
all 12697
spec 1229 145 2813
spec 12698 130 12699
spec 12679 1 12700
spec 12648 0 12701
spec 9228 1 12702
* 9 504
s 12704
= 187 12705
imp 12706 92
all 12707
imp 12708 92
* 0 12705
+ 12710 20
= 761 12711
imp 12712 92
all 12713
imp 12714 92
imp 12715 92
imp 12709 12716
imp 12717 92
subst 12718 3194 1 3229 2813
mp 9212 12703 12719
mp 12645 12720 2813
subst 389 0 1 12721 6537
refl 12631
law 12723
subst 12633 1 0 12722 12724
+ 399 1
= 12629 12726
= 252 9285
imp 12728 92
all 12729
imp 12730 92
+ 9290 1
= 1143 12732
imp 12733 92
all 12734
imp 12735 92
imp 12736 92
imp 12731 12737
imp 12738 92
= 525 9314
imp 12740 92
all 12741
imp 12742 92
+ 9319 130
= 1288 12744
imp 12745 92
all 12746
imp 12747 92
imp 12748 92
imp 12743 12749
imp 12750 92
imp 9339 546
imp 12751 12752
* 54 1288
s 12754
= 187 12755
imp 12756 92
all 12757
imp 12758 92
* 0 12755
+ 12760 20
= 1321 12761
imp 12762 92
all 12763
imp 12764 92
imp 12765 92
imp 12759 12766
imp 12767 92
= 10 12755
imp 12769 92
all 12770
imp 12771 92
+ 12760 8
= 1321 12773
imp 12774 92
all 12775
imp 12776 92
imp 12777 92
imp 12772 12778
imp 12779 92
imp 12780 122
imp 12768 12781
all 12782
= 10 9640
imp 12784 92
all 12785
imp 12786 92
+ 9645 8
= 2716 12788
imp 12789 92
all 12790
imp 12791 92
imp 12792 92
imp 12787 12793
imp 12794 92
imp 12795 122
imp 9653 12796
all 12797
all 12798
= 3795 1095
imp 12800 92
all 12801
imp 12802 92
imp 12803 92
imp 1093 12804
imp 12805 92
= 3795 1216
imp 12807 92
all 12808
imp 12809 92
imp 12810 92
imp 1215 12811
imp 12812 92
imp 12813 122
imp 12806 12814
all 12815
all 12816
all 12817
spec 1229 761 2813
spec 12818 504 12819
spec 12799 1 12820
spec 12783 8 12821
spec 12753 1 12822
mp 12604 12823 2813
mp 12739 12824 2813
subst 364 8 1 12825 3621
refl 12629
law 12827
subst 12727 1 8 12826 12828
subst 12630 12631 2169 12725 12829
= 0 12629
= 12629 2
subst 12832 3194 1 3229 12828
subst 12630 6981 1 6986 12833
subst 12831 12629 1 12834 12828
subst 5494 12629 2169 12830 12835
= 252 12755
imp 12837 92
all 12838
imp 12839 92
+ 12760 1
= 1321 12841
imp 12842 92
all 12843
imp 12844 92
imp 12845 92
imp 12840 12846
imp 12847 92
= 525 12755
imp 12849 92
all 12850
imp 12851 92
+ 12760 130
= 1321 12853
imp 12854 92
all 12855
imp 12856 92
imp 12857 92
imp 12852 12858
imp 12859 92
* 54 1321
s 12861
= 503 12862
imp 12863 92
all 12864
imp 12865 92
* 0 12862
+ 12867 145
= 2716 12868
imp 12869 92
all 12870
imp 12871 92
imp 12872 92
imp 12866 12873
imp 12874 92
= 10 12862
imp 12876 92
all 12877
imp 12878 92
+ 12867 8
= 2716 12880
imp 12881 92
all 12882
imp 12883 92
imp 12884 92
imp 12879 12885
imp 12886 92
imp 12887 12628
imp 12875 12888
* 54 2716
s 12890
= 187 12891
imp 12892 92
all 12893
imp 12894 92
* 0 12891
+ 12896 20
= 3795 12897
imp 12898 92
all 12899
imp 12900 92
imp 12901 92
imp 12895 12902
imp 12903 92
= 10 12891
imp 12905 92
all 12906
imp 12907 92
+ 12896 8
= 3795 12909
imp 12910 92
all 12911
imp 12912 92
imp 12913 92
imp 12908 12914
imp 12915 92
imp 12916 122
imp 12904 12917
all 12918
= 10 9963
imp 12920 92
all 12921
imp 12922 92
+ 9968 8
= 3854 12924
imp 12925 92
all 12926
imp 12927 92
imp 12928 92
imp 12923 12929
imp 12930 92
imp 12931 122
imp 9976 12932
all 12933
all 12934
= 4137 1095
imp 12936 92
all 12937
imp 12938 92
imp 12939 92
imp 1093 12940
imp 12941 92
= 4137 1216
imp 12943 92
all 12944
imp 12945 92
imp 12946 92
imp 1215 12947
imp 12948 92
imp 12949 122
imp 12942 12950
all 12951
all 12952
all 12953
spec 1229 1288 2813
spec 12954 1143 12955
spec 12935 1 12956
spec 12919 20 12957
spec 12889 1 12958
* 9 1321
s 12960
= 503 12961
imp 12962 92
all 12963
imp 12964 92
* 0 12961
+ 12966 145
= 2716 12967
imp 12968 92
all 12969
imp 12970 92
imp 12971 92
imp 12965 12972
imp 12973 92
subst 12974 3194 1 3229 2813
mp 12860 12959 12975
mp 12848 12976 2813
subst 12628 1 2169 12836 12977
intro 12978
intro 12979
intro 12980
intro 12981
gen 12982
gen 12983
gen 12984
mp 12626 12627 12985
s 12463
s 12987
* 12988 1321
s 12989
= 525 12990
imp 12991 92
all 12992
imp 12993 92
* 0 12990
+ 12995 130
= 2716 12996
imp 12997 92
all 12998
imp 12999 92
imp 13000 92
imp 12994 13001
imp 13002 92
* 12988 504
s 13004
= 10 13005
imp 13006 92
all 13007
imp 13008 92
* 0 13005
+ 13010 8
= 761 13011
imp 13012 92
all 13013
imp 13014 92
imp 13015 92
imp 13009 13016
imp 13017 92
* 2511 2716
s 13019
= 10 13020
imp 13021 92
all 13022
imp 13023 92
* 0 13020
+ 13025 8
= 3795 13026
imp 13027 92
all 13028
imp 13029 92
imp 13030 92
imp 13024 13031
imp 13032 92
imp 13033 92
all 13034
* 186 3795
s 13036
= 10 13037
imp 13038 92
all 13039
imp 13040 92
* 0 13037
+ 13042 8
= 3854 13043
imp 13044 92
all 13045
imp 13046 92
imp 13047 92
imp 13041 13048
imp 13049 92
imp 13050 92
all 13051
imp 13052 92
= 4137 963
imp 13054 92
all 13055
imp 13056 92
imp 13057 92
imp 952 13058
imp 13059 92
imp 13060 92
all 13061
imp 13062 92
all 13063
spec 980 1321 2813
spec 13064 1288 13065
spec 13053 3598 13066
= 10 9772
imp 13068 92
all 13069
imp 13070 92
+ 9777 8
= 2716 13072
imp 13073 92
all 13074
imp 13075 92
imp 13076 92
imp 13071 13077
imp 13078 92
imp 13079 92
all 13080
* 186 2716
s 13082
= 10 13083
imp 13084 92
all 13085
imp 13086 92
* 0 13083
+ 13088 8
= 3795 13089
imp 13090 92
all 13091
imp 13092 92
imp 13093 92
imp 13087 13094
imp 13095 92
imp 13096 92
all 13097
imp 13098 92
= 3854 963
imp 13100 92
all 13101
imp 13102 92
imp 13103 92
imp 952 13104
imp 13105 92
imp 13106 92
all 13107
imp 13108 92
all 13109
spec 980 1288 2813
spec 13110 1143 13111
spec 13099 145 13112
* 7563 1288
s 13114
= 10 13115
imp 13116 92
all 13117
imp 13118 92
* 0 13115
+ 13120 8
= 1321 13121
imp 13122 92
all 13123
imp 13124 92
imp 13125 92
imp 13119 13126
imp 13127 92
imp 13128 92
all 13129
* 186 1321
s 13131
= 10 13132
imp 13133 92
all 13134
imp 13135 92
* 0 13132
+ 13137 8
= 2716 13138
imp 13139 92
all 13140
imp 13141 92
imp 13142 92
imp 13136 13143
imp 13144 92
imp 13145 92
all 13146
imp 13147 92
= 3795 963
imp 13149 92
all 13150
imp 13151 92
imp 13152 92
imp 952 13153
imp 13154 92
imp 13155 92
all 13156
imp 13157 92
all 13158
spec 980 1143 2813
spec 13159 761 13160
spec 13148 2510 13161
s 7698
* 13163 4137
s 13164
= 10 13165
imp 13166 92
all 13167
imp 13168 92
* 0 13165
+ 13170 8
= 5213 13171
imp 13172 92
all 13173
imp 13174 92
imp 13175 92
imp 13169 13176
imp 13177 92
imp 13178 92
all 13179
* 186 5213
s 13181
= 10 13182
imp 13183 92
all 13184
imp 13185 92
* 0 13182
+ 13187 8
= 5358 13188
imp 13189 92
all 13190
imp 13191 92
imp 13192 92
imp 13186 13193
imp 13194 92
imp 13195 92
all 13196
imp 13197 92
= 9669 963
imp 13199 92
all 13200
imp 13201 92
imp 13202 92
imp 952 13203
imp 13204 92
imp 13205 92
all 13206
imp 13207 92
all 13208
spec 980 3854 2813
spec 13209 3795 13210
spec 13198 2047 13211
s 7768
* 13213 2716
s 13214
= 10 13215
imp 13216 92
all 13217
imp 13218 92
* 0 13215
+ 13220 8
= 3795 13221
imp 13222 92
all 13223
imp 13224 92
imp 13225 92
imp 13219 13226
imp 13227 92
imp 13228 92
all 13229
spec 13053 7563 13066
= 8 7656
* 4299 0
v n19
= 13233 13234
imp 13235 92
all 13236
imp 13237 92
imp 13238 92
= 1288 0
+ 12220 8
= 13241 0
+ 2046 0
+ 7562 8
+ 7562 0
= 13244 13245
= 0 761
* 13213 0
* 387 13234
= 13248 13249
imp 13250 92
all 13251
imp 13252 92
= 13213 891
imp 13254 92
all 13255
imp 13256 92
imp 13257 92
imp 13253 13258
imp 13259 92
imp 13260 92
+ 0 13163
= 504 13262
imp 13260 13263
imp 13261 5914
imp 13265 92
imp 13264 13266
s 13213
* 13268 2716
s 13269
= 2753 13270
imp 13271 92
all 13272
imp 13273 92
* 0 13270
+ 13275 761
= 3795 13276
imp 13277 92
all 13278
imp 13279 92
imp 13280 92
imp 13274 13281
imp 13282 92
+ 13213 0
= 13284 13249
imp 13285 92
all 13286
imp 13287 92
s 8011
+ 13289 0
v n20
* 387 13291
= 13290 13292
imp 13293 92
all 13294
imp 13295 92
* 13289 3795
s 13297
= 187 13298
imp 13299 92
all 13300
imp 13301 92
* 0 13298
+ 13303 20
= 3854 13304
imp 13305 92
all 13306
imp 13307 92
imp 13308 92
imp 13302 13309
imp 13310 92
s 13289
* 13312 3795
s 13313
= 10 13314
imp 13315 92
all 13316
imp 13317 92
* 0 13314
+ 13319 8
= 3854 13320
imp 13321 92
all 13322
imp 13323 92
imp 13324 92
imp 13318 13325
imp 13326 92
* 13289 0
= 13328 13292
imp 13329 92
all 13330
imp 13331 92
= 13289 891
imp 13333 92
all 13334
imp 13335 92
imp 13336 92
imp 13332 13337
imp 13338 92
+ 8 13213
= 0 13340
imp 13339 13341
imp 13339 92
imp 13343 389
imp 13344 92
imp 13342 13345
imp 13346 92
imp 13327 13347
imp 13311 13348
imp 13296 13349
s 12291
+ 13351 0
v n21
* 387 13353
= 13352 13354
imp 13355 92
all 13356
imp 13357 92
* 13351 3854
s 13359
= 187 13360
imp 13361 92
all 13362
imp 13363 92
* 0 13360
+ 13365 20
= 4137 13366
imp 13367 92
all 13368
imp 13369 92
imp 13370 92
imp 13364 13371
imp 13372 92
s 13351
* 13374 3854
s 13375
= 10 13376
imp 13377 92
all 13378
imp 13379 92
* 0 13376
+ 13381 8
= 4137 13382
imp 13383 92
all 13384
imp 13385 92
imp 13386 92
imp 13380 13387
imp 13388 92
* 13351 0
= 13390 13354
imp 13391 92
all 13392
imp 13393 92
= 13351 891
imp 13395 92
all 13396
imp 13397 92
imp 13398 92
imp 13394 13399
imp 13400 92
+ 8 13289
= 0 13402
imp 13401 13403
imp 13401 92
imp 13405 389
imp 13406 92
imp 13404 13407
imp 13408 92
imp 13389 13409
imp 13373 13410
imp 13358 13411
all 13412
v n22
* 387 13414
= 525 13415
imp 13416 92
all 13417
imp 13418 92
* 264 4137
s 13420
= 187 13421
imp 13422 92
all 13423
imp 13424 92
* 0 13421
+ 13426 20
= 5213 13427
imp 13428 92
all 13429
imp 13430 92
imp 13431 92
imp 13425 13432
imp 13433 92
* 1566 4137
s 13435
= 10 13436
imp 13437 92
all 13438
imp 13439 92
* 0 13436
+ 13441 8
= 5213 13442
imp 13443 92
all 13444
imp 13445 92
imp 13446 92
imp 13440 13447
imp 13448 92
= 269 13415
imp 13450 92
all 13451
imp 13452 92
imp 13453 1699
imp 13454 92
imp 13455 1587
imp 13455 92
imp 13457 389
imp 13458 92
imp 13456 13459
imp 13460 92
imp 13449 13461
imp 13434 13462
imp 13419 13463
all 13464
all 13465
spec 13466 7698 2813
spec 13413 0 13467
spec 13350 504 13468
* 387 4299
+ 13470 0
= 13471 13249
imp 13472 92
all 13473
imp 13474 92
= 13284 13470
imp 13476 92
all 13477
imp 13478 92
* 387 4362
= 13290 13480
imp 13481 92
all 13482
imp 13483 92
+ 13480 0
= 13485 8
imp 13486 92
all 13487
imp 13488 92
= 13290 8
imp 13490 92
all 13491
imp 13492 92
imp 13489 13493
imp 13484 13494
v n18
* 387 13496
= 13352 20
imp 13498 92
all 13499
imp 13500 92
= 13352 8
imp 13502 92
all 13503
imp 13504 92
imp 126 13505
imp 13501 13506
all 13507
* 387 1781
spec 143 13163 2813
spec 13508 13509 13510
spec 13495 13497 13511
= 13163 13509
= 13213 0
imp 13514 13493
spec 128 13163 2813
spec 13515 13509 13516
+ 1288 1288
+ 54 13518
+ 54 13519
= 0 13470
= 13470 0
+ 54 1288
* 3204 13523
+ 54 1321
* 3204 13525
= 13526 0
+ 13523 13523
+ 13525 13525
= 13529 0
+ 1288 13523
+ 54 13531
+ 1321 13525
+ 54 13533
= 13534 252
+ 1321 252
+ 54 9052
= 13536 13537
+ 2716 11
+ 8 12281
= 13539 13540
all 13541
spec 37 1288 2813
spec 13542 54 13543
spec 13538 1288 13544
refl 13532
law 13546
subst 13535 13531 13519 13545 13547
+ 13525 0
= 13549 13537
+ 3652 0
= 13551 8594
all 13552
spec 26 54 2813
spec 13553 1288 13554
spec 13550 13523 13555
subst 13530 13532 13520 13548 13556
* 54 13523
+ 13558 13558
* 54 13525
+ 13560 13560
= 13561 0
+ 13523 13558
+ 13525 13560
= 13564 13549
= 13560 0
+ 3665 12754
+ 3665 12861
= 13568 0
+ 54 12754
+ 54 12861
= 13571 252
spec 59 1288 2813
refl 13570
law 13574
subst 13572 12754 1288 13573 13575
+ 0 12861
= 13568 13577
refl 13567
law 13579
subst 13578 3665 54 3670 13580
subst 13569 13570 13523 13576 13581
* 54 252
+ 3665 58
= 13583 13584
spec 4694 54 4695
spec 13585 1288 13586
subst 13566 13567 13523 13582 13587
refl 13563
law 13589
subst 13565 13558 13523 13588 13590
+ 0 13560
= 13561 13592
refl 13559
law 13594
subst 13593 13558 13523 13588 13595
subst 13562 13563 13528 13591 13596
spec 3651 13523 3658
subst 13527 13559 13528 13597 13598
subst 13527 13528 13520 13557 13599
* 3204 1781
* 3204 4299
= 13602 3649
= 4299 0
+ 1288 54
+ 0 1321
= 9052 13606
spec 18 1288 2813
spec 13607 54 13608
+ 1321 54
= 0 13610
= 13610 0
+ 1288 1
s 13613
+ 1321 1
s 13615
= 13616 211
add0 1288
law 13618
refl 13614
law 13620
subst 13617 13613 1288 13619 13621
addS 1288 1
law 13623
subst 13612 13614 1781 13622 13624
refl 13605
law 13626
subst 13611 13605 1781 13625 13627
subst 13604 13605 13523 13609 13628
refl 13601
law 13630
subst 13603 1781 13523 13629 13631
* 0 4299
= 13470 13633
refl 13509
law 13635
subst 13634 387 3204 3225 13636
subst 13522 13601 13524 13632 13637
subst 13522 13524 13520 13600 13638
subst 13521 13509 13520 13639 13636
+ 13519 54
+ 1321 1321
+ 54 13642
+ 13643 54
= 13644 0
+ 13518 54
+ 54 13646
+ 13642 54
+ 54 13648
= 13649 252
= 13648 0
+ 1288 13605
+ 1321 13610
= 13653 9052
refl 13652
law 13655
subst 13654 13605 13523 13609 13656
+ 13642 0
+ 1321 9052
= 13658 13659
+ 2716 8
+ 13661 0
= 13662 13539
all 13663
spec 26 1288 2813
spec 13664 1288 13665
spec 13660 54 13666
subst 13651 13652 13531 13657 13667
subst 13651 13531 13519 13545 13668
refl 13647
law 13670
subst 13650 13646 13519 13669 13671
+ 13643 0
+ 54 13658
= 13673 13674
spec 13553 13518 13554
spec 13675 54 13676
subst 13645 13647 13520 13672 13677
s 13519
= 0 13644
+ 13519 1
s 13681
+ 13643 1
s 13683
= 13684 211
add0 13519
law 13686
refl 13682
law 13688
subst 13685 13681 13519 13687 13689
addS 13519 1
law 13691
subst 13645 13682 13679 13690 13692
refl 13641
law 13694
subst 13680 13641 13679 13693 13695
= 13213 211
= 7768 0
s 13518
= 0 13648
+ 13518 1
s 13701
+ 13642 1
s 13703
= 13704 211
add0 13518
law 13706
refl 13702
law 13708
subst 13705 13701 13518 13707 13709
addS 13518 1
law 13711
subst 13651 13702 13699 13710 13712
refl 13646
law 13714
subst 13700 13646 13699 13713 13715
= 7768 211
= 2063 0
* 3204 1288
* 3204 1321
= 13720 0
+ 12754 12754
+ 12861 12861
= 13723 0
+ 1288 12754
+ 1321 12861
= 13726 9052
refl 13725
law 13728
subst 13727 12754 1288 13573 13729
= 13723 13577
refl 13722
law 13732
subst 13731 12754 1288 13573 13733
subst 13724 13725 13518 13730 13734
spec 3651 1288 3658
subst 13721 13722 13518 13735 13736
* 0 1321
= 2063 13738
refl 2527
law 13740
subst 13739 387 3204 3225 13741
subst 13718 13719 13518 13737 13742
refl 7698
law 13744
subst 13717 2527 13518 13743 13745
subst 13698 13699 13646 13716 13746
subst 13698 13646 13519 13669 13747
refl 13163
law 13749
subst 13697 7698 13519 13748 13750
subst 13514 13679 13641 13696 13751
subst 13514 13641 13520 13678 13752
subst 13514 13520 13509 13640 13753
mp 13513 13517 13754
mp 13479 13512 13755
+ 13249 0
= 13757 13249
imp 13758 92
all 13759
imp 13760 92
= 13485 13292
imp 13762 92
all 13763
imp 13764 92
+ 13292 0
= 13766 8
imp 13767 92
all 13768
imp 13769 92
imp 13770 13489
imp 13765 13771
* 387 4425
+ 13773 0
= 13774 20
imp 13775 92
all 13776
imp 13777 92
= 13774 8
imp 13779 92
all 13780
imp 13781 92
imp 126 13782
imp 13778 13783
all 13784
spec 143 13509 2813
spec 13785 13497 13786
spec 13772 13497 13787
= 5698 13234
imp 13789 92
all 13790
imp 13791 92
= 5750 8
imp 13793 92
all 13794
imp 13795 92
= 13485 876
imp 13797 92
all 13798
imp 13799 92
imp 13796 13800
imp 10314 13801
= 7654 876
imp 13803 92
all 13804
imp 13805 92
imp 126 13806
imp 10314 13807
all 13808
= 1352 130
imp 13810 92
all 13811
imp 13812 92
= 7654 166
imp 13814 92
all 13815
imp 13816 92
imp 126 13817
imp 13813 13818
all 13819
all 13820
spec 175 387 2813
spec 13821 387 13822
spec 13809 1781 13823
spec 13802 13496 13824
spec 110 387 2813
mp 10314 13825 13826
mp 13792 13827 2813
mp 13475 13788 13828
= 13497 13497
= 13249 0
imp 13831 13770
spec 128 13497 2813
spec 13832 13497 13833
refl 13497
law 13835
mp 13830 13834 13836
mp 13761 13829 13837
mp 13475 13756 13838
mp 13288 13469 13839
mp 13228 13840 2813
mp 13283 13841 2813
mp 13265 2813 2813
intro 13843
intro 13844
mp 13267 13842 13845
intro 13846
dne 13847
= 13213 417
imp 13849 92
all 13850
imp 13851 92
imp 13852 92
imp 13853 13257
imp 13257 13853
imp 13855 92
imp 13854 13856
spec 900 13163 2813
mp 13855 2813 2813
intro 13859
intro 13860
mp 13857 13858 13861
intro 13862
dne 13863
mp 13257 13864 2813
+ 1781 1781
= 13163 13866
spec 13850 1781 2813
+ 4299 4299
= 0 13869
= 13869 0
+ 13523 1781
+ 13525 4299
= 13873 13549
refl 13872
law 13875
subst 13874 1781 13523 13629 13876
+ 0 4299
= 13869 13878
refl 13866
law 13880
subst 13879 1781 13523 13629 13881
subst 13871 13872 13528 13877 13882
subst 13871 13528 13520 13557 13883
subst 13870 13866 13520 13884 13881
subst 13514 13520 13866 13885 13753
mp 13867 13868 13886
intro 13887
mp 13852 13865 13888
intro 13889
mp 13257 2813 2813
intro 13891
intro 13892
mp 13259 2813 13893
intro 13894
dne 13895
mp 13257 13890 13896
intro 13897
mp 13261 13848 13898
refl 504
law 13900
subst 13247 504 0 13899 13901
refl 13243
law 13903
subst 13246 0 504 13902 13904
= 13241 400
+ 130 1781
= 761 13907
imp 13238 13908
= 761 130
imp 13239 13910
imp 13911 92
imp 13909 13912
* 4433 3854
s 13914
= 4029 13915
imp 13916 92
all 13917
imp 13918 92
* 0 13915
+ 13920 1143
= 4137 13921
imp 13922 92
all 13923
imp 13924 92
imp 13925 92
imp 13919 13926
imp 13927 92
* 4299 3854
s 13929
= 503 13930
imp 13931 92
all 13932
imp 13933 92
* 0 13930
+ 13935 145
= 4137 13936
imp 13937 92
all 13938
imp 13939 92
imp 13940 92
imp 13934 13941
imp 13942 92
= 5750 13291
imp 13944 92
all 13945
imp 13946 92
* 4362 4137
s 13948
= 2045 13949
imp 13950 92
all 13951
imp 13952 92
* 0 13949
+ 13954 504
= 5213 13955
imp 13956 92
all 13957
imp 13958 92
imp 13959 92
imp 13953 13960
imp 13961 92
* 5925 4137
s 13963
= 10 13964
imp 13965 92
all 13966
imp 13967 92
* 0 13964
+ 13969 8
= 5213 13970
imp 13971 92
all 13972
imp 13973 92
imp 13974 92
imp 13968 13975
imp 13976 92
* 4362 0
= 13978 13291
imp 13979 92
all 13980
imp 13981 92
+ 145 4299
= 0 13983
imp 13982 13984
imp 13982 92
imp 13986 4298
imp 13987 92
imp 13985 13988
imp 13989 92
imp 13977 13990
imp 13962 13991
imp 13947 13992
= 12348 13353
imp 13994 92
all 13995
imp 13996 92
* 4425 5213
s 13998
= 187 13999
imp 14000 92
all 14001
imp 14002 92
* 0 13999
+ 14004 20
= 5358 14005
imp 14006 92
all 14007
imp 14008 92
imp 14009 92
imp 14003 14010
imp 14011 92
s 4425
* 14013 5213
s 14014
= 10 14015
imp 14016 92
all 14017
imp 14018 92
* 0 14015
+ 14020 8
= 5358 14021
imp 14022 92
all 14023
imp 14024 92
imp 14025 92
imp 14019 14026
imp 14027 92
* 4425 0
= 14029 13353
imp 14030 92
all 14031
imp 14032 92
+ 8 4362
= 0 14034
imp 14033 14035
imp 14033 92
imp 14037 389
imp 14038 92
imp 14036 14039
imp 14040 92
imp 14028 14041
imp 14012 14042
imp 13997 14043
all 14044
= 525 13414
imp 14046 92
all 14047
imp 14048 92
* 264 5358
s 14050
= 187 14051
imp 14052 92
all 14053
imp 14054 92
* 0 14051
+ 14056 20
= 9669 14057
imp 14058 92
all 14059
imp 14060 92
imp 14061 92
imp 14055 14062
imp 14063 92
* 1566 5358
s 14065
= 10 14066
imp 14067 92
all 14068
imp 14069 92
* 0 14066
+ 14071 8
= 9669 14072
imp 14073 92
all 14074
imp 14075 92
imp 14076 92
imp 14070 14077
imp 14078 92
= 269 13414
imp 14080 92
all 14081
imp 14082 92
imp 14083 1587
imp 14083 92
imp 14085 389
imp 14086 92
imp 14084 14087
imp 14088 92
imp 14079 14089
imp 14064 14090
imp 14049 14091
all 14092
all 14093
spec 14094 1288 2813
spec 14045 130 14095
spec 13993 761 14096
mp 13792 14097 2813
mp 13943 14098 2813
mp 13928 14099 2813
mp 13911 2813 2813
intro 14101
intro 14102
mp 13913 14100 14103
intro 14104
dne 14105
mp 13239 14106 2813
refl 761
law 14108
subst 6150 761 130 14107 14109
refl 7656
law 14111
subst 13906 130 761 14110 14112
subst 13242 13243 12247 13905 14113
subst 546 7656 12247 14114 2813
imp 13253 92
+ 8 13163
= 1143 14117
imp 13253 14118
= 1143 8
imp 14116 14120
imp 14121 92
imp 14119 14122
* 13268 5213
s 14124
= 4176 14125
imp 14126 92
all 14127
imp 14128 92
* 0 14125
+ 14130 1288
= 5358 14131
imp 14132 92
all 14133
imp 14134 92
imp 14135 92
imp 14129 14136
imp 14137 92
* 13213 5213
s 14139
= 187 14140
imp 14141 92
all 14142
imp 14143 92
* 0 14140
+ 14145 20
= 5358 14146
imp 14147 92
all 14148
imp 14149 92
imp 14150 92
imp 14144 14151
imp 14152 92
* 13289 5358
s 14154
= 525 14155
imp 14156 92
all 14157
imp 14158 92
* 0 14155
+ 14160 130
= 9669 14161
imp 14162 92
all 14163
imp 14164 92
imp 14165 92
imp 14159 14166
imp 14167 92
* 13312 5358
s 14169
= 10 14170
imp 14171 92
all 14172
imp 14173 92
* 0 14170
+ 14175 8
= 9669 14176
imp 14177 92
all 14178
imp 14179 92
imp 14180 92
imp 14174 14181
imp 14182 92
+ 20 13213
= 0 14184
imp 13332 14185
imp 13332 92
imp 14187 364
imp 14188 92
imp 14186 14189
imp 14190 92
imp 14183 14191
imp 14168 14192
imp 13296 14193
* 13351 9669
s 14195
= 187 14196
imp 14197 92
all 14198
imp 14199 92
v n17
* 0 14196
+ 14202 20
= 14201 14203
imp 14204 92
all 14205
imp 14206 92
imp 14207 92
imp 14200 14208
imp 14209 92
* 13374 9669
s 14211
= 10 14212
imp 14213 92
all 14214
imp 14215 92
* 0 14212
+ 14217 8
= 14201 14218
imp 14219 92
all 14220
imp 14221 92
imp 14222 92
imp 14216 14223
imp 14224 92
imp 13394 13403
imp 13394 92
imp 14227 389
imp 14228 92
imp 14226 14229
imp 14230 92
imp 14225 14231
imp 14210 14232
imp 13358 14233
all 14234
* 264 14201
s 14236
= 187 14237
imp 14238 92
all 14239
imp 14240 92
* 0 14237
+ 14242 20
= 13496 14243
imp 14244 92
all 14245
imp 14246 92
imp 14247 92
imp 14241 14248
imp 14249 92
* 1566 14201
s 14251
= 10 14252
imp 14253 92
all 14254
imp 14255 92
* 0 14252
+ 14257 8
= 13496 14258
imp 14259 92
all 14260
imp 14261 92
imp 14262 92
imp 14256 14263
imp 14264 92
imp 13453 1587
imp 13453 92
imp 14267 389
imp 14268 92
imp 14266 14269
imp 14270 92
imp 14265 14271
imp 14250 14272
imp 13419 14273
all 14274
all 14275
spec 14276 7698 2813
spec 14235 8 14277
spec 14194 1143 14278
mp 13288 14279 13839
mp 14153 14280 2813
mp 14138 14281 2813
mp 14121 2813 2813
intro 14283
intro 14284
mp 14123 14282 14285
intro 14286
dne 14287
* 13470 0
= 14289 13249
imp 14290 92
all 14291
imp 14292 92
imp 388 92
* 13480 0
= 14295 876
imp 14296 92
all 14297
imp 14298 92
= 13978 8
imp 14300 92
all 14301
imp 14302 92
imp 14299 14303
imp 14294 14304
* 2416 0
= 14306 876
imp 14307 92
all 14308
imp 14309 92
imp 14310 471
imp 14294 14311
all 14312
spec 2039 387 2813
spec 14313 1781 14314
spec 14305 13496 14315
= 1 387
spec 5496 387 5497
mp 394 14318 5515
subst 10328 387 1 2813 10330
mp 14317 14319 14320
intro 14321
mp 14294 14316 14322
= 62 13292
imp 14324 92
all 14325
imp 14326 92
subst 14327 13163 13509 13754 2813
mp 14293 14323 14328
mp 13238 2813 14329
intro 14330
mp 14116 14288 14331
subst 13240 8 12247 14115 14332
mp 12248 2813 14333
intro 14334
= 14184 0
+ 7656 13163
+ 13241 13213
= 14338 0
* 387 13907
+ 14340 0
* 387 13983
+ 14342 8
= 14343 0
= 14343 400
mp 13909 2813 2813
intro 14346
intro 14347
mp 13913 14100 14348
intro 14349
dne 14350
mp 13238 14351 2813
subst 6150 761 13907 14352 14109
refl 14341
law 14354
subst 14345 13907 761 14353 14355
subst 14344 13243 12247 13905 14356
+ 130 13518
+ 130 14358
+ 0 14359
+ 54 14360
+ 54 14361
= 0 14343
+ 54 14359
+ 54 14364
+ 14365 0
+ 145 13642
+ 145 14367
+ 54 14368
+ 54 14369
+ 14370 8
= 14371 0
+ 14364 0
+ 54 14373
+ 14369 8
+ 54 14375
= 14376 252
= 14375 0
+ 14359 0
+ 54 14379
+ 14368 8
+ 54 14381
= 14382 252
= 14381 0
+ 0 14358
+ 130 14385
+ 504 11
+ 8 9762
= 14387 14388
all 14389
spec 37 130 2813
spec 14390 0 14391
spec 8576 14358 14392
+ 14358 0
+ 130 14394
+ 14367 8
+ 145 14396
= 14397 146
= 14396 0
+ 0 13518
+ 130 14400
spec 8576 13518 14392
+ 13518 0
+ 130 14403
+ 13642 8
+ 145 14405
= 14406 146
= 14405 0
+ 0 1288
+ 1288 14409
+ 1321 11
+ 8 9052
= 14411 14412
spec 13542 0 13543
spec 14413 1288 14414
+ 1288 7284
+ 1321 8
+ 1321 14417
= 14418 9052
spec 13607 0 13608
refl 14416
law 14421
subst 14419 7284 14409 14420 14422
spec 13660 0 13666
subst 14408 14416 14410 14423 14424
subst 14408 14410 14400 14415 14425
refl 14404
law 14427
subst 14407 14403 14400 14426 14428
+ 14367 0
+ 145 13658
= 14430 14431
+ 1108 0
= 14433 14387
all 14434
spec 26 130 2813
spec 14435 13518 14436
spec 14432 0 14437
subst 14399 14404 14401 14429 14438
subst 14399 14401 14385 14402 14439
refl 14395
law 14441
subst 14398 14394 14385 14440 14442
+ 14368 0
+ 145 14430
= 14444 14445
spec 14435 14358 14436
spec 14446 0 14447
subst 14384 14395 14386 14443 14448
subst 14384 14386 14360 14393 14449
refl 14380
law 14451
subst 14383 14379 14360 14450 14452
+ 14369 0
+ 54 14444
= 14454 14455
spec 13553 14359 13554
spec 14456 0 14457
subst 14378 14380 14361 14453 14458
refl 14374
law 14460
subst 14377 14373 14361 14459 14461
+ 14370 0
+ 54 14454
= 14463 14464
spec 13553 14364 13554
spec 14465 0 14466
subst 14372 14374 14362 14462 14467
= 14343 16
= 14342 0
+ 130 1288
+ 54 14471
* 3204 14472
+ 145 1321
+ 54 14474
* 3204 14475
= 14476 0
+ 14472 14472
+ 14475 14475
= 14479 0
+ 14471 14472
+ 54 14481
+ 14474 14475
+ 54 14483
= 14484 252
= 14483 0
+ 54 14358
+ 130 14487
+ 145 252
+ 54 146
= 14489 14490
spec 14390 54 14391
spec 14491 14358 14492
+ 1288 14472
+ 130 14494
+ 1321 14475
+ 145 14496
= 14497 146
= 14496 0
+ 1288 14471
+ 54 14500
+ 1321 14474
+ 54 14502
= 14503 252
+ 1321 146
+ 145 9052
= 14505 14506
spec 13542 130 13543
spec 14507 1288 14508
refl 14501
law 14510
subst 14504 14500 14358 14509 14511
spec 13538 14471 13544
subst 14499 14501 14487 14512 14513
refl 14495
law 14515
subst 14498 14494 14487 14514 14516
+ 14474 0
= 14518 14506
spec 14435 1288 14436
spec 14519 14472 14520
subst 14486 14495 14488 14517 14521
subst 14486 14488 14364 14493 14522
refl 14482
law 14524
subst 14485 14481 14364 14523 14525
+ 14475 0
+ 54 14518
= 14527 14528
spec 13553 14471 13554
spec 14529 14472 14530
subst 14480 14482 14365 14526 14531
* 54 14472
+ 14533 14533
* 54 14475
+ 14535 14535
= 14536 0
+ 14472 14533
+ 14475 14535
= 14539 14527
= 14535 0
* 54 14471
+ 3665 14542
* 54 14474
+ 3665 14544
= 14545 0
+ 54 14542
+ 54 14544
= 14548 252
= 14544 0
+ 3633 12754
+ 9186 12861
= 14552 0
+ 130 12754
+ 145 12861
= 14555 146
refl 14554
law 14557
subst 14556 12754 1288 13573 14558
= 14552 13577
refl 14551
law 14561
subst 14560 3633 130 3904 14562
subst 14553 14554 14471 14559 14563
* 54 146
+ 9186 58
= 14565 14566
spec 4694 130 4695
spec 14567 1288 14568
subst 14550 14551 14471 14564 14569
refl 14547
law 14571
subst 14549 14542 14471 14570 14572
+ 0 14544
= 14545 14574
refl 14543
law 14576
subst 14575 3665 54 3670 14577
subst 14546 14547 14472 14573 14578
spec 13585 14471 13586
subst 14541 14543 14472 14579 14580
refl 14538
law 14582
subst 14540 14533 14472 14581 14583
+ 0 14535
= 14536 14585
refl 14534
law 14587
subst 14586 14533 14472 14581 14588
subst 14537 14538 14478 14584 14589
spec 3651 14472 3658
subst 14477 14534 14478 14590 14591
subst 14477 14478 14365 14532 14592
* 3204 13907
* 3204 13983
= 14595 3649
= 13983 0
+ 130 13523
spec 14491 1288 14492
= 13983 146
refl 13907
law 14601
subst 14600 1781 13523 13629 14602
subst 14597 14598 14472 14599 14603
refl 14594
law 14605
subst 14596 13907 14472 14604 14606
* 0 13983
= 14342 14608
refl 14340
law 14610
subst 14609 387 3204 3225 14611
subst 14470 14594 14473 14607 14612
subst 14470 14473 14365 14593 14613
subst 14469 14340 14365 14614 14355
subst 14344 14366 14362 14468 14615
subst 14363 14341 14362 14616 14355
+ 0 3596
+ 14618 13520
+ 145 145
+ 8 14620
+ 54 13643
+ 14621 14622
= 14623 0
+ 0 14365
+ 8 14370
= 14626 0
+ 0 14364
+ 54 14628
+ 8 14369
+ 54 14630
= 14631 252
spec 8595 14359 8597
refl 14629
law 14634
subst 14632 14628 14361 14633 14635
spec 8595 14364 8597
subst 14627 14629 14362 14636 14637
+ 3596 13520
+ 0 14639
+ 14620 14622
+ 8 14641
= 14642 11
= 14641 0
+ 54 14487
+ 130 14645
+ 54 14367
+ 54 14647
+ 145 14648
= 14649 0
+ 54 14488
+ 145 14647
+ 54 14652
= 14653 252
refl 14651
law 14655
subst 14654 14488 14364 14493 14656
spec 14491 14487 14492
subst 14650 14651 14365 14657 14658
+ 130 13520
+ 130 14660
+ 145 14622
+ 145 14662
= 14663 146
= 14662 0
+ 130 13519
+ 54 14666
+ 145 13643
+ 54 14668
= 14669 252
spec 14491 13518 14492
refl 14667
law 14672
subst 14670 14666 14487 14671 14673
spec 14491 13519 14492
subst 14665 14667 14645 14674 14675
refl 14661
law 14677
subst 14664 14660 14645 14676 14678
+ 14620 0
+ 145 146
= 14680 14681
spec 14435 130 14436
spec 14682 13520 14683
subst 14644 14661 14646 14679 14684
subst 14644 14646 14365 14659 14685
refl 14640
law 14687
subst 14643 14639 14365 14686 14688
+ 14621 0
+ 8 14680
= 14690 14691
spec 25 3596 4893
spec 14692 13520 14693
subst 14624 14640 14625 14689 14694
subst 14624 14625 14362 14638 14695
+ 14618 13163
+ 14621 13213
= 14698 14690
refl 14697
law 14700
subst 14699 13163 13520 13753 14701
+ 0 13213
= 14338 14703
+ 3596 0
+ 14620 8
= 14706 0
+ 130 2750
spec 8576 130 14392
+ 130 131
+ 145 5813
= 14711 146
spec 11893 0 11894
refl 14710
law 14714
subst 14712 131 2750 14713 14715
spec 14682 0 14683
subst 14707 14710 14708 14716 14717
subst 14707 14708 14618 14709 14718
= 13241 16
= 12220 0
* 3204 145
= 14722 0
+ 9186 9186
= 14724 0
+ 145 9186
= 14726 146
refl 3637
law 14728
subst 14727 3633 130 3904 14729
+ 0 9186
= 14724 14731
refl 3634
law 14733
subst 14732 3633 130 3904 14734
subst 14725 3637 3596 14730 14735
spec 3651 130 3658
subst 14723 3634 3596 14736 14737
= 12220 3905
refl 3598
law 14740
subst 14739 387 3204 3225 14741
subst 14721 3629 3596 14738 14742
subst 14720 3598 3596 14743 14112
subst 13242 14705 14618 14719 14744
refl 14337
law 14746
subst 14704 7656 14618 14745 14747
subst 14339 14697 14619 14702 14748
subst 14339 14619 14362 14696 14749
subst 14339 14362 14341 14617 14750
subst 14339 14341 12247 14357 14751
= 14184 14703
refl 14117
law 14754
subst 14753 8 7656 2813 14755
subst 14336 14337 12247 14752 14756
mp 14119 2813 2813
intro 14758
intro 14759
mp 14123 14282 14760
intro 14761
dne 14762
= 0 13213
subst 14764 13163 13520 13753 13750
subst 13522 13520 13163 14765 13639
imp 14303 14299
imp 471 14310
all 14768
spec 2043 387 2813
spec 14769 1781 14770
spec 14767 13496 14771
mp 13238 14772 2813
subst 14327 13509 13163 14766 14773
mp 13253 14763 14774
subst 13240 14117 12247 14757 14775
mp 12248 2813 14776
intro 14777
mp 13239 14335 14778
intro 14779
dne 14780
intro 14781
* 7768 0
= 14783 13249
imp 14784 92
all 14785
imp 14786 92
imp 14787 92
+ 12220 0
= 12221 14789
= 7768 891
imp 14791 92
all 14792
imp 14793 92
imp 14794 92
imp 14787 14795
imp 14796 92
imp 14797 92
+ 20 7698
= 0 14799
imp 14797 14800
imp 14798 364
imp 14802 92
imp 14801 14803
* 7768 2716
s 14805
= 525 14806
imp 14807 92
all 14808
imp 14809 92
* 0 14806
+ 14811 130
= 3795 14812
imp 14813 92
all 14814
imp 14815 92
imp 14816 92
imp 14810 14817
imp 14818 92
+ 7768 0
= 14820 13249
imp 14821 92
all 14822
imp 14823 92
+ 8011 0
= 14825 13292
imp 14826 92
all 14827
imp 14828 92
* 8011 3795
s 14830
= 503 14831
imp 14832 92
all 14833
imp 14834 92
* 0 14831
+ 14836 145
= 3854 14837
imp 14838 92
all 14839
imp 14840 92
imp 14841 92
imp 14835 14842
imp 14843 92
= 10 13298
imp 14845 92
all 14846
imp 14847 92
+ 13303 8
= 3854 14849
imp 14850 92
all 14851
imp 14852 92
imp 14853 92
imp 14848 14854
imp 14855 92
* 8011 0
= 14857 13292
imp 14858 92
all 14859
imp 14860 92
= 8011 891
imp 14862 92
all 14863
imp 14864 92
imp 14865 92
imp 14861 14866
imp 14867 92
+ 130 7768
= 0 14869
imp 14868 14870
imp 14868 92
imp 14872 344
imp 14873 92
imp 14871 14874
imp 14875 92
imp 14856 14876
imp 14844 14877
imp 14829 14878
+ 12291 0
= 14880 13354
imp 14881 92
all 14882
imp 14883 92
* 12291 3854
s 14885
= 187 14886
imp 14887 92
all 14888
imp 14889 92
* 0 14886
+ 14891 20
= 4137 14892
imp 14893 92
all 14894
imp 14895 92
imp 14896 92
imp 14890 14897
imp 14898 92
= 10 13360
imp 14900 92
all 14901
imp 14902 92
+ 13365 8
= 4137 14904
imp 14905 92
all 14906
imp 14907 92
imp 14908 92
imp 14903 14909
imp 14910 92
* 12291 0
= 14912 13354
imp 14913 92
all 14914
imp 14915 92
= 12291 891
imp 14917 92
all 14918
imp 14919 92
imp 14920 92
imp 14916 14921
imp 14922 92
+ 8 8011
= 0 14924
imp 14923 14925
imp 14923 92
imp 14927 389
imp 14928 92
imp 14926 14929
imp 14930 92
imp 14911 14931
imp 14899 14932
imp 14884 14933
all 14934
spec 13466 2527 2813
spec 14935 20 14936
spec 14879 0 14937
= 14820 13213
imp 14939 92
all 14940
imp 14941 92
= 14825 13289
imp 14943 92
all 14944
imp 14945 92
= 14825 8
imp 14947 92
all 14948
imp 14949 92
imp 13493 14950
imp 14946 14951
= 14880 20
imp 14953 92
all 14954
imp 14955 92
= 14880 8
imp 14957 92
all 14958
imp 14959 92
imp 126 14960
imp 14956 14961
all 14962
spec 143 7698 2813
spec 14963 13163 14964
spec 14952 13497 14965
spec 120 7698 2813
mp 14942 14966 14967
mp 13288 14968 13839
mp 14824 14938 14969
mp 14819 14970 2813
mp 13228 14971 2813
mp 14802 2813 2813
intro 14973
intro 14974
mp 14804 14972 14975
intro 14976
dne 14977
mp 14787 2813 2813
intro 14979
intro 14980
mp 14796 2813 14981
intro 14982
dne 14983
mp 14787 2813 14984
intro 14985
mp 14798 14978 14986
subst 389 0 20 14987 6537
refl 12218
law 14989
subst 14790 20 0 14988 14990
* 7768 5213
s 14992
= 2045 14993
imp 14994 92
all 14995
imp 14996 92
* 0 14993
+ 14998 504
= 5358 14999
imp 15000 92
all 15001
imp 15002 92
imp 15003 92
imp 14997 15004
imp 15005 92
= 9052 13234
imp 15007 92
all 15008
imp 15009 92
= 12281 13291
imp 15011 92
all 15012
imp 15013 92
* 8011 5358
s 15015
= 2753 15016
imp 15017 92
all 15018
imp 15019 92
* 0 15016
+ 15021 761
= 9669 15022
imp 15023 92
all 15024
imp 15025 92
imp 15026 92
imp 15020 15027
imp 15028 92
= 10 14831
imp 15030 92
all 15031
imp 15032 92
+ 14836 8
= 3854 15034
imp 15035 92
all 15036
imp 15037 92
imp 15038 92
imp 15033 15039
imp 15040 92
= 504 14789
imp 15041 15042
imp 13962 15043
imp 15029 15044
imp 15014 15045
= 12286 13353
imp 15047 92
all 15048
imp 15049 92
* 12291 9669
s 15051
= 4029 15052
imp 15053 92
all 15054
imp 15055 92
* 0 15052
+ 15057 1143
= 14201 15058
imp 15059 92
all 15060
imp 15061 92
imp 15062 92
imp 15056 15063
imp 15064 92
= 10 14886
imp 15066 92
all 15067
imp 15068 92
+ 14891 8
= 4137 15070
imp 15071 92
all 15072
imp 15073 92
imp 15074 92
imp 15069 15075
imp 15076 92
= 761 2169
imp 15077 15078
imp 14012 15079
imp 15065 15080
imp 15050 15081
all 15082
= 12343 13414
imp 15084 92
all 15085
imp 15086 92
* 12349 14201
s 15088
= 525 15089
imp 15090 92
all 15091
imp 15092 92
* 0 15089
+ 15094 130
= 13496 15095
imp 15096 92
all 15097
imp 15098 92
imp 15099 92
imp 15093 15100
imp 15101 92
* 5917 5358
s 15103
= 187 15104
imp 15105 92
all 15106
imp 15107 92
* 0 15104
+ 15109 20
= 9669 15110
imp 15111 92
all 15112
imp 15113 92
imp 15114 92
imp 15108 15115
imp 15116 92
* 12349 4137
s 15118
= 10 15119
imp 15120 92
all 15121
imp 15122 92
* 0 15119
+ 15124 8
= 5213 15125
imp 15126 92
all 15127
imp 15128 92
imp 15129 92
imp 15123 15130
imp 15131 92
imp 15132 2170
imp 15117 15133
imp 15102 15134
imp 15087 15135
all 15136
all 15137
spec 15138 145 2813
spec 15083 130 15139
spec 15046 20 15140
= 9052 4299
imp 15142 92
all 15143
imp 15144 92
= 12281 4362
imp 15146 92
all 15147
imp 15148 92
= 12281 8
imp 15150 92
all 15151
imp 15152 92
imp 13796 15153
imp 15149 15154
= 12286 20
imp 15156 92
all 15157
imp 15158 92
= 12286 8
imp 15160 92
all 15161
imp 15162 92
imp 126 15163
imp 15159 15164
all 15165
spec 143 1288 2813
spec 15166 1781 15167
spec 15155 13496 15168
spec 120 1288 2813
mp 15145 15169 15170
mp 13792 15171 2813
mp 15010 15141 15172
mp 15006 15173 2813
mp 13943 15174 2813
mp 14819 15175 2813
subst 5914 12218 7656 14991 15176
+ 145 7698
= 8 15178
imp 14787 15179
imp 14788 11247
imp 15181 92
imp 15180 15182
= 10 14155
imp 15184 92
all 15185
imp 15186 92
+ 14160 8
= 9669 15188
imp 15189 92
all 15190
imp 15191 92
imp 15192 92
imp 15187 15193
imp 15194 92
+ 504 7768
= 0 15196
imp 14861 15197
imp 14861 92
= 0 504
imp 15199 15200
imp 15201 92
imp 15198 15202
imp 15203 92
imp 15195 15204
imp 15029 15205
imp 14829 15206
= 187 15052
imp 15208 92
all 15209
imp 15210 92
+ 15057 20
= 14201 15212
imp 15213 92
all 15214
imp 15215 92
imp 15216 92
imp 15211 15217
imp 15218 92
= 10 14196
imp 15220 92
all 15221
imp 15222 92
+ 14202 8
= 14201 15224
imp 15225 92
all 15226
imp 15227 92
imp 15228 92
imp 15223 15229
imp 15230 92
imp 14916 14925
imp 14916 92
imp 15233 389
imp 15234 92
imp 15232 15235
imp 15236 92
imp 15231 15237
imp 15219 15238
imp 14884 15239
all 15240
spec 14276 2527 2813
spec 15241 145 15242
spec 15207 8 15243
mp 14824 15244 14969
mp 15006 15245 2813
mp 14153 15246 2813
mp 15181 2813 2813
intro 15248
intro 15249
mp 15183 15247 15250
intro 15251
dne 15252
mp 14788 15253 2813
subst 546 145 7656 15177 15254
mp 13232 2813 15255
intro 15256
= 15196 0
+ 12218 7698
+ 12221 7768
= 15260 0
+ 3598 14799
+ 12220 14869
= 15263 14789
mp 14801 2813 2813
intro 15265
intro 15266
mp 14804 14972 15267
intro 15268
dne 15269
+ 2527 54
= 7698 15271
spec 14792 1288 2813
+ 2063 54
= 0 15274
= 15274 0
= 15274 2822
refl 15271
law 15278
subst 15277 2527 13518 13743 15279
subst 15276 13646 13519 13669 15280
subst 15275 15271 13519 15281 15279
subst 13698 13519 15271 15282 13748
mp 15272 15273 15283
intro 15284
mp 14794 14979 15285
intro 15286
mp 14797 15270 15287
subst 389 0 14799 15288 6537
refl 15262
law 15290
subst 15264 14799 0 15289 15291
+ 20 14359
+ 54 15293
= 0 15263
= 15263 0
+ 20 13518
+ 54 15297
+ 3596 15298
+ 130 13642
+ 54 15300
+ 14620 15301
= 15302 0
+ 20 14358
+ 54 15304
+ 130 15305
+ 130 14367
+ 54 15307
+ 145 15308
= 15309 0
+ 130 15304
+ 54 15311
+ 145 15307
+ 54 15313
= 15314 252
+ 145 131
+ 130 146
= 15316 15317
spec 14390 20 14391
spec 15318 14358 15319
refl 15312
law 15321
subst 15315 15311 15293 15320 15322
spec 14491 15304 14492
subst 15310 15312 15294 15323 15324
+ 130 15298
+ 130 15326
+ 145 15301
+ 145 15328
= 15329 146
= 15328 0
+ 130 15297
+ 54 15332
+ 145 15300
+ 54 15334
= 15335 252
spec 15318 13518 15319
refl 15333
law 15338
subst 15336 15332 15304 15337 15339
spec 14491 15297 14492
subst 15331 15333 15305 15340 15341
refl 15327
law 15343
subst 15330 15326 15305 15342 15344
spec 14682 15298 14683
subst 15303 15327 15306 15345 15346
subst 15303 15306 15294 15325 15347
+ 3596 14799
+ 14620 14869
= 15350 14680
= 14869 0
+ 20 13519
spec 8573 13518 8579
= 14869 131
refl 14799
law 15356
subst 15355 7698 13519 13748 15357
subst 15352 15353 15298 15354 15358
refl 15349
law 15360
subst 15351 14799 15298 15359 15361
+ 0 14869
= 15263 15363
subst 15364 3598 3596 14743 15291
subst 15296 15349 15299 15362 15365
subst 15296 15299 15294 15348 15366
subst 15295 15262 15294 15367 15291
+ 20 3596
+ 15369 13519
+ 130 14620
+ 15371 13643
= 15372 0
+ 20 14364
spec 8573 14359 8579
+ 3596 13519
+ 20 15376
+ 14620 13643
+ 130 15378
= 15379 131
= 15378 0
+ 130 14666
+ 145 14668
= 15383 146
refl 15382
law 15385
subst 15384 14666 14487 14671 15386
spec 14682 13519 14683
subst 15381 15382 14488 15387 15388
subst 15381 14488 14364 14493 15389
refl 15377
law 15391
subst 15380 15376 14364 15390 15392
+ 15371 0
+ 130 14680
= 15394 15395
+ 5813 0
= 15397 8574
all 15398
spec 26 20 2813
spec 15399 3596 15400
spec 15396 13519 15401
subst 15373 15377 15374 15393 15402
subst 15373 15374 15294 15375 15403
+ 15369 7698
+ 15371 7768
= 15406 15394
refl 15405
law 15408
subst 15407 7698 13519 13748 15409
+ 0 7768
= 15260 15411
= 12221 0
+ 3596 20
+ 14620 130
= 15415 0
+ 130 597
spec 15318 130 15319
+ 130 629
+ 145 130
+ 145 15420
= 15421 146
spec 11893 20 11894
refl 15419
law 15424
subst 15422 629 597 15423 15425
spec 14682 20 14683
subst 15416 15419 15417 15426 15427
subst 15416 15417 15369 15418 15428
= 12221 2750
subst 15430 3598 3596 14743 14990
subst 15413 15414 15369 15429 15431
refl 15259
law 15433
subst 15412 12218 15369 15432 15434
subst 15261 15405 15370 15410 15435
subst 15261 15370 15294 15404 15436
subst 15261 15294 15262 15368 15437
subst 15261 15262 7656 15292 15438
= 15196 15411
refl 15178
law 15441
subst 15440 145 12218 15176 15442
subst 15258 15259 7656 15439 15443
mp 15180 2813 2813
intro 15445
intro 15446
mp 15183 15247 15447
intro 15448
dne 15449
mp 14787 15450 2813
subst 546 15178 7656 15444 15451
mp 13232 2813 15452
intro 15453
mp 14788 15257 15454
intro 15455
dne 15456
mp 13232 14782 15457
mp 12248 2813 15458
intro 15459
gen 15460
mp 13230 13231 15461
intro 15462
dne 15463
mp 12224 2813 15464
intro 15465
gen 15466
mp 13180 13212 15467
intro 15468
dne 15469
mp 12222 2813 15470
intro 15471
gen 15472
mp 13130 13162 15473
intro 15474
dne 15475
mp 12219 2813 15476
intro 15477
gen 15478
mp 13081 13113 15479
intro 15480
dne 15481
mp 7653 2813 15482
intro 15483
gen 15484
mp 13035 13067 15485
intro 15486
dne 15487
intro 15488
* 9 761
s 15490
= 187 15491
imp 15492 92
all 15493
imp 15494 92
* 0 15491
+ 15496 20
= 1143 15497
imp 15498 92
all 15499
imp 15500 92
imp 15501 92
imp 15495 15502
imp 15503 92
* 387 264
s 3598
s 15506
= 12517 0
+ 54 3596
+ 54 15509
= 0 12987
= 12987 0
+ 15509 54
+ 54 14620
+ 15514 54
= 15515 0
+ 3596 54
+ 54 15517
+ 14620 54
+ 54 15519
= 15520 252
= 15519 0
+ 54 130
+ 130 15523
spec 14491 130 14492
+ 130 8601
+ 145 54
+ 145 15527
= 15528 146
spec 11893 54 11894
refl 15526
law 15531
subst 15529 8601 15523 15530 15532
spec 14682 54 14683
subst 15522 15526 15524 15533 15534
subst 15522 15524 15509 15525 15535
refl 15518
law 15537
subst 15521 15517 15509 15536 15538
+ 15514 0
+ 54 14680
= 15540 15541
spec 13553 3596 13554
spec 15542 54 15543
subst 15516 15518 15510 15539 15544
s 15509
= 0 15515
+ 15509 1
s 15548
+ 15514 1
s 15550
= 15551 211
add0 15509
law 15553
refl 15549
law 15555
subst 15552 15548 15509 15554 15556
addS 15509 1
law 15558
subst 15516 15549 15546 15557 15559
refl 15513
law 15561
subst 15547 15513 15546 15560 15562
= 12987 211
= 12463 0
s 3596
= 0 15519
+ 3596 1
s 15568
+ 14620 1
s 15570
= 15571 211
add0 3596
law 15573
refl 15569
law 15575
subst 15572 15568 3596 15574 15576
addS 3596 1
law 15578
subst 15522 15569 15566 15577 15579
refl 15517
law 15581
subst 15567 15517 15566 15580 15582
= 12463 211
refl 15506
law 15585
subst 15584 3598 3596 14743 15586
subst 15565 15566 15517 15583 15587
subst 15565 15517 15509 15536 15588
refl 15507
law 15590
subst 15564 15506 15509 15589 15591
subst 15512 15546 15513 15563 15592
subst 15512 15513 15510 15545 15593
subst 15511 15507 15510 15594 15591
* 3204 15523
+ 54 145
* 3204 15597
= 15598 0
+ 15523 15523
+ 15597 15597
= 15601 0
+ 54 15524
+ 145 15597
+ 54 15604
= 15605 252
refl 15603
law 15607
subst 15606 15524 15509 15525 15608
+ 15597 0
= 15610 14490
spec 13553 130 13554
spec 15611 15523 15612
subst 15602 15603 15510 15609 15613
* 54 15523
+ 15615 15615
* 54 15597
+ 15617 15617
= 15618 0
+ 15523 15615
+ 15597 15617
= 15621 15610
= 15617 0
+ 3665 3633
+ 3665 9186
= 15625 0
+ 54 3633
+ 54 9186
= 15628 252
refl 15627
law 15630
subst 15629 3633 130 3904 15631
= 15625 14731
refl 15624
law 15634
subst 15633 3665 54 3670 15635
subst 15626 15627 15523 15632 15636
spec 13585 130 13586
subst 15623 15624 15523 15637 15638
refl 15620
law 15640
subst 15622 15615 15523 15639 15641
+ 0 15617
= 15618 15643
refl 15616
law 15645
subst 15644 15615 15523 15639 15646
subst 15619 15620 15600 15642 15647
spec 3651 15523 3658
subst 15599 15616 15600 15648 15649
subst 15599 15600 15510 15614 15650
* 3204 264
* 3204 502
= 15653 3649
= 502 0
= 0 15527
= 15527 0
+ 130 1
s 15658
= 8489 211
add0 130
law 15661
refl 15659
law 15663
subst 15660 15658 130 15662 15664
addS 130 1
law 15666
subst 15657 15659 264 15665 15667
refl 8601
law 15669
subst 15656 8601 264 15668 15670
subst 15655 8601 15523 15530 15671
refl 15652
law 15673
subst 15654 264 15523 15672 15674
* 0 502
= 12517 15676
refl 15505
law 15678
subst 15677 387 3204 3225 15679
subst 15508 15652 15596 15675 15680
subst 15508 15596 15510 15651 15681
subst 15508 15510 15507 15595 15682
subst 15504 15505 15507 15683 2813
mp 13018 15489 15684
intro 15685
* 9 2716
s 15687
= 503 15688
imp 15689 92
all 15690
imp 15691 92
* 0 15688
+ 15693 145
= 3795 15694
imp 15695 92
all 15696
imp 15697 92
imp 15698 92
imp 15692 15699
imp 15700 92
subst 15701 15505 15507 15683 2813
mp 13003 15686 15702
intro 15703
intro 15704
intro 15705
intro 15706
gen 15707
gen 15708
gen 15709
intro 15710
gen 15711
mp 12572 12986 15712
spec 12512 1321 15713
spec 12458 1288 15714
spec 12400 1143 15715
spec 12342 761 15716
spec 110 1321 2813
mp 12285 15717 15718
mp 12280 15719 2813
mp 12265 15720 2813
mp 12236 15721 2813
intro 15722
mp 8132 2813 2813
intro 15724
intro 15725
mp 12237 2813 15726
intro 15727
dne 15728
mp 8132 15723 15729
intro 15730
mp 12236 2813 2813
intro 15732
intro 15733
mp 12237 2813 15734
intro 15735
dne 15736
mp 12236 15731 15737
intro 15738
mp 12238 2813 2813
intro 15740
intro 15741
mp 12240 2813 15742
intro 15743
dne 15744
mp 12238 15739 15745
intro 15746
mp 12240 2813 10128
intro 15748
dne 15749
mp 1561 15747 15750
intro 15751
mp 12241 15752 2813
mp 12250 2813 15753
intro 15754
gen 15755
mp 12243 2813 15756
intro 15757
dne 15758
mp 12248 2813 15759
intro 15760
gen 15761
mp 12246 2813 15762
intro 15763
dne 15764
intro 15765
mp 3815 2813 2813
intro 15767
intro 15768
mp 7939 2813 15769
intro 15770
dne 15771
mp 3815 15766 15772
intro 15773
mp 7938 2813 2813
intro 15775
intro 15776
mp 7939 2813 15777
intro 15778
dne 15779
mp 7938 15774 15780
intro 15781
mp 7940 2813 2813
intro 15783
intro 15784
mp 7942 2813 15785
intro 15786
dne 15787
mp 7940 15782 15788
intro 15789
mp 7942 2813 10128
intro 15791
dne 15792
mp 1561 15790 15793
intro 15794
mp 7943 15795 2813
mp 12224 2813 15796
intro 15797
gen 15798
mp 7945 2813 15799
intro 15800
dne 15801
mp 12222 2813 15802
intro 15803
gen 15804
mp 7948 2813 15805
intro 15806
dne 15807
intro 15808
mp 2083 2813 2813
intro 15810
intro 15811
mp 2085 2813 15812
intro 15813
dne 15814
mp 2083 15809 15815
intro 15816
mp 2062 2813 2813
intro 15818
intro 15819
mp 2085 2813 15820
intro 15821
dne 15822
mp 2062 15817 15823
intro 15824
mp 2086 2813 2813
intro 15826
intro 15827
mp 2088 2813 15828
intro 15829
dne 15830
mp 2086 15825 15831
intro 15832
mp 2088 2813 10128
intro 15834
dne 15835
mp 1561 15833 15836
intro 15837
mp 2089 15838 2813
mp 12219 2813 15839
intro 15840
gen 15841
mp 2091 2813 15842
intro 15843
dne 15844
mp 7653 2813 15845
intro 15846
gen 15847
mp 2094 2813 15848
intro 15849
dne 15850
intro 15851
intro 15852
intro 15853
gen 15854
gen 15855
gen 15856
gen 15857
mp 2177 12217 15858
intro 15859
* 530 0
= 15861 164
imp 15862 92
all 15863
imp 15864 92
spec 15863 0 2813
* 530 8
= 15867 0
* 145 166
= 15869 477
refl 12052
law 15871
subst 15870 73 8 2813 15872
* 0 2316
= 0 15869
= 15869 0
* 130 4834
* 145 3902
= 15878 0
* 0 312
* 8 530
= 15881 62
= 477 3905
spec 69 130 2813
spec 15883 20 15884
refl 15880
law 15886
subst 15882 312 2316 15885 15887
* 2660 20
* 10779 0
* 8 477
= 15890 15891
spec 88 130 11914
spec 15892 20 15893
* 346 20
* 475 130
= 15896 2660
spec 15883 0 15884
refl 15895
law 15899
subst 15897 346 2660 15898 15900
= 0 15896
* 595 0
* 504 62
= 15903 15904
all 15905
spec 89 130 2813
spec 15906 0 15907
spec 11974 20 15908
subst 15902 15895 15877 15909 15900
subst 15879 15895 15889 15901 15910
subst 15879 15889 15880 15894 15911
subst 15879 15880 15874 15888 15912
subst 15870 73 4834 10680 15872
subst 15876 15877 15874 15913 15914
subst 15875 12052 15874 15915 15872
* 10782 8
= 15917 0
* 20 2660
* 130 10779
= 15920 0
* 4834 130
spec 11960 130 11961
* 73 130
* 166 145
= 15925 3905
refl 15924
law 15927
subst 15926 73 4834 10680 15928
= 0 15925
spec 11972 130 11977
subst 15930 15924 15919 15931 15928
subst 15921 15924 15922 15929 15932
subst 15921 15922 15874 15923 15933
* 130 475
= 15935 346
refl 12039
law 15937
subst 15936 346 2660 15898 15938
* 10782 0
* 130 477
= 15940 15941
spec 11975 130 11976
spec 15942 0 15943
subst 15918 12039 15919 15939 15944
subst 15918 15919 15874 15934 15945
= 15867 67
refl 2031
law 15948
subst 15947 312 2316 15885 15949
subst 15868 12038 15874 15946 15950
subst 15868 15874 12052 15916 15951
subst 15868 12052 166 15873 15952
mp 2032 15866 15953
intro 15954
mp 15865 2813 15955
intro 15956
gen 15957
mp 470 2813 15958
intro 15959
dne 15960
intro 15961
gen 15962
gen 15963
gen 15964
mp 2044 15860 15965
intro 15966
spec 438 0 2813
= 145 211
imp 15969 92
all 15970
spec 216 130 2813
mp 2568 15972 2813
= 166 20
* 166 211
= 15975 238
* 164 211
* 130 211
= 15977 15978
= 164 130
imp 15979 15980
* 504 130
* 15982 211
= 15983 239
= 15982 8
imp 15984 15985
all 15986
spec 247 166 2813
spec 15987 20 15988
spec 15981 0 15989
* 164 0
= 15991 346
* 164 504
= 15993 0
* 504 145
* 15995 20
= 15996 0
= 598 4170
spec 69 145 2813
spec 15998 20 15999
subst 15997 164 2311 16000 2813
* 8 10782
= 0 15996
* 10822 20
= 16004 0
* 145 2306
= 16006 0
* 3902 145
* 2311 0
* 20 477
= 16009 16010
spec 12041 130 12042
spec 16011 145 16012
= 15993 4170
spec 15883 8 15884
refl 15925
law 16016
subst 16014 166 3902 16015 16017
= 0 15993
* 145 73
= 15991 16020
spec 15906 8 15907
spec 16021 145 16022
subst 16019 15925 15920 16023 16017
subst 16007 15925 16008 16018 16024
subst 16007 16008 16002 16013 16025
* 145 10901
= 16027 477
spec 15998 8 15999
refl 15935
law 16030
subst 16028 475 10779 16029 16031
* 10822 0
* 145 598
= 16033 16034
spec 15906 145 15907
spec 16035 8 16036
subst 16005 15935 15920 16032 16037
subst 16005 15920 16002 16026 16038
= 15996 4834
spec 15998 130 15999
refl 15867
law 16042
subst 16040 530 10782 16041 16043
subst 15997 15917 16002 16039 16044
subst 16003 15867 16002 16045 16043
subst 15994 16008 16002 16013 16018
subst 15994 16002 15867 16046 16047
subst 15994 15867 2311 16001 16048
subst 15992 145 211 2813 16049
mp 15976 15990 16050
mp 15974 2813 16051
intro 16052
gen 16053
mp 15971 15973 16054
intro 16055
dne 16056
mp 468 15968 16057
intro 16058
mp 440 2813 16059
intro 16060
gen 16061
mp 2034 2813 16062
intro 16063
dne 16064
intro 16065
intro 16066
gen 16067
gen 16068
gen 16069
mp 2040 15967 16070
intro 16071
= 525 3051
imp 16073 92
all 16074
imp 16075 92
imp 16076 2008
all 16077
all 16078
all 16079
imp 16080 92
imp 2616 16081
imp 16082 92
imp 16083 92
imp 1561 16084
imp 16085 92
imp 16086 92
all 16087
imp 16088 92
imp 16089 92
all 16090
imp 16091 92
imp 16092 92
all 16093
imp 16094 92
imp 2027 16095
all 16096
imp 1690 1896
all 16098
all 16099
all 16100
imp 16101 92
imp 1671 16102
imp 16103 92
imp 16104 92
imp 1561 16105
imp 16106 92
imp 16107 92
all 16108
imp 16109 92
imp 16110 92
all 16111
imp 16112 92
imp 16113 92
all 16114
imp 16115 92
ind 2027
spec 16114 1 2813
spec 1971 0 2813
mp 1971 16118 16119
intro 16120
mp 16116 16117 16121
imp 1994 92
all 16123
imp 16124 92
imp 1978 92
all 16126
* 186 0
= 16128 130
imp 16129 92
all 16130
imp 16131 92
imp 16132 92
imp 16127 92
+ 0 9
= 0 16135
imp 16132 16136
= 0 0
imp 16133 16138
imp 16139 92
imp 16137 16140
imp 16141 92
spec 16126 0 2813
mp 16132 2813 2813
intro 16144
dne 16145
intro 16146
mp 16137 2813 16147
intro 6537
mp 16139 16148 16149
intro 16150
mp 16142 16143 16151
intro 16152
mp 16134 2813 16153
intro 16154
= 16135 16135
imp 16132 16156
= 16135 0
imp 16133 16158
imp 16159 92
imp 16157 16160
imp 16161 92
spec 16126 16135 2813
refl 16135
law 16164
intro 16165
mp 16157 2813 16166
mp 16159 16167 16147
intro 16168
mp 16162 16163 16169
intro 16170
mp 16134 2813 16171
intro 16172
mp 16133 16155 16173
intro 16174
dne 16175
= 525 4299
imp 16177 92
all 16178
imp 16179 92
imp 16180 3738
all 16181
all 16182
all 16183
imp 16184 92
imp 6605 16185
imp 16186 92
imp 16187 92
imp 1561 16188
imp 16189 92
imp 16190 92
all 16191
imp 16192 92
imp 16193 92
all 16194
imp 16195 92
imp 16196 92
all 16197
imp 16198 92
spec 16197 0 2813
imp 2114 3738
all 16201
all 16202
all 16203
imp 16204 92
imp 2936 16205
imp 16206 92
imp 16207 92
imp 1561 16208
imp 16209 92
imp 16210 92
all 16211
imp 16212 92
imp 16213 92
all 16214
imp 16215 92
= 513 504
imp 16217 92
all 16218
imp 16219 92
+ 20 264
= 0 16221
imp 16220 16222
imp 16220 92
imp 16224 364
imp 16225 92
imp 16223 16226
imp 16227 92
imp 16228 16196
imp 16216 16229
imp 3726 3811
all 16231
all 16232
all 16233
imp 16234 92
imp 3066 16235
imp 16236 92
imp 16237 92
imp 1561 16238
imp 16239 92
imp 16240 92
all 16241
imp 16242 92
imp 16243 92
all 16244
imp 16245 92
= 9475 761
imp 16247 92
all 16248
imp 16249 92
= 0 9877
imp 16250 16251
imp 16250 92
imp 16253 389
imp 16254 92
imp 16252 16255
imp 16256 92
= 525 4362
imp 16258 92
all 16259
imp 16260 92
imp 16261 3811
all 16262
all 16263
all 16264
imp 16265 92
imp 6758 16266
imp 16267 92
imp 16268 92
imp 1561 16269
imp 16270 92
imp 16271 92
all 16272
imp 16273 92
imp 16274 92
all 16275
imp 16276 92
imp 16257 16277
imp 16246 16278
all 16279
imp 1785 3866
all 16281
all 16282
all 16283
imp 16284 92
imp 1780 16285
imp 16286 92
imp 16287 92
imp 1561 16288
imp 16289 92
imp 16290 92
all 16291
imp 16292 92
imp 16293 92
all 16294
imp 16295 92
imp 1894 16296
imp 3882 16297
all 16298
all 16299
spec 1999 130 2813
spec 16300 20 16301
spec 16280 8 16302
spec 16230 0 16303
mp 1611 16304 2813
mp 1978 16305 2813
mp 1994 16200 16306
intro 16307
mp 16199 2813 16308
intro 16309
gen 16310
mp 16127 16176 16311
intro 16312
dne 16313
mp 16125 2813 16314
intro 16315
gen 16316
mp 2026 2813 16317
intro 16318
dne 16319
intro 16320
gen 16321
mp 16097 16122 16322
gen 16323
mp 2029 16072 16324
intro 16325
imp 6731 16185
imp 16327 92
imp 16328 92
imp 1561 16329
imp 16330 92
imp 16331 92
all 16332
imp 16333 92
imp 16334 92
all 16335
imp 16336 92
= 2045 4312
imp 16338 92
all 16339
imp 16340 92
+ 4317 504
= 20 16342
imp 16343 92
all 16344
imp 16345 92
imp 16346 92
imp 16341 16347
imp 16348 92
imp 16349 16266
imp 16350 92
imp 16351 92
imp 1561 16352
imp 16353 92
imp 16354 92
all 16355
imp 16356 92
imp 16357 92
all 16358
imp 16359 92
= 10 1018
imp 16361 92
all 16362
imp 16363 92
* 0 1018
+ 16365 8
= 761 16366
imp 16367 92
all 16368
imp 16369 92
imp 16370 92
imp 16364 16371
imp 16372 92
imp 16373 970
imp 4303 16374
all 16375
all 16376
imp 16377 92
imp 16349 16378
imp 16379 92
imp 16380 92
all 16381
imp 16382 92
imp 16383 92
all 16384
imp 1152 970
imp 4366 16386
all 16387
all 16388
imp 16389 92
imp 4409 16390
imp 16391 92
imp 16392 92
all 16393
imp 16394 92
imp 16395 92
all 16396
imp 16397 92
= 1321 1290
imp 16399 92
all 16400
imp 16401 92
imp 16402 92
imp 1287 16403
imp 16404 92
imp 16405 970
imp 1281 16406
all 16407
all 16408
imp 16409 92
imp 1277 16410
imp 16411 92
imp 16412 92
all 16413
imp 16414 92
imp 16415 92
all 16416
imp 16417 92
all 16418
all 16419
spec 1313 8 2813
spec 16420 0 16421
spec 1311 502 16422
spec 16398 20 16423
= 2753 4372
imp 16425 92
all 16426
imp 16427 92
+ 4377 761
= 20 16429
imp 16430 92
all 16431
imp 16432 92
imp 16433 92
imp 16428 16434
imp 16435 92
= 525 4425
imp 16437 92
all 16438
imp 16439 92
imp 16440 3866
all 16441
all 16442
all 16443
imp 16444 92
imp 16436 16445
imp 16446 92
imp 16447 92
imp 1561 16448
imp 16449 92
imp 16450 92
all 16451
imp 16452 92
imp 16453 92
all 16454
imp 16455 92
= 4029 4435
imp 16457 92
all 16458
imp 16459 92
+ 4440 1143
= 20 16461
imp 16462 92
all 16463
imp 16464 92
imp 16465 92
imp 16460 16466
imp 16467 92
= 525 5917
imp 16469 92
all 16470
imp 16471 92
imp 16472 8090
all 16473
all 16474
all 16475
imp 16476 92
imp 16468 16477
imp 16478 92
imp 16479 92
imp 1561 16480
imp 16481 92
imp 16482 92
all 16483
imp 16484 92
imp 16485 92
all 16486
imp 16487 92
= 130 1554
imp 16489 92
all 16490
imp 16491 92
imp 16492 92
imp 1553 16493
imp 16494 92
= 130 16429
imp 16496 92
all 16497
imp 16498 92
imp 16499 92
imp 16428 16500
imp 16501 92
= 761 1095
imp 16503 92
all 16504
imp 16505 92
imp 16506 92
imp 1093 16507
imp 16508 92
= 761 1574
imp 16510 92
all 16511
imp 16512 92
imp 16513 92
imp 1572 16514
imp 16515 92
imp 16516 3864
imp 16509 16517
imp 16440 16518
all 16519
all 16520
all 16521
imp 16522 92
imp 16502 16523
imp 16524 92
imp 16525 92
imp 16495 16526
imp 16527 92
imp 16528 92
all 16529
imp 16530 92
spec 16486 8 2813
spec 16529 0 2813
= 252 3051
imp 16534 92
all 16535
imp 16536 92
= 252 1781
imp 16538 92
all 16539
imp 16540 92
= 10 7190
imp 16542 92
all 16543
imp 16544 92
+ 7195 8
= 130 16546
imp 16547 92
all 16548
imp 16549 92
imp 16550 92
imp 16545 16551
imp 16552 92
imp 9212 16553
imp 16541 16554
spec 16376 1 2813
spec 16555 1 16556
spec 262 761 2813
mp 16537 16557 16558
mp 9185 16559 2813
mp 1561 2813 16560
mp 16349 2813 2813
= 20 1321
imp 16563 92
= 10 9115
imp 16565 92
all 16566
imp 16567 92
+ 9120 8
= 1143 16569
imp 16570 92
all 16571
imp 16572 92
imp 16573 92
imp 16568 16574
imp 16575 92
= 503 3795
imp 16577 92
all 16578
imp 16579 92
= 525 9408
imp 16581 92
all 16582
imp 16583 92
+ 9413 130
= 1288 16585
imp 16586 92
all 16587
imp 16588 92
imp 16589 92
imp 16584 16590
imp 16591 92
= 10 12535
imp 16593 92
all 16594
imp 16595 92
+ 12540 8
= 1288 16597
imp 16598 92
all 16599
imp 16600 92
imp 16601 92
imp 16596 16602
imp 16603 92
= 513 3854
imp 16605 92
all 16606
imp 16607 92
imp 16608 16222
imp 16608 92
imp 16610 364
imp 16611 92
imp 16609 16612
imp 16613 92
imp 16604 16614
imp 16592 16615
imp 16580 16616
= 10 9884
imp 16618 92
all 16619
imp 16620 92
+ 9889 8
= 1321 16622
imp 16623 92
all 16624
imp 16625 92
imp 16626 92
imp 16621 16627
imp 16628 92
imp 9491 16251
imp 9491 92
imp 16631 389
imp 16632 92
imp 16630 16633
imp 16634 92
imp 16629 16635
imp 9761 16636
imp 9519 16637
all 16638
= 269 5213
imp 16640 92
all 16641
imp 16642 92
imp 16643 1587
imp 16643 92
imp 16645 389
imp 16646 92
imp 16644 16647
imp 16648 92
imp 9668 16649
imp 9653 16650
imp 8078 16651
all 16652
all 16653
spec 16654 20 2813
spec 16639 8 16655
spec 16617 0 16656
mp 3726 16657 2813
imp 5921 1331
all 16659
all 16660
= 187 12422
imp 16662 92
all 16663
imp 16664 92
imp 13145 1297
imp 16665 16666
all 16667
all 16668
= 503 4425
imp 16670 92
all 16671
imp 16672 92
* 502 504
s 16674
= 10 16675
imp 16676 92
all 16677
imp 16678 92
* 0 16675
+ 16680 8
= 761 16681
imp 16682 92
all 16683
imp 16684 92
imp 16685 92
imp 16679 16686
imp 16687 92
imp 16688 9421
imp 16673 16689
imp 16669 16690
s 5213
= 187 16692
imp 16693 92
all 16694
imp 16695 92
imp 13096 1330
imp 16696 16697
all 16698
all 16699
imp 1152 1330
imp 5921 16701
imp 16700 16702
all 16703
imp 13050 13145
imp 735 16705
all 16706
all 16707
imp 1297 13145
imp 669 16709
imp 16708 16710
all 16711
all 16712
* 186 3854
s 16714
= 10 16715
imp 16716 92
all 16717
imp 16718 92
* 0 16715
+ 16720 8
= 4137 16721
imp 16722 92
all 16723
imp 16724 92
imp 16725 92
imp 16719 16726
imp 16727 92
= 3795 1145
imp 16729 92
all 16730
imp 16731 92
imp 16732 92
imp 1142 16733
imp 16734 92
imp 16728 16735
imp 735 16736
all 16737
all 16738
= 1321 1242
imp 16740 92
all 16741
imp 16742 92
imp 16743 92
imp 1240 16744
imp 16745 92
imp 16746 13096
imp 669 16747
imp 16739 16748
all 16749
all 16750
all 16751
* 186 4137
s 16753
= 10 16754
imp 16755 92
all 16756
imp 16757 92
* 0 16754
+ 16759 8
= 5213 16760
imp 16761 92
all 16762
imp 16763 92
imp 16764 92
imp 16758 16765
imp 16766 92
imp 16767 1152
imp 735 16768
all 16769
all 16770
imp 1341 13050
imp 669 16772
imp 16771 16773
all 16774
all 16775
all 16776
all 16777
= 5358 1323
imp 16779 92
all 16780
imp 16781 92
imp 16782 92
imp 1320 16783
imp 16784 92
imp 16785 1152
imp 735 16786
all 16787
all 16788
= 4137 1145
imp 16790 92
all 16791
imp 16792 92
imp 16793 92
imp 1142 16794
imp 16795 92
imp 1341 16796
imp 669 16797
imp 16789 16798
all 16799
all 16800
all 16801
all 16802
all 16803
spec 1350 761 2813
spec 16804 504 16805
spec 16778 145 16806
spec 16752 130 16807
spec 16713 4299 16808
spec 16704 20 16809
spec 16691 8 16810
mp 16661 16811 2813
imp 15163 7302
imp 16580 16813
= 2045 20
imp 16815 92
all 16816
imp 16817 92
= 2045 8
imp 16819 92
all 16820
imp 16821 92
imp 126 16822
imp 16818 16823
all 16824
spec 143 186 2813
spec 16825 1321 16826
spec 16814 4299 16827
mp 3726 16828 2813
spec 120 1321 2813
mp 15149 16829 16830
mp 16261 16812 16831
mp 1102 16832 2813
mp 9109 16658 16833
+ 1566 0
= 16835 4362
imp 16836 92
all 16837
imp 16838 92
+ 1414 0
= 16840 4425
imp 16841 92
all 16842
imp 16843 92
* 1414 504
s 16845
= 10 16846
imp 16847 92
all 16848
imp 16849 92
* 0 16846
+ 16851 8
= 761 16852
imp 16853 92
all 16854
imp 16855 92
imp 16856 92
imp 16850 16857
imp 16858 92
imp 16859 16604
imp 16844 16860
imp 16669 16861
spec 16704 186 16809
spec 16862 0 16863
mp 16661 16864 2813
= 16840 9
imp 16866 92
all 16867
imp 16868 92
imp 7302 16869
spec 193 186 2813
spec 16870 1321 16871
mp 3726 16872 2813
mp 16839 16865 16873
mp 1581 16874 2813
mp 16576 16834 16875
intro 16876
imp 12628 92
imp 16878 7302
imp 1234 16879
spec 228 20 2813
spec 16880 1321 16881
= 503 9
imp 16883 92
all 16884
imp 16885 92
imp 16886 1234
spec 250 20 2813
spec 16887 1321 16888
mp 16261 16889 2813
mp 9094 16882 16890
mp 16564 16891 2813
mp 3726 16877 16892
mp 3809 2813 16893
intro 16894
* 4362 145
s 16896
= 187 16897
imp 16898 92
all 16899
imp 16900 92
* 0 16897
+ 16902 20
= 504 16903
imp 16904 92
all 16905
imp 16906 92
imp 16907 92
imp 16901 16908
imp 16909 92
= 61 3854
imp 16911 92
all 16912
imp 16913 92
= 8 8552
imp 16914 16915
imp 16914 92
imp 16917 2244
imp 16918 92
imp 16916 16919
imp 16920 92
subst 344 20 1321 2813 6857
= 14029 3854
imp 16923 92
all 16924
imp 16925 92
+ 20 4362
= 0 16927
imp 16926 16928
imp 16926 92
imp 16930 364
imp 16931 92
imp 16929 16932
imp 16933 92
* 5925 145
s 16935
= 10 16936
imp 16937 92
all 16938
imp 16939 92
* 0 16936
+ 16941 8
= 504 16942
imp 16943 92
all 16944
imp 16945 92
imp 16946 92
imp 16940 16947
imp 16948 92
= 4176 16936
imp 16950 92
all 16951
imp 16952 92
+ 16941 1288
= 504 16954
imp 16955 92
all 16956
imp 16957 92
imp 16958 92
imp 16953 16959
imp 16960 92
* 14013 504
s 16962
= 5698 16963
imp 16964 92
all 16965
imp 16966 92
* 0 16963
+ 16968 1321
= 761 16969
imp 16970 92
all 16971
imp 16972 92
imp 16973 92
imp 16967 16974
imp 16975 92
= 10 16963
imp 16977 92
all 16978
imp 16979 92
+ 16968 8
= 761 16981
imp 16982 92
all 16983
imp 16984 92
imp 16985 92
imp 16980 16986
imp 16987 92
imp 16988 13240
imp 16976 16989
s 5917
* 16991 761
s 16992
= 187 16993
imp 16994 92
all 16995
imp 16996 92
* 0 16993
+ 16998 20
= 1143 16999
imp 17000 92
all 17001
imp 17002 92
imp 17003 92
imp 16997 17004
imp 17005 92
= 10 16993
imp 17007 92
all 17008
imp 17009 92
+ 16998 8
= 1143 17011
imp 17012 92
all 17013
imp 17014 92
imp 17015 92
imp 17010 17016
imp 17017 92
imp 17018 122
imp 17006 17019
all 17020
spec 12679 4299 12700
spec 17021 1143 17022
spec 16990 0 17023
mp 16961 17024 2813
s 9
* 17026 504
s 17027
= 187 17028
imp 17029 92
all 17030
imp 17031 92
* 0 17028
+ 17033 20
= 761 17034
imp 17035 92
all 17036
imp 17037 92
imp 17038 92
imp 17032 17039
imp 17040 92
subst 17041 20 1321 2813 2813
mp 16949 17025 17042
+ 0 4362
= 1288 17044
imp 16926 17045
imp 16930 13240
imp 17047 92
imp 17046 17048
imp 17049 92
= 5698 16897
imp 17051 92
all 17052
imp 17053 92
+ 16902 1321
= 504 17055
imp 17056 92
all 17057
imp 17058 92
imp 17059 92
imp 17054 17060
imp 17061 92
* 4425 504
s 17063
= 5750 17064
imp 17065 92
all 17066
imp 17067 92
* 0 17064
+ 17069 2716
= 761 17070
imp 17071 92
all 17072
imp 17073 92
imp 17074 92
imp 17068 17075
imp 17076 92
= 10 17064
imp 17078 92
all 17079
imp 17080 92
+ 17069 8
= 761 17082
imp 17083 92
all 17084
imp 17085 92
imp 17086 92
imp 17081 17087
imp 17088 92
= 1321 0
imp 17089 17090
imp 17077 17091
* 5917 761
s 17093
= 187 17094
imp 17095 92
all 17096
imp 17097 92
* 0 17094
+ 17099 20
= 1143 17100
imp 17101 92
all 17102
imp 17103 92
imp 17104 92
imp 17098 17105
imp 17106 92
= 10 17094
imp 17108 92
all 17109
imp 17110 92
+ 17099 8
= 1143 17112
imp 17113 92
all 17114
imp 17115 92
imp 17116 92
imp 17111 17117
imp 17118 92
imp 17119 122
imp 17107 17120
all 17121
spec 12679 1321 12700
spec 17122 1288 17123
spec 17092 8 17124
* 4362 761
s 17126
= 5698 17127
imp 17128 92
all 17129
imp 17130 92
* 0 17127
+ 17132 1321
= 1143 17133
imp 17134 92
all 17135
imp 17136 92
imp 17137 92
imp 17131 17138
imp 17139 92
= 5750 4362
imp 17141 92
all 17142
imp 17143 92
= 12348 4425
imp 17145 92
all 17146
imp 17147 92
* 4425 1143
s 17149
= 10 17150
imp 17151 92
all 17152
imp 17153 92
* 0 17150
+ 17155 8
= 1288 17156
imp 17157 92
all 17158
imp 17159 92
imp 17160 92
imp 17154 17161
imp 17162 92
imp 17163 17089
imp 17148 17164
spec 16660 1321 2813
spec 17165 1288 17166
spec 110 4299 2813
mp 17144 17167 17168
mp 17140 17169 2813
mp 17062 17125 17170
mp 16910 17171 2813
subst 17050 1288 8 17172 2813
subst 16934 1143 0 17043 17173
subst 16921 1321 20 16922 17174
intro 17175
= 525 12705
imp 17177 92
all 17178
imp 17179 92
+ 12710 130
= 761 17181
imp 17182 92
all 17183
imp 17184 92
imp 17185 92
imp 17180 17186
imp 17187 92
subst 17188 20 1321 2813 2813
mp 16910 17176 17189
mp 3809 2813 17190
intro 17191
mp 16564 16895 17192
intro 17193
dne 17194
intro 17195
intro 17196
intro 17197
gen 17198
gen 17199
gen 17200
mp 16265 16562 17201
intro 17202
mp 16351 16561 17203
intro 17204
mp 16354 16533 17205
intro 17206
mp 16531 16532 17207
intro 17208
intro 17209
mp 16377 2813 2813
intro 17211
intro 17212
mp 16379 2813 17213
intro 17214
dne 17215
mp 16377 17210 17216
intro 17217
intro 16562
intro 17219
mp 16379 2813 17220
intro 17221
dne 17222
mp 16349 17218 17223
intro 17224
mp 16380 17225 2813
mp 16488 2813 17226
intro 17227
gen 17228
mp 16382 2813 17229
intro 17230
dne 17231
mp 16456 2813 17232
intro 17233
gen 17234
mp 16385 16424 17235
intro 17236
dne 17237
intro 17238
mp 1599 2813 2813
intro 17240
intro 17241
mp 1601 2813 17242
intro 17243
dne 17244
mp 1599 17239 17245
intro 17246
mp 1601 2813 10158
intro 17248
dne 17249
mp 1519 17247 17250
intro 17251
mp 1602 2813 2813
intro 17253
intro 17254
mp 1604 2813 17255
intro 17256
dne 17257
mp 1602 17252 17258
intro 17259
mp 1604 2813 10128
intro 17261
dne 17262
mp 1561 17260 17263
intro 17264
mp 1605 17265 2813
mp 16360 2813 17266
intro 17267
gen 17268
mp 1607 2813 17269
intro 17270
dne 17271
mp 16337 2813 17272
intro 17273
gen 17274
mp 1610 2813 17275
intro 17276
dne 17277
intro 17278
intro 17279
gen 17280
gen 17281
gen 17282
gen 17283
mp 2000 16326 17284
intro 17285
= 1 1554
imp 17287 92
all 17288
imp 17289 92
imp 17290 92
imp 1553 17291
imp 17292 92
= 1 1095
imp 17294 92
all 17295
imp 17296 92
imp 17297 92
imp 1093 17298
imp 17299 92
= 1 1574
imp 17301 92
all 17302
imp 17303 92
imp 17304 92
imp 1572 17305
imp 17306 92
= 269 504
imp 17308 92
all 17309
imp 17310 92
imp 17311 1587
imp 17311 92
imp 17313 389
imp 17314 92
imp 17312 17315
imp 17316 92
imp 17307 17317
imp 17300 17318
imp 1690 17319
all 17320
all 17321
all 17322
imp 17323 92
imp 17293 17324
imp 17325 92
imp 17326 92
imp 17293 17327
imp 17328 92
imp 17329 92
all 17330
imp 17331 92
spec 1969 1 2813
* 54 1
s 17334
= 252 17335
imp 17336 92
all 17337
imp 17338 92
* 0 17335
+ 17340 1
= 1 17341
imp 17342 92
all 17343
imp 17344 92
imp 17345 92
imp 17339 17346
imp 17347 92
* 264 1
s 17349
= 187 17350
imp 17351 92
all 17352
imp 17353 92
* 0 17350
+ 17355 20
= 1 17356
imp 17357 92
all 17358
imp 17359 92
imp 17360 92
imp 17354 17361
imp 17362 92
* 1566 1
s 17364
= 10 17365
imp 17366 92
all 17367
imp 17368 92
* 0 17365
+ 17370 8
= 1 17371
imp 17372 92
all 17373
imp 17374 92
imp 17375 92
imp 17369 17376
imp 17377 92
imp 17378 1978
imp 17363 17379
imp 1690 17380
all 17381
all 17382
all 17383
imp 17384 92
imp 17348 17385
imp 17386 92
imp 17387 92
imp 17348 17388
imp 17389 92
spec 17330 1 2813
= 3212 17335
spec 17337 1 2813
= 3212 0
= 0 17335
= 17335 211
mul0 54
law 17397
refl 17335
law 17399
subst 17396 17334 1 17398 17400
subst 17395 17335 54 17401 17400
subst 17394 54 17335 17402 3216
mp 17392 17393 17403
intro 17404
mp 17339 2813 17405
* 1 17335
+ 17407 1
= 1 17408
spec 17343 1 2813
= 0 17408
= 17408 0
= 17408 2
= 17407 0
* 1 54
spec 52 54 2813
= 17407 51
refl 17407
law 17418
subst 17417 17335 54 17401 17419
subst 17414 17415 1 17416 17420
refl 17408
law 17422
subst 17413 17407 1 17421 17423
subst 17412 6981 1 6986 17424
subst 17411 17408 1 17425 17423
mp 17409 17410 17426
intro 17427
mp 17345 17406 17428
intro 17429
mp 17348 2813 17430
= 525 130
imp 17432 92
all 17433
imp 17434 92
spec 199 20 2813
= 503 1
imp 17437 92
all 17438
imp 17439 92
imp 115 7302
imp 17440 17441
spec 16825 1 16826
spec 17442 20 17443
mp 1690 17444 2813
mp 11191 17445 11193
mp 17435 17436 17446
intro 17447
dne 17448
intro 17449
intro 17450
intro 17451
gen 17452
gen 17453
gen 17454
mp 17384 17431 17455
intro 17456
mp 17387 17431 17457
intro 17458
mp 17390 17391 17459
intro 17460
mp 17332 17333 17461
intro 17462
gen 17463
mp 1972 17286 17464
intro 17465
imp 2628 92
all 17467
imp 17468 92
imp 1945 17469
all 17470
imp 1683 92
all 17472
imp 17473 92
ind 1945
spec 17472 54 2813
spec 1480 0 2813
mp 1480 17476 17477
intro 17478
mp 17474 17475 17479
imp 6481 92
all 17481
imp 17482 92
spec 17481 4834 2813
s 5563
+ 17485 0
= 17486 1767
imp 17487 92
all 17488
imp 17489 92
+ 1772 5563
= 20 17491
imp 17492 92
all 17493
imp 17494 92
imp 17495 92
imp 17490 17496
imp 17497 92
imp 17498 92
imp 6458 17499
imp 17500 92
imp 17501 92
imp 1367 17502
imp 17503 92
imp 17504 92
all 17505
imp 17506 92
imp 17507 92
all 17508
imp 17509 92
imp 2659 17510
imp 1281 6562
all 17512
all 17513
imp 17514 1391
imp 17515 92
imp 17516 92
imp 1367 17517
imp 17518 92
imp 17519 92
all 17520
imp 17521 92
imp 17522 92
all 17523
imp 17524 92
s 4770
+ 17526 0
= 17527 1416
imp 17528 92
all 17529
imp 17530 92
+ 1421 4770
= 20 17532
imp 17533 92
all 17534
imp 17535 92
imp 17536 92
imp 17531 17537
imp 17538 92
imp 17539 92
imp 7023 17540
imp 17541 92
imp 17542 92
imp 1367 17543
imp 17544 92
imp 17545 92
all 17546
imp 17547 92
imp 17548 92
all 17549
imp 17550 92
imp 17525 17551
all 17552
spec 1444 20 2813
spec 17553 8 17554
spec 17511 0 17555
mp 1402 17556 2813
mp 1441 17484 17557
intro 17558
mp 17483 2813 17559
intro 17560
gen 17561
mp 1944 2813 17562
intro 17563
dne 17564
intro 17565
gen 17566
mp 17471 17480 17567
gen 17568
mp 1947 17466 17569
intro 17570
imp 1623 2498
imp 17572 92
imp 17573 92
imp 1561 17574
imp 17575 92
imp 17576 92
all 17577
imp 17578 92
imp 17579 92
all 17580
imp 17581 92
imp 17582 92
all 17583
imp 1811 1736
all 17585
all 17586
all 17587
imp 17588 92
imp 1277 17589
imp 17590 92
imp 17591 92
imp 1561 17592
imp 17593 92
imp 17594 92
all 17595
imp 17596 92
imp 17597 92
all 17598
imp 17599 92
imp 17600 92
all 17601
imp 17602 92
spec 1845 8 2813
spec 17603 8 17604
imp 1565 2008
all 17606
all 17607
all 17608
imp 17609 92
imp 1519 17610
imp 17611 92
imp 17612 92
imp 1561 17613
imp 17614 92
imp 17615 92
all 17616
imp 17617 92
imp 17618 92
all 17619
imp 17620 92
= 130 891
imp 17622 92
all 17623
imp 17624 92
imp 2596 546
imp 3711 17626
imp 1866 17627
imp 3978 122
imp 3754 17629
imp 3952 17630
all 17631
= 761 891
imp 17633 92
all 17634
imp 17635 92
imp 1565 3811
all 17637
all 17638
all 17639
imp 17640 92
imp 1519 17641
imp 17642 92
imp 17643 92
imp 1561 17644
imp 17645 92
imp 17646 92
all 17647
imp 17648 92
imp 17649 92
all 17650
imp 17651 92
imp 17652 8317
imp 17636 17653
all 17654
all 17655
spec 1883 20 2813
spec 17656 20 17657
spec 17632 8 17658
spec 17628 0 17659
mp 17625 17660 2813
mp 17621 17661 2813
mp 17582 17662 2813
subst 364 8 0 17663 3621
subst 2596 0 8 17664 2813
mp 2509 2813 17665
intro 17666
gen 17667
mp 17584 17605 17668
intro 17669
dne 17670
intro 17671
intro 17672
gen 17673
gen 17674
mp 1942 17571 17675
intro 17676
mp 9491 2813 9738
intro 17678
mp 9494 9698 17679
subst 344 20 0 17680 6857
subst 546 0 20 17681 9875
imp 9491 9878
imp 16631 545
imp 17684 92
imp 17683 17685
imp 9558 9920
imp 9558 92
imp 17688 364
imp 17689 92
imp 17687 17690
imp 17691 92
imp 9912 17692
imp 9785 17693
imp 9523 17694
imp 9615 9624
imp 9615 92
imp 17697 389
imp 17698 92
imp 17696 17699
imp 17700 92
imp 9944 17701
imp 9819 17702
imp 9580 17703
all 17704
imp 9673 1587
imp 9673 92
imp 17707 389
imp 17708 92
imp 17706 17709
imp 17710 92
imp 9991 17711
imp 9976 17712
imp 9638 17713
all 17714
all 17715
spec 17716 145 2813
spec 17705 8 17717
spec 17695 130 17718
mp 9519 17719 2813
mp 9761 17720 2813
mp 9897 17721 2813
mp 17684 2813 2813
intro 17723
intro 17724
mp 17686 17722 17725
intro 17726
dne 17727
mp 16631 17728 2813
subst 4422 8 20 17682 17729
mp 6848 2813 17730
intro 17731
= 4137 891
imp 17733 92
all 17734
imp 17735 92
= 9554 8
imp 17737 92
all 17738
imp 17739 92
imp 17740 9562
imp 895 17741
spec 1861 502 2813
spec 17742 3854 17743
mp 17736 17744 2813
mp 9491 17745 2813
mp 9483 9733 17746
intro 17747
mp 9493 10032 17748
subst 344 20 9495 17749 6857
subst 10026 9495 20 17750 10059
mp 17683 2813 2813
intro 17752
intro 17753
mp 17686 17722 17754
intro 17755
dne 17756
mp 9491 17757 2813
subst 4422 9877 20 17751 17758
mp 6848 2813 17759
intro 17760
mp 16631 17732 17761
intro 17762
dne 17763
mp 6848 2813 17764
intro 17765
gen 17766
mp 9457 9474 17767
intro 17768
dne 17769
mp 40 2813 17770
intro 17771
gen 17772
mp 9423 9440 17773
intro 17774
dne 17775
intro 17776
intro 17777
intro 17778
gen 17779
gen 17780
intro 17781
gen 17782
mp 9135 9406 17783
spec 9113 761 17784
spec 9090 504 17785
spec 9051 145 17786
mp 9013 17787 10097
mp 9009 17788 2813
mp 7843 17789 2813
intro 17790
mp 8981 17791 10107
intro 17792
mp 7843 17793 10115
intro 17794
mp 8984 17795 10123
intro 17796
mp 1561 17797 10131
intro 17798
mp 8987 17799 2813
mp 8994 2813 17800
intro 17801
gen 17802
mp 8989 2813 17803
intro 17804
dne 17805
mp 8993 2813 17806
intro 17807
gen 17808
mp 8992 2813 17809
intro 17810
dne 17811
intro 17812
mp 1599 17813 17245
intro 17814
mp 1519 17815 17250
intro 17816
mp 1602 17817 17258
intro 17818
mp 1561 17819 17263
intro 17820
mp 1605 17821 2813
mp 6848 2813 17822
intro 17823
gen 17824
mp 1607 2813 17825
intro 17826
dne 17827
mp 40 2813 17828
intro 17829
gen 17830
mp 1610 2813 17831
intro 17832
dne 17833
intro 17834
intro 17835
intro 17836
gen 17837
gen 17838
gen 17839
gen 17840
mp 1884 17677 17841
intro 17842
= 20 417
imp 17844 92
all 17845
imp 17846 92
imp 17847 92
imp 17848 1858
imp 1858 17848
imp 17850 92
imp 17849 17851
spec 900 8 2813
mp 17849 2813 2813
intro 17854
intro 17855
mp 17852 17853 17856
intro 17857
dne 17858
spec 1848 0 2813
mp 895 17860 2813
= 399 20
imp 17862 92
all 17863
imp 17864 92
= 399 130
imp 17866 92
all 17867
imp 17868 92
imp 448 425
imp 17869 17870
imp 471 425
imp 17865 17872
all 17873
spec 1853 387 2813
spec 17874 8 17875
spec 17871 0 17876
imp 17847 17865
imp 17865 17847
imp 17879 92
imp 17878 17880
spec 430 8 2813
mp 17878 2813 2813
intro 17883
intro 17884
mp 17881 17882 17885
intro 17886
dne 17887
mp 17847 17888 2813
mp 17865 17877 17889
mp 471 17890 2813
mp 425 17861 17891
intro 17892
mp 17848 17859 17893
intro 17894
intro 17895
gen 17896
gen 17897
mp 1862 17843 17898
intro 17899
= 477 20
imp 17901 92
all 17902
imp 17903 92
= 598 130
imp 17905 92
all 17906
imp 17907 92
= 11973 20
spec 17906 62 2813
* 504 72
= 17911 0
* 10901 8
= 17913 0
= 17913 67
refl 10956
law 17916
subst 17915 475 130 2813 17917
subst 17914 346 20 2813 17918
= 0 17913
* 504 73
= 10902 17921
* 762 0
* 761 62
= 17923 17924
all 17925
spec 89 145 2813
spec 17926 8 17927
spec 17922 0 17928
subst 17920 10956 11973 17929 17917
subst 17912 10956 20 17919 17930
mp 17909 17910 17931
intro 17932
mp 17908 2813 17933
intro 17934
gen 17935
mp 439 2813 17936
intro 17937
dne 17938
mp 17904 2813 17939
intro 17940
gen 17941
mp 439 2813 17942
intro 17943
dne 17944
intro 17945
intro 17946
gen 17947
gen 17948
gen 17949
mp 1854 17900 17950
intro 17951
mp 897 2813 2813
intro 17953
intro 17954
mp 899 10303 17955
intro 17956
dne 17957
mp 895 17958 2813
mp 427 2813 2813
intro 17960
intro 17961
mp 429 10351 17962
intro 17963
dne 17964
mp 425 17965 2813
mp 421 17959 17966
intro 17967
intro 17968
gen 17969
mp 1849 17952 17970
intro 17971
imp 16076 1825
all 17973
all 17974
all 17975
imp 17976 92
imp 2616 17977
imp 17978 92
imp 17979 92
imp 1561 17980
imp 17981 92
imp 17982 92
all 17983
imp 17984 92
imp 17985 92
all 17986
imp 17987 92
imp 17988 92
all 17989
imp 17990 92
imp 1844 17991
all 17992
imp 1690 1922
all 17994
all 17995
all 17996
imp 17997 92
imp 1671 17998
imp 17999 92
imp 18000 92
imp 1561 18001
imp 18002 92
imp 18003 92
all 18004
imp 18005 92
imp 18006 92
all 18007
imp 18008 92
imp 18009 92
all 18010
imp 18011 92
ind 1844
spec 18010 1 2813
spec 1725 0 2813
mp 1725 18014 18015
intro 18016
mp 18012 18013 18017
imp 1801 92
all 18019
imp 18020 92
imp 1764 92
all 18022
= 186 891
imp 18024 92
all 18025
imp 18026 92
imp 18027 92
imp 16132 18028
imp 18029 92
imp 18030 92
imp 18023 92
imp 18030 16136
imp 18031 16138
imp 18034 92
imp 18033 18035
imp 18036 92
spec 18022 0 2813
mp 18030 2813 2813
intro 18039
dne 18040
intro 18041
mp 18033 2813 18042
mp 18034 18043 16149
intro 18044
mp 18037 18038 18045
intro 18046
mp 18032 2813 18047
intro 18048
imp 18030 16156
imp 18031 16158
imp 18051 92
imp 18050 18052
imp 18053 92
spec 18022 16135 2813
mp 18050 2813 16166
mp 18051 18056 18042
intro 18057
mp 18054 18055 18058
intro 18059
mp 18032 2813 18060
intro 18061
mp 18031 18049 18062
intro 18063
dne 18064
imp 16180 3962
all 18066
all 18067
all 18068
imp 18069 92
imp 6605 18070
imp 18071 92
imp 18072 92
imp 1561 18073
imp 18074 92
imp 18075 92
all 18076
imp 18077 92
imp 18078 92
all 18079
imp 18080 92
imp 18081 92
all 18082
imp 18083 92
spec 18082 0 2813
imp 2114 3962
all 18086
all 18087
all 18088
imp 18089 92
imp 2936 18090
imp 18091 92
imp 18092 92
imp 1561 18093
imp 18094 92
imp 18095 92
all 18096
imp 18097 92
imp 18098 92
all 18099
imp 18100 92
= 502 891
imp 18102 92
all 18103
imp 18104 92
imp 18105 92
imp 16220 18106
imp 18107 92
imp 18108 16222
imp 18108 92
imp 18110 364
imp 18111 92
imp 18109 18112
imp 18113 92
imp 18114 18081
imp 18101 18115
imp 3066 8982
imp 18117 92
imp 18118 92
imp 1561 18119
imp 18120 92
imp 18121 92
all 18122
imp 18123 92
imp 18124 92
all 18125
imp 18126 92
imp 16250 9484
imp 18128 92
imp 18129 16251
imp 18129 92
imp 18131 389
imp 18132 92
imp 18130 18133
imp 18134 92
imp 16261 7681
all 18136
all 18137
all 18138
imp 18139 92
imp 6758 18140
imp 18141 92
imp 18142 92
imp 1561 18143
imp 18144 92
imp 18145 92
all 18146
imp 18147 92
imp 18148 92
all 18149
imp 18150 92
imp 18135 18151
imp 18127 18152
all 18153
imp 1565 7751
all 18155
all 18156
all 18157
imp 18158 92
imp 1519 18159
imp 18160 92
imp 18161 92
imp 1561 18162
imp 18163 92
imp 18164 92
all 18165
imp 18166 92
imp 18167 92
all 18168
imp 18169 92
imp 1785 7751
all 18171
all 18172
all 18173
imp 18174 92
imp 1780 18175
imp 18176 92
imp 18177 92
imp 1561 18178
imp 18179 92
imp 18180 92
all 18181
imp 18182 92
imp 18183 92
all 18184
imp 18185 92
imp 1920 18186
imp 18170 18187
all 18188
all 18189
spec 1806 130 2813
spec 18190 20 18191
spec 18154 8 18192
spec 18116 0 18193
mp 1752 18194 2813
mp 1764 18195 2813
mp 1801 18085 18196
intro 18197
mp 18084 2813 18198
intro 18199
gen 18200
mp 18023 18065 18201
intro 18202
dne 18203
mp 18021 2813 18204
intro 18205
gen 18206
mp 1843 2813 18207
intro 18208
dne 18209
intro 18210
gen 18211
mp 17993 18018 18212
gen 18213
mp 1846 17972 18214
intro 18215
imp 6731 18070
imp 18217 92
imp 18218 92
imp 1561 18219
imp 18220 92
imp 18221 92
all 18222
imp 18223 92
imp 18224 92
all 18225
imp 18226 92
imp 16349 18140
imp 18228 92
imp 18229 92
imp 1561 18230
imp 18231 92
imp 18232 92
all 18233
imp 18234 92
imp 18235 92
all 18236
imp 18237 92
imp 16440 7751
all 18239
all 18240
all 18241
imp 18242 92
imp 16436 18243
imp 18244 92
imp 18245 92
imp 1561 18246
imp 18247 92
imp 18248 92
all 18249
imp 18250 92
imp 18251 92
all 18252
imp 18253 92
imp 8082 1699
imp 18255 92
imp 18256 1587
imp 18256 92
imp 18258 389
imp 18259 92
imp 18257 18260
imp 18261 92
imp 1581 18262
imp 1102 18263
imp 16472 18264
all 18265
all 18266
all 18267
imp 18268 92
imp 16468 18269
imp 18270 92
imp 18271 92
imp 1561 18272
imp 18273 92
imp 18274 92
all 18275
imp 18276 92
imp 18277 92
all 18278
imp 18279 92
imp 16516 7749
imp 16509 18281
imp 16440 18282
all 18283
all 18284
all 18285
imp 18286 92
imp 16502 18287
imp 18288 92
imp 18289 92
imp 16495 18290
imp 18291 92
imp 18292 92
all 18293
imp 18294 92
spec 18278 8 2813
spec 18293 0 2813
imp 16608 18106
imp 18298 92
imp 18299 16222
imp 18299 92
imp 18301 364
imp 18302 92
imp 18300 18303
imp 18304 92
imp 16604 18305
imp 16592 18306
imp 16580 18307
imp 9493 16251
imp 9494 389
imp 18310 92
imp 18309 18311
imp 18312 92
imp 16629 18313
imp 9761 18314
imp 9519 18315
all 18316
imp 16643 1699
imp 18318 92
imp 18319 1587
imp 18319 92
imp 18321 389
imp 18322 92
imp 18320 18323
imp 18324 92
imp 9668 18325
imp 9653 18326
imp 8078 18327
all 18328
all 18329
spec 18330 20 2813
spec 18317 8 18331
spec 18308 0 18332
mp 3726 18333 2813
mp 9109 18334 16833
mp 16576 18335 16875
intro 18336
mp 3726 18337 16892
mp 7679 2813 18338
intro 18339
= 9 891
imp 18341 92
all 18342
imp 18343 92
imp 18344 92
imp 16914 18345
imp 18346 92
imp 18347 16915
imp 18347 92
imp 18349 2244
imp 18350 92
imp 18348 18351
imp 18352 92
= 4425 891
imp 18354 92
all 18355
imp 18356 92
imp 18357 92
imp 16926 18358
imp 18359 92
imp 18360 16928
imp 18360 92
imp 18362 364
imp 18363 92
imp 18361 18364
imp 18365 92
imp 18360 17045
imp 18362 13240
imp 18368 92
imp 18367 18369
imp 18370 92
subst 18371 1288 8 17172 2813
subst 18366 1143 0 17043 18372
subst 18353 1321 20 16922 18373
intro 18374
mp 16910 18375 17189
mp 7679 2813 18376
intro 18377
mp 16564 18340 18378
intro 18379
dne 18380
intro 18381
intro 18382
intro 18383
gen 18384
gen 18385
gen 18386
mp 18139 16562 18387
intro 18388
mp 18229 16561 18389
intro 18390
mp 18232 18297 18391
intro 18392
mp 18295 18296 18393
intro 18394
intro 18395
mp 16377 18396 17216
intro 18397
mp 16349 18398 17223
intro 18399
mp 16380 18400 2813
mp 18280 2813 18401
intro 18402
gen 18403
mp 16382 2813 18404
intro 18405
dne 18406
mp 18254 2813 18407
intro 18408
gen 18409
mp 16385 16424 18410
intro 18411
dne 18412
intro 18413
mp 1740 2813 2813
intro 18415
intro 18416
mp 1742 2813 18417
intro 18418
dne 18419
mp 1740 18414 18420
intro 18421
mp 1742 2813 10158
intro 18423
dne 18424
mp 1519 18422 18425
intro 18426
mp 1743 2813 2813
intro 18428
intro 18429
mp 1745 2813 18430
intro 18431
dne 18432
mp 1743 18427 18433
intro 18434
mp 1745 2813 10128
intro 18436
dne 18437
mp 1561 18435 18438
intro 18439
mp 1746 18440 2813
mp 18238 2813 18441
intro 18442
gen 18443
mp 1748 2813 18444
intro 18445
dne 18446
mp 18227 2813 18447
intro 18448
gen 18449
mp 1751 2813 18450
intro 18451
dne 18452
intro 18453
intro 18454
gen 18455
gen 18456
gen 18457
gen 18458
mp 1807 18216 18459
intro 18460
imp 17311 1699
imp 18462 92
imp 18463 1587
imp 18463 92
imp 18465 389
imp 18466 92
imp 18464 18467
imp 18468 92
imp 17307 18469
imp 17300 18470
imp 1690 18471
all 18472
all 18473
all 18474
imp 18475 92
imp 17293 18476
imp 18477 92
imp 18478 92
imp 17293 18479
imp 18480 92
imp 18481 92
all 18482
imp 18483 92
spec 1723 1 2813
imp 17378 1764
imp 17363 18486
imp 1690 18487
all 18488
all 18489
all 18490
imp 18491 92
imp 17348 18492
imp 18493 92
imp 18494 92
imp 17348 18495
imp 18496 92
spec 18482 1 2813
mp 18491 17431 17455
intro 18499
mp 18494 17431 18500
intro 18501
mp 18497 18498 18502
intro 18503
mp 18484 18485 18504
intro 18505
gen 18506
mp 1726 18461 18507
intro 18508
= 8 54
= 20 54
= 503 7190
imp 18512 92
all 18513
imp 18514 92
+ 7195 145
= 130 18516
imp 18517 92
all 18518
imp 18519 92
imp 18520 92
imp 18515 18521
imp 18522 92
imp 16553 12628
imp 18523 18524
= 187 9154
imp 18526 92
all 18527
imp 18528 92
+ 9159 20
= 145 18530
imp 18531 92
all 18532
imp 18533 92
imp 18534 92
imp 18529 18535
imp 18536 92
imp 18537 9168
all 18538
= 761 1216
imp 18540 92
all 18541
imp 18542 92
imp 18543 92
imp 1215 18544
imp 18545 92
imp 18546 122
imp 16509 18547
all 18548
all 18549
all 18550
spec 1229 8 2813
spec 18551 0 18552
spec 1227 1 18553
spec 18539 20 18554
spec 18525 54 18555
mp 1671 18556 2813
mp 1367 18557 2813
intro 18558
mp 1671 2813 2813
intro 18560
intro 18561
mp 1673 2813 18562
intro 18563
dne 18564
mp 1671 18559 18565
intro 18566
mp 1659 2813 2813
intro 18568
intro 18569
mp 1673 2813 18570
intro 18571
dne 18572
mp 1659 18567 18573
intro 18574
mp 1674 2813 2813
intro 18576
intro 18577
mp 1676 2813 18578
intro 18579
dne 18580
mp 1674 18575 18581
intro 18582
mp 1676 2813 7537
intro 18584
dne 18585
mp 1367 18583 18586
intro 18587
mp 1677 18588 2813
mp 18511 2813 18589
intro 18590
gen 18591
mp 1679 2813 18592
intro 18593
dne 18594
mp 18510 2813 18595
intro 18596
gen 18597
mp 1682 2813 18598
intro 18599
dne 18600
intro 18601
gen 18602
gen 18603
mp 1686 18509 18604
intro 18605
imp 7843 16235
imp 18607 92
imp 18608 92
imp 1561 18609
imp 18610 92
imp 18611 92
all 18612
imp 18613 92
imp 18614 92
all 18615
imp 9491 9496
imp 16631 546
imp 18618 92
imp 18617 18619
imp 9558 9567
imp 17688 389
imp 18622 92
imp 18621 18623
imp 18624 92
imp 9553 18625
imp 9538 18626
imp 9523 18627
imp 9610 17701
imp 9595 18629
imp 9580 18630
all 18631
imp 9668 17711
imp 9653 18633
imp 9638 18634
all 18635
all 18636
spec 18637 145 2813
spec 18632 0 18638
spec 18628 20 18639
mp 9519 18640 2813
mp 9455 18641 2813
mp 9515 18642 2813
mp 18618 2813 2813
intro 18644
intro 18645
mp 18620 18643 18646
intro 18647
dne 18648
mp 16631 18649 2813
subst 344 20 0 18650 6857
subst 546 0 20 18651 9875
subst 4422 8 20 18652 17729
mp 6848 2813 18653
intro 18654
mp 18617 2813 2813
intro 18656
intro 18657
mp 18620 18643 18658
intro 18659
dne 18660
mp 9491 18661 2813
subst 344 20 9495 18662 6857
subst 10026 9495 20 18663 10059
subst 4422 9877 20 18664 17758
mp 6848 2813 18665
intro 18666
mp 16631 18655 18667
intro 18668
dne 18669
mp 6848 2813 18670
intro 18671
gen 18672
mp 9457 9474 18673
intro 18674
dne 18675
mp 40 2813 18676
intro 18677
gen 18678
mp 9423 9440 18679
intro 18680
dne 18681
intro 18682
intro 18683
intro 18684
gen 18685
gen 18686
intro 18687
gen 18688
mp 9135 9406 18689
spec 9113 761 18690
spec 9090 504 18691
spec 9051 145 18692
mp 9013 18693 10097
mp 9009 18694 2813
mp 7843 18695 2813
intro 18696
mp 16234 2813 2813
intro 18698
intro 18699
mp 18607 2813 18700
intro 18701
dne 18702
mp 16234 18697 18703
intro 18704
mp 18607 2813 10112
intro 18706
dne 18707
mp 7843 18705 18708
intro 18709
mp 18608 2813 2813
intro 18711
intro 18712
mp 18610 2813 18713
intro 18714
dne 18715
mp 18608 18710 18716
intro 18717
mp 18610 2813 10128
intro 18719
dne 18720
mp 1561 18718 18721
intro 18722
mp 18611 18723 2813
mp 8994 2813 18724
intro 18725
gen 18726
mp 18613 2813 18727
intro 18728
dne 18729
mp 8993 2813 18730
intro 18731
gen 18732
mp 18616 2813 18733
intro 18734
dne 18735
intro 18736
mp 1599 18737 17245
intro 18738
mp 1519 18739 17250
intro 18740
mp 1602 18741 17258
intro 18742
mp 1561 18743 17263
intro 18744
mp 1605 18745 2813
mp 6848 2813 18746
intro 18747
gen 18748
mp 1607 2813 18749
intro 18750
dne 18751
mp 40 2813 18752
intro 18753
gen 18754
mp 1610 2813 18755
intro 18756
dne 18757
intro 18758
intro 18759
gen 18760
gen 18761
gen 18762
gen 18763
mp 1640 18606 18764
intro 18765
imp 369 1548
all 18767
all 18768
= 10 9
imp 18770 92
all 18771
imp 18772 92
= 10 186
imp 18774 92
all 18775
imp 18776 92
imp 18777 1548
spec 18768 211 2813
spec 18778 0 18779
spec 110 211 2813
mp 18773 18780 18781
gen 18782
intro 18783
all 18778
imp 18768 18785
all 18786
= 10 1
imp 18788 92
all 18789
imp 18790 92
imp 18791 1548
all 18792
ind 18768
spec 199 0 2813
imp 115 204
imp 1449 18796
spec 11176 1 11177
spec 18797 0 18798
mp 18791 18799 2813
spec 115 0 2813
mp 115 18800 18801
mp 198 18795 18802
intro 18803
dne 18804
intro 18805
gen 18806
mp 18793 18794 18807
spec 907 0 2813
mp 903 2813 2813
intro 18810
intro 18811
mp 906 18809 18812
intro 18813
dne 18814
mp 902 18815 2813
= 145 62
imp 18817 92
imp 895 18818
imp 18819 92
imp 18820 92
imp 1531 18821
imp 18822 92
imp 18823 92
all 18824
imp 18825 92
imp 18826 92
all 18827
imp 18828 92
imp 18829 92
all 18830
imp 18831 92
imp 286 1548
spec 18833 0 2813
+ 2823 0
= 18835 20
imp 18836 92
all 18837
imp 18838 92
= 10 2823
imp 18840 92
all 18841
imp 18842 92
= 187 8599
imp 18844 92
all 18845
imp 18846 92
+ 8599 0
= 18848 8
imp 18849 92
all 18850
imp 18851 92
imp 18852 204
imp 18847 18853
spec 11176 2822 11177
spec 18854 8 18855
= 211 2822
imp 2821 204
spec 128 211 2813
spec 18858 2822 18859
mp 18857 18860 3436
mp 18843 18856 18861
= 4969 20
imp 18863 92
all 18864
imp 18865 92
= 18835 4600
imp 18867 92
all 18868
imp 18869 92
= 18848 3595
imp 18871 92
all 18872
imp 18873 92
= 4656 8
imp 18875 92
all 18876
imp 18877 92
imp 18878 18852
imp 18874 18879
+ 8601 0
= 18881 20
imp 18882 92
all 18883
imp 18884 92
= 18881 8
imp 18886 92
all 18887
imp 18888 92
imp 126 18889
imp 18885 18890
all 18891
spec 143 2822 2813
spec 18892 417 18893
spec 18880 8 18894
= 18848 21
imp 18896 92
all 18897
imp 18898 92
imp 256 18899
imp 11042 18900
+ 629 0
= 18902 153
imp 18903 92
all 18904
imp 18905 92
imp 126 18906
imp 11046 18907
all 18908
spec 162 0 2813
spec 161 0 18910
spec 18909 54 18911
spec 18901 0 18912
spec 110 0 2813
mp 110 18913 18914
spec 5528 0 5529
mp 115 18916 18801
= 417 1
subst 18918 1 0 10550 6986
subst 546 417 1 18919 2813
mp 302 2813 18920
intro 18921
subst 209 1 0 2813 5538
mp 209 18922 18923
intro 18924
mp 5495 18917 18925
mp 256 18915 18926
mp 18870 18895 18927
= 417 8
= 4600 0
imp 18930 18878
spec 128 417 2813
spec 18931 8 18932
subst 364 8 417 2813 3621
mp 18929 18933 18934
mp 18866 18928 18935
mp 18839 18862 18936
mp 369 18834 18937
mp 210 18938 18922
= 504 62
imp 18940 92
imp 895 18941
imp 18942 92
imp 18943 92
imp 1531 18944
imp 18945 92
imp 18946 92
all 18947
imp 18948 92
imp 18949 92
all 18950
imp 18951 92
imp 18952 92
all 18953
imp 18954 92
= 761 62
imp 18956 92
imp 895 18957
imp 18958 92
imp 18959 92
imp 1531 18960
imp 18961 92
imp 18962 92
all 18963
imp 18964 92
imp 18965 92
all 18966
imp 18967 92
imp 18968 92
all 18969
imp 18970 92
= 1143 62
imp 18972 92
imp 895 18973
imp 18974 92
imp 18975 92
imp 1531 18976
imp 18977 92
imp 18978 92
all 18979
imp 18980 92
imp 18981 92
all 18982
imp 18983 92
imp 18984 92
all 18985
imp 18986 92
= 503 4312
imp 18988 92
all 18989
imp 18990 92
+ 4317 145
= 20 18992
imp 18993 92
all 18994
imp 18995 92
imp 18996 92
imp 18991 18997
imp 18998 92
imp 18999 92
imp 4306 19000
imp 19001 92
imp 19002 92
imp 1367 19003
imp 19004 92
imp 19005 92
all 19006
imp 19007 92
imp 19008 92
all 19009
imp 19010 92
imp 19011 18960
imp 19012 92
imp 19013 92
all 19014
imp 19015 92
imp 19016 92
all 19017
imp 19018 92
spec 18985 186 2813
imp 6586 1501
all 19021
all 19022
= 5865 6592
imp 19024 92
all 19025
imp 19026 92
+ 6597 5863
= 20 19028
imp 19029 92
all 19030
imp 19031 92
imp 19032 92
imp 19027 19033
imp 19034 92
imp 19035 92
imp 19023 19036
imp 19037 92
imp 19038 92
imp 1367 19039
imp 19040 92
imp 19041 92
all 19042
imp 19043 92
imp 19044 92
all 19045
imp 19046 92
* 4293 0
= 504 19048
imp 19049 92
imp 895 19050
imp 19051 92
imp 19052 92
imp 19047 19053
imp 19054 92
imp 19055 92
all 19056
imp 19057 92
spec 19017 1486 2813
= 4309 1767
imp 19060 92
all 19061
imp 19062 92
+ 1772 4307
= 20 19064
imp 19065 92
all 19066
imp 19067 92
imp 19068 92
imp 19063 19069
imp 19070 92
imp 19071 92
imp 3451 19072
imp 19073 92
imp 19074 92
imp 1367 19075
imp 19076 92
imp 19077 92
all 19078
imp 19079 92
imp 19080 92
all 19081
imp 19082 92
* 1486 0
= 145 19084
imp 19085 92
imp 895 19086
imp 19087 92
imp 19088 92
imp 19083 19089
imp 19090 92
spec 19056 0 2813
= 4529 6592
imp 19093 92
all 19094
imp 19095 92
+ 6597 4527
= 20 19097
imp 19098 92
all 19099
imp 19100 92
imp 19101 92
imp 19096 19102
imp 19103 92
imp 19104 92
imp 19023 19105
imp 19106 92
imp 19107 92
imp 1367 19108
imp 19109 92
imp 19110 92
all 19111
imp 19112 92
imp 19113 92
all 19114
imp 19115 92
imp 4004 19116
spec 4583 20 4584
spec 19117 8 19118
mp 1531 19119 2813
mp 19083 2813 19120
mp 895 2813 2813
= 14620 0
* 387 62
* 387 72
= 19125 0
+ 67 67
* 4293 8
= 0 19128
= 19128 0
* 4600 0
* 3595 8
= 19132 0
+ 62 62
+ 72 72
= 19135 0
+ 67 62
+ 10483 72
+ 10483 0
= 19138 19139
= 73 4834
spec 69 8 2813
spec 19141 0 19142
refl 19137
law 19144
subst 19140 62 67 19143 19145
+ 0 72
= 19135 19147
refl 19134
law 19149
subst 19148 62 67 19143 19150
subst 19136 19137 19127 19146 19151
spec 4623 0 4629
subst 19133 19134 19127 19152 19153
= 19128 67
refl 19084
law 19156
subst 19155 1486 4600 4748 19157
subst 19130 19131 19127 19154 19158
subst 19129 19084 19127 19159 19157
* 3204 67
* 3204 10483
= 19162 0
* 54 67
+ 19164 19164
* 54 10483
+ 19166 19166
= 19167 0
+ 67 19164
+ 10483 19166
= 19170 19139
spec 59 67 2813
refl 19169
law 19173
subst 19171 19164 67 19172 19174
+ 0 19166
= 19167 19176
refl 19165
law 19178
subst 19177 19164 67 19172 19179
subst 19168 19169 19127 19175 19180
spec 3651 67 3658
subst 19163 19165 19127 19181 19182
* 3204 62
* 3204 72
= 19185 3649
refl 19184
law 19187
subst 19186 62 67 19143 19188
* 0 72
= 19125 19190
refl 19124
law 19192
subst 19191 387 3204 3225 19193
subst 19126 19184 19161 19189 19194
subst 19126 19161 19127 19183 19195
subst 19126 19127 19084 19160 19196
= 12220 399
subst 19198 130 62 2813 14741
subst 14721 19124 19084 19197 19199
= 0 12220
subst 19201 3598 3596 14743 14741
subst 19123 3598 19084 19200 19202
subst 5914 3596 19084 19203 2813
mp 19085 19122 19204
intro 19205
mp 19088 19121 19206
intro 19207
mp 19091 19092 19208
intro 19209
mp 19058 19059 19210
intro 19211
mp 19019 19020 19212
intro 19213
intro 19214
mp 1532 2813 2813
intro 19216
intro 19217
mp 1534 2813 19218
intro 19219
dne 19220
mp 1532 19215 19221
intro 19222
intro 19122
intro 19224
mp 1534 2813 19225
intro 19226
dne 19227
mp 895 19223 19228
intro 19229
mp 1535 2813 2813
intro 19231
intro 19232
mp 1537 2813 19233
intro 19234
dne 19235
mp 1535 19230 19236
intro 19237
mp 1531 2813 2813
intro 19239
intro 19240
mp 1537 2813 19241
intro 19242
dne 19243
mp 1531 19238 19244
intro 19245
mp 1538 19246 2813
mp 18987 2813 19247
intro 19248
gen 19249
mp 1540 2813 19250
intro 19251
dne 19252
mp 18971 2813 19253
intro 19254
gen 19255
mp 1543 2813 19256
intro 19257
dne 19258
mp 18955 2813 19259
intro 19260
gen 19261
mp 1546 18939 19262
intro 19263
dne 19264
mp 18832 2813 19265
intro 19266
gen 19267
mp 420 18816 19268
intro 19269
dne 19270
mp 1547 2813 19271
intro 19272
= 20 62
imp 19274 92
imp 895 19275
imp 19276 92
imp 19277 92
imp 3495 19278
imp 19279 92
imp 19280 92
all 19281
imp 19282 92
imp 19283 92
all 19284
imp 19285 92
spec 1545 1 2813
imp 3483 1469
imp 19288 92
imp 19289 92
imp 1367 19290
imp 19291 92
imp 19292 92
all 19293
imp 19294 92
imp 19295 92
all 19296
imp 19297 92
= 8 58
imp 19299 92
imp 895 19300
imp 19301 92
imp 19302 92
imp 19298 19303
imp 19304 92
imp 19305 92
all 19306
imp 19307 92
spec 19284 54 2813
= 0 58
imp 19310 92
imp 895 19311
imp 19312 92
imp 19313 92
imp 19298 19314
imp 19315 92
spec 19306 0 2813
spec 1480 387 2813
mp 19298 2813 19318
= 0 1353
refl 58
law 19321
subst 19320 58 0 4920 19322
mp 19310 19122 19323
intro 19324
mp 19313 19319 19325
intro 19326
mp 19316 19317 19327
intro 19328
mp 19308 19309 19329
intro 19330
mp 19286 19287 19331
intro 19332
mp 1547 2813 19333
intro 19334
mp 902 19273 19335
intro 19336
dne 19337
intro 19338
intro 19339
imp 311 1548
spec 19341 0 2813
imp 139 204
imp 669 19343
spec 11176 8 11177
spec 19344 20 19345
mp 369 19346 2813
= 525 9
imp 19348 92
all 19349
imp 19350 92
imp 19351 139
spec 250 8 2813
spec 19352 20 19353
mp 1185 19354 2813
mp 1016 19347 19355
mp 286 19342 19356
intro 19357
gen 19358
mp 18768 19340 19359
intro 19360
gen 19361
intro 19362
gen 19363
mp 18787 18808 19364
mp 18769 18784 19365
mp 1549 18766 19366
intro 19367
= 54 1360
imp 19369 92
all 19370
imp 19371 92
imp 19372 92
imp 1358 19373
imp 19374 92
= 54 963
imp 19376 92
all 19377
imp 19378 92
imp 19379 92
imp 952 19380
imp 19381 92
s 10779
+ 19383 0
= 19384 1373
imp 19385 92
all 19386
imp 19387 92
+ 1378 10779
= 54 19389
imp 19390 92
all 19391
imp 19392 92
imp 19393 92
imp 19388 19394
imp 19395 92
imp 19382 19396
imp 1449 19397
all 19398
all 19399
imp 19375 92
imp 19400 19401
imp 19402 92
imp 19403 92
imp 19375 19404
imp 19405 92
imp 19406 92
all 19407
imp 19408 92
spec 1478 54 2813
s 3665
= 1352 19411
imp 19412 92
all 19413
imp 19414 92
* 0 19411
+ 19416 54
= 54 19417
imp 19418 92
all 19419
imp 19420 92
imp 19421 92
imp 19415 19422
imp 19423 92
* 186 54
s 19425
= 10 19426
imp 19427 92
all 19428
imp 19429 92
* 0 19426
+ 19431 8
= 54 19432
imp 19433 92
all 19434
imp 19435 92
imp 19436 92
imp 19430 19437
imp 19438 92
s 3902
+ 19440 0
* 1371 54
s 19442
= 19441 19443
imp 19444 92
all 19445
imp 19446 92
* 0 19443
+ 19448 3902
= 54 19449
imp 19450 92
all 19451
imp 19452 92
imp 19453 92
imp 19447 19454
imp 19455 92
imp 19439 19456
imp 1449 19457
all 19458
all 19459
imp 19424 92
imp 19460 19461
imp 19462 92
imp 19463 92
imp 19424 19464
imp 19465 92
spec 19407 54 2813
= 10324 19411
spec 19413 1 2813
= 0 19411
= 19411 0
= 19411 211
refl 19411
law 19473
subst 19472 3665 54 3670 19474
subst 19471 387 3204 3225 19475
subst 19470 19411 3204 19476 19474
subst 10327 3204 19411 19477 10339
mp 19468 19469 19478
intro 19479
mp 19415 2813 19480
* 1 19411
+ 19482 54
= 54 19483
spec 19419 1 2813
= 0 19483
= 19483 0
= 19483 2822
= 19482 0
* 1 3204
spec 52 3204 2813
= 19482 51
refl 19482
law 19493
subst 19492 19411 3204 19476 19494
subst 19489 19490 1 19491 19495
refl 19483
law 19497
subst 19488 19482 1 19496 19498
subst 19487 3200 54 3201 19499
subst 19486 19483 54 19500 19498
mp 19484 19485 19501
intro 19502
mp 19421 19481 19503
intro 19504
mp 19424 2813 19505
= 187 20
imp 19507 92
all 19508
imp 19509 92
spec 199 8 2813
= 5 20
imp 19512 92
all 19513
imp 19514 92
imp 115 7292
imp 1690 19516
spec 7305 1 7306
spec 19517 8 19518
mp 1449 19519 2813
spec 115 8 2813
mp 19515 19520 19521
mp 19510 19511 19522
intro 19523
dne 19524
intro 19525
intro 19526
gen 19527
gen 19528
mp 19460 2813 19529
mp 19424 19530 19505
intro 19531
mp 19463 19506 19532
intro 19533
mp 19466 19467 19534
intro 19535
mp 19409 19410 19536
intro 19537
gen 19538
mp 1481 19368 19539
intro 19540
+ 3497 0
= 19542 1767
imp 19543 92
all 19544
imp 19545 92
+ 1772 3496
= 20 19547
imp 19548 92
all 19549
imp 19550 92
imp 19551 92
imp 19546 19552
imp 19553 92
imp 19554 92
imp 6458 19555
imp 19556 92
imp 19557 92
imp 1367 19558
imp 19559 92
imp 19560 92
all 19561
imp 19562 92
imp 19563 92
all 19564
imp 19565 92
s 10859
+ 19567 0
= 19568 6592
imp 19569 92
all 19570
imp 19571 92
+ 6597 10859
= 20 19573
imp 19574 92
all 19575
imp 19576 92
imp 19577 92
imp 19572 19578
imp 19579 92
imp 19580 92
imp 6589 19581
imp 19582 92
imp 19583 92
imp 1367 19584
imp 19585 92
imp 19586 92
all 19587
imp 19588 92
imp 19589 92
all 19590
imp 19591 92
imp 6586 16374
all 19593
all 19594
imp 19595 92
imp 19580 19596
imp 19597 92
imp 19598 92
all 19599
imp 19600 92
imp 19601 92
all 19602
imp 4303 16386
all 19604
all 19605
imp 19606 92
imp 6758 19607
imp 19608 92
imp 19609 92
all 19610
imp 19611 92
imp 19612 92
all 19613
imp 19614 92
spec 1311 264 16422
spec 19615 2311 19616
* 761 1288
s 19618
+ 19619 0
= 19620 4312
imp 19621 92
all 19622
imp 19623 92
+ 4317 19618
= 20 19625
imp 19626 92
all 19627
imp 19628 92
imp 19629 92
imp 19624 19630
imp 19631 92
imp 19632 92
imp 6746 19633
imp 19634 92
imp 19635 92
imp 1367 19636
imp 19637 92
imp 19638 92
all 19639
imp 19640 92
imp 19641 92
all 19642
imp 19643 92
imp 4366 6686
all 19645
all 19646
s 3513
+ 19648 0
= 19649 4372
imp 19650 92
all 19651
imp 19652 92
+ 4377 3513
= 20 19654
imp 19655 92
all 19656
imp 19657 92
imp 19658 92
imp 19653 19659
imp 19660 92
imp 19661 92
imp 19647 19662
imp 19663 92
imp 19664 92
imp 1367 19665
imp 19666 92
imp 19667 92
all 19668
imp 19669 92
imp 19670 92
all 19671
imp 19672 92
= 130 1360
imp 19674 92
all 19675
imp 19676 92
imp 19677 92
imp 1358 19678
imp 19679 92
= 504 6625
imp 19681 92
all 19682
imp 19683 92
imp 19684 92
imp 6624 19685
imp 19686 92
imp 7127 19687
imp 4303 19688
all 19689
all 19690
= 130 19625
imp 19692 92
all 19693
imp 19694 92
imp 19695 92
imp 19624 19696
imp 19697 92
imp 19698 92
imp 19691 19699
imp 19700 92
imp 19701 92
imp 19680 19702
imp 19703 92
imp 19704 92
all 19705
imp 19706 92
spec 19671 8 2813
spec 19705 0 2813
= 1352 9154
imp 19710 92
all 19711
imp 19712 92
+ 9159 54
= 145 19714
imp 19715 92
all 19716
imp 19717 92
imp 19718 92
imp 19713 19719
imp 19720 92
= 252 1403
imp 19722 92
all 19723
imp 19724 92
imp 16537 16554
spec 19594 1 2813
spec 19726 54 19727
spec 262 504 2813
mp 19725 19728 19729
mp 19721 19730 2813
mp 1367 2813 19731
= 8 1143
imp 19733 92
* 1371 504
s 19735
= 6549 19736
imp 19737 92
all 19738
imp 19739 92
* 0 19736
+ 19741 6547
= 761 19742
imp 19743 92
all 19744
imp 19745 92
imp 19746 92
imp 19740 19747
imp 19748 92
+ 1371 0
= 19750 1781
imp 19751 92
all 19752
imp 19753 92
= 16835 4299
imp 19755 92
all 19756
imp 19757 92
imp 16576 1581
imp 19758 19759
imp 1297 16373
imp 4366 19761
all 19762
spec 19763 9 2813
spec 19760 5821 19764
= 16835 9
imp 19766 92
all 19767
imp 19768 92
imp 7292 19769
spec 193 9 2813
spec 19770 1143 19771
mp 2921 19772 2813
mp 19754 19765 19773
= 6620 9115
imp 19775 92
all 19776
imp 19777 92
+ 9120 6618
= 1143 19779
imp 19780 92
all 19781
imp 19782 92
imp 19783 92
imp 19778 19784
imp 19785 92
imp 9241 19786
imp 2114 19787
* 1371 1143
s 19789
= 6673 19790
imp 19791 92
all 19792
imp 19793 92
* 0 19790
+ 19795 6671
= 1288 19796
imp 19797 92
all 19798
imp 19799 92
imp 19800 92
imp 19794 19801
imp 19802 92
imp 1297 19803
imp 4511 19804
all 19805
spec 19806 8 2813
spec 19788 0 19807
mp 2921 19808 2813
all 19763
imp 4429 1331
all 19811
all 19812
imp 1223 9241
imp 16180 19814
imp 19813 19815
imp 5921 16666
all 19817
all 19818
imp 16373 1297
imp 4366 19820
imp 19819 19821
all 19822
imp 735 16697
all 19824
all 19825
imp 669 16701
imp 19826 19827
all 19828
all 19829
= 2716 1145
imp 19831 92
all 19832
imp 19833 92
imp 19834 92
imp 1142 19835
imp 19836 92
imp 13050 19837
imp 735 19838
all 19839
all 19840
= 1288 1242
imp 19842 92
all 19843
imp 19844 92
imp 19845 92
imp 1240 19846
imp 19847 92
imp 19848 13145
imp 669 19849
imp 19841 19850
all 19851
all 19852
all 19853
imp 16728 1152
imp 735 19855
all 19856
all 19857
imp 1341 13096
imp 669 19859
imp 19858 19860
all 19861
all 19862
all 19863
all 19864
= 5213 1323
imp 19866 92
all 19867
imp 19868 92
imp 19869 92
imp 1320 19870
imp 19871 92
imp 19872 1152
imp 735 19873
all 19874
all 19875
= 3854 1145
imp 19877 92
all 19878
imp 19879 92
imp 19880 92
imp 1142 19881
imp 19882 92
imp 1341 19883
imp 669 19884
imp 19876 19885
all 19886
all 19887
all 19888
all 19889
all 19890
spec 1350 504 2813
spec 19891 145 19892
spec 19865 130 19893
spec 19854 20 19894
spec 19830 3051 19895
spec 19823 8 19896
spec 19816 0 19897
mp 19810 19898 2813
mp 6586 19899 2813
mp 970 19900 2813
mp 16373 19809 19901
mp 19749 19774 19902
intro 19903
= 28 1288
imp 19905 92
all 19906
imp 19907 92
imp 547 7292
imp 139 19909
spec 228 8 2813
spec 19910 1143 19911
spec 19352 1143 19353
mp 6586 19913 2813
mp 19908 19912 19914
mp 19734 19915 2813
mp 2921 19904 19916
mp 6561 2813 19917
intro 19918
* 20 2716
s 19920
+ 19921 0
* 17026 145
s 19923
= 19922 19924
imp 19925 92
all 19926
imp 19927 92
* 0 19924
+ 19929 19920
= 504 19930
imp 19931 92
all 19932
imp 19933 92
imp 19934 92
imp 19928 19935
imp 19936 92
subst 364 8 1143 2813 3621
* 4433 145
s 19939
= 6620 19940
imp 19941 92
all 19942
imp 19943 92
* 0 19940
+ 19945 6618
= 504 19946
imp 19947 92
all 19948
imp 19949 92
imp 19950 92
imp 19944 19951
imp 19952 92
* 1781 130
s 19954
= 10 19955
imp 19956 92
all 19957
imp 19958 92
* 0 19955
+ 19960 8
= 145 19961
imp 19962 92
all 19963
imp 19964 92
imp 19965 92
imp 19959 19966
imp 19967 92
= 4029 19955
imp 19969 92
all 19970
imp 19971 92
+ 19960 1143
= 145 19973
imp 19974 92
all 19975
imp 19976 92
imp 19977 92
imp 19972 19978
imp 19979 92
* 4299 145
s 19981
= 4176 19982
imp 19983 92
all 19984
imp 19985 92
* 0 19982
+ 19987 1288
= 504 19988
imp 19989 92
all 19990
imp 19991 92
imp 19992 92
imp 19986 19993
imp 19994 92
= 10 19982
imp 19996 92
all 19997
imp 19998 92
+ 19987 8
= 504 20000
imp 20001 92
all 20002
imp 20003 92
imp 20004 92
imp 19999 20005
imp 20006 92
= 1143 0
imp 20007 20008
imp 19995 20009
* 4362 504
s 20011
= 187 20012
imp 20013 92
all 20014
imp 20015 92
* 0 20012
+ 20017 20
= 761 20018
imp 20019 92
all 20020
imp 20021 92
imp 20022 92
imp 20016 20023
imp 20024 92
= 10 20012
imp 20026 92
all 20027
imp 20028 92
+ 20017 8
= 761 20030
imp 20031 92
all 20032
imp 20033 92
imp 20034 92
imp 20029 20035
imp 20036 92
imp 20037 122
imp 20025 20038
all 20039
spec 9245 1143 9266
spec 20040 761 20041
spec 20010 0 20042
* 1781 504
s 20044
= 4029 20045
imp 20046 92
all 20047
imp 20048 92
* 0 20045
+ 20050 1143
= 761 20051
imp 20052 92
all 20053
imp 20054 92
imp 20055 92
imp 20049 20056
imp 20057 92
= 4176 1781
imp 20059 92
all 20060
imp 20061 92
= 5698 4299
imp 20063 92
all 20064
imp 20065 92
* 4299 761
s 20067
= 10 20068
imp 20069 92
all 20070
imp 20071 92
* 0 20068
+ 20073 8
= 1143 20074
imp 20075 92
all 20076
imp 20077 92
imp 20078 92
imp 20072 20079
imp 20080 92
imp 20081 20007
imp 20066 20082
spec 19763 1143 2813
spec 20083 761 20084
spec 110 3051 2813
mp 20062 20085 20086
mp 20058 20087 2813
mp 19980 20043 20088
= 187 1058
imp 20090 92
all 20091
imp 20092 92
* 0 1058
+ 20094 20
= 504 20095
imp 20096 92
all 20097
imp 20098 92
imp 20099 92
imp 20093 20100
imp 20101 92
subst 20102 8 1143 2813 2813
mp 19968 20089 20103
subst 19953 761 0 20104 2813
subst 19937 1143 8 19938 20105
mp 6561 2813 20106
intro 20107
mp 19734 19919 20108
intro 20109
dne 20110
intro 20111
intro 20112
gen 20113
gen 20114
mp 6589 2813 20115
mp 19580 20116 2813
intro 20117
mp 19583 19732 20118
intro 20119
mp 19586 19709 20120
intro 20121
mp 19707 19708 20122
intro 20123
intro 20124
mp 19595 2813 2813
intro 20126
intro 20127
mp 19597 2813 20128
intro 20129
dne 20130
mp 19595 20125 20131
intro 20132
mp 19580 2813 2813
intro 20134
intro 20135
mp 19597 2813 20136
intro 20137
dne 20138
mp 19580 20133 20139
intro 20140
mp 19598 20141 2813
mp 19673 2813 20142
intro 20143
gen 20144
mp 19600 2813 20145
intro 20146
dne 20147
mp 19644 2813 20148
intro 20149
gen 20150
mp 19603 19617 20151
intro 20152
dne 20153
intro 20154
mp 1277 2813 2813
intro 20156
intro 20157
mp 1392 2813 20158
intro 20159
dne 20160
mp 1277 20155 20161
intro 20162
mp 1390 2813 2813
intro 20164
intro 20165
mp 1392 2813 20166
intro 20167
dne 20168
mp 1390 20163 20169
intro 20170
mp 1393 2813 2813
intro 20172
intro 20173
mp 1395 2813 20174
intro 20175
dne 20176
mp 1393 20171 20177
intro 20178
mp 1395 2813 7537
intro 20180
dne 20181
mp 1367 20179 20182
intro 20183
mp 1396 20184 2813
mp 19592 2813 20185
intro 20186
gen 20187
mp 1398 2813 20188
intro 20189
dne 20190
mp 19566 2813 20191
intro 20192
gen 20193
mp 1401 2813 20194
intro 20195
dne 20196
intro 20197
gen 20198
gen 20199
gen 20200
mp 1445 19541 20201
intro 20202
imp 12675 92
all 20204
spec 9426 8 9439
* 502 1288
s 20207
= 10 20208
imp 20209 92
all 20210
imp 20211 92
* 0 20208
+ 20213 8
= 1321 20214
imp 20215 92
all 20216
imp 20217 92
imp 20218 92
imp 20212 20219
imp 20220 92
* 502 761
s 20222
= 187 20223
imp 20224 92
all 20225
imp 20226 92
* 0 20223
+ 20228 20
= 1143 20229
imp 20230 92
all 20231
imp 20232 92
imp 20233 92
imp 20227 20234
imp 20235 92
= 10 20223
imp 20237 92
all 20238
imp 20239 92
+ 20228 8
= 1143 20241
imp 20242 92
all 20243
imp 20244 92
imp 20245 92
imp 20240 20246
imp 20247 92
imp 20248 122
imp 20236 20249
* 505 1143
s 20251
= 187 20252
imp 20253 92
all 20254
imp 20255 92
* 0 20252
+ 20257 20
= 1288 20258
imp 20259 92
all 20260
imp 20261 92
imp 20262 92
imp 20256 20263
imp 20264 92
= 10 20252
imp 20266 92
all 20267
imp 20268 92
+ 20257 8
= 1288 20270
imp 20271 92
all 20272
imp 20273 92
imp 20274 92
imp 20269 20275
imp 20276 92
imp 20277 122
imp 20265 20278
all 20279
spec 9373 20 9394
spec 20280 0 20281
spec 20250 8 20282
= 525 145
imp 20284 92
all 20285
imp 20286 92
= 503 504
imp 20288 92
all 20289
imp 20290 92
imp 20221 20248
imp 20291 20292
imp 1281 16666
all 20294
spec 20295 20 2813
spec 20293 0 20296
mp 20287 20297 2813
mp 12675 20298 2813
mp 7242 20283 20299
mp 7425 20300 2813
subst 20221 0 8 20301 2813
mp 12663 2813 20302
intro 20303
gen 20304
mp 20205 20206 20305
intro 20306
dne 20307
intro 20308
intro 20309
intro 20310
gen 20311
gen 20312
gen 20313
gen 20314
gen 20315
gen 20316
gen 20317
mp 1351 20203 20318
intro 20319
imp 1005 932
imp 256 20321
all 20322
+ 504 20
+ 20324 0
= 20325 8
imp 20326 92
all 20327
imp 20328 92
imp 20329 92
imp 20323 20330
imp 20331 92
imp 20332 92
imp 256 20333
imp 20334 92
imp 20335 92
all 20336
+ 8354 0
= 20338 8
imp 20339 92
all 20340
imp 20341 92
imp 20342 92
imp 935 20343
imp 20344 92
imp 20345 92
imp 256 20346
imp 20347 92
imp 20348 92
all 20349
imp 20350 92
spec 945 131 2813
spec 20351 8 20352
imp 1330 970
imp 1485 20354
all 20355
all 20356
imp 20357 92
imp 1519 20358
imp 20359 92
imp 20360 92
all 20361
imp 20362 92
imp 20363 92
all 20364
imp 20365 92
imp 1297 1249
imp 1281 20367
all 20368
all 20369
imp 20370 92
all 20371
= 9762 8
imp 20373 92
all 20374
imp 20375 92
= 11 504
imp 20377 92
all 20378
imp 20379 92
imp 20380 932
imp 256 20381
all 20382
imp 1330 1249
imp 1485 20384
all 20385
all 20386
imp 20387 92
all 20388
imp 20389 92
imp 9853 20390
imp 20383 20391
imp 256 20392
imp 13145 1249
imp 735 20394
all 20395
all 20396
imp 20397 92
all 20398
imp 20399 92
imp 9863 20400
imp 935 20401
imp 256 20402
all 20403
imp 16735 1249
imp 735 20405
all 20406
all 20407
imp 20408 92
all 20409
imp 20410 92
imp 7288 20411
imp 935 20412
imp 256 20413
all 20414
all 20415
spec 1262 145 2813
spec 20416 130 20417
spec 20404 20 20418
spec 20393 0 20419
mp 256 20420 2813
mp 20323 20421 2813
= 9762 20324
imp 20423 92
all 20424
imp 20425 92
= 4877 8354
imp 20427 92
all 20428
imp 20429 92
imp 20342 9853
imp 20430 20431
spec 9866 5813 9867
spec 20432 0 20433
= 5813 5813
spec 20424 8 2813
refl 5813
law 20437
mp 20435 20436 20438
intro 20439
mp 20426 20434 20440
mp 20329 20441 2813
mp 20376 20422 20442
imp 13145 970
imp 2921 20444
all 20445
all 20446
imp 20447 92
imp 2936 20448
imp 20449 92
imp 20450 92
all 20451
imp 20452 92
imp 20453 92
all 20454
imp 20455 92
* 505 130
s 20457
= 503 20458
imp 20459 92
all 20460
imp 20461 92
* 0 20458
+ 20463 145
= 8 20464
imp 20465 92
all 20466
imp 20467 92
imp 20468 92
imp 20462 20469
imp 20470 92
= 145 16366
imp 20472 92
all 20473
imp 20474 92
imp 20475 92
imp 16364 20476
imp 20477 92
= 130 16366
imp 20479 92
all 20480
imp 20481 92
imp 20482 92
imp 16364 20483
imp 20484 92
imp 20478 20485
imp 1485 20486
all 20487
all 20488
imp 20489 92
imp 20471 20490
imp 20491 92
imp 20492 92
all 20493
imp 20380 1053
imp 256 20495
all 20496
= 11 761
imp 20498 92
all 20499
imp 20500 92
imp 20501 1126
imp 256 20502
all 20503
* 1403 145
s 20505
= 187 20506
imp 20507 92
all 20508
imp 20509 92
* 0 20506
+ 20511 20
= 8 20512
imp 20513 92
all 20514
imp 20515 92
imp 20516 92
imp 20510 20517
imp 20518 92
= 504 1145
imp 20520 92
all 20521
imp 20522 92
imp 20523 92
imp 1142 20524
imp 20525 92
imp 20526 1159
imp 2921 20527
all 20528
all 20529
imp 20530 92
imp 20519 20531
imp 20532 92
imp 20533 92
all 20534
imp 20535 92
imp 928 20536
imp 20504 20537
imp 307 20538
imp 928 1009
imp 256 20540
all 20541
= 8 7418
imp 20543 92
all 20544
imp 20545 92
imp 20546 92
imp 7417 20547
imp 20548 92
= 761 1290
imp 20550 92
all 20551
imp 20552 92
imp 20553 92
imp 1287 20554
imp 20555 92
= 130 1290
imp 20557 92
all 20558
imp 20559 92
imp 20560 92
imp 1287 20561
imp 20562 92
imp 20556 20563
imp 735 20564
all 20565
all 20566
imp 20567 92
imp 20549 20568
imp 20569 92
imp 20570 92
all 20571
imp 20572 92
imp 1005 20573
imp 20542 20574
imp 1001 20575
all 20576
spec 1175 0 2813
spec 1174 8 20578
spec 20577 130 20579
spec 20539 20 20580
mp 334 20581 2813
mp 20497 20582 2813
= 20338 20
imp 20584 92
all 20585
imp 20586 92
= 131 8354
imp 20588 92
all 20589
imp 20590 92
+ 1143 145
= 146 20592
imp 20593 92
all 20594
imp 20595 92
+ 20592 0
= 20597 8
imp 20598 92
all 20599
imp 20600 92
imp 20601 1234
imp 20596 20602
= 9762 20
imp 20604 92
all 20605
imp 20606 92
imp 126 20376
imp 20607 20608
all 20609
spec 143 20 2813
spec 20610 20324 20611
spec 20603 8 20612
= 4173 20324
spec 20589 504 2813
spec 8565 504 8566
mp 20614 20615 20616
intro 20617
mp 20591 20613 20618
mp 20587 20619 2813
mp 135 20583 20620
= 2753 3053
imp 20622 92
all 20623
imp 20624 92
+ 3058 761
= 20 20626
imp 20627 92
all 20628
imp 20629 92
imp 20630 92
imp 20625 20631
imp 20632 92
imp 13096 970
imp 3047 20634
all 20635
all 20636
imp 20637 92
imp 20633 20638
imp 20639 92
imp 20640 92
all 20641
imp 20642 92
imp 20643 92
all 20644
imp 20645 92
spec 20644 0 2813
imp 1330 20485
imp 1485 20648
all 20649
all 20650
imp 20651 92
imp 20471 20652
imp 20653 92
spec 20451 20 2813
mp 20471 2813 2813
= 504 9234
imp 20657 92
all 20658
imp 20659 92
imp 20660 92
imp 9233 20661
imp 20662 92
= 145 9234
imp 20664 92
all 20665
imp 20666 92
imp 20667 92
imp 9233 20668
imp 20669 92
imp 20663 20670
imp 1565 20671
= 504 1290
imp 20673 92
all 20674
imp 20675 92
imp 20676 92
imp 1287 20677
imp 20678 92
imp 20556 20679
imp 3047 20680
all 20681
spec 20682 8 2813
spec 20672 0 20683
mp 1485 20684 2813
imp 12795 20663
imp 1565 20686
imp 13096 20556
imp 3047 20688
all 20689
spec 20690 8 2813
spec 20687 0 20691
mp 1485 20692 2813
mp 1330 20693 2813
mp 20478 20685 20694
intro 20695
intro 20696
gen 20697
gen 20698
mp 20651 20656 20699
intro 20700
mp 20654 20655 20701
intro 20702
mp 20453 20647 20703
intro 20704
intro 20705
mp 20489 2813 2813
intro 20707
intro 20708
mp 20491 2813 20709
intro 20710
dne 20711
mp 20489 20706 20712
intro 20713
intro 20656
intro 20715
mp 20491 2813 20716
intro 20717
dne 20718
mp 20471 20714 20719
intro 20720
mp 20492 20721 2813
mp 20646 2813 20722
intro 20723
gen 20724
mp 20494 20621 20725
intro 20726
dne 20727
mp 20456 2813 20728
intro 20729
gen 20730
mp 20372 20443 20731
intro 20732
dne 20733
intro 20734
mp 20329 2813 2813
intro 20736
intro 20737
mp 20331 2813 20738
intro 20739
dne 20740
mp 20329 20735 20741
intro 20742
mp 20323 2813 2813
intro 20744
intro 20745
mp 20331 2813 20746
intro 20747
dne 20748
mp 20323 20743 20749
intro 20750
mp 20332 2813 2813
intro 20752
intro 20753
mp 20334 2813 20754
intro 20755
dne 20756
mp 20332 20751 20757
intro 20758
mp 256 2813 2813
intro 20760
intro 20761
mp 20334 2813 20762
intro 20763
dne 20764
mp 256 20759 20765
intro 20766
mp 20335 20767 2813
mp 20366 2813 20768
intro 20769
gen 20770
mp 20337 20353 20771
intro 20772
dne 20773
gen 20774
gen 20775
gen 20776
gen 20777
mp 1314 20320 20778
intro 20779
imp 1297 20485
imp 2249 20781
all 20782
all 20783
imp 20784 92
all 20785
imp 20786 92
imp 928 20787
all 20788
spec 20788 8 2813
mp 11042 20790 11068
intro 20791
= 187 502
imp 20793 92
all 20794
imp 20795 92
imp 20796 20781
all 20797
all 20798
imp 20799 92
all 20800
imp 20801 92
imp 286 20802
imp 20788 20803
all 20804
imp 1449 1250
all 20806
all 20807
imp 20808 92
all 20809
imp 20810 92
imp 19515 20811
ind 20788
= 1 963
imp 20814 92
all 20815
imp 20816 92
imp 20817 92
imp 952 20818
imp 20819 92
imp 16373 20820
imp 1449 20821
all 20822
all 20823
spec 20809 1 2813
mp 20824 20825 19529
intro 20826
intro 20827
mp 20812 20813 20828
mp 928 2813 2813
= 187 505
imp 20831 92
all 20832
imp 20833 92
imp 1330 1159
imp 20834 20835
all 20836
all 20837
imp 20838 92
all 20839
imp 20840 92
imp 9241 92
all 20842
spec 9460 8 9473
imp 13145 20563
imp 1407 20845
all 20846
all 20847
imp 20848 92
all 20849
imp 20850 92
= 187 16675
imp 20852 92
all 20853
imp 20854 92
+ 16680 20
= 8 20856
imp 20857 92
all 20858
imp 20859 92
imp 20860 92
imp 20855 20861
imp 20862 92
imp 20679 20563
imp 1281 20864
all 20865
all 20866
imp 20867 92
imp 20863 20868
imp 20869 92
imp 20870 92
all 20871
imp 20380 2296
imp 256 20873
all 20874
= 187 9442
imp 20876 92
all 20877
imp 20878 92
+ 9447 20
= 8 20880
imp 20881 92
all 20882
imp 20883 92
imp 20884 92
imp 20879 20885
imp 20886 92
= 761 1323
imp 20888 92
all 20889
imp 20890 92
imp 20891 92
imp 1320 20892
imp 20893 92
= 130 1323
imp 20895 92
all 20896
imp 20897 92
imp 20898 92
imp 1320 20899
imp 20900 92
imp 20894 20901
imp 1485 20902
all 20903
all 20904
imp 20905 92
imp 20887 20906
imp 20907 92
imp 20908 92
all 20909
imp 20910 92
imp 20380 20911
imp 20875 20912
imp 731 20913
imp 928 10922
imp 256 20915
all 20916
= 8 12656
imp 20918 92
all 20919
imp 20920 92
imp 20921 92
imp 12654 20922
imp 20923 92
= 1143 13138
imp 20925 92
all 20926
imp 20927 92
imp 20928 92
imp 13136 20929
imp 20930 92
= 130 13138
imp 20932 92
all 20933
imp 20934 92
imp 20935 92
imp 13136 20936
imp 20937 92
imp 20931 20938
imp 735 20939
all 20940
all 20941
imp 20942 92
imp 20924 20943
imp 20944 92
imp 20945 92
all 20946
imp 20947 92
imp 20501 20948
imp 20917 20949
imp 11252 20950
all 20951
= 1288 1145
imp 20953 92
all 20954
imp 20955 92
imp 20956 92
imp 1142 20957
imp 20958 92
imp 20959 1159
imp 735 20960
all 20961
all 20962
imp 20963 92
imp 1136 20964
imp 20965 92
imp 20966 92
all 20967
imp 20968 92
imp 928 20969
imp 1129 20970
imp 307 20971
all 20972
all 20973
spec 1175 8 2813
spec 20974 130 20975
spec 20952 20 20976
spec 20914 0 20977
mp 1001 20978 2813
= 11 1143
imp 20980 92
all 20981
imp 20982 92
imp 20983 2296
imp 256 20984
spec 20985 0 2813
mp 256 20986 2813
= 146 761
imp 20988 92
all 20989
imp 20990 92
imp 20376 126
imp 11148 20992
spec 143 0 2813
spec 142 130 20994
spec 20993 504 20995
mp 1005 20996 2813
mp 20991 20997 2813
mp 20501 20987 20998
intro 20999
intro 21000
gen 21001
mp 1012 20979 21002
= 4881 145
imp 21004 92
all 21005
imp 21006 92
imp 7288 126
imp 19908 21008
spec 142 761 20994
spec 21009 130 21010
= 11 1288
imp 21012 92
all 21013
imp 21014 92
imp 9421 21015
= 11 1321
imp 21017 92
all 21018
imp 21019 92
imp 1330 21020
all 21021
= 11 2716
imp 21023 92
all 21024
imp 21025 92
imp 9433 21026
all 21027
all 21028
spec 1180 761 2813
spec 21029 504 21030
spec 21022 20 21031
spec 21016 0 21032
mp 9241 21033 2813
mp 20983 21011 21034
mp 21007 21035 2813
mp 1005 21003 21036
imp 13096 20901
imp 3448 21038
all 21039
all 21040
imp 21041 92
all 21042
imp 21043 92
spec 21042 0 2813
= 8 504
imp 21046 92
= 761 9362
imp 21048 92
all 21049
imp 21050 92
imp 21051 92
imp 9361 21052
imp 21053 92
= 145 9362
imp 21055 92
all 21056
imp 21057 92
imp 21058 92
imp 9361 21059
imp 21060 92
imp 21054 21061
imp 1811 21062
= 504 13138
imp 21064 92
all 21065
imp 21066 92
imp 21067 92
imp 13136 21068
imp 21069 92
imp 20931 21070
imp 2921 21071
all 21072
spec 21073 8 2813
spec 21063 0 21074
mp 1281 21075 2813
* 264 2716
s 21077
= 10 21078
imp 21079 92
all 21080
imp 21081 92
* 0 21078
+ 21083 8
= 3795 21084
imp 21085 92
all 21086
imp 21087 92
imp 21088 92
imp 21082 21089
imp 21090 92
imp 21091 21054
imp 1811 21092
imp 13050 20931
imp 2921 21094
all 21095
spec 21096 8 2813
spec 21093 0 21097
mp 1281 21098 2813
mp 13145 21099 2813
mp 20679 21076 21100
intro 21101
spec 19910 504 19911
spec 19352 504 19353
mp 1407 21104 2813
mp 11153 21103 21105
mp 21047 21106 2813
mp 1281 21102 21107
mp 20563 2813 21108
intro 21109
* 9 1288
s 21111
= 187 21112
imp 21113 92
all 21114
imp 21115 92
* 0 21112
+ 21117 20
= 145 21118
imp 21119 92
all 21120
imp 21121 92
imp 21122 92
imp 21116 21123
imp 21124 92
subst 364 8 504 2813 3621
= 145 9824
imp 21127 92
all 21128
imp 21129 92
imp 21130 92
imp 9823 21131
imp 21132 92
= 503 9772
imp 21134 92
all 21135
imp 21136 92
+ 9777 145
= 2716 21138
imp 21139 92
all 21140
imp 21141 92
imp 21142 92
imp 21137 21143
imp 21144 92
= 2045 9806
imp 21146 92
all 21147
imp 21148 92
+ 9811 504
= 3795 21150
imp 21151 92
all 21152
imp 21153 92
imp 21154 92
imp 21149 21155
imp 21156 92
= 10 9806
imp 21158 92
all 21159
imp 21160 92
+ 9811 8
= 3795 21162
imp 21163 92
all 21164
imp 21165 92
imp 21166 92
imp 21161 21167
imp 21168 92
imp 21169 4422
imp 21157 21170
* 1781 3795
s 21172
= 187 21173
imp 21174 92
all 21175
imp 21176 92
* 0 21173
+ 21178 20
= 3854 21179
imp 21180 92
all 21181
imp 21182 92
imp 21183 92
imp 21177 21184
imp 21185 92
= 10 21173
imp 21187 92
all 21188
imp 21189 92
+ 21178 8
= 3854 21191
imp 21192 92
all 21193
imp 21194 92
imp 21195 92
imp 21190 21196
imp 21197 92
imp 21198 122
imp 21186 21199
all 21200
* 264 3854
s 21202
= 187 21203
imp 21204 92
all 21205
imp 21206 92
* 0 21203
+ 21208 20
= 4137 21209
imp 21210 92
all 21211
imp 21212 92
imp 21213 92
imp 21207 21214
imp 21215 92
= 10 21203
imp 21217 92
all 21218
imp 21219 92
+ 21208 8
= 4137 21221
imp 21222 92
all 21223
imp 21224 92
imp 21225 92
imp 21220 21226
imp 21227 92
imp 21228 122
imp 21216 21229
all 21230
all 21231
= 5213 1095
imp 21233 92
all 21234
imp 21235 92
imp 21236 92
imp 1093 21237
imp 21238 92
= 5213 1216
imp 21240 92
all 21241
imp 21242 92
imp 21243 92
imp 1215 21244
imp 21245 92
imp 21246 122
imp 21239 21247
all 21248
all 21249
all 21250
spec 1229 1321 2813
spec 21251 1288 21252
spec 21232 504 21253
spec 21201 130 21254
spec 21171 0 21255
mp 21145 21256 2813
mp 13079 21257 2813
subst 21133 130 0 21258 2813
intro 21259
= 187 15688
imp 21261 92
all 21262
imp 21263 92
+ 15693 20
= 3795 21265
imp 21266 92
all 21267
imp 21268 92
imp 21269 92
imp 21264 21270
imp 21271 92
subst 13247 504 8 21126 13901
subst 21272 8 504 21273 2813
mp 13079 21260 21274
subst 21125 504 8 21126 21275
mp 20563 2813 21276
intro 21277
mp 21047 21110 21278
intro 21279
dne 21280
intro 21281
intro 21282
gen 21283
gen 21284
mp 20848 21045 21285
intro 21286
intro 21287
mp 20867 2813 2813
intro 21289
intro 21290
mp 20869 2813 21291
intro 21292
dne 21293
mp 20867 21288 21294
intro 21295
mp 20863 2813 2813
intro 21297
intro 21298
mp 20869 2813 21299
intro 21300
dne 21301
mp 20863 21296 21302
intro 21303
mp 20870 21304 2813
mp 21044 2813 21305
intro 21306
gen 21307
mp 20872 21037 21308
intro 21309
dne 21310
mp 20851 2813 21311
intro 21312
gen 21313
mp 20843 20844 21314
intro 21315
dne 21316
mp 20841 2813 21317
intro 21318
gen 21319
mp 20786 20830 21320
intro 21321
dne 21322
intro 21323
= 28 186
imp 21325 92
all 21326
imp 21327 92
imp 204 126
imp 21328 21329
spec 142 211 20994
spec 21330 20 21331
spec 120 0 2813
mp 120 21332 21333
mp 286 21334 2813
mp 928 21324 21335
intro 21336
intro 21337
gen 21338
mp 20805 20829 21339
mp 20789 20792 21340
intro 21341
intro 21342
intro 21343
gen 21344
gen 21345
gen 21346
gen 21347
mp 1263 20780 21348
intro 21349
+ 1103 8
= 21351 504
imp 21352 92
all 21353
imp 21354 92
imp 21355 92
imp 1215 21356
imp 21357 92
+ 1103 20
= 21359 504
imp 21360 92
all 21361
imp 21362 92
imp 21363 92
imp 1093 21364
imp 21365 92
= 525 16675
imp 21367 92
all 21368
imp 21369 92
* 16675 0
+ 21371 130
= 21372 761
imp 21373 92
all 21374
imp 21375 92
imp 21376 92
imp 21370 21377
imp 21378 92
+ 21371 8
= 21380 761
imp 21381 92
all 21382
imp 21383 92
imp 21384 92
imp 16679 21385
imp 21386 92
imp 21387 546
imp 21379 21388
* 9442 0
+ 21390 20
= 21391 1143
imp 21392 92
all 21393
imp 21394 92
imp 21395 92
imp 20879 21396
imp 21397 92
+ 21390 8
= 21399 1143
imp 21400 92
all 21401
imp 21402 92
imp 21403 92
imp 9446 21404
imp 21405 92
imp 21406 122
imp 21398 21407
all 21408
= 1186 1288
imp 21410 92
all 21411
imp 21412 92
imp 21413 92
imp 1185 21414
imp 21415 92
= 270 1288
imp 21417 92
all 21418
imp 21419 92
imp 21420 92
imp 268 21421
imp 21422 92
imp 21423 122
imp 21416 21424
all 21425
all 21426
spec 1205 145 2813
spec 21427 947 21428
spec 21409 8 21429
spec 21389 0 21430
imp 16688 21387
* 1138 0
+ 21433 8
= 21434 1143
imp 21435 92
all 21436
imp 21437 92
imp 21438 92
imp 1142 21439
imp 21440 92
imp 1152 21441
all 21442
= 1288 963
imp 21444 92
all 21445
imp 21446 92
imp 21447 92
imp 952 21448
imp 21449 92
= 954 1288
imp 21451 92
all 21452
imp 21453 92
imp 21454 92
imp 952 21455
imp 21456 92
imp 21450 21457
all 21458
all 21459
spec 1210 145 2813
spec 21460 130 21461
spec 21443 20 21462
spec 21432 8 21463
mp 1102 21464 2813
mp 21366 21431 21465
spec 21432 0 21463
mp 1223 21467 2813
mp 21358 21466 21468
intro 21469
intro 21470
gen 21471
gen 21472
gen 21473
gen 21474
gen 21475
mp 1230 21350 21476
intro 21477
mp 952 2813 2813
intro 21479
intro 21480
mp 969 2813 21481
intro 21482
dne 21483
mp 952 2813 21484
mp 967 2813 2813
intro 21486
intro 21487
mp 969 2813 21488
intro 21489
dne 21490
spec 21361 0 2813
* 1061 8
+ 21493 20
= 21494 0
refl 145
law 21496
subst 15200 145 963 2813 21497
= 21494 45
= 1103 1094
spec 69 948 2813
spec 21500 0 21501
refl 954
law 21503
subst 21499 953 962 21502 21504
subst 21495 963 145 21498 21505
mp 955 21492 21506
intro 21507
mp 21363 2813 21508
intro 21509
gen 21510
mp 966 21491 21511
intro 21512
dne 21513
mp 958 21485 21514
intro 21515
intro 21516
gen 21517
gen 21518
gen 21519
gen 21520
mp 1211 21478 21521
intro 21522
imp 515 92
all 21524
+ 510 20
= 511 21526
= 11892 2750
imp 21528 8993
= 4232 16
= 504 8
imp 21530 21531
all 21532
spec 49 130 2813
spec 21533 20 21534
spec 21529 510 21535
+ 7104 145
= 21537 0
+ 9475 130
+ 7104 130
= 21539 21540
= 525 505
imp 21542 92
all 21543
imp 21544 92
= 503 1403
imp 21546 92
all 21547
imp 21548 92
+ 1505 130
= 21550 761
+ 9475 145
= 21552 761
imp 21553 222
imp 21551 21554
imp 21549 21555
= 2045 3051
imp 21557 92
all 21558
imp 21559 92
+ 2096 145
= 21561 1143
+ 9554 504
= 21563 1143
imp 21564 222
imp 21562 21565
imp 21560 21566
all 21567
= 2753 1781
imp 21569 92
all 21570
imp 21571 92
+ 3052 504
= 21573 1288
+ 9611 20
= 21575 1288
imp 21576 222
imp 21574 21577
imp 21572 21578
all 21579
all 21580
= 503 4299
imp 21582 92
all 21583
imp 21584 92
+ 3780 130
= 21586 1321
* 1781 0
+ 21588 20
= 21589 1321
imp 21590 222
imp 21587 21591
imp 21585 21592
all 21593
all 21594
all 21595
= 511 2716
= 514 2716
imp 21598 222
imp 21597 21599
imp 509 21600
all 21601
all 21602
all 21603
all 21604
spec 523 504 2813
spec 21605 145 21606
spec 21596 20 21607
spec 21581 130 21608
spec 21568 0 21609
spec 21556 8 21610
mp 21545 21611 2813
mp 515 21612 2813
mp 512 21613 2813
mp 126 10516 21614
= 2045 1403
imp 21616 92
all 21617
imp 21618 92
= 21537 761
= 21539 761
imp 21621 928
imp 21620 21622
imp 21619 21623
= 2753 3051
imp 21625 92
all 21626
imp 21627 92
+ 2096 504
= 21629 1143
+ 9554 145
= 21631 1143
imp 21632 222
imp 21630 21633
imp 21628 21634
all 21635
= 4029 1781
imp 21637 92
all 21638
imp 21639 92
+ 3052 761
= 21641 1288
imp 21642 21577
imp 21640 21643
all 21644
all 21645
spec 21596 130 21607
spec 21646 20 21647
spec 21636 8 21648
spec 21624 0 21649
mp 509 21650 2813
mp 512 21651 2813
mp 515 21652 2813
mp 222 21615 21653
subst 364 8 0 21654 3621
subst 389 0 8 21655 6537
refl 21526
law 21657
subst 21541 8 0 21656 21658
= 0 21550
refl 514
law 21661
subst 21660 514 504 2813 21662
subst 9048 514 21526 21659 21663
subst 21538 504 21526 21664 2813
mp 21527 21536 21665
mp 6848 2813 21666
intro 21667
gen 21668
mp 21525 2813 21669
intro 21670
dne 21671
mp 40 2813 21672
intro 21673
gen 21674
mp 1189 2813 21675
intro 21676
dne 21677
intro 21678
mp 1197 2813 2813
intro 21680
intro 21681
mp 1199 2813 21682
intro 21683
dne 21684
mp 1197 21679 21685
intro 21686
mp 268 2813 2813
intro 21688
intro 21689
mp 1199 2813 21690
intro 21691
dne 21692
mp 268 21687 21693
intro 21694
mp 1200 21695 2813
intro 21696
mp 1190 2813 2813
intro 21698
intro 21699
mp 1192 2813 21700
intro 21701
dne 21702
mp 1190 21697 21703
intro 21704
mp 1185 2813 2813
intro 21706
intro 21707
mp 1192 2813 21708
intro 21709
dne 21710
mp 1185 21705 21711
intro 21712
mp 1193 21713 2813
intro 21714
intro 21715
gen 21716
gen 21717
gen 21718
gen 21719
mp 1206 21523 21720
intro 21721
+ 8 962
= 21723 145
spec 11146 962 2813
* 8 1061
+ 20 21726
= 21727 0
= 28 45
spec 18 8 2813
spec 21729 962 21730
subst 21728 963 145 21498 21731
mp 21724 21725 21732
intro 21733
mp 11148 2813 21734
intro 21735
gen 21736
mp 966 21491 21737
intro 21738
dne 21739
intro 21740
gen 21741
gen 21742
gen 21743
gen 21744
mp 1181 21722 21745
intro 21746
* 12705 0
* 16675 20
s 21749
= 21748 21750
imp 21751 92
all 21752
imp 21753 92
imp 311 21754
all 21755
imp 21756 92
all 21757
imp 222 1009
imp 256 21759
all 21760
* 15491 0
* 9096 20
s 21763
= 21762 21764
imp 21765 92
all 21766
imp 21767 92
imp 286 21768
all 21769
imp 21770 92
all 21771
imp 21772 92
imp 21761 21773
imp 1001 21774
spec 1075 20 2813
spec 21775 8 21776
mp 307 21777 2813
mp 1129 21778 2813
+ 16680 130
= 8 21780
imp 21781 92
all 21782
imp 21783 92
imp 21784 92
imp 21370 21785
imp 21786 92
imp 1297 20563
imp 1281 21788
all 21789
all 21790
imp 21791 92
imp 21787 21792
imp 21793 92
imp 21794 92
all 21795
imp 21796 92
s 21493
* 1060 504
+ 21799 20
* 21798 21800
+ 504 21801
= 21802 1095
imp 21803 92
all 21804
imp 21805 92
imp 21806 92
imp 1093 21807
imp 21808 92
* 9442 130
s 21810
* 9441 1143
+ 21812 145
* 21811 21813
+ 1143 21814
= 21815 1145
imp 21816 92
all 21817
imp 21818 92
imp 21819 92
imp 1142 21820
imp 21821 92
imp 1152 21822
imp 735 21823
all 21824
all 21825
imp 21826 92
imp 21809 21827
imp 21828 92
s 953
* 947 145
+ 21831 8
* 21830 21832
+ 145 21833
spec 21795 21834 2813
= 28 1060
imp 21836 92
all 21837
imp 21838 92
imp 139 19351
spec 193 8 2813
spec 21840 947 21841
= 146 1060
imp 21843 92
all 21844
imp 21845 92
= 131 504
imp 21847 92
all 21848
imp 21849 92
imp 20376 139
imp 21850 21851
= 146 20
imp 21853 92
all 21854
imp 21855 92
imp 126 1234
imp 21856 21857
all 21858
spec 143 8 2813
spec 21859 130 21860
spec 21852 947 21861
mp 11062 21862 2813
+ 9186 0
= 21864 1060
imp 21865 92
all 21866
imp 21867 92
= 146 9186
imp 21869 92
all 21870
imp 21871 92
= 9762 4906
imp 21873 92
all 21874
imp 21875 92
+ 4906 0
= 21877 8
imp 21878 92
all 21879
imp 21880 92
imp 21881 20376
imp 21876 21882
= 4877 20
imp 21884 92
all 21885
imp 21886 92
imp 126 9853
imp 21887 21888
all 21889
spec 143 130 2813
spec 21890 3633 21891
spec 21883 947 21892
= 130 3633
imp 4422 20376
spec 128 130 2813
spec 21895 3633 21896
= 0 9186
refl 3633
law 21899
subst 21898 3633 130 3904 21900
mp 21894 21897 21901
mp 21872 21893 21902
= 146 145
imp 21904 92
all 21905
imp 21906 92
= 252 264
imp 21908 92
all 21909
imp 21910 92
= 252 502
imp 21912 92
all 21913
imp 21914 92
= 21877 510
imp 21916 92
all 21917
imp 21918 92
imp 20376 21919
imp 21915 21920
= 252 505
imp 21922 92
all 21923
imp 21924 92
+ 3631 0
= 21926 1505
imp 21927 92
all 21928
imp 21929 92
imp 126 21930
imp 21925 21931
all 21932
= 21926 166
imp 21934 92
all 21935
imp 21936 92
imp 126 21937
imp 307 21938
all 21939
all 21940
spec 175 54 2813
spec 21941 186 21942
spec 21933 130 21943
spec 21921 130 21944
spec 262 20 2813
mp 21911 21945 21946
spec 110 130 2813
mp 21907 21947 21948
mp 21868 21903 21949
mp 21846 21863 21950
mp 21839 21842 21951
mp 1093 2813 21952
* 0 21832
+ 21954 145
* 21955 948
+ 21956 8
= 21834 21957
spec 21804 21955 2813
s 1103
* 21960 21800
+ 504 21961
* 0 21800
+ 21963 504
* 21964 1061
+ 21965 20
= 21962 21966
s 21371
* 16674 761
+ 21969 8
* 21968 21970
+ 761 21971
* 0 21970
+ 21973 761
* 21974 16675
+ 21975 8
= 21972 21976
all 21977
s 21390
* 9441 20
+ 21980 8
* 21979 21981
+ 20 21982
* 0 21981
+ 21984 20
* 21985 9442
+ 21986 8
= 21983 21987
all 21988
all 21989
spec 1088 947 2813
spec 21990 145 21991
spec 21978 8 21992
spec 21967 0 21993
mp 21958 21959 21994
intro 21995
mp 21806 21953 21996
intro 21997
mp 21809 2813 21998
= 21433 21814
imp 22000 92
all 22001
imp 22002 92
* 12650 0
= 22004 8
imp 22005 92
all 22006
imp 22007 92
+ 1288 8
= 22009 12656
imp 22010 92
all 22011
imp 22012 92
imp 22013 92
imp 12654 22014
imp 22015 92
imp 22008 22016
imp 12663 22017
+ 21969 130
* 21750 22019
= 187 20208
imp 22021 92
all 22022
imp 22023 92
+ 20213 20
= 1321 22025
imp 22026 92
all 22027
imp 22028 92
imp 22029 92
imp 22024 22030
imp 22031 92
* 20208 0
= 22033 8
imp 22034 92
all 22035
imp 22036 92
= 14417 22025
imp 22038 92
all 22039
imp 22040 92
imp 22041 92
imp 22024 22042
imp 22043 92
imp 22037 22044
imp 22032 22045
all 22046
* 9640 0
= 22048 8
imp 22049 92
all 22050
imp 22051 92
= 13661 9646
imp 22053 92
all 22054
imp 22055 92
imp 22056 92
imp 9644 22057
imp 22058 92
imp 22052 22059
imp 9653 22060
all 22061
all 22062
+ 3795 8
= 22064 1095
imp 22065 92
all 22066
imp 22067 92
imp 22068 92
imp 1093 22069
imp 22070 92
imp 1107 22071
imp 12806 22072
all 22073
all 22074
all 22075
spec 1121 761 2813
spec 22076 504 22077
spec 22063 8 22078
spec 22047 0 22079
spec 22018 22020 22080
mp 1152 22081 2813
= 21433 21811
imp 22083 92
all 22084
imp 22085 92
* 9525 145
s 22087
= 22004 22088
imp 22089 92
all 22090
imp 22091 92
* 22088 8
= 22004 22093
imp 22094 92
all 22095
imp 22096 92
imp 22092 22097
= 22033 20
imp 22099 92
all 22100
imp 22101 92
= 22033 72
imp 22103 92
all 22104
imp 22105 92
imp 22102 22106
all 22107
spec 923 12705 2813
spec 22108 21750 22109
spec 22098 22019 22110
= 10 761
imp 22112 92
all 22113
imp 22114 92
* 9 1143
s 22116
* 22117 0
= 22118 22088
imp 22119 92
all 22120
imp 22121 92
imp 22115 22122
spec 22123 8 2813
mp 735 22124 2813
mp 22086 22111 22125
mp 22003 22082 22126
intro 22127
intro 22128
gen 22129
gen 22130
mp 21826 21999 22131
intro 22132
mp 21829 21835 22133
intro 22134
mp 21797 2813 22135
intro 22136
gen 22137
mp 21758 21779 22138
intro 22139
dne 22140
intro 22141
intro 22142
intro 22143
gen 22144
gen 22145
gen 22146
gen 22147
mp 1176 21747 22148
intro 22149
mp 1093 2813 2813
intro 22151
intro 22152
mp 1101 2813 22153
intro 22154
dne 22155
mp 1093 2813 22156
mp 1099 2813 2813
intro 22158
intro 22159
mp 1101 2813 22160
intro 22161
dne 22162
+ 761 20
= 22164 21780
imp 22165 92
all 22166
imp 22167 92
= 21371 20
imp 22169 92
all 22170
+ 9447 145
= 8392 22172
imp 22173 92
all 22174
imp 22175 92
* 11 16675
+ 22177 130
= 22164 22178
spec 22174 11 2813
* 21 9442
+ 22181 145
= 2750 22182
* 8 16675
+ 22184 130
subst 6150 761 22185 2813 14109
* 20 9442
+ 22187 145
+ 22188 0
= 22189 22182
* 9442 8
= 0 22191
refl 21371
law 22193
subst 22192 21371 20 2813 22194
subst 344 20 21371 22195 6857
+ 22188 22191
= 22197 0
* 0 10822
* 8 10822
+ 1450 130
+ 22200 22201
+ 8 22202
+ 4170 22203
+ 22199 22204
+ 0 22205
= 0 22182
= 22182 0
+ 22200 1450
+ 8 22209
+ 4170 22210
+ 22199 22211
+ 0 22212
+ 22213 130
* 8 10896
* 20 10896
+ 22216 4610
+ 20 22217
+ 1641 22218
+ 22215 22219
+ 8 22220
+ 22221 145
= 22222 0
+ 22212 130
+ 0 22224
+ 22220 145
+ 8 22226
= 22227 11
= 22226 0
+ 22211 130
+ 22199 22230
+ 22219 145
+ 22215 22232
+ 22215 0
= 22233 22234
= 22232 0
+ 22210 130
+ 4170 22237
+ 22218 145
+ 1641 22239
+ 1641 0
= 22240 22241
= 22239 0
+ 22209 130
+ 8 22244
+ 22217 145
+ 20 22246
= 22247 28
+ 22217 0
+ 22216 4613
= 22249 22250
* 761 1143
* 130 22252
+ 22253 8
+ 22254 0
+ 22253 11
= 22255 22256
all 22257
spec 26 22200 2813
spec 22258 1450 22259
spec 22251 130 22260
refl 22245
law 22262
subst 22248 22244 22202 22261 22263
+ 22218 0
+ 20 22249
= 22265 22266
spec 4661 22209 4662
spec 22267 130 22268
subst 22243 22245 22203 22264 22269
refl 22238
law 22271
subst 22242 22237 22203 22270 22272
+ 22219 0
+ 1641 22265
= 22274 22275
+ 5059 8
+ 22277 0
+ 5059 11
= 22278 22279
all 22280
spec 26 4170 2813
spec 22281 22210 22282
spec 22276 130 22283
subst 22236 22238 22204 22273 22284
refl 22231
law 22286
subst 22235 22230 22204 22285 22287
+ 22220 0
+ 22215 22274
= 22289 22290
* 20 22252
+ 22292 8
+ 22293 0
+ 22292 11
= 22294 22295
all 22296
spec 26 22199 2813
spec 22297 22211 22298
spec 22291 130 22299
subst 22229 22231 22205 22288 22300
refl 22225
law 22302
subst 22228 22224 22205 22301 22303
+ 22221 0
+ 8 22289
= 22305 22306
spec 25 22212 4893
spec 22307 130 22308
subst 22223 22225 22206 22304 22309
= 22182 11892
= 22181 0
+ 10822 504
+ 54 22313
* 16 22314
+ 8 20
+ 10896 761
+ 54 22317
* 22316 22318
= 22319 0
+ 22199 4170
+ 0 22321
+ 22322 22210
+ 22215 1641
+ 8 22324
+ 22325 22218
= 22326 0
+ 22321 22210
+ 0 22328
+ 22324 22218
+ 8 22330
= 22331 11
+ 22324 0
+ 22215 22241
= 22333 22334
spec 22297 4170 22298
spec 22335 22210 22336
refl 22329
law 22338
subst 22332 22328 22212 22337 22339
+ 22325 0
+ 8 22333
= 22341 22342
spec 25 22321 4893
spec 22343 22210 22344
subst 22327 22329 22213 22340 22345
* 0 22314
* 8 22314
+ 22347 22348
* 8 22318
* 20 22318
+ 22350 22351
= 22352 0
+ 22322 22348
+ 22325 22351
= 22355 22341
= 22351 0
* 8 22313
+ 3401 22358
* 20 22317
+ 3402 22360
= 22361 0
+ 8 22358
+ 20 22360
= 22364 28
+ 10896 0
* 20 22366
+ 22216 73
= 22367 22368
spec 4739 10822 4740
spec 22369 504 22370
refl 22363
law 22372
subst 22365 22358 22209 22371 22373
+ 0 22360
= 22361 22375
refl 22359
law 22377
subst 22376 3401 8 3404 22378
subst 22362 22363 22210 22374 22379
spec 4735 22313 4741
subst 22357 22359 22210 22380 22381
refl 22354
law 22383
subst 22356 22348 22210 22382 22384
+ 0 22351
= 22352 22386
= 22350 0
* 0 22313
+ 55 22389
* 8 22317
+ 3401 22391
= 22392 0
+ 0 22389
+ 8 22391
= 22395 11
* 8 22366
+ 22215 62
= 22397 22398
spec 76 10822 10417
spec 22399 504 22400
refl 22394
law 22402
subst 22396 22389 22321 22401 22403
+ 0 22391
= 22392 22405
refl 22390
law 22407
subst 22406 55 0 10404 22408
subst 22393 22394 22322 22404 22409
spec 10416 22313 10418
subst 22388 22390 22322 22410 22411
refl 22349
law 22413
subst 22387 22347 22322 22412 22414
subst 22353 22354 22323 22385 22415
* 22316 0
+ 62 73
= 22417 22418
spec 83 0 2813
spec 82 8 22420
spec 22419 22314 22421
subst 22320 22349 22323 22416 22422
subst 22320 22323 22213 22346 22423
* 16 16675
* 22316 9442
= 22426 22417
= 9442 0
+ 22313 54
+ 22317 54
= 22430 0
+ 54 504
+ 10822 22432
+ 10896 252
+ 54 22366
= 22434 22435
+ 22252 11
+ 22252 0
+ 8 22438
= 22437 22439
all 22440
spec 37 10822 2813
spec 22441 54 22442
spec 22436 504 22443
+ 504 54
+ 10822 22445
+ 761 54
+ 10896 22447
= 22448 22366
= 4877 4965
spec 18 504 2813
spec 22450 54 22451
refl 22446
law 22453
subst 22449 22445 22432 22452 22454
+ 22317 0
+ 10896 4877
= 22456 22457
+ 22252 8
+ 22459 0
= 22460 22437
all 22461
spec 26 10822 2813
spec 22462 504 22463
spec 22458 54 22464
subst 22431 22446 22433 22455 22465
subst 22431 22433 22314 22444 22466
s 22313
= 0 22430
+ 22313 1
s 22470
+ 22317 1
s 22472
= 22473 211
add0 22313
law 22475
refl 22471
law 22477
subst 22474 22470 22313 22476 22478
addS 22313 1
law 22480
subst 22431 22471 22468 22479 22481
refl 22429
law 22483
subst 22469 22429 22468 22482 22484
= 9442 211
= 9441 0
* 15597 504
* 22432 761
= 22489 0
+ 504 10822
spec 22450 10822 22451
+ 4906 10822
+ 4908 10896
+ 0 10896
= 22494 22495
refl 22493
law 22497
subst 22496 4906 504 4914 22498
* 22432 0
+ 58 598
= 22500 22501
spec 3656 145 3657
spec 22502 504 22503
subst 22490 22493 22491 22499 22504
subst 22490 22491 22313 22492 22505
= 9441 4649
= 505 0
spec 12026 54 12027
= 0 22445
= 22445 0
+ 504 1
s 22512
= 22513 211
add0 145
law 22515
refl 8489
law 22517
subst 22514 8488 145 22516 22518
addS 145 1
law 22520
subst 22511 8489 502 22519 22521
refl 15527
law 22523
subst 22510 15527 502 22522 22524
subst 22508 15527 15597 22509 22525
refl 16674
law 22527
subst 22507 502 15597 22526 22528
subst 22487 22488 22313 22506 22529
refl 16675
law 22531
subst 22486 16674 22313 22530 22532
subst 22428 22468 22429 22485 22533
subst 22428 22429 22314 22467 22534
refl 22425
law 22536
subst 22427 16675 22314 22535 22537
= 22181 9447
spec 21729 0 21730
refl 22177
law 22541
subst 22539 11 16 22540 22542
subst 22312 22425 22315 22538 22543
subst 22312 22315 22213 22424 22544
refl 22178
law 22546
subst 22311 22177 22213 22545 22547
subst 22208 22214 22206 22310 22548
subst 22207 22178 22206 22549 22547
+ 22203 22322
+ 4610 145
+ 22216 22552
+ 20 22553
+ 22554 22325
= 22555 0
+ 4170 22202
+ 22199 22557
+ 0 22558
+ 8 22559
+ 1641 22553
+ 22215 22561
+ 8 22562
+ 20 22563
= 22564 0
+ 8 22558
+ 0 22566
+ 20 22562
+ 8 22568
= 22569 11
= 22568 0
+ 8 22557
+ 22199 22572
+ 20 22561
+ 22215 22574
= 22575 22234
+ 20 22241
+ 1641 28
= 22577 22578
= 4659 8609
all 22580
spec 37 8 2813
spec 22581 4170 22582
spec 22579 22202 22583
refl 22573
law 22585
subst 22576 22572 22204 22584 22586
+ 20 22234
+ 22215 28
= 22588 22589
spec 22581 22199 22582
spec 22590 22557 22591
subst 22571 22573 22205 22587 22592
refl 22567
law 22594
subst 22570 22566 22205 22593 22595
spec 22581 0 22582
spec 35 22558 22597
subst 22565 22567 22206 22596 22598
+ 22202 22322
+ 8 22600
+ 22553 22325
+ 20 22602
= 22603 28
= 22602 0
+ 4170 22201
+ 22199 22606
+ 0 22607
+ 22200 22608
+ 1641 22552
+ 22215 22610
+ 8 22611
+ 22216 22612
= 22613 0
+ 22200 22607
+ 0 22615
+ 22216 22611
+ 8 22617
= 22618 11
= 22617 0
+ 22200 22606
+ 22199 22621
+ 22216 22610
+ 22215 22623
= 22624 22234
+ 22216 22241
+ 22216 0
+ 1641 22627
= 22626 22628
+ 22253 0
+ 8 22630
= 22256 22631
all 22632
spec 37 22200 2813
spec 22633 4170 22634
spec 22629 22201 22635
refl 22622
law 22637
subst 22625 22621 22557 22636 22638
+ 22216 22234
+ 22215 22627
= 22640 22641
spec 22633 22199 22634
spec 22642 22606 22643
subst 22620 22622 22558 22639 22644
refl 22616
law 22646
subst 22619 22615 22558 22645 22647
+ 22216 11
+ 8 22627
= 22649 22650
spec 22633 0 22634
spec 22651 22607 22652
subst 22614 22616 22559 22648 22653
+ 22201 22322
+ 22200 22655
+ 22552 22325
+ 22216 22657
= 22658 22627
= 22657 0
+ 4170 130
+ 22199 22661
+ 0 22662
+ 1450 22663
+ 1641 145
+ 22215 22665
+ 8 22666
+ 4610 22667
= 22668 0
+ 1450 22662
+ 0 22670
+ 4610 22666
+ 8 22672
= 22673 11
= 22672 0
+ 1450 22661
+ 22199 22676
+ 4610 22665
+ 22215 22678
= 22679 22234
+ 4610 22241
+ 1641 4613
= 22681 22682
+ 4770 0
+ 8 22684
= 4773 22685
all 22686
spec 37 1450 2813
spec 22687 4170 22688
spec 22683 130 22689
refl 22677
law 22691
subst 22680 22676 22606 22690 22692
+ 4610 22234
+ 22215 4613
= 22694 22695
spec 22687 22199 22688
spec 22696 22661 22697
subst 22675 22677 22607 22693 22698
refl 22671
law 22700
subst 22674 22670 22607 22699 22701
+ 4610 11
+ 8 4613
= 22703 22704
spec 22687 0 22688
spec 22705 22662 22706
subst 22669 22671 22608 22702 22707
+ 130 22322
+ 1450 22709
+ 145 22325
+ 4610 22711
= 22712 4613
= 22711 0
+ 130 22321
+ 0 22715
+ 145 22324
+ 8 22717
= 22718 11
= 22717 0
+ 130 4170
+ 22199 22721
+ 145 1641
+ 22215 22723
= 22724 22234
spec 11893 4170 11894
refl 22722
law 22727
subst 22725 22721 22661 22726 22728
+ 145 22234
+ 22215 146
= 22730 22731
spec 14390 22199 14391
spec 22732 4170 22733
subst 22720 22722 22662 22729 22734
refl 22716
law 22736
subst 22719 22715 22662 22735 22737
spec 8576 22321 14392
subst 22714 22716 22663 22738 22739
refl 22710
law 22741
subst 22713 22709 22663 22740 22742
+ 22552 0
+ 4610 146
= 22744 22745
spec 4775 130 4776
spec 22746 22322 22747
subst 22660 22710 22664 22743 22748
subst 22660 22664 22608 22708 22749
refl 22656
law 22751
subst 22659 22655 22608 22750 22752
+ 22553 0
+ 22216 22744
= 22754 22755
spec 22258 22201 22259
spec 22756 22322 22757
subst 22605 22656 22609 22753 22758
subst 22605 22609 22559 22654 22759
refl 22601
law 22761
subst 22604 22600 22559 22760 22762
+ 22554 0
+ 20 22754
= 22764 22765
spec 4661 22202 4662
spec 22766 22322 22767
subst 22556 22601 22560 22763 22768
subst 22556 22560 22206 22599 22769
+ 22203 21371
+ 22554 22191
= 22772 22764
= 22191 0
* 22314 0
* 22318 8
= 22776 0
* 22313 0
+ 58 22778
* 22317 8
+ 1353 22780
= 22781 0
+ 0 22778
+ 8 22780
= 22784 11
= 22780 0
+ 16033 598
* 10896 8
+ 22788 762
= 22789 0
+ 22199 598
+ 22215 762
= 22792 22234
= 764 4649
spec 69 504 2813
spec 22794 0 22795
refl 22791
law 22797
subst 22793 598 4170 22796 22798
+ 0 762
= 22789 22800
= 22788 0
* 145 4170
* 504 1641
= 22804 0
* 3905 504
* 1450 0
* 8 598
= 22807 22808
spec 88 145 11914
spec 22809 504 22810
* 477 504
* 595 761
= 22813 4649
spec 15998 0 15999
refl 22812
law 22816
subst 22814 477 3905 22815 22817
= 0 22813
spec 17926 0 17927
spec 15905 504 22820
subst 22819 22812 22803 22821 22817
subst 22805 22812 22806 22818 22822
subst 22805 22806 22199 22811 22823
* 504 762
= 22825 598
refl 16034
law 22827
subst 22826 598 4170 22796 22828
* 10896 0
* 504 764
= 22830 22831
spec 17926 504 17927
spec 22832 0 22833
subst 22802 16034 22803 22829 22834
subst 22802 22803 22199 22824 22835
refl 22787
law 22837
subst 22801 16033 22199 22836 22838
subst 22790 22791 22321 22799 22839
* 22317 0
+ 22830 764
= 22841 22842
* 22459 0
* 22252 0
+ 22845 62
= 22844 22846
all 22847
spec 83 10822 2813
spec 22848 504 22849
spec 22843 0 22850
subst 22786 22787 22321 22840 22851
refl 22783
law 22853
subst 22785 22778 22321 22852 22854
+ 0 22780
= 22781 22856
refl 22779
law 22858
subst 22857 58 0 4920 22859
subst 22782 22783 22322 22855 22860
* 22318 0
+ 58 22841
= 22862 22863
spec 3656 22313 3657
spec 22864 0 22865
subst 22777 22779 22322 22861 22866
= 22191 67
subst 22868 16675 22314 22535 22194
subst 22774 22775 22322 22867 22869
refl 22771
law 22871
subst 22773 21371 22322 22870 22872
+ 0 22191
= 22197 22874
= 22188 0
= 22188 11892
= 22187 0
= 22187 73
refl 22184
law 22880
subst 22879 16675 22314 22535 22881
subst 22878 22348 22210 22382 22882
refl 22185
law 22884
subst 22877 22184 22210 22883 22885
subst 22876 22237 22203 22270 22886
+ 22185 21371
refl 22888
law 22889
subst 22875 22185 22203 22887 22890
subst 22198 22771 22551 22873 22891
subst 22198 22551 22206 22770 22892
subst 22198 22206 22178 22550 22893
subst 22190 21371 20 22196 22894
subst 22183 22185 761 22186 22895
mp 22179 22180 22896
intro 22897
mp 22176 2813 22898
intro 22899
gen 22900
mp 22171 2813 22901
intro 22902
dne 22903
mp 22168 2813 22904
intro 22905
gen 22906
mp 1098 22163 22907
intro 22908
dne 22909
mp 1112 22157 22910
intro 22911
intro 22912
intro 22913
gen 22914
gen 22915
gen 22916
gen 22917
gen 22918
mp 1122 22150 22919
intro 22920
* 1264 531
+ 130 22922
= 22923 0
* 0 3902
* 130 130
* 20 22926
* 0 22927
+ 20 2316
+ 8 22929
+ 22928 22930
+ 15874 22931
+ 22925 22932
+ 67 22933
* 8 531
+ 22935 130
* 22936 502
+ 22937 20
= 0 22938
= 22938 0
+ 22928 22929
+ 15874 22941
+ 22925 22942
+ 67 22943
+ 22944 8
* 8 2311
* 145 145
* 130 22947
* 8 22948
+ 130 10782
+ 22949 22950
+ 16002 22951
+ 22946 22952
+ 10483 22953
+ 22954 20
= 22955 0
+ 22943 8
+ 67 22957
+ 22953 20
+ 10483 22959
= 22960 19139
= 22959 0
+ 22942 8
+ 22925 22963
+ 22952 20
+ 22946 22965
+ 22946 0
= 22966 22967
= 22965 0
+ 22941 8
+ 15874 22970
+ 22951 20
+ 16002 22972
+ 16002 0
= 22973 22974
= 22972 0
+ 22929 8
+ 22928 22977
+ 22950 20
+ 22949 22979
+ 22949 0
= 22980 22981
= 22979 0
+ 8 2316
+ 20 22984
+ 130 28
+ 20 131
= 22986 22987
spec 8577 8 8578
spec 22988 2316 22989
+ 2316 8
+ 20 22991
+ 10782 20
+ 130 22993
= 22994 131
+ 10782 0
+ 0 10782
= 22996 22997
spec 18 2316 2813
spec 22998 8 22999
refl 22992
law 23001
subst 22995 22991 22984 23000 23002
+ 22950 0
+ 130 22996
= 23004 23005
spec 15399 2316 15400
spec 23006 8 23007
subst 22983 22992 22985 23003 23008
subst 22983 22985 22930 22990 23009
refl 22978
law 23011
subst 22982 22977 22930 23010 23012
+ 22951 0
+ 22949 23004
= 23014 23015
* 504 504
* 145 23017
* 20 23018
+ 23019 8
+ 23020 0
+ 23019 11
= 23021 23022
all 23023
spec 26 22928 2813
spec 23024 22929 23025
spec 23016 8 23026
subst 22976 22978 22931 23013 23027
refl 22971
law 23029
subst 22975 22970 22931 23028 23030
+ 22952 0
+ 16002 23014
= 23032 23033
* 20 10822
+ 23035 8
+ 23036 0
+ 23035 11
= 23037 23038
all 23039
spec 26 15874 2813
spec 23040 22941 23041
spec 23034 8 23042
subst 22969 22971 22932 23031 23043
refl 22964
law 23045
subst 22968 22963 22932 23044 23046
+ 22953 0
+ 22946 23032
= 23048 23049
* 20 1411
+ 23051 8
+ 23052 0
+ 23051 11
= 23053 23054
all 23055
spec 26 22925 2813
spec 23056 22942 23057
spec 23050 8 23058
subst 22962 22964 22933 23047 23059
refl 22958
law 23061
subst 22961 22957 22933 23060 23062
+ 22954 0
+ 10483 23048
= 23064 23065
+ 22991 0
+ 2316 11
= 23067 23068
all 23069
spec 26 67 2813
spec 23070 22943 23071
spec 23066 8 23072
subst 22956 22958 22934 23063 23073
= 22938 45
= 22937 0
+ 15874 20
+ 67 23077
* 23078 15523
+ 16002 130
+ 10483 23080
* 23081 15597
= 23082 0
+ 67 22925
+ 23084 22942
+ 10483 22946
+ 23086 0
+ 10483 22967
= 23087 23088
spec 23070 22925 23071
spec 23089 22942 23090
* 67 15523
* 23077 15523
+ 23092 23093
* 10483 15597
* 23080 15597
+ 23095 23096
= 23097 0
+ 23084 23093
+ 23086 23096
= 23100 23087
= 23096 0
+ 15874 22928
+ 23103 22929
+ 16002 22949
+ 23105 0
+ 16002 22981
= 23106 23107
spec 23040 22928 23041
spec 23108 22929 23109
* 15874 15523
* 20 15523
+ 23111 23112
* 16002 15597
* 130 15597
+ 23114 23115
= 23116 0
+ 23103 23112
+ 23105 23115
= 23119 23106
= 23115 0
+ 3402 2316
+ 5826 10782
= 23123 22997
refl 23122
law 23125
subst 23124 3402 20 5831 23126
spec 5843 130 5849
subst 23121 23122 22929 23127 23128
refl 23118
law 23130
subst 23120 23112 22929 23129 23131
+ 0 23115
= 23116 23133
= 23114 0
* 15874 54
* 15874 130
+ 23136 23137
* 16002 54
* 16002 145
+ 23139 23140
= 23141 0
+ 15874 23137
+ 16002 23140
= 23144 22974
= 23140 0
* 2316 130
* 0 23147
* 10782 145
* 8 23149
= 23150 62
spec 15942 130 15943
refl 23148
law 23153
subst 23151 23147 22927 23152 23154
* 16002 0
* 8 15940
= 23156 23157
spec 88 2316 11914
spec 23158 130 23159
subst 23146 23148 22928 23155 23160
refl 23143
law 23162
subst 23145 23137 22928 23161 23163
+ 0 23140
= 23141 23165
spec 56 15874 2813
refl 23138
law 23168
subst 23166 23136 15874 23167 23169
subst 23142 23143 23103 23164 23170
* 16002 252
+ 23139 23156
= 23172 23173
* 23035 11
* 23035 8
* 23035 0
+ 23176 23177
= 23175 23178
all 23179
spec 77 15874 2813
spec 23180 54 23181
spec 23174 130 23182
subst 23135 23138 23103 23171 23183
refl 23113
law 23185
subst 23134 23111 23103 23184 23186
subst 23117 23118 23104 23132 23187
* 23080 0
+ 23156 346
= 23189 23190
* 23036 0
+ 23177 62
= 23192 23193
all 23194
spec 83 15874 2813
spec 23195 20 23196
spec 23191 15523 23197
subst 23102 23113 23104 23188 23198
subst 23102 23104 22942 23110 23199
refl 23099
law 23201
subst 23101 23093 22942 23200 23202
+ 0 23096
= 23097 23204
= 23095 0
* 67 54
* 67 130
+ 23207 23208
* 10483 54
* 10483 145
+ 23210 23211
= 23212 0
+ 67 23208
+ 10483 23211
= 23215 19139
* 10483 0
* 8 73
= 23217 23218
spec 88 8 11914
spec 23219 130 23220
refl 23214
law 23222
subst 23216 23208 22925 23221 23223
+ 0 23211
= 23212 23225
spec 56 67 2813
refl 23209
law 23228
subst 23226 23207 67 23227 23229
subst 23213 23214 23084 23224 23230
* 10483 252
+ 23210 23217
= 23232 23233
* 2316 11
* 2316 8
+ 23236 12038
= 23235 23237
all 23238
spec 77 67 2813
spec 23239 54 23240
spec 23234 130 23241
subst 23206 23209 23084 23231 23242
refl 23094
law 23244
subst 23205 23092 23084 23243 23245
subst 23098 23099 23085 23203 23246
* 23081 0
+ 23217 23189
= 23248 23249
* 22991 0
+ 12038 62
= 23251 23252
all 23253
spec 83 67 2813
spec 23254 23077 23255
spec 23250 15523 23256
subst 23083 23094 23085 23247 23257
subst 23083 23085 22944 23091 23258
* 23078 264
* 23081 502
= 23261 23248
refl 23260
law 23263
subst 23262 264 15523 15672 23264
= 22937 15676
= 22936 0
+ 67 15874
+ 23268 20
+ 10483 16002
+ 23270 0
+ 10483 22974
= 23271 23272
spec 23070 15874 23071
spec 23273 20 23274
= 22936 2750
= 22935 0
* 0 22984
* 8 28
+ 10483 62
= 23279 23280
spec 76 8 10417
spec 23281 2316 23282
= 22935 62
= 531 0
= 531 45
refl 1078
law 23287
subst 23286 312 2316 15885 23288
subst 23285 22991 22984 23000 23289
refl 1081
law 23291
subst 23284 1078 22984 23290 23292
subst 23277 23278 23268 23283 23293
refl 1082
law 23295
subst 23276 1081 23268 23294 23296
subst 23267 23269 23078 23275 23297
refl 1083
law 23299
subst 23266 1082 23078 23298 23300
subst 23076 23260 23079 23265 23301
subst 23076 23079 22944 23259 23302
refl 1084
law 23304
subst 23075 1083 22944 23303 23305
subst 22940 22945 22934 23074 23306
subst 22939 1084 22934 23307 23305
+ 22928 22984
+ 15874 23309
+ 22925 23310
+ 67 23311
+ 20 23312
+ 20 10782
+ 22949 23314
+ 16002 23315
+ 22946 23316
+ 10483 23317
+ 130 23318
= 23319 0
+ 20 23311
+ 67 23321
+ 130 23317
+ 10483 23323
= 23324 19139
= 23323 0
+ 20 23310
+ 22925 23327
+ 130 23316
+ 22946 23329
= 23330 22967
= 23329 0
+ 20 23309
+ 15874 23333
+ 130 23315
+ 16002 23335
= 23336 22974
= 23335 0
+ 22928 22985
+ 130 23314
+ 22949 23340
= 23341 22981
refl 23339
law 23343
subst 23342 22985 22930 22990 23344
+ 130 22981
+ 22949 131
= 23346 23347
spec 8577 22928 8578
spec 23348 22984 23349
subst 23338 23339 22931 23345 23350
refl 23334
law 23352
subst 23337 23333 22931 23351 23353
+ 130 22974
+ 16002 131
= 23355 23356
spec 8577 15874 8578
spec 23357 23309 23358
subst 23332 23334 22932 23354 23359
refl 23328
law 23361
subst 23331 23327 22932 23360 23362
+ 130 22967
+ 22946 131
= 23364 23365
spec 8577 22925 8578
spec 23366 23310 23367
subst 23326 23328 22933 23363 23368
refl 23322
law 23370
subst 23325 23321 22933 23369 23371
+ 130 19139
+ 10483 131
= 23373 23374
spec 8577 67 8578
spec 23375 23311 23376
subst 23320 23322 22934 23372 23377
= 22923 131
= 22922 0
+ 0 2660
+ 54 23381
* 23382 22984
+ 8 10779
+ 54 23384
* 23385 23314
= 23386 0
+ 22925 23103
+ 67 23388
+ 22984 23389
+ 22946 23105
+ 10483 23391
+ 23314 23392
= 23393 0
+ 22928 2316
+ 15874 23395
+ 22925 23396
+ 67 23397
+ 8 23398
+ 22949 10782
+ 16002 23400
+ 22946 23401
+ 10483 23402
+ 20 23403
= 23404 0
+ 8 23397
+ 67 23406
+ 20 23402
+ 10483 23408
= 23409 19139
= 23408 0
+ 8 23396
+ 22925 23412
+ 20 23401
+ 22946 23414
= 23415 22967
= 23414 0
+ 8 23395
+ 15874 23418
+ 20 23400
+ 16002 23420
= 23421 22974
+ 20 22981
+ 22949 28
= 23423 23424
spec 22581 22928 22582
spec 23425 2316 23426
refl 23419
law 23428
subst 23422 23418 23309 23427 23429
+ 20 22974
+ 16002 28
= 23431 23432
spec 22581 15874 22582
spec 23433 23395 23434
subst 23417 23419 23310 23430 23435
refl 23413
law 23437
subst 23416 23412 23310 23436 23438
+ 20 22967
+ 22946 28
= 23440 23441
spec 22581 22925 22582
spec 23442 23396 23443
subst 23411 23413 23311 23439 23444
refl 23407
law 23446
subst 23410 23406 23311 23445 23447
+ 20 19139
+ 10483 28
= 23449 23450
spec 22581 67 22582
spec 23451 23397 23452
subst 23405 23407 23312 23448 23453
+ 2316 23389
+ 8 23455
+ 10782 23392
+ 20 23457
= 23458 28
= 23457 0
+ 2316 23388
+ 67 23461
+ 10782 23391
+ 10483 23463
= 23464 19139
= 23463 0
+ 2316 23103
+ 22925 23467
+ 10782 23105
+ 22946 23469
= 23470 22967
= 23469 0
+ 2316 22928
+ 15874 23473
+ 10782 22949
+ 16002 23475
= 23476 22974
spec 22998 22928 22999
refl 23474
law 23479
subst 23477 23473 23395 23478 23480
+ 10782 22974
+ 16002 22996
= 23482 23483
+ 10822 11
+ 10822 0
+ 8 23486
= 23485 23487
all 23488
spec 37 2316 2813
spec 23489 15874 23490
spec 23484 22928 23491
subst 23472 23474 23396 23481 23492
refl 23468
law 23494
subst 23471 23467 23396 23493 23495
+ 10782 22967
+ 22946 22996
= 23497 23498
spec 23489 22925 23490
spec 23499 23103 23500
subst 23466 23468 23397 23496 23501
refl 23462
law 23503
subst 23465 23461 23397 23502 23504
+ 10782 19139
+ 10483 22996
= 23506 23507
spec 23489 67 23490
spec 23508 23388 23509
subst 23460 23462 23398 23505 23510
refl 23456
law 23512
subst 23459 23455 23398 23511 23513
+ 23314 0
+ 20 22996
= 23515 23516
spec 4661 2316 4662
spec 23517 23389 23518
subst 23394 23456 23399 23514 23519
subst 23394 23399 23312 23454 23520
* 54 22984
* 23381 22984
+ 23522 23523
* 54 23314
* 23384 23314
+ 23525 23526
= 23527 0
+ 22984 23523
+ 23314 23526
= 23530 23515
= 23526 0
+ 22925 22928
+ 23268 23533
+ 22946 22949
+ 23270 23535
= 23536 0
+ 15874 23533
+ 67 23538
+ 16002 23535
+ 10483 23540
= 23541 19139
+ 16002 22967
+ 22946 22974
= 23543 23544
+ 23035 0
+ 8 23546
= 23038 23547
all 23548
spec 37 15874 2813
spec 23549 22925 23550
spec 23545 22928 23551
refl 23539
law 23553
subst 23542 23538 23388 23552 23554
spec 23273 23533 23274
subst 23537 23539 23389 23555 23556
* 2660 22984
+ 23278 23558
* 8 23314
* 10779 23314
+ 23560 23561
= 23562 0
+ 23268 23558
+ 23270 23561
= 23565 23271
= 23561 0
* 2660 8
* 2660 2316
+ 23568 23569
* 10779 20
* 10779 10782
+ 23571 23572
= 23573 0
+ 22925 23569
+ 22946 23572
= 23576 22967
= 23572 0
* 130 2316
* 0 23579
* 145 10782
* 8 23581
= 23582 62
= 23581 0
* 312 130
* 530 145
= 23586 3905
refl 23585
law 23588
subst 23587 312 2316 15885 23589
= 0 23586
* 145 346
= 15861 23592
spec 15906 20 15907
spec 23593 130 23594
subst 23591 23585 23579 23595 23589
subst 23584 23585 23147 23590 23596
subst 23584 23147 22927 23152 23597
refl 23580
law 23599
subst 23583 23579 22927 23598 23600
spec 15892 2316 15893
subst 23578 23580 22928 23601 23602
refl 23575
law 23604
subst 23577 23569 22928 23603 23605
+ 0 23572
= 23573 23607
= 23571 0
* 0 166
* 8 164
= 23611 62
refl 23610
law 23613
subst 23612 166 3902 16015 23614
spec 15892 8 15893
subst 23609 23610 22925 23615 23616
refl 23570
law 23618
subst 23608 23568 22925 23617 23619
subst 23574 23575 23533 23606 23620
* 10779 28
+ 23571 15890
= 23622 23623
* 2306 11
* 2306 8
* 2306 0
+ 23626 23627
= 23625 23628
all 23629
spec 77 2660 2813
spec 23630 8 23631
spec 23624 2316 23632
subst 23567 23570 23533 23621 23633
refl 23564
law 23635
subst 23566 23558 23533 23634 23636
+ 0 23561
= 23562 23638
refl 23559
law 23640
subst 23639 23278 23268 23283 23641
subst 23563 23564 23534 23637 23642
* 23384 0
+ 62 15890
= 23644 23645
spec 82 2660 22420
spec 23646 22984 23647
subst 23532 23559 23534 23643 23648
subst 23532 23534 23389 23557 23649
refl 23529
law 23651
subst 23531 23523 23389 23650 23652
+ 0 23526
= 23527 23654
= 23525 0
* 54 2316
+ 1353 23657
* 54 10782
+ 3631 23659
= 23660 0
+ 8 23657
+ 20 23659
= 23663 28
spec 59 2316 2813
refl 23662
law 23666
subst 23664 23657 2316 23665 23667
+ 0 23659
= 23660 23669
refl 23658
law 23671
subst 23670 1353 8 4678 23672
subst 23661 23662 22984 23668 23673
spec 4690 2316 4696
subst 23656 23658 22984 23674 23675
refl 23524
law 23677
subst 23655 23522 22984 23676 23678
subst 23528 23529 23390 23653 23679
* 23385 0
+ 58 23644
= 23681 23682
spec 3656 23381 3657
spec 23683 22984 23684
subst 23387 23524 23390 23680 23685
subst 23387 23390 23312 23521 23686
* 23382 1078
* 23385 531
= 23689 23681
refl 23688
law 23691
subst 23690 1078 22984 23290 23692
* 0 531
= 22922 23694
= 1264 0
+ 23381 54
+ 23384 54
= 23698 0
+ 54 2660
+ 0 23700
spec 8595 2660 8597
+ 2660 54
+ 0 23703
+ 10779 54
+ 8 23705
= 23706 11
+ 10779 0
+ 0 10779
= 23708 23709
spec 18 2660 2813
spec 23710 54 23711
refl 23704
law 23713
subst 23707 23703 23700 23712 23714
+ 23384 0
+ 8 23708
= 23716 23717
spec 25 2660 4893
spec 23718 54 23719
subst 23699 23704 23701 23715 23720
subst 23699 23701 23382 23702 23721
s 23381
= 0 23698
+ 23381 1
s 23725
+ 23384 1
s 23727
= 23728 211
add0 23381
law 23730
refl 23726
law 23732
subst 23729 23725 23381 23731 23733
addS 23381 1
law 23735
subst 23699 23726 23723 23734 23736
refl 23697
law 23738
subst 23724 23697 23723 23737 23739
= 1264 211
= 510 0
* 15523 0
* 15597 8
= 23744 0
+ 58 346
+ 1353 475
= 23747 0
+ 0 346
+ 8 475
= 23750 11
refl 23749
law 23752
subst 23751 346 2660 15898 23753
+ 0 475
= 23747 23755
refl 23746
law 23757
subst 23756 58 0 4920 23758
subst 23748 23749 23381 23754 23759
* 15597 0
+ 58 477
= 23761 23762
spec 3656 130 3657
spec 23763 0 23764
subst 23745 23746 23381 23760 23765
= 510 67
refl 269
law 23768
subst 23767 264 15523 15672 23769
subst 23742 23743 23381 23766 23770
refl 1077
law 23772
subst 23741 269 23381 23771 23773
subst 23696 23723 23697 23740 23774
subst 23696 23697 23382 23722 23775
refl 1079
law 23777
subst 23695 1077 23382 23776 23778
subst 23380 23688 23383 23693 23779
subst 23380 23383 23312 23687 23780
refl 1080
law 23782
subst 23379 1079 23312 23781 23783
subst 22924 23313 22934 23378 23784
subst 22924 22934 1084 23308 23785
gen 23786
gen 23787
gen 23788
gen 23789
mp 1089 22921 23790
intro 23791
imp 286 21754
all 23793
imp 23794 92
all 23795
imp 23796 92
imp 222 23797
all 23798
spec 23798 0 2813
mp 110 23800 18914
intro 23801
imp 268 21754
all 23803
imp 23804 92
all 23805
imp 23806 92
imp 369 23807
imp 23798 23808
all 23809
imp 18791 1067
all 23811
imp 23812 92
all 23813
imp 23814 92
imp 115 23815
ind 23798
* 9 130
s 23818
* 23819 0
* 948 1
s 23821
= 23820 23822
imp 23823 92
all 23824
imp 23825 92
imp 18791 23826
all 23827
spec 23813 1 2813
mp 23828 23829 18807
intro 23830
intro 23831
mp 23816 23817 23832
spec 21330 8 21331
mp 120 23834 21333
mp 369 23835 2813
mp 222 2813 23836
* 9442 20
s 23838
= 21762 23839
imp 23840 92
all 23841
imp 23842 92
imp 11161 23843
all 23844
imp 23845 92
all 23846
imp 23847 92
* 1021 8
= 23849 21968
imp 23850 92
all 23851
imp 23852 92
imp 23853 92
all 23854
* 1138 8
= 23856 21979
imp 23857 92
all 23858
imp 23859 92
imp 23860 92
all 23861
imp 23862 92
imp 311 23863
imp 21907 23864
imp 20875 23865
imp 731 23866
imp 20501 10922
imp 256 23868
all 23869
* 1283 8
s 22004
= 23871 23872
imp 23873 92
all 23874
imp 23875 92
imp 23876 92
all 23877
imp 23878 92
imp 369 23879
imp 11148 23880
imp 23870 23881
imp 11252 23882
all 23883
imp 1005 10926
imp 256 23885
all 23886
* 1316 8
* 9344 0
s 23889
= 23888 23890
imp 23891 92
all 23892
imp 23893 92
imp 23894 92
all 23895
imp 23896 92
imp 369 23897
imp 1016 23898
imp 23887 23899
imp 5502 23900
all 23901
all 23902
spec 1037 130 2813
spec 23903 20 23904
spec 23884 20 23905
spec 23867 8 23906
mp 1001 23907 2813
mp 1012 23908 2813
spec 110 20 2813
mp 11046 23909 23910
mp 669 23911 2813
= 10 505
imp 23913 92
all 23914
imp 23915 92
* 9525 20
s 23917
= 22118 23918
imp 23919 92
all 23920
imp 23921 92
imp 23916 23922
all 23923
imp 23924 92
all 23925
imp 23926 92
= 10 1403
imp 23928 92
all 23929
imp 23930 92
* 21112 0
* 9582 20
s 23933
= 23932 23934
imp 23935 92
all 23936
imp 23937 92
imp 23931 23938
all 23939
imp 23940 92
all 23941
imp 23942 92
* 145 23918
+ 23944 20
* 9525 23945
s 23946
= 22118 23947
imp 23948 92
all 23949
imp 23950 92
imp 23916 23951
all 23952
* 20 21968
+ 23954 0
spec 23941 23955 2813
* 1316 0
= 23957 8
imp 23958 92
all 23959
imp 23960 92
s 22191
* 21811 23962
* 130 23962
+ 23964 8
* 9442 23965
s 23966
= 0 23947
* 9525 0
s 23969
* 145 23970
+ 23971 0
* 9525 23972
s 23973
* 22088 23970
= 23974 23975
* 9582 0
s 23977
* 8 23978
+ 23979 0
* 9582 23980
s 23981
* 9582 8
s 23983
* 23984 23978
= 23982 23985
all 23986
spec 1048 9442 2813
spec 23987 130 23988
spec 23976 8 23989
refl 23967
law 23991
subst 23968 23967 23963 23990 23992
imp 4298 92
* 22088 23918
= 22118 23995
imp 23996 92
all 23997
imp 23998 92
* 9582 504
s 24000
= 23957 24001
imp 24002 92
all 24003
imp 24004 92
* 24001 8
= 23957 24006
imp 24007 92
all 24008
imp 24009 92
imp 24005 24010
= 22048 20
imp 24012 92
all 24013
imp 24014 92
= 22048 72
imp 24016 92
all 24017
imp 24018 92
imp 24015 24019
all 24020
* 211 761
s 24022
spec 923 24023 2813
spec 24021 21811 24024
spec 24011 23962 24025
= 23932 24001
imp 24027 92
all 24028
imp 24029 92
imp 22115 24030
spec 24031 0 2813
spec 228 0 2813
spec 227 145 24033
spec 249 145 11162
mp 23916 24035 2813
mp 20380 24034 24036
mp 23994 24037 2813
mp 539 24032 24038
mp 22122 24026 24039
mp 23999 2813 24040
intro 24041
* 9582 130
s 24043
* 24001 24044
= 23932 24045
imp 24046 92
all 24047
imp 24048 92
subst 389 0 145 2813 6537
* 1403 1288
s 24051
* 24052 0
= 24053 8
imp 24054 92
all 24055
imp 24056 92
* 23962 21811
= 0 23995
* 22088 0
* 0 22088
= 24060 24061
spec 69 21811 2813
spec 24062 23962 24063
refl 23963
law 24065
subst 24059 23963 24058 24064 24066
* 20252 0
= 24068 23918
imp 24069 92
all 24070
imp 24071 92
= 24053 24044
imp 24073 92
all 24074
imp 24075 92
* 24044 8
= 24053 24077
imp 24078 92
all 24079
imp 24080 92
imp 24076 24081
* 3051 1321
s 24083
* 24084 0
= 24085 20
imp 24086 92
all 24087
imp 24088 92
= 24085 72
imp 24090 92
all 24091
imp 24092 92
imp 24089 24093
all 24094
spec 923 20223 2813
spec 24095 23962 24096
spec 24082 21811 24097
* 20223 20
= 24099 23962
spec 24070 20 2813
mp 24100 24101 2813
intro 24102
mp 24072 24098 24103
subst 24057 24058 23963 24067 24104
subst 24049 145 0 24050 24105
mp 23999 2813 24106
intro 24107
mp 23994 24042 24108
intro 24109
dne 24110
subst 23961 23963 23967 23993 24111
intro 24112
gen 24113
mp 23953 23956 24114
intro 24115
mp 23943 2813 24116
intro 24117
gen 24118
mp 23852 2813 24119
intro 24120
dne 24121
mp 23927 2813 24122
intro 24123
gen 24124
mp 23855 23912 24125
intro 24126
dne 24127
mp 23848 2813 24128
intro 24129
gen 24130
mp 23796 23837 24131
intro 24132
dne 24133
intro 24134
intro 24135
gen 24136
mp 23810 23833 24137
mp 23799 23802 24138
intro 24139
intro 24140
gen 24141
gen 24142
mp 1076 23792 24143
intro 24144
s 166
* 20 24146
+ 24147 8
* 130 24148
s 24149
= 24150 0
* 20 20
* 8 24152
* 0 24153
+ 4834 10483
+ 24154 24155
+ 54 24156
s 312
* 24158 24146
= 0 24159
= 24159 0
+ 54 10483
+ 54 4834
* 24162 24163
+ 54 2316
+ 54 3902
* 24165 24166
= 24167 0
+ 24154 10483
+ 24163 24169
* 8 22927
+ 24171 2316
+ 24166 24172
= 24173 0
+ 4834 24169
+ 54 24175
+ 3902 24172
+ 54 24177
= 24178 252
+ 24171 0
+ 3902 24180
+ 3902 0
+ 24171 24182
= 24181 24183
+ 2311 11
+ 2311 0
+ 8 24186
= 24185 24187
all 24188
spec 37 4834 2813
spec 24189 24154 24190
spec 24184 10483 24191
refl 24176
law 24193
subst 24179 24175 24156 24192 24194
+ 24166 0
+ 54 24182
= 24196 24197
spec 13553 4834 13554
spec 24198 24169 24199
subst 24174 24176 24157 24195 24200
* 54 24163
* 10483 24163
+ 24202 24203
* 54 24166
* 2316 24166
+ 24205 24206
= 24207 0
+ 24163 24203
+ 24166 24206
= 24210 24196
= 24206 0
+ 10483 24154
+ 2316 0
+ 0 2316
= 24214 24215
spec 18 10483 2813
spec 24216 24154 24217
* 10483 4834
+ 23210 24219
* 2316 54
* 2316 3902
+ 24221 24222
= 24223 0
+ 10483 24219
+ 2316 24222
= 24226 24214
= 24222 0
* 0 24152
* 8 24229
* 8 22926
* 20 24231
= 24232 0
* 67 24152
spec 23219 24152 23220
* 62 24152
* 72 22926
* 0 22926
= 24237 24238
refl 24236
law 24240
subst 24239 62 67 19143 24241
= 0 24237
spec 12041 0 12042
spec 87 24152 24244
subst 24243 24236 24230 24245 24241
subst 24233 24236 24234 24242 24246
subst 24233 24234 24154 24235 24247
* 20 4834
* 8 24249
* 130 3902
* 20 24251
= 24252 73
= 24251 0
* 4834 20
spec 11960 20 11961
* 73 20
* 166 130
= 24258 2660
refl 24257
law 24260
subst 24259 73 4834 10680 24261
= 0 24258
spec 11972 20 11977
subst 24263 24257 24249 24264 24261
subst 24254 24257 24255 24262 24265
subst 24254 24255 24229 24256 24266
refl 24250
law 24268
subst 24253 24249 24229 24267 24269
spec 12040 4834 12043
subst 24228 24250 24230 24270 24271
subst 24228 24230 24154 24248 24272
refl 24225
law 24274
subst 24227 24219 24154 24273 24275
+ 0 24222
= 24223 24277
spec 56 10483 2813
refl 24220
law 24280
subst 24278 23210 10483 24279 24281
subst 24224 24225 24213 24276 24282
* 2316 252
+ 24221 12038
= 24284 24285
* 10782 11
+ 15917 15940
= 24287 24288
all 24289
spec 77 10483 2813
spec 24290 54 24291
spec 24286 4834 24292
subst 24212 24220 24213 24283 24293
subst 24212 24213 24169 24218 24294
refl 24209
law 24296
subst 24211 24203 24169 24295 24297
+ 0 24206
= 24207 24299
= 24205 0
* 54 4834
+ 3665 24302
* 54 3902
+ 3665 24304
= 24305 0
+ 54 24302
+ 54 24304
= 24308 252
spec 59 4834 2813
refl 24307
law 24311
subst 24309 24302 4834 24310 24312
+ 0 24304
= 24305 24314
refl 24303
law 24316
subst 24315 3665 54 3670 24317
subst 24306 24307 24163 24313 24318
spec 13585 4834 13586
subst 24301 24303 24163 24319 24320
refl 24204
law 24322
subst 24300 24202 24163 24321 24323
subst 24208 24209 24170 24298 24324
* 24165 0
+ 58 12038
= 24326 24327
spec 3656 10483 3657
spec 24328 24163 24329
subst 24168 24204 24170 24325 24330
subst 24168 24170 24157 24201 24331
* 24162 1039
* 24165 24146
= 24334 24326
= 24146 0
+ 4834 54
+ 0 3902
= 24182 24338
spec 18 4834 2813
spec 24339 54 24340
s 4834
+ 3902 54
= 0 24343
= 24343 0
+ 4834 1
s 24346
+ 3902 1
s 24348
= 24349 211
add0 4834
law 24351
refl 24347
law 24353
subst 24350 24346 4834 24352 24354
addS 4834 1
law 24356
subst 24345 24347 24342 24355 24357
refl 24337
law 24359
subst 24344 24337 24342 24358 24360
= 24146 211
refl 1039
law 24363
subst 24362 73 4834 10680 24364
subst 24336 24342 24337 24361 24365
subst 24336 24337 24163 24341 24366
refl 24333
law 24368
subst 24335 1039 24163 24367 24369
* 0 24146
= 24159 24371
= 24158 0
+ 10483 54
spec 24216 54 24217
s 10483
+ 2316 54
= 0 24377
= 24377 0
+ 10483 1
s 24380
+ 2316 1
s 24382
= 24383 211
add0 10483
law 24385
refl 24381
law 24387
subst 24384 24380 10483 24386 24388
addS 10483 1
law 24390
subst 24379 24381 24376 24389 24391
refl 24374
law 24393
subst 24378 24374 24376 24392 24394
= 24158 211
refl 1044
law 24397
subst 24396 72 10483 10487 24398
subst 24373 24376 24374 24395 24399
subst 24373 24374 24162 24375 24400
refl 1045
law 24402
subst 24372 1044 24162 24401 24403
subst 24161 24333 24164 24370 24404
subst 24161 24164 24157 24332 24405
subst 24160 1045 24157 24406 24403
+ 24156 54
+ 3902 2316
+ 24171 24409
+ 24410 54
= 24411 0
+ 54 24155
+ 24154 24413
+ 24171 252
+ 54 24180
= 24415 24416
* 20 22948
+ 24418 11
+ 24418 0
+ 8 24420
= 24419 24421
all 24422
spec 37 24154 2813
spec 24423 54 24424
spec 24417 24155 24425
+ 24155 54
+ 24154 24427
+ 24409 54
+ 24171 24429
= 24430 24180
= 24429 0
+ 4834 24162
+ 3902 252
= 24434 24197
spec 24189 54 24190
spec 24435 10483 24436
+ 4834 24374
+ 3902 24377
= 24439 24182
refl 24438
law 24441
subst 24440 24374 24162 24375 24442
+ 24409 0
+ 3902 24214
= 24444 24445
+ 2311 8
+ 24447 0
= 24448 24185
all 24449
spec 26 4834 2813
spec 24450 10483 24451
spec 24446 54 24452
subst 24432 24438 24433 24443 24453
subst 24432 24433 24413 24437 24454
refl 24428
law 24456
subst 24431 24427 24413 24455 24457
+ 24410 0
+ 24171 24444
= 24459 24460
+ 24418 8
+ 24462 0
= 24463 24419
all 24464
spec 26 24154 2813
spec 24465 24155 24466
spec 24461 54 24467
subst 24412 24428 24414 24458 24468
subst 24412 24414 24157 24426 24469
s 24156
= 0 24411
+ 24156 1
s 24473
+ 24410 1
s 24475
= 24476 211
add0 24156
law 24478
refl 24474
law 24480
subst 24477 24473 24156 24479 24481
addS 24156 1
law 24483
subst 24412 24474 24471 24482 24484
refl 24408
law 24486
subst 24472 24408 24471 24485 24487
= 24150 211
= 24149 0
* 0 10483
+ 24491 8
+ 0 24492
* 20 24493
* 8 2316
+ 24495 20
+ 8 24496
* 130 24497
= 24498 0
* 20 24492
+ 73 24500
* 130 24496
+ 166 24502
= 24503 0
+ 4834 24500
+ 3902 24502
= 24506 24182
= 24502 0
* 20 24491
+ 24509 72
* 130 24495
+ 24511 312
= 24512 0
+ 24154 72
+ 24171 312
= 24515 24180
refl 24514
law 24517
subst 24516 72 10483 10487 24518
+ 0 312
= 24512 24520
= 24511 0
* 20 10483
* 0 24523
* 8 23579
= 24525 62
= 23579 0
* 10483 20
spec 12040 20 12043
* 72 20
= 23585 2660
refl 24530
law 24532
subst 24531 72 10483 10487 24533
= 0 23585
spec 12053 20 12054
subst 24535 24530 24523 24536 24533
subst 24527 24530 24528 24534 24537
subst 24527 24528 24153 24529 24538
refl 24524
law 24540
subst 24526 24523 24153 24539 24541
* 4834 10483
spec 11960 10483 11961
* 73 10483
* 166 2316
= 24546 15874
refl 24545
law 24548
subst 24547 73 4834 10680 24549
= 0 24546
spec 11972 10483 11977
subst 24551 24545 24509 24552 24549
subst 24522 24545 24543 24550 24553
subst 24522 24543 24524 24544 24554
subst 24522 24524 24154 24542 24555
refl 24510
law 24557
subst 24521 24509 24154 24556 24558
subst 24513 24514 24169 24519 24559
+ 24495 0
* 130 24561
+ 24511 346
= 24562 24563
spec 5847 24491 5848
spec 24564 8 24565
subst 24508 24510 24169 24560 24566
refl 24505
law 24568
subst 24507 24500 24169 24567 24569
+ 0 24502
= 24503 24571
refl 24501
law 24573
subst 24572 73 4834 10680 24574
subst 24504 24505 24175 24570 24575
spec 5847 0 5848
spec 4738 24492 24577
subst 24499 24501 24175 24576 24578
subst 24499 24175 24156 24192 24579
= 24149 346
= 24148 0
+ 24492 0
+ 24496 8
= 24584 0
+ 24491 16
+ 24495 11
+ 8 24561
= 24587 24588
* 20 10782
+ 24590 11
+ 24590 0
+ 8 24592
= 24591 24593
all 24594
spec 37 24491 2813
spec 24595 0 24596
spec 24589 8 24597
+ 24491 11
+ 24495 21
= 24600 24561
refl 24599
law 24602
subst 24601 11 16 22540 24603
+ 24496 0
+ 24495 28
= 24605 24606
+ 24590 8
+ 24608 0
= 24609 24591
all 24610
spec 26 24491 2813
spec 24611 8 24612
spec 24607 0 24613
subst 24585 24599 24586 24604 24614
subst 24585 24586 24493 24598 24615
= 24148 16
= 24147 0
* 8 24163
* 20 24166
= 24620 0
+ 8 24491
spec 21729 24491 21730
* 8 4834
+ 3401 24624
* 20 3902
+ 3402 24626
= 24627 0
+ 8 24624
+ 20 24626
= 24630 28
= 24626 0
* 67 20
spec 23219 20 23220
* 62 20
* 72 130
= 24636 2660
refl 24635
law 24638
subst 24637 62 67 19143 24639
= 0 24636
spec 87 20 24244
subst 24641 24635 24624 24642 24639
subst 24632 24635 24633 24640 24643
subst 24632 24633 24491 24634 24644
refl 24629
law 24646
subst 24631 24624 24491 24645 24647
+ 0 24626
= 24627 24649
refl 24625
law 24651
subst 24650 3401 8 3404 24652
subst 24628 24629 24622 24648 24653
spec 4735 4834 4741
subst 24621 24625 24622 24654 24655
subst 24621 24622 24492 24623 24656
= 24147 73
refl 1040
law 24659
subst 24658 1039 24163 24367 24660
subst 24618 24619 24492 24657 24661
refl 1041
law 24663
subst 24617 1040 24492 24662 24664
subst 24582 24583 24493 24616 24665
refl 1042
law 24667
subst 24581 1041 24493 24666 24668
subst 24490 24494 24156 24580 24669
refl 1043
law 24671
subst 24489 1042 24156 24670 24672
subst 24151 24471 24408 24488 24673
subst 24151 24408 24157 24470 24674
subst 24151 24157 1045 24407 24675
gen 24676
gen 24677
gen 24678
mp 1049 24145 24679
intro 24680
* 9096 8
* 20223 0
s 24683
= 24682 24684
imp 24685 92
all 24686
imp 24687 92
imp 24688 92
all 24689
imp 24690 92
= 61 504
imp 24692 92
all 24693
spec 20874 211 2813
spec 262 0 2813
mp 262 24695 24696
= 131 145
imp 24698 92
all 24699
imp 24700 92
spec 11169 130 11178
+ 211 8
= 24703 20
spec 284 8 2813
+ 9 20
= 24706 0
+ 54 16
+ 186 8
= 0 24709
= 24709 0
+ 8591 8
= 24712 0
+ 54 21
= 24714 252
refl 8594
law 24716
subst 24715 11 16 22540 24717
+ 8591 0
= 24719 8562
spec 13553 8 13554
spec 24720 0 24721
subst 24713 8594 24708 24718 24722
= 24709 16
= 186 0
spec 21729 54 21730
= 0 8599
= 8599 0
s 8543
= 24729 211
add0 8
law 24731
refl 3424
law 24733
subst 24730 3423 8 24732 24734
addS 8 1
law 24736
subst 24728 3424 9 24735 24737
refl 2823
law 24739
subst 24727 2823 9 24738 24740
subst 24725 2823 3652 24726 24741
refl 10
law 24743
subst 24724 9 3652 24742 24744
subst 24711 13551 24708 24723 24745
subst 24710 10 24708 24746 24744
+ 252 8
spec 13553 0 13554
spec 13552 8 24749
= 24706 45
refl 24703
law 24752
subst 24751 211 252 3435 24753
subst 24707 24748 24708 24750 24754
subst 24707 24708 10 24747 24755
subst 24707 10 20 2813 24756
mp 24704 24705 24757
intro 24758
mp 286 24702 24759
mp 24701 24760 2813
mp 311 24697 24761
* 9408 8
s 24068
= 24763 24764
imp 24765 92
all 24766
imp 24767 92
imp 24768 92
all 24769
imp 24770 92
* 9096 0
* 9095 9095
* 9095 24773
s 24774
= 24772 24775
imp 24776 92
all 24777
= 252 9095
imp 24779 92
all 24780
imp 24781 92
spec 989 1017 2813
= 252 510
imp 24784 92
all 24785
imp 24786 92
imp 256 24787
imp 21915 24788
spec 915 186 2813
spec 24789 504 24790
mp 21911 24791 21946
mp 11252 24792 2813
mp 24782 24783 24793
* 9748 8
s 24053
= 24795 24796
imp 24797 92
all 24798
imp 24799 92
imp 24800 92
all 24801
imp 24802 92
* 502 20
* 502 9407
* 24804 24805
+ 24806 8
* 9408 24807
= 24808 24764
imp 24809 92
all 24810
imp 24811 92
* 264 9095
* 3366 24813
+ 24814 0
spec 24801 24815 2813
* 9096 24815
* 20223 24814
s 24818
= 24817 24819
spec 24810 24814 2813
= 24808 0
* 9096 24814
+ 24823 24772
* 9408 24806
+ 24825 24763
= 24826 0
+ 24823 24775
* 9407 9407
* 9407 24829
s 24830
+ 24825 24831
= 24832 0
* 1137 24814
s 24834
+ 24823 24835
* 12649 24806
s 24837
+ 24825 24838
= 24839 0
+ 9096 1137
* 24841 24814
s 24842
+ 9408 12649
* 24844 24806
s 24845
* 0 24806
s 24847
= 24846 24848
= 0 20252
= 20252 0
+ 264 186
* 24852 761
s 24853
+ 502 264
* 24855 1143
s 24856
= 24857 0
+ 9095 1137
s 24859
= 0 24844
+ 9408 0
+ 9407 0
s 24863
= 24862 24864
spec 14 9095 2813
spec 24865 1137 24866
refl 24841
law 24868
subst 24861 24841 24860 24867 24869
= 24857 211
* 24855 0
+ 513 269
= 24872 24873
+ 505 8
* 24875 0
+ 9475 62
= 24876 24877
all 24878
spec 83 264 2813
spec 24879 186 24880
spec 24874 761 24881
refl 24854
law 24883
subst 24871 24853 24859 24882 24884
subst 24858 24860 24841 24870 24885
s 5606
= 20252 24887
+ 264 20
s 24889
= 0 24855
addS 264 20
law 24892
refl 24852
law 24894
subst 24891 24852 24890 24893 24895
= 505 211
+ 502 130
= 0 24898
refl 24889
law 24900
subst 24899 24889 145 2813 24901
refl 502
law 24903
subst 24897 145 24889 24902 24904
subst 22508 24890 24852 24896 24905
refl 20223
law 24907
subst 24888 502 24852 24906 24908
subst 24851 24854 24841 24886 24909
subst 24850 20223 24841 24910 24908
refl 24843
law 24912
subst 24849 24841 20223 24911 24913
+ 24823 24834
s 24915
+ 24825 24837
s 24917
= 24918 211
= 0 24845
* 24844 0
* 9408 0
* 12649 0
+ 24922 24923
= 24921 24924
+ 9748 8
* 24926 0
* 9748 0
+ 24928 62
= 24927 24929
all 24930
spec 83 9096 2813
spec 24931 1137 24932
spec 24925 24814 24933
refl 24842
law 24935
subst 24920 24842 24915 24934 24936
refl 24916
law 24938
subst 24919 24915 24842 24937 24939
addS 24823 24834
law 24941
subst 24840 24916 24843 24940 24942
subst 24840 24843 24819 24914 24943
+ 24825 211
= 24832 24945
= 0 24837
= 24837 0
* 186 3366
* 761 24813
* 24949 24950
* 1143 24805
* 0 24952
= 24953 24830
* 264 24804
= 0 24955
= 24955 0
* 186 8
* 264 24958
* 264 20
* 502 24960
= 24961 513
refl 24959
law 24963
subst 24962 24958 761 2813 24964
+ 24495 3902
+ 10483 24966
+ 8 24967
= 0 24961
= 24961 0
+ 8 10483
* 15523 24971
* 15597 22929
= 24973 0
+ 24971 24966
+ 22929 0
+ 20 24214
= 24976 24977
spec 4661 10483 4662
spec 24978 24966 24979
* 54 24971
* 130 24971
+ 24981 24982
* 54 22929
* 145 22929
+ 24984 24985
= 24986 0
+ 24971 24982
+ 22929 24985
= 24989 24976
= 24985 0
+ 3902 24495
+ 0 2311
= 24186 24993
spec 18 3902 2813
spec 24994 24495 24995
* 130 10483
+ 166 24997
* 145 2316
+ 164 24999
= 25000 0
+ 3902 24997
+ 2311 24999
= 25003 24186
= 24999 0
* 8 312
* 20 530
= 25007 73
refl 25006
law 25009
subst 25008 312 2316 15885 25010
* 3902 20
spec 16011 20 16012
* 166 20
* 164 130
= 25015 2660
refl 25014
law 25017
subst 25016 166 3902 16015 25018
= 0 25015
spec 16021 20 16022
subst 25020 25014 24997 25021 25018
subst 25005 25014 25012 25019 25022
subst 25005 25012 25006 25013 25023
subst 25005 25006 24495 25011 25024
refl 25002
law 25026
subst 25004 24997 24495 25025 25027
+ 0 24999
= 25000 25029
refl 24998
law 25031
subst 25030 166 3902 16015 25032
subst 25001 25002 24992 25028 25033
* 145 28
+ 164 477
= 25035 25036
* 504 11
+ 595 598
= 25038 25039
all 25040
spec 77 130 2813
spec 25041 8 25042
spec 25037 10483 25043
subst 24991 24998 24992 25034 25044
subst 24991 24992 24966 24996 25045
refl 24988
law 25047
subst 24990 24982 24966 25046 25048
+ 0 24985
= 24986 25050
= 24984 0
+ 1353 19166
+ 3631 23657
= 25054 0
+ 8 19166
+ 20 23657
= 25057 28
spec 59 10483 2813
refl 25056
law 25060
subst 25058 19166 10483 25059 25061
+ 0 23657
= 25054 25063
refl 25053
law 25065
subst 25064 1353 8 4678 25066
subst 25055 25056 24971 25062 25067
spec 4690 10483 4696
subst 25052 25053 24971 25068 25069
refl 24983
law 25071
subst 25051 24981 24971 25070 25072
subst 24987 24988 24975 25049 25073
spec 23763 24971 23764
subst 24974 24983 24975 25074 25075
subst 24974 24975 24968 24980 25076
* 15523 24958
* 15597 24960
= 25079 23761
= 24960 0
* 8591 8
* 15523 20
= 25083 0
+ 1353 72
+ 3631 312
= 25086 0
+ 8 72
+ 20 312
= 25089 28
refl 25088
law 25091
subst 25090 72 10483 10487 25092
= 25086 24520
refl 25085
law 25095
subst 25094 1353 8 4678 25096
subst 25087 25088 24971 25093 25097
= 23743 23746
spec 3656 20 3657
spec 25099 8 25100
subst 25084 25085 24971 25098 25101
= 24960 4834
= 264 0
= 0 8601
= 8601 0
= 15659 211
add0 20
law 25108
refl 24729
law 25110
subst 25107 8543 20 25109 25111
addS 20 1
law 25113
subst 25106 24729 186 25112 25114
refl 8599
law 25116
subst 25105 8599 186 25115 25117
subst 25104 8599 8591 8604 25118
refl 24958
law 25120
subst 25103 186 8591 25119 25121
subst 25081 25082 24971 25102 25122
refl 25078
law 25124
subst 25080 24958 24971 25123 25125
* 0 24960
= 24961 25127
subst 25128 264 15523 15672 24964
subst 24970 25078 24972 25126 25129
subst 24970 24972 24968 25077 25130
subst 24969 24959 24968 25131 24964
+ 8 3902
* 8591 25133
+ 20 2311
* 15523 25135
= 25136 0
+ 10483 24495
+ 25133 25138
+ 2316 24590
+ 25135 25140
= 25141 0
+ 3902 25138
+ 8 25143
+ 2311 25140
+ 20 25145
= 25146 28
= 25145 0
+ 10483 24992
+ 2311 24590
+ 2316 25150
= 25151 24214
refl 25149
law 25153
subst 25152 24992 24966 24996 25154
+ 2311 24214
+ 2316 24186
= 25156 25157
+ 1411 11
+ 1411 0
+ 8 25160
= 25159 25161
all 25162
spec 37 3902 2813
spec 25163 10483 25164
spec 25158 24495 25165
subst 25148 25149 24967 25155 25166
refl 25144
law 25168
subst 25147 25143 24967 25167 25169
+ 25135 0
+ 20 24186
= 25171 25172
spec 4661 3902 4662
spec 25173 25138 25174
subst 25142 25144 24968 25170 25175
* 54 25133
* 20 25133
+ 25177 25178
* 54 25135
* 130 25135
+ 25180 25181
= 25182 0
+ 25133 25178
+ 25135 25181
= 25185 25171
= 25181 0
+ 72 24626
* 130 2311
+ 312 25189
= 25190 0
+ 10483 24626
+ 2316 25189
= 25193 24214
= 25189 0
* 10483 130
spec 12040 130 12043
* 312 145
= 25198 3905
refl 24636
law 25200
subst 25199 72 10483 10487 25201
= 0 25198
spec 12053 130 12054
subst 25203 24636 24626 25204 25201
subst 25195 24636 25196 25202 25205
subst 25195 25196 24495 25197 25206
refl 25192
law 25208
subst 25194 24626 24495 25207 25209
+ 0 25189
= 25190 25211
refl 25188
law 25213
subst 25212 72 10483 10487 25214
subst 25191 25192 25138 25210 25215
* 130 28
+ 312 346
= 25217 25218
spec 5847 8 5848
spec 25219 3902 25220
subst 25187 25188 25138 25216 25221
refl 25184
law 25223
subst 25186 25178 25138 25222 25224
+ 0 25181
= 25182 25226
= 25180 0
+ 1353 24304
* 54 2311
+ 3631 25230
= 25231 0
+ 8 24304
+ 20 25230
= 25234 28
spec 59 3902 2813
refl 25233
law 25237
subst 25235 24304 3902 25236 25238
+ 0 25230
= 25231 25240
refl 25229
law 25242
subst 25241 1353 8 4678 25243
subst 25232 25233 25133 25239 25244
spec 4690 3902 4696
subst 25228 25229 25133 25245 25246
refl 25179
law 25248
subst 25227 25177 25133 25247 25249
subst 25183 25184 25139 25225 25250
spec 25099 25133 25100
subst 25137 25179 25139 25251 25252
subst 25137 25139 24968 25176 25253
* 8591 3366
* 15523 24804
= 25256 23743
= 24804 0
* 15523 8
* 15597 20
= 25260 0
+ 1353 166
+ 3631 164
= 25263 0
+ 8 166
+ 20 164
= 25266 28
refl 25265
law 25268
subst 25267 166 3902 16015 25269
+ 0 164
= 25263 25271
refl 25262
law 25273
subst 25272 1353 8 4678 25274
subst 25264 25265 25133 25270 25275
spec 23763 8 23764
subst 25261 25262 25133 25276 25277
= 24804 4834
refl 3366
law 25280
subst 25279 264 15523 15672 25281
subst 25258 25259 25133 25278 25282
refl 25255
law 25284
subst 25257 3366 25133 25283 25285
* 0 24804
= 24955 25287
refl 24949
law 25289
subst 25288 186 8591 25119 25290
subst 24957 25255 25134 25286 25291
subst 24957 25134 24968 25254 25292
subst 24957 24968 24959 25132 25293
subst 24957 24959 9095 24965 25294
subst 24956 24949 9095 25295 25290
* 9407 0
= 25297 24830
= 0 24952
= 24952 0
* 761 264
* 25301 9095
* 1143 502
* 25303 9407
* 0 9407
= 25304 25305
spec 11904 264 11905
refl 25302
law 25308
subst 25306 25301 9095 25307 25309
= 0 25304
* 25303 0
* 1143 513
= 25312 25313
spec 11931 264 11932
spec 25314 9095 25315
subst 25311 25302 24950 25316 25309
subst 25300 25302 24773 25310 25317
refl 24950
law 25319
subst 25299 24950 24773 25318 25320
refl 24774
law 25322
subst 25298 24773 24950 25321 25323
subst 24954 9095 24949 25296 25324
* 24804 0
* 12649 25326
* 24955 11286
= 25327 25328
* 20207 62
* 510 11430
= 25330 25331
all 25332
* 7104 62
* 1505 73
= 25334 25335
all 25336
all 25337
spec 996 186 2813
spec 25338 761 25339
spec 25333 3366 25340
spec 25329 24813 25341
subst 24948 24951 24774 25325 25342
refl 24834
law 25344
subst 24947 24834 24774 25343 25345
refl 24828
law 25347
subst 24946 24774 24834 25346 25348
subst 24833 24836 24819 24944 25349
+ 24825 0
= 24826 25351
refl 24824
law 25353
subst 25352 24772 24775 2813 25354
subst 24827 24828 24819 25350 25355
+ 24806 0
* 9408 25357
+ 24825 24922
= 25358 25359
* 9748 11
+ 24795 24928
= 25361 25362
all 25363
spec 77 9096 2813
spec 25364 24814 25365
spec 25360 0 25366
subst 24822 24824 24819 25356 25367
mp 24820 24821 25368
intro 25369
mp 24812 24816 25370
intro 25371
mp 24803 2813 25372
intro 25373
gen 25374
mp 24778 24794 25375
intro 25376
dne 25377
mp 24771 2813 25378
intro 25379
gen 25380
mp 24694 24762 25381
intro 25382
dne 25383
mp 24691 2813 25384
intro 25385
gen 25386
mp 368 2813 25387
intro 25388
dne 25389
intro 25390
intro 25391
intro 25392
intro 25393
gen 25394
gen 25395
gen 25396
gen 25397
mp 1038 24681 25398
intro 25399
* 530 72
= 25401 0
* 130 86
* 130 72
* 145 25404
= 25405 0
* 130 23218
* 164 166
= 0 25408
spec 16021 73 16022
refl 992
law 25411
subst 25409 992 25407 25410 25412
= 25405 477
= 25404 0
* 20 166
= 0 25416
= 25416 0
= 25416 73
refl 23218
law 25420
subst 25419 73 4834 10680 25421
subst 25418 24624 24491 24645 25422
subst 25417 23218 24491 25423 25421
* 20 67
= 24997 0
= 25006 62
refl 19190
law 25428
subst 25427 72 10483 10487 25429
* 4834 8
spec 11960 8 11961
* 73 8
= 25014 4834
refl 25433
law 25435
subst 25434 73 4834 10680 25436
= 0 25014
spec 11972 8 11977
subst 25438 25433 25425 25439 25436
subst 25426 25433 25431 25437 25440
subst 25426 25431 19190 25432 25441
subst 25426 19190 24491 25430 25442
= 25404 346
refl 86
law 25445
subst 25444 62 67 19143 25446
subst 25415 25425 24491 25443 25447
subst 25415 24491 23218 25424 25448
refl 25403
law 25450
subst 25414 86 23218 25449 25451
subst 25406 25407 992 25413 25452
spec 23593 62 23594
subst 25402 25403 992 25453 25454
gen 25455
gen 25456
gen 25457
gen 25458
mp 997 25400 25459
intro 25460
spec 257 0 2813
mp 256 25462 2813
* 20 24152
s 25464
= 16128 25465
imp 25466 92
all 25467
imp 25468 92
s 62
* 9 25470
= 25471 984
spec 25467 25470 2813
s 67
* 211 25474
* 0 0
* 0 25476
s 25477
= 25475 25478
subst 364 8 211 2813 3621
* 9 8
s 25481
* 17026 25482
= 25483 0
+ 25476 25477
+ 25476 25485
+ 25476 25486
+ 0 25487
+ 0 25488
+ 0 25489
+ 54 25490
+ 54 25491
* 211 211
* 211 25493
s 25494
* 9 9
* 9 25496
s 25497
= 0 25498
= 25498 0
+ 25491 54
+ 982 983
+ 982 25502
+ 982 25503
+ 8 25504
+ 8 25505
+ 8 25506
+ 54 25507
+ 25508 54
= 25509 0
+ 25490 54
+ 54 25511
+ 25507 54
+ 54 25513
= 25514 252
= 25513 0
+ 54 25489
+ 0 25517
spec 8595 25489 8597
+ 25489 54
+ 0 25520
+ 25506 54
+ 8 25522
= 25523 11
= 25522 0
+ 54 25488
+ 0 25526
spec 8595 25488 8597
+ 25488 54
+ 0 25529
+ 25505 54
+ 8 25531
= 25532 11
= 25531 0
+ 54 25487
+ 0 25535
spec 8595 25487 8597
+ 25487 54
+ 0 25538
+ 25504 54
+ 8 25540
= 25541 11
= 25540 0
+ 54 25486
+ 25476 25544
+ 982 252
+ 982 0
+ 54 25547
= 25546 25548
+ 24152 11
+ 24152 0
+ 8 25551
= 25550 25552
all 25553
spec 37 25476 2813
spec 25554 54 25555
spec 25549 25486 25556
+ 25486 54
+ 25476 25558
+ 25503 54
+ 982 25560
= 25561 25547
= 25560 0
+ 54 25485
+ 25476 25564
spec 25549 25485 25556
+ 25485 54
+ 25476 25567
+ 25502 54
+ 982 25569
= 25570 25547
= 25569 0
+ 54 25477
+ 25476 25573
spec 25549 25477 25556
+ 25477 54
+ 25476 25576
+ 983 54
+ 982 25578
= 25579 25547
+ 983 0
+ 0 983
= 25581 25582
spec 18 25477 2813
spec 25583 54 25584
refl 25577
law 25586
subst 25580 25576 25573 25585 25587
+ 25502 0
+ 982 25581
= 25589 25590
+ 24152 8
+ 25592 0
= 25593 25550
all 25594
spec 26 25476 2813
spec 25595 25477 25596
spec 25591 54 25597
subst 25572 25577 25574 25588 25598
subst 25572 25574 25564 25575 25599
refl 25568
law 25601
subst 25571 25567 25564 25600 25602
+ 25503 0
+ 982 25589
= 25604 25605
spec 25595 25485 25596
spec 25606 54 25607
subst 25563 25568 25565 25603 25608
subst 25563 25565 25544 25566 25609
refl 25559
law 25611
subst 25562 25558 25544 25610 25612
+ 25504 0
+ 982 25604
= 25614 25615
spec 25595 25486 25596
spec 25616 54 25617
subst 25543 25559 25545 25613 25618
subst 25543 25545 25535 25557 25619
refl 25539
law 25621
subst 25542 25538 25535 25620 25622
+ 25505 0
+ 8 25614
= 25624 25625
spec 25 25487 4893
spec 25626 54 25627
subst 25534 25539 25536 25623 25628
subst 25534 25536 25526 25537 25629
refl 25530
law 25631
subst 25533 25529 25526 25630 25632
+ 25506 0
+ 8 25624
= 25634 25635
spec 25 25488 4893
spec 25636 54 25637
subst 25525 25530 25527 25633 25638
subst 25525 25527 25517 25528 25639
refl 25521
law 25641
subst 25524 25520 25517 25640 25642
+ 25507 0
+ 8 25634
= 25644 25645
spec 25 25489 4893
spec 25646 54 25647
subst 25516 25521 25518 25643 25648
subst 25516 25518 25491 25519 25649
refl 25512
law 25651
subst 25515 25511 25491 25650 25652
+ 25508 0
+ 54 25644
= 25654 25655
spec 13553 25490 13554
spec 25656 54 25657
subst 25510 25512 25492 25653 25658
s 25491
= 0 25509
+ 25491 1
s 25662
+ 25508 1
s 25664
= 25665 211
add0 25491
law 25667
refl 25663
law 25669
subst 25666 25662 25491 25668 25670
addS 25491 1
law 25672
subst 25510 25663 25660 25671 25673
refl 25501
law 25675
subst 25661 25501 25660 25674 25676
= 25498 211
= 25497 0
+ 0 25476
+ 0 25680
+ 54 25681
* 252 25682
+ 8 982
+ 8 25684
+ 54 25685
* 3652 25686
= 25687 0
+ 0 25486
+ 25682 25689
+ 8 25503
+ 25686 25691
= 25692 0
+ 25681 25689
+ 54 25694
+ 25685 25691
+ 54 25696
= 25697 252
= 25696 0
+ 25680 25689
+ 0 25700
+ 25684 25691
+ 8 25702
= 25703 11
= 25702 0
+ 25476 25689
+ 0 25706
+ 982 25691
+ 8 25708
= 25709 11
+ 982 11
+ 8 25547
= 25711 25712
spec 25554 0 25555
spec 25713 25486 25714
refl 25707
law 25716
subst 25710 25706 25488 25715 25717
+ 25684 0
= 25719 25712
spec 25 25476 4893
spec 25720 25689 25721
subst 25705 25707 25489 25718 25722
refl 25701
law 25724
subst 25704 25700 25489 25723 25725
+ 25685 0
+ 8 25719
= 25727 25728
spec 25 25680 4893
spec 25729 25689 25730
subst 25699 25701 25490 25726 25731
refl 25695
law 25733
subst 25698 25694 25490 25732 25734
+ 25686 0
+ 54 25727
= 25736 25737
spec 13553 25681 13554
spec 25738 25689 25739
subst 25693 25695 25491 25735 25740
* 54 25682
* 0 25682
+ 25742 25743
* 54 25686
* 8 25686
+ 25745 25746
= 25747 0
+ 25682 25743
+ 25686 25746
= 25750 25736
= 25746 0
* 0 25681
+ 55 25753
* 8 25685
+ 3401 25755
= 25756 0
+ 0 25753
+ 8 25755
= 25759 11
= 25755 0
* 0 25680
+ 25476 25762
* 8 25684
+ 982 25764
= 25765 25547
* 8 11
+ 982 62
= 25767 25768
spec 76 0 10417
spec 25769 25476 25770
refl 25763
law 25772
subst 25766 25762 25485 25771 25773
spec 25769 25680 25770
subst 25761 25763 25486 25774 25775
refl 25758
law 25777
subst 25760 25753 25486 25776 25778
+ 0 25755
= 25756 25780
refl 25754
law 25782
subst 25781 55 0 10404 25783
subst 25757 25758 25689 25779 25784
spec 10416 25681 10418
subst 25752 25754 25689 25785 25786
refl 25749
law 25788
subst 25751 25743 25689 25787 25789
+ 0 25746
= 25747 25791
= 25745 0
* 54 25681
+ 3665 25794
* 54 25685
+ 3665 25796
= 25797 0
+ 54 25794
+ 54 25796
= 25800 252
= 25796 0
* 54 25680
+ 58 25803
* 54 25684
+ 1353 25805
= 25806 0
+ 0 25803
+ 8 25805
= 25809 11
= 25805 0
* 54 25476
+ 58 25812
* 54 982
+ 1353 25814
= 25815 0
+ 0 25812
+ 8 25814
= 25818 11
spec 59 25476 2813
refl 25817
law 25821
subst 25819 25812 25476 25820 25822
+ 0 25814
= 25815 25824
refl 25813
law 25826
subst 25825 58 0 4920 25827
subst 25816 25817 25680 25823 25828
spec 4693 25476 4925
subst 25811 25813 25680 25829 25830
refl 25808
law 25832
subst 25810 25803 25680 25831 25833
+ 0 25805
= 25806 25835
refl 25804
law 25837
subst 25836 58 0 4920 25838
subst 25807 25808 25681 25834 25839
spec 4693 25680 4925
subst 25802 25804 25681 25840 25841
refl 25799
law 25843
subst 25801 25794 25681 25842 25844
+ 0 25796
= 25797 25846
refl 25795
law 25848
subst 25847 3665 54 3670 25849
subst 25798 25799 25682 25845 25850
spec 13585 25681 13586
subst 25793 25795 25682 25851 25852
refl 25744
law 25854
subst 25792 25742 25682 25853 25855
subst 25748 25749 25690 25790 25856
spec 3656 0 3657
spec 3655 25682 25858
subst 25688 25744 25690 25857 25859
subst 25688 25690 25491 25741 25860
* 252 25493
* 3652 25496
= 25863 3653
= 25496 0
* 252 252
* 3652 3652
= 25867 0
+ 252 25680
spec 13552 25680 24749
* 0 252
+ 13583 25871
* 54 3652
* 8 3652
+ 25873 25874
= 25875 0
+ 252 25871
+ 3652 25874
= 25878 13551
= 25874 0
+ 55 25476
+ 3401 982
+ 0 982
= 25882 25883
refl 25881
law 25885
subst 25884 55 0 10404 25886
spec 10416 0 10418
subst 25880 25881 25680 25887 25888
refl 25877
law 25890
subst 25879 25871 25680 25889 25891
+ 0 25874
= 25875 25893
= 25873 0
+ 3665 1353
= 25896 0
+ 54 58
+ 54 1353
= 25899 252
refl 25898
law 25901
subst 25900 58 0 4920 25902
= 25896 4983
refl 13584
law 25905
subst 25904 3665 54 3670 25906
subst 25897 25898 252 25903 25907
spec 13585 0 13586
subst 25895 13584 252 25908 25909
refl 25872
law 25911
subst 25894 13583 252 25910 25912
subst 25876 25877 25869 25892 25913
spec 3655 252 25858
subst 25868 25872 25869 25914 25915
subst 25868 25869 25682 25870 25916
* 252 211
* 3652 9
= 25919 3653
refl 25918
law 25921
subst 25920 211 252 3435 25922
* 0 9
= 25496 25924
refl 25493
law 25926
subst 25925 211 252 3435 25927
subst 25865 25918 25866 25923 25928
subst 25865 25866 25682 25917 25929
refl 25862
law 25931
subst 25864 25493 25682 25930 25932
* 0 25496
= 25497 25934
refl 25494
law 25936
subst 25935 211 252 3435 25937
subst 25679 25862 25683 25933 25938
subst 25679 25683 25491 25861 25939
refl 25495
law 25941
subst 25678 25494 25491 25940 25942
subst 25500 25660 25501 25677 25943
subst 25500 25501 25492 25659 25944
subst 25499 25495 25492 25945 25942
+ 54 252
+ 54 25680
* 25947 25948
+ 54 3652
+ 54 25684
* 25950 25951
= 25952 0
+ 0 25689
+ 54 25954
+ 25948 25955
+ 8 25691
+ 54 25957
+ 25951 25958
= 25959 0
+ 25680 25955
+ 54 25961
+ 25684 25958
+ 54 25963
= 25964 252
= 25963 0
+ 25476 25955
+ 0 25967
+ 982 25958
+ 8 25969
= 25970 11
= 25969 0
+ 25476 25954
+ 54 25973
+ 982 25957
+ 54 25975
= 25976 252
= 25975 0
spec 25713 25689 25714
subst 25978 25707 25489 25718 25979
refl 25974
law 25981
subst 25977 25973 25489 25980 25982
spec 25549 25954 25556
subst 25972 25974 25517 25983 25984
refl 25968
law 25986
subst 25971 25967 25517 25985 25987
spec 25720 25955 25721
subst 25966 25968 25518 25988 25989
subst 25966 25518 25491 25519 25990
refl 25962
law 25992
subst 25965 25961 25491 25991 25993
+ 25951 0
+ 54 25719
= 25995 25996
spec 13553 25680 13554
spec 25997 25955 25998
subst 25960 25962 25492 25994 25999
* 54 25948
* 252 25948
+ 26001 26002
* 54 25951
* 3652 25951
+ 26004 26005
= 26006 0
+ 25948 26002
+ 25951 26005
= 26009 25995
= 26005 0
+ 0 25485
+ 25948 26012
+ 8 25502
+ 25951 26014
= 26015 0
+ 25680 26012
+ 54 26017
+ 25684 26014
+ 54 26019
= 26020 252
= 26019 0
+ 25476 26012
+ 0 26023
+ 982 26014
+ 8 26025
= 26026 11
spec 25713 25485 25714
refl 26024
law 26029
subst 26027 26023 25689 26028 26030
spec 25720 26012 25721
subst 26022 26024 25954 26031 26032
refl 26018
law 26034
subst 26021 26017 25954 26033 26035
spec 25997 26012 25998
subst 26016 26018 25955 26036 26037
* 0 25948
+ 26001 26039
* 8 25951
+ 26004 26041
= 26042 0
+ 25948 26039
+ 25951 26041
= 26045 25995
= 26041 0
+ 55 25762
+ 3401 25764
= 26049 0
+ 0 25762
+ 8 25764
= 26052 11
refl 26051
law 26054
subst 26053 25762 25485 25771 26055
+ 0 25764
= 26049 26057
refl 26048
law 26059
subst 26058 55 0 10404 26060
subst 26050 26051 26012 26056 26061
spec 10416 25680 10418
subst 26047 26048 26012 26062 26063
refl 26044
law 26065
subst 26046 26039 26012 26064 26066
+ 0 26041
= 26042 26068
= 26004 0
+ 3665 25803
+ 3665 25805
= 26072 0
+ 54 25803
+ 54 25805
= 26075 252
refl 26074
law 26077
subst 26076 25803 25680 25831 26078
= 26072 25835
refl 26071
law 26081
subst 26080 3665 54 3670 26082
subst 26073 26074 25948 26079 26083
spec 13585 25680 13586
subst 26070 26071 25948 26084 26085
refl 26040
law 26087
subst 26069 26001 25948 26086 26088
subst 26043 26044 26013 26067 26089
spec 3655 25948 25858
subst 26011 26040 26013 26090 26091
subst 26011 26013 25955 26038 26092
refl 26008
law 26094
subst 26010 26002 25955 26093 26095
+ 0 26005
= 26006 26097
refl 26003
law 26099
subst 26098 26001 25948 26086 26100
subst 26007 26008 25956 26096 26101
* 25950 0
+ 58 3653
= 26103 26104
spec 3656 252 3657
spec 26105 25948 26106
subst 25953 26003 25956 26102 26107
subst 25953 25956 25492 26000 26108
* 211 0
s 26110
* 25947 26111
* 25950 25482
= 26113 26103
= 25482 0
+ 25680 54
+ 25684 54
= 26117 0
+ 54 25476
+ 0 26119
spec 8595 25476 8597
+ 25476 54
+ 0 26122
+ 982 54
+ 8 26124
= 26125 11
= 25547 25883
spec 18 25476 2813
spec 26127 54 26128
refl 26123
law 26130
subst 26126 26122 26119 26129 26131
spec 25720 54 25721
subst 26118 26123 26120 26132 26133
subst 26118 26120 25948 26121 26134
s 25680
= 0 26117
+ 25680 1
s 26138
+ 25684 1
s 26140
= 26141 211
add0 25680
law 26143
refl 26139
law 26145
subst 26142 26138 25680 26144 26146
addS 25680 1
law 26148
subst 26118 26139 26136 26147 26149
refl 26116
law 26151
subst 26137 26116 26136 26150 26152
= 25482 211
= 25481 0
* 252 0
* 3652 8
= 26157 0
+ 58 25476
+ 1353 982
= 26160 25883
refl 26159
law 26162
subst 26161 58 0 4920 26163
spec 3655 0 25858
subst 26158 26159 25680 26164 26165
= 25481 67
refl 26110
law 26168
subst 26167 211 252 3435 26169
subst 26155 26156 25680 26166 26170
refl 26111
law 26172
subst 26154 26110 25680 26171 26173
subst 26115 26136 26116 26153 26174
subst 26115 26116 25948 26135 26175
refl 26112
law 26177
subst 26114 26111 25948 26176 26178
* 0 25482
= 25483 26180
s 211
= 17026 0
+ 252 54
+ 3652 54
= 26185 0
+ 54 2822
+ 54 2823
= 26188 252
refl 26187
law 26190
subst 26189 2822 252 3418 26191
spec 13552 54 24749
subst 26186 26187 25947 26192 26193
s 252
= 0 26185
+ 252 1
s 26197
+ 3652 1
s 26199
= 26200 211
add0 252
law 26202
refl 26198
law 26204
subst 26201 26197 252 26203 26205
addS 252 1
law 26207
subst 26186 26198 26195 26206 26208
refl 26184
law 26210
subst 26196 26184 26195 26209 26211
= 17026 211
refl 26182
law 26214
subst 26213 211 252 3435 26215
subst 26183 26195 26184 26212 26216
subst 26183 26184 25947 26194 26217
* 26182 26111
refl 26219
law 26220
subst 26181 26182 25947 26218 26221
subst 25484 26112 25949 26179 26222
subst 25484 25949 25492 26109 26223
subst 25484 25492 25495 25946 26224
subst 25479 211 8 25480 26225
mp 25472 25473 26226
intro 26227
mp 25469 2813 26228
intro 26229
gen 26230
mp 214 25463 26231
intro 26232
dne 26233
intro 26234
gen 26235
mp 990 25461 26236
intro 26237
imp 961 92
all 26239
= 21351 20
imp 26241 92
all 26242
imp 26243 92
imp 26244 92
imp 1215 26245
imp 26246 92
imp 26247 92
all 26248
imp 26249 92
* 211 8
spec 281 26251 2813
spec 26250 20 26252
imp 1223 92
all 26254
imp 26255 92
spec 26254 0 2813
imp 21358 1223
* 1018 0
+ 26259 8
= 26260 761
imp 26261 92
all 26262
imp 26263 92
imp 26264 92
imp 16364 26265
imp 26266 92
imp 26267 16373
all 26268
= 954 1143
imp 26270 92
all 26271
imp 26272 92
imp 26273 92
imp 952 26274
imp 26275 92
= 1143 963
imp 26277 92
all 26278
imp 26279 92
imp 26280 92
imp 952 26281
imp 26282 92
imp 26276 26283
all 26284
all 26285
spec 974 130 2813
spec 26286 20 26287
spec 26269 8 26288
spec 26258 0 26289
mp 961 26290 2813
mp 970 26257 26291
intro 26292
mp 26256 2813 26293
intro 26294
gen 26295
mp 26240 26253 26296
intro 26297
dne 26298
gen 26299
gen 26300
gen 26301
mp 981 26238 26302
intro 26303
mp 960 2813 21481
intro 26305
dne 26306
mp 952 2813 26307
mp 958 2813 2813
intro 26309
intro 26310
mp 960 2813 26311
intro 26312
dne 26313
spec 1097 0 2813
= 0 21494
subst 26316 954 145 2813 21504
subst 5914 954 963 21505 26317
mp 964 26315 26318
intro 26319
mp 1099 2813 26320
intro 26321
gen 26322
mp 957 26314 26323
intro 26324
dne 26325
mp 967 26308 26326
intro 26327
intro 26328
gen 26329
gen 26330
gen 26331
gen 26332
mp 975 26304 26333
intro 26334
= 11 264
imp 26336 92
all 26337
imp 26338 92
imp 26339 932
imp 256 26340
all 26341
imp 26342 936
imp 26343 92
imp 26344 92
imp 256 26345
imp 26346 92
imp 26347 92
all 26348
imp 26349 92
imp 944 26350
all 26351
imp 434 932
imp 256 26353
all 26354
imp 26355 218
imp 26356 92
imp 26357 92
imp 256 26358
imp 26359 92
imp 26360 92
all 26361
imp 26362 92
ind 944
= 62 186
imp 26365 92
all 26366
imp 26367 92
imp 434 26368
imp 256 26369
all 26370
imp 120 92
imp 26371 26372
imp 26373 92
imp 26374 92
imp 262 26375
imp 26376 92
spec 26361 211 2813
mp 262 2813 24696
= 252 1
imp 26380 92
all 26381
imp 26382 92
spec 199 1 2813
imp 126 256
imp 334 26385
all 26386
spec 143 54 2813
spec 26387 0 26388
spec 26386 1 26389
mp 256 26390 2813
mp 434 26391 2813
mp 26383 26384 26392
intro 26393
dne 26394
intro 26395
intro 26396
gen 26397
mp 26371 2813 26398
mp 120 26399 21333
intro 26400
mp 26374 26379 26401
intro 26402
mp 26377 26378 26403
intro 26404
mp 26363 26364 26405
= 11 502
imp 26407 92
all 26408
imp 26409 92
imp 26410 932
imp 256 26411
all 26412
imp 1234 92
imp 26413 26414
imp 26415 92
imp 26416 92
imp 256 26417
imp 26418 92
imp 26419 92
all 26420
imp 26421 92
* 8 186
= 252 26423
imp 26424 92
all 26425
imp 26426 92
* 20 264
= 62 26428
imp 26429 92
all 26430
imp 26431 92
imp 26339 26432
imp 256 26433
all 26434
= 131 26423
imp 26436 92
all 26437
imp 26438 92
imp 26439 92
imp 26435 26440
imp 26441 92
imp 26442 92
imp 26427 26443
imp 26444 92
spec 26420 25924 2813
= 252 186
imp 26447 92
all 26448
imp 26449 92
spec 914 9 7067
mp 256 26451 2813
spec 262 8 2813
mp 26450 26452 26453
mp 26427 2813 26454
= 0 186
imp 26456 92
spec 10259 186 10261
imp 1005 1053
imp 256 26459
spec 26460 0 2813
mp 256 26461 2813
spec 249 20 11162
spec 227 186 24033
mp 26339 26464 2813
mp 26457 26465 2813
mp 268 26463 26466
mp 928 26462 26467
mp 932 26458 26468
mp 26432 2813 26469
intro 26470
= 67 26423
spec 26430 8 2813
= 4834 26428
subst 389 0 186 2813 6537
* 0 264
= 269 26476
spec 69 186 2813
spec 26477 8 26478
subst 26474 186 0 26475 26479
mp 26472 26473 26480
intro 26481
mp 26432 2813 26482
intro 26483
mp 26457 26471 26484
intro 26485
dne 26486
intro 26487
intro 26488
gen 26489
mp 26435 2813 26490
= 11 26423
imp 26492 92
all 26493
imp 26494 92
spec 20610 0 20611
spec 21858 25924 26496
mp 139 26497 2813
spec 588 0 2813
spec 587 9 26499
mp 26450 26500 26453
mp 26495 26498 26501
mp 26439 26491 26502
intro 26503
mp 26442 26455 26504
intro 26505
mp 26445 26446 26506
intro 26507
intro 26508
mp 139 2813 2813
intro 26510
intro 26511
mp 937 2813 26512
intro 26513
dne 26514
mp 139 26509 26515
intro 26516
mp 935 2813 2813
intro 26518
intro 26519
mp 937 2813 26520
intro 26521
dne 26522
mp 935 26517 26523
intro 26524
mp 938 2813 2813
intro 26526
intro 26527
mp 940 2813 26528
intro 26529
dne 26530
mp 938 26525 26531
intro 26532
mp 940 2813 20762
intro 26534
dne 26535
mp 256 26533 26536
intro 26537
mp 941 26538 2813
mp 26422 2813 26539
intro 26540
gen 26541
mp 943 2813 26542
intro 26543
dne 26544
intro 26545
gen 26546
mp 26352 26406 26547
gen 26548
mp 946 26335 26549
intro 26550
= 477 312
imp 26552 92
all 26553
imp 26554 92
* 130 67
= 26556 72
spec 26553 67 2813
* 145 10483
= 26559 0
* 346 8
* 475 20
= 26562 4834
refl 26561
law 26564
subst 26563 346 20 2813 26565
= 0 26562
spec 11974 8 15908
subst 26567 26561 26556 26568 26565
subst 26560 26561 72 26566 26569
mp 26557 26558 26570
intro 26571
mp 26555 2813 26572
intro 26573
gen 26574
mp 439 2813 26575
intro 26576
dne 26577
intro 26578
gen 26579
gen 26580
gen 26581
mp 924 26551 26582
intro 26583
+ 3665 0
= 26585 72
imp 26586 92
all 26587
imp 26588 92
= 252 3665
imp 26590 92
all 26591
imp 26592 92
= 26585 8
imp 26594 92
all 26595
imp 26596 92
imp 26597 256
imp 26593 26598
spec 26387 3665 26388
spec 26599 62 26600
= 54 3665
imp 10319 256
spec 128 54 2813
spec 26603 3665 26604
= 0 3665
refl 3665
law 26607
subst 26606 3665 54 3670 26608
mp 26602 26605 26609
mp 26593 26601 26610
= 26585 166
imp 26612 92
all 26613
imp 26614 92
imp 256 26615
imp 307 26616
= 21926 475
imp 26618 92
all 26619
imp 26620 92
imp 126 26621
imp 1001 26622
all 26623
spec 21941 8 21942
spec 26624 54 26625
spec 26617 0 26626
mp 334 26627 2813
mp 256 26628 2813
mp 26589 26611 26629
intro 26630
intro 26631
gen 26632
gen 26633
mp 916 26584 26634
intro 26635
mp 867 10309 2813
mp 895 2813 26637
intro 26638
dne 26639
intro 26640
mp 903 2813 26641
mp 421 17959 2813
intro 26643
intro 26644
mp 904 26642 26645
intro 26646
gen 26647
mp 908 26636 26648
intro 26649
imp 388 209
= 2169 20
imp 26652 92
imp 398 26653
imp 26654 92
imp 26655 92
all 26656
imp 26657 92
imp 394 26658
imp 26659 92
imp 26651 26660
imp 26661 92
imp 26662 92
all 26663
spec 342 0 2813
spec 341 387 26665
imp 388 364
= 400 130
imp 26668 92
all 26669
imp 26670 92
imp 26671 92
imp 398 26672
imp 26673 92
imp 394 26674
imp 26675 92
imp 26667 26676
imp 26677 92
imp 26678 92
all 26679
imp 851 92
all 26681
imp 26682 92
spec 385 8 2813
spec 26683 387 26684
= 20 877
spec 17623 8 2813
+ 2416 54
= 0 26688
= 26688 0
imp 388 302
= 7654 130
imp 26692 92
imp 398 26693
imp 26694 92
imp 26695 92
all 26696
imp 26697 92
imp 394 26698
imp 26699 92
imp 26691 26700
imp 26701 92
imp 388 301
= 7656 145
imp 26704 92
imp 398 26705
imp 26706 92
imp 26707 92
all 26708
imp 26709 92
imp 394 26710
imp 26711 92
imp 26703 26712
imp 26713 92
imp 388 344
= 400 145
imp 26716 92
all 26717
imp 26718 92
imp 26719 92
imp 398 26720
imp 26721 92
imp 394 26722
imp 26723 92
imp 26715 26724
imp 26725 92
imp 26726 26692
imp 26714 26727
= 7654 504
imp 26729 92
imp 398 26730
imp 26731 92
imp 26732 92
all 26733
imp 26734 92
imp 394 26735
imp 26736 92
imp 26691 26737
imp 26738 92
imp 388 4298
= 400 504
imp 26741 92
all 26742
imp 26743 92
imp 26744 92
imp 398 26745
imp 26746 92
imp 394 26747
imp 26748 92
imp 26740 26749
imp 26750 92
= 2169 145
imp 26751 26752
imp 26739 26753
all 26754
= 313 761
imp 26756 92
imp 311 26757
imp 26758 92
imp 26759 92
all 26760
imp 26761 92
imp 307 26762
imp 26763 92
imp 303 26764
imp 26765 92
imp 301 15200
= 347 761
imp 26768 92
all 26769
imp 26770 92
imp 26771 92
imp 286 26772
imp 26773 92
imp 307 26774
imp 26775 92
imp 26767 26776
imp 26777 92
= 287 504
imp 26778 26779
imp 26766 26780
all 26781
all 26782
spec 569 20 2813
spec 26783 387 26784
spec 26755 8 26785
spec 26728 0 26786
mp 26702 26787 2813
mp 26678 26788 2813
= 26688 7654
imp 26726 412
= 130 417
imp 26792 92
all 26793
imp 26794 92
imp 26795 92
all 26791
imp 26796 26797
imp 26797 26796
imp 26799 92
imp 26798 26800
spec 874 20 2813
mp 26798 2813 2813
intro 26803
intro 26804
mp 26801 26802 26805
intro 26806
dne 26807
mp 26796 26808 2813
spec 26791 0 26809
mp 26678 26810 2813
subst 389 0 54 26811 6537
refl 877
law 26813
subst 26790 54 0 26812 26814
subst 26690 2169 20 26789 26815
subst 26689 877 20 26816 26814
mp 26686 26687 26817
intro 26818
mp 17625 2813 26819
intro 26820
gen 26821
mp 26680 26685 26822
intro 26823
dne 26824
mp 1858 2813 26825
intro 26826
gen 26827
mp 26664 26666 26828
intro 26829
dne 26830
intro 26831
mp 896 2813 26832
spec 889 0 2813
subst 867 891 8 10372 26834
mp 17848 2813 26835
intro 26836
gen 26837
mp 894 2813 26838
intro 26839
dne 26840
intro 26841
mp 897 26833 26842
intro 26843
gen 26844
mp 901 26650 26845
intro 26846
spec 883 0 2813
imp 888 882
imp 882 888
imp 26850 92
imp 26849 26851
spec 430 891 2813
mp 26849 2813 2813
intro 26854
intro 26855
mp 26852 26853 26856
intro 26857
dne 26858
mp 888 26859 2813
mp 882 26848 26860
intro 26861
gen 26862
mp 890 26847 26863
intro 26864
= 399 26688
imp 26866 92
spec 880 8 2813
spec 26867 0 26868
mp 878 26869 2813
mp 92 2813 26870
intro 26871
gen 26872
mp 880 2813 26873
intro 26874
dne 26875
intro 26876
gen 26877
mp 884 26865 26878
intro 26879
imp 222 92
s 26688
+ 26882 0
= 26883 26688
imp 26884 92
all 26885
imp 26886 92
spec 199 877 2813
+ 26688 0
= 26889 26688
imp 26890 92
all 26891
imp 26892 92
+ 3598 54
s 26894
+ 26895 0
= 26896 26894
imp 26897 92
all 26898
imp 26899 92
+ 26894 0
= 26901 8
imp 26902 92
all 26903
imp 26904 92
= 26896 8
imp 26906 92
all 26907
imp 26908 92
imp 26905 26909
imp 26900 26910
+ 12220 54
s 26912
+ 26913 0
= 26914 20
imp 26915 92
all 26916
imp 26917 92
= 26914 8
imp 26919 92
all 26920
imp 26921 92
imp 126 26922
imp 26918 26923
all 26924
s 877
spec 143 26926 2813
spec 26925 877 26927
spec 26911 877 26928
* 387 186
+ 26930 0
= 26931 26688
imp 26932 92
all 26933
imp 26934 92
= 26883 26930
imp 26936 92
all 26937
imp 26938 92
= 26896 15505
imp 26940 92
all 26941
imp 26942 92
+ 15505 0
= 26944 8
imp 26945 92
all 26946
imp 26947 92
imp 26948 26909
imp 26943 26949
* 387 9
spec 26925 26951 26927
spec 26950 877 26952
= 26926 26951
= 26882 0
imp 26955 26909
spec 128 26926 2813
spec 26956 26951 26957
+ 54 4600
+ 54 26959
= 0 26930
= 26930 0
* 3204 3652
* 3204 8591
= 26964 0
+ 3652 3652
+ 8591 8591
= 26967 0
+ 8 3652
+ 54 26969
+ 20 8591
+ 54 26971
= 26972 252
= 8559 8562
spec 22581 54 22582
spec 26974 8 26975
refl 26970
law 26977
subst 26973 26969 26959 26976 26978
spec 24720 3652 24721
subst 26968 26970 26960 26979 26980
+ 25873 25873
* 54 8591
+ 26983 26983
= 26984 0
+ 3652 25873
+ 8591 26983
= 26987 24719
= 26983 0
+ 3665 3631
= 26990 0
+ 54 3631
= 26992 252
refl 25899
law 26994
subst 26993 1353 8 4678 26995
= 26990 4682
refl 25896
law 26998
subst 26997 3665 54 3670 26999
subst 26991 25899 3652 26996 27000
spec 13585 8 13586
subst 26989 25896 3652 27001 27002
refl 26986
law 27004
subst 26988 25873 3652 27003 27005
+ 0 26983
= 26984 27007
refl 26982
law 27009
subst 27008 25873 3652 27003 27010
subst 26985 26986 26966 27006 27011
spec 3651 3652 3658
subst 26965 26982 26966 27012 27013
subst 26965 26966 26960 26981 27014
* 3204 9
* 3204 186
= 27017 3649
refl 27016
law 27019
subst 27018 9 3652 24742 27020
* 0 186
= 26930 27022
refl 26951
law 27024
subst 27023 387 3204 3225 27025
subst 26962 27016 26963 27021 27026
subst 26962 26963 26960 27015 27027
subst 26961 26951 26960 27028 27025
+ 26959 54
+ 54 3595
+ 27031 54
= 27032 0
+ 54 10377
+ 3595 54
+ 54 27035
= 27036 252
= 27035 0
+ 20 8599
= 27039 28
refl 10382
law 27041
subst 27040 2823 3652 24726 27042
spec 4658 54 4663
subst 27038 10382 26969 27043 27044
subst 27038 26969 26959 26976 27045
refl 27034
law 27047
subst 27037 10377 26959 27046 27048
+ 27031 0
+ 54 4656
= 27050 27051
spec 13553 4600 13554
spec 27052 54 27053
subst 27033 27034 26960 27049 27054
s 26959
= 0 27032
+ 26959 1
s 27058
+ 27031 1
s 27060
= 27061 211
add0 26959
law 27063
refl 27059
law 27065
subst 27062 27058 26959 27064 27066
addS 26959 1
law 27068
subst 27033 27059 27056 27067 27069
refl 27030
law 27071
subst 27057 27030 27056 27070 27072
= 26882 211
= 26688 2822
subst 27075 876 4600 4839 26814
subst 26690 10377 26959 27046 27076
refl 26926
law 27078
subst 27074 877 26959 27077 27079
subst 26955 27056 27030 27073 27080
subst 26955 27030 26960 27055 27081
subst 26955 26960 26951 27029 27082
mp 26954 26958 27083
mp 26939 26953 27084
= 2169 26688
imp 27086 92
all 27087
imp 27088 92
= 26931 876
imp 27090 92
all 27091
imp 27092 92
= 26944 2416
imp 27094 92
all 27095
imp 27096 92
= 7654 8
imp 27098 92
all 27099
imp 27100 92
imp 27101 26948
imp 27097 27102
+ 12517 0
= 27104 20
imp 27105 92
all 27106
imp 27107 92
= 27104 8
imp 27109 92
all 27110
imp 27111 92
imp 126 27112
imp 27108 27113
all 27114
spec 143 26951 2813
spec 27115 399 27116
spec 27103 877 27117
= 26944 876
imp 27119 92
all 27120
imp 27121 92
imp 7292 27122
imp 10314 27123
spec 13809 9 13823
spec 27124 0 27125
mp 10314 27126 13826
spec 500 0 2813
spec 499 8 27128
mp 26881 27129 2813
mp 204 27127 27130
mp 27093 27118 27131
imp 4975 27101
spec 128 399 2813
spec 27133 877 27134
mp 878 27135 2813
mp 27089 27132 27136
mp 26935 27085 27137
mp 26887 26929 27138
spec 110 877 2813
mp 26893 27139 27140
mp 26887 26888 27141
mp 92 2813 27142
intro 27143
s 2416
+ 27145 0
= 27146 2416
imp 27147 92
all 27148
imp 27149 92
spec 199 876 2813
= 7654 2416
imp 27152 92
all 27153
imp 27154 92
+ 15506 0
= 27156 3598
imp 27157 92
all 27158
imp 27159 92
= 7656 8
imp 27161 92
all 27162
imp 27163 92
= 27156 8
imp 27165 92
all 27166
imp 27167 92
imp 27164 27168
imp 27160 27169
+ 12463 0
= 27171 20
imp 27172 92
all 27173
imp 27174 92
= 27171 8
imp 27176 92
all 27177
imp 27178 92
imp 126 27179
imp 27175 27180
all 27181
spec 143 3086 2813
spec 27182 876 27183
spec 27170 876 27184
= 2169 2416
imp 27186 92
all 27187
imp 27188 92
= 27146 876
imp 27190 92
all 27191
imp 27192 92
= 27156 2416
imp 27194 92
all 27195
imp 27196 92
imp 27101 27168
imp 27197 27198
spec 27182 399 27183
spec 27199 876 27200
= 3086 399
= 27145 0
imp 27203 27168
spec 128 3086 2813
spec 27204 399 27205
= 0 876
subst 27207 399 877 2813 4993
subst 26689 877 26959 27077 26814
s 4600
= 0 27035
+ 4600 1
s 27212
+ 3595 1
s 27214
= 27215 211
add0 4600
law 27217
refl 27213
law 27219
subst 27216 27212 4600 27218 27220
addS 4600 1
law 27222
subst 27038 27213 27210 27221 27223
refl 10377
law 27225
subst 27211 10377 27210 27224 27226
= 27145 211
refl 3086
law 27229
subst 27228 876 4600 4839 27230
subst 27203 27210 10377 27227 27231
subst 27203 10377 26959 27046 27232
subst 27203 26959 877 27209 27233
subst 27203 877 399 27208 27234
mp 27202 27206 27235
mp 27193 27201 27236
spec 13809 0 13823
spec 13808 8 27238
mp 10314 27239 13826
mp 222 27240 2813
mp 27189 27237 27241
mp 27150 27185 27242
spec 110 876 2813
mp 27155 27243 27244
mp 27150 27151 27245
mp 92 2813 27246
intro 27247
mp 26881 27144 27248
intro 27249
dne 27250
intro 27251
gen 27252
gen 27253
mp 881 26880 27254
intro 27255
imp 26678 413
spec 415 8 2813
spec 27257 0 27258
mp 411 27259 2813
mp 17879 2813 2813
intro 27261
intro 27262
mp 17881 17882 27263
intro 27264
dne 27265
imp 209 17865
imp 17865 209
imp 27268 92
imp 27267 27269
imp 209 17869
imp 17869 209
imp 27272 92
imp 27271 27273
imp 27274 92
imp 26678 27275
imp 209 10694
imp 10694 209
imp 27278 92
imp 27277 27279
imp 27280 92
imp 851 27281
all 27282
spec 829 8 2813
spec 27283 387 27284
spec 27276 0 27285
mp 411 27286 2813
mp 27267 2813 2813
intro 27288
intro 27289
mp 27270 27287 27290
intro 27291
dne 27292
mp 209 27293 2813
mp 17865 27266 27294
mp 17847 2813 27295
intro 27296
mp 210 27260 27297
intro 27298
gen 27299
intro 27300
mp 870 2813 27301
imp 411 92
all 27303
spec 384 387 11138
= 1 54
= 252 54
imp 27307 92
all 27308
imp 27309 92
spec 5496 54 5497
spec 262 1 2813
mp 27310 27311 27312
imp 26678 412
spec 27314 0 2813
mp 411 27315 2813
imp 26678 209
all 27317
imp 17847 27318
imp 27318 17847
imp 27320 92
imp 27319 27321
spec 865 8 2813
mp 27319 2813 2813
intro 27324
intro 27325
mp 27322 27323 27326
intro 27327
dne 27328
mp 17847 27329 2813
spec 27317 0 27330
mp 411 27331 2813
subst 389 0 1 27332 6537
subst 5494 0 54 27316 27333
mp 27306 27313 27334
mp 92 2813 27335
intro 27336
gen 27337
mp 27304 27305 27338
intro 27339
dne 27340
intro 27341
intro 27342
mp 871 27302 27343
intro 27344
gen 27345
mp 875 27256 27346
intro 27347
+ 20 876
+ 1 399
= 27349 27350
imp 27351 92
all 27352
imp 27353 92
imp 27354 92
all 27355
imp 27356 92
imp 381 209
all 27358
imp 256 27359
imp 11521 27360
spec 857 0 2813
spec 856 1 27362
spec 27361 387 27363
imp 425 27357
spec 627 387 2813
spec 27365 0 27366
mp 425 27367 10358
mp 27357 27364 27368
= 3204 387
spec 392 54 2813
mp 27370 27371 10331
intro 27372
mp 394 27369 27373
intro 27374
mp 861 2813 27375
imp 27357 425
spec 473 387 2813
spec 27377 0 27378
+ 130 876
= 27380 27350
imp 27381 92
all 27382
imp 27383 92
imp 27384 92
all 27385
imp 27386 92
+ 145 876
+ 20 399
= 27388 27389
imp 27390 92
all 27391
imp 27392 92
imp 27393 92
all 27394
imp 27395 92
spec 27317 0 2813
mp 411 27397 2813
+ 130 399
= 27349 27399
imp 27400 92
all 27401
imp 27402 92
imp 27403 92
all 27404
imp 27405 92
= 27380 27389
imp 27407 92
all 27408
imp 27409 92
imp 27410 92
all 27411
imp 27412 92
imp 27413 27406
all 27414
spec 497 387 2813
spec 27415 0 27416
spec 27414 8 27417
+ 145 399
= 27349 27419
imp 27420 92
all 27421
imp 27422 92
imp 27423 92
all 27424
imp 27425 92
imp 26678 27426
imp 851 11593
all 27428
spec 581 8 2813
spec 27429 387 27430
spec 27427 0 27431
mp 411 27432 2813
mp 27406 27418 27433
subst 27396 0 1 27398 27434
mp 27387 2813 27435
intro 27436
gen 27437
mp 27304 27305 27438
intro 27439
dne 27440
mp 27357 27379 27441
mp 425 17965 27442
intro 27443
mp 862 27376 27444
intro 27445
gen 27446
mp 866 27348 27447
intro 27448
imp 311 122
imp 2249 27450
imp 684 27451
all 27452
spec 674 8 2813
spec 27453 0 27454
spec 672 20 27455
= 11548 571
imp 27457 92
all 27458
imp 27459 92
imp 27460 92
all 27461
imp 27462 92
+ 761 477
= 476 27464
imp 27465 92
all 27466
imp 27467 92
imp 27468 92
all 27469
imp 27470 92
+ 761 475
= 27472 478
imp 27473 92
all 27474
imp 27475 92
imp 27476 92
all 27477
imp 27478 92
imp 27479 485
imp 27471 27480
+ 130 762
= 27482 11602
imp 27483 92
all 27484
imp 27485 92
imp 27486 92
all 27487
imp 27488 92
= 11396 11602
imp 27490 92
all 27491
imp 27492 92
imp 27493 92
all 27494
imp 27495 92
imp 27489 27496
imp 11840 27497
all 27498
all 27499
spec 696 8 2813
spec 27500 0 27501
spec 694 130 27502
spec 27481 20 27503
imp 301 4298
= 347 504
imp 27506 92
all 27507
imp 27508 92
imp 27509 92
imp 286 27510
imp 27511 92
imp 307 27512
imp 27513 92
imp 27505 27514
imp 27515 92
= 486 27464
imp 27517 92
all 27518
imp 27519 92
imp 27520 92
all 27521
imp 27522 92
imp 27516 27523
imp 302 15200
= 370 761
imp 27526 92
all 27527
imp 27528 92
imp 27529 92
imp 369 27530
imp 27531 92
imp 334 27532
imp 27533 92
imp 27525 27534
imp 27535 92
+ 1143 346
= 459 27537
imp 27538 92
all 27539
imp 27540 92
imp 27541 92
all 27542
imp 27543 92
imp 27536 27544
all 27545
spec 581 130 2813
spec 27546 8 27547
spec 27524 0 27548
mp 851 27549 2813
mp 11593 27504 27550
mp 27463 27551 2813
mp 578 27456 27552
mp 848 2813 2813
intro 27554
intro 27555
mp 850 2813 27556
intro 27557
dne 27558
imp 7302 256
imp 21915 27560
spec 26387 186 26388
spec 27561 8 27562
imp 115 262
spec 193 1 2813
spec 27564 20 27565
mp 11191 27566 11193
mp 21911 27563 27567
mp 11173 27568 2813
mp 334 27559 27569
mp 369 2813 2813
intro 27571
intro 27572
mp 846 27570 27573
intro 27574
dne 27575
mp 369 27553 27576
mp 11173 27577 2813
intro 27578
gen 27579
intro 27580
intro 27581
gen 27582
gen 27583
gen 27584
mp 858 27449 27585
intro 27586
= 11539 460
imp 27588 92
all 27589
imp 27590 92
imp 27591 92
all 27592
imp 27593 92
+ 1 477
= 486 27595
imp 27596 92
all 27597
imp 27598 92
imp 27599 92
all 27600
imp 27601 92
imp 27602 448
spec 473 8 2813
spec 27603 20 27604
+ 20 595
= 27606 608
imp 27607 92
all 27608
imp 27609 92
imp 27610 92
all 27611
imp 27612 92
imp 684 27613
all 27614
spec 497 8 2813
spec 27615 0 27616
spec 495 20 27617
+ 504 477
= 486 27619
imp 27620 92
all 27621
imp 27622 92
imp 27623 92
all 27624
imp 27625 92
imp 358 27626
spec 11497 8 11498
spec 27627 0 27628
mp 381 27629 2813
mp 578 27618 27630
subst 11579 0 1 2813 27631
mp 27594 27605 27632
intro 27633
mp 822 2813 27634
imp 301 209
= 347 1
imp 27637 92
all 27638
imp 27639 92
imp 27640 92
imp 286 27641
imp 27642 92
imp 307 27643
imp 27644 92
imp 27636 27645
imp 27646 92
imp 27647 92
all 27648
imp 814 92
all 27650
imp 27651 92
spec 385 1 2813
spec 27652 8 27653
imp 2243 209
+ 477 8
= 27656 1
imp 27657 92
all 27658
imp 27659 92
imp 27660 92
imp 311 27661
imp 27662 92
imp 1001 27663
imp 27664 92
imp 27655 27665
imp 27666 92
imp 27667 209
spec 816 20 2813
spec 27668 0 27669
mp 27647 27670 2813
= 11565 27595
imp 27672 92
all 27673
imp 27674 92
imp 27675 92
all 27676
imp 27677 92
imp 27678 122
imp 122 27678
imp 27680 92
imp 27679 27681
= 20 145
imp 2243 27683
+ 477 130
= 27685 504
imp 27686 92
all 27687
imp 27688 92
imp 27689 92
imp 20287 27690
imp 27691 92
imp 1001 27692
imp 27693 92
imp 27684 27694
imp 27695 92
+ 761 595
+ 1 598
= 27697 27698
imp 27699 92
all 27700
imp 27701 92
imp 27702 92
all 27703
imp 27704 92
imp 27705 546
imp 546 27705
imp 27707 92
imp 27706 27708
imp 27709 92
imp 27667 27710
imp 27696 27711
imp 725 21046
= 736 761
imp 27714 92
all 27715
imp 27716 92
imp 27717 92
imp 735 27718
imp 27719 92
imp 731 27720
imp 27721 92
imp 27713 27722
imp 27723 92
imp 725 209
= 749 1
imp 27726 92
all 27727
imp 27728 92
imp 27729 92
imp 539 27730
imp 27731 92
imp 731 27732
imp 27733 92
imp 27725 27734
imp 27735 92
+ 1143 762
+ 1 764
= 27737 27738
imp 27739 92
all 27740
imp 27741 92
imp 27742 92
all 27743
imp 27744 92
imp 27745 122
imp 122 27745
imp 27747 92
imp 27746 27748
imp 27749 92
imp 27736 27750
imp 27724 27751
all 27752
= 8 761
imp 7670 27754
= 11253 1143
imp 27756 92
all 27757
imp 27758 92
imp 27759 92
imp 1281 27760
imp 27761 92
imp 11252 27762
imp 27763 92
imp 27755 27764
imp 27765 92
imp 7670 364
+ 764 8
= 27768 130
imp 27769 92
all 27770
imp 27771 92
imp 27772 92
imp 22115 27773
imp 27774 92
imp 11252 27775
imp 27776 92
imp 27767 27777
imp 27778 92
+ 1288 11407
= 27780 11841
imp 27781 92
all 27782
imp 27783 92
imp 27784 92
all 27785
imp 27786 92
imp 27787 122
imp 122 27787
imp 27789 92
imp 27788 27790
imp 27791 92
imp 27779 27792
imp 27766 27793
all 27794
all 27795
imp 5533 726
= 11287 145
imp 27798 92
all 27799
imp 27800 92
imp 27801 92
imp 1485 27802
imp 27803 92
imp 5502 27804
imp 27805 92
imp 27797 27806
imp 27807 92
imp 5533 364
= 10 1143
imp 27810 92
all 27811
imp 27812 92
+ 11286 8
= 27814 130
imp 27815 92
all 27816
imp 27817 92
imp 27818 92
imp 27813 27819
imp 27820 92
imp 5502 27821
imp 27822 92
imp 27809 27823
imp 27824 92
+ 504 11428
+ 145 11430
= 27826 27827
imp 27828 92
all 27829
imp 27830 92
imp 27831 92
all 27832
imp 27833 92
imp 27834 122
imp 122 27834
imp 27836 92
imp 27835 27837
imp 27838 92
imp 27825 27839
imp 27808 27840
all 27841
all 27842
all 27843
spec 783 20 2813
spec 27844 130 27845
spec 27796 1 27846
spec 27753 8 27847
spec 27712 0 27848
mp 797 27849 2813
mp 27647 27850 2813
mp 27679 2813 2813
intro 27852
intro 27853
mp 27682 27851 27854
intro 27855
dne 27856
= 27606 27698
imp 27858 92
all 27859
imp 27860 92
imp 27861 92
all 27862
imp 27863 92
imp 10834 27864
spec 627 20 2813
spec 27865 130 27866
mp 2292 27867 2813
mp 27678 27857 27868
subst 546 0 1 27671 27869
mp 302 2813 27870
intro 27871
gen 27872
mp 27649 27654 27873
intro 27874
dne 27875
intro 27876
mp 823 27635 27877
intro 27878
intro 27879
gen 27880
gen 27881
gen 27882
mp 830 27587 27883
intro 27884
= 1 1
imp 302 27886
+ 73 1
= 27888 1
imp 27889 92
all 27890
imp 27891 92
imp 27892 92
imp 334 27893
imp 27894 92
imp 334 27895
imp 27896 92
imp 27887 27897
imp 27898 92
= 786 1
imp 27900 92
all 27901
imp 27902 92
imp 27903 92
imp 669 27904
imp 27905 92
imp 307 27906
imp 27907 92
imp 303 27908
imp 27909 92
imp 27647 122
imp 27910 27911
imp 2243 302
= 2250 1
imp 27914 92
all 27915
imp 27916 92
imp 27917 92
imp 2249 27918
imp 27919 92
imp 1001 27920
imp 27921 92
imp 27913 27922
imp 27923 92
imp 27667 122
imp 27924 27925
all 27926
all 27912
all 27928
spec 802 1 2813
spec 27929 8 27930
spec 27927 0 27931
spec 27912 1 27932
mp 814 27933 2813
intro 5538
mp 27887 2813 27935
mp 334 2813 2813
* 8 1
+ 27938 1
= 27939 1
spec 27890 1 2813
* 20 1
+ 27942 1
= 27943 0
= 27943 2
mul0 8
law 27946
refl 27939
law 27948
subst 27945 27938 1 27947 27949
subst 27944 6981 1 6986 27950
mp 27940 27941 27951
intro 27952
mp 27892 27937 27953
intro 27954
intro 27955
mp 27896 27936 27956
intro 27957
mp 27899 27934 27958
intro 27959
gen 27960
gen 27961
mp 817 27885 27962
intro 27963
imp 20287 788
imp 27965 92
= 2250 504
imp 27967 92
all 27968
imp 27969 92
imp 27970 92
imp 2249 27971
imp 27972 92
imp 529 27968
imp 27974 92
imp 6848 92
imp 122 27976
+ 475 130
= 27978 504
imp 27979 92
imp 20291 27980
imp 27981 92
= 2045 761
imp 27983 92
all 27984
imp 27985 92
+ 10901 145
= 27987 761
imp 27988 92
imp 27986 27989
imp 27990 92
+ 595 0
= 27992 761
imp 27993 92
imp 22115 27994
imp 27995 92
imp 4422 92
imp 40 27997
imp 27998 92
imp 27996 27999
imp 27991 28000
= 2753 1143
imp 28002 92
all 28003
imp 28004 92
* 761 130
+ 28006 504
= 28007 1143
imp 28008 92
imp 28005 28009
imp 28010 92
+ 762 0
= 28012 1143
imp 28013 92
imp 27813 28014
imp 28015 92
imp 5914 92
imp 545 28017
imp 28018 92
imp 28016 28019
imp 28011 28020
all 28021
* 1143 145
+ 28023 20
= 28024 1288
imp 28025 92
imp 1565 28026
imp 28027 92
= 10 1288
imp 28029 92
all 28030
imp 28031 92
+ 11407 0
= 28033 1288
imp 28034 92
imp 28032 28035
imp 28036 92
= 145 8
imp 28038 547
imp 28039 92
imp 28037 28040
imp 28028 28041
all 28042
all 28043
* 1288 130
+ 28045 20
= 28046 1321
imp 28047 92
imp 2114 28048
imp 28049 92
= 10 1321
imp 28051 92
all 28052
imp 28053 92
+ 11428 0
= 28055 1321
imp 28056 92
imp 28054 28057
imp 28058 92
imp 28059 549
imp 28050 28060
all 28061
all 28062
all 28063
= 531 2716
imp 28065 92
imp 529 28066
imp 28067 92
= 540 2716
imp 28069 92
imp 539 28070
imp 28071 92
imp 28072 549
imp 28068 28073
all 28074
all 28075
all 28076
all 28077
spec 556 504 2813
spec 28078 145 28079
spec 28064 8 28080
spec 28044 130 28081
spec 28022 0 28082
spec 28001 20 28083
mp 27982 28084 2813
mp 27975 28085 2813
mp 6848 2813 2813
intro 28087
intro 28088
mp 27977 28086 28089
intro 28090
dne 28091
intro 28092
mp 529 2813 2813
mp 27967 28094 2813
intro 28095
mp 27975 28093 28096
mp 6848 2813 28097
intro 28098
gen 28099
mp 27969 2813 28100
intro 28101
dne 28102
intro 28103
mp 27970 2813 2813
intro 28105
intro 28106
mp 27972 2813 28107
intro 28108
dne 28109
mp 27970 28104 28110
intro 28111
mp 2249 2813 2813
intro 28113
intro 28114
mp 27972 2813 28115
intro 28116
dne 28117
mp 2249 28112 28118
intro 28119
imp 2243 11247
imp 1001 27973
imp 28122 92
imp 28121 28123
mp 28122 2813 2813
intro 28125
intro 28126
mp 28124 2813 28127
intro 28128
dne 28129
= 1 130
imp 28131 92
= 5 145
imp 28133 92
all 28134
imp 28135 92
spec 5528 130 5529
spec 115 130 2813
mp 28136 28137 28138
subst 209 1 130 2813 5538
mp 2243 2813 28140
intro 28141
mp 28132 28139 28142
mp 1001 28130 28143
mp 27973 28120 28144
intro 28145
mp 20287 2813 2813
mp 787 28147 2813
intro 28148
mp 27966 28146 28149
mp 40 2813 28150
intro 28151
gen 28152
mp 789 2813 28153
intro 28154
dne 28155
intro 28156
mp 790 2813 2813
intro 28158
intro 28159
mp 792 2813 28160
intro 28161
dne 28162
mp 790 28157 28163
intro 28164
mp 669 2813 2813
intro 28166
intro 28167
mp 792 2813 28168
intro 28169
dne 28170
mp 669 28165 28171
intro 28172
mp 794 2813 2813
intro 28174
intro 28175
mp 796 2813 28176
intro 28177
dne 28178
mp 307 28179 11198
mp 793 28173 28180
mp 122 2813 28181
intro 28182
mp 345 2813 2813
intro 28184
intro 28185
mp 357 2813 28186
intro 28187
dne 28188
mp 301 28189 2813
subst 389 0 130 28190 6537
mp 785 2813 2813
intro 28192
intro 28193
mp 796 2813 28194
intro 28195
dne 28196
mp 301 28197 2813
subst 546 130 0 28191 28198
mp 122 2813 28199
intro 28200
mp 2030 28183 28201
intro 28202
dne 28203
intro 28204
intro 28205
gen 28206
gen 28207
gen 28208
gen 28209
mp 803 27964 28210
intro 28211
+ 145 11407
= 28213 11617
imp 28214 92
all 28215
imp 28216 92
imp 28217 92
all 28218
imp 28219 92
imp 22115 546
imp 3384 28221
imp 28220 28222
imp 27813 122
imp 1485 28224
imp 11770 28225
all 28226
spec 674 145 2813
spec 28227 8 28228
spec 28223 0 28229
= 27482 11397
imp 28231 92
all 28232
imp 28233 92
imp 28234 92
all 28235
imp 28236 92
= 28213 11787
imp 28238 92
all 28239
imp 28240 92
imp 28241 92
all 28242
imp 28243 92
imp 11785 28220
imp 28244 28245
= 27826 11431
imp 28247 92
all 28248
imp 28249 92
imp 28250 92
all 28251
imp 28252 92
= 27826 11763
imp 28254 92
all 28255
imp 28256 92
imp 28257 92
all 28258
imp 28259 92
imp 11770 28260
imp 28253 28261
all 28262
* 1321 8
+ 145 28264
* 1321 0
+ 130 28266
= 28265 28267
imp 28268 92
all 28269
imp 28270 92
imp 28271 92
all 28272
imp 28273 92
+ 130 28264
+ 20 28266
= 28275 28276
imp 28277 92
all 28278
imp 28279 92
imp 28280 92
all 28281
imp 28282 92
= 28265 28276
imp 28284 92
all 28285
imp 28286 92
imp 28287 92
all 28288
imp 28289 92
imp 28283 28290
imp 28274 28291
all 28292
all 28293
spec 696 145 2813
spec 28294 8 28295
spec 28263 130 28296
spec 28246 0 28297
imp 7670 4298
= 27768 504
imp 28300 92
all 28301
imp 28302 92
imp 28303 92
imp 22115 28304
imp 28305 92
imp 11252 28306
imp 28307 92
imp 28299 28308
imp 28309 92
imp 28310 11794
spec 27546 145 27547
spec 28311 8 28312
mp 747 28313 2813
mp 28237 28298 28314
+ 504 11286
= 11778 28316
imp 28317 92
all 28318
imp 28319 92
imp 28320 92
all 28321
imp 28322 92
imp 11755 11785
imp 28323 28324
+ 1143 11428
= 28326 11431
imp 28327 92
all 28328
imp 28329 92
imp 28330 92
all 28331
imp 28332 92
= 28326 11763
imp 28334 92
all 28335
imp 28336 92
imp 28337 92
all 28338
imp 28339 92
imp 11770 28340
imp 28333 28341
all 28342
spec 28294 130 28295
spec 28343 20 28344
spec 28325 0 28345
mp 772 28346 2813
= 11467 765
imp 28348 92
all 28349
imp 28350 92
imp 28351 92
all 28352
imp 28353 92
= 11786 11409
imp 28355 92
all 28356
imp 28357 92
imp 28358 92
all 28359
imp 28360 92
imp 11624 28361
spec 11805 0 11806
spec 28362 20 28363
imp 7670 344
= 27768 145
imp 28366 92
all 28367
imp 28368 92
imp 28369 92
imp 22115 28370
imp 28371 92
imp 11252 28372
imp 28373 92
imp 28365 28374
imp 28375 92
= 11786 28316
imp 28377 92
all 28378
imp 28379 92
imp 28380 92
all 28381
imp 28382 92
imp 28376 28383
spec 11497 145 11498
spec 28384 0 28385
mp 760 28386 2813
mp 28354 28364 28387
mp 27496 28347 28388
mp 11609 28315 28389
mp 27489 28230 28390
mp 744 2813 2813
intro 28392
intro 28393
mp 746 2813 28394
intro 28395
dne 28396
= 1 145
imp 28398 92
= 5 504
imp 28400 92
all 28401
imp 28402 92
spec 5528 145 5529
spec 115 145 2813
mp 28403 28404 28405
subst 209 1 145 2813 5538
mp 725 2813 28407
intro 28408
mp 28399 28406 28409
mp 731 28397 28410
mp 735 2813 2813
intro 28412
intro 28413
mp 742 28411 28414
intro 28415
dne 28416
mp 735 28391 28417
mp 757 2813 2813
intro 28419
intro 28420
mp 759 2813 28421
intro 28422
dne 28423
mp 731 28424 28410
mp 539 2813 2813
intro 28426
intro 28427
mp 755 28425 28428
intro 28429
dne 28430
mp 539 28418 28431
mp 122 2813 28432
intro 28433
mp 748 2813 2813
intro 28435
intro 28436
mp 759 2813 28437
intro 28438
dne 28439
mp 725 28440 2813
subst 389 0 20 28441 6537
+ 504 708
+ 145 51
= 28443 28444
imp 28445 92
all 28446
imp 28447 92
imp 28448 92
all 28449
imp 28450 92
imp 28451 6848
imp 6848 28451
imp 28453 92
imp 28452 28454
+ 761 708
= 28456 710
imp 28457 92
all 28458
imp 28459 92
imp 28460 92
all 28461
imp 28462 92
imp 28463 4422
imp 4422 28463
imp 28465 92
imp 28464 28466
imp 28467 92
spec 723 130 2813
spec 28468 20 28469
mp 28452 2813 2813
intro 28471
intro 28472
mp 28455 28470 28473
intro 28474
dne 28475
+ 761 72
= 28477 11736
imp 28478 92
all 28479
imp 28480 92
imp 28481 92
all 28482
imp 28483 92
subst 28484 145 1 2813 2813
mp 28451 28476 28485
subst 4422 20 0 28442 28486
mp 727 2813 2813
intro 28488
intro 28489
mp 746 2813 28490
intro 28491
dne 28492
mp 725 28493 2813
subst 546 130 0 28487 28494
mp 122 2813 28495
intro 28496
mp 7669 28434 28497
intro 28498
dne 28499
intro 28500
mp 773 2813 28501
= 27482 765
imp 28503 92
all 28504
imp 28505 92
imp 28506 92
all 28507
imp 28508 92
= 763 11833
imp 28510 92
all 28511
imp 28512 92
imp 28513 92
all 28514
imp 28515 92
= 11778 11841
imp 28517 92
all 28518
imp 28519 92
imp 28520 92
all 28521
imp 28522 92
imp 28220 11785
imp 28523 28524
spec 28343 8 28344
spec 28525 20 28526
= 11786 11841
imp 28528 92
all 28529
imp 28530 92
imp 28531 92
all 28532
imp 28533 92
imp 28220 28534
spec 11805 8 11806
spec 28535 130 28536
mp 28237 28537 28314
mp 28516 28527 28538
subst 364 8 0 2813 3621
subst 28383 0 8 28540 28387
mp 28509 28539 28541
intro 28542
mp 774 28502 28543
intro 28544
intro 28545
intro 28546
gen 28547
gen 28548
gen 28549
gen 28550
gen 28551
mp 784 28212 28552
intro 28553
* 1 20
+ 145 28555
= 28556 0
= 709 0
= 709 131
refl 710
law 28560
subst 28559 51 1 10568 28561
subst 28558 8543 20 25109 28562
subst 28557 710 20 28563 2813
= 0 28556
= 28556 146
spec 52 8 2813
refl 709
law 28568
subst 28566 708 1 28567 28569
subst 28557 15658 130 15662 28570
subst 28565 709 130 28571 28569
subst 4422 709 20 28564 28572
mp 6848 2813 28573
intro 28574
gen 28575
mp 713 2813 28576
intro 28577
dne 28578
mp 40 2813 28579
intro 28580
gen 28581
mp 716 2813 28582
intro 28583
dne 28584
intro 28585
mp 718 2813 28586
+ 145 708
= 28588 710
imp 28589 92
all 28590
imp 28591 92
imp 28592 92
all 28593
imp 28594 92
+ 20 708
= 28596 710
imp 28597 92
all 28598
imp 28599 92
imp 28600 92
all 28601
imp 28602 92
spec 706 1 2813
spec 28603 8 28604
subst 28595 8 0 2813 28605
intro 28606
mp 719 28587 28607
intro 28608
gen 28609
gen 28610
mp 724 28554 28611
intro 28612
+ 8 27942
+ 8 73
= 28614 28615
imp 28616 92
all 28617
imp 28618 92
spec 703 1 2813
+ 0 27938
= 28621 28621
spec 28617 1 2813
refl 28621
law 28624
mp 28622 28623 28625
intro 28626
mp 28619 28620 28627
intro 28628
gen 28629
gen 28630
mp 707 28613 28631
intro 28632
= 28326 11850
imp 28634 92
all 28635
imp 28636 92
imp 28637 92
all 28638
imp 28639 92
+ 1288 28264
+ 761 28266
= 28641 28642
imp 28643 92
all 28644
imp 28645 92
imp 28646 92
all 28647
imp 28648 92
* 1288 151
+ 1143 28650
= 28651 11850
imp 28652 92
all 28653
imp 28654 92
spec 28647 153 2813
* 1143 153
+ 761 28657
* 1143 28
+ 145 28659
= 28658 28660
spec 28653 28 2813
= 28651 0
+ 761 11874
+ 28664 11407
* 1288 145
+ 1143 28666
* 1288 20
+ 28667 28668
= 28669 0
+ 504 12060
+ 28671 11407
+ 761 28045
+ 28673 28668
= 28674 0
+ 11408 12060
+ 761 28668
+ 28677 28045
= 28678 0
+ 11841 12060
+ 27826 28045
= 28681 0
+ 5059 145
+ 5606 28683
* 1288 153
+ 504 28685
= 0 28686
= 28686 0
+ 5606 5059
+ 145 28689
+ 2629 5192
+ 504 28691
= 28692 0
+ 145 5059
+ 5606 28694
+ 504 5192
+ 2629 28696
+ 2629 0
= 28697 28698
spec 12026 5059 12027
refl 28695
law 28701
subst 28699 28694 28683 28700 28702
+ 504 28698
+ 2629 9762
= 28704 28705
all 4879
spec 37 145 2813
spec 28707 5606 28708
spec 28706 5059 28709
subst 28693 28695 28684 28703 28710
= 28686 9762
= 28685 0
* 1143 45
* 1288 656
= 28715 0
+ 11286 12060
+ 11428 28045
= 28718 0
+ 5606 12060
+ 2629 28045
= 28721 28698
= 11430 5821
spec 69 1143 2813
spec 28723 20 28724
refl 28720
law 28726
subst 28722 12060 5059 28725 28727
+ 0 28045
= 28718 28729
spec 28723 0 28724
refl 28717
law 28732
subst 28730 11286 5606 28731 28733
subst 28719 28720 28689 28728 28734
* 1288 11
+ 11428 11430
= 28736 28737
* 1321 11
+ 28264 28266
= 28739 28740
all 28741
spec 77 1143 2813
spec 28742 0 28743
spec 28738 20 28744
subst 28716 28717 28689 28735 28745
= 28685 11430
refl 28659
law 28748
subst 28747 28 45 8567 28749
subst 28713 28714 28689 28746 28750
refl 28660
law 28752
subst 28712 28659 28689 28751 28753
subst 28688 28690 28684 28711 28754
subst 28687 28660 28684 28755 28753
+ 5606 145
+ 28757 5059
+ 2629 504
+ 28759 5192
= 28760 0
+ 28759 0
= 28762 28705
* 20 1321
+ 28764 8
+ 28765 0
+ 28764 11
= 28766 28767
all 28768
spec 26 5606 2813
spec 28769 145 28770
spec 28763 5059 28771
subst 28761 28695 28684 28703 28772
+ 28757 12060
+ 28759 28045
= 28775 28762
refl 28774
law 28777
subst 28776 12060 5059 28725 28778
= 28681 28729
= 27826 0
+ 145 5606
spec 12026 5606 12027
= 27826 9762
refl 11841
law 28785
subst 28784 11286 5606 28731 28786
subst 28781 28782 28757 28783 28787
refl 28680
law 28789
subst 28780 11841 28757 28788 28790
subst 28682 28774 28758 28779 28791
subst 28682 28758 28684 28773 28792
subst 28682 28684 28660 28756 28793
= 28678 28729
refl 28676
law 28796
subst 28795 11408 11841 2813 28797
subst 28679 28680 28660 28794 28798
+ 5059 504
+ 1368 28800
= 0 28678
+ 1368 504
+ 28803 5059
* 20 1288
+ 28805 761
+ 28806 5192
= 28807 0
+ 504 5059
+ 1368 28809
+ 761 5192
+ 28805 28811
+ 28805 0
= 28812 28813
spec 22450 5059 22451
refl 28810
law 28816
subst 28814 28809 28800 28815 28817
+ 28806 0
+ 28805 4877
= 28819 28820
* 130 1321
+ 28822 8
+ 28823 0
+ 28822 11
= 28824 28825
all 28826
spec 26 1368 2813
spec 28827 504 28828
spec 28821 5059 28829
subst 28808 28810 28801 28818 28830
+ 28803 12060
+ 28806 28045
= 28833 28819
refl 28832
law 28835
subst 28834 12060 5059 28725 28836
= 28677 0
+ 504 1368
spec 22450 1368 22451
= 28677 4877
spec 28723 8 28724
refl 11408
law 28843
subst 28841 11407 1368 28842 28844
subst 28838 28839 28803 28840 28845
subst 28795 11408 28803 28846 28797
subst 28679 28832 28804 28837 28847
subst 28679 28804 28801 28831 28848
subst 28802 28676 28801 28849 28797
+ 28800 1368
+ 5192 761
+ 28852 28805
= 28853 0
+ 5059 28803
+ 5192 28813
+ 28805 5788
= 28856 28857
+ 4085 11
+ 4085 0
+ 8 28860
= 28859 28861
all 28862
spec 37 5059 2813
spec 28863 1368 28864
spec 28858 504 28865
+ 5059 28839
+ 761 28805
+ 5192 28868
= 28869 5788
refl 28867
law 28871
subst 28870 28839 28803 28840 28872
+ 28852 0
+ 5192 4877
= 28874 28875
+ 4085 8
+ 28877 0
= 28878 28859
all 28879
spec 26 5059 2813
spec 28880 504 28881
spec 28876 1368 28882
subst 28854 28867 28855 28873 28883
subst 28854 28855 28801 28866 28884
+ 28800 11407
+ 28852 28668
= 28887 28874
refl 28886
law 28889
subst 28888 11407 1368 28842 28890
+ 0 28668
= 28674 28892
= 28673 0
= 28673 4877
refl 28671
law 28896
subst 28895 12060 5059 28725 28897
subst 28894 28809 28800 28815 28898
refl 28672
law 28900
subst 28893 28671 28800 28899 28901
subst 28675 28886 28851 28891 28902
subst 28675 28851 28801 28885 28903
subst 28675 28801 28676 28850 28904
subst 28675 28676 28660 28799 28905
= 28669 28892
refl 28665
law 28908
subst 28907 28664 28671 2813 28909
subst 28670 28672 28660 28906 28910
+ 4770 761
+ 1368 28912
= 0 28669
+ 28912 1368
* 145 1288
+ 28916 1143
+ 28917 28805
= 28918 0
+ 1368 761
+ 4770 28920
+ 28916 28813
+ 28916 0
+ 28805 28923
= 28922 28924
* 504 1321
+ 28926 11
+ 28926 0
+ 8 28928
= 28927 28929
all 28930
spec 37 4770 2813
spec 28931 1368 28932
spec 28925 761 28933
+ 761 1368
+ 4770 28935
+ 1143 28805
+ 28916 28937
= 28938 28923
= 4881 6379
spec 18 761 2813
spec 28940 1368 28941
refl 28936
law 28943
subst 28939 28935 28920 28942 28944
+ 28917 0
+ 28916 4881
= 28946 28947
+ 28926 8
+ 28949 0
= 28950 28927
all 28951
spec 26 4770 2813
spec 28952 761 28953
spec 28948 1368 28954
subst 28919 28936 28921 28945 28955
subst 28919 28921 28913 28934 28956
+ 28912 11407
+ 28917 28668
= 28959 28946
refl 28958
law 28961
subst 28960 11407 1368 28842 28962
= 28667 0
+ 761 4770
spec 28940 4770 28941
= 28667 4881
spec 28723 130 28724
refl 28664
law 28969
subst 28967 11874 4770 28968 28970
subst 28964 28965 28912 28966 28971
subst 28907 28664 28912 28972 28909
subst 28670 28958 28915 28963 28973
subst 28670 28915 28913 28957 28974
subst 28914 28665 28913 28975 28909
+ 1368 4770
+ 761 28977
+ 28805 28916
+ 1143 28979
= 28980 0
+ 1368 28965
+ 1143 28916
+ 28805 28983
= 28984 28813
refl 28982
law 28986
subst 28985 28965 28912 28966 28987
+ 1143 28813
+ 28805 4881
= 28989 28990
+ 1288 11
+ 8 7284
= 28992 28993
all 28994
spec 37 761 2813
spec 28995 1368 28996
spec 28991 4770 28997
subst 28981 28982 28913 28988 28998
= 28651 4881
= 28650 0
* 1143 656
* 1288 594
= 29003 0
+ 11407 11874
+ 28668 28666
= 29006 0
+ 1368 11874
+ 28805 28666
= 29009 28813
refl 29008
law 29011
subst 29010 11874 4770 28968 29012
+ 0 28666
= 29006 29014
refl 29005
law 29016
subst 29015 11407 1368 28842 29017
subst 29007 29008 28977 29013 29018
* 1288 28
+ 28668 11430
= 29020 29021
spec 28742 8 28743
spec 29022 130 29023
subst 29004 29005 28977 29019 29024
= 28650 11430
spec 11893 8 11894
refl 28657
law 29028
subst 29026 153 656 29027 29029
subst 29001 29002 28977 29025 29030
refl 28658
law 29032
subst 29000 28657 28977 29031 29033
subst 28663 28978 28913 28999 29034
subst 28663 28913 28665 28976 29035
subst 28663 28665 28660 28911 29036
mp 28661 28662 29037
intro 29038
mp 28655 28656 29039
intro 29040
mp 28649 2813 29041
intro 29042
gen 29043
mp 11844 2813 29044
intro 29045
dne 29046
mp 28640 2813 29047
intro 29048
gen 29049
mp 11847 2813 29050
intro 29051
dne 29052
mp 28523 2813 29053
intro 29054
gen 29055
mp 611 2813 29056
intro 29057
dne 29058
mp 28516 2813 29059
intro 29060
gen 29061
mp 614 2813 29062
intro 29063
dne 29064
intro 29065
intro 29066
gen 29067
gen 29068
gen 29069
gen 29070
mp 697 28633 29071
intro 29072
= 525 4026
imp 29074 92
all 29075
imp 29076 92
imp 29077 139
imp 691 29078
+ 8 504
= 187 29080
imp 29081 92
all 29082
imp 29083 92
imp 29084 126
imp 27489 29085
all 29086
spec 664 20 2813
spec 29087 8 29088
spec 29079 0 29089
mp 485 29090 2813
= 131 656
imp 29092 92
all 29093
imp 29094 92
imp 1234 7292
imp 20287 29096
spec 7305 20 7306
spec 29097 45 29098
mp 669 29099 2813
spec 29093 0 2813
mp 21729 29101 8567
intro 29102
mp 29095 29100 29103
mp 660 29091 29104
mp 126 10516 29105
= 10 597
imp 29107 92
all 29108
imp 29109 92
= 187 4026
imp 29111 92
all 29112
imp 29113 92
imp 29114 126
imp 684 29115
spec 29087 0 29088
spec 29116 8 29117
= 27606 11388
imp 29119 92
all 29120
imp 29121 92
imp 29122 92
all 29123
imp 29124 92
imp 691 29125
= 11467 11833
imp 29127 92
all 29128
imp 29129 92
imp 29130 92
all 29131
imp 29132 92
imp 27489 29133
all 29134
spec 497 20 2813
spec 29135 8 29136
spec 29126 0 29137
mp 485 29138 2813
mp 494 29118 29139
= 131 597
imp 29141 92
all 29142
imp 29143 92
spec 11169 22316 11178
mp 286 29145 2813
= 21 22316
spec 29142 8 2813
spec 8565 8 8566
mp 29147 29148 29149
intro 29150
mp 29144 29146 29151
mp 29110 29140 29152
mp 222 29106 29153
intro 29154
intro 29155
intro 29156
gen 29157
gen 29158
gen 29159
mp 675 29073 29160
intro 29161
= 8608 20
imp 29163 92
all 29164
imp 29165 92
= 525 594
imp 29167 92
all 29168
imp 29169 92
+ 594 0
= 29171 8
imp 29172 92
all 29173
imp 29174 92
imp 29175 7292
imp 29170 29176
spec 7305 45 7306
spec 29177 8 29178
mp 660 29179 2813
imp 204 29175
imp 684 29181
+ 4173 0
= 29183 8
imp 29184 92
all 29185
imp 29186 92
imp 204 29187
imp 27489 29188
all 29189
spec 654 20 2813
spec 29190 0 29191
spec 29182 8 29192
mp 494 29193 29139
imp 936 286
spec 500 8 2813
spec 29195 0 29196
mp 218 29197 2813
mp 369 29194 29198
mp 29166 29180 29199
mp 19510 19511 29200
intro 29201
dne 29202
intro 29203
intro 29204
gen 29205
gen 29206
gen 29207
mp 665 29162 29208
intro 29209
= 131 264
imp 29211 92
all 29212
imp 29213 92
imp 7292 139
imp 29214 29215
spec 21859 9 21860
spec 29216 0 29217
spec 120 8 2813
mp 21328 29218 29219
mp 204 29220 2813
+ 130 145
+ 29222 0
= 29223 20
imp 29224 92
all 29225
imp 29226 92
= 177 20
imp 29228 92
all 29229
imp 29230 92
= 29223 153
imp 29232 92
all 29233
imp 29234 92
+ 145 504
+ 29236 0
= 29237 151
imp 29238 92
all 29239
imp 29240 92
= 152 8
imp 29242 92
all 29243
imp 29244 92
= 29237 8
imp 29246 92
all 29247
imp 29248 92
imp 29245 29249
imp 29241 29250
+ 504 761
+ 29252 0
= 29253 20
imp 29254 92
all 29255
imp 29256 92
= 29253 8
imp 29258 92
all 29259
imp 29260 92
imp 126 29261
imp 29257 29262
all 29263
spec 143 597 2813
spec 29264 28 29265
spec 29251 8 29266
= 29237 5813
imp 29268 92
all 29269
imp 29270 92
imp 20376 29271
imp 21907 29272
= 9762 504
imp 29274 92
all 29275
imp 29276 92
= 20325 1108
imp 29278 92
all 29279
imp 29280 92
imp 126 29281
imp 29277 29282
all 29283
= 4877 130
imp 29285 92
all 29286
imp 29287 92
+ 22164 0
= 29289 153
imp 29290 92
all 29291
imp 29292 92
imp 126 29293
imp 29288 29294
all 29295
all 29296
spec 162 20 2813
spec 29297 20 29298
spec 29284 130 29299
spec 29273 0 29300
mp 11046 29301 23910
imp 210 20376
imp 10844 29303
spec 592 130 2813
spec 29304 0 29305
+ 151 598
= 607 29307
imp 29308 92
all 29309
imp 29310 92
imp 29311 92
all 29312
imp 29313 92
imp 29314 10834
imp 10834 29314
imp 29316 92
imp 29315 29317
+ 20324 764
= 763 29319
imp 29320 92
all 29321
imp 29322 92
imp 29323 92
all 29324
imp 29325 92
imp 29326 10844
imp 10844 29326
imp 29328 92
imp 29327 29329
imp 29330 92
+ 629 11286
= 11616 29332
imp 29333 92
all 29334
imp 29335 92
imp 29336 92
all 29337
imp 29338 92
= 764 8
imp 29340 92
all 29341
imp 29342 92
imp 29339 29343
imp 29343 29339
imp 29345 92
imp 29344 29346
imp 29347 92
all 29348
spec 644 130 2813
spec 29349 20 29350
spec 29331 0 29351
mp 29315 2813 2813
intro 29353
intro 29354
mp 29318 29352 29355
intro 29356
dne 29357
= 0 153
subst 29359 28 8 2813 8953
subst 11609 8 28 29360 2813
mp 29314 29358 29361
mp 10834 29306 29362
mp 210 29363 2813
mp 1234 29302 29364
mp 29235 29267 29365
= 153 0
imp 29367 29245
spec 128 28 2813
spec 29368 8 29369
mp 123 29370 2813
mp 29231 29366 29371
intro 29372
imp 7302 16878
spec 207 20 2813
spec 29374 8 29375
mp 11173 29376 2813
= 15658 0
= 15658 131
refl 8543
law 29380
subst 29379 1 0 10550 29381
subst 29378 28 8 2813 29382
= 0 15658
subst 29384 8543 20 25109 29381
subst 12628 8543 8 29383 29385
mp 40 29377 29386
intro 29387
mp 210 29373 29388
mp 29227 2813 29389
intro 29390
gen 29391
mp 125 29221 29392
intro 29393
dne 29394
intro 29395
intro 29396
gen 29397
gen 29398
gen 29399
mp 655 29210 29400
intro 29401
imp 27864 10834
spec 473 20 2813
spec 29403 0 29404
+ 629 475
+ 15658 477
= 29406 29407
imp 29408 92
all 29409
imp 29410 92
imp 29411 92
all 29412
imp 29413 92
+ 597 595
+ 8543 598
= 29415 29416
imp 29417 92
all 29418
imp 29419 92
imp 29420 92
all 29421
imp 29422 92
= 676 27698
imp 29424 92
all 29425
imp 29426 92
imp 29427 92
all 29428
imp 29429 92
imp 29423 29430
+ 594 762
+ 597 764
= 29432 29433
imp 29434 92
all 29435
imp 29436 92
imp 29437 92
all 29438
imp 29439 92
imp 29440 11840
all 29441
+ 594 11407
+ 597 11286
= 29443 29444
imp 29445 92
all 29446
imp 29447 92
imp 29448 92
all 29449
imp 29450 92
= 28213 11409
imp 29452 92
all 29453
imp 29454 92
imp 29455 92
all 29456
imp 29457 92
imp 29451 29458
all 29459
all 29460
spec 619 20 2813
spec 29461 0 29462
spec 29442 1 29463
spec 29431 8 29464
+ 15420 595
= 29466 677
imp 29467 92
all 29468
imp 29469 92
imp 29470 92
all 29471
imp 29472 92
subst 8544 3423 8 24732 8547
refl 11
law 29475
spec 29126 11 29137
mp 637 29477 2813
subst 29125 11 11 29476 29478
subst 29473 8 3423 29474 29479
mp 29414 29465 29480
mp 27602 29405 29481
intro 29482
mp 638 2813 29483
= 29406 487
imp 29485 92
all 29486
imp 29487 92
imp 29488 92
all 29489
imp 29490 92
+ 15420 598
= 27606 29492
imp 29493 92
all 29494
imp 29495 92
imp 29496 92
all 29497
imp 29498 92
imp 29473 29499
spec 29135 11 29136
spec 29500 8 29501
+ 8488 598
= 27606 29503
imp 29504 92
all 29505
imp 29506 92
imp 29507 92
all 29508
imp 29509 92
imp 29430 29423
imp 11840 29440
all 29512
imp 29458 29451
all 29514
all 29515
spec 624 20 2813
spec 29516 0 29517
spec 29513 1 29518
spec 29511 8 29519
spec 27865 0 27866
mp 448 29521 2813
mp 27602 29520 29522
subst 29510 11 11 29476 29523
subst 29473 3423 8 24732 29524
mp 29491 29502 29525
intro 29526
mp 639 29484 29527
intro 29528
gen 29529
gen 29530
gen 29531
mp 645 29402 29532
intro 29533
= 476 27595
imp 29535 92
all 29536
imp 29537 92
imp 29538 92
all 29539
imp 29540 92
* 130 1
+ 20 29542
= 29543 460
imp 29544 92
all 29545
imp 29546 92
spec 29539 1 2813
= 28614 11514
spec 29545 0 2813
= 29543 0
= 166 0
+ 1 166
= 0 29553
= 29553 0
+ 1 4834
spec 6 4834 2813
= 29553 5
refl 11514
law 29559
subst 29558 73 4834 10680 29560
subst 29555 29556 4834 29557 29561
subst 29554 11514 4834 29562 29560
subst 29552 4834 11514 29563 10680
subst 10679 73 8 2813 10682
subst 546 73 11514 29564 29565
= 29543 28
mul0 20
law 29568
refl 28614
law 29570
subst 29567 27942 1 29569 29571
subst 29551 3423 8 24732 29572
subst 29551 8 11514 29566 29573
mp 29549 29550 29574
intro 29575
mp 29547 29548 29576
intro 29577
mp 29541 2813 29578
intro 29579
gen 29580
mp 470 2813 29581
intro 29582
dne 29583
intro 29584
gen 29585
gen 29586
mp 628 29534 29587
intro 29588
+ 130 504
+ 29590 762
+ 29222 764
= 29591 29592
imp 29593 92
all 29594
imp 29595 92
imp 29596 92
all 29597
imp 29598 92
+ 145 761
+ 29600 11407
+ 29236 11286
= 29601 29602
imp 29603 92
all 29604
imp 29605 92
imp 29606 92
all 29607
imp 29608 92
+ 29590 10908
= 29610 29592
imp 29611 92
all 29612
imp 29613 92
spec 29607 8 2813
spec 29612 0 2813
= 29610 0
+ 20 607
+ 130 11878
= 29619 0
+ 20 608
+ 130 11396
= 29622 0
+ 4170 597
+ 29222 762
= 0 29625
= 29625 0
+ 597 4170
+ 29222 1641
= 29629 0
+ 20 22661
+ 130 22241
+ 1641 131
= 29632 29633
spec 8577 4170 8578
spec 29634 130 29635
+ 20 22721
+ 130 22723
= 29638 131
refl 29637
law 29640
subst 29639 22721 22661 22726 29641
= 29223 15317
spec 15399 130 15400
spec 29643 4170 29644
subst 29630 29637 29631 29642 29645
subst 29630 29631 29624 29636 29646
= 29625 29223
refl 599
law 29649
subst 29648 598 4170 22796 29650
subst 29627 29628 29624 29647 29651
subst 29626 599 29624 29652 29650
= 29622 131
= 11396 146
subst 29655 598 4170 22796 12012
subst 11880 22721 22661 22726 29656
refl 29621
law 29658
subst 29654 608 22661 29657 29659
subst 29623 29631 29624 29636 29660
subst 29623 29624 599 29653 29661
= 29619 131
refl 29618
law 29664
subst 29663 607 608 2813 29665
subst 29620 29621 599 29662 29666
+ 1450 594
= 0 29619
+ 1450 145
+ 20 29670
+ 130 4613
+ 4610 131
= 29672 29673
spec 8577 1450 8578
spec 29674 145 29675
+ 145 1450
spec 12026 1450 12027
= 11878 9762
spec 22794 8 22795
refl 607
law 29681
subst 29679 595 1450 29680 29682
subst 11879 29677 29670 29678 29683
subst 29663 607 29670 29684 29665
subst 29620 29671 29668 29676 29685
subst 29669 29618 29668 29686 29665
+ 594 1450
+ 29590 4610
= 29689 0
+ 20 29677
+ 504 4610
+ 130 29692
= 29693 131
refl 29691
law 29695
subst 29694 29677 29670 29678 29696
+ 29590 0
+ 130 9762
= 29698 29699
spec 15399 145 15400
spec 29700 1450 29701
subst 29690 29691 29671 29697 29702
subst 29690 29671 29668 29676 29703
= 29610 29698
refl 596
law 29706
subst 29705 595 1450 29680 29707
subst 29617 29688 29668 29704 29708
subst 29617 29668 29618 29687 29709
subst 29617 29618 599 29667 29710
mp 600 29616 29711
intro 29712
mp 29614 29615 29713
intro 29714
mp 29609 2813 29715
intro 29716
gen 29717
mp 611 2813 29718
intro 29719
dne 29720
mp 29599 2813 29721
intro 29722
gen 29723
mp 614 2813 29724
intro 29725
dne 29726
intro 29727
gen 29728
gen 29729
gen 29730
gen 29731
mp 625 29589 29732
intro 29733
= 11878 765
imp 29735 92
all 29736
imp 29737 92
spec 28321 8 2813
spec 29736 0 2813
= 29618 29621
+ 0 11878
+ 0 11396
= 29742 29743
= 11878 11396
imp 29744 29745
+ 0 28664
= 29747 16
= 28664 8
imp 29748 29749
all 29750
spec 49 607 2813
spec 29751 608 29752
spec 29746 20 29753
= 0 29622
subst 29755 29621 29624 29661 29659
subst 29627 29624 29621 29756 29652
subst 29617 599 29621 29757 2813
= 0 29610
subst 29759 596 29668 29709 29707
subst 29620 29668 596 29760 29686
subst 29620 596 29621 29758 29761
mp 29741 29754 29762
mp 609 29740 29763
intro 29764
mp 29738 29739 29765
intro 29766
mp 28323 2813 29767
intro 29768
gen 29769
mp 602 2813 29770
intro 29771
dne 29772
mp 772 2813 29773
intro 29774
gen 29775
mp 605 2813 29776
intro 29777
dne 29778
intro 29779
gen 29780
gen 29781
gen 29782
gen 29783
mp 620 29734 29784
intro 29785
+ 166 0
= 29787 20
imp 29788 92
all 29789
imp 29790 92
= 131 166
imp 29792 92
all 29793
imp 29794 92
= 146 164
imp 29796 92
all 29797
imp 29798 92
= 165 8
imp 29800 92
all 29801
imp 29802 92
imp 29803 1234
imp 29799 29804
spec 20610 73 20611
spec 29805 8 29806
= 146 475
imp 29808 92
all 29809
imp 29810 92
imp 256 29811
spec 588 20 2813
spec 29812 0 29813
mp 209 2813 18923
intro 29815
mp 5495 18917 29816
mp 256 29814 29817
mp 29795 29807 29818
imp 29552 29803
spec 128 73 2813
spec 29820 8 29821
mp 468 29822 2813
mp 29791 29819 29823
intro 29824
= 166 346
subst 29826 0 1 2813 10682
subst 29552 27942 1 29569 29827
subst 546 73 1 29828 29565
mp 302 2813 29829
intro 29830
mp 210 29825 29831
mp 135 2813 29832
intro 29833
gen 29834
mp 470 2813 29835
intro 29836
dne 29837
intro 29838
intro 29839
gen 29840
gen 29841
mp 593 29786 29842
intro 29843
+ 3402 0
= 29845 72
imp 29846 92
all 29847
imp 29848 92
= 28 3402
imp 29850 92
all 29851
imp 29852 92
= 131 5826
imp 29854 92
all 29855
imp 29856 92
+ 5826 0
= 29858 8
imp 29859 92
all 29860
imp 29861 92
imp 29862 139
imp 29857 29863
spec 21859 3401 21860
spec 29864 62 29865
= 8 3401
imp 546 139
spec 128 8 2813
spec 29868 3401 29869
mp 29867 29870 3407
mp 29853 29866 29871
= 29858 166
imp 29873 92
all 29874
imp 29875 92
imp 256 29876
imp 11046 29877
= 165 475
imp 29879 92
all 29880
imp 29881 92
imp 126 29882
imp 21907 29883
all 29884
= 9762 130
imp 29886 92
all 29887
imp 29888 92
+ 10901 0
= 29890 166
imp 29891 92
all 29892
imp 29893 92
imp 126 29894
imp 29889 29895
all 29896
all 29897
spec 175 8 2813
spec 29898 8 29899
spec 29885 54 29900
spec 29878 0 29901
mp 11042 29902 11068
mp 256 29903 2813
mp 29849 29872 29904
intro 29905
gen 29906
gen 29907
mp 589 29844 29908
intro 29909
= 29787 145
imp 29911 92
imp 311 29912
imp 29913 92
imp 29914 92
all 29915
imp 29916 92
imp 307 29917
imp 29918 92
imp 27636 29919
imp 29920 92
imp 29921 92
all 29922
imp 26779 92
imp 286 29924
imp 29925 92
imp 29926 92
all 29927
imp 29928 92
imp 334 29929
imp 29930 92
imp 330 29931
imp 29932 92
imp 29933 92
all 29934
imp 29935 92
spec 342 20 2813
spec 29936 8 29937
= 476 27619
imp 29939 92
all 29940
imp 29941 92
imp 29942 92
all 29943
imp 29944 92
spec 29943 0 2813
+ 130 27942
= 28615 29947
spec 573 1 2813
= 459 0
+ 166 20
= 29951 0
+ 145 29542
= 0 29953
= 29953 0
= 29953 146
refl 29947
law 29957
subst 29956 27942 1 29569 29958
subst 29955 15658 130 15662 29959
subst 29954 29947 130 29960 29958
= 165 504
imp 29962 92
imp 539 29963
imp 29964 92
imp 29965 92
all 29966
imp 29967 92
imp 1001 29968
imp 29969 92
imp 27913 29970
imp 29971 92
imp 2243 4298
= 27656 504
imp 29974 92
all 29975
imp 29976 92
imp 29977 92
imp 311 29978
imp 29979 92
imp 1001 29980
imp 29981 92
imp 29973 29982
imp 29983 92
imp 29984 29911
imp 29972 29985
imp 725 302
= 29890 761
imp 29988 92
imp 22115 29989
imp 29990 92
imp 29991 92
all 29992
imp 29993 92
imp 731 29994
imp 29995 92
imp 29987 29996
imp 29997 92
imp 725 15200
= 749 761
imp 30000 92
all 30001
imp 30002 92
imp 30003 92
imp 539 30004
imp 30005 92
imp 731 30006
imp 30007 92
imp 29999 30008
imp 30009 92
imp 30010 541
imp 29998 30011
all 30012
= 313 1143
imp 30014 92
imp 311 30015
imp 30016 92
imp 30017 92
all 30018
imp 30019 92
imp 307 30020
imp 30021 92
imp 303 30022
imp 30023 92
imp 301 13247
= 347 1143
imp 30026 92
all 30027
imp 30028 92
imp 30029 92
imp 286 30030
imp 30031 92
imp 307 30032
imp 30033 92
imp 30025 30034
imp 30035 92
= 287 761
imp 30036 30037
imp 30024 30038
all 30039
all 30040
spec 569 130 2813
spec 30041 20 30042
spec 30013 0 30043
spec 29986 8 30044
mp 29921 30045 2813
mp 797 30046 2813
subst 29952 130 29947 29961 30047
+ 4834 8
= 0 29951
= 29951 45
refl 370
law 30052
subst 30051 73 4834 10680 30053
subst 30050 370 30049 30054 30053
+ 8 4834
spec 21729 4834 21730
= 459 28
refl 28615
law 30059
subst 30058 73 4834 10680 30060
subst 29950 30056 30049 30057 30061
subst 29950 30049 370 30055 30062
subst 29950 370 29947 30048 30063
mp 29948 29949 30064
intro 30065
mp 575 29946 30066
intro 30067
mp 29945 2813 30068
intro 30069
gen 30070
mp 29923 29938 30071
intro 30072
dne 30073
intro 30074
gen 30075
gen 30076
gen 30077
mp 582 29910 30078
intro 30079
imp 2243 301
+ 530 0
= 30082 504
imp 30083 92
imp 539 30084
imp 30085 92
imp 30086 92
all 30087
imp 30088 92
imp 1001 30089
imp 30090 92
imp 30081 30091
imp 30092 92
imp 29984 317
imp 30093 30094
imp 1001 30095
imp 30010 544
imp 29998 30097
imp 731 30098
all 30099
imp 30037 92
imp 286 30101
imp 30102 92
imp 30036 30103
imp 30024 30104
imp 307 30105
all 30106
all 30107
spec 563 130 2813
spec 30108 20 30109
spec 30100 8 30110
spec 30096 0 30111
mp 307 30112 11198
mp 324 30113 2813
mp 358 30114 2813
mp 288 2813 2813
intro 30116
intro 30117
mp 290 30115 30118
intro 30119
dne 30120
mp 288 2813 30121
intro 30122
= 1078 0
spec 6 0 2813
= 1078 16
= 312 0
= 312 4834
subst 30128 20 1 2813 10489
subst 30127 708 1 28567 30129
refl 287
law 30131
subst 30126 72 1 30130 30132
subst 30124 5 0 30125 30133
subst 30124 0 130 28190 30134
mp 288 2813 30135
intro 30136
mp 2030 30123 30137
intro 30138
dne 30139
intro 30140
intro 30141
gen 30142
gen 30143
gen 30144
gen 30145
mp 570 30080 30146
intro 30147
mp 321 2813 2813
intro 30149
intro 30150
mp 323 2813 30151
intro 30152
dne 30153
mp 307 30154 2813
= 1078 145
imp 30156 92
imp 2249 30157
imp 30158 92
+ 15995 0
= 30160 761
imp 30161 92
imp 22115 30162
imp 30163 92
imp 2244 92
imp 12628 30165
= 10473 504
imp 30167 92
imp 735 30168
imp 30169 92
+ 15995 20
= 30171 761
imp 30172 92
imp 3384 30173
imp 30174 92
imp 27996 28040
imp 30175 30176
= 503 1143
imp 30178 92
all 30179
imp 30180 92
* 761 504
+ 30182 130
= 30183 1143
imp 30184 92
imp 30181 30185
imp 30186 92
imp 21531 16878
imp 30188 92
imp 28016 30189
imp 30187 30190
all 30191
* 1143 761
+ 30193 20
= 30194 1288
imp 30195 92
imp 1565 30196
imp 30197 92
= 761 8
imp 30199 547
imp 30200 92
imp 28037 30201
imp 30198 30202
all 30203
all 30204
spec 28064 130 28080
spec 30205 8 30206
spec 30192 0 30207
spec 30177 20 30208
mp 30170 30209 2813
mp 27975 30210 2813
mp 2244 2813 2813
intro 30212
intro 30213
mp 30166 30211 30214
intro 30215
dne 30216
subst 30164 8 20 30217 2813
intro 30218
mp 27975 30219 28096
mp 535 2813 30220
intro 30221
gen 30222
mp 27969 2813 30223
intro 30224
dne 30225
intro 30226
mp 27970 30227 28110
intro 30228
mp 2249 30229 28118
intro 30230
mp 1001 28130 2813
mp 27973 30231 30232
intro 30233
mp 314 2813 2813
intro 30235
intro 30236
mp 316 2813 30237
intro 30238
dne 30239
mp 314 30234 30240
intro 30241
mp 311 2813 2813
intro 30243
intro 30244
mp 316 2813 30245
intro 30246
dne 30247
mp 311 30242 30248
intro 30249
mp 317 30250 2813
mp 30159 2813 30251
intro 30252
gen 30253
mp 319 30155 30254
intro 30255
dne 30256
intro 30257
intro 30258
intro 30259
gen 30260
gen 30261
gen 30262
gen 30263
mp 564 30148 30264
intro 30265
= 504 211
imp 30267 92
all 30268
spec 257 145 2813
spec 27561 145 27562
mp 21911 30271 27567
intro 28094
intro 30273
mp 534 2813 30274
intro 30275
dne 30276
mp 529 30272 30277
mp 731 30270 30278
= 145 20
imp 545 92
imp 30280 30281
imp 30282 92
* 211 145
+ 30284 130
= 30285 761
imp 30286 92
imp 16886 30287
imp 30288 92
* 211 20
+ 30290 8
= 30291 761
imp 30292 92
imp 191 30293
imp 30294 92
imp 20501 5914
imp 9853 30296
spec 232 145 2813
spec 30297 20 30298
= 525 186
imp 30300 92
all 30301
imp 30302 92
+ 23818 20
= 30304 1143
+ 61 145
= 30306 1143
imp 30307 1005
imp 30305 30308
imp 30303 30309
= 503 264
imp 30311 92
all 30312
imp 30313 92
+ 24958 130
= 30315 1288
+ 16128 504
= 30317 1288
imp 30318 222
imp 30316 30319
imp 30314 30320
all 30321
= 2045 502
imp 30323 92
all 30324
imp 30325 92
+ 3366 145
= 30327 1321
= 1186 1321
imp 30329 222
imp 30328 30330
imp 30326 30331
all 30332
all 30333
= 511 3795
= 514 3795
imp 30336 222
imp 30335 30337
imp 509 30338
all 30339
all 30340
all 30341
all 30342
spec 523 761 2813
spec 30343 0 30344
spec 21604 8 30345
spec 30334 130 30346
spec 30322 20 30347
spec 30310 145 30348
mp 191 30349 2813
mp 30292 30350 2813
mp 30286 30351 2813
mp 29889 30299 30352
= 2045 186
imp 30354 92
all 30355
imp 30356 92
+ 12704 145
= 30358 1143
+ 61 20
= 30360 1143
imp 30361 20501
imp 30359 30362
imp 30357 30363
= 2753 264
imp 30365 92
all 30366
imp 30367 92
+ 24958 504
= 30369 1288
+ 16128 130
= 30371 1288
imp 30372 222
imp 30370 30373
imp 30368 30374
all 30375
= 4029 502
imp 30377 92
all 30378
imp 30379 92
+ 3366 761
= 30381 1321
imp 30382 30330
imp 30380 30383
all 30384
all 30385
spec 21604 130 30345
spec 30386 8 30387
spec 30376 145 30388
spec 30364 20 30389
mp 16886 30390 2813
mp 30286 30391 2813
mp 30292 30392 2813
mp 21850 30353 30393
mp 30280 2813 30394
+ 30284 8
= 30285 30396
= 11892 45
imp 30398 30280
spec 21533 8 21534
spec 30399 30284 30400
= 30358 0
= 30304 30360
subst 15200 145 20 30394 21497
refl 30291
law 30405
subst 30403 20 145 30404 30406
= 0 30304
subst 30408 30291 761 2813 30406
subst 20008 30291 30396 30407 30409
subst 30402 761 30396 30410 2813
mp 30397 30401 30411
mp 545 30395 30412
intro 30413
intro 30414
mp 30292 2813 2813
intro 30416
intro 30417
mp 30294 2813 30418
intro 30419
dne 30420
mp 30292 30415 30421
intro 30422
mp 191 2813 2813
intro 30424
intro 30425
mp 30294 2813 30426
intro 30427
dne 30428
mp 191 30423 30429
intro 30430
+ 2660 20
= 30432 1143
imp 30433 92
imp 7292 30434
imp 30435 92
subst 30436 504 211 2813 2813
mp 30295 30431 30437
intro 30438
mp 30286 2813 2813
intro 30440
intro 30441
mp 30288 2813 30442
intro 30443
dne 30444
mp 30286 30439 30445
intro 30446
mp 16886 2813 2813
intro 30448
intro 30449
mp 30288 2813 30450
intro 30451
dne 30452
mp 16886 30447 30453
intro 30454
+ 4170 145
= 30456 1143
imp 30457 92
imp 16822 30458
imp 30459 92
subst 30460 504 211 2813 2813
mp 30289 30455 30461
mp 30283 2813 30462
intro 30463
gen 30464
mp 30269 30279 30465
intro 30466
dne 30467
intro 30468
intro 30469
gen 30470
gen 30471
gen 30472
gen 30473
gen 30474
gen 30475
mp 557 30266 30476
intro 30477
s 21537
+ 30479 0
= 30480 21537
imp 30481 92
all 30482
imp 30483 92
spec 199 511 2813
+ 21550 0
= 30486 21537
imp 30487 92
all 30488
imp 30489 92
= 30480 21550
imp 30491 92
all 30492
imp 30493 92
+ 7463 504
s 30495
+ 30496 0
* 1403 20
+ 30498 145
= 30497 30499
imp 30500 92
all 30501
imp 30502 92
+ 30499 0
= 30504 8
imp 30505 92
all 30506
imp 30507 92
= 30497 8
imp 30509 92
all 30510
imp 30511 92
imp 30508 30512
imp 30503 30513
* 3051 145
+ 30515 761
s 30516
+ 30517 0
= 30518 20
imp 30519 92
all 30520
imp 30521 92
= 30518 8
imp 30523 92
all 30524
imp 30525 92
imp 126 30526
imp 30522 30527
all 30528
s 511
spec 143 30530 2813
spec 30529 514 30531
spec 30514 511 30532
+ 7104 505
+ 30534 0
= 30535 21550
imp 30536 92
all 30537
imp 30538 92
= 30480 30534
imp 30540 92
all 30541
imp 30542 92
+ 7463 1403
= 30497 30544
imp 30545 92
all 30546
imp 30547 92
+ 30544 0
= 30549 8
imp 30550 92
all 30551
imp 30552 92
imp 30553 30512
imp 30548 30554
+ 510 502
spec 30529 30556 30531
spec 30555 514 30557
+ 7104 502
+ 30559 0
= 30560 30534
imp 30561 92
all 30562
imp 30563 92
= 30480 30559
imp 30565 92
all 30566
imp 30567 92
+ 7463 505
= 30497 30569
imp 30570 92
all 30571
imp 30572 92
+ 30569 0
= 30574 8
imp 30575 92
all 30576
imp 30577 92
imp 30578 30512
imp 30573 30579
+ 510 264
spec 30529 30581 30531
spec 30580 30556 30582
= 30530 30581
= 30479 0
imp 30585 30512
spec 128 30530 2813
spec 30586 30581 30587
= 0 30559
addS 510 130
law 30590
refl 30581
law 30592
subst 30589 30581 30530 30591 30593
mp 30584 30588 30594
mp 30568 30583 30595
+ 7104 0
= 30597 7104
imp 30598 92
all 30599
imp 30600 92
+ 7463 0
= 30602 7463
imp 30603 92
all 30604
imp 30605 92
+ 7463 8
= 30574 30607
imp 30608 92
all 30609
imp 30610 92
imp 16822 30611
imp 30606 30612
+ 30515 0
= 30614 30515
imp 30615 92
all 30616
imp 30617 92
+ 30515 20
+ 30619 0
+ 30515 8
= 30620 30621
imp 30622 92
all 30623
imp 30624 92
imp 126 30625
imp 30618 30626
all 30627
+ 20044 0
= 30629 130
imp 30630 92
all 30631
imp 30632 92
+ 20044 20
+ 30634 0
= 30635 153
imp 30636 92
all 30637
imp 30638 92
imp 126 30639
imp 30633 30640
all 30641
all 30642
spec 162 510 2813
spec 30643 510 30644
spec 30628 264 30645
spec 30613 502 30646
spec 110 510 2813
mp 30601 30647 30648
mp 509 30649 2813
mp 30564 30596 30650
mp 30543 30558 30651
+ 1505 0
= 30653 21550
imp 30654 92
all 30655
imp 30656 92
= 30535 1505
imp 30658 92
all 30659
imp 30660 92
= 30549 30498
imp 30662 92
all 30663
imp 30664 92
+ 30498 0
= 30666 8
imp 30667 92
all 30668
imp 30669 92
imp 30670 30553
imp 30665 30671
+ 30515 3051
+ 30673 0
= 30674 20
imp 30675 92
all 30676
imp 30677 92
= 30674 8
imp 30679 92
all 30680
imp 30681 92
imp 126 30682
imp 30678 30683
all 30684
spec 143 30556 2813
spec 30685 513 30686
spec 30672 514 30687
* 505 186
+ 30689 0
= 30690 1505
imp 30691 92
all 30692
imp 30693 92
= 30535 30689
imp 30695 92
all 30696
imp 30697 92
* 1403 264
= 30549 30699
imp 30700 92
all 30701
imp 30702 92
+ 30699 0
= 30704 8
imp 30705 92
all 30706
imp 30707 92
imp 30708 30553
imp 30703 30709
* 502 9
spec 30685 30711 30686
spec 30710 513 30712
= 30556 30711
= 30534 0
imp 30715 30553
spec 128 30556 2813
spec 30716 30711 30717
= 0 30689
mulS 502 8
law 30720
refl 30711
law 30722
subst 30719 30711 30556 30721 30723
mp 30714 30718 30724
mp 30698 30713 30725
= 30704 2096
imp 30727 92
all 30728
imp 30729 92
imp 7292 30730
imp 7462 30731
= 4029 3051
imp 30733 92
all 30734
imp 30735 92
* 3051 20
+ 30737 0
= 30738 3052
imp 30739 92
all 30740
imp 30741 92
imp 126 30742
imp 30736 30743
all 30744
= 4176 130
imp 30746 92
all 30747
imp 30748 92
+ 9033 0
= 30750 166
imp 30751 92
all 30752
imp 30753 92
imp 126 30754
imp 30749 30755
all 30756
all 30757
spec 175 502 2813
spec 30758 502 30759
spec 30745 9 30760
spec 30732 0 30761
mp 7458 30762 7496
mp 204 30763 2813
mp 30694 30726 30764
mp 30661 30688 30765
= 514 514
spec 30655 20 2813
mp 30767 30768 21662
intro 30769
mp 30657 30766 30770
mp 30539 30652 30771
mp 30494 30533 30772
= 514 511
= 21550 0
imp 30775 30508
spec 128 514 2813
spec 30776 511 30777
= 0 21537
refl 511
law 30780
subst 30779 511 504 2813 30781
subst 30775 504 511 30782 2813
mp 30774 30778 30783
mp 30490 30773 30784
mp 30484 30485 30785
intro 30786
mp 204 30787 27130
intro 30788
dne 30789
intro 30790
intro 30791
intro 30792
gen 30793
gen 30794
gen 30795
gen 30796
gen 30797
gen 30798
mp 524 30478 30799
intro 30800
imp 389 92
spec 227 8 24033
imp 936 928
spec 224 8 2813
spec 30804 0 30805
mp 218 30806 2813
mp 222 30803 30807
spec 29868 0 29869
subst 389 0 8 2813 6537
mp 122 30809 30810
mp 126 2813 30811
intro 30812
mp 30802 30808 30813
intro 30814
gen 30815
gen 30816
mp 501 30801 30817
intro 30818
spec 11402 0 2813
= 478 476
spec 11390 8 2813
+ 145 10901
= 0 30823
refl 476
law 30825
subst 30824 476 478 2813 30826
mp 30821 30822 30827
intro 30828
mp 11392 30820 30829
intro 30830
mp 11404 2813 30831
intro 30832
gen 30833
mp 481 2813 30834
intro 30835
dne 30836
mp 11395 2813 30837
intro 30838
gen 30839
mp 484 2813 30840
intro 30841
dne 30842
intro 30843
gen 30844
gen 30845
gen 30846
mp 498 30819 30847
intro 30848
+ 130 164
= 477 30850
imp 30851 92
all 30852
imp 30853 92
= 477 164
imp 30855 92
all 30856
imp 30857 92
= 598 5813
imp 30859 92
all 30860
imp 30861 92
= 598 145
imp 30863 92
all 30864
imp 30865 92
imp 30862 30866
imp 10844 30867
= 764 21
imp 30869 92
all 30870
imp 30871 92
= 764 20
imp 30873 92
all 30874
imp 30875 92
imp 30872 30876
imp 29343 30877
all 30878
spec 457 130 2813
spec 30879 20 30880
spec 30868 166 30881
= 166 166
spec 30856 8 2813
refl 166
law 30885
mp 30883 30884 30886
intro 30887
mp 30858 30882 30888
= 346 459
spec 30852 0 2813
= 475 0
= 0 30850
refl 459
law 30894
subst 30893 459 460 2813 30895
+ 1 475
= 0 30897
= 30897 0
+ 1 2660
spec 6 2660 2813
= 30897 5
refl 460
law 30903
subst 30902 346 2660 15898 30904
subst 30899 30900 2660 30901 30905
subst 30898 460 2660 30906 30904
subst 30892 2660 460 30907 15898
subst 30892 460 459 30896 30908
mp 30890 30891 30909
intro 30910
mp 30854 30889 30911
mp 2213 2813 30912
intro 30913
gen 30914
mp 463 2813 30915
intro 30916
dne 30917
mp 440 2813 30918
intro 30919
gen 30920
mp 466 2813 30921
intro 30922
dne 30923
intro 30924
gen 30925
gen 30926
mp 474 30849 30927
intro 30928
= 346 22316
imp 30930 92
all 30931
imp 30932 92
= 477 21
imp 30934 92
all 30935
imp 30936 92
imp 30937 10834
imp 17904 30938
= 598 21
imp 30940 92
all 30941
imp 30942 92
imp 30943 10844
imp 10840 30944
all 30945
spec 452 20 2813
spec 30946 0 30947
spec 30939 8 30948
mp 448 30949 2813
subst 10834 11 16 22540 2813
mp 30933 30950 30951
intro 30952
intro 30953
gen 30954
gen 30955
gen 30956
mp 458 30929 30957
intro 30958
= 477 629
imp 30960 92
all 30961
+ 15420 0
= 30963 145
imp 30964 92
all 30965
imp 30966 92
subst 344 20 1 2813 6857
spec 105 145 2813
subst 29343 1 20 30968 30969
intro 30970
= 131 1
imp 30972 92
all 30973
imp 30974 92
spec 435 20 2813
+ 1 145
= 29223 30977
imp 30978 92
all 30979
imp 30980 92
+ 1 8
= 15397 30982
imp 30983 92
all 30984
imp 30985 92
= 146 1
imp 30987 92
all 30988
imp 30989 92
imp 30986 30990
= 14433 21
imp 30992 92
all 30993
imp 30994 92
imp 30995 20607
all 30996
spec 184 20 2813
spec 30997 1 30998
spec 30991 130 30999
= 30963 30977
imp 31001 92
all 31002
imp 31003 92
= 29223 15420
imp 31005 92
all 31006
imp 31007 92
+ 504 145
= 29237 31009
imp 31010 92
all 31011
imp 31012 92
+ 31009 0
= 31014 8
imp 31015 92
all 31016
imp 31017 92
imp 31018 29249
imp 31013 31019
+ 1 130
spec 29264 629 29265
spec 31020 31021 31022
= 597 629
= 29222 0
imp 31025 29249
spec 128 597 2813
spec 31026 629 31027
= 0 15420
refl 629
law 31030
subst 31029 629 597 15423 31031
mp 31024 31028 31032
mp 31008 31023 31033
= 146 30977
imp 31035 92
all 31036
imp 31037 92
= 31014 504
imp 31039 92
all 31040
imp 31041 92
imp 20376 31018
imp 31042 31043
+ 761 504
+ 31045 0
= 31046 20
imp 31047 92
all 31048
imp 31049 92
= 31046 8
imp 31051 92
all 31052
imp 31053 92
imp 126 31054
imp 31050 31055
all 31056
spec 143 629 2813
spec 31057 130 31058
spec 31044 31021 31059
mp 30967 31060 2813
= 130 31021
spec 21895 31021 21896
= 0 30977
spec 6 130 2813
refl 31021
law 31066
subst 31064 31021 130 31065 31067
mp 31062 31063 31068
mp 31038 31061 31069
mp 31004 31034 31070
mp 30981 31000 31071
mp 30975 30976 31072
mp 301 30971 31073
intro 31074
= 27992 145
imp 31076 92
all 31077
imp 31078 92
= 30963 595
imp 31080 92
all 31081
imp 31082 92
= 31014 10908
imp 31084 92
all 31085
imp 31086 92
+ 10908 0
= 31088 8
imp 31089 92
all 31090
imp 31091 92
imp 31092 31018
imp 31087 31093
spec 31057 477 31058
spec 31094 130 31095
= 629 477
= 15420 0
imp 31098 31018
spec 128 629 2813
spec 31099 477 31100
= 0 595
refl 477
law 31103
subst 31102 477 629 2813 31104
mp 31097 31101 31105
mp 31083 31096 31106
= 29890 145
imp 31108 92
all 31109
imp 31110 92
= 27992 10901
imp 31112 92
all 31113
imp 31114 92
= 31088 28006
imp 31116 92
all 31117
imp 31118 92
+ 28006 0
= 31120 8
imp 31121 92
all 31122
imp 31123 92
imp 31124 31092
imp 31119 31125
+ 11874 0
= 31127 20
imp 31128 92
all 31129
imp 31130 92
= 31127 8
imp 31132 92
all 31133
imp 31134 92
imp 126 31135
imp 31131 31136
all 31137
spec 143 477 2813
spec 31138 475 31139
spec 31126 130 31140
= 4877 761
imp 31142 92
all 31143
imp 31144 92
= 31088 762
imp 31146 92
all 31147
imp 31148 92
imp 126 31149
imp 31145 31150
+ 12060 0
= 31152 11407
imp 31153 92
all 31154
imp 31155 92
imp 126 31156
imp 9013 31157
all 31158
= 7284 130
imp 31160 92
all 31161
imp 31162 92
+ 28668 0
= 31164 166
imp 31165 92
all 31166
imp 31167 92
imp 126 31168
imp 31163 31169
all 31170
all 31171
spec 175 145 2813
spec 31172 145 31173
spec 31159 0 31174
spec 31151 8 31175
spec 110 145 2813
mp 29277 31176 31177
mp 222 31178 30807
mp 31115 31141 31179
= 475 130
= 10901 0
imp 31182 31124
spec 128 475 2813
spec 31183 130 31184
mp 31181 31185 2813
mp 31111 31180 31186
mp 31079 31107 31187
mp 30967 31075 31188
mp 17908 2813 31189
intro 31190
= 764 145
imp 31192 92
all 31193
imp 31194 92
spec 31193 0 2813
= 11388 15420
= 22800 11892
= 762 145
imp 31198 31199
+ 0 12060
= 31201 16
= 12060 8
imp 31202 31203
all 31204
spec 49 598 2813
spec 31205 130 31206
spec 31200 145 31207
= 763 0
+ 10901 598
+ 28006 762
= 31211 0
* 504 28
* 761 153
= 31214 0
= 31214 764
refl 31213
law 31217
subst 31216 28 8 2813 31218
subst 31215 595 15420 2813 31219
= 0 31214
* 761 131
+ 28006 764
= 31222 31223
* 1143 11
+ 11407 11286
= 31225 31226
all 31227
spec 77 504 2813
spec 31228 20 31229
spec 31224 0 31230
subst 31221 31213 31210 31231 31218
subst 31212 31213 15420 31220 31232
= 763 22800
= 0 28006
refl 10901
law 31236
subst 31235 10901 145 2813 31237
refl 11388
law 31239
subst 31234 145 10901 31238 31240
subst 31209 31210 15420 31233 31241
mp 31197 31208 31242
mp 17905 31196 31243
intro 31244
mp 31195 2813 31245
intro 31246
gen 31247
mp 125 2813 31248
intro 31249
dne 31250
mp 17908 2813 31251
intro 31252
mp 218 31191 31253
intro 31254
dne 31255
mp 17908 2813 31256
intro 31257
gen 31258
mp 30962 2813 31259
intro 31260
dne 31261
mp 17904 2813 31262
intro 31263
gen 31264
mp 439 2813 31265
intro 31266
dne 31267
intro 31268
intro 31269
gen 31270
gen 31271
gen 31272
mp 453 30959 31273
intro 31274
spec 232 0 2813
spec 231 1 31276
mp 434 31277 2813
mp 115 31278 18801
intro 31279
gen 31280
mp 436 31275 31281
intro 31282
spec 17863 0 2813
subst 4975 417 8 18934 4995
mp 422 31284 31285
intro 31286
mp 17865 2813 31287
intro 31288
gen 31289
mp 420 2813 31290
intro 31291
dne 31292
intro 31293
mp 426 2813 31294
spec 17845 0 2813
subst 27207 399 8 2813 4993
subst 546 399 417 4995 31297
mp 418 31296 31298
intro 31299
mp 17847 2813 31300
intro 31301
gen 31302
mp 424 2813 31303
intro 31304
dne 31305
intro 31306
mp 427 31295 31307
intro 31308
gen 31309
mp 431 31283 31310
intro 31311
= 11 54
imp 31313 92
all 31314
imp 31315 92
spec 231 54 31276
spec 249 54 11162
mp 408 2813 2813
intro 31319
intro 31320
mp 410 2813 31321
intro 31322
dne 31323
mp 394 31324 5515
mp 398 2813 2813
intro 31326
intro 31327
mp 406 31325 31328
intro 31329
dne 31330
mp 398 31318 31331
mp 31316 31317 31332
mp 256 31333 29817
intro 31334
intro 31335
gen 31336
gen 31337
mp 416 31312 31338
intro 31339
= 287 145
imp 31341 92
imp 286 31342
imp 31343 92
imp 31344 92
all 31345
imp 31346 92
imp 31347 92
all 31348
imp 31349 92
imp 256 31350
spec 299 8 2813
spec 31351 0 31352
mp 256 31353 29817
imp 358 92
all 31355
imp 31356 92
imp 29984 92
all 31358
imp 31359 92
spec 31358 0 2813
imp 317 29984
imp 544 30010
all 31363
imp 30103 30036
all 31365
all 31366
spec 362 130 2813
spec 31367 20 31368
spec 31364 8 31369
spec 31362 0 31370
mp 291 31371 2813
mp 358 31361 31372
intro 31373
mp 31360 2813 31374
intro 31375
gen 31376
mp 293 2813 31377
intro 31378
dne 31379
mp 31357 2813 31380
intro 31381
gen 31382
mp 296 31354 31383
intro 31384
dne 31385
mp 384 2813 31386
intro 31387
imp 209 8656
+ 62 20
= 31390 20
imp 31391 92
all 31392
imp 31393 92
imp 31394 92
imp 204 31395
imp 31396 92
imp 256 31397
imp 31398 92
imp 31389 31399
imp 31400 92
spec 382 8 2813
mp 31389 2813 8964
spec 5496 0 5497
mp 256 31404 2813
mp 5494 31405 10550
intro 31406
dne 31407
intro 31408
mp 31398 31403 31409
intro 31410
mp 31401 31402 31411
intro 31412
mp 384 2813 31413
intro 31414
mp 210 31388 31415
intro 31416
dne 31417
gen 31418
gen 31419
mp 386 31340 31420
intro 31421
spec 5496 20 5497
imp 204 256
imp 26450 31424
spec 26387 211 26388
spec 31425 20 31426
spec 27564 0 27565
mp 115 31428 18801
mp 262 31427 31429
mp 290 2813 11202
intro 31431
dne 31432
mp 286 31430 31433
mp 307 31423 31434
mp 11186 31435 30968
intro 31436
dne 31437
intro 31438
mp 345 2813 31439
mp 286 2813 31433
spec 349 8 2813
mp 290 2813 30118
intro 31443
dne 31444
mp 288 31442 31445
intro 31446
mp 351 31441 31447
intro 31448
intro 31449
mp 355 31440 31450
intro 31451
intro 31452
gen 31453
gen 31454
gen 31455
gen 31456
mp 363 31422 31457
intro 31458
imp 29923 92
imp 544 92
all 31461
imp 31462 92
imp 1001 31463
imp 31464 92
imp 27655 31465
imp 31466 92
imp 31467 92
all 31468
imp 31469 92
spec 31468 8 2813
imp 317 30093
imp 544 29998
all 31473
imp 30103 30024
all 31475
all 31476
spec 328 130 2813
spec 31477 20 31478
spec 31474 8 31479
spec 31472 0 31480
mp 291 31481 2813
mp 324 31471 31482
intro 31483
mp 31470 2813 31484
intro 31485
gen 31486
mp 293 2813 31487
intro 31488
dne 31489
mp 31460 2813 31490
intro 31491
gen 31492
mp 296 31354 31493
intro 31494
dne 31495
mp 341 2813 31496
intro 31497
imp 209 27886
+ 27938 0
= 31500 20
imp 31501 92
imp 369 31502
imp 31503 92
imp 31504 92
all 31505
imp 31506 92
imp 256 31507
imp 31508 92
imp 31499 31509
imp 31510 92
spec 339 1 2813
mp 31499 2813 27935
mp 31508 31513 31409
intro 31514
mp 31511 31512 31515
intro 31516
mp 341 2813 31517
intro 31518
mp 210 31498 31519
intro 31520
dne 31521
gen 31522
gen 31523
mp 343 31459 31524
intro 31525
mp 303 2813 31439
spec 318 0 2813
mp 291 31528 2813
intro 31529
intro 31530
mp 321 31527 31531
intro 31532
intro 31533
gen 31534
gen 31535
gen 31536
gen 31537
mp 329 31526 31538
intro 31539
imp 29917 92
all 31541
imp 31542 92
imp 29929 92
all 31544
imp 31545 92
+ 16128 8
= 31547 145
imp 31548 92
all 31549
imp 31550 92
imp 31551 92
imp 18777 31552
imp 31553 92
imp 31554 92
all 31555
spec 281 0 2813
spec 280 20 31557
+ 3366 0
= 31559 504
imp 31560 92
imp 11161 31561
imp 31562 92
imp 31563 92
all 31564
imp 31565 92
imp 31566 92
all 31567
imp 31568 92
+ 510 0
= 31570 761
imp 31571 92
imp 23916 31572
imp 31573 92
imp 31574 92
all 31575
imp 31576 92
imp 31577 92
all 31578
imp 31579 92
spec 31578 0 2813
imp 1185 31549
imp 31582 92
spec 31564 8 2813
mp 31548 21706 2813
intro 31585
mp 31583 31584 31586
intro 31587
mp 31566 31581 31588
intro 31589
mp 31580 2813 31590
intro 31591
gen 31592
mp 31550 2813 31593
intro 31594
dne 31595
intro 31596
mp 31551 2813 2813
intro 31598
intro 31599
mp 31553 2813 31600
intro 31601
dne 31602
mp 31551 31597 31603
intro 31604
mp 18777 2813 2813
intro 31606
intro 31607
mp 31553 2813 31608
intro 31609
dne 31610
mp 18777 31605 31611
intro 31612
mp 31554 31613 2813
mp 31569 2813 31614
intro 31615
gen 31616
mp 31556 31558 31617
intro 31618
dne 31619
subst 31546 211 8 25480 31620
mp 31543 2813 31621
intro 31622
gen 31623
mp 214 25463 31624
intro 31625
dne 31626
intro 31627
gen 31628
gen 31629
mp 300 31540 31630
intro 31631
= 270 186
imp 31633 92
all 31634
imp 31635 92
imp 31636 92
imp 268 31637
imp 31638 92
imp 31639 92
all 31640
imp 31641 92
imp 280 31642
all 31643
= 31547 1
imp 31645 92
all 31646
imp 31647 92
imp 31648 92
imp 18777 31649
imp 31650 92
imp 31651 92
all 31652
imp 31653 92
ind 280
+ 61 1
= 31656 1
imp 31657 92
all 31658
imp 31659 92
imp 31660 92
imp 262 31661
imp 31662 92
spec 31652 1 2813
* 211 1
+ 31665 1
= 31666 1
spec 31658 1 2813
* 9 1
+ 31669 1
= 31670 0
mul0 211
law 31672
add0 31665
law 31674
subst 31671 31665 1 31673 31675
mp 31667 31668 31676
intro 31677
mp 31660 26379 31678
intro 31679
mp 31663 31664 31680
intro 31681
mp 31654 31655 31682
+ 513 8
= 31684 264
imp 31685 92
all 31686
imp 31687 92
imp 31688 92
imp 11161 31689
imp 31690 92
imp 31691 92
all 31692
imp 31693 92
mp 274 2813 2813
intro 31695
intro 31696
mp 276 2813 31697
intro 31698
dne 31699
+ 9475 8
= 31701 502
imp 31702 92
all 31703
imp 31704 92
imp 31705 92
imp 23916 31706
imp 31707 92
imp 31708 92
all 31709
imp 31710 92
= 9 264
imp 31712 92
= 19750 502
imp 31714 92
all 31715
imp 31716 92
+ 513 186
= 31718 264
imp 31719 92
all 31720
imp 31721 92
imp 31722 92
imp 31717 31723
imp 31724 92
spec 31709 9 2813
imp 24725 92
= 16835 8
imp 31728 92
all 31729
imp 31730 92
imp 31727 31731
imp 7292 31732
spec 228 9 2813
spec 31733 264 31734
mp 20796 31735 2813
mp 31713 31736 2813
mp 31717 2813 31737
+ 269 9
= 31739 186
spec 31720 0 2813
+ 510 186
= 31742 0
s 270
s 21526
= 31745 211
refl 31744
law 31747
subst 31746 270 20 2813 31748
addS 269 8
law 31750
subst 31743 31744 186 31749 31751
mp 31740 31741 31752
intro 31753
mp 31722 31738 31754
intro 31755
mp 31725 31726 31756
intro 31757
mp 31711 2813 31758
intro 31759
+ 513 1
= 31761 264
imp 31762 92
all 31763
imp 31764 92
imp 31765 92
imp 21915 31766
imp 31767 92
spec 31709 1 2813
spec 262 130 2813
mp 21915 2813 31770
* 264 211
+ 31772 1
= 31773 186
spec 31763 211 2813
+ 30711 1
= 31776 0
+ 269 264
= 30556 0
+ 67 0
+ 67 186
= 31780 31781
= 0 502
refl 9
law 31784
subst 26456 9 264 2813 31785
refl 264
law 31787
subst 31783 264 9 31786 31788
+ 61 9
refl 31790
law 31791
subst 31782 9 264 31789 31792
subst 31779 31739 186 31752 31793
mulS 264 0
law 31795
add0 31772
law 31797
subst 31777 31772 31778 31796 31798
subst 31777 31778 186 31794 31799
mp 31774 31775 31800
intro 31801
mp 31765 31771 31802
intro 31803
mp 31768 31769 31804
intro 31805
mp 31711 2813 31806
intro 31807
mp 31713 31760 31808
intro 31809
dne 31810
mp 31711 2813 31811
intro 31812
gen 31813
mp 273 31700 31814
intro 31815
dne 31816
intro 31817
mp 276 2813 21690
intro 31819
dne 31820
mp 268 31818 31821
mp 31694 2813 31822
intro 31823
gen 31824
mp 279 2813 31825
intro 31826
dne 31827
intro 31828
gen 31829
mp 31644 31683 31830
gen 31831
mp 282 31632 31832
intro 31833
gen 31429
mp 263 31834 31835
intro 31836
spec 216 0 2813
mp 210 31838 31407
intro 31839
gen 31840
mp 258 31837 31841
intro 31842
= 18848 2823
imp 31844 92
all 31845
imp 31846 92
= 15397 21
imp 31848 92
all 31849
imp 31850 92
imp 31851 21856
all 31852
spec 184 8 2813
spec 31853 0 31854
spec 182 54 31855
= 187 2823
imp 31857 92
all 31858
imp 31859 92
= 18848 186
imp 31861 92
all 31862
imp 31863 92
= 18881 264
imp 31865 92
all 31866
imp 31867 92
imp 7292 18889
imp 31868 31869
+ 15527 0
= 31871 20
imp 31872 92
all 31873
imp 31874 92
= 31871 8
imp 31876 92
all 31877
imp 31878 92
imp 126 31879
imp 31875 31880
all 31881
spec 143 2823 2813
spec 31882 9 31883
spec 31870 2822 31884
= 2823 9
imp 24728 18889
spec 128 2823 2813
spec 31887 9 31888
subst 26456 9 3652 24742 31785
subst 24728 3652 9 31890 24726
mp 31886 31889 31891
mp 31864 31885 31892
imp 204 7292
imp 30303 31894
spec 7305 211 7306
spec 31895 2822 31896
mp 191 31897 2813
mp 18843 31898 18861
mp 31860 31893 31899
mp 31847 31856 31900
intro 31901
gen 31902
gen 31903
mp 251 31843 31904
intro 31905
imp 135 92
= 239 238
= 238 15978
imp 31909 11222
imp 24701 31910
= 15978 239
imp 31912 545
imp 21856 31913
all 31914
spec 244 8 2813
spec 31915 20 31916
spec 31911 0 31917
imp 26414 1005
spec 224 20 2813
spec 31919 8 31920
mp 31907 31921 2813
mp 1016 31918 31922
* 130 9
= 0 31924
refl 238
law 31926
subst 31925 238 239 2813 31927
mp 31908 31923 31928
subst 364 8 20 31929 3621
mp 40 2813 31930
intro 31931
= 15978 238
imp 31933 6848
imp 150 31934
* 145 211
= 31936 239
imp 31937 28038
imp 20607 31938
all 31939
spec 244 20 2813
spec 31940 8 31941
spec 31935 0 31942
mp 135 31943 2813
mp 240 31944 2813
mp 40 2813 31945
intro 31946
mp 31907 31932 31947
intro 31948
dne 31949
intro 31950
gen 31951
gen 31952
gen 31953
mp 248 31906 31954
intro 31955
= 25924 1
= 145 146
= 0 8488
refl 15658
law 31960
subst 31959 15658 130 15662 31961
subst 31958 1 0 10550 31962
subst 4422 131 20 2813 31963
intro 31964
= 31780 1
= 19139 1
imp 31967 209
spec 236 67 2813
spec 31968 0 31969
+ 10483 8
= 31971 0
= 0 26423
mulS 0 8
law 31974
refl 25924
law 31976
subst 31973 25924 31780 31975 31977
subst 31972 25924 1 2813 31978
mp 31966 31970 31979
mp 209 31965 31980
intro 31981
+ 31924 25924
+ 31924 1
= 31983 31984
+ 0 26423
= 31986 2
= 26423 1
imp 31987 31988
+ 0 26428
= 31990 16
= 26428 8
imp 31991 31992
all 31993
spec 49 25924 2813
spec 31994 1 31995
spec 31989 31924 31996
* 145 186
+ 31998 26423
= 31999 0
* 131 9
* 5813 186
= 32002 0
* 20 9
* 130 186
= 32005 0
+ 31998 1
= 0 32007
add0 31924
law 32009
refl 31984
law 32011
subst 32008 31984 31924 32010 32012
= 0 31998
refl 31924
law 32015
subst 32014 31924 32004 2813 32016
subst 32006 31924 31984 32013 32017
= 32002 27022
refl 32001
law 32020
subst 32019 131 20 2813 32021
subst 32003 32004 31984 32018 32022
+ 3902 130
+ 67 32024
+ 0 32025
= 0 32002
* 2750 3652
* 4026 8591
= 32029 0
+ 0 67
+ 32031 32024
+ 24971 0
+ 8 19139
= 32033 32034
spec 25 67 4893
spec 32035 32024 32036
* 0 3652
* 130 3652
+ 32038 32039
* 8 8591
* 145 8591
+ 32041 32042
= 32043 0
+ 32031 32039
+ 24971 32042
= 32046 32033
= 32042 0
+ 130 3902
spec 11893 3902 11894
+ 5826 166
+ 2828 164
= 32052 0
+ 130 166
+ 145 164
= 32055 146
refl 32054
law 32057
subst 32056 166 3902 16015 32058
= 32052 25271
spec 56 130 2813
refl 32051
law 32062
subst 32060 5826 130 32061 32063
subst 32053 32054 32049 32059 32064
* 145 252
+ 2828 477
= 32066 32067
spec 25041 54 25042
spec 32068 8 32069
subst 32048 32051 32049 32065 32070
subst 32048 32049 32024 32050 32071
refl 32045
law 32073
subst 32047 32039 32024 32072 32074
+ 0 32042
= 32043 32076
= 32041 0
+ 55 67
+ 3401 10483
+ 0 10483
= 32080 32081
refl 32079
law 32083
subst 32082 55 0 10404 32084
spec 10416 8 10418
subst 32078 32079 32031 32085 32086
refl 32040
law 32088
subst 32077 32038 32031 32087 32089
subst 32044 32045 32032 32075 32090
* 4026 0
+ 62 477
= 32092 32093
spec 82 130 22420
spec 32094 3652 32095
subst 32030 32040 32032 32091 32096
subst 32030 32032 32026 32037 32097
* 2750 9
* 4026 186
= 32100 32092
refl 32099
law 32102
subst 32101 9 3652 24742 32103
subst 32019 131 2750 14713 32021
subst 32003 32099 32028 32104 32105
subst 32003 32028 32026 32098 32106
subst 32027 32001 32026 32107 32021
+ 32024 32031
+ 2311 145
+ 32110 24971
= 32111 0
+ 67 130
+ 0 32113
+ 3902 32114
+ 10483 145
+ 8 32116
+ 2311 32117
= 32118 0
+ 3902 32113
+ 0 32120
+ 2311 32116
+ 8 32122
= 32123 11
+ 2311 19139
+ 10483 24186
= 32125 32126
spec 25163 67 25164
spec 32127 130 32128
refl 32121
law 32130
subst 32124 32120 32025 32129 32131
spec 25163 0 25164
spec 24188 32113 32133
subst 32119 32121 32026 32132 32134
+ 130 32031
+ 3902 32136
+ 145 24971
+ 2311 32138
= 32139 24186
= 32138 0
+ 130 67
+ 0 32142
+ 145 10483
+ 8 32144
= 32145 11
spec 11893 67 11894
refl 32143
law 32148
subst 32146 32142 32113 32147 32149
spec 8576 67 14392
subst 32141 32143 32114 32150 32151
refl 32137
law 32153
subst 32140 32136 32114 32152 32154
+ 32110 0
+ 2311 146
= 32156 32157
+ 1411 8
+ 32159 0
= 32160 25159
all 32161
spec 26 3902 2813
spec 32162 130 32163
spec 32158 32031 32164
subst 32112 32137 32115 32155 32165
subst 32112 32115 32026 32135 32166
+ 32024 25924
+ 32110 26423
= 32169 32156
= 26423 0
= 26423 62
subst 32172 9 3652 24742 31977
subst 32171 32038 32031 32087 32173
refl 32168
law 32175
subst 32170 25924 32031 32174 32176
= 31999 31986
= 31998 0
= 31998 477
subst 32180 9 3652 24742 32016
subst 32179 32039 32024 32072 32181
refl 31983
law 32183
subst 32178 31924 32024 32182 32184
subst 32000 32168 32109 32177 32185
subst 32000 32109 32026 32167 32186
subst 32000 32026 32001 32108 32187
subst 32000 32001 31984 32023 32188
mp 31985 31997 32189
mp 31957 31982 32190
mp 6848 2813 32191
intro 32192
gen 32193
mp 134 2813 32194
intro 32195
dne 32196
intro 32197
intro 32198
gen 32199
gen 32200
gen 32201
mp 245 31956 32202
intro 32203
+ 8 211
= 32205 1
= 211 1
imp 32206 32207
imp 235 32208
all 32209
= 2 1
imp 32211 27886
ind 235
mp 32212 32213 27935
= 12 1
nz 11
law 32216
s 21
= 32218 0
+ 20 9
= 0 32220
addS 8 0
law 32222
refl 32205
law 32224
subst 32221 32205 12 32223 32225
subst 32219 32205 1 2813 32226
mp 32215 32217 32227
intro 32228
dne 32229
intro 32230
intro 32231
gen 32232
mp 32210 32214 32233
gen 32234
mp 237 32204 32235
intro 32236
spec 7305 0 7306
spec 11175 8 32238
spec 19910 0 19911
mp 126 32240 2813
mp 205 32241 2813
mp 204 32239 32242
mp 222 32243 2813
mp 19510 19511 32244
intro 32245
dne 32246
intro 32247
intro 32248
gen 32249
gen 32250
mp 233 32237 32251
intro 32252
mp 210 31838 2813
= 503 130
imp 32255 92
all 32256
imp 32257 92
spec 32256 0 2813
+ 502 8
= 32260 0
= 0 151
refl 153
law 32263
subst 32262 153 20 2813 32264
subst 344 20 153 32265 6857
= 32260 146
+ 54 2750
+ 130 211
+ 145 9
= 0 32270
= 32270 0
+ 145 3652
= 32273 0
+ 54 5813
= 32275 252
refl 8572
law 32277
subst 32276 131 2750 14713 32278
spec 14491 0 14492
subst 32274 8572 32268 32279 32280
= 32270 146
refl 32269
law 32283
subst 32282 211 252 3435 32284
subst 32272 8571 32268 32281 32285
subst 32271 32269 32268 32286 32284
+ 15523 0
+ 15597 8
= 32289 0
spec 15611 0 15612
subst 32290 8572 32268 32279 32291
= 32260 16
refl 525
law 32294
subst 32293 264 15523 15672 32295
subst 32261 32288 32268 32292 32296
subst 32261 32268 32269 32287 32297
subst 32267 211 8 25480 32298
subst 32261 153 20 32266 32299
mp 11170 32259 32300
intro 32301
mp 32258 2813 32302
intro 32303
gen 32304
mp 214 32254 32305
intro 32306
dne 32307
mp 11173 2813 32308
intro 32309
= 130 131
subst 32311 1 0 10550 29385
subst 12628 28 8 2813 32312
mp 40 2813 32313
intro 32314
dne 32315
mp 11173 2813 32316
intro 32317
mp 210 32310 32318
intro 32319
dne 32320
mp 11173 2813 32321
intro 32322
gen 32323
mp 125 2813 32324
intro 32325
dne 32326
intro 32327
intro 32328
gen 32329
gen 32330
mp 229 32253 32331
intro 32332
imp 204 92
= 11 186
imp 32335 92
all 32336
imp 32337 92
imp 32334 32338
all 32339
imp 224 32340
all 32341
imp 115 92
imp 32343 434
all 32344
ind 224
mp 115 2813 18801
intro 32347
dne 32348
intro 32349
gen 32350
mp 32345 32346 32351
spec 193 0 2813
spec 192 20 32353
spec 31919 0 2813
imp 1234 16886
spec 193 20 2813
spec 32356 0 32357
mp 139 32358 2813
subst 7302 211 8 25480 32359
mp 11173 2813 32360
intro 32361
mp 936 32355 32362
mp 928 32354 32363
subst 26410 211 8 25480 32364
mp 11077 2813 32365
intro 32366
gen 32367
mp 214 32254 32368
intro 32369
dne 32370
mp 32338 2813 32371
intro 32372
spec 115 9 2813
subst 26339 1 0 10550 32374
mp 32338 2813 32375
intro 32376
mp 210 32373 32377
intro 32378
dne 32379
intro 32380
gen 32381
intro 32382
gen 32383
mp 32342 32352 32384
mp 225 32333 32385
intro 32386
imp 32207 92
= 9 211
imp 32389 92
all 32390
imp 32391 92
imp 32388 32392
imp 216 32393
all 32394
imp 27886 92
= 1 211
imp 32397 92
all 32398
imp 32399 92
imp 32396 32400
ind 216
mp 27886 2813 5538
intro 32403
dne 32404
intro 32405
mp 32401 32402 32406
= 211 211
spec 32390 0 2813
refl 211
law 32410
mp 32408 32409 32411
intro 32412
intro 32413
intro 32414
gen 32415
mp 32395 32407 32416
mp 217 32387 32417
intro 32418
mp 204 32239 2813
spec 128 0 2813
spec 127 8 32421
mp 389 32422 28540
mp 222 32420 32423
mp 19510 19511 32424
intro 32425
intro 32426
gen 32427
gen 32428
mp 208 32419 32429
intro 32430
nz 0
law 32432
= 32205 3423
= 16135 2
= 9 1
imp 32435 32436
+ 0 186
= 32438 16
= 186 8
imp 32439 32440
all 32441
spec 49 211 2813
spec 32442 1 32443
spec 32437 8 32444
= 32220 0
subst 24711 8 3423 29474 2813
+ 20 3652
= 32448 0
spec 26974 0 26975
subst 32449 8594 24708 24718 32450
= 32220 28
subst 32452 211 252 3435 32225
subst 32446 8593 24708 32451 32453
subst 32446 24708 10 24747 32454
subst 32446 10 3423 32447 32455
mp 32434 32445 32456
mp 32207 32433 32457
mp 92 2813 32458
intro 32459
gen 32460
mp 197 2813 32461
intro 32462
dne 32463
intro 32464
gen 32465
mp 200 32431 32466
intro 32467
spec 30301 0 2813
+ 264 8
= 32470 211
subst 364 8 28 29360 3621
= 32470 0
= 0 8553
subst 32474 8551 8555 8638 8635
+ 15523 8
= 32476 0
= 32288 8572
spec 13553 20 13554
spec 32478 0 32479
subst 32477 8562 8555 8570 32480
= 32470 16
refl 187
law 32483
subst 32482 186 8591 25119 32484
subst 32473 24719 8555 32481 32485
subst 32473 8555 8551 32475 32486
subst 32471 28 8 32472 32487
mp 188 32469 32488
intro 32489
mp 30303 2813 32490
intro 32491
gen 32492
mp 125 2813 32493
intro 32494
dne 32495
intro 32496
gen 32497
gen 32498
mp 194 32468 32499
intro 32500
spec 148 0 2813
+ 131 8
= 32503 21
= 15397 131
= 5813 130
imp 32505 32506
= 20325 11
= 20324 8
imp 32508 32509
all 32510
spec 43 131 2813
spec 32511 20 32512
spec 32507 8 32513
+ 5813 20
= 32515 0
+ 0 656
+ 151 8
= 0 32518
= 32518 0
+ 594 8
= 32521 0
+ 8 2750
spec 35 130 22597
+ 20 5813
= 32525 28
refl 8609
law 32527
subst 32526 131 2750 14713 32528
+ 20 146
= 29171 32530
spec 4661 130 4662
spec 32531 0 32532
subst 32522 8609 32523 32529 32533
subst 32522 32523 32517 32524 32534
= 32518 16
refl 177
law 32537
subst 32536 153 656 29027 32538
subst 32520 8608 32517 32535 32539
subst 32519 177 32517 32540 32538
+ 2750 8
+ 4026 20
= 32543 0
+ 0 153
+ 8 151
= 32546 11
refl 32545
law 32548
subst 32547 153 656 29027 32549
+ 4026 0
= 32551 8575
spec 25 130 4893
spec 32552 8 32553
subst 32544 32545 32517 32550 32554
= 32515 45
refl 32503
law 32557
subst 32556 131 2750 14713 32558
subst 32516 32542 32517 32555 32559
subst 32516 32517 177 32541 32560
subst 32516 177 21 2813 32561
mp 32504 32514 32562
mp 132 32502 32563
intro 32564
mp 150 2813 32565
intro 32566
gen 32567
mp 180 2813 32568
intro 32569
dne 32570
intro 32571
gen 32572
gen 32573
gen 32574
mp 185 32501 32575
intro 32576
+ 15982 0
= 32578 164
imp 32579 92
all 32580
imp 32581 92
* 761 145
+ 32583 0
= 32584 15982
imp 32585 92
all 32586
imp 32587 92
+ 3902 477
+ 15982 32589
= 32590 164
spec 32586 32589 2813
+ 2311 67
+ 32583 32593
= 32594 2660
= 0 22164
refl 1108
law 32597
subst 32596 1108 145 2813 32598
subst 15200 145 1108 32599 21497
* 22164 8
+ 2311 32601
+ 32583 32602
* 22164 0
= 32603 32604
= 0 5813
refl 131
law 32607
subst 32606 131 20 2813 32608
subst 344 20 131 32609 6857
= 32603 0
+ 3902 1411
+ 4170 32612
+ 67 32613
* 1108 131
* 22164 5813
= 0 32616
= 32616 0
* 29080 2750
+ 20 761
* 32620 4026
= 32621 0
+ 67 3902
+ 4170 1411
+ 32623 32624
+ 10483 2311
+ 1641 3496
+ 32626 32627
= 32628 0
+ 3902 32624
+ 67 32630
+ 2311 32627
+ 10483 32632
= 32633 19139
+ 2311 22241
+ 1641 24186
= 32635 32636
spec 25163 4170 25164
spec 32637 1411 32638
refl 32631
law 32640
subst 32634 32630 32613 32639 32641
+ 32626 0
= 32643 32126
spec 23070 3902 23071
spec 32644 32624 32645
subst 32629 32631 32614 32642 32646
* 8 2750
* 504 2750
+ 32648 32649
* 20 4026
* 761 4026
+ 32651 32652
= 32653 0
+ 32623 32649
+ 32626 32652
= 32656 32643
= 32652 0
+ 598 15982
+ 762 32583
= 32660 0
+ 4170 15982
+ 1641 32583
= 32663 22241
spec 22794 130 22795
refl 32662
law 32666
subst 32664 15982 1411 32665 32667
+ 0 32583
= 32660 32669
refl 32659
law 32671
subst 32670 598 4170 22796 32672
subst 32661 32662 32624 32668 32673
* 761 11
+ 762 764
= 32675 32676
spec 31228 0 31229
spec 32677 130 32678
subst 32658 32659 32624 32674 32679
refl 32655
law 32681
subst 32657 32649 32624 32680 32682
+ 0 32652
= 32653 32684
= 32651 0
+ 62 3902
+ 72 2311
= 32688 24993
refl 32687
law 32690
subst 32689 62 67 19143 32691
spec 4739 0 4740
spec 75 130 32693
subst 32686 32687 32623 32692 32694
refl 32650
law 32696
subst 32685 32648 32623 32695 32697
subst 32654 32655 32625 32683 32698
* 32620 0
+ 73 764
= 32700 32701
spec 4627 504 4628
spec 32702 2750 32703
subst 32622 32650 32625 32699 32704
subst 32622 32625 32614 32647 32705
* 29080 131
* 32620 5813
= 32708 32700
refl 32707
law 32710
subst 32709 131 2750 14713 32711
* 0 5813
= 32616 32713
spec 22450 8 22451
refl 32615
law 32716
subst 32714 1108 29080 32715 32717
subst 32618 32707 32619 32712 32718
subst 32618 32619 32614 32706 32719
subst 32617 32615 32614 32720 32717
+ 4170 3902
+ 67 32722
+ 1411 32723
+ 1641 2311
+ 10483 32725
+ 3496 32726
= 32727 0
+ 1411 32722
+ 67 32729
+ 3496 32725
+ 10483 32731
= 32732 19139
= 32731 0
+ 1411 3902
+ 4170 32735
+ 3496 2311
+ 1641 32737
= 32738 22241
+ 3496 0
+ 0 3496
= 32740 32741
spec 18 1411 2813
spec 32742 3902 32743
refl 32736
law 32745
subst 32739 32735 32612 32744 32746
+ 3496 22241
+ 1641 32740
= 32748 32749
+ 10859 11
+ 10859 0
+ 8 32752
= 32751 32753
all 32754
spec 37 1411 2813
spec 32755 4170 32756
spec 32750 3902 32757
subst 32734 32736 32613 32747 32758
refl 32730
law 32760
subst 32733 32729 32613 32759 32761
+ 3496 19139
+ 10483 32740
= 32763 32764
spec 32755 67 32756
spec 32765 32722 32766
subst 32728 32730 32614 32762 32767
* 1108 0
+ 3902 32769
+ 1411 32770
+ 3496 32602
= 32772 32740
= 32602 0
+ 67 4170
+ 3902 32775
+ 10483 1641
+ 2311 32777
= 32778 0
+ 3902 4170
+ 67 32780
+ 2311 1641
+ 10483 32782
= 32783 19139
spec 24994 4170 24995
refl 32781
law 32786
subst 32784 32780 32722 32785 32787
spec 32127 4170 32128
subst 32779 32781 32723 32788 32789
= 32602 24186
= 32601 0
* 29080 0
* 32620 8
= 32794 0
+ 62 598
+ 72 762
= 32797 0
+ 67 598
+ 10483 762
= 32800 19139
refl 32799
law 32802
subst 32801 598 4170 22796 32803
= 32797 22800
refl 32796
law 32806
subst 32805 62 67 19143 32807
subst 32798 32799 32775 32804 32808
spec 32702 0 32703
subst 32795 32796 32775 32809 32810
= 32601 67
refl 32769
law 32813
subst 32812 1108 29080 32715 32814
subst 32792 32793 32775 32811 32815
refl 32770
law 32817
subst 32791 32769 32775 32816 32818
subst 32774 32776 32723 32790 32819
refl 32771
law 32821
subst 32773 32770 32723 32820 32822
+ 0 32602
= 32603 32824
+ 15982 32770
refl 32826
law 32827
subst 32825 15982 1411 32665 32828
subst 32611 32771 32724 32823 32829
subst 32611 32724 32614 32768 32830
subst 32611 32614 32615 32721 32831
subst 32605 131 20 32610 32832
subst 32595 1108 145 32600 32833
mp 32591 32592 32834
intro 32835
mp 32588 2813 32836
intro 32837
gen 32838
mp 134 2813 32839
intro 32840
dne 32841
mp 32582 2813 32842
intro 32843
gen 32844
mp 149 2813 32845
intro 32846
dne 32847
intro 32848
intro 32849
gen 32850
gen 32851
gen 32852
gen 32853
mp 176 32577 32854
intro 32855
+ 2451 0
= 32857 151
imp 32858 92
all 32859
imp 32860 92
+ 8661 0
= 32862 2451
imp 32863 92
all 32864
imp 32865 92
+ 2451 11
= 32867 151
spec 32864 11 2813
+ 8661 21
= 32870 2750
= 32870 29289
= 32870 0
+ 8 29590
+ 0 32874
+ 1108 131
+ 22164 5813
= 0 32877
= 32877 0
+ 29080 2750
+ 32620 4026
= 32881 0
+ 0 29590
+ 8 32883
spec 35 29590 22597
+ 504 2750
+ 8 32886
+ 761 4026
+ 20 32888
= 32889 28
= 32888 0
+ 0 2451
+ 8 8661
= 32893 11
spec 22450 130 22451
refl 32892
law 32896
subst 32894 2451 29590 32895 32897
spec 4879 130 4886
subst 32891 32892 32883 32898 32899
refl 32887
law 32901
subst 32890 32886 32883 32900 32902
+ 32620 0
+ 20 4877
= 32904 32905
spec 4661 504 4662
spec 32906 2750 32907
subst 32882 32887 32884 32903 32908
subst 32882 32884 32875 32885 32909
+ 29080 131
+ 32620 5813
= 32912 32904
refl 32911
law 32914
subst 32913 131 2750 14713 32915
+ 0 5813
= 32877 32917
refl 32876
law 32919
subst 32918 1108 29080 32715 32920
subst 32879 32911 32880 32916 32921
subst 32879 32880 32875 32910 32922
subst 32878 32876 32875 32923 32920
+ 29590 16
+ 29600 22316
= 32926 0
+ 0 29080
+ 130 32928
+ 8 32620
+ 145 32930
= 32931 0
+ 130 29080
+ 0 32933
+ 145 32620
+ 8 32935
= 32936 11
+ 145 28
= 32938 32530
spec 14390 8 14391
spec 32939 504 32940
refl 32934
law 32942
subst 32937 32933 32874 32941 32943
spec 8576 29080 14392
subst 32932 32934 32875 32944 32945
+ 504 16
+ 130 32947
+ 761 22316
+ 145 32949
= 32950 146
= 32949 0
+ 0 1108
+ 8 22164
= 32954 11
refl 32953
law 32956
subst 32955 1108 29080 32715 32957
spec 4879 8 4886
subst 32952 32953 32928 32958 32959
refl 32948
law 32961
subst 32951 32947 32928 32960 32962
+ 29600 0
+ 145 4877
= 32964 32965
spec 14435 504 14436
spec 32966 16 32967
subst 32927 32948 32929 32963 32968
subst 32927 32929 32875 32946 32969
+ 29590 11
+ 29600 21
= 32972 32964
refl 32971
law 32974
subst 32973 11 16 22540 32975
+ 0 21
= 32870 32977
refl 32867
law 32979
subst 32978 2451 29590 32895 32980
subst 32873 32971 32925 32976 32981
subst 32873 32925 32875 32970 32982
subst 32873 32875 32876 32924 32983
subst 32872 131 20 32610 32984
subst 32871 1108 145 32600 32985
mp 32868 32869 32986
intro 32987
mp 32866 2813 32988
intro 32989
gen 32990
mp 134 2813 32991
intro 32992
dne 32993
mp 32861 2813 32994
intro 32995
gen 32996
mp 149 2813 32997
intro 32998
dne 32999
intro 33000
intro 33001
gen 33002
gen 33003
gen 33004
gen 33005
mp 163 32856 33006
intro 33007
= 8574 20
spec 29887 11 2813
+ 504 21
= 33011 0
= 33011 16
= 0 20324
subst 33014 5813 130 2813 20438
subst 4298 130 5813 33015 4590
+ 0 4026
+ 20324 8
= 0 33018
= 33018 0
+ 4173 8
= 33021 0
+ 8 11892
spec 35 145 22597
+ 20 1108
= 33025 28
spec 12026 0 12027
refl 8575
law 33028
subst 33026 146 11892 33027 33029
+ 20 9762
= 29183 33031
spec 4661 145 4662
spec 33032 0 33033
subst 33022 8575 33023 33030 33034
subst 33022 33023 33017 33024 33035
= 33018 16
spec 12026 8 12027
refl 15397
law 33039
subst 33037 5813 4026 33038 33040
subst 33020 32551 33017 33036 33041
subst 33019 15397 33017 33042 33040
+ 145 16
+ 504 22316
= 33045 0
+ 8 20324
= 33047 11
refl 32917
law 33049
subst 33048 5813 4026 33038 33050
spec 28707 0 28708
spec 14389 8 33052
subst 33046 32917 33017 33051 33053
= 33011 9762
refl 8574
law 33056
subst 33055 11 16 22540 33057
subst 33012 33044 33017 33054 33058
subst 33012 33017 15397 33043 33059
subst 33013 5813 130 33016 33060
subst 33012 131 20 32610 33061
mp 33009 33010 33062
intro 33063
mp 29889 2813 33064
intro 33065
gen 33066
mp 134 2813 33067
intro 33068
dne 33069
mp 21856 2813 33070
intro 33071
gen 33072
mp 134 2813 33073
intro 33074
dne 33075
intro 33076
intro 33077
gen 33078
gen 33079
gen 33080
mp 144 33008 33081
intro 33082
= 3423 0
spec 124 1 2813
= 8543 0
subst 33086 8 0 2813 24732
mp 33084 33085 33087
intro 33088
intro 33089
gen 33090
gen 33091
mp 129 33083 33092
intro 33093
= 2822 211
spec 118 54 2813
= 0 9
subst 33097 211 252 3435 32411
subst 2824 252 211 33098 3418
mp 33095 33096 33099
intro 33100
gen 33101
mp 121 33094 33102
intro 33103
spec 113 0 2813
mp 6 33105 30125
intro 33106
gen 33107
mp 116 33104 33108
intro 33109
spec 108 1 2813
mp 3 33111 3427
intro 33112
gen 33113
mp 111 33110 33114
intro 33115
= 3208 1
spec 103 1 2813
mul0 0
law 33119
mp 33117 33118 33120
intro 33121
gen 33122
mp 106 33116 33123
intro 33124
spec 98 0 2813
mp 59 33126 4920
intro 33127
gen 33128
mp 101 33125 33129
intro 33130
spec 93 54 2813
mp 56 33132 10404
intro 33133
gen 33134
mp 96 33131 33135
intro 33136
* 72 211
* 20 239
= 33138 33139
imp 87 33140
all 33141
* 62 1
* 8 3208
= 33143 33144
ind 87
* 72 1
= 33147 0
= 27942 73
= 0 27938
refl 3208
law 33151
subst 33150 3208 1 33120 33152
refl 27938
law 33154
subst 33149 1 3208 33153 33155
= 0 27942
subst 33157 27938 1 27947 33155
subst 5494 27938 33144 33156 33158
mul0 62
law 33160
subst 33148 1 33144 33159 33161
mp 33145 33146 33162
* 312 9
= 33164 0
+ 85 72
* 312 8
+ 33167 312
= 33168 0
+ 86 72
+ 25404 312
= 33171 0
+ 62 8
* 20 33173
+ 72 20
* 130 33175
= 33176 346
= 0 32004
mulS 8 0
law 33179
refl 239
law 33181
subst 33178 239 33173 33180 33182
refl 33174
law 33184
subst 33177 33173 239 33183 33185
= 0 33176
* 130 287
+ 25404 346
= 33188 33189
spec 5847 62 5848
spec 33190 8 33191
subst 33187 33174 33170 33192 33185
subst 33172 33174 33139 33186 33193
= 33168 24520
refl 33166
law 33196
subst 33195 85 86 2813 33197
subst 33169 33170 33139 33194 33198
mulS 72 0
law 33200
subst 33165 33166 33139 33199 33201
intro 33202
gen 33203
mp 33142 33163 33204
gen 33205
gen 33206
mp 90 33137 33207
intro 33208
* 629 8
= 33210 0
* 0 21
* 8 629
= 33213 0
+ 4834 67
+ 3902 10483
= 33216 0
+ 73 67
+ 166 10483
= 33219 29787
spec 69 0 2813
spec 68 8 33221
refl 33218
law 33223
subst 33220 67 62 33222 33224
= 33216 32081
spec 68 20 33221
refl 33215
law 33228
subst 33226 4834 73 33227 33229
subst 33217 33218 80 33225 33230
* 8 131
+ 3902 62
= 33232 33233
spec 76 20 10417
spec 33234 8 33235
subst 33214 33215 80 33231 33236
* 629 0
* 0 629
= 33238 33239
spec 69 21 2813
spec 33240 0 33241
subst 33211 33212 80 33237 33242
gen 33243
gen 33244
gen 33245
mp 84 33209 33246
intro 33247
* 20 32205
+ 72 238
= 33249 33250
imp 75 33251
all 33252
* 8 2
+ 62 27938
= 33254 33255
ind 75
* 20 3423
= 33258 0
= 72 0
+ 62 1
+ 72 1
= 33262 287
refl 33261
law 33264
subst 33263 1 27938 33158 33265
= 0 33262
add0 62
law 33268
subst 33267 33261 62 33269 33265
subst 33260 33261 33255 33266 33270
= 33258 73
refl 33254
law 33273
subst 33272 2 0 3427 33274
subst 33259 62 33255 33271 33275
mp 33256 33257 33276
* 130 32220
= 33278 0
* 20 12
* 130 32218
= 33281 0
+ 71 20
* 130 21
+ 33284 130
= 33285 0
+ 74 20
+ 312 166
+ 33288 130
= 33289 0
+ 73 20
+ 72 33291
+ 166 130
+ 312 33293
= 33294 313
mulS 20 0
law 33296
subst 31925 238 33291 33297 31927
refl 33292
law 33299
subst 33295 33291 238 33298 33300
+ 33288 0
+ 312 29787
= 33302 33303
+ 10473 0
+ 530 11
= 33305 33306
all 33307
spec 26 72 2813
spec 33308 73 33309
spec 33304 20 33310
subst 33290 33292 33250 33301 33311
= 33285 2750
refl 33283
law 33314
subst 33313 71 74 2813 33315
subst 33286 33287 33250 33312 33316
mulS 20 11
law 33318
subst 33282 33283 33250 33317 33319
= 33278 346
refl 33249
law 33322
subst 33321 32205 12 32223 33323
subst 33279 33280 33250 33320 33324
intro 33325
gen 33326
mp 33253 33277 33327
gen 33328
gen 33329
mp 78 33248 33330
intro 33331
= 239 26251
imp 68 33333
all 33334
= 3208 51
ind 68
= 27938 0
subst 10569 51 1 10568 10571
subst 33338 1 51 33339 33120
mp 33336 33337 33340
= 32004 0
= 33175 0
+ 67 8
* 9 20
= 0 33345
spec 65 0 2813
spec 64 8 33347
refl 26251
law 33349
subst 33346 26251 33344 33348 33350
= 33175 45
refl 33173
law 33353
subst 33352 62 67 2813 33354
subst 33343 33344 26251 33351 33355
subst 33342 33173 26251 33356 33180
intro 33357
gen 33358
mp 33335 33341 33359
gen 33360
mp 70 33332 33361
intro 33362
* 9 211
+ 239 211
= 33364 33365
imp 64 33366
all 33367
+ 3208 1
= 31665 33369
ind 64
= 31669 0
= 0 27939
add0 3208
law 33374
refl 33369
law 33376
subst 33373 33369 3208 33375 33377
subst 5494 3208 33369 33378 33153
subst 33372 1 33369 33379 31673
mp 33370 33371 33380
* 186 9
= 33382 0
+ 24958 186
= 33384 0
+ 63 9
+ 72 8
+ 33387 186
= 33388 0
+ 63 8
s 33390
+ 33387 20
s 33392
= 33393 0
+ 33173 0
s 33395
+ 33175 8
s 33397
= 33398 0
+ 33173 211
+ 33175 9
= 33401 16135
refl 33400
law 33403
subst 33402 33173 239 33183 33404
= 0 33401
addS 33173 0
law 33407
subst 33406 33400 33396 33408 33404
subst 33399 33400 33365 33405 33409
= 33393 211
+ 33387 0
+ 287 8
= 33412 33413
+ 1078 0
+ 313 8
= 33415 33416
all 33417
spec 32 62 2813
spec 33418 0 33419
spec 33414 8 33420
refl 33391
law 33422
subst 33411 33390 33395 33421 33423
subst 33394 33396 33365 33410 33424
addS 63 8
law 33426
subst 33389 33391 33365 33425 33427
= 33384 32438
subst 33429 61 63 2813 31792
subst 33385 33386 33365 33428 33430
mulS 9 0
law 33432
subst 33383 31790 33365 33431 33433
intro 33434
gen 33435
mp 33368 33381 33436
gen 33437
mp 66 33363 33438
intro 33439
* 54 211
= 33441 211
imp 59 33442
all 33443
= 17334 1
ind 59
mp 33445 33446 17398
* 54 9
= 33448 0
+ 58 54
+ 1353 54
= 33451 0
+ 58 1
s 33453
+ 1353 1
s 33455
= 33456 0
s 58
= 1354 211
refl 33458
law 33460
subst 33459 58 0 2813 33461
= 33456 211
add0 58
law 33464
refl 33454
law 33466
subst 33463 33453 58 33465 33467
subst 33457 33458 211 33462 33468
addS 58 1
law 33470
subst 33452 33454 211 33469 33471
mulS 54 0
law 33473
subst 33449 33450 211 33472 33474
intro 33475
gen 33476
mp 33444 33447 33477
mp 60 33440 33478
intro 33479
= 3401 0
+ 3208 0
+ 27938 8
= 33483 0
= 33483 16
refl 33482
law 33486
subst 33485 3208 1 33120 33487
subst 33484 5 0 30125 33488
mulS 0 1
law 33490
subst 33481 33482 0 33489 33491
gen 33492
mp 57 33480 33493
intro 33494
* 1 211
= 33496 1
imp 52 33497
all 33498
* 1 1
= 33500 1
ind 52
mul0 1
law 33503
mp 33501 33502 33504
* 1 9
= 33506 0
+ 51 1
+ 708 1
= 33509 0
add0 51
law 33511
subst 33510 51 1 2813 33512
mulS 1 0
law 33514
subst 33507 33508 1 33513 33515
intro 33516
gen 33517
mp 33499 33505 33518
mp 53 33495 33519
intro 33520
= 131 28
imp 33522 6848
= 146 11
imp 33524 28038
all 33525
spec 43 20 2813
spec 33526 8 33527
spec 33523 0 33528
spec 17 8 3417
subst 3594 16 11 33530 2813
subst 29367 45 11 33531 8567
mp 39 33529 33532
intro 33533
gen 33534
gen 33535
gen 33536
mp 50 33521 33537
intro 33538
= 8552 32205
imp 33540 40
imp 41 33541
all 33542
= 3423 2
imp 33544 122
ind 41
subst 33086 2 0 3427 2813
subst 546 3423 0 33547 29474
intro 33548
mp 33545 33546 33549
= 8551 12
inj 28 11
law 33552
subst 8558 32205 12 32223 2813
addS 20 0
law 33555
subst 8557 8552 8551 33556 8584
subst 8554 8552 12 33554 33557
mp 33551 33553 33558
mp 39 2813 33559
intro 33560
intro 33561
gen 33562
mp 33543 33550 33563
gen 33564
gen 33565
mp 44 33539 33566
intro 33567
+ 130 21
= 33569 0
+ 629 8
= 33571 0
+ 22316 0
= 646 22987
spec 4661 20 4662
spec 33574 0 33575
= 33571 16
refl 22
law 33578
subst 33577 21 22316 29149 33579
subst 33572 33573 34 33576 33580
= 0 33571
= 18902 22986
spec 15399 8 15400
spec 33583 0 33584
subst 33582 22 23 33585 33579
subst 33570 22 34 33581 33586
gen 33587
gen 33588
gen 33589
mp 38 33568 33590
intro 33591
+ 20 16
+ 153 20
= 0 33594
spec 15399 0 15400
spec 4660 8 33596
refl 29
law 33598
subst 33595 29 33593 33597 33599
= 33569 131
refl 23
law 33602
subst 33601 11 16 22540 33603
subst 33570 33593 29 33600 33604
subst 33572 23 29 33605 33585
gen 33606
gen 33607
gen 33608
mp 33 33592 33609
intro 33610
+ 21 211
+ 20 32205
= 33612 33613
imp 24 33614
all 33615
+ 11 1
+ 8 2
= 33617 33618
ind 24
+ 21 1
= 33621 0
= 21 28
= 0 3423
refl 2
law 33625
subst 33624 2 0 3427 33626
subst 33623 0 2 33627 29476
add0 11
law 33629
subst 33622 11 33618 33628 33630
mp 33619 33620 33631
+ 629 9
= 33633 0
s 22
s 33571
= 33636 0
s 23
s 33569
= 33639 0
+ 20 12
+ 130 32218
= 33642 131
refl 33641
law 33644
subst 33643 12 32205 32226 33645
= 0 33642
addS 20 11
law 33648
subst 33647 33641 33638 33649 33645
subst 33640 33641 33613 33646 33650
= 33636 211
refl 33635
law 33653
subst 33652 22 23 2813 33654
subst 33637 33638 33613 33651 33655
addS 21 0
law 33657
subst 33634 33635 33613 33656 33658
intro 33659
gen 33660
mp 33616 33632 33661
gen 33662
gen 33663
mp 27 33611 33664
intro 33665
= 32205 24703
imp 17 33667
all 33668
= 2 5
ind 17
= 0 30982
refl 5
law 33673
subst 33672 5 0 30125 33674
subst 33084 0 5 33675 3427
mp 33670 33671 33676
s 16
= 0 24706
spec 14 0 2813
spec 13 8 33680
subst 33679 24703 33678 33681 24753
= 32218 211
refl 12
law 33684
subst 33683 11 16 2813 33685
subst 32219 33678 24703 33682 33686
subst 32446 12 24703 33687 32223
intro 33688
gen 33689
mp 33669 33677 33690
gen 33691
mp 19 33666 33692
intro 33693
+ 9 211
s 32205
= 33695 33696
imp 13 33697
all 33698
+ 211 1
= 33700 3422
ind 13
+ 9 1
= 33703 0
subst 32389 0 2 33627 32411
add0 211
law 33706
subst 33704 211 3422 33705 33707
mp 33701 33702 33708
+ 186 9
= 33710 0
s 10
s 24709
= 33713 0
s 12
s 32218
= 33716 211
refl 33715
law 33718
subst 33717 12 32205 32226 33719
= 33713 211
refl 33712
law 33722
subst 33721 10 12 2813 33723
subst 33714 33715 33696 33720 33724
addS 9 0
law 33726
subst 33711 33712 33696 33725 33727
intro 33728
gen 33729
mp 33699 33709 33730
gen 33731
mp 15 33694 33732
intro 33733
+ 1 211
= 33735 211
imp 6 33736
all 33737
= 6981 1
ind 6
mp 33739 33740 6986
+ 1 9
= 33742 0
s 5
s 30982
= 33745 211
refl 33744
law 33747
subst 33746 5 0 2813 33748
addS 1 0
law 33750
subst 33743 33744 211 33749 33751
intro 33752
gen 33753
mp 33738 33741 33754
mp 7 33734 33755
intro 33756
gen 3427
mp 4 33757 33758"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((n3 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → ((n0 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) * n7) = n0) → False)) → False) → (n6 = (n5 + (Nat.succ n4)))) → (((((∀ n7 : Nat, ((((Nat.succ n4) * n7) = n0) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n3 * n0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n3 * n0)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (n3 * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = (n3 * n0)) → False)) → False) → (n9 = (n8 + (Nat.succ n7)))) → (((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = (n3 * n0)) → False)) → False) → False) → (n9 = n8)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 + n1) = (((Nat.succ (Nat.succ 0)) * n3) * n1)) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (n3 * n0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n3 * n0)) * n6))) + n1)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (n3 * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = (n3 * n0)) → False)) → False) → (((∀ n10 : Nat, (((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n9 = (n8 + (Nat.succ n7)))) → (((((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = (n3 * n0)) → False)) → False) → (((∀ n10 : Nat, (((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n9 = n8)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n1) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n1) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((Nat.succ n2) = ((Nat.succ (Nat.succ 0)) * n1))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) ∧ ((∃ n4 : Nat, (n3 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) ∧ (n0 = (n2 * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n4) * n7) = n0)) → (n6 = (n5 + (Nat.succ n4)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) * n7) = n0)) → False) → (n6 = n5))))))))))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n3 * n0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n3 * n0)) * n6))) + n4)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (n3 * n0))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n7) * n10) = (n3 * n0))) → (n9 = (n8 + (Nat.succ n7)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) * n10) = (n3 * n0))) → False) → (n9 = n8))))))))))))) → (((n4 + n1) = (((Nat.succ (Nat.succ 0)) * n3) * n1)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (n3 * n0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n3 * n0)) * n6))) + n1)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (n3 * n0))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ n7) * n10) = (n3 * n0))) ∧ (∃ n10 : Nat, ((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))))) → (n9 = (n8 + (Nat.succ n7)))) ∧ ((((∃ n10 : Nat, (((Nat.succ n7) * n10) = (n3 * n0))) ∧ (∃ n10 : Nat, ((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))))) → False) → (n9 = n8))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n1)) → (n7 = (n6 + (Nat.succ n5)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n1)) → False) → (n7 = n6))))))))))))) → ((Nat.succ n2) = ((Nat.succ (Nat.succ 0)) * n1))))))))) :=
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
