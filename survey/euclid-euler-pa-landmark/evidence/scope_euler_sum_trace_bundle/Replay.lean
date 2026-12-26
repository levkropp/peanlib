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
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n4
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
v n7
= 24 42
imp 43 8
all 44
imp 45 8
s 12
+ 47 2
* 23 25
s 49
= 48 50
imp 51 8
all 52
imp 53 8
v n5
* 2 50
+ 56 12
= 55 57
imp 58 8
all 59
imp 60 8
imp 61 8
imp 54 62
imp 63 8
s 4
+ 65 2
s 23
* 67 25
s 68
= 66 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 4
= 55 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
* 23 2
v n8
= 83 84
imp 85 8
all 86
imp 87 8
+ 4 47
= 2 89
imp 88 90
imp 88 8
= 2 4
imp 92 93
imp 94 8
imp 91 95
imp 96 8
imp 82 97
imp 64 98
imp 46 99
all 100
all 101
all 102
imp 103 8
imp 41 104
imp 105 8
imp 106 8
imp 21 107
imp 108 8
imp 109 8
all 110
imp 111 8
imp 112 8
all 113
imp 114 8
imp 115 8
all 116
imp 117 8
all 118
all 119
+ 26 2
s 55
* 122 4
s 123
= 121 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 25
= 12 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 128 135
imp 136 8
= 24 84
imp 138 8
all 139
imp 140 8
v n9
= 83 142
imp 143 8
all 144
imp 145 8
imp 146 90
imp 146 8
imp 148 93
imp 149 8
imp 147 150
imp 151 8
imp 82 152
imp 64 153
imp 141 154
all 155
all 156
all 157
imp 158 8
imp 137 159
imp 160 8
imp 161 8
imp 21 162
imp 163 8
imp 164 8
all 165
imp 166 8
imp 167 8
all 168
imp 169 8
= 24 124
imp 171 8
all 172
imp 173 8
+ 129 22
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 174 180
imp 181 8
imp 182 159
imp 183 8
imp 184 8
imp 21 185
imp 186 8
imp 187 8
all 188
imp 189 8
imp 190 8
all 191
imp 192 8
= 4 2
imp 193 194
imp 170 195
all 196
all 197
all 198
all 199
v n6
s 201
* 202 4
s 203
= 24 204
imp 205 8
all 206
imp 207 8
* 2 204
+ 209 22
= 12 210
imp 211 8
all 212
imp 213 8
imp 214 8
imp 208 215
imp 216 8
+ 55 2
= 218 201
imp 219 8
all 220
imp 221 8
= 24 142
imp 223 8
all 224
imp 225 8
v n10
= 83 227
imp 228 8
all 229
imp 230 8
imp 231 90
imp 231 8
imp 233 93
imp 234 8
imp 232 235
imp 236 8
imp 82 237
imp 64 238
imp 226 239
all 240
all 241
all 242
+ 25 2
= 244 22
imp 245 8
all 246
imp 247 8
imp 243 248
imp 222 249
imp 217 250
imp 137 251
all 252
all 253
all 254
all 255
all 256
all 257
all 258
s 1
* 260 2
+ 261 1
= 23 262
imp 263 8
all 264
imp 265 8
imp 266 8
imp 88 267
imp 268 8
imp 269 90
imp 269 8
imp 271 93
imp 272 8
imp 270 273
imp 274 8
imp 82 275
imp 64 276
imp 46 277
all 278
all 279
all 280
imp 281 8
imp 41 282
imp 283 8
imp 284 8
imp 21 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
all 291
imp 292 8
imp 293 8
all 294
imp 295 8
all 296
all 297
imp 146 267
imp 299 8
imp 300 90
imp 300 8
imp 302 93
imp 303 8
imp 301 304
imp 305 8
imp 82 306
imp 64 307
imp 141 308
all 309
all 310
all 311
imp 312 8
imp 137 313
imp 314 8
imp 315 8
imp 21 316
imp 317 8
imp 318 8
all 319
imp 320 8
imp 321 8
all 322
imp 323 8
imp 182 313
imp 325 8
imp 326 8
imp 21 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 335 194
imp 324 336
all 337
all 338
all 339
all 340
imp 231 267
imp 342 8
imp 343 90
imp 343 8
imp 345 93
imp 346 8
imp 344 347
imp 348 8
imp 82 349
imp 64 350
imp 226 351
all 352
all 353
all 354
imp 355 248
imp 222 356
imp 217 357
imp 137 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
imp 366 8
imp 341 367
imp 368 8
imp 369 8
imp 298 370
imp 371 8
imp 372 8
imp 259 373
imp 374 8
imp 375 8
imp 200 376
imp 377 8
imp 378 8
imp 120 379
imp 380 8"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 112
+ 232 1
= 233 0
imp 234 89
all 235
imp 236 89
* 232 127
s 238
= 169 239
imp 240 89
all 241
imp 242 89
v n5
* 1 239
+ 245 17
= 244 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 243 251
imp 252 89
s 232
* 254 127
s 255
= 7 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 5
= 244 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
* 232 1
v n6
= 270 271
imp 272 89
all 273
imp 274 89
+ 5 168
= 1 276
imp 275 277
imp 275 89
= 1 5
imp 279 280
imp 281 89
imp 278 282
imp 283 89
imp 269 284
imp 253 285
imp 237 286
all 287
all 288
all 289
imp 290 89
imp 231 291
imp 292 89
imp 293 89
imp 231 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
= 216 6
imp 304 89
all 305
imp 306 89
all 307
= 216 17
imp 309 89
all 310
imp 311 89
= 216 5
imp 313 89
all 314
imp 315 89
= 216 69
imp 317 89
all 318
imp 319 89
imp 316 320
imp 312 321
all 322
all 323
* 112 1
= 325 17
imp 326 89
all 327
imp 328 89
= 325 69
imp 330 89
all 331
imp 332 89
imp 329 333
all 334
all 335
all 336
imp 173 108
all 338
all 339
= 25 69
imp 341 89
all 342
imp 343 89
imp 316 344
all 345
all 346
= 8 112
imp 348 89
all 349
imp 350 89
= 59 17
imp 352 89
all 353
imp 354 89
imp 351 355
imp 316 356
all 357
imp 121 89
imp 358 359
imp 360 89
imp 361 89
imp 316 362
imp 363 89
imp 364 89
all 365
imp 366 89
all 367
all 368
= 7 232
imp 370 89
all 371
imp 372 89
+ 270 5
= 374 17
imp 375 89
all 376
imp 377 89
imp 378 89
imp 373 379
imp 380 89
imp 381 89
all 382
imp 383 89
all 384
all 385
* 168 112
s 387
= 7 388
imp 389 89
all 390
imp 391 89
* 388 1
+ 393 5
= 394 127
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
* 1 388
+ 402 5
= 127 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 392 408
imp 409 89
imp 401 410
all 411
all 412
all 413
all 414
imp 410 89
all 416
imp 417 89
all 418
all 419
all 420
imp 316 197
all 422
* 5 5
* 5 424
s 425
= 58 426
imp 427 89
all 428
imp 429 89
imp 316 430
all 431
* 112 17
* 433 59
* 148 70
= 434 435
all 436
all 437
all 438
all 439
= 216 127
imp 441 89
all 442
imp 443 89
= 8 127
imp 445 89
all 446
imp 447 89
= 59 244
imp 449 89
all 450
imp 451 89
imp 448 452
imp 316 453
all 454
= 25 112
imp 456 89
all 457
imp 458 89
= 7 17
imp 460 89
all 461
imp 462 89
* 168 244
s 464
* 465 5
* 232 244
s 467
* 468 1
s 469
= 466 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 463 477
imp 459 478
imp 455 479
imp 444 480
all 481
all 482
all 483
all 484
s 70
* 5 486
+ 487 1
* 17 488
s 489
s 69
* 491 486
= 490 492
all 493
all 494
all 495
= 59 112
imp 497 89
all 498
imp 499 89
imp 204 500
imp 316 501
all 502
= 7 112
imp 504 89
all 505
imp 506 89
* 6 127
s 508
* 509 1
* 239 17
s 511
= 510 512
imp 513 89
all 514
imp 515 89
imp 507 516
all 517
imp 518 89
all 519
imp 520 89
imp 503 521
imp 312 522
all 523
all 524
s 270
+ 433 5
* 526 527
+ 17 528
* 1 527
+ 530 17
* 531 232
+ 532 5
= 529 533
all 534
all 535
all 536
all 537
* 239 1
= 539 5
imp 540 89
all 541
imp 542 89
+ 244 5
= 544 246
imp 545 89
all 546
imp 547 89
imp 548 89
imp 243 549
imp 550 89
imp 543 551
imp 253 552
all 553
all 554
all 555
all 556
all 557
= 216 112
imp 559 89
all 560
imp 561 89
= 59 127
imp 563 89
all 564
imp 565 89
imp 351 566
imp 316 567
all 568
= 5 246
imp 570 89
all 571
imp 572 89
imp 573 89
imp 243 574
imp 575 89
= 169 244
imp 577 89
all 578
imp 579 89
* 168 271
s 581
= 7 582
imp 583 89
all 584
imp 585 89
v n7
* 1 582
+ 588 5
= 587 589
imp 590 89
all 591
imp 592 89
imp 593 89
imp 586 594
imp 595 89
= 112 589
imp 597 89
all 598
imp 599 89
imp 600 89
imp 586 601
imp 602 89
imp 596 603
imp 580 604
all 605
all 606
imp 607 89
imp 576 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 351 613
imp 569 614
imp 562 615
all 616
all 617
all 618
all 619
imp 410 448
all 621
all 622
all 623
all 624
imp 200 463
all 626
all 627
s 127
+ 629 1
s 244
= 630 631
imp 632 89
all 633
imp 634 89
* 629 5
+ 636 112
= 637 244
* 629 1
+ 639 17
= 640 244
imp 641 204
imp 638 642
imp 635 643
all 644
all 645
all 646
all 647
all 648
all 649
= 169 232
imp 651 89
all 652
imp 653 89
+ 270 17
= 655 127
imp 656 89
all 657
imp 658 89
imp 659 89
imp 654 660
imp 661 89
= 374 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 373 667
imp 668 89
imp 669 104
imp 662 670
all 671
all 672
all 673
all 674
imp 410 401
all 676
all 677
all 678
all 679
= 7 239
imp 681 89
all 682
imp 683 89
+ 245 5
= 244 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 684 690
imp 691 89
imp 692 104
imp 253 693
all 694
all 695
all 696
all 697
all 698
= 128 5
imp 700 89
all 701
imp 702 89
* 168 127
s 704
= 7 705
imp 706 89
all 707
imp 708 89
* 1 705
+ 710 5
= 112 711
imp 712 89
all 713
imp 714 89
imp 715 89
imp 709 716
imp 717 89
imp 596 718
imp 580 719
all 720
all 721
imp 722 89
all 723
imp 724 89
imp 703 725
imp 358 726
imp 316 727
all 728
all 729
all 730
all 731
s 636
= 233 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 112
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 169 271
imp 747 89
all 748
imp 749 89
* 168 587
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n8
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
imp 766 410
imp 750 767
all 768
all 769
imp 770 89
imp 746 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
all 779
all 780
all 781
all 782
* 168 757
s 784
= 7 785
imp 786 89
all 787
imp 788 89
v n9
* 1 785
+ 791 5
= 790 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 789 797
imp 798 89
imp 799 596
imp 580 800
all 801
all 802
= 169 112
imp 804 89
all 805
imp 806 89
= 244 711
imp 808 89
all 809
imp 810 89
imp 811 89
imp 709 812
imp 813 89
imp 814 596
imp 807 815
imp 803 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
* 631 5
s 825
= 630 826
imp 827 89
all 828
imp 829 89
* 1 826
+ 831 127
= 17 832
imp 833 89
all 834
imp 835 89
imp 836 89
imp 830 837
imp 838 89
= 233 757
imp 840 89
all 841
imp 842 89
= 270 790
imp 844 89
all 845
imp 846 89
imp 847 277
imp 847 89
imp 849 280
imp 850 89
imp 848 851
imp 852 89
imp 269 853
imp 253 854
imp 843 855
all 856
all 857
all 858
imp 859 89
imp 839 860
imp 861 89
imp 862 89
imp 231 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
= 270 127
imp 872 89
all 873
imp 874 89
imp 875 277
imp 875 89
imp 877 280
imp 878 89
imp 876 879
imp 880 89
s 631
* 882 5
s 883
= 233 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
s 757
= 233 898
imp 899 89
all 900
imp 901 89
imp 902 855
all 903
all 904
all 905
imp 906 89
imp 897 907
imp 908 89
imp 909 89
imp 231 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 881 918
imp 871 919
all 920
all 921
all 922
all 923
= 233 587
imp 925 89
all 926
imp 927 89
= 270 757
imp 929 89
all 930
imp 931 89
imp 932 277
imp 932 89
imp 934 280
imp 935 89
imp 933 936
imp 937 89
imp 269 938
imp 253 939
imp 928 940
all 941
all 942
all 943
imp 944 89
imp 746 945
imp 946 89
imp 947 89
imp 231 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
all 959
all 960
= 233 826
imp 962 89
all 963
imp 964 89
+ 831 112
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 973 860
imp 974 89
imp 975 89
imp 231 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 104
imp 871 985
all 986
all 987
all 988
all 989
imp 881 108
all 991
all 992
all 993
all 994
s 271
* 996 5
s 997
= 233 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
+ 244 1
= 1012 271
imp 1013 89
all 1014
imp 1015 89
= 233 790
imp 1017 89
all 1018
imp 1019 89
v n10
= 270 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 277
imp 1025 89
imp 1027 280
imp 1028 89
imp 1026 1029
imp 1030 89
imp 269 1031
imp 253 1032
imp 1020 1033
all 1034
all 1035
all 1036
imp 1037 132
imp 1016 1038
imp 1011 1039
imp 839 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
s 51
* 1049 1
+ 1050 51
= 232 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 275 1056
imp 1057 89
imp 1058 277
imp 1058 89
imp 1060 280
imp 1061 89
imp 1059 1062
imp 1063 89
imp 269 1064
imp 253 1065
imp 237 1066
all 1067
all 1068
all 1069
imp 1070 89
imp 231 1071
imp 1072 89
imp 1073 89
imp 231 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
all 1082
imp 847 1056
imp 1084 89
imp 1085 277
imp 1085 89
imp 1087 280
imp 1088 89
imp 1086 1089
imp 1090 89
imp 269 1091
imp 253 1092
imp 843 1093
all 1094
all 1095
all 1096
imp 1097 89
imp 839 1098
imp 1099 89
imp 1100 89
imp 231 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 875 1056
imp 1110 89
imp 1111 277
imp 1111 89
imp 1113 280
imp 1114 89
imp 1112 1115
imp 1116 89
imp 902 1093
all 1118
all 1119
all 1120
imp 1121 89
imp 897 1122
imp 1123 89
imp 1124 89
imp 231 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1117 1133
imp 1109 1134
all 1135
all 1136
all 1137
all 1138
imp 932 1056
imp 1140 89
imp 1141 277
imp 1141 89
imp 1143 280
imp 1144 89
imp 1142 1145
imp 1146 89
imp 269 1147
imp 253 1148
imp 928 1149
all 1150
all 1151
all 1152
imp 1153 89
imp 746 1154
imp 1155 89
imp 1156 89
imp 231 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
all 1168
all 1169
imp 973 1098
imp 1171 89
imp 1172 89
imp 231 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 104
imp 1109 1182
all 1183
all 1184
all 1185
all 1186
imp 1117 108
all 1188
all 1189
all 1190
all 1191
imp 1025 1056
imp 1193 89
imp 1194 277
imp 1194 89
imp 1196 280
imp 1197 89
imp 1195 1198
imp 1199 89
imp 269 1200
imp 253 1201
imp 1020 1202
all 1203
all 1204
all 1205
imp 1206 132
imp 1016 1207
imp 1011 1208
imp 839 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
imp 1217 89
imp 1187 1218
imp 1219 89
imp 1220 89
imp 1170 1221
imp 1222 89
imp 1223 89
imp 1048 1224
imp 1225 89
imp 1226 89
imp 990 1227
imp 1228 89
hyp
mp 961 1230 1230
mp 990 1230 1230
mp 1048 1230 1230
mp 1170 1230 1230
mp 1187 1230 1230
mp 1217 1235 1230
intro 1236
mp 1220 1234 1237
intro 1238
mp 1223 1233 1239
intro 1240
mp 1226 1232 1241
intro 1242
mp 1229 1231 1243
intro 1244
intro 1245
+ 271 1
= 1247 271
imp 1248 89
all 1249
imp 1250 89
+ 587 1
= 1252 587
imp 1253 89
all 1254
imp 1255 89
s 587
* 1257 17
s 1258
= 7 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 5
= 112 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
= 1247 587
imp 1273 89
all 1274
imp 1275 89
= 1012 5
imp 1277 89
all 1278
imp 1279 89
imp 1276 1280
imp 1272 1281
imp 1256 1282
= 25 757
imp 1284 89
all 1285
imp 1286 89
= 1252 17
imp 1288 89
all 1289
imp 1290 89
= 1247 5
imp 1292 89
all 1293
imp 1294 89
imp 1291 1295
imp 410 1296
imp 1287 1297
all 1298
= 169 757
imp 1300 89
all 1301
imp 1302 89
s 168
* 1304 112
s 1305
= 7 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 5
= 127 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
= 1252 168
imp 1320 89
all 1321
imp 1322 89
imp 1323 1295
imp 1319 1324
imp 1303 1325
all 1326
imp 1299 1327
all 1328
= 2 587
imp 1330 89
all 1331
imp 1332 89
* 51 17
s 1334
= 7 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 5
= 112 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
= 1247 0
imp 1349 89
all 1350
imp 1351 89
imp 1352 1280
imp 1348 1353
imp 1333 1354
all 1355
ind 1299
= 244 0
= 127 1
= 244 1
imp 1360 1295
spec 110 127 1230
spec 1361 1 1362
+ 631 1
= 1364 1335
imp 1365 89
all 1366
imp 1367 89
+ 1340 244
= 112 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
+ 996 1
* 51 112
s 1378
= 1377 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 271
= 127 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
= 7 1379
imp 1393 89
all 1394
imp 1395 89
+ 1384 5
= 127 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 1404 1360
imp 1392 1405
* 51 127
s 1407
= 169 1408
imp 1409 89
all 1410
imp 1411 89
* 1 1408
+ 1413 17
= 244 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1412 1419
imp 1420 89
= 7 1408
imp 1422 89
all 1423
imp 1424 89
+ 1413 5
= 244 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1425 1431
imp 1432 89
imp 1433 104
imp 1421 1434
all 1435
= 169 468
imp 1437 89
all 1438
imp 1439 89
* 1 468
+ 1441 17
= 271 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
= 7 468
imp 1450 89
all 1451
imp 1452 89
+ 1441 5
= 271 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1461 104
imp 1449 1462
all 1463
all 1464
= 587 246
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 243 1470
imp 1471 89
= 587 685
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 684 1477
imp 1478 89
imp 1479 104
imp 1472 1480
all 1481
all 1482
all 1483
spec 698 17 1230
spec 1484 5 1485
spec 1465 0 1486
spec 1436 127 1487
spec 1406 1 1488
* 6 112
s 1490
= 1377 1491
imp 1492 89
all 1493
imp 1494 89
* 1 1491
+ 1496 271
= 127 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1495 1502
imp 1503 89
subst 1504 244 0 1230 1230
mp 1376 1489 1505
mp 1348 1506 1230
mp 1359 1363 1507
intro 1508
= 2 271
imp 1510 89
all 1511
imp 1512 89
= 1252 5
imp 1514 89
all 1515
imp 1516 89
= 8 587
imp 1518 89
all 1519
imp 1520 89
= 271 1
imp 1521 1522
imp 1517 1523
spec 214 244 1230
spec 1524 0 1525
mp 1352 1526 1230
spec 97 244 1230
mp 1513 1527 1528
mp 1358 1509 1529
intro 1530
intro 1531
intro 1532
gen 1533
mp 1356 1357 1534
= 271 6
imp 1536 89
imp 692 89
all 1538
= 7 465
imp 1540 89
all 1541
imp 1542 89
* 1 465
+ 1544 5
= 271 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 587 403
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 392 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
all 1565
spec 420 112 1230
spec 1566 17 1567
spec 1555 5 1568
+ 757 1
= 1570 17
imp 1571 89
all 1572
imp 1573 89
= 1570 5
imp 1575 89
all 1576
imp 1577 89
imp 108 1578
imp 1574 1579
+ 790 1
= 1581 17
imp 1582 89
all 1583
imp 1584 89
= 1581 5
imp 1586 89
all 1587
imp 1588 89
imp 108 1589
imp 1585 1590
all 1591
spec 125 271 1230
spec 1592 1 1593
spec 1580 5 1594
= 1570 112
imp 1596 89
all 1597
imp 1598 89
= 113 790
imp 1600 89
all 1601
imp 1602 89
= 128 1021
imp 1604 89
all 1605
imp 1606 89
* 629 244
s 1608
= 7 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 5
= 271 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
= 1581 127
imp 1623 89
all 1624
imp 1625 89
imp 1626 1578
imp 1622 1627
imp 1607 1628
spec 1629 1 1230
= 113 232
imp 1631 89
all 1632
imp 1633 89
= 128 629
imp 1635 89
all 1636
imp 1637 89
= 630 5
imp 1639 89
all 1640
imp 1641 89
imp 1642 703
imp 1638 1643
= 1012 17
imp 1645 89
all 1646
imp 1647 89
imp 108 1280
imp 1648 1649
all 1650
spec 125 17 1230
spec 1651 168 1652
spec 1644 757 1653
spec 102 17 1230
mp 1634 1654 1655
mp 1020 1656 1230
mp 1603 1630 1657
mp 692 1658 1230
+ 898 1
= 1660 232
imp 1661 89
all 1662
imp 1663 89
s 790
+ 1665 1
= 1666 6
imp 1667 89
all 1668
imp 1669 89
imp 1670 1589
spec 339 587 1230
spec 1671 17 1672
= 587 168
imp 1674 89
= 1570 232
imp 1676 89
all 1677
imp 1678 89
= 757 1
imp 1680 89
= 1666 5
imp 1682 89
all 1683
imp 1684 89
imp 1681 1685
imp 1589 1686
spec 210 587 1230
spec 1687 168 1688
mp 1679 1689 1230
mp 1675 1690 1230
mp 1664 1673 1691
mp 1599 1659 1692
mp 1517 1595 1693
+ 1 168
= 5 1695
imp 1194 1696
imp 1196 104
imp 1698 89
imp 1697 1699
imp 1700 89
v n11
= 639 1702
imp 1703 89
all 1704
imp 1705 89
= 629 1051
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1706 1711
imp 1712 89
+ 5 232
= 1 1714
imp 1713 1715
imp 1713 89
imp 1717 280
imp 1718 89
imp 1716 1719
imp 1720 89
imp 1721 108
* 631 1
v n12
= 1723 1724
imp 1725 89
all 1726
imp 1727 89
= 631 1051
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1728 1733
imp 1734 89
+ 5 629
= 1 1736
imp 1735 1737
imp 1735 89
imp 1739 280
imp 1740 89
imp 1738 1741
imp 1742 89
imp 1743 108
all 1744
v n13
= 270 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 1056
imp 1751 89
imp 1752 277
imp 1752 89
imp 1754 280
imp 1755 89
imp 1753 1756
imp 1757 89
imp 1758 108
all 1759
all 1760
spec 1191 790 1230
spec 1761 17 1762
spec 1745 1 1763
spec 1722 5 1764
= 169 256
imp 1766 89
all 1767
imp 1768 89
+ 261 17
= 244 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
= 630 1021
imp 1778 89
all 1779
imp 1780 89
= 169 1609
imp 1782 89
all 1783
imp 1784 89
+ 1614 17
= 271 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
s 629
* 1794 244
s 1795
= 7 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 5
= 271 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1809 1721
imp 1793 1810
imp 1781 1811
= 1364 1702
imp 1813 89
all 1814
imp 1815 89
* 631 271
s 1817
= 169 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 17
= 587 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
* 882 271
s 1832
= 7 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 5
= 587 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 1743
imp 1831 1847
imp 1816 1848
all 1849
= 233 1724
imp 1851 89
all 1852
imp 1853 89
* 232 587
s 1855
= 169 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 17
= 757 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
* 254 587
s 1870
= 7 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 5
= 757 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
imp 1884 1758
imp 1869 1885
imp 1854 1886
all 1887
all 1888
spec 1889 17 1230
spec 1850 1 1890
spec 1812 5 1891
mp 1020 1892 1230
mp 692 1893 1230
mp 1777 1894 1230
mp 1701 1765 1895
mp 204 1694 1896
mp 1291 1230 1897
intro 1898
gen 1899
mp 1539 1569 1900
intro 1901
dne 1902
mp 1295 1230 1903
intro 1904
imp 1522 1517
spec 110 244 1230
spec 1906 1 1907
= 1377 1306
imp 1909 89
all 1910
imp 1911 89
+ 1311 271
= 127 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
+ 1257 1
= 1921 256
imp 1922 89
all 1923
imp 1924 89
+ 261 587
= 244 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 269 1522
imp 1933 1934
= 169 1796
imp 1936 89
all 1937
imp 1938 89
+ 1801 17
= 271 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
imp 1809 104
imp 1947 1948
all 1949
* 232 271
s 1951
= 169 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 17
= 587 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
= 7 1952
imp 1966 89
all 1967
imp 1968 89
+ 1957 5
= 587 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 104
imp 1965 1978
all 1979
all 1980
= 757 246
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 243 1986
imp 1987 89
= 757 685
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 684 1993
imp 1994 89
imp 1995 104
imp 1988 1996
all 1997
all 1998
all 1999
spec 698 112 1230
spec 2000 17 2001
spec 1981 6 2002
spec 1950 244 2003
spec 1935 1 2004
= 1921 509
imp 2006 89
all 2007
imp 2008 89
* 1 509
+ 2010 587
= 244 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
subst 2018 271 6 1230 1230
mp 1920 2005 2019
mp 1319 2020 1230
mp 1360 1908 2021
mp 1295 1230 2022
intro 2023
mp 1537 1905 2024
intro 2025
dne 2026
intro 2027
intro 2028
intro 2029
gen 2030
intro 2031
gen 2032
mp 1329 1535 2033
spec 1299 244 2034
spec 1283 17 2035
spec 92 244 1230
mp 1251 2036 2037
mp 1011 2038 1230
mp 1016 2039 1230
intro 2040
intro 2041
intro 2042
intro 2043
gen 2044
gen 2045
gen 2046
gen 2047
gen 2048
gen 2049
gen 2050
mp 1217 1246 2051
intro 2052
= 17 1
imp 2054 121
spec 110 5 1230
spec 2055 1 2056
mp 1114 1230 1230
intro 2058
intro 2059
mp 1116 1230 2060
intro 2061
dne 2062
mp 1113 2063 1230
refl 1
law 2065
subst 280 1 5 2064 2066
mp 104 2057 2067
mp 108 1230 2068
intro 2069
mp 1112 1230 1230
intro 2071
intro 2072
mp 1116 1230 2073
intro 2074
dne 2075
mp 1111 2076 1230
subst 280 1 276 2077 2066
= 276 276
+ 17 232
= 25 2080
imp 2081 89
spec 2082 168 1230
refl 276
law 2084
mp 2079 2083 2085
intro 2086
subst 121 276 1 2078 2087
mp 108 1230 2088
intro 2089
mp 1113 2070 2090
intro 2091
dne 2092
intro 2093
gen 2094
gen 2095
gen 2096
gen 2097
mp 1192 2053 2098
intro 2099
= 112 17
* 1257 5
s 2102
= 1364 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 244
= 17 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
= 233 1021
imp 2117 89
all 2118
imp 2119 89
= 270 1702
imp 2121 89
all 2122
imp 2123 89
imp 2124 1056
imp 2125 89
imp 2126 277
imp 2126 89
imp 2128 280
imp 2129 89
imp 2127 2130
imp 2131 89
imp 269 2132
imp 253 2133
imp 2120 2134
all 2135
all 2136
all 2137
imp 2138 89
imp 2116 2139
imp 2140 89
imp 2141 89
imp 231 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
= 127 112
= 244 127
* 1257 112
s 2152
= 1377 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 271
= 127 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
= 1570 757
imp 2167 89
all 2168
imp 2169 89
* 898 127
s 2171
= 1921 2172
imp 2173 89
all 2174
imp 2175 89
* 1 2172
+ 2177 587
= 244 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2176 2183
imp 2184 89
* 898 17
s 2186
= 7 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 5
= 112 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
imp 2200 1522
imp 2185 2201
imp 2170 2202
= 1581 790
imp 2204 89
all 2205
imp 2206 89
* 1665 244
s 2208
= 169 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 17
= 271 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
* 1665 112
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 127 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 104
imp 2222 2238
imp 2207 2239
all 2240
= 113 1021
imp 2242 89
all 2243
imp 2244 89
imp 1965 693
imp 2245 2246
all 2247
all 2248
* 254 271
s 2250
= 169 2251
imp 2252 89
all 2253
imp 2254 89
* 1 2251
+ 2256 17
= 587 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2255 2262
imp 2263 89
imp 269 104
imp 2264 2265
imp 2120 2266
all 2267
all 2268
imp 2249 2269
all 2270
= 2 790
imp 2272 89
all 2273
imp 2274 89
* 51 244
s 2276
= 169 2277
imp 2278 89
all 2279
imp 2280 89
* 1 2277
+ 2282 17
= 271 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 1404 104
imp 2290 2291
imp 2275 2292
all 2293
all 2294
ind 2249
= 216 1379
imp 2297 89
all 2298
imp 2299 89
+ 1384 0
= 127 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
= 7 2277
imp 2309 89
all 2310
imp 2311 89
+ 2282 5
= 271 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 104
imp 2290 2321
all 2322
spec 1981 0 2002
spec 2323 1 2324
spec 1435 0 2325
mp 1404 2326 1230
mp 2308 2327 1230
subst 280 1 0 2328 2066
= 216 2277
imp 2330 89
all 2331
imp 2332 89
+ 2282 0
= 271 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
* 51 271
s 2342
= 233 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 112
= 587 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
= 7 2343
imp 2357 89
all 2358
imp 2359 89
+ 2348 5
= 587 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2360 2366
imp 2367 89
imp 2368 2054
imp 2356 2369
* 51 587
s 2371
= 169 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 17
= 757 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
= 7 2372
imp 2386 89
all 2387
imp 2388 89
+ 2377 5
= 757 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2389 2395
imp 2396 89
imp 2397 104
imp 2385 2398
all 2399
* 232 757
s 2401
= 169 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 17
= 790 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
= 7 2402
imp 2416 89
all 2417
imp 2418 89
+ 2407 5
= 790 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 104
imp 2415 2428
all 2429
all 2430
= 1021 246
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 243 2436
imp 2437 89
= 1021 685
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 684 2443
imp 2444 89
imp 2445 104
imp 2438 2446
all 2447
all 2448
all 2449
spec 698 244 1230
spec 2450 127 2451
spec 2431 0 2452
spec 2400 5 2453
spec 2370 0 2454
mp 2290 2455 1230
mp 2341 2456 1230
subst 2054 0 1 2329 2457
intro 2458
intro 2459
intro 2460
gen 2461
gen 2462
mp 2295 2296 2463
* 629 587
s 2465
= 7 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 5
= 757 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
all 2480
imp 799 89
all 2482
imp 2483 89
= 1021 403
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 392 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
all 2494
spec 420 271 1230
spec 2495 244 2496
spec 2484 17 2497
= 7 1818
imp 2499 89
all 2500
imp 2501 89
+ 1823 5
= 587 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 2510 89
all 2511
imp 766 89
all 2513
imp 2514 89
= 790 403
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 392 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
all 2525
spec 420 244 1230
spec 2526 127 2527
spec 2515 112 2528
= 1723 1746
imp 2530 89
all 2531
imp 2532 89
imp 2533 1733
imp 2534 89
imp 2535 89
= 1 112
+ 1 629
= 17 2538
imp 2535 2539
imp 2536 2054
imp 2541 89
imp 2540 2542
= 233 1833
imp 2544 89
all 2545
imp 2546 89
+ 1838 112
= 587 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
= 1364 1724
imp 2556 89
all 2557
imp 2558 89
= 1377 1746
imp 2560 89
all 2561
imp 2562 89
* 996 587
s 2564
= 169 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 17
= 757 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
s 996
* 2579 587
s 2580
= 7 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 5
= 757 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
* 996 1
v n14
= 2595 2596
imp 2597 89
all 2598
imp 2599 89
= 996 1051
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2600 2605
imp 2606 89
+ 5 631
= 1 2608
imp 2607 2609
imp 2607 89
imp 2611 280
imp 2612 89
imp 2610 2613
imp 2614 89
imp 2594 2615
imp 2578 2616
imp 2563 2617
= 1921 2596
imp 2619 89
all 2620
imp 2621 89
* 1257 757
s 2623
= 169 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 17
= 790 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
s 1257
* 2638 757
s 2639
= 7 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 5
= 790 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
* 1257 1
v n15
= 2654 2655
imp 2656 89
all 2657
imp 2658 89
= 1257 1051
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2659 2664
imp 2665 89
+ 5 996
= 1 2667
imp 2666 2668
imp 2666 89
imp 2670 280
imp 2671 89
imp 2669 2672
imp 2673 89
imp 2653 2674
imp 2637 2675
imp 2622 2676
all 2677
= 233 2655
imp 2679 89
all 2680
imp 2681 89
* 232 790
s 2683
= 169 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 17
= 1021 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
* 254 790
s 2698
= 7 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 5
= 1021 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
v n16
= 270 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 1056
imp 2718 89
imp 2719 277
imp 2719 89
imp 2721 280
imp 2722 89
imp 2720 2723
imp 2724 89
imp 2712 2725
imp 2697 2726
imp 2682 2727
all 2728
all 2729
spec 2730 127 1230
spec 2678 1 2731
spec 2618 17 2732
mp 2559 2733 1230
mp 2510 2734 1230
mp 2555 2735 1230
mp 2541 1230 1230
intro 2737
intro 2738
mp 2543 2736 2739
intro 2740
dne 2741
mp 2536 2742 1230
refl 17
law 2744
subst 2537 17 1 2743 2745
* 631 757
s 2747
= 169 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 17
= 790 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
= 1012 1724
imp 2762 89
all 2763
imp 2764 89
= 1247 1746
imp 2766 89
all 2767
imp 2768 89
* 996 790
s 2770
= 233 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 112
= 1021 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
= 7 2565
imp 2785 89
all 2786
imp 2787 89
+ 2570 5
= 757 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2788 2794
imp 2795 89
imp 2796 2054
imp 2784 2797
imp 2769 2798
= 1252 2596
imp 2800 89
all 2801
imp 2802 89
* 1257 1021
s 2804
= 169 2805
imp 2806 89
all 2807
imp 2808 89
* 1 2805
+ 2810 17
= 1702 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2809 2816
imp 2817 89
= 7 2624
imp 2819 89
all 2820
imp 2821 89
+ 2629 5
= 790 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 2830 104
imp 2818 2831
imp 2803 2832
all 2833
spec 2834 5 1230
spec 2799 1 2835
= 1012 631
imp 2837 89
all 2838
imp 2839 89
= 1247 996
imp 2841 89
all 2842
imp 2843 89
= 1377 5
imp 2845 89
all 2846
imp 2847 89
imp 2848 1295
imp 2844 2849
imp 108 1517
imp 1291 2851
all 2852
spec 125 127 1230
spec 2853 629 2854
spec 2850 1702 2855
spec 102 127 1230
mp 2840 2856 2857
mp 2559 2858 1230
mp 2765 2836 2859
mp 2761 2860 1230
mp 2510 2861 1230
subst 2054 1 17 2746 2862
= 112 1736
imp 2535 2864
= 112 5
imp 2536 2866
imp 2867 89
imp 2865 2868
* 882 757
s 2870
= 630 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 127
= 790 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
* 2579 790
s 2885
= 7 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 5
= 1021 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
+ 17 631
= 1 2900
imp 2607 2901
= 1 17
imp 2611 2903
imp 2904 89
imp 2902 2905
imp 2906 89
imp 2899 2907
imp 2784 2908
imp 2563 2909
* 2638 1021
s 2911
= 7 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 5
= 1702 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
imp 2925 2674
imp 2818 2926
imp 2622 2927
all 2928
* 232 1702
s 2930
= 169 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 17
= 1724 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
* 254 1702
s 2945
= 7 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 5
= 1724 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
imp 2959 2725
imp 2944 2960
imp 2682 2961
all 2962
all 2963
spec 2964 127 1230
spec 2929 5 2965
spec 2910 112 2966
mp 2559 2967 1230
mp 2761 2968 1230
mp 2884 2969 1230
mp 2867 1230 1230
intro 2971
intro 2972
mp 2869 2970 2973
intro 2974
dne 2975
mp 2536 2976 1230
subst 1359 5 17 2863 2977
mp 2101 1230 2978
intro 2979
= 2900 1
mp 2540 1230 1230
intro 2982
intro 2983
mp 2543 2736 2984
intro 2985
dne 2986
mp 2535 2987 1230
subst 2537 17 2538 2988 2745
+ 1 631
= 2900 2990
refl 1736
law 2992
subst 2991 5 1 2862 2993
subst 2981 2538 17 2989 2994
mp 2865 1230 1230
intro 2996
intro 2997
mp 2869 2970 2998
intro 2999
dne 3000
mp 2535 3001 1230
subst 1359 1736 17 2995 3002
mp 2101 1230 3003
intro 3004
mp 2536 2980 3005
intro 3006
dne 3007
mp 2101 1230 3008
intro 3009
gen 3010
mp 2512 2529 3011
intro 3012
dne 3013
mp 37 1230 3014
intro 3015
gen 3016
mp 2481 2498 3017
intro 3018
dne 3019
intro 3020
intro 3021
intro 3022
gen 3023
gen 3024
intro 3025
gen 3026
mp 2271 2464 3027
spec 2249 271 3028
spec 2241 244 3029
spec 2203 127 3030
spec 92 271 1230
mp 1256 3031 3032
mp 2166 3033 1230
mp 2116 3034 1230
intro 3035
mp 2138 1230 1230
intro 3037
intro 3038
mp 2140 1230 3039
intro 3040
dne 3041
mp 2138 3036 3042
intro 3043
mp 2116 1230 1230
intro 3045
intro 3046
mp 2140 1230 3047
intro 3048
dne 3049
mp 2116 3044 3050
intro 3051
mp 2141 1230 1230
intro 3053
intro 3054
mp 2143 1230 3055
intro 3056
dne 3057
mp 2141 3052 3058
intro 3059
mp 231 1230 1230
intro 3061
intro 3062
mp 2143 1230 3063
intro 3064
dne 3065
mp 231 3060 3066
intro 3067
mp 2144 3068 1230
mp 2151 1230 3069
intro 3070
gen 3071
mp 2146 1230 3072
intro 3073
dne 3074
mp 2150 1230 3075
intro 3076
gen 3077
mp 2149 1230 3078
intro 3079
dne 3080
intro 3081
mp 1097 1230 1230
intro 3083
intro 3084
mp 1099 1230 3085
intro 3086
dne 3087
mp 1097 3082 3088
intro 3089
mp 839 1230 1230
intro 3091
intro 3092
mp 1099 1230 3093
intro 3094
dne 3095
mp 839 3090 3096
intro 3097
mp 1100 1230 1230
intro 3099
intro 3100
mp 1102 1230 3101
intro 3102
dne 3103
mp 1100 3098 3104
intro 3105
mp 1102 1230 3063
intro 3107
dne 3108
mp 231 3106 3109
intro 3110
mp 1103 3111 1230
mp 2101 1230 3112
intro 3113
gen 3114
mp 1105 1230 3115
intro 3116
dne 3117
mp 37 1230 3118
intro 3119
gen 3120
mp 1108 1230 3121
intro 3122
dne 3123
intro 3124
intro 3125
gen 3126
gen 3127
gen 3128
gen 3129
mp 1187 2100 3130
intro 3131
* 1794 5
s 3133
= 233 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 112
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
= 233 1257
imp 3148 89
all 3149
imp 3150 89
imp 3151 1149
all 3152
all 3153
all 3154
imp 3155 89
imp 3147 3156
imp 3157 89
imp 3158 89
imp 231 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 1168 3170
all 3171
= 233 218
imp 3173 89
all 3174
imp 3175 89
+ 223 112
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
= 270 587
imp 3185 89
all 3186
imp 3187 89
imp 3188 1056
imp 3189 89
imp 3190 277
imp 3190 89
imp 3192 280
imp 3193 89
imp 3191 3194
imp 3195 89
imp 269 3196
imp 253 3197
imp 237 3198
all 3199
all 3200
all 3201
imp 3202 89
imp 3184 3203
imp 3204 89
imp 3205 89
imp 231 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
ind 1168
spec 3215 0 1230
spec 1082 1 1230
mp 1082 3219 3220
intro 3221
mp 3217 3218 3222
imp 1133 89
all 3224
imp 3225 89
imp 1117 89
all 3227
* 168 1
= 3229 112
imp 3230 89
all 3231
imp 3232 89
= 168 1051
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3233 3238
imp 3239 89
imp 3240 89
imp 3228 89
+ 1 6
= 1 3243
imp 3240 3244
= 1 1
imp 3241 3246
imp 3247 89
imp 3245 3248
imp 3249 89
spec 3227 1 1230
mp 3240 1230 1230
intro 3252
dne 3253
intro 3254
mp 3245 1230 3255
intro 2066
mp 3247 3256 3257
intro 3258
mp 3250 3251 3259
intro 3260
mp 3242 1230 3261
intro 3262
= 3243 3243
imp 3240 3264
= 3243 1
imp 3241 3266
imp 3267 89
imp 3265 3268
imp 3269 89
spec 3227 3243 1230
refl 3243
law 3272
intro 3273
mp 3265 1230 3274
mp 3267 3275 3255
intro 3276
mp 3270 3271 3277
intro 3278
mp 3242 1230 3279
intro 3280
mp 3241 3263 3281
intro 3282
dne 3283
* 2579 5
s 3285
= 233 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 112
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
= 233 1665
imp 3300 89
all 3301
imp 3302 89
imp 3303 1202
all 3304
all 3305
all 3306
imp 3307 89
imp 3299 3308
imp 3309 89
imp 3310 89
imp 231 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
spec 3320 1 1230
= 1364 998
imp 3324 89
all 3325
imp 3326 89
+ 1003 244
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 1206 89
imp 3335 3336
imp 3337 89
imp 3338 89
imp 231 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
= 639 244
imp 3348 89
all 3349
imp 3350 89
imp 3351 1711
imp 3352 89
= 1 2080
imp 3353 3354
imp 3353 89
imp 3356 2903
imp 3357 89
imp 3355 3358
imp 3359 89
imp 3360 3319
imp 3347 3361
= 630 2103
imp 3363 89
all 3364
imp 3365 89
+ 2108 127
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3374 2139
imp 3375 89
imp 3376 89
imp 231 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
= 1723 271
imp 3386 89
all 3387
imp 3388 89
imp 3389 1733
imp 3390 89
imp 3391 1737
imp 3391 89
imp 3393 280
imp 3394 89
imp 3392 3395
imp 3396 89
* 2638 5
s 3398
= 233 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 112
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
s 1021
= 233 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 2134
all 3418
all 3419
all 3420
imp 3421 89
imp 3412 3422
imp 3423 89
imp 3424 89
imp 231 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3397 3433
imp 3385 3434
all 3435
= 270 1724
imp 3437 89
all 3438
imp 3439 89
imp 3440 1056
imp 3441 89
imp 3442 277
imp 3442 89
imp 3444 280
imp 3445 89
imp 3443 3446
imp 3447 89
imp 269 3448
imp 253 3449
imp 843 3450
all 3451
all 3452
all 3453
imp 3454 89
imp 839 3455
imp 3456 89
imp 3457 89
imp 231 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 902 3450
all 3467
all 3468
all 3469
imp 3470 89
imp 897 3471
imp 3472 89
imp 3473 89
imp 231 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3196 3482
imp 3466 3483
all 3484
all 3485
spec 1138 112 1230
spec 3486 17 3487
spec 3436 5 3488
spec 3362 1 3489
mp 1109 3490 1230
mp 1117 3491 1230
mp 1133 3323 3492
intro 3493
mp 3322 1230 3494
intro 3495
gen 3496
mp 3228 3284 3497
intro 3498
dne 3499
mp 3226 1230 3500
intro 3501
gen 3502
mp 1167 1230 3503
intro 3504
dne 3505
intro 3506
gen 3507
mp 3172 3223 3508
gen 3509
mp 1170 3132 3510
intro 3511
= 630 3286
imp 3513 89
all 3514
imp 3515 89
+ 3291 127
= 17 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3516 3522
imp 3523 89
imp 3524 3308
imp 3525 89
imp 3526 89
imp 231 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
= 1364 3399
imp 3536 89
all 3537
imp 3538 89
+ 3404 244
= 17 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
imp 3547 3422
imp 3548 89
imp 3549 89
imp 231 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
= 169 1665
imp 3559 89
all 3560
imp 3561 89
imp 1552 410
imp 3562 3563
all 3564
all 3565
imp 3566 89
imp 3547 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
s 898
* 3575 5
s 3576
= 233 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 112
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
= 169 3413
imp 3591 89
all 3592
imp 3593 89
imp 596 410
imp 3594 3595
all 3596
all 3597
imp 3598 89
imp 3590 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
= 790 759
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 756 3612
imp 3613 89
imp 3614 410
imp 750 3615
all 3616
all 3617
imp 3618 89
imp 746 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
all 3627
all 3628
spec 782 5 1230
spec 3629 1 3630
spec 780 629 3631
spec 3607 17 3632
= 1377 3577
imp 3634 89
all 3635
imp 3636 89
+ 3582 271
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
s 1702
= 233 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 3450
all 3651
all 3652
all 3653
imp 3654 89
imp 3645 3655
imp 3656 89
imp 3657 89
imp 231 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
s 1665
* 3667 5
s 3668
= 1921 3669
imp 3670 89
all 3671
imp 3672 89
* 1 3669
+ 3674 587
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3673 3680
imp 3681 89
s 1724
= 233 3683
imp 3684 89
all 3685
imp 3686 89
imp 269 1758
imp 253 3688
imp 3687 3689
all 3690
all 3691
all 3692
imp 3693 89
imp 3682 3694
imp 3695 89
imp 3696 89
imp 231 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
= 112 224
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 222 3710
imp 3711 89
= 112 3638
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3637 3717
imp 3718 89
= 271 246
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 243 3724
imp 3725 89
= 271 262
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 260 3731
imp 3732 89
imp 3733 3448
imp 3726 3734
imp 3650 3735
all 3736
all 3737
all 3738
imp 3739 89
imp 3719 3740
imp 3741 89
imp 3742 89
imp 3712 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
spec 3703 5 1230
spec 3746 1 1230
= 216 1257
imp 3751 89
all 3752
imp 3753 89
= 216 898
imp 3755 89
all 3756
imp 3757 89
imp 1433 1348
imp 3758 3759
spec 3565 0 1230
spec 3760 0 3761
spec 307 271 1230
mp 3754 3762 3763
mp 2308 3764 1230
mp 231 1230 3765
mp 3547 1230 1230
= 17 790
imp 3768 89
= 7 2251
imp 3770 89
all 3771
imp 3772 89
+ 2256 5
= 587 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
= 630 1702
imp 3782 89
all 3783
imp 3784 89
= 233 2466
imp 3786 89
all 3787
imp 3788 89
+ 2471 112
= 757 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3789 3795
imp 3796 89
* 1794 587
s 3798
= 7 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 5
= 757 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
= 639 1724
imp 3813 89
all 3814
imp 3815 89
imp 3816 1711
imp 3817 89
imp 3818 3354
imp 3818 89
imp 3820 2903
imp 3821 89
imp 3819 3822
imp 3823 89
imp 3812 3824
imp 3797 3825
imp 3785 3826
= 7 2871
imp 3828 89
all 3829
imp 3830 89
+ 2876 5
= 790 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3831 3837
imp 3838 89
imp 2535 1737
imp 2536 280
imp 3841 89
imp 3840 3842
imp 3843 89
imp 3839 3844
imp 2761 3845
imp 2559 3846
all 3847
= 233 1746
imp 3849 89
all 3850
imp 3851 89
= 270 2596
imp 3853 89
all 3854
imp 3855 89
imp 3856 1056
imp 3857 89
imp 3858 277
imp 3858 89
imp 3860 280
imp 3861 89
imp 3859 3862
imp 3863 89
imp 2712 3864
imp 2697 3865
imp 3852 3866
all 3867
all 3868
spec 3869 17 1230
spec 3848 5 3870
spec 3827 1 3871
mp 2120 3872 1230
= 169 3683
imp 3874 89
all 3875
imp 3876 89
imp 3877 800
all 3878
all 3879
s 1746
= 169 3881
imp 3882 89
all 3883
imp 3884 89
* 168 790
s 3886
= 7 3887
imp 3888 89
all 3889
imp 3890 89
* 1 3887
+ 3892 5
= 1021 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3891 3898
imp 3899 89
imp 3900 766
imp 3885 3901
all 3902
all 3903
= 630 3646
imp 3905 89
all 3906
imp 3907 89
imp 1622 2479
imp 3908 3909
imp 3904 3910
s 2596
= 169 3912
imp 3913 89
all 3914
imp 3915 89
* 168 1021
s 3917
= 7 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 5
= 1702 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 799
imp 3916 3932
all 3933
all 3934
imp 596 799
imp 3877 3936
imp 3935 3937
all 3938
* 168 1702
s 3940
= 7 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 5
= 1724 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
imp 3954 3900
imp 580 3955
all 3956
all 3957
imp 766 3900
imp 807 3959
imp 3958 3960
all 3961
all 3962
* 168 1724
s 3964
= 7 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 5
= 1746 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
= 1702 589
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 586 3983
imp 3984 89
imp 3978 3985
imp 580 3986
all 3987
all 3988
= 790 711
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 709 3994
imp 3995 89
imp 3996 3931
imp 807 3997
imp 3989 3998
all 3999
all 4000
all 4001
* 168 1746
s 4003
= 7 4004
imp 4005 89
all 4006
imp 4007 89
* 1 4004
+ 4009 5
= 2596 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
imp 4017 596
imp 580 4018
all 4019
all 4020
imp 814 3954
imp 807 4022
imp 4021 4023
all 4024
all 4025
all 4026
all 4027
= 2655 792
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 789 4033
imp 4034 89
imp 4035 596
imp 580 4036
all 4037
all 4038
= 1746 589
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 586 4044
imp 4045 89
imp 814 4046
imp 807 4047
imp 4039 4048
all 4049
all 4050
all 4051
all 4052
all 4053
spec 823 271 1230
spec 4054 244 4055
spec 4028 127 4056
spec 4002 112 4057
spec 3963 1665 4058
spec 3939 17 4059
spec 3911 5 4060
mp 3880 4061 1230
+ 1021 1
= 4063 3413
imp 4064 89
all 4065
imp 4066 89
+ 1702 1
= 4068 5
imp 4069 89
all 4070
imp 4071 89
imp 4072 1642
imp 3785 4073
= 1364 17
imp 4075 89
all 4076
imp 4077 89
= 1364 5
imp 4079 89
all 4080
imp 4081 89
imp 108 4082
imp 4078 4083
all 4084
spec 125 168 1230
spec 4085 790 4086
spec 4074 1665 4087
mp 2120 4088 1230
spec 102 790 1230
mp 4067 4089 4090
mp 3417 4062 4091
mp 253 4092 1230
mp 1965 3873 4093
+ 254 1
= 4095 3413
imp 4096 89
all 4097
imp 4098 89
+ 1794 1
= 4100 3646
imp 4101 89
all 4102
imp 4103 89
imp 1809 3812
imp 4104 4105
imp 3904 4106
spec 3939 168 4059
spec 4107 1 4108
mp 3880 4109 1230
= 4100 6
imp 4111 89
all 4112
imp 4113 89
imp 1642 4114
spec 175 168 1230
spec 4115 790 4116
mp 2120 4117 1230
mp 4099 4110 4118
mp 269 4119 1230
mp 3781 4094 4120
intro 4121
= 112 1
imp 4123 89
imp 4124 1642
imp 703 4125
spec 210 17 1230
spec 4126 790 4127
= 630 6
imp 4129 89
all 4130
imp 4131 89
imp 4132 703
spec 339 17 1230
spec 4133 790 4134
mp 3417 4135 1230
mp 2245 4128 4136
mp 3769 4137 1230
mp 2120 4122 4138
mp 2132 1230 4139
intro 4140
* 3413 127
s 4142
= 169 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 17
= 244 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
= 58 1724
imp 4157 89
all 4158
imp 4159 89
= 6 1051
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4160 4165
imp 4166 89
+ 17 193
= 5 4168
imp 4167 4169
imp 4167 89
= 5 17
imp 4171 4172
imp 4173 89
imp 4170 4174
imp 4175 89
subst 2537 17 790 1230 2745
* 3646 1
= 4178 1724
imp 4179 89
all 4180
imp 4181 89
= 3646 1051
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4182 4187
imp 4188 89
+ 17 3413
= 1 4190
imp 4189 4191
imp 4189 89
imp 4193 2903
imp 4194 89
imp 4192 4195
imp 4196 89
s 3413
* 4198 127
s 4199
= 7 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 5
= 244 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
= 1660 4200
imp 4214 89
all 4215
imp 4216 89
+ 4205 757
= 244 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
s 3646
* 4226 244
s 4227
= 1666 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 790
= 271 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
= 7 4228
imp 4242 89
all 4243
imp 4244 89
+ 4233 5
= 271 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 1680
imp 4241 4254
s 3683
* 4256 271
s 4257
= 169 4258
imp 4259 89
all 4260
imp 4261 89
* 1 4258
+ 4263 17
= 587 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4262 4269
imp 4270 89
= 7 4258
imp 4272 89
all 4273
imp 4274 89
+ 4263 5
= 587 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
imp 4283 104
imp 4271 4284
all 4285
= 7 1856
imp 4287 89
all 4288
imp 4289 89
+ 1861 5
= 757 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
imp 4298 104
imp 1869 4299
all 4300
all 4301
= 790 246
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 243 4307
imp 4308 89
= 790 685
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 684 4314
imp 4315 89
imp 4316 104
imp 4309 4317
all 4318
all 4319
all 4320
spec 698 127 1230
spec 4321 112 4322
spec 4302 1665 4323
spec 4286 587 4324
spec 4255 1 4325
mp 4225 4326 1230
s 6
* 4328 244
s 4329
= 169 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 17
= 271 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
subst 4343 17 790 1230 1230
mp 4213 4327 4344
+ 1 3413
= 757 4346
imp 4189 4347
imp 4193 1680
imp 4349 89
imp 4348 4350
imp 4351 89
= 1666 4143
imp 4353 89
all 4354
imp 4355 89
+ 4148 790
= 244 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4356 4362
imp 4363 89
+ 3413 1
* 3646 244
s 4366
= 4365 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 1021
= 271 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
= 7 4367
imp 4381 89
all 4382
imp 4383 89
+ 4372 5
= 271 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
= 790 1
imp 4392 4393
imp 4380 4394
* 3683 271
s 4396
= 169 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 17
= 587 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
= 7 4397
imp 4411 89
all 4412
imp 4413 89
+ 4402 5
= 587 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 104
imp 4410 4423
all 4424
spec 4302 790 4323
spec 4425 757 4426
spec 4395 5 4427
* 3413 271
s 4429
= 1666 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 790
= 587 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
= 4365 3413
imp 4444 89
all 4445
imp 4446 89
+ 3646 1
= 4448 3646
imp 4449 89
all 4450
imp 4451 89
* 3646 587
s 4453
= 7 4454
imp 4455 89
all 4456
imp 4457 89
* 1 4454
+ 4459 5
= 757 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4458 4465
imp 4466 89
imp 4467 4392
imp 4452 4468
spec 3879 790 1230
spec 4469 757 4470
spec 92 1665 1230
mp 4447 4471 4472
mp 4443 4473 1230
mp 4364 4428 4474
mp 4156 4475 1230
subst 4352 757 5 4476 1230
subst 4197 587 1 4345 4477
subst 4176 790 17 4177 4478
intro 4479
* 6 244
s 4481
= 233 4482
imp 4483 89
all 4484
imp 4485 89
* 1 4482
+ 4487 112
= 271 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4486 4493
imp 4494 89
subst 4495 17 790 1230 1230
mp 4156 4480 4496
mp 2132 1230 4497
intro 4498
mp 3769 4141 4499
intro 4500
dne 4501
intro 4502
intro 4503
intro 4504
gen 4505
gen 4506
gen 4507
mp 3421 3767 4508
intro 4509
mp 3549 3766 4510
intro 4511
mp 3552 3750 4512
intro 4513
mp 3748 3749 4514
intro 4515
intro 4516
mp 3566 1230 1230
intro 4518
intro 4519
mp 3568 1230 4520
intro 4521
dne 4522
mp 3566 4517 4523
intro 4524
intro 3767
intro 4526
mp 3568 1230 4527
intro 4528
dne 4529
mp 3547 4525 4530
intro 4531
mp 3569 4532 1230
mp 3705 1230 4533
intro 4534
gen 4535
mp 3571 1230 4536
intro 4537
dne 4538
mp 3666 1230 4539
intro 4540
gen 4541
mp 3574 3633 4542
intro 4543
dne 4544
intro 4545
mp 1097 4546 3088
intro 4547
mp 839 4548 3096
intro 4549
mp 1100 4550 3104
intro 4551
mp 231 4552 3109
intro 4553
mp 1103 4554 1230
mp 3558 1230 4555
intro 4556
gen 4557
mp 1105 1230 4558
intro 4559
dne 4560
mp 3535 1230 4561
intro 4562
gen 4563
mp 1108 1230 4564
intro 4565
dne 4566
intro 4567
intro 4568
gen 4569
gen 4570
gen 4571
gen 4572
mp 1139 3512 4573
intro 4574
= 0 224
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 222 4580
imp 4581 89
= 0 246
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 243 4587
imp 4588 89
= 0 262
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 260 4594
imp 4595 89
= 270 244
imp 4597 89
all 4598
imp 4599 89
imp 4600 1056
imp 4601 89
imp 4602 277
imp 4602 89
imp 4604 280
imp 4605 89
imp 4603 4606
imp 4607 89
imp 4596 4608
imp 4589 4609
imp 237 4610
all 4611
all 4612
all 4613
imp 4614 89
imp 4582 4615
imp 4616 89
imp 4617 89
imp 4582 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
spec 1080 0 1230
* 51 0
s 4625
= 216 4626
imp 4627 89
all 4628
imp 4629 89
* 1 4626
+ 4631 0
= 0 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4630 4637
imp 4638 89
* 232 0
s 4640
= 169 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 17
= 0 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
* 254 0
s 4655
= 7 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 5
= 0 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
imp 4669 1117
imp 4654 4670
imp 237 4671
all 4672
all 4673
all 4674
imp 4675 89
imp 4639 4676
imp 4677 89
imp 4678 89
imp 4639 4679
imp 4680 89
spec 4621 0 1230
+ 51 0
= 4683 4626
spec 4628 0 1230
= 4683 1
= 1 4626
= 4626 193
mul0 51
law 4689
refl 4626
law 4691
subst 4688 4625 0 4690 4692
subst 4687 4626 51 4693 4692
add0 51
law 4695
subst 4686 51 4626 4694 4696
mp 4684 4685 4697
intro 4698
mp 4630 1230 4699
* 0 4626
+ 4701 0
= 0 4702
spec 4634 0 1230
= 1 4702
= 4702 1
+ 0 0
add0 0
law 4708
+ 1 0
= 4702 4710
= 4701 1
* 0 51
spec 49 51 1230
= 4701 48
refl 4701
law 4716
subst 4715 4626 51 4693 4717
subst 4712 4713 0 4714 4718
refl 4702
law 4720
subst 4711 4701 0 4719 4721
subst 4706 4707 0 4709 4722
subst 4705 4702 0 4723 4721
mp 4703 4704 4724
intro 4725
mp 4636 4700 4726
intro 4727
mp 4639 1230 4728
= 233 112
imp 4730 89
all 4731
imp 4732 89
spec 181 17 1230
= 2 112
imp 4735 89
all 4736
imp 4737 89
= 630 0
imp 4739 89
all 4740
imp 4741 89
imp 97 1642
imp 4742 4743
spec 4085 0 4086
spec 4744 17 4745
mp 237 4746 1230
spec 97 17 1230
mp 4738 4747 4748
mp 4733 4734 4749
intro 4750
dne 4751
intro 4752
intro 4753
intro 4754
gen 4755
gen 4756
gen 4757
mp 4675 4729 4758
intro 4759
mp 4678 4729 4760
intro 4761
mp 4681 4682 4762
intro 4763
mp 4623 4624 4764
intro 4765
gen 4766
mp 1083 4575 4767
intro 4768
imp 1025 1696
imp 1027 104
imp 4771 89
imp 4770 4772
imp 4773 89
imp 1706 1715
imp 1706 89
imp 4776 280
imp 4777 89
imp 4775 4778
imp 4779 89
imp 4780 108
imp 1728 1737
imp 1728 89
imp 4783 280
imp 4784 89
imp 4782 4785
imp 4786 89
imp 4787 108
all 4788
imp 1750 277
imp 1750 89
imp 4791 280
imp 4792 89
imp 4790 4793
imp 4794 89
imp 4795 108
all 4796
all 4797
spec 994 790 1230
spec 4798 17 4799
spec 4789 1 4800
spec 4781 5 4801
imp 1809 4780
imp 1793 4803
imp 1781 4804
imp 1846 4787
imp 1831 4806
imp 1816 4807
all 4808
imp 1884 4795
imp 1869 4810
imp 1854 4811
all 4812
all 4813
spec 4814 17 1230
spec 4809 1 4815
spec 4805 5 4816
mp 1020 4817 1230
mp 692 4818 1230
mp 1777 4819 1230
mp 4774 4802 4820
mp 204 1694 4821
mp 1291 1230 4822
intro 4823
gen 4824
mp 1539 1569 4825
intro 4826
dne 4827
mp 1295 1230 4828
intro 4829
mp 1537 4830 2024
intro 4831
dne 4832
intro 4833
intro 4834
intro 4835
gen 4836
intro 4837
gen 4838
mp 1329 1535 4839
spec 1299 244 4840
spec 1283 17 4841
mp 1251 4842 2037
mp 1011 4843 1230
mp 1016 4844 1230
intro 4845
intro 4846
intro 4847
intro 4848
gen 4849
gen 4850
gen 4851
gen 4852
gen 4853
gen 4854
gen 4855
mp 1048 4769 4856
intro 4857
mp 878 1230 1230
intro 4859
intro 4860
mp 880 1230 4861
intro 4862
dne 4863
mp 877 4864 1230
subst 280 1 5 4865 2066
mp 104 2057 4866
mp 108 1230 4867
intro 4868
mp 876 1230 1230
intro 4870
intro 4871
mp 880 1230 4872
intro 4873
dne 4874
mp 875 4875 1230
subst 280 1 276 4876 2066
subst 121 276 1 4877 2087
mp 108 1230 4878
intro 4879
mp 877 4869 4880
intro 4881
dne 4882
intro 4883
gen 4884
gen 4885
gen 4886
gen 4887
mp 995 4858 4888
intro 4889
imp 2124 277
imp 2124 89
imp 4892 280
imp 4893 89
imp 4891 4894
imp 4895 89
imp 269 4896
imp 253 4897
imp 2120 4898
all 4899
all 4900
all 4901
imp 4902 89
imp 2116 4903
imp 4904 89
imp 4905 89
imp 231 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 2533 89
imp 2533 2539
imp 4914 2054
imp 4916 89
imp 4915 4917
imp 2600 2609
imp 2600 89
imp 4920 280
imp 4921 89
imp 4919 4922
imp 4923 89
imp 2594 4924
imp 2578 4925
imp 2563 4926
imp 2659 2668
imp 2659 89
imp 4929 280
imp 4930 89
imp 4928 4931
imp 4932 89
imp 2653 4933
imp 2637 4934
imp 2622 4935
all 4936
imp 2717 277
imp 2717 89
imp 4939 280
imp 4940 89
imp 4938 4941
imp 4942 89
imp 2712 4943
imp 2697 4944
imp 2682 4945
all 4946
all 4947
spec 4948 127 1230
spec 4937 1 4949
spec 4927 17 4950
mp 2559 4951 1230
mp 2510 4952 1230
mp 2555 4953 1230
mp 4916 1230 1230
intro 4955
intro 4956
mp 4918 4954 4957
intro 4958
dne 4959
mp 4914 4960 1230
subst 2537 17 1 4961 2745
subst 2054 1 17 4962 2862
imp 2533 2864
imp 4914 2866
imp 4965 89
imp 4964 4966
imp 2600 2901
imp 4920 2903
imp 4969 89
imp 4968 4970
imp 4971 89
imp 2899 4972
imp 2784 4973
imp 2563 4974
imp 2925 4933
imp 2818 4976
imp 2622 4977
all 4978
imp 2959 4943
imp 2944 4980
imp 2682 4981
all 4982
all 4983
spec 4984 127 1230
spec 4979 5 4985
spec 4975 112 4986
mp 2559 4987 1230
mp 2761 4988 1230
mp 2884 4989 1230
mp 4965 1230 1230
intro 4991
intro 4992
mp 4967 4990 4993
intro 4994
dne 4995
mp 4914 4996 1230
subst 1359 5 17 4963 4997
mp 2101 1230 4998
intro 4999
mp 4915 1230 1230
intro 5001
intro 5002
mp 4918 4954 5003
intro 5004
dne 5005
mp 2533 5006 1230
subst 2537 17 2538 5007 2745
subst 2981 2538 17 5008 2994
mp 4964 1230 1230
intro 5010
intro 5011
mp 4967 4990 5012
intro 5013
dne 5014
mp 2533 5015 1230
subst 1359 1736 17 5009 5016
mp 2101 1230 5017
intro 5018
mp 4914 5000 5019
intro 5020
dne 5021
mp 2101 1230 5022
intro 5023
gen 5024
mp 2512 2529 5025
intro 5026
dne 5027
mp 37 1230 5028
intro 5029
gen 5030
mp 2481 2498 5031
intro 5032
dne 5033
intro 5034
intro 5035
intro 5036
gen 5037
gen 5038
intro 5039
gen 5040
mp 2271 2464 5041
spec 2249 271 5042
spec 2241 244 5043
spec 2203 127 5044
mp 1256 5045 3032
mp 2166 5046 1230
mp 2116 5047 1230
intro 5048
mp 4902 1230 1230
intro 5050
intro 5051
mp 4904 1230 5052
intro 5053
dne 5054
mp 4902 5049 5055
intro 5056
mp 4904 1230 3047
intro 5058
dne 5059
mp 2116 5057 5060
intro 5061
mp 4905 1230 1230
intro 5063
intro 5064
mp 4907 1230 5065
intro 5066
dne 5067
mp 4905 5062 5068
intro 5069
mp 4907 1230 3063
intro 5071
dne 5072
mp 231 5070 5073
intro 5074
mp 4908 5075 1230
mp 2151 1230 5076
intro 5077
gen 5078
mp 4910 1230 5079
intro 5080
dne 5081
mp 2150 1230 5082
intro 5083
gen 5084
mp 4913 1230 5085
intro 5086
dne 5087
intro 5088
mp 859 1230 1230
intro 5090
intro 5091
mp 861 1230 5092
intro 5093
dne 5094
mp 859 5089 5095
intro 5096
mp 861 1230 3093
intro 5098
dne 5099
mp 839 5097 5100
intro 5101
mp 862 1230 1230
intro 5103
intro 5104
mp 864 1230 5105
intro 5106
dne 5107
mp 862 5102 5108
intro 5109
mp 864 1230 3063
intro 5111
dne 5112
mp 231 5110 5113
intro 5114
mp 865 5115 1230
mp 2101 1230 5116
intro 5117
gen 5118
mp 867 1230 5119
intro 5120
dne 5121
mp 37 1230 5122
intro 5123
gen 5124
mp 870 1230 5125
intro 5126
dne 5127
intro 5128
intro 5129
gen 5130
gen 5131
gen 5132
gen 5133
mp 990 4890 5134
intro 5135
imp 3151 940
all 5137
all 5138
all 5139
imp 5140 89
imp 3147 5141
imp 5142 89
imp 5143 89
imp 231 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 959 5155
all 5156
imp 3188 277
imp 3188 89
imp 5159 280
imp 5160 89
imp 5158 5161
imp 5162 89
imp 269 5163
imp 253 5164
imp 237 5165
all 5166
all 5167
all 5168
imp 5169 89
imp 3184 5170
imp 5171 89
imp 5172 89
imp 231 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
ind 959
spec 5182 0 1230
spec 302 1 1230
mp 302 5186 5187
intro 5188
mp 5184 5185 5189
imp 918 89
all 5191
imp 5192 89
imp 881 89
all 5194
imp 3233 89
imp 5195 89
imp 3233 3244
imp 5196 3246
imp 5199 89
imp 5198 5200
imp 5201 89
spec 5194 1 1230
mp 3233 1230 1230
intro 5204
dne 5205
intro 5206
mp 5198 1230 5207
mp 5199 5208 3257
intro 5209
mp 5202 5203 5210
intro 5211
mp 5197 1230 5212
intro 5213
imp 3233 3264
imp 5196 3266
imp 5216 89
imp 5215 5217
imp 5218 89
spec 5194 3243 1230
mp 5215 1230 3274
mp 5216 5221 5207
intro 5222
mp 5219 5220 5223
intro 5224
mp 5197 1230 5225
intro 5226
mp 5196 5214 5227
intro 5228
dne 5229
imp 3303 1033
all 5231
all 5232
all 5233
imp 5234 89
imp 3299 5235
imp 5236 89
imp 5237 89
imp 231 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
spec 5247 1 1230
imp 1037 89
imp 3335 5251
imp 5252 89
imp 5253 89
imp 231 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 3351 3354
imp 3351 89
imp 5264 2903
imp 5265 89
imp 5263 5266
imp 5267 89
imp 5268 5246
imp 5262 5269
imp 3374 4903
imp 5271 89
imp 5272 89
imp 231 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 3389 1737
imp 3389 89
imp 5283 280
imp 5284 89
imp 5282 5285
imp 5286 89
imp 3417 4898
all 5288
all 5289
all 5290
imp 5291 89
imp 3412 5292
imp 5293 89
imp 5294 89
imp 231 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5287 5303
imp 5281 5304
all 5305
imp 3440 277
imp 3440 89
imp 5308 280
imp 5309 89
imp 5307 5310
imp 5311 89
imp 269 5312
imp 253 5313
imp 843 5314
all 5315
all 5316
all 5317
imp 5318 89
imp 839 5319
imp 5320 89
imp 5321 89
imp 231 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 902 5314
all 5331
all 5332
all 5333
imp 5334 89
imp 897 5335
imp 5336 89
imp 5337 89
imp 231 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5163 5346
imp 5330 5347
all 5348
all 5349
spec 923 112 1230
spec 5350 17 5351
spec 5306 5 5352
spec 5270 1 5353
mp 871 5354 1230
mp 881 5355 1230
mp 918 5250 5356
intro 5357
mp 5249 1230 5358
intro 5359
gen 5360
mp 5195 5230 5361
intro 5362
dne 5363
mp 5193 1230 5364
intro 5365
gen 5366
mp 958 1230 5367
intro 5368
dne 5369
intro 5370
gen 5371
mp 5157 5190 5372
gen 5373
mp 961 5136 5374
intro 5375
imp 3524 5235
imp 5377 89
imp 5378 89
imp 231 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 3547 5292
imp 5388 89
imp 5389 89
imp 231 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 3650 5314
all 5399
all 5400
all 5401
imp 5402 89
imp 3645 5403
imp 5404 89
imp 5405 89
imp 231 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 269 4795
imp 253 5415
imp 3687 5416
all 5417
all 5418
all 5419
imp 5420 89
imp 3682 5421
imp 5422 89
imp 5423 89
imp 231 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 3733 5312
imp 3726 5433
imp 3650 5434
all 5435
all 5436
all 5437
imp 5438 89
imp 3719 5439
imp 5440 89
imp 5441 89
imp 3712 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
spec 5430 5 1230
spec 5445 1 1230
imp 3816 3354
imp 3816 89
imp 5451 2903
imp 5452 89
imp 5450 5453
imp 5454 89
imp 3812 5455
imp 3797 5456
imp 3785 5457
imp 2533 1737
imp 4914 280
imp 5460 89
imp 5459 5461
imp 5462 89
imp 3839 5463
imp 2761 5464
imp 2559 5465
all 5466
imp 3856 277
imp 3856 89
imp 5469 280
imp 5470 89
imp 5468 5471
imp 5472 89
imp 2712 5473
imp 2697 5474
imp 3852 5475
all 5476
all 5477
spec 5478 17 1230
spec 5467 5 5479
spec 5458 1 5480
mp 2120 5481 1230
mp 1965 5482 4093
mp 3781 5483 4120
intro 5484
mp 2120 5485 4138
mp 4896 1230 5486
intro 5487
imp 4160 4169
imp 4160 89
imp 5490 4172
imp 5491 89
imp 5489 5492
imp 5493 89
imp 4182 4191
imp 4182 89
imp 5496 2903
imp 5497 89
imp 5495 5498
imp 5499 89
imp 4182 4347
imp 5496 1680
imp 5502 89
imp 5501 5503
imp 5504 89
subst 5505 757 5 4476 1230
subst 5500 587 1 4345 5506
subst 5494 790 17 4177 5507
intro 5508
mp 4156 5509 4496
mp 4896 1230 5510
intro 5511
mp 3769 5488 5512
intro 5513
dne 5514
intro 5515
intro 5516
intro 5517
gen 5518
gen 5519
gen 5520
mp 5291 3767 5521
intro 5522
mp 5389 3766 5523
intro 5524
mp 5392 5449 5525
intro 5526
mp 5447 5448 5527
intro 5528
intro 5529
mp 3566 5530 4523
intro 5531
mp 3547 5532 4530
intro 5533
mp 3569 5534 1230
mp 5432 1230 5535
intro 5536
gen 5537
mp 3571 1230 5538
intro 5539
dne 5540
mp 5414 1230 5541
intro 5542
gen 5543
mp 3574 3633 5544
intro 5545
dne 5546
intro 5547
mp 859 5548 5095
intro 5549
mp 839 5550 5100
intro 5551
mp 862 5552 5108
intro 5553
mp 231 5554 5113
intro 5555
mp 865 5556 1230
mp 5398 1230 5557
intro 5558
gen 5559
mp 867 1230 5560
intro 5561
dne 5562
mp 5387 1230 5563
intro 5564
gen 5565
mp 870 1230 5566
intro 5567
dne 5568
intro 5569
intro 5570
gen 5571
gen 5572
gen 5573
gen 5574
mp 924 5376 5575
intro 5576
imp 4298 89
all 5578
spec 2484 5 2497
* 629 757
s 5581
= 7 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 5
= 790 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
* 629 271
s 5596
= 169 5597
imp 5598 89
all 5599
imp 5600 89
* 1 5597
+ 5602 17
= 587 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5601 5608
imp 5609 89
= 7 5597
imp 5611 89
all 5612
imp 5613 89
+ 5602 5
= 587 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5622 104
imp 5610 5623
* 631 587
s 5625
= 169 5626
imp 5627 89
all 5628
imp 5629 89
* 1 5626
+ 5631 17
= 757 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5630 5637
imp 5638 89
= 7 5626
imp 5640 89
all 5641
imp 5642 89
+ 5631 5
= 757 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5643 5649
imp 5650 89
imp 5651 104
imp 5639 5652
all 5653
spec 2431 17 2452
spec 5654 1 5655
spec 5624 5 5656
= 233 127
imp 5658 89
all 5659
imp 5660 89
= 630 244
imp 5662 89
all 5663
imp 5664 89
imp 5595 5622
imp 5665 5666
imp 750 3901
all 5668
spec 5669 17 1230
spec 5667 1 5670
mp 5661 5671 1230
mp 4298 5672 1230
mp 1461 5657 5673
mp 1449 5674 1230
subst 5595 1 5 5675 1230
mp 1869 1230 5676
intro 5677
gen 5678
mp 5579 5580 5679
intro 5680
dne 5681
intro 5682
intro 5683
intro 5684
gen 5685
gen 5686
gen 5687
gen 5688
gen 5689
gen 5690
gen 5691
mp 824 5577 5692
intro 5693
imp 448 355
imp 316 5695
all 5696
+ 244 17
+ 5698 1
= 5699 5
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5697 5704
imp 5705 89
imp 5706 89
imp 316 5707
imp 5708 89
imp 5709 89
all 5710
+ 271 112
+ 5712 1
= 5713 5
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 358 5718
imp 5719 89
imp 5720 89
imp 316 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
spec 368 113 1230
spec 5726 5 5727
= 169 587
imp 5729 89
all 5730
imp 5731 89
imp 799 410
imp 5732 5733
all 5734
all 5735
imp 5736 89
imp 839 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 766 718
imp 750 5746
all 5747
all 5748
imp 5749 89
all 5750
= 8 244
imp 5752 89
all 5753
imp 5754 89
imp 5755 355
imp 316 5756
all 5757
imp 799 718
imp 5732 5759
all 5760
all 5761
imp 5762 89
all 5763
imp 5764 89
imp 1295 5765
imp 5758 5766
imp 316 5767
imp 3900 718
imp 580 5769
all 5770
all 5771
imp 5772 89
all 5773
imp 5774 89
imp 1517 5775
imp 358 5776
imp 316 5777
all 5778
imp 3985 718
imp 580 5780
all 5781
all 5782
imp 5783 89
all 5784
imp 5785 89
imp 1578 5786
imp 358 5787
imp 316 5788
all 5789
all 5790
spec 731 127 1230
spec 5791 112 5792
spec 5779 17 5793
spec 5768 1 5794
mp 316 5795 1230
mp 5697 5796 1230
= 1012 5698
imp 5798 89
all 5799
imp 5800 89
= 1247 5712
imp 5802 89
all 5803
imp 5804 89
imp 5717 1295
imp 5805 5806
+ 127 5
spec 2853 5808 2854
spec 5807 1 5809
= 5808 5808
spec 5799 5 1230
refl 5808
law 5813
mp 5811 5812 5814
intro 5815
mp 5801 5810 5816
mp 5703 5817 1230
mp 1280 5797 5818
imp 3900 410
imp 1303 5820
all 5821
all 5822
imp 5823 89
imp 3335 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
* 631 112
s 5833
= 630 5834
imp 5835 89
all 5836
imp 5837 89
* 1 5834
+ 5839 127
= 5 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5838 5845
imp 5846 89
= 127 1545
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 1543 5852
imp 5853 89
= 112 1545
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 1543 5859
imp 5860 89
imp 5854 5861
imp 5732 5862
all 5863
all 5864
imp 5865 89
imp 5847 5866
imp 5867 89
imp 5868 89
all 5869
imp 5755 500
imp 316 5871
all 5872
= 8 271
imp 5874 89
all 5875
imp 5876 89
imp 5877 566
imp 316 5878
all 5879
* 996 127
s 5881
= 169 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 17
= 5 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
= 244 589
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 586 5900
imp 5901 89
imp 5902 603
imp 1303 5903
all 5904
all 5905
imp 5906 89
imp 5895 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 351 5912
imp 5880 5913
imp 562 5914
imp 351 452
imp 316 5916
all 5917
= 5 1442
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 1440 5923
imp 5924 89
= 271 759
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 756 5930
imp 5931 89
= 112 759
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 756 5937
imp 5938 89
imp 5932 5939
imp 580 5940
all 5941
all 5942
imp 5943 89
imp 5925 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 448 5949
imp 5918 5950
imp 444 5951
all 5952
spec 619 1 1230
spec 618 5 5954
spec 5953 112 5955
spec 5915 17 5956
mp 312 5957 1230
mp 5873 5958 1230
= 5713 17
imp 5960 89
all 5961
imp 5962 89
= 113 5712
imp 5964 89
all 5965
imp 5966 89
+ 587 127
= 128 5968
imp 5969 89
all 5970
imp 5971 89
+ 5968 1
= 5973 5
imp 5974 89
all 5975
imp 5976 89
imp 5977 703
imp 5972 5978
spec 1651 5698 1652
spec 5979 5 5980
+ 17 244
= 5982 5698
spec 5965 244 1230
+ 1 112
= 113 5985
spec 15 17 1230
spec 5986 244 5987
mp 5983 5984 5988
intro 5989
mp 5967 5981 5990
mp 5963 5991 1230
mp 117 5959 5992
= 1377 2103
imp 5994 89
all 5995
imp 5996 89
+ 2108 271
= 17 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5997 6003
imp 6004 89
= 169 790
imp 6006 89
all 6007
imp 6008 89
imp 3931 410
imp 6009 6010
all 6011
all 6012
imp 6013 89
imp 6005 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
spec 6020 1 1230
imp 799 5861
imp 5732 6024
all 6025
all 6026
imp 6027 89
imp 5847 6028
imp 6029 89
spec 5827 17 1230
mp 5847 1230 1230
= 244 1970
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 1969 6037
imp 6038 89
= 127 1970
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 1969 6044
imp 6045 89
imp 6039 6046
imp 843 6047
= 244 759
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 756 6053
imp 6054 89
imp 5932 6055
imp 6009 6056
all 6057
spec 6058 5 1230
spec 6048 1 6059
mp 5732 6060 1230
= 7 2684
imp 6062 89
all 6063
imp 6064 89
+ 2689 5
= 1021 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 6039
imp 843 6074
imp 3931 5932
imp 6009 6076
all 6077
spec 6078 5 1230
spec 6075 1 6079
mp 5732 6080 1230
mp 799 6081 1230
mp 5854 6061 6082
intro 6083
intro 6084
gen 6085
gen 6086
mp 6027 6032 6087
intro 6088
mp 6030 6031 6089
intro 6090
mp 5829 6023 6091
intro 6092
intro 6093
mp 5865 1230 1230
intro 6095
intro 6096
mp 5867 1230 6097
intro 6098
dne 6099
mp 5865 6094 6100
intro 6101
intro 6032
intro 6103
mp 5867 1230 6104
intro 6105
dne 6106
mp 5847 6102 6107
intro 6108
mp 5868 6109 1230
mp 6022 1230 6110
intro 6111
gen 6112
mp 5870 5993 6113
intro 6114
dne 6115
mp 5832 1230 6116
intro 6117
gen 6118
mp 5751 5819 6119
intro 6120
dne 6121
intro 6122
mp 5703 1230 1230
intro 6124
intro 6125
mp 5705 1230 6126
intro 6127
dne 6128
mp 5703 6123 6129
intro 6130
mp 5697 1230 1230
intro 6132
intro 6133
mp 5705 1230 6134
intro 6135
dne 6136
mp 5697 6131 6137
intro 6138
mp 5706 1230 1230
intro 6140
intro 6141
mp 5708 1230 6142
intro 6143
dne 6144
mp 5706 6139 6145
intro 6146
mp 316 1230 1230
intro 6148
intro 6149
mp 5708 1230 6150
intro 6151
dne 6152
mp 316 6147 6153
intro 6154
mp 5709 6155 1230
mp 5745 1230 6156
intro 6157
gen 6158
mp 5711 5728 6159
intro 6160
dne 6161
gen 6162
gen 6163
gen 6164
gen 6165
mp 783 5694 6166
intro 6167
= 169 127
imp 6169 89
all 6170
imp 6171 89
imp 766 5861
imp 6172 6173
all 6174
all 6175
imp 6176 89
all 6177
imp 6178 89
imp 351 6179
all 6180
= 25 17
imp 6182 89
all 6183
imp 6184 89
spec 6180 5 1230
spec 92 5 1230
mp 6185 6186 6187
intro 6188
= 169 629
imp 6190 89
all 6191
imp 6192 89
imp 6193 6173
all 6194
all 6195
imp 6196 89
all 6197
imp 6198 89
imp 507 6199
imp 6180 6200
all 6201
= 2 17
imp 6203 89
all 6204
imp 6205 89
= 169 0
imp 6207 89
all 6208
imp 6209 89
imp 6210 719
all 6211
all 6212
imp 6213 89
all 6214
imp 6215 89
imp 6206 6216
ind 6180
= 0 403
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 392 6223
imp 6224 89
imp 1552 6225
imp 6210 6226
all 6227
all 6228
spec 6214 0 1230
= 169 17
imp 6231 89
all 6232
imp 6233 89
spec 181 5 1230
= 233 5
imp 6236 89
all 6237
imp 6238 89
imp 97 6239
imp 237 6240
= 630 17
imp 6242 89
all 6243
imp 6244 89
imp 108 1642
imp 6245 6246
all 6247
spec 125 6 1230
spec 6248 0 6249
spec 6241 5 6250
mp 6210 6251 1230
spec 97 5 1230
mp 6206 6252 6253
mp 6234 6235 6254
intro 6255
dne 6256
intro 6257
intro 6258
gen 6259
gen 6260
mp 6229 6230 6261
intro 6262
intro 6263
mp 6217 6218 6264
mp 351 1230 1230
= 169 631
imp 6267 89
all 6268
imp 6269 89
imp 799 603
imp 6270 6271
all 6272
all 6273
imp 6274 89
all 6275
imp 6276 89
imp 1977 89
all 6278
spec 2515 5 2528
= 169 996
imp 6281 89
all 6282
imp 6283 89
imp 3900 5939
imp 6284 6285
all 6286
all 6287
imp 6288 89
all 6289
imp 6290 89
= 5 1786
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 1785 6296
imp 6297 89
imp 6055 5939
imp 750 6299
all 6300
all 6301
imp 6302 89
imp 6298 6303
imp 6304 89
imp 6305 89
all 6306
= 216 244
imp 6308 89
all 6309
imp 6310 89
= 59 271
imp 6312 89
all 6313
imp 6314 89
imp 5755 6315
imp 316 6316
all 6317
= 5 1824
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 1822 6323
imp 6324 89
= 271 792
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 789 6330
imp 6331 89
= 112 792
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 789 6337
imp 6338 89
imp 6332 6339
imp 5732 6340
all 6341
all 6342
imp 6343 89
imp 6325 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 5755 6349
imp 6318 6350
imp 6311 6351
= 216 271
imp 6353 89
all 6354
imp 6355 89
= 59 587
imp 6357 89
all 6358
imp 6359 89
imp 351 6360
imp 316 6361
all 6362
= 5 1862
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 1860 6368
imp 6369 89
= 587 3893
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 3891 6375
imp 6376 89
= 112 3893
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 3891 6382
imp 6383 89
imp 6377 6384
imp 580 6385
all 6386
all 6387
imp 6388 89
imp 6370 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 5877 6394
imp 6363 6395
imp 6356 6396
all 6397
= 757 589
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 586 6403
imp 6404 89
imp 6405 603
imp 580 6406
all 6407
all 6408
imp 6409 89
imp 576 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 351 6415
imp 569 6416
imp 562 6417
all 6418
all 6419
spec 619 5 1230
spec 6420 112 6421
spec 6398 17 6422
spec 6352 1 6423
mp 444 6424 1230
imp 1521 6315
imp 316 6426
spec 6427 1 1230
mp 316 6428 1230
= 128 271
imp 6430 89
all 6431
imp 6432 89
= 25 244
imp 6434 89
all 6435
imp 6436 89
imp 1280 108
imp 6437 6438
spec 125 1 1230
spec 124 112 6440
spec 6439 244 6441
mp 448 6442 1230
mp 6433 6443 1230
mp 5877 6429 6444
intro 6445
intro 6446
gen 6447
mp 455 6425 6448
= 1252 127
imp 6450 89
all 6451
imp 6452 89
imp 1578 108
imp 1287 6454
spec 124 271 6440
spec 6455 112 6456
= 8 757
imp 6458 89
all 6459
imp 6460 89
imp 2479 6461
= 8 790
imp 6463 89
all 6464
imp 6465 89
imp 799 6466
all 6467
= 8 1021
imp 6469 89
all 6470
imp 6471 89
imp 2491 6472
all 6473
all 6474
spec 624 271 1230
spec 6475 244 6476
spec 6468 17 6477
spec 6462 1 6478
mp 1977 6479 1230
mp 1521 6457 6480
mp 6453 6481 1230
mp 448 6449 6482
= 169 1257
imp 6484 89
all 6485
imp 6486 89
imp 3931 6339
imp 6487 6488
all 6489
all 6490
imp 6491 89
all 6492
imp 6493 89
spec 6492 1 1230
= 5 244
imp 6496 89
= 271 2420
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 2419 6502
imp 6503 89
= 127 2420
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 2419 6509
imp 6510 89
imp 6504 6511
imp 928 6512
= 244 3893
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 3891 6518
imp 6519 89
imp 6377 6520
imp 1303 6521
all 6522
spec 6523 5 1230
spec 6513 1 6524
mp 750 6525 1230
* 232 1021
s 6527
= 7 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 5
= 1702 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
imp 6541 6504
imp 928 6542
imp 3954 6377
imp 1303 6544
all 6545
spec 6546 5 1230
spec 6543 1 6547
mp 750 6548 1230
mp 3900 6549 1230
mp 6055 6526 6550
intro 6551
= 25 271
imp 6553 89
all 6554
imp 6555 89
imp 2054 89
imp 6557 6239
imp 121 6558
spec 210 5 1230
spec 6559 244 6560
= 233 6
imp 6562 89
all 6563
imp 6564 89
imp 6565 121
spec 339 5 1230
spec 6566 244 6567
mp 6284 6568 1230
mp 6556 6561 6569
mp 6497 6570 1230
mp 750 6552 6571
mp 5939 1230 6572
intro 6573
* 6 757
s 6575
= 169 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 17
= 127 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
refl 5
law 6590
subst 2903 5 244 1230 6591
= 7 2771
imp 6593 89
all 6594
imp 6595 89
+ 2776 5
= 1021 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6596 6602
imp 6603 89
= 127 2823
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 2822 6609
imp 6610 89
= 630 2771
imp 6612 89
all 6613
imp 6614 89
+ 2776 127
= 1021 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
= 1364 2805
imp 6624 89
all 6625
imp 6626 89
+ 2810 244
= 1702 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6627 6633
imp 6634 89
= 7 2805
imp 6636 89
all 6637
imp 6638 89
+ 2810 5
= 1702 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
imp 6647 1359
imp 6635 6648
* 898 1702
s 6650
= 169 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 17
= 1724 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
= 7 6651
imp 6665 89
all 6666
imp 6667 89
+ 6656 5
= 1724 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
imp 6676 104
imp 6664 6677
all 6678
* 232 1724
s 6680
= 169 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 17
= 1746 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
= 7 6681
imp 6695 89
all 6696
imp 6697 89
+ 6686 5
= 1746 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
imp 6706 104
imp 6694 6707
all 6708
all 6709
= 2596 246
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 243 6715
imp 6716 89
= 2596 685
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 684 6722
imp 6723 89
imp 6724 104
imp 6717 6725
all 6726
all 6727
all 6728
spec 698 790 1230
spec 6729 757 6730
spec 6710 244 6731
spec 6679 112 6732
spec 6649 1 6733
mp 6623 6734 1230
mp 6604 6735 1230
subst 6611 112 1 6736 1230
intro 6737
* 6 1021
s 6739
= 169 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 17
= 1702 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
= 1 271
refl 244
law 6755
subst 6754 244 5 6592 6756
subst 6753 5 244 6757 1230
mp 6604 6738 6758
subst 6589 244 5 6592 6759
mp 5939 1230 6760
intro 6761
mp 6497 6574 6762
intro 6763
dne 6764
intro 6765
intro 6766
gen 6767
gen 6768
mp 6288 6495 6769
intro 6770
intro 6771
mp 6302 1230 1230
intro 6773
intro 6774
mp 6304 1230 6775
intro 6776
dne 6777
mp 6302 6772 6778
intro 6779
mp 6298 1230 1230
intro 6781
intro 6782
mp 6304 1230 6783
intro 6784
dne 6785
mp 6298 6780 6786
intro 6787
mp 6305 6788 1230
mp 6494 1230 6789
intro 6790
gen 6791
mp 6307 6483 6792
intro 6793
dne 6794
mp 6291 1230 6795
intro 6796
gen 6797
mp 6279 6280 6798
intro 6799
dne 6800
mp 6277 1230 6801
intro 6802
gen 6803
mp 6178 6266 6804
intro 6805
dne 6806
intro 6807
= 25 168
imp 6809 89
all 6810
imp 6811 89
imp 186 108
imp 6812 6813
spec 124 193 6440
spec 6814 17 6815
spec 102 1 1230
mp 102 6816 6817
mp 507 6818 1230
mp 351 6808 6819
intro 6820
intro 6821
gen 6822
mp 6202 6265 6823
mp 6181 6189 6824
intro 6825
intro 6826
intro 6827
gen 6828
gen 6829
gen 6830
gen 6831
mp 732 6168 6832
intro 6833
+ 539 5
= 6835 244
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 684 6840
imp 6841 89
+ 539 17
= 6843 244
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 243 6848
imp 6849 89
= 233 1609
imp 6851 89
all 6852
imp 6853 89
* 1609 1
+ 6855 112
= 6856 271
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
+ 6855 5
= 6864 271
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 1613 6869
imp 6870 89
imp 6871 2054
imp 6863 6872
* 1818 1
+ 6874 17
= 6875 587
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 1822 6880
imp 6881 89
+ 6874 5
= 6883 587
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 2502 6888
imp 6889 89
imp 6890 104
imp 6882 6891
all 6892
= 655 757
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 654 6898
imp 6899 89
= 374 757
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 373 6905
imp 6906 89
imp 6907 104
imp 6900 6908
all 6909
all 6910
spec 674 127 1230
spec 6911 387 6912
spec 6893 5 6913
spec 6873 1 6914
imp 1622 6871
* 582 1
+ 6917 5
= 6918 587
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 586 6923
imp 6924 89
imp 596 6925
all 6926
= 757 403
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 392 6932
imp 6933 89
= 394 757
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 392 6939
imp 6940 89
imp 6934 6941
all 6942
all 6943
spec 679 127 1230
spec 6944 112 6945
spec 6927 17 6946
spec 6916 5 6947
mp 253 6948 1230
mp 6850 6915 6949
spec 6916 1 6947
mp 692 6951 1230
mp 6842 6950 6952
intro 6953
intro 6954
gen 6955
gen 6956
gen 6957
gen 6958
gen 6959
mp 699 6834 6960
intro 6961
mp 392 1230 1230
intro 6963
intro 6964
mp 409 1230 6965
intro 6966
dne 6967
mp 392 1230 6968
mp 407 1230 1230
intro 6970
intro 6971
mp 409 1230 6972
intro 6973
dne 6974
spec 6845 1 1230
* 239 5
+ 6977 17
= 6978 1
= 1 244
refl 127
law 6981
subst 6980 127 403 1230 6982
= 6978 42
= 539 245
spec 66 388 1230
spec 6985 1 6986
refl 394
law 6988
subst 6984 393 402 6987 6989
subst 6979 403 127 6983 6990
mp 395 6976 6991
intro 6992
mp 6847 1230 6993
intro 6994
gen 6995
mp 406 6975 6996
intro 6997
dne 6998
mp 398 6969 6999
intro 7000
intro 7001
gen 7002
gen 7003
gen 7004
gen 7005
mp 680 6962 7006
intro 7007
imp 641 89
all 7009
+ 636 17
= 637 7011
+ 1 127
= 7013 5985
imp 7014 2150
+ 1 244
= 7016 13
= 244 5
imp 7017 7018
all 7019
spec 46 112 1230
spec 7020 17 7021
spec 7015 636 7022
* 631 17
+ 7024 127
= 7025 1
+ 1723 112
+ 7024 112
= 7027 7028
imp 351 2054
imp 121 7030
spec 214 5 1230
spec 7031 1 7032
= 233 631
imp 7034 89
all 7035
imp 7036 89
= 630 996
imp 7038 89
all 7039
imp 7040 89
+ 825 112
= 7042 271
+ 1723 127
= 7044 271
imp 7045 204
imp 7043 7046
imp 7041 7047
= 1364 1257
imp 7049 89
all 7050
imp 7051 89
+ 997 127
= 7053 587
+ 2595 244
= 7055 587
imp 7056 204
imp 7054 7057
imp 7052 7058
all 7059
= 1377 898
imp 7061 89
all 7062
imp 7063 89
+ 2102 244
= 7065 757
+ 2654 17
= 7067 757
imp 7068 204
imp 7066 7069
imp 7064 7070
all 7071
all 7072
= 630 1665
imp 7074 89
all 7075
imp 7076 89
* 898 5
+ 7078 112
= 7079 790
* 898 1
+ 7081 17
= 7082 790
imp 7083 204
imp 7080 7084
imp 7077 7085
all 7086
all 7087
all 7088
= 637 1021
= 640 1021
imp 7091 204
imp 7090 7092
imp 635 7093
all 7094
all 7095
all 7096
all 7097
spec 649 244 1230
spec 7098 127 7099
spec 7089 17 7100
spec 7073 112 7101
spec 7060 1 7102
spec 7048 5 7103
mp 7037 7104 1230
mp 641 7105 1230
mp 638 7106 1230
mp 108 7033 7107
= 1364 996
imp 7109 89
all 7110
imp 7111 89
= 7025 271
= 7027 271
imp 7114 351
imp 7113 7115
imp 7112 7116
= 1377 1257
imp 7118 89
all 7119
imp 7120 89
+ 997 244
= 7122 587
+ 2595 127
= 7124 587
imp 7125 204
imp 7123 7126
imp 7121 7127
all 7128
= 1921 898
imp 7130 89
all 7131
imp 7132 89
+ 2102 271
= 7134 757
imp 7135 7069
imp 7133 7136
all 7137
all 7138
spec 7089 112 7100
spec 7139 17 7140
spec 7129 5 7141
spec 7117 1 7142
mp 635 7143 1230
mp 638 7144 1230
mp 641 7145 1230
mp 204 7108 7146
subst 2903 5 1 7147 6591
subst 280 1 5 7148 2066
refl 7011
law 7150
subst 7029 5 1 7149 7151
= 1 7042
refl 640
law 7154
subst 7153 640 244 1230 7155
subst 1522 640 7011 7152 7156
subst 7026 244 7011 7157 1230
mp 7012 7023 7158
mp 2101 1230 7159
intro 7160
gen 7161
mp 7010 1230 7162
intro 7163
dne 7164
mp 37 1230 7165
intro 7166
gen 7167
mp 658 1230 7168
intro 7169
dne 7170
intro 7171
mp 666 1230 1230
intro 7173
intro 7174
mp 668 1230 7175
intro 7176
dne 7177
mp 666 7172 7178
intro 7179
mp 373 1230 1230
intro 7181
intro 7182
mp 668 1230 7183
intro 7184
dne 7185
mp 373 7180 7186
intro 7187
mp 669 7188 1230
intro 7189
mp 659 1230 1230
intro 7191
intro 7192
mp 661 1230 7193
intro 7194
dne 7195
mp 659 7190 7196
intro 7197
mp 654 1230 1230
intro 7199
intro 7200
mp 661 1230 7201
intro 7202
dne 7203
mp 654 7198 7204
intro 7205
mp 662 7206 1230
intro 7207
intro 7208
gen 7209
gen 7210
gen 7211
gen 7212
mp 675 7008 7213
intro 7214
s 7025
+ 7216 1
= 7217 7025
imp 7218 89
all 7219
imp 7220 89
spec 181 637 1230
+ 7042 1
= 7223 7025
imp 7224 89
all 7225
imp 7226 89
= 7217 7042
imp 7228 89
all 7229
imp 7230 89
* 996 112
+ 7232 244
s 7233
+ 7234 1
* 996 17
+ 7236 127
= 7235 7237
imp 7238 89
all 7239
imp 7240 89
+ 7237 1
= 7242 5
imp 7243 89
all 7244
imp 7245 89
= 7235 5
imp 7247 89
all 7248
imp 7249 89
imp 7246 7250
imp 7241 7251
* 1257 127
+ 7253 271
s 7254
+ 7255 1
= 7256 17
imp 7257 89
all 7258
imp 7259 89
= 7256 5
imp 7261 89
all 7262
imp 7263 89
imp 108 7264
imp 7260 7265
all 7266
s 637
spec 125 7268 1230
spec 7267 640 7269
spec 7252 637 7270
+ 7024 631
+ 7272 1
= 7273 7042
imp 7274 89
all 7275
imp 7276 89
= 7217 7272
imp 7278 89
all 7279
imp 7280 89
+ 7232 996
= 7235 7282
imp 7283 89
all 7284
imp 7285 89
+ 7282 1
= 7287 5
imp 7288 89
all 7289
imp 7290 89
imp 7291 7250
imp 7286 7292
+ 636 629
spec 7267 7294 7269
spec 7293 640 7295
+ 7024 629
+ 7297 1
= 7298 7272
imp 7299 89
all 7300
imp 7301 89
= 7217 7297
imp 7303 89
all 7304
imp 7305 89
+ 7232 631
= 7235 7307
imp 7308 89
all 7309
imp 7310 89
+ 7307 1
= 7312 5
imp 7313 89
all 7314
imp 7315 89
imp 7316 7250
imp 7311 7317
+ 636 232
spec 7267 7319 7269
spec 7318 7294 7320
= 7268 7319
= 7216 1
imp 7323 7250
spec 110 7268 1230
spec 7324 7319 7325
= 1 7297
addS 636 112
law 7328
refl 7319
law 7330
subst 7327 7319 7268 7329 7331
mp 7322 7326 7332
mp 7306 7321 7333
+ 7024 1
= 7335 7024
imp 7336 89
all 7337
imp 7338 89
+ 7232 1
= 7340 7232
imp 7341 89
all 7342
imp 7343 89
+ 7232 5
= 7312 7345
imp 7346 89
all 7347
imp 7348 89
imp 4082 7349
imp 7344 7350
+ 7253 1
= 7352 7253
imp 7353 89
all 7354
imp 7355 89
+ 7253 17
+ 7357 1
+ 7253 5
= 7358 7359
imp 7360 89
all 7361
imp 7362 89
imp 108 7363
imp 7356 7364
all 7365
* 898 244
+ 7367 1
= 7368 112
imp 7369 89
all 7370
imp 7371 89
+ 7367 17
+ 7373 1
= 7374 135
imp 7375 89
all 7376
imp 7377 89
imp 108 7378
imp 7372 7379
all 7380
all 7381
spec 144 636 1230
spec 7382 636 7383
spec 7366 232 7384
spec 7351 629 7385
spec 92 636 1230
mp 7339 7386 7387
mp 635 7388 1230
mp 7302 7334 7389
mp 7281 7296 7390
+ 825 1
= 7392 7042
imp 7393 89
all 7394
imp 7395 89
= 7273 825
imp 7397 89
all 7398
imp 7399 89
= 7287 7236
imp 7401 89
all 7402
imp 7403 89
+ 7236 1
= 7405 5
imp 7406 89
all 7407
imp 7408 89
imp 7409 7291
imp 7404 7410
+ 7253 1257
+ 7412 1
= 7413 17
imp 7414 89
all 7415
imp 7416 89
= 7413 5
imp 7418 89
all 7419
imp 7420 89
imp 108 7421
imp 7417 7422
all 7423
spec 125 7294 1230
spec 7424 639 7425
spec 7411 640 7426
* 631 168
+ 7428 1
= 7429 825
imp 7430 89
all 7431
imp 7432 89
= 7273 7428
imp 7434 89
all 7435
imp 7436 89
* 996 232
= 7287 7438
imp 7439 89
all 7440
imp 7441 89
+ 7438 1
= 7443 5
imp 7444 89
all 7445
imp 7446 89
imp 7447 7291
imp 7442 7448
* 629 6
spec 7424 7450 7425
spec 7449 639 7451
= 7294 7450
= 7272 1
imp 7454 7291
spec 110 7294 1230
spec 7455 7450 7456
= 1 7428
mulS 629 5
law 7459
refl 7450
law 7461
subst 7458 7450 7294 7460 7462
mp 7453 7457 7463
mp 7437 7452 7464
= 1364 631
imp 7466 89
all 7467
imp 7468 89
= 1377 996
imp 7470 89
all 7471
imp 7472 89
= 7443 997
imp 7474 89
all 7475
imp 7476 89
imp 6239 7477
imp 7473 7478
= 1921 1257
imp 7480 89
all 7481
imp 7482 89
+ 1258 1
= 7484 2102
imp 7485 89
all 7486
imp 7487 89
imp 108 7488
imp 7483 7489
all 7490
= 1660 112
imp 7492 89
all 7493
imp 7494 89
+ 2186 1
= 7496 148
imp 7497 89
all 7498
imp 7499 89
imp 108 7500
imp 7495 7501
all 7502
all 7503
spec 157 629 1230
spec 7504 629 7505
spec 7491 6 7506
spec 7479 1 7507
spec 92 629 1230
mp 7469 7508 7509
mp 186 7510 1230
mp 7433 7465 7511
mp 7400 7427 7512
= 640 640
spec 7394 17 1230
mp 7514 7515 7155
intro 7516
mp 7396 7513 7517
mp 7277 7391 7518
mp 7231 7271 7519
= 640 637
= 7042 1
imp 7522 7246
spec 110 640 1230
spec 7523 637 7524
= 1 7025
refl 637
law 7527
subst 7526 637 244 1230 7528
subst 7522 244 637 7529 1230
mp 7521 7525 7530
mp 7227 7520 7531
mp 7221 7222 7532
intro 7533
imp 204 89
spec 627 1 1230
spec 626 5 7536
mp 7535 7537 1230
mp 186 7534 7538
intro 7539
dne 7540
intro 7541
intro 7542
intro 7543
gen 7544
gen 7545
gen 7546
gen 7547
gen 7548
gen 7549
mp 650 7215 7550
intro 7551
imp 280 89
spec 210 1 1230
spec 209 5 7554
imp 359 351
spec 206 5 1230
spec 7556 1 7557
mp 200 7558 1230
mp 204 7555 7559
subst 280 1 5 1230 2066
mp 104 2057 7561
mp 108 1230 7562
intro 7563
mp 7553 7560 7564
intro 7565
gen 7566
gen 7567
mp 628 7552 7568
intro 7569
+ 5 402
= 7571 127
spec 6435 402 1230
* 5 239
+ 17 7574
= 7575 1
= 25 42
spec 15 5 1230
spec 7577 402 7578
subst 7576 403 127 6983 7579
mp 7572 7573 7580
intro 7581
mp 6437 1230 7582
intro 7583
gen 7584
mp 406 6975 7585
intro 7586
dne 7587
intro 7588
gen 7589
gen 7590
gen 7591
gen 7592
mp 625 7570 7593
intro 7594
= 7 127
imp 7596 89
all 7597
imp 7598 89
* 4482 1
* 1609 17
s 7601
= 7600 7602
imp 7603 89
all 7604
imp 7605 89
imp 7599 7606
all 7607
imp 7608 89
all 7609
imp 204 452
imp 316 7611
all 7612
* 6 271
s 7614
* 7615 1
* 1952 17
s 7617
= 7616 7618
imp 7619 89
all 7620
imp 7621 89
imp 507 7622
all 7623
imp 7624 89
all 7625
imp 7626 89
imp 7613 7627
imp 444 7628
spec 524 17 1230
spec 7629 5 7630
mp 562 7631 1230
mp 569 7632 1230
+ 1614 112
= 5 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 6854 7639
imp 7640 89
imp 766 5939
imp 750 7642
all 7643
all 7644
imp 7645 89
imp 7641 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
s 6977
* 238 244
+ 7653 17
* 7652 7654
+ 244 7655
= 7656 246
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 243 7661
imp 7662 89
* 1818 112
s 7664
* 1817 587
+ 7666 127
* 7665 7667
+ 587 7668
= 7669 589
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 586 7674
imp 7675 89
imp 596 7676
imp 580 7677
all 7678
all 7679
imp 7680 89
imp 7663 7681
imp 7682 89
s 393
* 387 127
+ 7685 5
* 7684 7686
+ 127 7687
spec 7649 7688 1230
= 25 238
imp 7690 89
all 7691
imp 7692 89
imp 121 6565
spec 175 5 1230
spec 7694 387 7695
= 128 238
imp 7697 89
all 7698
imp 7699 89
= 25 127
imp 7701 89
all 7702
imp 7703 89
= 113 244
imp 7705 89
all 7706
imp 7707 89
imp 1280 121
imp 7708 7709
= 128 17
imp 7711 89
all 7712
imp 7713 89
imp 108 703
imp 7714 7715
all 7716
spec 125 5 1230
spec 7717 112 7718
spec 7710 387 7719
mp 7704 7720 1230
+ 1407 1
= 7722 238
imp 7723 89
all 7724
imp 7725 89
= 128 1407
imp 7727 89
all 7728
imp 7729 89
= 1012 2276
imp 7731 89
all 7732
imp 7733 89
+ 2276 1
= 7735 5
imp 7736 89
all 7737
imp 7738 89
imp 7739 1280
imp 7734 7740
= 1247 17
imp 7742 89
all 7743
imp 7744 89
imp 108 1295
imp 7745 7746
all 7747
spec 125 112 1230
spec 7748 1378 7749
spec 7741 387 7750
= 112 1378
imp 1359 1280
spec 110 112 1230
spec 7753 1378 7754
= 1 1407
spec 56 112 1230
refl 1378
law 7758
subst 7756 1378 112 7757 7759
mp 7752 7755 7760
mp 7730 7751 7761
= 128 127
imp 7763 89
all 7764
imp 7765 89
= 216 232
imp 7767 89
all 7768
imp 7769 89
= 216 629
imp 7771 89
all 7772
imp 7773 89
= 7735 636
imp 7775 89
all 7776
imp 7777 89
imp 1280 7778
imp 7774 7779
= 216 631
imp 7781 89
all 7782
imp 7783 89
+ 1334 1
= 7785 825
imp 7786 89
all 7787
imp 7788 89
imp 108 7789
imp 7784 7790
all 7791
= 7785 148
imp 7793 89
all 7794
imp 7795 89
imp 108 7796
imp 562 7797
all 7798
all 7799
spec 157 51 1230
spec 7800 168 7801
spec 7792 112 7802
spec 7780 112 7803
spec 307 17 1230
mp 7770 7804 7805
spec 92 112 1230
mp 7766 7806 7807
mp 7726 7762 7808
mp 7700 7721 7809
mp 7693 7696 7810
mp 243 1230 7811
* 1 7686
+ 7813 127
* 7814 388
+ 7815 5
= 7688 7816
spec 7658 7814 1230
s 539
* 7819 7654
+ 244 7820
* 1 7654
+ 7822 244
* 7823 239
+ 7824 17
= 7821 7825
s 6855
* 1608 271
+ 7828 5
* 7827 7829
+ 271 7830
* 1 7829
+ 7832 271
* 7833 1609
+ 7834 5
= 7831 7835
all 7836
s 6874
* 1817 17
+ 7839 5
* 7838 7840
+ 17 7841
* 1 7840
+ 7843 17
* 7844 1818
+ 7845 5
= 7842 7846
all 7847
all 7848
spec 537 387 1230
spec 7849 127 7850
spec 7837 5 7851
spec 7826 1 7852
mp 7817 7818 7853
intro 7854
mp 7660 7812 7855
intro 7856
mp 7663 1230 7857
= 6917 7668
imp 7859 89
all 7860
imp 7861 89
* 1856 1
= 7863 5
imp 7864 89
all 7865
imp 7866 89
+ 757 5
= 7868 1862
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 1860 7873
imp 7874 89
imp 7867 7875
imp 1869 7876
+ 7828 112
* 7602 7878
= 169 5582
imp 7880 89
all 7881
imp 7882 89
+ 5587 17
= 790 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7883 7889
imp 7890 89
* 5582 1
= 7892 5
imp 7893 89
all 7894
imp 7895 89
+ 790 5
= 7897 7884
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7883 7902
imp 7903 89
imp 7896 7904
imp 7891 7905
all 7906
* 2684 1
= 7908 5
imp 7909 89
all 7910
imp 7911 89
+ 1021 5
= 7913 2690
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 2688 7918
imp 7919 89
imp 7912 7920
imp 2697 7921
all 7922
all 7923
= 1702 246
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 243 7929
imp 7930 89
+ 1702 5
= 7932 246
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 243 7937
imp 7938 89
imp 543 7939
imp 7931 7940
all 7941
all 7942
all 7943
spec 557 271 1230
spec 7944 244 7945
spec 7924 5 7946
spec 7907 1 7947
spec 7877 7879 7948
mp 596 7949 1230
= 6917 7665
imp 7951 89
all 7952
imp 7953 89
* 2565 127
s 7955
= 7863 7956
imp 7957 89
all 7958
imp 7959 89
* 7956 5
= 7863 7961
imp 7962 89
all 7963
imp 7964 89
imp 7960 7965
= 7892 17
imp 7967 89
all 7968
imp 7969 89
= 7892 69
imp 7971 89
all 7972
imp 7973 89
imp 7970 7974
all 7975
spec 336 4482 1230
spec 7976 7602 7977
spec 7966 7878 7978
= 7 271
imp 7980 89
all 7981
imp 7982 89
* 6 587
s 7984
* 7985 1
= 7986 7956
imp 7987 89
all 7988
imp 7989 89
imp 7983 7990
spec 7991 5 1230
mp 580 7992 1230
mp 7954 7979 7993
mp 7862 7950 7994
intro 7995
intro 7996
gen 7997
gen 7998
mp 7680 7858 7999
intro 8000
mp 7683 7689 8001
intro 8002
mp 7651 1230 8003
intro 8004
gen 8005
mp 7610 7633 8006
intro 8007
dne 8008
intro 8009
intro 8010
intro 8011
gen 8012
gen 8013
gen 8014
gen 8015
mp 620 7595 8016
intro 8017
mp 243 1230 1230
intro 8019
intro 8020
mp 252 1230 8021
intro 8022
dne 8023
mp 243 1230 8024
mp 250 1230 1230
intro 8026
intro 8027
mp 252 1230 8028
intro 8029
dne 8030
+ 271 17
= 8032 7634
imp 8033 89
all 8034
imp 8035 89
= 6855 17
imp 8037 89
all 8038
+ 587 112
+ 1823 127
= 8040 8041
imp 8042 89
all 8043
imp 8044 89
* 8 1609
+ 8046 112
= 8032 8047
spec 8043 8 1230
* 18 1818
+ 8050 127
= 5985 8051
* 5 1609
+ 8053 112
= 1 587
refl 271
law 8056
subst 8055 271 8054 1230 8057
* 17 1818
+ 8059 127
+ 8060 1
= 8061 8051
* 1818 5
= 1 8063
refl 6855
law 8065
subst 8064 6855 17 1230 8066
subst 2537 17 6855 8067 2745
+ 8060 8063
= 8069 1
* 127 244
* 1 8071
* 1 244
* 5 8071
* 5 244
+ 8075 112
+ 8074 8076
+ 5 8077
+ 8073 8078
+ 8072 8079
+ 1 8080
= 1 8051
= 8051 1
+ 8074 8075
+ 5 8084
+ 8073 8085
+ 8072 8086
+ 1 8087
+ 8088 112
* 244 271
* 5 8090
* 5 271
* 17 8090
* 17 271
+ 8093 8094
+ 17 8095
+ 8092 8096
+ 8091 8097
+ 5 8098
+ 8099 127
= 8100 1
+ 8087 112
+ 1 8102
+ 8098 127
+ 5 8104
= 8105 8
= 8104 1
+ 8086 112
+ 8072 8108
+ 8097 127
+ 8091 8110
+ 8091 1
= 8111 8112
= 8110 1
+ 8085 112
+ 8073 8115
+ 8096 127
+ 8092 8117
+ 8092 1
= 8118 8119
= 8117 1
+ 8084 112
+ 5 8122
+ 8095 127
+ 17 8124
= 8125 25
+ 8095 1
+ 8094 1
+ 8093 8128
= 8127 8129
* 271 587
* 112 8131
+ 8132 5
+ 8133 1
+ 8132 8
= 8134 8135
all 8136
spec 23 8074 1230
spec 8137 8075 8138
spec 8130 112 8139
refl 8123
law 8141
subst 8126 8122 8077 8140 8142
+ 8096 1
+ 17 8127
= 8144 8145
+ 112 8
= 159 8147
all 8148
spec 23 5 1230
spec 8149 8084 8150
spec 8146 112 8151
subst 8121 8123 8078 8143 8152
refl 8116
law 8154
subst 8120 8115 8078 8153 8155
+ 8097 1
+ 8092 8144
= 8157 8158
* 17 587
+ 8160 5
+ 8161 1
+ 8160 8
= 8162 8163
all 8164
spec 23 8073 1230
spec 8165 8085 8166
spec 8159 112 8167
subst 8114 8116 8079 8156 8168
refl 8109
law 8170
subst 8113 8108 8079 8169 8171
+ 8098 1
+ 8091 8157
= 8173 8174
* 17 8131
+ 8176 5
+ 8177 1
+ 8176 8
= 8178 8179
all 8180
spec 23 8072 1230
spec 8181 8086 8182
spec 8175 112 8183
subst 8107 8109 8080 8172 8184
refl 8103
law 8186
subst 8106 8102 8080 8185 8187
+ 8099 1
+ 5 8173
= 8189 8190
spec 23 1 1230
spec 22 8087 8192
spec 8191 112 8193
subst 8101 8103 8081 8188 8194
= 8051 7013
= 8050 1
+ 8071 244
+ 51 8198
* 13 8199
+ 5 17
+ 8090 271
+ 51 8202
* 8201 8203
= 8204 1
+ 8072 8073
+ 1 8206
+ 8207 8085
+ 8091 8092
+ 5 8209
+ 8210 8096
= 8211 1
+ 8206 8085
+ 1 8213
+ 8209 8096
+ 5 8215
= 8216 8
+ 8209 1
+ 8091 8119
= 8218 8219
spec 8181 8073 8182
spec 8220 8085 8221
refl 8214
law 8223
subst 8217 8213 8087 8222 8224
+ 8210 1
+ 5 8218
= 8226 8227
spec 22 8206 8192
spec 8228 8085 8229
subst 8212 8214 8088 8225 8230
* 1 8199
* 5 8199
+ 8232 8233
* 5 8203
* 17 8203
+ 8235 8236
= 8237 1
+ 8207 8233
+ 8210 8236
= 8240 8226
= 8236 1
* 5 51
* 5 8198
+ 8243 8244
* 17 51
* 17 8202
+ 8246 8247
= 8248 1
+ 5 8244
+ 17 8247
= 8251 25
+ 8090 1
* 17 8253
+ 8093 70
= 8254 8255
* 112 8
+ 148 325
= 8257 8258
all 8259
spec 74 5 1230
spec 8260 8071 8261
spec 8256 244 8262
refl 8250
law 8264
subst 8252 8244 8084 8263 8265
+ 1 8247
= 8248 8267
spec 53 5 1230
refl 8245
law 8270
subst 8268 8243 5 8269 8271
subst 8249 8250 8085 8266 8272
* 17 216
+ 8246 70
= 8274 8275
spec 8260 51 8261
spec 8276 8198 8277
subst 8242 8245 8085 8273 8278
refl 8239
law 8280
subst 8241 8233 8085 8279 8281
+ 1 8236
= 8237 8283
= 8235 1
* 1 8198
+ 52 8286
* 5 8202
+ 8243 8288
= 8289 1
+ 1 8286
+ 5 8288
= 8292 8
* 5 8253
+ 8091 59
= 8294 8295
spec 74 1 1230
spec 73 8071 8297
spec 8296 244 8298
refl 8291
law 8300
subst 8293 8286 8206 8299 8301
+ 1 8288
= 8289 8303
spec 53 1 1230
refl 8287
law 8306
subst 8304 52 1 8305 8307
subst 8290 8291 8207 8302 8308
* 5 216
+ 8243 59
= 8310 8311
spec 73 51 8297
spec 8312 8198 8313
subst 8285 8287 8207 8309 8314
refl 8234
law 8316
subst 8284 8232 8207 8315 8317
subst 8238 8239 8208 8282 8318
* 8201 1
+ 59 70
= 8320 8321
spec 80 1 1230
spec 79 5 8323
spec 8322 8199 8324
subst 8205 8234 8208 8319 8325
subst 8205 8208 8088 8231 8326
* 13 1609
* 8201 1818
= 8329 8320
= 1818 1
+ 8198 51
+ 8202 51
= 8333 1
+ 51 244
+ 8071 8335
+ 8090 216
+ 51 8253
= 8337 8338
+ 8131 8
+ 8131 1
+ 5 8341
= 8340 8342
all 8343
spec 34 8071 1230
spec 8344 51 8345
spec 8339 244 8346
+ 244 51
+ 8071 8348
+ 271 51
+ 8090 8350
= 8351 8253
+ 1 271
= 1247 8353
spec 15 244 1230
spec 8354 51 8355
refl 8349
law 8357
subst 8352 8348 8335 8356 8358
+ 8202 1
+ 8090 1247
= 8360 8361
+ 8131 5
+ 8363 1
= 8364 8340
all 8365
spec 23 8071 1230
spec 8366 244 8367
spec 8362 51 8368
subst 8334 8349 8336 8359 8369
subst 8334 8336 8199 8347 8370
s 8198
= 1 8333
+ 8198 0
s 8374
+ 8202 0
s 8376
= 8377 193
add0 8198
law 8379
refl 8375
law 8381
subst 8378 8374 8198 8380 8382
addS 8198 0
law 8384
subst 8334 8375 8372 8383 8385
refl 8332
law 8387
subst 8373 8332 8372 8386 8388
= 1818 193
= 1817 1
+ 51 127
* 8392 244
* 8335 271
= 8394 1
+ 244 8071
spec 8354 8071 8355
+ 2276 8071
+ 2342 8090
+ 1 8090
= 8399 8400
spec 56 244 1230
refl 8398
law 8403
subst 8401 2276 244 8402 8404
* 8335 1
* 244 1
+ 55 8407
= 8406 8408
+ 51 5
* 8410 1
+ 55 59
= 8411 8412
all 8413
spec 80 51 1230
spec 8414 127 8415
spec 8409 244 8416
subst 8395 8398 8396 8405 8417
subst 8395 8396 8198 8397 8418
* 1 271
= 1817 8420
= 631 1
+ 127 51
= 1012 7016
spec 15 127 1230
spec 8424 51 8425
= 1 8348
= 8348 1
+ 127 0
s 8429
+ 244 0
s 8431
= 8432 193
add0 127
law 8434
refl 8430
law 8436
subst 8433 8429 127 8435 8437
addS 127 0
law 8439
subst 8428 8430 629 8438 8440
refl 8423
law 8442
subst 8427 8423 629 8441 8443
subst 8422 8423 8392 8426 8444
refl 1608
law 8446
subst 8421 629 8392 8445 8447
subst 8391 8393 8198 8419 8448
refl 1609
law 8450
subst 8390 1608 8198 8449 8451
subst 8331 8372 8332 8389 8452
subst 8331 8332 8199 8371 8453
refl 8328
law 8455
subst 8330 1609 8199 8454 8456
= 8050 1823
spec 7577 1 7578
refl 8046
law 8460
subst 8458 8 13 8459 8461
subst 8197 8328 8200 8457 8462
subst 8197 8200 8088 8327 8463
refl 8047
law 8465
subst 8196 8046 8088 8464 8466
subst 8083 8089 8081 8195 8467
subst 8082 8047 8081 8468 8466
+ 8078 8207
+ 8094 127
+ 8093 8471
+ 17 8472
+ 8473 8210
= 8474 1
+ 8073 8077
+ 8072 8476
+ 1 8477
+ 5 8478
+ 8092 8472
+ 8091 8480
+ 5 8481
+ 17 8482
= 8483 1
+ 5 8477
+ 1 8485
+ 17 8481
+ 5 8487
= 8488 8
= 8487 1
+ 5 8476
+ 8072 8491
+ 17 8480
+ 8091 8493
= 8494 8112
+ 17 8119
+ 8092 25
= 8496 8497
+ 5 113
= 8147 8499
all 8500
spec 34 5 1230
spec 8501 8073 8502
spec 8498 8077 8503
refl 8492
law 8505
subst 8495 8491 8079 8504 8506
+ 17 8112
+ 8091 25
= 8508 8509
spec 8501 8072 8502
spec 8510 8476 8511
subst 8490 8492 8080 8507 8512
refl 8486
law 8514
subst 8489 8485 8080 8513 8515
spec 8501 1 8502
spec 32 8477 8517
subst 8484 8486 8081 8516 8518
+ 8077 8207
+ 5 8520
+ 8472 8210
+ 17 8522
= 8523 25
= 8522 1
+ 8073 8076
+ 8072 8526
+ 1 8527
+ 8074 8528
+ 8092 8471
+ 8091 8530
+ 5 8531
+ 8093 8532
= 8533 1
+ 8074 8527
+ 1 8535
+ 8093 8531
+ 5 8537
= 8538 8
= 8537 1
+ 8074 8526
+ 8072 8541
+ 8093 8530
+ 8091 8543
= 8544 8112
+ 8093 8119
+ 8093 1
+ 8092 8547
= 8546 8548
+ 8132 1
+ 5 8550
= 8135 8551
all 8552
spec 34 8074 1230
spec 8553 8073 8554
spec 8549 8076 8555
refl 8542
law 8557
subst 8545 8541 8476 8556 8558
+ 8093 8112
+ 8091 8547
= 8560 8561
spec 8553 8072 8554
spec 8562 8526 8563
subst 8540 8542 8477 8559 8564
refl 8536
law 8566
subst 8539 8535 8477 8565 8567
+ 8093 8
+ 5 8547
= 8569 8570
spec 8553 1 8554
spec 8571 8527 8572
subst 8534 8536 8478 8568 8573
+ 8076 8207
+ 8074 8575
+ 8471 8210
+ 8093 8577
= 8578 8547
= 8577 1
+ 8073 112
+ 8072 8581
+ 1 8582
+ 8075 8583
+ 8092 127
+ 8091 8585
+ 5 8586
+ 8094 8587
= 8588 1
+ 8075 8582
+ 1 8590
+ 8094 8586
+ 5 8592
= 8593 8
= 8592 1
+ 8075 8581
+ 8072 8596
+ 8094 8585
+ 8091 8598
= 8599 8112
+ 8094 8119
+ 8092 8128
= 8601 8602
* 112 587
+ 8604 8
+ 8604 1
+ 5 8606
= 8605 8607
all 8608
spec 34 8075 1230
spec 8609 8073 8610
spec 8603 112 8611
refl 8597
law 8613
subst 8600 8596 8526 8612 8614
+ 8094 8112
+ 8091 8128
= 8616 8617
spec 8609 8072 8610
spec 8618 8581 8619
subst 8595 8597 8527 8615 8620
refl 8591
law 8622
subst 8594 8590 8527 8621 8623
+ 8094 8
+ 5 8128
= 8625 8626
spec 8609 1 8610
spec 8627 8582 8628
subst 8589 8591 8528 8624 8629
+ 112 8207
+ 8075 8631
+ 127 8210
+ 8094 8633
= 8634 8128
= 8633 1
+ 112 8206
+ 1 8637
+ 127 8209
+ 5 8639
= 8640 8
= 8639 1
+ 112 8073
+ 8072 8643
+ 127 8092
+ 8091 8645
= 8646 8112
= 128 7013
spec 15 112 1230
spec 8648 8073 8649
refl 8644
law 8651
subst 8647 8643 8581 8650 8652
+ 127 8112
+ 8091 128
= 8654 8655
+ 244 8
+ 5 1012
= 8657 8658
all 8659
spec 34 112 1230
spec 8660 8072 8661
spec 8656 8073 8662
subst 8642 8644 8582 8653 8663
refl 8638
law 8665
subst 8641 8637 8582 8664 8666
+ 127 8
+ 5 128
= 8668 8669
spec 8660 1 8661
spec 8670 8206 8671
subst 8636 8638 8583 8667 8672
refl 8632
law 8674
subst 8635 8631 8583 8673 8675
+ 8471 1
+ 8094 128
= 8677 8678
+ 8604 5
+ 8680 1
= 8681 8605
all 8682
spec 23 8075 1230
spec 8683 112 8684
spec 8679 8207 8685
subst 8580 8632 8584 8676 8686
subst 8580 8584 8528 8630 8687
refl 8576
law 8689
subst 8579 8575 8528 8688 8690
+ 8472 1
+ 8093 8677
= 8692 8693
spec 8137 8076 8138
spec 8694 8207 8695
subst 8525 8576 8529 8691 8696
subst 8525 8529 8478 8574 8697
refl 8521
law 8699
subst 8524 8520 8478 8698 8700
+ 8473 1
+ 17 8692
= 8702 8703
spec 8149 8077 8150
spec 8704 8207 8705
subst 8475 8521 8479 8701 8706
subst 8475 8479 8081 8519 8707
+ 8078 6855
+ 8473 8063
= 8710 8702
= 8063 1
* 8199 1
* 8203 5
= 8714 1
* 8198 1
+ 55 8716
* 8202 5
+ 217 8718
= 8719 1
+ 1 8716
+ 5 8718
= 8722 8
= 8718 1
* 8071 1
+ 8725 8407
* 8090 5
* 271 5
+ 8727 8728
= 8729 1
+ 8072 8407
+ 8091 8728
= 8732 8112
* 271 1
= 8734 8420
spec 66 244 1230
spec 8735 1 8736
refl 8731
law 8738
subst 8733 8407 8073 8737 8739
+ 1 8728
= 8729 8741
= 8727 1
* 127 8073
* 244 8092
= 8745 1
* 1 127
* 8747 244
* 8075 1
* 5 8407
= 8749 8750
spec 86 1 1230
spec 85 127 8752
spec 8751 244 8753
* 127 1
* 8755 244
* 244 5
* 8757 271
= 8758 8420
= 8407 8073
spec 66 127 1230
spec 8760 1 8761
refl 8756
law 8763
subst 8759 8755 8747 8762 8764
= 1 8758
* 8757 1
* 244 59
= 8767 8768
* 8728 1
* 271 59
= 8770 8771
all 8772
spec 86 127 1230
spec 8773 1 8774
spec 8769 244 8775
subst 8766 8756 8744 8776 8764
subst 8746 8756 8748 8765 8777
subst 8746 8748 8072 8754 8778
* 127 8407
* 244 8728
= 8781 8407
refl 8780
law 8783
subst 8782 8407 8073 8737 8784
* 8090 1
* 244 8734
= 8786 8787
spec 8773 244 8774
spec 8788 1 8789
subst 8743 8780 8744 8785 8790
subst 8743 8744 8072 8779 8791
refl 8726
law 8793
subst 8742 8725 8072 8792 8794
subst 8730 8731 8206 8740 8795
* 8202 1
+ 8786 8734
= 8797 8798
* 8363 1
* 8131 1
+ 8801 59
= 8800 8802
all 8803
spec 80 8071 1230
spec 8804 244 8805
spec 8799 1 8806
subst 8724 8726 8206 8796 8807
refl 8721
law 8809
subst 8723 8716 8206 8808 8810
+ 1 8718
= 8719 8812
spec 56 1 1230
refl 8717
law 8815
subst 8813 55 1 8814 8816
subst 8720 8721 8207 8811 8817
* 8203 1
+ 55 8797
= 8819 8820
spec 8414 8198 8415
spec 8821 1 8822
subst 8715 8717 8207 8818 8823
= 8063 64
subst 8825 1609 8199 8454 8066
subst 8712 8713 8207 8824 8826
refl 8709
law 8828
subst 8711 6855 8207 8827 8829
+ 1 8063
= 8069 8831
= 8060 1
= 8060 7013
= 8059 1
= 8059 70
refl 8053
law 8837
subst 8836 1609 8199 8454 8838
subst 8835 8233 8085 8279 8839
refl 8054
law 8841
subst 8834 8053 8085 8840 8842
subst 8833 8115 8078 8153 8843
+ 8054 6855
refl 8845
law 8846
subst 8832 8054 8078 8844 8847
subst 8070 8709 8470 8830 8848
subst 8070 8470 8081 8708 8849
subst 8070 8081 8047 8469 8850
subst 8062 6855 17 8068 8851
subst 8052 8054 271 8058 8852
mp 8048 8049 8853
intro 8854
mp 8045 1230 8855
intro 8856
gen 8857
mp 8039 1230 8858
intro 8859
dne 8860
mp 8036 1230 8861
intro 8862
gen 8863
mp 249 8031 8864
intro 8865
dne 8866
mp 548 8025 8867
intro 8868
intro 8869
intro 8870
gen 8871
gen 8872
gen 8873
gen 8874
gen 8875
mp 558 8018 8876
intro 8877
* 127 112
+ 8879 17
* 733 8880
+ 112 8881
= 8882 1
* 5 112
* 1 8884
* 17 112
* 1 8886
* 112 112
* 17 8888
* 1 8889
+ 17 8886
+ 5 8891
+ 8890 8892
+ 8887 8893
+ 8885 8894
+ 64 8895
* 5 8880
+ 8897 112
* 8898 629
+ 8899 17
= 1 8900
= 8900 1
+ 8890 8891
+ 8887 8903
+ 8885 8904
+ 64 8905
+ 8906 5
* 5 17
* 17 127
* 5 8909
* 112 127
* 5 8911
* 127 127
* 112 8913
* 5 8914
+ 112 8911
+ 8915 8916
+ 8912 8917
+ 8910 8918
+ 8908 8919
+ 8920 17
= 8921 1
+ 8905 5
+ 64 8923
+ 8919 17
+ 8908 8925
+ 8908 1
= 8926 8927
= 8925 1
+ 8904 5
+ 8885 8930
+ 8918 17
+ 8910 8932
+ 8910 1
= 8933 8934
= 8932 1
+ 8903 5
+ 8887 8937
+ 8917 17
+ 8912 8939
+ 8912 1
= 8940 8941
= 8939 1
+ 8891 5
+ 8890 8944
+ 8916 17
+ 8915 8946
+ 8915 1
= 8947 8948
= 8946 1
+ 5 8886
+ 17 8951
+ 112 25
+ 17 113
= 8953 8954
all 8670
spec 34 17 1230
spec 8956 5 8957
spec 8955 8886 8958
+ 8886 5
+ 17 8960
+ 8911 17
+ 112 8962
= 8963 113
+ 8911 1
+ 1 8911
= 8965 8966
spec 15 8886 1230
spec 8967 5 8968
refl 8961
law 8970
subst 8964 8960 8951 8969 8971
+ 8916 1
+ 112 8965
= 8973 8974
+ 5808 1
= 8976 8668
all 8977
spec 23 17 1230
spec 8978 8886 8979
spec 8975 5 8980
subst 8950 8961 8952 8972 8981
subst 8950 8952 8892 8959 8982
refl 8945
law 8984
subst 8949 8944 8892 8983 8985
+ 8917 1
+ 8915 8973
= 8987 8988
* 244 244
* 127 8990
* 17 8991
+ 8992 5
+ 8993 1
+ 8992 8
= 8994 8995
all 8996
spec 23 8890 1230
spec 8997 8891 8998
spec 8989 5 8999
subst 8943 8945 8893 8986 9000
refl 8938
law 9002
subst 8942 8937 8893 9001 9003
+ 8918 1
+ 8912 8987
= 9005 9006
* 17 8071
+ 9008 5
+ 9009 1
+ 9008 8
= 9010 9011
all 9012
spec 23 8887 1230
spec 9013 8903 9014
spec 9007 5 9015
subst 8936 8938 8894 9004 9016
refl 8931
law 9018
subst 8935 8930 8894 9017 9019
+ 8919 1
+ 8910 9005
= 9021 9022
* 112 244
* 17 9024
+ 9025 5
+ 9026 1
+ 9025 8
= 9027 9028
all 9029
spec 23 8885 1230
spec 9030 8904 9031
spec 9023 5 9032
subst 8929 8931 8895 9020 9033
refl 8924
law 9035
subst 8928 8923 8895 9034 9036
+ 8920 1
+ 8908 9021
= 9038 9039
+ 8960 1
+ 8886 8
= 9041 9042
all 9043
spec 23 64 1230
spec 9044 8905 9045
spec 9040 5 9046
subst 8922 8924 8896 9037 9047
= 8900 42
= 8899 1
+ 8887 17
+ 64 9051
+ 51 112
* 9052 9053
+ 8912 112
+ 8908 9055
* 9056 8392
= 9057 1
+ 64 8885
+ 9059 8904
+ 8908 8910
+ 9061 1
+ 8908 8934
= 9062 9063
spec 9044 8885 9045
spec 9064 8904 9065
* 64 9053
* 9051 9053
+ 9067 9068
* 8908 8392
* 9055 8392
+ 9070 9071
= 9072 1
+ 9059 9068
+ 9061 9071
= 9075 9062
= 9071 1
+ 8887 8890
+ 9078 8891
+ 8912 8915
+ 9080 1
+ 8912 8948
= 9081 9082
spec 9013 8890 9014
spec 9083 8891 9084
* 8887 9053
* 17 9053
+ 9086 9087
* 8912 8392
* 112 8392
+ 9089 9090
= 9091 1
+ 9078 9087
+ 9080 9090
= 9094 9081
= 9090 1
+ 8246 8886
* 112 51
+ 9098 8911
= 9099 8966
spec 53 17 1230
refl 9097
law 9102
subst 9100 8246 17 9101 9103
* 112 216
+ 9098 325
= 9105 9106
* 127 8
* 127 5
+ 9109 8755
= 9108 9110
all 9111
spec 74 17 1230
spec 9112 51 9113
spec 9107 112 9114
subst 9096 9097 8891 9104 9115
refl 9093
law 9117
subst 9095 9087 8891 9116 9118
+ 1 9090
= 9091 9120
= 9089 1
* 8887 51
* 8887 112
+ 9123 9124
* 8912 51
* 8912 127
+ 9126 9127
= 9128 1
+ 8887 9124
+ 8912 9127
= 9131 8941
= 9127 1
* 8886 112
* 1 9134
* 8911 127
* 5 9136
= 9137 59
* 8911 1
* 112 8755
= 9139 9140
* 9109 1
* 127 59
= 9142 9143
all 9144
spec 86 17 1230
spec 9145 112 9146
spec 9141 112 9147
refl 9135
law 9149
subst 9138 9134 8889 9148 9150
* 8912 1
* 5 9139
= 9152 9153
spec 85 8886 8752
spec 9154 112 9155
subst 9133 9135 8890 9151 9156
refl 9130
law 9158
subst 9132 9124 8890 9157 9159
+ 1 9127
= 9128 9161
spec 53 8887 1230
refl 9125
law 9164
subst 9162 9123 8887 9163 9165
subst 9129 9130 9078 9160 9166
* 8912 216
+ 9126 9152
= 9168 9169
* 9008 8
* 9008 5
* 9008 1
+ 9172 9173
= 9171 9174
all 9175
spec 74 8887 1230
spec 9176 51 9177
spec 9170 112 9178
subst 9122 9125 9078 9167 9179
refl 9088
law 9181
subst 9121 9086 9078 9180 9182
subst 9092 9093 9079 9119 9183
* 9055 1
+ 9152 325
= 9185 9186
* 9009 1
+ 9173 59
= 9188 9189
all 9190
spec 80 8887 1230
spec 9191 17 9192
spec 9187 9053 9193
subst 9077 9088 9079 9184 9194
subst 9077 9079 8904 9085 9195
refl 9074
law 9197
subst 9076 9068 8904 9196 9198
+ 1 9071
= 9072 9200
= 9070 1
* 64 51
* 64 112
+ 9203 9204
* 8908 51
* 8908 127
+ 9206 9207
= 9208 1
+ 64 9204
+ 8908 9207
= 9211 8927
* 8908 1
* 5 70
= 9213 9214
spec 85 5 8752
spec 9215 112 9216
refl 9210
law 9218
subst 9212 9204 8885 9217 9219
+ 1 9207
= 9208 9221
spec 53 64 1230
refl 9205
law 9224
subst 9222 9203 64 9223 9225
subst 9209 9210 9059 9220 9226
* 8908 216
+ 9206 9213
= 9228 9229
* 8886 8
* 8886 5
* 8886 1
+ 9232 9233
= 9231 9234
all 9235
spec 74 64 1230
spec 9236 51 9237
spec 9230 112 9238
subst 9202 9205 9059 9227 9239
refl 9069
law 9241
subst 9201 9067 9059 9240 9242
subst 9073 9074 9060 9199 9243
* 9056 1
+ 9213 9185
= 9245 9246
* 8960 1
+ 9233 59
= 9248 9249
all 9250
spec 80 64 1230
spec 9251 9051 9252
spec 9247 9053 9253
subst 9058 9069 9060 9244 9254
subst 9058 9060 8906 9066 9255
* 9052 232
* 9056 629
= 9258 9245
= 629 1
+ 112 51
spec 8648 51 8649
= 1 8423
= 8423 1
+ 112 0
s 9265
= 8430 193
add0 112
law 9268
refl 9266
law 9270
subst 9267 9265 112 9269 9271
addS 112 0
law 9273
subst 9264 9266 232 9272 9274
refl 9261
law 9276
subst 9263 9261 232 9275 9277
subst 9260 9261 9053 9262 9278
refl 9257
law 9280
subst 9259 232 9053 9279 9281
* 1 629
= 8899 9283
= 8898 1
+ 64 8887
+ 9286 17
+ 8908 8912
+ 9288 1
+ 8908 8941
= 9289 9290
spec 9044 8887 9045
spec 9291 17 9292
= 8898 5985
= 8897 1
* 1 8951
* 5 25
+ 8908 59
= 9297 9298
spec 73 5 8297
spec 9299 8886 9300
= 8897 59
= 8880 1
= 8880 42
= 8755 8747
spec 66 112 1230
spec 9305 17 9306
refl 527
law 9308
subst 9304 433 8886 9307 9309
subst 9303 8960 8951 8969 9310
refl 530
law 9312
subst 9302 527 8951 9311 9313
subst 9295 9296 9286 9301 9314
refl 531
law 9316
subst 9294 530 9286 9315 9317
subst 9285 9287 9052 9293 9318
refl 532
law 9320
subst 9284 531 9052 9319 9321
subst 9050 9257 9054 9282 9322
subst 9050 9054 8906 9256 9323
refl 533
law 9325
subst 9049 532 8906 9324 9326
subst 8902 8907 8896 9048 9327
subst 8901 533 8896 9328 9326
+ 8890 8951
+ 8887 9330
+ 8885 9331
+ 64 9332
+ 17 9333
+ 17 8911
+ 8915 9335
+ 8912 9336
+ 8910 9337
+ 8908 9338
+ 112 9339
= 9340 1
+ 17 9332
+ 64 9342
+ 112 9338
+ 8908 9344
= 9345 8927
= 9344 1
+ 17 9331
+ 8885 9348
+ 112 9337
+ 8910 9350
= 9351 8934
= 9350 1
+ 17 9330
+ 8887 9354
+ 112 9336
+ 8912 9356
= 9357 8941
= 9356 1
+ 8890 8952
+ 112 9335
+ 8915 9361
= 9362 8948
refl 9360
law 9364
subst 9363 8952 8892 8959 9365
+ 112 8948
+ 8915 113
= 9367 9368
spec 8956 8890 8957
spec 9369 8951 9370
subst 9359 9360 8893 9366 9371
refl 9355
law 9373
subst 9358 9354 8893 9372 9374
+ 112 8941
+ 8912 113
= 9376 9377
spec 8956 8887 8957
spec 9378 9330 9379
subst 9353 9355 8894 9375 9380
refl 9349
law 9382
subst 9352 9348 8894 9381 9383
+ 112 8934
+ 8910 113
= 9385 9386
spec 8956 8885 8957
spec 9387 9331 9388
subst 9347 9349 8895 9384 9389
refl 9343
law 9391
subst 9346 9342 8895 9390 9392
+ 112 8927
+ 8908 113
= 9394 9395
spec 8956 64 8957
spec 9396 9332 9397
subst 9341 9343 8896 9393 9398
= 8882 113
= 8881 1
* 1 112
+ 1 9402
+ 51 9403
* 9404 8951
* 5 127
+ 5 9406
+ 51 9407
* 9408 9335
= 9409 1
+ 8885 9078
+ 64 9411
+ 8951 9412
+ 8910 9080
+ 8908 9414
+ 9335 9415
= 9416 1
+ 8890 8886
+ 8887 9418
+ 8885 9419
+ 64 9420
+ 5 9421
+ 8915 8911
+ 8912 9423
+ 8910 9424
+ 8908 9425
+ 17 9426
= 9427 1
+ 5 9420
+ 64 9429
+ 17 9425
+ 8908 9431
= 9432 8927
= 9431 1
+ 5 9419
+ 8885 9435
+ 17 9424
+ 8910 9437
= 9438 8934
= 9437 1
+ 5 9418
+ 8887 9441
+ 17 9423
+ 8912 9443
= 9444 8941
+ 17 8948
+ 8915 25
= 9446 9447
spec 8501 8890 8502
spec 9448 8886 9449
refl 9442
law 9451
subst 9445 9441 9330 9450 9452
+ 17 8941
+ 8912 25
= 9454 9455
spec 8501 8887 8502
spec 9456 9418 9457
subst 9440 9442 9331 9453 9458
refl 9436
law 9460
subst 9439 9435 9331 9459 9461
+ 17 8934
+ 8910 25
= 9463 9464
spec 8501 8885 8502
spec 9465 9419 9466
subst 9434 9436 9332 9462 9467
refl 9430
law 9469
subst 9433 9429 9332 9468 9470
+ 17 8927
+ 8908 25
= 9472 9473
spec 8501 64 8502
spec 9474 9420 9475
subst 9428 9430 9333 9471 9476
+ 8886 9412
+ 5 9478
+ 8911 9415
+ 17 9480
= 9481 25
= 9480 1
+ 8886 9411
+ 64 9484
+ 8911 9414
+ 8908 9486
= 9487 8927
= 9486 1
+ 8886 9078
+ 8885 9490
+ 8911 9080
+ 8910 9492
= 9493 8934
= 9492 1
+ 8886 8890
+ 8887 9496
+ 8911 8915
+ 8912 9498
= 9499 8941
spec 8967 8890 8968
refl 9497
law 9502
subst 9500 9496 9418 9501 9503
+ 8911 8941
+ 8912 8965
= 9505 9506
+ 8071 8
+ 8071 1
+ 5 9509
= 9508 9510
all 9511
spec 34 8886 1230
spec 9512 8887 9513
spec 9507 8890 9514
subst 9495 9497 9419 9504 9515
refl 9491
law 9517
subst 9494 9490 9419 9516 9518
+ 8911 8934
+ 8910 8965
= 9520 9521
spec 9512 8885 9513
spec 9522 9078 9523
subst 9489 9491 9420 9519 9524
refl 9485
law 9526
subst 9488 9484 9420 9525 9527
+ 8911 8927
+ 8908 8965
= 9529 9530
spec 9512 64 9513
spec 9531 9411 9532
subst 9483 9485 9421 9528 9533
refl 9479
law 9535
subst 9482 9478 9421 9534 9536
+ 9335 1
+ 17 8965
= 9538 9539
spec 8149 8886 8150
spec 9540 9412 9541
subst 9417 9479 9422 9537 9542
subst 9417 9422 9333 9477 9543
* 51 8951
* 9403 8951
+ 9545 9546
* 51 9335
* 9407 9335
+ 9548 9549
= 9550 1
+ 8951 9546
+ 9335 9549
= 9553 9538
= 9549 1
+ 8885 8890
+ 9286 9556
+ 8910 8915
+ 9288 9558
= 9559 1
+ 8887 9556
+ 64 9561
+ 8912 9558
+ 8908 9563
= 9564 8927
+ 8912 8934
+ 8910 8941
= 9566 9567
+ 9008 1
+ 5 9569
= 9011 9570
all 9571
spec 34 8887 1230
spec 9572 8885 9573
spec 9568 8890 9574
refl 9562
law 9576
subst 9565 9561 9411 9575 9577
spec 9291 9556 9292
subst 9560 9562 9412 9578 9579
* 9402 8951
+ 9296 9581
* 5 9335
* 9406 9335
+ 9583 9584
= 9585 1
+ 9286 9581
+ 9288 9584
= 9588 9289
= 9584 1
* 9402 5
* 9402 8886
+ 9591 9592
* 9406 17
* 9406 8911
+ 9594 9595
= 9596 1
+ 8885 9592
+ 8910 9595
= 9599 8934
= 9595 1
* 112 8886
* 1 9602
* 127 8911
* 5 9604
= 9605 59
= 9604 1
* 433 112
* 8879 127
= 9609 8747
refl 9608
law 9611
subst 9610 433 8886 9307 9612
= 1 9609
* 8879 1
* 127 325
= 9615 9616
all 8769
spec 86 112 1230
spec 9618 17 9619
spec 9617 112 9620
subst 9614 9608 9602 9621 9612
subst 9607 9608 9134 9613 9622
subst 9607 9134 8889 9148 9623
refl 9603
law 9625
subst 9606 9602 8889 9624 9626
* 9406 1
* 5 8755
= 9628 9629
spec 85 112 8752
spec 9630 8886 9631
subst 9601 9603 8890 9627 9632
refl 9598
law 9634
subst 9600 9592 8890 9633 9635
+ 1 9595
= 9596 9637
= 9594 1
* 1 148
* 5 146
= 9641 59
spec 9305 5 9306
refl 9640
law 9644
subst 9642 148 8884 9643 9645
spec 9630 5 9631
subst 9639 9640 8885 9646 9647
refl 9593
law 9649
subst 9638 9591 8885 9648 9650
subst 9597 9598 9556 9636 9651
* 9406 25
+ 9594 9628
= 9653 9654
* 17 244
* 9656 8
* 9656 5
* 9656 1
+ 9658 9659
= 9657 9660
all 9661
spec 74 9402 1230
spec 9662 5 9663
spec 9655 8886 9664
subst 9590 9593 9556 9652 9665
refl 9587
law 9667
subst 9589 9581 9556 9666 9668
+ 1 9584
= 9585 9670
refl 9582
law 9672
subst 9671 9296 9286 9301 9673
subst 9586 9587 9557 9669 9674
* 9407 1
+ 59 9628
= 9676 9677
spec 79 9402 8323
spec 9678 8951 9679
subst 9555 9582 9557 9675 9680
subst 9555 9557 9412 9580 9681
refl 9552
law 9683
subst 9554 9546 9412 9682 9684
+ 1 9549
= 9550 9686
= 9548 1
* 51 8886
+ 217 9689
* 51 8911
+ 1334 9691
= 9692 1
+ 5 9689
+ 17 9691
= 9695 25
spec 56 8886 1230
refl 9694
law 9698
subst 9696 9689 8886 9697 9699
+ 1 9691
= 9692 9701
spec 56 5 1230
refl 9690
law 9704
subst 9702 217 5 9703 9705
subst 9693 9694 8951 9700 9706
* 51 25
+ 1334 55
= 9708 9709
* 51 8
+ 217 55
= 9711 9712
all 9713
spec 74 51 1230
spec 9714 5 9715
spec 9710 8886 9716
subst 9688 9690 8951 9707 9717
refl 9547
law 9719
subst 9687 9545 8951 9718 9720
subst 9551 9552 9413 9685 9721
* 9408 1
+ 55 9676
= 9723 9724
spec 8414 9403 8415
spec 9725 8951 9726
subst 9410 9547 9413 9722 9727
subst 9410 9413 9333 9544 9728
* 9404 527
* 9408 8880
= 9731 9723
refl 9730
law 9733
subst 9732 527 8951 9311 9734
* 1 8880
= 8881 9736
= 733 1
+ 9403 51
+ 9407 51
= 9740 1
+ 51 9402
+ 1 9742
+ 5 216
+ 51 8
= 9744 9745
spec 34 1 1230
spec 33 51 9747
spec 9746 9402 9748
+ 9402 51
+ 1 9750
+ 9406 51
+ 5 9752
= 9753 8
+ 9406 1
+ 1 9406
= 9755 9756
spec 15 9402 1230
spec 9757 51 9758
refl 9751
law 9760
subst 9754 9750 9742 9759 9761
+ 9407 1
+ 5 9755
= 9763 9764
spec 22 9402 8192
spec 9765 51 9766
subst 9741 9751 9743 9762 9767
subst 9741 9743 9404 9749 9768
s 9403
= 1 9740
+ 9403 0
s 9772
+ 9407 0
s 9774
= 9775 193
add0 9403
law 9777
refl 9773
law 9779
subst 9776 9772 9403 9778 9780
addS 9403 0
law 9782
subst 9741 9773 9770 9781 9783
refl 9739
law 9785
subst 9771 9739 9770 9784 9786
= 733 193
= 636 1
* 9053 1
* 8392 5
= 9791 1
+ 55 325
+ 217 9109
= 9794 1
+ 1 325
+ 5 9109
= 9797 8
spec 9305 1 9306
refl 9796
law 9800
subst 9798 325 9402 9799 9801
+ 1 9109
= 9794 9803
refl 9793
law 9805
subst 9804 55 1 8814 9806
subst 9795 9796 9403 9802 9807
* 8392 1
+ 55 8755
= 9809 9810
spec 8414 112 8415
spec 9811 1 9812
subst 9792 9793 9403 9808 9813
= 636 64
refl 270
law 9816
subst 9815 232 9053 9279 9817
subst 9789 9790 9403 9814 9818
refl 526
law 9820
subst 9788 270 9403 9819 9821
subst 9738 9770 9739 9787 9822
subst 9738 9739 9404 9769 9823
refl 528
law 9825
subst 9737 526 9404 9824 9826
subst 9401 9730 9405 9735 9827
subst 9401 9405 9333 9729 9828
refl 529
law 9830
subst 9400 528 9333 9829 9831
subst 8883 9334 8896 9399 9832
subst 8883 8896 533 9329 9833
gen 9834
gen 9835
gen 9836
gen 9837
mp 538 8878 9838
intro 9839
imp 507 7606
all 9841
imp 9842 89
all 9843
imp 9844 89
imp 204 9845
all 9846
spec 9846 1 1230
spec 92 1 1230
mp 92 9848 9849
intro 9850
imp 373 7606
all 9852
imp 9853 89
all 9854
imp 9855 89
imp 463 9856
imp 9846 9857
all 9858
= 7 0
imp 9860 89
all 9861
imp 9862 89
imp 9863 516
all 9864
imp 9865 89
all 9866
imp 9867 89
imp 97 9868
ind 9846
* 1491 1
* 388 0
s 9872
= 9871 9873
imp 9874 89
all 9875
imp 9876 89
imp 9863 9877
all 9878
spec 9866 0 1230
spec 181 1 1230
imp 97 186
imp 6210 9882
= 233 17
imp 9884 89
all 9885
imp 9886 89
imp 108 6239
imp 9887 9888
all 9889
spec 125 193 1230
spec 9890 0 9891
spec 9883 1 9892
mp 9863 9893 1230
spec 97 1 1230
mp 97 9894 9895
mp 180 9881 9896
intro 9897
dne 9898
intro 9899
gen 9900
mp 9879 9880 9901
intro 9902
intro 9903
mp 9869 9870 9904
spec 6814 5 6815
mp 102 9906 6817
mp 463 9907 1230
mp 204 1230 9908
= 7 629
imp 9910 89
all 9911
imp 9912 89
* 1818 17
s 9914
= 7616 9915
imp 9916 89
all 9917
imp 9918 89
imp 9913 9919
all 9920
imp 9921 89
all 9922
imp 9923 89
* 468 5
= 9925 7827
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
= 113 112
imp 9932 89
all 9933
imp 9934 89
* 582 5
= 9936 7838
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 7599 9943
imp 7766 9944
imp 6318 9945
imp 6311 9946
imp 5877 6360
imp 316 9948
all 9949
* 752 5
s 7863
= 9951 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 463 9959
imp 6437 9960
imp 9950 9961
imp 6356 9962
all 9963
= 216 587
imp 9965 89
all 9966
imp 9967 89
= 59 757
imp 9969 89
all 9970
imp 9971 89
imp 448 9972
imp 316 9973
all 9974
* 785 5
* 2402 1
s 9977
= 9976 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 463 9985
imp 459 9986
imp 9975 9987
imp 9968 9988
all 9989
all 9990
spec 484 112 1230
spec 9991 17 9992
spec 9964 17 9993
spec 9947 5 9994
mp 444 9995 1230
mp 455 9996 1230
spec 92 17 1230
mp 9935 9997 9998
mp 807 9999 1230
= 7 631
imp 10001 89
all 10002
imp 10003 89
* 2565 17
s 10005
= 7986 10006
imp 10007 89
all 10008
imp 10009 89
imp 10004 10010
all 10011
imp 10012 89
all 10013
imp 10014 89
= 7 996
imp 10016 89
all 10017
imp 10018 89
* 6576 1
* 2624 17
s 10021
= 10020 10022
imp 10023 89
all 10024
imp 10025 89
imp 10019 10026
all 10027
imp 10028 89
all 10029
imp 10030 89
* 127 10006
+ 10032 17
* 2565 10033
s 10034
= 7986 10035
imp 10036 89
all 10037
imp 10038 89
imp 10004 10039
all 10040
* 17 7827
+ 10042 1
spec 10029 10043 1230
* 785 1
= 10045 5
imp 10046 89
all 10047
imp 10048 89
s 8063
* 7665 10050
* 112 10050
+ 10052 5
* 1818 10053
s 10054
= 1 10035
* 2565 1
s 10057
* 127 10058
+ 10059 1
* 2565 10060
s 10061
* 7956 10058
= 10062 10063
* 2624 1
s 10065
* 5 10066
+ 10067 1
* 2624 10068
s 10069
* 2624 5
s 10071
* 10072 10066
= 10070 10073
all 10074
spec 495 1818 1230
spec 10075 112 10076
spec 10064 5 10077
refl 10055
law 10079
subst 10056 10055 10051 10078 10080
= 1 127
imp 10082 89
* 7956 10006
= 7986 10084
imp 10085 89
all 10086
imp 10087 89
* 2624 244
s 10089
= 10045 10090
imp 10091 89
all 10092
imp 10093 89
* 10090 5
= 10045 10095
imp 10096 89
all 10097
imp 10098 89
imp 10094 10099
= 7908 17
imp 10101 89
all 10102
imp 10103 89
= 7908 69
imp 10105 89
all 10106
imp 10107 89
imp 10104 10108
all 10109
* 193 271
s 10111
spec 336 10112 1230
spec 10110 7665 10113
spec 10100 10050 10114
= 7 244
imp 10116 89
all 10117
imp 10118 89
= 10020 10090
imp 10120 89
all 10121
imp 10122 89
imp 7983 10123
spec 10124 1 1230
spec 209 127 7554
spec 339 1 1230
spec 338 127 10127
mp 10004 10128 1230
mp 5755 10126 10129
mp 10083 10130 1230
mp 10119 10125 10131
mp 7990 10115 10132
mp 10088 1230 10133
intro 10134
* 2624 112
s 10136
* 10090 10137
= 10020 10138
imp 10139 89
all 10140
imp 10141 89
subst 280 1 127 1230 2066
* 996 757
s 10144
* 10145 1
= 10146 5
imp 10147 89
all 10148
imp 10149 89
* 10050 7665
= 1 10084
* 7956 1
* 1 7956
= 10153 10154
spec 66 7665 1230
spec 10155 10050 10156
refl 10051
law 10158
subst 10152 10051 10151 10157 10159
* 5626 1
= 10161 10006
imp 10162 89
all 10163
imp 10164 89
= 10146 10137
imp 10166 89
all 10167
imp 10168 89
* 10137 5
= 10146 10170
imp 10171 89
all 10172
imp 10173 89
imp 10169 10174
* 1257 790
s 10176
* 10177 1
= 10178 17
imp 10179 89
all 10180
imp 10181 89
= 10178 69
imp 10183 89
all 10184
imp 10185 89
imp 10182 10186
all 10187
spec 336 5597 1230
spec 10188 10050 10189
spec 10175 7665 10190
* 5597 17
= 10192 10050
spec 10163 17 1230
mp 10193 10194 1230
intro 10195
mp 10165 10191 10196
subst 10150 10151 10051 10160 10197
subst 10142 127 1 10143 10198
mp 10088 1230 10199
intro 10200
mp 10083 10135 10201
intro 10202
dne 10203
subst 10049 10051 10055 10081 10204
intro 10205
gen 10206
mp 10041 10044 10207
intro 10208
mp 10031 1230 10209
intro 10210
gen 10211
mp 9928 1230 10212
intro 10213
dne 10214
mp 10015 1230 10215
intro 10216
gen 10217
mp 9931 10000 10218
intro 10219
dne 10220
mp 9924 1230 10221
intro 10222
gen 10223
mp 9844 9909 10224
intro 10225
dne 10226
intro 10227
intro 10228
gen 10229
mp 9859 9905 10230
mp 9847 9851 10231
intro 10232
intro 10233
gen 10234
gen 10235
mp 525 9840 10236
intro 10237
s 148
* 17 10239
+ 10240 5
* 112 10241
s 10242
= 10243 1
* 17 17
* 5 10245
* 1 10246
* 1 17
+ 10248 8908
+ 10247 10249
+ 51 10250
s 433
* 10252 10239
= 1 10253
= 10253 1
+ 51 8908
+ 51 10248
* 10256 10257
+ 51 8886
+ 51 8884
* 10259 10260
= 10261 1
+ 10247 8908
+ 10257 10263
* 5 8889
+ 10265 8886
+ 10260 10266
= 10267 1
+ 10248 10263
+ 51 10269
+ 8884 10266
+ 51 10271
= 10272 216
+ 10265 1
+ 8884 10274
+ 8884 1
+ 10265 10276
= 10275 10277
+ 8909 8
+ 8909 1
+ 5 10280
= 10279 10281
all 10282
spec 34 10248 1230
spec 10283 10247 10284
spec 10278 8908 10285
refl 10270
law 10287
subst 10273 10269 10250 10286 10288
+ 10260 1
+ 51 10276
= 10290 10291
+ 8410 1
= 10293 9745
all 10294
spec 23 51 1230
spec 10295 10248 10296
spec 10292 10263 10297
subst 10268 10270 10251 10289 10298
* 51 10257
* 8908 10257
+ 10300 10301
* 51 10260
* 8886 10260
+ 10303 10304
= 10305 1
+ 10257 10301
+ 10260 10304
= 10308 10290
= 10304 1
+ 8908 10247
+ 8886 1
+ 1 8886
= 10312 10313
spec 15 8908 1230
spec 10314 10247 10315
* 8908 10248
+ 9206 10317
* 8886 51
* 8886 8884
+ 10319 10320
= 10321 1
+ 8908 10317
+ 8886 10320
= 10324 10312
= 10320 1
* 1 10245
* 5 10327
* 5 8888
* 17 10329
= 10330 1
* 64 10245
spec 9215 10245 9216
* 59 10245
* 69 8888
* 1 8888
= 10335 10336
= 70 10248
spec 66 5 1230
spec 10338 1 10339
refl 10334
law 10341
subst 10337 59 64 10340 10342
= 1 10335
* 148 1
* 112 59
= 10345 10346
all 10347
spec 86 5 1230
spec 10348 1 10349
spec 84 10245 10350
subst 10344 10334 10328 10351 10342
subst 10331 10334 10332 10343 10352
subst 10331 10332 10247 10333 10353
* 17 10248
* 5 10355
* 112 8884
* 17 10357
= 10358 70
= 10357 1
* 10248 17
* 8884 1
* 5 325
= 10362 10363
spec 85 17 8752
spec 10364 17 10365
* 70 17
* 148 112
= 10368 9402
= 325 9402
spec 66 17 1230
spec 10370 1 10371
refl 10367
law 10373
subst 10369 70 10248 10372 10374
= 1 10368
spec 9145 1 9146
spec 10347 17 10377
subst 10376 10367 10355 10378 10374
subst 10360 10367 10361 10375 10379
subst 10360 10361 10327 10366 10380
refl 10356
law 10382
subst 10359 10355 10327 10381 10383
* 17 325
= 9233 10385
spec 10348 17 10349
spec 10386 10248 10387
subst 10326 10356 10328 10384 10388
subst 10326 10328 10247 10354 10389
refl 10323
law 10391
subst 10325 10317 10247 10390 10392
+ 1 10320
= 10321 10394
spec 53 8908 1230
refl 10318
law 10397
subst 10395 9206 8908 10396 10398
subst 10322 10323 10311 10393 10399
* 8886 216
+ 10319 9233
= 10401 10402
* 8911 8
* 8911 5
+ 10405 9139
= 10404 10406
all 10407
spec 74 8908 1230
spec 10408 51 10409
spec 10403 10248 10410
subst 10310 10318 10311 10400 10411
subst 10310 10311 10263 10316 10412
refl 10307
law 10414
subst 10309 10301 10263 10413 10415
+ 1 10304
= 10305 10417
= 10303 1
* 51 51
* 51 10248
+ 10420 10421
* 51 8884
+ 10420 10423
= 10424 1
+ 51 10421
+ 51 10423
= 10427 216
spec 56 10248 1230
refl 10426
law 10430
subst 10428 10421 10248 10429 10431
+ 1 10423
= 10424 10433
spec 56 51 1230
refl 10422
law 10436
subst 10434 10420 51 10435 10437
subst 10425 10426 10257 10432 10438
* 51 216
+ 10420 55
= 10440 10441
spec 9714 51 9715
spec 10442 10248 10443
subst 10419 10422 10257 10439 10444
refl 10302
law 10446
subst 10418 10300 10257 10445 10447
subst 10306 10307 10264 10416 10448
* 10259 1
+ 55 9233
= 10450 10451
spec 8414 8908 8415
spec 10452 10257 10453
subst 10262 10302 10264 10449 10454
subst 10262 10264 10251 10299 10455
* 10256 486
* 10259 10239
= 10458 10450
= 10239 1
+ 10248 51
+ 1 8884
= 10276 10462
spec 15 10248 1230
spec 10463 51 10464
s 10248
+ 8884 51
= 1 10467
= 10467 1
+ 10248 0
s 10470
+ 8884 0
s 10472
= 10473 193
add0 10248
law 10475
refl 10471
law 10477
subst 10474 10470 10248 10476 10478
addS 10248 0
law 10480
subst 10469 10471 10466 10479 10481
refl 10461
law 10483
subst 10468 10461 10466 10482 10484
= 10239 193
refl 486
law 10487
subst 10486 70 10248 10372 10488
subst 10460 10466 10461 10485 10489
subst 10460 10461 10257 10465 10490
refl 10457
law 10492
subst 10459 486 10257 10491 10493
* 1 10239
= 10253 10495
= 10252 1
+ 8908 51
spec 10314 51 10315
s 8908
+ 8886 51
= 1 10501
= 10501 1
+ 8908 0
s 10504
+ 8886 0
s 10506
= 10507 193
add0 8908
law 10509
refl 10505
law 10511
subst 10508 10504 8908 10510 10512
addS 8908 0
law 10514
subst 10503 10505 10500 10513 10515
refl 10498
law 10517
subst 10502 10498 10500 10516 10518
= 10252 193
spec 10370 5 10371
refl 491
law 10522
subst 10520 69 8908 10521 10523
subst 10497 10500 10498 10519 10524
subst 10497 10498 10256 10499 10525
refl 492
law 10527
subst 10496 491 10256 10526 10528
subst 10255 10457 10258 10494 10529
subst 10255 10258 10251 10456 10530
subst 10254 492 10251 10531 10528
+ 10250 51
+ 8884 8886
+ 10265 10534
+ 10535 51
= 10536 1
+ 51 10249
+ 10247 10538
+ 10265 216
+ 51 10274
= 10540 10541
* 17 8914
+ 10543 8
+ 10543 1
+ 5 10545
= 10544 10546
all 10547
spec 34 10247 1230
spec 10548 51 10549
spec 10542 10249 10550
+ 10249 51
+ 10247 10552
+ 10534 51
+ 10265 10554
= 10555 10274
= 10554 1
+ 10248 10256
+ 8884 216
= 10559 10291
spec 10283 51 10284
spec 10560 8908 10561
+ 10248 10498
+ 8884 10501
= 10564 10276
refl 10563
law 10566
subst 10565 10498 10256 10499 10567
+ 10534 1
+ 8884 10312
= 10569 10570
+ 8909 5
+ 10572 1
= 10573 10279
all 10574
spec 23 10248 1230
spec 10575 8908 10576
spec 10571 51 10577
subst 10557 10563 10558 10568 10578
subst 10557 10558 10538 10562 10579
refl 10553
law 10581
subst 10556 10552 10538 10580 10582
+ 10535 1
+ 10265 10569
= 10584 10585
+ 10543 5
+ 10587 1
= 10588 10544
all 10589
spec 23 10247 1230
spec 10590 10249 10591
spec 10586 51 10592
subst 10537 10553 10539 10583 10593
subst 10537 10539 10251 10551 10594
s 10250
= 1 10536
+ 10250 0
s 10598
+ 10535 0
s 10600
= 10601 193
add0 10250
law 10603
refl 10599
law 10605
subst 10602 10598 10250 10604 10606
addS 10250 0
law 10608
subst 10537 10599 10596 10607 10609
refl 10533
law 10611
subst 10597 10533 10596 10610 10612
= 10243 193
= 10242 1
* 1 8908
+ 10616 5
+ 1 10617
* 17 10618
* 5 8886
+ 10620 17
+ 5 10621
* 112 10622
= 10623 1
* 17 10617
+ 70 10625
* 112 10621
+ 148 10627
= 10628 1
+ 10248 10625
+ 8884 10627
= 10631 10276
= 10627 1
* 17 10616
+ 10634 69
* 112 10620
+ 10636 433
= 10637 1
+ 10247 69
+ 10265 433
= 10640 10274
refl 10639
law 10642
subst 10641 69 8908 10521 10643
+ 1 433
= 10637 10645
= 10636 1
* 17 8908
* 1 10648
* 5 9602
= 10650 59
= 9602 1
* 8908 17
spec 10386 17 10387
* 69 17
= 9608 9402
refl 10655
law 10657
subst 10656 69 8908 10521 10658
= 1 9608
* 433 1
* 112 70
= 10661 10662
spec 9145 5 9146
spec 10663 17 10664
subst 10660 10655 10648 10665 10658
subst 10652 10655 10653 10659 10666
subst 10652 10653 10246 10654 10667
refl 10649
law 10669
subst 10651 10648 10246 10668 10670
* 10248 8908
spec 10364 8908 10365
* 70 8908
* 148 8886
= 10675 8887
refl 10674
law 10677
subst 10676 70 10248 10372 10678
= 1 10675
spec 10347 8908 10377
subst 10680 10674 10634 10681 10678
subst 10647 10674 10672 10679 10682
subst 10647 10672 10649 10673 10683
subst 10647 10649 10247 10671 10684
refl 10635
law 10686
subst 10646 10634 10247 10685 10687
subst 10638 10639 10263 10644 10688
+ 10620 1
* 112 10690
+ 10636 325
= 10691 10692
spec 9112 10616 9113
spec 10693 5 10694
subst 10633 10635 10263 10689 10695
refl 10630
law 10697
subst 10632 10625 10263 10696 10698
+ 1 10627
= 10628 10700
refl 10626
law 10702
subst 10701 70 10248 10372 10703
subst 10629 10630 10269 10699 10704
spec 9112 1 9113
spec 8259 10617 10706
subst 10624 10626 10269 10705 10707
subst 10624 10269 10250 10286 10708
= 10242 325
= 10241 1
+ 10617 1
+ 10621 5
= 10713 1
+ 10616 13
+ 10620 8
+ 5 10690
= 10716 10717
* 17 8911
+ 10719 8
+ 10719 1
+ 5 10721
= 10720 10722
all 10723
spec 34 10616 1230
spec 10724 1 10725
spec 10718 5 10726
+ 10616 8
+ 10620 18
= 10729 10690
refl 10728
law 10731
subst 10730 8 13 8459 10732
+ 10621 1
+ 10620 25
= 10734 10735
+ 10719 5
+ 10737 1
= 10738 10720
all 10739
spec 23 10616 1230
spec 10740 5 10741
spec 10736 1 10742
subst 10714 10728 10715 10733 10743
subst 10714 10715 10618 10727 10744
= 10241 13
= 10240 1
* 5 10257
* 17 10260
= 10749 1
+ 5 10616
spec 7577 10616 7578
* 5 10248
+ 8243 10753
* 17 8884
+ 8246 10755
= 10756 1
+ 5 10753
+ 17 10755
= 10759 25
= 10755 1
* 64 17
spec 9215 17 9216
* 59 17
* 69 112
= 10765 9402
refl 10764
law 10767
subst 10766 59 64 10340 10768
= 1 10765
spec 84 17 10350
subst 10770 10764 10753 10771 10768
subst 10761 10764 10762 10769 10772
subst 10761 10762 10616 10763 10773
refl 10758
law 10775
subst 10760 10753 10616 10774 10776
+ 1 10755
= 10756 10778
refl 10754
law 10780
subst 10779 8243 5 8269 10781
subst 10757 10758 10751 10777 10782
spec 8276 10248 8277
subst 10750 10754 10751 10783 10784
subst 10750 10751 10617 10752 10785
= 10240 70
refl 487
law 10788
subst 10787 486 10257 10491 10789
subst 10747 10748 10617 10786 10790
refl 488
law 10792
subst 10746 487 10617 10791 10793
subst 10711 10712 10618 10745 10794
refl 489
law 10796
subst 10710 488 10618 10795 10797
subst 10615 10619 10250 10709 10798
refl 490
law 10800
subst 10614 489 10250 10799 10801
subst 10244 10596 10533 10613 10802
subst 10244 10533 10251 10595 10803
subst 10244 10251 492 10532 10804
gen 10805
gen 10806
gen 10807
mp 496 10238 10808
intro 10809
* 1952 5
* 5597 1
s 10812
= 10811 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
= 58 244
imp 10821 89
all 10822
spec 6317 193 1230
spec 307 1 1230
mp 307 10824 10825
= 113 127
imp 10827 89
all 10828
imp 10829 89
imp 703 186
imp 6172 10831
spec 9890 17 9891
spec 10832 112 10833
+ 193 5
= 10835 17
spec 505 5 1230
+ 6 17
= 10838 1
+ 51 13
+ 168 5
= 1 10841
= 10841 1
+ 51 17
+ 10844 5
= 10845 1
+ 51 18
= 10847 216
refl 9745
law 10849
subst 10848 8 13 8459 10850
+ 10844 1
+ 51 25
= 10852 10853
spec 10295 5 10296
spec 10854 1 10855
subst 10846 9745 10840 10851 10856
= 10841 13
= 168 1
+ 5 51
spec 7577 51 7578
+ 17 51
= 1 10862
= 10862 1
+ 5 0
s 10865
+ 17 0
s 10867
= 10868 193
add0 5
law 10870
refl 10866
law 10872
subst 10869 10865 5 10871 10873
addS 5 0
law 10875
subst 10864 10866 6 10874 10876
refl 10860
law 10878
subst 10863 10860 6 10877 10879
subst 10859 10860 8410 10861 10880
refl 7
law 10882
subst 10858 6 8410 10881 10883
subst 10843 10293 10840 10857 10884
subst 10842 7 10840 10885 10883
+ 216 5
spec 10295 1 10296
spec 10294 5 10888
= 10838 42
= 6 1
+ 1 51
spec 15 1 1230
spec 14 51 10893
= 1 10860
= 10860 1
s 4710
= 10866 193
add0 1
law 10899
refl 10897
law 10901
subst 10898 4710 1 10900 10902
addS 1 0
law 10904
subst 10896 10897 193 10903 10905
refl 10892
law 10907
subst 10895 10892 193 10906 10908
subst 10891 10892 216 10894 10909
refl 10835
law 10911
subst 10890 193 216 10910 10912
subst 10839 10887 10840 10889 10913
subst 10839 10840 7 10886 10914
subst 10839 7 17 1230 10915
mp 10836 10837 10916
intro 10917
mp 507 10834 10918
mp 10830 10919 1230
mp 7599 10826 10920
* 2466 5
s 10161
= 10922 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
* 1952 1
* 1951 1951
* 1951 10932
s 10933
= 10931 10934
imp 10935 89
all 10936
= 216 1951
imp 10938 89
all 10939
imp 10940 89
spec 431 464 1230
= 216 636
imp 10943 89
all 10944
imp 10945 89
imp 316 10946
imp 7774 10947
spec 323 168 1230
spec 10948 244 10949
mp 7770 10950 7805
mp 6356 10951 1230
mp 10941 10942 10952
* 2748 5
s 10146
= 10954 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
* 629 17
* 629 2465
* 10963 10964
+ 10965 5
* 2466 10966
= 10967 10923
imp 10968 89
all 10969
imp 10970 89
* 232 5
* 232 1951
* 10972 10973
+ 10974 1
spec 10960 10975 1230
* 1952 10975
* 5597 10974
s 10978
= 10977 10979
spec 10969 10974 1230
= 10967 1
* 1952 10974
+ 10983 10931
* 2466 10965
+ 10985 10922
= 10986 1
+ 10983 10934
* 2465 2465
* 2465 10989
s 10990
+ 10985 10991
= 10992 1
* 581 10974
s 10994
+ 10983 10995
* 1855 10965
s 10997
+ 10985 10998
= 10999 1
+ 1952 581
* 11001 10974
s 11002
+ 2466 1855
* 11004 10965
s 11005
* 1 10965
s 11007
= 11006 11008
= 1 5626
= 5626 1
+ 232 168
* 11012 271
s 11013
+ 629 232
* 11015 587
s 11016
= 11017 1
+ 1951 581
s 11019
= 1 11004
+ 2466 1
+ 2465 1
s 11023
= 11022 11024
spec 11 1951 1230
spec 11025 581 11026
refl 11001
law 11028
subst 11021 11001 11020 11027 11029
= 11017 193
* 11015 1
+ 639 270
= 11032 11033
+ 631 5
* 11035 1
+ 1723 59
= 11036 11037
all 11038
spec 80 232 1230
spec 11039 168 11040
spec 11034 271 11041
refl 11014
law 11043
subst 11031 11013 11019 11042 11044
subst 11018 11020 11001 11030 11045
* 1 587
s 11047
= 5626 11048
+ 232 17
s 11050
= 1 11015
addS 232 17
law 11053
refl 11012
law 11055
subst 11052 11012 11051 11054 11056
= 631 193
+ 629 112
= 1 11059
refl 11050
law 11061
subst 11060 11050 127 1230 11062
refl 629
law 11064
subst 11058 127 11050 11063 11065
subst 8422 11051 11012 11057 11066
refl 5597
law 11068
subst 11049 629 11012 11067 11069
subst 11011 11014 11001 11046 11070
subst 11010 5597 11001 11071 11069
refl 11003
law 11073
subst 11009 11001 5597 11072 11074
+ 10983 10994
s 11076
+ 10985 10997
s 11078
= 11079 193
= 1 11005
* 11004 1
* 2466 1
* 1855 1
+ 11083 11084
= 11082 11085
+ 2748 5
* 11087 1
* 2748 1
+ 11089 59
= 11088 11090
all 11091
spec 80 1952 1230
spec 11092 581 11093
spec 11086 10974 11094
refl 11002
law 11096
subst 11081 11002 11076 11095 11097
refl 11077
law 11099
subst 11080 11076 11002 11098 11100
addS 10983 10994
law 11102
subst 11000 11077 11003 11101 11103
subst 11000 11003 10979 11075 11104
+ 10985 193
= 10992 11106
= 1 10997
= 10997 1
* 168 10972
* 271 10973
* 11110 11111
* 587 10964
* 1 11113
= 11114 10990
* 232 10963
= 1 11116
= 11116 1
* 168 5
* 232 11119
* 232 17
* 629 11121
= 11122 639
refl 11120
law 11124
subst 11123 11119 271 1230 11125
+ 10620 8884
+ 8908 11127
+ 5 11128
= 1 11122
= 11122 1
+ 5 8908
* 9053 11132
* 8392 8891
= 11134 1
+ 11132 11127
+ 8891 1
+ 17 10312
= 11137 11138
spec 8149 8908 8150
spec 11139 11127 11140
* 51 11132
* 112 11132
+ 11142 11143
* 51 8891
* 127 8891
+ 11145 11146
= 11147 1
+ 11132 11143
+ 8891 11146
= 11150 11137
= 11146 1
+ 8884 10620
+ 1 8909
= 10280 11154
spec 15 8884 1230
spec 11155 10620 11156
* 112 8908
+ 148 11158
* 127 8886
+ 146 11160
= 11161 1
+ 8884 11158
+ 8909 11160
= 11164 10280
= 11160 1
* 5 433
* 17 8879
= 11168 70
refl 11167
law 11170
subst 11169 433 8886 9307 11171
* 8884 17
* 8909 1
* 17 8755
= 11174 11175
spec 10348 112 10349
spec 11176 17 11177
* 148 17
* 146 112
= 11180 9402
refl 11179
law 11182
subst 11181 148 8884 9643 11183
= 1 11180
* 146 1
* 127 70
= 11186 11187
spec 9618 5 9619
spec 11188 17 11189
subst 11185 11179 11158 11190 11183
subst 11166 11179 11173 11184 11191
subst 11166 11173 11167 11178 11192
subst 11166 11167 10620 11172 11193
refl 11163
law 11195
subst 11165 11158 10620 11194 11196
+ 1 11160
= 11161 11198
refl 11159
law 11200
subst 11199 148 8884 9643 11201
subst 11162 11163 11153 11197 11202
* 127 25
+ 146 8755
= 11204 11205
* 244 8
+ 8757 8407
= 11207 11208
all 11209
spec 74 112 1230
spec 11210 5 11211
spec 11206 8908 11212
subst 11152 11159 11153 11203 11213
subst 11152 11153 11127 11157 11214
refl 11149
law 11216
subst 11151 11143 11127 11215 11217
+ 1 11146
= 11147 11219
= 11145 1
* 51 8908
+ 217 11222
+ 1334 9689
= 11224 1
+ 5 11222
+ 17 9689
= 11227 25
spec 56 8908 1230
refl 11226
law 11230
subst 11228 11222 8908 11229 11231
+ 1 9689
= 11224 11233
refl 11223
law 11235
subst 11234 217 5 9703 11236
subst 11225 11226 11132 11232 11237
spec 9710 8908 9716
subst 11221 11223 11132 11238 11239
refl 11144
law 11241
subst 11220 11142 11132 11240 11242
subst 11148 11149 11136 11218 11243
spec 9811 11132 9812
subst 11135 11144 11136 11244 11245
subst 11135 11136 11129 11141 11246
* 9053 11119
* 8392 11121
= 11249 9809
= 11121 1
* 10844 5
* 9053 17
= 11253 1
+ 217 69
+ 1334 433
= 11256 1
+ 5 69
+ 17 433
= 11259 25
refl 11258
law 11261
subst 11260 69 8908 10521 11262
= 11256 10645
refl 11255
law 11265
subst 11264 217 5 9703 11266
subst 11257 11258 11132 11263 11267
= 9790 9793
spec 8414 17 8415
spec 11269 5 11270
subst 11254 11255 11132 11268 11271
= 11121 10248
= 232 1
spec 5986 51 5987
= 1 9261
= 9261 1
= 9266 193
add0 17
law 11279
refl 10868
law 11281
subst 11278 10867 17 11280 11282
addS 17 0
law 11284
subst 11277 10868 168 11283 11285
refl 10862
law 11287
subst 11276 10862 168 11286 11288
subst 11274 10862 10844 11275 11289
refl 11119
law 11291
subst 11273 168 10844 11290 11292
subst 11251 11252 11132 11272 11293
refl 11248
law 11295
subst 11250 11119 11132 11294 11296
* 1 11121
= 11122 11298
subst 11299 232 9053 9279 11125
subst 11131 11248 11133 11297 11300
subst 11131 11133 11129 11247 11301
subst 11130 11120 11129 11302 11125
+ 5 8884
* 10844 11304
+ 17 8909
* 9053 11306
= 11307 1
+ 8908 10620
+ 11304 11309
+ 8886 10719
+ 11306 11311
= 11312 1
+ 8884 11309
+ 5 11314
+ 8909 11311
+ 17 11316
= 11317 25
= 11316 1
+ 8908 11153
+ 8909 10719
+ 8886 11321
= 11322 10312
refl 11320
law 11324
subst 11323 11153 11127 11157 11325
+ 8909 10312
+ 8886 10280
= 11327 11328
+ 9024 8
+ 9024 1
+ 5 11331
= 11330 11332
all 11333
spec 34 8884 1230
spec 11334 8908 11335
spec 11329 10620 11336
subst 11319 11320 11128 11326 11337
refl 11315
law 11339
subst 11318 11314 11128 11338 11340
+ 11306 1
+ 17 10280
= 11342 11343
spec 8149 8884 8150
spec 11344 11309 11345
subst 11313 11315 11129 11341 11346
* 51 11304
* 17 11304
+ 11348 11349
* 51 11306
* 112 11306
+ 11351 11352
= 11353 1
+ 11304 11349
+ 11306 11352
= 11356 11342
= 11352 1
+ 69 10755
* 112 8909
+ 433 11360
= 11361 1
+ 8908 10755
+ 8886 11360
= 11364 10312
= 11360 1
* 8908 112
spec 10386 112 10387
* 433 127
= 11369 8747
refl 10765
law 11371
subst 11370 69 8908 10521 11372
= 1 11369
spec 10663 112 10664
subst 11374 10765 10755 11375 11372
subst 11366 10765 11367 11373 11376
subst 11366 11367 10620 11368 11377
refl 11363
law 11379
subst 11365 10755 10620 11378 11380
+ 1 11360
= 11361 11382
refl 11359
law 11384
subst 11383 69 8908 10521 11385
subst 11362 11363 11309 11381 11386
* 112 25
+ 433 325
= 11388 11389
spec 9112 5 9113
spec 11390 8884 11391
subst 11358 11359 11309 11387 11392
refl 11355
law 11394
subst 11357 11349 11309 11393 11395
+ 1 11352
= 11353 11397
= 11351 1
+ 217 10423
* 51 8909
+ 1334 11401
= 11402 1
+ 5 10423
+ 17 11401
= 11405 25
spec 56 8884 1230
refl 11404
law 11408
subst 11406 10423 8884 11407 11409
+ 1 11401
= 11402 11411
refl 11400
law 11413
subst 11412 217 5 9703 11414
subst 11403 11404 11304 11410 11415
spec 9710 8884 9716
subst 11399 11400 11304 11416 11417
refl 11350
law 11419
subst 11398 11348 11304 11418 11420
subst 11354 11355 11310 11396 11421
spec 11269 11304 11270
subst 11308 11350 11310 11422 11423
subst 11308 11310 11129 11347 11424
* 10844 10972
* 9053 10963
= 11427 9790
= 10963 1
* 9053 5
* 8392 17
= 11431 1
+ 217 148
+ 1334 146
= 11434 1
+ 5 148
+ 17 146
= 11437 25
refl 11436
law 11439
subst 11438 148 8884 9643 11440
+ 1 146
= 11434 11442
refl 11433
law 11444
subst 11443 217 5 9703 11445
subst 11435 11436 11304 11441 11446
spec 9811 5 9812
subst 11432 11433 11304 11447 11448
= 10963 10248
refl 10972
law 11451
subst 11450 232 9053 9279 11452
subst 11429 11430 11304 11449 11453
refl 11426
law 11455
subst 11428 10972 11304 11454 11456
* 1 10963
= 11116 11458
refl 11110
law 11460
subst 11459 168 10844 11290 11461
subst 11118 11426 11305 11457 11462
subst 11118 11305 11129 11425 11463
subst 11118 11129 11120 11303 11464
subst 11118 11120 1951 11126 11465
subst 11117 11110 1951 11466 11461
* 2465 1
= 11468 10990
= 1 11113
= 11113 1
* 271 232
* 11472 1951
* 587 629
* 11474 2465
* 1 2465
= 11475 11476
* 587 1
= 11478 11047
spec 66 271 1230
spec 11479 232 11480
refl 11473
law 11482
subst 11477 11472 1951 11481 11483
= 1 11475
* 11474 1
* 587 639
= 11486 11487
* 757 5
* 11489 1
* 757 59
= 11490 11491
all 11492
spec 86 271 1230
spec 11493 232 11494
spec 11488 1951 11495
subst 11485 11473 11111 11496 11483
subst 11471 11473 10932 11484 11497
refl 11111
law 11499
subst 11470 11111 10932 11498 11500
refl 10933
law 11502
subst 11469 10932 11111 11501 11503
subst 11115 1951 11110 11467 11504
* 10963 1
* 1855 11506
* 11116 11478
= 11507 11508
* 5581 59
* 757 1
* 636 11511
= 11510 11512
all 11513
* 7024 59
* 825 70
= 11515 11516
all 11517
all 11518
spec 439 168 1230
spec 11519 271 11520
spec 11514 10972 11521
spec 11509 10973 11522
subst 11109 11112 10933 11505 11523
refl 10994
law 11525
subst 11108 10994 10933 11524 11526
refl 10988
law 11528
subst 11107 10933 10994 11527 11529
subst 10993 10996 10979 11105 11530
+ 10985 1
= 10986 11532
refl 10984
law 11534
subst 11533 10931 10934 1230 11535
subst 10987 10988 10979 11531 11536
+ 10965 1
* 2466 11538
+ 10985 11083
= 11539 11540
* 2748 8
+ 10954 11089
= 11542 11543
all 11544
spec 74 1952 1230
spec 11545 10974 11546
spec 11541 1 11547
subst 10982 10984 10979 11537 11548
mp 10980 10981 11549
intro 11550
mp 10971 10976 11551
intro 11552
mp 10962 1230 11553
intro 11554
gen 11555
mp 10937 10953 11556
intro 11557
dne 11558
mp 10930 1230 11559
intro 11560
gen 11561
mp 10823 10921 11562
intro 11563
dne 11564
mp 10820 1230 11565
intro 11566
gen 11567
mp 462 1230 11568
intro 11569
dne 11570
intro 11571
intro 11572
intro 11573
intro 11574
gen 11575
gen 11576
gen 11577
gen 11578
mp 485 10810 11579
intro 11580
* 8879 69
= 11582 1
* 112 83
* 112 69
* 127 11585
= 11586 1
* 112 9214
* 146 148
= 1 11589
spec 11188 70 11189
refl 435
law 11592
subst 11590 435 11588 11591 11593
= 11586 8755
= 11585 1
* 17 148
= 1 11597
= 11597 1
= 11597 70
refl 9214
law 11601
subst 11600 70 10248 10372 11602
subst 11599 10753 10616 10774 11603
subst 11598 9214 10616 11604 11602
* 17 64
= 11158 1
* 1 69
= 11167 59
refl 11608
law 11610
subst 11609 69 8908 10521 11611
* 10248 5
spec 10364 5 10365
* 70 5
= 11179 10248
refl 11615
law 11617
subst 11616 70 10248 10372 11618
= 1 11179
spec 10347 5 10377
subst 11620 11615 11606 11621 11618
subst 11607 11615 11613 11619 11622
subst 11607 11613 11608 11614 11623
subst 11607 11608 10616 11612 11624
= 11585 325
refl 83
law 11627
subst 11626 59 64 10340 11628
subst 11596 11606 10616 11625 11629
subst 11596 10616 9214 11605 11630
refl 11584
law 11632
subst 11595 83 9214 11631 11633
subst 11587 11588 435 11594 11634
spec 9617 59 9620
subst 11583 11584 435 11635 11636
gen 11637
gen 11638
gen 11639
gen 11640
mp 440 11581 11641
intro 11642
spec 422 1 1230
mp 316 11644 1230
* 17 10245
s 11646
= 3229 11647
imp 11648 89
all 11649
imp 11650 89
s 59
* 6 11652
= 11653 426
spec 11649 11652 1230
s 64
* 193 11656
* 1 1
* 1 11658
s 11659
= 11657 11660
subst 2903 5 193 1230 6591
* 6 5
s 11663
* 4328 11664
= 11665 1
+ 11658 11659
+ 11658 11667
+ 11658 11668
+ 1 11669
+ 1 11670
+ 1 11671
+ 51 11672
+ 51 11673
* 193 193
* 193 11675
s 11676
* 6 6
* 6 11678
s 11679
= 1 11680
= 11680 1
+ 11673 51
+ 424 425
+ 424 11684
+ 424 11685
+ 5 11686
+ 5 11687
+ 5 11688
+ 51 11689
+ 11690 51
= 11691 1
+ 11672 51
+ 51 11693
+ 11689 51
+ 51 11695
= 11696 216
= 11695 1
+ 51 11671
+ 1 11699
spec 9746 11671 9748
+ 11671 51
+ 1 11702
+ 11688 51
+ 5 11704
= 11705 8
= 11704 1
+ 51 11670
+ 1 11708
spec 9746 11670 9748
+ 11670 51
+ 1 11711
+ 11687 51
+ 5 11713
= 11714 8
= 11713 1
+ 51 11669
+ 1 11717
spec 9746 11669 9748
+ 11669 51
+ 1 11720
+ 11686 51
+ 5 11722
= 11723 8
= 11722 1
+ 51 11668
+ 11658 11726
+ 424 216
+ 424 1
+ 51 11729
= 11728 11730
+ 10245 8
+ 10245 1
+ 5 11733
= 11732 11734
all 11735
spec 34 11658 1230
spec 11736 51 11737
spec 11731 11668 11738
+ 11668 51
+ 11658 11740
+ 11685 51
+ 424 11742
= 11743 11729
= 11742 1
+ 51 11667
+ 11658 11746
spec 11731 11667 11738
+ 11667 51
+ 11658 11749
+ 11684 51
+ 424 11751
= 11752 11729
= 11751 1
+ 51 11659
+ 11658 11755
spec 11731 11659 11738
+ 11659 51
+ 11658 11758
+ 425 51
+ 424 11760
= 11761 11729
+ 425 1
+ 1 425
= 11763 11764
spec 15 11659 1230
spec 11765 51 11766
refl 11759
law 11768
subst 11762 11758 11755 11767 11769
+ 11684 1
+ 424 11763
= 11771 11772
+ 10245 5
+ 11774 1
= 11775 11732
all 11776
spec 23 11658 1230
spec 11777 11659 11778
spec 11773 51 11779
subst 11754 11759 11756 11770 11780
subst 11754 11756 11746 11757 11781
refl 11750
law 11783
subst 11753 11749 11746 11782 11784
+ 11685 1
+ 424 11771
= 11786 11787
spec 11777 11667 11778
spec 11788 51 11789
subst 11745 11750 11747 11785 11790
subst 11745 11747 11726 11748 11791
refl 11741
law 11793
subst 11744 11740 11726 11792 11794
+ 11686 1
+ 424 11786
= 11796 11797
spec 11777 11668 11778
spec 11798 51 11799
subst 11725 11741 11727 11795 11800
subst 11725 11727 11717 11739 11801
refl 11721
law 11803
subst 11724 11720 11717 11802 11804
+ 11687 1
+ 5 11796
= 11806 11807
spec 22 11669 8192
spec 11808 51 11809
subst 11716 11721 11718 11805 11810
subst 11716 11718 11708 11719 11811
refl 11712
law 11813
subst 11715 11711 11708 11812 11814
+ 11688 1
+ 5 11806
= 11816 11817
spec 22 11670 8192
spec 11818 51 11819
subst 11707 11712 11709 11815 11820
subst 11707 11709 11699 11710 11821
refl 11703
law 11823
subst 11706 11702 11699 11822 11824
+ 11689 1
+ 5 11816
= 11826 11827
spec 22 11671 8192
spec 11828 51 11829
subst 11698 11703 11700 11825 11830
subst 11698 11700 11673 11701 11831
refl 11694
law 11833
subst 11697 11693 11673 11832 11834
+ 11690 1
+ 51 11826
= 11836 11837
spec 10295 11672 10296
spec 11838 51 11839
subst 11692 11694 11674 11835 11840
s 11673
= 1 11691
+ 11673 0
s 11844
+ 11690 0
s 11846
= 11847 193
add0 11673
law 11849
refl 11845
law 11851
subst 11848 11844 11673 11850 11852
addS 11673 0
law 11854
subst 11692 11845 11842 11853 11855
refl 11683
law 11857
subst 11843 11683 11842 11856 11858
= 11680 193
= 11679 1
+ 1 11658
+ 1 11862
+ 51 11863
* 216 11864
+ 5 424
+ 5 11866
+ 51 11867
* 8410 11868
= 11869 1
+ 1 11668
+ 11864 11871
+ 5 11685
+ 11868 11873
= 11874 1
+ 11863 11871
+ 51 11876
+ 11867 11873
+ 51 11878
= 11879 216
= 11878 1
+ 11862 11871
+ 1 11882
+ 11866 11873
+ 5 11884
= 11885 8
= 11884 1
+ 11658 11871
+ 1 11888
+ 424 11873
+ 5 11890
= 11891 8
+ 424 8
+ 5 11729
= 11893 11894
spec 11736 1 11737
spec 11895 11668 11896
refl 11889
law 11898
subst 11892 11888 11670 11897 11899
+ 11866 1
= 11901 11894
spec 22 11658 8192
spec 11902 11871 11903
subst 11887 11889 11671 11900 11904
refl 11883
law 11906
subst 11886 11882 11671 11905 11907
+ 11867 1
+ 5 11901
= 11909 11910
spec 22 11862 8192
spec 11911 11871 11912
subst 11881 11883 11672 11908 11913
refl 11877
law 11915
subst 11880 11876 11672 11914 11916
+ 11868 1
+ 51 11909
= 11918 11919
spec 10295 11863 10296
spec 11920 11871 11921
subst 11875 11877 11673 11917 11922
* 51 11864
* 1 11864
+ 11924 11925
* 51 11868
* 5 11868
+ 11927 11928
= 11929 1
+ 11864 11925
+ 11868 11928
= 11932 11918
= 11928 1
* 1 11863
+ 52 11935
* 5 11867
+ 8243 11937
= 11938 1
+ 1 11935
+ 5 11937
= 11941 8
= 11937 1
* 1 11862
+ 11658 11944
* 5 11866
+ 424 11946
= 11947 11729
* 5 8
+ 424 59
= 11949 11950
spec 73 1 8297
spec 11951 11658 11952
refl 11945
law 11954
subst 11948 11944 11667 11953 11955
spec 11951 11862 11952
subst 11943 11945 11668 11956 11957
refl 11940
law 11959
subst 11942 11935 11668 11958 11960
+ 1 11937
= 11938 11962
refl 11936
law 11964
subst 11963 52 1 8305 11965
subst 11939 11940 11871 11961 11966
spec 8312 11863 8313
subst 11934 11936 11871 11967 11968
refl 11931
law 11970
subst 11933 11925 11871 11969 11971
+ 1 11928
= 11929 11973
= 11927 1
* 51 11863
+ 10420 11976
* 51 11867
+ 10420 11978
= 11979 1
+ 51 11976
+ 51 11978
= 11982 216
= 11978 1
* 51 11862
+ 55 11985
* 51 11866
+ 217 11987
= 11988 1
+ 1 11985
+ 5 11987
= 11991 8
= 11987 1
* 51 11658
+ 55 11994
* 51 424
+ 217 11996
= 11997 1
+ 1 11994
+ 5 11996
= 12000 8
spec 56 11658 1230
refl 11999
law 12003
subst 12001 11994 11658 12002 12004
+ 1 11996
= 11997 12006
refl 11995
law 12008
subst 12007 55 1 8814 12009
subst 11998 11999 11862 12005 12010
spec 9714 1 9715
spec 9713 11658 12012
subst 11993 11995 11862 12011 12013
refl 11990
law 12015
subst 11992 11985 11862 12014 12016
+ 1 11987
= 11988 12018
refl 11986
law 12020
subst 12019 55 1 8814 12021
subst 11989 11990 11863 12017 12022
spec 9713 11862 12012
subst 11984 11986 11863 12023 12024
refl 11981
law 12026
subst 11983 11976 11863 12025 12027
+ 1 11978
= 11979 12029
refl 11977
law 12031
subst 12030 10420 51 10435 12032
subst 11980 11981 11864 12028 12033
spec 10442 11863 10443
subst 11975 11977 11864 12034 12035
refl 11926
law 12037
subst 11974 11924 11864 12036 12038
subst 11930 11931 11872 11972 12039
spec 8414 1 8415
spec 8413 11864 12041
subst 11870 11926 11872 12040 12042
subst 11870 11872 11673 11923 12043
* 216 11675
* 8410 11678
= 12046 8411
= 11678 1
* 216 216
* 8410 8410
= 12050 1
+ 216 11862
spec 10294 11862 10888
* 1 216
+ 10440 12054
* 51 8410
* 5 8410
+ 12056 12057
= 12058 1
+ 216 12054
+ 8410 12057
= 12061 10293
= 12057 1
+ 52 11658
+ 8243 424
+ 1 424
= 12065 12066
refl 12064
law 12068
subst 12067 52 1 8305 12069
spec 8312 1 8313
subst 12063 12064 11862 12070 12071
refl 12060
law 12073
subst 12062 12054 11862 12072 12074
+ 1 12057
= 12058 12076
= 12056 1
+ 10420 217
= 12079 1
+ 51 55
+ 51 217
= 12082 216
refl 12081
law 12084
subst 12083 55 1 8814 12085
+ 1 217
= 12079 12087
refl 10441
law 12089
subst 12088 10420 51 10435 12090
subst 12080 12081 216 12086 12091
spec 10442 1 10443
subst 12078 10441 216 12092 12093
refl 12055
law 12095
subst 12077 10440 216 12094 12096
subst 12059 12060 12052 12075 12097
spec 8413 216 12041
subst 12051 12055 12052 12098 12099
subst 12051 12052 11864 12053 12100
* 216 193
* 8410 6
= 12103 8411
refl 12102
law 12105
subst 12104 193 216 10910 12106
* 1 6
= 11678 12108
refl 11675
law 12110
subst 12109 193 216 10910 12111
subst 12048 12102 12049 12107 12112
subst 12048 12049 11864 12101 12113
refl 12045
law 12115
subst 12047 11675 11864 12114 12116
* 1 11678
= 11679 12118
refl 11676
law 12120
subst 12119 193 216 10910 12121
subst 11861 12045 11865 12117 12122
subst 11861 11865 11673 12044 12123
refl 11677
law 12125
subst 11860 11676 11673 12124 12126
subst 11682 11842 11683 11859 12127
subst 11682 11683 11674 11841 12128
subst 11681 11677 11674 12129 12126
+ 51 216
+ 51 11862
* 12131 12132
+ 51 8410
+ 51 11866
* 12134 12135
= 12136 1
+ 1 11871
+ 51 12138
+ 12132 12139
+ 5 11873
+ 51 12141
+ 12135 12142
= 12143 1
+ 11862 12139
+ 51 12145
+ 11866 12142
+ 51 12147
= 12148 216
= 12147 1
+ 11658 12139
+ 1 12151
+ 424 12142
+ 5 12153
= 12154 8
= 12153 1
+ 11658 12138
+ 51 12157
+ 424 12141
+ 51 12159
= 12160 216
= 12159 1
spec 11895 11871 11896
subst 12162 11889 11671 11900 12163
refl 12158
law 12165
subst 12161 12157 11671 12164 12166
spec 11731 12138 11738
subst 12156 12158 11699 12167 12168
refl 12152
law 12170
subst 12155 12151 11699 12169 12171
spec 11902 12139 11903
subst 12150 12152 11700 12172 12173
subst 12150 11700 11673 11701 12174
refl 12146
law 12176
subst 12149 12145 11673 12175 12177
+ 12135 1
+ 51 11901
= 12179 12180
spec 10295 11862 10296
spec 12181 12139 12182
subst 12144 12146 11674 12178 12183
* 51 12132
* 216 12132
+ 12185 12186
* 51 12135
* 8410 12135
+ 12188 12189
= 12190 1
+ 12132 12186
+ 12135 12189
= 12193 12179
= 12189 1
+ 1 11667
+ 12132 12196
+ 5 11684
+ 12135 12198
= 12199 1
+ 11862 12196
+ 51 12201
+ 11866 12198
+ 51 12203
= 12204 216
= 12203 1
+ 11658 12196
+ 1 12207
+ 424 12198
+ 5 12209
= 12210 8
spec 11895 11667 11896
refl 12208
law 12213
subst 12211 12207 11871 12212 12214
spec 11902 12196 11903
subst 12206 12208 12138 12215 12216
refl 12202
law 12218
subst 12205 12201 12138 12217 12219
spec 12181 12196 12182
subst 12200 12202 12139 12220 12221
* 1 12132
+ 12185 12223
* 5 12135
+ 12188 12225
= 12226 1
+ 12132 12223
+ 12135 12225
= 12229 12179
= 12225 1
+ 52 11944
+ 8243 11946
= 12233 1
+ 1 11944
+ 5 11946
= 12236 8
refl 12235
law 12238
subst 12237 11944 11667 11953 12239
+ 1 11946
= 12233 12241
refl 12232
law 12243
subst 12242 52 1 8305 12244
subst 12234 12235 12196 12240 12245
spec 8312 11862 8313
subst 12231 12232 12196 12246 12247
refl 12228
law 12249
subst 12230 12223 12196 12248 12250
+ 1 12225
= 12226 12252
= 12188 1
+ 10420 11985
+ 10420 11987
= 12256 1
+ 51 11985
+ 51 11987
= 12259 216
refl 12258
law 12261
subst 12260 11985 11862 12014 12262
= 12256 12018
refl 12255
law 12265
subst 12264 10420 51 10435 12266
subst 12257 12258 12132 12263 12267
spec 10442 11862 10443
subst 12254 12255 12132 12268 12269
refl 12224
law 12271
subst 12253 12185 12132 12270 12272
subst 12227 12228 12197 12251 12273
spec 8413 12132 12041
subst 12195 12224 12197 12274 12275
subst 12195 12197 12139 12222 12276
refl 12192
law 12278
subst 12194 12186 12139 12277 12279
+ 1 12189
= 12190 12281
refl 12187
law 12283
subst 12282 12185 12132 12270 12284
subst 12191 12192 12140 12280 12285
* 12134 1
+ 55 8411
= 12287 12288
spec 8414 216 8415
spec 12289 12132 12290
subst 12137 12187 12140 12286 12291
subst 12137 12140 11674 12184 12292
* 193 1
s 12294
* 12131 12295
* 12134 11664
= 12297 12287
= 11664 1
+ 11862 51
+ 11866 51
= 12301 1
+ 51 11658
+ 1 12303
spec 9746 11658 9748
+ 11658 51
+ 1 12306
+ 424 51
+ 5 12308
= 12309 8
= 11729 12066
spec 15 11658 1230
spec 12311 51 12312
refl 12307
law 12314
subst 12310 12306 12303 12313 12315
spec 11902 51 11903
subst 12302 12307 12304 12316 12317
subst 12302 12304 12132 12305 12318
s 11862
= 1 12301
+ 11862 0
s 12322
+ 11866 0
s 12324
= 12325 193
add0 11862
law 12327
refl 12323
law 12329
subst 12326 12322 11862 12328 12330
addS 11862 0
law 12332
subst 12302 12323 12320 12331 12333
refl 12300
law 12335
subst 12321 12300 12320 12334 12336
= 11664 193
= 11663 1
* 216 1
* 8410 5
= 12341 1
+ 55 11658
+ 217 424
= 12344 12066
refl 12343
law 12346
subst 12345 55 1 8814 12347
spec 8413 1 12041
subst 12342 12343 11862 12348 12349
= 11663 64
refl 12294
law 12352
subst 12351 193 216 10910 12353
subst 12339 12340 11862 12350 12354
refl 12295
law 12356
subst 12338 12294 11862 12355 12357
subst 12299 12320 12300 12337 12358
subst 12299 12300 12132 12319 12359
refl 12296
law 12361
subst 12298 12295 12132 12360 12362
* 1 11664
= 11665 12364
s 193
= 4328 1
+ 216 51
+ 8410 51
= 12369 1
+ 51 10892
+ 51 10860
= 12372 216
refl 12371
law 12374
subst 12373 10892 216 10894 12375
spec 10294 51 10888
subst 12370 12371 12131 12376 12377
s 216
= 1 12369
+ 216 0
s 12381
+ 8410 0
s 12383
= 12384 193
add0 216
law 12386
refl 12382
law 12388
subst 12385 12381 216 12387 12389
addS 216 0
law 12391
subst 12370 12382 12379 12390 12392
refl 12368
law 12394
subst 12380 12368 12379 12393 12395
= 4328 193
refl 12366
law 12398
subst 12397 193 216 10910 12399
subst 12367 12379 12368 12396 12400
subst 12367 12368 12131 12378 12401
* 12366 12295
refl 12403
law 12404
subst 12365 12366 12131 12402 12405
subst 11666 12296 12133 12363 12406
subst 11666 12133 11674 12293 12407
subst 11666 11674 11677 12130 12408
subst 11661 193 5 11662 12409
mp 11654 11655 12410
intro 12411
mp 11651 1230 12412
intro 12413
gen 12414
mp 196 11645 12415
intro 12416
dne 12417
intro 12418
gen 12419
mp 432 11643 12420
intro 12421
spec 198 1 1230
= 0 1
imp 12424 89
imp 316 12425
spec 189 0 1230
spec 12426 1 12427
mp 316 12428 1230
subst 280 1 0 1230 2066
mp 12424 12429 12430
intro 12431
mp 192 12423 12432
intro 12433
gen 12434
mp 423 12422 12435
intro 12436
imp 401 89
all 12438
= 6835 17
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 684 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
* 193 5
spec 385 12450 1230
spec 12449 17 12451
imp 1539 89
spec 1538 1 1230
imp 6842 692
* 465 1
+ 12456 5
= 12457 271
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 1543 12462
imp 12463 89
imp 12464 1552
all 12465
= 394 587
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 392 12471
imp 12472 89
imp 12473 1562
all 12474
all 12475
spec 414 112 1230
spec 12476 17 12477
spec 12466 5 12478
spec 12455 1 12479
mp 401 12480 1230
mp 410 12454 12481
intro 12482
mp 12453 1230 12483
intro 12484
gen 12485
mp 12439 12452 12486
intro 12487
dne 12488
gen 12489
gen 12490
gen 12491
mp 421 12437 12492
intro 12493
mp 400 1230 6965
intro 12495
dne 12496
mp 392 1230 12497
mp 398 1230 1230
intro 12499
intro 12500
mp 400 1230 12501
intro 12502
dne 12503
spec 248 1 1230
= 1 6978
subst 12506 394 127 1230 6989
subst 1360 394 403 6990 12507
mp 404 12505 12508
intro 12509
mp 250 1230 12510
intro 12511
gen 12512
mp 397 12504 12513
intro 12514
dne 12515
mp 407 12498 12516
intro 12517
intro 12518
gen 12519
gen 12520
gen 12521
gen 12522
mp 415 12494 12523
intro 12524
= 374 168
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 373 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 384 12535
all 12536
= 7 168
imp 12538 89
all 12539
imp 12540 89
+ 3229 5
= 12542 0
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12541 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
ind 384
+ 58 0
= 12554 0
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 307 12559
imp 12560 89
spec 12550 0 1230
mp 307 1230 10825
* 193 0
+ 12564 0
= 12565 0
spec 12556 0 1230
* 6 0
+ 12568 0
= 12569 1
mul0 193
law 12571
add0 12564
law 12573
subst 12570 12564 0 12572 12574
mp 12566 12567 12575
intro 12576
mp 12558 12563 12577
intro 12578
mp 12561 12562 12579
intro 12580
mp 12552 12553 12581
+ 639 5
= 12583 232
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 9913 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
mp 378 1230 1230
intro 12594
intro 12595
mp 380 1230 12596
intro 12597
dne 12598
+ 1723 5
= 12600 629
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 10004 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
= 6 232
imp 12611 89
+ 1304 1
= 12613 629
imp 12614 89
all 12615
imp 12616 89
+ 639 168
= 12618 232
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12617 12623
imp 12624 89
spec 12608 6 1230
imp 10859 89
= 4095 5
imp 12628 89
all 12629
imp 12630 89
imp 12627 12631
imp 6239 12632
spec 210 6 1230
spec 12633 232 12634
mp 6193 12635 1230
mp 12612 12636 1230
mp 12617 1230 12637
+ 270 6
= 12639 168
spec 12620 1 1230
+ 636 168
= 12642 1
s 374
s 7011
= 12645 193
refl 12644
law 12647
subst 12646 374 17 1230 12648
addS 270 5
law 12650
subst 12643 12644 168 12649 12651
mp 12640 12641 12652
intro 12653
mp 12622 12638 12654
intro 12655
mp 12625 12626 12656
intro 12657
mp 12610 1230 12658
intro 12659
+ 639 0
= 12661 232
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 7774 12666
imp 12667 89
spec 12608 0 1230
spec 307 112 1230
mp 7774 1230 12670
* 232 193
+ 12672 0
= 12673 168
spec 12663 193 1230
+ 7450 0
= 12676 1
+ 270 232
= 7294 1
+ 64 1
+ 64 168
= 12680 12681
= 1 629
= 1 168
refl 6
law 12685
subst 12684 6 232 1230 12686
refl 232
law 12688
subst 12683 232 6 12687 12689
+ 58 6
refl 12691
law 12692
subst 12682 6 232 12690 12693
subst 12679 12639 168 12652 12694
mulS 232 1
law 12696
add0 12672
law 12698
subst 12677 12672 12678 12697 12699
subst 12677 12678 168 12695 12700
mp 12674 12675 12701
intro 12702
mp 12665 12671 12703
intro 12704
mp 12668 12669 12705
intro 12706
mp 12610 1230 12707
intro 12708
mp 12612 12660 12709
intro 12710
dne 12711
mp 12610 1230 12712
intro 12713
gen 12714
mp 377 12599 12715
intro 12716
dne 12717
intro 12718
mp 380 1230 7183
intro 12720
dne 12721
mp 373 12719 12722
mp 12593 1230 12723
intro 12724
gen 12725
mp 383 1230 12726
intro 12727
dne 12728
intro 12729
gen 12730
mp 12537 12582 12731
gen 12732
mp 386 12525 12733
intro 12734
= 8 232
imp 12736 89
all 12737
imp 12738 89
imp 12739 355
imp 316 12740
all 12741
imp 12742 359
imp 12743 89
imp 12744 89
imp 316 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 367 12750
all 12751
= 8 0
imp 12753 89
all 12754
imp 12755 89
imp 12756 355
imp 316 12757
all 12758
imp 12759 200
imp 12760 89
imp 12761 89
imp 316 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
ind 367
= 59 168
imp 12769 89
all 12770
imp 12771 89
imp 12756 12772
imp 316 12773
all 12774
imp 102 89
imp 12775 12776
imp 12777 89
imp 12778 89
imp 307 12779
imp 12780 89
spec 12765 193 1230
= 216 0
imp 12783 89
all 12784
imp 12785 89
spec 181 0 1230
imp 108 316
imp 312 12788
all 12789
spec 125 51 1230
spec 12790 1 12791
spec 12789 0 12792
mp 316 12793 1230
mp 12756 12794 1230
mp 12786 12787 12795
intro 12796
dne 12797
intro 12798
intro 12799
gen 12800
mp 12775 1230 12801
mp 102 12802 6817
intro 12803
mp 12778 12563 12804
intro 12805
mp 12781 12782 12806
intro 12807
mp 12767 12768 12808
= 8 629
imp 12810 89
all 12811
imp 12812 89
imp 12813 355
imp 316 12814
all 12815
imp 703 89
imp 12816 12817
imp 12818 89
imp 12819 89
imp 316 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
* 5 168
= 216 12826
imp 12827 89
all 12828
imp 12829 89
* 17 232
= 59 12831
imp 12832 89
all 12833
imp 12834 89
imp 12739 12835
imp 316 12836
all 12837
= 113 12826
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
imp 12838 12843
imp 12844 89
imp 12845 89
imp 12830 12846
imp 12847 89
spec 12823 12108 1230
= 216 168
imp 12850 89
all 12851
imp 12852 89
spec 323 1 1230
spec 322 6 12854
mp 316 12855 1230
spec 307 5 1230
mp 12853 12856 12857
mp 12830 1230 12858
imp 12684 89
= 70 112
imp 12861 89
all 12862
imp 12863 89
= 70 148
imp 12865 89
all 12866
imp 12867 89
imp 12864 12868
spec 336 1 1230
spec 335 5 12870
spec 12869 168 12871
imp 448 500
imp 316 12873
spec 12874 1 1230
mp 316 12875 1230
spec 338 17 10127
spec 209 168 7554
mp 12739 12878 1230
mp 12860 12879 1230
mp 373 12877 12880
mp 351 12876 12881
mp 355 12872 12882
mp 12835 1230 12883
intro 12884
= 64 12826
spec 12833 5 1230
= 10248 12831
subst 280 1 168 1230 2066
* 1 232
= 270 12890
spec 66 168 1230
spec 12891 5 12892
subst 12888 168 1 12889 12893
mp 12886 12887 12894
intro 12895
mp 12835 1230 12896
intro 12897
mp 12860 12885 12898
intro 12899
dne 12900
intro 12901
intro 12902
gen 12903
mp 12838 1230 12904
= 8 12826
imp 12906 89
all 12907
imp 12908 89
spec 1651 1 1652
spec 7716 12108 12910
mp 121 12911 1230
spec 346 1 1230
spec 345 6 12913
mp 12853 12914 12857
mp 12909 12912 12915
mp 12842 12905 12916
intro 12917
mp 12845 12859 12918
intro 12919
mp 12848 12849 12920
intro 12921
intro 12922
mp 121 1230 1230
intro 12924
intro 12925
mp 360 1230 12926
intro 12927
dne 12928
mp 121 12923 12929
intro 12930
mp 358 1230 1230
intro 12932
intro 12933
mp 360 1230 12934
intro 12935
dne 12936
mp 358 12931 12937
intro 12938
mp 361 1230 1230
intro 12940
intro 12941
mp 363 1230 12942
intro 12943
dne 12944
mp 361 12939 12945
intro 12946
mp 363 1230 6150
intro 12948
dne 12949
mp 316 12947 12950
intro 12951
mp 364 12952 1230
mp 12825 1230 12953
intro 12954
gen 12955
mp 366 1230 12956
intro 12957
dne 12958
intro 12959
gen 12960
mp 12752 12809 12961
gen 12962
mp 369 12735 12963
intro 12964
+ 8246 1
= 12966 69
imp 12967 89
all 12968
imp 12969 89
= 25 8246
imp 12971 89
all 12972
imp 12973 89
= 113 9098
imp 12975 89
all 12976
imp 12977 89
+ 9098 1
= 12979 5
imp 12980 89
all 12981
imp 12982 89
imp 12983 121
imp 12978 12984
spec 7717 8243 7718
spec 12985 59 12986
= 5 8243
spec 2055 8243 2056
= 1 8246
refl 8243
law 12991
subst 12990 8243 5 8269 12992
mp 12988 12989 12993
mp 12974 12987 12994
= 12979 148
imp 12996 89
all 12997
imp 12998 89
imp 316 12999
imp 9935 13000
= 147 9109
imp 13002 89
all 13003
imp 13004 89
imp 108 13005
imp 7766 13006
all 13007
= 1012 112
imp 13009 89
all 13010
imp 13011 89
* 244 17
+ 13013 1
= 13014 148
imp 13015 89
all 13016
imp 13017 89
imp 108 13018
imp 13012 13019
all 13020
all 13021
spec 157 5 1230
spec 13022 5 13023
spec 13008 51 13024
spec 13001 1 13025
mp 6185 13026 6187
mp 316 13027 1230
mp 12970 12995 13028
intro 13029
gen 13030
gen 13031
mp 347 12965 13032
intro 13033
+ 10862 1
= 13035 10860
imp 13036 89
all 13037
imp 13038 89
= 8976 18
imp 13040 89
all 13041
imp 13042 89
imp 13043 7714
all 13044
spec 166 5 1230
spec 13045 1 13046
spec 164 51 13047
= 169 10860
imp 13049 89
all 13050
imp 13051 89
= 13035 168
imp 13053 89
all 13054
imp 13055 89
+ 9261 1
= 13057 232
imp 13058 89
all 13059
imp 13060 89
= 13057 5
imp 13062 89
all 13063
imp 13064 89
imp 6239 13065
imp 13061 13066
+ 8423 1
= 13068 17
imp 13069 89
all 13070
imp 13071 89
= 13068 5
imp 13073 89
all 13074
imp 13075 89
imp 108 13076
imp 13072 13077
all 13078
spec 125 10860 1230
spec 13079 6 13080
spec 13067 10892 13081
= 10860 6
imp 10864 13065
spec 110 10860 1230
spec 13084 6 13085
subst 12684 6 8410 10881 12686
subst 10864 8410 6 13087 10861
mp 13083 13086 13088
mp 13056 13082 13089
= 7 10860
imp 13091 89
all 13092
imp 13093 89
= 233 168
imp 13095 89
all 13096
imp 13097 89
imp 186 6239
imp 13098 13099
spec 6248 193 6249
spec 13100 10892 13101
mp 173 13102 1230
= 193 10892
imp 10891 186
spec 110 193 1230
spec 13105 10892 13106
subst 10895 10892 216 10894 10908
subst 10891 216 10892 13108 10910
mp 13104 13107 13109
mp 13094 13103 13110
mp 13052 13090 13111
mp 13039 13048 13112
intro 13113
gen 13114
gen 13115
mp 340 13034 13116
intro 13117
= 8755 433
imp 13119 89
all 13120
imp 13121 89
* 112 64
= 13123 69
spec 13120 64 1230
* 127 8908
= 13126 1
* 325 5
* 9109 17
= 13129 10248
refl 13128
law 13131
subst 13130 325 17 1230 13132
= 1 13129
spec 9618 1 9619
spec 9144 5 13135
subst 13134 13128 13123 13136 13132
subst 13127 13128 69 13133 13137
mp 13124 13125 13138
intro 13139
mp 13122 1230 13140
intro 13141
gen 13142
mp 328 1230 13143
intro 13144
dne 13145
intro 13146
gen 13147
gen 13148
gen 13149
mp 337 13118 13150
intro 13151
+ 10420 1
= 13153 69
imp 13154 89
all 13155
imp 13156 89
= 216 10420
imp 13158 89
all 13159
imp 13160 89
= 13153 5
imp 13162 89
all 13163
imp 13164 89
imp 13165 316
imp 13161 13166
spec 12790 10420 12791
spec 13167 59 13168
= 51 10420
= 51 1
imp 13171 316
spec 110 51 1230
spec 13172 10420 13173
= 1 10420
refl 10420
law 13176
subst 13175 10420 51 10435 13177
mp 13170 13174 13178
mp 13161 13169 13179
= 13153 148
imp 13181 89
all 13182
imp 13183 89
imp 316 13184
imp 562 13185
= 7785 9109
imp 13187 89
all 13188
imp 13189 89
imp 108 13190
imp 444 13191
all 13192
spec 7800 5 7801
spec 13193 51 13194
spec 13186 1 13195
mp 312 13196 1230
mp 316 13197 1230
mp 13157 13180 13198
intro 13199
intro 13200
gen 13201
gen 13202
mp 324 13152 13203
intro 13204
imp 97 307
spec 175 0 1230
spec 13206 1 13207
mp 97 13208 9895
gen 13209
mp 308 13205 13210
intro 13211
imp 4600 277
imp 4600 89
imp 13214 280
imp 13215 89
imp 13213 13216
imp 13217 89
imp 4596 13218
imp 4589 13219
imp 237 13220
all 13221
all 13222
all 13223
imp 13224 89
imp 4582 13225
imp 13226 89
imp 13227 89
imp 4582 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
spec 300 0 1230
imp 4669 881
imp 4654 13235
imp 237 13236
all 13237
all 13238
all 13239
imp 13240 89
imp 4639 13241
imp 13242 89
imp 13243 89
imp 4639 13244
imp 13245 89
spec 13231 0 1230
mp 13240 4729 4758
intro 13248
mp 13243 4729 13249
intro 13250
mp 13246 13247 13251
intro 13252
mp 13233 13234 13253
intro 13254
gen 13255
mp 303 13212 13256
intro 13257
spec 6248 1 6249
spec 9889 5 13259
spec 6559 1 6560
mp 108 13261 1230
mp 187 13262 1230
mp 186 13260 13263
mp 204 13264 1230
mp 6234 6235 13265
intro 13266
dne 13267
intro 13268
intro 13269
gen 13270
gen 13271
mp 215 13258 13272
intro 13273
mp 192 12423 1230
= 630 112
imp 13276 89
all 13277
imp 13278 89
spec 13277 1 1230
+ 629 5
= 13281 1
= 1 133
refl 135
law 13284
subst 13283 135 17 1230 13285
subst 2537 17 135 13286 2745
= 13281 128
+ 51 5985
+ 112 193
+ 127 6
= 1 13291
= 13291 1
+ 112 216
+ 127 8410
= 13295 1
+ 51 113
+ 51 5808
= 13298 216
spec 8648 1 8649
refl 13297
law 13301
subst 13299 113 5985 13300 13302
+ 127 216
+ 51 128
= 13304 13305
spec 8660 51 8661
spec 13306 1 13307
subst 13296 13297 13289 13303 13308
= 13291 128
refl 13290
law 13311
subst 13310 193 216 10910 13312
subst 13293 13294 13289 13309 13313
subst 13292 13290 13289 13314 13312
+ 9053 1
+ 8392 5
= 13317 1
+ 8392 1
= 13319 13305
spec 10295 112 10296
spec 13320 1 13321
subst 13318 13297 13289 13303 13322
= 13281 13
refl 233
law 13325
subst 13324 232 9053 9279 13326
subst 13282 13316 13289 13323 13327
subst 13282 13289 13290 13315 13328
subst 13288 193 5 11662 13329
subst 13282 135 17 13287 13330
mp 9884 13280 13331
intro 13332
mp 13279 1230 13333
intro 13334
gen 13335
mp 196 13275 13336
intro 13337
dne 13338
mp 9887 1230 13339
intro 13340
= 112 113
= 1 9265
refl 10867
law 13344
subst 13343 10867 17 11280 13345
subst 13342 0 1 12430 13346
subst 4123 25 5 1230 13347
mp 37 1230 13348
intro 13349
dne 13350
mp 9887 1230 13351
intro 13352
mp 192 13341 13353
intro 13354
dne 13355
mp 9887 1230 13356
intro 13357
gen 13358
mp 107 1230 13359
intro 13360
dne 13361
intro 13362
intro 13363
gen 13364
gen 13365
mp 211 13274 13366
intro 13367
imp 186 89
= 8 168
imp 13370 89
all 13371
imp 13372 89
imp 13369 13373
all 13374
imp 206 13375
all 13376
imp 97 89
imp 13378 12756
all 13379
ind 206
mp 97 1230 9895
intro 13382
dne 13383
intro 13384
gen 13385
mp 13380 13381 13386
= 25 232
imp 13388 89
all 13389
imp 13390 89
spec 175 1 1230
spec 174 17 13392
imp 12817 448
spec 13394 1 1230
imp 703 4132
spec 175 17 1230
spec 13396 1 13397
mp 121 13398 1230
subst 1642 193 5 11662 13399
mp 9887 1230 13400
intro 13401
mp 359 13395 13402
mp 351 13393 13403
subst 12813 193 5 11662 13404
mp 13391 1230 13405
intro 13406
gen 13407
mp 196 13275 13408
intro 13409
dne 13410
mp 13373 1230 13411
intro 13412
spec 97 6 1230
subst 12739 0 1 12430 13414
mp 13373 1230 13415
intro 13416
mp 192 13413 13417
intro 13418
dne 13419
intro 13420
gen 13421
intro 13422
gen 13423
mp 13377 13387 13424
mp 207 13368 13425
intro 13426
= 193 0
imp 13428 89
= 6 193
imp 13430 89
all 13431
imp 13432 89
imp 13429 13433
imp 198 13434
all 13435
= 0 0
imp 13437 89
= 0 193
imp 13439 89
all 13440
imp 13441 89
imp 13438 13442
ind 198
refl 0
law 13445
mp 13437 1230 13446
intro 13447
dne 13448
intro 13449
mp 13443 13444 13450
= 193 193
spec 13431 1 1230
refl 193
law 13454
mp 13452 13453 13455
intro 13456
intro 13457
intro 13458
gen 13459
mp 13436 13451 13460
mp 199 13427 13461
intro 13462
mp 186 13260 1230
spec 110 1 1230
spec 109 5 13465
subst 2903 5 1 1230 6591
mp 280 13466 13467
mp 204 13464 13468
mp 6234 6235 13469
intro 13470
intro 13471
gen 13472
gen 13473
mp 190 13463 13474
intro 13475
nz 1
law 13477
+ 5 193
= 13479 10865
= 3243 4710
= 6 0
imp 13481 13482
= 1695 13
= 168 5
imp 13484 13485
all 13486
spec 46 193 1230
spec 13487 0 13488
spec 13483 5 13489
+ 17 6
= 13491 1
= 1 10867
refl 10865
law 13494
subst 13493 10865 5 10871 13495
subst 10843 5 10865 13496 1230
+ 17 8410
= 13498 1
+ 17 216
= 13500 10853
spec 8501 51 8502
spec 13501 1 13502
subst 13499 9745 10840 10851 13503
= 13491 25
refl 13479
law 13506
subst 13505 193 216 10910 13507
subst 13492 9744 10840 13504 13508
subst 13492 10840 7 10886 13509
subst 13492 7 10865 13497 13510
mp 13480 13490 13511
mp 13428 13478 13512
mp 89 1230 13513
intro 13514
gen 13515
mp 179 1230 13516
intro 13517
dne 13518
intro 13519
gen 13520
mp 182 13476 13521
intro 13522
spec 13096 1 1230
+ 232 5
= 13525 193
= 1 135
refl 25
law 13528
subst 13527 25 5 1230 13529
subst 2903 5 25 13530 6591
= 13525 1
+ 51 42
s 25
s 135
= 1 13535
= 13535 1
+ 42 51
+ 5 112
+ 13539 51
= 13540 1
+ 1 10844
spec 9746 17 9748
+ 1 10862
+ 5 9261
= 13545 8
refl 13544
law 13547
subst 13546 10862 10844 11275 13548
+ 13539 1
= 13550 8499
spec 22 17 8192
spec 13551 51 13552
subst 13541 13544 13542 13549 13553
subst 13541 13542 13533 13543 13554
s 42
= 1 13540
+ 42 0
s 13558
+ 13539 0
s 13560
= 13561 193
add0 42
law 13563
refl 13559
law 13565
subst 13562 13558 42 13564 13566
addS 42 0
law 13568
subst 13541 13559 13556 13567 13569
refl 13538
law 13571
subst 13557 13538 13556 13570 13572
= 13535 193
spec 5986 1 5987
refl 13534
law 13576
subst 13574 25 42 13575 13577
subst 13537 13556 13538 13573 13578
subst 13537 13538 13533 13555 13579
subst 13536 13534 13533 13580 13577
+ 9053 5
= 13582 1
+ 51 135
= 13584 216
refl 10853
law 13586
subst 13585 25 42 13575 13587
= 13316 13297
spec 10295 17 10296
spec 13589 1 13590
subst 13583 10853 13533 13588 13591
= 13525 13
refl 169
law 13594
subst 13593 168 10844 11290 13595
subst 13532 10852 13533 13592 13596
subst 13532 13533 13534 13581 13597
subst 13526 25 5 13531 13598
mp 170 13524 13599
intro 13600
mp 13098 1230 13601
intro 13602
gen 13603
mp 107 1230 13604
intro 13605
dne 13606
intro 13607
gen 13608
gen 13609
mp 176 13523 13610
intro 13611
spec 130 1 1230
+ 113 5
= 13614 18
= 8976 113
= 5808 112
imp 13616 13617
= 5699 8
= 5698 5
imp 13619 13620
all 13621
spec 40 113 1230
spec 13622 17 13623
spec 13618 5 13624
+ 5808 17
= 13626 1
+ 1 13539
+ 133 5
= 1 13629
= 13629 1
+ 17 127
+ 13632 5
= 13633 1
+ 5 5985
spec 32 112 8517
+ 17 5808
= 13637 25
refl 8499
law 13639
subst 13638 113 5985 13300 13640
+ 13632 1
+ 17 128
= 13642 13643
spec 8149 112 8150
spec 13644 1 13645
subst 13634 8499 13635 13641 13646
subst 13634 13635 13628 13636 13647
= 13629 13
spec 8648 5 8649
refl 159
law 13651
subst 13649 135 13539 13650 13652
subst 13631 13550 13628 13648 13653
subst 13630 159 13628 13654 13652
+ 5985 5
+ 5 127
+ 13657 17
= 13658 1
+ 1 135
+ 5 133
= 13661 8
refl 13660
law 13663
subst 13662 135 13539 13650 13664
+ 13657 1
= 13666 8669
spec 22 112 8192
spec 13667 5 13668
subst 13659 13660 13628 13665 13669
= 13626 42
refl 13614
law 13672
subst 13671 113 5985 13300 13673
subst 13627 13656 13628 13670 13674
subst 13627 13628 159 13655 13675
subst 13627 159 18 1230 13676
mp 13615 13625 13677
mp 114 13613 13678
intro 13679
mp 132 1230 13680
intro 13681
gen 13682
mp 162 1230 13683
intro 13684
dne 13685
intro 13686
gen 13687
gen 13688
gen 13689
mp 167 13612 13690
intro 13691
* 244 112
+ 13693 1
= 13694 146
imp 13695 89
all 13696
imp 13697 89
* 271 127
+ 13699 1
= 13700 13693
imp 13701 89
all 13702
imp 13703 89
+ 8884 8755
+ 13693 13705
= 13706 146
spec 13702 13705 1230
+ 8909 64
+ 13699 13709
= 13710 9402
= 1 8032
refl 544
law 13713
subst 13712 544 127 1230 13714
subst 6980 127 544 13715 6982
* 8032 5
+ 8909 13717
+ 13699 13718
* 8032 1
= 13719 13720
= 1 5808
refl 113
law 13723
subst 13722 113 17 1230 13724
subst 2537 17 113 13725 2745
= 13719 1
+ 8884 9024
+ 8073 13728
+ 64 13729
* 544 113
* 8032 5808
= 1 13732
= 13732 1
+ 5 244
* 13735 5985
+ 17 271
* 13737 13657
= 13738 1
+ 64 8884
+ 8073 9024
+ 13740 13741
+ 8908 8909
* 127 271
+ 8092 13744
+ 13743 13745
= 13746 1
+ 8884 13741
+ 64 13748
+ 8909 13745
+ 8908 13750
= 13751 8927
+ 8909 8119
+ 8092 10280
= 13753 13754
spec 11334 8073 11335
spec 13755 9024 13756
refl 13749
law 13758
subst 13752 13748 13729 13757 13759
+ 13743 1
+ 8908 10280
= 13761 13762
spec 9044 8884 9045
spec 13763 13741 13764
subst 13747 13749 13730 13760 13765
* 5 5985
* 244 5985
+ 13767 13768
* 17 13657
* 271 13657
+ 13770 13771
= 13772 1
+ 13740 13768
+ 13743 13771
= 13775 13761
= 13771 1
+ 8407 13693
+ 8728 13699
= 13779 1
+ 8073 13693
+ 8092 13699
= 13782 8119
spec 8735 112 8736
refl 13781
law 13785
subst 13783 13693 9024 13784 13786
+ 1 13699
= 13779 13788
refl 13778
law 13790
subst 13789 8407 8073 8737 13791
subst 13780 13781 13741 13787 13792
* 271 8
+ 8728 8734
= 13794 13795
* 587 8
* 587 5
+ 13798 11478
= 13797 13799
all 13800
spec 74 244 1230
spec 13801 1 13802
spec 13796 112 13803
subst 13777 13778 13741 13793 13804
refl 13774
law 13806
subst 13776 13768 13741 13805 13807
+ 1 13771
= 13772 13809
= 13770 1
+ 59 8884
+ 69 8909
= 13813 11154
refl 13812
law 13815
subst 13814 59 64 10340 13816
spec 8260 1 8261
spec 72 112 13818
subst 13811 13812 13740 13817 13819
refl 13769
law 13821
subst 13810 13767 13740 13820 13822
subst 13773 13774 13742 13808 13823
* 13737 1
+ 70 8734
= 13825 13826
* 135 1
+ 325 59
= 13828 13829
all 13830
spec 80 5 1230
spec 13831 244 13832
spec 13827 5985 13833
subst 13739 13769 13742 13824 13834
subst 13739 13742 13730 13766 13835
* 13735 113
* 13737 5808
= 13838 13825
refl 13837
law 13840
subst 13839 113 5985 13300 13841
* 1 5808
= 13732 13843
spec 8354 5 8355
refl 13731
law 13846
subst 13844 544 13735 13845 13847
subst 13734 13837 13736 13842 13848
subst 13734 13736 13730 13836 13849
subst 13733 13731 13730 13850 13847
+ 8073 8884
+ 64 13852
+ 9024 13853
+ 8092 8909
+ 8908 13855
+ 13744 13856
= 13857 1
+ 9024 13852
+ 64 13859
+ 13744 13855
+ 8908 13861
= 13862 8927
= 13861 1
+ 9024 8884
+ 8073 13865
+ 13744 8909
+ 8092 13867
= 13868 8119
+ 13744 1
+ 1 13744
= 13870 13871
spec 15 9024 1230
spec 13872 8884 13873
refl 13866
law 13875
subst 13869 13865 13728 13874 13876
+ 13744 8119
+ 8092 13870
= 13878 13879
* 244 587
+ 13881 8
+ 13881 1
+ 5 13883
= 13882 13884
all 13885
spec 34 9024 1230
spec 13886 8073 13887
spec 13880 8884 13888
subst 13864 13866 13729 13877 13889
refl 13860
law 13891
subst 13863 13859 13729 13890 13892
+ 13744 8927
+ 8908 13870
= 13894 13895
spec 13886 64 13887
spec 13896 13852 13897
subst 13858 13860 13730 13893 13898
* 544 1
+ 8884 13900
+ 9024 13901
+ 13744 13718
= 13903 13870
= 13718 1
+ 64 8073
+ 8884 13906
+ 8908 8092
+ 8909 13908
= 13909 1
+ 8884 8073
+ 64 13911
+ 8909 8092
+ 8908 13913
= 13914 8927
spec 11155 8073 11156
refl 13912
law 13917
subst 13915 13911 13852 13916 13918
+ 8909 8927
= 13920 13762
spec 11334 64 11335
spec 13921 8073 13922
subst 13910 13912 13853 13919 13923
= 13718 10280
= 13717 1
* 13735 1
* 13737 5
= 13928 1
+ 59 8407
+ 69 8728
= 13931 1
+ 64 8407
+ 8908 8728
= 13934 8927
refl 13933
law 13936
subst 13935 8407 8073 8737 13937
= 13931 8741
refl 13930
law 13940
subst 13939 59 64 10340 13941
subst 13932 13933 13906 13938 13942
spec 13827 1 13833
subst 13929 13930 13906 13943 13944
= 13717 64
refl 13900
law 13947
subst 13946 544 13735 13845 13948
subst 13926 13927 13906 13945 13949
refl 13901
law 13951
subst 13925 13900 13906 13950 13952
subst 13905 13907 13853 13924 13953
refl 13902
law 13955
subst 13904 13901 13853 13954 13956
+ 1 13718
= 13719 13958
+ 13693 13901
refl 13960
law 13961
subst 13959 13693 9024 13784 13962
subst 13727 13902 13854 13957 13963
subst 13727 13854 13730 13899 13964
subst 13727 13730 13731 13851 13965
subst 13721 113 17 13726 13966
subst 13711 544 127 13716 13967
mp 13707 13708 13968
intro 13969
mp 13704 1230 13970
intro 13971
gen 13972
mp 116 1230 13973
intro 13974
dne 13975
mp 13698 1230 13976
intro 13977
gen 13978
mp 131 1230 13979
intro 13980
dne 13981
intro 13982
intro 13983
gen 13984
gen 13985
gen 13986
gen 13987
mp 158 13692 13988
intro 13989
+ 244 112
+ 13991 1
= 13992 133
imp 13993 89
all 13994
imp 13995 89
+ 271 127
+ 13997 1
= 13998 13991
imp 13999 89
all 14000
imp 14001 89
+ 13991 8
= 14003 133
spec 14000 8 1230
+ 13997 18
= 14006 5985
+ 8032 1
= 14006 14008
= 14006 1
+ 112 244
+ 5 14011
+ 1 14012
+ 544 113
+ 8032 5808
= 1 14015
= 14015 1
+ 13735 5985
+ 13737 13657
= 14019 1
+ 1 14011
+ 5 14021
spec 32 14011 8517
+ 244 5985
+ 5 14024
+ 271 13657
+ 17 14026
= 14027 25
= 14026 1
+ 1 13991
+ 5 13997
= 14031 8
spec 8354 112 8355
refl 14030
law 14034
subst 14032 13991 14011 14033 14035
+ 271 8
+ 5 1247
= 14037 14038
+ 587 8
+ 5 1252
= 14040 14041
all 14042
spec 34 244 1230
spec 14043 1 14044
spec 14039 112 14045
subst 14029 14030 14021 14036 14046
refl 14025
law 14048
subst 14028 14024 14021 14047 14049
+ 13737 1
+ 17 1247
= 14051 14052
spec 8149 244 8150
spec 14053 5985 14054
subst 14020 14025 14022 14050 14055
subst 14020 14022 14013 14023 14056
+ 13735 113
+ 13737 5808
= 14059 14051
refl 14058
law 14061
subst 14060 113 5985 13300 14062
+ 1 5808
= 14015 14064
refl 14014
law 14066
subst 14065 544 13735 13845 14067
subst 14017 14058 14018 14063 14068
subst 14017 14018 14013 14057 14069
subst 14016 14014 14013 14070 14067
+ 14011 13
+ 127 271
+ 14073 8201
= 14074 1
+ 1 13735
+ 112 14076
+ 5 13737
+ 127 14078
= 14079 1
+ 112 13735
+ 1 14081
+ 127 13737
+ 5 14083
= 14084 8
+ 127 25
= 14086 13643
spec 8660 5 8661
spec 14087 244 14088
refl 14082
law 14090
subst 14085 14081 14012 14089 14091
spec 8670 13735 8671
subst 14080 14082 14013 14092 14093
+ 244 13
+ 112 14095
+ 271 8201
+ 127 14097
= 14098 128
= 14097 1
+ 1 544
+ 5 8032
= 14102 8
refl 14101
law 14104
subst 14103 544 13735 13845 14105
spec 14039 5 14045
subst 14100 14101 14076 14106 14107
refl 14096
law 14109
subst 14099 14095 14076 14108 14110
+ 14073 1
+ 127 1247
= 14112 14113
+ 544 1
= 14115 8657
all 14116
spec 23 112 1230
spec 14117 244 14118
spec 14114 13 14119
subst 14075 14096 14077 14111 14120
subst 14075 14077 14013 14094 14121
+ 14011 8
+ 14073 18
= 14124 14112
refl 14123
law 14126
subst 14125 8 13 8459 14127
+ 1 18
= 14006 14129
refl 14003
law 14131
subst 14130 13991 14011 14033 14132
subst 14010 14123 14072 14128 14133
subst 14010 14072 14013 14122 14134
subst 14010 14013 14014 14071 14135
subst 14009 113 17 13726 14136
subst 14007 544 127 13716 14137
mp 14004 14005 14138
intro 14139
mp 14002 1230 14140
intro 14141
gen 14142
mp 116 1230 14143
intro 14144
dne 14145
mp 13996 1230 14146
intro 14147
gen 14148
mp 131 1230 14149
intro 14150
dne 14151
intro 14152
intro 14153
gen 14154
gen 14155
gen 14156
gen 14157
mp 145 13990 14158
intro 14159
= 8668 17
spec 13010 8 1230
+ 244 18
= 14163 1
= 14163 13
= 1 5698
subst 14166 5808 112 1230 5814
refl 112
law 14168
subst 10082 112 5808 14167 14169
+ 1 13657
+ 5698 5
= 1 14172
= 14172 1
+ 5982 5
= 14175 1
+ 5 7013
spec 32 127 8517
+ 17 544
= 14179 25
spec 8424 1 8425
refl 8669
law 14182
subst 14180 128 7013 14181 14183
+ 5982 1
+ 17 1012
= 14185 14186
spec 8149 127 8150
spec 14187 1 14188
subst 14176 8669 14177 14184 14189
subst 14176 14177 14171 14178 14190
= 14172 13
spec 8424 5 8425
refl 8976
law 14194
subst 14192 5808 13657 14193 14195
subst 14174 13666 14171 14191 14196
subst 14173 8976 14171 14197 14195
+ 127 13
+ 244 8201
= 14200 1
+ 5 5698
= 14202 8
refl 14064
law 14204
subst 14203 5808 13657 14193 14205
all 14039
spec 34 127 1230
spec 14207 1 14208
spec 8659 5 14209
subst 14201 14064 14171 14206 14210
= 14163 1012
refl 8668
law 14213
subst 14212 8 13 8459 14214
subst 14164 14199 14171 14211 14215
subst 14164 14171 8976 14198 14216
subst 14165 5808 112 14170 14217
subst 14164 113 17 13726 14218
mp 14161 14162 14219
intro 14220
mp 13012 1230 14221
intro 14222
gen 14223
mp 116 1230 14224
intro 14225
dne 14226
mp 7714 1230 14227
intro 14228
gen 14229
mp 116 1230 14230
intro 14231
dne 14232
intro 14233
intro 14234
gen 14235
gen 14236
gen 14237
mp 126 14160 14238
intro 14239
= 10865 1
spec 106 0 1230
= 10867 1
subst 14243 5 1 1230 10871
mp 14241 14242 14244
intro 14245
intro 14246
gen 14247
gen 14248
mp 111 14240 14249
intro 14250
= 10892 193
spec 100 51 1230
= 1 6
subst 14254 193 216 10910 13455
subst 10896 216 193 14255 10894
mp 14252 14253 14256
intro 14257
gen 14258
mp 103 14251 14259
intro 14260
spec 95 1 1230
spec 3 1 1230
mp 3 14262 14263
intro 14264
gen 14265
mp 98 14261 14266
intro 14267
= 4710 1
spec 90 0 1230
mp 14269 14270 10900
intro 14271
gen 14272
mp 93 14268 14273
intro 14274
* 69 193
* 5 193
* 17 14277
= 14276 14278
imp 84 14279
all 14280
* 59 0
* 1 0
* 5 14283
= 14282 14284
ind 84
* 69 0
= 14287 1
* 5 0
* 17 0
= 14290 70
= 1 14289
mul0 1
law 14293
refl 14283
law 14295
subst 14292 14283 0 14294 14296
refl 14289
law 14298
subst 14291 0 14283 14297 14299
= 1 14290
mul0 5
law 14302
subst 14301 14289 0 14303 14299
subst 12424 14289 14284 14300 14304
mul0 59
law 14306
subst 14288 0 14284 14305 14307
mp 14285 14286 14308
* 433 6
= 14310 1
+ 82 69
* 433 5
+ 14313 433
= 14314 1
+ 83 69
+ 11585 433
= 14317 1
+ 59 5
* 17 14319
+ 69 17
* 112 14321
= 14322 325
* 17 6
= 1 14324
mulS 5 1
law 14326
refl 14277
law 14328
subst 14325 14277 14319 14327 14329
refl 14320
law 14331
subst 14323 14319 14277 14330 14332
= 1 14322
+ 69 1
* 112 14335
+ 11585 325
= 14336 14337
spec 9112 59 9113
spec 14338 5 14339
subst 14334 14320 14316 14340 14332
subst 14318 14320 14278 14333 14341
= 14314 10645
refl 14312
law 14344
subst 14343 82 83 1230 14345
subst 14315 14316 14278 14342 14346
mulS 69 1
law 14348
subst 14311 14312 14278 14347 14349
intro 14350
gen 14351
mp 14281 14309 14352
gen 14353
gen 14354
mp 87 14275 14355
intro 14356
+ 112 17
* 14358 5
= 14359 1
* 1 18
* 5 14358
= 14362 1
+ 10248 64
+ 8884 8908
= 14365 1
+ 70 64
+ 148 8908
+ 148 1
= 14368 14369
spec 66 1 1230
spec 65 5 14371
refl 14367
law 14373
subst 14370 64 59 14372 14374
+ 1 8908
= 14365 14376
spec 65 17 14371
refl 14364
law 14379
subst 14377 10248 70 14378 14380
subst 14366 14367 77 14375 14381
* 5 113
+ 8884 59
= 14383 14384
spec 73 17 8297
spec 14385 5 14386
subst 14363 14364 77 14382 14387
* 14358 1
* 1 14358
= 14389 14390
spec 66 18 1230
spec 14391 1 14392
subst 14360 14361 77 14388 14393
gen 14394
gen 14395
gen 14396
mp 81 14357 14397
intro 14398
* 17 13479
* 17 193
+ 69 14401
= 14400 14402
imp 72 14403
all 14404
* 5 4710
+ 59 14289
= 14406 14407
ind 72
* 17 10865
= 14410 1
= 69 1
+ 59 0
+ 69 0
= 14414 14335
refl 14413
law 14416
subst 14415 0 14289 14304 14417
= 1 14414
add0 59
law 14420
subst 14419 14413 59 14421 14417
subst 14412 14413 14407 14418 14422
= 14410 70
refl 14406
law 14425
subst 14424 4710 1 10900 14426
subst 14411 59 14407 14423 14427
mp 14408 14409 14428
* 112 13491
= 14430 1
* 17 9
s 18
* 112 14433
= 14434 1
+ 68 17
* 112 18
+ 14437 112
= 14438 1
+ 71 17
+ 433 148
+ 14441 112
= 14442 1
+ 70 17
+ 69 14444
+ 148 112
+ 433 14446
+ 433 1
= 14447 14448
* 112 6
= 1 14450
mulS 17 1
law 14452
refl 14401
law 14454
subst 14451 14401 14444 14453 14455
refl 14445
law 14457
subst 14449 14444 14401 14456 14458
+ 14441 1
+ 433 14369
= 14460 14461
+ 8879 5
+ 14463 1
+ 8879 8
= 14464 14465
all 14466
spec 23 69 1230
spec 14467 70 14468
spec 14462 17 14469
subst 14443 14445 14402 14459 14470
= 14438 5985
refl 14436
law 14473
subst 14472 68 71 1230 14474
subst 14439 14440 14402 14471 14475
mulS 17 8
law 14477
subst 14435 14436 14402 14476 14478
= 14430 325
addS 5 1
law 14481
refl 14400
law 14483
subst 14480 13479 9 14482 14484
subst 14431 14432 14402 14479 14485
intro 14486
gen 14487
mp 14405 14429 14488
gen 14489
gen 14490
mp 75 14399 14491
intro 14492
= 14277 12450
imp 65 14494
all 14495
= 14283 48
ind 65
= 14289 1
* 0 5
= 1 14500
spec 49 1 1230
refl 48
law 14503
subst 14501 48 0 14502 14504
subst 14499 0 48 14505 14294
mp 14497 14498 14506
= 14324 1
= 14321 1
+ 64 5
* 6 17
= 1 14511
spec 62 1 1230
spec 61 5 14513
refl 12450
law 14515
subst 14512 12450 14510 14514 14516
= 14321 42
refl 14319
law 14519
subst 14518 59 64 1230 14520
subst 14509 14510 12450 14517 14521
subst 14508 14319 12450 14522 14327
intro 14523
gen 14524
mp 14496 14507 14525
gen 14526
mp 67 14493 14527
intro 14528
* 6 193
+ 14277 193
= 14530 14531
imp 61 14532
all 14533
+ 14283 0
= 12564 14535
ind 61
= 12568 1
+ 14289 0
= 1 14539
add0 14283
law 14541
refl 14535
law 14543
subst 14540 14535 14283 14542 14544
subst 12424 14283 14535 14545 14297
subst 14538 0 14535 14546 12572
mp 14536 14537 14547
* 168 6
= 14549 1
+ 11119 168
= 14551 1
+ 60 6
+ 69 5
+ 14554 168
= 14555 1
+ 60 5
s 14557
+ 14554 17
s 14559
= 14560 1
+ 14319 1
s 14562
+ 14321 5
s 14564
= 14565 1
+ 14319 193
+ 14321 6
= 14568 3243
refl 14567
law 14570
subst 14569 14319 14277 14330 14571
= 1 14568
addS 14319 1
law 14574
subst 14573 14567 14563 14575 14571
subst 14566 14567 14531 14572 14576
= 14560 193
+ 14554 1
+ 14335 5
= 14579 14580
+ 527 1
+ 14448 5
= 14582 14583
all 14584
spec 29 59 1230
spec 14585 1 14586
spec 14581 5 14587
refl 14558
law 14589
subst 14578 14557 14562 14588 14590
subst 14561 14563 14531 14577 14591
addS 60 5
law 14593
subst 14556 14558 14531 14592 14594
= 14551 1695
subst 14596 58 60 1230 12693
subst 14552 14553 14531 14595 14597
mulS 6 1
law 14599
subst 14550 12691 14531 14598 14600
intro 14601
gen 14602
mp 14534 14548 14603
gen 14604
mp 63 14529 14605
intro 14606
* 51 193
= 14608 193
imp 56 14609
all 14610
= 4625 0
ind 56
mp 14612 14613 4690
* 51 6
= 14615 1
+ 55 51
+ 217 51
= 14618 1
+ 55 0
s 14620
+ 217 0
s 14622
= 14623 1
s 55
= 218 193
refl 14625
law 14627
subst 14626 55 1 1230 14628
= 14623 193
add0 55
law 14631
refl 14621
law 14633
subst 14630 14620 55 14632 14634
subst 14624 14625 193 14629 14635
addS 55 0
law 14637
subst 14619 14621 193 14636 14638
mulS 51 1
law 14640
subst 14616 14617 193 14639 14641
intro 14642
gen 14643
mp 14611 14614 14644
mp 57 14607 14645
intro 14646
= 8243 1
+ 14283 1
+ 14289 5
= 14650 1
= 14650 13
refl 14649
law 14653
subst 14652 14283 0 14294 14654
subst 14651 2 1 14263 14655
mulS 1 0
law 14657
subst 14648 14649 1 14656 14658
gen 14659
mp 54 14647 14660
intro 14661
* 0 193
= 14663 0
imp 49 14664
all 14665
* 0 0
= 14667 0
ind 49
mul0 0
law 14670
mp 14668 14669 14671
* 0 6
= 14673 1
+ 48 0
+ 14500 0
= 14676 1
add0 48
law 14678
subst 14677 48 0 1230 14679
mulS 0 1
law 14681
subst 14674 14675 0 14680 14682
intro 14683
gen 14684
mp 14666 14672 14685
mp 50 14662 14686
intro 14687
= 113 25
imp 14689 2101
= 128 8
= 127 5
imp 14691 14692
all 14693
spec 40 17 1230
spec 14694 5 14695
spec 14690 1 14696
= 135 1
= 13539 1
spec 14 5 10893
subst 14699 13 8 14700 1230
subst 14698 42 8 14701 13575
mp 36 14697 14702
intro 14703
gen 14704
gen 14705
gen 14706
mp 47 14688 14707
intro 14708
= 4168 13479
imp 14710 37
imp 38 14711
all 14712
= 10865 4710
imp 14714 104
ind 38
subst 14243 4710 1 10900 1230
subst 2054 10865 1 14717 13496
intro 14718
mp 14715 14716 14719
= 13534 9
inj 25 8
law 14722
+ 112 6
= 14724 1
subst 14725 13479 9 14482 1230
= 1 14724
addS 17 1
law 14728
refl 4168
law 14730
subst 14727 4168 13534 14729 14731
subst 13537 4168 9 14726 14732
mp 14721 14723 14733
mp 36 1230 14734
intro 14735
intro 14736
gen 14737
mp 14713 14720 14738
gen 14739
gen 14740
mp 41 14709 14741
intro 14742
+ 112 18
= 14744 1
+ 14358 5
= 14746 1
+ 8201 1
+ 17 112
+ 14749 1
= 14750 8954
spec 8149 17 8150
spec 14751 1 14752
= 14746 13
spec 5986 5 5987
refl 19
law 14756
subst 14754 18 8201 14755 14757
subst 14747 14748 31 14753 14758
= 1 14746
+ 14358 1
= 14761 8953
spec 8978 5 8979
spec 14762 1 14763
subst 14760 19 20 14764 14757
subst 14745 19 31 14759 14765
gen 14766
gen 14767
gen 14768
mp 35 14743 14769
intro 14770
+ 17 13
+ 135 17
= 1 14773
spec 8978 1 8979
spec 8148 5 14775
refl 26
law 14777
subst 14774 26 14772 14776 14778
= 14744 113
refl 20
law 14781
subst 14780 8 13 8459 14782
subst 14745 14772 26 14779 14783
subst 14747 20 26 14784 14764
gen 14785
gen 14786
gen 14787
mp 30 14771 14788
intro 14789
+ 18 193
+ 17 13479
= 14791 14792
imp 21 14793
all 14794
+ 8 0
+ 5 4710
= 14796 14797
ind 21
+ 18 0
= 14800 1
= 18 25
= 1 10865
refl 4710
law 14804
subst 14803 4710 1 10900 14805
refl 8
law 14807
subst 14802 1 4710 14806 14808
add0 8
law 14810
subst 14801 8 14797 14809 14811
mp 14798 14799 14812
+ 14358 6
= 14814 1
s 19
s 14746
= 14817 1
s 20
s 14744
= 14820 1
+ 17 9
+ 112 14433
= 14823 113
= 1 13491
subst 14825 13479 9 14482 13507
refl 14822
law 14827
subst 14824 9 13479 14826 14828
= 1 14823
addS 17 8
law 14831
subst 14830 14822 14819 14832 14828
subst 14821 14822 14792 14829 14833
= 14817 193
refl 14816
law 14836
subst 14835 19 20 1230 14837
subst 14818 14819 14792 14834 14838
addS 18 1
law 14840
subst 14815 14816 14792 14839 14841
intro 14842
gen 14843
mp 14795 14813 14844
gen 14845
gen 14846
mp 24 14790 14847
intro 14848
= 13479 10835
imp 14 14850
all 14851
= 4710 2
ind 14
+ 0 5
= 1 14855
refl 2
law 14857
subst 14856 2 1 14263 14858
subst 14241 1 2 14859 10900
mp 14853 14854 14860
= 14433 1
s 13
= 1 10838
spec 11 1 1230
spec 10 5 14865
subst 14864 10835 14863 14866 10912
= 14433 193
refl 9
law 14869
subst 14868 8 13 1230 14870
subst 14862 14863 10835 14867 14871
subst 13492 9 10835 14872 14482
intro 14873
gen 14874
mp 14852 14861 14875
gen 14876
mp 16 14849 14877
intro 14878
+ 6 193
s 13479
= 14880 14881
imp 10 14882
all 14883
+ 193 0
= 14885 10897
ind 10
+ 6 0
= 14888 1
subst 13430 1 4710 14806 13455
add0 193
law 14891
subst 14889 193 10897 14890 14892
mp 14886 14887 14893
+ 168 6
= 14895 1
s 7
s 10841
= 14898 1
s 9
s 14433
= 14901 193
refl 14900
law 14903
subst 14902 9 13479 14826 14904
= 14898 193
refl 14897
law 14907
subst 14906 7 9 1230 14908
subst 14899 14900 14881 14905 14909
addS 6 1
law 14911
subst 14896 14897 14881 14910 14912
intro 14913
gen 14914
mp 14884 14894 14915
gen 14916
mp 12 14879 14917
intro 14918
+ 0 193
= 14920 193
imp 3 14921
all 14922
= 4707 0
ind 3
mp 14924 14925 4709
+ 0 6
= 14927 1
s 2
s 14855
= 14930 193
refl 14929
law 14932
subst 14931 2 1 1230 14933
addS 0 1
law 14935
subst 14928 14929 193 14934 14936
intro 14937
gen 14938
mp 14923 14926 14939
mp 4 14919 14940"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n0) → False)) → False) → (n9 = (n8 + (Nat.succ n7)))) → (((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n0) → False)) → False) → False) → (n9 = n8)) → False)) → False))))))) → ((∀ n7 : Nat, (((n3 + n7) = n4) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n9 = (n8 + (Nat.succ n7)))) → (((((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n9 = n8)) → False)) → False))))))) → ((∀ n7 : Nat, (((n3 + n7) = n4) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → (n7 = (n6 + (Nat.succ n5)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → False) → (n7 = n6)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → False) → (n8 = n7))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → False) → (n8 = n7))))))))))))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))) → ((∃ n7 : Nat, ((n2 + n7) = n1)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n7) * n10) = n0)) → (n9 = (n8 + (Nat.succ n7)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) * n10) = n0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((n3 + n7) = n4))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) ∧ (∃ n8 : Nat, ((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))))) → (n7 = (n6 + (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) ∧ (∃ n8 : Nat, ((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))))) → False) → (n7 = n6)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → (n8 = (n7 + (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → False) → (n8 = n7))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → (n8 = (n7 + (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → False) → (n8 = n7))))))))))))) → (n2 = n3))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))) → ((∃ n7 : Nat, ((n2 + n7) = n1)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ n7) * n10) = n0)) ∧ (∃ n10 : Nat, ((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))))) → (n9 = (n8 + (Nat.succ n7)))) ∧ ((((∃ n10 : Nat, (((Nat.succ n7) * n10) = n0)) ∧ (∃ n10 : Nat, ((Nat.succ n7) = (((Nat.succ (Nat.succ 0)) * n10) + (Nat.succ 0))))) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((n3 + n7) = n4)))))))))))))))))) :=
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
