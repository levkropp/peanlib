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
v n1
+ 0 1
* 2 2
+ 3 0
s 4
v n0
+ 5 6
v n6
s 8
v n7
* 9 10
s 11
= 7 12
bot
imp 13 14
all 15
imp 16 14
v n8
* 6 12
+ 19 4
= 18 20
imp 21 14
all 22
imp 23 14
imp 24 14
imp 17 25
imp 26 14
v n4
s 28
+ 29 6
v n5
s 31
* 32 1
s 33
= 30 34
imp 35 14
all 36
imp 37 14
* 6 34
+ 39 28
= 0 40
imp 41 14
all 42
imp 43 14
imp 44 14
imp 38 45
imp 46 14
imp 47 14
imp 27 48
imp 49 14
imp 50 14
all 51
imp 52 14
imp 53 14
all 54
imp 55 14
v n3
s 57
+ 58 6
= 59 34
imp 60 14
all 61
imp 62 14
+ 39 57
= 0 64
imp 65 14
all 66
imp 67 14
imp 68 14
imp 63 69
imp 70 14
imp 71 14
imp 27 72
imp 73 14
imp 74 14
all 75
imp 76 14
imp 77 14
all 78
imp 79 14
= 1 6
imp 80 81
imp 56 82
all 83
all 84
all 85
all 86
all 87
all 88"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 5 1
= 25 5
imp 106 89
all 107
imp 108 89
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 89
all 116
imp 117 89
= 114 5
imp 119 89
all 120
imp 121 89
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 89
all 131
imp 132 89
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 89
all 138
imp 139 89
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 89
all 151
imp 152 89
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 89
all 163
imp 164 89
imp 109 165
all 166
all 167
= 7 5
imp 169 89
all 170
imp 171 89
imp 172 89
all 173
= 161 5
imp 175 89
all 176
imp 177 89
imp 105 89
imp 178 179
all 180
all 181
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 109 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
+ 128 113
s 208
+ 209 1
= 210 18
imp 211 89
all 212
imp 213 89
* 208 208
+ 215 128
s 216
+ 217 1
* 18 18
+ 219 17
= 218 220
imp 221 89
all 222
imp 223 89
imp 214 224
all 225
all 226
all 227
all 228
+ 113 17
* 230 230
+ 231 113
* 8 8
+ 233 5
= 232 234
= 230 8
imp 235 236
all 237
all 238
all 239
all 240
= 113 5
= 17 1
imp 243 89
imp 242 244
imp 245 89
imp 235 246
all 247
all 248
all 249
all 250
= 7 17
imp 252 89
all 253
imp 254 89
imp 192 255
all 256
all 257
s 128
+ 259 1
v n5
s 261
= 260 262
imp 263 89
all 264
imp 265 89
* 259 5
+ 267 113
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 196
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
s 113
= 161 282
imp 283 89
all 284
imp 285 89
* 282 1
+ 287 17
= 288 128
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
= 7 282
imp 296 89
all 297
imp 298 89
+ 287 5
= 300 128
imp 301 89
all 302
imp 303 89
imp 304 89
imp 299 305
imp 306 89
imp 307 105
imp 295 308
all 309
all 310
all 311
all 312
* 160 113
s 314
= 7 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 5
= 128 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
* 315 1
+ 329 5
= 330 128
imp 331 89
all 332
imp 333 89
imp 334 89
imp 319 335
imp 336 89
imp 328 337
all 338
all 339
all 340
all 341
* 282 128
s 343
= 161 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 17
= 261 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 7 344
imp 358 89
all 359
imp 360 89
+ 349 5
= 261 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 369 105
imp 357 370
all 371
all 372
all 373
all 374
all 375
s 220
+ 377 1
v n6
s 379
v n7
* 380 381
s 382
= 378 383
imp 384 89
all 385
imp 386 89
v n8
* 1 383
+ 389 220
= 388 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 387 395
imp 396 89
* 262 5
s 398
= 260 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 128
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 412 89
imp 397 413
imp 414 89
imp 415 89
all 416
imp 417 89
imp 418 89
all 419
imp 420 89
+ 282 1
= 422 399
imp 423 89
all 424
imp 425 89
+ 404 113
= 17 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 426 432
imp 433 89
imp 434 89
imp 397 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 105
imp 421 444
all 445
all 446
all 447
all 448
all 449
all 450
hyp
intro 452
= 113 17
s 388
v n9
* 455 456
s 457
= 378 458
imp 459 89
all 460
imp 461 89
v n10
* 1 458
+ 464 220
= 463 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 462 470
imp 471 89
+ 262 1
s 381
* 474 5
s 475
= 473 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 261
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 472 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
= 128 113
= 261 128
* 474 113
s 500
= 473 501
imp 502 89
all 503
imp 504 89
* 1 501
+ 506 261
= 128 507
imp 508 89
all 509
imp 510 89
imp 511 89
imp 505 512
imp 513 89
+ 380 1
= 515 501
imp 516 89
all 517
imp 518 89
+ 506 379
= 128 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 519 525
imp 526 89
+ 474 1
* 455 128
s 529
= 528 530
imp 531 89
all 532
imp 533 89
* 1 530
+ 535 381
= 261 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 534 541
imp 542 89
= 7 530
imp 544 89
all 545
imp 546 89
+ 535 5
= 261 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 547 553
imp 554 89
= 379 1
imp 555 556
imp 543 557
s 456
* 559 261
s 560
= 161 561
imp 562 89
all 563
imp 564 89
* 1 561
+ 566 17
= 379 567
imp 568 89
all 569
imp 570 89
imp 571 89
imp 565 572
imp 573 89
= 7 561
imp 575 89
all 576
imp 577 89
+ 566 5
= 379 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 578 584
imp 585 89
imp 586 105
imp 574 587
all 588
* 282 379
s 590
= 161 591
imp 592 89
all 593
imp 594 89
* 1 591
+ 596 17
= 381 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 595 602
imp 603 89
= 7 591
imp 605 89
all 606
imp 607 89
+ 596 5
= 381 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 608 614
imp 615 89
imp 616 105
imp 604 617
all 618
all 619
= 388 350
imp 621 89
all 622
imp 623 89
imp 624 89
imp 348 625
imp 626 89
= 388 362
imp 628 89
all 629
imp 630 89
imp 631 89
imp 361 632
imp 633 89
imp 634 105
imp 627 635
all 636
all 637
all 638
spec 375 113 452
spec 639 17 640
spec 620 379 641
spec 589 261 642
spec 558 128 643
mp 527 644 452
* 455 5
s 646
= 515 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 379
= 261 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
= 1 113
refl 17
law 662
subst 661 17 1 452 663
* 455 17
s 665
= 515 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 379
= 5 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 1 128
refl 113
law 681
subst 680 113 5 452 682
subst 679 5 113 683 452
subst 660 1 17 664 684
mp 514 645 685
intro 686
mp 243 452 452
intro 688
intro 689
mp 245 452 690
intro 691
dne 692
mp 243 687 693
intro 694
mp 242 452 452
intro 696
intro 697
mp 245 452 698
intro 699
dne 700
mp 242 695 701
intro 702
* 25 25
+ 704 17
= 216 705
= 128 17
= 113 1
imp 708 89
imp 707 709
imp 710 89
imp 706 711
+ 261 128
* 713 713
+ 714 261
= 715 234
= 261 5
= 128 1
imp 718 89
imp 717 719
imp 720 89
imp 716 721
all 722
+ 379 17
* 724 724
+ 725 379
= 726 234
= 379 5
imp 728 244
imp 729 89
imp 727 730
all 731
all 732
spec 250 113 452
spec 733 17 734
spec 723 5 735
spec 712 1 736
= 218 458
imp 738 89
all 739
imp 740 89
+ 464 216
= 463 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
s 715
+ 750 1
* 559 463
s 752
= 751 753
imp 754 89
all 755
imp 756 89
v n11
* 1 753
+ 759 715
= 758 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 757 765
imp 766 89
= 7 753
imp 768 89
all 769
imp 770 89
+ 759 5
= 758 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
= 216 1
imp 779 780
imp 767 781
s 463
* 783 758
s 784
= 161 785
imp 786 89
all 787
imp 788 89
v n12
* 1 785
+ 791 17
= 790 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 789 797
imp 798 89
= 7 785
imp 800 89
all 801
imp 802 89
+ 791 5
= 790 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 803 809
imp 810 89
imp 811 105
imp 799 812
all 813
* 282 790
s 815
= 161 816
imp 817 89
all 818
imp 819 89
v n13
* 1 816
+ 822 17
= 821 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 820 828
imp 829 89
= 7 816
imp 831 89
all 832
imp 833 89
+ 822 5
= 821 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 105
imp 830 843
all 844
all 845
v n14
= 847 350
imp 848 89
all 849
imp 850 89
imp 851 89
imp 348 852
imp 853 89
= 847 362
imp 855 89
all 856
imp 857 89
imp 858 89
imp 361 859
imp 860 89
imp 861 105
imp 854 862
all 863
all 864
all 865
spec 375 456 452
spec 866 388 867
spec 846 381 868
spec 814 232 869
spec 782 234 870
mp 749 871 452
mp 472 872 452
mp 235 737 873
mp 246 703 874
intro 875
mp 489 452 452
intro 877
intro 878
mp 491 452 879
intro 880
dne 881
mp 489 876 882
intro 883
mp 472 452 452
intro 885
intro 886
mp 491 452 887
intro 888
dne 889
mp 472 884 890
intro 891
mp 492 892 452
mp 499 452 893
intro 894
gen 895
mp 494 452 896
intro 897
dne 898
mp 498 452 899
intro 900
gen 901
mp 497 452 902
intro 903
dne 904
intro 905
mp 412 452 452
intro 907
intro 908
mp 414 452 909
intro 910
dne 911
mp 412 906 912
intro 913
mp 397 452 452
intro 915
intro 916
mp 414 452 917
intro 918
dne 919
mp 397 914 920
intro 921
mp 415 922 452
mp 454 452 923
intro 924
gen 925
mp 417 452 926
intro 927
dne 928
mp 37 452 929
intro 930
gen 931
mp 420 452 932
intro 933
dne 934
intro 935
intro 936
gen 937
gen 938
gen 939
gen 940
gen 941
gen 942
mp 451 453 943
intro 944
* 344 1
+ 946 5
= 947 261
imp 948 89
all 949
imp 950 89
imp 951 89
imp 361 952
imp 953 89
+ 946 17
= 955 261
imp 956 89
all 957
imp 958 89
imp 959 89
imp 348 960
imp 961 89
* 259 261
s 963
= 422 964
imp 965 89
all 966
imp 967 89
* 964 1
+ 969 113
= 970 379
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
= 7 964
imp 978 89
all 979
imp 980 89
+ 969 5
= 982 379
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 989 243
imp 977 990
* 262 379
s 992
= 161 993
imp 994 89
all 995
imp 996 89
* 993 1
+ 998 17
= 999 381
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
= 7 993
imp 1007 89
all 1008
imp 1009 89
+ 998 5
= 1011 381
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 105
imp 1006 1019
all 1020
= 288 388
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 286 1026
imp 1027 89
= 300 388
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 299 1033
imp 1034 89
imp 1035 105
imp 1028 1036
all 1037
all 1038
spec 312 128 452
spec 1039 314 1040
spec 1021 5 1041
spec 991 1 1042
* 1 964
+ 1044 5
= 379 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 981 1050
imp 1051 89
imp 1052 989
* 160 379
s 1054
= 7 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 5
= 381 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
* 1055 1
+ 1069 5
= 1070 381
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1059 1075
imp 1076 89
imp 1068 1077
all 1078
= 388 321
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 319 1084
imp 1085 89
= 330 388
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 319 1091
imp 1092 89
imp 1086 1093
all 1094
all 1095
spec 341 128 452
spec 1096 113 1097
spec 1079 17 1098
spec 1053 5 1099
mp 357 1100 452
mp 962 1043 1101
spec 1053 1 1099
mp 369 1103 452
mp 954 1102 1104
intro 1105
intro 1106
gen 1107
gen 1108
gen 1109
gen 1110
gen 1111
mp 376 945 1112
intro 1113
mp 319 452 452
intro 1115
intro 1116
mp 327 452 1117
intro 1118
dne 1119
mp 319 452 1120
mp 325 452 452
intro 1122
intro 1123
mp 327 452 1124
intro 1125
dne 1126
spec 957 1 452
* 344 5
+ 1129 17
= 1130 1
= 1 261
refl 128
law 1133
subst 1132 128 321 452 1134
= 1130 42
= 946 349
spec 66 315 452
spec 1137 1 1138
refl 330
law 1140
subst 1136 329 320 1139 1141
subst 1131 321 128 1135 1142
mp 331 1128 1143
intro 1144
mp 959 452 1145
intro 1146
gen 1147
mp 324 1127 1148
intro 1149
dne 1150
mp 334 1121 1151
intro 1152
intro 1153
gen 1154
gen 1155
gen 1156
gen 1157
mp 342 1114 1158
intro 1159
imp 272 89
all 1161
+ 267 17
= 268 1163
+ 1 128
+ 1 113
= 1165 1166
imp 1167 498
+ 1 261
= 1169 13
imp 1170 717
all 1171
spec 46 113 452
spec 1172 17 1173
spec 1168 267 1174
* 262 17
+ 1176 128
= 1177 1
* 262 1
+ 1179 113
+ 1176 113
= 1180 1181
= 1 5
= 1 17
= 8 113
imp 1185 89
all 1186
imp 1187 89
imp 1188 243
imp 122 1189
spec 206 5 452
spec 1190 1 1191
= 422 262
imp 1193 89
all 1194
imp 1195 89
= 260 380
imp 1197 89
all 1198
imp 1199 89
+ 398 113
= 1201 379
+ 1179 128
= 1203 379
imp 1204 196
imp 1202 1205
imp 1200 1206
= 473 474
imp 1208 89
all 1209
imp 1210 89
* 380 5
+ 1212 128
= 1213 381
* 380 1
+ 1215 261
= 1216 381
imp 1217 196
imp 1214 1218
imp 1211 1219
all 1220
= 515 455
imp 1222 89
all 1223
imp 1224 89
+ 475 261
= 1226 388
* 474 1
+ 1228 17
= 1229 388
imp 1230 196
imp 1227 1231
imp 1225 1232
all 1233
all 1234
= 260 559
imp 1236 89
all 1237
imp 1238 89
+ 646 113
= 1240 456
* 455 1
+ 1242 17
= 1243 456
imp 1244 196
imp 1241 1245
imp 1239 1246
all 1247
all 1248
all 1249
= 268 463
= 271 463
imp 1252 196
imp 1251 1253
imp 266 1254
all 1255
all 1256
all 1257
all 1258
spec 280 261 452
spec 1259 128 1260
spec 1250 17 1261
spec 1235 113 1262
spec 1221 1 1263
spec 1207 5 1264
mp 1196 1265 452
mp 272 1266 452
mp 269 1267 452
mp 109 1192 1268
= 473 380
imp 1270 89
all 1271
imp 1272 89
= 1177 379
= 1180 379
imp 1275 1188
imp 1274 1276
imp 1273 1277
= 515 474
imp 1279 89
all 1280
imp 1281 89
+ 1212 261
= 1283 381
+ 1215 128
= 1285 381
imp 1286 196
imp 1284 1287
imp 1282 1288
all 1289
= 528 455
imp 1291 89
all 1292
imp 1293 89
+ 475 379
= 1295 388
imp 1296 1231
imp 1294 1297
all 1298
all 1299
spec 1250 113 1261
spec 1300 17 1301
spec 1290 5 1302
spec 1278 1 1303
mp 266 1304 452
mp 269 1305 452
mp 272 1306 452
mp 196 1269 1307
refl 5
law 1309
subst 1184 5 1 1308 1310
refl 1
law 1312
subst 1183 1 5 1311 1313
refl 1163
law 1315
subst 1182 5 1 1314 1316
= 1 1201
refl 271
law 1319
subst 1318 271 261 452 1320
subst 556 271 1163 1317 1321
subst 1178 261 1163 1322 452
mp 1164 1175 1323
mp 454 452 1324
intro 1325
gen 1326
mp 1162 452 1327
intro 1328
dne 1329
mp 37 452 1330
intro 1331
gen 1332
mp 291 452 1333
intro 1334
dne 1335
intro 1336
mp 304 452 452
intro 1338
intro 1339
mp 306 452 1340
intro 1341
dne 1342
mp 304 1337 1343
intro 1344
mp 299 452 452
intro 1346
intro 1347
mp 306 452 1348
intro 1349
dne 1350
mp 299 1345 1351
intro 1352
mp 307 1353 452
intro 1354
mp 292 452 452
intro 1356
intro 1357
mp 294 452 1358
intro 1359
dne 1360
mp 292 1355 1361
intro 1362
mp 286 452 452
intro 1364
intro 1365
mp 294 452 1366
intro 1367
dne 1368
mp 286 1363 1369
intro 1370
mp 295 1371 452
intro 1372
intro 1373
gen 1374
gen 1375
gen 1376
gen 1377
mp 313 1160 1378
intro 1379
s 1177
+ 1381 1
= 1382 1177
imp 1383 89
all 1384
imp 1385 89
spec 173 268 452
+ 1201 1
= 1388 1177
imp 1389 89
all 1390
imp 1391 89
= 1382 1201
imp 1393 89
all 1394
imp 1395 89
* 380 113
+ 1397 261
s 1398
+ 1399 1
* 380 17
+ 1401 128
= 1400 1402
imp 1403 89
all 1404
imp 1405 89
+ 1402 1
= 1407 5
imp 1408 89
all 1409
imp 1410 89
= 1400 5
imp 1412 89
all 1413
imp 1414 89
imp 1411 1415
imp 1406 1416
* 474 128
+ 1418 379
s 1419
+ 1420 1
= 1421 17
imp 1422 89
all 1423
imp 1424 89
= 1421 5
imp 1426 89
all 1427
imp 1428 89
imp 109 1429
imp 1425 1430
all 1431
s 268
spec 126 1433 452
spec 1432 271 1434
spec 1417 268 1435
+ 1176 262
+ 1437 1
= 1438 1201
imp 1439 89
all 1440
imp 1441 89
= 1382 1437
imp 1443 89
all 1444
imp 1445 89
+ 1397 380
= 1400 1447
imp 1448 89
all 1449
imp 1450 89
+ 1447 1
= 1452 5
imp 1453 89
all 1454
imp 1455 89
imp 1456 1415
imp 1451 1457
+ 267 259
spec 1432 1459 1434
spec 1458 271 1460
+ 1176 259
+ 1462 1
= 1463 1437
imp 1464 89
all 1465
imp 1466 89
= 1382 1462
imp 1468 89
all 1469
imp 1470 89
+ 1397 262
= 1400 1472
imp 1473 89
all 1474
imp 1475 89
+ 1472 1
= 1477 5
imp 1478 89
all 1479
imp 1480 89
imp 1481 1415
imp 1476 1482
+ 267 282
spec 1432 1484 1434
spec 1483 1459 1485
= 1433 1484
= 1381 1
imp 1488 1415
spec 111 1433 452
spec 1489 1484 1490
= 1 1462
addS 267 113
law 1493
refl 1484
law 1495
subst 1492 1484 1433 1494 1496
mp 1487 1491 1497
mp 1471 1486 1498
+ 1176 1
= 1500 1176
imp 1501 89
all 1502
imp 1503 89
+ 1397 1
= 1505 1397
imp 1506 89
all 1507
imp 1508 89
= 473 5
imp 1510 89
all 1511
imp 1512 89
+ 1397 5
= 1477 1514
imp 1515 89
all 1516
imp 1517 89
imp 1513 1518
imp 1509 1519
+ 1418 1
= 1521 1418
imp 1522 89
all 1523
imp 1524 89
+ 1418 17
+ 1526 1
+ 1418 5
= 1527 1528
imp 1529 89
all 1530
imp 1531 89
imp 109 1532
imp 1525 1533
all 1534
* 455 261
+ 1536 1
= 1537 113
imp 1538 89
all 1539
imp 1540 89
+ 1536 17
+ 1542 1
= 1543 136
imp 1544 89
all 1545
imp 1546 89
imp 109 1547
imp 1541 1548
all 1549
all 1550
spec 145 267 452
spec 1551 267 1552
spec 1535 282 1553
spec 1520 259 1554
spec 92 267 452
mp 1504 1555 1556
mp 266 1557 452
mp 1467 1499 1558
mp 1446 1461 1559
+ 398 1
= 1561 1201
imp 1562 89
all 1563
imp 1564 89
= 1438 398
imp 1566 89
all 1567
imp 1568 89
= 1452 1401
imp 1570 89
all 1571
imp 1572 89
+ 1401 1
= 1574 5
imp 1575 89
all 1576
imp 1577 89
imp 1578 1456
imp 1573 1579
+ 1418 474
+ 1581 1
= 1582 17
imp 1583 89
all 1584
imp 1585 89
= 1582 5
imp 1587 89
all 1588
imp 1589 89
imp 109 1590
imp 1586 1591
all 1592
spec 126 1459 452
spec 1593 270 1594
spec 1580 271 1595
* 262 160
+ 1597 1
= 1598 398
imp 1599 89
all 1600
imp 1601 89
= 1438 1597
imp 1603 89
all 1604
imp 1605 89
* 380 282
= 1452 1607
imp 1608 89
all 1609
imp 1610 89
+ 1607 1
= 1612 5
imp 1613 89
all 1614
imp 1615 89
imp 1616 1456
imp 1611 1617
* 259 6
spec 1593 1619 1594
spec 1618 270 1620
= 1459 1619
= 1437 1
imp 1623 1456
spec 111 1459 452
spec 1624 1619 1625
= 1 1597
mulS 259 5
law 1628
refl 1619
law 1630
subst 1627 1619 1459 1629 1631
mp 1622 1626 1632
mp 1606 1621 1633
= 473 262
imp 1635 89
all 1636
imp 1637 89
= 515 380
imp 1639 89
all 1640
imp 1641 89
= 422 5
imp 1643 89
all 1644
imp 1645 89
= 1612 1212
imp 1647 89
all 1648
imp 1649 89
imp 1646 1650
imp 1642 1651
= 528 474
imp 1653 89
all 1654
imp 1655 89
* 474 17
+ 1657 1
= 1658 475
imp 1659 89
all 1660
imp 1661 89
imp 109 1662
imp 1656 1663
all 1664
+ 455 1
= 1666 113
imp 1667 89
all 1668
imp 1669 89
+ 665 1
= 1671 149
imp 1672 89
all 1673
imp 1674 89
imp 109 1675
imp 1670 1676
all 1677
all 1678
spec 158 259 452
spec 1679 259 1680
spec 1665 6 1681
spec 1652 1 1682
spec 92 259 452
mp 1638 1683 1684
mp 178 1685 452
mp 1602 1634 1686
mp 1569 1596 1687
= 271 271
spec 1563 17 452
mp 1689 1690 1320
intro 1691
mp 1565 1688 1692
mp 1442 1560 1693
mp 1396 1436 1694
= 271 268
= 1201 1
imp 1697 1411
spec 111 271 452
spec 1698 268 1699
= 1 1177
refl 268
law 1702
subst 1701 268 261 452 1703
subst 1697 261 268 1704 452
mp 1696 1700 1705
mp 1392 1695 1706
mp 1386 1387 1707
intro 1708
imp 196 89
spec 257 1 452
spec 256 5 1711
mp 1710 1712 452
mp 178 1709 1713
intro 1714
dne 1715
intro 1716
intro 1717
intro 1718
gen 1719
gen 1720
gen 1721
gen 1722
gen 1723
gen 1724
mp 281 1380 1725
intro 1726
imp 1183 89
spec 202 1 452
spec 201 5 1729
imp 122 89
imp 1731 1188
spec 198 5 452
spec 1732 1 1733
mp 192 1734 452
mp 196 1730 1735
imp 243 122
spec 111 5 452
spec 1737 1 1738
subst 1183 1 5 452 1313
mp 105 1739 1740
mp 109 452 1741
intro 1742
mp 1728 1736 1743
intro 1744
gen 1745
gen 1746
mp 258 1727 1747
intro 1748
= 230 114
= 1166 13
imp 1751 242
= 1165 13
= 128 5
imp 1753 1754
all 1755
spec 46 17 452
spec 1756 1 1757
spec 1752 113 1758
= 208 1
+ 128 5
= 13 1761
subst 1184 5 113 683 1310
refl 114
law 1764
subst 1762 113 5 1763 1765
subst 1760 8 114 1766 452
mp 1750 1759 1767
mp 243 696 1768
intro 1769
intro 1770
+ 231 5
= 232 1772
= 1165 42
imp 1774 707
spec 1172 5 1173
spec 1775 231 1776
* 1 1
+ 1778 17
+ 215 17
= 1779 1780
= 1 18
= 1 208
refl 230
law 1784
subst 1783 230 8 452 1785
refl 8
law 1787
subst 1782 8 230 1786 1788
refl 1772
law 1790
subst 1781 230 8 1789 1791
subst 780 234 1772 1792 452
mp 1773 1777 1793
mp 242 1771 1794
intro 1795
= 208 25
imp 706 1797
= 713 8
imp 716 1799
all 1800
= 724 8
imp 727 1802
all 1803
all 1804
spec 240 113 452
spec 1805 17 1806
spec 1801 5 1807
spec 1798 1 1808
mp 235 1809 452
mp 236 1796 1810
intro 1811
gen 1812
gen 1813
gen 1814
gen 1815
mp 251 1749 1816
intro 1817
+ 208 1
= 1819 18
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
= 234 232
= 378 216
imp 1826 89
all 1827
imp 1828 89
s 232
+ 1830 1
= 1831 5
imp 1832 89
all 1833
imp 1834 89
= 220 1
imp 1836 89
imp 1835 1837
spec 181 234 452
spec 1838 232 1839
s 18
+ 1841 1
= 1842 208
imp 1843 89
all 1844
imp 1845 89
s 230
+ 1847 1
+ 261 5
= 1848 1849
imp 1850 89
all 1851
imp 1852 89
* 1849 1849
+ 1854 261
= 1831 1855
imp 1856 89
all 1857
imp 1858 89
imp 1853 1859
+ 261 113
s 1861
+ 1862 1
= 1863 18
imp 1864 89
all 1865
imp 1866 89
* 1861 1861
+ 1868 261
s 1869
+ 1870 1
= 1871 220
imp 1872 89
all 1873
imp 1874 89
imp 1867 1875
all 1876
all 1877
spec 228 5 452
spec 1878 1 1879
spec 226 113 1880
spec 1860 17 1881
= 8 230
imp 1883 89
= 19 208
imp 1885 89
all 1886
imp 1887 89
+ 230 1
= 1889 5
imp 1890 89
all 1891
imp 1892 89
= 18 1
imp 1894 89
= 1848 5
imp 1896 89
all 1897
imp 1898 89
imp 1895 1899
imp 1893 1900
spec 202 8 452
spec 1901 230 1902
+ 713 1
= 1904 5
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
= 8 713
imp 1910 89
all 1911
imp 1912 89
imp 1909 1913
spec 198 230 452
spec 1914 8 1915
mp 1824 1916 452
mp 1888 1903 1917
subst 1782 8 230 452 1788
mp 236 452 1919
intro 1920
mp 1884 1918 1921
mp 1846 1882 1922
mp 1829 1840 1923
= 1 216
refl 232
law 1926
subst 1925 232 234 452 1927
mp 1825 1924 1928
mp 89 452 1929
intro 1930
= 751 5
imp 1932 89
all 1933
imp 1934 89
imp 780 89
imp 1935 1936
spec 181 232 452
spec 1937 234 1938
s 713
+ 1940 1
= 1941 136
imp 1942 89
all 1943
imp 1944 89
* 136 136
+ 1946 113
= 751 1947
imp 1948 89
all 1949
imp 1950 89
imp 1945 1951
+ 379 261
s 1953
+ 1954 1
= 1955 18
imp 1956 89
all 1957
imp 1958 89
* 1953 1953
+ 1960 379
s 1961
+ 1962 1
= 1963 220
imp 1964 89
all 1965
imp 1966 89
imp 1959 1967
all 1968
+ 381 113
s 1970
+ 1971 1
= 1972 18
imp 1973 89
all 1974
imp 1975 89
* 1970 1970
+ 1977 381
s 1978
+ 1979 1
= 1980 220
imp 1981 89
all 1982
imp 1983 89
imp 1976 1984
all 1985
all 1986
spec 228 113 452
spec 1987 17 1988
spec 1969 5 1989
spec 1952 1 1990
imp 236 89
imp 1760 89
= 1941 5
imp 1994 89
all 1995
imp 1996 89
imp 1993 1997
imp 1908 1998
spec 202 230 452
spec 1999 8 2000
mp 1823 2001 452
mp 1992 2002 452
mp 214 1991 2003
mp 224 1939 2004
mp 235 2005 452
mp 89 452 2006
intro 2007
mp 1824 1931 2008
intro 2009
dne 2010
intro 2011
dne 2012
intro 2013
gen 2014
gen 2015
gen 2016
gen 2017
mp 241 1818 2018
intro 2019
+ 215 208
s 2021
+ 2022 1
= 2023 220
imp 2024 89
all 2025
imp 2026 89
= 218 2022
imp 2028 89
all 2029
imp 2030 89
+ 714 713
s 2032
= 751 2033
imp 2034 89
all 2035
imp 2036 89
+ 2033 1
= 2038 5
imp 2039 89
all 2040
imp 2041 89
imp 2042 1935
imp 2037 2043
= 1963 17
imp 2045 89
all 2046
imp 2047 89
= 1963 5
imp 2049 89
all 2050
imp 2051 89
imp 109 2052
imp 2048 2053
all 2054
+ 231 230
s 2056
spec 126 1830 452
spec 2055 2057 2058
spec 2044 234 2059
+ 216 1
= 2061 2021
imp 2062 89
all 2063
imp 2064 89
+ 715 1
= 2066 5
imp 2067 89
all 2068
imp 2069 89
= 751 6
imp 2071 89
all 2072
imp 2073 89
imp 2070 2074
spec 167 232 452
spec 2075 2056 2076
= 129 208
imp 2078 89
all 2079
imp 2080 89
+ 215 1
= 2082 215
imp 2083 89
all 2084
imp 2085 89
+ 714 1
= 2087 714
imp 2088 89
all 2089
imp 2090 89
+ 261 1
= 2092 5
imp 2093 89
all 2094
imp 2095 89
+ 714 5
= 2066 2097
imp 2098 89
all 2099
imp 2100 89
imp 2096 2101
imp 2091 2102
+ 1960 1
= 2104 1960
imp 2105 89
all 2106
imp 2107 89
+ 1960 17
+ 2109 1
+ 1960 5
= 2110 2111
imp 2112 89
all 2113
imp 2114 89
imp 109 2115
imp 2108 2116
all 2117
+ 381 379
* 2119 2119
+ 2120 1
= 2121 113
imp 2122 89
all 2123
imp 2124 89
+ 2120 17
+ 2126 1
= 2127 136
imp 2128 89
all 2129
imp 2130 89
imp 109 2131
imp 2125 2132
all 2133
all 2134
spec 145 231 452
spec 2135 231 2136
spec 2118 113 2137
spec 2103 230 2138
spec 92 231 452
mp 2086 2139 2140
= 2092 1849
imp 2142 89
all 2143
imp 2144 89
spec 103 113 452
spec 2145 17 2146
mp 2081 2141 2147
mp 2065 2077 2148
mp 2031 2060 2149
* 209 209
+ 2151 1
= 2152 220
imp 2153 89
all 2154
imp 2155 89
= 2023 2151
imp 2157 89
all 2158
imp 2159 89
* 1940 1940
= 2038 2161
imp 2162 89
all 2163
imp 2164 89
+ 2161 1
= 2166 5
imp 2167 89
all 2168
imp 2169 89
imp 2170 2042
imp 2165 2171
+ 1960 1953
s 2173
+ 2174 1
= 2175 17
imp 2176 89
all 2177
imp 2178 89
= 2175 5
imp 2180 89
all 2181
imp 2182 89
imp 109 2183
imp 2179 2184
all 2185
* 1847 1847
spec 126 2057 452
spec 2186 2187 2188
spec 2172 234 2189
+ 2057 230
= 2191 2187
spec 2158 230 452
+ 2022 208
= 2194 1
* 17 17
* 17 113
* 113 113
+ 113 2198
+ 113 2199
+ 2197 2200
+ 2197 2201
+ 2196 2202
+ 17 2203
+ 17 2204
+ 51 2205
= 1 2151
= 2151 1
+ 17 113
+ 51 2209
* 2210 2210
+ 113 128
+ 51 2212
* 2213 2213
= 2214 1
+ 2197 2199
+ 2197 2216
+ 2196 2217
+ 17 2218
+ 2210 2219
* 113 128
* 128 128
+ 128 2222
+ 2221 2223
+ 2221 2224
+ 2198 2225
+ 113 2226
+ 2213 2227
= 2228 1
+ 2209 2219
+ 51 2230
+ 2212 2227
+ 51 2232
+ 51 1
= 2233 2234
= 2232 1
+ 113 2219
+ 17 2237
+ 128 2227
+ 113 2239
= 2240 114
= 2239 1
+ 113 2218
+ 17 2243
+ 128 2226
+ 113 2245
= 2246 114
= 2245 1
+ 113 2217
+ 2196 2249
+ 128 2225
+ 2198 2251
+ 2198 1
= 2252 2253
= 2251 1
+ 113 2216
+ 2197 2256
+ 128 2224
+ 2221 2258
+ 2221 1
= 2259 2260
+ 128 2260
+ 2221 129
= 2262 2263
+ 261 8
+ 5 2092
= 2265 2266
all 2267
spec 34 113 452
spec 2268 2197 2269
spec 2264 2199 2270
refl 2257
law 2272
subst 2261 2256 2201 2271 2273
spec 2264 2216 2270
subst 2255 2257 2202 2274 2275
refl 2250
law 2277
subst 2254 2249 2202 2276 2278
+ 128 2253
+ 2198 129
= 2280 2281
spec 2268 2196 2269
spec 2282 2217 2283
subst 2248 2250 2203 2279 2284
refl 2244
law 2286
subst 2247 2243 2203 2285 2287
+ 128 114
+ 113 129
= 2289 2290
spec 2268 17 2269
spec 2291 2218 2292
subst 2242 2244 2204 2288 2293
refl 2238
law 2295
subst 2241 2237 2204 2294 2296
+ 2212 1
= 2298 2290
+ 1761 1
+ 128 8
= 2300 2301
all 2302
spec 23 17 452
spec 2303 113 2304
spec 2299 2219 2305
subst 2236 2238 2205 2297 2306
refl 2231
law 2308
subst 2235 2230 2205 2307 2309
+ 2213 1
+ 51 2298
= 2311 2312
+ 51 5
+ 2314 1
+ 51 8
= 2315 2316
all 2317
spec 23 51 452
spec 2318 2209 2319
spec 2313 2219 2320
subst 2229 2231 2206 2310 2321
* 51 2210
* 2209 2210
+ 2323 2324
* 51 2213
* 2212 2213
+ 2326 2327
= 2328 1
+ 2210 2324
+ 2213 2327
= 2331 2311
= 2327 1
+ 2196 2197
+ 17 2334
+ 2335 2216
+ 2198 2221
+ 113 2337
+ 2338 2224
= 2339 1
+ 2334 2216
+ 17 2341
+ 2337 2224
+ 113 2343
= 2344 114
+ 2337 1
+ 2198 2260
= 2346 2347
+ 2222 5
+ 2349 1
+ 2222 8
= 2350 2351
all 2352
spec 23 2196 452
spec 2353 2197 2354
spec 2348 2216 2355
refl 2342
law 2357
subst 2345 2341 2218 2356 2358
+ 2338 1
+ 113 2346
= 2360 2361
spec 2303 2334 2304
spec 2362 2216 2363
subst 2340 2342 2219 2359 2364
* 17 2210
* 113 2210
+ 2366 2367
* 113 2213
* 128 2213
+ 2369 2370
= 2371 1
+ 2335 2367
+ 2338 2370
= 2374 2360
= 2370 1
+ 2197 2198
+ 113 2377
spec 2264 2198 2270
* 113 51
* 113 2209
+ 2380 2381
* 128 51
* 128 2212
+ 2383 2384
= 2385 1
+ 113 2381
+ 128 2384
= 2388 129
= 2384 1
* 113 17
+ 2391 2198
* 128 113
+ 2393 2222
+ 1 2222
= 2394 2395
* 128 1
* 1 128
= 2397 2398
spec 66 113 452
spec 2399 17 2400
refl 2392
law 2402
subst 2396 2391 2197 2401 2403
* 128 114
+ 2393 2397
= 2405 2406
* 261 8
* 261 5
* 261 1
+ 2409 2410
= 2408 2411
all 2412
spec 74 113 452
spec 2413 17 2414
spec 2407 113 2415
subst 2390 2392 2377 2404 2416
refl 2387
law 2418
subst 2389 2381 2377 2417 2419
+ 1 2384
= 2385 2421
spec 53 113 452
refl 2382
law 2424
subst 2422 2380 113 2423 2425
subst 2386 2387 2378 2420 2426
* 128 2234
+ 2383 2397
= 2428 2429
spec 2413 51 2414
spec 2430 2209 2431
subst 2376 2382 2378 2427 2432
subst 2376 2378 2216 2379 2433
refl 2373
law 2435
subst 2375 2367 2216 2434 2436
+ 1 2370
= 2371 2438
= 2369 1
* 17 51
* 17 2209
+ 2441 2442
* 113 2212
+ 2380 2444
= 2445 1
+ 17 2442
+ 113 2444
= 2448 114
* 113 114
* 113 1
+ 2198 2451
= 2450 2452
* 128 8
* 128 5
+ 2455 2397
= 2454 2456
all 2457
spec 74 17 452
spec 2458 17 2459
spec 2453 113 2460
refl 2447
law 2462
subst 2449 2442 2334 2461 2463
+ 1 2444
= 2445 2465
spec 53 17 452
refl 2443
law 2468
subst 2466 2441 17 2467 2469
subst 2446 2447 2335 2464 2470
* 113 2234
+ 2380 2451
= 2472 2473
spec 2458 51 2459
spec 2474 2209 2475
subst 2440 2443 2335 2471 2476
refl 2368
law 2478
subst 2439 2366 2335 2477 2479
subst 2372 2373 2336 2437 2480
* 2212 1
+ 2451 2397
= 2482 2483
* 1761 1
+ 2397 59
= 2485 2486
all 2487
spec 80 17 452
spec 2488 113 2489
spec 2484 2210 2490
subst 2333 2368 2336 2481 2491
subst 2333 2336 2219 2365 2492
refl 2330
law 2494
subst 2332 2324 2219 2493 2495
+ 1 2327
= 2328 2497
= 2326 1
* 51 51
* 51 2209
+ 2500 2501
* 51 2212
+ 2500 2503
= 2504 1
+ 51 2501
+ 51 2503
= 2507 2234
= 2503 1
* 51 17
* 51 113
+ 2510 2511
* 51 128
+ 2511 2513
= 2514 1
+ 17 2511
+ 113 2513
= 2517 114
spec 56 113 452
refl 2516
law 2520
subst 2518 2511 113 2519 2521
+ 1 2513
= 2514 2523
spec 56 17 452
refl 2512
law 2526
subst 2524 2510 17 2525 2527
subst 2515 2516 2209 2522 2528
* 51 114
+ 2511 55
= 2530 2531
* 51 8
* 51 5
+ 2534 55
= 2533 2535
all 2536
spec 74 51 452
spec 2537 17 2538
spec 2532 113 2539
subst 2509 2512 2209 2529 2540
refl 2506
law 2542
subst 2508 2501 2209 2541 2543
+ 1 2503
= 2504 2545
spec 56 51 452
refl 2502
law 2548
subst 2546 2500 51 2547 2549
subst 2505 2506 2210 2544 2550
* 51 2234
+ 2500 55
= 2552 2553
spec 2537 51 2538
spec 2554 2209 2555
subst 2499 2502 2210 2551 2556
refl 2325
law 2558
subst 2498 2323 2210 2557 2559
subst 2329 2330 2220 2496 2560
* 2213 1
+ 55 2482
= 2562 2563
* 2314 1
+ 55 59
= 2565 2566
all 2567
spec 80 51 452
spec 2568 2209 2569
spec 2564 2210 2570
subst 2215 2325 2220 2561 2571
subst 2215 2220 2206 2322 2572
* 2210 1847
* 2213 209
= 2575 2562
= 209 1
+ 2209 51
+ 2212 51
= 2579 1
+ 51 113
+ 17 2581
+ 113 2234
+ 51 114
= 2583 2584
+ 5 129
= 2301 2586
all 2587
spec 34 17 452
spec 2588 51 2589
spec 2585 113 2590
+ 113 51
+ 17 2592
+ 128 51
+ 113 2594
= 2595 114
= 129 1165
spec 15 113 452
spec 2597 51 2598
refl 2593
law 2600
subst 2596 2592 2581 2599 2601
spec 2299 51 2305
subst 2580 2593 2582 2602 2603
subst 2580 2582 2210 2591 2604
s 2209
= 1 2579
+ 2209 0
s 2608
+ 2212 0
s 2610
= 2611 185
add0 2209
law 2613
refl 2609
law 2615
subst 2612 2608 2209 2614 2616
addS 2209 0
law 2618
subst 2580 2609 2606 2617 2619
refl 2578
law 2621
subst 2607 2578 2606 2620 2622
= 209 185
spec 2597 17 2598
refl 1847
law 2626
subst 2624 230 2209 2625 2627
subst 2577 2606 2578 2623 2628
subst 2577 2578 2210 2605 2629
refl 2574
law 2631
subst 2576 1847 2210 2630 2632
* 1 209
= 2151 2634
refl 2187
law 2636
subst 2635 1847 2210 2630 2637
subst 2208 2574 2211 2633 2638
subst 2208 2211 2206 2573 2639
subst 2207 2187 2206 2640 2637
+ 51 2219
+ 2642 2209
+ 51 2227
+ 2644 2212
= 2645 1
+ 2219 2209
+ 51 2647
+ 2227 2212
+ 51 2649
= 2650 2234
= 2649 1
+ 2218 2209
+ 17 2653
+ 2226 2212
+ 113 2655
= 2656 114
= 2655 1
+ 17 2202
+ 2196 2659
+ 2198 114
+ 113 2253
= 2661 2662
+ 2222 1
+ 5 2664
= 2351 2665
all 2666
spec 34 2196 452
spec 2667 17 2668
spec 2663 2202 2669
+ 2217 2209
+ 2196 2671
+ 2225 2212
+ 2198 2673
= 2674 2253
= 2673 1
+ 17 2201
+ 2197 2677
+ 2221 114
+ 113 2260
= 2679 2680
* 128 261
+ 2682 8
+ 2682 1
+ 5 2684
= 2683 2685
all 2686
spec 34 2197 452
spec 2687 17 2688
spec 2681 2201 2689
+ 2216 2209
+ 2197 2691
+ 2224 2212
+ 2221 2693
= 2694 2260
= 2693 1
+ 17 2200
+ 2197 2697
spec 2681 2200 2689
+ 2199 2209
+ 2197 2700
+ 2223 2212
+ 2221 2702
= 2703 2260
= 2702 1
+ 17 2199
+ 113 2706
spec 2291 2199 2292
+ 2198 2209
+ 113 2709
+ 2222 2212
+ 128 2711
= 2712 129
= 2711 1
+ 2198 113
+ 17 2715
+ 2222 128
+ 113 2717
= 2718 114
= 2664 2395
spec 15 2198 452
spec 2720 113 2721
refl 2716
law 2723
subst 2719 2715 2199 2722 2724
+ 2222 114
+ 113 2664
= 2726 2727
* 261 261
+ 2729 8
+ 2729 1
+ 5 2731
= 2730 2732
all 2733
spec 34 2198 452
spec 2734 17 2735
spec 2728 113 2736
subst 2714 2716 2706 2725 2737
refl 2710
law 2739
subst 2713 2709 2706 2738 2740
+ 2223 1
+ 128 2664
= 2742 2743
+ 1849 1
= 2745 2265
all 2746
spec 23 113 452
spec 2747 2198 2748
spec 2744 2209 2749
subst 2705 2710 2707 2741 2750
subst 2705 2707 2697 2708 2751
refl 2701
law 2753
subst 2704 2700 2697 2752 2754
+ 2224 1
+ 2221 2742
= 2756 2757
+ 2682 5
+ 2759 1
= 2760 2683
all 2761
spec 23 2197 452
spec 2762 2199 2763
spec 2758 2209 2764
subst 2696 2701 2698 2755 2765
subst 2696 2698 2677 2699 2766
refl 2692
law 2768
subst 2695 2691 2677 2767 2769
+ 2225 1
+ 2221 2756
= 2771 2772
spec 2762 2216 2763
spec 2773 2209 2774
subst 2676 2692 2678 2770 2775
subst 2676 2678 2659 2690 2776
refl 2672
law 2778
subst 2675 2671 2659 2777 2779
+ 2226 1
+ 2198 2771
= 2781 2782
spec 2353 2217 2354
spec 2783 2209 2784
subst 2658 2672 2660 2780 2785
subst 2658 2660 2204 2670 2786
refl 2654
law 2788
subst 2657 2653 2204 2787 2789
+ 2227 1
+ 113 2781
= 2791 2792
spec 2303 2218 2304
spec 2793 2209 2794
subst 2652 2654 2205 2790 2795
refl 2648
law 2797
subst 2651 2647 2205 2796 2798
+ 2644 1
+ 51 2791
= 2800 2801
spec 2318 2219 2319
spec 2802 2209 2803
subst 2646 2648 2206 2799 2804
+ 2642 230
+ 2644 208
= 2807 2800
refl 2806
law 2809
subst 2808 230 2209 2625 2810
+ 1 208
= 2194 2812
= 2022 1
+ 2219 51
+ 2227 51
= 2816 1
+ 51 2218
+ 17 2818
spec 2585 2218 2590
+ 2218 51
+ 17 2821
+ 2226 51
+ 113 2823
= 2824 114
= 2823 1
+ 51 2217
+ 2196 2827
+ 2198 2234
+ 51 2253
= 2829 2830
spec 2667 51 2668
spec 2831 2217 2832
+ 2217 51
+ 2196 2834
+ 2225 51
+ 2198 2836
= 2837 2253
= 2836 1
+ 51 2216
+ 2197 2840
+ 2221 2234
+ 51 2260
= 2842 2843
spec 2687 51 2688
spec 2844 2216 2845
+ 2216 51
+ 2197 2847
+ 2224 51
+ 2221 2849
= 2850 2260
= 2849 1
+ 51 2199
+ 2197 2853
spec 2844 2199 2845
+ 2199 51
+ 2197 2856
+ 2223 51
+ 2221 2858
= 2859 2260
= 2858 1
+ 51 2198
+ 113 2862
+ 128 2234
+ 51 129
= 2864 2865
spec 2268 51 2269
spec 2866 2198 2867
+ 2198 51
+ 113 2869
+ 2222 51
+ 128 2871
= 2872 129
spec 2720 51 2721
refl 2870
law 2875
subst 2873 2869 2862 2874 2876
spec 2744 51 2749
subst 2861 2870 2863 2877 2878
subst 2861 2863 2853 2868 2879
refl 2857
law 2881
subst 2860 2856 2853 2880 2882
spec 2758 51 2764
subst 2852 2857 2854 2883 2884
subst 2852 2854 2840 2855 2885
refl 2848
law 2887
subst 2851 2847 2840 2886 2888
spec 2773 51 2774
subst 2839 2848 2841 2889 2890
subst 2839 2841 2827 2846 2891
refl 2835
law 2893
subst 2838 2834 2827 2892 2894
spec 2783 51 2784
subst 2826 2835 2828 2895 2896
subst 2826 2828 2818 2833 2897
refl 2822
law 2899
subst 2825 2821 2818 2898 2900
spec 2793 51 2794
subst 2817 2822 2819 2901 2902
subst 2817 2819 2642 2820 2903
s 2219
= 1 2816
+ 2219 0
s 2907
+ 2227 0
s 2909
= 2910 185
add0 2219
law 2912
refl 2908
law 2914
subst 2911 2907 2219 2913 2915
addS 2219 0
law 2917
subst 2817 2908 2905 2916 2918
refl 2815
law 2920
subst 2906 2815 2905 2919 2921
= 2022 185
= 2021 1
+ 2197 2377
+ 2196 2925
+ 2926 2209
+ 2221 2222
+ 2221 2928
+ 2198 2929
+ 2930 2212
= 2931 1
+ 17 2217
+ 2196 2933
spec 2663 2217 2669
+ 2925 2209
+ 2196 2936
+ 2929 2212
+ 2198 2938
= 2939 2253
= 2938 1
+ 17 2216
+ 2197 2942
spec 2681 2216 2689
+ 2377 2209
+ 2197 2945
+ 2928 2212
+ 2221 2947
= 2948 2260
= 2947 1
+ 2197 2706
spec 2681 2199 2689
+ 2197 2709
+ 2221 2711
= 2954 2260
refl 2953
law 2956
subst 2955 2709 2706 2738 2957
+ 2928 1
+ 2221 2664
= 2959 2960
spec 2762 2198 2763
spec 2961 2209 2962
subst 2950 2953 2951 2958 2963
subst 2950 2951 2942 2952 2964
refl 2946
law 2966
subst 2949 2945 2942 2965 2967
+ 2929 1
+ 2221 2959
= 2969 2970
spec 2762 2377 2763
spec 2971 2209 2972
subst 2941 2946 2943 2968 2973
subst 2941 2943 2933 2944 2974
refl 2937
law 2976
subst 2940 2936 2933 2975 2977
+ 2930 1
+ 2198 2969
= 2979 2980
spec 2353 2925 2354
spec 2981 2209 2982
subst 2932 2937 2934 2978 2983
subst 2932 2934 2219 2935 2984
+ 2926 230
+ 2930 208
= 2987 2979
refl 2986
law 2989
subst 2988 230 2209 2625 2990
= 2021 2812
= 215 1
* 2209 2209
* 2212 2212
= 2995 1
+ 2334 2377
spec 2348 2377 2355
+ 2442 2381
+ 2444 2384
= 3000 1
+ 2334 2381
+ 2337 2384
= 3003 2346
refl 3002
law 3005
subst 3004 2381 2377 2417 3006
= 3000 2421
refl 2999
law 3009
subst 3008 2442 2334 2461 3010
subst 3001 3002 2997 3007 3011
spec 2484 2209 2490
subst 2996 2999 2997 3012 3013
subst 2996 2997 2926 2998 3014
* 2209 230
* 2212 208
= 3017 2482
refl 3016
law 3019
subst 3018 230 2209 2625 3020
* 1 208
= 215 3022
refl 231
law 3024
subst 3023 230 2209 2625 3025
subst 2993 3016 2994 3021 3026
subst 2993 2994 2926 3015 3027
refl 2056
law 3029
subst 2992 231 2926 3028 3030
subst 2924 2986 2927 2991 3031
subst 2924 2927 2219 2985 3032
refl 2057
law 3034
subst 2923 2056 2219 3033 3035
subst 2814 2905 2815 2922 3036
subst 2814 2815 2642 2904 3037
refl 2191
law 3039
subst 2813 2057 2642 3038 3040
subst 2195 2806 2643 2811 3041
subst 2195 2643 2206 2805 3042
subst 2195 2206 2187 2641 3043
mp 2192 2193 3044
intro 3045
mp 2160 2190 3046
+ 219 1
= 3048 220
imp 3049 89
all 3050
imp 3051 89
= 2152 219
imp 3053 89
all 3054
imp 3055 89
= 2166 231
imp 3057 89
all 3058
imp 3059 89
+ 231 1
= 3061 5
imp 3062 89
all 3063
imp 3064 89
imp 3065 2170
imp 3060 3066
* 1954 1954
+ 3068 1
= 3069 17
imp 3070 89
all 3071
imp 3072 89
= 3069 5
imp 3074 89
all 3075
imp 3076 89
imp 109 3077
imp 3073 3078
all 3079
spec 126 2187 452
spec 3080 233 3081
spec 3067 234 3082
= 1941 230
imp 3084 89
all 3085
imp 3086 89
* 230 5
= 2166 3088
imp 3089 89
all 3090
imp 3091 89
imp 1997 3092
imp 3087 3093
= 1955 208
imp 3095 89
all 3096
imp 3097 89
* 1954 17
+ 3099 1
* 208 5
= 3100 3101
imp 3102 89
all 3103
imp 3104 89
imp 109 3105
imp 3098 3106
all 3107
s 2119
+ 3109 1
= 3110 113
imp 3111 89
all 3112
imp 3113 89
* 3109 17
+ 3115 1
= 3116 149
imp 3117 89
all 3118
imp 3119 89
imp 109 3120
imp 3114 3121
all 3122
all 3123
spec 158 1847 452
spec 3124 8 3125
spec 3108 1847 3126
spec 3094 8 3127
mp 214 3128 452
mp 214 3129 452
mp 3056 3083 3130
= 3061 1772
imp 3132 89
all 3133
imp 3134 89
spec 103 233 452
spec 3135 5 3136
mp 3052 3131 3137
mp 2156 3047 3138
mp 2027 2150 3139
intro 3140
gen 3141
gen 3142
gen 3143
gen 3144
mp 229 2020 3145
intro 3146
= 161 17
imp 3148 89
all 3149
imp 3150 89
spec 173 5 452
= 422 17
imp 3153 89
all 3154
imp 3155 89
imp 109 1646
imp 3156 3157
= 260 17
imp 3159 89
all 3160
imp 3161 89
= 260 5
imp 3163 89
all 3164
imp 3165 89
imp 109 3166
imp 3162 3167
all 3168
spec 126 6 452
spec 3169 1 3170
spec 3158 5 3171
imp 244 1646
imp 122 3173
spec 202 5 452
spec 3174 1 3175
mp 109 3176 452
mp 179 3177 452
mp 178 3172 3178
mp 196 3179 452
mp 3151 3152 3180
intro 3181
dne 3182
intro 3183
intro 3184
gen 3185
gen 3186
mp 207 3147 3187
intro 3188
spec 190 1 452
mp 184 3190 452
= 260 113
imp 3192 89
all 3193
imp 3194 89
spec 3193 1 452
+ 259 5
= 3197 1
= 1 134
refl 136
law 3200
subst 3199 136 17 452 3201
subst 661 17 136 3202 663
= 3197 129
subst 1184 5 185 452 1310
+ 51 1166
+ 113 185
+ 128 6
= 1 3208
= 3208 1
+ 128 2314
= 3211 1
+ 51 1761
= 3213 2234
spec 2597 1 2598
refl 2584
law 3216
subst 3214 114 1166 3215 3217
spec 2866 1 2867
subst 3212 2584 3206 3218 3219
= 3208 129
= 6 1
+ 1 51
spec 15 1 452
spec 14 51 3224
+ 5 51
= 1 3226
= 3226 1
+ 1 0
s 3229
+ 5 0
s 3231
= 3232 185
add0 1
law 3234
refl 3230
law 3236
subst 3233 3229 1 3235 3237
addS 1 0
law 3239
subst 3228 3230 185 3238 3240
refl 3223
law 3242
subst 3227 3223 185 3241 3243
subst 3222 3223 2234 3225 3244
refl 3207
law 3246
subst 3221 185 2234 3245 3247
subst 3210 2583 3206 3220 3248
subst 3209 3207 3206 3249 3247
+ 2581 1
+ 51 128
+ 3252 5
= 3253 1
+ 3252 1
= 3255 2865
spec 2318 113 2319
spec 3256 1 3257
subst 3254 2584 3206 3218 3258
= 3197 13
= 259 1
= 1 2594
= 2594 1
+ 113 0
s 3264
+ 128 0
s 3266
= 3267 185
add0 113
law 3269
refl 3265
law 3271
subst 3268 3264 113 3270 3272
addS 113 0
law 3274
subst 3263 3265 282 3273 3275
refl 2592
law 3277
subst 3262 2592 282 3276 3278
subst 3261 2592 2581 2599 3279
refl 422
law 3281
subst 3260 282 2581 3280 3282
subst 3198 3251 3206 3259 3283
subst 3198 3206 3207 3250 3284
subst 3204 185 5 3205 3285
subst 3198 136 17 3203 3286
mp 3153 3196 3287
intro 3288
mp 3195 452 3289
intro 3290
gen 3291
mp 188 3191 3292
intro 3293
dne 3294
mp 3156 452 3295
intro 3296
= 113 114
subst 1183 1 0 452 1313
= 1 3264
+ 17 0
add0 17
law 3302
refl 3301
law 3304
subst 3300 3301 17 3303 3305
subst 3298 0 1 3299 3306
subst 708 25 5 452 3307
mp 37 452 3308
intro 3309
dne 3310
mp 3156 452 3311
intro 3312
mp 184 3297 3313
intro 3314
dne 3315
mp 3156 452 3316
intro 3317
gen 3318
mp 108 452 3319
intro 3320
dne 3321
intro 3322
intro 3323
gen 3324
gen 3325
mp 203 3189 3326
intro 3327
imp 178 89
= 8 160
imp 3330 89
all 3331
imp 3332 89
imp 3329 3333
all 3334
imp 198 3335
all 3336
imp 97 89
= 8 0
imp 3339 89
all 3340
imp 3341 89
imp 3338 3342
all 3343
ind 198
spec 97 1 452
mp 97 452 3346
intro 3347
dne 3348
intro 3349
gen 3350
mp 3344 3345 3351
= 25 282
imp 3353 89
all 3354
imp 3355 89
= 8 259
imp 3357 89
all 3358
imp 3359 89
spec 167 1 452
spec 166 17 3361
= 129 5
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
= 8 128
imp 3368 89
all 3369
imp 3370 89
imp 3367 3371
spec 3372 1 452
= 260 6
imp 3374 89
all 3375
imp 3376 89
imp 3366 3377
spec 167 17 452
spec 3378 1 3379
mp 122 3380 452
subst 3166 185 5 3205 3381
mp 3156 452 3382
intro 3383
mp 1731 3373 3384
mp 1188 3362 3385
subst 3360 185 5 3205 3386
mp 3356 452 3387
intro 3388
gen 3389
mp 188 3191 3390
intro 3391
dne 3392
mp 3333 452 3393
intro 3394
= 8 282
imp 3396 89
all 3397
imp 3398 89
spec 97 6 452
subst 3399 0 1 3299 3400
mp 3333 452 3401
intro 3402
mp 184 3395 3403
intro 3404
dne 3405
intro 3406
gen 3407
intro 3408
gen 3409
mp 3337 3352 3410
mp 199 3328 3411
intro 3412
= 185 0
imp 3414 89
= 6 185
imp 3416 89
all 3417
imp 3418 89
imp 3415 3419
imp 190 3420
all 3421
= 0 0
imp 3423 89
= 0 185
imp 3425 89
all 3426
imp 3427 89
imp 3424 3428
ind 190
refl 0
law 3431
mp 3423 452 3432
intro 3433
dne 3434
intro 3435
mp 3429 3430 3436
= 185 185
spec 3417 1 452
refl 185
law 3440
mp 3438 3439 3441
intro 3442
intro 3443
intro 3444
gen 3445
mp 3422 3437 3446
mp 191 3413 3447
intro 3448
mp 178 3172 452
spec 111 1 452
spec 110 5 3451
subst 1184 5 1 452 1310
mp 1183 3452 3453
mp 196 3450 3454
mp 3151 3152 3455
intro 3456
intro 3457
gen 3458
gen 3459
mp 182 3449 3460
intro 3461
nz 1
law 3463
+ 5 185
= 3465 3231
+ 1 6
= 3467 3229
= 6 0
imp 3468 3469
+ 1 160
= 3471 13
= 160 5
imp 3472 3473
all 3474
spec 46 185 452
spec 3475 0 3476
spec 3470 5 3477
+ 17 6
= 3479 1
+ 160 5
= 3481 1
= 1 3301
add0 5
law 3484
refl 3231
law 3486
subst 3483 3231 5 3485 3487
subst 3482 5 3231 3488 452
+ 51 13
= 1 3481
+ 51 17
+ 3492 5
= 3493 1
+ 51 18
= 3495 2234
= 25 42
spec 15 5 452
spec 3497 1 3498
refl 2316
law 3500
subst 3496 8 13 3499 3501
+ 3492 1
+ 51 25
= 3503 3504
spec 2318 5 2319
spec 3505 1 3506
subst 3494 2316 3490 3502 3507
= 3481 13
= 160 1
spec 3497 51 3498
+ 17 51
= 1 3512
= 3512 1
s 3301
= 3515 185
refl 3232
law 3517
subst 3516 3231 5 3485 3518
addS 5 0
law 3520
subst 3514 3232 6 3519 3521
refl 3226
law 3523
subst 3513 3226 6 3522 3524
subst 3510 3226 2314 3511 3525
refl 7
law 3527
subst 3509 6 2314 3526 3528
subst 3482 2315 3490 3508 3529
subst 3491 7 3490 3530 3528
+ 5 2234
+ 17 2314
= 3533 1
+ 17 2234
= 3535 3504
+ 113 8
+ 5 114
= 3537 3538
all 3539
spec 34 5 452
spec 3540 51 3541
spec 3536 1 3542
subst 3534 2316 3490 3502 3543
= 3479 25
refl 3465
law 3546
subst 3545 185 2234 3245 3547
subst 3480 3532 3490 3544 3548
subst 3480 3490 7 3531 3549
subst 3480 7 3231 3489 3550
mp 3466 3478 3551
mp 3414 3464 3552
mp 89 452 3553
intro 3554
gen 3555
mp 171 452 3556
intro 3557
dne 3558
intro 3559
gen 3560
mp 174 3462 3561
intro 3562
= 422 160
imp 3564 89
all 3565
imp 3566 89
spec 3565 1 452
+ 282 5
= 3569 185
= 1 136
refl 25
law 3572
subst 3571 25 5 452 3573
subst 1184 5 25 3574 1310
= 3569 1
+ 51 42
s 25
s 136
= 1 3579
= 3579 1
+ 42 51
+ 5 113
+ 3583 51
= 3584 1
+ 1 3492
= 3532 2316
spec 34 1 452
spec 33 51 3588
spec 3587 17 3589
+ 1 3512
+ 5 2592
= 3592 8
= 114 1166
spec 15 17 452
spec 3594 51 3595
refl 3591
law 3597
subst 3593 3512 3492 3596 3598
+ 3583 1
= 3600 3538
spec 23 1 452
spec 22 17 3602
spec 3601 51 3603
subst 3585 3591 3586 3599 3604
subst 3585 3586 3577 3590 3605
s 42
= 1 3584
+ 42 0
s 3609
+ 3583 0
s 3611
= 3612 185
add0 42
law 3614
refl 3610
law 3616
subst 3613 3609 42 3615 3617
addS 42 0
law 3619
subst 3585 3610 3607 3618 3620
refl 3582
law 3622
subst 3608 3582 3607 3621 3623
= 3579 185
spec 3594 1 3595
refl 3578
law 3627
subst 3625 25 42 3626 3628
subst 3581 3607 3582 3624 3629
subst 3581 3582 3577 3606 3630
subst 3580 3578 3577 3631 3628
+ 2581 5
= 3633 1
+ 51 136
= 3635 2234
refl 3504
law 3637
subst 3636 25 42 3626 3638
= 3251 2584
spec 2318 17 2319
spec 3640 1 3641
subst 3634 3504 3577 3639 3642
= 3569 13
= 282 1
= 1 2592
= 2592 1
= 3265 185
refl 3515
law 3649
subst 3648 3301 17 3303 3650
addS 17 0
law 3652
subst 3647 3515 160 3651 3653
refl 3512
law 3655
subst 3646 3512 160 3654 3656
subst 3645 3512 3492 3596 3657
refl 161
law 3659
subst 3644 160 3492 3658 3660
subst 3576 3503 3577 3643 3661
subst 3576 3577 3578 3632 3662
subst 3570 25 5 3575 3663
mp 162 3568 3664
intro 3665
mp 3567 452 3666
intro 3667
gen 3668
mp 108 452 3669
intro 3670
dne 3671
intro 3672
gen 3673
gen 3674
mp 168 3563 3675
intro 3676
* 261 113
+ 3678 1
= 3679 147
imp 3680 89
all 3681
imp 3682 89
* 379 128
+ 3684 1
= 3685 3678
imp 3686 89
all 3687
imp 3688 89
* 5 113
+ 3690 2397
+ 3678 3691
= 3692 147
spec 3687 3691 452
* 17 128
+ 3695 64
+ 3684 3696
* 1 113
= 3697 3698
= 1 724
refl 1849
law 3701
subst 3700 1849 128 452 3702
subst 1132 128 1849 3703 1134
* 724 5
+ 3695 3705
+ 3684 3706
* 724 1
= 3707 3708
= 1 1761
subst 3710 114 17 452 1765
subst 661 17 114 3711 663
= 3707 1
* 1 261
* 113 261
+ 3690 3715
+ 3714 3716
+ 64 3717
* 1849 114
* 724 1761
= 1 3720
= 3720 1
+ 5 261
* 3723 1166
+ 17 379
+ 5 128
* 3725 3726
= 3727 1
+ 64 3690
+ 3714 3715
+ 3729 3730
* 5 17
+ 3732 3695
* 5 379
* 128 379
+ 3734 3735
+ 3733 3736
= 3737 1
+ 3690 3730
+ 64 3739
+ 3695 3736
+ 3732 3741
+ 3732 1
= 3742 3743
+ 3734 1
+ 3695 3745
+ 3695 1
+ 3734 3747
= 3746 3748
+ 3715 8
+ 3715 1
+ 5 3751
= 3750 3752
all 3753
spec 34 3690 452
spec 3754 3714 3755
spec 3749 3715 3756
refl 3740
law 3758
subst 3744 3739 3717 3757 3759
+ 3733 1
+ 3732 3747
= 3761 3762
+ 2197 5
+ 3764 1
+ 2197 8
= 3765 3766
all 3767
spec 23 64 452
spec 3768 3690 3769
spec 3763 3730 3770
subst 3738 3740 3718 3760 3771
* 5 1166
* 261 1166
+ 3773 3774
* 17 3726
* 379 3726
+ 3776 3777
= 3778 1
+ 3729 3774
+ 3733 3777
= 3781 3761
= 3777 1
+ 2410 3678
* 379 5
+ 3785 3684
= 3786 1
+ 3714 3678
+ 3734 3684
= 3789 3745
* 379 1
* 1 379
= 3791 3792
spec 66 261 452
spec 3793 113 3794
refl 3788
law 3796
subst 3790 3678 3715 3795 3797
+ 1 3684
= 3786 3799
spec 3793 1 3794
refl 3784
law 3802
subst 3800 2410 3714 3801 3803
subst 3787 3788 3730 3798 3804
* 379 8
+ 3785 3791
= 3806 3807
* 381 8
* 381 5
* 381 1
+ 3810 3811
= 3809 3812
all 3813
spec 74 261 452
spec 3814 1 3815
spec 3808 113 3816
subst 3783 3784 3730 3805 3817
refl 3780
law 3819
subst 3782 3774 3730 3818 3820
+ 1 3777
= 3778 3822
= 3776 1
+ 59 3690
+ 69 3695
+ 1 3695
= 3826 3827
* 1 17
= 70 3829
spec 66 5 452
spec 3830 1 3831
refl 3825
law 3833
subst 3828 59 64 3832 3834
* 113 8
+ 149 2451
= 3836 3837
all 3838
spec 74 5 452
spec 3839 1 3840
spec 72 113 3841
subst 3824 3825 3729 3835 3842
refl 3775
law 3844
subst 3823 3773 3729 3843 3845
subst 3779 3780 3731 3821 3846
* 3725 1
+ 70 3791
= 3848 3849
* 136 1
+ 2451 59
= 3851 3852
all 3853
spec 80 5 452
spec 3854 261 3855
spec 3850 1166 3856
subst 3728 3775 3731 3847 3857
subst 3728 3731 3718 3772 3858
* 3723 114
* 3725 1761
= 3861 3848
refl 3860
law 3863
subst 3862 114 1166 3215 3864
* 1 1761
= 3720 3866
+ 379 1
+ 1 379
= 3868 3869
spec 15 261 452
spec 3870 5 3871
refl 3719
law 3873
subst 3867 1849 3723 3872 3874
subst 3722 3860 3724 3865 3875
subst 3722 3724 3718 3859 3876
subst 3721 3719 3718 3877 3874
+ 3714 3690
+ 64 3879
+ 3715 3880
+ 3734 3695
+ 3732 3882
+ 3735 3883
= 3884 1
+ 3715 3879
+ 64 3886
+ 3735 3882
+ 3732 3888
= 3889 3743
= 3888 1
+ 3715 3690
+ 3714 3892
+ 3735 3695
+ 3734 3894
= 3895 3745
+ 3735 1
+ 1 3735
= 3897 3898
spec 15 3715 452
spec 3899 3690 3900
refl 3893
law 3902
subst 3896 3892 3716 3901 3903
+ 3735 3745
+ 3734 3897
= 3905 3906
* 261 381
+ 3908 8
+ 3908 1
+ 5 3910
= 3909 3911
all 3912
spec 34 3715 452
spec 3913 3714 3914
spec 3907 3690 3915
subst 3891 3893 3717 3904 3916
refl 3887
law 3918
subst 3890 3886 3717 3917 3919
+ 3735 3743
+ 3732 3897
= 3921 3922
spec 3913 64 3914
spec 3923 3879 3924
subst 3885 3887 3718 3920 3925
* 1849 1
+ 3690 3927
+ 3715 3928
+ 3735 3706
= 3930 3897
= 3706 1
+ 64 3714
+ 3690 3933
+ 3732 3734
+ 3695 3935
= 3936 1
+ 3690 3714
+ 64 3938
+ 3695 3734
+ 3732 3940
= 3941 3743
= 3747 3827
spec 15 3690 452
spec 3943 3714 3944
refl 3939
law 3946
subst 3942 3938 3879 3945 3947
+ 3695 3743
= 3949 3762
spec 3754 64 3755
spec 3950 3714 3951
subst 3937 3939 3880 3948 3952
= 3706 3747
= 3705 1
* 3723 1
* 3725 5
= 3957 1
+ 59 2410
+ 69 3785
= 3960 1
+ 64 2410
+ 3732 3785
= 3963 3743
refl 3962
law 3965
subst 3964 2410 3714 3801 3966
+ 1 3785
= 3960 3968
refl 3959
law 3970
subst 3969 59 64 3832 3971
subst 3961 3962 3933 3967 3972
spec 3850 1 3856
subst 3958 3959 3933 3973 3974
= 3705 64
refl 3927
law 3977
subst 3976 1849 3723 3872 3978
subst 3955 3956 3933 3975 3979
refl 3928
law 3981
subst 3954 3927 3933 3980 3982
subst 3932 3934 3880 3953 3983
refl 3929
law 3985
subst 3931 3928 3880 3984 3986
+ 1 3706
= 3707 3988
+ 3678 3928
refl 3990
law 3991
subst 3989 3678 3715 3795 3992
subst 3713 3929 3881 3987 3993
subst 3713 3881 3718 3926 3994
subst 3713 3718 3719 3878 3995
subst 3709 114 17 3712 3996
subst 3699 1849 128 3704 3997
mp 3693 3694 3998
intro 3999
mp 3689 452 4000
intro 4001
gen 4002
mp 117 452 4003
intro 4004
dne 4005
mp 3683 452 4006
intro 4007
gen 4008
mp 132 452 4009
intro 4010
dne 4011
intro 4012
intro 4013
gen 4014
gen 4015
gen 4016
gen 4017
mp 159 3677 4018
intro 4019
+ 1861 1
= 4021 134
imp 4022 89
all 4023
imp 4024 89
+ 379 128
+ 4026 1
= 4027 1861
imp 4028 89
all 4029
imp 4030 89
+ 1861 8
= 4032 134
spec 4029 8 452
+ 4026 18
= 4035 1166
+ 724 1
= 4035 4037
= 4035 1
+ 113 261
+ 5 4040
+ 1 4041
+ 1849 114
+ 724 1761
= 1 4044
= 4044 1
+ 3723 1166
+ 3725 3726
= 4048 1
+ 1 4040
+ 5 4050
spec 3540 1 3541
spec 32 4040 4052
+ 261 1166
+ 5 4054
+ 379 3726
+ 17 4056
= 4057 25
= 4056 1
+ 1 1861
+ 5 4026
= 4061 8
spec 3870 113 3871
refl 4060
law 4064
subst 4062 1861 4040 4063 4065
+ 379 8
+ 5 3868
= 4067 4068
+ 381 8
+ 381 1
+ 5 4071
= 4070 4072
all 4073
spec 34 261 452
spec 4074 1 4075
spec 4069 113 4076
subst 4059 4060 4050 4066 4077
refl 4055
law 4079
subst 4058 4054 4050 4078 4080
+ 3725 1
+ 17 3868
= 4082 4083
+ 136 1
= 4085 3537
all 4086
spec 23 5 452
spec 4087 261 4088
spec 4084 1166 4089
subst 4049 4055 4051 4081 4090
subst 4049 4051 4042 4053 4091
+ 3723 114
+ 3725 1761
= 4094 4082
refl 4093
law 4096
subst 4095 114 1166 3215 4097
+ 1 1761
= 4044 4099
refl 4043
law 4101
subst 4100 1849 3723 3872 4102
subst 4046 4093 4047 4098 4103
subst 4046 4047 4042 4092 4104
subst 4045 4043 4042 4105 4102
+ 4040 13
+ 128 379
+ 5 17
+ 4108 4109
= 4110 1
+ 1 3723
+ 113 4112
+ 5 3725
+ 128 4114
= 4115 1
+ 113 3723
+ 1 4117
+ 128 3725
+ 5 4119
= 4120 8
+ 128 25
+ 17 129
= 4122 4123
spec 2268 5 2269
spec 4124 261 4125
refl 4118
law 4127
subst 4121 4117 4041 4126 4128
spec 2268 1 2269
spec 2587 3723 4130
subst 4116 4118 4042 4129 4131
+ 261 13
+ 113 4133
+ 379 4109
+ 128 4135
= 4136 129
= 4135 1
+ 1 1849
+ 5 724
= 4140 8
refl 4139
law 4142
subst 4141 1849 3723 3872 4143
spec 4069 5 4076
subst 4138 4139 4112 4144 4145
refl 4134
law 4147
subst 4137 4133 4112 4146 4148
+ 4108 1
+ 128 3868
= 4150 4151
spec 2747 261 2748
spec 4152 13 4153
subst 4111 4134 4113 4149 4154
subst 4111 4113 4042 4132 4155
+ 4040 8
+ 4108 18
= 4158 4150
refl 4157
law 4160
subst 4159 8 13 3499 4161
+ 1 18
= 4035 4163
refl 4032
law 4165
subst 4164 1861 4040 4063 4166
subst 4039 4157 4107 4162 4167
subst 4039 4107 4042 4156 4168
subst 4039 4042 4043 4106 4169
subst 4038 114 17 3712 4170
subst 4036 1849 128 3704 4171
mp 4033 4034 4172
intro 4173
mp 4031 452 4174
intro 4175
gen 4176
mp 117 452 4177
intro 4178
dne 4179
mp 4025 452 4180
intro 4181
gen 4182
mp 132 452 4183
intro 4184
dne 4185
intro 4186
intro 4187
gen 4188
gen 4189
gen 4190
gen 4191
mp 146 4020 4192
intro 4193
= 129 17
imp 4195 89
all 4196
imp 4197 89
= 2092 113
imp 4199 89
all 4200
imp 4201 89
= 2301 17
spec 4200 8 452
+ 261 18
= 4205 1
= 4205 13
+ 261 17
= 1 4208
refl 1761
law 4210
subst 4209 1761 113 452 4211
subst 680 113 1761 4212 682
+ 1 3726
+ 4208 5
= 1 4215
= 4215 1
+ 3726 1
+ 17 261
+ 4219 5
= 4220 1
+ 5 1165
spec 32 128 4052
+ 17 1849
= 4224 25
= 2092 1169
spec 15 128 452
spec 4226 1 4227
refl 2586
law 4229
subst 4225 129 1165 4228 4230
+ 4219 1
+ 17 2092
= 4232 4233
spec 4087 128 4088
spec 4234 1 4235
subst 4221 2586 4222 4231 4236
subst 4221 4222 4214 4223 4237
= 4215 13
spec 4226 5 4227
refl 2300
law 4241
subst 4239 1761 3726 4240 4242
subst 4217 4218 4214 4238 4243
subst 4216 2300 4214 4244 4242
+ 128 13
+ 261 4109
= 4247 1
+ 5 4208
= 4249 8
refl 4099
law 4251
subst 4250 1761 3726 4240 4252
all 4069
spec 34 128 452
spec 4254 1 4255
spec 2267 5 4256
subst 4248 4099 4214 4253 4257
= 4205 2092
refl 2301
law 4260
subst 4259 8 13 3499 4261
subst 4206 4246 4214 4258 4262
subst 4206 4214 2300 4245 4263
subst 4207 1761 113 4213 4264
subst 4206 114 17 3712 4265
mp 4203 4204 4266
intro 4267
mp 4202 452 4268
intro 4269
gen 4270
mp 117 452 4271
intro 4272
dne 4273
mp 4198 452 4274
intro 4275
gen 4276
mp 117 452 4277
intro 4278
dne 4279
intro 4280
intro 4281
gen 4282
gen 4283
gen 4284
mp 127 4194 4285
intro 4286
= 3231 1
spec 107 0 452
= 3301 1
subst 4290 5 1 452 3485
mp 4288 4289 4291
intro 4292
intro 4293
gen 4294
gen 4295
mp 112 4287 4296
intro 4297
= 8 8
spec 100 1 452
mp 4299 4300 1788
intro 4301
gen 4302
gen 4303
mp 104 4298 4304
intro 4305
spec 95 1 452
spec 3 1 452
mp 3 4307 4308
intro 4309
gen 4310
mp 98 4306 4311
intro 4312
= 3229 1
spec 90 0 452
mp 4314 4315 3235
intro 4316
gen 4317
mp 93 4313 4318
intro 4319
* 69 185
* 5 185
* 17 4322
= 4321 4323
imp 84 4324
all 4325
* 59 0
* 1 0
* 5 4328
= 4327 4329
ind 84
* 69 0
= 4332 1
= 0 1
* 5 0
* 17 0
= 4336 70
= 1 4335
mul0 1
law 4339
refl 4328
law 4341
subst 4338 4328 0 4340 4342
refl 4335
law 4344
subst 4337 0 4328 4343 4345
= 1 4336
mul0 5
law 4348
subst 4347 4335 0 4349 4345
subst 4334 4335 4329 4346 4350
mul0 59
law 4352
subst 4333 0 4329 4351 4353
mp 4330 4331 4354
* 2391 6
= 4356 1
+ 82 69
* 2391 5
+ 4359 2391
= 4360 1
+ 83 69
* 113 69
+ 4363 2391
= 4364 1
+ 59 5
* 17 4366
+ 69 17
* 113 4368
= 4369 2451
* 17 6
= 1 4371
mulS 5 1
law 4373
refl 4322
law 4375
subst 4372 4322 4366 4374 4376
refl 4367
law 4378
subst 4370 4366 4322 4377 4379
= 1 4369
+ 69 1
* 113 4382
+ 4363 2451
= 4383 4384
spec 2458 59 2459
spec 4385 5 4386
subst 4381 4367 4362 4387 4379
subst 4365 4367 4323 4380 4388
+ 1 2391
= 4360 4390
refl 4358
law 4392
subst 4391 82 83 452 4393
subst 4361 4362 4323 4389 4394
mulS 69 1
law 4396
subst 4357 4358 4323 4395 4397
intro 4398
gen 4399
mp 4326 4355 4400
gen 4401
gen 4402
mp 87 4320 4403
intro 4404
= 3088 1
* 1 18
* 5 230
= 4408 1
+ 3829 64
+ 3690 3732
= 4411 1
+ 70 64
+ 149 3732
+ 149 1
= 4414 4415
spec 66 1 452
spec 65 5 4417
refl 4413
law 4419
subst 4416 64 59 4418 4420
+ 1 3732
= 4411 4422
spec 65 17 4417
refl 4410
law 4425
subst 4423 3829 70 4424 4426
subst 4412 4413 77 4421 4427
* 5 114
+ 3690 59
= 4429 4430
spec 74 1 452
spec 73 17 4432
spec 4431 5 4433
subst 4409 4410 77 4428 4434
* 230 1
* 1 230
= 4436 4437
spec 66 18 452
spec 4438 1 4439
subst 4406 4407 77 4435 4440
gen 4441
gen 4442
gen 4443
mp 81 4405 4444
intro 4445
* 17 3465
* 17 185
+ 69 4448
= 4447 4449
imp 72 4450
all 4451
* 5 3229
+ 59 4335
= 4453 4454
ind 72
* 17 3231
= 4457 1
= 69 1
+ 59 0
+ 69 0
= 4461 4382
refl 4460
law 4463
subst 4462 0 4335 4350 4464
= 1 4461
add0 59
law 4467
subst 4466 4460 59 4468 4464
subst 4459 4460 4454 4465 4469
= 4457 70
refl 4453
law 4472
subst 4471 3229 1 3235 4473
subst 4458 59 4454 4470 4474
mp 4455 4456 4475
* 113 3479
= 4477 1
* 17 9
* 113 1841
= 4480 1
+ 68 17
* 113 18
+ 4483 113
= 4484 1
+ 71 17
+ 2391 149
+ 4487 113
= 4488 1
+ 70 17
+ 69 4490
+ 149 113
+ 2391 4492
+ 2391 1
= 4493 4494
* 113 6
= 1 4496
mulS 17 1
law 4498
refl 4448
law 4500
subst 4497 4448 4490 4499 4501
refl 4491
law 4503
subst 4495 4490 4448 4502 4504
+ 4487 1
+ 2391 4415
= 4506 4507
+ 2393 5
+ 4509 1
+ 2393 8
= 4510 4511
all 4512
spec 23 69 452
spec 4513 70 4514
spec 4508 17 4515
subst 4489 4491 4449 4505 4516
= 4484 1166
refl 4482
law 4519
subst 4518 68 71 452 4520
subst 4485 4486 4449 4517 4521
mulS 17 8
law 4523
subst 4481 4482 4449 4522 4524
= 4477 2451
addS 5 1
law 4527
refl 4447
law 4529
subst 4526 3465 9 4528 4530
subst 4478 4479 4449 4525 4531
intro 4532
gen 4533
mp 4452 4476 4534
gen 4535
gen 4536
mp 75 4446 4537
intro 4538
* 185 5
= 4322 4540
imp 65 4541
all 4542
= 4328 48
ind 65
= 4335 1
* 0 5
= 1 4547
spec 49 1 452
refl 48
law 4550
subst 4548 48 0 4549 4551
subst 4546 0 48 4552 4340
mp 4544 4545 4553
= 4371 1
= 4368 1
+ 64 5
* 6 17
= 1 4558
spec 62 1 452
spec 61 5 4560
refl 4540
law 4562
subst 4559 4540 4557 4561 4563
= 4368 42
refl 4366
law 4566
subst 4565 59 64 452 4567
subst 4556 4557 4540 4564 4568
subst 4555 4366 4540 4569 4374
intro 4570
gen 4571
mp 4543 4554 4572
gen 4573
mp 67 4539 4574
intro 4575
* 6 185
+ 4322 185
= 4577 4578
imp 61 4579
all 4580
* 185 0
+ 4328 0
= 4582 4583
ind 61
* 6 0
= 4586 1
+ 4335 0
= 1 4588
add0 4328
law 4590
refl 4583
law 4592
subst 4589 4583 4328 4591 4593
subst 4334 4328 4583 4594 4343
mul0 185
law 4596
subst 4587 0 4583 4595 4597
mp 4584 4585 4598
* 160 6
= 4600 1
+ 58 6
* 160 5
+ 4603 160
= 4604 1
+ 60 6
+ 69 5
+ 4607 160
= 4608 1
+ 60 5
s 4610
+ 4607 17
s 4612
= 4613 1
+ 4366 1
s 4615
+ 4368 5
s 4617
= 4618 1
+ 4366 185
+ 4368 6
= 4621 3467
refl 4620
law 4623
subst 4622 4366 4322 4377 4624
= 1 4621
addS 4366 1
law 4627
subst 4626 4620 4616 4628 4624
subst 4619 4620 4578 4625 4629
= 4613 185
+ 4607 1
+ 4382 5
= 4632 4633
+ 2391 5
+ 4635 1
+ 4494 5
= 4636 4637
all 4638
spec 29 59 452
spec 4639 1 4640
spec 4634 5 4641
refl 4611
law 4643
subst 4631 4610 4615 4642 4644
subst 4614 4616 4578 4630 4645
addS 60 5
law 4647
subst 4609 4611 4578 4646 4648
= 4604 3471
refl 4602
law 4651
subst 4650 58 60 452 4652
subst 4605 4606 4578 4649 4653
mulS 6 1
law 4655
subst 4601 4602 4578 4654 4656
intro 4657
gen 4658
mp 4581 4599 4659
gen 4660
mp 63 4576 4661
intro 4662
* 51 185
= 4664 185
imp 56 4665
all 4666
* 51 0
= 4668 0
ind 56
mul0 51
law 4671
mp 4669 4670 4672
* 51 6
= 4674 1
+ 55 51
+ 2534 51
= 4677 1
+ 55 0
s 4679
+ 2534 0
s 4681
= 4682 1
s 55
s 2534
= 4685 185
refl 4684
law 4687
subst 4686 55 1 452 4688
= 4682 185
add0 55
law 4691
refl 4680
law 4693
subst 4690 4679 55 4692 4694
subst 4683 4684 185 4689 4695
addS 55 0
law 4697
subst 4678 4680 185 4696 4698
mulS 51 1
law 4700
subst 4675 4676 185 4699 4701
intro 4702
gen 4703
mp 4667 4673 4704
mp 57 4663 4705
intro 4706
* 5 51
= 4708 1
+ 4328 1
+ 4335 5
= 4711 1
= 4711 13
refl 4710
law 4714
subst 4713 4328 0 4340 4715
subst 4712 2 1 4308 4716
mulS 1 0
law 4718
subst 4709 4710 1 4717 4719
gen 4720
mp 54 4707 4721
intro 4722
* 0 185
= 4724 0
imp 49 4725
all 4726
* 0 0
= 4728 0
ind 49
mul0 0
law 4731
mp 4729 4730 4732
* 0 6
= 4734 1
+ 48 0
+ 4547 0
= 4737 1
add0 48
law 4739
subst 4738 48 0 452 4740
mulS 0 1
law 4742
subst 4735 4736 0 4741 4743
intro 4744
gen 4745
mp 4727 4733 4746
mp 50 4723 4747
intro 4748
= 114 25
imp 4750 454
= 129 8
imp 4752 1754
all 4753
spec 40 17 452
spec 4754 5 4755
spec 4751 1 4756
= 136 1
= 3583 1
spec 14 5 3224
subst 4759 13 8 4760 452
subst 4758 42 8 4761 3626
mp 36 4757 4762
intro 4763
gen 4764
gen 4765
gen 4766
mp 47 4749 4767
intro 4768
+ 17 185
= 4770 3465
imp 4771 37
imp 38 4772
all 4773
= 3231 3229
imp 4775 105
ind 38
subst 4290 3229 1 3235 452
subst 243 3231 1 4778 3488
intro 4779
mp 4776 4777 4780
= 3578 9
inj 25 8
law 4783
+ 113 6
= 4785 1
subst 4786 3465 9 4528 452
= 1 4785
addS 17 1
law 4789
refl 4770
law 4791
subst 4788 4770 3578 4790 4792
subst 3581 4770 9 4787 4793
mp 4782 4784 4794
mp 36 452 4795
intro 4796
intro 4797
gen 4798
mp 4774 4781 4799
gen 4800
gen 4801
mp 41 4769 4802
intro 4803
+ 113 18
= 4805 1
+ 230 5
= 4807 1
+ 4109 1
+ 2209 1
+ 17 114
= 4810 4811
spec 4087 17 4088
spec 4812 1 4813
= 4807 13
spec 3594 5 3595
refl 19
law 4817
subst 4815 18 4109 4816 4818
subst 4808 4809 31 4814 4819
= 1 4807
+ 113 25
= 1889 4822
spec 2303 5 2304
spec 4823 1 4824
subst 4821 19 20 4825 4818
subst 4806 19 31 4820 4826
gen 4827
gen 4828
gen 4829
mp 35 4804 4830
intro 4831
+ 17 13
+ 136 17
= 1 4834
spec 2303 1 2304
spec 4086 5 4836
refl 26
law 4838
subst 4835 26 4833 4837 4839
= 4805 114
refl 20
law 4842
subst 4841 8 13 3499 4843
subst 4806 4833 26 4840 4844
subst 4808 20 26 4845 4825
gen 4846
gen 4847
gen 4848
mp 30 4832 4849
intro 4850
+ 18 185
+ 17 3465
= 4852 4853
imp 21 4854
all 4855
+ 8 0
+ 5 3229
= 4857 4858
ind 21
+ 18 0
= 4861 1
= 18 25
= 1 3231
refl 3229
law 4865
subst 4864 3229 1 3235 4866
subst 4863 1 3229 4867 1788
add0 8
law 4869
subst 4862 8 4858 4868 4870
mp 4859 4860 4871
+ 230 6
= 4873 1
s 19
s 4807
= 4876 1
s 20
s 4805
= 4879 1
+ 17 9
+ 113 1841
= 4882 114
= 1 3479
subst 4884 3465 9 4528 3547
refl 4881
law 4886
subst 4883 9 3465 4885 4887
= 1 4882
addS 17 8
law 4890
subst 4889 4881 4878 4891 4887
subst 4880 4881 4853 4888 4892
= 4876 185
refl 4875
law 4895
subst 4894 19 20 452 4896
subst 4877 4878 4853 4893 4897
addS 18 1
law 4899
subst 4874 4875 4853 4898 4900
intro 4901
gen 4902
mp 4856 4872 4903
gen 4904
gen 4905
mp 24 4851 4906
intro 4907
+ 185 5
= 3465 4909
imp 14 4910
all 4911
= 3229 2
ind 14
+ 0 5
= 1 4915
refl 2
law 4917
subst 4916 2 1 4308 4918
subst 4288 1 2 4919 3235
mp 4913 4914 4920
= 1841 1
s 13
+ 6 17
= 1 4924
spec 11 1 452
spec 10 5 4926
refl 4909
law 4928
subst 4925 4909 4923 4927 4929
= 1841 185
refl 9
law 4932
subst 4931 8 13 452 4933
subst 4922 4923 4909 4930 4934
subst 3480 9 4909 4935 4528
intro 4936
gen 4937
mp 4912 4921 4938
gen 4939
mp 16 4908 4940
intro 4941
+ 6 185
s 3465
= 4943 4944
imp 10 4945
all 4946
+ 185 0
= 4948 3230
ind 10
+ 6 0
= 4951 1
subst 3416 1 3229 4867 3441
add0 185
law 4954
subst 4952 185 3230 4953 4955
mp 4949 4950 4956
+ 160 6
= 4958 1
s 7
s 3481
= 4961 1
s 9
s 1841
= 4964 185
refl 4963
law 4966
subst 4965 9 3465 4885 4967
= 4961 185
refl 4960
law 4970
subst 4969 7 9 452 4971
subst 4962 4963 4944 4968 4972
addS 6 1
law 4974
subst 4959 4960 4944 4973 4975
intro 4976
gen 4977
mp 4947 4957 4978
gen 4979
mp 12 4942 4980
intro 4981
+ 0 185
= 4983 185
imp 3 4984
all 4985
+ 0 0
= 4987 0
ind 3
add0 0
law 4990
mp 4988 4989 4991
+ 0 6
= 4993 1
s 2
s 4915
= 4996 185
refl 4995
law 4998
subst 4997 2 1 452 4999
addS 0 1
law 5001
subst 4994 4995 185 5000 5002
intro 5003
gen 5004
mp 4986 4992 5005
mp 4 4982 5006"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (((n6 + n7) * (n6 + n7)) + n6)) + n8) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + (((n6 + n7) * (n6 + n7)) + n6))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (((n6 + n7) * (n6 + n7)) + n6)) + n8) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + (((n6 + n7) * (n6 + n7)) + n6))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (((n6 + n7) * (n6 + n7)) + n6)) + n8) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + (((n6 + n7) * (n6 + n7)) + n6))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (((n6 + n7) * (n6 + n7)) + n6)) + n8) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + (((n6 + n7) * (n6 + n7)) + n6))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5))))))) → (n4 = n5))))))))) :=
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
