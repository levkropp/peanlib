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
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
s 0
+ 7 2
v n10
s 9
= 8 10
bot
imp 11 12
all 13
imp 14 12
s 1
+ 16 2
v n3
* 7 18
s 19
= 17 20
imp 21 12
all 22
imp 23 12
v n4
* 2 20
+ 26 1
= 25 27
imp 28 12
all 29
imp 30 12
imp 31 12
imp 24 32
imp 33 12
z
s 35
s 36
+ 37 2
* 36 1
s 39
= 38 40
imp 41 12
all 42
imp 43 12
* 2 40
+ 45 36
= 0 46
imp 47 12
all 48
imp 49 12
imp 50 12
imp 44 51
imp 52 12
v n8
= 8 54
imp 55 12
all 56
imp 57 12
v n17
* 1 59
s 60
+ 61 2
s 7
* 63 18
s 64
= 62 65
imp 66 12
all 67
imp 68 12
* 2 65
+ 70 60
= 25 71
imp 72 12
all 73
imp 74 12
imp 75 12
imp 69 76
imp 77 12
imp 34 78
imp 58 79
all 80
all 81
s 25
+ 83 2
v n6
s 85
* 86 1
s 87
= 84 88
imp 89 12
all 90
imp 91 12
* 2 88
+ 93 25
= 0 94
imp 95 12
all 96
imp 97 12
imp 98 12
imp 92 99
imp 100 12
imp 101 12
imp 82 102
imp 103 12
imp 104 12
imp 53 105
imp 106 12
imp 107 12
all 108
imp 109 12
imp 110 12
all 111
imp 112 12
+ 36 2
= 114 0
imp 115 12
all 116
imp 117 12
= 114 1
imp 118 119
+ 0 2
= 121 36
imp 122 12
all 123
imp 124 12
= 2 35
imp 125 126
imp 127 12
imp 120 128
imp 129 12
+ 36 35
* 131 131
+ 132 36
+ 35 133
* 134 134
+ 135 35
+ 18 136
* 137 137
+ 138 18
+ 36 139
* 140 140
+ 141 36
+ 2 142
* 143 143
+ 144 2
= 0 145
imp 146 12
imp 130 147
imp 148 12
imp 149 12
imp 113 150
imp 151 12
imp 152 12
all 153
imp 154 12
imp 155 12
all 156
imp 157 12
imp 34 158
imp 15 159
all 160
all 161
imp 162 12
imp 6 163
imp 164 12
imp 165 12
all 166
imp 167 12
imp 168 12
all 169
imp 170 12
* 36 0
s 172
= 17 173
imp 174 12
all 175
imp 176 12
* 2 173
+ 178 1
= 18 179
imp 180 12
all 181
imp 182 12
imp 183 12
imp 177 184
imp 185 12
s 18
+ 187 2
= 188 54
imp 189 12
all 190
imp 191 12
v n5
* 187 193
s 194
= 8 195
imp 196 12
all 197
imp 198 12
* 2 195
+ 200 0
= 85 201
imp 202 12
all 203
imp 204 12
imp 205 12
imp 199 206
imp 207 12
s 187
* 209 193
s 210
= 17 211
imp 212 12
all 213
imp 214 12
* 2 211
+ 216 1
= 85 217
imp 218 12
all 219
imp 220 12
imp 221 12
imp 215 222
imp 223 12
+ 18 0
* 225 225
+ 226 18
= 193 227
= 25 5
v n15
s 230
= 8 231
imp 232 12
all 233
imp 234 12
v n9
s 236
= 38 237
imp 238 12
all 239
imp 240 12
* 1 2
= 242 10
imp 243 12
all 244
imp 245 12
= 2 36
imp 247 12
= 2 237
imp 248 249
imp 246 250
all 251
imp 252 12
imp 241 253
imp 254 12
* 237 2
= 256 230
imp 257 12
all 258
imp 259 12
= 256 0
imp 261 12
all 262
imp 263 12
imp 264 12
imp 260 265
imp 266 12
imp 267 12
imp 255 268
imp 269 12
v n21
s 271
v n12
* 272 273
v n14
= 274 275
v n11
v n7
+ 54 278
* 279 279
+ 280 54
+ 236 281
* 282 282
+ 283 236
+ 9 284
* 285 285
+ 286 9
+ 277 287
* 288 288
+ 289 277
+ 273 290
* 291 291
+ 292 273
s 293
+ 294 2
v n18
* 231 296
s 297
= 295 298
imp 299 12
all 300
imp 301 12
v n19
* 2 298
+ 304 293
= 303 305
imp 306 12
all 307
imp 308 12
imp 309 12
imp 302 310
imp 311 12
+ 0 1
* 313 313
+ 314 0
+ 18 315
* 316 316
+ 317 18
+ 25 318
* 319 319
+ 320 25
+ 193 321
* 322 322
+ 323 193
+ 85 324
* 325 325
+ 326 85
s 327
+ 328 2
v n13
s 330
* 331 296
s 332
= 329 333
imp 334 12
all 335
imp 336 12
* 2 333
+ 338 327
= 303 339
imp 340 12
all 341
imp 342 12
imp 343 12
imp 337 344
imp 345 12
* 277 25
* 9 193
+ 236 0
+ 54 18
+ 278 2
+ 85 1
+ 351 352
* 353 353
+ 354 351
+ 350 355
* 356 356
+ 357 350
+ 349 358
* 359 359
+ 360 349
+ 348 361
* 362 362
+ 363 348
+ 347 364
* 365 365
+ 366 347
= 330 367
imp 368 12
imp 346 369
imp 370 12
imp 371 12
imp 312 372
imp 373 12
imp 374 12
imp 276 375
imp 376 12
imp 377 12
all 378
imp 379 12
imp 380 12
all 381
imp 382 12
imp 383 12
all 384
imp 385 12
imp 386 12
all 387
imp 388 12
imp 389 12
all 390
imp 391 12
imp 392 12
all 393
imp 394 12
imp 395 12
all 396
imp 397 12
imp 398 12
all 399
imp 400 12
imp 401 12
all 402
imp 403 12
imp 404 12
all 405
imp 406 12
imp 407 12
all 408
imp 409 12
imp 410 12
all 411
imp 412 12
imp 413 12
all 414
imp 415 12
imp 270 416
imp 270 12
* 7 193
s 419
= 17 420
imp 421 12
all 422
imp 423 12
* 2 420
+ 425 1
= 85 426
imp 427 12
all 428
imp 429 12
imp 430 12
imp 424 431
imp 432 12
+ 0 5
* 434 434
+ 435 0
+ 18 436
* 437 437
+ 438 18
+ 25 439
* 440 440
+ 441 25
+ 193 442
* 443 443
+ 444 193
= 85 445
imp 446 12
all 447
imp 448 12
imp 449 12
all 450
imp 451 12
imp 452 12
all 453
imp 454 12
imp 455 12
all 456
imp 457 12
imp 458 12
all 459
imp 460 12
imp 461 12
all 462
imp 463 12
imp 464 12
imp 433 465
imp 466 12
imp 418 467
imp 468 12
imp 417 469
imp 470 12
imp 34 471
imp 235 472
all 473
all 474
imp 475 12
imp 229 476
imp 477 12
imp 478 12
imp 228 479
imp 480 12
imp 481 12
all 482
imp 483 12
imp 484 12
all 485
imp 486 12
imp 487 12
all 488
imp 489 12
imp 490 12
all 491
imp 492 12
imp 224 493
imp 208 494
imp 192 495
all 496
all 497
all 498
s 193
* 500 0
s 501
= 84 502
imp 503 12
all 504
imp 505 12
* 2 502
+ 507 25
= 18 508
imp 509 12
all 510
imp 511 12
imp 512 12
imp 506 513
imp 514 12
= 193 5
imp 34 464
imp 15 517
all 518
all 519
imp 520 12
imp 516 521
imp 522 12
imp 523 12
all 524
imp 525 12
imp 526 12
all 527
imp 528 12
imp 529 12
imp 515 530
imp 531 12
imp 532 12
imp 499 533
imp 534 12
imp 535 12
imp 186 536
imp 537 12
imp 538 12
imp 171 539
imp 540 12
imp 541 12
all 542
imp 543 12
imp 544 12
all 545
imp 546 12
imp 547 12
all 548
imp 549 12
imp 550 12
all 551
imp 552 12
all 553
all 554
all 555
s 273
= 8 557
imp 558 12
all 559
imp 560 12
* 1 303
s 562
+ 563 2
= 564 65
imp 565 12
all 566
imp 567 12
+ 70 562
= 25 569
imp 570 12
all 571
imp 572 12
imp 573 12
imp 568 574
imp 575 12
imp 34 576
imp 58 577
all 578
all 579
imp 580 102
imp 581 12
imp 582 12
imp 53 583
imp 584 12
imp 585 12
all 586
imp 587 12
imp 588 12
all 589
imp 590 12
imp 591 150
imp 592 12
imp 593 12
all 594
imp 595 12
imp 596 12
all 597
imp 598 12
imp 34 599
imp 561 600
all 601
all 602
imp 603 12
imp 516 604
imp 605 12
imp 606 12
all 607
imp 608 12
imp 609 12
all 610
imp 611 12
* 36 193
s 613
= 84 614
imp 615 12
all 616
imp 617 12
* 2 614
+ 619 25
= 85 620
imp 621 12
all 622
imp 623 12
imp 624 12
imp 618 625
imp 626 12
= 188 9
imp 628 12
all 629
imp 630 12
* 187 54
s 632
= 8 633
imp 634 12
all 635
imp 636 12
* 2 633
+ 638 0
= 236 639
imp 640 12
all 641
imp 642 12
imp 643 12
imp 637 644
imp 645 12
* 209 54
s 647
= 17 648
imp 649 12
all 650
imp 651 12
* 2 648
+ 653 1
= 236 654
imp 655 12
all 656
imp 657 12
imp 658 12
imp 652 659
imp 660 12
s 59
= 8 662
imp 663 12
all 664
imp 665 12
= 256 59
imp 667 12
all 668
imp 669 12
imp 670 265
imp 671 12
imp 672 12
imp 255 673
imp 674 12
imp 675 416
imp 675 12
imp 677 467
imp 678 12
imp 676 679
imp 680 12
imp 34 681
imp 666 682
all 683
all 684
imp 685 12
imp 229 686
imp 687 12
imp 688 12
imp 228 689
imp 690 12
imp 691 12
all 692
imp 693 12
imp 694 12
all 695
imp 696 12
imp 697 12
all 698
imp 699 12
imp 700 12
all 701
imp 702 12
imp 661 703
imp 646 704
imp 631 705
all 706
all 707
all 708
s 278
* 710 193
s 711
= 188 712
imp 713 12
all 714
imp 715 12
* 2 712
+ 717 18
= 85 718
imp 719 12
all 720
imp 721 12
imp 722 12
imp 716 723
imp 724 12
imp 561 517
all 726
all 727
imp 728 12
imp 229 729
imp 730 12
imp 731 12
all 732
imp 733 12
imp 734 12
all 735
imp 736 12
imp 737 12
imp 725 738
imp 739 12
imp 740 12
imp 709 741
imp 742 12
imp 743 12
imp 627 744
imp 745 12
imp 746 12
imp 612 747
imp 748 12
= 8 710
imp 750 12
all 751
imp 752 12
s 54
= 17 754
imp 755 12
all 756
imp 757 12
s 315
+ 759 2
* 10 330
s 761
= 760 762
imp 763 12
all 764
imp 765 12
* 2 762
+ 767 315
= 275 768
imp 769 12
all 770
imp 771 12
imp 772 12
imp 766 773
imp 774 12
+ 25 18
* 776 776
+ 777 25
+ 193 778
* 779 779
+ 780 193
+ 85 781
* 782 782
+ 783 85
+ 278 784
* 785 785
+ 786 278
+ 54 787
* 788 788
+ 789 54
s 790
+ 791 2
* 237 1
s 793
= 792 794
imp 795 12
all 796
imp 797 12
* 2 794
+ 799 790
= 0 800
imp 801 12
all 802
imp 803 12
imp 804 12
imp 798 805
imp 806 12
imp 807 12
imp 775 808
imp 809 12
imp 810 12
all 811
imp 812 12
imp 813 12
all 814
imp 815 12
imp 816 12
all 817
imp 818 12
imp 819 12
all 820
imp 821 12
imp 822 12
all 823
imp 824 12
imp 825 12
all 826
imp 827 12
imp 828 12
all 829
imp 830 12
imp 831 12
all 832
imp 833 12
imp 758 834
imp 753 835
imp 749 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
v n16
s 847
* 848 59
s 849
= 760 850
imp 851 12
all 852
imp 853 12
* 2 850
+ 855 315
= 296 856
imp 857 12
all 858
imp 859 12
imp 860 12
imp 854 861
imp 862 12
+ 9 236
* 864 864
+ 865 9
+ 277 866
* 867 867
+ 868 277
+ 273 869
* 870 870
+ 871 273
+ 330 872
* 873 873
+ 874 330
+ 275 875
* 876 876
+ 877 275
s 878
+ 879 2
* 231 1
s 881
= 880 882
imp 883 12
all 884
imp 885 12
* 2 882
+ 887 878
= 0 888
imp 889 12
all 890
imp 891 12
imp 892 12
imp 886 893
imp 894 12
imp 895 12
imp 863 896
imp 897 12
imp 898 12
all 899
imp 900 12
imp 901 12
all 902
imp 903 12
= 792 882
imp 905 12
all 906
imp 907 12
+ 887 790
= 0 909
imp 910 12
all 911
imp 912 12
imp 913 12
imp 908 914
imp 915 12
imp 916 12
imp 863 917
imp 918 12
imp 919 12
all 920
imp 921 12
imp 922 12
all 923
imp 924 12
= 277 193
= 9 25
= 236 18
= 54 0
= 278 1
= 85 2
imp 931 12
imp 930 932
imp 933 12
imp 934 12
imp 929 935
imp 936 12
imp 937 12
imp 928 938
imp 939 12
imp 940 12
imp 927 941
imp 942 12
imp 943 12
imp 926 944
imp 945 12
imp 925 946
imp 904 947
all 948
all 949
all 950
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
all 962
all 963
= 8 754
imp 965 12
all 966
imp 967 12
* 36 278
s 969
= 760 970
imp 971 12
all 972
imp 973 12
* 2 970
+ 975 315
= 54 976
imp 977 12
all 978
imp 979 12
imp 980 12
imp 974 981
imp 982 12
* 83 1
s 984
= 188 985
imp 986 12
all 987
imp 988 12
* 2 985
+ 990 18
= 0 991
imp 992 12
all 993
imp 994 12
imp 995 12
imp 989 996
imp 997 12
imp 998 12
imp 983 999
imp 1000 12
imp 1001 12
all 1002
imp 1003 12
imp 1004 12
all 1005
imp 1006 12
* 1 230
s 1008
+ 1009 2
= 1010 65
imp 1011 12
all 1012
imp 1013 12
+ 70 1008
= 25 1015
imp 1016 12
all 1017
imp 1018 12
imp 1019 12
imp 1014 1020
imp 1021 12
imp 34 1022
imp 58 1023
all 1024
all 1025
imp 1026 102
imp 1027 12
imp 1028 12
imp 53 1029
imp 1030 12
imp 1031 12
all 1032
imp 1033 12
imp 1034 12
all 1035
imp 1036 12
imp 1037 150
imp 1038 12
imp 1039 12
all 1040
imp 1041 12
imp 1042 12
all 1043
imp 1044 12
imp 1007 1045
imp 968 1046
imp 749 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
= 85 5
= 8 331
imp 1059 12
all 1060
imp 1061 12
v n20
* 1 1063
s 1064
+ 1065 2
= 1066 65
imp 1067 12
all 1068
imp 1069 12
+ 70 1064
= 25 1071
imp 1072 12
all 1073
imp 1074 12
imp 1075 12
imp 1070 1076
imp 1077 12
imp 34 1078
imp 58 1079
all 1080
all 1081
imp 1082 102
imp 1083 12
imp 1084 12
imp 53 1085
imp 1086 12
imp 1087 12
all 1088
imp 1089 12
imp 1090 12
all 1091
imp 1092 12
imp 1093 150
imp 1094 12
imp 1095 12
all 1096
imp 1097 12
imp 1098 12
all 1099
imp 1100 12
imp 34 1101
imp 1062 1102
all 1103
all 1104
imp 1105 12
imp 1058 1106
imp 1107 12
imp 1108 12
all 1109
imp 1110 12
imp 1111 12
all 1112
imp 1113 12
+ 500 2
* 36 85
s 1116
= 1115 1117
imp 1118 12
all 1119
imp 1120 12
* 2 1117
+ 1122 193
= 278 1123
imp 1124 12
all 1125
imp 1126 12
imp 1127 12
imp 1121 1128
imp 1129 12
= 188 277
imp 1131 12
all 1132
imp 1133 12
* 187 236
s 1135
= 8 1136
imp 1137 12
all 1138
imp 1139 12
* 2 1136
+ 1141 0
= 9 1142
imp 1143 12
all 1144
imp 1145 12
imp 1146 12
imp 1140 1147
imp 1148 12
* 209 236
s 1150
= 17 1151
imp 1152 12
all 1153
imp 1154 12
* 2 1151
+ 1156 1
= 9 1157
imp 1158 12
all 1159
imp 1160 12
imp 1161 12
imp 1155 1162
imp 1163 12
s 296
= 8 1165
imp 1166 12
all 1167
imp 1168 12
= 256 296
imp 1170 12
all 1171
imp 1172 12
imp 1173 265
imp 1174 12
imp 1175 12
imp 255 1176
imp 1177 12
imp 1178 416
imp 1178 12
imp 1180 467
imp 1181 12
imp 1179 1182
imp 1183 12
imp 34 1184
imp 1169 1185
all 1186
all 1187
imp 1188 12
imp 229 1189
imp 1190 12
imp 1191 12
imp 228 1192
imp 1193 12
imp 1194 12
all 1195
imp 1196 12
imp 1197 12
all 1198
imp 1199 12
imp 1200 12
all 1201
imp 1202 12
imp 1203 12
all 1204
imp 1205 12
imp 1164 1206
imp 1149 1207
imp 1134 1208
all 1209
all 1210
all 1211
* 754 85
s 1213
= 84 1214
imp 1215 12
all 1216
imp 1217 12
* 2 1214
+ 1219 25
= 278 1220
imp 1221 12
all 1222
imp 1223 12
imp 1224 12
imp 1218 1225
imp 1226 12
imp 1062 517
all 1228
all 1229
imp 1230 12
imp 516 1231
imp 1232 12
imp 1233 12
all 1234
imp 1235 12
imp 1236 12
all 1237
imp 1238 12
imp 1239 12
imp 1227 1240
imp 1241 12
imp 1242 12
imp 1212 1243
imp 1244 12
imp 1245 12
imp 1130 1246
imp 1247 12
imp 1248 12
imp 1114 1249
imp 1250 12
= 8 237
imp 1252 12
all 1253
imp 1254 12
s 500
* 1256 54
s 1257
= 760 1258
imp 1259 12
all 1260
imp 1261 12
* 2 1258
+ 1263 315
= 236 1264
imp 1265 12
all 1266
imp 1267 12
imp 1268 12
imp 1262 1269
imp 1270 12
imp 1271 999
imp 1272 12
imp 1273 12
all 1274
imp 1275 12
imp 1276 12
all 1277
imp 1278 12
= 38 187
imp 1280 12
all 1281
imp 1282 12
= 242 83
imp 1284 12
all 1285
imp 1286 12
= 2 187
imp 248 1288
imp 1287 1289
all 1290
imp 1291 12
imp 1283 1292
imp 1293 12
* 187 2
= 1295 236
imp 1296 12
all 1297
imp 1298 12
= 1295 0
imp 1300 12
all 1301
imp 1302 12
imp 1303 12
imp 1299 1304
imp 1305 12
imp 1306 12
imp 1294 1307
imp 1308 12
* 231 273
= 1310 275
* 1165 271
s 1312
= 760 1313
imp 1314 12
all 1315
imp 1316 12
v n22
* 2 1313
+ 1319 315
= 1318 1320
imp 1321 12
all 1322
imp 1323 12
imp 1324 12
imp 1317 1325
imp 1326 12
* 662 1
s 1328
= 880 1329
imp 1330 12
all 1331
imp 1332 12
* 2 1329
+ 1334 878
= 0 1335
imp 1336 12
all 1337
imp 1338 12
imp 1339 12
imp 1333 1340
imp 1341 12
imp 1342 12
imp 1327 1343
imp 1344 12
imp 1345 12
all 1346
imp 1347 12
imp 1348 12
all 1349
imp 1350 12
imp 1327 917
imp 1352 12
imp 1353 12
all 1354
imp 1355 12
imp 1356 12
all 1357
imp 1358 12
imp 1359 369
imp 1360 12
imp 1361 12
imp 1351 1362
imp 1363 12
imp 1364 12
imp 1311 1365
imp 1366 12
imp 1367 12
all 1368
imp 1369 12
imp 1370 12
all 1371
imp 1372 12
imp 1373 12
all 1374
imp 1375 12
imp 1376 12
all 1377
imp 1378 12
imp 1379 12
all 1380
imp 1381 12
imp 1382 12
all 1383
imp 1384 12
imp 1385 12
all 1386
imp 1387 12
imp 1388 12
all 1389
imp 1390 12
imp 1391 12
all 1392
imp 1393 12
imp 1394 12
all 1395
imp 1396 12
imp 1397 12
all 1398
imp 1399 12
imp 1400 12
all 1401
imp 1402 12
imp 1403 12
all 1404
imp 1405 12
imp 1309 1406
imp 1309 12
* 500 54
s 1409
= 760 1410
imp 1411 12
all 1412
imp 1413 12
* 2 1410
+ 1415 315
= 236 1416
imp 1417 12
all 1418
imp 1419 12
imp 1420 12
imp 1414 1421
imp 1422 12
imp 1423 999
imp 1424 12
imp 1425 12
all 1426
imp 1427 12
imp 1428 12
all 1429
imp 1430 12
imp 1431 465
imp 1432 12
imp 1408 1433
imp 1434 12
imp 1407 1435
imp 1436 12
imp 1279 1437
imp 1255 1438
imp 192 1439
imp 1251 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
imp 1451 12
imp 1057 1452
imp 1453 12
imp 1454 12
imp 964 1455
imp 1456 12
imp 1457 12
imp 846 1458
imp 1459 12
imp 1460 12
imp 556 1461
imp 1462 12
= 8 85
imp 1464 12
all 1465
imp 1466 12
* 1 278
s 1468
+ 1469 2
= 1470 65
imp 1471 12
all 1472
imp 1473 12
+ 70 1468
= 25 1475
imp 1476 12
all 1477
imp 1478 12
imp 1479 12
imp 1474 1480
imp 1481 12
imp 34 1482
imp 1467 1483
all 1484
all 1485
+ 18 36
s 1487
+ 1488 2
= 1489 985
imp 1490 12
all 1491
imp 1492 12
+ 990 1487
= 0 1494
imp 1495 12
all 1496
imp 1497 12
imp 1498 12
imp 1493 1499
imp 1500 12
imp 1501 12
imp 1486 1502
imp 1503 12
imp 1504 12
imp 53 1505
imp 1506 12
imp 1507 12
all 1508
imp 1509 12
imp 1510 12
all 1511
imp 1512 12
* 25 2
= 1514 1
imp 1515 12
all 1516
imp 1517 12
= 8 278
imp 1519 12
all 1520
imp 1521 12
* 1 54
s 1523
+ 1524 2
= 1525 65
imp 1526 12
all 1527
imp 1528 12
+ 70 1523
= 25 1530
imp 1531 12
all 1532
imp 1533 12
imp 1534 12
imp 1529 1535
imp 1536 12
imp 34 1537
imp 1522 1538
all 1539
all 1540
* 500 1
s 1542
= 188 1543
imp 1544 12
all 1545
imp 1546 12
* 2 1543
+ 1548 18
= 0 1549
imp 1550 12
all 1551
imp 1552 12
imp 1553 12
imp 1547 1554
imp 1555 12
imp 1556 12
imp 1541 1557
imp 1558 12
imp 1559 12
imp 53 1560
imp 1561 12
imp 1562 12
all 1563
imp 1564 12
imp 1565 12
all 1566
imp 1567 12
* 85 1
+ 0 1569
* 85 2
+ 36 1571
= 1570 1572
imp 1573 12
all 1574
imp 1575 12
imp 1576 12
all 1577
imp 1578 12
imp 1579 12
imp 1568 1580
imp 1581 12
imp 1582 12
all 1583
imp 1584 12
imp 1518 1585
imp 1585 1518
imp 1587 12
imp 1586 1588
imp 1589 12
imp 1513 1590
all 1591
all 1592
all 1593
all 1594
s 277
= 8 1596
imp 1597 12
all 1598
imp 1599 12
* 1 296
s 1601
+ 1602 2
= 1603 65
imp 1604 12
all 1605
imp 1606 12
+ 70 1601
= 25 1608
imp 1609 12
all 1610
imp 1611 12
imp 1612 12
imp 1607 1613
imp 1614 12
imp 34 1615
imp 58 1616
all 1617
all 1618
imp 1619 102
imp 1620 12
imp 1621 12
imp 53 1622
imp 1623 12
imp 1624 12
all 1625
imp 1626 12
imp 1627 12
all 1628
imp 1629 12
imp 1630 150
imp 1631 12
imp 1632 12
all 1633
imp 1634 12
imp 1635 12
all 1636
imp 1637 12
imp 34 1638
imp 1600 1639
all 1640
all 1641
imp 1642 12
imp 229 1643
imp 1644 12
imp 1645 12
all 1646
imp 1647 12
imp 1648 12
all 1649
imp 1650 12
* 36 25
s 1652
= 188 1653
imp 1654 12
all 1655
imp 1656 12
* 2 1653
+ 1658 18
= 193 1659
imp 1660 12
all 1661
imp 1662 12
imp 1663 12
imp 1657 1664
imp 1665 12
= 188 236
imp 1667 12
all 1668
imp 1669 12
* 187 278
s 1671
= 8 1672
imp 1673 12
all 1674
imp 1675 12
* 2 1672
+ 1677 0
= 54 1678
imp 1679 12
all 1680
imp 1681 12
imp 1682 12
imp 1676 1683
imp 1684 12
* 209 278
s 1686
= 17 1687
imp 1688 12
all 1689
imp 1690 12
* 2 1687
+ 1692 1
= 54 1693
imp 1694 12
all 1695
imp 1696 12
imp 1697 12
imp 1691 1698
imp 1699 12
= 8 848
imp 1701 12
all 1702
imp 1703 12
= 256 847
imp 1705 12
all 1706
imp 1707 12
imp 1708 265
imp 1709 12
imp 1710 12
imp 255 1711
imp 1712 12
imp 1713 416
imp 1713 12
imp 1715 467
imp 1716 12
imp 1714 1717
imp 1718 12
imp 34 1719
imp 1704 1720
all 1721
all 1722
imp 1723 12
imp 229 1724
imp 1725 12
imp 1726 12
imp 228 1727
imp 1728 12
imp 1729 12
all 1730
imp 1731 12
imp 1732 12
all 1733
imp 1734 12
imp 1735 12
all 1736
imp 1737 12
imp 1738 12
all 1739
imp 1740 12
imp 1700 1741
imp 1685 1742
imp 1670 1743
all 1744
all 1745
all 1746
* 86 25
s 1748
= 8 1749
imp 1750 12
all 1751
imp 1752 12
* 2 1749
+ 1754 0
= 193 1755
imp 1756 12
all 1757
imp 1758 12
imp 1759 12
imp 1753 1760
imp 1761 12
= 18 5
imp 1600 517
all 1764
all 1765
imp 1766 12
imp 1763 1767
imp 1768 12
imp 1769 12
all 1770
imp 1771 12
imp 1772 12
all 1773
imp 1774 12
imp 1775 12
imp 1762 1776
imp 1777 12
imp 1778 12
imp 1747 1779
imp 1780 12
imp 1781 12
imp 1666 1782
imp 1783 12
imp 1784 12
imp 1651 1785
imp 1786 12
= 38 54
imp 1788 12
all 1789
imp 1790 12
= 38 1
imp 1792 12
all 1793
imp 1794 12
= 242 0
imp 1796 12
all 1797
imp 1798 12
= 2 1
imp 248 1800
imp 1799 1801
all 1802
imp 1803 12
imp 1795 1804
imp 1805 12
+ 754 2
s 275
= 1807 1808
imp 1809 12
all 1810
imp 1811 12
= 114 278
imp 1813 12
all 1814
imp 1815 12
+ 710 2
= 1817 231
imp 1818 12
all 1819
imp 1820 12
* 10 275
s 1822
= 760 1823
imp 1824 12
all 1825
imp 1826 12
* 2 1823
+ 1828 315
= 230 1829
imp 1830 12
all 1831
imp 1832 12
imp 1833 12
imp 1827 1834
imp 1835 12
imp 1836 808
imp 1837 12
imp 1838 12
all 1839
imp 1840 12
imp 1841 12
all 1842
imp 1843 12
* 236 2
= 1845 85
imp 1846 12
all 1847
imp 1848 12
= 8 273
imp 1850 12
all 1851
imp 1852 12
* 1 271
s 1854
+ 1855 2
= 1856 65
imp 1857 12
all 1858
imp 1859 12
+ 70 1854
= 25 1861
imp 1862 12
all 1863
imp 1864 12
imp 1865 12
imp 1860 1866
imp 1867 12
imp 34 1868
imp 1853 1869
all 1870
all 1871
* 10 1
s 1873
= 188 1874
imp 1875 12
all 1876
imp 1877 12
* 2 1874
+ 1879 18
= 0 1880
imp 1881 12
all 1882
imp 1883 12
imp 1884 12
imp 1878 1885
imp 1886 12
imp 1887 12
imp 1872 1888
imp 1889 12
imp 1890 12
imp 53 1891
imp 1892 12
imp 1893 12
all 1894
imp 1895 12
imp 1896 12
all 1897
imp 1898 12
* 277 1
+ 0 1900
* 277 2
+ 36 1902
= 1901 1903
imp 1904 12
all 1905
imp 1906 12
imp 1907 12
all 1908
imp 1909 12
imp 1910 12
imp 1899 1911
imp 1912 12
imp 1913 12
all 1914
imp 1915 12
imp 1849 1916
= 1845 193
imp 1918 12
all 1919
imp 1920 12
imp 1921 1916
imp 1922 12
imp 1917 1923
imp 1924 12
imp 1844 1925
imp 1821 1926
imp 1816 1927
imp 1812 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
imp 1806 1937
imp 1791 1938
imp 1787 1939
all 1940
all 1941
all 1942
all 1943
all 1944
all 1945
all 1946
all 1947
imp 1595 1948
imp 1463 1949"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 25 18
imp 114 89
all 115
imp 116 89
all 117
all 118
= 8 6
imp 120 89
all 121
imp 122 89
all 123
= 5 1
= 25 5
imp 126 89
all 127
imp 128 89
imp 125 129
all 130
all 131
v n3
+ 133 1
= 134 17
imp 135 89
all 136
imp 137 89
= 134 5
imp 139 89
all 140
imp 141 89
imp 129 142
imp 138 143
all 144
all 145
all 146
v n4
+ 148 1
= 149 133
imp 150 89
all 151
imp 152 89
+ 148 17
+ 154 1
+ 133 5
= 155 156
imp 157 89
all 158
imp 159 89
imp 129 160
imp 153 161
all 162
all 163
all 164
all 165
* 148 17
+ 167 1
* 133 5
= 168 169
imp 170 89
all 171
imp 172 89
imp 129 173
imp 153 174
all 175
all 176
all 177
all 178
+ 156 1
= 180 18
imp 181 89
all 182
imp 183 89
imp 184 138
all 185
all 186
all 187
s 17
+ 189 1
= 190 6
imp 191 89
all 192
imp 193 89
imp 129 194
all 195
all 196
= 7 5
imp 198 89
all 199
imp 200 89
imp 201 89
all 202
= 190 5
imp 204 89
all 205
imp 206 89
imp 125 89
imp 207 208
all 209
all 210
= 1 0
imp 212 89
s 1
= 5 214
imp 215 89
all 216
imp 217 89
imp 213 218
all 219
imp 129 89
= 8 17
imp 222 89
all 223
imp 224 89
imp 221 225
all 226
all 227
imp 208 207
imp 129 229
all 230
all 231
imp 225 125
imp 129 233
all 234
all 235
= 8 0
imp 237 212
all 238
all 239
* 17 214
* 5 214
= 241 242
imp 243 37
imp 138 244
all 245
all 246
all 247
all 244
all 249
all 250
+ 148 133
s 252
+ 253 1
= 254 18
imp 255 89
all 256
imp 257 89
* 252 252
+ 259 148
s 260
+ 261 1
* 18 18
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 258 268
all 269
all 270
all 271
all 272
+ 133 17
* 274 274
+ 275 133
* 8 8
+ 277 5
= 276 278
= 274 8
imp 279 280
all 281
all 282
all 283
all 284
= 133 5
= 17 1
imp 287 89
imp 286 288
imp 289 89
imp 279 290
all 291
all 292
all 293
all 294
+ 51 1
= 296 5
imp 297 89
all 298
imp 299 89
imp 300 218
all 301
= 296 6
imp 303 89
all 304
imp 305 89
all 306
s 133
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 17
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
all 322
imp 323 89
all 324
all 325
* 189 133
s 327
= 7 328
imp 329 89
all 330
imp 331 89
* 328 1
+ 333 5
= 334 148
imp 335 89
all 336
imp 337 89
imp 338 89
imp 332 339
imp 340 89
* 1 328
+ 342 5
= 148 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 332 348
imp 349 89
imp 341 350
all 351
all 352
all 353
all 354
imp 350 89
all 356
imp 357 89
all 358
all 359
all 360
= 7 17
imp 362 89
all 363
imp 364 89
imp 221 365
all 366
all 367
s 148
+ 369 1
v n5
s 371
= 370 372
imp 373 89
all 374
imp 375 89
* 369 5
+ 377 133
= 378 371
* 369 1
+ 380 17
= 381 371
imp 382 225
imp 379 383
imp 376 384
all 385
all 386
all 387
all 388
all 389
all 390
= 190 308
imp 392 89
all 393
imp 394 89
+ 313 17
= 396 148
imp 397 89
all 398
imp 399 89
imp 400 89
imp 395 401
imp 402 89
= 314 148
imp 404 89
all 405
imp 406 89
imp 407 89
imp 312 408
imp 409 89
imp 410 125
imp 403 411
all 412
all 413
all 414
all 415
imp 350 341
all 417
all 418
all 419
all 420
* 308 148
s 422
= 190 423
imp 424 89
all 425
imp 426 89
* 1 423
+ 428 17
= 371 429
imp 430 89
all 431
imp 432 89
imp 433 89
imp 427 434
imp 435 89
= 7 423
imp 437 89
all 438
imp 439 89
+ 428 5
= 371 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 440 446
imp 447 89
imp 448 125
imp 436 449
all 450
all 451
all 452
all 453
all 454
s 51
+ 456 1
* 51 5
s 458
= 457 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 51
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
v n6
s 473
= 190 474
imp 475 89
all 476
imp 477 89
v n7
* 5 479
s 480
+ 481 1
s 189
* 483 133
s 484
= 482 485
imp 486 89
all 487
imp 488 89
* 1 485
+ 490 480
= 148 491
imp 492 89
all 493
imp 494 89
imp 495 89
imp 489 496
imp 497 89
imp 350 498
imp 478 499
all 500
all 501
+ 308 1
s 369
* 504 5
s 505
= 503 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 133
= 17 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 519 89
imp 502 520
imp 521 89
imp 522 89
imp 472 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
= 190 479
imp 532 89
all 533
imp 534 89
v n8
* 5 536
s 537
+ 538 1
= 539 485
imp 540 89
all 541
imp 542 89
+ 490 537
= 148 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 350 551
imp 535 552
all 553
all 554
* 372 5
s 556
= 503 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 133
= 17 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
imp 570 89
imp 555 571
imp 572 89
imp 573 89
imp 472 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
* 1 133
= 5 583
imp 584 89
imp 582 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 531 590
all 591
all 592
all 593
= 190 0
imp 595 89
all 596
imp 597 89
* 5 473
s 599
+ 600 1
= 601 485
imp 602 89
all 603
imp 604 89
+ 490 599
= 148 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 605 611
imp 612 89
imp 350 613
imp 598 614
all 615
all 616
= 503 459
imp 618 89
all 619
imp 620 89
+ 464 133
= 17 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 89
imp 617 630
imp 631 89
imp 632 89
imp 472 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 638 89
all 639
imp 640 89
= 1 51
imp 641 642
all 643
all 644
= 296 17
imp 646 89
all 647
imp 648 89
= 296 69
imp 650 89
all 651
imp 652 89
imp 300 653
imp 649 654
all 655
all 656
= 190 473
imp 658 89
all 659
imp 660 89
imp 661 499
all 662
all 663
s 377
= 503 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 133
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 664 679
imp 680 89
imp 681 89
imp 472 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 300
all 691
all 692
imp 300 693
all 694
* 133 1
= 696 17
imp 697 89
all 698
imp 699 89
= 696 69
imp 701 89
all 702
imp 703 89
imp 700 704
all 705
all 706
all 707
imp 194 129
all 709
all 710
= 25 69
imp 712 89
all 713
imp 714 89
imp 300 715
all 716
all 717
= 8 133
imp 719 89
all 720
imp 721 89
= 59 17
imp 723 89
all 724
imp 725 89
imp 722 726
imp 300 727
all 728
imp 142 89
imp 729 730
imp 731 89
imp 732 89
imp 300 733
imp 734 89
imp 735 89
all 736
imp 737 89
all 738
all 739
* 5 5
* 5 741
s 742
= 58 743
imp 744 89
all 745
imp 746 89
imp 300 747
all 748
* 133 17
* 750 59
* 169 70
= 751 752
all 753
all 754
all 755
all 756
= 296 148
imp 758 89
all 759
imp 760 89
= 8 148
imp 762 89
all 763
imp 764 89
= 59 371
imp 766 89
all 767
imp 768 89
imp 765 769
imp 300 770
all 771
= 25 133
imp 773 89
all 774
imp 775 89
* 189 371
s 777
* 778 5
* 308 371
s 780
* 781 1
s 782
= 779 783
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 365 790
imp 776 791
imp 772 792
imp 761 793
all 794
all 795
all 796
all 797
s 70
* 5 799
+ 800 1
* 17 801
s 802
s 69
* 804 799
= 803 805
all 806
all 807
all 808
= 59 133
imp 810 89
all 811
imp 812 89
imp 225 813
imp 300 814
all 815
= 7 133
imp 817 89
all 818
imp 819 89
* 6 148
s 821
* 822 1
* 423 17
s 824
= 823 825
imp 826 89
all 827
imp 828 89
imp 820 829
all 830
imp 831 89
all 832
imp 833 89
imp 816 834
imp 649 835
all 836
all 837
s 313
+ 750 5
* 839 840
+ 17 841
* 1 840
+ 843 17
* 844 308
+ 845 5
= 842 846
all 847
all 848
all 849
all 850
* 423 1
= 852 5
imp 853 89
all 854
imp 855 89
+ 371 5
= 857 429
imp 858 89
all 859
imp 860 89
imp 861 89
imp 427 862
imp 863 89
imp 856 864
imp 436 865
all 866
all 867
all 868
all 869
all 870
= 296 133
imp 872 89
all 873
imp 874 89
= 59 148
imp 876 89
all 877
imp 878 89
imp 722 879
imp 300 880
all 881
= 5 429
imp 883 89
all 884
imp 885 89
imp 886 89
imp 427 887
imp 888 89
= 190 371
imp 890 89
all 891
imp 892 89
* 189 473
s 894
= 7 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 5
= 479 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
= 133 901
imp 909 89
all 910
imp 911 89
imp 912 89
imp 899 913
imp 914 89
imp 908 915
imp 893 916
all 917
all 918
imp 919 89
imp 889 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 722 925
imp 882 926
imp 875 927
all 928
all 929
all 930
all 931
imp 350 765
all 933
all 934
all 935
all 936
= 149 5
imp 938 89
all 939
imp 940 89
* 189 148
s 942
= 7 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 5
= 133 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 908 956
imp 893 957
all 958
all 959
imp 960 89
all 961
imp 962 89
imp 941 963
imp 729 964
imp 300 965
all 966
all 967
all 968
all 969
* 189 479
s 971
= 7 972
imp 973 89
all 974
imp 975 89
* 1 972
+ 977 5
= 536 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 976 983
imp 984 89
imp 985 350
imp 661 986
all 987
all 988
imp 989 89
imp 678 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
all 998
all 999
all 1000
all 1001
* 189 536
s 1003
= 7 1004
imp 1005 89
all 1006
imp 1007 89
v n9
* 1 1004
+ 1010 5
= 1009 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1008 1016
imp 1017 89
imp 1018 908
imp 893 1019
all 1020
all 1021
= 190 133
imp 1023 89
all 1024
imp 1025 89
= 371 949
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 947 1031
imp 1032 89
imp 1033 908
imp 1026 1034
imp 1022 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
* 133 371
s 1044
+ 1045 1
= 1046 506
imp 1047 89
all 1048
imp 1049 89
+ 511 1044
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 1058 89
imp 502 1059
imp 1060 89
imp 1061 89
imp 472 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 690 1070
all 1071
all 1072
all 1073
* 5 1009
s 1075
+ 1076 1
= 1077 485
imp 1078 89
all 1079
imp 1080 89
+ 490 1075
= 148 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 350 1089
imp 661 1090
all 1091
all 1092
imp 1093 679
imp 1094 89
imp 1095 89
imp 472 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
+ 536 473
= 190 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 1090
all 1110
all 1111
* 371 133
s 1113
+ 1114 1
+ 473 148
s 1116
* 1117 5
s 1118
= 1115 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 1113
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1132 89
imp 1112 1133
imp 1134 89
imp 1135 89
imp 472 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1104 1144
all 1145
all 1146
imp 690 1147
all 1148
all 1149
all 1150
* 371 5
+ 148 1152
* 371 1
+ 133 1154
= 1153 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
+ 133 1152
+ 17 1154
= 1163 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
= 1153 1164
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1171 1178
imp 1162 1179
all 1180
all 1181
all 1182
all 1183
+ 167 1152
+ 750 1154
= 1185 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1162 1193
all 1194
all 1195
all 1196
all 1197
* 17 148
+ 1199 1152
* 17 133
+ 1201 1154
= 1200 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1162 1209
all 1210
all 1211
all 1212
all 1213
* 473 5
+ 371 1215
* 473 1
+ 148 1217
= 1216 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
+ 133 1215
+ 17 1217
= 1226 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
+ 1113 1215
+ 167 1217
= 1235 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1234 1243
imp 1225 1244
all 1245
all 1246
all 1247
all 1248
all 1249
* 5 371
s 1251
+ 1252 1
= 1253 485
imp 1254 89
all 1255
imp 1256 89
+ 490 1251
= 148 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 350 1265
imp 598 1266
all 1267
all 1268
imp 472 89
imp 1269 1270
imp 1271 89
imp 1272 89
imp 472 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
all 1281
+ 17 169
+ 17 696
= 1283 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
all 1291
all 1292
= 70 5
imp 1294 89
all 1295
imp 1296 89
imp 213 129
imp 1297 1298
all 1299
all 1300
= 48 5
imp 1302 89
all 1303
imp 1304 89
imp 1305 212
all 1306
imp 726 125
imp 1297 1308
all 1309
all 1310
= 59 51
imp 1312 89
all 1313
imp 1314 89
imp 1315 642
all 1316
= 457 5
imp 1318 89
all 1319
imp 1320 89
imp 642 89
= 1 5
imp 1322 1323
imp 726 1324
all 1325
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1315 89
imp 1329 1330
all 1331
imp 237 89
all 1333
imp 1334 89
imp 1335 212
all 1336
imp 726 726
imp 102 1338
all 1339
imp 1340 89
imp 92 1341
imp 1342 89
imp 1343 89
imp 102 1344
imp 1345 89
all 1346
+ 69 1
= 1348 133
imp 1349 89
imp 820 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 300 1358
all 1359
all 1360
= 17 0
= 1 133
imp 1362 1363
+ 696 5
= 1365 148
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 820 1370
imp 1371 89
imp 875 1372
imp 1373 89
imp 1364 1374
imp 1375 89
imp 1352 1376
all 1377
all 1378
all 1379
all 1380
= 5 0
= 1 17
imp 1382 1383
+ 70 5
= 1385 133
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 365 1390
imp 1391 89
imp 649 1392
imp 1393 89
imp 1384 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
all 1399
all 1400
imp 813 726
imp 879 1402
all 1403
imp 1404 89
imp 726 1405
imp 1406 89
imp 1407 89
imp 813 1408
imp 1409 89
imp 879 726
imp 813 1411
all 1412
imp 1413 89
imp 813 1414
imp 1415 89
imp 1416 89
imp 726 1417
imp 1418 89
imp 1410 1419
all 1420
all 1421
all 1422
= 696 18
imp 1424 89
all 1425
imp 1426 89
= 696 5
imp 1428 89
all 1429
imp 1430 89
imp 1427 1431
imp 700 1432
all 1433
all 1434
all 1435
imp 1427 700
imp 1431 1437
all 1438
all 1439
all 1440
+ 0 696
= 1283 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 1297
all 1450
all 1451
* 148 5
+ 133 1453
* 148 1
+ 17 1455
= 1454 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
+ 17 1453
+ 133 1455
= 1464 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1463 1472
all 1473
all 1474
all 1475
= 1455 133
imp 1477 89
all 1478
imp 1479 89
imp 1463 1171
imp 1480 1481
all 1482
all 1483
all 1484
all 1485
imp 1297 1449
all 1487
all 1488
imp 769 726
imp 879 1490
all 1491
imp 1492 89
imp 879 1493
imp 1494 89
imp 1495 89
imp 813 1496
imp 1497 89
imp 813 1490
all 1499
imp 1500 89
imp 879 1501
imp 1502 89
imp 1503 89
imp 726 1504
imp 1505 89
imp 1498 1506
imp 1162 1507
all 1508
all 1509
all 1510
all 1511
imp 1362 1382
= 7 148
imp 1514 89
all 1515
imp 1516 89
+ 750 1
= 1518 148
imp 1519 89
imp 1517 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 875 1525
imp 1526 89
imp 1513 1527
imp 1528 89
imp 1352 1529
all 1530
all 1531
all 1532
all 1533
imp 1382 212
imp 649 1355
imp 1536 89
imp 1535 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
all 1542
all 1543
= 503 371
imp 1545 89
all 1546
imp 1547 89
* 148 133
+ 1549 17
= 1550 371
imp 1551 89
imp 1548 1552
imp 1553 89
= 7 371
imp 1555 89
all 1556
imp 1557 89
+ 1453 1
= 1559 371
imp 1560 89
imp 1558 1561
imp 1562 89
imp 1563 290
imp 1554 1564
all 1565
all 1566
all 1567
all 1568
all 1569
all 1570
imp 1376 1352
imp 1529 1572
imp 875 1573
all 1574
all 1575
all 1576
all 1577
imp 1376 1349
imp 1529 1579
all 1580
all 1581
all 1582
all 1583
+ 148 696
= 1283 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1396 1592
all 1593
all 1594
all 1595
= 133 0
= 5 17
imp 1597 1598
= 190 148
imp 1600 89
all 1601
imp 1602 89
+ 1455 17
= 1604 133
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 761 1611
imp 1612 89
imp 1599 1613
imp 1614 89
imp 769 1411
all 1616
imp 1617 89
imp 813 1618
imp 1619 89
imp 1620 89
imp 879 1621
imp 1622 89
imp 1506 1623
imp 1615 1624
all 1625
all 1626
all 1627
all 1628
imp 1410 89
all 1630
imp 1631 89
imp 776 1632
all 1633
all 1634
all 1635
all 1632
all 1637
imp 1297 1431
imp 700 1639
all 1640
all 1641
all 1642
* 750 1
= 1644 169
imp 1645 89
all 1646
imp 1647 89
imp 1297 1648
all 1649
all 1650
all 1651
imp 1362 89
imp 1648 1297
imp 1653 1654
all 1655
all 1656
all 1657
= 696 371
imp 1659 89
all 1660
imp 1661 89
= 696 148
imp 1663 89
all 1664
imp 1665 89
= 59 473
imp 1667 89
all 1668
imp 1669 89
imp 769 879
imp 1670 1671
all 1672
imp 1673 89
imp 1666 1674
imp 1675 89
imp 1676 89
imp 1662 1677
imp 1678 89
* 17 371
= 59 1680
imp 1681 89
all 1682
imp 1683 89
= 59 1199
imp 1685 89
all 1686
imp 1687 89
= 59 1201
imp 1689 89
all 1690
imp 1691 89
imp 1688 1692
imp 1684 1693
imp 1679 1694
all 1695
all 1696
all 1697
all 1698
all 1699
imp 125 1297
all 1701
all 1702
imp 726 642
imp 813 1704
all 1705
= 55 17
imp 1707 89
all 1708
imp 1709 89
imp 726 1315
imp 813 1711
all 1712
imp 1713 89
imp 97 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1706 1719
all 1720
all 1721
imp 813 642
imp 726 1723
all 1724
= 59 750
imp 1726 89
all 1727
imp 1728 89
imp 1729 813
imp 813 1729
imp 1731 89
imp 1730 1732
imp 1733 89
imp 1725 1734
all 1735
all 1736
all 1737
imp 879 642
imp 726 1739
all 1740
imp 1729 726
imp 726 1729
imp 1743 89
imp 1742 1744
imp 1745 89
imp 1741 1746
all 1747
all 1748
all 1749
= 17 278
v n10
s 1752
= 190 1753
imp 1754 89
all 1755
imp 1756 89
= 190 536
imp 1758 89
all 1759
imp 1760 89
v n17
* 5 1762
s 1763
+ 1764 1
= 1765 485
imp 1766 89
all 1767
imp 1768 89
+ 490 1763
= 148 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 350 1777
imp 1761 1778
all 1779
all 1780
* 474 5
s 1782
= 370 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 148
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
imp 1796 89
imp 1781 1797
imp 1798 89
imp 1799 89
imp 472 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 649 297
= 25 51
imp 1810 89
all 1811
imp 1812 89
imp 1813 212
imp 1814 89
imp 1809 1815
imp 1816 89
+ 51 0
* 1818 1818
+ 1819 51
+ 0 1820
* 1821 1821
+ 1822 0
+ 133 1823
* 1824 1824
+ 1825 133
+ 51 1826
* 1827 1827
+ 1828 51
+ 1 1829
* 1830 1830
+ 1831 1
= 17 1832
imp 1833 89
imp 1817 1834
imp 1835 89
imp 1836 89
imp 1808 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 350 1845
imp 1757 1846
all 1847
all 1848
imp 1849 89
imp 1751 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
* 51 17
s 1859
= 7 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 5
= 133 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
= 503 536
imp 1874 89
all 1875
imp 1876 89
= 190 781
imp 1878 89
all 1879
imp 1880 89
* 1 781
+ 1882 17
= 473 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
s 308
* 1891 371
s 1892
= 7 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 5
= 473 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
= 371 276
= 148 278
v n15
s 1909
= 190 1910
imp 1911 89
all 1912
imp 1913 89
s 1009
= 457 1915
imp 1916 89
all 1917
imp 1918 89
= 59 1753
imp 1920 89
all 1921
imp 1922 89
= 1 1915
imp 1322 1924
imp 1923 1925
all 1926
imp 1927 89
imp 1919 1928
imp 1929 89
* 1915 1
= 1931 1909
imp 1932 89
all 1933
imp 1934 89
= 1931 17
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1935 1940
imp 1941 89
imp 1942 89
imp 1930 1943
imp 1944 89
v n21
s 1946
v n12
* 1947 1948
v n14
= 1949 1950
v n11
+ 536 479
* 1953 1953
+ 1954 536
+ 1009 1955
* 1956 1956
+ 1957 1009
+ 1752 1958
* 1959 1959
+ 1960 1752
+ 1952 1961
* 1962 1962
+ 1963 1952
+ 1948 1964
* 1965 1965
+ 1966 1948
s 1967
+ 1968 1
v n18
* 1910 1970
s 1971
= 1969 1972
imp 1973 89
all 1974
imp 1975 89
v n19
* 1 1972
+ 1978 1967
= 1977 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1976 1984
imp 1985 89
+ 133 264
* 1987 1987
+ 1988 133
+ 148 1989
* 1990 1990
+ 1991 148
+ 371 1992
* 1993 1993
+ 1994 371
+ 473 1995
* 1996 1996
+ 1997 473
s 1998
+ 1999 1
v n13
s 2001
* 2002 1970
s 2003
= 2000 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 1998
= 1977 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
* 1952 148
* 1752 371
+ 1009 17
+ 536 133
+ 479 1
+ 473 5
+ 2022 2023
* 2024 2024
+ 2025 2022
+ 2021 2026
* 2027 2027
+ 2028 2021
+ 2020 2029
* 2030 2030
+ 2031 2020
+ 2019 2032
* 2033 2033
+ 2034 2019
+ 2018 2035
* 2036 2036
+ 2037 2018
= 2001 2038
imp 2039 89
imp 2017 2040
imp 2041 89
imp 2042 89
imp 1986 2043
imp 2044 89
imp 2045 89
imp 1951 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1945 2087
imp 1945 89
= 7 778
imp 2090 89
all 2091
imp 2092 89
* 1 778
+ 2094 5
= 473 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
+ 17 278
* 2103 2103
+ 2104 17
+ 133 2105
* 2106 2106
+ 2107 133
+ 148 2108
* 2109 2109
+ 2110 148
+ 371 2111
* 2112 2112
+ 2113 371
= 473 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2102 2134
imp 2135 89
imp 2089 2136
imp 2137 89
imp 2088 2138
imp 2139 89
imp 350 2140
imp 1914 2141
all 2142
all 2143
imp 2144 89
imp 1908 2145
imp 2146 89
imp 2147 89
imp 1907 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 1906 2162
imp 1890 2163
imp 1877 2164
all 2165
all 2166
all 2167
* 372 17
s 2169
= 370 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 148
= 133 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
= 371 278
imp 350 2133
imp 1757 2185
all 2186
all 2187
imp 2188 89
imp 2184 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2183 2198
imp 2199 89
imp 2200 89
imp 2168 2201
imp 2202 89
imp 2203 89
imp 1873 2204
imp 2205 89
imp 2206 89
imp 1858 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
all 2221
all 2222
all 2223
s 1948
= 190 2225
imp 2226 89
all 2227
imp 2228 89
* 5 1977
s 2230
+ 2231 1
= 2232 485
imp 2233 89
all 2234
imp 2235 89
+ 490 2230
= 148 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
imp 350 2244
imp 1761 2245
all 2246
all 2247
imp 2248 1797
imp 2249 89
imp 2250 89
imp 472 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 1837
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 350 2267
imp 2229 2268
all 2269
all 2270
imp 2271 89
imp 2184 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
* 51 371
s 2281
= 370 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 148
= 473 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
= 503 1752
imp 2296 89
all 2297
imp 2298 89
* 308 536
s 2300
= 190 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 17
= 1009 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
* 1891 536
s 2315
= 7 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 5
= 1009 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
s 1762
= 190 2330
imp 2331 89
all 2332
imp 2333 89
= 1931 1762
imp 2335 89
all 2336
imp 2337 89
imp 2338 1940
imp 2339 89
imp 2340 89
imp 1930 2341
imp 2342 89
imp 2343 2087
imp 2343 89
imp 2345 2136
imp 2346 89
imp 2344 2347
imp 2348 89
imp 350 2349
imp 2334 2350
all 2351
all 2352
imp 2353 89
imp 1908 2354
imp 2355 89
imp 2356 89
imp 1907 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2329 2371
imp 2314 2372
imp 2299 2373
all 2374
all 2375
all 2376
s 479
* 2378 371
s 2379
= 503 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 133
= 473 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
imp 2229 2185
all 2394
all 2395
imp 2396 89
imp 1908 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2393 2406
imp 2407 89
imp 2408 89
imp 2377 2409
imp 2410 89
imp 2411 89
imp 2295 2412
imp 2413 89
imp 2414 89
imp 2280 2415
imp 2416 89
= 190 2378
imp 2418 89
all 2419
imp 2420 89
s 536
= 7 2422
imp 2423 89
all 2424
imp 2425 89
s 264
+ 2427 1
* 1753 2001
s 2429
= 2428 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 264
= 1950 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
+ 371 260
* 2444 2444
+ 2445 371
+ 473 2446
* 2447 2447
+ 2448 473
+ 479 2449
* 2450 2450
+ 2451 479
+ 536 2452
* 2453 2453
+ 2454 536
s 2455
+ 2456 1
* 1915 5
s 2458
= 2457 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 2455
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 89
imp 2443 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2426 2499
imp 2421 2500
imp 2417 2501
all 2502
all 2503
all 2504
all 2505
all 2506
all 2507
all 2508
all 2509
all 2510
v n16
s 2512
* 2513 1762
s 2514
= 2428 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 264
= 1970 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
+ 1752 1009
* 2529 2529
+ 2530 1752
+ 1952 2531
* 2532 2532
+ 2533 1952
+ 1948 2534
* 2535 2535
+ 2536 1948
+ 2001 2537
* 2538 2538
+ 2539 2001
+ 1950 2540
* 2541 2541
+ 2542 1950
s 2543
+ 2544 1
* 1910 5
s 2546
= 2545 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 2543
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 89
imp 2528 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
= 2457 2547
imp 2570 89
all 2571
imp 2572 89
+ 2552 2455
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 89
imp 2528 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
= 1952 371
= 1752 148
= 1009 133
= 536 17
= 479 5
= 473 1
imp 2596 89
imp 2595 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
imp 2602 89
imp 2593 2603
imp 2604 89
imp 2605 89
imp 2592 2606
imp 2607 89
imp 2608 89
imp 2591 2609
imp 2610 89
imp 2590 2611
imp 2569 2612
all 2613
all 2614
all 2615
all 2616
all 2617
all 2618
all 2619
all 2620
all 2621
all 2622
all 2623
all 2624
all 2625
all 2626
all 2627
all 2628
= 190 2422
imp 2630 89
all 2631
imp 2632 89
* 51 479
s 2634
= 2428 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 264
= 536 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
imp 2648 679
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
* 5 1909
s 2657
+ 2658 1
= 2659 485
imp 2660 89
all 2661
imp 2662 89
+ 490 2657
= 148 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 350 2671
imp 1761 2672
all 2673
all 2674
imp 2675 1797
imp 2676 89
imp 2677 89
imp 472 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 1837
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2656 2694
imp 2633 2695
imp 2417 2696
all 2697
all 2698
all 2699
all 2700
all 2701
all 2702
all 2703
all 2704
all 2705
= 473 278
= 190 2002
imp 2708 89
all 2709
imp 2710 89
v n20
* 5 2712
s 2713
+ 2714 1
= 2715 485
imp 2716 89
all 2717
imp 2718 89
+ 490 2713
= 148 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2719 2725
imp 2726 89
imp 350 2727
imp 1761 2728
all 2729
all 2730
imp 2731 1797
imp 2732 89
imp 2733 89
imp 472 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 1837
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 350 2750
imp 2711 2751
all 2752
all 2753
imp 2754 89
imp 2707 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
+ 372 1
* 51 473
s 2765
= 2764 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 371
= 479 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
= 503 1952
imp 2780 89
all 2781
imp 2782 89
* 308 1009
s 2784
= 190 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 17
= 1752 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
* 1891 1009
s 2799
= 7 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 5
= 1752 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
s 1970
= 190 2814
imp 2815 89
all 2816
imp 2817 89
= 1931 1970
imp 2819 89
all 2820
imp 2821 89
imp 2822 1940
imp 2823 89
imp 2824 89
imp 1930 2825
imp 2826 89
imp 2827 2087
imp 2827 89
imp 2829 2136
imp 2830 89
imp 2828 2831
imp 2832 89
imp 350 2833
imp 2818 2834
all 2835
all 2836
imp 2837 89
imp 1908 2838
imp 2839 89
imp 2840 89
imp 1907 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2813 2855
imp 2798 2856
imp 2783 2857
all 2858
all 2859
all 2860
* 2422 473
s 2862
= 370 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 148
= 479 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2711 2185
all 2877
all 2878
imp 2879 89
imp 2184 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2876 2889
imp 2890 89
imp 2891 89
imp 2861 2892
imp 2893 89
imp 2894 89
imp 2779 2895
imp 2896 89
imp 2897 89
imp 2763 2898
imp 2899 89
= 190 1915
imp 2901 89
all 2902
imp 2903 89
s 372
* 2905 536
s 2906
= 2428 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 264
= 1009 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 679
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
= 457 308
imp 2929 89
all 2930
imp 2931 89
= 59 369
imp 2933 89
all 2934
imp 2935 89
= 1 308
imp 1322 2937
imp 2936 2938
all 2939
imp 2940 89
imp 2932 2941
imp 2942 89
= 313 1009
imp 2944 89
all 2945
imp 2946 89
= 313 17
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2954 89
imp 2943 2955
imp 2956 89
* 1910 1948
= 2958 1950
* 2814 1946
s 2960
= 2428 2961
imp 2962 89
all 2963
imp 2964 89
v n22
* 1 2961
+ 2967 264
= 2966 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2965 2973
imp 2974 89
* 2330 5
s 2976
= 2545 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 2543
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
imp 2990 89
imp 2975 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2975 2582
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 2040
imp 3008 89
imp 3009 89
imp 2999 3010
imp 3011 89
imp 3012 89
imp 2959 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 2957 3054
imp 2957 89
* 372 536
s 3057
= 2428 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 264
= 1009 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
imp 3071 679
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 2134
imp 3080 89
imp 3056 3081
imp 3082 89
imp 3055 3083
imp 3084 89
imp 2928 3085
imp 2904 3086
imp 1877 3087
imp 2900 3088
all 3089
all 3090
all 3091
all 3092
all 3093
all 3094
all 3095
all 3096
all 3097
all 3098
imp 3099 89
imp 2706 3100
imp 3101 89
imp 3102 89
imp 2629 3103
imp 3104 89
imp 3105 89
imp 2511 3106
imp 3107 89
imp 3108 89
imp 2224 3109
imp 3110 89
+ 133 51
s 3112
+ 3113 1
= 3114 665
imp 3115 89
all 3116
imp 3117 89
+ 670 3112
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 3126 89
imp 664 3127
imp 3128 89
imp 3129 89
imp 472 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
= 1455 5
imp 3139 89
all 3140
imp 3141 89
+ 17 1215
+ 51 1217
= 3143 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 582 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3142 3157
imp 3157 3142
imp 3159 89
imp 3158 3160
imp 3161 89
imp 3138 3162
all 3163
all 3164
all 3165
all 3166
imp 3167 2697
imp 3111 3168
all 3169
all 3170
all 3171
all 3172
all 3173
all 3174
all 3175
all 3176
all 3177
imp 3167 3163
imp 3111 3179
all 3180
all 3181
all 3182
all 3183
imp 690 142
imp 649 3185
imp 875 3186
all 3187
all 3188
all 3189
imp 3167 3089
imp 3111 3191
all 3192
all 3193
all 3194
all 3195
all 3196
all 3197
all 3198
all 3199
all 3200
all 3201
= 5 70
imp 3203 300
imp 649 3204
all 3205
all 3206
all 3207
imp 3203 225
imp 875 3209
all 3210
all 3211
all 3212
imp 661 552
all 3214
all 3215
imp 3216 679
imp 3217 89
imp 3218 89
imp 472 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 3152
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
+ 479 473
= 190 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 552
all 3238
all 3239
+ 371 148
s 3241
* 3242 5
s 3243
= 503 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 133
= 17 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
imp 3257 89
imp 3240 3258
imp 3259 89
imp 3260 89
imp 472 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 3152
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3232 3274
imp 3157 3275
all 3276
all 3277
all 3278
all 3279
+ 17 1152
+ 51 1154
= 3281 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 690 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
* 479 473
= 190 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 552
all 3301
all 3302
* 371 148
s 3304
* 3305 5
s 3306
= 503 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 133
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 89
imp 3303 3321
imp 3322 89
imp 3323 89
imp 472 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 3152
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
all 3337
imp 3295 3338
all 3339
all 3340
all 3341
s 1952
= 190 3343
imp 3344 89
all 3345
imp 3346 89
* 5 1970
s 3348
+ 3349 1
= 3350 485
imp 3351 89
all 3352
imp 3353 89
+ 490 3348
= 148 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 350 3362
imp 1761 3363
all 3364
all 3365
imp 3366 1797
imp 3367 89
imp 3368 89
imp 472 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 1837
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 350 3385
imp 3347 3386
all 3387
all 3388
imp 3389 89
imp 1908 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
* 51 148
s 3399
= 503 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 133
= 371 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
= 503 1009
imp 3414 89
all 3415
imp 3416 89
* 308 479
s 3418
= 190 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 17
= 536 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
* 1891 479
s 3433
= 7 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 5
= 536 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
= 190 2513
imp 3448 89
all 3449
imp 3450 89
= 1931 2512
imp 3452 89
all 3453
imp 3454 89
imp 3455 1940
imp 3456 89
imp 3457 89
imp 1930 3458
imp 3459 89
imp 3460 2087
imp 3460 89
imp 3462 2136
imp 3463 89
imp 3461 3464
imp 3465 89
imp 350 3466
imp 3451 3467
all 3468
all 3469
imp 3470 89
imp 1908 3471
imp 3472 89
imp 3473 89
imp 1907 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3447 3488
imp 3432 3489
imp 3417 3490
all 3491
all 3492
all 3493
* 474 148
s 3495
= 190 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 17
= 371 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
= 133 278
imp 3347 2185
all 3511
all 3512
imp 3513 89
imp 3510 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3509 3523
imp 3524 89
imp 3525 89
imp 3494 3526
imp 3527 89
imp 3528 89
imp 3413 3529
imp 3530 89
imp 3531 89
imp 3398 3532
imp 3533 89
= 457 536
imp 3535 89
all 3536
imp 3537 89
+ 2422 1
s 1950
= 3539 3540
imp 3541 89
all 3542
imp 3543 89
= 296 479
imp 3545 89
all 3546
imp 3547 89
+ 2378 1
= 3549 1910
imp 3550 89
all 3551
imp 3552 89
* 1753 1950
s 3554
= 2428 3555
imp 3556 89
all 3557
imp 3558 89
* 1 3555
+ 3560 264
= 1909 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3559 3566
imp 3567 89
imp 3568 2473
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
* 1009 1
= 3577 473
imp 3578 89
all 3579
imp 3580 89
= 190 1948
imp 3582 89
all 3583
imp 3584 89
* 5 1946
s 3586
+ 3587 1
= 3588 485
imp 3589 89
all 3590
imp 3591 89
+ 490 3586
= 148 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3592 3598
imp 3599 89
imp 350 3600
imp 3585 3601
all 3602
all 3603
* 1753 5
s 3605
= 503 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 133
= 17 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
imp 3619 89
imp 3604 3620
imp 3621 89
imp 3622 89
imp 472 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
* 1952 5
+ 17 3632
* 1952 1
+ 51 3634
= 3633 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3631 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3581 3648
= 3577 371
imp 3650 89
all 3651
imp 3652 89
imp 3653 3648
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3576 3657
imp 3553 3658
imp 3548 3659
imp 3544 3660
all 3661
all 3662
all 3663
all 3664
all 3665
all 3666
all 3667
all 3668
imp 1329 3669
imp 3538 3670
imp 3534 3671
imp 3167 3672
imp 3111 3673
all 3674
all 3675
all 3676
all 3677
all 3678
all 3679
all 3680
all 3681
= 457 1009
imp 3683 89
all 3684
imp 3685 89
= 3539 1910
imp 3687 89
all 3688
imp 3689 89
= 3549 2513
imp 3691 89
all 3692
imp 3693 89
* 1753 1909
s 3695
= 2428 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 264
= 2512 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3709 2473
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
* 5 2966
s 3718
+ 3719 1
= 3720 485
imp 3721 89
all 3722
imp 3723 89
+ 490 3718
= 148 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 350 3732
imp 3585 3733
all 3734
all 3735
imp 3736 3620
imp 3737 89
imp 3738 89
imp 472 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 3643
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3581 3752
imp 3653 3752
imp 3754 89
imp 3753 3755
imp 3756 89
imp 3717 3757
imp 3694 3758
imp 3548 3759
imp 3690 3760
all 3761
all 3762
all 3763
all 3764
all 3765
all 3766
all 3767
all 3768
imp 1329 3769
imp 3686 3770
imp 2417 3771
imp 3167 3772
imp 3111 3773
= 190 2863
imp 3775 89
all 3776
imp 3777 89
+ 2868 17
= 479 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3510 2880
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3786 3795
imp 3796 89
imp 3797 89
imp 2861 3798
imp 3799 89
imp 3800 89
imp 2779 3801
imp 3802 89
imp 3803 89
imp 2763 3804
imp 3805 89
= 457 1752
imp 3807 89
all 3808
imp 3809 89
= 3539 2513
imp 3811 89
all 3812
imp 3813 89
= 3549 2330
imp 3815 89
all 3816
imp 3817 89
* 1753 2512
s 3819
= 2428 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 264
= 1762 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
imp 3833 2473
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
v n23
* 5 3842
s 3843
+ 3844 1
= 3845 485
imp 3846 89
all 3847
imp 3848 89
+ 490 3843
= 148 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
imp 350 3857
imp 3585 3858
all 3859
all 3860
imp 3861 3620
imp 3862 89
imp 3863 89
imp 472 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 3643
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3581 3877
imp 3653 3877
imp 3879 89
imp 3878 3880
imp 3881 89
imp 3841 3882
imp 3818 3883
imp 3548 3884
imp 3814 3885
all 3886
all 3887
all 3888
all 3889
all 3890
all 3891
all 3892
all 3893
imp 1329 3894
imp 3810 3895
imp 3806 3896
imp 3167 3897
imp 3111 3898
all 3899
= 190 3540
imp 3901 89
all 3902
imp 3903 89
imp 1761 3601
all 3905
all 3906
imp 3907 1797
imp 3908 89
imp 3909 89
imp 472 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 1837
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 350 3926
imp 3904 3927
all 3928
all 3929
imp 3930 89
imp 1908 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
= 503 2635
imp 3940 89
all 3941
imp 3942 89
+ 2640 133
= 536 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3943 3949
imp 3950 89
= 503 1948
imp 3952 89
all 3953
imp 3954 89
* 308 1752
s 3956
= 190 3957
imp 3958 89
all 3959
imp 3960 89
* 1 3957
+ 3962 17
= 1952 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3961 3968
imp 3969 89
* 1891 1752
s 3971
= 7 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 5
= 1952 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
s 1977
= 190 3986
imp 3987 89
all 3988
imp 3989 89
= 1931 1977
imp 3991 89
all 3992
imp 3993 89
imp 3994 1940
imp 3995 89
imp 3996 89
imp 1930 3997
imp 3998 89
imp 3999 2087
imp 3999 89
imp 4001 2136
imp 4002 89
imp 4000 4003
imp 4004 89
imp 350 4005
imp 3990 4006
all 4007
all 4008
imp 4009 89
imp 1908 4010
imp 4011 89
imp 4012 89
imp 1907 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3985 4027
imp 3970 4028
imp 3955 4029
all 4030
all 4031
all 4032
* 1915 479
s 4034
= 190 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 17
= 536 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
imp 3904 2185
all 4049
all 4050
imp 4051 89
imp 3510 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4048 4061
imp 4062 89
imp 4063 89
imp 4033 4064
imp 4065 89
imp 4066 89
imp 3951 4067
imp 4068 89
imp 4069 89
imp 3939 4070
imp 4071 89
= 457 1952
imp 4073 89
all 4074
imp 4075 89
= 3539 2330
imp 4077 89
all 4078
imp 4079 89
= 3549 2814
imp 4081 89
all 4082
imp 4083 89
* 1753 1762
s 4085
= 2428 4086
imp 4087 89
all 4088
imp 4089 89
* 1 4086
+ 4091 264
= 1970 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4090 4097
imp 4098 89
imp 4099 2473
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
v n24
* 5 4108
s 4109
+ 4110 1
= 4111 485
imp 4112 89
all 4113
imp 4114 89
+ 490 4109
= 148 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4115 4121
imp 4122 89
imp 350 4123
imp 3585 4124
all 4125
all 4126
imp 4127 3620
imp 4128 89
imp 4129 89
imp 472 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 3643
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 3581 4143
imp 3653 4143
imp 4145 89
imp 4144 4146
imp 4147 89
imp 4107 4148
imp 4084 4149
imp 3548 4150
imp 4080 4151
all 4152
all 4153
all 4154
all 4155
all 4156
all 4157
all 4158
all 4159
imp 1329 4160
imp 4076 4161
imp 4072 4162
imp 3167 4163
imp 3111 4164
all 4165
all 4166
imp 1761 3733
all 4168
all 4169
imp 4170 1797
imp 4171 89
imp 4172 89
imp 472 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 1837
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 350 4189
imp 1914 4190
all 4191
all 4192
imp 4193 89
imp 1908 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 1009 3406
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 3404 4207
imp 4208 89
= 503 2001
imp 4210 89
all 4211
imp 4212 89
= 1948 3425
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 3423 4218
imp 4219 89
= 1948 3440
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 3438 4225
imp 4226 89
s 2712
= 190 4228
imp 4229 89
all 4230
imp 4231 89
= 1931 2712
imp 4233 89
all 4234
imp 4235 89
imp 4236 1940
imp 4237 89
imp 4238 89
imp 1930 4239
imp 4240 89
imp 4241 2087
imp 4241 89
imp 4243 2136
imp 4244 89
imp 4242 4245
imp 4246 89
imp 350 4247
imp 4232 4248
all 4249
all 4250
imp 4251 89
imp 1908 4252
imp 4253 89
imp 4254 89
imp 1907 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4227 4269
imp 4220 4270
imp 4213 4271
all 4272
all 4273
all 4274
* 1753 148
s 4276
= 190 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 17
= 1009 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
imp 1914 2185
all 4291
all 4292
imp 4293 89
imp 3510 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4290 4303
imp 4304 89
imp 4305 89
imp 4275 4306
imp 4307 89
imp 4308 89
imp 4209 4309
imp 4310 89
imp 4311 89
imp 4202 4312
imp 4313 89
= 457 1948
imp 4315 89
all 4316
imp 4317 89
= 3539 2814
imp 4319 89
all 4320
imp 4321 89
= 3549 3986
imp 4323 89
all 4324
imp 4325 89
= 1977 3561
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 3559 4331
imp 4332 89
imp 4333 2473
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
v n25
* 5 4342
s 4343
+ 4344 1
= 4345 485
imp 4346 89
all 4347
imp 4348 89
+ 490 4343
= 148 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 350 4357
imp 3585 4358
all 4359
all 4360
imp 4361 3620
imp 4362 89
imp 4363 89
imp 472 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 3643
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 3581 4377
imp 3653 4377
imp 4379 89
imp 4378 4380
imp 4381 89
imp 4341 4382
imp 4326 4383
imp 3548 4384
imp 4322 4385
all 4386
all 4387
all 4388
all 4389
all 4390
all 4391
all 4392
all 4393
imp 1329 4394
imp 4318 4395
imp 4314 4396
imp 3167 4397
imp 3111 4398
all 4399
all 4400
all 4401
imp 1761 3858
all 4403
all 4404
imp 4405 1797
imp 4406 89
imp 4407 89
imp 472 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 1837
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 350 4424
imp 3451 4425
all 4426
all 4427
imp 4428 89
imp 1908 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
= 503 1950
imp 4438 89
all 4439
imp 4440 89
= 190 1947
imp 4442 89
all 4443
imp 4444 89
= 1931 1946
imp 4446 89
all 4447
imp 4448 89
imp 4449 1940
imp 4450 89
imp 4451 89
imp 1930 4452
imp 4453 89
imp 4454 2087
imp 4454 89
imp 4456 2136
imp 4457 89
imp 4455 4458
imp 4459 89
imp 350 4460
imp 4445 4461
all 4462
all 4463
imp 4464 89
imp 1908 4465
imp 4466 89
imp 4467 89
imp 1907 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 3447 4482
imp 3432 4483
imp 4441 4484
all 4485
all 4486
all 4487
* 3343 148
s 4489
= 190 4490
imp 4491 89
all 4492
imp 4493 89
* 1 4490
+ 4495 17
= 371 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 4494 4501
imp 4502 89
imp 3451 2185
all 4504
all 4505
imp 4506 89
imp 3510 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4503 4516
imp 4517 89
imp 4518 89
imp 4488 4519
imp 4520 89
imp 4521 89
imp 3413 4522
imp 4523 89
imp 4524 89
imp 4437 4525
imp 4526 89
= 457 2001
imp 4528 89
all 4529
imp 4530 89
= 3539 3986
imp 4532 89
all 4533
imp 4534 89
= 3549 4228
imp 4536 89
all 4537
imp 4538 89
v n26
* 5 4540
s 4541
+ 4542 1
= 4543 485
imp 4544 89
all 4545
imp 4546 89
+ 490 4541
= 148 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 350 4555
imp 3585 4556
all 4557
all 4558
imp 4559 3620
imp 4560 89
imp 4561 89
imp 472 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 3643
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 3581 4575
imp 3653 4575
imp 4577 89
imp 4576 4578
imp 4579 89
imp 3576 4580
imp 4539 4581
imp 3548 4582
imp 4535 4583
all 4584
all 4585
all 4586
all 4587
all 4588
all 4589
all 4590
all 4591
imp 1329 4592
imp 4531 4593
imp 4527 4594
imp 3167 4595
imp 3111 4596
all 4597
all 4598
all 4599
all 4600
imp 1761 4124
all 4602
all 4603
imp 4604 1797
imp 4605 89
imp 4606 89
imp 472 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 1837
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 350 4623
imp 2334 4624
all 4625
all 4626
imp 4627 89
imp 1908 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
s 2966
= 190 4637
imp 4638 89
all 4639
imp 4640 89
= 1931 2966
imp 4642 89
all 4643
imp 4644 89
imp 4645 1940
imp 4646 89
imp 4647 89
imp 1930 4648
imp 4649 89
imp 4650 2087
imp 4650 89
imp 4652 2136
imp 4653 89
imp 4651 4654
imp 4655 89
imp 350 4656
imp 4641 4657
all 4658
all 4659
imp 4660 89
imp 1908 4661
imp 4662 89
imp 4663 89
imp 1907 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 3447 4678
imp 3432 4679
imp 3417 4680
all 4681
all 4682
all 4683
imp 2334 2185
all 4685
all 4686
imp 4687 89
imp 3510 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 3509 4697
imp 4698 89
imp 4699 89
imp 4684 4700
imp 4701 89
imp 4702 89
imp 3413 4703
imp 4704 89
imp 4705 89
imp 4636 4706
imp 4707 89
= 457 1950
imp 4709 89
all 4710
imp 4711 89
= 3549 1947
imp 4713 89
all 4714
imp 4715 89
v n27
* 5 4717
s 4718
+ 4719 1
= 4720 485
imp 4721 89
all 4722
imp 4723 89
+ 490 4718
= 148 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
imp 350 4732
imp 3585 4733
all 4734
all 4735
imp 4736 3620
imp 4737 89
imp 4738 89
imp 472 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 3643
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 3581 4752
imp 3653 4752
imp 4754 89
imp 4753 4755
imp 4756 89
imp 3576 4757
imp 4716 4758
imp 3548 4759
imp 3544 4760
all 4761
all 4762
all 4763
all 4764
all 4765
all 4766
all 4767
all 4768
imp 1329 4769
imp 4712 4770
imp 4708 4771
imp 3167 4772
imp 3111 4773
all 4774
all 4775
all 4776
all 4777
all 4778
imp 1761 4358
all 4780
all 4781
imp 4782 1797
imp 4783 89
imp 4784 89
imp 472 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 1837
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 350 4801
imp 3347 4802
all 4803
all 4804
imp 4805 89
imp 1908 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 3532
imp 4815 89
= 457 1909
imp 4817 89
all 4818
imp 4819 89
v n28
* 5 4821
s 4822
+ 4823 1
= 4824 485
imp 4825 89
all 4826
imp 4827 89
+ 490 4822
= 148 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 350 4836
imp 3585 4837
all 4838
all 4839
imp 4840 3620
imp 4841 89
imp 4842 89
imp 472 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 3643
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 3581 4856
imp 3653 4856
imp 4858 89
imp 4857 4859
imp 4860 89
imp 3576 4861
imp 3553 4862
imp 3548 4863
imp 3544 4864
all 4865
all 4866
all 4867
all 4868
all 4869
all 4870
all 4871
all 4872
imp 1329 4873
imp 4820 4874
imp 4816 4875
imp 3167 4876
imp 3111 4877
all 4878
all 4879
all 4880
all 4881
all 4882
all 4883
hyp
spec 3681 479 4885
spec 4884 473 4886
spec 4779 371 4887
spec 4601 148 4888
spec 4402 133 4889
spec 4167 17 4890
spec 3900 5 4891
spec 3774 1 4892
mp 3111 4893 4885
mp 3167 4894 4885
gen 4895
gen 4896
gen 4897
gen 4898
gen 4899
gen 4900
gen 4901
gen 4902
intro 4903
intro 4904
intro 4905
s 2422
+ 4907 1
= 4908 3540
imp 4909 89
all 4910
imp 4911 89
s 1753
* 4913 1950
s 4914
= 2428 4915
imp 4916 89
all 4917
imp 4918 89
* 1 4915
+ 4920 264
= 1909 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
imp 4928 2473
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 3657
imp 3553 4937
imp 3548 4938
imp 4912 4939
all 4940
all 4941
all 4942
all 4943
all 4944
all 4945
all 4946
imp 3668 4947
all 4948
= 296 2002
imp 4950 89
all 4951
imp 4952 89
= 3549 3540
imp 4954 89
all 4955
imp 4956 89
* 51 2001
s 4958
= 2428 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 264
= 1950 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 2473
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
* 536 1
= 4981 473
imp 4982 89
all 4983
imp 4984 89
imp 3585 2728
all 4986
all 4987
imp 4988 3620
imp 4989 89
imp 4990 89
imp 472 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
* 1752 5
+ 17 5000
* 1752 1
+ 51 5002
= 5001 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 4999 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 4985 5016
= 4981 371
imp 5018 89
all 5019
imp 5020 89
imp 5021 5016
imp 5022 89
imp 5017 5023
imp 5024 89
imp 4980 5025
imp 4957 5026
imp 3548 5027
imp 4953 5028
all 5029
all 5030
all 5031
all 5032
all 5033
all 5034
all 5035
ind 3668
= 190 2001
imp 5038 89
all 5039
imp 5040 89
imp 5041 3601
all 5042
all 5043
* 3343 5
s 5045
= 370 5046
imp 5047 89
all 5048
imp 5049 89
* 1 5046
+ 5051 148
= 17 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5050 5057
imp 5058 89
imp 5059 89
imp 5044 5060
imp 5061 89
imp 5062 89
imp 472 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
+ 148 276
* 5072 5072
+ 5073 148
+ 371 5074
* 5075 5075
+ 5076 371
+ 473 5077
* 5078 5078
+ 5079 473
+ 479 5080
* 5081 5081
+ 5082 479
+ 536 1823
* 5084 5084
+ 5085 536
+ 51 5086
* 5087 5087
+ 5088 51
+ 1 5089
* 5090 5090
+ 5091 1
= 5083 5092
imp 5093 89
imp 1817 5094
imp 5095 89
imp 5096 89
imp 5071 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
= 1952 278
imp 2818 4802
all 5106
all 5107
imp 5108 89
imp 5105 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
+ 1753 1
* 51 1952
s 5119
= 5118 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 1752
= 1948 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
= 503 2512
imp 5134 89
all 5135
imp 5136 89
* 308 1950
s 5138
= 190 5139
imp 5140 89
all 5141
imp 5142 89
* 1 5139
+ 5144 17
= 1909 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5143 5150
imp 5151 89
* 1891 1950
s 5153
= 7 5154
imp 5155 89
all 5156
imp 5157 89
* 1 5154
+ 5159 5
= 1909 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5158 5165
imp 5166 89
s 3842
= 190 5168
imp 5169 89
all 5170
imp 5171 89
= 1931 3842
imp 5173 89
all 5174
imp 5175 89
imp 5176 1940
imp 5177 89
imp 5178 89
imp 1930 5179
imp 5180 89
imp 5181 2087
imp 5181 89
imp 5183 2136
imp 5184 89
imp 5182 5185
imp 5186 89
imp 350 5187
imp 5172 5188
all 5189
all 5190
imp 5191 89
imp 1908 5192
imp 5193 89
imp 5194 89
imp 1907 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5167 5209
imp 5152 5210
imp 5137 5211
all 5212
all 5213
all 5214
+ 1915 1
* 2002 1952
s 5217
= 5216 5218
imp 5219 89
all 5220
imp 5221 89
* 1 5218
+ 5223 1009
= 1948 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5222 5229
imp 5230 89
= 1752 278
imp 2818 2185
all 5233
all 5234
imp 5235 89
imp 5232 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5231 5245
imp 5246 89
imp 5247 89
imp 5215 5248
imp 5249 89
imp 5250 89
imp 5133 5251
imp 5252 89
imp 5253 89
imp 5117 5254
imp 5255 89
= 1948 278
imp 1761 4556
all 5258
all 5259
imp 5260 1797
imp 5261 89
imp 5262 89
imp 472 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 1837
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 350 5279
imp 3990 5280
all 5281
all 5282
imp 5283 89
imp 5257 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
+ 3343 1
* 51 1948
s 5294
= 5293 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 1952
= 2001 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
= 503 1762
imp 5309 89
all 5310
imp 5311 89
* 308 1909
s 5313
= 190 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 17
= 2512 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
* 1891 1909
s 5328
= 7 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 5
= 2512 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
s 4108
= 190 5343
imp 5344 89
all 5345
imp 5346 89
= 1931 4108
imp 5348 89
all 5349
imp 5350 89
imp 5351 1940
imp 5352 89
imp 5353 89
imp 1930 5354
imp 5355 89
imp 5356 2087
imp 5356 89
imp 5358 2136
imp 5359 89
imp 5357 5360
imp 5361 89
imp 350 5362
imp 5347 5363
all 5364
all 5365
imp 5366 89
imp 1908 5367
imp 5368 89
imp 5369 89
imp 1907 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5342 5384
imp 5327 5385
imp 5312 5386
all 5387
all 5388
all 5389
* 3540 1948
s 5391
= 5118 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 1752
= 2001 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 3990 2185
all 5406
all 5407
imp 5408 89
imp 5105 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5405 5418
imp 5419 89
imp 5420 89
imp 5390 5421
imp 5422 89
imp 5423 89
imp 5308 5424
imp 5425 89
imp 5426 89
imp 5292 5427
imp 5428 89
* 51 1950
s 5430
= 2428 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 264
= 1909 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 3620
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
= 190 1950
imp 5453 89
all 5454
imp 5455 89
imp 5456 3733
all 5457
all 5458
* 2225 5
s 5460
= 370 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 148
= 17 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 89
imp 5459 5475
imp 5476 89
imp 5477 89
imp 472 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
+ 1009 1823
* 5487 5487
+ 5488 1009
+ 51 5489
* 5490 5490
+ 5491 51
+ 1 5492
* 5493 5493
+ 5494 1
= 17 5495
imp 5496 89
imp 1817 5497
imp 5498 89
imp 5499 89
imp 5486 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5452 5508
imp 3690 5509
imp 5429 5510
imp 3167 5511
imp 3111 5512
= 2001 278
imp 1761 4733
all 5515
all 5516
imp 5517 1797
imp 5518 89
imp 5519 89
imp 472 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 1837
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 350 5536
imp 4232 5537
all 5538
all 5539
imp 5540 89
imp 5514 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
+ 2225 1
= 5550 4959
imp 5551 89
all 5552
imp 5553 89
+ 4964 1948
= 1950 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5554 5560
imp 5561 89
= 503 1970
imp 5563 89
all 5564
imp 5565 89
* 308 2512
s 5567
= 190 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 17
= 1762 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
* 1891 2512
s 5582
= 7 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 5
= 1762 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
s 4342
= 190 5597
imp 5598 89
all 5599
imp 5600 89
= 1931 4342
imp 5602 89
all 5603
imp 5604 89
imp 5605 1940
imp 5606 89
imp 5607 89
imp 1930 5608
imp 5609 89
imp 5610 2087
imp 5610 89
imp 5612 2136
imp 5613 89
imp 5611 5614
imp 5615 89
imp 350 5616
imp 5601 5617
all 5618
all 5619
imp 5620 89
imp 1908 5621
imp 5622 89
imp 5623 89
imp 1907 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5596 5638
imp 5581 5639
imp 5566 5640
all 5641
all 5642
all 5643
* 1910 2001
s 5645
= 5293 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 1952
= 1950 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
imp 4232 2185
all 5660
all 5661
imp 5662 89
imp 5257 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5659 5672
imp 5673 89
imp 5674 89
imp 5644 5675
imp 5676 89
imp 5677 89
imp 5562 5678
imp 5679 89
imp 5680 89
imp 5549 5681
imp 5682 89
* 51 1909
s 5684
= 2428 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 264
= 2512 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 5698 679
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 4424
imp 3451 5707
imp 5683 5708
imp 3167 5709
imp 3111 5710
all 5711
= 1950 278
imp 1761 4837
all 5714
all 5715
imp 5716 1797
imp 5717 89
imp 5718 89
imp 472 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 1837
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 350 5735
imp 4445 5736
all 5737
all 5738
imp 5739 89
imp 5713 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
+ 2002 1
= 5749 5431
imp 5750 89
all 5751
imp 5752 89
+ 5436 2001
= 1909 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5753 5759
imp 5760 89
= 503 1977
imp 5762 89
all 5763
imp 5764 89
* 308 1762
s 5766
= 190 5767
imp 5768 89
all 5769
imp 5770 89
* 1 5767
+ 5772 17
= 1970 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5771 5778
imp 5779 89
* 1891 1762
s 5781
= 7 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 5
= 1970 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
s 4540
= 190 5796
imp 5797 89
all 5798
imp 5799 89
= 1931 4540
imp 5801 89
all 5802
imp 5803 89
imp 5804 1940
imp 5805 89
imp 5806 89
imp 1930 5807
imp 5808 89
imp 5809 2087
imp 5809 89
imp 5811 2136
imp 5812 89
imp 5810 5813
imp 5814 89
imp 350 5815
imp 5800 5816
all 5817
all 5818
imp 5819 89
imp 1908 5820
imp 5821 89
imp 5822 89
imp 1907 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5795 5837
imp 5780 5838
imp 5765 5839
all 5840
all 5841
all 5842
* 2513 1950
s 5844
= 503 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 133
= 1909 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
imp 4445 2185
all 5859
all 5860
imp 5861 89
imp 1908 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5858 5871
imp 5872 89
imp 5873 89
imp 5843 5874
imp 5875 89
imp 5876 89
imp 5761 5877
imp 5878 89
imp 5879 89
imp 5748 5880
imp 5881 89
* 51 2512
s 5883
= 2428 5884
imp 5885 89
all 5886
imp 5887 89
* 1 5884
+ 5889 264
= 1762 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5888 5895
imp 5896 89
imp 5897 679
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 4623
imp 2334 5906
imp 5882 5907
imp 3167 5908
imp 3111 5909
all 5910
all 5911
v n29
* 5 5913
s 5914
+ 5915 1
= 5916 485
imp 5917 89
all 5918
imp 5919 89
+ 490 5914
= 148 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5920 5926
imp 5927 89
imp 350 5928
imp 1761 5929
all 5930
all 5931
imp 5932 1797
imp 5933 89
imp 5934 89
imp 472 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 1837
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 350 5951
imp 4641 5952
all 5953
all 5954
imp 5955 89
imp 2184 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
= 370 5685
imp 5965 89
all 5966
imp 5967 89
+ 5690 148
= 2512 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5968 5974
imp 5975 89
= 503 2712
imp 5977 89
all 5978
imp 5979 89
* 308 1970
s 5981
= 190 5982
imp 5983 89
all 5984
imp 5985 89
* 1 5982
+ 5987 17
= 1977 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5986 5993
imp 5994 89
* 1891 1970
s 5996
= 7 5997
imp 5998 89
all 5999
imp 6000 89
* 1 5997
+ 6002 5
= 1977 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
s 4717
= 190 6011
imp 6012 89
all 6013
imp 6014 89
= 1931 4717
imp 6016 89
all 6017
imp 6018 89
imp 6019 1940
imp 6020 89
imp 6021 89
imp 1930 6022
imp 6023 89
imp 6024 2087
imp 6024 89
imp 6026 2136
imp 6027 89
imp 6025 6028
imp 6029 89
imp 350 6030
imp 6015 6031
all 6032
all 6033
imp 6034 89
imp 1908 6035
imp 6036 89
imp 6037 89
imp 1907 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6010 6052
imp 5995 6053
imp 5980 6054
all 6055
all 6056
all 6057
* 2330 1909
s 6059
= 503 6060
imp 6061 89
all 6062
imp 6063 89
* 1 6060
+ 6065 133
= 2512 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6064 6071
imp 6072 89
imp 4641 2185
all 6074
all 6075
imp 6076 89
imp 1908 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6073 6086
imp 6087 89
imp 6088 89
imp 6058 6089
imp 6090 89
imp 6091 89
imp 5976 6092
imp 6093 89
imp 6094 89
imp 5964 6095
imp 6096 89
* 51 1762
s 6098
= 2428 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 264
= 1970 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
imp 6112 679
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 4801
imp 2818 6121
imp 6097 6122
imp 3167 6123
imp 3111 6124
all 6125
all 6126
all 6127
v n30
* 5 6129
s 6130
+ 6131 1
= 6132 485
imp 6133 89
all 6134
imp 6135 89
+ 490 6130
= 148 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 350 6144
imp 1761 6145
all 6146
all 6147
imp 6148 1797
imp 6149 89
imp 6150 89
imp 472 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 1837
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 350 6167
imp 5172 6168
all 6169
all 6170
imp 6171 89
imp 2184 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
= 1762 2288
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 2286 6185
imp 6186 89
= 503 1946
imp 6188 89
all 6189
imp 6190 89
= 2712 2307
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 2305 6196
imp 6197 89
= 2712 2322
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 2320 6203
imp 6204 89
s 4821
= 190 6206
imp 6207 89
all 6208
imp 6209 89
= 1931 4821
imp 6211 89
all 6212
imp 6213 89
imp 6214 1940
imp 6215 89
imp 6216 89
imp 1930 6217
imp 6218 89
imp 6219 2087
imp 6219 89
imp 6221 2136
imp 6222 89
imp 6220 6223
imp 6224 89
imp 350 6225
imp 6210 6226
all 6227
all 6228
imp 6229 89
imp 1908 6230
imp 6231 89
imp 6232 89
imp 1907 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6205 6247
imp 6198 6248
imp 6191 6249
all 6250
all 6251
all 6252
* 2814 371
s 6254
= 503 6255
imp 6256 89
all 6257
imp 6258 89
* 1 6255
+ 6260 133
= 1762 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6259 6266
imp 6267 89
imp 5172 2185
all 6269
all 6270
imp 6271 89
imp 1908 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6268 6281
imp 6282 89
imp 6283 89
imp 6253 6284
imp 6285 89
imp 6286 89
imp 6187 6287
imp 6288 89
imp 6289 89
imp 6180 6290
imp 6291 89
= 1977 2641
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 2639 6297
imp 6298 89
imp 6299 679
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 5279
imp 3990 6308
imp 6292 6309
imp 3167 6310
imp 3111 6311
all 6312
all 6313
all 6314
all 6315
v n31
* 5 6317
s 6318
+ 6319 1
= 6320 485
imp 6321 89
all 6322
imp 6323 89
+ 490 6318
= 148 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
imp 350 6332
imp 1761 6333
all 6334
all 6335
imp 6336 1797
imp 6337 89
imp 6338 89
imp 472 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 1837
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 350 6355
imp 5347 6356
all 6357
all 6358
imp 6359 89
imp 2184 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
= 503 2966
imp 6369 89
all 6370
imp 6371 89
s 5913
= 190 6373
imp 6374 89
all 6375
imp 6376 89
= 1931 5913
imp 6378 89
all 6379
imp 6380 89
imp 6381 1940
imp 6382 89
imp 6383 89
imp 1930 6384
imp 6385 89
imp 6386 2087
imp 6386 89
imp 6388 2136
imp 6389 89
imp 6387 6390
imp 6391 89
imp 350 6392
imp 6377 6393
all 6394
all 6395
imp 6396 89
imp 1908 6397
imp 6398 89
imp 6399 89
imp 1907 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 2329 6414
imp 2314 6415
imp 6372 6416
all 6417
all 6418
all 6419
* 3986 371
s 6421
= 503 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 133
= 473 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
imp 5347 2185
all 6436
all 6437
imp 6438 89
imp 1908 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6435 6448
imp 6449 89
imp 6450 89
imp 6420 6451
imp 6452 89
imp 6453 89
imp 2295 6454
imp 6455 89
imp 6456 89
imp 6368 6457
imp 6458 89
imp 2656 5536
imp 4232 6460
imp 6459 6461
imp 3167 6462
imp 3111 6463
all 6464
all 6465
all 6466
all 6467
all 6468
v n32
* 5 6470
s 6471
+ 6472 1
= 6473 485
imp 6474 89
all 6475
imp 6476 89
+ 490 6471
= 148 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 350 6485
imp 1761 6486
all 6487
all 6488
imp 6489 1797
imp 6490 89
imp 6491 89
imp 472 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 1837
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 350 6508
imp 5601 6509
all 6510
all 6511
imp 6512 89
imp 2184 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
s 6129
= 190 6522
imp 6523 89
all 6524
imp 6525 89
= 1931 6129
imp 6527 89
all 6528
imp 6529 89
imp 6530 1940
imp 6531 89
imp 6532 89
imp 1930 6533
imp 6534 89
imp 6535 2087
imp 6535 89
imp 6537 2136
imp 6538 89
imp 6536 6539
imp 6540 89
imp 350 6541
imp 6526 6542
all 6543
all 6544
imp 6545 89
imp 1908 6546
imp 6547 89
imp 6548 89
imp 1907 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 2329 6563
imp 2314 6564
imp 2299 6565
all 6566
all 6567
all 6568
imp 5601 2185
all 6570
all 6571
imp 6572 89
imp 1908 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 2393 6582
imp 6583 89
imp 6584 89
imp 6569 6585
imp 6586 89
imp 6587 89
imp 2295 6588
imp 6589 89
imp 6590 89
imp 6521 6591
imp 6592 89
imp 2656 5735
imp 4445 6594
imp 6593 6595
imp 3167 6596
imp 3111 6597
all 6598
all 6599
all 6600
all 6601
all 6602
all 6603
v n33
* 5 6605
s 6606
+ 6607 1
= 6608 485
imp 6609 89
all 6610
imp 6611 89
+ 490 6606
= 148 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6612 6618
imp 6619 89
imp 350 6620
imp 1761 6621
all 6622
all 6623
imp 6624 1797
imp 6625 89
imp 6626 89
imp 472 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 1837
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 350 6643
imp 2229 6644
all 6645
all 6646
imp 6647 89
imp 2184 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 2415
imp 6657 89
imp 2656 5951
imp 2633 6659
imp 6658 6660
imp 3167 6661
imp 3111 6662
all 6663
all 6664
all 6665
all 6666
all 6667
all 6668
all 6669
spec 3177 1950 4885
spec 6670 2001 6671
spec 6604 1948 6672
spec 6469 1952 6673
spec 6316 1752 6674
spec 6128 1009 6675
spec 5912 536 6676
spec 5712 473 6677
spec 5513 2114 6678
mp 3111 6679 4885
mp 3167 6680 4885
mp 5256 6681 4885
mp 4957 6682 4885
mp 4980 6683 4885
= 3577 479
imp 6685 89
all 6686
imp 6687 89
= 503 5046
imp 6689 89
all 6690
imp 6691 89
+ 5051 133
= 17 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6692 6698
imp 6699 89
imp 6700 89
imp 5044 6701
imp 6702 89
imp 6703 89
imp 472 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 3643
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6688 6717
imp 3581 6717
imp 6719 89
imp 6718 6720
imp 6721 89
= 5002 536
imp 6723 89
all 6724
imp 6725 89
= 503 5461
imp 6727 89
all 6728
imp 6729 89
+ 5466 133
= 17 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 89
imp 5459 6739
imp 6740 89
imp 6741 89
imp 472 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
* 1948 5
+ 17 6751
* 1948 1
+ 51 6753
= 6752 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6750 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6726 6767
= 5002 479
imp 6769 89
all 6770
imp 6771 89
imp 6772 6767
imp 6773 89
imp 6768 6774
imp 6775 89
= 479 1
= 473 51
= 371 536
= 148 0
= 133 51
imp 6781 1653
imp 6782 89
imp 6783 89
imp 6780 6784
imp 6785 89
imp 6786 89
imp 6779 6787
imp 6788 89
imp 6789 89
imp 6778 6790
imp 6791 89
imp 6792 89
imp 6777 6793
imp 6794 89
= 5002 5
imp 6796 89
all 6797
imp 6798 89
imp 6799 6767
imp 6767 6799
imp 6801 89
imp 6800 6802
= 3114 5046
imp 6804 89
all 6805
imp 6806 89
+ 5051 3112
= 17 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 6815 89
imp 5044 6816
imp 6817 89
imp 6818 89
imp 472 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
= 3114 5461
imp 6828 89
all 6829
imp 6830 89
+ 5466 3112
= 17 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 6831 6837
imp 6838 89
imp 6839 89
imp 5459 6840
imp 6841 89
imp 6842 89
imp 472 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
= 3634 5
imp 6852 89
all 6853
imp 6854 89
= 190 1909
imp 6856 89
all 6857
imp 6858 89
imp 6859 3858
all 6860
all 6861
* 2002 5
s 6863
= 503 6864
imp 6865 89
all 6866
imp 6867 89
* 1 6864
+ 6869 133
= 17 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6868 6875
imp 6876 89
imp 6877 89
imp 6862 6878
imp 6879 89
imp 6880 89
imp 472 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
* 2001 5
+ 17 6890
* 2001 1
+ 51 6892
= 6891 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6889 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6855 6906
imp 6906 6855
imp 6908 89
imp 6907 6909
imp 6910 89
imp 6851 6911
imp 3167 6912
imp 3111 6913
imp 661 3858
all 6915
all 6916
imp 6917 3127
imp 6918 89
imp 6919 89
imp 472 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
= 6753 5
imp 6929 89
all 6930
imp 6931 89
imp 535 4124
all 6933
all 6934
imp 6935 571
imp 6936 89
imp 6937 89
imp 472 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
* 1950 5
+ 17 6947
* 1950 1
+ 51 6949
= 6948 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6946 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6932 6963
imp 6963 6932
imp 6965 89
imp 6964 6966
imp 6967 89
imp 6928 6968
imp 3167 6969
imp 3111 6970
all 6971
= 6892 5
imp 6973 89
all 6974
imp 6975 89
* 1909 5
+ 17 6977
* 1909 1
+ 51 6979
= 6978 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 582 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6976 6993
imp 6993 6976
imp 6995 89
imp 6994 6996
imp 6997 89
imp 3138 6998
imp 3167 6999
imp 3111 7000
all 7001
all 7002
spec 3183 1009 4885
spec 7003 2512 7004
spec 6972 536 7005
spec 6914 1 7006
mp 3111 7007 4885
mp 3167 7008 4885
+ 1 51
+ 5 51
= 1 7011
spec 15 1 4885
spec 14 51 7013
refl 7010
law 7015
subst 7012 7010 296 7014 7016
+ 51 5
= 1 7018
mp 1809 4885 4885
intro 7020
intro 7021
mp 1816 4885 7022
intro 7023
dne 7024
+ 1762 1
= 7026 17
imp 7027 89
all 7028
imp 7029 89
= 296 1762
imp 7031 89
all 7032
imp 7033 89
= 296 1970
imp 7035 89
all 7036
imp 7037 89
+ 1970 1
= 7039 5
imp 7040 89
all 7041
imp 7042 89
imp 7043 300
imp 7038 7044
imp 129 300
imp 649 7046
all 7047
spec 146 51 4885
spec 7048 2512 7049
spec 7045 5 7050
= 457 1762
imp 7052 89
all 7053
imp 7054 89
= 296 456
imp 7056 89
all 7057
imp 7058 89
imp 1321 300
imp 7059 7060
spec 7048 456 7049
spec 7061 2512 7062
spec 123 51 4885
mp 7059 7063 7064
mp 7055 7065 4885
mp 7034 7051 7066
= 296 1009
imp 7068 89
all 7069
imp 7070 89
= 296 1752
imp 7072 89
all 7073
imp 7074 89
imp 6750 7043
imp 7075 7076
imp 7038 7077
= 296 1977
imp 7079 89
all 7080
imp 7081 89
imp 6917 679
imp 7083 89
imp 7084 89
imp 472 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
+ 1977 1
= 7094 5
imp 7095 89
all 7096
imp 7097 89
imp 7093 7098
imp 649 7099
imp 7082 7100
all 7101
spec 3189 2512 4885
spec 7102 536 7103
spec 7078 5 7104
mp 7034 7105 7066
mp 7071 7106 4885
mp 5071 7107 4885
mp 7030 7067 7108
mp 649 7025 7109
refl 296
law 7111
subst 7019 296 5 7110 7112
subst 287 296 7010 7017 7113
subst 6750 5 7010 7114 4885
mp 6827 7009 7115
mp 6800 4885 4885
intro 7117
intro 7118
mp 6803 7116 7119
intro 7120
dne 7121
subst 6855 479 1 4885 4885
mp 6799 7122 7123
intro 7124
mp 6768 4885 7125
= 5002 51
imp 7127 89
all 7128
imp 7129 89
= 59 1952
imp 7131 89
all 7132
imp 7133 89
= 1 1752
imp 1322 7135
imp 7134 7136
all 7137
imp 7138 89
imp 3810 7139
imp 7140 89
spec 1331 1009 4885
mp 7141 7142 4885
subst 6855 473 51 4885 4885
mp 7130 7143 7144
intro 7145
dne 7146
intro 7147
mp 6773 7126 7148
intro 7149
intro 7150
mp 1362 4885 4885
intro 7152
intro 7153
mp 6782 4885 7154
intro 7155
dne 7156
mp 1362 7151 7157
intro 7158
mp 6781 4885 4885
intro 7160
intro 7161
mp 6782 4885 7162
intro 7163
dne 7164
mp 6781 7159 7165
intro 7166
mp 6783 4885 4885
intro 7168
intro 7169
mp 6785 4885 7170
intro 7171
dne 7172
mp 6783 7167 7173
intro 7174
mp 6780 4885 4885
intro 7176
intro 7177
mp 6785 4885 7178
intro 7179
dne 7180
mp 6780 7175 7181
intro 7182
mp 6786 4885 4885
intro 7184
intro 7185
mp 6788 4885 7186
intro 7187
dne 7188
mp 6786 7183 7189
intro 7190
mp 6779 4885 4885
intro 7192
intro 7193
mp 6788 4885 7194
intro 7195
dne 7196
mp 6779 7191 7197
intro 7198
mp 6789 4885 4885
intro 7200
intro 7201
mp 6791 4885 7202
intro 7203
dne 7204
mp 6789 7199 7205
intro 7206
mp 6778 4885 4885
intro 7208
intro 7209
mp 6791 4885 7210
intro 7211
dne 7212
mp 6778 7207 7213
intro 7214
mp 6792 4885 4885
intro 7216
intro 7217
mp 6794 4885 7218
intro 7219
dne 7220
mp 6792 7215 7221
intro 7222
mp 6777 4885 4885
intro 7224
intro 7225
mp 6794 4885 7226
intro 7227
dne 7228
mp 6777 7223 7229
intro 7230
= 5080 5089
imp 7232 89
imp 6777 7233
imp 7234 89
= 5077 5086
imp 7236 89
imp 6778 7237
imp 7238 89
= 5074 1823
imp 7240 89
imp 6779 7241
imp 7242 89
= 276 1820
imp 7244 89
imp 6780 7245
imp 7246 89
mp 1362 7160 4885
intro 7248
intro 7249
mp 1362 7250 7157
intro 7251
mp 6781 7252 7165
intro 7253
* 296 296
+ 7255 51
= 260 7256
= 148 51
= 133 1
imp 7259 89
imp 7258 7260
imp 7261 89
imp 7257 7262
* 3241 3241
+ 7264 371
= 7265 278
= 371 5
= 148 1
imp 7268 89
imp 7267 7269
imp 7270 89
imp 7266 7271
all 7272
+ 473 17
* 7274 7274
+ 7275 473
= 7276 278
= 473 5
imp 7278 288
imp 7279 89
imp 7277 7280
all 7281
all 7282
spec 294 133 4885
spec 7283 17 7284
spec 7273 51 7285
spec 7263 0 7286
mp 7244 7287 4885
mp 6783 7254 7288
mp 6783 7176 7289
intro 7290
intro 7291
mp 7244 4885 4885
intro 7293
intro 7294
mp 7246 4885 7295
intro 7296
dne 7297
mp 7244 7292 7298
intro 7299
mp 7246 4885 7178
intro 7301
dne 7302
mp 6780 7300 7303
intro 7304
* 2 2
+ 7306 0
= 2446 7307
= 371 0
= 260 1
imp 7310 89
imp 7309 7311
imp 7312 89
imp 7308 7313
+ 473 7265
* 7315 7315
+ 7316 473
= 7317 278
= 7265 1
imp 7319 89
imp 7278 7320
imp 7321 89
imp 7318 7322
all 7323
+ 479 17
* 7325 7325
+ 7326 479
= 7327 278
imp 2595 288
imp 7329 89
imp 7328 7330
all 7331
all 7332
spec 294 148 4885
spec 7333 276 7334
spec 7324 0 7335
spec 7314 1820 7336
mp 7240 7337 4885
mp 7247 7305 7338
mp 6786 7192 7339
intro 7340
intro 7341
mp 7240 4885 4885
intro 7343
intro 7344
mp 7242 4885 7345
intro 7346
dne 7347
mp 7240 7342 7348
intro 7349
mp 7242 4885 7194
intro 7351
dne 7352
mp 6779 7350 7353
intro 7354
+ 1009 1
* 7356 7356
+ 7357 1009
= 2449 7358
= 473 1009
= 2446 1
imp 7361 89
imp 7360 7362
imp 7363 89
imp 7359 7364
+ 479 7317
* 7366 7366
+ 7367 479
= 7368 278
= 7317 1
imp 7370 89
imp 2595 7371
imp 7372 89
imp 7369 7373
all 7374
+ 536 17
* 7376 7376
+ 7377 536
= 7378 278
= 536 5
imp 7380 288
imp 7381 89
imp 7379 7382
all 7383
all 7384
spec 294 371 4885
spec 7385 5074 7386
spec 7375 536 7387
spec 7365 1823 7388
mp 7236 7389 4885
mp 7243 7355 7390
mp 6789 7208 7391
intro 7392
intro 7393
mp 7236 4885 4885
intro 7395
intro 7396
mp 7238 4885 7397
intro 7398
dne 7399
mp 7236 7394 7400
intro 7401
mp 7238 4885 7210
intro 7403
dne 7404
mp 6778 7402 7405
intro 7406
= 2452 7256
= 479 51
= 2449 1
imp 7410 89
imp 7409 7411
imp 7412 89
imp 7408 7413
+ 536 7368
* 7415 7415
+ 7416 536
= 7417 278
= 7368 1
imp 7419 89
imp 7380 7420
imp 7421 89
imp 7418 7422
all 7423
* 2020 2020
+ 7425 1009
= 7426 278
= 1009 5
imp 7428 288
imp 7429 89
imp 7427 7430
all 7431
all 7432
spec 294 473 4885
spec 7433 5077 7434
spec 7424 51 7435
spec 7414 5086 7436
mp 7232 7437 4885
mp 7239 7407 7438
mp 6792 7224 7439
intro 7440
intro 7441
mp 7232 4885 4885
intro 7443
intro 7444
mp 7234 4885 7445
intro 7446
dne 7447
mp 7232 7442 7448
intro 7449
mp 7234 4885 7226
intro 7451
dne 7452
mp 6777 7450 7453
intro 7454
= 2455 278
= 2452 1
imp 7457 89
imp 7380 7458
imp 7459 89
imp 7456 7460
+ 1009 7417
* 7462 7462
+ 7463 1009
= 7464 278
= 7417 1
imp 7466 89
imp 7428 7467
imp 7468 89
imp 7465 7469
all 7470
+ 1752 17
* 7472 7472
+ 7473 1752
= 7474 278
= 1752 5
imp 7476 288
imp 7477 89
imp 7475 7478
all 7479
all 7480
spec 294 479 4885
spec 7481 5080 7482
spec 7471 1 7483
spec 7461 5089 7484
mp 5093 7485 4885
mp 7235 7455 7486
mp 6795 7231 7487
intro 7488
mp 5093 4885 4885
intro 7490
intro 7491
mp 5095 4885 7492
intro 7493
dne 7494
mp 5093 7489 7495
intro 7496
mp 1817 4885 4885
intro 7498
intro 7499
mp 5095 4885 7500
intro 7501
dne 7502
mp 1817 7497 7503
intro 7504
mp 5096 4885 4885
intro 7506
intro 7507
mp 5098 4885 7508
intro 7509
dne 7510
mp 5096 7505 7511
intro 7512
mp 5071 4885 4885
intro 7514
intro 7515
mp 5098 4885 7516
intro 7517
dne 7518
mp 5071 7513 7519
intro 7520
mp 5099 7521 4885
mp 6776 4885 7522
intro 7523
gen 7524
mp 5101 4885 7525
intro 7526
dne 7527
mp 6722 4885 7528
intro 7529
gen 7530
mp 5104 6684 7531
intro 7532
dne 7533
intro 7534
intro 7535
intro 7536
intro 7537
gen 7538
gen 7539
gen 7540
gen 7541
gen 7542
gen 7543
gen 7544
mp 5036 5037 7545
= 457 2422
imp 7547 89
all 7548
imp 7549 89
= 59 1915
imp 7551 89
all 7552
imp 7553 89
= 1 2422
imp 1322 7555
imp 7554 7556
all 7557
imp 7558 89
imp 7550 7559
imp 7560 89
* 2422 1
= 7562 1909
imp 7563 89
all 7564
imp 7565 89
= 7562 479
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7566 7571
imp 7572 89
imp 7573 89
imp 7561 7574
imp 7575 89
* 4228 1948
= 7577 1977
* 5168 4717
s 7579
= 2428 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 264
= 4821 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
* 4637 5
s 7594
= 2545 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 2543
= 17 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
imp 7608 89
imp 7593 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7593 2582
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
+ 1950 2001
* 7626 7626
+ 7627 1950
+ 1909 7628
* 7629 7629
+ 7630 1909
+ 2512 7631
* 7632 7632
+ 7633 2512
+ 1762 7634
* 7635 7635
+ 7636 1762
+ 1970 7637
* 7638 7638
+ 7639 1970
= 7640 2038
imp 7641 89
imp 7625 7642
imp 7643 89
imp 7644 89
imp 7617 7645
imp 7646 89
imp 7647 89
imp 7578 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7576 7689
imp 7576 89
* 3233 3233
+ 7692 479
+ 536 7693
* 7694 7694
+ 7695 536
+ 1009 7696
* 7697 7697
+ 7698 1009
+ 1752 7699
* 7700 7700
+ 7701 1752
+ 1952 7702
* 7703 7703
+ 7704 1952
= 7705 2114
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 3576 7725
imp 7726 89
imp 7691 7727
imp 7728 89
imp 7690 7729
imp 7730 89
= 5216 1910
imp 7732 89
all 7733
imp 7734 89
= 296 536
imp 7736 89
all 7737
imp 7738 89
* 3343 1909
s 7740
= 2428 7741
imp 7742 89
all 7743
imp 7744 89
* 1 7741
+ 7746 264
= 2512 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7745 7752
imp 7753 89
+ 371 133
* 7755 7755
+ 7756 371
+ 473 7757
* 7758 7758
+ 7759 473
+ 479 7760
* 7761 7761
+ 7762 479
+ 536 7763
* 7764 7764
+ 7765 536
+ 1009 7766
* 7767 7767
+ 7768 1009
s 7769
+ 7770 1
= 7771 3606
imp 7772 89
all 7773
imp 7774 89
+ 3611 7769
= 17 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
imp 7783 89
imp 7754 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 5041 3733
all 7793
all 7794
imp 7795 6701
imp 7796 89
imp 7797 89
imp 472 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 6762
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 6772 7811
= 5002 473
imp 7813 89
all 7814
imp 7815 89
imp 7816 7811
imp 7817 89
imp 7812 7818
imp 7819 89
imp 7792 7820
imp 3814 7821
imp 7739 7822
imp 7735 7823
= 5118 2513
imp 7825 89
all 7826
imp 7827 89
= 5216 2330
imp 7829 89
all 7830
imp 7831 89
* 2225 2512
s 7833
= 2428 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 264
= 1762 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
+ 479 260
* 7848 7848
+ 7849 479
+ 536 7850
* 7851 7851
+ 7852 536
+ 1009 7853
* 7854 7854
+ 7855 1009
+ 1752 7856
* 7857 7857
+ 7858 1752
s 7859
+ 7860 1
= 7861 5046
imp 7862 89
all 7863
imp 7864 89
+ 5051 7859
= 17 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
imp 7873 89
imp 7847 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
= 3634 536
imp 7883 89
all 7884
imp 7885 89
imp 5456 3858
all 7887
all 7888
imp 7889 6739
imp 7890 89
imp 7891 89
imp 472 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 6901
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7886 7905
= 3634 479
imp 7907 89
all 7908
imp 7909 89
imp 7910 7905
imp 7911 89
imp 7906 7912
imp 7913 89
imp 7882 7914
imp 7832 7915
imp 7071 7916
imp 7828 7917
all 7918
= 5293 2330
imp 7920 89
all 7921
imp 7922 89
= 5118 2814
imp 7924 89
all 7925
imp 7926 89
* 2002 1762
s 7928
= 2428 7929
imp 7930 89
all 7931
imp 7932 89
* 1 7929
+ 7934 264
= 1970 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7933 7940
imp 7941 89
+ 1009 2446
* 7943 7943
+ 7944 1009
+ 1752 7945
* 7946 7946
+ 7947 1752
+ 1952 7948
* 7949 7949
+ 7950 1952
s 7951
+ 7952 1
= 7953 5461
imp 7954 89
all 7955
imp 7956 89
+ 5466 7951
= 17 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7957 7963
imp 7964 89
imp 7965 89
imp 7942 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
= 6753 1009
imp 7975 89
all 7976
imp 7977 89
imp 6859 4124
all 7979
all 7980
imp 7981 6878
imp 7982 89
imp 7983 89
imp 472 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 6958
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7978 7997
= 6753 536
imp 7999 89
all 8000
imp 8001 89
imp 8002 7997
imp 8003 89
imp 7998 8004
imp 8005 89
imp 7974 8006
imp 7927 8007
imp 7075 8008
imp 7923 8009
all 8010
all 8011
= 5550 2814
imp 8013 89
all 8014
imp 8015 89
= 296 1952
imp 8017 89
all 8018
imp 8019 89
= 5293 3986
imp 8021 89
all 8022
imp 8023 89
* 3540 1970
s 8025
= 2428 8026
imp 8027 89
all 8028
imp 8029 89
* 1 8026
+ 8031 264
= 1977 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8030 8037
imp 8038 89
+ 1952 2449
* 8040 8040
+ 8041 1952
+ 1948 8042
* 8043 8043
+ 8044 1948
s 8045
+ 8046 1
= 8047 6864
imp 8048 89
all 8049
imp 8050 89
+ 6869 8045
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 8039 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
= 6892 1752
imp 8069 89
all 8070
imp 8071 89
= 190 2512
imp 8073 89
all 8074
imp 8075 89
imp 8076 4358
all 8077
all 8078
* 3540 5
s 8080
= 503 8081
imp 8082 89
all 8083
imp 8084 89
* 1 8081
+ 8086 133
= 17 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 8085 8092
imp 8093 89
imp 8094 89
imp 8079 8095
imp 8096 89
imp 8097 89
imp 472 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 6988
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8072 8111
= 6892 1009
imp 8113 89
all 8114
imp 8115 89
imp 8116 8111
imp 8117 89
imp 8112 8118
imp 8119 89
imp 8068 8120
imp 8024 8121
imp 8020 8122
imp 8016 8123
all 8124
all 8125
all 8126
= 5749 3986
imp 8128 89
all 8129
imp 8130 89
= 296 1948
imp 8132 89
all 8133
imp 8134 89
= 5550 4228
imp 8136 89
all 8137
imp 8138 89
* 1910 1977
s 8140
= 2428 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 264
= 2712 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
+ 2001 2452
* 8155 8155
+ 8156 2001
s 8157
+ 8158 1
= 8159 8081
imp 8160 89
all 8161
imp 8162 89
+ 8086 8157
= 17 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
imp 8171 89
imp 8154 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
= 6949 1952
imp 8181 89
all 8182
imp 8183 89
= 190 1762
imp 8185 89
all 8186
imp 8187 89
imp 8188 4556
all 8189
all 8190
= 503 2547
imp 8192 89
all 8193
imp 8194 89
+ 2552 133
= 17 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8195 8201
imp 8202 89
imp 8203 89
imp 8191 8204
imp 8205 89
imp 8206 89
imp 472 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
* 2512 5
+ 17 8216
* 2512 1
+ 51 8218
= 8217 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8215 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8184 8232
= 6949 371
imp 8234 89
all 8235
imp 8236 89
imp 8237 8232
imp 8238 89
imp 8233 8239
imp 8240 89
imp 8180 8241
imp 8139 8242
imp 8135 8243
imp 8131 8244
all 8245
all 8246
all 8247
all 8248
+ 3540 1
= 8250 4228
imp 8251 89
all 8252
imp 8253 89
= 296 2001
imp 8255 89
all 8256
imp 8257 89
= 5749 1947
imp 8259 89
all 8260
imp 8261 89
* 2513 2712
s 8263
= 2428 8264
imp 8265 89
all 8266
imp 8267 89
* 1 8264
+ 8269 264
= 1946 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8268 8275
imp 8276 89
imp 8277 2582
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
= 6979 473
imp 8286 89
all 8287
imp 8288 89
= 190 1970
imp 8290 89
all 8291
imp 8292 89
imp 8293 4733
all 8294
all 8295
* 2513 5
s 8297
= 503 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 133
= 17 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
imp 8311 89
imp 8296 8312
imp 8313 89
imp 8314 89
imp 472 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
* 1762 5
+ 17 8324
* 1762 1
+ 51 8326
= 8325 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8323 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8289 8340
= 6979 371
imp 8342 89
all 8343
imp 8344 89
imp 8345 8340
imp 8346 89
imp 8341 8347
imp 8348 89
imp 8285 8349
imp 8262 8350
imp 8258 8351
imp 8254 8352
all 8353
all 8354
all 8355
all 8356
all 8357
+ 1910 1
= 8359 1947
imp 8360 89
all 8361
imp 8362 89
= 3549 4637
imp 8364 89
all 8365
imp 8366 89
* 2330 1946
s 8368
= 2428 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 264
= 2966 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
imp 8382 2473
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
= 8218 473
imp 8391 89
all 8392
imp 8393 89
* 1970 5
+ 17 8395
* 1970 1
+ 51 8397
= 8396 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 4851 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8394 8411
= 8218 371
imp 8413 89
all 8414
imp 8415 89
imp 8416 8411
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8390 8420
imp 8367 8421
imp 3548 8422
imp 8363 8423
all 8424
all 8425
all 8426
all 8427
all 8428
all 8429
spec 8430 473 4885
spec 8358 371 8431
spec 8249 148 8432
spec 8127 133 8433
spec 8012 17 8434
spec 7919 5 8435
spec 7824 1 8436
+ 1950 1
= 8438 3540
imp 8439 89
all 8440
imp 8441 89
= 3539 1950
imp 8443 89
all 8444
imp 8445 89
= 5216 1909
imp 8447 89
all 8448
imp 8449 89
+ 1909 1
= 8451 5
imp 8452 89
all 8453
imp 8454 89
= 5216 5
imp 8456 89
all 8457
imp 8458 89
imp 8455 8459
imp 8450 8460
= 5118 17
imp 8462 89
all 8463
imp 8464 89
= 5118 5
imp 8466 89
all 8467
imp 8468 89
imp 129 8469
imp 8465 8470
all 8471
spec 146 2378 4885
spec 8472 2001 8473
spec 8461 2002 8474
s 1915
+ 8476 1
= 8477 6
imp 8478 89
all 8479
imp 8480 89
imp 8481 8459
spec 710 2378 4885
spec 8482 2001 8483
mp 4912 8484 4885
mp 8446 8475 8485
spec 123 2001 4885
mp 8442 8486 8487
mp 3544 8437 8488
mp 3548 8489 4885
mp 3553 8490 4885
mp 3576 8491 4885
intro 8492
mp 7724 4885 4885
intro 8494
intro 8495
mp 7726 4885 8496
intro 8497
dne 8498
mp 7724 8493 8499
intro 8500
mp 3576 4885 4885
intro 8502
intro 8503
mp 7726 4885 8504
intro 8505
dne 8506
mp 3576 8501 8507
intro 8508
mp 7728 4885 4885
intro 8510
intro 8511
mp 7730 4885 8512
intro 8513
dne 8514
mp 7691 8515 4885
mp 7727 8509 8516
mp 3657 4885 8517
intro 8518
mp 7690 4885 4885
intro 8520
intro 8521
mp 7730 4885 8522
intro 8523
dne 8524
mp 7576 8525 4885
= 6949 1752
imp 8527 89
all 8528
imp 8529 89
imp 8530 8232
imp 8531 89
imp 8233 8532
imp 8533 89
= 6979 1948
imp 8535 89
all 8536
imp 8537 89
imp 8538 8340
= 6979 1952
imp 8540 89
all 8541
imp 8542 89
imp 8543 8340
imp 8544 89
imp 8539 8545
imp 8546 89
= 8218 2001
imp 8548 89
all 8549
imp 8550 89
= 190 1977
imp 8552 89
all 8553
imp 8554 89
imp 8555 4837
all 8556
all 8557
= 503 2977
imp 8559 89
all 8560
imp 8561 89
+ 2982 133
= 17 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8562 8568
imp 8569 89
imp 8570 89
imp 8558 8571
imp 8572 89
imp 8573 89
imp 472 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 8406
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8551 8587
= 8218 1948
imp 8589 89
all 8590
imp 8591 89
imp 8592 8587
imp 8593 89
imp 8588 8594
imp 8595 89
= 8326 1950
imp 8597 89
all 8598
imp 8599 89
= 190 2712
imp 8601 89
all 8602
imp 8603 89
imp 8604 5929
all 8605
all 8606
* 2814 5
s 8608
= 503 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 133
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
imp 8622 89
imp 8607 8623
imp 8624 89
imp 8625 89
imp 472 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
* 1977 5
+ 17 8635
* 1977 1
+ 51 8637
= 8636 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 8634 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8600 8651
= 8326 2001
imp 8653 89
all 8654
imp 8655 89
imp 8656 8651
imp 8657 89
imp 8652 8658
imp 8659 89
= 8397 1909
imp 8661 89
all 8662
imp 8663 89
= 190 1946
imp 8665 89
all 8666
imp 8667 89
imp 8668 6145
all 8669
all 8670
* 3986 5
s 8672
= 503 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 133
= 17 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
imp 8686 89
imp 8671 8687
imp 8688 89
imp 8689 89
imp 472 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
* 2712 5
+ 17 8699
* 2712 1
+ 51 8701
= 8700 8702
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 8698 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8664 8715
= 8397 1950
imp 8717 89
all 8718
imp 8719 89
imp 8720 8715
imp 8721 89
imp 8716 8722
imp 8723 89
= 8637 2512
imp 8725 89
all 8726
imp 8727 89
= 190 2966
imp 8729 89
all 8730
imp 8731 89
imp 8732 6333
all 8733
all 8734
* 4228 5
s 8736
= 503 8737
imp 8738 89
all 8739
imp 8740 89
* 1 8737
+ 8742 133
= 17 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8741 8748
imp 8749 89
imp 8750 89
imp 8735 8751
imp 8752 89
imp 8753 89
imp 472 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
* 1946 5
+ 17 8763
* 1946 1
+ 51 8765
= 8764 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8762 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8728 8779
= 8637 1909
imp 8781 89
all 8782
imp 8783 89
imp 8784 8779
imp 8785 89
imp 8780 8786
imp 8787 89
= 8701 1762
imp 8789 89
all 8790
imp 8791 89
= 190 3842
imp 8793 89
all 8794
imp 8795 89
imp 8796 6486
all 8797
all 8798
* 1947 5
s 8800
= 503 8801
imp 8802 89
all 8803
imp 8804 89
* 1 8801
+ 8806 133
= 17 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8805 8812
imp 8813 89
imp 8814 89
imp 8799 8815
imp 8816 89
imp 8817 89
imp 472 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
* 2966 5
+ 17 8827
* 2966 1
+ 51 8829
= 8828 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8826 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8792 8843
= 8701 2512
imp 8845 89
all 8846
imp 8847 89
imp 8848 8843
imp 8849 89
imp 8844 8850
imp 8851 89
= 8765 1970
imp 8853 89
all 8854
imp 8855 89
= 190 4108
imp 8857 89
all 8858
imp 8859 89
imp 8860 6621
all 8861
all 8862
= 503 7595
imp 8864 89
all 8865
imp 8866 89
+ 7600 133
= 17 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
imp 8875 89
imp 8863 8876
imp 8877 89
imp 8878 89
imp 472 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
* 3842 5
+ 17 8888
* 3842 1
+ 51 8890
= 8889 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 8887 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8856 8904
= 8765 1762
imp 8906 89
all 8907
imp 8908 89
imp 8909 8904
imp 8910 89
imp 8905 8911
imp 8912 89
= 8829 1977
imp 8914 89
all 8915
imp 8916 89
= 190 4342
imp 8918 89
all 8919
imp 8920 89
v n34
* 5 8922
s 8923
+ 8924 1
= 8925 485
imp 8926 89
all 8927
imp 8928 89
+ 490 8923
= 148 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
imp 350 8937
imp 8921 8938
all 8939
all 8940
* 5168 5
s 8942
= 503 8943
imp 8944 89
all 8945
imp 8946 89
* 1 8943
+ 8948 133
= 17 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8947 8954
imp 8955 89
imp 8956 89
imp 8941 8957
imp 8958 89
imp 8959 89
imp 472 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
* 4108 5
+ 17 8969
* 4108 1
+ 51 8971
= 8970 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8968 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8917 8985
= 8829 1970
imp 8987 89
all 8988
imp 8989 89
imp 8990 8985
imp 8991 89
imp 8986 8992
imp 8993 89
= 8829 1948
imp 8995 89
all 8996
imp 8997 89
imp 8998 8985
= 8829 1952
imp 9000 89
all 9001
imp 9002 89
imp 9003 8985
imp 9004 89
imp 8999 9005
imp 9006 89
= 8829 473
imp 9008 89
all 9009
imp 9010 89
imp 8293 8938
all 9012
all 9013
imp 9014 8312
imp 9015 89
imp 9016 89
imp 472 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 8980
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9011 9030
= 8829 371
imp 9032 89
all 9033
imp 9034 89
imp 9035 9030
imp 9036 89
imp 9031 9037
imp 9038 89
= 1970 2018
= 1762 2019
= 2512 2020
= 1909 2021
= 1950 2022
= 2001 2023
imp 9045 89
imp 9044 9046
imp 9047 89
imp 9048 89
imp 9043 9049
imp 9050 89
imp 9051 89
imp 9042 9052
imp 9053 89
imp 9054 89
imp 9041 9055
imp 9056 89
imp 9057 89
imp 9040 9058
imp 9059 89
* 1948 371
= 8829 9061
imp 9062 89
all 9063
imp 9064 89
imp 8998 89
v n35
* 5 9067
s 9068
+ 9069 1
= 9070 485
imp 9071 89
all 9072
imp 9073 89
+ 490 9068
= 148 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 9074 9080
imp 9081 89
imp 350 9082
imp 661 9083
all 9084
all 9085
imp 9086 679
imp 9087 89
imp 9088 89
imp 472 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
* 4342 5
+ 17 9098
* 4342 1
+ 51 9100
= 9099 9101
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9097 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
* 1948 4228
* 2001 1947
= 9116 1
* 1948 2712
+ 1948 9118
* 1947 2001
= 1 9120
= 9120 1
+ 51 2712
* 9123 1948
+ 51 1946
* 9125 2001
= 9126 1
* 2712 1948
+ 5294 9128
* 1946 2001
+ 4958 9130
= 9131 1
+ 1948 9128
+ 2001 9130
+ 2001 1
= 9134 9135
* 1 1946
= 8765 9137
spec 66 2712 4885
spec 9138 1948 9139
refl 9133
law 9141
subst 9136 9128 9118 9140 9142
+ 1 9130
= 9131 9144
spec 56 1948 4885
refl 9129
law 9147
subst 9145 5294 1948 9146 9148
subst 9132 9133 9119 9143 9149
* 9125 1
+ 55 8765
= 9151 9152
* 7018 1
+ 55 59
= 9154 9155
all 9156
spec 80 51 4885
spec 9157 2712 9158
spec 9153 1948 9159
subst 9127 9129 9119 9150 9160
* 1 2001
= 9120 9162
= 1947 1
+ 2712 51
+ 1946 1
+ 1 1946
= 9166 9167
spec 15 2712 4885
spec 9168 51 9169
+ 1946 51
= 1 9171
= 9171 1
+ 2712 0
s 9174
+ 1946 0
s 9176
= 9177 214
add0 2712
law 9179
refl 9175
law 9181
subst 9178 9174 2712 9180 9182
addS 2712 0
law 9184
subst 9173 9175 4228 9183 9185
refl 9165
law 9187
subst 9172 9165 4228 9186 9188
subst 9164 9165 9123 9170 9189
refl 7577
law 9191
subst 9163 4228 9123 9190 9192
subst 9122 9124 9119 9161 9193
subst 9121 7577 9119 9194 9192
* 1948 9123
* 2001 9125
= 9197 1
* 1948 51
+ 9199 9118
* 2001 51
* 2001 1946
+ 9201 9202
+ 1 9202
= 9203 9204
spec 53 1948 4885
refl 9200
law 9207
subst 9205 9199 1948 9206 9208
* 2001 296
+ 9201 6892
= 9210 9211
* 1950 8
+ 6947 6949
= 9213 9214
all 9215
spec 74 1948 4885
spec 9216 51 9217
spec 9212 2712 9218
subst 9198 9200 9119 9209 9219
= 9116 6892
refl 9115
law 9222
subst 9221 4228 9123 9190 9223
subst 9117 9196 9119 9220 9224
subst 9117 9119 7577 9195 9225
subst 9117 7577 1977 4885 9226
* 1977 473
= 190 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 9083
all 9233
all 9234
* 1762 148
s 9236
* 9237 5
s 9238
= 503 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 133
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
imp 9252 89
imp 9235 9253
imp 9254 89
imp 9255 89
imp 472 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 9109
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
v n36
* 5 9270
s 9271
+ 9272 1
= 9273 485
imp 9274 89
all 9275
imp 9276 89
+ 490 9271
= 148 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9277 9283
imp 9284 89
imp 350 9285
imp 3300 9286
all 9287
all 9288
imp 9289 3321
imp 9290 89
imp 9291 89
imp 472 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
* 4540 5
+ 17 9301
* 4540 1
+ 51 9303
= 9302 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9300 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
all 9317
imp 9114 9318
imp 690 9312
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
* 4717 5
+ 17 9325
* 4717 1
+ 51 9327
= 9326 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 3332 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
all 9341
imp 9324 9342
all 9343
spec 3341 1946 4885
spec 9344 4821 9345
spec 9319 1948 9346
imp 9065 9035
imp 9035 9065
imp 9349 89
imp 9348 9350
= 59 3842
imp 9352 89
all 9353
imp 9354 89
= 59 2001
imp 9356 89
all 9357
imp 9358 89
imp 9359 642
imp 9355 9360
all 9361
= 59 1950
imp 9363 89
all 9364
imp 9365 89
imp 9366 642
imp 726 9367
all 9368
* 2001 473
= 59 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 1670
imp 1670 9374
imp 9376 89
imp 9375 9377
imp 9378 89
imp 9369 9379
= 59 1909
imp 9381 89
all 9382
imp 9383 89
imp 9384 642
imp 726 9385
all 9386
* 1950 17
= 59 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 726
imp 726 9392
imp 9394 89
imp 9393 9395
imp 9396 89
imp 9387 9397
all 9398
spec 1749 1952 4885
spec 9399 148 9400
spec 9380 1946 9401
= 8890 2001
imp 9403 89
all 9404
imp 9405 89
= 59 4108
imp 9407 89
all 9408
imp 9409 89
= 1 3842
imp 1322 9411
imp 9410 9412
= 457 3842
imp 9414 89
all 9415
imp 9416 89
all 9413
imp 9418 89
imp 9417 9419
mp 9418 4885 4885
intro 9421
intro 9422
mp 9420 4885 9423
intro 9424
dne 9425
spec 9413 1 9426
mp 9355 9427 4885
mp 1322 9428 4885
subst 9366 1 2966 9429 4885
mp 9406 4885 9430
intro 9431
dne 9432
intro 9433
intro 9434
gen 9435
mp 9362 9402 9436
mp 9348 4885 4885
intro 9438
intro 9439
mp 9351 9437 9440
intro 9441
dne 9442
mp 9065 9443 4885
mp 9035 4885 9444
mp 9030 9347 9445
spec 9269 4228 9446
subst 9114 9115 1977 9227 9447
mp 8985 4885 9448
intro 9449
mp 8998 4885 4885
mp 8985 4885 9451
intro 9452
mp 9066 9450 9453
intro 9454
dne 9455
intro 9456
= 8890 5
imp 9458 89
all 9459
imp 9460 89
subst 9461 1970 2018 4885 4885
mp 9065 9457 9462
intro 9463
mp 8986 4885 9464
* 1952 473
= 8829 9466
imp 9467 89
all 9468
imp 9469 89
imp 9003 89
imp 9470 9011
imp 9011 9470
imp 9473 89
imp 9472 9474
= 59 1948
imp 9476 89
all 9477
imp 9478 89
imp 9479 642
imp 9355 9480
all 9481
imp 726 9360
all 9483
* 1948 479
= 59 9485
imp 9486 89
all 9487
imp 9488 89
= 59 479
imp 9490 89
all 9491
imp 9492 89
imp 9489 9493
imp 9493 9489
imp 9495 89
imp 9494 9496
imp 9497 89
imp 9484 9498
* 2001 17
= 59 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 726
imp 726 9504
imp 9506 89
imp 9505 9507
imp 9508 89
imp 9369 9509
all 9510
spec 1749 1752 4885
spec 9511 371 9512
spec 9499 1946 9513
= 8890 1948
imp 9515 89
all 9516
imp 9517 89
subst 9359 1 2966 9429 4885
mp 9518 4885 9519
intro 9520
dne 9521
intro 9522
intro 9523
gen 9524
mp 9482 9514 9525
mp 9472 4885 4885
intro 9527
intro 9528
mp 9475 9526 9529
intro 9530
dne 9531
mp 9470 9532 4885
mp 9011 4885 9533
mp 9030 9347 9534
spec 9269 4228 9535
subst 9114 9115 1977 9227 9536
mp 8985 4885 9537
intro 9538
mp 9003 4885 4885
mp 8985 4885 9540
intro 9541
mp 9471 9539 9542
intro 9543
dne 9544
intro 9545
subst 9461 1762 2019 4885 4885
mp 9470 9546 9547
intro 9548
mp 8991 9465 9549
intro 9550
intro 9551
mp 9045 4885 4885
intro 9553
intro 9554
mp 9047 4885 9555
intro 9556
dne 9557
mp 9045 9552 9558
intro 9559
mp 9044 4885 4885
intro 9561
intro 9562
mp 9047 4885 9563
intro 9564
dne 9565
mp 9044 9560 9566
intro 9567
mp 9048 4885 4885
intro 9569
intro 9570
mp 9050 4885 9571
intro 9572
dne 9573
mp 9048 9568 9574
intro 9575
mp 9043 4885 4885
intro 9577
intro 9578
mp 9050 4885 9579
intro 9580
dne 9581
mp 9043 9576 9582
intro 9583
mp 9051 4885 4885
intro 9585
intro 9586
mp 9053 4885 9587
intro 9588
dne 9589
mp 9051 9584 9590
intro 9591
mp 9042 4885 4885
intro 9593
intro 9594
mp 9053 4885 9595
intro 9596
dne 9597
mp 9042 9592 9598
intro 9599
mp 9054 4885 4885
intro 9601
intro 9602
mp 9056 4885 9603
intro 9604
dne 9605
mp 9054 9600 9606
intro 9607
mp 9041 4885 4885
intro 9609
intro 9610
mp 9056 4885 9611
intro 9612
dne 9613
mp 9041 9608 9614
intro 9615
mp 9057 4885 4885
intro 9617
intro 9618
mp 9059 4885 9619
intro 9620
dne 9621
mp 9057 9616 9622
intro 9623
mp 9040 4885 4885
intro 9625
intro 9626
mp 9059 4885 9627
intro 9628
dne 9629
mp 9040 9624 9630
intro 9631
= 7637 2035
imp 9633 89
imp 9040 9634
imp 9635 89
= 7634 2032
imp 9637 89
imp 9041 9638
imp 9639 89
= 7631 2029
imp 9641 89
imp 9042 9642
imp 9643 89
= 7628 2026
imp 9645 89
imp 9043 9646
imp 9647 89
mp 9045 9561 4885
intro 9649
intro 9650
mp 9045 9651 9558
intro 9652
mp 9044 9653 9566
intro 9654
+ 1909 1950
* 9656 9656
+ 9657 1909
+ 536 5
+ 9659 1
* 9660 9660
+ 9661 9659
= 9658 9662
= 1909 9659
= 1950 1
imp 9665 89
imp 9664 9666
imp 9667 89
imp 9663 9668
+ 2512 1909
* 9670 9670
+ 9671 2512
= 9672 278
= 2512 5
= 1909 1
imp 9675 89
imp 9674 9676
imp 9677 89
imp 9673 9678
all 9679
+ 1762 17
* 9681 9681
+ 9682 1762
= 9683 278
= 1762 5
imp 9685 288
imp 9686 89
imp 9684 9687
all 9688
all 9689
spec 294 1950 4885
spec 9690 2001 9691
spec 9680 2022 9692
spec 9669 2023 9693
mp 9645 9694 4885
mp 9048 9655 9695
mp 9048 9577 9696
intro 9697
intro 9698
mp 9645 4885 4885
intro 9700
intro 9701
mp 9647 4885 9702
intro 9703
dne 9704
mp 9645 9699 9705
intro 9706
mp 9647 4885 9579
intro 9708
dne 9709
mp 9043 9707 9710
intro 9711
+ 2512 9658
* 9713 9713
+ 9714 2512
+ 1009 148
+ 9716 1
* 9717 9717
+ 9718 9716
= 9715 9719
= 2512 9716
= 9658 1
imp 9722 89
imp 9721 9723
imp 9724 89
imp 9720 9725
+ 1762 9672
* 9727 9727
+ 9728 1762
= 9729 278
= 9672 1
imp 9731 89
imp 9685 9732
imp 9733 89
imp 9730 9734
all 9735
+ 1970 17
* 9737 9737
+ 9738 1970
= 9739 278
= 1970 5
imp 9741 288
imp 9742 89
imp 9740 9743
all 9744
all 9745
spec 294 1909 4885
spec 9746 7628 9747
spec 9736 2021 9748
spec 9726 2026 9749
mp 9641 9750 4885
mp 9648 9712 9751
mp 9051 9593 9752
intro 9753
intro 9754
mp 9641 4885 4885
intro 9756
intro 9757
mp 9643 4885 9758
intro 9759
dne 9760
mp 9641 9755 9761
intro 9762
mp 9643 4885 9595
intro 9764
dne 9765
mp 9042 9763 9766
intro 9767
+ 1762 9715
* 9769 9769
+ 9770 1762
+ 1752 133
+ 9772 1
* 9773 9773
+ 9774 9772
= 9771 9775
= 1762 9772
= 9715 1
imp 9778 89
imp 9777 9779
imp 9780 89
imp 9776 9781
+ 1970 9729
* 9783 9783
+ 9784 1970
= 9785 278
= 9729 1
imp 9787 89
imp 9741 9788
imp 9789 89
imp 9786 9790
all 9791
+ 1977 17
* 9793 9793
+ 9794 1977
= 9795 278
= 1977 5
imp 9797 288
imp 9798 89
imp 9796 9799
all 9800
all 9801
spec 294 2512 4885
spec 9802 7631 9803
spec 9792 2020 9804
spec 9782 2029 9805
mp 9637 9806 4885
mp 9644 9768 9807
mp 9054 9609 9808
intro 9809
intro 9810
mp 9637 4885 4885
intro 9812
intro 9813
mp 9639 4885 9814
intro 9815
dne 9816
mp 9637 9811 9817
intro 9818
mp 9639 4885 9611
intro 9820
dne 9821
mp 9041 9819 9822
intro 9823
+ 1970 9771
* 9825 9825
+ 9826 1970
+ 9466 1
* 9828 9828
+ 9829 9466
= 9827 9830
= 1970 9466
= 9771 1
imp 9833 89
imp 9832 9834
imp 9835 89
imp 9831 9836
+ 1977 9785
* 9838 9838
+ 9839 1977
= 9840 278
= 9785 1
imp 9842 89
imp 9797 9843
imp 9844 89
imp 9841 9845
all 9846
+ 2712 17
* 9848 9848
+ 9849 2712
= 9850 278
= 2712 5
imp 9852 288
imp 9853 89
imp 9851 9854
all 9855
all 9856
spec 294 1762 4885
spec 9857 7634 9858
spec 9847 2019 9859
spec 9837 2032 9860
mp 9633 9861 4885
mp 9640 9824 9862
mp 9057 9625 9863
intro 9864
intro 9865
mp 9633 4885 4885
intro 9867
intro 9868
mp 9635 4885 9869
intro 9870
dne 9871
mp 9633 9866 9872
intro 9873
mp 9635 4885 9627
intro 9875
dne 9876
mp 9040 9874 9877
intro 9878
+ 1977 9827
* 9880 9880
+ 9881 1977
+ 9061 1
* 9883 9883
+ 9884 9061
= 9882 9885
= 1977 9061
= 9827 1
imp 9888 89
imp 9887 9889
imp 9890 89
imp 9886 9891
+ 2712 9840
* 9893 9893
+ 9894 2712
= 9895 278
= 9840 1
imp 9897 89
imp 9852 9898
imp 9899 89
imp 9896 9900
all 9901
+ 1946 17
* 9903 9903
+ 9904 1946
= 9905 278
= 1946 5
imp 9907 288
imp 9908 89
imp 9906 9909
all 9910
all 9911
spec 294 1970 4885
spec 9912 7637 9913
spec 9902 2018 9914
spec 9892 2035 9915
mp 7641 9916 4885
mp 9636 9879 9917
mp 9060 9632 9918
intro 9919
mp 9036 4885 4885
intro 9921
intro 9922
mp 9038 4885 9923
intro 9924
dne 9925
mp 9036 9920 9926
intro 9927
mp 9031 4885 4885
intro 9929
intro 9930
mp 9038 4885 9931
intro 9932
dne 9933
mp 9031 9928 9934
intro 9935
= 5749 6206
imp 9937 89
all 9938
imp 9939 89
+ 1947 1
= 9941 6011
imp 9942 89
all 9943
imp 9944 89
+ 4637 1
= 9946 6206
imp 9947 89
all 9948
imp 9949 89
= 296 1950
imp 9951 89
all 9952
imp 9953 89
= 8250 6373
imp 9955 89
all 9956
imp 9957 89
* 5343 4821
s 9959
= 2428 9960
imp 9961 89
all 9962
imp 9963 89
* 1 9960
+ 9965 264
= 5913 9966
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9964 9971
imp 9972 89
= 7771 8298
imp 9974 89
all 9975
imp 9976 89
+ 8303 7769
= 17 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 9977 9983
imp 9984 89
imp 9985 89
imp 9973 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
= 8890 479
imp 9995 89
all 9996
imp 9997 89
imp 8555 9083
all 9999
all 10000
imp 10001 8571
imp 10002 89
imp 10003 89
imp 472 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 10012 9109
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 9998 10017
= 8890 473
imp 10019 89
all 10020
imp 10021 89
imp 10022 10017
imp 10023 89
imp 10018 10024
imp 10025 89
imp 9994 10026
imp 9958 10027
imp 9954 10028
imp 9950 10029
+ 5168 1
= 10031 6373
imp 10032 89
all 10033
imp 10034 89
= 296 1909
imp 10036 89
all 10037
imp 10038 89
= 8359 6522
imp 10040 89
all 10041
imp 10042 89
* 5597 5913
s 10044
= 2428 10045
imp 10046 89
all 10047
imp 10048 89
* 1 10045
+ 10050 264
= 6129 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10049 10056
imp 10057 89
= 7861 2977
imp 10059 89
all 10060
imp 10061 89
+ 2982 7859
= 17 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 10062 10068
imp 10069 89
imp 10070 89
imp 10058 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
= 8971 536
imp 10080 89
all 10081
imp 10082 89
imp 8604 9286
all 10084
all 10085
imp 10086 8623
imp 10087 89
imp 10088 89
imp 472 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 9312
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10083 10102
= 8971 479
imp 10104 89
all 10105
imp 10106 89
imp 10107 10102
imp 10108 89
imp 10103 10109
imp 10110 89
imp 10079 10111
imp 10043 10112
imp 10039 10113
imp 10035 10114
all 10115
+ 5343 1
= 10117 6522
imp 10118 89
all 10119
imp 10120 89
= 296 2512
imp 10122 89
all 10123
imp 10124 89
+ 2513 1
s 6317
= 10126 10127
imp 10128 89
all 10129
imp 10130 89
* 5796 6129
s 10132
= 2428 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 264
= 6317 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
= 7953 8609
imp 10147 89
all 10148
imp 10149 89
+ 8614 7951
= 17 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10150 10156
imp 10157 89
imp 10158 89
imp 10146 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
= 9100 1009
imp 10168 89
all 10169
imp 10170 89
v n37
* 5 10172
s 10173
+ 10174 1
= 10175 485
imp 10176 89
all 10177
imp 10178 89
+ 490 10173
= 148 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10179 10185
imp 10186 89
imp 350 10187
imp 8668 10188
all 10189
all 10190
imp 10191 8687
imp 10192 89
imp 10193 89
imp 472 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 9336
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10171 10207
= 9100 536
imp 10209 89
all 10210
imp 10211 89
imp 10212 10207
imp 10213 89
imp 10208 10214
imp 10215 89
imp 10167 10216
imp 10131 10217
imp 10125 10218
imp 10121 10219
all 10220
all 10221
+ 5597 1
= 10223 10127
imp 10224 89
all 10225
imp 10226 89
+ 2330 1
s 6470
= 10228 10229
imp 10230 89
all 10231
imp 10232 89
* 6011 6317
s 10234
= 2428 10235
imp 10236 89
all 10237
imp 10238 89
* 1 10235
+ 10240 264
= 6470 10241
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10239 10246
imp 10247 89
= 8047 8673
imp 10249 89
all 10250
imp 10251 89
+ 8678 8045
= 17 10253
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
imp 10252 10258
imp 10259 89
imp 10260 89
imp 10248 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
= 9303 1752
imp 10270 89
all 10271
imp 10272 89
v n38
* 5 10274
s 10275
+ 10276 1
= 10277 485
imp 10278 89
all 10279
imp 10280 89
+ 490 10275
= 148 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
imp 350 10289
imp 8732 10290
all 10291
all 10292
imp 10293 8751
imp 10294 89
imp 10295 89
imp 472 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
* 4821 5
+ 17 10305
* 4821 1
+ 51 10307
= 10306 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 10304 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10273 10321
= 9303 1009
imp 10323 89
all 10324
imp 10325 89
imp 10326 10321
imp 10327 89
imp 10322 10328
imp 10329 89
imp 10269 10330
imp 10233 10331
imp 7034 10332
imp 10227 10333
all 10334
all 10335
all 10336
+ 5796 1
= 10338 10229
imp 10339 89
all 10340
imp 10341 89
+ 2814 1
s 6605
= 10343 10344
imp 10345 89
all 10346
imp 10347 89
* 6206 6470
s 10349
= 2428 10350
imp 10351 89
all 10352
imp 10353 89
* 1 10350
+ 10355 264
= 6605 10356
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 10354 10361
imp 10362 89
= 8159 8737
imp 10364 89
all 10365
imp 10366 89
+ 8742 8157
= 17 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 10367 10373
imp 10374 89
imp 10375 89
imp 10363 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
= 9327 1952
imp 10385 89
all 10386
imp 10387 89
v n39
* 5 10389
s 10390
+ 10391 1
= 10392 485
imp 10393 89
all 10394
imp 10395 89
+ 490 10390
= 148 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 350 10404
imp 8796 10405
all 10406
all 10407
imp 10408 8815
imp 10409 89
imp 10410 89
imp 472 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
* 5913 5
+ 17 10420
* 5913 1
+ 51 10422
= 10421 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10419 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10388 10436
= 9327 371
imp 10438 89
all 10439
imp 10440 89
imp 10441 10436
imp 10442 89
imp 10437 10443
imp 10444 89
imp 10384 10445
imp 10348 10446
imp 7038 10447
imp 10342 10448
all 10449
all 10450
all 10451
all 10452
+ 6011 1
= 10454 10344
imp 10455 89
all 10456
imp 10457 89
+ 3986 1
s 8922
= 10459 10460
imp 10461 89
all 10462
imp 10463 89
* 6373 6605
s 10465
= 2428 10466
imp 10467 89
all 10468
imp 10469 89
* 1 10466
+ 10471 264
= 8922 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10470 10477
imp 10478 89
= 2457 8801
imp 10480 89
all 10481
imp 10482 89
+ 8806 2455
= 17 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10483 10489
imp 10490 89
imp 10491 89
imp 10479 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
= 10307 473
imp 10501 89
all 10502
imp 10503 89
v n40
* 5 10505
s 10506
+ 10507 1
= 10508 485
imp 10509 89
all 10510
imp 10511 89
+ 490 10506
= 148 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10512 10518
imp 10519 89
imp 350 10520
imp 8860 10521
all 10522
all 10523
imp 10524 8876
imp 10525 89
imp 10526 89
imp 472 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
* 6129 5
+ 17 10536
* 6129 1
+ 51 10538
= 10537 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10535 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10504 10552
= 10307 371
imp 10554 89
all 10555
imp 10556 89
imp 10557 10552
imp 10558 89
imp 10553 10559
imp 10560 89
imp 10500 10561
imp 10464 10562
imp 7082 10563
imp 10458 10564
all 10565
all 10566
all 10567
all 10568
all 10569
+ 6206 1
= 10571 10460
imp 10572 89
all 10573
imp 10574 89
s 9067
= 3549 10576
imp 10577 89
all 10578
imp 10579 89
* 6522 8922
s 10581
= 2428 10582
imp 10583 89
all 10584
imp 10585 89
* 1 10582
+ 10587 264
= 9067 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10586 10593
imp 10594 89
imp 10595 2473
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
= 10422 473
imp 10604 89
all 10605
imp 10606 89
v n41
* 5 10608
s 10609
+ 10610 1
= 10611 485
imp 10612 89
all 10613
imp 10614 89
+ 490 10609
= 148 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 10615 10621
imp 10622 89
imp 350 10623
imp 3585 10624
all 10625
all 10626
imp 10627 3620
imp 10628 89
imp 10629 89
imp 472 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
* 6317 5
+ 17 10639
* 6317 1
+ 51 10641
= 10640 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
imp 10638 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10607 10655
= 10422 371
imp 10657 89
all 10658
imp 10659 89
imp 10660 10655
imp 10661 89
imp 10656 10662
imp 10663 89
imp 10603 10664
imp 10580 10665
imp 3548 10666
imp 10575 10667
all 10668
all 10669
all 10670
all 10671
all 10672
all 10673
spec 10674 1948 4885
spec 10570 371 10675
spec 10453 148 10676
spec 10337 133 10677
spec 10222 17 10678
spec 10116 5 10679
spec 10030 1 10680
+ 4717 1
= 10682 6011
imp 10683 89
all 10684
imp 10685 89
= 9941 4717
imp 10687 89
all 10688
imp 10689 89
= 9946 4821
imp 10691 89
all 10692
imp 10693 89
+ 4821 1
= 10695 5
imp 10696 89
all 10697
imp 10698 89
= 9946 5
imp 10700 89
all 10701
imp 10702 89
imp 10699 10703
imp 10694 10704
= 10031 17
imp 10706 89
all 10707
imp 10708 89
= 10031 5
imp 10710 89
all 10711
imp 10712 89
imp 129 10713
imp 10709 10714
all 10715
spec 146 4228 4885
spec 10716 4540 10717
spec 10705 5796 10718
s 1947
+ 10720 1
= 10721 6011
imp 10722 89
all 10723
imp 10724 89
s 4637
+ 10726 1
= 10727 6
imp 10728 89
all 10729
imp 10730 89
imp 10731 10703
spec 710 4228 4885
spec 10732 4540 10733
mp 10725 10734 4885
mp 10690 10719 10735
spec 123 4540 4885
mp 10686 10736 10737
mp 9945 10681 10738
= 1977 7577
= 296 2712
imp 10741 89
all 10742
imp 10743 89
= 296 1946
imp 10745 89
all 10746
imp 10747 89
* 1947 1
= 2712 10749
imp 10750 300
imp 10748 10751
* 4637 1
= 5 10753
imp 10754 300
imp 649 10755
all 10756
spec 3207 4228 4885
spec 10757 1977 10758
spec 10752 1948 10759
mp 10744 10760 4885
subst 9121 7577 1977 4885 9192
mp 10740 10761 10762
mp 8258 10739 10763
+ 4228 1
= 10765 6206
imp 10766 89
all 10767
imp 10768 89
= 5749 4228
imp 10770 89
all 10771
imp 10772 89
= 8250 1947
imp 10774 89
all 10775
imp 10776 89
= 9941 5
imp 10778 89
all 10779
imp 10780 89
= 8250 5
imp 10782 89
all 10783
imp 10784 89
imp 10781 10785
imp 10777 10786
= 8359 17
imp 10788 89
all 10789
imp 10790 89
= 8359 5
imp 10792 89
all 10793
imp 10794 89
imp 129 10795
imp 10791 10796
all 10797
spec 146 2225 4885
spec 10798 3986 10799
spec 10787 6011 10800
= 9135 2712
imp 10802 89
all 10803
imp 10804 89
= 8438 5
imp 10806 89
all 10807
imp 10808 89
= 8250 6
imp 10810 89
all 10811
imp 10812 89
imp 10809 10813
spec 196 1948 4885
spec 10814 1977 10815
= 296 1947
imp 10817 89
all 10818
imp 10819 89
= 296 4637
imp 10821 89
all 10822
imp 10823 89
= 8 1946
imp 10825 89
all 10826
imp 10827 89
imp 10750 10828
imp 10824 10829
= 296 5168
imp 10831 89
all 10832
imp 10833 89
imp 10754 225
imp 10834 10835
all 10836
spec 3212 4228 4885
spec 10837 1977 10838
spec 10830 1948 10839
spec 306 2712 4885
mp 10820 10840 10841
mp 10740 10842 10762
mp 10805 10816 10843
mp 10773 10801 10844
mp 10769 10845 4885
mp 9940 10764 10846
mp 7625 10847 4885
mp 9039 9936 10848
intro 10849
mp 9004 4885 4885
intro 10851
intro 10852
mp 9006 4885 10853
intro 10854
dne 10855
mp 9004 10850 10856
intro 10857
mp 8999 4885 4885
intro 10859
intro 10860
mp 9006 4885 10861
intro 10862
dne 10863
mp 8999 10858 10864
intro 10865
= 9941 6373
imp 10867 89
all 10868
imp 10869 89
+ 1952 133
* 10871 10871
+ 10872 1952
+ 1948 10873
* 10874 10874
+ 10875 1948
+ 2001 10876
* 10877 10877
+ 10878 2001
+ 1950 10879
* 10880 10880
+ 10881 1950
+ 1909 10882
* 10883 10883
+ 10884 1909
s 10885
+ 10886 1
= 10887 8943
imp 10888 89
all 10889
imp 10890 89
+ 8948 10885
= 17 10892
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 10891 10897
imp 10898 89
imp 10899 89
imp 9973 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
= 190 4540
imp 10909 89
all 10910
imp 10911 89
imp 10912 9083
all 10913
all 10914
* 5343 5
s 10916
= 503 10917
imp 10918 89
all 10919
imp 10920 89
* 1 10917
+ 10922 133
= 17 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10921 10928
imp 10929 89
imp 10930 89
imp 10915 10931
imp 10932 89
imp 10933 89
imp 472 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 9109
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 9406 10947
imp 9518 10947
imp 10949 89
imp 10948 10950
imp 10951 89
imp 10908 10952
imp 10870 10953
imp 10748 10954
imp 9950 10955
= 296 2966
imp 10957 89
all 10958
imp 10959 89
= 9946 6522
imp 10961 89
all 10962
imp 10963 89
+ 2001 260
* 10965 10965
+ 10966 2001
+ 1950 10967
* 10968 10968
+ 10969 1950
+ 1909 10970
* 10971 10971
+ 10972 1909
+ 2512 10973
* 10974 10974
+ 10975 2512
s 10976
+ 10977 1
= 10978 10917
imp 10979 89
all 10980
imp 10981 89
+ 10922 10976
= 17 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10982 10988
imp 10989 89
imp 10990 89
imp 10058 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
= 8971 1950
imp 11000 89
all 11001
imp 11002 89
= 190 4717
imp 11004 89
all 11005
imp 11006 89
imp 11007 9286
all 11008
all 11009
* 5597 5
s 11011
= 503 11012
imp 11013 89
all 11014
imp 11015 89
* 1 11012
+ 11017 133
= 17 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 11016 11023
imp 11024 89
imp 11025 89
imp 11010 11026
imp 11027 89
imp 11028 89
imp 472 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 9312
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11003 11042
= 8971 2001
imp 11044 89
all 11045
imp 11046 89
imp 11047 11042
imp 11048 89
imp 11043 11049
imp 11050 89
imp 10999 11051
imp 10964 11052
imp 10960 11053
imp 10035 11054
all 11055
= 296 3842
imp 11057 89
all 11058
imp 11059 89
= 10031 10127
imp 11061 89
all 11062
imp 11063 89
+ 1909 2446
* 11065 11065
+ 11066 1909
+ 2512 11067
* 11068 11068
+ 11069 2512
+ 1762 11070
* 11071 11071
+ 11072 1762
s 11073
+ 11074 1
= 11075 11012
imp 11076 89
all 11077
imp 11078 89
+ 11017 11073
= 17 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11079 11085
imp 11086 89
imp 11087 89
imp 10146 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
= 9100 1909
imp 11097 89
all 11098
imp 11099 89
= 190 4821
imp 11101 89
all 11102
imp 11103 89
imp 11104 10188
all 11105
all 11106
* 5796 5
s 11108
= 503 11109
imp 11110 89
all 11111
imp 11112 89
* 1 11109
+ 11114 133
= 17 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
imp 11122 89
imp 11107 11123
imp 11124 89
imp 11125 89
imp 472 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 9336
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11100 11139
= 9100 1950
imp 11141 89
all 11142
imp 11143 89
imp 11144 11139
imp 11145 89
imp 11140 11146
imp 11147 89
imp 11096 11148
imp 11064 11149
imp 11060 11150
imp 10121 11151
all 11152
all 11153
= 296 4108
imp 11155 89
all 11156
imp 11157 89
= 10117 10229
imp 11159 89
all 11160
imp 11161 89
+ 1762 2449
* 11163 11163
+ 11164 1762
+ 1970 11165
* 11166 11166
+ 11167 1970
s 11168
+ 11169 1
= 11170 11109
imp 11171 89
all 11172
imp 11173 89
+ 11114 11168
= 17 11175
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
imp 11174 11180
imp 11181 89
imp 11182 89
imp 10248 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
= 9303 2512
imp 11192 89
all 11193
imp 11194 89
= 190 5913
imp 11196 89
all 11197
imp 11198 89
imp 11199 10290
all 11200
all 11201
* 6011 5
s 11203
= 503 11204
imp 11205 89
all 11206
imp 11207 89
* 1 11204
+ 11209 133
= 17 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11208 11215
imp 11216 89
imp 11217 89
imp 11202 11218
imp 11219 89
imp 11220 89
imp 472 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 10316
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11195 11234
= 9303 1909
imp 11236 89
all 11237
imp 11238 89
imp 11239 11234
imp 11240 89
imp 11235 11241
imp 11242 89
imp 11191 11243
imp 11162 11244
imp 11158 11245
imp 10227 11246
all 11247
all 11248
all 11249
= 296 4342
imp 11251 89
all 11252
imp 11253 89
= 10223 10344
imp 11255 89
all 11256
imp 11257 89
+ 1977 2452
* 11259 11259
+ 11260 1977
s 11261
+ 11262 1
= 11263 11204
imp 11264 89
all 11265
imp 11266 89
+ 11209 11261
= 17 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11267 11273
imp 11274 89
imp 11275 89
imp 10363 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
= 9327 1762
imp 11285 89
all 11286
imp 11287 89
= 190 6129
imp 11289 89
all 11290
imp 11291 89
imp 11292 10405
all 11293
all 11294
* 6206 5
s 11296
= 503 11297
imp 11298 89
all 11299
imp 11300 89
* 1 11297
+ 11302 133
= 17 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11301 11308
imp 11309 89
imp 11310 89
imp 11295 11311
imp 11312 89
imp 11313 89
imp 472 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 10431
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11288 11327
imp 10441 11327
imp 11329 89
imp 11328 11330
imp 11331 89
imp 11284 11332
imp 11258 11333
imp 11254 11334
imp 10342 11335
all 11336
all 11337
all 11338
all 11339
= 296 4540
imp 11341 89
all 11342
imp 11343 89
= 10338 10460
imp 11345 89
all 11346
imp 11347 89
= 2457 11297
imp 11349 89
all 11350
imp 11351 89
+ 11302 2455
= 17 11353
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 11352 11358
imp 11359 89
imp 11360 89
imp 10479 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
= 190 6317
imp 11370 89
all 11371
imp 11372 89
imp 11373 10521
all 11374
all 11375
* 6373 5
s 11377
= 503 11378
imp 11379 89
all 11380
imp 11381 89
* 1 11378
+ 11383 133
= 17 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11382 11389
imp 11390 89
imp 11391 89
imp 11376 11392
imp 11393 89
imp 11394 89
imp 472 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11403 10547
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 10504 11408
imp 10557 11408
imp 11410 89
imp 11409 11411
imp 11412 89
imp 11369 11413
imp 11348 11414
imp 11344 11415
imp 10458 11416
all 11417
all 11418
all 11419
all 11420
all 11421
spec 10674 1977 4885
spec 11422 1952 11423
spec 11340 1752 11424
spec 11250 1009 11425
spec 11154 536 11426
spec 11056 479 11427
spec 10956 473 11428
mp 9945 11429 10738
mp 10744 11430 4885
mp 10769 11431 4885
mp 7617 11432 4885
mp 9007 10866 11433
intro 11434
mp 7641 4885 4885
intro 11436
intro 11437
mp 7643 4885 11438
intro 11439
dne 11440
mp 7641 11435 11441
intro 11442
mp 7625 4885 4885
intro 11444
intro 11445
mp 7643 4885 11446
intro 11447
dne 11448
mp 7625 11443 11449
intro 11450
mp 7644 4885 4885
intro 11452
intro 11453
mp 7646 4885 11454
intro 11455
dne 11456
mp 7644 11451 11457
intro 11458
mp 7617 4885 4885
intro 11460
intro 11461
mp 7646 4885 11462
intro 11463
dne 11464
mp 7617 11459 11465
intro 11466
mp 7647 4885 4885
intro 11468
intro 11469
mp 7649 4885 11470
intro 11471
dne 11472
mp 7647 11467 11473
intro 11474
mp 7578 4885 4885
intro 11476
intro 11477
mp 7649 4885 11478
intro 11479
dne 11480
mp 7578 11475 11481
intro 11482
mp 7650 11483 4885
mp 8994 4885 11484
intro 11485
gen 11486
mp 7652 4885 11487
intro 11488
dne 11489
mp 8913 4885 11490
intro 11491
gen 11492
mp 7655 4885 11493
intro 11494
dne 11495
mp 8852 4885 11496
intro 11497
gen 11498
mp 7658 4885 11499
intro 11500
dne 11501
mp 8788 4885 11502
intro 11503
gen 11504
mp 7661 4885 11505
intro 11506
dne 11507
mp 8724 4885 11508
intro 11509
gen 11510
mp 7664 4885 11511
intro 11512
dne 11513
mp 8660 4885 11514
intro 11515
gen 11516
mp 7667 4885 11517
intro 11518
dne 11519
mp 8596 4885 11520
intro 11521
gen 11522
mp 7670 4885 11523
intro 11524
dne 11525
mp 8547 4885 11526
intro 11527
gen 11528
mp 7673 4885 11529
intro 11530
dne 11531
mp 8534 4885 11532
intro 11533
gen 11534
mp 7676 4885 11535
intro 11536
dne 11537
mp 8120 4885 11538
intro 11539
gen 11540
mp 7679 4885 11541
intro 11542
dne 11543
mp 8006 4885 11544
intro 11545
gen 11546
mp 7682 4885 11547
intro 11548
dne 11549
mp 7914 4885 11550
intro 11551
gen 11552
mp 7685 4885 11553
intro 11554
dne 11555
mp 7820 4885 11556
intro 11557
gen 11558
mp 7688 8526 11559
intro 11560
dne 11561
mp 3657 4885 11562
intro 11563
mp 7691 8519 11564
intro 11565
dne 11566
intro 11567
s 3343
* 11569 1909
s 11570
= 2428 11571
imp 11572 89
all 11573
imp 11574 89
* 1 11571
+ 11576 264
= 2512 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11575 11582
imp 11583 89
imp 11584 3620
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
= 1931 536
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 3455 11597
imp 11598 89
imp 11599 89
imp 1930 11600
imp 11601 89
= 1949 2712
= 2545 8943
imp 11604 89
all 11605
imp 11606 89
+ 8948 2543
= 17 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11607 11613
imp 11614 89
imp 11615 89
imp 9973 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 9973 2582
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 2040
imp 11633 89
imp 11634 89
imp 11624 11635
imp 11636 89
imp 11637 89
imp 11603 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11602 11679
imp 11602 89
imp 7754 3620
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 2134
imp 11690 89
imp 11681 11691
imp 11692 89
imp 11680 11693
imp 11694 89
imp 11592 11695
imp 3814 11696
imp 8450 11697
imp 5683 11698
imp 3167 11699
imp 3111 11700
= 5550 5845
imp 11702 89
all 11703
imp 11704 89
+ 5850 1948
= 1909 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11705 11711
imp 11712 89
imp 5514 5862
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 11713 11722
imp 11723 89
imp 11724 89
imp 5843 11725
imp 11726 89
imp 11727 89
imp 5761 11728
imp 11729 89
imp 11730 89
imp 5748 11731
imp 11732 89
= 5118 2512
imp 11734 89
all 11735
imp 11736 89
s 2225
* 11738 2512
s 11739
= 2428 11740
imp 11741 89
all 11742
imp 11743 89
* 1 11740
+ 11745 264
= 1762 11746
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 11744 11751
imp 11752 89
imp 11753 679
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
= 457 1753
imp 11762 89
all 11763
imp 11764 89
= 59 3343
imp 11766 89
all 11767
imp 11768 89
= 1 1753
imp 1322 11770
imp 11769 11771
all 11772
imp 11773 89
imp 11765 11774
imp 11775 89
* 1753 1
= 11777 1762
imp 11778 89
all 11779
imp 11780 89
= 11777 17
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 11781 11786
imp 11787 89
imp 11788 89
imp 11776 11789
imp 11790 89
* 4637 1948
= 11792 1950
imp 10058 2991
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 10058 2582
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 2040
imp 11810 89
imp 11811 89
imp 11801 11812
imp 11813 89
imp 11814 89
imp 11793 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11791 11856
imp 11791 89
imp 7847 679
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 2134
imp 11867 89
imp 11858 11868
imp 11869 89
imp 11857 11870
imp 11871 89
imp 11761 11872
imp 2334 11873
imp 11737 11874
imp 11733 11875
imp 3167 11876
imp 3111 11877
all 11878
= 1909 278
imp 11880 5956
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
= 8250 5685
imp 11889 89
all 11890
imp 11891 89
+ 5690 1950
= 2512 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 11892 11898
imp 11899 89
= 5749 6060
imp 11901 89
all 11902
imp 11903 89
+ 6065 2001
= 2512 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11904 11910
imp 11911 89
imp 5713 6077
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 11912 11921
imp 11922 89
imp 11923 89
imp 6058 11924
imp 11925 89
imp 11926 89
imp 11900 11927
imp 11928 89
imp 11929 89
imp 11888 11930
imp 11931 89
* 2905 1762
s 11933
= 2428 11934
imp 11935 89
all 11936
imp 11937 89
* 1 11934
+ 11939 264
= 1970 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11938 11945
imp 11946 89
imp 11947 679
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
= 313 1970
imp 11956 89
all 11957
imp 11958 89
imp 11959 2952
imp 11960 89
imp 11961 89
imp 2943 11962
imp 11963 89
* 2814 6129
s 11965
= 2428 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 264
= 6317 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
imp 11979 2991
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11979 2582
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 2040
imp 11996 89
imp 11997 89
imp 11987 11998
imp 11999 89
imp 12000 89
imp 2959 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 11964 12042
imp 11964 89
* 372 1762
s 12045
= 2428 12046
imp 12047 89
all 12048
imp 12049 89
* 1 12046
+ 12051 264
= 1970 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 12050 12057
imp 12058 89
imp 12059 679
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 2134
imp 12068 89
imp 12044 12069
imp 12070 89
imp 12043 12071
imp 12072 89
imp 11955 12073
imp 2818 12074
imp 5312 12075
imp 11932 12076
imp 3167 12077
imp 3111 12078
all 12079
all 12080
= 2512 278
imp 12082 6172
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
= 8359 5884
imp 12091 89
all 12092
imp 12093 89
+ 5889 1909
= 1762 12095
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 12094 12100
imp 12101 89
* 308 1977
s 12103
= 190 12104
imp 12105 89
all 12106
imp 12107 89
* 1 12104
+ 12109 17
= 2712 12110
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 12108 12115
imp 12116 89
* 1891 1977
s 12118
= 7 12119
imp 12120 89
all 12121
imp 12122 89
* 1 12119
+ 12124 5
= 2712 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12123 12130
imp 12131 89
imp 12132 6247
imp 12117 12133
imp 6191 12134
all 12135
all 12136
all 12137
* 2814 2512
s 12139
= 370 12140
imp 12141 89
all 12142
imp 12143 89
* 1 12140
+ 12145 148
= 1762 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 12144 12151
imp 12152 89
imp 2184 6272
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 12153 12162
imp 12163 89
imp 12164 89
imp 12138 12165
imp 12166 89
imp 12167 89
imp 12102 12168
imp 12169 89
imp 12170 89
imp 12090 12171
imp 12172 89
* 2905 1970
s 12174
= 2428 12175
imp 12176 89
all 12177
imp 12178 89
* 1 12175
+ 12180 264
= 1977 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12179 12186
imp 12187 89
imp 12188 679
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
= 313 1977
imp 12197 89
all 12198
imp 12199 89
imp 12200 2952
imp 12201 89
imp 12202 89
imp 2943 12203
imp 12204 89
* 2814 6317
s 12206
= 2428 12207
imp 12208 89
all 12209
imp 12210 89
* 1 12207
+ 12212 264
= 6470 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12211 12218
imp 12219 89
imp 12220 2991
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12220 2582
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 2040
imp 12237 89
imp 12238 89
imp 12228 12239
imp 12240 89
imp 12241 89
imp 2959 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12205 12283
imp 12205 89
* 372 1970
s 12286
= 2428 12287
imp 12288 89
all 12289
imp 12290 89
* 1 12287
+ 12292 264
= 1977 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
imp 12291 12298
imp 12299 89
imp 12300 679
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 2134
imp 12309 89
imp 12285 12310
imp 12311 89
imp 12284 12312
imp 12313 89
imp 12196 12314
imp 3990 12315
imp 5566 12316
imp 12173 12317
imp 3167 12318
imp 3111 12319
all 12320
all 12321
all 12322
imp 2707 6360
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
= 2764 6099
imp 12332 89
all 12333
imp 12334 89
+ 6104 371
= 1970 12336
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 12335 12341
imp 12342 89
* 308 2712
s 12344
= 190 12345
imp 12346 89
all 12347
imp 12348 89
* 1 12345
+ 12350 17
= 1946 12351
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 12349 12356
imp 12357 89
* 1891 2712
s 12359
= 7 12360
imp 12361 89
all 12362
imp 12363 89
* 1 12360
+ 12365 5
= 1946 12366
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
imp 12364 12371
imp 12372 89
imp 12373 6414
imp 12358 12374
imp 6372 12375
all 12376
all 12377
all 12378
* 3986 1762
s 12380
= 370 12381
imp 12382 89
all 12383
imp 12384 89
* 1 12381
+ 12386 148
= 1970 12387
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
imp 12385 12392
imp 12393 89
imp 2184 6439
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12394 12403
imp 12404 89
imp 12405 89
imp 12379 12406
imp 12407 89
imp 12408 89
imp 12343 12409
imp 12410 89
imp 12411 89
imp 12331 12412
imp 12413 89
* 2905 1977
s 12415
= 2428 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 264
= 2712 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
imp 12429 679
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
= 313 2712
imp 12438 89
all 12439
imp 12440 89
imp 12441 2952
imp 12442 89
imp 12443 89
imp 2943 12444
imp 12445 89
* 2814 6470
s 12447
= 2428 12448
imp 12449 89
all 12450
imp 12451 89
* 1 12448
+ 12453 264
= 6605 12454
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 12452 12459
imp 12460 89
imp 12461 2991
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12461 2582
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12477 2040
imp 12478 89
imp 12479 89
imp 12469 12480
imp 12481 89
imp 12482 89
imp 2959 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12446 12524
imp 12446 89
* 372 1977
s 12527
= 2428 12528
imp 12529 89
all 12530
imp 12531 89
* 1 12528
+ 12533 264
= 2712 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
imp 12541 679
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 2134
imp 12550 89
imp 12526 12551
imp 12552 89
imp 12525 12553
imp 12554 89
imp 12437 12555
imp 4232 12556
imp 5765 12557
imp 12414 12558
imp 3167 12559
imp 3111 12560
all 12561
all 12562
all 12563
all 12564
imp 2707 6513
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
= 1977 2772
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 2770 12578
imp 12579 89
= 503 3842
imp 12581 89
all 12582
imp 12583 89
= 2966 2791
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 2789 12589
imp 12590 89
= 2966 2806
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
imp 2804 12596
imp 12597 89
imp 12598 6563
imp 12591 12599
imp 12584 12600
all 12601
all 12602
all 12603
* 4228 473
s 12605
= 370 12606
imp 12607 89
all 12608
imp 12609 89
* 1 12606
+ 12611 148
= 1977 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12610 12617
imp 12618 89
imp 2184 6573
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 12619 12628
imp 12629 89
imp 12630 89
imp 12604 12631
imp 12632 89
imp 12633 89
imp 12580 12634
imp 12635 89
imp 12636 89
imp 12573 12637
imp 12638 89
= 1946 2913
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 2911 12644
imp 12645 89
imp 12646 679
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
= 313 1946
imp 12655 89
all 12656
imp 12657 89
imp 12658 2952
imp 12659 89
imp 12660 89
imp 2943 12661
imp 12662 89
= 8922 2968
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 2965 12668
imp 12669 89
imp 12670 2991
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12670 2582
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12686 2040
imp 12687 89
imp 12688 89
imp 12678 12689
imp 12690 89
imp 12691 89
imp 2959 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12663 12733
imp 12663 89
= 1946 3064
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 3062 12740
imp 12741 89
imp 12742 679
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 2134
imp 12751 89
imp 12735 12752
imp 12753 89
imp 12734 12754
imp 12755 89
imp 12654 12756
imp 4445 12757
imp 5980 12758
imp 12639 12759
imp 3167 12760
imp 3111 12761
all 12762
all 12763
all 12764
all 12765
all 12766
imp 5800 6644
all 12768
all 12769
imp 12770 89
imp 2707 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
= 503 4108
imp 12780 89
all 12781
imp 12782 89
= 190 10127
imp 12784 89
all 12785
imp 12786 89
= 1931 6317
imp 12788 89
all 12789
imp 12790 89
imp 12791 1940
imp 12792 89
imp 12793 89
imp 1930 12794
imp 12795 89
imp 12796 2087
imp 12796 89
imp 12798 2136
imp 12799 89
imp 12797 12800
imp 12801 89
imp 350 12802
imp 12787 12803
all 12804
all 12805
imp 12806 89
imp 1908 12807
imp 12808 89
imp 12809 89
imp 1907 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 2813 12824
imp 2798 12825
imp 12783 12826
all 12827
all 12828
all 12829
* 1947 473
s 12831
= 370 12832
imp 12833 89
all 12834
imp 12835 89
* 1 12832
+ 12837 148
= 479 12838
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
imp 12836 12843
imp 12844 89
imp 5800 2185
all 12846
all 12847
imp 12848 89
imp 2184 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 12845 12858
imp 12859 89
imp 12860 89
imp 12830 12861
imp 12862 89
imp 12863 89
imp 2779 12864
imp 12865 89
imp 12866 89
imp 12779 12867
imp 12868 89
= 313 2966
imp 12870 89
all 12871
imp 12872 89
imp 12873 2952
imp 12874 89
imp 12875 89
imp 2943 12876
imp 12877 89
imp 12878 3054
imp 12878 89
imp 12880 3081
imp 12881 89
imp 12879 12882
imp 12883 89
imp 2928 12884
imp 4641 12885
imp 6191 12886
imp 12869 12887
imp 3167 12888
imp 3111 12889
all 12890
all 12891
all 12892
all 12893
all 12894
all 12895
imp 1761 8938
all 12897
all 12898
imp 12899 1797
imp 12900 89
imp 12901 89
imp 472 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 1837
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 350 12918
imp 6015 12919
all 12920
all 12921
imp 12922 89
imp 2707 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
= 190 10229
imp 12932 89
all 12933
imp 12934 89
= 1931 6470
imp 12936 89
all 12937
imp 12938 89
imp 12939 1940
imp 12940 89
imp 12941 89
imp 1930 12942
imp 12943 89
imp 12944 2087
imp 12944 89
imp 12946 2136
imp 12947 89
imp 12945 12948
imp 12949 89
imp 350 12950
imp 12935 12951
all 12952
all 12953
imp 12954 89
imp 1908 12955
imp 12956 89
imp 12957 89
imp 1907 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 2813 12972
imp 2798 12973
imp 2783 12974
all 12975
all 12976
all 12977
imp 6015 2185
all 12979
all 12980
imp 12981 89
imp 2184 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 2876 12991
imp 12992 89
imp 12993 89
imp 12978 12994
imp 12995 89
imp 12996 89
imp 2779 12997
imp 12998 89
imp 12999 89
imp 12931 13000
imp 13001 89
= 313 3842
imp 13003 89
all 13004
imp 13005 89
imp 13006 2952
imp 13007 89
imp 13008 89
imp 2943 13009
imp 13010 89
imp 13011 3054
imp 13011 89
imp 13013 3081
imp 13014 89
imp 13012 13015
imp 13016 89
imp 2928 13017
imp 5172 13018
imp 1877 13019
imp 13002 13020
imp 3167 13021
imp 3111 13022
all 13023
all 13024
all 13025
all 13026
all 13027
all 13028
all 13029
imp 1761 9083
all 13031
all 13032
imp 13033 1797
imp 13034 89
imp 13035 89
imp 472 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 1837
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 350 13052
imp 2711 13053
all 13054
all 13055
imp 13056 89
imp 2707 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 2898
imp 13066 89
imp 13067 3088
imp 3167 13068
imp 3111 13069
all 13070
all 13071
all 13072
all 13073
all 13074
all 13075
all 13076
all 13077
spec 3201 1909 4885
spec 13078 1950 13079
spec 13030 2001 13080
spec 12896 1948 13081
spec 12767 1952 13082
spec 12565 1752 13083
spec 12323 1009 13084
spec 12081 479 13085
spec 11879 473 13086
spec 11701 2114 13087
mp 3111 13088 4885
mp 3167 13089 4885
mp 5429 13090 4885
mp 8446 13091 8485
mp 3553 13092 4885
mp 4936 13093 4885
mp 7731 11568 13094
intro 13095
intro 13096
intro 13097
intro 13098
gen 13099
gen 13100
gen 13101
gen 13102
gen 13103
gen 13104
gen 13105
intro 13106
gen 13107
mp 4949 7546 13108
intro 13109
intro 13110
intro 13111
intro 13112
intro 13113
gen 13114
gen 13115
gen 13116
gen 13117
gen 13118
gen 13119
gen 13120
gen 13121
mp 3682 4906 13122
intro 13123
* 479 474
= 190 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 552
all 13130
all 13131
* 371 369
s 13133
* 13134 5
s 13135
= 503 13136
imp 13137 89
all 13138
imp 13139 89
* 1 13136
+ 13141 133
= 17 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13140 13147
imp 13148 89
imp 13149 89
imp 13132 13150
imp 13151 89
imp 13152 89
imp 472 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 3152
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 3337 13166
all 13167
* 473 0
= 190 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 499
all 13174
all 13175
* 148 0
s 13177
* 13178 5
s 13179
= 503 13180
imp 13181 89
all 13182
imp 13183 89
* 1 13180
+ 13185 133
= 17 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13184 13191
imp 13192 89
imp 13193 89
imp 13176 13194
imp 13195 89
imp 13196 89
imp 472 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 3290
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
ind 3337
* 1 0
* 5 0
= 1 13213
mul0 1
law 13215
refl 13212
law 13217
subst 13214 13212 0 13216 13218
imp 617 1270
imp 13220 89
imp 13221 89
imp 472 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
+ 51 1453
+ 51 1455
= 13231 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13230 13240
imp 13241 89
imp 598 499
all 13243
all 13244
imp 13245 630
imp 13246 89
imp 13247 89
imp 472 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 3290
imp 13257 89
imp 13258 89
spec 13259 51 4885
spec 1281 5 4885
mp 13230 4885 13261
= 3281 1164
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
spec 1292 17 4885
spec 13269 51 13270
mp 13239 13262 13271
intro 13272
mp 13242 13260 13273
intro 13274
subst 3232 0 13212 13219 13275
mp 13210 13211 13276
* 479 5
+ 17 13278
* 479 1
+ 51 13280
= 13279 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 1104 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
+ 59 5
+ 69 17
= 13296 1
+ 64 5
* 17 6
= 1 13299
= 13299 1
* 5 296
* 17 7018
= 13303 1
+ 5 64
= 25 42
spec 15 5 4885
spec 13306 64 13307
* 5 51
+ 13309 59
* 17 51
+ 13311 69
= 13312 1
+ 5 59
+ 17 69
= 13315 25
* 1 17
= 70 13317
spec 66 5 4885
spec 13318 1 13319
refl 13314
law 13321
subst 13316 59 64 13320 13322
+ 1 69
= 13312 13324
spec 53 5 4885
refl 13310
law 13327
subst 13325 13309 5 13326 13328
subst 13313 13314 13305 13323 13329
* 17 296
+ 13311 70
= 13331 13332
* 133 8
+ 169 696
= 13334 13335
all 13336
spec 74 5 4885
spec 13337 51 13338
spec 13333 1 13339
subst 13304 13310 13305 13330 13340
subst 13304 13305 13298 13308 13341
= 13299 70
= 6 1
= 7011 1
+ 1 0
s 13346
+ 5 0
s 13348
= 13349 214
add0 1
law 13351
refl 13347
law 13353
subst 13350 13346 1 13352 13354
addS 1 0
law 13356
subst 13345 13347 214 13355 13357
subst 7012 7010 214 13358 7016
subst 13344 7010 296 7014 13359
refl 242
law 13361
subst 13343 214 296 13360 13362
subst 13301 13302 13298 13342 13363
subst 13300 242 13298 13364 13362
= 13296 42
refl 13295
law 13367
subst 13366 59 64 13320 13368
subst 13297 13298 242 13365 13369
* 536 479
= 190 13371
imp 13372 89
all 13373
imp 13374 89
imp 13375 1090
all 13376
all 13377
* 473 371
s 13379
* 13380 5
s 13381
= 503 13382
imp 13383 89
all 13384
imp 13385 89
* 1 13382
+ 13387 133
= 17 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13386 13393
imp 13394 89
imp 13395 89
imp 13378 13396
imp 13397 89
imp 13398 89
imp 472 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 13289
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
+ 13371 473
= 190 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 1090
all 13418
all 13419
+ 13379 148
s 13421
* 13422 5
s 13423
= 503 13424
imp 13425 89
all 13426
imp 13427 89
* 1 13424
+ 13429 133
= 17 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13428 13435
imp 13436 89
imp 13437 89
imp 13420 13438
imp 13439 89
imp 13440 89
imp 472 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 13289
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13294 13454
imp 13412 13455
* 5 1752
s 13457
+ 13458 1
= 13459 485
imp 13460 89
all 13461
imp 13462 89
+ 490 13457
= 148 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13463 13469
imp 13470 89
imp 350 13471
imp 535 13472
all 13473
all 13474
imp 13475 571
imp 13476 89
imp 13477 89
imp 472 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
* 536 5
+ 17 13487
+ 51 4981
= 13488 13489
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 13486 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 661 13472
all 13503
all 13504
imp 13505 679
imp 13506 89
imp 13507 89
imp 472 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 13497
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 3237 13472
all 13522
all 13523
imp 13524 3258
imp 13525 89
imp 13526 89
imp 472 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 13497
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13521 13540
imp 13502 13541
all 13542
* 1009 5
+ 17 13544
+ 51 3577
= 13545 13546
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 582 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 3227 13554
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 3269 13554
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13564 13569
imp 13559 13570
all 13571
all 13572
spec 3279 133 4885
spec 13573 17 13574
spec 13543 59 13575
spec 13456 5 13576
mp 3337 13577 4885
mp 3157 13578 4885
subst 13294 13295 242 13370 13579
intro 13580
gen 13581
mp 13168 13277 13582
intro 13583
gen 13584
gen 13585
gen 13586
mp 3342 13124 13587
intro 13588
= 190 1953
imp 13590 89
all 13591
imp 13592 89
imp 13593 1090
all 13594
all 13595
+ 473 371
s 13597
* 13598 5
s 13599
= 503 13600
imp 13601 89
all 13602
imp 13603 89
* 1 13600
+ 13605 133
= 17 13606
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 13604 13611
imp 13612 89
imp 13613 89
imp 13596 13614
imp 13615 89
imp 13616 89
imp 472 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 13289
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 535 1090
all 13631
all 13632
imp 13633 571
imp 13634 89
imp 13635 89
imp 472 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 13289
imp 13645 89
imp 13646 89
all 13647
+ 1009 536
= 190 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 13472
all 13654
all 13655
s 3233
* 13657 5
s 13658
= 503 13659
imp 13660 89
all 13661
imp 13662 89
* 1 13659
+ 13664 133
= 17 13665
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 13663 13670
imp 13671 89
imp 13672 89
imp 13656 13673
imp 13674 89
imp 13675 89
imp 472 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 13497
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
s 1549
+ 13690 1
= 13691 13600
imp 13692 89
all 13693
imp 13694 89
+ 13605 1549
= 17 13696
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 13695 13701
imp 13702 89
imp 13703 89
imp 13596 13704
imp 13705 89
imp 13706 89
imp 472 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
+ 750 13278
= 13716 13281
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 13715 13724
imp 13725 89
spec 13687 59 4885
imp 1761 13472
all 13728
all 13729
= 503 1783
imp 13731 89
all 13732
imp 13733 89
+ 1788 133
= 17 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13734 13740
imp 13741 89
imp 13742 89
imp 13730 13743
imp 13744 89
imp 13745 89
imp 472 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
= 1115 13659
imp 13755 89
all 13756
imp 13757 89
+ 13664 1113
= 17 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13758 13764
imp 13765 89
imp 13766 89
imp 13656 13767
imp 13768 89
imp 13769 89
imp 472 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13754 13778
* 5 1952
s 13780
+ 13781 1
= 13782 485
imp 13783 89
all 13784
imp 13785 89
+ 490 13780
= 148 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13786 13792
imp 13793 89
imp 350 13794
imp 661 13795
all 13796
all 13797
imp 13798 679
imp 13799 89
imp 13800 89
imp 472 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
+ 1752 473
= 190 13810
imp 13811 89
all 13812
imp 13813 89
imp 13814 13795
all 13815
all 13816
* 473 133
s 13818
+ 13819 1
+ 536 148
s 13821
* 13822 5
s 13823
= 13820 13824
imp 13825 89
all 13826
imp 13827 89
* 1 13824
+ 13829 13818
= 17 13830
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 13828 13835
imp 13836 89
imp 13837 89
imp 13817 13838
imp 13839 89
imp 13840 89
imp 472 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13809 13849
all 13850
imp 1761 1090
all 13852
all 13853
imp 13854 1797
imp 13855 89
imp 13856 89
imp 472 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
= 190 1009
imp 13866 89
all 13867
imp 13868 89
imp 13869 13472
all 13870
all 13871
* 2378 5
s 13873
= 503 13874
imp 13875 89
all 13876
imp 13877 89
* 1 13874
+ 13879 133
= 17 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13878 13885
imp 13886 89
imp 13887 89
imp 13872 13888
imp 13889 89
imp 13890 89
imp 472 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
* 5 1948
s 13900
+ 13901 1
= 13902 485
imp 13903 89
all 13904
imp 13905 89
+ 490 13900
= 148 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 350 13914
imp 661 13915
all 13916
all 13917
imp 13918 679
imp 13919 89
imp 13920 89
imp 472 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
+ 1952 473
= 190 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 13915
all 13935
all 13936
s 9716
* 13938 5
s 13939
= 1115 13940
imp 13941 89
all 13942
imp 13943 89
* 1 13940
+ 13945 1113
= 17 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13944 13951
imp 13952 89
imp 13953 89
imp 13937 13954
imp 13955 89
imp 13956 89
imp 472 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13929 13965
all 13966
all 13967
imp 13899 13968
* 5 2001
s 13970
+ 13971 1
= 13972 485
imp 13973 89
all 13974
imp 13975 89
+ 490 13970
= 148 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13976 13982
imp 13983 89
imp 350 13984
imp 661 13985
all 13986
all 13987
imp 13988 679
imp 13989 89
imp 13990 89
imp 472 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 1109 13985
all 14000
all 14001
imp 14002 1133
imp 14003 89
imp 14004 89
imp 472 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 13999 14013
all 14014
all 14015
imp 13809 14016
all 14017
spec 1150 148 4885
spec 14018 133 14019
spec 13969 5 14020
mp 13865 14021 4885
spec 13851 17 14022
spec 13779 1 14023
mp 13644 14024 4885
mp 13715 4885 14025
+ 1549 13487
+ 17 4981
= 14027 14028
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
* 51 51
spec 56 51 4885
+ 14036 4981
= 13488 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
refl 59
law 14046
+ 133 13278
= 14048 13281
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
+ 148 13487
= 14056 13489
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
+ 133 13487
= 14064 14028
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
+ 1859 4981
= 14027 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14071 14079
imp 14063 14080
+ 371 13544
= 14082 13546
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
+ 133 13544
+ 17 3577
= 14090 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
+ 1113 13544
+ 1859 3577
= 14099 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14098 14107
imp 14089 14108
all 14109
+ 473 5000
+ 148 5002
= 14111 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
+ 133 5000
+ 17 5002
= 14120 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
+ 13818 5000
+ 167 5002
= 14129 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14128 14137
imp 14119 14138
all 14139
all 14140
+ 371 3632
+ 148 3634
= 14142 14143
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
+ 133 3632
+ 17 3634
= 14151 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
+ 1113 3632
+ 167 3634
= 14160 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14159 14168
imp 14150 14169
all 14170
all 14171
all 14172
spec 1249 371 4885
spec 14173 5 14174
spec 14141 51 14175
spec 14110 1 14176
spec 14081 51 14177
mp 14055 14178 4885
mp 13288 14179 4885
subst 14045 59 59 14047 14180
subst 14035 14036 51 14037 14181
mp 13723 14026 14182
intro 14183
mp 13726 13727 14184
intro 14185
intro 14186
mp 13288 4885 4885
intro 14188
intro 14189
mp 13645 4885 14190
intro 14191
dne 14192
mp 13288 14187 14193
intro 14194
mp 13644 4885 4885
intro 14196
intro 14197
mp 13645 4885 14198
intro 14199
dne 14200
mp 13644 14195 14201
intro 14202
mp 13646 14203 4885
mp 13689 4885 14204
intro 14205
gen 14206
mp 13648 4885 14207
intro 14208
dne 14209
intro 14210
mp 3151 4885 4885
intro 14212
intro 14213
mp 3153 4885 14214
intro 14215
dne 14216
mp 3151 14211 14217
intro 14218
mp 582 4885 4885
intro 14220
intro 14221
mp 3153 4885 14222
intro 14223
dne 14224
mp 582 14219 14225
intro 14226
mp 3154 14227 4885
mp 13630 4885 14228
intro 14229
gen 14230
mp 3156 4885 14231
intro 14232
dne 14233
intro 14234
intro 14235
gen 14236
gen 14237
gen 14238
gen 14239
mp 3280 13589 14240
intro 14241
+ 458 1
= 14243 17
imp 14244 89
all 14245
imp 14246 89
= 8 458
imp 14248 89
all 14249
imp 14250 89
= 25 1859
imp 14252 89
all 14253
imp 14254 89
+ 1859 1
= 14256 5
imp 14257 89
all 14258
imp 14259 89
imp 14260 129
imp 14255 14261
spec 146 1 4885
spec 145 55 14263
spec 14262 5 14264
= 1 55
spec 131 1 4885
spec 130 55 14267
= 1 458
spec 56 1 4885
refl 55
law 14271
subst 14269 55 1 14270 14272
mp 14266 14268 14273
mp 14251 14265 14274
+ 169 1
= 14276 17
imp 14277 89
all 14278
imp 14279 89
= 14243 169
imp 14281 89
all 14282
imp 14283 89
= 14256 167
imp 14285 89
all 14286
imp 14287 89
= 168 5
imp 14289 89
all 14290
imp 14291 89
imp 14292 14260
imp 14288 14293
* 51 133
+ 14295 1
= 14296 17
imp 14297 89
all 14298
imp 14299 89
= 14296 5
imp 14301 89
all 14302
imp 14303 89
imp 129 14304
imp 14300 14305
all 14306
spec 146 55 4885
spec 14307 70 14308
spec 14294 5 14309
= 14256 1453
imp 14311 89
all 14312
imp 14313 89
imp 129 14314
imp 761 14315
= 296 371
imp 14317 89
all 14318
imp 14319 89
= 14256 1152
imp 14321 89
all 14322
imp 14323 89
imp 129 14324
imp 14320 14325
all 14326
= 14256 169
imp 14328 89
all 14329
imp 14330 89
imp 129 14331
imp 875 14332
all 14333
all 14334
spec 178 51 4885
spec 14335 17 14336
spec 14327 1 14337
spec 14316 1 14338
mp 875 14339 4885
spec 107 1 4885
mp 107 14340 14341
mp 14284 14310 14342
= 169 1
imp 14344 14292
spec 131 70 4885
spec 14345 5 14346
refl 5
law 14348
subst 1383 5 70 4885 14349
mp 1294 14347 14350
mp 14280 14343 14351
mp 14247 14275 14352
intro 14353
intro 14354
gen 14355
gen 14356
gen 14357
mp 3213 14242 14358
intro 14359
= 0 1
imp 14361 89
imp 14362 300
imp 112 14363
spec 231 0 4885
spec 14364 1 14365
spec 112 1 4885
mp 112 14366 14367
= 0 5
imp 300 14362
spec 210 0 4885
spec 14370 5 14371
mp 649 14372 4885
= 696 0
refl 1
law 14375
subst 1323 1 0 4885 14376
mul0 17
law 14378
subst 14374 0 1 14377 14379
subst 287 70 0 14380 4885
subst 1383 5 0 14381 14349
mp 14369 14373 14382
intro 14383
refl 0
law 14385
subst 212 0 1 4885 14386
mp 212 14384 14387
intro 14388
mp 14362 14368 14389
intro 14390
intro 14391
gen 14392
gen 14393
gen 14394
mp 3208 14360 14395
intro 14396
= 479 278
imp 14398 3931
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
+ 474 1
= 14407 2635
imp 14408 89
all 14409
imp 14410 89
+ 2640 473
= 536 14412
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 14411 14417
imp 14418 89
= 2764 4035
imp 14420 89
all 14421
imp 14422 89
+ 4040 371
= 536 14424
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
imp 14423 14429
imp 14430 89
imp 2707 4052
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
imp 14431 14440
imp 14441 89
imp 14442 89
imp 4033 14443
imp 14444 89
imp 14445 89
imp 14419 14446
imp 14447 89
imp 14448 89
imp 14406 14449
imp 14450 89
= 370 1009
imp 14452 89
all 14453
imp 14454 89
= 503 1753
imp 14456 89
all 14457
imp 14458 89
s 474
* 14460 1009
s 14461
= 2428 14462
imp 14463 89
all 14464
imp 14465 89
* 1 14462
+ 14467 264
= 1752 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14466 14473
imp 14474 89
imp 14475 571
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
= 457 369
imp 14484 89
all 14485
imp 14486 89
= 59 372
imp 14488 89
all 14489
imp 14490 89
= 1 369
imp 1322 14492
imp 14491 14493
all 14494
imp 14495 89
imp 14487 14496
imp 14497 89
= 380 1752
imp 14499 89
all 14500
imp 14501 89
= 380 133
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14502 14507
imp 14508 89
imp 14509 89
imp 14498 14510
imp 14511 89
* 2513 1948
= 14513 1909
* 3986 2966
s 14515
= 2428 14516
imp 14517 89
all 14518
imp 14519 89
* 1 14516
+ 14521 264
= 3842 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14520 14527
imp 14528 89
= 2545 8609
imp 14530 89
all 14531
imp 14532 89
+ 8614 2543
= 17 14534
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 14533 14539
imp 14540 89
imp 14541 89
imp 14529 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14529 2582
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 2040
imp 14559 89
imp 14560 89
imp 14550 14561
imp 14562 89
imp 14563 89
imp 14514 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 14512 14605
imp 14512 89
* 474 1009
s 14608
= 2428 14609
imp 14610 89
all 14611
imp 14612 89
* 1 14609
+ 14614 264
= 1752 14615
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
imp 14613 14620
imp 14621 89
imp 14622 571
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 2134
imp 14631 89
imp 14607 14632
imp 14633 89
imp 14606 14634
imp 14635 89
imp 14483 14636
imp 14459 14637
imp 14455 14638
imp 14451 14639
= 536 278
imp 14641 4194
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
* 51 536
s 14650
= 3549 14651
imp 14652 89
all 14653
imp 14654 89
* 1 14651
+ 14656 479
= 1009 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14655 14662
imp 14663 89
* 308 1952
s 14665
= 190 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 17
= 1948 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
* 1891 1952
s 14680
= 7 14681
imp 14682 89
all 14683
imp 14684 89
* 1 14681
+ 14686 5
= 1948 14687
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14685 14692
imp 14693 89
imp 14694 4269
imp 14679 14695
imp 4213 14696
all 14697
all 14698
all 14699
* 1753 536
s 14701
= 14407 14702
imp 14703 89
all 14704
imp 14705 89
* 1 14702
+ 14707 473
= 1009 14708
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 14706 14713
imp 14714 89
imp 14398 4294
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14715 14724
imp 14725 89
imp 14726 89
imp 14700 14727
imp 14728 89
imp 14729 89
imp 14664 14730
imp 14731 89
imp 14732 89
imp 14649 14733
imp 14734 89
= 2764 1752
imp 14736 89
all 14737
imp 14738 89
s 2378
* 14740 1752
s 14741
= 2428 14742
imp 14743 89
all 14744
imp 14745 89
* 1 14742
+ 14747 264
= 1952 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14746 14753
imp 14754 89
imp 14755 679
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
= 457 372
imp 14764 89
all 14765
imp 14766 89
= 59 474
imp 14768 89
all 14769
imp 14770 89
= 1 372
imp 1322 14772
imp 14771 14773
all 14774
imp 14775 89
imp 14767 14776
imp 14777 89
* 372 1
= 14779 1952
imp 14780 89
all 14781
imp 14782 89
= 14779 17
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14783 14788
imp 14789 89
imp 14790 89
imp 14778 14791
imp 14792 89
* 2330 1948
= 14794 1950
* 4228 3842
s 14796
= 2428 14797
imp 14798 89
all 14799
imp 14800 89
* 1 14797
+ 14802 264
= 4108 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14801 14808
imp 14809 89
imp 14810 2991
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14810 2582
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 2040
imp 14827 89
imp 14828 89
imp 14818 14829
imp 14830 89
imp 14831 89
imp 14795 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14793 14873
imp 14793 89
* 2378 1752
s 14876
= 2428 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 264
= 1952 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
imp 14890 679
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14898 2134
imp 14899 89
imp 14875 14900
imp 14901 89
imp 14874 14902
imp 14903 89
imp 14763 14904
imp 3347 14905
imp 14739 14906
imp 14735 14907
all 14908
= 1009 278
imp 14910 4429
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
* 51 1009
s 14919
= 3539 14920
imp 14921 89
all 14922
imp 14923 89
* 1 14920
+ 14925 536
= 1752 14926
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 14924 14931
imp 14932 89
* 308 1948
s 14934
= 190 14935
imp 14936 89
all 14937
imp 14938 89
* 1 14935
+ 14940 17
= 2001 14941
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 14939 14946
imp 14947 89
* 1891 1948
s 14949
= 7 14950
imp 14951 89
all 14952
imp 14953 89
* 1 14950
+ 14955 5
= 2001 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14954 14961
imp 14962 89
imp 14963 4482
imp 14948 14964
imp 4441 14965
all 14966
all 14967
all 14968
* 3343 1009
s 14970
= 3549 14971
imp 14972 89
all 14973
imp 14974 89
* 1 14971
+ 14976 479
= 1752 14977
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14975 14982
imp 14983 89
imp 14641 4507
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14984 14993
imp 14994 89
imp 14995 89
imp 14969 14996
imp 14997 89
imp 14998 89
imp 14933 14999
imp 15000 89
imp 15001 89
imp 14918 15002
imp 15003 89
* 2905 1952
s 15005
= 2428 15006
imp 15007 89
all 15008
imp 15009 89
* 1 15006
+ 15011 264
= 1948 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15010 15017
imp 15018 89
imp 15019 679
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
= 313 1948
imp 15028 89
all 15029
imp 15030 89
imp 15031 2952
imp 15032 89
imp 15033 89
imp 2943 15034
imp 15035 89
* 2814 4108
s 15037
= 2428 15038
imp 15039 89
all 15040
imp 15041 89
* 1 15038
+ 15043 264
= 4342 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 15042 15049
imp 15050 89
imp 15051 2991
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15051 2582
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15067 2040
imp 15068 89
imp 15069 89
imp 15059 15070
imp 15071 89
imp 15072 89
imp 2959 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15036 15114
imp 15036 89
* 372 1952
s 15117
= 2428 15118
imp 15119 89
all 15120
imp 15121 89
* 1 15118
+ 15123 264
= 1948 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15122 15129
imp 15130 89
imp 15131 679
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 2134
imp 15140 89
imp 15116 15141
imp 15142 89
imp 15115 15143
imp 15144 89
imp 15027 15145
imp 2229 15146
imp 2783 15147
imp 15004 15148
all 15149
all 15150
imp 5232 4628
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
* 51 1752
s 15160
= 5216 15161
imp 15162 89
all 15163
imp 15164 89
* 1 15161
+ 15166 1009
= 1952 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15165 15172
imp 15173 89
= 503 1909
imp 15175 89
all 15176
imp 15177 89
* 308 2001
s 15179
= 190 15180
imp 15181 89
all 15182
imp 15183 89
* 1 15180
+ 15185 17
= 1950 15186
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 15184 15191
imp 15192 89
* 1891 2001
s 15194
= 7 15195
imp 15196 89
all 15197
imp 15198 89
* 1 15195
+ 15200 5
= 1950 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15199 15206
imp 15207 89
imp 15208 4678
imp 15193 15209
imp 15178 15210
all 15211
all 15212
all 15213
* 2225 1752
s 15215
= 370 15216
imp 15217 89
all 15218
imp 15219 89
* 1 15216
+ 15221 148
= 1952 15222
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 15220 15227
imp 15228 89
imp 2184 4688
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 15229 15238
imp 15239 89
imp 15240 89
imp 15214 15241
imp 15242 89
imp 15243 89
imp 15174 15244
imp 15245 89
imp 15246 89
imp 15159 15247
imp 15248 89
* 2905 1948
s 15250
= 2428 15251
imp 15252 89
all 15253
imp 15254 89
* 1 15251
+ 15256 264
= 2001 15257
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
imp 15255 15262
imp 15263 89
imp 15264 679
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
= 313 2001
imp 15273 89
all 15274
imp 15275 89
imp 15276 2952
imp 15277 89
imp 15278 89
imp 2943 15279
imp 15280 89
* 2814 4342
s 15282
= 2428 15283
imp 15284 89
all 15285
imp 15286 89
* 1 15283
+ 15288 264
= 4540 15289
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
imp 15287 15294
imp 15295 89
imp 15296 2991
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
all 15302
imp 15303 89
imp 15296 2582
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 15312 2040
imp 15313 89
imp 15314 89
imp 15304 15315
imp 15316 89
imp 15317 89
imp 2959 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15281 15359
imp 15281 89
* 372 1948
s 15362
= 2428 15363
imp 15364 89
all 15365
imp 15366 89
* 1 15363
+ 15368 264
= 2001 15369
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 15367 15374
imp 15375 89
imp 15376 679
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 2134
imp 15385 89
imp 15361 15386
imp 15387 89
imp 15360 15388
imp 15389 89
imp 15272 15390
imp 2711 15391
imp 3955 15392
imp 15249 15393
all 15394
all 15395
all 15396
imp 2707 5109
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
= 2764 5120
imp 15406 89
all 15407
imp 15408 89
+ 5125 371
= 1948 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15409 15415
imp 15416 89
= 370 5218
imp 15418 89
all 15419
imp 15420 89
+ 5223 148
= 1948 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15421 15427
imp 15428 89
imp 2184 5236
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15429 15438
imp 15439 89
imp 15440 89
imp 5215 15441
imp 15442 89
imp 15443 89
imp 15417 15444
imp 15445 89
imp 15446 89
imp 15405 15447
imp 15448 89
* 2905 2001
s 15450
= 2428 15451
imp 15452 89
all 15453
imp 15454 89
* 1 15451
+ 15456 264
= 1950 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15455 15462
imp 15463 89
imp 15464 679
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
= 313 1950
imp 15473 89
all 15474
imp 15475 89
imp 15476 2952
imp 15477 89
imp 15478 89
imp 2943 15479
imp 15480 89
* 2814 4540
s 15482
= 2428 15483
imp 15484 89
all 15485
imp 15486 89
* 1 15483
+ 15488 264
= 4717 15489
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
imp 15487 15494
imp 15495 89
imp 15496 2991
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15496 2582
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15512 2040
imp 15513 89
imp 15514 89
imp 15504 15515
imp 15516 89
imp 15517 89
imp 2959 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15481 15559
imp 15481 89
* 372 2001
s 15562
= 2428 15563
imp 15564 89
all 15565
imp 15566 89
* 1 15563
+ 15568 264
= 1950 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15567 15574
imp 15575 89
imp 15576 679
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 2134
imp 15585 89
imp 15561 15586
imp 15587 89
imp 15560 15588
imp 15589 89
imp 15472 15590
imp 3904 15591
imp 4213 15592
imp 15449 15593
all 15594
all 15595
all 15596
all 15597
imp 2707 5284
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
= 2001 2772
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 2770 15611
imp 15612 89
= 2512 2791
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 2789 15618
imp 15619 89
= 2512 2806
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 2804 15625
imp 15626 89
imp 15627 5384
imp 15620 15628
imp 5312 15629
all 15630
all 15631
all 15632
* 3540 473
s 15634
= 370 15635
imp 15636 89
all 15637
imp 15638 89
* 1 15635
+ 15640 148
= 2001 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15639 15646
imp 15647 89
imp 2184 5409
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
imp 15648 15657
imp 15658 89
imp 15659 89
imp 15633 15660
imp 15661 89
imp 15662 89
imp 15613 15663
imp 15664 89
imp 15665 89
imp 15606 15666
imp 15667 89
= 1909 2913
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 2911 15673
imp 15674 89
imp 15675 679
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
= 313 1909
imp 15684 89
all 15685
imp 15686 89
imp 15687 2952
imp 15688 89
imp 15689 89
imp 2943 15690
imp 15691 89
= 4821 2968
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 2965 15697
imp 15698 89
imp 15699 2991
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15699 2582
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 2040
imp 15716 89
imp 15717 89
imp 15707 15718
imp 15719 89
imp 15720 89
imp 2959 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15692 15762
imp 15692 89
= 1909 3064
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 3062 15769
imp 15770 89
imp 15771 679
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15779 2134
imp 15780 89
imp 15764 15781
imp 15782 89
imp 15763 15783
imp 15784 89
imp 15683 15785
imp 1914 15786
imp 4441 15787
imp 15668 15788
all 15789
all 15790
all 15791
all 15792
all 15793
imp 2707 5541
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 2813 5638
imp 2798 15803
imp 5566 15804
all 15805
all 15806
all 15807
* 1910 473
s 15809
= 370 15810
imp 15811 89
all 15812
imp 15813 89
* 1 15810
+ 15815 148
= 479 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15814 15821
imp 15822 89
imp 2184 5663
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 15823 15832
imp 15833 89
imp 15834 89
imp 15808 15835
imp 15836 89
imp 15837 89
imp 2779 15838
imp 15839 89
imp 15840 89
imp 15802 15841
imp 15842 89
= 313 2512
imp 15844 89
all 15845
imp 15846 89
imp 15847 2952
imp 15848 89
imp 15849 89
imp 2943 15850
imp 15851 89
imp 15852 3054
imp 15852 89
imp 15854 3081
imp 15855 89
imp 15853 15856
imp 15857 89
imp 2928 15858
imp 3451 15859
imp 15178 15860
imp 15843 15861
all 15862
all 15863
all 15864
all 15865
all 15866
all 15867
imp 2707 5740
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 2813 5837
imp 2798 15877
imp 2783 15878
all 15879
all 15880
all 15881
imp 2184 5862
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 2876 15891
imp 15892 89
imp 15893 89
imp 15882 15894
imp 15895 89
imp 15896 89
imp 2779 15897
imp 15898 89
imp 15899 89
imp 15876 15900
imp 15901 89
= 313 1762
imp 15903 89
all 15904
imp 15905 89
imp 15906 2952
imp 15907 89
imp 15908 89
imp 2943 15909
imp 15910 89
imp 15911 3054
imp 15911 89
imp 15913 3081
imp 15914 89
imp 15912 15915
imp 15916 89
imp 2928 15917
imp 2334 15918
imp 1877 15919
imp 15902 15920
all 15921
all 15922
all 15923
all 15924
all 15925
all 15926
all 15927
imp 2711 5952
all 15929
all 15930
imp 15931 89
imp 2707 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 2898
imp 15941 89
imp 15942 3088
all 15943
all 15944
all 15945
all 15946
all 15947
all 15948
all 15949
all 15950
mp 3108 4885 4885
intro 15952
intro 15953
mp 3110 4885 15954
intro 15955
dne 15956
mp 3105 4885 4885
intro 15958
intro 15959
mp 3107 15957 15960
intro 15961
dne 15962
mp 3102 4885 4885
intro 15964
intro 15965
mp 3104 15963 15966
intro 15967
dne 15968
mp 3099 4885 4885
intro 15970
intro 15971
mp 3101 15969 15972
intro 15973
dne 15974
spec 3098 1009 15975
spec 15951 536 15976
spec 15928 479 15977
spec 15868 473 15978
spec 15794 371 15979
spec 15598 148 15980
spec 15397 133 15981
spec 15151 17 15982
spec 14909 5 15983
spec 14640 1 15984
intro 15985
intro 15986
gen 15987
gen 15988
gen 15989
gen 15990
gen 15991
gen 15992
gen 15993
gen 15994
gen 15995
gen 15996
mp 3202 14397 15997
intro 15998
= 17 214
imp 16000 89
all 16001
spec 301 5 4885
mp 649 16003 4885
= 149 17
imp 16005 89
all 16006
imp 16007 89
* 1 148
= 17 16009
imp 16010 89
imp 1104 16011
imp 16012 89
imp 16013 89
all 16014
= 190 372
imp 16016 89
all 16017
imp 16018 89
imp 16019 552
all 16020
all 16021
* 1891 5
s 16023
= 370 16024
imp 16025 89
all 16026
imp 16027 89
* 1 16024
+ 16029 148
= 17 16030
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 16028 16035
imp 16036 89
imp 16037 89
imp 16022 16038
imp 16039 89
imp 16040 89
imp 472 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 478 1090
all 16050
all 16051
imp 16052 520
imp 16053 89
imp 16054 89
imp 472 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
* 1 371
= 5 16064
imp 16065 89
imp 13486 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16063 16071
imp 478 13472
all 16073
all 16074
imp 16075 520
imp 16076 89
imp 16077 89
imp 472 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 535 13795
all 16087
all 16088
imp 16089 571
imp 16090 89
imp 16091 89
imp 472 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
* 1 473
= 5 16101
imp 16102 89
imp 16100 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16086 16108
all 16109
spec 593 133 4885
spec 16110 1 16111
spec 16072 5 16112
imp 893 1090
all 16114
all 16115
* 308 5
s 16117
= 2764 16118
imp 16119 89
all 16120
imp 16121 89
* 1 16118
+ 16123 371
= 17 16124
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
imp 16122 16129
imp 16130 89
imp 16131 89
imp 16116 16132
imp 16133 89
imp 16134 89
imp 472 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
subst 16143 17 214 4885 4885
mp 16049 16113 16144
+ 371 1
= 16146 133
imp 16147 89
all 16148
imp 16149 89
+ 2281 1
= 16151 133
imp 16152 89
all 16153
imp 16154 89
= 16146 2281
imp 16156 89
all 16157
imp 16158 89
+ 473 1
= 16160 2765
imp 16161 89
all 16162
imp 16163 89
+ 2765 1
= 16165 5
imp 16166 89
all 16167
imp 16168 89
= 16160 5
imp 16170 89
all 16171
imp 16172 89
imp 16169 16173
imp 16164 16174
= 2022 17
imp 16176 89
all 16177
imp 16178 89
= 2022 5
imp 16180 89
all 16181
imp 16182 89
imp 129 16183
imp 16179 16184
all 16185
spec 146 148 4885
spec 16186 3399 16187
spec 16175 17 16188
= 148 3399
= 371 1
imp 16191 16173
spec 131 148 4885
spec 16192 3399 16193
= 1 2281
spec 56 148 4885
refl 3399
law 16197
subst 16195 3399 148 16196 16198
mp 16190 16194 16199
mp 16159 16189 16200
+ 1251 1
= 16202 133
imp 16203 89
all 16204
imp 16205 89
= 16151 1251
imp 16207 89
all 16208
imp 16209 89
* 17 473
= 16165 16211
imp 16212 89
all 16213
imp 16214 89
+ 16211 1
= 16216 5
imp 16217 89
all 16218
imp 16219 89
imp 16220 16169
imp 16215 16221
+ 2634 1
= 16223 17
imp 16224 89
all 16225
imp 16226 89
= 16223 5
imp 16228 89
all 16229
imp 16230 89
imp 129 16231
imp 16227 16232
all 16233
spec 146 3399 4885
spec 16234 16009 16235
spec 16222 17 16236
= 16146 371
imp 16238 89
all 16239
imp 16240 89
= 16165 69
imp 16242 89
all 16243
imp 16244 89
imp 16173 16245
imp 649 16246
spec 14335 1 14336
spec 14334 148 16248
spec 16247 148 16249
imp 13486 300
imp 13809 300
all 16252
spec 694 148 4885
mp 14320 16254 4885
spec 16253 5 16255
spec 16251 1 16256
mp 1104 16257 4885
mp 300 16250 16258
spec 107 148 4885
mp 16241 16259 16260
mp 16210 16237 16261
= 16009 17
= 1251 1
imp 16264 16220
spec 131 16009 4885
spec 16265 17 16266
refl 17
law 16268
subst 1363 17 16009 4885 16269
mp 16263 16267 16270
mp 16206 16262 16271
mp 16155 16201 16272
intro 16273
mp 16010 4885 4885
intro 16275
intro 16276
mp 16012 4885 16277
intro 16278
dne 16279
mp 16010 16274 16280
intro 16281
mp 1104 4885 4885
intro 16283
intro 16284
mp 16012 4885 16285
intro 16286
dne 16287
mp 1104 16282 16288
intro 16289
mp 16013 16290 4885
mp 16150 4885 16291
intro 16292
gen 16293
mp 16015 16145 16294
intro 16295
dne 16296
mp 16008 4885 16297
intro 16298
gen 16299
mp 16002 16004 16300
intro 16301
dne 16302
intro 16303
intro 16304
intro 16305
gen 16306
gen 16307
gen 16308
mp 3190 15999 16309
intro 16310
= 3114 557
imp 16312 89
all 16313
imp 16314 89
+ 562 3112
= 17 16316
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 16315 16321
imp 16322 89
imp 16323 89
imp 555 16324
imp 16325 89
imp 16326 89
imp 472 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
= 1154 5
imp 16336 89
all 16337
imp 16338 89
imp 13854 13743
imp 16340 89
imp 16341 89
imp 472 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 13289
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16339 16355
imp 16355 16339
imp 16357 89
imp 16356 16358
imp 16359 89
imp 16335 16360
imp 1093 3127
imp 16362 89
imp 16363 89
imp 472 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
= 1217 5
imp 16373 89
all 16374
imp 16375 89
imp 16376 13502
imp 13502 16376
imp 16378 89
imp 16377 16379
imp 16380 89
imp 16372 16381
all 16382
= 13280 5
imp 16384 89
all 16385
imp 16386 89
imp 16387 13559
imp 13559 16387
imp 16389 89
imp 16388 16390
imp 16391 89
imp 3138 16392
all 16393
all 16394
spec 3166 133 4885
spec 16395 17 16396
spec 16383 5 16397
spec 16361 1 16398
intro 16399
intro 16400
gen 16401
gen 16402
gen 16403
gen 16404
mp 3184 16311 16405
intro 16406
= 503 1915
imp 16408 89
all 16409
imp 16410 89
= 2428 14651
imp 16412 89
all 16413
imp 16414 89
+ 14656 264
= 1009 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16415 16421
imp 16422 89
imp 16423 571
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
* 5 2512
s 16432
+ 16433 1
= 16434 485
imp 16435 89
all 16436
imp 16437 89
+ 490 16432
= 148 16439
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
imp 16438 16444
imp 16445 89
imp 350 16446
imp 13869 16447
all 16448
all 16449
= 370 13874
imp 16451 89
all 16452
imp 16453 89
+ 13879 148
= 17 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16454 16460
imp 16461 89
imp 16462 89
imp 16450 16463
imp 16464 89
imp 16465 89
imp 472 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
+ 148 1823
* 16475 16475
+ 16476 148
+ 51 16477
* 16478 16478
+ 16479 51
+ 1 16480
* 16481 16481
+ 16482 1
= 17 16483
imp 16484 89
imp 1817 16485
imp 16486 89
imp 16487 89
imp 16474 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16431 16496
imp 16411 16497
imp 2900 16498
= 2428 14920
imp 16500 89
all 16501
imp 16502 89
+ 14925 264
= 1752 16504
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 16503 16509
imp 16510 89
imp 16511 679
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 1845
imp 1757 16520
imp 14451 16521
all 16522
= 503 14702
imp 16524 89
all 16525
imp 16526 89
+ 14707 133
= 1009 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16527 16533
imp 16534 89
imp 1908 4294
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16535 16544
imp 16545 89
imp 16546 89
imp 14700 16547
imp 16548 89
imp 16549 89
imp 14664 16550
imp 16551 89
imp 16552 89
imp 14649 16553
imp 16554 89
= 2428 15161
imp 16556 89
all 16557
imp 16558 89
+ 15166 264
= 1952 16560
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 16559 16565
imp 16566 89
imp 16567 679
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 3385
imp 3347 16576
imp 16555 16577
all 16578
all 16579
imp 2184 4429
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
= 370 14920
imp 16589 89
all 16590
imp 16591 89
+ 14925 148
= 1752 16593
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 16592 16598
imp 16599 89
= 503 14971
imp 16601 89
all 16602
imp 16603 89
+ 14976 133
= 1752 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16604 16610
imp 16611 89
imp 1908 4507
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16612 16621
imp 16622 89
imp 16623 89
imp 14969 16624
imp 16625 89
imp 16626 89
imp 16600 16627
imp 16628 89
imp 16629 89
imp 16588 16630
imp 16631 89
= 2428 5120
imp 16633 89
all 16634
imp 16635 89
+ 5125 264
= 1948 16637
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 16636 16642
imp 16643 89
imp 16644 679
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 2267
imp 2229 16653
imp 16632 16654
all 16655
all 16656
all 16657
imp 2184 4628
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
= 1952 2288
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 2286 16671
imp 16672 89
= 1950 2307
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 2305 16678
imp 16679 89
= 1950 2322
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 2320 16685
imp 16686 89
imp 16687 4678
imp 16680 16688
imp 15178 16689
all 16690
all 16691
all 16692
* 2225 371
s 16694
= 503 16695
imp 16696 89
all 16697
imp 16698 89
* 1 16695
+ 16700 133
= 1952 16701
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 16699 16706
imp 16707 89
imp 1908 4688
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 16708 16717
imp 16718 89
imp 16719 89
imp 16693 16720
imp 16721 89
imp 16722 89
imp 16673 16723
imp 16724 89
imp 16725 89
imp 16666 16726
imp 16727 89
= 2001 2641
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 2639 16733
imp 16734 89
imp 16735 679
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 2750
imp 2711 16744
imp 16728 16745
all 16746
all 16747
all 16748
all 16749
imp 2184 5109
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 2329 5209
imp 2314 16759
imp 5137 16760
all 16761
all 16762
all 16763
* 2002 371
s 16765
= 503 16766
imp 16767 89
all 16768
imp 16769 89
* 1 16766
+ 16771 133
= 473 16772
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
imp 16770 16777
imp 16778 89
imp 1908 5236
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16779 16788
imp 16789 89
imp 16790 89
imp 16764 16791
imp 16792 89
imp 16793 89
imp 2295 16794
imp 16795 89
imp 16796 89
imp 16758 16797
imp 16798 89
imp 2656 3926
imp 3904 16800
imp 16799 16801
all 16802
all 16803
all 16804
all 16805
all 16806
imp 2184 5284
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 2329 5384
imp 2314 16816
imp 2299 16817
all 16818
all 16819
all 16820
imp 1908 5409
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 2393 16830
imp 16831 89
imp 16832 89
imp 16821 16833
imp 16834 89
imp 16835 89
imp 2295 16836
imp 16837 89
imp 16838 89
imp 16815 16839
imp 16840 89
imp 2656 4189
imp 1914 16842
imp 16841 16843
all 16844
all 16845
all 16846
all 16847
all 16848
all 16849
imp 2229 5537
all 16851
all 16852
imp 16853 89
imp 2184 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 2415
imp 16863 89
imp 2656 4424
imp 2633 16865
imp 16864 16866
all 16867
all 16868
all 16869
all 16870
all 16871
all 16872
all 16873
mp 2706 4885 4885
intro 16875
intro 16876
mp 3101 15969 16877
intro 16878
dne 16879
spec 2705 536 16880
spec 16874 479 16881
spec 16850 473 16882
spec 16807 371 16883
spec 16750 148 16884
spec 16658 133 16885
spec 16580 17 16886
spec 16523 5 16887
spec 16499 1 16888
intro 16889
intro 16890
gen 16891
gen 16892
gen 16893
gen 16894
gen 16895
gen 16896
gen 16897
gen 16898
gen 16899
mp 3178 16407 16900
intro 16901
imp 1692 726
imp 726 1692
imp 16904 89
imp 16903 16905
imp 769 642
imp 726 16907
all 16908
* 133 148
= 59 16910
imp 16911 89
all 16912
imp 16913 89
imp 16914 813
imp 813 16914
imp 16916 89
imp 16915 16917
imp 16918 89
imp 16909 16919
= 59 167
imp 16921 89
all 16922
imp 16923 89
imp 16924 879
imp 879 16924
imp 16926 89
imp 16925 16927
imp 16928 89
imp 1725 16929
all 16930
spec 1737 5 4885
spec 16931 17 16932
spec 16920 1 16933
mp 1741 16934 4885
mp 16903 4885 4885
intro 16936
intro 16937
mp 16906 16935 16938
intro 16939
dne 16940
* 5 17
= 696 583
spec 66 17 4885
spec 16943 5 16944
subst 1297 69 16942 16945 4885
mp 1692 16941 16946
intro 16947
mp 1742 4885 16948
= 1 750
refl 69
law 16951
subst 16950 69 16942 16945 16952
= 70 133
imp 16954 89
all 16955
imp 16956 89
= 70 169
imp 16958 89
all 16959
imp 16960 89
imp 16957 16961
spec 707 1 4885
spec 706 5 16963
spec 16962 17 16964
mp 726 16965 4885
subst 1297 16942 69 16953 16966
intro 16967
mp 1743 16949 16968
intro 16969
intro 16970
gen 16971
gen 16972
gen 16973
mp 1750 16902 16974
intro 16975
spec 53 17 4885
= 59 169
imp 16978 89
all 16979
imp 16980 89
imp 813 1315
imp 726 16982
all 16983
imp 16984 89
imp 1710 16985
imp 16986 89
imp 16987 89
imp 97 16988
imp 16989 89
= 55 133
imp 16991 89
all 16992
imp 16993 89
imp 879 1315
imp 813 16995
all 16996
imp 16997 89
imp 16994 16998
imp 16999 89
imp 17000 89
imp 1710 17001
imp 17002 89
= 59 1549
imp 17004 89
all 17005
imp 17006 89
* 148 51
= 59 17008
imp 17009 89
all 17010
imp 17011 89
imp 17007 17012
imp 16924 17013
imp 17003 17014
= 55 148
imp 17016 89
all 17017
imp 17018 89
imp 769 1315
imp 879 17020
all 17021
imp 17022 89
imp 17019 17023
imp 17024 89
imp 17025 89
imp 16994 17026
imp 17027 89
= 59 13311
imp 17029 89
all 17030
imp 17031 89
imp 1688 17032
imp 1692 17033
imp 17028 17034
all 17035
imp 1670 879
imp 769 17037
all 17038
imp 17039 89
imp 1662 17040
imp 17041 89
imp 17042 89
imp 1666 17043
imp 17044 89
imp 1684 1692
imp 1688 17046
imp 17045 17047
all 17048
all 17049
spec 1699 1 4885
spec 1698 5 17051
spec 17050 51 17052
spec 17036 17 17053
spec 17015 1 17054
spec 1721 1 4885
spec 1720 5 17056
mp 1725 17057 4885
mp 16990 17055 17058
= 13317 70
spec 16979 17 4885
= 1 169
spec 16943 1 16944
refl 70
law 17064
subst 17062 70 13317 17063 17065
mp 17060 17061 17066
intro 17067
mp 16981 17059 17068
mp 1729 17069 4885
subst 1297 13311 17 16977 17070
intro 17071
mp 1730 4885 17072
= 70 148
imp 17074 89
all 17075
imp 17076 89
= 70 1453
imp 17078 89
all 17079
imp 17080 89
imp 17077 17081
spec 706 17 16963
spec 17082 5 17083
mp 813 17084 4885
intro 17085
mp 1731 17073 17086
intro 17087
intro 17088
gen 17089
gen 17090
gen 17091
mp 1738 16976 17092
intro 17093
spec 97 5 4885
mp 1710 4885 17095
spec 97 1 4885
mp 97 4885 17097
spec 1702 1 4885
spec 1701 51 17099
imp 879 1723
spec 17101 1 4885
mp 813 17102 4885
mp 726 17103 4885
mp 642 17100 17104
intro 17105
intro 17106
gen 17107
mp 1713 17098 17108
intro 17109
mp 1716 17096 17110
intro 17111
intro 17112
gen 17113
gen 17114
mp 1722 17094 17115
intro 17116
spec 92 5 4885
subst 1431 5 1 4885 17118
intro 17119
gen 17120
gen 17121
mp 1703 17117 17122
intro 17123
imp 1382 89
* 133 473
= 59 17126
imp 17127 89
all 17128
imp 17129 89
= 59 1044
imp 17131 89
all 17132
imp 17133 89
* 148 479
= 59 17135
imp 17136 89
all 17137
imp 17138 89
* 148 473
= 59 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 726
imp 17139 17145
all 17146
imp 17147 89
imp 17134 17148
imp 17149 89
imp 17150 89
imp 17130 17151
imp 17152 89
imp 17153 89
all 17154
* 371 536
= 59 17156
imp 17157 89
all 17158
imp 17159 89
imp 17160 1402
all 17161
imp 17162 89
imp 726 17163
imp 17164 89
imp 17165 89
imp 17139 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
* 5 133
* 5 148
spec 1637 17173 4885
spec 17171 17172 17174
= 70 16910
imp 17176 89
all 17177
imp 17178 89
= 696 1044
imp 17180 89
all 17181
imp 17182 89
= 696 17126
imp 17184 89
all 17185
imp 17186 89
mp 17150 4885 4885
intro 17188
intro 17189
mp 17152 4885 17190
intro 17191
dne 17192
mp 17147 4885 4885
intro 17194
intro 17195
mp 17149 17193 17196
intro 17197
dne 17198
spec 17146 17 17199
= 1680 1680
spec 17185 371 4885
refl 1680
law 17203
mp 17201 17202 17204
intro 17205
mp 17187 17200 17206
= 1199 1199
spec 17181 148 4885
refl 1199
law 17210
mp 17208 17209 17211
intro 17212
mp 17183 17207 17213
* 148 371
= 696 17215
imp 17216 89
all 17217
imp 17218 89
= 70 17215
imp 17220 89
all 17221
imp 17222 89
imp 1431 3142
imp 1480 17224
= 1154 17
imp 17226 89
all 17227
imp 17228 89
imp 1297 16339
imp 17229 17230
all 17231
spec 1642 17 4885
spec 17232 5 17233
spec 17225 16910 17234
= 696 17140
imp 17236 89
all 17237
imp 17238 89
= 696 17135
imp 17240 89
all 17241
imp 17242 89
* 371 479
= 59 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 813
imp 17160 17249
= 70 17140
imp 17251 89
all 17252
imp 17253 89
all 17250
imp 17255 89
imp 17254 17256
= 70 17135
imp 17258 89
all 17259
imp 17260 89
imp 17257 89
imp 17262 89
imp 17261 17263
mp 17262 4885 4885
intro 17265
intro 17266
mp 17264 4885 17267
intro 17268
dne 17269
mp 17255 4885 4885
intro 17271
intro 17272
mp 17257 17270 17273
intro 17274
dne 17275
spec 17250 17 17276
mp 17243 17277 4885
mp 17239 17278 4885
mp 700 17235 17279
* 371 473
= 59 17281
imp 17282 89
all 17283
imp 17284 89
* 371 17
* 17286 1
= 17287 1152
imp 17288 89
all 17289
imp 17290 89
imp 1297 17291
* 473 17
* 17293 1
= 17294 1215
imp 17295 89
all 17296
imp 17297 89
imp 1297 17298
all 17299
spec 1651 133 4885
spec 17300 1 17301
spec 17292 148 17302
= 59 536
imp 17304 89
all 17305
imp 17306 89
imp 9493 1670
imp 17307 17308
= 1154 473
imp 17310 89
all 17311
imp 17312 89
all 17309
imp 17314 89
imp 17313 17315
= 1154 479
imp 17317 89
all 17318
imp 17319 89
imp 17316 89
imp 17321 89
imp 17320 17322
mp 17321 4885 4885
intro 17324
intro 17325
mp 17323 4885 17326
intro 17327
dne 17328
mp 17314 4885 4885
intro 17330
intro 17331
mp 17316 17329 17332
intro 17333
dne 17334
spec 17309 1 17335
* 1453 1
= 17337 17135
imp 17338 89
all 17339
imp 17340 89
imp 1597 89
imp 6780 89
imp 17291 1297
imp 17343 17344
imp 7309 89
imp 17298 1297
imp 17346 17347
all 17348
spec 1657 133 4885
spec 17349 1 17350
spec 17345 473 17351
mp 17342 17352 4885
= 1 1453
refl 696
law 17355
subst 17354 696 5 4885 17356
mp 17261 4885 4885
intro 17358
intro 17359
mp 17264 4885 17360
intro 17361
dne 17362
subst 17160 5 696 17357 17363
mp 17341 17353 17364
mp 9493 17336 17365
= 17337 17140
imp 17367 89
all 17368
imp 17369 89
spec 17345 371 17351
mp 17342 17371 4885
mp 17254 4885 4885
intro 17373
intro 17374
mp 17257 17270 17375
intro 17376
dne 17377
subst 17248 5 696 17357 17378
mp 17370 17372 17379
mp 1670 17366 17380
mp 769 17303 17381
subst 17285 696 5 4885 17382
mp 17223 17280 17383
mp 17219 4885 17384
intro 17385
gen 17386
mp 1430 17214 17387
intro 17388
dne 17389
mp 17179 4885 17390
intro 17391
gen 17392
mp 17155 17175 17393
intro 17394
dne 17395
mp 1692 4885 17396
intro 17397
= 1 1201
= 583 0
subst 1383 5 0 4885 14349
spec 49 17 4885
subst 17400 0 5 17401 17402
refl 16942
law 17404
subst 17399 16942 0 17403 17405
spec 102 1 4885
subst 1297 0 16942 17406 17407
mp 1692 4885 17408
intro 17409
mp 17125 17398 17410
intro 17411
dne 17412
intro 17413
intro 17414
intro 17415
gen 17416
gen 17417
gen 17418
gen 17419
gen 17420
mp 1700 17124 17421
intro 17422
spec 698 1 4885
= 148 214
imp 17425 89
all 17426
spec 219 133 4885
mp 17342 17428 4885
= 169 17
* 169 214
= 17431 241
* 167 214
* 133 214
= 17433 17434
= 167 133
imp 17435 17436
* 1113 214
= 17438 242
= 1113 5
imp 17439 17440
all 17441
spec 250 169 4885
spec 17442 17 17443
spec 17437 1 17444
* 167 1
= 17446 696
* 167 371
= 17448 1
* 1549 5
* 3304 17
= 17451 1
= 1154 16064
spec 66 148 4885
spec 17453 17 17454
subst 17452 167 1199 17455 4885
* 5 16910
= 1 17451
* 16910 5
* 17215 17
= 17460 1
* 133 17173
* 148 1680
= 17463 1
* 17172 148
* 1199 1
* 17 1455
= 17466 17467
* 169 1
* 133 59
= 17469 17470
all 17471
spec 86 5 4885
spec 17472 133 17473
spec 17468 148 17474
* 169 148
= 17448 16064
= 1455 16009
spec 66 133 4885
spec 17478 5 17479
refl 17476
law 17481
subst 17477 169 17172 17480 17482
= 1 17448
* 148 70
= 17446 17485
* 1152 1
* 371 59
= 17487 17488
all 17489
spec 86 133 4885
spec 17490 5 17491
spec 17486 148 17492
subst 17484 17476 17462 17493 17482
subst 17464 17476 17465 17483 17494
subst 17464 17465 17457 17475 17495
* 133 1453
* 148 17286
= 17498 1455
spec 17453 5 17454
refl 17497
law 17501
subst 17499 1453 17173 17500 17502
* 17215 1
* 148 1154
= 17504 17505
spec 17490 148 17491
spec 17506 5 17507
subst 17461 17497 17462 17503 17508
subst 17461 17462 17457 17496 17509
= 17451 13317
spec 17453 133 17454
refl 17450
law 17513
subst 17511 1549 16910 17512 17514
subst 17452 17459 17457 17510 17515
subst 17458 17450 17457 17516 17514
subst 17449 17465 17457 17475 17483
subst 17449 17457 17450 17517 17518
subst 17449 17450 1199 17456 17519
subst 17447 148 214 4885 17520
mp 17432 17445 17521
mp 17430 4885 17522
intro 17523
gen 17524
mp 17427 17429 17525
intro 17526
dne 17527
mp 1294 17424 17528
intro 17529
mp 700 4885 17530
intro 17531
gen 17532
mp 1647 4885 17533
intro 17534
dne 17535
intro 17536
intro 17537
gen 17538
gen 17539
gen 17540
mp 1658 17423 17541
intro 17542
* 1549 1
= 17544 167
imp 17545 89
all 17546
imp 17547 89
spec 17546 1 4885
= 17450 1
* 133 70
* 148 169
= 17552 1455
refl 17551
law 17554
subst 17553 70 5 4885 17555
* 1 1201
= 1 17552
= 17552 1
* 133 13317
* 148 17172
= 17561 1
* 1 750
* 5 1549
= 17564 59
spec 17478 17 17479
refl 17563
law 17567
subst 17565 750 1201 17566 17568
* 583 17
* 17173 1
* 5 1455
= 17571 17572
spec 86 1 4885
spec 85 133 17574
spec 17573 17 17575
* 696 17
* 1453 133
= 17578 583
spec 17478 1 17479
refl 17577
law 17581
subst 17579 696 583 17580 17582
= 1 17578
* 148 59
= 17337 17585
spec 17490 1 17491
spec 17586 17 17587
subst 17584 17577 17560 17588 17582
subst 17562 17577 17570 17583 17589
subst 17562 17570 17563 17576 17590
subst 17562 17563 17557 17569 17591
subst 17553 70 13317 17063 17555
subst 17559 17560 17557 17592 17593
subst 17558 17551 17557 17594 17555
* 1201 1
= 17459 1
* 17 583
= 17462 1
* 13317 133
* 17172 1
* 5 696
= 17601 17602
spec 85 17 17574
spec 17603 133 17604
* 70 133
= 17476 16009
refl 17606
law 17608
subst 17607 70 13317 17063 17609
= 1 17476
all 17586
spec 86 17 4885
spec 17612 1 17613
spec 17471 133 17614
subst 17611 17606 17598 17615 17609
subst 17599 17606 17600 17610 17616
subst 17599 17600 17557 17605 17617
* 17 696
= 17497 696
refl 17619
law 17621
subst 17620 696 583 17580 17622
* 16910 1
* 133 1455
= 17624 17625
spec 17612 133 17613
spec 17626 1 17627
subst 17597 17619 17598 17623 17628
subst 17597 17598 17557 17618 17629
= 17450 64
refl 1644
law 17632
subst 17631 750 1201 17566 17633
subst 17550 17596 17557 17630 17634
subst 17550 17557 17551 17595 17635
subst 17550 17551 169 17556 17636
mp 1645 17549 17637
intro 17638
mp 17548 4885 17639
intro 17640
gen 17641
mp 1296 4885 17642
intro 17643
dne 17644
intro 17645
gen 17646
gen 17647
gen 17648
mp 1652 17543 17649
intro 17650
= 1455 17
imp 17652 89
all 17653
imp 17654 89
= 1154 133
imp 17656 89
all 17657
imp 17658 89
= 17585 17
spec 17657 59 4885
* 371 69
= 17662 1
* 17286 5
= 17664 1
= 17664 64
refl 17337
law 17667
subst 17666 1453 133 4885 17668
subst 17665 696 17 4885 17669
= 1 17664
* 371 70
= 17287 17672
* 1215 1
* 473 59
= 17674 17675
all 17676
spec 86 148 4885
spec 17677 5 17678
spec 17673 1 17679
subst 17671 17337 17585 17680 17668
subst 17663 17337 17 17670 17681
mp 17660 17661 17682
intro 17683
mp 17659 4885 17684
intro 17685
gen 17686
mp 699 4885 17687
intro 17688
dne 17689
mp 17655 4885 17690
intro 17691
gen 17692
mp 699 4885 17693
intro 17694
dne 17695
intro 17696
intro 17697
gen 17698
gen 17699
gen 17700
mp 1643 17651 17701
intro 17702
= 25 17
imp 17704 89
all 17705
imp 17706 89
= 134 133
imp 17708 89
all 17709
imp 17710 89
imp 769 1402
all 17712
imp 17713 89
imp 726 17714
imp 17715 89
imp 17716 89
imp 879 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 17711 17722
= 25 148
imp 17724 89
all 17725
imp 17726 89
imp 17727 1632
all 17728
spec 1635 5 4885
spec 17729 5 17730
spec 17723 1 17731
spec 107 5 4885
mp 17707 17732 17733
gen 17734
gen 17735
mp 1638 17703 17736
intro 17737
= 25 308
imp 17739 89
all 17740
imp 17741 89
imp 17742 1632
all 17743
all 17744
imp 1635 17745
all 17746
= 25 0
imp 17748 89
all 17749
imp 17750 89
imp 17751 1632
all 17752
all 17753
ind 1635
imp 813 1338
all 17756
imp 17757 89
imp 92 17758
imp 17759 89
imp 17760 89
imp 726 17761
imp 17762 89
spec 1630 1 4885
= 70 17
imp 17765 89
all 17766
imp 17767 89
imp 813 813
imp 726 17769
all 17770
imp 17771 89
imp 17768 17772
imp 17773 89
imp 17774 89
imp 1297 17775
imp 17776 89
spec 1336 5 4885
mp 17751 17778 4885
subst 1383 5 0 17779 14349
spec 1346 1 4885
subst 17777 0 5 17780 17781
mp 17763 17764 17782
intro 17783
intro 17784
gen 17785
gen 17786
mp 17754 17755 17787
imp 1362 1323
= 1365 17
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 820 17794
imp 17795 89
imp 875 17796
imp 17797 89
imp 17789 17798
imp 17799 89
imp 17800 89
all 17801
spec 1400 1 4885
spec 1399 5 17803
imp 1623 89
all 17805
imp 17806 89
imp 1506 89
all 17808
= 25 371
imp 17810 89
all 17811
imp 17812 89
imp 17813 1632
= 25 473
imp 17815 89
all 17816
imp 17817 89
imp 17818 1632
all 17819
spec 17820 1 4885
spec 17814 17 17821
= 7 369
imp 17823 89
all 17824
imp 17825 89
spec 710 1 4885
spec 709 133 17827
= 134 369
imp 17829 89
all 17830
imp 17831 89
imp 941 207
imp 1603 17833
= 503 17
imp 17835 89
all 17836
imp 17837 89
= 503 5
imp 17839 89
all 17840
imp 17841 89
imp 129 17842
imp 17838 17843
all 17844
spec 146 214 4885
spec 17845 17 17846
spec 17834 308 17847
mp 17797 4885 4885
intro 17849
intro 17850
mp 17799 4885 17851
intro 17852
dne 17853
= 0 17
imp 17855 89
= 2 133
imp 17857 89
all 17858
imp 17859 89
spec 14364 17 14365
spec 112 17 4885
mp 17860 17861 17862
subst 212 0 17 4885 14386
mp 1362 4885 17864
intro 17865
mp 17856 17863 17866
mp 875 17854 17867
mp 820 4885 4885
intro 17869
intro 17870
mp 17795 17868 17871
intro 17872
dne 17873
mp 820 17848 17874
mp 17832 17875 4885
mp 17826 17828 17876
mp 765 17822 17877
imp 1670 1490
all 17879
imp 17880 89
imp 879 17881
imp 17882 89
imp 17883 89
imp 769 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
spec 17887 1 4885
= 17 133
imp 6780 17891
+ 1154 133
= 17893 148
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 1548 17898
imp 17899 89
imp 14320 17900
imp 17901 89
imp 17892 17902
imp 17903 89
imp 1670 726
imp 879 17905
all 17906
imp 17907 89
imp 769 17908
imp 17909 89
imp 17910 89
imp 813 17911
imp 17912 89
imp 17913 17886
imp 17904 17914
= 5 148
imp 7309 17916
= 296 473
imp 17918 89
all 17919
imp 17920 89
+ 1217 17
= 17922 371
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
imp 661 17927
imp 17928 89
imp 17921 17929
imp 17930 89
imp 17917 17931
imp 17932 89
imp 9493 726
imp 813 17934
all 17935
imp 17936 89
imp 1670 17937
imp 17938 89
imp 17939 89
imp 726 17940
imp 17941 89
imp 9493 17905
all 17943
imp 17944 89
imp 769 17945
imp 17946 89
imp 17947 89
imp 1670 17948
imp 17949 89
imp 17942 17950
imp 17933 17951
all 17952
= 473 0
imp 17954 1598
+ 13280 17
= 17956 133
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
imp 535 17961
imp 17962 89
imp 3548 17963
imp 17964 89
imp 17955 17965
imp 17966 89
imp 17307 726
imp 813 17968
all 17969
imp 17970 89
imp 9493 17971
imp 17972 89
imp 17973 89
imp 726 17974
imp 17975 89
imp 17307 1411
all 17977
imp 17978 89
imp 813 17979
imp 17980 89
imp 17981 89
imp 9493 17982
imp 17983 89
imp 17976 17984
imp 17967 17985
all 17986
all 17987
spec 1628 133 4885
spec 17988 17 17989
spec 17953 5 17990
spec 17915 1 17991
mp 1615 17992 4885
mp 1506 17993 4885
mp 1623 17890 17994
intro 17995
mp 17889 4885 17996
intro 17997
gen 17998
mp 17809 17878 17999
intro 18000
dne 18001
mp 17807 4885 18002
intro 18003
gen 18004
mp 17802 17804 18005
intro 18006
dne 18007
mp 1632 4885 18008
intro 18009
subst 17777 0 5 17401 17781
mp 17763 17764 18011
intro 18012
mp 1632 4885 18013
intro 18014
mp 17125 18010 18015
intro 18016
dne 18017
intro 18018
gen 18019
gen 18020
intro 18021
gen 18022
mp 17747 17788 18023
mp 1636 17738 18024
intro 18025
imp 769 17905
all 18027
imp 18028 89
imp 769 18029
imp 18030 89
imp 18031 89
imp 879 18032
imp 18033 89
imp 18034 17886
imp 1670 1402
all 18036
imp 18037 89
imp 726 18038
imp 18039 89
imp 18040 89
imp 769 18041
imp 18042 89
imp 813 17905
all 18044
imp 18045 89
imp 769 18046
imp 18047 89
imp 18048 89
imp 726 18049
imp 18050 89
imp 18043 18051
all 18052
spec 1422 17 4885
spec 18053 133 18054
spec 18035 1 18055
+ 148 1154
= 1163 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
+ 148 1215
+ 371 1217
= 18065 18066
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 17913 18034
imp 18073 18074
+ 371 13278
+ 133 13280
= 18076 18077
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 769 17934
all 18085
imp 18086 89
imp 1670 18087
imp 18088 89
imp 18089 89
imp 879 18090
imp 18091 89
imp 18092 17942
imp 18084 18093
all 18094
+ 133 4981
= 14056 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 879 17968
all 18104
imp 18105 89
imp 9493 18106
imp 18107 89
imp 18108 89
imp 813 18109
imp 18110 89
imp 18111 17976
imp 18103 18112
all 18113
all 18114
spec 1511 133 4885
spec 18115 5 18116
spec 18095 17 18117
spec 18075 1 18118
imp 6780 1363
+ 1154 5
= 18121 148
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 1558 18126
imp 18127 89
imp 14320 18128
imp 18129 89
imp 18120 18130
imp 18131 89
= 3143 18066
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18132 18139
= 1 148
imp 1382 18141
= 1385 371
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 365 18147
imp 18148 89
imp 649 18149
imp 18150 89
imp 18142 18151
imp 18152 89
+ 473 696
= 1283 18154
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18153 18161
all 18162
spec 1595 17 4885
spec 18163 133 18164
spec 18140 5 18165
mp 1615 18166 4885
mp 18064 18119 18167
mp 1506 18168 4885
mp 1498 18056 18169
intro 18170
intro 18171
gen 18172
gen 18173
gen 18174
gen 18175
mp 1629 18026 18176
intro 18177
imp 1362 212
= 14276 148
imp 18180 89
imp 1517 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 875 18186
imp 18187 89
imp 18179 18188
imp 18189 89
imp 18190 89
all 18191
= 1348 371
imp 18193 89
imp 820 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 649 18199
imp 18200 89
imp 1535 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
spec 1543 17 4885
spec 18206 5 18207
+ 371 1455
= 1454 18209
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
spec 18214 1 4885
+ 5 70
* 17 0
+ 133 18219
= 18218 18220
spec 1587 0 4885
= 1283 1
+ 169 17
= 18224 1
* 133 0
+ 148 18226
= 1 18227
= 18227 1
+ 133 0
add0 133
law 18231
= 18227 149
refl 18220
law 18234
subst 18233 18219 0 14379 18235
subst 18229 18230 133 18232 18236
subst 18228 18220 133 18237 18235
= 5 133
imp 1362 18239
+ 696 17
= 18241 148
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
imp 1026 18246
imp 18247 89
imp 875 18248
imp 18249 89
imp 18240 18250
imp 18251 89
imp 1597 1382
= 168 371
imp 18254 89
imp 1558 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
imp 761 18260
imp 18261 89
imp 18253 18262
imp 18263 89
imp 1597 18141
+ 1455 5
= 18266 371
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 1517 18271
imp 18272 89
imp 761 18273
imp 18274 89
imp 18265 18275
imp 18276 89
imp 18277 18180
imp 18264 18278
imp 6780 1382
= 7 473
imp 18281 89
all 18282
imp 18283 89
+ 17286 1
= 18285 473
imp 18286 89
imp 18284 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 14320 18292
imp 18293 89
imp 18280 18294
imp 18295 89
= 1 371
imp 6780 18297
= 18121 473
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
imp 1558 18303
imp 18304 89
imp 14320 18305
imp 18306 89
imp 18298 18307
imp 18308 89
imp 18309 1560
imp 18296 18310
all 18311
= 1518 479
imp 18313 89
imp 1517 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
imp 875 18319
imp 18320 89
imp 1513 18321
imp 18322 89
= 1 473
imp 1362 18324
= 1365 479
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 820 18330
imp 18331 89
imp 875 18332
imp 18333 89
imp 18325 18334
imp 18335 89
= 1348 473
imp 18336 18337
imp 18323 18338
all 18339
all 18340
spec 1583 133 4885
spec 18341 17 18342
spec 18312 1 18343
spec 18279 5 18344
mp 18190 18345 4885
mp 18252 18346 4885
subst 18225 133 18220 18238 18347
+ 13317 5
= 1 18224
= 18224 42
refl 1385
law 18352
subst 18351 70 13317 17063 18353
subst 18350 1385 18349 18354 18353
+ 5 13317
spec 13306 13317 13307
= 1283 25
refl 18218
law 18359
subst 18358 70 13317 17063 18360
subst 18223 18356 18349 18357 18361
subst 18223 18349 1385 18355 18362
subst 18223 1385 18220 18348 18363
mp 18221 18222 18364
intro 18365
mp 1589 18217 18366
intro 18367
mp 18216 4885 18368
intro 18369
gen 18370
mp 18192 18208 18371
intro 18372
dne 18373
intro 18374
gen 18375
gen 18376
gen 18377
mp 1596 18178 18378
intro 18379
imp 1597 1362
+ 1549 1
= 18382 371
imp 18383 89
imp 1558 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 761 18389
imp 18390 89
imp 18381 18391
imp 18392 89
imp 18277 1522
imp 18393 18394
imp 761 18395
imp 18309 1563
imp 18296 18397
imp 14320 18398
all 18399
imp 18337 89
imp 820 18401
imp 18402 89
imp 18336 18403
imp 18323 18404
imp 875 18405
all 18406
all 18407
spec 1577 133 4885
spec 18408 17 18409
spec 18400 5 18410
spec 18396 1 18411
mp 875 18412 17867
mp 1529 18413 4885
mp 1376 18414 4885
mp 1349 4885 4885
intro 18416
intro 18417
mp 1351 18415 18418
intro 18419
dne 18420
mp 1349 4885 18421
intro 18422
= 840 1
mp 1364 4885 4885
intro 18425
intro 18426
mp 1375 4885 18427
intro 18428
dne 18429
mp 1362 18430 4885
spec 3 1 4885
= 840 13
= 750 1
* 0 5
spec 49 5 4885
= 750 13317
subst 18437 17 0 4885 16952
subst 18434 18435 0 18436 18438
refl 1348
law 18440
subst 18433 69 0 18439 18441
subst 18424 2 1 18432 18442
subst 18424 1 133 18431 18443
mp 1349 4885 18444
intro 18445
mp 1653 18423 18446
intro 18447
dne 18448
intro 18449
intro 18450
gen 18451
gen 18452
gen 18453
gen 18454
mp 1584 18380 18455
intro 18456
mp 1526 4885 4885
intro 18458
intro 18459
mp 1528 4885 18460
intro 18461
dne 18462
mp 875 18463 4885
= 840 148
imp 18465 89
imp 1603 18466
imp 18467 89
= 1604 371
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 1603 18473
imp 18474 89
imp 1548 18470
imp 18476 89
+ 3304 1
= 18478 473
imp 18479 89
imp 18284 18480
imp 18481 89
imp 1598 89
imp 7259 18483
+ 1549 5
= 18485 371
imp 18486 89
imp 893 18487
imp 18488 89
= 503 473
imp 18490 89
all 18491
imp 18492 89
+ 3304 17
= 18494 473
imp 18495 89
imp 18493 18496
imp 18497 89
+ 1152 1
= 18499 473
imp 18500 89
imp 18284 18501
imp 18502 89
= 148 5
imp 18504 288
imp 18505 89
imp 18503 18506
imp 18498 18507
= 370 479
imp 18509 89
all 18510
imp 18511 89
+ 13379 133
= 18513 479
imp 18514 89
imp 18512 18515
imp 18516 89
= 7 479
imp 18518 89
all 18519
imp 18520 89
+ 1215 1
= 18522 479
imp 18523 89
imp 18521 18524
imp 18525 89
imp 7267 7260
imp 18527 89
imp 18526 18528
imp 18517 18529
all 18530
+ 3296 17
= 18532 536
imp 18533 89
imp 1877 18534
imp 18535 89
= 7 536
imp 18537 89
all 18538
imp 18539 89
+ 13278 1
= 18541 536
imp 18542 89
imp 18540 18543
imp 18544 89
imp 18545 7280
imp 18536 18546
all 18547
all 18548
* 536 133
+ 18550 17
= 18551 1009
imp 18552 89
imp 3417 18553
imp 18554 89
= 7 1009
imp 18556 89
all 18557
imp 18558 89
+ 13487 1
= 18560 1009
imp 18561 89
imp 18559 18562
imp 18563 89
imp 18564 290
imp 18555 18565
all 18566
all 18567
all 18568
= 1550 1752
imp 18570 89
imp 1548 18571
imp 18572 89
= 1559 1752
imp 18574 89
imp 1558 18575
imp 18576 89
imp 18577 290
imp 18573 18578
all 18579
all 18580
all 18581
all 18582
spec 1570 371 4885
spec 18583 148 18584
spec 18569 133 18585
spec 18549 5 18586
spec 18531 1 18587
spec 18508 17 18588
mp 18489 18589 4885
mp 18477 18590 4885
mp 1598 4885 4885
intro 18592
intro 18593
mp 18484 18591 18594
intro 18595
dne 18596
subst 18482 5 17 18597 4885
intro 18598
mp 1548 4885 4885
mp 18469 18600 4885
intro 18601
mp 18477 18599 18602
mp 1554 4885 18603
intro 18604
gen 18605
mp 18471 4885 18606
intro 18607
dne 18608
intro 18609
mp 18472 4885 4885
intro 18611
intro 18612
mp 18474 4885 18613
intro 18614
dne 18615
mp 18472 18610 18616
intro 18617
mp 1603 4885 4885
intro 18619
intro 18620
mp 18474 4885 18621
intro 18622
dne 18623
mp 1603 18618 18624
intro 18625
imp 1597 17916
imp 761 18475
imp 18628 89
imp 18627 18629
mp 18628 4885 4885
intro 18631
intro 18632
mp 18630 4885 18633
intro 18634
dne 18635
mp 761 18636 4885
mp 18475 18626 18637
intro 18638
mp 1519 4885 4885
intro 18640
intro 18641
mp 1521 4885 18642
intro 18643
dne 18644
mp 1519 18639 18645
intro 18646
mp 1517 4885 4885
intro 18648
intro 18649
mp 1521 4885 18650
intro 18651
dne 18652
mp 1517 18647 18653
intro 18654
mp 1522 18655 4885
mp 18468 4885 18656
intro 18657
gen 18658
mp 1524 18464 18659
intro 18660
dne 18661
intro 18662
intro 18663
intro 18664
gen 18665
gen 18666
gen 18667
gen 18668
mp 1578 18457 18669
intro 18670
= 371 214
imp 18672 89
all 18673
spec 301 148 4885
= 296 308
imp 18676 89
all 18677
imp 18678 89
= 296 369
imp 18680 89
all 18681
imp 18682 89
= 370 5
imp 18684 89
all 18685
imp 18686 89
imp 18687 300
imp 18683 18688
spec 7048 189 7049
spec 18689 148 18690
imp 112 306
spec 196 0 4885
spec 18692 17 18693
mp 17860 18694 17862
mp 18679 18691 18695
intro 18600
intro 18697
mp 1553 4885 18698
intro 18699
dne 18700
mp 1548 18696 18701
mp 14320 18675 18702
= 148 17
imp 286 89
imp 18704 18705
imp 18706 89
= 370 6
imp 18708 89
all 18709
imp 18710 89
* 214 148
+ 18712 133
= 18713 473
imp 18714 89
imp 18711 18715
imp 18716 89
* 214 17
+ 18718 5
= 18719 473
imp 18720 89
imp 194 18721
imp 18722 89
= 134 371
imp 18724 89
all 18725
imp 18726 89
= 8 473
imp 18728 89
all 18729
imp 18730 89
imp 18731 16191
imp 16173 18732
spec 235 148 4885
spec 18733 17 18734
= 503 189
imp 18736 89
all 18737
imp 18738 89
* 6 133
+ 18740 17
= 18741 479
+ 58 148
= 18743 479
imp 18744 765
imp 18742 18745
imp 18739 18746
= 370 308
imp 18748 89
all 18749
imp 18750 89
* 189 5
+ 18752 133
= 18753 536
* 189 1
+ 18755 371
= 18756 536
imp 18757 225
imp 18754 18758
imp 18751 18759
all 18760
= 2764 369
imp 18762 89
all 18763
imp 18764 89
+ 16117 148
= 18766 1009
= 396 1009
imp 18768 225
imp 18767 18769
imp 18765 18770
all 18771
all 18772
= 378 1752
= 381 1752
imp 18775 225
imp 18774 18776
imp 376 18777
all 18778
all 18779
all 18780
= 378 1952
= 381 1952
imp 18783 225
imp 18782 18784
imp 376 18785
all 18786
all 18787
all 18788
all 18789
spec 390 473 4885
spec 18790 1 18791
spec 18781 5 18792
spec 18773 133 18793
spec 18761 17 18794
spec 18747 148 18795
mp 194 18796 4885
mp 18720 18797 4885
mp 18714 18798 4885
mp 16150 18735 18799
= 2764 189
imp 18801 89
all 18802
imp 18803 89
* 6 371
+ 18805 148
= 18806 479
+ 58 17
= 18808 479
imp 18809 18731
imp 18807 18810
imp 18804 18811
= 14407 308
imp 18813 89
all 18814
imp 18815 89
+ 18752 371
= 18817 536
+ 18755 133
= 18819 536
imp 18820 225
imp 18818 18821
imp 18816 18822
all 18823
= 3549 369
imp 18825 89
all 18826
imp 18827 89
+ 16117 473
= 18829 1009
imp 18830 18769
imp 18828 18831
all 18832
all 18833
spec 18781 133 18792
spec 18834 5 18835
spec 18824 148 18836
spec 18812 17 18837
mp 18711 18838 4885
mp 18714 18839 4885
mp 18720 18840 4885
mp 18727 18800 18841
mp 18704 4885 18842
+ 18712 5
= 18713 18844
+ 1 148
= 18846 42
imp 18847 18704
+ 1 371
= 18849 13
imp 18850 7267
all 18851
spec 46 133 4885
spec 18852 5 18853
spec 18848 18712 18854
= 18806 1
= 18741 18808
refl 148
law 18858
subst 18297 148 17 18842 18859
refl 18719
law 18861
subst 18857 17 148 18860 18862
= 1 18741
subst 18864 18719 473 4885 18862
subst 6777 18719 18844 18863 18865
subst 18856 473 18844 18866 4885
mp 18845 18855 18867
mp 286 18843 18868
intro 18869
intro 18870
mp 18720 4885 4885
intro 18872
intro 18873
mp 18722 4885 18874
intro 18875
dne 18876
mp 18720 18871 18877
intro 18878
mp 194 4885 4885
intro 18880
intro 18881
mp 18722 4885 18882
intro 18883
dne 18884
mp 194 18879 18885
intro 18886
+ 583 17
= 18888 479
imp 18889 89
imp 17842 18890
imp 18891 89
subst 18892 371 214 4885 4885
mp 18723 18887 18893
intro 18894
mp 18714 4885 4885
intro 18896
intro 18897
mp 18716 4885 18898
intro 18899
dne 18900
mp 18714 18895 18901
intro 18902
mp 18711 4885 4885
intro 18904
intro 18905
mp 18716 4885 18906
intro 18907
dne 18908
mp 18711 18903 18909
intro 18910
= 2764 5
imp 18912 89
all 18913
imp 18914 89
+ 16064 148
= 18916 479
imp 18917 89
imp 18915 18918
imp 18919 89
subst 18920 371 214 4885 4885
mp 18717 18911 18921
mp 18707 4885 18922
intro 18923
gen 18924
mp 18674 18703 18925
intro 18926
dne 18927
intro 18928
intro 18929
gen 18930
gen 18931
gen 18932
gen 18933
gen 18934
gen 18935
mp 1571 18671 18936
intro 18937
= 1348 148
imp 18939 89
imp 820 18940
imp 18941 89
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
imp 300 18948
spec 1360 5 4885
spec 18949 1 18950
mp 212 4885 14387
intro 18952
mp 14362 14368 18953
mp 300 18951 18954
imp 18192 89
imp 1597 212
imp 1563 89
all 18958
imp 18959 89
imp 761 18960
imp 18961 89
imp 18957 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
spec 18965 5 4885
imp 1522 18393
imp 1563 18296
all 18970
imp 18403 18323
all 18972
all 18973
spec 1533 133 4885
spec 18974 17 18975
spec 18971 5 18976
spec 18969 1 18977
mp 1352 18978 4885
mp 1529 18968 18979
intro 18980
mp 18967 4885 18981
intro 18982
gen 18983
mp 1354 4885 18984
intro 18985
dne 18986
mp 18956 4885 18987
intro 18988
gen 18989
mp 1357 18955 18990
intro 18991
dne 18992
mp 1542 4885 18993
intro 18994
= 0 0
imp 212 18996
+ 13213 1
= 18998 17
imp 18999 89
imp 365 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 300 19005
imp 19006 89
imp 18997 19007
imp 19008 89
spec 1540 0 4885
intro 14386
mp 18997 4885 19011
spec 14370 1 14371
mp 300 19013 4885
mp 14361 19014 14377
intro 19015
dne 19016
intro 19017
mp 19006 19012 19018
intro 19019
mp 19009 19010 19020
intro 19021
mp 1542 4885 19022
intro 19023
mp 213 18995 19024
intro 19025
dne 19026
gen 19027
gen 19028
mp 1544 18938 19029
intro 19030
spec 14370 17 14371
= 296 189
imp 19033 89
all 19034
imp 19035 89
imp 207 300
imp 19036 19037
spec 7048 214 7049
spec 19038 17 19039
spec 18692 1 18693
mp 112 19041 14367
mp 306 19040 19042
mp 1351 4885 17871
intro 19044
dne 19045
mp 820 19043 19046
mp 875 19032 19047
subst 1363 17 0 4885 16269
mp 17855 19048 19049
intro 19050
dne 19051
intro 19052
mp 1513 4885 19053
spec 1523 1 4885
mp 1352 19055 4885
intro 19056
intro 19057
mp 1526 19054 19058
intro 19059
intro 19060
gen 19061
gen 19062
gen 19063
gen 19064
mp 1534 19031 19065
intro 19066
+ 133 69
+ 0 70
= 19068 19069
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
spec 1451 1 4885
spec 1450 5 19077
+ 148 69
= 19079 19069
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
+ 148 70
= 19068 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
all 19092
imp 19093 89
+ 148 169
+ 371 696
= 19095 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
+ 371 169
= 19104 1284
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
= 19095 1284
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 19111 19118
imp 19103 19119
+ 371 1453
= 19121 1465
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
= 19121 1456
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
imp 1463 19135
imp 19128 19136
all 19137
spec 1183 1 4885
spec 1182 5 19139
spec 19138 17 19140
spec 19120 0 19141
+ 133 70
= 19079 19143
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
= 1283 19096
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19111 19157
spec 1475 1 4885
spec 1474 17 19159
spec 19158 5 19160
= 70 371
imp 19162 89
all 19163
imp 19164 89
= 1216 1227
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 19111
imp 19165 19173
= 696 473
imp 19175 89
all 19176
imp 19177 89
+ 17 13280
= 14048 19179
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 19186 1463
imp 19178 19187
all 19188
spec 1485 1 4885
spec 1484 133 19190
spec 19189 17 19191
spec 19174 5 19192
mp 1495 4885 4885
intro 19194
intro 19195
mp 1497 4885 19196
intro 19197
dne 19198
mp 879 4885 4885
intro 19200
intro 19201
mp 1494 19199 19202
intro 19203
dne 19204
mp 879 19193 19205
mp 1162 19206 4885
mp 19150 19161 19207
mp 19094 19142 19208
spec 1488 1 4885
spec 1487 17 19210
mp 813 4885 4885
intro 19212
intro 19213
mp 1497 4885 19214
intro 19215
dne 19216
mp 813 19211 19217
mp 19086 19209 19218
mp 19076 19078 19219
mp 726 4885 19220
mp 879 4885 19205
imp 1670 813
imp 769 19223
all 19224
imp 19225 89
imp 19165 19226
imp 19227 89
imp 19228 89
imp 17077 19229
mp 19228 4885 4885
intro 19231
intro 19232
mp 19230 4885 19233
intro 19234
dne 19235
mp 19225 4885 4885
intro 19237
intro 19238
mp 19227 19236 19239
intro 19240
dne 19241
spec 19224 1 19242
+ 371 69
= 19244 19069
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
all 19249
imp 19250 89
spec 1450 133 19077
= 19244 19087
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
all 19257
imp 19258 89
+ 473 169
= 19260 19096
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
= 19260 1284
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 19111 19274
imp 19267 19275
+ 479 1453
= 19277 1465
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
= 19277 1456
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
imp 1463 19291
imp 19284 19292
all 19293
spec 1182 133 19139
spec 19294 17 19295
spec 19276 0 19296
+ 371 70
= 19079 19298
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
spec 19158 133 19160
= 70 473
imp 19307 89
all 19308
imp 19309 89
= 18076 19179
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 19111
imp 19310 19318
= 696 479
imp 19320 89
all 19321
imp 19322 89
imp 14071 1463
imp 19323 19324
all 19325
spec 1484 148 19190
spec 19326 17 19327
spec 19319 133 19328
mp 769 19329 4885
+ 473 13278
= 19331 19179
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
+ 473 13280
= 13279 19339
imp 19340 89
all 19341
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
imp 19338 19346
= 13488 18096
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 14071 19354
all 19355
spec 1475 148 4885
spec 19356 133 19357
spec 19347 17 19358
mp 1225 19359 4885
mp 18073 19330 19360
mp 19305 19306 19361
mp 19259 19297 19362
mp 813 19211 4885
mp 19086 19363 19364
mp 19251 19252 19365
mp 879 19243 19366
mp 769 19367 4885
intro 19368
intro 19369
gen 19370
mp 1500 19222 19371
intro 19372
mp 1503 19221 19373
intro 19374
intro 19375
intro 19376
gen 19377
gen 19378
gen 19379
gen 19380
mp 1512 19067 19381
intro 19382
+ 0 1455
= 1454 19384
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
+ 17 18226
= 19392 1442
imp 19393 89
all 19394
imp 19395 89
spec 19389 0 4885
+ 5 18219
= 19398 19069
spec 19394 1 4885
= 19392 1
+ 0 169
= 1 19402
= 19402 1
+ 0 13317
spec 3 13317 4885
= 19402 2
refl 19069
law 19408
subst 19407 70 13317 17063 19409
subst 19404 19405 13317 19406 19410
subst 19403 19069 13317 19411 19409
subst 14344 13317 19069 19412 17063
subst 17062 70 5 4885 17065
subst 287 70 19069 19413 19414
add0 5
law 19416
= 19392 25
refl 19398
law 19419
subst 19418 18219 0 14379 19420
subst 19401 13348 5 19417 19421
subst 19401 5 19069 19415 19422
mp 19399 19400 19423
intro 19424
mp 19396 19397 19425
intro 19426
mp 19391 4885 19427
intro 19428
gen 19429
mp 1296 4885 19430
intro 19431
dne 19432
intro 19433
gen 19434
gen 19435
mp 1489 19383 19436
intro 19437
+ 133 1217
= 18065 19439
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
all 19444
imp 19445 89
+ 148 13280
= 18076 19447
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
+ 473 13487
+ 371 4981
= 19455 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
* 479 750
+ 371 19464
= 19465 19447
imp 19466 89
all 19467
imp 19468 89
spec 19461 69 4885
* 473 69
+ 148 19471
* 473 70
+ 133 19473
= 19472 19474
spec 19467 70 4885
= 19465 1
* 17293 5
+ 148 19478
* 479 133
* 19480 17
+ 371 19481
= 19482 1
+ 371 17293
= 19484 1
= 18065 1
+ 133 17294
* 19480 5
+ 148 19488
= 19489 1
* 1 16211
+ 19491 133
* 479 169
+ 148 19493
= 1 19494
= 19494 1
+ 133 19491
= 149 18846
spec 15 133 4885
spec 19498 19491 19499
= 19494 149
= 19493 1
* 473 13317
* 479 17172
= 19504 1
* 1 17293
* 5 19480
= 19507 59
* 1 479
= 13280 19509
spec 66 473 4885
spec 19510 17 19511
refl 19506
law 19513
subst 19508 17293 16211 19512 19514
* 16101 17
* 480 1
* 5 13280
= 19517 19518
spec 85 473 17574
spec 19519 17 19520
* 1217 17
* 13278 133
= 19523 583
spec 19510 1 19511
refl 19522
law 19526
subst 19524 1217 16101 19525 19527
= 1 19523
* 13278 1
* 479 59
= 19530 19531
* 13487 1
* 536 59
= 19533 19534
all 19535
spec 86 473 4885
spec 19536 1 19537
spec 19532 17 19538
subst 19529 19522 19503 19539 19527
subst 19505 19522 19516 19528 19540
subst 19505 19516 19506 19521 19541
subst 19505 19506 19491 19515 19542
= 19493 13280
refl 19473
law 19545
subst 19544 70 13317 17063 19546
subst 19502 19503 19491 19543 19547
refl 19474
law 19549
subst 19501 19473 19491 19548 19550
subst 19496 19497 19492 19500 19551
subst 19495 19474 19492 19552 19550
= 19489 149
= 19488 1
* 16211 1
* 133 479
* 19557 5
= 19558 1
* 17 16101
* 133 480
= 19561 1
* 13317 473
spec 17603 473 17604
* 70 473
* 169 479
= 19566 19509
refl 19565
law 19568
subst 19567 70 13317 17063 19569
= 1 19566
spec 17471 473 17614
subst 19571 19565 19560 19572 19569
subst 19562 19565 19563 19570 19573
subst 19562 19563 19491 19564 19574
* 17 1217
* 133 13278
= 19577 696
refl 19576
law 19579
subst 19578 1217 16101 19525 19580
* 19557 1
* 133 13280
= 19582 19583
spec 17612 473 17613
spec 19584 1 19585
subst 19559 19576 19560 19581 19586
subst 19559 19560 19491 19575 19587
= 19488 64
refl 17294
law 19590
subst 19589 17293 16211 19512 19591
subst 19555 19556 19491 19588 19592
refl 19487
law 19594
subst 19554 17294 19491 19593 19595
subst 19490 19497 19492 19500 19596
subst 19490 19492 19474 19553 19597
+ 148 64
= 18065 19599
= 1 19480
refl 17293
law 19602
subst 19601 17293 371 4885 19603
refl 1155
law 19605
subst 19600 371 17293 19604 19606
subst 19486 19487 19474 19598 19607
subst 19485 1155 19474 19608 4885
+ 371 13317
= 19482 19610
refl 19479
law 19612
subst 19611 17293 371 4885 19613
subst 19483 1153 19474 19609 19614
* 5 16211
+ 19616 148
= 1 19482
+ 148 19616
= 16146 18849
spec 15 148 4885
spec 19620 19616 19621
= 19482 16146
= 19481 1
* 16211 5
* 19557 17
= 19626 1
* 17 599
* 17 479
* 133 19629
= 19630 1
* 16942 473
= 17596 17619
spec 17472 17 17473
spec 19633 473 19634
* 69 473
* 750 479
= 19637 19509
refl 19636
law 19639
subst 19638 69 16942 16945 19640
= 1 19637
= 1644 17551
spec 17612 5 17613
spec 19643 473 19644
subst 19642 19636 19628 19645 19640
subst 19631 19636 19632 19641 19646
subst 19631 19632 19616 19635 19647
* 17 1215
* 479 17
* 133 19650
= 19651 696
spec 19510 5 19511
refl 19649
law 19654
subst 19652 1215 599 19653 19655
spec 19584 5 19585
subst 19627 19649 19628 19656 19657
subst 19627 19628 19616 19648 19658
= 19481 13317
refl 19478
law 19661
subst 19660 17293 16211 19512 19662
subst 19624 19625 19616 19659 19663
subst 19623 19478 19616 19664 19613
subst 19483 19619 19617 19622 19665
subst 19618 19479 19617 19666 19613
= 19465 16146
= 19464 1
* 473 16942
* 479 1201
= 19671 1
* 5 17293
* 17 19480
= 19674 70
refl 19673
law 19676
subst 19675 17293 16211 19512 19677
* 599 17
* 19629 1
* 17 13280
= 19680 19681
spec 17472 473 17473
spec 19682 17 19683
* 1215 17
* 19650 133
= 19686 583
refl 19685
law 19688
subst 19687 1215 599 19653 19689
= 1 19686
* 19650 1
* 479 70
= 19692 19693
spec 19536 5 19537
spec 19694 17 19695
subst 19691 19685 19670 19696 19689
subst 19672 19685 19679 19690 19697
subst 19672 19679 19673 19684 19698
subst 19672 19673 19616 19678 19699
= 19464 13280
refl 19471
law 19702
subst 19701 69 16942 16945 19703
subst 19669 19670 19616 19700 19704
refl 19472
law 19706
subst 19668 19471 19616 19705 19707
subst 19477 19619 19617 19622 19708
subst 19477 19617 19479 19667 19709
subst 19477 19479 19474 19615 19710
mp 19475 19476 19711
intro 19712
mp 19469 19470 19713
intro 19714
mp 19463 4885 19715
intro 19716
gen 19717
mp 1158 4885 19718
intro 19719
dne 19720
mp 19454 4885 19721
intro 19722
gen 19723
mp 1161 4885 19724
intro 19725
dne 19726
mp 19446 4885 19727
intro 19728
gen 19729
mp 1479 4885 19730
intro 19731
dne 19732
intro 19733
intro 19734
gen 19735
gen 19736
gen 19737
gen 19738
mp 1486 19438 19739
intro 19740
spec 18071 1 4885
= 1456 1454
spec 18059 5 4885
+ 148 17286
= 1 19745
refl 1454
law 19747
subst 19746 1454 1456 4885 19748
mp 19743 19744 19749
intro 19750
mp 18061 19742 19751
intro 19752
mp 18073 4885 19753
intro 19754
gen 19755
mp 1459 4885 19756
intro 19757
dne 19758
mp 18064 4885 19759
intro 19760
gen 19761
mp 1462 4885 19762
intro 19763
dne 19764
intro 19765
gen 19766
gen 19767
gen 19768
mp 1476 19741 19769
intro 19770
+ 133 167
= 1455 19772
imp 19773 89
all 19774
imp 19775 89
= 1455 167
imp 19777 89
all 19778
imp 19779 89
+ 148 5
= 1154 19781
imp 19782 89
all 19783
imp 19784 89
= 1154 148
imp 19786 89
all 19787
imp 19788 89
imp 19785 19789
imp 16339 19790
= 1217 18
imp 19792 89
all 19793
imp 19794 89
= 1217 17
imp 19796 89
all 19797
imp 19798 89
imp 19795 19799
imp 16376 19800
all 19801
spec 1440 133 4885
spec 19802 17 19803
spec 19791 169 19804
= 169 169
spec 19778 5 4885
refl 169
law 19808
mp 19806 19807 19809
intro 19810
mp 19780 19805 19811
= 696 1283
spec 19774 1 4885
= 1453 1
= 1 19772
refl 1283
law 19817
subst 19816 1283 1442 4885 19818
+ 0 1453
= 1 19820
= 19820 1
+ 0 583
spec 3 583 4885
= 19820 2
refl 1442
law 19826
subst 19825 696 583 17580 19827
subst 19822 19823 583 19824 19828
subst 19821 1442 583 19829 19827
subst 19815 583 1442 19830 17580
subst 19815 1442 1283 19819 19831
mp 19813 19814 19832
intro 19833
mp 19776 19812 19834
mp 1480 4885 19835
intro 19836
gen 19837
mp 1445 4885 19838
intro 19839
dne 19840
mp 700 4885 19841
intro 19842
gen 19843
mp 1448 4885 19844
intro 19845
dne 19846
intro 19847
gen 19848
gen 19849
mp 1452 19771 19850
intro 19851
+ 5 17
= 696 19853
imp 19854 89
all 19855
imp 19856 89
= 1455 18
imp 19858 89
all 19859
imp 19860 89
imp 19861 3142
imp 17655 19862
= 1154 18
imp 19864 89
all 19865
imp 19866 89
imp 19867 16339
imp 17229 19868
all 19869
spec 1435 17 4885
spec 19870 1 19871
spec 19863 5 19872
mp 1431 19873 4885
spec 13306 1 13307
subst 3142 8 13 19875 4885
mp 19857 19874 19876
intro 19877
intro 19878
gen 19879
gen 19880
gen 19881
mp 1441 19852 19882
intro 19883
= 1455 274
imp 19885 89
all 19886
+ 252 1
= 19888 148
imp 19889 89
all 19890
imp 19891 89
spec 102 148 4885
subst 16376 0 17 19049 19893
intro 19894
= 134 0
imp 19896 89
all 19897
imp 19898 89
spec 1336 17 4885
+ 133 148
+ 19901 1
+ 0 148
= 19902 19903
imp 19904 89
all 19905
imp 19906 89
+ 19781 1
+ 0 5
= 19908 19909
imp 19910 89
all 19911
imp 19912 89
= 149 0
imp 19914 89
all 19915
imp 19916 89
imp 19913 19917
+ 857 1
= 19919 18
imp 19920 89
all 19921
imp 19922 89
= 16146 17
imp 19924 89
all 19925
imp 19926 89
imp 19923 19927
all 19928
spec 187 17 4885
spec 19929 0 19930
spec 19918 133 19931
= 19888 19903
imp 19933 89
all 19934
imp 19935 89
= 19902 252
imp 19937 89
all 19938
imp 19939 89
+ 148 371
+ 19941 1
= 19942 3241
imp 19943 89
all 19944
imp 19945 89
+ 3241 1
= 19947 5
imp 19948 89
all 19949
imp 19950 89
= 19942 5
imp 19952 89
all 19953
imp 19954 89
imp 19951 19955
imp 19946 19956
+ 0 133
+ 371 473
+ 19959 1
= 19960 17
imp 19961 89
all 19962
imp 19963 89
= 19960 5
imp 19965 89
all 19966
imp 19967 89
imp 129 19968
imp 19964 19969
all 19970
+ 17 133
spec 146 19972 4885
spec 19971 274 19973
spec 19957 19958 19974
= 19972 274
= 19901 1
imp 19977 19955
spec 131 19972 4885
spec 19978 274 19979
= 1 252
spec 19498 17 19499
refl 274
law 19983
subst 19981 274 19972 19982 19984
mp 19976 19980 19985
mp 19940 19975 19986
= 149 19903
imp 19988 89
all 19989
imp 19990 89
= 19947 371
imp 19992 89
all 19993
imp 19994 89
= 16146 5
imp 19996 89
all 19997
imp 19998 89
imp 19999 19951
imp 19995 20000
+ 13597 1
= 20002 17
imp 20003 89
all 20004
imp 20005 89
= 20002 5
imp 20007 89
all 20008
imp 20009 89
imp 129 20010
imp 20006 20011
all 20012
spec 146 274 4885
spec 20013 133 20014
spec 20001 19958 20015
mp 19892 20016 4885
= 133 19958
imp 7268 19999
spec 131 133 4885
spec 20019 19958 20020
= 1 19903
spec 3 133 4885
refl 19958
law 20024
subst 20022 19958 133 20023 20025
mp 20018 20021 20026
mp 19991 20017 20027
mp 19936 19987 20028
mp 19907 19932 20029
mp 19899 19900 20030
mp 1362 19895 20031
intro 20032
= 18499 148
imp 20034 89
all 20035
imp 20036 89
= 19888 1152
imp 20038 89
all 20039
imp 20040 89
= 19947 17293
imp 20042 89
all 20043
imp 20044 89
+ 17293 1
= 20046 5
imp 20047 89
all 20048
imp 20049 89
imp 20050 19951
imp 20045 20051
spec 20013 1455 20014
spec 20052 133 20053
= 274 1455
= 252 1
imp 20056 19951
spec 131 274 4885
spec 20057 1455 20058
= 1 1152
refl 1455
law 20061
subst 20060 1455 274 4885 20062
mp 20055 20059 20063
mp 20041 20054 20064
= 18285 148
imp 20066 89
all 20067
imp 20068 89
= 18499 17286
imp 20070 89
all 20071
imp 20072 89
= 20046 13818
imp 20074 89
all 20075
imp 20076 89
+ 13818 1
= 20078 5
imp 20079 89
all 20080
imp 20081 89
imp 20082 20050
imp 20077 20083
+ 19480 1
= 20085 17
imp 20086 89
all 20087
imp 20088 89
= 20085 5
imp 20090 89
all 20091
imp 20092 89
imp 129 20093
imp 20089 20094
all 20095
spec 146 1455 4885
spec 20096 1453 20097
spec 20084 133 20098
= 16160 473
imp 20100 89
all 20101
imp 20102 89
= 20046 1215
imp 20104 89
all 20105
imp 20106 89
imp 129 20107
imp 20103 20108
= 2022 479
imp 20110 89
all 20111
imp 20112 89
+ 19650 1
= 20114 13278
imp 20115 89
all 20116
imp 20117 89
imp 129 20118
imp 20113 20119
all 20120
+ 536 1
= 20122 133
imp 20123 89
all 20124
imp 20125 89
* 536 17
+ 20127 1
= 20128 169
imp 20129 89
all 20130
imp 20131 89
imp 129 20132
imp 20126 20133
all 20134
all 20135
spec 178 148 4885
spec 20136 148 20137
spec 20121 1 20138
spec 20109 5 20139
mp 16241 20140 16260
imp 730 722
spec 227 5 4885
spec 20142 1 20143
mp 221 20144 4885
mp 225 20141 20145
mp 20073 20099 20146
= 1453 133
= 17286 1
imp 20149 20082
spec 131 1453 4885
spec 20150 133 20151
mp 20148 20152 4885
mp 20069 20147 20153
mp 20037 20065 20154
mp 19892 20033 20155
mp 17659 4885 20156
intro 20157
= 1217 148
imp 20159 89
all 20160
imp 20161 89
spec 20160 1 4885
= 18057 252
+ 1 1215
= 20165 18846
= 1215 148
imp 20166 20167
+ 1 19650
= 20169 13
= 19650 5
imp 20170 20171
all 20172
spec 46 1154 4885
spec 20173 133 20174
spec 20168 148 20175
= 1216 1
+ 17286 1154
+ 13818 1215
= 20179 1
* 371 25
* 473 156
= 20182 1
= 20182 1217
refl 20181
law 20185
subst 20184 25 5 4885 20186
subst 20183 1152 252 4885 20187
= 1 20182
* 473 134
+ 13818 1217
= 20190 20191
* 479 8
+ 13278 13280
= 20193 20194
all 20195
spec 74 371 4885
spec 20196 17 20197
spec 20192 1 20198
subst 20189 20181 20178 20199 20186
subst 20180 20181 252 20188 20200
= 1216 20165
= 1 13818
refl 17286
law 20204
subst 20203 17286 148 4885 20205
refl 18057
law 20207
subst 20202 148 17286 20206 20208
subst 20177 20178 252 20201 20209
mp 20164 20176 20210
mp 17656 20163 20211
intro 20212
mp 20162 4885 20213
intro 20214
gen 20215
mp 128 4885 20216
intro 20217
dne 20218
mp 17659 4885 20219
intro 20220
mp 221 20158 20221
intro 20222
dne 20223
mp 17659 4885 20224
intro 20225
gen 20226
mp 19887 4885 20227
intro 20228
dne 20229
mp 17655 4885 20230
intro 20231
gen 20232
mp 699 4885 20233
intro 20234
dne 20235
intro 20236
intro 20237
gen 20238
gen 20239
gen 20240
mp 1436 19884 20241
intro 20242
mp 1407 4885 4885
intro 20244
intro 20245
mp 1409 4885 20246
intro 20247
dne 20248
mp 726 4885 4885
intro 20250
intro 20251
mp 1406 20249 20252
intro 20253
dne 20254
mp 726 4885 20255
mp 1409 4885 19214
intro 20257
dne 20258
mp 813 4885 20259
imp 879 813
imp 769 20261
all 20262
imp 20263 89
imp 16957 20264
imp 20265 89
imp 20266 89
imp 17077 20267
mp 20266 4885 4885
intro 20269
intro 20270
mp 20268 4885 20271
intro 20272
dne 20273
mp 20263 4885 4885
intro 20275
intro 20276
mp 20265 20274 20277
intro 20278
dne 20279
spec 20262 1 20280
mp 879 20281 4885
mp 813 20282 4885
intro 20283
intro 20284
gen 20285
mp 1413 20260 20286
intro 20287
mp 1416 20256 20288
intro 20289
intro 20290
gen 20291
gen 20292
gen 20293
mp 1423 20243 20294
intro 20295
imp 1376 89
all 20297
imp 20298 89
imp 18277 89
all 20300
imp 20301 89
spec 20300 1 4885
imp 1522 18277
imp 1563 18309
all 20305
imp 18403 18336
all 20307
all 20308
spec 1380 133 4885
spec 20309 17 20310
spec 20306 5 20311
spec 20304 1 20312
mp 1352 20313 4885
mp 1376 20303 20314
intro 20315
mp 20302 4885 20316
intro 20317
gen 20318
mp 1354 4885 20319
intro 20320
dne 20321
mp 20299 4885 20322
intro 20323
gen 20324
mp 1357 18955 20325
intro 20326
dne 20327
mp 1399 4885 20328
intro 20329
= 5 5
imp 212 20331
+ 59 17
= 20333 17
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
imp 207 20338
imp 20339 89
imp 300 20340
imp 20341 89
imp 20332 20342
imp 20343 89
spec 1397 5 4885
intro 14349
mp 20332 4885 20346
mp 20341 20347 19018
intro 20348
mp 20344 20345 20349
intro 20350
mp 1399 4885 20351
intro 20352
mp 213 20330 20353
intro 20354
dne 20355
gen 20356
gen 20357
mp 1401 20296 20358
intro 20359
mp 1364 4885 19053
mp 820 4885 19046
spec 1367 5 4885
mp 1351 4885 18418
intro 20364
dne 20365
mp 1349 20363 20366
intro 20367
mp 1369 20362 20368
intro 20369
intro 20370
mp 1373 20361 20371
intro 20372
intro 20373
gen 20374
gen 20375
gen 20376
gen 20377
mp 1381 20360 20378
intro 20379
spec 301 1 4885
mp 300 20381 4885
imp 18186 89
all 20383
imp 20384 89
imp 18199 89
all 20386
imp 20387 89
subst 1383 5 214 4885 14349
= 7 189
imp 20390 89
all 20391
imp 20392 89
+ 18755 5
= 20394 148
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 20393 20399
imp 20400 89
imp 20401 89
all 20402
spec 325 1 4885
spec 324 17 20404
+ 16117 1
= 20406 371
imp 20407 89
imp 17826 20408
imp 20409 89
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
= 7 372
imp 20417 89
all 20418
imp 20419 89
+ 377 1
= 20421 473
imp 20422 89
imp 20420 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
spec 20429 1 4885
imp 395 20396
imp 20433 89
spec 20411 5 4885
mp 395 4885 4885
mp 20395 20436 4885
intro 20437
mp 20434 20435 20438
intro 20439
mp 20413 20432 20440
intro 20441
mp 20431 4885 20442
intro 20443
gen 20444
mp 20397 4885 20445
intro 20446
dne 20447
intro 20448
mp 20398 4885 4885
intro 20450
intro 20451
mp 20400 4885 20452
intro 20453
dne 20454
mp 20398 20449 20455
intro 20456
mp 20393 4885 4885
intro 20458
intro 20459
mp 20400 4885 20460
intro 20461
dne 20462
mp 20393 20457 20463
intro 20464
mp 20401 20465 4885
mp 20416 4885 20466
intro 20467
gen 20468
mp 20403 20405 20469
intro 20470
dne 20471
subst 20388 214 5 20389 20472
mp 20385 4885 20473
intro 20474
gen 20475
mp 217 20382 20476
intro 20477
dne 20478
intro 20479
gen 20480
gen 20481
mp 1361 20380 20482
intro 20483
mp 102 4885 17407
spec 92 1 4885
mp 92 4885 20486
intro 4885
intro 20488
gen 20489
mp 1340 20487 20490
intro 20491
mp 1343 20485 20492
intro 20493
gen 20494
mp 1347 20484 20495
intro 20496
spec 235 1 4885
spec 234 0 20498
mp 1335 20499 4885
mp 112 20500 14367
intro 20501
gen 20502
mp 1337 20497 20503
intro 20504
= 51 1
imp 20506 89
imp 1321 20507
spec 210 51 4885
spec 20508 1 20509
mp 1321 4885 4885
intro 20511
intro 20512
mp 1328 4885 20513
intro 20514
dne 20515
mp 1321 20510 20516
subst 1323 1 51 4885 14376
mp 20506 20517 20518
intro 20519
spec 1316 1 4885
mp 1315 20521 4885
mp 642 20520 20522
intro 20523
intro 20524
gen 20525
mp 1332 20505 20526
intro 20527
spec 1310 1 4885
spec 1309 51 20529
mp 1315 20530 4885
mp 97 20531 17097
intro 20532
gen 20533
mp 1317 20528 20534
intro 20535
imp 722 287
imp 142 20537
spec 235 5 4885
spec 20538 1 20539
imp 213 142
imp 1431 20541
spec 1300 5 4885
spec 20542 1 20543
mp 1297 20544 4885
mp 213 20545 4885
mp 129 20540 20546
spec 1300 1 4885
spec 1299 5 20548
mp 726 20549 4885
mp 17125 20550 4885
mp 225 20547 20551
mp 125 4885 20552
intro 20553
subst 125 0 5 17401 4885
intro 20555
= 48 17
imp 20557 89
all 20558
imp 20559 89
spec 1306 5 4885
subst 813 1 0 4885 4885
mp 20560 20561 20562
mp 1382 20556 20563
subst 1323 1 5 20564 14376
mp 125 4885 20565
intro 20566
mp 213 20554 20567
intro 20568
dne 20569
mp 125 4885 20570
intro 20571
subst 287 0 1 14377 4885
intro 20573
spec 1306 1 4885
subst 726 5 0 4885 4885
mp 1305 20575 20576
mp 212 20574 20577
mp 125 4885 20578
intro 20579
mp 17125 20572 20580
intro 20581
dne 20582
intro 20583
intro 20584
gen 20585
gen 20586
mp 1311 20536 20587
intro 20588
spec 49 1 4885
= 1 18435
refl 48
law 20592
subst 20591 48 5 4885 20593
subst 287 48 0 20590 20594
mp 1382 4885 20595
intro 20596
gen 20597
mp 1304 4885 20598
intro 20599
dne 20600
intro 20601
gen 20602
mp 1307 20589 20603
intro 20604
= 134 169
imp 20606 89
all 20607
imp 20608 89
= 149 167
imp 20610 89
all 20611
imp 20612 89
imp 14292 941
imp 20613 20614
imp 129 19999
imp 19927 20616
all 20617
spec 146 17 4885
spec 20618 70 20619
spec 20615 5 20620
= 149 1453
imp 20622 89
all 20623
imp 20624 89
imp 300 20625
spec 717 17 4885
spec 20626 1 20627
mp 300 20628 18954
mp 20609 20621 20629
mp 1294 14347 4885
mp 14280 20630 20631
intro 20632
= 169 696
subst 20634 1 0 4885 17065
subst 14344 18219 0 14379 20635
subst 287 70 0 20636 19414
mp 1382 4885 20637
intro 20638
mp 213 20633 20639
mp 138 4885 20640
intro 20641
gen 20642
mp 1296 4885 20643
intro 20644
dne 20645
intro 20646
intro 20647
gen 20648
gen 20649
mp 1301 20605 20650
intro 20651
= 19398 18218
imp 20653 89
all 20654
imp 20655 89
spec 1289 0 4885
+ 1 13213
= 20658 20658
spec 20654 0 4885
refl 20658
law 20661
mp 20659 20660 20662
intro 20663
mp 20656 20657 20664
intro 20665
gen 20666
gen 20667
mp 1293 20652 20668
intro 20669
= 51 465
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 463 20675
imp 20676 89
= 51 343
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
imp 332 20682
imp 20683 89
s 17173
+ 20685 1
= 20686 485
imp 20687 89
all 20688
imp 20689 89
+ 490 17173
= 51 20691
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
imp 20690 20696
imp 20697 89
imp 20684 20698
imp 598 20699
all 20700
all 20701
imp 20677 89
imp 20702 20703
imp 20704 89
imp 20705 89
imp 20677 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
spec 1279 51 4885
s 14036
= 457 20713
imp 20714 89
all 20715
imp 20716 89
* 1 20713
+ 20718 51
= 51 20719
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 20717 20724
imp 20725 89
* 189 51
s 20727
= 7 20728
imp 20729 89
all 20730
imp 20731 89
* 1 20728
+ 20733 5
= 51 20734
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
imp 20732 20739
imp 20740 89
s 17172
+ 20742 1
* 483 51
s 20744
= 20743 20745
imp 20746 89
all 20747
imp 20748 89
* 1 20745
+ 20750 17172
= 51 20751
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
imp 20749 20756
imp 20757 89
imp 20741 20758
imp 598 20759
all 20760
all 20761
imp 20726 89
imp 20762 20763
imp 20764 89
imp 20765 89
imp 20726 20766
imp 20767 89
spec 20709 51 4885
+ 456 0
= 20770 20713
spec 20715 0 4885
= 20770 1
+ 51 51
= 1 20713
= 20713 1
= 1 20774
= 20774 1
s 1818
= 20779 214
add0 51
law 20781
refl 20779
law 20783
subst 20780 1818 51 20782 20784
addS 51 0
law 20786
subst 20778 20779 456 20785 20787
refl 20774
law 20789
subst 20777 20774 456 20788 20790
= 20713 214
refl 20713
law 20793
subst 20792 14036 51 14037 20794
subst 20776 456 20774 20791 20795
subst 20775 20713 20774 20796 20794
+ 20774 0
add0 20774
law 20799
= 20770 13346
refl 20770
law 20802
subst 20801 456 20774 20791 20803
subst 20773 20798 20774 20800 20804
subst 20773 20774 20713 20797 20805
mp 20771 20772 20806
intro 20807
mp 20717 4885 20808
* 0 20713
+ 20810 51
= 51 20811
spec 20721 0 4885
= 1 20811
= 20811 1
+ 0 51
spec 3 51 4885
= 20811 7010
= 20810 1
* 0 20774
spec 49 20774 4885
= 20810 48
refl 20810
law 20823
subst 20822 20713 20774 20796 20824
subst 20819 20820 0 20821 20825
refl 20811
law 20827
subst 20818 20810 0 20826 20828
subst 20815 20816 51 20817 20829
subst 20814 20811 51 20830 20828
mp 20812 20813 20831
intro 20832
mp 20723 20809 20833
intro 20834
mp 20726 4885 20835
= 190 17
imp 20837 89
all 20838
imp 20839 89
spec 202 5 4885
= 2 17
imp 20842 89
all 20843
imp 20844 89
= 503 0
imp 20846 89
all 20847
imp 20848 89
imp 112 17842
imp 20849 20850
= 370 17
imp 20852 89
all 20853
imp 20854 89
imp 129 18687
imp 20855 20856
all 20857
spec 146 6 4885
spec 20858 0 20859
spec 20851 5 20860
mp 598 20861 4885
spec 112 5 4885
mp 20845 20862 20863
mp 20840 20841 20864
intro 20865
dne 20866
intro 20867
intro 20868
gen 20869
gen 20870
mp 20762 4885 20871
mp 20726 20872 20835
intro 20873
mp 20765 20836 20874
intro 20875
mp 20768 20769 20876
intro 20877
mp 20711 20712 20878
intro 20879
gen 20880
mp 1282 20670 20881
intro 20882
+ 1549 1215
= 20884 1236
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
+ 1549 1217
= 1235 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
* 473 148
+ 20900 13278
+ 3304 13280
= 20901 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
+ 3304 13278
= 20910 19179
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
= 20901 19179
imp 20918 89
all 20919
imp 20920 89
imp 20921 89
all 20922
imp 20923 89
imp 20917 20924
imp 20909 20925
* 479 371
+ 20927 13487
= 20928 18096
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
= 20928 14028
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 14071 20942
imp 20935 20943
all 20944
+ 148 13544
+ 133 3577
= 20946 20947
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
= 20946 14091
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
imp 14098 20961
imp 20954 20962
all 20963
all 20964
spec 1183 148 4885
spec 20965 169 20966
spec 20945 69 20967
spec 20926 70 20968
+ 371 13280
= 19331 20970
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
+ 17293 13278
+ 17286 13280
= 20978 20979
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
imp 20977 20986
+ 479 13487
= 20988 18096
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
+ 19650 13487
+ 750 4981
= 20996 20997
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 20995 21004
all 21005
+ 167 13544
+ 750 3577
= 21007 21008
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 20954 21015
all 21016
all 21017
spec 1197 148 4885
spec 21018 133 21019
spec 21006 17 21020
spec 20987 5 21021
mp 1225 21022 4885
mp 20899 20969 21023
+ 148 13278
= 21025 18077
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
+ 1199 13278
+ 1201 13280
= 21033 21034
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
all 21039
imp 21040 89
imp 21032 21041
+ 371 13487
= 21043 18096
imp 21044 89
all 21045
imp 21046 89
imp 21047 89
all 21048
imp 21049 89
+ 1680 13487
+ 1201 4981
= 21051 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21050 21059
all 21060
+ 1199 13544
+ 1201 3577
= 21062 21063
imp 21064 89
all 21065
imp 21066 89
imp 21067 89
all 21068
imp 21069 89
imp 20954 21070
all 21071
all 21072
spec 1213 148 4885
spec 21073 5 21074
spec 21061 1 21075
spec 21042 17 21076
mp 1234 21077 4885
mp 20891 21024 21078
intro 21079
intro 21080
gen 21081
gen 21082
gen 21083
gen 21084
gen 21085
mp 1250 20883 21086
intro 21087
+ 1044 1215
+ 16910 1217
= 21089 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
+ 17140 13278
+ 17215 13280
= 21098 21099
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
* 473 750
+ 1044 21107
= 21108 21090
imp 21109 89
all 21110
imp 21111 89
spec 21104 69 4885
+ 1199 17662
+ 1201 17672
= 21114 21115
spec 21110 70 4885
= 21108 1
* 17 1153
* 133 19484
= 21120 1
* 17 1155
* 133 18065
= 21123 1
* 1 1680
+ 21125 1201
* 473 169
+ 16910 21127
= 1 21128
= 21128 1
+ 1201 21125
+ 16910 1
+ 1 16910
= 21132 21133
spec 15 1201 4885
spec 21134 21125 21135
= 21128 21132
= 21127 1
* 371 13317
* 473 17172
= 21140 1
* 1 17286
* 5 13818
= 21143 59
= 1217 16101
spec 66 371 4885
spec 21145 17 21146
refl 21142
law 21148
subst 21144 17286 1680 21147 21149
* 16064 17
* 599 1
* 5 1217
= 21152 21153
spec 85 371 17574
spec 21154 17 21155
* 1154 17
* 1215 133
= 21158 583
spec 21145 1 21146
refl 21157
law 21161
subst 21159 1154 16064 21160 21162
= 1 21158
all 19532
spec 86 371 4885
spec 21165 1 21166
spec 17676 17 21167
subst 21164 21157 21139 21168 21162
subst 21141 21157 21151 21163 21169
subst 21141 21151 21142 21156 21170
subst 21141 21142 21125 21150 21171
= 21127 1217
refl 17672
law 21174
subst 21173 70 13317 17063 21175
subst 21138 21139 21125 21172 21176
refl 21115
law 21178
subst 21137 17672 21125 21177 21179
subst 21130 21131 21126 21136 21180
subst 21129 21115 21126 21181 21179
+ 16064 133
* 17 21183
+ 599 148
* 133 21185
= 21186 1
* 17 16064
+ 21188 1201
* 133 599
+ 21190 16910
= 21191 21133
= 21190 1
* 13317 371
spec 17603 371 17604
* 70 371
* 169 473
= 21197 16101
refl 21196
law 21199
subst 21198 70 13317 17063 21200
= 1 21197
spec 17471 371 17614
subst 21202 21196 21188 21203 21200
subst 21193 21196 21194 21201 21204
subst 21193 21194 21125 21195 21205
refl 21189
law 21207
subst 21192 21188 21125 21206 21208
+ 599 1
* 133 21210
+ 21190 696
= 21211 21212
* 148 8
+ 1453 1455
= 21214 21215
all 21216
spec 74 17 4885
spec 21217 16064 21218
spec 21213 133 21219
subst 21187 21189 21126 21209 21220
= 21123 696
+ 133 16064
spec 19498 16064 19499
= 18065 149
subst 21225 1154 16064 21160 19606
subst 19486 21223 21183 21224 21226
refl 21122
law 21228
subst 21222 1155 21183 21227 21229
subst 21124 21184 21126 21221 21230
subst 21124 21126 21115 21182 21231
= 21120 696
refl 21119
law 21234
subst 21233 1153 1155 4885 21235
subst 21121 21122 21115 21232 21236
* 5 1680
+ 21238 1199
= 1 21120
+ 1251 148
* 17 21241
+ 16211 371
* 133 21243
= 21244 1
* 17 1251
+ 21246 1199
* 133 16211
+ 21248 1044
+ 1 1044
= 21249 21250
= 21248 1
* 16942 371
spec 19633 371 19634
* 69 371
* 750 473
= 21256 16101
refl 21255
law 21258
subst 21257 69 16942 16945 21259
= 1 21256
spec 19643 371 19644
subst 21261 21255 21246 21262 21259
subst 21252 21255 21253 21260 21263
subst 21252 21253 21238 21254 21264
refl 21247
law 21266
subst 21251 21246 21238 21265 21267
* 133 16216
+ 21248 696
= 21269 21270
spec 21217 1251 21218
spec 21271 148 21272
subst 21245 21247 21239 21268 21273
+ 148 1251
spec 19620 1251 19621
= 19484 16146
spec 21145 5 21146
refl 1153
law 21279
subst 21277 1152 1251 21278 21280
subst 19485 21275 21241 21276 21281
subst 21233 1153 21241 21282 21235
subst 21121 21242 21239 21274 21283
subst 21240 21119 21239 21284 21235
+ 1199 21238
+ 1044 1
= 21287 21250
spec 15 1199 4885
spec 21288 21238 21289
= 21108 21287
= 21107 1
* 371 16942
* 473 1201
= 21294 1
* 5 17286
* 17 13818
= 21297 70
refl 21296
law 21299
subst 21298 17286 1680 21147 21300
* 1251 17
= 19556 19576
spec 17472 371 17473
spec 21303 17 21304
* 1152 17
* 17293 133
= 21307 583
refl 21306
law 21309
subst 21308 1152 1251 21278 21310
= 1 21307
= 17294 19473
spec 21165 5 21166
spec 21313 17 21314
subst 21312 21306 21293 21315 21310
subst 21295 21306 21302 21311 21316
subst 21295 21302 21296 21305 21317
subst 21295 21296 21238 21301 21318
= 21107 1217
refl 17662
law 21321
subst 21320 69 16942 16945 21322
subst 21292 21293 21238 21319 21323
refl 21114
law 21325
subst 21291 17662 21238 21324 21326
subst 21118 21286 21239 21290 21327
subst 21118 21239 21119 21285 21328
subst 21118 21119 21115 21237 21329
mp 21116 21117 21330
intro 21331
mp 21112 21113 21332
intro 21333
mp 21106 4885 21334
intro 21335
gen 21336
mp 1158 4885 21337
intro 21338
dne 21339
mp 21097 4885 21340
intro 21341
gen 21342
mp 1161 4885 21343
intro 21344
dne 21345
intro 21346
gen 21347
gen 21348
gen 21349
gen 21350
mp 1214 21088 21351
intro 21352
+ 1113 21107
= 21354 20892
imp 21355 89
all 21356
imp 21357 89
spec 20907 69 4885
+ 167 17662
+ 750 17672
= 21360 21361
spec 21356 70 4885
= 21354 1
* 1153 17
* 19484 133
= 21366 1
* 1155 17
* 18065 133
= 21369 1
+ 1549 21127
= 1 21371
= 21371 1
+ 1 21127
= 21371 21374
refl 21361
law 21376
subst 21375 750 1201 17566 21377
subst 21373 21115 21131 21180 21378
subst 21373 21131 21126 21136 21379
subst 21372 21361 21126 21380 21377
* 21183 17
* 21185 133
= 21383 1
+ 21151 750
* 599 133
+ 21386 1549
= 21387 1
+ 21125 750
* 5 17126
+ 21390 1549
+ 21390 1
= 21391 21392
refl 21389
law 21394
subst 21393 750 1201 17566 21395
+ 1 1549
= 21387 21397
= 21386 1
subst 21399 21142 21125 21150 21156
refl 21385
law 21401
subst 21398 21151 21125 21400 21402
subst 21388 21389 21126 21396 21403
* 21185 1
+ 21152 1455
= 21405 21406
+ 19629 5
* 21408 1
+ 19680 59
= 21409 21410
all 21411
spec 80 16064 4885
spec 21412 133 21413
spec 21407 17 21414
subst 21384 21385 21126 21404 21415
= 21369 583
refl 21368
law 21418
subst 21417 1155 21183 21227 21419
subst 21370 21382 21126 21416 21420
subst 21370 21126 21361 21381 21421
= 21366 583
refl 21365
law 21424
subst 21423 1153 1155 4885 21425
subst 21367 21368 21361 21422 21426
= 1 21366
* 21241 17
* 21243 133
= 21430 1
+ 21302 167
* 16211 133
+ 21433 1113
= 21434 1
+ 21238 167
* 17 17126
+ 21437 1113
+ 21437 1
= 21438 21439
refl 21436
law 21441
subst 21440 167 1199 17455 21442
+ 1 1113
= 21434 21444
= 21433 1
subst 21446 21296 21238 21301 21305
refl 21432
law 21448
subst 21445 21302 21238 21447 21449
subst 21435 21436 21239 21443 21450
* 21243 1
+ 19556 1154
= 21452 21453
+ 19557 5
* 21455 1
+ 19582 59
= 21456 21457
all 21458
spec 80 1251 4885
spec 21459 148 21460
spec 21454 17 21461
subst 21431 21432 21239 21451 21462
subst 21423 1153 21241 21282 21425
subst 21367 21429 21239 21463 21464
subst 21428 21365 21239 21465 21425
+ 1 21107
= 21354 21467
refl 21360
law 21469
subst 21468 167 1199 17455 21470
subst 21364 21114 21286 21327 21471
subst 21364 21286 21239 21290 21472
subst 21364 21239 21365 21466 21473
subst 21364 21365 21361 21427 21474
mp 21362 21363 21475
intro 21476
mp 21358 21359 21477
intro 21478
mp 20909 4885 21479
intro 21480
gen 21481
mp 1158 4885 21482
intro 21483
dne 21484
mp 20899 4885 21485
intro 21486
gen 21487
mp 1161 4885 21488
intro 21489
dne 21490
intro 21491
gen 21492
gen 21493
gen 21494
gen 21495
mp 1198 21353 21496
intro 21497
= 1216 19439
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
= 19331 19447
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
all 21510
imp 21511 89
= 20988 19456
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
+ 536 13544
+ 473 3577
= 21520 21521
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
* 536 154
+ 479 21529
= 21530 19456
imp 21531 89
all 21532
imp 21533 89
spec 21526 156 4885
* 479 156
+ 473 21536
* 479 25
+ 148 21538
= 21537 21539
spec 21532 25 4885
= 21530 1
+ 473 19480
+ 21543 13278
* 536 148
+ 479 21545
+ 21546 20127
= 21547 1
+ 371 19650
+ 21549 13278
+ 473 18550
+ 21551 20127
= 21552 1
+ 18076 19650
+ 473 20127
+ 21555 18550
= 21556 1
+ 19447 19650
+ 21043 18550
= 21559 1
+ 19629 148
+ 19509 21561
* 536 156
+ 371 21563
= 1 21564
= 21564 1
+ 19509 19629
+ 148 21567
* 133 536
+ 537 21569
+ 371 21570
= 21571 1
+ 148 19629
+ 19509 21573
+ 371 21569
+ 537 21575
+ 537 1
= 21576 21577
spec 19620 19629 19621
refl 21574
law 21580
subst 21578 21573 21561 21579 21581
+ 371 21577
+ 537 16146
= 21583 21584
+ 473 8
+ 5 16160
= 21586 21587
all 21588
spec 34 148 4885
spec 21589 19509 21590
spec 21585 19629 21591
subst 21572 21574 21562 21582 21592
= 21564 16146
= 21563 1
* 479 42
+ 5 133
* 536 21597
= 21598 1
+ 13280 19650
+ 13487 18550
= 21601 1
+ 19509 19650
+ 537 18550
= 21604 21577
* 1 536
= 4981 21606
spec 66 479 4885
spec 21607 17 21608
refl 21603
law 21610
subst 21605 19650 19629 21609 21611
+ 1 18550
= 21601 21613
spec 21607 1 21608
refl 21600
law 21616
subst 21614 13280 19509 21615 21617
subst 21602 21603 21567 21612 21618
* 536 8
+ 13487 4981
= 21620 21621
* 1009 8
+ 13544 3577
= 21623 21624
all 21625
spec 74 479 4885
spec 21626 1 21627
spec 21622 17 21628
subst 21599 21600 21567 21619 21629
= 21563 4981
+ 1 133
= 134 21632
spec 15 17 4885
spec 21633 1 21634
refl 21538
law 21636
subst 21631 25 42 21635 21637
subst 21595 21596 21567 21630 21638
refl 21539
law 21640
subst 21594 21538 21567 21639 21641
subst 21566 21568 21562 21593 21642
subst 21565 21539 21562 21643 21641
+ 19509 148
+ 21645 19629
+ 537 371
+ 21647 21569
= 21648 1
+ 21647 1
= 21650 21584
* 17 1009
+ 21652 5
+ 21653 1
+ 21652 8
= 21654 21655
all 21656
spec 23 19509 4885
spec 21657 148 21658
spec 21651 19629 21659
subst 21649 21574 21562 21582 21660
+ 21645 19650
+ 21647 18550
= 21663 21650
refl 21662
law 21665
subst 21664 19650 19629 21609 21666
= 21559 21613
= 21043 1
+ 148 19509
spec 19620 19509 19621
= 21043 16146
refl 19447
law 21673
subst 21672 13280 19509 21615 21674
subst 21669 21670 21645 21671 21675
refl 21558
law 21677
subst 21668 19447 21645 21676 21678
subst 21560 21662 21646 21667 21679
subst 21560 21646 21562 21661 21680
subst 21560 21562 21539 21644 21681
= 21556 21613
refl 21554
law 21684
subst 21683 18076 19447 4885 21685
subst 21557 21558 21539 21682 21686
+ 19629 371
+ 480 21688
= 1 21556
+ 480 371
+ 21691 19629
* 17 536
+ 21693 473
+ 21694 21569
= 21695 1
+ 371 19629
+ 480 21697
+ 473 21569
+ 21693 21699
+ 21693 1
= 21700 21701
+ 1 473
= 16160 21703
spec 15 371 4885
spec 21704 19629 21705
refl 21698
law 21707
subst 21702 21697 21688 21706 21708
+ 21694 1
+ 21693 16160
= 21710 21711
* 133 1009
+ 21713 5
+ 21714 1
+ 21713 8
= 21715 21716
all 21717
spec 23 480 4885
spec 21718 371 21719
spec 21712 19629 21720
subst 21696 21698 21689 21709 21721
+ 21691 19650
+ 21694 18550
= 21724 21710
refl 21723
law 21726
subst 21725 19650 19629 21609 21727
= 21555 1
+ 371 480
spec 21704 480 21705
= 21555 16160
spec 21607 5 21608
refl 18076
law 21734
subst 21732 13278 480 21733 21735
subst 21729 21730 21691 21731 21736
subst 21683 18076 21691 21737 21685
subst 21557 21723 21692 21728 21738
subst 21557 21692 21689 21722 21739
subst 21690 21554 21689 21740 21685
+ 21688 480
+ 21569 473
+ 21743 21693
= 21744 1
+ 19629 21691
+ 21569 21701
+ 21569 1
+ 21693 21748
= 21747 21749
* 148 1009
+ 21751 8
+ 21751 1
+ 5 21753
= 21752 21754
all 21755
spec 34 19629 4885
spec 21756 480 21757
spec 21750 371 21758
+ 19629 21730
+ 473 21693
+ 21569 21761
= 21762 21748
refl 21760
law 21764
subst 21763 21730 21691 21731 21765
+ 21743 1
+ 21569 16160
= 21767 21768
+ 21751 5
+ 21770 1
= 21771 21752
all 21772
spec 23 19629 4885
spec 21773 371 21774
spec 21769 480 21775
subst 21745 21760 21746 21766 21776
subst 21745 21746 21689 21759 21777
+ 21688 13278
+ 21743 20127
= 21780 21767
refl 21779
law 21782
subst 21781 13278 480 21733 21783
+ 1 20127
= 21552 21785
= 21551 1
= 21551 16160
refl 21549
law 21789
subst 21788 19650 19629 21609 21790
subst 21787 21697 21688 21706 21791
refl 21550
law 21793
subst 21786 21549 21688 21792 21794
subst 21553 21779 21742 21784 21795
subst 21553 21742 21689 21778 21796
subst 21553 21689 21554 21741 21797
subst 21553 21554 21539 21687 21798
= 21547 21785
refl 21544
law 21801
subst 21800 21543 21549 4885 21802
subst 21548 21550 21539 21799 21803
+ 19557 473
+ 480 21805
= 1 21547
+ 21805 480
* 148 536
+ 21809 479
+ 21810 21693
= 21811 1
+ 480 473
+ 19557 21813
+ 21809 21701
+ 21809 1
+ 21693 21816
= 21815 21817
* 371 1009
+ 21819 8
+ 21819 1
+ 5 21821
= 21820 21822
all 21823
spec 34 19557 4885
spec 21824 480 21825
spec 21818 473 21826
+ 473 480
+ 19557 21828
+ 479 21693
+ 21809 21830
= 21831 21816
+ 1 479
= 2022 21833
spec 15 473 4885
spec 21834 480 21835
refl 21829
law 21837
subst 21832 21828 21813 21836 21838
+ 21810 1
+ 21809 2022
= 21840 21841
+ 21819 5
+ 21843 1
= 21844 21820
all 21845
spec 23 19557 4885
spec 21846 473 21847
spec 21842 480 21848
subst 21812 21829 21814 21839 21849
subst 21812 21814 21806 21827 21850
+ 21805 13278
+ 21810 20127
= 21853 21840
refl 21852
law 21855
subst 21854 13278 480 21733 21856
= 21546 1
+ 473 19557
spec 21834 19557 21835
= 21546 2022
spec 21607 133 21608
refl 21543
law 21863
subst 21861 19480 19557 21862 21864
subst 21858 21859 21805 21860 21865
subst 21800 21543 21805 21866 21802
subst 21548 21852 21808 21857 21867
subst 21548 21808 21806 21851 21868
subst 21807 21544 21806 21869 21802
+ 480 19557
+ 473 21871
+ 21693 21809
+ 479 21873
= 21874 1
+ 480 21859
+ 479 21809
+ 21693 21877
= 21878 21701
refl 21876
law 21880
subst 21879 21859 21805 21860 21881
+ 479 21701
+ 21693 2022
= 21883 21884
+ 536 8
+ 5 20122
= 21886 21887
all 21888
spec 34 473 4885
spec 21889 480 21890
spec 21885 19557 21891
subst 21875 21876 21806 21882 21892
= 21530 2022
= 21529 1
* 479 21597
+ 17 148
* 536 21897
= 21898 1
+ 13278 19480
+ 20127 21545
= 21901 1
+ 480 19480
+ 21693 21545
= 21904 21701
refl 21903
law 21906
subst 21905 19480 19557 21862 21907
+ 1 21545
= 21901 21909
refl 21900
law 21911
subst 21910 13278 480 21733 21912
subst 21902 21903 21871 21908 21913
* 536 25
+ 20127 4981
= 21915 21916
spec 21626 5 21627
spec 21917 133 21918
subst 21899 21900 21871 21914 21919
= 21529 4981
spec 19498 5 19499
refl 21536
law 21923
subst 21921 156 21597 21922 21924
subst 21895 21896 21871 21920 21925
refl 21537
law 21927
subst 21894 21536 21871 21926 21928
subst 21542 21872 21806 21893 21929
subst 21542 21806 21544 21870 21930
subst 21542 21544 21539 21804 21931
mp 21540 21541 21932
intro 21933
mp 21534 21535 21934
intro 21935
mp 21528 4885 21936
intro 21937
gen 21938
mp 19450 4885 21939
intro 21940
dne 21941
mp 21519 4885 21942
intro 21943
gen 21944
mp 19453 4885 21945
intro 21946
dne 21947
mp 21512 4885 21948
intro 21949
gen 21950
mp 1158 4885 21951
intro 21952
dne 21953
mp 21505 4885 21954
intro 21955
gen 21956
mp 1161 4885 21957
intro 21958
dne 21959
intro 21960
intro 21961
gen 21962
gen 21963
gen 21964
gen 21965
mp 1184 21498 21966
intro 21967
+ 536 474
= 190 21969
imp 21970 89
all 21971
imp 21972 89
imp 21973 1090
all 21974
all 21975
+ 473 369
s 21977
* 21978 5
s 21979
= 1115 21980
imp 21981 89
all 21982
imp 21983 89
* 1 21980
+ 21985 1113
= 17 21986
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
imp 21984 21991
imp 21992 89
imp 21993 89
imp 21976 21994
imp 21995 89
imp 21996 89
imp 472 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 16063 22005
all 22006
imp 1146 22007
all 22008
imp 598 552
all 22010
all 22011
imp 22012 630
imp 22013 89
imp 22014 89
imp 472 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
+ 479 0
= 190 22024
imp 22025 89
all 22026
imp 22027 89
imp 22028 552
all 22029
all 22030
+ 371 0
s 22032
* 22033 5
s 22034
= 13691 22035
imp 22036 89
all 22037
imp 22038 89
* 1 22035
+ 22040 1549
= 17 22041
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
imp 22039 22046
imp 22047 89
imp 22048 89
imp 22031 22049
imp 22050 89
imp 22051 89
imp 472 22052
imp 22053 89
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
imp 22023 22060
all 22061
ind 1146
+ 536 0
= 190 22064
imp 22065 89
all 22066
imp 22067 89
imp 22068 1090
all 22069
all 22070
+ 473 0
s 22072
* 22073 5
s 22074
= 503 22075
imp 22076 89
all 22077
imp 22078 89
* 1 22075
+ 22080 133
= 17 22081
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
imp 22079 22086
imp 22087 89
imp 22088 89
imp 22071 22089
imp 22090 89
imp 22091 89
imp 472 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
= 1 69
imp 598 1090
all 22102
all 22103
imp 22104 630
imp 22105 89
imp 22106 89
imp 472 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
all 22113
imp 22114 89
imp 22115 642
spec 644 133 4885
spec 22116 1 22117
mp 22023 22118 4885
subst 1323 1 51 22119 14376
subst 17765 51 1 22120 13326
subst 22101 59 5 22121 14047
+ 17 0
= 1 18230
add0 17
law 22125
refl 22123
law 22127
subst 22124 22123 17 22126 22128
subst 16143 17 22123 22129 4885
subst 22100 5 59 22122 22130
intro 22131
gen 22132
mp 22062 22063 22133
imp 2421 13472
all 22135
all 22136
* 2905 5
s 22138
= 503 22139
imp 22140 89
all 22141
imp 22142 89
* 1 22139
+ 22144 133
= 17 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22143 22150
imp 22151 89
imp 22152 89
imp 22137 22153
imp 22154 89
imp 22155 89
imp 472 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
all 22162
imp 22163 89
imp 1761 13795
all 22165
all 22166
imp 22167 13743
imp 22168 89
imp 22169 89
imp 472 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
all 22176
imp 22177 89
imp 22178 16103
imp 22179 89
imp 22180 89
all 22181
imp 22182 89
imp 22164 22183
imp 478 13795
all 22185
all 22186
imp 22187 520
imp 22188 89
imp 22189 89
imp 472 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
imp 535 13915
all 22199
all 22200
imp 22201 571
imp 22202 89
imp 22203 89
imp 472 22204
imp 22205 89
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
= 5 19509
imp 22213 89
imp 22212 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 22198 22219
all 22220
spec 593 148 4885
spec 22221 5 22222
spec 22184 1 22223
mp 16063 22224 4885
+ 1009 2378
= 190 22226
imp 22227 89
all 22228
imp 22229 89
imp 22230 13472
all 22231
all 22232
s 20900
+ 22234 1
+ 479 372
s 22236
* 22237 5
s 22238
= 22235 22239
imp 22240 89
all 22241
imp 22242 89
* 1 22239
+ 22244 20900
= 17 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 22243 22250
imp 22251 89
imp 22252 89
imp 22233 22253
imp 22254 89
imp 22255 89
imp 472 22256
imp 22257 89
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
+ 1752 2422
= 190 22265
imp 22266 89
all 22267
imp 22268 89
imp 22269 13795
all 22270
all 22271
s 21969
* 22273 5
s 22274
= 503 22275
imp 22276 89
all 22277
imp 22278 89
* 1 22275
+ 22280 133
= 17 22281
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
imp 22279 22286
imp 22287 89
imp 22288 89
imp 22272 22289
imp 22290 89
imp 22291 89
imp 472 22292
imp 22293 89
imp 22294 89
all 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
* 696 371
* 1453 473
= 22302 1
* 133 16064
* 148 599
= 22305 1455
subst 1383 5 16064 4885 14349
refl 22304
law 22308
subst 22306 16064 5 22307 22309
* 1 1044
= 1 22305
= 22305 1
* 583 371
spec 17573 371 17575
= 22302 16101
refl 22301
law 22317
subst 22316 696 583 17580 22318
= 1 22302
spec 17586 371 17587
subst 22320 22301 22304 22321 22318
subst 22313 22301 22314 22319 22322
subst 22313 22314 22311 22315 22323
subst 22312 22304 22311 22324 22309
subst 22303 22314 22311 22315 22319
subst 22303 22311 22304 22325 22326
subst 22303 22304 169 22310 22327
imp 893 13795
all 22329
all 22330
* 479 148
* 22332 1009
s 22333
+ 22334 1
= 22335 16118
imp 22336 89
all 22337
imp 22338 89
+ 16123 22333
= 17 22340
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
imp 22339 22345
imp 22346 89
imp 22347 89
imp 22331 22348
imp 22349 89
imp 22350 89
imp 472 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
imp 22356 89
all 22357
imp 22358 89
s 154
+ 148 189
s 7755
= 22362 1
+ 51 21897
+ 371 308
= 1 22365
= 22365 1
+ 51 17
+ 148 22368
+ 51 133
+ 371 22370
= 22371 1
+ 51 154
+ 51 7755
= 22374 296
spec 19620 17 19621
refl 22373
law 22377
subst 22375 154 21897 22376 22378
+ 371 296
+ 51 16146
= 22380 22381
spec 21589 51 21590
spec 22382 17 22383
subst 22372 22373 22364 22379 22384
= 22365 16146
= 308 1
+ 17 51
spec 21633 51 21634
= 1 3112
= 3112 1
s 22123
s 18230
= 22393 214
refl 22392
law 22395
subst 22394 22123 17 22126 22396
addS 17 0
law 22398
subst 22391 22392 189 22397 22399
refl 22388
law 22401
subst 22390 22388 189 22400 22402
subst 22387 22388 22368 22389 22403
refl 22361
law 22405
subst 22386 189 22368 22404 22406
subst 22367 22369 22364 22385 22407
subst 22366 22361 22364 22408 22406
+ 21897 51
+ 133 371
+ 22411 51
= 22412 1
+ 51 148
+ 17 22414
+ 133 296
+ 51 134
= 22416 22417
+ 148 8
+ 5 149
= 22419 22420
all 22421
spec 34 17 4885
spec 22422 51 22423
spec 22418 148 22424
+ 148 51
+ 17 22426
+ 371 51
+ 133 22428
= 22429 134
spec 19620 51 19621
refl 22427
law 22432
subst 22430 22426 22414 22431 22433
+ 22411 1
+ 133 16146
= 22435 22436
= 19908 22419
all 22438
spec 23 17 4885
spec 22439 148 22440
spec 22437 51 22441
subst 22413 22427 22415 22434 22442
subst 22413 22415 22364 22425 22443
s 21897
= 1 22412
+ 21897 0
s 22447
+ 22411 0
s 22449
= 22450 214
add0 21897
law 22452
refl 22448
law 22454
subst 22451 22447 21897 22453 22455
addS 21897 0
law 22457
subst 22413 22448 22445 22456 22458
refl 22410
law 22460
subst 22446 22410 22445 22459 22461
= 22362 214
refl 22360
law 22464
subst 22463 154 21897 22376 22465
subst 22363 22445 22410 22462 22466
subst 22363 22410 22364 22444 22467
subst 22363 22364 22361 22409 22468
+ 1009 479
= 190 22470
imp 22471 89
all 22472
imp 22473 89
imp 22474 13472
all 22475
all 22476
+ 479 371
s 22478
* 22479 5
s 22480
= 13820 22481
imp 22482 89
all 22483
imp 22484 89
* 1 22481
+ 22486 13818
= 17 22487
imp 22488 89
all 22489
imp 22490 89
imp 22491 89
imp 22485 22492
imp 22493 89
imp 22494 89
imp 22477 22495
imp 22496 89
imp 22497 89
imp 472 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
+ 1752 536
= 190 22507
imp 22508 89
all 22509
imp 22510 89
imp 22511 13795
all 22512
all 22513
s 1105
* 22515 5
s 22516
= 503 22517
imp 22518 89
all 22519
imp 22520 89
* 1 22517
+ 22522 133
= 17 22523
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
imp 22521 22528
imp 22529 89
imp 22530 89
imp 22514 22531
imp 22532 89
imp 22533 89
imp 472 22534
imp 22535 89
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
s 22507
= 190 22543
imp 22544 89
all 22545
imp 22546 89
imp 22547 13795
all 22548
all 22549
s 21713
+ 22551 1
s 22515
* 22553 5
s 22554
= 22552 22555
imp 22556 89
all 22557
imp 22558 89
* 1 22555
+ 22560 21713
= 17 22561
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 22559 22566
imp 22567 89
imp 22568 89
imp 22550 22569
imp 22570 89
imp 22571 89
imp 472 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22542 22580
imp 478 13915
all 22582
all 22583
* 133 1752
s 22585
+ 22586 1
= 22587 506
imp 22588 89
all 22589
imp 22590 89
+ 511 22585
= 17 22592
imp 22593 89
all 22594
imp 22595 89
imp 22596 89
imp 22591 22597
imp 22598 89
imp 22599 89
imp 22584 22600
imp 22601 89
imp 22602 89
imp 472 22603
imp 22604 89
imp 22605 89
all 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 13929 22611
all 22612
spec 1073 371 4885
spec 22613 154 22614
spec 22581 696 22615
s 19480
+ 22617 1
= 22618 22517
imp 22619 89
all 22620
imp 22621 89
+ 22522 19480
= 17 22623
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
imp 22622 22628
imp 22629 89
imp 22630 89
imp 22514 22631
imp 22632 89
imp 22633 89
imp 472 22634
imp 22635 89
imp 22636 89
all 22637
imp 22638 89
imp 22639 89
all 22640
imp 22641 89
imp 22178 22642
spec 22643 1 4885
mp 13486 22644 4885
mp 22506 22616 22645
subst 22359 22360 22361 22469 22646
subst 22300 22301 169 22328 22647
intro 22648
mp 16065 4885 4885
intro 22650
intro 22651
mp 16067 4885 22652
intro 22653
dne 22654
mp 16065 22649 22655
intro 22656
mp 13486 4885 4885
intro 22658
intro 22659
mp 16067 4885 22660
intro 22661
dne 22662
mp 13486 22657 22663
intro 22664
mp 16068 22665 4885
mp 22264 4885 22666
intro 22667
gen 22668
mp 16070 22225 22669
intro 22670
dne 22671
intro 22672
gen 22673
intro 22674
gen 22675
mp 22009 22134 22676
intro 22677
gen 22678
gen 22679
gen 22680
mp 1151 21968 22681
intro 22682
imp 2421 552
all 22684
all 22685
s 17140
+ 22687 1
= 22688 22139
imp 22689 89
all 22690
imp 22691 89
+ 22144 17140
= 17 22693
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
imp 22692 22698
imp 22699 89
imp 22700 89
imp 22686 22701
imp 22702 89
imp 22703 89
imp 472 22704
imp 22705 89
imp 22706 89
all 22707
imp 22708 89
imp 22709 89
all 22710
imp 22711 89
imp 2633 1090
all 22713
all 22714
s 17244
+ 22716 1
* 14460 5
s 22718
= 22717 22719
imp 22720 89
all 22721
imp 22722 89
* 1 22719
+ 22724 17244
= 17 22725
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
imp 22723 22730
imp 22731 89
imp 22732 89
imp 22715 22733
imp 22734 89
imp 22735 89
imp 472 22736
imp 22737 89
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
all 22742
imp 22743 89
imp 2102 350
imp 2633 22745
all 22746
all 22747
imp 22748 89
imp 22732 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
all 22755
* 14740 5
s 22757
= 503 22758
imp 22759 89
all 22760
imp 22761 89
* 1 22758
+ 22763 133
= 17 22764
imp 22765 89
all 22766
imp 22767 89
imp 22768 89
imp 22762 22769
imp 22770 89
imp 908 350
imp 2904 22772
all 22773
all 22774
imp 22775 89
imp 22771 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
= 1009 978
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
imp 976 22789
imp 22790 89
imp 22791 350
imp 661 22792
all 22793
all 22794
imp 22795 89
imp 678 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 22801 89
all 22802
imp 22803 89
all 22804
all 22805
spec 1001 5 4885
spec 22806 1 22807
spec 999 308 22808
spec 22784 1199 22809
imp 2904 13472
all 22811
all 22812
* 473 536
s 22814
+ 22815 1
= 22816 22758
imp 22817 89
all 22818
imp 22819 89
+ 22763 22814
= 17 22821
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
imp 22820 22826
imp 22827 89
imp 22828 89
imp 22813 22829
imp 22830 89
imp 22831 89
imp 472 22832
imp 22833 89
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
imp 1757 13795
all 22841
all 22842
* 479 1009
s 22844
+ 22845 1
* 4907 5
s 22847
= 22846 22848
imp 22849 89
all 22850
imp 22851 89
* 1 22848
+ 22853 22844
= 17 22854
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
imp 22852 22859
imp 22860 89
imp 22861 89
imp 22843 22862
imp 22863 89
imp 22864 89
imp 472 22865
imp 22866 89
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
all 22871
imp 22872 89
= 133 465
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 463 22878
imp 22879 89
= 371 343
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 332 22885
imp 22886 89
= 371 13464
imp 22888 89
all 22889
imp 22890 89
imp 22891 89
imp 13463 22892
imp 22893 89
imp 22887 22894
imp 2904 22895
all 22896
all 22897
= 133 22821
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
imp 22820 22903
imp 22904 89
imp 22905 89
imp 22898 22906
imp 22907 89
imp 22908 89
imp 22880 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
spec 22871 5 4885
spec 22912 1 4885
s 14295
= 457 22917
imp 22918 89
all 22919
imp 22920 89
* 1 22917
+ 22922 51
= 148 22923
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
imp 22921 22928
imp 22929 89
= 296 474
imp 22931 89
all 22932
imp 22933 89
= 296 2378
imp 22935 89
all 22936
imp 22937 89
= 7 3400
imp 22939 89
all 22940
imp 22941 89
+ 3405 5
= 371 22943
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
imp 22942 22948
imp 22949 89
imp 22950 1873
imp 22938 22951
spec 22747 0 4885
spec 22952 51 22953
spec 306 371 4885
mp 22934 22954 22955
mp 22930 22956 4885
mp 472 4885 22957
= 5 479
imp 22959 89
* 483 371
s 22961
= 1077 22962
imp 22963 89
all 22964
imp 22965 89
* 1 22962
+ 22967 1075
= 473 22968
imp 22969 89
all 22970
imp 22971 89
imp 22972 89
imp 22966 22973
imp 22974 89
+ 483 1
= 22976 2422
imp 22977 89
all 22978
imp 22979 89
+ 1891 1
= 22981 1915
imp 22982 89
all 22983
imp 22984 89
* 1891 473
s 22986
= 7 22987
imp 22988 89
all 22989
imp 22990 89
* 1 22987
+ 22992 5
= 479 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
imp 22991 22998
imp 22999 89
* 1891 148
s 23001
= 7 23002
imp 23003 89
all 23004
imp 23005 89
* 1 23002
+ 23007 5
= 371 23008
imp 23009 89
all 23010
imp 23011 89
imp 23012 89
imp 23006 23013
imp 23014 89
imp 23000 23015
imp 22985 23016
imp 985 2102
imp 1757 23018
all 23019
spec 23020 6 4885
spec 23017 21606 23021
= 22981 6
imp 23023 89
all 23024
imp 23025 89
imp 17842 23026
spec 196 6 4885
spec 23027 479 23028
mp 1761 23029 4885
mp 22980 23022 23030
* 308 473
s 23032
= 7 23033
imp 23034 89
all 23035
imp 23036 89
* 1 23033
+ 23038 5
= 479 23039
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
imp 23037 23044
imp 23045 89
= 13459 22987
imp 23047 89
all 23048
imp 23049 89
+ 22992 13457
= 479 23051
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
imp 23050 23056
imp 23057 89
imp 23046 23058
imp 3417 23059
= 190 1752
imp 23061 89
all 23062
imp 23063 89
* 483 479
s 23065
= 13782 23066
imp 23067 89
all 23068
imp 23069 89
* 1 23066
+ 23071 13780
= 536 23072
imp 23073 89
all 23074
imp 23075 89
imp 23076 89
imp 23070 23077
imp 23078 89
imp 985 23079
imp 23064 23080
all 23081
spec 23082 5 4885
spec 23060 1 23083
mp 1761 23084 4885
all 23020
imp 3347 1019
all 23087
all 23088
imp 448 23046
imp 16411 23090
imp 23089 23091
* 189 1009
s 23093
= 7 23094
imp 23095 89
all 23096
imp 23097 89
* 1 23094
+ 23099 5
= 1752 23100
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
imp 23098 23105
imp 23106 89
imp 23107 985
imp 2229 23108
all 23109
all 23110
imp 2102 985
imp 1757 23112
imp 23111 23113
all 23114
* 189 1752
s 23116
= 7 23117
imp 23118 89
all 23119
imp 23120 89
* 1 23117
+ 23122 5
= 1952 23123
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
imp 23121 23128
imp 23129 89
imp 23130 1018
imp 893 23131
all 23132
all 23133
imp 908 1018
imp 1026 23135
imp 23134 23136
all 23137
all 23138
* 189 1952
s 23140
= 7 23141
imp 23142 89
all 23143
imp 23144 89
* 1 23141
+ 23146 5
= 1948 23147
imp 23148 89
all 23149
imp 23150 89
imp 23151 89
imp 23145 23152
imp 23153 89
= 1752 901
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 899 23159
imp 23160 89
imp 23154 23161
imp 893 23162
all 23163
all 23164
= 536 949
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 947 23170
imp 23171 89
imp 23172 23107
imp 1026 23173
imp 23165 23174
all 23175
all 23176
all 23177
* 189 1948
s 23179
= 7 23180
imp 23181 89
all 23182
imp 23183 89
* 1 23180
+ 23185 5
= 2001 23186
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
imp 23184 23191
imp 23192 89
imp 23193 908
imp 893 23194
all 23195
all 23196
imp 1033 23130
imp 1026 23198
imp 23197 23199
all 23200
all 23201
all 23202
all 23203
= 1950 1011
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
imp 1008 23209
imp 23210 89
imp 23211 908
imp 893 23212
all 23213
all 23214
= 1948 901
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
imp 899 23220
imp 23221 89
imp 1033 23222
imp 1026 23223
imp 23215 23224
all 23225
all 23226
all 23227
all 23228
all 23229
spec 1042 371 4885
spec 23230 148 23231
spec 23204 133 23232
spec 23178 17 23233
spec 23139 2378 23234
spec 23115 5 23235
spec 23092 1 23236
mp 23086 23237 4885
mp 2633 23238 4885
mp 350 23239 4885
mp 2102 23085 23240
mp 22975 23031 23241
intro 23242
= 25 536
imp 23244 89
all 23245
imp 23246 89
imp 288 17842
imp 142 23248
spec 231 5 4885
spec 23249 479 23250
= 503 6
imp 23252 89
all 23253
imp 23254 89
imp 23255 142
spec 710 5 4885
spec 23256 479 23257
mp 2633 23258 4885
mp 23247 23251 23259
mp 22960 23260 4885
mp 1761 23243 23261
mp 1089 4885 23262
intro 23263
* 17 1752
s 23265
+ 23266 1
s 6
* 23268 148
s 23269
= 23267 23270
imp 23271 89
all 23272
imp 23273 89
* 1 23270
+ 23275 23265
= 371 23276
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
imp 23274 23281
imp 23282 89
subst 1383 5 479 4885 14349
* 8476 148
s 23285
= 13459 23286
imp 23287 89
all 23288
imp 23289 89
* 1 23286
+ 23291 13457
= 371 23292
imp 23293 89
all 23294
imp 23295 89
imp 23296 89
imp 23290 23297
imp 23298 89
* 2422 133
s 23300
= 7 23301
imp 23302 89
all 23303
imp 23304 89
* 1 23301
+ 23306 5
= 148 23307
imp 23308 89
all 23309
imp 23310 89
imp 23311 89
imp 23305 23312
imp 23313 89
= 3549 23301
imp 23315 89
all 23316
imp 23317 89
+ 23306 479
= 148 23319
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
imp 23318 23324
imp 23325 89
* 1915 148
s 23327
= 3539 23328
imp 23329 89
all 23330
imp 23331 89
* 1 23328
+ 23333 536
= 371 23334
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
imp 23332 23339
imp 23340 89
= 7 23328
imp 23342 89
all 23343
imp 23344 89
+ 23333 5
= 371 23346
imp 23347 89
all 23348
imp 23349 89
imp 23350 89
imp 23345 23351
imp 23352 89
imp 23353 6777
imp 23341 23354
* 1753 371
s 23356
= 190 23357
imp 23358 89
all 23359
imp 23360 89
* 1 23357
+ 23362 17
= 473 23363
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
imp 23361 23368
imp 23369 89
= 7 23357
imp 23371 89
all 23372
imp 23373 89
+ 23362 5
= 473 23375
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
imp 23374 23380
imp 23381 89
imp 23382 125
imp 23370 23383
all 23384
= 190 23033
imp 23386 89
all 23387
imp 23388 89
+ 23038 17
= 479 23390
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
imp 23389 23395
imp 23396 89
imp 23046 125
imp 23397 23398
all 23399
all 23400
= 536 429
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
imp 427 23406
imp 23407 89
= 536 441
imp 23409 89
all 23410
imp 23411 89
imp 23412 89
imp 440 23413
imp 23414 89
imp 23415 125
imp 23408 23416
all 23417
all 23418
all 23419
spec 454 133 4885
spec 23420 17 23421
spec 23401 479 23422
spec 23385 473 23423
spec 23355 1 23424
* 2422 371
s 23426
= 3549 23427
imp 23428 89
all 23429
imp 23430 89
* 1 23427
+ 23432 479
= 473 23433
imp 23434 89
all 23435
imp 23436 89
imp 23437 89
imp 23431 23438
imp 23439 89
= 3539 2422
imp 23441 89
all 23442
imp 23443 89
= 5216 1915
imp 23445 89
all 23446
imp 23447 89
* 1915 473
s 23449
= 7 23450
imp 23451 89
all 23452
imp 23453 89
* 1 23450
+ 23455 5
= 479 23456
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
imp 23454 23461
imp 23462 89
imp 23463 23353
imp 23448 23464
spec 23020 479 4885
spec 23465 473 23466
spec 107 2378 4885
mp 23444 23467 23468
mp 23440 23469 4885
mp 23326 23425 23470
= 190 822
imp 23472 89
all 23473
imp 23474 89
* 1 822
+ 23476 17
= 371 23477
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
imp 23475 23482
imp 23483 89
subst 23484 5 479 4885 4885
mp 23314 23471 23485
subst 23299 473 1 23486 4885
subst 23283 479 5 23284 23487
mp 1089 4885 23488
intro 23489
mp 22960 23264 23490
intro 23491
dne 23492
intro 23493
intro 23494
gen 23495
gen 23496
mp 22715 4885 23497
mp 22732 23498 4885
intro 23499
mp 22735 22958 23500
intro 23501
mp 22738 22916 23502
intro 23503
mp 22914 22915 23504
intro 23505
intro 23506
mp 22748 4885 4885
intro 23508
intro 23509
mp 22750 4885 23510
intro 23511
dne 23512
mp 22748 23507 23513
intro 23514
mp 22732 4885 4885
intro 23516
intro 23517
mp 22750 4885 23518
intro 23519
dne 23520
mp 22732 23515 23521
intro 23522
mp 22751 23523 4885
mp 22873 4885 23524
intro 23525
gen 23526
mp 22753 4885 23527
intro 23528
dne 23529
mp 22840 4885 23530
intro 23531
gen 23532
mp 22756 22810 23533
intro 23534
dne 23535
intro 23536
mp 678 4885 4885
intro 23538
intro 23539
mp 680 4885 23540
intro 23541
dne 23542
mp 678 23537 23543
intro 23544
mp 664 4885 4885
intro 23546
intro 23547
mp 680 4885 23548
intro 23549
dne 23550
mp 664 23545 23551
intro 23552
mp 681 4885 4885
intro 23554
intro 23555
mp 683 4885 23556
intro 23557
dne 23558
mp 681 23553 23559
intro 23560
mp 472 4885 4885
intro 23562
intro 23563
mp 683 4885 23564
intro 23565
dne 23566
mp 472 23561 23567
intro 23568
mp 684 23569 4885
mp 22744 4885 23570
intro 23571
gen 23572
mp 686 4885 23573
intro 23574
dne 23575
mp 22712 4885 23576
intro 23577
gen 23578
mp 689 4885 23579
intro 23580
dne 23581
intro 23582
gen 23583
gen 23584
gen 23585
mp 1074 22683 23586
intro 23587
= 7 3419
imp 23589 89
all 23590
imp 23591 89
+ 3424 5
= 536 23593
imp 23594 89
all 23595
imp 23596 89
imp 23597 89
imp 23592 23598
imp 23599 89
imp 23600 89
all 23601
imp 1018 89
all 23603
imp 23604 89
= 1752 343
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
imp 332 23610
imp 23611 89
imp 23612 89
all 23613
imp 23614 89
all 23615
spec 360 473 4885
spec 23616 371 23617
spec 23605 5 23618
* 369 536
s 23620
= 7 23621
imp 23622 89
all 23623
imp 23624 89
* 1 23621
+ 23626 5
= 1009 23627
imp 23628 89
all 23629
imp 23630 89
imp 23631 89
imp 23625 23632
imp 23633 89
= 7 781
imp 23635 89
all 23636
imp 23637 89
+ 1882 5
= 473 23639
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
imp 23638 23644
imp 23645 89
* 369 473
s 23647
= 190 23648
imp 23649 89
all 23650
imp 23651 89
* 1 23648
+ 23653 17
= 479 23654
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
imp 23652 23659
imp 23660 89
= 7 23648
imp 23662 89
all 23663
imp 23664 89
+ 23653 5
= 479 23666
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 23665 23671
imp 23672 89
imp 23673 125
imp 23661 23674
* 372 479
s 23676
= 190 23677
imp 23678 89
all 23679
imp 23680 89
* 1 23677
+ 23682 17
= 536 23683
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
imp 23681 23688
imp 23689 89
= 7 23677
imp 23691 89
all 23692
imp 23693 89
+ 23682 5
= 536 23695
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
imp 23694 23700
imp 23701 89
imp 23702 125
imp 23690 23703
all 23704
= 7 2301
imp 23706 89
all 23707
imp 23708 89
+ 2306 5
= 1009 23710
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
imp 23709 23715
imp 23716 89
imp 23717 125
imp 2314 23718
all 23719
all 23720
= 1752 429
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
imp 427 23726
imp 23727 89
= 1752 441
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
imp 440 23733
imp 23734 89
imp 23735 125
imp 23728 23736
all 23737
all 23738
all 23739
spec 454 371 4885
spec 23740 148 23741
spec 23721 17 23742
spec 23705 1 23743
spec 23675 5 23744
= 503 148
imp 23746 89
all 23747
imp 23748 89
= 370 371
imp 23750 89
all 23751
imp 23752 89
imp 23634 23673
imp 23753 23754
imp 661 23108
all 23756
spec 23757 17 4885
spec 23755 1 23758
mp 23749 23759 4885
mp 23600 23760 4885
mp 23646 23745 23761
mp 1890 23762 4885
subst 23634 1 5 23763 4885
mp 3432 4885 23764
intro 23765
gen 23766
mp 23602 23619 23767
intro 23768
dne 23769
intro 23770
intro 23771
intro 23772
gen 23773
gen 23774
gen 23775
gen 23776
gen 23777
gen 23778
gen 23779
mp 1043 23588 23780
intro 23781
imp 765 726
imp 300 23783
all 23784
+ 371 17
+ 23786 1
= 23787 5
imp 23788 89
all 23789
imp 23790 89
imp 23791 89
imp 23785 23792
imp 23793 89
imp 23794 89
imp 300 23795
imp 23796 89
imp 23797 89
all 23798
+ 473 133
+ 23800 1
= 23801 5
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 729 23806
imp 23807 89
imp 23808 89
imp 300 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
spec 739 134 4885
spec 23814 5 23815
= 370 557
imp 23817 89
all 23818
imp 23819 89
+ 562 148
= 17 23821
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
imp 23820 23826
imp 23827 89
imp 1018 350
imp 535 23829
all 23830
all 23831
imp 23832 89
imp 23828 23833
imp 23834 89
imp 23835 89
all 23836
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
imp 985 956
imp 661 23842
all 23843
all 23844
imp 23845 89
all 23846
= 8 371
imp 23848 89
all 23849
imp 23850 89
imp 23851 726
imp 300 23852
all 23853
imp 1018 956
imp 535 23855
all 23856
all 23857
imp 23858 89
all 23859
imp 23860 89
imp 16173 23861
imp 23854 23862
imp 300 23863
imp 23107 956
imp 893 23865
all 23866
all 23867
imp 23868 89
all 23869
imp 23870 89
imp 16183 23871
imp 729 23872
imp 300 23873
all 23874
= 20122 5
imp 23876 89
all 23877
imp 23878 89
= 1952 901
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
imp 899 23884
imp 23885 89
imp 23886 956
imp 893 23887
all 23888
all 23889
imp 23890 89
all 23891
imp 23892 89
imp 23879 23893
imp 729 23894
imp 300 23895
all 23896
all 23897
spec 969 148 4885
spec 23898 133 23899
spec 23875 17 23900
spec 23864 1 23901
mp 300 23902 4885
mp 23785 23903 4885
= 16146 23786
imp 23905 89
all 23906
imp 23907 89
= 16160 23800
imp 23909 89
all 23910
imp 23911 89
imp 23805 16173
imp 23912 23913
spec 16186 19781 16187
spec 23914 1 23915
= 19781 19781
spec 23906 5 4885
refl 19781
law 23919
mp 23917 23918 23920
intro 23921
mp 23908 23916 23922
mp 23791 23923 4885
mp 19999 23904 23924
= 2764 1783
imp 23926 89
all 23927
imp 23928 89
+ 1788 371
= 17 23930
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 23929 23935
imp 23936 89
imp 23107 350
imp 1761 23938
all 23939
all 23940
imp 23941 89
imp 23937 23942
imp 23943 89
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
* 372 133
s 23951
= 370 23952
imp 23953 89
all 23954
imp 23955 89
* 1 23952
+ 23957 148
= 5 23958
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
imp 23956 23963
imp 23964 89
= 148 2095
imp 23966 89
all 23967
imp 23968 89
imp 23969 89
imp 2093 23970
imp 23971 89
= 133 2095
imp 23973 89
all 23974
imp 23975 89
imp 23976 89
imp 2093 23977
imp 23978 89
imp 23972 23979
imp 535 23980
all 23981
all 23982
imp 23983 89
imp 23965 23984
imp 23985 89
imp 23986 89
all 23987
imp 23851 813
imp 300 23989
all 23990
imp 18731 879
imp 300 23992
all 23993
= 5 3502
imp 23995 89
all 23996
imp 23997 89
imp 23998 89
imp 3500 23999
imp 24000 89
= 371 901
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
imp 899 24006
imp 24007 89
imp 24008 915
imp 1761 24009
all 24010
all 24011
imp 24012 89
imp 24001 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
imp 722 24018
imp 23994 24019
imp 875 24020
imp 722 769
imp 300 24022
all 24023
= 5 1883
imp 24025 89
all 24026
imp 24027 89
imp 24028 89
imp 1881 24029
imp 24030 89
= 473 978
imp 24032 89
all 24033
imp 24034 89
imp 24035 89
imp 976 24036
imp 24037 89
= 133 978
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
imp 976 24043
imp 24044 89
imp 24038 24045
imp 893 24046
all 24047
all 24048
imp 24049 89
imp 24031 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 765 24055
imp 24024 24056
imp 761 24057
all 24058
spec 931 1 4885
spec 930 5 24060
spec 24059 133 24061
spec 24021 17 24062
mp 649 24063 4885
mp 23991 24064 4885
= 23801 17
imp 24066 89
all 24067
imp 24068 89
= 134 23800
imp 24070 89
all 24071
imp 24072 89
+ 479 148
= 149 24074
imp 24075 89
all 24076
imp 24077 89
+ 24074 1
= 24079 5
imp 24080 89
all 24081
imp 24082 89
imp 24083 941
imp 24078 24084
spec 20618 23786 20619
spec 24085 5 24086
+ 17 371
= 24088 23786
spec 24071 371 4885
spec 21633 371 21634
mp 24089 24090 24091
intro 24092
mp 24073 24087 24093
mp 24069 24094 4885
mp 138 24065 24095
= 14407 13874
imp 24097 89
all 24098
imp 24099 89
+ 13879 473
= 17 24101
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
imp 24100 24106
imp 24107 89
imp 23130 350
imp 13869 24109
all 24110
all 24111
imp 24112 89
imp 24108 24113
imp 24114 89
imp 24115 89
all 24116
imp 24117 89
imp 24118 89
all 24119
imp 24120 89
spec 24119 1 4885
imp 1018 23979
imp 535 24123
all 24124
all 24125
imp 24126 89
imp 23965 24127
imp 24128 89
spec 23945 17 4885
mp 23965 4885 4885
= 371 23039
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
imp 23037 24136
imp 24137 89
= 148 23039
imp 24139 89
all 24140
imp 24141 89
imp 24142 89
imp 23037 24143
imp 24144 89
imp 24138 24145
imp 1877 24146
= 371 978
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
imp 976 24152
imp 24153 89
imp 24038 24154
imp 13869 24155
all 24156
spec 24157 5 4885
spec 24147 1 24158
mp 535 24159 4885
= 7 2785
imp 24161 89
all 24162
imp 24163 89
+ 2790 5
= 1752 24165
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
imp 24164 24170
imp 24171 89
imp 24172 24138
imp 1877 24173
imp 23130 24038
imp 13869 24175
all 24176
spec 24177 5 4885
spec 24174 1 24178
mp 535 24179 4885
mp 1018 24180 4885
mp 23972 24160 24181
intro 24182
intro 24183
gen 24184
gen 24185
mp 24126 24131 24186
intro 24187
mp 24129 24130 24188
intro 24189
mp 23947 24122 24190
intro 24191
intro 24192
mp 23983 4885 4885
intro 24194
intro 24195
mp 23985 4885 24196
intro 24197
dne 24198
mp 23983 24193 24199
intro 24200
intro 24131
intro 24202
mp 23985 4885 24203
intro 24204
dne 24205
mp 23965 24201 24206
intro 24207
mp 23986 24208 4885
mp 24121 4885 24209
intro 24210
gen 24211
mp 23988 24096 24212
intro 24213
dne 24214
mp 23950 4885 24215
intro 24216
gen 24217
mp 23847 23925 24218
intro 24219
dne 24220
intro 24221
mp 23791 4885 4885
intro 24223
intro 24224
mp 23793 4885 24225
intro 24226
dne 24227
mp 23791 24222 24228
intro 24229
mp 23785 4885 4885
intro 24231
intro 24232
mp 23793 4885 24233
intro 24234
dne 24235
mp 23785 24230 24236
intro 24237
mp 23794 4885 4885
intro 24239
intro 24240
mp 23796 4885 24241
intro 24242
dne 24243
mp 23794 24238 24244
intro 24245
mp 300 4885 4885
intro 24247
intro 24248
mp 23796 4885 24249
intro 24250
dne 24251
mp 300 24246 24252
intro 24253
mp 23797 24254 4885
mp 23841 4885 24255
intro 24256
gen 24257
mp 23799 23816 24258
intro 24259
dne 24260
gen 24261
gen 24262
gen 24263
gen 24264
mp 1002 23782 24265
intro 24266
imp 985 23979
imp 1603 24268
all 24269
all 24270
imp 24271 89
all 24272
imp 24273 89
imp 722 24274
all 24275
spec 24275 5 4885
mp 17707 24277 17733
intro 24278
= 190 369
imp 24280 89
all 24281
imp 24282 89
imp 24283 24268
all 24284
all 24285
imp 24286 89
all 24287
imp 24288 89
imp 820 24289
imp 24275 24290
all 24291
imp 598 957
all 24293
all 24294
imp 24295 89
all 24296
imp 24297 89
imp 20845 24298
ind 24275
= 0 343
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
imp 332 24305
imp 24306 89
imp 2102 24307
imp 598 24308
all 24309
all 24310
spec 24296 0 4885
mp 24311 24312 20871
intro 24313
intro 24314
mp 24299 24300 24315
mp 722 4885 4885
imp 1018 915
imp 16019 24318
all 24319
all 24320
imp 24321 89
all 24322
imp 24323 89
imp 23046 89
all 24325
imp 985 89
all 24327
imp 24328 89
= 1009 343
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
imp 332 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
all 24339
spec 360 371 4885
spec 24340 148 24341
spec 24329 5 24342
imp 23107 24045
imp 478 24344
all 24345
all 24346
imp 24347 89
all 24348
imp 24349 89
* 369 371
s 24351
= 190 24352
imp 24353 89
all 24354
imp 24355 89
* 1 24352
+ 24357 17
= 5 24358
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
imp 24356 24363
imp 24364 89
imp 24154 24045
imp 661 24366
all 24367
all 24368
imp 24369 89
imp 24365 24370
imp 24371 89
imp 24372 89
all 24373
imp 23851 1670
imp 300 24375
all 24376
* 372 473
s 24378
= 190 24379
imp 24380 89
all 24381
imp 24382 89
* 1 24379
+ 24384 17
= 5 24385
imp 24386 89
all 24387
imp 24388 89
imp 24389 89
imp 24383 24390
imp 24391 89
= 473 1011
imp 24393 89
all 24394
imp 24395 89
imp 24396 89
imp 1008 24397
imp 24398 89
= 133 1011
imp 24400 89
all 24401
imp 24402 89
imp 24403 89
imp 1008 24404
imp 24405 89
imp 24399 24406
imp 535 24407
all 24408
all 24409
imp 24410 89
imp 24392 24411
imp 24412 89
imp 24413 89
all 24414
imp 24415 89
imp 23851 24416
imp 24377 24417
imp 14320 24418
imp 722 9493
imp 300 24420
all 24421
= 5 3425
imp 24423 89
all 24424
imp 24425 89
imp 24426 89
imp 3423 24427
imp 24428 89
= 479 23100
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
imp 23098 24434
imp 24435 89
= 133 23100
imp 24437 89
all 24438
imp 24439 89
imp 24440 89
imp 23098 24441
imp 24442 89
imp 24436 24443
imp 893 24444
all 24445
all 24446
imp 24447 89
imp 24429 24448
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
imp 18731 24453
imp 24422 24454
imp 17921 24455
all 24456
= 536 901
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
imp 899 24462
imp 24463 89
imp 24464 915
imp 893 24465
all 24466
all 24467
imp 24468 89
imp 889 24469
imp 24470 89
imp 24471 89
all 24472
imp 24473 89
imp 722 24474
imp 882 24475
imp 875 24476
all 24477
all 24478
spec 931 5 4885
spec 24479 133 24480
spec 24457 17 24481
spec 24419 1 24482
mp 761 24483 4885
= 8 479
imp 24485 89
all 24486
imp 24487 89
imp 24488 1670
imp 300 24489
spec 24490 1 4885
mp 300 24491 4885
= 149 473
imp 24493 89
all 24494
imp 24495 89
imp 19999 129
imp 17813 24497
spec 145 133 14263
spec 24498 371 24499
mp 765 24500 4885
mp 24496 24501 4885
mp 18731 24492 24502
intro 24503
intro 24504
gen 24505
mp 772 24484 24506
= 2022 148
imp 24508 89
all 24509
imp 24510 89
imp 23879 129
imp 23247 24512
spec 145 473 14263
spec 24513 133 24514
* 369 479
s 24516
= 7 24517
imp 24518 89
all 24519
imp 24520 89
* 1 24517
+ 24522 5
= 536 24523
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 24521 24528
imp 24529 89
= 8 536
imp 24531 89
all 24532
imp 24533 89
imp 24530 24534
= 8 1009
imp 24536 89
all 24537
imp 24538 89
imp 1018 24539
all 24540
= 8 1752
imp 24542 89
all 24543
imp 24544 89
imp 23612 24545
all 24546
all 24547
spec 936 473 4885
spec 24548 371 24549
spec 24541 17 24550
spec 24535 1 24551
mp 23046 24552 4885
mp 24488 24515 24553
mp 24511 24554 4885
mp 765 24507 24555
imp 23130 24406
imp 2421 24557
all 24558
all 24559
imp 24560 89
all 24561
imp 24562 89
spec 24561 1 4885
= 5 371
imp 24565 89
= 503 479
imp 24567 89
all 24568
imp 24569 89
= 473 23710
imp 24571 89
all 24572
imp 24573 89
imp 24574 89
imp 23709 24575
imp 24576 89
= 148 23710
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
imp 23709 24582
imp 24583 89
imp 24577 24584
imp 24570 24585
= 371 23100
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
imp 23098 24591
imp 24592 89
imp 24436 24593
imp 1761 24594
all 24595
spec 24596 5 4885
spec 24586 1 24597
mp 661 24598 4885
= 7 3957
imp 24600 89
all 24601
imp 24602 89
+ 3962 5
= 1952 24604
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
imp 24603 24609
imp 24610 89
imp 24611 24577
imp 24570 24612
imp 23154 24436
imp 1761 24614
all 24615
spec 24616 5 4885
spec 24613 1 24617
mp 661 24618 4885
mp 23107 24619 4885
mp 24154 24599 24620
intro 24621
spec 23249 371 23250
spec 23256 371 23257
mp 478 24624 4885
mp 17818 24623 24625
mp 24566 24626 4885
mp 661 24622 24627
mp 24045 4885 24628
intro 24629
* 6 536
s 24631
= 190 24632
imp 24633 89
all 24634
imp 24635 89
* 1 24632
+ 24637 17
= 148 24638
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
imp 24636 24643
imp 24644 89
subst 1383 5 371 4885 14349
= 7 14609
imp 24647 89
all 24648
imp 24649 89
+ 14614 5
= 1752 24651
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
imp 24650 24656
imp 24657 89
* 2378 536
s 24659
= 7 24660
imp 24661 89
all 24662
imp 24663 89
* 1 24660
+ 24665 5
= 148 24666
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
imp 24664 24671
imp 24672 89
= 370 14609
imp 24674 89
all 24675
imp 24676 89
+ 14614 148
= 1752 24678
imp 24679 89
all 24680
imp 24681 89
imp 24682 89
imp 24677 24683
imp 24684 89
= 2764 14877
imp 24686 89
all 24687
imp 24688 89
+ 14882 371
= 1952 24690
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
imp 24689 24695
imp 24696 89
= 7 14877
imp 24698 89
all 24699
imp 24700 89
+ 14882 5
= 1952 24702
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
imp 24701 24707
imp 24708 89
imp 24709 7268
imp 24697 24710
* 2422 1952
s 24712
= 190 24713
imp 24714 89
all 24715
imp 24716 89
* 1 24713
+ 24718 17
= 1948 24719
imp 24720 89
all 24721
imp 24722 89
imp 24723 89
imp 24717 24724
imp 24725 89
= 7 24713
imp 24727 89
all 24728
imp 24729 89
+ 24718 5
= 1948 24731
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
imp 24730 24736
imp 24737 89
imp 24738 125
imp 24726 24739
all 24740
= 7 14935
imp 24742 89
all 24743
imp 24744 89
+ 14940 5
= 2001 24746
imp 24747 89
all 24748
imp 24749 89
imp 24750 89
imp 24745 24751
imp 24752 89
imp 24753 125
imp 14948 24754
all 24755
all 24756
= 1950 429
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
imp 427 24762
imp 24763 89
= 1950 441
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
imp 440 24769
imp 24770 89
imp 24771 125
imp 24764 24772
all 24773
all 24774
all 24775
spec 454 1009 4885
spec 24776 536 24777
spec 24757 371 24778
spec 24741 133 24779
spec 24711 1 24780
mp 24685 24781 4885
mp 24658 24782 4885
subst 24673 133 1 24783 4885
intro 24784
* 6 1752
s 24786
= 190 24787
imp 24788 89
all 24789
imp 24790 89
* 1 24787
+ 24792 17
= 1952 24793
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
imp 24791 24798
imp 24799 89
refl 371
law 24801
subst 18324 371 5 24646 24802
subst 24800 5 371 24803 4885
mp 24658 24785 24804
subst 24645 371 5 24646 24805
mp 24045 4885 24806
intro 24807
mp 24566 24630 24808
intro 24809
dne 24810
intro 24811
intro 24812
gen 24813
gen 24814
mp 24347 24564 24815
intro 24816
intro 24817
mp 24369 4885 4885
intro 24819
intro 24820
mp 24371 4885 24821
intro 24822
dne 24823
mp 24369 24818 24824
intro 24825
mp 24365 4885 4885
intro 24827
intro 24828
mp 24371 4885 24829
intro 24830
dne 24831
mp 24365 24826 24832
intro 24833
mp 24372 24834 4885
mp 24563 4885 24835
intro 24836
gen 24837
mp 24374 24556 24838
intro 24839
dne 24840
mp 24350 4885 24841
intro 24842
gen 24843
mp 24326 24343 24844
intro 24845
dne 24846
mp 24324 4885 24847
intro 24848
gen 24849
mp 24273 24317 24850
intro 24851
dne 24852
intro 24853
= 25 189
imp 24855 89
all 24856
imp 24857 89
imp 207 129
imp 24858 24859
spec 145 214 14263
spec 24860 17 24861
spec 123 1 4885
mp 123 24862 24863
mp 820 24864 4885
mp 722 24854 24865
intro 24866
intro 24867
gen 24868
mp 24292 24316 24869
mp 24276 24279 24870
intro 24871
intro 24872
intro 24873
gen 24874
gen 24875
gen 24876
gen 24877
mp 970 24267 24878
intro 24879
mp 347 4885 4885
intro 24881
intro 24882
mp 349 4885 24883
intro 24884
dne 24885
+ 5 342
= 24887 148
spec 17811 342 4885
* 5 423
+ 17 24890
= 24891 1
subst 18297 148 343 4885 18859
spec 13306 342 13307
subst 24892 343 148 24893 24894
mp 24888 24889 24895
intro 24896
mp 17813 4885 24897
intro 24898
gen 24899
mp 346 24886 24900
intro 24901
dne 24902
intro 24903
gen 24904
gen 24905
gen 24906
gen 24907
mp 937 24880 24908
intro 24909
s 18805
* 24911 1
* 24352 17
s 24913
= 24912 24914
imp 24915 89
all 24916
imp 24917 89
imp 1517 24918
all 24919
imp 24920 89
all 24921
imp 225 769
imp 300 24923
all 24924
* 6 473
s 24926
* 24927 1
* 23033 17
s 24929
= 24928 24930
imp 24931 89
all 24932
imp 24933 89
imp 820 24934
all 24935
imp 24936 89
all 24937
imp 24938 89
imp 24925 24939
imp 761 24940
spec 837 17 4885
spec 24941 5 24942
mp 875 24943 4885
mp 882 24944 4885
= 503 24352
imp 24946 89
all 24947
imp 24948 89
+ 24357 133
= 5 24950
imp 24951 89
all 24952
imp 24953 89
imp 24954 89
imp 24949 24955
imp 24956 89
imp 985 24045
imp 661 24958
all 24959
all 24960
imp 24961 89
imp 24957 24962
imp 24963 89
imp 24964 89
all 24965
imp 24966 89
* 423 5
s 24968
* 422 371
+ 24970 17
* 24969 24971
+ 371 24972
= 24973 429
imp 24974 89
all 24975
imp 24976 89
imp 24977 89
imp 427 24978
imp 24979 89
* 24379 133
s 24981
* 24378 479
+ 24983 148
* 24982 24984
+ 479 24985
= 24986 901
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
imp 899 24991
imp 24992 89
imp 908 24993
imp 893 24994
all 24995
all 24996
imp 24997 89
imp 24980 24998
imp 24999 89
s 333
* 327 148
+ 25002 5
* 25001 25003
+ 148 25004
spec 24965 25005 4885
= 25 422
imp 25007 89
all 25008
imp 25009 89
imp 142 23255
spec 196 5 4885
spec 25011 327 25012
= 149 422
imp 25014 89
all 25015
imp 25016 89
imp 19999 142
imp 18727 25018
imp 129 941
imp 16008 25020
all 25021
spec 146 5 4885
spec 25022 133 25023
spec 25019 327 25024
mp 17727 25025 4885
+ 3399 1
= 25027 422
imp 25028 89
all 25029
imp 25030 89
= 149 3399
imp 25032 89
all 25033
imp 25034 89
= 16151 5
imp 25036 89
all 25037
imp 25038 89
imp 25039 19999
imp 16159 25040
= 16160 17
imp 25042 89
all 25043
imp 25044 89
imp 129 16173
imp 25045 25046
all 25047
spec 146 133 4885
spec 25048 14295 25049
spec 25041 327 25050
= 133 14295
spec 20019 14295 20020
= 1 3399
spec 56 133 4885
refl 14295
law 25056
subst 25054 14295 133 25055 25057
mp 25052 25053 25058
mp 25035 25051 25059
= 149 148
imp 25061 89
all 25062
imp 25063 89
= 16151 377
imp 25065 89
all 25066
imp 25067 89
imp 19999 25068
imp 18683 25069
= 296 372
imp 25071 89
all 25072
imp 25073 89
= 14256 556
imp 25075 89
all 25076
imp 25077 89
imp 129 25078
imp 25074 25079
all 25080
spec 14335 189 14336
spec 25081 133 25082
spec 25070 133 25083
spec 306 17 4885
mp 18679 25084 25085
spec 107 133 4885
mp 25064 25086 25087
mp 25031 25060 25088
mp 25017 25026 25089
mp 25010 25013 25090
mp 427 4885 25091
* 1 25003
+ 25093 148
* 25094 328
+ 25095 5
= 25005 25096
spec 24975 25094 4885
s 852
* 25099 24971
+ 371 25100
* 1 24971
+ 25102 371
* 25103 423
+ 25104 17
= 25101 25105
* 24352 1
s 25107
* 24351 473
+ 25109 5
* 25108 25110
+ 473 25111
* 1 25110
+ 25113 473
* 25114 24352
+ 25115 5
= 25112 25116
all 25117
* 24379 1
s 25119
* 24378 17
+ 25121 5
* 25120 25122
+ 17 25123
* 1 25122
+ 25125 17
* 25126 24379
+ 25127 5
= 25124 25128
all 25129
all 25130
spec 850 327 4885
spec 25131 148 25132
spec 25118 5 25133
spec 25106 1 25134
mp 25097 25098 25135
intro 25136
mp 24977 25092 25137
intro 25138
mp 24980 4885 25139
* 895 1
= 25141 24985
imp 25142 89
all 25143
imp 25144 89
* 3419 1
= 25146 5
imp 25147 89
all 25148
imp 25149 89
= 9659 3425
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
imp 3423 25155
imp 25156 89
imp 25150 25157
imp 3432 25158
+ 25109 133
* 24914 25160
= 190 23621
imp 25162 89
all 25163
imp 25164 89
+ 23626 17
= 1009 25166
imp 25167 89
all 25168
imp 25169 89
imp 25170 89
imp 25165 25171
imp 25172 89
* 23621 1
= 25174 5
imp 25175 89
all 25176
imp 25177 89
+ 1009 5
= 25179 25166
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
imp 25165 25184
imp 25185 89
imp 25178 25186
imp 25173 25187
all 25188
* 2785 1
= 25190 5
imp 25191 89
all 25192
imp 25193 89
+ 1752 5
= 25195 2791
imp 25196 89
all 25197
imp 25198 89
imp 25199 89
imp 2789 25200
imp 25201 89
imp 25194 25202
imp 2798 25203
all 25204
all 25205
= 1952 429
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
imp 427 25211
imp 25212 89
+ 1952 5
= 25214 429
imp 25215 89
all 25216
imp 25217 89
imp 25218 89
imp 427 25219
imp 25220 89
imp 856 25221
imp 25213 25222
all 25223
all 25224
all 25225
spec 870 473 4885
spec 25226 371 25227
spec 25206 5 25228
spec 25189 1 25229
spec 25159 25161 25230
mp 908 25231 4885
= 25141 24982
imp 25233 89
all 25234
imp 25235 89
* 474 479
s 25237
* 25238 148
s 25239
= 25146 25240
imp 25241 89
all 25242
imp 25243 89
* 25240 5
= 25146 25245
imp 25246 89
all 25247
imp 25248 89
imp 25244 25249
= 25174 17
imp 25251 89
all 25252
imp 25253 89
= 25174 69
imp 25255 89
all 25256
imp 25257 89
imp 25254 25258
all 25259
spec 707 24911 4885
spec 25260 24914 25261
spec 25250 25160 25262
* 6 479
s 25264
* 25265 1
= 25266 25240
imp 25267 89
all 25268
imp 25269 89
imp 18284 25270
spec 25271 5 4885
mp 893 25272 4885
mp 25236 25263 25273
mp 25145 25232 25274
intro 25275
intro 25276
gen 25277
gen 25278
mp 24997 25140 25279
intro 25280
mp 25000 25006 25281
intro 25282
mp 24967 4885 25283
intro 25284
gen 25285
mp 24922 24945 25286
intro 25287
dne 25288
intro 25289
intro 25290
intro 25291
gen 25292
gen 25293
gen 25294
gen 25295
mp 932 24910 25296
intro 25297
mp 427 4885 4885
intro 25299
intro 25300
mp 435 4885 25301
intro 25302
dne 25303
mp 427 4885 25304
mp 433 4885 4885
intro 25306
intro 25307
mp 435 4885 25308
intro 25309
dne 25310
= 7274 24950
imp 25312 89
all 25313
imp 25314 89
= 25107 17
imp 25316 89
all 25317
+ 479 133
+ 24384 148
= 25319 25320
imp 25321 89
all 25322
imp 25323 89
* 8 24352
+ 25325 133
= 7274 25326
spec 25322 8 4885
* 18 24379
+ 25329 148
= 21632 25330
* 5 24352
+ 25332 133
= 1 479
refl 473
law 25335
subst 25334 473 25333 4885 25336
* 17 24379
+ 25338 148
+ 25339 1
= 25340 25330
* 24379 5
= 1 25342
refl 25107
law 25344
subst 25343 25107 17 4885 25345
subst 1363 17 25107 25346 16269
+ 25339 25342
= 25348 1
* 1 17215
* 5 17215
+ 1251 133
+ 25351 25352
+ 5 25353
+ 16064 25354
+ 25350 25355
+ 1 25356
= 1 25330
= 25330 1
+ 25351 1251
+ 5 25360
+ 16064 25361
+ 25350 25362
+ 1 25363
+ 25364 133
* 5 17281
* 17 17281
+ 25367 16211
+ 17 25368
+ 599 25369
+ 25366 25370
+ 5 25371
+ 25372 148
= 25373 1
+ 25363 133
+ 1 25375
+ 25371 148
+ 5 25377
= 25378 8
= 25377 1
+ 25362 133
+ 25350 25381
+ 25370 148
+ 25366 25383
+ 25366 1
= 25384 25385
= 25383 1
+ 25361 133
+ 16064 25388
+ 25369 148
+ 599 25390
= 25391 21210
= 25390 1
+ 25360 133
+ 5 25394
+ 25368 148
+ 17 25396
= 25397 25
+ 25368 1
+ 25367 16216
= 25399 25400
* 473 479
* 133 25402
+ 25403 5
+ 25404 1
+ 25403 8
= 25405 25406
all 25407
spec 23 25351 4885
spec 25408 1251 25409
spec 25401 133 25410
refl 25395
law 25412
subst 25398 25394 25353 25411 25413
+ 25369 1
+ 17 25399
= 25415 25416
+ 133 8
= 180 25418
all 25419
spec 23 5 4885
spec 25420 25360 25421
spec 25417 133 25422
subst 25393 25395 25354 25414 25423
refl 25389
law 25425
subst 25392 25388 25354 25424 25426
+ 25370 1
+ 599 25415
= 25428 25429
+ 21408 1
+ 19629 8
= 25431 25432
all 25433
spec 23 16064 4885
spec 25434 25361 25435
spec 25430 133 25436
subst 25387 25389 25355 25427 25437
refl 25382
law 25439
subst 25386 25381 25355 25438 25440
+ 25371 1
+ 25366 25428
= 25442 25443
* 17 25402
+ 25445 5
+ 25446 1
+ 25445 8
= 25447 25448
all 25449
spec 23 25350 4885
spec 25450 25362 25451
spec 25444 133 25452
subst 25380 25382 25356 25441 25453
refl 25376
law 25455
subst 25379 25375 25356 25454 25456
+ 25372 1
+ 5 25442
= 25458 25459
spec 23 1 4885
spec 22 25363 25461
spec 25460 133 25462
subst 25374 25376 25357 25457 25463
= 25330 18846
= 25329 1
+ 17215 371
+ 51 25467
* 13 25468
+ 17281 473
+ 51 25470
* 19853 25471
= 25472 1
+ 25350 16064
+ 1 25474
+ 25475 25361
+ 25366 599
+ 5 25477
+ 25478 25369
= 25479 1
+ 25474 25361
+ 1 25481
+ 25477 25369
+ 5 25483
= 25484 8
+ 25477 1
+ 25366 21210
= 25486 25487
spec 25450 16064 25451
spec 25488 25361 25489
refl 25482
law 25491
subst 25485 25481 25363 25490 25492
+ 25478 1
+ 5 25486
= 25494 25495
spec 22 25474 25461
spec 25496 25361 25497
subst 25480 25482 25364 25493 25498
* 1 25468
* 5 25468
+ 25500 25501
* 5 25471
* 17 25471
+ 25503 25504
= 25505 1
+ 25475 25501
+ 25478 25504
= 25508 25494
= 25504 1
* 5 25467
+ 13309 25511
* 17 25470
+ 13311 25513
= 25514 1
+ 5 25511
+ 17 25513
= 25517 25
+ 17281 1
* 17 25519
+ 25367 70
= 25520 25521
spec 13337 17215 13338
spec 25522 371 25523
refl 25516
law 25525
subst 25518 25511 25360 25524 25526
+ 1 25513
= 25514 25528
refl 25512
law 25530
subst 25529 13309 5 13326 25531
subst 25515 25516 25361 25527 25532
spec 13333 25467 13339
subst 25510 25512 25361 25533 25534
refl 25507
law 25536
subst 25509 25501 25361 25535 25537
+ 1 25504
= 25505 25539
= 25503 1
* 1 25467
+ 52 25542
* 5 25470
+ 13309 25544
= 25545 1
+ 1 25542
+ 5 25544
= 25548 8
* 5 25519
+ 25366 59
= 25550 25551
spec 74 1 4885
spec 73 17215 25553
spec 25552 371 25554
refl 25547
law 25556
subst 25549 25542 25474 25555 25557
+ 1 25544
= 25545 25559
spec 53 1 4885
refl 25543
law 25562
subst 25560 52 1 25561 25563
subst 25546 25547 25475 25558 25564
= 13302 13310
spec 73 51 25553
spec 25566 25467 25567
subst 25541 25543 25475 25565 25568
refl 25502
law 25570
subst 25540 25500 25475 25569 25571
subst 25506 25507 25476 25538 25572
* 19853 1
+ 59 70
= 25574 25575
spec 80 1 4885
spec 79 5 25577
spec 25576 25468 25578
subst 25473 25502 25476 25573 25579
subst 25473 25476 25364 25499 25580
* 13 24352
* 19853 24379
= 25583 25574
= 24379 1
+ 25467 51
+ 25470 51
= 25587 1
+ 51 371
+ 17215 25589
+ 17281 296
+ 51 25519
= 25591 25592
+ 25402 8
+ 25402 1
+ 5 25595
= 25594 25596
all 25597
spec 34 17215 4885
spec 25598 51 25599
spec 25593 371 25600
+ 17215 22428
+ 473 51
+ 17281 25603
= 25604 25519
spec 21704 51 21705
refl 25602
law 25607
subst 25605 22428 25589 25606 25608
+ 25470 1
+ 17281 16160
= 25610 25611
+ 25402 5
+ 25613 1
= 25614 25594
all 25615
spec 23 17215 4885
spec 25616 371 25617
spec 25612 51 25618
subst 25588 25602 25590 25609 25619
subst 25588 25590 25468 25601 25620
s 25467
= 1 25587
+ 25467 0
s 25624
+ 25470 0
s 25626
= 25627 214
add0 25467
law 25629
refl 25625
law 25631
subst 25628 25624 25467 25630 25632
addS 25467 0
law 25634
subst 25588 25625 25622 25633 25635
refl 25586
law 25637
subst 25623 25586 25622 25636 25638
= 24379 214
= 24378 1
* 22414 371
* 25589 473
= 25643 1
+ 371 17215
spec 21704 17215 21705
+ 2281 17215
+ 2765 17281
+ 1 17281
= 25648 25649
spec 56 371 4885
refl 25647
law 25652
subst 25650 2281 371 25651 25653
* 25589 1
+ 55 1154
= 25655 25656
spec 9157 148 9158
spec 25657 371 25658
subst 25644 25647 25645 25654 25659
subst 25644 25645 25467 25646 25660
= 24378 16101
= 372 1
= 1 22428
= 22428 1
+ 148 0
s 25666
= 22033 214
add0 148
law 25669
refl 25667
law 25671
subst 25668 25666 148 25670 25672
addS 148 0
law 25674
subst 25665 25667 369 25673 25675
refl 22426
law 25677
subst 25664 22426 369 25676 25678
subst 25663 22426 22414 22431 25679
refl 24351
law 25681
subst 25662 369 22414 25680 25682
subst 25641 25642 25467 25661 25683
refl 24352
law 25685
subst 25640 24351 25467 25684 25686
subst 25585 25622 25586 25639 25687
subst 25585 25586 25468 25621 25688
refl 25582
law 25690
subst 25584 24352 25468 25689 25691
= 25329 24384
refl 25325
law 25694
subst 25693 8 13 19875 25695
subst 25466 25582 25469 25692 25696
subst 25466 25469 25364 25581 25697
refl 25326
law 25699
subst 25465 25325 25364 25698 25700
subst 25359 25365 25357 25464 25701
subst 25358 25326 25357 25702 25700
+ 25354 25475
+ 16211 148
+ 25367 25705
+ 17 25706
+ 25707 25478
= 25708 1
+ 16064 25353
+ 25350 25710
+ 1 25711
+ 5 25712
+ 599 25706
+ 25366 25714
+ 5 25715
+ 17 25716
= 25717 1
+ 5 25711
+ 1 25719
+ 17 25715
+ 5 25721
= 25722 8
= 25721 1
+ 5 25710
+ 25350 25725
+ 17 25714
+ 25366 25727
= 25728 25385
+ 17 21210
+ 599 25
= 25730 25731
+ 5 134
= 25418 25733
all 25734
spec 34 5 4885
spec 25735 16064 25736
spec 25732 25353 25737
refl 25726
law 25739
subst 25729 25725 25355 25738 25740
+ 17 25385
+ 25366 25
= 25742 25743
spec 25735 25350 25736
spec 25744 25710 25745
subst 25724 25726 25356 25741 25746
refl 25720
law 25748
subst 25723 25719 25356 25747 25749
spec 25735 1 25736
spec 32 25711 25751
subst 25718 25720 25357 25750 25752
+ 25353 25475
+ 5 25754
+ 25706 25478
+ 17 25756
= 25757 25
= 25756 1
+ 16064 25352
+ 25350 25760
+ 1 25761
+ 25351 25762
+ 599 25705
+ 25366 25764
+ 5 25765
+ 25367 25766
= 25767 1
+ 25351 25761
+ 1 25769
+ 25367 25765
+ 5 25771
= 25772 8
= 25771 1
+ 25351 25760
+ 25350 25775
+ 25367 25764
+ 25366 25777
= 25778 25385
+ 25367 21210
+ 25367 1
+ 599 25781
= 25780 25782
+ 25403 1
+ 5 25784
= 25406 25785
all 25786
spec 34 25351 4885
spec 25787 16064 25788
spec 25783 25352 25789
refl 25776
law 25791
subst 25779 25775 25710 25790 25792
+ 25367 25385
+ 25366 25781
= 25794 25795
spec 25787 25350 25788
spec 25796 25760 25797
subst 25774 25776 25711 25793 25798
refl 25770
law 25800
subst 25773 25769 25711 25799 25801
+ 25367 8
+ 5 25781
= 25803 25804
spec 25787 1 25788
spec 25805 25761 25806
subst 25768 25770 25712 25802 25807
+ 25352 25475
+ 25351 25809
+ 25705 25478
+ 25367 25811
= 25812 25781
= 25811 1
+ 25350 21183
+ 1 25815
+ 1251 25816
+ 25366 21185
+ 5 25818
+ 16211 25819
= 25820 1
+ 1251 25815
+ 1 25822
+ 16211 25818
+ 5 25824
= 25825 8
= 25824 1
+ 1251 21183
+ 25350 25828
+ 16211 21185
+ 25366 25830
= 25831 25385
+ 16211 21210
+ 599 16216
= 25833 25834
+ 19557 8
+ 19557 1
+ 5 25837
= 25836 25838
all 25839
spec 34 1251 4885
spec 25840 16064 25841
spec 25835 133 25842
refl 25829
law 25844
subst 25832 25828 25760 25843 25845
+ 16211 25385
+ 25366 16216
= 25847 25848
spec 25840 25350 25841
spec 25849 21183 25850
subst 25827 25829 25761 25846 25851
refl 25823
law 25853
subst 25826 25822 25761 25852 25854
+ 16211 8
+ 5 16216
= 25856 25857
spec 25840 1 25841
spec 25858 25815 25859
subst 25821 25823 25762 25855 25860
+ 133 25475
+ 1251 25862
+ 148 25478
+ 16211 25864
= 25865 16216
= 25864 1
+ 133 25474
+ 1 25868
+ 148 25477
+ 5 25870
= 25871 8
= 25870 1
+ 25350 21223
+ 148 599
+ 25366 25875
= 25876 25385
refl 25874
law 25878
subst 25877 21223 21183 21224 25879
+ 148 25385
+ 25366 149
= 25881 25882
+ 371 8
+ 5 16146
= 25884 25885
all 25886
spec 34 133 4885
spec 25887 25350 25888
spec 25883 16064 25889
subst 25873 25874 25815 25880 25890
refl 25869
law 25892
subst 25872 25868 25815 25891 25893
spec 25887 1 25888
spec 22421 25474 25895
subst 25867 25869 25816 25894 25896
refl 25863
law 25898
subst 25866 25862 25816 25897 25899
+ 25705 1
+ 16211 149
= 25901 25902
+ 21455 1
= 25904 25836
all 25905
spec 23 1251 4885
spec 25906 133 25907
spec 25903 25475 25908
subst 25814 25863 25817 25900 25909
subst 25814 25817 25762 25861 25910
refl 25810
law 25912
subst 25813 25809 25762 25911 25913
+ 25706 1
+ 25367 25901
= 25915 25916
spec 25408 25352 25409
spec 25917 25475 25918
subst 25759 25810 25763 25914 25919
subst 25759 25763 25712 25808 25920
refl 25755
law 25922
subst 25758 25754 25712 25921 25923
+ 25707 1
+ 17 25915
= 25925 25926
spec 25420 25353 25421
spec 25927 25475 25928
subst 25709 25755 25713 25924 25929
subst 25709 25713 25357 25753 25930
+ 25354 25107
+ 25707 25342
= 25933 25925
= 25342 1
* 25468 1
* 25471 5
= 25937 1
* 25467 1
+ 55 25939
* 25470 5
+ 458 25941
= 25942 1
+ 1 25939
+ 5 25941
= 25945 8
= 25941 1
+ 17504 1154
* 17281 5
+ 25949 1215
= 25950 1
+ 25350 1154
+ 25366 1215
= 25953 25385
refl 25952
law 25955
subst 25954 1154 16064 21160 25956
= 25950 20165
= 25949 1
* 148 16064
* 371 599
= 25961 1
* 16009 371
* 1251 1
* 5 1154
= 25964 25965
spec 85 148 17574
spec 25966 371 25967
* 1455 371
* 1152 473
= 25970 16101
spec 17453 1 17454
refl 25969
law 25973
subst 25971 1455 16009 25972 25974
= 1 25970
spec 17677 1 17678
spec 17489 371 25977
subst 25976 25969 25960 25978 25974
subst 25962 25969 25963 25975 25979
subst 25962 25963 25350 25968 25980
* 371 1215
= 25982 1154
refl 17505
law 25984
subst 25983 1154 16064 21160 25985
* 17281 1
* 371 1217
= 25987 25988
spec 17677 371 17678
spec 25989 1 25990
subst 25959 17505 25960 25986 25991
subst 25959 25960 25350 25981 25992
refl 25948
law 25994
subst 25958 17504 25350 25993 25995
subst 25951 25952 25474 25957 25996
* 25470 1
+ 25987 1217
= 25998 25999
* 25613 1
* 25402 1
+ 26002 59
= 26001 26003
all 26004
spec 80 17215 4885
spec 26005 371 26006
spec 26000 1 26007
subst 25947 25948 25474 25997 26008
refl 25944
law 26010
subst 25946 25939 25474 26009 26011
+ 1 25941
= 25942 26013
refl 25940
law 26015
subst 26014 55 1 14270 26016
subst 25943 25944 25475 26012 26017
* 25471 1
+ 55 25998
= 26019 26020
spec 9157 25467 9158
spec 26021 1 26022
subst 25938 25940 25475 26018 26023
= 25342 64
subst 26025 24352 25468 25689 25345
subst 25935 25936 25475 26024 26026
refl 25932
law 26028
subst 25934 25107 25475 26027 26029
+ 1 25342
= 25348 26031
= 25339 1
= 25339 18846
= 25338 1
= 25338 70
refl 25332
law 26037
subst 26036 24352 25468 25689 26038
subst 26035 25501 25361 25535 26039
refl 25333
law 26041
subst 26034 25332 25361 26040 26042
subst 26033 25388 25354 25424 26043
+ 25333 25107
refl 26045
law 26046
subst 26032 25333 25354 26044 26047
subst 25349 25932 25704 26030 26048
subst 25349 25704 25357 25931 26049
subst 25349 25357 25326 25703 26050
subst 25341 25107 17 25347 26051
subst 25331 25333 473 25337 26052
mp 25327 25328 26053
intro 26054
mp 25324 4885 26055
intro 26056
gen 26057
mp 25318 4885 26058
intro 26059
dne 26060
mp 25315 4885 26061
intro 26062
gen 26063
mp 432 25311 26064
intro 26065
dne 26066
mp 861 25305 26067
intro 26068
intro 26069
intro 26070
gen 26071
gen 26072
gen 26073
gen 26074
gen 26075
mp 871 25298 26076
intro 26077
* 665 1550
+ 133 26079
= 26080 1
* 1 17172
* 133 133
* 17 26083
* 1 26084
+ 17 1201
+ 5 26086
+ 26085 26087
+ 17557 26088
+ 26082 26089
+ 64 26090
* 5 1550
+ 26092 133
* 26093 369
+ 26094 17
= 1 26095
= 26095 1
+ 26085 26086
+ 17557 26098
+ 26082 26099
+ 64 26100
+ 26101 5
* 5 1199
* 148 148
* 133 26104
* 5 26105
+ 133 16910
+ 26106 26107
+ 17457 26108
+ 26103 26109
+ 16942 26110
+ 26111 17
= 26112 1
+ 26100 5
+ 64 26114
+ 26110 17
+ 16942 26116
+ 16942 1
= 26117 26118
= 26116 1
+ 26099 5
+ 26082 26121
+ 26109 17
+ 26103 26123
+ 26103 1
= 26124 26125
= 26123 1
+ 26098 5
+ 17557 26128
+ 26108 17
+ 17457 26130
+ 17457 1
= 26131 26132
= 26130 1
+ 26086 5
+ 26085 26135
+ 26107 17
+ 26106 26137
+ 26106 1
= 26138 26139
= 26137 1
+ 5 1201
+ 17 26142
+ 133 25
+ 17 134
= 26144 26145
spec 22422 5 22423
spec 26146 1201 26147
+ 1201 5
+ 17 26149
+ 16910 17
+ 133 26151
= 26152 134
spec 21134 5 21135
refl 26150
law 26155
subst 26153 26149 26142 26154 26156
+ 26107 1
+ 133 21132
= 26158 26159
spec 22439 1201 22440
spec 26160 5 26161
subst 26141 26150 26143 26157 26162
subst 26141 26143 26087 26148 26163
refl 26136
law 26165
subst 26140 26135 26087 26164 26166
+ 26108 1
+ 26106 26158
= 26168 26169
* 371 371
* 148 26171
* 17 26172
+ 26173 5
+ 26174 1
+ 26173 8
= 26175 26176
all 26177
spec 23 26085 4885
spec 26178 26086 26179
spec 26170 5 26180
subst 26134 26136 26088 26167 26181
refl 26129
law 26183
subst 26133 26128 26088 26182 26184
+ 26109 1
+ 17457 26168
= 26186 26187
* 17 17215
+ 26189 5
+ 26190 1
+ 26189 8
= 26191 26192
all 26193
spec 23 17557 4885
spec 26194 26098 26195
spec 26188 5 26196
subst 26127 26129 26089 26185 26197
refl 26122
law 26199
subst 26126 26121 26089 26198 26200
+ 26110 1
+ 26103 26186
= 26202 26203
* 17 1044
+ 26205 5
+ 26206 1
+ 26205 8
= 26207 26208
all 26209
spec 23 26082 4885
spec 26210 26099 26211
spec 26204 5 26212
subst 26120 26122 26090 26201 26213
refl 26115
law 26215
subst 26119 26114 26090 26214 26216
+ 26111 1
+ 16942 26202
= 26218 26219
+ 26149 1
+ 1201 8
= 26221 26222
all 26223
spec 23 64 4885
spec 26224 26100 26225
spec 26220 5 26226
subst 26113 26115 26091 26217 26227
= 26095 42
= 26094 1
+ 17557 17
+ 64 26231
* 26232 22370
+ 17457 133
+ 16942 26234
* 26235 22414
= 26236 1
+ 64 26082
+ 26238 26099
+ 16942 26103
+ 26240 1
+ 16942 26125
= 26241 26242
spec 26224 26082 26225
spec 26243 26099 26244
* 64 22370
* 26231 22370
+ 26246 26247
* 16942 22414
* 26234 22414
+ 26249 26250
= 26251 1
+ 26238 26247
+ 26240 26250
= 26254 26241
= 26250 1
+ 17557 26085
+ 26257 26086
+ 17457 26106
+ 26259 1
+ 17457 26139
= 26260 26261
spec 26194 26085 26195
spec 26262 26086 26263
* 17557 22370
* 17 22370
+ 26265 26266
* 17457 22414
* 133 22414
+ 26268 26269
= 26270 1
+ 26257 26266
+ 26259 26269
= 26273 26260
= 26269 1
+ 13311 1201
* 133 51
+ 26277 16910
= 26278 21133
refl 26276
law 26280
subst 26279 13311 17 16977 26281
* 133 296
+ 26277 696
= 26283 26284
spec 21217 51 21218
spec 26285 133 26286
subst 26275 26276 26086 26282 26287
refl 26272
law 26289
subst 26274 26266 26086 26288 26290
+ 1 26269
= 26270 26292
= 26268 1
* 17557 51
* 17557 133
+ 26295 26296
* 17457 51
* 17457 148
+ 26298 26299
= 26300 1
+ 17557 26296
+ 17457 26299
= 26303 26132
= 26299 1
* 1201 133
* 1 26306
* 16910 148
* 5 26308
= 26309 59
spec 17626 133 17627
refl 26307
law 26312
subst 26310 26306 26084 26311 26313
* 17457 1
* 5 17624
= 26315 26316
spec 85 1201 17574
spec 26317 133 26318
subst 26305 26307 26085 26314 26319
refl 26302
law 26321
subst 26304 26296 26085 26320 26322
+ 1 26299
= 26300 26324
spec 53 17557 4885
refl 26297
law 26327
subst 26325 26295 17557 26326 26328
subst 26301 26302 26257 26323 26329
* 17457 296
+ 26298 26315
= 26331 26332
* 26189 8
* 26189 5
* 26189 1
+ 26335 26336
= 26334 26337
all 26338
spec 74 17557 4885
spec 26339 51 26340
spec 26333 133 26341
subst 26294 26297 26257 26330 26342
refl 26267
law 26344
subst 26293 26265 26257 26343 26345
subst 26271 26272 26258 26291 26346
* 26234 1
+ 26315 696
= 26348 26349
* 26190 1
+ 26336 59
= 26351 26352
all 26353
spec 80 17557 4885
spec 26354 17 26355
spec 26350 22370 26356
subst 26256 26267 26258 26347 26357
subst 26256 26258 26099 26264 26358
refl 26253
law 26360
subst 26255 26247 26099 26359 26361
+ 1 26250
= 26251 26363
= 26249 1
* 64 51
* 64 133
+ 26366 26367
* 16942 51
* 16942 148
+ 26369 26370
= 26371 1
+ 64 26367
+ 16942 26370
= 26374 26118
* 16942 1
* 5 70
= 26376 26377
spec 85 5 17574
spec 26378 133 26379
refl 26373
law 26381
subst 26375 26367 26082 26380 26382
+ 1 26370
= 26371 26384
spec 53 64 4885
refl 26368
law 26387
subst 26385 26366 64 26386 26388
subst 26372 26373 26238 26383 26389
* 16942 296
+ 26369 26376
= 26391 26392
* 1201 8
* 1201 5
+ 26395 17596
= 26394 26396
all 26397
spec 74 64 4885
spec 26398 51 26399
spec 26393 133 26400
subst 26365 26368 26238 26390 26401
refl 26248
law 26403
subst 26364 26246 26238 26402 26404
subst 26252 26253 26239 26362 26405
* 26235 1
+ 26376 26348
= 26407 26408
* 26149 1
+ 17596 59
= 26410 26411
all 26412
spec 80 64 4885
spec 26413 26231 26414
spec 26409 22370 26415
subst 26237 26248 26239 26406 26416
subst 26237 26239 26101 26245 26417
* 26232 308
* 26235 369
= 26420 26407
= 369 1
spec 19498 51 19499
= 1 22426
= 22426 1
= 25667 214
refl 22393
law 26427
subst 26426 18230 133 18232 26428
addS 133 0
law 26430
subst 26425 22393 308 26429 26431
refl 3112
law 26433
subst 26424 3112 308 26432 26434
subst 26422 3112 22370 26423 26435
refl 26419
law 26437
subst 26421 308 22370 26436 26438
* 1 369
= 26094 26440
= 26093 1
+ 64 17557
+ 26443 17
+ 16942 17457
+ 26445 1
+ 16942 26132
= 26446 26447
spec 26224 17557 26225
spec 26448 17 26449
= 26093 21632
= 26092 1
* 1 26142
* 5 25
+ 16942 59
= 26454 26455
spec 73 5 25553
spec 26456 1201 26457
= 26092 59
= 1550 1
= 1550 42
refl 840
law 26462
subst 26461 750 1201 17566 26463
subst 26460 26149 26142 26154 26464
refl 843
law 26466
subst 26459 840 26142 26465 26467
subst 26452 26453 26443 26458 26468
refl 844
law 26470
subst 26451 843 26443 26469 26471
subst 26442 26444 26232 26450 26472
refl 845
law 26474
subst 26441 844 26232 26473 26475
subst 26230 26419 26233 26439 26476
subst 26230 26233 26101 26418 26477
refl 846
law 26479
subst 26229 845 26101 26478 26480
subst 26097 26102 26091 26228 26481
subst 26096 846 26091 26482 26480
+ 26085 26142
+ 17557 26484
+ 26082 26485
+ 64 26486
+ 17 26487
+ 17 16910
+ 26106 26489
+ 17457 26490
+ 26103 26491
+ 16942 26492
+ 133 26493
= 26494 1
+ 17 26486
+ 64 26496
+ 133 26492
+ 16942 26498
= 26499 26118
= 26498 1
+ 17 26485
+ 26082 26502
+ 133 26491
+ 26103 26504
= 26505 26125
= 26504 1
+ 17 26484
+ 17557 26508
+ 133 26490
+ 17457 26510
= 26511 26132
= 26510 1
+ 26085 26143
+ 133 26489
+ 26106 26515
= 26516 26139
refl 26514
law 26518
subst 26517 26143 26087 26148 26519
+ 133 26139
+ 26106 134
= 26521 26522
spec 22422 26085 22423
spec 26523 26142 26524
subst 26513 26514 26088 26520 26525
refl 26509
law 26527
subst 26512 26508 26088 26526 26528
+ 133 26132
+ 17457 134
= 26530 26531
spec 22422 17557 22423
spec 26532 26484 26533
subst 26507 26509 26089 26529 26534
refl 26503
law 26536
subst 26506 26502 26089 26535 26537
+ 133 26125
+ 26103 134
= 26539 26540
spec 22422 26082 22423
spec 26541 26485 26542
subst 26501 26503 26090 26538 26543
refl 26497
law 26545
subst 26500 26496 26090 26544 26546
+ 133 26118
+ 16942 134
= 26548 26549
spec 22422 64 22423
spec 26550 26486 26551
subst 26495 26497 26091 26547 26552
= 26080 134
= 26079 1
+ 1 583
+ 51 26556
* 26557 26142
+ 5 17173
+ 51 26559
* 26560 26489
= 26561 1
+ 26082 26257
+ 64 26563
+ 26142 26564
+ 26103 26259
+ 16942 26566
+ 26489 26567
= 26568 1
+ 26085 1201
+ 17557 26570
+ 26082 26571
+ 64 26572
+ 5 26573
+ 26106 16910
+ 17457 26575
+ 26103 26576
+ 16942 26577
+ 17 26578
= 26579 1
+ 5 26572
+ 64 26581
+ 17 26577
+ 16942 26583
= 26584 26118
= 26583 1
+ 5 26571
+ 26082 26587
+ 17 26576
+ 26103 26589
= 26590 26125
= 26589 1
+ 5 26570
+ 17557 26593
+ 17 26575
+ 17457 26595
= 26596 26132
+ 17 26139
+ 26106 25
= 26598 26599
spec 25735 26085 25736
spec 26600 1201 26601
refl 26594
law 26603
subst 26597 26593 26484 26602 26604
+ 17 26132
+ 17457 25
= 26606 26607
spec 25735 17557 25736
spec 26608 26570 26609
subst 26592 26594 26485 26605 26610
refl 26588
law 26612
subst 26591 26587 26485 26611 26613
+ 17 26125
+ 26103 25
= 26615 26616
spec 25735 26082 25736
spec 26617 26571 26618
subst 26586 26588 26486 26614 26619
refl 26582
law 26621
subst 26585 26581 26486 26620 26622
+ 17 26118
+ 16942 25
= 26624 26625
spec 25735 64 25736
spec 26626 26572 26627
subst 26580 26582 26487 26623 26628
+ 1201 26564
+ 5 26630
+ 16910 26567
+ 17 26632
= 26633 25
= 26632 1
+ 1201 26563
+ 64 26636
+ 16910 26566
+ 16942 26638
= 26639 26118
= 26638 1
+ 1201 26257
+ 26082 26642
+ 16910 26259
+ 26103 26644
= 26645 26125
= 26644 1
+ 1201 26085
+ 17557 26648
+ 16910 26106
+ 17457 26650
= 26651 26132
spec 21134 26085 21135
refl 26649
law 26654
subst 26652 26648 26570 26653 26655
+ 16910 26132
+ 17457 21132
= 26657 26658
+ 17215 8
+ 17215 1
+ 5 26661
= 26660 26662
all 26663
spec 34 1201 4885
spec 26664 17557 26665
spec 26659 26085 26666
subst 26647 26649 26571 26656 26667
refl 26643
law 26669
subst 26646 26642 26571 26668 26670
+ 16910 26125
+ 26103 21132
= 26672 26673
spec 26664 26082 26665
spec 26674 26257 26675
subst 26641 26643 26572 26671 26676
refl 26637
law 26678
subst 26640 26636 26572 26677 26679
+ 16910 26118
+ 16942 21132
= 26681 26682
spec 26664 64 26665
spec 26683 26563 26684
subst 26635 26637 26573 26680 26685
refl 26631
law 26687
subst 26634 26630 26573 26686 26688
+ 26489 1
+ 17 21132
= 26690 26691
spec 25420 1201 25421
spec 26692 26564 26693
subst 26569 26631 26574 26689 26694
subst 26569 26574 26487 26629 26695
* 51 26142
* 26556 26142
+ 26697 26698
* 51 26489
* 26559 26489
+ 26700 26701
= 26702 1
+ 26142 26698
+ 26489 26701
= 26705 26690
= 26701 1
+ 26082 26085
+ 26443 26708
+ 26103 26106
+ 26445 26710
= 26711 1
+ 17557 26708
+ 64 26713
+ 17457 26710
+ 16942 26715
= 26716 26118
+ 17457 26125
+ 26103 26132
= 26718 26719
+ 26189 1
+ 5 26721
= 26192 26722
all 26723
spec 34 17557 4885
spec 26724 26082 26725
spec 26720 26085 26726
refl 26714
law 26728
subst 26717 26713 26563 26727 26729
spec 26448 26708 26449
subst 26712 26714 26564 26730 26731
* 583 26142
+ 26453 26733
* 5 26489
* 17173 26489
+ 26735 26736
= 26737 1
+ 26443 26733
+ 26445 26736
= 26740 26446
= 26736 1
* 583 5
* 583 1201
+ 26743 26744
* 17173 17
* 17173 16910
+ 26746 26747
= 26748 1
+ 26082 26744
+ 26103 26747
= 26751 26125
= 26747 1
* 133 1201
* 1 26754
* 148 16910
* 5 26756
= 26757 59
= 26756 1
* 750 133
* 1549 148
= 26761 16009
refl 26760
law 26763
subst 26762 750 1201 17566 26764
= 1 26761
* 148 696
= 17544 26767
spec 17490 17 17491
spec 26768 133 26769
subst 26766 26760 26754 26770 26764
subst 26759 26760 26306 26765 26771
subst 26759 26306 26084 26311 26772
refl 26755
law 26774
subst 26758 26754 26084 26773 26775
spec 17573 1201 17575
subst 26753 26755 26085 26776 26777
refl 26750
law 26779
subst 26752 26744 26085 26778 26780
+ 1 26747
= 26748 26782
= 26746 1
* 1 169
* 5 167
= 26786 59
refl 26785
law 26788
subst 26787 169 17172 17480 26789
spec 17573 5 17575
subst 26784 26785 26082 26790 26791
refl 26745
law 26793
subst 26783 26743 26082 26792 26794
subst 26749 26750 26708 26781 26795
* 17173 25
+ 26746 17571
= 26797 26798
* 1680 8
* 1680 5
* 1680 1
+ 26801 26802
= 26800 26803
all 26804
spec 74 583 4885
spec 26805 5 26806
spec 26799 1201 26807
subst 26742 26745 26708 26796 26808
refl 26739
law 26810
subst 26741 26733 26708 26809 26811
+ 1 26736
= 26737 26813
refl 26734
law 26815
subst 26814 26453 26443 26458 26816
subst 26738 26739 26709 26812 26817
* 26559 1
+ 59 17571
= 26819 26820
spec 79 583 25577
spec 26821 26142 26822
subst 26707 26734 26709 26818 26823
subst 26707 26709 26564 26732 26824
refl 26704
law 26826
subst 26706 26698 26564 26825 26827
+ 1 26701
= 26702 26829
= 26700 1
* 51 1201
+ 458 26832
* 51 16910
+ 1859 26834
= 26835 1
+ 5 26832
+ 17 26834
= 26838 25
spec 56 1201 4885
refl 26837
law 26841
subst 26839 26832 1201 26840 26842
+ 1 26834
= 26835 26844
spec 56 5 4885
refl 26833
law 26847
subst 26845 458 5 26846 26848
subst 26836 26837 26142 26843 26849
* 51 25
+ 1859 55
= 26851 26852
* 51 8
+ 458 55
= 26854 26855
all 26856
spec 74 51 4885
spec 26857 5 26858
spec 26853 1201 26859
subst 26831 26833 26142 26850 26860
refl 26699
law 26862
subst 26830 26697 26142 26861 26863
subst 26703 26704 26565 26828 26864
* 26560 1
+ 55 26819
= 26866 26867
spec 9157 26556 9158
spec 26868 26142 26869
subst 26562 26699 26565 26865 26870
subst 26562 26565 26487 26696 26871
* 26557 840
* 26560 1550
= 26874 26866
refl 26873
law 26876
subst 26875 840 26142 26465 26877
* 1 1550
= 26079 26879
= 665 1
+ 26556 51
+ 26559 51
= 26883 1
+ 51 583
+ 1 26885
+ 5 296
+ 51 8
= 26887 26888
spec 34 1 4885
spec 33 51 26890
spec 26889 583 26891
+ 583 51
+ 1 26893
+ 17173 51
+ 5 26895
= 26896 8
+ 17173 1
+ 1 17173
= 26898 26899
spec 15 583 4885
spec 26900 51 26901
refl 26894
law 26903
subst 26897 26893 26885 26902 26904
+ 26559 1
+ 5 26898
= 26906 26907
spec 22 583 25461
spec 26908 51 26909
subst 26884 26894 26886 26905 26910
subst 26884 26886 26557 26892 26911
s 26556
= 1 26883
+ 26556 0
s 26915
+ 26559 0
s 26917
= 26918 214
add0 26556
law 26920
refl 26916
law 26922
subst 26919 26915 26556 26921 26923
addS 26556 0
law 26925
subst 26884 26916 26913 26924 26926
refl 26882
law 26928
subst 26914 26882 26913 26927 26929
= 665 214
= 377 1
* 22370 1
* 22414 5
= 26934 1
+ 55 696
+ 458 1453
= 26937 1
+ 1 696
+ 5 1453
= 26940 8
refl 26939
law 26942
subst 26941 696 583 17580 26943
+ 1 1453
= 26937 26945
refl 26936
law 26947
subst 26946 55 1 14270 26948
subst 26938 26939 26556 26944 26949
* 22414 1
+ 55 1455
= 26951 26952
spec 9157 133 9158
spec 26953 1 26954
subst 26935 26936 26556 26950 26955
= 377 64
refl 313
law 26958
subst 26957 308 22370 26436 26959
subst 26932 26933 26556 26956 26960
refl 839
law 26962
subst 26931 313 26556 26961 26963
subst 26881 26913 26882 26930 26964
subst 26881 26882 26557 26912 26965
refl 841
law 26967
subst 26880 839 26557 26966 26968
subst 26555 26873 26558 26878 26969
subst 26555 26558 26487 26872 26970
refl 842
law 26972
subst 26554 841 26487 26971 26973
subst 26081 26488 26091 26553 26974
subst 26081 26091 846 26483 26975
gen 26976
gen 26977
gen 26978
gen 26979
mp 851 26078 26980
intro 26981
imp 820 24918
all 26983
imp 26984 89
all 26985
imp 26986 89
imp 225 26987
all 26988
spec 26988 1 4885
mp 107 26990 14341
intro 26991
imp 312 24918
all 26993
imp 26994 89
all 26995
imp 26996 89
imp 365 26997
imp 26988 26998
all 26999
= 7 0
imp 27001 89
all 27002
imp 27003 89
imp 27004 829
all 27005
imp 27006 89
all 27007
imp 27008 89
imp 112 27009
ind 26988
s 18740
* 27012 1
* 328 0
s 27014
= 27013 27015
imp 27016 89
all 27017
imp 27018 89
imp 27004 27019
all 27020
spec 27007 0 4885
spec 202 1 4885
imp 112 207
imp 598 27024
spec 17845 0 17846
spec 27025 1 27026
mp 27004 27027 4885
mp 112 27028 14367
mp 201 27023 27029
intro 27030
dne 27031
intro 27032
gen 27033
mp 27021 27022 27034
intro 27035
intro 27036
mp 27010 27011 27037
spec 24860 5 24861
mp 123 27039 24863
mp 365 27040 4885
mp 225 4885 27041
* 24379 17
s 27043
= 24928 27044
imp 27045 89
all 27046
imp 27047 89
imp 17826 27048
all 27049
imp 27050 89
all 27051
imp 27052 89
* 781 5
= 27054 25108
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
all 27059
* 895 5
= 27061 25120
imp 27062 89
all 27063
imp 27064 89
imp 27065 89
all 27066
imp 27067 89
imp 1517 27068
imp 25064 27069
imp 24377 27070
imp 14320 27071
imp 18731 9493
imp 300 27073
all 27074
* 972 5
s 25146
= 27076 27077
imp 27078 89
all 27079
imp 27080 89
imp 27081 89
all 27082
imp 27083 89
imp 365 27084
imp 17813 27085
imp 27075 27086
imp 17921 27087
all 27088
imp 765 17307
imp 300 27090
all 27091
* 1004 5
* 2301 1
s 27094
= 27093 27095
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
all 27100
imp 27101 89
imp 365 27102
imp 776 27103
imp 27092 27104
imp 3548 27105
all 27106
all 27107
spec 797 133 4885
spec 27108 17 27109
spec 27089 17 27110
spec 27072 5 27111
mp 761 27112 4885
mp 772 27113 4885
spec 107 17 4885
mp 17711 27114 27115
mp 1026 27116 4885
* 25238 17
s 27118
= 25266 27119
imp 27120 89
all 27121
imp 27122 89
imp 20420 27123
all 27124
imp 27125 89
all 27126
imp 27127 89
= 7 474
imp 27129 89
all 27130
imp 27131 89
* 24632 1
* 24660 17
s 27134
= 27133 27135
imp 27136 89
all 27137
imp 27138 89
imp 27132 27139
all 27140
imp 27141 89
all 27142
imp 27143 89
* 148 27119
+ 27145 17
* 25238 27146
s 27147
= 25266 27148
imp 27149 89
all 27150
imp 27151 89
imp 20420 27152
all 27153
* 17 25108
+ 27155 1
spec 27142 27156 4885
* 1004 1
= 27158 5
imp 27159 89
all 27160
imp 27161 89
s 25342
* 24982 27163
* 133 27163
+ 27165 5
* 24379 27166
s 27167
= 1 27148
* 25238 1
s 27170
* 148 27171
+ 27172 1
* 25238 27173
s 27174
* 25240 27171
= 27175 27176
* 24660 1
s 27178
* 5 27179
+ 27180 1
* 24660 27181
s 27182
* 24660 5
s 27184
* 27185 27179
= 27183 27186
all 27187
spec 808 24379 4885
spec 27188 133 27189
spec 27177 5 27190
refl 27168
law 27192
subst 27169 27168 27164 27191 27193
imp 18141 89
* 25240 27119
= 25266 27196
imp 27197 89
all 27198
imp 27199 89
* 24660 371
s 27201
= 27158 27202
imp 27203 89
all 27204
imp 27205 89
* 27202 5
= 27158 27207
imp 27208 89
all 27209
imp 27210 89
imp 27206 27211
= 25190 17
imp 27213 89
all 27214
imp 27215 89
= 25190 69
imp 27217 89
all 27218
imp 27219 89
imp 27216 27220
all 27221
* 214 473
s 27223
spec 707 27224 4885
spec 27222 24982 27225
spec 27212 27163 27226
= 27133 27202
imp 27228 89
all 27229
imp 27230 89
imp 18284 27231
spec 27232 1 4885
spec 231 1 4885
spec 230 148 27234
spec 709 148 17827
mp 20420 27236 4885
mp 23851 27235 27237
mp 27195 27238 4885
mp 1558 27233 27239
mp 25270 27227 27240
mp 27200 4885 27241
intro 27242
* 24660 133
s 27244
* 27202 27245
= 27133 27246
imp 27247 89
all 27248
imp 27249 89
subst 1323 1 148 4885 14376
* 474 536
s 27252
* 27253 1
= 27254 5
imp 27255 89
all 27256
imp 27257 89
* 27163 24982
= 1 27196
* 25240 1
* 1 25240
= 27261 27262
spec 66 24982 4885
spec 27263 27163 27264
refl 27164
law 27266
subst 27260 27164 27259 27265 27267
* 23677 1
= 27269 27119
imp 27270 89
all 27271
imp 27272 89
= 27254 27245
imp 27274 89
all 27275
imp 27276 89
* 27245 5
= 27254 27278
imp 27279 89
all 27280
imp 27281 89
imp 27277 27282
* 2378 1009
s 27284
* 27285 1
= 27286 17
imp 27287 89
all 27288
imp 27289 89
= 27286 69
imp 27291 89
all 27292
imp 27293 89
imp 27290 27294
all 27295
spec 707 23648 4885
spec 27296 27163 27297
spec 27283 24982 27298
* 23648 17
= 27300 27163
spec 27271 17 4885
mp 27301 27302 4885
intro 27303
mp 27273 27299 27304
subst 27258 27259 27164 27268 27305
subst 27250 148 1 27251 27306
mp 27200 4885 27307
intro 27308
mp 27195 27243 27309
intro 27310
dne 27311
subst 27162 27164 27168 27194 27312
intro 27313
gen 27314
mp 27154 27157 27315
intro 27316
mp 27144 4885 27317
intro 27318
gen 27319
mp 27057 4885 27320
intro 27321
dne 27322
mp 27128 4885 27323
intro 27324
gen 27325
mp 27060 27117 27326
intro 27327
dne 27328
mp 27053 4885 27329
intro 27330
gen 27331
mp 26986 27042 27332
intro 27333
dne 27334
intro 27335
intro 27336
gen 27337
mp 27000 27038 27338
mp 26989 26992 27339
intro 27340
intro 27341
gen 27342
gen 27343
mp 838 26982 27344
intro 27345
s 169
* 17 27347
+ 27348 5
* 133 27349
s 27350
= 27351 1
* 17 17
* 5 27353
* 1 27354
+ 13317 16942
+ 27355 27356
+ 51 27357
s 750
* 27359 27347
= 1 27360
= 27360 1
+ 51 16942
+ 51 13317
* 27363 27364
+ 51 1201
+ 51 17172
* 27366 27367
= 27368 1
+ 27355 16942
+ 27364 27370
* 5 26084
+ 27372 1201
+ 27367 27373
= 27374 1
+ 13317 27370
+ 51 27376
+ 17172 27373
+ 51 27378
= 27379 296
+ 27372 1
+ 17172 27381
+ 17172 1
+ 27372 27383
= 27382 27384
+ 1199 8
+ 1199 1
+ 5 27387
= 27386 27388
all 27389
spec 34 13317 4885
spec 27390 27355 27391
spec 27385 16942 27392
refl 27377
law 27394
subst 27380 27376 27357 27393 27395
+ 27367 1
+ 51 27383
= 27397 27398
+ 7018 1
= 27400 26888
all 27401
spec 23 51 4885
spec 27402 13317 27403
spec 27399 27370 27404
subst 27375 27377 27358 27396 27405
* 51 27364
* 16942 27364
+ 27407 27408
* 51 27367
* 1201 27367
+ 27410 27411
= 27412 1
+ 27364 27408
+ 27367 27411
= 27415 27397
= 27411 1
+ 16942 27355
+ 1201 1
+ 1 1201
= 27419 27420
spec 15 16942 4885
spec 27421 27355 27422
* 16942 13317
+ 26369 27424
* 1201 51
* 1201 17172
+ 27426 27427
= 27428 1
+ 16942 27424
+ 1201 27427
= 27431 27419
= 27427 1
* 1 27353
* 5 27434
* 5 26083
* 17 27436
= 27437 1
* 64 27353
spec 26378 27353 26379
* 59 27353
* 69 26083
* 1 26083
= 27442 27443
refl 27441
law 27445
subst 27444 59 64 13320 27446
= 1 27442
spec 17472 1 17473
spec 84 27353 27449
subst 27448 27441 27435 27450 27446
subst 27438 27441 27439 27447 27451
subst 27438 27439 27355 27440 27452
* 17 13317
* 5 27454
* 133 17172
* 17 27456
= 27457 70
= 27456 1
* 13317 17
spec 17603 17 17604
* 70 17
* 169 133
= 27463 583
refl 27462
law 27465
subst 27464 70 13317 17063 27466
= 1 27463
spec 17471 17 17614
subst 27468 27462 27454 27469 27466
subst 27459 27462 27460 27467 27470
subst 27459 27460 27434 27461 27471
refl 27455
law 27473
subst 27458 27454 27434 27472 27474
spec 19633 13317 19634
subst 27433 27455 27435 27475 27476
subst 27433 27435 27355 27453 27477
refl 27430
law 27479
subst 27432 27424 27355 27478 27480
+ 1 27427
= 27428 27482
spec 53 16942 4885
refl 27425
law 27485
subst 27483 26369 16942 27484 27486
subst 27429 27430 27418 27481 27487
* 1201 296
+ 27426 17596
= 27489 27490
* 16910 8
+ 17459 17624
= 27492 27493
all 27494
spec 74 16942 4885
spec 27495 51 27496
spec 27491 13317 27497
subst 27417 27425 27418 27488 27498
subst 27417 27418 27370 27423 27499
refl 27414
law 27501
subst 27416 27408 27370 27500 27502
+ 1 27411
= 27412 27504
= 27410 1
* 51 13317
+ 14036 27507
* 51 17172
+ 14036 27509
= 27510 1
+ 51 27507
+ 51 27509
= 27513 296
spec 56 13317 4885
refl 27512
law 27516
subst 27514 27507 13317 27515 27517
+ 1 27509
= 27510 27519
refl 27508
law 27521
subst 27520 14036 51 14037 27522
subst 27511 27512 27364 27518 27523
* 51 296
+ 14036 55
= 27525 27526
spec 26857 51 26858
spec 27527 13317 27528
subst 27506 27508 27364 27524 27529
refl 27409
law 27531
subst 27505 27407 27364 27530 27532
subst 27413 27414 27371 27503 27533
* 27366 1
+ 55 17596
= 27535 27536
spec 9157 16942 9158
spec 27537 27364 27538
subst 27369 27409 27371 27534 27539
subst 27369 27371 27358 27406 27540
* 27363 799
* 27366 27347
= 27543 27535
= 27347 1
+ 13317 51
+ 1 17172
= 27383 27547
spec 15 13317 4885
spec 27548 51 27549
s 13317
+ 17172 51
= 1 27552
= 27552 1
+ 13317 0
s 27555
+ 17172 0
s 27557
= 27558 214
add0 13317
law 27560
refl 27556
law 27562
subst 27559 27555 13317 27561 27563
addS 13317 0
law 27565
subst 27554 27556 27551 27564 27566
refl 27546
law 27568
subst 27553 27546 27551 27567 27569
= 27347 214
refl 799
law 27572
subst 27571 70 13317 17063 27573
subst 27545 27551 27546 27570 27574
subst 27545 27546 27364 27550 27575
refl 27542
law 27577
subst 27544 799 27364 27576 27578
* 1 27347
= 27360 27580
= 27359 1
+ 16942 51
spec 27421 51 27422
s 16942
+ 1201 51
= 1 27586
= 27586 1
+ 16942 0
s 27589
+ 1201 0
s 27591
= 27592 214
add0 16942
law 27594
refl 27590
law 27596
subst 27593 27589 16942 27595 27597
addS 16942 0
law 27599
subst 27588 27590 27585 27598 27600
refl 27583
law 27602
subst 27587 27583 27585 27601 27603
= 27359 214
refl 804
law 27606
subst 27605 69 16942 16945 27607
subst 27582 27585 27583 27604 27608
subst 27582 27583 27363 27584 27609
refl 805
law 27611
subst 27581 804 27363 27610 27612
subst 27362 27542 27365 27579 27613
subst 27362 27365 27358 27541 27614
subst 27361 805 27358 27615 27612
+ 27357 51
+ 17172 1201
+ 27372 27618
+ 27619 51
= 27620 1
+ 51 27356
+ 27355 27622
+ 27372 296
+ 51 27381
= 27624 27625
* 17 26105
+ 27627 8
+ 27627 1
+ 5 27629
= 27628 27630
all 27631
spec 34 27355 4885
spec 27632 51 27633
spec 27626 27356 27634
+ 27356 51
+ 27355 27636
+ 27618 51
+ 27372 27638
= 27639 27381
= 27638 1
+ 13317 27363
+ 17172 296
= 27643 27398
spec 27390 51 27391
spec 27644 16942 27645
+ 13317 27583
+ 17172 27586
= 27648 27383
refl 27647
law 27650
subst 27649 27583 27363 27584 27651
+ 27618 1
+ 17172 27419
= 27653 27654
+ 1199 5
+ 27656 1
= 27657 27386
all 27658
spec 23 13317 4885
spec 27659 16942 27660
spec 27655 51 27661
subst 27641 27647 27642 27652 27662
subst 27641 27642 27622 27646 27663
refl 27637
law 27665
subst 27640 27636 27622 27664 27666
+ 27619 1
+ 27372 27653
= 27668 27669
+ 27627 5
+ 27671 1
= 27672 27628
all 27673
spec 23 27355 4885
spec 27674 27356 27675
spec 27670 51 27676
subst 27621 27637 27623 27667 27677
subst 27621 27623 27358 27635 27678
s 27357
= 1 27620
+ 27357 0
s 27682
+ 27619 0
s 27684
= 27685 214
add0 27357
law 27687
refl 27683
law 27689
subst 27686 27682 27357 27688 27690
addS 27357 0
law 27692
subst 27621 27683 27680 27691 27693
refl 27617
law 27695
subst 27681 27617 27680 27694 27696
= 27351 214
= 27350 1
* 1 16942
+ 27700 5
+ 1 27701
* 17 27702
* 5 1201
+ 27704 17
+ 5 27705
* 133 27706
= 27707 1
* 17 27701
+ 70 27709
* 133 27705
+ 169 27711
= 27712 1
+ 13317 27709
+ 17172 27711
= 27715 27383
= 27711 1
* 17 27700
+ 27718 69
* 133 27704
+ 27720 750
= 27721 1
+ 27355 69
+ 27372 750
= 27724 27381
refl 27723
law 27726
subst 27725 69 16942 16945 27727
+ 1 750
= 27721 27729
= 27720 1
* 17 16942
* 1 27732
* 5 26754
= 27734 59
= 26754 1
* 16942 17
spec 19633 17 19634
* 69 17
= 26760 583
refl 27739
law 27741
subst 27740 69 16942 16945 27742
= 1 26760
spec 19643 17 19644
subst 27744 27739 27732 27745 27742
subst 27736 27739 27737 27743 27746
subst 27736 27737 27354 27738 27747
refl 27733
law 27749
subst 27735 27732 27354 27748 27750
* 13317 16942
spec 17603 16942 17604
* 70 16942
* 169 1201
= 27755 17557
refl 27754
law 27757
subst 27756 70 13317 17063 27758
= 1 27755
spec 17471 16942 17614
subst 27760 27754 27718 27761 27758
subst 27731 27754 27752 27759 27762
subst 27731 27752 27733 27753 27763
subst 27731 27733 27355 27751 27764
refl 27719
law 27766
subst 27730 27718 27355 27765 27767
subst 27722 27723 27370 27728 27768
+ 27704 1
* 133 27770
+ 27720 696
= 27771 27772
spec 21217 27700 21218
spec 27773 5 27774
subst 27717 27719 27370 27769 27775
refl 27714
law 27777
subst 27716 27709 27370 27776 27778
+ 1 27711
= 27712 27780
refl 27710
law 27782
subst 27781 70 13317 17063 27783
subst 27713 27714 27376 27779 27784
spec 21217 1 21218
spec 13336 27701 27786
subst 27708 27710 27376 27785 27787
subst 27708 27376 27357 27393 27788
= 27350 696
= 27349 1
+ 27701 1
+ 27705 5
= 27793 1
+ 27700 13
+ 27704 8
+ 5 27770
= 27796 27797
* 17 16910
+ 27799 8
+ 27799 1
+ 5 27801
= 27800 27802
all 27803
spec 34 27700 4885
spec 27804 1 27805
spec 27798 5 27806
+ 27700 8
+ 27704 18
= 27809 27770
refl 27808
law 27811
subst 27810 8 13 19875 27812
+ 27705 1
+ 27704 25
= 27814 27815
+ 27799 5
+ 27817 1
= 27818 27800
all 27819
spec 23 27700 4885
spec 27820 5 27821
spec 27816 1 27822
subst 27794 27808 27795 27813 27823
subst 27794 27795 27702 27807 27824
= 27349 13
= 27348 1
* 5 27364
* 17 27367
= 27829 1
+ 5 27700
spec 13306 27700 13307
* 5 13317
+ 13309 27833
* 17 17172
+ 13311 27835
= 27836 1
+ 5 27833
+ 17 27835
= 27839 25
= 27835 1
* 64 17
spec 26378 17 26379
* 59 17
* 69 133
= 27845 583
refl 27844
law 27847
subst 27846 59 64 13320 27848
= 1 27845
spec 84 17 27449
subst 27850 27844 27833 27851 27848
subst 27841 27844 27842 27849 27852
subst 27841 27842 27700 27843 27853
refl 27838
law 27855
subst 27840 27833 27700 27854 27856
+ 1 27835
= 27836 27858
refl 27834
law 27860
subst 27859 13309 5 13326 27861
subst 27837 27838 27831 27857 27862
spec 13333 13317 13339
subst 27830 27834 27831 27863 27864
subst 27830 27831 27701 27832 27865
= 27348 70
refl 800
law 27868
subst 27867 799 27364 27576 27869
subst 27827 27828 27701 27866 27870
refl 801
law 27872
subst 27826 800 27701 27871 27873
subst 27791 27792 27702 27825 27874
refl 802
law 27876
subst 27790 801 27702 27875 27877
subst 27699 27703 27357 27789 27878
refl 803
law 27880
subst 27698 802 27357 27879 27881
subst 27352 27680 27617 27697 27882
subst 27352 27617 27358 27679 27883
subst 27352 27358 805 27616 27884
gen 27885
gen 27886
gen 27887
mp 809 27346 27888
intro 27889
* 23033 5
* 23648 1
s 27892
= 27891 27893
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
all 27898
imp 27899 89
= 58 371
imp 27901 89
all 27902
spec 24376 214 4885
spec 306 1 4885
mp 306 27904 27905
= 134 148
imp 27907 89
all 27908
imp 27909 89
spec 17834 133 17847
+ 214 5
= 27912 17
spec 818 5 4885
+ 6 17
= 27915 1
+ 51 13
+ 189 5
= 1 27918
= 27918 1
+ 22368 5
= 27921 1
+ 51 18
= 27923 296
refl 26888
law 27925
subst 27924 8 13 19875 27926
+ 22368 1
+ 51 25
= 27928 27929
spec 27402 5 27403
spec 27930 1 27931
subst 27922 26888 27917 27927 27932
= 27918 13
= 189 1
spec 13306 51 13307
= 1 22388
= 22388 1
= 22392 214
refl 13349
law 27940
subst 27939 13348 5 19417 27941
addS 5 0
law 27943
subst 27938 13349 6 27942 27944
refl 7011
law 27946
subst 27937 7011 6 27945 27947
subst 27935 7011 7018 27936 27948
refl 7
law 27950
subst 27934 6 7018 27949 27951
subst 27920 27400 27917 27933 27952
subst 27919 7 27917 27953 27951
+ 296 5
spec 27402 1 27403
spec 27401 5 27956
= 27915 42
refl 27912
law 27959
subst 27958 214 296 13360 27960
subst 27916 27955 27917 27957 27961
subst 27916 27917 7 27954 27962
subst 27916 7 17 4885 27963
mp 27913 27914 27964
intro 27965
mp 820 27911 27966
mp 27910 27967 4885
mp 1517 27906 27968
* 24517 5
s 27269
= 27970 27971
imp 27972 89
all 27973
imp 27974 89
imp 27975 89
all 27976
imp 27977 89
* 23033 1
* 23032 23032
* 23032 27980
s 27981
= 27979 27982
imp 27983 89
all 27984
= 296 23032
imp 27986 89
all 27987
imp 27988 89
spec 748 777 4885
= 296 377
imp 27991 89
all 27992
imp 27993 89
imp 300 27994
imp 18683 27995
spec 656 189 4885
spec 27996 371 27997
mp 18679 27998 25085
mp 17921 27999 4885
mp 27989 27990 28000
* 3058 5
s 27254
= 28002 28003
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
all 28008
imp 28009 89
* 369 17
* 369 24516
* 28011 28012
+ 28013 5
* 24517 28014
= 28015 27971
imp 28016 89
all 28017
imp 28018 89
* 308 23032
* 16117 28020
+ 28021 1
spec 28008 28022 4885
* 23033 28022
* 23648 28021
s 28025
= 28024 28026
spec 28017 28021 4885
= 28015 1
* 23033 28021
+ 28030 27979
* 24517 28013
+ 28032 27970
= 28033 1
+ 28030 27982
* 24516 24516
* 24516 28036
s 28037
+ 28032 28038
= 28039 1
* 894 28021
s 28041
+ 28030 28042
* 3418 28013
s 28044
+ 28032 28045
= 28046 1
+ 23033 894
* 28048 28021
s 28049
+ 24517 3418
* 28051 28013
s 28052
* 1 28013
s 28054
= 28053 28055
= 1 23677
= 23677 1
+ 308 189
* 28059 473
s 28060
+ 369 308
* 28062 479
s 28063
= 28064 1
+ 23032 894
s 28066
= 1 28051
+ 24517 1
+ 24516 1
s 28070
= 28069 28071
spec 11 23032 4885
spec 28072 894 28073
refl 28048
law 28075
subst 28068 28048 28067 28074 28076
= 28064 214
* 28062 1
+ 380 313
= 28079 28080
+ 372 5
* 28082 1
+ 14779 59
= 28083 28084
all 28085
spec 80 308 4885
spec 28086 189 28087
spec 28081 473 28088
refl 28061
law 28090
subst 28078 28060 28066 28089 28091
subst 28065 28067 28048 28077 28092
s 19509
= 23677 28094
+ 308 17
s 28096
= 1 28062
addS 308 17
law 28099
refl 28059
law 28101
subst 28098 28059 28097 28100 28102
= 372 214
+ 369 133
= 1 28105
refl 28096
law 28107
subst 28106 28096 148 4885 28108
refl 369
law 28110
subst 28104 148 28096 28109 28111
subst 25663 28097 28059 28103 28112
refl 23648
law 28114
subst 28095 369 28059 28113 28115
subst 28058 28061 28048 28093 28116
subst 28057 23648 28048 28117 28115
refl 28050
law 28119
subst 28056 28048 23648 28118 28120
+ 28030 28041
s 28122
+ 28032 28044
s 28124
= 28125 214
= 1 28052
* 28051 1
* 24517 1
* 3418 1
+ 28129 28130
= 28128 28131
+ 3058 5
* 28133 1
* 3058 1
+ 28135 59
= 28134 28136
all 28137
spec 80 23033 4885
spec 28138 894 28139
spec 28132 28021 28140
refl 28049
law 28142
subst 28127 28049 28122 28141 28143
refl 28123
law 28145
subst 28126 28122 28049 28144 28146
addS 28030 28041
law 28148
subst 28047 28123 28050 28147 28149
subst 28047 28050 28026 28121 28150
+ 28032 214
= 28039 28152
= 1 28044
= 28044 1
* 189 16117
* 473 28020
* 28156 28157
* 479 28012
* 1 28159
= 28160 28037
* 308 28011
= 1 28162
= 28162 1
* 308 18752
* 308 17
* 369 28166
= 28167 380
refl 28165
law 28169
subst 28168 18752 473 4885 28170
+ 27704 17172
+ 16942 28172
+ 5 28173
= 1 28167
= 28167 1
+ 5 16942
* 22370 28177
* 22414 26086
= 28179 1
+ 28177 28172
+ 26086 1
+ 17 27419
= 28182 28183
spec 25420 16942 25421
spec 28184 28172 28185
* 51 28177
* 133 28177
+ 28187 28188
* 51 26086
* 148 26086
+ 28190 28191
= 28192 1
+ 28177 28188
+ 26086 28191
= 28195 28182
= 28191 1
+ 17172 27704
+ 1 1199
= 27387 28199
spec 15 17172 4885
spec 28200 27704 28201
* 133 16942
+ 169 28203
* 148 1201
+ 167 28205
= 28206 1
+ 17172 28203
+ 1199 28205
= 28209 27387
= 28205 1
* 5 750
* 17 1549
= 28213 70
refl 28212
law 28215
subst 28214 750 1201 17566 28216
* 17172 17
spec 17468 17 17474
* 169 17
* 167 133
= 28221 583
refl 28220
law 28223
subst 28222 169 17172 17480 28224
= 1 28221
spec 17486 17 17492
subst 28226 28220 28203 28227 28224
subst 28211 28220 28218 28225 28228
subst 28211 28218 28212 28219 28229
subst 28211 28212 27704 28217 28230
refl 28208
law 28232
subst 28210 28203 27704 28231 28233
+ 1 28205
= 28206 28235
refl 28204
law 28237
subst 28236 169 17172 17480 28238
subst 28207 28208 28198 28234 28239
* 148 25
+ 167 1455
= 28241 28242
* 371 8
+ 1152 1154
= 28244 28245
all 28246
spec 74 133 4885
spec 28247 5 28248
spec 28243 16942 28249
subst 28197 28204 28198 28240 28250
subst 28197 28198 28172 28202 28251
refl 28194
law 28253
subst 28196 28188 28172 28252 28254
+ 1 28191
= 28192 28256
= 28190 1
* 51 16942
+ 458 28259
+ 1859 26832
= 28261 1
+ 5 28259
+ 17 26832
= 28264 25
spec 56 16942 4885
refl 28263
law 28267
subst 28265 28259 16942 28266 28268
+ 1 26832
= 28261 28270
refl 28260
law 28272
subst 28271 458 5 26846 28273
subst 28262 28263 28177 28269 28274
spec 26853 16942 26859
subst 28258 28260 28177 28275 28276
refl 28189
law 28278
subst 28257 28187 28177 28277 28279
subst 28193 28194 28181 28255 28280
spec 26953 28177 26954
subst 28180 28189 28181 28281 28282
subst 28180 28181 28174 28186 28283
* 22370 18752
* 22414 28166
= 28286 26951
= 28166 1
* 22368 5
* 22370 17
= 28290 1
+ 458 69
+ 1859 750
= 28293 1
+ 5 69
+ 17 750
= 28296 25
refl 28295
law 28298
subst 28297 69 16942 16945 28299
= 28293 27729
refl 28292
law 28302
subst 28301 458 5 26846 28303
subst 28294 28295 28177 28300 28304
= 26933 26936
spec 9157 17 9158
spec 28306 5 28307
subst 28291 28292 28177 28305 28308
= 28166 13317
refl 18752
law 28311
subst 28310 189 22368 22404 28312
subst 28288 28289 28177 28309 28313
refl 28285
law 28315
subst 28287 18752 28177 28314 28316
* 1 28166
= 28167 28318
subst 28319 308 22370 26436 28170
subst 28176 28285 28178 28317 28320
subst 28176 28178 28174 28284 28321
subst 28175 28165 28174 28322 28170
+ 5 17172
* 22368 28324
+ 17 1199
* 22370 28326
= 28327 1
+ 16942 27704
+ 28324 28329
+ 1201 27799
+ 28326 28331
= 28332 1
+ 17172 28329
+ 5 28334
+ 1199 28331
+ 17 28336
= 28337 25
= 28336 1
+ 16942 28198
+ 1199 27799
+ 1201 28341
= 28342 27419
refl 28340
law 28344
subst 28343 28198 28172 28202 28345
+ 1199 27419
+ 1201 27387
= 28347 28348
+ 1044 8
+ 5 21287
= 28350 28351
all 28352
spec 34 17172 4885
spec 28353 16942 28354
spec 28349 27704 28355
subst 28339 28340 28173 28346 28356
refl 28335
law 28358
subst 28338 28334 28173 28357 28359
+ 28326 1
+ 17 27387
= 28361 28362
spec 25420 17172 25421
spec 28363 28329 28364
subst 28333 28335 28174 28360 28365
* 51 28324
* 17 28324
+ 28367 28368
* 51 28326
* 133 28326
+ 28370 28371
= 28372 1
+ 28324 28368
+ 28326 28371
= 28375 28361
= 28371 1
+ 69 27835
* 133 1199
+ 750 28379
= 28380 1
+ 16942 27835
+ 1201 28379
= 28383 27419
= 28379 1
* 16942 133
spec 19633 133 19634
* 750 148
= 28388 16009
refl 27845
law 28390
subst 28389 69 16942 16945 28391
= 1 28388
spec 19643 133 19644
subst 28393 27845 27835 28394 28391
subst 28385 27845 28386 28392 28395
subst 28385 28386 27704 28387 28396
refl 28382
law 28398
subst 28384 27835 27704 28397 28399
+ 1 28379
= 28380 28401
refl 28378
law 28403
subst 28402 69 16942 16945 28404
subst 28381 28382 28329 28400 28405
* 133 25
+ 750 696
= 28407 28408
spec 21217 5 21218
spec 28409 17172 28410
subst 28377 28378 28329 28406 28411
refl 28374
law 28413
subst 28376 28368 28329 28412 28414
+ 1 28371
= 28372 28416
= 28370 1
+ 458 27509
* 51 1199
+ 1859 28420
= 28421 1
+ 5 27509
+ 17 28420
= 28424 25
spec 56 17172 4885
refl 28423
law 28427
subst 28425 27509 17172 28426 28428
+ 1 28420
= 28421 28430
refl 28419
law 28432
subst 28431 458 5 26846 28433
subst 28422 28423 28324 28429 28434
spec 26853 17172 26859
subst 28418 28419 28324 28435 28436
refl 28369
law 28438
subst 28417 28367 28324 28437 28439
subst 28373 28374 28330 28415 28440
spec 28306 28324 28307
subst 28328 28369 28330 28441 28442
subst 28328 28330 28174 28366 28443
* 22368 16117
* 22370 28011
= 28446 26933
= 28011 1
* 22370 5
* 22414 17
= 28450 1
+ 458 169
+ 1859 167
= 28453 1
+ 5 169
+ 17 167
= 28456 25
refl 28455
law 28458
subst 28457 169 17172 17480 28459
+ 1 167
= 28453 28461
refl 28452
law 28463
subst 28462 458 5 26846 28464
subst 28454 28455 28324 28460 28465
spec 26953 5 26954
subst 28451 28452 28324 28466 28467
= 28011 13317
refl 16117
law 28470
subst 28469 308 22370 26436 28471
subst 28448 28449 28324 28468 28472
refl 28445
law 28474
subst 28447 16117 28324 28473 28475
* 1 28011
= 28162 28477
refl 28156
law 28479
subst 28478 189 22368 22404 28480
subst 28164 28445 28325 28476 28481
subst 28164 28325 28174 28444 28482
subst 28164 28174 28165 28323 28483
subst 28164 28165 23032 28171 28484
subst 28163 28156 23032 28485 28480
* 24516 1
= 28487 28037
= 1 28159
= 28159 1
* 473 308
* 28491 23032
* 479 369
* 28493 24516
* 1 24516
= 28494 28495
spec 19510 308 19511
refl 28492
law 28498
subst 28496 28491 23032 28497 28499
= 1 28494
* 28493 1
* 479 380
= 28502 28503
spec 19536 308 19537
spec 28504 23032 28505
subst 28501 28492 28157 28506 28499
subst 28490 28492 27980 28500 28507
refl 28157
law 28509
subst 28489 28157 27980 28508 28510
refl 27981
law 28512
subst 28488 27980 28157 28511 28513
subst 28161 23032 28156 28486 28514
* 28011 1
* 3418 28516
* 28162 13280
= 28517 28518
* 23620 59
* 377 4981
= 28520 28521
all 28522
* 2169 59
* 556 70
= 28524 28525
all 28526
all 28527
spec 756 189 4885
spec 28528 473 28529
spec 28523 16117 28530
spec 28519 28020 28531
subst 28155 28158 27981 28515 28532
refl 28041
law 28534
subst 28154 28041 27981 28533 28535
refl 28035
law 28537
subst 28153 27981 28041 28536 28538
subst 28040 28043 28026 28151 28539
+ 28032 1
= 28033 28541
refl 28031
law 28543
subst 28542 27979 27982 4885 28544
subst 28034 28035 28026 28540 28545
+ 28013 1
* 24517 28547
+ 28032 28129
= 28548 28549
* 3058 8
+ 28002 28135
= 28551 28552
all 28553
spec 74 23033 4885
spec 28554 28021 28555
spec 28550 1 28556
subst 28029 28031 28026 28546 28557
mp 28027 28028 28558
intro 28559
mp 28019 28023 28560
intro 28561
mp 28010 4885 28562
intro 28563
gen 28564
mp 27985 28001 28565
intro 28566
dne 28567
mp 27978 4885 28568
intro 28569
gen 28570
mp 27903 27969 28571
intro 28572
dne 28573
mp 27900 4885 28574
intro 28575
gen 28576
mp 364 4885 28577
intro 28578
dne 28579
intro 28580
intro 28581
intro 28582
intro 28583
gen 28584
gen 28585
gen 28586
gen 28587
mp 798 27890 28588
intro 28589
* 1549 69
= 28591 1
* 133 83
* 133 69
* 148 28594
= 28595 1
* 133 26377
* 167 169
= 1 28598
spec 17486 70 17492
refl 752
law 28601
subst 28599 752 28597 28600 28602
= 28595 1455
= 28594 1
* 17 169
= 1 28606
= 28606 1
= 28606 70
refl 26377
law 28610
subst 28609 70 13317 17063 28611
subst 28608 27833 27700 27854 28612
subst 28607 26377 27700 28613 28611
* 17 64
= 28203 1
* 1 69
= 28212 59
refl 28617
law 28619
subst 28618 69 16942 16945 28620
* 13317 5
spec 17603 5 17604
* 70 5
= 28220 13317
refl 28624
law 28626
subst 28625 70 13317 17063 28627
= 1 28220
spec 17471 5 17614
subst 28629 28624 28615 28630 28627
subst 28616 28624 28622 28628 28631
subst 28616 28622 28617 28623 28632
subst 28616 28617 27700 28621 28633
= 28594 696
refl 83
law 28636
subst 28635 59 64 13320 28637
subst 28605 28615 27700 28634 28638
subst 28605 27700 26377 28614 28639
refl 28593
law 28641
subst 28604 83 26377 28640 28642
subst 28596 28597 752 28603 28643
spec 26768 59 26769
subst 28592 28593 752 28644 28645
gen 28646
gen 28647
gen 28648
gen 28649
mp 757 28590 28650
intro 28651
* 17 27353
s 28653
= 18755 28654
imp 28655 89
all 28656
imp 28657 89
s 59
* 6 28659
= 28660 743
spec 28656 28659 4885
s 64
* 214 28663
* 1 1
* 1 28665
s 28666
= 28664 28667
* 6 5
s 28669
* 23268 28670
= 28671 1
+ 28665 28666
+ 28665 28673
+ 28665 28674
+ 1 28675
+ 1 28676
+ 1 28677
+ 51 28678
+ 51 28679
* 214 214
* 214 28681
s 28682
* 6 6
* 6 28684
s 28685
= 1 28686
= 28686 1
+ 28679 51
+ 741 742
+ 741 28690
+ 741 28691
+ 5 28692
+ 5 28693
+ 5 28694
+ 51 28695
+ 28696 51
= 28697 1
+ 28678 51
+ 51 28699
+ 28695 51
+ 51 28701
= 28702 296
= 28701 1
+ 51 28677
+ 1 28705
spec 26889 28677 26891
+ 28677 51
+ 1 28708
+ 28694 51
+ 5 28710
= 28711 8
= 28710 1
+ 51 28676
+ 1 28714
spec 26889 28676 26891
+ 28676 51
+ 1 28717
+ 28693 51
+ 5 28719
= 28720 8
= 28719 1
+ 51 28675
+ 1 28723
spec 26889 28675 26891
+ 28675 51
+ 1 28726
+ 28692 51
+ 5 28728
= 28729 8
= 28728 1
+ 51 28674
+ 28665 28732
+ 741 296
+ 741 1
+ 51 28735
= 28734 28736
+ 27353 8
+ 27353 1
+ 5 28739
= 28738 28740
all 28741
spec 34 28665 4885
spec 28742 51 28743
spec 28737 28674 28744
+ 28674 51
+ 28665 28746
+ 28691 51
+ 741 28748
= 28749 28735
= 28748 1
+ 51 28673
+ 28665 28752
spec 28737 28673 28744
+ 28673 51
+ 28665 28755
+ 28690 51
+ 741 28757
= 28758 28735
= 28757 1
+ 51 28666
+ 28665 28761
spec 28737 28666 28744
+ 28666 51
+ 28665 28764
+ 742 51
+ 741 28766
= 28767 28735
+ 742 1
+ 1 742
= 28769 28770
spec 15 28666 4885
spec 28771 51 28772
refl 28765
law 28774
subst 28768 28764 28761 28773 28775
+ 28690 1
+ 741 28769
= 28777 28778
+ 27353 5
+ 28780 1
= 28781 28738
all 28782
spec 23 28665 4885
spec 28783 28666 28784
spec 28779 51 28785
subst 28760 28765 28762 28776 28786
subst 28760 28762 28752 28763 28787
refl 28756
law 28789
subst 28759 28755 28752 28788 28790
+ 28691 1
+ 741 28777
= 28792 28793
spec 28783 28673 28784
spec 28794 51 28795
subst 28751 28756 28753 28791 28796
subst 28751 28753 28732 28754 28797
refl 28747
law 28799
subst 28750 28746 28732 28798 28800
+ 28692 1
+ 741 28792
= 28802 28803
spec 28783 28674 28784
spec 28804 51 28805
subst 28731 28747 28733 28801 28806
subst 28731 28733 28723 28745 28807
refl 28727
law 28809
subst 28730 28726 28723 28808 28810
+ 28693 1
+ 5 28802
= 28812 28813
spec 22 28675 25461
spec 28814 51 28815
subst 28722 28727 28724 28811 28816
subst 28722 28724 28714 28725 28817
refl 28718
law 28819
subst 28721 28717 28714 28818 28820
+ 28694 1
+ 5 28812
= 28822 28823
spec 22 28676 25461
spec 28824 51 28825
subst 28713 28718 28715 28821 28826
subst 28713 28715 28705 28716 28827
refl 28709
law 28829
subst 28712 28708 28705 28828 28830
+ 28695 1
+ 5 28822
= 28832 28833
spec 22 28677 25461
spec 28834 51 28835
subst 28704 28709 28706 28831 28836
subst 28704 28706 28679 28707 28837
refl 28700
law 28839
subst 28703 28699 28679 28838 28840
+ 28696 1
+ 51 28832
= 28842 28843
spec 27402 28678 27403
spec 28844 51 28845
subst 28698 28700 28680 28841 28846
s 28679
= 1 28697
+ 28679 0
s 28850
+ 28696 0
s 28852
= 28853 214
add0 28679
law 28855
refl 28851
law 28857
subst 28854 28850 28679 28856 28858
addS 28679 0
law 28860
subst 28698 28851 28848 28859 28861
refl 28689
law 28863
subst 28849 28689 28848 28862 28864
= 28686 214
= 28685 1
+ 1 28665
+ 1 28868
+ 51 28869
* 296 28870
+ 5 741
+ 5 28872
+ 51 28873
* 7018 28874
= 28875 1
+ 1 28674
+ 28870 28877
+ 5 28691
+ 28874 28879
= 28880 1
+ 28869 28877
+ 51 28882
+ 28873 28879
+ 51 28884
= 28885 296
= 28884 1
+ 28868 28877
+ 1 28888
+ 28872 28879
+ 5 28890
= 28891 8
= 28890 1
+ 28665 28877
+ 1 28894
+ 741 28879
+ 5 28896
= 28897 8
+ 741 8
+ 5 28735
= 28899 28900
spec 28742 1 28743
spec 28901 28674 28902
refl 28895
law 28904
subst 28898 28894 28676 28903 28905
+ 28872 1
= 28907 28900
spec 22 28665 25461
spec 28908 28877 28909
subst 28893 28895 28677 28906 28910
refl 28889
law 28912
subst 28892 28888 28677 28911 28913
+ 28873 1
+ 5 28907
= 28915 28916
spec 22 28868 25461
spec 28917 28877 28918
subst 28887 28889 28678 28914 28919
refl 28883
law 28921
subst 28886 28882 28678 28920 28922
+ 28874 1
+ 51 28915
= 28924 28925
spec 27402 28869 27403
spec 28926 28877 28927
subst 28881 28883 28679 28923 28928
* 51 28870
* 1 28870
+ 28930 28931
* 51 28874
* 5 28874
+ 28933 28934
= 28935 1
+ 28870 28931
+ 28874 28934
= 28938 28924
= 28934 1
* 1 28869
+ 52 28941
* 5 28873
+ 13309 28943
= 28944 1
+ 1 28941
+ 5 28943
= 28947 8
= 28943 1
* 1 28868
+ 28665 28950
* 5 28872
+ 741 28952
= 28953 28735
* 5 8
+ 741 59
= 28955 28956
spec 73 1 25553
spec 28957 28665 28958
refl 28951
law 28960
subst 28954 28950 28673 28959 28961
spec 28957 28868 28958
subst 28949 28951 28674 28962 28963
refl 28946
law 28965
subst 28948 28941 28674 28964 28966
+ 1 28943
= 28944 28968
refl 28942
law 28970
subst 28969 52 1 25561 28971
subst 28945 28946 28877 28967 28972
spec 25566 28869 25567
subst 28940 28942 28877 28973 28974
refl 28937
law 28976
subst 28939 28931 28877 28975 28977
+ 1 28934
= 28935 28979
= 28933 1
* 51 28869
+ 14036 28982
* 51 28873
+ 14036 28984
= 28985 1
+ 51 28982
+ 51 28984
= 28988 296
= 28984 1
* 51 28868
+ 55 28991
* 51 28872
+ 458 28993
= 28994 1
+ 1 28991
+ 5 28993
= 28997 8
= 28993 1
* 51 28665
+ 55 29000
* 51 741
+ 458 29002
= 29003 1
+ 1 29000
+ 5 29002
= 29006 8
spec 56 28665 4885
refl 29005
law 29009
subst 29007 29000 28665 29008 29010
+ 1 29002
= 29003 29012
refl 29001
law 29014
subst 29013 55 1 14270 29015
subst 29004 29005 28868 29011 29016
spec 26857 1 26858
spec 26856 28665 29018
subst 28999 29001 28868 29017 29019
refl 28996
law 29021
subst 28998 28991 28868 29020 29022
+ 1 28993
= 28994 29024
refl 28992
law 29026
subst 29025 55 1 14270 29027
subst 28995 28996 28869 29023 29028
spec 26856 28868 29018
subst 28990 28992 28869 29029 29030
refl 28987
law 29032
subst 28989 28982 28869 29031 29033
+ 1 28984
= 28985 29035
refl 28983
law 29037
subst 29036 14036 51 14037 29038
subst 28986 28987 28870 29034 29039
spec 27527 28869 27528
subst 28981 28983 28870 29040 29041
refl 28932
law 29043
subst 28980 28930 28870 29042 29044
subst 28936 28937 28878 28978 29045
spec 9157 1 9158
spec 9156 28870 29047
subst 28876 28932 28878 29046 29048
subst 28876 28878 28679 28929 29049
* 296 28681
* 7018 28684
= 29052 9154
= 28684 1
* 7018 7018
= 29055 1
+ 296 28868
spec 27401 28868 27956
* 1 296
+ 27525 29059
* 51 7018
* 5 7018
+ 29061 29062
= 29063 1
+ 296 29059
+ 7018 29062
= 29066 27400
= 29062 1
+ 52 28665
+ 13309 741
+ 1 741
= 29070 29071
refl 29069
law 29073
subst 29072 52 1 25561 29074
spec 25566 1 25567
subst 29068 29069 28868 29075 29076
refl 29065
law 29078
subst 29067 29059 28868 29077 29079
+ 1 29062
= 29063 29081
= 29061 1
+ 14036 458
= 29084 1
+ 51 55
+ 51 458
= 29087 296
refl 29086
law 29089
subst 29088 55 1 14270 29090
+ 1 458
= 29084 29092
refl 27526
law 29094
subst 29093 14036 51 14037 29095
subst 29085 29086 296 29091 29096
spec 27527 1 27528
subst 29083 27526 296 29097 29098
refl 29060
law 29100
subst 29082 27525 296 29099 29101
subst 29064 29065 29057 29080 29102
spec 9156 296 29047
subst 29056 29060 29057 29103 29104
subst 29056 29057 28870 29058 29105
* 296 214
* 7018 6
= 29108 9154
refl 29107
law 29110
subst 29109 214 296 13360 29111
* 1 6
= 28684 29113
refl 28681
law 29115
subst 29114 214 296 13360 29116
subst 29054 29107 7255 29112 29117
subst 29054 7255 28870 29106 29118
refl 29051
law 29120
subst 29053 28681 28870 29119 29121
* 1 28684
= 28685 29123
refl 28682
law 29125
subst 29124 214 296 13360 29126
subst 28867 29051 28871 29122 29127
subst 28867 28871 28679 29050 29128
refl 28683
law 29130
subst 28866 28682 28679 29129 29131
subst 28688 28848 28689 28865 29132
subst 28688 28689 28680 28847 29133
subst 28687 28683 28680 29134 29131
+ 51 296
+ 51 28868
* 29136 29137
+ 51 7018
+ 51 28872
* 29139 29140
= 29141 1
+ 1 28877
+ 51 29143
+ 29137 29144
+ 5 28879
+ 51 29146
+ 29140 29147
= 29148 1
+ 28868 29144
+ 51 29150
+ 28872 29147
+ 51 29152
= 29153 296
= 29152 1
+ 28665 29144
+ 1 29156
+ 741 29147
+ 5 29158
= 29159 8
= 29158 1
+ 28665 29143
+ 51 29162
+ 741 29146
+ 51 29164
= 29165 296
= 29164 1
spec 28901 28877 28902
subst 29167 28895 28677 28906 29168
refl 29163
law 29170
subst 29166 29162 28677 29169 29171
spec 28737 29143 28744
subst 29161 29163 28705 29172 29173
refl 29157
law 29175
subst 29160 29156 28705 29174 29176
spec 28908 29144 28909
subst 29155 29157 28706 29177 29178
subst 29155 28706 28679 28707 29179
refl 29151
law 29181
subst 29154 29150 28679 29180 29182
+ 29140 1
+ 51 28907
= 29184 29185
spec 27402 28868 27403
spec 29186 29144 29187
subst 29149 29151 28680 29183 29188
* 51 29137
* 296 29137
+ 29190 29191
* 51 29140
* 7018 29140
+ 29193 29194
= 29195 1
+ 29137 29191
+ 29140 29194
= 29198 29184
= 29194 1
+ 1 28673
+ 29137 29201
+ 5 28690
+ 29140 29203
= 29204 1
+ 28868 29201
+ 51 29206
+ 28872 29203
+ 51 29208
= 29209 296
= 29208 1
+ 28665 29201
+ 1 29212
+ 741 29203
+ 5 29214
= 29215 8
spec 28901 28673 28902
refl 29213
law 29218
subst 29216 29212 28877 29217 29219
spec 28908 29201 28909
subst 29211 29213 29143 29220 29221
refl 29207
law 29223
subst 29210 29206 29143 29222 29224
spec 29186 29201 29187
subst 29205 29207 29144 29225 29226
* 1 29137
+ 29190 29228
* 5 29140
+ 29193 29230
= 29231 1
+ 29137 29228
+ 29140 29230
= 29234 29184
= 29230 1
+ 52 28950
+ 13309 28952
= 29238 1
+ 1 28950
+ 5 28952
= 29241 8
refl 29240
law 29243
subst 29242 28950 28673 28959 29244
+ 1 28952
= 29238 29246
refl 29237
law 29248
subst 29247 52 1 25561 29249
subst 29239 29240 29201 29245 29250
spec 25566 28868 25567
subst 29236 29237 29201 29251 29252
refl 29233
law 29254
subst 29235 29228 29201 29253 29255
+ 1 29230
= 29231 29257
= 29193 1
+ 14036 28991
+ 14036 28993
= 29261 1
+ 51 28991
+ 51 28993
= 29264 296
refl 29263
law 29266
subst 29265 28991 28868 29020 29267
= 29261 29024
refl 29260
law 29270
subst 29269 14036 51 14037 29271
subst 29262 29263 29137 29268 29272
spec 27527 28868 27528
subst 29259 29260 29137 29273 29274
refl 29229
law 29276
subst 29258 29190 29137 29275 29277
subst 29232 29233 29202 29256 29278
spec 9156 29137 29047
subst 29200 29229 29202 29279 29280
subst 29200 29202 29144 29227 29281
refl 29197
law 29283
subst 29199 29191 29144 29282 29284
+ 1 29194
= 29195 29286
refl 29192
law 29288
subst 29287 29190 29137 29275 29289
subst 29196 29197 29145 29285 29290
* 29139 1
+ 55 9154
= 29292 29293
spec 9157 296 9158
spec 29294 29137 29295
subst 29142 29192 29145 29291 29296
subst 29142 29145 28680 29189 29297
* 214 1
s 29299
* 29136 29300
* 29139 28670
= 29302 29292
= 28670 1
+ 28868 51
+ 28872 51
= 29306 1
+ 51 28665
+ 1 29308
spec 26889 28665 26891
+ 28665 51
+ 1 29311
+ 741 51
+ 5 29313
= 29314 8
= 28735 29071
spec 15 28665 4885
spec 29316 51 29317
refl 29312
law 29319
subst 29315 29311 29308 29318 29320
spec 28908 51 28909
subst 29307 29312 29309 29321 29322
subst 29307 29309 29137 29310 29323
s 28868
= 1 29306
+ 28868 0
s 29327
+ 28872 0
s 29329
= 29330 214
add0 28868
law 29332
refl 29328
law 29334
subst 29331 29327 28868 29333 29335
addS 28868 0
law 29337
subst 29307 29328 29325 29336 29338
refl 29305
law 29340
subst 29326 29305 29325 29339 29341
= 28670 214
= 28669 1
* 296 1
* 7018 5
= 29346 1
+ 55 28665
+ 458 741
= 29349 29071
refl 29348
law 29351
subst 29350 55 1 14270 29352
spec 9156 1 29047
subst 29347 29348 28868 29353 29354
= 28669 64
refl 29299
law 29357
subst 29356 214 296 13360 29358
subst 29344 29345 28868 29355 29359
refl 29300
law 29361
subst 29343 29299 28868 29360 29362
subst 29304 29325 29305 29342 29363
subst 29304 29305 29137 29324 29364
refl 29301
law 29366
subst 29303 29300 29137 29365 29367
* 1 28670
= 28671 29369
s 214
= 23268 1
+ 296 51
+ 7018 51
= 29374 1
+ 51 7010
+ 51 7011
= 29377 296
refl 29376
law 29379
subst 29378 7010 296 7014 29380
spec 27401 51 27956
subst 29375 29376 29136 29381 29382
s 296
= 1 29374
+ 296 0
s 29386
+ 7018 0
s 29388
= 29389 214
add0 296
law 29391
refl 29387
law 29393
subst 29390 29386 296 29392 29394
addS 296 0
law 29396
subst 29375 29387 29384 29395 29397
refl 29373
law 29399
subst 29385 29373 29384 29398 29400
= 23268 214
refl 29371
law 29403
subst 29402 214 296 13360 29404
subst 29372 29384 29373 29401 29405
subst 29372 29373 29136 29383 29406
* 29371 29300
refl 29408
law 29409
subst 29370 29371 29136 29407 29410
subst 28672 29301 29138 29368 29411
subst 28672 29138 28680 29298 29412
subst 28672 28680 28683 29135 29413
subst 28668 214 5 20389 29414
mp 28661 28662 29415
intro 29416
mp 28658 4885 29417
intro 29418
gen 29419
mp 217 20382 29420
intro 29421
dne 29422
intro 29423
gen 29424
mp 749 28652 29425
intro 29426
= 8 308
imp 29428 89
all 29429
imp 29430 89
imp 29431 726
imp 300 29432
all 29433
imp 29434 730
imp 29435 89
imp 29436 89
imp 300 29437
imp 29438 89
imp 29439 89
all 29440
imp 29441 89
imp 738 29442
all 29443
imp 1335 726
imp 300 29445
all 29446
imp 29447 221
imp 29448 89
imp 29449 89
imp 300 29450
imp 29451 89
imp 29452 89
all 29453
imp 29454 89
ind 738
= 59 189
imp 29457 89
all 29458
imp 29459 89
imp 1335 29460
imp 300 29461
all 29462
imp 123 89
imp 29463 29464
imp 29465 89
imp 29466 89
imp 306 29467
imp 29468 89
spec 29453 214 4885
mp 306 4885 27905
= 296 0
imp 29472 89
all 29473
imp 29474 89
spec 202 0 4885
spec 7048 1 7049
spec 7047 0 29477
mp 300 29478 4885
mp 1335 29479 4885
mp 29475 29476 29480
intro 29481
dne 29482
intro 29483
intro 29484
gen 29485
mp 29463 4885 29486
mp 123 29487 24863
intro 29488
mp 29466 29471 29489
intro 29490
mp 29469 29470 29491
intro 29492
mp 29455 29456 29493
= 8 369
imp 29495 89
all 29496
imp 29497 89
imp 29498 726
imp 300 29499
all 29500
imp 941 89
imp 29501 29502
imp 29503 89
imp 29504 89
imp 300 29505
imp 29506 89
imp 29507 89
all 29508
imp 29509 89
* 5 189
= 296 29511
imp 29512 89
all 29513
imp 29514 89
* 17 308
= 59 29516
imp 29517 89
all 29518
imp 29519 89
imp 29431 29520
imp 300 29521
all 29522
= 134 29511
imp 29524 89
all 29525
imp 29526 89
imp 29527 89
imp 29523 29528
imp 29529 89
imp 29530 89
imp 29515 29531
imp 29532 89
spec 29508 29113 4885
spec 656 1 4885
spec 655 6 29535
mp 300 29536 4885
spec 306 5 4885
mp 19036 29537 29538
mp 29515 4885 29539
= 1 189
imp 29541 89
spec 16962 189 16964
imp 765 813
imp 300 29544
spec 29545 1 4885
mp 300 29546 4885
spec 709 17 17827
spec 230 189 27234
mp 29431 29549 4885
mp 29542 29550 4885
mp 312 29548 29551
mp 722 29547 29552
mp 726 29543 29553
mp 29520 4885 29554
intro 29555
= 64 29511
spec 29518 5 4885
= 13317 29516
subst 1323 1 189 4885 14376
* 1 308
= 313 29561
spec 66 189 4885
spec 29562 5 29563
subst 29559 189 1 29560 29564
mp 29557 29558 29565
intro 29566
mp 29520 4885 29567
intro 29568
mp 29542 29556 29569
intro 29570
dne 29571
intro 29572
intro 29573
gen 29574
mp 29523 4885 29575
= 8 29511
imp 29577 89
all 29578
imp 29579 89
spec 20618 1 20619
spec 25021 29113 29581
mp 142 29582 4885
spec 717 1 4885
spec 716 6 29584
mp 19036 29585 29538
mp 29580 29583 29586
mp 29527 29576 29587
intro 29588
mp 29530 29540 29589
intro 29590
mp 29533 29534 29591
intro 29592
intro 29593
mp 142 4885 4885
intro 29595
intro 29596
mp 731 4885 29597
intro 29598
dne 29599
mp 142 29594 29600
intro 29601
mp 729 4885 4885
intro 29603
intro 29604
mp 731 4885 29605
intro 29606
dne 29607
mp 729 29602 29608
intro 29609
mp 732 4885 4885
intro 29611
intro 29612
mp 734 4885 29613
intro 29614
dne 29615
mp 732 29610 29616
intro 29617
mp 734 4885 24249
intro 29619
dne 29620
mp 300 29618 29621
intro 29622
mp 735 29623 4885
mp 29510 4885 29624
intro 29625
gen 29626
mp 737 4885 29627
intro 29628
dne 29629
intro 29630
gen 29631
mp 29444 29494 29632
gen 29633
mp 740 29427 29634
intro 29635
+ 13311 1
= 29637 69
imp 29638 89
all 29639
imp 29640 89
= 25 13311
imp 29642 89
all 29643
imp 29644 89
= 134 26277
imp 29646 89
all 29647
imp 29648 89
+ 26277 1
= 29650 5
imp 29651 89
all 29652
imp 29653 89
imp 29654 142
imp 29649 29655
spec 25022 13309 25023
spec 29656 59 29657
= 5 13309
imp 287 142
spec 131 5 4885
spec 29660 13309 29661
= 1 13311
refl 13309
law 29664
subst 29663 13309 5 13326 29665
mp 29659 29662 29666
mp 29645 29658 29667
= 29650 169
imp 29669 89
all 29670
imp 29671 89
imp 300 29672
imp 17711 29673
= 168 1453
imp 29675 89
all 29676
imp 29677 89
imp 129 29678
imp 25064 29679
all 29680
= 18285 169
imp 29682 89
all 29683
imp 29684 89
imp 129 29685
imp 16150 29686
all 29687
all 29688
spec 178 5 4885
spec 29689 5 29690
spec 29681 51 29691
spec 29674 1 29692
mp 17707 29693 17733
mp 300 29694 4885
mp 29641 29668 29695
intro 29696
gen 29697
gen 29698
mp 718 29636 29699
intro 29700
+ 22388 1
= 29702 7011
imp 29703 89
all 29704
imp 29705 89
= 19908 18
imp 29707 89
all 29708
imp 29709 89
imp 29710 16008
all 29711
spec 187 5 4885
spec 29712 1 29713
spec 185 51 29714
= 190 7011
imp 29716 89
all 29717
imp 29718 89
= 29702 189
imp 29720 89
all 29721
imp 29722 89
+ 3112 1
= 29724 308
imp 29725 89
all 29726
imp 29727 89
= 29724 5
imp 29729 89
all 29730
imp 29731 89
imp 17842 29732
imp 29728 29733
+ 22426 1
= 29735 17
imp 29736 89
all 29737
imp 29738 89
= 29735 5
imp 29740 89
all 29741
imp 29742 89
imp 129 29743
imp 29739 29744
all 29745
spec 146 7011 4885
spec 29746 6 29747
spec 29734 7010 29748
= 7011 6
imp 27938 29732
spec 131 7011 4885
spec 29751 6 29752
refl 6
law 29754
subst 29541 6 7018 27949 29755
subst 27938 7018 6 29756 27936
mp 29750 29753 29757
mp 29723 29749 29758
= 7 7011
imp 29760 89
all 29761
imp 29762 89
imp 207 17842
imp 18739 29764
spec 20858 214 20859
spec 29765 7010 29766
mp 194 29767 4885
= 214 7010
imp 13344 207
spec 131 214 4885
spec 29770 7010 29771
subst 13344 296 7010 7017 13360
mp 29769 29772 29773
mp 29763 29768 29774
mp 29719 29759 29775
mp 29706 29715 29776
intro 29777
gen 29778
gen 29779
mp 711 29701 29780
intro 29781
= 1455 750
imp 29783 89
all 29784
imp 29785 89
* 133 64
= 29787 69
spec 29784 64 4885
* 148 16942
= 29790 1
* 696 5
* 1453 17
= 29793 13317
refl 29792
law 29795
subst 29794 696 17 4885 29796
= 1 29793
spec 17586 5 17587
subst 29798 29792 29787 29799 29796
subst 29791 29792 69 29797 29800
mp 29788 29789 29801
intro 29802
mp 29786 4885 29803
intro 29804
gen 29805
mp 699 4885 29806
intro 29807
dne 29808
intro 29809
gen 29810
gen 29811
gen 29812
mp 708 29782 29813
intro 29814
imp 531 300
all 29816
imp 692 29817
all 29818
imp 641 300
all 29820
ind 692
imp 13256 642
spec 644 5 4885
spec 29823 1 29824
mp 641 29825 4885
subst 1323 1 51 29826 14376
spec 107 51 4885
subst 300 51 1 29827 29828
intro 29829
gen 29830
mp 29821 29822 29831
imp 22686 22153
imp 29833 89
imp 29834 89
imp 472 29835
imp 29836 89
imp 29837 89
all 29838
imp 29839 89
imp 29840 89
all 29841
imp 29842 89
= 5 16009
imp 29844 89
imp 16350 29845
imp 29846 89
imp 29847 89
all 29848
imp 29849 89
imp 29843 29850
all 16072
spec 593 17 4885
spec 29852 5 29853
spec 29851 1 29854
mp 531 29855 4885
mp 584 4885 4885
intro 29857
intro 29858
mp 586 4885 29859
intro 29860
dne 29861
subst 1383 5 583 29862 14349
spec 655 133 29535
imp 16350 300
spec 29865 1 4885
mp 586 4885 14222
intro 29867
dne 29868
mp 582 29866 29869
mp 300 29864 29870
mp 761 29871 4885
subst 300 583 5 29863 29872
mp 649 4885 29873
intro 29874
gen 29875
mp 589 29856 29876
intro 29877
dne 29878
intro 29879
gen 29880
intro 29881
gen 29882
mp 29819 29832 29883
intro 29884
gen 29885
mp 695 29815 29886
intro 29887
+ 14036 1
= 29889 69
imp 29890 89
all 29891
imp 29892 89
= 296 14036
imp 29894 89
all 29895
imp 29896 89
= 29889 5
imp 29898 89
all 29899
imp 29900 89
imp 29901 300
imp 29897 29902
spec 7048 14036 7049
spec 29903 59 29904
= 51 14036
imp 20506 300
spec 131 51 4885
spec 29907 14036 29908
= 1 14036
refl 14036
law 29911
subst 29910 14036 51 14037 29912
mp 29906 29909 29913
mp 29897 29905 29914
= 29889 169
imp 29916 89
all 29917
imp 29918 89
imp 300 29919
imp 875 29920
all 14316
spec 14335 5 14336
spec 29922 51 29923
spec 29921 1 29924
mp 649 29925 4885
mp 300 29926 4885
mp 29893 29915 29927
intro 29928
intro 29929
gen 29930
gen 29931
mp 657 29888 29932
intro 29933
= 5 51
= 17 51
= 370 1860
imp 29937 89
all 29938
imp 29939 89
+ 1865 148
= 133 29941
imp 29942 89
all 29943
imp 29944 89
imp 29945 89
imp 29940 29946
imp 29947 89
imp 1873 7259
imp 29948 29949
= 190 22917
imp 29951 89
all 29952
imp 29953 89
+ 22922 17
= 148 29955
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
imp 29954 29960
imp 29961 89
= 7 22917
imp 29963 89
all 29964
imp 29965 89
+ 22922 5
= 148 29967
imp 29968 89
all 29969
imp 29970 89
imp 29971 89
imp 29966 29972
imp 29973 89
imp 29974 125
imp 29962 29975
all 29976
= 473 429
imp 29978 89
all 29979
imp 29980 89
imp 29981 89
imp 427 29982
imp 29983 89
= 473 441
imp 29985 89
all 29986
imp 29987 89
imp 29988 89
imp 440 29989
imp 29990 89
imp 29991 125
imp 29984 29992
all 29993
all 29994
all 29995
spec 454 5 4885
spec 29996 1 29997
spec 452 0 29998
spec 29977 17 29999
spec 29950 51 30000
mp 629 30001 4885
mp 472 30002 4885
intro 30003
mp 629 4885 4885
intro 30005
intro 30006
mp 631 4885 30007
intro 30008
dne 30009
mp 629 30004 30010
intro 30011
mp 617 4885 4885
intro 30013
intro 30014
mp 631 4885 30015
intro 30016
dne 30017
mp 617 30012 30018
intro 30019
mp 632 4885 4885
intro 30021
intro 30022
mp 634 4885 30023
intro 30024
dne 30025
mp 632 30020 30026
intro 30027
mp 634 4885 23564
intro 30029
dne 30030
mp 472 30028 30031
intro 30032
mp 635 30033 4885
mp 29936 4885 30034
intro 30035
gen 30036
mp 637 4885 30037
intro 30038
dne 30039
mp 29935 4885 30040
intro 30041
gen 30042
mp 640 4885 30043
intro 30044
dne 30045
intro 30046
gen 30047
gen 30048
mp 645 29934 30049
intro 30050
imp 16350 16011
imp 30052 89
imp 30053 89
all 30054
imp 30055 89
= 133 16064
imp 30057 89
imp 13899 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
= 7 2170
imp 30064 89
all 30065
imp 30066 89
+ 2175 5
= 133 30068
imp 30069 89
all 30070
imp 30071 89
imp 30072 89
imp 30067 30073
imp 30074 89
imp 30075 89
all 30076
imp 22887 89
all 30078
imp 30079 89
all 30080
spec 360 5 4885
spec 30081 1 30082
spec 358 133 30083
imp 23064 13795
all 30085
all 30086
* 2422 5
s 30088
= 503 30089
imp 30090 89
all 30091
imp 30092 89
* 1 30089
+ 30094 133
= 17 30095
imp 30096 89
all 30097
imp 30098 89
imp 30099 89
imp 30093 30100
imp 30101 89
imp 30102 89
imp 30087 30103
imp 30104 89
imp 30105 89
imp 472 30106
imp 30107 89
imp 30108 89
all 30109
imp 30110 89
imp 30111 89
all 30112
imp 30113 89
= 148 16101
imp 30115 89
imp 30114 30116
imp 30117 89
imp 30118 89
all 30119
imp 30120 89
spec 30119 1 4885
= 148 465
imp 30123 89
all 30124
imp 30125 89
imp 30126 89
imp 463 30127
imp 30128 89
= 473 343
imp 30130 89
all 30131
imp 30132 89
imp 30133 89
imp 332 30134
imp 30135 89
= 473 1082
imp 30137 89
all 30138
imp 30139 89
imp 30140 89
imp 1081 30141
imp 30142 89
imp 30136 30143
imp 1761 30144
all 30145
all 30146
= 190 1783
imp 30148 89
all 30149
imp 30150 89
+ 1788 17
= 148 30152
imp 30153 89
all 30154
imp 30155 89
imp 30156 89
imp 30151 30157
imp 30158 89
imp 30159 89
imp 30147 30160
imp 30161 89
imp 30162 89
imp 30129 30163
imp 30164 89
imp 30165 89
all 30166
imp 30167 89
spec 13897 17 4885
= 457 1860
imp 30170 89
all 30171
imp 30172 89
+ 1865 51
= 133 30174
imp 30175 89
all 30176
imp 30177 89
imp 30178 89
imp 30173 30179
imp 30180 89
* 483 148
s 30182
= 539 30183
imp 30184 89
all 30185
imp 30186 89
* 1 30183
+ 30188 537
= 371 30189
imp 30190 89
all 30191
imp 30192 89
imp 30193 89
imp 30187 30194
imp 30195 89
imp 1033 30196
imp 535 30197
all 30198
all 30199
imp 30200 30076
imp 30201 89
imp 30202 89
imp 30181 30203
imp 30204 89
spec 30166 5 4885
mp 30181 4885 4885
= 503 2422
imp 30208 89
all 30209
imp 30210 89
= 1077 1893
imp 30212 89
all 30213
imp 30214 89
+ 1898 1075
= 473 30216
imp 30217 89
all 30218
imp 30219 89
imp 30220 89
imp 30215 30221
imp 30222 89
imp 23646 30223
imp 30211 30224
* 483 473
s 30226
= 13459 30227
imp 30228 89
all 30229
imp 30230 89
* 1 30227
+ 30232 13457
= 479 30233
imp 30234 89
all 30235
imp 30236 89
imp 30237 89
imp 30231 30238
imp 30239 89
imp 908 30240
imp 2904 30241
all 30242
spec 30243 5 4885
spec 30225 1 30244
= 2022 2378
imp 30246 89
all 30247
imp 30248 89
imp 23879 17842
imp 1877 30250
spec 20858 473 20859
spec 30251 474 30252
mp 535 30253 4885
spec 123 473 4885
mp 30249 30254 30255
mp 2421 30245 30256
mp 1033 30257 4885
intro 30258
intro 30259
gen 30260
gen 30261
mp 30200 4885 30262
mp 30075 30263 4885
intro 30264
mp 30202 30207 30265
intro 30266
mp 30205 30206 30267
intro 30268
mp 30168 30169 30269
intro 30270
mp 13899 4885 30271
* 2905 17
s 30273
= 601 30274
imp 30275 89
all 30276
imp 30277 89
* 1 30274
+ 30279 599
= 133 30280
imp 30281 89
all 30282
imp 30283 89
imp 30284 89
imp 30278 30285
imp 30286 89
= 370 30274
imp 30288 89
all 30289
imp 30290 89
+ 30279 148
= 133 30292
imp 30293 89
all 30294
imp 30295 89
imp 30296 89
imp 30291 30297
imp 30298 89
* 14460 133
s 30300
= 2764 30301
imp 30302 89
all 30303
imp 30304 89
* 1 30301
+ 30306 371
= 148 30307
imp 30308 89
all 30309
imp 30310 89
imp 30311 89
imp 30305 30312
imp 30313 89
= 7 30301
imp 30315 89
all 30316
imp 30317 89
+ 30306 5
= 148 30319
imp 30320 89
all 30321
imp 30322 89
imp 30323 89
imp 30318 30324
imp 30325 89
imp 30326 7268
imp 30314 30327
* 14740 148
s 30329
= 190 30330
imp 30331 89
all 30332
imp 30333 89
* 1 30330
+ 30335 17
= 371 30336
imp 30337 89
all 30338
imp 30339 89
imp 30340 89
imp 30334 30341
imp 30342 89
= 7 30330
imp 30344 89
all 30345
imp 30346 89
+ 30335 5
= 371 30348
imp 30349 89
all 30350
imp 30351 89
imp 30352 89
imp 30347 30353
imp 30354 89
imp 30355 125
imp 30343 30356
all 30357
imp 23646 125
imp 1890 30359
all 30360
all 30361
= 479 429
imp 30363 89
all 30364
imp 30365 89
imp 30366 89
imp 427 30367
imp 30368 89
= 479 441
imp 30370 89
all 30371
imp 30372 89
imp 30373 89
imp 440 30374
imp 30375 89
imp 30376 125
imp 30369 30377
all 30378
all 30379
all 30380
spec 454 17 4885
spec 30381 5 30382
spec 30362 369 30383
spec 30358 133 30384
spec 30328 16064 30385
mp 30299 30386 4885
= 2764 372
imp 30388 89
all 30389
imp 30390 89
= 14407 474
imp 30392 89
all 30393
imp 30394 89
* 474 133
s 30396
= 7 30397
imp 30398 89
all 30399
imp 30400 89
* 1 30397
+ 30402 5
= 148 30403
imp 30404 89
all 30405
imp 30406 89
imp 30407 89
imp 30401 30408
imp 30409 89
= 482 30301
imp 30411 89
all 30412
imp 30413 89
+ 30306 480
= 148 30415
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
imp 30414 30420
imp 30421 89
imp 30410 30422
imp 30395 30423
imp 2421 30197
all 30425
spec 30426 148 4885
spec 30424 1 30427
spec 107 369 4885
mp 30391 30428 30429
mp 30075 30430 4885
mp 30287 30387 30431
mp 30057 30272 30432
intro 30433
mp 30060 30122 30434
intro 30435
mp 30121 4885 30436
intro 30437
gen 30438
mp 30077 30084 30439
intro 30440
dne 30441
intro 30442
mp 519 4885 4885
intro 30444
intro 30445
mp 521 4885 30446
intro 30447
dne 30448
mp 519 30443 30449
intro 30450
mp 502 4885 4885
intro 30452
intro 30453
mp 521 4885 30454
intro 30455
dne 30456
mp 502 30451 30457
intro 30458
mp 522 4885 4885
intro 30460
intro 30461
mp 524 4885 30462
intro 30463
dne 30464
mp 522 30459 30465
intro 30466
mp 524 4885 23564
intro 30468
dne 30469
mp 472 30467 30470
intro 30471
mp 525 30472 4885
mp 30063 4885 30473
intro 30474
gen 30475
mp 527 4885 30476
intro 30477
dne 30478
mp 30056 4885 30479
intro 30480
gen 30481
mp 530 4885 30482
intro 30483
dne 30484
intro 30485
gen 30486
gen 30487
gen 30488
mp 594 30051 30489
intro 30490
+ 852 5
= 30492 371
imp 30493 89
all 30494
imp 30495 89
imp 30496 89
imp 440 30497
imp 30498 89
+ 852 17
= 30500 371
imp 30501 89
all 30502
imp 30503 89
imp 30504 89
imp 427 30505
imp 30506 89
+ 25107 133
= 30508 473
imp 30509 89
all 30510
imp 30511 89
imp 30512 89
imp 24949 30513
imp 30514 89
= 7 24352
imp 30516 89
all 30517
imp 30518 89
+ 25107 5
= 30520 473
imp 30521 89
all 30522
imp 30523 89
imp 30524 89
imp 30519 30525
imp 30526 89
imp 30527 287
imp 30515 30528
+ 25119 17
= 30530 479
imp 30531 89
all 30532
imp 30533 89
imp 30534 89
imp 24383 30535
imp 30536 89
= 7 24379
imp 30538 89
all 30539
imp 30540 89
+ 25119 5
= 30542 479
imp 30543 89
all 30544
imp 30545 89
imp 30546 89
imp 30541 30547
imp 30548 89
imp 30549 125
imp 30537 30550
all 30551
= 396 536
imp 30553 89
all 30554
imp 30555 89
imp 30556 89
imp 395 30557
imp 30558 89
= 314 536
imp 30560 89
all 30561
imp 30562 89
imp 30563 89
imp 312 30564
imp 30565 89
imp 30566 125
imp 30559 30567
all 30568
all 30569
spec 415 148 4885
spec 30570 327 30571
spec 30552 5 30572
spec 30529 1 30573
+ 24357 5
= 473 30575
imp 30576 89
all 30577
imp 30578 89
imp 30579 89
imp 30519 30580
imp 30581 89
imp 30582 30527
+ 25141 5
= 30584 479
imp 30585 89
all 30586
imp 30587 89
imp 30588 89
imp 899 30589
imp 30590 89
imp 908 30591
all 30592
= 536 343
imp 30594 89
all 30595
imp 30596 89
imp 30597 89
imp 332 30598
imp 30599 89
= 334 536
imp 30601 89
all 30602
imp 30603 89
imp 30604 89
imp 332 30605
imp 30606 89
imp 30600 30607
all 30608
all 30609
spec 420 148 4885
spec 30610 133 30611
spec 30593 17 30612
spec 30583 5 30613
mp 436 30614 4885
mp 30507 30574 30615
spec 30583 1 30613
mp 448 30617 4885
mp 30499 30616 30618
intro 30619
intro 30620
gen 30621
gen 30622
gen 30623
gen 30624
gen 30625
mp 455 30491 30626
intro 30627
mp 332 4885 4885
intro 30629
intro 30630
mp 349 4885 30631
intro 30632
dne 30633
mp 332 4885 30634
spec 30502 1 4885
+ 24968 17
= 30637 1
= 30637 42
= 852 428
spec 66 328 4885
spec 30640 1 30641
refl 334
law 30643
subst 30639 333 342 30642 30644
subst 30638 343 148 24893 30645
mp 335 30636 30646
intro 30647
mp 30504 4885 30648
intro 30649
gen 30650
mp 346 24886 30651
intro 30652
dne 30653
mp 338 30635 30654
intro 30655
intro 30656
gen 30657
gen 30658
gen 30659
gen 30660
mp 421 30628 30661
intro 30662
imp 382 89
all 30664
= 133 17
+ 377 17
= 378 30667
= 18846 21632
= 148 133
imp 30669 30670
spec 18852 17 18853
spec 30671 377 30672
+ 2169 148
= 30674 1
+ 14779 133
+ 2169 133
= 30676 30677
= 503 372
imp 30679 89
all 30680
imp 30681 89
= 370 474
imp 30683 89
all 30684
imp 30685 89
+ 556 133
= 30687 473
+ 14779 148
= 30689 473
imp 30690 225
imp 30688 30691
imp 30686 30692
= 2764 2378
imp 30694 89
all 30695
imp 30696 89
+ 1782 148
= 30698 479
* 474 1
+ 30700 371
= 30701 479
imp 30702 225
imp 30699 30703
imp 30697 30704
all 30705
= 14407 2422
imp 30707 89
all 30708
imp 30709 89
+ 13873 371
= 30711 536
* 2378 1
+ 30713 17
= 30714 536
imp 30715 225
imp 30712 30716
imp 30710 30717
all 30718
all 30719
= 370 1915
imp 30721 89
all 30722
imp 30723 89
+ 30088 133
= 30725 1009
+ 7562 17
= 30727 1009
imp 30728 225
imp 30726 30729
imp 30724 30730
all 30731
all 30732
all 30733
all 18781
spec 390 371 4885
spec 30735 148 30736
spec 30734 17 30737
spec 30720 133 30738
spec 30706 1 30739
spec 30693 5 30740
mp 30682 30741 4885
mp 382 30742 4885
mp 379 30743 4885
mp 129 20540 30744
= 2764 474
imp 30746 89
all 30747
imp 30748 89
= 30674 473
= 30676 473
imp 30751 722
imp 30750 30752
imp 30749 30753
= 14407 2378
imp 30755 89
all 30756
imp 30757 89
+ 1782 371
= 30759 479
+ 30700 148
= 30761 479
imp 30762 225
imp 30760 30763
imp 30758 30764
all 30765
= 3549 2422
imp 30767 89
all 30768
imp 30769 89
+ 13873 473
= 30771 536
imp 30772 30716
imp 30770 30773
all 30774
all 30775
spec 30734 133 30737
spec 30776 17 30777
spec 30766 5 30778
spec 30754 1 30779
mp 376 30780 4885
mp 379 30781 4885
mp 382 30782 4885
mp 225 30745 30783
subst 1383 5 1 30784 14349
subst 1323 1 5 30785 14376
refl 30667
law 30787
subst 30678 5 1 30786 30788
= 1 30687
refl 381
law 30791
subst 30790 381 371 4885 30792
subst 2596 381 30667 30789 30793
subst 30675 371 30667 30794 4885
mp 30668 30673 30795
mp 30666 4885 30796
intro 30797
gen 30798
mp 30665 4885 30799
intro 30800
dne 30801
mp 37 4885 30802
intro 30803
gen 30804
mp 399 4885 30805
intro 30806
dne 30807
intro 30808
mp 407 4885 4885
intro 30810
intro 30811
mp 409 4885 30812
intro 30813
dne 30814
mp 407 30809 30815
intro 30816
mp 312 4885 4885
intro 30818
intro 30819
mp 409 4885 30820
intro 30821
dne 30822
mp 312 30817 30823
intro 30824
mp 410 30825 4885
intro 30826
mp 400 4885 4885
intro 30828
intro 30829
mp 402 4885 30830
intro 30831
dne 30832
mp 400 30827 30833
intro 30834
intro 20436
intro 30836
mp 402 4885 30837
intro 30838
dne 30839
mp 395 30835 30840
intro 30841
mp 403 30842 4885
intro 30843
intro 30844
gen 30845
gen 30846
gen 30847
gen 30848
mp 416 30663 30849
intro 30850
s 30674
+ 30852 1
= 30853 30674
imp 30854 89
all 30855
imp 30856 89
spec 202 378 4885
+ 30687 1
= 30859 30674
imp 30860 89
all 30861
imp 30862 89
= 30853 30687
imp 30864 89
all 30865
imp 30866 89
+ 30396 371
s 30868
+ 30869 1
* 474 17
+ 30871 148
= 30870 30872
imp 30873 89
all 30874
imp 30875 89
+ 30872 1
= 30877 5
imp 30878 89
all 30879
imp 30880 89
= 30870 5
imp 30882 89
all 30883
imp 30884 89
imp 30881 30885
imp 30876 30886
* 2378 148
+ 30888 473
s 30889
+ 30890 1
= 30891 17
imp 30892 89
all 30893
imp 30894 89
= 30891 5
imp 30896 89
all 30897
imp 30898 89
imp 129 30899
imp 30895 30900
all 30901
s 378
spec 146 30903 4885
spec 30902 381 30904
spec 30887 378 30905
+ 2169 372
+ 30907 1
= 30908 30687
imp 30909 89
all 30910
imp 30911 89
= 30853 30907
imp 30913 89
all 30914
imp 30915 89
+ 30396 474
= 30870 30917
imp 30918 89
all 30919
imp 30920 89
+ 30917 1
= 30922 5
imp 30923 89
all 30924
imp 30925 89
imp 30926 30885
imp 30921 30927
+ 377 369
spec 30902 30929 30904
spec 30928 381 30930
+ 2169 369
+ 30932 1
= 30933 30907
imp 30934 89
all 30935
imp 30936 89
= 30853 30932
imp 30938 89
all 30939
imp 30940 89
+ 30396 372
= 30870 30942
imp 30943 89
all 30944
imp 30945 89
+ 30942 1
= 30947 5
imp 30948 89
all 30949
imp 30950 89
imp 30951 30885
imp 30946 30952
+ 377 308
spec 30902 30954 30904
spec 30953 30929 30955
= 30903 30954
= 30852 1
imp 30958 30885
spec 131 30903 4885
spec 30959 30954 30960
= 1 30932
addS 377 133
law 30963
refl 30954
law 30965
subst 30962 30954 30903 30964 30966
mp 30957 30961 30967
mp 30941 30956 30968
+ 2169 1
= 30970 2169
imp 30971 89
all 30972
imp 30973 89
+ 30396 1
= 30975 30396
imp 30976 89
all 30977
imp 30978 89
+ 30396 5
= 30947 30980
imp 30981 89
all 30982
imp 30983 89
imp 18915 30984
imp 30979 30985
+ 30888 1
= 30987 30888
imp 30988 89
all 30989
imp 30990 89
+ 30888 17
+ 30992 1
+ 30888 5
= 30993 30994
imp 30995 89
all 30996
imp 30997 89
imp 129 30998
imp 30991 30999
all 31000
+ 23426 1
= 31002 133
imp 31003 89
all 31004
imp 31005 89
+ 23426 17
+ 31007 1
= 31008 156
imp 31009 89
all 31010
imp 31011 89
imp 129 31012
imp 31006 31013
all 31014
all 31015
spec 165 377 4885
spec 31016 377 31017
spec 31001 308 31018
spec 30986 369 31019
spec 107 377 4885
mp 30974 31020 31021
mp 376 31022 4885
mp 30937 30969 31023
mp 30916 30931 31024
+ 556 1
= 31026 30687
imp 31027 89
all 31028
imp 31029 89
= 30908 556
imp 31031 89
all 31032
imp 31033 89
= 30922 30871
imp 31035 89
all 31036
imp 31037 89
+ 30871 1
= 31039 5
imp 31040 89
all 31041
imp 31042 89
imp 31043 30926
imp 31038 31044
+ 30888 2378
+ 31046 1
= 31047 17
imp 31048 89
all 31049
imp 31050 89
= 31047 5
imp 31052 89
all 31053
imp 31054 89
imp 129 31055
imp 31051 31056
all 31057
spec 146 30929 4885
spec 31058 380 31059
spec 31045 381 31060
* 372 189
+ 31062 1
= 31063 556
imp 31064 89
all 31065
imp 31066 89
= 30908 31062
imp 31068 89
all 31069
imp 31070 89
* 474 308
= 30922 31072
imp 31073 89
all 31074
imp 31075 89
+ 31072 1
= 31077 5
imp 31078 89
all 31079
imp 31080 89
imp 31081 30926
imp 31076 31082
* 369 6
spec 31058 31084 31059
spec 31083 380 31085
= 30929 31084
= 30907 1
imp 31088 30926
spec 131 30929 4885
spec 31089 31084 31090
= 1 31062
mulS 369 5
law 31093
refl 31084
law 31095
subst 31092 31084 30929 31094 31096
mp 31087 31091 31097
mp 31071 31086 31098
= 31077 1782
imp 31100 89
all 31101
imp 31102 89
imp 17842 31103
imp 30395 31104
= 3549 2378
imp 31106 89
all 31107
imp 31108 89
* 2378 17
+ 31110 1
= 31111 13873
imp 31112 89
all 31113
imp 31114 89
imp 129 31115
imp 31109 31116
all 31117
= 3539 133
imp 31119 89
all 31120
imp 31121 89
* 2422 17
+ 31123 1
= 31124 169
imp 31125 89
all 31126
imp 31127 89
imp 129 31128
imp 31122 31129
all 31130
all 31131
spec 178 369 4885
spec 31132 369 31133
spec 31118 6 31134
spec 31105 1 31135
mp 30391 31136 30429
mp 207 31137 4885
mp 31067 31099 31138
mp 31034 31061 31139
= 381 381
spec 31028 17 4885
mp 31141 31142 30792
intro 31143
mp 31030 31140 31144
mp 30912 31025 31145
mp 30867 30906 31146
= 381 378
= 30687 1
imp 31149 30881
spec 131 381 4885
spec 31150 378 31151
= 1 30674
refl 378
law 31154
subst 31153 378 371 4885 31155
subst 31149 371 378 31156 4885
mp 31148 31152 31157
mp 30863 31147 31158
mp 30857 30858 31159
intro 31160
imp 225 89
spec 367 1 4885
spec 366 5 31163
mp 31162 31164 4885
mp 207 31161 31165
intro 31166
dne 31167
intro 31168
intro 31169
intro 31170
gen 31171
gen 31172
gen 31173
gen 31174
gen 31175
gen 31176
mp 391 30851 31177
intro 31178
imp 1323 89
spec 230 5 27234
mp 225 31181 20145
spec 29660 1 29661
subst 1323 1 5 4885 14376
mp 125 31183 31184
mp 129 4885 31185
intro 31186
mp 31180 31182 31187
intro 31188
gen 31189
gen 31190
mp 368 31179 31191
intro 31192
imp 341 89
all 31194
= 30492 17
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
imp 440 31200
imp 31201 89
imp 31202 89
all 31203
imp 31204 89
* 214 5
spec 325 31206 4885
spec 31205 17 31207
imp 448 89
all 31209
imp 31210 89
spec 31209 1 4885
imp 30499 448
* 778 1
+ 31214 5
= 31215 473
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
imp 2093 31220
imp 31221 89
imp 31222 2102
all 31223
= 334 479
imp 31225 89
all 31226
imp 31227 89
imp 31228 89
imp 332 31229
imp 31230 89
= 479 343
imp 31232 89
all 31233
imp 31234 89
imp 31235 89
imp 332 31236
imp 31237 89
imp 31231 31238
all 31239
all 31240
spec 354 133 4885
spec 31241 17 31242
spec 31224 5 31243
spec 31213 1 31244
mp 341 31245 4885
mp 350 31212 31246
intro 31247
mp 31211 4885 31248
intro 31249
gen 31250
mp 31195 31208 31251
intro 31252
dne 31253
gen 31254
gen 31255
gen 31256
mp 361 31193 31257
intro 31258
mp 340 4885 30631
intro 31260
dne 31261
mp 332 4885 31262
mp 338 4885 4885
intro 31264
intro 31265
mp 340 4885 31266
intro 31267
dne 31268
spec 431 1 4885
= 1 30637
subst 31271 334 148 4885 30644
subst 16191 334 343 30645 31272
mp 344 31270 31273
intro 31274
mp 433 4885 31275
intro 31276
gen 31277
mp 337 31269 31278
intro 31279
dne 31280
mp 347 31263 31281
intro 31282
intro 31283
gen 31284
gen 31285
gen 31286
gen 31287
mp 355 31259 31288
intro 31289
= 314 189
imp 31291 89
all 31292
imp 31293 89
imp 31294 89
imp 312 31295
imp 31296 89
imp 31297 89
all 31298
imp 31299 89
imp 324 31300
all 31301
= 20394 0
imp 31303 89
all 31304
imp 31305 89
imp 31306 89
imp 20393 31307
imp 31308 89
imp 31309 89
all 31310
imp 31311 89
ind 324
+ 58 0
= 31314 0
imp 31315 89
all 31316
imp 31317 89
imp 31318 89
imp 306 31319
imp 31320 89
spec 31310 0 4885
* 214 0
+ 31323 0
= 31324 0
spec 31316 0 4885
* 6 0
+ 31327 0
= 31328 1
mul0 214
law 31330
add0 31323
law 31332
subst 31329 31323 0 31331 31333
mp 31325 31326 31334
intro 31335
mp 31318 29471 31336
intro 31337
mp 31321 31322 31338
intro 31339
mp 31312 31313 31340
+ 380 5
= 31342 308
imp 31343 89
all 31344
imp 31345 89
imp 31346 89
imp 17826 31347
imp 31348 89
imp 31349 89
all 31350
imp 31351 89
mp 318 4885 4885
intro 31353
intro 31354
mp 320 4885 31355
intro 31356
dne 31357
+ 14779 5
= 31359 369
imp 31360 89
all 31361
imp 31362 89
imp 31363 89
imp 20420 31364
imp 31365 89
imp 31366 89
all 31367
imp 31368 89
= 6 308
imp 31370 89
= 22976 369
imp 31372 89
all 31373
imp 31374 89
+ 380 189
= 31376 308
imp 31377 89
all 31378
imp 31379 89
imp 31380 89
imp 31375 31381
imp 31382 89
spec 31367 6 4885
imp 27935 89
= 22981 5
imp 31386 89
all 31387
imp 31388 89
imp 31385 31389
imp 17842 31390
spec 231 6 4885
spec 31391 308 31392
mp 24283 31393 4885
mp 31371 31394 4885
mp 31375 4885 31395
+ 313 6
= 31397 189
spec 31378 1 4885
+ 377 189
= 31400 1
s 314
s 30667
= 31403 214
refl 31402
law 31405
subst 31404 314 17 4885 31406
addS 313 5
law 31408
subst 31401 31402 189 31407 31409
mp 31398 31399 31410
intro 31411
mp 31380 31396 31412
intro 31413
mp 31383 31384 31414
intro 31415
mp 31369 4885 31416
intro 31417
+ 380 0
= 31419 308
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
imp 18683 31424
imp 31425 89
spec 31367 0 4885
spec 306 133 4885
mp 18683 4885 31428
* 308 214
+ 31430 0
= 31431 189
spec 31421 214 4885
+ 31084 0
= 31434 1
+ 313 308
= 30929 1
+ 64 1
+ 64 189
= 31438 31439
subst 29541 6 308 4885 29755
refl 308
law 31442
subst 14492 308 6 31441 31443
+ 58 6
refl 31445
law 31446
subst 31440 6 308 31444 31447
subst 31437 31397 189 31410 31448
mulS 308 1
law 31450
add0 31430
law 31452
subst 31435 31430 31436 31451 31453
subst 31435 31436 189 31449 31454
mp 31432 31433 31455
intro 31456
mp 31423 31429 31457
intro 31458
mp 31426 31427 31459
intro 31460
mp 31369 4885 31461
intro 31462
mp 31371 31418 31463
intro 31464
dne 31465
mp 31369 4885 31466
intro 31467
gen 31468
mp 317 31358 31469
intro 31470
dne 31471
intro 31472
mp 320 4885 30820
intro 31474
dne 31475
mp 312 31473 31476
mp 31352 4885 31477
intro 31478
gen 31479
mp 323 4885 31480
intro 31481
dne 31482
intro 31483
gen 31484
mp 31302 31341 31485
gen 31486
mp 326 31290 31487
intro 31488
gen 19042
mp 307 31489 31490
intro 31491
spec 219 1 4885
mp 213 31493 19016
intro 31494
gen 31495
mp 302 31492 31496
intro 31497
mp 286 4885 4885
= 274 134
= 21632 13
imp 31501 286
= 18846 13
imp 31503 18504
all 31504
spec 46 17 4885
spec 31505 1 31506
spec 31502 133 31507
= 13 19781
refl 133
law 31510
subst 18141 133 5 4885 31511
subst 1383 5 133 31512 14349
refl 134
law 31514
subst 31509 133 5 31513 31515
subst 20056 8 134 31516 4885
mp 31500 31508 31517
mp 287 31499 31518
intro 31519
intro 31520
+ 275 5
= 276 31522
spec 18848 275 18854
+ 28665 17
+ 259 17
= 31525 31526
= 1 18
subst 19981 274 8 4885 19984
refl 8
law 31530
subst 31528 8 274 31529 31531
refl 31522
law 31533
subst 31527 274 8 31532 31534
subst 7310 278 31522 31535 4885
mp 31523 31524 31536
mp 286 31521 31537
intro 31538
* 25 25
+ 31540 17
= 260 31541
= 252 25
imp 31542 31543
= 3241 8
imp 7266 31545
all 31546
= 7274 8
imp 7277 31548
all 31549
all 31550
spec 284 133 4885
spec 31551 17 31552
spec 31547 5 31553
spec 31544 1 31554
mp 279 31555 4885
mp 280 31539 31556
intro 31557
gen 31558
gen 31559
gen 31560
gen 31561
mp 295 31498 31562
intro 31563
= 19888 18
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
= 278 276
= 2428 260
imp 31571 89
all 31572
imp 31573 89
s 276
+ 31575 1
= 31576 5
imp 31577 89
all 31578
imp 31579 89
= 264 1
imp 31581 89
imp 31580 31582
spec 210 278 4885
spec 31583 276 31584
s 18
+ 31586 1
= 31587 252
imp 31588 89
all 31589
imp 31590 89
s 274
+ 31592 1
= 31593 857
imp 31594 89
all 31595
imp 31596 89
* 857 857
+ 31598 371
= 31576 31599
imp 31600 89
all 31601
imp 31602 89
imp 31597 31603
+ 22362 1
= 31605 18
imp 31606 89
all 31607
imp 31608 89
s 7757
+ 31610 1
= 31611 264
imp 31612 89
all 31613
imp 31614 89
imp 31609 31615
all 31616
all 31617
spec 272 5 4885
spec 31618 1 31619
spec 270 133 31620
spec 31604 17 31621
= 8 274
imp 31623 89
= 19 252
imp 31625 89
all 31626
imp 31627 89
+ 274 1
= 31629 5
imp 31630 89
all 31631
imp 31632 89
= 18 1
imp 31634 89
= 31593 5
imp 31636 89
all 31637
imp 31638 89
imp 31635 31639
imp 31633 31640
spec 231 8 4885
spec 31641 274 31642
imp 19951 89
= 8 3241
imp 31645 89
all 31646
imp 31647 89
imp 31644 31648
spec 227 274 4885
spec 31649 8 31650
mp 31569 31651 4885
mp 31628 31643 31652
subst 31528 8 274 4885 31531
mp 280 4885 31654
intro 31655
mp 31624 31653 31656
mp 31591 31622 31657
mp 31574 31585 31658
= 1 260
refl 276
law 31661
subst 31660 276 278 4885 31662
mp 31570 31659 31663
mp 89 4885 31664
intro 31665
s 7265
+ 31667 1
= 31668 5
imp 31669 89
all 31670
imp 31671 89
imp 31672 7311
spec 210 276 4885
spec 31673 278 31674
+ 3242 1
= 31676 156
imp 31677 89
all 31678
imp 31679 89
* 156 156
+ 31681 133
= 31668 31682
imp 31683 89
all 31684
imp 31685 89
imp 31680 31686
+ 13598 1
= 31688 18
imp 31689 89
all 31690
imp 31691 89
* 13597 13597
+ 31693 473
s 31694
+ 31695 1
= 31696 264
imp 31697 89
all 31698
imp 31699 89
imp 31692 31700
all 31701
s 25319
+ 31703 1
= 31704 18
imp 31705 89
all 31706
imp 31707 89
* 25319 25319
+ 31709 479
s 31710
+ 31711 1
= 31712 264
imp 31713 89
all 31714
imp 31715 89
imp 31708 31716
all 31717
all 31718
spec 272 133 4885
spec 31719 17 31720
spec 31702 5 31721
spec 31687 1 31722
imp 280 89
imp 20056 89
= 31676 5
imp 31726 89
all 31727
imp 31728 89
imp 31725 31729
imp 19951 31730
spec 231 274 4885
spec 31731 8 31732
mp 31568 31733 4885
mp 31724 31734 4885
mp 258 31723 31735
mp 268 31675 31736
mp 279 31737 4885
mp 89 4885 31738
intro 31739
mp 31569 31666 31740
intro 31741
dne 31742
intro 31743
dne 31744
intro 31745
gen 31746
gen 31747
gen 31748
gen 31749
mp 285 31564 31750
intro 31751
+ 259 252
s 31753
+ 31754 1
= 31755 264
imp 31756 89
all 31757
imp 31758 89
= 262 31754
imp 31760 89
all 31761
imp 31762 89
+ 7264 3241
s 31764
= 31668 31765
imp 31766 89
all 31767
imp 31768 89
+ 31765 1
= 31770 5
imp 31771 89
all 31772
imp 31773 89
imp 31774 31672
imp 31769 31775
= 31696 17
imp 31777 89
all 31778
imp 31779 89
= 31696 5
imp 31781 89
all 31782
imp 31783 89
imp 129 31784
imp 31780 31785
all 31786
+ 275 274
s 31788
spec 146 31575 4885
spec 31787 31789 31790
spec 31776 278 31791
+ 260 1
= 31793 31753
imp 31794 89
all 31795
imp 31796 89
+ 7265 1
= 31798 5
imp 31799 89
all 31800
imp 31801 89
= 31668 6
imp 31803 89
all 31804
imp 31805 89
imp 31802 31806
spec 196 276 4885
spec 31807 31788 31808
= 149 252
imp 31810 89
all 31811
imp 31812 89
+ 259 1
= 31814 259
imp 31815 89
all 31816
imp 31817 89
+ 7264 1
= 31819 7264
imp 31820 89
all 31821
imp 31822 89
+ 7264 5
= 31798 31824
imp 31825 89
all 31826
imp 31827 89
imp 19999 31828
imp 31823 31829
+ 31693 1
= 31831 31693
imp 31832 89
all 31833
imp 31834 89
+ 31693 17
+ 31836 1
+ 31693 5
= 31837 31838
imp 31839 89
all 31840
imp 31841 89
imp 129 31842
imp 31835 31843
all 31844
+ 7692 1
= 31846 133
imp 31847 89
all 31848
imp 31849 89
+ 7692 17
+ 31851 1
= 31852 156
imp 31853 89
all 31854
imp 31855 89
imp 129 31856
imp 31850 31857
all 31858
all 31859
spec 165 275 4885
spec 31860 275 31861
spec 31845 133 31862
spec 31830 274 31863
spec 107 275 4885
mp 31818 31864 31865
= 16146 857
imp 31867 89
all 31868
imp 31869 89
spec 118 133 4885
spec 31870 17 31871
mp 31813 31866 31872
mp 31797 31809 31873
mp 31763 31792 31874
* 253 253
+ 31876 1
= 31877 264
imp 31878 89
all 31879
imp 31880 89
= 31755 31876
imp 31882 89
all 31883
imp 31884 89
* 3242 3242
= 31770 31886
imp 31887 89
all 31888
imp 31889 89
+ 31886 1
= 31891 5
imp 31892 89
all 31893
imp 31894 89
imp 31895 31774
imp 31890 31896
+ 31693 13597
s 31898
+ 31899 1
= 31900 17
imp 31901 89
all 31902
imp 31903 89
= 31900 5
imp 31905 89
all 31906
imp 31907 89
imp 129 31908
imp 31904 31909
all 31910
* 31592 31592
spec 146 31789 4885
spec 31911 31912 31913
spec 31897 278 31914
+ 31789 274
= 31916 31912
spec 31883 274 4885
+ 31754 252
= 31919 1
+ 133 26083
+ 133 31921
+ 1201 31922
+ 1201 31923
+ 27353 31924
+ 17 31925
+ 17 31926
+ 51 31927
= 1 31876
= 31876 1
+ 51 19972
* 31931 31931
+ 51 19901
* 31933 31933
= 31934 1
+ 1201 31921
+ 1201 31936
+ 27353 31937
+ 17 31938
+ 31931 31939
+ 148 26104
+ 16910 31941
+ 16910 31942
+ 26083 31943
+ 133 31944
+ 31933 31945
= 31946 1
+ 19972 31939
+ 51 31948
+ 19901 31945
+ 51 31950
= 31951 296
= 31950 1
+ 133 31939
+ 17 31954
+ 148 31945
+ 133 31956
= 31957 134
= 31956 1
+ 133 31938
+ 17 31960
+ 148 31944
+ 133 31962
= 31963 134
= 31962 1
+ 133 31937
+ 27353 31966
+ 148 31943
+ 26083 31968
+ 26083 1
= 31969 31970
= 31968 1
+ 133 31936
+ 1201 31973
+ 148 31942
+ 16910 31975
= 31976 21132
+ 148 21132
+ 16910 149
= 31978 31979
spec 25887 1201 25888
spec 31980 31921 31981
refl 31974
law 31983
subst 31977 31973 31923 31982 31984
spec 31980 31936 31981
subst 31972 31974 31924 31985 31986
refl 31967
law 31988
subst 31971 31966 31924 31987 31989
+ 148 31970
+ 26083 149
= 31991 31992
spec 25887 27353 25888
spec 31993 31937 31994
subst 31965 31967 31925 31990 31995
refl 31961
law 31997
subst 31964 31960 31925 31996 31998
+ 148 134
+ 133 149
= 32000 32001
spec 25887 17 25888
spec 32002 31938 32003
subst 31959 31961 31926 31999 32004
refl 31955
law 32006
subst 31958 31954 31926 32005 32007
= 19902 32001
spec 22439 133 22440
spec 32009 31939 32010
subst 31953 31955 31927 32008 32011
refl 31949
law 32013
subst 31952 31948 31927 32012 32014
+ 31933 1
+ 51 19902
= 32016 32017
spec 27402 19972 27403
spec 32018 31939 32019
subst 31947 31949 31928 32015 32020
* 51 31931
* 19972 31931
+ 32022 32023
* 51 31933
* 19901 31933
+ 32025 32026
= 32027 1
+ 31931 32023
+ 31933 32026
= 32030 32016
= 32026 1
+ 27353 1201
+ 17 32033
+ 32034 31936
+ 26083 16910
+ 133 32036
+ 32037 31942
= 32038 1
+ 32033 31936
+ 17 32040
+ 32036 31942
+ 133 32042
= 32043 134
+ 32036 1
+ 26083 21132
= 32045 32046
+ 26104 5
+ 32048 1
+ 26104 8
= 32049 32050
all 32051
spec 23 27353 4885
spec 32052 1201 32053
spec 32047 31936 32054
refl 32041
law 32056
subst 32044 32040 31938 32055 32057
+ 32037 1
+ 133 32045
= 32059 32060
spec 22439 32033 22440
spec 32061 31936 32062
subst 32039 32041 31939 32058 32063
* 17 31931
* 133 31931
+ 32065 32066
* 133 31933
* 148 31933
+ 32068 32069
= 32070 1
+ 32034 32066
+ 32037 32069
= 32073 32059
= 32069 1
+ 1201 26083
+ 133 32076
spec 31980 26083 31981
* 133 19972
+ 26277 32079
* 148 19901
+ 17008 32081
= 32082 1
+ 133 32079
+ 148 32081
= 32085 149
= 32081 1
+ 750 26083
+ 1549 26104
+ 1 26104
= 32089 32090
refl 32088
law 32092
subst 32091 750 1201 17566 32093
* 148 134
+ 1549 1455
= 32095 32096
spec 28247 17 28248
spec 32097 133 32098
subst 32087 32088 32076 32094 32099
refl 32084
law 32101
subst 32086 32079 32076 32100 32102
+ 1 32081
= 32082 32104
spec 53 133 4885
refl 32080
law 32107
subst 32105 26277 133 32106 32108
subst 32083 32084 32077 32103 32109
* 148 296
+ 17008 1455
= 32111 32112
spec 28247 51 28248
spec 32113 19972 32114
subst 32075 32080 32077 32110 32115
subst 32075 32077 31936 32078 32116
refl 32072
law 32118
subst 32074 32066 31936 32117 32119
+ 1 32069
= 32070 32121
= 32068 1
* 17 19972
+ 13311 32124
* 133 19901
+ 26277 32126
= 32127 1
+ 17 32124
+ 133 32126
= 32130 134
* 133 134
+ 26083 696
= 32132 32133
spec 21217 17 21218
spec 32134 133 32135
refl 32129
law 32137
subst 32131 32124 32033 32136 32138
+ 1 32126
= 32127 32140
refl 32125
law 32142
subst 32141 13311 17 16977 32143
subst 32128 32129 32034 32139 32144
spec 26285 19972 26286
subst 32123 32125 32034 32145 32146
refl 32067
law 32148
subst 32122 32065 32034 32147 32149
subst 32071 32072 32035 32120 32150
* 19901 1
+ 696 1455
= 32152 32153
* 19781 1
+ 1455 59
= 32155 32156
all 32157
spec 80 17 4885
spec 32158 133 32159
spec 32154 31931 32160
subst 32032 32067 32035 32151 32161
subst 32032 32035 31939 32064 32162
refl 32029
law 32164
subst 32031 32023 31939 32163 32165
+ 1 32026
= 32027 32167
= 32025 1
* 51 19972
+ 14036 32170
* 51 19901
+ 14036 32172
= 32173 1
+ 51 32170
+ 51 32172
= 32176 296
= 32172 1
+ 1859 14295
+ 14295 3399
= 32180 1
+ 17 14295
+ 133 3399
= 32183 134
refl 32182
law 32185
subst 32184 14295 133 25055 32186
+ 1 3399
= 32180 32188
spec 56 17 4885
refl 32179
law 32191
subst 32189 1859 17 32190 32192
subst 32181 32182 19972 32187 32193
* 51 134
+ 14295 55
= 32195 32196
spec 26857 17 26858
spec 32197 133 32198
subst 32178 32179 19972 32194 32199
refl 32175
law 32201
subst 32177 32170 19972 32200 32202
+ 1 32172
= 32173 32204
refl 32171
law 32206
subst 32205 14036 51 14037 32207
subst 32174 32175 31931 32203 32208
spec 27527 19972 27528
subst 32169 32171 31931 32209 32210
refl 32024
law 32212
subst 32168 32022 31931 32211 32213
subst 32028 32029 31940 32166 32214
* 31933 1
+ 55 32152
= 32216 32217
spec 9157 19972 9158
spec 32218 31931 32219
subst 31935 32024 31940 32215 32220
subst 31935 31940 31928 32021 32221
* 31931 31592
* 31933 253
= 32224 32216
= 253 1
+ 19972 51
+ 19901 51
= 32228 1
+ 17 22370
spec 22418 133 22424
+ 17 3112
+ 133 22426
= 32233 134
refl 32232
law 32235
subst 32234 3112 22370 26423 32236
spec 32009 51 32010
subst 32229 32232 32230 32237 32238
subst 32229 32230 31931 32231 32239
s 19972
= 1 32228
+ 19972 0
s 32243
+ 19901 0
s 32245
= 32246 214
add0 19972
law 32248
refl 32244
law 32250
subst 32247 32243 19972 32249 32251
addS 19972 0
law 32253
subst 32229 32244 32241 32252 32254
refl 32227
law 32256
subst 32242 32227 32241 32255 32257
= 253 214
refl 31592
law 32260
subst 32259 274 19972 19982 32261
subst 32226 32241 32227 32258 32262
subst 32226 32227 31931 32240 32263
refl 32223
law 32265
subst 32225 31592 31931 32264 32266
* 1 253
= 31876 32268
refl 31912
law 32270
subst 32269 31592 31931 32264 32271
subst 31930 32223 31932 32267 32272
subst 31930 31932 31928 32222 32273
subst 31929 31912 31928 32274 32271
+ 51 31939
+ 32276 19972
+ 51 31945
+ 32278 19901
= 32279 1
+ 31939 19972
+ 51 32281
+ 31945 19901
+ 51 32283
= 32284 296
= 32283 1
+ 31938 19972
+ 17 32287
+ 31944 19901
+ 133 32289
= 32290 134
= 32289 1
+ 17 31924
+ 27353 32293
+ 26083 134
+ 133 31970
= 32295 32296
+ 26104 1
+ 5 32298
= 32050 32299
all 32300
spec 34 27353 4885
spec 32301 17 32302
spec 32297 31924 32303
+ 31937 19972
+ 27353 32305
+ 31943 19901
+ 26083 32307
= 32308 31970
= 32307 1
+ 17 31923
+ 1201 32311
+ 16910 134
= 32313 26159
spec 26664 17 26665
spec 32314 31923 32315
+ 31936 19972
+ 1201 32317
+ 31942 19901
+ 16910 32319
= 32320 21132
= 32319 1
+ 17 31922
+ 1201 32323
spec 32314 31922 32315
+ 31921 19972
+ 1201 32326
+ 31941 19901
+ 16910 32328
= 32329 21132
= 32328 1
+ 17 31921
+ 133 32332
spec 32002 31921 32003
+ 26083 19972
+ 133 32335
+ 26104 19901
+ 148 32337
= 32338 149
= 32337 1
+ 26083 133
+ 17 32341
+ 26104 148
+ 133 32343
= 32344 134
= 32298 32090
spec 15 26083 4885
spec 32346 133 32347
refl 32342
law 32349
subst 32345 32341 31921 32348 32350
+ 26104 134
+ 133 32298
= 32352 32353
+ 26171 8
+ 26171 1
+ 5 32356
= 32355 32357
all 32358
spec 34 26083 4885
spec 32359 17 32360
spec 32354 133 32361
subst 32340 32342 32332 32351 32362
refl 32336
law 32364
subst 32339 32335 32332 32363 32365
+ 31941 1
+ 148 32298
= 32367 32368
= 19919 25884
all 32370
spec 23 133 4885
spec 32371 26083 32372
spec 32369 19972 32373
subst 32331 32336 32333 32366 32374
subst 32331 32333 32323 32334 32375
refl 32327
law 32377
subst 32330 32326 32323 32376 32378
+ 31942 1
+ 16910 32367
= 32380 32381
+ 17215 5
+ 32383 1
= 32384 26660
all 32385
spec 23 1201 4885
spec 32386 31921 32387
spec 32382 19972 32388
subst 32322 32327 32324 32379 32389
subst 32322 32324 32311 32325 32390
refl 32318
law 32392
subst 32321 32317 32311 32391 32393
+ 31943 1
+ 16910 32380
= 32395 32396
spec 32386 31936 32387
spec 32397 19972 32398
subst 32310 32318 32312 32394 32399
subst 32310 32312 32293 32316 32400
refl 32306
law 32402
subst 32309 32305 32293 32401 32403
+ 31944 1
+ 26083 32395
= 32405 32406
spec 32052 31937 32053
spec 32407 19972 32408
subst 32292 32306 32294 32404 32409
subst 32292 32294 31926 32304 32410
refl 32288
law 32412
subst 32291 32287 31926 32411 32413
+ 31945 1
+ 133 32405
= 32415 32416
spec 22439 31938 22440
spec 32417 19972 32418
subst 32286 32288 31927 32414 32419
refl 32282
law 32421
subst 32285 32281 31927 32420 32422
+ 32278 1
+ 51 32415
= 32424 32425
spec 27402 31939 27403
spec 32426 19972 32427
subst 32280 32282 31928 32423 32428
+ 32276 274
+ 32278 252
= 32431 32424
refl 32430
law 32433
subst 32432 274 19972 19982 32434
+ 1 252
= 31919 32436
= 31754 1
+ 31939 51
+ 31945 51
= 32440 1
+ 51 31938
+ 17 32442
spec 22418 31938 22424
+ 31938 51
+ 17 32445
+ 31944 51
+ 133 32447
= 32448 134
= 32447 1
+ 51 31937
+ 27353 32451
+ 26083 296
+ 51 31970
= 32453 32454
spec 32301 51 32302
spec 32455 31937 32456
+ 31937 51
+ 27353 32458
+ 31943 51
+ 26083 32460
= 32461 31970
= 32460 1
+ 51 31936
+ 1201 32464
+ 16910 296
+ 51 21132
= 32466 32467
spec 26664 51 26665
spec 32468 31936 32469
+ 31936 51
+ 1201 32471
+ 31942 51
+ 16910 32473
= 32474 21132
= 32473 1
+ 51 31921
+ 1201 32477
spec 32468 31921 32469
+ 31921 51
+ 1201 32480
+ 31941 51
+ 16910 32482
= 32483 21132
= 32482 1
+ 51 26083
+ 133 32486
+ 148 296
+ 51 149
= 32488 32489
spec 25887 51 25888
spec 32490 26083 32491
+ 26083 51
+ 133 32493
+ 26104 51
+ 148 32495
= 32496 149
spec 32346 51 32347
refl 32494
law 32499
subst 32497 32493 32486 32498 32500
spec 32369 51 32373
subst 32485 32494 32487 32501 32502
subst 32485 32487 32477 32492 32503
refl 32481
law 32505
subst 32484 32480 32477 32504 32506
spec 32382 51 32388
subst 32476 32481 32478 32507 32508
subst 32476 32478 32464 32479 32509
refl 32472
law 32511
subst 32475 32471 32464 32510 32512
spec 32397 51 32398
subst 32463 32472 32465 32513 32514
subst 32463 32465 32451 32470 32515
refl 32459
law 32517
subst 32462 32458 32451 32516 32518
spec 32407 51 32408
subst 32450 32459 32452 32519 32520
subst 32450 32452 32442 32457 32521
refl 32446
law 32523
subst 32449 32445 32442 32522 32524
spec 32417 51 32418
subst 32441 32446 32443 32525 32526
subst 32441 32443 32276 32444 32527
s 31939
= 1 32440
+ 31939 0
s 32531
+ 31945 0
s 32533
= 32534 214
add0 31939
law 32536
refl 32532
law 32538
subst 32535 32531 31939 32537 32539
addS 31939 0
law 32541
subst 32441 32532 32529 32540 32542
refl 32439
law 32544
subst 32530 32439 32529 32543 32545
= 31754 214
= 31753 1
+ 1201 32076
+ 27353 32549
+ 32550 19972
+ 16910 26104
+ 16910 32552
+ 26083 32553
+ 32554 19901
= 32555 1
+ 17 31937
+ 27353 32557
spec 32297 31937 32303
+ 32549 19972
+ 27353 32560
+ 32553 19901
+ 26083 32562
= 32563 31970
= 32562 1
+ 17 31936
+ 1201 32566
spec 32314 31936 32315
+ 32076 19972
+ 1201 32569
+ 32552 19901
+ 16910 32571
= 32572 21132
= 32571 1
+ 1201 32332
spec 32314 31921 32315
+ 1201 32335
+ 16910 32337
= 32578 21132
refl 32577
law 32580
subst 32579 32335 32332 32363 32581
+ 32552 1
+ 16910 32298
= 32583 32584
spec 32386 26083 32387
spec 32585 19972 32586
subst 32574 32577 32575 32582 32587
subst 32574 32575 32566 32576 32588
refl 32570
law 32590
subst 32573 32569 32566 32589 32591
+ 32553 1
+ 16910 32583
= 32593 32594
spec 32386 32076 32387
spec 32595 19972 32596
subst 32565 32570 32567 32592 32597
subst 32565 32567 32557 32568 32598
refl 32561
law 32600
subst 32564 32560 32557 32599 32601
+ 32554 1
+ 26083 32593
= 32603 32604
spec 32052 32549 32053
spec 32605 19972 32606
subst 32556 32561 32558 32602 32607
subst 32556 32558 31939 32559 32608
+ 32550 274
+ 32554 252
= 32611 32603
refl 32610
law 32613
subst 32612 274 19972 19982 32614
= 31753 32436
= 259 1
* 19972 19972
* 19901 19901
= 32619 1
+ 32033 32076
spec 32047 32076 32054
+ 32124 32079
+ 32126 32081
= 32624 1
+ 32033 32079
+ 32036 32081
= 32627 32045
refl 32626
law 32629
subst 32628 32079 32076 32100 32630
= 32624 32104
refl 32623
law 32633
subst 32632 32124 32033 32136 32634
subst 32625 32626 32621 32631 32635
spec 32154 19972 32160
subst 32620 32623 32621 32636 32637
subst 32620 32621 32550 32622 32638
* 19972 274
* 19901 252
= 32641 32152
refl 32640
law 32643
subst 32642 274 19972 19982 32644
* 1 252
= 259 32646
refl 275
law 32648
subst 32647 274 19972 19982 32649
subst 32617 32640 32618 32645 32650
subst 32617 32618 32550 32639 32651
refl 31788
law 32653
subst 32616 275 32550 32652 32654
subst 32548 32610 32551 32615 32655
subst 32548 32551 31939 32609 32656
refl 31789
law 32658
subst 32547 31788 31939 32657 32659
subst 32438 32529 32439 32546 32660
subst 32438 32439 32276 32528 32661
refl 31916
law 32663
subst 32437 31789 32276 32662 32664
subst 31920 32430 32277 32435 32665
subst 31920 32277 31928 32429 32666
subst 31920 31928 31912 32275 32667
mp 31917 31918 32668
intro 32669
mp 31885 31915 32670
+ 263 1
= 32672 264
imp 32673 89
all 32674
imp 32675 89
= 31877 263
imp 32677 89
all 32678
imp 32679 89
= 31891 275
imp 32681 89
all 32682
imp 32683 89
+ 275 1
= 32685 5
imp 32686 89
all 32687
imp 32688 89
imp 32689 31895
imp 32684 32690
* 13598 13598
+ 32692 1
= 32693 17
imp 32694 89
all 32695
imp 32696 89
= 32693 5
imp 32698 89
all 32699
imp 32700 89
imp 129 32701
imp 32697 32702
all 32703
spec 146 31912 4885
spec 32704 277 32705
spec 32691 278 32706
= 31676 274
imp 32708 89
all 32709
imp 32710 89
* 274 5
= 31891 32712
imp 32713 89
all 32714
imp 32715 89
imp 31729 32716
imp 32711 32717
= 31688 252
imp 32719 89
all 32720
imp 32721 89
* 13598 17
+ 32723 1
* 252 5
= 32724 32725
imp 32726 89
all 32727
imp 32728 89
imp 129 32729
imp 32722 32730
all 32731
+ 13657 1
= 32733 133
imp 32734 89
all 32735
imp 32736 89
* 13657 17
+ 32738 1
= 32739 169
imp 32740 89
all 32741
imp 32742 89
imp 129 32743
imp 32737 32744
all 32745
all 32746
spec 178 31592 4885
spec 32747 8 32748
spec 32732 31592 32749
spec 32718 8 32750
mp 258 32751 4885
mp 258 32752 4885
mp 32680 32707 32753
= 32685 31522
imp 32755 89
all 32756
imp 32757 89
spec 118 277 4885
spec 32758 5 32759
mp 32676 32754 32760
mp 31881 32671 32761
mp 31759 31875 32762
intro 32763
gen 32764
gen 32765
gen 32766
gen 32767
mp 273 31752 32768
intro 32769
imp 138 89
= 242 241
= 241 17434
imp 32773 17891
imp 27910 32774
= 17434 242
imp 32776 286
imp 16008 32777
all 32778
spec 247 5 4885
spec 32779 17 32780
spec 32775 1 32781
imp 29502 765
spec 227 17 4885
spec 32783 5 32784
mp 32771 32785 4885
mp 776 32782 32786
* 133 6
= 1 32788
refl 241
law 32790
subst 32789 241 242 4885 32791
mp 32772 32787 32792
subst 1383 5 17 32793 14349
mp 37 4885 32794
intro 32795
= 17434 241
imp 32797 30666
imp 153 32798
* 148 214
= 32800 242
imp 32801 18504
imp 19927 32802
all 32803
spec 247 17 4885
spec 32804 5 32805
spec 32799 1 32806
mp 138 32807 4885
mp 243 32808 4885
mp 37 4885 32809
intro 32810
mp 32771 32796 32811
intro 32812
dne 32813
intro 32814
gen 32815
gen 32816
gen 32817
mp 251 32770 32818
intro 32819
= 29113 0
= 148 149
= 1 25666
refl 18230
law 32824
subst 32823 18230 133 18232 32825
subst 32822 0 1 14377 32826
subst 7268 134 17 4885 32827
intro 32828
= 31438 0
= 26118 0
imp 32831 212
spec 239 64 4885
spec 32832 1 32833
+ 16942 5
= 32835 1
= 1 29511
mulS 1 5
law 32838
refl 29113
law 32840
subst 32837 29113 31438 32839 32841
subst 32836 29113 0 4885 32842
mp 32830 32834 32843
mp 212 32829 32844
intro 32845
+ 32788 29113
+ 32788 0
= 32847 32848
+ 1 29511
= 32850 13346
= 29511 0
imp 32851 32852
+ 1 29516
= 32854 13
= 29516 5
imp 32855 32856
all 32857
spec 46 29113 4885
spec 32858 0 32859
spec 32853 32788 32860
* 148 189
+ 32862 29511
= 32863 1
* 134 6
* 19781 189
= 32866 1
* 133 189
= 32868 1
+ 32862 0
= 1 32870
add0 32788
law 32872
refl 32848
law 32874
subst 32871 32848 32788 32873 32875
= 1 32862
refl 32788
law 32878
subst 32877 32788 13299 4885 32879
subst 32869 32788 32848 32876 32880
* 1 189
= 32866 32882
refl 32865
law 32884
subst 32883 134 17 4885 32885
subst 32867 13299 32848 32881 32886
+ 17172 133
+ 64 32888
+ 1 32889
= 1 32866
* 21632 7018
+ 5 148
* 32893 22368
= 32894 1
+ 1 64
+ 32896 32888
+ 28177 1
+ 5 26118
= 32898 32899
spec 22 64 25461
spec 32900 32888 32901
* 1 7018
* 133 7018
+ 32903 32904
* 5 22368
* 148 22368
+ 32906 32907
= 32908 1
+ 32896 32904
+ 28177 32907
= 32911 32898
= 32907 1
+ 133 17172
spec 19498 17172 19499
+ 26277 169
+ 17008 167
= 32917 1
+ 133 169
+ 148 167
= 32920 149
refl 32919
law 32922
subst 32921 169 17172 17480 32923
= 32917 28461
refl 32916
law 32926
subst 32925 26277 133 32106 32927
subst 32918 32919 32914 32924 32928
spec 32113 5 32114
subst 32913 32916 32914 32929 32930
subst 32913 32914 32888 32915 32931
refl 32910
law 32933
subst 32912 32904 32888 32932 32934
+ 1 32907
= 32908 32936
= 32906 1
+ 52 64
+ 13309 16942
+ 1 16942
= 32940 32941
refl 32939
law 32943
subst 32942 52 1 25561 32944
spec 25566 5 25567
subst 32938 32939 32896 32945 32946
refl 32905
law 32948
subst 32937 32903 32896 32947 32949
subst 32909 32910 32897 32935 32950
* 32893 1
+ 59 1455
= 32952 32953
spec 79 133 25577
spec 32954 7018 32955
subst 32895 32905 32897 32951 32956
subst 32895 32897 32890 32902 32957
* 21632 6
* 32893 189
= 32960 32952
refl 32959
law 32962
subst 32961 6 7018 27949 32963
spec 19498 1 19499
subst 32883 134 21632 32965 32885
subst 32867 32959 32892 32964 32966
subst 32867 32892 32890 32958 32967
subst 32891 32865 32890 32968 32885
+ 32888 32896
+ 1199 148
+ 32971 28177
= 32972 1
+ 64 133
+ 1 32974
+ 17172 32975
+ 16942 148
+ 5 32977
+ 1199 32978
= 32979 1
+ 17172 32974
+ 1 32981
+ 1199 32977
+ 5 32983
= 32984 8
+ 1199 26118
+ 16942 27387
= 32986 32987
spec 28353 64 28354
spec 32988 133 32989
refl 32982
law 32991
subst 32985 32981 32889 32990 32992
spec 28353 1 28354
spec 27389 32974 32994
subst 32980 32982 32890 32993 32995
+ 133 32896
+ 17172 32997
+ 148 28177
+ 1199 32999
= 33000 27387
= 32999 1
+ 133 64
+ 1 33003
+ 148 16942
+ 5 33005
= 33006 8
spec 19498 64 19499
refl 33004
law 33009
subst 33007 33003 32974 33008 33010
spec 22421 64 25895
subst 33002 33004 32975 33011 33012
refl 32998
law 33014
subst 33001 32997 32975 33013 33015
+ 32971 1
+ 1199 149
= 33017 33018
+ 1044 5
+ 33020 1
= 33021 28350
all 33022
spec 23 17172 4885
spec 33023 133 33024
spec 33019 32896 33025
subst 32973 32998 32976 33016 33026
subst 32973 32976 32890 32996 33027
+ 32888 29113
+ 32971 29511
= 33030 33017
= 29511 1
= 29511 59
subst 33033 6 7018 27949 32841
subst 33032 32903 32896 32947 33034
refl 33029
law 33036
subst 33031 29113 32896 33035 33037
= 32863 32850
= 32862 1
= 32862 1455
subst 33041 6 7018 27949 32879
subst 33040 32904 32888 32932 33042
refl 32847
law 33044
subst 33039 32788 32888 33043 33045
subst 32864 33029 32970 33038 33046
subst 32864 32970 32890 33028 33047
subst 32864 32890 32865 32969 33048
subst 32864 32865 32848 32887 33049
mp 32849 32861 33050
mp 32821 32846 33051
mp 30666 4885 33052
intro 33053
gen 33054
mp 137 4885 33055
intro 33056
dne 33057
intro 33058
intro 33059
gen 33060
gen 33061
gen 33062
mp 248 32820 33063
intro 33064
+ 5 214
= 33066 0
= 214 0
imp 33067 33068
imp 238 33069
all 33070
= 13346 0
imp 33072 18996
ind 238
mp 33073 33074 19011
= 9 0
nz 8
law 33077
= 31586 1
+ 17 6
= 1 33080
addS 5 1
law 33082
refl 33066
law 33084
subst 33081 33066 9 33083 33085
subst 33079 33066 0 4885 33086
mp 33076 33078 33087
intro 33088
dne 33089
intro 33090
intro 33091
gen 33092
mp 33071 33075 33093
gen 33094
mp 240 33065 33095
intro 33096
spec 20858 1 20859
spec 17844 5 33098
spec 23249 1 23250
mp 129 33100 4885
mp 208 33101 4885
mp 207 33099 33102
mp 225 33103 4885
mp 20840 20841 33104
intro 33105
dne 33106
intro 33107
intro 33108
gen 33109
gen 33110
mp 236 33097 33111
intro 33112
mp 213 31493 4885
= 370 133
imp 33115 89
all 33116
imp 33117 89
spec 33116 1 4885
+ 369 5
= 33120 1
= 1 154
refl 156
law 33123
subst 33122 156 17 4885 33124
subst 1363 17 156 33125 16269
= 33120 149
+ 51 21632
+ 133 214
+ 148 6
= 1 33130
= 33130 1
+ 148 7018
= 33133 1
+ 51 19781
= 33135 296
refl 22417
law 33137
subst 33136 134 21632 32965 33138
spec 32490 1 32491
subst 33134 22417 33128 33139 33140
= 33130 149
refl 33129
law 33143
subst 33142 214 296 13360 33144
subst 33132 22416 33128 33141 33145
subst 33131 33129 33128 33146 33144
+ 22370 1
+ 22414 5
= 33149 1
+ 22414 1
= 33151 32489
spec 27402 133 27403
spec 33152 1 33153
subst 33150 22417 33128 33139 33154
= 33120 13
refl 503
law 33157
subst 33156 308 22370 26436 33158
subst 33121 33148 33128 33155 33159
subst 33121 33128 33129 33147 33160
subst 33127 214 5 20389 33161
subst 33121 156 17 33126 33162
mp 17835 33119 33163
intro 33164
mp 33118 4885 33165
intro 33166
gen 33167
mp 217 33114 33168
intro 33169
dne 33170
mp 17838 4885 33171
intro 33172
= 133 134
subst 33174 0 1 14377 22129
subst 7259 25 5 4885 33175
mp 37 4885 33176
intro 33177
dne 33178
mp 17838 4885 33179
intro 33180
mp 213 33173 33181
intro 33182
dne 33183
mp 17838 4885 33184
intro 33185
gen 33186
mp 128 4885 33187
intro 33188
dne 33189
intro 33190
intro 33191
gen 33192
gen 33193
mp 232 33113 33194
intro 33195
imp 207 89
= 8 189
imp 33198 89
all 33199
imp 33200 89
imp 33197 33201
all 33202
imp 227 33203
all 33204
imp 112 89
imp 33206 1335
all 33207
ind 227
mp 112 4885 14367
intro 33210
dne 33211
intro 33212
gen 33213
mp 33208 33209 33214
spec 196 1 4885
spec 195 17 33216
spec 32783 1 4885
imp 941 18711
spec 196 17 4885
spec 33219 1 33220
mp 142 33221 4885
subst 18687 214 5 20389 33222
mp 17838 4885 33223
intro 33224
mp 730 33218 33225
mp 722 33217 33226
subst 29498 214 5 20389 33227
mp 17742 4885 33228
intro 33229
gen 33230
mp 217 33114 33231
intro 33232
dne 33233
mp 33201 4885 33234
intro 33235
spec 112 6 4885
subst 29431 0 1 14377 33237
mp 33201 4885 33238
intro 33239
mp 213 33236 33240
intro 33241
dne 33242
intro 33243
gen 33244
intro 33245
gen 33246
mp 33205 33215 33247
mp 228 33196 33248
intro 33249
imp 33068 89
= 6 214
imp 33252 89
all 33253
imp 33254 89
imp 33251 33255
imp 219 33256
all 33257
imp 18996 89
= 0 214
imp 33260 89
all 33261
imp 33262 89
imp 33259 33263
ind 219
mp 18996 4885 14386
intro 33266
dne 33267
intro 33268
mp 33264 33265 33269
= 214 214
spec 33253 1 4885
refl 214
law 33273
mp 33271 33272 33274
intro 33275
intro 33276
intro 33277
gen 33278
mp 33258 33270 33279
mp 220 33250 33280
intro 33281
mp 207 33099 4885
spec 130 5 14267
subst 1383 5 1 4885 14349
mp 1323 33284 33285
mp 225 33283 33286
mp 20840 20841 33287
intro 33288
intro 33289
gen 33290
gen 33291
mp 211 33282 33292
intro 33293
nz 1
law 33295
= 33066 13348
+ 1 6
= 33298 13346
= 6 0
imp 33299 33300
+ 1 189
= 33302 13
= 189 5
imp 33303 33304
all 33305
spec 46 214 4885
spec 33306 0 33307
spec 33301 5 33308
= 33080 1
= 1 22123
refl 13348
law 33312
subst 33311 13348 5 19417 33313
subst 27920 5 13348 33314 4885
+ 17 7018
= 33316 1
+ 17 296
= 33318 27929
spec 25735 51 25736
spec 33319 1 33320
subst 33317 26888 27917 27927 33321
= 33080 25
subst 33323 214 296 13360 33085
subst 33310 26887 27917 33322 33324
subst 33310 27917 7 27954 33325
subst 33310 7 13348 33315 33326
mp 33297 33309 33327
mp 33068 33296 33328
mp 89 4885 33329
intro 33330
gen 33331
mp 200 4885 33332
intro 33333
dne 33334
intro 33335
gen 33336
mp 203 33294 33337
intro 33338
spec 18737 1 4885
+ 308 5
= 33341 214
= 1 156
refl 25
law 33344
subst 33343 25 5 4885 33345
subst 1383 5 25 33346 14349
= 33341 1
+ 51 42
s 25
s 156
= 1 33351
= 33351 1
+ 42 51
+ 21597 51
= 33355 1
+ 1 22368
spec 26889 17 26891
+ 1 22388
+ 5 3112
= 33360 8
refl 33359
law 33362
subst 33361 22388 22368 22389 33363
+ 21597 1
= 33365 25733
spec 22 17 25461
spec 33366 51 33367
subst 33356 33359 33357 33364 33368
subst 33356 33357 33349 33358 33369
s 42
= 1 33355
+ 42 0
s 33373
+ 21597 0
s 33375
= 33376 214
add0 42
law 33378
refl 33374
law 33380
subst 33377 33373 42 33379 33381
addS 42 0
law 33383
subst 33356 33374 33371 33382 33384
refl 33354
law 33386
subst 33372 33354 33371 33385 33387
= 33351 214
refl 33350
law 33390
subst 33389 25 42 21635 33391
subst 33353 33371 33354 33388 33392
subst 33353 33354 33349 33370 33393
subst 33352 33350 33349 33394 33391
+ 22370 5
= 33396 1
+ 51 156
= 33398 296
refl 27929
law 33400
subst 33399 25 42 21635 33401
= 33148 22417
spec 27402 17 27403
spec 33403 1 33404
subst 33397 27929 33349 33402 33405
= 33341 13
refl 190
law 33408
subst 33407 189 22368 22404 33409
subst 33348 27928 33349 33406 33410
subst 33348 33349 33350 33395 33411
subst 33342 25 5 33347 33412
mp 191 33340 33413
intro 33414
mp 18739 4885 33415
intro 33416
gen 33417
mp 128 4885 33418
intro 33419
dne 33420
intro 33421
gen 33422
gen 33423
mp 197 33339 33424
intro 33425
spec 151 1 4885
+ 134 5
= 33428 18
= 19908 134
= 19781 133
imp 33430 33431
= 23787 8
= 23786 5
imp 33433 33434
all 33435
spec 40 134 4885
spec 33436 17 33437
spec 33432 5 33438
+ 19781 17
= 33440 1
+ 1 21597
+ 154 5
= 1 33443
= 33443 1
+ 21897 5
= 33446 1
+ 5 21632
spec 32 133 25751
+ 17 19781
= 33450 25
refl 25733
law 33452
subst 33451 134 21632 32965 33453
+ 21897 1
+ 17 149
= 33455 33456
spec 25420 133 25421
spec 33457 1 33458
subst 33447 25733 33448 33454 33459
subst 33447 33448 33442 33449 33460
= 33443 13
refl 180
law 33463
subst 33462 156 21597 21922 33464
subst 33445 33365 33442 33461 33465
subst 33444 180 33442 33466 33464
+ 21632 5
+ 32893 17
= 33469 1
+ 1 156
+ 5 154
= 33472 8
refl 33471
law 33474
subst 33473 156 21597 21922 33475
+ 32893 1
= 33477 22420
spec 22 133 25461
spec 33478 5 33479
subst 33470 33471 33442 33476 33480
= 33440 42
refl 33428
law 33483
subst 33482 134 21632 32965 33484
subst 33441 33468 33442 33481 33485
subst 33441 33442 180 33467 33486
subst 33441 180 18 4885 33487
mp 33429 33439 33488
mp 135 33427 33489
intro 33490
mp 153 4885 33491
intro 33492
gen 33493
mp 183 4885 33494
intro 33495
dne 33496
intro 33497
gen 33498
gen 33499
gen 33500
mp 188 33426 33501
intro 33502
+ 1113 1
= 33504 167
imp 33505 89
all 33506
imp 33507 89
+ 20900 1
= 33509 1113
imp 33510 89
all 33511
imp 33512 89
+ 17172 1455
+ 1113 33514
= 33515 167
spec 33511 33514 4885
+ 1199 64
+ 20900 33518
= 33519 583
= 1 7274
refl 857
law 33522
subst 33521 857 148 4885 33523
subst 18297 148 857 33524 18859
* 7274 5
+ 1199 33526
+ 20900 33527
* 7274 1
= 33528 33529
= 1 19781
subst 33531 134 17 4885 31515
subst 1363 17 134 33532 16269
= 33528 1
+ 17172 1044
+ 16064 33535
+ 64 33536
* 857 134
* 7274 19781
= 1 33539
= 33539 1
+ 5 371
* 33542 21632
+ 17 473
* 33544 32893
= 33545 1
+ 64 17172
+ 16064 1044
+ 33547 33548
+ 16942 1199
+ 599 17140
+ 33550 33551
= 33552 1
+ 17172 33548
+ 64 33554
+ 1199 33551
+ 16942 33556
= 33557 26118
+ 1199 21210
+ 599 27387
= 33559 33560
spec 28353 16064 28354
spec 33561 1044 33562
refl 33555
law 33564
subst 33558 33554 33536 33563 33565
+ 33550 1
= 33567 32987
spec 26224 17172 26225
spec 33568 33548 33569
subst 33553 33555 33537 33566 33570
* 5 21632
* 371 21632
+ 33572 33573
* 17 32893
* 473 32893
+ 33575 33576
= 33577 1
+ 33547 33573
+ 33550 33576
= 33580 33567
= 33576 1
+ 1154 1113
+ 1215 20900
= 33584 1
+ 16064 1113
+ 599 20900
= 33587 21210
spec 21145 133 21146
refl 33586
law 33590
subst 33588 1113 1044 33589 33591
+ 1 20900
= 33584 33593
refl 33583
law 33595
subst 33594 1154 16064 21160 33596
subst 33585 33586 33548 33592 33597
* 473 8
+ 1215 1217
= 33599 33600
spec 20196 1 20197
spec 33601 133 33602
subst 33582 33583 33548 33598 33603
refl 33579
law 33605
subst 33581 33573 33548 33604 33606
+ 1 33576
= 33577 33608
= 33575 1
+ 59 17172
+ 69 1199
= 33612 28199
refl 33611
law 33614
subst 33613 59 64 13320 33615
spec 13337 1 13338
spec 72 133 33617
subst 33610 33611 33547 33616 33618
refl 33574
law 33620
subst 33609 33572 33547 33619 33621
subst 33578 33579 33549 33607 33622
* 33544 1
+ 70 1217
= 33624 33625
* 156 1
+ 696 59
= 33627 33628
all 33629
spec 80 5 4885
spec 33630 371 33631
spec 33626 21632 33632
subst 33546 33574 33549 33623 33633
subst 33546 33549 33537 33571 33634
* 33542 134
* 33544 19781
= 33637 33624
refl 33636
law 33639
subst 33638 134 21632 32965 33640
* 1 19781
= 33539 33642
spec 21704 5 21705
refl 33538
law 33645
subst 33643 857 33542 33644 33646
subst 33541 33636 33543 33641 33647
subst 33541 33543 33537 33635 33648
subst 33540 33538 33537 33649 33646
+ 16064 17172
+ 64 33651
+ 1044 33652
+ 599 1199
+ 16942 33654
+ 17140 33655
= 33656 1
+ 1044 33651
+ 64 33658
+ 17140 33654
+ 16942 33660
= 33661 26118
= 33660 1
+ 1044 17172
+ 16064 33664
+ 17140 1199
+ 599 33666
= 33667 21210
+ 17140 1
+ 1 17140
= 33669 33670
spec 15 1044 4885
spec 33671 17172 33672
refl 33665
law 33674
subst 33668 33664 33535 33673 33675
+ 17140 21210
+ 599 33669
= 33677 33678
+ 17244 8
+ 17244 1
+ 5 33681
= 33680 33682
all 33683
spec 34 1044 4885
spec 33684 16064 33685
spec 33679 17172 33686
subst 33663 33665 33536 33676 33687
refl 33659
law 33689
subst 33662 33658 33536 33688 33690
+ 17140 26118
+ 16942 33669
= 33692 33693
spec 33684 64 33685
spec 33694 33651 33695
subst 33657 33659 33537 33691 33696
* 857 1
+ 17172 33698
+ 1044 33699
+ 17140 33527
= 33701 33669
= 33527 1
+ 64 16064
+ 17172 33704
+ 16942 599
+ 1199 33706
= 33707 1
+ 17172 16064
+ 64 33709
+ 1199 599
+ 16942 33711
= 33712 26118
spec 28200 16064 28201
refl 33710
law 33715
subst 33713 33709 33651 33714 33716
spec 32988 16064 32989
subst 33708 33710 33652 33717 33718
= 33527 27387
= 33526 1
* 33542 1
* 33544 5
= 33723 1
+ 59 1154
+ 69 1215
= 33726 1
+ 64 1154
+ 16942 1215
= 33729 26118
refl 33728
law 33731
subst 33730 1154 16064 21160 33732
= 33726 20165
refl 33725
law 33735
subst 33734 59 64 13320 33736
subst 33727 33728 33704 33733 33737
spec 33626 1 33632
subst 33724 33725 33704 33738 33739
= 33526 64
refl 33698
law 33742
subst 33741 857 33542 33644 33743
subst 33721 33722 33704 33740 33744
refl 33699
law 33746
subst 33720 33698 33704 33745 33747
subst 33703 33705 33652 33719 33748
refl 33700
law 33750
subst 33702 33699 33652 33749 33751
+ 1 33527
= 33528 33753
+ 1113 33699
refl 33755
law 33756
subst 33754 1113 1044 33589 33757
subst 33534 33700 33653 33752 33758
subst 33534 33653 33537 33697 33759
subst 33534 33537 33538 33650 33760
subst 33530 134 17 33533 33761
subst 33520 857 148 33525 33762
mp 33516 33517 33763
intro 33764
mp 33513 4885 33765
intro 33766
gen 33767
mp 137 4885 33768
intro 33769
dne 33770
mp 33508 4885 33771
intro 33772
gen 33773
mp 152 4885 33774
intro 33775
dne 33776
intro 33777
intro 33778
gen 33779
gen 33780
gen 33781
gen 33782
mp 179 33503 33783
intro 33784
+ 7755 1
= 33786 154
imp 33787 89
all 33788
imp 33789 89
+ 1116 1
= 33791 7755
imp 33792 89
all 33793
imp 33794 89
+ 7755 8
= 33796 154
spec 33793 8 4885
+ 1116 18
= 33799 21632
+ 7274 1
= 33799 33801
= 33799 1
+ 5 22411
+ 1 33804
+ 857 134
+ 7274 19781
= 1 33807
= 33807 1
+ 33542 21632
+ 33544 32893
= 33811 1
+ 1 22411
+ 5 33813
spec 32 22411 25751
+ 371 21632
+ 5 33816
+ 473 32893
+ 17 33818
= 33819 25
= 33818 1
+ 1 7755
+ 5 1116
= 33823 8
spec 21704 133 21705
refl 33822
law 33826
subst 33824 7755 22411 33825 33827
+ 479 8
+ 5 2022
= 33829 33830
all 33831
spec 34 371 4885
spec 33832 1 33833
spec 21588 133 33834
subst 33821 33822 33813 33828 33835
refl 33817
law 33837
subst 33820 33816 33813 33836 33838
+ 33544 1
+ 17 16160
= 33840 33841
spec 25420 371 25421
spec 33842 21632 33843
subst 33812 33817 33814 33839 33844
subst 33812 33814 33805 33815 33845
+ 33542 134
+ 33544 19781
= 33848 33840
refl 33847
law 33850
subst 33849 134 21632 32965 33851
+ 1 19781
= 33807 33853
refl 33806
law 33855
subst 33854 857 33542 33644 33856
subst 33809 33847 33810 33852 33857
subst 33809 33810 33805 33846 33858
subst 33808 33806 33805 33859 33856
+ 22411 13
+ 148 473
+ 33862 19853
= 33863 1
+ 1 33542
+ 133 33865
+ 5 33544
+ 148 33867
= 33868 1
+ 133 33542
+ 1 33870
+ 148 33544
+ 5 33872
= 33873 8
+ 148 25
= 33875 33456
spec 25887 5 25888
spec 33876 371 33877
refl 33871
law 33879
subst 33874 33870 33804 33878 33880
spec 22421 33542 25895
subst 33869 33871 33805 33881 33882
+ 371 13
+ 133 33884
+ 473 19853
+ 148 33886
= 33887 149
= 33886 1
+ 1 857
+ 5 7274
= 33891 8
refl 33890
law 33893
subst 33892 857 33542 33644 33894
spec 21588 5 33834
subst 33889 33890 33865 33895 33896
refl 33885
law 33898
subst 33888 33884 33865 33897 33899
+ 33862 1
+ 148 16160
= 33901 33902
spec 32371 371 32372
spec 33903 13 33904
subst 33864 33885 33866 33900 33905
subst 33864 33866 33805 33883 33906
+ 22411 8
+ 33862 18
= 33909 33901
refl 33908
law 33911
subst 33910 8 13 19875 33912
+ 1 18
= 33799 33914
refl 33796
law 33916
subst 33915 7755 22411 33825 33917
subst 33803 33908 33861 33913 33918
subst 33803 33861 33805 33907 33919
subst 33803 33805 33806 33860 33920
subst 33802 134 17 33533 33921
subst 33800 857 148 33525 33922
mp 33797 33798 33923
intro 33924
mp 33795 4885 33925
intro 33926
gen 33927
mp 137 4885 33928
intro 33929
dne 33930
mp 33790 4885 33931
intro 33932
gen 33933
mp 152 4885 33934
intro 33935
dne 33936
intro 33937
intro 33938
gen 33939
gen 33940
gen 33941
gen 33942
mp 166 33785 33943
intro 33944
= 22419 17
spec 16148 8 4885
+ 371 18
= 33948 1
= 33948 13
= 1 23786
subst 33951 19781 133 4885 23920
subst 18141 133 19781 33952 31511
+ 1 32893
+ 23786 5
= 1 33955
= 33955 1
+ 24088 5
= 33958 1
+ 5 18846
spec 32 148 25751
+ 17 857
= 33962 25
spec 19620 1 19621
refl 22420
law 33965
subst 33963 149 18846 33964 33966
+ 24088 1
+ 17 16146
= 33968 33969
spec 25420 148 25421
spec 33970 1 33971
subst 33959 22420 33960 33967 33972
subst 33959 33960 33954 33961 33973
= 33955 13
spec 19620 5 19621
refl 19908
law 33977
subst 33975 19781 32893 33976 33978
subst 33957 33477 33954 33974 33979
subst 33956 19908 33954 33980 33978
+ 148 13
+ 371 19853
= 33983 1
+ 5 23786
= 33985 8
refl 33853
law 33987
subst 33986 19781 32893 33976 33988
spec 21589 1 21590
spec 25886 5 33990
subst 33984 33853 33954 33989 33991
= 33948 16146
refl 22419
law 33994
subst 33993 8 13 19875 33995
subst 33949 33982 33954 33992 33996
subst 33949 33954 19908 33981 33997
subst 33950 19781 133 33953 33998
subst 33949 134 17 33533 33999
mp 33946 33947 34000
intro 34001
mp 16150 4885 34002
intro 34003
gen 34004
mp 137 4885 34005
intro 34006
dne 34007
mp 16008 4885 34008
intro 34009
gen 34010
mp 137 4885 34011
intro 34012
dne 34013
intro 34014
intro 34015
gen 34016
gen 34017
gen 34018
mp 147 33945 34019
intro 34020
= 13348 1
spec 127 0 4885
= 22123 1
subst 34024 5 1 4885 19417
mp 34022 34023 34025
intro 34026
intro 34027
gen 34028
gen 34029
mp 132 34021 34030
intro 34031
= 7010 214
spec 121 51 4885
= 1 6
subst 34035 214 296 13360 33274
subst 13345 296 214 34036 7014
mp 34033 34034 34037
intro 34038
gen 34039
mp 124 34032 34040
intro 34041
= 8 8
spec 115 1 4885
mp 34043 34044 31531
intro 34045
gen 34046
gen 34047
mp 119 34042 34048
intro 34049
spec 110 1 4885
mp 3 34051 18432
intro 34052
gen 34053
mp 113 34050 34054
intro 34055
= 13346 1
spec 105 0 4885
mp 34057 34058 13352
intro 34059
gen 34060
mp 108 34056 34061
intro 34062
= 13212 0
spec 100 0 4885
mp 34064 34065 13216
intro 34066
gen 34067
mp 103 34063 34068
intro 34069
spec 95 1 4885
mp 56 34071 14270
intro 34072
gen 34073
mp 98 34070 34074
intro 34075
spec 90 51 4885
mp 53 34077 25561
intro 34078
gen 34079
mp 93 34076 34080
intro 34081
* 69 214
* 17 242
= 34083 34084
imp 84 34085
all 34086
* 59 0
* 5 13212
= 34088 34089
ind 84
* 69 0
= 34092 1
= 18219 70
refl 13213
law 34095
subst 34094 0 13212 13219 34096
= 1 18219
mul0 5
law 34099
subst 34098 13213 0 34100 34096
subst 14361 13213 34089 34097 34101
mul0 59
law 34103
subst 34093 0 34089 34102 34104
mp 34090 34091 34105
* 750 6
= 34107 1
+ 82 69
* 750 5
+ 34110 750
= 34111 1
+ 83 69
+ 28594 750
= 34114 1
* 17 13295
* 133 13296
= 34117 696
mulS 5 1
law 34119
subst 13300 242 13295 34120 13362
refl 34116
law 34122
subst 34118 13295 242 34121 34123
= 1 34117
* 133 1348
+ 28594 696
= 34126 34127
spec 21217 59 21218
spec 34128 5 34129
subst 34125 34116 34113 34130 34123
subst 34115 34116 34084 34124 34131
= 34111 27729
refl 34109
law 34134
subst 34133 82 83 4885 34135
subst 34112 34113 34084 34132 34136
mulS 69 1
law 34138
subst 34108 34109 34084 34137 34139
intro 34140
gen 34141
mp 34087 34106 34142
gen 34143
gen 34144
mp 87 34082 34145
intro 34146
= 32712 1
* 1 18
* 5 274
= 34150 1
+ 13317 64
+ 17172 16942
= 34153 1
+ 70 64
+ 169 16942
= 34156 14276
spec 66 1 4885
spec 65 5 34158
refl 34155
law 34160
subst 34157 64 59 34159 34161
= 34153 32941
spec 65 17 34158
refl 34152
law 34165
subst 34163 13317 70 34164 34166
subst 34154 34155 77 34162 34167
* 5 134
+ 17172 59
= 34169 34170
spec 73 17 25553
spec 34171 5 34172
subst 34151 34152 77 34168 34173
* 274 1
* 1 274
= 34175 34176
spec 66 18 4885
spec 34177 1 34178
subst 34148 34149 77 34174 34179
gen 34180
gen 34181
gen 34182
mp 81 34147 34183
intro 34184
* 17 33066
+ 69 241
= 34186 34187
imp 72 34188
all 34189
* 5 13346
+ 59 13213
= 34191 34192
ind 72
* 17 13348
= 34195 1
= 69 1
+ 59 0
+ 69 0
= 34199 1348
refl 34198
law 34201
subst 34200 0 13213 34101 34202
= 1 34199
add0 59
law 34205
subst 34204 34198 59 34206 34202
subst 34197 34198 34192 34203 34207
= 34195 70
refl 34191
law 34210
subst 34209 13346 1 13352 34211
subst 34196 59 34192 34208 34212
mp 34193 34194 34213
* 133 33080
= 34215 1
* 17 9
* 133 31586
= 34218 1
+ 68 17
* 133 18
+ 34221 133
= 34222 1
+ 71 17
+ 750 169
+ 34225 133
= 34226 1
+ 70 17
+ 69 34228
+ 169 133
+ 750 34230
= 34231 1518
mulS 17 1
law 34233
subst 32789 241 34228 34234 32791
refl 34229
law 34236
subst 34232 34228 241 34235 34237
+ 34225 1
+ 750 14276
= 34239 34240
+ 18485 1
+ 1549 8
= 34242 34243
all 34244
spec 23 69 4885
spec 34245 70 34246
spec 34241 17 34247
subst 34227 34229 34187 34238 34248
= 34222 21632
refl 34220
law 34251
subst 34250 68 71 4885 34252
subst 34223 34224 34187 34249 34253
mulS 17 8
law 34255
subst 34219 34220 34187 34254 34256
= 34215 696
refl 34186
law 34259
subst 34258 33066 9 33083 34260
subst 34216 34217 34187 34257 34261
intro 34262
gen 34263
mp 34190 34214 34264
gen 34265
gen 34266
mp 75 34185 34267
intro 34268
= 242 31206
imp 65 34270
all 34271
= 13212 48
ind 65
= 13213 1
subst 20591 48 0 20590 20593
subst 34275 0 48 34276 13216
mp 34273 34274 34277
* 6 17
= 1 34279
spec 62 1 4885
spec 61 5 34281
refl 31206
law 34283
subst 34280 31206 13298 34282 34284
subst 13366 59 64 4885 13368
subst 13297 13298 31206 34285 34286
subst 13301 13295 31206 34287 34120
intro 34288
gen 34289
mp 34272 34278 34290
gen 34291
mp 67 34269 34292
intro 34293
* 6 214
+ 242 214
= 34295 34296
imp 61 34297
all 34298
+ 13212 0
= 31323 34300
ind 61
= 31327 1
+ 13213 0
= 1 34304
add0 13212
law 34306
refl 34300
law 34308
subst 34305 34300 13212 34307 34309
subst 14361 13212 34300 34310 13219
subst 34303 0 34300 34311 31331
mp 34301 34302 34312
* 189 6
= 34314 1
+ 18752 189
= 34316 1
+ 60 6
+ 69 5
+ 34319 189
= 34320 1
+ 60 5
s 34322
+ 34319 17
s 34324
= 34325 1
+ 13295 1
s 34327
+ 13296 5
s 34329
= 34330 1
+ 13295 214
+ 13296 6
= 34333 33298
refl 34332
law 34335
subst 34334 13295 242 34121 34336
= 1 34333
addS 13295 1
law 34339
subst 34338 34332 34328 34340 34336
subst 34331 34332 34296 34337 34341
= 34325 214
+ 34319 1
+ 1348 5
= 34344 34345
+ 840 1
+ 1518 5
= 34347 34348
all 34349
spec 29 59 4885
spec 34350 1 34351
spec 34346 5 34352
refl 34323
law 34354
subst 34343 34322 34327 34353 34355
subst 34326 34328 34296 34342 34356
addS 60 5
law 34358
subst 34321 34323 34296 34357 34359
= 34316 33302
subst 34361 58 60 4885 31447
subst 34317 34318 34296 34360 34362
mulS 6 1
law 34364
subst 34315 31445 34296 34363 34365
intro 34366
gen 34367
mp 34299 34313 34368
gen 34369
mp 63 34294 34370
intro 34371
* 51 214
= 34373 214
imp 56 34374
all 34375
* 51 0
= 34377 0
ind 56
mul0 51
law 34380
mp 34378 34379 34381
* 51 6
= 34383 1
+ 55 51
+ 458 51
= 34386 1
+ 55 0
s 34388
+ 458 0
s 34390
= 34391 1
s 55
= 459 214
refl 34393
law 34395
subst 34394 55 1 4885 34396
= 34391 214
add0 55
law 34399
refl 34389
law 34401
subst 34398 34388 55 34400 34402
subst 34392 34393 214 34397 34403
addS 55 0
law 34405
subst 34387 34389 214 34404 34406
mulS 51 1
law 34408
subst 34384 34385 214 34407 34409
intro 34410
gen 34411
mp 34376 34382 34412
mp 57 34372 34413
intro 34414
= 13309 1
+ 13212 1
+ 13213 5
= 34418 1
= 34418 13
refl 34417
law 34421
subst 34420 13212 0 13216 34422
subst 34419 2 1 18432 34423
mulS 1 0
law 34425
subst 34416 34417 1 34424 34426
gen 34427
mp 54 34415 34428
intro 34429
* 0 214
= 34431 0
imp 49 34432
all 34433
* 0 0
= 34435 0
ind 49
mul0 0
law 34438
mp 34436 34437 34439
* 0 6
= 34441 1
+ 48 0
+ 18435 0
= 34444 1
add0 48
law 34446
subst 34445 48 0 4885 34447
mulS 0 1
law 34449
subst 34442 34443 0 34448 34450
intro 34451
gen 34452
mp 34434 34440 34453
mp 50 34430 34454
intro 34455
= 134 25
imp 34457 30666
= 149 8
imp 34459 18504
all 34460
spec 40 17 4885
spec 34461 5 34462
spec 34458 1 34463
= 156 1
= 21597 1
spec 14 5 7013
subst 34466 13 8 34467 4885
subst 34465 42 8 34468 21635
mp 36 34464 34469
intro 34470
gen 34471
gen 34472
gen 34473
mp 47 34456 34474
intro 34475
+ 17 214
= 34477 33066
imp 34478 37
imp 38 34479
all 34480
= 13348 13346
imp 34482 125
ind 38
subst 34024 13346 1 13352 4885
subst 287 13348 1 34485 33314
intro 34486
mp 34483 34484 34487
= 33350 9
inj 25 8
law 34490
+ 133 6
= 34492 1
subst 34493 33066 9 33083 4885
= 1 34492
addS 17 1
law 34496
refl 34477
law 34498
subst 34495 34477 33350 34497 34499
subst 33353 34477 9 34494 34500
mp 34489 34491 34501
mp 36 4885 34502
intro 34503
intro 34504
gen 34505
mp 34481 34488 34506
gen 34507
gen 34508
mp 41 34476 34509
intro 34510
+ 133 18
= 34512 1
+ 274 5
= 34514 1
+ 19853 1
+ 19972 1
= 34517 26145
spec 25420 17 25421
spec 34518 1 34519
= 34514 13
spec 21633 5 21634
refl 19
law 34523
subst 34521 18 19853 34522 34524
subst 34515 34516 31 34520 34525
= 1 34514
= 31629 26144
spec 22439 5 22440
spec 34528 1 34529
subst 34527 19 20 34530 34524
subst 34513 19 31 34526 34531
gen 34532
gen 34533
gen 34534
mp 35 34511 34535
intro 34536
+ 17 13
+ 156 17
= 1 34539
spec 22439 1 22440
spec 25419 5 34541
refl 26
law 34543
subst 34540 26 34538 34542 34544
= 34512 134
refl 20
law 34547
subst 34546 8 13 19875 34548
subst 34513 34538 26 34545 34549
subst 34515 20 26 34550 34530
gen 34551
gen 34552
gen 34553
mp 30 34537 34554
intro 34555
+ 18 214
+ 17 33066
= 34557 34558
imp 21 34559
all 34560
+ 8 0
+ 5 13346
= 34562 34563
ind 21
+ 18 0
= 34566 1
= 18 25
= 1 13348
refl 13346
law 34570
subst 34569 13346 1 13352 34571
subst 34568 1 13346 34572 31531
add0 8
law 34574
subst 34567 8 34563 34573 34575
mp 34564 34565 34576
+ 274 6
= 34578 1
s 19
s 34514
= 34581 1
s 20
s 34512
= 34584 1
+ 17 9
+ 133 31586
= 34587 134
refl 34586
law 34589
subst 34588 9 33066 33086 34590
= 1 34587
addS 17 8
law 34593
subst 34592 34586 34583 34594 34590
subst 34585 34586 34558 34591 34595
= 34581 214
refl 34580
law 34598
subst 34597 19 20 4885 34599
subst 34582 34583 34558 34596 34600
addS 18 1
law 34602
subst 34579 34580 34558 34601 34603
intro 34604
gen 34605
mp 34561 34577 34606
gen 34607
gen 34608
mp 24 34556 34609
intro 34610
= 33066 27912
imp 14 34612
all 34613
= 13346 2
ind 14
= 1 19909
refl 2
law 34618
subst 34617 2 1 18432 34619
subst 34022 1 2 34620 13352
mp 34615 34616 34621
s 13
= 1 27915
spec 11 1 4885
spec 10 5 34625
subst 34624 27912 34623 34626 27960
= 31586 214
refl 9
law 34629
subst 34628 8 13 4885 34630
subst 33079 34623 27912 34627 34631
subst 33310 9 27912 34632 33083
intro 34633
gen 34634
mp 34614 34622 34635
gen 34636
mp 16 34611 34637
intro 34638
+ 6 214
s 33066
= 34640 34641
imp 10 34642
all 34643
+ 214 0
= 34645 13347
ind 10
+ 6 0
= 34648 1
subst 33252 1 13346 34572 33274
add0 214
law 34651
subst 34649 214 13347 34650 34652
mp 34646 34647 34653
+ 189 6
= 34655 1
s 7
s 27918
= 34658 1
s 9
s 31586
= 34661 214
refl 34660
law 34663
subst 34662 9 33066 33086 34664
= 34658 214
refl 34657
law 34667
subst 34666 7 9 4885 34668
subst 34659 34660 34641 34665 34669
addS 6 1
law 34671
subst 34656 34657 34641 34670 34672
intro 34673
gen 34674
mp 34644 34654 34675
gen 34676
mp 12 34639 34677
intro 34678
+ 0 214
= 34680 214
imp 3 34681
all 34682
+ 0 0
= 34684 0
ind 3
add0 0
law 34687
mp 34685 34686 34688
+ 0 6
= 34690 1
s 2
s 19909
= 34693 214
refl 34692
law 34695
subst 34694 2 1 4885 34696
addS 0 1
law 34698
subst 34691 34692 214 34697 34699
intro 34700
gen 34701
mp 34683 34689 34702
mp 4 34679 34703"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
