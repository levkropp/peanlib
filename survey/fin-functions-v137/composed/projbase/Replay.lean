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
= 38 9
imp 1464 12
all 1465
imp 1466 12
= 114 18
imp 1468 12
all 1469
imp 1470 12
= 188 237
imp 1472 12
all 1473
imp 1474 12
* 36 236
s 1476
= 760 1477
imp 1478 12
all 1479
imp 1480 12
* 2 1477
+ 1482 315
= 9 1483
imp 1484 12
all 1485
imp 1486 12
imp 1487 12
imp 1481 1488
imp 1489 12
s 781
+ 1491 2
= 1492 88
imp 1493 12
all 1494
imp 1495 12
+ 93 781
= 0 1497
imp 1498 12
all 1499
imp 1500 12
imp 1501 12
imp 1496 1502
imp 1503 12
imp 1504 12
imp 1490 1505
imp 1506 12
imp 1507 12
all 1508
imp 1509 12
imp 1510 12
all 1511
imp 1512 12
imp 1513 12
all 1514
imp 1515 12
= 8 278
imp 1517 12
all 1518
imp 1519 12
* 1 275
s 1521
+ 1522 2
= 1523 65
imp 1524 12
all 1525
imp 1526 12
+ 70 1521
= 25 1528
imp 1529 12
all 1530
imp 1531 12
imp 1532 12
imp 1527 1533
imp 1534 12
imp 34 1535
imp 1520 1536
all 1537
all 1538
+ 25 36
s 1540
+ 1541 2
* 500 1
s 1543
= 1542 1544
imp 1545 12
all 1546
imp 1547 12
* 2 1544
+ 1549 1540
= 0 1550
imp 1551 12
all 1552
imp 1553 12
imp 1554 12
imp 1548 1555
imp 1556 12
imp 1557 12
imp 1539 1558
imp 1559 12
imp 1560 12
imp 53 1561
imp 1562 12
imp 1563 12
all 1564
imp 1565 12
imp 1566 12
all 1567
imp 1568 12
imp 118 248
imp 1570 12
imp 1571 12
imp 1569 1572
imp 1573 12
imp 1516 1574
imp 1475 1575
imp 1471 1576
imp 1467 1577
imp 1251 1578
all 1579
all 1580
all 1581
all 1582
all 1583
all 1584
all 1585
all 1586
all 1587
all 1588
imp 1463 1589"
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
= 25 18
imp 93 83
all 94
imp 95 83
all 96
all 97
= 8 6
imp 99 83
all 100
imp 101 83
all 102
= 5 1
= 25 5
imp 105 83
all 106
imp 107 83
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 83
all 115
imp 116 83
= 113 5
imp 118 83
all 119
imp 120 83
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 83
all 130
imp 131 83
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 83
all 137
imp 138 83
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
imp 149 83
all 150
imp 151 83
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 83
all 161
imp 162 83
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 83
all 171
imp 172 83
imp 108 173
all 174
all 175
= 7 5
imp 177 83
all 178
imp 179 83
imp 180 83
all 181
= 169 5
imp 183 83
all 184
imp 185 83
imp 104 83
imp 186 187
all 188
all 189
= 1 0
imp 191 83
s 1
= 5 193
imp 194 83
all 195
imp 196 83
imp 192 197
all 198
imp 108 83
= 8 17
imp 201 83
all 202
imp 203 83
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
+ 127 112
s 216
+ 217 1
= 218 18
imp 219 83
all 220
imp 221 83
* 216 216
+ 223 127
s 224
+ 225 1
* 18 18
+ 227 17
= 226 228
imp 229 83
all 230
imp 231 83
imp 222 232
all 233
all 234
all 235
all 236
+ 112 17
* 238 238
+ 239 112
* 8 8
+ 241 5
= 240 242
= 238 8
imp 243 244
all 245
all 246
all 247
all 248
= 112 5
= 17 1
imp 251 83
imp 250 252
imp 253 83
imp 243 254
all 255
all 256
all 257
all 258
+ 51 1
= 260 5
imp 261 83
all 262
imp 263 83
imp 264 197
all 265
= 260 6
imp 267 83
all 268
imp 269 83
all 270
s 112
= 7 272
imp 273 83
all 274
imp 275 83
* 272 1
+ 277 5
= 278 17
imp 279 83
all 280
imp 281 83
imp 282 83
imp 276 283
imp 284 83
imp 285 83
all 286
imp 287 83
all 288
all 289
* 168 112
s 291
= 7 292
imp 293 83
all 294
imp 295 83
* 292 1
+ 297 5
= 298 127
imp 299 83
all 300
imp 301 83
imp 302 83
imp 296 303
imp 304 83
* 1 292
+ 306 5
= 127 307
imp 308 83
all 309
imp 310 83
imp 311 83
imp 296 312
imp 313 83
imp 305 314
all 315
all 316
all 317
all 318
imp 314 83
all 320
imp 321 83
all 322
all 323
all 324
= 7 17
imp 326 83
all 327
imp 328 83
imp 200 329
all 330
all 331
s 127
+ 333 1
v n5
s 335
= 334 336
imp 337 83
all 338
imp 339 83
* 333 5
+ 341 112
= 342 335
* 333 1
+ 344 17
= 345 335
imp 346 204
imp 343 347
imp 340 348
all 349
all 350
all 351
all 352
all 353
all 354
= 169 272
imp 356 83
all 357
imp 358 83
+ 277 17
= 360 127
imp 361 83
all 362
imp 363 83
imp 364 83
imp 359 365
imp 366 83
= 278 127
imp 368 83
all 369
imp 370 83
imp 371 83
imp 276 372
imp 373 83
imp 374 104
imp 367 375
all 376
all 377
all 378
all 379
imp 314 305
all 381
all 382
all 383
all 384
* 272 127
s 386
= 169 387
imp 388 83
all 389
imp 390 83
* 1 387
+ 392 17
= 335 393
imp 394 83
all 395
imp 396 83
imp 397 83
imp 391 398
imp 399 83
= 7 387
imp 401 83
all 402
imp 403 83
+ 392 5
= 335 405
imp 406 83
all 407
imp 408 83
imp 409 83
imp 404 410
imp 411 83
imp 412 104
imp 400 413
all 414
all 415
all 416
all 417
all 418
s 51
+ 420 1
* 51 5
s 422
= 421 423
imp 424 83
all 425
imp 426 83
* 1 423
+ 428 51
= 17 429
imp 430 83
all 431
imp 432 83
imp 433 83
imp 427 434
imp 435 83
v n6
s 437
= 169 438
imp 439 83
all 440
imp 441 83
v n7
* 5 443
s 444
+ 445 1
s 168
* 447 112
s 448
= 446 449
imp 450 83
all 451
imp 452 83
* 1 449
+ 454 444
= 127 455
imp 456 83
all 457
imp 458 83
imp 459 83
imp 453 460
imp 461 83
imp 314 462
imp 442 463
all 464
all 465
+ 272 1
s 333
* 468 5
s 469
= 467 470
imp 471 83
all 472
imp 473 83
* 1 470
+ 475 112
= 17 476
imp 477 83
all 478
imp 479 83
imp 480 83
imp 474 481
imp 482 83
imp 483 83
imp 466 484
imp 485 83
imp 486 83
imp 436 487
imp 488 83
imp 489 83
all 490
imp 491 83
imp 492 83
all 493
imp 494 83
= 169 443
imp 496 83
all 497
imp 498 83
v n8
* 5 500
s 501
+ 502 1
= 503 449
imp 504 83
all 505
imp 506 83
+ 454 501
= 127 508
imp 509 83
all 510
imp 511 83
imp 512 83
imp 507 513
imp 514 83
imp 314 515
imp 499 516
all 517
all 518
* 336 5
s 520
= 467 521
imp 522 83
all 523
imp 524 83
* 1 521
+ 526 112
= 17 527
imp 528 83
all 529
imp 530 83
imp 531 83
imp 525 532
imp 533 83
imp 534 83
imp 519 535
imp 536 83
imp 537 83
imp 436 538
imp 539 83
imp 540 83
all 541
imp 542 83
imp 543 83
all 544
imp 545 83
* 1 112
= 5 547
imp 548 83
imp 546 549
imp 550 83
imp 551 83
all 552
imp 553 83
imp 495 554
all 555
all 556
all 557
= 169 0
imp 559 83
all 560
imp 561 83
* 5 437
s 563
+ 564 1
= 565 449
imp 566 83
all 567
imp 568 83
+ 454 563
= 127 570
imp 571 83
all 572
imp 573 83
imp 574 83
imp 569 575
imp 576 83
imp 314 577
imp 562 578
all 579
all 580
= 467 423
imp 582 83
all 583
imp 584 83
+ 428 112
= 17 586
imp 587 83
all 588
imp 589 83
imp 590 83
imp 585 591
imp 592 83
imp 593 83
imp 581 594
imp 595 83
imp 596 83
imp 436 597
imp 598 83
imp 599 83
all 600
imp 601 83
imp 602 83
all 603
imp 604 83
= 1 51
imp 605 606
all 607
all 608
= 260 17
imp 610 83
all 611
imp 612 83
= 260 69
imp 614 83
all 615
imp 616 83
imp 264 617
imp 613 618
all 619
all 620
= 169 437
imp 622 83
all 623
imp 624 83
imp 625 463
all 626
all 627
s 341
= 467 629
imp 630 83
all 631
imp 632 83
* 1 629
+ 634 112
= 17 635
imp 636 83
all 637
imp 638 83
imp 639 83
imp 633 640
imp 641 83
imp 642 83
imp 628 643
imp 644 83
imp 645 83
imp 436 646
imp 647 83
imp 648 83
all 649
imp 650 83
imp 651 83
all 652
imp 653 83
imp 654 264
all 655
all 656
imp 264 657
all 658
= 17 242
v n10
s 661
= 169 662
imp 663 83
all 664
imp 665 83
= 169 500
imp 667 83
all 668
imp 669 83
v n17
* 5 671
s 672
+ 673 1
= 674 449
imp 675 83
all 676
imp 677 83
+ 454 672
= 127 679
imp 680 83
all 681
imp 682 83
imp 683 83
imp 678 684
imp 685 83
imp 314 686
imp 670 687
all 688
all 689
* 438 5
s 691
= 334 692
imp 693 83
all 694
imp 695 83
* 1 692
+ 697 127
= 17 698
imp 699 83
all 700
imp 701 83
imp 702 83
imp 696 703
imp 704 83
imp 705 83
imp 690 706
imp 707 83
imp 708 83
imp 436 709
imp 710 83
imp 711 83
all 712
imp 713 83
imp 714 83
all 715
imp 716 83
imp 613 261
= 25 51
imp 719 83
all 720
imp 721 83
imp 722 191
imp 723 83
imp 718 724
imp 725 83
+ 51 0
* 727 727
+ 728 51
+ 0 729
* 730 730
+ 731 0
+ 112 732
* 733 733
+ 734 112
+ 51 735
* 736 736
+ 737 51
+ 1 738
* 739 739
+ 740 1
= 17 741
imp 742 83
imp 726 743
imp 744 83
imp 745 83
imp 717 746
imp 747 83
imp 748 83
all 749
imp 750 83
imp 751 83
all 752
imp 753 83
imp 314 754
imp 666 755
all 756
all 757
imp 758 83
imp 660 759
imp 760 83
imp 761 83
all 762
imp 763 83
imp 764 83
all 765
imp 766 83
* 51 17
s 768
= 7 769
imp 770 83
all 771
imp 772 83
* 1 769
+ 774 5
= 112 775
imp 776 83
all 777
imp 778 83
imp 779 83
imp 773 780
imp 781 83
= 467 500
imp 783 83
all 784
imp 785 83
* 272 335
s 787
= 169 788
imp 789 83
all 790
imp 791 83
* 1 788
+ 793 17
= 437 794
imp 795 83
all 796
imp 797 83
imp 798 83
imp 792 799
imp 800 83
s 272
* 802 335
s 803
= 7 804
imp 805 83
all 806
imp 807 83
* 1 804
+ 809 5
= 437 810
imp 811 83
all 812
imp 813 83
imp 814 83
imp 808 815
imp 816 83
= 335 240
= 127 242
v n15
s 820
= 169 821
imp 822 83
all 823
imp 824 83
v n9
s 826
= 421 827
imp 828 83
all 829
imp 830 83
= 59 662
imp 832 83
all 833
imp 834 83
imp 606 83
= 1 827
imp 836 837
imp 835 838
all 839
imp 840 83
imp 831 841
imp 842 83
* 827 1
= 844 820
imp 845 83
all 846
imp 847 83
= 844 17
imp 849 83
all 850
imp 851 83
imp 852 83
imp 848 853
imp 854 83
imp 855 83
imp 843 856
imp 857 83
v n21
s 859
v n12
* 860 861
v n14
= 862 863
v n11
+ 500 443
* 866 866
+ 867 500
+ 826 868
* 869 869
+ 870 826
+ 661 871
* 872 872
+ 873 661
+ 865 874
* 875 875
+ 876 865
+ 861 877
* 878 878
+ 879 861
s 880
+ 881 1
v n18
* 821 883
s 884
= 882 885
imp 886 83
all 887
imp 888 83
v n19
* 1 885
+ 891 880
= 890 892
imp 893 83
all 894
imp 895 83
imp 896 83
imp 889 897
imp 898 83
+ 112 228
* 900 900
+ 901 112
+ 127 902
* 903 903
+ 904 127
+ 335 905
* 906 906
+ 907 335
+ 437 908
* 909 909
+ 910 437
s 911
+ 912 1
v n13
s 914
* 915 883
s 916
= 913 917
imp 918 83
all 919
imp 920 83
* 1 917
+ 922 911
= 890 923
imp 924 83
all 925
imp 926 83
imp 927 83
imp 921 928
imp 929 83
* 865 127
* 661 335
+ 826 17
+ 500 112
+ 443 1
+ 437 5
+ 935 936
* 937 937
+ 938 935
+ 934 939
* 940 940
+ 941 934
+ 933 942
* 943 943
+ 944 933
+ 932 945
* 946 946
+ 947 932
+ 931 948
* 949 949
+ 950 931
= 914 951
imp 952 83
imp 930 953
imp 954 83
imp 955 83
imp 899 956
imp 957 83
imp 958 83
imp 864 959
imp 960 83
imp 961 83
all 962
imp 963 83
imp 964 83
all 965
imp 966 83
imp 967 83
all 968
imp 969 83
imp 970 83
all 971
imp 972 83
imp 973 83
all 974
imp 975 83
imp 976 83
all 977
imp 978 83
imp 979 83
all 980
imp 981 83
imp 982 83
all 983
imp 984 83
imp 985 83
all 986
imp 987 83
imp 988 83
all 989
imp 990 83
imp 991 83
all 992
imp 993 83
imp 994 83
all 995
imp 996 83
imp 997 83
all 998
imp 999 83
imp 858 1000
imp 858 83
* 168 335
s 1003
= 7 1004
imp 1005 83
all 1006
imp 1007 83
* 1 1004
+ 1009 5
= 437 1010
imp 1011 83
all 1012
imp 1013 83
imp 1014 83
imp 1008 1015
imp 1016 83
+ 17 242
* 1018 1018
+ 1019 17
+ 112 1020
* 1021 1021
+ 1022 112
+ 127 1023
* 1024 1024
+ 1025 127
+ 335 1026
* 1027 1027
+ 1028 335
= 437 1029
imp 1030 83
all 1031
imp 1032 83
imp 1033 83
all 1034
imp 1035 83
imp 1036 83
all 1037
imp 1038 83
imp 1039 83
all 1040
imp 1041 83
imp 1042 83
all 1043
imp 1044 83
imp 1045 83
all 1046
imp 1047 83
imp 1048 83
imp 1017 1049
imp 1050 83
imp 1002 1051
imp 1052 83
imp 1001 1053
imp 1054 83
imp 314 1055
imp 825 1056
all 1057
all 1058
imp 1059 83
imp 819 1060
imp 1061 83
imp 1062 83
imp 818 1063
imp 1064 83
imp 1065 83
all 1066
imp 1067 83
imp 1068 83
all 1069
imp 1070 83
imp 1071 83
all 1072
imp 1073 83
imp 1074 83
all 1075
imp 1076 83
imp 817 1077
imp 801 1078
imp 786 1079
all 1080
all 1081
all 1082
* 336 17
s 1084
= 334 1085
imp 1086 83
all 1087
imp 1088 83
* 1 1085
+ 1090 127
= 112 1091
imp 1092 83
all 1093
imp 1094 83
imp 1095 83
imp 1089 1096
imp 1097 83
= 335 242
imp 314 1048
imp 666 1100
all 1101
all 1102
imp 1103 83
imp 1099 1104
imp 1105 83
imp 1106 83
all 1107
imp 1108 83
imp 1109 83
all 1110
imp 1111 83
imp 1112 83
imp 1098 1113
imp 1114 83
imp 1115 83
imp 1083 1116
imp 1117 83
imp 1118 83
imp 782 1119
imp 1120 83
imp 1121 83
imp 767 1122
imp 1123 83
imp 1124 83
all 1125
imp 1126 83
imp 1127 83
all 1128
imp 1129 83
imp 1130 83
all 1131
imp 1132 83
imp 1133 83
all 1134
imp 1135 83
all 1136
all 1137
all 1138
s 861
= 169 1140
imp 1141 83
all 1142
imp 1143 83
* 5 890
s 1145
+ 1146 1
= 1147 449
imp 1148 83
all 1149
imp 1150 83
+ 454 1145
= 127 1152
imp 1153 83
all 1154
imp 1155 83
imp 1156 83
imp 1151 1157
imp 1158 83
imp 314 1159
imp 670 1160
all 1161
all 1162
imp 1163 706
imp 1164 83
imp 1165 83
imp 436 1166
imp 1167 83
imp 1168 83
all 1169
imp 1170 83
imp 1171 83
all 1172
imp 1173 83
imp 1174 746
imp 1175 83
imp 1176 83
all 1177
imp 1178 83
imp 1179 83
all 1180
imp 1181 83
imp 314 1182
imp 1144 1183
all 1184
all 1185
imp 1186 83
imp 1099 1187
imp 1188 83
imp 1189 83
all 1190
imp 1191 83
imp 1192 83
all 1193
imp 1194 83
* 51 335
s 1196
= 334 1197
imp 1198 83
all 1199
imp 1200 83
* 1 1197
+ 1202 127
= 437 1203
imp 1204 83
all 1205
imp 1206 83
imp 1207 83
imp 1201 1208
imp 1209 83
= 467 661
imp 1211 83
all 1212
imp 1213 83
* 272 500
s 1215
= 169 1216
imp 1217 83
all 1218
imp 1219 83
* 1 1216
+ 1221 17
= 826 1222
imp 1223 83
all 1224
imp 1225 83
imp 1226 83
imp 1220 1227
imp 1228 83
* 802 500
s 1230
= 7 1231
imp 1232 83
all 1233
imp 1234 83
* 1 1231
+ 1236 5
= 826 1237
imp 1238 83
all 1239
imp 1240 83
imp 1241 83
imp 1235 1242
imp 1243 83
s 671
= 169 1245
imp 1246 83
all 1247
imp 1248 83
= 844 671
imp 1250 83
all 1251
imp 1252 83
imp 1253 853
imp 1254 83
imp 1255 83
imp 843 1256
imp 1257 83
imp 1258 1000
imp 1258 83
imp 1260 1051
imp 1261 83
imp 1259 1262
imp 1263 83
imp 314 1264
imp 1249 1265
all 1266
all 1267
imp 1268 83
imp 819 1269
imp 1270 83
imp 1271 83
imp 818 1272
imp 1273 83
imp 1274 83
all 1275
imp 1276 83
imp 1277 83
all 1278
imp 1279 83
imp 1280 83
all 1281
imp 1282 83
imp 1283 83
all 1284
imp 1285 83
imp 1244 1286
imp 1229 1287
imp 1214 1288
all 1289
all 1290
all 1291
s 443
* 1293 335
s 1294
= 467 1295
imp 1296 83
all 1297
imp 1298 83
* 1 1295
+ 1300 112
= 437 1301
imp 1302 83
all 1303
imp 1304 83
imp 1305 83
imp 1299 1306
imp 1307 83
imp 1144 1100
all 1309
all 1310
imp 1311 83
imp 819 1312
imp 1313 83
imp 1314 83
all 1315
imp 1316 83
imp 1317 83
all 1318
imp 1319 83
imp 1320 83
imp 1308 1321
imp 1322 83
imp 1323 83
imp 1292 1324
imp 1325 83
imp 1326 83
imp 1210 1327
imp 1328 83
imp 1329 83
imp 1195 1330
imp 1331 83
= 169 1293
imp 1333 83
all 1334
imp 1335 83
s 500
= 7 1337
imp 1338 83
all 1339
imp 1340 83
s 228
+ 1342 1
* 662 914
s 1344
= 1343 1345
imp 1346 83
all 1347
imp 1348 83
* 1 1345
+ 1350 228
= 863 1351
imp 1352 83
all 1353
imp 1354 83
imp 1355 83
imp 1349 1356
imp 1357 83
+ 335 224
* 1359 1359
+ 1360 335
+ 437 1361
* 1362 1362
+ 1363 437
+ 443 1364
* 1365 1365
+ 1366 443
+ 500 1367
* 1368 1368
+ 1369 500
s 1370
+ 1371 1
* 827 5
s 1373
= 1372 1374
imp 1375 83
all 1376
imp 1377 83
* 1 1374
+ 1379 1370
= 17 1380
imp 1381 83
all 1382
imp 1383 83
imp 1384 83
imp 1378 1385
imp 1386 83
imp 1387 83
imp 1358 1388
imp 1389 83
imp 1390 83
all 1391
imp 1392 83
imp 1393 83
all 1394
imp 1395 83
imp 1396 83
all 1397
imp 1398 83
imp 1399 83
all 1400
imp 1401 83
imp 1402 83
all 1403
imp 1404 83
imp 1405 83
all 1406
imp 1407 83
imp 1408 83
all 1409
imp 1410 83
imp 1411 83
all 1412
imp 1413 83
imp 1341 1414
imp 1336 1415
imp 1332 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
all 1425
v n16
s 1427
* 1428 671
s 1429
= 1343 1430
imp 1431 83
all 1432
imp 1433 83
* 1 1430
+ 1435 228
= 883 1436
imp 1437 83
all 1438
imp 1439 83
imp 1440 83
imp 1434 1441
imp 1442 83
+ 661 826
* 1444 1444
+ 1445 661
+ 865 1446
* 1447 1447
+ 1448 865
+ 861 1449
* 1450 1450
+ 1451 861
+ 914 1452
* 1453 1453
+ 1454 914
+ 863 1455
* 1456 1456
+ 1457 863
s 1458
+ 1459 1
* 821 5
s 1461
= 1460 1462
imp 1463 83
all 1464
imp 1465 83
* 1 1462
+ 1467 1458
= 17 1468
imp 1469 83
all 1470
imp 1471 83
imp 1472 83
imp 1466 1473
imp 1474 83
imp 1475 83
imp 1443 1476
imp 1477 83
imp 1478 83
all 1479
imp 1480 83
imp 1481 83
all 1482
imp 1483 83
= 1372 1462
imp 1485 83
all 1486
imp 1487 83
+ 1467 1370
= 17 1489
imp 1490 83
all 1491
imp 1492 83
imp 1493 83
imp 1488 1494
imp 1495 83
imp 1496 83
imp 1443 1497
imp 1498 83
imp 1499 83
all 1500
imp 1501 83
imp 1502 83
all 1503
imp 1504 83
= 865 335
= 661 127
= 826 112
= 500 17
= 443 5
= 437 1
imp 1511 83
imp 1510 1512
imp 1513 83
imp 1514 83
imp 1509 1515
imp 1516 83
imp 1517 83
imp 1508 1518
imp 1519 83
imp 1520 83
imp 1507 1521
imp 1522 83
imp 1523 83
imp 1506 1524
imp 1525 83
imp 1505 1526
imp 1484 1527
all 1528
all 1529
all 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
all 1540
all 1541
all 1542
all 1543
= 169 1337
imp 1545 83
all 1546
imp 1547 83
* 51 443
s 1549
= 1343 1550
imp 1551 83
all 1552
imp 1553 83
* 1 1550
+ 1555 228
= 500 1556
imp 1557 83
all 1558
imp 1559 83
imp 1560 83
imp 1554 1561
imp 1562 83
imp 1563 643
imp 1564 83
imp 1565 83
all 1566
imp 1567 83
imp 1568 83
all 1569
imp 1570 83
* 5 820
s 1572
+ 1573 1
= 1574 449
imp 1575 83
all 1576
imp 1577 83
+ 454 1572
= 127 1579
imp 1580 83
all 1581
imp 1582 83
imp 1583 83
imp 1578 1584
imp 1585 83
imp 314 1586
imp 670 1587
all 1588
all 1589
imp 1590 706
imp 1591 83
imp 1592 83
imp 436 1593
imp 1594 83
imp 1595 83
all 1596
imp 1597 83
imp 1598 83
all 1599
imp 1600 83
imp 1601 746
imp 1602 83
imp 1603 83
all 1604
imp 1605 83
imp 1606 83
all 1607
imp 1608 83
imp 1571 1609
imp 1548 1610
imp 1332 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
all 1620
= 437 242
= 169 915
imp 1623 83
all 1624
imp 1625 83
v n20
* 5 1627
s 1628
+ 1629 1
= 1630 449
imp 1631 83
all 1632
imp 1633 83
+ 454 1628
= 127 1635
imp 1636 83
all 1637
imp 1638 83
imp 1639 83
imp 1634 1640
imp 1641 83
imp 314 1642
imp 670 1643
all 1644
all 1645
imp 1646 706
imp 1647 83
imp 1648 83
imp 436 1649
imp 1650 83
imp 1651 83
all 1652
imp 1653 83
imp 1654 83
all 1655
imp 1656 83
imp 1657 746
imp 1658 83
imp 1659 83
all 1660
imp 1661 83
imp 1662 83
all 1663
imp 1664 83
imp 314 1665
imp 1626 1666
all 1667
all 1668
imp 1669 83
imp 1622 1670
imp 1671 83
imp 1672 83
all 1673
imp 1674 83
imp 1675 83
all 1676
imp 1677 83
+ 336 1
* 51 437
s 1680
= 1679 1681
imp 1682 83
all 1683
imp 1684 83
* 1 1681
+ 1686 335
= 443 1687
imp 1688 83
all 1689
imp 1690 83
imp 1691 83
imp 1685 1692
imp 1693 83
= 467 865
imp 1695 83
all 1696
imp 1697 83
* 272 826
s 1699
= 169 1700
imp 1701 83
all 1702
imp 1703 83
* 1 1700
+ 1705 17
= 661 1706
imp 1707 83
all 1708
imp 1709 83
imp 1710 83
imp 1704 1711
imp 1712 83
* 802 826
s 1714
= 7 1715
imp 1716 83
all 1717
imp 1718 83
* 1 1715
+ 1720 5
= 661 1721
imp 1722 83
all 1723
imp 1724 83
imp 1725 83
imp 1719 1726
imp 1727 83
s 883
= 169 1729
imp 1730 83
all 1731
imp 1732 83
= 844 883
imp 1734 83
all 1735
imp 1736 83
imp 1737 853
imp 1738 83
imp 1739 83
imp 843 1740
imp 1741 83
imp 1742 1000
imp 1742 83
imp 1744 1051
imp 1745 83
imp 1743 1746
imp 1747 83
imp 314 1748
imp 1733 1749
all 1750
all 1751
imp 1752 83
imp 819 1753
imp 1754 83
imp 1755 83
imp 818 1756
imp 1757 83
imp 1758 83
all 1759
imp 1760 83
imp 1761 83
all 1762
imp 1763 83
imp 1764 83
all 1765
imp 1766 83
imp 1767 83
all 1768
imp 1769 83
imp 1728 1770
imp 1713 1771
imp 1698 1772
all 1773
all 1774
all 1775
* 1337 437
s 1777
= 334 1778
imp 1779 83
all 1780
imp 1781 83
* 1 1778
+ 1783 127
= 443 1784
imp 1785 83
all 1786
imp 1787 83
imp 1788 83
imp 1782 1789
imp 1790 83
imp 1626 1100
all 1792
all 1793
imp 1794 83
imp 1099 1795
imp 1796 83
imp 1797 83
all 1798
imp 1799 83
imp 1800 83
all 1801
imp 1802 83
imp 1803 83
imp 1791 1804
imp 1805 83
imp 1806 83
imp 1776 1807
imp 1808 83
imp 1809 83
imp 1694 1810
imp 1811 83
imp 1812 83
imp 1678 1813
imp 1814 83
= 169 827
imp 1816 83
all 1817
imp 1818 83
s 336
* 1820 500
s 1821
= 1343 1822
imp 1823 83
all 1824
imp 1825 83
* 1 1822
+ 1827 228
= 826 1828
imp 1829 83
all 1830
imp 1831 83
imp 1832 83
imp 1826 1833
imp 1834 83
imp 1835 643
imp 1836 83
imp 1837 83
all 1838
imp 1839 83
imp 1840 83
all 1841
imp 1842 83
= 421 272
imp 1844 83
all 1845
imp 1846 83
= 59 333
imp 1848 83
all 1849
imp 1850 83
= 1 272
imp 836 1852
imp 1851 1853
all 1854
imp 1855 83
imp 1847 1856
imp 1857 83
= 277 826
imp 1859 83
all 1860
imp 1861 83
= 277 17
imp 1863 83
all 1864
imp 1865 83
imp 1866 83
imp 1862 1867
imp 1868 83
imp 1869 83
imp 1858 1870
imp 1871 83
* 821 861
= 1873 863
* 1729 859
s 1875
= 1343 1876
imp 1877 83
all 1878
imp 1879 83
v n22
* 1 1876
+ 1882 228
= 1881 1883
imp 1884 83
all 1885
imp 1886 83
imp 1887 83
imp 1880 1888
imp 1889 83
* 1245 5
s 1891
= 1460 1892
imp 1893 83
all 1894
imp 1895 83
* 1 1892
+ 1897 1458
= 17 1898
imp 1899 83
all 1900
imp 1901 83
imp 1902 83
imp 1896 1903
imp 1904 83
imp 1905 83
imp 1890 1906
imp 1907 83
imp 1908 83
all 1909
imp 1910 83
imp 1911 83
all 1912
imp 1913 83
imp 1890 1497
imp 1915 83
imp 1916 83
all 1917
imp 1918 83
imp 1919 83
all 1920
imp 1921 83
imp 1922 953
imp 1923 83
imp 1924 83
imp 1914 1925
imp 1926 83
imp 1927 83
imp 1874 1928
imp 1929 83
imp 1930 83
all 1931
imp 1932 83
imp 1933 83
all 1934
imp 1935 83
imp 1936 83
all 1937
imp 1938 83
imp 1939 83
all 1940
imp 1941 83
imp 1942 83
all 1943
imp 1944 83
imp 1945 83
all 1946
imp 1947 83
imp 1948 83
all 1949
imp 1950 83
imp 1951 83
all 1952
imp 1953 83
imp 1954 83
all 1955
imp 1956 83
imp 1957 83
all 1958
imp 1959 83
imp 1960 83
all 1961
imp 1962 83
imp 1963 83
all 1964
imp 1965 83
imp 1966 83
all 1967
imp 1968 83
imp 1872 1969
imp 1872 83
* 336 500
s 1972
= 1343 1973
imp 1974 83
all 1975
imp 1976 83
* 1 1973
+ 1978 228
= 826 1979
imp 1980 83
all 1981
imp 1982 83
imp 1983 83
imp 1977 1984
imp 1985 83
imp 1986 643
imp 1987 83
imp 1988 83
all 1989
imp 1990 83
imp 1991 83
all 1992
imp 1993 83
imp 1994 1049
imp 1995 83
imp 1971 1996
imp 1997 83
imp 1970 1998
imp 1999 83
imp 1843 2000
imp 1819 2001
imp 786 2002
imp 1815 2003
all 2004
all 2005
all 2006
all 2007
all 2008
all 2009
all 2010
all 2011
all 2012
all 2013
imp 2014 83
imp 1621 2015
imp 2016 83
imp 2017 83
imp 1544 2018
imp 2019 83
imp 2020 83
imp 1426 2021
imp 2022 83
imp 2023 83
imp 1139 2024
imp 2025 83
imp 2026 1612
all 2027
all 2028
all 2029
all 2030
all 2031
all 2032
all 2033
all 2034
all 2035
= 260 112
imp 2037 83
all 2038
imp 2039 83
imp 654 121
imp 613 2041
imp 2040 2042
all 2043
all 2044
all 2045
= 421 127
imp 2047 83
all 2048
imp 2049 83
= 334 521
imp 2051 83
all 2052
imp 2053 83
+ 526 127
= 17 2055
imp 2056 83
all 2057
imp 2058 83
imp 2059 83
imp 2054 2060
imp 2061 83
imp 2062 83
imp 519 2063
imp 2064 83
imp 2065 83
imp 436 2066
imp 2067 83
imp 2068 83
all 2069
imp 2070 83
imp 2071 83
all 2072
imp 2073 83
* 420 5
= 25 2075
imp 2076 83
all 2077
imp 2078 83
imp 2079 83
imp 204 2080
imp 2081 83
imp 2082 83
imp 264 2083
imp 2084 83
imp 726 2085
imp 2074 2086
imp 2040 2087
imp 2050 2088
all 2089
all 2090
all 2091
all 2092
= 421 661
imp 2094 83
all 2095
imp 2096 83
= 467 827
imp 2098 83
all 2099
imp 2100 83
* 51 826
s 2102
= 1343 2103
imp 2104 83
all 2105
imp 2106 83
* 1 2103
+ 2108 228
= 661 2109
imp 2110 83
all 2111
imp 2112 83
imp 2113 83
imp 2107 2114
imp 2115 83
s 1361
+ 2117 1
= 2118 692
imp 2119 83
all 2120
imp 2121 83
+ 697 1361
= 17 2123
imp 2124 83
all 2125
imp 2126 83
imp 2127 83
imp 2122 2128
imp 2129 83
imp 2130 83
imp 2116 2131
imp 2132 83
imp 2133 83
all 2134
imp 2135 83
imp 2136 83
all 2137
imp 2138 83
imp 2139 83
all 2140
imp 2141 83
* 5 863
s 2143
+ 2144 1
= 2145 449
imp 2146 83
all 2147
imp 2148 83
+ 454 2143
= 127 2150
imp 2151 83
all 2152
imp 2153 83
imp 2154 83
imp 2149 2155
imp 2156 83
imp 314 2157
imp 499 2158
all 2159
all 2160
+ 127 51
s 2162
+ 2163 1
= 2164 521
imp 2165 83
all 2166
imp 2167 83
+ 526 2162
= 17 2169
imp 2170 83
all 2171
imp 2172 83
imp 2173 83
imp 2168 2174
imp 2175 83
imp 2176 83
imp 2161 2177
imp 2178 83
imp 2179 83
imp 436 2180
imp 2181 83
imp 2182 83
all 2183
imp 2184 83
imp 2185 83
all 2186
imp 2187 83
imp 613 836
imp 2189 83
imp 2190 83
imp 2188 2191
imp 2192 83
imp 2142 2193
imp 2101 2194
imp 2040 2195
imp 2097 2196
imp 1815 2197
imp 2026 2198
all 2199
all 2200
all 2201
all 2202
all 2203
all 2204
all 2205
all 2206
all 2207
all 2208
= 443 242
s 863
= 169 2211
imp 2212 83
all 2213
imp 2214 83
* 5 859
s 2216
+ 2217 1
= 2218 449
imp 2219 83
all 2220
imp 2221 83
+ 454 2216
= 127 2223
imp 2224 83
all 2225
imp 2226 83
imp 2227 83
imp 2222 2228
imp 2229 83
imp 314 2230
imp 670 2231
all 2232
all 2233
imp 2234 706
imp 2235 83
imp 2236 83
imp 436 2237
imp 2238 83
imp 2239 83
all 2240
imp 2241 83
imp 2242 83
all 2243
imp 2244 83
imp 2245 746
imp 2246 83
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
imp 314 2253
imp 2215 2254
all 2255
all 2256
imp 2257 83
imp 2210 2258
imp 2259 83
imp 2260 83
all 2261
imp 2262 83
imp 2263 83
all 2264
imp 2265 83
+ 438 1
= 2267 1550
imp 2268 83
all 2269
imp 2270 83
+ 1555 437
= 500 2272
imp 2273 83
all 2274
imp 2275 83
imp 2276 83
imp 2271 2277
imp 2278 83
= 467 861
imp 2280 83
all 2281
imp 2282 83
* 272 661
s 2284
= 169 2285
imp 2286 83
all 2287
imp 2288 83
* 1 2285
+ 2290 17
= 865 2291
imp 2292 83
all 2293
imp 2294 83
imp 2295 83
imp 2289 2296
imp 2297 83
* 802 661
s 2299
= 7 2300
imp 2301 83
all 2302
imp 2303 83
* 1 2300
+ 2305 5
= 865 2306
imp 2307 83
all 2308
imp 2309 83
imp 2310 83
imp 2304 2311
imp 2312 83
s 890
= 169 2314
imp 2315 83
all 2316
imp 2317 83
= 844 890
imp 2319 83
all 2320
imp 2321 83
imp 2322 853
imp 2323 83
imp 2324 83
imp 843 2325
imp 2326 83
imp 2327 1000
imp 2327 83
imp 2329 1051
imp 2330 83
imp 2328 2331
imp 2332 83
imp 314 2333
imp 2318 2334
all 2335
all 2336
imp 2337 83
imp 819 2338
imp 2339 83
imp 2340 83
imp 818 2341
imp 2342 83
imp 2343 83
all 2344
imp 2345 83
imp 2346 83
all 2347
imp 2348 83
imp 2349 83
all 2350
imp 2351 83
imp 2352 83
all 2353
imp 2354 83
imp 2313 2355
imp 2298 2356
imp 2283 2357
all 2358
all 2359
all 2360
* 827 443
s 2362
= 1679 2363
imp 2364 83
all 2365
imp 2366 83
* 1 2363
+ 2368 335
= 500 2369
imp 2370 83
all 2371
imp 2372 83
imp 2373 83
imp 2367 2374
imp 2375 83
imp 2215 1100
all 2377
all 2378
imp 2379 83
imp 1622 2380
imp 2381 83
imp 2382 83
all 2383
imp 2384 83
imp 2385 83
all 2386
imp 2387 83
imp 2388 83
imp 2376 2389
imp 2390 83
imp 2391 83
imp 2361 2392
imp 2393 83
imp 2394 83
imp 2279 2395
imp 2396 83
imp 2397 83
imp 2266 2398
imp 2399 83
= 421 865
imp 2401 83
all 2402
imp 2403 83
= 260 127
imp 2405 83
all 2406
imp 2407 83
= 334 662
imp 2409 83
all 2410
imp 2411 83
* 51 661
s 2413
= 1343 2414
imp 2415 83
all 2416
imp 2417 83
* 1 2414
+ 2419 228
= 865 2420
imp 2421 83
all 2422
imp 2423 83
imp 2424 83
imp 2418 2425
imp 2426 83
+ 437 224
* 2428 2428
+ 2429 437
s 2430
+ 2431 1
* 1293 5
s 2433
= 2432 2434
imp 2435 83
all 2436
imp 2437 83
* 1 2434
+ 2439 2430
= 17 2440
imp 2441 83
all 2442
imp 2443 83
imp 2444 83
imp 2438 2445
imp 2446 83
imp 2447 83
imp 2427 2448
imp 2449 83
imp 2450 83
all 2451
imp 2452 83
imp 2453 83
all 2454
imp 2455 83
imp 2456 83
all 2457
imp 2458 83
+ 335 51
s 2460
+ 2461 1
= 2462 692
imp 2463 83
all 2464
imp 2465 83
+ 697 2460
= 17 2467
imp 2468 83
all 2469
imp 2470 83
imp 2471 83
imp 2466 2472
imp 2473 83
imp 2474 83
imp 1590 2475
imp 2476 83
imp 2477 83
imp 436 2478
imp 2479 83
imp 2480 83
all 2481
imp 2482 83
imp 2483 83
all 2484
imp 2485 83
imp 2040 836
imp 2487 83
imp 2488 83
imp 2486 2489
imp 2490 83
imp 2459 2491
imp 2412 2492
imp 2408 2493
imp 2404 2494
imp 2400 2495
imp 2026 2496
= 500 242
* 5 1881
s 2499
+ 2500 1
= 2501 449
imp 2502 83
all 2503
imp 2504 83
+ 454 2499
= 127 2506
imp 2507 83
all 2508
imp 2509 83
imp 2510 83
imp 2505 2511
imp 2512 83
imp 314 2513
imp 670 2514
all 2515
all 2516
imp 2517 706
imp 2518 83
imp 2519 83
imp 436 2520
imp 2521 83
imp 2522 83
all 2523
imp 2524 83
imp 2525 83
all 2526
imp 2527 83
imp 2528 746
imp 2529 83
imp 2530 83
all 2531
imp 2532 83
imp 2533 83
all 2534
imp 2535 83
imp 314 2536
imp 825 2537
all 2538
all 2539
imp 2540 83
imp 2498 2541
imp 2542 83
imp 2543 83
all 2544
imp 2545 83
imp 2546 83
all 2547
imp 2548 83
+ 1293 1
* 51 500
s 2551
= 2550 2552
imp 2553 83
all 2554
imp 2555 83
* 1 2552
+ 2557 443
= 826 2558
imp 2559 83
all 2560
imp 2561 83
imp 2562 83
imp 2556 2563
imp 2564 83
= 467 914
imp 2566 83
all 2567
imp 2568 83
* 272 865
s 2570
= 169 2571
imp 2572 83
all 2573
imp 2574 83
* 1 2571
+ 2576 17
= 861 2577
imp 2578 83
all 2579
imp 2580 83
imp 2581 83
imp 2575 2582
imp 2583 83
* 802 865
s 2585
= 7 2586
imp 2587 83
all 2588
imp 2589 83
* 1 2586
+ 2591 5
= 861 2592
imp 2593 83
all 2594
imp 2595 83
imp 2596 83
imp 2590 2597
imp 2598 83
s 1627
= 169 2600
imp 2601 83
all 2602
imp 2603 83
= 844 1627
imp 2605 83
all 2606
imp 2607 83
imp 2608 853
imp 2609 83
imp 2610 83
imp 843 2611
imp 2612 83
imp 2613 1000
imp 2613 83
imp 2615 1051
imp 2616 83
imp 2614 2617
imp 2618 83
imp 314 2619
imp 2604 2620
all 2621
all 2622
imp 2623 83
imp 819 2624
imp 2625 83
imp 2626 83
imp 818 2627
imp 2628 83
imp 2629 83
all 2630
imp 2631 83
imp 2632 83
all 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
imp 2638 83
all 2639
imp 2640 83
imp 2599 2641
imp 2584 2642
imp 2569 2643
all 2644
all 2645
all 2646
* 662 500
s 2648
= 2267 2649
imp 2650 83
all 2651
imp 2652 83
* 1 2649
+ 2654 437
= 826 2655
imp 2656 83
all 2657
imp 2658 83
imp 2659 83
imp 2653 2660
imp 2661 83
imp 825 1100
all 2663
all 2664
imp 2665 83
imp 2210 2666
imp 2667 83
imp 2668 83
all 2669
imp 2670 83
imp 2671 83
all 2672
imp 2673 83
imp 2674 83
imp 2662 2675
imp 2676 83
imp 2677 83
imp 2647 2678
imp 2679 83
imp 2680 83
imp 2565 2681
imp 2682 83
imp 2683 83
imp 2549 2684
imp 2685 83
= 421 861
imp 2687 83
all 2688
imp 2689 83
= 260 335
imp 2691 83
all 2692
imp 2693 83
s 865
= 1679 2695
imp 2696 83
all 2697
imp 2698 83
* 51 865
s 2700
= 1343 2701
imp 2702 83
all 2703
imp 2704 83
* 1 2701
+ 2706 228
= 861 2707
imp 2708 83
all 2709
imp 2710 83
imp 2711 83
imp 2705 2712
imp 2713 83
* 1337 5
s 2715
= 2118 2716
imp 2717 83
all 2718
imp 2719 83
* 1 2716
+ 2721 1361
= 17 2722
imp 2723 83
all 2724
imp 2725 83
imp 2726 83
imp 2720 2727
imp 2728 83
imp 2729 83
imp 2714 2730
imp 2731 83
imp 2732 83
all 2733
imp 2734 83
imp 2735 83
all 2736
imp 2737 83
imp 2738 83
all 2739
imp 2740 83
= 169 826
imp 2742 83
all 2743
imp 2744 83
* 5 1427
s 2746
+ 2747 1
= 2748 449
imp 2749 83
all 2750
imp 2751 83
+ 454 2746
= 127 2753
imp 2754 83
all 2755
imp 2756 83
imp 2757 83
imp 2752 2758
imp 2759 83
imp 314 2760
imp 2745 2761
all 2762
all 2763
= 2164 2434
imp 2765 83
all 2766
imp 2767 83
+ 2439 2162
= 17 2769
imp 2770 83
all 2771
imp 2772 83
imp 2773 83
imp 2768 2774
imp 2775 83
imp 2776 83
imp 2764 2777
imp 2778 83
imp 2779 83
imp 436 2780
imp 2781 83
imp 2782 83
all 2783
imp 2784 83
imp 2785 83
all 2786
imp 2787 83
imp 2788 2191
imp 2789 83
imp 2741 2790
imp 2699 2791
imp 2694 2792
imp 2690 2793
imp 2686 2794
imp 2026 2795
all 2796
= 826 242
= 169 1428
imp 2799 83
all 2800
imp 2801 83
v n23
* 5 2803
s 2804
+ 2805 1
= 2806 449
imp 2807 83
all 2808
imp 2809 83
+ 454 2804
= 127 2811
imp 2812 83
all 2813
imp 2814 83
imp 2815 83
imp 2810 2816
imp 2817 83
imp 314 2818
imp 670 2819
all 2820
all 2821
imp 2822 706
imp 2823 83
imp 2824 83
imp 436 2825
imp 2826 83
imp 2827 83
all 2828
imp 2829 83
imp 2830 83
all 2831
imp 2832 83
imp 2833 746
imp 2834 83
imp 2835 83
all 2836
imp 2837 83
imp 2838 83
all 2839
imp 2840 83
imp 314 2841
imp 2802 2842
all 2843
all 2844
imp 2845 83
imp 2798 2846
imp 2847 83
imp 2848 83
all 2849
imp 2850 83
imp 2851 83
all 2852
imp 2853 83
+ 1337 1
= 2855 2103
imp 2856 83
all 2857
imp 2858 83
+ 2108 500
= 661 2860
imp 2861 83
all 2862
imp 2863 83
imp 2864 83
imp 2859 2865
imp 2866 83
= 467 863
imp 2868 83
all 2869
imp 2870 83
* 272 861
s 2872
= 169 2873
imp 2874 83
all 2875
imp 2876 83
* 1 2873
+ 2878 17
= 914 2879
imp 2880 83
all 2881
imp 2882 83
imp 2883 83
imp 2877 2884
imp 2885 83
* 802 861
s 2887
= 7 2888
imp 2889 83
all 2890
imp 2891 83
* 1 2888
+ 2893 5
= 914 2894
imp 2895 83
all 2896
imp 2897 83
imp 2898 83
imp 2892 2899
imp 2900 83
= 169 860
imp 2902 83
all 2903
imp 2904 83
= 844 859
imp 2906 83
all 2907
imp 2908 83
imp 2909 853
imp 2910 83
imp 2911 83
imp 843 2912
imp 2913 83
imp 2914 1000
imp 2914 83
imp 2916 1051
imp 2917 83
imp 2915 2918
imp 2919 83
imp 314 2920
imp 2905 2921
all 2922
all 2923
imp 2924 83
imp 819 2925
imp 2926 83
imp 2927 83
imp 818 2928
imp 2929 83
imp 2930 83
all 2931
imp 2932 83
imp 2933 83
all 2934
imp 2935 83
imp 2936 83
all 2937
imp 2938 83
imp 2939 83
all 2940
imp 2941 83
imp 2901 2942
imp 2886 2943
imp 2871 2944
all 2945
all 2946
all 2947
* 2695 826
s 2949
= 2550 2950
imp 2951 83
all 2952
imp 2953 83
* 1 2950
+ 2955 443
= 661 2956
imp 2957 83
all 2958
imp 2959 83
imp 2960 83
imp 2954 2961
imp 2962 83
imp 2802 1100
all 2964
all 2965
imp 2966 83
imp 2498 2967
imp 2968 83
imp 2969 83
all 2970
imp 2971 83
imp 2972 83
all 2973
imp 2974 83
imp 2975 83
imp 2963 2976
imp 2977 83
imp 2978 83
imp 2948 2979
imp 2980 83
imp 2981 83
imp 2867 2982
imp 2983 83
imp 2984 83
imp 2854 2985
imp 2986 83
= 421 914
imp 2988 83
all 2989
imp 2990 83
= 467 1140
imp 2992 83
all 2993
imp 2994 83
* 51 861
s 2996
= 1343 2997
imp 2998 83
all 2999
imp 3000 83
* 1 2997
+ 3002 228
= 914 3003
imp 3004 83
all 3005
imp 3006 83
imp 3007 83
imp 3001 3008
imp 3009 83
imp 3010 2131
imp 3011 83
imp 3012 83
all 3013
imp 3014 83
imp 3015 83
all 3016
imp 3017 83
imp 3018 83
all 3019
imp 3020 83
imp 499 687
all 3022
all 3023
imp 3024 2177
imp 3025 83
imp 3026 83
imp 436 3027
imp 3028 83
imp 3029 83
all 3030
imp 3031 83
imp 3032 83
all 3033
imp 3034 83
imp 3035 2191
imp 3036 83
imp 3021 3037
imp 2995 3038
imp 2040 3039
imp 2991 3040
imp 2987 3041
imp 2026 3042
all 3043
all 3044
= 661 242
v n24
* 5 3047
s 3048
+ 3049 1
= 3050 449
imp 3051 83
all 3052
imp 3053 83
+ 454 3048
= 127 3055
imp 3056 83
all 3057
imp 3058 83
imp 3059 83
imp 3054 3060
imp 3061 83
imp 314 3062
imp 670 3063
all 3064
all 3065
imp 3066 706
imp 3067 83
imp 3068 83
imp 436 3069
imp 3070 83
imp 3071 83
all 3072
imp 3073 83
imp 3074 83
all 3075
imp 3076 83
imp 3077 746
imp 3078 83
imp 3079 83
all 3080
imp 3081 83
imp 3082 83
all 3083
imp 3084 83
imp 314 3085
imp 1249 3086
all 3087
all 3088
imp 3089 83
imp 3046 3090
imp 3091 83
imp 3092 83
all 3093
imp 3094 83
imp 3095 83
all 3096
imp 3097 83
+ 827 1
= 3099 2414
imp 3100 83
all 3101
imp 3102 83
+ 2419 826
= 865 3104
imp 3105 83
all 3106
imp 3107 83
imp 3108 83
imp 3103 3109
imp 3110 83
= 467 820
imp 3112 83
all 3113
imp 3114 83
* 272 914
s 3116
= 169 3117
imp 3118 83
all 3119
imp 3120 83
* 1 3117
+ 3122 17
= 863 3123
imp 3124 83
all 3125
imp 3126 83
imp 3127 83
imp 3121 3128
imp 3129 83
* 802 914
s 3131
= 7 3132
imp 3133 83
all 3134
imp 3135 83
* 1 3132
+ 3137 5
= 863 3138
imp 3139 83
all 3140
imp 3141 83
imp 3142 83
imp 3136 3143
imp 3144 83
s 1881
= 169 3146
imp 3147 83
all 3148
imp 3149 83
= 844 1881
imp 3151 83
all 3152
imp 3153 83
imp 3154 853
imp 3155 83
imp 3156 83
imp 843 3157
imp 3158 83
imp 3159 1000
imp 3159 83
imp 3161 1051
imp 3162 83
imp 3160 3163
imp 3164 83
imp 314 3165
imp 3150 3166
all 3167
all 3168
imp 3169 83
imp 819 3170
imp 3171 83
imp 3172 83
imp 818 3173
imp 3174 83
imp 3175 83
all 3176
imp 3177 83
imp 3178 83
all 3179
imp 3180 83
imp 3181 83
all 3182
imp 3183 83
imp 3184 83
all 3185
imp 3186 83
imp 3145 3187
imp 3130 3188
imp 3115 3189
all 3190
all 3191
all 3192
* 1140 661
s 3194
= 334 3195
imp 3196 83
all 3197
imp 3198 83
* 1 3195
+ 3200 127
= 865 3201
imp 3202 83
all 3203
imp 3204 83
imp 3205 83
imp 3199 3206
imp 3207 83
imp 1249 1100
all 3209
all 3210
imp 3211 83
imp 1099 3212
imp 3213 83
imp 3214 83
all 3215
imp 3216 83
imp 3217 83
all 3218
imp 3219 83
imp 3220 83
imp 3208 3221
imp 3222 83
imp 3223 83
imp 3193 3224
imp 3225 83
imp 3226 83
imp 3111 3227
imp 3228 83
imp 3229 83
imp 3098 3230
imp 3231 83
= 421 863
imp 3233 83
all 3234
imp 3235 83
= 467 915
imp 3237 83
all 3238
imp 3239 83
* 51 914
s 3241
= 1343 3242
imp 3243 83
all 3244
imp 3245 83
* 1 3242
+ 3247 228
= 863 3248
imp 3249 83
all 3250
imp 3251 83
imp 3252 83
imp 3246 3253
imp 3254 83
imp 3255 2131
imp 3256 83
imp 3257 83
all 3258
imp 3259 83
imp 3260 83
all 3261
imp 3262 83
imp 3263 83
all 3264
imp 3265 83
* 5 883
s 3267
+ 3268 1
= 3269 449
imp 3270 83
all 3271
imp 3272 83
+ 454 3267
= 127 3274
imp 3275 83
all 3276
imp 3277 83
imp 3278 83
imp 3273 3279
imp 3280 83
imp 314 3281
imp 499 3282
all 3283
all 3284
imp 3285 2177
imp 3286 83
imp 3287 83
imp 436 3288
imp 3289 83
imp 3290 83
all 3291
imp 3292 83
imp 3293 83
all 3294
imp 3295 83
imp 3296 2191
imp 3297 83
imp 3266 3298
imp 3240 3299
imp 2040 3300
imp 3236 3301
imp 3232 3302
imp 2026 3303
all 3304
all 3305
all 3306
v n25
* 5 3308
s 3309
+ 3310 1
= 3311 449
imp 3312 83
all 3313
imp 3314 83
+ 454 3309
= 127 3316
imp 3317 83
all 3318
imp 3319 83
imp 3320 83
imp 3315 3321
imp 3322 83
imp 314 3323
imp 670 3324
all 3325
all 3326
imp 3327 706
imp 3328 83
imp 3329 83
imp 436 3330
imp 3331 83
imp 3332 83
all 3333
imp 3334 83
imp 3335 83
all 3336
imp 3337 83
imp 3338 746
imp 3339 83
imp 3340 83
all 3341
imp 3342 83
imp 3343 83
all 3344
imp 3345 83
imp 314 3346
imp 1733 3347
all 3348
all 3349
imp 3350 83
imp 1622 3351
imp 3352 83
imp 3353 83
all 3354
imp 3355 83
imp 3356 83
all 3357
imp 3358 83
= 1679 2701
imp 3360 83
all 3361
imp 3362 83
+ 2706 335
= 861 3364
imp 3365 83
all 3366
imp 3367 83
imp 3368 83
imp 3363 3369
imp 3370 83
= 467 1427
imp 3372 83
all 3373
imp 3374 83
* 272 863
s 3376
= 169 3377
imp 3378 83
all 3379
imp 3380 83
* 1 3377
+ 3382 17
= 820 3383
imp 3384 83
all 3385
imp 3386 83
imp 3387 83
imp 3381 3388
imp 3389 83
* 802 863
s 3391
= 7 3392
imp 3393 83
all 3394
imp 3395 83
* 1 3392
+ 3397 5
= 820 3398
imp 3399 83
all 3400
imp 3401 83
imp 3402 83
imp 3396 3403
imp 3404 83
s 2803
= 169 3406
imp 3407 83
all 3408
imp 3409 83
= 844 2803
imp 3411 83
all 3412
imp 3413 83
imp 3414 853
imp 3415 83
imp 3416 83
imp 843 3417
imp 3418 83
imp 3419 1000
imp 3419 83
imp 3421 1051
imp 3422 83
imp 3420 3423
imp 3424 83
imp 314 3425
imp 3410 3426
all 3427
all 3428
imp 3429 83
imp 819 3430
imp 3431 83
imp 3432 83
imp 818 3433
imp 3434 83
imp 3435 83
all 3436
imp 3437 83
imp 3438 83
all 3439
imp 3440 83
imp 3441 83
all 3442
imp 3443 83
imp 3444 83
all 3445
imp 3446 83
imp 3405 3447
imp 3390 3448
imp 3375 3449
all 3450
all 3451
all 3452
* 915 865
s 3454
= 334 3455
imp 3456 83
all 3457
imp 3458 83
* 1 3455
+ 3460 127
= 861 3461
imp 3462 83
all 3463
imp 3464 83
imp 3465 83
imp 3459 3466
imp 3467 83
imp 1733 1100
all 3469
all 3470
imp 3471 83
imp 1099 3472
imp 3473 83
imp 3474 83
all 3475
imp 3476 83
imp 3477 83
all 3478
imp 3479 83
imp 3480 83
imp 3468 3481
imp 3482 83
imp 3483 83
imp 3453 3484
imp 3485 83
imp 3486 83
imp 3371 3487
imp 3488 83
imp 3489 83
imp 3359 3490
imp 3491 83
= 421 820
imp 3493 83
all 3494
imp 3495 83
= 467 2211
imp 3497 83
all 3498
imp 3499 83
* 51 863
s 3501
= 1343 3502
imp 3503 83
all 3504
imp 3505 83
* 1 3502
+ 3507 228
= 820 3508
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
imp 3506 3513
imp 3514 83
imp 3515 2131
imp 3516 83
imp 3517 83
all 3518
imp 3519 83
imp 3520 83
all 3521
imp 3522 83
imp 3523 83
all 3524
imp 3525 83
imp 499 1160
all 3527
all 3528
imp 3529 2177
imp 3530 83
imp 3531 83
imp 436 3532
imp 3533 83
imp 3534 83
all 3535
imp 3536 83
imp 3537 83
all 3538
imp 3539 83
imp 3540 2191
imp 3541 83
imp 3526 3542
imp 3500 3543
imp 2040 3544
imp 3496 3545
imp 3492 3546
imp 2026 3547
all 3548
all 3549
all 3550
all 3551
v n26
* 5 3553
s 3554
+ 3555 1
= 3556 449
imp 3557 83
all 3558
imp 3559 83
+ 454 3554
= 127 3561
imp 3562 83
all 3563
imp 3564 83
imp 3565 83
imp 3560 3566
imp 3567 83
imp 314 3568
imp 670 3569
all 3570
all 3571
imp 3572 706
imp 3573 83
imp 3574 83
imp 436 3575
imp 3576 83
imp 3577 83
all 3578
imp 3579 83
imp 3580 83
all 3581
imp 3582 83
imp 3583 746
imp 3584 83
imp 3585 83
all 3586
imp 3587 83
imp 3588 83
all 3589
imp 3590 83
imp 314 3591
imp 2318 3592
all 3593
all 3594
imp 3595 83
imp 1622 3596
imp 3597 83
imp 3598 83
all 3599
imp 3600 83
imp 3601 83
all 3602
imp 3603 83
= 914 1687
imp 3605 83
all 3606
imp 3607 83
imp 3608 83
imp 1685 3609
imp 3610 83
= 467 671
imp 3612 83
all 3613
imp 3614 83
= 1427 1706
imp 3616 83
all 3617
imp 3618 83
imp 3619 83
imp 1704 3620
imp 3621 83
= 1427 1721
imp 3623 83
all 3624
imp 3625 83
imp 3626 83
imp 1719 3627
imp 3628 83
s 3047
= 169 3630
imp 3631 83
all 3632
imp 3633 83
= 844 3047
imp 3635 83
all 3636
imp 3637 83
imp 3638 853
imp 3639 83
imp 3640 83
imp 843 3641
imp 3642 83
imp 3643 1000
imp 3643 83
imp 3645 1051
imp 3646 83
imp 3644 3647
imp 3648 83
imp 314 3649
imp 3634 3650
all 3651
all 3652
imp 3653 83
imp 819 3654
imp 3655 83
imp 3656 83
imp 818 3657
imp 3658 83
imp 3659 83
all 3660
imp 3661 83
imp 3662 83
all 3663
imp 3664 83
imp 3665 83
all 3666
imp 3667 83
imp 3668 83
all 3669
imp 3670 83
imp 3629 3671
imp 3622 3672
imp 3615 3673
all 3674
all 3675
all 3676
* 2211 437
s 3678
= 334 3679
imp 3680 83
all 3681
imp 3682 83
* 1 3679
+ 3684 127
= 914 3685
imp 3686 83
all 3687
imp 3688 83
imp 3689 83
imp 3683 3690
imp 3691 83
imp 2318 1100
all 3693
all 3694
imp 3695 83
imp 1099 3696
imp 3697 83
imp 3698 83
all 3699
imp 3700 83
imp 3701 83
all 3702
imp 3703 83
imp 3704 83
imp 3692 3705
imp 3706 83
imp 3707 83
imp 3677 3708
imp 3709 83
imp 3710 83
imp 3611 3711
imp 3712 83
imp 3713 83
imp 3604 3714
imp 3715 83
= 421 1427
imp 3717 83
all 3718
imp 3719 83
= 467 821
imp 3721 83
all 3722
imp 3723 83
= 1427 2109
imp 3725 83
all 3726
imp 3727 83
imp 3728 83
imp 2107 3729
imp 3730 83
imp 3731 2131
imp 3732 83
imp 3733 83
all 3734
imp 3735 83
imp 3736 83
all 3737
imp 3738 83
imp 3739 83
all 3740
imp 3741 83
imp 499 1643
all 3743
all 3744
imp 3745 2177
imp 3746 83
imp 3747 83
imp 436 3748
imp 3749 83
imp 3750 83
all 3751
imp 3752 83
imp 3753 83
all 3754
imp 3755 83
imp 3756 2191
imp 3757 83
imp 3742 3758
imp 3724 3759
imp 2040 3760
imp 3720 3761
imp 3716 3762
imp 2026 3763
all 3764
all 3765
all 3766
all 3767
all 3768
v n27
* 5 3770
s 3771
+ 3772 1
= 3773 449
imp 3774 83
all 3775
imp 3776 83
+ 454 3771
= 127 3778
imp 3779 83
all 3780
imp 3781 83
imp 3782 83
imp 3777 3783
imp 3784 83
imp 314 3785
imp 670 3786
all 3787
all 3788
imp 3789 706
imp 3790 83
imp 3791 83
imp 436 3792
imp 3793 83
imp 3794 83
all 3795
imp 3796 83
imp 3797 83
all 3798
imp 3799 83
imp 3800 746
imp 3801 83
imp 3802 83
all 3803
imp 3804 83
imp 3805 83
all 3806
imp 3807 83
imp 314 3808
imp 2604 3809
all 3810
all 3811
imp 3812 83
imp 1622 3813
imp 3814 83
imp 3815 83
all 3816
imp 3817 83
imp 3818 83
all 3819
imp 3820 83
= 467 883
imp 3822 83
all 3823
imp 3824 83
s 3308
= 169 3826
imp 3827 83
all 3828
imp 3829 83
= 844 3308
imp 3831 83
all 3832
imp 3833 83
imp 3834 853
imp 3835 83
imp 3836 83
imp 843 3837
imp 3838 83
imp 3839 1000
imp 3839 83
imp 3841 1051
imp 3842 83
imp 3840 3843
imp 3844 83
imp 314 3845
imp 3830 3846
all 3847
all 3848
imp 3849 83
imp 819 3850
imp 3851 83
imp 3852 83
imp 818 3853
imp 3854 83
imp 3855 83
all 3856
imp 3857 83
imp 3858 83
all 3859
imp 3860 83
imp 3861 83
all 3862
imp 3863 83
imp 3864 83
all 3865
imp 3866 83
imp 1728 3867
imp 1713 3868
imp 3825 3869
all 3870
all 3871
all 3872
* 821 437
s 3874
= 334 3875
imp 3876 83
all 3877
imp 3878 83
* 1 3875
+ 3880 127
= 443 3881
imp 3882 83
all 3883
imp 3884 83
imp 3885 83
imp 3879 3886
imp 3887 83
imp 2604 1100
all 3889
all 3890
imp 3891 83
imp 1099 3892
imp 3893 83
imp 3894 83
all 3895
imp 3896 83
imp 3897 83
all 3898
imp 3899 83
imp 3900 83
imp 3888 3901
imp 3902 83
imp 3903 83
imp 3873 3904
imp 3905 83
imp 3906 83
imp 1694 3907
imp 3908 83
imp 3909 83
imp 3821 3910
imp 3911 83
= 421 671
imp 3913 83
all 3914
imp 3915 83
= 467 1428
imp 3917 83
all 3918
imp 3919 83
imp 499 2231
all 3921
all 3922
imp 3923 2177
imp 3924 83
imp 3925 83
imp 436 3926
imp 3927 83
imp 3928 83
all 3929
imp 3930 83
imp 3931 83
all 3932
imp 3933 83
imp 3934 2191
imp 3935 83
imp 2142 3936
imp 3920 3937
imp 2040 3938
imp 3916 3939
imp 3912 3940
imp 2026 3941
all 3942
all 3943
all 3944
all 3945
all 3946
all 3947
v n28
* 5 3949
s 3950
+ 3951 1
= 3952 449
imp 3953 83
all 3954
imp 3955 83
+ 454 3950
= 127 3957
imp 3958 83
all 3959
imp 3960 83
imp 3961 83
imp 3956 3962
imp 3963 83
imp 314 3964
imp 670 3965
all 3966
all 3967
imp 3968 706
imp 3969 83
imp 3970 83
imp 436 3971
imp 3972 83
imp 3973 83
all 3974
imp 3975 83
imp 3976 83
all 3977
imp 3978 83
imp 3979 746
imp 3980 83
imp 3981 83
all 3982
imp 3983 83
imp 3984 83
all 3985
imp 3986 83
imp 314 3987
imp 2905 3988
all 3989
all 3990
imp 3991 83
imp 1622 3992
imp 3993 83
imp 3994 83
all 3995
imp 3996 83
imp 3997 83
all 3998
imp 3999 83
s 3553
= 169 4001
imp 4002 83
all 4003
imp 4004 83
= 844 3553
imp 4006 83
all 4007
imp 4008 83
imp 4009 853
imp 4010 83
imp 4011 83
imp 843 4012
imp 4013 83
imp 4014 1000
imp 4014 83
imp 4016 1051
imp 4017 83
imp 4015 4018
imp 4019 83
imp 314 4020
imp 4005 4021
all 4022
all 4023
imp 4024 83
imp 819 4025
imp 4026 83
imp 4027 83
imp 818 4028
imp 4029 83
imp 4030 83
all 4031
imp 4032 83
imp 4033 83
all 4034
imp 4035 83
imp 4036 83
all 4037
imp 4038 83
imp 4039 83
all 4040
imp 4041 83
imp 1728 4042
imp 1713 4043
imp 1698 4044
all 4045
all 4046
all 4047
imp 2905 1100
all 4049
all 4050
imp 4051 83
imp 1099 4052
imp 4053 83
imp 4054 83
all 4055
imp 4056 83
imp 4057 83
all 4058
imp 4059 83
imp 4060 83
imp 1791 4061
imp 4062 83
imp 4063 83
imp 4048 4064
imp 4065 83
imp 4066 83
imp 1694 4067
imp 4068 83
imp 4069 83
imp 4000 4070
imp 4071 83
= 421 883
imp 4073 83
all 4074
imp 4075 83
= 467 1245
imp 4077 83
all 4078
imp 4079 83
imp 499 2514
all 4081
all 4082
imp 4083 2177
imp 4084 83
imp 4085 83
imp 436 4086
imp 4087 83
imp 4088 83
all 4089
imp 4090 83
imp 4091 83
all 4092
imp 4093 83
imp 4094 2191
imp 4095 83
imp 2142 4096
imp 4080 4097
imp 2040 4098
imp 4076 4099
imp 4072 4100
imp 2026 4101
all 4102
all 4103
all 4104
all 4105
all 4106
all 4107
all 4108
v n29
* 5 4110
s 4111
+ 4112 1
= 4113 449
imp 4114 83
all 4115
imp 4116 83
+ 454 4111
= 127 4118
imp 4119 83
all 4120
imp 4121 83
imp 4122 83
imp 4117 4123
imp 4124 83
imp 314 4125
imp 670 4126
all 4127
all 4128
imp 4129 706
imp 4130 83
imp 4131 83
imp 436 4132
imp 4133 83
imp 4134 83
all 4135
imp 4136 83
imp 4137 83
all 4138
imp 4139 83
imp 4140 746
imp 4141 83
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
all 4146
imp 4147 83
imp 314 4148
imp 1626 4149
all 4150
all 4151
imp 4152 83
imp 1622 4153
imp 4154 83
imp 4155 83
all 4156
imp 4157 83
imp 4158 83
all 4159
imp 4160 83
imp 4161 1813
imp 4162 83
= 421 890
imp 4164 83
all 4165
imp 4166 83
imp 499 2819
all 4168
all 4169
imp 4170 2177
imp 4171 83
imp 4172 83
imp 436 4173
imp 4174 83
imp 4175 83
all 4176
imp 4177 83
imp 4178 83
all 4179
imp 4180 83
imp 4181 2191
imp 4182 83
imp 2142 4183
imp 2101 4184
imp 2040 4185
imp 4167 4186
imp 4163 4187
imp 2026 4188
all 4189
all 4190
all 4191
all 4192
all 4193
all 4194
all 4195
all 4196
hyp
spec 2208 826 4198
spec 4197 500 4199
spec 4109 443 4200
spec 3948 437 4201
spec 3769 335 4202
spec 3552 127 4203
spec 3307 112 4204
spec 3045 17 4205
spec 2797 5 4206
spec 2497 1 4207
mp 2026 4208 4198
gen 4209
gen 4210
gen 4211
gen 4212
gen 4213
gen 4214
gen 4215
gen 4216
gen 4217
gen 4218
intro 4219
intro 4220
= 5 51
imp 4222 83
imp 2040 4223
imp 4224 83
imp 4225 83
imp 2486 4226
imp 4227 83
= 169 661
imp 4229 83
all 4230
imp 4231 83
imp 4232 687
all 4233
all 4234
= 334 2716
imp 4236 83
all 4237
imp 4238 83
+ 2721 127
= 17 4240
imp 4241 83
all 4242
imp 4243 83
imp 4244 83
imp 4239 4245
imp 4246 83
imp 4247 83
imp 4235 4248
imp 4249 83
imp 4250 83
imp 436 4251
imp 4252 83
imp 4253 83
all 4254
imp 4255 83
imp 4256 83
all 4257
imp 4258 83
+ 127 240
* 4260 4260
+ 4261 127
+ 335 732
* 4263 4263
+ 4264 335
+ 51 4265
* 4266 4266
+ 4267 51
+ 1 4268
* 4269 4269
+ 4270 1
= 4262 4271
imp 4272 83
imp 726 4273
imp 4274 83
imp 4275 83
imp 4259 4276
imp 4277 83
imp 4278 83
all 4279
imp 4280 83
imp 4281 83
all 4282
= 467 2434
imp 4284 83
all 4285
imp 4286 83
+ 2439 112
= 17 4288
imp 4289 83
all 4290
imp 4291 83
imp 4292 83
imp 4287 4293
imp 4294 83
imp 4295 83
imp 2427 4296
imp 4297 83
imp 4298 83
all 4299
imp 4300 83
imp 4301 83
all 4302
imp 4303 83
= 169 865
imp 4305 83
all 4306
imp 4307 83
imp 4308 3282
all 4309
all 4310
= 334 1374
imp 4312 83
all 4313
imp 4314 83
+ 1379 127
= 17 4316
imp 4317 83
all 4318
imp 4319 83
imp 4320 83
imp 4315 4321
imp 4322 83
imp 4323 83
imp 4311 4324
imp 4325 83
imp 4326 83
imp 436 4327
imp 4328 83
imp 4329 83
all 4330
imp 4331 83
imp 4332 83
all 4333
imp 4334 83
+ 437 732
* 4336 4336
+ 4337 437
+ 51 4338
* 4339 4339
+ 4340 51
+ 1 4341
* 4342 4342
+ 4343 1
= 17 4344
imp 4345 83
imp 726 4346
imp 4347 83
imp 4348 83
imp 4335 4349
imp 4350 83
imp 4351 83
all 4352
imp 4353 83
imp 4354 83
all 4355
imp 4356 83
imp 4304 4357
imp 2699 4358
imp 2686 4359
imp 2026 4360
imp 2714 643
imp 4362 83
imp 4363 83
all 4364
imp 4365 83
imp 4366 83
all 4367
imp 4368 83
imp 4369 1182
imp 1144 4370
imp 2987 4371
imp 2026 4372
all 4373
= 467 3195
imp 4375 83
all 4376
imp 4377 83
+ 3200 112
= 865 4379
imp 4380 83
all 4381
imp 4382 83
imp 4383 83
imp 4378 4384
imp 4385 83
imp 819 3212
imp 4387 83
imp 4388 83
all 4389
imp 4390 83
imp 4391 83
all 4392
imp 4393 83
imp 4394 83
imp 4386 4395
imp 4396 83
imp 4397 83
imp 3193 4398
imp 4399 83
imp 4400 83
imp 3111 4401
imp 4402 83
imp 4403 83
imp 3098 4404
imp 4405 83
imp 3010 643
imp 4407 83
imp 4408 83
all 4409
imp 4410 83
imp 4411 83
all 4412
imp 4413 83
imp 4414 1665
imp 1626 4415
imp 4406 4416
imp 2026 4417
all 4418
all 4419
imp 1099 3351
imp 4421 83
imp 4422 83
all 4423
imp 4424 83
imp 4425 83
all 4426
imp 4427 83
= 334 2701
imp 4429 83
all 4430
imp 4431 83
+ 2706 127
= 861 4433
imp 4434 83
all 4435
imp 4436 83
imp 4437 83
imp 4432 4438
imp 4439 83
= 467 3455
imp 4441 83
all 4442
imp 4443 83
+ 3460 112
= 861 4445
imp 4446 83
all 4447
imp 4448 83
imp 4449 83
imp 4444 4450
imp 4451 83
imp 819 3472
imp 4453 83
imp 4454 83
all 4455
imp 4456 83
imp 4457 83
all 4458
imp 4459 83
imp 4460 83
imp 4452 4461
imp 4462 83
imp 4463 83
imp 3453 4464
imp 4465 83
imp 4466 83
imp 4440 4467
imp 4468 83
imp 4469 83
imp 4428 4470
imp 4471 83
imp 3255 643
imp 4473 83
imp 4474 83
all 4475
imp 4476 83
imp 4477 83
all 4478
imp 4479 83
imp 4480 2253
imp 2215 4481
imp 4472 4482
imp 2026 4483
all 4484
all 4485
all 4486
imp 1099 3596
imp 4488 83
imp 4489 83
all 4490
imp 4491 83
imp 4492 83
all 4493
imp 4494 83
= 914 1203
imp 4496 83
all 4497
imp 4498 83
imp 4499 83
imp 1201 4500
imp 4501 83
= 1427 1222
imp 4503 83
all 4504
imp 4505 83
imp 4506 83
imp 1220 4507
imp 4508 83
= 1427 1237
imp 4510 83
all 4511
imp 4512 83
imp 4513 83
imp 1235 4514
imp 4515 83
imp 4516 3671
imp 4509 4517
imp 3615 4518
all 4519
all 4520
all 4521
* 2211 335
s 4523
= 467 4524
imp 4525 83
all 4526
imp 4527 83
* 1 4524
+ 4529 112
= 914 4530
imp 4531 83
all 4532
imp 4533 83
imp 4534 83
imp 4528 4535
imp 4536 83
imp 819 3696
imp 4538 83
imp 4539 83
all 4540
imp 4541 83
imp 4542 83
all 4543
imp 4544 83
imp 4545 83
imp 4537 4546
imp 4547 83
imp 4548 83
imp 4522 4549
imp 4550 83
imp 4551 83
imp 4502 4552
imp 4553 83
imp 4554 83
imp 4495 4555
imp 4556 83
= 820 1556
imp 4558 83
all 4559
imp 4560 83
imp 4561 83
imp 1554 4562
imp 4563 83
imp 4564 643
imp 4565 83
imp 4566 83
all 4567
imp 4568 83
imp 4569 83
all 4570
imp 4571 83
imp 4572 2536
imp 825 4573
imp 4557 4574
imp 2026 4575
all 4576
all 4577
all 4578
all 4579
imp 1099 3813
imp 4581 83
imp 4582 83
all 4583
imp 4584 83
imp 4585 83
all 4586
imp 4587 83
imp 1244 3867
imp 1229 4589
imp 3825 4590
all 4591
all 4592
all 4593
* 821 335
s 4595
= 467 4596
imp 4597 83
all 4598
imp 4599 83
* 1 4596
+ 4601 112
= 437 4602
imp 4603 83
all 4604
imp 4605 83
imp 4606 83
imp 4600 4607
imp 4608 83
imp 819 3892
imp 4610 83
imp 4611 83
all 4612
imp 4613 83
imp 4614 83
all 4615
imp 4616 83
imp 4617 83
imp 4609 4618
imp 4619 83
imp 4620 83
imp 4594 4621
imp 4622 83
imp 4623 83
imp 1210 4624
imp 4625 83
imp 4626 83
imp 4588 4627
imp 4628 83
imp 1571 2841
imp 2802 4630
imp 4629 4631
imp 2026 4632
all 4633
all 4634
all 4635
all 4636
all 4637
imp 1099 3992
imp 4639 83
imp 4640 83
all 4641
imp 4642 83
imp 4643 83
all 4644
imp 4645 83
imp 1244 4042
imp 1229 4647
imp 1214 4648
all 4649
all 4650
all 4651
imp 819 4052
imp 4653 83
imp 4654 83
all 4655
imp 4656 83
imp 4657 83
all 4658
imp 4659 83
imp 4660 83
imp 1308 4661
imp 4662 83
imp 4663 83
imp 4652 4664
imp 4665 83
imp 4666 83
imp 1210 4667
imp 4668 83
imp 4669 83
imp 4646 4670
imp 4671 83
imp 1571 3085
imp 1249 4673
imp 4672 4674
imp 2026 4675
all 4676
all 4677
all 4678
all 4679
all 4680
all 4681
imp 1144 4149
all 4683
all 4684
imp 4685 83
imp 1099 4686
imp 4687 83
imp 4688 83
all 4689
imp 4690 83
imp 4691 83
all 4692
imp 4693 83
imp 4694 1330
imp 4695 83
imp 1571 3346
imp 1548 4697
imp 4696 4698
imp 2026 4699
all 4700
all 4701
all 4702
all 4703
all 4704
all 4705
all 4706
spec 2035 661 4198
spec 4707 826 4708
spec 4682 500 4709
spec 4638 443 4710
spec 4580 437 4711
spec 4487 335 4712
spec 4420 127 4713
spec 4374 112 4714
spec 4361 1020 4715
mp 2026 4716 4198
mp 2400 4717 4198
mp 2412 4718 4198
mp 2139 4719 4198
+ 437 51
s 4721
+ 4722 1
= 4723 2434
imp 4724 83
all 4725
imp 4726 83
+ 2439 4721
= 17 4728
imp 4729 83
all 4730
imp 4731 83
imp 4732 83
imp 4727 4733
imp 4734 83
imp 4735 83
imp 2764 4736
imp 4737 83
imp 4738 83
imp 436 4739
imp 4740 83
imp 4741 83
all 4742
imp 4743 83
imp 4744 83
all 4745
imp 4746 83
= 17 51
imp 4748 83
imp 2408 4749
imp 4750 83
imp 4751 83
imp 4747 4752
imp 4753 83
+ 443 51
s 4755
+ 4756 1
= 4757 2716
imp 4758 83
all 4759
imp 4760 83
+ 2721 4755
= 17 4762
imp 4763 83
all 4764
imp 4765 83
imp 4766 83
imp 4761 4767
imp 4768 83
imp 4769 83
imp 4235 4770
imp 4771 83
imp 4772 83
imp 436 4773
imp 4774 83
imp 4775 83
all 4776
imp 4777 83
imp 4778 83
all 4779
imp 4780 83
= 112 51
imp 4782 83
imp 2694 4783
imp 4784 83
imp 4785 83
imp 4781 4786
imp 4787 83
= 127 1
imp 4789 4783
imp 4790 83
+ 112 51
s 4792
+ 4793 1
= 4794 1374
imp 4795 83
all 4796
imp 4797 83
+ 1379 4792
= 17 4799
imp 4800 83
all 4801
imp 4802 83
imp 4803 83
imp 4798 4804
imp 4805 83
imp 4806 83
imp 4311 4807
imp 4808 83
imp 4809 83
imp 436 4810
imp 4811 83
imp 4812 83
all 4813
imp 4814 83
imp 4815 83
all 4816
imp 4817 83
= 1 335
refl 127
law 4820
subst 4819 127 1 4198 4821
= 467 1374
imp 4823 83
all 4824
imp 4825 83
+ 1379 112
= 17 4827
imp 4828 83
all 4829
imp 4830 83
imp 4831 83
imp 4826 4832
imp 4833 83
imp 4834 83
imp 4311 4835
imp 4836 83
imp 4837 83
imp 436 4838
imp 4839 83
imp 4840 83
all 4841
imp 4842 83
imp 4843 83
all 4844
imp 4845 83
+ 1 51
+ 5 51
= 1 4848
spec 15 1 4198
spec 14 51 4850
refl 4847
law 4852
subst 4849 4847 260 4851 4853
+ 51 5
= 1 4855
mp 718 4198 4198
intro 4857
intro 4858
mp 725 4198 4859
intro 4860
dne 4861
+ 914 1
= 4863 17
imp 4864 83
all 4865
imp 4866 83
= 260 914
imp 4868 83
all 4869
imp 4870 83
= 260 863
imp 4872 83
all 4873
imp 4874 83
+ 863 1
= 4876 5
imp 4877 83
all 4878
imp 4879 83
imp 4880 264
imp 4875 4881
imp 108 264
imp 613 4883
all 4884
spec 125 51 4198
spec 4885 861 4886
spec 4882 5 4887
= 260 420
imp 4889 83
all 4890
imp 4891 83
= 421 5
imp 4893 83
all 4894
imp 4895 83
imp 4896 264
imp 4892 4897
spec 4885 420 4886
spec 4898 861 4899
spec 102 51 4198
mp 4892 4900 4901
mp 2991 4902 4198
mp 4871 4888 4903
= 260 437
imp 4905 83
all 4906
imp 4907 83
= 260 443
imp 4909 83
all 4910
imp 4911 83
imp 4846 4880
imp 4912 4913
imp 4875 4914
= 260 820
imp 4916 83
all 4917
imp 4918 83
imp 625 1160
all 4920
all 4921
imp 4922 643
imp 4923 83
imp 4924 83
imp 436 4925
imp 4926 83
imp 4927 83
all 4928
imp 4929 83
imp 4930 83
all 4931
imp 4932 83
+ 820 1
= 4934 5
imp 4935 83
all 4936
imp 4937 83
imp 4933 4938
imp 613 4939
imp 4919 4940
all 4941
spec 2045 861 4198
spec 4942 335 4943
spec 4915 5 4944
mp 4871 4945 4903
mp 4908 4946 4198
mp 4259 4947 4198
mp 4867 4904 4948
mp 613 4862 4949
refl 260
law 4951
subst 4856 260 5 4950 4952
subst 251 260 4847 4854 4953
subst 4846 5 4847 4954 4198
subst 4818 1 127 4822 4955
mp 4781 4198 4956
= 1679 1374
imp 4958 83
all 4959
imp 4960 83
+ 1379 335
= 17 4962
imp 4963 83
all 4964
imp 4965 83
imp 4966 83
imp 4961 4967
imp 4968 83
imp 4969 83
imp 4311 4970
imp 4971 83
imp 4972 83
imp 436 4973
imp 4974 83
imp 4975 83
all 4976
imp 4977 83
imp 4978 83
all 4979
imp 4980 83
imp 2040 610
= 113 51
imp 4983 83
all 4984
imp 4985 83
imp 4986 191
imp 4987 83
imp 4982 4988
imp 4989 83
= 8 112
imp 4991 83
all 4992
imp 4993 83
= 113 2075
imp 4995 83
all 4996
imp 4997 83
imp 4998 83
imp 4994 4999
imp 5000 83
imp 5001 83
imp 264 5002
imp 5003 83
imp 4990 5004
imp 4981 5005
imp 4912 5006
imp 3236 5007
= 260 500
imp 5009 83
all 5010
imp 5011 83
= 169 861
imp 5013 83
all 5014
imp 5015 83
imp 5016 1160
all 5017
all 5018
* 662 5
s 5020
= 334 5021
imp 5022 83
all 5023
imp 5024 83
* 1 5021
+ 5026 127
= 17 5027
imp 5028 83
all 5029
imp 5030 83
imp 5031 83
imp 5025 5032
imp 5033 83
imp 5034 83
imp 5019 5035
imp 5036 83
imp 5037 83
imp 436 5038
imp 5039 83
imp 5040 83
all 5041
imp 5042 83
imp 5043 83
all 5044
imp 5045 83
imp 5046 2086
imp 5012 5047
imp 3496 5048
all 5049
imp 3745 2063
imp 5051 83
imp 5052 83
imp 436 5053
imp 5054 83
imp 5055 83
all 5056
imp 5057 83
imp 5058 83
all 5059
imp 5060 83
imp 5061 2086
imp 2040 5062
imp 3720 5063
all 5064
all 5065
spec 2092 861 4198
spec 5066 335 5067
spec 5050 5 5068
spec 5008 1 5069
mp 2991 5070 4198
mp 4908 5071 4198
mp 4259 5072 4198
mp 726 5073 4198
mp 264 4198 4198
intro 5075
intro 5076
mp 2084 5074 5077
intro 5078
dne 5079
subst 264 1 127 4822 5080
mp 2694 4198 5081
mp 4782 5082 4198
intro 5083
mp 4785 4957 5084
intro 5085
intro 5086
mp 4782 4198 4198
intro 5088
intro 5089
mp 4790 4198 5090
intro 5091
dne 5092
mp 4782 5087 5093
intro 5094
mp 4789 4198 4198
intro 5096
intro 5097
mp 4790 4198 5098
intro 5099
dne 5100
mp 4789 5095 5101
intro 5102
= 240 4268
imp 5104 83
imp 4789 5105
imp 5106 83
= 17 4265
imp 5108 83
imp 4782 5109
imp 5110 83
mp 4782 5096 4198
intro 5112
intro 5113
mp 5108 4198 4198
intro 5115
intro 5116
mp 5110 4198 5117
intro 5118
dne 5119
mp 5108 5114 5120
intro 5121
mp 5110 4198 5090
intro 5123
dne 5124
mp 4782 5122 5125
intro 5126
* 260 260
+ 5128 51
= 224 5129
= 127 51
= 112 1
imp 5132 83
imp 5131 5133
imp 5134 83
imp 5130 5135
+ 335 127
* 5137 5137
+ 5138 335
= 5139 242
= 335 5
imp 4789 83
imp 5141 5142
imp 5143 83
imp 5140 5144
all 5145
+ 437 17
* 5147 5147
+ 5148 437
= 5149 242
= 437 5
imp 5151 252
imp 5152 83
imp 5150 5153
all 5154
all 5155
spec 258 112 4198
spec 5156 17 5157
spec 5146 51 5158
spec 5136 4265 5159
mp 5104 5160 4198
mp 5111 5127 5161
intro 5162
mp 5104 4198 4198
intro 5164
intro 5165
mp 5106 4198 5166
intro 5167
dne 5168
mp 5104 5163 5169
intro 5170
mp 5106 4198 5098
intro 5172
dne 5173
mp 4789 5171 5174
intro 5175
= 1361 242
= 224 1
imp 5178 83
imp 5141 5179
imp 5180 83
imp 5177 5181
+ 437 5139
* 5183 5183
+ 5184 437
= 5185 242
= 5139 1
imp 5187 83
imp 5151 5188
imp 5189 83
imp 5186 5190
all 5191
+ 443 17
* 5193 5193
+ 5194 443
= 5195 242
imp 1510 252
imp 5197 83
imp 5196 5198
all 5199
all 5200
spec 258 127 4198
spec 5201 240 5202
spec 5192 1 5203
spec 5182 4268 5204
mp 4272 5205 4198
mp 5107 5176 5206
mp 4791 5103 5207
intro 5208
mp 4272 4198 4198
intro 5210
intro 5211
mp 4274 4198 5212
intro 5213
dne 5214
mp 4272 5209 5215
intro 5216
mp 726 4198 4198
intro 5218
intro 5219
mp 4274 4198 5220
intro 5221
dne 5222
mp 726 5217 5223
intro 5224
mp 4275 4198 4198
intro 5226
intro 5227
mp 4277 4198 5228
intro 5229
dne 5230
mp 4275 5225 5231
intro 5232
mp 4259 4198 4198
intro 5234
intro 5235
mp 4277 4198 5236
intro 5237
dne 5238
mp 4259 5233 5239
intro 5240
mp 4278 5241 4198
mp 4788 4198 5242
intro 5243
gen 5244
mp 4280 4198 5245
intro 5246
dne 5247
mp 4754 4198 5248
intro 5249
gen 5250
mp 4283 4720 5251
intro 5252
dne 5253
mp 4228 4198 5254
intro 5255
gen 5256
mp 2141 4198 5257
intro 5258
dne 5259
intro 5260
intro 5261
intro 5262
intro 5263
intro 5264
intro 5265
gen 5266
gen 5267
gen 5268
gen 5269
gen 5270
gen 5271
gen 5272
gen 5273
gen 5274
gen 5275
mp 2209 4221 5276
intro 5277
= 421 17
imp 5279 83
all 5280
imp 5281 83
+ 51 51
+ 5283 1
= 5284 4848
imp 5285 83
all 5286
imp 5287 83
+ 4855 1
= 5289 18
imp 5290 83
all 5291
imp 5292 83
imp 5293 613
all 5294
spec 166 51 4198
spec 5295 1 5296
spec 5294 51 5297
= 421 4848
imp 5299 83
all 5300
imp 5301 83
= 5284 420
imp 5303 83
all 5304
imp 5305 83
= 5284 5
imp 5307 83
all 5308
imp 5309 83
imp 4896 5310
imp 5306 5311
= 5284 17
imp 5313 83
all 5314
imp 5315 83
imp 108 5310
imp 5316 5317
all 5318
spec 125 5283 4198
spec 5319 420 5320
spec 5312 4847 5321
= 5283 420
= 5283 1
imp 5324 5310
spec 110 5283 4198
spec 5325 420 5326
= 1 420
= 1 5283
s 727
= 5330 193
add0 51
law 5332
refl 5330
law 5334
subst 5331 727 51 5333 5335
addS 51 0
law 5337
subst 5324 5330 420 5336 5338
refl 5283
law 5340
subst 5329 5283 420 5339 5341
refl 420
law 5343
subst 5328 420 5283 5342 5344
mp 5323 5327 5345
mp 5306 5322 5346
= 25 4848
imp 5348 83
all 5349
imp 5350 83
= 421 112
imp 5352 83
all 5353
imp 5354 83
imp 121 4896
imp 5355 5356
imp 108 4896
imp 5282 5358
all 5359
spec 125 420 4198
spec 5360 5 5361
spec 5357 4847 5362
mp 5282 5363 4198
= 5 4847
imp 251 121
spec 110 5 4198
spec 5366 4847 5367
subst 4856 260 5 4198 4952
subst 251 260 4847 4854 5369
mp 5365 5368 5370
mp 5351 5364 5371
mp 5302 5347 5372
mp 5288 5298 5373
mp 264 4198 5374
= 25 17
imp 5376 83
all 5377
imp 5378 83
imp 108 108
imp 5379 5380
spec 125 1 4198
spec 124 1 5382
spec 5381 5 5383
= 1 1
spec 110 1 4198
spec 109 1 5386
refl 1
law 5388
mp 5385 5387 5389
mp 86 5384 5390
= 25 168
imp 5392 83
all 5393
imp 5394 83
imp 186 108
imp 5395 5396
spec 124 193 5382
spec 5397 5 5398
spec 102 1 4198
mp 102 5399 5400
= 193 5
= 6 1
imp 5403 186
spec 110 193 4198
spec 5404 5 5405
= 4848 1
+ 1 0
s 5408
+ 5 0
s 5410
= 5411 193
add0 1
law 5413
refl 5409
law 5415
subst 5412 5408 1 5414 5416
addS 1 0
law 5418
subst 5407 5409 193 5417 5419
subst 4849 4847 193 5420 4853
subst 5403 4847 260 4851 5421
subst 5403 260 5 4198 5422
mp 5402 5406 5423
mp 329 5401 5424
mp 204 5391 5425
mp 204 4198 5426
= 5289 2075
imp 5428 83
all 5429
imp 5430 83
= 25 4855
imp 5432 83
all 5433
imp 5434 83
+ 51 17
= 113 5436
imp 5437 83
all 5438
imp 5439 83
+ 5436 1
= 5441 5
imp 5442 83
all 5443
imp 5444 83
imp 5445 121
imp 5440 5446
* 420 1
= 128 17
imp 5449 83
all 5450
imp 5451 83
= 128 5
imp 5453 83
all 5454
imp 5455 83
imp 108 5456
imp 5452 5457
all 5458
spec 125 5 4198
spec 5459 260 5460
spec 5447 5448 5461
= 5 260
spec 5366 260 5367
mp 5463 5464 5369
mp 5435 5462 5465
+ 5 5
+ 5467 1
= 5468 2075
imp 5469 83
all 5470
imp 5471 83
= 5289 5467
imp 5473 83
all 5474
imp 5475 83
+ 17 17
= 5441 5477
imp 5478 83
all 5479
imp 5480 83
+ 5477 1
= 5482 5
imp 5483 83
all 5484
imp 5485 83
imp 5486 5445
imp 5481 5487
+ 51 112
+ 5489 1
= 5490 17
imp 5491 83
all 5492
imp 5493 83
= 5490 5
imp 5495 83
all 5496
imp 5497 83
imp 108 5498
imp 5494 5499
all 5500
+ 1 1
spec 125 260 4198
spec 5501 5502 5503
spec 5488 5448 5504
= 5441 18
imp 5506 83
all 5507
imp 5508 83
imp 108 5509
imp 613 5510
= 5441 135
imp 5512 83
all 5513
imp 5514 83
imp 108 5515
imp 2040 5516
all 5517
all 5518
spec 144 51 4198
spec 5519 1 5520
spec 5518 1 5521
spec 5511 1 5522
mp 264 5523 5374
spec 86 1 4198
mp 86 5524 5525
mp 5476 5505 5526
= 5502 5448
= 5467 1
imp 5529 5486
spec 110 5502 4198
spec 5530 5448 5531
= 1 2075
= 2075 1
* 5283 1
* 5283 5
= 5536 1
+ 55 55
+ 422 422
= 5539 1
+ 1 55
+ 5 422
= 5542 8
spec 56 1 4198
refl 5541
law 5545
subst 5543 55 1 5544 5546
+ 1 422
= 5539 5548
refl 5538
law 5550
subst 5549 55 1 5544 5551
subst 5540 5541 5502 5547 5552
= 5535 5538
* 4855 1
+ 55 59
= 5555 5556
all 5557
spec 80 51 4198
spec 5558 51 5559
spec 5554 1 5560
subst 5537 5538 5502 5553 5561
= 2075 64
refl 5448
law 5564
subst 5563 420 5283 5342 5565
subst 5534 5535 5502 5562 5566
subst 5533 5448 5502 5567 5565
mp 5528 5532 5568
mp 5472 5527 5569
mp 5431 5466 5570
mp 2079 5427 5571
intro 5572
mp 2082 5375 5573
intro 5574
intro 5575
spec 4898 5 4899
mp 4892 5577 4901
mp 5282 5578 4198
mp 613 4862 5579
mp 261 5576 5580
intro 5581
= 421 335
imp 5583 83
all 5584
imp 5585 83
+ 335 1
= 5587 5
imp 5588 83
all 5589
imp 5590 83
imp 5591 4896
imp 5586 5592
spec 5360 112 5361
spec 5593 5 5594
mp 2050 5595 4198
* 5 826
s 5597
+ 5598 1
= 5599 449
imp 5600 83
all 5601
imp 5602 83
+ 454 5597
= 127 5604
imp 5605 83
all 5606
imp 5607 83
imp 5608 83
imp 5603 5609
imp 5610 83
imp 314 5611
imp 670 5612
all 5613
all 5614
= 467 692
imp 5616 83
all 5617
imp 5618 83
+ 697 112
= 17 5620
imp 5621 83
all 5622
imp 5623 83
imp 5624 83
imp 5619 5625
imp 5626 83
imp 5627 83
imp 5615 5628
imp 5629 83
imp 5630 83
imp 436 5631
imp 5632 83
imp 5633 83
all 5634
imp 5635 83
imp 5636 83
all 5637
imp 5638 83
imp 5639 5591
imp 2408 5640
imp 2694 5641
* 5 661
s 5643
+ 5644 1
= 5645 449
imp 5646 83
all 5647
imp 5648 83
+ 454 5643
= 127 5650
imp 5651 83
all 5652
imp 5653 83
imp 5654 83
imp 5649 5655
imp 5656 83
imp 314 5657
imp 625 5658
all 5659
all 5660
imp 5661 643
imp 5662 83
imp 5663 83
imp 436 5664
imp 5665 83
imp 5666 83
all 5667
imp 5668 83
imp 5669 83
all 5670
imp 5671 83
+ 437 1
= 5673 5
imp 5674 83
all 5675
imp 5676 83
imp 5672 5677
imp 613 5678
imp 4908 5679
all 5680
spec 2045 112 4198
spec 5681 17 5682
spec 5642 5 5683
spec 4898 112 4899
mp 4892 5685 4901
mp 2050 5686 4198
mp 2408 5684 5687
mp 2040 5688 4198
mp 2074 5689 4198
mp 5452 5596 5690
mp 5282 5582 5691
intro 5692
intro 5693
intro 5694
intro 5695
gen 5696
gen 5697
gen 5698
gen 5699
mp 2093 5278 5700
intro 5701
= 17 193
imp 5703 83
all 5704
spec 265 5 4198
mp 613 5706 4198
imp 625 5612
all 5708
all 5709
imp 5710 643
imp 5711 83
imp 5712 83
imp 436 5713
imp 5714 83
imp 5715 83
all 5716
imp 5717 83
imp 5718 83
all 5719
imp 5720 83
* 1 127
= 17 5722
imp 5723 83
imp 5721 5724
imp 5725 83
imp 5726 83
all 5727
= 169 336
imp 5729 83
all 5730
imp 5731 83
imp 5732 516
all 5733
all 5734
* 802 5
s 5736
= 334 5737
imp 5738 83
all 5739
imp 5740 83
* 1 5737
+ 5742 127
= 17 5743
imp 5744 83
all 5745
imp 5746 83
imp 5747 83
imp 5741 5748
imp 5749 83
imp 5750 83
imp 5735 5751
imp 5752 83
imp 5753 83
imp 436 5754
imp 5755 83
imp 5756 83
all 5757
imp 5758 83
imp 5759 83
all 5760
imp 5761 83
imp 442 5612
all 5763
all 5764
imp 5765 484
imp 5766 83
imp 5767 83
imp 436 5768
imp 5769 83
imp 5770 83
all 5771
imp 5772 83
imp 5773 83
all 5774
imp 5775 83
imp 499 5658
all 5777
all 5778
imp 5779 535
imp 5780 83
imp 5781 83
imp 436 5782
imp 5783 83
imp 5784 83
all 5785
imp 5786 83
imp 5787 83
all 5788
imp 5789 83
* 1 335
= 5 5791
imp 5792 83
imp 5790 5793
imp 5794 83
imp 5795 83
all 5796
imp 5797 83
imp 5776 5798
imp 442 5658
all 5800
all 5801
imp 5802 484
imp 5803 83
imp 5804 83
imp 436 5805
imp 5806 83
imp 5807 83
all 5808
imp 5809 83
imp 5810 83
all 5811
imp 5812 83
* 5 865
s 5814
+ 5815 1
= 5816 449
imp 5817 83
all 5818
imp 5819 83
+ 454 5814
= 127 5821
imp 5822 83
all 5823
imp 5824 83
imp 5825 83
imp 5820 5826
imp 5827 83
imp 314 5828
imp 499 5829
all 5830
all 5831
imp 5832 535
imp 5833 83
imp 5834 83
imp 436 5835
imp 5836 83
imp 5837 83
all 5838
imp 5839 83
imp 5840 83
all 5841
imp 5842 83
* 1 437
= 5 5844
imp 5845 83
imp 5843 5846
imp 5847 83
imp 5848 83
all 5849
imp 5850 83
imp 5813 5851
all 5852
spec 557 112 4198
spec 5853 1 5854
spec 5799 5 5855
= 169 335
imp 5857 83
all 5858
imp 5859 83
imp 5860 5612
all 5861
all 5862
* 272 5
s 5864
= 1679 5865
imp 5866 83
all 5867
imp 5868 83
* 1 5865
+ 5870 335
= 17 5871
imp 5872 83
all 5873
imp 5874 83
imp 5875 83
imp 5869 5876
imp 5877 83
imp 5878 83
imp 5863 5879
imp 5880 83
imp 5881 83
imp 436 5882
imp 5883 83
imp 5884 83
all 5885
imp 5886 83
imp 5887 83
all 5888
imp 5889 83
subst 5890 17 193 4198 4198
mp 5762 5856 5891
= 5587 112
imp 5893 83
all 5894
imp 5895 83
+ 1196 1
= 5897 112
imp 5898 83
all 5899
imp 5900 83
= 5587 1196
imp 5902 83
all 5903
imp 5904 83
= 5673 1680
imp 5906 83
all 5907
imp 5908 83
+ 1680 1
= 5910 5
imp 5911 83
all 5912
imp 5913 83
imp 5914 5677
imp 5909 5915
= 935 17
imp 5917 83
all 5918
imp 5919 83
= 935 5
imp 5921 83
all 5922
imp 5923 83
imp 108 5924
imp 5920 5925
all 5926
* 51 127
spec 125 127 4198
spec 5927 5928 5929
spec 5916 17 5930
= 127 5928
= 335 1
imp 5933 5677
spec 110 127 4198
spec 5934 5928 5935
= 1 1196
spec 56 127 4198
refl 5928
law 5939
subst 5937 5928 127 5938 5940
mp 5932 5936 5941
mp 5905 5931 5942
* 5 335
+ 5944 1
= 5945 112
imp 5946 83
all 5947
imp 5948 83
= 5897 5944
imp 5950 83
all 5951
imp 5952 83
* 17 437
= 5910 5954
imp 5955 83
all 5956
imp 5957 83
+ 5954 1
= 5959 5
imp 5960 83
all 5961
imp 5962 83
imp 5963 5914
imp 5958 5964
+ 1549 1
= 5966 17
imp 5967 83
all 5968
imp 5969 83
= 5966 5
imp 5971 83
all 5972
imp 5973 83
imp 108 5974
imp 5970 5975
all 5976
spec 125 5928 4198
spec 5977 5722 5978
spec 5965 17 5979
= 5587 335
imp 5981 83
all 5982
imp 5983 83
= 5910 69
imp 5985 83
all 5986
imp 5987 83
imp 5677 5988
imp 613 5989
+ 768 1
= 5991 148
imp 5992 83
all 5993
imp 5994 83
imp 108 5995
imp 2040 5996
all 5997
all 5998
spec 157 51 4198
spec 5999 1 6000
spec 5998 127 6001
spec 5990 127 6002
imp 5790 264
imp 625 5829
all 6005
all 6006
imp 6007 643
imp 6008 83
imp 6009 83
imp 436 6010
imp 6011 83
imp 6012 83
all 6013
imp 6014 83
imp 6015 83
all 6016
imp 6017 83
imp 6018 264
all 6019
spec 658 127 4198
mp 2694 6021 4198
spec 6020 5 6022
spec 6004 1 6023
mp 5721 6024 4198
mp 264 6003 6025
spec 86 127 4198
mp 5984 6026 6027
mp 5953 5980 6028
= 5722 17
= 5944 1
imp 6031 5963
spec 110 5722 4198
spec 6032 17 6033
= 1 112
refl 17
law 6036
subst 6035 17 5722 4198 6037
mp 6030 6034 6038
mp 5949 6029 6039
mp 5901 5943 6040
intro 6041
mp 5723 4198 4198
intro 6043
intro 6044
mp 5725 4198 6045
intro 6046
dne 6047
mp 5723 6042 6048
intro 6049
mp 5721 4198 4198
intro 6051
intro 6052
mp 5725 4198 6053
intro 6054
dne 6055
mp 5721 6050 6056
intro 6057
mp 5726 6058 4198
mp 5896 4198 6059
intro 6060
gen 6061
mp 5728 5892 6062
intro 6063
dne 6064
mp 5452 4198 6065
intro 6066
gen 6067
mp 5705 5707 6068
intro 6069
dne 6070
intro 6071
intro 6072
intro 6073
gen 6074
gen 6075
gen 6076
mp 2046 5702 6077
intro 6078
= 1343 2552
imp 6080 83
all 6081
imp 6082 83
+ 2557 228
= 826 6084
imp 6085 83
all 6086
imp 6087 83
imp 6088 83
imp 6083 6089
imp 6090 83
imp 6091 535
imp 6092 83
imp 6093 83
all 6094
imp 6095 83
imp 6096 83
all 6097
imp 6098 83
= 334 2434
imp 6100 83
all 6101
imp 6102 83
+ 2439 127
= 17 6104
imp 6105 83
all 6106
imp 6107 83
imp 6108 83
imp 6103 6109
imp 6110 83
imp 6111 83
imp 2764 6112
imp 6113 83
imp 6114 83
imp 436 6115
imp 6116 83
imp 6117 83
all 6118
imp 6119 83
imp 6120 83
all 6121
imp 6122 83
+ 127 732
* 6124 6124
+ 6125 127
+ 51 6126
* 6127 6127
+ 6128 51
+ 1 6129
* 6130 6130
+ 6131 1
= 17 6132
imp 6133 83
imp 726 6134
imp 6135 83
imp 6136 83
imp 6123 6137
imp 6138 83
imp 6139 83
all 6140
imp 6141 83
imp 6142 83
all 6143
imp 6144 83
imp 6099 6145
imp 2101 6146
imp 1815 6147
imp 2116 643
imp 6149 83
imp 6150 83
all 6151
imp 6152 83
imp 6153 83
all 6154
imp 6155 83
imp 6156 754
imp 666 6157
imp 2400 6158
all 6159
= 467 2649
imp 6161 83
all 6162
imp 6163 83
+ 2654 112
= 826 6165
imp 6166 83
all 6167
imp 6168 83
imp 6169 83
imp 6164 6170
imp 6171 83
imp 819 2666
imp 6173 83
imp 6174 83
all 6175
imp 6176 83
imp 6177 83
all 6178
imp 6179 83
imp 6180 83
imp 6172 6181
imp 6182 83
imp 6183 83
imp 2647 6184
imp 6185 83
imp 6186 83
imp 2565 6187
imp 6188 83
imp 6189 83
imp 2549 6190
imp 6191 83
= 169 2695
imp 6193 83
all 6194
imp 6195 83
imp 2427 643
imp 6197 83
imp 6198 83
all 6199
imp 6200 83
imp 6201 83
all 6202
imp 6203 83
imp 670 3282
all 6205
all 6206
imp 6207 706
imp 6208 83
imp 6209 83
imp 436 6210
imp 6211 83
imp 6212 83
all 6213
imp 6214 83
imp 6215 83
all 6216
imp 6217 83
imp 6218 746
imp 6219 83
imp 6220 83
all 6221
imp 6222 83
imp 6223 83
all 6224
imp 6225 83
imp 6204 6226
imp 6196 6227
imp 6192 6228
all 6229
all 6230
imp 1099 2846
imp 6232 83
imp 6233 83
all 6234
imp 6235 83
imp 6236 83
all 6237
imp 6238 83
= 334 2103
imp 6240 83
all 6241
imp 6242 83
+ 2108 127
= 661 6244
imp 6245 83
all 6246
imp 6247 83
imp 6248 83
imp 6243 6249
imp 6250 83
= 467 2950
imp 6252 83
all 6253
imp 6254 83
+ 2955 112
= 661 6256
imp 6257 83
all 6258
imp 6259 83
imp 6260 83
imp 6255 6261
imp 6262 83
imp 819 2967
imp 6264 83
imp 6265 83
all 6266
imp 6267 83
imp 6268 83
all 6269
imp 6270 83
imp 6271 83
imp 6263 6272
imp 6273 83
imp 6274 83
imp 2948 6275
imp 6276 83
imp 6277 83
imp 6251 6278
imp 6279 83
imp 6280 83
imp 6239 6281
imp 6282 83
imp 6283 4371
all 6284
all 6285
all 6286
imp 1099 3090
imp 6288 83
imp 6289 83
all 6290
imp 6291 83
imp 6292 83
all 6293
imp 6294 83
= 865 1203
imp 6296 83
all 6297
imp 6298 83
imp 6299 83
imp 1201 6300
imp 6301 83
= 863 1222
imp 6303 83
all 6304
imp 6305 83
imp 6306 83
imp 1220 6307
imp 6308 83
= 863 1237
imp 6310 83
all 6311
imp 6312 83
imp 6313 83
imp 1235 6314
imp 6315 83
imp 6316 3187
imp 6309 6317
imp 3115 6318
all 6319
all 6320
all 6321
* 1140 335
s 6323
= 467 6324
imp 6325 83
all 6326
imp 6327 83
* 1 6324
+ 6329 112
= 865 6330
imp 6331 83
all 6332
imp 6333 83
imp 6334 83
imp 6328 6335
imp 6336 83
imp 6337 4395
imp 6338 83
imp 6339 83
imp 6322 6340
imp 6341 83
imp 6342 83
imp 6302 6343
imp 6344 83
imp 6345 83
imp 6295 6346
imp 6347 83
= 914 1556
imp 6349 83
all 6350
imp 6351 83
imp 6352 83
imp 1554 6353
imp 6354 83
imp 6355 643
imp 6356 83
imp 6357 83
all 6358
imp 6359 83
imp 6360 83
all 6361
imp 6362 83
imp 6363 1665
imp 1626 6364
imp 6348 6365
all 6366
all 6367
all 6368
all 6369
imp 1244 3447
imp 1229 6371
imp 3375 6372
all 6373
all 6374
all 6375
* 915 335
s 6377
= 467 6378
imp 6379 83
all 6380
imp 6381 83
* 1 6378
+ 6383 112
= 437 6384
imp 6385 83
all 6386
imp 6387 83
imp 6388 83
imp 6382 6389
imp 6390 83
imp 6391 4461
imp 6392 83
imp 6393 83
imp 6376 6394
imp 6395 83
imp 6396 83
imp 1210 6397
imp 6398 83
imp 6399 83
imp 4428 6400
imp 6401 83
imp 1571 2253
imp 2215 6403
imp 6402 6404
all 6405
all 6406
all 6407
all 6408
all 6409
imp 1244 3671
imp 1229 6411
imp 1214 6412
all 6413
all 6414
all 6415
imp 1308 4546
imp 6417 83
imp 6418 83
imp 6416 6419
imp 6420 83
imp 6421 83
imp 1210 6422
imp 6423 83
imp 6424 83
imp 4495 6425
imp 6426 83
imp 1571 2536
imp 825 6428
imp 6427 6429
all 6430
all 6431
all 6432
all 6433
all 6434
all 6435
imp 1144 3809
all 6437
all 6438
imp 6439 83
imp 1099 6440
imp 6441 83
imp 6442 83
all 6443
imp 6444 83
imp 6445 83
all 6446
imp 6447 83
imp 6448 1330
imp 6449 83
imp 1548 4630
imp 6450 6451
all 6452
all 6453
all 6454
all 6455
all 6456
all 6457
all 6458
mp 2023 4198 4198
intro 6460
intro 6461
mp 2025 4198 6462
intro 6463
dne 6464
mp 2020 4198 4198
intro 6466
intro 6467
mp 2022 6465 6468
intro 6469
dne 6470
mp 2017 4198 4198
intro 6472
intro 6473
mp 2019 6471 6474
intro 6475
dne 6476
mp 1621 4198 4198
intro 6478
intro 6479
mp 2016 6477 6480
intro 6481
dne 6482
spec 1620 500 6483
spec 6459 443 6484
spec 6436 437 6485
spec 6410 335 6486
spec 6370 127 6487
spec 6287 112 6488
spec 6231 17 6489
spec 6160 5 6490
spec 6148 1 6491
intro 6492
gen 6493
gen 6494
gen 6495
gen 6496
gen 6497
gen 6498
gen 6499
gen 6500
gen 6501
mp 2036 6079 6502
intro 6503
imp 495 264
all 6505
imp 656 6506
all 6507
imp 605 264
all 6509
ind 656
= 1 5
imp 562 463
all 6513
all 6514
imp 6515 594
imp 6516 83
imp 6517 83
imp 436 6518
imp 6519 83
imp 6520 83
all 6521
imp 6522 83
imp 6523 83
all 6524
imp 6525 83
imp 6526 606
spec 608 5 4198
spec 6527 1 6528
mp 605 6529 4198
subst 6512 1 51 6530 5389
spec 86 51 4198
subst 264 51 1 6531 6532
intro 6533
gen 6534
mp 6510 6511 6535
imp 1336 516
all 6537
all 6538
* 1820 5
s 6540
= 467 6541
imp 6542 83
all 6543
imp 6544 83
* 1 6541
+ 6546 112
= 17 6547
imp 6548 83
all 6549
imp 6550 83
imp 6551 83
imp 6545 6552
imp 6553 83
imp 6554 83
imp 6539 6555
imp 6556 83
imp 6557 83
imp 436 6558
imp 6559 83
imp 6560 83
all 6561
imp 6562 83
imp 6563 83
all 6564
imp 6565 83
= 5 5722
imp 6567 83
imp 5639 6568
imp 6569 83
imp 6570 83
all 6571
imp 6572 83
imp 6566 6573
all 5799
spec 557 17 4198
spec 6575 5 6576
spec 6574 1 6577
mp 495 6578 4198
= 1 17
mp 548 4198 4198
intro 6581
intro 6582
mp 550 4198 6583
intro 6584
dne 6585
refl 5
law 6587
subst 6580 5 547 6586 6588
spec 620 1 4198
spec 619 112 6590
imp 5639 264
spec 6592 1 4198
mp 546 4198 4198
intro 6594
intro 6595
mp 550 4198 6596
intro 6597
dne 6598
mp 546 6593 6599
mp 264 6591 6600
mp 2408 6601 4198
subst 264 547 5 6589 6602
mp 613 4198 6603
intro 6604
gen 6605
mp 553 6579 6606
intro 6607
dne 6608
intro 6609
gen 6610
intro 6611
gen 6612
mp 6508 6536 6613
intro 6614
gen 6615
mp 659 6504 6616
intro 6617
* 51 51
+ 6619 1
= 6620 69
imp 6621 83
all 6622
imp 6623 83
= 260 6619
imp 6625 83
all 6626
imp 6627 83
= 6620 5
imp 6629 83
all 6630
imp 6631 83
imp 6632 264
imp 6628 6633
spec 4885 6619 4886
spec 6634 59 6635
= 51 6619
= 51 1
imp 6638 264
spec 110 51 4198
spec 6639 6619 6640
= 1 6619
spec 56 51 4198
refl 6619
law 6644
subst 6642 6619 51 6643 6645
mp 6637 6641 6646
mp 6628 6636 6647
= 6620 148
imp 6649 83
all 6650
imp 6651 83
imp 264 6652
imp 2040 6653
* 127 5
= 5991 6655
imp 6656 83
all 6657
imp 6658 83
imp 108 6659
imp 2408 6660
all 6661
spec 5999 5 6000
spec 6662 51 6663
spec 6654 1 6664
mp 613 6665 4198
mp 264 6666 4198
mp 6624 6648 6667
intro 6668
intro 6669
gen 6670
gen 6671
mp 621 6618 6672
intro 6673
= 334 769
imp 6675 83
all 6676
imp 6677 83
+ 774 127
= 112 6679
imp 6680 83
all 6681
imp 6682 83
imp 6683 83
imp 6678 6684
imp 6685 83
imp 782 5132
imp 6686 6687
* 51 112
s 6689
= 169 6690
imp 6691 83
all 6692
imp 6693 83
* 1 6690
+ 6695 17
= 127 6696
imp 6697 83
all 6698
imp 6699 83
imp 6700 83
imp 6694 6701
imp 6702 83
= 7 6690
imp 6704 83
all 6705
imp 6706 83
+ 6695 5
= 127 6708
imp 6709 83
all 6710
imp 6711 83
imp 6712 83
imp 6707 6713
imp 6714 83
imp 6715 104
imp 6703 6716
all 6717
= 437 393
imp 6719 83
all 6720
imp 6721 83
imp 6722 83
imp 391 6723
imp 6724 83
= 437 405
imp 6726 83
all 6727
imp 6728 83
imp 6729 83
imp 404 6730
imp 6731 83
imp 6732 104
imp 6725 6733
all 6734
all 6735
all 6736
spec 418 5 4198
spec 6737 1 6738
spec 416 0 6739
spec 6718 17 6740
spec 6688 51 6741
mp 593 6742 4198
mp 436 6743 4198
intro 6744
mp 593 4198 4198
intro 6746
intro 6747
mp 595 4198 6748
intro 6749
dne 6750
mp 593 6745 6751
intro 6752
mp 581 4198 4198
intro 6754
intro 6755
mp 595 4198 6756
intro 6757
dne 6758
mp 581 6753 6759
intro 6760
mp 596 4198 4198
intro 6762
intro 6763
mp 598 4198 6764
intro 6765
dne 6766
mp 596 6761 6767
intro 6768
mp 436 4198 4198
intro 6770
intro 6771
mp 598 4198 6772
intro 6773
dne 6774
mp 436 6769 6775
intro 6776
mp 599 6777 4198
mp 4748 4198 6778
intro 6779
gen 6780
mp 601 4198 6781
intro 6782
dne 6783
mp 4222 4198 6784
intro 6785
gen 6786
mp 604 4198 6787
intro 6788
dne 6789
intro 6790
gen 6791
gen 6792
mp 609 6674 6793
intro 6794
imp 5639 5724
imp 6796 83
imp 6797 83
all 6798
imp 6799 83
imp 2745 5658
all 6801
all 6802
imp 6803 4296
imp 6804 83
imp 6805 83
imp 436 6806
imp 6807 83
imp 6808 83
all 6809
imp 6810 83
imp 6811 83
all 6812
imp 6813 83
= 112 5791
imp 6815 83
imp 6814 6816
imp 6817 83
imp 6818 83
all 6819
imp 6820 83
= 7 1085
imp 6822 83
all 6823
imp 6824 83
+ 1090 5
= 112 6826
imp 6827 83
all 6828
imp 6829 83
imp 6830 83
imp 6825 6831
imp 6832 83
imp 6833 83
all 6834
= 335 307
imp 6836 83
all 6837
imp 6838 83
imp 6839 83
imp 296 6840
imp 6841 83
imp 6842 83
all 6843
imp 6844 83
all 6845
spec 324 5 4198
spec 6846 1 6847
spec 322 112 6848
imp 4232 5829
all 6850
all 6851
= 467 2716
imp 6853 83
all 6854
imp 6855 83
+ 2721 112
= 17 6857
imp 6858 83
all 6859
imp 6860 83
imp 6861 83
imp 6856 6862
imp 6863 83
imp 6864 83
imp 6852 6865
imp 6866 83
imp 6867 83
imp 436 6868
imp 6869 83
imp 6870 83
all 6871
imp 6872 83
imp 6873 83
all 6874
imp 6875 83
= 127 5844
imp 6877 83
imp 6876 6878
imp 6879 83
imp 6880 83
all 6881
imp 6882 83
spec 6881 1 4198
= 127 429
imp 6885 83
all 6886
imp 6887 83
imp 6888 83
imp 427 6889
imp 6890 83
= 437 307
imp 6892 83
all 6893
imp 6894 83
imp 6895 83
imp 296 6896
imp 6897 83
= 437 5604
imp 6899 83
all 6900
imp 6901 83
imp 6902 83
imp 5603 6903
imp 6904 83
imp 6898 6905
imp 670 6906
all 6907
all 6908
= 169 692
imp 6910 83
all 6911
imp 6912 83
+ 697 17
= 127 6914
imp 6915 83
all 6916
imp 6917 83
imp 6918 83
imp 6913 6919
imp 6920 83
imp 6921 83
imp 6909 6922
imp 6923 83
imp 6924 83
imp 6891 6925
imp 6926 83
imp 6927 83
all 6928
imp 6929 83
spec 6812 17 4198
= 421 769
imp 6932 83
all 6933
imp 6934 83
+ 774 51
= 112 6936
imp 6937 83
all 6938
imp 6939 83
imp 6940 83
imp 6935 6941
imp 6942 83
* 168 127
s 6944
= 7 6945
imp 6946 83
all 6947
imp 6948 83
* 1 6945
+ 6950 5
= 335 6951
imp 6952 83
all 6953
imp 6954 83
imp 6955 83
imp 6949 6956
imp 6957 83
* 447 127
s 6959
= 503 6960
imp 6961 83
all 6962
imp 6963 83
* 1 6960
+ 6965 501
= 335 6966
imp 6967 83
all 6968
imp 6969 83
imp 6970 83
imp 6964 6971
imp 6972 83
imp 6958 6973
imp 499 6974
all 6975
all 6976
imp 6977 6834
imp 6978 83
imp 6979 83
imp 6943 6980
imp 6981 83
spec 6928 5 4198
mp 6943 4198 4198
= 467 1337
imp 6985 83
all 6986
imp 6987 83
= 7 788
imp 6989 83
all 6990
imp 6991 83
+ 793 5
= 437 6993
imp 6994 83
all 6995
imp 6996 83
imp 6997 83
imp 6992 6998
imp 6999 83
= 5599 804
imp 7001 83
all 7002
imp 7003 83
+ 809 5597
= 437 7005
imp 7006 83
all 7007
imp 7008 83
imp 7009 83
imp 7004 7010
imp 7011 83
imp 7000 7012
imp 6988 7013
* 168 437
s 7015
= 7 7016
imp 7017 83
all 7018
imp 7019 83
* 1 7016
+ 7021 5
= 443 7022
imp 7023 83
all 7024
imp 7025 83
imp 7026 83
imp 7020 7027
imp 7028 83
* 447 437
s 7030
= 5645 7031
imp 7032 83
all 7033
imp 7034 83
* 1 7031
+ 7036 5643
= 443 7037
imp 7038 83
all 7039
imp 7040 83
imp 7041 83
imp 7035 7042
imp 7043 83
imp 7029 7044
imp 1819 7045
all 7046
spec 7047 5 4198
spec 7014 1 7048
= 935 1293
imp 7050 83
all 7051
imp 7052 83
+ 500 1
= 7054 5
imp 7055 83
all 7056
imp 7057 83
= 467 5
imp 7059 83
all 7060
imp 7061 83
imp 7058 7062
imp 786 7063
= 334 17
imp 7065 83
all 7066
imp 7067 83
= 334 5
imp 7069 83
all 7070
imp 7071 83
imp 108 7072
imp 7068 7073
all 7074
spec 125 6 4198
spec 7075 437 7076
spec 7064 438 7077
mp 499 7078 4198
spec 102 437 4198
mp 7053 7079 7080
mp 1336 7049 7081
mp 6958 7082 4198
intro 7083
intro 7084
gen 7085
gen 7086
mp 6977 4198 7087
mp 6833 7088 4198
intro 7089
mp 6979 6984 7090
intro 7091
mp 6982 6983 7092
intro 7093
mp 6930 6931 7094
intro 7095
mp 6814 4198 7096
* 1820 17
s 7098
= 565 7099
imp 7100 83
all 7101
imp 7102 83
* 1 7099
+ 7104 563
= 112 7105
imp 7106 83
all 7107
imp 7108 83
imp 7109 83
imp 7103 7110
imp 7111 83
= 334 7099
imp 7113 83
all 7114
imp 7115 83
+ 7104 127
= 112 7117
imp 7118 83
all 7119
imp 7120 83
imp 7121 83
imp 7116 7122
imp 7123 83
s 438
* 7125 112
s 7126
= 1679 7127
imp 7128 83
all 7129
imp 7130 83
* 1 7127
+ 7132 335
= 127 7133
imp 7134 83
all 7135
imp 7136 83
imp 7137 83
imp 7131 7138
imp 7139 83
= 7 7127
imp 7141 83
all 7142
imp 7143 83
+ 7132 5
= 127 7145
imp 7146 83
all 7147
imp 7148 83
imp 7149 83
imp 7144 7150
imp 7151 83
imp 7152 4789
imp 7140 7153
s 1293
* 7155 127
s 7156
= 169 7157
imp 7158 83
all 7159
imp 7160 83
* 1 7157
+ 7162 17
= 335 7163
imp 7164 83
all 7165
imp 7166 83
imp 7167 83
imp 7161 7168
imp 7169 83
= 7 7157
imp 7171 83
all 7172
imp 7173 83
+ 7162 5
= 335 7175
imp 7176 83
all 7177
imp 7178 83
imp 7179 83
imp 7174 7180
imp 7181 83
imp 7182 104
imp 7170 7183
all 7184
imp 7000 104
imp 801 7186
all 7187
all 7188
= 443 393
imp 7190 83
all 7191
imp 7192 83
imp 7193 83
imp 391 7194
imp 7195 83
= 443 405
imp 7197 83
all 7198
imp 7199 83
imp 7200 83
imp 404 7201
imp 7202 83
imp 7203 104
imp 7196 7204
all 7205
all 7206
all 7207
spec 418 17 4198
spec 7208 5 7209
spec 7189 333 7210
spec 7185 112 7211
spec 7154 5791 7212
mp 7124 7213 4198
= 1679 336
imp 7215 83
all 7216
imp 7217 83
= 2267 438
imp 7219 83
all 7220
imp 7221 83
* 438 112
s 7223
= 7 7224
imp 7225 83
all 7226
imp 7227 83
* 1 7224
+ 7229 5
= 127 7230
imp 7231 83
all 7232
imp 7233 83
imp 7234 83
imp 7228 7235
imp 7236 83
= 446 7127
imp 7238 83
all 7239
imp 7240 83
+ 7132 444
= 127 7242
imp 7243 83
all 7244
imp 7245 83
imp 7246 83
imp 7241 7247
imp 7248 83
imp 7237 7249
imp 7222 7250
imp 1336 6974
all 7252
spec 7253 127 4198
spec 7251 1 7254
spec 86 333 4198
mp 7218 7255 7256
mp 6833 7257 4198
mp 7112 7214 7258
mp 6815 7097 7259
intro 7260
mp 6818 6884 7261
intro 7262
mp 6883 4198 7263
intro 7264
gen 7265
mp 6835 6849 7266
intro 7267
dne 7268
intro 7269
mp 483 4198 4198
intro 7271
intro 7272
mp 485 4198 7273
intro 7274
dne 7275
mp 483 7270 7276
intro 7277
mp 466 4198 4198
intro 7279
intro 7280
mp 485 4198 7281
intro 7282
dne 7283
mp 466 7278 7284
intro 7285
mp 486 4198 4198
intro 7287
intro 7288
mp 488 4198 7289
intro 7290
dne 7291
mp 486 7286 7292
intro 7293
mp 488 4198 6772
intro 7295
dne 7296
mp 436 7294 7297
intro 7298
mp 489 7299 4198
mp 6821 4198 7300
intro 7301
gen 7302
mp 491 4198 7303
intro 7304
dne 7305
mp 6800 4198 7306
intro 7307
gen 7308
mp 494 4198 7309
intro 7310
dne 7311
intro 7312
gen 7313
gen 7314
gen 7315
mp 558 6795 7316
intro 7317
* 387 1
+ 7319 5
= 7320 335
imp 7321 83
all 7322
imp 7323 83
imp 7324 83
imp 404 7325
imp 7326 83
+ 7319 17
= 7328 335
imp 7329 83
all 7330
imp 7331 83
imp 7332 83
imp 391 7333
imp 7334 83
* 333 335
s 7336
= 467 7337
imp 7338 83
all 7339
imp 7340 83
* 7337 1
+ 7342 112
= 7343 437
imp 7344 83
all 7345
imp 7346 83
imp 7347 83
imp 7341 7348
imp 7349 83
= 7 7337
imp 7351 83
all 7352
imp 7353 83
+ 7342 5
= 7355 437
imp 7356 83
all 7357
imp 7358 83
imp 7359 83
imp 7354 7360
imp 7361 83
imp 7362 251
imp 7350 7363
* 336 437
s 7365
= 169 7366
imp 7367 83
all 7368
imp 7369 83
* 7366 1
+ 7371 17
= 7372 443
imp 7373 83
all 7374
imp 7375 83
imp 7376 83
imp 7370 7377
imp 7378 83
= 7 7366
imp 7380 83
all 7381
imp 7382 83
+ 7371 5
= 7384 443
imp 7385 83
all 7386
imp 7387 83
imp 7388 83
imp 7383 7389
imp 7390 83
imp 7391 104
imp 7379 7392
all 7393
= 360 500
imp 7395 83
all 7396
imp 7397 83
imp 7398 83
imp 359 7399
imp 7400 83
= 278 500
imp 7402 83
all 7403
imp 7404 83
imp 7405 83
imp 276 7406
imp 7407 83
imp 7408 104
imp 7401 7409
all 7410
all 7411
spec 379 127 4198
spec 7412 291 7413
spec 7394 5 7414
spec 7364 1 7415
* 1 7337
+ 7417 5
= 437 7418
imp 7419 83
all 7420
imp 7421 83
imp 7422 83
imp 7354 7423
imp 7424 83
imp 7425 7362
* 7016 1
+ 7427 5
= 7428 443
imp 7429 83
all 7430
imp 7431 83
imp 7432 83
imp 7020 7433
imp 7434 83
imp 7029 7435
all 7436
= 500 307
imp 7438 83
all 7439
imp 7440 83
imp 7441 83
imp 296 7442
imp 7443 83
= 298 500
imp 7445 83
all 7446
imp 7447 83
imp 7448 83
imp 296 7449
imp 7450 83
imp 7444 7451
all 7452
all 7453
spec 384 127 4198
spec 7454 112 7455
spec 7437 17 7456
spec 7426 5 7457
mp 400 7458 4198
mp 7335 7416 7459
spec 7426 1 7457
mp 412 7461 4198
mp 7327 7460 7462
intro 7463
intro 7464
gen 7465
gen 7466
gen 7467
gen 7468
gen 7469
mp 419 7318 7470
intro 7471
mp 296 4198 4198
intro 7473
intro 7474
mp 313 4198 7475
intro 7476
dne 7477
mp 296 4198 7478
mp 311 4198 4198
intro 7480
intro 7481
mp 313 4198 7482
intro 7483
dne 7484
spec 7330 1 4198
* 387 5
+ 7487 17
= 7488 1
subst 4819 127 307 4198 4821
= 7488 42
= 7319 392
spec 66 292 4198
spec 7492 1 7493
refl 298
law 7495
subst 7491 297 306 7494 7496
subst 7489 307 127 7490 7497
mp 299 7486 7498
intro 7499
mp 7332 4198 7500
intro 7501
gen 7502
mp 310 7485 7503
intro 7504
dne 7505
mp 302 7479 7506
intro 7507
intro 7508
gen 7509
gen 7510
gen 7511
gen 7512
mp 385 7472 7513
intro 7514
imp 346 83
all 7516
= 112 17
+ 341 17
= 342 7519
+ 1 127
+ 1 112
= 7521 7522
= 127 112
imp 7523 7524
+ 1 335
= 7526 13
imp 7527 5141
all 7528
spec 46 112 4198
spec 7529 17 7530
spec 7525 341 7531
+ 1084 127
= 7533 1
* 336 1
+ 7535 112
+ 1084 112
= 7536 7537
imp 4994 251
imp 121 7539
spec 214 5 4198
spec 7540 1 7541
= 467 336
imp 7543 83
all 7544
imp 7545 83
= 334 438
imp 7547 83
all 7548
imp 7549 83
+ 520 112
= 7551 437
+ 7535 127
= 7553 437
imp 7554 204
imp 7552 7555
imp 7550 7556
= 1679 1293
imp 7558 83
all 7559
imp 7560 83
+ 691 127
= 7562 443
* 438 1
+ 7564 335
= 7565 443
imp 7566 204
imp 7563 7567
imp 7561 7568
all 7569
= 2267 1337
imp 7571 83
all 7572
imp 7573 83
+ 2433 335
= 7575 500
* 1293 1
+ 7577 17
= 7578 500
imp 7579 204
imp 7576 7580
imp 7574 7581
all 7582
all 7583
= 334 827
imp 7585 83
all 7586
imp 7587 83
+ 2715 112
= 7589 826
* 1337 1
+ 7591 17
= 7592 826
imp 7593 204
imp 7590 7594
imp 7588 7595
all 7596
all 7597
all 7598
= 342 661
= 345 661
imp 7601 204
imp 7600 7602
imp 340 7603
all 7604
all 7605
all 7606
all 7607
spec 354 335 4198
spec 7608 127 7609
spec 7599 17 7610
spec 7584 112 7611
spec 7570 1 7612
spec 7557 5 7613
mp 7546 7614 4198
mp 346 7615 4198
mp 343 7616 4198
mp 108 7542 7617
= 1679 438
imp 7619 83
all 7620
imp 7621 83
= 7533 437
= 7536 437
imp 7624 4994
imp 7623 7625
imp 7622 7626
= 2267 1293
imp 7628 83
all 7629
imp 7630 83
+ 691 335
= 7632 443
+ 7564 127
= 7634 443
imp 7635 204
imp 7633 7636
imp 7631 7637
all 7638
= 2550 1337
imp 7640 83
all 7641
imp 7642 83
+ 2433 437
= 7644 500
imp 7645 7580
imp 7643 7646
all 7647
all 7648
spec 7599 112 7610
spec 7649 17 7650
spec 7639 5 7651
spec 7627 1 7652
mp 340 7653 4198
mp 343 7654 4198
mp 346 7655 4198
mp 204 7618 7656
subst 6580 5 1 7657 6588
subst 6512 1 5 7658 5389
refl 7519
law 7660
subst 7538 5 1 7659 7661
= 1 7551
refl 345
law 7664
subst 7663 345 335 4198 7665
subst 1511 345 7519 7662 7666
subst 7534 335 7519 7667 4198
mp 7520 7532 7668
mp 7518 4198 7669
intro 7670
gen 7671
mp 7517 4198 7672
intro 7673
dne 7674
mp 37 4198 7675
intro 7676
gen 7677
mp 363 4198 7678
intro 7679
dne 7680
intro 7681
mp 371 4198 4198
intro 7683
intro 7684
mp 373 4198 7685
intro 7686
dne 7687
mp 371 7682 7688
intro 7689
mp 276 4198 4198
intro 7691
intro 7692
mp 373 4198 7693
intro 7694
dne 7695
mp 276 7690 7696
intro 7697
mp 374 7698 4198
intro 7699
mp 364 4198 4198
intro 7701
intro 7702
mp 366 4198 7703
intro 7704
dne 7705
mp 364 7700 7706
intro 7707
mp 359 4198 4198
intro 7709
intro 7710
mp 366 4198 7711
intro 7712
dne 7713
mp 359 7708 7714
intro 7715
mp 367 7716 4198
intro 7717
intro 7718
gen 7719
gen 7720
gen 7721
gen 7722
mp 380 7515 7723
intro 7724
s 7533
+ 7726 1
= 7727 7533
imp 7728 83
all 7729
imp 7730 83
spec 181 342 4198
+ 7551 1
= 7733 7533
imp 7734 83
all 7735
imp 7736 83
= 7727 7551
imp 7738 83
all 7739
imp 7740 83
+ 7223 335
s 7742
+ 7743 1
* 438 17
+ 7745 127
= 7744 7746
imp 7747 83
all 7748
imp 7749 83
+ 7746 1
= 7751 5
imp 7752 83
all 7753
imp 7754 83
= 7744 5
imp 7756 83
all 7757
imp 7758 83
imp 7755 7759
imp 7750 7760
* 1293 127
+ 7762 437
s 7763
+ 7764 1
= 7765 17
imp 7766 83
all 7767
imp 7768 83
= 7765 5
imp 7770 83
all 7771
imp 7772 83
imp 108 7773
imp 7769 7774
all 7775
s 342
spec 125 7777 4198
spec 7776 345 7778
spec 7761 342 7779
+ 1084 336
+ 7781 1
= 7782 7551
imp 7783 83
all 7784
imp 7785 83
= 7727 7781
imp 7787 83
all 7788
imp 7789 83
+ 7223 438
= 7744 7791
imp 7792 83
all 7793
imp 7794 83
+ 7791 1
= 7796 5
imp 7797 83
all 7798
imp 7799 83
imp 7800 7759
imp 7795 7801
+ 341 333
spec 7776 7803 7778
spec 7802 345 7804
+ 1084 333
+ 7806 1
= 7807 7781
imp 7808 83
all 7809
imp 7810 83
= 7727 7806
imp 7812 83
all 7813
imp 7814 83
+ 7223 336
= 7744 7816
imp 7817 83
all 7818
imp 7819 83
+ 7816 1
= 7821 5
imp 7822 83
all 7823
imp 7824 83
imp 7825 7759
imp 7820 7826
+ 341 272
spec 7776 7828 7778
spec 7827 7803 7829
= 7777 7828
= 7726 1
imp 7832 7759
spec 110 7777 4198
spec 7833 7828 7834
= 1 7806
addS 341 112
law 7837
refl 7828
law 7839
subst 7836 7828 7777 7838 7840
mp 7831 7835 7841
mp 7815 7830 7842
+ 1084 1
= 7844 1084
imp 7845 83
all 7846
imp 7847 83
+ 7223 1
= 7849 7223
imp 7850 83
all 7851
imp 7852 83
= 1679 5
imp 7854 83
all 7855
imp 7856 83
+ 7223 5
= 7821 7858
imp 7859 83
all 7860
imp 7861 83
imp 7857 7862
imp 7853 7863
+ 7762 1
= 7865 7762
imp 7866 83
all 7867
imp 7868 83
+ 7762 17
+ 7870 1
+ 7762 5
= 7871 7872
imp 7873 83
all 7874
imp 7875 83
imp 108 7876
imp 7869 7877
all 7878
* 1337 335
+ 7880 1
= 7881 112
imp 7882 83
all 7883
imp 7884 83
+ 7880 17
+ 7886 1
= 7887 135
imp 7888 83
all 7889
imp 7890 83
imp 108 7891
imp 7885 7892
all 7893
all 7894
spec 144 341 4198
spec 7895 341 7896
spec 7879 272 7897
spec 7864 333 7898
spec 86 341 4198
mp 7848 7899 7900
mp 340 7901 4198
mp 7811 7843 7902
mp 7790 7805 7903
+ 520 1
= 7905 7551
imp 7906 83
all 7907
imp 7908 83
= 7782 520
imp 7910 83
all 7911
imp 7912 83
= 7796 7745
imp 7914 83
all 7915
imp 7916 83
+ 7745 1
= 7918 5
imp 7919 83
all 7920
imp 7921 83
imp 7922 7800
imp 7917 7923
+ 7762 1293
+ 7925 1
= 7926 17
imp 7927 83
all 7928
imp 7929 83
= 7926 5
imp 7931 83
all 7932
imp 7933 83
imp 108 7934
imp 7930 7935
all 7936
spec 125 7803 4198
spec 7937 344 7938
spec 7924 345 7939
* 336 168
+ 7941 1
= 7942 520
imp 7943 83
all 7944
imp 7945 83
= 7782 7941
imp 7947 83
all 7948
imp 7949 83
* 438 272
= 7796 7951
imp 7952 83
all 7953
imp 7954 83
+ 7951 1
= 7956 5
imp 7957 83
all 7958
imp 7959 83
imp 7960 7800
imp 7955 7961
* 333 6
spec 7937 7963 7938
spec 7962 344 7964
= 7803 7963
= 7781 1
imp 7967 7800
spec 110 7803 4198
spec 7968 7963 7969
= 1 7941
mulS 333 5
law 7972
refl 7963
law 7974
subst 7971 7963 7803 7973 7975
mp 7966 7970 7976
mp 7950 7965 7977
= 7956 691
imp 7979 83
all 7980
imp 7981 83
imp 7062 7982
imp 7222 7983
= 2550 1293
imp 7985 83
all 7986
imp 7987 83
* 1293 17
+ 7989 1
= 7990 2433
imp 7991 83
all 7992
imp 7993 83
imp 108 7994
imp 7988 7995
all 7996
= 2855 112
imp 7998 83
all 7999
imp 8000 83
* 1337 17
+ 8002 1
= 8003 148
imp 8004 83
all 8005
imp 8006 83
imp 108 8007
imp 8001 8008
all 8009
all 8010
spec 157 333 4198
spec 8011 333 8012
spec 7997 6 8013
spec 7984 1 8014
mp 7218 8015 7256
mp 186 8016 4198
mp 7946 7978 8017
mp 7913 7940 8018
= 345 345
spec 7907 17 4198
mp 8020 8021 7665
intro 8022
mp 7909 8019 8023
mp 7786 7904 8024
mp 7741 7780 8025
= 345 342
= 7551 1
imp 8028 7755
spec 110 345 4198
spec 8029 342 8030
= 1 7533
refl 342
law 8033
subst 8032 342 335 4198 8034
subst 8028 335 342 8035 4198
mp 8027 8031 8036
mp 7737 8026 8037
mp 7731 7732 8038
intro 8039
imp 204 83
spec 331 1 4198
spec 330 5 8042
mp 8041 8043 4198
mp 186 8040 8044
intro 8045
dne 8046
intro 8047
intro 8048
intro 8049
gen 8050
gen 8051
gen 8052
gen 8053
gen 8054
gen 8055
mp 355 7725 8056
intro 8057
imp 6512 83
spec 210 1 4198
spec 209 5 8060
imp 121 83
imp 8062 4994
spec 206 5 4198
spec 8063 1 8064
mp 200 8065 4198
mp 204 8061 8066
spec 5366 1 5367
subst 6512 1 5 4198 5389
mp 104 8068 8069
mp 108 4198 8070
intro 8071
mp 8059 8067 8072
intro 8073
gen 8074
gen 8075
mp 332 8058 8076
intro 8077
imp 305 83
all 8079
= 7320 17
imp 8081 83
all 8082
imp 8083 83
imp 8084 83
imp 404 8085
imp 8086 83
imp 8087 83
all 8088
imp 8089 83
* 193 5
spec 289 8091 4198
spec 8090 17 8092
imp 412 83
all 8094
imp 8095 83
spec 8094 1 4198
imp 7327 412
* 1004 1
+ 8099 5
= 8100 437
imp 8101 83
all 8102
imp 8103 83
imp 8104 83
imp 1008 8105
imp 8106 83
imp 8107 1017
all 8108
= 298 443
imp 8110 83
all 8111
imp 8112 83
imp 8113 83
imp 296 8114
imp 8115 83
= 443 307
imp 8117 83
all 8118
imp 8119 83
imp 8120 83
imp 296 8121
imp 8122 83
imp 8116 8123
all 8124
all 8125
spec 318 112 4198
spec 8126 17 8127
spec 8109 5 8128
spec 8098 1 8129
mp 305 8130 4198
mp 314 8097 8131
intro 8132
mp 8096 4198 8133
intro 8134
gen 8135
mp 8080 8093 8136
intro 8137
dne 8138
gen 8139
gen 8140
gen 8141
mp 325 8078 8142
intro 8143
mp 304 4198 7475
intro 8145
dne 8146
mp 296 4198 8147
mp 302 4198 4198
intro 8149
intro 8150
mp 304 4198 8151
intro 8152
dne 8153
spec 395 1 4198
= 1 7488
subst 8156 298 127 4198 7496
subst 5933 298 307 7497 8157
mp 308 8155 8158
intro 8159
mp 397 4198 8160
intro 8161
gen 8162
mp 301 8154 8163
intro 8164
dne 8165
mp 311 8148 8166
intro 8167
intro 8168
gen 8169
gen 8170
gen 8171
gen 8172
mp 319 8144 8173
intro 8174
= 278 168
imp 8176 83
all 8177
imp 8178 83
imp 8179 83
imp 276 8180
imp 8181 83
imp 8182 83
all 8183
imp 8184 83
imp 288 8185
all 8186
= 7 168
imp 8188 83
all 8189
imp 8190 83
* 168 1
+ 8192 5
= 8193 0
imp 8194 83
all 8195
imp 8196 83
imp 8197 83
imp 8191 8198
imp 8199 83
imp 8200 83
all 8201
imp 8202 83
ind 288
+ 58 0
= 8205 0
imp 8206 83
all 8207
imp 8208 83
imp 8209 83
imp 270 8210
imp 8211 83
spec 8201 0 4198
spec 270 1 4198
mp 270 4198 8214
* 193 0
+ 8216 0
= 8217 0
spec 8207 0 4198
* 6 0
+ 8220 0
= 8221 1
mul0 193
law 8223
add0 8216
law 8225
subst 8222 8216 0 8224 8226
mp 8218 8219 8227
intro 8228
mp 8209 8215 8229
intro 8230
mp 8212 8213 8231
intro 8232
mp 8203 8204 8233
= 7 333
imp 8235 83
all 8236
imp 8237 83
+ 344 5
= 8239 272
imp 8240 83
all 8241
imp 8242 83
imp 8243 83
imp 8238 8244
imp 8245 83
imp 8246 83
all 8247
imp 8248 83
mp 282 4198 4198
intro 8250
intro 8251
mp 284 4198 8252
intro 8253
dne 8254
= 7 336
imp 8256 83
all 8257
imp 8258 83
+ 7535 5
= 8260 333
imp 8261 83
all 8262
imp 8263 83
imp 8264 83
imp 8259 8265
imp 8266 83
imp 8267 83
all 8268
imp 8269 83
= 6 272
imp 8271 83
+ 447 1
= 8273 333
imp 8274 83
all 8275
imp 8276 83
+ 344 168
= 8278 272
imp 8279 83
all 8280
imp 8281 83
imp 8282 83
imp 8277 8283
imp 8284 83
spec 8268 6 4198
= 169 333
imp 8287 83
all 8288
imp 8289 83
= 168 1
imp 8291 83
+ 802 1
= 8293 5
imp 8294 83
all 8295
imp 8296 83
imp 8292 8297
imp 7062 8298
spec 210 6 4198
spec 8299 272 8300
mp 8290 8301 4198
mp 8272 8302 4198
mp 8277 4198 8303
+ 277 6
= 8305 168
spec 8280 1 4198
+ 341 168
= 8308 1
s 278
s 7519
= 8311 193
refl 8310
law 8313
subst 8312 278 17 4198 8314
addS 277 5
law 8316
subst 8309 8310 168 8315 8317
mp 8306 8307 8318
intro 8319
mp 8282 8304 8320
intro 8321
mp 8285 8286 8322
intro 8323
mp 8270 4198 8324
intro 8325
= 260 333
imp 8327 83
all 8328
imp 8329 83
+ 344 0
= 8331 272
imp 8332 83
all 8333
imp 8334 83
imp 8335 83
imp 8330 8336
imp 8337 83
spec 8268 0 4198
spec 270 112 4198
mp 8330 4198 8340
* 272 193
+ 8342 0
= 8343 168
spec 8333 193 4198
+ 7963 0
= 8346 1
+ 277 272
= 7803 1
+ 64 1
+ 64 168
= 8350 8351
= 1 333
= 1 168
refl 6
law 8355
subst 8354 6 272 4198 8356
refl 272
law 8358
subst 8353 272 6 8357 8359
+ 58 6
refl 8361
law 8362
subst 8352 6 272 8360 8363
subst 8349 8305 168 8318 8364
mulS 272 1
law 8366
add0 8342
law 8368
subst 8347 8342 8348 8367 8369
subst 8347 8348 168 8365 8370
mp 8344 8345 8371
intro 8372
mp 8335 8341 8373
intro 8374
mp 8338 8339 8375
intro 8376
mp 8270 4198 8377
intro 8378
mp 8272 8326 8379
intro 8380
dne 8381
mp 8270 4198 8382
intro 8383
gen 8384
mp 281 8255 8385
intro 8386
dne 8387
intro 8388
mp 284 4198 7693
intro 8390
dne 8391
mp 276 8389 8392
mp 8249 4198 8393
intro 8394
gen 8395
mp 287 4198 8396
intro 8397
dne 8398
intro 8399
gen 8400
mp 8187 8234 8401
gen 8402
mp 290 8175 8403
intro 8404
imp 91 270
spec 175 0 4198
spec 8406 1 8407
spec 91 1 4198
mp 91 8408 8409
gen 8410
mp 271 8405 8411
intro 8412
spec 198 1 4198
= 0 1
imp 8415 83
imp 264 8416
spec 189 0 4198
spec 8417 1 8418
mp 264 8419 4198
subst 6512 1 0 4198 5389
mp 8415 8420 8421
intro 8422
mp 192 8414 8423
intro 8424
gen 8425
mp 266 8413 8426
intro 8427
mp 250 4198 4198
= 238 113
= 7522 13
imp 8431 250
= 7521 13
= 127 5
imp 8433 8434
all 8435
spec 46 17 4198
spec 8436 1 8437
spec 8432 112 8438
= 216 1
+ 127 5
= 13 8441
= 1 127
refl 112
law 8444
subst 8443 112 5 4198 8445
subst 6580 5 112 8446 6588
refl 113
law 8448
subst 8442 112 5 8447 8449
subst 8440 8 113 8450 4198
mp 8430 8439 8451
mp 251 8429 8452
intro 8453
intro 8454
+ 239 5
= 240 8456
= 7521 42
= 127 17
imp 8458 8459
spec 7529 5 7530
spec 8460 239 8461
* 1 1
+ 8463 17
+ 223 17
= 8464 8465
= 1 18
= 1 216
refl 238
law 8469
subst 8468 238 8 4198 8470
refl 8
law 8472
subst 8467 8 238 8471 8473
refl 8456
law 8475
subst 8466 238 8 8474 8476
subst 5178 242 8456 8477 4198
mp 8457 8462 8478
mp 250 8455 8479
intro 8480
* 25 25
+ 8482 17
= 224 8483
= 216 25
imp 8484 8485
= 5137 8
imp 5140 8487
all 8488
= 5147 8
imp 5150 8490
all 8491
all 8492
spec 248 112 4198
spec 8493 17 8494
spec 8489 5 8495
spec 8486 1 8496
mp 243 8497 4198
mp 244 8481 8498
intro 8499
gen 8500
gen 8501
gen 8502
gen 8503
mp 259 8428 8504
intro 8505
+ 216 1
= 8507 18
imp 8508 83
all 8509
imp 8510 83
imp 8511 83
= 242 240
= 1343 224
imp 8514 83
all 8515
imp 8516 83
s 240
+ 8518 1
= 8519 5
imp 8520 83
all 8521
imp 8522 83
= 228 1
imp 8524 83
imp 8523 8525
spec 189 242 4198
spec 8526 240 8527
s 18
+ 8529 1
= 8530 216
imp 8531 83
all 8532
imp 8533 83
s 238
+ 8535 1
+ 335 5
= 8536 8537
imp 8538 83
all 8539
imp 8540 83
* 8537 8537
+ 8542 335
= 8519 8543
imp 8544 83
all 8545
imp 8546 83
imp 8541 8547
+ 335 112
s 8549
+ 8550 1
= 8551 18
imp 8552 83
all 8553
imp 8554 83
* 8549 8549
+ 8556 335
s 8557
+ 8558 1
= 8559 228
imp 8560 83
all 8561
imp 8562 83
imp 8555 8563
all 8564
all 8565
spec 236 5 4198
spec 8566 1 8567
spec 234 112 8568
spec 8548 17 8569
= 8 238
imp 8571 83
= 19 216
imp 8573 83
all 8574
imp 8575 83
+ 238 1
= 8577 5
imp 8578 83
all 8579
imp 8580 83
= 18 1
imp 8582 83
= 8536 5
imp 8584 83
all 8585
imp 8586 83
imp 8583 8587
imp 8581 8588
spec 210 8 4198
spec 8589 238 8590
+ 5137 1
= 8592 5
imp 8593 83
all 8594
imp 8595 83
imp 8596 83
= 8 5137
imp 8598 83
all 8599
imp 8600 83
imp 8597 8601
spec 206 238 4198
spec 8602 8 8603
mp 8512 8604 4198
mp 8576 8591 8605
subst 8467 8 238 4198 8473
mp 244 4198 8607
intro 8608
mp 8572 8606 8609
mp 8534 8570 8610
mp 8517 8528 8611
= 1 224
refl 240
law 8614
subst 8613 240 242 4198 8615
mp 8513 8612 8616
mp 83 4198 8617
intro 8618
s 5139
+ 8620 1
= 8621 5
imp 8622 83
all 8623
imp 8624 83
imp 8625 5179
spec 189 240 4198
spec 8626 242 8627
s 5137
+ 8629 1
= 8630 135
imp 8631 83
all 8632
imp 8633 83
* 135 135
+ 8635 112
= 8621 8636
imp 8637 83
all 8638
imp 8639 83
imp 8634 8640
+ 437 335
s 8642
+ 8643 1
= 8644 18
imp 8645 83
all 8646
imp 8647 83
* 8642 8642
+ 8649 437
s 8650
+ 8651 1
= 8652 228
imp 8653 83
all 8654
imp 8655 83
imp 8648 8656
all 8657
+ 443 112
s 8659
+ 8660 1
= 8661 18
imp 8662 83
all 8663
imp 8664 83
* 8659 8659
+ 8666 443
s 8667
+ 8668 1
= 8669 228
imp 8670 83
all 8671
imp 8672 83
imp 8665 8673
all 8674
all 8675
spec 236 112 4198
spec 8676 17 8677
spec 8658 5 8678
spec 8641 1 8679
imp 244 83
imp 8440 83
= 8630 5
imp 8683 83
all 8684
imp 8685 83
imp 8682 8686
imp 8596 8687
spec 210 238 4198
spec 8688 8 8689
mp 8511 8690 4198
mp 8681 8691 4198
mp 222 8680 8692
mp 232 8628 8693
mp 243 8694 4198
mp 83 4198 8695
intro 8696
mp 8512 8619 8697
intro 8698
dne 8699
intro 8700
dne 8701
intro 8702
gen 8703
gen 8704
gen 8705
gen 8706
mp 249 8506 8707
intro 8708
+ 223 216
s 8710
+ 8711 1
= 8712 228
imp 8713 83
all 8714
imp 8715 83
= 226 8711
imp 8717 83
all 8718
imp 8719 83
+ 5138 5137
s 8721
= 8621 8722
imp 8723 83
all 8724
imp 8725 83
+ 8722 1
= 8727 5
imp 8728 83
all 8729
imp 8730 83
imp 8731 8625
imp 8726 8732
= 8652 17
imp 8734 83
all 8735
imp 8736 83
= 8652 5
imp 8738 83
all 8739
imp 8740 83
imp 108 8741
imp 8737 8742
all 8743
+ 239 238
s 8745
spec 125 8518 4198
spec 8744 8746 8747
spec 8733 242 8748
+ 224 1
= 8750 8710
imp 8751 83
all 8752
imp 8753 83
+ 5139 1
= 8755 5
imp 8756 83
all 8757
imp 8758 83
= 8621 6
imp 8760 83
all 8761
imp 8762 83
imp 8759 8763
spec 175 240 4198
spec 8764 8745 8765
= 128 216
imp 8767 83
all 8768
imp 8769 83
+ 223 1
= 8771 223
imp 8772 83
all 8773
imp 8774 83
+ 5138 1
= 8776 5138
imp 8777 83
all 8778
imp 8779 83
+ 5138 5
= 8755 8781
imp 8782 83
all 8783
imp 8784 83
imp 5591 8785
imp 8780 8786
+ 8649 1
= 8788 8649
imp 8789 83
all 8790
imp 8791 83
+ 8649 17
+ 8793 1
+ 8649 5
= 8794 8795
imp 8796 83
all 8797
imp 8798 83
imp 108 8799
imp 8792 8800
all 8801
+ 443 437
* 8803 8803
+ 8804 1
= 8805 112
imp 8806 83
all 8807
imp 8808 83
+ 8804 17
+ 8810 1
= 8811 135
imp 8812 83
all 8813
imp 8814 83
imp 108 8815
imp 8809 8816
all 8817
all 8818
spec 144 239 4198
spec 8819 239 8820
spec 8802 112 8821
spec 8787 238 8822
spec 86 239 4198
mp 8775 8823 8824
= 5587 8537
imp 8826 83
all 8827
imp 8828 83
spec 97 112 4198
spec 8829 17 8830
mp 8770 8825 8831
mp 8754 8766 8832
mp 8720 8749 8833
* 217 217
+ 8835 1
= 8836 228
imp 8837 83
all 8838
imp 8839 83
= 8712 8835
imp 8841 83
all 8842
imp 8843 83
* 8629 8629
= 8727 8845
imp 8846 83
all 8847
imp 8848 83
+ 8845 1
= 8850 5
imp 8851 83
all 8852
imp 8853 83
imp 8854 8731
imp 8849 8855
+ 8649 8642
s 8857
+ 8858 1
= 8859 17
imp 8860 83
all 8861
imp 8862 83
= 8859 5
imp 8864 83
all 8865
imp 8866 83
imp 108 8867
imp 8863 8868
all 8869
* 8535 8535
spec 125 8746 4198
spec 8870 8871 8872
spec 8856 242 8873
+ 8746 238
= 8875 8871
spec 8842 238 4198
+ 8711 216
= 8878 1
* 17 17
* 17 112
* 112 112
+ 112 8882
+ 112 8883
+ 8881 8884
+ 8881 8885
+ 8880 8886
+ 17 8887
+ 17 8888
+ 51 8889
= 1 8835
= 8835 1
+ 17 112
+ 51 8893
* 8894 8894
+ 112 127
+ 51 8896
* 8897 8897
= 8898 1
+ 8881 8883
+ 8881 8900
+ 8880 8901
+ 17 8902
+ 8894 8903
* 112 127
* 127 127
+ 127 8906
+ 8905 8907
+ 8905 8908
+ 8882 8909
+ 112 8910
+ 8897 8911
= 8912 1
+ 8893 8903
+ 51 8914
+ 8896 8911
+ 51 8916
= 8917 260
= 8916 1
+ 112 8903
+ 17 8920
+ 127 8911
+ 112 8922
= 8923 113
= 8922 1
+ 112 8902
+ 17 8926
+ 127 8910
+ 112 8928
= 8929 113
= 8928 1
+ 112 8901
+ 8880 8932
+ 127 8909
+ 8882 8934
+ 8882 1
= 8935 8936
= 8934 1
+ 112 8900
+ 8881 8939
+ 127 8908
+ 8905 8941
+ 8905 1
= 8942 8943
+ 127 8943
+ 8905 128
= 8945 8946
+ 335 8
+ 5 5587
= 8948 8949
all 8950
spec 34 112 4198
spec 8951 8881 8952
spec 8947 8883 8953
refl 8940
law 8955
subst 8944 8939 8885 8954 8956
spec 8947 8900 8953
subst 8938 8940 8886 8957 8958
refl 8933
law 8960
subst 8937 8932 8886 8959 8961
+ 127 8936
+ 8882 128
= 8963 8964
spec 8951 8880 8952
spec 8965 8901 8966
subst 8931 8933 8887 8962 8967
refl 8927
law 8969
subst 8930 8926 8887 8968 8970
+ 127 113
+ 112 128
= 8972 8973
spec 8951 17 8952
spec 8974 8902 8975
subst 8925 8927 8888 8971 8976
refl 8921
law 8978
subst 8924 8920 8888 8977 8979
+ 8896 1
= 8981 8973
+ 8441 1
+ 127 8
= 8983 8984
all 8985
spec 23 17 4198
spec 8986 112 8987
spec 8982 8903 8988
subst 8919 8921 8889 8980 8989
refl 8915
law 8991
subst 8918 8914 8889 8990 8992
+ 8897 1
+ 51 8981
= 8994 8995
+ 51 8
= 5289 8997
all 8998
spec 23 51 4198
spec 8999 8893 9000
spec 8996 8903 9001
subst 8913 8915 8890 8993 9002
* 51 8894
* 8893 8894
+ 9004 9005
* 51 8897
* 8896 8897
+ 9007 9008
= 9009 1
+ 8894 9005
+ 8897 9008
= 9012 8994
= 9008 1
+ 8880 8881
+ 17 9015
+ 9016 8900
+ 8882 8905
+ 112 9018
+ 9019 8908
= 9020 1
+ 9015 8900
+ 17 9022
+ 9018 8908
+ 112 9024
= 9025 113
+ 9018 1
+ 8882 8943
= 9027 9028
+ 8906 5
+ 9030 1
+ 8906 8
= 9031 9032
all 9033
spec 23 8880 4198
spec 9034 8881 9035
spec 9029 8900 9036
refl 9023
law 9038
subst 9026 9022 8902 9037 9039
+ 9019 1
+ 112 9027
= 9041 9042
spec 8986 9015 8987
spec 9043 8900 9044
subst 9021 9023 8903 9040 9045
* 17 8894
* 112 8894
+ 9047 9048
* 112 8897
* 127 8897
+ 9050 9051
= 9052 1
+ 9016 9048
+ 9019 9051
= 9055 9041
= 9051 1
+ 8881 8882
+ 112 9058
spec 8947 8882 8953
* 112 51
* 112 8893
+ 9061 9062
* 127 51
* 127 8896
+ 9064 9065
= 9066 1
+ 112 9062
+ 127 9065
= 9069 128
= 9065 1
* 112 17
+ 9072 8882
* 127 112
+ 9074 8906
+ 1 8906
= 9075 9076
* 127 1
= 9078 5722
spec 66 112 4198
spec 9079 17 9080
refl 9073
law 9082
subst 9077 9072 8881 9081 9083
* 127 113
+ 9074 9078
= 9085 9086
* 335 8
* 335 5
* 335 1
+ 9089 9090
= 9088 9091
all 9092
spec 74 112 4198
spec 9093 17 9094
spec 9087 112 9095
subst 9071 9073 9058 9084 9096
refl 9068
law 9098
subst 9070 9062 9058 9097 9099
+ 1 9065
= 9066 9101
spec 53 112 4198
refl 9063
law 9104
subst 9102 9061 112 9103 9105
subst 9067 9068 9059 9100 9106
* 127 260
+ 9064 9078
= 9108 9109
spec 9093 51 9094
spec 9110 8893 9111
subst 9057 9063 9059 9107 9112
subst 9057 9059 8900 9060 9113
refl 9054
law 9115
subst 9056 9048 8900 9114 9116
+ 1 9051
= 9052 9118
= 9050 1
* 17 51
* 17 8893
+ 9121 9122
* 112 8896
+ 9061 9124
= 9125 1
+ 17 9122
+ 112 9124
= 9128 113
* 112 113
* 112 1
+ 8882 9131
= 9130 9132
* 127 8
+ 6655 9078
= 9134 9135
all 9136
spec 74 17 4198
spec 9137 17 9138
spec 9133 112 9139
refl 9127
law 9141
subst 9129 9122 9015 9140 9142
+ 1 9124
= 9125 9144
spec 53 17 4198
refl 9123
law 9147
subst 9145 9121 17 9146 9148
subst 9126 9127 9016 9143 9149
* 112 260
+ 9061 9131
= 9151 9152
spec 9137 51 9138
spec 9153 8893 9154
subst 9120 9123 9016 9150 9155
refl 9049
law 9157
subst 9119 9047 9016 9156 9158
subst 9053 9054 9017 9117 9159
* 8896 1
+ 9131 9078
= 9161 9162
* 8441 1
+ 9078 59
= 9164 9165
all 9166
spec 80 17 4198
spec 9167 112 9168
spec 9163 8894 9169
subst 9014 9049 9017 9160 9170
subst 9014 9017 8903 9046 9171
refl 9011
law 9173
subst 9013 9005 8903 9172 9174
+ 1 9008
= 9009 9176
= 9007 1
* 51 8893
+ 6619 9179
* 51 8896
+ 6619 9181
= 9182 1
+ 51 9179
+ 51 9181
= 9185 260
= 9181 1
+ 768 6689
+ 6689 5928
= 9189 1
+ 17 6689
+ 112 5928
= 9192 113
spec 56 112 4198
refl 9191
law 9195
subst 9193 6689 112 9194 9196
+ 1 5928
= 9189 9198
spec 56 17 4198
refl 9188
law 9201
subst 9199 768 17 9200 9202
subst 9190 9191 8893 9197 9203
* 51 113
+ 6689 55
= 9205 9206
* 51 8
+ 422 55
= 9208 9209
all 9210
spec 74 51 4198
spec 9211 17 9212
spec 9207 112 9213
subst 9187 9188 8893 9204 9214
refl 9184
law 9216
subst 9186 9179 8893 9215 9217
+ 1 9181
= 9182 9219
refl 9180
law 9221
subst 9220 6619 51 6643 9222
subst 9183 9184 8894 9218 9223
* 51 260
+ 6619 55
= 9225 9226
spec 9211 51 9212
spec 9227 8893 9228
subst 9178 9180 8894 9224 9229
refl 9006
law 9231
subst 9177 9004 8894 9230 9232
subst 9010 9011 8904 9175 9233
* 8897 1
+ 55 9161
= 9235 9236
spec 5558 8893 5559
spec 9237 8894 9238
subst 8899 9006 8904 9234 9239
subst 8899 8904 8890 9003 9240
* 8894 8535
* 8897 217
= 9243 9235
= 217 1
+ 8893 51
+ 8896 51
= 9247 1
+ 17 5489
+ 112 260
+ 51 113
= 9250 9251
+ 5 128
= 8984 9253
all 9254
spec 34 17 4198
spec 9255 51 9256
spec 9252 112 9257
+ 17 4792
+ 112 2162
= 9260 113
= 128 7521
spec 15 112 4198
spec 9262 51 9263
refl 9259
law 9265
subst 9261 4792 5489 9264 9266
spec 8982 51 8988
subst 9248 9259 9249 9267 9268
subst 9248 9249 8894 9258 9269
s 8893
= 1 9247
+ 8893 0
s 9273
+ 8896 0
s 9275
= 9276 193
add0 8893
law 9278
refl 9274
law 9280
subst 9277 9273 8893 9279 9281
addS 8893 0
law 9283
subst 9248 9274 9271 9282 9284
refl 9246
law 9286
subst 9272 9246 9271 9285 9287
= 217 193
spec 9262 17 9263
refl 8535
law 9291
subst 9289 238 8893 9290 9292
subst 9245 9271 9246 9288 9293
subst 9245 9246 8894 9270 9294
refl 9242
law 9296
subst 9244 8535 8894 9295 9297
* 1 217
= 8835 9299
refl 8871
law 9301
subst 9300 8535 8894 9295 9302
subst 8892 9242 8895 9298 9303
subst 8892 8895 8890 9241 9304
subst 8891 8871 8890 9305 9302
+ 51 8903
+ 9307 8893
+ 51 8911
+ 9309 8896
= 9310 1
+ 8903 8893
+ 51 9312
+ 8911 8896
+ 51 9314
= 9315 260
= 9314 1
+ 8902 8893
+ 17 9318
+ 8910 8896
+ 112 9320
= 9321 113
= 9320 1
+ 17 8886
+ 8880 9324
+ 8882 113
+ 112 8936
= 9326 9327
+ 8906 1
+ 5 9329
= 9032 9330
all 9331
spec 34 8880 4198
spec 9332 17 9333
spec 9328 8886 9334
+ 8901 8893
+ 8880 9336
+ 8909 8896
+ 8882 9338
= 9339 8936
= 9338 1
+ 17 8885
+ 8881 9342
+ 8905 113
+ 112 8943
= 9344 9345
* 127 335
+ 9347 8
+ 9347 1
+ 5 9349
= 9348 9350
all 9351
spec 34 8881 4198
spec 9352 17 9353
spec 9346 8885 9354
+ 8900 8893
+ 8881 9356
+ 8908 8896
+ 8905 9358
= 9359 8943
= 9358 1
+ 17 8884
+ 8881 9362
spec 9346 8884 9354
+ 8883 8893
+ 8881 9365
+ 8907 8896
+ 8905 9367
= 9368 8943
= 9367 1
+ 17 8883
+ 112 9371
spec 8974 8883 8975
+ 8882 8893
+ 112 9374
+ 8906 8896
+ 127 9376
= 9377 128
= 9376 1
+ 8882 112
+ 17 9380
+ 8906 127
+ 112 9382
= 9383 113
= 9329 9076
spec 15 8882 4198
spec 9385 112 9386
refl 9381
law 9388
subst 9384 9380 8883 9387 9389
+ 8906 113
+ 112 9329
= 9391 9392
* 335 335
+ 9394 8
+ 9394 1
+ 5 9396
= 9395 9397
all 9398
spec 34 8882 4198
spec 9399 17 9400
spec 9393 112 9401
subst 9379 9381 9371 9390 9402
refl 9375
law 9404
subst 9378 9374 9371 9403 9405
+ 8907 1
+ 127 9329
= 9407 9408
+ 8537 1
= 9410 8948
all 9411
spec 23 112 4198
spec 9412 8882 9413
spec 9409 8893 9414
subst 9370 9375 9372 9406 9415
subst 9370 9372 9362 9373 9416
refl 9366
law 9418
subst 9369 9365 9362 9417 9419
+ 8908 1
+ 8905 9407
= 9421 9422
+ 9347 5
+ 9424 1
= 9425 9348
all 9426
spec 23 8881 4198
spec 9427 8883 9428
spec 9423 8893 9429
subst 9361 9366 9363 9420 9430
subst 9361 9363 9342 9364 9431
refl 9357
law 9433
subst 9360 9356 9342 9432 9434
+ 8909 1
+ 8905 9421
= 9436 9437
spec 9427 8900 9428
spec 9438 8893 9439
subst 9341 9357 9343 9435 9440
subst 9341 9343 9324 9355 9441
refl 9337
law 9443
subst 9340 9336 9324 9442 9444
+ 8910 1
+ 8882 9436
= 9446 9447
spec 9034 8901 9035
spec 9448 8893 9449
subst 9323 9337 9325 9445 9450
subst 9323 9325 8888 9335 9451
refl 9319
law 9453
subst 9322 9318 8888 9452 9454
+ 8911 1
+ 112 9446
= 9456 9457
spec 8986 8902 8987
spec 9458 8893 9459
subst 9317 9319 8889 9455 9460
refl 9313
law 9462
subst 9316 9312 8889 9461 9463
+ 9309 1
+ 51 9456
= 9465 9466
spec 8999 8903 9000
spec 9467 8893 9468
subst 9311 9313 8890 9464 9469
+ 9307 238
+ 9309 216
= 9472 9465
refl 9471
law 9474
subst 9473 238 8893 9290 9475
+ 1 216
= 8878 9477
= 8711 1
+ 8903 51
+ 8911 51
= 9481 1
+ 51 8902
+ 17 9483
spec 9252 8902 9257
+ 8902 51
+ 17 9486
+ 8910 51
+ 112 9488
= 9489 113
= 9488 1
+ 51 8901
+ 8880 9492
+ 8882 260
+ 51 8936
= 9494 9495
spec 9332 51 9333
spec 9496 8901 9497
+ 8901 51
+ 8880 9499
+ 8909 51
+ 8882 9501
= 9502 8936
= 9501 1
+ 51 8900
+ 8881 9505
+ 8905 260
+ 51 8943
= 9507 9508
spec 9352 51 9353
spec 9509 8900 9510
+ 8900 51
+ 8881 9512
+ 8908 51
+ 8905 9514
= 9515 8943
= 9514 1
+ 51 8883
+ 8881 9518
spec 9509 8883 9510
+ 8883 51
+ 8881 9521
+ 8907 51
+ 8905 9523
= 9524 8943
= 9523 1
+ 51 8882
+ 112 9527
+ 127 260
+ 51 128
= 9529 9530
spec 8951 51 8952
spec 9531 8882 9532
+ 8882 51
+ 112 9534
+ 8906 51
+ 127 9536
= 9537 128
spec 9385 51 9386
refl 9535
law 9540
subst 9538 9534 9527 9539 9541
spec 9409 51 9414
subst 9526 9535 9528 9542 9543
subst 9526 9528 9518 9533 9544
refl 9522
law 9546
subst 9525 9521 9518 9545 9547
spec 9423 51 9429
subst 9517 9522 9519 9548 9549
subst 9517 9519 9505 9520 9550
refl 9513
law 9552
subst 9516 9512 9505 9551 9553
spec 9438 51 9439
subst 9504 9513 9506 9554 9555
subst 9504 9506 9492 9511 9556
refl 9500
law 9558
subst 9503 9499 9492 9557 9559
spec 9448 51 9449
subst 9491 9500 9493 9560 9561
subst 9491 9493 9483 9498 9562
refl 9487
law 9564
subst 9490 9486 9483 9563 9565
spec 9458 51 9459
subst 9482 9487 9484 9566 9567
subst 9482 9484 9307 9485 9568
s 8903
= 1 9481
+ 8903 0
s 9572
+ 8911 0
s 9574
= 9575 193
add0 8903
law 9577
refl 9573
law 9579
subst 9576 9572 8903 9578 9580
addS 8903 0
law 9582
subst 9482 9573 9570 9581 9583
refl 9480
law 9585
subst 9571 9480 9570 9584 9586
= 8711 193
= 8710 1
+ 8881 9058
+ 8880 9590
+ 9591 8893
+ 8905 8906
+ 8905 9593
+ 8882 9594
+ 9595 8896
= 9596 1
+ 17 8901
+ 8880 9598
spec 9328 8901 9334
+ 9590 8893
+ 8880 9601
+ 9594 8896
+ 8882 9603
= 9604 8936
= 9603 1
+ 17 8900
+ 8881 9607
spec 9346 8900 9354
+ 9058 8893
+ 8881 9610
+ 9593 8896
+ 8905 9612
= 9613 8943
= 9612 1
+ 8881 9371
spec 9346 8883 9354
+ 8881 9374
+ 8905 9376
= 9619 8943
refl 9618
law 9621
subst 9620 9374 9371 9403 9622
+ 9593 1
+ 8905 9329
= 9624 9625
spec 9427 8882 9428
spec 9626 8893 9627
subst 9615 9618 9616 9623 9628
subst 9615 9616 9607 9617 9629
refl 9611
law 9631
subst 9614 9610 9607 9630 9632
+ 9594 1
+ 8905 9624
= 9634 9635
spec 9427 9058 9428
spec 9636 8893 9637
subst 9606 9611 9608 9633 9638
subst 9606 9608 9598 9609 9639
refl 9602
law 9641
subst 9605 9601 9598 9640 9642
+ 9595 1
+ 8882 9634
= 9644 9645
spec 9034 9590 9035
spec 9646 8893 9647
subst 9597 9602 9599 9643 9648
subst 9597 9599 8903 9600 9649
+ 9591 238
+ 9595 216
= 9652 9644
refl 9651
law 9654
subst 9653 238 8893 9290 9655
= 8710 9477
= 223 1
* 8893 8893
* 8896 8896
= 9660 1
+ 9015 9058
spec 9029 9058 9036
+ 9122 9062
+ 9124 9065
= 9665 1
+ 9015 9062
+ 9018 9065
= 9668 9027
refl 9667
law 9670
subst 9669 9062 9058 9097 9671
= 9665 9101
refl 9664
law 9674
subst 9673 9122 9015 9140 9675
subst 9666 9667 9662 9672 9676
spec 9163 8893 9169
subst 9661 9664 9662 9677 9678
subst 9661 9662 9591 9663 9679
* 8893 238
* 8896 216
= 9682 9161
refl 9681
law 9684
subst 9683 238 8893 9290 9685
* 1 216
= 223 9687
refl 239
law 9689
subst 9688 238 8893 9290 9690
subst 9658 9681 9659 9686 9691
subst 9658 9659 9591 9680 9692
refl 8745
law 9694
subst 9657 239 9591 9693 9695
subst 9589 9651 9592 9656 9696
subst 9589 9592 8903 9650 9697
refl 8746
law 9699
subst 9588 8745 8903 9698 9700
subst 9479 9570 9480 9587 9701
subst 9479 9480 9307 9569 9702
refl 8875
law 9704
subst 9478 8746 9307 9703 9705
subst 8879 9471 9308 9476 9706
subst 8879 9308 8890 9470 9707
subst 8879 8890 8871 9306 9708
mp 8876 8877 9709
intro 9710
mp 8844 8874 9711
+ 227 1
= 9713 228
imp 9714 83
all 9715
imp 9716 83
= 8836 227
imp 9718 83
all 9719
imp 9720 83
= 8850 239
imp 9722 83
all 9723
imp 9724 83
+ 239 1
= 9726 5
imp 9727 83
all 9728
imp 9729 83
imp 9730 8854
imp 9725 9731
* 8643 8643
+ 9733 1
= 9734 17
imp 9735 83
all 9736
imp 9737 83
= 9734 5
imp 9739 83
all 9740
imp 9741 83
imp 108 9742
imp 9738 9743
all 9744
spec 125 8871 4198
spec 9745 241 9746
spec 9732 242 9747
= 8630 238
imp 9749 83
all 9750
imp 9751 83
* 238 5
= 8850 9753
imp 9754 83
all 9755
imp 9756 83
imp 8686 9757
imp 9752 9758
= 8644 216
imp 9760 83
all 9761
imp 9762 83
* 8643 17
+ 9764 1
* 216 5
= 9765 9766
imp 9767 83
all 9768
imp 9769 83
imp 108 9770
imp 9763 9771
all 9772
s 8803
+ 9774 1
= 9775 112
imp 9776 83
all 9777
imp 9778 83
* 9774 17
+ 9780 1
= 9781 148
imp 9782 83
all 9783
imp 9784 83
imp 108 9785
imp 9779 9786
all 9787
all 9788
spec 157 8535 4198
spec 9789 8 9790
spec 9773 8535 9791
spec 9759 8 9792
mp 222 9793 4198
mp 222 9794 4198
mp 9721 9748 9795
= 9726 8456
imp 9797 83
all 9798
imp 9799 83
spec 97 241 4198
spec 9800 5 9801
mp 9717 9796 9802
mp 8840 9712 9803
mp 8716 8834 9804
intro 9805
gen 9806
gen 9807
gen 9808
gen 9809
mp 237 8709 9810
intro 9811
= 169 17
imp 9813 83
all 9814
imp 9815 83
spec 181 5 4198
= 467 17
imp 9818 83
all 9819
imp 9820 83
imp 108 7062
imp 9821 9822
spec 7075 1 7076
spec 9823 5 9824
imp 252 7062
imp 121 9826
spec 210 5 4198
spec 9827 1 9828
mp 108 9829 4198
mp 187 9830 4198
mp 186 9825 9831
mp 204 9832 4198
mp 9816 9817 9833
intro 9834
dne 9835
intro 9836
intro 9837
gen 9838
gen 9839
mp 215 9812 9840
intro 9841
mp 192 8414 4198
= 334 112
imp 9844 83
all 9845
imp 9846 83
spec 9845 1 4198
+ 333 5
= 9849 1
= 1 133
refl 135
law 9852
subst 9851 135 17 4198 9853
subst 6035 17 135 9854 6037
= 9849 128
subst 6580 5 193 4198 6588
+ 51 7522
+ 112 193
+ 127 6
= 1 9860
= 9860 1
+ 127 4855
= 9863 1
+ 51 8441
= 9865 260
spec 9262 1 9263
refl 9251
law 9868
subst 9866 113 7522 9867 9869
spec 9531 1 9532
subst 9864 9251 9858 9870 9871
= 9860 128
refl 9859
law 9874
subst 9873 193 260 5422 9875
subst 9862 9250 9858 9872 9876
subst 9861 9859 9858 9877 9875
+ 51 127
+ 9879 5
= 9880 1
+ 9879 1
= 9882 9530
spec 8999 112 9000
spec 9883 1 9884
subst 9881 9251 9858 9870 9885
= 9849 13
= 333 1
= 1 2162
= 2162 1
+ 112 0
s 9891
+ 127 0
s 9893
= 9894 193
add0 112
law 9896
refl 9892
law 9898
subst 9895 9891 112 9897 9899
addS 112 0
law 9901
subst 9890 9892 272 9900 9902
refl 4792
law 9904
subst 9889 4792 272 9903 9905
subst 9888 4792 5489 9264 9906
refl 467
law 9908
subst 9887 272 5489 9907 9909
subst 9850 5490 9858 9886 9910
subst 9850 9858 9859 9878 9911
subst 9856 193 5 9857 9912
subst 9850 135 17 9855 9913
mp 9818 9848 9914
intro 9915
mp 9847 4198 9916
intro 9917
gen 9918
mp 196 9843 9919
intro 9920
dne 9921
mp 9821 4198 9922
intro 9923
= 112 113
= 1 9891
+ 17 0
add0 17
law 9928
refl 9927
law 9930
subst 9926 9927 17 9929 9931
subst 9925 0 1 8421 9932
subst 5132 25 5 4198 9933
mp 37 4198 9934
intro 9935
dne 9936
mp 9821 4198 9937
intro 9938
mp 192 9924 9939
intro 9940
dne 9941
mp 9821 4198 9942
intro 9943
gen 9944
mp 107 4198 9945
intro 9946
dne 9947
intro 9948
intro 9949
gen 9950
gen 9951
mp 211 9842 9952
intro 9953
imp 186 83
= 8 168
imp 9956 83
all 9957
imp 9958 83
imp 9955 9959
all 9960
imp 206 9961
all 9962
imp 91 83
= 8 0
imp 9965 83
all 9966
imp 9967 83
imp 9964 9968
all 9969
ind 206
mp 91 4198 8409
intro 9972
dne 9973
intro 9974
gen 9975
mp 9970 9971 9976
= 25 272
imp 9978 83
all 9979
imp 9980 83
= 8 333
imp 9982 83
all 9983
imp 9984 83
spec 175 1 4198
spec 174 17 9986
imp 5456 83
= 8 127
imp 9989 83
all 9990
imp 9991 83
imp 9988 9992
spec 9993 1 4198
= 334 6
imp 9995 83
all 9996
imp 9997 83
imp 5456 9998
spec 175 17 4198
spec 9999 1 10000
mp 121 10001 4198
subst 7072 193 5 9857 10002
mp 9821 4198 10003
intro 10004
mp 8062 9994 10005
mp 4994 9987 10006
subst 9985 193 5 9857 10007
mp 9981 4198 10008
intro 10009
gen 10010
mp 196 9843 10011
intro 10012
dne 10013
mp 9959 4198 10014
intro 10015
= 8 272
imp 10017 83
all 10018
imp 10019 83
spec 91 6 4198
subst 10020 0 1 8421 10021
mp 9959 4198 10022
intro 10023
mp 192 10016 10024
intro 10025
dne 10026
intro 10027
gen 10028
intro 10029
gen 10030
mp 9963 9977 10031
mp 207 9954 10032
intro 10033
= 193 0
imp 10035 83
= 6 193
imp 10037 83
all 10038
imp 10039 83
imp 10036 10040
imp 198 10041
all 10042
= 0 0
imp 10044 83
= 0 193
imp 10046 83
all 10047
imp 10048 83
imp 10045 10049
ind 198
refl 0
law 10052
mp 10044 4198 10053
intro 10054
dne 10055
intro 10056
mp 10050 10051 10057
= 193 193
spec 10038 1 4198
refl 193
law 10061
mp 10059 10060 10062
intro 10063
intro 10064
intro 10065
gen 10066
mp 10043 10058 10067
mp 199 10034 10068
intro 10069
mp 186 9825 4198
spec 109 5 5386
subst 6580 5 1 4198 6588
mp 6512 10072 10073
mp 204 10071 10074
mp 9816 9817 10075
intro 10076
intro 10077
gen 10078
gen 10079
mp 190 10070 10080
intro 10081
nz 1
law 10083
+ 5 193
= 10085 5410
+ 1 6
= 10087 5408
= 6 0
imp 10088 10089
+ 1 168
= 10091 13
= 168 5
imp 10092 10093
all 10094
spec 46 193 4198
spec 10095 0 10096
spec 10090 5 10097
+ 17 6
= 10099 1
+ 168 5
= 10101 1
= 1 9927
add0 5
law 10104
refl 5410
law 10106
subst 10103 5410 5 10105 10107
subst 10102 5 5410 10108 4198
+ 51 13
= 1 10101
+ 5436 5
= 10112 1
+ 51 18
= 10114 260
= 25 42
spec 15 5 4198
spec 10116 1 10117
refl 8997
law 10119
subst 10115 8 13 10118 10120
+ 51 25
= 5441 10122
spec 8999 5 9000
spec 10123 1 10124
subst 10113 8997 10110 10121 10125
= 10101 13
spec 10116 51 10117
+ 17 51
= 1 10129
= 10129 1
s 9927
= 10132 193
refl 5411
law 10134
subst 10133 5410 5 10105 10135
addS 5 0
law 10137
subst 10131 5411 6 10136 10138
refl 4848
law 10140
subst 10130 4848 6 10139 10141
subst 8291 4848 4855 10128 10142
refl 7
law 10144
subst 10127 6 4855 10143 10145
subst 10102 5289 10110 10126 10146
subst 10111 7 10110 10147 10145
+ 5 260
+ 17 4855
= 10150 1
+ 17 260
= 10152 10122
+ 112 8
+ 5 113
= 10154 10155
all 10156
spec 34 5 4198
spec 10157 51 10158
spec 10153 1 10159
subst 10151 8997 10110 10121 10160
= 10099 25
refl 10085
law 10163
subst 10162 193 260 5422 10164
subst 10100 10149 10110 10161 10165
subst 10100 10110 7 10148 10166
subst 10100 7 5410 10109 10167
mp 10086 10098 10168
mp 10035 10084 10169
mp 83 4198 10170
intro 10171
gen 10172
mp 179 4198 10173
intro 10174
dne 10175
intro 10176
gen 10177
mp 182 10082 10178
intro 10179
= 467 168
imp 10181 83
all 10182
imp 10183 83
spec 10182 1 4198
+ 272 5
= 10186 193
= 1 135
refl 25
law 10189
subst 10188 25 5 4198 10190
subst 6580 5 25 10191 6588
= 10186 1
+ 51 42
s 25
s 135
= 1 10196
= 10196 1
+ 42 51
+ 5 112
+ 10200 51
= 10201 1
+ 1 5436
= 10149 8997
spec 34 1 4198
spec 33 51 10205
spec 10204 17 10206
+ 1 10129
+ 5 4792
= 10209 8
= 113 7522
spec 15 17 4198
spec 10211 51 10212
refl 10208
law 10214
subst 10210 10129 5436 10213 10215
+ 10200 1
= 10217 10155
spec 23 1 4198
spec 22 17 10219
spec 10218 51 10220
subst 10202 10208 10203 10216 10221
subst 10202 10203 10194 10207 10222
s 42
= 1 10201
+ 42 0
s 10226
+ 10200 0
s 10228
= 10229 193
add0 42
law 10231
refl 10227
law 10233
subst 10230 10226 42 10232 10234
addS 42 0
law 10236
subst 10202 10227 10224 10235 10237
refl 10199
law 10239
subst 10225 10199 10224 10238 10240
= 10196 193
spec 10211 1 10212
refl 10195
law 10244
subst 10242 25 42 10243 10245
subst 10198 10224 10199 10241 10246
subst 10198 10199 10194 10223 10247
subst 10197 10195 10194 10248 10245
+ 5489 5
= 10250 1
+ 51 135
= 10252 260
refl 10122
law 10254
subst 10253 25 42 10243 10255
= 5490 9251
spec 8999 17 9000
spec 10257 1 10258
subst 10251 10122 10194 10256 10259
= 10186 13
= 272 1
= 1 4792
= 4792 1
= 9892 193
refl 10132
law 10266
subst 10265 9927 17 9929 10267
addS 17 0
law 10269
subst 10264 10132 168 10268 10270
refl 10129
law 10272
subst 10263 10129 168 10271 10273
subst 10262 10129 5436 10213 10274
refl 169
law 10276
subst 10261 168 5436 10275 10277
subst 10193 5441 10194 10260 10278
subst 10193 10194 10195 10249 10279
subst 10187 25 5 10192 10280
mp 170 10185 10281
intro 10282
mp 10184 4198 10283
intro 10284
gen 10285
mp 107 4198 10286
intro 10287
dne 10288
intro 10289
gen 10290
gen 10291
mp 176 10180 10292
intro 10293
spec 130 1 4198
+ 113 5
= 10296 18
= 8983 113
= 8441 112
imp 10298 10299
+ 335 17
+ 10301 1
= 10302 8
= 10301 5
imp 10303 10304
all 10305
spec 40 113 4198
spec 10306 17 10307
spec 10300 5 10308
+ 8441 17
= 10310 1
+ 1 10200
+ 133 5
= 1 10313
= 10313 1
+ 17 127
+ 10316 5
= 10317 1
+ 5 7522
spec 10157 1 10158
spec 32 112 10320
+ 17 8441
= 10322 25
refl 10155
law 10324
subst 10323 113 7522 9867 10325
+ 10316 1
+ 17 128
= 10327 10328
= 159 10154
all 10330
spec 23 5 4198
spec 10331 112 10332
spec 10329 1 10333
subst 10318 10155 10319 10326 10334
subst 10318 10319 10312 10321 10335
= 10313 13
spec 9262 5 9263
refl 159
law 10339
subst 10337 135 10200 10338 10340
subst 10315 10217 10312 10336 10341
subst 10314 159 10312 10342 10340
+ 7522 5
+ 5 127
+ 10345 17
= 10346 1
+ 1 135
+ 5 133
= 10349 8
refl 10348
law 10351
subst 10350 135 10200 10338 10352
+ 10345 1
= 10354 9253
spec 22 112 10219
spec 10355 5 10356
subst 10347 10348 10312 10353 10357
= 10310 42
refl 10296
law 10360
subst 10359 113 7522 9867 10361
subst 10311 10344 10312 10358 10362
subst 10311 10312 159 10343 10363
subst 10311 159 18 4198 10364
mp 10297 10309 10365
mp 114 10295 10366
intro 10367
mp 132 4198 10368
intro 10369
gen 10370
mp 162 4198 10371
intro 10372
dne 10373
intro 10374
gen 10375
gen 10376
gen 10377
mp 167 10294 10378
intro 10379
* 335 112
+ 10381 1
= 10382 146
imp 10383 83
all 10384
imp 10385 83
* 437 127
+ 10387 1
= 10388 10381
imp 10389 83
all 10390
imp 10391 83
* 5 112
+ 10393 9078
+ 10381 10394
= 10395 146
spec 10390 10394 4198
* 17 127
+ 10398 64
+ 10387 10399
= 10400 547
= 1 5147
refl 8537
law 10403
subst 10402 8537 127 4198 10404
subst 4819 127 8537 10405 4821
* 5147 5
+ 10398 10407
+ 10387 10408
* 5147 1
= 10409 10410
= 1 8441
subst 10412 113 17 4198 8449
subst 6035 17 113 10413 6037
= 10409 1
* 112 335
+ 10393 10416
+ 5791 10417
+ 64 10418
* 8537 113
* 5147 8441
= 1 10421
= 10421 1
+ 5 335
* 10424 7522
+ 17 437
* 10426 10345
= 10427 1
+ 64 10393
+ 5791 10416
+ 10429 10430
* 5 17
+ 10432 10398
* 127 437
+ 563 10434
+ 10433 10435
= 10436 1
+ 10393 10430
+ 64 10438
+ 10398 10435
+ 10432 10440
+ 10432 1
= 10441 10442
+ 563 1
+ 10398 10444
+ 10398 1
+ 563 10446
= 10445 10447
+ 10416 8
+ 10416 1
+ 5 10450
= 10449 10451
all 10452
spec 34 10393 4198
spec 10453 5791 10454
spec 10448 10416 10455
refl 10439
law 10457
subst 10443 10438 10418 10456 10458
+ 10433 1
+ 10432 10446
= 10460 10461
+ 8881 5
+ 10463 1
+ 8881 8
= 10464 10465
all 10466
spec 23 64 4198
spec 10467 10393 10468
spec 10462 10430 10469
subst 10437 10439 10419 10459 10470
* 5 7522
* 335 7522
+ 10472 10473
* 17 10345
* 437 10345
+ 10475 10476
= 10477 1
+ 10429 10473
+ 10433 10476
= 10480 10460
= 10476 1
+ 9090 10381
* 437 5
+ 10484 10387
= 10485 1
+ 5791 10381
+ 563 10387
= 10488 10444
* 437 1
= 10490 5844
spec 66 335 4198
spec 10491 112 10492
refl 10487
law 10494
subst 10489 10381 10416 10493 10495
+ 1 10387
= 10485 10497
spec 10491 1 10492
refl 10483
law 10500
subst 10498 9090 5791 10499 10501
subst 10486 10487 10430 10496 10502
* 437 8
+ 10484 10490
= 10504 10505
* 443 8
* 443 5
* 443 1
+ 10508 10509
= 10507 10510
all 10511
spec 74 335 4198
spec 10512 1 10513
spec 10506 112 10514
subst 10482 10483 10430 10503 10515
refl 10479
law 10517
subst 10481 10473 10430 10516 10518
+ 1 10476
= 10477 10520
= 10475 1
+ 59 10393
+ 69 10398
+ 1 10398
= 10524 10525
* 1 17
= 70 10527
spec 66 5 4198
spec 10528 1 10529
refl 10523
law 10531
subst 10526 59 64 10530 10532
* 112 8
+ 148 9131
= 10534 10535
all 10536
spec 74 5 4198
spec 10537 1 10538
spec 72 112 10539
subst 10522 10523 10429 10533 10540
refl 10474
law 10542
subst 10521 10472 10429 10541 10543
subst 10478 10479 10431 10519 10544
* 10426 1
+ 70 10490
= 10546 10547
* 135 1
+ 9131 59
= 10549 10550
all 10551
spec 80 5 4198
spec 10552 335 10553
spec 10548 7522 10554
subst 10428 10474 10431 10545 10555
subst 10428 10431 10419 10471 10556
* 10424 113
* 10426 8441
= 10559 10546
refl 10558
law 10561
subst 10560 113 7522 9867 10562
* 1 8441
= 10421 10564
+ 1 437
= 5673 10566
spec 15 335 4198
spec 10567 5 10568
refl 10420
law 10570
subst 10565 8537 10424 10569 10571
subst 10423 10558 10425 10563 10572
subst 10423 10425 10419 10557 10573
subst 10422 10420 10419 10574 10571
+ 5791 10393
+ 64 10576
+ 10416 10577
+ 563 10398
+ 10432 10579
+ 10434 10580
= 10581 1
+ 10416 10576
+ 64 10583
+ 10434 10579
+ 10432 10585
= 10586 10442
= 10585 1
+ 10416 10393
+ 5791 10589
+ 10434 10398
+ 563 10591
= 10592 10444
+ 10434 1
+ 1 10434
= 10594 10595
spec 15 10416 4198
spec 10596 10393 10597
refl 10590
law 10599
subst 10593 10589 10417 10598 10600
+ 10434 10444
+ 563 10594
= 10602 10603
* 335 443
+ 10605 8
+ 10605 1
+ 5 10607
= 10606 10608
all 10609
spec 34 10416 4198
spec 10610 5791 10611
spec 10604 10393 10612
subst 10588 10590 10418 10601 10613
refl 10584
law 10615
subst 10587 10583 10418 10614 10616
+ 10434 10442
+ 10432 10594
= 10618 10619
spec 10610 64 10611
spec 10620 10576 10621
subst 10582 10584 10419 10617 10622
* 8537 1
+ 10393 10624
+ 10416 10625
+ 10434 10408
= 10627 10594
= 10408 1
+ 64 5791
+ 10393 10630
+ 10432 563
+ 10398 10632
= 10633 1
+ 10393 5791
+ 64 10635
+ 10398 563
+ 10432 10637
= 10638 10442
= 10446 10525
spec 15 10393 4198
spec 10640 5791 10641
refl 10636
law 10643
subst 10639 10635 10576 10642 10644
+ 10398 10442
= 10646 10461
spec 10453 64 10454
spec 10647 5791 10648
subst 10634 10636 10577 10645 10649
= 10408 10446
= 10407 1
* 10424 1
* 10426 5
= 10654 1
+ 59 9090
+ 69 10484
= 10657 1
+ 64 9090
+ 10432 10484
= 10660 10442
refl 10659
law 10662
subst 10661 9090 5791 10499 10663
+ 1 10484
= 10657 10665
refl 10656
law 10667
subst 10666 59 64 10530 10668
subst 10658 10659 10630 10664 10669
spec 10548 1 10554
subst 10655 10656 10630 10670 10671
= 10407 64
refl 10624
law 10674
subst 10673 8537 10424 10569 10675
subst 10652 10653 10630 10672 10676
refl 10625
law 10678
subst 10651 10624 10630 10677 10679
subst 10629 10631 10577 10650 10680
refl 10626
law 10682
subst 10628 10625 10577 10681 10683
+ 1 10408
= 10409 10685
+ 10381 10625
refl 10687
law 10688
subst 10686 10381 10416 10493 10689
subst 10415 10626 10578 10684 10690
subst 10415 10578 10419 10623 10691
subst 10415 10419 10420 10575 10692
subst 10411 113 17 10414 10693
subst 10401 8537 127 10406 10694
mp 10396 10397 10695
intro 10696
mp 10392 4198 10697
intro 10698
gen 10699
mp 116 4198 10700
intro 10701
dne 10702
mp 10386 4198 10703
intro 10704
gen 10705
mp 131 4198 10706
intro 10707
dne 10708
intro 10709
intro 10710
gen 10711
gen 10712
gen 10713
gen 10714
mp 158 10380 10715
intro 10716
+ 8549 1
= 10718 133
imp 10719 83
all 10720
imp 10721 83
+ 437 127
+ 10723 1
= 10724 8549
imp 10725 83
all 10726
imp 10727 83
+ 8549 8
= 10729 133
spec 10726 8 4198
+ 10723 18
= 10732 7522
+ 5147 1
= 10732 10734
= 10732 1
+ 112 335
+ 5 10737
+ 1 10738
+ 8537 113
+ 5147 8441
= 1 10741
= 10741 1
+ 10424 7522
+ 10426 10345
= 10745 1
+ 1 10737
+ 5 10747
spec 32 10737 10320
+ 335 7522
+ 5 10750
+ 437 10345
+ 17 10752
= 10753 25
= 10752 1
+ 1 8549
+ 5 10723
= 10757 8
spec 10567 112 10568
refl 10756
law 10760
subst 10758 8549 10737 10759 10761
+ 437 8
+ 5 5673
= 10763 10764
+ 443 8
+ 5 935
= 10766 10767
all 10768
spec 34 335 4198
spec 10769 1 10770
spec 10765 112 10771
subst 10755 10756 10747 10762 10772
refl 10751
law 10774
subst 10754 10750 10747 10773 10775
+ 10426 1
+ 17 5673
= 10777 10778
spec 10331 335 10332
spec 10779 7522 10780
subst 10746 10751 10748 10776 10781
subst 10746 10748 10739 10749 10782
+ 10424 113
+ 10426 8441
= 10785 10777
refl 10784
law 10787
subst 10786 113 7522 9867 10788
+ 1 8441
= 10741 10790
refl 10740
law 10792
subst 10791 8537 10424 10569 10793
subst 10743 10784 10744 10789 10794
subst 10743 10744 10739 10783 10795
subst 10742 10740 10739 10796 10793
+ 10737 13
+ 127 437
+ 5 17
+ 10799 10800
= 10801 1
+ 1 10424
+ 112 10803
+ 5 10426
+ 127 10805
= 10806 1
+ 112 10424
+ 1 10808
+ 127 10426
+ 5 10810
= 10811 8
+ 127 25
= 10813 10328
spec 8951 5 8952
spec 10814 335 10815
refl 10809
law 10817
subst 10812 10808 10738 10816 10818
spec 8951 1 8952
spec 9254 10424 10820
subst 10807 10809 10739 10819 10821
+ 335 13
+ 112 10823
+ 437 10800
+ 127 10825
= 10826 128
= 10825 1
+ 1 8537
+ 5 5147
= 10830 8
refl 10829
law 10832
subst 10831 8537 10424 10569 10833
spec 10765 5 10771
subst 10828 10829 10803 10834 10835
refl 10824
law 10837
subst 10827 10823 10803 10836 10838
+ 10799 1
+ 127 5673
= 10840 10841
spec 9412 335 9413
spec 10842 13 10843
subst 10802 10824 10804 10839 10844
subst 10802 10804 10739 10822 10845
+ 10737 8
+ 10799 18
= 10848 10840
refl 10847
law 10850
subst 10849 8 13 10118 10851
+ 1 18
= 10732 10853
refl 10729
law 10855
subst 10854 8549 10737 10759 10856
subst 10736 10847 10798 10852 10857
subst 10736 10798 10739 10846 10858
subst 10736 10739 10740 10797 10859
subst 10735 113 17 10414 10860
subst 10733 8537 127 10406 10861
mp 10730 10731 10862
intro 10863
mp 10728 4198 10864
intro 10865
gen 10866
mp 116 4198 10867
intro 10868
dne 10869
mp 10722 4198 10870
intro 10871
gen 10872
mp 131 4198 10873
intro 10874
dne 10875
intro 10876
intro 10877
gen 10878
gen 10879
gen 10880
gen 10881
mp 145 10717 10882
intro 10883
= 8984 17
spec 5894 8 4198
+ 335 18
= 10887 1
= 10887 13
= 1 10301
refl 8441
law 10891
subst 10890 8441 112 4198 10892
subst 8443 112 8441 10893 8445
+ 1 10345
+ 10301 5
= 1 10896
= 10896 1
+ 17 335
+ 10899 5
= 10900 1
+ 5 7521
spec 32 127 10320
+ 17 8537
= 10904 25
= 5587 7526
spec 15 127 4198
spec 10906 1 10907
refl 9253
law 10909
subst 10905 128 7521 10908 10910
+ 10899 1
+ 17 5587
= 10912 10913
spec 10331 127 10332
spec 10914 1 10915
subst 10901 9253 10902 10911 10916
subst 10901 10902 10895 10903 10917
= 10896 13
spec 10906 5 10907
refl 8983
law 10921
subst 10919 8441 10345 10920 10922
subst 10898 10354 10895 10918 10923
subst 10897 8983 10895 10924 10922
+ 127 13
+ 335 10800
= 10927 1
+ 5 10301
= 10929 8
refl 10790
law 10931
subst 10930 8441 10345 10920 10932
all 10765
spec 34 127 4198
spec 10934 1 10935
spec 8950 5 10936
subst 10928 10790 10895 10933 10937
= 10887 5587
refl 8984
law 10940
subst 10939 8 13 10118 10941
subst 10888 10926 10895 10938 10942
subst 10888 10895 8983 10925 10943
subst 10889 8441 112 10894 10944
subst 10888 113 17 10414 10945
mp 10885 10886 10946
intro 10947
mp 5896 4198 10948
intro 10949
gen 10950
mp 116 4198 10951
intro 10952
dne 10953
mp 5452 4198 10954
intro 10955
gen 10956
mp 116 4198 10957
intro 10958
dne 10959
intro 10960
intro 10961
gen 10962
gen 10963
gen 10964
mp 126 10884 10965
intro 10966
= 5410 1
spec 106 0 4198
= 9927 1
subst 10970 5 1 4198 10105
mp 10968 10969 10971
intro 10972
intro 10973
gen 10974
gen 10975
mp 111 10967 10976
intro 10977
= 4847 193
spec 100 51 4198
= 1 6
subst 10981 193 260 5422 10062
subst 5407 260 193 10982 4851
mp 10979 10980 10983
intro 10984
gen 10985
mp 103 10978 10986
intro 10987
= 8 8
spec 94 1 4198
mp 10989 10990 8473
intro 10991
gen 10992
gen 10993
mp 98 10988 10994
intro 10995
spec 89 1 4198
spec 3 1 4198
mp 3 10997 10998
intro 10999
gen 11000
mp 92 10996 11001
intro 11002
= 5408 1
spec 84 0 4198
mp 11004 11005 5414
intro 11006
gen 11007
mp 87 11003 11008
intro 11009
= 9753 1
* 1 18
* 5 238
= 11013 1
+ 10527 64
+ 10393 10432
= 11016 1
+ 70 64
+ 148 10432
+ 148 1
= 11019 11020
spec 66 1 4198
spec 65 5 11022
refl 11018
law 11024
subst 11021 64 59 11023 11025
+ 1 10432
= 11016 11027
spec 65 17 11022
refl 11015
law 11030
subst 11028 10527 70 11029 11031
subst 11017 11018 77 11026 11032
* 5 113
+ 10393 59
= 11034 11035
spec 74 1 4198
spec 73 17 11037
spec 11036 5 11038
subst 11014 11015 77 11033 11039
* 238 1
* 1 238
= 11041 11042
spec 66 18 4198
spec 11043 1 11044
subst 11011 11012 77 11040 11045
gen 11046
gen 11047
gen 11048
mp 81 11010 11049
intro 11050
* 17 10085
* 17 193
+ 69 11053
= 11052 11054
imp 72 11055
all 11056
* 5 5408
* 5 0
+ 59 11059
= 11058 11060
ind 72
* 17 5410
= 11063 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 11067 11068
* 17 0
= 1 11070
mul0 5
law 11072
refl 11059
law 11074
subst 11071 11059 0 11073 11075
refl 11066
law 11077
subst 11069 0 11059 11076 11078
= 1 11067
add0 59
law 11081
subst 11080 11066 59 11082 11078
subst 11065 11066 11060 11079 11083
= 11063 70
refl 11058
law 11086
subst 11085 5408 1 5414 11087
subst 11064 59 11060 11084 11088
mp 11061 11062 11089
* 112 10099
= 11091 1
* 17 9
* 112 8529
= 11094 1
+ 68 17
* 112 18
+ 11097 112
= 11098 1
+ 71 17
+ 9072 148
+ 11101 112
= 11102 1
+ 70 17
+ 69 11104
+ 148 112
+ 9072 11106
+ 9072 1
= 11107 11108
* 112 6
= 1 11110
mulS 17 1
law 11112
refl 11053
law 11114
subst 11111 11053 11104 11113 11115
refl 11105
law 11117
subst 11109 11104 11053 11116 11118
+ 11101 1
+ 9072 11020
= 11120 11121
+ 9074 5
+ 11123 1
+ 9074 8
= 11124 11125
all 11126
spec 23 69 4198
spec 11127 70 11128
spec 11122 17 11129
subst 11103 11105 11054 11119 11130
= 11098 7522
refl 11096
law 11133
subst 11132 68 71 4198 11134
subst 11099 11100 11054 11131 11135
mulS 17 8
law 11137
subst 11095 11096 11054 11136 11138
= 11091 9131
addS 5 1
law 11141
refl 11052
law 11143
subst 11140 10085 9 11142 11144
subst 11092 11093 11054 11139 11145
intro 11146
gen 11147
mp 11057 11090 11148
gen 11149
gen 11150
mp 75 11051 11151
intro 11152
* 5 193
= 11154 8091
imp 65 11155
all 11156
* 1 0
= 11158 48
ind 65
= 11059 1
* 0 5
= 1 11162
spec 49 1 4198
refl 48
law 11165
subst 11163 48 0 11164 11166
mul0 1
law 11168
subst 11161 0 48 11167 11169
mp 11159 11160 11170
* 17 6
= 11172 1
+ 59 5
+ 69 17
= 11175 1
+ 64 5
* 6 17
= 1 11178
spec 62 1 4198
spec 61 5 11180
refl 8091
law 11182
subst 11179 8091 11177 11181 11183
= 11175 42
refl 11174
law 11186
subst 11185 59 64 4198 11187
subst 11176 11177 8091 11184 11188
mulS 5 1
law 11190
subst 11173 11174 8091 11189 11191
intro 11192
gen 11193
mp 11157 11171 11194
gen 11195
mp 67 11153 11196
intro 11197
* 6 193
+ 11154 193
= 11199 11200
imp 61 11201
all 11202
+ 11158 0
= 8216 11204
ind 61
= 8220 1
+ 11059 0
= 1 11208
add0 11158
law 11210
refl 11204
law 11212
subst 11209 11204 11158 11211 11213
= 1 11059
refl 11158
law 11216
subst 11215 11158 0 11169 11217
subst 8415 11158 11204 11214 11218
subst 11207 0 11204 11219 8224
mp 11205 11206 11220
* 168 6
= 11222 1
* 168 5
+ 11224 168
= 11225 1
+ 60 6
+ 69 5
+ 11228 168
= 11229 1
+ 60 5
s 11231
+ 11228 17
s 11233
= 11234 1
+ 11174 1
s 11236
+ 11175 5
s 11238
= 11239 1
+ 11174 193
+ 11175 6
= 11242 10087
= 1 11172
refl 11154
law 11245
subst 11244 11154 11174 11191 11246
refl 11241
law 11248
subst 11243 11174 11154 11247 11249
= 1 11242
addS 11174 1
law 11252
subst 11251 11241 11237 11253 11249
subst 11240 11241 11200 11250 11254
= 11234 193
+ 11228 1
+ 11068 5
= 11257 11258
+ 9072 5
+ 11260 1
+ 11108 5
= 11261 11262
all 11263
spec 29 59 4198
spec 11264 1 11265
spec 11259 5 11266
refl 11232
law 11268
subst 11256 11231 11236 11267 11269
subst 11235 11237 11200 11255 11270
addS 60 5
law 11272
subst 11230 11232 11200 11271 11273
= 11225 10091
subst 11275 58 60 4198 8363
subst 11226 11227 11200 11274 11276
mulS 6 1
law 11278
subst 11223 8361 11200 11277 11279
intro 11280
gen 11281
mp 11203 11221 11282
gen 11283
mp 63 11198 11284
intro 11285
* 51 193
= 11287 193
imp 56 11288
all 11289
* 51 0
= 11291 0
ind 56
mul0 51
law 11294
mp 11292 11293 11295
* 51 6
= 11297 1
+ 55 51
+ 422 51
= 11300 1
+ 55 0
s 11302
+ 422 0
s 11304
= 11305 1
s 55
= 423 193
refl 11307
law 11309
subst 11308 55 1 4198 11310
= 11305 193
add0 55
law 11313
refl 11303
law 11315
subst 11312 11302 55 11314 11316
subst 11306 11307 193 11311 11317
addS 55 0
law 11319
subst 11301 11303 193 11318 11320
mulS 51 1
law 11322
subst 11298 11299 193 11321 11323
intro 11324
gen 11325
mp 11290 11296 11326
mp 57 11286 11327
intro 11328
* 5 51
= 11330 1
+ 11158 1
+ 11059 5
= 11333 1
= 11333 13
refl 11332
law 11336
subst 11335 11158 0 11169 11337
subst 11334 2 1 10998 11338
mulS 1 0
law 11340
subst 11331 11332 1 11339 11341
gen 11342
mp 54 11329 11343
intro 11344
* 0 193
= 11346 0
imp 49 11347
all 11348
* 0 0
= 11350 0
ind 49
mul0 0
law 11353
mp 11351 11352 11354
* 0 6
= 11356 1
+ 48 0
+ 11162 0
= 11359 1
add0 48
law 11361
subst 11360 48 0 4198 11362
mulS 0 1
law 11364
subst 11357 11358 0 11363 11365
intro 11366
gen 11367
mp 11349 11355 11368
mp 50 11345 11369
intro 11370
= 113 25
imp 11372 7518
= 128 8
imp 11374 8434
all 11375
spec 40 17 4198
spec 11376 5 11377
spec 11373 1 11378
= 135 1
= 10200 1
spec 14 5 4850
subst 11381 13 8 11382 4198
subst 11380 42 8 11383 10243
mp 36 11379 11384
intro 11385
gen 11386
gen 11387
gen 11388
mp 47 11371 11389
intro 11390
+ 17 193
= 11392 10085
imp 11393 37
imp 38 11394
all 11395
= 5410 5408
imp 11397 104
ind 38
subst 10970 5408 1 5414 4198
subst 251 5410 1 11400 10108
intro 11401
mp 11398 11399 11402
= 10195 9
inj 25 8
law 11405
+ 112 6
= 11407 1
subst 11408 10085 9 11142 4198
= 1 11407
addS 17 1
law 11411
refl 11392
law 11413
subst 11410 11392 10195 11412 11414
subst 10198 11392 9 11409 11415
mp 11404 11406 11416
mp 36 4198 11417
intro 11418
intro 11419
gen 11420
mp 11396 11403 11421
gen 11422
gen 11423
mp 41 11391 11424
intro 11425
+ 112 18
= 11427 1
+ 238 5
= 11429 1
+ 10800 1
+ 8893 1
+ 17 113
= 11432 11433
spec 10331 17 10332
spec 11434 1 11435
= 11429 13
spec 10211 5 10212
refl 19
law 11439
subst 11437 18 10800 11438 11440
subst 11430 11431 31 11436 11441
= 1 11429
+ 112 25
= 8577 11444
spec 8986 5 8987
spec 11445 1 11446
subst 11443 19 20 11447 11440
subst 11428 19 31 11442 11448
gen 11449
gen 11450
gen 11451
mp 35 11426 11452
intro 11453
+ 17 13
+ 135 17
= 1 11456
spec 8986 1 8987
spec 10330 5 11458
refl 26
law 11460
subst 11457 26 11455 11459 11461
= 11427 113
refl 20
law 11464
subst 11463 8 13 10118 11465
subst 11428 11455 26 11462 11466
subst 11430 20 26 11467 11447
gen 11468
gen 11469
gen 11470
mp 30 11454 11471
intro 11472
+ 18 193
+ 17 10085
= 11474 11475
imp 21 11476
all 11477
+ 8 0
+ 5 5408
= 11479 11480
ind 21
+ 18 0
= 11483 1
= 18 25
= 1 5410
refl 5408
law 11487
subst 11486 5408 1 5414 11488
subst 11485 1 5408 11489 8473
add0 8
law 11491
subst 11484 8 11480 11490 11492
mp 11481 11482 11493
+ 238 6
= 11495 1
s 19
s 11429
= 11498 1
s 20
s 11427
= 11501 1
+ 17 9
+ 112 8529
= 11504 113
= 1 10099
subst 11506 10085 9 11142 10164
refl 11503
law 11508
subst 11505 9 10085 11507 11509
= 1 11504
addS 17 8
law 11512
subst 11511 11503 11500 11513 11509
subst 11502 11503 11475 11510 11514
= 11498 193
refl 11497
law 11517
subst 11516 19 20 4198 11518
subst 11499 11500 11475 11515 11519
addS 18 1
law 11521
subst 11496 11497 11475 11520 11522
intro 11523
gen 11524
mp 11478 11494 11525
gen 11526
gen 11527
mp 24 11473 11528
intro 11529
+ 193 5
= 10085 11531
imp 14 11532
all 11533
= 5408 2
ind 14
+ 0 5
= 1 11537
refl 2
law 11539
subst 11538 2 1 10998 11540
subst 10968 1 2 11541 5414
mp 11535 11536 11542
= 8529 1
s 13
+ 6 17
= 1 11546
spec 11 1 4198
spec 10 5 11548
refl 11531
law 11550
subst 11547 11531 11545 11549 11551
= 8529 193
refl 9
law 11554
subst 11553 8 13 4198 11555
subst 11544 11545 11531 11552 11556
subst 10100 9 11531 11557 11142
intro 11558
gen 11559
mp 11534 11543 11560
gen 11561
mp 16 11530 11562
intro 11563
+ 6 193
s 10085
= 11565 11566
imp 10 11567
all 11568
+ 193 0
= 11570 5409
ind 10
+ 6 0
= 11573 1
subst 10037 1 5408 11489 10062
add0 193
law 11576
subst 11574 193 5409 11575 11577
mp 11571 11572 11578
+ 168 6
= 11580 1
s 7
s 10101
= 11583 1
s 9
s 8529
= 11586 193
refl 11585
law 11588
subst 11587 9 10085 11507 11589
= 11583 193
refl 11582
law 11592
subst 11591 7 9 4198 11593
subst 11584 11585 11566 11590 11594
addS 6 1
law 11596
subst 11581 11582 11566 11595 11597
intro 11598
gen 11599
mp 11569 11579 11600
gen 11601
mp 12 11564 11602
intro 11603
+ 0 193
= 11605 193
imp 3 11606
all 11607
+ 0 0
= 11609 0
ind 3
add0 0
law 11612
mp 11610 11611 11613
+ 0 6
= 11615 1
s 2
s 11537
= 11618 193
refl 11617
law 11620
subst 11619 2 1 4198 11621
addS 0 1
law 11623
subst 11616 11617 193 11622 11624
intro 11625
gen 11626
mp 11608 11614 11627
mp 4 11604 11628"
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
