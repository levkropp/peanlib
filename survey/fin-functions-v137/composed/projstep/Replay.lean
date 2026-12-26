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
= 278 5
s 275
= 8 1465
imp 1466 12
all 1467
imp 1468 12
* 1 271
s 1470
+ 1471 2
= 1472 65
imp 1473 12
all 1474
imp 1475 12
+ 70 1470
= 25 1477
imp 1478 12
all 1479
imp 1480 12
imp 1481 12
imp 1476 1482
imp 1483 12
imp 34 1484
imp 58 1485
all 1486
all 1487
imp 1488 102
imp 1489 12
imp 1490 12
imp 53 1491
imp 1492 12
imp 1493 12
all 1494
imp 1495 12
imp 1496 12
all 1497
imp 1498 12
imp 1499 150
imp 1500 12
imp 1501 12
all 1502
imp 1503 12
imp 1504 12
all 1505
imp 1506 12
imp 34 1507
imp 1469 1508
all 1509
all 1510
imp 1511 12
imp 1464 1512
imp 1513 12
imp 1514 12
all 1515
imp 1516 12
imp 1517 12
all 1518
imp 1519 12
+ 86 2
= 1521 970
imp 1522 12
all 1523
imp 1524 12
+ 975 85
= 54 1526
imp 1527 12
all 1528
imp 1529 12
imp 1530 12
imp 1525 1531
imp 1532 12
= 188 273
imp 1534 12
all 1535
imp 1536 12
* 187 9
s 1538
= 8 1539
imp 1540 12
all 1541
imp 1542 12
* 2 1539
+ 1544 0
= 277 1545
imp 1546 12
all 1547
imp 1548 12
imp 1549 12
imp 1543 1550
imp 1551 12
* 209 9
s 1553
= 17 1554
imp 1555 12
all 1556
imp 1557 12
* 2 1554
+ 1559 1
= 277 1560
imp 1561 12
all 1562
imp 1563 12
imp 1564 12
imp 1558 1565
imp 1566 12
s 303
= 8 1568
imp 1569 12
all 1570
imp 1571 12
= 256 303
imp 1573 12
all 1574
imp 1575 12
imp 1576 265
imp 1577 12
imp 1578 12
imp 255 1579
imp 1580 12
imp 1581 416
imp 1581 12
imp 1583 467
imp 1584 12
imp 1582 1585
imp 1586 12
imp 34 1587
imp 1572 1588
all 1589
all 1590
imp 1591 12
imp 229 1592
imp 1593 12
imp 1594 12
imp 228 1595
imp 1596 12
imp 1597 12
all 1598
imp 1599 12
imp 1600 12
all 1601
imp 1602 12
imp 1603 12
all 1604
imp 1605 12
imp 1606 12
all 1607
imp 1608 12
imp 1567 1609
imp 1552 1610
imp 1537 1611
all 1612
all 1613
all 1614
* 237 278
s 1616
= 1115 1617
imp 1618 12
all 1619
imp 1620 12
* 2 1617
+ 1622 193
= 54 1623
imp 1624 12
all 1625
imp 1626 12
imp 1627 12
imp 1621 1628
imp 1629 12
imp 1469 517
all 1631
all 1632
imp 1633 12
imp 1058 1634
imp 1635 12
imp 1636 12
all 1637
imp 1638 12
imp 1639 12
all 1640
imp 1641 12
imp 1642 12
imp 1630 1643
imp 1644 12
imp 1645 12
imp 1615 1646
imp 1647 12
imp 1648 12
imp 1533 1649
imp 1650 12
imp 1651 12
imp 1520 1652
imp 1653 12
= 84 236
imp 1655 12
all 1656
imp 1657 12
= 188 10
imp 1659 12
all 1660
imp 1661 12
s 710
* 1663 9
s 1664
= 760 1665
imp 1666 12
all 1667
imp 1668 12
* 2 1665
+ 1670 315
= 277 1671
imp 1672 12
all 1673
imp 1674 12
imp 1675 12
imp 1669 1676
imp 1677 12
s 781
+ 1679 2
= 1680 88
imp 1681 12
all 1682
imp 1683 12
+ 93 781
= 0 1685
imp 1686 12
all 1687
imp 1688 12
imp 1689 12
imp 1684 1690
imp 1691 12
imp 1692 12
imp 1678 1693
imp 1694 12
imp 1695 12
all 1696
imp 1697 12
imp 1698 12
all 1699
imp 1700 12
imp 1701 12
all 1702
imp 1703 12
= 38 83
imp 1705 12
all 1706
imp 1707 12
= 242 500
imp 1709 12
all 1710
imp 1711 12
= 2 83
imp 248 1713
imp 1712 1714
all 1715
imp 1716 12
imp 1708 1717
imp 1718 12
* 83 2
= 1720 9
imp 1721 12
all 1722
imp 1723 12
= 1720 18
imp 1725 12
all 1726
imp 1727 12
imp 1728 12
imp 1724 1729
imp 1730 12
imp 1731 12
imp 1719 1732
imp 1733 12
* 754 25
= 1735 278
* 557 230
s 1737
= 760 1738
imp 1739 12
all 1740
imp 1741 12
* 2 1738
+ 1743 315
= 847 1744
imp 1745 12
all 1746
imp 1747 12
imp 1748 12
imp 1742 1749
imp 1750 12
+ 85 18
* 1752 1752
+ 1753 85
+ 278 1754
* 1755 1755
+ 1756 278
s 1757
+ 1758 2
s 277
* 1760 1
s 1761
= 1759 1762
imp 1763 12
all 1764
imp 1765 12
* 2 1762
+ 1767 1757
= 0 1768
imp 1769 12
all 1770
imp 1771 12
imp 1772 12
imp 1766 1773
imp 1774 12
imp 1775 12
imp 1751 1776
imp 1777 12
imp 1778 12
all 1779
imp 1780 12
imp 1781 12
all 1782
imp 1783 12
imp 1784 12
all 1785
imp 1786 12
* 754 1
s 1788
= 1680 1789
imp 1790 12
all 1791
imp 1792 12
* 2 1789
+ 1794 781
= 0 1795
imp 1796 12
all 1797
imp 1798 12
imp 1799 12
imp 1793 1800
imp 1801 12
imp 1802 12
imp 1751 1803
imp 1804 12
imp 1805 12
all 1806
imp 1807 12
imp 1808 12
all 1809
imp 1810 12
imp 1811 12
all 1812
imp 1813 12
* 18 2
= 85 1815
* 0 1
= 193 1817
imp 1818 12
imp 1816 1819
imp 1820 12
imp 1821 12
imp 1814 1822
imp 1823 12
imp 1824 12
imp 1787 1825
imp 1826 12
imp 1827 12
imp 1736 1828
imp 1829 12
imp 1830 12
all 1831
imp 1832 12
imp 1833 12
all 1834
imp 1835 12
imp 1836 12
all 1837
imp 1838 12
imp 1839 12
all 1840
imp 1841 12
imp 1842 12
all 1843
imp 1844 12
imp 1734 1845
imp 1734 12
* 710 9
s 1848
= 760 1849
imp 1850 12
all 1851
imp 1852 12
* 2 1849
+ 1854 315
= 277 1855
imp 1856 12
all 1857
imp 1858 12
imp 1859 12
imp 1853 1860
imp 1861 12
imp 1862 1693
imp 1863 12
imp 1864 12
all 1865
imp 1866 12
imp 1867 12
all 1868
imp 1869 12
imp 1870 12
all 1871
imp 1872 12
imp 1847 1873
imp 1874 12
imp 1846 1875
imp 1876 12
imp 1704 1877
imp 1662 1878
imp 1658 1879
imp 1654 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
all 1887
all 1888
all 1889
all 1890
all 1891
imp 1463 1892"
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
+ 128 113
s 204
+ 205 1
= 206 18
imp 207 89
all 208
imp 209 89
* 204 204
+ 211 128
s 212
+ 213 1
* 18 18
+ 215 17
= 214 216
imp 217 89
all 218
imp 219 89
imp 210 220
all 221
all 222
all 223
all 224
+ 113 17
* 226 226
+ 227 113
* 8 8
+ 229 5
= 228 230
= 226 8
imp 231 232
all 233
all 234
all 235
all 236
= 113 5
= 17 1
imp 239 89
imp 238 240
imp 241 89
imp 231 242
all 243
all 244
all 245
all 246
= 17 230
v n10
s 249
= 161 250
imp 251 89
all 252
imp 253 89
* 160 113
s 255
= 7 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 5
= 128 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
s 51
+ 270 1
* 51 5
s 272
= 271 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 51
= 17 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
v n8
= 161 287
imp 288 89
all 289
imp 290 89
v n17
* 5 292
s 293
+ 294 1
s 160
* 296 113
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 293
= 128 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 269 311
imp 291 312
all 313
all 314
s 128
+ 316 1
v n6
s 318
* 319 5
s 320
= 317 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 128
= 17 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
imp 315 335
imp 336 89
imp 337 89
imp 286 338
imp 339 89
imp 340 89
all 341
imp 342 89
imp 343 89
all 344
imp 345 89
+ 51 1
= 347 17
imp 348 89
all 349
imp 350 89
= 347 5
imp 351 352
= 25 51
imp 354 89
all 355
imp 356 89
imp 357 183
imp 358 89
imp 353 359
imp 360 89
+ 51 0
* 362 362
+ 363 51
+ 0 364
* 365 365
+ 366 0
+ 113 367
* 368 368
+ 369 113
+ 51 370
* 371 371
+ 372 51
+ 1 373
* 374 374
+ 375 1
= 17 376
imp 377 89
imp 361 378
imp 379 89
imp 380 89
imp 346 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 269 389
imp 254 390
all 391
all 392
imp 393 89
imp 248 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
* 51 17
s 403
= 7 404
imp 405 89
all 406
imp 407 89
* 1 404
+ 409 5
= 113 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 408 415
imp 416 89
s 113
+ 418 1
= 419 287
imp 420 89
all 421
imp 422 89
v n5
* 418 424
s 425
= 161 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 17
= 318 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
s 418
* 440 424
s 441
= 7 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 5
= 318 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
= 424 228
= 128 230
v n15
s 458
= 161 459
imp 460 89
all 461
imp 462 89
v n9
s 464
= 271 465
imp 466 89
all 467
imp 468 89
= 59 250
imp 470 89
all 471
imp 472 89
= 1 51
imp 474 89
= 1 465
imp 475 476
imp 473 477
all 478
imp 479 89
imp 469 480
imp 481 89
* 465 1
= 483 458
imp 484 89
all 485
imp 486 89
= 483 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 487 492
imp 493 89
imp 494 89
imp 482 495
imp 496 89
v n21
s 498
v n12
* 499 500
v n14
= 501 502
v n11
v n7
+ 287 505
* 506 506
+ 507 287
+ 464 508
* 509 509
+ 510 464
+ 249 511
* 512 512
+ 513 249
+ 504 514
* 515 515
+ 516 504
+ 500 517
* 518 518
+ 519 500
s 520
+ 521 1
v n18
* 459 523
s 524
= 522 525
imp 526 89
all 527
imp 528 89
v n19
* 1 525
+ 531 520
= 530 532
imp 533 89
all 534
imp 535 89
imp 536 89
imp 529 537
imp 538 89
+ 113 216
* 540 540
+ 541 113
+ 128 542
* 543 543
+ 544 128
+ 424 545
* 546 546
+ 547 424
+ 318 548
* 549 549
+ 550 318
s 551
+ 552 1
v n13
s 554
* 555 523
s 556
= 553 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 551
= 530 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
* 504 128
* 249 424
+ 464 17
+ 287 113
+ 505 1
+ 318 5
+ 575 576
* 577 577
+ 578 575
+ 574 579
* 580 580
+ 581 574
+ 573 582
* 583 583
+ 584 573
+ 572 585
* 586 586
+ 587 572
+ 571 588
* 589 589
+ 590 571
= 554 591
imp 592 89
imp 570 593
imp 594 89
imp 595 89
imp 539 596
imp 597 89
imp 598 89
imp 503 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 497 640
imp 497 89
* 160 424
s 643
= 7 644
imp 645 89
all 646
imp 647 89
* 1 644
+ 649 5
= 318 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 648 655
imp 656 89
+ 17 230
* 658 658
+ 659 17
+ 113 660
* 661 661
+ 662 113
+ 128 663
* 664 664
+ 665 128
+ 424 666
* 667 667
+ 668 424
= 318 669
imp 670 89
all 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 688 89
imp 657 689
imp 690 89
imp 642 691
imp 692 89
imp 641 693
imp 694 89
imp 269 695
imp 463 696
all 697
all 698
imp 699 89
imp 457 700
imp 701 89
imp 702 89
imp 456 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 455 717
imp 439 718
imp 423 719
all 720
all 721
all 722
s 424
* 724 17
s 725
= 317 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 128
= 113 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
= 424 230
imp 269 688
imp 254 741
all 742
all 743
imp 744 89
imp 740 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 750 89
all 751
imp 752 89
imp 753 89
imp 739 754
imp 755 89
imp 756 89
imp 723 757
imp 758 89
imp 759 89
imp 417 760
imp 761 89
imp 762 89
imp 402 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
all 777
all 778
all 779
s 500
= 161 781
imp 782 89
all 783
imp 784 89
* 5 530
s 786
+ 787 1
= 788 298
imp 789 89
all 790
imp 791 89
+ 303 786
= 128 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 792 798
imp 799 89
imp 269 800
imp 291 801
all 802
all 803
imp 804 335
imp 805 89
imp 806 89
imp 286 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 815 381
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 269 823
imp 785 824
all 825
all 826
imp 827 89
imp 740 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
* 51 424
s 837
= 317 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 128
= 318 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
= 419 249
imp 852 89
all 853
imp 854 89
* 418 287
s 856
= 161 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 17
= 464 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
* 440 287
s 871
= 7 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 5
= 464 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
s 292
= 161 886
imp 887 89
all 888
imp 889 89
= 483 292
imp 891 89
all 892
imp 893 89
imp 894 492
imp 895 89
imp 896 89
imp 482 897
imp 898 89
imp 899 640
imp 899 89
imp 901 691
imp 902 89
imp 900 903
imp 904 89
imp 269 905
imp 890 906
all 907
all 908
imp 909 89
imp 457 910
imp 911 89
imp 912 89
imp 456 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 885 927
imp 870 928
imp 855 929
all 930
all 931
all 932
s 505
* 934 424
s 935
= 419 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 113
= 318 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 785 741
all 950
all 951
imp 952 89
imp 457 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
imp 949 962
imp 963 89
imp 964 89
imp 933 965
imp 966 89
imp 967 89
imp 851 968
imp 969 89
imp 970 89
imp 836 971
imp 972 89
= 161 934
imp 974 89
all 975
imp 976 89
s 287
= 7 978
imp 979 89
all 980
imp 981 89
s 216
+ 983 1
* 250 554
s 985
= 984 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 216
= 502 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
+ 424 212
* 1000 1000
+ 1001 424
+ 318 1002
* 1003 1003
+ 1004 318
+ 505 1005
* 1006 1006
+ 1007 505
+ 287 1008
* 1009 1009
+ 1010 287
s 1011
+ 1012 1
* 465 5
s 1014
= 1013 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 1011
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 999 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 982 1055
imp 977 1056
imp 973 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
v n16
s 1068
* 1069 292
s 1070
= 984 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 216
= 523 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
+ 249 464
* 1085 1085
+ 1086 249
+ 504 1087
* 1088 1088
+ 1089 504
+ 500 1090
* 1091 1091
+ 1092 500
+ 554 1093
* 1094 1094
+ 1095 554
+ 502 1096
* 1097 1097
+ 1098 502
s 1099
+ 1100 1
* 459 5
s 1102
= 1101 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 1099
= 17 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
imp 1116 89
imp 1084 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
= 1013 1103
imp 1126 89
all 1127
imp 1128 89
+ 1108 1011
= 17 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1129 1135
imp 1136 89
imp 1137 89
imp 1084 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
= 504 424
= 249 128
= 464 113
= 287 17
= 505 5
= 318 1
imp 1152 89
imp 1151 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
imp 1158 89
imp 1149 1159
imp 1160 89
imp 1161 89
imp 1148 1162
imp 1163 89
imp 1164 89
imp 1147 1165
imp 1166 89
imp 1146 1167
imp 1125 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
= 161 978
imp 1186 89
all 1187
imp 1188 89
* 51 505
s 1190
= 984 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 216
= 287 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
* 316 5
s 1205
= 419 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 113
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
* 5 458
s 1229
+ 1230 1
= 1231 298
imp 1232 89
all 1233
imp 1234 89
+ 303 1229
= 128 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 269 1243
imp 291 1244
all 1245
all 1246
imp 1247 335
imp 1248 89
imp 1249 89
imp 286 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 381
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1228 1266
imp 1189 1267
imp 973 1268
all 1269
all 1270
all 1271
all 1272
all 1273
all 1274
all 1275
all 1276
all 1277
= 318 230
= 161 555
imp 1280 89
all 1281
imp 1282 89
v n20
* 5 1284
s 1285
+ 1286 1
= 1287 298
imp 1288 89
all 1289
imp 1290 89
+ 303 1285
= 128 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1291 1297
imp 1298 89
imp 269 1299
imp 291 1300
all 1301
all 1302
imp 1303 335
imp 1304 89
imp 1305 89
imp 286 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 381
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 269 1322
imp 1283 1323
all 1324
all 1325
imp 1326 89
imp 1279 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
+ 724 1
* 51 318
s 1337
= 1336 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 424
= 505 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
= 419 504
imp 1352 89
all 1353
imp 1354 89
* 418 464
s 1356
= 161 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 17
= 249 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
* 440 464
s 1371
= 7 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 5
= 249 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
s 523
= 161 1386
imp 1387 89
all 1388
imp 1389 89
= 483 523
imp 1391 89
all 1392
imp 1393 89
imp 1394 492
imp 1395 89
imp 1396 89
imp 482 1397
imp 1398 89
imp 1399 640
imp 1399 89
imp 1401 691
imp 1402 89
imp 1400 1403
imp 1404 89
imp 269 1405
imp 1390 1406
all 1407
all 1408
imp 1409 89
imp 457 1410
imp 1411 89
imp 1412 89
imp 456 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1385 1427
imp 1370 1428
imp 1355 1429
all 1430
all 1431
all 1432
* 978 318
s 1434
= 317 1435
imp 1436 89
all 1437
imp 1438 89
* 1 1435
+ 1440 128
= 505 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
imp 1283 741
all 1449
all 1450
imp 1451 89
imp 740 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1448 1461
imp 1462 89
imp 1463 89
imp 1433 1464
imp 1465 89
imp 1466 89
imp 1351 1467
imp 1468 89
imp 1469 89
imp 1335 1470
imp 1471 89
= 161 465
imp 1473 89
all 1474
imp 1475 89
s 724
* 1477 287
s 1478
= 984 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 216
= 464 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 1220
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
= 271 418
imp 1501 89
all 1502
imp 1503 89
= 59 316
imp 1505 89
all 1506
imp 1507 89
= 1 418
imp 475 1509
imp 1508 1510
all 1511
imp 1512 89
imp 1504 1513
imp 1514 89
* 418 1
= 1516 464
imp 1517 89
all 1518
imp 1519 89
= 1516 17
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1520 1525
imp 1526 89
imp 1527 89
imp 1515 1528
imp 1529 89
* 459 500
= 1531 502
* 1386 498
s 1533
= 984 1534
imp 1535 89
all 1536
imp 1537 89
v n22
* 1 1534
+ 1540 216
= 1539 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1538 1546
imp 1547 89
* 886 5
s 1549
= 1101 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 1099
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
imp 1563 89
imp 1548 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1548 1138
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 593
imp 1581 89
imp 1582 89
imp 1572 1583
imp 1584 89
imp 1585 89
imp 1532 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1530 1627
imp 1530 89
* 724 287
s 1630
= 984 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 216
= 464 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
imp 1644 1220
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 689
imp 1653 89
imp 1629 1654
imp 1655 89
imp 1628 1656
imp 1657 89
imp 1500 1658
imp 1476 1659
imp 423 1660
imp 1472 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
all 1671
imp 1672 89
imp 1278 1673
imp 1674 89
imp 1675 89
imp 1185 1676
imp 1677 89
imp 1678 89
imp 1067 1679
imp 1680 89
imp 1681 89
imp 780 1682
imp 1683 89
imp 1684 1662
all 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
= 505 230
s 502
= 161 1697
imp 1698 89
all 1699
imp 1700 89
* 5 498
s 1702
+ 1703 1
= 1704 298
imp 1705 89
all 1706
imp 1707 89
+ 303 1702
= 128 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1708 1714
imp 1715 89
imp 269 1716
imp 291 1717
all 1718
all 1719
imp 1720 335
imp 1721 89
imp 1722 89
imp 286 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 381
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 269 1739
imp 1701 1740
all 1741
all 1742
imp 1743 89
imp 1696 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
+ 319 1
= 1753 1191
imp 1754 89
all 1755
imp 1756 89
+ 1196 318
= 287 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1757 1763
imp 1764 89
= 419 500
imp 1766 89
all 1767
imp 1768 89
* 418 249
s 1770
= 161 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 17
= 504 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
* 440 249
s 1785
= 7 1786
imp 1787 89
all 1788
imp 1789 89
* 1 1786
+ 1791 5
= 504 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1790 1797
imp 1798 89
s 530
= 161 1800
imp 1801 89
all 1802
imp 1803 89
= 483 530
imp 1805 89
all 1806
imp 1807 89
imp 1808 492
imp 1809 89
imp 1810 89
imp 482 1811
imp 1812 89
imp 1813 640
imp 1813 89
imp 1815 691
imp 1816 89
imp 1814 1817
imp 1818 89
imp 269 1819
imp 1804 1820
all 1821
all 1822
imp 1823 89
imp 457 1824
imp 1825 89
imp 1826 89
imp 456 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1799 1841
imp 1784 1842
imp 1769 1843
all 1844
all 1845
all 1846
* 465 505
s 1848
= 1336 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 424
= 287 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1701 741
all 1863
all 1864
imp 1865 89
imp 1279 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1862 1875
imp 1876 89
imp 1877 89
imp 1847 1878
imp 1879 89
imp 1880 89
imp 1765 1881
imp 1882 89
imp 1883 89
imp 1752 1884
imp 1885 89
= 317 464
imp 1887 89
all 1888
imp 1889 89
= 419 250
imp 1891 89
all 1892
imp 1893 89
s 934
* 1895 249
s 1896
= 984 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 216
= 504 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
s 1002
+ 1911 1
= 1912 321
imp 1913 89
all 1914
imp 1915 89
+ 326 1002
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1924 89
imp 1910 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
= 271 316
imp 1937 89
all 1938
imp 1939 89
= 59 724
imp 1941 89
all 1942
imp 1943 89
= 1 316
imp 475 1945
imp 1944 1946
all 1947
imp 1948 89
imp 1940 1949
imp 1950 89
* 316 1
= 1952 249
imp 1953 89
all 1954
imp 1955 89
= 1952 113
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1956 1961
imp 1962 89
imp 1963 89
imp 1951 1964
imp 1965 89
* 978 128
= 1967 505
* 781 458
s 1969
= 984 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 216
= 1068 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
+ 318 113
* 1984 1984
+ 1985 318
+ 505 1986
* 1987 1987
+ 1988 505
s 1989
+ 1990 1
s 504
* 1992 5
s 1993
= 1991 1994
imp 1995 89
all 1996
imp 1997 89
* 1 1994
+ 1999 1989
= 17 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1998 2005
imp 2006 89
imp 2007 89
imp 1983 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
* 978 5
s 2020
= 1912 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 1002
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
imp 2034 89
imp 1983 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
* 113 1
= 318 2047
= 424 69
imp 2049 89
imp 2048 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
imp 2055 89
imp 2019 2056
imp 2057 89
imp 2058 89
imp 1968 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1966 2076
imp 1966 89
* 934 249
s 2079
= 984 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 216
= 504 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
imp 2093 1925
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2078 2104
imp 2105 89
imp 2077 2106
imp 2107 89
imp 1936 2108
imp 1894 2109
imp 1890 2110
imp 1886 2111
imp 1684 2112
all 2113
all 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
all 2121
all 2122
all 2123
= 287 230
* 5 1539
s 2126
+ 2127 1
= 2128 298
imp 2129 89
all 2130
imp 2131 89
+ 303 2126
= 128 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 269 2140
imp 291 2141
all 2142
all 2143
imp 2144 335
imp 2145 89
imp 2146 89
imp 286 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 381
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 269 2163
imp 463 2164
all 2165
all 2166
imp 2167 89
imp 2125 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
+ 934 1
* 51 287
s 2178
= 2177 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 505
= 464 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
= 419 554
imp 2193 89
all 2194
imp 2195 89
* 418 504
s 2197
= 161 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 17
= 500 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
* 440 504
s 2212
= 7 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 5
= 500 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
s 1284
= 161 2227
imp 2228 89
all 2229
imp 2230 89
= 483 1284
imp 2232 89
all 2233
imp 2234 89
imp 2235 492
imp 2236 89
imp 2237 89
imp 482 2238
imp 2239 89
imp 2240 640
imp 2240 89
imp 2242 691
imp 2243 89
imp 2241 2244
imp 2245 89
imp 269 2246
imp 2231 2247
all 2248
all 2249
imp 2250 89
imp 457 2251
imp 2252 89
imp 2253 89
imp 456 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2226 2268
imp 2211 2269
imp 2196 2270
all 2271
all 2272
all 2273
* 250 287
s 2275
= 1753 2276
imp 2277 89
all 2278
imp 2279 89
* 1 2276
+ 2281 318
= 464 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
imp 463 741
all 2290
all 2291
imp 2292 89
imp 1696 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2289 2302
imp 2303 89
imp 2304 89
imp 2274 2305
imp 2306 89
imp 2307 89
imp 2192 2308
imp 2309 89
imp 2310 89
imp 2176 2311
imp 2312 89
= 1336 249
imp 2314 89
all 2315
imp 2316 89
= 317 1992
imp 2318 89
all 2319
imp 2320 89
s 978
* 2322 504
s 2323
= 984 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 216
= 500 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
+ 318 212
* 2338 2338
+ 2339 318
s 2340
+ 2341 1
* 934 5
s 2343
= 2342 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 2340
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
imp 2357 89
imp 2337 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
= 271 724
imp 2370 89
all 2371
imp 2372 89
= 59 319
imp 2374 89
all 2375
imp 2376 89
= 1 724
imp 475 2378
imp 2377 2379
all 2380
imp 2381 89
imp 2373 2382
imp 2383 89
* 724 1
= 2385 504
imp 2386 89
all 2387
imp 2388 89
= 2385 128
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2389 2394
imp 2395 89
imp 2396 89
imp 2384 2397
imp 2398 89
* 465 128
= 2400 287
* 555 1068
s 2402
= 984 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 216
= 292 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
* 781 5
s 2417
= 1991 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 1989
= 17 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
imp 2431 89
imp 2416 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2416 2035
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
= 505 2047
imp 2455 2050
imp 2456 89
imp 2457 89
imp 2454 2458
imp 2459 89
imp 2460 89
imp 2443 2461
imp 2462 89
imp 2463 89
imp 2401 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2399 2481
imp 2399 89
* 978 504
s 2484
= 984 2485
imp 2486 89
all 2487
imp 2488 89
* 1 2485
+ 2490 216
= 500 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 2358
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2483 2509
imp 2510 89
imp 2482 2511
imp 2512 89
imp 2369 2513
imp 2321 2514
imp 2317 2515
imp 2313 2516
imp 1684 2517
= 464 230
= 161 1069
imp 2520 89
all 2521
imp 2522 89
v n23
* 5 2524
s 2525
+ 2526 1
= 2527 298
imp 2528 89
all 2529
imp 2530 89
+ 303 2525
= 128 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 269 2539
imp 291 2540
all 2541
all 2542
imp 2543 335
imp 2544 89
imp 2545 89
imp 286 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 381
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 269 2562
imp 2523 2563
all 2564
all 2565
imp 2566 89
imp 2519 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
+ 978 1
* 51 464
s 2577
= 2576 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 287
= 249 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
= 419 502
imp 2592 89
all 2593
imp 2594 89
* 418 500
s 2596
= 161 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 17
= 554 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
* 440 500
s 2611
= 7 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 5
= 554 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
= 161 499
imp 2626 89
all 2627
imp 2628 89
= 483 498
imp 2630 89
all 2631
imp 2632 89
imp 2633 492
imp 2634 89
imp 2635 89
imp 482 2636
imp 2637 89
imp 2638 640
imp 2638 89
imp 2640 691
imp 2641 89
imp 2639 2642
imp 2643 89
imp 269 2644
imp 2629 2645
all 2646
all 2647
imp 2648 89
imp 457 2649
imp 2650 89
imp 2651 89
imp 456 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2625 2666
imp 2610 2667
imp 2595 2668
all 2669
all 2670
all 2671
* 1992 464
s 2673
= 2177 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 505
= 249 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
imp 2523 741
all 2688
all 2689
imp 2690 89
imp 2125 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2687 2700
imp 2701 89
imp 2702 89
imp 2672 2703
imp 2704 89
imp 2705 89
imp 2591 2706
imp 2707 89
imp 2708 89
imp 2575 2709
imp 2710 89
= 1753 504
imp 2712 89
all 2713
imp 2714 89
= 1336 781
imp 2716 89
all 2717
imp 2718 89
s 465
* 2720 500
s 2721
= 984 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 216
= 554 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 2035
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
= 271 319
imp 2747 89
all 2748
imp 2749 89
= 59 934
imp 2751 89
all 2752
imp 2753 89
= 1 319
imp 475 2755
imp 2754 2756
all 2757
imp 2758 89
imp 2750 2759
imp 2760 89
* 319 1
= 2762 500
imp 2763 89
all 2764
imp 2765 89
= 2762 424
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2766 2771
imp 2772 89
imp 2773 89
imp 2761 2774
imp 2775 89
* 250 128
= 2777 464
* 1697 292
s 2779
= 984 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 216
= 523 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
* 555 5
s 2794
= 1991 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 1989
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2808 89
imp 2793 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2793 2035
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 2053
imp 2832 89
imp 2833 89
imp 2820 2834
imp 2835 89
imp 2836 89
imp 2778 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2776 2854
imp 2776 89
* 465 500
s 2857
= 984 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 216
= 554 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 2871 2035
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2856 2882
imp 2883 89
imp 2855 2884
imp 2885 89
imp 2746 2886
imp 2719 2887
imp 2715 2888
imp 2711 2889
imp 1684 2890
all 2891
= 249 230
v n24
* 5 2894
s 2895
+ 2896 1
= 2897 298
imp 2898 89
all 2899
imp 2900 89
+ 303 2895
= 128 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 269 2909
imp 291 2910
all 2911
all 2912
imp 2913 335
imp 2914 89
imp 2915 89
imp 286 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 381
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 269 2932
imp 890 2933
all 2934
all 2935
imp 2936 89
imp 2893 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
+ 465 1
* 51 249
s 2947
= 2946 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 464
= 504 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
= 419 458
imp 2962 89
all 2963
imp 2964 89
* 418 554
s 2966
= 161 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 17
= 502 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
* 440 554
s 2981
= 7 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 5
= 502 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
s 1539
= 161 2996
imp 2997 89
all 2998
imp 2999 89
= 483 1539
imp 3001 89
all 3002
imp 3003 89
imp 3004 492
imp 3005 89
imp 3006 89
imp 482 3007
imp 3008 89
imp 3009 640
imp 3009 89
imp 3011 691
imp 3012 89
imp 3010 3013
imp 3014 89
imp 269 3015
imp 3000 3016
all 3017
all 3018
imp 3019 89
imp 457 3020
imp 3021 89
imp 3022 89
imp 456 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 2995 3037
imp 2980 3038
imp 2965 3039
all 3040
all 3041
all 3042
* 781 249
s 3044
= 2576 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 287
= 504 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
imp 890 741
all 3059
all 3060
imp 3061 89
imp 2519 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3058 3071
imp 3072 89
imp 3073 89
imp 3043 3074
imp 3075 89
imp 3076 89
imp 2961 3077
imp 3078 89
imp 3079 89
imp 2945 3080
imp 3081 89
= 2177 500
imp 3083 89
all 3084
imp 3085 89
= 419 555
imp 3087 89
all 3088
imp 3089 89
s 250
* 3091 554
s 3092
= 984 3093
imp 3094 89
all 3095
imp 3096 89
* 1 3093
+ 3098 216
= 502 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3097 3104
imp 3105 89
imp 3106 1925
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
= 271 934
imp 3118 89
all 3119
imp 3120 89
= 59 978
imp 3122 89
all 3123
imp 3124 89
= 1 934
imp 475 3126
imp 3125 3127
all 3128
imp 3129 89
imp 3121 3130
imp 3131 89
* 934 1
= 3133 554
imp 3134 89
all 3135
imp 3136 89
= 3133 113
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3137 3142
imp 3143 89
imp 3144 89
imp 3132 3145
imp 3146 89
* 1992 128
= 3148 505
= 984 525
imp 3150 89
all 3151
imp 3152 89
+ 531 216
= 530 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 3161 2008
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3161 2035
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 2053
imp 3184 89
imp 3185 89
imp 3172 3186
imp 3187 89
imp 3188 89
imp 3149 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3147 3206
imp 3147 89
imp 999 1925
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3208 3219
imp 3220 89
imp 3207 3221
imp 3222 89
imp 3117 3223
imp 3090 3224
imp 3086 3225
imp 3082 3226
imp 1684 3227
all 3228
all 3229
= 504 230
v n25
* 5 3232
s 3233
+ 3234 1
= 3235 298
imp 3236 89
all 3237
imp 3238 89
+ 303 3233
= 128 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
imp 269 3247
imp 291 3248
all 3249
all 3250
imp 3251 335
imp 3252 89
imp 3253 89
imp 286 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 381
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 269 3270
imp 1390 3271
all 3272
all 3273
imp 3274 89
imp 3231 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
+ 250 1
* 51 504
s 3285
= 3284 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 249
= 500 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
= 419 1068
imp 3300 89
all 3301
imp 3302 89
* 418 502
s 3304
= 161 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 17
= 458 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
* 440 502
s 3319
= 7 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 5
= 458 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
s 2524
= 161 3334
imp 3335 89
all 3336
imp 3337 89
= 483 2524
imp 3339 89
all 3340
imp 3341 89
imp 3342 492
imp 3343 89
imp 3344 89
imp 482 3345
imp 3346 89
imp 3347 640
imp 3347 89
imp 3349 691
imp 3350 89
imp 3348 3351
imp 3352 89
imp 269 3353
imp 3338 3354
all 3355
all 3356
imp 3357 89
imp 457 3358
imp 3359 89
imp 3360 89
imp 456 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3333 3375
imp 3318 3376
imp 3303 3377
all 3378
all 3379
all 3380
* 555 504
s 3382
= 2946 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 464
= 500 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
imp 1390 741
all 3397
all 3398
imp 3399 89
imp 2893 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3396 3409
imp 3410 89
imp 3411 89
imp 3381 3412
imp 3413 89
imp 3414 89
imp 3299 3415
imp 3416 89
imp 3417 89
imp 3283 3418
imp 3419 89
= 317 554
imp 3421 89
all 3422
imp 3423 89
= 419 1697
imp 3425 89
all 3426
imp 3427 89
* 1895 502
s 3429
= 984 3430
imp 3431 89
all 3432
imp 3433 89
* 1 3430
+ 3435 216
= 458 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3434 3441
imp 3442 89
imp 3443 1925
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
= 1952 502
imp 3455 89
all 3456
imp 3457 89
imp 3458 1961
imp 3459 89
imp 3460 89
imp 1951 3461
imp 3462 89
* 781 530
s 3464
= 984 3465
imp 3466 89
all 3467
imp 3468 89
* 1 3465
+ 3470 216
= 1284 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3469 3476
imp 3477 89
imp 3478 2008
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3478 2035
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 2053
imp 3501 89
imp 3502 89
imp 3489 3503
imp 3504 89
imp 3505 89
imp 1968 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3463 3523
imp 3463 89
* 934 502
s 3526
= 984 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 216
= 458 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
imp 3540 1925
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3525 3551
imp 3552 89
imp 3524 3553
imp 3554 89
imp 3454 3555
imp 3428 3556
imp 3424 3557
imp 3420 3558
imp 1684 3559
all 3560
all 3561
all 3562
= 500 230
v n26
* 5 3565
s 3566
+ 3567 1
= 3568 298
imp 3569 89
all 3570
imp 3571 89
+ 303 3566
= 128 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
imp 269 3580
imp 291 3581
all 3582
all 3583
imp 3584 335
imp 3585 89
imp 3586 89
imp 286 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 381
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 269 3603
imp 1804 3604
all 3605
all 3606
imp 3607 89
imp 3564 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
+ 1992 1
* 51 500
s 3618
= 3617 3619
imp 3620 89
all 3621
imp 3622 89
* 1 3619
+ 3624 504
= 554 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3623 3630
imp 3631 89
= 419 292
imp 3633 89
all 3634
imp 3635 89
* 418 458
s 3637
= 161 3638
imp 3639 89
all 3640
imp 3641 89
* 1 3638
+ 3643 17
= 1068 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3642 3649
imp 3650 89
* 440 458
s 3652
= 7 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 5
= 1068 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
s 2894
= 161 3667
imp 3668 89
all 3669
imp 3670 89
= 483 2894
imp 3672 89
all 3673
imp 3674 89
imp 3675 492
imp 3676 89
imp 3677 89
imp 482 3678
imp 3679 89
imp 3680 640
imp 3680 89
imp 3682 691
imp 3683 89
imp 3681 3684
imp 3685 89
imp 269 3686
imp 3671 3687
all 3688
all 3689
imp 3690 89
imp 457 3691
imp 3692 89
imp 3693 89
imp 456 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3666 3708
imp 3651 3709
imp 3636 3710
all 3711
all 3712
all 3713
* 1697 500
s 3715
= 1336 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 424
= 554 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 1804 741
all 3730
all 3731
imp 3732 89
imp 1279 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3729 3742
imp 3743 89
imp 3744 89
imp 3714 3745
imp 3746 89
imp 3747 89
imp 3632 3748
imp 3749 89
imp 3750 89
imp 3616 3751
imp 3752 89
= 317 502
imp 3754 89
all 3755
imp 3756 89
= 419 459
imp 3758 89
all 3759
imp 3760 89
* 1895 458
s 3762
= 984 3763
imp 3764 89
all 3765
imp 3766 89
* 1 3763
+ 3768 216
= 1068 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3767 3774
imp 3775 89
imp 3776 1925
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
= 1952 458
imp 3788 89
all 3789
imp 3790 89
imp 3791 1961
imp 3792 89
imp 3793 89
imp 1951 3794
imp 3795 89
* 781 1284
s 3797
= 984 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 216
= 498 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 2008
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3811 2035
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 2053
imp 3834 89
imp 3835 89
imp 3822 3836
imp 3837 89
imp 3838 89
imp 1968 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3796 3856
imp 3796 89
* 934 458
s 3859
= 984 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 216
= 1068 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
imp 3873 1925
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3858 3884
imp 3885 89
imp 3857 3886
imp 3887 89
imp 3787 3888
imp 3761 3889
imp 3757 3890
imp 3753 3891
imp 1684 3892
all 3893
all 3894
all 3895
all 3896
v n27
* 5 3898
s 3899
+ 3900 1
= 3901 298
imp 3902 89
all 3903
imp 3904 89
+ 303 3899
= 128 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 269 3913
imp 291 3914
all 3915
all 3916
imp 3917 335
imp 3918 89
imp 3919 89
imp 286 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 381
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 269 3936
imp 2231 3937
all 3938
all 3939
imp 3940 89
imp 1696 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
* 51 554
s 3950
= 1753 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 318
= 502 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
= 419 523
imp 3965 89
all 3966
imp 3967 89
* 418 1068
s 3969
= 161 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 17
= 292 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
* 440 1068
s 3984
= 7 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 5
= 292 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
s 3232
= 161 3999
imp 4000 89
all 4001
imp 4002 89
= 483 3232
imp 4004 89
all 4005
imp 4006 89
imp 4007 492
imp 4008 89
imp 4009 89
imp 482 4010
imp 4011 89
imp 4012 640
imp 4012 89
imp 4014 691
imp 4015 89
imp 4013 4016
imp 4017 89
imp 269 4018
imp 4003 4019
all 4020
all 4021
imp 4022 89
imp 457 4023
imp 4024 89
imp 4025 89
imp 456 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 3998 4040
imp 3983 4041
imp 3968 4042
all 4043
all 4044
all 4045
* 459 554
s 4047
= 1336 4048
imp 4049 89
all 4050
imp 4051 89
* 1 4048
+ 4053 424
= 502 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4052 4059
imp 4060 89
imp 2231 741
all 4062
all 4063
imp 4064 89
imp 1279 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4061 4074
imp 4075 89
imp 4076 89
imp 4046 4077
imp 4078 89
imp 4079 89
imp 3964 4080
imp 4081 89
imp 4082 89
imp 3949 4083
imp 4084 89
= 317 458
imp 4086 89
all 4087
imp 4088 89
= 419 1069
imp 4090 89
all 4091
imp 4092 89
* 1895 1068
s 4094
= 984 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 216
= 292 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
imp 4108 1925
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
= 1952 1068
imp 4120 89
all 4121
imp 4122 89
imp 4123 1961
imp 4124 89
imp 4125 89
imp 1951 4126
imp 4127 89
* 781 498
s 4129
= 984 4130
imp 4131 89
all 4132
imp 4133 89
* 1 4130
+ 4135 216
= 1539 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4134 4141
imp 4142 89
imp 4143 2008
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4143 2035
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 2053
imp 4166 89
imp 4167 89
imp 4154 4168
imp 4169 89
imp 4170 89
imp 1968 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4128 4188
imp 4128 89
* 934 1068
s 4191
= 984 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 216
= 292 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
imp 4205 1925
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4190 4216
imp 4217 89
imp 4189 4218
imp 4219 89
imp 4119 4220
imp 4093 4221
imp 4089 4222
imp 4085 4223
imp 1684 4224
all 4225
all 4226
all 4227
all 4228
all 4229
v n28
* 5 4231
s 4232
+ 4233 1
= 4234 298
imp 4235 89
all 4236
imp 4237 89
+ 303 4232
= 128 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 269 4246
imp 291 4247
all 4248
all 4249
imp 4250 335
imp 4251 89
imp 4252 89
imp 286 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 381
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 269 4269
imp 2629 4270
all 4271
all 4272
imp 4273 89
imp 1696 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
= 458 1758
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 1757 4287
imp 4288 89
= 419 530
imp 4290 89
all 4291
imp 4292 89
= 523 1777
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 1775 4298
imp 4299 89
= 523 1792
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 1790 4305
imp 4306 89
s 3565
= 161 4308
imp 4309 89
all 4310
imp 4311 89
= 483 3565
imp 4313 89
all 4314
imp 4315 89
imp 4316 492
imp 4317 89
imp 4318 89
imp 482 4319
imp 4320 89
imp 4321 640
imp 4321 89
imp 4323 691
imp 4324 89
imp 4322 4325
imp 4326 89
imp 269 4327
imp 4312 4328
all 4329
all 4330
imp 4331 89
imp 457 4332
imp 4333 89
imp 4334 89
imp 456 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4307 4349
imp 4300 4350
imp 4293 4351
all 4352
all 4353
all 4354
* 1069 505
s 4356
= 1336 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 424
= 458 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 2629 741
all 4371
all 4372
imp 4373 89
imp 1279 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4370 4383
imp 4384 89
imp 4385 89
imp 4355 4386
imp 4387 89
imp 4388 89
imp 4289 4389
imp 4390 89
imp 4391 89
imp 4282 4392
imp 4393 89
= 317 1068
imp 4395 89
all 4396
imp 4397 89
= 419 886
imp 4399 89
all 4400
imp 4401 89
= 523 1903
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 1901 4407
imp 4408 89
imp 4409 1925
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
= 1952 292
imp 4421 89
all 4422
imp 4423 89
imp 4424 1961
imp 4425 89
imp 4426 89
imp 1951 4427
imp 4428 89
= 2524 1976
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 1974 4434
imp 4435 89
imp 4436 2008
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4436 2035
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 2053
imp 4459 89
imp 4460 89
imp 4447 4461
imp 4462 89
imp 4463 89
imp 1968 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4429 4481
imp 4429 89
= 523 2086
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 2084 4488
imp 4489 89
imp 4490 1925
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4483 4501
imp 4502 89
imp 4482 4503
imp 4504 89
imp 4420 4505
imp 4402 4506
imp 4398 4507
imp 4394 4508
imp 1684 4509
all 4510
all 4511
all 4512
all 4513
all 4514
all 4515
v n29
* 5 4517
s 4518
+ 4519 1
= 4520 298
imp 4521 89
all 4522
imp 4523 89
+ 303 4518
= 128 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 269 4532
imp 291 4533
all 4534
all 4535
imp 4536 335
imp 4537 89
imp 4538 89
imp 286 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 381
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 269 4555
imp 3000 4556
all 4557
all 4558
imp 4559 89
imp 1696 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
= 419 1284
imp 4569 89
all 4570
imp 4571 89
s 3898
= 161 4573
imp 4574 89
all 4575
imp 4576 89
= 483 3898
imp 4578 89
all 4579
imp 4580 89
imp 4581 492
imp 4582 89
imp 4583 89
imp 482 4584
imp 4585 89
imp 4586 640
imp 4586 89
imp 4588 691
imp 4589 89
imp 4587 4590
imp 4591 89
imp 269 4592
imp 4577 4593
all 4594
all 4595
imp 4596 89
imp 457 4597
imp 4598 89
imp 4599 89
imp 456 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 1799 4614
imp 1784 4615
imp 4572 4616
all 4617
all 4618
all 4619
* 886 505
s 4621
= 1336 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 424
= 287 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
imp 3000 741
all 4636
all 4637
imp 4638 89
imp 1279 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4635 4648
imp 4649 89
imp 4650 89
imp 4620 4651
imp 4652 89
imp 4653 89
imp 1765 4654
imp 4655 89
imp 4656 89
imp 4568 4657
imp 4658 89
= 317 292
imp 4660 89
all 4661
imp 4662 89
= 419 1386
imp 4664 89
all 4665
imp 4666 89
= 1952 523
imp 4668 89
all 4669
imp 4670 89
imp 4671 1961
imp 4672 89
imp 4673 89
imp 1951 4674
imp 4675 89
imp 4676 2076
imp 4676 89
imp 4678 2104
imp 4679 89
imp 4677 4680
imp 4681 89
imp 1936 4682
imp 4667 4683
imp 4663 4684
imp 4659 4685
imp 1684 4686
all 4687
all 4688
all 4689
all 4690
all 4691
all 4692
all 4693
v n30
* 5 4695
s 4696
+ 4697 1
= 4698 298
imp 4699 89
all 4700
imp 4701 89
+ 303 4696
= 128 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4702 4708
imp 4709 89
imp 269 4710
imp 291 4711
all 4712
all 4713
imp 4714 335
imp 4715 89
imp 4716 89
imp 286 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 381
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 269 4733
imp 3338 4734
all 4735
all 4736
imp 4737 89
imp 1696 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
s 4231
= 161 4747
imp 4748 89
all 4749
imp 4750 89
= 483 4231
imp 4752 89
all 4753
imp 4754 89
imp 4755 492
imp 4756 89
imp 4757 89
imp 482 4758
imp 4759 89
imp 4760 640
imp 4760 89
imp 4762 691
imp 4763 89
imp 4761 4764
imp 4765 89
imp 269 4766
imp 4751 4767
all 4768
all 4769
imp 4770 89
imp 457 4771
imp 4772 89
imp 4773 89
imp 456 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 1799 4788
imp 1784 4789
imp 1769 4790
all 4791
all 4792
all 4793
imp 3338 741
all 4795
all 4796
imp 4797 89
imp 1279 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 1862 4807
imp 4808 89
imp 4809 89
imp 4794 4810
imp 4811 89
imp 4812 89
imp 1765 4813
imp 4814 89
imp 4815 89
imp 4746 4816
imp 4817 89
= 419 1800
imp 4819 89
all 4820
imp 4821 89
= 1952 530
imp 4823 89
all 4824
imp 4825 89
imp 4826 1961
imp 4827 89
imp 4828 89
imp 1951 4829
imp 4830 89
imp 4831 2076
imp 4831 89
imp 4833 2104
imp 4834 89
imp 4832 4835
imp 4836 89
imp 1936 4837
imp 4822 4838
imp 1890 4839
imp 4818 4840
imp 1684 4841
all 4842
all 4843
all 4844
all 4845
all 4846
all 4847
all 4848
all 4849
v n31
* 5 4851
s 4852
+ 4853 1
= 4854 298
imp 4855 89
all 4856
imp 4857 89
+ 303 4852
= 128 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 269 4866
imp 291 4867
all 4868
all 4869
imp 4870 335
imp 4871 89
imp 4872 89
imp 286 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 381
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 269 4889
imp 1701 4890
all 4891
all 4892
imp 4893 89
imp 1696 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 1884
imp 4903 89
imp 4904 2111
imp 1684 4905
all 4906
all 4907
all 4908
all 4909
all 4910
all 4911
all 4912
all 4913
all 4914
hyp
spec 2123 249 4916
spec 4915 464 4917
spec 4850 287 4918
spec 4694 505 4919
spec 4516 318 4920
spec 4230 424 4921
spec 3897 128 4922
spec 3563 113 4923
spec 3230 17 4924
spec 2892 5 4925
spec 2518 1 4926
mp 1684 4927 4916
gen 4928
gen 4929
gen 4930
gen 4931
gen 4932
gen 4933
gen 4934
gen 4935
gen 4936
gen 4937
gen 4938
intro 4939
intro 4940
= 318 69
imp 4942 89
imp 2455 4943
imp 4944 89
imp 4945 89
imp 2454 4946
imp 4947 89
imp 4948 89
imp 2443 4949
imp 4950 89
imp 4951 89
imp 2401 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 2399 4969
+ 424 113
* 4971 4971
+ 4972 424
+ 318 4973
* 4974 4974
+ 4975 318
s 4976
+ 4977 1
= 4978 2344
imp 4979 89
all 4980
imp 4981 89
+ 2349 4976
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4982 4988
imp 4989 89
imp 4990 89
imp 2498 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 2483 5002
imp 5003 89
imp 4970 5004
imp 5005 89
* 886 500
= 5007 1068
* 2227 2524
s 5009
= 984 5010
imp 5011 89
all 5012
imp 5013 89
* 1 5010
+ 5015 216
= 2894 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5014 5021
imp 5022 89
* 1800 5
s 5024
= 1101 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 1099
= 17 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
imp 5038 89
imp 5023 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5023 1138
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
+ 502 554
* 5056 5056
+ 5057 502
+ 458 5058
* 5059 5059
+ 5060 458
= 5061 591
imp 5062 89
imp 5055 5063
imp 5064 89
imp 5065 89
imp 5047 5066
imp 5067 89
imp 5068 89
imp 5008 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 2399 5110
+ 505 318
* 5112 5112
+ 5113 505
+ 287 5114
* 5115 5115
+ 5116 287
= 5117 669
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 2101 5137
imp 5138 89
imp 2483 5139
imp 5140 89
imp 5111 5141
imp 5142 89
mp 5111 4916 4916
intro 5144
intro 5145
mp 5142 4916 5146
intro 5147
dne 5148
mp 2399 5149 4916
= 287 2047
= 505 69
imp 5152 89
imp 5151 5153
imp 5154 89
imp 5155 89
imp 2831 5156
imp 5157 89
imp 5158 89
imp 2820 5159
imp 5160 89
imp 5161 89
imp 2778 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
= 3148 249
* 1697 5
s 5181
= 1991 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 1989
= 17 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
imp 5195 89
imp 3161 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
= 464 2047
= 287 69
imp 5209 89
imp 5208 5210
imp 5211 89
imp 5212 89
imp 3183 5213
imp 5214 89
imp 5215 89
imp 5207 5216
imp 5217 89
imp 5218 89
imp 5180 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
* 781 128
= 5237 504
* 1069 530
s 5239
= 984 5240
imp 5241 89
all 5242
imp 5243 89
* 1 5240
+ 5245 216
= 1284 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5244 5251
imp 5252 89
= 1991 1103
imp 5254 89
all 5255
imp 5256 89
+ 1108 1989
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 5253 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5253 2035
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
= 249 2047
= 464 69
imp 5290 89
imp 5289 5291
imp 5292 89
imp 5293 89
imp 5288 5294
imp 5295 89
imp 5296 89
imp 5277 5297
imp 5298 89
imp 5299 89
imp 5238 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
* 555 128
= 5318 500
* 886 1284
s 5320
= 984 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 216
= 498 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
* 1069 5
s 5335
= 1991 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 1989
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 89
imp 5334 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5334 2035
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
= 504 2047
= 249 69
imp 5374 89
imp 5373 5375
imp 5376 89
imp 5377 89
imp 5372 5378
imp 5379 89
imp 5380 89
imp 5361 5381
imp 5382 89
imp 5383 89
imp 5319 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
* 1697 128
= 5402 554
= 1991 1550
imp 5404 89
all 5405
imp 5406 89
+ 1555 1989
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
imp 1548 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 1548 2035
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 500 2047
= 504 69
imp 5440 89
imp 5439 5441
imp 5442 89
imp 5443 89
imp 5438 5444
imp 5445 89
imp 5446 89
imp 5427 5447
imp 5448 89
imp 5449 89
imp 5403 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
* 459 128
= 5468 502
* 1800 1539
s 5470
= 984 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 216
= 2524 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
* 1386 5
s 5485
= 1991 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 1989
= 17 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
imp 5499 89
imp 5484 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5484 2035
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
= 554 2047
= 500 69
imp 5524 89
imp 5523 5525
imp 5526 89
imp 5527 89
imp 5522 5528
imp 5529 89
imp 5530 89
imp 5511 5531
imp 5532 89
imp 5533 89
imp 5469 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
* 1069 128
= 5552 458
= 1991 5025
imp 5554 89
all 5555
imp 5556 89
+ 5030 1989
= 17 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5557 5563
imp 5564 89
imp 5565 89
imp 5023 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5023 2035
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
= 502 2047
= 554 69
imp 5590 89
imp 5589 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 89
imp 5577 5597
imp 5598 89
imp 5599 89
imp 5553 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
* 886 128
= 5618 1068
* 499 2894
s 5620
= 984 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 216
= 3232 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
* 2227 5
s 5635
= 1991 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 1989
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 89
imp 5634 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5634 2035
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
= 458 2047
= 502 69
imp 5674 89
imp 5673 5675
imp 5676 89
imp 5677 89
imp 5672 5678
imp 5679 89
imp 5680 89
imp 5661 5681
imp 5682 89
imp 5683 89
imp 5619 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
* 1386 128
= 5702 292
* 2996 3232
s 5704
= 984 5705
imp 5706 89
all 5707
imp 5708 89
* 1 5705
+ 5710 216
= 3565 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5709 5716
imp 5717 89
* 499 5
s 5719
= 1991 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 1989
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
imp 5733 89
imp 5718 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5718 2035
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
= 1068 2047
= 458 69
imp 5758 89
imp 5757 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 89
imp 5745 5765
imp 5766 89
imp 5767 89
imp 5703 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
* 1800 128
= 5786 523
* 3334 3565
s 5788
= 984 5789
imp 5790 89
all 5791
imp 5792 89
* 1 5789
+ 5794 216
= 3898 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5793 5800
imp 5801 89
* 2996 5
s 5803
= 1991 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 1989
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 89
imp 5802 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5802 2035
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
= 292 2047
= 1068 69
imp 5842 89
imp 5841 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 89
imp 5829 5849
imp 5850 89
imp 5851 89
imp 5787 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
* 2227 128
= 5870 530
* 3667 3898
s 5872
= 984 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 216
= 4231 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
* 3334 5
s 5887
= 1991 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 1989
= 17 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 5901 89
imp 5886 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5886 2035
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
= 523 2047
= 292 69
imp 5926 89
imp 5925 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 5932 89
imp 5913 5933
imp 5934 89
imp 5935 89
imp 5871 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
* 499 128
= 5954 1284
* 3999 4231
s 5956
= 984 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 216
= 4517 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
* 3667 5
s 5971
= 1991 5972
imp 5973 89
all 5974
imp 5975 89
* 1 5972
+ 5977 1989
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5976 5983
imp 5984 89
imp 5985 89
imp 5970 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5970 2035
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
= 530 2047
= 523 69
imp 6010 89
imp 6009 6011
imp 6012 89
imp 6013 89
imp 6008 6014
imp 6015 89
imp 6016 89
imp 5997 6017
imp 6018 89
imp 6019 89
imp 5955 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
* 2996 128
= 6038 498
* 4308 4517
s 6040
= 984 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 216
= 4695 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
* 3999 5
s 6055
= 1991 6056
imp 6057 89
all 6058
imp 6059 89
* 1 6056
+ 6061 1989
= 17 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
imp 6069 89
imp 6054 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6054 2035
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
= 1284 2047
= 530 69
imp 6094 89
imp 6093 6095
imp 6096 89
imp 6097 89
imp 6092 6098
imp 6099 89
imp 6100 89
imp 6081 6101
imp 6102 89
imp 6103 89
imp 6039 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
= 458 571
= 502 572
imp 6123 89
imp 6122 6124
imp 6125 89
* 499 1068
= 6127 1284
= 1912 5636
imp 6129 89
all 6130
imp 6131 89
+ 5641 1002
= 17 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 6140 89
imp 5970 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 6014
imp 6153 89
imp 6154 89
imp 5997 6155
imp 6156 89
imp 6157 89
imp 6128 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
spec 6119 500 4916
* 2227 458
= 6174 530
+ 523 1986
* 6176 6176
+ 6177 523
s 6178
+ 6179 1
= 6180 5888
imp 6181 89
all 6182
imp 6183 89
+ 5893 6178
= 17 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6184 6190
imp 6191 89
imp 6192 89
imp 5886 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
= 1912 5025
imp 6205 89
all 6206
imp 6207 89
+ 5030 1002
= 17 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
imp 6216 89
imp 5886 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
* 502 1
= 523 6229
imp 6230 5927
imp 6231 89
imp 6232 89
imp 6228 6233
imp 6234 89
imp 6235 89
imp 6204 6236
imp 6237 89
imp 6238 89
imp 6175 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
spec 6170 504 4916
* 1800 502
= 6252 523
+ 1068 113
* 6254 6254
+ 6255 1068
+ 292 6256
* 6257 6257
+ 6258 292
s 6259
+ 6260 1
= 6261 5804
imp 6262 89
all 6263
imp 6264 89
+ 5809 6259
= 17 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 6273 89
imp 5802 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
= 1912 5486
imp 6286 89
all 6287
imp 6288 89
+ 5491 1002
= 17 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6289 6295
imp 6296 89
imp 6297 89
imp 5802 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
* 554 1
= 292 6310
* 500 5
= 1068 6312
imp 6313 89
imp 6311 6314
imp 6315 89
imp 6316 89
imp 6309 6317
imp 6318 89
imp 6319 89
imp 6285 6320
imp 6321 89
imp 6322 89
imp 6253 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
spec 6248 249 4916
* 1386 554
= 6333 292
+ 458 113
* 6335 6335
+ 6336 458
+ 1068 6337
* 6338 6338
+ 6339 1068
s 6340
+ 6341 1
= 6342 5720
imp 6343 89
all 6344
imp 6345 89
+ 5725 6340
= 17 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6346 6352
imp 6353 89
imp 6354 89
imp 5718 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
+ 249 212
* 6367 6367
+ 6368 249
s 6369
+ 6370 1
= 6371 1550
imp 6372 89
all 6373
imp 6374 89
+ 1555 6369
= 17 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 89
imp 5718 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
* 500 1
= 1068 6396
* 504 318
= 458 6398
imp 6399 89
imp 6397 6400
imp 6401 89
imp 6402 89
imp 6395 6403
imp 6404 89
imp 6405 89
imp 6366 6406
imp 6407 89
imp 6408 89
imp 6334 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
spec 6329 424 4916
+ 502 113
* 6416 6416
+ 6417 502
+ 458 6418
* 6419 6419
+ 6420 458
s 6421
+ 6422 1
= 6423 5636
imp 6424 89
all 6425
imp 6426 89
+ 5641 6421
= 17 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6427 6433
imp 6434 89
imp 6435 89
imp 5634 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
* 574 574
+ 6448 287
+ 464 6449
* 6450 6450
+ 6451 464
s 6452
+ 6453 1
= 6454 5336
imp 6455 89
all 6456
imp 6457 89
+ 5341 6452
= 17 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6458 6464
imp 6465 89
imp 6466 89
imp 5634 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6126 89
imp 6478 6479
imp 6480 89
imp 6481 89
imp 6447 6482
imp 6483 89
imp 6484 89
imp 5008 6485
imp 6486 89
spec 6412 128 4916
mp 5008 4916 4916
+ 464 5117
* 6490 6490
+ 6491 464
spec 6445 6492 4916
mp 5047 6493 4916
intro 6494
mp 6447 4916 6495
spec 6476 663 4916
mp 5055 6497 4916
intro 6498
mp 6478 4916 6499
mp 6122 4916 4916
mp 6123 6501 4916
intro 6502
mp 6126 6500 6503
intro 6504
mp 6481 6496 6505
intro 6506
mp 6484 6489 6507
intro 6508
mp 6487 6488 6509
intro 6510
mp 6414 6415 6511
intro 6512
mp 6331 6332 6513
intro 6514
mp 6250 6251 6515
intro 6516
mp 6172 6173 6517
intro 6518
intro 6519
mp 6123 4916 4916
intro 6521
intro 6522
mp 6125 4916 6523
intro 6524
dne 6525
mp 6123 6520 6526
intro 6527
intro 6501
intro 6529
mp 6125 4916 6530
intro 6531
dne 6532
mp 6122 6528 6533
intro 6534
= 5058 588
imp 6536 89
imp 6122 6537
imp 6538 89
= 554 585
imp 6540 89
imp 6123 6541
imp 6542 89
intro 6503
mp 6540 4916 4916
intro 6545
intro 6546
mp 6542 4916 6547
intro 6548
dne 6549
mp 6540 6544 6550
intro 6551
mp 6542 4916 6523
intro 6553
dne 6554
mp 6123 6552 6555
intro 6556
+ 458 502
* 6558 6558
+ 6559 458
+ 6398 1
* 6561 6561
+ 6562 6398
= 6560 6563
= 502 1
imp 6565 89
imp 6399 6566
imp 6567 89
imp 6564 6568
+ 1068 458
* 6570 6570
+ 6571 1068
= 6572 230
= 1068 5
= 458 1
imp 6575 89
imp 6574 6576
imp 6577 89
imp 6573 6578
all 6579
+ 292 17
* 6581 6581
+ 6582 292
= 6583 230
= 292 5
imp 6585 240
imp 6586 89
imp 6584 6587
all 6588
all 6589
spec 246 502 4916
spec 6590 554 6591
spec 6580 572 6592
spec 6569 585 6593
mp 6536 6594 4916
mp 6543 6557 6595
intro 6596
mp 6536 4916 4916
intro 6598
intro 6599
mp 6538 4916 6600
intro 6601
dne 6602
mp 6536 6597 6603
intro 6604
mp 6538 4916 6530
intro 6606
dne 6607
mp 6122 6605 6608
intro 6609
+ 1068 6560
* 6611 6611
+ 6612 1068
* 500 424
+ 6614 1
* 6615 6615
+ 6616 6614
= 6613 6617
= 1068 6614
= 6560 1
imp 6620 89
imp 6619 6621
imp 6622 89
imp 6618 6623
+ 292 6572
* 6625 6625
+ 6626 292
= 6627 230
= 6572 1
imp 6629 89
imp 6585 6630
imp 6631 89
imp 6628 6632
all 6633
+ 523 17
* 6635 6635
+ 6636 523
= 6637 230
= 523 5
imp 6639 240
imp 6640 89
imp 6638 6641
all 6642
all 6643
spec 246 458 4916
spec 6644 5058 6645
spec 6634 571 6646
spec 6624 588 6647
mp 5062 6648 4916
mp 6539 6610 6649
mp 6126 6535 6650
intro 6651
mp 5062 4916 4916
intro 6653
intro 6654
mp 5064 4916 6655
intro 6656
dne 6657
mp 5062 6652 6658
intro 6659
mp 5055 4916 4916
intro 6661
intro 6662
mp 5064 4916 6663
intro 6664
dne 6665
mp 5055 6660 6666
intro 6667
mp 5065 4916 4916
intro 6669
intro 6670
mp 5067 4916 6671
intro 6672
dne 6673
mp 5065 6668 6674
intro 6675
mp 5047 4916 4916
intro 6677
intro 6678
mp 5067 4916 6679
intro 6680
dne 6681
mp 5047 6676 6682
intro 6683
mp 5068 4916 4916
intro 6685
intro 6686
mp 5070 4916 6687
intro 6688
dne 6689
mp 5068 6684 6690
intro 6691
intro 6489
intro 6693
mp 5070 4916 6694
intro 6695
dne 6696
mp 5008 6692 6697
intro 6698
mp 5071 6699 4916
mp 6121 4916 6700
intro 6701
gen 6702
mp 5073 4916 6703
intro 6704
dne 6705
mp 6037 4916 6706
intro 6707
gen 6708
mp 5076 4916 6709
intro 6710
dne 6711
mp 5953 4916 6712
intro 6713
gen 6714
mp 5079 4916 6715
intro 6716
dne 6717
mp 5869 4916 6718
intro 6719
gen 6720
mp 5082 4916 6721
intro 6722
dne 6723
mp 5785 4916 6724
intro 6725
gen 6726
mp 5085 4916 6727
intro 6728
dne 6729
mp 5701 4916 6730
intro 6731
gen 6732
mp 5088 4916 6733
intro 6734
dne 6735
mp 5617 4916 6736
intro 6737
gen 6738
mp 5091 4916 6739
intro 6740
dne 6741
mp 5551 4916 6742
intro 6743
gen 6744
mp 5094 4916 6745
intro 6746
dne 6747
mp 5467 4916 6748
intro 6749
gen 6750
mp 5097 4916 6751
intro 6752
dne 6753
mp 5401 4916 6754
intro 6755
gen 6756
mp 5100 4916 6757
intro 6758
dne 6759
mp 5317 4916 6760
intro 6761
gen 6762
mp 5103 4916 6763
intro 6764
dne 6765
mp 5236 4916 6766
intro 6767
gen 6768
mp 5106 4916 6769
intro 6770
dne 6771
mp 5179 4916 6772
intro 6773
gen 6774
mp 5109 5150 6775
intro 6776
dne 6777
intro 6778
mp 4970 4916 6779
spec 5000 1 4916
mp 2101 6781 4916
intro 6782
intro 6783
mp 5136 4916 4916
intro 6785
intro 6786
mp 5138 4916 6787
intro 6788
dne 6789
mp 5136 6784 6790
intro 6791
mp 2101 4916 4916
intro 6793
intro 6794
mp 5138 4916 6795
intro 6796
dne 6797
mp 2101 6792 6798
intro 6799
mp 5140 4916 4916
intro 6801
intro 6802
mp 5142 4916 6803
intro 6804
dne 6805
mp 2483 6806 4916
mp 5139 6800 6807
intro 6808
mp 5003 6780 6809
intro 6810
intro 6811
= 419 2344
imp 6813 89
all 6814
imp 6815 89
+ 2349 113
= 17 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6816 6822
imp 6823 89
imp 6824 89
imp 2337 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
* 1386 500
= 6834 292
= 1101 5636
imp 6836 89
all 6837
imp 6838 89
+ 5641 1099
= 17 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
imp 6847 89
imp 5634 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 5634 1138
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 593
imp 6865 89
imp 6866 89
imp 6856 6867
imp 6868 89
imp 6869 89
imp 6835 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 2776 6911
imp 2498 6825
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 689
imp 6921 89
imp 2856 6922
imp 6923 89
imp 6912 6924
imp 6925 89
imp 6833 6926
imp 2719 6927
imp 2715 6928
imp 2711 6929
imp 1684 6930
imp 2735 1220
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
= 3133 17
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 3137 6944
imp 6945 89
imp 6946 89
imp 3132 6947
imp 6948 89
* 1800 500
= 6950 502
imp 5718 1564
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 5718 1138
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 593
imp 6968 89
imp 6969 89
imp 6959 6970
imp 6971 89
imp 6972 89
imp 6951 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 6949 7014
imp 6949 89
imp 2871 1220
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 689
imp 7025 89
imp 7016 7026
imp 7027 89
imp 7015 7028
imp 7029 89
imp 6939 7030
imp 1283 7031
imp 3086 7032
imp 3082 7033
imp 1684 7034
all 7035
* 1477 554
s 7037
= 984 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 216
= 502 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
imp 7051 1220
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
= 1516 502
imp 7060 89
all 7061
imp 7062 89
imp 7063 1525
imp 7064 89
imp 7065 89
imp 1515 7066
imp 7067 89
* 1386 3565
s 7069
= 984 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 216
= 3898 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
imp 7083 1564
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7083 1138
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 593
imp 7100 89
imp 7101 89
imp 7091 7102
imp 7103 89
imp 7104 89
imp 1532 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7068 7146
imp 7068 89
* 724 554
s 7149
= 984 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 216
= 502 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 1220
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 689
imp 7172 89
imp 7148 7173
imp 7174 89
imp 7147 7175
imp 7176 89
imp 7059 7177
imp 1701 7178
imp 2196 7179
imp 3420 7180
imp 1684 7181
all 7182
all 7183
= 317 3716
imp 7185 89
all 7186
imp 7187 89
+ 3721 128
= 554 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 740 3733
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7196 7205
imp 7206 89
imp 7207 89
imp 3714 7208
imp 7209 89
imp 7210 89
imp 3632 7211
imp 7212 89
imp 7213 89
imp 3616 7214
imp 7215 89
* 1477 502
s 7217
= 984 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 216
= 458 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
imp 7231 1220
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 1516 458
imp 7240 89
all 7241
imp 7242 89
imp 7243 1525
imp 7244 89
imp 7245 89
imp 1515 7246
imp 7247 89
* 1386 3898
s 7249
= 984 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 216
= 4231 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
imp 7263 1564
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7263 1138
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 593
imp 7280 89
imp 7281 89
imp 7271 7282
imp 7283 89
imp 7284 89
imp 1532 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7248 7326
imp 7248 89
* 724 502
s 7329
= 984 7330
imp 7331 89
all 7332
imp 7333 89
* 1 7330
+ 7335 216
= 458 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7334 7341
imp 7342 89
imp 7343 1220
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 689
imp 7352 89
imp 7328 7353
imp 7354 89
imp 7327 7355
imp 7356 89
imp 7239 7357
imp 463 7358
imp 2595 7359
imp 7216 7360
imp 1684 7361
all 7362
all 7363
all 7364
imp 1279 3941
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
= 1336 3951
imp 7374 89
all 7375
imp 7376 89
+ 3956 424
= 502 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7377 7383
imp 7384 89
= 317 4048
imp 7386 89
all 7387
imp 7388 89
+ 4053 128
= 502 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7389 7395
imp 7396 89
imp 740 4065
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7397 7406
imp 7407 89
imp 7408 89
imp 4046 7409
imp 7410 89
imp 7411 89
imp 7385 7412
imp 7413 89
imp 7414 89
imp 7373 7415
imp 7416 89
* 1477 458
s 7418
= 984 7419
imp 7420 89
all 7421
imp 7422 89
* 1 7419
+ 7424 216
= 1068 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7423 7430
imp 7431 89
imp 7432 1220
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
= 1516 1068
imp 7441 89
all 7442
imp 7443 89
imp 7444 1525
imp 7445 89
imp 7446 89
imp 1515 7447
imp 7448 89
* 1386 4231
s 7450
= 984 7451
imp 7452 89
all 7453
imp 7454 89
* 1 7451
+ 7456 216
= 4517 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7455 7462
imp 7463 89
imp 7464 1564
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7464 1138
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 593
imp 7481 89
imp 7482 89
imp 7472 7483
imp 7484 89
imp 7485 89
imp 1532 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7449 7527
imp 7449 89
* 724 458
s 7530
= 984 7531
imp 7532 89
all 7533
imp 7534 89
* 1 7531
+ 7536 216
= 1068 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
imp 7544 1220
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 689
imp 7553 89
imp 7529 7554
imp 7555 89
imp 7528 7556
imp 7557 89
imp 7440 7558
imp 2523 7559
imp 2965 7560
imp 7417 7561
imp 1684 7562
all 7563
all 7564
all 7565
all 7566
imp 1279 4274
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
= 458 1344
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 1342 7580
imp 7581 89
= 523 1363
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 1361 7587
imp 7588 89
= 523 1378
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 1376 7594
imp 7595 89
imp 7596 4349
imp 7589 7597
imp 4293 7598
all 7599
all 7600
all 7601
* 1069 318
s 7603
= 317 7604
imp 7605 89
all 7606
imp 7607 89
* 1 7604
+ 7609 128
= 458 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7608 7615
imp 7616 89
imp 740 4374
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7617 7626
imp 7627 89
imp 7628 89
imp 7602 7629
imp 7630 89
imp 7631 89
imp 7582 7632
imp 7633 89
imp 7634 89
imp 7575 7635
imp 7636 89
= 292 1485
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 1483 7642
imp 7643 89
imp 7644 1220
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
= 1516 292
imp 7653 89
all 7654
imp 7655 89
imp 7656 1525
imp 7657 89
imp 7658 89
imp 1515 7659
imp 7660 89
= 4695 1541
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 1538 7666
imp 7667 89
imp 7668 1564
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7668 1138
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 593
imp 7685 89
imp 7686 89
imp 7676 7687
imp 7688 89
imp 7689 89
imp 1532 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7661 7731
imp 7661 89
= 292 1637
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 1635 7738
imp 7739 89
imp 7740 1220
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 689
imp 7749 89
imp 7733 7750
imp 7751 89
imp 7732 7752
imp 7753 89
imp 7652 7754
imp 890 7755
imp 3303 7756
imp 7637 7757
imp 1684 7758
all 7759
all 7760
all 7761
all 7762
all 7763
imp 1279 4560
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 1385 4614
imp 1370 7773
imp 4572 7774
all 7775
all 7776
all 7777
* 886 318
s 7779
= 317 7780
imp 7781 89
all 7782
imp 7783 89
* 1 7780
+ 7785 128
= 505 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
imp 740 4639
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7793 7802
imp 7803 89
imp 7804 89
imp 7778 7805
imp 7806 89
imp 7807 89
imp 1351 7808
imp 7809 89
imp 7810 89
imp 7772 7811
imp 7812 89
= 1516 523
imp 7814 89
all 7815
imp 7816 89
imp 7817 1525
imp 7818 89
imp 7819 89
imp 1515 7820
imp 7821 89
imp 7822 1627
imp 7822 89
imp 7824 1654
imp 7825 89
imp 7823 7826
imp 7827 89
imp 1500 7828
imp 1390 7829
imp 3636 7830
imp 7813 7831
imp 1684 7832
all 7833
all 7834
all 7835
all 7836
all 7837
all 7838
imp 1279 4738
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 1385 4788
imp 1370 7848
imp 1355 7849
all 7850
all 7851
all 7852
imp 740 4798
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 1448 7862
imp 7863 89
imp 7864 89
imp 7853 7865
imp 7866 89
imp 7867 89
imp 1351 7868
imp 7869 89
imp 7870 89
imp 7847 7871
imp 7872 89
= 1516 530
imp 7874 89
all 7875
imp 7876 89
imp 7877 1525
imp 7878 89
imp 7879 89
imp 1515 7880
imp 7881 89
imp 7882 1627
imp 7882 89
imp 7884 1654
imp 7885 89
imp 7883 7886
imp 7887 89
imp 1500 7888
imp 1804 7889
imp 423 7890
imp 7873 7891
imp 1684 7892
all 7893
all 7894
all 7895
all 7896
all 7897
all 7898
all 7899
imp 1283 4890
all 7901
all 7902
imp 7903 89
imp 1279 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 1470
imp 7913 89
imp 7914 1661
imp 1684 7915
all 7916
all 7917
all 7918
all 7919
all 7920
all 7921
all 7922
all 7923
spec 1694 504 4916
spec 7924 249 7925
spec 7900 464 7926
spec 7839 287 7927
spec 7764 505 7928
spec 7567 318 7929
spec 7365 424 7930
spec 7184 128 7931
spec 7036 113 7932
spec 6931 660 7933
mp 1684 7934 4916
mp 2313 7935 4916
mp 2317 7936 4916
mp 2321 7937 4916
mp 1933 7938 4916
mp 5143 6812 7939
mp 5006 4916 7940
intro 7941
gen 7942
mp 1935 4916 7943
intro 7944
dne 7945
intro 7946
intro 7947
intro 7948
intro 7949
intro 7950
gen 7951
gen 7952
gen 7953
gen 7954
gen 7955
gen 7956
gen 7957
gen 7958
gen 7959
gen 7960
gen 7961
mp 2124 4941 7962
intro 7963
s 319
* 7965 464
s 7966
= 984 7967
imp 7968 89
all 7969
imp 7970 89
* 1 7967
+ 7972 216
= 249 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7971 7978
imp 7979 89
* 724 5
s 7981
= 419 7982
imp 7983 89
all 7984
imp 7985 89
* 1 7982
+ 7987 113
= 17 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7986 7993
imp 7994 89
imp 7995 89
imp 7980 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
* 1069 500
= 8005 458
= 1101 5486
imp 8007 89
all 8008
imp 8009 89
+ 5491 1099
= 17 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 89
imp 5484 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 5484 1138
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 593
imp 8036 89
imp 8037 89
imp 8027 8038
imp 8039 89
imp 8040 89
imp 8006 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 1966 8082
* 319 464
s 8084
= 984 8085
imp 8086 89
all 8087
imp 8088 89
* 1 8085
+ 8090 216
= 249 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8089 8096
imp 8097 89
imp 8098 7996
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 689
imp 8107 89
imp 2078 8108
imp 8109 89
imp 8083 8110
imp 8111 89
imp 8004 8112
imp 1894 8113
imp 1890 8114
imp 1886 8115
= 161 1992
imp 8117 89
all 8118
imp 8119 89
imp 1910 1220
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
= 2385 17
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 2389 8133
imp 8134 89
imp 8135 89
imp 2384 8136
imp 8137 89
= 5007 502
imp 5023 1564
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 5055 593
imp 8148 89
imp 8149 89
imp 8147 8150
imp 8151 89
imp 8152 89
imp 8139 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8138 8194
imp 8138 89
imp 2093 1220
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 689
imp 8205 89
imp 8196 8206
imp 8207 89
imp 8195 8208
imp 8209 89
imp 8128 8210
imp 8120 8211
imp 2317 8212
imp 2313 8213
all 8214
* 1477 504
s 8216
= 984 8217
imp 8218 89
all 8219
imp 8220 89
* 1 8217
+ 8222 216
= 500 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8221 8228
imp 8229 89
imp 8230 1220
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
= 1516 500
imp 8239 89
all 8240
imp 8241 89
imp 8242 1525
imp 8243 89
imp 8244 89
imp 1515 8245
imp 8246 89
* 1386 2894
s 8248
= 984 8249
imp 8250 89
all 8251
imp 8252 89
* 1 8249
+ 8254 216
= 3232 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8253 8260
imp 8261 89
imp 8262 1564
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8262 1138
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 593
imp 8279 89
imp 8280 89
imp 8270 8281
imp 8282 89
imp 8283 89
imp 1532 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8247 8325
imp 8247 89
* 724 504
s 8328
= 984 8329
imp 8330 89
all 8331
imp 8332 89
* 1 8329
+ 8334 216
= 500 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8333 8340
imp 8341 89
imp 8342 1220
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 689
imp 8351 89
imp 8327 8352
imp 8353 89
imp 8326 8354
imp 8355 89
imp 8238 8356
imp 785 8357
imp 1355 8358
imp 2711 8359
all 8360
all 8361
= 317 3045
imp 8363 89
all 8364
imp 8365 89
+ 3050 128
= 504 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8366 8372
imp 8373 89
imp 740 3062
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8374 8383
imp 8384 89
imp 8385 89
imp 3043 8386
imp 8387 89
imp 8388 89
imp 2961 8389
imp 8390 89
imp 8391 89
imp 2945 8392
imp 8393 89
* 1477 500
s 8395
= 984 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 216
= 554 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
imp 8409 1220
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
= 1516 554
imp 8418 89
all 8419
imp 8420 89
imp 8421 1525
imp 8422 89
imp 8423 89
imp 1515 8424
imp 8425 89
* 1386 3232
s 8427
= 984 8428
imp 8429 89
all 8430
imp 8431 89
* 1 8428
+ 8433 216
= 3565 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8432 8439
imp 8440 89
imp 8441 1564
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8441 1138
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 593
imp 8458 89
imp 8459 89
imp 8449 8460
imp 8461 89
imp 8462 89
imp 1532 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8426 8504
imp 8426 89
* 724 500
s 8507
= 984 8508
imp 8509 89
all 8510
imp 8511 89
* 1 8508
+ 8513 216
= 554 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8512 8519
imp 8520 89
imp 8521 1220
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 689
imp 8530 89
imp 8506 8531
imp 8532 89
imp 8505 8533
imp 8534 89
imp 8417 8535
imp 1283 8536
imp 1769 8537
imp 8394 8538
all 8539
all 8540
all 8541
imp 1279 3275
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
= 1336 3286
imp 8551 89
all 8552
imp 8553 89
+ 3291 424
= 500 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8554 8560
imp 8561 89
= 317 3383
imp 8563 89
all 8564
imp 8565 89
+ 3388 128
= 500 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8566 8572
imp 8573 89
imp 740 3400
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8574 8583
imp 8584 89
imp 8585 89
imp 3381 8586
imp 8587 89
imp 8588 89
imp 8562 8589
imp 8590 89
imp 8591 89
imp 8550 8592
imp 8593 89
imp 8594 7180
all 8595
all 8596
all 8597
all 8598
imp 1279 3608
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
= 554 1344
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 1342 8612
imp 8613 89
= 1068 1363
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 1361 8619
imp 8620 89
= 1068 1378
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 1376 8626
imp 8627 89
imp 8628 3708
imp 8621 8629
imp 3636 8630
all 8631
all 8632
all 8633
* 1697 318
s 8635
= 317 8636
imp 8637 89
all 8638
imp 8639 89
* 1 8636
+ 8641 128
= 554 8642
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 8640 8647
imp 8648 89
imp 8649 7205
imp 8650 89
imp 8651 89
imp 8634 8652
imp 8653 89
imp 8654 89
imp 8614 8655
imp 8656 89
imp 8657 89
imp 8607 8658
imp 8659 89
= 458 1485
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 1483 8665
imp 8666 89
imp 8667 1220
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
= 4231 1541
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 1538 8680
imp 8681 89
imp 8682 1564
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8682 1138
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 593
imp 8699 89
imp 8700 89
imp 8690 8701
imp 8702 89
imp 8703 89
imp 1532 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 7248 8745
= 458 1637
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 1635 8751
imp 8752 89
imp 8753 1220
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 689
imp 8762 89
imp 7328 8763
imp 8764 89
imp 8746 8765
imp 8766 89
imp 8675 8767
imp 463 8768
imp 2595 8769
imp 8660 8770
all 8771
all 8772
all 8773
all 8774
all 8775
imp 1385 4040
imp 1370 8777
imp 3968 8778
all 8779
all 8780
all 8781
* 459 318
s 8783
= 317 8784
imp 8785 89
all 8786
imp 8787 89
* 1 8784
+ 8789 128
= 505 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8788 8795
imp 8796 89
imp 8797 7406
imp 8798 89
imp 8799 89
imp 8782 8800
imp 8801 89
imp 8802 89
imp 1351 8803
imp 8804 89
imp 8805 89
imp 7373 8806
imp 8807 89
imp 7449 1627
imp 7529 1654
imp 8810 89
imp 8809 8811
imp 8812 89
imp 1500 8813
imp 2523 8814
imp 2965 8815
imp 8808 8816
all 8817
all 8818
all 8819
all 8820
all 8821
all 8822
imp 1385 4349
imp 1370 8824
imp 1355 8825
all 8826
all 8827
all 8828
imp 1448 7626
imp 8830 89
imp 8831 89
imp 8829 8832
imp 8833 89
imp 8834 89
imp 1351 8835
imp 8836 89
imp 8837 89
imp 7575 8838
imp 8839 89
imp 7661 1627
imp 7733 1654
imp 8842 89
imp 8841 8843
imp 8844 89
imp 1500 8845
imp 890 8846
imp 423 8847
imp 8840 8848
all 8849
all 8850
all 8851
all 8852
all 8853
all 8854
all 8855
imp 1283 4556
all 8857
all 8858
imp 8859 89
imp 1279 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 1470
imp 8869 89
imp 8870 1661
all 8871
all 8872
all 8873
all 8874
all 8875
all 8876
all 8877
all 8878
mp 1681 4916 4916
intro 8880
intro 8881
mp 1683 4916 8882
intro 8883
dne 8884
mp 1678 4916 4916
intro 8886
intro 8887
mp 1680 8885 8888
intro 8889
dne 8890
mp 1675 4916 4916
intro 8892
intro 8893
mp 1677 8891 8894
intro 8895
dne 8896
mp 1672 4916 4916
intro 8898
intro 8899
mp 1674 8897 8900
intro 8901
dne 8902
spec 1671 464 8903
spec 8879 287 8904
spec 8856 505 8905
spec 8823 318 8906
spec 8776 424 8907
spec 8599 128 8908
spec 8542 113 8909
spec 8362 17 8910
spec 8215 5 8911
spec 8116 1 8912
intro 8913
gen 8914
gen 8915
gen 8916
gen 8917
gen 8918
gen 8919
gen 8920
gen 8921
gen 8922
gen 8923
mp 1695 7964 8924
intro 8925
mp 238 4916 4916
= 226 114
+ 1 113
= 8929 13
imp 8930 238
+ 1 128
= 8932 13
= 128 5
imp 8933 8934
all 8935
spec 46 17 4916
spec 8936 1 8937
spec 8931 113 8938
= 204 1
+ 128 5
= 13 8941
= 1 17
= 1 128
refl 113
law 8945
subst 8944 113 5 4916 8946
refl 5
law 8948
subst 8943 5 113 8947 8949
refl 114
law 8951
subst 8942 113 5 8950 8952
subst 8940 8 114 8953 4916
mp 8928 8939 8954
mp 239 8927 8955
intro 8956
intro 8957
+ 227 5
= 228 8959
= 8932 42
= 128 17
imp 8961 8962
+ 1 424
= 8964 13
= 424 5
imp 8965 8966
all 8967
spec 46 113 4916
spec 8968 5 8969
spec 8963 227 8970
= 212 1
* 1 1
+ 8973 17
+ 211 17
= 8974 8975
= 1 18
= 1 204
refl 226
law 8979
subst 8978 226 8 4916 8980
refl 8
law 8982
subst 8977 8 226 8981 8983
refl 8959
law 8985
subst 8976 226 8 8984 8986
subst 8972 230 8959 8987 4916
mp 8960 8971 8988
mp 238 8958 8989
intro 8990
* 25 25
+ 8992 17
= 212 8993
= 204 25
imp 8994 8995
+ 424 128
* 8997 8997
+ 8998 424
= 8999 230
= 8997 8
imp 9000 9001
all 9002
+ 318 17
* 9004 9004
+ 9005 318
= 9006 230
= 9004 8
imp 9007 9008
all 9009
all 9010
spec 236 113 4916
spec 9011 17 9012
spec 9003 5 9013
spec 8996 1 9014
mp 231 9015 4916
mp 232 8991 9016
intro 9017
gen 9018
gen 9019
gen 9020
gen 9021
mp 247 8926 9022
intro 9023
+ 204 1
= 9025 18
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
= 230 228
= 984 212
imp 9032 89
all 9033
imp 9034 89
s 228
+ 9036 1
= 9037 5
imp 9038 89
all 9039
imp 9040 89
= 216 1
imp 9042 89
imp 9041 9043
spec 181 230 4916
spec 9044 228 9045
s 18
+ 9047 1
= 9048 204
imp 9049 89
all 9050
imp 9051 89
s 226
+ 9053 1
+ 424 5
= 9054 9055
imp 9056 89
all 9057
imp 9058 89
* 9055 9055
+ 9060 424
= 9037 9061
imp 9062 89
all 9063
imp 9064 89
imp 9059 9065
s 4971
+ 9067 1
= 9068 18
imp 9069 89
all 9070
imp 9071 89
s 4973
+ 9073 1
= 9074 216
imp 9075 89
all 9076
imp 9077 89
imp 9072 9078
all 9079
all 9080
spec 224 5 4916
spec 9081 1 9082
spec 222 113 9083
spec 9066 17 9084
= 8 226
imp 9086 89
= 19 204
imp 9088 89
all 9089
imp 9090 89
+ 226 1
= 9092 5
imp 9093 89
all 9094
imp 9095 89
= 18 1
imp 9097 89
= 9054 5
imp 9099 89
all 9100
imp 9101 89
imp 9098 9102
imp 9096 9103
spec 202 8 4916
spec 9104 226 9105
+ 8997 1
= 9107 5
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
= 8 8997
imp 9113 89
all 9114
imp 9115 89
imp 9112 9116
spec 198 226 4916
spec 9117 8 9118
mp 9030 9119 4916
mp 9091 9106 9120
subst 8977 8 226 4916 8983
mp 232 4916 9122
intro 9123
mp 9087 9121 9124
mp 9052 9085 9125
mp 9035 9046 9126
= 1 212
refl 228
law 9129
subst 9128 228 230 4916 9130
mp 9031 9127 9131
mp 89 4916 9132
intro 9133
s 8999
+ 9135 1
= 9136 5
imp 9137 89
all 9138
imp 9139 89
imp 8972 89
imp 9140 9141
spec 181 228 4916
spec 9142 230 9143
s 8997
+ 9145 1
= 9146 136
imp 9147 89
all 9148
imp 9149 89
* 136 136
+ 9151 113
= 9136 9152
imp 9153 89
all 9154
imp 9155 89
imp 9150 9156
+ 318 424
s 9158
+ 9159 1
= 9160 18
imp 9161 89
all 9162
imp 9163 89
* 9158 9158
+ 9165 318
s 9166
+ 9167 1
= 9168 216
imp 9169 89
all 9170
imp 9171 89
imp 9164 9172
all 9173
+ 505 113
s 9175
+ 9176 1
= 9177 18
imp 9178 89
all 9179
imp 9180 89
* 9175 9175
+ 9182 505
s 9183
+ 9184 1
= 9185 216
imp 9186 89
all 9187
imp 9188 89
imp 9181 9189
all 9190
all 9191
spec 224 113 4916
spec 9192 17 9193
spec 9174 5 9194
spec 9157 1 9195
imp 232 89
imp 8940 89
= 9146 5
imp 9199 89
all 9200
imp 9201 89
imp 9198 9202
imp 9111 9203
spec 202 226 4916
spec 9204 8 9205
mp 9029 9206 4916
mp 9197 9207 4916
mp 210 9196 9208
mp 220 9144 9209
mp 231 9210 4916
mp 89 4916 9211
intro 9212
mp 9030 9134 9213
intro 9214
dne 9215
intro 9216
dne 9217
intro 9218
gen 9219
gen 9220
gen 9221
gen 9222
mp 237 9024 9223
intro 9224
+ 211 204
s 9226
+ 9227 1
= 9228 216
imp 9229 89
all 9230
imp 9231 89
= 214 9227
imp 9233 89
all 9234
imp 9235 89
+ 8998 8997
s 9237
= 9136 9238
imp 9239 89
all 9240
imp 9241 89
+ 9238 1
= 9243 5
imp 9244 89
all 9245
imp 9246 89
imp 9247 9140
imp 9242 9248
= 9168 17
imp 9250 89
all 9251
imp 9252 89
= 9168 5
imp 9254 89
all 9255
imp 9256 89
imp 109 9257
imp 9253 9258
all 9259
+ 227 226
s 9261
spec 126 9036 4916
spec 9260 9262 9263
spec 9249 230 9264
+ 212 1
= 9266 9226
imp 9267 89
all 9268
imp 9269 89
+ 8999 1
= 9271 5
imp 9272 89
all 9273
imp 9274 89
= 9136 6
imp 9276 89
all 9277
imp 9278 89
imp 9275 9279
spec 167 228 4916
spec 9280 9261 9281
= 129 204
imp 9283 89
all 9284
imp 9285 89
+ 211 1
= 9287 211
imp 9288 89
all 9289
imp 9290 89
+ 8998 1
= 9292 8998
imp 9293 89
all 9294
imp 9295 89
+ 424 1
= 9297 5
imp 9298 89
all 9299
imp 9300 89
+ 8998 5
= 9271 9302
imp 9303 89
all 9304
imp 9305 89
imp 9301 9306
imp 9296 9307
+ 9165 1
= 9309 9165
imp 9310 89
all 9311
imp 9312 89
+ 9165 17
+ 9314 1
+ 9165 5
= 9315 9316
imp 9317 89
all 9318
imp 9319 89
imp 109 9320
imp 9313 9321
all 9322
+ 5113 1
= 9324 113
imp 9325 89
all 9326
imp 9327 89
+ 5113 17
+ 9329 1
= 9330 136
imp 9331 89
all 9332
imp 9333 89
imp 109 9334
imp 9328 9335
all 9336
all 9337
spec 145 227 4916
spec 9338 227 9339
spec 9323 113 9340
spec 9308 226 9341
spec 92 227 4916
mp 9291 9342 9343
= 9297 9055
imp 9345 89
all 9346
imp 9347 89
spec 103 113 4916
spec 9348 17 9349
mp 9286 9344 9350
mp 9270 9282 9351
mp 9236 9265 9352
* 205 205
+ 9354 1
= 9355 216
imp 9356 89
all 9357
imp 9358 89
= 9228 9354
imp 9360 89
all 9361
imp 9362 89
* 9145 9145
= 9243 9364
imp 9365 89
all 9366
imp 9367 89
+ 9364 1
= 9369 5
imp 9370 89
all 9371
imp 9372 89
imp 9373 9247
imp 9368 9374
+ 9165 9158
s 9376
+ 9377 1
= 9378 17
imp 9379 89
all 9380
imp 9381 89
= 9378 5
imp 9383 89
all 9384
imp 9385 89
imp 109 9386
imp 9382 9387
all 9388
* 9053 9053
spec 126 9262 4916
spec 9389 9390 9391
spec 9375 230 9392
+ 9262 226
= 9394 9390
spec 9361 226 4916
+ 9227 204
= 9397 1
* 17 17
* 17 113
* 113 113
+ 113 9401
+ 113 9402
+ 9400 9403
+ 9400 9404
+ 9399 9405
+ 17 9406
+ 17 9407
+ 51 9408
= 1 9354
= 9354 1
+ 17 113
+ 51 9412
* 9413 9413
+ 113 128
+ 51 9415
* 9416 9416
= 9417 1
+ 9400 9402
+ 9400 9419
+ 9399 9420
+ 17 9421
+ 9413 9422
* 113 128
* 128 128
+ 128 9425
+ 9424 9426
+ 9424 9427
+ 9401 9428
+ 113 9429
+ 9416 9430
= 9431 1
+ 9412 9422
+ 51 9433
+ 9415 9430
+ 51 9435
= 9436 347
= 9435 1
+ 113 9422
+ 17 9439
+ 128 9430
+ 113 9441
= 9442 114
= 9441 1
+ 113 9421
+ 17 9445
+ 128 9429
+ 113 9447
= 9448 114
= 9447 1
+ 113 9420
+ 9399 9451
+ 128 9428
+ 9401 9453
+ 9401 1
= 9454 9455
= 9453 1
+ 113 9419
+ 9400 9458
+ 128 9427
+ 9424 9460
+ 9424 1
= 9461 9462
+ 128 9462
+ 9424 129
= 9464 9465
+ 424 8
+ 5 9297
= 9467 9468
all 9469
spec 34 113 4916
spec 9470 9400 9471
spec 9466 9402 9472
refl 9459
law 9474
subst 9463 9458 9404 9473 9475
spec 9466 9419 9472
subst 9457 9459 9405 9476 9477
refl 9452
law 9479
subst 9456 9451 9405 9478 9480
+ 128 9455
+ 9401 129
= 9482 9483
spec 9470 9399 9471
spec 9484 9420 9485
subst 9450 9452 9406 9481 9486
refl 9446
law 9488
subst 9449 9445 9406 9487 9489
+ 128 114
+ 113 129
= 9491 9492
spec 9470 17 9471
spec 9493 9421 9494
subst 9444 9446 9407 9490 9495
refl 9440
law 9497
subst 9443 9439 9407 9496 9498
+ 9415 1
= 9500 9492
+ 8941 1
+ 128 8
= 9502 9503
all 9504
spec 23 17 4916
spec 9505 113 9506
spec 9501 9422 9507
subst 9438 9440 9408 9499 9508
refl 9434
law 9510
subst 9437 9433 9408 9509 9511
+ 9416 1
+ 51 9500
= 9513 9514
+ 51 5
+ 9516 1
+ 51 8
= 9517 9518
all 9519
spec 23 51 4916
spec 9520 9412 9521
spec 9515 9422 9522
subst 9432 9434 9409 9512 9523
* 51 9413
* 9412 9413
+ 9525 9526
* 51 9416
* 9415 9416
+ 9528 9529
= 9530 1
+ 9413 9526
+ 9416 9529
= 9533 9513
= 9529 1
+ 9399 9400
+ 17 9536
+ 9537 9419
+ 9401 9424
+ 113 9539
+ 9540 9427
= 9541 1
+ 9536 9419
+ 17 9543
+ 9539 9427
+ 113 9545
= 9546 114
+ 9539 1
+ 9401 9462
= 9548 9549
+ 9425 5
+ 9551 1
+ 9425 8
= 9552 9553
all 9554
spec 23 9399 4916
spec 9555 9400 9556
spec 9550 9419 9557
refl 9544
law 9559
subst 9547 9543 9421 9558 9560
+ 9540 1
+ 113 9548
= 9562 9563
spec 9505 9536 9506
spec 9564 9419 9565
subst 9542 9544 9422 9561 9566
* 17 9413
* 113 9413
+ 9568 9569
* 113 9416
* 128 9416
+ 9571 9572
= 9573 1
+ 9537 9569
+ 9540 9572
= 9576 9562
= 9572 1
+ 9400 9401
+ 113 9579
spec 9466 9401 9472
* 113 51
* 113 9412
+ 9582 9583
* 128 51
* 128 9415
+ 9585 9586
= 9587 1
+ 113 9583
+ 128 9586
= 9590 129
= 9586 1
* 113 17
+ 9593 9401
* 128 113
+ 9595 9425
+ 1 9425
= 9596 9597
* 128 1
* 1 128
= 9599 9600
spec 66 113 4916
spec 9601 17 9602
refl 9594
law 9604
subst 9598 9593 9400 9603 9605
* 128 114
+ 9595 9599
= 9607 9608
* 424 8
* 424 5
* 424 1
+ 9611 9612
= 9610 9613
all 9614
spec 74 113 4916
spec 9615 17 9616
spec 9609 113 9617
subst 9592 9594 9579 9606 9618
refl 9589
law 9620
subst 9591 9583 9579 9619 9621
+ 1 9586
= 9587 9623
spec 53 113 4916
refl 9584
law 9626
subst 9624 9582 113 9625 9627
subst 9588 9589 9580 9622 9628
* 128 347
+ 9585 9599
= 9630 9631
spec 9615 51 9616
spec 9632 9412 9633
subst 9578 9584 9580 9629 9634
subst 9578 9580 9419 9581 9635
refl 9575
law 9637
subst 9577 9569 9419 9636 9638
+ 1 9572
= 9573 9640
= 9571 1
* 17 51
* 17 9412
+ 9643 9644
* 113 9415
+ 9582 9646
= 9647 1
+ 17 9644
+ 113 9646
= 9650 114
* 113 114
+ 9401 2047
= 9652 9653
* 128 8
* 128 5
+ 9656 9599
= 9655 9657
all 9658
spec 74 17 4916
spec 9659 17 9660
spec 9654 113 9661
refl 9649
law 9663
subst 9651 9644 9536 9662 9664
+ 1 9646
= 9647 9666
spec 53 17 4916
refl 9645
law 9669
subst 9667 9643 17 9668 9670
subst 9648 9649 9537 9665 9671
* 113 347
+ 9582 2047
= 9673 9674
spec 9659 51 9660
spec 9675 9412 9676
subst 9642 9645 9537 9672 9677
refl 9570
law 9679
subst 9641 9568 9537 9678 9680
subst 9574 9575 9538 9639 9681
* 9415 1
+ 2047 9599
= 9683 9684
* 8941 1
+ 9599 59
= 9686 9687
all 9688
spec 80 17 4916
spec 9689 113 9690
spec 9685 9413 9691
subst 9535 9570 9538 9682 9692
subst 9535 9538 9422 9567 9693
refl 9532
law 9695
subst 9534 9526 9422 9694 9696
+ 1 9529
= 9530 9698
= 9528 1
* 51 51
* 51 9412
+ 9701 9702
* 51 9415
+ 9701 9704
= 9705 1
+ 51 9702
+ 51 9704
= 9708 347
= 9704 1
* 51 113
+ 403 9711
* 51 128
+ 9711 9713
= 9714 1
+ 17 9711
+ 113 9713
= 9717 114
spec 56 113 4916
refl 9716
law 9720
subst 9718 9711 113 9719 9721
+ 1 9713
= 9714 9723
spec 56 17 4916
refl 9712
law 9726
subst 9724 403 17 9725 9727
subst 9715 9716 9412 9722 9728
* 51 114
+ 9711 55
= 9730 9731
* 51 8
+ 272 55
= 9733 9734
all 9735
spec 74 51 4916
spec 9736 17 9737
spec 9732 113 9738
subst 9710 9712 9412 9729 9739
refl 9707
law 9741
subst 9709 9702 9412 9740 9742
+ 1 9704
= 9705 9744
spec 56 51 4916
refl 9703
law 9747
subst 9745 9701 51 9746 9748
subst 9706 9707 9413 9743 9749
* 51 347
+ 9701 55
= 9751 9752
spec 9736 51 9737
spec 9753 9412 9754
subst 9700 9703 9413 9750 9755
refl 9527
law 9757
subst 9699 9525 9413 9756 9758
subst 9531 9532 9423 9697 9759
* 9416 1
+ 55 9683
= 9761 9762
* 9516 1
+ 55 59
= 9764 9765
all 9766
spec 80 51 4916
spec 9767 9412 9768
spec 9763 9413 9769
subst 9418 9527 9423 9760 9770
subst 9418 9423 9409 9524 9771
* 9413 9053
* 9416 205
= 9774 9761
= 205 1
+ 9412 51
+ 9415 51
= 9778 1
+ 51 113
+ 17 9780
+ 113 347
+ 51 114
= 9782 9783
+ 5 129
= 9503 9785
all 9786
spec 34 17 4916
spec 9787 51 9788
spec 9784 113 9789
+ 113 51
+ 17 9791
+ 128 51
+ 113 9793
= 9794 114
= 129 8932
spec 15 113 4916
spec 9796 51 9797
refl 9792
law 9799
subst 9795 9791 9780 9798 9800
spec 9501 51 9507
subst 9779 9792 9781 9801 9802
subst 9779 9781 9413 9790 9803
s 9412
= 1 9778
+ 9412 0
s 9807
+ 9415 0
s 9809
= 9810 185
add0 9412
law 9812
refl 9808
law 9814
subst 9811 9807 9412 9813 9815
addS 9412 0
law 9817
subst 9779 9808 9805 9816 9818
refl 9777
law 9820
subst 9806 9777 9805 9819 9821
= 205 185
spec 9796 17 9797
refl 9053
law 9825
subst 9823 226 9412 9824 9826
subst 9776 9805 9777 9822 9827
subst 9776 9777 9413 9804 9828
refl 9773
law 9830
subst 9775 9053 9413 9829 9831
* 1 205
= 9354 9833
refl 9390
law 9835
subst 9834 9053 9413 9829 9836
subst 9411 9773 9414 9832 9837
subst 9411 9414 9409 9772 9838
subst 9410 9390 9409 9839 9836
+ 51 9422
+ 9841 9412
+ 51 9430
+ 9843 9415
= 9844 1
+ 9422 9412
+ 51 9846
+ 9430 9415
+ 51 9848
= 9849 347
= 9848 1
+ 9421 9412
+ 17 9852
+ 9429 9415
+ 113 9854
= 9855 114
= 9854 1
+ 17 9405
+ 9399 9858
+ 9401 114
+ 113 9455
= 9860 9861
+ 9425 1
+ 5 9863
= 9553 9864
all 9865
spec 34 9399 4916
spec 9866 17 9867
spec 9862 9405 9868
+ 9420 9412
+ 9399 9870
+ 9428 9415
+ 9401 9872
= 9873 9455
= 9872 1
+ 17 9404
+ 9400 9876
+ 9424 114
+ 113 9462
= 9878 9879
* 128 424
+ 9881 8
+ 9881 1
+ 5 9883
= 9882 9884
all 9885
spec 34 9400 4916
spec 9886 17 9887
spec 9880 9404 9888
+ 9419 9412
+ 9400 9890
+ 9427 9415
+ 9424 9892
= 9893 9462
= 9892 1
+ 17 9403
+ 9400 9896
spec 9880 9403 9888
+ 9402 9412
+ 9400 9899
+ 9426 9415
+ 9424 9901
= 9902 9462
= 9901 1
+ 17 9402
+ 113 9905
spec 9493 9402 9494
+ 9401 9412
+ 113 9908
+ 9425 9415
+ 128 9910
= 9911 129
= 9910 1
+ 9401 113
+ 17 9914
+ 9425 128
+ 113 9916
= 9917 114
= 9863 9597
spec 15 9401 4916
spec 9919 113 9920
refl 9915
law 9922
subst 9918 9914 9402 9921 9923
+ 9425 114
+ 113 9863
= 9925 9926
* 424 424
+ 9928 8
+ 9928 1
+ 5 9930
= 9929 9931
all 9932
spec 34 9401 4916
spec 9933 17 9934
spec 9927 113 9935
subst 9913 9915 9905 9924 9936
refl 9909
law 9938
subst 9912 9908 9905 9937 9939
+ 9426 1
+ 128 9863
= 9941 9942
+ 9055 1
= 9944 9467
all 9945
spec 23 113 4916
spec 9946 9401 9947
spec 9943 9412 9948
subst 9904 9909 9906 9940 9949
subst 9904 9906 9896 9907 9950
refl 9900
law 9952
subst 9903 9899 9896 9951 9953
+ 9427 1
+ 9424 9941
= 9955 9956
+ 9881 5
+ 9958 1
= 9959 9882
all 9960
spec 23 9400 4916
spec 9961 9402 9962
spec 9957 9412 9963
subst 9895 9900 9897 9954 9964
subst 9895 9897 9876 9898 9965
refl 9891
law 9967
subst 9894 9890 9876 9966 9968
+ 9428 1
+ 9424 9955
= 9970 9971
spec 9961 9419 9962
spec 9972 9412 9973
subst 9875 9891 9877 9969 9974
subst 9875 9877 9858 9889 9975
refl 9871
law 9977
subst 9874 9870 9858 9976 9978
+ 9429 1
+ 9401 9970
= 9980 9981
spec 9555 9420 9556
spec 9982 9412 9983
subst 9857 9871 9859 9979 9984
subst 9857 9859 9407 9869 9985
refl 9853
law 9987
subst 9856 9852 9407 9986 9988
+ 9430 1
+ 113 9980
= 9990 9991
spec 9505 9421 9506
spec 9992 9412 9993
subst 9851 9853 9408 9989 9994
refl 9847
law 9996
subst 9850 9846 9408 9995 9997
+ 9843 1
+ 51 9990
= 9999 10000
spec 9520 9422 9521
spec 10001 9412 10002
subst 9845 9847 9409 9998 10003
+ 9841 226
+ 9843 204
= 10006 9999
refl 10005
law 10008
subst 10007 226 9412 9824 10009
+ 1 204
= 9397 10011
= 9227 1
+ 9422 51
+ 9430 51
= 10015 1
+ 51 9421
+ 17 10017
spec 9784 9421 9789
+ 9421 51
+ 17 10020
+ 9429 51
+ 113 10022
= 10023 114
= 10022 1
+ 51 9420
+ 9399 10026
+ 9401 347
+ 51 9455
= 10028 10029
spec 9866 51 9867
spec 10030 9420 10031
+ 9420 51
+ 9399 10033
+ 9428 51
+ 9401 10035
= 10036 9455
= 10035 1
+ 51 9419
+ 9400 10039
+ 9424 347
+ 51 9462
= 10041 10042
spec 9886 51 9887
spec 10043 9419 10044
+ 9419 51
+ 9400 10046
+ 9427 51
+ 9424 10048
= 10049 9462
= 10048 1
+ 51 9402
+ 9400 10052
spec 10043 9402 10044
+ 9402 51
+ 9400 10055
+ 9426 51
+ 9424 10057
= 10058 9462
= 10057 1
+ 51 9401
+ 113 10061
+ 128 347
+ 51 129
= 10063 10064
spec 9470 51 9471
spec 10065 9401 10066
+ 9401 51
+ 113 10068
+ 9425 51
+ 128 10070
= 10071 129
spec 9919 51 9920
refl 10069
law 10074
subst 10072 10068 10061 10073 10075
spec 9943 51 9948
subst 10060 10069 10062 10076 10077
subst 10060 10062 10052 10067 10078
refl 10056
law 10080
subst 10059 10055 10052 10079 10081
spec 9957 51 9963
subst 10051 10056 10053 10082 10083
subst 10051 10053 10039 10054 10084
refl 10047
law 10086
subst 10050 10046 10039 10085 10087
spec 9972 51 9973
subst 10038 10047 10040 10088 10089
subst 10038 10040 10026 10045 10090
refl 10034
law 10092
subst 10037 10033 10026 10091 10093
spec 9982 51 9983
subst 10025 10034 10027 10094 10095
subst 10025 10027 10017 10032 10096
refl 10021
law 10098
subst 10024 10020 10017 10097 10099
spec 9992 51 9993
subst 10016 10021 10018 10100 10101
subst 10016 10018 9841 10019 10102
s 9422
= 1 10015
+ 9422 0
s 10106
+ 9430 0
s 10108
= 10109 185
add0 9422
law 10111
refl 10107
law 10113
subst 10110 10106 9422 10112 10114
addS 9422 0
law 10116
subst 10016 10107 10104 10115 10117
refl 10014
law 10119
subst 10105 10014 10104 10118 10120
= 9227 185
= 9226 1
+ 9400 9579
+ 9399 10124
+ 10125 9412
+ 9424 9425
+ 9424 10127
+ 9401 10128
+ 10129 9415
= 10130 1
+ 17 9420
+ 9399 10132
spec 9862 9420 9868
+ 10124 9412
+ 9399 10135
+ 10128 9415
+ 9401 10137
= 10138 9455
= 10137 1
+ 17 9419
+ 9400 10141
spec 9880 9419 9888
+ 9579 9412
+ 9400 10144
+ 10127 9415
+ 9424 10146
= 10147 9462
= 10146 1
+ 9400 9905
spec 9880 9402 9888
+ 9400 9908
+ 9424 9910
= 10153 9462
refl 10152
law 10155
subst 10154 9908 9905 9937 10156
+ 10127 1
+ 9424 9863
= 10158 10159
spec 9961 9401 9962
spec 10160 9412 10161
subst 10149 10152 10150 10157 10162
subst 10149 10150 10141 10151 10163
refl 10145
law 10165
subst 10148 10144 10141 10164 10166
+ 10128 1
+ 9424 10158
= 10168 10169
spec 9961 9579 9962
spec 10170 9412 10171
subst 10140 10145 10142 10167 10172
subst 10140 10142 10132 10143 10173
refl 10136
law 10175
subst 10139 10135 10132 10174 10176
+ 10129 1
+ 9401 10168
= 10178 10179
spec 9555 10124 9556
spec 10180 9412 10181
subst 10131 10136 10133 10177 10182
subst 10131 10133 9422 10134 10183
+ 10125 226
+ 10129 204
= 10186 10178
refl 10185
law 10188
subst 10187 226 9412 9824 10189
= 9226 10011
= 211 1
* 9412 9412
* 9415 9415
= 10194 1
+ 9536 9579
spec 9550 9579 9557
+ 9644 9583
+ 9646 9586
= 10199 1
+ 9536 9583
+ 9539 9586
= 10202 9548
refl 10201
law 10204
subst 10203 9583 9579 9619 10205
= 10199 9623
refl 10198
law 10208
subst 10207 9644 9536 9662 10209
subst 10200 10201 10196 10206 10210
spec 9685 9412 9691
subst 10195 10198 10196 10211 10212
subst 10195 10196 10125 10197 10213
* 9412 226
* 9415 204
= 10216 9683
refl 10215
law 10218
subst 10217 226 9412 9824 10219
* 1 204
= 211 10221
refl 227
law 10223
subst 10222 226 9412 9824 10224
subst 10192 10215 10193 10220 10225
subst 10192 10193 10125 10214 10226
refl 9261
law 10228
subst 10191 227 10125 10227 10229
subst 10123 10185 10126 10190 10230
subst 10123 10126 9422 10184 10231
refl 9262
law 10233
subst 10122 9261 9422 10232 10234
subst 10013 10104 10014 10121 10235
subst 10013 10014 9841 10103 10236
refl 9394
law 10238
subst 10012 9262 9841 10237 10239
subst 9398 10005 9842 10010 10240
subst 9398 9842 9409 10004 10241
subst 9398 9409 9390 9840 10242
mp 9395 9396 10243
intro 10244
mp 9363 9393 10245
+ 215 1
= 10247 216
imp 10248 89
all 10249
imp 10250 89
= 9355 215
imp 10252 89
all 10253
imp 10254 89
= 9369 227
imp 10256 89
all 10257
imp 10258 89
+ 227 1
= 10260 5
imp 10261 89
all 10262
imp 10263 89
imp 10264 9373
imp 10259 10265
* 9159 9159
+ 10267 1
= 10268 17
imp 10269 89
all 10270
imp 10271 89
= 10268 5
imp 10273 89
all 10274
imp 10275 89
imp 109 10276
imp 10272 10277
all 10278
spec 126 9390 4916
spec 10279 229 10280
spec 10266 230 10281
= 9146 226
imp 10283 89
all 10284
imp 10285 89
* 226 5
= 9369 10287
imp 10288 89
all 10289
imp 10290 89
imp 9202 10291
imp 10286 10292
= 9160 204
imp 10294 89
all 10295
imp 10296 89
* 9159 17
+ 10298 1
* 204 5
= 10299 10300
imp 10301 89
all 10302
imp 10303 89
imp 109 10304
imp 10297 10305
all 10306
s 5112
+ 10308 1
= 10309 113
imp 10310 89
all 10311
imp 10312 89
* 10308 17
+ 10314 1
= 10315 149
imp 10316 89
all 10317
imp 10318 89
imp 109 10319
imp 10313 10320
all 10321
all 10322
spec 158 9053 4916
spec 10323 8 10324
spec 10307 9053 10325
spec 10293 8 10326
mp 210 10327 4916
mp 210 10328 4916
mp 10255 10282 10329
= 10260 8959
imp 10331 89
all 10332
imp 10333 89
spec 103 229 4916
spec 10334 5 10335
mp 10251 10330 10336
mp 9359 10246 10337
mp 9232 9353 10338
intro 10339
gen 10340
gen 10341
gen 10342
gen 10343
mp 225 9225 10344
intro 10345
= 419 17
imp 10347 89
all 10348
imp 10349 89
spec 190 1 4916
mp 184 10351 4916
= 317 113
imp 10353 89
all 10354
imp 10355 89
spec 10354 1 4916
+ 316 5
= 10358 1
= 1 113
= 1 134
refl 136
law 10362
subst 10361 136 17 4916 10363
refl 17
law 10365
subst 10360 17 136 10364 10366
= 10358 129
subst 8943 5 185 4916 8949
+ 51 8929
+ 113 185
+ 128 6
= 1 10372
= 10372 1
+ 128 9516
= 10375 1
+ 51 8941
= 10377 347
spec 9796 1 9797
refl 9783
law 10380
subst 10378 114 8929 10379 10381
spec 10065 1 10066
subst 10376 9783 10370 10382 10383
= 10372 129
= 6 1
+ 1 51
spec 15 1 4916
spec 14 51 10388
+ 5 51
= 1 10390
= 10390 1
+ 1 0
s 10393
+ 5 0
s 10395
= 10396 185
add0 1
law 10398
refl 10394
law 10400
subst 10397 10393 1 10399 10401
addS 1 0
law 10403
subst 10392 10394 185 10402 10404
refl 10387
law 10406
subst 10391 10387 185 10405 10407
subst 10386 10387 347 10389 10408
refl 10371
law 10410
subst 10385 185 347 10409 10411
subst 10374 9782 10370 10384 10412
subst 10373 10371 10370 10413 10411
+ 9780 1
+ 51 128
+ 10416 5
= 10417 1
+ 10416 1
= 10419 10064
spec 9520 113 9521
spec 10420 1 10421
subst 10418 9783 10370 10382 10422
= 10358 13
= 316 1
= 1 9793
= 9793 1
+ 113 0
s 10428
+ 128 0
s 10430
= 10431 185
add0 113
law 10433
refl 10429
law 10435
subst 10432 10428 113 10434 10436
addS 113 0
law 10438
subst 10427 10429 418 10437 10439
refl 9791
law 10441
subst 10426 9791 418 10440 10442
subst 10425 9791 9780 9798 10443
refl 419
law 10445
subst 10424 418 9780 10444 10446
subst 10359 10415 10370 10423 10447
subst 10359 10370 10371 10414 10448
subst 10368 185 5 10369 10449
subst 10359 136 17 10367 10450
mp 10347 10357 10451
intro 10452
mp 10356 4916 10453
intro 10454
gen 10455
mp 188 10352 10456
intro 10457
dne 10458
mp 10350 4916 10459
intro 10460
= 113 1
= 113 114
= 1 5
refl 1
law 10465
subst 10464 1 0 4916 10466
= 1 10428
+ 17 0
add0 17
law 10470
refl 10469
law 10472
subst 10468 10469 17 10471 10473
subst 10463 0 1 10467 10474
subst 10462 25 5 4916 10475
mp 37 4916 10476
intro 10477
dne 10478
mp 10350 4916 10479
intro 10480
mp 184 10461 10481
intro 10482
dne 10483
mp 10350 4916 10484
intro 10485
gen 10486
mp 108 4916 10487
intro 10488
dne 10489
intro 10490
intro 10491
gen 10492
gen 10493
mp 203 10346 10494
intro 10495
imp 178 89
= 8 160
imp 10498 89
all 10499
imp 10500 89
imp 10497 10501
all 10502
imp 198 10503
all 10504
imp 97 89
= 8 0
imp 10507 89
all 10508
imp 10509 89
imp 10506 10510
all 10511
ind 198
spec 97 1 4916
mp 97 4916 10514
intro 10515
dne 10516
intro 10517
gen 10518
mp 10512 10513 10519
= 25 418
imp 10521 89
all 10522
imp 10523 89
= 8 316
imp 10525 89
all 10526
imp 10527 89
= 8 113
imp 10529 89
all 10530
imp 10531 89
spec 167 1 4916
spec 166 17 10533
imp 122 89
= 129 5
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
= 8 128
imp 10541 89
all 10542
imp 10543 89
imp 10540 10544
spec 10545 1 4916
= 317 5
imp 10547 89
all 10548
imp 10549 89
= 317 6
imp 10551 89
all 10552
imp 10553 89
imp 10539 10554
spec 167 17 4916
spec 10555 1 10556
mp 122 10557 4916
subst 10550 185 5 10369 10558
mp 10350 4916 10559
intro 10560
mp 10535 10546 10561
mp 10532 10534 10562
subst 10528 185 5 10369 10563
mp 10524 4916 10564
intro 10565
gen 10566
mp 188 10352 10567
intro 10568
dne 10569
mp 10501 4916 10570
intro 10571
= 8 418
imp 10573 89
all 10574
imp 10575 89
spec 97 6 4916
subst 10576 0 1 10467 10577
mp 10501 4916 10578
intro 10579
mp 184 10572 10580
intro 10581
dne 10582
intro 10583
gen 10584
intro 10585
gen 10586
mp 10505 10520 10587
mp 199 10496 10588
intro 10589
= 185 0
imp 10591 89
= 6 185
imp 10593 89
all 10594
imp 10595 89
imp 10592 10596
imp 190 10597
all 10598
= 0 0
imp 10600 89
= 0 185
imp 10602 89
all 10603
imp 10604 89
imp 10601 10605
ind 190
refl 0
law 10608
mp 10600 4916 10609
intro 10610
dne 10611
intro 10612
mp 10606 10607 10613
= 185 185
spec 10594 1 4916
refl 185
law 10617
mp 10615 10616 10618
intro 10619
intro 10620
intro 10621
gen 10622
mp 10599 10614 10623
mp 191 10590 10624
intro 10625
= 161 17
imp 10627 89
all 10628
imp 10629 89
spec 173 5 4916
= 419 5
imp 10632 89
all 10633
imp 10634 89
imp 109 10635
imp 10350 10636
= 317 17
imp 10638 89
all 10639
imp 10640 89
imp 109 10550
imp 10641 10642
all 10643
spec 126 6 4916
spec 10644 1 10645
spec 10637 5 10646
mp 178 10647 4916
spec 111 1 4916
spec 110 5 10649
subst 8943 5 1 4916 8949
mp 10464 10650 10651
mp 196 10648 10652
mp 10630 10631 10653
intro 10654
intro 10655
gen 10656
gen 10657
mp 182 10626 10658
intro 10659
nz 1
law 10661
+ 5 185
= 10663 10395
+ 1 6
= 10665 10393
= 6 0
imp 10666 10667
+ 1 160
= 10669 13
= 160 5
imp 10670 10671
all 10672
spec 46 185 4916
spec 10673 0 10674
spec 10668 5 10675
+ 17 6
= 10677 1
+ 160 5
= 10679 1
= 1 10469
add0 5
law 10682
refl 10395
law 10684
subst 10681 10395 5 10683 10685
subst 10680 5 10395 10686 4916
+ 51 13
= 1 10679
+ 51 17
+ 10690 5
= 10691 1
+ 51 18
= 10693 347
= 25 42
spec 15 5 4916
spec 10695 1 10696
refl 9518
law 10698
subst 10694 8 13 10697 10699
+ 10690 1
+ 51 25
= 10701 10702
spec 9520 5 9521
spec 10703 1 10704
subst 10692 9518 10688 10700 10705
= 10679 13
= 160 1
spec 10695 51 10696
+ 17 51
= 1 10710
= 10710 1
s 10469
= 10713 185
refl 10396
law 10715
subst 10714 10395 5 10683 10716
addS 5 0
law 10718
subst 10712 10396 6 10717 10719
refl 10390
law 10721
subst 10711 10390 6 10720 10722
subst 10708 10390 9516 10709 10723
refl 7
law 10725
subst 10707 6 9516 10724 10726
subst 10680 9517 10688 10706 10727
subst 10689 7 10688 10728 10726
+ 5 347
+ 17 9516
= 10731 1
+ 17 347
= 10733 10702
+ 113 8
+ 5 114
= 10735 10736
all 10737
spec 34 5 4916
spec 10738 51 10739
spec 10734 1 10740
subst 10732 9518 10688 10700 10741
= 10677 25
refl 10663
law 10744
subst 10743 185 347 10409 10745
subst 10678 10730 10688 10742 10746
subst 10678 10688 7 10729 10747
subst 10678 7 10395 10687 10748
mp 10664 10676 10749
mp 10591 10662 10750
mp 89 4916 10751
intro 10752
gen 10753
mp 171 4916 10754
intro 10755
dne 10756
intro 10757
gen 10758
mp 174 10660 10759
intro 10760
= 419 160
imp 10762 89
all 10763
imp 10764 89
spec 10763 1 4916
+ 418 5
= 10767 185
= 1 136
refl 25
law 10770
subst 10769 25 5 4916 10771
subst 8943 5 25 10772 8949
= 10767 1
+ 51 42
s 25
s 136
= 1 10777
= 10777 1
+ 42 51
+ 5 113
+ 10781 51
= 10782 1
+ 1 10690
= 10730 9518
spec 34 1 4916
spec 33 51 10786
spec 10785 17 10787
+ 1 10710
+ 5 9791
= 10790 8
= 114 8929
spec 15 17 4916
spec 10792 51 10793
refl 10789
law 10795
subst 10791 10710 10690 10794 10796
+ 10781 1
= 10798 10736
spec 23 1 4916
spec 22 17 10800
spec 10799 51 10801
subst 10783 10789 10784 10797 10802
subst 10783 10784 10775 10788 10803
s 42
= 1 10782
+ 42 0
s 10807
+ 10781 0
s 10809
= 10810 185
add0 42
law 10812
refl 10808
law 10814
subst 10811 10807 42 10813 10815
addS 42 0
law 10817
subst 10783 10808 10805 10816 10818
refl 10780
law 10820
subst 10806 10780 10805 10819 10821
= 10777 185
spec 10792 1 10793
refl 10776
law 10825
subst 10823 25 42 10824 10826
subst 10779 10805 10780 10822 10827
subst 10779 10780 10775 10804 10828
subst 10778 10776 10775 10829 10826
+ 9780 5
= 10831 1
+ 51 136
= 10833 347
refl 10702
law 10835
subst 10834 25 42 10824 10836
= 10415 9783
spec 9520 17 9521
spec 10838 1 10839
subst 10832 10702 10775 10837 10840
= 10767 13
= 418 1
= 1 9791
= 9791 1
= 10429 185
refl 10713
law 10847
subst 10846 10469 17 10471 10848
addS 17 0
law 10850
subst 10845 10713 160 10849 10851
refl 10710
law 10853
subst 10844 10710 160 10852 10854
subst 10843 10710 10690 10794 10855
refl 161
law 10857
subst 10842 160 10690 10856 10858
subst 10774 10701 10775 10841 10859
subst 10774 10775 10776 10830 10860
subst 10768 25 5 10773 10861
mp 162 10766 10862
intro 10863
mp 10765 4916 10864
intro 10865
gen 10866
mp 108 4916 10867
intro 10868
dne 10869
intro 10870
gen 10871
gen 10872
mp 168 10761 10873
intro 10874
* 424 113
+ 10876 1
= 10877 147
imp 10878 89
all 10879
imp 10880 89
* 318 128
+ 10882 1
= 10883 10876
imp 10884 89
all 10885
imp 10886 89
* 5 113
+ 10888 9599
+ 10876 10889
= 10890 147
spec 10885 10889 4916
* 17 128
+ 10893 64
+ 10882 10894
* 1 113
= 10895 10896
= 1 424
= 1 9004
refl 9055
law 10900
subst 10899 9055 128 4916 10901
refl 128
law 10903
subst 10898 128 9055 10902 10904
* 9004 5
+ 10893 10906
+ 10882 10907
* 9004 1
= 10908 10909
= 1 8941
subst 10911 114 17 4916 8952
subst 10360 17 114 10912 10366
= 10908 1
* 1 424
* 113 424
+ 10888 10916
+ 10915 10917
+ 64 10918
* 9055 114
* 9004 8941
= 1 10921
= 10921 1
+ 5 424
* 10924 8929
+ 17 318
+ 5 128
* 10926 10927
= 10928 1
+ 64 10888
+ 10915 10916
+ 10930 10931
* 5 17
+ 10933 10893
* 5 318
* 128 318
+ 10935 10936
+ 10934 10937
= 10938 1
+ 10888 10931
+ 64 10940
+ 10893 10937
+ 10933 10942
+ 10933 1
= 10943 10944
+ 10935 1
+ 10893 10946
+ 10893 1
+ 10935 10948
= 10947 10949
+ 10916 8
+ 10916 1
+ 5 10952
= 10951 10953
all 10954
spec 34 10888 4916
spec 10955 10915 10956
spec 10950 10916 10957
refl 10941
law 10959
subst 10945 10940 10918 10958 10960
+ 10934 1
+ 10933 10948
= 10962 10963
+ 9400 5
+ 10965 1
+ 9400 8
= 10966 10967
all 10968
spec 23 64 4916
spec 10969 10888 10970
spec 10964 10931 10971
subst 10939 10941 10919 10961 10972
* 5 8929
* 424 8929
+ 10974 10975
* 17 10927
* 318 10927
+ 10977 10978
= 10979 1
+ 10930 10975
+ 10934 10978
= 10982 10962
= 10978 1
+ 9612 10876
* 318 5
+ 10986 10882
= 10987 1
+ 10915 10876
+ 10935 10882
= 10990 10946
* 318 1
* 1 318
= 10992 10993
spec 66 424 4916
spec 10994 113 10995
refl 10989
law 10997
subst 10991 10876 10916 10996 10998
+ 1 10882
= 10987 11000
spec 10994 1 10995
refl 10985
law 11003
subst 11001 9612 10915 11002 11004
subst 10988 10989 10931 10999 11005
* 318 8
+ 10986 10992
= 11007 11008
* 505 8
* 505 5
* 505 1
+ 11011 11012
= 11010 11013
all 11014
spec 74 424 4916
spec 11015 1 11016
spec 11009 113 11017
subst 10984 10985 10931 11006 11018
refl 10981
law 11020
subst 10983 10975 10931 11019 11021
+ 1 10978
= 10979 11023
= 10977 1
+ 59 10888
+ 69 10893
+ 1 10893
= 11027 11028
* 1 17
= 70 11030
spec 66 5 4916
spec 11031 1 11032
refl 11026
law 11034
subst 11029 59 64 11033 11035
* 113 8
+ 149 2047
= 11037 11038
all 11039
spec 74 5 4916
spec 11040 1 11041
spec 72 113 11042
subst 11025 11026 10930 11036 11043
refl 10976
law 11045
subst 11024 10974 10930 11044 11046
subst 10980 10981 10932 11022 11047
* 10926 1
+ 70 10992
= 11049 11050
* 136 1
+ 2047 59
= 11052 11053
all 11054
spec 80 5 4916
spec 11055 424 11056
spec 11051 8929 11057
subst 10929 10976 10932 11048 11058
subst 10929 10932 10919 10973 11059
* 10924 114
* 10926 8941
= 11062 11049
refl 11061
law 11064
subst 11063 114 8929 10379 11065
* 1 8941
= 10921 11067
+ 318 1
+ 1 318
= 11069 11070
spec 15 424 4916
spec 11071 5 11072
refl 10920
law 11074
subst 11068 9055 10924 11073 11075
subst 10923 11061 10925 11066 11076
subst 10923 10925 10919 11060 11077
subst 10922 10920 10919 11078 11075
+ 10915 10888
+ 64 11080
+ 10916 11081
+ 10935 10893
+ 10933 11083
+ 10936 11084
= 11085 1
+ 10916 11080
+ 64 11087
+ 10936 11083
+ 10933 11089
= 11090 10944
= 11089 1
+ 10916 10888
+ 10915 11093
+ 10936 10893
+ 10935 11095
= 11096 10946
+ 10936 1
+ 1 10936
= 11098 11099
spec 15 10916 4916
spec 11100 10888 11101
refl 11094
law 11103
subst 11097 11093 10917 11102 11104
+ 10936 10946
+ 10935 11098
= 11106 11107
* 424 505
+ 11109 8
+ 11109 1
+ 5 11111
= 11110 11112
all 11113
spec 34 10916 4916
spec 11114 10915 11115
spec 11108 10888 11116
subst 11092 11094 10918 11105 11117
refl 11088
law 11119
subst 11091 11087 10918 11118 11120
+ 10936 10944
+ 10933 11098
= 11122 11123
spec 11114 64 11115
spec 11124 11080 11125
subst 11086 11088 10919 11121 11126
* 9055 1
+ 10888 11128
+ 10916 11129
+ 10936 10907
= 11131 11098
= 10907 1
+ 64 10915
+ 10888 11134
+ 10933 10935
+ 10893 11136
= 11137 1
+ 10888 10915
+ 64 11139
+ 10893 10935
+ 10933 11141
= 11142 10944
= 10948 11028
spec 15 10888 4916
spec 11144 10915 11145
refl 11140
law 11147
subst 11143 11139 11080 11146 11148
+ 10893 10944
= 11150 10963
spec 10955 64 10956
spec 11151 10915 11152
subst 11138 11140 11081 11149 11153
= 10907 10948
= 10906 1
* 10924 1
* 10926 5
= 11158 1
+ 59 9612
+ 69 10986
= 11161 1
+ 64 9612
+ 10933 10986
= 11164 10944
refl 11163
law 11166
subst 11165 9612 10915 11002 11167
+ 1 10986
= 11161 11169
refl 11160
law 11171
subst 11170 59 64 11033 11172
subst 11162 11163 11134 11168 11173
spec 11051 1 11057
subst 11159 11160 11134 11174 11175
= 10906 64
refl 11128
law 11178
subst 11177 9055 10924 11073 11179
subst 11156 11157 11134 11176 11180
refl 11129
law 11182
subst 11155 11128 11134 11181 11183
subst 11133 11135 11081 11154 11184
refl 11130
law 11186
subst 11132 11129 11081 11185 11187
+ 1 10907
= 10908 11189
+ 10876 11129
refl 11191
law 11192
subst 11190 10876 10916 10996 11193
subst 10914 11130 11082 11188 11194
subst 10914 11082 10919 11127 11195
subst 10914 10919 10920 11079 11196
subst 10910 114 17 10913 11197
subst 10897 9055 128 10905 11198
mp 10891 10892 11199
intro 11200
mp 10887 4916 11201
intro 11202
gen 11203
mp 117 4916 11204
intro 11205
dne 11206
mp 10881 4916 11207
intro 11208
gen 11209
mp 132 4916 11210
intro 11211
dne 11212
intro 11213
intro 11214
gen 11215
gen 11216
gen 11217
gen 11218
mp 159 10875 11219
intro 11220
+ 4971 1
= 11222 134
imp 11223 89
all 11224
imp 11225 89
+ 318 128
+ 11227 1
= 11228 4971
imp 11229 89
all 11230
imp 11231 89
+ 4971 8
= 11233 134
spec 11230 8 4916
+ 11227 18
= 11236 8929
+ 9004 1
= 11236 11238
= 11236 1
+ 113 424
+ 5 11241
+ 1 11242
+ 9055 114
+ 9004 8941
= 1 11245
= 11245 1
+ 10924 8929
+ 10926 10927
= 11249 1
+ 1 11241
+ 5 11251
spec 10738 1 10739
spec 32 11241 11253
+ 424 8929
+ 5 11255
+ 318 10927
+ 17 11257
= 11258 25
= 11257 1
+ 1 4971
+ 5 11227
= 11262 8
spec 11071 113 11072
refl 11261
law 11265
subst 11263 4971 11241 11264 11266
+ 318 8
+ 5 11069
= 11268 11269
+ 505 8
+ 5 575
= 11271 11272
all 11273
spec 34 424 4916
spec 11274 1 11275
spec 11270 113 11276
subst 11260 11261 11251 11267 11277
refl 11256
law 11279
subst 11259 11255 11251 11278 11280
+ 10926 1
+ 17 11069
= 11282 11283
+ 136 1
= 11285 10735
all 11286
spec 23 5 4916
spec 11287 424 11288
spec 11284 8929 11289
subst 11250 11256 11252 11281 11290
subst 11250 11252 11243 11254 11291
+ 10924 114
+ 10926 8941
= 11294 11282
refl 11293
law 11296
subst 11295 114 8929 10379 11297
+ 1 8941
= 11245 11299
refl 11244
law 11301
subst 11300 9055 10924 11073 11302
subst 11247 11293 11248 11298 11303
subst 11247 11248 11243 11292 11304
subst 11246 11244 11243 11305 11302
+ 11241 13
+ 128 318
+ 5 17
+ 11308 11309
= 11310 1
+ 1 10924
+ 113 11312
+ 5 10926
+ 128 11314
= 11315 1
+ 113 10924
+ 1 11317
+ 128 10926
+ 5 11319
= 11320 8
+ 128 25
+ 17 129
= 11322 11323
spec 9470 5 9471
spec 11324 424 11325
refl 11318
law 11327
subst 11321 11317 11242 11326 11328
spec 9470 1 9471
spec 9786 10924 11330
subst 11316 11318 11243 11329 11331
+ 424 13
+ 113 11333
+ 318 11309
+ 128 11335
= 11336 129
= 11335 1
+ 1 9055
+ 5 9004
= 11340 8
refl 11339
law 11342
subst 11341 9055 10924 11073 11343
spec 11270 5 11276
subst 11338 11339 11312 11344 11345
refl 11334
law 11347
subst 11337 11333 11312 11346 11348
+ 11308 1
+ 128 11069
= 11350 11351
spec 9946 424 9947
spec 11352 13 11353
subst 11311 11334 11313 11349 11354
subst 11311 11313 11243 11332 11355
+ 11241 8
+ 11308 18
= 11358 11350
refl 11357
law 11360
subst 11359 8 13 10697 11361
+ 1 18
= 11236 11363
refl 11233
law 11365
subst 11364 4971 11241 11264 11366
subst 11240 11357 11307 11362 11367
subst 11240 11307 11243 11356 11368
subst 11240 11243 11244 11306 11369
subst 11239 114 17 10913 11370
subst 11237 9055 128 10905 11371
mp 11234 11235 11372
intro 11373
mp 11232 4916 11374
intro 11375
gen 11376
mp 117 4916 11377
intro 11378
dne 11379
mp 11226 4916 11380
intro 11381
gen 11382
mp 132 4916 11383
intro 11384
dne 11385
intro 11386
intro 11387
gen 11388
gen 11389
gen 11390
gen 11391
mp 146 11221 11392
intro 11393
= 129 17
imp 11395 89
all 11396
imp 11397 89
= 9297 113
imp 11399 89
all 11400
imp 11401 89
= 9503 17
spec 11400 8 4916
+ 424 18
= 11405 1
= 11405 13
+ 424 17
= 1 11408
refl 8941
law 11410
subst 11409 8941 113 4916 11411
subst 8944 113 8941 11412 8946
+ 1 10927
+ 11408 5
= 1 11415
= 11415 1
+ 10927 1
+ 17 424
+ 11419 5
= 11420 1
+ 5 8932
spec 32 128 11253
+ 17 9055
= 11424 25
= 9297 8964
spec 15 128 4916
spec 11426 1 11427
refl 9785
law 11429
subst 11425 129 8932 11428 11430
+ 11419 1
+ 17 9297
= 11432 11433
spec 11287 128 11288
spec 11434 1 11435
subst 11421 9785 11422 11431 11436
subst 11421 11422 11414 11423 11437
= 11415 13
spec 11426 5 11427
refl 9502
law 11441
subst 11439 8941 10927 11440 11442
subst 11417 11418 11414 11438 11443
subst 11416 9502 11414 11444 11442
+ 128 13
+ 424 11309
= 11447 1
+ 5 11408
= 11449 8
refl 11299
law 11451
subst 11450 8941 10927 11440 11452
all 11270
spec 34 128 4916
spec 11454 1 11455
spec 9469 5 11456
subst 11448 11299 11414 11453 11457
= 11405 9297
refl 9503
law 11460
subst 11459 8 13 10697 11461
subst 11406 11446 11414 11458 11462
subst 11406 11414 9502 11445 11463
subst 11407 8941 113 11413 11464
subst 11406 114 17 10913 11465
mp 11403 11404 11466
intro 11467
mp 11402 4916 11468
intro 11469
gen 11470
mp 117 4916 11471
intro 11472
dne 11473
mp 11398 4916 11474
intro 11475
gen 11476
mp 117 4916 11477
intro 11478
dne 11479
intro 11480
intro 11481
gen 11482
gen 11483
gen 11484
mp 127 11394 11485
intro 11486
= 10395 1
spec 107 0 4916
= 10469 1
subst 11490 5 1 4916 10683
mp 11488 11489 11491
intro 11492
intro 11493
gen 11494
gen 11495
mp 112 11487 11496
intro 11497
= 8 8
spec 100 1 4916
mp 11499 11500 8983
intro 11501
gen 11502
gen 11503
mp 104 11498 11504
intro 11505
spec 95 1 4916
spec 3 1 4916
mp 3 11507 11508
intro 11509
gen 11510
mp 98 11506 11511
intro 11512
= 10393 1
spec 90 0 4916
mp 11514 11515 10399
intro 11516
gen 11517
mp 93 11513 11518
intro 11519
* 69 185
* 5 185
* 17 11522
= 11521 11523
imp 84 11524
all 11525
* 59 0
* 1 0
* 5 11528
= 11527 11529
ind 84
* 69 0
= 11532 1
= 0 1
* 5 0
* 17 0
= 11536 70
= 1 11535
mul0 1
law 11539
refl 11528
law 11541
subst 11538 11528 0 11540 11542
refl 11535
law 11544
subst 11537 0 11528 11543 11545
= 1 11536
mul0 5
law 11548
subst 11547 11535 0 11549 11545
subst 11534 11535 11529 11546 11550
mul0 59
law 11552
subst 11533 0 11529 11551 11553
mp 11530 11531 11554
* 9593 6
= 11556 1
+ 82 69
* 9593 5
+ 11559 9593
= 11560 1
+ 83 69
* 113 69
+ 11563 9593
= 11564 1
+ 59 5
* 17 11566
+ 69 17
* 113 11568
= 11569 2047
* 17 6
= 1 11571
mulS 5 1
law 11573
refl 11522
law 11575
subst 11572 11522 11566 11574 11576
refl 11567
law 11578
subst 11570 11566 11522 11577 11579
= 1 11569
+ 69 1
* 113 11582
+ 11563 2047
= 11583 11584
spec 9659 59 9660
spec 11585 5 11586
subst 11581 11567 11562 11587 11579
subst 11565 11567 11523 11580 11588
+ 1 9593
= 11560 11590
refl 11558
law 11592
subst 11591 82 83 4916 11593
subst 11561 11562 11523 11589 11594
mulS 69 1
law 11596
subst 11557 11558 11523 11595 11597
intro 11598
gen 11599
mp 11526 11555 11600
gen 11601
gen 11602
mp 87 11520 11603
intro 11604
= 10287 1
* 1 18
* 5 226
= 11608 1
+ 11030 64
+ 10888 10933
= 11611 1
+ 70 64
+ 149 10933
+ 149 1
= 11614 11615
spec 66 1 4916
spec 65 5 11617
refl 11613
law 11619
subst 11616 64 59 11618 11620
+ 1 10933
= 11611 11622
spec 65 17 11617
refl 11610
law 11625
subst 11623 11030 70 11624 11626
subst 11612 11613 77 11621 11627
* 5 114
+ 10888 59
= 11629 11630
spec 74 1 4916
spec 73 17 11632
spec 11631 5 11633
subst 11609 11610 77 11628 11634
* 226 1
* 1 226
= 11636 11637
spec 66 18 4916
spec 11638 1 11639
subst 11606 11607 77 11635 11640
gen 11641
gen 11642
gen 11643
mp 81 11605 11644
intro 11645
* 17 10663
* 17 185
+ 69 11648
= 11647 11649
imp 72 11650
all 11651
* 5 10393
+ 59 11535
= 11653 11654
ind 72
* 17 10395
= 11657 1
= 69 1
+ 59 0
+ 69 0
= 11661 11582
refl 11660
law 11663
subst 11662 0 11535 11550 11664
= 1 11661
add0 59
law 11667
subst 11666 11660 59 11668 11664
subst 11659 11660 11654 11665 11669
= 11657 70
refl 11653
law 11672
subst 11671 10393 1 10399 11673
subst 11658 59 11654 11670 11674
mp 11655 11656 11675
* 113 10677
= 11677 1
* 17 9
* 113 9047
= 11680 1
+ 68 17
* 113 18
+ 11683 113
= 11684 1
+ 71 17
+ 9593 149
+ 11687 113
= 11688 1
+ 70 17
+ 69 11690
+ 149 113
+ 9593 11692
+ 9593 1
= 11693 11694
* 113 6
= 1 11696
mulS 17 1
law 11698
refl 11648
law 11700
subst 11697 11648 11690 11699 11701
refl 11691
law 11703
subst 11695 11690 11648 11702 11704
+ 11687 1
+ 9593 11615
= 11706 11707
+ 9595 5
+ 11709 1
+ 9595 8
= 11710 11711
all 11712
spec 23 69 4916
spec 11713 70 11714
spec 11708 17 11715
subst 11689 11691 11649 11705 11716
= 11684 8929
refl 11682
law 11719
subst 11718 68 71 4916 11720
subst 11685 11686 11649 11717 11721
mulS 17 8
law 11723
subst 11681 11682 11649 11722 11724
= 11677 2047
addS 5 1
law 11727
refl 11647
law 11729
subst 11726 10663 9 11728 11730
subst 11678 11679 11649 11725 11731
intro 11732
gen 11733
mp 11652 11676 11734
gen 11735
gen 11736
mp 75 11646 11737
intro 11738
* 185 5
= 11522 11740
imp 65 11741
all 11742
= 11528 48
ind 65
= 11535 1
* 0 5
= 1 11747
spec 49 1 4916
refl 48
law 11750
subst 11748 48 0 11749 11751
subst 11746 0 48 11752 11540
mp 11744 11745 11753
= 11571 1
= 11568 1
+ 64 5
* 6 17
= 1 11758
spec 62 1 4916
spec 61 5 11760
refl 11740
law 11762
subst 11759 11740 11757 11761 11763
= 11568 42
refl 11566
law 11766
subst 11765 59 64 4916 11767
subst 11756 11757 11740 11764 11768
subst 11755 11566 11740 11769 11574
intro 11770
gen 11771
mp 11743 11754 11772
gen 11773
mp 67 11739 11774
intro 11775
* 6 185
+ 11522 185
= 11777 11778
imp 61 11779
all 11780
* 185 0
+ 11528 0
= 11782 11783
ind 61
* 6 0
= 11786 1
+ 11535 0
= 1 11788
add0 11528
law 11790
refl 11783
law 11792
subst 11789 11783 11528 11791 11793
subst 11534 11528 11783 11794 11543
mul0 185
law 11796
subst 11787 0 11783 11795 11797
mp 11784 11785 11798
* 160 6
= 11800 1
+ 58 6
* 160 5
+ 11803 160
= 11804 1
+ 60 6
+ 69 5
+ 11807 160
= 11808 1
+ 60 5
s 11810
+ 11807 17
s 11812
= 11813 1
+ 11566 1
s 11815
+ 11568 5
s 11817
= 11818 1
+ 11566 185
+ 11568 6
= 11821 10665
refl 11820
law 11823
subst 11822 11566 11522 11577 11824
= 1 11821
addS 11566 1
law 11827
subst 11826 11820 11816 11828 11824
subst 11819 11820 11778 11825 11829
= 11813 185
+ 11807 1
+ 11582 5
= 11832 11833
+ 9593 5
+ 11835 1
+ 11694 5
= 11836 11837
all 11838
spec 29 59 4916
spec 11839 1 11840
spec 11834 5 11841
refl 11811
law 11843
subst 11831 11810 11815 11842 11844
subst 11814 11816 11778 11830 11845
addS 60 5
law 11847
subst 11809 11811 11778 11846 11848
= 11804 10669
refl 11802
law 11851
subst 11850 58 60 4916 11852
subst 11805 11806 11778 11849 11853
mulS 6 1
law 11855
subst 11801 11802 11778 11854 11856
intro 11857
gen 11858
mp 11781 11799 11859
gen 11860
mp 63 11776 11861
intro 11862
* 51 185
= 11864 185
imp 56 11865
all 11866
* 51 0
= 11868 0
ind 56
mul0 51
law 11871
mp 11869 11870 11872
* 51 6
= 11874 1
+ 55 51
+ 272 51
= 11877 1
+ 55 0
s 11879
+ 272 0
s 11881
= 11882 1
s 55
= 273 185
refl 11884
law 11886
subst 11885 55 1 4916 11887
= 11882 185
add0 55
law 11890
refl 11880
law 11892
subst 11889 11879 55 11891 11893
subst 11883 11884 185 11888 11894
addS 55 0
law 11896
subst 11878 11880 185 11895 11897
mulS 51 1
law 11899
subst 11875 11876 185 11898 11900
intro 11901
gen 11902
mp 11867 11873 11903
mp 57 11863 11904
intro 11905
* 5 51
= 11907 1
+ 11528 1
+ 11535 5
= 11910 1
= 11910 13
refl 11909
law 11913
subst 11912 11528 0 11540 11914
subst 11911 2 1 11508 11915
mulS 1 0
law 11917
subst 11908 11909 1 11916 11918
gen 11919
mp 54 11906 11920
intro 11921
* 0 185
= 11923 0
imp 49 11924
all 11925
* 0 0
= 11927 0
ind 49
mul0 0
law 11930
mp 11928 11929 11931
* 0 6
= 11933 1
+ 48 0
+ 11747 0
= 11936 1
add0 48
law 11938
subst 11937 48 0 4916 11939
mulS 0 1
law 11941
subst 11934 11935 0 11940 11942
intro 11943
gen 11944
mp 11926 11932 11945
mp 50 11922 11946
intro 11947
= 114 25
= 113 17
imp 11949 11950
= 129 8
imp 11952 8934
all 11953
spec 40 17 4916
spec 11954 5 11955
spec 11951 1 11956
= 136 1
= 10781 1
spec 14 5 10388
subst 11959 13 8 11960 4916
subst 11958 42 8 11961 10824
mp 36 11957 11962
intro 11963
gen 11964
gen 11965
gen 11966
mp 47 11948 11967
intro 11968
+ 17 185
= 11970 10663
imp 11971 37
imp 38 11972
all 11973
= 10395 10393
imp 11975 105
ind 38
subst 11490 10393 1 10399 4916
subst 239 10395 1 11978 10686
intro 11979
mp 11976 11977 11980
= 10776 9
inj 25 8
law 11983
+ 113 6
= 11985 1
subst 11986 10663 9 11728 4916
= 1 11985
addS 17 1
law 11989
refl 11970
law 11991
subst 11988 11970 10776 11990 11992
subst 10779 11970 9 11987 11993
mp 11982 11984 11994
mp 36 4916 11995
intro 11996
intro 11997
gen 11998
mp 11974 11981 11999
gen 12000
gen 12001
mp 41 11969 12002
intro 12003
+ 113 18
= 12005 1
+ 226 5
= 12007 1
+ 11309 1
+ 9412 1
+ 17 114
= 12010 12011
spec 11287 17 11288
spec 12012 1 12013
= 12007 13
spec 10792 5 10793
refl 19
law 12017
subst 12015 18 11309 12016 12018
subst 12008 12009 31 12014 12019
= 1 12007
+ 113 25
= 9092 12022
spec 9505 5 9506
spec 12023 1 12024
subst 12021 19 20 12025 12018
subst 12006 19 31 12020 12026
gen 12027
gen 12028
gen 12029
mp 35 12004 12030
intro 12031
+ 17 13
+ 136 17
= 1 12034
spec 9505 1 9506
spec 11286 5 12036
refl 26
law 12038
subst 12035 26 12033 12037 12039
= 12005 114
refl 20
law 12042
subst 12041 8 13 10697 12043
subst 12006 12033 26 12040 12044
subst 12008 20 26 12045 12025
gen 12046
gen 12047
gen 12048
mp 30 12032 12049
intro 12050
+ 18 185
+ 17 10663
= 12052 12053
imp 21 12054
all 12055
+ 8 0
+ 5 10393
= 12057 12058
ind 21
+ 18 0
= 12061 1
= 18 25
= 1 10395
refl 10393
law 12065
subst 12064 10393 1 10399 12066
subst 12063 1 10393 12067 8983
add0 8
law 12069
subst 12062 8 12058 12068 12070
mp 12059 12060 12071
+ 226 6
= 12073 1
s 19
s 12007
= 12076 1
s 20
s 12005
= 12079 1
+ 17 9
+ 113 9047
= 12082 114
= 1 10677
subst 12084 10663 9 11728 10745
refl 12081
law 12086
subst 12083 9 10663 12085 12087
= 1 12082
addS 17 8
law 12090
subst 12089 12081 12078 12091 12087
subst 12080 12081 12053 12088 12092
= 12076 185
refl 12075
law 12095
subst 12094 19 20 4916 12096
subst 12077 12078 12053 12093 12097
addS 18 1
law 12099
subst 12074 12075 12053 12098 12100
intro 12101
gen 12102
mp 12056 12072 12103
gen 12104
gen 12105
mp 24 12051 12106
intro 12107
+ 185 5
= 10663 12109
imp 14 12110
all 12111
= 10393 2
ind 14
+ 0 5
= 1 12115
refl 2
law 12117
subst 12116 2 1 11508 12118
subst 11488 1 2 12119 10399
mp 12113 12114 12120
= 9047 1
s 13
+ 6 17
= 1 12124
spec 11 1 4916
spec 10 5 12126
refl 12109
law 12128
subst 12125 12109 12123 12127 12129
= 9047 185
refl 9
law 12132
subst 12131 8 13 4916 12133
subst 12122 12123 12109 12130 12134
subst 10678 9 12109 12135 11728
intro 12136
gen 12137
mp 12112 12121 12138
gen 12139
mp 16 12108 12140
intro 12141
+ 6 185
s 10663
= 12143 12144
imp 10 12145
all 12146
+ 185 0
= 12148 10394
ind 10
+ 6 0
= 12151 1
subst 10593 1 10393 12067 10618
add0 185
law 12154
subst 12152 185 10394 12153 12155
mp 12149 12150 12156
+ 160 6
= 12158 1
s 7
s 10679
= 12161 1
s 9
s 9047
= 12164 185
refl 12163
law 12166
subst 12165 9 10663 12085 12167
= 12161 185
refl 12160
law 12170
subst 12169 7 9 4916 12171
subst 12162 12163 12144 12168 12172
addS 6 1
law 12174
subst 12159 12160 12144 12173 12175
intro 12176
gen 12177
mp 12147 12157 12178
gen 12179
mp 12 12142 12180
intro 12181
+ 0 185
= 12183 185
imp 3 12184
all 12185
+ 0 0
= 12187 0
ind 3
add0 0
law 12190
mp 12188 12189 12191
+ 0 6
= 12193 1
s 2
s 12115
= 12196 185
refl 12195
law 12198
subst 12197 2 1 4916 12199
addS 0 1
law 12201
subst 12194 12195 185 12200 12202
intro 12203
gen 12204
mp 12186 12192 12205
mp 4 12182 12206"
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
