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
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 3 10
imp 11 6
all 12
imp 13 6
* 2 2
* 15 4
= 16 10
* 4 4
* 18 2
v n3
= 19 20
imp 21 6
all 22
imp 23 6
= 2 1
imp 24 25
all 26
imp 27 6
imp 17 28
imp 29 6
imp 30 6
imp 9 31
imp 32 6
imp 33 6
imp 14 34
imp 35 6
imp 36 6
all 37
imp 38 6
imp 39 6
all 40
imp 41 6
imp 9 42
all 43
= 19 10
imp 45 6
all 46
imp 47 6
imp 48 25
all 49
s 1
+ 51 2
= 52 4
imp 53 6
all 54
imp 55 6
* 4 2
= 57 10
imp 58 6
all 59
imp 60 6
imp 25 6
= 2 4
imp 62 63
imp 61 64
all 65
imp 66 6
imp 56 67
imp 68 6
= 57 20
imp 70 6
all 71
imp 72 6
imp 73 61
imp 69 74
all 75
imp 61 73
imp 69 77
all 78
= 4 2
imp 79 80
imp 76 81
imp 50 82
imp 27 83
imp 9 84
imp 14 85
all 86
all 87
v n4
= 3 89
imp 90 6
all 91
imp 92 6
* 89 89
* 94 20
= 95 10
+ 20 2
= 97 10
imp 98 6
all 99
imp 100 6
+ 18 2
= 102 10
imp 103 6
all 104
imp 105 6
s 10
+ 107 2
s 4
* 109 109
= 108 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 106 115
imp 116 6
v n5
+ 118 2
= 119 4
imp 120 6
all 121
imp 122 6
imp 117 123
imp 101 124
imp 96 125
imp 93 126
all 127
all 128
all 129
all 130
all 131
s 89
+ 133 2
= 134 10
imp 135 6
all 136
imp 137 6
s 20
+ 139 2
= 140 4
imp 141 6
all 142
imp 143 6
* 89 4
+ 145 20
s 146
+ 147 2
* 10 4
= 148 149
imp 150 6
all 151
imp 152 6
imp 144 153
imp 138 154
all 155
all 156
all 157
all 158
= 134 4
imp 160 6
all 161
imp 162 6
= 108 4
imp 164 6
all 165
imp 166 6
* 89 2
+ 168 20
* 10 2
+ 170 4
= 169 171
= 89 10
= 20 4
imp 174 6
imp 173 175
imp 176 6
imp 172 177
imp 167 178
imp 163 179
all 180
all 181
all 182
all 183
all 184
* 133 4
s 186
= 140 187
imp 188 6
all 189
imp 190 6
* 2 187
+ 192 20
= 10 193
imp 194 6
all 195
imp 196 6
imp 197 6
imp 191 198
imp 199 6
v n6
= 108 201
imp 202 6
all 203
imp 204 6
+ 109 2
v n7
* 107 207
s 208
= 206 209
imp 210 6
all 211
imp 212 6
v n8
* 2 209
+ 215 4
= 214 216
imp 217 6
all 218
imp 219 6
imp 220 6
imp 213 221
imp 222 6
* 107 20
s 224
= 206 225
imp 226 6
all 227
imp 228 6
* 2 225
+ 230 4
= 89 231
imp 232 6
all 233
imp 234 6
imp 235 6
imp 229 236
imp 237 6
imp 223 238
imp 205 239
all 240
all 241
imp 242 6
imp 200 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
all 251
all 252
all 253
all 254
= 108 118
imp 256 6
all 257
imp 258 6
= 206 201
imp 260 6
all 261
imp 262 6
imp 238 263
imp 259 264
all 265
all 266
= 140 201
imp 268 6
all 269
imp 270 6
* 139 89
s 272
= 206 273
imp 274 6
all 275
imp 276 6
* 2 273
+ 278 4
= 118 279
imp 280 6
all 281
imp 282 6
imp 283 6
imp 277 284
imp 285 6
* 107 89
s 287
= 206 288
imp 289 6
all 290
imp 291 6
* 2 288
+ 293 4
= 118 294
imp 295 6
all 296
imp 297 6
imp 298 6
imp 292 299
imp 300 6
= 10 4
imp 301 302
imp 286 303
imp 205 304
imp 271 305
all 306
all 307
all 308
= 97 89
imp 310 6
all 311
imp 312 6
imp 309 313
imp 267 314
all 315
all 316
all 317
all 318
imp 319 6
imp 255 320
imp 321 6
imp 322 6
imp 185 323
imp 324 6
imp 325 6
imp 159 326
imp 327 6
imp 328 6
imp 132 329
imp 330 6
imp 331 6
imp 88 332
imp 333 6
imp 334 6
imp 44 335
imp 336 6"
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
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 142
+ 249 1
= 250 127
imp 251 89
all 252
imp 253 89
+ 51 1
= 255 17
imp 256 89
all 257
imp 258 89
s 161
+ 260 1
= 261 163
imp 262 89
all 263
imp 264 89
imp 123 265
imp 259 266
imp 254 267
all 268
all 269
all 270
all 271
= 255 6
imp 273 89
all 274
imp 275 89
all 276
= 255 5
imp 278 89
all 279
imp 280 89
= 255 69
imp 282 89
all 283
imp 284 89
imp 281 285
imp 259 286
all 287
all 288
* 1 1
* 290 5
= 291 17
* 5 5
* 293 1
= 294 127
imp 295 89
all 296
imp 297 89
= 1 51
imp 298 299
all 300
imp 301 89
imp 292 302
imp 303 89
imp 304 89
imp 281 305
imp 306 89
imp 307 89
imp 259 308
imp 309 89
imp 310 89
all 311
imp 312 89
imp 313 89
all 314
imp 315 89
imp 281 316
all 317
= 25 69
imp 319 89
all 320
imp 321 89
imp 281 322
all 323
all 324
= 70 5
imp 326 89
all 327
imp 328 89
imp 207 123
imp 329 330
all 331
all 332
s 51
+ 334 1
= 335 5
imp 336 89
all 337
imp 338 89
= 59 17
imp 340 89
all 341
imp 342 89
imp 299 89
= 1 5
imp 344 345
imp 343 346
all 347
imp 348 89
imp 339 349
imp 350 89
imp 351 89
imp 345 89
imp 353 89
imp 344 354
imp 355 89
imp 356 89
imp 343 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 352 362
imp 339 363
all 364
= 48 5
imp 366 89
all 367
imp 368 89
imp 369 206
all 370
= 5 0
imp 372 89
imp 207 373
imp 329 374
all 375
all 376
= 7 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 339 382
imp 383 89
imp 384 89
imp 343 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 352 390
imp 339 391
all 392
* 127 1
= 394 17
imp 395 89
all 396
imp 397 89
= 394 5
imp 399 89
all 400
imp 401 89
imp 329 402
imp 398 403
all 404
all 405
all 406
* 0 0
+ 408 1
= 409 0
imp 410 89
all 411
imp 412 89
* 51 51
= 255 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 413 419
imp 420 89
imp 215 381
all 422
all 423
imp 201 89
imp 425 219
all 426
all 427
s 293
+ 429 1
* 6 6
= 430 431
imp 432 89
all 433
imp 434 89
all 435
+ 293 1
= 437 293
imp 438 89
all 439
imp 440 89
imp 435 89
imp 441 442
imp 443 89
all 444
= 437 17
imp 446 89
all 447
imp 448 89
= 184 431
imp 450 89
all 451
imp 452 89
imp 453 89
imp 449 454
imp 455 89
s 127
= 437 457
imp 458 89
all 459
imp 460 89
s 457
+ 462 1
= 463 431
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 456 473
all 474
all 475
imp 456 89
all 477
imp 478 89
all 479
= 5 51
imp 481 89
imp 202 352
imp 482 483
imp 329 484
all 485
all 486
= 335 17
imp 488 89
all 489
imp 490 89
imp 201 352
imp 491 492
imp 329 493
all 494
all 495
= 7 293
imp 497 89
all 498
imp 499 89
imp 339 500
all 501
imp 456 381
imp 491 503
all 504
all 505
all 503
imp 339 507
all 508
* 17 17
+ 510 1
= 511 127
imp 512 89
all 513
imp 514 89
= 437 127
imp 516 89
all 517
imp 518 89
+ 457 1
= 520 431
imp 521 89
all 522
imp 523 89
imp 524 89
imp 519 525
imp 526 89
imp 527 123
imp 515 528
all 529
all 530
all 531
all 528
imp 343 89
imp 533 534
imp 339 535
all 536
imp 537 89
imp 339 538
imp 539 89
imp 351 540
imp 540 351
imp 542 89
imp 541 543
imp 544 89
all 545
= 59 127
imp 547 89
all 548
imp 549 89
imp 550 89
imp 219 551
imp 339 552
all 553
= 1 17
imp 344 555
imp 550 556
all 557
imp 558 89
imp 491 559
imp 560 89
imp 554 561
imp 453 562
imp 491 563
all 564
all 565
= 335 334
imp 567 89
all 568
imp 569 89
= 59 334
imp 571 89
all 572
imp 573 89
= 1 334
imp 344 575
imp 574 576
all 577
imp 578 89
imp 570 579
imp 580 89
imp 351 534
imp 582 89
imp 583 89
all 584
imp 585 89
imp 344 586
all 587
imp 231 89
all 589
imp 590 89
imp 591 206
all 592
imp 343 343
imp 102 594
all 595
imp 596 89
imp 92 597
imp 598 89
imp 599 89
imp 102 600
imp 601 89
all 602
imp 281 212
all 604
= 7 457
imp 606 89
all 607
imp 608 89
* 457 1
+ 610 5
= 611 17
imp 612 89
all 613
imp 614 89
imp 615 89
imp 609 616
imp 617 89
imp 618 89
all 619
imp 620 89
all 621
all 622
= 7 127
imp 624 89
all 625
imp 626 89
+ 69 1
= 628 127
imp 629 89
imp 627 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 281 638
all 639
all 640
= 17 0
= 1 127
imp 642 643
= 255 127
imp 645 89
all 646
imp 647 89
+ 394 5
= 649 142
imp 650 89
all 651
imp 652 89
imp 653 89
imp 627 654
imp 655 89
imp 648 656
imp 657 89
imp 644 658
imp 659 89
imp 632 660
all 661
all 662
all 663
all 664
imp 372 555
+ 70 5
= 667 127
imp 668 89
all 669
imp 670 89
imp 671 89
imp 381 672
imp 673 89
imp 259 674
imp 675 89
imp 666 676
imp 677 89
imp 678 89
all 679
imp 680 89
all 681
all 682
= 59 142
imp 684 89
all 685
imp 686 89
imp 550 343
imp 687 688
all 689
imp 690 89
imp 343 691
imp 692 89
imp 693 89
imp 550 694
imp 695 89
imp 687 343
imp 550 697
all 698
imp 699 89
imp 550 700
imp 701 89
imp 702 89
imp 343 703
imp 704 89
imp 696 705
all 706
all 707
all 708
= 394 18
imp 710 89
all 711
imp 712 89
imp 713 402
imp 398 714
all 715
all 716
all 717
imp 713 398
imp 402 719
all 720
all 721
all 722
+ 17 163
+ 0 394
= 724 725
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
imp 732 329
all 733
all 734
v n5
* 736 5
+ 142 737
* 736 1
+ 127 739
= 738 740
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
+ 127 737
+ 17 739
= 748 749
imp 750 89
all 751
imp 752 89
imp 753 89
all 754
imp 755 89
= 738 749
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 756 763
imp 747 764
all 765
all 766
all 767
all 768
* 142 5
+ 127 770
* 142 1
+ 17 772
= 771 773
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
+ 17 770
+ 127 772
= 781 782
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 780 789
all 790
all 791
all 792
= 772 127
imp 794 89
all 795
imp 796 89
imp 780 756
imp 797 798
all 799
all 800
all 801
all 802
imp 329 732
all 804
all 805
= 59 736
imp 807 89
all 808
imp 809 89
imp 810 343
imp 687 811
all 812
imp 813 89
imp 687 814
imp 815 89
imp 816 89
imp 550 817
imp 818 89
imp 550 811
all 820
imp 821 89
imp 687 822
imp 823 89
imp 824 89
imp 343 825
imp 826 89
imp 819 827
imp 747 828
all 829
all 830
all 831
all 832
imp 642 372
= 7 142
imp 835 89
all 836
imp 837 89
* 127 17
+ 839 1
= 840 142
imp 841 89
imp 838 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 648 847
imp 848 89
imp 834 849
imp 850 89
imp 632 851
all 852
all 853
all 854
all 855
imp 372 206
imp 259 635
imp 858 89
imp 857 859
imp 860 89
imp 861 89
all 862
imp 863 89
all 864
all 865
s 736
= 250 867
imp 868 89
all 869
imp 870 89
* 249 5
+ 872 127
= 873 736
* 249 1
+ 875 17
= 876 736
imp 877 219
imp 874 878
imp 871 879
all 880
all 881
all 882
all 883
all 884
all 885
= 520 736
imp 887 89
all 888
imp 889 89
* 142 127
+ 891 17
= 892 736
imp 893 89
imp 890 894
imp 895 89
= 7 736
imp 897 89
all 898
imp 899 89
+ 770 1
= 901 736
imp 902 89
imp 900 903
imp 904 89
= 127 5
= 17 1
imp 907 89
imp 906 908
imp 909 89
imp 905 910
imp 896 911
all 912
all 913
all 914
all 915
all 916
all 917
imp 660 632
imp 851 919
imp 648 920
all 921
all 922
all 923
all 924
imp 660 629
imp 851 926
all 927
all 928
all 929
all 930
+ 142 394
= 724 932
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 678 939
all 940
all 941
all 942
= 127 0
= 5 17
imp 944 945
= 255 142
imp 947 89
all 948
imp 949 89
= 184 142
imp 951 89
all 952
imp 953 89
+ 772 17
= 955 127
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 950 962
imp 963 89
imp 946 964
imp 965 89
imp 810 697
all 967
imp 968 89
imp 550 969
imp 970 89
imp 971 89
imp 687 972
imp 973 89
imp 827 974
imp 966 975
all 976
all 977
all 978
all 979
= 25 127
imp 981 89
all 982
imp 983 89
imp 696 89
all 985
imp 986 89
imp 984 987
all 988
all 989
all 990
all 987
all 992
* 839 1
= 994 163
imp 995 89
all 996
imp 997 89
imp 329 998
all 999
all 1000
all 1001
imp 642 89
imp 998 329
imp 1003 1004
all 1005
all 1006
all 1007
= 394 736
imp 1009 89
all 1010
imp 1011 89
= 394 142
imp 1013 89
all 1014
imp 1015 89
v n6
= 59 1017
imp 1018 89
all 1019
imp 1020 89
imp 810 687
imp 1021 1022
all 1023
imp 1024 89
imp 1016 1025
imp 1026 89
imp 1027 89
imp 1012 1028
imp 1029 89
* 17 736
= 59 1031
imp 1032 89
all 1033
imp 1034 89
* 17 142
= 59 1036
imp 1037 89
all 1038
imp 1039 89
* 17 127
= 59 1041
imp 1042 89
all 1043
imp 1044 89
imp 1040 1045
imp 1035 1046
imp 1030 1047
all 1048
all 1049
all 1050
all 1051
all 1052
imp 119 329
all 1054
all 1055
imp 343 299
imp 550 1057
all 1058
= 55 17
imp 1060 89
all 1061
imp 1062 89
= 59 51
imp 1064 89
all 1065
imp 1066 89
imp 343 1067
imp 550 1068
all 1069
imp 1070 89
imp 97 1071
imp 1072 89
imp 1073 89
imp 1063 1074
imp 1075 89
imp 1059 1076
all 1077
all 1078
= 394 69
imp 1080 89
all 1081
imp 1082 89
imp 398 1083
all 1084
all 1085
all 1086
imp 550 299
imp 343 1088
all 1089
= 59 839
imp 1091 89
all 1092
imp 1093 89
imp 1094 550
imp 550 1094
imp 1096 89
imp 1095 1097
imp 1098 89
imp 1090 1099
all 1100
all 1101
all 1102
imp 687 299
imp 343 1104
all 1105
imp 1094 343
imp 343 1094
imp 1108 89
imp 1107 1109
imp 1110 89
imp 1106 1111
all 1112
all 1113
all 1114
= 335 127
imp 1116 89
all 1117
imp 1118 89
imp 344 643
imp 687 1120
all 1121
imp 1122 89
imp 1119 1123
imp 1124 89
imp 398 89
imp 1126 402
imp 1083 1127
imp 1127 1083
imp 1129 89
imp 1128 1130
imp 1131 89
imp 1125 1132
all 1133
all 1134
all 1135
= 294 17
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 351 1141
all 1142
imp 343 550
imp 351 1144
all 1145
imp 1146 343
imp 1143 1147
imp 281 1148
all 1149
all 1150
imp 1140 299
all 1152
imp 351 688
all 1154
imp 1146 119
imp 1155 1156
imp 1153 1157
imp 301 1158
imp 281 1159
imp 259 1160
all 1161
all 1162
* 142 142
* 1164 127
= 1165 17
+ 736 1
= 1167 5
imp 1168 89
all 1169
imp 1170 89
imp 456 1171
imp 132 1172
imp 1166 1173
imp 950 1174
all 1175
all 1176
all 1177
all 1178
all 1179
= 250 17
imp 1181 89
all 1182
imp 1183 89
= 520 5
imp 1185 89
all 1186
imp 1187 89
+ 770 127
s 1189
+ 1190 1
= 1191 69
imp 1192 89
all 1193
imp 1194 89
imp 1188 1195
imp 1184 1196
all 1197
all 1198
all 1199
all 1200
= 250 5
imp 1202 89
all 1203
imp 1204 89
+ 772 127
= 1206 667
= 142 17
imp 906 89
imp 1208 1209
imp 1210 89
imp 1207 1211
imp 201 1212
imp 1205 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 8 127
imp 1220 89
all 1221
imp 1222 89
imp 1223 343
imp 281 1224
all 1225
imp 136 89
imp 1226 1227
imp 1228 89
imp 1229 89
imp 281 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
all 1235
all 1236
* 183 127
s 1238
= 7 1239
imp 1240 89
all 1241
imp 1242 89
* 1239 1
+ 1244 5
= 1245 142
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
* 1 1239
+ 1253 5
= 142 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1243 1259
imp 1260 89
imp 1252 1261
all 1262
all 1263
all 1264
all 1265
imp 1261 89
all 1267
imp 1268 89
all 1269
all 1270
all 1271
* 5 293
s 1273
= 58 1274
imp 1275 89
all 1276
imp 1277 89
imp 281 1278
all 1279
* 839 59
* 163 70
= 1281 1282
all 1283
all 1284
all 1285
all 1286
= 8 142
imp 1288 89
all 1289
imp 1290 89
imp 1291 810
imp 281 1292
all 1293
* 183 736
s 1295
* 1296 5
* 457 736
s 1298
* 1299 1
s 1300
= 1297 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 381 1308
imp 984 1309
imp 1294 1310
imp 950 1311
all 1312
all 1313
all 1314
all 1315
s 70
* 5 1317
+ 1318 1
* 17 1319
s 1320
s 69
* 1322 1317
= 1321 1323
all 1324
all 1325
all 1326
imp 219 550
imp 281 1328
all 1329
* 6 142
s 1331
* 1332 1
* 457 142
s 1334
* 1335 17
s 1336
= 1333 1337
imp 1338 89
all 1339
imp 1340 89
imp 627 1341
all 1342
imp 1343 89
all 1344
imp 1345 89
imp 1330 1346
imp 259 1347
all 1348
all 1349
s 610
+ 839 5
* 1351 1352
+ 17 1353
* 1 1352
+ 1355 17
* 1356 457
+ 1357 5
= 1354 1358
all 1359
all 1360
all 1361
all 1362
= 184 1335
imp 1364 89
all 1365
imp 1366 89
* 1 1335
+ 1368 17
= 736 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
* 1335 1
= 1377 5
imp 1378 89
all 1379
imp 1380 89
+ 736 5
= 1382 1369
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1367 1387
imp 1388 89
imp 1381 1389
imp 1376 1390
all 1391
all 1392
all 1393
all 1394
all 1395
imp 1223 687
imp 281 1397
all 1398
= 5 1369
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1367 1404
imp 1405 89
= 184 736
imp 1407 89
all 1408
imp 1409 89
* 183 1017
s 1411
= 7 1412
imp 1413 89
all 1414
imp 1415 89
v n7
* 1 1412
+ 1418 5
= 1417 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1416 1424
imp 1425 89
= 127 1419
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1416 1431
imp 1432 89
imp 1426 1433
imp 1410 1434
all 1435
all 1436
imp 1437 89
imp 1406 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1223 1443
imp 1399 1444
imp 648 1445
all 1446
all 1447
all 1448
all 1449
imp 1261 1291
all 1451
all 1452
all 1453
all 1454
= 184 457
imp 1456 89
all 1457
imp 1458 89
+ 610 17
= 1460 142
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
= 611 142
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 609 1472
imp 1473 89
imp 1474 119
imp 1467 1475
all 1476
all 1477
all 1478
all 1479
imp 1261 1252
all 1481
all 1482
all 1483
all 1484
= 7 1335
imp 1486 89
all 1487
imp 1488 89
+ 1368 5
= 736 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
imp 1497 119
imp 1376 1498
all 1499
all 1500
all 1501
all 1502
all 1503
= 143 5
imp 1505 89
all 1506
imp 1507 89
* 183 142
s 1509
= 7 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 5
= 127 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
imp 1426 1523
imp 1410 1524
all 1525
all 1526
imp 1527 89
all 1528
imp 1529 89
imp 1508 1530
imp 1226 1531
imp 281 1532
all 1533
all 1534
all 1535
all 1536
s 872
= 520 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 127
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
= 184 1017
imp 1552 89
all 1553
imp 1554 89
* 183 1417
s 1556
= 7 1557
imp 1558 89
all 1559
imp 1560 89
v n8
* 1 1557
+ 1563 5
= 1562 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1561 1569
imp 1570 89
imp 1571 1261
imp 1555 1572
all 1573
all 1574
imp 1575 89
imp 1551 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
all 1584
all 1585
all 1586
all 1587
* 183 1562
s 1589
= 7 1590
imp 1591 89
all 1592
imp 1593 89
v n9
* 1 1590
+ 1596 5
= 1595 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1594 1602
imp 1603 89
imp 1604 1426
imp 1410 1605
all 1606
all 1607
= 184 127
imp 1609 89
all 1610
imp 1611 89
= 736 1516
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1514 1617
imp 1618 89
imp 1619 1426
imp 1612 1620
imp 1608 1621
all 1622
all 1623
all 1624
all 1625
all 1626
all 1627
all 1628
* 457 1417
s 1630
= 7 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 5
= 1562 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
= 1 736
= 5 142
imp 1645 1646
imp 1645 89
imp 1648 119
imp 1649 89
imp 1647 1650
imp 1651 89
imp 1652 89
imp 1644 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 381 1661
all 1662
* 457 1595
s 1664
= 7 1665
imp 1666 89
all 1667
imp 1668 89
v n10
* 1 1665
+ 1671 5
= 1670 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1669 1677
imp 1678 89
= 1 1417
= 5 1017
imp 1680 1681
imp 1680 89
imp 1683 119
imp 1684 89
imp 1682 1685
imp 1686 89
imp 1687 89
imp 1679 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1261 1693
imp 1410 1694
all 1695
all 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1663 1703
all 1704
all 1705
all 1706
all 1707
all 1708
= 142 127
imp 1710 555
imp 1710 89
imp 1712 345
imp 1713 89
imp 1711 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
all 1719
all 1720
all 1721
all 1722
all 1703
all 1724
all 1725
all 1726
all 1727
= 128 142
imp 1729 89
all 1730
imp 1731 89
= 25 142
imp 1733 89
all 1734
imp 1735 89
imp 945 89
= 5 127
imp 1738 555
imp 1738 89
imp 1740 345
imp 1741 89
imp 1739 1742
imp 1743 89
imp 1744 838
imp 1737 1745
imp 1736 1746
imp 1732 1747
all 1748
all 1749
all 1750
all 1751
= 17 127
imp 1753 89
= 17 142
imp 1755 643
imp 1755 89
imp 1757 555
imp 1758 89
imp 1756 1759
imp 1760 89
imp 1646 643
imp 1646 89
imp 1763 345
imp 1764 89
imp 1762 1765
imp 1766 89
imp 1767 37
imp 1761 1768
imp 1740 1769
imp 1754 1770
all 1771
all 1772
all 1773
all 1774
all 1775
= 184 867
imp 1777 89
all 1778
imp 1779 89
= 7 249
imp 1781 89
all 1782
imp 1783 89
imp 1604 1784
imp 1780 1785
all 1786
all 1787
s 1017
= 520 1789
imp 1790 89
all 1791
imp 1792 89
= 184 1789
imp 1794 89
all 1795
imp 1796 89
* 183 1595
s 1798
= 7 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 5
= 1670 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 37
imp 1679 1813
imp 1797 1814
imp 1793 1815
all 1816
all 1817
all 1818
* 457 1017
s 1820
= 7 1821
imp 1822 89
all 1823
imp 1824 89
* 1 1821
+ 1826 5
= 1417 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1825 1832
imp 1833 89
= 1 142
imp 1835 1738
imp 1835 89
imp 1837 119
imp 1838 89
imp 1836 1839
imp 1840 89
imp 1841 89
imp 1679 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1426 1847
imp 1410 1848
all 1849
all 1850
imp 1426 838
imp 1410 1852
all 1853
all 1854
= 520 1017
imp 1856 89
all 1857
imp 1858 89
imp 1571 37
imp 1644 1860
imp 1555 1861
imp 1859 1862
all 1863
all 1864
all 1865
imp 1866 89
imp 1855 1867
imp 1868 89
imp 1851 1869
imp 1834 1870
imp 1819 1871
imp 1788 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
all 1879
= 7 1595
imp 1881 89
all 1882
imp 1883 89
imp 1261 1884
imp 1410 1885
all 1886
all 1887
imp 1619 37
imp 1497 1889
imp 1555 1890
imp 1859 1891
all 1892
all 1893
all 1894
= 128 1417
imp 1896 89
all 1897
imp 1898 89
imp 1895 1899
imp 1888 1900
all 1901
all 1902
all 1903
= 7 1789
imp 1905 89
all 1906
imp 1907 89
imp 1261 1908
imp 1780 1909
all 1910
all 1911
imp 1797 1890
imp 1793 1913
all 1914
all 1915
all 1916
= 520 249
imp 1918 89
all 1919
imp 1920 89
imp 1917 1921
imp 1912 1922
imp 1904 1923
all 1924
all 1925
all 1926
all 1927
= 7 1017
imp 1929 89
all 1930
imp 1931 89
imp 1261 1932
imp 1410 1933
all 1934
all 1935
imp 1895 1732
imp 1936 1937
all 1938
all 1939
all 1940
all 1941
imp 1942 89
imp 1588 1943
imp 1944 89
imp 1945 89
imp 1219 1946
imp 1947 89
imp 1948 89
imp 1201 1949
imp 1950 89
imp 1951 89
imp 1180 1952
imp 1953 89
imp 1954 89
imp 1163 1955
imp 1956 89
hyp
mp 318 1958 1958
mp 1163 1958 1958
mp 1180 1958 1958
mp 1201 1958 1958
mp 1219 1958 1958
mp 1588 1958 1958
mp 1942 1964 1958
intro 1965
mp 1945 1963 1966
intro 1967
mp 1948 1962 1968
intro 1969
mp 1951 1961 1970
intro 1971
mp 1954 1960 1972
intro 1973
mp 1957 1959 1974
intro 1975
intro 1976
imp 1410 1909
all 1978
all 1979
= 128 249
imp 1981 89
all 1982
imp 1983 89
imp 1895 1984
imp 1980 1985
all 1986
all 1987
all 1988
imp 1941 1989
all 1990
= 7 0
imp 1992 89
all 1993
imp 1994 89
imp 1261 1995
imp 1410 1996
all 1997
all 1998
= 128 0
imp 2000 89
all 2001
imp 2002 89
imp 1895 2003
imp 1999 2004
all 2005
all 2006
all 2007
ind 1941
* 51 17
s 2010
= 7 2011
imp 2012 89
all 2013
imp 2014 89
* 1 2011
+ 2016 5
= 127 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2015 2022
imp 2023 89
imp 2024 89
all 2025
= 736 1254
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 1243 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
all 2036
spec 1271 5 1958
spec 2037 1 2038
spec 1269 0 2039
= 143 0
imp 2041 89
all 2042
imp 2043 89
spec 196 1 1958
= 184 0
imp 2046 89
all 2047
imp 2048 89
imp 112 201
imp 2049 2050
= 520 17
imp 2052 89
all 2053
imp 2054 89
imp 123 1188
imp 2055 2056
all 2057
spec 140 208 1958
spec 2058 0 2059
spec 2051 1 2060
= 255 736
imp 2062 89
all 2063
imp 2064 89
* 51 127
s 2066
= 7 2067
imp 2068 89
all 2069
imp 2070 89
* 1 2067
+ 2072 5
= 142 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2071 2078
imp 2079 89
imp 2080 1995
imp 2065 2081
imp 1619 1995
imp 1555 2083
all 2084
spec 2085 0 1958
spec 2082 1 2086
= 0 127
imp 2088 89
= 2 142
imp 2090 89
all 2091
imp 2092 89
= 0 1
imp 2094 89
imp 2095 281
imp 112 2096
spec 225 0 1958
spec 2097 127 2098
spec 112 127 1958
mp 2093 2099 2100
refl 0
law 2102
subst 206 0 127 1958 2103
mp 944 1958 2104
intro 2105
mp 2089 2101 2106
mp 950 2087 2107
mp 2024 2108 1958
mp 1995 2061 2109
spec 112 1 1958
mp 112 2110 2111
mp 195 2045 2112
intro 2113
dne 2114
mp 2044 1958 2115
intro 2116
gen 2117
mp 2026 2040 2118
intro 2119
dne 2120
mp 2003 1958 2121
intro 2122
refl 17
law 2124
subst 643 17 0 1958 2125
spec 112 0 1958
subst 591 0 17 2126 2127
mp 2003 1958 2128
intro 2129
mp 1003 2123 2130
intro 2131
dne 2132
intro 2133
intro 2134
gen 2135
gen 2136
gen 2137
mp 2008 2009 2138
= 127 208
imp 2140 89
all 2141
spec 213 17 1958
mp 1003 2143 1958
= 143 867
imp 2145 89
all 2146
imp 2147 89
= 8 1789
imp 2149 89
all 2150
imp 2151 89
refl 127
law 2153
subst 1835 127 208 1958 2154
= 184 249
imp 2156 89
all 2157
imp 2158 89
= 7 1299
imp 2160 89
all 2161
imp 2162 89
* 1 1299
+ 2164 5
= 1017 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2163 2170
imp 2171 89
= 7 1296
imp 2173 89
all 2174
imp 2175 89
* 1 1296
+ 2177 5
= 1017 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2176 2183
imp 2184 89
imp 2185 37
imp 2172 2186
imp 2159 2187
imp 1921 2188
all 2189
all 2190
all 2191
s 1417
= 7 2193
imp 2194 89
all 2195
imp 2196 89
imp 1619 2197
imp 1459 2198
all 2199
all 2200
= 7 1670
imp 2202 89
all 2203
imp 2204 89
imp 1261 2205
imp 1410 2206
all 2207
all 2208
= 128 1562
imp 2210 89
all 2211
imp 2212 89
imp 1895 2213
imp 2209 2214
all 2215
all 2216
all 2217
v n11
= 7 2219
imp 2220 89
all 2221
imp 2222 89
imp 1261 2223
imp 1410 2224
all 2225
all 2226
= 128 1595
imp 2228 89
all 2229
imp 2230 89
imp 1895 2231
imp 2227 2232
all 2233
all 2234
all 2235
= 1017 1254
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 1243 2241
imp 2242 89
s 1562
= 7 2244
imp 2245 89
all 2246
imp 2247 89
imp 2243 2248
imp 2159 2249
all 2250
all 2251
= 520 867
imp 2253 89
all 2254
imp 2255 89
= 1417 1490
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 1489 2261
imp 2262 89
= 1417 1516
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 1514 2268
imp 2269 89
imp 2270 37
imp 2263 2271
imp 1780 2272
imp 2256 2273
all 2274
all 2275
all 2276
imp 2277 1797
imp 2252 2278
imp 2236 2279
v n12
= 7 2281
imp 2282 89
all 2283
imp 2284 89
imp 1261 2285
imp 1410 2286
all 2287
all 2288
= 128 1670
imp 2290 89
all 2291
imp 2292 89
imp 1895 2293
imp 2289 2294
all 2295
all 2296
all 2297
s 1595
= 7 2299
imp 2300 89
all 2301
imp 2302 89
imp 1261 2303
imp 1780 2304
all 2305
all 2306
= 520 2193
imp 2308 89
all 2309
imp 2310 89
imp 1917 2311
imp 2307 2312
imp 2298 2313
all 2314
v n13
= 7 2316
imp 2317 89
all 2318
imp 2319 89
imp 1261 2320
imp 1410 2321
all 2322
all 2323
= 128 2219
imp 2325 89
all 2326
imp 2327 89
imp 1895 2328
imp 2324 2329
all 2330
all 2331
all 2332
s 1670
= 7 2334
imp 2335 89
all 2336
imp 2337 89
imp 1261 2338
imp 1780 2339
all 2340
all 2341
= 520 2244
imp 2343 89
all 2344
imp 2345 89
imp 1917 2346
imp 2342 2347
imp 2333 2348
all 2349
all 2350
spec 1927 142 1958
spec 2351 1 2352
spec 2315 17 2353
spec 2280 5 2354
mp 2218 2355 1958
imp 2185 2248
imp 1612 2357
all 2358
all 2359
subst 2360 127 208 1958 1958
mp 2201 2356 2361
= 520 142
imp 2363 89
all 2364
imp 2365 89
imp 1426 37
imp 1834 2367
imp 954 2368
imp 2366 2369
all 2370
all 2371
all 2372
subst 2373 127 208 1958 1958
mp 2192 2362 2374
subst 2152 208 127 2155 2375
mp 2148 1958 2376
intro 2377
gen 2378
mp 2142 2144 2379
intro 2380
dne 2381
mp 1984 1958 2382
intro 2383
= 8 867
imp 2385 89
all 2386
imp 2387 89
spec 112 457 1958
subst 2388 0 17 2126 2389
mp 1984 1958 2390
intro 2391
mp 1003 2384 2392
intro 2393
dne 2394
intro 2395
intro 2396
gen 2397
gen 2398
gen 2399
intro 2400
gen 2401
mp 1991 2139 2402
mp 1942 1977 2403
intro 2404
* 249 17
s 2406
= 7 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 5
= 127 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
all 2421
spec 1269 17 2039
= 184 1562
imp 2424 89
all 2425
imp 2426 89
= 1 1595
= 5 736
imp 2428 2429
imp 2428 89
imp 2431 119
imp 2432 89
imp 2430 2433
imp 2434 89
imp 2435 89
imp 1644 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 1261 2441
imp 2427 2442
all 2443
all 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
* 457 1562
s 2451
= 7 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 5
= 1595 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
= 1 1670
imp 2466 1681
imp 2466 89
imp 2468 119
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2472 89
imp 2465 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 1261 2478
imp 1410 2479
all 2480
all 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
= 1 2219
imp 2489 1681
imp 2489 89
imp 2491 119
imp 2492 89
imp 2490 2493
imp 2494 89
imp 2495 89
imp 1679 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 1261 2501
imp 1410 2502
all 2503
all 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
all 2511
* 457 1670
s 2513
= 7 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 5
= 2219 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 1688
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1261 2532
imp 1410 2533
all 2534
all 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
all 2542
all 2543
= 2281 1672
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 1669 2549
imp 2550 89
imp 2551 1688
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 1261 2556
imp 1410 2557
all 2558
all 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
all 2566
all 2567
all 2568
spec 1727 17 1958
spec 2569 5 2570
spec 2544 142 2571
spec 2512 1 2572
spec 2488 127 2573
+ 867 1
= 2575 1789
imp 2576 89
all 2577
imp 2578 89
+ 1789 1
= 2580 2193
imp 2581 89
all 2582
imp 2583 89
imp 2427 1885
all 2585
all 2586
= 520 1595
imp 2588 89
all 2589
imp 2590 89
= 184 1595
imp 2592 89
all 2593
imp 2594 89
imp 2595 1890
imp 2591 2596
all 2597
all 2598
all 2599
imp 2600 89
imp 2587 2601
imp 2602 89
+ 1017 1
= 2604 1417
imp 2605 89
all 2606
imp 2607 89
+ 1417 1
= 2609 5
imp 2610 89
all 2611
imp 2612 89
+ 2193 1
= 2614 6
imp 2615 89
all 2616
imp 2617 89
imp 2613 2618
spec 190 736 1958
spec 2619 1017 2620
imp 2033 2205
imp 2595 2622
all 2623
all 2624
= 520 1670
imp 2626 89
all 2627
imp 2628 89
= 184 1670
imp 2630 89
all 2631
imp 2632 89
= 1017 1490
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 1489 2638
imp 2639 89
= 1017 1516
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 1514 2645
imp 2646 89
imp 2647 37
imp 2640 2648
imp 2633 2649
imp 2629 2650
all 2651
all 2652
all 2653
= 2609 1562
imp 2655 89
all 2656
imp 2657 89
imp 2654 2658
imp 2625 2659
imp 2633 2224
all 2661
all 2662
= 520 2219
imp 2664 89
all 2665
imp 2666 89
= 184 2219
imp 2668 89
all 2669
imp 2670 89
imp 2671 1890
imp 2667 2672
all 2673
all 2674
all 2675
+ 1562 1
= 2677 1595
imp 2678 89
all 2679
imp 2680 89
imp 2676 2681
imp 2663 2682
all 2683
spec 2297 736 1958
spec 2684 5 2685
spec 2660 1 2686
mp 2587 2687 1958
mp 2600 2688 1958
mp 2608 2621 2689
intro 2690
mp 2600 1958 1958
intro 2692
intro 2693
mp 2602 1958 2694
intro 2695
dne 2696
mp 2600 2691 2697
intro 2698
mp 2587 1958 1958
intro 2700
intro 2701
mp 2602 1958 2702
intro 2703
dne 2704
mp 2587 2699 2705
intro 2706
* 1789 142
s 2708
= 520 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 127
= 736 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
= 520 2299
imp 2723 89
all 2724
imp 2725 89
= 184 2299
imp 2727 89
all 2728
imp 2729 89
imp 2730 1861
imp 2726 2731
all 2732
all 2733
all 2734
= 184 2244
imp 2736 89
all 2737
imp 2738 89
imp 1426 2303
imp 2739 2740
all 2741
all 2742
imp 1571 2338
imp 2730 2744
all 2745
all 2746
= 520 2334
imp 2748 89
all 2749
imp 2750 89
= 184 2334
imp 2752 89
all 2753
imp 2754 89
imp 1604 37
imp 2465 2756
imp 2755 2757
imp 2751 2758
all 2759
all 2760
all 2761
* 2193 736
s 2763
= 7 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 5
= 1017 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2466 1738
imp 2778 2470
imp 2779 89
imp 2780 89
imp 2465 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 1619 2786
imp 2595 2787
all 2788
all 2789
imp 1619 2205
imp 2595 2791
all 2792
all 2793
imp 2633 2187
imp 2629 2795
all 2796
all 2797
all 2798
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2790 2802
imp 2777 2803
imp 2762 2804
imp 2747 2805
imp 2755 1785
all 2807
all 2808
s 2219
= 520 2810
imp 2811 89
all 2812
imp 2813 89
= 184 2810
imp 2815 89
all 2816
imp 2817 89
imp 2818 1814
imp 2814 2819
all 2820
all 2821
all 2822
* 2244 1017
s 2824
= 7 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 5
= 1417 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2185 1847
imp 2633 2839
all 2840
all 2841
imp 2185 838
imp 2633 2843
all 2844
all 2845
imp 2671 2368
imp 2667 2847
all 2848
all 2849
all 2850
imp 2851 89
imp 2846 2852
imp 2853 89
imp 2842 2854
imp 2838 2855
imp 2823 2856
imp 2809 2857
all 2858
imp 1812 1784
imp 1780 2860
all 2861
all 2862
* 183 1670
s 2864
= 7 2865
imp 2866 89
all 2867
imp 2868 89
* 1 2865
+ 2870 5
= 2219 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
imp 2878 37
imp 2527 2879
imp 1797 2880
imp 1793 2881
all 2882
all 2883
all 2884
imp 2527 1842
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 1426 2890
imp 1410 2891
all 2892
all 2893
imp 2894 1869
imp 1644 2895
imp 2885 2896
imp 2863 2897
all 2898
all 2899
imp 2878 1784
imp 1780 2901
all 2902
all 2903
* 457 2219
s 2905
= 7 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 5
= 2281 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
* 183 2219
s 2920
= 7 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 5
= 2281 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
imp 2934 37
imp 2919 2935
imp 1797 2936
imp 1793 2937
all 2938
all 2939
all 2940
= 1562 1419
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 1416 2946
imp 2947 89
imp 2919 1842
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2948 2953
imp 1410 2954
all 2955
all 2956
imp 2948 838
imp 1410 2958
all 2959
all 2960
= 1595 1637
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 1635 2966
imp 2967 89
= 1595 1564
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 1561 2973
imp 2974 89
imp 2975 37
imp 2968 2976
imp 1555 2977
imp 1859 2978
all 2979
all 2980
all 2981
imp 2982 89
imp 2961 2983
imp 2984 89
imp 2957 2985
imp 2465 2986
imp 2941 2987
imp 2904 2988
all 2989
all 2990
all 2991
imp 2934 1784
imp 1780 2993
all 2994
all 2995
* 457 2281
s 2997
= 7 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 5
= 2316 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
* 183 2281
s 3012
= 7 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 5
= 2316 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 37
imp 3011 3027
imp 1797 3028
imp 1793 3029
all 3030
all 3031
all 3032
imp 3011 1842
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 1426 3038
imp 1410 3039
all 3040
all 3041
imp 3042 1869
imp 1679 3043
imp 3033 3044
imp 2996 3045
all 3046
all 3047
all 3048
all 3049
= 2316 1597
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 1594 3055
imp 3056 89
imp 3057 1784
imp 1780 3058
all 3059
all 3060
v n14
= 3062 1672
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 1669 3067
imp 3068 89
= 3062 1805
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 1803 3074
imp 3075 89
imp 3076 37
imp 3069 3077
imp 1797 3078
imp 1793 3079
all 3080
all 3081
all 3082
= 2219 1827
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 1825 3088
imp 3089 89
imp 3069 1842
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 1426 3095
imp 1410 3096
all 3097
all 3098
imp 3099 1869
imp 3090 3100
imp 3083 3101
imp 3061 3102
all 3103
all 3104
all 3105
all 3106
all 3107
spec 1879 142 1958
spec 3108 127 3109
spec 3050 5 3110
spec 2992 1 3111
spec 2900 736 3112
spec 2859 1017 3113
spec 2806 17 3114
mp 2743 3115 1958
mp 2735 3116 1958
mp 2722 3117 1958
mp 2445 3118 1958
mp 2603 2707 3119
mp 2584 1958 3120
intro 3121
gen 3122
mp 2447 1958 3123
intro 3124
dne 3125
mp 2579 1958 3126
intro 3127
gen 3128
mp 2450 2574 3129
intro 3130
dne 3131
mp 871 1958 3132
intro 3133
gen 3134
mp 2422 2423 3135
intro 3136
dne 3137
intro 3138
intro 3139
intro 3140
gen 3141
gen 3142
gen 3143
gen 3144
mp 1928 2405 3145
intro 3146
* 249 1670
s 3148
= 7 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 5
= 2219 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 1653
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 1644 3167
imp 1859 3168
= 184 1417
imp 3170 89
all 3171
imp 3172 89
= 1 1017
imp 3174 2429
imp 3174 89
imp 3176 119
imp 3177 89
imp 3175 3178
imp 3179 89
imp 3180 89
imp 2919 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 1604 3186
imp 3173 3187
all 3188
spec 3189 5 1958
spec 3169 1 3190
mp 1410 3191 1958
mp 1426 3192 1958
imp 643 89
= 8 736
imp 3195 89
all 3196
imp 3197 89
= 143 736
imp 3199 89
all 3200
imp 3201 89
= 1167 1017
imp 3203 89
all 3204
imp 3205 89
= 25 1017
imp 3207 89
all 3208
imp 3209 89
imp 2429 1835
imp 2429 89
imp 3212 345
imp 3213 89
imp 3211 3214
imp 3215 89
imp 3216 1932
imp 1763 3217
imp 3210 3218
imp 3206 3219
= 25 1417
imp 3221 89
all 3222
imp 3223 89
imp 1681 1645
imp 1681 89
imp 3226 345
imp 3227 89
imp 3225 3228
imp 3229 89
= 7 1417
imp 3231 89
all 3232
imp 3233 89
imp 3230 3234
imp 3212 3235
imp 3224 3236
imp 2608 3237
all 3238
= 25 1562
imp 3240 89
all 3241
imp 3242 89
= 5 1417
imp 3244 555
imp 3244 89
imp 3246 345
imp 3247 89
imp 3245 3248
imp 3249 89
= 7 1562
imp 3251 89
all 3252
imp 3253 89
imp 3250 3254
imp 1737 3255
imp 3243 3256
imp 2213 3257
all 3258
all 3259
spec 1751 142 1958
spec 3260 127 3261
spec 3239 1 3262
spec 3220 5 3263
= 2575 6
imp 3265 89
all 3266
imp 3267 89
imp 3268 1171
spec 247 127 1958
spec 3269 142 3270
* 1789 1595
s 3272
= 250 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 142
= 1670 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
= 2580 1789
imp 3287 89
all 3288
imp 3289 89
= 2614 2193
imp 3291 89
all 3292
imp 3293 89
* 2193 1670
s 3295
= 7 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 5
= 2219 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
imp 3309 1908
imp 3294 3310
imp 2934 2197
imp 2739 3312
all 3313
spec 3314 736 1958
spec 3311 127 3315
spec 107 867 1958
mp 3290 3316 3317
mp 3286 3318 1958
mp 871 3271 3319
mp 3202 3264 3320
= 7 867
imp 3322 89
all 3323
imp 3324 89
spec 247 1 1958
spec 246 142 3326
= 250 2193
imp 3328 89
all 3329
imp 3330 89
imp 3162 1908
imp 3331 3332
spec 3314 17 1958
spec 3333 1 3334
= 2604 1789
imp 3336 89
all 3337
imp 3338 89
= 250 1417
imp 3340 89
all 3341
imp 3342 89
imp 2613 1205
imp 3343 3344
= 2575 17
imp 3346 89
all 3347
imp 3348 89
= 2575 5
imp 3350 89
all 3351
imp 3352 89
imp 123 3353
imp 3349 3354
all 3355
spec 140 183 1958
spec 3356 736 3357
spec 3345 867 3358
mp 1859 3359 1958
spec 117 736 1958
mp 3339 3360 3361
mp 1793 3335 3362
mp 1679 3363 1958
mp 3325 3327 3364
mp 3198 3321 3365
= 17 736
= 127 1
imp 3368 89
imp 1205 3369
spec 204 17 1958
spec 3370 736 3371
mp 1859 3372 1958
= 250 1665
imp 3374 89
all 3375
imp 3376 89
+ 1671 142
= 1670 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
= 127 1017
imp 3309 3386
imp 3162 3387
imp 3294 3388
imp 3331 3389
= 2575 2244
imp 3391 89
all 3392
imp 3393 89
* 867 2219
s 3395
= 7 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 5
= 2281 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
= 142 5
imp 2934 3410
imp 3409 3411
imp 2739 3412
imp 3394 3413
all 3414
imp 2730 3028
imp 2726 3416
all 3417
all 3418
spec 3419 17 1958
spec 3415 736 3420
spec 3390 127 3421
mp 1793 3422 3362
mp 3290 3423 3317
subst 3162 1 127 1958 1958
mp 3385 3424 3425
mp 3286 3426 1958
mp 3367 3373 3427
intro 3428
mp 3194 3366 3429
mp 1841 3430 1958
intro 3431
mp 1841 1958 1958
intro 3433
intro 3434
mp 1843 1958 3435
intro 3436
dne 3437
mp 1841 3432 3438
intro 3439
mp 1679 1958 1958
intro 3441
intro 3442
mp 1843 1958 3443
intro 3444
dne 3445
mp 1679 3440 3446
intro 3447
mp 1844 3448 1958
mp 1410 1958 3449
intro 3450
gen 3451
mp 1846 3193 3452
intro 3453
dne 3454
intro 3455
intro 3456
gen 3457
gen 3458
mp 1855 1958 3459
* 249 1562
s 3461
= 7 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 5
= 1595 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3409 3181
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3475 3480
imp 3343 3481
imp 3011 1688
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 1812 3487
imp 2427 3488
all 3489
spec 3490 17 1958
spec 3482 1 3491
mp 1859 3492 1958
mp 1644 3493 1958
= 127 17
* 249 2219
s 3496
= 7 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 5
= 2281 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
imp 3174 3367
imp 3176 907
imp 3512 89
imp 3511 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 3518 89
all 3519
= 184 2452
imp 3521 89
all 3522
imp 3523 89
+ 2457 17
= 1595 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
= 520 1417
imp 3533 89
all 3534
imp 3535 89
= 250 1562
imp 3537 89
all 3538
imp 3539 89
* 249 1595
s 3541
= 7 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 5
= 1670 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
* 867 2281
s 3556
= 7 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 5
= 2316 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
imp 3570 1688
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3555 3575
imp 3540 3576
* 457 2316
s 3578
= 7 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 5
= 3062 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
= 1 1562
imp 3593 3244
imp 3593 89
imp 3595 119
imp 3596 89
imp 3594 3597
imp 3598 89
imp 3599 89
imp 3592 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 2878 3605
imp 2595 3606
all 3607
spec 3608 17 1958
spec 3577 5 3609
mp 3536 3610 1958
mp 3532 3611 1958
= 250 2244
imp 3613 89
all 3614
imp 3615 89
= 2580 2299
imp 3617 89
all 3618
imp 3619 89
= 2575 2299
imp 3621 89
all 3622
imp 3623 89
* 1789 2281
s 3625
= 7 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 5
= 2316 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
= 736 142
imp 3570 3640
imp 3639 3641
imp 3624 3642
imp 3620 3643
= 2614 2334
imp 3645 89
all 3646
imp 3647 89
* 2193 2316
s 3649
= 7 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 5
= 3062 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
* 183 2316
s 3664
= 7 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 5
= 3062 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
= 1017 5
imp 3678 3679
imp 3663 3680
imp 2755 3681
imp 3648 3682
all 3683
* 457 3062
s 3685
= 7 3686
imp 3687 89
all 3688
imp 3689 89
v n15
* 1 3686
+ 3692 5
= 3691 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3690 3698
imp 3699 89
* 183 3062
s 3701
= 7 3702
imp 3703 89
all 3704
imp 3705 89
* 1 3702
+ 3707 5
= 3691 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
imp 3715 37
imp 3700 3716
imp 2818 3717
imp 2814 3718
all 3719
all 3720
spec 3721 142 1958
spec 3684 127 3722
spec 3644 1 3723
= 2677 2244
imp 3725 89
all 3726
imp 3727 89
= 2575 1562
imp 3729 89
all 3730
imp 3731 89
= 2580 1595
imp 3733 89
all 3734
imp 3735 89
+ 1595 1
= 3737 5
imp 3738 89
all 3739
imp 3740 89
= 2580 5
imp 3742 89
all 3743
imp 3744 89
imp 3741 3745
imp 3736 3746
= 2614 17
imp 3748 89
all 3749
imp 3750 89
= 2614 5
imp 3752 89
all 3753
imp 3754 89
imp 123 3755
imp 3751 3756
all 3757
spec 140 249 1958
spec 3758 1417 3759
spec 3747 2193 3760
mp 3732 3761 1958
spec 117 1417 1958
mp 3728 3762 3763
mp 3394 3724 3764
= 2575 1595
imp 3766 89
all 3767
imp 3768 89
imp 3741 3353
imp 3769 3770
= 2580 17
imp 3772 89
all 3773
imp 3774 89
imp 123 3745
imp 3775 3776
all 3777
spec 140 457 1958
spec 3778 1417 3779
spec 3771 2193 3780
mp 3540 3781 1958
mp 3728 3782 3763
mp 3616 3765 3783
imp 1681 3367
imp 3226 37
imp 3786 89
imp 3785 3787
imp 3788 89
= 17 1017
imp 3790 89
= 17 1417
imp 3792 3174
imp 3792 89
imp 3794 555
imp 3795 89
imp 3793 3796
imp 3797 89
imp 3244 3174
imp 3799 3248
imp 3800 89
imp 3801 37
imp 3798 3802
imp 3226 3803
imp 3791 3804
= 127 1417
imp 3806 89
= 127 1562
imp 3808 1680
imp 3808 89
imp 3810 643
imp 3811 89
imp 3809 3812
imp 3813 89
= 5 1562
imp 3815 1680
imp 3815 89
imp 3817 345
imp 3818 89
imp 3816 3819
imp 3820 89
imp 3821 906
imp 3814 3822
imp 3246 3823
imp 3807 3824
all 3825
= 17 1562
imp 3827 89
= 17 1595
imp 3829 3593
imp 3829 89
imp 3831 555
imp 3832 89
imp 3830 3833
imp 3834 89
= 5 1595
imp 3836 3593
imp 3836 89
imp 3838 345
imp 3839 89
imp 3837 3840
imp 3841 89
imp 3842 37
imp 3835 3843
imp 3817 3844
imp 3828 3845
all 3846
all 3847
= 17 1670
imp 3849 643
imp 3849 89
imp 3851 555
imp 3852 89
imp 3850 3853
imp 3854 89
= 5 1670
imp 3856 643
imp 3856 89
imp 3858 345
imp 3859 89
imp 3857 3860
imp 3861 89
imp 3862 37
imp 3855 3863
imp 1740 3864
imp 1754 3865
all 3866
all 3867
all 3868
spec 1775 1017 1958
spec 3869 736 3870
spec 3848 5 3871
spec 3826 1 3872
spec 3805 17 3873
= 142 1417
= 736 1
imp 3876 89
imp 3745 3877
spec 204 142 1958
spec 3878 1417 3879
mp 3732 3880 1958
* 2244 2219
s 3882
= 2580 3883
imp 3884 89
all 3885
imp 3886 89
* 1 3883
+ 3888 1017
= 2281 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
= 2580 3396
imp 3897 89
all 3898
imp 3899 89
+ 3401 1017
= 2281 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
+ 2244 1
= 3909 2244
imp 3910 89
all 3911
imp 3912 89
+ 2299 1
= 3914 2299
imp 3915 89
all 3916
imp 3917 89
* 2299 2281
s 3919
= 7 3920
imp 3921 89
all 3922
imp 3923 89
* 1 3920
+ 3925 5
= 2316 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3924 3931
imp 3932 89
= 736 1562
imp 3933 3934
imp 3639 3935
imp 3918 3936
imp 3620 3937
spec 3684 1417 3722
spec 3938 736 3939
mp 3394 3940 3764
spec 107 2193 1958
mp 3913 3941 3942
subst 3639 5 736 1958 1958
mp 3908 3943 3944
mp 3896 3945 1958
mp 3875 3881 3946
intro 3947
mp 3212 3874 3948
= 142 1
imp 3950 89
imp 3353 3951
spec 204 127 1958
spec 3952 1417 3953
mp 3540 3954 1958
= 2580 3497
imp 3956 89
all 3957
imp 3958 89
+ 3502 1017
= 2281 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
= 142 1562
imp 3933 3968
imp 3570 3969
imp 3918 3970
imp 3624 3971
= 2580 2334
imp 3973 89
all 3974
imp 3975 89
* 1789 2316
s 3977
= 7 3978
imp 3979 89
all 3980
imp 3981 89
* 1 3978
+ 3983 5
= 3062 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3982 3989
imp 3990 89
= 736 5
imp 3678 3992
imp 3991 3993
imp 2755 3994
imp 3976 3995
all 3996
spec 3721 127 1958
spec 3997 1417 3998
spec 3972 736 3999
mp 3616 4000 3783
mp 3913 4001 3942
subst 3570 1 736 1958 1958
mp 3967 4002 4003
mp 3896 4004 1958
mp 3806 3955 4005
intro 4006
mp 1648 3949 4007
mp 3789 4008 1958
mp 3515 4009 1958
subst 3639 5 1 4010 1958
mp 3409 3784 4011
mp 3510 4012 1958
intro 4013
mp 3515 1958 1958
intro 4015
intro 4016
mp 3517 1958 4017
intro 4018
dne 4019
mp 3515 4014 4020
intro 4021
mp 3510 1958 1958
intro 4023
intro 4024
mp 3517 1958 4025
intro 4026
dne 4027
mp 3510 4022 4028
intro 4029
mp 3518 4030 1958
mp 1710 1958 4031
intro 4032
gen 4033
mp 3520 3612 4034
intro 4035
dne 4036
intro 4037
mp 1652 1958 1958
intro 4039
intro 4040
mp 3163 1958 4041
intro 4042
dne 4043
mp 1652 4038 4044
intro 4045
mp 3162 1958 1958
intro 4047
intro 4048
mp 3163 1958 4049
intro 4050
dne 4051
mp 3162 4046 4052
intro 4053
mp 3164 4054 1958
mp 3495 1958 4055
intro 4056
gen 4057
mp 3166 3494 4058
intro 4059
dne 4060
intro 4061
intro 4062
intro 4063
intro 4064
gen 4065
gen 4066
gen 4067
mp 1866 3460 4068
intro 4069
intro 4070
intro 4071
intro 4072
intro 4073
gen 4074
gen 4075
gen 4076
gen 4077
gen 4078
gen 4079
gen 4080
mp 1880 3147 4081
intro 4082
mp 1764 1958 1958
intro 4084
intro 4085
mp 1766 1958 4086
intro 4087
dne 4088
mp 1763 4089 1958
mp 1758 1958 1958
intro 4091
intro 4092
mp 1760 1958 4093
intro 4094
dne 4095
mp 1757 4096 1958
refl 1
law 4098
subst 345 1 17 4097 4099
subst 3368 1 5 4090 4100
mp 37 1958 4101
intro 4102
mp 1762 1958 1958
intro 4104
intro 4105
mp 1766 1958 4106
intro 4107
dne 4108
mp 1646 4109 1958
subst 3368 1 127 4110 4100
mp 1753 1958 4111
intro 4112
dne 4113
mp 37 1958 4114
intro 4115
mp 1763 4103 4116
intro 4117
dne 4118
mp 37 1958 4119
intro 4120
mp 1756 1958 1958
intro 4122
intro 4123
mp 1760 1958 4124
intro 4125
dne 4126
mp 1755 4127 1958
subst 345 1 5 4090 4099
subst 907 1 127 4128 4129
mp 1738 1958 4130
intro 4131
dne 4132
mp 37 1958 4133
intro 4134
refl 5
law 4136
subst 555 5 142 1958 4137
subst 3368 142 5 4138 1958
mp 37 1958 4139
intro 4140
mp 1763 4135 4141
intro 4142
dne 4143
mp 37 1958 4144
intro 4145
mp 1757 4121 4146
intro 4147
dne 4148
intro 4149
intro 4150
intro 4151
intro 4152
gen 4153
gen 4154
gen 4155
gen 4156
gen 4157
mp 1776 4083 4158
intro 4159
mp 1741 1958 1958
intro 4161
intro 4162
mp 1743 1958 4163
intro 4164
dne 4165
mp 1740 4166 1958
subst 345 1 5 4167 4099
imp 908 1188
imp 136 4169
spec 225 5 1958
spec 4170 127 4171
mp 1736 4172 1958
mp 1740 4173 1958
subst 900 5 1 4168 4174
mp 838 1958 4175
intro 4176
mp 1739 1958 1958
intro 4178
intro 4179
mp 1743 1958 4180
intro 4181
dne 4182
mp 1738 4183 1958
subst 345 1 17 4184 4099
imp 3369 1205
imp 1508 4186
spec 225 17 1958
spec 4187 127 4188
mp 1732 4189 1958
subst 643 17 127 1958 2125
subst 907 127 17 4191 1958
mp 945 1958 4192
intro 4193
mp 1754 4190 4194
subst 900 17 1 4185 4195
mp 838 1958 4196
intro 4197
mp 1740 4177 4198
intro 4199
dne 4200
intro 4201
intro 4202
intro 4203
intro 4204
gen 4205
gen 4206
gen 4207
gen 4208
mp 1752 4160 4209
intro 4210
imp 2465 3181
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 381 4219
all 4220
imp 2527 3600
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 1261 4226
imp 1410 4227
all 4228
all 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4221 4236
imp 1680 1646
imp 4238 1685
imp 4239 89
imp 4240 89
imp 1679 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 381 4249
all 4250
imp 2428 1681
imp 4252 2433
imp 4253 89
imp 4254 89
imp 2919 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 1261 4260
imp 1410 4261
all 4262
all 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4251 4270
all 4271
imp 2527 1653
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 381 4280
all 4281
imp 1261 3487
imp 1410 4283
all 4284
all 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4282 4292
all 4293
all 4294
= 2281 1637
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 1635 4300
imp 4301 89
imp 4302 1653
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 381 4310
all 4311
imp 3069 1688
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 1261 4317
imp 1410 4318
all 4319
all 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4312 4327
all 4328
all 4329
all 4330
spec 1708 142 1958
spec 4331 127 4332
spec 4295 17 4333
spec 4272 5 4334
spec 4237 1 4335
imp 1426 89
all 4337
imp 1571 89
all 4339
imp 4340 89
= 1595 1254
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 1243 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
all 4351
spec 1271 736 1958
spec 4352 142 4353
spec 4341 1 4354
imp 3475 3181
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 3216 89
all 4364
imp 3790 1645
imp 3791 345
imp 4367 89
imp 4366 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 3806 555
imp 3807 345
imp 4375 89
imp 4374 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
all 4381
spec 1722 1 1958
spec 1721 142 4383
spec 4382 127 4384
spec 4373 1 4385
* 867 1595
s 4387
= 7 4388
imp 4389 89
all 4390
imp 4391 89
* 1 4388
+ 4393 5
= 1670 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4392 4399
imp 4400 89
imp 4401 1688
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
spec 4407 1 1958
= 184 1631
imp 4411 89
all 4412
imp 4413 89
+ 1636 17
= 1562 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 4364
imp 4423 89
spec 4358 5 1958
mp 4422 1958 1958
mp 3216 4426 1958
intro 4427
mp 4424 4425 4428
intro 4429
mp 4360 4410 4430
intro 4431
mp 4409 1958 4432
intro 4433
gen 4434
mp 4365 4386 4435
intro 4436
dne 4437
mp 4363 1958 4438
intro 4439
gen 4440
mp 4338 4355 4441
intro 4442
dne 4443
intro 4444
gen 4445
mp 1663 4336 4446
gen 4447
gen 4448
gen 4449
gen 4450
gen 4451
mp 1728 4211 4452
intro 4453
imp 3495 89
imp 3495 345
= 1 1
imp 4455 4457
imp 4458 89
imp 4456 4459
imp 4460 89
spec 1717 1 1958
mp 3495 1958 1958
intro 4463
dne 4464
intro 4465
mp 4456 1958 4466
intro 4099
mp 4458 4467 4468
intro 4469
mp 4461 4462 4470
intro 4471
mp 1719 1958 4472
intro 4473
= 5 5
imp 3495 4475
imp 4455 119
imp 4477 89
imp 4476 4478
imp 4479 89
spec 1717 5 1958
intro 4137
mp 4476 1958 4482
mp 4477 4483 4466
intro 4484
mp 4480 4481 4485
intro 4486
mp 1719 1958 4487
intro 4488
mp 4455 4474 4489
intro 4490
dne 4491
gen 4492
gen 4493
gen 4494
gen 4495
mp 1723 4454 4496
intro 4497
= 7 183
imp 4499 89
all 4500
imp 4501 89
imp 4502 1661
all 4503
imp 1780 1694
all 4505
all 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4504 4513
imp 1704 4514
all 4515
imp 1834 1842
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 1995 4524
all 4525
imp 1261 4216
imp 2049 4527
all 4528
all 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4526 4536
ind 1704
= 0 1254
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 1243 4543
imp 4544 89
imp 4545 1658
imp 2049 4546
all 4547
all 4548
imp 4549 89
all 4550
imp 4551 89
spec 4534 0 1958
* 183 0
s 4554
= 7 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 5
= 0 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 4521
imp 2049 4569
all 4570
all 4571
spec 4550 0 1958
= 184 17
imp 4574 89
all 4575
imp 4576 89
spec 196 5 1958
= 2 17
imp 4579 89
all 4580
imp 4581 89
= 520 0
imp 4583 89
all 4584
imp 4585 89
imp 112 1188
imp 4586 4587
imp 123 1205
imp 1184 4589
all 4590
spec 140 6 1958
spec 4591 0 4592
spec 4588 5 4593
mp 2049 4594 1958
spec 112 5 1958
mp 4582 4595 4596
mp 4577 4578 4597
intro 4598
dne 4599
intro 4600
intro 4601
gen 4602
gen 4603
mp 4572 4573 4604
intro 4605
mp 4552 4553 4606
intro 4607
intro 4608
mp 4537 4538 4609
imp 609 4219
spec 4611 1 1958
= 25 183
imp 4613 89
all 4614
imp 4615 89
imp 136 201
imp 1612 4617
spec 2058 5 2059
spec 4618 6 4619
mp 381 4620 1958
spec 117 5 1958
mp 4616 4621 4622
mp 4502 4612 4623
intro 4624
gen 4625
mp 1663 1958 4626
imp 1797 4227
all 4628
all 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
= 184 2193
imp 4637 89
all 4638
imp 4639 89
imp 2428 3815
imp 4641 2433
imp 4642 89
imp 4643 89
imp 2919 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 1261 4649
imp 4640 4650
all 4651
all 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
* 867 1562
s 4660
= 7 4661
imp 4662 89
all 4663
imp 4664 89
* 1 4661
+ 4666 5
= 1595 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
imp 4674 3181
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
= 520 457
imp 4682 89
all 4683
imp 4684 89
imp 1693 89
all 4686
imp 4687 89
imp 1784 4688
spec 4689 17 1958
spec 107 183 1958
mp 4685 4690 4691
imp 2466 3836
imp 4693 2470
imp 4694 89
imp 4695 89
imp 3011 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 1261 4701
imp 2739 4702
all 4703
all 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
* 1789 5
s 4712
= 520 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 127
= 17 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
imp 1426 1261
imp 2427 4727
all 4728
all 4729
imp 4730 89
imp 4726 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
* 2193 5
s 4739
= 520 4740
imp 4741 89
all 4742
imp 4743 89
* 1 4740
+ 4745 127
= 17 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4744 4751
imp 4752 89
imp 2595 1572
all 4754
all 4755
imp 4756 89
imp 4753 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 1604 1261
imp 1555 4766
all 4767
all 4768
imp 4769 89
imp 1551 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
all 4778
= 1670 1564
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 1561 4784
imp 4785 89
imp 4786 1261
imp 1555 4787
all 4788
all 4789
imp 4790 89
imp 1551 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
all 4799
all 4800
spec 1587 17 1958
spec 4801 5 4802
spec 4779 127 4803
spec 4765 1 4804
imp 2489 3856
imp 4806 2493
imp 4807 89
imp 4808 89
imp 3592 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 1261 4814
imp 2730 4815
all 4816
all 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
= 1 2281
= 5 2219
imp 4825 4826
imp 4825 89
imp 4828 119
imp 4829 89
imp 4827 4830
imp 4831 89
imp 4832 89
imp 3700 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 1261 4838
imp 2755 4839
all 4840
all 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 2033 4814
imp 2730 4849
all 4850
all 4851
imp 4852 89
all 4853
imp 4854 89
spec 4846 5 1958
spec 4853 1 1958
* 249 2316
s 4858
= 7 4859
imp 4860 89
all 4861
imp 4862 89
* 1 4859
+ 4864 5
= 3062 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4863 4870
imp 4871 89
imp 4872 4809
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 1644 4877
imp 2591 4878
imp 1604 4838
imp 2633 4880
all 4881
spec 4882 5 1958
spec 4879 1 4883
mp 2427 4884 1958
imp 1604 2185
imp 2633 4886
all 4887
all 4888
imp 1812 1426
imp 2671 4890
all 4891
all 4892
imp 1497 1644
imp 2591 4894
imp 4893 4895
= 184 2281
imp 4897 89
all 4898
imp 4899 89
imp 2878 1571
imp 4900 4901
all 4902
all 4903
imp 2185 1604
imp 2633 4905
imp 4904 4906
all 4907
imp 2934 1604
imp 1410 4909
all 4910
all 4911
imp 1426 1812
imp 1612 4913
imp 4912 4914
all 4915
all 4916
= 1670 1419
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 1416 4922
imp 4923 89
imp 3026 4924
imp 1410 4925
all 4926
all 4927
= 1562 1516
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 1514 4933
imp 4934 89
imp 4935 2878
imp 1612 4936
imp 4928 4937
all 4938
all 4939
all 4940
imp 3678 1426
imp 1410 4942
all 4943
all 4944
imp 1619 2934
imp 1612 4946
imp 4945 4947
all 4948
all 4949
all 4950
all 4951
= 3691 1597
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 1594 4957
imp 4958 89
imp 4959 1426
imp 1410 4960
all 4961
all 4962
= 2316 1419
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 1416 4968
imp 4969 89
imp 1619 4970
imp 1612 4971
imp 4963 4972
all 4973
all 4974
all 4975
all 4976
all 4977
spec 1628 1017 1958
spec 4978 736 4979
spec 4952 127 4980
spec 4941 17 4981
spec 4917 1417 4982
spec 4908 5 4983
spec 4896 1 4984
mp 4889 4985 1958
mp 2427 4986 1958
mp 1261 4987 1958
mp 1426 4885 4988
intro 4989
spec 4170 1417 4171
= 520 6
imp 4992 89
all 4993
imp 4994 89
imp 4995 136
spec 247 5 1958
spec 4996 1417 4997
mp 2739 4998 1958
mp 3243 4991 4999
mp 3246 5000 1958
mp 2427 4990 5001
mp 4701 1958 5002
intro 5003
imp 2489 3849
imp 2491 907
imp 5006 89
imp 5005 5007
imp 5008 89
imp 5009 89
imp 3678 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
subst 555 5 1417 1958 4137
* 2334 2316
s 5017
= 7 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 5
= 3062 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
imp 5031 4809
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
* 2244 127
s 5037
= 7 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 5
= 142 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 2575 5038
imp 5052 89
all 5053
imp 5054 89
+ 5043 736
= 142 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
* 2299 142
s 5064
= 2580 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 1017
= 736 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
= 7 5065
imp 5079 89
all 5080
imp 5081 89
+ 5070 5
= 736 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 5090 3876
imp 5078 5091
* 2334 736
s 5093
= 184 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 17
= 1017 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
= 7 5094
imp 5108 89
all 5109
imp 5110 89
+ 5099 5
= 1017 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
imp 5119 119
imp 5107 5120
all 5121
= 184 1821
imp 5123 89
all 5124
imp 5125 89
+ 1826 17
= 1417 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 1834 119
imp 5134 5135
all 5136
all 5137
= 1562 1369
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 1367 5143
imp 5144 89
= 1562 1490
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 1489 5150
imp 5151 89
imp 5152 119
imp 5145 5153
all 5154
all 5155
all 5156
spec 1503 127 1958
spec 5157 17 5158
spec 5138 1417 5159
spec 5122 142 5160
spec 5092 1 5161
mp 5063 5162 1958
= 184 1332
imp 5164 89
all 5165
imp 5166 89
* 1 1332
+ 5168 17
= 736 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
subst 5176 5 1417 1958 1958
mp 5051 5163 5177
subst 5036 142 1 5178 1958
subst 5015 1417 5 5016 5179
mp 4701 1958 5180
intro 5181
mp 3246 5004 5182
intro 5183
dne 5184
intro 5185
intro 5186
gen 5187
gen 5188
mp 4705 4857 5189
intro 5190
mp 4855 4856 5191
intro 5192
intro 5193
mp 4730 1958 1958
intro 5195
intro 5196
mp 4732 1958 5197
intro 5198
dne 5199
mp 4730 5194 5200
intro 5201
mp 4726 1958 1958
intro 5203
intro 5204
mp 4732 1958 5205
intro 5206
dne 5207
mp 4726 5202 5208
intro 5209
mp 4733 5210 1958
mp 4848 1958 5211
intro 5212
gen 5213
mp 4735 1958 5214
intro 5215
dne 5216
mp 4824 1958 5217
intro 5218
gen 5219
mp 4738 4805 5220
intro 5221
dne 5222
mp 4711 1958 5223
intro 5224
gen 5225
mp 4681 4692 5226
intro 5227
dne 5228
mp 4659 1958 5229
intro 5230
gen 5231
mp 1699 1958 5232
intro 5233
dne 5234
mp 4636 1958 5235
intro 5236
gen 5237
mp 1702 4627 5238
intro 5239
dne 5240
intro 5241
intro 5242
gen 5243
mp 4516 4610 5244
gen 5245
gen 5246
gen 5247
gen 5248
mp 1709 4498 5249
intro 5250
imp 1644 89
all 5252
imp 1604 89
all 5254
imp 5255 89
= 1670 1254
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 1243 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
all 5266
spec 1271 1017 1958
spec 5267 736 5268
spec 5256 5 5269
= 184 1299
imp 5271 89
all 5272
imp 5273 89
+ 2164 17
= 1017 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5274 5280
imp 5281 89
* 249 1017
s 5283
= 184 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 17
= 1417 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
= 7 5284
imp 5298 89
all 5299
imp 5300 89
+ 5289 5
= 1417 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5301 5307
imp 5308 89
imp 5309 119
imp 5297 5310
* 867 1417
s 5312
= 184 5313
imp 5314 89
all 5315
imp 5316 89
* 1 5313
+ 5318 17
= 1562 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5317 5324
imp 5325 89
= 7 5313
imp 5327 89
all 5328
imp 5329 89
+ 5318 5
= 1562 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 5338 119
imp 5326 5339
all 5340
imp 2465 119
imp 3532 5342
all 5343
all 5344
= 1670 1369
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 1367 5350
imp 5351 89
= 1670 1490
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 1489 5357
imp 5358 89
imp 5359 119
imp 5352 5360
all 5361
all 5362
all 5363
spec 1503 736 1958
spec 5364 142 5365
spec 5345 17 5366
spec 5341 1 5367
spec 5311 5 5368
= 250 736
imp 5370 89
all 5371
imp 5372 89
imp 3475 5309
imp 5373 5374
imp 1812 1571
imp 1555 5376
all 5377
spec 5378 17 1958
spec 5375 1 5379
mp 2366 5380 1958
mp 1644 5381 1958
mp 2172 5369 5382
mp 5282 5383 1958
subst 3475 1 5 5384 1958
mp 4422 1958 5385
intro 5386
gen 5387
mp 5253 5270 5388
intro 5389
dne 5390
intro 5391
intro 5392
intro 5393
gen 5394
gen 5395
gen 5396
gen 5397
gen 5398
gen 5399
gen 5400
mp 1629 5251 5401
intro 5402
imp 1291 343
imp 281 5404
all 5405
+ 736 17
+ 5407 1
= 5408 5
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
imp 5415 89
imp 281 5416
imp 5417 89
imp 5418 89
all 5419
+ 1017 127
+ 5421 1
= 5422 5
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 1226 5427
imp 5428 89
imp 5429 89
imp 281 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
spec 1236 128 1958
spec 5435 5 5436
* 867 5
s 5438
= 250 5439
imp 5440 89
all 5441
imp 5442 89
* 1 5439
+ 5444 142
= 17 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5443 5450
imp 5451 89
imp 3173 4766
all 5453
all 5454
imp 5455 89
imp 5452 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 1571 1523
imp 1555 5465
all 5466
all 5467
imp 5468 89
all 5469
imp 3198 343
imp 281 5471
all 5472
= 2604 5
imp 5474 89
all 5475
imp 5476 89
imp 1604 1523
imp 3173 5478
all 5479
all 5480
imp 5481 89
all 5482
imp 5483 89
imp 5477 5484
imp 5473 5485
imp 281 5486
imp 1812 1523
imp 1410 5488
all 5489
all 5490
imp 5491 89
all 5492
imp 5493 89
imp 2613 5494
imp 1226 5495
imp 281 5496
all 5497
= 2677 5
imp 5499 89
all 5500
imp 5501 89
= 2219 1419
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 1416 5507
imp 5508 89
imp 5509 1523
imp 1410 5510
all 5511
all 5512
imp 5513 89
all 5514
imp 5515 89
imp 5502 5516
imp 1226 5517
imp 281 5518
all 5519
all 5520
spec 1536 142 1958
spec 5521 127 5522
spec 5498 17 5523
spec 5487 1 5524
mp 281 5525 1958
mp 5406 5526 1958
= 1167 5407
imp 5528 89
all 5529
imp 5530 89
= 2604 5421
imp 5532 89
all 5533
imp 5534 89
imp 5426 5477
imp 5535 5536
= 2609 17
imp 5538 89
all 5539
imp 5540 89
imp 123 2613
imp 5541 5542
all 5543
+ 142 5
spec 140 142 1958
spec 5544 5545 5546
spec 5537 1 5547
= 5545 5545
spec 5529 5 1958
refl 5545
law 5551
mp 5549 5550 5552
intro 5553
mp 5531 5548 5554
mp 5412 5555 1958
mp 1171 5527 5556
= 2575 4713
imp 5558 89
all 5559
imp 5560 89
+ 4718 736
= 17 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5561 5567
imp 5568 89
imp 1812 1261
imp 2427 5570
all 5571
all 5572
imp 5573 89
imp 5569 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
* 867 127
s 5583
= 250 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 142
= 5 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
= 142 2178
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 2176 5602
imp 5603 89
= 127 2178
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 2176 5609
imp 5610 89
imp 5604 5611
imp 3173 5612
all 5613
all 5614
imp 5615 89
imp 5597 5616
imp 5617 89
imp 5618 89
all 5619
imp 3198 550
imp 281 5621
all 5622
= 8 1017
imp 5624 89
all 5625
imp 5626 89
imp 5627 687
imp 281 5628
all 5629
= 184 2709
imp 5631 89
all 5632
imp 5633 89
+ 2714 17
= 5 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
= 736 1419
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 1416 5647
imp 5648 89
imp 5649 1433
imp 2427 5650
all 5651
all 5652
imp 5653 89
imp 5642 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 1223 5659
imp 5630 5660
imp 648 5661
imp 1223 810
imp 281 5663
all 5664
= 5 5275
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5274 5670
imp 5671 89
= 1017 1564
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 1561 5677
imp 5678 89
= 127 1564
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 1561 5684
imp 5685 89
imp 5679 5686
imp 1410 5687
all 5688
all 5689
imp 5690 89
imp 5672 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 1291 5696
imp 5665 5697
imp 950 5698
all 5699
spec 1449 1 1958
spec 1448 5 5701
spec 5700 127 5702
spec 5662 17 5703
mp 259 5704 1958
mp 5623 5705 1958
= 5422 17
imp 5707 89
all 5708
imp 5709 89
= 128 5421
imp 5711 89
all 5712
imp 5713 89
+ 1417 142
= 143 5715
imp 5716 89
all 5717
imp 5718 89
+ 5715 1
= 5720 5
imp 5721 89
all 5722
imp 5723 89
imp 5724 1508
imp 5719 5725
= 1167 17
imp 5727 89
all 5728
imp 5729 89
imp 123 1171
imp 5730 5731
all 5732
spec 140 17 1958
spec 5733 5407 5734
spec 5726 5 5735
+ 17 736
= 5737 5407
spec 5712 736 1958
+ 1 127
= 128 5740
spec 15 17 1958
spec 5741 736 5742
mp 5738 5739 5743
intro 5744
mp 5714 5736 5745
mp 5710 5746 1958
mp 132 5706 5747
= 2580 4740
imp 5749 89
all 5750
imp 5751 89
+ 4745 1017
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5752 5758
imp 5759 89
imp 2878 1261
imp 2595 5761
all 5762
all 5763
imp 5764 89
imp 5760 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
spec 5771 1 1958
imp 1604 5611
imp 3173 5775
all 5776
all 5777
imp 5778 89
imp 5597 5779
imp 5780 89
spec 5577 17 1958
mp 5597 1958 1958
= 520 1562
imp 5784 89
all 5785
imp 5786 89
= 736 1827
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 1825 5792
imp 5793 89
= 142 1827
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 1825 5799
imp 5800 89
imp 5794 5801
imp 5787 5802
= 736 1564
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 1561 5808
imp 5809 89
imp 5679 5810
imp 2595 5811
all 5812
spec 5813 5 1958
spec 5803 1 5814
mp 3173 5815 1958
imp 1679 5794
imp 5787 5817
imp 2878 5679
imp 2595 5819
all 5820
spec 5821 5 1958
spec 5818 1 5822
mp 3173 5823 1958
mp 1604 5824 1958
mp 5604 5816 5825
intro 5826
intro 5827
gen 5828
gen 5829
mp 5778 5783 5830
intro 5831
mp 5781 5782 5832
intro 5833
mp 5579 5774 5834
intro 5835
intro 5836
mp 5615 1958 1958
intro 5838
intro 5839
mp 5617 1958 5840
intro 5841
dne 5842
mp 5615 5837 5843
intro 5844
intro 5783
intro 5846
mp 5617 1958 5847
intro 5848
dne 5849
mp 5597 5845 5850
intro 5851
mp 5618 5852 1958
mp 5773 1958 5853
intro 5854
gen 5855
mp 5620 5748 5856
intro 5857
dne 5858
mp 5582 1958 5859
intro 5860
gen 5861
mp 5470 5557 5862
intro 5863
dne 5864
intro 5865
mp 5412 1958 1958
intro 5867
intro 5868
mp 5414 1958 5869
intro 5870
dne 5871
mp 5412 5866 5872
intro 5873
mp 5406 1958 1958
intro 5875
intro 5876
mp 5414 1958 5877
intro 5878
dne 5879
mp 5406 5874 5880
intro 5881
mp 5415 1958 1958
intro 5883
intro 5884
mp 5417 1958 5885
intro 5886
dne 5887
mp 5415 5882 5888
intro 5889
mp 281 1958 1958
intro 5891
intro 5892
mp 5417 1958 5893
intro 5894
dne 5895
mp 281 5890 5896
intro 5897
mp 5418 5898 1958
mp 5464 1958 5899
intro 5900
gen 5901
mp 5420 5437 5902
intro 5903
dne 5904
gen 5905
gen 5906
gen 5907
gen 5908
mp 1588 5403 5909
intro 5910
imp 1571 5611
imp 954 5912
all 5913
all 5914
imp 5915 89
all 5916
imp 5917 89
imp 1223 5918
all 5919
= 25 17
imp 5921 89
all 5922
imp 5923 89
spec 5919 5 1958
spec 107 5 1958
mp 5924 5925 5926
intro 5927
imp 2159 5912
all 5929
all 5930
imp 5931 89
all 5932
imp 5933 89
imp 627 5934
imp 5919 5935
all 5936
imp 2049 1524
all 5938
all 5939
imp 5940 89
all 5941
imp 5942 89
imp 4582 5943
ind 5919
imp 2185 4545
imp 2049 5946
all 5947
all 5948
spec 5941 0 1958
mp 5949 5950 4604
intro 5951
intro 5952
mp 5944 5945 5953
mp 1223 1958 1958
imp 1604 1433
imp 1780 5956
all 5957
all 5958
imp 5959 89
all 5960
imp 5961 89
imp 1834 89
all 5963
spec 4341 5 4354
imp 1812 5686
imp 1797 5966
all 5967
all 5968
imp 5969 89
all 5970
imp 5971 89
* 249 736
s 5973
= 184 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 17
= 5 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5810 5686
imp 1555 5988
all 5989
all 5990
imp 5991 89
imp 5987 5992
imp 5993 89
imp 5994 89
all 5995
imp 3198 1021
imp 281 5997
all 5998
* 867 1017
s 6000
= 184 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 17
= 5 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
= 1017 1597
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 1594 6019
imp 6020 89
= 127 1597
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 1594 6026
imp 6027 89
imp 6021 6028
imp 3173 6029
all 6030
all 6031
imp 6032 89
imp 6014 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 3198 6038
imp 5999 6039
imp 2065 6040
= 255 1017
imp 6042 89
all 6043
imp 6044 89
= 59 1417
imp 6046 89
all 6047
imp 6048 89
imp 1223 6049
imp 281 6050
all 6051
= 5 4415
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 4414 6057
imp 6058 89
= 1417 1805
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 1803 6064
imp 6065 89
= 127 1805
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 1803 6071
imp 6072 89
imp 6066 6073
imp 1410 6074
all 6075
all 6076
imp 6077 89
imp 6059 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 5627 6083
imp 6052 6084
imp 6045 6085
all 6086
imp 2948 1433
imp 1410 6088
all 6089
all 6090
imp 6091 89
imp 1406 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 1223 6097
imp 1399 6098
imp 648 6099
all 6100
all 6101
spec 1449 5 1958
spec 6102 127 6103
spec 6087 17 6104
spec 6041 1 6105
mp 950 6106 1958
= 8 1417
imp 6108 89
all 6109
imp 6110 89
imp 6111 1021
imp 281 6112
spec 6113 1 1958
mp 281 6114 1958
= 143 1017
imp 6116 89
all 6117
imp 6118 89
= 25 736
imp 6120 89
all 6121
imp 6122 89
imp 1171 123
imp 6123 6124
spec 140 1 1958
spec 139 127 6126
spec 6125 736 6127
mp 1291 6128 1958
mp 6119 6129 1958
mp 5627 6115 6130
intro 6131
intro 6132
gen 6133
mp 1294 6107 6134
= 2609 142
imp 6136 89
all 6137
imp 6138 89
imp 5502 123
imp 3243 6140
spec 139 1017 6126
spec 6141 127 6142
* 249 1417
s 6144
= 7 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 5
= 1562 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
= 8 1562
imp 6159 89
all 6160
imp 6161 89
imp 6158 6162
= 8 1595
imp 6164 89
all 6165
imp 6166 89
imp 1604 6167
all 6168
= 8 1670
imp 6170 89
all 6171
imp 6172 89
imp 5263 6173
all 6174
all 6175
spec 1454 1017 1958
spec 6176 736 6177
spec 6169 17 6178
spec 6163 1 6179
mp 1834 6180 1958
mp 6111 6143 6181
mp 6139 6182 1958
mp 1291 6135 6183
imp 2878 6028
imp 4640 6185
all 6186
all 6187
imp 6188 89
all 6189
imp 6190 89
spec 6189 1 1958
= 1017 2458
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 2456 6197
imp 6198 89
= 142 2458
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 2456 6204
imp 6205 89
imp 6199 6206
imp 3536 6207
= 736 1805
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 1803 6213
imp 6214 89
imp 6066 6215
imp 2427 6216
all 6217
spec 6218 5 1958
spec 6208 1 6219
mp 1555 6220 1958
imp 2527 6199
imp 3536 6222
imp 2934 6066
imp 2427 6224
all 6225
spec 6226 5 1958
spec 6223 1 6227
mp 1555 6228 1958
mp 1812 6229 1958
mp 5810 6221 6230
intro 6231
spec 4170 736 4171
spec 4996 736 4997
mp 1797 6234 1958
mp 3210 6233 6235
mp 3212 6236 1958
mp 1555 6232 6237
mp 5686 1958 6238
intro 6239
* 6 1562
s 6241
= 184 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 17
= 142 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
subst 555 5 736 1958 4137
= 7 3273
imp 6257 89
all 6258
imp 6259 89
+ 3278 5
= 1670 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6260 6266
imp 6267 89
* 2193 1562
s 6269
= 7 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 5
= 142 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
= 2575 3296
imp 6284 89
all 6285
imp 6286 89
+ 3301 736
= 2219 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 3309 3950
imp 6295 6296
= 184 3883
imp 6298 89
all 6299
imp 6300 89
+ 3888 17
= 2281 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6301 6307
imp 6308 89
= 7 3883
imp 6310 89
all 6311
imp 6312 89
+ 3888 5
= 2281 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6321 119
imp 6309 6322
all 6323
= 184 2998
imp 6325 89
all 6326
imp 6327 89
+ 3003 17
= 2316 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 3011 119
imp 6336 6337
all 6338
all 6339
= 3062 1369
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 1367 6345
imp 6346 89
= 3062 1490
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 1489 6352
imp 6353 89
imp 6354 119
imp 6347 6355
all 6356
all 6357
all 6358
spec 1503 1595 1958
spec 6359 1562 6360
spec 6340 736 6361
spec 6324 127 6362
spec 6297 1 6363
mp 3286 6364 1958
mp 6268 6365 1958
subst 6283 127 1 6366 1958
intro 6367
* 6 1670
s 6369
= 184 6370
imp 6371 89
all 6372
imp 6373 89
* 1 6370
+ 6375 17
= 2219 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6374 6381
imp 6382 89
refl 736
law 6384
subst 3174 736 5 6256 6385
subst 6383 5 736 6386 1958
mp 6268 6368 6387
subst 6255 736 5 6256 6388
mp 5686 1958 6389
intro 6390
mp 3212 6240 6391
intro 6392
dne 6393
intro 6394
intro 6395
gen 6396
gen 6397
mp 5969 6192 6398
intro 6399
intro 6400
mp 5991 1958 1958
intro 6402
intro 6403
mp 5993 1958 6404
intro 6405
dne 6406
mp 5991 6401 6407
intro 6408
mp 5987 1958 1958
intro 6410
intro 6411
mp 5993 1958 6412
intro 6413
dne 6414
mp 5987 6409 6415
intro 6416
mp 5994 6417 1958
mp 6191 1958 6418
intro 6419
gen 6420
mp 5996 6184 6421
intro 6422
dne 6423
mp 5972 1958 6424
intro 6425
gen 6426
mp 5964 5965 6427
intro 6428
dne 6429
mp 5962 1958 6430
intro 6431
gen 6432
mp 5917 5955 6433
intro 6434
dne 6435
intro 6436
imp 201 123
imp 4616 6438
spec 139 208 6126
spec 6439 17 6440
spec 117 1 1958
mp 117 6441 6442
mp 627 6443 1958
mp 1223 6437 6444
intro 6445
intro 6446
gen 6447
mp 5937 5954 6448
mp 5920 5928 6449
intro 6450
intro 6451
intro 6452
gen 6453
gen 6454
gen 6455
gen 6456
mp 1537 5911 6457
intro 6458
+ 1377 5
= 6460 736
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 1489 6465
imp 6466 89
+ 1377 17
= 6468 736
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 1367 6473
imp 6474 89
= 520 5974
imp 6476 89
all 6477
imp 6478 89
* 5974 1
+ 6480 127
= 6481 1017
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6479 6486
imp 6487 89
= 7 5974
imp 6489 89
all 6490
imp 6491 89
+ 6480 5
= 6493 1017
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
imp 6500 907
imp 6488 6501
* 6001 1
+ 6503 17
= 6504 1417
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6005 6509
imp 6510 89
= 7 6001
imp 6512 89
all 6513
imp 6514 89
+ 6503 5
= 6516 1417
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6515 6521
imp 6522 89
imp 6523 119
imp 6511 6524
all 6525
= 1460 1562
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 1459 6531
imp 6532 89
= 611 1562
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 609 6538
imp 6539 89
imp 6540 119
imp 6533 6541
all 6542
all 6543
spec 1479 142 1958
spec 6544 1238 6545
spec 6526 5 6546
spec 6502 1 6547
+ 5979 5
= 1017 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6492 6554
imp 6555 89
imp 6556 6500
* 1412 1
+ 6558 5
= 6559 1417
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 1416 6564
imp 6565 89
imp 1426 6566
all 6567
= 1562 1254
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 1243 6573
imp 6574 89
= 1245 1562
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 1243 6580
imp 6581 89
imp 6575 6582
all 6583
all 6584
spec 1484 142 1958
spec 6585 127 6586
spec 6568 17 6587
spec 6557 5 6588
mp 1376 6589 1958
mp 6475 6548 6590
spec 6557 1 6588
mp 1497 6592 1958
mp 6467 6591 6593
intro 6594
intro 6595
gen 6596
gen 6597
gen 6598
gen 6599
gen 6600
mp 1504 6459 6601
intro 6602
mp 1243 1958 1958
intro 6604
intro 6605
mp 1260 1958 6606
intro 6607
dne 6608
mp 1243 1958 6609
mp 1258 1958 1958
intro 6611
intro 6612
mp 1260 1958 6613
intro 6614
dne 6615
spec 6470 1 1958
* 1335 5
+ 6618 17
= 6619 1
refl 142
law 6621
subst 1645 142 1254 1958 6622
= 6619 42
= 1377 1368
spec 66 1239 1958
spec 6625 1 6626
refl 1245
law 6628
subst 6624 1244 1253 6627 6629
subst 6620 1254 142 6623 6630
mp 1246 6617 6631
intro 6632
mp 6472 1958 6633
intro 6634
gen 6635
mp 1257 6616 6636
intro 6637
dne 6638
mp 1249 6610 6639
intro 6640
intro 6641
gen 6642
gen 6643
gen 6644
gen 6645
mp 1485 6603 6646
intro 6647
imp 877 89
all 6649
+ 872 17
= 873 6651
+ 1 142
= 6653 5740
imp 6654 1710
+ 1 736
= 6656 13
imp 6657 3992
all 6658
spec 46 127 1958
spec 6659 17 6660
spec 6655 872 6661
* 867 17
+ 6663 142
= 6664 1
= 1017 1
* 867 1
+ 6667 127
+ 6663 127
= 6668 6669
imp 1223 907
imp 136 6671
spec 229 5 1958
spec 6672 1 6673
= 250 1789
imp 6675 89
all 6676
imp 6677 89
+ 5438 127
= 6679 1017
+ 6667 142
= 6681 1017
imp 6682 219
imp 6680 6683
imp 6678 6684
= 2575 2193
imp 6686 89
all 6687
imp 6688 89
+ 4712 142
= 6690 1417
* 1789 1
+ 6692 736
= 6693 1417
imp 6694 219
imp 6691 6695
imp 6689 6696
all 6697
= 2580 2244
imp 6699 89
all 6700
imp 6701 89
+ 4739 736
= 6703 1562
* 2193 1
+ 6705 17
= 6706 1562
imp 6707 219
imp 6704 6708
imp 6702 6709
all 6710
all 6711
= 250 2299
imp 6713 89
all 6714
imp 6715 89
* 2244 5
+ 6717 127
= 6718 1595
* 2244 1
+ 6720 17
= 6721 1595
imp 6722 219
imp 6719 6723
imp 6716 6724
all 6725
all 6726
all 6727
= 873 1670
= 876 1670
imp 6730 219
imp 6729 6731
imp 871 6732
all 6733
all 6734
all 6735
all 6736
spec 885 736 1958
spec 6737 142 6738
spec 6728 17 6739
spec 6712 127 6740
spec 6698 1 6741
spec 6685 5 6742
mp 2256 6743 1958
mp 877 6744 1958
mp 874 6745 1958
mp 123 6674 6746
= 6664 1017
= 6668 1017
imp 6749 1223
imp 6748 6750
imp 2579 6751
+ 4712 736
= 6753 1417
+ 6692 142
= 6755 1417
imp 6756 219
imp 6754 6757
imp 2584 6758
all 6759
= 2614 2244
imp 6761 89
all 6762
imp 6763 89
+ 4739 1017
= 6765 1562
imp 6766 6708
imp 6764 6767
all 6768
all 6769
spec 6728 127 6739
spec 6770 17 6771
spec 6760 5 6772
spec 6752 1 6773
mp 871 6774 1958
mp 874 6775 1958
mp 877 6776 1958
mp 219 6747 6777
subst 555 5 1 6778 4137
subst 345 1 5 6779 4099
refl 6651
law 6781
subst 6670 5 1 6780 6782
= 1 6679
refl 876
law 6785
subst 6784 876 736 1958 6786
subst 6666 876 6651 6783 6787
subst 6665 736 6651 6788 1958
mp 6652 6662 6789
mp 3495 1958 6790
intro 6791
gen 6792
mp 6650 1958 6793
intro 6794
dne 6795
mp 37 1958 6796
intro 6797
gen 6798
mp 1463 1958 6799
intro 6800
dne 6801
intro 6802
mp 1471 1958 1958
intro 6804
intro 6805
mp 1473 1958 6806
intro 6807
dne 6808
mp 1471 6803 6809
intro 6810
mp 609 1958 1958
intro 6812
intro 6813
mp 1473 1958 6814
intro 6815
dne 6816
mp 609 6811 6817
intro 6818
mp 1474 6819 1958
intro 6820
mp 1464 1958 1958
intro 6822
intro 6823
mp 1466 1958 6824
intro 6825
dne 6826
mp 1464 6821 6827
intro 6828
mp 1459 1958 1958
intro 6830
intro 6831
mp 1466 1958 6832
intro 6833
dne 6834
mp 1459 6829 6835
intro 6836
mp 1467 6837 1958
intro 6838
intro 6839
gen 6840
gen 6841
gen 6842
gen 6843
mp 1480 6648 6844
intro 6845
+ 5 1253
= 6847 142
spec 6121 1253 1958
* 5 1335
+ 17 6850
= 6851 1
= 25 42
spec 15 5 1958
spec 6853 1253 6854
subst 6852 1254 142 6623 6855
mp 6848 6849 6856
intro 6857
mp 6123 1958 6858
intro 6859
gen 6860
mp 1257 6616 6861
intro 6862
dne 6863
intro 6864
gen 6865
gen 6866
gen 6867
gen 6868
mp 1455 6846 6869
intro 6870
* 6 736
s 6872
* 6873 1
* 5974 17
s 6875
= 6874 6876
imp 6877 89
all 6878
imp 6879 89
imp 838 6880
all 6881
imp 6882 89
all 6883
imp 219 810
imp 281 6885
all 6886
* 6 1017
s 6888
* 6889 1
* 1821 17
s 6891
= 6890 6892
imp 6893 89
all 6894
imp 6895 89
imp 627 6896
all 6897
imp 6898 89
all 6899
imp 6900 89
imp 6887 6901
imp 950 6902
spec 1349 17 1958
spec 6903 5 6904
mp 648 6905 1958
mp 1399 6906 1958
+ 5979 127
= 5 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6479 6913
imp 6914 89
imp 1571 5686
imp 1555 6916
all 6917
all 6918
imp 6919 89
imp 6915 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
s 6618
* 1334 736
+ 6927 17
* 6926 6928
+ 736 6929
= 6930 1369
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 1367 6935
imp 6936 89
* 6001 127
s 6938
* 6000 1417
+ 6940 142
* 6939 6941
+ 1417 6942
= 6943 1419
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 1416 6948
imp 6949 89
imp 1426 6950
imp 1410 6951
all 6952
all 6953
imp 6954 89
imp 6937 6955
imp 6956 89
s 1244
* 1238 142
+ 6959 5
* 6958 6960
+ 142 6961
spec 6923 6962 1958
= 25 1334
imp 6964 89
all 6965
imp 6966 89
imp 136 4995
spec 190 5 1958
spec 6968 1238 6969
= 143 1334
imp 6971 89
all 6972
imp 6973 89
= 128 736
imp 6975 89
all 6976
imp 6977 89
imp 1171 136
imp 6978 6979
= 143 17
imp 6981 89
all 6982
imp 6983 89
imp 123 1508
imp 6984 6985
all 6986
spec 140 5 1958
spec 6987 127 6988
spec 6980 1238 6989
mp 1736 6990 1958
* 51 142
+ 6992 1
= 6993 1334
imp 6994 89
all 6995
imp 6996 89
= 143 6992
imp 6998 89
all 6999
imp 7000 89
* 51 736
= 1167 7002
imp 7003 89
all 7004
imp 7005 89
+ 7002 1
= 7007 5
imp 7008 89
all 7009
imp 7010 89
imp 7011 1171
imp 7006 7012
= 2604 17
imp 7014 89
all 7015
imp 7016 89
imp 123 5477
imp 7017 7018
all 7019
spec 140 127 1958
spec 7020 2066 7021
spec 7013 1238 7022
= 127 2066
imp 3950 1171
spec 125 127 1958
spec 7025 2066 7026
= 1 6992
spec 56 127 1958
refl 2066
law 7030
subst 7028 2066 127 7029 7031
mp 7024 7027 7032
mp 7001 7023 7033
= 143 142
imp 7035 89
all 7036
imp 7037 89
= 255 457
imp 7039 89
all 7040
imp 7041 89
= 255 249
imp 7043 89
all 7044
imp 7045 89
= 7007 872
imp 7047 89
all 7048
imp 7049 89
imp 1171 7050
imp 7046 7051
= 255 867
imp 7053 89
all 7054
imp 7055 89
+ 2010 1
= 7057 5438
imp 7058 89
all 7059
imp 7060 89
imp 123 7061
imp 7056 7062
all 7063
= 7057 163
imp 7065 89
all 7066
imp 7067 89
imp 123 7068
imp 648 7069
all 7070
all 7071
spec 172 51 1958
spec 7072 183 7073
spec 7064 127 7074
spec 7052 127 7075
spec 276 17 1958
mp 7042 7076 7077
spec 107 127 1958
mp 7038 7078 7079
mp 6997 7034 7080
mp 6974 6991 7081
mp 6967 6970 7082
mp 1367 1958 7083
* 1 6960
+ 7085 142
* 7086 1239
+ 7087 5
= 6962 7088
spec 6932 7086 1958
s 1377
* 7091 6928
+ 736 7092
* 1 6928
+ 7094 736
* 7095 1335
+ 7096 17
= 7093 7097
s 6480
* 5973 1017
+ 7100 5
* 7099 7101
+ 1017 7102
* 1 7101
+ 7104 1017
* 7105 5974
+ 7106 5
= 7103 7107
all 7108
s 6503
* 6000 17
+ 7111 5
* 7110 7112
+ 17 7113
* 1 7112
+ 7115 17
* 7116 6001
+ 7117 5
= 7114 7118
all 7119
all 7120
spec 1362 1238 1958
spec 7121 142 7122
spec 7109 5 7123
spec 7098 1 7124
mp 7089 7090 7125
intro 7126
mp 6934 7084 7127
intro 7128
mp 6937 1958 7129
= 6558 6942
imp 7131 89
all 7132
imp 7133 89
* 1631 1
= 7135 5
imp 7136 89
all 7137
imp 7138 89
+ 1562 5
= 7140 4415
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 4414 7145
imp 7146 89
imp 7139 7147
imp 4422 7148
+ 7100 127
* 6876 7150
= 184 3462
imp 7152 89
all 7153
imp 7154 89
+ 3467 17
= 1595 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
* 3462 1
= 7164 5
imp 7165 89
all 7166
imp 7167 89
+ 1595 5
= 7169 7156
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7155 7174
imp 7175 89
imp 7168 7176
imp 7163 7177
all 7178
= 184 1665
imp 7180 89
all 7181
imp 7182 89
+ 1671 17
= 1670 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7183 7189
imp 7190 89
* 1665 1
= 7192 5
imp 7193 89
all 7194
imp 7195 89
+ 1670 5
= 7197 7184
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7183 7202
imp 7203 89
imp 7196 7204
imp 7191 7205
all 7206
all 7207
= 2219 1369
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 1367 7213
imp 7214 89
+ 2219 5
= 7216 1369
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 1367 7221
imp 7222 89
imp 1381 7223
imp 7215 7224
all 7225
all 7226
all 7227
spec 1395 1017 1958
spec 7228 736 7229
spec 7208 5 7230
spec 7179 1 7231
spec 7149 7151 7232
mp 1426 7233 1958
= 6558 6939
imp 7235 89
all 7236
imp 7237 89
* 1789 1417
s 7239
* 7240 142
s 7241
= 7135 7242
imp 7243 89
all 7244
imp 7245 89
* 7242 5
= 7135 7247
imp 7248 89
all 7249
imp 7250 89
imp 7246 7251
= 7164 17
imp 7253 89
all 7254
imp 7255 89
= 7164 69
imp 7257 89
all 7258
imp 7259 89
imp 7256 7260
all 7261
spec 1086 6873 1958
spec 7262 6876 7263
spec 7252 7150 7264
* 6 1417
s 7266
* 7267 1
= 7268 7242
imp 7269 89
all 7270
imp 7271 89
imp 1932 7272
spec 7273 5 1958
mp 1410 7274 1958
mp 7238 7265 7275
mp 7134 7234 7276
intro 7277
intro 7278
gen 7279
gen 7280
mp 6954 7130 7281
intro 7282
mp 6957 6963 7283
intro 7284
mp 6925 1958 7285
intro 7286
gen 7287
mp 6884 6907 7288
intro 7289
dne 7290
intro 7291
intro 7292
intro 7293
gen 7294
gen 7295
gen 7296
gen 7297
mp 1450 6871 7298
intro 7299
mp 1367 1958 1958
intro 7301
intro 7302
mp 1375 1958 7303
intro 7304
dne 7305
mp 1367 1958 7306
mp 1373 1958 1958
intro 7308
intro 7309
mp 1375 1958 7310
intro 7311
dne 7312
+ 1017 17
= 7314 6908
imp 7315 89
all 7316
imp 7317 89
= 6480 17
imp 7319 89
all 7320
+ 1417 127
+ 6006 142
= 7322 7323
imp 7324 89
all 7325
imp 7326 89
* 8 5974
+ 7328 127
= 7314 7329
spec 7325 8 1958
* 18 6001
+ 7332 142
= 5740 7333
* 5 5974
+ 7335 127
refl 1017
law 7337
subst 1680 1017 7336 1958 7338
* 17 6001
+ 7340 142
+ 7341 1
= 7342 7333
* 6001 5
= 1 7344
refl 6480
law 7346
subst 7345 6480 17 1958 7347
subst 643 17 6480 7348 2125
+ 7341 7344
= 7350 1
* 142 736
* 1 7352
* 1 736
* 5 7352
* 5 736
+ 7356 127
+ 7355 7357
+ 5 7358
+ 7354 7359
+ 7353 7360
+ 1 7361
= 1 7333
= 7333 1
+ 7355 7356
+ 5 7365
+ 7354 7366
+ 7353 7367
+ 1 7368
+ 7369 127
* 736 1017
* 5 7371
* 5 1017
* 17 7371
* 17 1017
+ 7374 7375
+ 17 7376
+ 7373 7377
+ 7372 7378
+ 5 7379
+ 7380 142
= 7381 1
+ 7368 127
+ 1 7383
+ 7379 142
+ 5 7385
= 7386 8
= 7385 1
+ 7367 127
+ 7353 7389
+ 7378 142
+ 7372 7391
+ 7372 1
= 7392 7393
= 7391 1
+ 7366 127
+ 7354 7396
+ 7377 142
+ 7373 7398
+ 7373 1
= 7399 7400
= 7398 1
+ 7365 127
+ 5 7403
+ 7376 142
+ 17 7405
= 7406 25
+ 7376 1
+ 7375 1
+ 7374 7409
= 7408 7410
* 1017 1417
* 127 7412
+ 7413 5
+ 7414 1
+ 7413 8
= 7415 7416
all 7417
spec 23 7355 1958
spec 7418 7356 7419
spec 7411 127 7420
refl 7404
law 7422
subst 7407 7403 7358 7421 7423
+ 7377 1
+ 17 7408
= 7425 7426
+ 127 8
= 174 7428
all 7429
spec 23 5 1958
spec 7430 7365 7431
spec 7427 127 7432
subst 7402 7404 7359 7424 7433
refl 7397
law 7435
subst 7401 7396 7359 7434 7436
+ 7378 1
+ 7373 7425
= 7438 7439
* 17 1417
+ 7441 5
+ 7442 1
+ 7441 8
= 7443 7444
all 7445
spec 23 7354 1958
spec 7446 7366 7447
spec 7440 127 7448
subst 7395 7397 7360 7437 7449
refl 7390
law 7451
subst 7394 7389 7360 7450 7452
+ 7379 1
+ 7372 7438
= 7454 7455
* 17 7412
+ 7457 5
+ 7458 1
+ 7457 8
= 7459 7460
all 7461
spec 23 7353 1958
spec 7462 7367 7463
spec 7456 127 7464
subst 7388 7390 7361 7453 7465
refl 7384
law 7467
subst 7387 7383 7361 7466 7468
+ 7380 1
+ 5 7454
= 7470 7471
spec 23 1 1958
spec 22 7368 7473
spec 7472 127 7474
subst 7382 7384 7362 7469 7475
= 7333 6653
= 7332 1
+ 7352 736
+ 51 7479
* 13 7480
+ 5 17
+ 7371 1017
+ 51 7483
* 7482 7484
= 7485 1
+ 7353 7354
+ 1 7487
+ 7488 7366
+ 7372 7373
+ 5 7490
+ 7491 7377
= 7492 1
+ 7487 7366
+ 1 7494
+ 7490 7377
+ 5 7496
= 7497 8
+ 7490 1
+ 7372 7400
= 7499 7500
spec 7462 7354 7463
spec 7501 7366 7502
refl 7495
law 7504
subst 7498 7494 7368 7503 7505
+ 7491 1
+ 5 7499
= 7507 7508
spec 22 7487 7473
spec 7509 7366 7510
subst 7493 7495 7369 7506 7511
* 1 7480
* 5 7480
+ 7513 7514
* 5 7484
* 17 7484
+ 7516 7517
= 7518 1
+ 7488 7514
+ 7491 7517
= 7521 7507
= 7517 1
* 5 51
* 5 7479
+ 7524 7525
* 17 51
* 17 7483
+ 7527 7528
= 7529 1
+ 5 7525
+ 17 7528
= 7532 25
+ 7371 1
* 17 7534
+ 7374 70
= 7535 7536
* 127 8
+ 163 394
= 7538 7539
all 7540
spec 74 5 1958
spec 7541 7352 7542
spec 7537 736 7543
refl 7531
law 7545
subst 7533 7525 7365 7544 7546
+ 1 7528
= 7529 7548
spec 53 5 1958
refl 7526
law 7551
subst 7549 7524 5 7550 7552
subst 7530 7531 7366 7547 7553
* 17 255
+ 7527 70
= 7555 7556
spec 7541 51 7542
spec 7557 7479 7558
subst 7523 7526 7366 7554 7559
refl 7520
law 7561
subst 7522 7514 7366 7560 7562
+ 1 7517
= 7518 7564
= 7516 1
* 1 7479
+ 52 7567
* 5 7483
+ 7524 7569
= 7570 1
+ 1 7567
+ 5 7569
= 7573 8
* 5 7534
+ 7372 59
= 7575 7576
spec 74 1 1958
spec 73 7352 7578
spec 7577 736 7579
refl 7572
law 7581
subst 7574 7567 7487 7580 7582
+ 1 7569
= 7570 7584
spec 53 1 1958
refl 7568
law 7587
subst 7585 52 1 7586 7588
subst 7571 7572 7488 7583 7589
* 5 255
+ 7524 59
= 7591 7592
spec 73 51 7578
spec 7593 7479 7594
subst 7566 7568 7488 7590 7595
refl 7515
law 7597
subst 7565 7513 7488 7596 7598
subst 7519 7520 7489 7563 7599
* 7482 1
+ 59 70
= 7601 7602
spec 80 1 1958
spec 79 5 7604
spec 7603 7480 7605
subst 7486 7515 7489 7600 7606
subst 7486 7489 7369 7512 7607
* 13 5974
* 7482 6001
= 7610 7601
= 6001 1
+ 7479 51
+ 7483 51
= 7614 1
+ 51 736
+ 7352 7616
+ 7371 255
+ 51 7534
= 7618 7619
+ 7412 8
+ 7412 1
+ 5 7622
= 7621 7623
all 7624
spec 34 7352 1958
spec 7625 51 7626
spec 7620 736 7627
+ 736 51
+ 7352 7629
+ 1017 51
+ 7371 7631
= 7632 7534
+ 1 1017
= 2604 7634
spec 15 736 1958
spec 7635 51 7636
refl 7630
law 7638
subst 7633 7629 7616 7637 7639
+ 7483 1
+ 7371 2604
= 7641 7642
+ 7412 5
+ 7644 1
= 7645 7621
all 7646
spec 23 7352 1958
spec 7647 736 7648
spec 7643 51 7649
subst 7615 7630 7617 7640 7650
subst 7615 7617 7480 7628 7651
s 7479
= 1 7614
+ 7479 0
s 7655
+ 7483 0
s 7657
= 7658 208
add0 7479
law 7660
refl 7656
law 7662
subst 7659 7655 7479 7661 7663
addS 7479 0
law 7665
subst 7615 7656 7653 7664 7666
refl 7613
law 7668
subst 7654 7613 7653 7667 7669
= 6001 208
= 6000 1
+ 51 142
* 7673 736
* 7616 1017
= 7675 1
+ 736 7352
spec 7635 7352 7636
+ 7002 7352
* 51 1017
+ 7680 7371
+ 1 7371
= 7681 7682
spec 56 736 1958
refl 7679
law 7685
subst 7683 7002 736 7684 7686
* 7616 1
+ 55 739
= 7688 7689
+ 51 5
* 7691 1
+ 55 59
= 7692 7693
all 7694
spec 80 51 1958
spec 7695 142 7696
spec 7690 736 7697
subst 7676 7679 7677 7687 7698
subst 7676 7677 7479 7678 7699
* 1 1017
= 6000 7701
= 867 1
+ 142 51
= 1167 6656
spec 15 142 1958
spec 7705 51 7706
= 1 7629
= 7629 1
+ 142 0
s 7710
+ 736 0
s 7712
= 7713 208
add0 142
law 7715
refl 7711
law 7717
subst 7714 7710 142 7716 7718
addS 142 0
law 7720
subst 7709 7711 249 7719 7721
refl 7704
law 7723
subst 7708 7704 249 7722 7724
subst 7703 7704 7673 7707 7725
refl 5973
law 7727
subst 7702 249 7673 7726 7728
subst 7672 7674 7479 7700 7729
refl 5974
law 7731
subst 7671 5973 7479 7730 7732
subst 7612 7653 7613 7670 7733
subst 7612 7613 7480 7652 7734
refl 7609
law 7736
subst 7611 5974 7480 7735 7737
= 7332 6006
spec 6853 1 6854
refl 7328
law 7741
subst 7739 8 13 7740 7742
subst 7478 7609 7481 7738 7743
subst 7478 7481 7369 7608 7744
refl 7329
law 7746
subst 7477 7328 7369 7745 7747
subst 7364 7370 7362 7476 7748
subst 7363 7329 7362 7749 7747
+ 7359 7488
+ 7375 142
+ 7374 7752
+ 17 7753
+ 7754 7491
= 7755 1
+ 7354 7358
+ 7353 7757
+ 1 7758
+ 5 7759
+ 7373 7753
+ 7372 7761
+ 5 7762
+ 17 7763
= 7764 1
+ 5 7758
+ 1 7766
+ 17 7762
+ 5 7768
= 7769 8
= 7768 1
+ 5 7757
+ 7353 7772
+ 17 7761
+ 7372 7774
= 7775 7393
+ 17 7400
+ 7373 25
= 7777 7778
+ 5 128
= 7428 7780
all 7781
spec 34 5 1958
spec 7782 7354 7783
spec 7779 7358 7784
refl 7773
law 7786
subst 7776 7772 7360 7785 7787
+ 17 7393
+ 7372 25
= 7789 7790
spec 7782 7353 7783
spec 7791 7757 7792
subst 7771 7773 7361 7788 7793
refl 7767
law 7795
subst 7770 7766 7361 7794 7796
spec 7782 1 7783
spec 32 7758 7798
subst 7765 7767 7362 7797 7799
+ 7358 7488
+ 5 7801
+ 7753 7491
+ 17 7803
= 7804 25
= 7803 1
+ 7354 7357
+ 7353 7807
+ 1 7808
+ 7355 7809
+ 7373 7752
+ 7372 7811
+ 5 7812
+ 7374 7813
= 7814 1
+ 7355 7808
+ 1 7816
+ 7374 7812
+ 5 7818
= 7819 8
= 7818 1
+ 7355 7807
+ 7353 7822
+ 7374 7811
+ 7372 7824
= 7825 7393
+ 7374 7400
+ 7374 1
+ 7373 7828
= 7827 7829
+ 7413 1
+ 5 7831
= 7416 7832
all 7833
spec 34 7355 1958
spec 7834 7354 7835
spec 7830 7357 7836
refl 7823
law 7838
subst 7826 7822 7757 7837 7839
+ 7374 7393
+ 7372 7828
= 7841 7842
spec 7834 7353 7835
spec 7843 7807 7844
subst 7821 7823 7758 7840 7845
refl 7817
law 7847
subst 7820 7816 7758 7846 7848
+ 7374 8
+ 5 7828
= 7850 7851
spec 7834 1 7835
spec 7852 7808 7853
subst 7815 7817 7759 7849 7854
+ 7357 7488
+ 7355 7856
+ 7752 7491
+ 7374 7858
= 7859 7828
= 7858 1
+ 7354 127
+ 7353 7862
+ 1 7863
+ 7356 7864
+ 7373 142
+ 7372 7866
+ 5 7867
+ 7375 7868
= 7869 1
+ 7356 7863
+ 1 7871
+ 7375 7867
+ 5 7873
= 7874 8
= 7873 1
+ 7356 7862
+ 7353 7877
+ 7375 7866
+ 7372 7879
= 7880 7393
+ 7375 7400
+ 7373 7409
= 7882 7883
* 127 1417
+ 7885 8
+ 7885 1
+ 5 7887
= 7886 7888
all 7889
spec 34 7356 1958
spec 7890 7354 7891
spec 7884 127 7892
refl 7878
law 7894
subst 7881 7877 7807 7893 7895
+ 7375 7393
+ 7372 7409
= 7897 7898
spec 7890 7353 7891
spec 7899 7862 7900
subst 7876 7878 7808 7896 7901
refl 7872
law 7903
subst 7875 7871 7808 7902 7904
+ 7375 8
+ 5 7409
= 7906 7907
spec 7890 1 7891
spec 7908 7863 7909
subst 7870 7872 7809 7905 7910
+ 127 7488
+ 7356 7912
+ 142 7491
+ 7375 7914
= 7915 7409
= 7914 1
+ 127 7487
+ 1 7918
+ 142 7490
+ 5 7920
= 7921 8
= 7920 1
+ 127 7354
+ 7353 7924
+ 142 7373
+ 7372 7926
= 7927 7393
= 143 6653
spec 15 127 1958
spec 7929 7354 7930
refl 7925
law 7932
subst 7928 7924 7862 7931 7933
+ 142 7393
+ 7372 143
= 7935 7936
+ 736 8
+ 5 1167
= 7938 7939
all 7940
spec 34 127 1958
spec 7941 7353 7942
spec 7937 7354 7943
subst 7923 7925 7863 7934 7944
refl 7919
law 7946
subst 7922 7918 7863 7945 7947
+ 142 8
+ 5 143
= 7949 7950
spec 7941 1 7942
spec 7951 7487 7952
subst 7917 7919 7864 7948 7953
refl 7913
law 7955
subst 7916 7912 7864 7954 7956
+ 7752 1
+ 7375 143
= 7958 7959
+ 7885 5
+ 7961 1
= 7962 7886
all 7963
spec 23 7356 1958
spec 7964 127 7965
spec 7960 7488 7966
subst 7861 7913 7865 7957 7967
subst 7861 7865 7809 7911 7968
refl 7857
law 7970
subst 7860 7856 7809 7969 7971
+ 7753 1
+ 7374 7958
= 7973 7974
spec 7418 7357 7419
spec 7975 7488 7976
subst 7806 7857 7810 7972 7977
subst 7806 7810 7759 7855 7978
refl 7802
law 7980
subst 7805 7801 7759 7979 7981
+ 7754 1
+ 17 7973
= 7983 7984
spec 7430 7358 7431
spec 7985 7488 7986
subst 7756 7802 7760 7982 7987
subst 7756 7760 7362 7800 7988
+ 7359 6480
+ 7754 7344
= 7991 7983
= 7344 1
* 7480 1
* 7484 5
= 7995 1
* 7479 1
+ 55 7997
* 51 5
* 7483 5
+ 7999 8000
= 8001 1
+ 1 7997
+ 5 8000
= 8004 8
= 8000 1
* 7352 1
+ 8007 739
* 7371 5
* 1017 5
+ 8009 8010
= 8011 1
+ 7353 739
+ 7372 8010
= 8014 7393
* 1017 1
= 8016 7701
spec 66 736 1958
spec 8017 1 8018
refl 8013
law 8020
subst 8015 739 7354 8019 8021
+ 1 8010
= 8011 8023
= 8009 1
* 142 7354
* 736 7373
= 8027 1
* 1 142
* 8029 736
* 7356 1
* 5 739
= 8031 8032
spec 86 1 1958
spec 85 142 8034
spec 8033 736 8035
* 772 736
* 737 1017
= 8038 7701
= 739 7354
spec 66 142 1958
spec 8040 1 8041
refl 8037
law 8043
subst 8039 772 8029 8042 8044
= 1 8038
* 737 1
* 736 59
= 8047 8048
* 8010 1
* 1017 59
= 8050 8051
all 8052
spec 86 142 1958
spec 8053 1 8054
spec 8049 736 8055
subst 8046 8037 8026 8056 8044
subst 8028 8037 8030 8045 8057
subst 8028 8030 7353 8036 8058
* 142 739
* 736 8010
= 8061 739
refl 8060
law 8063
subst 8062 739 7354 8019 8064
* 7371 1
* 736 8016
= 8066 8067
spec 8053 736 8054
spec 8068 1 8069
subst 8025 8060 8026 8065 8070
subst 8025 8026 7353 8059 8071
refl 8008
law 8073
subst 8024 8007 7353 8072 8074
subst 8012 8013 7487 8022 8075
* 7483 1
+ 8066 8016
= 8077 8078
* 7644 1
* 7412 1
+ 8081 59
= 8080 8082
all 8083
spec 80 7352 1958
spec 8084 736 8085
spec 8079 1 8086
subst 8006 8008 7487 8076 8087
refl 8003
law 8089
subst 8005 7997 7487 8088 8090
+ 1 8000
= 8001 8092
spec 56 1 1958
refl 7998
law 8095
subst 8093 55 1 8094 8096
subst 8002 8003 7488 8091 8097
* 7484 1
+ 55 8077
= 8099 8100
spec 7695 7479 7696
spec 8101 1 8102
subst 7996 7998 7488 8098 8103
= 7344 64
subst 8105 5974 7480 7735 7347
subst 7993 7994 7488 8104 8106
refl 7990
law 8108
subst 7992 6480 7488 8107 8109
+ 1 7344
= 7350 8111
= 7341 1
= 7341 6653
= 7340 1
= 7340 70
refl 7335
law 8117
subst 8116 5974 7480 7735 8118
subst 8115 7514 7366 7560 8119
refl 7336
law 8121
subst 8114 7335 7366 8120 8122
subst 8113 7396 7359 7434 8123
+ 7336 6480
refl 8125
law 8126
subst 8112 7336 7359 8124 8127
subst 7351 7990 7751 8110 8128
subst 7351 7751 7362 7989 8129
subst 7351 7362 7329 7750 8130
subst 7343 6480 17 7349 8131
subst 7334 7336 1017 7339 8132
mp 7330 7331 8133
intro 8134
mp 7327 1958 8135
intro 8136
gen 8137
mp 7321 1958 8138
intro 8139
dne 8140
mp 7318 1958 8141
intro 8142
gen 8143
mp 1372 7313 8144
intro 8145
dne 8146
mp 1386 7307 8147
intro 8148
intro 8149
intro 8150
gen 8151
gen 8152
gen 8153
gen 8154
gen 8155
mp 1396 7300 8156
intro 8157
* 1538 892
+ 127 8159
= 8160 1
* 5 127
* 1 8162
* 1 1041
* 127 127
* 17 8165
* 1 8166
+ 17 1041
+ 5 8168
+ 8167 8169
+ 8164 8170
+ 8163 8171
+ 64 8172
* 5 892
+ 8174 127
* 8175 249
+ 8176 17
= 1 8177
= 8177 1
+ 8167 8168
+ 8164 8180
+ 8163 8181
+ 64 8182
+ 8183 5
* 5 17
* 5 1036
* 127 142
* 5 8187
* 127 1164
* 5 8189
+ 127 8187
+ 8190 8191
+ 8188 8192
+ 8186 8193
+ 8185 8194
+ 8195 17
= 8196 1
+ 8182 5
+ 64 8198
+ 8194 17
+ 8185 8200
+ 8185 1
= 8201 8202
= 8200 1
+ 8181 5
+ 8163 8205
+ 8193 17
+ 8186 8207
+ 8186 1
= 8208 8209
= 8207 1
+ 8180 5
+ 8164 8212
+ 8192 17
+ 8188 8214
+ 8188 1
= 8215 8216
= 8214 1
+ 8168 5
+ 8167 8219
+ 8191 17
+ 8190 8221
+ 8190 1
= 8222 8223
= 8221 1
+ 5 1041
+ 17 8226
+ 127 25
+ 17 128
= 8228 8229
all 7951
spec 34 17 1958
spec 8231 5 8232
spec 8230 1041 8233
+ 1041 5
+ 17 8235
+ 8187 17
+ 127 8237
= 8238 128
+ 8187 1
+ 1 8187
= 8240 8241
spec 15 1041 1958
spec 8242 5 8243
refl 8236
law 8245
subst 8239 8235 8226 8244 8246
+ 8191 1
+ 127 8240
= 8248 8249
+ 5545 1
= 8251 7949
all 8252
spec 23 17 1958
spec 8253 1041 8254
spec 8250 5 8255
subst 8225 8236 8227 8247 8256
subst 8225 8227 8169 8234 8257
refl 8220
law 8259
subst 8224 8219 8169 8258 8260
+ 8192 1
+ 8190 8248
= 8262 8263
* 736 736
* 142 8265
* 17 8266
+ 8267 5
+ 8268 1
+ 8267 8
= 8269 8270
all 8271
spec 23 8167 1958
spec 8272 8168 8273
spec 8264 5 8274
subst 8218 8220 8170 8261 8275
refl 8213
law 8277
subst 8217 8212 8170 8276 8278
+ 8193 1
+ 8188 8262
= 8280 8281
* 17 7352
+ 8283 5
+ 8284 1
+ 8283 8
= 8285 8286
all 8287
spec 23 8164 1958
spec 8288 8180 8289
spec 8282 5 8290
subst 8211 8213 8171 8279 8291
refl 8206
law 8293
subst 8210 8205 8171 8292 8294
+ 8194 1
+ 8186 8280
= 8296 8297
* 127 736
* 17 8299
+ 8300 5
+ 8301 1
+ 8300 8
= 8302 8303
all 8304
spec 23 8163 1958
spec 8305 8181 8306
spec 8298 5 8307
subst 8204 8206 8172 8295 8308
refl 8199
law 8310
subst 8203 8198 8172 8309 8311
+ 8195 1
+ 8185 8296
= 8313 8314
+ 8235 1
+ 1041 8
= 8316 8317
all 8318
spec 23 64 1958
spec 8319 8182 8320
spec 8315 5 8321
subst 8197 8199 8173 8312 8322
= 8177 42
= 8176 1
+ 8164 17
+ 64 8326
+ 51 127
* 8327 8328
+ 8188 127
+ 8185 8330
* 8331 7673
= 8332 1
+ 64 8163
+ 8334 8181
+ 8185 8186
+ 8336 1
+ 8185 8209
= 8337 8338
spec 8319 8163 8320
spec 8339 8181 8340
* 64 8328
* 8326 8328
+ 8342 8343
* 8185 7673
* 8330 7673
+ 8345 8346
= 8347 1
+ 8334 8343
+ 8336 8346
= 8350 8337
= 8346 1
+ 8164 8167
+ 8353 8168
+ 8188 8190
+ 8355 1
+ 8188 8223
= 8356 8357
spec 8288 8167 8289
spec 8358 8168 8359
* 8164 8328
* 17 8328
+ 8361 8362
* 8188 7673
* 127 7673
+ 8364 8365
= 8366 1
+ 8353 8362
+ 8355 8365
= 8369 8356
= 8365 1
+ 7527 1041
* 127 51
+ 8373 8187
= 8374 8241
spec 53 17 1958
refl 8372
law 8377
subst 8375 7527 17 8376 8378
* 127 255
+ 8373 394
= 8380 8381
* 142 8
+ 770 772
= 8383 8384
all 8385
spec 74 17 1958
spec 8386 51 8387
spec 8382 127 8388
subst 8371 8372 8168 8379 8389
refl 8368
law 8391
subst 8370 8362 8168 8390 8392
+ 1 8365
= 8366 8394
= 8364 1
* 8164 51
* 8164 127
+ 8397 8398
* 8188 51
* 8188 142
+ 8400 8401
= 8402 1
+ 8164 8398
+ 8188 8401
= 8405 8216
= 8401 1
* 1041 127
* 1 8408
* 8187 142
* 5 8410
= 8411 59
* 8187 1
* 127 772
= 8413 8414
* 770 1
* 142 59
= 8416 8417
all 8418
spec 86 17 1958
spec 8419 127 8420
spec 8415 127 8421
refl 8409
law 8423
subst 8412 8408 8166 8422 8424
* 8188 1
* 5 8413
= 8426 8427
spec 85 1041 8034
spec 8428 127 8429
subst 8407 8409 8167 8425 8430
refl 8404
law 8432
subst 8406 8398 8167 8431 8433
+ 1 8401
= 8402 8435
spec 53 8164 1958
refl 8399
law 8438
subst 8436 8397 8164 8437 8439
subst 8403 8404 8353 8434 8440
* 8188 255
+ 8400 8426
= 8442 8443
* 8283 8
* 8283 5
* 8283 1
+ 8446 8447
= 8445 8448
all 8449
spec 74 8164 1958
spec 8450 51 8451
spec 8444 127 8452
subst 8396 8399 8353 8441 8453
refl 8363
law 8455
subst 8395 8361 8353 8454 8456
subst 8367 8368 8354 8393 8457
* 8330 1
+ 8426 394
= 8459 8460
* 8284 1
+ 8447 59
= 8462 8463
all 8464
spec 80 8164 1958
spec 8465 17 8466
spec 8461 8328 8467
subst 8352 8363 8354 8458 8468
subst 8352 8354 8181 8360 8469
refl 8349
law 8471
subst 8351 8343 8181 8470 8472
+ 1 8346
= 8347 8474
= 8345 1
* 64 51
* 64 127
+ 8477 8478
* 8185 51
* 8185 142
+ 8480 8481
= 8482 1
+ 64 8478
+ 8185 8481
= 8485 8202
* 8185 1
* 5 70
= 8487 8488
spec 85 5 8034
spec 8489 127 8490
refl 8484
law 8492
subst 8486 8478 8163 8491 8493
+ 1 8481
= 8482 8495
spec 53 64 1958
refl 8479
law 8498
subst 8496 8477 64 8497 8499
subst 8483 8484 8334 8494 8500
* 8185 255
+ 8480 8487
= 8502 8503
* 1041 8
* 1041 5
* 1041 1
+ 8506 8507
= 8505 8508
all 8509
spec 74 64 1958
spec 8510 51 8511
spec 8504 127 8512
subst 8476 8479 8334 8501 8513
refl 8344
law 8515
subst 8475 8342 8334 8514 8516
subst 8348 8349 8335 8473 8517
* 8331 1
+ 8487 8459
= 8519 8520
* 8235 1
+ 8507 59
= 8522 8523
all 8524
spec 80 64 1958
spec 8525 8326 8526
spec 8521 8328 8527
subst 8333 8344 8335 8518 8528
subst 8333 8335 8183 8341 8529
* 8327 457
* 8331 249
= 8532 8519
= 249 1
+ 127 51
spec 7929 51 7930
= 1 7704
= 7704 1
+ 127 0
s 8539
= 7711 208
add0 127
law 8542
refl 8540
law 8544
subst 8541 8539 127 8543 8545
addS 127 0
law 8547
subst 8538 8540 457 8546 8548
refl 8535
law 8550
subst 8537 8535 457 8549 8551
subst 8534 8535 8328 8536 8552
refl 8531
law 8554
subst 8533 457 8328 8553 8555
* 1 249
= 8176 8557
= 8175 1
+ 64 8164
+ 8560 17
+ 8185 8188
+ 8562 1
+ 8185 8216
= 8563 8564
spec 8319 8164 8320
spec 8565 17 8566
= 8175 5740
= 8174 1
* 1 8226
* 5 25
+ 8185 59
= 8571 8572
spec 73 5 7578
spec 8573 1041 8574
= 8174 59
= 892 1
= 892 42
= 772 8029
spec 66 127 1958
spec 8579 17 8580
refl 1352
law 8582
subst 8578 839 1041 8581 8583
subst 8577 8235 8226 8244 8584
refl 1355
law 8586
subst 8576 1352 8226 8585 8587
subst 8569 8570 8560 8575 8588
refl 1356
law 8590
subst 8568 1355 8560 8589 8591
subst 8559 8561 8327 8567 8592
refl 1357
law 8594
subst 8558 1356 8327 8593 8595
subst 8325 8531 8329 8556 8596
subst 8325 8329 8183 8530 8597
refl 1358
law 8599
subst 8324 1357 8183 8598 8600
subst 8179 8184 8173 8323 8601
subst 8178 1358 8173 8602 8600
+ 8167 8226
+ 8164 8604
+ 8163 8605
+ 64 8606
+ 17 8607
+ 17 8187
+ 8190 8609
+ 8188 8610
+ 8186 8611
+ 8185 8612
+ 127 8613
= 8614 1
+ 17 8606
+ 64 8616
+ 127 8612
+ 8185 8618
= 8619 8202
= 8618 1
+ 17 8605
+ 8163 8622
+ 127 8611
+ 8186 8624
= 8625 8209
= 8624 1
+ 17 8604
+ 8164 8628
+ 127 8610
+ 8188 8630
= 8631 8216
= 8630 1
+ 8167 8227
+ 127 8609
+ 8190 8635
= 8636 8223
refl 8634
law 8638
subst 8637 8227 8169 8234 8639
+ 127 8223
+ 8190 128
= 8641 8642
spec 8231 8167 8232
spec 8643 8226 8644
subst 8633 8634 8170 8640 8645
refl 8629
law 8647
subst 8632 8628 8170 8646 8648
+ 127 8216
+ 8188 128
= 8650 8651
spec 8231 8164 8232
spec 8652 8604 8653
subst 8627 8629 8171 8649 8654
refl 8623
law 8656
subst 8626 8622 8171 8655 8657
+ 127 8209
+ 8186 128
= 8659 8660
spec 8231 8163 8232
spec 8661 8605 8662
subst 8621 8623 8172 8658 8663
refl 8617
law 8665
subst 8620 8616 8172 8664 8666
+ 127 8202
+ 8185 128
= 8668 8669
spec 8231 64 8232
spec 8670 8606 8671
subst 8615 8617 8173 8667 8672
= 8160 128
= 8159 1
* 1 127
+ 1 8676
+ 51 8677
* 8678 8226
* 5 142
+ 5 8680
+ 51 8681
* 8682 8609
= 8683 1
+ 8163 8353
+ 64 8685
+ 8226 8686
+ 8186 8355
+ 8185 8688
+ 8609 8689
= 8690 1
+ 8167 1041
+ 8164 8692
+ 8163 8693
+ 64 8694
+ 5 8695
+ 8190 8187
+ 8188 8697
+ 8186 8698
+ 8185 8699
+ 17 8700
= 8701 1
+ 5 8694
+ 64 8703
+ 17 8699
+ 8185 8705
= 8706 8202
= 8705 1
+ 5 8693
+ 8163 8709
+ 17 8698
+ 8186 8711
= 8712 8209
= 8711 1
+ 5 8692
+ 8164 8715
+ 17 8697
+ 8188 8717
= 8718 8216
+ 17 8223
+ 8190 25
= 8720 8721
spec 7782 8167 7783
spec 8722 1041 8723
refl 8716
law 8725
subst 8719 8715 8604 8724 8726
+ 17 8216
+ 8188 25
= 8728 8729
spec 7782 8164 7783
spec 8730 8692 8731
subst 8714 8716 8605 8727 8732
refl 8710
law 8734
subst 8713 8709 8605 8733 8735
+ 17 8209
+ 8186 25
= 8737 8738
spec 7782 8163 7783
spec 8739 8693 8740
subst 8708 8710 8606 8736 8741
refl 8704
law 8743
subst 8707 8703 8606 8742 8744
+ 17 8202
+ 8185 25
= 8746 8747
spec 7782 64 7783
spec 8748 8694 8749
subst 8702 8704 8607 8745 8750
+ 1041 8686
+ 5 8752
+ 8187 8689
+ 17 8754
= 8755 25
= 8754 1
+ 1041 8685
+ 64 8758
+ 8187 8688
+ 8185 8760
= 8761 8202
= 8760 1
+ 1041 8353
+ 8163 8764
+ 8187 8355
+ 8186 8766
= 8767 8209
= 8766 1
+ 1041 8167
+ 8164 8770
+ 8187 8190
+ 8188 8772
= 8773 8216
spec 8242 8167 8243
refl 8771
law 8776
subst 8774 8770 8692 8775 8777
+ 8187 8216
+ 8188 8240
= 8779 8780
+ 7352 8
+ 7352 1
+ 5 8783
= 8782 8784
all 8785
spec 34 1041 1958
spec 8786 8164 8787
spec 8781 8167 8788
subst 8769 8771 8693 8778 8789
refl 8765
law 8791
subst 8768 8764 8693 8790 8792
+ 8187 8209
+ 8186 8240
= 8794 8795
spec 8786 8163 8787
spec 8796 8353 8797
subst 8763 8765 8694 8793 8798
refl 8759
law 8800
subst 8762 8758 8694 8799 8801
+ 8187 8202
+ 8185 8240
= 8803 8804
spec 8786 64 8787
spec 8805 8685 8806
subst 8757 8759 8695 8802 8807
refl 8753
law 8809
subst 8756 8752 8695 8808 8810
+ 8609 1
+ 17 8240
= 8812 8813
spec 7430 1041 7431
spec 8814 8686 8815
subst 8691 8753 8696 8811 8816
subst 8691 8696 8607 8751 8817
* 51 8226
* 8677 8226
+ 8819 8820
* 51 8609
* 8681 8609
+ 8822 8823
= 8824 1
+ 8226 8820
+ 8609 8823
= 8827 8812
= 8823 1
+ 8163 8167
+ 8560 8830
+ 8186 8190
+ 8562 8832
= 8833 1
+ 8164 8830
+ 64 8835
+ 8188 8832
+ 8185 8837
= 8838 8202
+ 8188 8209
+ 8186 8216
= 8840 8841
+ 8283 1
+ 5 8843
= 8286 8844
all 8845
spec 34 8164 1958
spec 8846 8163 8847
spec 8842 8167 8848
refl 8836
law 8850
subst 8839 8835 8685 8849 8851
spec 8565 8830 8566
subst 8834 8836 8686 8852 8853
* 8676 8226
+ 8570 8855
* 5 8609
* 8680 8609
+ 8857 8858
= 8859 1
+ 8560 8855
+ 8562 8858
= 8862 8563
= 8858 1
* 8676 5
* 8676 1041
+ 8865 8866
* 8680 17
* 8680 8187
+ 8868 8869
= 8870 1
+ 8163 8866
+ 8186 8869
= 8873 8209
= 8869 1
* 127 1041
* 1 8876
* 142 8187
* 5 8878
= 8879 59
= 8878 1
* 839 127
* 891 142
= 8883 8029
refl 8882
law 8885
subst 8884 839 1041 8581 8886
= 1 8883
* 891 1
* 142 394
= 8889 8890
all 8049
spec 86 127 1958
spec 8892 17 8893
spec 8891 127 8894
subst 8888 8882 8876 8895 8886
subst 8881 8882 8408 8887 8896
subst 8881 8408 8166 8422 8897
refl 8877
law 8899
subst 8880 8876 8166 8898 8900
* 8680 1
* 5 772
= 8902 8903
spec 85 127 8034
spec 8904 1041 8905
subst 8875 8877 8167 8901 8906
refl 8872
law 8908
subst 8874 8866 8167 8907 8909
+ 1 8869
= 8870 8911
= 8868 1
* 1 163
* 5 161
= 8915 59
spec 8579 5 8580
refl 8914
law 8918
subst 8916 163 8162 8917 8919
spec 8904 5 8905
subst 8913 8914 8163 8920 8921
refl 8867
law 8923
subst 8912 8865 8163 8922 8924
subst 8871 8872 8830 8910 8925
* 8680 25
+ 8868 8902
= 8927 8928
* 1031 8
* 1031 5
* 1031 1
+ 8931 8932
= 8930 8933
all 8934
spec 74 8676 1958
spec 8935 5 8936
spec 8929 1041 8937
subst 8864 8867 8830 8926 8938
refl 8861
law 8940
subst 8863 8855 8830 8939 8941
+ 1 8858
= 8859 8943
refl 8856
law 8945
subst 8944 8570 8560 8575 8946
subst 8860 8861 8831 8942 8947
* 8681 1
+ 59 8902
= 8949 8950
spec 79 8676 7604
spec 8951 8226 8952
subst 8829 8856 8831 8948 8953
subst 8829 8831 8686 8854 8954
refl 8826
law 8956
subst 8828 8820 8686 8955 8957
+ 1 8823
= 8824 8959
= 8822 1
* 51 1041
+ 7999 8962
* 51 8187
+ 2010 8964
= 8965 1
+ 5 8962
+ 17 8964
= 8968 25
spec 56 1041 1958
refl 8967
law 8971
subst 8969 8962 1041 8970 8972
+ 1 8964
= 8965 8974
spec 56 5 1958
refl 8963
law 8977
subst 8975 7999 5 8976 8978
subst 8966 8967 8226 8973 8979
* 51 25
+ 2010 55
= 8981 8982
* 51 8
+ 7999 55
= 8984 8985
all 8986
spec 74 51 1958
spec 8987 5 8988
spec 8983 1041 8989
subst 8961 8963 8226 8980 8990
refl 8821
law 8992
subst 8960 8819 8226 8991 8993
subst 8825 8826 8687 8958 8994
* 8682 1
+ 55 8949
= 8996 8997
spec 7695 8677 7696
spec 8998 8226 8999
subst 8684 8821 8687 8995 9000
subst 8684 8687 8607 8818 9001
* 8678 1352
* 8682 892
= 9004 8996
refl 9003
law 9006
subst 9005 1352 8226 8585 9007
* 1 892
= 8159 9009
= 1538 1
+ 8677 51
+ 8681 51
= 9013 1
+ 51 8676
+ 1 9015
+ 5 255
+ 51 8
= 9017 9018
spec 34 1 1958
spec 33 51 9020
spec 9019 8676 9021
+ 8676 51
+ 1 9023
+ 8680 51
+ 5 9025
= 9026 8
+ 8680 1
+ 1 8680
= 9028 9029
spec 15 8676 1958
spec 9030 51 9031
refl 9024
law 9033
subst 9027 9023 9015 9032 9034
+ 8681 1
+ 5 9028
= 9036 9037
spec 22 8676 7473
spec 9038 51 9039
subst 9014 9024 9016 9035 9040
subst 9014 9016 8678 9022 9041
s 8677
= 1 9013
+ 8677 0
s 9045
+ 8681 0
s 9047
= 9048 208
add0 8677
law 9050
refl 9046
law 9052
subst 9049 9045 8677 9051 9053
addS 8677 0
law 9055
subst 9014 9046 9043 9054 9056
refl 9012
law 9058
subst 9044 9012 9043 9057 9059
= 1538 208
= 872 1
* 8328 1
* 7673 5
= 9064 1
+ 55 394
+ 7999 770
= 9067 1
+ 1 394
+ 5 770
= 9070 8
spec 8579 1 8580
refl 9069
law 9073
subst 9071 394 8676 9072 9074
+ 1 770
= 9067 9076
refl 9066
law 9078
subst 9077 55 1 8094 9079
subst 9068 9069 8677 9075 9080
* 7673 1
+ 55 772
= 9082 9083
spec 7695 127 7696
spec 9084 1 9085
subst 9065 9066 8677 9081 9086
= 872 64
refl 610
law 9089
subst 9088 457 8328 8553 9090
subst 9062 9063 8677 9087 9091
refl 1351
law 9093
subst 9061 610 8677 9092 9094
subst 9011 9043 9012 9060 9095
subst 9011 9012 8678 9042 9096
refl 1353
law 9098
subst 9010 1351 8678 9097 9099
subst 8675 9003 8679 9008 9100
subst 8675 8679 8607 9002 9101
refl 1354
law 9103
subst 8674 1353 8607 9102 9104
subst 8161 8608 8173 8673 9105
subst 8161 8173 1358 8603 9106
gen 9107
gen 9108
gen 9109
gen 9110
mp 1363 8158 9111
intro 9112
imp 627 6880
all 9114
imp 9115 89
all 9116
imp 9117 89
imp 219 9118
all 9119
spec 9119 1 1958
spec 107 1 1958
mp 107 9121 9122
intro 9123
imp 609 6880
all 9125
imp 9126 89
all 9127
imp 9128 89
imp 381 9129
imp 9119 9130
all 9131
imp 1995 1341
all 9133
imp 9134 89
all 9135
imp 9136 89
imp 112 9137
ind 9119
* 6 127
s 9140
* 9141 1
* 1239 0
s 9143
= 9142 9144
imp 9145 89
all 9146
imp 9147 89
imp 1995 9148
all 9149
spec 9135 0 1958
mp 1995 2061 1958
mp 112 9152 2111
mp 195 2045 9153
intro 9154
dne 9155
intro 9156
gen 9157
mp 9150 9151 9158
intro 9159
intro 9160
mp 9138 9139 9161
spec 6439 5 6440
mp 117 9163 6442
mp 381 9164 1958
mp 219 1958 9165
* 6001 17
s 9167
= 6890 9168
imp 9169 89
all 9170
imp 9171 89
imp 1784 9172
all 9173
imp 9174 89
all 9175
imp 9176 89
* 1299 5
= 9178 7099
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
= 128 127
imp 9185 89
all 9186
imp 9187 89
* 1412 5
= 9189 7110
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 838 9196
imp 7038 9197
imp 5999 9198
imp 2065 9199
imp 5627 6049
imp 281 9201
all 9202
* 1557 5
s 7135
= 9204 9205
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 381 9212
imp 6123 9213
imp 9203 9214
imp 6045 9215
all 9216
= 255 1417
imp 9218 89
all 9219
imp 9220 89
= 59 1562
imp 9222 89
all 9223
imp 9224 89
imp 1291 9225
imp 281 9226
all 9227
* 1590 5
* 2452 1
s 9230
= 9229 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 381 9238
imp 984 9239
imp 9228 9240
imp 9221 9241
all 9242
all 9243
spec 1315 127 1958
spec 9244 17 9245
spec 9217 17 9246
spec 9200 5 9247
mp 950 9248 1958
mp 1294 9249 1958
spec 107 17 1958
mp 9188 9250 9251
mp 1612 9252 1958
* 7240 17
s 9254
= 7268 9255
imp 9256 89
all 9257
imp 9258 89
imp 3325 9259
all 9260
imp 9261 89
all 9262
imp 9263 89
* 6242 1
* 6270 17
s 9266
= 9265 9267
imp 9268 89
all 9269
imp 9270 89
imp 1908 9271
all 9272
imp 9273 89
all 9274
imp 9275 89
* 142 9255
+ 9277 17
* 7240 9278
s 9279
= 7268 9280
imp 9281 89
all 9282
imp 9283 89
imp 3325 9284
all 9285
* 17 7099
+ 9287 1
spec 9274 9288 1958
* 1590 1
= 9290 5
imp 9291 89
all 9292
imp 9293 89
s 7344
* 6939 9295
* 127 9295
+ 9297 5
* 6001 9298
s 9299
= 1 9280
* 7240 1
s 9302
* 142 9303
+ 9304 1
* 7240 9305
s 9306
* 7242 9303
= 9307 9308
* 6270 1
s 9310
* 5 9311
+ 9312 1
* 6270 9313
s 9314
* 6270 5
s 9316
* 9317 9311
= 9315 9318
all 9319
spec 1326 6001 1958
spec 9320 127 9321
spec 9309 5 9322
refl 9300
law 9324
subst 9301 9300 9296 9323 9325
* 7242 9255
= 7268 9327
imp 9328 89
all 9329
imp 9330 89
* 6270 736
s 9332
= 9290 9333
imp 9334 89
all 9335
imp 9336 89
* 9333 5
= 9290 9338
imp 9339 89
all 9340
imp 9341 89
imp 9337 9342
= 7192 17
imp 9344 89
all 9345
imp 9346 89
= 7192 69
imp 9348 89
all 9349
imp 9350 89
imp 9347 9351
all 9352
* 208 1017
s 9354
spec 1086 9355 1958
spec 9353 6939 9356
spec 9343 9295 9357
= 9265 9333
imp 9359 89
all 9360
imp 9361 89
imp 1932 9362
spec 9363 1 1958
spec 225 1 1958
spec 224 142 9365
mp 3325 3327 1958
mp 3198 9366 9367
mp 1837 9368 1958
mp 900 9364 9369
mp 7272 9358 9370
mp 9331 1958 9371
intro 9372
* 6270 127
s 9374
* 9333 9375
= 9265 9376
imp 9377 89
all 9378
imp 9379 89
subst 345 1 142 1958 4099
* 1789 1562
s 9382
* 9383 1
= 9384 5
imp 9385 89
all 9386
imp 9387 89
* 9295 6939
= 1 9327
* 7242 1
* 1 7242
= 9391 9392
spec 66 6939 1958
spec 9393 9295 9394
refl 9296
law 9396
subst 9390 9296 9389 9395 9397
* 5313 1
= 9399 9255
imp 9400 89
all 9401
imp 9402 89
= 9384 9375
imp 9404 89
all 9405
imp 9406 89
* 9375 5
= 9384 9408
imp 9409 89
all 9410
imp 9411 89
imp 9407 9412
* 2193 1595
s 9414
* 9415 1
= 9416 17
imp 9417 89
all 9418
imp 9419 89
= 9416 69
imp 9421 89
all 9422
imp 9423 89
imp 9420 9424
all 9425
spec 1086 5284 1958
spec 9426 9295 9427
spec 9413 6939 9428
* 5284 17
= 9430 9295
spec 9401 17 1958
mp 9431 9432 1958
intro 9433
mp 9403 9429 9434
subst 9388 9389 9296 9398 9435
subst 9380 142 1 9381 9436
mp 9331 1958 9437
intro 9438
mp 1837 9373 9439
intro 9440
dne 9441
subst 9294 9296 9300 9326 9442
intro 9443
gen 9444
mp 9286 9289 9445
intro 9446
mp 9276 1958 9447
intro 9448
gen 9449
mp 9181 1958 9450
intro 9451
dne 9452
mp 9264 1958 9453
intro 9454
gen 9455
mp 9184 9253 9456
intro 9457
dne 9458
mp 9177 1958 9459
intro 9460
gen 9461
mp 9117 9166 9462
intro 9463
dne 9464
intro 9465
intro 9466
gen 9467
mp 9132 9162 9468
mp 9120 9124 9469
intro 9470
intro 9471
gen 9472
gen 9473
mp 1350 9113 9474
intro 9475
s 163
* 17 9477
+ 9478 5
* 127 9479
s 9480
= 9481 1
* 5 510
* 1 9483
* 1 17
+ 9485 8185
+ 9484 9486
+ 51 9487
s 839
* 9489 9477
= 1 9490
= 9490 1
+ 51 8185
+ 51 9485
* 9493 9494
+ 51 1041
+ 51 8162
* 9496 9497
= 9498 1
+ 9484 8185
+ 9494 9500
* 5 8166
+ 9502 1041
+ 9497 9503
= 9504 1
+ 9485 9500
+ 51 9506
+ 8162 9503
+ 51 9508
= 9509 255
+ 9502 1
+ 8162 9511
+ 8162 1
+ 9502 9513
= 9512 9514
+ 1036 8
+ 1036 1
+ 5 9517
= 9516 9518
all 9519
spec 34 9485 1958
spec 9520 9484 9521
spec 9515 8185 9522
refl 9507
law 9524
subst 9510 9506 9487 9523 9525
+ 9497 1
+ 51 9513
= 9527 9528
+ 7691 1
= 9530 9018
all 9531
spec 23 51 1958
spec 9532 9485 9533
spec 9529 9500 9534
subst 9505 9507 9488 9526 9535
* 51 9494
* 8185 9494
+ 9537 9538
* 51 9497
* 1041 9497
+ 9540 9541
= 9542 1
+ 9494 9538
+ 9497 9541
= 9545 9527
= 9541 1
+ 8185 9484
+ 1041 1
+ 1 1041
= 9549 9550
spec 15 8185 1958
spec 9551 9484 9552
* 8185 9485
+ 8480 9554
* 1041 51
* 1041 8162
+ 9556 9557
= 9558 1
+ 8185 9554
+ 1041 9557
= 9561 9549
= 9557 1
* 1 510
* 5 9564
* 5 8165
* 17 9566
= 9567 1
* 64 510
spec 8489 510 8490
* 59 510
* 69 8165
* 1 8165
= 9572 9573
= 70 9485
spec 66 5 1958
spec 9575 1 9576
refl 9571
law 9578
subst 9574 59 64 9577 9579
= 1 9572
* 163 1
* 127 59
= 9582 9583
all 9584
spec 86 5 1958
spec 9585 1 9586
spec 84 510 9587
subst 9581 9571 9565 9588 9579
subst 9568 9571 9569 9580 9589
subst 9568 9569 9484 9570 9590
* 17 9485
* 5 9592
* 127 8162
* 17 9594
= 9595 70
= 9594 1
* 9485 17
* 8162 1
* 5 394
= 9599 9600
spec 85 17 8034
spec 9601 17 9602
* 70 17
* 163 127
= 9605 8676
= 394 8676
spec 66 17 1958
spec 9607 1 9608
refl 9604
law 9610
subst 9606 70 9485 9609 9611
= 1 9605
spec 8419 1 8420
spec 9584 17 9614
subst 9613 9604 9592 9615 9611
subst 9597 9604 9598 9612 9616
subst 9597 9598 9564 9603 9617
refl 9593
law 9619
subst 9596 9592 9564 9618 9620
* 17 394
= 8507 9622
spec 9585 17 9586
spec 9623 9485 9624
subst 9563 9593 9565 9621 9625
subst 9563 9565 9484 9591 9626
refl 9560
law 9628
subst 9562 9554 9484 9627 9629
+ 1 9557
= 9558 9631
spec 53 8185 1958
refl 9555
law 9634
subst 9632 8480 8185 9633 9635
subst 9559 9560 9548 9630 9636
* 1041 255
+ 9556 8507
= 9638 9639
* 8187 8
* 8187 5
+ 9642 8413
= 9641 9643
all 9644
spec 74 8185 1958
spec 9645 51 9646
spec 9640 9485 9647
subst 9547 9555 9548 9637 9648
subst 9547 9548 9500 9553 9649
refl 9544
law 9651
subst 9546 9538 9500 9650 9652
+ 1 9541
= 9542 9654
= 9540 1
* 51 9485
+ 414 9657
* 51 8162
+ 414 9659
= 9660 1
+ 51 9657
+ 51 9659
= 9663 255
spec 56 9485 1958
refl 9662
law 9666
subst 9664 9657 9485 9665 9667
+ 1 9659
= 9660 9669
spec 56 51 1958
refl 9658
law 9672
subst 9670 414 51 9671 9673
subst 9661 9662 9494 9668 9674
* 51 255
+ 414 55
= 9676 9677
spec 8987 51 8988
spec 9678 9485 9679
subst 9656 9658 9494 9675 9680
refl 9539
law 9682
subst 9655 9537 9494 9681 9683
subst 9543 9544 9501 9653 9684
* 9496 1
+ 55 8507
= 9686 9687
spec 7695 8185 7696
spec 9688 9494 9689
subst 9499 9539 9501 9685 9690
subst 9499 9501 9488 9536 9691
* 9493 1317
* 9496 9477
= 9694 9686
= 9477 1
+ 9485 51
+ 1 8162
= 9513 9698
spec 15 9485 1958
spec 9699 51 9700
s 9485
+ 8162 51
= 1 9703
= 9703 1
+ 9485 0
s 9706
+ 8162 0
s 9708
= 9709 208
add0 9485
law 9711
refl 9707
law 9713
subst 9710 9706 9485 9712 9714
addS 9485 0
law 9716
subst 9705 9707 9702 9715 9717
refl 9697
law 9719
subst 9704 9697 9702 9718 9720
= 9477 208
refl 1317
law 9723
subst 9722 70 9485 9609 9724
subst 9696 9702 9697 9721 9725
subst 9696 9697 9494 9701 9726
refl 9693
law 9728
subst 9695 1317 9494 9727 9729
* 1 9477
= 9490 9731
= 9489 1
+ 8185 51
spec 9551 51 9552
s 8185
+ 1041 51
= 1 9737
= 9737 1
+ 8185 0
s 9740
+ 1041 0
s 9742
= 9743 208
add0 8185
law 9745
refl 9741
law 9747
subst 9744 9740 8185 9746 9748
addS 8185 0
law 9750
subst 9739 9741 9736 9749 9751
refl 9734
law 9753
subst 9738 9734 9736 9752 9754
= 9489 208
spec 9607 5 9608
refl 1322
law 9758
subst 9756 69 8185 9757 9759
subst 9733 9736 9734 9755 9760
subst 9733 9734 9493 9735 9761
refl 1323
law 9763
subst 9732 1322 9493 9762 9764
subst 9492 9693 9495 9730 9765
subst 9492 9495 9488 9692 9766
subst 9491 1323 9488 9767 9764
+ 9487 51
+ 8162 1041
+ 9502 9770
+ 9771 51
= 9772 1
+ 51 9486
+ 9484 9774
+ 9502 255
+ 51 9511
= 9776 9777
* 17 8189
+ 9779 8
+ 9779 1
+ 5 9781
= 9780 9782
all 9783
spec 34 9484 1958
spec 9784 51 9785
spec 9778 9486 9786
+ 9486 51
+ 9484 9788
+ 9770 51
+ 9502 9790
= 9791 9511
= 9790 1
+ 9485 9493
+ 8162 255
= 9795 9528
spec 9520 51 9521
spec 9796 8185 9797
+ 9485 9734
+ 8162 9737
= 9800 9513
refl 9799
law 9802
subst 9801 9734 9493 9735 9803
+ 9770 1
+ 8162 9549
= 9805 9806
+ 1036 5
+ 9808 1
= 9809 9516
all 9810
spec 23 9485 1958
spec 9811 8185 9812
spec 9807 51 9813
subst 9793 9799 9794 9804 9814
subst 9793 9794 9774 9798 9815
refl 9789
law 9817
subst 9792 9788 9774 9816 9818
+ 9771 1
+ 9502 9805
= 9820 9821
+ 9779 5
+ 9823 1
= 9824 9780
all 9825
spec 23 9484 1958
spec 9826 9486 9827
spec 9822 51 9828
subst 9773 9789 9775 9819 9829
subst 9773 9775 9488 9787 9830
s 9487
= 1 9772
+ 9487 0
s 9834
+ 9771 0
s 9836
= 9837 208
add0 9487
law 9839
refl 9835
law 9841
subst 9838 9834 9487 9840 9842
addS 9487 0
law 9844
subst 9773 9835 9832 9843 9845
refl 9769
law 9847
subst 9833 9769 9832 9846 9848
= 9481 208
= 9480 1
* 1 8185
+ 9852 5
+ 1 9853
* 17 9854
* 5 1041
+ 9856 17
+ 5 9857
* 127 9858
= 9859 1
* 17 9853
+ 70 9861
* 127 9857
+ 163 9863
= 9864 1
+ 9485 9861
+ 8162 9863
= 9867 9513
= 9863 1
* 17 9852
+ 9870 69
* 127 9856
+ 9872 839
= 9873 1
+ 9484 69
+ 9502 839
= 9876 9511
refl 9875
law 9878
subst 9877 69 8185 9757 9879
+ 1 839
= 9873 9881
= 9872 1
* 17 8185
* 1 9884
* 5 8876
= 9886 59
= 8876 1
* 8185 17
spec 9623 17 9624
* 69 17
= 8882 8676
refl 9891
law 9893
subst 9892 69 8185 9757 9894
= 1 8882
* 127 70
= 994 9897
spec 8419 5 8420
spec 9898 17 9899
subst 9896 9891 9884 9900 9894
subst 9888 9891 9889 9895 9901
subst 9888 9889 9483 9890 9902
refl 9885
law 9904
subst 9887 9884 9483 9903 9905
* 9485 8185
spec 9601 8185 9602
* 70 8185
* 163 1041
= 9910 8164
refl 9909
law 9912
subst 9911 70 9485 9609 9913
= 1 9910
spec 9584 8185 9614
subst 9915 9909 9870 9916 9913
subst 9883 9909 9907 9914 9917
subst 9883 9907 9885 9908 9918
subst 9883 9885 9484 9906 9919
refl 9871
law 9921
subst 9882 9870 9484 9920 9922
subst 9874 9875 9500 9880 9923
+ 9856 1
* 127 9925
+ 9872 394
= 9926 9927
spec 8386 9852 8387
spec 9928 5 9929
subst 9869 9871 9500 9924 9930
refl 9866
law 9932
subst 9868 9861 9500 9931 9933
+ 1 9863
= 9864 9935
refl 9862
law 9937
subst 9936 70 9485 9609 9938
subst 9865 9866 9506 9934 9939
spec 8386 1 8387
spec 7540 9853 9941
subst 9860 9862 9506 9940 9942
subst 9860 9506 9487 9523 9943
= 9480 394
= 9479 1
+ 9853 1
+ 9857 5
= 9948 1
+ 9852 13
+ 9856 8
+ 5 9925
= 9951 9952
* 17 8187
+ 9954 8
+ 9954 1
+ 5 9956
= 9955 9957
all 9958
spec 34 9852 1958
spec 9959 1 9960
spec 9953 5 9961
+ 9852 8
+ 9856 18
= 9964 9925
refl 9963
law 9966
subst 9965 8 13 7740 9967
+ 9857 1
+ 9856 25
= 9969 9970
+ 9954 5
+ 9972 1
= 9973 9955
all 9974
spec 23 9852 1958
spec 9975 5 9976
spec 9971 1 9977
subst 9949 9963 9950 9968 9978
subst 9949 9950 9854 9962 9979
= 9479 13
= 9478 1
* 5 9494
* 17 9497
= 9984 1
+ 5 9852
spec 6853 9852 6854
* 5 9485
+ 7524 9988
* 17 8162
+ 7527 9990
= 9991 1
+ 5 9988
+ 17 9990
= 9994 25
= 9990 1
* 64 17
spec 8489 17 8490
* 59 17
* 69 127
= 10000 8676
refl 9999
law 10002
subst 10001 59 64 9577 10003
= 1 10000
spec 84 17 9587
subst 10005 9999 9988 10006 10003
subst 9996 9999 9997 10004 10007
subst 9996 9997 9852 9998 10008
refl 9993
law 10010
subst 9995 9988 9852 10009 10011
+ 1 9990
= 9991 10013
refl 9989
law 10015
subst 10014 7524 5 7550 10016
subst 9992 9993 9986 10012 10017
spec 7557 9485 7558
subst 9985 9989 9986 10018 10019
subst 9985 9986 9853 9987 10020
= 9478 70
refl 1318
law 10023
subst 10022 1317 9494 9727 10024
subst 9982 9983 9853 10021 10025
refl 1319
law 10027
subst 9981 1318 9853 10026 10028
subst 9946 9947 9854 9980 10029
refl 1320
law 10031
subst 9945 1319 9854 10030 10032
subst 9851 9855 9487 9944 10033
refl 1321
law 10035
subst 9850 1320 9487 10034 10036
subst 9482 9832 9769 9849 10037
subst 9482 9769 9488 9831 10038
subst 9482 9488 1323 9768 10039
gen 10040
gen 10041
gen 10042
mp 1327 9476 10043
intro 10044
* 1821 5
* 5284 1
s 10047
= 10046 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
= 58 736
imp 10056 89
all 10057
spec 5998 208 1958
spec 276 1 1958
mp 276 10059 10060
imp 1508 201
imp 954 10062
spec 2058 17 2059
spec 10063 127 10064
+ 208 5
= 10066 17
spec 625 5 1958
+ 6 17
= 10069 1
+ 51 13
+ 183 5
= 1 10072
= 10072 1
+ 51 17
+ 10075 5
= 10076 1
+ 51 18
= 10078 255
refl 9018
law 10080
subst 10079 8 13 7740 10081
+ 10075 1
+ 51 25
= 10083 10084
spec 9532 5 9533
spec 10085 1 10086
subst 10077 9018 10071 10082 10087
= 10072 13
= 183 1
+ 5 51
spec 6853 51 6854
+ 17 51
= 1 10093
= 10093 1
+ 5 0
s 10096
+ 17 0
s 10098
= 10099 208
add0 5
law 10101
refl 10097
law 10103
subst 10100 10096 5 10102 10104
addS 5 0
law 10106
subst 10095 10097 6 10105 10107
refl 10091
law 10109
subst 10094 10091 6 10108 10110
subst 10090 10091 7691 10092 10111
refl 7
law 10113
subst 10089 6 7691 10112 10114
subst 10074 9530 10071 10088 10115
subst 10073 7 10071 10116 10114
+ 255 5
spec 9532 1 9533
spec 9531 5 10119
= 10069 42
= 6 1
+ 1 51
spec 15 1 1958
spec 14 51 10124
= 1 10091
= 10091 1
+ 1 0
s 10128
= 10097 208
add0 1
law 10131
refl 10129
law 10133
subst 10130 10128 1 10132 10134
addS 1 0
law 10136
subst 10127 10129 208 10135 10137
refl 10123
law 10139
subst 10126 10123 208 10138 10140
subst 10122 10123 255 10125 10141
refl 10066
law 10143
subst 10121 208 255 10142 10144
subst 10070 10118 10071 10120 10145
subst 10070 10071 7 10117 10146
subst 10070 7 17 1958 10147
mp 10067 10068 10148
intro 10149
mp 627 10065 10150
mp 1732 10151 1958
mp 838 10061 10152
* 6145 5
s 9399
= 10154 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
* 1821 1
* 1820 1820
* 1820 10164
s 10165
= 10163 10166
imp 10167 89
all 10168
= 255 1820
imp 10170 89
all 10171
imp 10172 89
spec 1279 1295 1958
= 255 872
imp 10175 89
all 10176
imp 10177 89
imp 281 10178
imp 7046 10179
spec 288 183 1958
spec 10180 736 10181
mp 7042 10182 7077
mp 6045 10183 1958
mp 10173 10174 10184
* 4661 5
s 9384
= 10186 10187
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
* 249 6144
* 2406 10195
+ 10196 5
* 6145 10197
= 10198 10155
imp 10199 89
all 10200
imp 10201 89
* 457 5
* 457 1820
* 10203 10204
+ 10205 1
spec 10192 10206 1958
* 1821 10206
* 5284 10205
s 10209
= 10208 10210
spec 10200 10205 1958
= 10198 1
* 1821 10205
+ 10214 10163
* 6145 10196
+ 10216 10154
= 10217 1
+ 10214 10166
* 6144 6144
* 6144 10220
s 10221
+ 10216 10222
= 10223 1
* 1411 10205
s 10225
+ 10214 10226
* 1630 10196
s 10228
+ 10216 10229
= 10230 1
+ 1821 1411
* 10232 10205
s 10233
+ 6145 1630
* 10235 10196
s 10236
* 1 10196
s 10238
= 10237 10239
= 1 5313
= 5313 1
+ 457 183
* 10243 1017
s 10244
+ 249 457
* 10246 1417
s 10247
= 10248 1
+ 1820 1411
s 10250
= 1 10235
+ 6145 1
+ 6144 1
s 10254
= 10253 10255
spec 11 1820 1958
spec 10256 1411 10257
refl 10232
law 10259
subst 10252 10232 10251 10258 10260
= 10248 208
* 10246 1
+ 875 610
= 10263 10264
+ 867 5
* 10266 1
+ 6667 59
= 10267 10268
all 10269
spec 80 457 1958
spec 10270 183 10271
spec 10265 1017 10272
refl 10245
law 10274
subst 10262 10244 10250 10273 10275
subst 10249 10251 10232 10261 10276
* 1 1417
s 10278
= 5313 10279
+ 457 17
s 10281
= 1 10246
addS 457 17
law 10284
refl 10243
law 10286
subst 10283 10243 10282 10285 10287
= 867 208
+ 249 127
= 1 10290
refl 10281
law 10292
subst 10291 10281 142 1958 10293
refl 249
law 10295
subst 10289 142 10281 10294 10296
subst 7703 10282 10243 10288 10297
refl 5284
law 10299
subst 10280 249 10243 10298 10300
subst 10242 10245 10232 10277 10301
subst 10241 5284 10232 10302 10300
refl 10234
law 10304
subst 10240 10232 5284 10303 10305
+ 10214 10225
s 10307
+ 10216 10228
s 10309
= 10310 208
= 1 10236
* 10235 1
* 6145 1
* 1630 1
+ 10314 10315
= 10313 10316
+ 4661 5
* 10318 1
* 4661 1
+ 10320 59
= 10319 10321
all 10322
spec 80 1821 1958
spec 10323 1411 10324
spec 10317 10205 10325
refl 10233
law 10327
subst 10312 10233 10307 10326 10328
refl 10308
law 10330
subst 10311 10307 10233 10329 10331
addS 10214 10225
law 10333
subst 10231 10308 10234 10332 10334
subst 10231 10234 10210 10306 10335
+ 10216 208
= 10223 10337
= 1 10228
= 10228 1
* 183 10203
* 1017 10204
* 10341 10342
* 1417 10195
* 1 10344
= 10345 10221
* 457 2406
= 1 10347
= 10347 1
* 183 5
* 457 10350
* 457 17
* 249 10352
= 10353 875
refl 10351
law 10355
subst 10354 10350 1017 1958 10356
+ 9856 8162
+ 8185 10358
+ 5 10359
= 1 10353
= 10353 1
+ 5 8185
* 8328 10363
* 7673 8168
= 10365 1
+ 10363 10358
+ 8168 1
+ 17 9549
= 10368 10369
spec 7430 8185 7431
spec 10370 10358 10371
* 51 10363
* 127 10363
+ 10373 10374
* 51 8168
* 142 8168
+ 10376 10377
= 10378 1
+ 10363 10374
+ 8168 10377
= 10381 10368
= 10377 1
+ 8162 9856
+ 1 1036
= 9517 10385
spec 15 8162 1958
spec 10386 9856 10387
* 127 8185
+ 163 10389
* 142 1041
+ 161 10391
= 10392 1
+ 8162 10389
+ 1036 10391
= 10395 9517
= 10391 1
* 5 839
* 17 891
= 10399 70
refl 10398
law 10401
subst 10400 839 1041 8581 10402
* 8162 17
* 1036 1
* 17 772
= 10405 10406
spec 9585 127 9586
spec 10407 17 10408
* 163 17
* 161 127
= 10411 8676
refl 10410
law 10413
subst 10412 163 8162 8917 10414
= 1 10411
* 161 1
* 142 70
= 10417 10418
spec 8892 5 8893
spec 10419 17 10420
subst 10416 10410 10389 10421 10414
subst 10397 10410 10404 10415 10422
subst 10397 10404 10398 10409 10423
subst 10397 10398 9856 10403 10424
refl 10394
law 10426
subst 10396 10389 9856 10425 10427
+ 1 10391
= 10392 10429
refl 10390
law 10431
subst 10430 163 8162 8917 10432
subst 10393 10394 10384 10428 10433
* 142 25
+ 161 772
= 10435 10436
* 736 8
+ 737 739
= 10438 10439
all 10440
spec 74 127 1958
spec 10441 5 10442
spec 10437 8185 10443
subst 10383 10390 10384 10434 10444
subst 10383 10384 10358 10388 10445
refl 10380
law 10447
subst 10382 10374 10358 10446 10448
+ 1 10377
= 10378 10450
= 10376 1
* 51 8185
+ 7999 10453
+ 2010 8962
= 10455 1
+ 5 10453
+ 17 8962
= 10458 25
spec 56 8185 1958
refl 10457
law 10461
subst 10459 10453 8185 10460 10462
+ 1 8962
= 10455 10464
refl 10454
law 10466
subst 10465 7999 5 8976 10467
subst 10456 10457 10363 10463 10468
spec 8983 8185 8989
subst 10452 10454 10363 10469 10470
refl 10375
law 10472
subst 10451 10373 10363 10471 10473
subst 10379 10380 10367 10449 10474
spec 9084 10363 9085
subst 10366 10375 10367 10475 10476
subst 10366 10367 10360 10372 10477
* 8328 10350
* 7673 10352
= 10480 9082
= 10352 1
* 10075 5
* 8328 17
= 10484 1
+ 7999 69
+ 2010 839
= 10487 1
+ 5 69
+ 17 839
= 10490 25
refl 10489
law 10492
subst 10491 69 8185 9757 10493
= 10487 9881
refl 10486
law 10496
subst 10495 7999 5 8976 10497
subst 10488 10489 10363 10494 10498
= 9063 9066
spec 7695 17 7696
spec 10500 5 10501
subst 10485 10486 10363 10499 10502
= 10352 9485
= 457 1
spec 5741 51 5742
= 1 8535
= 8535 1
= 8540 208
add0 17
law 10510
refl 10099
law 10512
subst 10509 10098 17 10511 10513
addS 17 0
law 10515
subst 10508 10099 183 10514 10516
refl 10093
law 10518
subst 10507 10093 183 10517 10519
subst 10505 10093 10075 10506 10520
refl 10350
law 10522
subst 10504 183 10075 10521 10523
subst 10482 10483 10363 10503 10524
refl 10479
law 10526
subst 10481 10350 10363 10525 10527
* 1 10352
= 10353 10529
subst 10530 457 8328 8553 10356
subst 10362 10479 10364 10528 10531
subst 10362 10364 10360 10478 10532
subst 10361 10351 10360 10533 10356
+ 5 8162
* 10075 10535
+ 17 1036
* 8328 10537
= 10538 1
+ 8185 9856
+ 10535 10540
+ 1041 9954
+ 10537 10542
= 10543 1
+ 8162 10540
+ 5 10545
+ 1036 10542
+ 17 10547
= 10548 25
= 10547 1
+ 8185 10384
+ 1036 9954
+ 1041 10552
= 10553 9549
refl 10551
law 10555
subst 10554 10384 10358 10388 10556
+ 1036 9549
+ 1041 9517
= 10558 10559
+ 8299 8
+ 8299 1
+ 5 10562
= 10561 10563
all 10564
spec 34 8162 1958
spec 10565 8185 10566
spec 10560 9856 10567
subst 10550 10551 10359 10557 10568
refl 10546
law 10570
subst 10549 10545 10359 10569 10571
+ 10537 1
+ 17 9517
= 10573 10574
spec 7430 8162 7431
spec 10575 10540 10576
subst 10544 10546 10360 10572 10577
* 51 10535
* 17 10535
+ 10579 10580
* 51 10537
* 127 10537
+ 10582 10583
= 10584 1
+ 10535 10580
+ 10537 10583
= 10587 10573
= 10583 1
+ 69 9990
* 127 1036
+ 839 10591
= 10592 1
+ 8185 9990
+ 1041 10591
= 10595 9549
= 10591 1
* 8185 127
spec 9623 127 9624
* 839 142
= 10600 8029
refl 10000
law 10602
subst 10601 69 8185 9757 10603
= 1 10600
spec 9898 127 9899
subst 10605 10000 9990 10606 10603
subst 10597 10000 10598 10604 10607
subst 10597 10598 9856 10599 10608
refl 10594
law 10610
subst 10596 9990 9856 10609 10611
+ 1 10591
= 10592 10613
refl 10590
law 10615
subst 10614 69 8185 9757 10616
subst 10593 10594 10540 10612 10617
* 127 25
+ 839 394
= 10619 10620
spec 8386 5 8387
spec 10621 8162 10622
subst 10589 10590 10540 10618 10623
refl 10586
law 10625
subst 10588 10580 10540 10624 10626
+ 1 10583
= 10584 10628
= 10582 1
+ 7999 9659
* 51 1036
+ 2010 10632
= 10633 1
+ 5 9659
+ 17 10632
= 10636 25
spec 56 8162 1958
refl 10635
law 10639
subst 10637 9659 8162 10638 10640
+ 1 10632
= 10633 10642
refl 10631
law 10644
subst 10643 7999 5 8976 10645
subst 10634 10635 10535 10641 10646
spec 8983 8162 8989
subst 10630 10631 10535 10647 10648
refl 10581
law 10650
subst 10629 10579 10535 10649 10651
subst 10585 10586 10541 10627 10652
spec 10500 10535 10501
subst 10539 10581 10541 10653 10654
subst 10539 10541 10360 10578 10655
* 10075 10203
* 8328 2406
= 10658 9063
= 2406 1
* 8328 5
* 7673 17
= 10662 1
+ 7999 163
+ 2010 161
= 10665 1
+ 5 163
+ 17 161
= 10668 25
refl 10667
law 10670
subst 10669 163 8162 8917 10671
+ 1 161
= 10665 10673
refl 10664
law 10675
subst 10674 7999 5 8976 10676
subst 10666 10667 10535 10672 10677
spec 9084 5 9085
subst 10663 10664 10535 10678 10679
= 2406 9485
refl 10203
law 10682
subst 10681 457 8328 8553 10683
subst 10660 10661 10535 10680 10684
refl 10657
law 10686
subst 10659 10203 10535 10685 10687
* 1 2406
= 10347 10689
refl 10341
law 10691
subst 10690 183 10075 10521 10692
subst 10349 10657 10536 10688 10693
subst 10349 10536 10360 10656 10694
subst 10349 10360 10351 10534 10695
subst 10349 10351 1820 10357 10696
subst 10348 10341 1820 10697 10692
* 6144 1
= 10699 10221
= 1 10344
= 10344 1
* 1017 457
* 10703 1820
* 1417 249
* 10705 6144
* 1 6144
= 10706 10707
* 1417 1
= 10709 10278
spec 66 1017 1958
spec 10710 457 10711
refl 10704
law 10713
subst 10708 10703 1820 10712 10714
= 1 10706
* 10705 1
* 1417 875
= 10717 10718
* 1562 5
* 10720 1
* 1562 59
= 10721 10722
all 10723
spec 86 1017 1958
spec 10724 457 10725
spec 10719 1820 10726
subst 10716 10704 10342 10727 10714
subst 10702 10704 10164 10715 10728
refl 10342
law 10730
subst 10701 10342 10164 10729 10731
refl 10165
law 10733
subst 10700 10164 10342 10732 10734
subst 10346 1820 10341 10698 10735
* 2406 1
* 1630 10737
* 10347 10709
= 10738 10739
* 3461 59
* 1562 1
* 872 10742
= 10741 10743
all 10744
* 6663 59
* 5438 70
= 10746 10747
all 10748
all 10749
spec 1286 183 1958
spec 10750 1017 10751
spec 10745 10203 10752
spec 10740 10204 10753
subst 10340 10343 10165 10736 10754
refl 10225
law 10756
subst 10339 10225 10165 10755 10757
refl 10219
law 10759
subst 10338 10165 10225 10758 10760
subst 10224 10227 10210 10336 10761
+ 10216 1
= 10217 10763
refl 10215
law 10765
subst 10764 10163 10166 1958 10766
subst 10218 10219 10210 10762 10767
+ 10196 1
* 6145 10769
+ 10216 10314
= 10770 10771
* 4661 8
+ 10186 10320
= 10773 10774
all 10775
spec 74 1821 1958
spec 10776 10205 10777
spec 10772 1 10778
subst 10213 10215 10210 10768 10779
mp 10211 10212 10780
intro 10781
mp 10202 10207 10782
intro 10783
mp 10194 1958 10784
intro 10785
gen 10786
mp 10169 10185 10787
intro 10788
dne 10789
mp 10162 1958 10790
intro 10791
gen 10792
mp 10058 10153 10793
intro 10794
dne 10795
mp 10055 1958 10796
intro 10797
gen 10798
mp 380 1958 10799
intro 10800
dne 10801
intro 10802
intro 10803
intro 10804
intro 10805
gen 10806
gen 10807
gen 10808
gen 10809
mp 1316 10045 10810
intro 10811
* 891 69
= 10813 1
* 127 83
* 127 69
* 142 10816
= 10817 1
* 127 8488
* 161 163
= 1 10820
spec 10419 70 10420
refl 1282
law 10823
subst 10821 1282 10819 10822 10824
= 10817 772
= 10816 1
* 17 163
= 1 10828
= 10828 1
= 10828 70
refl 8488
law 10832
subst 10831 70 9485 9609 10833
subst 10830 9988 9852 10009 10834
subst 10829 8488 9852 10835 10833
* 17 64
= 10389 1
* 1 69
= 10398 59
refl 10839
law 10841
subst 10840 69 8185 9757 10842
* 9485 5
spec 9601 5 9602
* 70 5
= 10410 9485
refl 10846
law 10848
subst 10847 70 9485 9609 10849
= 1 10410
spec 9584 5 9614
subst 10851 10846 10837 10852 10849
subst 10838 10846 10844 10850 10853
subst 10838 10844 10839 10845 10854
subst 10838 10839 9852 10843 10855
= 10816 394
refl 83
law 10858
subst 10857 59 64 9577 10859
subst 10827 10837 9852 10856 10860
subst 10827 9852 8488 10836 10861
refl 10815
law 10863
subst 10826 83 8488 10862 10864
subst 10818 10819 1282 10825 10865
spec 8891 59 8894
subst 10814 10815 1282 10866 10867
gen 10868
gen 10869
gen 10870
gen 10871
mp 1287 10812 10872
intro 10873
spec 604 1 1958
mp 281 10875 1958
* 183 1
* 17 510
s 10878
= 10877 10879
imp 10880 89
all 10881
imp 10882 89
s 59
* 6 10884
= 10885 1274
spec 10881 10884 1958
s 64
* 208 10888
* 1 290
s 10890
= 10889 10891
subst 555 5 208 1958 4137
s 6
* 6 5
s 10895
* 10894 10896
= 10897 1
+ 290 10890
+ 290 10899
+ 290 10900
+ 1 10901
+ 1 10902
+ 1 10903
+ 51 10904
+ 51 10905
* 208 208
* 208 10907
s 10908
* 6 431
s 10910
= 1 10911
= 10911 1
+ 10905 51
+ 293 1273
+ 293 10915
+ 293 10916
+ 5 10917
+ 5 10918
+ 5 10919
+ 51 10920
+ 10921 51
= 10922 1
+ 10904 51
+ 51 10924
+ 10920 51
+ 51 10926
= 10927 255
= 10926 1
+ 51 10903
+ 1 10930
spec 9019 10903 9021
+ 10903 51
+ 1 10933
+ 10919 51
+ 5 10935
= 10936 8
= 10935 1
+ 51 10902
+ 1 10939
spec 9019 10902 9021
+ 10902 51
+ 1 10942
+ 10918 51
+ 5 10944
= 10945 8
= 10944 1
+ 51 10901
+ 1 10948
spec 9019 10901 9021
+ 10901 51
+ 1 10951
+ 10917 51
+ 5 10953
= 10954 8
= 10953 1
+ 51 10900
+ 290 10957
+ 293 255
+ 51 437
= 10959 10960
+ 510 8
+ 5 511
= 10962 10963
all 10964
spec 34 290 1958
spec 10965 51 10966
spec 10961 10900 10967
+ 10900 51
+ 290 10969
+ 10916 51
+ 293 10971
= 10972 437
= 10971 1
+ 51 10899
+ 290 10975
spec 10961 10899 10967
+ 10899 51
+ 290 10978
+ 10915 51
+ 293 10980
= 10981 437
= 10980 1
+ 51 10890
+ 290 10984
spec 10961 10890 10967
+ 10890 51
+ 290 10987
+ 1273 51
+ 293 10989
= 10990 437
+ 1273 1
+ 1 1273
= 10992 10993
spec 15 10890 1958
spec 10994 51 10995
refl 10988
law 10997
subst 10991 10987 10984 10996 10998
+ 10915 1
+ 293 10992
= 11000 11001
+ 510 5
+ 11003 1
= 11004 10962
all 11005
spec 23 290 1958
spec 11006 10890 11007
spec 11002 51 11008
subst 10983 10988 10985 10999 11009
subst 10983 10985 10975 10986 11010
refl 10979
law 11012
subst 10982 10978 10975 11011 11013
+ 10916 1
+ 293 11000
= 11015 11016
spec 11006 10899 11007
spec 11017 51 11018
subst 10974 10979 10976 11014 11019
subst 10974 10976 10957 10977 11020
refl 10970
law 11022
subst 10973 10969 10957 11021 11023
+ 10917 1
+ 293 11015
= 11025 11026
spec 11006 10900 11007
spec 11027 51 11028
subst 10956 10970 10958 11024 11029
subst 10956 10958 10948 10968 11030
refl 10952
law 11032
subst 10955 10951 10948 11031 11033
+ 10918 1
+ 5 11025
= 11035 11036
spec 22 10901 7473
spec 11037 51 11038
subst 10947 10952 10949 11034 11039
subst 10947 10949 10939 10950 11040
refl 10943
law 11042
subst 10946 10942 10939 11041 11043
+ 10919 1
+ 5 11035
= 11045 11046
spec 22 10902 7473
spec 11047 51 11048
subst 10938 10943 10940 11044 11049
subst 10938 10940 10930 10941 11050
refl 10934
law 11052
subst 10937 10933 10930 11051 11053
+ 10920 1
+ 5 11045
= 11055 11056
spec 22 10903 7473
spec 11057 51 11058
subst 10929 10934 10931 11054 11059
subst 10929 10931 10905 10932 11060
refl 10925
law 11062
subst 10928 10924 10905 11061 11063
+ 10921 1
+ 51 11055
= 11065 11066
spec 9532 10904 9533
spec 11067 51 11068
subst 10923 10925 10906 11064 11069
s 10905
= 1 10922
+ 10905 0
s 11073
+ 10921 0
s 11075
= 11076 208
add0 10905
law 11078
refl 11074
law 11080
subst 11077 11073 10905 11079 11081
addS 10905 0
law 11083
subst 10923 11074 11071 11082 11084
refl 10914
law 11086
subst 11072 10914 11071 11085 11087
= 10911 208
= 10910 1
+ 1 290
+ 1 11091
+ 51 11092
* 255 11093
+ 5 293
+ 5 11095
+ 51 11096
* 7691 11097
= 11098 1
+ 1 10900
+ 11093 11100
+ 5 10916
+ 11097 11102
= 11103 1
+ 11092 11100
+ 51 11105
+ 11096 11102
+ 51 11107
= 11108 255
= 11107 1
+ 11091 11100
+ 1 11111
+ 11095 11102
+ 5 11113
= 11114 8
= 11113 1
+ 290 11100
+ 1 11117
+ 293 11102
+ 5 11119
= 11120 8
+ 293 8
+ 5 437
= 11122 11123
spec 10965 1 10966
spec 11124 10900 11125
refl 11118
law 11127
subst 11121 11117 10902 11126 11128
+ 11095 1
= 11130 11123
spec 22 290 7473
spec 11131 11100 11132
subst 11116 11118 10903 11129 11133
refl 11112
law 11135
subst 11115 11111 10903 11134 11136
+ 11096 1
+ 5 11130
= 11138 11139
spec 22 11091 7473
spec 11140 11100 11141
subst 11110 11112 10904 11137 11142
refl 11106
law 11144
subst 11109 11105 10904 11143 11145
+ 11097 1
+ 51 11138
= 11147 11148
spec 9532 11092 9533
spec 11149 11100 11150
subst 11104 11106 10905 11146 11151
* 51 11093
* 1 11093
+ 11153 11154
* 51 11097
* 5 11097
+ 11156 11157
= 11158 1
+ 11093 11154
+ 11097 11157
= 11161 11147
= 11157 1
* 1 11092
+ 52 11164
* 5 11096
+ 7524 11166
= 11167 1
+ 1 11164
+ 5 11166
= 11170 8
= 11166 1
* 1 11091
+ 290 11173
* 5 11095
+ 293 11175
= 11176 437
* 5 8
+ 293 59
= 11178 11179
spec 73 1 7578
spec 11180 290 11181
refl 11174
law 11183
subst 11177 11173 10899 11182 11184
spec 11180 11091 11181
subst 11172 11174 10900 11185 11186
refl 11169
law 11188
subst 11171 11164 10900 11187 11189
+ 1 11166
= 11167 11191
refl 11165
law 11193
subst 11192 52 1 7586 11194
subst 11168 11169 11100 11190 11195
spec 7593 11092 7594
subst 11163 11165 11100 11196 11197
refl 11160
law 11199
subst 11162 11154 11100 11198 11200
+ 1 11157
= 11158 11202
= 11156 1
* 51 11092
+ 414 11205
* 51 11096
+ 414 11207
= 11208 1
+ 51 11205
+ 51 11207
= 11211 255
= 11207 1
* 51 11091
+ 55 11214
* 51 11095
+ 7999 11216
= 11217 1
+ 1 11214
+ 5 11216
= 11220 8
= 11216 1
* 51 290
+ 55 11223
* 51 293
+ 7999 11225
= 11226 1
+ 1 11223
+ 5 11225
= 11229 8
spec 56 290 1958
refl 11228
law 11232
subst 11230 11223 290 11231 11233
+ 1 11225
= 11226 11235
refl 11224
law 11237
subst 11236 55 1 8094 11238
subst 11227 11228 11091 11234 11239
spec 8987 1 8988
spec 8986 290 11241
subst 11222 11224 11091 11240 11242
refl 11219
law 11244
subst 11221 11214 11091 11243 11245
+ 1 11216
= 11217 11247
refl 11215
law 11249
subst 11248 55 1 8094 11250
subst 11218 11219 11092 11246 11251
spec 8986 11091 11241
subst 11213 11215 11092 11252 11253
refl 11210
law 11255
subst 11212 11205 11092 11254 11256
+ 1 11207
= 11208 11258
refl 11206
law 11260
subst 11259 414 51 9671 11261
subst 11209 11210 11093 11257 11262
spec 9678 11092 9679
subst 11204 11206 11093 11263 11264
refl 11155
law 11266
subst 11203 11153 11093 11265 11267
subst 11159 11160 11101 11201 11268
spec 7695 1 7696
spec 7694 11093 11270
subst 11099 11155 11101 11269 11271
subst 11099 11101 10905 11152 11272
* 255 10907
* 7691 431
= 11275 7692
= 431 1
* 255 255
* 7691 7691
= 11279 1
+ 255 11091
spec 9531 11091 10119
* 1 255
+ 9676 11283
* 51 7691
* 5 7691
+ 11285 11286
= 11287 1
+ 255 11283
+ 7691 11286
= 11290 9530
= 11286 1
+ 52 290
+ 7524 293
+ 1 293
= 11294 11295
refl 11293
law 11297
subst 11296 52 1 7586 11298
spec 7593 1 7594
subst 11292 11293 11091 11299 11300
refl 11289
law 11302
subst 11291 11283 11091 11301 11303
+ 1 11286
= 11287 11305
= 11285 1
+ 414 7999
= 11308 1
+ 51 55
+ 51 7999
= 11311 255
refl 11310
law 11313
subst 11312 55 1 8094 11314
+ 1 7999
= 11308 11316
refl 9677
law 11318
subst 11317 414 51 9671 11319
subst 11309 11310 255 11315 11320
spec 9678 1 9679
subst 11307 9677 255 11321 11322
refl 11284
law 11324
subst 11306 9676 255 11323 11325
subst 11288 11289 11281 11304 11326
spec 7694 255 11270
subst 11280 11284 11281 11327 11328
subst 11280 11281 11093 11282 11329
* 255 208
* 7691 6
= 11332 7692
refl 11331
law 11334
subst 11333 208 255 10142 11335
* 1 6
= 431 11337
refl 10907
law 11339
subst 11338 208 255 10142 11340
subst 11277 11331 11278 11336 11341
subst 11277 11278 11093 11330 11342
refl 11274
law 11344
subst 11276 10907 11093 11343 11345
* 1 431
= 10910 11347
refl 10908
law 11349
subst 11348 208 255 10142 11350
subst 11090 11274 11094 11346 11351
subst 11090 11094 10905 11273 11352
refl 10909
law 11354
subst 11089 10908 10905 11353 11355
subst 10913 11071 10914 11088 11356
subst 10913 10914 10906 11070 11357
subst 10912 10909 10906 11358 11355
+ 51 255
+ 51 11091
* 11360 11361
+ 51 7691
+ 51 11095
* 11363 11364
= 11365 1
+ 1 11100
+ 51 11367
+ 11361 11368
+ 5 11102
+ 51 11370
+ 11364 11371
= 11372 1
+ 11091 11368
+ 51 11374
+ 11095 11371
+ 51 11376
= 11377 255
= 11376 1
+ 290 11368
+ 1 11380
+ 293 11371
+ 5 11382
= 11383 8
= 11382 1
+ 290 11367
+ 51 11386
+ 293 11370
+ 51 11388
= 11389 255
= 11388 1
spec 11124 11100 11125
subst 11391 11118 10903 11129 11392
refl 11387
law 11394
subst 11390 11386 10903 11393 11395
spec 10961 11367 10967
subst 11385 11387 10930 11396 11397
refl 11381
law 11399
subst 11384 11380 10930 11398 11400
spec 11131 11368 11132
subst 11379 11381 10931 11401 11402
subst 11379 10931 10905 10932 11403
refl 11375
law 11405
subst 11378 11374 10905 11404 11406
+ 11364 1
+ 51 11130
= 11408 11409
spec 9532 11091 9533
spec 11410 11368 11411
subst 11373 11375 10906 11407 11412
* 51 11361
* 255 11361
+ 11414 11415
* 51 11364
* 7691 11364
+ 11417 11418
= 11419 1
+ 11361 11415
+ 11364 11418
= 11422 11408
= 11418 1
+ 1 10899
+ 11361 11425
+ 5 10915
+ 11364 11427
= 11428 1
+ 11091 11425
+ 51 11430
+ 11095 11427
+ 51 11432
= 11433 255
= 11432 1
+ 290 11425
+ 1 11436
+ 293 11427
+ 5 11438
= 11439 8
spec 11124 10899 11125
refl 11437
law 11442
subst 11440 11436 11100 11441 11443
spec 11131 11425 11132
subst 11435 11437 11367 11444 11445
refl 11431
law 11447
subst 11434 11430 11367 11446 11448
spec 11410 11425 11411
subst 11429 11431 11368 11449 11450
* 1 11361
+ 11414 11452
* 5 11364
+ 11417 11454
= 11455 1
+ 11361 11452
+ 11364 11454
= 11458 11408
= 11454 1
+ 52 11173
+ 7524 11175
= 11462 1
+ 1 11173
+ 5 11175
= 11465 8
refl 11464
law 11467
subst 11466 11173 10899 11182 11468
+ 1 11175
= 11462 11470
refl 11461
law 11472
subst 11471 52 1 7586 11473
subst 11463 11464 11425 11469 11474
spec 7593 11091 7594
subst 11460 11461 11425 11475 11476
refl 11457
law 11478
subst 11459 11452 11425 11477 11479
+ 1 11454
= 11455 11481
= 11417 1
+ 414 11214
+ 414 11216
= 11485 1
+ 51 11214
+ 51 11216
= 11488 255
refl 11487
law 11490
subst 11489 11214 11091 11243 11491
= 11485 11247
refl 11484
law 11494
subst 11493 414 51 9671 11495
subst 11486 11487 11361 11492 11496
spec 9678 11091 9679
subst 11483 11484 11361 11497 11498
refl 11453
law 11500
subst 11482 11414 11361 11499 11501
subst 11456 11457 11426 11480 11502
spec 7694 11361 11270
subst 11424 11453 11426 11503 11504
subst 11424 11426 11368 11451 11505
refl 11421
law 11507
subst 11423 11415 11368 11506 11508
+ 1 11418
= 11419 11510
refl 11416
law 11512
subst 11511 11414 11361 11499 11513
subst 11420 11421 11369 11509 11514
* 11363 1
+ 55 7692
= 11516 11517
spec 7695 255 7696
spec 11518 11361 11519
subst 11366 11416 11369 11515 11520
subst 11366 11369 10906 11413 11521
* 208 1
s 11523
* 11360 11524
* 11363 10896
= 11526 11516
= 10896 1
+ 11091 51
+ 11095 51
= 11530 1
+ 51 290
+ 1 11532
spec 9019 290 9021
+ 290 51
+ 1 11535
+ 293 51
+ 5 11537
= 11538 8
= 437 11295
spec 15 290 1958
spec 11540 51 11541
refl 11536
law 11543
subst 11539 11535 11532 11542 11544
spec 11131 51 11132
subst 11531 11536 11533 11545 11546
subst 11531 11533 11361 11534 11547
s 11091
= 1 11530
+ 11091 0
s 11551
+ 11095 0
s 11553
= 11554 208
add0 11091
law 11556
refl 11552
law 11558
subst 11555 11551 11091 11557 11559
addS 11091 0
law 11561
subst 11531 11552 11549 11560 11562
refl 11529
law 11564
subst 11550 11529 11549 11563 11565
= 10896 208
= 10895 1
* 255 1
* 7691 5
= 11570 1
+ 55 290
+ 7999 293
= 11573 11295
refl 11572
law 11575
subst 11574 55 1 8094 11576
spec 7694 1 11270
subst 11571 11572 11091 11577 11578
= 10895 64
refl 11523
law 11581
subst 11580 208 255 10142 11582
subst 11568 11569 11091 11579 11583
refl 11524
law 11585
subst 11567 11523 11091 11584 11586
subst 11528 11549 11529 11566 11587
subst 11528 11529 11361 11548 11588
refl 11525
law 11590
subst 11527 11524 11361 11589 11591
* 1 10896
= 10897 11593
s 208
= 10894 1
+ 255 51
+ 7691 51
= 11598 1
+ 51 10123
+ 51 10091
= 11601 255
refl 11600
law 11603
subst 11602 10123 255 10125 11604
spec 9531 51 10119
subst 11599 11600 11360 11605 11606
s 255
= 1 11598
+ 255 0
s 11610
+ 7691 0
s 11612
= 11613 208
add0 255
law 11615
refl 11611
law 11617
subst 11614 11610 255 11616 11618
addS 255 0
law 11620
subst 11599 11611 11608 11619 11621
refl 11597
law 11623
subst 11609 11597 11608 11622 11624
= 10894 208
refl 11595
law 11627
subst 11626 208 255 10142 11628
subst 11596 11608 11597 11625 11629
subst 11596 11597 11360 11607 11630
* 11595 11524
refl 11632
law 11633
subst 11594 11595 11360 11631 11634
subst 10898 11525 11362 11592 11635
subst 10898 11362 10906 11522 11636
subst 10898 10906 10909 11359 11637
subst 10892 208 5 10893 11638
mp 10886 10887 11639
intro 11640
mp 10883 1958 11641
intro 11642
gen 11643
mp 211 10876 11644
intro 11645
dne 11646
intro 11647
gen 11648
mp 1280 10874 11649
intro 11650
imp 1252 89
all 11652
= 6460 17
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 1489 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
* 208 5
spec 622 11664 1958
spec 11663 17 11665
imp 1497 89
all 11667
imp 11668 89
spec 11667 1 1958
imp 6467 1497
* 1296 1
+ 11672 5
= 11673 1017
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 2176 11678
imp 11679 89
imp 11680 2185
all 11681
= 1245 1417
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 1243 11687
imp 11688 89
= 1417 1254
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
imp 1243 11694
imp 11695 89
imp 11689 11696
all 11697
all 11698
spec 1265 127 1958
spec 11699 17 11700
spec 11682 5 11701
spec 11671 1 11702
mp 1252 11703 1958
mp 1261 11670 11704
intro 11705
mp 11669 1958 11706
intro 11707
gen 11708
mp 11653 11666 11709
intro 11710
dne 11711
gen 11712
gen 11713
gen 11714
mp 1272 11651 11715
intro 11716
mp 1251 1958 6606
intro 11718
dne 11719
mp 1243 1958 11720
mp 1249 1958 1958
intro 11722
intro 11723
mp 1251 1958 11724
intro 11725
dne 11726
spec 1371 1 1958
= 1 6619
subst 11729 1245 142 1958 6629
subst 3876 1245 1254 6630 11730
mp 1255 11728 11731
intro 11732
mp 1373 1958 11733
intro 11734
gen 11735
mp 1248 11727 11736
intro 11737
dne 11738
mp 1258 11721 11739
intro 11740
intro 11741
gen 11742
gen 11743
gen 11744
gen 11745
mp 1266 11717 11746
intro 11747
= 8 457
imp 11749 89
all 11750
imp 11751 89
imp 11752 343
imp 281 11753
all 11754
imp 11755 1227
imp 11756 89
imp 11757 89
imp 281 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 1235 11763
all 11764
imp 591 343
imp 281 11766
all 11767
imp 11768 215
imp 11769 89
imp 11770 89
imp 281 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
ind 1235
= 59 183
imp 11778 89
all 11779
imp 11780 89
imp 591 11781
imp 281 11782
all 11783
imp 117 89
imp 11784 11785
imp 11786 89
imp 11787 89
imp 276 11788
imp 11789 89
spec 11774 208 1958
mp 276 1958 10060
= 255 0
imp 11793 89
all 11794
imp 11795 89
spec 196 0 1958
imp 123 281
imp 259 11798
all 11799
spec 140 51 1958
spec 11800 1 11801
spec 11799 0 11802
mp 281 11803 1958
mp 591 11804 1958
mp 11796 11797 11805
intro 11806
dne 11807
intro 11808
intro 11809
gen 11810
mp 11784 1958 11811
mp 117 11812 6442
intro 11813
mp 11787 11792 11814
intro 11815
mp 11790 11791 11816
intro 11817
mp 11776 11777 11818
= 8 249
imp 11820 89
all 11821
imp 11822 89
imp 11823 343
imp 281 11824
all 11825
imp 1508 89
imp 11826 11827
imp 11828 89
imp 11829 89
imp 281 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
* 5 183
= 255 11836
imp 11837 89
all 11838
imp 11839 89
* 17 457
= 59 11841
imp 11842 89
all 11843
imp 11844 89
imp 11752 11845
imp 281 11846
all 11847
= 128 11836
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11848 11853
imp 11854 89
imp 11855 89
imp 11840 11856
imp 11857 89
spec 11833 11337 1958
= 255 183
imp 11860 89
all 11861
imp 11862 89
spec 288 1 1958
spec 287 6 11864
mp 281 11865 1958
spec 276 5 1958
mp 11863 11866 11867
mp 11840 1958 11868
= 1 183
imp 11870 89
= 70 127
imp 11872 89
all 11873
imp 11874 89
= 70 163
imp 11876 89
all 11877
imp 11878 89
imp 11875 11879
spec 1086 1 1958
spec 1085 5 11881
spec 11880 183 11882
imp 1291 550
imp 281 11884
spec 11885 1 1958
mp 281 11886 1958
spec 246 17 3326
spec 224 183 9365
mp 11752 11889 1958
mp 11871 11890 1958
mp 609 11888 11891
mp 1223 11887 11892
mp 343 11883 11893
mp 11845 1958 11894
intro 11895
= 64 11836
spec 11843 5 1958
= 9485 11841
subst 345 1 183 1958 4099
* 1 457
= 610 11901
spec 66 183 1958
spec 11902 5 11903
subst 11899 183 1 11900 11904
mp 11897 11898 11905
intro 11906
mp 11845 1958 11907
intro 11908
mp 11871 11896 11909
intro 11910
dne 11911
intro 11912
intro 11913
gen 11914
mp 11848 1958 11915
= 8 11836
imp 11917 89
all 11918
imp 11919 89
spec 5733 1 5734
spec 6986 11337 11921
mp 136 11922 1958
spec 324 1 1958
spec 323 6 11924
mp 11863 11925 11867
mp 11920 11923 11926
mp 11852 11916 11927
intro 11928
mp 11855 11869 11929
intro 11930
mp 11858 11859 11931
intro 11932
intro 11933
mp 136 1958 1958
intro 11935
intro 11936
mp 1228 1958 11937
intro 11938
dne 11939
mp 136 11934 11940
intro 11941
mp 1226 1958 1958
intro 11943
intro 11944
mp 1228 1958 11945
intro 11946
dne 11947
mp 1226 11942 11948
intro 11949
mp 1229 1958 1958
intro 11951
intro 11952
mp 1231 1958 11953
intro 11954
dne 11955
mp 1229 11950 11956
intro 11957
mp 1231 1958 5893
intro 11959
dne 11960
mp 281 11958 11961
intro 11962
mp 1232 11963 1958
mp 11835 1958 11964
intro 11965
gen 11966
mp 1234 1958 11967
intro 11968
dne 11969
intro 11970
gen 11971
mp 11765 11819 11972
gen 11973
mp 1237 11748 11974
intro 11975
+ 9485 5
= 11977 667
imp 11978 89
imp 201 11979
imp 11980 89
+ 8029 127
= 11982 667
imp 11983 89
imp 1205 11984
imp 11985 89
+ 7356 142
+ 163 17
= 11987 11988
imp 11989 89
imp 3349 11990
imp 11991 89
= 9513 11988
imp 11993 89
imp 381 11994
imp 11995 89
= 736 127
imp 11997 3951
imp 11998 89
imp 11996 11999
imp 11992 12000
= 2580 127
imp 12002 89
all 12003
imp 12004 89
+ 7375 736
+ 161 127
= 12006 12007
imp 12008 89
imp 12005 12009
imp 12010 89
= 628 12007
imp 12012 89
imp 627 12013
imp 12014 89
imp 3679 3877
imp 12016 89
imp 12015 12017
imp 12011 12018
all 12019
+ 7885 17
* 736 127
+ 12022 142
= 12021 12023
imp 12024 89
imp 2366 12025
imp 12026 89
+ 163 1
= 12028 12023
imp 12029 89
imp 838 12030
imp 12031 89
= 1417 5
imp 12033 908
imp 12034 89
imp 12032 12035
imp 12027 12036
all 12037
all 12038
* 1017 142
+ 12040 736
= 892 12041
imp 12042 89
imp 890 12043
imp 12044 89
= 901 12041
imp 12046 89
imp 900 12047
imp 12048 89
imp 12049 910
imp 12045 12050
all 12051
all 12052
all 12053
* 1417 736
+ 12055 1017
= 892 12056
imp 12057 89
imp 890 12058
imp 12059 89
= 901 12056
imp 12061 89
imp 900 12062
imp 12063 89
imp 12064 910
imp 12060 12065
all 12066
all 12067
all 12068
all 12069
spec 917 667 1958
spec 12070 1 12071
spec 12054 142 12072
spec 12039 127 12073
spec 12020 17 12074
spec 12001 5 12075
mp 1205 1958 1958
= 11987 1
+ 737 142
= 1 12079
= 12079 6653
refl 1206
law 12082
subst 12081 772 8029 8042 12083
subst 12080 1206 11982 12084 12083
subst 12078 1206 667 1958 12085
mp 11983 12077 12086
intro 12087
mp 11986 12076 12088
mp 201 1958 1958
= 1 11988
= 11988 42
refl 667
law 12093
subst 12092 70 9485 9609 12094
subst 12091 667 11977 12095 12094
mp 11978 12090 12096
intro 12097
mp 11981 12089 12098
intro 12099
intro 12100
intro 12101
gen 12102
gen 12103
gen 12104
gen 12105
gen 12106
mp 1219 11976 12107
intro 12108
= 8 839
imp 12110 89
all 12111
imp 12112 89
+ 394 183
+ 394 17
s 12115
+ 770 457
= 12117 1
+ 8676 17
+ 51 12119
= 1 1190
= 1190 1
+ 12119 51
+ 8680 127
+ 12124 51
= 12125 1
+ 8676 10075
+ 8680 255
+ 51 9028
= 12128 12129
+ 1031 8
+ 1031 1
+ 5 12132
= 12131 12133
all 12134
spec 34 8676 1958
spec 12135 51 12136
spec 12130 17 12137
+ 8676 10093
+ 8680 8535
= 12140 9028
refl 12139
law 12142
subst 12141 10093 10075 10506 12143
+ 12124 1
+ 8680 128
= 12145 12146
+ 1031 5
+ 12148 1
= 12149 12131
all 12150
spec 23 8676 1958
spec 12151 17 12152
spec 12147 51 12153
subst 12126 12139 12127 12144 12154
subst 12126 12127 12120 12138 12155
s 12119
= 1 12125
+ 12119 0
s 12159
+ 12124 0
s 12161
= 12162 208
add0 12119
law 12164
refl 12160
law 12166
subst 12163 12159 12119 12165 12167
addS 12119 0
law 12169
subst 12126 12160 12157 12168 12170
refl 12123
law 12172
subst 12158 12123 12157 12171 12173
= 1190 208
= 1189 5740
refl 12115
law 12177
subst 12176 394 8676 9072 12178
refl 12116
law 12180
subst 12175 12115 12119 12179 12181
subst 12122 12157 12123 12174 12182
subst 12122 12123 12120 12156 12183
subst 12121 12116 12120 12184 12181
+ 8676 183
+ 8680 457
= 12187 9028
refl 12186
law 12189
subst 12188 183 10075 10521 12190
+ 1 457
= 12117 12192
refl 12114
law 12194
subst 12193 394 8676 9072 12195
subst 12118 12186 12127 12191 12196
subst 12118 12127 12120 12138 12197
subst 12118 12120 12116 12185 12198
+ 872 1
= 12200 69
imp 12201 89
all 12202
imp 12203 89
+ 12117 1
= 12205 872
imp 12206 89
all 12207
imp 12208 89
* 736 17
+ 12210 249
+ 12211 1
= 12212 6663
imp 12213 89
all 12214
imp 12215 89
+ 6663 1
= 12217 5
imp 12218 89
all 12219
imp 12220 89
= 12212 5
imp 12222 89
all 12223
imp 12224 89
imp 12221 12225
imp 12216 12226
* 1017 127
+ 12228 867
+ 12229 1
= 12230 17
imp 12231 89
all 12232
imp 12233 89
= 12230 5
imp 12235 89
all 12236
imp 12237 89
imp 123 12238
imp 12234 12239
all 12240
spec 140 12114 1958
spec 12241 610 12242
spec 12227 59 12243
+ 394 1
+ 770 5
= 12246 1
= 1 872
subst 12248 610 8677 9092 9090
+ 8676 1
spec 9030 1 9031
= 12246 13
refl 12245
law 12253
subst 12252 394 8676 9072 12254
subst 12247 12250 8677 12251 12255
subst 12247 8677 610 12249 12256
= 901 770
imp 12258 89
all 12259
imp 12260 89
+ 12210 1
= 12262 12210
imp 12263 89
all 12264
imp 12265 89
+ 12210 5
= 12212 12267
imp 12268 89
all 12269
imp 12270 89
imp 1205 12271
imp 12266 12272
+ 12228 1
= 12274 12228
imp 12275 89
all 12276
imp 12277 89
+ 12228 17
+ 12279 1
+ 12228 5
= 12280 12281
imp 12282 89
all 12283
imp 12284 89
imp 123 12285
imp 12278 12286
all 12287
* 1417 142
+ 12289 1
= 12290 127
imp 12291 89
all 12292
imp 12293 89
+ 12289 17
+ 12295 1
= 12296 150
imp 12297 89
all 12298
imp 12299 89
imp 123 12300
imp 12294 12301
all 12302
all 12303
spec 159 394 1958
spec 12304 394 12305
spec 12288 183 12306
spec 12273 1 12307
spec 107 394 1958
mp 12261 12308 12309
mp 1188 12310 1958
subst 12225 12245 610 12257 12311
mp 12209 12244 12312
= 2575 127
imp 12314 89
all 12315
imp 12316 89
= 12217 163
imp 12318 89
all 12319
imp 12320 89
imp 123 12321
imp 12317 12322
= 2580 142
imp 12324 89
all 12325
imp 12326 89
* 1789 17
+ 12328 1
= 12329 770
imp 12330 89
all 12331
imp 12332 89
imp 123 12333
imp 12327 12334
all 12335
= 2614 127
imp 12337 89
all 12338
imp 12339 89
* 2193 17
+ 12341 1
= 12342 163
imp 12343 89
all 12344
imp 12345 89
imp 123 12346
imp 12340 12347
all 12348
all 12349
spec 172 457 1958
spec 12350 5 12351
spec 12336 1 12352
spec 12323 1 12353
mp 1184 12354 1958
mp 107 12355 9122
mp 12204 12313 12356
subst 12113 12114 12116 12199 12357
intro 12358
intro 12359
gen 12360
gen 12361
gen 12362
gen 12363
mp 1201 12109 12364
intro 12365
+ 8265 1
= 12367 17
imp 12368 89
all 12369
imp 12370 89
* 1017 1017
+ 12372 1
= 12373 127
imp 12374 89
all 12375
imp 12376 89
imp 527 5477
imp 12377 12378
= 511 142
imp 12380 89
all 12381
imp 12382 89
= 437 142
imp 12384 89
all 12385
imp 12386 89
= 250 431
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
imp 12387 12392
imp 12393 89
imp 12394 123
imp 12383 12395
all 12396
spec 531 5 1958
spec 12397 142 12398
spec 12379 1 12399
= 12367 127
imp 12401 89
all 12402
imp 12403 89
= 12373 142
imp 12405 89
all 12406
imp 12407 89
= 12373 5
imp 12409 89
all 12410
imp 12411 89
imp 1508 12412
imp 12408 12413
* 1417 1417
+ 12415 1
= 12416 17
imp 12417 89
all 12418
imp 12419 89
= 12416 5
imp 12421 89
all 12422
imp 12423 89
imp 123 12424
imp 12420 12425
all 12426
spec 140 1164 1958
spec 12427 17 12428
spec 12414 5 12429
* 8265 142
+ 12431 1
= 12432 127
imp 12433 89
all 12434
imp 12435 89
= 12367 12431
imp 12437 89
all 12438
imp 12439 89
* 12372 736
= 12373 12441
imp 12442 89
all 12443
imp 12444 89
+ 12441 1
= 12446 5
imp 12447 89
all 12448
imp 12449 89
imp 12450 12412
imp 12445 12451
spec 12427 1165 12428
spec 12452 17 12453
= 8 12441
imp 12455 89
all 12456
imp 12457 89
* 1164 51
spec 53 1164 1958
= 12367 8265
imp 12461 89
all 12462
imp 12463 89
= 12373 12372
imp 12465 89
all 12466
imp 12467 89
* 12372 51
+ 12469 1
* 12372 5
= 12470 12471
imp 12472 89
all 12473
imp 12474 89
imp 281 12475
imp 12468 12476
= 12416 12415
imp 12478 89
all 12479
imp 12480 89
* 12415 17
+ 12482 1
* 12415 5
= 12483 12484
imp 12485 89
all 12486
imp 12487 89
imp 123 12488
imp 12481 12489
all 12490
* 1562 1562
+ 12492 1
= 12493 127
imp 12494 89
all 12495
imp 12496 89
* 12492 17
+ 12498 1
= 12499 163
imp 12500 89
all 12501
imp 12502 89
imp 123 12503
imp 12497 12504
all 12505
all 12506
spec 172 1164 1958
spec 12507 1164 12508
spec 12491 51 12509
spec 12477 127 12510
spec 107 1164 1958
mp 12464 12511 12512
mp 950 12513 1958
subst 12458 12459 1164 12460 12514
mp 12440 12454 12515
= 12431 1
imp 12517 12450
spec 125 1165 1958
spec 12518 17 12519
mp 1166 12520 1958
mp 12436 12516 12521
mp 12404 12430 12522
mp 132 12523 1958
mp 12371 12400 12524
mp 456 12525 1958
intro 12526
intro 12527
intro 12528
intro 12529
gen 12530
gen 12531
gen 12532
gen 12533
gen 12534
mp 1180 12366 12535
intro 12536
imp 207 136
imp 402 12538
spec 332 5 1958
spec 12539 1 12540
imp 298 89
imp 351 12542
all 12543
spec 1150 1 1958
spec 1149 5 12545
mp 259 12546 1958
= 51 1
imp 12548 89
imp 339 12549
spec 204 51 1958
spec 12550 1 12551
mp 339 1958 1958
intro 12553
intro 12554
mp 350 1958 12555
intro 12556
dne 12557
mp 339 12552 12558
subst 345 1 51 1958 4099
mp 12548 12559 12560
intro 12561
= 294 142
imp 12563 89
all 12564
imp 12565 89
imp 12566 299
spec 12567 1 1958
mp 298 12568 1958
mp 299 12562 12569
intro 12570
intro 12571
gen 12572
mp 12544 12547 12573
mp 1155 12574 1958
mp 329 12541 12575
imp 281 2095
spec 204 0 1958
spec 12577 1 12578
mp 281 12579 1958
subst 345 1 0 1958 4099
mp 2094 12580 12581
intro 12582
mp 207 12576 12583
mp 123 6674 12584
spec 332 1 1958
spec 331 5 12586
imp 343 687
imp 351 12588
all 12589
imp 12590 550
imp 1143 12591
imp 281 12592
spec 1150 5 1958
spec 12593 1 12594
mp 281 12595 1958
spec 300 1 1958
mp 1140 12597 1958
mp 299 12562 12598
intro 12599
intro 12600
gen 12601
mp 1143 12596 12602
mp 1146 12603 1958
mp 343 12587 12604
= 0 5
spec 12577 5 12578
mp 259 12607 1958
subst 555 5 0 1958 4137
mp 12606 12608 12609
intro 12610
mp 373 12605 12611
mp 219 12585 12612
intro 12613
intro 12614
intro 12615
intro 12616
intro 12617
intro 12618
gen 12619
gen 12620
mp 1163 12537 12621
intro 12622
imp 381 12593
all 12624
all 12625
= 7 6
imp 12627 89
all 12628
imp 12629 89
imp 4502 12593
imp 343 810
imp 351 12632
all 12633
imp 12634 687
imp 1143 12635
imp 281 12636
imp 381 12637
all 12638
spec 12639 208 1958
spec 12631 1 12640
spec 107 208 1958
mp 12630 12641 12642
gen 12643
intro 12644
all 12631
imp 12625 12646
all 12647
imp 1995 1149
all 12649
ind 12625
mp 12650 12651 9158
spec 587 1 1958
mp 344 12653 1958
= 70 142
imp 12655 89
all 12656
imp 12657 89
imp 343 1021
imp 351 12659
all 12660
imp 343 6049
imp 351 12662
all 12663
imp 12664 1021
imp 1143 12665
imp 281 12666
imp 838 12667
spec 12668 1 1958
= 7 839
imp 12670 89
all 12671
imp 12672 89
+ 2011 1
= 12674 163
imp 12675 89
all 12676
imp 12677 89
imp 123 12678
imp 259 12679
imp 1119 12680
= 335 142
imp 12682 89
all 12683
imp 12684 89
= 12674 770
imp 12686 89
all 12687
imp 12688 89
imp 123 12689
imp 259 12690
imp 12685 12691
all 12692
all 12681
all 12694
spec 271 51 1958
spec 12695 5 12696
spec 12693 1 12697
spec 12681 1 12698
mp 491 1958 1958
intro 12700
intro 12701
mp 560 1958 12702
intro 12703
dne 12704
mp 491 12699 12705
spec 2097 1 2098
mp 112 12707 2111
= 0 17
spec 12577 17 12578
mp 648 12710 1958
mp 12709 12711 2126
intro 12712
= 69 1
* 5 0
mul0 5
law 12716
= 69 70
refl 59
law 12719
subst 12718 1 0 1958 12720
subst 12714 12715 0 12717 12721
= 1 69
subst 12723 59 17 1958 12720
subst 3368 59 0 12722 12724
mp 642 12713 12725
intro 12726
subst 206 0 1 1958 2103
mp 206 12727 12728
intro 12729
mp 2095 12708 12730
mp 281 12706 12731
mp 107 12732 9122
subst 12673 55 1 8094 12733
subst 201 59 17 1958 12734
mp 627 12669 12735
mp 281 12736 12731
= 294 736
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 351 12742
spec 12743 1 1958
mp 351 12744 1958
* 510 1
= 12746 127
imp 12747 89
all 12748
imp 12749 89
= 12746 5
imp 12751 89
all 12752
imp 12753 89
imp 402 12754
imp 12750 12755
* 8165 1
= 12757 17
imp 12758 89
all 12759
imp 12760 89
= 12757 5
imp 12762 89
all 12763
imp 12764 89
imp 329 12765
imp 12761 12766
all 12767
spec 406 290 1958
spec 12768 5 12769
spec 12756 127 12770
mp 1140 12771 1958
= 8185 69
= 70 839
imp 12774 89
spec 12775 17 1958
= 1 839
refl 69
law 12778
subst 12777 69 8185 9757 12779
mp 12773 12776 12780
intro 12781
subst 402 69 127 1958 12782
mp 12658 12772 12783
mp 12566 12745 12784
intro 12785
intro 12786
gen 12787
mp 1143 12737 12788
imp 810 6049
imp 351 12790
spec 12791 1 1958
mp 351 12792 1958
imp 402 329
imp 11875 12794
spec 406 1 1958
spec 405 5 12796
spec 12795 127 12797
mp 343 12798 1958
mp 12658 12799 12783
mp 687 12793 12800
intro 12801
intro 12802
gen 12803
mp 12661 12789 12804
= 772 1017
imp 12806 89
all 12807
imp 12808 89
imp 402 89
= 12757 142
imp 12811 89
all 12812
imp 12813 89
spec 12743 17 1958
mp 1125 12815 1958
* 1164 1
= 12817 736
imp 12818 89
all 12819
imp 12820 89
spec 12819 1 1958
* 1164 5
= 12823 1
* 127 394
* 142 770
= 12826 1
= 12826 772
refl 12825
law 12829
subst 12828 394 17 1958 12830
subst 12827 839 142 1958 12831
= 1 12826
* 127 8676
* 142 8680
= 12835 1
* 8676 127
spec 8904 127 8905
* 394 127
* 770 142
= 12840 8029
refl 12839
law 12842
subst 12841 394 8676 9072 12843
= 1 12840
spec 8892 1 8893
spec 8418 127 12846
subst 12845 12839 12834 12847 12843
subst 12836 12839 12837 12844 12848
subst 12836 12837 9573 12838 12849
subst 12828 394 8676 9072 12830
subst 12827 12834 9573 12850 12851
subst 12833 12825 9573 12852 12830
* 142 772
= 12817 12854
spec 8892 127 8893
spec 12855 1 12856
subst 12824 12825 12834 12851 12857
subst 12824 12834 9573 12850 12858
subst 12824 9573 12825 12853 12859
subst 12824 12825 142 12832 12860
mp 12811 12822 12861
intro 12862
mp 12821 1958 12863
intro 12864
gen 12865
mp 397 1958 12866
intro 12867
dne 12868
mp 12814 12816 12869
intro 12870
= 394 8185
imp 12872 89
all 12873
imp 12874 89
imp 12810 398
imp 12875 12876
imp 12876 12875
imp 12878 89
imp 12877 12879
imp 344 1835
imp 810 12881
all 12882
imp 12883 89
imp 12685 12884
imp 12885 89
= 772 69
imp 12887 89
all 12888
imp 12889 89
= 772 17
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
= 772 5
imp 12896 89
all 12897
imp 12898 89
imp 12895 12899
imp 12890 12900
imp 12900 12890
imp 12902 89
imp 12901 12903
imp 12904 89
imp 12886 12905
= 335 736
imp 12907 89
all 12908
imp 12909 89
imp 344 1645
imp 1021 12911
all 12912
imp 12913 89
imp 12910 12914
imp 12915 89
= 739 69
imp 12917 89
all 12918
imp 12919 89
= 739 17
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
= 739 5
imp 12926 89
all 12927
imp 12928 89
imp 12925 12929
imp 12920 12930
imp 12930 12920
imp 12932 89
imp 12931 12933
imp 12934 89
imp 12916 12935
all 12936
spec 1135 17 1958
spec 12937 1 12938
spec 12906 5 12939
mp 1125 12940 1958
mp 12877 1958 1958
intro 12942
intro 12943
mp 12880 12941 12944
intro 12945
dne 12946
subst 12723 59 736 1958 12720
subst 6666 59 64 9577 12948
spec 12791 17 1958
mp 1125 12950 1958
mp 1016 12951 1958
subst 12899 736 64 12949 12952
mp 12875 12947 12953
mp 12810 12954 1958
mp 398 12871 12955
intro 12956
dne 12957
mp 402 1958 12958
intro 12959
mp 402 1958 1958
intro 12961
mp 12810 12960 12962
intro 12963
dne 12964
= 739 1417
imp 12966 89
all 12967
imp 12968 89
spec 12967 1 1958
= 737 1
* 891 5
= 12972 1
* 127 770
= 12974 1
= 12974 394
refl 9622
law 12977
subst 12976 394 5 1958 12978
subst 12975 69 1017 1958 12979
= 1 12974
* 17 8676
* 127 8680
= 12983 1
* 9485 127
spec 9601 127 9602
* 70 127
* 163 142
= 12988 8029
refl 12987
law 12990
subst 12989 70 9485 9609 12991
= 1 12988
spec 9584 127 9614
subst 12993 12987 12982 12994 12991
subst 12984 12987 12985 12992 12995
subst 12984 12985 8164 12986 12996
subst 12976 394 8676 9072 12978
subst 12975 12982 8164 12997 12998
subst 12981 9622 8164 12999 12978
= 9642 1
spec 8415 1 8421
subst 13001 9622 12982 12998 13002
subst 13001 12982 8164 12997 13003
= 12972 64
refl 994
law 13006
subst 13005 839 1041 8581 13007
subst 12973 8507 8164 13004 13008
subst 12973 8164 9622 13000 13009
subst 12973 9622 1017 12980 13010
= 737 64
= 1 891
refl 839
law 13014
subst 13013 839 142 1958 13015
refl 772
law 13017
subst 13012 142 839 13016 13018
subst 12971 994 1017 13011 13019
mp 12806 12970 13020
intro 13021
mp 12969 1958 13022
intro 13023
gen 13024
mp 401 12965 13025
intro 13026
dne 13027
mp 12809 1958 13028
intro 13029
gen 13030
mp 809 12805 13031
intro 13032
dne 13033
mp 1012 1958 13034
intro 13035
gen 13036
mp 342 1958 13037
intro 13038
dne 13039
intro 13040
mp 343 1958 1958
intro 13042
intro 13043
mp 582 1958 13044
intro 13045
dne 13046
mp 343 13041 13047
intro 13048
mp 351 1958 1958
intro 13050
intro 13051
mp 582 1958 13052
intro 13053
dne 13054
mp 351 13049 13055
intro 13056
mp 583 13057 1958
mp 12658 1958 13058
intro 13059
gen 13060
mp 585 12654 13061
intro 13062
dne 13063
mp 550 1958 13064
intro 13065
spec 97 17 1958
subst 687 51 1 12560 13067
mp 550 1958 13068
intro 13069
mp 344 13066 13070
intro 13071
dne 13072
intro 13073
intro 13074
intro 13075
intro 13076
imp 12661 810
imp 1143 13078
imp 281 13079
imp 838 13080
spec 13081 1 1958
spec 4618 17 4619
mp 381 13083 1958
spec 4996 17 4997
mp 1459 13085 1958
mp 984 13084 13086
mp 627 13082 13087
intro 13088
gen 13089
mp 12639 13077 13090
intro 13091
gen 13092
intro 13093
gen 13094
mp 12648 12652 13095
mp 12626 12645 13096
gen 13097
mp 1151 12623 13098
intro 13099
imp 1083 402
imp 402 1083
imp 13102 89
imp 13101 13103
imp 687 1088
all 13105
imp 810 299
imp 343 13107
all 13108
= 59 161
imp 13110 89
all 13111
imp 13112 89
imp 13113 343
imp 343 13113
imp 13115 89
imp 13114 13116
imp 13117 89
imp 13109 13118
all 13119
spec 1114 5 1958
spec 13120 1 13121
spec 1112 17 13122
mp 12883 1958 1958
intro 13124
intro 13125
mp 12885 1958 13126
intro 13127
dne 13128
spec 12882 1 13129
mp 687 13130 1958
mp 344 13131 1958
subst 687 1 127 13132 1958
mp 797 1958 13133
intro 13134
dne 13135
intro 13136
intro 13137
gen 13138
mp 13106 13123 13139
mp 13101 1958 1958
intro 13141
intro 13142
mp 13104 13140 13143
intro 13144
dne 13145
mp 1083 13146 1958
intro 13147
intro 13148
mp 1128 1958 13149
subst 12723 59 64 9577 12720
imp 12894 12890
imp 12924 12920
all 13153
spec 1086 17 1958
spec 13154 1 13155
spec 13152 5 13156
mp 1126 1958 1958
mp 402 13157 13158
subst 12899 64 59 13151 13159
mp 1083 1958 13160
intro 13161
= 772 163
imp 13163 89
all 13164
imp 13165 89
imp 797 13166
spec 13154 5 13155
spec 13167 1 13168
mp 398 13169 1958
mp 1083 1958 13170
intro 13171
mp 1126 13162 13172
intro 13173
dne 13174
intro 13175
mp 1129 13150 13176
intro 13177
intro 13178
gen 13179
gen 13180
gen 13181
mp 1136 13100 13182
intro 13183
imp 1045 343
imp 343 1045
imp 13186 89
imp 13185 13187
= 59 8187
imp 13189 89
all 13190
imp 13191 89
imp 13192 550
imp 550 13192
imp 13194 89
imp 13193 13195
imp 13196 89
imp 13109 13197
imp 13113 687
imp 687 13113
imp 13200 89
imp 13199 13201
imp 13202 89
imp 1090 13203
all 13204
spec 1102 5 1958
spec 13205 17 13206
spec 13198 1 13207
mp 1106 13208 1958
mp 13185 1958 1958
intro 13210
intro 13211
mp 13188 13209 13212
intro 13213
dne 13214
subst 329 69 8185 9757 1958
mp 1045 13215 13216
intro 13217
mp 1107 1958 13218
spec 11880 17 11882
mp 343 13220 1958
subst 329 8185 69 12780 13221
intro 13222
mp 1108 13219 13223
intro 13224
intro 13225
gen 13226
gen 13227
gen 13228
mp 1115 13184 13229
intro 13230
= 59 163
imp 13232 89
all 13233
imp 13234 89
imp 550 1067
imp 343 13236
all 13237
imp 13238 89
imp 1063 13239
imp 13240 89
imp 13241 89
imp 97 13242
imp 13243 89
= 55 127
imp 13245 89
all 13246
imp 13247 89
imp 687 1067
imp 550 13249
all 13250
imp 13251 89
imp 13248 13252
imp 13253 89
imp 13254 89
imp 1063 13255
imp 13256 89
= 59 891
imp 13258 89
all 13259
imp 13260 89
* 142 51
= 59 13262
imp 13263 89
all 13264
imp 13265 89
imp 13261 13266
imp 13113 13267
imp 13257 13268
= 55 142
imp 13270 89
all 13271
imp 13272 89
imp 810 1067
imp 687 13274
all 13275
imp 13276 89
imp 13273 13277
imp 13278 89
imp 13279 89
imp 13248 13280
imp 13281 89
= 59 7527
imp 13283 89
all 13284
imp 13285 89
imp 1040 13286
imp 1045 13287
imp 13282 13288
all 13289
imp 1021 687
imp 810 13291
all 13292
imp 13293 89
imp 1012 13294
imp 13295 89
imp 13296 89
imp 1016 13297
imp 13298 89
imp 1035 1045
imp 1040 13300
imp 13299 13301
all 13302
all 13303
spec 1052 1 1958
spec 1051 5 13305
spec 13304 51 13306
spec 13290 17 13307
spec 13269 1 13308
spec 1078 1 1958
spec 1077 5 13310
mp 1090 13311 1958
mp 13244 13309 13312
= 9485 70
spec 13233 17 1958
= 1 163
refl 70
law 13317
subst 13316 70 9485 9609 13318
mp 13314 13315 13319
intro 13320
mp 13235 13313 13321
mp 1094 13322 1958
subst 329 7527 17 8376 13323
intro 13324
mp 1095 1958 13325
= 70 770
imp 13327 89
all 13328
imp 13329 89
imp 12658 13330
spec 1085 17 11881
spec 13331 5 13332
mp 550 13333 1958
intro 13334
mp 1096 13326 13335
intro 13336
intro 13337
gen 13338
gen 13339
gen 13340
mp 1103 13231 13341
intro 13342
= 772 839
imp 13344 89
all 13345
imp 13346 89
* 127 64
= 13348 69
spec 13345 64 1958
* 142 8185
= 13351 1
* 394 5
* 770 17
= 13354 9485
refl 13353
law 13356
subst 13355 394 17 1958 13357
= 1 13354
spec 8418 5 12846
subst 13359 13353 13348 13360 13357
subst 13352 13353 69 13358 13361
mp 13349 13350 13362
intro 13363
mp 13347 1958 13364
intro 13365
gen 13366
mp 397 1958 13367
intro 13368
dne 13369
intro 13370
gen 13371
gen 13372
gen 13373
mp 1087 13343 13374
intro 13375
spec 97 5 1958
mp 1063 1958 13377
spec 97 1 1958
mp 97 1958 13379
spec 1055 1 1958
spec 1054 51 13381
spec 13105 1 1958
mp 550 13383 1958
mp 343 13384 1958
mp 299 13382 13385
intro 13386
intro 13387
gen 13388
mp 1070 13380 13389
intro 13390
mp 1073 13378 13391
intro 13392
intro 13393
gen 13394
gen 13395
mp 1079 13376 13396
intro 13397
spec 92 5 1958
subst 402 5 1 1958 13399
intro 13400
gen 13401
gen 13402
mp 1056 13398 13403
intro 13404
* 127 1017
= 59 13406
imp 13407 89
all 13408
imp 13409 89
= 59 8299
imp 13411 89
all 13412
imp 13413 89
* 142 1417
= 59 13415
imp 13416 89
all 13417
imp 13418 89
* 142 1017
= 59 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 343
imp 13419 13425
all 13426
imp 13427 89
imp 13414 13428
imp 13429 89
imp 13430 89
imp 13410 13431
imp 13432 89
imp 13433 89
all 13434
* 736 1562
= 59 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 688
all 13441
imp 13442 89
imp 343 13443
imp 13444 89
imp 13445 89
imp 13419 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
spec 992 8680 1958
spec 13451 8162 13452
= 70 8187
imp 13454 89
all 13455
imp 13456 89
= 394 8299
imp 13458 89
all 13459
imp 13460 89
= 394 13406
imp 13462 89
all 13463
imp 13464 89
mp 13430 1958 1958
intro 13466
intro 13467
mp 13432 1958 13468
intro 13469
dne 13470
mp 13427 1958 1958
intro 13472
intro 13473
mp 13429 13471 13474
intro 13475
dne 13476
spec 13426 17 13477
= 1031 1031
spec 13463 736 1958
refl 1031
law 13481
mp 13479 13480 13482
intro 13483
mp 13465 13478 13484
= 1036 1036
spec 13459 142 1958
refl 1036
law 13488
mp 13486 13487 13489
intro 13490
mp 13461 13485 13491
= 394 7352
imp 13493 89
all 13494
imp 13495 89
= 70 7352
imp 13497 89
all 13498
imp 13499 89
imp 402 12899
imp 797 13501
imp 329 12929
imp 12924 13503
all 13504
spec 406 17 1958
spec 13505 5 13506
spec 13502 8187 13507
= 394 13420
imp 13509 89
all 13510
imp 13511 89
= 394 13415
imp 13513 89
all 13514
imp 13515 89
* 736 1417
= 59 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 550
imp 13440 13522
= 70 13420
imp 13524 89
all 13525
imp 13526 89
all 13523
imp 13528 89
imp 13527 13529
= 70 13415
imp 13531 89
all 13532
imp 13533 89
imp 13530 89
imp 13535 89
imp 13534 13536
mp 13535 1958 1958
intro 13538
intro 13539
mp 13537 1958 13540
intro 13541
dne 13542
mp 13528 1958 1958
intro 13544
intro 13545
mp 13530 13543 13546
intro 13547
dne 13548
spec 13523 17 13549
mp 13516 13550 1958
mp 13512 13551 1958
mp 398 13508 13552
= 59 7371
imp 13554 89
all 13555
imp 13556 89
* 12210 1
= 13558 737
imp 13559 89
all 13560
imp 13561 89
imp 329 13562
* 1017 17
* 13564 1
= 13565 8010
imp 13566 89
all 13567
imp 13568 89
imp 329 13569
all 13570
spec 1001 127 1958
spec 13571 1 13572
spec 13563 142 13573
imp 6049 1021
imp 9225 13575
= 739 1017
imp 13577 89
all 13578
imp 13579 89
all 13576
imp 13581 89
imp 13580 13582
imp 13583 89
imp 13584 89
imp 12969 13585
mp 13584 1958 1958
intro 13587
intro 13588
mp 13586 1958 13589
intro 13590
dne 13591
mp 13581 1958 1958
intro 13593
intro 13594
mp 13583 13592 13595
intro 13596
dne 13597
spec 13576 1 13598
= 8416 13415
imp 13600 89
all 13601
imp 13602 89
imp 944 89
= 142 0
imp 13605 89
imp 13562 329
imp 13606 13607
= 736 0
imp 13609 89
imp 13569 329
imp 13610 13611
all 13612
spec 1007 127 1958
spec 13613 1 13614
spec 13608 1017 13615
mp 13604 13616 1958
= 1 770
refl 394
law 13619
subst 13618 394 5 1958 13620
mp 13534 1958 1958
intro 13622
intro 13623
mp 13537 1958 13624
intro 13625
dne 13626
subst 13440 5 394 13621 13627
mp 13603 13617 13628
mp 6049 13599 13629
= 8416 13420
imp 13631 89
all 13632
imp 13633 89
spec 13608 736 13615
mp 13604 13635 1958
mp 13527 1958 1958
intro 13637
intro 13638
mp 13530 13543 13639
intro 13640
dne 13641
subst 13521 5 394 13621 13642
mp 13634 13636 13643
mp 1021 13630 13644
mp 810 13574 13645
subst 13557 394 5 1958 13646
mp 13500 13553 13647
mp 13496 1958 13648
intro 13649
gen 13650
mp 401 13492 13651
intro 13652
dne 13653
mp 13457 1958 13654
intro 13655
gen 13656
mp 13435 13453 13657
intro 13658
dne 13659
mp 1045 1958 13660
intro 13661
= 1 1041
= 8676 0
spec 49 17 1958
subst 13664 0 5 12609 13665
refl 8185
law 13667
subst 13663 8185 0 13666 13668
spec 102 1 1958
subst 329 0 8185 13669 13670
mp 1045 1958 13671
intro 13672
mp 373 13662 13673
intro 13674
dne 13675
intro 13676
intro 13677
intro 13678
gen 13679
gen 13680
gen 13681
gen 13682
gen 13683
mp 1053 13405 13684
intro 13685
spec 396 1 1958
= 142 208
imp 13688 89
all 13689
spec 213 127 1958
mp 13604 13691 1958
= 163 17
* 163 208
= 13694 235
* 161 208
* 127 208
= 13696 13697
= 161 127
imp 13698 13699
* 12022 208
= 13701 236
= 12022 5
imp 13702 13703
all 13704
spec 244 163 1958
spec 13705 17 13706
spec 13700 1 13707
= 10417 394
* 161 736
= 13710 1
* 736 142
* 13712 17
= 13713 1
spec 8040 17 8041
subst 13714 161 1036 13715 1958
= 1 13713
* 7352 17
= 13718 1
* 142 1031
= 13720 1
* 8162 142
spec 10407 142 10408
= 13710 7354
refl 12988
law 13725
subst 13724 163 8162 8917 13726
= 1 13710
spec 10419 142 10420
subst 13728 12988 12983 13729 13726
subst 13721 12988 13722 13727 13730
subst 13721 13722 8188 13723 13731
* 142 12210
= 13733 772
spec 8040 5 8041
refl 12974
law 13736
subst 13734 770 8680 13735 13737
= 8007 8060
spec 8892 142 8893
spec 13739 5 13740
subst 13719 12974 12983 13738 13741
subst 13719 12983 8188 13732 13742
= 13713 9485
spec 8040 127 8041
refl 12972
law 13746
subst 13744 891 8187 13745 13747
subst 13714 9642 8188 13743 13748
subst 13717 12972 8188 13749 13747
subst 13711 13722 8188 13723 13727
subst 13711 8188 12972 13750 13751
subst 13711 12972 1036 13716 13752
subst 13709 142 208 1958 13753
mp 13695 13708 13754
mp 13693 1958 13755
intro 13756
gen 13757
mp 13690 13692 13758
intro 13759
dne 13760
mp 326 13687 13761
intro 13762
mp 398 1958 13763
intro 13764
gen 13765
mp 997 1958 13766
intro 13767
dne 13768
intro 13769
intro 13770
gen 13771
gen 13772
gen 13773
mp 1008 13686 13774
intro 13775
= 8889 161
imp 13777 89
all 13778
imp 13779 89
spec 13778 1 1958
* 142 163
= 13782 772
refl 9897
law 13784
subst 13783 70 5 1958 13785
= 1 13782
= 13782 1
* 127 9485
* 142 8162
= 13790 1
* 1 839
* 5 891
= 13793 59
refl 13792
law 13795
subst 13794 839 1041 8581 13796
* 8676 17
spec 8904 17 8905
* 394 17
* 770 127
= 13801 8676
refl 13800
law 13803
subst 13802 394 8676 9072 13804
= 1 13801
spec 8418 17 12846
subst 13806 13800 13789 13807 13804
subst 13791 13800 13798 13805 13808
subst 13791 13798 13792 13799 13809
subst 13791 13792 8164 13797 13810
subst 13783 70 9485 9609 13785
subst 13788 13789 8164 13811 13812
subst 13787 9897 8164 13813 13785
subst 12973 8164 9897 13814 13009
subst 12973 9897 163 13786 13815
mp 995 13781 13816
intro 13817
mp 13780 1958 13818
intro 13819
gen 13820
mp 328 1958 13821
intro 13822
dne 13823
intro 13824
gen 13825
gen 13826
gen 13827
mp 1002 13776 13828
intro 13829
imp 810 688
all 13831
imp 13832 89
imp 343 13833
imp 13834 89
imp 13835 89
imp 687 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 9188 13841
imp 1736 987
all 13843
spec 990 5 1958
spec 13844 5 13845
spec 13842 1 13846
mp 5924 13847 5926
gen 13848
gen 13849
mp 993 13830 13850
intro 13851
= 25 457
imp 13853 89
all 13854
imp 13855 89
imp 13856 987
all 13857
all 13858
imp 990 13859
all 13860
= 25 0
imp 13862 89
all 13863
imp 13864 89
imp 13865 987
all 13866
all 13867
ind 990
imp 550 594
all 13870
imp 13871 89
imp 92 13872
imp 13873 89
imp 13874 89
imp 343 13875
imp 13876 89
spec 985 1 1958
= 70 17
imp 13879 89
all 13880
imp 13881 89
imp 550 550
imp 343 13883
all 13884
imp 13885 89
imp 13882 13886
imp 13887 89
imp 13888 89
imp 329 13889
imp 13890 89
spec 592 5 1958
mp 13865 13892 1958
subst 555 5 0 13893 4137
spec 602 1 1958
subst 13891 0 5 13894 13895
mp 13877 13878 13896
intro 13897
intro 13898
gen 13899
gen 13900
mp 13868 13869 13901
imp 642 345
= 649 17
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 627 13908
imp 13909 89
imp 648 13910
imp 13911 89
imp 13903 13912
imp 13913 89
imp 13914 89
all 13915
spec 682 1 1958
spec 681 5 13917
imp 974 89
all 13919
imp 13920 89
imp 827 89
all 13922
imp 6123 987
imp 3210 987
all 13925
spec 13926 1 1958
spec 13924 17 13927
spec 246 127 3326
spec 10063 457 10064
mp 13911 1958 1958
intro 13931
intro 13932
mp 13913 1958 13933
intro 13934
dne 13935
imp 12709 89
= 2 127
imp 13938 89
all 13939
imp 13940 89
spec 2097 17 2098
spec 112 17 1958
mp 13941 13942 13943
subst 206 0 17 1958 2103
mp 642 1958 13945
intro 13946
mp 13937 13944 13947
mp 648 13936 13948
mp 627 1958 1958
intro 13950
intro 13951
mp 13909 13949 13952
intro 13953
dne 13954
mp 627 13930 13955
mp 1984 13956 1958
mp 1784 13929 13957
mp 1291 13928 13958
imp 1021 811
all 13960
imp 13961 89
imp 687 13962
imp 13963 89
imp 13964 89
imp 810 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
spec 13968 1 1958
imp 13605 1753
+ 739 127
= 13973 142
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 890 13978
imp 13979 89
imp 2065 13980
imp 13981 89
imp 13972 13982
imp 13983 89
imp 1021 343
imp 687 13985
all 13986
imp 13987 89
imp 810 13988
imp 13989 89
imp 13990 89
imp 550 13991
imp 13992 89
imp 13993 13967
imp 13984 13994
imp 13609 1646
+ 8016 17
= 13997 736
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 1555 14002
imp 14003 89
imp 6045 14004
imp 14005 89
imp 13996 14006
imp 14007 89
imp 6049 343
imp 550 14009
all 14010
imp 14011 89
imp 1021 14012
imp 14013 89
imp 14014 89
imp 343 14015
imp 14016 89
imp 6049 13985
all 14018
imp 14019 89
imp 810 14020
imp 14021 89
imp 14022 89
imp 1021 14023
imp 14024 89
imp 14017 14025
imp 14008 14026
all 14027
= 1017 0
imp 14029 945
+ 10709 17
= 14031 127
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 3173 14036
imp 14037 89
imp 9221 14038
imp 14039 89
imp 14030 14040
imp 14041 89
imp 9225 343
imp 550 14043
all 14044
imp 14045 89
imp 6049 14046
imp 14047 89
imp 14048 89
imp 343 14049
imp 14050 89
imp 9225 697
all 14052
imp 14053 89
imp 550 14054
imp 14055 89
imp 14056 89
imp 6049 14057
imp 14058 89
imp 14051 14059
imp 14042 14060
all 14061
all 14062
spec 979 127 1958
spec 14063 17 14064
spec 14028 5 14065
spec 13995 1 14066
mp 966 14067 1958
mp 827 14068 1958
mp 974 13971 14069
intro 14070
mp 13970 1958 14071
intro 14072
gen 14073
mp 13923 13959 14074
intro 14075
dne 14076
mp 13921 1958 14077
intro 14078
gen 14079
mp 13916 13918 14080
intro 14081
dne 14082
mp 987 1958 14083
intro 14084
subst 13891 0 5 12609 13895
mp 13877 13878 14086
intro 14087
mp 987 1958 14088
intro 14089
mp 373 14085 14090
intro 14091
dne 14092
intro 14093
gen 14094
gen 14095
intro 14096
gen 14097
mp 13861 13902 14098
mp 991 13852 14099
intro 14100
imp 810 13985
all 14102
imp 14103 89
imp 810 14104
imp 14105 89
imp 14106 89
imp 687 14107
imp 14108 89
imp 14109 13967
imp 1021 688
all 14111
imp 14112 89
imp 343 14113
imp 14114 89
imp 14115 89
imp 810 14116
imp 14117 89
imp 550 13985
all 14119
imp 14120 89
imp 810 14121
imp 14122 89
imp 14123 89
imp 343 14124
imp 14125 89
imp 14118 14126
all 14127
spec 708 17 1958
spec 14128 127 14129
spec 14110 1 14130
+ 142 739
= 748 14132
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
+ 142 8010
+ 736 8016
= 14140 14141
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 13993 14109
imp 14148 14149
* 1417 5
+ 736 14151
+ 127 10709
= 14152 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 810 14009
all 14161
imp 14162 89
imp 1021 14163
imp 14164 89
imp 14165 89
imp 687 14166
imp 14167 89
imp 14168 14017
imp 14160 14169
all 14170
+ 142 10720
+ 127 10742
= 14172 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 687 14043
all 14181
imp 14182 89
imp 6049 14183
imp 14184 89
imp 14185 89
imp 550 14186
imp 14187 89
imp 14188 14051
imp 14180 14189
all 14190
all 14191
spec 832 127 1958
spec 14192 5 14193
spec 14171 17 14194
spec 14150 1 14195
imp 13605 643
+ 739 5
= 14198 142
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
imp 900 14203
imp 14204 89
imp 2065 14205
imp 14206 89
imp 14197 14207
imp 14208 89
+ 17 8010
= 14210 14141
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 14209 14217
imp 372 1835
= 667 736
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 381 14224
imp 14225 89
imp 259 14226
imp 14227 89
imp 14219 14228
imp 14229 89
+ 1017 394
= 724 14231
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14230 14238
all 14239
spec 942 17 1958
spec 14240 127 14241
spec 14218 5 14242
mp 966 14243 1958
mp 14139 14196 14244
mp 827 14245 1958
mp 819 14131 14246
intro 14247
intro 14248
gen 14249
gen 14250
gen 14251
gen 14252
mp 980 14101 14253
intro 14254
imp 642 206
= 12028 142
imp 14257 89
imp 838 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 648 14263
imp 14264 89
imp 14256 14265
imp 14266 89
imp 14267 89
all 14268
= 628 736
imp 14270 89
imp 627 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 259 14276
imp 14277 89
imp 857 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
spec 865 17 1958
spec 14283 5 14284
+ 736 772
= 771 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
spec 14291 1 1958
+ 5 70
* 17 0
+ 127 14296
= 14295 14297
spec 934 0 1958
= 724 1
= 11988 1
* 127 0
+ 142 14302
= 1 14303
= 14303 1
= 14303 143
mul0 17
law 14307
refl 14297
law 14309
subst 14306 14296 0 14308 14310
subst 14305 8539 127 8543 14311
subst 14304 14297 127 14312 14310
imp 642 1738
= 12115 142
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 1612 14319
imp 14320 89
imp 648 14321
imp 14322 89
imp 14314 14323
imp 14324 89
imp 944 372
= 162 736
imp 14327 89
imp 900 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 950 14333
imp 14334 89
imp 14326 14335
imp 14336 89
imp 944 1835
+ 772 5
= 14339 736
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 838 14344
imp 14345 89
imp 950 14346
imp 14347 89
imp 14338 14348
imp 14349 89
imp 14350 14257
imp 14337 14351
imp 13605 372
= 12262 1017
imp 14354 89
imp 1932 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 2065 14360
imp 14361 89
imp 14353 14362
imp 14363 89
imp 13605 1645
= 14198 1017
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 900 14370
imp 14371 89
imp 2065 14372
imp 14373 89
imp 14365 14374
imp 14375 89
imp 14376 902
imp 14364 14377
all 14378
= 840 1417
imp 14380 89
imp 838 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 648 14386
imp 14387 89
imp 834 14388
imp 14389 89
imp 642 3174
= 649 1417
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 627 14396
imp 14397 89
imp 648 14398
imp 14399 89
imp 14391 14400
imp 14401 89
= 628 1017
imp 14402 14403
imp 14390 14404
all 14405
all 14406
spec 930 127 1958
spec 14407 17 14408
spec 14379 1 14409
spec 14352 5 14410
mp 14267 14411 1958
mp 14325 14412 1958
subst 14301 127 14297 14313 14413
+ 5 9485
spec 6853 9485 6854
= 724 25
refl 14295
law 14418
subst 14417 70 9485 9609 14419
subst 14300 14415 11977 14416 14420
subst 14300 11977 667 12096 14421
subst 14300 667 14297 14414 14422
mp 14298 14299 14423
intro 14424
mp 936 14294 14425
intro 14426
mp 14293 1958 14427
intro 14428
gen 14429
mp 14269 14285 14430
intro 14431
dne 14432
intro 14433
gen 14434
gen 14435
gen 14436
mp 943 14255 14437
intro 14438
imp 944 642
+ 891 1
= 14441 736
imp 14442 89
imp 900 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 950 14448
imp 14449 89
imp 14440 14450
imp 14451 89
imp 14350 844
imp 14452 14453
imp 950 14454
imp 14376 905
imp 14364 14456
imp 2065 14457
all 14458
imp 14403 89
imp 627 14460
imp 14461 89
imp 14402 14462
imp 14390 14463
imp 648 14464
all 14465
all 14466
spec 924 127 1958
spec 14467 17 14468
spec 14459 5 14469
spec 14455 1 14470
mp 648 14471 13948
mp 851 14472 1958
mp 660 14473 1958
mp 629 1958 1958
intro 14475
intro 14476
mp 631 14474 14477
intro 14478
dne 14479
mp 629 1958 14480
intro 14481
= 1352 1
mp 644 1958 1958
intro 14484
intro 14485
mp 659 1958 14486
intro 14487
dne 14488
mp 642 14489 1958
spec 3 1 1958
= 1352 13
= 839 1
* 0 5
spec 49 5 1958
= 839 9485
subst 14496 17 0 1958 12779
subst 14493 14494 0 14495 14497
refl 628
law 14499
subst 14492 69 0 14498 14500
subst 14483 2 1 14491 14501
subst 14483 1 127 14490 14502
mp 629 1958 14503
intro 14504
mp 1003 14482 14505
intro 14506
dne 14507
intro 14508
intro 14509
gen 14510
gen 14511
gen 14512
gen 14513
mp 931 14439 14514
intro 14515
mp 848 1958 1958
intro 14517
intro 14518
mp 850 1958 14519
intro 14520
dne 14521
mp 648 14522 1958
= 1352 142
imp 14524 89
imp 954 14525
imp 14526 89
= 955 736
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 954 14532
imp 14533 89
imp 890 14529
imp 14535 89
+ 13712 1
= 14537 1017
imp 14538 89
imp 1932 14539
imp 14540 89
imp 3368 1737
+ 891 5
= 14543 736
imp 14544 89
imp 1410 14545
imp 14546 89
+ 13712 17
= 14548 1017
imp 14549 89
imp 1859 14550
imp 14551 89
+ 737 1
= 14553 1017
imp 14554 89
imp 1932 14555
imp 14556 89
imp 3410 908
imp 14558 89
imp 14557 14559
imp 14552 14560
* 1017 736
+ 14562 127
= 14563 1417
imp 14564 89
imp 3343 14565
imp 14566 89
+ 8010 1
= 14568 1417
imp 14569 89
imp 3234 14570
imp 14571 89
imp 3992 3369
imp 14573 89
imp 14572 14574
imp 14567 14575
all 14576
* 1417 1017
+ 14578 17
= 14579 1562
imp 14580 89
imp 5787 14581
imp 14582 89
+ 14151 1
= 14584 1562
imp 14585 89
imp 3254 14586
imp 14587 89
imp 3679 908
imp 14589 89
imp 14588 14590
imp 14583 14591
all 14592
all 14593
* 1562 127
+ 14595 17
= 14596 1595
imp 14597 89
imp 2591 14598
imp 14599 89
+ 10720 1
= 14601 1595
imp 14602 89
imp 1884 14603
imp 14604 89
imp 14605 910
imp 14600 14606
all 14607
all 14608
all 14609
= 892 1670
imp 14611 89
imp 890 14612
imp 14613 89
= 901 1670
imp 14615 89
imp 900 14616
imp 14617 89
imp 14618 910
imp 14614 14619
all 14620
all 14621
all 14622
all 14623
spec 917 736 1958
spec 14624 142 14625
spec 14610 127 14626
spec 14594 5 14627
spec 14577 1 14628
spec 14561 17 14629
mp 14547 14630 1958
mp 14536 14631 1958
mp 945 1958 1958
intro 14633
intro 14634
mp 14542 14632 14635
intro 14636
dne 14637
subst 14541 5 17 14638 1958
intro 14639
mp 890 1958 1958
mp 14528 14641 1958
intro 14642
mp 14536 14640 14643
mp 896 1958 14644
intro 14645
gen 14646
mp 14530 1958 14647
intro 14648
dne 14649
intro 14650
mp 14531 1958 1958
intro 14652
intro 14653
mp 14533 1958 14654
intro 14655
dne 14656
mp 14531 14651 14657
intro 14658
mp 954 1958 1958
intro 14660
intro 14661
mp 14533 1958 14662
intro 14663
dne 14664
mp 954 14659 14665
intro 14666
imp 944 1646
imp 950 14534
imp 14669 89
imp 14668 14670
mp 14669 1958 1958
intro 14672
intro 14673
mp 14671 1958 14674
intro 14675
dne 14676
mp 950 14677 1958
mp 14534 14667 14678
intro 14679
mp 841 1958 1958
intro 14681
intro 14682
mp 843 1958 14683
intro 14684
dne 14685
mp 841 14680 14686
intro 14687
mp 838 1958 1958
intro 14689
intro 14690
mp 843 1958 14691
intro 14692
dne 14693
mp 838 14688 14694
intro 14695
mp 844 14696 1958
mp 14527 1958 14697
intro 14698
gen 14699
mp 846 14523 14700
intro 14701
dne 14702
intro 14703
intro 14704
intro 14705
gen 14706
gen 14707
gen 14708
gen 14709
mp 925 14516 14710
intro 14711
= 736 208
imp 14713 89
all 14714
spec 604 142 1958
imp 1205 281
imp 7046 14717
spec 11800 183 11801
spec 14718 142 14719
imp 112 276
spec 190 0 1958
spec 14721 17 14722
mp 13941 14723 13943
mp 7042 14720 14724
intro 14641
intro 14726
mp 895 1958 14727
intro 14728
dne 14729
mp 890 14725 14730
mp 2065 14716 14731
= 250 6
imp 14733 89
all 14734
imp 14735 89
* 208 142
+ 14737 127
= 14738 1017
imp 14739 89
imp 14736 14740
imp 14741 89
* 208 17
+ 14743 5
= 14744 1017
imp 14745 89
imp 188 14746
imp 14747 89
= 1167 127
imp 14749 89
all 14750
imp 14751 89
imp 5627 3876
imp 5477 14753
spec 229 142 1958
spec 14754 17 14755
= 520 183
imp 14757 89
all 14758
imp 14759 89
+ 9140 17
= 14761 1417
+ 58 142
= 14763 1417
imp 14764 1291
imp 14762 14765
imp 14760 14766
= 250 457
imp 14768 89
all 14769
imp 14770 89
+ 10350 127
= 14772 1562
+ 10877 736
= 14774 1562
imp 14775 219
imp 14773 14776
imp 14771 14777
all 14778
= 2575 249
imp 14780 89
all 14781
imp 14782 89
+ 10203 142
= 14784 1595
= 1460 1595
imp 14786 219
imp 14785 14787
imp 14783 14788
all 14789
all 14790
= 873 2219
= 876 2219
imp 14793 219
imp 14792 14794
imp 871 14795
all 14796
all 14797
all 14798
all 14799
spec 885 1017 1958
spec 14800 1 14801
spec 6736 5 14802
spec 14791 127 14803
spec 14779 17 14804
spec 14767 142 14805
mp 188 14806 1958
mp 14745 14807 1958
mp 14739 14808 1958
mp 14752 14756 14809
= 2575 183
imp 14811 89
all 14812
imp 14813 89
+ 6872 142
= 14815 1417
+ 58 17
= 14817 1417
imp 14818 5627
imp 14816 14819
imp 14814 14820
= 2580 457
imp 14822 89
all 14823
imp 14824 89
+ 10350 736
= 14826 1562
+ 10877 127
= 14828 1562
imp 14829 219
imp 14827 14830
imp 14825 14831
all 14832
= 2614 249
imp 14834 89
all 14835
imp 14836 89
+ 10203 1017
= 14838 1595
imp 14839 14787
imp 14837 14840
all 14841
all 14842
spec 6736 127 14802
spec 14843 5 14844
spec 14833 142 14845
spec 14821 17 14846
mp 14736 14847 1958
mp 14739 14848 1958
mp 14745 14849 1958
mp 6978 14810 14850
mp 1208 1958 14851
+ 14737 5
= 14738 14853
= 6653 42
imp 14855 1208
spec 6659 5 6660
spec 14856 14737 14857
= 14815 1
= 1417 1
= 14761 14817
subst 1645 142 17 14851 6622
refl 14744
law 14863
subst 14861 17 142 14862 14864
= 1 14761
subst 14866 14744 1017 1958 14864
subst 14860 14744 14853 14865 14867
subst 14859 1017 14853 14868 1958
mp 14854 14858 14869
mp 906 14852 14870
intro 14871
intro 14872
mp 14745 1958 1958
intro 14874
intro 14875
mp 14747 1958 14876
intro 14877
dne 14878
mp 14745 14873 14879
intro 14880
mp 188 1958 1958
intro 14882
intro 14883
mp 14747 1958 14884
intro 14885
dne 14886
mp 188 14881 14887
intro 14888
= 12119 1417
imp 14890 89
imp 1188 14891
imp 14892 89
subst 14893 736 208 1958 1958
mp 14748 14889 14894
intro 14895
mp 14739 1958 1958
intro 14897
intro 14898
mp 14741 1958 14899
intro 14900
dne 14901
mp 14739 14896 14902
intro 14903
mp 14736 1958 1958
intro 14905
intro 14906
mp 14741 1958 14907
intro 14908
dne 14909
mp 14736 14904 14910
intro 14911
+ 7354 142
= 14913 1417
imp 14914 89
imp 3353 14915
imp 14916 89
subst 14917 736 208 1958 1958
mp 14742 14912 14918
mp 1211 1958 14919
intro 14920
gen 14921
mp 14715 14732 14922
intro 14923
dne 14924
intro 14925
intro 14926
gen 14927
gen 14928
gen 14929
gen 14930
gen 14931
gen 14932
mp 918 14712 14933
intro 14934
s 6664
+ 14936 1
= 14937 6664
imp 14938 89
all 14939
imp 14940 89
spec 196 873 1958
+ 6679 1
= 14943 6664
imp 14944 89
all 14945
imp 14946 89
= 14937 6679
imp 14948 89
all 14949
imp 14950 89
* 1789 127
+ 14952 736
s 14953
+ 14954 1
+ 12328 142
= 14955 14956
imp 14957 89
all 14958
imp 14959 89
+ 14956 1
= 14961 5
imp 14962 89
all 14963
imp 14964 89
= 14955 5
imp 14966 89
all 14967
imp 14968 89
imp 14965 14969
imp 14960 14970
* 2193 142
+ 14972 1017
s 14973
+ 14974 1
= 14975 17
imp 14976 89
all 14977
imp 14978 89
= 14975 5
imp 14980 89
all 14981
imp 14982 89
imp 123 14983
imp 14979 14984
all 14985
s 873
spec 140 14987 1958
spec 14986 876 14988
spec 14971 873 14989
+ 6663 867
+ 14991 1
= 14992 6679
imp 14993 89
all 14994
imp 14995 89
= 14937 14991
imp 14997 89
all 14998
imp 14999 89
+ 14952 1789
= 14955 15001
imp 15002 89
all 15003
imp 15004 89
+ 15001 1
= 15006 5
imp 15007 89
all 15008
imp 15009 89
imp 15010 14969
imp 15005 15011
+ 872 249
spec 14986 15013 14988
spec 15012 876 15014
+ 6663 249
+ 15016 1
= 15017 14991
imp 15018 89
all 15019
imp 15020 89
= 14937 15016
imp 15022 89
all 15023
imp 15024 89
+ 14952 867
= 14955 15026
imp 15027 89
all 15028
imp 15029 89
+ 15026 1
= 15031 5
imp 15032 89
all 15033
imp 15034 89
imp 15035 14969
imp 15030 15036
+ 872 457
spec 14986 15038 14988
spec 15037 15013 15039
= 14987 15038
= 14936 1
imp 15042 14969
spec 125 14987 1958
spec 15043 15038 15044
= 1 15016
addS 872 127
law 15047
refl 15038
law 15049
subst 15046 15038 14987 15048 15050
mp 15041 15045 15051
mp 15025 15040 15052
= 12217 6663
imp 15054 89
all 15055
imp 15056 89
+ 14952 1
= 15058 14952
imp 15059 89
all 15060
imp 15061 89
+ 14952 5
= 15031 15063
imp 15064 89
all 15065
imp 15066 89
imp 3353 15067
imp 15062 15068
+ 14972 1
= 15070 14972
imp 15071 89
all 15072
imp 15073 89
+ 14972 17
+ 15075 1
+ 14972 5
= 15076 15077
imp 15078 89
all 15079
imp 15080 89
imp 123 15081
imp 15074 15082
all 15083
* 2244 736
+ 15085 1
= 15086 127
imp 15087 89
all 15088
imp 15089 89
+ 15085 17
+ 15091 1
= 15092 150
imp 15093 89
all 15094
imp 15095 89
imp 123 15096
imp 15090 15097
all 15098
all 15099
spec 159 872 1958
spec 15100 872 15101
spec 15084 457 15102
spec 15069 249 15103
spec 107 872 1958
mp 15057 15104 15105
mp 871 15106 1958
mp 15021 15053 15107
mp 15000 15015 15108
+ 5438 1
= 15110 6679
imp 15111 89
all 15112
imp 15113 89
= 14992 5438
imp 15115 89
all 15116
imp 15117 89
= 15006 12328
imp 15119 89
all 15120
imp 15121 89
= 12329 5
imp 15123 89
all 15124
imp 15125 89
imp 15126 15010
imp 15122 15127
+ 14972 2193
+ 15129 1
= 15130 17
imp 15131 89
all 15132
imp 15133 89
= 15130 5
imp 15135 89
all 15136
imp 15137 89
imp 123 15138
imp 15134 15139
all 15140
spec 140 15013 1958
spec 15141 875 15142
spec 15128 876 15143
* 867 183
+ 15145 1
= 15146 5438
imp 15147 89
all 15148
imp 15149 89
= 14992 15145
imp 15151 89
all 15152
imp 15153 89
* 1789 457
= 15006 15155
imp 15156 89
all 15157
imp 15158 89
+ 15155 1
= 15160 5
imp 15161 89
all 15162
imp 15163 89
imp 15164 15010
imp 15159 15165
* 249 6
spec 15141 15167 15142
spec 15166 875 15168
= 15013 15167
= 14991 1
imp 15171 15010
spec 125 15013 1958
spec 15172 15167 15173
= 1 15145
mulS 249 5
law 15176
refl 15167
law 15178
subst 15175 15167 15013 15177 15179
mp 15170 15174 15180
mp 15154 15169 15181
= 2575 867
imp 15183 89
all 15184
imp 15185 89
= 15160 4712
imp 15187 89
all 15188
imp 15189 89
imp 1188 15190
imp 3290 15191
= 12342 4739
imp 15193 89
all 15194
imp 15195 89
imp 123 15196
imp 3294 15197
all 15198
= 3909 127
imp 15200 89
all 15201
imp 15202 89
* 2244 17
+ 15204 1
= 15205 163
imp 15206 89
all 15207
imp 15208 89
imp 123 15209
imp 15203 15210
all 15211
all 15212
spec 172 249 1958
spec 15213 249 15214
spec 15199 6 15215
spec 15192 1 15216
spec 107 249 1958
mp 15186 15217 15218
mp 201 15219 1958
mp 15150 15182 15220
mp 15118 15144 15221
= 876 876
spec 15112 17 1958
mp 15223 15224 6786
intro 15225
mp 15114 15222 15226
mp 14996 15109 15227
mp 14951 14990 15228
= 876 873
= 6679 1
imp 15231 14965
spec 125 876 1958
spec 15232 873 15233
= 1 6664
refl 873
law 15236
subst 15235 873 736 1958 15237
subst 15231 736 873 15238 1958
mp 15230 15234 15239
mp 14947 15229 15240
mp 14941 14942 15241
intro 15242
imp 219 89
spec 423 1 1958
spec 422 5 15245
mp 15244 15246 1958
mp 201 15243 15247
intro 15248
dne 15249
intro 15250
intro 15251
intro 15252
gen 15253
gen 15254
gen 15255
gen 15256
gen 15257
gen 15258
mp 886 14935 15259
intro 15260
= 628 142
imp 15262 89
imp 627 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 281 15271
spec 640 5 1958
spec 15272 1 15273
mp 206 1958 12728
intro 15275
mp 2095 12708 15276
mp 281 15274 15277
imp 14269 89
imp 944 206
imp 905 89
all 15281
imp 15282 89
imp 950 15283
imp 15284 89
imp 15280 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
spec 15288 5 1958
imp 844 14452
imp 905 14364
all 15293
imp 14462 14390
all 15295
all 15296
spec 855 127 1958
spec 15297 17 15298
spec 15294 5 15299
spec 15292 1 15300
mp 632 15301 1958
mp 851 15291 15302
intro 15303
mp 15290 1958 15304
intro 15305
gen 15306
mp 634 1958 15307
intro 15308
dne 15309
mp 15279 1958 15310
intro 15311
gen 15312
mp 637 15278 15313
intro 15314
dne 15315
mp 864 1958 15316
intro 15317
= 0 0
imp 206 15319
+ 12715 1
= 15321 17
imp 15322 89
imp 381 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 281 15328
imp 15329 89
imp 15320 15330
imp 15331 89
spec 862 0 1958
intro 2103
mp 15320 1958 15334
dne 12583
intro 15336
mp 15329 15335 15337
intro 15338
mp 15332 15333 15339
intro 15340
mp 864 1958 15341
intro 15342
mp 207 15318 15343
intro 15344
dne 15345
gen 15346
gen 15347
mp 866 15261 15348
intro 15349
imp 201 281
imp 11863 15351
spec 11800 208 11801
spec 15352 17 15353
spec 14721 1 14722
mp 112 15355 2111
mp 276 15354 15356
mp 631 1958 13952
intro 15358
dne 15359
mp 627 15357 15360
mp 648 12710 15361
mp 12709 15362 2126
intro 15363
dne 15364
intro 15365
mp 834 1958 15366
spec 845 1 1958
mp 632 15368 1958
intro 15369
intro 15370
mp 848 15367 15371
intro 15372
intro 15373
gen 15374
gen 15375
gen 15376
gen 15377
mp 856 15350 15378
intro 15379
+ 127 69
+ 0 70
= 15381 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
spec 734 1 1958
spec 733 5 15390
+ 142 69
= 15392 15382
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
+ 142 70
= 15381 15400
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
+ 142 163
+ 736 394
= 15408 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
+ 736 163
+ 17 394
= 15417 15418
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
= 15408 15418
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15425 15432
imp 15416 15433
+ 736 770
= 15435 782
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
= 15435 773
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 780 15449
imp 15442 15450
all 15451
spec 768 1 1958
spec 767 5 15453
spec 15452 17 15454
spec 15434 0 15455
+ 127 70
= 15392 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
= 724 15409
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15425 15471
spec 792 1 1958
spec 791 17 15473
spec 15472 5 15474
= 70 736
imp 15476 89
all 15477
imp 15478 89
+ 736 8010
+ 17 8016
= 15480 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 15425
imp 15479 15489
= 394 1017
imp 15491 89
all 15492
imp 15493 89
+ 127 14151
+ 17 10709
= 15495 15496
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 780
imp 15494 15504
all 15505
spec 802 1 1958
spec 801 127 15507
spec 15506 17 15508
spec 15490 5 15509
mp 816 1958 1958
intro 15511
intro 15512
mp 818 1958 15513
intro 15514
dne 15515
mp 687 1958 1958
intro 15517
intro 15518
mp 815 15516 15519
intro 15520
dne 15521
mp 687 15510 15522
mp 747 15523 1958
mp 15464 15475 15524
mp 15407 15456 15525
spec 805 1 1958
spec 804 17 15527
mp 550 1958 1958
intro 15529
intro 15530
mp 818 1958 15531
intro 15532
dne 15533
mp 550 15528 15534
mp 15399 15526 15535
mp 15389 15391 15536
mp 343 1958 15537
mp 687 1958 15522
imp 1021 550
imp 810 15540
all 15541
imp 15542 89
imp 15479 15543
imp 15544 89
imp 15545 89
imp 12658 15546
mp 15545 1958 1958
intro 15548
intro 15549
mp 15547 1958 15550
intro 15551
dne 15552
mp 15542 1958 1958
intro 15554
intro 15555
mp 15544 15553 15556
intro 15557
dne 15558
spec 15541 1 15559
+ 736 69
= 15561 15382
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
spec 733 127 15390
= 15561 15400
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
+ 1017 163
= 15577 15409
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
= 15577 15418
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15425 15591
imp 15584 15592
+ 1417 770
= 15594 782
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
= 15594 773
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 780 15608
imp 15601 15609
all 15610
spec 767 127 15453
spec 15611 17 15612
spec 15593 0 15613
+ 736 70
= 15392 15615
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
spec 15472 127 15474
= 70 1017
imp 15624 89
all 15625
imp 15626 89
= 14152 15496
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15634 15425
imp 15627 15635
= 394 1417
imp 15637 89
all 15638
imp 15639 89
+ 127 10720
+ 17 10742
= 15641 15642
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 780
imp 15640 15650
all 15651
spec 801 142 15507
spec 15652 17 15653
spec 15636 127 15654
mp 810 15655 1958
+ 142 8016
= 15480 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
+ 1017 14151
= 15665 15496
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
+ 17 14151
+ 1017 10709
= 15673 15674
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15672 15681
+ 17 10720
= 15683 14173
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15649 15690
all 15691
spec 792 142 1958
spec 15692 127 15693
spec 15682 17 15694
mp 15664 15695 1958
mp 14148 15656 15696
mp 15622 15623 15697
mp 15576 15614 15698
mp 550 15528 1958
mp 15399 15699 15700
mp 15568 15569 15701
mp 687 15560 15702
mp 810 15703 1958
intro 15704
intro 15705
gen 15706
mp 821 15539 15707
intro 15708
mp 824 15538 15709
intro 15710
intro 15711
intro 15712
gen 15713
gen 15714
gen 15715
gen 15716
mp 833 15380 15717
intro 15718
+ 0 772
= 771 15720
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
+ 17 14302
= 15728 725
imp 15729 89
all 15730
imp 15731 89
spec 15725 0 1958
+ 5 14296
= 15734 15382
spec 15730 1 1958
= 15728 1
= 163 1
+ 0 163
= 1 15739
= 15739 1
+ 0 9485
spec 3 9485 1958
= 15739 2
refl 15382
law 15745
subst 15744 70 9485 9609 15746
subst 15741 15742 9485 15743 15747
subst 15740 15382 9485 15748 15746
subst 15738 9485 15382 15749 9609
subst 13316 70 5 1958 13318
subst 907 70 15382 15750 15751
= 15728 25
refl 15734
law 15754
subst 15753 14296 0 14308 15755
subst 15737 10096 5 10102 15756
subst 15737 5 15382 15752 15757
mp 15735 15736 15758
intro 15759
mp 15732 15733 15760
intro 15761
mp 15727 1958 15762
intro 15763
gen 15764
mp 328 1958 15765
intro 15766
dne 15767
intro 15768
gen 15769
gen 15770
mp 806 15719 15771
intro 15772
+ 127 8016
= 14140 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
+ 142 10709
= 14152 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
+ 1017 10720
+ 736 10742
= 15790 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
* 1417 839
+ 736 15799
= 15800 15782
imp 15801 89
all 15802
imp 15803 89
spec 15796 69 1958
* 1017 69
+ 142 15806
* 1017 70
+ 127 15808
= 15807 15809
spec 15802 70 1958
= 15800 1
* 13564 5
+ 142 15813
* 1417 127
* 15815 17
+ 736 15816
= 15817 1
+ 736 13564
= 15819 1
= 14140 1
+ 127 13565
* 15815 5
+ 142 15823
= 15824 1
* 1 7375
+ 15826 127
* 1417 163
+ 142 15828
= 1 15829
= 15829 1
+ 127 15826
spec 7929 15826 7930
= 15829 143
= 15828 1
* 1017 9485
* 1417 8162
= 15837 1
* 1 13564
* 5 15815
= 15840 59
spec 10710 17 10711
refl 15839
law 15843
subst 15841 13564 7375 15842 15844
* 7701 17
* 5 1417
* 15847 1
* 5 10709
= 15848 15849
spec 85 1017 8034
spec 15850 17 15851
* 8016 17
* 14151 127
= 15854 8676
spec 10710 1 10711
refl 15853
law 15857
subst 15855 8016 7701 15856 15858
= 1 15854
* 14151 1
* 1417 59
= 15861 15862
spec 10724 1 10725
spec 15863 17 15864
subst 15860 15853 15836 15865 15858
subst 15838 15853 15846 15859 15866
subst 15838 15846 15839 15852 15867
subst 15838 15839 15826 15845 15868
= 15828 10709
refl 15808
law 15871
subst 15870 70 9485 9609 15872
subst 15835 15836 15826 15869 15873
refl 15809
law 15875
subst 15834 15808 15826 15874 15876
subst 15831 15832 15827 15833 15877
subst 15830 15809 15827 15878 15876
= 15824 143
= 15823 1
* 7375 1
* 7885 5
= 15883 1
* 17 7701
* 127 15847
= 15886 1
* 9485 1017
spec 9601 1017 9602
* 70 1017
* 163 1417
= 15891 10278
refl 15890
law 15893
subst 15892 70 9485 9609 15894
= 1 15891
spec 9584 1017 9614
subst 15896 15890 15885 15897 15894
subst 15887 15890 15888 15895 15898
subst 15887 15888 15826 15889 15899
* 17 8016
* 127 14151
= 15902 394
refl 15901
law 15904
subst 15903 8016 7701 15856 15905
* 7885 1
* 127 10709
= 15907 15908
spec 8419 1017 8420
spec 15909 1 15910
subst 15884 15901 15885 15906 15911
subst 15884 15885 15826 15900 15912
= 15823 64
refl 13565
law 15915
subst 15914 13564 7375 15842 15916
subst 15881 15882 15826 15913 15917
refl 15822
law 15919
subst 15880 13565 15826 15918 15920
subst 15825 15832 15827 15833 15921
subst 15825 15827 15809 15879 15922
+ 142 64
= 14140 15924
= 1 15815
refl 13564
law 15927
subst 15926 13564 736 1958 15928
refl 740
law 15930
subst 15925 736 13564 15929 15931
subst 15821 15822 15809 15923 15932
subst 15820 740 15809 15933 1958
+ 736 9485
= 15817 15935
refl 15814
law 15937
subst 15936 13564 736 1958 15938
subst 15818 738 15809 15934 15939
* 5 7375
+ 15941 142
= 1 15817
+ 142 15941
spec 7705 15941 7706
= 15817 1167
= 15816 1
* 7375 5
* 7885 17
= 15949 1
* 17 7373
* 127 7441
= 15952 1
* 8185 1017
spec 9623 1017 9624
* 69 1017
* 839 1417
= 15957 10278
refl 15956
law 15959
subst 15958 69 8185 9757 15960
= 1 15957
spec 9898 1017 9899
subst 15962 15956 15951 15963 15960
subst 15953 15956 15954 15961 15964
subst 15953 15954 15941 15955 15965
* 17 8010
* 1417 17
* 127 15968
= 15969 394
spec 10710 5 10711
refl 15967
law 15972
subst 15970 8010 7373 15971 15973
spec 15909 5 15910
subst 15950 15967 15951 15974 15975
subst 15950 15951 15941 15966 15976
= 15816 9485
refl 15813
law 15979
subst 15978 13564 7375 15842 15980
subst 15947 15948 15941 15977 15981
subst 15946 15813 15941 15982 15938
subst 15818 15944 15942 15945 15983
subst 15943 15814 15942 15984 15938
= 15800 1167
= 15799 1
* 1017 8185
* 1417 1041
= 15989 1
* 5 13564
* 17 15815
= 15992 70
refl 15991
law 15994
subst 15993 13564 7375 15842 15995
* 7373 17
* 7441 1
* 17 10709
= 15998 15999
spec 9585 1017 9586
spec 16000 17 16001
* 8010 17
* 15968 127
= 16004 8676
refl 16003
law 16006
subst 16005 8010 7373 15971 16007
= 1 16004
* 15968 1
* 1417 70
= 16010 16011
spec 10724 5 10725
spec 16012 17 16013
subst 16009 16003 15988 16014 16007
subst 15990 16003 15997 16008 16015
subst 15990 15997 15991 16002 16016
subst 15990 15991 15941 15996 16017
= 15799 10709
refl 15806
law 16020
subst 16019 69 8185 9757 16021
subst 15987 15988 15941 16018 16022
refl 15807
law 16024
subst 15986 15806 15941 16023 16025
subst 15812 15944 15942 15945 16026
subst 15812 15942 15814 15985 16027
subst 15812 15814 15809 15940 16028
mp 15810 15811 16029
intro 16030
mp 15804 15805 16031
intro 16032
mp 15798 1958 16033
intro 16034
gen 16035
mp 743 1958 16036
intro 16037
dne 16038
mp 15789 1958 16039
intro 16040
gen 16041
mp 746 1958 16042
intro 16043
dne 16044
mp 15781 1958 16045
intro 16046
gen 16047
mp 796 1958 16048
intro 16049
dne 16050
intro 16051
intro 16052
gen 16053
gen 16054
gen 16055
gen 16056
mp 803 15773 16057
intro 16058
spec 14146 1 1958
= 773 771
spec 14134 5 1958
+ 142 12210
= 1 16063
refl 771
law 16065
subst 16064 771 773 1958 16066
mp 16061 16062 16067
intro 16068
mp 14136 16060 16069
intro 16070
mp 14148 1958 16071
intro 16072
gen 16073
mp 776 1958 16074
intro 16075
dne 16076
mp 14139 1958 16077
intro 16078
gen 16079
mp 779 1958 16080
intro 16081
dne 16082
intro 16083
gen 16084
gen 16085
gen 16086
mp 793 16059 16087
intro 16088
= 15480 15774
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
= 15665 15782
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
+ 1417 10720
= 16104 15791
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
* 1595 5
+ 1562 16112
* 1595 1
+ 1017 16114
= 16113 16115
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
* 1562 148
+ 1417 16123
= 16124 15791
imp 16125 89
all 16126
imp 16127 89
spec 16120 150 1958
* 1417 150
+ 1017 16130
* 1417 25
+ 142 16132
= 16131 16133
spec 16126 25 1958
= 16124 1
+ 1017 15815
+ 16137 14151
* 1562 142
+ 1417 16139
* 1562 17
+ 16140 16141
= 16142 1
+ 736 15968
+ 16144 14151
+ 1017 14595
+ 16146 16141
= 16147 1
+ 14152 15968
+ 1017 16141
+ 16150 14595
= 16151 1
+ 15782 15968
+ 736 10720
+ 16154 14595
= 16155 1
+ 7441 142
+ 10278 16157
* 1562 150
+ 736 16159
= 1 16160
= 16160 1
+ 10278 7441
+ 142 16163
* 5 1562
* 127 1562
+ 16165 16166
+ 736 16167
= 16168 1
+ 142 7441
+ 10278 16170
+ 736 16166
+ 16165 16172
+ 16165 1
= 16173 16174
spec 7705 7441 7706
refl 16171
law 16177
subst 16175 16170 16157 16176 16178
+ 736 16174
+ 16165 1167
= 16180 16181
+ 1017 8
+ 5 2604
= 16183 16184
all 16185
spec 34 142 1958
spec 16186 10278 16187
spec 16182 7441 16188
subst 16169 16171 16158 16179 16189
= 16160 1167
= 16159 1
* 1417 42
+ 5 127
* 1562 16194
= 16195 1
+ 10709 15968
+ 10720 14595
= 16198 1
+ 10278 15968
+ 16165 14595
= 16201 16174
* 1 1562
= 10742 16203
spec 66 1417 1958
spec 16204 17 16205
refl 16200
law 16207
subst 16202 15968 7441 16206 16208
+ 1 14595
= 16198 16210
spec 16204 1 16205
refl 16197
law 16213
subst 16211 10709 10278 16212 16214
subst 16199 16200 16163 16209 16215
* 1562 8
+ 10720 10742
= 16217 16218
* 1595 8
+ 16112 16114
= 16220 16221
all 16222
spec 74 1417 1958
spec 16223 1 16224
spec 16219 17 16225
subst 16196 16197 16163 16216 16226
= 16159 10742
spec 5741 1 5742
refl 16132
law 16230
subst 16228 25 42 16229 16231
subst 16192 16193 16163 16227 16232
refl 16133
law 16234
subst 16191 16132 16163 16233 16235
subst 16162 16164 16158 16190 16236
subst 16161 16133 16158 16237 16235
+ 10278 142
+ 16239 7441
+ 16165 736
+ 16241 16166
= 16242 1
+ 16241 1
= 16244 16181
* 17 1595
+ 16246 5
+ 16247 1
+ 16246 8
= 16248 16249
all 16250
spec 23 10278 1958
spec 16251 142 16252
spec 16245 7441 16253
subst 16243 16171 16158 16179 16254
+ 16239 15968
+ 16241 14595
= 16257 16244
refl 16256
law 16259
subst 16258 15968 7441 16206 16260
= 16155 16210
= 16154 1
+ 142 10278
spec 7705 10278 7706
= 16154 1167
refl 15782
law 16267
subst 16266 10709 10278 16212 16268
subst 16263 16264 16239 16265 16269
refl 16153
law 16271
subst 16262 15782 16239 16270 16272
subst 16156 16256 16240 16261 16273
subst 16156 16240 16158 16255 16274
subst 16156 16158 16133 16238 16275
= 16151 16210
refl 16149
law 16278
subst 16277 14152 15782 1958 16279
subst 16152 16153 16133 16276 16280
+ 7441 736
+ 15847 16282
= 1 16151
+ 15847 736
+ 16285 7441
* 17 1562
+ 16287 1017
+ 16288 16166
= 16289 1
+ 736 7441
+ 15847 16291
+ 1017 16166
+ 16287 16293
+ 16287 1
= 16294 16295
spec 7635 7441 7636
refl 16292
law 16298
subst 16296 16291 16282 16297 16299
+ 16288 1
+ 16287 2604
= 16301 16302
* 127 1595
+ 16304 5
+ 16305 1
+ 16304 8
= 16306 16307
all 16308
spec 23 15847 1958
spec 16309 736 16310
spec 16303 7441 16311
subst 16290 16292 16283 16300 16312
+ 16285 15968
+ 16288 14595
= 16315 16301
refl 16314
law 16317
subst 16316 15968 7441 16206 16318
= 16150 1
+ 736 15847
spec 7635 15847 7636
= 16150 2604
spec 16204 5 16205
refl 14152
law 16325
subst 16323 14151 15847 16324 16326
subst 16320 16321 16285 16322 16327
subst 16277 14152 16285 16328 16279
subst 16152 16314 16286 16319 16329
subst 16152 16286 16283 16313 16330
subst 16284 16149 16283 16331 16279
+ 16282 15847
+ 16166 1017
+ 16334 16287
= 16335 1
+ 7441 16285
+ 16166 16295
+ 16166 1
+ 16287 16339
= 16338 16340
* 142 1595
+ 16342 8
+ 16342 1
+ 5 16344
= 16343 16345
all 16346
spec 34 7441 1958
spec 16347 15847 16348
spec 16341 736 16349
+ 7441 16321
+ 1017 16287
+ 16166 16352
= 16353 16339
refl 16351
law 16355
subst 16354 16321 16285 16322 16356
+ 16334 1
+ 16166 2604
= 16358 16359
+ 16342 5
+ 16361 1
= 16362 16343
all 16363
spec 23 7441 1958
spec 16364 736 16365
spec 16360 15847 16366
subst 16336 16351 16337 16357 16367
subst 16336 16337 16283 16350 16368
+ 16282 14151
+ 16334 16141
= 16371 16358
refl 16370
law 16373
subst 16372 14151 15847 16324 16374
+ 1 16141
= 16147 16376
= 16146 1
= 16146 2604
refl 16144
law 16380
subst 16379 15968 7441 16206 16381
subst 16378 16291 16282 16297 16382
refl 16145
law 16384
subst 16377 16144 16282 16383 16385
subst 16148 16370 16333 16375 16386
subst 16148 16333 16283 16369 16387
subst 16148 16283 16149 16332 16388
subst 16148 16149 16133 16281 16389
= 16142 16376
refl 16138
law 16392
subst 16391 16137 16144 1958 16393
subst 16143 16145 16133 16390 16394
+ 7885 1017
+ 15847 16396
= 1 16142
+ 16396 15847
* 142 1562
+ 16400 1417
+ 16401 16287
= 16402 1
+ 15847 1017
+ 7885 16404
+ 16400 16295
+ 16400 1
+ 16287 16407
= 16406 16408
* 736 1595
+ 16410 8
+ 16410 1
+ 5 16412
= 16411 16413
all 16414
spec 34 7885 1958
spec 16415 15847 16416
spec 16409 1017 16417
+ 1017 15847
+ 7885 16419
+ 1417 16287
+ 16400 16421
= 16422 16407
+ 1 1417
= 2609 16424
spec 15 1017 1958
spec 16425 15847 16426
refl 16420
law 16428
subst 16423 16419 16404 16427 16429
+ 16401 1
+ 16400 2609
= 16431 16432
+ 16410 5
+ 16434 1
= 16435 16411
all 16436
spec 23 7885 1958
spec 16437 1017 16438
spec 16433 15847 16439
subst 16403 16420 16405 16430 16440
subst 16403 16405 16397 16418 16441
+ 16396 14151
+ 16401 16141
= 16444 16431
refl 16443
law 16446
subst 16445 14151 15847 16324 16447
= 16140 1
+ 1017 7885
spec 16425 7885 16426
= 16140 2609
spec 16204 127 16205
refl 16137
law 16454
subst 16452 15815 7885 16453 16455
subst 16449 16450 16396 16451 16456
subst 16391 16137 16396 16457 16393
subst 16143 16443 16399 16448 16458
subst 16143 16399 16397 16442 16459
subst 16398 16138 16397 16460 16393
+ 15847 7885
+ 1017 16462
+ 16287 16400
+ 1417 16464
= 16465 1
+ 15847 16450
+ 1417 16400
+ 16287 16468
= 16469 16295
refl 16467
law 16471
subst 16470 16450 16396 16451 16472
+ 1417 16295
+ 16287 2609
= 16474 16475
+ 1562 8
+ 5 2677
= 16477 16478
all 16479
spec 34 1017 1958
spec 16480 15847 16481
spec 16476 7885 16482
subst 16466 16467 16397 16473 16483
= 16124 2609
= 16123 1
* 1417 16194
+ 17 142
* 1562 16488
= 16489 1
+ 14151 15815
+ 16141 16139
= 16492 1
+ 15847 15815
+ 16287 16139
= 16495 16295
refl 16494
law 16497
subst 16496 15815 7885 16453 16498
+ 1 16139
= 16492 16500
refl 16491
law 16502
subst 16501 14151 15847 16324 16503
subst 16493 16494 16462 16499 16504
* 1562 25
+ 16141 10742
= 16506 16507
spec 16223 5 16224
spec 16508 127 16509
subst 16490 16491 16462 16505 16510
= 16123 10742
spec 7929 5 7930
refl 16130
law 16514
subst 16512 150 16194 16513 16515
subst 16486 16487 16462 16511 16516
refl 16131
law 16518
subst 16485 16130 16462 16517 16519
subst 16136 16463 16397 16484 16520
subst 16136 16397 16138 16461 16521
subst 16136 16138 16133 16395 16522
mp 16134 16135 16523
intro 16524
mp 16128 16129 16525
intro 16526
mp 16122 1958 16527
intro 16528
gen 16529
mp 15785 1958 16530
intro 16531
dne 16532
mp 16111 1958 16533
intro 16534
gen 16535
mp 15788 1958 16536
intro 16537
dne 16538
mp 16103 1958 16539
intro 16540
gen 16541
mp 743 1958 16542
intro 16543
dne 16544
mp 16096 1958 16545
intro 16546
gen 16547
mp 746 1958 16548
intro 16549
dne 16550
intro 16551
intro 16552
gen 16553
gen 16554
gen 16555
gen 16556
mp 769 16089 16557
intro 16558
+ 127 161
= 772 16560
imp 16561 89
all 16562
imp 16563 89
= 772 161
imp 16565 89
all 16566
imp 16567 89
= 739 5545
imp 16569 89
all 16570
imp 16571 89
= 739 142
imp 16573 89
all 16574
imp 16575 89
imp 16572 16576
imp 12929 16577
= 8016 5
imp 16579 89
all 16580
imp 16581 89
= 8016 18
imp 16583 89
all 16584
imp 16585 89
= 8016 17
imp 16587 89
all 16588
imp 16589 89
imp 16586 16590
imp 16582 16591
all 16592
spec 722 127 1958
spec 16593 17 16594
spec 16578 163 16595
= 163 163
spec 16566 5 1958
refl 163
law 16599
mp 16597 16598 16600
intro 16601
mp 16568 16596 16602
= 394 724
spec 16562 1 1958
= 770 1
= 1 16560
refl 724
law 16608
subst 16607 724 725 1958 16609
+ 0 770
= 1 16611
= 16611 1
+ 0 8676
spec 3 8676 1958
= 16611 2
refl 725
law 16617
subst 16616 394 8676 9072 16618
subst 16613 16614 8676 16615 16619
subst 16612 725 8676 16620 16618
subst 16606 8676 725 16621 9072
subst 16606 725 724 16610 16622
mp 16604 16605 16623
intro 16624
mp 16564 16603 16625
mp 797 1958 16626
intro 16627
gen 16628
mp 728 1958 16629
intro 16630
dne 16631
mp 398 1958 16632
intro 16633
gen 16634
mp 731 1958 16635
intro 16636
dne 16637
intro 16638
gen 16639
gen 16640
mp 735 16559 16641
intro 16642
= 394 7482
imp 16644 89
all 16645
imp 16646 89
= 772 18
imp 16648 89
all 16649
imp 16650 89
imp 16651 12899
imp 12894 16652
= 739 18
imp 16654 89
all 16655
imp 16656 89
imp 16657 12929
imp 12924 16658
all 16659
spec 717 17 1958
spec 16660 1 16661
spec 16653 5 16662
mp 402 16663 1958
subst 12899 8 13 7740 1958
mp 16647 16664 16665
intro 16666
intro 16667
gen 16668
gen 16669
gen 16670
mp 723 16643 16671
intro 16672
+ 127 17
= 772 16674
imp 16675 89
all 16676
= 739 127
imp 16678 89
all 16679
imp 16680 89
+ 142 127
+ 16682 1
= 16683 142
imp 16684 89
all 16685
imp 16686 89
spec 102 142 1958
subst 16582 0 17 2126 16688
intro 16689
spec 592 17 1958
+ 127 142
+ 16692 1
+ 0 142
= 16693 16694
imp 16695 89
all 16696
imp 16697 89
+ 0 5
= 8251 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 2044
+ 1382 1
= 16705 18
imp 16706 89
all 16707
imp 16708 89
imp 16709 5730
all 16710
spec 181 17 1958
spec 16711 0 16712
spec 16704 127 16713
= 16683 16694
imp 16715 89
all 16716
imp 16717 89
= 16693 16682
imp 16719 89
all 16720
imp 16721 89
+ 142 736
+ 16723 1
+ 736 142
= 16724 16725
imp 16726 89
all 16727
imp 16728 89
+ 16725 1
= 16730 5
imp 16731 89
all 16732
imp 16733 89
= 16724 5
imp 16735 89
all 16736
imp 16737 89
imp 16734 16738
imp 16729 16739
+ 0 127
+ 736 1017
+ 16742 1
= 16743 17
imp 16744 89
all 16745
imp 16746 89
= 16743 5
imp 16748 89
all 16749
imp 16750 89
imp 123 16751
imp 16747 16752
all 16753
+ 17 127
spec 140 16755 1958
spec 16754 16674 16756
spec 16740 16741 16757
= 16755 16674
= 16692 1
imp 16760 16738
spec 125 16755 1958
spec 16761 16674 16762
= 1 16682
spec 7929 17 7930
refl 16674
law 16766
subst 16764 16674 16755 16765 16767
mp 16759 16763 16768
mp 16722 16758 16769
= 143 16694
imp 16771 89
all 16772
imp 16773 89
= 16730 736
imp 16775 89
all 16776
imp 16777 89
imp 1171 16734
imp 16778 16779
+ 1017 736
+ 16781 1
= 16782 17
imp 16783 89
all 16784
imp 16785 89
= 16782 5
imp 16787 89
all 16788
imp 16789 89
imp 123 16790
imp 16786 16791
all 16792
spec 140 16674 1958
spec 16793 127 16794
spec 16780 16741 16795
mp 16687 16796 1958
= 127 16741
spec 7025 16741 7026
= 1 16694
spec 3 127 1958
refl 16741
law 16802
subst 16800 16741 127 16801 16803
mp 16798 16799 16804
mp 16774 16797 16805
mp 16718 16770 16806
mp 16698 16714 16807
mp 2003 16691 16808
mp 642 16690 16809
intro 16810
= 14553 142
imp 16812 89
all 16813
imp 16814 89
= 16683 737
imp 16816 89
all 16817
imp 16818 89
= 16730 13564
imp 16820 89
all 16821
imp 16822 89
+ 13564 1
= 16824 5
imp 16825 89
all 16826
imp 16827 89
imp 16828 16734
imp 16823 16829
spec 16793 772 16794
spec 16830 127 16831
= 16674 772
= 16682 1
imp 16834 16734
spec 125 16674 1958
spec 16835 772 16836
= 1 737
subst 16838 772 16674 1958 13018
mp 16833 16837 16839
mp 16819 16832 16840
= 12262 142
imp 16842 89
all 16843
imp 16844 89
= 14553 12210
imp 16846 89
all 16847
imp 16848 89
= 16824 12228
imp 16850 89
all 16851
imp 16852 89
= 12274 5
imp 16854 89
all 16855
imp 16856 89
imp 16857 16828
imp 16853 16858
+ 15815 1
= 16860 17
imp 16861 89
all 16862
imp 16863 89
= 16860 5
imp 16865 89
all 16866
imp 16867 89
imp 123 16868
imp 16864 16869
all 16870
spec 140 772 1958
spec 16871 770 16872
spec 16859 127 16873
= 1167 736
imp 16875 89
all 16876
imp 16877 89
= 2604 1017
imp 16879 89
all 16880
imp 16881 89
= 16824 8010
imp 16883 89
all 16884
imp 16885 89
imp 123 16886
imp 16882 16887
= 2609 1417
imp 16889 89
all 16890
imp 16891 89
+ 15968 1
= 16893 14151
imp 16894 89
all 16895
imp 16896 89
imp 123 16897
imp 16892 16898
all 16899
= 2677 127
imp 16901 89
all 16902
imp 16903 89
+ 16141 1
= 16905 163
imp 16906 89
all 16907
imp 16908 89
imp 123 16909
imp 16904 16910
all 16911
all 16912
spec 172 142 1958
spec 16913 142 16914
spec 16900 1 16915
spec 16888 5 16916
spec 107 142 1958
mp 16878 16917 16918
imp 1227 1223
spec 221 5 1958
spec 16920 1 16921
mp 215 16922 1958
mp 219 16919 16923
mp 16849 16874 16924
= 770 127
= 12210 1
imp 16927 16857
spec 125 770 1958
spec 16928 127 16929
mp 16926 16930 1958
mp 16845 16925 16931
mp 16815 16841 16932
mp 16687 16811 16933
mp 16681 1958 16934
intro 16935
= 8016 142
imp 16937 89
all 16938
imp 16939 89
spec 16938 1 1958
= 14132 16682
= 8023 6653
= 8010 142
imp 16943 16944
+ 1 15968
= 16946 13
= 15968 5
imp 16947 16948
all 16949
spec 46 739 1958
spec 16950 127 16951
spec 16945 142 16952
= 15480 1
+ 12210 739
+ 12228 8010
= 16956 1
* 736 25
* 1017 150
= 16959 1
= 16959 8016
refl 16958
law 16962
subst 16961 25 5 1958 16963
subst 16960 737 16682 1958 16964
= 1 16959
* 1017 128
+ 12228 8016
= 16967 16968
* 1417 8
+ 14151 10709
= 16970 16971
all 16972
spec 74 736 1958
spec 16973 17 16974
spec 16969 1 16975
subst 16966 16958 16955 16976 16963
subst 16957 16958 16682 16965 16977
= 15480 8023
= 1 12228
refl 12210
law 16981
subst 16980 12210 142 1958 16982
refl 14132
law 16984
subst 16979 142 12210 16983 16985
subst 16954 16955 16682 16978 16986
mp 16942 16953 16987
mp 16678 16941 16988
intro 16989
mp 16940 1958 16990
intro 16991
gen 16992
mp 122 1958 16993
intro 16994
dne 16995
mp 16681 1958 16996
intro 16997
mp 215 16936 16998
intro 16999
dne 17000
mp 16681 1958 17001
intro 17002
gen 17003
mp 16677 1958 17004
intro 17005
dne 17006
mp 12894 1958 17007
intro 17008
gen 17009
mp 397 1958 17010
intro 17011
dne 17012
intro 17013
intro 17014
gen 17015
gen 17016
gen 17017
mp 718 16673 17018
intro 17019
mp 693 1958 1958
intro 17021
intro 17022
mp 695 1958 17023
intro 17024
dne 17025
mp 692 17026 13044
intro 17027
dne 17028
mp 343 1958 17029
mp 695 1958 15531
intro 17031
dne 17032
mp 550 1958 17033
imp 687 550
imp 810 17035
all 17036
imp 17037 89
imp 11875 17038
imp 17039 89
imp 17040 89
imp 12658 17041
mp 17040 1958 1958
intro 17043
intro 17044
mp 17042 1958 17045
intro 17046
dne 17047
mp 17037 1958 1958
intro 17049
intro 17050
mp 17039 17048 17051
intro 17052
dne 17053
spec 17036 1 17054
mp 687 17055 1958
mp 550 17056 1958
intro 17057
intro 17058
gen 17059
mp 699 17034 17060
intro 17061
mp 702 17030 17062
intro 17063
intro 17064
gen 17065
gen 17066
gen 17067
mp 709 17020 17068
intro 17069
imp 660 89
all 17071
imp 17072 89
imp 14350 89
all 17074
imp 17075 89
spec 17074 1 1958
imp 844 14350
imp 905 14376
all 17079
imp 14462 14402
all 17081
all 17082
spec 664 127 1958
spec 17083 17 17084
spec 17080 5 17085
spec 17078 1 17086
mp 632 17087 1958
mp 660 17077 17088
intro 17089
mp 17076 1958 17090
intro 17091
gen 17092
mp 634 1958 17093
intro 17094
dne 17095
mp 17073 1958 17096
intro 17097
gen 17098
mp 637 15278 17099
intro 17100
dne 17101
mp 681 1958 17102
intro 17103
imp 206 4475
+ 59 17
= 17106 17
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
imp 201 17111
imp 17112 89
imp 281 17113
imp 17114 89
imp 17105 17115
imp 17116 89
spec 679 5 1958
mp 17105 1958 4482
mp 17114 17119 15337
intro 17120
mp 17117 17118 17121
intro 17122
mp 681 1958 17123
intro 17124
mp 207 17104 17125
intro 17126
dne 17127
gen 17128
gen 17129
mp 683 17070 17130
intro 17131
mp 644 1958 15366
mp 627 1958 15360
spec 651 5 1958
mp 631 1958 14477
intro 17136
dne 17137
mp 629 17135 17138
intro 17139
mp 653 17134 17140
intro 17141
intro 17142
mp 657 17133 17143
intro 17144
intro 17145
gen 17146
gen 17147
gen 17148
gen 17149
mp 665 17132 17150
intro 17151
imp 14263 89
all 17153
imp 17154 89
imp 14276 89
all 17156
imp 17157 89
+ 10877 5
= 17159 142
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
imp 4502 17164
imp 17165 89
imp 17166 89
all 17167
spec 622 1 1958
spec 621 17 17169
+ 10203 1
= 17171 736
imp 17172 89
imp 1784 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
= 12200 1017
imp 17182 89
imp 3325 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
spec 17189 1 1958
imp 1459 17161
imp 17193 89
spec 17176 5 1958
mp 17160 6830 1958
intro 17196
mp 17194 17195 17197
intro 17198
mp 17178 17192 17199
intro 17200
mp 17191 1958 17201
intro 17202
gen 17203
mp 17162 1958 17204
intro 17205
dne 17206
intro 17207
mp 17163 1958 1958
intro 17209
intro 17210
mp 17165 1958 17211
intro 17212
dne 17213
mp 17163 17208 17214
intro 17215
mp 4502 1958 1958
intro 17217
intro 17218
mp 17165 1958 17219
intro 17220
dne 17221
mp 4502 17216 17222
intro 17223
mp 17166 17224 1958
mp 17181 1958 17225
intro 17226
gen 17227
mp 17168 17170 17228
intro 17229
dne 17230
subst 17158 208 5 10893 17231
mp 17155 1958 17232
intro 17233
gen 17234
mp 211 10876 17235
intro 17236
dne 17237
intro 17238
gen 17239
gen 17240
mp 641 17152 17241
intro 17242
= 611 183
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
imp 609 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 621 17253
all 17254
= 17159 0
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 4502 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
ind 621
+ 58 0
= 17267 0
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
imp 276 17272
imp 17273 89
spec 17263 0 1958
* 208 0
+ 17276 0
= 17277 0
spec 17269 0 1958
* 6 0
+ 17280 0
= 17281 1
mul0 208
law 17283
add0 17276
law 17285
subst 17282 17276 0 17284 17286
mp 17278 17279 17287
intro 17288
mp 17271 11792 17289
intro 17290
mp 17274 17275 17291
intro 17292
mp 17265 17266 17293
+ 875 5
= 17295 457
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
imp 1784 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
mp 615 1958 1958
intro 17306
intro 17307
mp 617 1958 17308
intro 17309
dne 17310
+ 6667 5
= 17312 249
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 3325 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
= 6 457
imp 17323 89
s 183
+ 17325 1
= 17326 249
imp 17327 89
all 17328
imp 17329 89
+ 875 183
= 17331 457
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 17330 17336
imp 17337 89
spec 17320 6 1958
imp 10090 89
= 463 5
imp 17341 89
all 17342
imp 17343 89
imp 17340 17344
imp 1188 17345
spec 225 6 1958
spec 17346 457 17347
mp 2159 17348 1958
mp 17324 17349 1958
mp 17330 1958 17350
+ 610 6
= 17352 183
spec 17333 1 1958
+ 872 183
= 17355 1
s 611
s 6651
= 17358 208
refl 17357
law 17360
subst 17359 611 17 1958 17361
addS 610 5
law 17363
subst 17356 17357 183 17362 17364
mp 17353 17354 17365
intro 17366
mp 17335 17351 17367
intro 17368
mp 17338 17339 17369
intro 17370
mp 17322 1958 17371
intro 17372
+ 875 0
= 17374 457
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
imp 7046 17379
imp 17380 89
spec 17320 0 1958
spec 276 127 1958
mp 7046 1958 17383
* 457 208
+ 17385 0
= 17386 183
spec 17376 208 1958
+ 15167 0
= 17389 1
+ 610 457
= 15013 1
+ 64 1
+ 64 183
= 17393 17394
= 1 249
refl 6
law 17397
subst 11870 6 457 1958 17398
refl 457
law 17400
subst 17396 457 6 17399 17401
+ 58 6
refl 17403
law 17404
subst 17395 6 457 17402 17405
subst 17392 17352 183 17365 17406
mulS 457 1
law 17408
add0 17385
law 17410
subst 17390 17385 17391 17409 17411
subst 17390 17391 183 17407 17412
mp 17387 17388 17413
intro 17414
mp 17378 17384 17415
intro 17416
mp 17381 17382 17417
intro 17418
mp 17322 1958 17419
intro 17420
mp 17324 17373 17421
intro 17422
dne 17423
mp 17322 1958 17424
intro 17425
gen 17426
mp 614 17311 17427
intro 17428
dne 17429
intro 17430
mp 617 1958 6814
intro 17432
dne 17433
mp 609 17431 17434
mp 17305 1958 17435
intro 17436
gen 17437
mp 620 1958 17438
intro 17439
dne 17440
intro 17441
gen 17442
mp 17255 17294 17443
gen 17444
mp 623 17243 17445
intro 17446
spec 213 1 1958
mp 207 17448 12583
intro 17449
gen 17450
mp 605 17447 17451
intro 17452
mp 102 1958 13670
spec 92 1 1958
mp 92 1958 17455
intro 1958
intro 17457
gen 17458
mp 596 17456 17459
intro 17460
mp 599 17454 17461
intro 17462
gen 17463
mp 603 17453 17464
intro 17465
spec 229 1 1958
spec 228 0 17467
mp 591 17468 1958
mp 112 17469 2111
intro 17470
gen 17471
mp 593 17466 17472
intro 17473
imp 381 587
all 17475
all 17476
imp 4502 587
spec 17476 208 1958
spec 17478 1 17479
mp 12630 17480 12642
gen 17481
intro 17482
all 17478
imp 17476 17484
all 17485
imp 1995 587
all 17487
ind 17476
mp 17488 17489 9158
spec 392 1 1958
imp 12549 339
imp 281 17492
spec 225 51 1958
spec 17493 1 17494
mp 281 17495 15277
refl 51
law 17497
subst 299 51 1 1958 17498
mp 299 1958 17499
intro 17500
mp 12549 17496 17501
mp 339 17491 17502
mp 352 17503 1958
imp 351 551
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 627 587
spec 17510 1 1958
mp 381 17511 1958
mp 339 12552 1958
mp 12548 17513 12560
intro 17514
mp 344 17512 17515
imp 687 89
imp 351 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
spec 17520 1 1958
spec 12795 17 12797
mp 343 17524 1958
mp 11875 17525 1958
mp 550 13050 17526
intro 17527
mp 17506 17523 17528
intro 17529
intro 17530
mp 343 17531 13047
intro 17532
mp 351 17533 13055
intro 17534
mp 583 17535 1958
mp 17522 1958 17536
intro 17537
gen 17538
mp 585 17516 17539
intro 17540
dne 17541
intro 17542
mp 381 1958 1958
intro 17544
intro 17545
mp 383 1958 17546
intro 17547
dne 17548
mp 381 17543 17549
intro 17550
mp 383 1958 12555
intro 17552
dne 17553
mp 339 17551 17554
intro 17555
mp 384 1958 1958
intro 17557
intro 17558
mp 386 1958 17559
intro 17560
dne 17561
mp 384 17556 17562
intro 17563
mp 386 1958 13044
intro 17565
dne 17566
mp 343 17564 17567
intro 17568
mp 387 17569 1958
mp 17509 1958 17570
intro 17571
gen 17572
mp 389 17504 17573
intro 17574
dne 17575
mp 586 1958 17576
intro 17577
imp 92 89
imp 351 17579
imp 17580 89
spec 584 1 1958
mp 92 13050 17455
intro 17583
mp 17581 17582 17584
intro 17585
mp 586 1958 17586
intro 17587
mp 352 17578 17588
intro 17589
dne 17590
mp 586 1958 17591
intro 17592
* 334 1
= 17594 5
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 581 17599
imp 17600 89
spec 584 334 1958
mp 581 1958 1958
spec 102 334 1958
subst 17598 0 1 12581 17604
mp 17598 17603 17605
intro 17606
mp 17601 17602 17607
intro 17608
mp 586 1958 17609
intro 17610
mp 207 17593 17611
intro 17612
dne 17613
intro 17614
intro 17615
imp 838 587
spec 17617 1 1958
mp 627 17618 13087
intro 17619
gen 17620
mp 17476 17616 17621
intro 17622
gen 17623
intro 17624
gen 17625
mp 17486 17490 17626
mp 17477 17483 17627
mp 588 17474 17628
intro 17629
= 8 51
imp 17631 89
all 17632
imp 17633 89
imp 574 89
imp 17634 17635
imp 339 17636
all 17637
s 334
+ 17639 1
* 334 334
= 17640 17641
imp 17642 89
all 17643
imp 17644 89
= 17640 431
imp 17646 89
all 17647
imp 17648 89
imp 219 17635
imp 339 17650
all 17651
imp 17652 581
imp 17649 17653
imp 570 17654
spec 565 334 1958
spec 17655 51 17656
+ 334 0
= 17658 334
spec 568 0 1958
= 17658 1
+ 51 51
= 1 17662
= 17662 1
+ 51 0
s 17665
= 17666 208
add0 51
law 17668
refl 17666
law 17670
subst 17667 17665 51 17669 17671
addS 51 0
law 17673
subst 17664 17666 334 17672 17674
refl 17662
law 17676
subst 17663 17662 334 17675 17677
refl 334
law 17679
subst 575 334 17662 17678 17680
+ 17662 0
add0 17662
law 17683
= 17658 10128
refl 17658
law 17686
subst 17685 334 17662 17678 17687
subst 17661 17682 17662 17684 17688
subst 17661 17662 334 17681 17689
mp 17659 17660 17690
intro 17691
mp 570 17657 17692
+ 17639 51
= 17694 17641
spec 17643 51 1958
= 17694 1
+ 51 17662
+ 51 17698
= 1 17641
= 17641 1
* 17662 17662
= 17702 1
+ 17662 17662
+ 17662 1
= 17705 11360
spec 9532 51 9533
spec 17706 17662 17707
* 51 17662
+ 17709 17709
= 17710 1
+ 17662 17709
= 17712 17705
= 17709 1
+ 414 414
= 17715 1
+ 51 414
= 17717 255
refl 17717
law 17719
subst 17718 414 51 9671 17720
+ 1 414
= 17715 17722
refl 17715
law 17724
subst 17723 414 51 9671 17725
subst 17716 17717 17662 17721 17726
spec 9678 51 9679
subst 17714 17715 17662 17727 17728
refl 17712
law 17730
subst 17713 17709 17662 17729 17731
+ 1 17709
= 17710 17733
refl 17710
law 17735
subst 17734 17709 17662 17729 17736
subst 17711 17712 17704 17732 17737
* 17662 1
+ 55 55
= 17739 17740
spec 7695 51 7696
spec 17741 17662 17742
subst 17703 17710 17704 17738 17743
subst 17703 17704 17699 17708 17744
* 17662 334
= 17746 17739
refl 17746
law 17748
subst 17747 334 17662 17678 17749
* 1 334
= 17641 17751
refl 17641
law 17753
subst 17752 334 17662 17678 17754
subst 17701 17746 17702 17750 17755
subst 17701 17702 17699 17745 17756
subst 17700 17641 17699 17757 17754
+ 17698 51
= 17759 1
+ 17662 51
+ 51 17761
= 17762 255
spec 17706 51 17707
refl 17762
law 17765
subst 17763 17761 17698 17764 17766
+ 17698 1
+ 51 17705
= 17768 17769
spec 9532 17662 9533
spec 17770 51 17771
subst 17760 17762 17699 17767 17772
= 17694 10123
= 17639 1
s 17662
= 1 17761
= 17761 1
s 17682
= 17779 208
refl 17779
law 17781
subst 17780 17682 17662 17684 17782
addS 17662 0
law 17784
subst 17778 17779 17776 17783 17785
refl 17761
law 17787
subst 17777 17761 17776 17786 17788
= 17639 208
refl 17639
law 17791
subst 17790 334 17662 17678 17792
subst 17775 17776 17761 17789 17793
subst 17775 17761 17698 17764 17794
refl 17694
law 17796
subst 17774 17639 17698 17795 17797
subst 17697 17759 17699 17773 17798
subst 17697 17699 17641 17758 17799
mp 17695 17696 17800
intro 17801
mp 17645 17693 17802
= 335 51
imp 17804 89
all 17805
imp 17806 89
spec 196 51 1958
imp 123 339
imp 491 17809
all 17810
spec 140 334 1958
spec 17811 1 17812
spec 17810 51 17813
mp 339 17814 1958
mp 17634 17815 1958
mp 17807 17808 17816
intro 17817
intro 17818
intro 17819
gen 17820
mp 17638 17803 17821
mp 581 17630 17822
intro 17823
all 12395
imp 17825 551
imp 339 17826
all 17827
imp 17828 89
imp 491 17829
imp 17830 89
imp 561 17831
imp 17831 561
imp 17833 89
imp 17832 17834
spec 545 5 1958
mp 17833 1958 1958
intro 17837
intro 17838
mp 17835 17836 17839
intro 17840
dne 17841
imp 1223 17517
imp 339 17843
spec 17844 1 1958
mp 339 17845 1958
imp 1188 89
imp 17847 1223
spec 427 5 1958
spec 17848 1 17849
imp 12394 89
all 17851
spec 479 17 1958
= 250 142
imp 17854 89
all 17855
imp 17856 89
spec 196 127 1958
* 457 457
+ 17859 1
= 17860 142
imp 17861 89
all 17862
imp 17863 89
= 250 17859
imp 17865 89
all 17866
imp 17867 89
* 249 249
= 2575 17869
imp 17870 89
all 17871
imp 17872 89
+ 17869 1
= 17874 5
imp 17875 89
all 17876
imp 17877 89
imp 17878 3353
imp 17873 17879
* 183 183
spec 3778 17881 3779
spec 17880 127 17882
mp 17868 17883 1958
= 17860 293
imp 17885 89
all 17886
imp 17887 89
= 17874 510
imp 17889 89
all 17890
imp 17891 89
= 511 5
imp 17893 89
all 17894
imp 17895 89
imp 17896 17878
imp 17892 17897
* 867 867
+ 17899 1
= 17900 17
imp 17901 89
all 17902
imp 17903 89
= 17900 5
imp 17905 89
all 17906
imp 17907 89
imp 123 17908
imp 17904 17909
all 17910
spec 140 17881 1958
spec 17911 290 17912
spec 17898 127 17913
= 17874 69
imp 17915 89
all 17916
imp 17917 89
imp 1205 17918
imp 1184 17919
all 12323
= 12329 163
imp 17922 89
all 17923
imp 17924 89
imp 123 17925
imp 12005 17926
all 17927
all 17928
spec 172 183 1958
spec 17929 1 17930
spec 17921 183 17931
spec 17920 1 17932
imp 136 1205
imp 254 17934
spec 3356 5 3357
spec 17935 1 17936
mp 2055 17937 1958
= 437 736
imp 17939 89
all 17940
imp 17941 89
= 2575 431
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
imp 17942 17947
imp 17948 89
imp 17949 136
spec 17950 1 1958
mp 12394 17951 1958
mp 123 17938 17952
mp 1188 17933 17953
mp 1188 17954 17953
mp 17888 17914 17955
mp 12387 1958 1958
intro 17957
intro 17958
mp 12393 1958 17959
intro 17960
dne 17961
mp 12387 17956 17962
mp 17864 17884 17963
mp 17857 17858 17964
mp 89 1958 17965
intro 17966
gen 17967
mp 17852 17853 17968
intro 17969
dne 17970
intro 17971
mp 425 17850 17972
mp 219 17846 17973
mp 550 17974 1958
intro 17975
intro 17976
intro 17977
gen 17978
mp 17828 12700 17979
intro 17980
mp 17831 17842 17981
intro 17982
intro 17983
intro 17984
gen 17985
gen 17986
mp 566 17824 17987
intro 17988
mp 339 1958 12558
imp 527 89
all 17991
spec 479 5 1958
imp 1188 352
imp 1119 17994
imp 402 17995
spec 495 5 1958
spec 17996 17 17997
mp 11875 17998 1958
mp 491 17999 1958
imp 201 1188
imp 14760 18001
spec 4591 208 4592
spec 18002 17 18003
spec 6968 1 6969
imp 12394 136
spec 18006 1 1958
mp 527 18007 1958
mp 123 18005 18008
mp 188 18004 18009
imp 12394 838
spec 508 17 1958
mp 1119 1958 1958
intro 18013
intro 18014
mp 1124 1958 18015
intro 18016
dne 18017
mp 1119 18012 18018
spec 18011 1 18019
mp 527 18020 1958
mp 627 18010 18021
mp 1612 18000 18022
mp 1125 18023 1958
mp 89 1958 18024
intro 18025
gen 18026
mp 17992 17993 18027
intro 18028
dne 18029
intro 18030
intro 18031
intro 18032
gen 18033
mp 537 17990 18034
intro 18035
intro 18036
mp 541 1958 18037
mp 339 17491 1958
mp 352 18039 1958
imp 17949 123
all 18041
imp 18042 17517
imp 339 18043
spec 18044 1 1958
spec 376 1 1958
spec 375 17 18046
= 64 17
spec 548 5 1958
= 8185 1
subst 18050 59 17 1958 13151
mp 18048 18049 18051
intro 18052
mp 550 18047 18053
= 255 334
imp 18055 89
all 18056
imp 18057 89
imp 339 281
imp 18058 18059
spec 11800 334 11801
spec 18060 17 18061
spec 117 51 1958
mp 18058 18062 18063
mp 1119 18064 1958
mp 648 12710 18065
mp 12709 18066 2126
intro 18067
mp 1003 18054 18068
mp 206 18069 12728
intro 18070
mp 2095 12708 18071
mp 281 17495 18072
imp 1188 908
spec 204 5 1958
spec 18074 17 18075
mp 1612 18076 1958
subst 13879 51 1 12560 7550
subst 12723 59 5 18078 12720
subst 907 59 17 1958 18079
mp 945 18077 18080
intro 18081
mp 299 18082 17499
intro 18083
mp 12549 18073 18084
mp 339 18045 18085
+ 8165 1
= 18087 736
imp 18088 89
all 18089
imp 18090 89
imp 18091 17950
= 511 1017
imp 18093 89
all 18094
imp 18095 89
= 437 1017
imp 18097 89
all 18098
imp 18099 89
= 2580 431
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
imp 18100 18105
imp 18106 89
imp 18107 123
imp 18096 18108
all 18109
spec 531 127 1958
spec 18110 5 18111
spec 18092 1 18112
all 842
imp 18114 89
= 511 839
imp 18116 89
all 18117
imp 18118 89
= 18087 891
imp 18120 89
all 18121
imp 18122 89
= 14441 5
imp 18124 89
all 18125
imp 18126 89
= 18087 5
imp 18128 89
all 18129
imp 18130 89
imp 18127 18131
imp 18123 18132
+ 1164 1
= 18134 17
imp 18135 89
all 18136
imp 18137 89
= 18134 5
imp 18139 89
all 18140
imp 18141 89
imp 123 18142
imp 18138 18143
all 18144
spec 140 293 1958
spec 18145 69 18146
spec 18133 127 18147
= 18087 770
imp 18149 89
all 18150
imp 18151 89
imp 136 18152
imp 1732 18153
= 162 737
imp 18155 89
all 18156
imp 18157 89
imp 123 18158
imp 3202 18159
all 18160
= 12262 163
imp 18162 89
all 18163
imp 18164 89
imp 123 18165
imp 14752 18166
all 18167
all 18168
spec 172 5 1958
spec 18169 17 18170
spec 18161 5 18171
spec 18154 5 18172
imp 132 89
imp 11827 1291
spec 221 17 1958
spec 18175 5 18176
mp 18174 18177 1958
mp 984 18173 18178
mp 5924 18179 5926
mp 18119 18148 18180
= 69 127
imp 14493 18127
spec 125 69 1958
spec 18183 127 18184
mp 18182 18185 1958
mp 18115 18181 18186
mp 12383 18113 18187
mp 12394 18188 1958
intro 18189
gen 18190
mp 17825 18086 18191
mp 550 18192 18053
mp 89 1958 18193
intro 18194
all 18006
spec 18044 5 1958
mp 491 18197 1958
= 18087 142
imp 18199 89
all 18200
imp 18201 89
= 18134 736
imp 18203 89
all 18204
imp 18205 89
imp 17949 1508
imp 18206 18207
spec 18110 17 18111
spec 18208 1 18209
= 18087 839
imp 18211 89
all 18212
imp 18213 89
= 18134 891
imp 18215 89
all 18216
imp 18217 89
imp 18127 18142
imp 18218 18219
= 12367 5
imp 18221 89
all 18222
imp 18223 89
imp 123 18224
imp 12371 18225
all 18226
spec 140 510 1958
spec 18227 69 18228
spec 18220 127 18229
= 18134 770
imp 18231 89
all 18232
imp 18233 89
imp 1508 18234
imp 7038 18235
= 12262 737
imp 18237 89
all 18238
imp 18239 89
imp 123 18240
imp 16878 18241
all 18242
= 2604 127
imp 18244 89
all 18245
imp 18246 89
= 16824 163
imp 18248 89
all 18249
imp 18250 89
imp 123 18251
imp 18247 18252
all 18253
all 18254
spec 172 17 1958
spec 18255 17 18256
spec 18243 17 18257
spec 18236 5 18258
mp 9188 18259 9251
mp 132 18260 1958
mp 18214 18230 18261
mp 18115 18262 18186
mp 18202 18210 18263
mp 12394 18264 1958
intro 18265
gen 18266
mp 18196 18198 18267
mp 11875 18268 1958
mp 89 1958 18269
intro 18270
mp 215 18195 18271
intro 18272
dne 18273
mp 89 1958 18274
intro 18275
gen 18276
mp 342 1958 18277
intro 18278
dne 18279
intro 18280
mp 381 18281 17549
intro 18282
mp 339 18283 17554
intro 18284
mp 384 18285 17562
intro 18286
mp 343 18287 17567
intro 18288
mp 387 18289 1958
mp 89 1958 18290
intro 18291
gen 18292
mp 389 18040 18293
intro 18294
dne 18295
intro 18296
dne 18297
intro 18298
mp 537 1958 1958
intro 18300
intro 18301
mp 539 1958 18302
intro 18303
dne 18304
mp 537 18299 18305
intro 18306
mp 539 1958 12555
intro 18308
dne 18309
mp 339 18307 18310
intro 18311
mp 540 18312 1958
intro 18313
mp 542 18038 18314
intro 18315
gen 18316
mp 546 17989 18317
intro 18318
spec 427 1 1958
spec 426 5 18320
= 520 127
imp 18322 89
all 18323
imp 18324 89
spec 196 17 1958
+ 431 1
= 18327 127
imp 18328 89
all 18329
imp 18330 89
= 250 17881
imp 18332 89
all 18333
imp 18334 89
+ 17881 1
= 18336 5
imp 18337 89
all 18338
imp 18339 89
imp 18340 1205
imp 18335 18341
spec 3356 10907 3357
spec 18342 17 18343
mp 524 1958 1958
intro 18345
intro 18346
mp 526 1958 18347
intro 18348
dne 18349
mp 524 18344 18350
= 18327 510
imp 18352 89
all 18353
imp 18354 89
= 18336 8165
imp 18356 89
all 18357
imp 18358 89
imp 18131 18340
imp 18359 18360
= 17860 17
imp 18362 89
all 18363
imp 18364 89
= 17860 5
imp 18366 89
all 18367
imp 18368 89
imp 123 18369
imp 18365 18370
all 18371
spec 140 10907 1958
spec 18372 293 18373
spec 18361 17 18374
= 18336 163
imp 18376 89
all 18377
imp 18378 89
imp 201 18379
imp 1612 18380
+ 10352 1
= 18382 770
imp 18383 89
all 18384
imp 18385 89
imp 123 18386
imp 2366 18387
all 18388
+ 2406 1
= 18390 163
imp 18391 89
all 18392
imp 18393 89
imp 123 18394
imp 254 18395
all 18396
all 18397
spec 172 208 1958
spec 18398 5 18399
spec 18389 208 18400
spec 18381 5 18401
mp 381 18402 1958
mp 381 18403 1958
mp 18355 18375 18404
mp 515 18405 1958
mp 18331 18351 18406
mp 18325 18326 18407
intro 18408
mp 382 18321 18409
intro 18410
intro 18411
gen 18412
gen 18413
gen 18414
mp 532 18319 18415
intro 18416
imp 527 627
imp 1119 18418
spec 505 5 1958
spec 18419 1 18420
mp 491 18421 1958
mp 456 18422 1958
intro 18423
gen 18424
intro 18425
gen 18426
mp 509 18417 18427
intro 18428
imp 1227 627
spec 423 5 1958
spec 18430 1 18431
= 511 17
imp 18433 89
all 18434
imp 18435 89
= 184 510
imp 18437 89
all 18438
imp 18439 89
= 520 8165
imp 18441 89
all 18442
imp 18443 89
imp 18131 1188
imp 18444 18445
spec 4591 293 4592
spec 18446 5 18447
spec 501 5 1958
mp 491 18449 1958
mp 18440 18448 18450
= 511 293
imp 18452 89
all 18453
imp 18454 89
= 18087 510
imp 18456 89
all 18457
imp 18458 89
imp 17896 18131
imp 18459 18460
spec 18145 290 18146
spec 18461 5 18462
= 18087 69
imp 18464 89
all 18465
imp 18466 89
imp 136 18467
imp 132 18468
spec 18169 1 18170
spec 170 5 18470
spec 18469 1 18471
mp 123 18472 1958
mp 123 18473 1958
mp 18455 18463 18474
mp 449 1958 1958
intro 18476
intro 18477
mp 455 1958 18478
intro 18479
dne 18480
mp 449 18475 18481
mp 18436 18451 18482
mp 4577 4578 18483
intro 18484
mp 215 18432 18485
intro 18486
intro 18487
gen 18488
gen 18489
mp 506 18429 18490
intro 18491
s 7999
+ 18493 1
= 18494 293
imp 18495 89
all 18496
imp 18497 89
= 7 18493
imp 18499 89
all 18500
imp 18501 89
= 184 2011
imp 18503 89
all 18504
imp 18505 89
= 12674 5
imp 18507 89
all 18508
imp 18509 89
imp 18510 201
imp 18506 18511
s 55
spec 2058 18513 2059
spec 18512 290 18514
= 208 18513
imp 10122 201
spec 125 208 1958
spec 18517 18513 18518
= 1 18493
= 18493 1
= 18493 208
refl 18513
law 18523
subst 18522 55 1 8094 18524
subst 18521 208 10123 10141 18525
subst 18521 10123 255 10125 18526
subst 18520 18513 255 18527 18524
subst 10122 255 18513 18528 10142
mp 18516 18519 18529
mp 18502 18515 18530
= 12674 510
imp 18532 89
all 18533
imp 18534 89
imp 17896 18510
imp 18535 18536
+ 2067 1
= 18538 17
imp 18539 89
all 18540
imp 18541 89
= 18538 5
imp 18543 89
all 18544
imp 18545 89
imp 123 18546
imp 18542 18547
all 18548
spec 140 18513 1958
spec 18549 290 18550
spec 18537 290 18551
= 12674 69
imp 18553 89
all 18554
imp 18555 89
imp 123 18556
imp 259 18557
imp 491 18558
spec 12695 1 12696
spec 12694 1 18560
spec 18559 1 18561
mp 339 18562 1958
spec 18060 1 18061
mp 18058 18564 18063
mp 339 18565 1958
mp 281 18563 18566
mp 107 18567 9122
mp 18498 18552 18568
= 290 290
= 293 1
imp 18571 17896
spec 125 290 1958
spec 18572 290 18573
refl 290
law 18575
mp 18570 18574 18576
mp 441 18569 18577
mp 18498 18531 18578
intro 18579
gen 18580
mp 502 18492 18581
intro 18582
= 17 51
imp 18584 89
imp 908 352
imp 18585 18586
imp 402 18587
spec 486 5 1958
spec 18588 1 18589
mp 329 18590 1958
= 51 5
spec 12550 5 12551
mp 491 18593 1958
subst 555 5 51 1958 4137
mp 18592 18594 18595
intro 18596
mp 482 18591 18597
spec 18074 1 18075
mp 201 18599 1958
mp 202 18598 18600
intro 18601
intro 18602
intro 18603
gen 18604
gen 18605
mp 496 18583 18606
intro 18607
mp 348 1958 1958
intro 18609
intro 18610
mp 350 1958 18611
intro 18612
dne 18613
spec 347 5 18614
mp 329 18615 1958
mp 482 18616 1958
mp 119 1958 18617
intro 18618
intro 18619
intro 18620
intro 18621
gen 18622
gen 18623
mp 487 18608 18624
intro 18625
= 437 183
imp 18627 89
all 18628
imp 18629 89
= 17326 431
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 18630 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 479 18640
all 18641
= 437 0
imp 18643 89
all 18644
imp 18645 89
= 255 431
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 18646 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
ind 479
spec 18654 0 1958
mp 421 18658 1958
intro 18659
mp 18656 18657 18660
= 437 249
imp 18662 89
all 18663
imp 18664 89
s 249
+ 18666 1
= 18667 431
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 18665 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 527 18677
spec 475 5 1958
spec 18678 1 18679
mp 456 18680 1958
mp 473 1958 18681
intro 18682
gen 18683
mp 478 1958 18684
intro 18685
dne 18686
intro 18687
gen 18688
mp 18642 18661 18689
mp 480 18626 18690
intro 18691
= 18327 183
imp 18693 89
all 18694
imp 18695 89
* 10894 10894
= 17326 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 18696 18702
imp 18703 89
spec 471 208 1958
* 17325 17325
= 7 18706
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 18340 18711
imp 18712 89
= 8 17881
imp 18714 89
all 18715
imp 18716 89
imp 18717 11277
imp 18340 18718
spec 229 10907 1958
spec 18719 6 18720
imp 17344 89
imp 18722 11752
spec 427 6 1958
spec 18723 10907 18724
mp 18635 18725 1958
mp 18696 18721 18726
mp 453 1958 1958
intro 18728
intro 18729
mp 455 1958 18730
intro 18731
dne 18732
mp 453 18727 18733
spec 444 208 1958
subst 18713 10907 6 18734 18735
mp 18704 18705 18736
intro 18737
mp 473 1958 18738
intro 18739
spec 471 1 1958
imp 136 17896
imp 515 18742
= 18087 17
imp 18744 89
all 18745
imp 18746 89
imp 123 18131
imp 18747 18748
all 18749
spec 140 290 1958
spec 18750 5 18751
spec 18743 6 18752
mp 449 18753 18481
mp 4616 18754 4622
mp 18630 1958 18755
mp 18634 18756 1958
intro 18757
mp 18637 18741 18758
intro 18759
mp 473 1958 18760
intro 18761
mp 18635 18740 18762
intro 18763
dne 18764
intro 18765
gen 18766
gen 18767
mp 476 18692 18768
intro 18769
spec 107 290 1958
mp 441 1958 18771
spec 435 1 1958
mp 435 18772 18773
intro 18774
gen 18775
mp 445 18770 18776
intro 18777
s 290
+ 1 1
+ 18779 18780
= 18781 10907
spec 433 18780 1958
+ 5 5
+ 429 18784
= 18785 1
= 1 431
subst 18787 10907 11093 11343 11340
+ 11532 18780
+ 51 293
+ 18790 18784
= 18791 1
+ 290 18780
+ 51 18793
+ 293 18784
+ 51 18795
= 18796 255
= 18795 1
+ 290 1
+ 1 18799
+ 293 5
+ 5 18801
= 18802 8
spec 11540 1 11541
refl 18800
law 18805
subst 18803 18799 11091 18804 18806
spec 11124 1 11125
subst 18798 18800 11092 18807 18808
refl 18794
law 18810
subst 18797 18793 11092 18809 18811
+ 18790 1
= 18813 10960
spec 9532 290 9533
spec 18814 18780 18815
subst 18792 18794 11093 18812 18816
+ 1 18784
= 18785 18818
= 429 1
= 1 11537
= 11537 1
+ 290 0
s 18823
+ 293 0
s 18825
= 18826 208
add0 290
law 18828
refl 18824
law 18830
subst 18827 18823 290 18829 18831
addS 290 0
law 18833
subst 18822 18824 18779 18832 18834
refl 11535
law 18836
subst 18821 11535 18779 18835 18837
subst 18820 11535 11532 11542 18838
refl 18781
law 18840
subst 18819 18779 11532 18839 18841
subst 18786 18789 11093 18817 18842
subst 18786 11093 10907 18788 18843
mp 18782 18783 18844
intro 18845
gen 18846
mp 436 18778 18847
intro 18848
mp 201 1958 15247
intro 18850
dne 18851
intro 18852
gen 18853
gen 18854
mp 428 18849 18855
intro 18856
spec 224 5 9365
mp 219 18858 16923
imp 907 136
spec 125 5 1958
spec 18860 1 18861
subst 345 1 5 1958 4099
mp 119 18862 18863
mp 123 1958 18864
intro 18865
mp 353 18859 18866
intro 18867
gen 18868
gen 18869
mp 424 18857 18870
intro 18871
+ 408 0
= 18873 0
spec 411 0 1958
= 18873 1
+ 0 0
add0 0
law 18878
= 18873 10128
mul0 0
law 18881
refl 18873
law 18883
subst 18880 408 0 18882 18884
subst 18876 18877 0 18879 18885
mp 18874 18875 18886
intro 18887
mp 413 1958 18888
= 17665 414
spec 416 0 1958
= 17665 1
= 1 414
refl 414
law 18894
subst 18893 414 51 9671 18895
subst 18892 51 414 18896 17669
mp 18890 18891 18897
intro 18898
mp 418 18889 18899
intro 18900
mp 421 18872 18901
intro 18902
= 8417 17
spec 16679 59 1958
* 736 69
= 18906 1
* 12210 5
= 18908 1
= 18908 64
refl 8416
law 18911
subst 18910 770 127 1958 18912
subst 18909 394 17 1958 18913
= 1 18908
* 736 70
= 13558 18916
spec 8053 5 8054
spec 18917 1 18918
subst 18915 8416 8417 18919 18912
subst 18907 8416 17 18914 18920
mp 18904 18905 18921
intro 18922
mp 16681 1958 18923
intro 18924
gen 18925
mp 397 1958 18926
intro 18927
dne 18928
mp 12894 1958 18929
intro 18930
gen 18931
mp 397 1958 18932
intro 18933
dne 18934
intro 18935
intro 18936
gen 18937
gen 18938
gen 18939
mp 407 18903 18940
intro 18941
spec 364 1 1958
mp 339 18943 1958
mp 352 18944 1958
imp 627 89
imp 339 18946
imp 18947 89
imp 18948 89
imp 550 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
spec 18952 1 1958
spec 375 5 18046
mp 343 18956 1958
spec 18060 5 18061
mp 18058 18958 18063
mp 491 18959 1958
mp 259 12607 18960
mp 12606 18961 12609
intro 18962
mp 373 18957 18963
mp 206 18964 12728
intro 18965
mp 2095 12708 18966
mp 281 17495 18967
mp 12549 18968 17501
mp 339 1958 18969
mp 343 12587 1958
mp 373 18971 18963
mp 219 18858 18972
mp 353 18973 1958
mp 381 18970 18974
intro 18975
mp 384 13042 18976
intro 18977
mp 387 18955 18978
intro 18979
intro 18980
mp 353 1958 1958
intro 18982
intro 18983
mp 355 1958 18984
intro 18985
dne 18986
mp 353 18981 18987
intro 18988
mp 344 1958 1958
intro 18990
intro 18991
mp 355 1958 18992
intro 18993
dne 18994
mp 344 18989 18995
intro 18996
mp 356 1958 1958
intro 18998
intro 18999
mp 358 1958 19000
intro 19001
dne 19002
mp 356 18997 19003
intro 19004
mp 358 1958 13044
intro 19006
dne 19007
mp 343 19005 19008
intro 19009
mp 359 19010 1958
mp 18954 1958 19011
intro 19012
gen 19013
mp 361 18945 19014
intro 19015
dne 19016
intro 19017
intro 19018
gen 19019
mp 393 18942 19020
intro 19021
spec 370 1 1958
subst 343 5 0 1958 1958
mp 369 19023 19024
mp 206 1958 19025
intro 19026
intro 19027
intro 19028
gen 19029
gen 19030
mp 377 19022 19031
intro 19032
spec 49 1 1958
= 1 14494
refl 48
law 19036
subst 19035 48 5 1958 19037
subst 907 48 0 19034 19038
mp 372 1958 19039
intro 19040
gen 19041
mp 368 1958 19042
intro 19043
dne 19044
intro 19045
gen 19046
mp 371 19033 19047
intro 19048
imp 555 89
imp 19050 89
imp 344 19051
imp 19052 89
imp 19053 89
imp 550 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
spec 19057 1 1958
mp 353 18990 1958
intro 19061
mp 356 13042 19062
intro 19063
mp 359 19060 19064
intro 19065
mp 19059 1958 19066
intro 19067
dne 19068
intro 19069
intro 19070
gen 19071
mp 348 12553 19072
intro 19073
mp 351 1958 19074
intro 19075
dne 19076
intro 19077
intro 19078
gen 19079
mp 365 19049 19080
intro 19081
= 12028 17
imp 19083 89
all 19084
imp 19085 89
= 128 163
imp 19087 89
all 19088
imp 19089 89
= 143 161
imp 19091 89
all 19092
imp 19093 89
= 162 5
imp 19095 89
all 19096
imp 19097 89
imp 19098 1508
imp 19094 19099
spec 5733 70 5734
spec 19100 5 19101
= 143 770
imp 19103 89
all 19104
imp 19105 89
imp 281 19106
spec 324 17 1958
spec 19107 1 19108
mp 281 19109 15277
mp 19090 19102 19110
imp 15738 19098
spec 125 70 1958
spec 19112 5 19113
mp 326 19114 1958
mp 19086 19111 19115
intro 19116
= 163 394
subst 19118 1 0 1958 13318
subst 15738 14296 0 14308 19119
subst 907 70 0 19120 15751
mp 372 1958 19121
intro 19122
mp 207 19117 19123
mp 132 1958 19124
intro 19125
gen 19126
mp 328 1958 19127
intro 19128
dne 19129
intro 19130
intro 19131
gen 19132
gen 19133
mp 333 19082 19134
intro 19135
+ 7527 1
= 19137 69
imp 19138 89
all 19139
imp 19140 89
= 25 7527
imp 19142 89
all 19143
imp 19144 89
= 128 8373
imp 19146 89
all 19147
imp 19148 89
+ 8373 1
= 19150 5
imp 19151 89
all 19152
imp 19153 89
imp 19154 136
imp 19149 19155
spec 6987 7524 6988
spec 19156 59 19157
= 5 7524
spec 18860 7524 18861
= 1 7527
refl 7524
law 19162
subst 19161 7524 5 7550 19163
mp 19159 19160 19164
mp 19145 19158 19165
= 19150 163
imp 19167 89
all 19168
imp 19169 89
imp 281 19170
imp 9188 19171
= 162 770
imp 19173 89
all 19174
imp 19175 89
imp 123 19176
imp 7038 19177
all 19178
spec 18169 5 18170
spec 19179 51 19180
spec 19172 1 19181
mp 5924 19182 5926
mp 281 19183 1958
mp 19141 19166 19184
intro 19185
gen 19186
gen 19187
mp 325 19136 19188
intro 19189
imp 381 317
all 19191
all 19192
imp 4502 317
spec 19192 208 1958
spec 19194 1 19195
mp 12630 19196 12642
gen 19197
intro 19198
all 19194
imp 19192 19200
all 19201
imp 1995 317
all 19203
ind 19192
mp 19204 19205 9158
imp 1153 89
imp 344 89
imp 1140 19208
imp 19209 89
imp 19210 89
all 19211
imp 298 19208
imp 19213 89
imp 19214 89
all 19215
imp 19216 89
spec 19215 1 1958
mp 1140 1958 1958
mp 344 19219 1958
intro 19220
mp 19210 19218 19221
intro 19222
mp 19217 1958 19223
intro 19224
dne 19225
intro 19226
gen 19227
mp 1153 1958 19228
intro 19229
dne 19230
= 291 127
imp 19232 302
imp 19233 89
imp 19234 89
imp 281 19235
imp 19236 89
imp 19237 89
imp 259 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
= 291 142
imp 19247 302
imp 19248 89
imp 19249 89
imp 281 19250
imp 19251 89
imp 19252 89
imp 259 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 838 317
spec 19262 1 1958
= 335 510
imp 19264 89
all 19265
imp 19266 89
= 335 8165
imp 19268 89
all 19269
imp 19270 89
* 8165 5
= 12674 19272
imp 19273 89
all 19274
imp 19275 89
imp 123 19276
imp 259 19277
imp 19271 19278
= 335 1164
imp 19280 89
all 19281
imp 19282 89
= 12674 12823
imp 19284 89
all 19285
imp 19286 89
imp 123 19287
imp 259 19288
imp 19283 19289
all 19290
spec 12695 293 12696
spec 19291 1 19292
spec 19279 1 19293
= 7 8165
imp 19295 89
all 19296
imp 19297 89
= 255 51
imp 19299 89
all 19300
imp 19301 89
s 414
+ 19303 1
= 19304 163
imp 19305 89
all 19306
imp 19307 89
imp 281 19308
imp 19302 19309
imp 1119 19310
spec 12693 51 12697
spec 19311 5 19312
imp 18592 89
spec 17493 5 17494
imp 12606 89
spec 2097 5 2098
mp 4582 19317 4596
= 291 0
* 408 5
= 19320 1
= 19320 64
* 408 1
refl 19323
law 19324
subst 19322 408 0 18882 19325
subst 19321 48 0 19034 19326
subst 19319 0 5 12609 19327
* 510 5
= 1 19329
refl 294
law 19331
subst 19330 294 17 1958 19332
subst 3368 294 0 19328 19333
mp 642 1958 19334
intro 19335
subst 206 0 5 1958 2103
mp 372 19336 19337
intro 19338
mp 19316 19318 19339
mp 259 19315 19340
subst 299 51 5 1958 17498
mp 481 1958 19342
intro 19343
mp 19314 19341 19344
mp 491 19313 19345
spec 276 0 1958
mp 19302 19346 19347
mp 259 19348 19340
subst 19298 414 51 9671 19349
mp 19267 19294 19350
= 12746 0
mul0 293
law 19353
subst 19352 0 1 12581 19354
subst 3368 294 0 19355 19333
mp 642 1958 19356
intro 19357
mp 206 19358 12728
intro 19359
mp 2095 12708 19360
mp 281 19351 19361
mp 107 19362 9122
subst 18510 294 17 1958 19363
subst 838 55 1 8094 19364
mp 627 19263 19365
mp 281 19366 19361
= 291 736
imp 19368 302
imp 19369 89
imp 19370 89
imp 281 19371
imp 19372 89
imp 19373 89
imp 259 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
= 291 1017
imp 19383 302
imp 19384 89
imp 19385 89
imp 281 19386
imp 19387 89
imp 19388 89
imp 259 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
all 19395
imp 19396 89
* 290 17
= 19398 736
all 12567
imp 19400 89
imp 19399 19401
imp 19402 89
imp 19403 89
imp 281 19404
imp 19405 89
imp 19406 89
imp 648 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
spec 19395 5 1958
= 255 770
imp 19414 89
all 19415
imp 19416 89
* 394 394
* 19418 5
= 19419 142
imp 19420 302
imp 19421 89
imp 19422 89
imp 19417 19423
imp 19424 89
imp 19425 89
imp 259 19426
imp 19427 89
spec 19410 394 1958
mp 259 1958 1958
= 255 737
imp 19431 89
all 19432
imp 19433 89
imp 281 19434
imp 2065 19435
spec 288 127 1958
spec 19436 1 19437
* 8165 17
* 290 127
= 19440 0
subst 1835 127 0 1958 2154
* 408 127
= 19443 1
* 0 17
= 19443 8676
* 408 17
refl 19447
law 19448
subst 19446 408 0 18882 19449
subst 19444 19445 0 13665 19450
subst 19441 0 127 19442 19451
= 1 1165
refl 19439
law 19454
subst 19453 19439 142 1958 19455
subst 3876 19439 0 19452 19456
mp 13605 1958 19457
intro 19458
mp 944 19459 2104
intro 19460
mp 2089 2101 19461
mp 950 19438 19462
mp 281 19463 1958
mp 19417 1958 19464
* 770 770
* 19466 17
= 19467 1
* 8165 291
* 293 17
* 1164 19470
= 19471 1
= 19471 12817
refl 19469
law 19474
subst 19473 291 17 1958 19475
subst 19472 19439 142 1958 19476
* 1 9566
* 1 19478
= 1 19471
* 1 64
* 8165 19481
* 5 8185
* 1164 19483
= 19484 1
* 1 8163
* 127 19486
* 5 8186
* 142 19488
= 19489 1
* 127 8163
* 1 19491
* 142 8186
* 5 19493
= 19494 59
= 19493 1
* 1 9594
* 142 1036
* 5 19498
= 19499 59
= 19498 1
* 8162 127
spec 10407 127 10408
* 161 142
= 19504 8029
refl 9605
law 19506
subst 19505 163 8162 8917 19507
= 1 19504
spec 10419 127 10420
subst 19509 9605 9594 19510 19507
subst 19501 9605 19502 19508 19511
subst 19501 19502 9566 19503 19512
refl 19497
law 19514
subst 19500 9594 9566 19513 19515
* 8676 8162
spec 8904 8162 8905
* 394 8162
* 770 1036
* 1 1036
= 19520 19521
refl 19519
law 19523
subst 19522 394 8676 9072 19524
= 1 19520
spec 8418 8162 12846
subst 19526 19519 19491 19527 19524
subst 19496 19519 19517 19525 19528
subst 19496 19517 19497 19518 19529
subst 19496 19497 19478 19516 19530
refl 19492
law 19532
subst 19495 19491 19478 19531 19533
* 8676 8163
spec 8904 8163 8905
* 394 8163
* 770 8186
* 1 8186
= 19538 19539
refl 19537
law 19541
subst 19540 394 8676 9072 19542
= 1 19538
spec 8418 8163 12846
subst 19544 19537 19487 19545 19542
subst 19490 19537 19535 19543 19546
subst 19490 19535 19492 19536 19547
subst 19490 19492 19479 19534 19548
* 127 19481
* 127 19550
* 142 19483
* 142 19552
= 19553 772
= 19552 1
* 1 13348
* 5 13351
= 19557 59
subst 13355 394 8676 9072 13357
subst 13352 13353 8865 19559 13361
subst 13352 8865 8914 8921 19560
subst 13352 8914 8163 8920 19561
refl 19556
law 19563
subst 19558 13348 8163 19562 19564
* 8676 64
spec 8904 64 8905
* 394 64
* 770 8185
= 19569 9852
refl 19568
law 19571
subst 19570 394 8676 9072 19572
= 1 19569
spec 8418 64 12846
subst 19574 19568 19550 19575 19572
subst 19555 19568 19566 19573 19576
subst 19555 19566 19556 19567 19577
subst 19555 19556 19486 19565 19578
refl 19551
law 19580
subst 19554 19550 19486 19579 19581
spec 12855 19481 12856
subst 19485 19551 19487 19582 19583
subst 19485 19487 19479 19549 19584
* 5 59
= 294 19586
spec 85 1 8034
spec 19587 5 19588
subst 19473 291 19481 19589 19475
subst 19472 19482 19479 19585 19590
subst 19480 19469 19479 19591 19475
* 1 9573
* 19593 5
* 5 1164
* 5 19595
* 19596 17
= 19597 1
* 9573 5
* 1 19599
* 19595 17
* 5 19601
= 19602 59
= 19601 1
* 1 19272
* 1164 17
* 5 19606
= 19607 59
= 19606 1
* 127 163
* 142 161
= 19611 772
refl 19610
law 19613
subst 19612 163 8162 8917 19614
spec 12855 5 12856
subst 19609 19610 9594 19615 19616
subst 19609 9594 9566 19513 19617
refl 19605
law 19619
subst 19608 19272 9566 19618 19620
* 19595 1
* 5 12817
= 19622 19623
spec 85 8165 8034
spec 19624 5 19625
subst 19604 19605 19478 19621 19626
refl 19600
law 19628
subst 19603 19599 19478 19627 19629
* 19596 1
* 5 19622
= 19631 19632
spec 85 9573 8034
spec 19633 5 19634
subst 19598 19600 19479 19630 19635
= 19467 9485
= 19466 1
* 8676 8676
* 8680 8680
= 19640 1
* 1 12834
* 5 12835
= 19643 59
refl 19642
law 19645
subst 19644 12834 9573 12850 19646
spec 8904 8676 8905
subst 19641 19642 19593 19647 19648
* 8676 394
* 8680 770
= 19651 8902
refl 19650
law 19653
subst 19652 394 8676 9072 19654
* 1 770
= 19466 19656
refl 19418
law 19658
subst 19657 394 8676 9072 19659
subst 19638 19650 19639 19655 19660
subst 19638 19639 19593 19649 19661
refl 19419
law 19663
subst 19637 19418 19593 19662 19664
subst 19468 19594 19479 19636 19665
subst 19468 19479 19469 19592 19666
subst 19468 19469 142 19477 19667
mp 19420 1958 19668
mp 301 19669 1958
intro 19670
mp 19422 19465 19671
intro 19672
mp 19425 19430 19673
intro 19674
mp 19428 19429 19675
intro 19676
mp 19412 19413 19677
intro 19678
intro 19679
mp 301 1958 1958
intro 19681
intro 19682
mp 303 1958 19683
intro 19684
dne 19685
mp 301 19680 19686
intro 19687
mp 292 1958 1958
intro 19689
intro 19690
mp 303 1958 19691
intro 19692
dne 19693
mp 292 19688 19694
intro 19695
mp 304 1958 1958
intro 19697
intro 19698
mp 306 1958 19699
intro 19700
dne 19701
mp 304 19696 19702
intro 19703
mp 306 1958 5893
intro 19705
dne 19706
mp 281 19704 19707
intro 19708
mp 307 1958 1958
intro 19710
intro 19711
mp 309 1958 19712
intro 19713
dne 19714
mp 307 19709 19715
intro 19716
intro 19430
intro 19718
mp 309 1958 19719
intro 19720
dne 19721
mp 259 19717 19722
intro 19723
mp 310 19724 1958
mp 19397 1958 19725
intro 19726
gen 19727
mp 312 1958 19728
intro 19729
dne 19730
mp 19382 1958 19731
intro 19732
gen 19733
mp 315 19367 19734
intro 19735
dne 19736
intro 19737
mp 207 19738 19358
intro 19739
mp 373 19740 19336
intro 19741
mp 1003 19742 12713
mp 19261 1958 19743
intro 19744
gen 19745
mp 1139 1958 19746
intro 19747
dne 19748
intro 19749
mp 19209 1958 18992
intro 19751
dne 19752
mp 344 19750 19753
intro 19754
intro 19219
intro 19756
mp 19209 1958 19757
intro 19758
dne 19759
mp 1140 19755 19760
intro 19761
mp 19210 19762 1958
mp 19246 1958 19763
intro 19764
gen 19765
mp 19212 19231 19766
intro 19767
dne 19768
mp 316 1958 19769
intro 19770
= 291 5
imp 19772 302
imp 19773 89
imp 19774 89
imp 281 19775
imp 19776 89
imp 19777 89
imp 259 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
spec 314 1 1958
* 414 1
= 19785 1
imp 19786 19207
imp 19787 89
imp 19788 89
imp 19302 19789
imp 19790 89
imp 19791 89
imp 281 19792
imp 19793 89
spec 19781 51 1958
mp 19302 1958 19347
* 414 5
= 19797 1
= 19797 64
refl 19785
law 19800
subst 19799 414 51 9671 19801
subst 19798 55 1 8094 19802
mp 19786 1958 19803
mp 1153 19804 1958
intro 19805
mp 19788 19796 19806
intro 19807
mp 19791 5891 19808
intro 19809
mp 19794 19795 19810
intro 19811
mp 19783 19784 19812
intro 19813
mp 316 1958 19814
intro 19815
mp 19207 19771 19816
intro 19817
dne 19818
intro 19819
intro 19820
mp 627 19263 13087
intro 19822
gen 19823
mp 19192 19821 19824
intro 19825
gen 19826
intro 19827
gen 19828
mp 19202 19206 19829
mp 19193 19199 19830
mp 318 19190 19831
intro 19832
+ 414 1
= 19834 69
imp 19835 89
all 19836
imp 19837 89
= 19834 5
imp 19839 89
all 19840
imp 19841 89
imp 19842 281
imp 418 19843
spec 11800 414 11801
spec 19844 59 19845
= 51 414
imp 12548 281
spec 125 51 1958
spec 19848 414 19849
mp 19847 19850 18896
mp 418 19846 19851
= 19834 163
imp 19853 89
all 19854
imp 19855 89
imp 281 19856
imp 648 19857
= 7057 770
imp 19859 89
all 19860
imp 19861 89
imp 123 19862
imp 950 19863
all 19864
spec 7072 5 7073
spec 19865 51 19866
spec 19858 1 19867
mp 259 19868 1958
mp 281 19869 1958
mp 19838 19852 19870
intro 19871
intro 19872
gen 19873
gen 19874
mp 289 19833 19875
intro 19876
gen 15356
mp 277 19877 19878
intro 19879
= 261 2406
imp 19881 89
all 19882
imp 19883 89
s 12022
+ 19885 1
= 19886 5583
imp 19887 89
all 19888
imp 19889 89
+ 5583 1
= 19891 5
imp 19892 89
all 19893
imp 19894 89
= 19886 5
imp 19896 89
all 19897
imp 19898 89
imp 19895 19899
imp 19890 19900
s 12040
+ 19902 1
= 19903 17
imp 19904 89
all 19905
imp 19906 89
= 19903 5
imp 19908 89
all 19909
imp 19910 89
imp 123 19911
imp 19907 19912
all 19913
spec 140 9477 1958
spec 19914 10203 19915
spec 19901 70 19916
+ 161 51
+ 19918 1
= 19919 2406
imp 19920 89
all 19921
imp 19922 89
= 261 19918
imp 19924 89
all 19925
imp 19926 89
+ 12022 51
= 19886 19928
imp 19929 89
all 19930
imp 19931 89
+ 19928 1
= 19933 5
imp 19934 89
all 19935
imp 19936 89
imp 19937 19899
imp 19932 19938
+ 163 51
spec 19914 19940 19915
spec 19939 10203 19941
= 9477 19940
= 260 1
imp 19944 19899
spec 125 9477 1958
spec 19945 19940 19946
= 1 19918
= 19918 1
spec 10386 51 10387
= 19918 10123
refl 19940
law 19952
subst 19951 163 8162 8917 19953
subst 19949 9703 9497 19950 19954
subst 19948 19940 9497 19955 19953
s 8162
+ 1036 51
= 1 19958
= 19958 1
+ 1036 0
s 19961
= 19962 208
add0 8162
law 19964
refl 9709
law 19966
subst 19963 9708 8162 19965 19967
addS 8162 0
law 19969
subst 19960 9709 19957 19968 19970
refl 9703
law 19972
subst 19959 9703 19957 19971 19973
= 260 208
refl 9477
law 19976
subst 19975 163 8162 8917 19977
subst 19944 19957 9703 19974 19978
subst 19944 9703 9497 19950 19979
subst 19944 9497 19940 19956 19980
mp 19943 19947 19981
mp 19927 19942 19982
+ 161 17
+ 19984 1
= 19985 2406
imp 19986 89
all 19987
imp 19988 89
= 19919 19984
imp 19990 89
all 19991
imp 19992 89
+ 12022 127
= 19933 19994
imp 19995 89
all 19996
imp 19997 89
+ 19994 1
= 19999 5
imp 20000 89
all 20001
imp 20002 89
imp 20003 19937
imp 19998 20004
+ 12040 51
+ 20006 1
= 20007 17
imp 20008 89
all 20009
imp 20010 89
= 20007 5
imp 20012 89
all 20013
imp 20014 89
imp 123 20015
imp 20011 20016
all 20017
+ 163 5
spec 140 19940 1958
spec 20018 20019 20020
spec 20005 10203 20021
= 162 161
imp 20023 89
all 20024
imp 20025 89
+ 12022 1
= 20027 12022
imp 20028 89
all 20029
imp 20030 89
+ 12022 5
= 19933 20032
imp 20033 89
all 20034
imp 20035 89
imp 281 20036
imp 20031 20037
+ 12040 1
= 20039 12040
imp 20040 89
all 20041
imp 20042 89
+ 12040 17
+ 20044 1
+ 12040 5
= 20045 20046
imp 20047 89
all 20048
imp 20049 89
imp 123 20050
imp 20043 20051
all 20052
+ 12055 1
= 20054 127
imp 20055 89
all 20056
imp 20057 89
+ 12055 17
+ 20059 1
= 20060 150
imp 20061 89
all 20062
imp 20063 89
imp 123 20064
imp 20058 20065
all 20066
all 20067
spec 159 163 1958
spec 20068 163 20069
spec 20053 51 20070
spec 20038 5 20071
spec 107 163 1958
mp 20026 20072 20073
mp 259 20074 1958
mp 19993 20022 20075
= 20019 10203
= 19984 1
imp 20078 20003
spec 125 20019 1958
spec 20079 10203 20080
= 1 2406
subst 20082 10203 10535 10685 10683
+ 8162 5
spec 10386 5 10387
= 19984 42
refl 20019
law 20087
subst 20086 163 8162 8917 20088
subst 20078 20084 10535 20085 20089
subst 20078 10535 10203 20083 20090
mp 20077 20081 20091
mp 19989 20076 20092
mp 19923 19983 20093
mp 19884 19917 20094
= 2575 142
imp 20096 89
all 20097
imp 20098 89
= 19891 770
imp 20100 89
all 20101
imp 20102 89
imp 136 20103
imp 20099 20104
= 2580 736
imp 20106 89
all 20107
imp 20108 89
= 12329 737
imp 20110 89
all 20111
imp 20112 89
imp 123 20113
imp 20109 20114
all 20115
spec 12350 17 12351
spec 20116 5 20117
spec 20105 1 20118
mp 254 20119 1958
mp 123 20120 1958
mp 18394 20095 20121
intro 20122
intro 20123
intro 20124
gen 20125
gen 20126
gen 20127
gen 20128
mp 272 19880 20129
intro 20130
+ 10093 1
= 20132 10091
imp 20133 89
all 20134
imp 20135 89
= 8251 18
imp 20137 89
all 20138
imp 20139 89
imp 20140 6984
all 20141
spec 181 5 1958
spec 20142 1 20143
spec 179 51 20144
= 184 10091
imp 20146 89
all 20147
imp 20148 89
= 20132 183
imp 20150 89
all 20151
imp 20152 89
+ 8535 1
= 20154 457
imp 20155 89
all 20156
imp 20157 89
= 20154 5
imp 20159 89
all 20160
imp 20161 89
imp 1188 20162
imp 20158 20163
+ 7704 1
= 20165 17
imp 20166 89
all 20167
imp 20168 89
= 20165 5
imp 20170 89
all 20171
imp 20172 89
imp 123 20173
imp 20169 20174
all 20175
spec 140 10091 1958
spec 20176 6 20177
spec 20164 10123 20178
= 10091 6
imp 10095 20162
spec 125 10091 1958
spec 20181 6 20182
subst 11870 6 7691 10112 17398
subst 10095 7691 6 20184 10092
mp 20180 20183 20185
mp 20153 20179 20186
= 7 10091
imp 20188 89
all 20189
imp 20190 89
spec 18002 10123 18003
mp 188 20192 1958
= 208 10123
spec 18517 10123 18518
subst 10126 10123 255 10125 10140
subst 10122 255 10123 20196 10142
mp 20194 20195 20197
mp 20191 20193 20198
mp 20149 20187 20199
mp 20136 20145 20200
intro 20201
gen 20202
gen 20203
mp 248 20131 20204
intro 20205
= 236 235
= 235 13697
imp 20208 1753
imp 1732 20209
= 13697 236
imp 20211 906
imp 6984 20212
all 20213
spec 241 5 1958
spec 20214 17 20215
spec 20210 1 20216
mp 984 20217 18178
* 127 6
= 1 20219
refl 235
law 20221
subst 20220 235 236 1958 20222
mp 20207 20218 20223
subst 555 5 17 20224 4137
mp 37 1958 20225
intro 20226
= 13697 235
imp 20228 3495
imp 147 20229
* 142 208
= 20231 236
imp 20232 3410
imp 5730 20233
all 20234
spec 241 17 1958
spec 20235 5 20236
spec 20230 1 20237
mp 132 20238 1958
mp 237 20239 1958
mp 37 1958 20240
intro 20241
mp 18174 20227 20242
intro 20243
dne 20244
intro 20245
gen 20246
gen 20247
gen 20248
mp 245 20206 20249
intro 20250
= 11337 0
= 142 143
= 1 7710
refl 8539
law 20255
subst 20254 8539 127 8543 20256
subst 20253 0 1 12581 20257
subst 3950 128 17 1958 20258
intro 20259
= 17393 0
= 8202 0
imp 20262 206
spec 233 64 1958
spec 20263 1 20264
+ 8185 5
= 20266 1
= 1 11836
mulS 1 5
law 20269
refl 11337
law 20271
subst 20268 11337 17393 20270 20272
subst 20267 11337 0 1958 20273
mp 20261 20265 20274
mp 206 20260 20275
intro 20276
+ 20219 11337
+ 20219 0
= 20278 20279
+ 1 11836
= 20281 10128
= 11836 0
imp 20282 20283
+ 1 11841
= 20285 13
= 11841 5
imp 20286 20287
all 20288
spec 46 11337 1958
spec 20289 0 20290
spec 20284 20219 20291
* 142 183
+ 20293 11836
= 20294 1
* 128 6
* 5545 183
= 20297 1
* 17 6
* 127 183
= 20300 1
+ 20293 0
= 1 20302
add0 20219
law 20304
refl 20279
law 20306
subst 20303 20279 20219 20305 20307
= 1 20293
refl 20219
law 20310
subst 20309 20219 20299 1958 20311
subst 20301 20219 20279 20308 20312
* 1 183
= 20297 20314
refl 20296
law 20316
subst 20315 128 17 1958 20317
subst 20298 20299 20279 20313 20318
+ 8162 127
+ 64 20320
+ 1 20321
= 1 20297
* 5740 7691
+ 5 142
* 20325 10075
= 20326 1
+ 1 64
+ 20328 20320
+ 10363 1
+ 5 8202
= 20330 20331
spec 22 64 7473
spec 20332 20320 20333
* 1 7691
* 127 7691
+ 20335 20336
* 5 10075
* 142 10075
+ 20338 20339
= 20340 1
+ 20328 20336
+ 10363 20339
= 20343 20330
= 20339 1
+ 127 8162
spec 7929 8162 7930
+ 8373 163
+ 13262 161
= 20349 1
+ 127 163
+ 142 161
= 20352 143
refl 20351
law 20354
subst 20353 163 8162 8917 20355
= 20349 10673
spec 53 127 1958
refl 20348
law 20359
subst 20357 8373 127 20358 20360
subst 20350 20351 20346 20356 20361
* 142 255
+ 13262 772
= 20363 20364
spec 10441 51 10442
spec 20365 5 20366
subst 20345 20348 20346 20362 20367
subst 20345 20346 20320 20347 20368
refl 20342
law 20370
subst 20344 20336 20320 20369 20371
+ 1 20339
= 20340 20373
= 20338 1
+ 52 64
+ 7524 8185
+ 1 8185
= 20377 20378
refl 20376
law 20380
subst 20379 52 1 7586 20381
spec 7593 5 7594
subst 20375 20376 20328 20382 20383
refl 20337
law 20385
subst 20374 20335 20328 20384 20386
subst 20341 20342 20329 20372 20387
* 20325 1
+ 59 772
= 20389 20390
spec 79 127 7604
spec 20391 7691 20392
subst 20327 20337 20329 20388 20393
subst 20327 20329 20322 20334 20394
* 5740 6
* 20325 183
= 20397 20389
refl 20396
law 20399
subst 20398 6 7691 10112 20400
spec 7929 1 7930
subst 20315 128 5740 20402 20317
subst 20298 20396 20324 20401 20403
subst 20298 20324 20322 20395 20404
subst 20323 20296 20322 20405 20317
+ 20320 20328
+ 1036 142
+ 20408 10363
= 20409 1
+ 64 127
+ 1 20411
+ 8162 20412
+ 8185 142
+ 5 20414
+ 1036 20415
= 20416 1
+ 8162 20411
+ 1 20418
+ 1036 20414
+ 5 20420
= 20421 8
+ 1036 8202
+ 8185 9517
= 20423 20424
spec 10565 64 10566
spec 20425 127 20426
refl 20419
law 20428
subst 20422 20418 20321 20427 20429
spec 10565 1 10566
spec 9519 20411 20431
subst 20417 20419 20322 20430 20432
+ 127 20328
+ 8162 20434
+ 142 10363
+ 1036 20436
= 20437 9517
= 20436 1
+ 127 64
+ 1 20440
+ 142 8185
+ 5 20442
= 20443 8
spec 7929 64 7930
refl 20441
law 20446
subst 20444 20440 20411 20445 20447
spec 7951 64 7952
subst 20439 20441 20412 20448 20449
refl 20435
law 20451
subst 20438 20434 20412 20450 20452
+ 20408 1
+ 1036 143
= 20454 20455
+ 8299 5
+ 20457 1
= 20458 10561
all 20459
spec 23 8162 1958
spec 20460 127 20461
spec 20456 20328 20462
subst 20410 20435 20413 20453 20463
subst 20410 20413 20322 20433 20464
+ 20320 11337
+ 20408 11836
= 20467 20454
= 11836 1
= 11836 59
subst 20470 6 7691 10112 20272
subst 20469 20335 20328 20384 20471
refl 20466
law 20473
subst 20468 11337 20328 20472 20474
= 20294 20281
= 20293 1
= 20293 772
subst 20478 6 7691 10112 20311
subst 20477 20336 20320 20369 20479
refl 20278
law 20481
subst 20476 20219 20320 20480 20482
subst 20295 20466 20407 20475 20483
subst 20295 20407 20322 20465 20484
subst 20295 20322 20296 20406 20485
subst 20295 20296 20279 20319 20486
mp 20280 20292 20487
mp 20252 20277 20488
mp 3495 1958 20489
intro 20490
gen 20491
mp 131 1958 20492
intro 20493
dne 20494
intro 20495
intro 20496
gen 20497
gen 20498
gen 20499
mp 242 20251 20500
intro 20501
+ 5 208
= 20503 0
= 208 0
imp 20504 20505
imp 232 20506
all 20507
= 10128 0
imp 20509 15319
ind 232
mp 20510 20511 15334
= 9 0
nz 8
law 20514
s 18
= 20516 1
+ 17 6
= 1 20518
addS 5 1
law 20520
refl 20503
law 20522
subst 20519 20503 9 20521 20523
subst 20517 20503 0 1958 20524
mp 20513 20515 20525
intro 20526
dne 20527
intro 20528
intro 20529
gen 20530
mp 20508 20512 20531
gen 20532
mp 234 20502 20533
intro 20534
spec 4591 1 4592
spec 2057 5 20536
spec 4170 1 4171
mp 123 20538 1958
mp 202 20539 1958
mp 201 20537 20540
mp 219 20541 1958
mp 4577 4578 20542
intro 20543
dne 20544
intro 20545
intro 20546
gen 20547
gen 20548
mp 230 20535 20549
intro 20550
mp 207 17448 1958
spec 252 1 1958
+ 249 5
= 20554 1
= 1 148
refl 150
law 20557
subst 20556 150 17 1958 20558
subst 643 17 150 20559 2125
= 20554 143
+ 51 5740
+ 127 208
+ 142 6
= 1 20564
= 20564 1
+ 127 255
+ 142 7691
= 20568 1
+ 51 128
+ 51 5545
= 20571 255
refl 20570
law 20573
subst 20572 128 5740 20402 20574
+ 142 255
+ 51 143
= 20576 20577
spec 7941 51 7942
spec 20578 1 20579
subst 20569 20570 20562 20575 20580
= 20564 143
refl 20563
law 20583
subst 20582 208 255 10142 20584
subst 20566 20567 20562 20581 20585
subst 20565 20563 20562 20586 20584
+ 8328 1
+ 7673 5
= 20589 1
+ 7673 1
= 20591 20577
spec 9532 127 9533
spec 20592 1 20593
subst 20590 20570 20562 20575 20594
= 20554 13
refl 520
law 20597
subst 20596 457 8328 8553 20598
subst 20555 20588 20562 20595 20599
subst 20555 20562 20563 20587 20600
subst 20561 208 5 10893 20601
subst 20555 150 17 20560 20602
mp 2052 20553 20603
intro 20604
mp 254 1958 20605
intro 20606
gen 20607
mp 211 20552 20608
intro 20609
dne 20610
mp 2055 1958 20611
intro 20612
= 127 128
= 1 8539
refl 10098
law 20616
subst 20615 10098 17 10511 20617
subst 20614 0 1 12581 20618
subst 3368 25 5 1958 20619
mp 37 1958 20620
intro 20621
dne 20622
mp 2055 1958 20623
intro 20624
mp 207 20613 20625
intro 20626
dne 20627
mp 2055 1958 20628
intro 20629
gen 20630
mp 122 1958 20631
intro 20632
dne 20633
intro 20634
intro 20635
gen 20636
gen 20637
mp 226 20551 20638
intro 20639
= 8 183
imp 20641 89
all 20642
imp 20643 89
imp 425 20644
all 20645
imp 221 20646
all 20647
imp 112 89
imp 20649 591
all 20650
ind 221
mp 112 1958 2111
intro 20653
dne 20654
intro 20655
gen 20656
mp 20651 20652 20657
spec 190 1 1958
spec 189 17 20659
spec 18175 1 1958
imp 1508 14736
spec 190 17 1958
spec 20662 1 20663
mp 136 20664 1958
subst 1205 208 5 10893 20665
mp 2055 1958 20666
intro 20667
mp 1227 20661 20668
mp 1223 20660 20669
subst 11823 208 5 10893 20670
mp 13856 1958 20671
intro 20672
gen 20673
mp 211 20552 20674
intro 20675
dne 20676
mp 20644 1958 20677
intro 20678
spec 112 6 1958
subst 11752 0 1 12581 20680
mp 20644 1958 20681
intro 20682
mp 207 20679 20683
intro 20684
dne 20685
intro 20686
gen 20687
intro 20688
gen 20689
mp 20648 20658 20690
mp 222 20640 20691
intro 20692
imp 20505 89
= 6 208
imp 20695 89
all 20696
imp 20697 89
imp 20694 20698
imp 213 20699
all 20700
imp 15319 89
= 0 208
imp 20703 89
all 20704
imp 20705 89
imp 20702 20706
ind 213
mp 15319 1958 2103
intro 20709
dne 20710
intro 20711
mp 20707 20708 20712
= 208 208
spec 20696 1 1958
refl 208
law 20716
mp 20714 20715 20717
intro 20718
intro 20719
intro 20720
gen 20721
mp 20701 20713 20722
mp 214 20693 20723
intro 20724
mp 201 20537 1958
spec 125 1 1958
spec 124 5 20727
subst 555 5 1 1958 4137
mp 345 20728 20729
mp 219 20726 20730
mp 4577 4578 20731
intro 20732
intro 20733
gen 20734
gen 20735
mp 205 20725 20736
intro 20737
nz 1
law 20739
= 20503 10096
+ 1 6
= 20742 10128
= 6 0
imp 20743 20744
+ 1 183
= 20746 13
= 183 5
imp 20747 20748
all 20749
spec 46 208 1958
spec 20750 0 20751
spec 20745 5 20752
= 20518 1
= 1 10098
refl 10096
law 20756
subst 20755 10096 5 10102 20757
subst 10074 5 10096 20758 1958
+ 17 7691
= 20760 1
+ 17 255
= 20762 10084
spec 7782 51 7783
spec 20763 1 20764
subst 20761 9018 10071 10082 20765
= 20518 25
subst 20767 208 255 10142 20523
subst 20754 9017 10071 20766 20768
subst 20754 10071 7 10117 20769
subst 20754 7 10096 20759 20770
mp 20741 20753 20771
mp 20505 20740 20772
mp 89 1958 20773
intro 20774
gen 20775
mp 194 1958 20776
intro 20777
dne 20778
intro 20779
gen 20780
mp 197 20738 20781
intro 20782
spec 14758 1 1958
+ 457 5
= 20785 208
= 1 150
refl 25
law 20788
subst 20787 25 5 1958 20789
subst 555 5 25 20790 4137
= 20785 1
+ 51 42
s 25
s 150
= 1 20795
= 20795 1
+ 42 51
+ 16194 51
= 20799 1
+ 1 10075
spec 9019 17 9021
+ 1 10093
+ 5 8535
= 20804 8
refl 20803
law 20806
subst 20805 10093 10075 10506 20807
+ 16194 1
= 20809 7780
spec 22 17 7473
spec 20810 51 20811
subst 20800 20803 20801 20808 20812
subst 20800 20801 20793 20802 20813
s 42
= 1 20799
+ 42 0
s 20817
+ 16194 0
s 20819
= 20820 208
add0 42
law 20822
refl 20818
law 20824
subst 20821 20817 42 20823 20825
addS 42 0
law 20827
subst 20800 20818 20815 20826 20828
refl 20798
law 20830
subst 20816 20798 20815 20829 20831
= 20795 208
refl 20794
law 20834
subst 20833 25 42 16229 20835
subst 20797 20815 20798 20832 20836
subst 20797 20798 20793 20814 20837
subst 20796 20794 20793 20838 20835
+ 8328 5
= 20840 1
+ 51 150
= 20842 255
refl 10084
law 20844
subst 20843 25 42 16229 20845
= 20588 20570
spec 9532 17 9533
spec 20847 1 20848
subst 20841 10084 20793 20846 20849
= 20785 13
refl 184
law 20852
subst 20851 183 10075 10521 20853
subst 20792 10083 20793 20850 20854
subst 20792 20793 20794 20839 20855
subst 20786 25 5 20791 20856
mp 185 20784 20857
intro 20858
mp 14760 1958 20859
intro 20860
gen 20861
mp 122 1958 20862
intro 20863
dne 20864
intro 20865
gen 20866
gen 20867
mp 191 20783 20868
intro 20869
spec 145 1 1958
+ 128 5
= 20872 18
= 8251 128
= 5545 127
imp 20874 20875
= 5408 8
= 5407 5
imp 20877 20878
all 20879
spec 40 128 1958
spec 20880 17 20881
spec 20876 5 20882
+ 5545 17
= 20884 1
+ 1 16194
+ 148 5
= 1 20887
= 20887 1
+ 16488 5
= 20890 1
+ 5 5740
spec 32 127 7798
+ 17 5545
= 20894 25
refl 7780
law 20896
subst 20895 128 5740 20402 20897
+ 16488 1
+ 17 143
= 20899 20900
spec 7430 127 7431
spec 20901 1 20902
subst 20891 7780 20892 20898 20903
subst 20891 20892 20886 20893 20904
= 20887 13
refl 174
law 20907
subst 20906 150 16194 16513 20908
subst 20889 20809 20886 20905 20909
subst 20888 174 20886 20910 20908
+ 5740 5
+ 20325 17
= 20913 1
+ 1 150
+ 5 148
= 20916 8
refl 20915
law 20918
subst 20917 150 16194 16513 20919
+ 20325 1
= 20921 7950
spec 22 127 7473
spec 20922 5 20923
subst 20914 20915 20886 20920 20924
= 20884 42
refl 20872
law 20927
subst 20926 128 5740 20402 20928
subst 20885 20912 20886 20925 20929
subst 20885 20886 174 20911 20930
subst 20885 174 18 1958 20931
mp 20873 20883 20932
mp 129 20871 20933
intro 20934
mp 147 1958 20935
intro 20936
gen 20937
mp 177 1958 20938
intro 20939
dne 20940
intro 20941
gen 20942
gen 20943
gen 20944
mp 182 20870 20945
intro 20946
= 20027 161
imp 20948 89
all 20949
imp 20950 89
= 20039 12022
imp 20952 89
all 20953
imp 20954 89
+ 8162 772
+ 12022 20956
= 20957 161
spec 20953 20956 1958
+ 1036 64
+ 12040 20960
= 20961 8676
= 1 7314
refl 1382
law 20964
subst 20963 1382 142 1958 20965
subst 1645 142 1382 20966 6622
* 7314 5
+ 1036 20968
+ 12040 20969
* 7314 1
= 20970 20971
= 1 5545
refl 128
law 20974
subst 20973 128 17 1958 20975
subst 643 17 128 20976 2125
= 20970 1
+ 8162 8299
+ 7354 20979
+ 64 20980
* 1382 128
* 7314 5545
= 1 20983
= 20983 1
+ 5 736
* 20986 5740
+ 17 1017
* 20988 20325
= 20989 1
+ 64 8162
+ 7354 8299
+ 20991 20992
+ 8185 1036
+ 7373 13420
+ 20994 20995
= 20996 1
+ 8162 20992
+ 64 20998
+ 1036 20995
+ 8185 21000
= 21001 8202
+ 1036 7400
+ 7373 9517
= 21003 21004
spec 10565 7354 10566
spec 21005 8299 21006
refl 20999
law 21008
subst 21002 20998 20980 21007 21009
+ 20994 1
= 21011 20424
spec 8319 8162 8320
spec 21012 20992 21013
subst 20997 20999 20981 21010 21014
* 5 5740
* 736 5740
+ 21016 21017
* 17 20325
* 1017 20325
+ 21019 21020
= 21021 1
+ 20991 21017
+ 20994 21020
= 21024 21011
= 21020 1
+ 739 12022
+ 8010 12040
= 21028 1
+ 7354 12022
+ 7373 12040
= 21031 7400
spec 8017 127 8018
refl 21030
law 21034
subst 21032 12022 8299 21033 21035
+ 1 12040
= 21028 21037
refl 21027
law 21039
subst 21038 739 7354 8019 21040
subst 21029 21030 20992 21036 21041
* 1017 8
+ 8010 8016
= 21043 21044
spec 16973 1 16974
spec 21045 127 21046
subst 21026 21027 20992 21042 21047
refl 21023
law 21049
subst 21025 21017 20992 21048 21050
+ 1 21020
= 21021 21052
= 21019 1
+ 59 8162
+ 69 1036
= 21056 10385
refl 21055
law 21058
subst 21057 59 64 9577 21059
spec 7541 1 7542
spec 72 127 21061
subst 21054 21055 20991 21060 21062
refl 21018
law 21064
subst 21053 21016 20991 21063 21065
subst 21022 21023 20993 21051 21066
* 20988 1
+ 70 8016
= 21068 21069
* 150 1
+ 394 59
= 21071 21072
all 21073
spec 80 5 1958
spec 21074 736 21075
spec 21070 5740 21076
subst 20990 21018 20993 21067 21077
subst 20990 20993 20981 21015 21078
* 20986 128
* 20988 5545
= 21081 21068
refl 21080
law 21083
subst 21082 128 5740 20402 21084
* 1 5545
= 20983 21086
spec 7635 5 7636
refl 20982
law 21089
subst 21087 1382 20986 21088 21090
subst 20985 21080 20987 21085 21091
subst 20985 20987 20981 21079 21092
subst 20984 20982 20981 21093 21090
+ 7354 8162
+ 64 21095
+ 8299 21096
+ 7373 1036
+ 8185 21098
+ 13420 21099
= 21100 1
+ 8299 21095
+ 64 21102
+ 13420 21098
+ 8185 21104
= 21105 8202
= 21104 1
+ 8299 8162
+ 7354 21108
+ 13420 1036
+ 7373 21110
= 21111 7400
+ 13420 1
+ 1 13420
= 21113 21114
spec 15 8299 1958
spec 21115 8162 21116
refl 21109
law 21118
subst 21112 21108 20979 21117 21119
+ 13420 7400
+ 7373 21113
= 21121 21122
+ 13517 8
+ 13517 1
+ 5 21125
= 21124 21126
all 21127
spec 34 8299 1958
spec 21128 7354 21129
spec 21123 8162 21130
subst 21107 21109 20980 21120 21131
refl 21103
law 21133
subst 21106 21102 20980 21132 21134
+ 13420 8202
+ 8185 21113
= 21136 21137
spec 21128 64 21129
spec 21138 21095 21139
subst 21101 21103 20981 21135 21140
* 1382 1
+ 8162 21142
+ 8299 21143
+ 13420 20969
= 21145 21113
= 20969 1
+ 64 7354
+ 8162 21148
+ 8185 7373
+ 1036 21150
= 21151 1
+ 8162 7354
+ 64 21153
+ 1036 7373
+ 8185 21155
= 21156 8202
spec 10386 7354 10387
refl 21154
law 21159
subst 21157 21153 21095 21158 21160
spec 20425 7354 20426
subst 21152 21154 21096 21161 21162
= 20969 9517
= 20968 1
* 20986 1
* 20988 5
= 21167 1
+ 59 739
+ 69 8010
= 21170 1
+ 64 739
+ 8185 8010
= 21173 8202
refl 21172
law 21175
subst 21174 739 7354 8019 21176
= 21170 8023
refl 21169
law 21179
subst 21178 59 64 9577 21180
subst 21171 21172 21148 21177 21181
spec 21070 1 21076
subst 21168 21169 21148 21182 21183
= 20968 64
refl 21142
law 21186
subst 21185 1382 20986 21088 21187
subst 21165 21166 21148 21184 21188
refl 21143
law 21190
subst 21164 21142 21148 21189 21191
subst 21147 21149 21096 21163 21192
refl 21144
law 21194
subst 21146 21143 21096 21193 21195
+ 1 20969
= 20970 21197
+ 12022 21143
refl 21199
law 21200
subst 21198 12022 8299 21033 21201
subst 20978 21144 21097 21196 21202
subst 20978 21097 20981 21141 21203
subst 20978 20981 20982 21094 21204
subst 20972 128 17 20977 21205
subst 20962 1382 142 20967 21206
mp 20958 20959 21207
intro 21208
mp 20955 1958 21209
intro 21210
gen 21211
mp 131 1958 21212
intro 21213
dne 21214
mp 20951 1958 21215
intro 21216
gen 21217
mp 146 1958 21218
intro 21219
dne 21220
intro 21221
intro 21222
gen 21223
gen 21224
gen 21225
gen 21226
mp 173 20947 21227
intro 21228
+ 736 127
+ 21230 1
= 21231 148
imp 21232 89
all 21233
imp 21234 89
+ 1017 142
+ 21236 1
= 21237 21230
imp 21238 89
all 21239
imp 21240 89
+ 21230 8
= 21242 148
spec 21239 8 1958
+ 21236 18
= 21245 5740
+ 7314 1
= 21245 21247
= 21245 1
+ 127 736
+ 5 21250
+ 1 21251
+ 1382 128
+ 7314 5545
= 1 21254
= 21254 1
+ 20986 5740
+ 20988 20325
= 21258 1
+ 1 21250
+ 5 21260
spec 32 21250 7798
+ 736 5740
+ 5 21263
+ 1017 20325
+ 17 21265
= 21266 25
= 21265 1
+ 1 21230
+ 5 21236
= 21270 8
spec 7635 127 7636
refl 21269
law 21273
subst 21271 21230 21250 21272 21274
+ 1417 8
+ 5 2609
= 21276 21277
all 21278
spec 34 736 1958
spec 21279 1 21280
spec 16185 127 21281
subst 21268 21269 21260 21275 21282
refl 21264
law 21284
subst 21267 21263 21260 21283 21285
+ 20988 1
+ 17 2604
= 21287 21288
spec 7430 736 7431
spec 21289 5740 21290
subst 21259 21264 21261 21286 21291
subst 21259 21261 21252 21262 21292
+ 20986 128
+ 20988 5545
= 21295 21287
refl 21294
law 21297
subst 21296 128 5740 20402 21298
+ 1 5545
= 21254 21300
refl 21253
law 21302
subst 21301 1382 20986 21088 21303
subst 21256 21294 21257 21299 21304
subst 21256 21257 21252 21293 21305
subst 21255 21253 21252 21306 21303
+ 21250 13
+ 142 1017
+ 21309 7482
= 21310 1
+ 1 20986
+ 127 21312
+ 5 20988
+ 142 21314
= 21315 1
+ 127 20986
+ 1 21317
+ 142 20988
+ 5 21319
= 21320 8
+ 142 25
= 21322 20900
spec 7941 5 7942
spec 21323 736 21324
refl 21318
law 21326
subst 21321 21317 21251 21325 21327
spec 7951 20986 7952
subst 21316 21318 21252 21328 21329
+ 736 13
+ 127 21331
+ 1017 7482
+ 142 21333
= 21334 143
= 21333 1
+ 1 1382
+ 5 7314
= 21338 8
refl 21337
law 21340
subst 21339 1382 20986 21088 21341
spec 16185 5 21281
subst 21336 21337 21312 21342 21343
refl 21332
law 21345
subst 21335 21331 21312 21344 21346
+ 21309 1
+ 142 2604
= 21348 21349
= 16705 7938
all 21351
spec 23 127 1958
spec 21352 736 21353
spec 21350 13 21354
subst 21311 21332 21313 21347 21355
subst 21311 21313 21252 21330 21356
+ 21250 8
+ 21309 18
= 21359 21348
refl 21358
law 21361
subst 21360 8 13 7740 21362
+ 1 18
= 21245 21364
refl 21242
law 21366
subst 21365 21230 21250 21272 21367
subst 21249 21358 21308 21363 21368
subst 21249 21308 21252 21357 21369
subst 21249 21252 21253 21307 21370
subst 21248 128 17 20977 21371
subst 21246 1382 142 20967 21372
mp 21243 21244 21373
intro 21374
mp 21241 1958 21375
intro 21376
gen 21377
mp 131 1958 21378
intro 21379
dne 21380
mp 21235 1958 21381
intro 21382
gen 21383
mp 146 1958 21384
intro 21385
dne 21386
intro 21387
intro 21388
gen 21389
gen 21390
gen 21391
gen 21392
mp 160 21229 21393
intro 21394
= 7949 17
spec 14750 8 1958
+ 736 18
= 21398 1
= 21398 13
= 1 5407
subst 21401 5545 127 1958 5552
subst 1835 127 5545 21402 2154
+ 1 20325
+ 5407 5
= 1 21405
= 21405 1
+ 5737 5
= 21408 1
+ 5 6653
spec 32 142 7798
+ 17 1382
= 21412 25
spec 7705 1 7706
refl 7950
law 21415
subst 21413 143 6653 21414 21416
+ 5737 1
+ 17 1167
= 21418 21419
spec 7430 142 7431
spec 21420 1 21421
subst 21409 7950 21410 21417 21422
subst 21409 21410 21404 21411 21423
= 21405 13
spec 7705 5 7706
refl 8251
law 21427
subst 21425 5545 20325 21426 21428
subst 21407 20921 21404 21424 21429
subst 21406 8251 21404 21430 21428
+ 142 13
+ 736 7482
= 21433 1
+ 5 5407
= 21435 8
refl 21300
law 21437
subst 21436 5545 20325 21426 21438
spec 16186 1 16187
spec 7940 5 21440
subst 21434 21300 21404 21439 21441
= 21398 1167
refl 7949
law 21444
subst 21443 8 13 7740 21445
subst 21399 21432 21404 21442 21446
subst 21399 21404 8251 21431 21447
subst 21400 5545 127 21403 21448
subst 21399 128 17 20977 21449
mp 21396 21397 21450
intro 21451
mp 14752 1958 21452
intro 21453
gen 21454
mp 131 1958 21455
intro 21456
dne 21457
mp 6984 1958 21458
intro 21459
gen 21460
mp 131 1958 21461
intro 21462
dne 21463
intro 21464
intro 21465
gen 21466
gen 21467
gen 21468
mp 141 21395 21469
intro 21470
= 10096 1
spec 121 0 1958
= 10098 1
subst 21474 5 1 1958 10102
mp 21472 21473 21475
intro 21476
intro 21477
gen 21478
gen 21479
mp 126 21471 21480
intro 21481
= 10123 208
spec 115 51 1958
= 1 6
subst 21485 208 255 10142 20717
subst 10127 255 208 21486 10125
mp 21483 21484 21487
intro 21488
gen 21489
mp 118 21482 21490
intro 21491
spec 110 1 1958
mp 3 21493 14491
intro 21494
gen 21495
mp 113 21492 21496
intro 21497
= 10128 1
spec 105 0 1958
mp 21499 21500 10132
intro 21501
gen 21502
mp 108 21498 21503
intro 21504
* 1 0
= 21506 0
spec 100 0 1958
mul0 1
law 21509
mp 21507 21508 21510
intro 21511
gen 21512
mp 103 21505 21513
intro 21514
spec 95 1 1958
mp 56 21516 8094
intro 21517
gen 21518
mp 98 21515 21519
intro 21520
spec 90 51 1958
mp 53 21522 7586
intro 21523
gen 21524
mp 93 21521 21525
intro 21526
* 69 208
* 17 236
= 21528 21529
imp 84 21530
all 21531
* 59 0
* 5 21506
= 21533 21534
ind 84
* 69 0
= 21537 1
= 14296 70
= 1 12715
refl 21506
law 21541
subst 21540 21506 0 21510 21542
refl 12715
law 21544
subst 21539 0 21506 21543 21545
= 1 14296
subst 21547 12715 0 12717 21545
subst 2094 12715 21534 21546 21548
mul0 59
law 21550
subst 21538 0 21534 21549 21551
mp 21535 21536 21552
* 839 6
= 21554 1
+ 82 69
* 839 5
+ 21557 839
= 21558 1
+ 83 69
+ 10816 839
= 21561 1
+ 59 5
* 17 21563
+ 69 17
* 127 21565
= 21566 394
= 1 20299
mulS 5 1
law 21569
refl 236
law 21571
subst 21568 236 21563 21570 21572
refl 21564
law 21574
subst 21567 21563 236 21573 21575
= 1 21566
* 127 628
+ 10816 394
= 21578 21579
spec 8386 59 8387
spec 21580 5 21581
subst 21577 21564 21560 21582 21575
subst 21562 21564 21529 21576 21583
= 21558 9881
refl 21556
law 21586
subst 21585 82 83 1958 21587
subst 21559 21560 21529 21584 21588
mulS 69 1
law 21590
subst 21555 21556 21529 21589 21591
intro 21592
gen 21593
mp 21532 21553 21594
gen 21595
gen 21596
mp 87 21527 21597
intro 21598
* 16674 5
= 21600 1
* 1 18
* 5 16674
= 21603 1
+ 9485 64
+ 8162 8185
= 21606 1
+ 70 64
+ 163 8185
= 21609 12028
spec 66 1 1958
spec 65 5 21611
refl 21608
law 21613
subst 21610 64 59 21612 21614
= 21606 20378
spec 65 17 21611
refl 21605
law 21618
subst 21616 9485 70 21617 21619
subst 21607 21608 77 21615 21620
* 5 128
+ 8162 59
= 21622 21623
spec 73 17 7578
spec 21624 5 21625
subst 21604 21605 77 21621 21626
* 16674 1
* 1 16674
= 21628 21629
spec 66 18 1958
spec 21630 1 21631
subst 21601 21602 77 21627 21632
gen 21633
gen 21634
gen 21635
mp 81 21599 21636
intro 21637
* 17 20503
+ 69 235
= 21639 21640
imp 72 21641
all 21642
* 5 10128
+ 59 12715
= 21644 21645
ind 72
* 17 10096
= 21648 1
+ 59 0
+ 69 0
= 21651 628
refl 21650
law 21653
subst 21652 0 12715 21548 21654
= 1 21651
add0 59
law 21657
subst 21656 21650 59 21658 21654
subst 12714 21650 21645 21655 21659
= 21648 70
refl 21644
law 21662
subst 21661 10128 1 10132 21663
subst 21649 59 21645 21660 21664
mp 21646 21647 21665
* 127 20518
= 21667 1
* 17 9
* 127 20516
= 21670 1
+ 68 17
* 127 18
+ 21673 127
= 21674 1
+ 71 17
+ 839 163
+ 21677 127
= 21678 1
+ 70 17
+ 69 21680
+ 163 127
+ 839 21682
= 21683 840
mulS 17 1
law 21685
subst 20220 235 21680 21686 20222
refl 21681
law 21688
subst 21684 21680 235 21687 21689
+ 21677 1
+ 839 12028
= 21691 21692
+ 14543 1
+ 891 8
= 21694 21695
all 21696
spec 23 69 1958
spec 21697 70 21698
spec 21693 17 21699
subst 21679 21681 21640 21690 21700
= 21674 5740
refl 21672
law 21703
subst 21702 68 71 1958 21704
subst 21675 21676 21640 21701 21705
mulS 17 8
law 21707
subst 21671 21672 21640 21706 21708
= 21667 394
refl 21639
law 21711
subst 21710 20503 9 20521 21712
subst 21668 21669 21640 21709 21713
intro 21714
gen 21715
mp 21643 21666 21716
gen 21717
gen 21718
mp 75 21638 21719
intro 21720
= 236 11664
imp 65 21722
all 21723
= 21506 48
ind 65
= 12715 1
subst 19035 48 0 19034 19037
subst 21727 0 48 21728 21510
mp 21725 21726 21729
= 20299 1
= 21565 1
+ 64 5
* 6 17
= 1 21734
spec 62 1 1958
spec 61 5 21736
refl 11664
law 21738
subst 21735 11664 21733 21737 21739
= 21565 42
refl 21563
law 21742
subst 21741 59 64 1958 21743
subst 21732 21733 11664 21740 21744
subst 21731 21563 11664 21745 21570
intro 21746
gen 21747
mp 21724 21730 21748
gen 21749
mp 67 21721 21750
intro 21751
* 6 208
+ 236 208
= 21753 21754
imp 61 21755
all 21756
+ 21506 0
= 17276 21758
ind 61
= 17280 1
+ 12715 0
= 1 21762
add0 21506
law 21764
refl 21758
law 21766
subst 21763 21758 21506 21765 21767
subst 2094 21506 21758 21768 21543
subst 21761 0 21758 21769 17284
mp 21759 21760 21770
* 183 6
= 21772 1
+ 10350 183
= 21774 1
+ 60 6
+ 69 5
+ 21777 183
= 21778 1
+ 60 5
s 21780
+ 21777 17
s 21782
= 21783 1
+ 21563 1
s 21785
+ 21565 5
s 21787
= 21788 1
+ 21563 208
+ 21565 6
= 21791 20742
refl 21790
law 21793
subst 21792 21563 236 21573 21794
= 1 21791
addS 21563 1
law 21797
subst 21796 21790 21786 21798 21794
subst 21789 21790 21754 21795 21799
= 21783 208
+ 21777 1
+ 628 5
= 21802 21803
+ 1352 1
+ 840 5
= 21805 21806
all 21807
spec 29 59 1958
spec 21808 1 21809
spec 21804 5 21810
refl 21781
law 21812
subst 21801 21780 21785 21811 21813
subst 21784 21786 21754 21800 21814
addS 60 5
law 21816
subst 21779 21781 21754 21815 21817
= 21774 20746
subst 21819 58 60 1958 17405
subst 21775 21776 21754 21818 21820
mulS 6 1
law 21822
subst 21773 17403 21754 21821 21823
intro 21824
gen 21825
mp 21757 21771 21826
gen 21827
mp 63 21752 21828
intro 21829
* 51 208
= 21831 208
imp 56 21832
all 21833
* 51 0
= 21835 0
ind 56
mul0 51
law 21838
mp 21836 21837 21839
* 51 6
= 21841 1
+ 55 51
+ 7999 51
= 21844 1
+ 55 0
s 21846
+ 7999 0
s 21848
= 21849 1
subst 18522 55 1 1958 18524
= 21849 208
add0 55
law 21853
refl 21847
law 21855
subst 21852 21846 55 21854 21856
subst 21850 18513 208 21851 21857
addS 55 0
law 21859
subst 21845 21847 208 21858 21860
mulS 51 1
law 21862
subst 21842 21843 208 21861 21863
intro 21864
gen 21865
mp 21834 21840 21866
mp 57 21830 21867
intro 21868
= 7524 1
+ 21506 1
+ 12715 5
= 21872 1
= 21872 13
refl 21871
law 21875
subst 21874 21506 0 21510 21876
subst 21873 2 1 14491 21877
mulS 1 0
law 21879
subst 21870 21871 1 21878 21880
gen 21881
mp 54 21869 21882
intro 21883
* 0 208
= 21885 0
imp 49 21886
all 21887
= 408 0
ind 49
mp 21889 21890 18882
* 0 6
= 21892 1
+ 48 0
+ 14494 0
= 21895 1
add0 48
law 21897
subst 21896 48 0 1958 21898
mulS 0 1
law 21900
subst 21893 21894 0 21899 21901
intro 21902
gen 21903
mp 21888 21891 21904
mp 50 21884 21905
intro 21906
= 128 25
imp 21908 3495
= 143 8
imp 21910 3410
all 21911
spec 40 17 1958
spec 21912 5 21913
spec 21909 1 21914
= 150 1
= 16194 1
spec 14 5 10124
subst 21917 13 8 21918 1958
subst 21916 42 8 21919 16229
mp 36 21915 21920
intro 21921
gen 21922
gen 21923
gen 21924
mp 47 21907 21925
intro 21926
+ 17 208
= 21928 20503
imp 21929 37
imp 38 21930
all 21931
= 10096 10128
imp 21933 119
ind 38
subst 21474 10128 1 10132 1958
subst 907 10096 1 21936 20758
intro 21937
mp 21934 21935 21938
= 20794 9
inj 25 8
law 21941
+ 127 6
= 21943 1
subst 21944 20503 9 20521 1958
= 1 21943
addS 17 1
law 21947
refl 21928
law 21949
subst 21946 21928 20794 21948 21950
subst 20797 21928 9 21945 21951
mp 21940 21942 21952
mp 36 1958 21953
intro 21954
intro 21955
gen 21956
mp 21932 21939 21957
gen 21958
gen 21959
mp 41 21927 21960
intro 21961
+ 127 18
= 21963 1
+ 16674 5
= 21965 1
+ 7482 1
+ 16755 1
= 21968 8229
spec 7430 17 7431
spec 21969 1 21970
= 21965 13
spec 5741 5 5742
refl 19
law 21974
subst 21972 18 7482 21973 21975
subst 21966 21967 31 21971 21976
= 1 21965
+ 16674 1
= 21979 8228
spec 8253 5 8254
spec 21980 1 21981
subst 21978 19 20 21982 21975
subst 21964 19 31 21977 21983
gen 21984
gen 21985
gen 21986
mp 35 21962 21987
intro 21988
+ 17 13
+ 150 17
= 1 21991
spec 8253 1 8254
spec 7429 5 21993
refl 26
law 21995
subst 21992 26 21990 21994 21996
= 21963 128
refl 20
law 21999
subst 21998 8 13 7740 22000
subst 21964 21990 26 21997 22001
subst 21966 20 26 22002 21982
gen 22003
gen 22004
gen 22005
mp 30 21989 22006
intro 22007
+ 18 208
+ 17 20503
= 22009 22010
imp 21 22011
all 22012
+ 8 0
+ 5 10128
= 22014 22015
ind 21
+ 18 0
= 22018 1
= 18 25
= 1 10096
refl 10128
law 22022
subst 22021 10128 1 10132 22023
refl 8
law 22025
subst 22020 1 10128 22024 22026
add0 8
law 22028
subst 22019 8 22015 22027 22029
mp 22016 22017 22030
+ 16674 6
= 22032 1
s 19
s 21965
= 22035 1
s 20
s 21963
= 22038 1
+ 17 9
+ 127 20516
= 22041 128
refl 22040
law 22043
subst 22042 9 20503 20524 22044
= 1 22041
addS 17 8
law 22047
subst 22046 22040 22037 22048 22044
subst 22039 22040 22010 22045 22049
= 22035 208
refl 22034
law 22052
subst 22051 19 20 1958 22053
subst 22036 22037 22010 22050 22054
addS 18 1
law 22056
subst 22033 22034 22010 22055 22057
intro 22058
gen 22059
mp 22013 22031 22060
gen 22061
gen 22062
mp 24 22008 22063
intro 22064
= 20503 10066
imp 14 22066
all 22067
= 10128 2
ind 14
= 1 16699
refl 2
law 22072
subst 22071 2 1 14491 22073
subst 21472 1 2 22074 10132
mp 22069 22070 22075
s 13
= 1 10069
spec 11 1 1958
spec 10 5 22079
subst 22078 10066 22077 22080 10144
= 20516 208
refl 9
law 22083
subst 22082 8 13 1958 22084
subst 20517 22077 10066 22081 22085
subst 20754 9 10066 22086 20521
intro 22087
gen 22088
mp 22068 22076 22089
gen 22090
mp 16 22065 22091
intro 22092
+ 6 208
s 20503
= 22094 22095
imp 10 22096
all 22097
+ 208 0
= 22099 10129
ind 10
+ 6 0
= 22102 1
subst 20695 1 10128 22024 20717
add0 208
law 22105
subst 22103 208 10129 22104 22106
mp 22100 22101 22107
+ 183 6
= 22109 1
s 7
s 10072
= 22112 1
s 9
s 20516
= 22115 208
refl 22114
law 22117
subst 22116 9 20503 20524 22118
= 22112 208
refl 22111
law 22121
subst 22120 7 9 1958 22122
subst 22113 22114 22095 22119 22123
addS 6 1
law 22125
subst 22110 22111 22095 22124 22126
intro 22127
gen 22128
mp 22098 22108 22129
gen 22130
mp 12 22093 22131
intro 22132
+ 0 208
= 22134 208
imp 3 22135
all 22136
= 18877 0
ind 3
mp 22138 22139 18879
+ 0 6
= 22141 1
s 2
s 16699
= 22144 208
refl 22143
law 22146
subst 22145 2 1 1958 22147
addS 0 1
law 22149
subst 22142 22143 208 22148 22150
intro 22151
gen 22152
mp 22137 22140 22153
mp 4 22133 22154"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((((((n2 * n2) * n1) = n0) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n3 * n3) * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False)))) → (n0 = n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((n0 * n0) * n1) = n2) → (((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → (((((∀ n5 : Nat, ((((n4 * n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ n4) * (Nat.succ n4))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n0 + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 * n3) + n1)) + n4) = (n2 * n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → ((((n0 * n4) + n1) = ((n2 * n4) + n3)) → (((n0 = n2) → ((n1 = n3) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((((n2 * n2) * n1) = n0) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((n3 * n3) * n4) = n1)) → (n3 = (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1))))) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n2 * n3) = n0))))) → (n0 = n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((n0 * n0) * n1) = n2) → ((∃ n5 : Nat, ((n2 + n5) = n3)) → (((∃ n5 : Nat, (((n4 * n4) + n5) = n3)) ∧ (∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ n4) * (Nat.succ n4))))) → (∃ n5 : Nat, ((n0 + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ ((n0 * n3) + n1)) + n4) = (n2 * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → ((((n0 * n4) + n1) = ((n2 * n4) + n3)) → ((n0 = n2) ∧ (n1 = n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, ((n1 + n4) = n0)))))))))))))) :=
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
