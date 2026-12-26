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
  peanis_table% "v n1
z
= 0 1
v n0
= 3 1
imp 2 4
s 1
+ 6 3
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
v n3
= 15 16
imp 17 10
all 18
imp 19 10
* 8 0
+ 21 3
= 22 16
imp 23 10
imp 20 24
imp 25 10
imp 26 10
all 27
imp 28 10
imp 13 29
imp 30 10
imp 5 31
imp 32 10
* 8 3
= 34 16
imp 35 10
all 36
imp 37 10
* 0 3
= 39 8
imp 38 40
imp 40 38
imp 42 10
imp 41 43
imp 44 10
imp 33 45
all 46
all 47
all 48
= 16 1
imp 50 10
* 16 3
v n4
= 52 53
imp 54 10
all 55
imp 56 10
= 8 1
imp 58 2
= 7 16
imp 60 10
all 61
imp 62 10
= 15 53
imp 64 10
all 65
imp 66 10
* 16 8
+ 68 3
= 69 53
imp 70 10
imp 67 71
imp 72 10
imp 73 10
all 74
imp 75 10
imp 63 76
imp 77 10
imp 59 78
imp 79 10
= 22 53
imp 81 10
imp 20 82
imp 83 10
imp 84 10
all 85
imp 86 10
imp 13 87
imp 88 10
imp 5 89
imp 90 10
= 34 53
imp 92 10
all 93
imp 94 10
+ 8 3
= 96 53
imp 97 10
all 98
imp 99 10
= 3 8
imp 101 10
imp 100 102
imp 103 10
imp 104 10
imp 95 105
imp 106 10
imp 107 10
imp 13 108
imp 109 10
imp 91 110
imp 80 111
imp 57 112
imp 51 113
all 114
all 115
all 116
all 117
= 53 1
imp 119 10
s 53
+ 121 3
= 122 16
imp 123 10
all 124
imp 125 10
* 53 3
v n5
= 127 128
imp 129 10
all 130
imp 131 10
= 52 128
imp 133 10
all 134
imp 135 10
imp 50 2
= 7 53
imp 138 10
all 139
imp 140 10
= 15 128
imp 142 10
all 143
imp 144 10
* 53 8
+ 146 3
= 147 128
imp 148 10
imp 145 149
imp 150 10
imp 151 10
all 152
imp 153 10
imp 141 154
imp 155 10
imp 137 156
imp 157 10
imp 58 4
* 16 0
+ 160 3
= 161 128
imp 162 10
imp 67 163
imp 164 10
imp 165 10
all 166
imp 167 10
imp 63 168
imp 169 10
imp 159 170
imp 171 10
= 15 8
imp 173 10
all 174
imp 175 10
imp 172 176
imp 158 177
imp 136 178
imp 132 179
imp 126 180
imp 120 181
all 182
all 183
all 184
all 185
all 186
imp 187 10
imp 118 188
imp 189 10
imp 190 10
imp 49 191
imp 192 10"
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
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
= 8 0
imp 196 171
all 197
all 198
* 17 173
* 5 173
= 200 201
imp 202 37
imp 106 203
all 204
all 205
all 206
all 203
all 208
all 209
+ 51 1
= 211 5
imp 212 83
all 213
imp 214 83
imp 215 177
all 216
= 7 17
imp 218 83
all 219
imp 220 83
imp 180 221
all 222
all 223
s 116
+ 225 1
v n5
s 227
= 226 228
imp 229 83
all 230
imp 231 83
* 225 5
+ 233 101
= 234 227
* 225 1
+ 236 17
= 237 227
imp 238 184
imp 235 239
imp 232 240
all 241
all 242
all 243
all 244
all 245
all 246
s 101
+ 248 1
= 249 227
imp 250 83
all 251
imp 252 83
* 116 101
+ 254 17
= 255 227
imp 256 83
imp 253 257
imp 258 83
= 7 227
imp 260 83
all 261
imp 262 83
* 116 5
+ 264 1
= 265 227
imp 266 83
imp 263 267
imp 268 83
= 101 5
= 17 1
imp 271 83
imp 270 272
imp 273 83
imp 269 274
imp 259 275
all 276
all 277
all 278
all 279
all 280
all 281
= 17 0
= 5 0
imp 283 284
= 211 101
imp 286 83
all 287
imp 288 83
= 7 116
imp 290 83
all 291
imp 292 83
* 101 17
+ 294 1
= 295 116
imp 296 83
imp 293 297
imp 298 83
imp 299 83
all 300
imp 301 83
imp 289 302
imp 303 83
imp 285 304
imp 305 83
imp 283 171
+ 137 1
= 308 116
imp 309 83
imp 293 310
imp 311 83
imp 312 83
all 313
imp 314 83
imp 289 315
imp 316 83
imp 307 317
imp 318 83
imp 319 93
imp 306 320
all 321
all 322
all 323
all 324
= 7 101
imp 326 83
all 327
imp 328 83
+ 69 1
= 330 101
imp 331 83
imp 329 332
imp 333 83
imp 334 306
all 335
all 336
all 337
all 338
* 101 1
= 340 17
imp 341 83
all 342
imp 343 83
= 308 17
imp 345 83
imp 293 346
imp 347 83
imp 348 83
all 349
imp 350 83
imp 289 351
imp 352 83
imp 307 353
imp 354 83
= 70 5
imp 355 356
imp 344 357
all 358
all 359
all 360
imp 284 171
= 211 17
imp 363 83
all 364
imp 365 83
imp 334 83
all 367
imp 368 83
imp 366 369
imp 370 83
imp 362 371
imp 372 83
= 70 101
imp 374 83
all 375
imp 376 83
= 59 17
imp 377 378
imp 378 377
imp 380 83
imp 379 381
imp 382 83
imp 373 383
all 384
all 385
all 386
= 25 69
imp 388 83
all 389
imp 390 83
imp 215 391
all 392
all 393
imp 356 83
all 395
imp 396 83
imp 172 97
imp 397 398
all 399
all 400
= 101 0
imp 402 83
= 340 116
imp 404 83
all 405
imp 406 83
= 330 116
imp 408 83
imp 329 409
imp 410 83
imp 411 83
all 412
imp 413 83
imp 366 414
imp 415 83
imp 362 416
imp 417 83
= 70 116
imp 419 83
all 420
imp 421 83
= 25 116
imp 423 83
all 424
imp 425 83
= 1 17
imp 427 83
imp 426 428
imp 429 83
imp 430 83
imp 422 431
imp 432 83
imp 433 83
imp 366 434
imp 435 83
imp 418 436
imp 306 437
imp 407 438
imp 403 439
all 440
all 441
all 442
all 443
= 226 101
imp 445 83
all 446
imp 447 83
s 135
+ 449 1
= 450 137
imp 451 83
all 452
imp 453 83
imp 97 454
imp 366 455
imp 448 456
all 457
all 458
all 459
all 460
imp 166 83
imp 462 184
all 463
all 464
= 116 0
imp 466 83
* 116 1
= 468 227
imp 469 83
all 470
imp 471 83
= 340 227
imp 473 83
all 474
imp 475 83
imp 402 284
= 211 116
imp 478 83
all 479
imp 480 83
= 136 227
imp 482 83
imp 263 483
imp 484 83
imp 485 83
all 486
imp 487 83
imp 481 488
imp 489 83
imp 477 490
imp 491 83
= 308 227
imp 493 83
imp 293 494
imp 495 83
imp 496 83
all 497
imp 498 83
imp 289 499
imp 500 83
imp 307 501
imp 502 83
imp 503 221
imp 492 504
imp 476 505
imp 472 506
imp 448 507
imp 467 508
all 509
all 510
all 511
all 512
all 513
imp 514 83
imp 444 515
imp 516 83
hyp
mp 387 518 518
mp 444 518 518
mp 514 520 518
intro 521
mp 517 519 522
intro 523
intro 524
+ 228 1
= 526 227
imp 527 83
all 528
imp 529 83
spec 161 116 518
v n6
= 7 532
imp 533 83
all 534
imp 535 83
* 227 1
= 537 532
imp 538 83
all 539
imp 540 83
imp 466 171
= 211 227
imp 543 83
all 544
imp 545 83
* 227 5
+ 547 1
= 548 532
imp 549 83
imp 536 550
imp 551 83
imp 552 83
all 553
imp 554 83
imp 546 555
imp 556 83
imp 542 557
imp 558 83
imp 559 469
imp 541 560
* 532 1
= 562 17
imp 563 83
all 564
imp 565 83
= 227 0
imp 567 171
= 211 532
imp 569 83
all 570
imp 571 83
v n7
= 7 573
imp 574 83
all 575
imp 576 83
* 532 5
+ 578 1
= 579 17
imp 580 83
imp 577 581
imp 582 83
imp 583 83
all 584
imp 585 83
imp 572 586
imp 587 83
imp 568 588
imp 589 83
= 537 5
imp 590 591
imp 566 592
all 593
spec 360 101 518
spec 594 116 595
spec 561 5 596
mp 472 597 518
mp 492 598 518
* 227 101
s 600
+ 601 1
= 602 5
imp 603 83
all 604
imp 605 83
= 468 532
imp 607 83
all 608
imp 609 83
imp 402 171
= 265 532
imp 612 83
imp 263 613
imp 614 83
imp 615 83
all 616
imp 617 83
imp 481 618
imp 619 83
imp 611 620
imp 621 83
imp 622 473
imp 610 623
= 537 17
imp 625 83
all 626
imp 627 83
= 548 17
imp 629 83
imp 536 630
imp 631 83
imp 632 83
all 633
imp 634 83
imp 546 635
imp 636 83
imp 542 637
imp 638 83
= 468 5
imp 639 640
imp 628 641
all 642
spec 360 17 518
spec 643 116 644
spec 624 1 645
mp 476 646 518
mp 503 647 518
= 526 116
imp 649 83
all 650
imp 651 83
= 602 264
imp 653 83
all 654
imp 655 83
imp 110 656
imp 289 657
imp 652 658
s 532
+ 660 1
= 661 227
imp 662 83
all 663
imp 664 83
* 532 17
s 666
+ 667 1
= 668 547
imp 669 83
all 670
imp 671 83
imp 97 672
imp 366 673
imp 665 674
all 675
s 573
+ 677 1
= 678 101
imp 679 83
all 680
imp 681 83
* 573 17
s 683
+ 684 1
= 685 137
imp 686 83
all 687
imp 688 83
imp 97 689
imp 366 690
imp 682 691
all 692
all 693
spec 460 101 518
spec 694 17 695
spec 676 5 696
spec 659 1 697
mp 448 698 518
= 0 5
imp 700 83
= 2 17
imp 702 83
all 703
imp 704 83
= 0 1
imp 706 83
imp 707 215
imp 91 708
spec 190 0 518
spec 709 5 710
spec 91 5 518
mp 705 711 712
= 227 1
= 135 1
* 101 0
mul0 101
law 717
= 135 468
refl 137
law 720
subst 719 5 0 518 721
subst 715 716 0 718 722
= 1 135
subst 724 137 116 599 721
subst 714 137 0 723 725
mp 466 518 726
intro 727
refl 0
law 729
subst 171 0 5 518 730
mp 284 728 731
intro 732
mp 701 713 733
mp 366 699 734
imp 221 83
spec 464 1 518
spec 463 5 737
mp 736 738 518
mp 97 735 739
subst 606 70 116 648 740
subst 536 137 116 599 741
mp 530 531 742
intro 743
dne 744
intro 745
intro 746
intro 747
intro 748
intro 749
intro 750
gen 751
gen 752
gen 753
gen 754
gen 755
mp 514 525 756
intro 757
imp 184 83
spec 223 1 518
spec 222 5 760
mp 759 761 518
mp 166 518 762
intro 763
dne 764
intro 765
gen 766
gen 767
mp 465 758 768
intro 769
* 225 17
+ 771 1
= 772 137
imp 773 83
all 774
imp 775 83
= 450 771
imp 777 83
all 778
imp 779 83
* 228 101
= 602 781
imp 782 83
all 783
imp 784 83
+ 781 1
= 786 5
imp 787 83
all 788
imp 789 83
imp 790 606
imp 785 791
* 532 116
s 793
+ 794 1
= 795 17
imp 796 83
all 797
imp 798 83
= 795 5
imp 800 83
all 801
imp 802 83
imp 97 803
imp 799 804
all 805
* 248 5
s 137
spec 114 808 518
spec 806 807 809
spec 792 70 810
+ 135 51
+ 812 1
= 813 771
imp 814 83
all 815
imp 816 83
= 450 812
imp 818 83
all 819
imp 820 83
+ 600 51
= 602 822
imp 823 83
all 824
imp 825 83
+ 822 1
= 827 5
imp 828 83
all 829
imp 830 83
imp 831 606
imp 826 832
+ 137 51
spec 806 834 809
spec 833 807 835
= 808 834
= 449 1
imp 838 606
spec 99 808 518
spec 839 834 840
* 5 101
+ 51 842
= 1 812
= 812 1
+ 842 51
* 17 116
+ 847 1
+ 1 847
= 848 849
spec 15 842 518
spec 850 51 851
+ 1 51
= 812 853
* 1 116
= 468 855
spec 66 101 518
spec 856 5 857
refl 834
law 859
subst 854 137 842 858 860
subst 845 846 843 852 861
subst 844 834 843 862 860
s 842
+ 847 51
= 1 865
= 865 1
+ 842 0
s 868
+ 847 0
s 870
= 871 173
add0 842
law 873
refl 869
law 875
subst 872 868 842 874 876
addS 842 0
law 878
subst 867 869 864 877 879
refl 846
law 881
subst 866 846 864 880 882
= 449 173
refl 808
law 885
subst 884 137 842 858 886
subst 838 864 846 883 887
subst 838 846 843 852 888
subst 838 843 834 863 889
mp 837 841 890
mp 821 836 891
+ 135 17
+ 893 1
= 894 771
imp 895 83
all 896
imp 897 83
= 813 893
imp 899 83
all 900
imp 901 83
+ 600 101
= 827 903
imp 904 83
all 905
imp 906 83
+ 903 1
= 908 5
imp 909 83
all 910
imp 911 83
imp 912 831
imp 907 913
+ 793 51
+ 915 1
= 916 17
imp 917 83
all 918
imp 919 83
= 916 5
imp 921 83
all 922
imp 923 83
imp 97 924
imp 920 925
all 926
+ 137 5
spec 114 834 518
spec 927 928 929
spec 914 807 930
= 136 135
imp 932 83
all 933
imp 934 83
+ 600 1
= 936 600
imp 937 83
all 938
imp 939 83
+ 600 5
= 827 941
imp 942 83
all 943
imp 944 83
imp 215 945
imp 940 946
+ 793 1
= 948 793
imp 949 83
all 950
imp 951 83
+ 793 17
+ 953 1
+ 793 5
= 954 955
imp 956 83
all 957
imp 958 83
imp 97 959
imp 952 960
all 961
* 573 227
+ 963 1
= 964 101
imp 965 83
all 966
imp 967 83
+ 963 17
+ 969 1
= 970 124
imp 971 83
all 972
imp 973 83
imp 97 974
imp 968 975
all 976
all 977
spec 133 137 518
spec 978 137 979
spec 962 51 980
spec 947 5 981
spec 86 137 518
mp 935 982 983
mp 366 984 518
mp 902 931 985
= 928 807
= 893 1
imp 988 912
spec 99 928 518
spec 989 807 990
+ 5 842
= 1 771
= 771 1
+ 51 101
* 995 5
+ 51 116
* 997 17
= 998 1
* 51 5
+ 1000 137
* 51 17
+ 1002 135
= 1003 1
+ 5 137
+ 17 135
= 1006 25
refl 1005
law 1008
subst 1007 137 842 858 1009
+ 1 135
= 1003 1011
spec 56 5 518
refl 1001
law 1014
subst 1012 1000 5 1013 1015
subst 1004 1005 992 1010 1016
* 997 1
+ 55 468
= 1018 1019
+ 51 5
* 1021 1
+ 55 59
= 1022 1023
all 1024
spec 80 51 518
spec 1025 101 1026
spec 1020 5 1027
subst 999 1001 992 1017 1028
* 1 17
= 771 1030
= 225 1
+ 101 51
+ 1 116
= 117 1034
spec 15 101 518
spec 1035 51 1036
+ 116 51
= 1 1038
= 1038 1
+ 101 0
s 1041
+ 116 0
s 1043
= 1044 173
add0 101
law 1046
refl 1042
law 1048
subst 1045 1041 101 1047 1049
addS 101 0
law 1051
subst 1040 1042 248 1050 1052
refl 1033
law 1054
subst 1039 1033 248 1053 1055
subst 1032 1033 995 1037 1056
refl 807
law 1058
subst 1031 248 995 1057 1059
subst 994 996 992 1029 1060
subst 993 807 992 1061 1059
+ 842 5
spec 850 5 851
= 893 42
refl 928
law 1066
subst 1065 137 842 858 1067
subst 988 1063 992 1064 1068
subst 988 992 807 1062 1069
mp 987 991 1070
mp 898 986 1071
mp 817 892 1072
mp 780 811 1073
= 786 264
imp 1075 83
all 1076
imp 1077 83
imp 110 1078
imp 652 1079
* 660 17
+ 1081 1
= 1082 547
imp 1083 83
all 1084
imp 1085 83
imp 97 1086
imp 665 1087
all 1088
* 677 17
+ 1090 1
= 1091 137
imp 1092 83
all 1093
imp 1094 83
imp 97 1095
imp 682 1096
all 1097
all 1098
spec 146 248 518
spec 1099 17 1100
spec 1089 5 1101
spec 1080 1 1102
mp 448 1103 518
mp 97 1104 518
mp 776 1074 1105
intro 1106
intro 1107
intro 1108
gen 1109
gen 1110
gen 1111
gen 1112
mp 461 770 1113
intro 1114
= 116 1
= 294 1
* 17 0
mul0 17
law 1119
= 294 340
refl 69
law 1122
subst 1121 5 0 518 1123
subst 1117 1118 0 1120 1124
= 1 294
imp 269 83
all 1127
imp 1128 83
imp 481 1129
imp 1130 83
imp 611 1131
imp 1132 83
imp 1133 404
imp 472 1134
spec 643 101 644
spec 1135 5 1136
mp 407 1137 518
mp 306 1138 518
subst 1126 69 101 1139 1123
subst 1116 69 0 1125 1140
mp 402 518 1141
intro 1142
mp 284 1143 731
intro 1144
mp 701 713 1145
mp 366 518 1146
* 5 17
= 1148 101
spec 420 17 518
* 17 101
= 1151 1
* 1 101
= 340 1153
spec 66 17 518
spec 1154 5 1155
subst 1126 69 1148 1156 1123
subst 1152 69 101 1139 1157
mp 1149 1150 1158
intro 1159
mp 422 518 1160
= 340 5
imp 1162 83
all 1163
imp 1164 83
imp 172 110
imp 1165 1166
spec 400 5 518
spec 1167 101 1168
mp 422 1169 1160
mp 403 1170 518
mp 426 518 1171
= 17 173
imp 1173 83
all 1174
imp 284 83
spec 178 5 518
mp 1176 1177 1143
= 5 101
* 101 173
= 201 1180
* 116 173
= 200 1182
= 17 116
imp 1183 1184
= 1180 201
imp 1186 270
all 1187
spec 209 5 518
spec 1188 101 1189
spec 1185 1 1190
= 70 468
= 1 254
imp 402 283
+ 254 1
= 1195 227
imp 1196 83
imp 263 1197
imp 1198 83
imp 1199 83
all 1200
imp 1201 83
imp 481 1202
imp 1203 83
imp 1194 1204
imp 1205 83
spec 561 17 596
mp 472 1207 518
mp 1206 1208 518
refl 294
law 1210
subst 1193 294 116 1209 1211
= 295 227
imp 1213 83
imp 293 1214
imp 1215 83
imp 1216 83
all 1217
imp 1218 83
imp 289 1219
imp 1220 83
imp 285 1221
imp 1222 83
spec 624 5 645
= 1151 116
spec 474 101 518
* 101 116
= 1227 1
spec 856 17 857
subst 1193 294 1151 1229 1211
subst 1228 294 116 1209 1230
mp 1225 1226 1231
intro 1232
mp 476 1224 1233
mp 1223 1234 518
subst 1117 116 294 1212 1235
subst 1152 69 294 1236 1157
subst 1192 17 173 518 1237
mp 1181 1191 1238
mp 1179 518 1239
intro 1240
gen 1241
mp 1175 1178 1242
intro 1243
dne 1244
mp 427 1172 1245
intro 1246
mp 430 1161 1247
intro 1248
mp 433 1147 1249
intro 1250
intro 1251
intro 1252
intro 1253
intro 1254
gen 1255
gen 1256
gen 1257
gen 1258
mp 444 1115 1259
intro 1260
all 346
imp 1262 83
= 102 137
imp 1264 83
all 1265
imp 1266 83
= 117 135
imp 1268 83
all 1269
imp 1270 83
= 136 5
imp 1272 83
all 1273
imp 1274 83
= 117 5
imp 1276 83
all 1277
imp 1278 83
imp 1275 1279
imp 1271 1280
+ 227 1
= 1282 17
imp 1283 83
all 1284
imp 1285 83
= 1282 5
imp 1287 83
all 1288
imp 1289 83
imp 97 1290
imp 1286 1291
all 1292
spec 114 17 518
spec 1293 70 1294
spec 1281 5 1295
= 117 264
imp 1297 83
all 1298
imp 1299 83
imp 215 1300
spec 393 17 518
spec 1301 1 1302
spec 709 1 710
spec 91 1 518
mp 91 1304 1305
subst 171 0 1 518 730
mp 171 518 1307
intro 1308
mp 707 1306 1309
mp 215 1303 1310
mp 1267 1296 1311
= 137 1
imp 1313 1275
spec 99 70 518
spec 1314 5 1315
mp 356 1316 518
mp 1263 1312 1317
intro 1318
= 137 340
refl 70
law 1321
subst 1320 1 0 518 1322
subst 1313 1118 0 1120 1323
= 1 137
subst 1325 70 5 518 1322
subst 271 70 0 1324 1326
mp 284 518 1327
intro 1328
mp 172 1319 1329
mp 106 518 1330
intro 1331
gen 1332
mp 396 518 1333
intro 1334
dne 1335
intro 1336
intro 1337
gen 1338
gen 1339
mp 401 1261 1340
intro 1341
* 17 51
+ 1343 1
= 1344 69
imp 1345 83
all 1346
imp 1347 83
= 25 1343
imp 1349 83
all 1350
imp 1351 83
* 101 51
= 102 1353
imp 1354 83
all 1355
imp 1356 83
+ 1353 1
= 1358 5
imp 1359 83
all 1360
imp 1361 83
imp 1362 110
imp 1357 1363
= 117 17
imp 1365 83
all 1366
imp 1367 83
imp 97 1279
imp 1368 1369
all 1370
* 5 51
spec 114 5 518
spec 1371 1372 1373
spec 1364 59 1374
= 5 1372
imp 271 110
spec 99 5 518
spec 1377 1372 1378
= 1 1343
spec 53 5 518
refl 1372
law 1382
subst 1380 1372 5 1381 1383
mp 1376 1379 1384
mp 1352 1375 1385
= 25 17
imp 1387 83
all 1388
imp 1389 83
= 102 101
imp 1391 83
all 1392
imp 1393 83
= 1358 137
imp 1395 83
all 1396
imp 1397 83
imp 215 1398
imp 1394 1399
= 117 116
imp 1401 83
all 1402
imp 1403 83
= 136 264
imp 1405 83
all 1406
imp 1407 83
imp 97 1408
imp 1404 1409
all 1410
= 1282 101
imp 1412 83
all 1413
imp 1414 83
* 227 17
+ 1416 1
= 1417 137
imp 1418 83
all 1419
imp 1420 83
imp 97 1421
imp 1415 1422
all 1423
all 1424
spec 146 5 518
spec 1425 5 1426
spec 1411 51 1427
spec 1400 1 1428
spec 86 5 518
mp 1390 1429 1430
mp 215 1431 518
mp 1348 1386 1432
intro 1433
gen 1434
gen 1435
mp 394 1342 1436
intro 1437
imp 319 374
imp 407 1439
= 468 17
imp 1441 83
all 1442
imp 1443 83
= 265 17
imp 1445 83
imp 263 1446
imp 1447 83
imp 1448 83
all 1449
imp 1450 83
imp 481 1451
imp 1452 83
imp 611 1453
imp 1454 83
imp 1455 1162
imp 1444 1456
all 1457
spec 360 5 518
spec 1458 17 1459
spec 1440 1 1460
mp 377 1461 518
mp 373 1462 518
intro 1463
mp 379 518 1464
spec 375 1 518
mp 378 1466 518
intro 1467
intro 1468
mp 380 1465 1469
intro 1470
intro 1471
gen 1472
gen 1473
gen 1474
mp 387 1438 1475
intro 1476
= 137 17
= 265 101
imp 1479 83
imp 263 1480
imp 1481 83
imp 1482 83
all 1483
imp 1484 83
imp 481 1485
imp 1486 83
imp 611 1487
imp 1488 83
= 136 101
imp 1490 83
imp 263 1491
imp 1492 83
imp 1493 83
all 1494
imp 1495 83
imp 481 1496
imp 1497 83
imp 477 1498
imp 1499 83
imp 466 283
= 936 116
imp 1502 83
imp 536 1503
imp 1504 83
imp 1505 83
all 1506
imp 1507 83
imp 546 1508
imp 1509 83
imp 1501 1510
imp 1511 83
= 548 116
imp 1513 83
imp 536 1514
imp 1515 83
imp 1516 83
all 1517
imp 1518 83
imp 546 1519
imp 1520 83
imp 542 1521
imp 1522 83
imp 1523 271
imp 1512 1524
imp 567 284
+ 666 1
= 1527 227
imp 1528 83
imp 577 1529
imp 1530 83
imp 1531 83
all 1532
imp 1533 83
imp 572 1534
imp 1535 83
imp 1526 1536
imp 1537 83
= 579 227
imp 1539 83
imp 577 1540
imp 1541 83
imp 1542 83
all 1543
imp 1544 83
imp 572 1545
imp 1546 83
imp 568 1547
imp 1548 83
imp 1549 93
imp 1538 1550
all 1551
= 295 532
imp 1553 83
imp 293 1554
imp 1555 83
imp 1556 83
all 1557
imp 1558 83
imp 289 1559
imp 1560 83
imp 285 1561
imp 1562 83
= 308 532
imp 1564 83
imp 293 1565
imp 1566 83
imp 1567 83
all 1568
imp 1569 83
imp 289 1570
imp 1571 83
imp 307 1572
imp 1573 83
imp 1574 93
imp 1563 1575
all 1576
all 1577
spec 324 17 518
spec 1578 101 1579
spec 1552 5 1580
spec 1525 1 1581
mp 1500 1582 518
+ 340 0
= 1584 17
imp 1585 83
imp 481 1586
imp 1587 83
imp 466 284
= 1417 116
imp 1590 83
imp 536 1591
imp 1592 83
imp 1593 83
all 1594
imp 1595 83
imp 546 1596
imp 1597 83
imp 1589 1598
imp 1599 83
imp 1482 1600
imp 1516 1538
all 1602
= 330 227
imp 1604 83
imp 329 1605
imp 1606 83
imp 1607 1563
all 1608
all 1609
spec 338 17 518
spec 1610 101 1611
spec 1603 1 1612
spec 1601 0 1613
= 0 101
imp 1615 83
= 2 116
imp 1617 83
all 1618
imp 1619 83
spec 709 101 710
spec 91 101 518
mp 1620 1621 1622
subst 171 0 101 518 730
mp 402 518 1624
intro 1625
mp 1616 1623 1626
mp 481 518 1627
+ 264 0
= 1629 1
= 1 264
spec 856 1 857
refl 340
law 1633
subst 1631 340 1153 1632 1634
+ 1153 0
add0 1153
law 1637
+ 1 0
= 1629 1639
refl 1584
law 1641
subst 1640 340 1153 1632 1642
subst 1630 1636 1153 1638 1643
subst 1630 1153 340 1635 1644
subst 1630 340 17 518 1645
mp 1585 1628 1646
intro 1647
mp 1588 1614 1648
mp 1489 1583 1649
subst 719 5 1 1650 721
subst 715 340 17 518 1651
mp 1478 518 1652
intro 1653
* 0 5
* 0 17
= 1656 1
= 1655 1
= 1655 64
= 1 116
refl 101
law 1661
subst 1660 101 0 518 1662
refl 48
law 1664
subst 1659 0 101 1663 1665
subst 1658 340 17 518 1666
= 1 1655
spec 49 1 518
subst 1668 48 0 1669 1665
spec 49 5 518
subst 1657 0 48 1670 1671
subst 1657 48 17 1667 1672
= 135 1030
subst 1674 101 0 518 721
subst 715 1655 17 1673 1675
mp 1478 518 1676
intro 1677
mp 403 1654 1678
intro 1679
dne 1680
mp 1478 518 1681
intro 1682
gen 1683
mp 343 518 1684
intro 1685
dne 1686
intro 1687
intro 1688
gen 1689
gen 1690
gen 1691
mp 361 1477 1692
intro 1693
= 0 17
imp 215 707
spec 169 0 518
spec 1696 17 1697
= 211 6
imp 1699 83
all 1700
imp 1701 83
= 211 148
imp 1703 83
all 1704
imp 1705 83
imp 166 215
imp 1706 1707
imp 97 215
imp 366 1709
all 1710
spec 114 51 518
spec 1711 173 1712
spec 1708 17 1713
imp 91 1702
spec 155 0 518
spec 1715 1 1716
mp 91 1717 1305
mp 1702 1714 1718
mp 329 518 518
intro 1720
intro 1721
mp 333 518 1722
intro 1723
dne 1724
mp 329 1719 1725
mp 289 1698 1726
= 1 101
refl 17
law 1729
subst 1728 17 0 518 1730
mp 1695 1727 1731
intro 1732
dne 1733
intro 1734
mp 285 518 1735
spec 300 1 518
mp 334 1737 518
intro 1738
intro 1739
mp 303 1736 1740
intro 1741
intro 1742
gen 1743
gen 1744
gen 1745
gen 1746
mp 339 1694 1747
intro 1748
imp 283 83
mp 303 518 518
intro 1751
intro 1752
mp 305 518 1753
intro 1754
dne 1755
imp 1695 83
= 2 101
imp 1758 83
all 1759
imp 1760 83
spec 709 17 710
spec 91 17 518
mp 1761 1762 1763
subst 171 0 17 518 730
mp 283 518 1765
intro 1766
mp 1757 1764 1767
mp 289 1756 1768
mp 489 518 518
intro 1770
intro 1771
mp 491 518 1772
intro 1773
dne 1774
mp 481 1775 1627
= 101 17
imp 1777 167
= 149 227
imp 1779 83
all 1780
imp 1781 83
+ 254 5
= 1783 227
imp 1784 83
imp 1782 1785
imp 1786 83
= 249 532
imp 1788 83
all 1789
imp 1790 83
* 227 116
+ 1792 17
= 1793 532
imp 1794 83
imp 1791 1795
imp 1796 83
= 936 532
imp 1798 83
imp 536 1799
imp 1800 83
= 116 101
imp 1802 272
imp 1803 83
imp 1801 1804
imp 1797 1805
= 226 573
imp 1807 83
all 1808
imp 1809 83
* 532 227
+ 1811 101
= 1812 573
imp 1813 83
imp 1810 1814
imp 1815 83
= 579 573
imp 1817 83
imp 577 1818
imp 1819 83
= 227 5
= 101 1
imp 1822 83
imp 1821 1823
imp 1824 83
imp 1820 1825
imp 1816 1826
all 1827
v n8
= 249 1829
imp 1830 83
all 1831
imp 1832 83
* 573 532
+ 1834 17
= 1835 1829
imp 1836 83
imp 1833 1837
imp 1838 83
= 7 1829
imp 1840 83
all 1841
imp 1842 83
* 573 5
+ 1844 1
= 1845 1829
imp 1846 83
imp 1843 1847
imp 1848 83
= 532 5
imp 1850 272
imp 1851 83
imp 1849 1852
imp 1839 1853
all 1854
all 1855
v n9
= 249 1857
imp 1858 83
all 1859
imp 1860 83
* 1829 101
+ 1862 17
= 1863 1857
imp 1864 83
imp 1861 1865
imp 1866 83
= 7 1857
imp 1868 83
all 1869
imp 1870 83
* 1829 5
+ 1872 1
= 1873 1857
imp 1874 83
imp 1871 1875
imp 1876 83
imp 1877 274
imp 1867 1878
all 1879
all 1880
all 1881
v n10
= 255 1883
imp 1884 83
imp 253 1885
imp 1886 83
= 265 1883
imp 1888 83
imp 263 1889
imp 1890 83
imp 1891 274
imp 1887 1892
all 1893
all 1894
all 1895
all 1896
spec 281 227 518
spec 1897 116 1898
spec 1882 101 1899
spec 1856 5 1900
spec 1828 17 1901
spec 1806 1 1902
mp 1787 1903 518
mp 485 1904 518
mp 1777 518 518
intro 1906
intro 1907
mp 1778 1905 1908
intro 1909
dne 1910
intro 1911
mp 482 518 518
intro 1913
intro 1914
mp 484 518 1915
intro 1916
dne 1917
mp 482 1912 1918
intro 1919
mp 263 518 518
intro 1921
intro 1922
mp 484 518 1923
intro 1924
dne 1925
mp 263 1920 1926
intro 1927
mp 485 1928 518
mp 1777 518 1929
intro 1930
gen 1931
mp 487 1776 1932
intro 1933
dne 1934
intro 1935
mp 296 518 518
intro 1937
intro 1938
mp 298 518 1939
intro 1940
dne 1941
mp 296 1936 1942
intro 1943
mp 293 518 518
intro 1945
intro 1946
mp 298 518 1947
intro 1948
dne 1949
mp 293 1944 1950
intro 1951
mp 299 1952 518
mp 37 518 1953
intro 1954
gen 1955
mp 301 1769 1956
intro 1957
dne 1958
mp 93 518 1959
intro 1960
= 1 5
mp 307 518 518
intro 1963
intro 1964
mp 318 518 1965
intro 1966
dne 1967
mp 283 1968 518
refl 1
law 1970
subst 1962 1 0 1969 1971
mp 285 518 518
intro 1973
intro 1974
mp 305 518 1975
intro 1976
dne 1977
mp 283 1978 518
subst 271 0 1 1972 1979
mp 93 518 1980
intro 1981
mp 1750 1961 1982
intro 1983
dne 1984
intro 1985
intro 1986
gen 1987
gen 1988
gen 1989
gen 1990
mp 325 1749 1991
intro 1992
= 227 173
imp 1994 83
all 1995
spec 216 116 518
= 211 248
imp 1998 83
all 1999
imp 2000 83
= 211 225
imp 2002 83
all 2003
imp 2004 83
= 226 5
imp 2006 83
all 2007
imp 2008 83
imp 2009 215
imp 2005 2010
spec 1711 148 1712
spec 2011 116 2012
spec 1715 17 1716
mp 1761 2014 1763
mp 2001 2013 2015
mp 253 518 518
intro 2017
intro 2018
mp 258 518 2019
intro 2020
dne 2021
mp 253 2016 2022
mp 546 1997 2023
= 116 17
imp 270 83
imp 2025 2026
imp 2027 83
= 226 6
imp 2029 83
all 2030
imp 2031 83
* 173 116
+ 2033 101
= 2034 532
imp 2035 83
imp 2032 2036
imp 2037 83
* 173 17
+ 2039 5
= 2040 532
imp 2041 83
imp 153 2042
imp 2043 83
= 102 227
imp 2045 83
all 2046
imp 2047 83
+ 532 1
= 2049 5
imp 2050 83
all 2051
imp 2052 83
= 8 532
imp 2054 83
all 2055
imp 2056 83
imp 2057 714
imp 2053 2058
spec 194 116 518
spec 2059 17 2060
= 249 148
imp 2062 83
all 2063
imp 2064 83
* 6 101
+ 2066 17
= 2067 573
+ 58 116
= 2069 573
= 8 116
imp 2071 83
all 2072
imp 2073 83
imp 2070 2074
imp 2068 2075
imp 2065 2076
= 226 248
imp 2078 83
all 2079
imp 2080 83
* 148 5
+ 2082 101
= 2083 1829
* 148 1
+ 2085 227
= 2086 1829
imp 2087 184
imp 2084 2088
imp 2081 2089
all 2090
= 526 225
imp 2092 83
all 2093
imp 2094 83
+ 807 116
= 2096 1857
* 248 1
+ 2098 17
= 2099 1857
imp 2100 184
imp 2097 2101
imp 2095 2102
all 2103
all 2104
= 234 1883
= 237 1883
imp 2107 184
imp 2106 2108
imp 232 2109
all 2110
all 2111
all 2112
v n11
= 234 2114
= 237 2114
imp 2116 184
imp 2115 2117
imp 232 2118
all 2119
all 2120
all 2121
all 2122
spec 246 532 518
spec 2123 1 2124
spec 2113 5 2125
spec 2105 101 2126
spec 2091 17 2127
spec 2077 116 2128
mp 153 2129 518
mp 2041 2130 518
mp 2035 2131 518
mp 1415 2061 2132
= 526 148
imp 2134 83
all 2135
imp 2136 83
* 6 227
+ 2138 116
= 2139 573
+ 58 17
= 2141 573
imp 2142 2057
imp 2140 2143
imp 2137 2144
= 661 248
imp 2146 83
all 2147
imp 2148 83
+ 2082 227
= 2150 1829
+ 2085 101
= 2152 1829
imp 2153 184
imp 2151 2154
imp 2149 2155
all 2156
= 678 225
imp 2158 83
all 2159
imp 2160 83
+ 807 532
= 2162 1857
imp 2163 2101
imp 2161 2164
all 2165
all 2166
spec 2113 101 2125
spec 2167 5 2168
spec 2157 116 2169
spec 2145 17 2170
mp 2032 2171 518
mp 2035 2172 518
mp 2041 2173 518
mp 2048 2133 2174
mp 2025 518 2175
+ 2033 5
= 2034 2177
= 1034 42
imp 2179 2025
+ 1 227
= 2181 13
imp 2182 1821
all 2183
spec 46 101 518
spec 2184 5 2185
spec 2180 2033 2186
= 2139 1
= 573 1
= 2067 2141
= 1 227
refl 116
law 2192
subst 2191 116 17 2175 2193
refl 2040
law 2195
subst 2190 17 116 2194 2196
= 1 2067
subst 2198 2040 532 518 2196
subst 2189 2040 2177 2197 2199
subst 2188 532 2177 2200 518
mp 2178 2187 2201
mp 270 2176 2202
intro 2203
intro 2204
mp 2041 518 518
intro 2206
intro 2207
mp 2043 518 2208
intro 2209
dne 2210
mp 2041 2205 2211
intro 2212
mp 153 518 518
intro 2214
intro 2215
mp 2043 518 2216
intro 2217
dne 2218
mp 153 2213 2219
intro 2220
= 249 5
imp 2222 83
all 2223
imp 2224 83
+ 1153 17
= 2226 573
imp 2227 83
imp 2225 2228
imp 2229 83
subst 2230 227 173 518 518
mp 2044 2221 2231
intro 2232
mp 2035 518 518
intro 2234
intro 2235
mp 2037 518 2236
intro 2237
dne 2238
mp 2035 2233 2239
intro 2240
mp 2032 518 518
intro 2242
intro 2243
mp 2037 518 2244
intro 2245
dne 2246
mp 2032 2241 2247
intro 2248
= 526 5
imp 2250 83
all 2251
imp 2252 83
* 1 227
+ 2254 116
= 2255 573
imp 2256 83
imp 2253 2257
imp 2258 83
subst 2259 227 173 518 518
mp 2038 2249 2260
mp 2028 518 2261
intro 2262
gen 2263
mp 1996 2024 2264
intro 2265
dne 2266
intro 2267
intro 2268
gen 2269
gen 2270
gen 2271
gen 2272
gen 2273
gen 2274
mp 282 1993 2275
intro 2276
* 228 17
+ 2278 116
s 2279
+ 2280 1
= 2281 2279
imp 2282 83
all 2283
imp 2284 83
spec 161 234 518
* 228 5
+ 2287 101
+ 2288 1
= 2289 2279
imp 2290 83
all 2291
imp 2292 83
= 2281 2288
imp 2294 83
all 2295
imp 2296 83
* 660 101
+ 2298 227
s 2299
+ 2300 1
+ 1081 116
= 2301 2302
imp 2303 83
all 2304
imp 2305 83
+ 2302 1
= 2307 5
imp 2308 83
all 2309
imp 2310 83
= 2301 5
imp 2312 83
all 2313
imp 2314 83
imp 2311 2315
imp 2306 2316
* 677 116
+ 2318 532
s 2319
+ 2320 1
= 2321 17
imp 2322 83
all 2323
imp 2324 83
= 2321 5
imp 2326 83
all 2327
imp 2328 83
imp 97 2329
imp 2325 2330
all 2331
s 234
spec 114 2333 518
spec 2332 237 2334
spec 2317 234 2335
+ 2278 228
+ 2337 1
= 2338 2288
imp 2339 83
all 2340
imp 2341 83
= 2281 2337
imp 2343 83
all 2344
imp 2345 83
+ 2298 660
= 2301 2347
imp 2348 83
all 2349
imp 2350 83
+ 2347 1
= 2352 5
imp 2353 83
all 2354
imp 2355 83
imp 2356 2315
imp 2351 2357
+ 233 225
spec 2332 2359 2334
spec 2358 237 2360
+ 2278 225
+ 2362 1
= 2363 2337
imp 2364 83
all 2365
imp 2366 83
= 2281 2362
imp 2368 83
all 2369
imp 2370 83
+ 2298 228
= 2301 2372
imp 2373 83
all 2374
imp 2375 83
+ 2372 1
= 2377 5
imp 2378 83
all 2379
imp 2380 83
imp 2381 2315
imp 2376 2382
+ 233 248
spec 2332 2384 2334
spec 2383 2359 2385
= 2333 2384
= 2280 1
imp 2388 2315
spec 99 2333 518
spec 2389 2384 2390
= 1 2362
addS 233 101
law 2393
refl 2384
law 2395
subst 2392 2384 2333 2394 2396
mp 2387 2391 2397
mp 2371 2386 2398
+ 2278 1
= 2400 2278
imp 2401 83
all 2402
imp 2403 83
+ 2298 1
= 2405 2298
imp 2406 83
all 2407
imp 2408 83
+ 2298 5
= 2377 2410
imp 2411 83
all 2412
imp 2413 83
imp 2253 2414
imp 2409 2415
+ 2318 1
= 2417 2318
imp 2418 83
all 2419
imp 2420 83
+ 2318 17
+ 2422 1
+ 2318 5
= 2423 2424
imp 2425 83
all 2426
imp 2427 83
imp 97 2428
imp 2421 2429
all 2430
s 1829
* 2432 227
+ 2433 1
= 2434 101
imp 2435 83
all 2436
imp 2437 83
+ 2433 17
+ 2439 1
= 2440 124
imp 2441 83
all 2442
imp 2443 83
imp 97 2444
imp 2438 2445
all 2446
all 2447
spec 133 233 518
spec 2448 233 2449
spec 2431 248 2450
spec 2416 225 2451
spec 86 233 518
mp 2404 2452 2453
mp 232 2454 518
mp 2367 2399 2455
mp 2346 2361 2456
+ 2287 1
= 2458 2288
imp 2459 83
all 2460
imp 2461 83
= 2338 2287
imp 2463 83
all 2464
imp 2465 83
= 2352 1081
imp 2467 83
all 2468
imp 2469 83
= 1082 5
imp 2471 83
all 2472
imp 2473 83
imp 2474 2356
imp 2470 2475
+ 2318 677
+ 2477 1
= 2478 17
imp 2479 83
all 2480
imp 2481 83
= 2478 5
imp 2483 83
all 2484
imp 2485 83
imp 97 2486
imp 2482 2487
all 2488
spec 114 2359 518
spec 2489 236 2490
spec 2476 237 2491
* 228 148
+ 2493 1
= 2494 2287
imp 2495 83
all 2496
imp 2497 83
= 2338 2493
imp 2499 83
all 2500
imp 2501 83
* 660 248
= 2352 2503
imp 2504 83
all 2505
imp 2506 83
+ 2503 1
= 2508 5
imp 2509 83
all 2510
imp 2511 83
imp 2512 2356
imp 2507 2513
* 225 6
spec 2489 2515 2490
spec 2514 236 2516
= 2359 2515
= 2337 1
imp 2519 2356
spec 99 2359 518
spec 2520 2515 2521
= 1 2493
mulS 225 5
law 2524
refl 2515
law 2526
subst 2523 2515 2359 2525 2527
mp 2518 2522 2528
mp 2502 2517 2529
= 526 228
imp 2531 83
all 2532
imp 2533 83
= 661 660
imp 2535 83
all 2536
imp 2537 83
* 660 5
= 2508 2539
imp 2540 83
all 2541
imp 2542 83
imp 2225 2543
imp 2538 2544
= 678 677
imp 2546 83
all 2547
imp 2548 83
* 677 5
= 1091 2550
imp 2551 83
all 2552
imp 2553 83
imp 97 2554
imp 2549 2555
all 2556
+ 2432 1
= 2558 101
imp 2559 83
all 2560
imp 2561 83
* 2432 17
+ 2563 1
= 2564 137
imp 2565 83
all 2566
imp 2567 83
imp 97 2568
imp 2562 2569
all 2570
all 2571
spec 146 225 518
spec 2572 225 2573
spec 2557 6 2574
spec 2545 1 2575
spec 86 225 518
mp 2534 2576 2577
mp 166 2578 518
mp 2498 2530 2579
mp 2466 2492 2580
= 237 237
spec 2460 17 518
refl 237
law 2584
mp 2582 2583 2585
intro 2586
mp 2462 2581 2587
mp 2342 2457 2588
mp 2297 2336 2589
= 237 234
= 2288 1
imp 2592 2311
spec 99 237 518
spec 2593 234 2594
= 1 2279
refl 234
law 2597
subst 2596 234 227 518 2598
subst 2592 227 234 2599 518
mp 2591 2595 2600
mp 2293 2590 2601
mp 2285 2286 2602
intro 2603
mp 166 2604 762
intro 2605
dne 2606
intro 2607
intro 2608
intro 2609
gen 2610
gen 2611
gen 2612
gen 2613
gen 2614
gen 2615
mp 247 2277 2616
intro 2617
imp 1962 83
spec 190 1 518
spec 189 5 2620
imp 110 83
= 8 101
imp 2623 83
all 2624
imp 2625 83
imp 2622 2626
spec 186 5 518
spec 2627 1 2628
mp 180 2629 518
mp 184 2621 2630
spec 1377 1 1378
subst 1962 1 5 518 1971
mp 93 2632 2633
mp 97 518 2634
intro 2635
mp 2619 2631 2636
intro 2637
gen 2638
gen 2639
mp 224 2618 2640
intro 2641
spec 178 1 518
spec 1696 1 1697
mp 215 2644 518
subst 1962 1 0 518 1971
mp 706 2645 2646
intro 2647
mp 172 2643 2648
intro 2649
gen 2650
mp 217 2642 2651
intro 2652
imp 106 83
= 201 200
= 25 101
imp 2656 83
all 2657
imp 2658 83
= 102 116
imp 2660 83
all 2661
imp 2662 83
= 200 1180
= 17 101
imp 2664 2665
imp 2663 2666
imp 1368 1187
all 2668
spec 206 5 518
spec 2669 17 2670
spec 2667 1 2671
imp 1279 83
imp 2673 2074
spec 186 17 518
spec 2674 5 2675
mp 2654 2676 518
mp 2659 2672 2677
* 101 6
= 1 2679
refl 200
law 2681
subst 2680 200 201 518 2682
mp 2655 2678 2683
refl 5
law 2685
subst 427 5 17 2684 2686
mp 37 518 2687
intro 2688
= 1180 200
imp 2690 1777
imp 121 2691
= 1182 201
= 116 5
imp 2693 2694
imp 1286 2695
all 2696
spec 206 17 518
spec 2697 5 2698
spec 2692 1 2699
mp 106 2700 518
mp 202 2701 518
mp 37 518 2702
intro 2703
mp 2654 2689 2704
intro 2705
dne 2706
intro 2707
gen 2708
gen 2709
gen 2710
mp 210 2653 2711
intro 2712
* 1 6
= 2714 0
= 116 117
= 1 1043
refl 1041
law 2718
subst 2717 1041 101 1047 2719
subst 2716 0 1 2646 2720
subst 1116 102 17 518 2721
intro 2722
+ 64 1
= 2724 0
+ 1148 1
= 2726 0
imp 2727 171
spec 198 64 518
spec 2728 1 2729
+ 1148 5
= 2731 1
* 5 148
= 1 2733
mulS 1 5
law 2735
refl 2714
law 2737
subst 2734 2714 2724 2736 2738
subst 2732 2714 0 518 2739
mp 2725 2730 2740
mp 171 2723 2741
intro 2742
+ 2679 2714
+ 2679 0
= 2744 2745
+ 1 2733
= 2747 1639
= 2733 0
imp 2748 2749
* 17 248
+ 1 2751
= 2752 13
= 2751 5
imp 2753 2754
all 2755
spec 46 2714 518
spec 2756 0 2757
spec 2750 2679 2758
* 116 148
+ 2760 2733
= 2761 1
* 102 6
+ 116 5
* 2764 148
= 2765 1
* 17 6
* 101 148
= 2768 1
+ 2760 0
= 1 2770
add0 2679
law 2772
refl 2745
law 2774
subst 2771 2745 2679 2773 2775
= 1 2760
refl 2679
law 2778
subst 2777 2679 2767 518 2779
subst 2769 2679 2745 2776 2780
* 1 148
= 2765 2782
refl 2763
law 2784
subst 2783 102 17 518 2785
subst 2766 2767 2745 2781 2786
+ 842 101
+ 64 2788
+ 1 2789
= 1 2765
+ 1 101
* 2792 1021
+ 5 116
+ 51 17
* 2794 2795
= 2796 1
+ 1 64
+ 2798 2788
+ 5 1148
+ 2800 1
+ 5 2726
= 2801 2802
spec 23 1 518
spec 22 64 2804
spec 2803 2788 2805
* 1 1021
* 101 1021
+ 2807 2808
* 5 2795
* 116 2795
+ 2810 2811
= 2812 1
+ 2798 2808
+ 2800 2811
= 2815 2801
= 2811 1
+ 101 842
spec 1035 842 1036
+ 1353 137
* 116 51
+ 2821 135
= 2822 1
+ 101 137
+ 116 135
= 2825 117
refl 2824
law 2827
subst 2826 137 842 858 2828
= 2822 1011
spec 53 101 518
refl 2820
law 2832
subst 2830 1353 101 2831 2833
subst 2823 2824 2818 2829 2834
* 116 211
+ 2821 468
= 2836 2837
* 227 8
+ 547 537
= 2839 2840
all 2841
spec 74 101 518
spec 2842 51 2843
spec 2838 5 2844
subst 2817 2820 2818 2835 2845
subst 2817 2818 2788 2819 2846
refl 2814
law 2848
subst 2816 2808 2788 2847 2849
+ 1 2811
= 2812 2851
= 2810 1
+ 52 64
+ 1372 1148
+ 1 1148
= 2855 2856
spec 53 1 518
refl 2854
law 2859
subst 2857 52 1 2858 2860
* 5 211
+ 1372 59
= 2862 2863
spec 74 1 518
spec 73 51 2865
spec 2864 5 2866
subst 2853 2854 2798 2861 2867
refl 2809
law 2869
subst 2852 2807 2798 2868 2870
subst 2813 2814 2799 2850 2871
* 2794 1
+ 59 468
= 2873 2874
spec 80 1 518
spec 79 101 2876
spec 2875 1021 2877
subst 2797 2809 2799 2872 2878
subst 2797 2799 2790 2806 2879
* 2792 6
* 2794 148
= 2882 2873
= 148 1
+ 5 51
= 25 42
spec 15 5 518
spec 2886 51 2887
+ 17 51
= 1 2889
= 2889 1
+ 5 0
s 2892
+ 17 0
s 2894
= 2895 173
add0 5
law 2897
refl 2893
law 2899
subst 2896 2892 5 2898 2900
addS 5 0
law 2902
subst 2891 2893 6 2901 2903
refl 2885
law 2905
subst 2890 2885 6 2904 2906
subst 2884 2885 1021 2888 2907
refl 2881
law 2909
subst 2883 6 1021 2908 2910
spec 1035 1 1036
subst 2783 102 2792 2912 2785
subst 2766 2881 2793 2911 2913
subst 2766 2793 2790 2880 2914
subst 2791 2763 2790 2915 2785
+ 2788 2798
+ 847 116
+ 2918 2800
= 2919 1
+ 64 101
+ 1 2921
+ 842 2922
+ 1148 116
+ 5 2924
+ 847 2925
= 2926 1
+ 842 2921
+ 1 2928
+ 847 2924
+ 5 2930
= 2931 8
+ 847 2726
+ 1148 848
= 2933 2934
* 101 227
+ 2936 8
+ 2936 1
+ 5 2938
= 2937 2939
all 2940
spec 34 842 518
spec 2941 64 2942
spec 2935 101 2943
refl 2929
law 2945
subst 2932 2928 2789 2944 2946
+ 847 8
+ 5 848
= 2948 2949
spec 2941 1 2942
spec 2950 2921 2951
subst 2927 2929 2790 2947 2952
+ 101 2798
+ 842 2954
+ 116 2800
+ 847 2956
= 2957 848
= 2956 1
+ 101 64
+ 1 2960
+ 116 1148
+ 5 2962
= 2963 8
spec 1035 64 1036
refl 2961
law 2966
subst 2964 2960 2921 2965 2967
+ 116 8
+ 5 117
= 2969 2970
+ 227 8
+ 5 1282
= 2972 2973
all 2974
spec 34 101 518
spec 2975 1 2976
spec 2971 64 2977
subst 2959 2961 2922 2968 2978
refl 2955
law 2980
subst 2958 2954 2922 2979 2981
+ 2918 1
+ 847 117
= 2983 2984
+ 2936 5
+ 2986 1
= 2987 2937
all 2988
spec 23 842 518
spec 2989 101 2990
spec 2985 2798 2991
subst 2920 2955 2923 2982 2992
subst 2920 2923 2790 2953 2993
+ 2788 2714
+ 2918 2733
= 2996 2983
= 2733 1
= 2733 59
subst 2999 6 1021 2908 2738
subst 2998 2807 2798 2868 3000
refl 2995
law 3002
subst 2997 2714 2798 3001 3003
= 2761 2747
= 2760 1
= 2760 468
subst 3007 6 1021 2908 2779
subst 3006 2808 2788 2847 3008
refl 2744
law 3010
subst 3005 2679 2788 3009 3011
subst 2762 2995 2917 3004 3012
subst 2762 2917 2790 2994 3013
subst 2762 2790 2763 2916 3014
subst 2762 2763 2745 2787 3015
mp 2746 2759 3016
mp 2715 2743 3017
mp 1777 518 3018
intro 3019
gen 3020
mp 105 518 3021
intro 3022
dne 3023
intro 3024
intro 3025
gen 3026
gen 3027
gen 3028
mp 207 2713 3029
intro 3030
+ 5 173
= 3032 0
= 173 0
imp 3033 3034
imp 197 3035
all 3036
= 1639 0
= 0 0
imp 3038 3039
ind 197
intro 730
mp 3040 3041 3042
= 9 0
nz 8
law 3045
s 18
= 3047 1
+ 17 6
= 1 3049
addS 5 1
law 3051
refl 3032
law 3053
subst 3050 3032 9 3052 3054
subst 3048 3032 0 518 3055
mp 3044 3046 3056
intro 3057
dne 3058
intro 3059
intro 3060
gen 3061
mp 3037 3043 3062
gen 3063
mp 199 3031 3064
intro 3065
= 149 17
imp 3067 83
all 3068
imp 3069 83
spec 161 5 518
= 249 17
imp 3072 83
all 3073
imp 3074 83
imp 97 2225
imp 3075 3076
= 226 17
imp 3078 83
all 3079
imp 3080 83
imp 97 2009
imp 3081 3082
all 3083
spec 114 6 518
spec 3084 1 3085
spec 3077 5 3086
imp 272 2225
imp 110 3088
spec 190 5 518
spec 3089 1 3090
mp 97 3091 518
mp 167 3092 518
mp 166 3087 3093
mp 184 3094 518
mp 3070 3071 3095
intro 3096
dne 3097
intro 3098
intro 3099
gen 3100
gen 3101
mp 195 3066 3102
intro 3103
mp 172 2643 518
spec 446 1 518
+ 225 5
= 3107 1
= 1 122
refl 124
law 3110
subst 3109 124 17 518 3111
subst 1728 17 124 3112 1730
= 3107 117
subst 427 5 173 518 2686
+ 51 2792
+ 101 173
+ 116 6
= 1 3118
= 3118 1
+ 101 211
+ 116 1021
= 3122 1
+ 51 102
+ 51 2764
= 3125 211
refl 3124
law 3127
subst 3126 102 2792 2912 3128
+ 116 211
+ 51 117
= 3130 3131
spec 2975 51 2976
spec 3132 1 3133
subst 3123 3124 3116 3129 3134
= 3118 117
= 6 1
spec 15 1 518
spec 14 51 3138
= 1 2885
= 2885 1
s 1639
= 2893 173
add0 1
law 3144
refl 3142
law 3146
subst 3143 1639 1 3145 3147
addS 1 0
law 3149
subst 3141 3142 173 3148 3150
refl 853
law 3152
subst 3140 853 173 3151 3153
subst 3137 853 211 3139 3154
refl 3117
law 3156
subst 3136 173 211 3155 3157
subst 3120 3121 3116 3135 3158
subst 3119 3117 3116 3159 3157
+ 995 1
+ 997 5
= 3162 1
+ 997 1
= 3164 3131
+ 1021 1
+ 51 8
= 3166 3167
all 3168
spec 23 51 518
spec 3169 101 3170
spec 3165 1 3171
subst 3163 3124 3116 3129 3172
= 3107 13
refl 249
law 3175
subst 3174 248 995 1057 3176
subst 3108 3161 3116 3173 3177
subst 3108 3116 3117 3160 3178
subst 3114 173 5 3115 3179
subst 3108 124 17 3113 3180
mp 3072 3106 3181
intro 3182
mp 448 518 3183
intro 3184
gen 3185
mp 176 3105 3186
intro 3187
dne 3188
mp 3075 518 3189
intro 3190
= 101 102
= 1 1041
add0 17
law 3194
refl 2894
law 3196
subst 3193 2894 17 3195 3197
subst 3192 0 1 2646 3198
subst 1822 25 5 518 3199
mp 37 518 3200
intro 3201
dne 3202
mp 3075 518 3203
intro 3204
mp 172 3191 3205
intro 3206
dne 3207
mp 3075 518 3208
intro 3209
gen 3210
mp 96 518 3211
intro 3212
dne 3213
intro 3214
intro 3215
gen 3216
gen 3217
mp 191 3104 3218
intro 3219
= 8 148
imp 3221 83
all 3222
imp 3223 83
imp 462 3224
all 3225
imp 186 3226
all 3227
imp 91 83
imp 196 83
all 3230
imp 3231 83
imp 3229 3232
all 3233
ind 186
mp 91 518 1305
intro 3236
dne 3237
intro 3238
gen 3239
mp 3234 3235 3240
= 25 248
imp 3242 83
all 3243
imp 3244 83
= 8 225
imp 3246 83
all 3247
imp 3248 83
spec 155 1 518
spec 154 17 3250
spec 2674 1 518
imp 1279 2032
spec 155 17 518
spec 3253 1 3254
mp 110 3255 518
subst 2009 173 5 3115 3256
mp 3075 518 3257
intro 3258
mp 2622 3252 3259
mp 2626 3251 3260
subst 3249 173 5 3115 3261
mp 3245 518 3262
intro 3263
gen 3264
mp 176 3105 3265
intro 3266
dne 3267
mp 3224 518 3268
intro 3269
= 8 248
imp 3271 83
all 3272
imp 3273 83
spec 91 6 518
subst 3274 0 1 2646 3275
mp 3224 518 3276
intro 3277
mp 172 3270 3278
intro 3279
dne 3280
intro 3281
gen 3282
intro 3283
gen 3284
mp 3228 3241 3285
mp 187 3220 3286
intro 3287
imp 3034 83
= 6 173
imp 3290 83
all 3291
imp 3292 83
imp 3289 3293
imp 178 3294
all 3295
imp 3039 83
= 0 173
imp 3298 83
all 3299
imp 3300 83
imp 3297 3301
ind 178
mp 3039 518 730
intro 3304
dne 3305
intro 3306
mp 3302 3303 3307
= 173 173
spec 3291 1 518
refl 173
law 3311
mp 3309 3310 3312
intro 3313
intro 3314
intro 3315
gen 3316
mp 3296 3308 3317
mp 179 3288 3318
intro 3319
mp 166 3087 518
spec 99 1 518
spec 98 5 3322
subst 427 5 1 518 2686
mp 1962 3323 3324
mp 184 3321 3325
mp 3070 3071 3326
intro 3327
intro 3328
gen 3329
gen 3330
mp 170 3320 3331
intro 3332
nz 1
law 3334
= 3032 2892
+ 1 6
= 3337 1639
= 6 0
imp 3338 3339
+ 1 148
= 3341 13
= 148 5
imp 3342 3343
all 3344
spec 46 173 518
spec 3345 0 3346
spec 3340 5 3347
= 3049 1
+ 148 5
= 3350 1
= 1 2894
refl 2892
law 3353
subst 3352 2892 5 2898 3354
subst 3351 5 2892 3355 518
+ 51 13
= 1 3350
+ 2795 5
= 3359 1
+ 51 18
= 3361 211
spec 2886 1 2887
refl 3167
law 3364
subst 3362 8 13 3363 3365
+ 2795 1
+ 51 25
= 3367 3368
spec 3169 5 3170
spec 3369 1 3370
subst 3360 3167 3357 3366 3371
= 3350 13
refl 7
law 3374
subst 3373 6 1021 2908 3375
subst 3351 3166 3357 3372 3376
subst 3358 7 3357 3377 3375
+ 5 211
+ 17 1021
= 3380 1
+ 17 211
= 3382 3368
+ 101 8
+ 5 102
= 3384 3385
all 3386
spec 34 5 518
spec 3387 51 3388
spec 3383 1 3389
subst 3381 3167 3357 3366 3390
= 3049 25
subst 3392 173 211 3155 3054
subst 3349 3379 3357 3391 3393
subst 3349 3357 7 3378 3394
subst 3349 7 2892 3356 3395
mp 3336 3348 3396
mp 3034 3335 3397
mp 83 518 3398
intro 3399
gen 3400
mp 159 518 3401
intro 3402
dne 3403
intro 3404
gen 3405
mp 162 3333 3406
intro 3407
spec 2063 1 518
+ 248 5
= 3410 173
= 1 124
refl 25
law 3413
subst 3412 25 5 518 3414
subst 427 5 25 3415 2686
= 3410 1
+ 51 42
s 25
s 124
= 1 3420
= 3420 1
+ 42 51
+ 5 101
+ 3424 51
= 3425 1
+ 1 2795
= 3379 3167
spec 34 1 518
spec 33 51 3429
spec 3428 17 3430
+ 1 2889
+ 5 1033
= 3433 8
= 102 2792
spec 15 17 518
spec 3435 51 3436
refl 3432
law 3438
subst 3434 2889 2795 3437 3439
+ 3424 1
= 3441 3385
spec 22 17 2804
spec 3442 51 3443
subst 3426 3432 3427 3440 3444
subst 3426 3427 3418 3431 3445
s 42
= 1 3425
+ 42 0
s 3449
+ 3424 0
s 3451
= 3452 173
add0 42
law 3454
refl 3450
law 3456
subst 3453 3449 42 3455 3457
addS 42 0
law 3459
subst 3426 3450 3447 3458 3460
refl 3423
law 3462
subst 3448 3423 3447 3461 3463
= 3420 173
spec 3435 1 3436
refl 3419
law 3467
subst 3465 25 42 3466 3468
subst 3422 3447 3423 3464 3469
subst 3422 3423 3418 3446 3470
subst 3421 3419 3418 3471 3468
+ 995 5
= 3473 1
+ 51 124
= 3475 211
refl 3368
law 3477
subst 3476 25 42 3466 3478
= 3161 3124
spec 3169 17 3170
spec 3480 1 3481
subst 3474 3368 3418 3479 3482
= 3410 13
= 248 1
= 1 1033
= 1033 1
= 1042 173
refl 2895
law 3489
subst 3488 2894 17 3195 3490
addS 17 0
law 3492
subst 3487 2895 148 3491 3493
refl 2889
law 3495
subst 3486 2889 148 3494 3496
subst 3485 2889 2795 3437 3497
refl 149
law 3499
subst 3484 148 2795 3498 3500
subst 3417 3367 3418 3483 3501
subst 3417 3418 3419 3472 3502
subst 3411 25 5 3416 3503
mp 150 3409 3504
intro 3505
mp 2065 518 3506
intro 3507
gen 3508
mp 96 518 3509
intro 3510
dne 3511
intro 3512
gen 3513
gen 3514
mp 156 3408 3515
intro 3516
= 936 135
imp 3518 83
all 3519
imp 3520 83
= 948 600
imp 3522 83
all 3523
imp 3524 83
+ 842 468
+ 600 3526
= 3527 135
spec 3523 3526 518
+ 847 64
+ 793 3530
= 3531 1153
+ 227 5
+ 532 17
= 1 3534
refl 3533
law 3536
subst 3535 3533 116 518 3537
subst 2191 116 3533 3538 2193
* 3534 5
+ 847 3540
+ 793 3541
* 3534 1
= 3542 3543
= 1 2764
refl 102
law 3546
subst 3545 102 17 518 3547
subst 1728 17 102 3548 1730
= 3542 1
+ 842 2936
+ 2254 3551
+ 64 3552
* 3533 102
* 3534 2764
= 1 3555
= 3555 1
+ 5 227
* 3558 2792
+ 17 532
* 3560 2794
= 3561 1
+ 64 842
+ 2254 2936
+ 3563 3564
+ 1148 847
* 5 532
* 116 532
+ 3567 3568
+ 3566 3569
= 3570 1
+ 842 3564
+ 64 3572
+ 847 3569
+ 1148 3574
= 3575 2726
+ 3567 1
+ 847 3577
+ 3567 848
= 3578 3579
spec 2941 2254 2942
spec 3580 2936 3581
refl 3573
law 3583
subst 3576 3572 3552 3582 3584
+ 3566 1
= 3586 2934
+ 1151 5
+ 3588 1
+ 1151 8
= 3589 3590
all 3591
spec 23 64 518
spec 3592 842 3593
spec 3587 3564 3594
subst 3571 3573 3553 3585 3595
* 5 2792
* 227 2792
+ 3597 3598
* 17 2794
* 532 2794
+ 3600 3601
= 3602 1
+ 3563 3598
+ 3566 3601
= 3605 3586
= 3601 1
+ 537 600
+ 578 793
= 3609 1
+ 2254 600
+ 3567 793
= 3612 3577
* 1 532
= 562 3614
spec 66 227 518
spec 3615 101 3616
refl 3611
law 3618
subst 3613 600 2936 3617 3619
+ 1 793
= 3609 3621
spec 3615 1 3616
refl 3608
law 3624
subst 3622 537 2254 3623 3625
subst 3610 3611 3564 3620 3626
* 532 8
+ 578 562
= 3628 3629
* 573 8
* 573 1
+ 1844 3632
= 3631 3633
all 3634
spec 74 227 518
spec 3635 1 3636
spec 3630 101 3637
subst 3607 3608 3564 3627 3638
refl 3604
law 3640
subst 3606 3598 3564 3639 3641
+ 1 3601
= 3602 3643
= 3600 1
+ 59 842
+ 69 847
= 3647 849
= 70 1030
spec 66 5 518
spec 3649 1 3650
refl 3646
law 3652
subst 3648 59 64 3651 3653
* 101 8
+ 137 340
= 3655 3656
all 3657
spec 74 5 518
spec 3658 1 3659
spec 72 101 3660
subst 3645 3646 3563 3654 3661
refl 3599
law 3663
subst 3644 3597 3563 3662 3664
subst 3603 3604 3565 3642 3665
* 3560 1
+ 70 562
= 3667 3668
* 124 1
+ 340 59
= 3670 3671
all 3672
spec 80 5 518
spec 3673 227 3674
spec 3669 2792 3675
subst 3562 3599 3565 3666 3676
subst 3562 3565 3553 3596 3677
* 3558 102
* 3560 2764
= 3680 3667
refl 3679
law 3682
subst 3681 102 2792 2912 3683
* 1 2764
= 3555 3685
+ 1 532
= 2049 3687
spec 15 227 518
spec 3688 5 3689
refl 3554
law 3691
subst 3686 3533 3558 3690 3692
subst 3557 3679 3559 3684 3693
subst 3557 3559 3553 3678 3694
subst 3556 3554 3553 3695 3692
+ 2254 842
+ 64 3697
+ 2936 3698
+ 3567 847
+ 1148 3700
+ 3568 3701
= 3702 1
+ 2936 3697
+ 64 3704
+ 3568 3700
+ 1148 3706
= 3707 2726
= 3706 1
+ 2936 842
+ 2254 3710
+ 3568 847
+ 3567 3712
= 3713 3577
+ 3568 1
+ 1 3568
= 3715 3716
spec 15 2936 518
spec 3717 842 3718
refl 3711
law 3720
subst 3714 3710 3551 3719 3721
+ 3568 3577
+ 3567 3715
= 3723 3724
* 227 573
+ 3726 8
+ 3726 1
+ 5 3728
= 3727 3729
all 3730
spec 34 2936 518
spec 3731 2254 3732
spec 3725 842 3733
subst 3709 3711 3552 3722 3734
refl 3705
law 3736
subst 3708 3704 3552 3735 3737
+ 3568 2726
+ 1148 3715
= 3739 3740
spec 3731 64 3732
spec 3741 3697 3742
subst 3703 3705 3553 3738 3743
* 3533 1
+ 842 3745
+ 2936 3746
+ 3568 3541
= 3748 3715
= 3541 1
+ 64 2254
+ 842 3751
+ 1148 3567
+ 847 3753
= 3754 1
+ 842 2254
+ 64 3756
+ 847 3567
+ 1148 3758
= 3759 2726
spec 850 2254 851
refl 3757
law 3762
subst 3760 3756 3697 3761 3763
spec 2935 2254 2943
subst 3755 3757 3698 3764 3765
= 3541 848
= 3540 1
* 3558 1
* 3560 5
= 3770 1
+ 59 537
+ 69 578
= 3773 1
+ 64 537
+ 1148 578
= 3776 2726
refl 3775
law 3778
subst 3777 537 2254 3623 3779
+ 1 578
= 3773 3781
refl 3772
law 3783
subst 3782 59 64 3651 3784
subst 3774 3775 3751 3780 3785
spec 3669 1 3675
subst 3771 3772 3751 3786 3787
= 3540 64
refl 3745
law 3790
subst 3789 3533 3558 3690 3791
subst 3768 3769 3751 3788 3792
refl 3746
law 3794
subst 3767 3745 3751 3793 3795
subst 3750 3752 3698 3766 3796
refl 3747
law 3798
subst 3749 3746 3698 3797 3799
+ 1 3541
= 3542 3801
+ 600 3746
refl 3803
law 3804
subst 3802 600 2936 3617 3805
subst 3550 3747 3699 3800 3806
subst 3550 3699 3553 3744 3807
subst 3550 3553 3554 3696 3808
subst 3544 102 17 3549 3809
subst 3532 3533 116 3539 3810
mp 3528 3529 3811
intro 3812
mp 3525 518 3813
intro 3814
gen 3815
mp 105 518 3816
intro 3817
dne 3818
mp 3521 518 3819
intro 3820
gen 3821
mp 120 518 3822
intro 3823
dne 3824
intro 3825
intro 3826
gen 3827
gen 3828
gen 3829
gen 3830
mp 147 3517 3831
intro 3832
+ 227 101
+ 3834 1
= 3835 122
imp 3836 83
all 3837
imp 3838 83
+ 532 116
+ 3840 1
= 3841 3834
imp 3842 83
all 3843
imp 3844 83
+ 3834 8
= 3846 122
spec 3843 8 518
+ 3840 18
= 3849 2792
+ 3534 1
= 3849 3851
= 3849 1
+ 101 227
+ 5 3854
+ 1 3855
+ 3533 102
+ 3534 2764
= 1 3858
= 3858 1
+ 3558 2792
+ 3560 2794
= 3862 1
+ 1 3854
+ 5 3864
spec 3387 1 3388
spec 32 3854 3866
+ 227 2792
+ 5 3868
+ 532 2794
+ 17 3870
= 3871 25
= 3870 1
+ 1 3834
+ 5 3840
= 3875 8
spec 3688 101 3689
refl 3874
law 3878
subst 3876 3834 3854 3877 3879
+ 532 8
+ 5 2049
= 3881 3882
+ 573 8
+ 573 1
+ 5 3885
= 3884 3886
all 3887
spec 34 227 518
spec 3888 1 3889
spec 3883 101 3890
subst 3873 3874 3864 3880 3891
refl 3869
law 3893
subst 3872 3868 3864 3892 3894
+ 3560 1
+ 17 2049
= 3896 3897
+ 124 1
= 3899 3384
all 3900
spec 23 5 518
spec 3901 227 3902
spec 3898 2792 3903
subst 3863 3869 3865 3895 3904
subst 3863 3865 3856 3867 3905
+ 3558 102
+ 3560 2764
= 3908 3896
refl 3907
law 3910
subst 3909 102 2792 2912 3911
+ 1 2764
= 3858 3913
refl 3857
law 3915
subst 3914 3533 3558 3690 3916
subst 3860 3907 3861 3912 3917
subst 3860 3861 3856 3906 3918
subst 3859 3857 3856 3919 3916
+ 3854 13
+ 116 532
+ 5 17
+ 3922 3923
= 3924 1
+ 1 3558
+ 101 3926
+ 5 3560
+ 116 3928
= 3929 1
+ 101 3558
+ 1 3931
+ 116 3560
+ 5 3933
= 3934 8
+ 116 25
+ 17 117
= 3936 3937
spec 2975 5 2976
spec 3938 227 3939
refl 3932
law 3941
subst 3935 3931 3855 3940 3942
spec 2971 3558 2977
subst 3930 3932 3856 3943 3944
+ 227 13
+ 101 3946
+ 532 3923
+ 116 3948
= 3949 117
= 3948 1
+ 1 3533
+ 5 3534
= 3953 8
refl 3952
law 3955
subst 3954 3533 3558 3690 3956
spec 3883 5 3890
subst 3951 3952 3926 3957 3958
refl 3947
law 3960
subst 3950 3946 3926 3959 3961
+ 3922 1
+ 116 2049
= 3963 3964
+ 3533 1
= 3966 2972
all 3967
spec 23 101 518
spec 3968 227 3969
spec 3965 13 3970
subst 3925 3947 3927 3962 3971
subst 3925 3927 3856 3945 3972
+ 3854 8
+ 3922 18
= 3975 3963
refl 3974
law 3977
subst 3976 8 13 3363 3978
+ 1 18
= 3849 3980
refl 3846
law 3982
subst 3981 3834 3854 3877 3983
subst 3853 3974 3921 3979 3984
subst 3853 3921 3856 3973 3985
subst 3853 3856 3857 3920 3986
subst 3852 102 17 3549 3987
subst 3850 3533 116 3539 3988
mp 3847 3848 3989
intro 3990
mp 3845 518 3991
intro 3992
gen 3993
mp 105 518 3994
intro 3995
dne 3996
mp 3839 518 3997
intro 3998
gen 3999
mp 120 518 4000
intro 4001
dne 4002
intro 4003
intro 4004
gen 4005
gen 4006
gen 4007
gen 4008
mp 134 3833 4009
intro 4010
= 2969 17
spec 1413 8 518
+ 227 18
= 4014 1
= 4014 13
+ 227 17
= 1 4017
refl 2764
law 4019
subst 4018 2764 101 518 4020
subst 1660 101 2764 4021 1662
+ 1 2794
+ 2764 1
+ 4017 5
= 1 4025
= 4025 1
+ 2794 1
+ 17 227
+ 4029 5
= 4030 1
+ 5 1034
spec 32 116 3866
+ 17 3533
= 4034 25
= 1282 2181
spec 15 116 518
spec 4036 1 4037
refl 2970
law 4039
subst 4035 117 1034 4038 4040
+ 4029 1
+ 17 1282
= 4042 4043
spec 3901 116 3902
spec 4044 1 4045
subst 4031 2970 4032 4041 4046
subst 4031 4032 4023 4033 4047
= 4025 13
spec 4036 5 4037
refl 4024
law 4051
subst 4049 2764 2794 4050 4052
subst 4027 4028 4023 4048 4053
subst 4026 4024 4023 4054 4052
+ 116 13
+ 227 3923
= 4057 1
+ 5 4017
= 4059 8
refl 3913
law 4061
subst 4060 2764 2794 4050 4062
all 3883
spec 34 116 518
spec 4064 1 4065
spec 2974 5 4066
subst 4058 3913 4023 4063 4067
= 4014 1282
refl 2969
law 4070
subst 4069 8 13 3363 4071
subst 4015 4056 4023 4068 4072
subst 4015 4023 4024 4055 4073
subst 4016 2764 101 4022 4074
subst 4015 102 17 3549 4075
mp 4012 4013 4076
intro 4077
mp 1415 518 4078
intro 4079
gen 4080
mp 105 518 4081
intro 4082
dne 4083
mp 1368 518 4084
intro 4085
gen 4086
mp 105 518 4087
intro 4088
dne 4089
intro 4090
intro 4091
gen 4092
gen 4093
gen 4094
mp 115 4011 4095
intro 4096
= 2892 1
spec 95 0 518
= 2894 1
subst 4100 5 1 518 2898
mp 4098 4099 4101
intro 4102
intro 4103
gen 4104
gen 4105
mp 100 4097 4106
intro 4107
spec 89 1 518
spec 3 1 518
mp 3 4109 4110
intro 4111
gen 4112
mp 92 4108 4113
intro 4114
= 1639 1
spec 84 0 518
mp 4116 4117 3145
intro 4118
gen 4119
mp 87 4115 4120
intro 4121
+ 101 17
* 4123 5
= 4124 1
* 1 18
* 5 4123
= 4127 1
+ 1030 64
+ 842 1148
= 4130 1
+ 70 64
+ 137 1148
= 4133 308
spec 66 1 518
spec 65 5 4135
refl 4132
law 4137
subst 4134 64 59 4136 4138
= 4130 2856
spec 65 17 4135
refl 4129
law 4142
subst 4140 1030 70 4141 4143
subst 4131 4132 77 4139 4144
* 5 102
+ 842 59
= 4146 4147
spec 73 17 2865
spec 4148 5 4149
subst 4128 4129 77 4145 4150
* 4123 1
* 1 4123
= 4152 4153
spec 66 18 518
spec 4154 1 4155
subst 4125 4126 77 4151 4156
gen 4157
gen 4158
gen 4159
mp 81 4122 4160
intro 4161
* 17 3032
+ 69 200
= 4163 4164
imp 72 4165
all 4166
* 5 1639
* 5 0
+ 59 4169
= 4168 4170
ind 72
* 17 2892
= 4173 1
= 69 1
+ 59 0
+ 69 0
= 4177 330
= 1 1118
mul0 5
law 4180
refl 4169
law 4182
subst 4179 4169 0 4181 4183
refl 4176
law 4185
subst 4178 0 4169 4184 4186
= 1 4177
add0 59
law 4189
subst 4188 4176 59 4190 4186
subst 4175 4176 4170 4187 4191
= 4173 70
refl 4168
law 4194
subst 4193 1639 1 3145 4195
subst 4174 59 4170 4192 4196
mp 4171 4172 4197
* 101 3049
= 4199 1
* 17 9
* 101 3047
= 4202 1
+ 68 17
* 101 18
+ 4205 101
= 4206 1
+ 71 17
+ 294 137
+ 4209 101
= 4210 1
+ 70 17
+ 69 4212
+ 137 101
+ 294 4214
= 4215 295
mulS 17 1
law 4217
subst 2680 200 4212 4218 2682
refl 4213
law 4220
subst 4216 4212 200 4219 4221
+ 4209 1
+ 294 308
= 4223 4224
+ 1783 1
+ 254 8
= 4226 4227
all 4228
spec 23 69 518
spec 4229 70 4230
spec 4225 17 4231
subst 4211 4213 4164 4222 4232
= 4206 2792
refl 4204
law 4235
subst 4234 68 71 518 4236
subst 4207 4208 4164 4233 4237
mulS 17 8
law 4239
subst 4203 4204 4164 4238 4240
= 4199 340
refl 4163
law 4243
subst 4242 3032 9 3052 4244
subst 4200 4201 4164 4241 4245
intro 4246
gen 4247
mp 4167 4198 4248
gen 4249
gen 4250
mp 75 4162 4251
intro 4252
* 173 5
= 201 4254
imp 65 4255
all 4256
* 1 0
= 4258 48
ind 65
= 4169 1
mul0 1
law 4262
subst 4261 0 48 1670 4263
mp 4259 4260 4264
= 2767 1
+ 59 5
+ 69 17
= 4268 1
+ 64 5
* 6 17
= 1 4271
spec 62 1 518
spec 61 5 4273
refl 4254
law 4275
subst 4272 4254 4270 4274 4276
= 4268 42
refl 4267
law 4279
subst 4278 59 64 518 4280
subst 4269 4270 4254 4277 4281
mulS 5 1
law 4283
subst 4266 4267 4254 4282 4284
intro 4285
gen 4286
mp 4257 4265 4287
gen 4288
mp 67 4253 4289
intro 4290
* 6 173
+ 201 173
= 4292 4293
imp 61 4294
all 4295
* 173 0
+ 4258 0
= 4297 4298
ind 61
* 6 0
= 4301 1
+ 4169 0
= 1 4303
add0 4258
law 4305
refl 4298
law 4307
subst 4304 4298 4258 4306 4308
= 1 4169
refl 4258
law 4311
subst 4310 4258 0 4263 4312
subst 706 4258 4298 4309 4313
mul0 173
law 4315
subst 4302 0 4298 4314 4316
mp 4299 4300 4317
* 148 6
= 4319 1
+ 58 6
+ 2082 148
= 4322 1
+ 60 6
+ 69 5
+ 4325 148
= 4326 1
+ 60 5
s 4328
+ 4325 17
s 4330
= 4331 1
+ 4267 1
s 4333
+ 4268 5
s 4335
= 4336 1
+ 4267 173
+ 4268 6
= 4339 3337
= 1 2767
refl 201
law 4342
subst 4341 201 4267 4284 4343
refl 4338
law 4345
subst 4340 4267 201 4344 4346
= 1 4339
addS 4267 1
law 4349
subst 4348 4338 4334 4350 4346
subst 4337 4338 4293 4347 4351
= 4331 173
+ 4325 1
+ 330 5
= 4354 4355
+ 294 5
+ 4357 1
+ 295 5
= 4358 4359
all 4360
spec 29 59 518
spec 4361 1 4362
spec 4356 5 4363
refl 4329
law 4365
subst 4353 4328 4333 4364 4366
subst 4332 4334 4293 4352 4367
addS 60 5
law 4369
subst 4327 4329 4293 4368 4370
= 4322 3341
refl 4321
law 4373
subst 4372 58 60 518 4374
subst 4323 4324 4293 4371 4375
mulS 6 1
law 4377
subst 4320 4321 4293 4376 4378
intro 4379
gen 4380
mp 4296 4318 4381
gen 4382
mp 63 4291 4383
intro 4384
* 51 173
= 4386 173
imp 56 4387
all 4388
* 51 0
= 4390 0
ind 56
mul0 51
law 4393
mp 4391 4392 4394
* 51 6
= 4396 1
+ 55 51
+ 1000 51
= 4399 1
+ 55 0
s 4401
+ 1000 0
s 4403
= 4404 1
s 55
s 1000
= 4407 173
refl 4406
law 4409
subst 4408 55 1 518 4410
= 4404 173
add0 55
law 4413
refl 4402
law 4415
subst 4412 4401 55 4414 4416
subst 4405 4406 173 4411 4417
addS 55 0
law 4419
subst 4400 4402 173 4418 4420
mulS 51 1
law 4422
subst 4397 4398 173 4421 4423
intro 4424
gen 4425
mp 4389 4395 4426
mp 57 4385 4427
intro 4428
= 1372 1
+ 4258 1
+ 4169 5
= 4432 1
= 4432 13
refl 4431
law 4435
subst 4434 4258 0 4263 4436
subst 4433 2 1 4110 4437
mulS 1 0
law 4439
subst 4430 4431 1 4438 4440
gen 4441
mp 54 4429 4442
intro 4443
* 0 173
= 4445 0
imp 49 4446
all 4447
* 0 0
= 4449 0
ind 49
mul0 0
law 4452
mp 4450 4451 4453
* 0 6
= 4455 1
+ 48 0
+ 1655 0
= 4458 1
add0 48
law 4460
subst 4459 48 0 518 4461
mulS 0 1
law 4463
subst 4456 4457 0 4462 4464
intro 4465
gen 4466
mp 4448 4454 4467
mp 50 4444 4468
intro 4469
= 102 25
imp 4471 1777
= 117 8
imp 4473 2694
all 4474
spec 40 17 518
spec 4475 5 4476
spec 4472 1 4477
= 124 1
= 3424 1
spec 14 5 3138
subst 4480 13 8 4481 518
subst 4479 42 8 4482 3466
mp 36 4478 4483
intro 4484
gen 4485
gen 4486
gen 4487
mp 47 4470 4488
intro 4489
+ 17 173
= 4491 3032
imp 4492 37
imp 38 4493
all 4494
= 2892 1639
imp 4496 93
ind 38
subst 4100 1639 1 3145 518
subst 271 2892 1 4499 3355
intro 4500
mp 4497 4498 4501
= 3419 9
inj 25 8
law 4504
+ 101 6
= 4506 1
subst 4507 3032 9 3052 518
= 1 4506
addS 17 1
law 4510
refl 4491
law 4512
subst 4509 4491 3419 4511 4513
subst 3422 4491 9 4508 4514
mp 4503 4505 4515
mp 36 518 4516
intro 4517
intro 4518
gen 4519
mp 4495 4502 4520
gen 4521
gen 4522
mp 41 4490 4523
intro 4524
+ 101 18
= 4526 1
+ 4123 5
= 4528 1
+ 3923 1
+ 17 101
+ 4531 1
+ 17 102
= 4532 4533
spec 3901 17 3902
spec 4534 1 4535
= 4528 13
spec 3435 5 3436
refl 19
law 4539
subst 4537 18 3923 4538 4540
subst 4529 4530 31 4536 4541
= 1 4528
+ 4123 1
+ 101 25
= 4544 4545
= 4024 2969
all 4547
spec 23 17 518
spec 4548 5 4549
spec 4546 1 4550
subst 4543 19 20 4551 4540
subst 4527 19 31 4542 4552
gen 4553
gen 4554
gen 4555
mp 35 4525 4556
intro 4557
+ 17 13
+ 124 17
= 1 4560
spec 4548 1 4549
spec 3900 5 4562
refl 26
law 4564
subst 4561 26 4559 4563 4565
= 4526 102
refl 20
law 4568
subst 4567 8 13 3363 4569
subst 4527 4559 26 4566 4570
subst 4529 20 26 4571 4551
gen 4572
gen 4573
gen 4574
mp 30 4558 4575
intro 4576
+ 18 173
+ 17 3032
= 4578 4579
imp 21 4580
all 4581
+ 8 0
+ 5 1639
= 4583 4584
ind 21
+ 18 0
= 4587 1
= 18 25
= 1 2892
refl 1639
law 4591
subst 4590 1639 1 3145 4592
refl 8
law 4594
subst 4589 1 1639 4593 4595
add0 8
law 4597
subst 4588 8 4584 4596 4598
mp 4585 4586 4599
+ 4123 6
= 4601 1
s 19
s 4528
= 4604 1
s 20
s 4526
= 4607 1
+ 17 9
+ 101 3047
= 4610 102
refl 4609
law 4612
subst 4611 9 3032 3055 4613
= 1 4610
addS 17 8
law 4616
subst 4615 4609 4606 4617 4613
subst 4608 4609 4579 4614 4618
= 4604 173
refl 4603
law 4621
subst 4620 19 20 518 4622
subst 4605 4606 4579 4619 4623
addS 18 1
law 4625
subst 4602 4603 4579 4624 4626
intro 4627
gen 4628
mp 4582 4600 4629
gen 4630
gen 4631
mp 24 4577 4632
intro 4633
+ 173 5
= 3032 4635
imp 14 4636
all 4637
= 1639 2
ind 14
+ 0 5
= 1 4641
refl 2
law 4643
subst 4642 2 1 4110 4644
subst 4098 1 2 4645 3145
mp 4639 4640 4646
s 13
+ 6 17
= 1 4649
spec 11 1 518
spec 10 5 4651
refl 4635
law 4653
subst 4650 4635 4648 4652 4654
= 3047 173
refl 9
law 4657
subst 4656 8 13 518 4658
subst 3048 4648 4635 4655 4659
subst 3349 9 4635 4660 3052
intro 4661
gen 4662
mp 4638 4647 4663
gen 4664
mp 16 4634 4665
intro 4666
+ 6 173
s 3032
= 4668 4669
imp 10 4670
all 4671
+ 173 0
= 4673 3142
ind 10
+ 6 0
= 4676 1
subst 3290 1 1639 4593 3312
add0 173
law 4679
subst 4677 173 3142 4678 4680
mp 4674 4675 4681
+ 148 6
= 4683 1
s 7
s 3350
= 4686 1
s 9
s 3047
= 4689 173
refl 4688
law 4691
subst 4690 9 3032 3055 4692
= 4686 173
refl 4685
law 4695
subst 4694 7 9 518 4696
subst 4687 4688 4669 4693 4697
addS 6 1
law 4699
subst 4684 4685 4669 4698 4700
intro 4701
gen 4702
mp 4672 4682 4703
gen 4704
mp 12 4667 4705
intro 4706
+ 0 173
= 4708 173
imp 3 4709
all 4710
+ 0 0
= 4712 0
ind 3
add0 0
law 4715
mp 4713 4714 4716
+ 0 6
= 4718 1
s 2
s 4641
= 4721 173
refl 4720
law 4723
subst 4722 2 1 518 4724
addS 0 1
law 4726
subst 4719 4720 173 4725 4727
intro 4728
gen 4729
mp 4711 4717 4730
mp 4 4707 4731"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((n1 * n2) = n0)) → ((((n1 * n2) = n0) → ((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n0) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → ((n3 = n1) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False)))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (((∃ n3 : Nat, ((n1 * n3) = n0)) → ((n1 * n2) = n0)) ∧ (((n1 * n2) = n0) → (∃ n3 : Nat, ((n1 * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n0)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n0))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) ∧ (n3 = n1)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, ((n1 * n5) = n0)) → ((∃ n5 : Nat, ((n2 * n5) = n0)) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n3) + n5) = n0))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n4) + n5) = n0))))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3))))))))))))))) :=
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
