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
s 83
+ 84 2
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
* 83 6
s 626
= 85 627
imp 628 10
all 629
imp 630 10
* 2 627
+ 632 83
= 14 633
imp 634 10
all 635
imp 636 10
imp 637 10
imp 631 638
imp 639 10
* 6 33
s 641
+ 642 2
s 24
* 644 0
s 645
= 643 646
imp 647 10
all 648
imp 649 10
* 2 646
+ 651 641
= 4 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 650 657
imp 658 10
imp 64 659
imp 30 660
all 661
all 662
imp 23 10
imp 663 664
imp 665 10
imp 666 10
imp 640 667
imp 668 10
imp 669 10
all 670
imp 671 10
imp 672 10
all 673
imp 674 10
imp 675 10
all 676
imp 677 10
all 678
all 679
+ 26 2
= 681 83
imp 682 10
all 683
imp 684 10
= 0 82
imp 685 686
= 4 82
imp 688 686
= 25 151
imp 690 10
all 691
imp 692 10
* 6 218
s 694
+ 695 2
= 696 646
imp 697 10
all 698
imp 699 10
+ 651 694
= 4 701
imp 702 10
all 703
imp 704 10
imp 705 10
imp 700 706
imp 707 10
imp 64 708
imp 693 709
all 710
all 711
s 33
* 713 6
s 714
= 3 715
imp 716 10
all 717
imp 718 10
* 2 715
+ 720 0
= 14 721
imp 722 10
all 723
imp 724 10
imp 725 10
imp 719 726
imp 727 10
imp 728 10
imp 712 729
imp 730 10
imp 731 10
imp 640 732
imp 733 10
imp 734 10
all 735
imp 736 10
imp 737 10
all 738
imp 739 10
* 2 0
= 741 107
imp 742 10
imp 740 743
imp 744 10
imp 745 10
all 746
imp 747 10
= 85 26
imp 749 10
all 750
imp 751 10
imp 688 10
* 26 2
= 754 0
imp 755 10
all 756
imp 757 10
imp 758 10
imp 753 759
imp 752 760
imp 761 10
imp 748 762
imp 763 10
imp 764 10
imp 689 765
imp 766 10
imp 767 10
imp 687 768
imp 769 10
imp 685 183
imp 688 183
= 25 33
imp 773 10
all 774
imp 775 10
imp 776 709
all 777
all 778
* 216 6
s 780
= 3 781
imp 782 10
all 783
imp 784 10
* 2 781
+ 786 0
= 14 787
imp 788 10
all 789
imp 790 10
imp 791 10
imp 785 792
imp 793 10
imp 794 10
imp 779 795
imp 796 10
imp 797 10
imp 640 798
imp 799 10
imp 800 10
all 801
imp 802 10
imp 803 10
all 804
imp 805 10
* 2 6
= 807 107
imp 808 10
imp 806 809
imp 810 10
imp 811 10
all 812
imp 813 10
= 754 6
imp 815 10
all 816
imp 817 10
imp 818 10
imp 753 819
imp 752 820
imp 821 10
imp 814 822
imp 823 10
imp 824 10
imp 772 825
imp 826 10
imp 827 10
imp 771 828
imp 829 10
= 0 6
imp 830 831
imp 770 832
all 833
all 834
all 835
all 836
all 837
all 838
= 208 4
imp 840 10
all 841
imp 842 10
= 374 107
imp 844 10
all 845
imp 846 10
imp 847 10
imp 194 848
imp 401 849
all 850
imp 851 10
imp 843 852
imp 853 10
imp 854 10
imp 476 855
imp 856 10
= 374 4
imp 858 10
all 859
imp 860 10
imp 861 10
imp 485 862
imp 401 863
all 864
imp 865 10
imp 378 866
imp 867 10
imp 868 10
imp 401 869
imp 870 10
= 196 4
imp 872 10
imp 194 873
imp 874 10
imp 875 10
all 876
imp 877 10
imp 190 878
imp 879 10
imp 185 880
imp 881 10
+ 14 2
= 883 6
imp 884 10
all 885
imp 886 10
imp 882 887
imp 871 888
imp 857 889
all 890
all 891
all 892
all 893
+ 5 2
= 895 0
imp 896 10
all 897
imp 898 10
* 5 26
s 900
= 25 901
imp 902 10
all 903
imp 904 10
* 2 901
+ 906 14
= 33 907
imp 908 10
all 909
imp 910 10
imp 911 10
imp 905 912
imp 913 10
+ 348 2
= 915 40
imp 916 10
all 917
imp 918 10
= 32 534
imp 920 10
all 921
imp 922 10
+ 539 6
= 158 924
imp 925 10
all 926
imp 927 10
imp 928 10
imp 923 929
imp 930 10
imp 931 887
imp 167 932
imp 919 933
all 934
all 935
all 936
imp 937 887
imp 344 938
imp 914 939
imp 317 940
imp 899 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
imp 949 10
imp 894 950
imp 951 10
imp 952 10
imp 839 953
imp 954 10
imp 955 10
imp 680 956
imp 957 10
imp 958 10
imp 625 959
imp 960 10
imp 961 10
imp 614 962
imp 963 10
imp 964 10
imp 525 965
imp 966 10
imp 967 10
imp 507 968
imp 969 10
imp 970 10
imp 472 971
imp 972 10
imp 973 10
imp 435 974
imp 975 10
imp 976 10
imp 416 977
imp 978 10
imp 979 10
imp 391 980
imp 981 10
imp 982 10
imp 283 983
imp 984 10
imp 985 10
imp 81 986
imp 987 10
= 85 0
imp 989 10
all 990
imp 991 10
= 2 0
imp 515 993
imp 861 994
all 995
imp 996 10
imp 992 997
imp 998 10
* 0 14
= 374 1000
imp 1001 10
all 1002
imp 1003 10
* 0 2
= 6 1005
imp 1006 442
imp 1007 10
imp 1008 10
all 1009
imp 1010 10
imp 411 1011
imp 1004 1012
imp 999 1013
all 1014
all 1015
all 1016
= 2 82
imp 183 1018
+ 619 2
= 1020 0
imp 1021 10
imp 194 1022
imp 1023 10
imp 1024 10
all 1025
imp 1026 10
imp 190 1027
imp 1028 10
imp 1019 1029
imp 1030 10
= 208 0
imp 1032 10
all 1033
imp 1034 10
imp 1035 407
imp 407 1035
imp 1037 10
imp 1036 1038
imp 1039 10
imp 1031 1040
all 1041
all 1042
all 1043
= 374 33
imp 1045 10
all 1046
imp 1047 10
= 2 26
imp 515 1049
imp 1048 1050
all 1051
imp 1052 10
imp 752 1053
imp 1054 10
imp 686 10
* 4 2
= 1057 107
imp 1058 10
all 1059
imp 1060 10
imp 686 184
= 186 4
imp 1063 10
all 1064
imp 1065 10
= 32 107
imp 1067 10
all 1068
imp 1069 10
* 4 0
+ 1071 2
= 1072 107
imp 1073 10
imp 1070 1074
imp 1075 10
imp 1076 10
all 1077
imp 1078 10
imp 1066 1079
imp 1080 10
imp 1062 1081
imp 1082 10
imp 686 183
* 4 14
+ 1085 2
* 26 107
= 1086 1087
imp 1088 10
imp 1070 1089
imp 1090 10
imp 1091 10
all 1092
imp 1093 10
imp 1066 1094
imp 1095 10
imp 1084 1096
imp 1097 10
* 107 0
= 1099 82
imp 1100 1018
* 26 4
= 186 1102
imp 1103 10
all 1104
imp 1105 10
* 33 107
= 32 1107
imp 1108 10
all 1109
imp 1110 10
* 1102 6
+ 1112 2
= 1113 1087
imp 1114 10
imp 1111 1115
imp 1116 10
imp 1117 10
all 1118
imp 1119 10
imp 1106 1120
imp 1121 10
imp 1101 1122
imp 1123 10
* 107 14
= 6 1125
imp 526 10
imp 1126 1127
imp 1128 10
imp 1124 1129
imp 1098 1130
imp 1083 1131
imp 1061 1132
imp 1056 1133
imp 1055 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140
= 85 4
imp 1142 10
all 1143
imp 1144 10
= 2 4
imp 515 1146
imp 847 1147
all 1148
imp 1149 10
imp 1145 1150
imp 1151 10
= 1057 0
imp 1153 10
all 1154
imp 1155 10
imp 1156 10
imp 378 514
imp 847 1158
all 1159
imp 410 514
imp 847 1161
all 1162
imp 1163 10
imp 1160 1164
imp 1165 10
imp 1031 1166
imp 1035 1167
imp 1157 1168
imp 1152 1169
all 1170
all 1171
all 1172
all 1173
imp 1174 10
imp 1141 1175
imp 1176 10
imp 1177 10
imp 1044 1178
imp 1179 10
imp 1180 10
imp 1017 1181
imp 1182 10
imp 1183 10
imp 988 1184
imp 1185 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
* 51 5
s 1952
= 846 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 51
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
= 184 0
imp 1967 89
all 1968
imp 1969 89
* 5 394
s 1971
+ 1972 1
s 183
* 1974 127
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1971
= 142 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 355 1989
imp 1970 1990
all 1991
all 1992
imp 1966 89
imp 1993 1994
imp 1995 89
imp 1996 89
imp 1966 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
all 2005
* 183 720
s 2007
= 7 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 5
= 896 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 558
imp 541 2022
all 2023
all 2024
= 184 127
imp 2026 89
all 2027
imp 2028 89
= 394 673
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 671 2034
imp 2035 89
imp 2036 558
imp 2029 2037
imp 2025 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
* 5 549
s 2047
+ 2048 1
= 2049 1976
imp 2050 89
all 2051
imp 2052 89
+ 1981 2047
= 142 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 355 2061
imp 713 2062
all 2063
all 2064
imp 709 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 1966 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
s 542
= 184 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 2062
all 2083
all 2084
* 127 394
s 2086
+ 2087 1
s 591
* 2089 5
s 2090
= 2088 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 2086
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2085 2105
imp 2106 89
imp 2107 89
imp 1966 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2077 2116
all 2117
all 2118
all 2119
imp 2077 89
all 2121
imp 2122 89
all 2123
all 2124
* 5 542
s 2126
+ 2127 1
= 2128 1976
imp 2129 89
all 2130
imp 2131 89
+ 1981 2126
= 142 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 355 2140
imp 1970 2141
all 2142
all 2143
= 695 1953
imp 2145 89
all 2146
imp 2147 89
+ 1958 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 2144 2157
imp 2158 89
imp 2159 89
imp 1966 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 1203
all 2169
all 2170
= 695 2091
imp 2172 89
all 2173
imp 2174 89
+ 2096 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2085 2184
imp 2185 89
imp 2186 89
imp 1966 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 184 549
imp 2196 89
all 2197
imp 2198 89
* 5 720
s 2200
+ 2201 1
= 2202 1976
imp 2203 89
all 2204
imp 2205 89
+ 1981 2200
= 142 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 355 2214
imp 2199 2215
all 2216
all 2217
* 593 5
s 2219
= 695 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2218 2234
imp 2235 89
imp 2236 89
imp 1966 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
* 1 127
= 5 2246
imp 2247 89
imp 2245 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2195 2253
all 2254
all 2255
all 2256
= 592 2220
imp 2258 89
all 2259
imp 2260 89
+ 2225 142
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2218 2270
imp 2271 89
imp 2272 89
imp 1966 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2245 119
imp 2281 2282
all 2283
all 2284
all 2285
all 2286
* 5 896
s 2288
+ 2289 1
= 2290 1976
imp 2291 89
all 2292
imp 2293 89
+ 1981 2288
= 142 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 355 2302
imp 713 2303
all 2304
all 2305
imp 2306 2066
imp 2307 89
imp 2308 89
imp 1966 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
+ 720 542
= 184 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 2303
all 2323
all 2324
* 394 127
s 2326
+ 2327 1
+ 542 142
s 2329
* 2330 5
s 2331
= 2328 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 2326
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2325 2346
imp 2347 89
imp 2348 89
imp 1966 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2317 2357
all 2358
all 2359
imp 2077 2360
all 2361
all 2362
all 2363
= 184 720
imp 2365 89
all 2366
imp 2367 89
imp 2368 2303
all 2369
all 2370
* 2078 5
s 2372
= 592 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 142
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2371 2387
imp 2388 89
imp 2389 89
imp 1966 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2199 2303
all 2399
all 2400
imp 2401 2234
imp 2402 89
imp 2403 89
imp 1966 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 944
imp 2398 2413
imp 147 2414
all 2415
all 2416
all 2417
all 2418
all 2419
= 846 394
imp 2421 89
all 2422
imp 2423 89
* 5 903
s 2425
+ 2426 1
= 2427 1976
imp 2428 89
all 2429
imp 2430 89
+ 1981 2425
= 142 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 355 2439
imp 2199 2440
all 2441
all 2442
imp 2443 2234
imp 2444 89
imp 2445 89
imp 1966 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
= 64 127
imp 2454 2455
all 2456
= 1588 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
= 184 896
imp 2463 89
all 2464
imp 2465 89
imp 2466 2440
all 2467
all 2468
s 549
* 2470 5
s 2471
= 695 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 127
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 2485 89
imp 2469 2486
imp 2487 89
imp 2488 89
imp 1966 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 527
all 2498
= 143 17
imp 2500 89
all 2501
imp 2502 89
imp 2499 2503
imp 2503 2499
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2462 2508
imp 2457 2509
imp 1760 2510
imp 2424 2511
all 2512
all 2513
all 2514
all 2515
all 2516
+ 394 1
= 2518 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 780
imp 1713 780
imp 2368 2440
all 2525
all 2526
= 695 2373
imp 2528 89
all 2529
imp 2530 89
+ 2378 127
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2527 2540
imp 2541 89
imp 2542 89
imp 1966 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
* 1 17
= 2552 142
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 1713 89
= 1588 17
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2560 2565
imp 2424 2566
imp 2567 89
imp 2559 2568
imp 2569 89
imp 2570 89
imp 2524 2571
imp 2572 89
imp 2573 89
imp 2523 2574
imp 2575 89
imp 2412 2455
imp 2576 2577
all 2578
all 2579
all 2580
all 2581
all 2582
= 143 51
imp 2584 89
all 2585
imp 2586 89
imp 2587 781
imp 2455 89
imp 2412 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 846 142
imp 2595 89
all 2596
imp 2597 89
= 1620 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 1760 2603
imp 2598 2604
imp 2605 89
imp 2594 2606
imp 2607 89
imp 2608 89
imp 782 2609
imp 2610 89
imp 2611 89
imp 2588 2612
imp 2613 89
all 2577
imp 2614 2615
all 2616
all 2617
all 2618
all 2619
imp 2614 2605
all 2621
all 2622
all 2623
all 2624
imp 2412 527
all 2626
imp 2614 2627
all 2628
all 2629
all 2630
all 2631
= 128 51
imp 2633 89
all 2634
imp 2635 89
imp 2636 781
= 0 0
imp 2638 781
= 64 0
imp 2640 89
imp 2245 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2638 89
imp 1154 89
imp 2647 2648
imp 1861 2649
imp 2650 89
imp 2646 2651
imp 2652 89
imp 2653 89
imp 2639 2654
imp 2655 89
imp 2656 89
imp 2637 2657
imp 2658 89
imp 2659 781
all 2660
all 2661
all 2662
imp 2614 2588
all 2664
all 2665
all 2666
all 2667
+ 542 1
= 2669 51
imp 2670 89
all 2671
imp 2672 89
imp 2673 1713
= 142 0
imp 2675 1713
* 5 949
s 2677
+ 2678 1
= 2679 1976
imp 2680 89
all 2681
imp 2682 89
+ 1981 2677
= 142 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 355 2691
imp 2466 2692
all 2693
all 2694
imp 2695 2486
imp 2696 89
imp 2697 89
imp 1966 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 2246 394
imp 2707 89
imp 2706 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
= 846 542
imp 2714 89
all 2715
imp 2716 89
imp 2675 89
* 542 1
= 2719 127
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2717 2725
imp 2726 89
imp 2713 2727
imp 2728 89
imp 2729 89
imp 2676 2730
imp 2731 89
imp 2732 89
imp 2674 2733
imp 2734 89
imp 2673 781
imp 2675 781
imp 2199 2692
all 2738
all 2739
imp 2740 2234
imp 2741 89
imp 2742 89
imp 1966 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 64 394
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 2719 5
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2718 2763
imp 2717 2764
imp 2765 89
imp 2758 2766
imp 2767 89
imp 2768 89
imp 2737 2769
imp 2770 89
imp 2771 89
imp 2736 2772
imp 2773 89
imp 2774 767
imp 2735 2775
all 2776
all 2777
all 2778
all 2779
all 2780
all 2781
= 70 127
imp 2783 89
all 2784
imp 2785 89
imp 527 89
imp 453 2787
imp 1120 2788
all 2789
imp 2790 89
imp 2786 2791
imp 2792 89
imp 2793 89
imp 1221 2794
imp 2795 89
imp 446 123
imp 1120 2797
imp 2796 2798
all 2799
all 2800
all 2801
= 70 142
imp 2803 89
all 2804
imp 2805 89
imp 398 89
imp 453 2807
imp 1120 2808
all 2809
imp 2810 89
imp 2806 2811
imp 2812 89
imp 2813 89
imp 1221 2814
imp 2815 89
imp 409 2787
imp 1120 2817
all 2818
imp 2819 89
imp 446 2820
imp 2821 89
imp 2822 89
imp 1120 2823
imp 2824 89
= 930 142
imp 2826 89
imp 453 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 255 2832
imp 2833 89
imp 928 2834
imp 2835 89
imp 2836 123
imp 2825 2837
imp 2816 2838
all 2839
all 2840
all 2841
all 2842
* 591 542
s 2844
= 184 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 17
= 549 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
= 1273 720
imp 2859 89
all 2860
imp 2861 89
= 7 1888
imp 2863 89
all 2864
imp 2865 89
+ 1893 5
= 903 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 123
imp 912 2875
imp 2862 2876
all 2877
all 2878
all 2879
imp 2880 123
imp 1068 2881
imp 2858 2882
imp 750 2883
imp 1294 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
imp 2892 89
imp 2843 2893
imp 2894 89
imp 2895 89
imp 2782 2896
imp 2897 89
imp 2898 89
imp 2125 2899
imp 2900 89
imp 2901 89
imp 1951 2902
imp 2903 89
imp 2904 89
imp 1945 2905
imp 2906 89
imp 2907 89
imp 1463 2908
imp 2909 89
imp 2910 89
imp 1442 2911
imp 2912 89
imp 2913 89
imp 1200 2914
imp 2915 89
imp 2916 89
imp 1150 2917
imp 2918 89
imp 2919 89
imp 1131 2920
imp 2921 89
imp 2922 89
imp 1110 2923
imp 2924 89
imp 2925 89
imp 1013 2926
imp 2927 89
imp 2928 89
imp 746 2929
imp 2930 89
imp 1813 1832
all 2932
all 2933
imp 944 89
imp 1813 2935
imp 2935 1813
imp 2937 89
imp 2936 2938
imp 2939 89
imp 1405 2940
all 2941
all 2942
= 5 268
imp 2944 1170
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 1126 2949
imp 1836 2950
imp 1867 2951
all 2952
all 2953
all 2954
imp 2786 295
imp 295 2786
imp 2957 89
imp 2956 2958
imp 2959 89
imp 1682 2960
all 2961
all 2962
all 2963
= 59 549
imp 2965 89
all 2966
imp 2967 89
= 1 542
imp 1204 2969
imp 2968 2970
all 2971
imp 2972 89
imp 2717 2973
imp 2974 89
= 1620 394
imp 2976 89
all 2977
imp 2978 89
+ 751 1
= 2980 394
imp 2981 89
imp 760 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 389 2987
imp 2988 89
imp 2524 2989
imp 2990 89
imp 1713 781
* 542 394
= 162 2993
imp 2994 89
imp 760 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 389 3000
imp 3001 89
imp 2992 3002
imp 3003 89
= 2326 0
imp 3005 206
* 542 142
= 246 3007
imp 3008 89
all 3009
imp 3010 89
* 549 394
= 7 3012
imp 3013 89
all 3014
imp 3015 89
* 3007 5
+ 3017 1
= 3018 2993
imp 3019 89
imp 3016 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3011 3025
imp 3026 89
imp 3006 3027
imp 3028 89
* 394 17
= 5 3030
imp 1399 89
imp 3031 3032
imp 3033 89
imp 3029 3034
imp 3004 3035
imp 2991 3036
imp 2979 3037
imp 2560 3038
imp 2975 3039
all 3040
all 3041
all 3042
all 3043
all 3044
all 3045
= 1 142
imp 1204 3047
imp 398 3048
all 3049
imp 3050 89
imp 2598 3051
imp 3052 89
imp 1645 89
imp 398 1830
all 3055
imp 398 1811
all 3057
imp 3058 89
imp 3056 3059
imp 3060 89
imp 1682 3061
imp 2786 3062
imp 3054 3063
imp 3053 3064
all 3065
all 3066
all 3067
all 3068
imp 3069 89
imp 3046 3070
imp 3071 89
imp 3072 89
imp 2964 3073
imp 3074 89
imp 3075 89
imp 2955 3076
imp 3077 89
hyp
mp 2931 3079 3079
mp 3078 3080 3079
intro 3081
intro 3082
mp 2955 3079 3079
mp 2964 3079 3079
mp 3046 3079 3079
mp 3069 3086 3079
intro 3087
mp 3072 3085 3088
intro 3089
mp 3075 3084 3090
intro 3091
mp 3078 3083 3092
intro 3093
= 1620 17
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3056 3099
imp 3099 3056
imp 3101 89
imp 3100 3102
= 1 394
imp 1204 3104
imp 1777 3105
all 3106
imp 3107 89
imp 2424 3108
imp 3109 89
imp 1777 1811
all 3111
imp 3112 2462
imp 2462 3112
imp 3114 89
imp 3113 3115
imp 3116 89
imp 3110 3117
spec 2942 127 3079
spec 3118 5 3119
mp 3053 3120 3079
mp 3101 3079 3079
intro 3122
intro 3123
mp 3103 3121 3124
intro 3125
dne 3126
= 1588 127
imp 3128 89
all 3129
imp 3130 89
imp 1154 2461
imp 3131 3132
= 2719 17
imp 3134 89
all 3135
imp 3136 89
imp 944 2762
imp 3137 3138
all 3139
spec 1158 127 3079
spec 3140 5 3141
spec 3133 17 3142
mp 3098 3143 3079
mp 2786 3144 3079
mp 1645 3079 3145
intro 3146
mp 3099 3127 3147
mp 3056 3079 3148
imp 3058 2603
imp 2603 3058
imp 3151 89
imp 3150 3152
spec 3118 1 3119
mp 3053 3154 3079
mp 3151 3079 3079
intro 3156
intro 3157
mp 3153 3155 3158
intro 3159
dne 3160
imp 944 2461
imp 2564 3162
spec 3140 1 3141
spec 3163 17 3164
mp 2602 3165 3079
= 64 17
spec 444 5 3079
= 1069 1
imp 811 2783
imp 1773 3170
imp 1713 206
= 762 17
imp 3173 89
imp 760 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 389 3179
imp 3180 89
imp 3172 3181
imp 3182 89
imp 3183 1151
imp 3098 3184
all 3185
spec 843 5 3079
spec 3186 17 3187
spec 3171 1 3188
mp 2786 3189 3079
mp 1682 3190 3079
= 1 69
= 70 2552
spec 66 5 3079
spec 3193 1 3194
refl 59
law 3196
subst 3192 59 64 3195 3197
subst 3169 59 17 3191 3198
mp 3167 3168 3199
intro 3200
mp 446 3166 3201
mp 1645 3079 3202
intro 3203
mp 2603 3161 3204
mp 3058 3149 3205
intro 3206
intro 3207
intro 3208
intro 3209
intro 3210
gen 3211
gen 3212
gen 3213
gen 3214
mp 3069 3094 3215
intro 3216
= 142 208
imp 3218 89
all 3219
spec 213 127 3079
mp 2560 3221 3079
* 542 127
= 17 3223
* 3223 208
= 235 3225
* 127 208
* 549 142
* 3228 208
= 3227 3229
= 127 3228
imp 3230 3231
* 142 208
= 3233 236
= 142 5
imp 3234 3235
all 3236
spec 244 17 3079
spec 3237 3223 3238
spec 3232 1 3239
* 3228 1
= 268 3241
= 2086 1
* 3223 142
= 2326 1
* 549 542
= 3246 1
* 542 751
* 394 142
* 549 3249
= 3250 1
* 142 542
* 127 3252
* 3228 394
= 1 3254
= 3254 1
* 127 542
* 3257 142
* 142 549
* 3259 394
= 3260 1
* 127 3007
* 142 3012
= 3263 1620
* 549 1
* 1 549
= 3265 3266
spec 66 542 3079
spec 3267 142 3268
refl 3262
law 3270
subst 3264 3007 3252 3269 3271
* 3259 1
* 142 3265
= 3273 3274
* 1586 1
* 394 59
= 3276 3277
all 3278
spec 86 127 3079
spec 3279 542 3280
spec 3275 142 3281
subst 3261 3262 3253 3272 3282
* 1 394
= 3254 3284
spec 3267 127 3268
refl 3244
law 3287
subst 3285 3223 3257 3286 3288
subst 3256 3258 3253 3283 3289
subst 3255 3244 3253 3290 3288
* 127 142
* 542 3292
* 142 394
* 549 3294
= 3295 1
* 549 1620
= 3241 3297
* 720 5
* 3299 1
* 720 59
= 3300 3301
all 3302
spec 86 542 3079
spec 3303 127 3304
spec 3298 142 3305
subst 3255 3244 3293 3306 3288
subst 3296 3244 3258 3289 3307
subst 3296 3258 3262 3282 3308
subst 3296 3262 3253 3272 3309
= 3250 3265
= 1588 3284
spec 66 142 3079
spec 3312 127 3313
refl 3248
law 3315
subst 3311 751 3292 3314 3316
subst 3251 3293 3253 3310 3317
subst 3251 3253 3244 3291 3318
= 3246 3265
= 1 3249
= 246 394
imp 3322 89
all 3323
imp 3324 89
= 7 542
imp 3326 89
all 3327
imp 3328 89
+ 3249 1
= 3330 542
imp 3331 89
imp 3329 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3325 3337
imp 3338 89
imp 2676 3339
imp 3340 89
= 1588 542
imp 3342 89
all 3343
imp 3344 89
= 2719 549
imp 3346 89
all 3347
imp 3348 89
= 394 0
imp 3350 206
= 246 542
imp 3352 89
all 3353
imp 3354 89
= 7 549
imp 3356 89
all 3357
imp 3358 89
* 542 5
+ 3360 1
= 3361 549
imp 3362 89
imp 3359 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3355 3368
imp 3369 89
imp 3351 3370
imp 3371 89
imp 3372 3342
imp 3349 3373
= 3265 17
imp 3375 89
all 3376
imp 3377 89
= 542 0
imp 3379 206
= 246 549
imp 3381 89
all 3382
imp 3383 89
= 7 720
imp 3385 89
all 3386
imp 3387 89
* 549 5
+ 3389 1
= 3390 17
imp 3391 89
imp 3388 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3384 3397
imp 3398 89
imp 3380 3399
imp 3400 89
imp 3401 2759
imp 3378 3402
all 3403
spec 843 142 3079
spec 3404 394 3405
spec 3374 127 3406
mp 3345 3407 3079
mp 3341 3408 3079
refl 751
law 3410
subst 3321 751 394 3409 3411
refl 2993
law 3413
subst 3320 394 751 3412 3414
subst 3247 3248 3244 3319 3415
imp 2675 780
+ 2326 1
= 3418 3246
imp 3419 89
imp 3329 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3325 3425
imp 3426 89
imp 3417 3427
imp 3428 89
= 1588 3246
imp 3430 89
all 3431
imp 3432 89
* 720 549
= 2719 3434
imp 3435 89
all 3436
imp 3437 89
= 3361 3434
imp 3439 89
imp 3359 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3355 3445
imp 3446 89
imp 3351 3447
imp 3448 89
imp 3449 3430
imp 3438 3450
spec 3404 2993 3405
spec 3451 17 3452
= 2719 3246
imp 3454 89
all 3455
imp 3456 89
= 3265 5
imp 3458 89
all 3459
imp 3460 89
imp 3461 2762
imp 3349 3462
imp 944 3461
imp 3378 3464
all 3465
spec 1158 142 3079
spec 3466 394 3467
spec 3463 2993 3468
mp 3345 3469 3079
* 394 542
= 3471 2993
spec 3455 542 3079
= 1 3246
spec 3267 394 3268
subst 3474 2993 3471 3475 3414
mp 3472 3473 3476
intro 3477
mp 3457 3470 3478
mp 3433 3453 3479
mp 3429 3480 3079
subst 3245 2993 3244 3416 3481
= 1 2326
spec 3312 17 3313
refl 161
law 3485
subst 3483 161 945 3484 3486
subst 3243 161 3244 3482 3487
subst 3242 142 208 3079 3488
mp 3226 3240 3489
mp 3224 3079 3490
intro 3491
gen 3492
mp 3220 3222 3493
intro 3494
dne 3495
mp 3031 3079 3496
= 3007 208
imp 3498 89
all 3499
imp 3005 89
spec 213 2326 3079
= 0 2326
= 0 1
imp 3504 89
imp 259 3505
spec 204 0 3079
spec 3506 2326 3507
= 246 3389
imp 3509 89
all 3510
imp 3511 89
imp 259 3512
imp 3384 3513
spec 266 394 3079
spec 3514 127 3515
= 0 394
imp 3517 89
= 2 542
imp 3519 89
all 3520
imp 3521 89
imp 3505 259
imp 112 3523
spec 225 0 3079
spec 3524 394 3525
spec 112 394 3079
mp 3522 3526 3527
spec 3506 394 3507
= 246 845
imp 3530 89
all 3531
imp 3532 89
imp 1120 259
imp 3533 3534
imp 123 259
imp 255 3536
all 3537
spec 140 51 3079
spec 3538 845 3539
spec 3535 394 3540
spec 117 51 3079
mp 3533 3541 3542
mp 2717 3079 3079
intro 3544
intro 3545
mp 2974 3079 3546
intro 3547
dne 3548
mp 2717 3543 3549
mp 3355 3529 3550
refl 394
law 3552
subst 2969 394 0 3079 3553
mp 3517 3551 3554
intro 3555
refl 0
law 3557
subst 206 0 394 3079 3558
mp 3350 3556 3559
intro 3560
mp 3518 3528 3561
mp 3355 3516 3562
= 0 127
imp 3564 89
= 2 142
imp 3566 89
all 3567
imp 3568 89
spec 3524 127 3525
spec 112 127 3079
mp 3569 3570 3571
subst 206 0 127 3079 3558
mp 1713 3079 3573
intro 3574
mp 3565 3572 3575
mp 389 3563 3576
mp 3011 3508 3577
= 1 3007
refl 2326
law 3580
subst 3579 2326 0 3079 3581
mp 3503 3578 3582
intro 3583
mp 3501 3502 3584
= 5 127
= 236 3227
= 235 3233
= 17 142
imp 3588 3589
= 3227 236
imp 3591 767
all 3592
spec 244 5 3079
spec 3593 127 3594
spec 3590 1 3595
= 70 1620
* 17 3012
= 3598 1
* 3012 17
= 3600 1
= 1 3263
subst 3602 3262 3253 3272 3271
subst 3251 3253 3262 3603 3318
subst 3247 3248 3262 3604 3415
= 3007 0
imp 3606 781
= 246 3012
imp 3608 89
all 3609
imp 3610 89
* 720 542
= 7 3612
imp 3613 89
all 3614
imp 3615 89
+ 3600 1
= 3617 3246
imp 3618 89
imp 3616 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3611 3624
imp 3625 89
imp 3607 3626
imp 3627 89
* 3012 1
= 3629 3246
imp 3630 89
all 3631
imp 3632 89
* 3612 1
= 3634 3434
imp 3635 89
all 3636
imp 3637 89
= 3012 0
imp 3639 206
= 246 3612
imp 3641 89
all 3642
imp 3643 89
* 896 549
= 7 3645
imp 3646 89
all 3647
imp 3648 89
* 3612 5
+ 3650 1
= 3651 3434
imp 3652 89
imp 3649 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3644 3658
imp 3659 89
imp 3640 3660
imp 3661 89
imp 3662 3630
imp 3638 3663
* 3645 1
= 3665 17
imp 3666 89
all 3667
imp 3668 89
= 3612 0
imp 3670 206
= 246 3645
imp 3672 89
all 3673
imp 3674 89
* 903 720
= 7 3676
imp 3677 89
all 3678
imp 3679 89
* 3645 5
+ 3681 1
= 3682 17
imp 3683 89
imp 3680 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3675 3689
imp 3690 89
imp 3671 3691
imp 3692 89
= 3634 5
imp 3693 3694
imp 3669 3695
all 3696
spec 843 3007 3079
spec 3697 2993 3698
spec 3664 5 3699
= 3634 3299
imp 3701 89
all 3702
imp 3703 89
imp 2762 3704
* 896 17
* 3706 1
* 896 5
= 3707 3708
imp 3709 89
all 3710
imp 3711 89
imp 944 3712
all 3713
spec 1758 542 3079
spec 3714 142 3715
spec 3705 394 3716
mp 3345 3717 3079
mp 3633 3700 3718
mp 3628 3719 3079
subst 3601 2993 3262 3605 3720
* 5 3252
= 1 3600
* 3252 5
* 394 549
* 3725 17
= 3726 1
* 142 2126
* 17 549
* 394 3729
= 3730 1
* 5 142
* 3732 542
* 1787 1
* 17 1588
= 3734 3735
* 163 1
* 127 59
= 3737 3738
all 3739
spec 86 5 3079
spec 3740 142 3741
spec 3736 542 3742
* 761 542
* 3030 549
= 3745 3266
spec 3312 5 3313
refl 3744
law 3748
subst 3746 761 3732 3747 3749
= 1 3745
* 3030 1
* 394 70
= 3752 3753
* 3360 1
* 542 59
= 3755 3756
all 3757
spec 86 142 3079
spec 3758 5 3759
spec 3754 542 3760
subst 3751 3744 3728 3761 3749
subst 3731 3744 3733 3750 3762
subst 3731 3733 3722 3743 3763
* 142 3360
* 549 17
* 394 3766
= 3767 1588
spec 3267 5 3268
refl 3765
law 3770
subst 3768 3360 2126 3769 3771
* 3725 1
* 394 3265
= 3773 3774
spec 3758 542 3759
spec 3775 5 3776
subst 3727 3765 3728 3772 3777
subst 3727 3728 3722 3764 3778
= 3600 2552
refl 3017
law 3781
subst 3780 3007 3252 3269 3782
subst 3601 3724 3722 3779 3783
subst 3723 3017 3722 3784 3782
= 3598 70
* 5 3007
refl 3787
law 3788
subst 3786 3007 3252 3269 3789
subst 3599 3722 3017 3785 3790
subst 3599 3017 3262 3721 3791
subst 3597 3007 208 3079 3792
mp 3587 3596 3793
mp 3586 3079 3794
intro 3795
gen 3796
mp 3500 3585 3797
intro 3798
dne 3799
mp 1399 3497 3800
intro 3801
intro 3802
intro 3803
intro 3804
intro 3805
intro 3806
intro 3807
gen 3808
gen 3809
gen 3810
gen 3811
gen 3812
gen 3813
mp 3046 3217 3814
intro 3815
+ 1233 1
= 3817 69
imp 3818 89
all 3819
imp 3820 89
= 3817 5
imp 3822 89
all 3823
imp 3824 89
imp 3825 259
imp 1237 3826
spec 3538 1233 3539
spec 3827 59 3828
= 51 1233
= 51 1
imp 3831 259
spec 125 51 3079
spec 3832 1233 3833
= 1 1233
spec 56 51 3079
refl 1233
law 3837
subst 3835 1233 51 3836 3838
mp 3830 3834 3839
mp 1237 3829 3840
= 3817 163
imp 3842 89
all 3843
imp 3844 89
imp 259 3845
imp 523 3846
* 51 17
+ 3848 1
= 3849 761
imp 3850 89
all 3851
imp 3852 89
imp 123 3853
imp 389 3854
all 3855
= 3849 163
imp 3857 89
all 3858
imp 3859 89
imp 123 3860
imp 523 3861
all 3862
all 3863
spec 172 51 3079
spec 3864 5 3865
spec 3856 51 3866
spec 3847 1 3867
mp 255 3868 3079
mp 259 3869 3079
mp 3821 3841 3870
intro 3871
intro 3872
gen 3873
gen 3874
mp 267 3816 3875
intro 3876
intro 3191
mp 2956 3079 3878
spec 2784 1 3079
mp 295 3880 3079
intro 3881
intro 3882
mp 2957 3879 3883
intro 3884
intro 3885
gen 3886
gen 3887
gen 3888
mp 2964 3877 3889
intro 3890
= 163 17
= 161 1
= 161 1620
= 762 127
imp 3895 89
imp 760 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 389 3901
imp 3902 89
imp 3172 3903
imp 3904 89
= 162 127
imp 3906 89
imp 760 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 389 3912
imp 3913 89
imp 2992 3914
imp 3915 89
= 3418 142
imp 3917 89
imp 3329 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3325 3923
imp 3924 89
imp 3417 3925
imp 3926 89
imp 2675 206
+ 1586 1
= 3929 142
imp 3930 89
imp 3329 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3325 3936
imp 3937 89
imp 3928 3938
imp 3939 89
imp 3940 768
imp 3927 3941
imp 3350 781
* 542 17
+ 3944 1
= 3945 394
imp 3946 89
imp 3359 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3355 3952
imp 3953 89
imp 3943 3954
imp 3955 89
= 3361 394
imp 3957 89
imp 3359 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3355 3963
imp 3964 89
imp 3351 3965
imp 3966 89
imp 3967 119
imp 3956 3968
all 3969
= 787 542
imp 3971 89
imp 786 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 523 3977
imp 3978 89
imp 782 3979
imp 3980 89
= 800 542
imp 3982 89
imp 786 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 523 3988
imp 3989 89
imp 799 3990
imp 3991 89
imp 3992 119
imp 3981 3993
all 3994
all 3995
spec 816 17 3079
spec 3996 127 3997
spec 3970 5 3998
spec 3942 1 3999
mp 3916 4000 3079
+ 268 0
= 4002 17
imp 4003 89
imp 389 4004
imp 4005 89
+ 3030 1
= 4007 142
imp 4008 89
imp 3329 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3325 4014
imp 4015 89
imp 2737 4016
imp 4017 89
imp 3898 4018
imp 3933 3956
all 4020
= 818 394
imp 4022 89
imp 453 4023
imp 4024 89
imp 4025 3981
all 4026
all 4027
spec 826 17 3079
spec 4028 127 4029
spec 4021 1 4030
spec 4019 0 4031
mp 389 3079 3576
+ 761 0
= 4034 1
= 1 761
* 1 142
= 1620 4037
spec 66 127 3079
spec 4038 1 4039
refl 268
law 4041
subst 4036 268 2246 4040 4042
+ 2246 0
add0 2246
law 4045
+ 1 0
= 4034 4047
refl 4002
law 4049
subst 4048 268 2246 4040 4050
subst 4035 4044 2246 4046 4051
subst 4035 2246 268 4043 4052
subst 4035 268 17 3079 4053
mp 4003 4033 4054
intro 4055
mp 4006 4032 4056
mp 3905 4001 4057
refl 163
law 4059
subst 3894 5 1 4058 4060
subst 3893 268 17 3079 4061
mp 3892 3079 4062
intro 4063
* 0 5
* 0 17
= 4066 1
= 4065 1
= 4065 64
refl 127
law 4070
subst 3047 127 0 3079 4071
refl 48
law 4073
subst 4069 0 127 4072 4074
subst 4068 268 17 3079 4075
= 1 4065
spec 49 1 3079
subst 4077 48 0 4078 4074
spec 49 5 3079
subst 4067 0 48 4079 4080
subst 4067 48 17 4076 4081
= 161 2552
subst 4083 127 0 3079 4060
subst 3893 4065 17 4082 4084
mp 3892 3079 4085
intro 4086
mp 2560 4064 4087
intro 4088
dne 4089
mp 3892 3079 4090
intro 4091
gen 4092
mp 271 3079 4093
intro 4094
dne 4095
intro 4096
intro 4097
gen 4098
gen 4099
gen 4100
mp 844 3891 4101
intro 4102
mp 795 3079 3079
intro 4104
intro 4105
mp 797 3079 4106
intro 4107
dne 4108
= 0 17
imp 4110 89
= 2 127
imp 4112 89
all 4113
imp 4114 89
spec 3524 17 3525
spec 112 17 3079
mp 4115 4116 4117
subst 206 0 17 3079 3558
mp 780 3079 4119
intro 4120
mp 4111 4118 4121
mp 523 4109 4122
= 162 394
imp 4124 89
imp 760 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 389 4130
imp 4131 89
imp 2992 4132
mp 4131 3079 3079
intro 4134
intro 4135
mp 4133 3079 4136
intro 4137
dne 4138
mp 389 4139 3576
= 127 17
imp 4141 202
+ 751 5
= 4143 394
imp 4144 89
imp 541 4145
imp 4146 89
+ 3249 17
= 4148 542
imp 4149 89
imp 895 4150
imp 4151 89
= 3418 542
imp 4153 89
imp 3329 4154
imp 4155 89
= 142 127
imp 4157 769
imp 4158 89
imp 4156 4159
imp 4152 4160
= 592 549
imp 4162 89
all 4163
imp 4164 89
+ 2993 127
= 4166 549
imp 4167 89
imp 4165 4168
imp 4169 89
= 394 5
= 127 1
imp 4172 89
imp 4171 4173
imp 4174 89
imp 3365 4175
imp 4170 4176
all 4177
= 695 720
imp 4179 89
all 4180
imp 4181 89
+ 3246 17
= 4183 720
imp 4184 89
imp 4182 4185
imp 4186 89
= 3390 720
imp 4188 89
imp 3388 4189
imp 4190 89
= 542 5
imp 4192 769
imp 4193 89
imp 4191 4194
imp 4187 4195
all 4196
all 4197
= 695 896
imp 4199 89
all 4200
imp 4201 89
* 720 127
+ 4203 17
= 4204 896
imp 4205 89
imp 4202 4206
imp 4207 89
= 7 896
imp 4209 89
all 4210
imp 4211 89
+ 3299 1
= 4213 896
imp 4214 89
imp 4212 4215
imp 4216 89
imp 4217 771
imp 4208 4218
all 4219
all 4220
all 4221
= 752 903
imp 4223 89
imp 750 4224
imp 4225 89
= 762 903
imp 4227 89
imp 760 4228
imp 4229 89
imp 4230 771
imp 4226 4231
all 4232
all 4233
all 4234
all 4235
spec 778 394 3079
spec 4236 142 4237
spec 4222 127 4238
spec 4198 5 4239
spec 4178 17 4240
spec 4161 1 4241
mp 4147 4242 3079
mp 4127 4243 3079
mp 4141 3079 3079
intro 4245
intro 4246
mp 4142 4244 4247
intro 4248
dne 4249
intro 4250
mp 4124 3079 3079
intro 4252
intro 4253
mp 4126 3079 4254
intro 4255
dne 4256
mp 4124 4251 4257
intro 4258
mp 760 3079 3079
intro 4260
intro 4261
mp 4126 3079 4262
intro 4263
dne 4264
mp 760 4259 4265
intro 4266
mp 4127 4267 3079
mp 4141 3079 4268
intro 4269
gen 4270
mp 4129 4140 4271
intro 4272
dne 4273
intro 4274
mp 788 3079 3079
intro 4276
intro 4277
mp 790 3079 4278
intro 4279
dne 4280
mp 788 4275 4281
intro 4282
mp 786 3079 3079
intro 4284
intro 4285
mp 790 3079 4286
intro 4287
dne 4288
mp 786 4283 4289
intro 4290
mp 791 4291 3079
mp 37 3079 4292
intro 4293
gen 4294
mp 793 4123 4295
intro 4296
dne 4297
mp 119 3079 4298
intro 4299
mp 799 3079 3079
intro 4301
intro 4302
mp 810 3079 4303
intro 4304
dne 4305
mp 780 4306 3079
refl 1
law 4308
subst 1205 1 0 4307 4309
mp 782 3079 3079
intro 4311
intro 4312
mp 797 3079 4313
intro 4314
dne 4315
mp 780 4316 3079
subst 768 0 1 4310 4317
mp 119 3079 4318
intro 4319
mp 1760 4300 4320
intro 4321
dne 4322
intro 4323
intro 4324
gen 4325
gen 4326
gen 4327
gen 4328
mp 817 4103 4329
intro 4330
imp 1799 298
imp 298 1799
imp 4333 89
imp 4332 4334
imp 398 1203
imp 298 4336
all 4337
= 59 3292
imp 4339 89
all 4340
imp 4341 89
imp 4342 446
imp 446 4342
imp 4344 89
imp 4343 4345
imp 4346 89
imp 4338 4347
= 59 161
imp 4349 89
all 4350
imp 4351 89
imp 4352 527
imp 527 4352
imp 4354 89
imp 4353 4355
imp 4356 89
imp 1832 4357
all 4358
spec 1844 5 3079
spec 4359 17 4360
spec 4348 1 4361
imp 527 1811
all 4363
imp 3058 4338
spec 2933 17 3079
spec 4365 1 4366
imp 4364 2648
imp 2648 4364
imp 4369 89
imp 4368 4370
imp 3153 89
imp 3053 4372
spec 2942 17 3079
spec 4373 1 4374
mp 1867 4375 3079
mp 4369 3079 3079
intro 4377
intro 4378
mp 4371 4376 4379
intro 4380
dne 4381
mp 2648 4382 3079
mp 4364 4367 4383
mp 1848 4362 4384
mp 4332 3079 3079
intro 4386
intro 4387
mp 4335 4385 4388
intro 4389
dne 4390
= 268 2246
spec 66 17 3079
spec 4392 5 4393
subst 944 69 1069 4394 3079
mp 1799 4391 4395
mp 298 3079 4396
intro 4397
dne 4398
intro 4399
mp 2950 3079 4400
intro 4401
= 17 1620
imp 4403 2787
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
spec 4406 1 3079
subst 4036 268 5 3079 4042
mp 2944 3079 4410
* 761 1
= 4412 751
imp 4413 89
all 4414
imp 4415 89
= 3752 1586
imp 4417 89
all 4418
imp 4419 89
imp 4420 944
imp 2718 4421
imp 3350 89
* 3944 1
= 4424 3360
imp 4425 89
all 4426
imp 4427 89
imp 4428 944
imp 4423 4429
all 4430
spec 1764 127 3079
spec 4431 1 4432
spec 4422 17 4433
spec 3506 127 3507
spec 3535 127 3540
mp 3533 4436 3542
mp 2598 3079 3079
intro 4438
intro 4439
mp 3052 3079 4440
intro 4441
dne 4442
mp 2598 4437 4443
mp 389 4435 4444
mp 3564 4445 4072
intro 4446
mp 2560 4434 4447
= 59 3249
imp 4449 89
all 4450
imp 4451 89
subst 4452 5 268 4410 3079
mp 4416 4448 4453
mp 446 4411 4454
intro 4455
mp 2946 4409 4456
intro 4457
mp 4408 3079 4458
intro 4459
gen 4460
mp 1153 3079 4461
intro 4462
dne 4463
intro 4464
mp 2950 3079 4465
intro 4466
mp 2648 4402 4467
intro 4468
dne 4469
intro 4470
intro 4471
gen 4472
gen 4473
gen 4474
mp 2955 4331 4475
intro 4476
= 51 5
imp 3831 89
imp 1120 4479
spec 204 51 3079
spec 4480 5 4481
mp 1221 3079 3079
intro 4483
intro 4484
mp 1404 3079 4485
intro 4486
dne 4487
mp 1221 4482 4488
refl 5
law 4490
subst 1399 5 51 3079 4491
mp 4478 4489 4492
intro 4493
spec 1812 5 3079
spec 92 5 3079
mp 1427 4495 4496
mp 944 4497 3079
mp 1201 4494 4498
intro 4499
intro 4500
mp 2936 3079 4501
mp 1864 3079 3079
intro 4503
intro 4504
mp 1866 3079 4505
intro 4506
dne 4507
spec 1863 1 4508
mp 446 4509 3079
mp 1204 4510 3079
subst 446 1 17 4511 3079
mp 272 3079 4512
intro 4513
dne 4514
intro 4515
intro 4516
gen 4517
intro 4518
mp 2937 4502 4519
intro 4520
intro 4521
gen 4522
gen 4523
mp 2943 4477 4524
intro 4525
imp 527 1830
spec 4527 1 3079
mp 446 4528 3079
mp 298 4529 3079
intro 4530
intro 4531
gen 4532
intro 4533
gen 4534
gen 4535
mp 2934 4526 4536
intro 4537
* 17 51
spec 53 17 3079
= 59 163
imp 4541 89
all 4542
imp 4543 89
imp 446 1471
imp 298 4545
all 4546
imp 4547 89
imp 1817 4548
imp 4549 89
imp 4550 89
imp 97 4551
imp 4552 89
= 55 127
imp 4554 89
all 4555
imp 4556 89
imp 527 1471
imp 446 4558
all 4559
imp 4560 89
imp 4557 4561
imp 4562 89
imp 4563 89
imp 1817 4564
imp 4565 89
= 59 751
imp 4567 89
all 4568
imp 4569 89
* 142 51
= 59 4571
imp 4572 89
all 4573
imp 4574 89
imp 4570 4575
imp 4352 4576
imp 4566 4577
= 55 142
imp 4579 89
all 4580
imp 4581 89
imp 398 1471
imp 527 4583
all 4584
imp 4585 89
imp 4582 4586
imp 4587 89
imp 4588 89
imp 4557 4589
imp 4590 89
= 59 4539
imp 4592 89
all 4593
imp 4594 89
imp 1795 4595
imp 1799 4596
imp 4591 4597
all 4598
imp 1777 527
imp 398 4600
all 4601
imp 4602 89
imp 1769 4603
imp 4604 89
imp 4605 89
imp 1773 4606
imp 4607 89
imp 1791 1799
imp 1795 4609
imp 4608 4610
all 4611
all 4612
spec 1806 1 3079
spec 1805 5 4614
spec 4613 51 4615
spec 4599 17 4616
spec 4578 1 4617
spec 1828 1 3079
spec 1827 5 4619
mp 1832 4620 3079
mp 4553 4618 4621
= 2552 70
spec 4542 17 3079
= 1 163
spec 4392 1 4393
refl 70
law 4627
subst 4625 70 2552 4626 4628
mp 4623 4624 4629
intro 4630
mp 4544 4622 4631
mp 1836 4632 3079
subst 944 4539 17 4540 4633
intro 4634
mp 1837 3079 4635
= 70 761
imp 4637 89
all 4638
imp 4639 89
imp 2806 4640
spec 279 1 3079
spec 278 17 4642
spec 4641 5 4643
mp 446 4644 3079
intro 4645
mp 1838 4636 4646
intro 4647
intro 4648
gen 4649
gen 4650
gen 4651
mp 1845 4538 4652
intro 4653
= 1620 378
imp 4655 89
all 4656
imp 4657 89
* 127 64
= 4659 69
spec 4656 64 3079
* 142 1069
= 4662 1
* 268 5
* 761 17
= 4665 2552
refl 4664
law 4667
subst 4666 268 17 3079 4668
= 1 4665
* 142 59
= 4412 4671
spec 3279 1 3280
spec 4672 5 4673
subst 4670 4664 4659 4674 4668
subst 4663 4664 69 4669 4675
mp 4660 4661 4676
intro 4677
mp 4658 3079 4678
intro 4679
gen 4680
mp 271 3079 4681
intro 4682
dne 4683
intro 4684
gen 4685
gen 4686
gen 4687
mp 280 4654 4688
intro 4689
spec 97 5 3079
mp 1817 3079 4691
spec 97 1 3079
mp 97 3079 4693
spec 1809 1 3079
spec 1808 51 4695
mp 1203 4696 4530
intro 4697
intro 4698
gen 4699
mp 1820 4694 4700
intro 4701
mp 1823 4692 4702
intro 4703
intro 4704
gen 4705
gen 4706
mp 1829 4690 4707
intro 4708
subst 1154 5 1 3079 4496
intro 4710
gen 4711
gen 4712
mp 1810 4709 4713
intro 4714
= 59 3257
imp 4716 89
all 4717
imp 4718 89
= 59 2086
imp 4720 89
all 4721
imp 4722 89
= 59 3259
imp 4724 89
all 4725
imp 4726 89
= 59 3252
imp 4728 89
all 4729
imp 4730 89
imp 4731 298
imp 4727 4732
all 4733
imp 4734 89
imp 4723 4735
imp 4736 89
imp 4737 89
imp 4719 4738
imp 4739 89
imp 4740 89
all 4741
* 394 720
= 59 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 1538
all 4748
imp 4749 89
imp 298 4750
imp 4751 89
imp 4752 89
imp 4727 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
* 5 127
spec 1749 3732 3079
spec 4758 4759 4760
= 70 3292
imp 4762 89
all 4763
imp 4764 89
= 268 2086
imp 4766 89
all 4767
imp 4768 89
= 268 3257
imp 4770 89
all 4771
imp 4772 89
mp 4737 3079 3079
intro 4774
intro 4775
mp 4739 3079 4776
intro 4777
dne 4778
mp 4734 3079 3079
intro 4780
intro 4781
mp 4736 4779 4782
intro 4783
dne 4784
spec 4733 17 4785
= 1787 1787
spec 4771 394 3079
refl 1787
law 4789
mp 4787 4788 4790
intro 4791
mp 4773 4786 4792
= 945 945
spec 4767 142 3079
refl 945
law 4796
mp 4794 4795 4797
intro 4798
mp 4769 4793 4799
= 268 3294
imp 4801 89
all 4802
imp 4803 89
= 70 3294
imp 4805 89
all 4806
imp 4807 89
imp 1154 2602
imp 1645 4809
all 3163
spec 1158 17 3079
spec 4811 5 4812
spec 4810 3292 4813
= 268 3252
imp 4815 89
all 4816
imp 4817 89
= 268 3259
imp 4819 89
all 4820
imp 4821 89
= 59 3725
imp 4823 89
all 4824
imp 4825 89
imp 4826 446
imp 4747 4827
= 70 3252
imp 4829 89
all 4830
imp 4831 89
all 4828
imp 4833 89
imp 4832 4834
= 70 3259
imp 4836 89
all 4837
imp 4838 89
imp 4835 89
imp 4840 89
imp 4839 4841
mp 4840 3079 3079
intro 4843
intro 4844
mp 4842 3079 4845
intro 4846
dne 4847
mp 4833 3079 3079
intro 4849
intro 4850
mp 4835 4848 4851
intro 4852
dne 4853
spec 4828 17 4854
mp 4822 4855 3079
mp 4818 4856 3079
mp 272 4814 4857
= 59 3471
imp 4859 89
all 4860
imp 4861 89
imp 944 4420
imp 944 4428
all 4864
spec 1758 127 3079
spec 4865 1 4866
spec 4863 142 4867
= 59 720
imp 4869 89
all 4870
imp 4871 89
imp 2968 1777
imp 4872 4873
all 4874
imp 4875 89
imp 3345 4876
= 1588 549
imp 4878 89
all 4879
imp 4880 89
imp 4877 89
imp 4882 89
imp 4881 4883
mp 4882 3079 3079
intro 4885
intro 4886
mp 4884 3079 4887
intro 4888
dne 4889
mp 4875 3079 3079
intro 4891
intro 4892
mp 4877 4890 4893
intro 4894
dne 4895
spec 4874 1 4896
= 4412 3259
imp 4898 89
all 4899
imp 4900 89
spec 4422 542 4433
mp 2560 4902 3079
mp 4839 3079 3079
intro 4904
intro 4905
mp 4842 3079 4906
intro 4907
dne 4908
subst 4747 5 268 4410 4909
mp 4901 4903 4910
mp 2968 4897 4911
= 4412 3252
imp 4913 89
all 4914
imp 4915 89
spec 4422 394 4433
mp 2560 4917 3079
mp 4832 3079 3079
intro 4919
intro 4920
mp 4835 4848 4921
intro 4922
dne 4923
subst 4826 5 268 4410 4924
mp 4916 4918 4925
mp 1777 4912 4926
mp 398 4868 4927
subst 4862 268 5 3079 4928
mp 4808 4858 4929
mp 4804 3079 4930
intro 4931
gen 4932
mp 1153 4800 4933
intro 4934
dne 4935
mp 4765 3079 4936
intro 4937
gen 4938
mp 4742 4761 4939
intro 4940
dne 4941
mp 1799 3079 4942
intro 4943
= 1 929
= 2246 0
subst 1399 5 0 3079 4491
spec 49 17 3079
subst 4946 0 5 4947 4948
refl 1069
law 4950
subst 4945 1069 0 4949 4951
spec 102 1 3079
subst 944 0 1069 4952 4953
mp 1799 3079 4954
intro 4955
mp 1340 4944 4956
intro 4957
dne 4958
intro 4959
intro 4960
intro 4961
gen 4962
gen 4963
gen 4964
gen 4965
gen 4966
mp 1807 4715 4967
intro 4968
spec 270 1 3079
* 163 208
= 4971 235
* 161 208
= 4973 3227
= 161 127
imp 4974 4975
* 2326 208
= 4977 236
= 2326 5
imp 4978 4979
all 4980
spec 244 163 3079
spec 4981 17 4982
spec 4976 1 4983
* 161 1
= 4985 268
* 161 394
= 4987 1
* 751 5
* 3249 17
= 4990 1
subst 4991 161 945 3484 3079
* 5 3292
= 1 4990
* 3292 5
* 3294 17
= 4996 1
* 127 3732
* 142 1787
= 4999 1
* 4759 142
* 945 1
* 17 1620
= 5002 5003
spec 3740 127 3741
spec 5004 142 5005
* 163 142
= 4987 3284
spec 4038 5 4039
refl 5007
law 5010
subst 5008 163 4759 5009 5011
= 1 4987
* 142 70
= 4985 5014
spec 3279 5 3280
spec 5015 142 5016
subst 5013 5007 4998 5017 5011
subst 5000 5007 5001 5012 5018
subst 5000 5001 4993 5006 5019
* 127 761
* 142 3030
= 5022 1620
refl 5021
law 5024
subst 5023 761 3732 3747 5025
* 3294 1
* 142 1588
= 5027 5028
spec 3279 142 3280
spec 5029 5 5030
subst 4997 5021 4998 5026 5031
subst 4997 4998 4993 5020 5032
= 4990 2552
refl 4989
law 5035
subst 5034 751 3292 3314 5036
subst 4991 4995 4993 5033 5037
subst 4994 4989 4993 5038 5036
subst 4988 5001 4993 5006 5012
subst 4988 4993 4989 5039 5040
subst 4988 4989 945 4992 5041
subst 4986 142 208 3079 5042
mp 4972 4984 5043
mp 3892 3079 5044
intro 5045
gen 5046
mp 3220 3222 5047
intro 5048
dne 5049
mp 839 4970 5050
intro 5051
mp 272 3079 5052
intro 5053
gen 5054
mp 1754 3079 5055
intro 5056
dne 5057
intro 5058
intro 5059
gen 5060
gen 5061
gen 5062
mp 1765 4969 5063
intro 5064
* 751 1
= 5066 161
imp 5067 89
all 5068
imp 5069 89
spec 5068 1 3079
= 4989 1
* 127 70
* 142 163
= 5074 1620
refl 5073
law 5076
subst 5075 70 5 3079 5077
* 1 929
= 1 5074
= 5074 1
* 127 2552
* 142 4759
= 5083 1
* 1 378
* 5 751
= 5086 59
spec 4038 17 4039
refl 5085
law 5089
subst 5087 378 929 5088 5090
* 2246 17
* 3732 1
* 5 1620
= 5093 5094
spec 86 1 3079
spec 85 127 5096
spec 5095 17 5097
* 268 17
* 761 127
= 5100 2246
refl 5099
law 5102
subst 5101 268 2246 4040 5103
= 1 5100
spec 4672 17 4673
subst 5105 5099 5082 5106 5103
subst 5084 5099 5092 5104 5107
subst 5084 5092 5085 5098 5108
subst 5084 5085 5079 5091 5109
subst 5075 70 2552 4626 5077
subst 5081 5082 5079 5110 5111
subst 5080 5073 5079 5112 5077
* 929 1
= 4995 1
* 17 2246
= 4998 1
* 2552 127
* 4759 1
* 5 268
= 5119 5120
spec 85 17 5096
spec 5121 127 5122
* 70 127
= 5007 4037
refl 5124
law 5126
subst 5125 70 2552 4626 5127
= 1 5007
all 4672
spec 86 17 3079
spec 5130 1 5131
spec 3739 127 5132
subst 5129 5124 5116 5133 5127
subst 5117 5124 5118 5128 5134
subst 5117 5118 5079 5123 5135
* 17 268
= 5021 268
refl 5137
law 5139
subst 5138 268 2246 4040 5140
* 3292 1
* 127 1620
= 5142 5143
spec 5130 127 5131
spec 5144 1 5145
subst 5115 5137 5116 5141 5146
subst 5115 5116 5079 5136 5147
= 4989 64
refl 1751
law 5150
subst 5149 378 929 5088 5151
subst 5072 5114 5079 5148 5152
subst 5072 5079 5073 5113 5153
subst 5072 5073 163 5078 5154
mp 1752 5071 5155
intro 5156
mp 5070 3079 5157
intro 5158
gen 5159
mp 943 3079 5160
intro 5161
dne 5162
intro 5163
gen 5164
gen 5165
gen 5166
mp 1759 5065 5167
intro 5168
= 4671 17
spec 3129 59 3079
* 394 69
= 5172 1
* 3030 5
= 5174 1
= 5174 64
refl 4412
law 5177
subst 5176 761 127 3079 5178
subst 5175 268 17 3079 5179
= 1 5174
spec 3754 1 3760
subst 5181 4412 4671 5182 5178
subst 5173 4412 17 5180 5183
mp 5170 5171 5184
intro 5185
mp 3131 3079 5186
intro 5187
gen 5188
mp 271 3079 5189
intro 5190
dne 5191
mp 3098 3079 5192
intro 5193
gen 5194
mp 271 3079 5195
intro 5196
dne 5197
intro 5198
intro 5199
gen 5200
gen 5201
gen 5202
mp 1159 5169 5203
intro 5204
= 25 17
imp 5206 89
all 5207
imp 5208 89
= 128 127
imp 5210 89
all 5211
imp 5212 89
imp 398 1538
all 5214
imp 5215 89
imp 298 5216
imp 5217 89
imp 5218 89
imp 527 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5213 5224
= 25 142
imp 5226 89
all 5227
imp 5228 89
imp 5229 1744
all 5230
spec 1747 5 3079
spec 5231 5 5232
spec 5225 1 5233
spec 107 5 3079
mp 5209 5234 5235
gen 5236
gen 5237
mp 1750 5205 5238
intro 5239
= 25 313
imp 5241 89
all 5242
imp 5243 89
imp 5244 1744
all 5245
all 5246
imp 1747 5247
all 5248
= 25 0
imp 5250 89
all 5251
imp 5252 89
imp 5253 1744
all 5254
all 5255
ind 1747
imp 446 1482
all 5258
imp 5259 89
imp 92 5260
imp 5261 89
imp 5262 89
imp 298 5263
imp 5264 89
spec 1742 1 3079
imp 446 446
imp 298 5267
all 5268
imp 5269 89
imp 1427 5270
imp 5271 89
imp 5272 89
imp 944 5273
imp 5274 89
spec 1480 5 3079
mp 5253 5276 3079
subst 1399 5 0 5277 4491
spec 1490 1 3079
subst 5275 0 5 5278 5279
mp 5265 5266 5280
intro 5281
intro 5282
gen 5283
gen 5284
mp 5256 5257 5285
imp 780 1205
= 1503 17
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 453 5292
imp 5293 89
imp 523 5294
imp 5295 89
imp 5287 5296
imp 5297 89
imp 5298 89
all 5299
spec 1536 1 3079
spec 1535 5 5301
imp 1735 89
all 5303
imp 5304 89
imp 1671 89
all 5306
= 25 394
imp 5308 89
all 5309
imp 5310 89
imp 5311 1744
= 25 542
imp 5313 89
all 5314
imp 5315 89
imp 5316 1744
all 5317
spec 5318 1 3079
spec 5312 17 5319
= 7 591
imp 5321 89
all 5322
imp 5323 89
spec 282 1 3079
spec 281 127 5325
= 128 591
imp 5327 89
all 5328
imp 5329 89
imp 665 201
imp 1097 5331
= 695 17
imp 5333 89
all 5334
imp 5335 89
= 695 5
imp 5337 89
all 5338
imp 5339 89
imp 123 5340
imp 5336 5341
all 5342
spec 140 208 3079
spec 5343 17 5344
spec 5332 313 5345
mp 5295 3079 3079
intro 5347
intro 5348
mp 5297 3079 5349
intro 5350
dne 5351
mp 523 5352 4122
mp 453 3079 3079
intro 5354
intro 5355
mp 5293 5353 5356
intro 5357
dne 5358
mp 453 5346 5359
mp 5330 5360 3079
mp 5324 5326 5361
mp 393 5320 5362
imp 1777 1655
all 5364
imp 5365 89
imp 527 5366
imp 5367 89
imp 5368 89
imp 398 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
spec 5372 1 3079
= 17 127
imp 2675 5376
+ 1588 127
= 5378 142
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 750 5383
imp 5384 89
imp 3325 5385
imp 5386 89
imp 5377 5387
imp 5388 89
imp 1777 298
imp 527 5390
all 5391
imp 5392 89
imp 398 5393
imp 5394 89
imp 5395 89
imp 446 5396
imp 5397 89
imp 5398 5371
imp 5389 5399
= 5 142
imp 3350 5401
+ 2719 17
= 5403 394
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 713 5408
imp 5409 89
imp 3355 5410
imp 5411 89
imp 5402 5412
imp 5413 89
imp 2968 298
imp 446 5415
all 5416
imp 5417 89
imp 1777 5418
imp 5419 89
imp 5420 89
imp 298 5421
imp 5422 89
imp 2968 5390
all 5424
imp 5425 89
imp 398 5426
imp 5427 89
imp 5428 89
imp 1777 5429
imp 5430 89
imp 5423 5431
imp 5414 5432
all 5433
imp 3379 1714
+ 3265 17
= 5436 127
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 2199 5441
imp 5442 89
imp 3384 5443
imp 5444 89
imp 5435 5445
imp 5446 89
imp 4872 298
imp 446 5448
all 5449
imp 5450 89
imp 2968 5451
imp 5452 89
imp 5453 89
imp 298 5454
imp 5455 89
imp 4872 1547
all 5457
imp 5458 89
imp 446 5459
imp 5460 89
imp 5461 89
imp 2968 5462
imp 5463 89
imp 5456 5464
imp 5447 5465
all 5466
all 5467
spec 1740 127 3079
spec 5468 17 5469
spec 5434 5 5470
spec 5400 1 5471
mp 1727 5472 3079
mp 1671 5473 3079
mp 1735 5375 5474
intro 5475
mp 5374 3079 5476
intro 5477
gen 5478
mp 5307 5363 5479
intro 5480
dne 5481
mp 5305 3079 5482
intro 5483
gen 5484
mp 5300 5302 5485
intro 5486
dne 5487
mp 1744 3079 5488
intro 5489
subst 5275 0 5 4947 5279
mp 5265 5266 5491
intro 5492
mp 1744 3079 5493
intro 5494
mp 1340 5490 5495
intro 5496
dne 5497
intro 5498
gen 5499
gen 5500
intro 5501
gen 5502
mp 5249 5286 5503
mp 1748 5240 5504
intro 5505
imp 398 5390
all 5507
imp 5508 89
imp 398 5509
imp 5510 89
imp 5511 89
imp 527 5512
imp 5513 89
imp 5514 5371
imp 1777 1538
all 5516
imp 5517 89
imp 298 5518
imp 5519 89
imp 5520 89
imp 398 5521
imp 5522 89
imp 446 5390
all 5524
imp 5525 89
imp 398 5526
imp 5527 89
imp 5528 89
imp 298 5529
imp 5530 89
imp 5523 5531
all 5532
spec 1558 17 3079
spec 5533 127 5534
spec 5515 1 5535
+ 142 1588
= 1597 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
+ 142 3360
+ 394 2719
= 5545 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5398 5514
imp 5553 5554
+ 394 3389
+ 127 3265
= 5556 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 398 5415
all 5565
imp 5566 89
imp 1777 5567
imp 5568 89
imp 5569 89
imp 527 5570
imp 5571 89
imp 5572 5423
imp 5564 5573
all 5574
+ 142 3299
* 720 1
+ 127 5577
= 5576 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 527 5448
all 5586
imp 5587 89
imp 2968 5588
imp 5589 89
imp 5590 89
imp 446 5591
imp 5592 89
imp 5593 5456
imp 5585 5594
all 5595
all 5596
spec 1676 127 3079
spec 5597 5 5598
spec 5575 17 5599
spec 5555 1 5600
imp 2675 1501
+ 1588 5
= 5603 142
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 760 5608
imp 5609 89
imp 3325 5610
imp 5611 89
imp 5602 5612
imp 5613 89
+ 17 3360
= 5615 5546
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5614 5622
imp 781 3047
= 1521 394
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 409 5629
imp 5630 89
imp 255 5631
imp 5632 89
imp 5624 5633
imp 5634 89
+ 542 268
= 1574 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5635 5643
all 5644
spec 1711 17 3079
spec 5645 127 5646
spec 5623 5 5647
mp 1727 5648 3079
mp 5544 5601 5649
mp 1671 5650 3079
mp 1663 5536 5651
intro 5652
intro 5653
gen 5654
gen 5655
gen 5656
gen 5657
mp 1741 5506 5658
intro 5659
imp 811 89
all 5661
imp 4025 89
all 5663
imp 5664 89
imp 255 5665
imp 5666 89
imp 1678 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
spec 1686 17 3079
spec 5672 5 5673
+ 394 1620
= 1619 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
spec 5680 1 3079
+ 5 70
* 17 0
+ 127 5685
= 5684 5686
spec 1703 0 3079
= 1574 1
+ 163 17
= 5690 1
* 127 0
+ 142 5692
= 1 5693
= 5693 1
+ 127 0
add0 127
law 5697
= 5693 143
mul0 17
law 5700
refl 5686
law 5702
subst 5699 5685 0 5701 5703
subst 5695 5696 127 5698 5704
subst 5694 5686 127 5705 5703
imp 780 3586
+ 268 17
= 5708 142
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 2029 5713
imp 5714 89
imp 523 5715
imp 5716 89
imp 5707 5717
imp 5718 89
imp 4133 89
imp 1713 3047
+ 1620 5
= 5722 394
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 786 5727
imp 5728 89
imp 389 5729
imp 5730 89
imp 5721 5731
imp 5732 89
imp 5733 801
imp 5720 5734
= 4007 542
imp 5736 89
imp 3329 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 3325 5742
imp 5743 89
imp 2737 5744
imp 5745 89
imp 2675 3104
= 5603 542
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 760 5752
imp 5753 89
imp 3325 5754
imp 5755 89
imp 5747 5756
imp 5757 89
imp 5758 763
imp 5746 5759
all 5760
= 787 549
imp 5762 89
imp 786 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 523 5768
imp 5769 89
imp 782 5770
imp 5771 89
imp 780 2969
= 1503 549
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 453 5778
imp 5779 89
imp 523 5780
imp 5781 89
imp 5773 5782
imp 5783 89
= 818 542
imp 5784 5785
imp 5772 5786
all 5787
all 5788
spec 1699 127 3079
spec 5789 17 5790
spec 5761 1 5791
spec 5735 5 5792
mp 811 5793 3079
mp 5719 5794 3079
subst 5691 127 5686 5706 5795
+ 2552 5
= 1 5690
= 5690 42
refl 1521
law 5800
subst 5799 70 2552 4626 5801
subst 5798 1521 5797 5802 5801
+ 5 2552
= 25 42
spec 15 5 3079
spec 5805 2552 5806
= 1574 25
refl 5684
law 5809
subst 5808 70 2552 4626 5810
subst 5689 5804 5797 5807 5811
subst 5689 5797 1521 5803 5812
subst 5689 1521 5686 5796 5813
mp 5687 5688 5814
intro 5815
mp 1705 5683 5816
intro 5817
mp 5682 3079 5818
intro 5819
gen 5820
mp 5662 5674 5821
intro 5822
dne 5823
intro 5824
gen 5825
gen 5826
gen 5827
mp 1712 5660 5828
intro 5829
imp 5733 791
imp 2991 5831
imp 389 5832
imp 5758 766
imp 5746 5834
imp 3325 5835
all 5836
imp 5785 89
imp 453 5838
imp 5839 89
imp 5784 5840
imp 5772 5841
imp 523 5842
all 5843
all 5844
spec 1693 127 3079
spec 5845 17 5846
spec 5837 5 5847
spec 5833 1 5848
mp 523 5849 4122
mp 798 5850 3079
mp 1514 5851 3079
mp 819 3079 3079
intro 5853
intro 5854
mp 821 5852 5855
intro 5856
dne 5857
mp 819 3079 5858
intro 5859
= 475 1
mp 1502 3079 3079
intro 5862
intro 5863
mp 1513 3079 5864
intro 5865
dne 5866
mp 780 5867 3079
spec 3 1 3079
= 475 13
= 378 1
= 378 2552
refl 69
law 5873
subst 5872 17 0 3079 5874
subst 5871 4065 0 4080 5875
refl 818
law 5877
subst 5870 69 0 5876 5878
subst 5861 2 1 5869 5879
subst 5861 1 127 5868 5880
mp 819 3079 5881
intro 5882
mp 1760 5860 5883
intro 5884
dne 5885
intro 5886
intro 5887
gen 5888
gen 5889
gen 5890
gen 5891
mp 1700 5830 5892
intro 5893
mp 523 4109 3079
= 475 142
imp 5896 89
imp 1097 5897
imp 5898 89
= 1716 394
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 1097 5904
imp 5905 89
imp 750 5901
imp 5907 89
imp 1714 89
imp 4172 5909
= 3929 542
imp 5911 89
imp 3329 5912
imp 5913 89
imp 3235 769
imp 5915 89
imp 5914 5916
imp 4152 5917
spec 4178 1 4240
spec 5918 17 5919
mp 4147 5920 3079
mp 5908 5921 3079
mp 1714 3079 3079
intro 5923
intro 5924
mp 5910 5922 5925
intro 5926
dne 5927
subst 3334 5 17 5928 3079
intro 5929
mp 750 3079 3079
mp 5900 5931 3079
intro 5932
mp 5908 5930 5933
mp 756 3079 5934
intro 5935
gen 5936
mp 5902 3079 5937
intro 5938
dne 5939
intro 5940
mp 5903 3079 3079
intro 5942
intro 5943
mp 5905 3079 5944
intro 5945
dne 5946
mp 5903 5941 5947
intro 5948
mp 1097 3079 3079
intro 5950
intro 5951
mp 5905 3079 5952
intro 5953
dne 5954
mp 1097 5949 5955
intro 5956
imp 1713 5401
imp 389 5906
imp 5959 89
imp 5958 5960
mp 5959 3079 3079
intro 5962
intro 5963
mp 5961 3079 5964
intro 5965
dne 5966
mp 389 5967 3079
mp 5906 5957 5968
intro 5969
mp 788 5970 4281
intro 5971
mp 786 5972 4289
intro 5973
mp 791 5974 3079
mp 5899 3079 5975
intro 5976
gen 5977
mp 793 5895 5978
intro 5979
dne 5980
intro 5981
intro 5982
intro 5983
gen 5984
gen 5985
gen 5986
gen 5987
mp 1694 5894 5988
intro 5989
= 394 208
imp 5991 89
all 5992
spec 367 142 3079
= 246 313
imp 5995 89
all 5996
imp 5997 89
= 246 591
imp 5999 89
all 6000
imp 6001 89
= 592 5
imp 6003 89
all 6004
imp 6005 89
imp 6006 259
imp 6002 6007
spec 3538 183 3539
spec 6008 142 6009
imp 112 250
spec 190 0 3079
spec 6011 17 6012
mp 4115 6013 4117
mp 5998 6010 6014
intro 5931
intro 6016
mp 755 3079 6017
intro 6018
dne 6019
mp 750 6015 6020
mp 3325 5994 6021
= 142 17
imp 767 89
imp 6023 6024
imp 6025 89
= 592 6
imp 6027 89
all 6028
imp 6029 89
* 208 142
+ 6031 127
= 6032 542
imp 6033 89
imp 6030 6034
imp 6035 89
* 208 17
+ 6037 5
= 6038 542
imp 6039 89
imp 188 6040
imp 6041 89
= 128 394
imp 6043 89
all 6044
imp 6045 89
= 2518 127
imp 6047 89
all 6048
imp 6049 89
= 2669 5
imp 6051 89
all 6052
imp 6053 89
= 8 542
imp 6055 89
all 6056
imp 6057 89
= 394 1
imp 6058 6059
imp 6054 6060
spec 229 142 3079
spec 6061 17 6062
= 695 183
imp 6064 89
all 6065
imp 6066 89
* 6 127
+ 6068 17
= 6069 549
+ 58 142
= 6071 549
imp 6072 393
imp 6070 6073
imp 6067 6074
= 592 313
imp 6076 89
all 6077
imp 6078 89
* 183 5
+ 6080 127
= 6081 720
* 183 1
+ 6083 394
= 6084 720
imp 6085 219
imp 6082 6086
imp 6079 6087
all 6088
+ 593 1
= 6090 591
imp 6091 89
all 6092
imp 6093 89
* 313 5
+ 6095 142
= 6096 896
= 617 896
imp 6098 219
imp 6097 6099
imp 6094 6100
all 6101
all 6102
= 599 903
= 602 903
imp 6105 219
imp 6104 6106
imp 597 6107
all 6108
all 6109
all 6110
= 599 949
= 602 949
imp 6113 219
imp 6112 6114
imp 597 6115
all 6116
all 6117
all 6118
all 6119
spec 611 542 3079
spec 6120 1 6121
spec 6111 5 6122
spec 6103 127 6123
spec 6089 17 6124
spec 6075 142 6125
mp 188 6126 3079
mp 6039 6127 3079
mp 6033 6128 3079
mp 6050 6063 6129
= 6090 183
imp 6131 89
all 6132
imp 6133 89
+ 1912 142
= 6135 549
+ 58 17
= 6137 549
imp 6138 6058
imp 6136 6139
imp 6134 6140
+ 2078 1
= 6142 313
imp 6143 89
all 6144
imp 6145 89
+ 6080 394
= 6147 720
+ 6083 127
= 6149 720
imp 6150 219
imp 6148 6151
imp 6146 6152
all 6153
+ 2470 1
= 6155 591
imp 6156 89
all 6157
imp 6158 89
+ 6095 542
= 6160 896
imp 6161 6099
imp 6159 6162
all 6163
all 6164
spec 6111 127 6122
spec 6165 5 6166
spec 6154 142 6167
spec 6141 17 6168
mp 6030 6169 3079
mp 6033 6170 3079
mp 6039 6171 3079
mp 6046 6130 6172
mp 6023 3079 6173
+ 6031 5
= 6032 6175
+ 1 142
= 6177 42
imp 6178 6023
+ 1 394
= 6180 13
imp 6181 4171
all 6182
spec 46 127 3079
spec 6183 5 6184
spec 6179 6031 6185
= 6135 1
= 549 1
= 6069 6137
refl 142
law 6190
subst 3104 142 17 6173 6191
refl 6038
law 6193
subst 6189 17 142 6192 6194
= 1 6069
subst 6196 6038 542 3079 6194
subst 6188 6038 6175 6195 6197
subst 6187 542 6175 6198 3079
mp 6176 6186 6199
mp 767 6174 6200
intro 6201
intro 6202
mp 6039 3079 3079
intro 6204
intro 6205
mp 6041 3079 6206
intro 6207
dne 6208
mp 6039 6203 6209
intro 6210
mp 188 3079 3079
intro 6212
intro 6213
mp 6041 3079 6214
intro 6215
dne 6216
mp 188 6211 6217
intro 6218
+ 2246 17
= 6220 549
imp 6221 89
imp 5340 6222
imp 6223 89
subst 6224 394 208 3079 3079
mp 6042 6219 6225
intro 6226
mp 6033 3079 3079
intro 6228
intro 6229
mp 6035 3079 6230
intro 6231
dne 6232
mp 6033 6227 6233
intro 6234
mp 6030 3079 3079
intro 6236
intro 6237
mp 6035 3079 6238
intro 6239
dne 6240
mp 6030 6235 6241
intro 6242
= 6090 5
imp 6244 89
all 6245
imp 6246 89
+ 3284 142
= 6248 549
imp 6249 89
imp 6247 6250
imp 6251 89
subst 6252 394 208 3079 3079
mp 6036 6243 6253
mp 6026 3079 6254
intro 6255
gen 6256
mp 5993 6022 6257
intro 6258
dne 6259
intro 6260
intro 6261
gen 6262
gen 6263
gen 6264
gen 6265
gen 6266
gen 6267
mp 779 5990 6268
intro 6269
* 593 17
+ 6271 142
s 6272
+ 6273 1
= 6274 6272
imp 6275 89
all 6276
imp 6277 89
spec 196 599 3079
+ 2219 127
+ 6280 1
= 6281 6272
imp 6282 89
all 6283
imp 6284 89
= 6274 6280
imp 6286 89
all 6287
imp 6288 89
* 2078 127
+ 6290 394
s 6291
+ 6292 1
* 2078 17
+ 6294 142
= 6293 6295
imp 6296 89
all 6297
imp 6298 89
+ 6295 1
= 6300 5
imp 6301 89
all 6302
imp 6303 89
= 6293 5
imp 6305 89
all 6306
imp 6307 89
imp 6304 6308
imp 6299 6309
* 2470 142
+ 6311 542
s 6312
+ 6313 1
= 6314 17
imp 6315 89
all 6316
imp 6317 89
= 6314 5
imp 6319 89
all 6320
imp 6321 89
imp 123 6322
imp 6318 6323
all 6324
s 599
spec 140 6326 3079
spec 6325 602 6327
spec 6310 599 6328
+ 6271 593
+ 6330 1
= 6331 6280
imp 6332 89
all 6333
imp 6334 89
= 6274 6330
imp 6336 89
all 6337
imp 6338 89
+ 6290 2078
= 6293 6340
imp 6341 89
all 6342
imp 6343 89
+ 6340 1
= 6345 5
imp 6346 89
all 6347
imp 6348 89
imp 6349 6308
imp 6344 6350
+ 598 591
spec 6325 6352 6327
spec 6351 602 6353
+ 6271 591
+ 6355 1
= 6356 6330
imp 6357 89
all 6358
imp 6359 89
= 6274 6355
imp 6361 89
all 6362
imp 6363 89
+ 6290 593
= 6293 6365
imp 6366 89
all 6367
imp 6368 89
+ 6365 1
= 6370 5
imp 6371 89
all 6372
imp 6373 89
imp 6374 6308
imp 6369 6375
+ 598 313
spec 6325 6377 6327
spec 6376 6352 6378
= 6326 6377
= 6273 1
imp 6381 6308
spec 125 6326 3079
spec 6382 6377 6383
= 1 6355
addS 598 127
law 6386
refl 6377
law 6388
subst 6385 6377 6326 6387 6389
mp 6380 6384 6390
mp 6364 6379 6391
+ 6271 1
= 6393 6271
imp 6394 89
all 6395
imp 6396 89
+ 6290 1
= 6398 6290
imp 6399 89
all 6400
imp 6401 89
+ 6290 5
= 6370 6403
imp 6404 89
all 6405
imp 6406 89
imp 6247 6407
imp 6402 6408
+ 6311 1
= 6410 6311
imp 6411 89
all 6412
imp 6413 89
+ 6311 17
+ 6415 1
+ 6311 5
= 6416 6417
imp 6418 89
all 6419
imp 6420 89
imp 123 6421
imp 6414 6422
all 6423
s 720
* 6425 394
+ 6426 1
= 6427 127
imp 6428 89
all 6429
imp 6430 89
+ 6426 17
+ 6432 1
= 6433 150
imp 6434 89
all 6435
imp 6436 89
imp 123 6437
imp 6431 6438
all 6439
all 6440
spec 159 598 3079
spec 6441 598 6442
spec 6424 313 6443
spec 6409 591 6444
spec 107 598 3079
mp 6397 6445 6446
mp 597 6447 3079
mp 6360 6392 6448
mp 6339 6354 6449
+ 2219 1
= 6451 6280
imp 6452 89
all 6453
imp 6454 89
= 6331 2219
imp 6456 89
all 6457
imp 6458 89
= 6345 6294
imp 6460 89
all 6461
imp 6462 89
+ 6294 1
= 6464 5
imp 6465 89
all 6466
imp 6467 89
imp 6468 6349
imp 6463 6469
+ 6311 2470
+ 6471 1
= 6472 17
imp 6473 89
all 6474
imp 6475 89
= 6472 5
imp 6477 89
all 6478
imp 6479 89
imp 123 6480
imp 6476 6481
all 6482
spec 140 6352 3079
spec 6483 601 6484
spec 6470 602 6485
* 593 183
+ 6487 1
= 6488 2219
imp 6489 89
all 6490
imp 6491 89
= 6331 6487
imp 6493 89
all 6494
imp 6495 89
* 2078 313
= 6345 6497
imp 6498 89
all 6499
imp 6500 89
+ 6497 1
= 6502 5
imp 6503 89
all 6504
imp 6505 89
imp 6506 6349
imp 6501 6507
* 591 6
spec 6483 6509 6484
spec 6508 601 6510
= 6352 6509
= 6330 1
imp 6513 6349
spec 125 6352 3079
spec 6514 6509 6515
= 1 6487
mulS 591 5
law 6518
refl 6509
law 6520
subst 6517 6509 6352 6519 6521
mp 6512 6516 6522
mp 6496 6511 6523
= 6090 593
imp 6525 89
all 6526
imp 6527 89
= 6142 2078
imp 6529 89
all 6530
imp 6531 89
= 6502 2372
imp 6533 89
all 6534
imp 6535 89
imp 5340 6536
imp 6532 6537
= 6155 2470
imp 6539 89
all 6540
imp 6541 89
* 2470 17
+ 6543 1
= 6544 2471
imp 6545 89
all 6546
imp 6547 89
imp 123 6548
imp 6542 6549
all 6550
+ 6425 1
= 6552 127
imp 6553 89
all 6554
imp 6555 89
* 6425 17
+ 6557 1
= 6558 163
imp 6559 89
all 6560
imp 6561 89
imp 123 6562
imp 6556 6563
all 6564
all 6565
spec 172 591 3079
spec 6566 591 6567
spec 6551 6 6568
spec 6538 1 6569
spec 107 591 3079
mp 6528 6570 6571
mp 201 6572 3079
mp 6492 6524 6573
mp 6459 6486 6574
= 602 602
spec 6453 17 3079
refl 602
law 6578
mp 6576 6577 6579
intro 6580
mp 6455 6575 6581
mp 6335 6450 6582
mp 6289 6329 6583
= 602 599
= 6280 1
imp 6586 6304
spec 125 602 3079
spec 6587 599 6588
= 1 6272
refl 599
law 6591
subst 6590 599 394 3079 6592
subst 6586 394 599 6593 3079
mp 6585 6589 6594
mp 6285 6584 6595
mp 6278 6279 6596
intro 6597
imp 219 89
spec 589 1 3079
spec 588 5 6600
mp 6599 6601 3079
mp 201 6598 6602
intro 6603
dne 6604
intro 6605
intro 6606
intro 6607
gen 6608
gen 6609
gen 6610
gen 6611
gen 6612
gen 6613
mp 612 6270 6614
intro 6615
spec 225 1 3079
spec 224 5 6617
imp 302 294
spec 221 5 3079
spec 6619 1 6620
mp 215 6621 3079
mp 219 6618 6622
imp 768 136
spec 125 5 3079
spec 6624 1 6625
subst 1205 1 5 3079 4309
mp 119 6626 6627
mp 123 3079 6628
intro 6629
mp 1321 6623 6630
intro 6631
gen 6632
gen 6633
mp 590 6616 6634
intro 6635
= 818 142
imp 6637 89
imp 453 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 259 6646
spec 1499 5 3079
spec 6647 1 6648
spec 3524 1 3525
spec 112 1 3079
mp 112 6650 6651
subst 206 0 1 3079 3558
mp 206 3079 6653
intro 6654
mp 3505 6652 6655
mp 259 6649 6656
imp 5662 89
imp 766 89
all 6659
imp 6660 89
imp 389 6661
imp 6662 89
imp 3172 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
spec 6666 5 3079
imp 791 2991
imp 766 5746
all 6671
imp 5840 5772
all 6673
all 6674
spec 826 127 3079
spec 6675 17 6676
spec 6672 5 6677
spec 6670 1 6678
mp 822 6679 3079
mp 798 6669 6680
intro 6681
mp 6668 3079 6682
intro 6683
gen 6684
mp 1493 3079 6685
intro 6686
dne 6687
mp 6658 3079 6688
intro 6689
gen 6690
mp 1496 6657 6691
intro 6692
dne 6693
mp 1685 3079 6694
intro 6695
imp 206 2638
* 5 0
+ 6698 1
= 6699 17
imp 6700 89
imp 409 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 259 6706
imp 6707 89
imp 6697 6708
imp 6709 89
spec 1683 0 3079
intro 3558
mp 6697 3079 6712
spec 3506 1 3507
mp 259 6714 3079
subst 1205 1 0 3079 4309
mp 3504 6715 6716
intro 6717
dne 6718
intro 6719
mp 6707 6713 6720
intro 6721
mp 6710 6711 6722
intro 6723
mp 1685 3079 6724
intro 6725
mp 207 6696 6726
intro 6727
dne 6728
gen 6729
gen 6730
mp 1687 6636 6731
intro 6732
spec 3506 17 3507
= 246 183
imp 6735 89
all 6736
imp 6737 89
imp 201 259
imp 6738 6739
spec 3538 208 3539
spec 6740 17 6741
spec 6011 1 6012
mp 112 6743 6651
mp 250 6742 6744
mp 821 3079 5356
intro 6746
dne 6747
mp 453 6745 6748
mp 523 6734 6749
refl 17
law 6751
subst 1501 17 0 3079 6752
mp 4110 6750 6753
intro 6754
dne 6755
intro 6756
mp 782 3079 6757
spec 792 1 3079
mp 822 6759 3079
intro 6760
intro 6761
mp 795 6758 6762
intro 6763
intro 6764
gen 6765
gen 6766
gen 6767
gen 6768
mp 827 6733 6769
intro 6770
+ 127 69
+ 0 70
= 6772 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
spec 1584 1 3079
spec 1583 5 6781
+ 142 69
= 6783 6773
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
+ 142 70
= 6772 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
+ 142 163
+ 394 268
= 6799 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
+ 394 163
+ 17 268
= 6808 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
= 6799 6809
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6816 6823
imp 6807 6824
+ 394 761
= 6826 1630
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
= 6826 1621
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 1628 6840
imp 6833 6841
all 6842
spec 1617 1 3079
spec 1616 5 6844
spec 6843 17 6845
spec 6825 0 6846
+ 127 70
= 6783 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
= 1574 6800
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6816 6862
spec 1640 1 3079
spec 1639 17 6864
spec 6863 5 6865
= 70 394
imp 6867 89
all 6868
imp 6869 89
+ 394 3360
+ 17 2719
= 6871 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 6816
imp 6870 6880
= 268 542
imp 6882 89
all 6883
imp 6884 89
+ 127 3389
+ 17 3265
= 6886 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 1628
imp 6885 6895
all 6896
spec 1650 1 3079
spec 1649 127 6898
spec 6897 17 6899
spec 6881 5 6900
mp 1660 3079 3079
intro 6902
intro 6903
mp 1662 3079 6904
intro 6905
dne 6906
mp 527 3079 3079
intro 6908
intro 6909
mp 1659 6907 6910
intro 6911
dne 6912
mp 527 6901 6913
mp 1596 6914 3079
mp 6855 6866 6915
mp 6798 6847 6916
spec 1653 1 3079
spec 1652 17 6918
mp 446 3079 3079
intro 6920
intro 6921
mp 1662 3079 6922
intro 6923
dne 6924
mp 446 6919 6925
mp 6790 6917 6926
mp 6780 6782 6927
mp 298 3079 6928
mp 527 3079 6913
imp 1777 446
imp 398 6931
all 6932
imp 6933 89
imp 6870 6934
imp 6935 89
imp 6936 89
imp 2806 6937
mp 6936 3079 3079
intro 6939
intro 6940
mp 6938 3079 6941
intro 6942
dne 6943
mp 6933 3079 3079
intro 6945
intro 6946
mp 6935 6944 6947
intro 6948
dne 6949
spec 6932 1 6950
+ 394 69
= 6952 6773
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
spec 1583 127 6781
= 6952 6791
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
+ 542 163
= 6968 6800
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
= 6968 6809
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6816 6982
imp 6975 6983
+ 549 761
= 6985 1630
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
= 6985 1621
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 1628 6999
imp 6992 7000
all 7001
spec 1616 127 6844
spec 7002 17 7003
spec 6984 0 7004
+ 394 70
= 6783 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
spec 6863 127 6865
= 70 542
imp 7015 89
all 7016
imp 7017 89
= 5556 6887
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 6816
imp 7018 7026
= 268 549
imp 7028 89
all 7029
imp 7030 89
+ 127 3299
+ 17 5577
= 7032 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 1628
imp 7031 7041
all 7042
spec 1649 142 6898
spec 7043 17 7044
spec 7027 127 7045
mp 398 7046 3079
+ 142 2719
= 6871 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
+ 542 3389
= 7056 6887
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
+ 17 3389
+ 542 3265
= 7064 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7063 7072
+ 17 3299
= 7074 5578
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7040 7081
all 7082
spec 1640 142 3079
spec 7083 127 7084
spec 7073 17 7085
mp 7055 7086 3079
mp 5553 7047 7087
mp 7013 7014 7088
mp 6967 7005 7089
mp 446 6919 3079
mp 6790 7090 7091
mp 6959 6960 7092
mp 527 6951 7093
mp 398 7094 3079
intro 7095
intro 7096
gen 7097
mp 1665 6930 7098
intro 7099
mp 1668 6929 7100
intro 7101
intro 7102
intro 7103
gen 7104
gen 7105
gen 7106
gen 7107
mp 1677 6771 7108
intro 7109
+ 0 1620
= 1619 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
+ 17 5692
= 7119 1575
imp 7120 89
all 7121
imp 7122 89
spec 7116 0 3079
+ 5 5685
= 7125 6773
spec 7121 1 3079
= 7119 1
= 163 1
+ 0 163
= 1 7130
= 7130 1
+ 0 2552
spec 3 2552 3079
= 7130 2
refl 6773
law 7136
subst 7135 70 2552 4626 7137
subst 7132 7133 2552 7134 7138
subst 7131 6773 2552 7139 7137
subst 7129 2552 6773 7140 4626
subst 4625 70 5 3079 4628
subst 768 70 6773 7141 7142
+ 5 0
add0 5
law 7145
= 7119 25
refl 7125
law 7148
subst 7147 5685 0 5701 7149
subst 7128 7144 5 7146 7150
subst 7128 5 6773 7143 7151
mp 7126 7127 7152
intro 7153
mp 7123 7124 7154
intro 7155
mp 7118 3079 7156
intro 7157
gen 7158
mp 943 3079 7159
intro 7160
dne 7161
intro 7162
gen 7163
gen 7164
mp 1654 7110 7165
intro 7166
+ 127 2719
= 5545 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
+ 142 3265
= 5556 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
+ 542 3299
+ 394 5577
= 7184 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
* 549 378
+ 394 7193
= 7194 7176
imp 7195 89
all 7196
imp 7197 89
spec 7190 69 3079
* 542 69
+ 142 7200
* 542 70
+ 127 7202
= 7201 7203
spec 7196 70 3079
= 7194 1
* 3944 5
+ 142 7207
* 549 127
* 7209 17
+ 394 7210
= 7211 1
+ 394 3944
= 7213 1
= 5545 1
+ 127 4424
* 7209 5
+ 142 7217
= 7218 1
* 17 542
* 1 7220
+ 7221 127
* 549 163
+ 142 7223
= 1 7224
= 7224 1
+ 127 7221
= 143 6177
spec 15 127 3079
spec 7228 7221 7229
= 7224 143
= 7223 1
* 542 2552
* 549 4759
= 7234 1
* 1 3944
* 5 7209
= 7237 59
spec 3267 17 3268
refl 7236
law 7240
subst 7238 3944 7220 7239 7241
* 1 542
* 7243 17
* 2047 1
* 5 3265
= 7245 7246
spec 85 542 5096
spec 7247 17 7248
* 2719 17
* 3389 127
= 7251 2246
spec 3267 1 3268
refl 7250
law 7254
subst 7252 2719 7243 7253 7255
= 1 7251
* 3389 1
* 549 59
= 7258 7259
spec 3303 1 3304
spec 7260 17 7261
subst 7257 7250 7233 7262 7255
subst 7235 7250 7244 7256 7263
subst 7235 7244 7236 7249 7264
subst 7235 7236 7221 7242 7265
= 7223 3265
refl 7202
law 7268
subst 7267 70 2552 4626 7269
subst 7232 7233 7221 7266 7270
refl 7203
law 7272
subst 7231 7202 7221 7271 7273
subst 7226 7227 7222 7230 7274
subst 7225 7203 7222 7275 7273
= 7218 143
= 7217 1
* 7220 1
* 127 549
* 7280 5
= 7281 1
* 17 7243
* 127 2047
= 7284 1
* 2552 542
spec 5121 542 5122
* 70 542
* 163 549
= 7289 3266
refl 7288
law 7291
subst 7290 70 2552 4626 7292
= 1 7289
spec 3739 542 5132
subst 7294 7288 7283 7295 7292
subst 7285 7288 7286 7293 7296
subst 7285 7286 7221 7287 7297
* 17 2719
* 127 3389
= 7300 268
refl 7299
law 7302
subst 7301 2719 7243 7253 7303
* 7280 1
* 127 3265
= 7305 7306
spec 5130 542 5131
spec 7307 1 7308
subst 7282 7299 7283 7304 7309
subst 7282 7283 7221 7298 7310
= 7217 64
refl 4424
law 7313
subst 7312 3944 7220 7239 7314
subst 7278 7279 7221 7311 7315
refl 7216
law 7317
subst 7277 4424 7221 7316 7318
subst 7219 7227 7222 7230 7319
subst 7219 7222 7203 7276 7320
+ 142 64
= 5545 7322
= 1 7209
refl 3944
law 7325
subst 7324 3944 394 3079 7326
refl 1589
law 7328
subst 7323 394 3944 7327 7329
subst 7215 7216 7203 7321 7330
subst 7214 1589 7203 7331 3079
+ 394 2552
= 7211 7333
refl 7208
law 7335
subst 7334 3944 394 3079 7336
subst 7212 1587 7203 7332 7337
* 5 7220
+ 7339 142
= 1 7211
+ 142 7339
= 2518 6180
spec 15 142 3079
spec 7343 7339 7344
= 7211 2518
= 7210 1
* 7220 5
* 7280 17
= 7349 1
* 17 2126
* 127 3729
= 7352 1
* 1069 542
= 5114 5137
spec 3740 17 3741
spec 7355 542 7356
* 69 542
* 378 549
= 7359 3266
refl 7358
law 7361
subst 7360 69 1069 4394 7362
= 1 7359
= 1751 5073
spec 5130 5 5131
spec 7365 542 7366
subst 7364 7358 7351 7367 7362
subst 7353 7358 7354 7363 7368
subst 7353 7354 7339 7357 7369
* 17 3360
* 127 3766
= 7372 268
refl 7371
law 7374
subst 7373 3360 2126 3769 7375
spec 7307 5 7308
subst 7350 7371 7351 7376 7377
subst 7350 7351 7339 7370 7378
= 7210 2552
refl 7207
law 7381
subst 7380 3944 7220 7239 7382
subst 7347 7348 7339 7379 7383
subst 7346 7207 7339 7384 7336
subst 7212 7342 7340 7345 7385
subst 7341 7208 7340 7386 7336
= 7194 2518
= 7193 1
* 542 1069
* 549 929
= 7391 1
* 5 3944
* 17 7209
= 7394 70
refl 7393
law 7396
subst 7395 3944 7220 7239 7397
* 2126 17
* 3729 1
* 17 3265
= 7400 7401
spec 3740 542 3741
spec 7402 17 7403
* 3360 17
* 3766 127
= 7406 2246
refl 7405
law 7408
subst 7407 3360 2126 3769 7409
= 1 7406
* 3766 1
* 549 70
= 7412 7413
spec 3303 5 3304
spec 7414 17 7415
subst 7411 7405 7390 7416 7409
subst 7392 7405 7399 7410 7417
subst 7392 7399 7393 7404 7418
subst 7392 7393 7339 7398 7419
= 7193 3265
refl 7200
law 7422
subst 7421 69 1069 4394 7423
subst 7389 7390 7339 7420 7424
refl 7201
law 7426
subst 7388 7200 7339 7425 7427
subst 7206 7342 7340 7345 7428
subst 7206 7340 7208 7387 7429
subst 7206 7208 7203 7338 7430
mp 7204 7205 7431
intro 7432
mp 7198 7199 7433
intro 7434
mp 7192 3079 7435
intro 7436
gen 7437
mp 1592 3079 7438
intro 7439
dne 7440
mp 7183 3079 7441
intro 7442
gen 7443
mp 1595 3079 7444
intro 7445
dne 7446
mp 7175 3079 7447
intro 7448
gen 7449
mp 1644 3079 7450
intro 7451
dne 7452
intro 7453
intro 7454
gen 7455
gen 7456
gen 7457
gen 7458
mp 1651 7167 7459
intro 7460
spec 5551 1 3079
= 1621 1619
spec 5539 5 3079
+ 142 3030
= 1 7465
refl 1619
law 7467
subst 7466 1619 1621 3079 7468
mp 7463 7464 7469
intro 7470
mp 5541 7462 7471
intro 7472
mp 5553 3079 7473
intro 7474
gen 7475
mp 1624 3079 7476
intro 7477
dne 7478
mp 5544 3079 7479
intro 7480
gen 7481
mp 1627 3079 7482
intro 7483
dne 7484
intro 7485
gen 7486
gen 7487
gen 7488
mp 1641 7461 7489
intro 7490
= 6871 7168
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
= 7056 7176
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
+ 549 3299
= 7506 7185
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
+ 720 3708
* 896 1
+ 542 7515
= 7514 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
* 720 148
+ 549 7524
= 7525 7185
imp 7526 89
all 7527
imp 7528 89
spec 7521 150 3079
* 549 150
+ 542 7531
* 549 25
+ 142 7533
= 7532 7534
spec 7527 25 3079
= 7525 1
+ 542 7209
+ 7538 3389
* 720 142
+ 549 7540
* 720 17
+ 7541 7542
= 7543 1
+ 394 3766
+ 7545 3389
+ 542 4203
+ 7547 7542
= 7548 1
+ 5556 3766
+ 542 7542
+ 7551 4203
= 7552 1
+ 7176 3766
+ 394 3299
+ 7555 4203
= 7556 1
+ 3729 142
+ 3266 7558
* 720 150
+ 394 7560
= 1 7561
= 7561 1
+ 3266 3729
+ 142 7564
* 127 720
+ 2200 7566
+ 394 7567
= 7568 1
+ 142 3729
+ 3266 7570
+ 394 7566
+ 2200 7572
+ 2200 1
= 7573 7574
spec 7343 3729 7344
refl 7571
law 7577
subst 7575 7570 7558 7576 7578
+ 394 7574
+ 2200 2518
= 7580 7581
+ 542 8
+ 5 2669
= 7583 7584
all 7585
spec 34 142 3079
spec 7586 3266 7587
spec 7582 3729 7588
subst 7569 7571 7559 7579 7589
= 7561 2518
= 7560 1
* 549 42
+ 5 127
* 720 7594
= 7595 1
+ 3265 3766
+ 3299 4203
= 7598 1
+ 3266 3766
+ 2200 4203
= 7601 7574
* 1 720
= 5577 7603
spec 66 549 3079
spec 7604 17 7605
refl 7600
law 7607
subst 7602 3766 3729 7606 7608
+ 1 4203
= 7598 7610
spec 7604 1 7605
refl 7597
law 7613
subst 7611 3265 3266 7612 7614
subst 7599 7600 7564 7609 7615
* 720 8
+ 3299 5577
= 7617 7618
* 896 8
+ 3708 7515
= 7620 7621
all 7622
spec 74 549 3079
spec 7623 1 7624
spec 7619 17 7625
subst 7596 7597 7564 7616 7626
= 7560 5577
+ 1 127
= 128 7629
spec 15 17 3079
spec 7630 1 7631
refl 7533
law 7633
subst 7628 25 42 7632 7634
subst 7592 7593 7564 7627 7635
refl 7534
law 7637
subst 7591 7533 7564 7636 7638
subst 7563 7565 7559 7590 7639
subst 7562 7534 7559 7640 7638
+ 3266 142
+ 7642 3729
+ 2200 394
+ 7644 7566
= 7645 1
+ 7644 1
= 7647 7581
* 17 896
+ 7649 5
+ 7650 1
+ 7649 8
= 7651 7652
all 7653
spec 23 3266 3079
spec 7654 142 7655
spec 7648 3729 7656
subst 7646 7571 7559 7579 7657
+ 7642 3766
+ 7644 4203
= 7660 7647
refl 7659
law 7662
subst 7661 3766 3729 7606 7663
= 7556 7610
= 7555 1
+ 142 3266
spec 7343 3266 7344
= 7555 2518
refl 7176
law 7670
subst 7669 3265 3266 7612 7671
subst 7666 7667 7642 7668 7672
refl 7554
law 7674
subst 7665 7176 7642 7673 7675
subst 7557 7659 7643 7664 7676
subst 7557 7643 7559 7658 7677
subst 7557 7559 7534 7641 7678
= 7552 7610
refl 7550
law 7681
subst 7680 5556 7176 3079 7682
subst 7553 7554 7534 7679 7683
+ 3729 394
+ 2047 7685
= 1 7552
+ 2047 394
+ 7688 3729
* 17 720
+ 7690 542
+ 7691 7566
= 7692 1
+ 394 3729
+ 2047 7694
+ 542 7566
+ 7690 7696
+ 7690 1
= 7697 7698
+ 1 542
= 2669 7700
spec 15 394 3079
spec 7701 3729 7702
refl 7695
law 7704
subst 7699 7694 7685 7703 7705
+ 7691 1
+ 7690 2669
= 7707 7708
* 127 896
+ 7710 5
+ 7711 1
+ 7710 8
= 7712 7713
all 7714
spec 23 2047 3079
spec 7715 394 7716
spec 7709 3729 7717
subst 7693 7695 7686 7706 7718
+ 7688 3766
+ 7691 4203
= 7721 7707
refl 7720
law 7723
subst 7722 3766 3729 7606 7724
= 7551 1
+ 394 2047
spec 7701 2047 7702
= 7551 2669
spec 7604 5 7605
refl 5556
law 7731
subst 7729 3389 2047 7730 7732
subst 7726 7727 7688 7728 7733
subst 7680 5556 7688 7734 7682
subst 7553 7720 7689 7725 7735
subst 7553 7689 7686 7719 7736
subst 7687 7550 7686 7737 7682
+ 7685 2047
+ 7566 542
+ 7740 7690
= 7741 1
+ 3729 7688
+ 7566 7698
+ 7566 1
+ 7690 7745
= 7744 7746
* 142 896
+ 7748 8
+ 7748 1
+ 5 7750
= 7749 7751
all 7752
spec 34 3729 3079
spec 7753 2047 7754
spec 7747 394 7755
+ 3729 7727
+ 542 7690
+ 7566 7758
= 7759 7745
refl 7757
law 7761
subst 7760 7727 7688 7728 7762
+ 7740 1
+ 7566 2669
= 7764 7765
+ 7748 5
+ 7767 1
= 7768 7749
all 7769
spec 23 3729 3079
spec 7770 394 7771
spec 7766 2047 7772
subst 7742 7757 7743 7763 7773
subst 7742 7743 7686 7756 7774
+ 7685 3389
+ 7740 7542
= 7777 7764
refl 7776
law 7779
subst 7778 3389 2047 7730 7780
+ 1 7542
= 7548 7782
= 7547 1
= 7547 2669
refl 7545
law 7786
subst 7785 3766 3729 7606 7787
subst 7784 7694 7685 7703 7788
refl 7546
law 7790
subst 7783 7545 7685 7789 7791
subst 7549 7776 7739 7781 7792
subst 7549 7739 7686 7775 7793
subst 7549 7686 7550 7738 7794
subst 7549 7550 7534 7684 7795
= 7543 7782
refl 7539
law 7798
subst 7797 7538 7545 3079 7799
subst 7544 7546 7534 7796 7800
+ 7280 542
+ 2047 7802
= 1 7543
+ 7802 2047
* 142 720
+ 7806 549
+ 7807 7690
= 7808 1
+ 2047 542
+ 7280 7810
+ 7806 7698
+ 7806 1
+ 7690 7813
= 7812 7814
* 394 896
+ 7816 8
+ 7816 1
+ 5 7818
= 7817 7819
all 7820
spec 34 7280 3079
spec 7821 2047 7822
spec 7815 542 7823
+ 542 2047
+ 7280 7825
+ 549 7690
+ 7806 7827
= 7828 7813
+ 549 1
+ 1 549
= 7830 7831
spec 15 542 3079
spec 7832 2047 7833
refl 7826
law 7835
subst 7829 7825 7810 7834 7836
+ 7807 1
+ 7806 7830
= 7838 7839
+ 7816 5
+ 7841 1
= 7842 7817
all 7843
spec 23 7280 3079
spec 7844 542 7845
spec 7840 2047 7846
subst 7809 7826 7811 7837 7847
subst 7809 7811 7803 7824 7848
+ 7802 3389
+ 7807 7542
= 7851 7838
refl 7850
law 7853
subst 7852 3389 2047 7730 7854
= 7541 1
+ 542 7280
spec 7832 7280 7833
= 7541 7830
spec 7604 127 7605
refl 7538
law 7861
subst 7859 7209 7280 7860 7862
subst 7856 7857 7802 7858 7863
subst 7797 7538 7802 7864 7799
subst 7544 7850 7805 7855 7865
subst 7544 7805 7803 7849 7866
subst 7804 7539 7803 7867 7799
+ 2047 7280
+ 542 7869
+ 7690 7806
+ 549 7871
= 7872 1
+ 2047 7857
+ 549 7806
+ 7690 7875
= 7876 7698
refl 7874
law 7878
subst 7877 7857 7802 7858 7879
+ 549 7698
+ 7690 7830
= 7881 7882
+ 720 8
+ 720 1
+ 5 7885
= 7884 7886
all 7887
spec 34 542 3079
spec 7888 2047 7889
spec 7883 7280 7890
subst 7873 7874 7803 7880 7891
= 7525 7830
= 7524 1
* 549 7594
+ 17 142
* 720 7896
= 7897 1
+ 3389 7209
+ 7542 7540
= 7900 1
+ 2047 7209
+ 7690 7540
= 7903 7698
refl 7902
law 7905
subst 7904 7209 7280 7860 7906
+ 1 7540
= 7900 7908
refl 7899
law 7910
subst 7909 3389 2047 7730 7911
subst 7901 7902 7869 7907 7912
* 720 25
+ 7542 5577
= 7914 7915
spec 7623 5 7624
spec 7916 127 7917
subst 7898 7899 7869 7913 7918
= 7524 5577
spec 7228 5 7229
refl 7531
law 7922
subst 7920 150 7594 7921 7923
subst 7894 7895 7869 7919 7924
refl 7532
law 7926
subst 7893 7531 7869 7925 7927
subst 7537 7870 7803 7892 7928
subst 7537 7803 7539 7868 7929
subst 7537 7539 7534 7801 7930
mp 7535 7536 7931
intro 7932
mp 7529 7530 7933
intro 7934
mp 7523 3079 7935
intro 7936
gen 7937
mp 7179 3079 7938
intro 7939
dne 7940
mp 7513 3079 7941
intro 7942
gen 7943
mp 7182 3079 7944
intro 7945
dne 7946
mp 7505 3079 7947
intro 7948
gen 7949
mp 1592 3079 7950
intro 7951
dne 7952
mp 7498 3079 7953
intro 7954
gen 7955
mp 1595 3079 7956
intro 7957
dne 7958
intro 7959
intro 7960
gen 7961
gen 7962
gen 7963
gen 7964
mp 1618 7491 7965
intro 7966
+ 127 161
= 1620 7968
imp 7969 89
all 7970
imp 7971 89
= 1620 161
imp 7973 89
all 7974
imp 7975 89
+ 142 5
= 1588 7977
imp 7978 89
all 7979
imp 7980 89
= 1588 142
imp 7982 89
all 7983
imp 7984 89
imp 7981 7985
imp 2461 7986
= 2719 18
imp 7988 89
all 7989
imp 7990 89
imp 7991 3137
imp 2762 7992
all 7993
spec 1572 127 3079
spec 7994 17 7995
spec 7987 163 7996
= 163 163
spec 7974 5 3079
mp 7998 7999 4060
intro 8000
mp 7976 7997 8001
= 268 1574
spec 7970 1 3079
= 761 1
= 1 7968
refl 1574
law 8007
subst 8006 1574 1575 3079 8008
+ 0 761
= 1 8010
= 8010 1
+ 0 2246
spec 3 2246 3079
= 8010 2
refl 1575
law 8016
subst 8015 268 2246 4040 8017
subst 8012 8013 2246 8014 8018
subst 8011 1575 2246 8019 8017
subst 8005 2246 1575 8020 4040
subst 8005 1575 1574 8009 8021
mp 8003 8004 8022
intro 8023
mp 7972 8002 8024
mp 1645 3079 8025
intro 8026
gen 8027
mp 1578 3079 8028
intro 8029
dne 8030
mp 272 3079 8031
intro 8032
gen 8033
mp 1581 3079 8034
intro 8035
dne 8036
intro 8037
gen 8038
gen 8039
mp 1585 7967 8040
intro 8041
+ 5 17
= 268 8043
imp 8044 89
all 8045
imp 8046 89
= 1620 18
imp 8048 89
all 8049
imp 8050 89
imp 8051 2602
imp 3098 8052
= 1588 18
imp 8054 89
all 8055
imp 8056 89
imp 8057 2461
imp 2564 8058
all 8059
spec 1567 17 3079
spec 8060 1 8061
spec 8053 5 8062
mp 1154 8063 3079
spec 5805 1 5806
subst 2602 8 13 8065 3079
mp 8047 8064 8066
intro 8067
intro 8068
gen 8069
gen 8070
gen 8071
mp 1573 8042 8072
intro 8073
+ 127 17
= 1620 8075
imp 8076 89
all 8077
+ 142 127
+ 8079 1
= 8080 142
imp 8081 89
all 8082
imp 8083 89
spec 102 142 3079
subst 2762 0 17 6753 8085
intro 8086
= 128 0
imp 8088 89
all 8089
imp 8090 89
spec 1480 17 3079
+ 127 142
+ 8093 1
+ 0 142
= 8094 8095
imp 8096 89
all 8097
imp 8098 89
+ 7977 1
+ 0 5
= 8100 8101
imp 8102 89
all 8103
imp 8104 89
= 143 0
imp 8106 89
all 8107
imp 8108 89
imp 8105 8109
+ 505 1
= 8111 18
imp 8112 89
all 8113
imp 8114 89
= 2518 17
imp 8116 89
all 8117
imp 8118 89
imp 8115 8119
all 8120
spec 181 17 3079
spec 8121 0 8122
spec 8110 127 8123
= 8080 8095
imp 8125 89
all 8126
imp 8127 89
= 8094 8079
imp 8129 89
all 8130
imp 8131 89
+ 142 394
+ 8133 1
+ 394 142
= 8134 8135
imp 8136 89
all 8137
imp 8138 89
+ 8135 1
= 8140 5
imp 8141 89
all 8142
imp 8143 89
= 8134 5
imp 8145 89
all 8146
imp 8147 89
imp 8144 8148
imp 8139 8149
+ 0 127
+ 394 542
+ 8152 1
= 8153 17
imp 8154 89
all 8155
imp 8156 89
= 8153 5
imp 8158 89
all 8159
imp 8160 89
imp 123 8161
imp 8157 8162
all 8163
+ 17 127
spec 140 8165 3079
spec 8164 8075 8166
spec 8150 8151 8167
= 8165 8075
= 8093 1
imp 8170 8148
spec 125 8165 3079
spec 8171 8075 8172
= 1 8079
spec 7228 17 7229
refl 8075
law 8176
subst 8174 8075 8165 8175 8177
mp 8169 8173 8178
mp 8132 8168 8179
= 143 8095
imp 8181 89
all 8182
imp 8183 89
= 8140 394
imp 8185 89
all 8186
imp 8187 89
= 2518 5
imp 8189 89
all 8190
imp 8191 89
imp 8192 8144
imp 8188 8193
+ 542 394
+ 8195 1
= 8196 17
imp 8197 89
all 8198
imp 8199 89
= 8196 5
imp 8201 89
all 8202
imp 8203 89
imp 123 8204
imp 8200 8205
all 8206
spec 140 8075 3079
spec 8207 127 8208
spec 8194 8151 8209
mp 8084 8210 3079
= 127 8151
= 142 1
imp 8213 8192
spec 125 127 3079
spec 8214 8151 8215
= 1 8095
spec 3 127 3079
refl 8151
law 8219
subst 8217 8151 127 8218 8220
mp 8212 8216 8221
mp 8184 8211 8222
mp 8128 8180 8223
mp 8099 8124 8224
mp 8091 8092 8225
mp 780 8087 8226
intro 8227
all 3931
imp 8229 89
= 8080 1586
imp 8231 89
all 8232
imp 8233 89
= 8140 3944
imp 8235 89
all 8236
imp 8237 89
= 3945 5
imp 8239 89
all 8240
imp 8241 89
imp 8242 8144
imp 8238 8243
spec 8207 1620 8208
spec 8244 127 8245
= 8075 1620
= 8079 1
imp 8248 8144
spec 125 8075 3079
spec 8249 1620 8250
= 1 1586
refl 1620
law 8253
subst 8252 1620 8075 3079 8254
mp 8247 8251 8255
mp 8234 8246 8256
all 4009
imp 8258 89
= 3929 3030
imp 8260 89
all 8261
imp 8262 89
= 3945 3223
imp 8264 89
all 8265
imp 8266 89
+ 3223 1
= 8268 5
imp 8269 89
all 8270
imp 8271 89
imp 8272 8242
imp 8267 8273
+ 7209 1
= 8275 17
imp 8276 89
all 8277
imp 8278 89
= 8275 5
imp 8280 89
all 8281
imp 8282 89
imp 123 8283
imp 8279 8284
all 8285
spec 140 1620 3079
spec 8286 761 8287
spec 8274 127 8288
= 2518 394
imp 8290 89
all 8291
imp 8292 89
= 2669 542
imp 8294 89
all 8295
imp 8296 89
= 3945 3360
imp 8298 89
all 8299
imp 8300 89
imp 123 8301
imp 8297 8302
= 7830 549
imp 8304 89
all 8305
imp 8306 89
+ 3766 1
= 8308 3389
imp 8309 89
all 8310
imp 8311 89
imp 123 8312
imp 8307 8313
all 8314
= 7885 127
imp 8316 89
all 8317
imp 8318 89
+ 7542 1
= 8320 163
imp 8321 89
all 8322
imp 8323 89
imp 123 8324
imp 8319 8325
all 8326
all 8327
spec 172 142 3079
spec 8328 142 8329
spec 8315 1 8330
spec 8303 5 8331
spec 107 142 3079
mp 8293 8332 8333
mp 219 8334 6622
mp 8263 8289 8335
= 761 127
= 3030 1
imp 8338 8272
spec 125 761 3079
spec 8339 127 8340
mp 8337 8341 3079
mp 8259 8336 8342
mp 8230 8257 8343
mp 8084 8228 8344
mp 3131 3079 8345
intro 8346
= 2719 142
imp 8348 89
all 8349
imp 8350 89
spec 8349 1 3079
= 5537 8079
+ 1 3360
= 8354 6177
= 3360 142
imp 8355 8356
+ 1 3766
= 8358 13
= 3766 5
imp 8359 8360
all 8361
spec 46 1588 3079
spec 8362 127 8363
spec 8357 142 8364
= 6871 1
+ 3030 1588
+ 3223 3360
= 8368 1
* 394 25
* 542 150
= 8371 1
= 8371 2719
refl 8370
law 8374
subst 8373 25 5 3079 8375
subst 8372 1586 8079 3079 8376
= 1 8371
* 542 128
+ 3223 2719
= 8379 8380
* 549 8
+ 3389 3265
= 8382 8383
all 8384
spec 74 394 3079
spec 8385 17 8386
spec 8381 1 8387
subst 8378 8370 8367 8388 8375
subst 8369 8370 8079 8377 8389
= 6871 8354
= 1 3223
refl 3030
law 8393
subst 8392 3030 142 3079 8394
refl 5537
law 8396
subst 8391 142 3030 8395 8397
subst 8366 8367 8079 8390 8398
mp 8353 8365 8399
mp 3128 8352 8400
intro 8401
mp 8351 3079 8402
intro 8403
gen 8404
mp 122 3079 8405
intro 8406
dne 8407
mp 3131 3079 8408
intro 8409
mp 215 8347 8410
intro 8411
dne 8412
mp 3131 3079 8413
intro 8414
gen 8415
mp 8078 3079 8416
intro 8417
dne 8418
mp 3098 3079 8419
intro 8420
gen 8421
mp 271 3079 8422
intro 8423
dne 8424
intro 8425
intro 8426
gen 8427
gen 8428
gen 8429
mp 1568 8074 8430
intro 8431
mp 1543 3079 3079
intro 8433
intro 8434
mp 1545 3079 8435
intro 8436
dne 8437
mp 298 3079 3079
intro 8439
intro 8440
mp 1542 8438 8441
intro 8442
dne 8443
mp 298 3079 8444
mp 1545 3079 6922
intro 8446
dne 8447
mp 446 3079 8448
imp 527 446
imp 398 8450
all 8451
imp 8452 89
imp 2786 8453
imp 8454 89
imp 8455 89
imp 2806 8456
mp 8455 3079 3079
intro 8458
intro 8459
mp 8457 3079 8460
intro 8461
dne 8462
mp 8452 3079 3079
intro 8464
intro 8465
mp 8454 8463 8466
intro 8467
dne 8468
spec 8451 1 8469
mp 527 8470 3079
mp 446 8471 3079
intro 8472
intro 8473
gen 8474
mp 1549 8449 8475
intro 8476
mp 1552 8445 8477
intro 8478
intro 8479
gen 8480
gen 8481
gen 8482
mp 1559 8432 8483
intro 8484
+ 17 51
+ 8486 1
+ 5 51
= 8487 8488
imp 8489 89
all 8490
imp 8491 89
= 8100 18
imp 8493 89
all 8494
imp 8495 89
imp 8496 2503
all 8497
spec 181 5 3079
spec 8498 1 8499
spec 179 51 8500
= 184 8488
imp 8502 89
all 8503
imp 8504 89
= 8487 183
imp 8506 89
all 8507
imp 8508 89
+ 127 51
+ 8510 1
= 8511 313
imp 8512 89
all 8513
imp 8514 89
= 8511 5
imp 8516 89
all 8517
imp 8518 89
imp 5340 8519
imp 8515 8520
+ 1 51
+ 142 51
+ 8523 1
= 8524 17
imp 8525 89
all 8526
imp 8527 89
= 8524 5
imp 8529 89
all 8530
imp 8531 89
imp 123 8532
imp 8528 8533
all 8534
spec 140 8488 3079
spec 8535 6 8536
spec 8521 8522 8537
= 8488 6
= 8486 1
imp 8540 8519
spec 125 8488 3079
spec 8541 6 8542
+ 51 5
= 1 183
= 183 1
spec 5805 51 5806
= 1 8486
s 7144
+ 17 0
s 8550
= 8551 208
refl 8549
law 8553
subst 8552 7144 5 7146 8554
addS 5 0
law 8556
subst 8540 8549 6 8555 8557
refl 8488
law 8559
subst 8548 8488 6 8558 8560
subst 8546 8488 8544 8547 8561
refl 6
law 8563
subst 8545 6 8544 8562 8564
subst 8540 8544 6 8565 8547
mp 8539 8543 8566
mp 8509 8538 8567
= 7 8488
imp 8569 89
all 8570
imp 8571 89
imp 201 5340
imp 6067 8573
= 592 17
imp 8575 89
all 8576
imp 8577 89
imp 123 6006
imp 8578 8579
all 8580
spec 140 6 3079
spec 8581 208 8582
spec 8574 8522 8583
mp 188 8584 3079
= 208 8522
= 6 1
imp 8587 201
spec 125 208 3079
spec 8588 8522 8589
= 1 8488
spec 15 1 3079
spec 14 51 8592
refl 8522
law 8594
subst 8591 8522 246 8593 8595
= 8488 1
s 4047
= 8549 208
add0 1
law 8600
refl 8598
law 8602
subst 8599 4047 1 8601 8603
addS 1 0
law 8605
subst 8597 8598 208 8604 8606
subst 8591 8522 208 8607 8595
subst 8587 8522 246 8593 8608
subst 8587 246 8522 8596 8609
mp 8586 8590 8610
mp 8572 8585 8611
mp 8505 8568 8612
mp 8492 8501 8613
intro 8614
gen 8615
gen 8616
mp 283 8485 8617
intro 8618
imp 1514 89
all 8620
imp 8621 89
imp 5733 89
all 8623
imp 8624 89
spec 8623 1 3079
imp 791 5733
imp 766 5758
all 8628
imp 5840 5784
all 8630
all 8631
spec 1518 127 3079
spec 8632 17 8633
spec 8629 5 8634
spec 8627 1 8635
mp 822 8636 3079
mp 1514 8626 8637
intro 8638
mp 8625 3079 8639
intro 8640
gen 8641
mp 1493 3079 8642
intro 8643
dne 8644
mp 8622 3079 8645
intro 8646
gen 8647
mp 1496 6657 8648
intro 8649
dne 8650
mp 1535 3079 8651
intro 8652
= 5 5
imp 206 8654
+ 59 17
= 8656 17
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 201 8661
imp 8662 89
imp 259 8663
imp 8664 89
imp 8655 8665
imp 8666 89
spec 1533 5 3079
intro 4491
mp 8655 3079 8669
mp 8664 8670 6720
intro 8671
mp 8667 8668 8672
intro 8673
mp 1535 3079 8674
intro 8675
mp 207 8653 8676
intro 8677
dne 8678
gen 8679
gen 8680
mp 1537 8619 8681
intro 8682
mp 1502 3079 6757
mp 453 3079 6748
spec 1505 5 3079
mp 821 3079 5855
intro 8687
dne 8688
mp 819 8686 8689
intro 8690
mp 1507 8685 8691
intro 8692
intro 8693
mp 1511 8684 8694
intro 8695
intro 8696
gen 8697
gen 8698
gen 8699
gen 8700
mp 1519 8683 8701
intro 8702
spec 367 1 3079
mp 259 8704 3079
imp 807 89
all 8706
imp 8707 89
imp 5665 89
all 8709
imp 8710 89
subst 1399 5 208 3079 4491
= 7 183
imp 8713 89
all 8714
imp 8715 89
+ 6083 5
= 8717 142
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8716 8722
imp 8723 89
imp 8724 89
all 8725
spec 330 1 3079
spec 329 17 8727
+ 6095 1
= 8729 394
imp 8730 89
imp 5324 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
= 7 593
imp 8740 89
all 8741
imp 8742 89
+ 598 1
= 8744 542
imp 8745 89
imp 8743 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
spec 8752 1 3079
imp 616 8719
imp 8756 89
spec 8734 5 3079
mp 616 3079 3079
mp 8718 8759 3079
intro 8760
mp 8757 8758 8761
intro 8762
mp 8736 8755 8763
intro 8764
mp 8754 3079 8765
intro 8766
gen 8767
mp 8720 3079 8768
intro 8769
dne 8770
intro 8771
mp 8721 3079 3079
intro 8773
intro 8774
mp 8723 3079 8775
intro 8776
dne 8777
mp 8721 8772 8778
intro 8779
mp 8716 3079 3079
intro 8781
intro 8782
mp 8723 3079 8783
intro 8784
dne 8785
mp 8716 8780 8786
intro 8787
mp 8724 8788 3079
mp 8739 3079 8789
intro 8790
gen 8791
mp 8726 8728 8792
intro 8793
dne 8794
subst 8711 208 5 8712 8795
mp 8708 3079 8796
intro 8797
gen 8798
mp 211 8705 8799
intro 8800
dne 8801
intro 8802
gen 8803
gen 8804
mp 1500 8703 8805
intro 8806
= 319 183
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 317 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 329 8817
all 8818
= 8717 0
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8716 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
ind 329
+ 58 0
= 8831 0
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 250 8836
imp 8837 89
spec 8827 0 3079
spec 250 1 3079
mp 250 3079 8840
* 208 0
+ 8842 0
= 8843 0
spec 8833 0 3079
* 6 0
+ 8846 0
= 8847 1
mul0 208
law 8849
add0 8842
law 8851
subst 8848 8842 0 8850 8852
mp 8844 8845 8853
intro 8854
mp 8835 8841 8855
intro 8856
mp 8838 8839 8857
intro 8858
mp 8829 8830 8859
+ 601 5
= 8861 313
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 5324 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
mp 323 3079 3079
intro 8872
intro 8873
mp 325 3079 8874
intro 8875
dne 8876
* 593 1
+ 8878 5
= 8879 591
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8743 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
= 6 313
imp 8890 89
+ 1974 1
= 8892 591
imp 8893 89
all 8894
imp 8895 89
+ 601 183
= 8897 313
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8896 8902
imp 8903 89
spec 8887 6 3079
= 184 591
imp 8906 89
all 8907
imp 8908 89
imp 8546 89
= 1273 5
imp 8911 89
all 8912
imp 8913 89
imp 8910 8914
imp 5340 8915
spec 225 6 3079
spec 8916 313 8917
mp 8909 8918 3079
mp 8891 8919 3079
mp 8896 3079 8920
+ 318 6
= 8922 183
spec 8899 1 3079
+ 598 183
= 8925 1
s 319
+ 598 17
s 8928
= 8929 208
refl 8927
law 8931
subst 8930 319 17 3079 8932
addS 318 5
law 8934
subst 8926 8927 183 8933 8935
mp 8923 8924 8936
intro 8937
mp 8901 8921 8938
intro 8939
mp 8904 8905 8940
intro 8941
mp 8889 3079 8942
intro 8943
+ 601 0
= 8945 313
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 6002 8950
imp 8951 89
spec 8887 0 3079
spec 250 127 3079
mp 6002 3079 8954
* 313 208
+ 8956 0
= 8957 183
spec 8947 208 3079
+ 6509 0
= 8960 1
+ 318 313
= 6352 1
+ 64 1
+ 64 183
= 8964 8965
= 1 591
subst 8545 6 313 3079 8564
refl 313
law 8969
subst 8967 313 6 8968 8970
+ 58 6
refl 8972
law 8973
subst 8966 6 313 8971 8974
subst 8963 8922 183 8936 8975
mulS 313 1
law 8977
add0 8956
law 8979
subst 8961 8956 8962 8978 8980
subst 8961 8962 183 8976 8981
mp 8958 8959 8982
intro 8983
mp 8949 8955 8984
intro 8985
mp 8952 8953 8986
intro 8987
mp 8889 3079 8988
intro 8989
mp 8891 8944 8990
intro 8991
dne 8992
mp 8889 3079 8993
intro 8994
gen 8995
mp 322 8877 8996
intro 8997
dne 8998
intro 8999
mp 317 3079 3079
intro 9001
intro 9002
mp 325 3079 9003
intro 9004
dne 9005
mp 317 9000 9006
mp 8871 3079 9007
intro 9008
gen 9009
mp 328 3079 9010
intro 9011
dne 9012
intro 9013
gen 9014
mp 8819 8860 9015
gen 9016
mp 331 8807 9017
intro 9018
gen 6744
mp 251 9019 9020
intro 9021
spec 213 1 3079
mp 207 9023 6718
intro 9024
gen 9025
mp 368 9022 9026
intro 9027
mp 102 3079 4953
spec 92 1 3079
mp 92 3079 9030
intro 3079
intro 9032
gen 9033
mp 1484 9031 9034
intro 9035
mp 1487 9029 9036
intro 9037
gen 9038
mp 1491 9028 9039
intro 9040
spec 229 1 3079
spec 228 0 9042
mp 1479 9043 3079
mp 112 9044 6651
intro 9045
gen 9046
mp 1481 9041 9047
intro 9048
mp 746 3079 3079
mp 1013 3079 3079
mp 1110 3079 3079
mp 1131 3079 3079
mp 1150 3079 3079
mp 1200 3079 3079
mp 1442 3079 3079
mp 1463 3079 3079
mp 1945 3079 3079
mp 1951 3079 3079
mp 2125 3079 3079
mp 2782 3079 3079
mp 2843 3079 3079
mp 2892 9062 3079
intro 9063
mp 2895 9061 9064
intro 9065
mp 2898 9060 9066
intro 9067
mp 2901 9059 9068
intro 9069
mp 2904 9058 9070
intro 9071
mp 2907 9057 9072
intro 9073
mp 2910 9056 9074
intro 9075
mp 2913 9055 9076
intro 9077
mp 2916 9054 9078
intro 9079
mp 2919 9053 9080
intro 9081
mp 2922 9052 9082
intro 9083
mp 2925 9051 9084
intro 9085
mp 2928 9050 9086
intro 9087
mp 2931 9049 9088
intro 9089
= 695 142
imp 9091 89
all 9092
imp 9093 89
* 313 903
s 9095
= 184 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 17
= 949 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
* 591 903
s 9110
= 7 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 5
= 949 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
imp 9124 123
imp 9109 9125
imp 9094 9126
all 9127
all 9128
all 9129
imp 3329 9130
all 9131
= 6090 142
imp 9133 89
all 9134
imp 9135 89
* 593 549
s 9137
= 695 9138
imp 9139 89
all 9140
imp 9141 89
* 1 9138
+ 9143 127
= 720 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9142 9149
imp 9150 89
* 591 549
s 9152
= 7 9153
imp 9154 89
all 9155
imp 9156 89
* 1 9153
+ 9158 5
= 720 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9157 9164
imp 9165 89
imp 9166 136
imp 9151 9167
imp 9136 9168
= 6142 394
imp 9170 89
all 9171
imp 9172 89
* 2078 720
s 9174
= 184 9175
imp 9176 89
all 9177
imp 9178 89
* 1 9175
+ 9180 17
= 896 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9179 9186
imp 9187 89
* 593 720
s 9189
= 7 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 5
= 896 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
imp 9203 123
imp 9188 9204
imp 9173 9205
all 9206
* 2078 896
s 9208
= 7 9209
imp 9210 89
all 9211
imp 9212 89
* 1 9209
+ 9214 5
= 903 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9213 9220
imp 9221 89
imp 9222 123
imp 912 9223
imp 895 9224
all 9225
all 9226
spec 9131 17 3079
mp 750 9228 3079
spec 9227 127 9229
spec 9207 5 9230
spec 9169 1 9231
mp 1294 9232 3079
mp 2858 9233 3079
mp 1068 9234 3079
intro 9235
s 6
+ 9237 1
= 9238 542
imp 9239 89
all 9240
imp 9241 89
= 695 591
imp 9243 89
all 9244
imp 9245 89
* 2089 903
s 9247
= 7 9248
imp 9249 89
all 9250
imp 9251 89
* 1 9248
+ 9253 5
= 949 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9252 9259
imp 9260 89
imp 9261 123
imp 9109 9262
imp 9246 9263
all 9264
all 9265
all 9266
imp 9242 9267
imp 9131 9268
all 9269
= 695 0
imp 9271 89
all 9272
imp 9273 89
* 51 896
s 9275
= 7 9276
imp 9277 89
all 9278
imp 9279 89
* 1 9276
+ 9281 5
= 903 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9280 9287
imp 9288 89
imp 9289 123
imp 912 9290
imp 9274 9291
all 9292
all 9293
all 9294
imp 3325 9295
ind 9131
= 695 127
imp 9298 89
all 9299
imp 9300 89
spec 196 17 3079
= 592 0
imp 9303 89
all 9304
imp 9305 89
imp 112 6006
imp 9306 9307
= 6090 17
imp 9309 89
all 9310
imp 9311 89
imp 123 6247
imp 9312 9313
all 9314
spec 140 183 3079
spec 9315 0 9316
spec 9308 17 9317
mp 9274 9318 3079
mp 4115 9319 4117
mp 9301 9302 9320
intro 9321
dne 9322
intro 9323
intro 9324
intro 9325
gen 9326
gen 9327
gen 9328
intro 9329
mp 9296 9297 9330
* 593 949
s 9332
= 7 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 5
= 956 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
imp 9346 89
all 9347
* 183 956
s 9349
= 7 9350
imp 9351 89
all 9352
imp 9353 89
v n13
* 1 9350
+ 9356 5
= 9355 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9354 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
v n14
= 9368 348
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 337 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
all 9378
spec 365 903 3079
spec 9379 896 9380
spec 9367 127 9381
= 127 142
imp 9383 89
imp 123 665
imp 2503 9385
imp 123 8192
imp 8119 9387
all 9388
spec 140 17 3079
spec 9389 1 9390
spec 9386 5 9391
* 591 949
s 9393
= 695 9394
imp 9395 89
all 9396
imp 9397 89
* 1 9394
+ 9399 127
= 956 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9398 9405
imp 9406 89
= 592 394
imp 9408 89
all 9409
imp 9410 89
= 6090 542
imp 9412 89
all 9413
imp 9414 89
* 593 956
s 9416
= 592 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 142
= 9355 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
* 2078 956
s 9431
= 7 9432
imp 9433 89
all 9434
imp 9435 89
* 1 9432
+ 9437 5
= 9355 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9436 9443
imp 9444 89
imp 9445 665
imp 9430 9446
imp 9415 9447
= 6142 549
imp 9449 89
all 9450
imp 9451 89
* 2078 9355
s 9453
= 184 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 17
= 9368 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
* 2470 9355
s 9468
= 7 9469
imp 9470 89
all 9471
imp 9472 89
* 1 9469
+ 9474 5
= 9368 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9473 9480
imp 9481 89
imp 9482 123
imp 9467 9483
imp 9452 9484
all 9485
* 313 9368
s 9487
= 184 9488
imp 9489 89
all 9490
imp 9491 89
v n15
* 1 9488
+ 9494 17
= 9493 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9492 9500
imp 9501 89
* 6425 9368
s 9503
= 7 9504
imp 9505 89
all 9506
imp 9507 89
* 1 9504
+ 9509 5
= 9493 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9508 9515
imp 9516 89
imp 9517 123
imp 9502 9518
imp 4182 9519
all 9520
all 9521
= 6090 903
imp 9523 89
all 9524
imp 9525 89
= 6142 5
imp 9527 89
all 9528
imp 9529 89
imp 9530 9530
imp 6532 9531
= 6155 17
imp 9533 89
all 9534
imp 9535 89
= 6155 5
imp 9537 89
all 9538
imp 9539 89
imp 123 9540
imp 9536 9541
all 9542
spec 140 591 3079
spec 9543 591 9544
spec 9532 896 9545
mp 6528 9546 6571
+ 948 1
= 9548 903
imp 9549 89
all 9550
imp 9551 89
= 6090 948
imp 9553 89
all 9554
imp 9555 89
s 2078
= 6142 9557
imp 9558 89
all 9559
imp 9560 89
+ 9557 1
= 9562 5
imp 9563 89
all 9564
imp 9565 89
imp 9566 9530
imp 9561 9567
spec 9543 2089 9544
spec 9568 896 9569
spec 117 591 3079
mp 9556 9570 9571
mp 9552 9572 3079
mp 9526 9547 9573
mp 9526 3079 9574
spec 9522 127 9575
spec 9486 17 9576
spec 9448 1 9577
= 143 394
imp 9579 89
all 9580
imp 9581 89
imp 8213 89
imp 9583 6247
imp 8192 9584
spec 225 127 3079
spec 9585 142 9586
= 6090 6
imp 9588 89
all 9589
imp 9590 89
imp 9591 8192
spec 282 127 3079
spec 9592 142 9593
mp 597 9594 3079
mp 9582 9587 9595
mp 9384 9596 3079
mp 9411 9578 9597
mp 9407 9598 3079
mp 9346 9599 3079
mp 136 9392 9600
= 184 951
imp 9602 89
all 9603
imp 9604 89
+ 957 17
= 956 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
= 9562 949
imp 9614 89
all 9615
imp 9616 89
= 184 9432
imp 9618 89
all 9619
imp 9620 89
+ 9437 17
= 9355 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
* 9557 956
s 9630
= 7 9631
imp 9632 89
all 9633
imp 9634 89
* 1 9631
+ 9636 5
= 9355 9637
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 9635 9642
imp 9643 89
imp 9644 123
imp 9629 9645
imp 9617 9646
s 2470
+ 9648 1
= 9649 956
imp 9650 89
all 9651
imp 9652 89
= 184 9469
imp 9654 89
all 9655
imp 9656 89
+ 9474 17
= 9368 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9657 9663
imp 9664 89
* 9648 9355
s 9666
= 7 9667
imp 9668 89
all 9669
imp 9670 89
* 1 9667
+ 9672 5
= 9368 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9671 9678
imp 9679 89
imp 9680 123
imp 9665 9681
imp 9653 9682
all 9683
= 1273 9355
imp 9685 89
all 9686
imp 9687 89
* 1072 9368
s 9689
= 7 9690
imp 9691 89
all 9692
imp 9693 89
* 1 9690
+ 9695 5
= 9493 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9694 9701
imp 9702 89
imp 9703 123
imp 9502 9704
imp 9688 9705
all 9706
all 9707
spec 9708 142 3079
spec 9684 1 9709
spec 9647 5 9710
mp 9552 9711 3079
mp 9346 9712 3079
mp 9613 9713 3079
mp 219 9601 9714
mp 132 3079 9715
intro 9716
= 695 9333
imp 9718 89
all 9719
imp 9720 89
+ 9338 127
= 956 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9721 9727
imp 9728 89
= 592 9432
imp 9730 89
all 9731
imp 9732 89
+ 9437 142
= 9355 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 9445 4172
imp 9741 9742
imp 9482 119
imp 9665 9744
all 9745
= 7 9488
imp 9747 89
all 9748
imp 9749 89
+ 9494 5
= 9493 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
imp 9758 119
imp 9502 9759
all 9760
all 9761
v n16
= 9763 492
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 490 9768
imp 9769 89
= 9763 647
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 646 9775
imp 9776 89
imp 9777 119
imp 9770 9778
all 9779
all 9780
all 9781
spec 660 949 3079
spec 9782 903 9783
spec 9762 142 9784
spec 9746 17 9785
spec 9743 1 9786
* 6 956
s 9788
= 592 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 142
= 9355 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
subst 9802 127 142 3079 3079
mp 9729 9787 9803
mp 9346 9804 3079
subst 1501 17 1 9805 6752
subst 294 1 17 9806 9714
mp 132 3079 9807
intro 9808
mp 9384 9717 9809
intro 9810
dne 9811
mp 132 3079 9812
intro 9813
gen 9814
mp 9348 9382 9815
intro 9816
dne 9817
intro 9818
intro 9819
intro 9820
gen 9821
gen 9822
gen 9823
intro 9824
intro 9825
gen 9826
mp 9270 9331 9827
mp 9132 9236 9828
intro 9829
intro 9830
intro 9831
intro 9832
intro 9833
gen 9834
gen 9835
gen 9836
gen 9837
gen 9838
gen 9839
gen 9840
mp 2892 9090 9841
intro 9842
imp 1777 89
imp 786 9844
imp 1120 9845
all 9846
imp 9847 89
imp 1769 9848
imp 9849 89
imp 9850 89
imp 1861 9851
imp 9852 89
imp 398 136
imp 1120 9854
imp 9853 9855
imp 2968 89
imp 453 9857
imp 1120 9858
all 9859
imp 9860 89
imp 7018 9861
imp 9862 89
imp 9863 89
imp 1221 9864
imp 9865 89
imp 1777 123
imp 1120 9867
imp 9866 9868
all 9869
spec 2801 127 3079
spec 9870 5 9871
spec 9856 1 9872
mp 2816 9873 3079
mp 1120 9874 3079
imp 2602 944
imp 2806 9876
spec 1158 1 3079
spec 1157 17 9878
spec 9877 127 9879
mp 446 9880 3079
= 69 127
spec 1771 5 3079
= 800 394
imp 9884 89
imp 786 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 523 9890
imp 9891 89
imp 799 9892
imp 9893 89
imp 9894 2803
imp 1769 9895
spec 3186 127 3187
spec 9896 17 9897
mp 2806 9898 3079
mp 2836 9899 3079
subst 5871 1069 127 9900 4394
mp 9882 9883 9901
intro 9902
mp 1773 9881 9903
mp 527 9875 9904
intro 9905
mp 2819 3079 3079
intro 9907
intro 9908
mp 2821 3079 9909
intro 9910
dne 9911
mp 2819 9906 9912
intro 9913
mp 2821 3079 6922
intro 9915
dne 9916
mp 446 9914 9917
intro 9918
mp 2822 3079 3079
intro 9920
intro 9921
mp 2824 3079 9922
intro 9923
dne 9924
mp 2822 9919 9925
intro 9926
mp 1120 3079 3079
intro 9928
intro 9929
mp 2824 3079 9930
intro 9931
dne 9932
mp 1120 9927 9933
intro 9934
mp 2825 9935 3079
intro 9936
mp 2810 3079 3079
intro 9938
intro 9939
mp 2812 3079 9940
intro 9941
dne 9942
mp 2810 9937 9943
intro 9944
mp 2806 3079 3079
intro 9946
intro 9947
mp 2812 3079 9948
intro 9949
dne 9950
mp 2806 9945 9951
intro 9952
mp 2813 3079 3079
intro 9954
intro 9955
mp 2815 3079 9956
intro 9957
dne 9958
mp 2813 9953 9959
intro 9960
mp 2815 3079 4485
intro 9962
dne 9963
mp 1221 9961 9964
intro 9965
mp 2816 9966 3079
intro 9967
intro 9968
intro 9969
gen 9970
gen 9971
gen 9972
gen 9973
mp 2843 9843 9974
intro 9975
spec 1162 1 3079
spec 1161 5 9977
spec 2789 1 3079
mp 1120 9979 3079
mp 409 9980 3079
mp 446 9981 3079
intro 9982
mp 1349 9978 9983
intro 9984
mp 2790 3079 3079
intro 9986
intro 9987
mp 2792 3079 9988
intro 9989
dne 9990
mp 2790 9985 9991
intro 9992
mp 2786 3079 3079
intro 9994
intro 9995
mp 2792 3079 9996
intro 9997
dne 9998
mp 2786 9993 9999
intro 10000
mp 2793 3079 3079
intro 10002
intro 10003
mp 2795 3079 10004
intro 10005
dne 10006
mp 2793 10001 10007
intro 10008
mp 2795 3079 4485
intro 10010
dne 10011
mp 1221 10009 10012
intro 10013
mp 2796 10014 3079
intro 10015
intro 10016
intro 10017
gen 10018
gen 10019
gen 10020
mp 2802 9976 10021
intro 10022
imp 2673 89
= 8 394
imp 10025 89
all 10026
imp 10027 89
imp 10028 8213
imp 8192 10029
spec 229 127 3079
spec 10030 5 10031
imp 2706 1777
all 10033
imp 10034 2503
imp 2503 10034
imp 10036 89
imp 10035 10037
imp 2751 2752
all 10039
= 846 549
imp 10041 89
all 10042
imp 10043 89
* 5 956
s 10045
+ 10046 1
= 10047 1976
imp 10048 89
all 10049
imp 10050 89
+ 1981 10045
= 142 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 10051 10057
imp 10058 89
imp 355 10059
imp 2368 10060
all 10061
all 10062
imp 10063 2540
imp 10064 89
imp 10065 89
imp 1966 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
= 64 542
imp 10074 10075
all 10076
imp 3461 89
= 184 903
imp 10079 89
all 10080
imp 10081 89
imp 10082 10060
all 10083
all 10084
* 6425 5
s 10086
= 695 10087
imp 10088 89
all 10089
imp 10090 89
* 1 10087
+ 10092 127
= 17 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10091 10098
imp 10099 89
imp 10100 89
imp 10085 10101
imp 10102 89
imp 10103 89
imp 1966 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 2968
all 10113
imp 10114 6050
imp 6050 10114
imp 10116 89
imp 10115 10117
imp 10118 89
imp 10078 10119
imp 10077 10120
imp 4423 10121
imp 10044 10122
= 846 720
imp 10124 89
all 10125
imp 10126 89
imp 3379 89
* 5 9355
s 10129
+ 10130 1
= 10131 1976
imp 10132 89
all 10133
imp 10134 89
+ 1981 10129
= 142 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10135 10141
imp 10142 89
imp 355 10143
imp 2199 10144
all 10145
all 10146
imp 10147 2234
imp 10148 89
imp 10149 89
imp 1966 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
= 64 549
imp 10158 10159
all 10160
= 5577 5
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
= 184 949
imp 10167 89
all 10168
imp 10169 89
imp 10170 10144
all 10171
all 10172
s 896
* 10174 5
s 10175
= 695 10176
imp 10177 89
all 10178
imp 10179 89
* 1 10176
+ 10181 127
= 17 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10180 10187
imp 10188 89
imp 10189 89
imp 10173 10190
imp 10191 89
imp 10192 89
imp 1966 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 4872
all 10202
= 2669 17
imp 10204 89
all 10205
imp 10206 89
imp 10203 10207
imp 10207 10203
imp 10209 89
imp 10208 10210
imp 10211 89
imp 10166 10212
imp 10161 10213
imp 10128 10214
imp 10127 10215
all 10216
= 846 896
imp 10218 89
all 10219
imp 10220 89
* 5 9368
s 10222
+ 10223 1
= 10224 1976
imp 10225 89
all 10226
imp 10227 89
+ 1981 10222
= 142 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
imp 355 10236
imp 2199 10237
all 10238
all 10239
imp 10240 2234
imp 10241 89
imp 10242 89
imp 1966 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 2455
all 10252
= 7515 5
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
= 184 956
imp 10259 89
all 10260
imp 10261 89
imp 10262 10237
all 10263
all 10264
s 903
* 10266 5
s 10267
= 695 10268
imp 10269 89
all 10270
imp 10271 89
* 1 10268
+ 10273 127
= 17 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10272 10279
imp 10280 89
imp 10281 89
imp 10265 10282
imp 10283 89
imp 10284 89
imp 1966 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 527
all 10294
= 7830 17
imp 10296 89
all 10297
imp 10298 89
imp 10295 10299
imp 10299 10295
imp 10301 89
imp 10300 10302
imp 10303 89
imp 10258 10304
imp 10253 10305
imp 1760 10306
imp 10221 10307
all 10308
all 10309
= 846 903
imp 10311 89
all 10312
imp 10313 89
* 5 9493
s 10315
+ 10316 1
= 10317 1976
imp 10318 89
all 10319
imp 10320 89
+ 1981 10315
= 142 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 10321 10327
imp 10328 89
imp 355 10329
imp 2199 10330
all 10331
all 10332
imp 10333 2234
imp 10334 89
imp 10335 89
imp 1966 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 2455
all 10345
* 903 1
= 10347 5
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 2466 10330
all 10353
all 10354
imp 10355 2486
imp 10356 89
imp 10357 89
imp 1966 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 527
all 10367
imp 10368 2503
imp 2503 10368
imp 10370 89
imp 10369 10371
imp 10372 89
imp 10352 10373
imp 10346 10374
imp 1760 10375
imp 10314 10376
all 10377
all 10378
all 10379
spec 2516 394 3079
spec 10380 127 10381
spec 10310 142 10382
spec 10217 5 10383
spec 10123 1 10384
= 7830 5
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 10390 3359
spec 589 394 3079
spec 10391 51 10392
mp 10024 10393 3079
mp 2717 10385 10394
mp 2718 10395 3079
= 7830 51
imp 10397 89
all 10398
imp 10399 89
imp 10400 780
imp 3350 780
imp 10075 89
imp 10074 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 4423 10078
imp 10044 10409
imp 10410 89
imp 10408 10411
imp 10412 89
imp 10413 89
imp 10402 10414
imp 10415 89
imp 10416 89
imp 10401 10417
imp 10418 89
imp 10419 10077
= 7885 51
imp 10421 89
all 10422
imp 10423 89
imp 10424 781
imp 3379 781
imp 10159 89
imp 10158 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10128 10166
imp 10127 10433
imp 10434 89
imp 10432 10435
imp 10436 89
imp 10437 89
imp 10426 10438
imp 10439 89
imp 10440 89
imp 10425 10441
imp 10442 89
imp 10443 10161
all 10444
+ 896 1
= 10446 51
imp 10447 89
all 10448
imp 10449 89
imp 10450 781
imp 10251 2589
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 1760 10258
imp 10221 10457
imp 10458 89
imp 10456 10459
imp 10460 89
imp 10461 89
imp 782 10462
imp 10463 89
imp 10464 89
imp 10451 10465
imp 10466 89
imp 10467 10253
all 10468
all 10469
spec 2619 394 3079
spec 10470 142 10471
spec 10445 5 10472
spec 10420 1 10473
mp 2774 10474 3079
mp 10040 10396 10475
imp 10419 10410
imp 10443 10434
all 10478
imp 10467 10458
all 10480
all 10481
spec 2624 394 3079
spec 10482 142 10483
spec 10479 5 10484
spec 10477 1 10485
mp 2774 10486 3079
mp 2717 10487 10394
mp 2718 10488 3079
mp 2763 10476 10489
mp 10035 3079 3079
intro 10491
intro 10492
mp 10038 10490 10493
intro 10494
dne 10495
imp 10400 2675
imp 3350 2675
imp 10112 10403
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 10411
imp 10504 89
imp 10505 89
imp 10498 10506
imp 10507 89
imp 10508 89
imp 10497 10509
imp 10510 89
imp 10511 10114
imp 10158 4872
all 10513
imp 10443 10514
all 10515
imp 10251 527
all 10517
imp 10467 10518
all 10519
all 10520
spec 2631 394 3079
spec 10521 142 10522
spec 10516 127 10523
spec 10512 17 10524
mp 2735 10525 3079
mp 10034 10496 10526
mp 2503 10032 10527
imp 2751 1777
all 10529
imp 10530 5229
imp 5229 10530
imp 10532 89
imp 10531 10533
imp 2706 2707
all 10535
imp 10112 10075
all 10537
imp 10074 2968
all 10539
imp 10540 6046
imp 6046 10540
imp 10542 89
imp 10541 10543
imp 10544 89
imp 10078 10545
imp 10538 10546
imp 4423 10547
imp 10044 10548
imp 2466 10144
all 10550
all 10551
imp 10552 2486
imp 10553 89
imp 10554 89
imp 1966 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 4872
all 10564
imp 10565 2503
imp 2503 10565
imp 10567 89
imp 10566 10568
imp 10569 89
imp 10166 10570
imp 10161 10571
imp 10128 10572
imp 10127 10573
all 10574
imp 10082 10237
all 10576
all 10577
imp 10578 10101
imp 10579 89
imp 10580 89
imp 1966 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 527
all 10590
imp 10591 8119
imp 8119 10591
imp 10593 89
imp 10592 10594
imp 10595 89
imp 10258 10596
imp 10253 10597
imp 1760 10598
imp 10221 10599
all 10600
all 10601
spec 10380 5 10381
spec 10602 142 10603
spec 10575 127 10604
spec 10549 17 10605
mp 2717 10606 10394
mp 2718 10607 3079
imp 10511 10538
spec 10445 127 10472
spec 10609 17 10610
mp 2735 10611 3079
mp 10536 10608 10612
imp 10511 10410
spec 10479 127 10484
spec 10614 17 10615
mp 2735 10616 3079
mp 2717 10617 10394
mp 2718 10618 3079
mp 2724 10613 10619
mp 10531 3079 3079
intro 10621
intro 10622
mp 10534 10620 10623
intro 10624
dne 10625
imp 10419 10540
spec 10516 5 10523
spec 10627 1 10628
mp 2774 10629 3079
mp 10530 10626 10630
mp 5229 10528 10631
mp 767 3079 10632
intro 10633
imp 2751 2641
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 2647 2763
imp 2717 10640
imp 10641 89
imp 10639 10642
imp 10643 89
imp 10644 89
imp 2639 10645
imp 10646 89
imp 10647 89
imp 2736 10648
imp 10649 89
imp 2638 780
imp 10074 2641
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 2647 10078
imp 10044 10657
imp 10658 89
imp 10656 10659
imp 10660 89
imp 10661 89
imp 10651 10662
imp 10663 89
imp 10664 89
imp 10401 10665
imp 10666 89
imp 10667 780
imp 10158 2641
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 2647 10166
imp 10127 10674
imp 10675 89
imp 10673 10676
imp 10677 89
imp 10678 89
imp 2639 10679
imp 10680 89
imp 10681 89
imp 10425 10682
imp 10683 89
imp 10684 781
all 10685
spec 2662 394 3079
spec 10686 5 10687
spec 10668 1 10688
imp 206 780
= 2552 5
imp 10691 89
imp 10074 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 3378 89
imp 207 10698
imp 10044 10699
imp 10700 89
imp 10697 10701
imp 10702 89
imp 10703 89
imp 10690 10704
imp 10705 89
imp 10706 89
imp 10401 10707
imp 10708 89
subst 10709 142 0 3079 3079
mp 10650 10689 10710
subst 1399 5 0 10711 4491
imp 2638 1713
imp 4946 89
imp 2706 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 2647 2724
imp 2717 10720
imp 10721 89
imp 10719 10722
imp 10723 89
imp 10724 89
imp 10713 10725
imp 10726 89
imp 10727 89
imp 2674 10728
imp 10729 89
imp 2638 2675
imp 10112 2641
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 10659
imp 10737 89
imp 10738 89
imp 10731 10739
imp 10740 89
imp 10741 89
imp 10497 10742
imp 10743 89
imp 10744 2675
spec 10686 127 10687
spec 10745 17 10746
imp 206 2675
= 4037 5
imp 10749 89
imp 10112 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
= 3265 142
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 207 10760
imp 10044 10761
imp 10762 89
imp 10755 10763
imp 10764 89
imp 10765 89
imp 10748 10766
imp 10767 89
imp 10768 89
imp 10497 10769
imp 10770 89
subst 10771 142 0 3079 3079
mp 10730 10747 10772
subst 8213 0 5 10712 10773
mp 767 3079 10774
intro 10775
mp 2718 10634 10776
intro 10777
dne 10778
mp 767 3079 10779
intro 10780
imp 10419 10401
imp 10443 10425
all 10783
imp 10467 10451
all 10785
all 10786
spec 2667 394 3079
spec 10787 142 10788
spec 10784 5 10789
spec 10782 1 10790
mp 2774 10791 3079
mp 2673 10792 3079
subst 1399 5 0 10793 4491
imp 10511 10497
spec 10784 127 10789
spec 10795 17 10796
mp 2735 10797 3079
mp 2673 10798 3079
subst 8213 0 5 10794 10799
mp 767 3079 10800
intro 10801
mp 10024 10781 10802
intro 10803
dne 10804
intro 10805
intro 10806
gen 10807
gen 10808
gen 10809
gen 10810
gen 10811
gen 10812
mp 2782 10023 10813
intro 10814
mp 2587 3079 3079
intro 10816
mp 2605 3079 3079
intro 10818
intro 10819
mp 2607 3079 10820
intro 10821
dne 10822
mp 2605 10817 10823
intro 10824
mp 2594 3079 3079
intro 10826
intro 10827
mp 2607 3079 10828
intro 10829
dne 10830
mp 2594 10825 10831
intro 10832
mp 2608 3079 3079
intro 10834
intro 10835
mp 2610 3079 10836
intro 10837
dne 10838
mp 2608 10833 10839
intro 10840
mp 2610 3079 4313
intro 10842
dne 10843
mp 782 10841 10844
intro 10845
mp 2611 3079 3079
intro 10847
intro 10848
mp 2613 3079 10849
intro 10850
dne 10851
mp 2611 10846 10852
intro 10853
mp 2588 3079 3079
intro 10855
intro 10856
mp 2613 3079 10857
intro 10858
dne 10859
mp 2588 10854 10860
intro 10861
mp 2614 10862 3079
intro 10863
intro 10864
gen 10865
gen 10866
gen 10867
gen 10868
mp 2668 10815 10869
intro 10870
mp 2638 3079 3558
intro 10872
mp 2650 3079 3079
intro 10874
intro 10875
mp 2652 3079 10876
intro 10877
dne 10878
mp 2650 10873 10879
intro 10880
mp 2646 3079 3079
intro 10882
intro 10883
mp 2652 3079 10884
intro 10885
dne 10886
mp 2646 10881 10887
intro 10888
mp 2653 3079 3079
intro 10890
intro 10891
mp 2655 3079 10892
intro 10893
dne 10894
mp 2653 10889 10895
intro 10896
mp 2639 3079 3079
intro 10898
intro 10899
mp 2655 3079 10900
intro 10901
dne 10902
mp 2639 10897 10903
intro 10904
mp 2656 3079 3079
intro 10906
intro 10907
mp 2658 3079 10908
intro 10909
dne 10910
mp 2656 10905 10911
intro 10912
mp 2637 3079 3079
intro 10914
intro 10915
mp 2658 3079 10916
intro 10917
dne 10918
mp 2637 10913 10919
intro 10920
mp 2659 10921 3079
intro 10922
gen 10923
gen 10924
gen 10925
mp 2663 10871 10926
intro 10927
spec 525 5 3079
imp 2551 2553
imp 2735 10930
= 2552 542
imp 10932 89
imp 10112 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 4423 10698
imp 10044 10939
imp 10940 89
imp 10938 10941
imp 10942 89
imp 10943 89
imp 10498 10944
imp 10945 89
imp 10946 89
imp 10497 10947
imp 10948 89
imp 2706 2752
imp 10949 10950
all 10951
imp 10424 780
imp 3379 780
imp 2368 10144
all 10955
all 10956
imp 10957 2540
imp 10958 89
imp 10959 89
imp 1966 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
= 2552 549
imp 10969 89
imp 10968 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
= 5577 17
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 10128 10980
imp 10127 10981
imp 10982 89
imp 10975 10983
imp 10984 89
imp 10985 89
imp 10954 10986
imp 10987 89
imp 10988 89
imp 10953 10989
imp 10990 89
imp 2199 10060
all 10992
all 10993
imp 10994 2234
imp 10995 89
imp 10996 89
imp 1966 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 10075
imp 10991 11006
all 11007
all 11008
imp 10450 780
imp 2368 10237
all 11011
all 11012
imp 11013 2540
imp 11014 89
imp 11015 89
imp 1966 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 2554
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
= 7515 17
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 2560 11034
imp 10221 11035
imp 11036 89
imp 11029 11037
imp 11038 89
imp 11039 89
imp 2524 11040
imp 11041 89
imp 11042 89
imp 11010 11043
imp 11044 89
imp 10158 2455
imp 11045 11046
all 11047
all 11048
all 11049
spec 2582 142 3079
spec 11050 127 11051
spec 11009 17 11052
spec 10952 5 11053
spec 10931 1 11054
mp 2576 11055 3079
mp 2412 11056 3079
mp 2455 10929 11057
intro 11058
intro 11059
gen 11060
intro 11061
gen 11062
gen 11063
gen 11064
gen 11065
mp 2632 10928 11066
intro 11067
mp 1760 4438 3079
intro 11069
mp 2605 11070 10823
intro 11071
mp 2594 11072 10831
intro 11073
mp 2608 11074 10839
intro 11075
mp 782 11076 10844
intro 11077
mp 2611 11078 10852
intro 11079
mp 2588 11080 10860
intro 11081
mp 2614 11082 3079
intro 11083
intro 11084
intro 11085
gen 11086
gen 11087
gen 11088
gen 11089
mp 2625 11068 11090
intro 11091
intro 11057
gen 11093
intro 11094
gen 11095
gen 11096
gen 11097
gen 11098
mp 2620 11092 11099
intro 11100
= 1069 142
imp 2527 2387
imp 11103 89
imp 11104 89
imp 1966 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
= 592 2472
imp 11114 89
all 11115
imp 11116 89
+ 2477 142
= 17 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 11117 11123
imp 11124 89
imp 11125 89
imp 2695 11126
imp 11127 89
imp 11128 89
imp 1966 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 2706 119
imp 11137 11138
= 592 10087
imp 11140 89
all 11141
imp 11142 89
+ 10092 142
= 17 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 11143 11149
imp 11150 89
imp 11151 89
imp 10085 11152
imp 11153 89
imp 11154 89
imp 1966 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 10112 119
imp 11163 11164
all 11165
imp 10147 2270
imp 11167 89
imp 11168 89
imp 1966 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 10158 119
imp 11177 11178
all 11179
all 11180
spec 2286 394 3079
spec 11181 127 11182
spec 11166 1 11183
spec 11139 5 11184
mp 2551 11185 3079
mp 11113 11186 3079
subst 2707 1 5 11187 3079
intro 11188
mp 2553 3079 3079
intro 11190
intro 11191
mp 2555 3079 11192
intro 11193
dne 11194
mp 2553 11189 11195
intro 11196
mp 2551 3079 3079
intro 11198
intro 11199
mp 2555 3079 11200
intro 11201
dne 11202
mp 2551 11197 11203
intro 11204
mp 2556 11205 3079
mp 11102 3079 11206
intro 11207
gen 11208
mp 2558 3079 11209
intro 11210
dne 11211
intro 11212
mp 2567 3079 3079
intro 11214
intro 11215
mp 2569 3079 11216
intro 11217
dne 11218
mp 2567 11213 11219
intro 11220
mp 2559 3079 3079
intro 11222
intro 11223
mp 2569 3079 11224
intro 11225
dne 11226
mp 2559 11221 11227
intro 11228
mp 2570 3079 3079
intro 11230
intro 11231
mp 2572 3079 11232
intro 11233
dne 11234
mp 2570 11229 11235
intro 11236
mp 2524 3079 3079
intro 11238
intro 11239
mp 2572 3079 11240
intro 11241
dne 11242
mp 2524 11237 11243
intro 11244
mp 2573 3079 3079
intro 11246
intro 11247
mp 2575 3079 11248
intro 11249
dne 11250
mp 2573 11245 11251
intro 11252
mp 2523 3079 3079
intro 11254
intro 11255
mp 2575 3079 11256
intro 11257
dne 11258
mp 2523 11253 11259
intro 11260
mp 2576 11261 3079
intro 11262
intro 11263
gen 11264
gen 11265
gen 11266
gen 11267
gen 11268
mp 2583 11101 11269
intro 11270
imp 2454 89
all 11272
imp 713 2692
all 11274
all 11275
imp 11276 2066
imp 11277 89
imp 11278 89
imp 1966 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
spec 2124 142 3079
spec 11290 5 11291
imp 10082 2692
all 11293
all 11294
imp 11295 10101
imp 11296 89
imp 11297 89
imp 1966 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 713 10060
all 11309
all 11310
imp 11311 2066
imp 11312 89
imp 11313 89
imp 1966 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
spec 2124 394 3079
spec 11325 142 11326
= 7400 394
imp 11328 89
all 11329
imp 11330 89
= 3265 127
imp 11332 89
all 11333
imp 11334 89
= 7400 929
imp 11336 89
all 11337
imp 11338 89
* 7566 1
= 11340 163
imp 11341 89
all 11342
imp 11343 89
imp 11344 10165
imp 1760 11345
= 4985 761
imp 11347 89
all 11348
imp 11349 89
imp 11350 944
imp 2560 11351
all 11352
spec 1764 5 3079
spec 11353 542 11354
spec 11346 17 11355
subst 4945 1069 142 3079 4951
subst 6059 1069 0 4949 11357
mp 2675 3079 11358
intro 11359
mp 1340 11356 11360
= 11340 5
imp 11362 89
all 11363
imp 11364 89
subst 11365 142 1069 11357 3079
mp 11339 11361 11366
mp 11335 3079 11367
intro 11368
= 7400 5
imp 11370 89
all 11371
imp 11372 89
= 11340 17
imp 11374 89
all 11375
imp 11376 89
imp 944 11365
imp 11377 11378
* 7748 1
= 11380 17
imp 11381 89
all 11382
imp 11383 89
= 11380 5
imp 11385 89
all 11386
imp 11387 89
imp 944 11388
imp 11384 11389
all 11390
spec 1158 2126 3079
spec 11391 1 11392
spec 11379 142 11393
= 184 6425
imp 11395 89
all 11396
imp 11397 89
imp 11398 2692
all 11399
all 11400
s 7748
+ 11402 1
* 9557 5
s 11404
= 11403 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 7748
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 11418 89
imp 11401 11419
imp 11420 89
imp 11421 89
imp 1966 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
= 592 542
imp 11431 89
all 11432
imp 11433 89
= 6090 549
imp 11435 89
all 11436
imp 11437 89
= 184 10174
imp 11439 89
all 11440
imp 11441 89
imp 11442 10060
all 11443
all 11444
* 394 903
s 11446
+ 11447 1
* 9648 5
s 11449
= 11448 11450
imp 11451 89
all 11452
imp 11453 89
* 1 11450
+ 11455 11446
= 17 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11454 11461
imp 11462 89
imp 11463 89
imp 11445 11464
imp 11465 89
imp 11466 89
imp 1966 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 10170 10060
all 11476
all 11477
imp 11478 10190
imp 11479 89
imp 11480 89
imp 1966 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 11365
imp 11475 11490
imp 11438 11491
= 6142 720
imp 11493 89
all 11494
imp 11495 89
= 184 10266
imp 11497 89
all 11498
imp 11499 89
imp 11500 10144
all 11501
all 11502
s 6425
* 11504 5
s 11505
= 592 11506
imp 11507 89
all 11508
imp 11509 89
* 1 11506
+ 11511 142
= 17 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11510 11517
imp 11518 89
imp 11519 89
imp 11503 11520
imp 11521 89
imp 11522 89
imp 1966 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 10262 10144
all 11532
all 11533
imp 11534 10282
imp 11535 89
imp 11536 89
imp 1966 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 944
imp 11531 11546
imp 11496 11547
all 11548
= 6155 127
imp 11550 89
all 11551
imp 11552 89
s 949
= 184 11554
imp 11555 89
all 11556
imp 11557 89
imp 11558 10237
all 11559
all 11560
s 10174
* 11562 5
s 11563
= 592 11564
imp 11565 89
all 11566
imp 11567 89
* 1 11564
+ 11569 142
= 17 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11568 11575
imp 11576 89
imp 11577 89
imp 11561 11578
imp 11579 89
imp 11580 89
imp 1966 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 10251 944
imp 11589 11590
imp 11553 11591
all 11592
all 11593
imp 2368 10330
all 11595
all 11596
imp 11597 2387
imp 11598 89
imp 11599 89
imp 1966 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 10344 944
imp 11608 11609
imp 147 11610
all 11611
all 11612
all 11613
spec 2419 542 3079
spec 11614 313 11615
spec 11594 394 11616
spec 11549 2126 11617
spec 11492 1 11618
= 2669 142
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
spec 10391 127 10392
mp 11624 11625 3079
mp 11434 11619 11626
imp 2368 2692
all 11628
all 11629
imp 11630 2387
imp 11631 89
imp 11632 89
imp 1966 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 2466 10060
all 11642
all 11643
imp 11644 2486
imp 11645 89
imp 11646 89
imp 1966 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
* 127 903
s 11656
+ 11657 1
= 11658 11450
imp 11659 89
all 11660
imp 11661 89
+ 11455 11656
= 17 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
imp 11670 89
imp 11445 11671
imp 11672 89
imp 11673 89
imp 1966 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11655 11682
imp 713 10144
all 11684
all 11685
imp 11686 2066
imp 11687 89
imp 11688 89
imp 1966 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 2082 10144
all 11698
all 11699
* 127 949
s 11701
+ 11702 1
= 11703 2091
imp 11704 89
all 11705
imp 11706 89
+ 2096 11701
= 17 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11707 11713
imp 11714 89
imp 11715 89
imp 11700 11716
imp 11717 89
imp 11718 89
imp 1966 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11697 11727
all 11728
spec 2119 542 3079
spec 11729 127 11730
spec 11683 5 11731
mp 11641 11732 3079
mp 11430 11627 11733
mp 11306 11734 3079
mp 11373 11394 11735
imp 11489 1777
spec 11737 1 3079
mp 11306 11738 3079
mp 398 11736 11739
mp 11331 11369 11740
intro 11741
imp 11655 2707
spec 11743 5 3079
mp 11641 11744 3079
mp 11102 11742 11745
mp 89 3079 11746
intro 11747
gen 11748
mp 11308 11327 11749
intro 11750
dne 11751
mp 89 3079 11752
intro 11753
gen 11754
mp 11273 11292 11755
intro 11756
dne 11757
intro 11758
dne 11759
intro 11760
mp 2504 3079 11761
imp 11630 2540
imp 11763 89
imp 11764 89
imp 1966 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
spec 11325 17 11326
imp 944 2602
imp 3098 11777
all 11778
spec 1158 5 3079
spec 11779 1 11780
spec 1156 142 11781
imp 11295 11152
imp 11783 89
imp 11784 89
imp 1966 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
= 7830 394
imp 11794 89
all 11795
imp 11796 89
= 6090 10176
imp 11798 89
all 11799
imp 11800 89
+ 10181 394
= 17 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11801 11807
imp 11808 89
imp 11809 89
imp 11478 11810
imp 11811 89
imp 11812 89
imp 1966 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11655 1154
imp 11821 11822
imp 11797 11823
= 7885 542
imp 11825 89
all 11826
imp 11827 89
= 592 10268
imp 11829 89
all 11830
imp 11831 89
+ 10273 142
= 17 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 11832 11838
imp 11839 89
imp 11840 89
imp 11534 11841
imp 11842 89
imp 11843 89
imp 1966 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 10082 10144
all 11853
all 11854
imp 11855 10101
imp 11856 89
imp 11857 89
imp 1966 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 944
imp 11852 11867
imp 11828 11868
all 11869
= 10446 127
imp 11871 89
all 11872
imp 11873 89
= 184 9355
imp 11875 89
all 11876
imp 11877 89
imp 11878 10237
all 11879
all 11880
* 11554 5
s 11882
= 592 11883
imp 11884 89
all 11885
imp 11886 89
* 1 11883
+ 11888 142
= 17 11889
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 11887 11894
imp 11895 89
imp 11896 89
imp 11881 11897
imp 11898 89
imp 11899 89
imp 1966 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 11590
imp 11874 11909
all 11910
all 11911
spec 11614 394 11615
spec 11912 127 11913
spec 11870 5 11914
spec 11824 1 11915
mp 11623 11916 3079
mp 11793 11917 3079
mp 11773 11918 3079
mp 944 11782 11919
spec 396 17 3079
spec 11743 1 3079
mp 11773 11922 3079
mp 2553 11921 11923
intro 11924
mp 398 11920 11925
mp 6870 3079 11926
intro 11927
gen 11928
mp 11775 11776 11929
intro 11930
dne 11931
intro 11932
gen 11933
intro 11934
mp 2505 11762 11935
intro 11936
intro 11937
intro 11938
intro 11939
intro 11940
gen 11941
gen 11942
gen 11943
gen 11944
gen 11945
mp 2517 11271 11946
intro 11947
spec 11325 1 11326
= 6090 2472
imp 11950 89
all 11951
imp 11952 89
+ 2477 394
= 17 11954
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11953 11959
imp 11960 89
imp 11961 89
imp 2695 11962
imp 11963 89
imp 11964 89
imp 1966 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
s 3223
+ 11974 1
= 11975 2472
imp 11976 89
all 11977
imp 11978 89
+ 2477 3223
= 17 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11979 11985
imp 11986 89
imp 11987 89
imp 2695 11988
imp 11989 89
imp 11990 89
imp 1966 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
s 3228
+ 12000 1
= 12001 10087
imp 12002 89
all 12003
imp 12004 89
+ 10092 3228
= 17 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12005 12011
imp 12012 89
imp 12013 89
imp 10085 12014
imp 12015 89
imp 12016 89
imp 1966 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 10112 8005
imp 12025 12026
= 592 10176
imp 12028 89
all 12029
imp 12030 89
+ 10181 142
= 17 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12031 12037
imp 12038 89
imp 12039 89
imp 10173 12040
imp 12041 89
imp 12042 89
imp 1966 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 10201 119
imp 12051 12052
all 12053
imp 10240 2270
imp 12055 89
imp 12056 89
imp 1966 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 10251 119
imp 12065 12066
all 12067
all 12068
spec 2286 542 3079
spec 12069 142 12070
spec 12054 268 12071
spec 12027 17 12072
imp 541 10060
all 12074
all 12075
s 6095
= 12001 12077
imp 12078 89
all 12079
imp 12080 89
* 1 12077
+ 12082 3228
= 17 12083
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
imp 12081 12088
imp 12089 89
imp 12090 89
imp 12076 12091
imp 12092 89
imp 12093 89
imp 1966 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
+ 949 549
= 184 12103
imp 12104 89
all 12105
imp 12106 89
imp 12107 10060
all 12108
all 12109
s 7209
+ 12111 1
+ 896 394
s 12113
* 12114 5
s 12115
= 12112 12116
imp 12117 89
all 12118
imp 12119 89
* 1 12116
+ 12121 7209
= 17 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12120 12127
imp 12128 89
imp 12129 89
imp 12110 12130
imp 12131 89
imp 12132 89
imp 1966 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 11005 12141
+ 956 542
= 184 12143
imp 12144 89
all 12145
imp 12146 89
imp 12147 10144
all 12148
all 12149
s 4203
+ 12151 1
+ 903 142
s 12153
* 12154 5
s 12155
= 12152 12156
imp 12157 89
all 12158
imp 12159 89
* 1 12156
+ 12161 4203
= 17 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12160 12167
imp 12168 89
imp 12169 89
imp 12150 12170
imp 12171 89
imp 12172 89
imp 1966 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 11697 12181
all 12182
= 6142 10087
imp 12184 89
all 12185
imp 12186 89
+ 10092 542
= 17 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12187 12193
imp 12194 89
imp 12195 89
imp 11295 12196
imp 12197 89
imp 12198 89
imp 1966 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 713 10237
all 12208
all 12209
imp 12210 2066
imp 12211 89
imp 12212 89
imp 1966 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
+ 9355 542
= 184 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 10237
all 12227
all 12228
+ 949 142
s 12230
* 12231 5
s 12232
= 2328 12233
imp 12234 89
all 12235
imp 12236 89
* 1 12233
+ 12238 2326
= 17 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12237 12244
imp 12245 89
imp 12246 89
imp 12229 12247
imp 12248 89
imp 12249 89
imp 1966 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12221 12258
all 12259
all 12260
imp 11489 12261
imp 713 10330
all 12263
all 12264
imp 12265 2066
imp 12266 89
imp 12267 89
imp 1966 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 2322 10330
all 12277
all 12278
imp 12279 2346
imp 12280 89
imp 12281 89
imp 1966 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12276 12290
all 12291
all 12292
imp 11697 12293
all 12294
spec 2363 542 3079
spec 12295 394 12296
spec 12262 127 12297
mp 12207 12298 3079
spec 12183 5 12299
spec 12142 1 12300
mp 11287 12301 3079
subst 12102 505 142 3079 12302
mp 11999 12073 12303
mp 11973 12304 3079
= 268 268
= 1620 761
imp 12307 89
spec 12308 1 3079
mp 12306 12309 4042
intro 12310
subst 2461 268 17 12305 12311
mp 1645 3079 12312
intro 12313
gen 12314
mp 11289 11949 12315
intro 12316
dne 12317
mp 272 3079 12318
intro 12319
gen 12320
mp 146 3079 12321
intro 12322
dne 12323
intro 12324
intro 12325
intro 12326
gen 12327
gen 12328
gen 12329
gen 12330
gen 12331
mp 2420 11948 12332
intro 12333
imp 2082 2303
all 12335
all 12336
imp 12337 2184
imp 12338 89
imp 12339 89
imp 1966 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
+ 720 2078
= 184 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 2303
all 12354
all 12355
+ 542 591
s 12357
* 12358 5
s 12359
= 2328 12360
imp 12361 89
all 12362
imp 12363 89
* 1 12360
+ 12365 2326
= 17 12366
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
imp 12364 12371
imp 12372 89
imp 12373 89
imp 12356 12374
imp 12375 89
imp 12376 89
imp 1966 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12348 12385
all 12386
imp 2359 12387
all 12388
imp 1970 2215
all 12390
all 12391
imp 12392 2157
imp 12393 89
imp 12394 89
imp 1966 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
+ 549 0
= 184 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 2215
all 12409
all 12410
s 751
+ 12412 1
+ 394 0
s 12414
* 12415 5
s 12416
= 12413 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 751
= 17 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
imp 12430 89
imp 12411 12431
imp 12432 89
imp 12433 89
imp 1966 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12403 12442
all 12443
ind 2359
+ 720 0
= 184 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 2303
all 12451
all 12452
+ 542 0
s 12454
* 12455 5
s 12456
= 695 12457
imp 12458 89
all 12459
imp 12460 89
* 1 12457
+ 12462 127
= 17 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12461 12468
imp 12469 89
imp 12470 89
imp 12453 12471
imp 12472 89
imp 12473 89
imp 1966 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 1970 2303
all 12483
all 12484
imp 12485 2157
imp 12486 89
imp 12487 89
imp 1966 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 1203
spec 2170 127 3079
spec 12497 1 12498
mp 12403 12499 3079
subst 1205 1 51 12500 4309
spec 53 5 3079
subst 1424 51 1 12501 12502
subst 3192 59 5 12503 3197
imp 541 2303
all 12505
all 12506
= 6090 12077
imp 12508 89
all 12509
imp 12510 89
+ 12082 394
= 17 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12511 12517
imp 12518 89
imp 12519 89
imp 12507 12520
imp 12521 89
imp 12522 89
imp 1966 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
= 1 5696
add0 17
law 12533
refl 8550
law 12535
subst 12532 8550 17 12534 12536
subst 12531 17 8550 12537 3079
subst 12482 5 59 12504 12538
intro 12539
gen 12540
mp 12444 12445 12541
= 5 3284
imp 12543 89
imp 2454 12544
imp 12545 89
imp 12546 89
all 12547
= 184 2470
imp 12549 89
all 12550
imp 12551 89
imp 12552 2440
all 12553
all 12554
* 948 5
s 12556
= 695 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 127
= 17 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
imp 12570 89
imp 12555 12571
imp 12572 89
imp 12573 89
imp 1966 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
= 5 7243
imp 12583 89
imp 11773 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12582 12589
imp 2082 2692
all 12591
all 12592
imp 12593 2184
imp 12594 89
imp 12595 89
imp 1966 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
= 5 3266
imp 12605 89
imp 11005 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12604 12611
all 12612
spec 2256 142 3079
spec 12613 5 12614
spec 12590 1 12615
mp 12348 12616 3079
+ 896 2470
= 184 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 2440
all 12623
all 12624
s 3007
+ 12626 1
+ 549 593
s 12628
* 12629 5
s 12630
= 12627 12631
imp 12632 89
all 12633
imp 12634 89
* 1 12631
+ 12636 3007
= 17 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12635 12642
imp 12643 89
imp 12644 89
imp 12625 12645
imp 12646 89
imp 12647 89
imp 1966 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
+ 903 6425
= 184 12657
imp 12658 89
all 12659
imp 12660 89
imp 12661 2692
all 12662
all 12663
s 12349
* 12665 5
s 12666
= 695 12667
imp 12668 89
all 12669
imp 12670 89
* 1 12667
+ 12672 127
= 17 12673
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 12671 12678
imp 12679 89
imp 12680 89
imp 12664 12681
imp 12682 89
imp 12683 89
imp 1966 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
* 268 394
= 3744 1
* 127 3284
= 3728 1620
subst 1399 5 3284 3079 4491
refl 12695
law 12698
subst 12696 3284 5 12697 12699
* 1 2086
= 1 3728
= 3728 1
* 2246 394
spec 5095 394 5097
= 3744 7243
refl 12693
law 12707
subst 12706 268 2246 4040 12708
= 1 3744
spec 4672 394 4673
subst 12710 12693 12695 12711 12708
subst 12703 12693 12704 12709 12712
subst 12703 12704 12701 12705 12713
subst 12702 12695 12701 12714 12699
subst 12694 12704 12701 12705 12709
subst 12694 12701 12695 12715 12716
subst 12694 12695 163 12700 12717
imp 541 2692
all 12719
all 12720
* 3228 896
s 12722
+ 12723 1
= 12724 12077
imp 12725 89
all 12726
imp 12727 89
+ 12082 12722
= 17 12729
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 12728 12734
imp 12735 89
imp 12736 89
imp 12721 12737
imp 12738 89
imp 12739 89
imp 1966 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
s 148
+ 142 183
+ 394 127
s 12751
= 12752 1
+ 51 7896
+ 394 313
= 1 12755
= 12755 1
+ 51 17
+ 142 12758
+ 51 127
+ 394 12760
= 12761 1
+ 51 148
+ 51 12751
= 12764 246
spec 7343 17 7344
refl 12763
law 12767
subst 12765 148 7896 12766 12768
+ 394 246
+ 51 2518
= 12770 12771
spec 7586 51 7587
spec 12772 17 12773
subst 12762 12763 12754 12769 12774
= 12755 2518
= 313 1
spec 7630 51 7631
= 1 8510
= 8510 1
s 5696
= 12781 208
refl 8551
law 12783
subst 12782 8550 17 12534 12784
addS 17 0
law 12786
subst 12780 8551 183 12785 12787
refl 8486
law 12789
subst 12779 8486 183 12788 12790
subst 12777 8486 12758 12778 12791
refl 12750
law 12793
subst 12776 183 12758 12792 12794
subst 12757 12759 12754 12775 12795
subst 12756 12750 12754 12796 12794
+ 7896 51
+ 127 394
+ 12799 51
= 12800 1
+ 51 142
+ 17 12802
+ 127 246
+ 51 128
= 12804 12805
+ 142 8
+ 5 143
= 12807 12808
all 12809
spec 34 17 3079
spec 12810 51 12811
spec 12806 142 12812
+ 17 8523
+ 394 51
+ 127 12815
= 12816 128
spec 7343 51 7344
refl 12814
law 12819
subst 12817 8523 12802 12818 12820
+ 12799 1
+ 127 2518
= 12822 12823
= 8100 12807
all 12825
spec 23 17 3079
spec 12826 142 12827
spec 12824 51 12828
subst 12801 12814 12803 12821 12829
subst 12801 12803 12754 12813 12830
s 7896
= 1 12800
+ 7896 0
s 12834
+ 12799 0
s 12836
= 12837 208
add0 7896
law 12839
refl 12835
law 12841
subst 12838 12834 7896 12840 12842
addS 7896 0
law 12844
subst 12801 12835 12832 12843 12845
refl 12798
law 12847
subst 12833 12798 12832 12846 12848
= 12752 208
refl 12749
law 12851
subst 12850 148 7896 12766 12852
subst 12753 12832 12798 12849 12853
subst 12753 12798 12754 12831 12854
subst 12753 12754 12750 12797 12855
+ 896 549
= 184 12857
imp 12858 89
all 12859
imp 12860 89
imp 12861 2440
all 12862
all 12863
+ 549 394
s 12865
* 12866 5
s 12867
= 11975 12868
imp 12869 89
all 12870
imp 12871 89
* 1 12868
+ 12873 3223
= 17 12874
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 12872 12879
imp 12880 89
imp 12881 89
imp 12864 12882
imp 12883 89
imp 12884 89
imp 1966 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
+ 903 720
= 184 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 2692
all 12899
all 12900
s 2318
* 12902 5
s 12903
= 695 12904
imp 12905 89
all 12906
imp 12907 89
* 1 12904
+ 12909 127
= 17 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12908 12915
imp 12916 89
imp 12917 89
imp 12901 12918
imp 12919 89
imp 12920 89
imp 1966 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
s 12894
= 184 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 2692
all 12935
all 12936
s 7710
+ 12938 1
s 12902
* 12940 5
s 12941
= 12939 12942
imp 12943 89
all 12944
imp 12945 89
* 1 12942
+ 12947 7710
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12946 12953
imp 12954 89
imp 12955 89
imp 12937 12956
imp 12957 89
imp 12958 89
imp 1966 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12929 12967
imp 2082 10060
all 12969
all 12970
= 11658 2091
imp 12972 89
all 12973
imp 12974 89
+ 2096 11656
= 17 12976
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
imp 12975 12981
imp 12982 89
imp 12983 89
imp 12971 12984
imp 12985 89
imp 12986 89
imp 1966 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 11322 12995
all 12996
spec 2119 394 3079
spec 12997 148 12998
spec 12968 268 12999
= 12112 12904
imp 13001 89
all 13002
imp 13003 89
+ 12909 7209
= 17 13005
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 13004 13010
imp 13011 89
imp 13012 89
imp 12901 13013
imp 13014 89
imp 13015 89
imp 1966 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 11773 13024
spec 13025 1 3079
mp 2454 13026 3079
mp 12893 13000 13027
subst 12748 12749 12750 12856 13028
subst 12692 12693 163 12718 13029
intro 13030
mp 12543 3079 3079
intro 13032
intro 13033
mp 12545 3079 13034
intro 13035
dne 13036
mp 12543 13031 13037
intro 13038
mp 2454 3079 3079
intro 13040
intro 13041
mp 12545 3079 13042
intro 13043
dne 13044
mp 2454 13039 13045
intro 13046
mp 12546 13047 3079
mp 12656 3079 13048
intro 13049
gen 13050
mp 12548 12617 13051
intro 13052
dne 13053
intro 13054
gen 13055
intro 13056
gen 13057
mp 12389 12542 13058
intro 13059
gen 13060
gen 13061
gen 13062
mp 2364 12334 13063
intro 13064
imp 12552 2215
all 13066
all 13067
= 592 12557
imp 13069 89
all 13070
imp 13071 89
+ 12562 142
= 17 13073
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 13072 13078
imp 13079 89
imp 13080 89
imp 13068 13081
imp 13082 89
imp 13083 89
imp 1966 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 13068 12571
imp 13093 89
imp 13094 89
imp 1966 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 119
imp 13092 13104
all 13105
all 13106
imp 2285 13107
all 13108
imp 1970 2062
all 13110
all 13111
= 592 1953
imp 13113 89
all 13114
imp 13115 89
+ 1958 142
= 17 13117
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 13116 13122
imp 13123 89
imp 13124 89
imp 13112 13125
imp 13126 89
imp 13127 89
imp 1966 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13112 2157
imp 13137 89
imp 13138 89
imp 1966 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13147 119
imp 13136 13148
all 13149
all 13150
ind 2285
imp 12403 1203
spec 2170 17 3079
spec 13153 1 13154
mp 13147 13155 3079
subst 1205 1 51 13156 4309
spec 13153 5 13154
mp 13136 13158 3079
subst 768 51 1 13157 13159
intro 13160
intro 13161
gen 13162
gen 13163
mp 13151 13152 13164
imp 2371 2540
imp 13166 89
imp 13167 89
imp 1966 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
= 17 4037
imp 13177 89
imp 13176 13178
imp 13179 89
imp 13180 89
all 13181
imp 11398 2303
all 13183
all 13184
= 695 11405
imp 13186 89
all 13187
imp 13188 89
+ 11410 127
= 17 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
imp 13197 89
imp 13185 13198
imp 13199 89
imp 13200 89
imp 1966 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
imp 2497 12544
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13209 13214
imp 2082 2440
all 13216
all 13217
imp 13218 2184
imp 13219 89
imp 13220 89
imp 1966 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 2751 12584
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13229 13234
all 13235
spec 2256 127 3079
spec 13236 17 13237
spec 13215 5 13238
mp 13092 13239 3079
= 17 3284
imp 13241 89
imp 2497 13242
imp 13243 89
imp 13244 89
all 13245
= 592 11405
imp 13247 89
all 13248
imp 13249 89
+ 11410 142
= 17 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 13250 13256
imp 13257 89
imp 13258 89
imp 13185 13259
imp 13260 89
imp 13261 89
imp 1966 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 11442 2440
all 13271
all 13272
= 695 11450
imp 13274 89
all 13275
imp 13276 89
+ 11455 127
= 17 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 13277 13283
imp 13284 89
imp 13285 89
imp 13273 13286
imp 13287 89
imp 13288 89
imp 1966 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 11306 12584
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13297 13302
spec 12613 127 12614
spec 13303 5 13304
mp 13270 13305 3079
= 7220 1
mp 13241 3079 3079
intro 13308
intro 13309
mp 13243 3079 13310
intro 13311
dne 13312
subst 1501 17 3284 13313 6752
= 7220 7243
imp 2469 11126
imp 13316 89
imp 13317 89
imp 1966 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
= 6090 10087
imp 13327 89
all 13328
imp 13329 89
+ 10092 394
= 17 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13330 13336
imp 13337 89
imp 13338 89
imp 11295 13339
imp 13340 89
imp 13341 89
imp 1966 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 11306 768
imp 13350 13351
imp 11478 12040
imp 13353 89
imp 13354 89
imp 1966 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 11489 119
imp 13363 13364
all 13365
spec 13366 5 3079
spec 13352 1 13367
= 127 1971
imp 13369 89
imp 13326 13370
mp 13326 3079 3079
intro 13372
intro 13373
mp 13371 3079 13374
intro 13375
dne 13376
mp 13326 13368 13377
mp 2497 3079 3079
intro 13379
intro 13380
mp 13243 3079 13381
intro 13382
dne 13383
mp 2497 13378 13384
refl 1971
law 13386
subst 13315 5 1 13385 13387
subst 13307 3284 17 13314 13388
mp 13369 3079 3079
intro 13390
intro 13391
mp 13371 3079 13392
intro 13393
dne 13394
subst 8213 1971 17 13389 13395
mp 4141 3079 13396
intro 13397
gen 13398
mp 13246 13306 13399
intro 13400
dne 13401
mp 37 3079 13402
intro 13403
gen 13404
mp 13182 13240 13405
intro 13406
dne 13407
intro 13408
intro 13409
gen 13410
gen 13411
intro 13412
gen 13413
mp 13109 13165 13414
gen 13415
mp 2287 13065 13416
intro 13417
imp 13182 89
= 127 3284
imp 13420 89
imp 2497 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
s 6271
= 7 13427
imp 13428 89
all 13429
imp 13430 89
* 1 13427
+ 13432 5
= 127 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 13431 13438
imp 13439 89
imp 13440 89
all 13441
= 394 348
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 337 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
all 13452
spec 365 5 3079
spec 13453 1 13454
spec 363 127 13455
= 142 7243
imp 13457 89
imp 11306 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
spec 13461 1 3079
= 142 1959
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 1957 13469
imp 13470 89
= 542 348
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 337 13476
imp 13477 89
= 542 2295
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 2294 13483
imp 13484 89
imp 13478 13485
imp 2368 13486
all 13487
all 13488
= 184 2373
imp 13490 89
all 13491
imp 13492 89
+ 2378 17
= 142 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13493 13499
imp 13500 89
imp 13501 89
imp 13489 13502
imp 13503 89
imp 13504 89
imp 13471 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
spec 2495 17 3079
s 3848
= 846 13512
imp 13513 89
all 13514
imp 13515 89
* 1 13512
+ 13517 51
= 127 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 13516 13523
imp 13524 89
* 1974 142
s 13526
= 2202 13527
imp 13528 89
all 13529
imp 13530 89
* 1 13527
+ 13532 2200
= 394 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13531 13538
imp 13539 89
imp 2036 13540
imp 2199 13541
all 13542
all 13543
imp 13544 13441
imp 13545 89
imp 13546 89
imp 13525 13547
imp 13548 89
spec 13508 5 3079
mp 13525 3079 3079
= 695 6425
imp 13552 89
all 13553
imp 13554 89
= 7 414
imp 13556 89
all 13557
imp 13558 89
* 1 414
+ 13560 5
= 542 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13559 13566
imp 13567 89
* 1072 394
s 13569
= 2290 13570
imp 13571 89
all 13572
imp 13573 89
* 1 13570
+ 13575 2288
= 542 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13574 13581
imp 13582 89
imp 13568 13583
imp 13555 13584
* 1974 542
s 13586
= 2427 13587
imp 13588 89
all 13589
imp 13590 89
* 1 13587
+ 13592 2425
= 549 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
imp 558 13600
imp 11442 13601
all 13602
spec 13603 5 3079
spec 13585 1 13604
= 7830 2470
imp 13606 89
all 13607
imp 13608 89
= 7885 5
imp 13610 89
all 13611
imp 13612 89
imp 13613 5340
imp 4182 13614
spec 8581 542 8582
spec 13615 2078 13616
mp 2199 13617 3079
spec 117 542 3079
mp 13609 13618 13619
mp 12552 13605 13620
mp 2036 13621 3079
intro 13622
intro 13623
gen 13624
gen 13625
mp 13544 3079 13626
mp 13440 13627 3079
intro 13628
mp 13546 13551 13629
intro 13630
mp 13549 13550 13631
intro 13632
mp 13510 13511 13633
intro 13634
mp 2497 3079 13635
* 948 17
s 13637
= 2128 13638
imp 13639 89
all 13640
imp 13641 89
* 1 13638
+ 13643 2126
= 127 13644
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 13642 13649
imp 13650 89
= 592 13638
imp 13652 89
all 13653
imp 13654 89
+ 13643 142
= 127 13656
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 13655 13661
imp 13662 89
* 9557 127
s 13664
= 6090 13665
imp 13666 89
all 13667
imp 13668 89
* 1 13665
+ 13670 394
= 142 13671
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
imp 13669 13676
imp 13677 89
= 7 13665
imp 13679 89
all 13680
imp 13681 89
+ 13670 5
= 142 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13682 13688
imp 13689 89
imp 13690 8213
imp 13678 13691
* 9648 142
s 13693
= 184 13694
imp 13695 89
all 13696
imp 13697 89
* 1 13694
+ 13699 17
= 394 13700
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 13698 13705
imp 13706 89
= 7 13694
imp 13708 89
all 13709
imp 13710 89
+ 13699 5
= 394 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13711 13717
imp 13718 89
imp 13719 119
imp 13707 13720
all 13721
= 184 414
imp 13723 89
all 13724
imp 13725 89
+ 13560 17
= 542 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13726 13732
imp 13733 89
imp 13568 119
imp 13734 13735
all 13736
all 13737
= 549 492
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 490 13743
imp 13744 89
= 549 647
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 646 13750
imp 13751 89
imp 13752 119
imp 13745 13753
all 13754
all 13755
all 13756
spec 660 17 3079
spec 13757 5 13758
spec 13738 591 13759
spec 13722 127 13760
spec 13692 3284 13761
mp 13663 13762 3079
s 6290
= 7 13764
imp 13765 89
all 13766
imp 13767 89
* 1 13764
+ 13769 5
= 142 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13768 13775
imp 13776 89
= 2049 13665
imp 13778 89
all 13779
imp 13780 89
+ 13670 2047
= 142 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
imp 13777 13789
imp 6532 13790
imp 12552 13541
all 13792
spec 13793 142 3079
spec 13791 1 13794
mp 6528 13795 6571
mp 13440 13796 3079
mp 13651 13763 13797
mp 13420 13636 13798
intro 13799
mp 13423 13464 13800
intro 13801
mp 13463 3079 13802
intro 13803
gen 13804
mp 13442 13456 13805
intro 13806
dne 13807
intro 13808
mp 2183 3079 3079
intro 13810
intro 13811
mp 2185 3079 13812
intro 13813
dne 13814
mp 2183 13809 13815
intro 13816
mp 2085 3079 3079
intro 13818
intro 13819
mp 2185 3079 13820
intro 13821
dne 13822
mp 2085 13817 13823
intro 13824
mp 2186 3079 3079
intro 13826
intro 13827
mp 2188 3079 13828
intro 13829
dne 13830
mp 2186 13825 13831
intro 13832
mp 1966 3079 3079
intro 13834
intro 13835
mp 2188 3079 13836
intro 13837
dne 13838
mp 1966 13833 13839
intro 13840
mp 2189 13841 3079
mp 13426 3079 13842
intro 13843
gen 13844
mp 2191 3079 13845
intro 13846
dne 13847
mp 13419 3079 13848
intro 13849
gen 13850
mp 2194 3079 13851
intro 13852
dne 13853
intro 13854
gen 13855
gen 13856
gen 13857
mp 2257 13418 13858
intro 13859
= 17 51
= 592 13512
imp 13862 89
all 13863
imp 13864 89
+ 13517 142
= 127 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13865 13871
imp 13872 89
= 7 13512
imp 13874 89
all 13875
imp 13876 89
+ 13517 5
= 127 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13877 13883
imp 13884 89
imp 13885 4172
imp 13873 13886
* 51 127
s 13888
= 184 13889
imp 13890 89
all 13891
imp 13892 89
* 1 13889
+ 13894 17
= 142 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13893 13900
imp 13901 89
= 7 13889
imp 13903 89
all 13904
imp 13905 89
+ 13894 5
= 142 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13914 119
imp 13902 13915
all 13916
= 542 492
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 490 13922
imp 13923 89
= 542 647
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 646 13929
imp 13930 89
imp 13931 119
imp 13924 13932
all 13933
all 13934
all 13935
spec 660 5 3079
spec 13936 1 13937
spec 658 0 13938
spec 13917 17 13939
spec 13887 51 13940
mp 2156 13941 3079
mp 1966 13942 3079
intro 13943
mp 2156 3079 3079
intro 13945
intro 13946
mp 2158 3079 13947
intro 13948
dne 13949
mp 2156 13944 13950
intro 13951
mp 2144 3079 3079
intro 13953
intro 13954
mp 2158 3079 13955
intro 13956
dne 13957
mp 2144 13952 13958
intro 13959
mp 2159 3079 3079
intro 13961
intro 13962
mp 2161 3079 13963
intro 13964
dne 13965
mp 2159 13960 13966
intro 13967
mp 2161 3079 13836
intro 13969
dne 13970
mp 1966 13968 13971
intro 13972
mp 2162 13973 3079
mp 13861 3079 13974
intro 13975
gen 13976
mp 2164 3079 13977
intro 13978
dne 13979
mp 1201 3079 13980
intro 13981
gen 13982
mp 2167 3079 13983
intro 13984
dne 13985
intro 13986
gen 13987
gen 13988
mp 2171 13860 13989
intro 13990
imp 2195 89
all 13992
imp 13993 89
imp 2123 13994
all 13995
imp 2168 89
all 13997
imp 13998 89
ind 2123
spec 13997 51 3079
spec 2005 1 3079
mp 2005 14001 14002
intro 14003
mp 13999 14000 14004
imp 13103 89
all 14006
imp 14007 89
spec 14006 2552 3079
s 3257
+ 14010 1
= 14011 12557
imp 14012 89
all 14013
imp 14014 89
+ 12562 3257
= 17 14016
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 14015 14021
imp 14022 89
imp 14023 89
imp 13068 14024
imp 14025 89
imp 14026 89
imp 1966 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 2245 14035
s 7280
+ 14037 1
= 14038 2091
imp 14039 89
all 14040
imp 14041 89
+ 2096 7280
= 17 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 14042 14048
imp 14049 89
imp 14050 89
imp 12337 14051
imp 14052 89
imp 14053 89
imp 1966 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 2317 14062
all 14063
spec 2119 17 3079
spec 14064 5 14065
spec 14036 1 14066
mp 2077 14067 3079
mp 2116 14009 14068
intro 14069
mp 14008 3079 14070
intro 14071
gen 14072
mp 2122 3079 14073
intro 14074
dne 14075
intro 14076
gen 14077
mp 13996 14005 14078
gen 14079
mp 2125 13991 14080
intro 14081
s 3252
+ 14083 1
= 14084 12557
imp 14085 89
all 14086
imp 14087 89
+ 12562 3252
= 17 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14088 14094
imp 14095 89
imp 14096 89
imp 13068 14097
imp 14098 89
imp 14099 89
imp 1966 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
s 3725
+ 14109 1
= 14110 11405
imp 14111 89
all 14112
imp 14113 89
+ 11410 3725
= 17 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14114 14120
imp 14121 89
imp 14122 89
imp 13185 14123
imp 14124 89
imp 14125 89
imp 1966 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 1041 355
imp 11398 14135
all 14136
all 14137
imp 14138 89
imp 14122 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
imp 558 355
imp 11442 14147
all 14148
all 14149
imp 14150 89
imp 13285 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
= 896 722
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 719 14164
imp 14165 89
imp 14166 355
imp 713 14167
all 14168
all 14169
imp 14170 89
imp 709 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
all 14179
all 14180
spec 745 5 3079
spec 14181 1 14182
spec 743 313 14183
spec 14159 945 14184
* 542 720
s 14186
+ 14187 1
= 14188 11450
imp 14189 89
all 14190
imp 14191 89
+ 11455 14186
= 17 14193
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 14192 14198
imp 14199 89
imp 14200 89
imp 13273 14201
imp 14202 89
imp 14203 89
imp 1966 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 11500 2692
all 14213
all 14214
* 549 896
s 14216
+ 14217 1
= 14218 11506
imp 14219 89
all 14220
imp 14221 89
+ 11511 14216
= 17 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14222 14228
imp 14229 89
imp 14230 89
imp 14215 14231
imp 14232 89
imp 14233 89
imp 1966 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
= 127 1959
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 1957 14247
imp 14248 89
= 394 2432
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 2431 14254
imp 14255 89
imp 13449 14256
imp 11442 14257
all 14258
all 14259
= 127 14193
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
imp 14192 14265
imp 14266 89
imp 14267 89
imp 14260 14268
imp 14269 89
imp 14270 89
imp 14249 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
spec 14240 5 3079
spec 14274 1 3079
= 846 13889
imp 14279 89
all 14280
imp 14281 89
+ 13894 51
= 142 14283
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 14282 14288
imp 14289 89
= 246 2078
imp 14291 89
all 14292
imp 14293 89
= 246 2470
imp 14295 89
all 14296
imp 14297 89
= 7 863
imp 14299 89
all 14300
imp 14301 89
+ 868 5
= 394 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14302 14308
imp 14309 89
imp 14310 13885
imp 14298 14311
spec 14137 0 3079
spec 14312 51 14313
spec 250 394 3079
mp 14294 14314 14315
mp 14290 14316 3079
mp 1966 3079 14317
= 5 549
imp 14319 89
* 1974 394
s 14321
= 2290 14322
imp 14323 89
all 14324
imp 14325 89
* 1 14322
+ 14327 2288
= 542 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14326 14333
imp 14334 89
= 8892 6425
imp 14336 89
all 14337
imp 14338 89
= 1273 10174
imp 14340 89
all 14341
imp 14342 89
* 1072 542
s 14344
= 7 14345
imp 14346 89
all 14347
imp 14348 89
* 1 14345
+ 14350 5
= 549 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 14349 14356
imp 14357 89
* 1072 142
s 14359
= 7 14360
imp 14361 89
all 14362
imp 14363 89
* 1 14360
+ 14365 5
= 394 14366
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 14364 14371
imp 14372 89
imp 14358 14373
imp 14343 14374
imp 729 1041
imp 11500 14376
all 14377
spec 14378 6 3079
spec 14375 7603 14379
= 1273 6
imp 14381 89
all 14382
imp 14383 89
imp 5340 14384
spec 190 6 3079
spec 14385 549 14386
mp 2368 14387 3079
mp 14339 14380 14388
= 2427 14345
imp 14390 89
all 14391
imp 14392 89
+ 14350 2425
= 549 14394
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14393 14399
imp 14400 89
imp 1068 14401
imp 4202 14402
* 1974 549
s 14404
= 2679 14405
imp 14406 89
all 14407
imp 14408 89
* 1 14405
+ 14410 2677
= 720 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14409 14416
imp 14417 89
imp 729 14418
imp 10082 14419
all 14420
spec 14421 5 3079
spec 14403 1 14422
mp 2368 14423 3079
all 14378
imp 11558 2022
all 14426
all 14427
= 695 10174
imp 14429 89
all 14430
imp 14431 89
imp 654 1068
imp 14432 14433
imp 14428 14434
s 956
= 184 14436
imp 14437 89
all 14438
imp 14439 89
* 183 896
s 14441
= 7 14442
imp 14443 89
all 14444
imp 14445 89
* 1 14442
+ 14447 5
= 903 14448
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 14446 14453
imp 14454 89
imp 14455 729
imp 14440 14456
all 14457
all 14458
imp 1041 729
imp 11500 14460
imp 14459 14461
all 14462
* 183 903
s 14464
= 7 14465
imp 14466 89
all 14467
imp 14468 89
* 1 14465
+ 14470 5
= 949 14471
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 14469 14476
imp 14477 89
imp 14478 2021
imp 541 14479
all 14480
all 14481
imp 558 2021
imp 2029 14483
imp 14482 14484
all 14485
all 14486
* 183 949
s 14488
= 7 14489
imp 14490 89
all 14491
imp 14492 89
* 1 14489
+ 14494 5
= 956 14495
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 14493 14500
imp 14501 89
= 903 551
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 548 14507
imp 14508 89
imp 14502 14509
imp 541 14510
all 14511
all 14512
= 720 673
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 671 14518
imp 14519 89
imp 14520 14455
imp 2029 14521
imp 14513 14522
all 14523
all 14524
all 14525
imp 9364 558
imp 541 14527
all 14528
all 14529
imp 2036 14478
imp 2029 14531
imp 14530 14532
all 14533
all 14534
all 14535
all 14536
= 9368 2014
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 2012 14542
imp 14543 89
imp 14544 558
imp 541 14545
all 14546
all 14547
= 956 551
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 548 14553
imp 14554 89
imp 2036 14555
imp 2029 14556
imp 14548 14557
all 14558
all 14559
all 14560
all 14561
all 14562
spec 2045 394 3079
spec 14563 142 14564
spec 14537 127 14565
spec 14526 17 14566
spec 14487 2470 14567
spec 14463 5 14568
spec 14435 1 14569
mp 14425 14570 3079
mp 11398 14571 3079
mp 355 14572 3079
mp 1041 14424 14573
mp 14335 14389 14574
intro 14575
= 25 720
imp 14577 89
all 14578
imp 14579 89
imp 769 5340
imp 136 14581
spec 225 5 3079
spec 14582 549 14583
= 695 6
imp 14585 89
all 14586
imp 14587 89
imp 14588 136
spec 282 5 3079
spec 14589 549 14590
mp 11398 14591 3079
mp 14580 14584 14592
mp 14320 14593 3079
mp 2368 14576 14594
mp 2302 3079 14595
intro 14596
* 17 903
s 14598
+ 14599 1
* 9237 142
s 14601
= 14600 14602
imp 14603 89
all 14604
imp 14605 89
* 1 14602
+ 14607 14598
= 394 14608
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14606 14613
imp 14614 89
subst 1399 5 549 3079 4491
* 11562 142
s 14617
= 2427 14618
imp 14619 89
all 14620
imp 14621 89
* 1 14618
+ 14623 2425
= 394 14624
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 14622 14629
imp 14630 89
* 6425 127
s 14632
= 7 14633
imp 14634 89
all 14635
imp 14636 89
* 1 14633
+ 14638 5
= 142 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14637 14644
imp 14645 89
= 6155 14633
imp 14647 89
all 14648
imp 14649 89
+ 14638 549
= 142 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 14650 14656
imp 14657 89
* 10174 142
s 14659
= 6552 14660
imp 14661 89
all 14662
imp 14663 89
* 1 14660
+ 14665 720
= 394 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 14664 14671
imp 14672 89
= 7 14660
imp 14674 89
all 14675
imp 14676 89
+ 14665 5
= 394 14678
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 14677 14683
imp 14684 89
imp 14685 6188
imp 14673 14686
* 10266 394
s 14688
= 184 14689
imp 14690 89
all 14691
imp 14692 89
* 1 14689
+ 14694 17
= 542 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 14693 14700
imp 14701 89
= 7 14689
imp 14703 89
all 14704
imp 14705 89
+ 14694 5
= 542 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14706 14712
imp 14713 89
imp 14714 119
imp 14702 14715
all 14716
imp 1068 119
imp 891 14718
all 14719
all 14720
= 720 492
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 490 14726
imp 14727 89
= 720 647
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 646 14733
imp 14734 89
imp 14735 119
imp 14728 14736
all 14737
all 14738
all 14739
spec 660 127 3079
spec 14740 17 14741
spec 14721 549 14742
spec 14717 542 14743
spec 14687 1 14744
s 6426
= 6155 14746
imp 14747 89
all 14748
imp 14749 89
* 1 14746
+ 14751 549
= 542 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 14750 14757
imp 14758 89
= 6552 6425
imp 14760 89
all 14761
imp 14762 89
+ 10174 1
= 14764 10174
imp 14765 89
all 14766
imp 14767 89
* 10174 542
s 14769
= 7 14770
imp 14771 89
all 14772
imp 14773 89
* 1 14770
+ 14775 5
= 549 14776
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 14774 14781
imp 14782 89
imp 14783 14685
imp 14768 14784
spec 14378 549 3079
spec 14785 542 14786
spec 107 2470 3079
mp 14763 14787 14788
mp 14759 14789 3079
mp 14658 14745 14790
= 184 455
imp 14792 89
all 14793
imp 14794 89
* 1 455
+ 14796 17
= 394 14797
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
imp 14795 14802
imp 14803 89
subst 14804 5 549 3079 3079
mp 14646 14791 14805
subst 14631 542 1 14806 3079
subst 14615 549 5 14616 14807
mp 2302 3079 14808
intro 14809
mp 14320 14597 14810
intro 14811
dne 14812
intro 14813
intro 14814
gen 14815
gen 14816
mp 13185 3079 14817
mp 14122 14818 3079
intro 14819
mp 14125 14318 14820
intro 14821
mp 14128 14278 14822
intro 14823
mp 14276 14277 14824
intro 14825
intro 14826
mp 14138 3079 3079
intro 14828
intro 14829
mp 14140 3079 14830
intro 14831
dne 14832
mp 14138 14827 14833
intro 14834
mp 14122 3079 3079
intro 14836
intro 14837
mp 14140 3079 14838
intro 14839
dne 14840
mp 14122 14835 14841
intro 14842
mp 14141 14843 3079
mp 14242 3079 14844
intro 14845
gen 14846
mp 14143 3079 14847
intro 14848
dne 14849
mp 14212 3079 14850
intro 14851
gen 14852
mp 14146 14185 14853
intro 14854
dne 14855
intro 14856
mp 709 3079 3079
intro 14858
intro 14859
mp 2067 3079 14860
intro 14861
dne 14862
mp 709 14857 14863
intro 14864
mp 2065 3079 3079
intro 14866
intro 14867
mp 2067 3079 14868
intro 14869
dne 14870
mp 2065 14865 14871
intro 14872
mp 2068 3079 3079
intro 14874
intro 14875
mp 2070 3079 14876
intro 14877
dne 14878
mp 2068 14873 14879
intro 14880
mp 2070 3079 13836
intro 14882
dne 14883
mp 1966 14881 14884
intro 14885
mp 2071 14886 3079
mp 14134 3079 14887
intro 14888
gen 14889
mp 2073 3079 14890
intro 14891
dne 14892
mp 14108 3079 14893
intro 14894
gen 14895
mp 2076 3079 14896
intro 14897
dne 14898
intro 14899
gen 14900
gen 14901
gen 14902
mp 2120 14082 14903
intro 14904
imp 927 89
all 14906
imp 2021 89
all 14908
imp 14909 89
= 903 348
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 337 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
all 14920
spec 365 542 3079
spec 14921 394 14922
spec 14910 5 14923
= 184 914
imp 14925 89
all 14926
imp 14927 89
+ 919 17
= 720 14929
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 14928 14934
imp 14935 89
* 591 720
s 14937
= 7 14938
imp 14939 89
all 14940
imp 14941 89
* 1 14938
+ 14943 5
= 896 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14942 14949
imp 14950 89
= 7 2845
imp 14952 89
all 14953
imp 14954 89
+ 2850 5
= 549 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14955 14961
imp 14962 89
imp 14963 119
imp 2858 14964
= 184 9138
imp 14966 89
all 14967
imp 14968 89
+ 9143 17
= 720 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14969 14975
imp 14976 89
= 7 9138
imp 14978 89
all 14979
imp 14980 89
+ 9143 5
= 720 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14981 14987
imp 14988 89
imp 14989 119
imp 14977 14990
all 14991
= 7 1043
imp 14993 89
all 14994
imp 14995 89
+ 1048 5
= 896 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14996 15002
imp 15003 89
imp 15004 119
imp 1056 15005
all 15006
all 15007
= 903 492
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 490 15013
imp 15014 89
= 903 647
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 646 15020
imp 15021 89
imp 15022 119
imp 15015 15023
all 15024
all 15025
all 15026
spec 660 394 3079
spec 15027 142 15028
spec 15008 17 15029
spec 14992 1 15030
spec 14965 5 15031
imp 14951 14963
imp 9411 15033
imp 713 14456
all 15035
spec 15036 17 3079
spec 15034 1 15037
mp 9094 15038 3079
mp 927 15039 3079
mp 13568 15032 15040
mp 13734 15041 3079
subst 14951 1 5 15042 3079
mp 14936 3079 15043
intro 15044
gen 15045
mp 14907 14924 15046
intro 15047
dne 15048
intro 15049
intro 15050
intro 15051
gen 15052
gen 15053
gen 15054
gen 15055
gen 15056
gen 15057
gen 15058
mp 2046 14905 15059
intro 15060
= 51 1959
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 1957 15066
imp 15067 89
= 51 348
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 337 15073
imp 15074 89
s 3732
+ 15076 1
= 15077 1976
imp 15078 89
all 15079
imp 15080 89
+ 1981 3732
= 51 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 15081 15087
imp 15088 89
imp 15075 15089
imp 1970 15090
all 15091
all 15092
imp 15068 89
imp 15093 15094
imp 15095 89
imp 15096 89
imp 15068 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
spec 2003 51 3079
s 1233
= 846 15104
imp 15105 89
all 15106
imp 15107 89
* 1 15104
+ 15109 51
= 51 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15108 15115
imp 15116 89
* 183 51
s 15118
= 7 15119
imp 15120 89
all 15121
imp 15122 89
* 1 15119
+ 15124 5
= 51 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15123 15130
imp 15131 89
s 4759
+ 15133 1
* 1974 51
s 15135
= 15134 15136
imp 15137 89
all 15138
imp 15139 89
* 1 15136
+ 15141 4759
= 51 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 15140 15147
imp 15148 89
imp 15132 15149
imp 1970 15150
all 15151
all 15152
imp 15117 89
imp 15153 15154
imp 15155 89
imp 15156 89
imp 15117 15157
imp 15158 89
spec 15100 51 3079
+ 845 0
= 15161 15104
spec 15106 0 3079
= 15161 1
+ 51 51
= 1 15104
= 15104 1
= 1 15165
= 15165 1
+ 51 0
s 15170
= 15171 208
add0 51
law 15173
refl 15171
law 15175
subst 15172 15170 51 15174 15176
addS 51 0
law 15178
subst 15169 15171 845 15177 15179
refl 15165
law 15181
subst 15168 15165 845 15180 15182
= 15104 208
refl 15104
law 15185
subst 15184 1233 51 3836 15186
subst 15167 845 15165 15183 15187
subst 15166 15104 15165 15188 15186
+ 15165 0
add0 15165
law 15191
= 15161 4047
refl 15161
law 15194
subst 15193 845 15165 15183 15195
subst 15164 15190 15165 15192 15196
subst 15164 15165 15104 15189 15197
mp 15162 15163 15198
intro 15199
mp 15108 3079 15200
* 0 15104
+ 15202 51
= 51 15203
spec 15112 0 3079
= 1 15203
= 15203 1
+ 0 51
spec 3 51 3079
= 15203 8522
= 15202 1
* 0 15165
spec 49 15165 3079
= 15202 48
refl 15202
law 15215
subst 15214 15104 15165 15188 15216
subst 15211 15212 0 15213 15217
refl 15203
law 15219
subst 15210 15202 0 15218 15220
subst 15207 15208 51 15209 15221
subst 15206 15203 51 15222 15220
mp 15204 15205 15223
intro 15224
mp 15114 15201 15225
intro 15226
mp 15117 3079 15227
= 184 17
imp 15229 89
all 15230
imp 15231 89
spec 196 5 3079
= 2 17
imp 15234 89
all 15235
imp 15236 89
imp 112 5340
imp 9274 15238
spec 8581 0 8582
spec 15239 5 15240
mp 1970 15241 3079
spec 112 5 3079
mp 15237 15242 15243
mp 15232 15233 15244
intro 15245
dne 15246
intro 15247
intro 15248
gen 15249
gen 15250
mp 15153 3079 15251
mp 15117 15252 15227
intro 15253
mp 15156 15228 15254
intro 15255
mp 15159 15160 15256
intro 15257
mp 15102 15103 15258
intro 15259
gen 15260
mp 2006 15061 15261
intro 15262
= 127 208
imp 15264 89
all 15265
spec 213 17 3079
mp 523 6734 3079
mp 4110 15268 6753
intro 15269
mp 1760 15267 15270
= 3227 235
imp 15272 4141
spec 3237 5 3238
spec 15273 1 15274
= 268 70
= 3292 1
= 751 1
subst 15278 163 4759 5009 3079
= 1 751
refl 378
law 15281
subst 15280 378 929 5088 15282
subst 15277 378 4759 15279 15283
subst 15276 127 208 3079 15284
mp 237 15275 15285
mp 37 3079 15286
intro 15287
gen 15288
mp 15266 15271 15289
intro 15290
dne 15291
intro 15292
intro 15293
gen 15294
gen 15295
gen 15296
mp 1951 15263 15297
intro 15298
* 6 549
s 15300
= 6090 15301
imp 15302 89
all 15303
imp 15304 89
* 1 15301
+ 15306 394
= 720 15307
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 15305 15312
imp 15313 89
imp 15314 89
imp 453 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 2602 15320
imp 2021 15321
all 15322
imp 393 15323
all 15324
* 6 542
s 15326
= 592 15327
imp 15328 89
all 15329
imp 15330 89
* 1 15327
+ 15332 142
= 549 15333
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 15331 15338
imp 15339 89
imp 15340 89
imp 760 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 1154 15346
imp 9166 15347
spec 15324 17 3079
spec 107 17 3079
mp 5213 15349 15350
spec 15348 1 15351
mp 1068 15352 3079
mp 944 15353 3079
intro 15354
* 1974 720
s 15356
= 7 15357
imp 15358 89
all 15359
imp 15360 89
* 1 15357
+ 15362 5
= 896 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15361 15368
imp 15369 89
imp 317 15315
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 2602 15375
imp 15370 15376
all 15377
imp 786 15378
imp 15324 15379
all 15380
* 51 549
s 15382
= 7 15383
imp 15384 89
all 15385
imp 15386 89
* 1 15383
+ 15388 5
= 720 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 15387 15394
imp 15395 89
= 7 0
imp 15397 89
all 15398
imp 15399 89
imp 15400 15341
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 1154 15405
imp 15396 15406
all 15407
imp 4115 15408
ind 15324
= 268 51
imp 15411 89
all 15412
imp 15413 89
spec 1475 17 3079
mp 1867 15415 3079
= 846 15383
imp 15417 89
all 15418
imp 15419 89
+ 15388 51
= 720 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15420 15426
imp 15427 89
* 51 720
s 15429
= 184 15430
imp 15431 89
all 15432
imp 15433 89
* 1 15430
+ 15435 17
= 896 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15434 15441
imp 15442 89
= 7 15430
imp 15444 89
all 15445
imp 15446 89
+ 15435 5
= 896 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15447 15453
imp 15454 89
imp 15455 119
imp 15443 15456
= 184 9276
imp 15458 89
all 15459
imp 15460 89
+ 9281 17
= 903 15462
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 15461 15467
imp 15468 89
imp 9289 119
imp 15469 15470
all 15471
= 7 9096
imp 15473 89
all 15474
imp 15475 89
+ 9101 5
= 949 15477
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 15476 15482
imp 15483 89
imp 15484 119
imp 9109 15485
all 15486
all 15487
= 956 492
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 490 15493
imp 15494 89
= 956 647
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 646 15500
imp 15501 89
imp 15502 119
imp 15495 15503
all 15504
all 15505
all 15506
spec 660 549 3079
spec 15507 542 15508
spec 15488 0 15509
spec 15472 1 15510
spec 15457 51 15511
mp 15396 15512 3079
mp 15428 15513 3079
subst 2602 1 51 15514 3079
mp 15414 15416 15515
intro 15516
dne 15517
intro 15518
intro 15519
gen 15520
intro 15521
mp 15409 15410 15522
= 7 898
imp 15524 89
all 15525
imp 15526 89
+ 904 5
= 903 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15527 15533
imp 15534 89
imp 15535 89
all 15536
imp 14478 89
all 15538
imp 15539 89
= 956 348
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 337 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
all 15550
spec 365 720 3079
spec 15551 549 15552
spec 15540 5 15553
* 6 720
s 15555
= 6142 15556
imp 15557 89
all 15558
imp 15559 89
* 1 15556
+ 15561 542
= 896 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15560 15567
imp 15568 89
imp 15569 89
imp 5324 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 14951 89
all 15576
imp 14455 89
all 15578
imp 15579 89
= 949 348
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 337 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
all 15590
spec 365 549 3079
spec 15591 542 15592
spec 15580 17 15593
* 6 896
s 15595
= 6155 15596
imp 15597 89
all 15598
imp 15599 89
* 1 15596
+ 15601 549
= 903 15602
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 15600 15607
imp 15608 89
imp 15609 89
imp 8743 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
imp 760 15610
imp 15616 89
imp 15617 89
all 15618
= 184 9111
imp 15620 89
all 15621
imp 15622 89
+ 9116 17
= 949 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 15623 15629
imp 15630 89
* 6 903
s 15632
= 6552 15633
imp 15634 89
all 15635
imp 15636 89
* 1 15633
+ 15638 720
= 949 15639
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
imp 15637 15644
imp 15645 89
imp 15646 89
imp 3329 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 3461 15652
imp 9346 15653
= 143 549
imp 15655 89
all 15656
imp 15657 89
= 143 591
imp 15659 89
all 15660
imp 15661 89
= 2518 593
imp 15663 89
all 15664
imp 15665 89
imp 6247 8192
imp 15666 15667
imp 123 6054
imp 10207 15669
all 15670
spec 140 127 3079
spec 15671 313 15672
spec 15668 542 15673
spec 117 127 3079
mp 15662 15674 15675
mp 4165 15676 3079
mp 15658 3079 15677
spec 15654 5 15678
mp 15631 15679 3079
= 2719 1069
imp 15681 89
all 15682
imp 15683 89
imp 2763 3137
imp 15684 15685
imp 15685 15684
imp 15687 89
imp 15686 15688
= 1 549
imp 1204 15690
imp 4872 15691
all 15692
imp 15693 89
imp 10044 15694
imp 15695 89
= 3265 69
imp 15697 89
all 15698
imp 15699 89
imp 10698 3461
imp 15700 15701
imp 15701 15700
imp 15703 89
imp 15702 15704
imp 15705 89
imp 15696 15706
= 59 896
imp 15708 89
all 15709
imp 15710 89
= 1 720
imp 1204 15712
imp 15711 15713
all 15714
imp 15715 89
imp 10127 15716
imp 15717 89
= 5577 69
imp 15719 89
all 15720
imp 15721 89
imp 10980 10165
imp 15722 15723
imp 15723 15722
imp 15725 89
imp 15724 15726
imp 15727 89
imp 15718 15728
all 15729
spec 1877 394 3079
spec 15730 1 15731
spec 15707 5 15732
mp 2975 15733 3079
mp 15686 3079 3079
intro 15735
intro 15736
mp 15689 15734 15737
intro 15738
dne 15739
= 1 1069
= 695 9248
imp 15742 89
all 15743
imp 15744 89
+ 9253 127
= 949 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 15745 15751
imp 15752 89
= 1071 9248
imp 15754 89
all 15755
imp 15756 89
+ 9253 1069
= 949 15758
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
imp 15757 15763
imp 15764 89
s 929
+ 15766 1
= 15767 951
imp 15768 89
all 15769
imp 15770 89
+ 957 929
= 956 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15771 15777
imp 15778 89
= 7 951
imp 15780 89
all 15781
imp 15782 89
+ 957 5
= 956 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 15783 15789
imp 15790 89
imp 15791 3169
imp 15779 15792
= 184 9631
imp 15794 89
all 15795
imp 15796 89
+ 9636 17
= 9355 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15797 15803
imp 15804 89
imp 9644 119
imp 15805 15806
all 15807
* 313 9355
s 15809
= 184 15810
imp 15811 89
all 15812
imp 15813 89
* 1 15810
+ 15815 17
= 9368 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15814 15821
imp 15822 89
= 7 15810
imp 15824 89
all 15825
imp 15826 89
+ 15815 5
= 9368 15828
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15827 15833
imp 15834 89
imp 15835 119
imp 15823 15836
all 15837
all 15838
= 9493 492
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 490 15844
imp 15845 89
= 9493 647
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 646 15851
imp 15852 89
imp 15853 119
imp 15846 15854
all 15855
all 15856
all 15857
spec 660 903 3079
spec 15858 896 15859
spec 15839 313 15860
spec 15808 64 15861
spec 15793 17 15862
= 6090 720
imp 15864 89
all 15865
imp 15866 89
* 593 896
s 15868
= 7 15869
imp 15870 89
all 15871
imp 15872 89
* 1 15869
+ 15874 5
= 903 15875
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 15873 15880
imp 15881 89
= 15134 951
imp 15883 89
all 15884
imp 15885 89
+ 957 4759
= 956 15887
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 15886 15892
imp 15893 89
imp 15882 15894
imp 9729 15895
imp 15867 15896
= 6142 896
imp 15898 89
all 15899
imp 15900 89
* 2078 903
s 15902
= 7 15903
imp 15904 89
all 15905
imp 15906 89
* 1 15903
+ 15908 5
= 949 15909
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15907 15914
imp 15915 89
= 1071 9631
imp 15917 89
all 15918
imp 15919 89
+ 9636 1069
= 9355 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15920 15926
imp 15927 89
imp 15916 15928
imp 9629 15929
imp 15901 15930
all 15931
= 695 903
imp 15933 89
all 15934
imp 15935 89
* 313 949
s 15937
= 7 15938
imp 15939 89
all 15940
imp 15941 89
* 1 15938
+ 15943 5
= 956 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15942 15949
imp 15950 89
* 1072 9355
s 15952
= 1071 15953
imp 15954 89
all 15955
imp 15956 89
* 1 15953
+ 15958 1069
= 9368 15959
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
imp 15957 15964
imp 15965 89
imp 15951 15966
imp 15823 15967
imp 15936 15968
all 15969
all 15970
spec 15971 127 3079
spec 15932 5 15972
spec 15897 1 15973
mp 4165 15974 3079
mp 15631 15975 3079
mp 14951 15976 3079
mp 15765 15863 15977
mp 15753 15978 3079
refl 64
law 15980
subst 15741 64 17 15979 15981
subst 3461 17 64 15982 3079
mp 15684 15740 15983
mp 2763 15984 3079
mp 3137 15680 15985
= 7 2078
imp 15987 89
all 15988
imp 15989 89
imp 15990 15647
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
spec 15993 1 3079
imp 6054 201
imp 713 15997
spec 5343 142 5344
spec 15998 591 15999
mp 760 16000 3079
spec 117 142 3079
mp 15666 16001 16002
mp 8743 3079 16003
mp 15609 16004 3079
intro 16005
mp 15612 15996 16006
intro 16007
intro 16008
mp 15609 3079 3079
intro 16010
intro 16011
mp 15616 3079 16012
intro 16013
dne 16014
mp 15609 16009 16015
intro 16016
mp 15616 3079 4262
intro 16018
dne 16019
mp 760 16017 16020
intro 16021
mp 15617 16022 3079
mp 15995 3079 16023
intro 16024
gen 16025
mp 15619 15986 16026
intro 16027
dne 16028
mp 15615 3079 16029
intro 16030
= 592 591
imp 16032 89
all 16033
imp 16034 89
= 6142 14938
imp 16036 89
all 16037
imp 16038 89
+ 14943 542
= 896 16040
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
imp 16039 16045
imp 16046 89
imp 16047 89
imp 16035 16048
imp 16049 89
spec 15613 127 3079
spec 107 313 3079
mp 16035 3079 16052
imp 2762 6059
imp 6059 2762
imp 16055 89
imp 16054 16056
= 542 1
imp 3461 16058
imp 16058 3461
imp 16060 89
imp 16059 16061
imp 16062 89
imp 1211 16063
imp 15696 16064
spec 1885 394 3079
spec 16065 1 16066
mp 2975 16067 3079
imp 15882 1211
imp 15867 16069
imp 14478 1211
imp 2466 16071
all 16072
spec 16073 127 3079
spec 16070 1 16074
mp 4165 16075 3079
mp 14951 16076 3079
mp 1211 16068 16077
mp 16054 3079 3079
intro 16079
intro 16080
mp 16057 16078 16081
intro 16082
dne 16083
mp 2762 16084 3079
subst 2969 394 1 16085 3553
subst 15882 1 394 16086 3079
mp 16047 16053 16087
intro 16088
mp 16050 16051 16089
intro 16090
mp 15615 3079 16091
intro 16092
mp 2763 16031 16093
intro 16094
dne 16095
mp 15615 3079 16096
intro 16097
gen 16098
mp 15577 15594 16099
intro 16100
dne 16101
mp 15575 3079 16102
intro 16103
gen 16104
mp 15537 15554 16105
intro 16106
dne 16107
intro 16108
intro 16109
gen 16110
intro 16111
intro 16112
gen 16113
mp 15381 15523 16114
mp 15325 15355 16115
intro 16116
intro 16117
intro 16118
intro 16119
intro 16120
intro 16121
gen 16122
gen 16123
gen 16124
gen 16125
gen 16126
gen 16127
gen 16128
mp 1945 15299 16129
intro 16130
mp 1208 3079 3079
intro 16132
intro 16133
mp 1210 3079 16134
intro 16135
dne 16136
spec 1207 5 16137
mp 944 16138 3079
mp 1202 16139 4494
intro 16140
mp 1879 3079 16141
mp 1808 16142 4711
intro 16143
intro 16144
intro 16145
gen 16146
gen 16147
mp 1886 16131 16148
intro 16149
imp 276 1154
imp 1154 276
imp 16152 89
imp 16151 16153
all 4527
imp 4352 298
imp 298 4352
imp 16157 89
imp 16156 16158
imp 16159 89
imp 4338 16160
all 16161
spec 1856 5 3079
spec 16162 1 16163
spec 1854 17 16164
mp 3050 3079 3079
intro 16166
intro 16167
mp 3052 3079 16168
intro 16169
dne 16170
spec 3049 1 16171
mp 527 16172 3079
mp 1204 16173 3079
subst 527 1 127 16174 3079
mp 1645 3079 16175
intro 16176
dne 16177
intro 16178
intro 16179
gen 16180
mp 16155 16165 16181
mp 16151 3079 3079
intro 16183
intro 16184
mp 16154 16182 16185
intro 16186
dne 16187
mp 276 16188 3079
intro 16189
intro 16190
mp 1870 3079 16191
= 1620 69
imp 16193 89
all 16194
imp 16195 89
imp 3098 16196
= 1588 69
imp 16198 89
all 16199
imp 16200 89
imp 2564 16201
all 16202
spec 279 17 3079
spec 16203 1 16204
spec 16197 5 16205
mp 1868 3079 3079
mp 1154 16206 16207
subst 2602 64 59 3198 16208
mp 276 3079 16209
intro 16210
= 1620 163
imp 16212 89
all 16213
imp 16214 89
imp 1645 16215
spec 16203 5 16204
spec 16216 1 16217
mp 272 16218 3079
mp 276 3079 16219
intro 16220
mp 1868 16211 16221
intro 16222
dne 16223
intro 16224
mp 1871 16192 16225
intro 16226
intro 16227
gen 16228
gen 16229
gen 16230
mp 1878 16150 16231
intro 16232
mp 1848 4362 3079
mp 4335 16234 4388
intro 16235
dne 16236
mp 1799 16237 4395
intro 16238
mp 1849 3079 16239
= 1 378
subst 16241 69 1069 4394 5874
= 70 163
imp 16243 89
all 16244
imp 16245 89
imp 2786 16246
spec 278 5 4642
spec 16247 17 16248
mp 298 16249 3079
subst 944 1069 69 16242 16250
intro 16251
mp 1850 16240 16252
intro 16253
intro 16254
gen 16255
gen 16256
gen 16257
mp 1857 16233 16258
intro 16259
mp 1845 16260 4652
intro 16261
mp 1829 16262 4707
intro 16263
mp 1810 16264 4713
intro 16265
mp 1807 16266 4967
intro 16267
mp 1765 16268 5063
intro 16269
mp 1759 16270 5167
intro 16271
mp 1750 16272 5238
intro 16273
mp 1748 16274 5504
intro 16275
mp 1741 16276 5658
intro 16277
mp 1712 16278 5828
intro 16279
mp 1700 16280 5892
intro 16281
mp 1694 16282 5988
intro 16283
mp 1687 16284 6731
intro 16285
mp 1677 16286 7108
intro 16287
mp 1654 16288 7165
intro 16289
mp 1651 16290 7459
intro 16291
mp 1641 16292 7489
intro 16293
mp 1618 16294 7965
intro 16295
mp 1585 16296 8040
intro 16297
mp 1573 16298 8072
intro 16299
mp 1568 16300 8430
intro 16301
mp 1559 16302 8483
intro 16303
mp 1537 16304 8681
intro 16305
mp 1519 16306 8701
intro 16307
mp 1500 16308 8805
intro 16309
mp 1491 16310 9039
intro 16311
mp 1481 16312 9047
intro 16313
spec 4480 1 4481
mp 1210 3079 9930
intro 16316
dne 16317
mp 1120 16315 16318
subst 1205 1 51 3079 4309
mp 3831 16319 16320
intro 16321
spec 1472 1 3079
mp 1471 16323 3079
mp 1203 16322 16324
intro 16325
intro 16326
gen 16327
mp 1476 16314 16328
intro 16329
spec 1466 1 3079
spec 1465 51 16331
mp 1471 16332 3079
mp 97 16333 4693
intro 16334
gen 16335
mp 1473 16330 16336
intro 16337
imp 294 768
imp 136 16339
spec 229 5 3079
spec 16340 1 16341
imp 207 136
imp 1154 16343
spec 1347 5 3079
spec 16344 1 16345
mp 944 16346 3079
mp 207 16347 3079
mp 123 16342 16348
spec 1347 1 3079
spec 1346 5 16350
mp 298 16351 3079
mp 1340 16352 3079
mp 219 16349 16353
mp 119 3079 16354
intro 16355
subst 119 0 5 4947 3079
intro 16357
= 48 17
imp 16359 89
all 16360
imp 16361 89
spec 1338 5 3079
subst 446 1 0 3079 3079
mp 16362 16363 16364
mp 781 16358 16365
subst 1205 1 5 16366 4309
mp 119 3079 16367
intro 16368
mp 207 16356 16369
intro 16370
dne 16371
mp 119 3079 16372
intro 16373
subst 768 0 1 6716 3079
intro 16375
spec 1338 1 3079
subst 298 5 0 3079 3079
mp 1337 16377 16378
mp 206 16376 16379
mp 119 3079 16380
intro 16381
mp 1340 16374 16382
intro 16383
dne 16384
intro 16385
intro 16386
gen 16387
gen 16388
mp 1467 16338 16389
intro 16390
spec 1453 1 3079
mp 1450 3079 3079
intro 16393
intro 16394
mp 1452 16392 16395
intro 16396
dne 16397
imp 1154 944
imp 2786 16399
spec 1157 5 9878
spec 16400 17 16401
mp 298 16402 3079
mp 2786 16403 3079
mp 446 9981 16404
intro 16405
intro 16406
intro 16407
gen 16408
mp 1445 9928 16409
intro 16410
mp 1448 16398 16411
intro 16412
mp 1417 3079 3079
intro 16414
intro 16415
mp 1456 3079 16416
intro 16417
dne 16418
mp 1417 16413 16419
intro 16420
mp 1456 3079 8441
intro 16422
dne 16423
mp 298 16421 16424
intro 16425
mp 1457 3079 3079
intro 16427
intro 16428
mp 1459 3079 16429
intro 16430
dne 16431
mp 1457 16426 16432
intro 16433
mp 1459 3079 9930
intro 16435
dne 16436
mp 1120 16434 16437
intro 16438
mp 1460 16439 3079
intro 16440
gen 16441
gen 16442
mp 1463 16391 16443
intro 16444
mp 1120 3079 16318
spec 1225 1 3079
spec 1224 5 16447
mp 298 16448 3079
mp 1120 16449 3079
mp 409 16450 3079
mp 1405 16451 3079
intro 16452
intro 16453
intro 16454
gen 16455
mp 1445 16446 16456
intro 16457
intro 16458
mp 1449 3079 16459
spec 1359 1 3079
mp 1120 16461 3079
mp 1212 16462 3079
spec 1429 1 3079
mp 1120 16464 3079
mp 409 16465 3079
mp 298 16466 3079
intro 16467
mp 409 3079 3079
intro 16469
intro 16470
mp 1350 3079 16471
intro 16472
dne 16473
mp 409 16468 16474
intro 16475
mp 1350 3079 9930
intro 16477
dne 16478
mp 1120 16476 16479
intro 16480
mp 1351 3079 3079
intro 16482
intro 16483
mp 1353 3079 16484
intro 16485
dne 16486
mp 1351 16481 16487
intro 16488
mp 1353 3079 8441
intro 16490
dne 16491
mp 298 16489 16492
intro 16493
mp 1354 16494 3079
mp 89 3079 16495
intro 16496
gen 16497
mp 1356 16463 16498
intro 16499
dne 16500
intro 16501
dne 16502
intro 16503
mp 1445 3079 3079
intro 16505
intro 16506
mp 1447 3079 16507
intro 16508
dne 16509
mp 1445 16504 16510
intro 16511
mp 1447 3079 9930
intro 16513
dne 16514
mp 1120 16512 16515
intro 16516
mp 1448 16517 3079
intro 16518
mp 1450 16460 16519
intro 16520
gen 16521
mp 1454 16445 16522
intro 16523
mp 1427 3079 4496
spec 1224 17 16447
mp 446 16526 3079
mp 1120 16527 3079
mp 453 16528 3079
= 695 1361
imp 16530 89
all 16531
imp 16532 89
= 592 369
imp 16534 89
all 16535
imp 16536 89
imp 409 2807
imp 1120 16538
all 16539
imp 16540 3053
imp 16537 16541
imp 1120 16542
imp 2598 16543
spec 1422 17 3079
spec 16544 5 16545
mp 1861 16546 3079
mp 1221 16547 3079
mp 16533 16548 3079
mp 2790 16549 3079
mp 1867 16529 16550
intro 16551
intro 16552
intro 16553
gen 16554
mp 1430 16525 16555
intro 16556
mp 1433 4483 16557
intro 16558
intro 16559
intro 16560
intro 16561
intro 16562
gen 16563
gen 16564
mp 1442 16524 16565
intro 16566
spec 3535 1 3540
mp 3533 16568 3542
mp 1120 16569 3079
mp 259 8704 16570
imp 219 2787
imp 1120 16572
all 16573
= 592 1243
imp 16575 89
all 16576
imp 16577 89
imp 219 2807
imp 1120 16579
all 16580
imp 16581 3053
imp 16578 16582
imp 2598 16583
spec 1409 17 3079
spec 16584 1 16585
mp 1861 16586 3079
subst 16537 5 208 3079 3079
mp 1374 16587 16588
imp 786 2807
imp 1120 16590
spec 16591 1 3079
mp 1120 16592 3079
subst 1501 17 6 3079 6752
spec 190 1 3079
spec 189 5 16595
mp 219 16596 3079
subst 201 6 17 16594 16597
mp 453 16593 16598
intro 16599
intro 16600
gen 16601
mp 16574 16589 16602
mp 1867 3079 16603
intro 16604
gen 16605
mp 211 16571 16606
intro 16607
dne 16608
intro 16609
intro 16610
intro 16611
intro 16612
gen 16613
gen 16614
mp 1423 16567 16615
intro 16616
= 1249 142
imp 16618 89
all 16619
imp 16620 89
imp 16578 89
imp 16621 16622
imp 16623 89
imp 16624 123
all 16625
imp 16626 1170
imp 1120 16627
all 16628
imp 16629 89
imp 1221 16630
imp 16631 89
imp 1405 16632
imp 16632 1405
imp 16634 89
imp 16633 16635
spec 1394 5 3079
mp 16634 3079 3079
intro 16638
intro 16639
mp 16636 16637 16640
intro 16641
dne 16642
imp 294 2787
imp 1120 16644
spec 16645 1 3079
mp 1120 16646 3079
imp 5340 89
imp 16648 294
spec 1162 5 3079
spec 16649 1 16650
imp 16624 89
all 16652
spec 1289 17 3079
= 592 142
imp 16655 89
all 16656
imp 16657 89
spec 196 127 3079
* 313 313
+ 16660 1
= 16661 142
imp 16662 89
all 16663
imp 16664 89
= 592 16660
imp 16666 89
all 16667
imp 16668 89
* 591 591
= 6090 16670
imp 16671 89
all 16672
imp 16673 89
+ 16670 1
= 16675 5
imp 16676 89
all 16677
imp 16678 89
imp 16679 6247
imp 16674 16680
= 6142 17
imp 16682 89
all 16683
imp 16684 89
imp 123 9530
imp 16685 16686
all 16687
* 183 183
spec 140 313 3079
spec 16688 16689 16690
spec 16681 127 16691
mp 16669 16692 3079
= 16661 369
imp 16694 89
all 16695
imp 16696 89
= 16675 1361
imp 16698 89
all 16699
imp 16700 89
= 1362 5
imp 16702 89
all 16703
imp 16704 89
imp 16705 16679
imp 16701 16706
* 593 593
+ 16708 1
= 16709 17
imp 16710 89
all 16711
imp 16712 89
= 16709 5
imp 16714 89
all 16715
imp 16716 89
imp 123 16717
imp 16713 16718
all 16719
* 1 1
spec 140 16689 3079
spec 16720 16721 16722
spec 16707 127 16723
= 16675 69
imp 16725 89
all 16726
imp 16727 89
imp 6006 16728
imp 8578 16729
= 6090 127
imp 16731 89
all 16732
imp 16733 89
= 6393 163
imp 16735 89
all 16736
imp 16737 89
imp 123 16738
imp 16734 16739
all 16740
= 6142 127
imp 16742 89
all 16743
imp 16744 89
= 6464 163
imp 16746 89
all 16747
imp 16748 89
imp 123 16749
imp 16745 16750
all 16751
all 16752
spec 172 183 3079
spec 16753 1 16754
spec 16741 183 16755
spec 16730 1 16756
imp 136 6006
imp 1294 16758
spec 9315 5 9316
spec 16759 1 16760
mp 5336 16761 3079
= 1249 394
imp 16763 89
all 16764
imp 16765 89
= 6090 1243
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
imp 16766 16771
imp 16772 89
imp 16773 136
spec 16774 1 3079
mp 16624 16775 3079
mp 123 16762 16776
mp 5340 16757 16777
mp 5340 16778 16777
mp 16697 16724 16779
mp 16621 3079 3079
intro 16781
intro 16782
mp 16623 3079 16783
intro 16784
dne 16785
mp 16621 16780 16786
mp 16665 16693 16787
mp 16658 16659 16788
mp 89 3079 16789
intro 16790
gen 16791
mp 16653 16654 16792
intro 16793
dne 16794
intro 16795
mp 1160 16651 16796
mp 219 16647 16797
mp 446 16798 3079
intro 16799
intro 16800
intro 16801
gen 16802
mp 16629 4483 16803
intro 16804
mp 16632 16643 16805
intro 16806
intro 16807
intro 16808
gen 16809
gen 16810
mp 1410 16617 16811
intro 16812
imp 1377 89
all 16814
spec 1289 5 3079
imp 5340 1212
imp 1861 16817
imp 1154 16818
spec 1225 5 3079
spec 16819 17 16820
mp 2786 16821 3079
mp 1221 16822 3079
spec 8574 17 8583
imp 136 14588
spec 190 5 3079
spec 16825 1 16826
imp 16624 136
spec 16828 1 3079
mp 1377 16829 3079
mp 123 16827 16830
mp 188 16824 16831
imp 16624 786
spec 1319 17 3079
mp 1861 3079 3079
intro 16835
intro 16836
mp 1866 3079 16837
intro 16838
dne 16839
mp 1861 16834 16840
spec 16833 1 16841
mp 1377 16842 3079
mp 453 16832 16843
mp 2029 16823 16844
mp 1867 16845 3079
mp 89 3079 16846
intro 16847
gen 16848
mp 16815 16816 16849
intro 16850
dne 16851
intro 16852
intro 16853
intro 16854
gen 16855
mp 1386 16446 16856
intro 16857
intro 16858
mp 1390 3079 16859
imp 16773 123
all 16861
imp 16862 2787
imp 1120 16863
spec 16864 1 3079
imp 4479 1120
imp 259 16866
spec 225 51 3079
spec 16867 1 16868
spec 1343 1 3079
spec 1342 17 16870
subst 3169 59 17 3079 3198
mp 3167 3168 16872
intro 16873
mp 446 16871 16874
spec 3535 17 3540
mp 3533 16876 3542
mp 1861 16877 3079
mp 523 6734 16878
mp 4110 16879 6753
intro 16880
mp 1760 16875 16881
mp 206 16882 6653
intro 16883
mp 3505 6652 16884
mp 259 16869 16885
imp 5340 769
spec 204 5 3079
spec 16887 17 16888
mp 2029 16889 3079
subst 1424 51 1 16320 12502
subst 3192 59 5 16891 3197
subst 768 59 17 3079 16892
mp 1714 16890 16893
intro 16894
refl 51
law 16896
subst 1203 51 1 3079 16897
mp 1203 16895 16898
intro 16899
mp 4479 16886 16900
mp 1120 16865 16901
= 1362 142
imp 16903 89
all 16904
imp 16905 89
* 127 127
+ 16907 1
= 16908 394
imp 16909 89
all 16910
imp 16911 89
imp 16912 16774
= 1362 542
imp 16914 89
all 16915
imp 16916 89
= 1249 542
imp 16918 89
all 16919
imp 16920 89
= 6142 1243
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 16921 16926
imp 16927 89
imp 16928 123
imp 16917 16929
all 16930
spec 1381 127 3079
spec 16931 5 16932
spec 16913 1 16933
all 789
imp 16935 89
= 1362 378
imp 16937 89
all 16938
imp 16939 89
= 16908 751
imp 16941 89
all 16942
imp 16943 89
= 2980 5
imp 16945 89
all 16946
imp 16947 89
= 16908 5
imp 16949 89
all 16950
imp 16951 89
imp 16948 16952
imp 16944 16953
* 142 142
+ 16955 1
= 16956 17
imp 16957 89
all 16958
imp 16959 89
= 16956 5
imp 16961 89
all 16962
imp 16963 89
imp 123 16964
imp 16960 16965
all 16966
spec 140 369 3079
spec 16967 69 16968
spec 16954 127 16969
= 128 142
imp 16971 89
all 16972
imp 16973 89
= 16908 761
imp 16975 89
all 16976
imp 16977 89
imp 136 16978
imp 16974 16979
= 162 1586
imp 16981 89
all 16982
imp 16983 89
imp 123 16984
imp 9582 16985
all 16986
= 4007 163
imp 16988 89
all 16989
imp 16990 89
imp 123 16991
imp 6050 16992
all 16993
all 16994
spec 172 5 3079
spec 16995 17 16996
spec 16987 5 16997
spec 16980 5 16998
imp 132 89
imp 665 89
imp 17001 393
spec 221 17 3079
spec 17002 5 17003
mp 17000 17004 3079
mp 405 16999 17005
mp 5209 17006 5235
mp 16940 16970 17007
imp 5871 16948
spec 125 69 3079
spec 17009 127 17010
mp 9882 17011 3079
mp 16936 17008 17012
mp 16906 16934 17013
mp 16624 17014 3079
intro 17015
gen 17016
mp 16626 16902 17017
mp 446 17018 16874
mp 89 3079 17019
intro 17020
all 16828
spec 16864 5 3079
mp 1221 17023 3079
= 16908 142
imp 17025 89
all 17026
imp 17027 89
= 16956 394
imp 17029 89
all 17030
imp 17031 89
imp 16773 665
imp 17032 17033
spec 16931 17 16932
spec 17034 1 17035
= 16908 378
imp 17037 89
all 17038
imp 17039 89
= 16956 751
imp 17041 89
all 17042
imp 17043 89
imp 16948 16964
imp 17044 17045
* 394 394
+ 17047 1
= 17048 17
imp 17049 89
all 17050
imp 17051 89
= 17048 5
imp 17053 89
all 17054
imp 17055 89
imp 123 17056
imp 17052 17057
all 17058
spec 140 1361 3079
spec 17059 69 17060
spec 17046 127 17061
= 143 142
imp 17063 89
all 17064
imp 17065 89
= 16956 761
imp 17067 89
all 17068
imp 17069 89
imp 665 17070
imp 17066 17071
= 4007 1586
imp 17073 89
all 17074
imp 17075 89
imp 123 17076
imp 8293 17077
all 17078
= 2669 127
imp 17080 89
all 17081
imp 17082 89
= 3945 163
imp 17084 89
all 17085
imp 17086 89
imp 123 17087
imp 17083 17088
all 17089
all 17090
spec 172 17 3079
spec 17091 17 17092
spec 17079 17 17093
spec 17072 5 17094
mp 5213 17095 15350
mp 132 17096 3079
mp 17040 17062 17097
mp 16936 17098 17012
mp 17028 17036 17099
mp 16624 17100 3079
intro 17101
gen 17102
mp 17022 17024 17103
mp 2786 17104 3079
mp 89 3079 17105
intro 17106
mp 215 17021 17107
intro 17108
dne 17109
mp 89 3079 17110
intro 17111
gen 17112
mp 297 3079 17113
intro 17114
dne 17115
intro 17116
mp 409 17117 16474
intro 17118
mp 1120 17119 16479
intro 17120
mp 1351 17121 16487
intro 17122
mp 298 17123 16492
intro 17124
mp 1354 17125 3079
mp 89 3079 17126
intro 17127
gen 17128
mp 1356 16463 17129
intro 17130
dne 17131
intro 17132
dne 17133
intro 17134
mp 1386 3079 3079
intro 17136
intro 17137
mp 1388 3079 17138
intro 17139
dne 17140
mp 1386 17135 17141
intro 17142
mp 1388 3079 9930
intro 17144
dne 17145
mp 1120 17143 17146
intro 17147
mp 1389 17148 3079
intro 17149
mp 1391 16860 17150
intro 17151
gen 17152
mp 1395 16813 17153
intro 17154
+ 1243 1
= 17156 127
imp 17157 89
all 17158
imp 17159 89
= 592 16689
imp 17161 89
all 17162
imp 17163 89
+ 16689 1
= 17165 5
imp 17166 89
all 17167
imp 17168 89
imp 17169 6006
imp 17164 17170
* 208 208
spec 9315 17172 9316
spec 17171 17 17173
mp 1374 3079 3079
intro 17175
intro 17176
mp 1376 3079 17177
intro 17178
dne 17179
mp 1374 17174 17180
= 17156 1361
imp 17182 89
all 17183
imp 17184 89
= 17165 16907
imp 17186 89
all 17187
imp 17188 89
imp 16952 17169
imp 17189 17190
= 16661 17
imp 17192 89
all 17193
imp 17194 89
= 16661 5
imp 17196 89
all 17197
imp 17198 89
imp 123 17199
imp 17195 17200
all 17201
spec 140 17172 3079
spec 17202 369 17203
spec 17191 17 17204
= 17165 163
imp 17206 89
all 17207
imp 17208 89
imp 201 17209
imp 2029 17210
* 313 17
+ 17212 1
= 17213 761
imp 17214 89
all 17215
imp 17216 89
imp 123 17217
imp 9094 17218
all 17219
* 591 17
+ 17221 1
= 17222 163
imp 17223 89
all 17224
imp 17225 89
imp 123 17226
imp 1294 17227
all 17228
all 17229
spec 172 208 3079
spec 17230 5 17231
spec 17220 208 17232
spec 17211 5 17233
mp 409 17234 3079
mp 409 17235 3079
mp 17185 17205 17236
mp 1366 17237 3079
mp 17160 17181 17238
mp 9301 9302 17239
intro 17240
mp 1349 9978 17241
intro 17242
intro 17243
gen 17244
gen 17245
gen 17246
mp 1382 17155 17247
intro 17248
spec 1332 1 3079
mp 1120 17250 3079
mp 1212 17251 3079
imp 453 89
imp 1120 17253
imp 17254 89
imp 17255 89
imp 446 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
spec 17259 1 3079
spec 1342 5 16870
mp 298 17263 3079
= 0 5
spec 3506 5 3507
spec 3535 5 3540
mp 3533 17267 3542
mp 1221 17268 3079
mp 255 17266 17269
mp 17265 17270 4947
intro 17271
mp 1340 17264 17272
mp 206 17273 6653
intro 17274
mp 3505 6652 17275
mp 259 16869 17276
mp 1203 3079 16898
intro 17278
mp 4479 17277 17279
mp 1120 3079 17280
mp 1340 16352 17272
mp 219 6618 17282
mp 1321 17283 3079
mp 409 17281 17284
intro 17285
mp 1351 8439 17286
intro 17287
mp 1354 17262 17288
intro 17289
intro 17290
mp 1321 3079 3079
intro 17292
intro 17293
mp 1323 3079 17294
intro 17295
dne 17296
mp 1321 17291 17297
intro 17298
mp 1204 3079 3079
intro 17300
intro 17301
mp 1323 3079 17302
intro 17303
dne 17304
mp 1204 17299 17305
intro 17306
mp 1324 3079 3079
intro 17308
intro 17309
mp 1326 3079 17310
intro 17311
dne 17312
mp 1324 17307 17313
intro 17314
mp 1326 3079 8441
intro 17316
dne 17317
mp 298 17315 17318
intro 17319
mp 1327 17320 3079
mp 17261 3079 17321
intro 17322
gen 17323
mp 1329 17252 17324
intro 17325
dne 17326
intro 17327
intro 17328
gen 17329
mp 1360 17249 17330
intro 17331
all 829
imp 17333 89
= 128 163
imp 17335 89
all 17336
imp 17337 89
= 143 161
imp 17339 89
all 17340
imp 17341 89
= 162 5
imp 17343 89
all 17344
imp 17345 89
imp 17346 665
imp 17342 17347
spec 9389 70 9390
spec 17348 5 17349
= 143 761
imp 17351 89
all 17352
imp 17353 89
imp 259 17354
spec 289 17 3079
spec 17355 1 17356
mp 259 17357 6656
mp 17338 17350 17358
imp 7129 17346
spec 125 70 3079
spec 17360 5 17361
mp 839 17362 3079
mp 17334 17359 17363
intro 17364
= 163 268
subst 17366 1 0 3079 4628
subst 7129 5685 0 5701 17367
subst 768 70 0 17368 7142
mp 781 3079 17369
intro 17370
mp 207 17365 17371
mp 132 3079 17372
intro 17373
gen 17374
mp 943 3079 17375
intro 17376
dne 17377
intro 17378
intro 17379
gen 17380
gen 17381
mp 1348 17332 17382
intro 17383
mp 206 3079 16379
intro 17385
intro 17386
intro 17387
gen 17388
gen 17389
mp 1344 17384 17390
intro 17391
subst 4077 48 5 3079 4074
subst 768 48 0 4078 17393
mp 781 3079 17394
intro 17395
gen 17396
mp 1336 3079 17397
intro 17398
dne 17399
intro 17400
gen 17401
mp 1339 17392 17402
intro 17403
imp 3032 89
imp 1204 17405
imp 17406 89
imp 17407 89
imp 446 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
spec 17411 1 3079
mp 1321 17300 3079
intro 17415
mp 1324 8439 17416
intro 17417
mp 1327 17414 17418
intro 17419
mp 17413 3079 17420
intro 17421
dne 17422
intro 17423
intro 17424
gen 17425
mp 1208 9928 17426
intro 17427
mp 1211 3079 17428
intro 17429
dne 17430
intro 17431
intro 17432
gen 17433
mp 1333 17404 17434
intro 17435
imp 1377 453
imp 1861 17437
spec 1316 5 3079
spec 17438 1 17439
mp 1221 17440 3079
mp 1268 17441 3079
intro 17442
gen 17443
intro 17444
gen 17445
mp 1320 17436 17446
intro 17447
imp 302 453
spec 589 5 3079
spec 17449 1 17450
= 1362 17
imp 17452 89
all 17453
imp 17454 89
= 184 1361
imp 17456 89
all 17457
imp 17458 89
= 695 16907
imp 17460 89
all 17461
imp 17462 89
imp 16952 5340
imp 17463 17464
spec 8581 369 8582
spec 17465 5 17466
spec 1312 5 3079
mp 1221 17468 3079
mp 17459 17467 17469
= 1362 369
imp 17471 89
all 17472
imp 17473 89
= 16908 1361
imp 17475 89
all 17476
imp 17477 89
imp 16705 16952
imp 17478 17479
spec 16967 16721 16968
spec 17480 5 17481
= 16908 69
imp 17483 89
all 17484
imp 17485 89
imp 136 17486
imp 132 17487
spec 16995 1 16996
spec 170 5 17489
spec 17488 1 17490
mp 123 17491 3079
mp 123 17492 3079
mp 17474 17482 17493
mp 1261 3079 3079
intro 17495
intro 17496
mp 1267 3079 17497
intro 17498
dne 17499
mp 1261 17494 17500
mp 17455 17470 17501
mp 15232 15233 17502
intro 17503
mp 215 17451 17504
intro 17505
intro 17506
gen 17507
gen 17508
mp 1317 17448 17509
intro 17510
+ 1953 1
= 17512 369
imp 17513 89
all 17514
imp 17515 89
= 7 1953
imp 17517 89
all 17518
imp 17519 89
= 184 13512
imp 17521 89
all 17522
imp 17523 89
+ 13512 1
= 17525 5
imp 17526 89
all 17527
imp 17528 89
imp 17529 201
imp 17524 17530
s 55
spec 5343 17532 5344
spec 17531 16721 17533
= 208 17532
spec 8588 17532 8589
= 1 1953
= 1953 1
= 1953 208
spec 56 1 3079
refl 17532
law 17541
subst 17539 55 1 17540 17542
subst 17538 208 8522 8608 17543
subst 17538 8522 246 8593 17544
subst 17537 17532 246 17545 17542
subst 8587 246 17532 17546 8609
mp 17535 17536 17547
mp 17520 17534 17548
= 17525 1361
imp 17550 89
all 17551
imp 17552 89
imp 16705 17529
imp 17553 17554
+ 13889 1
= 17556 17
imp 17557 89
all 17558
imp 17559 89
= 17556 5
imp 17561 89
all 17562
imp 17563 89
imp 123 17564
imp 17560 17565
all 17566
spec 140 17532 3079
spec 17567 16721 17568
spec 17555 16721 17569
= 17525 69
imp 17571 89
all 17572
imp 17573 89
imp 123 17574
imp 255 17575
imp 1221 17576
= 17525 163
imp 17578 89
all 17579
imp 17580 89
imp 123 17581
imp 255 17582
imp 1861 17583
all 17584
all 17585
spec 1306 51 3079
spec 17586 1 17587
spec 17585 1 17588
spec 17577 1 17589
mp 1120 17590 3079
mp 259 17591 16570
spec 107 1 3079
mp 107 17592 17593
mp 17516 17570 17594
= 16721 16721
= 369 1
imp 17597 16705
spec 125 16721 3079
spec 17598 16721 17599
refl 16721
law 17601
mp 17596 17600 17602
mp 1253 17595 17603
mp 17516 17549 17604
intro 17605
gen 17606
mp 1313 17511 17607
intro 17608
= 1296 17221
imp 17610 89
all 17611
imp 17612 89
* 593 127
= 2328 17614
imp 17615 89
all 17616
imp 17617 89
+ 17614 1
= 17619 5
imp 17620 89
all 17621
imp 17622 89
= 2328 5
imp 17624 89
all 17625
imp 17626 89
imp 17623 17627
imp 17618 17628
= 12627 17
imp 17630 89
all 17631
imp 17632 89
= 12627 5
imp 17634 89
all 17635
imp 17636 89
imp 123 17637
imp 17633 17638
all 17639
s 163
spec 140 17641 3079
spec 17640 6095 17642
spec 17629 70 17643
+ 161 51
+ 17645 1
= 17646 17221
imp 17647 89
all 17648
imp 17649 89
= 1296 17645
imp 17651 89
all 17652
imp 17653 89
+ 2326 51
= 2328 17655
imp 17656 89
all 17657
imp 17658 89
+ 17655 1
= 17660 5
imp 17661 89
all 17662
imp 17663 89
imp 17664 17627
imp 17659 17665
+ 163 51
spec 17640 17667 17642
spec 17666 6095 17668
= 17641 17667
= 1295 1
imp 17671 17627
spec 125 17641 3079
spec 17672 17667 17673
+ 51 4759
= 1 17645
= 17645 1
+ 4759 51
+ 945 1
+ 1 945
= 17679 17680
spec 15 4759 3079
spec 17681 51 17682
= 17645 8522
refl 17667
law 17685
subst 17684 163 4759 5009 17686
subst 17677 17678 17675 17683 17687
subst 17676 17667 17675 17688 17686
+ 945 51
= 1 17690
= 17690 1
+ 4759 0
s 17693
+ 945 0
s 17695
= 17696 208
add0 4759
law 17698
refl 17694
law 17700
subst 17697 17693 4759 17699 17701
addS 4759 0
law 17703
subst 17692 17694 15133 17702 17704
refl 17678
law 17706
subst 17691 17678 15133 17705 17707
= 1295 208
refl 17641
law 17710
subst 17709 163 4759 5009 17711
subst 17671 15133 17678 17708 17712
subst 17671 17678 17675 17683 17713
subst 17671 17675 17667 17689 17714
mp 17670 17674 17715
mp 17654 17669 17716
+ 161 17
+ 17718 1
= 17719 17221
imp 17720 89
all 17721
imp 17722 89
= 17646 17718
imp 17724 89
all 17725
imp 17726 89
+ 2326 127
= 17660 17728
imp 17729 89
all 17730
imp 17731 89
+ 17728 1
= 17733 5
imp 17734 89
all 17735
imp 17736 89
imp 17737 17664
imp 17732 17738
+ 3007 51
+ 17740 1
= 17741 17
imp 17742 89
all 17743
imp 17744 89
= 17741 5
imp 17746 89
all 17747
imp 17748 89
imp 123 17749
imp 17745 17750
all 17751
+ 163 5
spec 140 17667 3079
spec 17752 17753 17754
spec 17739 6095 17755
= 162 161
imp 17757 89
all 17758
imp 17759 89
= 3418 2326
imp 17761 89
all 17762
imp 17763 89
+ 2326 5
= 17660 17765
imp 17766 89
all 17767
imp 17768 89
imp 259 17769
imp 17764 17770
+ 3007 1
= 17772 3007
imp 17773 89
all 17774
imp 17775 89
+ 3007 17
+ 17777 1
+ 3007 5
= 17778 17779
imp 17780 89
all 17781
imp 17782 89
imp 123 17783
imp 17776 17784
all 17785
+ 3012 1
= 17787 127
imp 17788 89
all 17789
imp 17790 89
+ 3012 17
+ 17792 1
= 17793 150
imp 17794 89
all 17795
imp 17796 89
imp 123 17797
imp 17791 17798
all 17799
all 17800
spec 159 163 3079
spec 17801 163 17802
spec 17786 51 17803
spec 17771 5 17804
spec 107 163 3079
mp 17760 17805 17806
mp 255 17807 3079
mp 17727 17756 17808
= 17753 6095
= 17718 1
imp 17811 17737
spec 125 17753 3079
spec 17812 6095 17813
+ 5 4759
= 1 17221
= 17221 1
* 12760 5
* 12802 17
= 17819 1
+ 1952 163
+ 3848 161
= 17822 1
+ 5 163
+ 17 161
= 17825 25
refl 17824
law 17827
subst 17826 163 4759 5009 17828
+ 1 161
= 17822 17830
spec 56 5 3079
refl 17821
law 17833
subst 17831 1952 5 17832 17834
subst 17823 17824 17815 17829 17835
* 12802 1
+ 55 1620
= 17837 17838
* 8544 1
+ 55 59
= 17840 17841
all 17842
spec 80 51 3079
spec 17843 127 17844
spec 17839 5 17845
subst 17820 17821 17815 17836 17846
= 17221 2552
= 591 1
spec 7228 51 7229
= 1 8523
= 8523 1
+ 142 0
s 17853
= 17854 208
refl 12781
law 17856
subst 17855 5696 127 5698 17857
addS 127 0
law 17859
subst 17852 12781 313 17858 17860
refl 8510
law 17862
subst 17851 8510 313 17861 17863
subst 17849 8510 12760 17850 17864
refl 6095
law 17866
subst 17848 313 12760 17865 17867
subst 17817 17818 17815 17847 17868
subst 17816 6095 17815 17869 17867
+ 4759 5
spec 17681 5 17682
= 17718 42
refl 17753
law 17874
subst 17873 163 4759 5009 17875
subst 17811 17871 17815 17872 17876
subst 17811 17815 6095 17870 17877
mp 17810 17814 17878
mp 17723 17809 17879
mp 17650 17717 17880
mp 17613 17644 17881
= 17619 761
imp 17883 89
all 17884
imp 17885 89
imp 136 17886
imp 9136 17887
= 6464 1586
imp 17889 89
all 17890
imp 17891 89
imp 123 17892
imp 9173 17893
all 17894
= 6544 163
imp 17896 89
all 17897
imp 17898 89
imp 123 17899
imp 11553 17900
all 17901
all 17902
spec 172 313 3079
spec 17903 17 17904
spec 17895 5 17905
spec 17888 1 17906
mp 1294 17907 3079
mp 123 17908 3079
mp 17226 17882 17909
intro 17910
intro 17911
intro 17912
gen 17913
gen 17914
gen 17915
gen 17916
mp 1307 17609 17917
intro 17918
= 1249 183
imp 17920 89
all 17921
imp 17922 89
= 8892 1243
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 17923 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
imp 1289 17933
all 17934
= 1249 0
imp 17936 89
all 17937
imp 17938 89
= 246 1243
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 17939 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
ind 1289
spec 17947 0 3079
mp 1240 17951 3079
intro 17952
mp 17949 17950 17953
= 1249 591
imp 17955 89
all 17956
imp 17957 89
+ 2089 1
= 17959 1243
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 17958 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 1377 17969
spec 1285 5 3079
spec 17970 1 17971
mp 1268 17972 3079
mp 1283 3079 17973
intro 17974
gen 17975
mp 1288 3079 17976
intro 17977
dne 17978
intro 17979
gen 17980
mp 17935 17954 17981
mp 1290 17919 17982
intro 17983
= 17156 183
imp 17985 89
all 17986
imp 17987 89
* 9237 9237
= 8892 17989
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
imp 17988 17994
imp 17995 89
spec 1281 208 3079
* 1974 1974
= 7 17998
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 17169 18003
imp 18004 89
= 8 16689
imp 18006 89
all 18007
imp 18008 89
= 1243 1
imp 18009 18010
imp 17169 18011
spec 229 17172 3079
spec 18012 6 18013
imp 8914 89
= 8 313
imp 18016 89
all 18017
imp 18018 89
imp 18015 18019
spec 1162 6 3079
spec 18020 17172 18021
mp 17928 18022 3079
mp 17988 18014 18023
mp 1265 3079 3079
intro 18025
intro 18026
mp 1267 3079 18027
intro 18028
dne 18029
mp 1265 18024 18030
spec 1256 208 3079
subst 18005 17172 6 18031 18032
mp 17996 17997 18033
intro 18034
mp 1283 3079 18035
intro 18036
spec 1281 1 3079
= 25 183
imp 18039 89
all 18040
imp 18041 89
imp 136 16705
imp 1366 18043
= 16908 17
imp 18045 89
all 18046
imp 18047 89
imp 123 16952
imp 18048 18049
all 18050
spec 140 16721 3079
spec 18051 5 18052
spec 18044 6 18053
mp 1261 18054 17500
spec 117 5 3079
mp 18042 18055 18056
mp 17923 3079 18057
mp 17927 18058 3079
intro 18059
mp 17930 18038 18060
intro 18061
mp 1283 3079 18062
intro 18063
mp 17928 18037 18064
intro 18065
dne 18066
intro 18067
gen 18068
gen 18069
mp 1286 17984 18070
intro 18071
spec 107 16721 3079
mp 1253 3079 18073
spec 1247 1 3079
mp 1247 18074 18075
intro 18076
gen 18077
mp 1257 18072 18078
intro 18079
s 16721
+ 1 1
+ 18081 18082
= 18083 17172
spec 1245 18082 3079
+ 5 5
+ 1241 18086
= 18087 1
+ 1 16721
+ 1 18089
+ 51 18090
= 1 1243
* 246 246
* 8544 8544
= 18094 1
+ 246 18089
+ 8544 1
+ 51 8
= 18097 18098
all 18099
spec 23 51 3079
spec 18100 1 18101
spec 18099 18089 18102
* 51 246
* 1 246
+ 18104 18105
* 51 8544
* 5 8544
+ 18107 18108
= 18109 1
+ 246 18105
+ 8544 18108
= 18112 18097
= 18108 1
+ 52 16721
* 5 51
+ 18116 369
+ 1 369
= 18117 18118
spec 53 1 3079
refl 18115
law 18121
subst 18119 52 1 18120 18122
* 5 246
+ 18116 59
= 18124 18125
spec 74 1 3079
spec 73 51 18127
spec 18126 1 18128
subst 18114 18115 18089 18123 18129
refl 18111
law 18131
subst 18113 18105 18089 18130 18132
+ 1 18108
= 18109 18134
= 18107 1
+ 1233 55
+ 1233 1952
= 18138 1
+ 51 55
+ 51 1952
= 18141 246
refl 18140
law 18143
subst 18142 55 1 17540 18144
+ 1 1952
= 18138 18146
refl 18137
law 18148
subst 18147 1233 51 3836 18149
subst 18139 18140 246 18145 18150
= 18104 18137
* 51 8
+ 1952 55
= 18153 18154
all 18155
spec 74 51 3079
spec 18156 51 18157
spec 18152 1 18158
subst 18136 18137 246 18151 18159
refl 18106
law 18161
subst 18135 18104 246 18160 18162
subst 18110 18111 18096 18133 18163
spec 17843 1 17844
spec 17842 246 18165
subst 18095 18106 18096 18164 18166
subst 18095 18096 18091 18103 18167
* 246 208
* 8544 6
= 18170 17840
refl 18169
law 18172
subst 18171 208 246 8609 18173
* 1 6
= 1243 18175
refl 17172
law 18177
subst 18176 208 246 8609 18178
subst 18010 18169 18093 18174 18179
subst 18010 18093 18091 18168 18180
subst 18092 17172 18091 18181 18178
+ 51 16721
+ 18183 18082
+ 51 369
+ 18185 18086
= 18186 1
+ 16721 18082
+ 51 18188
+ 369 18086
+ 51 18190
= 18191 246
= 18190 1
+ 16721 1
+ 1 18194
+ 369 5
+ 5 18196
= 18197 8
= 1249 18118
spec 15 16721 3079
spec 18199 1 18200
refl 18195
law 18202
subst 18198 18194 18089 18201 18203
+ 369 8
+ 5 1249
= 18205 18206
+ 1361 8
+ 5 1362
= 18208 18209
all 18210
spec 34 16721 3079
spec 18211 1 18212
spec 18207 1 18213
subst 18193 18195 18090 18204 18214
refl 18189
law 18216
subst 18192 18188 18090 18215 18217
+ 18185 1
+ 51 1249
= 18219 18220
spec 18100 16721 18101
spec 18221 18082 18222
subst 18187 18189 18091 18218 18223
+ 1 18086
= 18087 18225
= 1241 1
+ 16721 51
spec 18199 51 18200
+ 369 51
= 1 18230
= 18230 1
+ 16721 0
s 18233
+ 369 0
s 18235
= 18236 208
add0 16721
law 18238
refl 18234
law 18240
subst 18237 18233 16721 18239 18241
addS 16721 0
law 18243
subst 18232 18234 18081 18242 18244
refl 18228
law 18246
subst 18231 18228 18081 18245 18247
subst 18227 18228 18183 18229 18248
refl 18083
law 18250
subst 18226 18081 18183 18249 18251
subst 18088 18184 18091 18224 18252
subst 18088 18091 17172 18182 18253
mp 18084 18085 18254
intro 18255
gen 18256
mp 1248 18080 18257
intro 18258
+ 1227 0
= 18260 0
spec 1230 0 3079
= 18260 1
+ 0 0
add0 0
law 18265
= 18260 4047
mul0 0
law 18268
refl 18260
law 18270
subst 18267 1227 0 18269 18271
subst 18263 18264 0 18266 18272
mp 18261 18262 18273
intro 18274
mp 1232 3079 18275
= 15170 1233
spec 1235 0 3079
= 15170 1
subst 18279 51 1233 3839 15174
mp 18277 18278 18280
intro 18281
mp 1237 18276 18282
intro 18283
mp 1240 18259 18284
intro 18285
imp 13861 89
imp 769 1212
imp 18287 18288
imp 1154 18289
spec 1216 5 3079
spec 18290 1 18291
mp 944 18292 3079
mp 1221 4482 3079
mp 4478 18294 4492
intro 18295
mp 1202 18293 18296
spec 16887 1 16888
mp 201 18298 3079
mp 202 18297 18299
intro 18300
intro 18301
intro 18302
gen 18303
gen 18304
mp 1226 18286 18305
intro 18306
mp 1202 16139 3079
mp 119 3079 18308
intro 18309
intro 18310
intro 18311
intro 18312
gen 18313
gen 18314
mp 1217 18307 18315
intro 18316
imp 1169 89
= 1 1175
imp 18319 89
= 1111 127
imp 18321 89
all 18322
imp 18323 89
imp 944 1115
imp 1185 18325
all 18326
spec 1158 845 3079
spec 18327 1 18328
spec 18326 17 18329
* 845 6
= 18331 1
spec 1113 6 3079
* 845 183
= 18334 1
s 1175
+ 1187 1
= 18337 5
imp 18338 89
all 18339
imp 18340 89
= 8 1187
imp 18342 89
all 18343
imp 18344 89
spec 228 18336 9042
spec 281 18336 5325
mp 1192 18347 3079
mp 18345 18346 18348
= 1175 1
imp 18350 89
+ 1165 1
= 18352 5
imp 18353 89
all 18354
imp 18355 89
* 845 127
+ 18357 51
+ 18358 1
= 18359 5
imp 18360 89
all 18361
imp 18362 89
= 1165 1
imp 18364 89
s 18358
+ 18366 1
= 18367 5
imp 18368 89
all 18369
imp 18370 89
imp 18365 18371
imp 18363 18372
spec 225 1175 3079
spec 18373 1 18374
spec 1161 1175 9977
mp 18318 18376 3079
mp 18356 18375 18377
= 1 1165
refl 1175
law 18380
subst 18379 1175 1 3079 18381
mp 18319 3079 18382
intro 18383
mp 18351 18378 18384
mp 18341 18349 18385
subst 1205 1 18336 18386 4309
+ 51 18086
+ 51 18388
= 1 1187
= 1187 1
+ 18388 51
+ 17 17
+ 51 18393
+ 18394 51
= 18395 1
+ 18086 51
+ 51 18397
+ 18393 51
+ 51 18399
= 18400 246
= 18399 1
+ 5 8544
+ 17 246
+ 51 25
= 18404 18405
+ 127 8
+ 5 128
= 18407 18408
all 18409
spec 34 5 3079
spec 18410 51 18411
spec 18406 5 18412
+ 5 8488
+ 17 8486
= 18415 25
refl 18414
law 18417
subst 18416 8488 8544 8547 18418
+ 18393 1
+ 17 25
= 18420 18421
= 174 18407
all 18423
spec 23 5 3079
spec 18424 5 18425
spec 18422 51 18426
subst 18402 18414 18403 18419 18427
subst 18402 18403 18388 18413 18428
refl 18398
law 18430
subst 18401 18397 18388 18429 18431
+ 18394 1
+ 51 18420
= 18433 18434
spec 18100 18086 18101
spec 18435 51 18436
subst 18396 18398 18389 18432 18437
s 18388
= 1 18395
+ 18388 0
s 18441
+ 18394 0
s 18443
= 18444 208
add0 18388
law 18446
refl 18442
law 18448
subst 18445 18441 18388 18447 18449
addS 18388 0
law 18451
subst 18396 18442 18439 18450 18452
refl 18392
law 18454
subst 18440 18392 18439 18453 18455
= 1187 208
= 1165 8522
= 1164 1
* 15165 5
* 15165 17
= 18461 1
+ 1952 1952
+ 3848 3848
= 18464 1
+ 5 1952
+ 17 3848
= 18467 25
refl 18466
law 18469
subst 18468 1952 5 17832 18470
+ 1 3848
= 18464 18472
refl 18463
law 18474
subst 18473 1952 5 17832 18475
subst 18465 18466 18086 18471 18476
* 15165 1
+ 55 55
= 18478 18479
spec 17843 51 17844
spec 18480 5 18481
subst 18462 18463 18086 18477 18482
= 1164 2552
refl 1174
law 18485
subst 18484 845 15165 15183 18486
subst 18459 18460 18086 18483 18487
subst 18458 1174 18086 18488 18381
subst 18364 18397 18388 18429 18489
refl 18336
law 18491
subst 18457 1175 18388 18490 18492
subst 18391 18439 18392 18456 18493
subst 18391 18392 18389 18438 18494
subst 18390 18336 18389 18495 18492
* 15165 8544
* 15165 12758
= 18498 1
+ 8544 8544
+ 12758 12758
= 18501 1
+ 51 18403
+ 17 12758
+ 51 18504
= 18505 246
refl 18503
law 18507
subst 18506 18403 18388 18413 18508
+ 12758 1
= 18510 18405
spec 18100 5 18101
spec 18511 8544 18512
subst 18502 18503 18389 18509 18513
+ 18107 18107
* 51 12758
+ 18516 18516
= 18517 1
+ 8544 18107
+ 12758 18516
= 18520 18510
= 18516 1
+ 1233 3848
= 18523 1
+ 51 3848
= 18525 246
refl 18141
law 18527
subst 18526 1952 5 17832 18528
= 18523 18472
refl 18138
law 18531
subst 18530 1233 51 3836 18532
subst 18524 18141 8544 18529 18533
spec 18152 5 18158
subst 18522 18138 8544 18534 18535
refl 18519
law 18537
subst 18521 18107 8544 18536 18538
+ 1 18516
= 18517 18540
refl 18515
law 18542
subst 18541 18107 8544 18536 18543
subst 18518 18519 18500 18539 18544
spec 18480 8544 18481
subst 18499 18515 18500 18545 18546
subst 18499 18500 18389 18514 18547
* 15165 6
* 15165 183
= 18550 18478
refl 18549
law 18552
subst 18551 6 8544 8562 18553
* 1 183
= 18334 18555
refl 18331
law 18557
subst 18556 845 15165 15183 18558
subst 18335 18549 18497 18554 18559
subst 18335 18497 18389 18548 18560
subst 18335 18389 18336 18496 18561
subst 18335 18336 1 18387 18562
mp 18332 18333 18563
intro 18564
mp 1115 18330 18565
mp 446 18566 3079
mp 18324 3079 18567
intro 18568
mp 1170 3079 18569
intro 18570
subst 1205 1 1175 3079 4309
subst 2787 1175 1 18572 3079
mp 1170 3079 18573
intro 18574
mp 18320 18571 18575
intro 18576
dne 18577
mp 1170 3079 18578
intro 18579
= 7 18358
imp 18581 89
all 18582
imp 18583 89
imp 18584 2787
imp 1120 18585
spec 18586 1 3079
mp 1120 18587 3079
mp 1169 18588 3079
mp 1170 3079 18589
intro 18590
mp 18318 18580 18591
intro 18592
dne 18593
intro 18594
intro 18595
gen 18596
intro 18597
intro 18598
intro 18599
gen 18600
gen 18601
mp 1200 18317 18602
intro 18603
mp 201 3079 6602
intro 18605
dne 18606
intro 18607
gen 18608
gen 18609
mp 1163 18604 18610
intro 18611
mp 1159 18612 5203
intro 18613
spec 107 845 3079
mp 1135 3079 18615
mp 1115 3079 3079
spec 196 1 3079
= 184 845
imp 18619 89
all 18620
imp 18621 89
imp 1120 201
imp 18622 18623
spec 5343 845 5344
spec 18624 1 18625
mp 1139 18626 3079
mp 1120 18627 3079
mp 195 18618 18628
intro 18629
dne 18630
intro 18631
intro 18632
gen 18633
mp 1142 18617 18634
intro 18635
mp 1145 18616 18636
intro 18637
intro 18638
gen 18639
mp 1150 18614 18640
intro 18641
= 8 845
imp 18643 89
all 18644
imp 18645 89
spec 228 845 9042
spec 281 845 5325
mp 1125 18648 3079
mp 18646 18647 18649
mp 1120 18650 3079
subst 1205 1 845 18651 4309
subst 1170 845 1 18652 3079
intro 18653
intro 18654
gen 18655
intro 18656
gen 18657
mp 1131 18642 18658
intro 18659
imp 729 446
imp 1097 18661
all 18662
all 18663
imp 729 18664
all 18665
imp 294 18666
all 18667
imp 558 446
imp 541 18669
all 18670
all 18671
imp 1068 18672
spec 18667 5 3079
mp 5209 18674 5235
spec 18673 1 18675
mp 1041 18676 3079
intro 18677
= 7 14405
imp 18679 89
all 18680
imp 18681 89
+ 14410 5
= 720 18683
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 18682 18688
imp 18689 89
imp 8909 18661
all 18691
all 18692
imp 18690 18693
all 18694
imp 453 18695
imp 18667 18696
all 18697
= 7 848
imp 18699 89
all 18700
imp 18701 89
+ 853 5
= 549 18703
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
imp 18702 18708
imp 18709 89
imp 1970 18669
all 18711
all 18712
imp 18710 18713
all 18714
imp 15237 18715
ind 18667
intro 15251
gen 18718
intro 18719
mp 18716 18717 18720
* 593 903
s 18722
= 7 18723
imp 18724 89
all 18725
imp 18726 89
* 1 18723
+ 18728 5
= 949 18729
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
imp 18727 18734
imp 18735 89
imp 18736 89
all 18737
imp 14502 89
all 18739
imp 18740 89
= 9355 348
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 337 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
all 18751
spec 365 896 3079
spec 18752 720 18753
spec 18741 127 18754
imp 9222 89
all 18756
spec 15540 142 15553
= 127 394
imp 18759 89
* 9557 949
s 18761
= 6090 18762
imp 18763 89
all 18764
imp 18765 89
* 1 18762
+ 18767 394
= 956 18768
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 18766 18773
imp 18774 89
= 1071 18762
imp 18776 89
all 18777
imp 18778 89
+ 18767 1069
= 956 18780
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
imp 18779 18785
imp 18786 89
* 9648 956
s 18788
= 15767 18789
imp 18790 89
all 18791
imp 18792 89
* 1 18789
+ 18794 929
= 9355 18795
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
imp 18793 18800
imp 18801 89
= 7 18789
imp 18803 89
all 18804
imp 18805 89
+ 18794 5
= 9355 18807
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
imp 18806 18812
imp 18813 89
imp 18814 3169
imp 18802 18815
* 11504 9355
s 18817
= 184 18818
imp 18819 89
all 18820
imp 18821 89
* 1 18818
+ 18823 17
= 9368 18824
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
imp 18822 18829
imp 18830 89
= 7 18818
imp 18832 89
all 18833
imp 18834 89
+ 18823 5
= 9368 18836
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 18835 18841
imp 18842 89
imp 18843 119
imp 18831 18844
all 18845
spec 9762 593 9784
spec 18846 64 18847
spec 18816 142 18848
* 2078 949
s 18850
= 184 18851
imp 18852 89
all 18853
imp 18854 89
* 1 18851
+ 18856 17
= 956 18857
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
imp 18855 18862
imp 18863 89
= 6155 896
imp 18865 89
all 18866
imp 18867 89
* 2470 956
s 18869
= 695 18870
imp 18871 89
all 18872
imp 18873 89
* 1 18870
+ 18875 127
= 9355 18876
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
imp 18874 18881
imp 18882 89
* 2470 903
s 18884
= 7 18885
imp 18886 89
all 18887
imp 18888 89
* 1 18885
+ 18890 5
= 949 18891
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
imp 18889 18896
imp 18897 89
= 15134 18789
imp 18899 89
all 18900
imp 18901 89
+ 18794 4759
= 9355 18903
imp 18904 89
all 18905
imp 18906 89
imp 18907 89
imp 18902 18908
imp 18909 89
imp 18898 18910
imp 18883 18911
imp 18868 18912
= 6552 903
imp 18914 89
all 18915
imp 18916 89
* 6425 9355
s 18918
= 184 18919
imp 18920 89
all 18921
imp 18922 89
* 1 18919
+ 18924 17
= 9368 18925
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
imp 18923 18930
imp 18931 89
* 6425 949
s 18933
= 7 18934
imp 18935 89
all 18936
imp 18937 89
* 1 18934
+ 18939 5
= 956 18940
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
imp 18938 18945
imp 18946 89
= 1071 18818
imp 18948 89
all 18949
imp 18950 89
+ 18823 1069
= 9368 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
imp 18951 18957
imp 18958 89
imp 18947 18959
imp 18932 18960
imp 18917 18961
all 18962
= 695 949
imp 18964 89
all 18965
imp 18966 89
* 313 956
s 18968
= 7 18969
imp 18970 89
all 18971
imp 18972 89
* 1 18969
+ 18974 5
= 9355 18975
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
imp 18973 18980
imp 18981 89
= 1071 9690
imp 18983 89
all 18984
imp 18985 89
+ 9695 1069
= 9493 18987
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 18986 18992
imp 18993 89
imp 18982 18994
imp 9502 18995
imp 18967 18996
all 18997
all 18998
spec 18999 394 3079
spec 18963 5 19000
spec 18913 1 19001
mp 11496 19002 3079
mp 18864 19003 3079
mp 9222 19004 3079
mp 18787 18849 19005
mp 18775 19006 3079
* 591 896
s 19008
= 695 19009
imp 19010 89
all 19011
imp 19012 89
* 1 19009
+ 19014 127
= 903 19015
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
imp 19013 19020
imp 19021 89
imp 18736 446
imp 11438 19023
imp 14502 527
imp 2368 19025
all 19026
= 7 18870
imp 19028 89
all 19029
imp 19030 89
+ 18875 5
= 9355 19032
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
imp 19031 19037
imp 19038 89
imp 9364 446
imp 2466 19040
all 19041
all 19042
imp 19039 19043
= 2669 720
imp 19045 89
all 19046
imp 19047 89
= 2669 2078
imp 19049 89
all 19050
imp 19051 89
imp 9540 10389
imp 13609 19053
= 7885 17
imp 19055 89
all 19056
imp 19057 89
imp 123 13613
imp 19058 19059
all 19060
spec 140 394 3079
spec 19061 593 19062
spec 19054 549 19063
spec 117 394 3079
mp 19052 19064 19065
mp 11496 19066 3079
mp 19048 3079 19067
spec 19044 5 19068
mp 18864 19069 3079
spec 19027 127 19070
spec 19024 17 19071
= 143 542
imp 19073 89
all 19074
imp 19075 89
spec 9585 394 9586
= 592 2078
imp 19078 89
all 19079
imp 19080 89
spec 9592 394 9593
mp 19081 19082 3079
mp 19076 19077 19083
mp 18760 19084 3079
mp 11434 19072 19085
mp 19022 19086 3079
mp 272 16218 19087
subst 2602 59 64 3195 19088
subst 2602 64 142 19007 19089
mp 1769 3079 19090
intro 19091
= 695 9209
imp 19093 89
all 19094
imp 19095 89
+ 9214 127
= 903 19097
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
imp 19096 19102
imp 19103 89
= 592 18885
imp 19105 89
all 19106
imp 19107 89
+ 18890 142
= 949 19109
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 19108 19114
imp 19115 89
imp 18898 4172
imp 19116 19117
= 184 18934
imp 19119 89
all 19120
imp 19121 89
+ 18939 17
= 956 19123
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
imp 19122 19128
imp 19129 89
imp 18947 119
imp 19130 19131
all 19132
= 184 18969
imp 19134 89
all 19135
imp 19136 89
+ 18974 17
= 9355 19138
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
imp 19137 19143
imp 19144 89
imp 18982 119
imp 19145 19146
all 19147
all 19148
= 9368 492
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 490 19154
imp 19155 89
= 9368 647
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 646 19161
imp 19162 89
imp 19163 119
imp 19156 19164
all 19165
all 19166
all 19167
spec 660 896 3079
spec 19168 720 19169
spec 19149 394 19170
spec 19133 17 19171
spec 19118 1 19172
= 592 15633
imp 19174 89
all 19175
imp 19176 89
+ 15638 142
= 949 19178
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 19177 19183
imp 19184 89
subst 19185 127 394 3079 3079
mp 19104 19173 19186
mp 9222 19187 3079
subst 1501 17 1 19188 6752
= 64 64
= 59 1069
imp 19191 89
spec 19192 5 3079
mp 19190 19193 15981
intro 19194
subst 944 64 142 19007 19195
subst 1777 1 17 19189 19196
mp 1769 3079 19197
intro 19198
mp 18760 19092 19199
intro 19200
dne 19201
mp 1769 3079 19202
intro 19203
gen 19204
mp 18757 18758 19205
intro 19206
dne 19207
mp 2806 3079 19208
intro 19209
gen 19210
mp 18738 18755 19211
intro 19212
dne 19213
intro 19214
intro 19215
gen 19216
gen 19217
intro 19218
gen 19219
intro 19220
intro 19221
gen 19222
mp 18698 18721 19223
mp 18668 18678 19224
intro 19225
intro 19226
intro 19227
gen 19228
gen 19229
gen 19230
gen 19231
gen 19232
gen 19233
mp 1110 18660 19234
intro 19235
imp 927 119
imp 912 19237
all 19238
all 19239
imp 393 19240
all 19241
= 695 9153
imp 19243 89
all 19244
imp 19245 89
+ 9158 127
= 720 19247
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
imp 19246 19252
imp 19253 89
* 591 394
s 19255
= 7 19256
imp 19257 89
all 19258
imp 19259 89
* 1 19256
+ 19261 5
= 542 19262
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 19260 19267
imp 19268 89
imp 19269 768
imp 19254 19270
= 184 9190
imp 19272 89
all 19273
imp 19274 89
+ 9195 17
= 896 19276
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
imp 19275 19281
imp 19282 89
* 593 542
s 19284
= 7 19285
imp 19286 89
all 19287
imp 19288 89
* 1 19285
+ 19290 5
= 549 19291
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
imp 19289 19296
imp 19297 89
imp 19298 119
imp 19283 19299
all 19300
spec 19241 17 3079
mp 5213 19302 15350
spec 19301 5 19303
spec 19271 1 19304
mp 891 19305 3079
mp 654 19306 3079
intro 19307
= 184 1888
imp 19309 89
all 19310
imp 19311 89
+ 1893 17
= 903 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19312 19318
imp 19319 89
* 1072 549
s 19321
= 7 19322
imp 19323 89
all 19324
imp 19325 89
* 1 19322
+ 19327 5
= 720 19328
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 19326 19333
imp 19334 89
imp 19335 119
imp 19320 19336
all 19337
all 19338
imp 786 19339
imp 19241 19340
all 19341
imp 18710 119
imp 15443 19343
all 19344
all 19345
imp 4115 19346
ind 19241
= 184 15383
imp 19349 89
all 19350
imp 19351 89
+ 15388 17
= 720 19353
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
imp 19352 19358
imp 19359 89
imp 15396 119
imp 19360 19361
all 15457
imp 15535 119
imp 912 19364
all 19365
all 19366
= 949 492
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 490 19372
imp 19373 89
= 949 647
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
imp 646 19379
imp 19380 89
imp 19381 119
imp 19374 19382
all 19383
all 19384
all 19385
spec 660 542 3079
spec 19386 394 19387
spec 19367 0 19388
spec 19363 1 19389
spec 19362 51 19390
mp 18710 19391 3079
mp 861 19392 3079
subst 1205 1 51 19393 4309
= 846 15430
imp 19395 89
all 19396
imp 19397 89
+ 15435 51
= 896 19399
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
imp 19398 19404
imp 19405 89
= 695 9276
imp 19407 89
all 19408
imp 19409 89
+ 9281 127
= 903 19411
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 19410 19416
imp 19417 89
imp 9289 768
imp 19418 19419
* 51 903
s 19421
= 184 19422
imp 19423 89
all 19424
imp 19425 89
* 1 19422
+ 19427 17
= 949 19428
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
imp 19426 19433
imp 19434 89
= 7 19422
imp 19436 89
all 19437
imp 19438 89
+ 19427 5
= 949 19440
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 19439 19445
imp 19446 89
imp 19447 119
imp 19435 19448
all 19449
= 184 15938
imp 19451 89
all 19452
imp 19453 89
+ 15943 17
= 956 19455
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
imp 19454 19460
imp 19461 89
imp 15951 119
imp 19462 19463
all 19464
all 19465
= 9355 492
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
imp 490 19471
imp 19472 89
= 9355 647
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
imp 646 19478
imp 19479 89
imp 19480 119
imp 19473 19481
all 19482
all 19483
all 19484
spec 660 720 3079
spec 19485 549 19486
spec 19466 0 19487
spec 19450 5 19488
spec 19420 51 19489
mp 15443 19490 3079
mp 19406 19491 3079
subst 768 51 1 19394 19492
intro 19493
intro 19494
gen 19495
gen 19496
intro 19497
mp 19347 19348 19498
imp 9124 89
all 19500
spec 18741 17 18754
imp 15882 89
all 19503
spec 15540 127 15553
= 947 9667
imp 19506 89
all 19507
imp 19508 89
+ 9672 945
= 9368 19510
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
imp 19509 19515
imp 19516 89
* 9648 949
s 19518
= 7 19519
imp 19520 89
all 19521
imp 19522 89
* 1 19519
+ 19524 5
= 956 19525
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 19523 19530
imp 19531 89
imp 19532 89
imp 19517 19533
imp 19534 89
imp 19535 89
imp 944 19536
imp 19537 89
imp 19538 89
imp 941 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
= 184 9333
imp 19547 89
all 19548
imp 19549 89
+ 9338 17
= 956 19551
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
imp 19550 19556
imp 19557 89
= 695 9432
imp 19559 89
all 19560
imp 19561 89
+ 9437 127
= 9355 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 19562 19568
imp 19569 89
s 1787
+ 19571 1
* 11504 9368
s 19573
= 19572 19574
imp 19575 89
all 19576
imp 19577 89
* 1 19574
+ 19579 1787
= 9493 19580
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
imp 19578 19585
imp 19586 89
* 11504 956
s 19588
= 7 19589
imp 19590 89
all 19591
imp 19592 89
* 1 19589
+ 19594 5
= 9355 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19593 19600
imp 19601 89
imp 19602 89
imp 19587 19603
imp 19604 89
imp 19605 89
imp 944 19606
imp 19607 89
imp 19608 89
imp 941 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 15916 19617
imp 19570 19618
imp 15901 19619
= 6155 903
imp 19621 89
all 19622
imp 19623 89
* 2470 949
s 19625
= 7 19626
imp 19627 89
all 19628
imp 19629 89
* 1 19626
+ 19631 5
= 956 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19630 19637
imp 19638 89
* 11562 9493
s 19640
= 947 19641
imp 19642 89
all 19643
imp 19644 89
* 1 19641
+ 19646 945
= 9763 19647
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19645 19652
imp 19653 89
* 11562 9355
s 19655
= 7 19656
imp 19657 89
all 19658
imp 19659 89
* 1 19656
+ 19661 5
= 9368 19662
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 19660 19667
imp 19668 89
imp 19669 89
imp 19654 19670
imp 19671 89
imp 19672 89
imp 944 19673
imp 19674 89
imp 19675 89
imp 941 19676
imp 19677 89
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19639 19684
imp 9665 19685
imp 19624 19686
all 19687
* 948 9763
s 19689
= 947 19690
imp 19691 89
all 19692
imp 19693 89
v n17
* 1 19690
+ 19696 945
= 19695 19697
imp 19698 89
all 19699
imp 19700 89
imp 19701 89
imp 19694 19702
imp 19703 89
* 948 9368
s 19705
= 7 19706
imp 19707 89
all 19708
imp 19709 89
* 1 19706
+ 19711 5
= 9493 19712
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
imp 19710 19717
imp 19718 89
imp 19719 89
imp 19704 19720
imp 19721 89
imp 19722 89
imp 944 19723
imp 19724 89
imp 19725 89
imp 941 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 18982 19734
imp 9502 19735
imp 18967 19736
all 19737
all 19738
spec 19739 142 3079
spec 19688 5 19740
spec 19620 1 19741
mp 15867 19742 3079
mp 19558 19743 3079
mp 15882 19744 3079
= 394 142
= 945 1
= 929 1
= 6090 19519
imp 19749 89
all 19750
imp 19751 89
+ 19524 394
= 956 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
imp 19752 19758
imp 19759 89
= 184 19589
imp 19761 89
all 19762
imp 19763 89
+ 19594 17
= 9355 19765
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 19764 19770
imp 19771 89
imp 19602 119
imp 19772 19773
= 184 19656
imp 19775 89
all 19776
imp 19777 89
+ 19661 17
= 9368 19779
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 19778 19784
imp 19785 89
imp 19669 119
imp 19786 19787
all 19788
spec 9762 2078 9784
spec 19789 1 19790
spec 19774 142 19791
mp 19532 19792 3079
mp 19760 19793 3079
spec 3186 1 3187
spec 841 17 19795
mp 944 19796 3079
mp 941 19797 3079
subst 19748 1 142 19794 19798
= 70 929
= 695 19626
imp 19801 89
all 19802
imp 19803 89
+ 19631 127
= 956 19805
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 19804 19810
imp 19811 89
= 592 9469
imp 19813 89
all 19814
imp 19815 89
+ 9474 142
= 9368 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19816 19822
imp 19823 89
= 6090 9504
imp 19825 89
all 19826
imp 19827 89
+ 9509 394
= 9493 19829
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
imp 19828 19834
imp 19835 89
* 6425 956
s 19837
= 7 19838
imp 19839 89
all 19840
imp 19841 89
* 1 19838
+ 19843 5
= 9355 19844
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 19842 19849
imp 19850 89
imp 19851 8213
imp 19836 19852
* 10174 9493
s 19854
= 184 19855
imp 19856 89
all 19857
imp 19858 89
* 1 19855
+ 19860 17
= 9763 19861
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 19859 19866
imp 19867 89
* 10174 9355
s 19869
= 7 19870
imp 19871 89
all 19872
imp 19873 89
* 1 19870
+ 19875 5
= 9368 19876
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
imp 19874 19881
imp 19882 89
imp 19883 119
imp 19868 19884
all 19885
= 7830 903
imp 19887 89
all 19888
imp 19889 89
= 7885 6425
imp 19891 89
all 19892
imp 19893 89
= 6552 5
imp 19895 89
all 19896
imp 19897 89
imp 19898 13613
imp 19894 19899
= 10446 17
imp 19901 89
all 19902
imp 19903 89
= 10446 5
imp 19905 89
all 19906
imp 19907 89
imp 123 19908
imp 19904 19909
all 19910
spec 140 542 3079
spec 19911 2078 19912
spec 19900 896 19913
mp 13609 19914 13619
mp 19624 19915 3079
mp 19890 3079 19916
spec 19886 127 19917
spec 19853 17 19918
mp 19824 19919 3079
mp 19812 19920 3079
subst 3047 127 17 19921 4071
subst 19800 17 127 19922 4951
subst 19747 1069 142 19799 19923
= 6142 9667
imp 19925 89
all 19926
imp 19927 89
+ 9672 542
= 9368 19929
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 19928 19934
imp 19935 89
= 6155 19574
imp 19937 89
all 19938
imp 19939 89
+ 19579 549
= 9493 19941
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
imp 19940 19946
imp 19947 89
= 7 19574
imp 19949 89
all 19950
imp 19951 89
+ 19579 5
= 9493 19953
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
imp 19952 19958
imp 19959 89
imp 19960 16058
imp 19948 19961
= 184 19641
imp 19963 89
all 19964
imp 19965 89
+ 19646 17
= 9763 19967
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
imp 19966 19972
imp 19973 89
= 7 19641
imp 19975 89
all 19976
imp 19977 89
+ 19646 5
= 9763 19979
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
imp 19978 19984
imp 19985 89
imp 19986 119
imp 19974 19987
all 19988
* 313 9763
s 19990
= 184 19991
imp 19992 89
all 19993
imp 19994 89
* 1 19991
+ 19996 17
= 19695 19997
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
imp 19995 20002
imp 20003 89
= 7 19991
imp 20005 89
all 20006
imp 20007 89
+ 19996 5
= 19695 20009
imp 20010 89
all 20011
imp 20012 89
imp 20013 89
imp 20008 20014
imp 20015 89
imp 20016 119
imp 20004 20017
all 20018
all 20019
v n18
= 20021 492
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 490 20026
imp 20027 89
= 20021 647
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
imp 646 20033
imp 20034 89
imp 20035 119
imp 20028 20036
all 20037
all 20038
all 20039
spec 660 9355 3079
spec 20040 956 20041
spec 20020 2078 20042
spec 19989 394 20043
spec 19962 4759 20044
mp 19936 20045 3079
mp 19517 20046 3079
subst 16058 4759 142 19924 20047
intro 20048
mp 19532 3079 3079
intro 20050
intro 20051
mp 19534 3079 20052
intro 20053
dne 20054
mp 19532 20049 20055
intro 20056
mp 19517 3079 3079
intro 20058
intro 20059
mp 19534 3079 20060
intro 20061
dne 20062
mp 19517 20057 20063
intro 20064
mp 19535 3079 3079
intro 20066
intro 20067
mp 19537 3079 20068
intro 20069
dne 20070
mp 19535 20065 20071
intro 20072
mp 944 3079 3079
intro 20074
intro 20075
mp 19537 3079 20076
intro 20077
dne 20078
mp 944 20073 20079
intro 20080
mp 19538 3079 3079
intro 20082
intro 20083
mp 19540 3079 20084
intro 20085
dne 20086
mp 19538 20081 20087
intro 20088
mp 941 3079 3079
intro 20090
intro 20091
mp 19540 3079 20092
intro 20093
dne 20094
mp 941 20089 20095
intro 20096
mp 19541 20097 3079
mp 19746 3079 20098
intro 20099
gen 20100
mp 19543 3079 20101
intro 20102
dne 20103
mp 4157 3079 20104
intro 20105
gen 20106
mp 19546 19745 20107
intro 20108
dne 20109
mp 4141 3079 20110
intro 20111
gen 20112
mp 19504 19505 20113
intro 20114
dne 20115
mp 37 3079 20116
intro 20117
gen 20118
mp 19501 19502 20119
intro 20120
dne 20121
intro 20122
intro 20123
gen 20124
gen 20125
intro 20126
intro 20127
gen 20128
mp 19342 19499 20129
mp 19242 19308 20130
intro 20131
intro 20132
intro 20133
intro 20134
intro 20135
gen 20136
gen 20137
gen 20138
gen 20139
gen 20140
gen 20141
gen 20142
mp 1013 19236 20143
intro 20144
mp 844 20145 4101
intro 20146
mp 827 20147 6769
intro 20148
mp 817 20149 4329
intro 20150
mp 779 20151 6268
intro 20152
imp 393 298
imp 259 20154
all 20155
+ 394 17
+ 20157 1
= 20158 5
imp 20159 89
all 20160
imp 20161 89
imp 20162 89
imp 20156 20163
imp 20164 89
imp 20165 89
imp 259 20166
imp 20167 89
imp 20168 89
all 20169
+ 542 127
+ 20171 1
= 20172 5
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
imp 301 20177
imp 20178 89
imp 20179 89
imp 259 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
spec 311 128 3079
spec 20185 5 20186
imp 2021 355
imp 2199 20188
all 20189
all 20190
imp 20191 89
imp 2269 20192
imp 20193 89
imp 20194 89
all 20195
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
imp 729 680
imp 713 20201
all 20202
all 20203
imp 20204 89
all 20205
imp 10028 298
imp 259 20207
all 20208
imp 2021 680
imp 2199 20210
all 20211
all 20212
imp 20213 89
all 20214
imp 20215 89
imp 6054 20216
imp 20209 20217
imp 259 20218
imp 14455 680
imp 541 20220
all 20221
all 20222
imp 20223 89
all 20224
imp 20225 89
imp 10389 20226
imp 301 20227
imp 259 20228
all 20229
= 949 551
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
imp 548 20235
imp 20236 89
imp 20237 680
imp 541 20238
all 20239
all 20240
imp 20241 89
all 20242
imp 20243 89
imp 13613 20244
imp 301 20245
imp 259 20246
all 20247
all 20248
spec 693 142 3079
spec 20249 127 20250
spec 20230 17 20251
spec 20219 1 20252
mp 259 20253 3079
mp 20156 20254 3079
= 2518 20157
imp 20256 89
all 20257
imp 20258 89
= 2669 20171
imp 20260 89
all 20261
imp 20262 89
imp 20176 6054
imp 20263 20264
imp 123 10389
imp 10299 20266
all 20267
spec 140 142 3079
spec 20268 7977 20269
spec 20265 1 20270
= 7977 7977
spec 20257 5 3079
refl 7977
law 20274
mp 20272 20273 20275
intro 20276
mp 20259 20271 20277
mp 20162 20278 3079
mp 8192 20255 20279
= 6090 2373
imp 20281 89
all 20282
imp 20283 89
+ 2378 394
= 17 20285
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
imp 20284 20290
imp 20291 89
imp 14455 355
imp 2368 20293
all 20294
all 20295
imp 20296 89
imp 20292 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
s 17614
= 592 20306
imp 20307 89
all 20308
imp 20309 89
* 1 20306
+ 20311 142
= 5 20312
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
imp 20310 20317
imp 20318 89
= 142 1034
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
imp 1032 20324
imp 20325 89
= 127 1034
imp 20327 89
all 20328
imp 20329 89
imp 20330 89
imp 1032 20331
imp 20332 89
imp 20326 20333
imp 2199 20334
all 20335
all 20336
imp 20337 89
imp 20319 20338
imp 20339 89
imp 20340 89
all 20341
imp 10028 446
imp 259 20343
all 20344
imp 6058 527
imp 259 20346
all 20347
* 2078 142
s 20349
= 184 20350
imp 20351 89
all 20352
imp 20353 89
* 1 20350
+ 20355 17
= 5 20356
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
imp 20354 20361
imp 20362 89
= 394 551
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
imp 548 20368
imp 20369 89
imp 20370 565
imp 2368 20371
all 20372
all 20373
imp 20374 89
imp 20363 20375
imp 20376 89
imp 20377 89
all 20378
imp 20379 89
imp 294 20380
imp 20348 20381
imp 523 20382
imp 294 398
imp 259 20384
all 20385
= 5 13727
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 13726 20391
imp 20392 89
= 542 722
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
imp 719 20398
imp 20399 89
= 127 722
imp 20401 89
all 20402
imp 20403 89
imp 20404 89
imp 719 20405
imp 20406 89
imp 20400 20407
imp 541 20408
all 20409
all 20410
imp 20411 89
imp 20393 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 393 20417
imp 20386 20418
imp 389 20419
all 20420
spec 581 1 3079
spec 580 5 20422
spec 20421 127 20423
spec 20383 17 20424
mp 255 20425 3079
mp 20345 20426 3079
= 20172 17
imp 20428 89
all 20429
imp 20430 89
= 128 20171
imp 20432 89
all 20433
imp 20434 89
+ 549 142
= 143 20436
imp 20437 89
all 20438
imp 20439 89
+ 20436 1
= 20441 5
imp 20442 89
all 20443
imp 20444 89
imp 20445 665
imp 20440 20446
spec 9389 20157 9390
spec 20447 5 20448
+ 17 394
= 20450 20157
spec 20433 394 3079
spec 7630 394 7631
mp 20451 20452 20453
intro 20454
mp 20435 20449 20455
mp 20431 20456 3079
mp 132 20427 20457
= 6142 2472
imp 20459 89
all 20460
imp 20461 89
+ 2477 542
= 17 20463
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 20462 20468
imp 20469 89
imp 14478 355
imp 2466 20471
all 20472
all 20473
imp 20474 89
imp 20470 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
spec 20481 1 3079
imp 2021 20333
imp 2199 20485
all 20486
all 20487
imp 20488 89
imp 20319 20489
imp 20490 89
spec 20300 17 3079
mp 20319 3079 3079
= 394 1061
imp 20494 89
all 20495
imp 20496 89
imp 20497 89
imp 1060 20498
imp 20499 89
= 142 1061
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
imp 1060 20505
imp 20506 89
imp 20500 20507
imp 4182 20508
= 394 722
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
imp 719 20514
imp 20515 89
imp 20400 20516
imp 2466 20517
all 20518
spec 20519 5 3079
spec 20509 1 20520
mp 2199 20521 3079
imp 15535 20500
imp 4182 20523
imp 14478 20400
imp 2466 20525
all 20526
spec 20527 5 3079
spec 20524 1 20528
mp 2199 20529 3079
mp 2021 20530 3079
mp 20326 20522 20531
intro 20532
intro 20533
gen 20534
gen 20535
mp 20488 20493 20536
intro 20537
mp 20491 20492 20538
intro 20539
mp 20302 20484 20540
intro 20541
intro 20542
mp 20337 3079 3079
intro 20544
intro 20545
mp 20339 3079 20546
intro 20547
dne 20548
mp 20337 20543 20549
intro 20550
intro 20493
intro 20552
mp 20339 3079 20553
intro 20554
dne 20555
mp 20319 20551 20556
intro 20557
mp 20340 20558 3079
mp 20483 3079 20559
intro 20560
gen 20561
mp 20342 20458 20562
intro 20563
dne 20564
mp 20305 3079 20565
intro 20566
gen 20567
mp 20206 20280 20568
intro 20569
dne 20570
intro 20571
mp 20162 3079 3079
intro 20573
intro 20574
mp 20164 3079 20575
intro 20576
dne 20577
mp 20162 20572 20578
intro 20579
mp 20156 3079 3079
intro 20581
intro 20582
mp 20164 3079 20583
intro 20584
dne 20585
mp 20156 20580 20586
intro 20587
mp 20165 3079 3079
intro 20589
intro 20590
mp 20167 3079 20591
intro 20592
dne 20593
mp 20165 20588 20594
intro 20595
mp 259 3079 3079
intro 20597
intro 20598
mp 20167 3079 20599
intro 20600
dne 20601
mp 259 20596 20602
intro 20603
mp 20168 20604 3079
mp 20200 3079 20605
intro 20606
gen 20607
mp 20170 20187 20608
intro 20609
dne 20610
gen 20611
gen 20612
gen 20613
gen 20614
mp 746 20153 20615
intro 20616
imp 729 20333
imp 1097 20618
all 20619
all 20620
imp 20621 89
all 20622
imp 20623 89
imp 294 20624
all 20625
spec 20625 5 3079
mp 5209 20627 5235
intro 20628
imp 8909 20618
all 20630
all 20631
imp 20632 89
all 20633
imp 20634 89
imp 453 20635
imp 20625 20636
all 20637
imp 1970 681
all 20639
all 20640
imp 20641 89
all 20642
imp 20643 89
imp 15237 20644
ind 20625
= 0 348
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 337 20651
imp 20652 89
imp 1041 20653
imp 1970 20654
all 20655
all 20656
spec 20642 0 3079
mp 20657 20658 15251
intro 20659
intro 20660
mp 20645 20646 20661
mp 294 3079 3079
= 184 593
imp 20664 89
all 20665
imp 20666 89
imp 2021 565
imp 20667 20668
all 20669
all 20670
imp 20671 89
all 20672
imp 20673 89
imp 1068 89
all 20675
imp 729 89
all 20677
imp 20678 89
= 896 348
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
imp 337 20684
imp 20685 89
imp 20686 89
all 20687
imp 20688 89
all 20689
spec 365 394 3079
spec 20690 142 20691
spec 20679 5 20692
imp 14455 20407
imp 2082 20694
all 20695
all 20696
imp 20697 89
all 20698
imp 20699 89
= 184 19256
imp 20701 89
all 20702
imp 20703 89
+ 19261 17
= 5 20705
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 20704 20710
imp 20711 89
imp 20516 20407
imp 713 20713
all 20714
all 20715
imp 20716 89
imp 20712 20717
imp 20718 89
imp 20719 89
all 20720
imp 10028 1777
imp 259 20722
all 20723
= 184 19285
imp 20725 89
all 20726
imp 20727 89
+ 19290 17
= 5 20729
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
imp 20728 20734
imp 20735 89
= 542 2014
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 2012 20741
imp 20742 89
= 127 2014
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
imp 2012 20748
imp 20749 89
imp 20743 20750
imp 2199 20751
all 20752
all 20753
imp 20754 89
imp 20736 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 10028 20760
imp 20724 20761
imp 3325 20762
imp 294 2968
imp 259 20764
all 20765
= 5 14929
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 14928 20771
imp 20772 89
= 549 14448
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
imp 14446 20778
imp 20779 89
= 127 14448
imp 20781 89
all 20782
imp 20783 89
imp 20784 89
imp 14446 20785
imp 20786 89
imp 20780 20787
imp 541 20788
all 20789
all 20790
imp 20791 89
imp 20773 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 6058 20797
imp 20766 20798
imp 3355 20799
all 20800
= 720 551
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
imp 548 20806
imp 20807 89
imp 20808 565
imp 541 20809
all 20810
all 20811
imp 20812 89
imp 537 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 294 20818
imp 530 20819
imp 523 20820
all 20821
all 20822
spec 581 5 3079
spec 20823 127 20824
spec 20801 17 20825
spec 20763 1 20826
mp 389 20827 3079
= 8 549
imp 20829 89
all 20830
imp 20831 89
imp 20832 1777
imp 259 20833
spec 20834 1 3079
mp 259 20835 3079
imp 8192 123
imp 5311 20837
spec 140 1 3079
spec 139 127 20839
spec 20838 394 20840
mp 393 20841 3079
mp 19076 20842 3079
mp 6058 20836 20843
intro 20844
intro 20845
gen 20846
mp 401 20828 20847
= 7830 142
imp 20849 89
all 20850
imp 20851 89
imp 13613 123
imp 14580 20853
spec 139 542 20839
spec 20854 127 20855
= 8 720
imp 20857 89
all 20858
imp 20859 89
imp 9166 20860
= 8 896
imp 20862 89
all 20863
imp 20864 89
imp 2021 20865
all 20866
= 8 903
imp 20868 89
all 20869
imp 20870 89
imp 14917 20871
all 20872
all 20873
spec 586 542 3079
spec 20874 394 20875
spec 20867 17 20876
spec 20861 1 20877
mp 1068 20878 3079
mp 20832 20856 20879
mp 20852 20880 3079
mp 393 20848 20881
imp 14478 20750
imp 12552 20883
all 20884
all 20885
imp 20886 89
all 20887
imp 20888 89
spec 20887 1 3079
= 5 394
imp 20891 89
= 695 549
imp 20893 89
all 20894
imp 20895 89
= 542 14997
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
imp 14996 20901
imp 20902 89
= 142 14997
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
imp 14996 20908
imp 20909 89
imp 20903 20910
imp 20896 20911
= 394 14448
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
imp 14446 20917
imp 20918 89
imp 20780 20919
imp 2368 20920
all 20921
spec 20922 5 3079
spec 20912 1 20923
mp 713 20924 3079
imp 15484 20903
imp 20896 20926
imp 14502 20780
imp 2368 20928
all 20929
spec 20930 5 3079
spec 20927 1 20931
mp 713 20932 3079
mp 14455 20933 3079
mp 20516 20925 20934
intro 20935
spec 14582 394 14583
spec 14589 394 14590
mp 2082 20938 3079
mp 5316 20937 20939
mp 20892 20940 3079
mp 713 20936 20941
mp 20407 3079 20942
intro 20943
= 184 15556
imp 20945 89
all 20946
imp 20947 89
+ 15561 17
= 142 20949
imp 20950 89
all 20951
imp 20952 89
imp 20953 89
imp 20948 20954
imp 20955 89
subst 1399 5 394 3079 4491
* 2470 720
s 20958
= 7 20959
imp 20960 89
all 20961
imp 20962 89
* 1 20959
+ 20964 5
= 142 20965
imp 20966 89
all 20967
imp 20968 89
imp 20969 89
imp 20963 20970
imp 20971 89
= 592 9209
imp 20973 89
all 20974
imp 20975 89
+ 9214 142
= 903 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20976 20982
imp 20983 89
= 6090 18885
imp 20985 89
all 20986
imp 20987 89
+ 18890 394
= 949 20989
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
imp 20988 20994
imp 20995 89
imp 18898 8213
imp 20996 20997
spec 19133 127 19171
spec 20998 1 20999
mp 20984 21000 3079
mp 9222 21001 3079
subst 20972 127 1 21002 3079
intro 21003
= 184 15633
imp 21005 89
all 21006
imp 21007 89
+ 15638 17
= 949 21009
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
imp 21008 21014
imp 21015 89
subst 2969 394 5 20957 3553
subst 21016 5 394 21017 3079
mp 9222 21004 21018
subst 20956 394 5 20957 21019
mp 20407 3079 21020
intro 21021
mp 20892 20944 21022
intro 21023
dne 21024
intro 21025
intro 21026
gen 21027
gen 21028
mp 20697 20890 21029
intro 21030
intro 21031
mp 20716 3079 3079
intro 21033
intro 21034
mp 20718 3079 21035
intro 21036
dne 21037
mp 20716 21032 21038
intro 21039
mp 20712 3079 3079
intro 21041
intro 21042
mp 20718 3079 21043
intro 21044
dne 21045
mp 20712 21040 21046
intro 21047
mp 20719 21048 3079
mp 20889 3079 21049
intro 21050
gen 21051
mp 20721 20882 21052
intro 21053
dne 21054
mp 20700 3079 21055
intro 21056
gen 21057
mp 20676 20693 21058
intro 21059
dne 21060
mp 20674 3079 21061
intro 21062
gen 21063
mp 20623 20663 21064
intro 21065
dne 21066
intro 21067
imp 201 123
imp 18042 21069
spec 139 208 20839
spec 21070 17 21071
spec 117 1 3079
mp 117 21072 21073
mp 453 21074 3079
mp 294 21068 21075
intro 21076
intro 21077
gen 21078
mp 20638 20662 21079
mp 20626 20629 21080
intro 21081
intro 21082
intro 21083
gen 21084
gen 21085
gen 21086
gen 21087
mp 694 20617 21088
intro 21089
+ 500 5
= 21091 394
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 646 21096
imp 21097 89
+ 500 17
= 21099 394
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
imp 490 21104
imp 21105 89
= 695 19256
imp 21107 89
all 21108
imp 21109 89
* 19256 1
+ 21111 127
= 21112 542
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
imp 21110 21117
imp 21118 89
+ 21111 5
= 21120 542
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 19260 21125
imp 21126 89
imp 21127 768
imp 21119 21128
* 19285 1
+ 21130 17
= 21131 549
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 20728 21136
imp 21137 89
+ 21130 5
= 21139 549
imp 21140 89
all 21141
imp 21142 89
imp 21143 89
imp 19289 21144
imp 21145 89
imp 21146 119
imp 21138 21147
all 21148
= 617 720
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 616 21154
imp 21155 89
= 319 720
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 317 21161
imp 21162 89
imp 21163 119
imp 21156 21164
all 21165
all 21166
spec 636 142 3079
spec 21167 332 21168
spec 21149 5 21169
spec 21129 1 21170
imp 19269 21127
* 544 1
+ 21173 5
= 21174 549
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
imp 548 21179
imp 21180 89
imp 558 21181
all 21182
= 720 348
imp 21184 89
all 21185
imp 21186 89
imp 21187 89
imp 337 21188
imp 21189 89
= 339 720
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
imp 337 21195
imp 21196 89
imp 21190 21197
all 21198
all 21199
spec 641 142 3079
spec 21200 127 21201
spec 21183 17 21202
spec 21172 5 21203
mp 499 21204 3079
mp 21106 21171 21205
spec 21172 1 21203
mp 654 21207 3079
mp 21098 21206 21208
intro 21209
intro 21210
gen 21211
gen 21212
gen 21213
gen 21214
gen 21215
mp 661 21090 21216
intro 21217
mp 337 3079 3079
intro 21219
intro 21220
mp 354 3079 21221
intro 21222
dne 21223
mp 337 3079 21224
mp 352 3079 3079
intro 21226
intro 21227
mp 354 3079 21228
intro 21229
dne 21230
spec 21101 1 3079
* 458 5
+ 21233 17
= 21234 1
subst 3104 142 348 3079 6191
= 21234 42
= 500 491
spec 66 333 3079
spec 21238 1 21239
refl 339
law 21241
subst 21237 338 347 21240 21242
subst 21235 348 142 21236 21243
mp 340 21232 21244
intro 21245
mp 21103 3079 21246
intro 21247
gen 21248
mp 351 21231 21249
intro 21250
dne 21251
mp 343 21225 21252
intro 21253
intro 21254
gen 21255
gen 21256
gen 21257
gen 21258
mp 642 21218 21259
intro 21260
imp 603 89
all 21262
= 599 8928
= 6177 7629
imp 21265 4157
spec 6183 17 6184
spec 21266 598 21267
= 6272 1
+ 8878 127
+ 6271 127
= 21270 21271
= 695 593
imp 21273 89
all 21274
imp 21275 89
= 6280 542
+ 8878 142
= 21278 542
imp 21279 219
imp 21277 21280
imp 19081 21281
= 6090 2470
imp 21283 89
all 21284
imp 21285 89
+ 2372 142
= 21287 549
* 2078 1
+ 21289 394
= 21290 549
imp 21291 219
imp 21288 21292
imp 21286 21293
all 21294
= 6142 6425
imp 21296 89
all 21297
imp 21298 89
+ 2471 394
= 21300 720
* 2470 1
+ 21302 17
= 21303 720
imp 21304 219
imp 21301 21305
imp 21299 21306
all 21307
all 21308
= 592 10174
imp 21310 89
all 21311
imp 21312 89
+ 10086 127
= 21314 896
* 6425 1
+ 21316 17
= 21317 896
imp 21318 219
imp 21315 21319
imp 21313 21320
all 21321
all 21322
all 21323
all 6111
spec 611 394 3079
spec 21325 142 21326
spec 21324 17 21327
spec 21309 127 21328
spec 21295 1 21329
spec 21282 5 21330
mp 21276 21331 3079
mp 603 21332 3079
mp 600 21333 3079
mp 123 16342 21334
= 6090 2078
imp 21336 89
all 21337
imp 21338 89
= 6272 542
= 21270 542
imp 21341 294
imp 21340 21342
imp 21339 21343
= 6142 2470
imp 21345 89
all 21346
imp 21347 89
+ 2372 394
= 21349 549
+ 21289 142
= 21351 549
imp 21352 219
imp 21350 21353
imp 21348 21354
all 21355
= 6155 6425
imp 21357 89
all 21358
imp 21359 89
+ 2471 542
= 21361 720
imp 21362 21305
imp 21360 21363
all 21364
all 21365
spec 21324 127 21327
spec 21366 17 21367
spec 21356 5 21368
spec 21344 1 21369
mp 597 21370 3079
mp 600 21371 3079
mp 603 21372 3079
mp 219 21335 21373
subst 1399 5 1 21374 4491
subst 1205 1 5 21375 4309
refl 8928
law 21377
subst 21272 5 1 21376 21378
= 1 6280
subst 21380 602 394 3079 6579
subst 16058 602 8928 21379 21381
subst 21269 394 8928 21382 3079
mp 21264 21268 21383
mp 4141 3079 21384
intro 21385
gen 21386
mp 21263 3079 21387
intro 21388
dne 21389
mp 37 3079 21390
intro 21391
gen 21392
mp 620 3079 21393
intro 21394
dne 21395
intro 21396
mp 628 3079 3079
intro 21398
intro 21399
mp 630 3079 21400
intro 21401
dne 21402
mp 628 21397 21403
intro 21404
mp 630 3079 9003
intro 21406
dne 21407
mp 317 21405 21408
intro 21409
mp 631 21410 3079
intro 21411
mp 621 3079 3079
intro 21413
intro 21414
mp 623 3079 21415
intro 21416
dne 21417
mp 621 21412 21418
intro 21419
intro 8759
intro 21421
mp 623 3079 21422
intro 21423
dne 21424
mp 616 21420 21425
intro 21426
mp 624 21427 3079
intro 21428
intro 21429
gen 21430
gen 21431
gen 21432
gen 21433
mp 637 21261 21434
intro 21435
mp 612 21436 6614
intro 21437
mp 590 21438 6634
intro 21439
+ 5 347
= 21441 142
spec 5309 347 3079
* 5 458
+ 17 21444
= 21445 1
spec 5805 347 5806
subst 21446 348 142 21236 21447
mp 21442 21443 21448
intro 21449
mp 5311 3079 21450
intro 21451
gen 21452
mp 351 21231 21453
intro 21454
dne 21455
intro 21456
gen 21457
gen 21458
gen 21459
gen 21460
mp 587 21440 21461
intro 21462
* 1913 1
* 19256 17
s 21465
= 21464 21466
imp 21467 89
all 21468
imp 21469 89
imp 786 21470
all 21471
imp 21472 89
all 21473
imp 219 398
imp 259 21475
all 21476
* 15327 1
* 878 17
s 21479
= 21478 21480
imp 21481 89
all 21482
imp 21483 89
imp 453 21484
all 21485
imp 21486 89
all 21487
imp 21488 89
imp 21477 21489
imp 389 21490
spec 472 17 3079
spec 21491 5 21492
mp 523 21493 3079
mp 530 21494 3079
+ 19261 127
= 5 21496
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
imp 21110 21501
imp 21502 89
imp 729 20407
imp 713 21504
all 21505
all 21506
imp 21507 89
imp 21503 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
s 21233
* 457 394
+ 21515 17
* 21514 21516
+ 394 21517
= 21518 492
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 490 21523
imp 21524 89
* 19285 127
s 21526
* 19284 549
+ 21528 142
* 21527 21529
+ 549 21530
= 21531 551
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
imp 548 21536
imp 21537 89
imp 558 21538
imp 541 21539
all 21540
all 21541
imp 21542 89
imp 21525 21543
imp 21544 89
s 338
* 332 142
+ 21547 5
* 21546 21548
+ 142 21549
spec 21511 21550 3079
= 25 457
imp 21552 89
all 21553
imp 21554 89
spec 16825 332 16826
= 143 457
imp 21557 89
all 21558
imp 21559 89
imp 8192 136
imp 6046 21561
all 9386
spec 140 5 3079
spec 21563 127 21564
spec 21562 332 21565
mp 5229 21566 3079
+ 862 1
= 21568 457
imp 21569 89
all 21570
imp 21571 89
= 143 862
imp 21573 89
all 21574
imp 21575 89
= 2518 1014
imp 21577 89
all 21578
imp 21579 89
+ 1014 1
= 21581 5
imp 21582 89
all 21583
imp 21584 89
imp 21585 8192
imp 21580 21586
spec 15671 13888 15672
spec 21587 332 21588
= 127 13888
spec 8214 13888 8215
= 1 862
spec 56 127 3079
refl 13888
law 21594
subst 21592 13888 127 21593 21595
mp 21590 21591 21596
mp 21576 21589 21597
= 21581 598
imp 21599 89
all 21600
imp 21601 89
imp 8192 21602
imp 6002 21603
= 246 593
imp 21605 89
all 21606
imp 21607 89
= 3849 2219
imp 21609 89
all 21610
imp 21611 89
imp 123 21612
imp 21608 21613
all 21614
spec 3864 183 3865
spec 21615 127 21616
spec 21604 127 21617
spec 250 17 3079
mp 5998 21618 21619
spec 107 127 3079
mp 17066 21620 21621
mp 21572 21598 21622
mp 21560 21567 21623
mp 21555 21556 21624
mp 490 3079 21625
* 1 21548
+ 21627 142
* 21628 333
+ 21629 5
= 21550 21630
spec 21520 21628 3079
s 500
* 21633 21516
+ 394 21634
* 1 21516
+ 21636 394
* 21637 458
+ 21638 17
= 21635 21639
s 21111
* 19255 542
+ 21642 5
* 21641 21643
+ 542 21644
* 1 21643
+ 21646 542
* 21647 19256
+ 21648 5
= 21645 21649
all 21650
s 21130
* 19284 17
+ 21653 5
* 21652 21654
+ 17 21655
* 1 21654
+ 21657 17
* 21658 19285
+ 21659 5
= 21656 21660
all 21661
all 21662
spec 485 332 3079
spec 21663 142 21664
spec 21651 5 21665
spec 21640 1 21666
mp 21631 21632 21667
intro 21668
mp 21522 21626 21669
intro 21670
mp 21525 3079 21671
= 21173 21530
imp 21673 89
all 21674
imp 21675 89
* 914 1
= 21677 5
imp 21678 89
all 21679
imp 21680 89
+ 720 5
= 21682 14929
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
imp 14928 21687
imp 21688 89
imp 21681 21689
imp 14936 21690
+ 21642 127
* 21466 21692
= 184 14938
imp 21694 89
all 21695
imp 21696 89
+ 14943 17
= 896 21698
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
imp 21697 21703
imp 21704 89
* 14938 1
= 21706 5
imp 21707 89
all 21708
imp 21709 89
+ 896 5
= 21711 21698
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
imp 21697 21716
imp 21717 89
imp 21710 21718
imp 21705 21719
all 21720
* 898 1
= 21722 5
imp 21723 89
all 21724
imp 21725 89
+ 903 5
= 21727 905
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 902 21732
imp 21733 89
imp 21726 21734
imp 912 21735
all 21736
all 21737
+ 949 5
= 21739 492
imp 21740 89
all 21741
imp 21742 89
imp 21743 89
imp 490 21744
imp 21745 89
imp 504 21746
imp 19374 21747
all 21748
all 21749
all 21750
spec 518 542 3079
spec 21751 394 21752
spec 21738 5 21753
spec 21721 1 21754
spec 21691 21693 21755
mp 558 21756 3079
= 21173 21527
imp 21758 89
all 21759
imp 21760 89
* 2078 549
s 21762
* 21763 142
s 21764
= 21677 21765
imp 21766 89
all 21767
imp 21768 89
* 21765 5
= 21677 21770
imp 21771 89
all 21772
imp 21773 89
imp 21769 21774
= 21706 17
imp 21776 89
all 21777
imp 21778 89
= 21706 69
imp 21780 89
all 21781
imp 21782 89
imp 21779 21783
all 21784
spec 279 1913 3079
spec 21785 21466 21786
spec 21775 21692 21787
* 15301 1
= 21789 21765
imp 21790 89
all 21791
imp 21792 89
imp 3329 21793
spec 21794 5 3079
mp 541 21795 3079
mp 21761 21788 21796
mp 21676 21757 21797
intro 21798
intro 21799
gen 21800
gen 21801
mp 21542 21672 21802
intro 21803
mp 21545 21551 21804
intro 21805
mp 21513 3079 21806
intro 21807
gen 21808
mp 21474 21495 21809
intro 21810
dne 21811
intro 21812
intro 21813
intro 21814
gen 21815
gen 21816
gen 21817
gen 21818
mp 582 21463 21819
intro 21820
mp 490 3079 3079
intro 21822
intro 21823
mp 498 3079 21824
intro 21825
dne 21826
mp 490 3079 21827
mp 496 3079 3079
intro 21829
intro 21830
mp 498 3079 21831
intro 21832
dne 21833
+ 542 17
= 21835 21496
imp 21836 89
all 21837
imp 21838 89
= 21111 17
imp 21840 89
all 21841
+ 549 127
+ 19290 142
= 21843 21844
imp 21845 89
all 21846
imp 21847 89
* 8 19256
+ 21849 127
= 21835 21850
spec 21846 8 3079
* 18 19285
+ 21853 142
= 7629 21854
* 5 19256
+ 21856 127
refl 542
law 21858
subst 15690 542 21857 3079 21859
* 17 19285
+ 21861 142
+ 21862 1
= 21863 21854
* 19285 5
= 1 21865
refl 21111
law 21867
subst 21866 21111 17 3079 21868
subst 1501 17 21111 21869 6752
+ 21862 21865
= 21871 1
* 1 3294
* 5 3294
+ 1971 127
+ 21874 21875
+ 5 21876
+ 3284 21877
+ 21873 21878
+ 1 21879
= 1 21854
= 21854 1
+ 21874 1971
+ 5 21883
+ 3284 21884
+ 21873 21885
+ 1 21886
+ 21887 127
* 5 3471
* 17 3471
+ 21890 7220
+ 17 21891
+ 2126 21892
+ 21889 21893
+ 5 21894
+ 21895 142
= 21896 1
+ 21886 127
+ 1 21898
+ 21894 142
+ 5 21900
= 21901 8
= 21900 1
+ 21885 127
+ 21873 21904
+ 21893 142
+ 21889 21906
+ 21889 1
= 21907 21908
= 21906 1
+ 21884 127
+ 3284 21911
+ 21892 142
+ 2126 21913
+ 2126 1
= 21914 21915
= 21913 1
+ 21883 127
+ 5 21918
+ 21891 142
+ 17 21920
= 21921 25
+ 21891 1
+ 7220 1
+ 21890 21924
= 21923 21925
* 542 549
* 127 21927
+ 21928 5
+ 21929 1
+ 21928 8
= 21930 21931
all 21932
spec 23 21874 3079
spec 21933 1971 21934
spec 21926 127 21935
refl 21919
law 21937
subst 21922 21918 21876 21936 21938
+ 21892 1
+ 17 21923
= 21940 21941
spec 18424 21883 18425
spec 21942 127 21943
subst 21917 21919 21877 21939 21944
refl 21912
law 21946
subst 21916 21911 21877 21945 21947
+ 21893 1
+ 2126 21940
= 21949 21950
+ 3729 5
+ 21952 1
+ 3729 8
= 21953 21954
all 21955
spec 23 3284 3079
spec 21956 21884 21957
spec 21951 127 21958
subst 21910 21912 21878 21948 21959
refl 21905
law 21961
subst 21909 21904 21878 21960 21962
+ 21894 1
+ 21889 21949
= 21964 21965
* 17 21927
+ 21967 5
+ 21968 1
+ 21967 8
= 21969 21970
all 21971
spec 23 21873 3079
spec 21972 21885 21973
spec 21966 127 21974
subst 21903 21905 21879 21963 21975
refl 21899
law 21977
subst 21902 21898 21879 21976 21978
+ 21895 1
+ 5 21964
= 21980 21981
spec 23 1 3079
spec 22 21886 21983
spec 21982 127 21984
subst 21897 21899 21880 21979 21985
= 21854 6177
= 21853 1
+ 3294 394
+ 51 21989
* 13 21990
+ 3471 542
+ 51 21992
* 8043 21993
= 21994 1
+ 21873 3284
+ 1 21996
+ 21997 21884
+ 21889 2126
+ 5 21999
+ 22000 21892
= 22001 1
+ 21996 21884
+ 1 22003
+ 21999 21892
+ 5 22005
= 22006 8
+ 21999 1
+ 21889 21915
= 22008 22009
spec 21972 3284 21973
spec 22010 21884 22011
refl 22004
law 22013
subst 22007 22003 21886 22012 22014
+ 22000 1
+ 5 22008
= 22016 22017
spec 22 21996 21983
spec 22018 21884 22019
subst 22002 22004 21887 22015 22020
* 1 21990
* 5 21990
+ 22022 22023
* 5 21993
* 17 21993
+ 22025 22026
= 22027 1
+ 21997 22023
+ 22000 22026
= 22030 22016
= 22026 1
* 5 21989
+ 18116 22033
* 17 21992
+ 4539 22035
= 22036 1
+ 5 22033
+ 17 22035
= 22039 25
+ 3471 1
* 17 22041
+ 21890 70
= 22042 22043
* 127 8
+ 163 268
= 22045 22046
all 22047
spec 74 5 3079
spec 22048 3294 22049
spec 22044 394 22050
refl 22038
law 22052
subst 22040 22033 21883 22051 22053
+ 1 22035
= 22036 22055
refl 22034
law 22057
subst 22056 18116 5 12502 22058
subst 22037 22038 21884 22054 22059
* 17 246
+ 4539 70
= 22061 22062
spec 22048 51 22049
spec 22063 21989 22064
subst 22032 22034 21884 22060 22065
refl 22029
law 22067
subst 22031 22023 21884 22066 22068
+ 1 22026
= 22027 22070
= 22025 1
* 1 21989
+ 52 22073
* 5 21992
+ 18116 22075
= 22076 1
+ 1 22073
+ 5 22075
= 22079 8
* 5 22041
+ 21889 59
= 22081 22082
spec 73 3294 18127
spec 22083 394 22084
refl 22078
law 22086
subst 22080 22073 21996 22085 22087
+ 1 22075
= 22076 22089
refl 22074
law 22091
subst 22090 52 1 18120 22092
subst 22077 22078 21997 22088 22093
spec 18126 21989 18128
subst 22072 22074 21997 22094 22095
refl 22024
law 22097
subst 22071 22022 21997 22096 22098
subst 22028 22029 21998 22069 22099
* 8043 1
+ 59 70
= 22101 22102
spec 80 1 3079
spec 79 5 22104
spec 22103 21990 22105
subst 21995 22024 21998 22100 22106
subst 21995 21998 21887 22021 22107
* 13 19256
* 8043 19285
= 22110 22101
= 19285 1
+ 21989 51
+ 21992 51
= 22114 1
+ 51 394
+ 3294 22116
+ 3471 246
+ 51 22041
= 22118 22119
+ 21927 8
+ 21927 1
+ 5 22122
= 22121 22123
all 22124
spec 34 3294 3079
spec 22125 51 22126
spec 22120 394 22127
+ 3294 12815
+ 542 51
+ 3471 22130
= 22131 22041
spec 7701 51 7702
refl 22129
law 22134
subst 22132 12815 22116 22133 22135
+ 21992 1
+ 3471 2669
= 22137 22138
+ 21927 5
+ 22140 1
= 22141 22121
all 22142
spec 23 3294 3079
spec 22143 394 22144
spec 22139 51 22145
subst 22115 22129 22117 22136 22146
subst 22115 22117 21990 22128 22147
s 21989
= 1 22114
+ 21989 0
s 22151
+ 21992 0
s 22153
= 22154 208
add0 21989
law 22156
refl 22152
law 22158
subst 22155 22151 21989 22157 22159
addS 21989 0
law 22161
subst 22115 22152 22149 22160 22162
refl 22113
law 22164
subst 22150 22113 22149 22163 22165
= 19285 208
= 19284 1
* 12802 394
* 22116 542
= 22170 1
+ 394 3294
spec 7701 3294 7702
+ 1014 3294
+ 847 3471
+ 1 3471
= 22175 22176
spec 56 394 3079
refl 22174
law 22179
subst 22177 1014 394 22178 22180
* 22116 1
+ 55 1588
= 22182 22183
spec 17843 142 17844
spec 22184 394 22185
subst 22171 22174 22172 22181 22186
subst 22171 22172 21989 22173 22187
= 19284 7243
= 593 1
= 1 12815
= 12815 1
= 12415 208
add0 142
law 22194
refl 17854
law 22196
subst 22193 17853 142 22195 22197
addS 142 0
law 22199
subst 22192 17854 591 22198 22200
refl 8523
law 22202
subst 22191 8523 591 22201 22203
subst 22190 8523 12802 12818 22204
refl 19255
law 22206
subst 22189 591 12802 22205 22207
subst 22168 22169 21989 22188 22208
refl 19256
law 22210
subst 22167 19255 21989 22209 22211
subst 22112 22149 22113 22166 22212
subst 22112 22113 21990 22148 22213
refl 22109
law 22215
subst 22111 19256 21990 22214 22216
= 21853 19290
refl 21849
law 22219
subst 22218 8 13 8065 22220
subst 21988 22109 21991 22217 22221
subst 21988 21991 21887 22108 22222
refl 21850
law 22224
subst 21987 21849 21887 22223 22225
subst 21882 21888 21880 21986 22226
subst 21881 21850 21880 22227 22225
+ 21877 21997
+ 7220 142
+ 21890 22230
+ 17 22231
+ 22232 22000
= 22233 1
+ 3284 21876
+ 21873 22235
+ 1 22236
+ 5 22237
+ 2126 22231
+ 21889 22239
+ 5 22240
+ 17 22241
= 22242 1
+ 5 22236
+ 1 22244
+ 17 22240
+ 5 22246
= 22247 8
= 22246 1
+ 5 22235
+ 21873 22250
+ 17 22239
+ 21889 22252
= 22253 21908
+ 17 21915
+ 2126 25
= 22255 22256
spec 18410 3284 18411
spec 22257 21876 22258
refl 22251
law 22260
subst 22254 22250 21878 22259 22261
+ 17 21908
+ 21889 25
= 22263 22264
spec 18410 21873 18411
spec 22265 22235 22266
subst 22249 22251 21879 22262 22267
refl 22245
law 22269
subst 22248 22244 21879 22268 22270
spec 18410 1 18411
spec 32 22236 22272
subst 22243 22245 21880 22271 22273
+ 21876 21997
+ 5 22275
+ 22231 22000
+ 17 22277
= 22278 25
= 22277 1
+ 3284 21875
+ 21873 22281
+ 1 22282
+ 21874 22283
+ 2126 22230
+ 21889 22285
+ 5 22286
+ 21890 22287
= 22288 1
+ 21874 22282
+ 1 22290
+ 21890 22286
+ 5 22292
= 22293 8
= 22292 1
+ 21874 22281
+ 21873 22296
+ 21890 22285
+ 21889 22298
= 22299 21908
+ 21890 21915
+ 21890 1
+ 2126 22302
= 22301 22303
+ 21928 1
+ 5 22305
= 21931 22306
all 22307
spec 34 21874 3079
spec 22308 3284 22309
spec 22304 21875 22310
refl 22297
law 22312
subst 22300 22296 22235 22311 22313
+ 21890 21908
+ 21889 22302
= 22315 22316
spec 22308 21873 22309
spec 22317 22281 22318
subst 22295 22297 22236 22314 22319
refl 22291
law 22321
subst 22294 22290 22236 22320 22322
+ 21890 8
+ 5 22302
= 22324 22325
spec 22308 1 22309
spec 22326 22282 22327
subst 22289 22291 22237 22323 22328
+ 21875 21997
+ 21874 22330
+ 22230 22000
+ 21890 22332
= 22333 22302
= 22332 1
+ 3284 127
+ 21873 22336
+ 1 22337
+ 1971 22338
+ 2126 142
+ 21889 22340
+ 5 22341
+ 7220 22342
= 22343 1
+ 1971 22337
+ 1 22345
+ 7220 22341
+ 5 22347
= 22348 8
= 22347 1
+ 1971 22336
+ 21873 22351
+ 7220 22340
+ 21889 22353
= 22354 21908
+ 7220 21915
+ 2126 21924
= 22356 22357
+ 7280 8
+ 7280 1
+ 5 22360
= 22359 22361
all 22362
spec 34 1971 3079
spec 22363 3284 22364
spec 22358 127 22365
refl 22352
law 22367
subst 22355 22351 22281 22366 22368
+ 7220 21908
+ 21889 21924
= 22370 22371
spec 22363 21873 22364
spec 22372 22336 22373
subst 22350 22352 22282 22369 22374
refl 22346
law 22376
subst 22349 22345 22282 22375 22377
+ 7220 8
+ 5 21924
= 22379 22380
spec 22363 1 22364
spec 22381 22337 22382
subst 22344 22346 22283 22378 22383
+ 127 21997
+ 1971 22385
+ 142 22000
+ 7220 22387
= 22388 21924
= 22387 1
+ 127 21996
+ 1 22391
+ 142 21999
+ 5 22393
= 22394 8
= 22393 1
+ 127 3284
+ 21873 22397
+ 142 2126
+ 21889 22399
= 22400 21908
spec 7228 3284 7229
refl 22398
law 22403
subst 22401 22397 22336 22402 22404
+ 142 21908
+ 21889 143
= 22406 22407
+ 394 8
+ 5 2518
= 22409 22410
all 22411
spec 34 127 3079
spec 22412 21873 22413
spec 22408 3284 22414
subst 22396 22398 22337 22405 22415
refl 22392
law 22417
subst 22395 22391 22337 22416 22418
spec 22412 1 22413
spec 12809 21996 22420
subst 22390 22392 22338 22419 22421
refl 22386
law 22423
subst 22389 22385 22338 22422 22424
+ 22230 1
+ 7220 143
= 22426 22427
+ 7280 5
+ 22429 1
= 22430 22359
all 22431
spec 23 1971 3079
spec 22432 127 22433
spec 22428 21997 22434
subst 22335 22386 22339 22425 22435
subst 22335 22339 22283 22384 22436
refl 22331
law 22438
subst 22334 22330 22283 22437 22439
+ 22231 1
+ 21890 22426
= 22441 22442
spec 21933 21875 21934
spec 22443 21997 22444
subst 22280 22331 22284 22440 22445
subst 22280 22284 22237 22329 22446
refl 22276
law 22448
subst 22279 22275 22237 22447 22449
+ 22232 1
+ 17 22441
= 22451 22452
spec 18424 21876 18425
spec 22453 21997 22454
subst 22234 22276 22238 22450 22455
subst 22234 22238 21880 22274 22456
+ 21877 21111
+ 22232 21865
= 22459 22451
= 21865 1
* 21990 1
* 21993 5
= 22463 1
* 21989 1
+ 55 22465
* 21992 5
+ 1952 22467
= 22468 1
+ 1 22465
+ 5 22467
= 22471 8
= 22467 1
+ 5027 1588
* 3471 5
+ 22475 3360
= 22476 1
+ 21873 1588
+ 21889 3360
= 22479 21908
= 2719 7243
spec 66 394 3079
spec 22481 1 22482
refl 22478
law 22484
subst 22480 1588 3284 22483 22485
= 22476 8354
= 22475 1
* 142 3284
* 394 2126
= 22490 1
* 4037 394
* 1971 1
* 5 1588
= 22493 22494
spec 85 142 5096
spec 22495 394 22496
* 1620 394
* 1586 542
= 22499 7243
spec 3312 1 3313
refl 22498
law 22502
subst 22500 1620 4037 22501 22503
= 1 22499
spec 3758 1 3759
spec 3278 394 22506
subst 22505 22498 22489 22507 22503
subst 22491 22498 22492 22504 22508
subst 22491 22492 21873 22497 22509
* 394 3360
= 22511 1588
refl 5028
law 22513
subst 22512 1588 3284 22483 22514
* 3471 1
* 394 2719
= 22516 22517
spec 3758 394 3759
spec 22518 1 22519
subst 22488 5028 22489 22515 22520
subst 22488 22489 21873 22510 22521
refl 22474
law 22523
subst 22487 5027 21873 22522 22524
subst 22477 22478 21996 22486 22525
* 21992 1
+ 22516 2719
= 22527 22528
* 22140 1
* 21927 1
+ 22531 59
= 22530 22532
all 22533
spec 80 3294 3079
spec 22534 394 22535
spec 22529 1 22536
subst 22473 22474 21996 22526 22537
refl 22470
law 22539
subst 22472 22465 21996 22538 22540
+ 1 22467
= 22468 22542
refl 22466
law 22544
subst 22543 55 1 17540 22545
subst 22469 22470 21997 22541 22546
* 21993 1
+ 55 22527
= 22548 22549
spec 17843 21989 17844
spec 22550 1 22551
subst 22464 22466 21997 22547 22552
= 21865 64
subst 22554 19256 21990 22214 21868
subst 22461 22462 21997 22553 22555
refl 22458
law 22557
subst 22460 21111 21997 22556 22558
+ 1 21865
= 21871 22560
= 21862 1
= 21862 6177
= 21861 1
= 21861 70
refl 21856
law 22566
subst 22565 19256 21990 22214 22567
subst 22564 22023 21884 22066 22568
refl 21857
law 22570
subst 22563 21856 21884 22569 22571
subst 22562 21911 21877 21945 22572
+ 21857 21111
refl 22574
law 22575
subst 22561 21857 21877 22573 22576
subst 21872 22458 22229 22559 22577
subst 21872 22229 21880 22457 22578
subst 21872 21880 21850 22228 22579
subst 21864 21111 17 21870 22580
subst 21855 21857 542 21860 22581
mp 21851 21852 22582
intro 22583
mp 21848 3079 22584
intro 22585
gen 22586
mp 21842 3079 22587
intro 22588
dne 22589
mp 21839 3079 22590
intro 22591
gen 22592
mp 495 21834 22593
intro 22594
dne 22595
mp 509 21828 22596
intro 22597
intro 22598
intro 22599
gen 22600
gen 22601
gen 22602
gen 22603
gen 22604
mp 519 21821 22605
intro 22606
* 696 752
+ 127 22608
= 22609 1
* 1 4759
* 17 16907
* 1 22612
+ 17 929
+ 5 22614
+ 22613 22615
+ 5079 22616
+ 22611 22617
+ 64 22618
* 5 752
+ 22620 127
* 22621 591
+ 22622 17
= 1 22623
= 22623 1
+ 22613 22614
+ 5079 22626
+ 22611 22627
+ 64 22628
+ 22629 5
* 5 945
* 127 16955
* 5 22632
+ 127 3292
+ 22633 22634
+ 4993 22635
+ 22631 22636
+ 1069 22637
+ 22638 17
= 22639 1
+ 22628 5
+ 64 22641
+ 22637 17
+ 1069 22643
+ 1069 1
= 22644 22645
= 22643 1
+ 22627 5
+ 22611 22648
+ 22636 17
+ 22631 22650
+ 22631 1
= 22651 22652
= 22650 1
+ 22626 5
+ 5079 22655
+ 22635 17
+ 4993 22657
+ 4993 1
= 22658 22659
= 22657 1
+ 22614 5
+ 22613 22662
+ 22634 17
+ 22633 22664
+ 22633 1
= 22665 22666
= 22664 1
+ 5 929
+ 17 22669
+ 127 25
+ 17 128
= 22671 22672
spec 12810 5 12811
spec 22673 929 22674
+ 929 5
+ 17 22676
+ 3292 17
+ 127 22678
= 22679 128
+ 3292 1
+ 1 3292
= 22681 22682
spec 15 929 3079
spec 22683 5 22684
refl 22677
law 22686
subst 22680 22676 22669 22685 22687
+ 22634 1
+ 127 22681
= 22689 22690
spec 12826 929 12827
spec 22691 5 22692
subst 22668 22677 22670 22688 22693
subst 22668 22670 22615 22675 22694
refl 22663
law 22696
subst 22667 22662 22615 22695 22697
+ 22635 1
+ 22633 22689
= 22699 22700
* 142 17047
* 17 22702
+ 22703 5
+ 22704 1
+ 22703 8
= 22705 22706
all 22707
spec 23 22613 3079
spec 22708 22614 22709
spec 22701 5 22710
subst 22661 22663 22616 22698 22711
refl 22656
law 22713
subst 22660 22655 22616 22712 22714
+ 22636 1
+ 4993 22699
= 22716 22717
* 17 3294
+ 22719 5
+ 22720 1
+ 22719 8
= 22721 22722
all 22723
spec 23 5079 3079
spec 22724 22626 22725
spec 22718 5 22726
subst 22654 22656 22617 22715 22727
refl 22649
law 22729
subst 22653 22648 22617 22728 22730
+ 22637 1
+ 22631 22716
= 22732 22733
* 17 2086
+ 22735 5
+ 22736 1
+ 22735 8
= 22737 22738
all 22739
spec 23 22611 3079
spec 22740 22627 22741
spec 22734 5 22742
subst 22647 22649 22618 22731 22743
refl 22642
law 22745
subst 22646 22641 22618 22744 22746
+ 22638 1
+ 1069 22732
= 22748 22749
+ 22676 1
+ 929 8
= 22751 22752
all 22753
spec 23 64 3079
spec 22754 22628 22755
spec 22750 5 22756
subst 22640 22642 22619 22747 22757
= 22623 42
= 22622 1
+ 5079 17
+ 64 22761
* 22762 12760
+ 4993 127
+ 1069 22764
* 22765 12802
= 22766 1
+ 64 22611
+ 22768 22627
+ 1069 22631
+ 22770 1
+ 1069 22652
= 22771 22772
spec 22754 22611 22755
spec 22773 22627 22774
* 64 12760
* 22761 12760
+ 22776 22777
* 1069 12802
* 22764 12802
+ 22779 22780
= 22781 1
+ 22768 22777
+ 22770 22780
= 22784 22771
= 22780 1
+ 5079 22613
+ 22787 22614
+ 4993 22633
+ 22789 1
+ 4993 22666
= 22790 22791
spec 22724 22613 22725
spec 22792 22614 22793
* 5079 12760
* 17 12760
+ 22795 22796
* 4993 12802
* 127 12802
+ 22798 22799
= 22800 1
+ 22787 22796
+ 22789 22799
= 22803 22790
= 22799 1
+ 4539 929
* 127 51
+ 22807 3292
= 22808 22682
refl 22806
law 22810
subst 22809 4539 17 4540 22811
* 127 246
+ 22807 268
= 22813 22814
* 142 8
+ 761 1620
= 22816 22817
all 22818
spec 74 17 3079
spec 22819 51 22820
spec 22815 127 22821
subst 22805 22806 22614 22812 22822
refl 22802
law 22824
subst 22804 22796 22614 22823 22825
+ 1 22799
= 22800 22827
= 22798 1
* 5079 51
* 5079 127
+ 22830 22831
* 4993 51
* 4993 142
+ 22833 22834
= 22835 1
+ 5079 22831
+ 4993 22834
= 22838 22659
= 22834 1
* 929 127
* 1 22841
* 3292 142
* 5 22843
= 22844 59
spec 5144 127 5145
refl 22842
law 22847
subst 22845 22841 22612 22846 22848
* 4993 1
* 5 5142
= 22850 22851
spec 85 929 5096
spec 22852 127 22853
subst 22840 22842 22613 22849 22854
refl 22837
law 22856
subst 22839 22831 22613 22855 22857
+ 1 22834
= 22835 22859
spec 53 5079 3079
refl 22832
law 22862
subst 22860 22830 5079 22861 22863
subst 22836 22837 22787 22858 22864
* 4993 246
+ 22833 22850
= 22866 22867
* 22719 8
* 22719 5
* 22719 1
+ 22870 22871
= 22869 22872
all 22873
spec 74 5079 3079
spec 22874 51 22875
spec 22868 127 22876
subst 22829 22832 22787 22865 22877
refl 22797
law 22879
subst 22828 22795 22787 22878 22880
subst 22801 22802 22788 22826 22881
* 22764 1
+ 22850 268
= 22883 22884
* 22720 1
+ 22871 59
= 22886 22887
all 22888
spec 80 5079 3079
spec 22889 17 22890
spec 22885 12760 22891
subst 22786 22797 22788 22882 22892
subst 22786 22788 22627 22794 22893
refl 22783
law 22895
subst 22785 22777 22627 22894 22896
+ 1 22780
= 22781 22898
= 22779 1
* 64 51
* 64 127
+ 22901 22902
* 1069 51
* 1069 142
+ 22904 22905
= 22906 1
+ 64 22902
+ 1069 22905
= 22909 22645
* 1069 1
* 5 70
= 22911 22912
spec 85 5 5096
spec 22913 127 22914
refl 22908
law 22916
subst 22910 22902 22611 22915 22917
+ 1 22905
= 22906 22919
spec 53 64 3079
refl 22903
law 22922
subst 22920 22901 64 22921 22923
subst 22907 22908 22768 22918 22924
* 1069 246
+ 22904 22911
= 22926 22927
* 929 8
* 929 5
+ 22930 5114
= 22929 22931
all 22932
spec 74 64 3079
spec 22933 51 22934
spec 22928 127 22935
subst 22900 22903 22768 22925 22936
refl 22778
law 22938
subst 22899 22776 22768 22937 22939
subst 22782 22783 22769 22897 22940
* 22765 1
+ 22911 22883
= 22942 22943
* 22676 1
+ 5114 59
= 22945 22946
all 22947
spec 80 64 3079
spec 22948 22761 22949
spec 22944 12760 22950
subst 22767 22778 22769 22941 22951
subst 22767 22769 22629 22775 22952
* 22762 313
* 22765 591
= 22955 22942
refl 22954
law 22957
subst 22956 313 12760 17865 22958
* 1 591
= 22622 22960
= 22621 1
+ 64 5079
+ 22963 17
+ 1069 4993
+ 22965 1
+ 1069 22659
= 22966 22967
spec 22754 5079 22755
spec 22968 17 22969
= 22621 7629
= 22620 1
* 1 22669
* 5 25
+ 1069 59
= 22974 22975
spec 73 5 18127
spec 22976 929 22977
= 22620 59
= 752 1
= 752 42
refl 475
law 22982
subst 22981 378 929 5088 22983
subst 22980 22676 22669 22685 22984
refl 478
law 22986
subst 22979 475 22669 22985 22987
subst 22972 22973 22963 22978 22988
refl 479
law 22990
subst 22971 478 22963 22989 22991
subst 22962 22964 22762 22970 22992
refl 480
law 22994
subst 22961 479 22762 22993 22995
subst 22760 22954 22763 22959 22996
subst 22760 22763 22629 22953 22997
refl 481
law 22999
subst 22759 480 22629 22998 23000
subst 22625 22630 22619 22758 23001
subst 22624 481 22619 23002 23000
+ 22613 22669
+ 5079 23004
+ 22611 23005
+ 64 23006
+ 17 23007
+ 17 3292
+ 22633 23009
+ 4993 23010
+ 22631 23011
+ 1069 23012
+ 127 23013
= 23014 1
+ 17 23006
+ 64 23016
+ 127 23012
+ 1069 23018
= 23019 22645
= 23018 1
+ 17 23005
+ 22611 23022
+ 127 23011
+ 22631 23024
= 23025 22652
= 23024 1
+ 17 23004
+ 5079 23028
+ 127 23010
+ 4993 23030
= 23031 22659
= 23030 1
+ 22613 22670
+ 127 23009
+ 22633 23035
= 23036 22666
refl 23034
law 23038
subst 23037 22670 22615 22675 23039
+ 127 22666
+ 22633 128
= 23041 23042
spec 12810 22613 12811
spec 23043 22669 23044
subst 23033 23034 22616 23040 23045
refl 23029
law 23047
subst 23032 23028 22616 23046 23048
+ 127 22659
+ 4993 128
= 23050 23051
spec 12810 5079 12811
spec 23052 23004 23053
subst 23027 23029 22617 23049 23054
refl 23023
law 23056
subst 23026 23022 22617 23055 23057
+ 127 22652
+ 22631 128
= 23059 23060
spec 12810 22611 12811
spec 23061 23005 23062
subst 23021 23023 22618 23058 23063
refl 23017
law 23065
subst 23020 23016 22618 23064 23066
+ 127 22645
+ 1069 128
= 23068 23069
spec 12810 64 12811
spec 23070 23006 23071
subst 23015 23017 22619 23067 23072
= 22609 128
= 22608 1
+ 1 2246
+ 51 23076
* 23077 22669
+ 5 3732
+ 51 23079
* 23080 23009
= 23081 1
+ 22611 22787
+ 64 23083
+ 22669 23084
+ 22631 22789
+ 1069 23086
+ 23009 23087
= 23088 1
+ 22613 929
+ 5079 23090
+ 22611 23091
+ 64 23092
+ 5 23093
+ 22633 3292
+ 4993 23095
+ 22631 23096
+ 1069 23097
+ 17 23098
= 23099 1
+ 5 23092
+ 64 23101
+ 17 23097
+ 1069 23103
= 23104 22645
= 23103 1
+ 5 23091
+ 22611 23107
+ 17 23096
+ 22631 23109
= 23110 22652
= 23109 1
+ 5 23090
+ 5079 23113
+ 17 23095
+ 4993 23115
= 23116 22659
+ 17 22666
+ 22633 25
= 23118 23119
spec 18410 22613 18411
spec 23120 929 23121
refl 23114
law 23123
subst 23117 23113 23004 23122 23124
+ 17 22659
+ 4993 25
= 23126 23127
spec 18410 5079 18411
spec 23128 23090 23129
subst 23112 23114 23005 23125 23130
refl 23108
law 23132
subst 23111 23107 23005 23131 23133
+ 17 22652
+ 22631 25
= 23135 23136
spec 18410 22611 18411
spec 23137 23091 23138
subst 23106 23108 23006 23134 23139
refl 23102
law 23141
subst 23105 23101 23006 23140 23142
+ 17 22645
+ 1069 25
= 23144 23145
spec 18410 64 18411
spec 23146 23092 23147
subst 23100 23102 23007 23143 23148
+ 929 23084
+ 5 23150
+ 3292 23087
+ 17 23152
= 23153 25
= 23152 1
+ 929 23083
+ 64 23156
+ 3292 23086
+ 1069 23158
= 23159 22645
= 23158 1
+ 929 22787
+ 22611 23162
+ 3292 22789
+ 22631 23164
= 23165 22652
= 23164 1
+ 929 22613
+ 5079 23168
+ 3292 22633
+ 4993 23170
= 23171 22659
spec 22683 22613 22684
refl 23169
law 23174
subst 23172 23168 23090 23173 23175
+ 3292 22659
+ 4993 22681
= 23177 23178
+ 3294 8
+ 3294 1
+ 5 23181
= 23180 23182
all 23183
spec 34 929 3079
spec 23184 5079 23185
spec 23179 22613 23186
subst 23167 23169 23091 23176 23187
refl 23163
law 23189
subst 23166 23162 23091 23188 23190
+ 3292 22652
+ 22631 22681
= 23192 23193
spec 23184 22611 23185
spec 23194 22787 23195
subst 23161 23163 23092 23191 23196
refl 23157
law 23198
subst 23160 23156 23092 23197 23199
+ 3292 22645
+ 1069 22681
= 23201 23202
spec 23184 64 23185
spec 23203 23083 23204
subst 23155 23157 23093 23200 23205
refl 23151
law 23207
subst 23154 23150 23093 23206 23208
+ 23009 1
+ 17 22681
= 23210 23211
spec 18424 929 18425
spec 23212 23084 23213
subst 23089 23151 23094 23209 23214
subst 23089 23094 23007 23149 23215
* 51 22669
* 23076 22669
+ 23217 23218
* 51 23009
* 23079 23009
+ 23220 23221
= 23222 1
+ 22669 23218
+ 23009 23221
= 23225 23210
= 23221 1
+ 22611 22613
+ 22963 23228
+ 22631 22633
+ 22965 23230
= 23231 1
+ 5079 23228
+ 64 23233
+ 4993 23230
+ 1069 23235
= 23236 22645
+ 4993 22652
+ 22631 22659
= 23238 23239
+ 22719 1
+ 5 23241
= 22722 23242
all 23243
spec 34 5079 3079
spec 23244 22611 23245
spec 23240 22613 23246
refl 23234
law 23248
subst 23237 23233 23083 23247 23249
spec 22968 23228 22969
subst 23232 23234 23084 23250 23251
* 2246 22669
+ 22973 23253
* 5 23009
* 3732 23009
+ 23255 23256
= 23257 1
+ 22963 23253
+ 22965 23256
= 23260 22966
= 23256 1
* 2246 5
* 2246 929
+ 23263 23264
* 3732 17
* 3732 3292
+ 23266 23267
= 23268 1
+ 22611 23264
+ 22631 23267
= 23271 22652
= 23267 1
* 127 929
* 1 23274
* 142 3292
* 5 23276
= 23277 59
= 23276 1
* 378 127
* 751 142
= 23281 4037
refl 23280
law 23283
subst 23282 378 929 5088 23284
= 1 23281
* 142 268
= 5066 23287
spec 3279 17 3280
spec 23288 127 23289
subst 23286 23280 23274 23290 23284
subst 23279 23280 22841 23285 23291
subst 23279 22841 22612 22846 23292
refl 23275
law 23294
subst 23278 23274 22612 23293 23295
spec 5095 929 5097
subst 23273 23275 22613 23296 23297
refl 23270
law 23299
subst 23272 23264 22613 23298 23300
+ 1 23267
= 23268 23302
= 23266 1
* 1 163
* 5 161
= 23306 59
refl 23305
law 23308
subst 23307 163 4759 5009 23309
spec 5095 5 5097
subst 23304 23305 22611 23310 23311
refl 23265
law 23313
subst 23303 23263 22611 23312 23314
subst 23269 23270 23228 23301 23315
* 3732 25
+ 23266 5093
= 23317 23318
* 1787 8
* 1787 5
+ 23321 3734
= 23320 23322
all 23323
spec 74 2246 3079
spec 23324 5 23325
spec 23319 929 23326
subst 23262 23265 23228 23316 23327
refl 23259
law 23329
subst 23261 23253 23228 23328 23330
+ 1 23256
= 23257 23332
refl 23254
law 23334
subst 23333 22973 22963 22978 23335
subst 23258 23259 23229 23331 23336
* 23079 1
+ 59 5093
= 23338 23339
spec 79 2246 22104
spec 23340 22669 23341
subst 23227 23254 23229 23337 23342
subst 23227 23229 23084 23252 23343
refl 23224
law 23345
subst 23226 23218 23084 23344 23346
+ 1 23221
= 23222 23348
= 23220 1
* 51 929
+ 1952 23351
* 51 3292
+ 3848 23353
= 23354 1
+ 5 23351
+ 17 23353
= 23357 25
spec 56 929 3079
refl 23356
law 23360
subst 23358 23351 929 23359 23361
+ 1 23353
= 23354 23363
refl 23352
law 23365
subst 23364 1952 5 17832 23366
subst 23355 23356 22669 23362 23367
* 51 25
+ 3848 55
= 23369 23370
spec 18156 5 18157
spec 23371 929 23372
subst 23350 23352 22669 23368 23373
refl 23219
law 23375
subst 23349 23217 22669 23374 23376
subst 23223 23224 23085 23347 23377
* 23080 1
+ 55 23338
= 23379 23380
spec 17843 23076 17844
spec 23381 22669 23382
subst 23082 23219 23085 23378 23383
subst 23082 23085 23007 23216 23384
* 23077 475
* 23080 752
= 23387 23379
refl 23386
law 23389
subst 23388 475 22669 22985 23390
* 1 752
= 22608 23392
= 696 1
+ 23076 51
+ 23079 51
= 23396 1
+ 51 2246
+ 1 23398
+ 5 246
= 23400 18098
spec 34 1 3079
spec 33 51 23402
spec 23401 2246 23403
+ 2246 51
+ 1 23405
+ 3732 51
+ 5 23407
= 23408 8
+ 3732 1
+ 1 3732
= 23410 23411
spec 15 2246 3079
spec 23412 51 23413
refl 23406
law 23415
subst 23409 23405 23398 23414 23416
+ 23079 1
+ 5 23410
= 23418 23419
spec 22 2246 21983
spec 23420 51 23421
subst 23397 23406 23399 23417 23422
subst 23397 23399 23077 23404 23423
s 23076
= 1 23396
+ 23076 0
s 23427
+ 23079 0
s 23429
= 23430 208
add0 23076
law 23432
refl 23428
law 23434
subst 23431 23427 23076 23433 23435
addS 23076 0
law 23437
subst 23397 23428 23425 23436 23438
refl 23395
law 23440
subst 23426 23395 23425 23439 23441
= 696 208
= 598 1
* 12760 1
* 12802 5
= 23446 1
+ 55 268
+ 1952 761
= 23449 1
+ 1 268
+ 5 761
= 23452 8
refl 23451
law 23454
subst 23453 268 2246 4040 23455
+ 1 761
= 23449 23457
refl 23448
law 23459
subst 23458 55 1 17540 23460
subst 23450 23451 23076 23456 23461
spec 17839 1 17845
subst 23447 23448 23076 23462 23463
= 598 64
refl 318
law 23466
subst 23465 313 12760 17865 23467
subst 23444 23445 23076 23464 23468
refl 474
law 23470
subst 23443 318 23076 23469 23471
subst 23394 23425 23395 23442 23472
subst 23394 23395 23077 23424 23473
refl 476
law 23475
subst 23393 474 23077 23474 23476
subst 23075 23386 23078 23391 23477
subst 23075 23078 23007 23385 23478
refl 477
law 23480
subst 23074 476 23007 23479 23481
subst 22610 23008 22619 23073 23482
subst 22610 22619 481 23003 23483
gen 23484
gen 23485
gen 23486
gen 23487
mp 486 22607 23488
intro 23489
imp 453 21470
all 23491
imp 23492 89
all 23493
imp 23494 89
imp 219 23495
all 23496
spec 23496 1 3079
mp 107 23498 17593
intro 23499
imp 317 21470
all 23501
imp 23502 89
all 23503
imp 23504 89
imp 409 23505
imp 23496 23506
all 23507
imp 15400 464
all 23509
imp 23510 89
all 23511
imp 23512 89
imp 112 23513
ind 23496
s 6068
* 23516 1
* 333 0
s 23518
= 23517 23519
imp 23520 89
all 23521
imp 23522 89
imp 15400 23523
all 23524
spec 23511 0 3079
imp 112 201
imp 1970 23527
spec 5343 0 5344
spec 23528 1 23529
mp 15400 23530 3079
mp 112 23531 6651
mp 195 18618 23532
intro 23533
dne 23534
intro 23535
gen 23536
mp 23525 23526 23537
intro 23538
intro 23539
mp 23514 23515 23540
spec 21070 5 21071
mp 117 23542 21073
mp 409 23543 3079
mp 219 3079 23544
* 19285 17
s 23546
= 21478 23547
imp 23548 89
all 23549
imp 23550 89
imp 5324 23551
all 23552
imp 23553 89
all 23554
imp 23555 89
* 414 5
= 23557 21641
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
all 23562
* 544 5
= 23564 21652
imp 23565 89
all 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 786 23571
imp 17066 23572
imp 20724 23573
imp 3325 23574
imp 6058 2968
imp 259 23576
all 23577
* 715 5
s 21677
= 23579 23580
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 409 23587
imp 5311 23588
imp 23578 23589
imp 3355 23590
all 23591
imp 393 4872
imp 259 23593
all 23594
* 2008 5
* 1043 1
s 23597
= 23596 23598
imp 23599 89
all 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 409 23605
imp 405 23606
imp 23595 23607
imp 3384 23608
all 23609
all 23610
spec 430 127 3079
spec 23611 17 23612
spec 23592 17 23613
spec 23575 5 23614
mp 389 23615 3079
mp 401 23616 3079
mp 5213 23617 15350
mp 2029 23618 3079
* 21763 17
s 23620
= 21789 23621
imp 23622 89
all 23623
imp 23624 89
imp 8743 23625
all 23626
imp 23627 89
all 23628
imp 23629 89
* 15556 1
* 20959 17
s 23632
= 23631 23633
imp 23634 89
all 23635
imp 23636 89
imp 15990 23637
all 23638
imp 23639 89
all 23640
imp 23641 89
* 142 23621
+ 23643 17
* 21763 23644
s 23645
= 21789 23646
imp 23647 89
all 23648
imp 23649 89
imp 8743 23650
all 23651
* 17 21641
+ 23653 1
spec 23640 23654 3079
* 2008 1
= 23656 5
imp 23657 89
all 23658
imp 23659 89
s 21865
* 21527 23661
* 127 23661
+ 23663 5
* 19285 23664
s 23665
= 1 23646
* 21763 1
s 23668
* 142 23669
+ 23670 1
* 21763 23671
s 23672
* 21765 23669
= 23673 23674
* 20959 1
s 23676
* 5 23677
+ 23678 1
* 20959 23679
s 23680
* 20959 5
s 23682
* 23683 23677
= 23681 23684
all 23685
spec 441 19285 3079
spec 23686 127 23687
spec 23675 5 23688
refl 23666
law 23690
subst 23667 23666 23662 23689 23691
imp 3047 89
* 21765 23621
= 21789 23694
imp 23695 89
all 23696
imp 23697 89
* 20959 394
s 23699
= 23656 23700
imp 23701 89
all 23702
imp 23703 89
* 23700 5
= 23656 23705
imp 23706 89
all 23707
imp 23708 89
imp 23704 23709
= 21722 17
imp 23711 89
all 23712
imp 23713 89
= 21722 69
imp 23715 89
all 23716
imp 23717 89
imp 23714 23718
all 23719
* 208 542
s 23721
spec 279 23722 3079
spec 23720 21527 23723
spec 23710 23661 23724
= 23631 23700
imp 23726 89
all 23727
imp 23728 89
imp 3329 23729
spec 23730 1 3079
spec 224 142 6617
spec 281 142 5325
mp 8743 23733 3079
mp 10028 23732 23734
mp 23693 23735 3079
mp 760 23731 23736
mp 21793 23725 23737
mp 23698 3079 23738
intro 23739
* 20959 127
s 23741
* 23700 23742
= 23631 23743
imp 23744 89
all 23745
imp 23746 89
subst 1205 1 142 3079 4309
* 9175 1
= 23749 5
imp 23750 89
all 23751
imp 23752 89
* 23661 21527
= 1 23694
* 21765 1
* 1 21765
= 23756 23757
spec 66 21527 3079
spec 23758 23661 23759
refl 23662
law 23761
subst 23755 23662 23754 23760 23762
* 9138 1
= 23764 23621
imp 23765 89
all 23766
imp 23767 89
= 23749 23742
imp 23769 89
all 23770
imp 23771 89
* 23742 5
= 23749 23773
imp 23774 89
all 23775
imp 23776 89
imp 23772 23777
* 2470 896
s 23779
* 23780 1
= 23781 17
imp 23782 89
all 23783
imp 23784 89
= 23781 69
imp 23786 89
all 23787
imp 23788 89
imp 23785 23789
all 23790
spec 279 2845 3079
spec 23791 23661 23792
spec 23778 21527 23793
* 2845 17
= 23795 23661
spec 23766 17 3079
mp 23796 23797 3079
intro 23798
mp 23768 23794 23799
subst 23753 23754 23662 23763 23800
subst 23747 142 1 23748 23801
mp 23698 3079 23802
intro 23803
mp 23693 23740 23804
intro 23805
dne 23806
subst 23660 23662 23666 23692 23807
intro 23808
gen 23809
mp 23652 23655 23810
intro 23811
mp 23642 3079 23812
intro 23813
gen 23814
mp 23560 3079 23815
intro 23816
dne 23817
mp 23630 3079 23818
intro 23819
gen 23820
mp 23563 23619 23821
intro 23822
dne 23823
mp 23556 3079 23824
intro 23825
gen 23826
mp 23494 23545 23827
intro 23828
dne 23829
intro 23830
intro 23831
gen 23832
mp 23508 23541 23833
mp 23497 23500 23834
intro 23835
intro 23836
gen 23837
gen 23838
mp 473 23490 23839
intro 23840
* 17 17641
+ 23842 5
* 127 23843
s 23844
= 23845 1
* 5 1361
* 1 23847
+ 2552 1069
+ 23848 23849
+ 51 23850
s 378
* 23852 17641
= 1 23853
= 23853 1
+ 51 1069
+ 51 2552
* 23856 23857
+ 51 929
* 23859 17675
= 23860 1
+ 23848 1069
+ 23857 23862
* 5 22612
+ 23864 929
+ 17675 23865
= 23866 1
+ 2552 23862
+ 51 23868
+ 4759 23865
+ 51 23870
= 23871 246
+ 23864 1
+ 4759 23873
+ 4759 1
+ 23864 23875
= 23874 23876
+ 945 8
+ 5 17679
= 23878 23879
all 23880
spec 34 2552 3079
spec 23881 23848 23882
spec 23877 1069 23883
refl 23869
law 23885
subst 23872 23868 23850 23884 23886
+ 17675 1
+ 51 23875
= 23888 23889
spec 18100 2552 18101
spec 23890 23862 23891
subst 23867 23869 23851 23887 23892
* 51 23857
* 1069 23857
+ 23894 23895
* 51 17675
* 929 17675
+ 23897 23898
= 23899 1
+ 23857 23895
+ 17675 23898
= 23902 23888
= 23898 1
+ 1069 23848
+ 1 929
= 930 23906
spec 15 1069 3079
spec 23907 23848 23908
* 1069 2552
+ 22904 23910
* 929 51
* 929 4759
+ 23912 23913
= 23914 1
+ 1069 23910
+ 929 23913
= 23917 930
= 23913 1
* 1 1361
* 5 23920
* 5 16907
* 17 23922
= 23923 1
* 64 1361
spec 22913 1361 22914
* 59 1361
* 69 16907
* 1 16907
= 23928 23929
refl 23927
law 23931
subst 23930 59 64 3195 23932
= 1 23928
spec 3740 1 3741
spec 84 1361 23935
subst 23934 23927 23921 23936 23932
subst 23924 23927 23925 23933 23937
subst 23924 23925 23848 23926 23938
* 17 2552
* 5 23940
* 127 4759
* 17 23942
= 23943 70
= 23942 1
* 2552 17
spec 5121 17 5122
* 70 17
* 163 127
= 23949 2246
refl 23948
law 23951
subst 23950 70 2552 4626 23952
= 1 23949
spec 3739 17 5132
subst 23954 23948 23940 23955 23952
subst 23945 23948 23946 23953 23956
subst 23945 23946 23920 23947 23957
refl 23941
law 23959
subst 23944 23940 23920 23958 23960
spec 7355 2552 7356
subst 23919 23941 23921 23961 23962
subst 23919 23921 23848 23939 23963
refl 23916
law 23965
subst 23918 23910 23848 23964 23966
+ 1 23913
= 23914 23968
spec 53 1069 3079
refl 23911
law 23971
subst 23969 22904 1069 23970 23972
subst 23915 23916 23905 23967 23973
* 929 246
+ 23912 5114
= 23975 23976
* 3292 8
+ 4995 5142
= 23978 23979
all 23980
spec 74 1069 3079
spec 23981 51 23982
spec 23977 2552 23983
subst 23904 23911 23905 23974 23984
subst 23904 23905 23862 23909 23985
refl 23901
law 23987
subst 23903 23895 23862 23986 23988
+ 1 23898
= 23899 23990
= 23897 1
* 51 2552
+ 1233 23993
* 51 4759
+ 1233 23995
= 23996 1
+ 51 23993
+ 51 23995
= 23999 246
spec 56 2552 3079
refl 23998
law 24002
subst 24000 23993 2552 24001 24003
+ 1 23995
= 23996 24005
refl 23994
law 24007
subst 24006 1233 51 3836 24008
subst 23997 23998 23857 24004 24009
spec 18152 2552 18158
subst 23992 23994 23857 24010 24011
refl 23896
law 24013
subst 23991 23894 23857 24012 24014
subst 23900 23901 23863 23989 24015
* 23859 1
+ 55 5114
= 24017 24018
spec 17843 1069 17844
spec 24019 23857 24020
subst 23861 23896 23863 24016 24021
subst 23861 23863 23851 23893 24022
* 23856 432
* 23859 17641
= 24025 24017
= 17641 1
+ 2552 51
+ 1 4759
= 23875 24029
spec 15 2552 3079
spec 24030 51 24031
s 2552
= 1 17678
= 17678 1
+ 2552 0
s 24036
= 17694 208
add0 2552
law 24039
refl 24037
law 24041
subst 24038 24036 2552 24040 24042
addS 2552 0
law 24044
subst 24035 24037 24033 24043 24045
refl 24028
law 24047
subst 24034 24028 24033 24046 24048
= 17641 208
refl 432
law 24051
subst 24050 70 2552 4626 24052
subst 24027 24033 24028 24049 24053
subst 24027 24028 23857 24032 24054
refl 24024
law 24056
subst 24026 432 23857 24055 24057
* 1 17641
= 23853 24059
= 23852 1
+ 1069 51
spec 23907 51 23908
+ 929 51
= 1 24064
= 24064 1
+ 1069 0
s 24067
+ 929 0
s 24069
= 24070 208
add0 1069
law 24072
refl 24068
law 24074
subst 24071 24067 1069 24073 24075
addS 1069 0
law 24077
subst 24066 24068 1070 24076 24078
refl 24062
law 24080
subst 24065 24062 1070 24079 24081
= 23852 208
refl 437
law 24084
subst 24083 69 1069 4394 24085
subst 24061 1070 24062 24082 24086
subst 24061 24062 23856 24063 24087
refl 438
law 24089
subst 24060 437 23856 24088 24090
subst 23855 24024 23858 24058 24091
subst 23855 23858 23851 24023 24092
subst 23854 438 23851 24093 24090
+ 23850 51
+ 4759 929
+ 23864 24096
+ 24097 51
= 24098 1
+ 51 23849
+ 23848 24100
+ 23864 246
+ 51 23873
= 24102 24103
* 17 22632
+ 24105 8
+ 24105 1
+ 5 24107
= 24106 24108
all 24109
spec 34 23848 3079
spec 24110 51 24111
spec 24104 23849 24112
+ 23849 51
+ 23848 24114
+ 24096 51
+ 23864 24116
= 24117 23873
= 24116 1
+ 2552 23856
+ 4759 246
= 24121 23889
spec 23881 51 23882
spec 24122 1069 24123
+ 2552 24062
+ 4759 24064
= 24126 23875
refl 24125
law 24128
subst 24127 24062 23856 24063 24129
+ 24096 1
+ 4759 930
= 24131 24132
+ 945 5
+ 24134 1
= 24135 23878
all 24136
spec 23 2552 3079
spec 24137 1069 24138
spec 24133 51 24139
subst 24119 24125 24120 24130 24140
subst 24119 24120 24100 24124 24141
refl 24115
law 24143
subst 24118 24114 24100 24142 24144
+ 24097 1
+ 23864 24131
= 24146 24147
+ 24105 5
+ 24149 1
= 24150 24106
all 24151
spec 23 23848 3079
spec 24152 23849 24153
spec 24148 51 24154
subst 24099 24115 24101 24145 24155
subst 24099 24101 23851 24113 24156
s 23850
= 1 24098
+ 23850 0
s 24160
+ 24097 0
s 24162
= 24163 208
add0 23850
law 24165
refl 24161
law 24167
subst 24164 24160 23850 24166 24168
addS 23850 0
law 24170
subst 24099 24161 24158 24169 24171
refl 24095
law 24173
subst 24159 24095 24158 24172 24174
= 23845 208
= 23844 1
* 1 1069
+ 24178 5
+ 1 24179
* 17 24180
* 5 929
+ 24182 17
+ 5 24183
* 127 24184
= 24185 1
* 17 24179
+ 70 24187
* 127 24183
+ 163 24189
= 24190 1
+ 2552 24187
+ 4759 24189
= 24193 23875
= 24189 1
* 17 24178
+ 24196 69
* 127 24182
+ 24198 378
= 24199 1
+ 23848 69
+ 23864 378
= 24202 23873
refl 24201
law 24204
subst 24203 69 1069 4394 24205
+ 1 378
= 24199 24207
= 24198 1
* 17 1069
* 1 24210
* 5 23274
= 24212 59
= 23274 1
* 1069 17
spec 7355 17 7356
* 69 17
= 23280 2246
refl 24217
law 24219
subst 24218 69 1069 4394 24220
= 1 23280
spec 7365 17 7366
subst 24222 24217 24210 24223 24220
subst 24214 24217 24215 24221 24224
subst 24214 24215 23847 24216 24225
refl 24211
law 24227
subst 24213 24210 23847 24226 24228
* 2552 1069
spec 5121 1069 5122
* 70 1069
* 163 929
= 24233 5079
refl 24232
law 24235
subst 24234 70 2552 4626 24236
= 1 24233
spec 3739 1069 5132
subst 24238 24232 24196 24239 24236
subst 24209 24232 24230 24237 24240
subst 24209 24230 24211 24231 24241
subst 24209 24211 23848 24229 24242
refl 24197
law 24244
subst 24208 24196 23848 24243 24245
subst 24200 24201 23862 24206 24246
+ 24182 1
* 127 24248
+ 24198 268
= 24249 24250
spec 22819 24178 22820
spec 24251 5 24252
subst 24195 24197 23862 24247 24253
refl 24192
law 24255
subst 24194 24187 23862 24254 24256
+ 1 24189
= 24190 24258
refl 24188
law 24260
subst 24259 70 2552 4626 24261
subst 24191 24192 23868 24257 24262
spec 22819 1 22820
spec 22047 24179 24264
subst 24186 24188 23868 24263 24265
subst 24186 23868 23850 23884 24266
= 23844 268
= 23843 1
+ 24179 1
+ 24183 5
= 24271 1
+ 24178 13
+ 24182 8
+ 5 24248
= 24274 24275
* 17 3292
+ 24277 8
+ 24277 1
+ 5 24279
= 24278 24280
all 24281
spec 34 24178 3079
spec 24282 1 24283
spec 24276 5 24284
+ 24178 8
+ 24182 18
= 24287 24248
refl 24286
law 24289
subst 24288 8 13 8065 24290
+ 24183 1
+ 24182 25
= 24292 24293
+ 24277 5
+ 24295 1
= 24296 24278
all 24297
spec 23 24178 3079
spec 24298 5 24299
spec 24294 1 24300
subst 24272 24286 24273 24291 24301
subst 24272 24273 24180 24285 24302
= 23843 13
= 23842 1
* 5 23857
* 17 17675
= 24307 1
+ 5 24178
spec 5805 24178 5806
* 5 2552
+ 18116 24311
* 17 4759
+ 4539 24313
= 24314 1
+ 5 24311
+ 17 24313
= 24317 25
= 24313 1
* 64 17
spec 22913 17 22914
* 59 17
* 69 127
= 24323 2246
refl 24322
law 24325
subst 24324 59 64 3195 24326
= 1 24323
spec 84 17 23935
subst 24328 24322 24311 24329 24326
subst 24319 24322 24320 24327 24330
subst 24319 24320 24178 24321 24331
refl 24316
law 24333
subst 24318 24311 24178 24332 24334
+ 1 24313
= 24314 24336
refl 24312
law 24338
subst 24337 18116 5 12502 24339
subst 24315 24316 24309 24335 24340
spec 22063 2552 22064
subst 24308 24312 24309 24341 24342
subst 24308 24309 24179 24310 24343
= 23842 70
refl 433
law 24346
subst 24345 432 23857 24055 24347
subst 24305 24306 24179 24344 24348
refl 434
law 24350
subst 24304 433 24179 24349 24351
subst 24269 24270 24180 24303 24352
refl 435
law 24354
subst 24268 434 24180 24353 24355
subst 24177 24181 23850 24267 24356
refl 436
law 24358
subst 24176 435 23850 24357 24359
subst 23846 24158 24095 24175 24360
subst 23846 24095 23851 24157 24361
subst 23846 23851 438 24094 24362
gen 24363
gen 24364
gen 24365
mp 442 23841 24366
intro 24367
* 878 5
* 2845 1
s 24370
= 24369 24371
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
= 58 394
imp 24379 89
all 24380
spec 20723 208 3079
mp 250 24382 8840
spec 5332 127 5345
+ 208 5
= 24385 17
spec 451 5 3079
+ 6 17
= 24388 1
+ 51 13
+ 183 5
= 1 24391
= 24391 1
+ 12758 5
= 24394 1
+ 51 18
= 24396 246
refl 18098
law 24398
subst 24397 8 13 8065 24399
spec 18511 1 18512
subst 24395 18098 24390 24400 24401
= 24391 13
refl 7
law 24404
subst 24403 6 8544 8562 24405
subst 24393 18097 24390 24402 24406
subst 24392 7 24390 24407 24405
+ 246 5
spec 18099 5 18102
= 24388 42
refl 24385
law 24412
subst 24411 208 246 8609 24413
subst 24389 24409 24390 24410 24414
subst 24389 24390 7 24408 24415
subst 24389 7 17 3079 24416
mp 24386 24387 24417
intro 24418
mp 453 24384 24419
mp 16974 24420 3079
mp 786 24383 24421
* 9153 5
s 23764
= 24423 24424
imp 24425 89
all 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
* 878 1
* 877 877
* 877 24433
s 24434
= 24432 24435
imp 24436 89
all 24437
= 246 877
imp 24439 89
all 24440
imp 24441 89
spec 376 410 3079
= 246 598
imp 24444 89
all 24445
imp 24446 89
imp 259 24447
imp 6002 24448
spec 266 183 3079
spec 24449 394 24450
mp 5998 24451 21619
mp 3355 24452 3079
mp 24442 24443 24453
* 9190 5
s 23749
= 24455 24456
imp 24457 89
all 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
* 591 9152
* 17221 24464
+ 24465 5
* 9153 24466
= 24467 24424
imp 24468 89
all 24469
imp 24470 89
* 313 877
* 6095 24472
+ 24473 1
spec 24461 24474 3079
* 878 24474
* 2845 24473
s 24477
= 24476 24478
spec 24469 24473 3079
= 24467 1
* 878 24473
+ 24482 24432
* 9153 24465
+ 24484 24423
= 24485 1
+ 24482 24435
* 9152 9152
* 9152 24488
s 24489
+ 24484 24490
= 24491 1
* 543 24473
s 24493
+ 24482 24494
* 913 24465
s 24496
+ 24484 24497
= 24498 1
+ 878 543
* 24500 24473
s 24501
+ 9153 913
* 24503 24465
s 24504
* 1 24465
s 24506
= 24505 24507
= 1 9138
= 9138 1
+ 313 183
* 24511 542
s 24512
+ 591 313
* 24514 549
s 24515
= 24516 1
+ 877 543
s 24518
= 1 24503
+ 9153 1
+ 9152 1
s 24522
= 24521 24523
spec 11 877 3079
spec 24524 543 24525
refl 24500
law 24527
subst 24520 24500 24519 24526 24528
= 24516 208
* 24514 1
+ 601 318
= 24531 24532
+ 593 5
* 24534 1
+ 8878 59
= 24535 24536
all 24537
spec 80 313 3079
spec 24538 183 24539
spec 24533 542 24540
refl 24513
law 24542
subst 24530 24512 24518 24541 24543
subst 24517 24519 24500 24529 24544
s 3266
= 9138 24546
+ 313 17
s 24548
= 1 24514
addS 313 17
law 24551
refl 24511
law 24553
subst 24550 24511 24549 24552 24554
= 593 208
+ 591 127
= 1 24557
refl 24548
law 24559
subst 24558 24548 142 3079 24560
refl 591
law 24562
subst 24556 142 24548 24561 24563
subst 22190 24549 24511 24555 24564
refl 2845
law 24566
subst 24547 591 24511 24565 24567
subst 24510 24513 24500 24545 24568
subst 24509 2845 24500 24569 24567
refl 24502
law 24571
subst 24508 24500 2845 24570 24572
+ 24482 24493
s 24574
+ 24484 24496
s 24576
= 24577 208
= 1 24504
* 24503 1
* 9153 1
* 913 1
+ 24581 24582
= 24580 24583
+ 9190 5
* 24585 1
* 9190 1
+ 24587 59
= 24586 24588
all 24589
spec 80 878 3079
spec 24590 543 24591
spec 24584 24473 24592
refl 24501
law 24594
subst 24579 24501 24574 24593 24595
refl 24575
law 24597
subst 24578 24574 24501 24596 24598
addS 24482 24493
law 24600
subst 24499 24575 24502 24599 24601
subst 24499 24502 24478 24573 24602
+ 24484 208
= 24491 24604
= 1 24496
= 24496 1
* 183 6095
* 542 24472
* 24608 24609
* 549 24464
* 1 24611
= 24612 24489
* 313 17221
= 1 24614
= 24614 1
* 313 6080
* 591 17212
= 24618 601
refl 24617
law 24620
subst 24619 6080 542 3079 24621
+ 24182 4759
+ 1069 24623
+ 5 24624
= 1 24618
= 24618 1
+ 5 1069
* 12760 24628
* 12802 22614
= 24630 1
+ 24628 24623
+ 22614 1
+ 17 930
= 24633 24634
spec 18424 1069 18425
spec 24635 24623 24636
* 51 24628
* 127 24628
+ 24638 24639
* 51 22614
* 142 22614
+ 24641 24642
= 24643 1
+ 24628 24639
+ 22614 24642
= 24646 24633
= 24642 1
+ 4759 24182
spec 17681 24182 17682
* 127 1069
+ 163 24651
* 142 929
+ 161 24653
= 24654 1
+ 4759 24651
+ 945 24653
= 24657 17679
= 24653 1
* 5 378
* 17 751
= 24661 70
refl 24660
law 24663
subst 24662 378 929 5088 24664
* 4759 17
spec 5004 17 5005
* 163 17
* 161 127
= 24669 2246
refl 24668
law 24671
subst 24670 163 4759 5009 24672
= 1 24669
spec 5015 17 5016
subst 24674 24668 24651 24675 24672
subst 24659 24668 24666 24673 24676
subst 24659 24666 24660 24667 24677
subst 24659 24660 24182 24665 24678
refl 24656
law 24680
subst 24658 24651 24182 24679 24681
+ 1 24653
= 24654 24683
refl 24652
law 24685
subst 24684 163 4759 5009 24686
subst 24655 24656 24649 24682 24687
* 142 25
+ 161 1620
= 24689 24690
* 394 8
+ 1586 1588
= 24692 24693
all 24694
spec 74 127 3079
spec 24695 5 24696
spec 24691 1069 24697
subst 24648 24652 24649 24688 24698
subst 24648 24649 24623 24650 24699
refl 24645
law 24701
subst 24647 24639 24623 24700 24702
+ 1 24642
= 24643 24704
= 24641 1
* 51 1069
+ 1952 24707
+ 3848 23351
= 24709 1
+ 5 24707
+ 17 23351
= 24712 25
spec 56 1069 3079
refl 24711
law 24715
subst 24713 24707 1069 24714 24716
+ 1 23351
= 24709 24718
refl 24708
law 24720
subst 24719 1952 5 17832 24721
subst 24710 24711 24628 24717 24722
spec 23371 1069 23372
subst 24706 24708 24628 24723 24724
refl 24640
law 24726
subst 24705 24638 24628 24725 24727
subst 24644 24645 24632 24703 24728
spec 17839 24628 17845
subst 24631 24640 24632 24729 24730
subst 24631 24632 24625 24637 24731
* 12760 6080
* 12802 17212
= 24734 17837
= 17212 1
* 12758 5
* 12760 17
= 24738 1
+ 1952 69
+ 3848 378
= 24741 1
+ 5 69
+ 17 378
= 24744 25
refl 24743
law 24746
subst 24745 69 1069 4394 24747
= 24741 24207
refl 24740
law 24750
subst 24749 1952 5 17832 24751
subst 24742 24743 24628 24748 24752
= 23445 23448
spec 17843 17 17844
spec 24754 5 24755
subst 24739 24740 24628 24753 24756
= 17212 2552
refl 6080
law 24759
subst 24758 183 12758 12792 24760
subst 24736 24737 24628 24757 24761
refl 24733
law 24763
subst 24735 6080 24628 24762 24764
* 1 17212
= 24618 24766
subst 24767 313 12760 17865 24621
subst 24627 24733 24629 24765 24768
subst 24627 24629 24625 24732 24769
subst 24626 24617 24625 24770 24621
* 12758 17815
+ 17 945
* 12760 24773
= 24774 1
+ 1069 24182
+ 17815 24776
+ 929 24277
+ 24773 24778
= 24779 1
+ 4759 24776
+ 5 24781
+ 945 24778
+ 17 24783
= 24784 25
= 24783 1
+ 1069 24649
+ 945 24277
+ 929 24788
= 24789 930
refl 24787
law 24791
subst 24790 24649 24623 24650 24792
+ 945 930
+ 929 17679
= 24794 24795
+ 2086 8
+ 2086 1
+ 5 24798
= 24797 24799
all 24800
spec 34 4759 3079
spec 24801 1069 24802
spec 24796 24182 24803
subst 24786 24787 24624 24793 24804
refl 24782
law 24806
subst 24785 24781 24624 24805 24807
+ 24773 1
+ 17 17679
= 24809 24810
spec 18424 4759 18425
spec 24811 24776 24812
subst 24780 24782 24625 24808 24813
* 51 17815
* 17 17815
+ 24815 24816
* 51 24773
* 127 24773
+ 24818 24819
= 24820 1
+ 17815 24816
+ 24773 24819
= 24823 24809
= 24819 1
+ 69 24313
* 127 945
+ 378 24827
= 24828 1
+ 1069 24313
+ 929 24827
= 24831 930
= 24827 1
* 1069 127
spec 7355 127 7356
* 378 142
= 24836 4037
refl 24323
law 24838
subst 24837 69 1069 4394 24839
= 1 24836
spec 7365 127 7366
subst 24841 24323 24313 24842 24839
subst 24833 24323 24834 24840 24843
subst 24833 24834 24182 24835 24844
refl 24830
law 24846
subst 24832 24313 24182 24845 24847
+ 1 24827
= 24828 24849
refl 24826
law 24851
subst 24850 69 1069 4394 24852
subst 24829 24830 24776 24848 24853
* 127 25
+ 378 268
= 24855 24856
spec 22819 5 22820
spec 24857 4759 24858
subst 24825 24826 24776 24854 24859
refl 24822
law 24861
subst 24824 24816 24776 24860 24862
+ 1 24819
= 24820 24864
= 24818 1
+ 1952 23995
* 51 945
+ 3848 24868
= 24869 1
+ 5 23995
+ 17 24868
= 24872 25
spec 56 4759 3079
refl 24871
law 24875
subst 24873 23995 4759 24874 24876
+ 1 24868
= 24869 24878
refl 24867
law 24880
subst 24879 1952 5 17832 24881
subst 24870 24871 17815 24877 24882
spec 23371 4759 23372
subst 24866 24867 17815 24883 24884
refl 24817
law 24886
subst 24865 24815 17815 24885 24887
subst 24821 24822 24777 24863 24888
spec 24754 17815 24755
subst 24775 24817 24777 24889 24890
subst 24775 24777 24625 24814 24891
* 12758 6095
* 12760 17221
= 24894 23445
refl 24893
law 24896
subst 24895 6095 17815 17869 24897
* 1 17221
= 24614 24899
refl 24608
law 24901
subst 24900 183 12758 12792 24902
subst 24616 24893 24772 24898 24903
subst 24616 24772 24625 24892 24904
subst 24616 24625 24617 24771 24905
subst 24616 24617 877 24622 24906
subst 24615 24608 877 24907 24902
* 9152 1
= 24909 24489
= 1 24611
= 24611 1
* 542 313
* 24913 877
* 549 591
* 24915 9152
* 1 9152
= 24916 24917
spec 3267 313 3268
refl 24914
law 24920
subst 24918 24913 877 24919 24921
= 1 24916
* 24915 1
* 549 601
= 24924 24925
spec 3303 313 3304
spec 24926 877 24927
subst 24923 24914 24609 24928 24921
subst 24912 24914 24433 24922 24929
refl 24609
law 24931
subst 24911 24609 24433 24930 24932
refl 24434
law 24934
subst 24910 24433 24609 24933 24935
subst 24613 877 24608 24908 24936
* 17221 1
* 913 24938
* 24614 3265
= 24939 24940
* 14937 59
* 598 5577
= 24942 24943
all 24944
* 6271 59
* 2219 70
= 24946 24947
all 24948
all 24949
spec 384 183 3079
spec 24950 542 24951
spec 24945 6095 24952
spec 24941 24472 24953
subst 24607 24610 24434 24937 24954
refl 24493
law 24956
subst 24606 24493 24434 24955 24957
refl 24487
law 24959
subst 24605 24434 24493 24958 24960
subst 24492 24495 24478 24603 24961
+ 24484 1
= 24485 24963
refl 24483
law 24965
subst 24964 24432 24435 3079 24966
subst 24486 24487 24478 24962 24967
+ 24465 1
* 9153 24969
+ 24484 24581
= 24970 24971
* 9190 8
+ 24455 24587
= 24973 24974
all 24975
spec 74 878 3079
spec 24976 24473 24977
spec 24972 1 24978
subst 24481 24483 24478 24968 24979
mp 24479 24480 24980
intro 24981
mp 24471 24475 24982
intro 24983
mp 24463 3079 24984
intro 24985
gen 24986
mp 24438 24454 24987
intro 24988
dne 24989
mp 24431 3079 24990
intro 24991
gen 24992
mp 24381 24422 24993
intro 24994
dne 24995
mp 24378 3079 24996
intro 24997
gen 24998
mp 408 3079 24999
intro 25000
dne 25001
intro 25002
intro 25003
intro 25004
intro 25005
gen 25006
gen 25007
gen 25008
gen 25009
mp 431 24368 25010
intro 25011
* 751 69
= 25013 1
* 127 83
* 127 69
* 142 25016
= 25017 1
* 127 22912
* 161 163
= 1 25020
spec 5015 70 5016
refl 380
law 25023
subst 25021 380 25019 25022 25024
= 25017 1620
= 25016 1
* 17 163
= 1 25028
= 25028 1
= 25028 70
refl 22912
law 25032
subst 25031 70 2552 4626 25033
subst 25030 24311 24178 24332 25034
subst 25029 22912 24178 25035 25033
* 17 64
= 24651 1
* 1 69
= 24660 59
refl 25039
law 25041
subst 25040 69 1069 4394 25042
* 2552 5
spec 5121 5 5122
* 70 5
= 24668 2552
refl 25046
law 25048
subst 25047 70 2552 4626 25049
= 1 24668
spec 3739 5 5132
subst 25051 25046 25037 25052 25049
subst 25038 25046 25044 25050 25053
subst 25038 25044 25039 25045 25054
subst 25038 25039 24178 25043 25055
= 25016 268
refl 83
law 25058
subst 25057 59 64 3195 25059
subst 25027 25037 24178 25056 25060
subst 25027 24178 22912 25036 25061
refl 25015
law 25063
subst 25026 83 22912 25062 25064
subst 25018 25019 380 25025 25065
spec 23288 59 23289
subst 25014 25015 380 25066 25067
gen 25068
gen 25069
gen 25070
gen 25071
mp 385 25012 25072
intro 25073
* 17 1361
s 25075
= 6083 25076
imp 25077 89
all 25078
imp 25079 89
s 59
* 6 25081
= 25082 371
spec 25078 25081 3079
s 64
* 208 25085
* 1 16721
s 25087
= 25086 25088
* 6 5
s 25090
* 9237 25091
= 25092 1
+ 16721 25087
+ 16721 25094
+ 16721 25095
+ 1 25096
+ 1 25097
+ 1 25098
+ 51 25099
+ 51 25100
* 208 17172
s 25102
* 6 1243
s 25104
= 1 25105
= 25105 1
+ 25100 51
+ 369 370
+ 369 25109
+ 369 25110
+ 5 25111
+ 5 25112
+ 5 25113
+ 51 25114
+ 25115 51
= 25116 1
+ 25099 51
+ 51 25118
+ 25114 51
+ 51 25120
= 25121 246
= 25120 1
+ 51 25098
+ 1 25124
spec 23401 25098 23403
+ 25098 51
+ 1 25127
+ 25113 51
+ 5 25129
= 25130 8
= 25129 1
+ 51 25097
+ 1 25133
spec 23401 25097 23403
+ 25097 51
+ 1 25136
+ 25112 51
+ 5 25138
= 25139 8
= 25138 1
+ 51 25096
+ 1 25142
spec 23401 25096 23403
+ 25096 51
+ 1 25145
+ 25111 51
+ 5 25147
= 25148 8
= 25147 1
+ 51 25095
+ 16721 25151
+ 369 246
= 25153 18220
spec 18211 51 18212
spec 25154 25095 25155
+ 25095 51
+ 16721 25157
+ 25110 51
+ 369 25159
= 25160 1249
= 25159 1
+ 51 25094
+ 16721 25163
spec 25154 25094 25155
+ 25094 51
+ 16721 25166
+ 25109 51
+ 369 25168
= 25169 1249
= 25168 1
+ 51 25087
+ 16721 25172
spec 25154 25087 25155
+ 25087 51
+ 16721 25175
+ 370 51
+ 369 25177
= 25178 1249
+ 370 1
+ 1 370
= 25180 25181
spec 15 25087 3079
spec 25182 51 25183
refl 25176
law 25185
subst 25179 25175 25172 25184 25186
+ 25109 1
+ 369 25180
= 25188 25189
+ 1361 5
+ 25191 1
= 25192 18208
all 25193
spec 23 16721 3079
spec 25194 25087 25195
spec 25190 51 25196
subst 25171 25176 25173 25187 25197
subst 25171 25173 25163 25174 25198
refl 25167
law 25200
subst 25170 25166 25163 25199 25201
+ 25110 1
+ 369 25188
= 25203 25204
spec 25194 25094 25195
spec 25205 51 25206
subst 25162 25167 25164 25202 25207
subst 25162 25164 25151 25165 25208
refl 25158
law 25210
subst 25161 25157 25151 25209 25211
+ 25111 1
+ 369 25203
= 25213 25214
spec 25194 25095 25195
spec 25215 51 25216
subst 25150 25158 25152 25212 25217
subst 25150 25152 25142 25156 25218
refl 25146
law 25220
subst 25149 25145 25142 25219 25221
+ 25112 1
+ 5 25213
= 25223 25224
spec 22 25096 21983
spec 25225 51 25226
subst 25141 25146 25143 25222 25227
subst 25141 25143 25133 25144 25228
refl 25137
law 25230
subst 25140 25136 25133 25229 25231
+ 25113 1
+ 5 25223
= 25233 25234
spec 22 25097 21983
spec 25235 51 25236
subst 25132 25137 25134 25232 25237
subst 25132 25134 25124 25135 25238
refl 25128
law 25240
subst 25131 25127 25124 25239 25241
+ 25114 1
+ 5 25233
= 25243 25244
spec 22 25098 21983
spec 25245 51 25246
subst 25123 25128 25125 25242 25247
subst 25123 25125 25100 25126 25248
refl 25119
law 25250
subst 25122 25118 25100 25249 25251
+ 25115 1
+ 51 25243
= 25253 25254
spec 18100 25099 18101
spec 25255 51 25256
subst 25117 25119 25101 25252 25257
s 25100
= 1 25116
+ 25100 0
s 25261
+ 25115 0
s 25263
= 25264 208
add0 25100
law 25266
refl 25262
law 25268
subst 25265 25261 25100 25267 25269
addS 25100 0
law 25271
subst 25117 25262 25259 25270 25272
refl 25108
law 25274
subst 25260 25108 25259 25273 25275
= 25105 208
= 25104 1
* 246 18091
+ 5 369
+ 5 25280
+ 51 25281
* 8544 25282
= 25283 1
+ 1 25095
+ 18091 25285
+ 5 25110
+ 25282 25287
= 25288 1
+ 18090 25285
+ 51 25290
+ 25281 25287
+ 51 25292
= 25293 246
= 25292 1
+ 18089 25285
+ 1 25296
+ 25280 25287
+ 5 25298
= 25299 8
= 25298 1
+ 16721 25285
+ 1 25302
+ 369 25287
+ 5 25304
= 25305 8
spec 18207 25095 18213
refl 25303
law 25308
subst 25306 25302 25097 25307 25309
+ 25280 1
= 25311 18206
spec 22 16721 21983
spec 25312 25285 25313
subst 25301 25303 25098 25310 25314
refl 25297
law 25316
subst 25300 25296 25098 25315 25317
+ 25281 1
+ 5 25311
= 25319 25320
spec 22 18089 21983
spec 25321 25285 25322
subst 25295 25297 25099 25318 25323
refl 25291
law 25325
subst 25294 25290 25099 25324 25326
+ 25282 1
+ 51 25319
= 25328 25329
spec 18100 18090 18101
spec 25330 25285 25331
subst 25289 25291 25100 25327 25332
* 51 18091
* 1 18091
+ 25334 25335
* 51 25282
* 5 25282
+ 25337 25338
= 25339 1
+ 18091 25335
+ 25282 25338
= 25342 25328
= 25338 1
* 1 18090
+ 52 25345
* 5 25281
+ 18116 25347
= 25348 1
+ 1 25345
+ 5 25347
= 25351 8
= 25347 1
* 1 18089
+ 16721 25354
* 5 25280
+ 369 25356
= 25357 1249
* 5 8
+ 369 59
= 25359 25360
spec 73 1 18127
spec 25361 16721 25362
refl 25355
law 25364
subst 25358 25354 25094 25363 25365
spec 25361 18089 25362
subst 25353 25355 25095 25366 25367
refl 25350
law 25369
subst 25352 25345 25095 25368 25370
+ 1 25347
= 25348 25372
refl 25346
law 25374
subst 25373 52 1 18120 25375
subst 25349 25350 25285 25371 25376
spec 18126 18090 18128
subst 25344 25346 25285 25377 25378
refl 25341
law 25380
subst 25343 25335 25285 25379 25381
+ 1 25338
= 25339 25383
= 25337 1
* 51 18090
+ 1233 25386
* 51 25281
+ 1233 25388
= 25389 1
+ 51 25386
+ 51 25388
= 25392 246
= 25388 1
* 51 18089
+ 55 25395
* 51 25280
+ 1952 25397
= 25398 1
+ 1 25395
+ 5 25397
= 25401 8
= 25397 1
* 51 16721
+ 55 25404
* 51 369
+ 1952 25406
= 25407 1
+ 1 25404
+ 5 25406
= 25410 8
spec 56 16721 3079
refl 25409
law 25413
subst 25411 25404 16721 25412 25414
+ 1 25406
= 25407 25416
refl 25405
law 25418
subst 25417 55 1 17540 25419
subst 25408 25409 18089 25415 25420
spec 18156 1 18157
spec 18155 16721 25422
subst 25403 25405 18089 25421 25423
refl 25400
law 25425
subst 25402 25395 18089 25424 25426
+ 1 25397
= 25398 25428
refl 25396
law 25430
subst 25429 55 1 17540 25431
subst 25399 25400 18090 25427 25432
spec 18155 18089 25422
subst 25394 25396 18090 25433 25434
refl 25391
law 25436
subst 25393 25386 18090 25435 25437
+ 1 25388
= 25389 25439
refl 25387
law 25441
subst 25440 1233 51 3836 25442
subst 25390 25391 18091 25438 25443
spec 18152 18090 18158
subst 25385 25387 18091 25444 25445
refl 25336
law 25447
subst 25384 25334 18091 25446 25448
subst 25340 25341 25286 25382 25449
spec 17842 18091 18165
subst 25284 25336 25286 25450 25451
subst 25284 25286 25100 25333 25452
* 246 17172
* 8544 1243
= 25455 17840
refl 25454
law 25457
subst 25456 17172 18091 18181 25458
* 1 1243
= 25104 25460
refl 25102
law 25462
subst 25461 208 246 8609 25463
subst 25278 25454 25279 25459 25464
subst 25278 25279 25100 25453 25465
refl 25103
law 25467
subst 25277 25102 25100 25466 25468
subst 25107 25259 25108 25276 25469
subst 25107 25108 25101 25258 25470
subst 25106 25103 25101 25471 25468
+ 51 246
+ 51 18089
* 25473 25474
+ 51 8544
+ 51 25280
* 25476 25477
= 25478 1
+ 1 25285
+ 51 25480
+ 25474 25481
+ 5 25287
+ 51 25483
+ 25477 25484
= 25485 1
+ 18089 25481
+ 51 25487
+ 25280 25484
+ 51 25489
= 25490 246
= 25489 1
+ 16721 25481
+ 1 25493
+ 369 25484
+ 5 25495
= 25496 8
= 25495 1
+ 16721 25480
+ 51 25499
+ 369 25483
+ 51 25501
= 25502 246
= 25501 1
spec 18207 25285 18213
subst 25504 25303 25098 25310 25505
refl 25500
law 25507
subst 25503 25499 25098 25506 25508
spec 25154 25480 25155
subst 25498 25500 25124 25509 25510
refl 25494
law 25512
subst 25497 25493 25124 25511 25513
spec 25312 25481 25313
subst 25492 25494 25125 25514 25515
subst 25492 25125 25100 25126 25516
refl 25488
law 25518
subst 25491 25487 25100 25517 25519
+ 25477 1
+ 51 25311
= 25521 25522
spec 18100 18089 18101
spec 25523 25481 25524
subst 25486 25488 25101 25520 25525
* 51 25474
* 246 25474
+ 25527 25528
* 51 25477
* 8544 25477
+ 25530 25531
= 25532 1
+ 25474 25528
+ 25477 25531
= 25535 25521
= 25531 1
+ 1 25094
+ 25474 25538
+ 5 25109
+ 25477 25540
= 25541 1
+ 18089 25538
+ 51 25543
+ 25280 25540
+ 51 25545
= 25546 246
= 25545 1
+ 16721 25538
+ 1 25549
+ 369 25540
+ 5 25551
= 25552 8
spec 18207 25094 18213
refl 25550
law 25555
subst 25553 25549 25285 25554 25556
spec 25312 25538 25313
subst 25548 25550 25480 25557 25558
refl 25544
law 25560
subst 25547 25543 25480 25559 25561
spec 25523 25538 25524
subst 25542 25544 25481 25562 25563
* 1 25474
+ 25527 25565
* 5 25477
+ 25530 25567
= 25568 1
+ 25474 25565
+ 25477 25567
= 25571 25521
= 25567 1
+ 52 25354
+ 18116 25356
= 25575 1
+ 1 25354
+ 5 25356
= 25578 8
refl 25577
law 25580
subst 25579 25354 25094 25363 25581
+ 1 25356
= 25575 25583
refl 25574
law 25585
subst 25584 52 1 18120 25586
subst 25576 25577 25538 25582 25587
spec 18126 18089 18128
subst 25573 25574 25538 25588 25589
refl 25570
law 25591
subst 25572 25565 25538 25590 25592
+ 1 25567
= 25568 25594
= 25530 1
+ 1233 25395
+ 1233 25397
= 25598 1
+ 51 25395
+ 51 25397
= 25601 246
refl 25600
law 25603
subst 25602 25395 18089 25424 25604
= 25598 25428
refl 25597
law 25607
subst 25606 1233 51 3836 25608
subst 25599 25600 25474 25605 25609
spec 18152 18089 18158
subst 25596 25597 25474 25610 25611
refl 25566
law 25613
subst 25595 25527 25474 25612 25614
subst 25569 25570 25539 25593 25615
spec 17842 25474 18165
subst 25537 25566 25539 25616 25617
subst 25537 25539 25481 25564 25618
refl 25534
law 25620
subst 25536 25528 25481 25619 25621
+ 1 25531
= 25532 25623
refl 25529
law 25625
subst 25624 25527 25474 25612 25626
subst 25533 25534 25482 25622 25627
* 25476 1
+ 55 17840
= 25629 25630
spec 17843 246 17844
spec 25631 25474 25632
subst 25479 25529 25482 25628 25633
subst 25479 25482 25101 25526 25634
* 208 1
s 25636
* 25473 25637
* 25476 25091
= 25639 25629
= 25091 1
+ 18089 51
+ 25280 51
= 25643 1
+ 1 18183
spec 23401 16721 23403
+ 1 18228
+ 5 18230
= 25648 8
refl 25647
law 25650
subst 25649 18228 18183 18229 25651
spec 25312 51 25313
subst 25644 25647 25645 25652 25653
subst 25644 25645 25474 25646 25654
s 18089
= 1 25643
+ 18089 0
s 25658
+ 25280 0
s 25660
= 25661 208
add0 18089
law 25663
refl 25659
law 25665
subst 25662 25658 18089 25664 25666
addS 18089 0
law 25668
subst 25644 25659 25656 25667 25669
refl 25642
law 25671
subst 25657 25642 25656 25670 25672
= 25091 208
= 25090 1
* 246 1
* 8544 5
= 25677 1
+ 55 16721
+ 1952 369
= 25680 18118
refl 25679
law 25682
subst 25681 55 1 17540 25683
spec 17842 1 18165
subst 25678 25679 18089 25684 25685
= 25090 64
refl 25636
law 25688
subst 25687 208 246 8609 25689
subst 25675 25676 18089 25686 25690
refl 25637
law 25692
subst 25674 25636 18089 25691 25693
subst 25641 25656 25642 25673 25694
subst 25641 25642 25474 25655 25695
refl 25638
law 25697
subst 25640 25637 25474 25696 25698
* 1 25091
= 25092 25700
s 208
= 9237 1
+ 246 51
+ 8544 51
= 25705 1
+ 51 8522
+ 51 8488
= 25708 246
refl 25707
law 25710
subst 25709 8522 246 8593 25711
spec 18099 51 18102
subst 25706 25707 25473 25712 25713
s 246
= 1 25705
+ 246 0
s 25717
+ 8544 0
s 25719
= 25720 208
add0 246
law 25722
refl 25718
law 25724
subst 25721 25717 246 25723 25725
addS 246 0
law 25727
subst 25706 25718 25715 25726 25728
refl 25704
law 25730
subst 25716 25704 25715 25729 25731
= 9237 208
refl 25702
law 25734
subst 25733 208 246 8609 25735
subst 25703 25715 25704 25732 25736
subst 25703 25704 25473 25714 25737
* 25702 25637
refl 25739
law 25740
subst 25701 25702 25473 25738 25741
subst 25093 25638 25475 25699 25742
subst 25093 25475 25101 25635 25743
subst 25093 25101 25103 25472 25744
subst 25089 208 5 8712 25745
mp 25083 25084 25746
intro 25747
mp 25080 3079 25748
intro 25749
gen 25750
mp 211 8705 25751
intro 25752
dne 25753
intro 25754
gen 25755
mp 377 25074 25756
intro 25757
mp 368 25758 9026
intro 25759
imp 346 89
all 25761
= 21091 17
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
imp 646 25767
imp 25768 89
imp 25769 89
all 25770
imp 25771 89
* 208 5
spec 330 25773 3079
spec 25772 17 25774
imp 654 89
all 25776
imp 25777 89
spec 25776 1 3079
imp 21098 654
* 411 1
+ 25781 5
= 25782 542
imp 25783 89
all 25784
imp 25785 89
imp 25786 89
imp 1032 25787
imp 25788 89
imp 25789 1041
all 25790
= 339 549
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
imp 337 25796
imp 25797 89
= 549 348
imp 25799 89
all 25800
imp 25801 89
imp 25802 89
imp 337 25803
imp 25804 89
imp 25798 25805
all 25806
all 25807
spec 359 127 3079
spec 25808 17 25809
spec 25791 5 25810
spec 25780 1 25811
mp 346 25812 3079
mp 355 25779 25813
intro 25814
mp 25778 3079 25815
intro 25816
gen 25817
mp 25762 25775 25818
intro 25819
dne 25820
gen 25821
gen 25822
gen 25823
mp 366 25760 25824
intro 25825
mp 345 3079 21221
intro 25827
dne 25828
mp 337 3079 25829
mp 343 3079 3079
intro 25831
intro 25832
mp 345 3079 25833
intro 25834
dne 25835
spec 494 1 3079
= 1 21234
subst 25838 339 142 3079 21242
subst 6059 339 348 21243 25839
mp 349 25837 25840
intro 25841
mp 496 3079 25842
intro 25843
gen 25844
mp 342 25836 25845
intro 25846
dne 25847
mp 352 25830 25848
intro 25849
intro 25850
gen 25851
gen 25852
gen 25853
gen 25854
mp 360 25826 25855
intro 25856
mp 331 25857 9017
intro 25858
imp 18019 298
imp 259 25860
all 25861
imp 25862 302
imp 25863 89
imp 25864 89
imp 259 25865
imp 25866 89
imp 25867 89
all 25868
imp 25869 89
imp 310 25870
all 25871
imp 1479 298
imp 259 25873
all 25874
imp 25875 215
imp 25876 89
imp 25877 89
imp 259 25878
imp 25879 89
imp 25880 89
all 25881
imp 25882 89
ind 310
= 59 183
imp 25885 89
all 25886
imp 25887 89
imp 1479 25888
imp 259 25889
all 25890
imp 117 89
imp 25891 25892
imp 25893 89
imp 25894 89
imp 250 25895
imp 25896 89
spec 25881 208 3079
= 246 0
imp 25899 89
all 25900
imp 25901 89
spec 196 0 3079
spec 3538 1 3539
spec 3537 0 25904
mp 259 25905 3079
mp 1479 25906 3079
mp 25902 25903 25907
intro 25908
dne 25909
intro 25910
intro 25911
gen 25912
mp 25891 3079 25913
mp 117 25914 21073
intro 25915
mp 25894 8841 25916
intro 25917
mp 25897 25898 25918
intro 25919
mp 25883 25884 25920
= 8 591
imp 25922 89
all 25923
imp 25924 89
imp 25925 298
imp 259 25926
all 25927
imp 25928 17001
imp 25929 89
imp 25930 89
imp 259 25931
imp 25932 89
imp 25933 89
all 25934
imp 25935 89
* 5 183
= 246 25937
imp 25938 89
all 25939
imp 25940 89
* 17 313
= 59 25942
imp 25943 89
all 25944
imp 25945 89
imp 18019 25946
imp 259 25947
all 25948
= 128 25937
imp 25950 89
all 25951
imp 25952 89
imp 25953 89
imp 25949 25954
imp 25955 89
imp 25956 89
imp 25941 25957
imp 25958 89
spec 25934 18175 3079
spec 266 1 3079
spec 265 6 25961
mp 259 25962 3079
spec 250 5 3079
mp 6738 25963 25964
mp 25941 3079 25965
imp 8545 89
spec 16247 183 16248
imp 393 446
imp 259 25969
spec 25970 1 3079
mp 259 25971 3079
spec 281 17 5325
spec 224 183 6617
mp 18019 25974 3079
mp 25967 25975 3079
mp 317 25973 25976
mp 294 25972 25977
mp 298 25968 25978
mp 25946 3079 25979
intro 25980
= 64 25937
spec 25944 5 3079
= 2552 25942
subst 1205 1 183 3079 4309
* 1 313
= 318 25986
spec 66 183 3079
spec 25987 5 25988
subst 25984 183 1 25985 25989
mp 25982 25983 25990
intro 25991
mp 25946 3079 25992
intro 25993
mp 25967 25981 25994
intro 25995
dne 25996
intro 25997
intro 25998
gen 25999
mp 25949 3079 26000
= 8 25937
imp 26002 89
all 26003
imp 26004 89
spec 9386 18175 9391
mp 136 26006 3079
spec 289 1 3079
spec 288 6 26008
mp 6738 26009 25964
mp 26005 26007 26010
mp 25953 26001 26011
intro 26012
mp 25956 25966 26013
intro 26014
mp 25959 25960 26015
intro 26016
intro 26017
mp 136 3079 3079
intro 26019
intro 26020
mp 303 3079 26021
intro 26022
dne 26023
mp 136 26018 26024
intro 26025
mp 301 3079 3079
intro 26027
intro 26028
mp 303 3079 26029
intro 26030
dne 26031
mp 301 26026 26032
intro 26033
mp 304 3079 3079
intro 26035
intro 26036
mp 306 3079 26037
intro 26038
dne 26039
mp 304 26034 26040
intro 26041
mp 306 3079 20599
intro 26043
dne 26044
mp 259 26042 26045
intro 26046
mp 307 26047 3079
mp 25936 3079 26048
intro 26049
gen 26050
mp 309 3079 26051
intro 26052
dne 26053
intro 26054
gen 26055
mp 25872 25921 26056
gen 26057
mp 312 25859 26058
intro 26059
+ 4539 1
= 26061 69
imp 26062 89
all 26063
imp 26064 89
= 25 4539
imp 26066 89
all 26067
imp 26068 89
= 128 22807
imp 26070 89
all 26071
imp 26072 89
+ 22807 1
= 26074 5
imp 26075 89
all 26076
imp 26077 89
imp 26078 136
imp 26073 26079
spec 21563 18116 21564
spec 26080 59 26081
= 5 18116
spec 6624 18116 6625
= 1 4539
refl 18116
law 26086
subst 26085 18116 5 12502 26087
mp 26083 26084 26088
mp 26069 26082 26089
= 26074 163
imp 26091 89
all 26092
imp 26093 89
imp 259 26094
imp 5213 26095
= 162 761
imp 26097 89
all 26098
imp 26099 89
imp 123 26100
imp 17066 26101
all 26102
spec 16995 5 16996
spec 26103 51 26104
spec 26096 1 26105
mp 5209 26106 5235
mp 259 26107 3079
mp 26065 26090 26108
intro 26109
gen 26110
gen 26111
mp 290 26060 26112
intro 26113
mp 283 26114 8617
intro 26115
mp 280 26116 4688
intro 26117
mp 267 26118 3875
intro 26119
mp 251 26120 9020
intro 26121
= 236 235
= 235 3227
imp 26124 5376
imp 16974 26125
imp 2503 3592
all 26127
spec 241 5 3079
spec 26128 17 26129
spec 26126 1 26130
mp 405 26131 17005
* 127 6
= 1 26133
refl 235
law 26135
subst 26134 235 236 3079 26136
mp 26123 26132 26137
subst 1399 5 17 26138 4491
mp 37 3079 26139
intro 26140
imp 147 15273
imp 8119 3236
all 26143
spec 241 17 3079
spec 26144 5 26145
spec 26142 1 26146
mp 132 26147 3079
mp 237 26148 3079
mp 37 3079 26149
intro 26150
mp 17000 26141 26151
intro 26152
dne 26153
intro 26154
gen 26155
gen 26156
gen 26157
mp 245 26122 26158
intro 26159
= 18175 0
= 142 143
= 1 17853
refl 5696
law 26164
subst 26163 5696 127 5698 26165
subst 26162 0 1 6716 26166
subst 8213 128 17 3079 26167
intro 26168
= 8964 0
= 22645 0
imp 26171 206
spec 233 64 3079
spec 26172 1 26173
+ 1069 5
= 26175 1
= 1 25937
mulS 1 5
law 26178
refl 18175
law 26180
subst 26177 18175 8964 26179 26181
subst 26176 18175 0 3079 26182
mp 26170 26174 26183
mp 206 26169 26184
intro 26185
+ 26133 18175
+ 26133 0
= 26187 26188
+ 1 25937
= 26190 4047
= 25937 0
imp 26191 26192
+ 1 25942
= 26194 13
= 25942 5
imp 26195 26196
all 26197
spec 46 18175 3079
spec 26198 0 26199
spec 26193 26133 26200
* 142 183
+ 26202 25937
= 26203 1
* 128 6
* 7977 183
= 26206 1
* 17 6
* 127 183
= 26209 1
+ 26202 0
= 1 26211
add0 26133
law 26213
refl 26188
law 26215
subst 26212 26188 26133 26214 26216
= 1 26202
refl 26133
law 26219
subst 26218 26133 26208 3079 26220
subst 26210 26133 26188 26217 26221
= 26206 18555
refl 26205
law 26224
subst 26223 128 17 3079 26225
subst 26207 26208 26188 26222 26226
+ 4759 127
+ 64 26228
+ 1 26229
= 1 26206
* 7629 8544
+ 5 142
* 26233 12758
= 26234 1
+ 1 64
+ 26236 26228
+ 24628 1
+ 5 22645
= 26238 26239
spec 22 64 21983
spec 26240 26228 26241
* 1 8544
* 127 8544
+ 26243 26244
* 5 12758
* 142 12758
+ 26246 26247
= 26248 1
+ 26236 26244
+ 24628 26247
= 26251 26238
= 26247 1
+ 127 4759
spec 7228 4759 7229
+ 22807 163
+ 4571 161
= 26257 1
+ 127 163
+ 142 161
= 26260 143
refl 26259
law 26262
subst 26261 163 4759 5009 26263
= 26257 17830
spec 53 127 3079
refl 26256
law 26267
subst 26265 22807 127 26266 26268
subst 26258 26259 26254 26264 26269
* 142 246
+ 4571 1620
= 26271 26272
spec 24695 51 24696
spec 26273 5 26274
subst 26253 26256 26254 26270 26275
subst 26253 26254 26228 26255 26276
refl 26250
law 26278
subst 26252 26244 26228 26277 26279
+ 1 26247
= 26248 26281
= 26246 1
+ 52 64
+ 18116 1069
+ 1 1069
= 26285 26286
refl 26284
law 26288
subst 26287 52 1 18120 26289
spec 18126 5 18128
subst 26283 26284 26236 26290 26291
refl 26245
law 26293
subst 26282 26243 26236 26292 26294
subst 26249 26250 26237 26280 26295
* 26233 1
+ 59 1620
= 26297 26298
spec 79 127 22104
spec 26299 8544 26300
subst 26235 26245 26237 26296 26301
subst 26235 26237 26230 26242 26302
* 7629 6
* 26233 183
= 26305 26297
refl 26304
law 26307
subst 26306 6 8544 8562 26308
spec 7228 1 7229
subst 26223 128 7629 26310 26225
subst 26207 26304 26232 26309 26311
subst 26207 26232 26230 26303 26312
subst 26231 26205 26230 26313 26225
+ 26228 26236
+ 945 142
+ 26316 24628
= 26317 1
+ 64 127
+ 1 26319
+ 4759 26320
+ 1069 142
+ 5 26322
+ 945 26323
= 26324 1
+ 4759 26319
+ 1 26326
+ 945 26322
+ 5 26328
= 26329 8
+ 945 22645
+ 1069 17679
= 26331 26332
spec 24801 64 24802
spec 26333 127 26334
refl 26327
law 26336
subst 26330 26326 26229 26335 26337
spec 24801 1 24802
spec 23880 26319 26339
subst 26325 26327 26230 26338 26340
+ 127 26236
+ 4759 26342
+ 142 24628
+ 945 26344
= 26345 17679
= 26344 1
+ 127 64
+ 1 26348
+ 142 1069
+ 5 26350
= 26351 8
spec 7228 64 7229
refl 26349
law 26354
subst 26352 26348 26319 26353 26355
spec 12809 64 22420
subst 26347 26349 26320 26356 26357
refl 26343
law 26359
subst 26346 26342 26320 26358 26360
+ 26316 1
+ 945 143
= 26362 26363
+ 2086 5
+ 26365 1
= 26366 24797
all 26367
spec 23 4759 3079
spec 26368 127 26369
spec 26364 26236 26370
subst 26318 26343 26321 26361 26371
subst 26318 26321 26230 26341 26372
+ 26228 18175
+ 26316 25937
= 26375 26362
= 25937 1
= 25937 59
subst 26378 6 8544 8562 26181
subst 26377 26243 26236 26292 26379
refl 26374
law 26381
subst 26376 18175 26236 26380 26382
= 26203 26190
= 26202 1
= 26202 1620
subst 26386 6 8544 8562 26220
subst 26385 26244 26228 26277 26387
refl 26187
law 26389
subst 26384 26133 26228 26388 26390
subst 26204 26374 26315 26383 26391
subst 26204 26315 26230 26373 26392
subst 26204 26230 26205 26314 26393
subst 26204 26205 26188 26227 26394
mp 26189 26201 26395
mp 26161 26186 26396
mp 4141 3079 26397
intro 26398
gen 26399
mp 131 3079 26400
intro 26401
dne 26402
intro 26403
intro 26404
gen 26405
gen 26406
gen 26407
mp 242 26160 26408
intro 26409
+ 5 208
= 26411 0
= 208 0
imp 26412 26413
imp 232 26414
all 26415
= 4047 0
imp 26417 2638
ind 232
mp 26418 26419 6712
= 9 0
nz 8
law 26422
s 18
= 26424 1
+ 17 6
= 1 26426
addS 5 1
law 26428
refl 26411
law 26430
subst 26427 26411 9 26429 26431
subst 26425 26411 0 3079 26432
mp 26421 26423 26433
intro 26434
dne 26435
intro 26436
intro 26437
gen 26438
mp 26416 26420 26439
gen 26440
mp 234 26410 26441
intro 26442
spec 8581 1 8582
spec 5342 5 26444
spec 14582 1 14583
mp 123 26446 3079
mp 202 26447 3079
mp 201 26445 26448
mp 219 26449 3079
mp 15232 15233 26450
intro 26451
dne 26452
intro 26453
intro 26454
gen 26455
gen 26456
mp 230 26443 26457
intro 26458
mp 207 9023 3079
spec 1292 1 3079
+ 591 5
= 26462 1
= 1 148
refl 150
law 26465
subst 26464 150 17 3079 26466
subst 1501 17 150 26467 6752
= 26462 143
+ 51 7629
+ 127 208
+ 142 6
= 1 26472
= 26472 1
+ 142 8544
= 26475 1
+ 51 7977
= 26477 246
refl 12805
law 26479
subst 26478 128 7629 26310 26480
+ 142 246
+ 51 143
= 26482 26483
spec 22412 51 22413
spec 26484 1 26485
subst 26476 12805 26470 26481 26486
= 26472 143
refl 26471
law 26489
subst 26488 208 246 8609 26490
subst 26474 12804 26470 26487 26491
subst 26473 26471 26470 26492 26490
+ 12760 1
+ 12802 5
= 26495 1
+ 12802 1
= 26497 26483
spec 18100 127 18101
spec 26498 1 26499
subst 26496 12805 26470 26481 26500
= 26462 13
refl 695
law 26503
subst 26502 313 12760 17865 26504
subst 26463 26494 26470 26501 26505
subst 26463 26470 26471 26493 26506
subst 26469 208 5 8712 26507
subst 26463 150 17 26468 26508
mp 5333 26461 26509
intro 26510
mp 1294 3079 26511
intro 26512
gen 26513
mp 211 26460 26514
intro 26515
dne 26516
mp 5336 3079 26517
intro 26518
= 127 128
subst 26520 0 1 6716 12537
subst 4172 25 5 3079 26521
mp 37 3079 26522
intro 26523
dne 26524
mp 5336 3079 26525
intro 26526
mp 207 26519 26527
intro 26528
dne 26529
mp 5336 3079 26530
intro 26531
gen 26532
mp 122 3079 26533
intro 26534
dne 26535
intro 26536
intro 26537
gen 26538
gen 26539
mp 226 26459 26540
intro 26541
= 8 183
imp 26543 89
all 26544
imp 26545 89
imp 1160 26546
all 26547
imp 221 26548
all 26549
imp 112 89
imp 26551 1479
all 26552
ind 221
mp 112 3079 6651
intro 26555
dne 26556
intro 26557
gen 26558
mp 26553 26554 26559
spec 189 17 16595
spec 17002 1 3079
imp 665 6030
spec 190 17 3079
spec 26563 1 26564
mp 136 26565 3079
subst 6006 208 5 8712 26566
mp 5336 3079 26567
intro 26568
mp 302 26562 26569
mp 294 26561 26570
subst 25925 208 5 8712 26571
mp 5244 3079 26572
intro 26573
gen 26574
mp 211 26460 26575
intro 26576
dne 26577
mp 26546 3079 26578
intro 26579
spec 112 6 3079
subst 18019 0 1 6716 26581
mp 26546 3079 26582
intro 26583
mp 207 26580 26584
intro 26585
dne 26586
intro 26587
gen 26588
intro 26589
gen 26590
mp 26550 26560 26591
mp 222 26542 26592
intro 26593
imp 26413 89
= 6 208
imp 26596 89
all 26597
imp 26598 89
imp 26595 26599
imp 213 26600
all 26601
= 0 208
imp 26603 89
all 26604
imp 26605 89
imp 2647 26606
ind 213
dne 10873
intro 26609
mp 26607 26608 26610
= 208 208
spec 26597 1 3079
refl 208
law 26614
mp 26612 26613 26615
intro 26616
intro 26617
intro 26618
gen 26619
mp 26602 26611 26620
mp 214 26594 26621
intro 26622
mp 201 26445 3079
spec 125 1 3079
spec 124 5 26625
subst 1399 5 1 3079 4491
mp 1205 26626 26627
mp 219 26624 26628
mp 15232 15233 26629
intro 26630
intro 26631
gen 26632
gen 26633
mp 205 26623 26634
intro 26635
nz 1
law 26637
= 26411 7144
+ 1 6
= 26640 4047
= 6 0
imp 26641 26642
+ 1 183
= 26644 13
= 183 5
imp 26645 26646
all 26647
spec 46 208 3079
spec 26648 0 26649
spec 26643 5 26650
= 26426 1
= 1 8550
refl 7144
law 26654
subst 26653 7144 5 7146 26655
subst 24393 5 7144 26656 3079
+ 17 8544
= 26658 1
spec 18406 1 18412
subst 26659 18098 24390 24400 26660
= 26426 25
subst 26662 208 246 8609 26431
subst 26652 23400 24390 26661 26663
subst 26652 24390 7 24408 26664
subst 26652 7 7144 26657 26665
mp 26639 26651 26666
mp 26413 26638 26667
mp 89 3079 26668
intro 26669
gen 26670
mp 194 3079 26671
intro 26672
dne 26673
intro 26674
gen 26675
mp 197 26636 26676
intro 26677
spec 6065 1 3079
+ 313 5
= 26680 208
= 1 150
refl 25
law 26683
subst 26682 25 5 3079 26684
subst 1399 5 25 26685 4491
= 26680 1
+ 51 42
s 25
s 150
= 1 26690
= 26690 1
+ 42 51
+ 7594 51
= 26694 1
+ 1 12758
spec 23401 17 23403
+ 1 8486
+ 5 8510
= 26699 8
refl 26698
law 26701
subst 26700 8486 12758 12778 26702
+ 7594 1
= 26704 18408
spec 22 17 21983
spec 26705 51 26706
subst 26695 26698 26696 26703 26707
subst 26695 26696 26688 26697 26708
s 42
= 1 26694
+ 42 0
s 26712
+ 7594 0
s 26714
= 26715 208
add0 42
law 26717
refl 26713
law 26719
subst 26716 26712 42 26718 26720
addS 42 0
law 26722
subst 26695 26713 26710 26721 26723
refl 26693
law 26725
subst 26711 26693 26710 26724 26726
= 26690 208
refl 26689
law 26729
subst 26728 25 42 7632 26730
subst 26692 26710 26693 26727 26731
subst 26692 26693 26688 26709 26732
subst 26691 26689 26688 26733 26730
+ 12760 5
= 26735 1
+ 51 150
= 26737 246
refl 18405
law 26739
subst 26738 25 42 7632 26740
= 26494 12805
spec 18100 17 18101
spec 26742 1 26743
subst 26736 18405 26688 26741 26744
= 26680 13
refl 184
law 26747
subst 26746 183 12758 12792 26748
subst 26687 18510 26688 26745 26749
subst 26687 26688 26689 26734 26750
subst 26681 25 5 26686 26751
mp 185 26679 26752
intro 26753
mp 6067 3079 26754
intro 26755
gen 26756
mp 122 3079 26757
intro 26758
dne 26759
intro 26760
gen 26761
gen 26762
mp 191 26678 26763
intro 26764
spec 145 1 3079
+ 128 5
= 26767 18
= 8100 128
= 7977 127
imp 26769 26770
= 20158 8
= 20157 5
imp 26772 26773
all 26774
spec 40 128 3079
spec 26775 17 26776
spec 26771 5 26777
+ 7977 17
= 26779 1
+ 1 7594
+ 148 5
= 1 26782
= 26782 1
+ 7896 5
= 26785 1
+ 5 7629
spec 32 127 22272
+ 17 7977
= 26789 25
refl 18408
law 26791
subst 26790 128 7629 26310 26792
+ 7896 1
+ 17 143
= 26794 26795
spec 18424 127 18425
spec 26796 1 26797
subst 26786 18408 26787 26793 26798
subst 26786 26787 26781 26788 26799
= 26782 13
refl 174
law 26802
subst 26801 150 7594 7921 26803
subst 26784 26704 26781 26800 26804
subst 26783 174 26781 26805 26803
+ 7629 5
+ 26233 17
= 26808 1
+ 1 150
+ 5 148
= 26811 8
refl 26810
law 26813
subst 26812 150 7594 7921 26814
+ 26233 1
= 26816 12808
spec 22 127 21983
spec 26817 5 26818
subst 26809 26810 26781 26815 26819
= 26779 42
refl 26767
law 26822
subst 26821 128 7629 26310 26823
subst 26780 26807 26781 26820 26824
subst 26780 26781 174 26806 26825
subst 26780 174 18 3079 26826
mp 26768 26778 26827
mp 129 26766 26828
intro 26829
mp 147 3079 26830
intro 26831
gen 26832
mp 177 3079 26833
intro 26834
dne 26835
intro 26836
gen 26837
gen 26838
gen 26839
mp 182 26765 26840
intro 26841
= 3418 161
imp 26843 89
all 26844
imp 26845 89
= 17772 2326
imp 26847 89
all 26848
imp 26849 89
+ 4759 1620
+ 2326 26851
= 26852 161
spec 26848 26851 3079
+ 945 64
+ 3007 26855
= 26856 2246
= 1 21835
refl 505
law 26859
subst 26858 505 142 3079 26860
subst 3104 142 505 26861 6191
* 21835 5
+ 945 26863
+ 3007 26864
* 21835 1
= 26865 26866
= 1 7977
refl 128
law 26869
subst 26868 128 17 3079 26870
subst 1501 17 128 26871 6752
= 26865 1
+ 4759 2086
+ 3284 26874
+ 64 26875
* 505 128
* 21835 7977
= 1 26878
= 26878 1
+ 5 394
* 26881 7629
+ 17 542
* 26883 26233
= 26884 1
+ 64 4759
+ 3284 2086
+ 26886 26887
+ 1069 945
+ 2126 3252
+ 26889 26890
= 26891 1
+ 4759 26887
+ 64 26893
+ 945 26890
+ 1069 26895
= 26896 22645
+ 945 21915
+ 2126 17679
= 26898 26899
spec 24801 3284 24802
spec 26900 2086 26901
refl 26894
law 26903
subst 26897 26893 26875 26902 26904
+ 26889 1
= 26906 26332
spec 22754 4759 22755
spec 26907 26887 26908
subst 26892 26894 26876 26905 26909
* 5 7629
* 394 7629
+ 26911 26912
* 17 26233
* 542 26233
+ 26914 26915
= 26916 1
+ 26886 26912
+ 26889 26915
= 26919 26906
= 26915 1
+ 1588 2326
+ 3360 3007
= 26923 1
+ 3284 2326
+ 2126 3007
= 26926 21915
spec 22481 127 22482
refl 26925
law 26929
subst 26927 2326 2086 26928 26930
+ 1 3007
= 26923 26932
refl 26922
law 26934
subst 26933 1588 3284 22483 26935
subst 26924 26925 26887 26931 26936
* 542 8
+ 3360 2719
= 26938 26939
spec 8385 1 8386
spec 26940 127 26941
subst 26921 26922 26887 26937 26942
refl 26918
law 26944
subst 26920 26912 26887 26943 26945
+ 1 26915
= 26916 26947
= 26914 1
+ 59 4759
+ 69 945
= 26951 17680
refl 26950
law 26953
subst 26952 59 64 3195 26954
spec 22048 1 22049
spec 72 127 26956
subst 26949 26950 26886 26955 26957
refl 26913
law 26959
subst 26948 26911 26886 26958 26960
subst 26917 26918 26888 26946 26961
* 26883 1
+ 70 2719
= 26963 26964
* 150 1
+ 268 59
= 26966 26967
all 26968
spec 80 5 3079
spec 26969 394 26970
spec 26965 7629 26971
subst 26885 26913 26888 26962 26972
subst 26885 26888 26876 26910 26973
* 26881 128
* 26883 7977
= 26976 26963
refl 26975
law 26978
subst 26977 128 7629 26310 26979
* 1 7977
= 26878 26981
spec 7701 5 7702
refl 26877
law 26984
subst 26982 505 26881 26983 26985
subst 26880 26975 26882 26980 26986
subst 26880 26882 26876 26974 26987
subst 26879 26877 26876 26988 26985
+ 3284 4759
+ 64 26990
+ 2086 26991
+ 2126 945
+ 1069 26993
+ 3252 26994
= 26995 1
+ 2086 26990
+ 64 26997
+ 3252 26993
+ 1069 26999
= 27000 22645
= 26999 1
+ 2086 4759
+ 3284 27003
+ 3252 945
+ 2126 27005
= 27006 21915
+ 3252 1
+ 1 3252
= 27008 27009
spec 15 2086 3079
spec 27010 4759 27011
refl 27004
law 27013
subst 27007 27003 26874 27012 27014
+ 3252 21915
+ 2126 27008
= 27016 27017
+ 3725 8
+ 3725 1
+ 5 27020
= 27019 27021
all 27022
spec 34 2086 3079
spec 27023 3284 27024
spec 27018 4759 27025
subst 27002 27004 26875 27015 27026
refl 26998
law 27028
subst 27001 26997 26875 27027 27029
+ 3252 22645
+ 1069 27008
= 27031 27032
spec 27023 64 27024
spec 27033 26990 27034
subst 26996 26998 26876 27030 27035
* 505 1
+ 4759 27037
+ 2086 27038
+ 3252 26864
= 27040 27008
= 26864 1
+ 64 3284
+ 4759 27043
+ 1069 2126
+ 945 27045
= 27046 1
+ 4759 3284
+ 64 27048
+ 945 2126
+ 1069 27050
= 27051 22645
spec 17681 3284 17682
refl 27049
law 27054
subst 27052 27048 26990 27053 27055
spec 26333 3284 26334
subst 27047 27049 26991 27056 27057
= 26864 17679
= 26863 1
* 26881 1
* 26883 5
= 27062 1
+ 59 1588
+ 69 3360
= 27065 1
+ 64 1588
+ 1069 3360
= 27068 22645
refl 27067
law 27070
subst 27069 1588 3284 22483 27071
= 27065 8354
refl 27064
law 27074
subst 27073 59 64 3195 27075
subst 27066 27067 27043 27072 27076
spec 26965 1 26971
subst 27063 27064 27043 27077 27078
= 26863 64
refl 27037
law 27081
subst 27080 505 26881 26983 27082
subst 27060 27061 27043 27079 27083
refl 27038
law 27085
subst 27059 27037 27043 27084 27086
subst 27042 27044 26991 27058 27087
refl 27039
law 27089
subst 27041 27038 26991 27088 27090
+ 1 26864
= 26865 27092
+ 2326 27038
refl 27094
law 27095
subst 27093 2326 2086 26928 27096
subst 26873 27039 26992 27091 27097
subst 26873 26992 26876 27036 27098
subst 26873 26876 26877 26989 27099
subst 26867 128 17 26872 27100
subst 26857 505 142 26862 27101
mp 26853 26854 27102
intro 27103
mp 26850 3079 27104
intro 27105
gen 27106
mp 131 3079 27107
intro 27108
dne 27109
mp 26846 3079 27110
intro 27111
gen 27112
mp 146 3079 27113
intro 27114
dne 27115
intro 27116
intro 27117
gen 27118
gen 27119
gen 27120
gen 27121
mp 173 26842 27122
intro 27123
+ 12751 1
= 27125 148
imp 27126 89
all 27127
imp 27128 89
+ 2329 1
= 27130 12751
imp 27131 89
all 27132
imp 27133 89
+ 12751 8
= 27135 148
spec 27132 8 3079
+ 2329 18
= 27138 7629
+ 21835 1
= 27138 27140
= 27138 1
+ 5 12799
+ 1 27143
+ 505 128
+ 21835 7977
= 1 27146
= 27146 1
+ 26881 7629
+ 26883 26233
= 27150 1
+ 1 12799
+ 5 27152
spec 32 12799 22272
+ 394 7629
+ 5 27155
+ 542 26233
+ 17 27157
= 27158 25
= 27157 1
+ 1 12751
+ 5 2329
= 27162 8
spec 7701 127 7702
refl 27161
law 27165
subst 27163 12751 12799 27164 27166
+ 549 8
+ 5 7830
= 27168 27169
all 27170
spec 34 394 3079
spec 27171 1 27172
spec 7585 127 27173
subst 27160 27161 27152 27167 27174
refl 27156
law 27176
subst 27159 27155 27152 27175 27177
+ 26883 1
+ 17 2669
= 27179 27180
spec 18424 394 18425
spec 27181 7629 27182
subst 27151 27156 27153 27178 27183
subst 27151 27153 27144 27154 27184
+ 26881 128
+ 26883 7977
= 27187 27179
refl 27186
law 27189
subst 27188 128 7629 26310 27190
+ 1 7977
= 27146 27192
refl 27145
law 27194
subst 27193 505 26881 26983 27195
subst 27148 27186 27149 27191 27196
subst 27148 27149 27144 27185 27197
subst 27147 27145 27144 27198 27195
+ 12799 13
+ 142 542
+ 27201 8043
= 27202 1
+ 1 26881
+ 127 27204
+ 5 26883
+ 142 27206
= 27207 1
+ 127 26881
+ 1 27209
+ 142 26883
+ 5 27211
= 27212 8
+ 142 25
= 27214 26795
spec 22412 5 22413
spec 27215 394 27216
refl 27210
law 27218
subst 27213 27209 27143 27217 27219
spec 12809 26881 22420
subst 27208 27210 27144 27220 27221
+ 394 13
+ 127 27223
+ 542 8043
+ 142 27225
= 27226 143
= 27225 1
+ 1 505
+ 5 21835
= 27230 8
refl 27229
law 27232
subst 27231 505 26881 26983 27233
spec 7585 5 27173
subst 27228 27229 27204 27234 27235
refl 27224
law 27237
subst 27227 27223 27204 27236 27238
+ 27201 1
+ 142 2669
= 27240 27241
= 8111 22409
all 27243
spec 23 127 3079
spec 27244 394 27245
spec 27242 13 27246
subst 27203 27224 27205 27239 27247
subst 27203 27205 27144 27222 27248
+ 12799 8
+ 27201 18
= 27251 27240
refl 27250
law 27253
subst 27252 8 13 8065 27254
+ 1 18
= 27138 27256
refl 27135
law 27258
subst 27257 12751 12799 27164 27259
subst 27142 27250 27200 27255 27260
subst 27142 27200 27144 27249 27261
subst 27142 27144 27145 27199 27262
subst 27141 128 17 26872 27263
subst 27139 505 142 26862 27264
mp 27136 27137 27265
intro 27266
mp 27134 3079 27267
intro 27268
gen 27269
mp 131 3079 27270
intro 27271
dne 27272
mp 27129 3079 27273
intro 27274
gen 27275
mp 146 3079 27276
intro 27277
dne 27278
intro 27279
intro 27280
gen 27281
gen 27282
gen 27283
gen 27284
mp 160 27124 27285
intro 27286
= 12807 17
spec 6048 8 3079
+ 394 18
= 27290 1
= 27290 13
= 1 20157
subst 27293 7977 127 3079 20275
subst 3047 127 7977 27294 4071
+ 1 26233
+ 20157 5
= 1 27297
= 27297 1
+ 20450 5
= 27300 1
+ 5 6177
spec 32 142 22272
+ 17 505
= 27304 25
spec 7343 1 7344
refl 12808
law 27307
subst 27305 143 6177 27306 27308
+ 20450 1
+ 17 2518
= 27310 27311
spec 18424 142 18425
spec 27312 1 27313
subst 27301 12808 27302 27309 27314
subst 27301 27302 27296 27303 27315
= 27297 13
spec 7343 5 7344
refl 8100
law 27319
subst 27317 7977 26233 27318 27320
subst 27299 26816 27296 27316 27321
subst 27298 8100 27296 27322 27320
+ 142 13
+ 394 8043
= 27325 1
+ 5 20157
= 27327 8
refl 27192
law 27329
subst 27328 7977 26233 27318 27330
spec 7586 1 7587
spec 22411 5 27332
subst 27326 27192 27296 27331 27333
= 27290 2518
refl 12807
law 27336
subst 27335 8 13 8065 27337
subst 27291 27324 27296 27334 27338
subst 27291 27296 8100 27323 27339
subst 27292 7977 127 27295 27340
subst 27291 128 17 26872 27341
mp 27288 27289 27342
intro 27343
mp 6050 3079 27344
intro 27345
gen 27346
mp 131 3079 27347
intro 27348
dne 27349
mp 2503 3079 27350
intro 27351
gen 27352
mp 131 3079 27353
intro 27354
dne 27355
intro 27356
intro 27357
gen 27358
gen 27359
gen 27360
mp 141 27287 27361
intro 27362
= 7144 1
spec 121 0 3079
= 8550 1
subst 27366 5 1 3079 7146
mp 27364 27365 27367
intro 27368
intro 27369
gen 27370
gen 27371
mp 126 27363 27372
intro 27373
= 8522 208
spec 115 51 3079
= 1 6
subst 27377 208 246 8609 26615
subst 8597 246 208 27378 8593
mp 27375 27376 27379
intro 27380
gen 27381
mp 118 27374 27382
intro 27383
spec 110 1 3079
mp 3 27385 5869
intro 27386
gen 27387
mp 113 27384 27388
intro 27389
= 4047 1
spec 105 0 3079
mp 27391 27392 8601
intro 27393
gen 27394
mp 108 27390 27395
intro 27396
* 1 0
= 27398 0
spec 100 0 3079
mul0 1
law 27401
mp 27399 27400 27402
intro 27403
gen 27404
mp 103 27397 27405
intro 27406
spec 95 1 3079
mp 56 27408 17540
intro 27409
gen 27410
mp 98 27407 27411
intro 27412
spec 90 51 3079
mp 53 27414 18120
intro 27415
gen 27416
mp 93 27413 27417
intro 27418
* 69 208
* 17 236
= 27420 27421
imp 84 27422
all 27423
* 59 0
* 5 27398
= 27425 27426
ind 84
* 69 0
= 27429 1
= 5685 70
= 1 6698
refl 27398
law 27433
subst 27432 27398 0 27402 27434
refl 6698
law 27436
subst 27431 0 27398 27435 27437
= 1 5685
mul0 5
law 27440
subst 27439 6698 0 27441 27437
subst 3504 6698 27426 27438 27442
mul0 59
law 27444
subst 27430 0 27426 27443 27445
mp 27427 27428 27446
* 378 6
= 27448 1
+ 82 69
* 378 5
+ 27451 378
= 27452 1
+ 83 69
+ 25016 378
= 27455 1
+ 59 5
* 17 27457
+ 69 17
* 127 27459
= 27460 268
= 1 26208
mulS 5 1
law 27463
refl 236
law 27465
subst 27462 236 27457 27464 27466
refl 27458
law 27468
subst 27461 27457 236 27467 27469
= 1 27460
* 127 818
+ 25016 268
= 27472 27473
spec 22819 59 22820
spec 27474 5 27475
subst 27471 27458 27454 27476 27469
subst 27456 27458 27421 27470 27477
= 27452 24207
refl 27450
law 27480
subst 27479 82 83 3079 27481
subst 27453 27454 27421 27478 27482
mulS 69 1
law 27484
subst 27449 27450 27421 27483 27485
intro 27486
gen 27487
mp 27424 27447 27488
gen 27489
gen 27490
mp 87 27419 27491
intro 27492
* 8075 5
= 27494 1
* 1 18
* 5 8075
= 27497 1
+ 2552 64
+ 4759 1069
= 27500 1
+ 70 64
+ 163 1069
= 27503 800
spec 66 1 3079
spec 65 5 27505
refl 27502
law 27507
subst 27504 64 59 27506 27508
= 27500 26286
spec 65 17 27505
refl 27499
law 27512
subst 27510 2552 70 27511 27513
subst 27501 27502 77 27509 27514
* 5 128
+ 4759 59
= 27516 27517
spec 73 17 18127
spec 27518 5 27519
subst 27498 27499 77 27515 27520
* 8075 1
* 1 8075
= 27522 27523
spec 66 18 3079
spec 27524 1 27525
subst 27495 27496 77 27521 27526
gen 27527
gen 27528
gen 27529
mp 81 27493 27530
intro 27531
* 17 26411
+ 69 235
= 27533 27534
imp 72 27535
all 27536
* 5 4047
+ 59 6698
= 27538 27539
ind 72
* 17 7144
= 27542 1
= 69 1
+ 59 0
+ 69 0
= 27546 818
refl 27545
law 27548
subst 27547 0 6698 27442 27549
= 1 27546
add0 59
law 27552
subst 27551 27545 59 27553 27549
subst 27544 27545 27539 27550 27554
= 27542 70
refl 27538
law 27557
subst 27556 4047 1 8601 27558
subst 27543 59 27539 27555 27559
mp 27540 27541 27560
* 127 26426
= 27562 1
* 17 9
* 127 26424
= 27565 1
+ 68 17
* 127 18
+ 27568 127
= 27569 1
+ 71 17
+ 378 163
+ 27572 127
= 27573 1
+ 70 17
+ 69 27575
+ 163 127
+ 378 27577
= 27578 787
mulS 17 1
law 27580
subst 26134 235 27575 27581 26136
refl 27576
law 27583
subst 27579 27575 235 27582 27584
+ 27572 1
+ 378 800
= 27586 27587
+ 4143 1
+ 751 8
= 27589 27590
all 27591
spec 23 69 3079
spec 27592 70 27593
spec 27588 17 27594
subst 27574 27576 27534 27585 27595
= 27569 7629
refl 27567
law 27598
subst 27597 68 71 3079 27599
subst 27570 27571 27534 27596 27600
mulS 17 8
law 27602
subst 27566 27567 27534 27601 27603
= 27562 268
refl 27533
law 27606
subst 27605 26411 9 26429 27607
subst 27563 27564 27534 27604 27608
intro 27609
gen 27610
mp 27537 27561 27611
gen 27612
gen 27613
mp 75 27532 27614
intro 27615
= 236 25773
imp 65 27617
all 27618
= 27398 48
ind 65
= 6698 1
subst 27622 0 48 4079 27402
mp 27620 27621 27623
= 26208 1
= 27459 1
+ 64 5
* 6 17
= 1 27628
spec 62 1 3079
spec 61 5 27630
refl 25773
law 27632
subst 27629 25773 27627 27631 27633
= 27459 42
refl 27457
law 27636
subst 27635 59 64 3079 27637
subst 27626 27627 25773 27634 27638
subst 27625 27457 25773 27639 27464
intro 27640
gen 27641
mp 27619 27624 27642
gen 27643
mp 67 27616 27644
intro 27645
* 6 208
+ 236 208
= 27647 27648
imp 61 27649
all 27650
+ 27398 0
= 8842 27652
ind 61
= 8846 1
+ 6698 0
= 1 27656
add0 27398
law 27658
refl 27652
law 27660
subst 27657 27652 27398 27659 27661
subst 3504 27398 27652 27662 27435
subst 27655 0 27652 27663 8850
mp 27653 27654 27664
* 183 6
= 27666 1
+ 6080 183
= 27668 1
+ 60 6
+ 69 5
+ 27671 183
= 27672 1
+ 60 5
s 27674
+ 27671 17
s 27676
= 27677 1
+ 27457 1
s 27679
+ 27459 5
s 27681
= 27682 1
+ 27457 208
+ 27459 6
= 27685 26640
refl 27684
law 27687
subst 27686 27457 236 27467 27688
= 1 27685
addS 27457 1
law 27691
subst 27690 27684 27680 27692 27688
subst 27683 27684 27648 27689 27693
= 27677 208
+ 27671 1
+ 818 5
= 27696 27697
+ 475 1
+ 787 5
= 27699 27700
all 27701
spec 29 59 3079
spec 27702 1 27703
spec 27698 5 27704
refl 27675
law 27706
subst 27695 27674 27679 27705 27707
subst 27678 27680 27648 27694 27708
addS 60 5
law 27710
subst 27673 27675 27648 27709 27711
= 27668 26644
subst 27713 58 60 3079 8974
subst 27669 27670 27648 27712 27714
mulS 6 1
law 27716
subst 27667 8972 27648 27715 27717
intro 27718
gen 27719
mp 27651 27665 27720
gen 27721
mp 63 27646 27722
intro 27723
* 51 208
= 27725 208
imp 56 27726
all 27727
* 51 0
= 27729 0
ind 56
mul0 51
law 27732
mp 27730 27731 27733
* 51 6
= 27735 1
+ 55 51
+ 1952 51
= 27738 1
+ 55 0
s 27740
+ 1952 0
s 27742
= 27743 1
subst 17539 55 1 3079 17542
= 27743 208
add0 55
law 27747
refl 27741
law 27749
subst 27746 27740 55 27748 27750
subst 27744 17532 208 27745 27751
addS 55 0
law 27753
subst 27739 27741 208 27752 27754
mulS 51 1
law 27756
subst 27736 27737 208 27755 27757
intro 27758
gen 27759
mp 27728 27734 27760
mp 57 27724 27761
intro 27762
= 18116 1
+ 27398 1
+ 6698 5
= 27766 1
= 27766 13
refl 27765
law 27769
subst 27768 27398 0 27402 27770
subst 27767 2 1 5869 27771
mulS 1 0
law 27773
subst 27764 27765 1 27772 27774
gen 27775
mp 54 27763 27776
intro 27777
* 0 208
= 27779 0
imp 49 27780
all 27781
= 1227 0
ind 49
mp 27783 27784 18269
* 0 6
= 27786 1
+ 48 0
+ 4065 0
= 27789 1
add0 48
law 27791
subst 27790 48 0 3079 27792
mulS 0 1
law 27794
subst 27787 27788 0 27793 27795
intro 27796
gen 27797
mp 27782 27785 27798
mp 50 27778 27799
intro 27800
= 128 25
imp 27802 4141
= 143 8
imp 27804 3235
all 27805
spec 40 17 3079
spec 27806 5 27807
spec 27803 1 27808
= 150 1
= 7594 1
spec 14 5 8592
subst 27811 13 8 27812 3079
subst 27810 42 8 27813 7632
mp 36 27809 27814
intro 27815
gen 27816
gen 27817
gen 27818
mp 47 27801 27819
intro 27820
+ 17 208
= 27822 26411
imp 27823 37
imp 38 27824
all 27825
= 7144 4047
imp 27827 119
ind 38
subst 27366 4047 1 8601 3079
subst 768 7144 1 27830 26656
intro 27831
mp 27828 27829 27832
= 26689 9
inj 25 8
law 27835
+ 127 6
= 27837 1
subst 27838 26411 9 26429 3079
= 1 27837
addS 17 1
law 27841
refl 27822
law 27843
subst 27840 27822 26689 27842 27844
subst 26692 27822 9 27839 27845
mp 27834 27836 27846
mp 36 3079 27847
intro 27848
intro 27849
gen 27850
mp 27826 27833 27851
gen 27852
gen 27853
mp 41 27821 27854
intro 27855
+ 127 18
= 27857 1
+ 8075 5
= 27859 1
+ 8043 1
+ 8165 1
= 27862 22672
spec 18424 17 18425
spec 27863 1 27864
= 27859 13
spec 7630 5 7631
refl 19
law 27868
subst 27866 18 8043 27867 27869
subst 27860 27861 31 27865 27870
= 1 27859
+ 8075 1
= 27873 22671
spec 12826 5 12827
spec 27874 1 27875
subst 27872 19 20 27876 27869
subst 27858 19 31 27871 27877
gen 27878
gen 27879
gen 27880
mp 35 27856 27881
intro 27882
+ 17 13
+ 150 17
= 1 27885
spec 12826 1 12827
spec 18423 5 27887
refl 26
law 27889
subst 27886 26 27884 27888 27890
= 27857 128
refl 20
law 27893
subst 27892 8 13 8065 27894
subst 27858 27884 26 27891 27895
subst 27860 20 26 27896 27876
gen 27897
gen 27898
gen 27899
mp 30 27883 27900
intro 27901
+ 18 208
+ 17 26411
= 27903 27904
imp 21 27905
all 27906
+ 8 0
+ 5 4047
= 27908 27909
ind 21
+ 18 0
= 27912 1
= 18 25
= 1 7144
refl 4047
law 27916
subst 27915 4047 1 8601 27917
refl 8
law 27919
subst 27914 1 4047 27918 27920
add0 8
law 27922
subst 27913 8 27909 27921 27923
mp 27910 27911 27924
+ 8075 6
= 27926 1
s 19
s 27859
= 27929 1
s 20
s 27857
= 27932 1
+ 17 9
+ 127 26424
= 27935 128
refl 27934
law 27937
subst 27936 9 26411 26432 27938
= 1 27935
addS 17 8
law 27941
subst 27940 27934 27931 27942 27938
subst 27933 27934 27904 27939 27943
= 27929 208
refl 27928
law 27946
subst 27945 19 20 3079 27947
subst 27930 27931 27904 27944 27948
addS 18 1
law 27950
subst 27927 27928 27904 27949 27951
intro 27952
gen 27953
mp 27907 27925 27954
gen 27955
gen 27956
mp 24 27902 27957
intro 27958
= 26411 24385
imp 14 27960
all 27961
= 4047 2
ind 14
= 1 8101
refl 2
law 27966
subst 27965 2 1 5869 27967
subst 27364 1 2 27968 8601
mp 27963 27964 27969
s 13
= 1 24388
spec 11 1 3079
spec 10 5 27973
subst 27972 24385 27971 27974 24413
= 26424 208
refl 9
law 27977
subst 27976 8 13 3079 27978
subst 26425 27971 24385 27975 27979
subst 26652 9 24385 27980 26429
intro 27981
gen 27982
mp 27962 27970 27983
gen 27984
mp 16 27959 27985
intro 27986
+ 6 208
s 26411
= 27988 27989
imp 10 27990
all 27991
+ 208 0
= 27993 8598
ind 10
+ 6 0
= 27996 1
subst 26596 1 4047 27918 26615
add0 208
law 27999
subst 27997 208 8598 27998 28000
mp 27994 27995 28001
+ 183 6
= 28003 1
s 7
s 24391
= 28006 1
s 9
s 26424
= 28009 208
refl 28008
law 28011
subst 28010 9 26411 26432 28012
= 28006 208
refl 28005
law 28015
subst 28014 7 9 3079 28016
subst 28007 28008 27989 28013 28017
addS 6 1
law 28019
subst 28004 28005 27989 28018 28020
intro 28021
gen 28022
mp 27992 28002 28023
gen 28024
mp 12 27987 28025
intro 28026
+ 0 208
= 28028 208
imp 3 28029
all 28030
= 18264 0
ind 3
mp 28032 28033 18266
+ 0 6
= 28035 1
s 2
s 8101
= 28038 208
refl 28037
law 28040
subst 28039 2 1 3079 28041
addS 0 1
law 28043
subst 28036 28037 208 28042 28044
intro 28045
gen 28046
mp 28031 28034 28047
mp 4 28027 28048"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, ((((n2 = (n0 * n3)) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((n1 * n2) = n0)) → ((((n1 * n2) = n0) → ((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n1) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 * n2) = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 * n2)) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 * n2)) → False)) → False) → (((((n0 * n2) * n5) + n6) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = (n0 * n3)) → ((n5 = n3) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → False) → (((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (((∃ n3 : Nat, ((n2 * n3) = n1)) → False) → (∃ n3 : Nat, ((n2 = (n0 * n3)) ∧ (∃ n4 : Nat, ((n3 * n4) = n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (((∃ n3 : Nat, ((n1 * n3) = n0)) → ((n1 * n2) = n0)) ∧ (((n1 * n2) = n0) → (∃ n3 : Nat, ((n1 * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (((n2 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n1)) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = n1))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = (n0 * n1)))))) → (((((n0 * n2) = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 * n2))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 * n2))) ∧ ((((n0 * n2) * n5) + n6) = (n0 * n1)))))) → ((n4 = (n0 * n3)) ∧ (n5 = n3)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, ((n0 * n4) = n1)) → False) → ((∃ n4 : Nat, ((n2 * n4) = n1)) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n1))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0)))))))))))))))))) :=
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
