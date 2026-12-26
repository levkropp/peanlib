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
imp 1185 10
imp 488 522
imp 410 1187
imp 401 1188
all 1189
all 1190
imp 580 442
imp 401 1192
all 1193
imp 580 411
imp 401 1195
all 1196
imp 1194 1197
imp 410 1198
all 1199
all 1200
all 1201
+ 402 2
= 1203 6
imp 1204 10
all 1205
imp 1206 10
+ 392 83
= 6 1208
imp 1209 10
all 1210
imp 1211 10
+ 14 84
= 32 1213
imp 1214 10
all 1215
imp 1216 10
imp 1217 442
imp 401 1218
all 1219
imp 411 1220
imp 488 1221
imp 1212 1222
imp 1207 1223
all 1224
all 1225
= 619 0
= 1005 14
imp 1228 10
all 1229
imp 1230 10
imp 1231 10
* 477 2
= 1233 4
imp 1234 10
all 1235
imp 1236 10
= 1233 14
imp 1238 10
all 1239
imp 1240 10
imp 1237 1241
imp 1232 1242
imp 1227 1243
imp 522 1244
imp 999 1245
all 1246
all 1247
all 1248
all 1249
imp 183 10
= 1233 0
imp 1252 10
all 1253
imp 1254 10
imp 1255 10
imp 522 1256
all 1257
imp 488 1258
imp 481 1259
imp 1251 1260
all 1261
all 1262
imp 1257 10
imp 1264 10
all 1265
imp 1266 10
imp 1241 1267
imp 515 1268
all 1269
all 1270
imp 184 1018
* 0 6
+ 1273 2
= 1274 14
imp 1275 10
imp 580 1276
imp 1277 10
imp 1278 10
all 1279
imp 1280 10
imp 618 1281
imp 1282 10
imp 1272 1283
imp 1284 10
imp 1285 209
imp 1231 1286
all 1287
all 1288
all 1289
= 374 84
imp 1291 10
all 1292
imp 1293 10
= 2 84
imp 515 1295
imp 1294 1296
all 1297
imp 1298 10
imp 420 1299
imp 1300 10
imp 212 271
imp 271 212
imp 1303 10
imp 1302 1304
imp 1305 10
imp 522 1306
imp 532 1307
all 1308
all 1309
imp 1310 10
imp 1301 1311
imp 1312 10
imp 1313 10
imp 1290 1314
imp 1315 10
imp 1316 10
imp 1271 1317
imp 1318 10
imp 1319 10
imp 1263 1320
imp 1321 10
imp 1322 10
imp 1250 1323
imp 1324 10
imp 1325 10
imp 1226 1326
imp 1327 10
imp 1328 10
imp 1202 1329
imp 1330 10
imp 1331 10
imp 416 1332
imp 1333 10
imp 1334 10
imp 1191 1335
imp 1336 10
imp 1241 10
imp 522 1338
all 1339
imp 522 1340
all 1341
= 1233 1000
imp 1343 10
all 1344
imp 1345 10
imp 1346 10
imp 522 1347
all 1348
imp 378 1161
all 1350
imp 1340 10
imp 1258 1352
imp 1353 10
imp 1354 10
imp 1351 1355
imp 1356 10
imp 1349 1357
imp 1357 1349
imp 1359 10
imp 1358 1360
imp 1361 10
all 1362
all 1363
= 14 83
imp 1365 10
imp 1237 10
imp 522 1367
all 1368
= 6 83
imp 1370 10
imp 1369 1371
imp 1372 10
imp 1340 1373
imp 1373 1340
imp 1375 10
imp 1374 1376
imp 1377 10
imp 675 1378
imp 1251 1379
imp 1366 1380
all 1381
all 1382
all 1383
+ 6 2
= 1385 14
imp 1386 10
all 1387
imp 1388 10
imp 1389 10
imp 1255 1390
imp 1391 10
imp 1392 10
imp 522 1393
imp 1394 10
imp 1395 10
all 1396
imp 1397 10
imp 1241 1398
imp 401 1399
all 1400
all 1401
imp 680 10
imp 1402 1403
imp 1404 10
imp 1405 10
imp 1384 1406
imp 1407 10
imp 1408 10
imp 1364 1409
imp 1410 10
imp 1411 10
imp 1342 1412
imp 1413 10
imp 1414 10
imp 1337 1415
imp 1416 10
imp 1301 10
imp 625 1418
imp 1419 10
imp 1420 10
imp 614 1421
imp 1422 10
imp 1423 10
imp 525 1424
imp 1425 10
imp 1426 10
imp 507 1427
imp 1428 10
imp 1429 10
imp 472 1430
imp 1431 10
imp 1432 10
imp 435 1433
imp 1434 10
imp 1435 10
imp 416 1436
imp 1437 10
imp 1438 10
imp 391 1439
imp 1440 10
imp 1441 10
imp 283 1442
imp 1443 10
imp 1444 10
imp 81 1445
imp 1446 10
= 84 82
+ 14 83
= 6 1449
imp 1448 1450
= 186 84
imp 1452 10
all 1453
imp 1454 10
= 25 84
imp 1456 10
all 1457
imp 1458 10
+ 392 14
+ 0 83
= 1460 1461
imp 1462 10
all 1463
imp 1464 10
imp 1465 10
imp 1459 1466
imp 1467 10
imp 1455 1468
imp 1469 10
imp 1451 1470
imp 1471 10
imp 1448 526
+ 392 6
= 1474 0
imp 1475 10
all 1476
imp 1477 10
imp 1478 10
imp 424 1479
imp 1480 10
imp 1455 1481
imp 1482 10
imp 1473 1483
imp 1484 10
= 1385 83
imp 1485 1486
imp 1472 1487
all 1488
all 1489
all 1490
imp 1491 10
imp 1447 1492
imp 1493 10
imp 1494 10
imp 1417 1495
imp 1496 10
imp 1497 10
imp 1186 1498
imp 1499 10
imp 184 10
= 1005 4
imp 1502 10
all 1503
imp 1504 10
= 1274 4
imp 1506 10
imp 580 1507
imp 1508 10
imp 1509 10
all 1510
imp 1511 10
imp 618 1512
imp 1513 10
imp 1272 1514
imp 1515 10
* 1000 2
= 1517 4
imp 1518 10
all 1519
imp 1520 10
imp 212 1521
imp 1521 212
imp 1523 10
imp 1522 1524
imp 1525 10
imp 1516 1526
imp 1505 1527
imp 1501 1528
all 1529
all 1530
all 1531
all 1532
= 6 14
imp 514 1534
imp 1534 514
imp 1536 10
imp 1535 1537
imp 1538 10
imp 1031 1539
imp 1035 1540
imp 1251 1541
all 1542
all 1543
all 1544
imp 1545 10
imp 1533 1546
imp 1547 10
imp 1548 10
imp 1500 1549
imp 1550 10"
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
imp 3078 89
imp 2931 3079
imp 3080 89
imp 1417 1211
imp 298 3082
imp 1120 3083
all 3084
all 3085
imp 786 1170
imp 1120 3087
all 3088
imp 786 1126
imp 1120 3090
all 3091
imp 3089 3092
imp 298 3093
all 3094
all 3095
all 3096
+ 1121 1
= 3098 5
imp 3099 89
all 3100
imp 3101 89
+ 1111 51
= 5 3103
imp 3104 89
all 3105
imp 3106 89
+ 17 845
= 7 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 1170
imp 1120 3113
all 3114
imp 1126 3115
imp 1417 3116
imp 3107 3117
imp 3102 3118
all 3119
all 3120
imp 527 1811
all 3122
imp 1813 3123
imp 272 3124
all 3125
all 3126
all 3127
= 59 751
imp 3129 89
all 3130
imp 3131 89
imp 3132 1811
all 3133
imp 1813 89
imp 3123 3135
imp 3136 89
imp 3134 3137
imp 3137 3134
imp 3139 89
imp 3138 3140
imp 3141 89
all 3142
all 3143
all 3144
= 69 127
* 369 1
= 3147 142
imp 3148 89
all 3149
imp 3150 89
= 3147 17
imp 3152 89
all 3153
imp 3154 89
imp 3151 3155
imp 1868 3156
imp 3146 3157
imp 1211 3158
imp 1867 3159
all 3160
all 3161
all 3162
all 3163
imp 1211 1120
all 3165
= 3147 127
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 1211 3171
all 3172
imp 1417 3173
imp 1414 3174
imp 1340 3175
all 3176
all 3177
= 59 845
imp 3179 89
all 3180
imp 3181 89
= 1 845
imp 1204 3183
imp 3182 3184
all 3185
imp 3186 89
imp 1135 3187
imp 3188 89
imp 1211 1126
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 1204 3194
all 3195
imp 3194 1204
imp 3197 89
imp 3195 3198
imp 3199 89
all 3200
imp 3172 89
imp 3202 89
all 3203
imp 3204 89
imp 3155 3205
imp 1204 3206
all 3207
all 3208
imp 1211 259
all 3210
imp 3155 89
imp 1211 3212
all 3213
imp 1211 3214
all 3215
imp 276 89
imp 2648 3217
imp 1868 3218
imp 1867 3219
all 3220
all 3221
all 3222
imp 527 1830
all 3224
imp 3225 1812
all 3226
all 3227
all 3228
= 3147 378
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 1211 3234
all 3235
imp 3214 89
imp 3173 3237
imp 3238 89
imp 3239 89
imp 1813 3240
imp 3241 89
imp 3236 3242
imp 3242 3236
imp 3244 89
imp 3243 3245
imp 3246 89
all 3247
all 3248
= 184 51
imp 3250 89
all 3251
imp 3252 89
imp 3253 1990
all 3254
all 3255
s 1174
= 695 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 127
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
imp 3270 89
imp 3256 3271
imp 3272 89
imp 3273 89
imp 1966 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
all 3282
= 17 51
imp 3284 89
imp 3151 89
imp 1211 3286
all 3287
imp 3288 1202
imp 3289 89
imp 3214 3290
imp 3290 3214
imp 3292 89
imp 3291 3293
imp 3294 89
imp 2077 3295
imp 1340 3296
imp 3285 3297
all 3298
all 3299
all 3300
imp 219 89
imp 3170 3302
imp 3303 89
imp 3304 89
imp 1211 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3155 3310
imp 1120 3311
all 3312
all 3313
imp 1886 89
imp 3189 3315
imp 3316 89
imp 3317 89
imp 844 3318
imp 3319 89
imp 3320 89
imp 3209 3321
imp 3322 89
imp 3323 89
imp 3178 3324
imp 3325 89
imp 3326 89
imp 3164 3327
imp 3328 89
imp 3329 89
imp 3121 3330
imp 3331 89
imp 3332 89
imp 3097 3333
imp 3334 89
imp 3335 89
imp 1131 3336
imp 3337 89
imp 3338 89
imp 3086 3339
imp 3340 89
imp 2125 89
imp 3314 3342
imp 3343 89
imp 3344 89
imp 3301 3345
imp 3346 89
imp 3347 89
imp 3249 3348
imp 3349 89
imp 3350 89
imp 3216 3351
imp 3352 89
imp 3353 89
imp 3341 3354
imp 3355 89
imp 3189 89
imp 1951 3357
imp 3358 89
imp 3359 89
imp 1945 3360
imp 3361 89
imp 3362 89
imp 1463 3363
imp 3364 89
imp 3365 89
imp 1442 3366
imp 3367 89
imp 3368 89
imp 1200 3369
imp 3370 89
imp 3371 89
imp 1150 3372
imp 3373 89
imp 3374 89
imp 1131 3375
imp 3376 89
imp 3377 89
imp 1110 3378
imp 3379 89
imp 3380 89
imp 1013 3381
imp 3382 89
imp 3383 89
imp 746 3384
imp 3385 89
+ 127 17
= 3387 8
imp 768 3388
imp 767 3389
all 3390
all 3391
all 3392
all 3393
= 845 0
imp 3395 1205
= 246 845
imp 3397 89
all 3398
imp 3399 89
+ 1111 5
= 3401 17
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 1139 3406
imp 3407 89
imp 3400 3408
imp 3409 89
imp 3396 3410
imp 3411 89
imp 207 1203
imp 3412 3413
all 3414
all 3415
+ 1 1
= 5 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 1115
imp 1115 3421
imp 3423 89
imp 3422 3424
imp 3425 89
all 3426
+ 17 142
+ 3428 1586
+ 17 127
+ 3430 1588
= 3429 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 1596
all 3439
all 3440
all 3441
all 3442
imp 1596 3438
all 3444
all 3445
all 3446
all 3447
+ 3387 1620
= 1619 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 1154
imp 1154 3456
imp 3458 89
imp 3457 3459
imp 3460 89
all 3461
all 3462
all 3463
+ 3430 1
= 3465 5
imp 3466 89
all 3467
imp 3468 89
imp 201 3469
imp 1628 3470
all 3471
all 3472
all 3473
+ 5 127
= 184 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 123
imp 1628 3480
all 3481
all 3482
all 3483
imp 453 119
imp 2029 3485
imp 1628 3486
all 3487
all 3488
all 3489
+ 17 268
= 1574 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
all 3498
all 3499
* 0 5
+ 127 3501
+ 17 48
= 3502 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 119
imp 119 3510
imp 3512 89
imp 3511 3513
imp 3514 89
all 3515
all 3516
= 5 127
imp 2675 3518
= 246 394
imp 3520 89
all 3521
imp 3522 89
+ 1588 17
= 3524 142
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 541 3529
imp 3530 89
imp 3523 3531
imp 3532 89
imp 3519 3533
imp 3534 89
imp 2675 1399
+ 1588 5
= 3537 127
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 760 3542
imp 3543 89
imp 3523 3544
imp 3545 89
imp 3536 3546
imp 3547 89
* 542 5
+ 394 3549
+ 142 2719
= 3550 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 119
imp 119 3558
imp 3560 89
imp 3559 3561
imp 3562 89
imp 3548 3563
imp 3535 3564
all 3565
all 3566
all 3567
all 3568
all 3569
imp 780 3518
+ 268 17
= 3572 142
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 2029 3577
imp 3578 89
imp 523 3579
imp 3580 89
imp 3571 3581
imp 3582 89
imp 1514 119
imp 3583 3584
all 3585
all 3586
all 3587
all 3588
= 1521 0
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 409 3594
imp 3595 89
imp 255 3596
imp 3597 89
imp 1678 3598
imp 3599 89
imp 3600 206
all 3601
all 3602
imp 206 2786
imp 2786 206
imp 3605 89
imp 3604 3606
imp 3607 89
imp 1532 3608
all 3609
all 3610
all 3611
+ 142 69
+ 127 70
= 3613 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 781 1501
= 1521 142
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 409 3627
imp 3628 89
imp 255 3629
imp 3630 89
imp 3622 3631
imp 3632 89
imp 3633 1399
all 3634
imp 201 3635
imp 3621 3636
all 3637
all 3638
all 3639
imp 3412 206
all 3641
imp 3421 3642
imp 3642 3421
imp 3644 89
imp 3643 3645
imp 3646 89
all 3647
imp 3421 89
imp 3412 1203
all 3650
imp 3649 3651
imp 3651 3649
imp 3653 89
imp 3652 3654
imp 3655 89
all 3656
= 51 3417
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
+ 127 1174
+ 17 1111
= 3663 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 17 3417
imp 3672 89
all 3673
imp 3674 89
imp 3675 3421
imp 3421 3675
imp 3677 89
imp 3676 3678
imp 3679 89
imp 3671 3680
imp 3680 3671
imp 3682 89
imp 3681 3683
imp 3684 89
all 3685
all 3686
+ 148 1586
+ 3387 1588
= 3688 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 1596
all 3697
all 3698
all 3699
all 3700
imp 1596 3696
all 3702
all 3703
all 3704
all 3705
= 18 3417
imp 3707 89
all 3708
imp 3709 89
imp 3710 3680
imp 3680 3710
imp 3712 89
imp 3711 3713
imp 3714 89
all 3715
all 3716
+ 5 51
= 3718 3417
imp 3719 89
all 3720
imp 3721 89
imp 3722 3649
imp 3649 3722
imp 3724 89
imp 3723 3725
imp 3726 89
all 3727
imp 3395 1714
= 184 845
imp 3730 89
all 3731
imp 3732 89
+ 1111 17
= 3734 127
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3400 3741
imp 3742 89
imp 3729 3743
imp 3744 89
+ 17 51
= 1 3746
imp 3395 3747
+ 127 51
= 3401 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 1139 3754
imp 3755 89
imp 3400 3756
imp 3757 89
imp 3748 3758
imp 3759 89
= 8 51
imp 3760 3761
imp 3745 3762
all 3763
all 3764
all 3765
= 5 3746
imp 3395 3767
= 3734 3749
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3733 3773
imp 3774 89
imp 3400 3775
imp 3776 89
imp 3768 3777
imp 3778 89
imp 3395 1399
= 3401 127
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 1139 3785
imp 3786 89
imp 3400 3787
imp 3788 89
imp 3780 3789
imp 3790 89
imp 3791 3761
imp 3779 3792
all 3793
all 3794
all 3795
imp 3796 89
imp 3386 3797
imp 3798 89
imp 3799 89
imp 3356 3800
imp 3801 89
imp 3802 89
imp 3081 3803
imp 3804 89
= 1751 142
imp 3806 89
all 3807
imp 3808 89
imp 944 3809
imp 3809 944
imp 3811 89
imp 3810 3812
imp 3813 89
imp 811 3814
imp 1773 3815
imp 1760 3816
all 3817
all 3818
all 3819
all 3820
imp 1203 1714
imp 1714 1203
imp 3823 89
imp 3822 3824
imp 3825 89
imp 1682 3826
imp 2786 3827
imp 1340 3828
all 3829
all 3830
all 3831
imp 3832 89
imp 3821 3833
imp 3834 89
hyp
mp 3805 3836 3836
mp 3835 3837 3836
intro 3838
intro 3839
mp 3821 3836 3836
mp 3832 3841 3836
intro 3842
mp 3835 3840 3843
intro 3844
* 5 51
* 17 51
= 3847 1
imp 811 2783
imp 1773 3849
= 1620 17
imp 3851 89
all 3852
imp 3853 89
imp 1713 206
= 762 17
imp 3856 89
imp 760 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 389 3862
imp 3863 89
imp 3855 3864
imp 3865 89
imp 3866 1151
imp 3854 3867
all 3868
spec 843 5 3836
spec 3869 17 3870
spec 3850 1 3871
mp 2786 3872 3836
mp 1682 3873 3836
= 3847 70
refl 1
law 3876
subst 1205 1 51 3836 3877
refl 3846
law 3879
subst 3875 51 1 3878 3880
subst 3848 59 17 3874 3881
= 1 3847
spec 53 5 3836
subst 3883 3846 5 3884 3880
subst 768 3846 17 3882 3885
intro 3886
mp 3822 3836 3887
= 17 208
imp 3889 89
all 3890
spec 213 5 3836
mp 1340 3892 3836
* 51 208
= 236 3894
= 235 3894
imp 3896 3284
* 127 208
= 3898 236
imp 3899 767
all 3900
spec 244 5 3836
spec 3901 51 3902
spec 3897 1 3903
= 70 55
= 929 1
* 51 17
= 378 1
= 142 1
* 51 127
= 1 3910
spec 56 17 3836
refl 3907
law 3913
subst 3911 3907 17 3912 3914
refl 17
law 3916
subst 1501 17 127 3836 3917
subst 3909 17 3907 3915 3918
imp 766 89
all 3920
imp 3921 89
imp 389 3922
imp 3923 89
imp 3855 3924
imp 3925 89
imp 3926 1770
imp 2979 3927
imp 2675 206
= 7 542
imp 3930 89
all 3931
imp 3932 89
+ 1586 1
= 3934 17
imp 3935 89
imp 3933 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3523 3941
imp 3942 89
imp 3929 3943
imp 3944 89
imp 3945 2599
imp 2564 3946
all 3947
spec 843 17 3836
spec 3948 127 3949
spec 3928 5 3950
mp 1773 3951 3836
mp 798 3952 3836
subst 3908 127 3907 3919 3953
= 1 378
= 268 2246
spec 66 17 3836
spec 3956 5 3957
refl 69
law 3959
subst 3955 69 1069 3958 3960
subst 3906 69 3907 3954 3961
subst 3905 17 208 3836 3962
mp 3895 3904 3963
mp 1201 3836 3964
intro 3965
gen 3966
mp 3891 3893 3967
intro 3968
dne 3969
intro 3970
mp 3823 3888 3971
intro 3972
intro 3973
intro 3974
intro 3975
gen 3976
gen 3977
gen 3978
mp 3832 3845 3979
intro 3980
* 751 1
= 3982 5
imp 3983 89
all 3984
imp 3985 89
spec 3928 1 3950
mp 1773 3987 3836
mp 811 3988 3836
= 3982 761
imp 3990 89
all 3991
imp 3992 89
imp 1154 3993
* 3030 1
= 3995 1586
imp 3996 89
all 3997
imp 3998 89
imp 944 3999
all 4000
spec 1758 17 3836
spec 4001 5 4002
spec 3994 1 4003
mp 944 4004 3836
subst 3986 70 127 3989 4005
intro 4006
mp 3810 3836 4007
imp 3993 1154
imp 2560 4009
imp 3999 944
imp 2718 4011
all 4012
spec 1764 17 3836
spec 4013 5 4014
spec 4010 1 4015
mp 1760 4016 3836
= 1 163
refl 70
law 4019
subst 4018 70 127 3989 4020
subst 3986 127 70 4021 3836
mp 1755 4017 4022
intro 4023
mp 3811 4008 4024
intro 4025
intro 4026
intro 4027
intro 4028
gen 4029
gen 4030
gen 4031
gen 4032
mp 3821 3981 4033
intro 4034
spec 270 1 3836
= 142 208
imp 4037 89
all 4038
spec 213 127 3836
mp 2560 4040 3836
= 163 17
* 163 208
= 4043 235
* 161 208
= 4045 3898
= 161 127
imp 4046 4047
* 2326 208
= 4049 236
= 2326 5
imp 4050 4051
all 4052
spec 244 163 3836
spec 4053 17 4054
spec 4048 1 4055
* 161 1
= 4057 268
* 161 394
= 4059 1
* 751 5
* 394 142
* 4062 17
= 4063 1
* 1 394
= 1588 4065
spec 66 142 3836
spec 4066 17 4067
subst 4064 161 945 4068 3836
* 127 142
* 5 4070
= 1 4063
* 4070 5
* 142 394
* 4074 17
= 4075 1
* 5 142
* 127 4077
* 142 1787
= 4079 1
* 5 127
* 4081 142
* 945 1
* 17 1620
= 4083 4084
* 163 1
* 127 59
= 4086 4087
all 4088
spec 86 5 3836
spec 4089 127 4090
spec 4085 142 4091
* 163 142
= 4059 4065
* 1 142
= 1620 4095
spec 66 127 3836
spec 4096 5 4097
refl 4093
law 4099
subst 4094 163 4081 4098 4100
= 1 4059
* 142 70
= 4057 4103
* 1586 1
* 394 59
= 4105 4106
all 4107
spec 86 127 3836
spec 4108 5 4109
spec 4104 142 4110
subst 4102 4093 4078 4111 4100
subst 4080 4093 4082 4101 4112
subst 4080 4082 4071 4092 4113
* 127 761
* 142 3030
= 4116 1620
spec 4066 5 4067
refl 4115
law 4119
subst 4117 761 4077 4118 4120
* 4074 1
* 142 1588
= 4122 4123
spec 4108 142 4109
spec 4124 5 4125
subst 4076 4115 4078 4121 4126
subst 4076 4078 4071 4114 4127
= 4063 2552
spec 4066 127 4067
refl 4061
law 4131
subst 4129 751 4070 4130 4132
subst 4064 4073 4071 4128 4133
subst 4072 4061 4071 4134 4132
subst 4060 4082 4071 4092 4101
subst 4060 4071 4061 4135 4136
subst 4060 4061 945 4069 4137
subst 4058 142 208 3836 4138
mp 4044 4056 4139
mp 4042 3836 4140
intro 4141
gen 4142
mp 4039 4041 4143
intro 4144
dne 4145
mp 839 4036 4146
intro 4147
mp 272 3836 4148
intro 4149
gen 4150
mp 1754 3836 4151
intro 4152
dne 4153
intro 4154
intro 4155
gen 4156
gen 4157
gen 4158
mp 1765 4035 4159
intro 4160
= 3982 161
imp 4162 89
all 4163
imp 4164 89
spec 4163 1 3836
= 4061 1
* 127 70
* 142 163
= 4169 1620
refl 4168
law 4171
subst 4170 70 5 3836 4172
* 1 929
= 1 4169
= 4169 1
* 127 2552
* 142 4081
= 4178 1
* 1 378
* 5 751
= 4181 59
spec 4096 17 4097
refl 4180
law 4184
subst 4182 378 929 4183 4185
* 2246 17
* 4077 1
* 5 1620
= 4188 4189
spec 86 1 3836
spec 85 127 4191
spec 4190 17 4192
* 268 17
* 761 127
= 4195 2246
spec 4096 1 4097
refl 4194
law 4198
subst 4196 268 2246 4197 4199
= 1 4195
* 761 1
* 142 59
= 4202 4203
spec 4108 1 4109
spec 4204 17 4205
subst 4201 4194 4177 4206 4199
subst 4179 4194 4187 4200 4207
subst 4179 4187 4180 4193 4208
subst 4179 4180 4174 4186 4209
spec 3956 1 3957
subst 4170 70 2552 4211 4172
subst 4176 4177 4174 4210 4212
subst 4175 4168 4174 4213 4172
* 929 1
= 4073 1
* 17 2246
= 4078 1
* 2552 127
* 4081 1
* 5 268
= 4220 4221
spec 85 17 4191
spec 4222 127 4223
* 70 127
= 4093 4095
refl 4225
law 4227
subst 4226 70 2552 4211 4228
= 1 4093
all 4204
spec 86 17 3836
spec 4231 1 4232
spec 4088 127 4233
subst 4230 4225 4217 4234 4228
subst 4218 4225 4219 4229 4235
subst 4218 4219 4174 4224 4236
* 17 268
= 4115 268
refl 4238
law 4240
subst 4239 268 2246 4197 4241
* 4070 1
* 127 1620
= 4243 4244
spec 4231 127 4232
spec 4245 1 4246
subst 4216 4238 4217 4242 4247
subst 4216 4217 4174 4237 4248
= 4061 64
refl 1751
law 4251
subst 4250 378 929 4183 4252
subst 4167 4215 4174 4249 4253
subst 4167 4174 4168 4214 4254
subst 4167 4168 163 4173 4255
mp 1752 4166 4256
intro 4257
mp 4165 3836 4258
intro 4259
gen 4260
mp 943 3836 4261
intro 4262
dne 4263
intro 4264
gen 4265
gen 4266
gen 4267
mp 1759 4161 4268
intro 4269
= 161 1
= 161 1620
= 762 127
imp 4273 89
imp 760 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 389 4279
imp 4280 89
imp 3855 4281
imp 4282 89
= 162 127
imp 4284 89
imp 760 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 389 4290
imp 4291 89
imp 2992 4292
imp 4293 89
imp 2675 780
+ 2326 1
= 4296 142
imp 4297 89
imp 3933 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 3523 4303
imp 4304 89
imp 4295 4305
imp 4306 89
= 3934 142
imp 4308 89
imp 3933 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 3523 4314
imp 4315 89
imp 3929 4316
imp 4317 89
imp 4318 768
imp 4307 4319
= 394 0
imp 4321 781
= 246 542
imp 4323 89
all 4324
imp 4325 89
= 7 549
imp 4327 89
all 4328
imp 4329 89
* 542 17
+ 4331 1
= 4332 394
imp 4333 89
imp 4330 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4326 4339
imp 4340 89
imp 4322 4341
imp 4342 89
imp 4321 206
+ 3549 1
= 4345 394
imp 4346 89
imp 4330 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4326 4352
imp 4353 89
imp 4344 4354
imp 4355 89
imp 4356 119
imp 4343 4357
all 4358
= 787 542
imp 4360 89
imp 786 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 523 4366
imp 4367 89
imp 782 4368
imp 4369 89
= 800 542
imp 4371 89
imp 786 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 523 4377
imp 4378 89
imp 799 4379
imp 4380 89
imp 4381 119
imp 4370 4382
all 4383
all 4384
spec 816 17 3836
spec 4385 127 4386
spec 4359 5 4387
spec 4320 1 4388
mp 4294 4389 3836
+ 268 0
= 4391 17
imp 4392 89
imp 389 4393
imp 4394 89
+ 3030 1
= 4396 142
imp 4397 89
imp 3933 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 3523 4403
imp 4404 89
imp 2737 4405
imp 4406 89
imp 4276 4407
imp 4311 4343
all 4409
= 818 394
imp 4411 89
imp 453 4412
imp 4413 89
imp 4414 4370
all 4415
all 4416
spec 826 17 3836
spec 4417 127 4418
spec 4410 1 4419
spec 4408 0 4420
= 0 127
imp 4422 89
= 2 142
imp 4424 89
all 4425
imp 4426 89
= 0 1
imp 4428 89
imp 4429 259
imp 112 4430
spec 225 0 3836
spec 4431 127 4432
spec 112 127 3836
mp 4427 4433 4434
refl 0
law 4436
subst 206 0 127 3836 4437
mp 1713 3836 4438
intro 4439
mp 4423 4435 4440
mp 389 3836 4441
+ 761 0
= 4443 1
= 1 761
refl 268
law 4446
subst 4445 268 2246 4197 4447
+ 2246 0
add0 2246
law 4450
+ 1 0
= 4443 4452
refl 4391
law 4454
subst 4453 268 2246 4197 4455
subst 4444 4449 2246 4451 4456
subst 4444 2246 268 4448 4457
subst 4444 268 17 3836 4458
mp 4392 4442 4459
intro 4460
mp 4395 4421 4461
mp 4283 4390 4462
refl 163
law 4464
subst 4272 5 1 4463 4465
subst 4271 268 17 3836 4466
mp 4042 3836 4467
intro 4468
* 0 17
= 4470 1
= 3501 1
= 3501 64
refl 127
law 4474
subst 3047 127 0 3836 4475
refl 48
law 4477
subst 4473 0 127 4476 4478
subst 4472 268 17 3836 4479
= 1 3501
spec 49 1 3836
subst 4481 48 0 4482 4478
spec 49 5 3836
subst 4471 0 48 4483 4484
subst 4471 48 17 4480 4485
= 161 2552
subst 4487 127 0 3836 4465
subst 4271 3501 17 4486 4488
mp 4042 3836 4489
intro 4490
mp 2560 4469 4491
intro 4492
dne 4493
mp 4042 3836 4494
intro 4495
gen 4496
mp 271 3836 4497
intro 4498
dne 4499
intro 4500
intro 4501
gen 4502
gen 4503
gen 4504
mp 844 4270 4505
intro 4506
= 0 17
imp 259 4429
spec 204 0 3836
spec 4509 17 4510
= 246 183
imp 4512 89
all 4513
imp 4514 89
imp 201 259
imp 4515 4516
imp 123 259
imp 255 4518
all 4519
spec 140 51 3836
spec 4520 208 4521
spec 4517 17 4522
imp 112 250
spec 190 0 3836
spec 4524 1 4525
spec 112 1 3836
mp 112 4526 4527
mp 250 4523 4528
mp 453 3836 3836
intro 4530
intro 4531
mp 821 3836 4532
intro 4533
dne 4534
mp 453 4529 4535
mp 523 4511 4536
subst 1501 17 0 3836 3917
mp 4508 4537 4538
intro 4539
dne 4540
intro 4541
mp 782 3836 4542
spec 792 1 3836
mp 822 4544 3836
intro 4545
intro 4546
mp 795 4543 4547
intro 4548
intro 4549
gen 4550
gen 4551
gen 4552
gen 4553
mp 827 4507 4554
intro 4555
mp 795 3836 3836
intro 4557
intro 4558
mp 797 3836 4559
intro 4560
dne 4561
imp 4508 89
= 2 127
imp 4564 89
all 4565
imp 4566 89
spec 4431 17 4432
spec 112 17 3836
mp 4567 4568 4569
subst 206 0 17 3836 4437
mp 780 3836 4571
intro 4572
mp 4563 4570 4573
mp 523 4562 4574
= 162 394
imp 4576 89
imp 760 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 389 4582
imp 4583 89
imp 2992 4584
mp 4583 3836 3836
intro 4586
intro 4587
mp 4585 3836 4588
intro 4589
dne 4590
mp 389 4591 4441
= 127 17
imp 4593 202
+ 751 5
= 4595 394
imp 4596 89
imp 541 4597
imp 4598 89
+ 4062 17
= 4600 542
imp 4601 89
imp 895 4602
imp 4603 89
= 4296 542
imp 4605 89
imp 3933 4606
imp 4607 89
= 142 127
imp 4609 769
imp 4610 89
imp 4608 4611
imp 4604 4612
= 592 549
imp 4614 89
all 4615
imp 4616 89
+ 2993 127
= 4618 549
imp 4619 89
imp 4617 4620
imp 4621 89
= 4345 549
imp 4623 89
imp 4330 4624
imp 4625 89
= 394 5
= 127 1
imp 4628 89
imp 4627 4629
imp 4630 89
imp 4626 4631
imp 4622 4632
all 4633
= 695 720
imp 4635 89
all 4636
imp 4637 89
* 549 542
+ 4639 17
= 4640 720
imp 4641 89
imp 4638 4642
imp 4643 89
= 7 720
imp 4645 89
all 4646
imp 4647 89
* 549 5
+ 4649 1
= 4650 720
imp 4651 89
imp 4648 4652
imp 4653 89
= 542 5
imp 4655 769
imp 4656 89
imp 4654 4657
imp 4644 4658
all 4659
all 4660
= 695 896
imp 4662 89
all 4663
imp 4664 89
* 720 127
+ 4666 17
= 4667 896
imp 4668 89
imp 4665 4669
imp 4670 89
= 7 896
imp 4672 89
all 4673
imp 4674 89
* 720 5
+ 4676 1
= 4677 896
imp 4678 89
imp 4675 4679
imp 4680 89
imp 4681 771
imp 4671 4682
all 4683
all 4684
all 4685
= 752 903
imp 4687 89
imp 750 4688
imp 4689 89
= 762 903
imp 4691 89
imp 760 4692
imp 4693 89
imp 4694 771
imp 4690 4695
all 4696
all 4697
all 4698
all 4699
spec 778 394 3836
spec 4700 142 4701
spec 4686 127 4702
spec 4661 5 4703
spec 4634 17 4704
spec 4613 1 4705
mp 4599 4706 3836
mp 4579 4707 3836
mp 4593 3836 3836
intro 4709
intro 4710
mp 4594 4708 4711
intro 4712
dne 4713
intro 4714
mp 4576 3836 3836
intro 4716
intro 4717
mp 4578 3836 4718
intro 4719
dne 4720
mp 4576 4715 4721
intro 4722
mp 760 3836 3836
intro 4724
intro 4725
mp 4578 3836 4726
intro 4727
dne 4728
mp 760 4723 4729
intro 4730
mp 4579 4731 3836
mp 4593 3836 4732
intro 4733
gen 4734
mp 4581 4592 4735
intro 4736
dne 4737
intro 4738
mp 788 3836 3836
intro 4740
intro 4741
mp 790 3836 4742
intro 4743
dne 4744
mp 788 4739 4745
intro 4746
mp 786 3836 3836
intro 4748
intro 4749
mp 790 3836 4750
intro 4751
dne 4752
mp 786 4747 4753
intro 4754
mp 791 4755 3836
mp 37 3836 4756
intro 4757
gen 4758
mp 793 4575 4759
intro 4760
dne 4761
mp 119 3836 4762
intro 4763
mp 799 3836 3836
intro 4765
intro 4766
mp 810 3836 4767
intro 4768
dne 4769
mp 780 4770 3836
subst 1205 1 0 4771 3877
mp 782 3836 3836
intro 4773
intro 4774
mp 797 3836 4775
intro 4776
dne 4777
mp 780 4778 3836
subst 768 0 1 4772 4779
mp 119 3836 4780
intro 4781
mp 1760 4764 4782
intro 4783
dne 4784
intro 4785
intro 4786
gen 4787
gen 4788
gen 4789
gen 4790
mp 817 4556 4791
intro 4792
= 394 208
imp 4794 89
all 4795
spec 367 142 3836
= 246 313
imp 4798 89
all 4799
imp 4800 89
= 246 591
imp 4802 89
all 4803
imp 4804 89
= 592 5
imp 4806 89
all 4807
imp 4808 89
imp 4809 259
imp 4805 4810
spec 4520 183 4521
spec 4811 142 4812
spec 4524 17 4525
mp 4567 4814 4569
mp 4801 4813 4815
mp 750 3836 3836
intro 4817
intro 4818
mp 755 3836 4819
intro 4820
dne 4821
mp 750 4816 4822
mp 3523 4797 4823
= 142 17
imp 767 89
imp 4825 4826
imp 4827 89
= 592 6
imp 4829 89
all 4830
imp 4831 89
* 208 142
+ 4833 127
= 4834 542
imp 4835 89
imp 4832 4836
imp 4837 89
* 208 17
+ 4839 5
= 4840 542
imp 4841 89
imp 188 4842
imp 4843 89
= 128 394
imp 4845 89
all 4846
imp 4847 89
= 2518 127
imp 4849 89
all 4850
imp 4851 89
= 2669 5
imp 4853 89
all 4854
imp 4855 89
= 8 542
imp 4857 89
all 4858
imp 4859 89
= 394 1
imp 4860 4861
imp 4856 4862
spec 229 142 3836
spec 4863 17 4864
= 695 183
imp 4866 89
all 4867
imp 4868 89
* 6 127
+ 4870 17
= 4871 549
+ 58 142
= 4873 549
imp 4874 393
imp 4872 4875
imp 4869 4876
= 592 313
imp 4878 89
all 4879
imp 4880 89
* 183 5
+ 4882 127
= 4883 720
* 183 1
+ 4885 394
= 4886 720
imp 4887 219
imp 4884 4888
imp 4881 4889
all 4890
+ 593 1
= 4892 591
imp 4893 89
all 4894
imp 4895 89
* 313 5
+ 4897 142
= 4898 896
= 617 896
imp 4900 219
imp 4899 4901
imp 4896 4902
all 4903
all 4904
= 599 903
= 602 903
imp 4907 219
imp 4906 4908
imp 597 4909
all 4910
all 4911
all 4912
= 599 949
= 602 949
imp 4915 219
imp 4914 4916
imp 597 4917
all 4918
all 4919
all 4920
all 4921
spec 611 542 3836
spec 4922 1 4923
spec 4913 5 4924
spec 4905 127 4925
spec 4891 17 4926
spec 4877 142 4927
mp 188 4928 3836
mp 4841 4929 3836
mp 4835 4930 3836
mp 4852 4865 4931
= 4892 183
imp 4933 89
all 4934
imp 4935 89
+ 1912 142
= 4937 549
+ 58 17
= 4939 549
imp 4940 4860
imp 4938 4941
imp 4936 4942
+ 2078 1
= 4944 313
imp 4945 89
all 4946
imp 4947 89
+ 4882 394
= 4949 720
+ 4885 127
= 4951 720
imp 4952 219
imp 4950 4953
imp 4948 4954
all 4955
+ 2470 1
= 4957 591
imp 4958 89
all 4959
imp 4960 89
+ 4897 542
= 4962 896
imp 4963 4901
imp 4961 4964
all 4965
all 4966
spec 4913 127 4924
spec 4967 5 4968
spec 4956 142 4969
spec 4943 17 4970
mp 4832 4971 3836
mp 4835 4972 3836
mp 4841 4973 3836
mp 4848 4932 4974
mp 4825 3836 4975
+ 4833 5
= 4834 4977
+ 1 142
= 4979 42
imp 4980 4825
+ 1 394
= 4982 13
imp 4983 4627
all 4984
spec 46 127 3836
spec 4985 5 4986
spec 4981 4833 4987
= 4937 1
= 549 1
= 4871 4939
= 1 394
refl 142
law 4993
subst 4992 142 17 4975 4994
refl 4840
law 4996
subst 4991 17 142 4995 4997
= 1 4871
subst 4999 4840 542 3836 4997
subst 4990 4840 4977 4998 5000
subst 4989 542 4977 5001 3836
mp 4978 4988 5002
mp 767 4976 5003
intro 5004
intro 5005
mp 4841 3836 3836
intro 5007
intro 5008
mp 4843 3836 5009
intro 5010
dne 5011
mp 4841 5006 5012
intro 5013
mp 188 3836 3836
intro 5015
intro 5016
mp 4843 3836 5017
intro 5018
dne 5019
mp 188 5014 5020
intro 5021
= 695 5
imp 5023 89
all 5024
imp 5025 89
+ 2246 17
= 5027 549
imp 5028 89
imp 5026 5029
imp 5030 89
subst 5031 394 208 3836 3836
mp 4844 5022 5032
intro 5033
mp 4835 3836 3836
intro 5035
intro 5036
mp 4837 3836 5037
intro 5038
dne 5039
mp 4835 5034 5040
intro 5041
mp 4832 3836 3836
intro 5043
intro 5044
mp 4837 3836 5045
intro 5046
dne 5047
mp 4832 5042 5048
intro 5049
= 4892 5
imp 5051 89
all 5052
imp 5053 89
+ 4065 142
= 5055 549
imp 5056 89
imp 5054 5057
imp 5058 89
subst 5059 394 208 3836 3836
mp 4838 5050 5060
mp 4828 3836 5061
intro 5062
gen 5063
mp 4796 4824 5064
intro 5065
dne 5066
intro 5067
intro 5068
gen 5069
gen 5070
gen 5071
gen 5072
gen 5073
gen 5074
mp 779 4793 5075
intro 5076
* 593 17
+ 5078 142
s 5079
+ 5080 1
= 5081 5079
imp 5082 89
all 5083
imp 5084 89
spec 196 599 3836
+ 2219 127
+ 5087 1
= 5088 5079
imp 5089 89
all 5090
imp 5091 89
= 5081 5087
imp 5093 89
all 5094
imp 5095 89
* 2078 127
+ 5097 394
s 5098
+ 5099 1
* 2078 17
+ 5101 142
= 5100 5102
imp 5103 89
all 5104
imp 5105 89
+ 5102 1
= 5107 5
imp 5108 89
all 5109
imp 5110 89
= 5100 5
imp 5112 89
all 5113
imp 5114 89
imp 5111 5115
imp 5106 5116
* 2470 142
+ 5118 542
s 5119
+ 5120 1
= 5121 17
imp 5122 89
all 5123
imp 5124 89
= 5121 5
imp 5126 89
all 5127
imp 5128 89
imp 123 5129
imp 5125 5130
all 5131
s 599
spec 140 5133 3836
spec 5132 602 5134
spec 5117 599 5135
+ 5078 593
+ 5137 1
= 5138 5087
imp 5139 89
all 5140
imp 5141 89
= 5081 5137
imp 5143 89
all 5144
imp 5145 89
+ 5097 2078
= 5100 5147
imp 5148 89
all 5149
imp 5150 89
+ 5147 1
= 5152 5
imp 5153 89
all 5154
imp 5155 89
imp 5156 5115
imp 5151 5157
+ 598 591
spec 5132 5159 5134
spec 5158 602 5160
+ 5078 591
+ 5162 1
= 5163 5137
imp 5164 89
all 5165
imp 5166 89
= 5081 5162
imp 5168 89
all 5169
imp 5170 89
+ 5097 593
= 5100 5172
imp 5173 89
all 5174
imp 5175 89
+ 5172 1
= 5177 5
imp 5178 89
all 5179
imp 5180 89
imp 5181 5115
imp 5176 5182
+ 598 313
spec 5132 5184 5134
spec 5183 5159 5185
= 5133 5184
= 5080 1
imp 5188 5115
spec 125 5133 3836
spec 5189 5184 5190
= 1 5162
addS 598 127
law 5193
refl 5184
law 5195
subst 5192 5184 5133 5194 5196
mp 5187 5191 5197
mp 5171 5186 5198
+ 5078 1
= 5200 5078
imp 5201 89
all 5202
imp 5203 89
+ 5097 1
= 5205 5097
imp 5206 89
all 5207
imp 5208 89
+ 5097 5
= 5177 5210
imp 5211 89
all 5212
imp 5213 89
imp 5054 5214
imp 5209 5215
+ 5118 1
= 5217 5118
imp 5218 89
all 5219
imp 5220 89
+ 5118 17
+ 5222 1
+ 5118 5
= 5223 5224
imp 5225 89
all 5226
imp 5227 89
imp 123 5228
imp 5221 5229
all 5230
s 720
* 5232 394
+ 5233 1
= 5234 127
imp 5235 89
all 5236
imp 5237 89
+ 5233 17
+ 5239 1
= 5240 150
imp 5241 89
all 5242
imp 5243 89
imp 123 5244
imp 5238 5245
all 5246
all 5247
spec 159 598 3836
spec 5248 598 5249
spec 5231 313 5250
spec 5216 591 5251
spec 107 598 3836
mp 5204 5252 5253
mp 597 5254 3836
mp 5167 5199 5255
mp 5146 5161 5256
+ 2219 1
= 5258 5087
imp 5259 89
all 5260
imp 5261 89
= 5138 2219
imp 5263 89
all 5264
imp 5265 89
= 5152 5101
imp 5267 89
all 5268
imp 5269 89
+ 5101 1
= 5271 5
imp 5272 89
all 5273
imp 5274 89
imp 5275 5156
imp 5270 5276
+ 5118 2470
+ 5278 1
= 5279 17
imp 5280 89
all 5281
imp 5282 89
= 5279 5
imp 5284 89
all 5285
imp 5286 89
imp 123 5287
imp 5283 5288
all 5289
spec 140 5159 3836
spec 5290 601 5291
spec 5277 602 5292
* 593 183
+ 5294 1
= 5295 2219
imp 5296 89
all 5297
imp 5298 89
= 5138 5294
imp 5300 89
all 5301
imp 5302 89
* 2078 313
= 5152 5304
imp 5305 89
all 5306
imp 5307 89
+ 5304 1
= 5309 5
imp 5310 89
all 5311
imp 5312 89
imp 5313 5156
imp 5308 5314
* 591 6
spec 5290 5316 5291
spec 5315 601 5317
= 5159 5316
= 5137 1
imp 5320 5156
spec 125 5159 3836
spec 5321 5316 5322
= 1 5294
mulS 591 5
law 5325
refl 5316
law 5327
subst 5324 5316 5159 5326 5328
mp 5319 5323 5329
mp 5303 5318 5330
= 4892 593
imp 5332 89
all 5333
imp 5334 89
= 4944 2078
imp 5336 89
all 5337
imp 5338 89
= 5309 2372
imp 5340 89
all 5341
imp 5342 89
imp 5026 5343
imp 5339 5344
= 4957 2470
imp 5346 89
all 5347
imp 5348 89
* 2470 17
+ 5350 1
= 5351 2471
imp 5352 89
all 5353
imp 5354 89
imp 123 5355
imp 5349 5356
all 5357
+ 5232 1
= 5359 127
imp 5360 89
all 5361
imp 5362 89
* 5232 17
+ 5364 1
= 5365 163
imp 5366 89
all 5367
imp 5368 89
imp 123 5369
imp 5363 5370
all 5371
all 5372
spec 172 591 3836
spec 5373 591 5374
spec 5358 6 5375
spec 5345 1 5376
spec 107 591 3836
mp 5335 5377 5378
mp 201 5379 3836
mp 5299 5331 5380
mp 5266 5293 5381
= 602 602
spec 5260 17 3836
refl 602
law 5385
mp 5383 5384 5386
intro 5387
mp 5262 5382 5388
mp 5142 5257 5389
mp 5096 5136 5390
= 602 599
= 5087 1
imp 5393 5111
spec 125 602 3836
spec 5394 599 5395
= 1 5079
refl 599
law 5398
subst 5397 599 394 3836 5399
subst 5393 394 599 5400 3836
mp 5392 5396 5401
mp 5092 5391 5402
mp 5085 5086 5403
intro 5404
spec 589 1 3836
spec 588 5 5406
mp 3302 5407 3836
mp 201 5405 5408
intro 5409
dne 5410
intro 5411
intro 5412
intro 5413
gen 5414
gen 5415
gen 5416
gen 5417
gen 5418
gen 5419
mp 612 5077 5420
intro 5421
spec 225 1 3836
spec 224 5 5423
imp 302 294
spec 221 5 3836
spec 5425 1 5426
mp 215 5427 3836
mp 219 5424 5428
imp 768 136
spec 125 5 3836
spec 5430 1 5431
subst 1205 1 5 3836 3877
mp 119 5432 5433
mp 123 3836 5434
intro 5435
mp 1321 5429 5436
intro 5437
gen 5438
gen 5439
mp 590 5422 5440
intro 5441
spec 213 1 3836
spec 4509 1 4510
mp 259 5444 3836
subst 1205 1 0 3836 3877
mp 4428 5445 5446
intro 5447
mp 207 5443 5448
intro 5449
gen 5450
mp 368 5442 5451
intro 5452
mp 3081 3836 3836
mp 3802 5454 3836
intro 5455
mp 3805 5453 5456
intro 5457
mp 3356 3836 3836
mp 3386 3836 3836
mp 3796 5460 3836
intro 5461
mp 3799 5459 5462
intro 5463
mp 3802 5458 5464
intro 5465
= 18 1
imp 3395 3518
= 3734 142
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 3733 5473
imp 5474 89
imp 3400 5475
imp 5476 89
imp 5468 5477
imp 5478 89
= 1 3749
imp 3395 5480
+ 142 51
= 3401 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 1139 5487
imp 5488 89
imp 3400 5489
imp 5490 89
imp 5481 5491
imp 5492 89
imp 5493 3761
imp 5479 5494
= 5 142
imp 3395 5496
= 3734 394
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 3733 5502
imp 5503 89
imp 3400 5504
imp 5505 89
imp 5497 5506
imp 5507 89
= 1 5482
imp 3395 5509
+ 394 51
= 3401 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 1139 5516
imp 5517 89
imp 3400 5518
imp 5519 89
imp 5510 5520
imp 5521 89
imp 5522 3761
imp 5508 5523
all 5524
spec 3765 17 3836
spec 5525 1 5526
spec 5495 5 5527
mp 3791 5528 3836
mp 3779 5529 3836
= 25 42
spec 15 5 3836
spec 5531 1 5532
subst 5467 13 51 5530 5533
intro 5534
intro 5535
gen 5536
gen 5537
gen 5538
mp 3796 5466 5539
intro 5540
= 127 3417
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
+ 51 0
add0 51
law 5548
= 18 246
imp 119 5550
imp 3284 5551
= 142 5
= 148 8
imp 768 5554
imp 5553 5555
all 5556
all 5557
spec 3393 5 3836
spec 5558 1 5559
spec 3391 51 5560
spec 5552 0 5561
imp 3395 1501
= 3401 142
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 1139 5568
imp 5569 89
imp 3400 5570
imp 5571 89
imp 5563 5572
imp 5573 89
imp 5574 1203
all 5575
imp 5546 5576
imp 5576 5546
imp 5578 89
imp 5577 5579
spec 3656 17 3836
mp 5577 3836 3836
intro 5582
intro 5583
mp 5580 5581 5584
intro 5585
dne 5586
mp 5546 5587 3836
spec 5575 5 5588
mp 3745 5589 3836
mp 1201 5562 5590
imp 5493 206
= 3749 3417
imp 5593 89
all 5594
imp 5595 89
all 5592
imp 5596 5597
imp 5597 5596
imp 5599 89
imp 5598 5600
spec 3647 3746 3836
mp 5598 3836 3836
intro 5603
intro 5604
mp 5601 5602 5605
intro 5606
dne 5607
imp 5596 5546
imp 5546 5596
imp 5610 89
imp 5609 5611
spec 3727 17 3836
mp 5610 3836 3836
intro 5614
intro 5615
mp 5612 5613 5616
intro 5617
dne 5618
mp 5546 5619 3836
mp 5596 5608 5620
spec 5592 1 5621
mp 3760 5622 3836
mp 206 5591 5623
subst 5467 5547 51 5549 5624
mp 3761 3836 5625
intro 5626
+ 0 51
spec 3 51 3836
= 18 2
imp 119 5630
imp 780 5631
spec 3391 0 5560
spec 5632 51 5633
imp 5574 206
all 5635
imp 5545 5636
imp 5636 5545
imp 5638 89
imp 5637 5639
spec 3647 17 3836
mp 5637 3836 3836
intro 5642
intro 5643
mp 5640 5641 5644
intro 5645
dne 5646
mp 5545 5647 3836
spec 5635 5 5648
mp 3745 5649 3836
mp 781 5634 5650
imp 5493 1203
imp 5596 89
all 5652
imp 5653 5654
imp 5654 5653
imp 5656 89
imp 5655 5657
spec 3656 3746 3836
mp 5655 3836 3836
intro 5660
intro 5661
mp 5658 5659 5662
intro 5663
dne 5664
mp 5609 3836 3836
intro 5666
intro 5667
mp 5612 5613 5668
intro 5669
dne 5670
mp 5596 5671 3836
mp 5545 5672 3836
intro 5673
mp 5653 5665 5674
spec 5652 1 5675
mp 3760 5676 3836
mp 1203 5651 5677
subst 5467 5628 51 5629 5678
mp 3761 3836 5679
intro 5680
mp 5546 5627 5681
intro 5682
dne 5683
intro 5684
intro 5685
gen 5686
gen 5687
gen 5688
mp 3766 5541 5689
intro 5690
imp 3421 3661
imp 3661 3421
imp 5693 89
imp 5692 5694
imp 5695 89
imp 3722 5696
imp 5696 3722
imp 5698 89
imp 5697 5699
spec 3716 1 3836
spec 3715 51 5701
mp 5697 3836 3836
intro 5703
intro 5704
mp 5700 5702 5705
intro 5706
dne 5707
mp 3722 5708 3836
mp 5692 3836 3836
intro 5710
intro 5711
mp 5695 5709 5712
intro 5713
dne 5714
mp 3421 5715 3836
mp 3661 3836 5716
intro 5717
intro 5718
mp 3723 3836 5719
mp 5698 3836 3836
intro 5721
intro 5722
mp 5700 5702 5723
intro 5724
dne 5725
mp 3421 3836 3836
intro 5727
dne 5728
intro 5729
mp 5692 3836 5730
mp 3661 3836 3836
intro 5732
dne 5733
intro 5734
mp 5693 5731 5735
intro 5736
mp 5696 5726 5737
intro 5738
mp 3724 5720 5739
intro 5740
gen 5741
mp 3728 5691 5742
intro 5743
+ 142 1174
= 5745 3664
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5545 3421
imp 3421 5545
imp 5754 89
imp 5753 5755
imp 5756 89
imp 5752 5757
imp 5757 5752
imp 5759 89
imp 5758 5760
imp 5761 89
spec 3686 5 3836
spec 5762 1 5763
mp 3681 3836 3836
intro 5765
intro 5766
mp 3684 5764 5767
intro 5768
dne 5769
+ 3387 1174
+ 17 17
+ 5772 1111
= 5771 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
+ 148 1174
+ 3387 1111
= 5781 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
+ 127 1111
= 5745 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5789 5797
+ 394 17
+ 5799 1174
= 5800 5782
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
+ 394 1174
= 5808 5790
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5807 5815
all 5816
all 5798
all 5818
spec 3700 845 3836
spec 5819 5 5820
spec 5817 1 5821
spec 5798 1 5822
+ 0 1174
= 5824 5773
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
+ 0 1111
= 5771 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
+ 142 127
+ 5840 1174
= 5841 5832
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
= 5824 3664
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
= 5841 3664
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5855 5862
imp 5848 5863
+ 394 142
+ 5865 1174
= 5866 5790
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
= 5866 3664
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 3671 5880
imp 5873 5881
all 5882
imp 3671 5752
imp 5797 5884
all 5885
all 5886
spec 1617 845 3836
spec 5887 8 5888
spec 5883 0 5889
spec 5864 3417 5890
= 1111 18
imp 5892 89
all 5893
imp 5894 89
+ 17 1174
= 5896 5832
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 1115 5903
spec 1653 845 3836
spec 5904 8 5905
imp 3710 5895
imp 5895 3710
imp 5908 89
imp 5907 5909
spec 3426 8 3836
mp 5907 3836 3836
intro 5912
intro 5913
mp 5910 5911 5914
intro 5915
dne 5916
mp 3710 5917 3836
mp 5895 5906 5918
mp 5839 5891 5919
+ 5772 1174
= 5921 5832
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
+ 127 127
+ 5929 1174
= 5930 3664
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
+ 5929 1111
= 5896 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5937 5945
= 5896 5790
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 3671 5953
all 5954
spec 1640 845 3836
spec 5955 3417 5956
spec 5946 0 5957
+ 5 5
= 1111 5959
imp 5960 89
all 5961
imp 5962 89
spec 5904 3417 5905
= 5959 3417
imp 5965 89
all 5966
imp 5967 89
imp 5968 5963
imp 5963 5968
imp 5970 89
imp 5969 5971
spec 3426 3417 3836
mp 5969 3836 3836
intro 5974
intro 5975
mp 5972 5973 5976
intro 5977
dne 5978
= 3417 3417
spec 5966 1 3836
refl 3417
law 5982
mp 5980 5981 5983
intro 5984
mp 5968 5979 5985
mp 5963 5964 5986
mp 5928 5958 5987
mp 5831 5920 5988
mp 5780 5823 5989
mp 3671 5770 5990
intro 5991
mp 3711 3836 5992
mp 5908 3836 3836
intro 5994
intro 5995
mp 5910 5911 5996
intro 5997
dne 5998
imp 5903 1115
spec 1584 845 3836
spec 6000 8 6001
= 5841 5938
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 5937 5862
imp 6009 6010
spec 5883 3417 5889
spec 6011 0 6012
imp 5797 5789
imp 5815 5807
all 6015
all 6014
all 6017
spec 3705 845 3836
spec 6018 5 6019
spec 6016 1 6020
spec 6014 1 6021
mp 3682 3836 3836
intro 6023
intro 6024
mp 3684 5764 6025
intro 6026
dne 6027
mp 3680 6028 3836
mp 3671 6022 6029
mp 5780 6013 6030
mp 5928 6031 5987
mp 5839 6002 6032
mp 5895 5999 6033
intro 6034
mp 3712 5993 6035
intro 6036
gen 6037
gen 6038
mp 3717 5744 6039
intro 6040
+ 394 127
+ 6042 3549
+ 5840 2719
= 6043 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
+ 2329 4649
* 549 1
+ 5865 6053
= 6052 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
+ 6042 4331
= 6062 6044
imp 6063 89
all 6064
imp 6065 89
spec 6059 5 3836
spec 6064 1 3836
= 6062 1
+ 1587 17
+ 394 4331
+ 6071 127
= 6072 1
+ 1589 17
+ 142 3549
+ 6075 127
= 6076 1
+ 4065 3430
+ 5840 3549
= 1 6079
= 6079 1
+ 3430 4065
+ 127 142
+ 6083 2126
= 6084 1
+ 4065 127
+ 17 6086
+ 2126 1
+ 127 6088
+ 2126 128
= 6089 6090
+ 142 8
+ 5 143
= 6092 6093
all 6094
spec 34 17 3836
spec 6095 4065 6096
spec 6091 127 6097
+ 127 4065
+ 17 6099
+ 142 2126
+ 127 6101
= 6102 128
= 143 4979
spec 15 127 3836
spec 6104 4065 6105
refl 6100
law 6107
subst 6103 6099 6086 6106 6108
+ 6083 1
+ 127 143
= 6110 6111
+ 142 5
+ 6113 1
= 6114 6092
all 6115
spec 23 17 3836
spec 6116 127 6117
spec 6112 4065 6118
subst 6085 6100 6087 6109 6119
subst 6085 6087 6078 6098 6120
+ 6083 3549
= 6122 6110
* 1 542
= 2719 6124
spec 66 394 3836
spec 6125 1 6126
refl 3431
law 6128
subst 6123 1588 4065 6127 6129
+ 1 3549
= 6079 6131
spec 6104 17 6105
refl 3689
law 6134
subst 6132 3387 3430 6133 6135
subst 6081 3431 6082 6130 6136
subst 6081 6082 6078 6121 6137
subst 6080 3689 6078 6138 6135
+ 6086 17
+ 2126 142
+ 6141 127
= 6142 1
+ 4065 3387
+ 2126 5840
= 6145 6088
refl 6144
law 6147
subst 6146 3387 3430 6133 6148
+ 6141 1
+ 2126 143
= 6150 6151
* 17 549
+ 6153 5
+ 6154 1
+ 6153 8
= 6155 6156
all 6157
spec 23 4065 3836
spec 6158 127 6159
spec 6152 17 6160
subst 6143 6144 6078 6149 6161
+ 1 127
= 6076 6163
= 6075 1
= 6075 143
refl 1589
law 6167
subst 6166 1588 4065 6127 6168
subst 6165 6099 6086 6106 6169
refl 6074
law 6171
subst 6164 1589 6086 6170 6172
subst 6077 6140 6078 6162 6173
subst 6077 6078 3689 6139 6174
= 6072 6163
refl 6070
law 6177
subst 6176 1587 1589 3836 6178
subst 6073 6074 3689 6175 6179
+ 1971 3428
= 1 6072
+ 1971 142
+ 6183 17
* 17 542
+ 6185 394
+ 6186 127
= 6187 1
+ 1971 148
+ 6185 6042
+ 6185 1
= 6190 6191
= 2518 4982
spec 15 142 3836
spec 6193 17 6194
refl 6189
law 6196
subst 6192 148 3428 6195 6197
+ 6186 1
+ 6185 2518
= 6199 6200
* 127 549
+ 6202 5
+ 6203 1
+ 6202 8
= 6204 6205
all 6206
spec 23 1971 3836
spec 6207 142 6208
spec 6201 17 6209
subst 6188 6189 6181 6198 6210
= 6071 1
+ 142 1971
spec 6193 1971 6194
= 6071 2518
spec 6125 5 6126
refl 1587
law 6217
subst 6215 1586 1971 6216 6218
subst 6212 6213 6183 6214 6219
subst 6176 1587 6183 6220 6178
subst 6073 6184 6181 6211 6221
subst 6182 6070 6181 6222 6178
+ 3428 1971
+ 127 394
+ 6225 6185
= 6226 1
+ 17 6183
+ 127 6191
+ 6185 128
= 6229 6230
spec 6095 1971 6096
spec 6231 142 6232
+ 17 6213
+ 394 6185
+ 127 6235
= 6236 128
refl 6234
law 6238
subst 6237 6213 6183 6214 6239
+ 6225 1
+ 127 2518
= 6241 6242
spec 6116 142 6117
spec 6243 1971 6244
subst 6227 6234 6228 6240 6245
subst 6227 6228 6181 6233 6246
+ 6225 4331
= 6248 6241
refl 3429
law 6250
subst 6249 1586 1971 6216 6251
+ 1 4331
= 6062 6253
refl 3688
law 6255
subst 6254 148 3428 6195 6256
subst 6069 3429 6224 6252 6257
subst 6069 6224 6181 6247 6258
subst 6069 6181 6070 6223 6259
subst 6069 6070 3689 6180 6260
mp 3690 6068 6261
intro 6262
mp 6066 6067 6263
intro 6264
mp 6061 3836 6265
intro 6266
gen 6267
mp 1592 3836 6268
intro 6269
dne 6270
mp 6051 3836 6271
intro 6272
gen 6273
mp 1595 3836 6274
intro 6275
dne 6276
intro 6277
gen 6278
gen 6279
gen 6280
gen 6281
mp 3706 6041 6282
intro 6283
+ 542 4649
+ 394 6053
= 6285 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
= 6071 3551
imp 6294 89
all 6295
imp 6296 89
spec 6291 5 3836
spec 6295 1 3836
+ 17 1587
+ 17 1589
= 6300 6301
+ 1 6071
+ 1 6075
= 6303 6304
= 6071 6075
imp 6305 6306
* 549 127
+ 542 6308
+ 1 6309
= 6310 13
= 6309 5
imp 6311 6312
all 6313
spec 46 1587 3836
spec 6314 1589 6315
spec 6307 17 6316
+ 127 6071
= 6318 1
+ 127 6075
= 1 6320
= 6320 1
= 6320 128
refl 6301
law 6324
subst 6323 1589 6086 6170 6325
subst 6322 6087 6078 6098 6326
subst 6321 6301 6078 6327 6325
subst 6081 6078 6301 6328 6138
subst 6069 3689 6301 6329 3836
= 1 6062
subst 6331 3688 6181 6259 6256
= 6318 128
refl 6300
law 6334
subst 6333 1587 6183 6220 6335
subst 6319 6228 6181 6233 6336
subst 6319 6181 3688 6332 6337
subst 6319 3688 6301 6330 6338
mp 6302 6317 6339
mp 1590 6299 6340
intro 6341
mp 6297 6298 6342
intro 6343
mp 6293 3836 6344
intro 6345
gen 6346
mp 3692 3836 6347
intro 6348
dne 6349
mp 3558 3836 6350
intro 6351
gen 6352
mp 3695 3836 6353
intro 6354
dne 6355
intro 6356
gen 6357
gen 6358
gen 6359
gen 6360
mp 3701 6284 6361
intro 6362
spec 3426 1 3836
mp 3423 3836 3836
intro 6365
intro 6366
mp 3425 6364 6367
intro 6368
dne 6369
spec 6000 1 6001
= 3663 5832
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
+ 142 1111
= 3663 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 5752 3671
imp 6386 6387
spec 5887 1 5888
spec 5886 5 6389
spec 6388 0 6390
= 5896 6379
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 5752 6398
spec 5955 5 5956
spec 6399 1 6400
mp 3671 6401 3836
mp 5953 6391 6402
spec 5904 5 5905
imp 3675 1185
imp 1185 3675
imp 6406 89
imp 6405 6407
spec 3426 5 3836
mp 6405 3836 3836
intro 6410
intro 6411
mp 6408 6409 6412
intro 6413
dne 6414
mp 3675 6415 3836
mp 1185 6404 6416
mp 6378 6403 6417
mp 5903 6371 6418
mp 1115 6370 6419
intro 6420
mp 3676 3836 6421
mp 6406 3836 3836
intro 6423
intro 6424
mp 6408 6409 6425
intro 6426
dne 6427
spec 6000 5 6001
= 5808 3664
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 3671 6436
imp 5815 6437
all 6438
spec 5887 5 5888
spec 6439 1 6440
spec 5885 0 6441
spec 5955 1 5956
spec 5954 5 6443
mp 5953 6444 6402
mp 3671 6442 6445
spec 5904 1 5905
mp 3422 3836 3836
intro 6448
intro 6449
mp 3425 6364 6450
intro 6451
dne 6452
mp 3421 6453 3836
mp 1115 6447 6454
mp 5903 6446 6455
mp 6378 6429 6456
mp 1185 6428 6457
intro 6458
mp 3677 6422 6459
intro 6460
intro 6461
mp 3681 3836 6462
imp 3675 89
+ 51 1174
= 6465 3664
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
+ 51 1111
= 3663 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
= 5745 6473
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6472 5752
imp 6487 6488
spec 6439 51 6440
spec 6489 1 6490
imp 3791 89
all 6492
imp 3633 89
all 6494
imp 6495 89
spec 1536 5 3836
spec 6496 845 6497
spec 5575 1 5588
mp 3791 6499 3836
spec 5954 17 6443
+ 394 1111
= 5896 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 5574 6509
imp 781 3047
= 1521 394
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 409 6516
imp 6517 89
imp 255 6518
imp 6519 89
imp 6511 6520
imp 6521 89
+ 542 268
= 1574 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6522 6530
all 6531
spec 1711 17 3836
spec 6532 845 6533
spec 6510 1 6534
mp 3791 6535 3836
mp 6398 6501 6536
subst 6436 1 51 6500 6537
mp 6487 3836 6538
intro 6539
gen 6540
mp 6493 6498 6541
intro 6542
dne 6543
mp 6480 6491 6544
= 5896 6473
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
spec 5954 51 6443
imp 3412 89
all 6554
spec 1536 1 3836
spec 1535 845 6556
imp 3791 1203
all 6558
imp 6464 6559
imp 6559 6464
imp 6561 89
imp 6560 6562
spec 3656 5 3836
mp 6560 3836 3836
intro 6565
intro 6566
mp 6563 6564 6567
intro 6568
dne 6569
imp 5545 3675
imp 3675 5545
imp 6572 89
imp 6571 6573
mp 6572 3836 3836
intro 6575
intro 6576
mp 6574 3836 6577
intro 6578
dne 6579
mp 3675 6580 3836
mp 5545 3836 6581
intro 6582
mp 6464 6570 6583
spec 6558 1 6584
mp 3412 6585 3836
imp 3791 6398
+ 394 268
= 1574 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 3633 6595
all 6596
spec 1711 5 3836
spec 6597 845 6598
spec 6587 1 6599
mp 3412 6600 3836
mp 5953 6444 6601
subst 5752 1 51 6586 6602
mp 6480 3836 6603
intro 6604
gen 6605
mp 6555 6557 6606
intro 6607
dne 6608
mp 6552 6553 6609
mp 6472 6545 6610
mp 3671 3836 6611
intro 6612
= 5745 5832
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 5855 5752
imp 6620 6621
spec 6439 0 6440
spec 6622 1 6623
mp 6378 6624 6417
spec 5954 0 6443
mp 3676 3836 3836
intro 6627
intro 6628
mp 3679 3836 6629
intro 6630
dne 6631
mp 3675 6632 3836
mp 3421 6453 6633
mp 1115 6447 6634
mp 5903 6626 6635
mp 5855 6625 6636
mp 3671 3836 6637
intro 6638
mp 6464 6613 6639
intro 6640
dne 6641
intro 6642
mp 3682 6463 6643
intro 6644
gen 6645
gen 6646
mp 3687 6363 6647
intro 6648
imp 3395 1203
= 3401 51
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 1139 6655
imp 6656 89
imp 3400 6657
imp 6658 89
imp 6650 6659
imp 6660 89
imp 6661 1203
all 6662
imp 3662 6663
imp 6663 3662
imp 6665 89
imp 6664 6666
spec 3656 51 3836
mp 6665 3836 3836
intro 6669
intro 6670
mp 6667 6668 6671
intro 6672
dne 6673
= 6465 6473
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
+ 51 69
+ 51 70
= 6682 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 781 1203
= 1521 51
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 409 6696
imp 6697 89
imp 255 6698
imp 6699 89
imp 6691 6700
imp 6701 89
imp 6702 1203
all 6703
imp 1120 6704
imp 6690 6705
= 6682 3614
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6702 1399
all 6714
imp 201 6715
imp 6713 6716
all 6717
spec 3639 51 3836
spec 6718 51 6719
spec 6706 845 6720
= 5896 3664
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
spec 3499 845 3836
spec 6728 51 6729
mp 6681 6721 6730
+ 845 0
= 6732 845
spec 1133 0 3836
= 6732 1
+ 51 51
= 1 6736
= 6736 1
s 5547
= 6739 208
refl 6739
law 6741
subst 6740 5547 51 5549 6742
addS 51 0
law 6744
subst 6738 6739 845 6743 6745
refl 6736
law 6747
subst 6737 6736 845 6746 6748
refl 845
law 6750
subst 3183 845 6736 6749 6751
+ 6736 0
add0 6736
law 6754
= 6732 4452
refl 6732
law 6757
subst 6756 845 6736 6749 6758
subst 6735 6753 6736 6755 6759
subst 6735 6736 845 6752 6760
mp 6733 6734 6761
intro 6762
mp 1135 6731 6763
mp 6663 6674 6764
mp 3662 6649 6765
intro 6766
imp 3791 3413
spec 3415 5 3836
spec 6768 1 6769
mp 3412 6770 3836
imp 206 1185
imp 1185 206
imp 6773 89
imp 6772 6774
= 1111 127
imp 6776 89
all 6777
imp 6778 89
imp 206 6779
imp 6779 206
imp 6781 89
imp 6780 6782
imp 6783 89
imp 3791 6784
imp 206 2806
imp 2806 206
imp 6787 89
imp 6786 6788
imp 6789 89
imp 3633 6790
all 6791
spec 3611 5 3836
spec 6792 845 6793
spec 6785 1 6794
mp 3412 6795 3836
mp 6772 3836 3836
intro 6797
intro 6798
mp 6775 6796 6799
intro 6800
dne 6801
mp 206 6802 3836
mp 1185 6428 6803
mp 3675 3836 6804
intro 6805
mp 207 6771 6806
intro 6807
gen 6808
intro 6809
mp 3652 3836 6810
= 0 51
= 246 51
imp 6813 89
all 6814
imp 6815 89
spec 4509 51 4510
spec 250 0 3836
mp 6816 6817 6818
spec 6558 1 3836
mp 3412 6820 3836
imp 3791 206
all 6822
imp 3675 6823
imp 6823 3675
imp 6825 89
imp 6824 6826
spec 3647 5 3836
mp 6824 3836 3836
intro 6829
intro 6830
mp 6827 6828 6831
intro 6832
dne 6833
mp 3675 6834 3836
spec 6822 1 6835
mp 3412 6836 3836
subst 1205 1 0 6837 3877
subst 4428 1 51 6821 6838
mp 6812 6819 6839
mp 89 3836 6840
intro 6841
gen 6842
mp 6555 6557 6843
intro 6844
dne 6845
intro 6846
intro 6847
mp 3653 6811 6848
intro 6849
gen 6850
mp 3657 6767 6851
intro 6852
+ 127 69
+ 0 70
= 6854 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 1532 206
all 6863
imp 259 6864
imp 6862 6865
spec 3639 1 3836
spec 3638 0 6867
spec 6866 845 6868
mp 5903 6869 6455
= 6736 845
spec 3398 51 3836
mp 6871 6872 6752
intro 6873
mp 3400 6870 6874
intro 6875
mp 3643 3836 6876
spec 6822 1 3836
mp 3412 6878 3836
subst 5752 1 0 6879 6602
mp 6378 3836 6880
intro 6881
gen 6882
mp 6555 6557 6883
intro 6884
dne 6885
mp 5903 6371 6886
mp 1115 6370 6887
intro 6888
mp 3644 6877 6889
intro 6890
gen 6891
mp 3648 6853 6892
intro 6893
= 695 17
imp 6895 89
all 6896
imp 6897 89
imp 786 119
imp 1097 6899
imp 1605 6900
all 6901
spec 3489 5 3836
spec 6902 1 6903
spec 3487 17 6904
+ 394 163
= 6906 1701
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
+ 542 1620
= 1619 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
+ 542 761
= 6922 1621
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 1628
imp 6921 6930
+ 127 2719
= 6075 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
+ 127 3549
+ 17 2719
= 6940 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
= 6075 6941
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6948 6955
imp 6939 6956
all 6957
all 6958
spec 1617 5 3836
spec 6959 1 6960
spec 1615 127 6961
spec 6931 17 6962
imp 780 3047
= 1503 394
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 453 6969
imp 6970 89
imp 523 6971
imp 6972 89
imp 6964 6973
imp 6974 89
= 1629 6914
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6975 6982
imp 781 4992
= 1521 542
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 409 6989
imp 6990 89
imp 255 6991
imp 6992 89
imp 6984 6993
imp 6994 89
+ 549 268
= 1574 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 6995 7003
all 7004
spec 1711 127 3836
spec 7005 5 7006
spec 6983 1 7007
mp 3633 7008 3836
mp 6595 6963 7009
mp 6913 7010 3836
mp 1708 6905 7011
mp 3630 3836 3836
intro 7013
intro 7014
mp 3632 3836 7015
intro 7016
dne 7017
spec 4811 5 4812
mp 4801 7019 4815
mp 6898 7020 3836
mp 255 7018 7021
mp 409 3836 3836
intro 7023
intro 7024
mp 3628 7022 7025
intro 7026
dne 7027
mp 409 7012 7028
mp 6898 7029 3836
intro 7030
gen 7031
intro 7032
intro 7033
gen 7034
gen 7035
gen 7036
mp 3640 6894 7037
intro 7038
+ 142 163
= 7040 1575
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
+ 0 1620
= 1629 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 1154
spec 1584 5 3836
spec 7056 17 7057
+ 394 761
= 7059 1621
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
+ 17 1586
= 7067 1589
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 1605 7074
all 7075
spec 1640 5 3836
spec 7076 1 7077
spec 1638 17 7078
+ 394 1620
= 1629 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 1514 7087
spec 6532 5 6533
spec 7088 1 7089
mp 1532 7090 3836
mp 1708 7079 7091
subst 7066 1 0 3836 7092
mp 7047 7058 7093
intro 7094
mp 3604 3836 7095
= 1503 0
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 453 7101
imp 7102 89
imp 523 7103
imp 7104 89
imp 799 7105
imp 7106 89
imp 7107 89
all 7108
imp 3600 89
all 7110
imp 7111 89
spec 1536 0 3836
spec 7112 5 7113
+ 1620 5
= 7115 0
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 786 7120
imp 7121 89
imp 389 7122
imp 7123 89
imp 3855 7124
imp 7125 89
imp 7126 206
spec 3602 17 3836
spec 7127 1 7128
mp 7107 7129 3836
= 7059 7048
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 119
imp 119 7137
imp 7139 89
imp 7138 7140
= 17 142
imp 1713 7142
= 695 142
imp 7144 89
all 7145
imp 7146 89
+ 1620 127
= 7148 394
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
imp 389 7155
imp 7156 89
imp 7143 7157
imp 7158 89
+ 542 1586
+ 0 1588
= 7160 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 768
imp 768 7168
imp 7170 89
imp 7169 7171
imp 7172 89
imp 7126 7173
imp 7159 7174
= 5 394
imp 2675 7176
= 3524 542
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 541 7182
imp 7183 89
imp 3523 7184
imp 7185 89
imp 7177 7186
imp 7187 89
= 3537 0
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 760 7193
imp 7194 89
imp 3523 7195
imp 7196 89
imp 3929 7197
imp 7198 89
+ 549 3549
+ 0 2719
= 7200 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 119
imp 119 7208
imp 7210 89
imp 7209 7211
imp 7212 89
imp 7199 7213
imp 7188 7214
all 7215
= 5 542
imp 4321 7217
+ 2719 17
= 7219 549
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 713 7224
imp 7225 89
imp 4326 7226
imp 7227 89
imp 7218 7228
imp 7229 89
imp 4321 1399
+ 2719 5
= 7232 127
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 3933 7237
imp 7238 89
imp 4326 7239
imp 7240 89
imp 7231 7241
imp 7242 89
+ 720 4649
+ 142 6053
= 7244 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 119
imp 119 7252
imp 7254 89
imp 7253 7255
imp 7256 89
imp 7243 7257
imp 7230 7258
all 7259
all 7260
= 542 0
imp 7262 3518
= 246 549
imp 7264 89
all 7265
imp 7266 89
+ 6053 17
= 7268 142
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 2199 7273
imp 7274 89
imp 7267 7275
imp 7276 89
imp 7263 7277
imp 7278 89
imp 7262 1399
+ 6053 5
= 7281 127
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 4330 7286
imp 7287 89
imp 7267 7288
imp 7289 89
imp 7280 7290
imp 7291 89
+ 394 4676
* 720 1
+ 142 7294
= 7293 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 119
imp 119 7302
imp 7304 89
imp 7303 7305
imp 7306 89
imp 7292 7307
imp 7279 7308
all 7309
all 7310
all 7311
spec 3569 17 3836
spec 7312 127 7313
spec 7261 0 7314
spec 7216 5 7315
spec 7175 1 7316
mp 3583 7317 3836
mp 7107 7318 3836
mp 7138 3836 3836
intro 7320
intro 7321
mp 7141 7319 7322
intro 7323
dne 7324
= 7067 7161
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 2602 7332
spec 1653 17 3836
spec 7333 127 7334
mp 1773 7335 3836
mp 7137 7325 7336
subst 768 1 0 7130 7337
mp 781 3836 7338
intro 7339
gen 7340
mp 7109 7114 7341
intro 7342
dne 7343
intro 7344
mp 3605 7096 7345
intro 7346
intro 7347
gen 7348
gen 7349
gen 7350
mp 3612 7039 7351
intro 7352
imp 781 2638
+ 70 0
= 7355 0
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 255 7360
imp 7361 89
imp 255 7362
imp 7363 89
imp 7354 7364
imp 7365 89
= 3572 0
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 2029 7371
imp 7372 89
imp 523 7373
imp 7374 89
imp 782 7375
imp 7376 89
imp 7107 119
imp 7377 7378
= 1716 0
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 1097 7384
imp 7385 89
imp 389 7386
imp 7387 89
imp 2992 7388
imp 7389 89
imp 7126 119
imp 7390 7391
all 7392
all 7379
all 7394
spec 3588 0 3836
spec 7395 5 7396
spec 7393 1 7397
spec 7379 0 7398
mp 3600 7399 3836
intro 4437
mp 7354 3836 7401
mp 255 3836 3836
* 5 0
+ 7404 0
= 7405 0
spec 7357 0 3836
* 17 0
+ 7408 0
= 7409 1
+ 0 0
add0 0
law 7412
= 7409 4452
mul0 5
law 7415
refl 7405
law 7417
subst 7414 7404 0 7416 7418
subst 7410 7411 0 7413 7419
mp 7406 7407 7420
intro 7421
mp 7359 7403 7422
intro 7423
intro 7424
mp 7363 7402 7425
intro 7426
mp 7366 7400 7427
intro 7428
gen 7429
gen 7430
mp 3603 7353 7431
intro 7432
imp 7147 3574
imp 7434 89
= 1716 394
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 1097 7440
imp 7441 89
imp 750 7437
imp 7443 89
imp 4593 89
imp 119 7445
= 592 394
imp 7447 89
all 7448
imp 7449 89
+ 761 127
= 7451 394
imp 7452 89
imp 7450 7453
imp 7454 89
= 4892 542
imp 7456 89
all 7457
imp 7458 89
+ 3030 142
= 7460 542
imp 7461 89
imp 7459 7462
imp 7463 89
= 3934 542
imp 7465 89
imp 3933 7466
imp 7467 89
imp 3909 89
imp 37 7469
imp 7470 89
imp 7468 7471
imp 7464 7472
= 4944 549
imp 7474 89
all 7475
imp 7476 89
* 542 127
+ 7478 394
= 7479 549
imp 7480 89
imp 7477 7481
imp 7482 89
imp 4861 89
imp 767 7484
imp 7485 89
imp 4626 7486
imp 7483 7487
all 7488
* 549 142
+ 7490 17
= 7491 720
imp 7492 89
imp 4638 7493
imp 7494 89
imp 5553 769
imp 7496 89
imp 4654 7497
imp 7495 7498
all 7499
all 7500
spec 4686 5 4702
spec 7501 127 7502
spec 7489 1 7503
spec 7473 17 7504
mp 7455 7505 3836
mp 7444 7506 3836
mp 7446 7507 4711
intro 7508
dne 7509
intro 7510
mp 7436 4817 3836
intro 7512
mp 7444 7511 7513
mp 4593 3836 7514
intro 7515
gen 7516
mp 7438 3836 7517
intro 7518
dne 7519
intro 7520
mp 7439 3836 3836
intro 7522
intro 7523
mp 7441 3836 7524
intro 7525
dne 7526
mp 7439 7521 7527
intro 7528
mp 1097 3836 3836
intro 7530
intro 7531
mp 7441 3836 7532
intro 7533
dne 7534
mp 1097 7529 7535
intro 7536
imp 1713 5496
imp 389 7442
imp 7539 89
imp 7538 7540
mp 7539 3836 3836
intro 7542
intro 7543
mp 7541 3836 7544
intro 7545
dne 7546
mp 389 7547 4441
mp 7442 7537 7548
intro 7549
mp 7147 3836 3836
mp 3573 7551 3836
intro 7552
mp 7435 7550 7553
mp 37 3836 7554
intro 7555
gen 7556
mp 3575 3836 7557
intro 7558
dne 7559
intro 7560
mp 3576 3836 3836
intro 7562
intro 7563
mp 3578 3836 7564
intro 7565
dne 7566
mp 3576 7561 7567
intro 7568
mp 2029 3836 3836
intro 7570
intro 7571
mp 3578 3836 7572
intro 7573
dne 7574
mp 2029 7569 7575
intro 7576
mp 3580 3836 3836
intro 7578
intro 7579
mp 3582 3836 7580
intro 7581
dne 7582
mp 523 7583 4574
mp 3579 7577 7584
mp 119 3836 7585
intro 7586
mp 1502 3836 3836
intro 7588
intro 7589
mp 1513 3836 7590
intro 7591
dne 7592
mp 780 7593 3836
subst 1205 1 127 7594 3877
mp 3571 3836 3836
intro 7596
intro 7597
mp 3582 3836 7598
intro 7599
dne 7600
mp 780 7601 3836
subst 768 127 1 7595 7602
mp 119 3836 7603
intro 7604
mp 1760 7587 7605
intro 7606
dne 7607
intro 7608
intro 7609
gen 7610
gen 7611
gen 7612
gen 7613
mp 3589 7433 7614
intro 7615
+ 142 4649
+ 17 6053
= 7617 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 3933 768
imp 895 7626
imp 7625 7627
+ 127 4676
+ 17 7294
= 7629 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 4330 119
imp 2199 7638
imp 7637 7639
all 7640
spec 3489 142 3836
spec 7641 5 7642
spec 7628 1 7643
= 3550 6941
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
+ 394 2719
= 6940 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
+ 542 6053
= 7617 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
= 6285 7618
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 7625
imp 7667 7675
+ 127 7294
= 7293 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
= 7293 7630
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7637 7691
imp 7684 7692
all 7693
* 896 5
+ 142 7695
* 896 1
+ 127 7697
= 7696 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
+ 127 7695
+ 17 7697
= 7706 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
= 7696 7707
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7714 7721
imp 7705 7722
all 7723
all 7724
spec 1617 142 3836
spec 7725 5 7726
spec 7694 127 7727
spec 7676 1 7728
imp 4321 3047
= 7232 394
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 3933 7735
imp 7736 89
imp 4326 7737
imp 7738 89
imp 7730 7739
imp 7740 89
+ 17 4649
= 7742 7660
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7741 7749
spec 7005 142 7006
spec 7750 5 7751
mp 3535 7752 3836
mp 7659 7729 7753
+ 394 4649
= 7755 7618
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 7674
imp 6293 7763
+ 549 4676
= 7765 7677
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 7765 7630
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7637 7779
imp 7772 7780
all 7781
spec 7725 127 7726
spec 7782 17 7783
spec 7764 1 7784
mp 3558 7785 3836
+ 17 3549
= 7787 3551
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
+ 127 4649
= 7795 7618
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
+ 127 6053
= 7742 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7802 7810
+ 17 4676
= 7812 7677
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7637 7819
all 7820
spec 1640 142 3836
spec 7821 1 7822
spec 7811 17 7823
imp 4321 1501
= 7232 142
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 3933 7830
imp 7831 89
imp 4326 7832
imp 7833 89
imp 7825 7834
imp 7835 89
= 7742 6286
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7836 7843
spec 6532 142 6533
spec 7844 1 7845
mp 3548 7846 3836
mp 7794 7824 7847
mp 6955 7786 7848
mp 7651 7754 7849
mp 6948 7644 7850
mp 3532 3836 3836
intro 7852
intro 7853
mp 3534 3836 7854
intro 7855
dne 7856
= 0 142
imp 7858 89
= 2 394
imp 7860 89
all 7861
imp 7862 89
spec 4431 142 4432
spec 112 142 3836
mp 7863 7864 7865
subst 206 0 142 3836 4437
mp 2675 3836 7867
intro 7868
mp 7859 7866 7869
mp 3523 7857 7870
mp 541 3836 3836
intro 7872
intro 7873
mp 3530 7871 7874
intro 7875
dne 7876
mp 541 7851 7877
mp 3545 3836 3836
intro 7879
intro 7880
mp 3547 3836 7881
intro 7882
dne 7883
mp 3523 7884 7870
mp 3543 7885 4726
intro 7886
dne 7887
mp 760 7878 7888
mp 119 3836 7889
intro 7890
mp 3536 3836 3836
intro 7892
intro 7893
mp 3547 3836 7894
intro 7895
dne 7896
mp 2675 7897 3836
subst 1205 1 17 7898 3877
+ 394 3501
+ 142 48
= 7900 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 4593
imp 4593 7908
imp 7910 89
imp 7909 7911
+ 542 3501
= 7913 3503
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 3909
imp 3909 7920
imp 7922 89
imp 7921 7923
imp 7924 89
spec 3516 127 3836
spec 7925 17 7926
mp 7909 3836 3836
intro 7928
intro 7929
mp 7912 7927 7930
intro 7931
dne 7932
+ 542 69
+ 394 70
= 7934 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
subst 7942 142 0 3836 3836
mp 7908 7933 7943
subst 3909 17 1 7899 7944
mp 3519 3836 3836
intro 7946
intro 7947
mp 3534 3836 7948
intro 7949
dne 7950
mp 2675 7951 3836
subst 768 127 1 7945 7952
mp 119 3836 7953
intro 7954
mp 2718 7891 7955
intro 7956
dne 7957
intro 7958
mp 3559 3836 7959
= 6940 3551
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
= 3550 6932
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
= 6285 7245
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7625 7674
imp 7981 7982
spec 7782 5 7783
spec 7983 17 7984
= 7742 7245
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7625 7992
spec 7821 5 7822
spec 7993 127 7994
mp 7659 7995 7753
mp 7974 7985 7996
refl 5
law 7998
subst 1399 5 1 3836 7999
subst 7843 1 5 8000 7847
mp 7967 7997 8001
intro 8002
mp 3560 7960 8003
intro 8004
intro 8005
intro 8006
gen 8007
gen 8008
gen 8009
gen 8010
gen 8011
mp 3570 7616 8012
intro 8013
+ 142 4470
= 8015 1
= 3502 1
+ 17 0
add0 17
law 8019
= 3502 128
refl 3503
law 8022
subst 8021 48 0 4482 8023
subst 8017 8018 17 8020 8024
subst 8016 3503 17 8025 3836
= 1 8015
+ 127 0
add0 127
law 8029
= 8015 143
refl 3502
law 8032
subst 8031 3501 0 4484 8033
subst 8016 8028 127 8030 8034
subst 8027 3502 127 8035 8033
subst 3909 3502 17 8026 8036
mp 4593 3836 8037
intro 8038
gen 8039
mp 3506 3836 8040
intro 8041
dne 8042
mp 37 3836 8043
intro 8044
gen 8045
mp 3509 3836 8046
intro 8047
dne 8048
intro 8049
mp 3511 3836 8050
+ 142 3501
= 8052 3503
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
+ 17 3501
= 8060 3503
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
spec 3499 0 3836
spec 8067 5 8068
subst 8059 5 1 3836 8069
intro 8070
mp 3512 8051 8071
intro 8072
gen 8073
gen 8074
mp 3517 8014 8075
intro 8076
+ 5 7408
+ 5 70
= 8078 8079
imp 8080 89
all 8081
imp 8082 89
spec 3496 0 3836
+ 1 7404
= 8085 8085
spec 8081 0 3836
refl 8085
law 8088
mp 8086 8087 8089
intro 8090
mp 8083 8084 8091
intro 8092
gen 8093
gen 8094
mp 3500 8077 8095
intro 8096
imp 294 768
imp 136 8098
spec 229 5 3836
spec 8099 1 8100
+ 5 142
= 695 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 136
imp 1612 8107
+ 5 394
= 184 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 123
imp 6948 8114
all 8115
spec 3483 17 3836
spec 8116 5 8117
spec 8108 1 8118
mp 1628 8119 3836
= 128 3475
imp 8121 89
all 8122
imp 8123 89
imp 665 5026
imp 7147 8125
= 592 17
imp 8127 89
all 8128
imp 8129 89
imp 123 4809
imp 8130 8131
all 8132
spec 140 6 3836
spec 8133 17 8134
spec 8126 42 8135
mp 2029 8136 3836
spec 8122 1 3836
= 128 6163
spec 15 17 3836
spec 8139 1 8140
mp 5531 8138 8141
intro 8142
mp 8124 8137 8143
mp 3479 8120 8144
mp 123 8101 8145
= 7 3430
imp 8147 89
all 8148
imp 8149 89
= 184 8102
imp 8151 89
all 8152
imp 8153 89
imp 8154 123
imp 1605 8155
spec 8116 1 8117
spec 8156 5 8157
+ 142 1588
= 7067 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 1612 8166
= 7787 6932
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 6948 8174
all 8175
spec 1640 17 3836
spec 8176 5 8177
spec 8167 1 8178
mp 1628 8179 3836
mp 1637 8158 8180
= 128 3430
imp 8182 89
all 8183
imp 8184 89
imp 665 201
imp 1097 8186
+ 5 17
imp 123 5026
imp 6898 8189
all 8190
spec 140 208 3836
spec 8191 17 8192
spec 8187 8188 8193
mp 453 8194 3836
= 18 8188
spec 8183 5 3836
spec 8139 5 8140
mp 8196 8197 8198
intro 8199
mp 8185 8195 8200
mp 8150 8181 8201
mp 219 8146 8202
intro 8203
intro 8204
intro 8205
gen 8206
gen 8207
gen 8208
mp 3490 8097 8209
intro 8210
= 184 17
imp 8212 89
all 8213
imp 8214 89
spec 196 5 3836
+ 3475 1
= 8217 17
imp 8218 89
all 8219
imp 8220 89
= 695 3428
imp 8222 89
all 8223
imp 8224 89
+ 3428 1
= 8226 5
imp 8227 89
all 8228
imp 8229 89
imp 8230 5026
imp 8225 8231
spec 8133 42 8134
spec 8232 5 8233
mp 3479 8234 3836
imp 201 8230
imp 1605 8236
+ 17 394
+ 8238 1
= 8239 5
imp 8240 89
all 8241
imp 8242 89
imp 201 8243
imp 6948 8244
all 8245
spec 3473 17 3836
spec 8246 1 8247
spec 8237 5 8248
mp 1637 8249 8180
imp 302 453
spec 589 5 3836
spec 8251 1 8252
mp 215 8253 3836
mp 409 8250 8254
mp 8221 8235 8255
mp 8215 8216 8256
intro 8257
dne 8258
intro 8259
intro 8260
gen 8261
gen 8262
gen 8263
mp 3484 8211 8264
intro 8265
= 25 183
imp 8267 89
all 8268
imp 8269 89
= 128 313
imp 8271 89
all 8272
imp 8273 89
imp 5026 136
imp 8274 8275
imp 123 665
imp 2503 8277
all 8278
spec 140 5 3836
spec 8279 6 8280
spec 8276 1 8281
spec 117 5 3836
mp 8270 8282 8283
mp 201 8284 3836
= 6110 17
imp 8286 89
all 8287
imp 8288 89
= 174 17
imp 8290 89
all 8291
imp 8292 89
= 6110 150
imp 8294 89
all 8295
imp 8296 89
+ 142 394
+ 8298 1
= 8299 148
imp 8300 89
all 8301
imp 8302 89
= 149 5
imp 8304 89
all 8305
imp 8306 89
= 8299 5
imp 8308 89
all 8309
imp 8310 89
imp 8307 8311
imp 8303 8312
+ 394 542
+ 8314 1
= 8315 17
imp 8316 89
all 8317
imp 8318 89
= 8315 5
imp 8320 89
all 8321
imp 8322 89
imp 123 8323
imp 8319 8324
all 8325
spec 140 3430 3836
spec 8326 25 8327
spec 8313 5 8328
= 128 127
imp 8330 89
all 8331
imp 8332 89
= 143 142
imp 8334 89
all 8335
imp 8336 89
= 2518 5
imp 8338 89
all 8339
imp 8340 89
= 8299 6113
imp 8342 89
all 8343
imp 8344 89
imp 8341 8345
imp 8337 8346
= 2518 394
imp 8348 89
all 8349
imp 8350 89
+ 5799 1
= 8352 505
imp 8353 89
all 8354
imp 8355 89
imp 123 8356
imp 8351 8357
all 8358
= 2669 127
imp 8360 89
all 8361
imp 8362 89
+ 542 17
+ 8364 1
= 8365 150
imp 8366 89
all 8367
imp 8368 89
imp 123 8369
imp 8363 8370
all 8371
all 8372
spec 159 17 3836
spec 8373 17 8374
spec 8359 127 8375
spec 8347 1 8376
spec 107 17 3836
mp 8333 8377 8378
imp 207 8341
imp 2461 8380
spec 1347 127 3836
spec 8381 1 8382
+ 148 1588
= 1587 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 2602
imp 2602 8391
imp 8393 89
imp 8392 8394
+ 5799 2719
= 3550 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 2461
imp 2461 8403
imp 8405 89
imp 8404 8406
imp 8407 89
+ 3387 6053
= 7795 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 2762
imp 2762 8416
imp 8418 89
imp 8417 8419
imp 8420 89
all 8421
spec 3463 127 3836
spec 8422 17 8423
spec 8408 1 8424
mp 8392 3836 3836
intro 8426
intro 8427
mp 8395 8425 8428
intro 8429
dne 8430
= 1 150
refl 25
law 8433
subst 8432 25 5 3836 8434
subst 7651 5 25 8435 3836
mp 8391 8431 8436
mp 2602 8383 8437
mp 207 8438 3836
mp 665 8379 8439
mp 8297 8329 8440
= 150 1
imp 8442 8307
spec 125 25 3836
spec 8443 5 8444
mp 120 8445 3836
mp 8293 8441 8446
intro 8447
imp 4809 4629
spec 204 17 3836
spec 8449 5 8450
mp 6898 8451 3836
= 8028 1
= 8028 128
refl 8018
law 8455
subst 8454 0 1 5446 8456
subst 8453 25 5 3836 8457
= 1 8028
subst 8459 8018 17 8020 8456
subst 4628 8018 5 8458 8460
mp 37 8452 8461
intro 8462
mp 207 8448 8463
mp 8289 3836 8464
intro 8465
gen 8466
mp 122 8285 8467
intro 8468
dne 8469
intro 8470
intro 8471
gen 8472
gen 8473
gen 8474
mp 3474 8266 8475
intro 8476
imp 7332 2602
spec 1584 17 3836
spec 8478 1 8479
+ 3387 761
+ 8028 1620
= 8481 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
+ 3430 1586
+ 8018 1588
= 8490 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
= 1597 7161
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8498 8505
+ 3428 3549
+ 3430 2719
= 8507 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 6939
all 8516
+ 3428 4649
+ 3430 6053
= 8518 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
= 7617 7803
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8526 8533
all 8534
all 8535
spec 3442 17 3836
spec 8536 1 8537
spec 8517 0 8538
spec 8506 5 8539
+ 5840 1586
= 8541 1598
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
+ 5 0
= 1 8018
add0 5
law 8551
refl 8549
law 8553
subst 8550 8549 5 8552 8554
refl 8
law 8556
spec 8167 8 8178
mp 3456 8558 3836
subst 8166 8 8 8557 8559
subst 8548 5 8549 8555 8560
mp 8489 8540 8561
mp 7055 8480 8562
intro 8563
mp 3457 3836 8564
= 8481 1630
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
+ 5840 1588
= 7067 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8548 8580
spec 8176 8 8177
spec 8581 5 8582
+ 142 0
+ 8584 1588
= 7067 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8505 8498
imp 6939 8515
all 8594
imp 8533 8526
all 8596
all 8597
spec 3447 17 3836
spec 8598 1 8599
spec 8595 0 8600
spec 8593 5 8601
spec 7333 1 7334
mp 1154 8603 3836
mp 7055 8602 8604
subst 8592 8 8 8557 8605
subst 8548 8549 5 8552 8606
mp 8572 8583 8607
intro 8608
mp 3458 8565 8609
intro 8610
gen 8611
gen 8612
gen 8613
mp 3464 8477 8614
intro 8615
+ 6225 3549
+ 6083 2719
= 8617 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
+ 142 542
+ 8626 4649
+ 8298 6053
= 8627 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
= 6248 8618
imp 8636 89
all 8637
imp 8638 89
spec 8633 5 3836
spec 8637 1 3836
= 6248 1
= 1 6122
= 6122 1
subst 8644 6082 6078 6121 6130
subst 8643 3431 6078 8645 6129
subst 6322 6078 3431 8646 6327
subst 6333 1587 1589 3836 6335
subst 6319 6301 3431 8647 8648
= 1 6318
subst 8650 6300 6181 6337 6335
subst 8642 6224 6181 6247 6252
subst 8642 6181 6300 8651 8652
subst 8642 6300 3431 8649 8653
mp 3432 8641 8654
intro 8655
mp 8639 8640 8656
intro 8657
mp 8635 3836 8658
intro 8659
gen 8660
mp 1592 3836 8661
intro 8662
dne 8663
mp 8625 3836 8664
intro 8665
gen 8666
mp 1595 3836 8667
intro 8668
dne 8669
intro 8670
gen 8671
gen 8672
gen 8673
gen 8674
mp 3448 8616 8675
intro 8676
subst 8644 6078 6301 6328 8645
subst 8642 3431 6301 8678 3836
= 1 6248
subst 8680 3429 6181 8652 6251
subst 6319 6181 3429 8681 6337
subst 6319 3429 6301 8679 8682
mp 6302 6317 8683
mp 1590 6299 8684
intro 8685
mp 6297 6298 8686
intro 8687
mp 6293 3836 8688
intro 8689
gen 8690
mp 3434 3836 8691
intro 8692
dne 8693
mp 3558 3836 8694
intro 8695
gen 8696
mp 3437 3836 8697
intro 8698
dne 8699
intro 8700
gen 8701
gen 8702
gen 8703
gen 8704
mp 3443 8677 8705
intro 8706
spec 1183 1 3836
= 1174 1
subst 1399 5 3417 3836 7999
* 6736 1
* 6736 5
= 8712 1
+ 55 55
+ 1952 1952
= 8715 1
+ 1 55
+ 5 1952
= 8718 8
spec 56 1 3836
refl 8717
law 8721
subst 8719 55 1 8720 8722
+ 1 1952
= 8715 8724
refl 8714
law 8726
subst 8725 55 1 8720 8727
subst 8716 8717 3417 8723 8728
= 8711 8714
+ 51 5
* 8731 1
+ 55 59
= 8732 8733
all 8734
spec 80 51 3836
spec 8735 51 8736
spec 8730 1 8737
subst 8713 8714 3417 8729 8738
= 1174 64
refl 1111
law 8741
subst 8740 845 6736 6749 8742
subst 8709 8711 3417 8739 8743
subst 8709 3417 5 8710 8744
mp 1112 8708 8745
intro 8746
mp 1185 3836 8747
intro 8748
gen 8749
mp 3420 3836 8750
intro 8751
dne 8752
intro 8753
mp 3422 3836 8754
spec 3673 1 3836
= 1 1174
subst 8757 1111 5 3836 8742
subst 768 1111 3417 8744 8758
mp 3418 8756 8759
intro 8760
mp 3675 3836 8761
intro 8762
gen 8763
mp 1114 3836 8764
intro 8765
dne 8766
intro 8767
mp 3423 8755 8768
intro 8769
gen 8770
mp 3427 8707 8771
intro 8772
imp 3761 89
all 8774
imp 8775 89
spec 229 1 3836
spec 228 51 8777
spec 282 1 3836
spec 281 51 8779
mp 3409 3836 3836
intro 8781
intro 8782
mp 3411 3836 8783
intro 8784
dne 8785
spec 250 51 3836
mp 3400 8786 8787
mp 1139 3836 3836
intro 8789
intro 8790
mp 3407 8788 8791
intro 8792
dne 8793
mp 1139 8780 8794
mp 8776 8778 8795
spec 4431 1 4432
mp 112 8797 4527
subst 206 0 1 3836 4437
mp 206 3836 8799
intro 8800
mp 4429 8798 8801
mp 259 8796 8802
intro 8803
intro 8804
gen 8805
gen 8806
mp 3416 8773 8807
intro 8808
= 5840 1
= 3430 25
refl 8188
law 8812
subst 8811 17 1 3836 8813
= 5840 6163
refl 3387
law 8816
subst 8815 127 5 3836 8817
subst 8810 8188 8 8814 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
gen 8824
mp 3394 8809 8825
intro 8826
mp 746 3836 3836
mp 1013 3836 3836
mp 1110 3836 3836
mp 1131 3836 3836
mp 1150 3836 3836
mp 1200 3836 3836
mp 1442 3836 3836
mp 1463 3836 3836
mp 1945 3836 3836
mp 1951 3836 3836
mp 3189 8837 3836
intro 8838
mp 3359 8836 8839
intro 8840
mp 3362 8835 8841
intro 8842
mp 3365 8834 8843
intro 8844
mp 3368 8833 8845
intro 8846
mp 3371 8832 8847
intro 8848
mp 3374 8831 8849
intro 8850
mp 3377 8830 8851
intro 8852
mp 3380 8829 8853
intro 8854
mp 3383 8828 8855
intro 8856
mp 3386 8827 8857
intro 8858
= 127 208
imp 8860 89
all 8861
spec 213 17 3836
mp 523 4511 3836
mp 4508 8864 4538
intro 8865
mp 1760 8863 8866
= 3898 235
imp 8868 4593
* 142 208
= 8870 236
imp 8871 5553
all 8872
spec 244 17 3836
spec 8873 5 8874
spec 8869 1 8875
= 268 70
= 4070 1
= 751 1
subst 8879 163 4081 4098 3836
= 1 751
refl 378
law 8882
subst 8881 378 929 4183 8883
subst 8878 378 4081 8880 8884
subst 8877 127 208 3836 8885
mp 237 8876 8886
mp 37 3836 8887
intro 8888
gen 8889
mp 8862 8867 8890
intro 8891
dne 8892
intro 8893
intro 8894
gen 8895
gen 8896
gen 8897
mp 1951 8859 8898
intro 8899
* 6 549
s 8901
= 4892 8902
imp 8903 89
all 8904
imp 8905 89
* 1 8902
+ 8907 394
= 720 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8906 8913
imp 8914 89
imp 8915 89
imp 453 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 2602 8921
imp 2021 8922
all 8923
imp 393 8924
all 8925
* 591 549
s 8927
= 7 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 5
= 720 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
* 6 542
s 8942
= 592 8943
imp 8944 89
all 8945
imp 8946 89
* 1 8943
+ 8948 142
= 549 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8947 8954
imp 8955 89
imp 8956 89
imp 760 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 1154 8962
imp 8941 8963
spec 8925 17 3836
mp 8333 8965 8378
spec 8964 1 8966
mp 1068 8967 3836
mp 944 8968 3836
intro 8969
* 1974 720
s 8971
= 7 8972
imp 8973 89
all 8974
imp 8975 89
* 1 8972
+ 8977 5
= 896 8978
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 8976 8983
imp 8984 89
imp 317 8916
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 2602 8990
imp 8985 8991
all 8992
imp 786 8993
imp 8925 8994
all 8995
* 51 549
s 8997
= 7 8998
imp 8999 89
all 9000
imp 9001 89
* 1 8998
+ 9003 5
= 720 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9002 9009
imp 9010 89
= 7 0
imp 9012 89
all 9013
imp 9014 89
imp 9015 8957
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 1154 9020
imp 9011 9021
all 9022
imp 4567 9023
ind 8925
= 268 51
imp 9026 89
all 9027
imp 9028 89
spec 1475 17 3836
mp 1867 9030 3836
= 846 8998
imp 9032 89
all 9033
imp 9034 89
+ 9003 51
= 720 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
* 51 720
s 9044
= 184 9045
imp 9046 89
all 9047
imp 9048 89
* 1 9045
+ 9050 17
= 896 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9049 9056
imp 9057 89
= 7 9045
imp 9059 89
all 9060
imp 9061 89
+ 9050 5
= 896 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 9062 9068
imp 9069 89
imp 9070 119
imp 9058 9071
* 51 896
s 9073
= 184 9074
imp 9075 89
all 9076
imp 9077 89
* 1 9074
+ 9079 17
= 903 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9078 9085
imp 9086 89
= 7 9074
imp 9088 89
all 9089
imp 9090 89
+ 9079 5
= 903 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9091 9097
imp 9098 89
imp 9099 119
imp 9087 9100
all 9101
* 313 903
s 9103
= 184 9104
imp 9105 89
all 9106
imp 9107 89
* 1 9104
+ 9109 17
= 949 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9108 9115
imp 9116 89
= 7 9104
imp 9118 89
all 9119
imp 9120 89
+ 9109 5
= 949 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9121 9127
imp 9128 89
imp 9129 119
imp 9117 9130
all 9131
all 9132
= 956 492
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 490 9138
imp 9139 89
= 956 647
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 646 9145
imp 9146 89
imp 9147 119
imp 9140 9148
all 9149
all 9150
all 9151
spec 660 549 3836
spec 9152 542 9153
spec 9133 0 9154
spec 9102 1 9155
spec 9072 51 9156
mp 9011 9157 3836
mp 9043 9158 3836
subst 2602 1 51 9159 3836
mp 9029 9031 9160
intro 9161
dne 9162
intro 9163
intro 9164
gen 9165
intro 9166
mp 9024 9025 9167
= 7 898
imp 9169 89
all 9170
imp 9171 89
+ 904 5
= 903 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9172 9178
imp 9179 89
imp 9180 89
all 9181
* 183 903
s 9183
= 7 9184
imp 9185 89
all 9186
imp 9187 89
* 1 9184
+ 9189 5
= 949 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 9188 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
= 956 348
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 337 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
all 9210
spec 365 720 3836
spec 9211 549 9212
spec 9200 5 9213
= 7 591
imp 9215 89
all 9216
imp 9217 89
* 6 720
s 9219
= 4944 9220
imp 9221 89
all 9222
imp 9223 89
* 1 9220
+ 9225 542
= 896 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9224 9231
imp 9232 89
imp 9233 89
imp 9218 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
* 591 720
s 9240
= 7 9241
imp 9242 89
all 9243
imp 9244 89
* 1 9241
+ 9246 5
= 896 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9245 9252
imp 9253 89
imp 9254 89
all 9255
* 183 896
s 9257
= 7 9258
imp 9259 89
all 9260
imp 9261 89
* 1 9258
+ 9263 5
= 903 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
= 949 348
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
imp 337 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
all 9284
spec 365 549 3836
spec 9285 542 9286
spec 9274 17 9287
= 7 593
imp 9289 89
all 9290
imp 9291 89
* 6 896
s 9293
= 4957 9294
imp 9295 89
all 9296
imp 9297 89
* 1 9294
+ 9299 549
= 903 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9298 9305
imp 9306 89
imp 9307 89
imp 9292 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 760 9308
imp 9314 89
imp 9315 89
all 9316
= 2719 17
imp 9318 89
all 9319
imp 9320 89
* 591 903
s 9322
= 184 9323
imp 9324 89
all 9325
imp 9326 89
* 1 9323
+ 9328 17
= 949 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9327 9334
imp 9335 89
* 593 949
s 9337
= 7 9338
imp 9339 89
all 9340
imp 9341 89
* 1 9338
+ 9343 5
= 956 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9342 9349
imp 9350 89
= 6053 5
imp 9352 89
all 9353
imp 9354 89
* 6 903
s 9356
= 5359 9357
imp 9358 89
all 9359
imp 9360 89
* 1 9357
+ 9362 720
= 949 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9361 9368
imp 9369 89
imp 9370 89
imp 3933 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9355 9376
imp 9351 9377
= 143 549
imp 9379 89
all 9380
imp 9381 89
= 143 591
imp 9383 89
all 9384
imp 9385 89
= 2518 593
imp 9387 89
all 9388
imp 9389 89
imp 5054 8341
imp 9390 9391
= 2669 17
imp 9393 89
all 9394
imp 9395 89
imp 123 4856
imp 9396 9397
all 9398
spec 140 127 3836
spec 9399 313 9400
spec 9392 542 9401
spec 117 127 3836
mp 9386 9402 9403
mp 4617 9404 3836
mp 9382 3836 9405
spec 9378 5 9406
mp 9336 9407 3836
= 2719 1069
imp 9409 89
all 9410
imp 9411 89
imp 2763 9321
imp 9412 9413
imp 9413 9412
imp 9415 89
imp 9414 9416
= 846 549
imp 9418 89
all 9419
imp 9420 89
= 59 720
imp 9422 89
all 9423
imp 9424 89
= 1 549
imp 1204 9426
imp 9425 9427
all 9428
imp 9429 89
imp 9421 9430
imp 9431 89
= 6053 69
imp 9433 89
all 9434
imp 9435 89
= 6053 17
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9441 9355
imp 9436 9442
imp 9442 9436
imp 9444 89
imp 9443 9445
imp 9446 89
imp 9432 9447
= 846 720
imp 9449 89
all 9450
imp 9451 89
= 59 896
imp 9453 89
all 9454
imp 9455 89
= 1 720
imp 1204 9457
imp 9456 9458
all 9459
imp 9460 89
imp 9452 9461
imp 9462 89
= 7294 69
imp 9464 89
all 9465
imp 9466 89
= 7294 17
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
= 7294 5
imp 9473 89
all 9474
imp 9475 89
imp 9472 9476
imp 9467 9477
imp 9477 9467
imp 9479 89
imp 9478 9480
imp 9481 89
imp 9463 9482
all 9483
spec 1877 394 3836
spec 9484 1 9485
spec 9448 5 9486
mp 2975 9487 3836
mp 9414 3836 3836
intro 9489
intro 9490
mp 9417 9488 9491
intro 9492
dne 9493
= 1 1069
* 2089 903
s 9496
= 695 9497
imp 9498 89
all 9499
imp 9500 89
* 1 9497
+ 9502 127
= 949 9503
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9501 9508
imp 9509 89
= 1071 9497
imp 9511 89
all 9512
imp 9513 89
+ 9502 1069
= 949 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9514 9520
imp 9521 89
s 929
+ 9523 1
= 9524 951
imp 9525 89
all 9526
imp 9527 89
+ 957 929
= 956 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9528 9534
imp 9535 89
= 7 951
imp 9537 89
all 9538
imp 9539 89
+ 957 5
= 956 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9540 9546
imp 9547 89
= 1069 1
imp 9548 9549
imp 9536 9550
s 2078
* 9552 956
s 9553
= 184 9554
imp 9555 89
all 9556
imp 9557 89
v n13
* 1 9554
+ 9560 17
= 9559 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9558 9566
imp 9567 89
= 7 9554
imp 9569 89
all 9570
imp 9571 89
+ 9560 5
= 9559 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9572 9578
imp 9579 89
imp 9580 119
imp 9568 9581
all 9582
* 313 9559
s 9584
= 184 9585
imp 9586 89
all 9587
imp 9588 89
v n14
* 1 9585
+ 9591 17
= 9590 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 9589 9597
imp 9598 89
= 7 9585
imp 9600 89
all 9601
imp 9602 89
+ 9591 5
= 9590 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9603 9609
imp 9610 89
imp 9611 119
imp 9599 9612
all 9613
all 9614
v n15
= 9616 492
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 490 9621
imp 9622 89
= 9616 647
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 646 9628
imp 9629 89
imp 9630 119
imp 9623 9631
all 9632
all 9633
all 9634
spec 660 903 3836
spec 9635 896 9636
spec 9615 313 9637
spec 9583 64 9638
spec 9551 17 9639
= 4892 720
imp 9641 89
all 9642
imp 9643 89
= 695 9338
imp 9645 89
all 9646
imp 9647 89
+ 9343 127
= 956 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9648 9654
imp 9655 89
* 593 896
s 9657
= 7 9658
imp 9659 89
all 9660
imp 9661 89
* 1 9658
+ 9663 5
= 903 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9662 9669
imp 9670 89
s 4081
+ 9672 1
= 9673 951
imp 9674 89
all 9675
imp 9676 89
+ 957 4081
= 956 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
imp 9671 9685
imp 9656 9686
imp 9644 9687
= 4944 896
imp 9689 89
all 9690
imp 9691 89
* 2078 956
s 9693
= 184 9694
imp 9695 89
all 9696
imp 9697 89
* 1 9694
+ 9699 17
= 9559 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9698 9705
imp 9706 89
* 2078 903
s 9708
= 7 9709
imp 9710 89
all 9711
imp 9712 89
* 1 9709
+ 9714 5
= 949 9715
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 9713 9720
imp 9721 89
= 1071 9554
imp 9723 89
all 9724
imp 9725 89
+ 9560 1069
= 9559 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9726 9732
imp 9733 89
imp 9722 9734
imp 9707 9735
imp 9692 9736
all 9737
= 695 903
imp 9739 89
all 9740
imp 9741 89
* 313 949
s 9743
= 7 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 5
= 956 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
* 1072 9559
s 9758
= 1071 9759
imp 9760 89
all 9761
imp 9762 89
* 1 9759
+ 9764 1069
= 9590 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
imp 9757 9772
imp 9599 9773
imp 9742 9774
all 9775
all 9776
spec 9777 127 3836
spec 9738 5 9778
spec 9688 1 9779
mp 4617 9780 3836
mp 9336 9781 3836
mp 9254 9782 3836
mp 9522 9640 9783
mp 9510 9784 3836
refl 64
law 9786
subst 9495 64 17 9785 9787
subst 9355 17 64 9788 3836
mp 9412 9494 9789
mp 2763 9790 3836
mp 9321 9408 9791
= 7 2078
imp 9793 89
all 9794
imp 9795 89
imp 9796 9371
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
spec 9799 1 3836
imp 4856 201
imp 713 9803
spec 8191 142 8192
spec 9804 591 9805
mp 760 9806 3836
spec 117 142 3836
mp 9390 9807 9808
mp 9292 3836 9809
mp 9307 9810 3836
intro 9811
mp 9310 9802 9812
intro 9813
intro 9814
mp 9307 3836 3836
intro 9816
intro 9817
mp 9314 3836 9818
intro 9819
dne 9820
mp 9307 9815 9821
intro 9822
mp 9314 3836 4726
intro 9824
dne 9825
mp 760 9823 9826
intro 9827
mp 9315 9828 3836
mp 9801 3836 9829
intro 9830
gen 9831
mp 9317 9792 9832
intro 9833
dne 9834
mp 9313 3836 9835
intro 9836
= 592 591
imp 9838 89
all 9839
imp 9840 89
= 4944 9241
imp 9842 89
all 9843
imp 9844 89
+ 9246 542
= 896 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
imp 9853 89
imp 9841 9854
imp 9855 89
spec 9311 127 3836
spec 107 313 3836
mp 9841 3836 9858
imp 2762 4861
imp 4861 2762
imp 9861 89
imp 9860 9862
= 542 1
imp 9355 9864
imp 9864 9355
imp 9866 89
imp 9865 9867
imp 9868 89
imp 1211 9869
imp 9432 9870
spec 1885 394 3836
spec 9871 1 9872
mp 2975 9873 3836
imp 9671 1211
imp 9644 9875
imp 9197 1211
imp 2466 9877
all 9878
spec 9879 127 3836
spec 9876 1 9880
mp 4617 9881 3836
mp 9254 9882 3836
mp 1211 9874 9883
mp 9860 3836 3836
intro 9885
intro 9886
mp 9863 9884 9887
intro 9888
dne 9889
mp 2762 9890 3836
refl 394
law 9892
subst 2969 394 1 9891 9893
subst 9671 1 394 9894 3836
mp 9853 9859 9895
intro 9896
mp 9856 9857 9897
intro 9898
mp 9313 3836 9899
intro 9900
mp 2763 9837 9901
intro 9902
dne 9903
mp 9313 3836 9904
intro 9905
gen 9906
mp 9256 9288 9907
intro 9908
dne 9909
mp 9239 3836 9910
intro 9911
gen 9912
mp 9182 9214 9913
intro 9914
dne 9915
intro 9916
intro 9917
gen 9918
intro 9919
intro 9920
gen 9921
mp 8996 9168 9922
mp 8926 8970 9923
intro 9924
intro 9925
intro 9926
intro 9927
intro 9928
intro 9929
gen 9930
gen 9931
gen 9932
gen 9933
gen 9934
gen 9935
gen 9936
mp 1945 8900 9937
intro 9938
imp 276 1154
imp 1154 276
imp 9941 89
imp 9940 9942
imp 398 1203
imp 298 9944
all 9945
= 59 161
imp 9947 89
all 9948
imp 9949 89
imp 9950 298
imp 298 9950
imp 9952 89
imp 9951 9953
imp 9954 89
imp 9946 9955
all 9956
spec 1856 5 3836
spec 9957 1 9958
spec 1854 17 9959
mp 3050 3836 3836
intro 9961
intro 9962
mp 3052 3836 9963
intro 9964
dne 9965
spec 3049 1 9966
mp 527 9967 3836
mp 1204 9968 3836
subst 527 1 127 9969 3836
mp 1645 3836 9970
intro 9971
dne 9972
intro 9973
intro 9974
gen 9975
mp 3225 9960 9976
mp 9940 3836 3836
intro 9978
intro 9979
mp 9943 9977 9980
intro 9981
dne 9982
mp 276 9983 3836
intro 9984
intro 9985
mp 1870 3836 9986
= 1 69
= 70 2552
spec 66 5 3836
spec 9989 1 9990
refl 59
law 9992
subst 9988 59 64 9991 9993
= 1620 69
imp 9995 89
all 9996
imp 9997 89
imp 3854 9998
= 1588 69
imp 10000 89
all 10001
imp 10002 89
imp 2564 10003
all 10004
spec 279 17 3836
spec 10005 1 10006
spec 9999 5 10007
mp 1868 3836 3836
mp 1154 10008 10009
subst 2602 64 59 9994 10010
mp 276 3836 10011
intro 10012
= 1620 163
imp 10014 89
all 10015
imp 10016 89
imp 1645 10017
spec 10005 5 10006
spec 10018 1 10019
mp 272 10020 3836
mp 276 3836 10021
intro 10022
mp 1868 10013 10023
intro 10024
dne 10025
intro 10026
mp 1871 9987 10027
intro 10028
intro 10029
gen 10030
gen 10031
gen 10032
mp 1878 9939 10033
intro 10034
spec 1453 1 3836
mp 1450 3836 3836
intro 10037
intro 10038
mp 1452 10036 10039
intro 10040
dne 10041
mp 1120 3836 3836
spec 2789 1 3836
mp 1120 10044 3836
mp 409 10045 3836
imp 1154 944
imp 2786 10047
spec 1158 1 3836
spec 1157 5 10049
spec 10048 17 10050
mp 298 10051 3836
mp 2786 10052 3836
mp 446 10046 10053
intro 10054
intro 10055
intro 10056
gen 10057
mp 1445 10043 10058
intro 10059
mp 1448 10042 10060
intro 10061
mp 1417 3836 3836
intro 10063
intro 10064
mp 1456 3836 10065
intro 10066
dne 10067
mp 1417 10062 10068
intro 10069
mp 298 3836 3836
intro 10071
intro 10072
mp 1456 3836 10073
intro 10074
dne 10075
mp 298 10070 10076
intro 10077
mp 1457 3836 3836
intro 10079
intro 10080
mp 1459 3836 10081
intro 10082
dne 10083
mp 1457 10078 10084
intro 10085
intro 10043
intro 10087
mp 1459 3836 10088
intro 10089
dne 10090
mp 1120 10086 10091
intro 10092
mp 1460 10093 3836
intro 10094
gen 10095
gen 10096
mp 1463 10035 10097
intro 10098
mp 1210 3836 10088
intro 10100
dne 10101
mp 1120 3836 10102
spec 1225 1 3836
spec 1224 5 10104
mp 298 10105 3836
mp 1120 10106 3836
mp 409 10107 3836
mp 1405 10108 3836
intro 10109
intro 10110
intro 10111
gen 10112
mp 1445 10103 10113
intro 10114
intro 10115
mp 1449 3836 10116
spec 1359 1 3836
mp 1120 10118 3836
mp 1212 10119 3836
spec 1429 1 3836
mp 1120 10121 3836
mp 409 10122 3836
mp 298 10123 3836
intro 10124
mp 1350 3836 7025
intro 10126
dne 10127
mp 409 10125 10128
intro 10129
mp 1350 3836 10088
intro 10131
dne 10132
mp 1120 10130 10133
intro 10134
mp 1351 3836 3836
intro 10136
intro 10137
mp 1353 3836 10138
intro 10139
dne 10140
mp 1351 10135 10141
intro 10142
mp 1353 3836 10073
intro 10144
dne 10145
mp 298 10143 10146
intro 10147
mp 1354 10148 3836
mp 89 3836 10149
intro 10150
gen 10151
mp 1356 10120 10152
intro 10153
dne 10154
intro 10155
dne 10156
intro 10157
mp 1445 3836 3836
intro 10159
intro 10160
mp 1447 3836 10161
intro 10162
dne 10163
mp 1445 10158 10164
intro 10165
mp 1447 3836 10088
intro 10167
dne 10168
mp 1120 10166 10169
intro 10170
mp 1448 10171 3836
intro 10172
mp 1450 10117 10173
intro 10174
gen 10175
mp 1454 10099 10176
intro 10177
mp 1221 3836 3836
spec 92 5 3836
mp 1427 3836 10180
spec 1224 17 10104
mp 446 10182 3836
mp 1120 10183 3836
mp 453 10184 3836
= 695 1361
imp 10186 89
all 10187
imp 10188 89
= 592 369
imp 10190 89
all 10191
imp 10192 89
imp 409 2807
imp 1120 10194
all 10195
imp 10196 3053
imp 10193 10197
imp 1120 10198
imp 2598 10199
spec 1422 17 3836
spec 10200 5 10201
mp 1861 10202 3836
mp 1221 10203 3836
mp 10189 10204 3836
mp 2790 10205 3836
mp 1867 10185 10206
intro 10207
intro 10208
intro 10209
gen 10210
mp 1430 10181 10211
intro 10212
mp 1433 10179 10213
intro 10214
intro 10215
intro 10216
intro 10217
intro 10218
gen 10219
gen 10220
mp 1442 10178 10221
intro 10222
spec 367 1 3836
imp 1120 259
imp 3400 10225
spec 4520 845 4521
spec 10226 1 10227
spec 117 51 3836
mp 3400 10228 10229
mp 1120 10230 3836
mp 259 10224 10231
imp 219 2787
imp 1120 10233
all 10234
= 592 1243
imp 10236 89
all 10237
imp 10238 89
imp 219 2807
imp 1120 10240
all 10241
imp 10242 3053
imp 10239 10243
imp 2598 10244
spec 1409 17 3836
spec 10245 1 10246
mp 1861 10247 3836
subst 10193 5 208 3836 3836
mp 1374 10248 10249
imp 786 2807
imp 1120 10251
spec 10252 1 3836
mp 1120 10253 3836
subst 1501 17 6 3836 3917
spec 190 1 3836
spec 189 5 10256
mp 219 10257 3836
subst 201 6 17 10255 10258
mp 453 10254 10259
intro 10260
intro 10261
gen 10262
mp 10235 10250 10263
mp 1867 3836 10264
intro 10265
gen 10266
mp 211 10232 10267
intro 10268
dne 10269
intro 10270
intro 10271
intro 10272
intro 10273
gen 10274
gen 10275
mp 1423 10223 10276
intro 10277
imp 1169 89
= 1 1175
imp 10280 89
imp 944 1115
imp 1185 10282
all 10283
spec 1158 845 3836
spec 10284 1 10285
spec 10283 17 10286
* 845 6
= 10288 1
spec 1113 6 3836
* 845 183
= 10291 1
s 1175
+ 1187 1
= 10294 5
imp 10295 89
all 10296
imp 10297 89
= 8 1187
imp 10299 89
all 10300
imp 10301 89
spec 228 10293 8777
spec 281 10293 8779
mp 1192 10304 3836
mp 10302 10303 10305
= 1175 1
imp 10307 89
+ 1165 1
= 10309 5
imp 10310 89
all 10311
imp 10312 89
* 845 127
+ 10314 51
+ 10315 1
= 10316 5
imp 10317 89
all 10318
imp 10319 89
= 1165 1
imp 10321 89
s 10315
+ 10323 1
= 10324 5
imp 10325 89
all 10326
imp 10327 89
imp 10322 10328
imp 10320 10329
spec 225 1175 3836
spec 10330 1 10331
spec 1162 1 3836
spec 1161 1175 10333
mp 10279 10334 3836
mp 10313 10332 10335
= 1 1165
refl 1175
law 10338
subst 10337 1175 1 3836 10339
mp 10280 3836 10340
intro 10341
mp 10308 10336 10342
mp 10298 10306 10343
subst 1205 1 10293 10344 3877
+ 51 5959
+ 51 10346
= 1 1187
= 1187 1
+ 10346 51
+ 51 5772
+ 10351 51
= 10352 1
+ 5959 51
+ 51 10354
+ 5772 51
+ 51 10356
= 10357 246
= 10356 1
+ 5 8731
+ 17 246
+ 51 25
= 10361 10362
+ 127 8
+ 5 128
= 10364 10365
all 10366
spec 34 5 3836
spec 10367 51 10368
spec 10363 5 10369
+ 5 3718
+ 17 3746
= 10372 25
spec 5531 51 5532
refl 10371
law 10375
subst 10373 3718 8731 10374 10376
+ 5772 1
+ 17 25
= 10378 10379
= 174 10364
all 10381
spec 23 5 3836
spec 10382 5 10383
spec 10380 51 10384
subst 10359 10371 10360 10377 10385
subst 10359 10360 10346 10370 10386
refl 10355
law 10388
subst 10358 10354 10346 10387 10389
+ 10351 1
+ 51 10378
= 10391 10392
+ 8731 1
+ 51 8
= 10394 10395
all 10396
spec 23 51 3836
spec 10397 5959 10398
spec 10393 51 10399
subst 10353 10355 10347 10390 10400
s 10346
= 1 10352
+ 10346 0
s 10404
+ 10351 0
s 10406
= 10407 208
add0 10346
law 10409
refl 10405
law 10411
subst 10408 10404 10346 10410 10412
addS 10346 0
law 10414
subst 10353 10405 10402 10413 10415
refl 10350
law 10417
subst 10403 10350 10402 10416 10418
= 1187 208
+ 1 51
= 1165 10421
= 1164 1
* 6736 17
= 10424 1
+ 3907 3907
= 10426 1
+ 17 3907
= 10428 25
spec 56 5 3836
refl 8718
law 10431
subst 10429 1952 5 10430 10432
+ 1 3907
= 10426 10434
refl 8715
law 10436
subst 10435 1952 5 10430 10437
subst 10427 8718 5959 10433 10438
spec 8730 5 8737
subst 10425 8715 5959 10439 10440
= 1164 2552
refl 1174
law 10443
subst 10442 845 6736 6749 10444
subst 10423 8712 5959 10441 10445
subst 10422 1174 5959 10446 10339
subst 10321 10354 10346 10387 10447
refl 10293
law 10449
subst 10420 1175 10346 10448 10450
subst 10349 10402 10350 10419 10451
subst 10349 10350 10347 10401 10452
subst 10348 10293 10347 10453 10450
* 6736 8731
+ 51 17
* 6736 10456
= 10457 1
+ 8731 8731
+ 10456 10456
= 10460 1
+ 51 10360
+ 17 10456
+ 51 10463
= 10464 246
refl 10462
law 10466
subst 10465 10360 10346 10370 10467
+ 10456 1
= 10469 10362
spec 10397 5 10398
spec 10470 8731 10471
subst 10461 10462 10347 10468 10472
* 51 8731
+ 10474 10474
* 51 10456
+ 10476 10476
= 10477 1
+ 8731 10474
+ 10456 10476
= 10480 10469
= 10476 1
+ 1233 1952
+ 1233 3907
= 10484 1
+ 51 1952
+ 51 3907
= 10487 246
refl 10486
law 10489
subst 10488 1952 5 10430 10490
= 10484 10434
spec 56 51 3836
refl 10483
law 10494
subst 10492 1233 51 10493 10495
subst 10485 10486 8731 10491 10496
* 51 246
+ 1233 55
= 10498 10499
* 51 8
+ 1952 55
= 10501 10502
all 10503
spec 74 51 3836
spec 10504 51 10505
spec 10500 5 10506
subst 10482 10483 8731 10497 10507
refl 10479
law 10509
subst 10481 10474 8731 10508 10510
+ 1 10476
= 10477 10512
refl 10475
law 10514
subst 10513 10474 8731 10508 10515
subst 10478 10479 10459 10511 10516
spec 8730 8731 8737
subst 10458 10475 10459 10517 10518
subst 10458 10459 10347 10473 10519
* 6736 6
* 6736 183
= 10522 8711
= 183 1
= 3746 1
s 8549
s 8018
= 10527 208
refl 10526
law 10529
subst 10528 8549 5 8552 10530
addS 5 0
law 10532
subst 10525 10526 6 10531 10533
refl 3718
law 10535
subst 3747 3718 6 10534 10536
subst 10524 3718 8731 10374 10537
refl 10521
law 10539
subst 10523 6 8731 10538 10540
* 1 183
= 10291 10542
refl 10288
law 10544
subst 10543 845 6736 6749 10545
subst 10292 10521 10455 10541 10546
subst 10292 10455 10347 10520 10547
subst 10292 10347 10293 10454 10548
subst 10292 10293 1 10345 10549
mp 10289 10290 10550
intro 10551
mp 1115 10287 10552
mp 446 10553 3836
mp 6779 3836 10554
intro 10555
mp 1170 3836 10556
intro 10557
subst 1205 1 1175 3836 3877
subst 2787 1175 1 10559 3836
mp 1170 3836 10560
intro 10561
mp 10281 10558 10562
intro 10563
dne 10564
mp 1170 3836 10565
intro 10566
= 7 10315
imp 10568 89
all 10569
imp 10570 89
imp 10571 2787
imp 1120 10572
spec 10573 1 3836
mp 1120 10574 3836
mp 1169 10575 3836
mp 1170 3836 10576
intro 10577
mp 10279 10567 10578
intro 10579
dne 10580
intro 10581
intro 10582
gen 10583
intro 10584
intro 10585
intro 10586
gen 10587
gen 10588
mp 1200 10278 10589
intro 10590
spec 107 845 3836
mp 1135 3836 10592
mp 1115 3836 3836
spec 196 1 3836
imp 1120 201
imp 3733 10596
spec 8191 845 8192
spec 10597 1 10598
mp 1139 10599 3836
mp 1120 10600 3836
mp 195 10595 10601
intro 10602
dne 10603
intro 10604
intro 10605
gen 10606
mp 1142 10594 10607
intro 10608
mp 1145 10593 10609
intro 10610
intro 10611
gen 10612
mp 1150 10591 10613
intro 10614
= 8 845
imp 10616 89
all 10617
imp 10618 89
spec 228 845 8777
spec 281 845 8779
mp 1125 10621 3836
mp 10619 10620 10622
mp 1120 10623 3836
subst 1205 1 845 10624 3877
subst 1170 845 1 10625 3836
intro 10626
intro 10627
gen 10628
intro 10629
gen 10630
mp 1131 10615 10631
intro 10632
imp 729 446
imp 1097 10634
all 10635
all 10636
imp 729 10637
all 10638
imp 294 10639
all 10640
imp 558 446
imp 541 10642
all 10643
all 10644
imp 1068 10645
= 25 17
imp 10647 89
all 10648
imp 10649 89
spec 10640 5 3836
spec 107 5 3836
mp 10650 10651 10652
spec 10646 1 10653
mp 1041 10654 3836
intro 10655
* 1974 549
s 10657
= 7 10658
imp 10659 89
all 10660
imp 10661 89
* 1 10658
+ 10663 5
= 720 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10662 10669
imp 10670 89
= 184 591
imp 10672 89
all 10673
imp 10674 89
imp 10675 10634
all 10676
all 10677
imp 10671 10678
all 10679
imp 453 10680
imp 10640 10681
all 10682
= 2 17
imp 10684 89
all 10685
imp 10686 89
= 7 848
imp 10688 89
all 10689
imp 10690 89
+ 853 5
= 549 10692
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 10691 10697
imp 10698 89
imp 1970 10642
all 10700
all 10701
imp 10699 10702
all 10703
imp 10687 10704
ind 10640
= 695 0
imp 10707 89
all 10708
imp 10709 89
imp 112 5026
imp 10710 10711
spec 8133 0 8134
spec 10712 5 10713
mp 1970 10714 3836
spec 112 5 3836
mp 10687 10715 10716
mp 8215 8216 10717
intro 10718
dne 10719
intro 10720
intro 10721
gen 10722
gen 10723
intro 10724
gen 10725
intro 10726
mp 10705 10706 10727
* 593 903
s 10729
= 7 10730
imp 10731 89
all 10732
imp 10733 89
* 1 10730
+ 10735 5
= 949 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 10734 10741
imp 10742 89
imp 10743 89
all 10744
* 183 949
s 10746
= 7 10747
imp 10748 89
all 10749
imp 10750 89
* 1 10747
+ 10752 5
= 956 10753
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 10751 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
= 9559 348
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 337 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
all 10773
spec 365 896 3836
spec 10774 720 10775
spec 10763 127 10776
* 2078 896
s 10778
= 7 10779
imp 10780 89
all 10781
imp 10782 89
* 1 10779
+ 10784 5
= 903 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 10783 10790
imp 10791 89
imp 10792 89
all 10793
spec 9200 142 9213
= 127 394
imp 10796 89
* 9552 949
s 10798
= 4892 10799
imp 10800 89
all 10801
imp 10802 89
* 1 10799
+ 10804 394
= 956 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10803 10810
imp 10811 89
= 1071 10799
imp 10813 89
all 10814
imp 10815 89
+ 10804 1069
= 956 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10816 10822
imp 10823 89
s 2470
* 10825 956
s 10826
= 9524 10827
imp 10828 89
all 10829
imp 10830 89
* 1 10827
+ 10832 929
= 9559 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10831 10838
imp 10839 89
= 7 10827
imp 10841 89
all 10842
imp 10843 89
+ 10832 5
= 9559 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10844 10850
imp 10851 89
imp 10852 9549
imp 10840 10853
s 5232
* 10855 9559
s 10856
= 184 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 17
= 9590 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
= 7 10857
imp 10871 89
all 10872
imp 10873 89
+ 10862 5
= 9590 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
imp 10882 119
imp 10870 10883
all 10884
* 313 9590
s 10886
= 184 10887
imp 10888 89
all 10889
imp 10890 89
* 1 10887
+ 10892 17
= 9616 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10891 10898
imp 10899 89
= 7 10887
imp 10901 89
all 10902
imp 10903 89
+ 10892 5
= 9616 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10904 10910
imp 10911 89
imp 10912 119
imp 10900 10913
all 10914
all 10915
v n16
= 10917 492
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 490 10922
imp 10923 89
= 10917 647
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 646 10929
imp 10930 89
imp 10931 119
imp 10924 10932
all 10933
all 10934
all 10935
spec 660 949 3836
spec 10936 903 10937
spec 10916 593 10938
spec 10885 64 10939
spec 10854 142 10940
* 2078 949
s 10942
= 184 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 17
= 956 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
= 4944 720
imp 10957 89
all 10958
imp 10959 89
= 4957 896
imp 10961 89
all 10962
imp 10963 89
* 2470 956
s 10965
= 695 10966
imp 10967 89
all 10968
imp 10969 89
* 1 10966
+ 10971 127
= 9559 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10970 10977
imp 10978 89
* 2470 903
s 10980
= 7 10981
imp 10982 89
all 10983
imp 10984 89
* 1 10981
+ 10986 5
= 949 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10985 10992
imp 10993 89
= 9673 10827
imp 10995 89
all 10996
imp 10997 89
+ 10832 4081
= 9559 10999
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 10998 11004
imp 11005 89
imp 10994 11006
imp 10979 11007
imp 10964 11008
= 5359 903
imp 11010 89
all 11011
imp 11012 89
* 5232 9559
s 11014
= 184 11015
imp 11016 89
all 11017
imp 11018 89
* 1 11015
+ 11020 17
= 9590 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11019 11026
imp 11027 89
* 5232 949
s 11029
= 7 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 5
= 956 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
= 1071 10857
imp 11044 89
all 11045
imp 11046 89
+ 10862 1069
= 9590 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 11043 11055
imp 11028 11056
imp 11013 11057
all 11058
= 695 949
imp 11060 89
all 11061
imp 11062 89
* 313 956
s 11064
= 7 11065
imp 11066 89
all 11067
imp 11068 89
* 1 11065
+ 11070 5
= 9559 11071
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 11069 11076
imp 11077 89
* 1072 9590
s 11079
= 1071 11080
imp 11081 89
all 11082
imp 11083 89
* 1 11080
+ 11085 1069
= 9616 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11084 11091
imp 11092 89
imp 11078 11093
imp 10900 11094
imp 11063 11095
all 11096
all 11097
spec 11098 394 3836
spec 11059 5 11099
spec 11009 1 11100
mp 10960 11101 3836
mp 10956 11102 3836
mp 10792 11103 3836
mp 10824 10941 11104
mp 10812 11105 3836
* 591 896
s 11107
= 695 11108
imp 11109 89
all 11110
imp 11111 89
* 1 11108
+ 11113 127
= 903 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11112 11119
imp 11120 89
= 592 542
imp 11122 89
all 11123
imp 11124 89
= 4892 549
imp 11126 89
all 11127
imp 11128 89
imp 10743 446
imp 11129 11130
imp 10760 527
imp 2368 11132
all 11133
= 7 10966
imp 11135 89
all 11136
imp 11137 89
+ 10971 5
= 9559 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11138 11144
imp 11145 89
* 183 956
s 11147
= 7 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 5
= 9559 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
imp 11161 446
imp 2466 11162
all 11163
all 11164
imp 11146 11165
= 2669 720
imp 11167 89
all 11168
imp 11169 89
= 2669 2078
imp 11171 89
all 11172
imp 11173 89
+ 549 1
= 11175 2470
imp 11176 89
all 11177
imp 11178 89
= 4957 5
imp 11180 89
all 11181
imp 11182 89
= 11175 5
imp 11184 89
all 11185
imp 11186 89
imp 11183 11187
imp 11179 11188
+ 720 1
= 11190 17
imp 11191 89
all 11192
imp 11193 89
= 11190 5
imp 11195 89
all 11196
imp 11197 89
imp 123 11198
imp 11194 11199
all 11200
spec 140 394 3836
spec 11201 593 11202
spec 11189 549 11203
spec 117 394 3836
mp 11174 11204 11205
mp 10960 11206 3836
mp 11170 3836 11207
spec 11166 5 11208
mp 10956 11209 3836
spec 11134 127 11210
spec 11131 17 11211
= 143 542
imp 11213 89
all 11214
imp 11215 89
imp 7469 5054
imp 8341 11217
spec 225 127 3836
spec 11218 394 11219
= 592 2078
imp 11221 89
all 11222
imp 11223 89
= 4892 6
imp 11225 89
all 11226
imp 11227 89
imp 11228 8341
spec 282 127 3836
spec 11229 394 11230
mp 11224 11231 3836
mp 11216 11220 11232
mp 10797 11233 3836
mp 11125 11212 11234
mp 11121 11235 3836
mp 272 10020 11236
subst 2602 59 64 9991 11237
subst 2602 64 142 11106 11238
mp 1769 3836 11239
intro 11240
= 695 10779
imp 11242 89
all 11243
imp 11244 89
+ 10784 127
= 903 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
= 592 10981
imp 11254 89
all 11255
imp 11256 89
+ 10986 142
= 949 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
imp 10994 4628
imp 11265 11266
= 184 11030
imp 11268 89
all 11269
imp 11270 89
+ 11035 17
= 956 11272
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
imp 11271 11277
imp 11278 89
imp 11043 119
imp 11279 11280
all 11281
= 184 11065
imp 11283 89
all 11284
imp 11285 89
+ 11070 17
= 9559 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 11286 11292
imp 11293 89
imp 11078 119
imp 11294 11295
all 11296
all 11297
= 9590 492
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 490 11303
imp 11304 89
= 9590 647
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 646 11310
imp 11311 89
imp 11312 119
imp 11305 11313
all 11314
all 11315
all 11316
spec 660 896 3836
spec 11317 720 11318
spec 11298 394 11319
spec 11282 17 11320
spec 11267 1 11321
= 592 9357
imp 11323 89
all 11324
imp 11325 89
+ 9362 142
= 949 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11326 11332
imp 11333 89
subst 11334 127 394 3836 3836
mp 11253 11322 11335
mp 10792 11336 3836
subst 1501 17 1 11337 3917
= 64 64
= 59 1069
imp 11340 89
spec 11341 5 3836
mp 11339 11342 9787
intro 11343
subst 944 64 142 11106 11344
subst 1777 1 17 11338 11345
mp 1769 3836 11346
intro 11347
mp 10797 11241 11348
intro 11349
dne 11350
mp 1769 3836 11351
intro 11352
gen 11353
mp 10794 10795 11354
intro 11355
dne 11356
mp 2806 3836 11357
intro 11358
gen 11359
mp 10745 10777 11360
intro 11361
dne 11362
intro 11363
intro 11364
gen 11365
gen 11366
intro 11367
gen 11368
intro 11369
intro 11370
gen 11371
mp 10683 10728 11372
mp 10641 10656 11373
intro 11374
intro 11375
intro 11376
gen 11377
gen 11378
gen 11379
gen 11380
gen 11381
gen 11382
mp 1110 10633 11383
intro 11384
imp 927 119
imp 912 11386
all 11387
all 11388
imp 393 11389
all 11390
= 695 8928
imp 11392 89
all 11393
imp 11394 89
+ 8933 127
= 720 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11395 11401
imp 11402 89
* 591 394
s 11404
= 7 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 5
= 542 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 11418 768
imp 11403 11419
* 593 720
s 11421
= 184 11422
imp 11423 89
all 11424
imp 11425 89
* 1 11422
+ 11427 17
= 896 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11426 11433
imp 11434 89
* 593 542
s 11436
= 7 11437
imp 11438 89
all 11439
imp 11440 89
* 1 11437
+ 11442 5
= 549 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11441 11448
imp 11449 89
imp 11450 119
imp 11435 11451
all 11452
spec 11390 17 3836
mp 8333 11454 8378
spec 11453 5 11455
spec 11420 1 11456
mp 891 11457 3836
mp 654 11458 3836
intro 11459
= 184 1888
imp 11461 89
all 11462
imp 11463 89
+ 1893 17
= 903 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11464 11470
imp 11471 89
* 1072 549
s 11473
= 7 11474
imp 11475 89
all 11476
imp 11477 89
* 1 11474
+ 11479 5
= 720 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11478 11485
imp 11486 89
imp 11487 119
imp 11472 11488
all 11489
all 11490
imp 786 11491
imp 11390 11492
all 11493
imp 10699 119
imp 9058 11495
all 11496
all 11497
imp 4567 11498
ind 11390
= 184 8998
imp 11501 89
all 11502
imp 11503 89
+ 9003 17
= 720 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11504 11510
imp 11511 89
imp 9011 119
imp 11512 11513
all 9072
imp 9180 119
imp 912 11516
all 11517
all 11518
= 949 492
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 490 11524
imp 11525 89
= 949 647
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 646 11531
imp 11532 89
imp 11533 119
imp 11526 11534
all 11535
all 11536
all 11537
spec 660 542 3836
spec 11538 394 11539
spec 11519 0 11540
spec 11515 1 11541
spec 11514 51 11542
mp 10699 11543 3836
mp 861 11544 3836
subst 1205 1 51 11545 3877
= 846 9045
imp 11547 89
all 11548
imp 11549 89
+ 9050 51
= 896 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11550 11556
imp 11557 89
= 695 9074
imp 11559 89
all 11560
imp 11561 89
+ 9079 127
= 903 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11562 11568
imp 11569 89
imp 9099 768
imp 11570 11571
* 51 903
s 11573
= 184 11574
imp 11575 89
all 11576
imp 11577 89
* 1 11574
+ 11579 17
= 949 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11578 11585
imp 11586 89
= 7 11574
imp 11588 89
all 11589
imp 11590 89
+ 11579 5
= 949 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11591 11597
imp 11598 89
imp 11599 119
imp 11587 11600
all 11601
= 184 9744
imp 11603 89
all 11604
imp 11605 89
+ 9749 17
= 956 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11606 11612
imp 11613 89
imp 9757 119
imp 11614 11615
all 11616
all 11617
= 9559 492
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 490 11623
imp 11624 89
= 9559 647
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 646 11630
imp 11631 89
imp 11632 119
imp 11625 11633
all 11634
all 11635
all 11636
spec 660 720 3836
spec 11637 549 11638
spec 11618 0 11639
spec 11602 5 11640
spec 11572 51 11641
mp 9058 11642 3836
mp 11558 11643 3836
subst 768 51 1 11546 11644
intro 11645
intro 11646
gen 11647
gen 11648
intro 11649
mp 11499 11500 11650
= 7 9323
imp 11652 89
all 11653
imp 11654 89
+ 9328 5
= 949 11656
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 11655 11661
imp 11662 89
imp 11663 89
all 11664
spec 10763 17 10776
imp 9671 89
all 11667
spec 9200 127 9213
* 10825 9559
s 11670
= 947 11671
imp 11672 89
all 11673
imp 11674 89
* 1 11671
+ 11676 945
= 9590 11677
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
imp 11675 11682
imp 11683 89
* 10825 949
s 11685
= 7 11686
imp 11687 89
all 11688
imp 11689 89
* 1 11686
+ 11691 5
= 956 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 11690 11697
imp 11698 89
imp 11699 89
imp 11684 11700
imp 11701 89
imp 11702 89
imp 944 11703
imp 11704 89
imp 11705 89
imp 941 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
= 184 9338
imp 11714 89
all 11715
imp 11716 89
+ 9343 17
= 956 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11717 11723
imp 11724 89
= 695 9694
imp 11726 89
all 11727
imp 11728 89
+ 9699 127
= 9559 11730
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 11729 11735
imp 11736 89
s 1787
+ 11738 1
* 10855 9590
s 11740
= 11739 11741
imp 11742 89
all 11743
imp 11744 89
* 1 11741
+ 11746 1787
= 9616 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11745 11752
imp 11753 89
* 10855 956
s 11755
= 7 11756
imp 11757 89
all 11758
imp 11759 89
* 1 11756
+ 11761 5
= 9559 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11760 11767
imp 11768 89
imp 11769 89
imp 11754 11770
imp 11771 89
imp 11772 89
imp 944 11773
imp 11774 89
imp 11775 89
imp 941 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 9722 11784
imp 11737 11785
imp 9692 11786
= 4957 903
imp 11788 89
all 11789
imp 11790 89
* 2470 9559
s 11792
= 184 11793
imp 11794 89
all 11795
imp 11796 89
* 1 11793
+ 11798 17
= 9590 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11797 11804
imp 11805 89
* 2470 949
s 11807
= 7 11808
imp 11809 89
all 11810
imp 11811 89
* 1 11808
+ 11813 5
= 956 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
s 896
s 11822
* 11823 9616
s 11824
= 947 11825
imp 11826 89
all 11827
imp 11828 89
* 1 11825
+ 11830 945
= 10917 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11829 11836
imp 11837 89
* 11823 9559
s 11839
= 7 11840
imp 11841 89
all 11842
imp 11843 89
* 1 11840
+ 11845 5
= 9590 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 11844 11851
imp 11852 89
imp 11853 89
imp 11838 11854
imp 11855 89
imp 11856 89
imp 944 11857
imp 11858 89
imp 11859 89
imp 941 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11821 11868
imp 11806 11869
imp 11791 11870
all 11871
* 948 10917
s 11873
= 947 11874
imp 11875 89
all 11876
imp 11877 89
v n17
* 1 11874
+ 11880 945
= 11879 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11878 11886
imp 11887 89
* 948 9590
s 11889
= 7 11890
imp 11891 89
all 11892
imp 11893 89
* 1 11890
+ 11895 5
= 9616 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11894 11901
imp 11902 89
imp 11903 89
imp 11888 11904
imp 11905 89
imp 11906 89
imp 944 11907
imp 11908 89
imp 11909 89
imp 941 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11078 11918
imp 10900 11919
imp 11063 11920
all 11921
all 11922
spec 11923 142 3836
spec 11872 5 11924
spec 11787 1 11925
mp 9644 11926 3836
mp 11725 11927 3836
mp 9671 11928 3836
= 394 142
= 945 1
= 4892 11686
imp 11932 89
all 11933
imp 11934 89
+ 11691 394
= 956 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11935 11941
imp 11942 89
= 184 11756
imp 11944 89
all 11945
imp 11946 89
+ 11761 17
= 9559 11948
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 11947 11953
imp 11954 89
imp 11769 119
imp 11955 11956
= 184 11840
imp 11958 89
all 11959
imp 11960 89
+ 11845 17
= 9590 11962
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 11961 11967
imp 11968 89
imp 11853 119
imp 11969 11970
all 11971
spec 10916 2078 10938
spec 11972 1 11973
spec 11957 142 11974
mp 11699 11975 3836
mp 11943 11976 3836
spec 3869 1 3870
spec 841 17 11978
mp 944 11979 3836
mp 941 11980 3836
subst 3906 1 142 11977 11981
= 70 929
= 695 11808
imp 11984 89
all 11985
imp 11986 89
+ 11813 127
= 956 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
= 592 11793
imp 11996 89
all 11997
imp 11998 89
+ 11798 142
= 9590 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11999 12005
imp 12006 89
* 5232 9590
s 12008
= 4892 12009
imp 12010 89
all 12011
imp 12012 89
* 1 12009
+ 12014 394
= 9616 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 12013 12020
imp 12021 89
* 5232 956
s 12023
= 7 12024
imp 12025 89
all 12026
imp 12027 89
* 1 12024
+ 12029 5
= 9559 12030
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 12028 12035
imp 12036 89
imp 12037 3909
imp 12022 12038
* 11822 9616
s 12040
= 184 12041
imp 12042 89
all 12043
imp 12044 89
* 1 12041
+ 12046 17
= 10917 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12045 12052
imp 12053 89
* 11822 9559
s 12055
= 7 12056
imp 12057 89
all 12058
imp 12059 89
* 1 12056
+ 12061 5
= 9590 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12060 12067
imp 12068 89
imp 12069 119
imp 12054 12070
all 12071
= 11175 903
imp 12073 89
all 12074
imp 12075 89
= 11190 5232
imp 12077 89
all 12078
imp 12079 89
= 5359 5
imp 12081 89
all 12082
imp 12083 89
imp 12084 11198
imp 12080 12085
+ 896 1
= 12087 17
imp 12088 89
all 12089
imp 12090 89
= 12087 5
imp 12092 89
all 12093
imp 12094 89
imp 123 12095
imp 12091 12096
all 12097
spec 140 542 3836
spec 12098 2078 12099
spec 12086 896 12100
spec 117 542 3836
mp 11179 12101 12102
mp 11791 12103 3836
mp 12076 3836 12104
spec 12072 127 12105
spec 12039 17 12106
mp 12007 12107 3836
mp 11995 12108 3836
subst 3047 127 17 12109 4475
refl 1069
law 12111
subst 11983 17 127 12110 12112
subst 11931 1069 142 11982 12113
= 4944 11671
imp 12115 89
all 12116
imp 12117 89
+ 11676 542
= 9590 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12118 12124
imp 12125 89
= 4957 11741
imp 12127 89
all 12128
imp 12129 89
+ 11746 549
= 9616 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12130 12136
imp 12137 89
= 7 11741
imp 12139 89
all 12140
imp 12141 89
+ 11746 5
= 9616 12143
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 12142 12148
imp 12149 89
imp 12150 9864
imp 12138 12151
= 184 11825
imp 12153 89
all 12154
imp 12155 89
+ 11830 17
= 10917 12157
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 12156 12162
imp 12163 89
= 7 11825
imp 12165 89
all 12166
imp 12167 89
+ 11830 5
= 10917 12169
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 12168 12174
imp 12175 89
imp 12176 119
imp 12164 12177
all 12178
* 313 10917
s 12180
= 184 12181
imp 12182 89
all 12183
imp 12184 89
* 1 12181
+ 12186 17
= 11879 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12185 12192
imp 12193 89
= 7 12181
imp 12195 89
all 12196
imp 12197 89
+ 12186 5
= 11879 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12198 12204
imp 12205 89
imp 12206 119
imp 12194 12207
all 12208
all 12209
v n18
= 12211 492
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 490 12216
imp 12217 89
= 12211 647
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 646 12223
imp 12224 89
imp 12225 119
imp 12218 12226
all 12227
all 12228
all 12229
spec 660 9559 3836
spec 12230 956 12231
spec 12210 2078 12232
spec 12179 394 12233
spec 12152 4081 12234
mp 12126 12235 3836
mp 11684 12236 3836
subst 9864 4081 142 12114 12237
intro 12238
mp 11699 3836 3836
intro 12240
intro 12241
mp 11701 3836 12242
intro 12243
dne 12244
mp 11699 12239 12245
intro 12246
mp 11684 3836 3836
intro 12248
intro 12249
mp 11701 3836 12250
intro 12251
dne 12252
mp 11684 12247 12253
intro 12254
mp 11702 3836 3836
intro 12256
intro 12257
mp 11704 3836 12258
intro 12259
dne 12260
mp 11702 12255 12261
intro 12262
mp 944 3836 3836
intro 12264
intro 12265
mp 11704 3836 12266
intro 12267
dne 12268
mp 944 12263 12269
intro 12270
mp 11705 3836 3836
intro 12272
intro 12273
mp 11707 3836 12274
intro 12275
dne 12276
mp 11705 12271 12277
intro 12278
mp 941 3836 3836
intro 12280
intro 12281
mp 11707 3836 12282
intro 12283
dne 12284
mp 941 12279 12285
intro 12286
mp 11708 12287 3836
mp 11930 3836 12288
intro 12289
gen 12290
mp 11710 3836 12291
intro 12292
dne 12293
mp 4609 3836 12294
intro 12295
gen 12296
mp 11713 11929 12297
intro 12298
dne 12299
mp 4593 3836 12300
intro 12301
gen 12302
mp 11668 11669 12303
intro 12304
dne 12305
mp 37 3836 12306
intro 12307
gen 12308
mp 11665 11666 12309
intro 12310
dne 12311
intro 12312
intro 12313
gen 12314
gen 12315
intro 12316
intro 12317
gen 12318
mp 11494 11651 12319
mp 11391 11460 12320
intro 12321
intro 12322
intro 12323
intro 12324
intro 12325
gen 12326
gen 12327
gen 12328
gen 12329
gen 12330
gen 12331
gen 12332
mp 1013 11385 12333
intro 12334
mp 3086 3836 3836
mp 3097 3836 3836
mp 3121 3836 3836
mp 3164 3836 3836
mp 3178 3836 3836
mp 3209 3836 3836
mp 844 3836 3836
mp 3189 3836 3836
mp 1886 12343 3836
intro 12344
mp 3317 12342 12345
intro 12346
mp 3320 12341 12347
intro 12348
mp 3323 12340 12349
intro 12350
mp 3326 12339 12351
intro 12352
mp 3329 12338 12353
intro 12354
mp 3332 12337 12355
intro 12356
mp 3335 8831 12357
intro 12358
mp 3338 12336 12359
intro 12360
mp 3341 3836 12361
mp 3216 3836 3836
mp 3249 3836 3836
mp 3301 3836 3836
mp 3314 3836 3836
mp 2125 12366 3836
intro 12367
mp 3344 12365 12368
intro 12369
mp 3347 12364 12370
intro 12371
mp 3350 12363 12372
intro 12373
mp 3353 12362 12374
intro 12375
mp 3356 12335 12376
intro 12377
spec 3200 1 3836
mp 3195 3836 3836
intro 12380
intro 12381
mp 3199 12379 12382
intro 12383
dne 12384
= 51 1
imp 12386 89
imp 1120 12387
spec 204 51 3836
spec 12388 1 12389
mp 1120 12390 3836
mp 12386 12391 3878
intro 12392
mp 1204 12385 12393
imp 294 89
imp 3151 12395
imp 12396 89
imp 12397 89
imp 1211 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
spec 12401 1 3836
mp 1211 3836 3836
* 1361 1
= 12406 142
imp 12407 89
all 12408
imp 12409 89
* 127 127
* 12411 1
= 12412 142
imp 12413 89
all 12414
imp 12415 89
= 12406 12411
imp 12417 89
all 12418
imp 12419 89
* 142 142
= 12412 12421
imp 12422 89
all 12423
imp 12424 89
* 12421 1
= 12426 5
imp 12427 89
all 12428
imp 12429 89
= 12412 5
imp 12431 89
all 12432
imp 12433 89
imp 12430 12434
imp 12425 12435
= 12426 17
imp 12437 89
all 12438
imp 12439 89
imp 944 12430
imp 12440 12441
all 12442
spec 1158 369 3836
spec 12443 1361 12444
spec 12436 127 12445
* 1 1
* 369 12447
= 12448 1361
spec 12418 12447 3836
* 1361 369
= 12451 12447
subst 9988 59 17 3836 9993
subst 1501 17 59 12453 3917
= 12451 1
* 1 369
* 1 12456
* 59 59
* 69 69
= 1 12459
= 12459 1
* 64 64
* 1069 1069
= 12463 1
* 5 64
* 1 12465
* 17 1069
* 5 12467
= 12468 59
= 12467 1
* 64 5
* 1069 1
* 5 70
= 12472 12473
spec 85 5 4191
spec 12474 5 12475
* 59 5
* 69 17
= 12478 2552
refl 12477
law 12480
subst 12479 59 64 9991 12481
= 1 12478
spec 4089 1 4090
spec 84 5 12484
subst 12483 12477 12465 12485 12481
subst 12470 12477 12471 12482 12486
subst 12470 12471 12456 12476 12487
refl 12466
law 12489
subst 12469 12465 12456 12488 12490
spec 12474 64 12475
subst 12464 12466 12457 12491 12492
* 64 59
* 1069 69
= 12495 12472
refl 12494
law 12497
subst 12496 59 64 9991 12498
* 1 69
= 12459 12500
refl 12458
law 12502
subst 12501 59 64 9991 12503
subst 12461 12494 12462 12499 12504
subst 12461 12462 12457 12493 12505
subst 12460 12458 12457 12506 12503
* 1 64
* 5 12508
* 5 1069
* 17 12510
= 12511 1
* 59 64
* 69 1069
* 1 1069
= 12514 12515
refl 12513
law 12517
subst 12516 59 64 9991 12518
= 1 12514
spec 84 64 12484
subst 12520 12513 12509 12521 12518
subst 12512 12513 12462 12519 12522
subst 12512 12462 12466 12492 12523
subst 12512 12466 12457 12491 12524
* 5 12447
* 5 12526
* 17 369
* 17 12528
= 12529 70
= 12528 1
* 1 59
* 5 69
= 12533 59
refl 12532
law 12535
subst 12534 59 64 9991 12536
* 64 1
spec 12474 1 12475
* 59 1
* 69 5
= 12541 64
refl 12540
law 12543
subst 12542 59 64 9991 12544
= 1 12541
spec 84 1 12484
subst 12546 12540 12526 12547 12544
subst 12531 12540 12538 12545 12548
subst 12531 12538 12532 12539 12549
subst 12531 12532 12508 12537 12550
refl 12527
law 12552
subst 12530 12526 12508 12551 12553
* 17 70
= 12406 12555
spec 4089 5 4090
spec 12556 12447 12557
subst 12455 12527 12509 12554 12558
subst 12455 12509 12457 12525 12559
subst 12455 12457 12458 12507 12560
subst 12452 59 17 12454 12561
mp 12449 12450 12562
intro 12563
mp 12420 12446 12564
mp 12416 12565 3836
mp 12410 3836 12566
intro 12567
gen 12568
mp 297 3836 12569
intro 12570
dne 12571
mp 3170 3836 12572
spec 1347 1 3836
spec 1346 5 12574
mp 298 12575 3836
= 0 5
spec 4509 5 4510
spec 10226 5 10227
mp 3400 12579 10229
mp 1221 12580 3836
mp 255 12578 12581
subst 1399 5 0 3836 7999
mp 12577 12582 12583
intro 12584
mp 1340 12576 12585
mp 219 12573 12586
intro 12587
mp 3304 12405 12588
intro 12589
mp 3307 12404 12590
intro 12591
intro 12592
mp 3190 3836 10073
intro 12594
dne 12595
mp 298 12593 12596
intro 12597
intro 12405
intro 12599
mp 3190 3836 12600
intro 12601
dne 12602
mp 1211 12598 12603
intro 12604
mp 3191 12605 3836
mp 12403 3836 12606
intro 12607
gen 12608
mp 3193 12394 12609
intro 12610
dne 12611
intro 12612
intro 12613
gen 12614
gen 12615
mp 3314 12378 12616
intro 12617
imp 3253 2062
all 12619
all 12620
= 4892 3257
imp 12622 89
all 12623
imp 12624 89
+ 3262 394
= 17 12626
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 12625 12631
imp 12632 89
imp 12633 89
imp 12621 12634
imp 12635 89
imp 12636 89
imp 1966 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12621 3271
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
imp 3253 2215
all 12657
all 12658
= 592 3257
imp 12660 89
all 12661
imp 12662 89
+ 3262 142
= 17 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
imp 12663 12669
imp 12670 89
imp 12671 89
imp 12659 12672
imp 12673 89
imp 12674 89
imp 1966 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12659 3271
imp 12684 89
imp 12685 89
imp 1966 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 119
imp 12683 12695
imp 3253 2303
all 12697
all 12698
imp 12699 12672
imp 12700 89
imp 12701 89
imp 1966 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12699 3271
imp 12711 89
imp 12712 89
imp 1966 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 119
imp 12710 12722
all 12723
imp 2443 2270
imp 12725 89
imp 12726 89
imp 1966 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 2454 119
imp 12735 12736
all 12737
all 12738
spec 2286 17 3836
spec 12739 51 12740
spec 12724 1 12741
spec 12696 17 12742
imp 541 2215
all 12744
all 12745
s 4897
= 592 12747
imp 12748 89
all 12749
imp 12750 89
* 1 12747
+ 12752 142
= 17 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12751 12758
imp 12759 89
imp 12760 89
imp 12746 12761
imp 12762 89
imp 12763 89
imp 1966 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
subst 12772 5 51 3836 3836
mp 12656 12743 12773
spec 3282 17 3836
mp 12645 12774 12775
subst 3214 1 17 12776 3836
mp 3288 3836 12777
mp 1201 12778 3836
intro 12779
intro 12780
imp 3213 89
imp 12782 89
all 12783
spec 3208 1 3836
spec 3207 17 12785
mp 3285 12786 3836
imp 3733 2062
all 12788
all 12789
* 394 394
s 12791
+ 12792 1
* 1121 5
s 12794
= 12793 12795
imp 12796 89
all 12797
imp 12798 89
* 1 12795
+ 12800 12791
= 17 12801
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 12799 12806
imp 12807 89
imp 12808 89
imp 12790 12809
imp 12810 89
imp 12811 89
imp 1966 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 3733 2215
all 12821
all 12822
* 542 542
s 12824
+ 12825 1
= 12826 12795
imp 12827 89
all 12828
imp 12829 89
+ 12800 12824
= 17 12831
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12830 12836
imp 12837 89
imp 12838 89
imp 12823 12839
imp 12840 89
imp 12841 89
imp 1966 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 2245 12430
imp 12850 12851
imp 1861 12852
imp 3733 2303
all 12854
all 12855
= 592 12795
imp 12857 89
all 12858
imp 12859 89
+ 12800 142
= 17 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 12860 12866
imp 12867 89
imp 12868 89
imp 12856 12869
imp 12870 89
imp 12871 89
imp 1966 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 2371 2540
imp 12881 89
imp 12882 89
imp 1966 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 944
imp 12880 12892
imp 2598 12893
all 12894
imp 3733 2440
all 12896
all 12897
imp 12898 12869
imp 12899 89
imp 12900 89
imp 1966 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 2454 944
imp 12909 12910
imp 1861 12911
all 12912
all 12913
imp 2368 2692
all 12915
all 12916
imp 12917 2387
imp 12918 89
imp 12919 89
imp 1966 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 2751 944
imp 12928 12929
imp 147 12930
all 12931
all 12932
all 12933
spec 2419 17 3836
spec 12934 845 12935
spec 12914 5 12936
spec 12895 1361 12937
spec 12853 1 12938
subst 1501 17 208 3836 3917
= 846 6
imp 12941 89
all 12942
imp 12943 89
imp 259 12944
spec 190 51 3836
spec 12945 1 12946
= 208 51
refl 51
law 12949
subst 12948 0 1 5446 12950
subst 4628 208 51 12951 3836
mp 3284 3836 12952
intro 12953
mp 206 12954 8799
intro 12955
mp 4429 8798 12956
mp 259 12947 12957
subst 1120 208 17 12940 12958
mp 1861 3836 12959
intro 12960
gen 12961
mp 3891 3893 12962
intro 12963
dne 12964
mp 1221 12939 12965
* 127 542
s 12967
+ 12968 1
= 12969 12795
imp 12970 89
all 12971
imp 12972 89
+ 12800 12967
= 17 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12973 12979
imp 12980 89
imp 12981 89
imp 12823 12982
imp 12983 89
imp 12984 89
imp 1966 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12694 12993
imp 2082 2303
all 12995
all 12996
s 6202
+ 12998 1
= 12999 2091
imp 13000 89
all 13001
imp 13002 89
+ 2096 6202
= 17 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13003 13009
imp 13010 89
imp 13011 89
imp 12997 13012
imp 13013 89
imp 13014 89
imp 1966 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 2317 13023
all 13024
spec 2119 17 3836
spec 13025 51 13026
spec 12994 17 13027
mp 12645 13028 12775
mp 12820 12966 13029
mp 2077 13030 3836
mp 12434 12787 13031
spec 3172 1 3836
mp 1211 13033 3836
mp 3155 13034 3836
intro 13035
mp 3155 3836 3836
intro 13037
intro 13038
mp 3213 3836 13039
intro 13040
dne 13041
mp 3155 13036 13042
intro 13043
mp 3213 3836 12600
intro 13045
dne 13046
mp 1211 13044 13047
intro 13048
mp 12782 13049 3836
mp 89 3836 13050
intro 13051
gen 13052
mp 12784 13032 13053
intro 13054
dne 13055
intro 13056
dne 13057
mp 1201 12781 13058
intro 13059
mp 3291 3836 13060
subst 1205 1 17 12776 3877
subst 3214 17 1 13062 3836
intro 13063
mp 1201 3836 3836
intro 13065
intro 13066
mp 3289 3836 13067
intro 13068
dne 13069
mp 1201 13064 13070
intro 13071
mp 3288 3836 3836
intro 13073
intro 13074
mp 3289 3836 13075
intro 13076
dne 13077
mp 3288 13072 13078
intro 13079
mp 3290 13080 3836
intro 13081
mp 3292 13061 13082
intro 13083
intro 13084
intro 13085
intro 13086
gen 13087
gen 13088
gen 13089
mp 3301 12618 13090
intro 13091
imp 3253 2141
all 13093
all 13094
imp 13095 3271
imp 13096 89
imp 13097 89
imp 1966 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
s 4070
+ 13107 1
= 13108 3257
imp 13109 89
all 13110
imp 13111 89
+ 3262 4070
= 17 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13112 13118
imp 13119 89
imp 13120 89
imp 13095 13121
imp 13122 89
imp 13123 89
imp 1966 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 2168 13132
spec 2119 1 3836
spec 2118 0 13134
spec 13133 51 13135
spec 2005 1 3836
mp 2005 13136 13137
subst 13106 55 1 8720 13138
gen 13139
mp 3283 13092 13140
intro 13141
imp 713 2692
all 13143
all 13144
imp 13145 2066
imp 13146 89
imp 13147 89
imp 1966 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
* 5 956
s 13159
+ 13160 1
= 13161 1976
imp 13162 89
all 13163
imp 13164 89
+ 1981 13159
= 142 13166
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 13165 13171
imp 13172 89
imp 355 13173
imp 713 13174
all 13175
all 13176
imp 13177 2066
imp 13178 89
imp 13179 89
imp 1966 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
spec 2124 394 3836
spec 13191 1 13192
= 4892 2472
imp 13194 89
all 13195
imp 13196 89
+ 2477 394
= 17 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13197 13203
imp 13204 89
imp 13205 89
imp 2695 13206
imp 13207 89
imp 13208 89
imp 1966 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
s 7478
+ 13218 1
= 13219 2472
imp 13220 89
all 13221
imp 13222 89
+ 2477 7478
= 17 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13223 13229
imp 13230 89
imp 13231 89
imp 2695 13232
imp 13233 89
imp 13234 89
imp 1966 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
= 184 903
imp 13244 89
all 13245
imp 13246 89
imp 13247 13174
all 13248
all 13249
s 7490
+ 13251 1
* 5232 5
s 13253
= 13252 13254
imp 13255 89
all 13256
imp 13257 89
* 1 13254
+ 13259 7490
= 17 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13258 13265
imp 13266 89
imp 13267 89
imp 13250 13268
imp 13269 89
imp 13270 89
imp 1966 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
= 695 13254
imp 13280 89
all 13281
imp 13282 89
+ 13259 127
= 17 13284
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 13283 13289
imp 13290 89
imp 13291 89
imp 13250 13292
imp 13293 89
imp 13294 89
imp 1966 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
= 761 1
imp 13303 13304
imp 13279 13305
= 184 949
imp 13307 89
all 13308
imp 13309 89
* 5 9559
s 13311
+ 13312 1
= 13313 1976
imp 13314 89
all 13315
imp 13316 89
+ 1981 13311
= 142 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 355 13325
imp 13310 13326
all 13327
all 13328
* 11822 5
s 13330
= 592 13331
imp 13332 89
all 13333
imp 13334 89
* 1 13331
+ 13336 142
= 17 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13335 13342
imp 13343 89
imp 13344 89
imp 13329 13345
imp 13346 89
imp 13347 89
imp 1966 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
= 695 13331
imp 13357 89
all 13358
imp 13359 89
+ 13336 127
= 17 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 13360 13366
imp 13367 89
imp 13368 89
imp 13329 13369
imp 13370 89
imp 13371 89
imp 1966 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 13380 119
imp 13356 13381
all 13382
* 5 9590
s 13384
+ 13385 1
= 13386 1976
imp 13387 89
all 13388
imp 13389 89
+ 1981 13384
= 142 13391
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
imp 13390 13396
imp 13397 89
imp 355 13398
imp 2199 13399
all 13400
all 13401
imp 13402 2270
imp 13403 89
imp 13404 89
imp 1966 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13402 2234
imp 13414 89
imp 13415 89
imp 1966 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 13424 119
imp 13413 13425
all 13426
all 13427
spec 2286 542 3836
spec 13428 142 13429
spec 13383 268 13430
spec 13306 17 13431
imp 541 13174
all 13433
all 13434
= 13252 12747
imp 13436 89
all 13437
imp 13438 89
+ 12752 7490
= 17 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
imp 13447 89
imp 13435 13448
imp 13449 89
imp 13450 89
imp 1966 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 2199 13174
all 13460
all 13461
imp 13462 2234
imp 13463 89
imp 13464 89
imp 1966 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
+ 949 549
= 184 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 13174
all 13479
all 13480
s 6308
+ 13482 1
+ 896 394
s 13484
* 13485 5
s 13486
= 13483 13487
imp 13488 89
all 13489
imp 13490 89
* 1 13487
+ 13492 6308
= 17 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13491 13498
imp 13499 89
imp 13500 89
imp 13481 13501
imp 13502 89
imp 13503 89
imp 1966 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13473 13512
imp 713 13326
all 13514
all 13515
imp 13516 2066
imp 13517 89
imp 13518 89
imp 1966 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
+ 956 542
= 184 13528
imp 13529 89
all 13530
imp 13531 89
imp 13532 13326
all 13533
all 13534
s 4666
+ 13536 1
+ 903 142
s 13538
* 13539 5
s 13540
= 13537 13541
imp 13542 89
all 13543
imp 13544 89
* 1 13541
+ 13546 4666
= 17 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13545 13552
imp 13553 89
imp 13554 89
imp 13535 13555
imp 13556 89
imp 13557 89
imp 1966 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13527 13566
all 13567
imp 13247 2692
all 13569
all 13570
= 4944 13254
imp 13572 89
all 13573
imp 13574 89
+ 13259 542
= 17 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13575 13581
imp 13582 89
imp 13583 89
imp 13571 13584
imp 13585 89
imp 13586 89
imp 1966 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13310 13174
all 13596
all 13597
imp 13598 13369
imp 13599 89
imp 13600 89
imp 1966 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 713 13399
all 13610
all 13611
imp 13612 2066
imp 13613 89
imp 13614 89
imp 1966 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
+ 9559 542
= 184 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 13399
all 13629
all 13630
+ 949 142
s 13632
* 13633 5
s 13634
= 2328 13635
imp 13636 89
all 13637
imp 13638 89
* 1 13635
+ 13640 2326
= 17 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13639 13646
imp 13647 89
imp 13648 89
imp 13631 13649
imp 13650 89
imp 13651 89
imp 1966 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13623 13660
all 13661
all 13662
imp 13609 13663
* 5 9616
s 13665
+ 13666 1
= 13667 1976
imp 13668 89
all 13669
imp 13670 89
+ 1981 13665
= 142 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13671 13677
imp 13678 89
imp 355 13679
imp 713 13680
all 13681
all 13682
imp 13683 2066
imp 13684 89
imp 13685 89
imp 1966 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 2322 13680
all 13695
all 13696
imp 13697 2346
imp 13698 89
imp 13699 89
imp 1966 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13694 13708
all 13709
all 13710
imp 13527 13711
all 13712
spec 2363 542 3836
spec 13713 394 13714
spec 13664 127 13715
mp 13595 13716 3836
spec 13568 5 13717
spec 13513 1 13718
mp 13156 13719 3836
subst 13459 505 142 3836 13720
mp 13243 13432 13721
mp 13217 13722 3836
= 268 268
= 1620 761
imp 13725 89
spec 13726 1 3836
mp 13724 13727 4447
intro 13728
subst 2461 268 17 13723 13729
mp 1645 3836 13730
intro 13731
gen 13732
mp 13158 13193 13733
intro 13734
dne 13735
mp 272 3836 13736
intro 13737
gen 13738
mp 146 3836 13739
intro 13740
dne 13741
intro 13742
intro 13743
intro 13744
gen 13745
gen 13746
gen 13747
gen 13748
gen 13749
mp 2420 13142 13750
intro 13751
imp 12997 2184
imp 13753 89
imp 13754 89
imp 1966 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
+ 720 2078
= 184 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 2303
all 13769
all 13770
+ 542 591
s 13772
* 13773 5
s 13774
= 2328 13775
imp 13776 89
all 13777
imp 13778 89
* 1 13775
+ 13780 2326
= 17 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
imp 13788 89
imp 13771 13789
imp 13790 89
imp 13791 89
imp 1966 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13763 13800
all 13801
imp 2359 13802
all 13803
imp 1970 2215
all 13805
all 13806
imp 13807 2157
imp 13808 89
imp 13809 89
imp 1966 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
+ 549 0
= 184 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 2215
all 13824
all 13825
s 751
+ 13827 1
+ 394 0
s 13829
* 13830 5
s 13831
= 13828 13832
imp 13833 89
all 13834
imp 13835 89
* 1 13832
+ 13837 751
= 17 13838
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13836 13843
imp 13844 89
imp 13845 89
imp 13826 13846
imp 13847 89
imp 13848 89
imp 1966 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13818 13857
all 13858
ind 2359
+ 720 0
= 184 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 2303
all 13866
all 13867
+ 542 0
s 13869
* 13870 5
s 13871
= 695 13872
imp 13873 89
all 13874
imp 13875 89
* 1 13872
+ 13877 127
= 17 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13876 13883
imp 13884 89
imp 13885 89
imp 13868 13886
imp 13887 89
imp 13888 89
imp 1966 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 1970 2303
all 13898
all 13899
imp 13900 2157
imp 13901 89
imp 13902 89
imp 1966 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 1203
spec 2170 127 3836
spec 13912 1 13913
mp 13818 13914 3836
subst 1205 1 51 13915 3877
subst 1424 51 1 13916 3884
subst 9988 59 5 13917 9993
imp 541 2303
all 13919
all 13920
= 4892 12747
imp 13922 89
all 13923
imp 13924 89
+ 12752 394
= 17 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13925 13931
imp 13932 89
imp 13933 89
imp 13921 13934
imp 13935 89
imp 13936 89
imp 1966 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
subst 13945 17 8018 8460 3836
subst 13897 5 59 13918 13946
intro 13947
gen 13948
mp 13859 13860 13949
= 5 4065
imp 13951 89
imp 2454 13952
imp 13953 89
imp 13954 89
all 13955
= 184 2470
imp 13957 89
all 13958
imp 13959 89
imp 13960 2440
all 13961
all 13962
* 948 5
s 13964
= 695 13965
imp 13966 89
all 13967
imp 13968 89
* 1 13965
+ 13970 127
= 17 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 13969 13976
imp 13977 89
imp 13978 89
imp 13963 13979
imp 13980 89
imp 13981 89
imp 1966 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 12917 2540
imp 13991 89
imp 13992 89
imp 1966 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
= 5 6124
imp 14002 89
imp 14001 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 13990 14008
imp 2082 2692
all 14010
all 14011
imp 14012 2184
imp 14013 89
imp 14014 89
imp 1966 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
* 1 549
= 5 14024
imp 14025 89
imp 13473 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14023 14031
all 14032
spec 2256 142 3836
spec 14033 5 14034
spec 14009 1 14035
mp 13763 14036 3836
+ 896 2470
= 184 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 2440
all 14043
all 14044
s 3007
+ 14046 1
+ 549 593
s 14048
* 14049 5
s 14050
= 14047 14051
imp 14052 89
all 14053
imp 14054 89
* 1 14051
+ 14056 3007
= 17 14057
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 14055 14062
imp 14063 89
imp 14064 89
imp 14045 14065
imp 14066 89
imp 14067 89
imp 1966 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
+ 903 5232
= 184 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 2692
all 14082
all 14083
s 13764
* 14085 5
s 14086
= 695 14087
imp 14088 89
all 14089
imp 14090 89
* 1 14087
+ 14092 127
= 17 14093
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 14091 14098
imp 14099 89
imp 14100 89
imp 14084 14101
imp 14102 89
imp 14103 89
imp 1966 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
* 268 394
* 761 542
= 14114 1
* 127 4065
* 142 2126
= 14117 1620
subst 1399 5 4065 3836 7999
refl 14116
law 14120
subst 14118 4065 5 14119 14121
* 1 2086
= 1 14117
= 14117 1
* 2246 394
spec 4190 394 4192
= 14114 6124
refl 14113
law 14129
subst 14128 268 2246 4197 14130
= 1 14114
spec 4204 394 4205
subst 14132 14113 14116 14133 14130
subst 14125 14113 14126 14131 14134
subst 14125 14126 14123 14127 14135
subst 14124 14116 14123 14136 14121
subst 14115 14126 14123 14127 14131
subst 14115 14123 14116 14137 14138
subst 14115 14116 163 14122 14139
imp 541 2692
all 14141
all 14142
* 7490 896
s 14144
+ 14145 1
= 14146 12747
imp 14147 89
all 14148
imp 14149 89
+ 12752 14144
= 17 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14150 14156
imp 14157 89
imp 14158 89
imp 14143 14159
imp 14160 89
imp 14161 89
imp 1966 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
s 148
+ 142 183
s 6042
= 14173 1
+ 51 3428
+ 394 313
= 1 14176
= 14176 1
+ 142 10456
+ 51 127
+ 394 14180
= 14181 1
+ 51 148
+ 51 6042
= 14184 246
refl 14183
law 14186
subst 14185 148 3428 6195 14187
+ 394 246
+ 51 2518
= 14189 14190
+ 542 8
+ 5 2669
= 14192 14193
all 14194
spec 34 142 3836
spec 14195 51 14196
spec 14191 17 14197
subst 14182 14183 14175 14188 14198
= 14176 2518
= 313 1
spec 8139 51 8140
= 3749 1
s 8028
= 14204 208
refl 10527
law 14206
subst 14205 8018 17 8020 14207
addS 17 0
law 14209
subst 14203 10527 183 14208 14210
refl 3746
law 14212
subst 5480 3746 183 14211 14213
subst 14201 3746 10456 14202 14214
refl 14172
law 14216
subst 14200 183 10456 14215 14217
subst 14178 14179 14175 14199 14218
subst 14177 14172 14175 14219 14217
+ 3428 51
+ 6225 51
= 14222 1
+ 51 142
+ 17 14224
+ 127 246
+ 51 128
= 14226 14227
spec 6095 51 6096
spec 14228 142 14229
+ 17 5482
+ 127 5511
= 14232 128
spec 6193 51 6194
refl 14231
law 14235
subst 14233 5482 14224 14234 14236
spec 6243 51 6244
subst 14223 14231 14225 14237 14238
subst 14223 14225 14175 14230 14239
s 3428
= 1 14222
+ 3428 0
s 14243
+ 6225 0
s 14245
= 14246 208
add0 3428
law 14248
refl 14244
law 14250
subst 14247 14243 3428 14249 14251
addS 3428 0
law 14253
subst 14223 14244 14241 14252 14254
refl 14221
law 14256
subst 14242 14221 14241 14255 14257
= 14173 208
refl 14171
law 14260
subst 14259 148 3428 6195 14261
subst 14174 14241 14221 14258 14262
subst 14174 14221 14175 14240 14263
subst 14174 14175 14172 14220 14264
+ 896 549
= 184 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 2440
all 14271
all 14272
+ 549 394
s 14274
* 14275 5
s 14276
= 13219 14277
imp 14278 89
all 14279
imp 14280 89
* 1 14277
+ 14282 7478
= 17 14283
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 14281 14288
imp 14289 89
imp 14290 89
imp 14273 14291
imp 14292 89
imp 14293 89
imp 1966 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
+ 903 720
= 184 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 2692
all 14308
all 14309
s 2318
* 14311 5
s 14312
= 695 14313
imp 14314 89
all 14315
imp 14316 89
* 1 14313
+ 14318 127
= 17 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14317 14324
imp 14325 89
imp 14326 89
imp 14310 14327
imp 14328 89
imp 14329 89
imp 1966 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
s 14303
= 184 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 2692
all 14344
all 14345
* 127 896
s 14347
+ 14348 1
s 14311
* 14350 5
s 14351
= 14349 14352
imp 14353 89
all 14354
imp 14355 89
* 1 14352
+ 14357 14347
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14356 14363
imp 14364 89
imp 14365 89
imp 14346 14366
imp 14367 89
imp 14368 89
imp 1966 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14338 14377
imp 2082 13174
all 14379
all 14380
* 127 903
s 14382
+ 14383 1
= 14384 2091
imp 14385 89
all 14386
imp 14387 89
+ 2096 14382
= 17 14389
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
imp 14388 14394
imp 14395 89
imp 14396 89
imp 14381 14397
imp 14398 89
imp 14399 89
imp 1966 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 13188 14408
all 14409
spec 2119 394 3836
spec 14410 148 14411
spec 14378 268 14412
= 13483 14313
imp 14414 89
all 14415
imp 14416 89
+ 14318 6308
= 17 14418
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 14417 14423
imp 14424 89
imp 14425 89
imp 14310 14426
imp 14427 89
imp 14428 89
imp 1966 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14001 14437
spec 14438 1 3836
mp 2454 14439 3836
mp 14302 14413 14440
subst 14170 14171 14172 14265 14441
subst 14112 14113 163 14140 14442
intro 14443
mp 13951 3836 3836
intro 14445
intro 14446
mp 13953 3836 14447
intro 14448
dne 14449
mp 13951 14444 14450
intro 14451
mp 2454 3836 3836
intro 14453
intro 14454
mp 13953 3836 14455
intro 14456
dne 14457
mp 2454 14452 14458
intro 14459
mp 13954 14460 3836
mp 14076 3836 14461
intro 14462
gen 14463
mp 13956 14037 14464
intro 14465
dne 14466
intro 14467
gen 14468
intro 14469
gen 14470
mp 13804 13950 14471
intro 14472
gen 14473
gen 14474
gen 14475
mp 2364 13752 14476
intro 14477
imp 13960 2215
all 14479
all 14480
= 592 13965
imp 14482 89
all 14483
imp 14484 89
+ 13970 142
= 17 14486
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 14485 14491
imp 14492 89
imp 14493 89
imp 14481 14494
imp 14495 89
imp 14496 89
imp 1966 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14481 13979
imp 14506 89
imp 14507 89
imp 1966 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 119
imp 14505 14517
all 14518
all 14519
imp 2285 14520
all 14521
imp 1970 2062
all 14523
all 14524
= 592 1953
imp 14526 89
all 14527
imp 14528 89
+ 1958 142
= 17 14530
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 14529 14535
imp 14536 89
imp 14537 89
imp 14525 14538
imp 14539 89
imp 14540 89
imp 1966 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 14525 2157
imp 14550 89
imp 14551 89
imp 1966 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 119
imp 14549 14561
all 14562
all 14563
ind 2285
imp 13818 1203
spec 2170 17 3836
spec 14566 1 14567
mp 14560 14568 3836
subst 1205 1 51 14569 3877
spec 14566 5 14567
mp 14549 14571 3836
subst 768 51 1 14570 14572
intro 14573
intro 14574
gen 14575
gen 14576
mp 14564 14565 14577
= 17 4095
imp 14579 89
imp 12891 14580
imp 14581 89
imp 14582 89
all 14583
= 184 5232
imp 14585 89
all 14586
imp 14587 89
imp 14588 2303
all 14589
all 14590
* 9552 5
s 14592
= 695 14593
imp 14594 89
all 14595
imp 14596 89
* 1 14593
+ 14598 127
= 17 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14597 14604
imp 14605 89
imp 14606 89
imp 14591 14607
imp 14608 89
imp 14609 89
imp 1966 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 2497 13952
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 14618 14623
imp 2082 2440
all 14625
all 14626
imp 14627 2184
imp 14628 89
imp 14629 89
imp 1966 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 2751 14003
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14638 14643
all 14644
spec 2256 127 3836
spec 14645 17 14646
spec 14624 5 14647
mp 14505 14648 3836
= 17 4065
imp 14650 89
imp 2497 14651
imp 14652 89
imp 14653 89
all 14654
= 592 14593
imp 14656 89
all 14657
imp 14658 89
+ 14598 142
= 17 14660
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 14659 14665
imp 14666 89
imp 14667 89
imp 14591 14668
imp 14669 89
imp 14670 89
imp 1966 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
= 184 11822
imp 14680 89
all 14681
imp 14682 89
imp 14683 2440
all 14684
all 14685
* 10825 5
s 14687
= 695 14688
imp 14689 89
all 14690
imp 14691 89
* 1 14688
+ 14693 127
= 17 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14692 14699
imp 14700 89
imp 14701 89
imp 14686 14702
imp 14703 89
imp 14704 89
imp 1966 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 13571 13292
imp 14714 89
imp 14715 89
imp 1966 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 14003
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14713 14729
spec 14033 127 14034
spec 14730 5 14731
mp 14679 14732 3836
= 6185 1
mp 14650 3836 3836
intro 14735
intro 14736
mp 14652 3836 14737
intro 14738
dne 14739
subst 1501 17 4065 14740 3917
= 6185 6124
= 592 2472
imp 14743 89
all 14744
imp 14745 89
+ 2477 142
= 17 14747
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14746 14752
imp 14753 89
imp 14754 89
imp 2469 14755
imp 14756 89
imp 14757 89
imp 1966 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
= 4892 13254
imp 14767 89
all 14768
imp 14769 89
+ 13259 394
= 17 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 14770 14776
imp 14777 89
imp 14778 89
imp 13571 14779
imp 14780 89
imp 14781 89
imp 1966 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14724 768
imp 14790 14791
imp 13598 13345
imp 14793 89
imp 14794 89
imp 1966 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 13609 119
imp 14803 14804
all 14805
spec 14806 5 3836
spec 14792 1 14807
= 127 1971
imp 14809 89
imp 14766 14810
mp 14766 3836 3836
intro 14812
intro 14813
mp 14811 3836 14814
intro 14815
dne 14816
mp 14766 14808 14817
mp 2497 3836 3836
intro 14819
intro 14820
mp 14652 3836 14821
intro 14822
dne 14823
mp 2497 14818 14824
refl 1971
law 14826
subst 14742 5 1 14825 14827
subst 14734 4065 17 14741 14828
mp 14809 3836 3836
intro 14830
intro 14831
mp 14811 3836 14832
intro 14833
dne 14834
subst 3909 1971 17 14829 14835
mp 4593 3836 14836
intro 14837
gen 14838
mp 14655 14733 14839
intro 14840
dne 14841
mp 37 3836 14842
intro 14843
gen 14844
mp 14584 14649 14845
intro 14846
dne 14847
intro 14848
intro 14849
gen 14850
gen 14851
intro 14852
gen 14853
mp 14522 14578 14854
gen 14855
mp 2287 14478 14856
intro 14857
imp 14584 89
= 127 4065
imp 14860 89
imp 2497 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
s 5078
= 7 14867
imp 14868 89
all 14869
imp 14870 89
* 1 14867
+ 14872 5
= 127 14873
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 14871 14878
imp 14879 89
imp 14880 89
all 14881
= 394 348
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 337 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
all 14892
spec 365 5 3836
spec 14893 1 14894
spec 363 127 14895
= 142 6124
imp 14897 89
imp 14724 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
spec 14901 1 3836
= 142 1959
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 1957 14909
imp 14910 89
= 542 348
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 337 14916
imp 14917 89
= 542 2295
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 2294 14923
imp 14924 89
imp 14918 14925
imp 2368 14926
all 14927
all 14928
= 184 2373
imp 14930 89
all 14931
imp 14932 89
+ 2378 17
= 142 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14933 14939
imp 14940 89
imp 14941 89
imp 14929 14942
imp 14943 89
imp 14944 89
imp 14911 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
spec 2495 17 3836
s 3907
= 846 14952
imp 14953 89
all 14954
imp 14955 89
* 1 14952
+ 14957 51
= 127 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14956 14963
imp 14964 89
* 1974 142
s 14966
= 2202 14967
imp 14968 89
all 14969
imp 14970 89
* 1 14967
+ 14972 2200
= 394 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14971 14978
imp 14979 89
imp 2036 14980
imp 2199 14981
all 14982
all 14983
imp 14984 14881
imp 14985 89
imp 14986 89
imp 14965 14987
imp 14988 89
spec 14948 5 3836
mp 14965 3836 3836
= 695 5232
imp 14992 89
all 14993
imp 14994 89
= 7 414
imp 14996 89
all 14997
imp 14998 89
* 1 414
+ 15000 5
= 542 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 14999 15006
imp 15007 89
* 1072 394
s 15009
= 2290 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 2288
= 542 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
imp 15008 15023
imp 14995 15024
* 1974 542
s 15026
= 2427 15027
imp 15028 89
all 15029
imp 15030 89
* 1 15027
+ 15032 2425
= 549 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
imp 558 15040
imp 14683 15041
all 15042
spec 15043 5 3836
spec 15025 1 15044
imp 11198 5026
imp 4638 15046
spec 8133 542 8134
spec 15047 2078 15048
mp 2199 15049 3836
mp 11179 15050 12102
mp 13960 15045 15051
mp 2036 15052 3836
intro 15053
intro 15054
gen 15055
gen 15056
mp 14984 3836 15057
mp 14880 15058 3836
intro 15059
mp 14986 14991 15060
intro 15061
mp 14989 14990 15062
intro 15063
mp 14950 14951 15064
intro 15065
mp 2497 3836 15066
* 948 17
s 15068
= 2128 15069
imp 15070 89
all 15071
imp 15072 89
* 1 15069
+ 15074 2126
= 127 15075
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 15073 15080
imp 15081 89
= 592 15069
imp 15083 89
all 15084
imp 15085 89
+ 15074 142
= 127 15087
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 15086 15092
imp 15093 89
* 9552 127
s 15095
= 4892 15096
imp 15097 89
all 15098
imp 15099 89
* 1 15096
+ 15101 394
= 142 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15100 15107
imp 15108 89
= 7 15096
imp 15110 89
all 15111
imp 15112 89
+ 15101 5
= 142 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15113 15119
imp 15120 89
imp 15121 3909
imp 15109 15122
* 10825 142
s 15124
= 184 15125
imp 15126 89
all 15127
imp 15128 89
* 1 15125
+ 15130 17
= 394 15131
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 15129 15136
imp 15137 89
= 7 15125
imp 15139 89
all 15140
imp 15141 89
+ 15130 5
= 394 15143
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 15142 15148
imp 15149 89
imp 15150 119
imp 15138 15151
all 15152
= 184 414
imp 15154 89
all 15155
imp 15156 89
+ 15000 17
= 542 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15157 15163
imp 15164 89
imp 15008 119
imp 15165 15166
all 15167
all 15168
= 549 492
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 490 15174
imp 15175 89
= 549 647
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 646 15181
imp 15182 89
imp 15183 119
imp 15176 15184
all 15185
all 15186
all 15187
spec 660 17 3836
spec 15188 5 15189
spec 15169 591 15190
spec 15153 127 15191
spec 15123 4065 15192
mp 15094 15193 3836
s 5097
= 7 15195
imp 15196 89
all 15197
imp 15198 89
* 1 15195
+ 15200 5
= 142 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15199 15206
imp 15207 89
= 2049 15096
imp 15209 89
all 15210
imp 15211 89
+ 15101 2047
= 142 15213
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 15212 15218
imp 15219 89
imp 15208 15220
imp 5339 15221
imp 13960 14981
all 15223
spec 15224 142 3836
spec 15222 1 15225
mp 5335 15226 5378
mp 14880 15227 3836
mp 15082 15194 15228
mp 14860 15067 15229
intro 15230
mp 14863 14904 15231
intro 15232
mp 14903 3836 15233
intro 15234
gen 15235
mp 14882 14896 15236
intro 15237
dne 15238
intro 15239
mp 2183 3836 3836
intro 15241
intro 15242
mp 2185 3836 15243
intro 15244
dne 15245
mp 2183 15240 15246
intro 15247
mp 2085 3836 3836
intro 15249
intro 15250
mp 2185 3836 15251
intro 15252
dne 15253
mp 2085 15248 15254
intro 15255
mp 2186 3836 3836
intro 15257
intro 15258
mp 2188 3836 15259
intro 15260
dne 15261
mp 2186 15256 15262
intro 15263
mp 1966 3836 3836
intro 15265
intro 15266
mp 2188 3836 15267
intro 15268
dne 15269
mp 1966 15264 15270
intro 15271
mp 2189 15272 3836
mp 14866 3836 15273
intro 15274
gen 15275
mp 2191 3836 15276
intro 15277
dne 15278
mp 14859 3836 15279
intro 15280
gen 15281
mp 2194 3836 15282
intro 15283
dne 15284
intro 15285
gen 15286
gen 15287
gen 15288
mp 2257 14858 15289
intro 15290
= 592 14952
imp 15292 89
all 15293
imp 15294 89
+ 14957 142
= 127 15296
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
imp 15295 15301
imp 15302 89
= 7 14952
imp 15304 89
all 15305
imp 15306 89
+ 14957 5
= 127 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 15307 15313
imp 15314 89
imp 15315 4628
imp 15303 15316
s 3910
= 184 15318
imp 15319 89
all 15320
imp 15321 89
* 1 15318
+ 15323 17
= 142 15324
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 15322 15329
imp 15330 89
= 7 15318
imp 15332 89
all 15333
imp 15334 89
+ 15323 5
= 142 15336
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 15335 15341
imp 15342 89
imp 15343 119
imp 15331 15344
all 15345
= 542 492
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 490 15351
imp 15352 89
= 542 647
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 646 15358
imp 15359 89
imp 15360 119
imp 15353 15361
all 15362
all 15363
all 15364
spec 660 5 3836
spec 15365 1 15366
spec 658 0 15367
spec 15346 17 15368
spec 15317 51 15369
mp 2156 15370 3836
mp 1966 15371 3836
intro 15372
mp 2156 3836 3836
intro 15374
intro 15375
mp 2158 3836 15376
intro 15377
dne 15378
mp 2156 15373 15379
intro 15380
mp 2144 3836 3836
intro 15382
intro 15383
mp 2158 3836 15384
intro 15385
dne 15386
mp 2144 15381 15387
intro 15388
mp 2159 3836 3836
intro 15390
intro 15391
mp 2161 3836 15392
intro 15393
dne 15394
mp 2159 15389 15395
intro 15396
mp 2161 3836 15267
intro 15398
dne 15399
mp 1966 15397 15400
intro 15401
mp 2162 15402 3836
mp 3284 3836 15403
intro 15404
gen 15405
mp 2164 3836 15406
intro 15407
dne 15408
mp 1201 3836 15409
intro 15410
gen 15411
mp 2167 3836 15412
intro 15413
dne 15414
intro 15415
gen 15416
gen 15417
mp 2171 15291 15418
intro 15419
imp 2195 89
all 15421
imp 15422 89
imp 2123 15423
all 15424
imp 2168 89
all 15426
imp 15427 89
ind 2123
spec 15426 51 3836
mp 2005 15430 13137
intro 15431
mp 15428 15429 15432
imp 14516 89
all 15434
imp 15435 89
spec 15434 2552 3836
= 12969 13965
imp 15438 89
all 15439
imp 15440 89
+ 13970 12967
= 17 15442
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 15441 15447
imp 15448 89
imp 15449 89
imp 14481 15450
imp 15451 89
imp 15452 89
imp 1966 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 2245 15461
spec 13025 5 13026
spec 15462 1 15463
mp 2077 15464 3836
mp 2116 15437 15465
intro 15466
mp 15436 3836 15467
intro 15468
gen 15469
mp 2122 3836 15470
intro 15471
dne 15472
intro 15473
gen 15474
mp 15425 15433 15475
gen 15476
mp 2125 15420 15477
intro 15478
* 142 542
s 15480
+ 15481 1
= 15482 13965
imp 15483 89
all 15484
imp 15485 89
+ 13970 15480
= 17 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15486 15492
imp 15493 89
imp 15494 89
imp 14481 15495
imp 15496 89
imp 15497 89
imp 1966 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
* 394 549
s 15507
+ 15508 1
= 15509 14593
imp 15510 89
all 15511
imp 15512 89
+ 14598 15507
= 17 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15513 15519
imp 15520 89
imp 15521 89
imp 14591 15522
imp 15523 89
imp 15524 89
imp 1966 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
imp 1041 355
imp 14588 15534
all 15535
all 15536
imp 15537 89
imp 15521 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 558 355
imp 14683 15546
all 15547
all 15548
imp 15549 89
imp 14701 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
= 896 722
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 719 15563
imp 15564 89
imp 15565 355
imp 713 15566
all 15567
all 15568
imp 15569 89
imp 709 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
all 15578
all 15579
spec 745 5 3836
spec 15580 1 15581
spec 743 313 15582
spec 15558 945 15583
* 542 720
s 15585
+ 15586 1
= 15587 14688
imp 15588 89
all 15589
imp 15590 89
+ 14693 15585
= 17 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15591 15597
imp 15598 89
imp 15599 89
imp 14686 15600
imp 15601 89
imp 15602 89
imp 1966 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
s 903
= 184 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 2692
all 15617
all 15618
* 549 896
s 15620
+ 15621 1
* 10855 5
s 15623
= 15622 15624
imp 15625 89
all 15626
imp 15627 89
* 1 15624
+ 15629 15620
= 17 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15628 15635
imp 15636 89
imp 15637 89
imp 15619 15638
imp 15639 89
imp 15640 89
imp 1966 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
= 127 1959
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 1957 15654
imp 15655 89
= 394 2432
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 2431 15661
imp 15662 89
imp 14889 15663
imp 14683 15664
all 15665
all 15666
= 127 15592
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15591 15672
imp 15673 89
imp 15674 89
imp 15667 15675
imp 15676 89
imp 15677 89
imp 15656 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
spec 15647 5 3836
spec 15681 1 3836
= 846 15318
imp 15686 89
all 15687
imp 15688 89
+ 15323 51
= 142 15690
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 15689 15695
imp 15696 89
= 246 2078
imp 15698 89
all 15699
imp 15700 89
= 246 2470
imp 15702 89
all 15703
imp 15704 89
= 7 863
imp 15706 89
all 15707
imp 15708 89
+ 868 5
= 394 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 15709 15715
imp 15716 89
imp 15717 15315
imp 15705 15718
spec 15536 0 3836
spec 15719 51 15720
spec 250 394 3836
mp 15701 15721 15722
mp 15697 15723 3836
mp 1966 3836 15724
= 5 549
imp 15726 89
* 1974 394
s 15728
= 2290 15729
imp 15730 89
all 15731
imp 15732 89
* 1 15729
+ 15734 2288
= 542 15735
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
imp 15733 15740
imp 15741 89
+ 1974 1
= 15743 5232
imp 15744 89
all 15745
imp 15746 89
= 1273 11822
imp 15748 89
all 15749
imp 15750 89
* 1072 542
s 15752
= 7 15753
imp 15754 89
all 15755
imp 15756 89
* 1 15753
+ 15758 5
= 549 15759
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
imp 15757 15764
imp 15765 89
* 1072 142
s 15767
= 7 15768
imp 15769 89
all 15770
imp 15771 89
* 1 15768
+ 15773 5
= 394 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15772 15779
imp 15780 89
imp 15766 15781
imp 15751 15782
* 1 720
imp 729 1041
imp 15616 15785
all 15786
spec 15787 6 3836
spec 15783 15784 15788
= 1273 6
imp 15790 89
all 15791
imp 15792 89
imp 5026 15793
spec 190 6 3836
spec 15794 549 15795
mp 2368 15796 3836
mp 15747 15789 15797
= 2427 15753
imp 15799 89
all 15800
imp 15801 89
+ 15758 2425
= 549 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 15802 15808
imp 15809 89
imp 1068 15810
imp 4665 15811
= 2679 10658
imp 15813 89
all 15814
imp 15815 89
+ 10663 2677
= 720 15817
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
imp 15816 15822
imp 15823 89
imp 729 15824
imp 13247 15825
all 15826
spec 15827 5 3836
spec 15812 1 15828
mp 2368 15829 3836
all 15787
s 949
= 184 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 2022
all 15837
all 15838
= 695 11822
imp 15840 89
all 15841
imp 15842 89
imp 654 1068
imp 15843 15844
imp 15839 15845
s 956
= 184 15847
imp 15848 89
all 15849
imp 15850 89
imp 9271 729
imp 15851 15852
all 15853
all 15854
imp 1041 729
imp 15616 15856
imp 15855 15857
all 15858
imp 9197 2021
imp 541 15860
all 15861
all 15862
imp 558 2021
imp 2029 15864
imp 15863 15865
all 15866
all 15867
= 903 551
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 548 15873
imp 15874 89
imp 10760 15875
imp 541 15876
all 15877
all 15878
= 720 673
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 671 15884
imp 15885 89
imp 15886 9271
imp 2029 15887
imp 15879 15888
all 15889
all 15890
all 15891
imp 11161 558
imp 541 15893
all 15894
all 15895
imp 2036 9197
imp 2029 15897
imp 15896 15898
all 15899
all 15900
all 15901
all 15902
= 9590 2014
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 2012 15908
imp 15909 89
imp 15910 558
imp 541 15911
all 15912
all 15913
= 956 551
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 548 15919
imp 15920 89
imp 2036 15921
imp 2029 15922
imp 15914 15923
all 15924
all 15925
all 15926
all 15927
all 15928
spec 2045 394 3836
spec 15929 142 15930
spec 15903 127 15931
spec 15892 17 15932
spec 15868 2470 15933
spec 15859 5 15934
spec 15846 1 15935
mp 15831 15936 3836
mp 14588 15937 3836
mp 355 15938 3836
mp 1041 15830 15939
mp 15742 15798 15940
intro 15941
= 25 720
imp 15943 89
all 15944
imp 15945 89
imp 769 5026
imp 136 15947
spec 225 5 3836
spec 15948 549 15949
= 695 6
imp 15951 89
all 15952
imp 15953 89
imp 15954 136
spec 282 5 3836
spec 15955 549 15956
mp 14588 15957 3836
mp 15946 15950 15958
mp 15727 15959 3836
mp 2368 15942 15960
mp 2302 3836 15961
intro 15962
* 17 903
s 15964
+ 15965 1
s 6
* 15967 142
s 15968
= 15966 15969
imp 15970 89
all 15971
imp 15972 89
* 1 15969
+ 15974 15964
= 394 15975
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 15973 15980
imp 15981 89
subst 1399 5 549 3836 7999
* 11823 142
s 15984
= 2427 15985
imp 15986 89
all 15987
imp 15988 89
* 1 15985
+ 15990 2425
= 394 15991
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 15989 15996
imp 15997 89
* 5232 127
s 15999
= 7 16000
imp 16001 89
all 16002
imp 16003 89
* 1 16000
+ 16005 5
= 142 16006
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
imp 16004 16011
imp 16012 89
= 4957 16000
imp 16014 89
all 16015
imp 16016 89
+ 16005 549
= 142 16018
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 16017 16023
imp 16024 89
* 11822 142
s 16026
= 5359 16027
imp 16028 89
all 16029
imp 16030 89
* 1 16027
+ 16032 720
= 394 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16031 16038
imp 16039 89
= 7 16027
imp 16041 89
all 16042
imp 16043 89
+ 16032 5
= 394 16045
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
imp 16044 16050
imp 16051 89
imp 16052 4990
imp 16040 16053
* 15612 394
s 16055
= 184 16056
imp 16057 89
all 16058
imp 16059 89
* 1 16056
+ 16061 17
= 542 16062
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 16060 16067
imp 16068 89
= 7 16056
imp 16070 89
all 16071
imp 16072 89
+ 16061 5
= 542 16074
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
imp 16073 16079
imp 16080 89
imp 16081 119
imp 16069 16082
all 16083
imp 1068 119
imp 891 16085
all 16086
all 16087
= 720 492
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 490 16093
imp 16094 89
= 720 647
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 646 16100
imp 16101 89
imp 16102 119
imp 16095 16103
all 16104
all 16105
all 16106
spec 660 127 3836
spec 16107 17 16108
spec 16088 549 16109
spec 16084 542 16110
spec 16054 1 16111
s 5233
= 4957 16113
imp 16114 89
all 16115
imp 16116 89
* 1 16113
+ 16118 549
= 542 16119
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
imp 16117 16124
imp 16125 89
= 5359 5232
imp 16127 89
all 16128
imp 16129 89
+ 11822 1
= 16131 11822
imp 16132 89
all 16133
imp 16134 89
* 11822 542
s 16136
= 7 16137
imp 16138 89
all 16139
imp 16140 89
* 1 16137
+ 16142 5
= 549 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16141 16148
imp 16149 89
imp 16150 16052
imp 16135 16151
spec 15787 549 3836
spec 16152 542 16153
spec 107 2470 3836
mp 16130 16154 16155
mp 16126 16156 3836
mp 16025 16112 16157
= 184 455
imp 16159 89
all 16160
imp 16161 89
* 1 455
+ 16163 17
= 394 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16162 16169
imp 16170 89
subst 16171 5 549 3836 3836
mp 16013 16158 16172
subst 15998 542 1 16173 3836
subst 15982 549 5 15983 16174
mp 2302 3836 16175
intro 16176
mp 15727 15963 16177
intro 16178
dne 16179
intro 16180
intro 16181
gen 16182
gen 16183
mp 14591 3836 16184
mp 15521 16185 3836
intro 16186
mp 15524 15725 16187
intro 16188
mp 15527 15685 16189
intro 16190
mp 15683 15684 16191
intro 16192
intro 16193
mp 15537 3836 3836
intro 16195
intro 16196
mp 15539 3836 16197
intro 16198
dne 16199
mp 15537 16194 16200
intro 16201
mp 15521 3836 3836
intro 16203
intro 16204
mp 15539 3836 16205
intro 16206
dne 16207
mp 15521 16202 16208
intro 16209
mp 15540 16210 3836
mp 15649 3836 16211
intro 16212
gen 16213
mp 15542 3836 16214
intro 16215
dne 16216
mp 15611 3836 16217
intro 16218
gen 16219
mp 15545 15584 16220
intro 16221
dne 16222
intro 16223
mp 709 3836 3836
intro 16225
intro 16226
mp 2067 3836 16227
intro 16228
dne 16229
mp 709 16224 16230
intro 16231
mp 2065 3836 3836
intro 16233
intro 16234
mp 2067 3836 16235
intro 16236
dne 16237
mp 2065 16232 16238
intro 16239
mp 2068 3836 3836
intro 16241
intro 16242
mp 2070 3836 16243
intro 16244
dne 16245
mp 2068 16240 16246
intro 16247
mp 2070 3836 15267
intro 16249
dne 16250
mp 1966 16248 16251
intro 16252
mp 2071 16253 3836
mp 15533 3836 16254
intro 16255
gen 16256
mp 2073 3836 16257
intro 16258
dne 16259
mp 15506 3836 16260
intro 16261
gen 16262
mp 2076 3836 16263
intro 16264
dne 16265
intro 16266
gen 16267
gen 16268
gen 16269
mp 2120 15479 16270
intro 16271
imp 927 89
all 16273
imp 2021 89
all 16275
imp 16276 89
= 903 348
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 337 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
all 16287
spec 365 542 3836
spec 16288 394 16289
spec 16277 5 16290
= 184 914
imp 16292 89
all 16293
imp 16294 89
+ 919 17
= 720 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16295 16301
imp 16302 89
= 7 2845
imp 16304 89
all 16305
imp 16306 89
+ 2850 5
= 549 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16307 16313
imp 16314 89
imp 16315 119
imp 2858 16316
* 593 549
s 16318
= 184 16319
imp 16320 89
all 16321
imp 16322 89
* 1 16319
+ 16324 17
= 720 16325
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16323 16330
imp 16331 89
= 7 16319
imp 16333 89
all 16334
imp 16335 89
+ 16324 5
= 720 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16336 16342
imp 16343 89
imp 16344 119
imp 16332 16345
all 16346
= 7 1043
imp 16348 89
all 16349
imp 16350 89
+ 1048 5
= 896 16352
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 16351 16357
imp 16358 89
imp 16359 119
imp 1056 16360
all 16361
all 16362
= 903 492
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 490 16368
imp 16369 89
= 903 647
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 646 16375
imp 16376 89
imp 16377 119
imp 16370 16378
all 16379
all 16380
all 16381
spec 660 394 3836
spec 16382 142 16383
spec 16363 17 16384
spec 16347 1 16385
spec 16317 5 16386
imp 9254 16315
imp 7450 16388
imp 713 15852
all 16390
spec 16391 17 3836
spec 16389 1 16392
mp 7147 16393 3836
mp 927 16394 3836
mp 15008 16387 16395
mp 15165 16396 3836
subst 9254 1 5 16397 3836
mp 16303 3836 16398
intro 16399
gen 16400
mp 16274 16291 16401
intro 16402
dne 16403
intro 16404
intro 16405
intro 16406
gen 16407
gen 16408
gen 16409
gen 16410
gen 16411
gen 16412
gen 16413
mp 2046 16272 16414
intro 16415
imp 393 298
imp 259 16417
all 16418
= 8352 5
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16419 16424
imp 16425 89
imp 16426 89
imp 259 16427
imp 16428 89
imp 16429 89
all 16430
+ 542 127
+ 16432 1
= 16433 5
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 301 16438
imp 16439 89
imp 16440 89
imp 259 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
spec 311 128 3836
spec 16446 5 16447
imp 2021 355
imp 2199 16449
all 16450
all 16451
imp 16452 89
imp 2269 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 729 680
imp 713 16462
all 16463
all 16464
imp 16465 89
all 16466
= 8 394
imp 16468 89
all 16469
imp 16470 89
imp 16471 298
imp 259 16472
all 16473
imp 2021 680
imp 2199 16475
all 16476
all 16477
imp 16478 89
all 16479
imp 16480 89
imp 4856 16481
imp 16474 16482
imp 259 16483
imp 9271 680
imp 541 16485
all 16486
all 16487
imp 16488 89
all 16489
imp 16490 89
imp 11187 16491
imp 301 16492
imp 259 16493
all 16494
= 949 551
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 548 16500
imp 16501 89
imp 16502 680
imp 541 16503
all 16504
all 16505
imp 16506 89
all 16507
imp 16508 89
imp 11198 16509
imp 301 16510
imp 259 16511
all 16512
all 16513
spec 693 142 3836
spec 16514 127 16515
spec 16495 17 16516
spec 16484 1 16517
mp 259 16518 3836
mp 16419 16519 3836
= 2518 5799
imp 16521 89
all 16522
imp 16523 89
= 2669 16432
imp 16525 89
all 16526
imp 16527 89
imp 16437 4856
imp 16528 16529
= 11175 17
imp 16531 89
all 16532
imp 16533 89
imp 123 11187
imp 16534 16535
all 16536
spec 140 142 3836
spec 16537 6113 16538
spec 16530 1 16539
= 6113 6113
spec 16522 5 3836
refl 6113
law 16543
mp 16541 16542 16544
intro 16545
mp 16524 16540 16546
mp 16423 16547 3836
mp 8341 16520 16548
= 4892 2373
imp 16550 89
all 16551
imp 16552 89
+ 2378 394
= 17 16554
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16553 16559
imp 16560 89
imp 9271 355
imp 2368 16562
all 16563
all 16564
imp 16565 89
imp 16561 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
* 593 127
s 16575
= 592 16576
imp 16577 89
all 16578
imp 16579 89
* 1 16576
+ 16581 142
= 5 16582
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 16580 16587
imp 16588 89
= 142 1034
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 1032 16594
imp 16595 89
= 127 1034
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 1032 16601
imp 16602 89
imp 16596 16603
imp 2199 16604
all 16605
all 16606
imp 16607 89
imp 16589 16608
imp 16609 89
imp 16610 89
all 16611
imp 16471 446
imp 259 16613
all 16614
imp 4860 527
imp 259 16616
all 16617
* 2078 142
s 16619
= 184 16620
imp 16621 89
all 16622
imp 16623 89
* 1 16620
+ 16625 17
= 5 16626
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
imp 16624 16631
imp 16632 89
= 394 551
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 548 16638
imp 16639 89
imp 16640 565
imp 2368 16641
all 16642
all 16643
imp 16644 89
imp 16633 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 294 16650
imp 16618 16651
imp 523 16652
imp 294 398
imp 259 16654
all 16655
= 5 15158
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 15157 16661
imp 16662 89
= 542 722
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 719 16668
imp 16669 89
= 127 722
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 719 16675
imp 16676 89
imp 16670 16677
imp 541 16678
all 16679
all 16680
imp 16681 89
imp 16663 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 393 16687
imp 16656 16688
imp 389 16689
all 16690
spec 581 1 3836
spec 580 5 16692
spec 16691 127 16693
spec 16653 17 16694
mp 255 16695 3836
mp 16615 16696 3836
= 16433 17
imp 16698 89
all 16699
imp 16700 89
= 128 16432
imp 16702 89
all 16703
imp 16704 89
+ 549 142
= 143 16706
imp 16707 89
all 16708
imp 16709 89
+ 16706 1
= 16711 5
imp 16712 89
all 16713
imp 16714 89
imp 16715 665
imp 16710 16716
= 2518 17
imp 16718 89
all 16719
imp 16720 89
imp 123 8341
imp 16721 16722
all 16723
spec 140 17 3836
spec 16724 5799 16725
spec 16717 5 16726
= 8238 5799
spec 16703 394 3836
spec 8139 394 8140
mp 16728 16729 16730
intro 16731
mp 16705 16727 16732
mp 16701 16733 3836
mp 132 16697 16734
= 4944 2472
imp 16736 89
all 16737
imp 16738 89
+ 2477 542
= 17 16740
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 16739 16745
imp 16746 89
imp 9197 355
imp 2466 16748
all 16749
all 16750
imp 16751 89
imp 16747 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
all 16758
imp 16759 89
spec 16758 1 3836
imp 2021 16603
imp 2199 16762
all 16763
all 16764
imp 16765 89
imp 16589 16766
imp 16767 89
spec 16569 17 3836
mp 16589 3836 3836
= 394 1061
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 1060 16775
imp 16776 89
= 142 1061
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 1060 16782
imp 16783 89
imp 16777 16784
imp 4638 16785
= 394 722
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 719 16791
imp 16792 89
imp 16670 16793
imp 2466 16794
all 16795
spec 16796 5 3836
spec 16786 1 16797
mp 2199 16798 3836
imp 9180 16777
imp 4638 16800
imp 9197 16670
imp 2466 16802
all 16803
spec 16804 5 3836
spec 16801 1 16805
mp 2199 16806 3836
mp 2021 16807 3836
mp 16596 16799 16808
intro 16809
intro 16810
gen 16811
gen 16812
mp 16765 16770 16813
intro 16814
mp 16768 16769 16815
intro 16816
mp 16571 16761 16817
intro 16818
intro 16819
mp 16607 3836 3836
intro 16821
intro 16822
mp 16609 3836 16823
intro 16824
dne 16825
mp 16607 16820 16826
intro 16827
intro 16770
intro 16829
mp 16609 3836 16830
intro 16831
dne 16832
mp 16589 16828 16833
intro 16834
mp 16610 16835 3836
mp 16760 3836 16836
intro 16837
gen 16838
mp 16612 16735 16839
intro 16840
dne 16841
mp 16574 3836 16842
intro 16843
gen 16844
mp 16467 16549 16845
intro 16846
dne 16847
intro 16848
mp 16423 3836 3836
intro 16850
intro 16851
mp 16425 3836 16852
intro 16853
dne 16854
mp 16423 16849 16855
intro 16856
mp 16419 3836 3836
intro 16858
intro 16859
mp 16425 3836 16860
intro 16861
dne 16862
mp 16419 16857 16863
intro 16864
mp 16426 3836 3836
intro 16866
intro 16867
mp 16428 3836 16868
intro 16869
dne 16870
mp 16426 16865 16871
intro 16872
mp 259 3836 3836
intro 16874
intro 16875
mp 16428 3836 16876
intro 16877
dne 16878
mp 259 16873 16879
intro 16880
mp 16429 16881 3836
mp 16461 3836 16882
intro 16883
gen 16884
mp 16431 16448 16885
intro 16886
dne 16887
gen 16888
gen 16889
gen 16890
gen 16891
mp 746 16416 16892
intro 16893
imp 729 16603
imp 1097 16895
all 16896
all 16897
imp 16898 89
all 16899
imp 16900 89
imp 294 16901
all 16902
spec 16902 5 3836
mp 10650 16904 10652
intro 16905
imp 10675 16895
all 16907
all 16908
imp 16909 89
all 16910
imp 16911 89
imp 453 16912
imp 16902 16913
all 16914
imp 1970 681
all 16916
all 16917
imp 16918 89
all 16919
imp 16920 89
imp 10687 16921
ind 16902
= 0 348
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 337 16928
imp 16929 89
imp 1041 16930
imp 1970 16931
all 16932
all 16933
spec 16919 0 3836
mp 16934 16935 10724
intro 16936
intro 16937
mp 16922 16923 16938
mp 294 3836 3836
= 184 593
imp 16941 89
all 16942
imp 16943 89
imp 2021 565
imp 16944 16945
all 16946
all 16947
imp 16948 89
all 16949
imp 16950 89
imp 1068 89
all 16952
imp 729 89
all 16954
imp 16955 89
= 896 348
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 337 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
all 16966
spec 365 394 3836
spec 16967 142 16968
spec 16956 5 16969
imp 9271 16677
imp 2082 16971
all 16972
all 16973
imp 16974 89
all 16975
imp 16976 89
= 184 11405
imp 16978 89
all 16979
imp 16980 89
+ 11410 17
= 5 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16981 16987
imp 16988 89
imp 16793 16677
imp 713 16990
all 16991
all 16992
imp 16993 89
imp 16989 16994
imp 16995 89
imp 16996 89
all 16997
imp 16471 1777
imp 259 16999
all 17000
= 184 11437
imp 17002 89
all 17003
imp 17004 89
+ 11442 17
= 5 17006
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 17005 17011
imp 17012 89
= 542 2014
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 2012 17018
imp 17019 89
= 127 2014
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
imp 2012 17025
imp 17026 89
imp 17020 17027
imp 2199 17028
all 17029
all 17030
imp 17031 89
imp 17013 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 16471 17037
imp 17001 17038
imp 3523 17039
imp 294 2968
imp 259 17041
all 17042
= 5 16296
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 16295 17048
imp 17049 89
= 549 9264
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 9262 17055
imp 17056 89
= 127 9264
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 9262 17062
imp 17063 89
imp 17057 17064
imp 541 17065
all 17066
all 17067
imp 17068 89
imp 17050 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 4860 17074
imp 17043 17075
imp 4326 17076
all 17077
= 720 551
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 548 17083
imp 17084 89
imp 17085 565
imp 541 17086
all 17087
all 17088
imp 17089 89
imp 537 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 294 17095
imp 530 17096
imp 523 17097
all 17098
all 17099
spec 581 5 3836
spec 17100 127 17101
spec 17078 17 17102
spec 17040 1 17103
mp 389 17104 3836
= 8 549
imp 17106 89
all 17107
imp 17108 89
imp 17109 1777
imp 259 17110
spec 17111 1 3836
mp 259 17112 3836
= 25 394
imp 17114 89
all 17115
imp 17116 89
imp 8341 123
imp 17117 17118
spec 140 1 3836
spec 139 127 17120
spec 17119 394 17121
mp 393 17122 3836
mp 11216 17123 3836
mp 4860 17113 17124
intro 17125
intro 17126
gen 17127
mp 401 17105 17128
= 11175 142
imp 17130 89
all 17131
imp 17132 89
imp 11198 123
imp 15946 17134
spec 139 542 17120
spec 17135 127 17136
= 8 720
imp 17138 89
all 17139
imp 17140 89
imp 8941 17141
= 8 896
imp 17143 89
all 17144
imp 17145 89
imp 2021 17146
all 17147
= 8 903
imp 17149 89
all 17150
imp 17151 89
imp 16284 17152
all 17153
all 17154
spec 586 542 3836
spec 17155 394 17156
spec 17148 17 17157
spec 17142 1 17158
mp 1068 17159 3836
mp 17109 17137 17160
mp 17133 17161 3836
mp 393 17129 17162
imp 9197 17027
imp 13960 17164
all 17165
all 17166
imp 17167 89
all 17168
imp 17169 89
spec 17168 1 3836
imp 7176 89
= 695 549
imp 17173 89
all 17174
imp 17175 89
= 542 16352
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 16351 17181
imp 17182 89
= 142 16352
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
imp 16351 17188
imp 17189 89
imp 17183 17190
imp 17176 17191
= 394 9264
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 9262 17197
imp 17198 89
imp 17057 17199
imp 2368 17200
all 17201
spec 17202 5 3836
spec 17192 1 17203
mp 713 17204 3836
imp 9129 17183
imp 17176 17206
imp 10760 17057
imp 2368 17208
all 17209
spec 17210 5 3836
spec 17207 1 17211
mp 713 17212 3836
mp 9271 17213 3836
mp 16793 17205 17214
intro 17215
= 25 542
imp 17217 89
all 17218
imp 17219 89
spec 15948 394 15949
spec 15955 394 15956
mp 2082 17222 3836
mp 17220 17221 17223
mp 17172 17224 3836
mp 713 17216 17225
mp 16677 3836 17226
intro 17227
= 184 9220
imp 17229 89
all 17230
imp 17231 89
+ 9225 17
= 142 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17232 17238
imp 17239 89
subst 1399 5 394 3836 7999
* 2470 720
s 17242
= 7 17243
imp 17244 89
all 17245
imp 17246 89
* 1 17243
+ 17248 5
= 142 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 17247 17254
imp 17255 89
= 592 10779
imp 17257 89
all 17258
imp 17259 89
+ 10784 142
= 903 17261
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
imp 17260 17266
imp 17267 89
= 4892 10981
imp 17269 89
all 17270
imp 17271 89
+ 10986 394
= 949 17273
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 17272 17278
imp 17279 89
imp 10994 3909
imp 17280 17281
spec 11282 127 11320
spec 17282 1 17283
mp 17268 17284 3836
mp 10792 17285 3836
subst 17256 127 1 17286 3836
intro 17287
= 184 9357
imp 17289 89
all 17290
imp 17291 89
+ 9362 17
= 949 17293
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 17292 17298
imp 17299 89
subst 2969 394 5 17241 9893
subst 17300 5 394 17301 3836
mp 10792 17288 17302
subst 17240 394 5 17241 17303
mp 16677 3836 17304
intro 17305
mp 17172 17228 17306
intro 17307
dne 17308
intro 17309
intro 17310
gen 17311
gen 17312
mp 16974 17171 17313
intro 17314
intro 17315
mp 16993 3836 3836
intro 17317
intro 17318
mp 16995 3836 17319
intro 17320
dne 17321
mp 16993 17316 17322
intro 17323
mp 16989 3836 3836
intro 17325
intro 17326
mp 16995 3836 17327
intro 17328
dne 17329
mp 16989 17324 17330
intro 17331
mp 16996 17332 3836
mp 17170 3836 17333
intro 17334
gen 17335
mp 16998 17163 17336
intro 17337
dne 17338
mp 16977 3836 17339
intro 17340
gen 17341
mp 16953 16970 17342
intro 17343
dne 17344
mp 16951 3836 17345
intro 17346
gen 17347
mp 16900 16940 17348
intro 17349
dne 17350
intro 17351
imp 201 123
imp 8270 17353
spec 139 208 17120
spec 17354 17 17355
spec 117 1 3836
mp 117 17356 17357
mp 453 17358 3836
mp 294 17352 17359
intro 17360
intro 17361
gen 17362
mp 16915 16939 17363
mp 16903 16906 17364
intro 17365
intro 17366
intro 17367
gen 17368
gen 17369
gen 17370
gen 17371
mp 694 16894 17372
intro 17373
+ 500 5
= 17375 394
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 646 17380
imp 17381 89
+ 500 17
= 17383 394
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
imp 490 17388
imp 17389 89
= 695 11405
imp 17391 89
all 17392
imp 17393 89
* 11405 1
+ 17395 127
= 17396 542
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17394 17401
imp 17402 89
+ 17395 5
= 17404 542
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
imp 11409 17409
imp 17410 89
imp 17411 768
imp 17403 17412
* 11437 1
+ 17414 17
= 17415 549
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 17005 17420
imp 17421 89
+ 17414 5
= 17423 549
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 11441 17428
imp 17429 89
imp 17430 119
imp 17422 17431
all 17432
= 617 720
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
imp 616 17438
imp 17439 89
= 319 720
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 317 17445
imp 17446 89
imp 17447 119
imp 17440 17448
all 17449
all 17450
spec 636 142 3836
spec 17451 332 17452
spec 17433 5 17453
spec 17413 1 17454
imp 11418 17411
* 544 1
+ 17457 5
= 17458 549
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
imp 548 17463
imp 17464 89
imp 558 17465
all 17466
= 720 348
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 337 17472
imp 17473 89
= 339 720
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 337 17479
imp 17480 89
imp 17474 17481
all 17482
all 17483
spec 641 142 3836
spec 17484 127 17485
spec 17467 17 17486
spec 17456 5 17487
mp 499 17488 3836
mp 17390 17455 17489
spec 17456 1 17487
mp 654 17491 3836
mp 17382 17490 17492
intro 17493
intro 17494
gen 17495
gen 17496
gen 17497
gen 17498
gen 17499
mp 661 17374 17500
intro 17501
mp 337 3836 3836
intro 17503
intro 17504
mp 354 3836 17505
intro 17506
dne 17507
mp 337 3836 17508
mp 352 3836 3836
intro 17510
intro 17511
mp 354 3836 17512
intro 17513
dne 17514
spec 17385 1 3836
* 458 5
+ 17517 17
= 17518 1
subst 4992 142 348 3836 4994
= 17518 42
= 500 491
spec 66 333 3836
spec 17522 1 17523
refl 339
law 17525
subst 17521 338 347 17524 17526
subst 17519 348 142 17520 17527
mp 340 17516 17528
intro 17529
mp 17387 3836 17530
intro 17531
gen 17532
mp 351 17515 17533
intro 17534
dne 17535
mp 343 17509 17536
intro 17537
intro 17538
gen 17539
gen 17540
gen 17541
gen 17542
mp 642 17502 17543
intro 17544
imp 603 89
all 17546
+ 598 17
= 599 17548
= 4979 6163
imp 17550 4609
spec 4985 17 4986
spec 17551 598 17552
= 5079 1
* 593 1
+ 17555 127
+ 5078 127
= 17556 17557
= 695 593
imp 17559 89
all 17560
imp 17561 89
= 5087 542
+ 17555 142
= 17564 542
imp 17565 219
imp 17563 17566
imp 11224 17567
= 4892 2470
imp 17569 89
all 17570
imp 17571 89
+ 2372 142
= 17573 549
* 2078 1
+ 17575 394
= 17576 549
imp 17577 219
imp 17574 17578
imp 17572 17579
all 17580
= 4944 5232
imp 17582 89
all 17583
imp 17584 89
+ 2471 394
= 17586 720
* 2470 1
+ 17588 17
= 17589 720
imp 17590 219
imp 17587 17591
imp 17585 17592
all 17593
all 17594
= 592 11822
imp 17596 89
all 17597
imp 17598 89
+ 13253 127
= 17600 896
* 5232 1
+ 17602 17
= 17603 896
imp 17604 219
imp 17601 17605
imp 17599 17606
all 17607
all 17608
all 17609
all 4913
spec 611 394 3836
spec 17611 142 17612
spec 17610 17 17613
spec 17595 127 17614
spec 17581 1 17615
spec 17568 5 17616
mp 17562 17617 3836
mp 603 17618 3836
mp 600 17619 3836
mp 123 8101 17620
= 4892 2078
imp 17622 89
all 17623
imp 17624 89
= 5079 542
= 17556 542
imp 17627 294
imp 17626 17628
imp 17625 17629
= 4944 2470
imp 17631 89
all 17632
imp 17633 89
+ 2372 394
= 17635 549
+ 17575 142
= 17637 549
imp 17638 219
imp 17636 17639
imp 17634 17640
all 17641
= 4957 5232
imp 17643 89
all 17644
imp 17645 89
+ 2471 542
= 17647 720
imp 17648 17591
imp 17646 17649
all 17650
all 17651
spec 17610 127 17613
spec 17652 17 17653
spec 17642 5 17654
spec 17630 1 17655
mp 597 17656 3836
mp 600 17657 3836
mp 603 17658 3836
mp 219 17621 17659
subst 1399 5 1 17660 7999
subst 1205 1 5 17661 3877
refl 17548
law 17663
subst 17558 5 1 17662 17664
= 1 5087
subst 17666 602 394 3836 5386
subst 9864 602 17548 17665 17667
subst 17554 394 17548 17668 3836
mp 17549 17553 17669
mp 4593 3836 17670
intro 17671
gen 17672
mp 17547 3836 17673
intro 17674
dne 17675
mp 37 3836 17676
intro 17677
gen 17678
mp 620 3836 17679
intro 17680
dne 17681
intro 17682
mp 628 3836 3836
intro 17684
intro 17685
mp 630 3836 17686
intro 17687
dne 17688
mp 628 17683 17689
intro 17690
mp 317 3836 3836
intro 17692
intro 17693
mp 630 3836 17694
intro 17695
dne 17696
mp 317 17691 17697
intro 17698
mp 631 17699 3836
intro 17700
mp 621 3836 3836
intro 17702
intro 17703
mp 623 3836 17704
intro 17705
dne 17706
mp 621 17701 17707
intro 17708
mp 616 3836 3836
intro 17710
intro 17711
mp 623 3836 17712
intro 17713
dne 17714
mp 616 17709 17715
intro 17716
mp 624 17717 3836
intro 17718
intro 17719
gen 17720
gen 17721
gen 17722
gen 17723
mp 637 17545 17724
intro 17725
+ 5 347
= 17727 142
spec 17115 347 3836
* 5 458
+ 17 17730
= 17731 1
spec 5531 347 5532
subst 17732 348 142 17520 17733
mp 17728 17729 17734
intro 17735
mp 17117 3836 17736
intro 17737
gen 17738
mp 351 17515 17739
intro 17740
dne 17741
intro 17742
gen 17743
gen 17744
gen 17745
gen 17746
mp 587 17726 17747
intro 17748
* 1913 1
* 11405 17
s 17751
= 17750 17752
imp 17753 89
all 17754
imp 17755 89
imp 786 17756
all 17757
imp 17758 89
all 17759
imp 219 398
imp 259 17761
all 17762
* 8943 1
* 878 17
s 17765
= 17764 17766
imp 17767 89
all 17768
imp 17769 89
imp 453 17770
all 17771
imp 17772 89
all 17773
imp 17774 89
imp 17763 17775
imp 389 17776
spec 472 17 3836
spec 17777 5 17778
mp 523 17779 3836
mp 530 17780 3836
+ 11410 127
= 5 17782
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 17394 17787
imp 17788 89
imp 729 16677
imp 713 17790
all 17791
all 17792
imp 17793 89
imp 17789 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
s 17517
* 457 394
+ 17801 17
* 17800 17802
+ 394 17803
= 17804 492
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 490 17809
imp 17810 89
* 11437 127
s 17812
* 11436 549
+ 17814 142
* 17813 17815
+ 549 17816
= 17817 551
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
imp 548 17822
imp 17823 89
imp 558 17824
imp 541 17825
all 17826
all 17827
imp 17828 89
imp 17811 17829
imp 17830 89
s 338
* 332 142
+ 17833 5
* 17832 17834
+ 142 17835
spec 17797 17836 3836
= 25 457
imp 17838 89
all 17839
imp 17840 89
imp 136 15954
spec 190 5 3836
spec 17842 332 17843
= 143 457
imp 17845 89
all 17846
imp 17847 89
= 25 142
imp 17849 89
all 17850
imp 17851 89
imp 8341 136
imp 4848 17853
spec 8279 127 8280
spec 17854 332 17855
mp 17852 17856 3836
+ 862 1
= 17858 457
imp 17859 89
all 17860
imp 17861 89
= 143 862
imp 17863 89
all 17864
imp 17865 89
= 2518 1014
imp 17867 89
all 17868
imp 17869 89
+ 1014 1
= 17871 5
imp 17872 89
all 17873
imp 17874 89
imp 17875 8341
imp 17870 17876
spec 9399 3910 9400
spec 17877 332 17878
= 127 3910
imp 3909 8341
spec 125 127 3836
spec 17881 3910 17882
= 1 862
spec 56 127 3836
refl 3910
law 17886
subst 17884 3910 127 17885 17887
mp 17880 17883 17888
mp 17866 17879 17889
= 17871 598
imp 17891 89
all 17892
imp 17893 89
imp 8341 17894
imp 4805 17895
= 246 593
imp 17897 89
all 17898
imp 17899 89
+ 3907 1
= 17901 2219
imp 17902 89
all 17903
imp 17904 89
imp 123 17905
imp 17900 17906
all 17907
= 17901 163
imp 17909 89
all 17910
imp 17911 89
imp 123 17912
imp 523 17913
all 17914
all 17915
spec 172 51 3836
spec 17916 183 17917
spec 17908 127 17918
spec 17896 127 17919
spec 250 17 3836
mp 4801 17920 17921
spec 107 127 3836
mp 8337 17922 17923
mp 17862 17890 17924
mp 17848 17857 17925
mp 17841 17844 17926
mp 490 3836 17927
* 1 17834
+ 17929 142
* 17930 333
+ 17931 5
= 17836 17932
spec 17806 17930 3836
s 500
* 17935 17802
+ 394 17936
* 1 17802
+ 17938 394
* 17939 458
+ 17940 17
= 17937 17941
s 17395
* 11404 542
+ 17944 5
* 17943 17945
+ 542 17946
* 1 17945
+ 17948 542
* 17949 11405
+ 17950 5
= 17947 17951
all 17952
s 17414
* 11436 17
+ 17955 5
* 17954 17956
+ 17 17957
* 1 17956
+ 17959 17
* 17960 11437
+ 17961 5
= 17958 17962
all 17963
all 17964
spec 485 332 3836
spec 17965 142 17966
spec 17953 5 17967
spec 17942 1 17968
mp 17933 17934 17969
intro 17970
mp 17808 17928 17971
intro 17972
mp 17811 3836 17973
= 17457 17816
imp 17975 89
all 17976
imp 17977 89
* 914 1
= 17979 5
imp 17980 89
all 17981
imp 17982 89
+ 720 5
= 17984 16296
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 16295 17989
imp 17990 89
imp 17983 17991
imp 16303 17992
+ 17944 127
* 17752 17994
= 184 9241
imp 17996 89
all 17997
imp 17998 89
+ 9246 17
= 896 18000
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 17999 18005
imp 18006 89
* 9241 1
= 18008 5
imp 18009 89
all 18010
imp 18011 89
+ 896 5
= 18013 18000
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
imp 17999 18018
imp 18019 89
imp 18012 18020
imp 18007 18021
all 18022
* 898 1
= 18024 5
imp 18025 89
all 18026
imp 18027 89
+ 903 5
= 18029 905
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 902 18034
imp 18035 89
imp 18028 18036
imp 912 18037
all 18038
all 18039
+ 949 5
= 18041 492
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
imp 490 18046
imp 18047 89
imp 504 18048
imp 11526 18049
all 18050
all 18051
all 18052
spec 518 542 3836
spec 18053 394 18054
spec 18040 5 18055
spec 18023 1 18056
spec 17993 17995 18057
mp 558 18058 3836
= 17457 17813
imp 18060 89
all 18061
imp 18062 89
* 2078 549
s 18064
* 18065 142
s 18066
= 17979 18067
imp 18068 89
all 18069
imp 18070 89
* 18067 5
= 17979 18072
imp 18073 89
all 18074
imp 18075 89
imp 18071 18076
= 18008 17
imp 18078 89
all 18079
imp 18080 89
= 18008 69
imp 18082 89
all 18083
imp 18084 89
imp 18081 18085
all 18086
spec 279 1913 3836
spec 18087 17752 18088
spec 18077 17994 18089
* 8902 1
= 18091 18067
imp 18092 89
all 18093
imp 18094 89
imp 3933 18095
spec 18096 5 3836
mp 541 18097 3836
mp 18063 18090 18098
mp 17978 18059 18099
intro 18100
intro 18101
gen 18102
gen 18103
mp 17828 17974 18104
intro 18105
mp 17831 17837 18106
intro 18107
mp 17799 3836 18108
intro 18109
gen 18110
mp 17760 17781 18111
intro 18112
dne 18113
intro 18114
intro 18115
intro 18116
gen 18117
gen 18118
gen 18119
gen 18120
mp 582 17749 18121
intro 18122
mp 490 3836 3836
intro 18124
intro 18125
mp 498 3836 18126
intro 18127
dne 18128
mp 490 3836 18129
mp 496 3836 3836
intro 18131
intro 18132
mp 498 3836 18133
intro 18134
dne 18135
= 8364 17782
imp 18137 89
all 18138
imp 18139 89
= 17395 17
imp 18141 89
all 18142
+ 549 127
+ 11442 142
= 18144 18145
imp 18146 89
all 18147
imp 18148 89
* 8 11405
+ 18150 127
= 8364 18151
spec 18147 8 3836
* 18 11437
+ 18154 142
= 6163 18155
* 5 11405
+ 18157 127
refl 542
law 18159
subst 9426 542 18158 3836 18160
* 17 11437
+ 18162 142
+ 18163 1
= 18164 18155
* 11437 5
= 1 18166
refl 17395
law 18168
subst 18167 17395 17 3836 18169
subst 1501 17 17395 18170 3917
+ 18163 18166
= 18172 1
* 1 4074
* 5 4074
+ 1971 127
+ 18175 18176
+ 5 18177
+ 4065 18178
+ 18174 18179
+ 1 18180
= 1 18155
= 18155 1
+ 18175 1971
+ 5 18184
+ 4065 18185
+ 18174 18186
+ 1 18187
+ 18188 127
* 394 542
* 5 18190
* 17 18190
+ 18192 6185
+ 17 18193
+ 2126 18194
+ 18191 18195
+ 5 18196
+ 18197 142
= 18198 1
+ 18187 127
+ 1 18200
+ 18196 142
+ 5 18202
= 18203 8
= 18202 1
+ 18186 127
+ 18174 18206
+ 18195 142
+ 18191 18208
+ 18191 1
= 18209 18210
= 18208 1
+ 18185 127
+ 4065 18213
+ 18194 142
+ 2126 18215
= 18216 6088
= 18215 1
+ 18184 127
+ 5 18219
+ 18193 142
+ 17 18221
= 18222 25
+ 18193 1
+ 18192 6191
= 18224 18225
* 542 549
* 127 18227
+ 18228 5
+ 18229 1
+ 18228 8
= 18230 18231
all 18232
spec 23 18175 3836
spec 18233 1971 18234
spec 18226 127 18235
refl 18220
law 18237
subst 18223 18219 18177 18236 18238
+ 18194 1
+ 17 18224
= 18240 18241
spec 10382 18184 10383
spec 18242 127 18243
subst 18218 18220 18178 18239 18244
refl 18214
law 18246
subst 18217 18213 18178 18245 18247
+ 18195 1
+ 2126 18240
= 18249 18250
spec 6158 18185 6159
spec 18251 127 18252
subst 18212 18214 18179 18248 18253
refl 18207
law 18255
subst 18211 18206 18179 18254 18256
+ 18196 1
+ 18191 18249
= 18258 18259
* 17 18227
+ 18261 5
+ 18262 1
+ 18261 8
= 18263 18264
all 18265
spec 23 18174 3836
spec 18266 18186 18267
spec 18260 127 18268
subst 18205 18207 18180 18257 18269
refl 18201
law 18271
subst 18204 18200 18180 18270 18272
+ 18197 1
+ 5 18258
= 18274 18275
spec 23 1 3836
spec 22 18187 18277
spec 18276 127 18278
subst 18199 18201 18181 18273 18279
= 18155 4979
= 18154 1
+ 4074 394
+ 51 18283
* 13 18284
+ 18190 542
+ 51 18286
* 8188 18287
= 18288 1
+ 18174 4065
+ 1 18290
+ 18291 18185
+ 18191 2126
+ 5 18293
+ 18294 18194
= 18295 1
+ 18290 18185
+ 1 18297
+ 18293 18194
+ 5 18299
= 18300 8
+ 18293 1
+ 18191 6088
= 18302 18303
spec 18266 4065 18267
spec 18304 18185 18305
refl 18298
law 18307
subst 18301 18297 18187 18306 18308
+ 18294 1
+ 5 18302
= 18310 18311
spec 22 18290 18277
spec 18312 18185 18313
subst 18296 18298 18188 18309 18314
* 1 18284
* 5 18284
+ 18316 18317
* 5 18287
* 17 18287
+ 18319 18320
= 18321 1
+ 18291 18317
+ 18294 18320
= 18324 18310
= 18320 1
* 5 18283
+ 3846 18327
* 17 18286
+ 3847 18329
= 18330 1
+ 5 18327
+ 17 18329
= 18333 25
+ 18190 1
* 17 18335
+ 18192 70
= 18336 18337
* 127 8
+ 163 268
= 18339 18340
all 18341
spec 74 5 3836
spec 18342 4074 18343
spec 18338 394 18344
refl 18332
law 18346
subst 18334 18327 18184 18345 18347
+ 1 18329
= 18330 18349
refl 18328
law 18351
subst 18350 3846 5 3884 18352
subst 18331 18332 18185 18348 18353
* 17 246
+ 3847 70
= 18355 18356
spec 18342 51 18343
spec 18357 18283 18358
subst 18326 18328 18185 18354 18359
refl 18323
law 18361
subst 18325 18317 18185 18360 18362
+ 1 18320
= 18321 18364
= 18319 1
* 1 18283
+ 52 18367
* 5 18286
+ 3846 18369
= 18370 1
+ 1 18367
+ 5 18369
= 18373 8
* 5 18335
+ 18191 59
= 18375 18376
spec 74 1 3836
spec 73 4074 18378
spec 18377 394 18379
refl 18372
law 18381
subst 18374 18367 18290 18380 18382
+ 1 18369
= 18370 18384
spec 53 1 3836
refl 18368
law 18387
subst 18385 52 1 18386 18388
subst 18371 18372 18291 18383 18389
* 5 246
+ 3846 59
= 18391 18392
spec 73 51 18378
spec 18393 18283 18394
subst 18366 18368 18291 18390 18395
refl 18318
law 18397
subst 18365 18316 18291 18396 18398
subst 18322 18323 18292 18363 18399
* 8188 1
+ 59 70
= 18401 18402
spec 80 1 3836
spec 79 5 18404
spec 18403 18284 18405
subst 18289 18318 18292 18400 18406
subst 18289 18292 18188 18315 18407
* 13 11405
* 8188 11437
= 18410 18401
= 11437 1
+ 18283 51
+ 18286 51
= 18414 1
+ 51 394
+ 4074 18416
+ 18190 246
+ 51 18335
= 18418 18419
+ 18227 8
+ 18227 1
+ 5 18422
= 18421 18423
all 18424
spec 34 4074 3836
spec 18425 51 18426
spec 18420 394 18427
+ 4074 5511
+ 542 51
+ 18190 18430
= 18431 18335
+ 1 542
= 2669 18433
spec 15 394 3836
spec 18434 51 18435
refl 18429
law 18437
subst 18432 5511 18416 18436 18438
+ 18286 1
+ 18190 2669
= 18440 18441
+ 18227 5
+ 18443 1
= 18444 18421
all 18445
spec 23 4074 3836
spec 18446 394 18447
spec 18442 51 18448
subst 18415 18429 18417 18439 18449
subst 18415 18417 18284 18428 18450
s 18283
= 1 18414
+ 18283 0
s 18454
+ 18286 0
s 18456
= 18457 208
add0 18283
law 18459
refl 18455
law 18461
subst 18458 18454 18283 18460 18462
addS 18283 0
law 18464
subst 18415 18455 18452 18463 18465
refl 18413
law 18467
subst 18453 18413 18452 18466 18468
= 11437 208
= 11436 1
* 14224 394
* 18416 542
= 18473 1
+ 394 4074
spec 18434 4074 18435
+ 1014 4074
+ 847 18190
+ 1 18190
= 18478 18479
spec 56 394 3836
refl 18477
law 18482
subst 18480 1014 394 18481 18483
* 18416 1
+ 55 1588
= 18485 18486
spec 8735 142 8736
spec 18487 394 18488
subst 18474 18477 18475 18484 18489
subst 18474 18475 18283 18476 18490
= 11436 6124
= 593 1
= 1 5511
= 5511 1
s 8584
= 13830 208
add0 142
law 18498
refl 18496
law 18500
subst 18497 8584 142 18499 18501
addS 142 0
law 18503
subst 18495 18496 591 18502 18504
refl 5482
law 18506
subst 18494 5482 591 18505 18507
subst 18493 5482 14224 14234 18508
refl 11404
law 18510
subst 18492 591 14224 18509 18511
subst 18471 18472 18283 18491 18512
refl 11405
law 18514
subst 18470 11404 18283 18513 18515
subst 18412 18452 18413 18469 18516
subst 18412 18413 18284 18451 18517
refl 18409
law 18519
subst 18411 11405 18284 18518 18520
= 18154 11442
refl 18150
law 18523
subst 18522 8 13 5533 18524
subst 18282 18409 18285 18521 18525
subst 18282 18285 18188 18408 18526
refl 18151
law 18528
subst 18281 18150 18188 18527 18529
subst 18183 18189 18181 18280 18530
subst 18182 18151 18181 18531 18529
+ 18178 18291
+ 6185 142
+ 18192 18534
+ 17 18535
+ 18536 18294
= 18537 1
+ 4065 18177
+ 18174 18539
+ 1 18540
+ 5 18541
+ 2126 18535
+ 18191 18543
+ 5 18544
+ 17 18545
= 18546 1
+ 5 18540
+ 1 18548
+ 17 18544
+ 5 18550
= 18551 8
= 18550 1
+ 5 18539
+ 18174 18554
+ 17 18543
+ 18191 18556
= 18557 18210
+ 17 6088
+ 2126 25
= 18559 18560
spec 10367 4065 10368
spec 18561 18177 18562
refl 18555
law 18564
subst 18558 18554 18179 18563 18565
+ 17 18210
+ 18191 25
= 18567 18568
spec 10367 18174 10368
spec 18569 18539 18570
subst 18553 18555 18180 18566 18571
refl 18549
law 18573
subst 18552 18548 18180 18572 18574
spec 10367 1 10368
spec 32 18540 18576
subst 18547 18549 18181 18575 18577
+ 18177 18291
+ 5 18579
+ 18535 18294
+ 17 18581
= 18582 25
= 18581 1
+ 4065 18176
+ 18174 18585
+ 1 18586
+ 18175 18587
+ 2126 18534
+ 18191 18589
+ 5 18590
+ 18192 18591
= 18592 1
+ 18175 18586
+ 1 18594
+ 18192 18590
+ 5 18596
= 18597 8
= 18596 1
+ 18175 18585
+ 18174 18600
+ 18192 18589
+ 18191 18602
= 18603 18210
+ 18192 6088
+ 18192 1
+ 2126 18606
= 18605 18607
+ 18228 1
+ 5 18609
= 18231 18610
all 18611
spec 34 18175 3836
spec 18612 4065 18613
spec 18608 18176 18614
refl 18601
law 18616
subst 18604 18600 18539 18615 18617
+ 18192 18210
+ 18191 18606
= 18619 18620
spec 18612 18174 18613
spec 18621 18585 18622
subst 18599 18601 18540 18618 18623
refl 18595
law 18625
subst 18598 18594 18540 18624 18626
+ 18192 8
+ 5 18606
= 18628 18629
spec 18612 1 18613
spec 18630 18586 18631
subst 18593 18595 18541 18627 18632
+ 18176 18291
+ 18175 18634
+ 18534 18294
+ 18192 18636
= 18637 18606
= 18636 1
+ 18174 6086
+ 1 18640
+ 1971 18641
+ 18191 6141
+ 5 18643
+ 6185 18644
= 18645 1
+ 1971 18640
+ 1 18647
+ 6185 18643
+ 5 18649
= 18650 8
= 18649 1
+ 1971 6086
+ 18174 18653
+ 6185 6141
+ 18191 18655
= 18656 18210
+ 6185 6088
+ 2126 6191
= 18658 18659
+ 6202 1
+ 5 18661
= 6205 18662
all 18663
spec 34 1971 3836
spec 18664 4065 18665
spec 18660 127 18666
refl 18654
law 18668
subst 18657 18653 18585 18667 18669
+ 6185 18210
+ 18191 6191
= 18671 18672
spec 18664 18174 18665
spec 18673 6086 18674
subst 18652 18654 18586 18670 18675
refl 18648
law 18677
subst 18651 18647 18586 18676 18678
+ 6185 8
+ 5 6191
= 18680 18681
spec 18664 1 18665
spec 18682 18640 18683
subst 18646 18648 18587 18679 18684
+ 127 18291
+ 1971 18686
+ 142 18294
+ 6185 18688
= 18689 6191
= 18688 1
+ 127 18290
+ 1 18692
+ 142 18293
+ 5 18694
= 18695 8
= 18694 1
+ 18174 6099
+ 18191 6101
= 18699 18210
refl 18698
law 18701
subst 18700 6099 6086 6106 18702
+ 142 18210
+ 18191 143
= 18704 18705
+ 394 8
+ 5 2518
= 18707 18708
all 18709
spec 34 127 3836
spec 18710 18174 18711
spec 18706 4065 18712
subst 18697 18698 18640 18703 18713
refl 18693
law 18715
subst 18696 18692 18640 18714 18716
spec 18710 1 18711
spec 6094 18290 18718
subst 18691 18693 18641 18717 18719
refl 18687
law 18721
subst 18690 18686 18641 18720 18722
+ 18534 1
+ 6185 143
= 18724 18725
spec 6207 127 6208
spec 18726 18291 18727
subst 18639 18687 18642 18723 18728
subst 18639 18642 18587 18685 18729
refl 18635
law 18731
subst 18638 18634 18587 18730 18732
+ 18535 1
+ 18192 18724
= 18734 18735
spec 18233 18176 18234
spec 18736 18291 18737
subst 18584 18635 18588 18733 18738
subst 18584 18588 18541 18633 18739
refl 18580
law 18741
subst 18583 18579 18541 18740 18742
+ 18536 1
+ 17 18734
= 18744 18745
spec 10382 18177 10383
spec 18746 18291 18747
subst 18538 18580 18542 18743 18748
subst 18538 18542 18181 18578 18749
+ 18178 17395
+ 18536 18166
= 18752 18744
= 18166 1
* 18284 1
* 18287 5
= 18756 1
* 18283 1
+ 55 18758
* 18286 5
+ 1952 18760
= 18761 1
+ 1 18758
+ 5 18760
= 18764 8
= 18760 1
+ 4122 1588
* 18190 5
+ 18768 3549
= 18769 1
+ 18174 1588
+ 18191 3549
= 18772 18210
refl 18771
law 18774
subst 18773 1588 4065 6127 18775
= 18769 6131
= 18768 1
* 142 4065
* 394 2126
= 18780 1
* 4095 394
* 1971 1
* 5 1588
= 18783 18784
spec 85 142 4191
spec 18785 394 18786
* 1620 394
* 1586 542
= 18789 6124
spec 4066 1 4067
refl 18788
law 18792
subst 18790 1620 4095 18791 18793
= 1 18789
* 3549 1
* 542 59
= 18796 18797
all 18798
spec 86 142 3836
spec 18799 1 18800
spec 4107 394 18801
subst 18795 18788 18779 18802 18793
subst 18781 18788 18782 18794 18803
subst 18781 18782 18174 18787 18804
* 394 3549
= 18806 1588
refl 4123
law 18808
subst 18807 1588 4065 6127 18809
* 18190 1
* 394 2719
= 18811 18812
spec 18799 394 18800
spec 18813 1 18814
subst 18778 4123 18779 18810 18815
subst 18778 18779 18174 18805 18816
refl 18767
law 18818
subst 18777 4122 18174 18817 18819
subst 18770 18771 18290 18776 18820
* 18286 1
+ 18811 2719
= 18822 18823
* 18443 1
* 18227 1
+ 18826 59
= 18825 18827
all 18828
spec 80 4074 3836
spec 18829 394 18830
spec 18824 1 18831
subst 18766 18767 18290 18821 18832
refl 18763
law 18834
subst 18765 18758 18290 18833 18835
+ 1 18760
= 18761 18837
refl 18759
law 18839
subst 18838 55 1 8720 18840
subst 18762 18763 18291 18836 18841
* 18287 1
+ 55 18822
= 18843 18844
spec 8735 18283 8736
spec 18845 1 18846
subst 18757 18759 18291 18842 18847
= 18166 64
subst 18849 11405 18284 18518 18169
subst 18754 18755 18291 18848 18850
refl 18751
law 18852
subst 18753 17395 18291 18851 18853
+ 1 18166
= 18172 18855
= 18163 1
= 18163 4979
= 18162 1
= 18162 70
refl 18157
law 18861
subst 18860 11405 18284 18518 18862
subst 18859 18317 18185 18360 18863
refl 18158
law 18865
subst 18858 18157 18185 18864 18866
subst 18857 18213 18178 18245 18867
+ 18158 17395
refl 18869
law 18870
subst 18856 18158 18178 18868 18871
subst 18173 18751 18533 18854 18872
subst 18173 18533 18181 18750 18873
subst 18173 18181 18151 18532 18874
subst 18165 17395 17 18171 18875
subst 18156 18158 542 18161 18876
mp 18152 18153 18877
intro 18878
mp 18149 3836 18879
intro 18880
gen 18881
mp 18143 3836 18882
intro 18883
dne 18884
mp 18140 3836 18885
intro 18886
gen 18887
mp 495 18136 18888
intro 18889
dne 18890
mp 509 18130 18891
intro 18892
intro 18893
intro 18894
gen 18895
gen 18896
gen 18897
gen 18898
gen 18899
mp 519 18123 18900
intro 18901
* 696 752
+ 127 18903
= 18904 1
* 1 4081
* 17 12411
* 1 18907
+ 17 929
+ 5 18909
+ 18908 18910
+ 4174 18911
+ 18906 18912
+ 64 18913
* 5 752
+ 18915 127
* 18916 591
+ 18917 17
= 1 18918
= 18918 1
+ 18908 18909
+ 4174 18921
+ 18906 18922
+ 64 18923
+ 18924 5
* 5 945
* 127 12421
* 5 18927
+ 127 4070
+ 18928 18929
+ 4071 18930
+ 18926 18931
+ 1069 18932
+ 18933 17
= 18934 1
+ 18923 5
+ 64 18936
+ 18932 17
+ 1069 18938
+ 1069 1
= 18939 18940
= 18938 1
+ 18922 5
+ 18906 18943
+ 18931 17
+ 18926 18945
+ 18926 1
= 18946 18947
= 18945 1
+ 18921 5
+ 4174 18950
+ 18930 17
+ 4071 18952
+ 4071 1
= 18953 18954
= 18952 1
+ 18909 5
+ 18908 18957
+ 18929 17
+ 18928 18959
+ 18928 1
= 18960 18961
= 18959 1
+ 5 929
+ 17 18964
+ 127 25
+ 17 128
= 18966 18967
spec 6095 5 6096
spec 18968 929 18969
+ 929 5
+ 17 18971
+ 4070 17
+ 127 18973
= 18974 128
+ 4070 1
+ 1 4070
= 18976 18977
spec 15 929 3836
spec 18978 5 18979
refl 18972
law 18981
subst 18975 18971 18964 18980 18982
+ 18929 1
+ 127 18976
= 18984 18985
spec 6116 929 6117
spec 18986 5 18987
subst 18963 18972 18965 18983 18988
subst 18963 18965 18910 18970 18989
refl 18958
law 18991
subst 18962 18957 18910 18990 18992
+ 18930 1
+ 18928 18984
= 18994 18995
* 142 12791
* 17 18997
+ 18998 5
+ 18999 1
+ 18998 8
= 19000 19001
all 19002
spec 23 18908 3836
spec 19003 18909 19004
spec 18996 5 19005
subst 18956 18958 18911 18993 19006
refl 18951
law 19008
subst 18955 18950 18911 19007 19009
+ 18931 1
+ 4071 18994
= 19011 19012
* 17 4074
+ 19014 5
+ 19015 1
+ 19014 8
= 19016 19017
all 19018
spec 23 4174 3836
spec 19019 18921 19020
spec 19013 5 19021
subst 18949 18951 18912 19010 19022
refl 18944
law 19024
subst 18948 18943 18912 19023 19025
+ 18932 1
+ 18926 19011
= 19027 19028
* 17 2086
+ 19030 5
+ 19031 1
+ 19030 8
= 19032 19033
all 19034
spec 23 18906 3836
spec 19035 18922 19036
spec 19029 5 19037
subst 18942 18944 18913 19026 19038
refl 18937
law 19040
subst 18941 18936 18913 19039 19041
+ 18933 1
+ 1069 19027
= 19043 19044
+ 18971 1
+ 929 8
= 19046 19047
all 19048
spec 23 64 3836
spec 19049 18923 19050
spec 19045 5 19051
subst 18935 18937 18914 19042 19052
= 18918 42
= 18917 1
+ 4174 17
+ 64 19056
* 19057 14180
+ 4071 127
+ 1069 19059
* 19060 14224
= 19061 1
+ 64 18906
+ 19063 18922
+ 1069 18926
+ 19065 1
+ 1069 18947
= 19066 19067
spec 19049 18906 19050
spec 19068 18922 19069
* 64 14180
* 19056 14180
+ 19071 19072
* 1069 14224
* 19059 14224
+ 19074 19075
= 19076 1
+ 19063 19072
+ 19065 19075
= 19079 19066
= 19075 1
+ 4174 18908
+ 19082 18909
+ 4071 18928
+ 19084 1
+ 4071 18961
= 19085 19086
spec 19019 18908 19020
spec 19087 18909 19088
* 4174 14180
* 17 14180
+ 19090 19091
* 4071 14224
* 127 14224
+ 19093 19094
= 19095 1
+ 19082 19091
+ 19084 19094
= 19098 19085
= 19094 1
+ 3847 929
* 127 51
+ 19102 4070
= 19103 18977
spec 53 17 3836
refl 19101
law 19106
subst 19104 3847 17 19105 19107
* 127 246
+ 19102 268
= 19109 19110
* 142 8
+ 761 1620
= 19112 19113
all 19114
spec 74 17 3836
spec 19115 51 19116
spec 19111 127 19117
subst 19100 19101 18909 19108 19118
refl 19097
law 19120
subst 19099 19091 18909 19119 19121
+ 1 19094
= 19095 19123
= 19093 1
* 4174 51
* 4174 127
+ 19126 19127
* 4071 51
* 4071 142
+ 19129 19130
= 19131 1
+ 4174 19127
+ 4071 19130
= 19134 18954
= 19130 1
* 929 127
* 1 19137
* 4070 142
* 5 19139
= 19140 59
spec 4245 127 4246
refl 19138
law 19143
subst 19141 19137 18907 19142 19144
* 4071 1
* 5 4243
= 19146 19147
spec 85 929 4191
spec 19148 127 19149
subst 19136 19138 18908 19145 19150
refl 19133
law 19152
subst 19135 19127 18908 19151 19153
+ 1 19130
= 19131 19155
spec 53 4174 3836
refl 19128
law 19158
subst 19156 19126 4174 19157 19159
subst 19132 19133 19082 19154 19160
* 4071 246
+ 19129 19146
= 19162 19163
* 19014 8
* 19014 5
* 19014 1
+ 19166 19167
= 19165 19168
all 19169
spec 74 4174 3836
spec 19170 51 19171
spec 19164 127 19172
subst 19125 19128 19082 19161 19173
refl 19092
law 19175
subst 19124 19090 19082 19174 19176
subst 19096 19097 19083 19122 19177
* 19059 1
+ 19146 268
= 19179 19180
* 19015 1
+ 19167 59
= 19182 19183
all 19184
spec 80 4174 3836
spec 19185 17 19186
spec 19181 14180 19187
subst 19081 19092 19083 19178 19188
subst 19081 19083 18922 19089 19189
refl 19078
law 19191
subst 19080 19072 18922 19190 19192
+ 1 19075
= 19076 19194
= 19074 1
* 64 51
* 64 127
+ 19197 19198
* 1069 51
* 1069 142
+ 19200 19201
= 19202 1
+ 64 19198
+ 1069 19201
= 19205 18940
spec 12474 127 12475
refl 19204
law 19208
subst 19206 19198 18906 19207 19209
+ 1 19201
= 19202 19211
spec 53 64 3836
refl 19199
law 19214
subst 19212 19197 64 19213 19215
subst 19203 19204 19063 19210 19216
* 1069 246
+ 19200 12472
= 19218 19219
* 929 8
* 929 5
+ 19222 4215
= 19221 19223
all 19224
spec 74 64 3836
spec 19225 51 19226
spec 19220 127 19227
subst 19196 19199 19063 19217 19228
refl 19073
law 19230
subst 19195 19071 19063 19229 19231
subst 19077 19078 19064 19193 19232
* 19060 1
+ 12472 19179
= 19234 19235
* 18971 1
+ 4215 59
= 19237 19238
all 19239
spec 80 64 3836
spec 19240 19056 19241
spec 19236 14180 19242
subst 19062 19073 19064 19233 19243
subst 19062 19064 18924 19070 19244
* 19057 313
* 19060 591
= 19247 19234
= 591 1
spec 6104 51 6105
= 5482 1
= 18496 208
refl 14204
law 19253
subst 19252 8028 127 8030 19254
addS 127 0
law 19256
subst 19251 14204 313 19255 19257
refl 3749
law 19259
subst 5509 3749 313 19258 19260
subst 19249 3749 14180 19250 19261
refl 19246
law 19263
subst 19248 313 14180 19262 19264
* 1 591
= 18917 19266
= 18916 1
+ 64 4174
+ 19269 17
+ 1069 4071
+ 19271 1
+ 1069 18954
= 19272 19273
spec 19049 4174 19050
spec 19274 17 19275
= 18916 6163
= 18915 1
* 1 18964
* 5 25
+ 1069 59
= 19280 19281
spec 73 5 18378
spec 19282 929 19283
= 18915 59
= 752 1
= 752 42
refl 475
law 19288
subst 19287 378 929 4183 19289
subst 19286 18971 18964 18980 19290
refl 478
law 19292
subst 19285 475 18964 19291 19293
subst 19278 19279 19269 19284 19294
refl 479
law 19296
subst 19277 478 19269 19295 19297
subst 19268 19270 19057 19276 19298
refl 480
law 19300
subst 19267 479 19057 19299 19301
subst 19055 19246 19058 19265 19302
subst 19055 19058 18924 19245 19303
refl 481
law 19305
subst 19054 480 18924 19304 19306
subst 18920 18925 18914 19053 19307
subst 18919 481 18914 19308 19306
+ 18908 18964
+ 4174 19310
+ 18906 19311
+ 64 19312
+ 17 19313
+ 17 4070
+ 18928 19315
+ 4071 19316
+ 18926 19317
+ 1069 19318
+ 127 19319
= 19320 1
+ 17 19312
+ 64 19322
+ 127 19318
+ 1069 19324
= 19325 18940
= 19324 1
+ 17 19311
+ 18906 19328
+ 127 19317
+ 18926 19330
= 19331 18947
= 19330 1
+ 17 19310
+ 4174 19334
+ 127 19316
+ 4071 19336
= 19337 18954
= 19336 1
+ 18908 18965
+ 127 19315
+ 18928 19341
= 19342 18961
refl 19340
law 19344
subst 19343 18965 18910 18970 19345
+ 127 18961
+ 18928 128
= 19347 19348
spec 6095 18908 6096
spec 19349 18964 19350
subst 19339 19340 18911 19346 19351
refl 19335
law 19353
subst 19338 19334 18911 19352 19354
+ 127 18954
+ 4071 128
= 19356 19357
spec 6095 4174 6096
spec 19358 19310 19359
subst 19333 19335 18912 19355 19360
refl 19329
law 19362
subst 19332 19328 18912 19361 19363
+ 127 18947
+ 18926 128
= 19365 19366
spec 6095 18906 6096
spec 19367 19311 19368
subst 19327 19329 18913 19364 19369
refl 19323
law 19371
subst 19326 19322 18913 19370 19372
+ 127 18940
+ 1069 128
= 19374 19375
spec 6095 64 6096
spec 19376 19312 19377
subst 19321 19323 18914 19373 19378
= 18904 128
= 18903 1
+ 1 2246
+ 51 19382
* 19383 18964
+ 5 4077
+ 51 19385
* 19386 19315
= 19387 1
+ 18906 19082
+ 64 19389
+ 18964 19390
+ 18926 19084
+ 1069 19392
+ 19315 19393
= 19394 1
+ 18908 929
+ 4174 19396
+ 18906 19397
+ 64 19398
+ 5 19399
+ 18928 4070
+ 4071 19401
+ 18926 19402
+ 1069 19403
+ 17 19404
= 19405 1
+ 5 19398
+ 64 19407
+ 17 19403
+ 1069 19409
= 19410 18940
= 19409 1
+ 5 19397
+ 18906 19413
+ 17 19402
+ 18926 19415
= 19416 18947
= 19415 1
+ 5 19396
+ 4174 19419
+ 17 19401
+ 4071 19421
= 19422 18954
+ 17 18961
+ 18928 25
= 19424 19425
spec 10367 18908 10368
spec 19426 929 19427
refl 19420
law 19429
subst 19423 19419 19310 19428 19430
+ 17 18954
+ 4071 25
= 19432 19433
spec 10367 4174 10368
spec 19434 19396 19435
subst 19418 19420 19311 19431 19436
refl 19414
law 19438
subst 19417 19413 19311 19437 19439
+ 17 18947
+ 18926 25
= 19441 19442
spec 10367 18906 10368
spec 19443 19397 19444
subst 19412 19414 19312 19440 19445
refl 19408
law 19447
subst 19411 19407 19312 19446 19448
+ 17 18940
+ 1069 25
= 19450 19451
spec 10367 64 10368
spec 19452 19398 19453
subst 19406 19408 19313 19449 19454
+ 929 19390
+ 5 19456
+ 4070 19393
+ 17 19458
= 19459 25
= 19458 1
+ 929 19389
+ 64 19462
+ 4070 19392
+ 1069 19464
= 19465 18940
= 19464 1
+ 929 19082
+ 18906 19468
+ 4070 19084
+ 18926 19470
= 19471 18947
= 19470 1
+ 929 18908
+ 4174 19474
+ 4070 18928
+ 4071 19476
= 19477 18954
spec 18978 18908 18979
refl 19475
law 19480
subst 19478 19474 19396 19479 19481
+ 4070 18954
+ 4071 18976
= 19483 19484
+ 4074 8
+ 4074 1
+ 5 19487
= 19486 19488
all 19489
spec 34 929 3836
spec 19490 4174 19491
spec 19485 18908 19492
subst 19473 19475 19397 19482 19493
refl 19469
law 19495
subst 19472 19468 19397 19494 19496
+ 4070 18947
+ 18926 18976
= 19498 19499
spec 19490 18906 19491
spec 19500 19082 19501
subst 19467 19469 19398 19497 19502
refl 19463
law 19504
subst 19466 19462 19398 19503 19505
+ 4070 18940
+ 1069 18976
= 19507 19508
spec 19490 64 19491
spec 19509 19389 19510
subst 19461 19463 19399 19506 19511
refl 19457
law 19513
subst 19460 19456 19399 19512 19514
+ 19315 1
+ 17 18976
= 19516 19517
spec 10382 929 10383
spec 19518 19390 19519
subst 19395 19457 19400 19515 19520
subst 19395 19400 19313 19455 19521
* 51 18964
* 19382 18964
+ 19523 19524
* 51 19315
* 19385 19315
+ 19526 19527
= 19528 1
+ 18964 19524
+ 19315 19527
= 19531 19516
= 19527 1
+ 18906 18908
+ 19269 19534
+ 18926 18928
+ 19271 19536
= 19537 1
+ 4174 19534
+ 64 19539
+ 4071 19536
+ 1069 19541
= 19542 18940
+ 4071 18947
+ 18926 18954
= 19544 19545
+ 19014 1
+ 5 19547
= 19017 19548
all 19549
spec 34 4174 3836
spec 19550 18906 19551
spec 19546 18908 19552
refl 19540
law 19554
subst 19543 19539 19389 19553 19555
spec 19274 19534 19275
subst 19538 19540 19390 19556 19557
* 2246 18964
+ 19279 19559
* 5 19315
* 4077 19315
+ 19561 19562
= 19563 1
+ 19269 19559
+ 19271 19562
= 19566 19272
= 19562 1
* 2246 5
* 2246 929
+ 19569 19570
* 4077 17
* 4077 4070
+ 19572 19573
= 19574 1
+ 18906 19570
+ 18926 19573
= 19577 18947
= 19573 1
* 127 929
* 1 19580
* 142 4070
* 5 19582
= 19583 59
= 19582 1
* 378 127
* 751 142
= 19587 4095
refl 19586
law 19589
subst 19588 378 929 4183 19590
= 1 19587
* 142 268
= 3982 19593
spec 4108 17 4109
spec 19594 127 19595
subst 19592 19586 19580 19596 19590
subst 19585 19586 19137 19591 19597
subst 19585 19137 18907 19142 19598
refl 19581
law 19600
subst 19584 19580 18907 19599 19601
spec 4190 929 4192
subst 19579 19581 18908 19602 19603
refl 19576
law 19605
subst 19578 19570 18908 19604 19606
+ 1 19573
= 19574 19608
= 19572 1
* 1 163
* 5 161
= 19612 59
refl 19611
law 19614
subst 19613 163 4081 4098 19615
spec 4190 5 4192
subst 19610 19611 18906 19616 19617
refl 19571
law 19619
subst 19609 19569 18906 19618 19620
subst 19575 19576 19534 19607 19621
* 4077 25
+ 19572 4188
= 19623 19624
* 1787 8
* 1787 5
* 1787 1
+ 19627 19628
= 19626 19629
all 19630
spec 74 2246 3836
spec 19631 5 19632
spec 19625 929 19633
subst 19568 19571 19534 19622 19634
refl 19565
law 19636
subst 19567 19559 19534 19635 19637
+ 1 19562
= 19563 19639
refl 19560
law 19641
subst 19640 19279 19269 19284 19642
subst 19564 19565 19535 19638 19643
* 19385 1
+ 59 4188
= 19645 19646
spec 79 2246 18404
spec 19647 18964 19648
subst 19533 19560 19535 19644 19649
subst 19533 19535 19390 19558 19650
refl 19530
law 19652
subst 19532 19524 19390 19651 19653
+ 1 19527
= 19528 19655
= 19526 1
* 51 929
+ 1952 19658
* 51 4070
+ 3907 19660
= 19661 1
+ 5 19658
+ 17 19660
= 19664 25
spec 56 929 3836
refl 19663
law 19667
subst 19665 19658 929 19666 19668
+ 1 19660
= 19661 19670
refl 19659
law 19672
subst 19671 1952 5 10430 19673
subst 19662 19663 18964 19669 19674
* 51 25
+ 3907 55
= 19676 19677
spec 10504 5 10505
spec 19678 929 19679
subst 19657 19659 18964 19675 19680
refl 19525
law 19682
subst 19656 19523 18964 19681 19683
subst 19529 19530 19391 19654 19684
* 19386 1
+ 55 19645
= 19686 19687
spec 8735 19382 8736
spec 19688 18964 19689
subst 19388 19525 19391 19685 19690
subst 19388 19391 19313 19522 19691
* 19383 475
* 19386 752
= 19694 19686
refl 19693
law 19696
subst 19695 475 18964 19291 19697
* 1 752
= 18903 19699
= 696 1
+ 19382 51
+ 19385 51
= 19703 1
+ 51 2246
+ 1 19705
+ 5 246
= 19707 10395
spec 34 1 3836
spec 33 51 19709
spec 19708 2246 19710
+ 2246 51
+ 1 19712
+ 4077 51
+ 5 19714
= 19715 8
+ 4077 1
+ 1 4077
= 19717 19718
spec 15 2246 3836
spec 19719 51 19720
refl 19713
law 19722
subst 19716 19712 19705 19721 19723
+ 19385 1
+ 5 19717
= 19725 19726
spec 22 2246 18277
spec 19727 51 19728
subst 19704 19713 19706 19724 19729
subst 19704 19706 19383 19711 19730
s 19382
= 1 19703
+ 19382 0
s 19734
+ 19385 0
s 19736
= 19737 208
add0 19382
law 19739
refl 19735
law 19741
subst 19738 19734 19382 19740 19742
addS 19382 0
law 19744
subst 19704 19735 19732 19743 19745
refl 19702
law 19747
subst 19733 19702 19732 19746 19748
= 696 208
= 598 1
* 14180 1
* 14224 5
= 19753 1
+ 55 268
+ 1952 761
= 19756 1
+ 1 268
+ 5 761
= 19759 8
refl 19758
law 19761
subst 19760 268 2246 4197 19762
+ 1 761
= 19756 19764
refl 19755
law 19766
subst 19765 55 1 8720 19767
subst 19757 19758 19382 19763 19768
* 14224 1
+ 55 1620
= 19770 19771
spec 8735 127 8736
spec 19772 1 19773
subst 19754 19755 19382 19769 19774
= 598 64
refl 318
law 19777
subst 19776 313 14180 19262 19778
subst 19751 19752 19382 19775 19779
refl 474
law 19781
subst 19750 318 19382 19780 19782
subst 19701 19732 19702 19749 19783
subst 19701 19702 19383 19731 19784
refl 476
law 19786
subst 19700 474 19383 19785 19787
subst 19381 19693 19384 19698 19788
subst 19381 19384 19313 19692 19789
refl 477
law 19791
subst 19380 476 19313 19790 19792
subst 18905 19314 18914 19379 19793
subst 18905 18914 481 19309 19794
gen 19795
gen 19796
gen 19797
gen 19798
mp 486 18902 19799
intro 19800
imp 453 17756
all 19802
imp 19803 89
all 19804
imp 19805 89
imp 219 19806
all 19807
spec 19807 1 3836
spec 107 1 3836
mp 107 19809 19810
intro 19811
imp 317 17756
all 19813
imp 19814 89
all 19815
imp 19816 89
imp 409 19817
imp 19807 19818
all 19819
imp 9015 464
all 19821
imp 19822 89
all 19823
imp 19824 89
imp 112 19825
ind 19807
s 4870
* 19828 1
* 333 0
s 19830
= 19829 19831
imp 19832 89
all 19833
imp 19834 89
imp 9015 19835
all 19836
spec 19823 0 3836
imp 112 201
imp 1970 19839
spec 8191 0 8192
spec 19840 1 19841
mp 9015 19842 3836
mp 112 19843 4527
mp 195 10595 19844
intro 19845
dne 19846
intro 19847
gen 19848
mp 19837 19838 19849
intro 19850
intro 19851
mp 19826 19827 19852
spec 17354 5 17355
mp 117 19854 17357
mp 409 19855 3836
mp 219 3836 19856
* 11437 17
s 19858
= 17764 19859
imp 19860 89
all 19861
imp 19862 89
imp 9218 19863
all 19864
imp 19865 89
all 19866
imp 19867 89
* 414 5
= 19869 17943
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
* 544 5
= 19876 17954
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 786 19883
imp 8337 19884
imp 17001 19885
imp 3523 19886
imp 4860 2968
imp 259 19888
all 19889
* 715 5
s 17979
= 19891 19892
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 409 19899
imp 17117 19900
imp 19890 19901
imp 4326 19902
all 19903
imp 393 9425
imp 259 19905
all 19906
* 2008 5
* 1043 1
s 19909
= 19908 19910
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
imp 409 19917
imp 405 19918
imp 19907 19919
imp 7267 19920
all 19921
all 19922
spec 430 127 3836
spec 19923 17 19924
spec 19904 17 19925
spec 19887 5 19926
mp 389 19927 3836
mp 401 19928 3836
mp 8333 19929 8378
mp 2029 19930 3836
* 18065 17
s 19932
= 18091 19933
imp 19934 89
all 19935
imp 19936 89
imp 9292 19937
all 19938
imp 19939 89
all 19940
imp 19941 89
* 9220 1
* 17243 17
s 19944
= 19943 19945
imp 19946 89
all 19947
imp 19948 89
imp 9796 19949
all 19950
imp 19951 89
all 19952
imp 19953 89
* 142 19933
+ 19955 17
* 18065 19956
s 19957
= 18091 19958
imp 19959 89
all 19960
imp 19961 89
imp 9292 19962
all 19963
* 17 17943
+ 19965 1
spec 19952 19966 3836
* 2008 1
= 19968 5
imp 19969 89
all 19970
imp 19971 89
s 18166
* 17813 19973
* 127 19973
+ 19975 5
* 11437 19976
s 19977
= 1 19958
* 18065 1
s 19980
* 142 19981
+ 19982 1
* 18065 19983
s 19984
* 18067 19981
= 19985 19986
* 17243 1
s 19988
* 5 19989
+ 19990 1
* 17243 19991
s 19992
* 17243 5
s 19994
* 19995 19989
= 19993 19996
all 19997
spec 441 11437 3836
spec 19998 127 19999
spec 19987 5 20000
refl 19978
law 20002
subst 19979 19978 19974 20001 20003
imp 3047 89
* 18067 19933
= 18091 20006
imp 20007 89
all 20008
imp 20009 89
* 17243 394
s 20011
= 19968 20012
imp 20013 89
all 20014
imp 20015 89
* 20012 5
= 19968 20017
imp 20018 89
all 20019
imp 20020 89
imp 20016 20021
= 18024 17
imp 20023 89
all 20024
imp 20025 89
= 18024 69
imp 20027 89
all 20028
imp 20029 89
imp 20026 20030
all 20031
* 208 542
s 20033
spec 279 20034 3836
spec 20032 17813 20035
spec 20022 19973 20036
= 19943 20012
imp 20038 89
all 20039
imp 20040 89
imp 3933 20041
spec 20042 1 3836
spec 224 142 5423
spec 281 142 8779
mp 9292 20045 3836
mp 16471 20044 20046
mp 20005 20047 3836
mp 760 20043 20048
mp 18095 20037 20049
mp 20010 3836 20050
intro 20051
* 17243 127
s 20053
* 20012 20054
= 19943 20055
imp 20056 89
all 20057
imp 20058 89
subst 1205 1 142 3836 3877
* 2078 720
s 20061
* 20062 1
= 20063 5
imp 20064 89
all 20065
imp 20066 89
* 19973 17813
= 1 20006
* 18067 1
* 1 18067
= 20070 20071
spec 66 17813 3836
spec 20072 19973 20073
refl 19974
law 20075
subst 20069 19974 20068 20074 20076
* 16319 1
= 20078 19933
imp 20079 89
all 20080
imp 20081 89
= 20063 20054
imp 20083 89
all 20084
imp 20085 89
* 20054 5
= 20063 20087
imp 20088 89
all 20089
imp 20090 89
imp 20086 20091
* 2470 896
s 20093
* 20094 1
= 20095 17
imp 20096 89
all 20097
imp 20098 89
= 20095 69
imp 20100 89
all 20101
imp 20102 89
imp 20099 20103
all 20104
spec 279 2845 3836
spec 20105 19973 20106
spec 20092 17813 20107
* 2845 17
= 20109 19973
spec 20080 17 3836
mp 20110 20111 3836
intro 20112
mp 20082 20108 20113
subst 20067 20068 19974 20077 20114
subst 20059 142 1 20060 20115
mp 20010 3836 20116
intro 20117
mp 20005 20052 20118
intro 20119
dne 20120
subst 19972 19974 19978 20004 20121
intro 20122
gen 20123
mp 19964 19967 20124
intro 20125
mp 19954 3836 20126
intro 20127
gen 20128
mp 19872 3836 20129
intro 20130
dne 20131
mp 19942 3836 20132
intro 20133
gen 20134
mp 19875 19931 20135
intro 20136
dne 20137
mp 19868 3836 20138
intro 20139
gen 20140
mp 19805 19857 20141
intro 20142
dne 20143
intro 20144
intro 20145
gen 20146
mp 19820 19853 20147
mp 19808 19812 20148
intro 20149
intro 20150
gen 20151
gen 20152
mp 473 19801 20153
intro 20154
s 163
* 17 20156
+ 20157 5
* 127 20158
s 20159
= 20160 1
* 5 1361
* 1 20162
+ 2552 1069
+ 20163 20164
+ 51 20165
s 378
* 20167 20156
= 1 20168
= 20168 1
+ 51 1069
+ 51 2552
* 20171 20172
+ 51 929
+ 51 4081
* 20174 20175
= 20176 1
+ 20163 1069
+ 20172 20178
* 5 18907
+ 20180 929
+ 20175 20181
= 20182 1
+ 2552 20178
+ 51 20184
+ 4081 20181
+ 51 20186
= 20187 246
+ 20180 1
+ 4081 20189
+ 4081 1
+ 20180 20191
= 20190 20192
+ 945 8
+ 945 1
+ 5 20195
= 20194 20196
all 20197
spec 34 2552 3836
spec 20198 20163 20199
spec 20193 1069 20200
refl 20185
law 20202
subst 20188 20184 20165 20201 20203
+ 20175 1
+ 51 20191
= 20205 20206
spec 10397 2552 10398
spec 20207 20178 20208
subst 20183 20185 20166 20204 20209
* 51 20172
* 1069 20172
+ 20211 20212
* 51 20175
* 929 20175
+ 20214 20215
= 20216 1
+ 20172 20212
+ 20175 20215
= 20219 20205
= 20215 1
+ 1069 20163
+ 1 929
= 930 20223
spec 15 1069 3836
spec 20224 20163 20225
* 1069 2552
+ 19200 20227
* 929 51
* 929 4081
+ 20229 20230
= 20231 1
+ 1069 20227
+ 929 20230
= 20234 930
= 20230 1
* 1 1361
* 5 20237
* 5 12411
* 17 20239
= 20240 1
* 64 1361
spec 12474 1361 12475
* 59 1361
* 69 12411
* 1 12411
= 20245 20246
refl 20244
law 20248
subst 20247 59 64 9991 20249
= 1 20245
spec 84 1361 12484
subst 20251 20244 20238 20252 20249
subst 20241 20244 20242 20250 20253
subst 20241 20242 20163 20243 20254
* 17 2552
* 5 20256
* 127 4081
* 17 20258
= 20259 70
= 20258 1
* 2552 17
spec 4222 17 4223
* 70 17
* 163 127
= 20265 2246
refl 20264
law 20267
subst 20266 70 2552 4211 20268
= 1 20265
spec 4088 17 4233
subst 20270 20264 20256 20271 20268
subst 20261 20264 20262 20269 20272
subst 20261 20262 20237 20263 20273
refl 20257
law 20275
subst 20260 20256 20237 20274 20276
= 4215 4238
spec 4089 17 4090
spec 20278 2552 20279
subst 20236 20257 20238 20277 20280
subst 20236 20238 20163 20255 20281
refl 20233
law 20283
subst 20235 20227 20163 20282 20284
+ 1 20230
= 20231 20286
spec 53 1069 3836
refl 20228
law 20289
subst 20287 19200 1069 20288 20290
subst 20232 20233 20222 20285 20291
* 929 246
+ 20229 4215
= 20293 20294
* 4070 8
+ 4073 4243
= 20296 20297
all 20298
spec 74 1069 3836
spec 20299 51 20300
spec 20295 2552 20301
subst 20221 20228 20222 20292 20302
subst 20221 20222 20178 20226 20303
refl 20218
law 20305
subst 20220 20212 20178 20304 20306
+ 1 20215
= 20216 20308
= 20214 1
* 51 2552
+ 1233 20311
* 51 4081
+ 1233 20313
= 20314 1
+ 51 20311
+ 51 20313
= 20317 246
spec 56 2552 3836
refl 20316
law 20320
subst 20318 20311 2552 20319 20321
+ 1 20313
= 20314 20323
refl 20312
law 20325
subst 20324 1233 51 10493 20326
subst 20315 20316 20172 20322 20327
spec 10500 2552 10506
subst 20310 20312 20172 20328 20329
refl 20213
law 20331
subst 20309 20211 20172 20330 20332
subst 20217 20218 20179 20307 20333
* 20174 1
+ 55 4215
= 20335 20336
spec 8735 1069 8736
spec 20337 20172 20338
subst 20177 20213 20179 20334 20339
subst 20177 20179 20166 20210 20340
* 20171 432
* 20174 20156
= 20343 20335
= 20156 1
+ 2552 51
+ 1 4081
= 20191 20347
spec 15 2552 3836
spec 20348 51 20349
s 2552
+ 4081 51
= 1 20352
= 20352 1
+ 2552 0
s 20355
+ 4081 0
s 20357
= 20358 208
add0 2552
law 20360
refl 20356
law 20362
subst 20359 20355 2552 20361 20363
addS 2552 0
law 20365
subst 20354 20356 20351 20364 20366
refl 20346
law 20368
subst 20353 20346 20351 20367 20369
= 20156 208
refl 432
law 20372
subst 20371 70 2552 4211 20373
subst 20345 20351 20346 20370 20374
subst 20345 20346 20172 20350 20375
refl 20342
law 20377
subst 20344 432 20172 20376 20378
* 1 20156
= 20168 20380
= 20167 1
+ 1069 51
spec 20224 51 20225
+ 929 51
= 1 20385
= 20385 1
+ 1069 0
s 20388
+ 929 0
s 20390
= 20391 208
add0 1069
law 20393
refl 20389
law 20395
subst 20392 20388 1069 20394 20396
addS 1069 0
law 20398
subst 20387 20389 1070 20397 20399
refl 20383
law 20401
subst 20386 20383 1070 20400 20402
= 20167 208
refl 437
law 20405
subst 20404 69 1069 3958 20406
subst 20382 1070 20383 20403 20407
subst 20382 20383 20171 20384 20408
refl 438
law 20410
subst 20381 437 20171 20409 20411
subst 20170 20342 20173 20379 20412
subst 20170 20173 20166 20341 20413
subst 20169 438 20166 20414 20411
+ 20165 51
+ 4081 929
+ 20180 20417
+ 20418 51
= 20419 1
+ 51 20164
+ 20163 20421
+ 20180 246
+ 51 20189
= 20423 20424
* 17 18927
+ 20426 8
+ 20426 1
+ 5 20428
= 20427 20429
all 20430
spec 34 20163 3836
spec 20431 51 20432
spec 20425 20164 20433
+ 20164 51
+ 20163 20435
+ 20417 51
+ 20180 20437
= 20438 20189
= 20437 1
+ 2552 20171
+ 4081 246
= 20442 20206
spec 20198 51 20199
spec 20443 1069 20444
+ 2552 20383
+ 4081 20385
= 20447 20191
refl 20446
law 20449
subst 20448 20383 20171 20384 20450
+ 20417 1
+ 4081 930
= 20452 20453
+ 945 5
+ 20455 1
= 20456 20194
all 20457
spec 23 2552 3836
spec 20458 1069 20459
spec 20454 51 20460
subst 20440 20446 20441 20451 20461
subst 20440 20441 20421 20445 20462
refl 20436
law 20464
subst 20439 20435 20421 20463 20465
+ 20418 1
+ 20180 20452
= 20467 20468
+ 20426 5
+ 20470 1
= 20471 20427
all 20472
spec 23 20163 3836
spec 20473 20164 20474
spec 20469 51 20475
subst 20420 20436 20422 20466 20476
subst 20420 20422 20166 20434 20477
s 20165
= 1 20419
+ 20165 0
s 20481
+ 20418 0
s 20483
= 20484 208
add0 20165
law 20486
refl 20482
law 20488
subst 20485 20481 20165 20487 20489
addS 20165 0
law 20491
subst 20420 20482 20479 20490 20492
refl 20416
law 20494
subst 20480 20416 20479 20493 20495
= 20160 208
= 20159 1
+ 12515 5
+ 1 20499
* 17 20500
* 5 929
+ 20502 17
+ 5 20503
* 127 20504
= 20505 1
* 17 20499
+ 70 20507
* 127 20503
+ 163 20509
= 20510 1
+ 2552 20507
+ 4081 20509
= 20513 20191
= 20509 1
* 17 12515
+ 20516 69
* 127 20502
+ 20518 378
= 20519 1
+ 20163 69
+ 20180 378
= 20522 20189
refl 20521
law 20524
subst 20523 69 1069 3958 20525
+ 1 378
= 20519 20527
= 20518 1
* 1 12467
* 5 19580
= 20531 59
= 19580 1
* 1069 17
spec 20278 17 20279
= 19586 2246
refl 12478
law 20537
subst 20536 69 1069 3958 20538
= 1 19586
= 1751 4168
spec 4231 5 4232
spec 20541 17 20542
subst 20540 12478 12467 20543 20538
subst 20533 12478 20534 20539 20544
subst 20533 20534 20162 20535 20545
refl 20530
law 20547
subst 20532 12467 20162 20546 20548
* 2552 1069
spec 4222 1069 4223
* 70 1069
* 163 929
= 20553 4174
refl 20552
law 20555
subst 20554 70 2552 4211 20556
= 1 20553
spec 4088 1069 4233
subst 20558 20552 20516 20559 20556
subst 20529 20552 20550 20557 20560
subst 20529 20550 20530 20551 20561
subst 20529 20530 20163 20549 20562
refl 20517
law 20564
subst 20528 20516 20163 20563 20565
subst 20520 20521 20178 20526 20566
+ 20502 1
* 127 20568
+ 20518 268
= 20569 20570
spec 19115 12515 19116
spec 20571 5 20572
subst 20515 20517 20178 20567 20573
refl 20512
law 20575
subst 20514 20507 20178 20574 20576
+ 1 20509
= 20510 20578
refl 20508
law 20580
subst 20579 70 2552 4211 20581
subst 20511 20512 20184 20577 20582
spec 19115 1 19116
spec 18341 20499 20584
subst 20506 20508 20184 20583 20585
subst 20506 20184 20165 20201 20586
= 20159 268
= 20158 1
+ 20499 1
+ 20503 5
= 20591 1
+ 12515 13
+ 20502 8
+ 5 20568
= 20594 20595
* 17 4070
+ 20597 8
+ 20597 1
+ 5 20599
= 20598 20600
all 20601
spec 34 12515 3836
spec 20602 1 20603
spec 20596 5 20604
+ 12515 8
+ 20502 18
= 20607 20568
refl 20606
law 20609
subst 20608 8 13 5533 20610
+ 20503 1
+ 20502 25
= 20612 20613
+ 20597 5
+ 20615 1
= 20616 20598
all 20617
spec 23 12515 3836
spec 20618 5 20619
spec 20614 1 20620
subst 20592 20606 20593 20611 20621
subst 20592 20593 20500 20605 20622
= 20158 13
= 20157 1
* 5 20172
* 17 20175
= 20627 1
+ 5 12515
spec 5531 12515 5532
* 5 2552
+ 3846 20631
* 17 4081
+ 3847 20633
= 20634 1
+ 5 20631
+ 17 20633
= 20637 25
= 20633 1
* 64 17
spec 12474 17 12475
* 59 17
* 69 127
= 20643 2246
refl 20642
law 20645
subst 20644 59 64 9991 20646
= 1 20643
spec 84 17 12484
subst 20648 20642 20631 20649 20646
subst 20639 20642 20640 20647 20650
subst 20639 20640 12515 20641 20651
refl 20636
law 20653
subst 20638 20631 12515 20652 20654
+ 1 20633
= 20634 20656
refl 20632
law 20658
subst 20657 3846 5 3884 20659
subst 20635 20636 20629 20655 20660
spec 18357 2552 18358
subst 20628 20632 20629 20661 20662
subst 20628 20629 20499 20630 20663
= 20157 70
refl 433
law 20666
subst 20665 432 20172 20376 20667
subst 20625 20626 20499 20664 20668
refl 434
law 20670
subst 20624 433 20499 20669 20671
subst 20589 20590 20500 20623 20672
refl 435
law 20674
subst 20588 434 20500 20673 20675
subst 20498 20501 20165 20587 20676
refl 436
law 20678
subst 20497 435 20165 20677 20679
subst 20161 20479 20416 20496 20680
subst 20161 20416 20166 20478 20681
subst 20161 20166 438 20415 20682
gen 20683
gen 20684
gen 20685
mp 442 20155 20686
intro 20687
* 878 5
* 2845 1
s 20690
= 20689 20691
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
= 58 394
imp 20699 89
all 20700
spec 17000 208 3836
spec 250 1 3836
mp 250 20702 20703
= 128 142
imp 20705 89
all 20706
imp 20707 89
spec 8187 127 8193
+ 208 5
= 20710 17
spec 451 5 3836
+ 6 17
= 20713 1
+ 51 13
+ 183 5
= 1 20716
= 20716 1
+ 10456 5
= 20719 1
+ 51 18
= 20721 246
refl 10395
law 20723
subst 20722 8 13 5533 20724
spec 10470 1 10471
subst 20720 10395 20715 20725 20726
= 20716 13
refl 7
law 20729
subst 20728 6 8731 10538 20730
subst 20718 10394 20715 20727 20731
subst 20717 7 20715 20732 20730
+ 246 5
spec 10397 1 10398
spec 10396 5 20735
= 20713 42
= 6 1
spec 15 1 3836
spec 14 51 20739
= 1 3718
= 3718 1
s 4452
= 10526 208
add0 1
law 20745
refl 20743
law 20747
subst 20744 4452 1 20746 20748
addS 1 0
law 20750
subst 20742 20743 208 20749 20751
refl 10421
law 20753
subst 20741 10421 208 20752 20754
subst 20738 10421 246 20740 20755
refl 20710
law 20757
subst 20737 208 246 20756 20758
subst 20714 20734 20715 20736 20759
subst 20714 20715 7 20733 20760
subst 20714 7 17 3836 20761
mp 20711 20712 20762
intro 20763
mp 453 20709 20764
mp 20708 20765 3836
mp 786 20704 20766
* 8928 5
s 20078
= 20768 20769
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
* 878 1
* 877 877
* 877 20778
s 20779
= 20777 20780
imp 20781 89
all 20782
= 246 877
imp 20784 89
all 20785
imp 20786 89
spec 376 410 3836
= 246 598
imp 20789 89
all 20790
imp 20791 89
imp 259 20792
imp 4805 20793
spec 266 183 3836
spec 20794 394 20795
mp 4801 20796 17921
mp 4326 20797 3836
mp 20787 20788 20798
* 11422 5
s 20063
= 20800 20801
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
all 20806
imp 20807 89
* 591 17
* 591 8927
* 20809 20810
+ 20811 5
* 8928 20812
= 20813 20769
imp 20814 89
all 20815
imp 20816 89
* 313 877
* 4897 20818
+ 20819 1
spec 20806 20820 3836
* 878 20820
* 2845 20819
s 20823
= 20822 20824
spec 20815 20819 3836
= 20813 1
* 878 20819
+ 20828 20777
* 8928 20811
+ 20830 20768
= 20831 1
+ 20828 20780
* 8927 8927
* 8927 20834
s 20835
+ 20830 20836
= 20837 1
* 543 20819
s 20839
+ 20828 20840
* 913 20811
s 20842
+ 20830 20843
= 20844 1
+ 878 543
* 20846 20819
s 20847
+ 8928 913
* 20849 20811
s 20850
* 1 20811
s 20852
= 20851 20853
= 1 16319
= 16319 1
+ 313 183
* 20857 542
s 20858
+ 591 313
* 20860 549
s 20861
= 20862 1
+ 877 543
s 20864
= 1 20849
+ 8928 1
+ 8927 1
s 20868
= 20867 20869
spec 11 877 3836
spec 20870 543 20871
refl 20846
law 20873
subst 20866 20846 20865 20872 20874
= 20862 208
* 20860 1
+ 601 318
= 20877 20878
+ 593 5
* 20880 1
+ 17555 59
= 20881 20882
all 20883
spec 80 313 3836
spec 20884 183 20885
spec 20879 542 20886
refl 20859
law 20888
subst 20876 20858 20864 20887 20889
subst 20863 20865 20846 20875 20890
s 14024
= 16319 20892
+ 313 17
s 20894
= 1 20860
addS 313 17
law 20897
refl 20857
law 20899
subst 20896 20857 20895 20898 20900
= 593 208
+ 591 127
= 1 20903
refl 20894
law 20905
subst 20904 20894 142 3836 20906
refl 591
law 20908
subst 20902 142 20894 20907 20909
subst 18493 20895 20857 20901 20910
refl 2845
law 20912
subst 20893 591 20857 20911 20913
subst 20856 20859 20846 20891 20914
subst 20855 2845 20846 20915 20913
refl 20848
law 20917
subst 20854 20846 2845 20916 20918
+ 20828 20839
s 20920
+ 20830 20842
s 20922
= 20923 208
= 1 20850
* 20849 1
* 8928 1
* 913 1
+ 20927 20928
= 20926 20929
+ 11422 5
* 20931 1
* 11422 1
+ 20933 59
= 20932 20934
all 20935
spec 80 878 3836
spec 20936 543 20937
spec 20930 20819 20938
refl 20847
law 20940
subst 20925 20847 20920 20939 20941
refl 20921
law 20943
subst 20924 20920 20847 20942 20944
addS 20828 20839
law 20946
subst 20845 20921 20848 20945 20947
subst 20845 20848 20824 20919 20948
+ 20830 208
= 20837 20950
= 1 20842
= 20842 1
* 183 4897
* 542 20818
* 20954 20955
* 549 20810
* 1 20957
= 20958 20835
* 313 20809
= 1 20960
= 20960 1
* 313 4882
* 313 17
* 591 20964
= 20965 601
refl 20963
law 20967
subst 20966 4882 542 3836 20968
+ 20502 4081
+ 1069 20970
+ 5 20971
= 1 20965
= 20965 1
+ 5 1069
* 14180 20975
* 14224 18909
= 20977 1
+ 20975 20970
+ 18909 1
+ 17 930
= 20980 20981
spec 10382 1069 10383
spec 20982 20970 20983
* 51 20975
* 127 20975
+ 20985 20986
* 51 18909
* 142 18909
+ 20988 20989
= 20990 1
+ 20975 20986
+ 18909 20989
= 20993 20980
= 20989 1
+ 4081 20502
+ 1 945
= 20195 20997
spec 15 4081 3836
spec 20998 20502 20999
* 127 1069
+ 163 21001
* 142 929
+ 161 21003
= 21004 1
+ 4081 21001
+ 945 21003
= 21007 20195
= 21003 1
* 5 378
* 17 751
= 21011 70
refl 21010
law 21013
subst 21012 378 929 4183 21014
* 4081 17
spec 4085 17 4091
* 163 17
* 161 127
= 21019 2246
refl 21018
law 21021
subst 21020 163 4081 4098 21022
= 1 21019
spec 4104 17 4110
subst 21024 21018 21001 21025 21022
subst 21009 21018 21016 21023 21026
subst 21009 21016 21010 21017 21027
subst 21009 21010 20502 21015 21028
refl 21006
law 21030
subst 21008 21001 20502 21029 21031
+ 1 21003
= 21004 21033
refl 21002
law 21035
subst 21034 163 4081 4098 21036
subst 21005 21006 20996 21032 21037
* 142 25
+ 161 1620
= 21039 21040
* 394 8
+ 1586 1588
= 21042 21043
all 21044
spec 74 127 3836
spec 21045 5 21046
spec 21041 1069 21047
subst 20995 21002 20996 21038 21048
subst 20995 20996 20970 21000 21049
refl 20992
law 21051
subst 20994 20986 20970 21050 21052
+ 1 20989
= 20990 21054
= 20988 1
* 51 1069
+ 1952 21057
+ 3907 19658
= 21059 1
+ 5 21057
+ 17 19658
= 21062 25
spec 56 1069 3836
refl 21061
law 21065
subst 21063 21057 1069 21064 21066
+ 1 19658
= 21059 21068
refl 21058
law 21070
subst 21069 1952 5 10430 21071
subst 21060 21061 20975 21067 21072
spec 19678 1069 19679
subst 21056 21058 20975 21073 21074
refl 20987
law 21076
subst 21055 20985 20975 21075 21077
subst 20991 20992 20979 21053 21078
spec 19772 20975 19773
subst 20978 20987 20979 21079 21080
subst 20978 20979 20972 20984 21081
* 14180 4882
* 14224 20964
= 21084 19770
= 20964 1
* 10456 5
* 14180 17
= 21088 1
+ 1952 69
+ 3907 378
= 21091 1
+ 5 69
+ 17 378
= 21094 25
refl 21093
law 21096
subst 21095 69 1069 3958 21097
= 21091 20527
refl 21090
law 21100
subst 21099 1952 5 10430 21101
subst 21092 21093 20975 21098 21102
= 19752 19755
spec 8735 17 8736
spec 21104 5 21105
subst 21089 21090 20975 21103 21106
= 20964 2552
refl 4882
law 21109
subst 21108 183 10456 14215 21110
subst 21086 21087 20975 21107 21111
refl 21083
law 21113
subst 21085 4882 20975 21112 21114
* 1 20964
= 20965 21116
subst 21117 313 14180 19262 20968
subst 20974 21083 20976 21115 21118
subst 20974 20976 20972 21082 21119
subst 20973 20963 20972 21120 20968
+ 5 4081
* 10456 21122
+ 17 945
* 14180 21124
= 21125 1
+ 1069 20502
+ 21122 21127
+ 929 20597
+ 21124 21129
= 21130 1
+ 4081 21127
+ 5 21132
+ 945 21129
+ 17 21134
= 21135 25
= 21134 1
+ 1069 20996
+ 945 20597
+ 929 21139
= 21140 930
refl 21138
law 21142
subst 21141 20996 20970 21000 21143
+ 945 930
+ 929 20195
= 21145 21146
+ 2086 8
+ 2086 1
+ 5 21149
= 21148 21150
all 21151
spec 34 4081 3836
spec 21152 1069 21153
spec 21147 20502 21154
subst 21137 21138 20971 21144 21155
refl 21133
law 21157
subst 21136 21132 20971 21156 21158
+ 21124 1
+ 17 20195
= 21160 21161
spec 10382 4081 10383
spec 21162 21127 21163
subst 21131 21133 20972 21159 21164
* 51 21122
* 17 21122
+ 21166 21167
* 51 21124
* 127 21124
+ 21169 21170
= 21171 1
+ 21122 21167
+ 21124 21170
= 21174 21160
= 21170 1
+ 69 20633
* 127 945
+ 378 21178
= 21179 1
+ 1069 20633
+ 929 21178
= 21182 930
= 21178 1
* 1069 127
spec 20278 127 20279
* 378 142
= 21187 4095
refl 20643
law 21189
subst 21188 69 1069 3958 21190
= 1 21187
spec 20541 127 20542
subst 21192 20643 20633 21193 21190
subst 21184 20643 21185 21191 21194
subst 21184 21185 20502 21186 21195
refl 21181
law 21197
subst 21183 20633 20502 21196 21198
+ 1 21178
= 21179 21200
refl 21177
law 21202
subst 21201 69 1069 3958 21203
subst 21180 21181 21127 21199 21204
* 127 25
+ 378 268
= 21206 21207
spec 19115 5 19116
spec 21208 4081 21209
subst 21176 21177 21127 21205 21210
refl 21173
law 21212
subst 21175 21167 21127 21211 21213
+ 1 21170
= 21171 21215
= 21169 1
+ 1952 20313
* 51 945
+ 3907 21219
= 21220 1
+ 5 20313
+ 17 21219
= 21223 25
spec 56 4081 3836
refl 21222
law 21226
subst 21224 20313 4081 21225 21227
+ 1 21219
= 21220 21229
refl 21218
law 21231
subst 21230 1952 5 10430 21232
subst 21221 21222 21122 21228 21233
spec 19678 4081 19679
subst 21217 21218 21122 21234 21235
refl 21168
law 21237
subst 21216 21166 21122 21236 21238
subst 21172 21173 21128 21214 21239
spec 21104 21122 21105
subst 21126 21168 21128 21240 21241
subst 21126 21128 20972 21165 21242
* 10456 4897
* 14180 20809
= 21245 19752
= 20809 1
* 14180 5
* 14224 17
= 21249 1
+ 1952 163
+ 3907 161
= 21252 1
+ 5 163
+ 17 161
= 21255 25
refl 21254
law 21257
subst 21256 163 4081 4098 21258
+ 1 161
= 21252 21260
refl 21251
law 21262
subst 21261 1952 5 10430 21263
subst 21253 21254 21122 21259 21264
spec 19772 5 19773
subst 21250 21251 21122 21265 21266
= 20809 2552
refl 4897
law 21269
subst 21268 313 14180 19262 21270
subst 21247 21248 21122 21267 21271
refl 21244
law 21273
subst 21246 4897 21122 21272 21274
* 1 20809
= 20960 21276
refl 20954
law 21278
subst 21277 183 10456 14215 21279
subst 20962 21244 21123 21275 21280
subst 20962 21123 20972 21243 21281
subst 20962 20972 20963 21121 21282
subst 20962 20963 877 20969 21283
subst 20961 20954 877 21284 21279
* 8927 1
= 21286 20835
= 1 20957
= 20957 1
* 542 313
* 21290 877
* 549 591
* 21292 8927
* 1 8927
= 21293 21294
= 6053 14024
spec 66 542 3836
spec 21296 313 21297
refl 21291
law 21299
subst 21295 21290 877 21298 21300
= 1 21293
* 21292 1
* 549 601
= 21303 21304
* 4676 1
* 720 59
= 21306 21307
all 21308
spec 86 542 3836
spec 21309 313 21310
spec 21305 877 21311
subst 21302 21291 20955 21312 21300
subst 21289 21291 20778 21301 21313
refl 20955
law 21315
subst 21288 20955 20778 21314 21316
refl 20779
law 21318
subst 21287 20778 20955 21317 21319
subst 20959 877 20954 21285 21320
* 20809 1
* 913 21322
* 20960 6053
= 21323 21324
* 9240 59
* 598 7294
= 21326 21327
all 21328
* 5078 59
* 2219 70
= 21330 21331
all 21332
all 21333
spec 384 183 3836
spec 21334 542 21335
spec 21329 4897 21336
spec 21325 20818 21337
subst 20953 20956 20779 21321 21338
refl 20839
law 21340
subst 20952 20839 20779 21339 21341
refl 20833
law 21343
subst 20951 20779 20839 21342 21344
subst 20838 20841 20824 20949 21345
+ 20830 1
= 20831 21347
refl 20829
law 21349
subst 21348 20777 20780 3836 21350
subst 20832 20833 20824 21346 21351
+ 20811 1
* 8928 21353
+ 20830 20927
= 21354 21355
* 11422 8
+ 20800 20933
= 21357 21358
all 21359
spec 74 878 3836
spec 21360 20819 21361
spec 21356 1 21362
subst 20827 20829 20824 21352 21363
mp 20825 20826 21364
intro 21365
mp 20817 20821 21366
intro 21367
mp 20808 3836 21368
intro 21369
gen 21370
mp 20783 20799 21371
intro 21372
dne 21373
mp 20776 3836 21374
intro 21375
gen 21376
mp 20701 20767 21377
intro 21378
dne 21379
mp 20698 3836 21380
intro 21381
gen 21382
mp 408 3836 21383
intro 21384
dne 21385
intro 21386
intro 21387
intro 21388
intro 21389
gen 21390
gen 21391
gen 21392
gen 21393
mp 431 20688 21394
intro 21395
* 751 69
= 21397 1
* 127 83
* 127 69
* 142 21400
= 21401 1
* 127 12473
* 161 163
= 1 21404
spec 4104 70 4110
refl 380
law 21407
subst 21405 380 21403 21406 21408
= 21401 1620
= 21400 1
* 17 163
= 1 21412
= 21412 1
= 21412 70
refl 12473
law 21416
subst 21415 70 2552 4211 21417
subst 21414 20631 12515 20652 21418
subst 21413 12473 12515 21419 21417
* 17 64
= 21001 1
= 21010 59
refl 12500
law 21424
subst 21423 69 1069 3958 21425
* 2552 5
spec 4222 5 4223
* 70 5
= 21018 2552
refl 21429
law 21431
subst 21430 70 2552 4211 21432
= 1 21018
spec 4088 5 4233
subst 21434 21429 21421 21435 21432
subst 21422 21429 21427 21433 21436
subst 21422 21427 12500 21428 21437
subst 21422 12500 12515 21426 21438
= 21400 268
refl 83
law 21441
subst 21440 59 64 9991 21442
subst 21411 21421 12515 21439 21443
subst 21411 12515 12473 21420 21444
refl 21399
law 21446
subst 21410 83 12473 21445 21447
subst 21402 21403 380 21409 21448
spec 19594 59 19595
subst 21398 21399 380 21449 21450
gen 21451
gen 21452
gen 21453
gen 21454
mp 385 21396 21455
intro 21456
mp 259 10224 3836
* 17 1361
s 21459
= 4885 21460
imp 21461 89
all 21462
imp 21463 89
s 59
* 6 21465
= 21466 371
spec 21462 21465 3836
s 64
* 208 21469
* 1 12447
s 21471
= 21470 21472
subst 1399 5 208 3836 7999
* 6 5
s 21475
* 15967 21476
= 21477 1
+ 12447 21471
+ 12447 21479
+ 12447 21480
+ 1 21481
+ 1 21482
+ 1 21483
+ 51 21484
+ 51 21485
* 208 208
* 208 21487
s 21488
* 6 1243
s 21490
= 1 21491
= 21491 1
+ 21485 51
+ 369 370
+ 369 21495
+ 369 21496
+ 5 21497
+ 5 21498
+ 5 21499
+ 51 21500
+ 21501 51
= 21502 1
+ 21484 51
+ 51 21504
+ 21500 51
+ 51 21506
= 21507 246
= 21506 1
+ 51 21483
+ 1 21510
spec 19708 21483 19710
+ 21483 51
+ 1 21513
+ 21499 51
+ 5 21515
= 21516 8
= 21515 1
+ 51 21482
+ 1 21519
spec 19708 21482 19710
+ 21482 51
+ 1 21522
+ 21498 51
+ 5 21524
= 21525 8
= 21524 1
+ 51 21481
+ 1 21528
spec 19708 21481 19710
+ 21481 51
+ 1 21531
+ 21497 51
+ 5 21533
= 21534 8
= 21533 1
+ 51 21480
+ 12447 21537
+ 369 246
+ 51 1249
= 21539 21540
+ 1361 8
+ 5 1362
= 21542 21543
all 21544
spec 34 12447 3836
spec 21545 51 21546
spec 21541 21480 21547
+ 21480 51
+ 12447 21549
+ 21496 51
+ 369 21551
= 21552 1249
= 21551 1
+ 51 21479
+ 12447 21555
spec 21541 21479 21547
+ 21479 51
+ 12447 21558
+ 21495 51
+ 369 21560
= 21561 1249
= 21560 1
+ 51 21471
+ 12447 21564
spec 21541 21471 21547
+ 21471 51
+ 12447 21567
+ 370 51
+ 369 21569
= 21570 1249
+ 370 1
+ 1 370
= 21572 21573
spec 15 21471 3836
spec 21574 51 21575
refl 21568
law 21577
subst 21571 21567 21564 21576 21578
+ 21495 1
+ 369 21572
= 21580 21581
+ 1361 5
+ 21583 1
= 21584 21542
all 21585
spec 23 12447 3836
spec 21586 21471 21587
spec 21582 51 21588
subst 21563 21568 21565 21579 21589
subst 21563 21565 21555 21566 21590
refl 21559
law 21592
subst 21562 21558 21555 21591 21593
+ 21496 1
+ 369 21580
= 21595 21596
spec 21586 21479 21587
spec 21597 51 21598
subst 21554 21559 21556 21594 21599
subst 21554 21556 21537 21557 21600
refl 21550
law 21602
subst 21553 21549 21537 21601 21603
+ 21497 1
+ 369 21595
= 21605 21606
spec 21586 21480 21587
spec 21607 51 21608
subst 21536 21550 21538 21604 21609
subst 21536 21538 21528 21548 21610
refl 21532
law 21612
subst 21535 21531 21528 21611 21613
+ 21498 1
+ 5 21605
= 21615 21616
spec 22 21481 18277
spec 21617 51 21618
subst 21527 21532 21529 21614 21619
subst 21527 21529 21519 21530 21620
refl 21523
law 21622
subst 21526 21522 21519 21621 21623
+ 21499 1
+ 5 21615
= 21625 21626
spec 22 21482 18277
spec 21627 51 21628
subst 21518 21523 21520 21624 21629
subst 21518 21520 21510 21521 21630
refl 21514
law 21632
subst 21517 21513 21510 21631 21633
+ 21500 1
+ 5 21625
= 21635 21636
spec 22 21483 18277
spec 21637 51 21638
subst 21509 21514 21511 21634 21639
subst 21509 21511 21485 21512 21640
refl 21505
law 21642
subst 21508 21504 21485 21641 21643
+ 21501 1
+ 51 21635
= 21645 21646
spec 10397 21484 10398
spec 21647 51 21648
subst 21503 21505 21486 21644 21649
s 21485
= 1 21502
+ 21485 0
s 21653
+ 21501 0
s 21655
= 21656 208
add0 21485
law 21658
refl 21654
law 21660
subst 21657 21653 21485 21659 21661
addS 21485 0
law 21663
subst 21503 21654 21651 21662 21664
refl 21494
law 21666
subst 21652 21494 21651 21665 21667
= 21491 208
= 21490 1
+ 1 12447
+ 1 21671
+ 51 21672
* 246 21673
+ 5 369
+ 5 21675
+ 51 21676
* 8731 21677
= 21678 1
+ 1 21480
+ 21673 21680
+ 5 21496
+ 21677 21682
= 21683 1
+ 21672 21680
+ 51 21685
+ 21676 21682
+ 51 21687
= 21688 246
= 21687 1
+ 21671 21680
+ 1 21691
+ 21675 21682
+ 5 21693
= 21694 8
= 21693 1
+ 12447 21680
+ 1 21697
+ 369 21682
+ 5 21699
= 21700 8
+ 369 8
+ 5 1249
= 21702 21703
spec 21545 1 21546
spec 21704 21480 21705
refl 21698
law 21707
subst 21701 21697 21482 21706 21708
+ 21675 1
= 21710 21703
spec 22 12447 18277
spec 21711 21680 21712
subst 21696 21698 21483 21709 21713
refl 21692
law 21715
subst 21695 21691 21483 21714 21716
+ 21676 1
+ 5 21710
= 21718 21719
spec 22 21671 18277
spec 21720 21680 21721
subst 21690 21692 21484 21717 21722
refl 21686
law 21724
subst 21689 21685 21484 21723 21725
+ 21677 1
+ 51 21718
= 21727 21728
spec 10397 21672 10398
spec 21729 21680 21730
subst 21684 21686 21485 21726 21731
* 51 21673
* 1 21673
+ 21733 21734
* 51 21677
* 5 21677
+ 21736 21737
= 21738 1
+ 21673 21734
+ 21677 21737
= 21741 21727
= 21737 1
* 1 21672
+ 52 21744
* 5 21676
+ 3846 21746
= 21747 1
+ 1 21744
+ 5 21746
= 21750 8
= 21746 1
* 1 21671
+ 12447 21753
* 5 21675
+ 369 21755
= 21756 1249
* 5 8
+ 369 59
= 21758 21759
spec 73 1 18378
spec 21760 12447 21761
refl 21754
law 21763
subst 21757 21753 21479 21762 21764
spec 21760 21671 21761
subst 21752 21754 21480 21765 21766
refl 21749
law 21768
subst 21751 21744 21480 21767 21769
+ 1 21746
= 21747 21771
refl 21745
law 21773
subst 21772 52 1 18386 21774
subst 21748 21749 21680 21770 21775
spec 18393 21672 18394
subst 21743 21745 21680 21776 21777
refl 21740
law 21779
subst 21742 21734 21680 21778 21780
+ 1 21737
= 21738 21782
= 21736 1
* 51 21672
+ 1233 21785
* 51 21676
+ 1233 21787
= 21788 1
+ 51 21785
+ 51 21787
= 21791 246
= 21787 1
* 51 21671
+ 55 21794
* 51 21675
+ 1952 21796
= 21797 1
+ 1 21794
+ 5 21796
= 21800 8
= 21796 1
* 51 12447
+ 55 21803
* 51 369
+ 1952 21805
= 21806 1
+ 1 21803
+ 5 21805
= 21809 8
spec 56 12447 3836
refl 21808
law 21812
subst 21810 21803 12447 21811 21813
+ 1 21805
= 21806 21815
refl 21804
law 21817
subst 21816 55 1 8720 21818
subst 21807 21808 21671 21814 21819
spec 10504 1 10505
spec 10503 12447 21821
subst 21802 21804 21671 21820 21822
refl 21799
law 21824
subst 21801 21794 21671 21823 21825
+ 1 21796
= 21797 21827
refl 21795
law 21829
subst 21828 55 1 8720 21830
subst 21798 21799 21672 21826 21831
spec 10503 21671 21821
subst 21793 21795 21672 21832 21833
refl 21790
law 21835
subst 21792 21785 21672 21834 21836
+ 1 21787
= 21788 21838
refl 21786
law 21840
subst 21839 1233 51 10493 21841
subst 21789 21790 21673 21837 21842
spec 10500 21672 10506
subst 21784 21786 21673 21843 21844
refl 21735
law 21846
subst 21783 21733 21673 21845 21847
subst 21739 21740 21681 21781 21848
spec 8735 1 8736
spec 8734 21673 21850
subst 21679 21735 21681 21849 21851
subst 21679 21681 21485 21732 21852
* 246 21487
* 8731 1243
= 21855 8732
= 1243 1
* 246 246
* 8731 8731
= 21859 1
+ 246 21671
spec 10396 21671 20735
* 1 246
+ 10498 21863
* 5 8731
+ 10474 21865
= 21866 1
+ 246 21863
+ 8731 21865
= 21869 10394
= 21865 1
+ 52 12447
+ 3846 369
+ 1 369
= 21873 21874
refl 21872
law 21876
subst 21875 52 1 18386 21877
spec 18393 1 18394
subst 21871 21872 21671 21878 21879
refl 21868
law 21881
subst 21870 21863 21671 21880 21882
+ 1 21865
= 21866 21884
= 10474 1
= 10483 1
+ 51 55
= 10486 246
refl 21888
law 21890
subst 21889 55 1 8720 21891
= 10483 8724
refl 10499
law 21894
subst 21893 1233 51 10493 21895
subst 21887 21888 246 21892 21896
spec 10500 1 10506
subst 21886 10499 246 21897 21898
refl 21864
law 21900
subst 21885 10498 246 21899 21901
subst 21867 21868 21861 21883 21902
spec 8734 246 21850
subst 21860 21864 21861 21903 21904
subst 21860 21861 21673 21862 21905
* 246 208
* 8731 6
= 21908 8732
refl 21907
law 21910
subst 21909 208 246 20756 21911
* 1 6
= 1243 21913
refl 21487
law 21915
subst 21914 208 246 20756 21916
subst 21857 21907 21858 21912 21917
subst 21857 21858 21673 21906 21918
refl 21854
law 21920
subst 21856 21487 21673 21919 21921
* 1 1243
= 21490 21923
refl 21488
law 21925
subst 21924 208 246 20756 21926
subst 21670 21854 21674 21922 21927
subst 21670 21674 21485 21853 21928
refl 21489
law 21930
subst 21669 21488 21485 21929 21931
subst 21493 21651 21494 21668 21932
subst 21493 21494 21486 21650 21933
subst 21492 21489 21486 21934 21931
+ 51 246
+ 51 21671
* 21936 21937
+ 51 8731
+ 51 21675
* 21939 21940
= 21941 1
+ 1 21680
+ 51 21943
+ 21937 21944
+ 5 21682
+ 51 21946
+ 21940 21947
= 21948 1
+ 21671 21944
+ 51 21950
+ 21675 21947
+ 51 21952
= 21953 246
= 21952 1
+ 12447 21944
+ 1 21956
+ 369 21947
+ 5 21958
= 21959 8
= 21958 1
+ 12447 21943
+ 51 21962
+ 369 21946
+ 51 21964
= 21965 246
= 21964 1
spec 21704 21680 21705
subst 21967 21698 21483 21709 21968
refl 21963
law 21970
subst 21966 21962 21483 21969 21971
spec 21541 21943 21547
subst 21961 21963 21510 21972 21973
refl 21957
law 21975
subst 21960 21956 21510 21974 21976
spec 21711 21944 21712
subst 21955 21957 21511 21977 21978
subst 21955 21511 21485 21512 21979
refl 21951
law 21981
subst 21954 21950 21485 21980 21982
+ 21940 1
+ 51 21710
= 21984 21985
spec 10397 21671 10398
spec 21986 21944 21987
subst 21949 21951 21486 21983 21988
* 51 21937
* 246 21937
+ 21990 21991
* 51 21940
* 8731 21940
+ 21993 21994
= 21995 1
+ 21937 21991
+ 21940 21994
= 21998 21984
= 21994 1
+ 1 21479
+ 21937 22001
+ 5 21495
+ 21940 22003
= 22004 1
+ 21671 22001
+ 51 22006
+ 21675 22003
+ 51 22008
= 22009 246
= 22008 1
+ 12447 22001
+ 1 22012
+ 369 22003
+ 5 22014
= 22015 8
spec 21704 21479 21705
refl 22013
law 22018
subst 22016 22012 21680 22017 22019
spec 21711 22001 21712
subst 22011 22013 21943 22020 22021
refl 22007
law 22023
subst 22010 22006 21943 22022 22024
spec 21986 22001 21987
subst 22005 22007 21944 22025 22026
* 1 21937
+ 21990 22028
* 5 21940
+ 21993 22030
= 22031 1
+ 21937 22028
+ 21940 22030
= 22034 21984
= 22030 1
+ 52 21753
+ 3846 21755
= 22038 1
+ 1 21753
+ 5 21755
= 22041 8
refl 22040
law 22043
subst 22042 21753 21479 21762 22044
+ 1 21755
= 22038 22046
refl 22037
law 22048
subst 22047 52 1 18386 22049
subst 22039 22040 22001 22045 22050
spec 18393 21671 18394
subst 22036 22037 22001 22051 22052
refl 22033
law 22054
subst 22035 22028 22001 22053 22055
+ 1 22030
= 22031 22057
= 21993 1
+ 1233 21794
+ 1233 21796
= 22061 1
+ 51 21794
+ 51 21796
= 22064 246
refl 22063
law 22066
subst 22065 21794 21671 21823 22067
= 22061 21827
refl 22060
law 22070
subst 22069 1233 51 10493 22071
subst 22062 22063 21937 22068 22072
spec 10500 21671 10506
subst 22059 22060 21937 22073 22074
refl 22029
law 22076
subst 22058 21990 21937 22075 22077
subst 22032 22033 22002 22056 22078
spec 8734 21937 21850
subst 22000 22029 22002 22079 22080
subst 22000 22002 21944 22027 22081
refl 21997
law 22083
subst 21999 21991 21944 22082 22084
+ 1 21994
= 21995 22086
refl 21992
law 22088
subst 22087 21990 21937 22075 22089
subst 21996 21997 21945 22085 22090
* 21939 1
+ 55 8732
= 22092 22093
spec 8735 246 8736
spec 22094 21937 22095
subst 21942 21992 21945 22091 22096
subst 21942 21945 21486 21989 22097
* 208 1
s 22099
* 21936 22100
* 21939 21476
= 22102 22092
= 21476 1
+ 21671 51
+ 21675 51
= 22106 1
+ 51 12447
+ 1 22108
spec 19708 12447 19710
+ 12447 51
+ 1 22111
+ 369 51
+ 5 22113
= 22114 8
= 1249 21874
spec 15 12447 3836
spec 22116 51 22117
refl 22112
law 22119
subst 22115 22111 22108 22118 22120
spec 21711 51 21712
subst 22107 22112 22109 22121 22122
subst 22107 22109 21937 22110 22123
s 21671
= 1 22106
+ 21671 0
s 22127
+ 21675 0
s 22129
= 22130 208
add0 21671
law 22132
refl 22128
law 22134
subst 22131 22127 21671 22133 22135
addS 21671 0
law 22137
subst 22107 22128 22125 22136 22138
refl 22105
law 22140
subst 22126 22105 22125 22139 22141
= 21476 208
= 21475 1
* 246 1
* 8731 5
= 22146 1
+ 55 12447
+ 1952 369
= 22149 21874
refl 22148
law 22151
subst 22150 55 1 8720 22152
spec 8734 1 21850
subst 22147 22148 21671 22153 22154
= 21475 64
refl 22099
law 22157
subst 22156 208 246 20756 22158
subst 22144 22145 21671 22155 22159
refl 22100
law 22161
subst 22143 22099 21671 22160 22162
subst 22104 22125 22105 22142 22163
subst 22104 22105 21937 22124 22164
refl 22101
law 22166
subst 22103 22100 21937 22165 22167
* 1 21476
= 21477 22169
s 208
= 15967 1
+ 246 51
+ 8731 51
= 22174 1
+ 51 10421
+ 51 3718
= 22177 246
refl 22176
law 22179
subst 22178 10421 246 20740 22180
spec 10396 51 20735
subst 22175 22176 21936 22181 22182
s 246
= 1 22174
+ 246 0
s 22186
+ 8731 0
s 22188
= 22189 208
add0 246
law 22191
refl 22187
law 22193
subst 22190 22186 246 22192 22194
addS 246 0
law 22196
subst 22175 22187 22184 22195 22197
refl 22173
law 22199
subst 22185 22173 22184 22198 22200
= 15967 208
refl 22171
law 22203
subst 22202 208 246 20756 22204
subst 22172 22184 22173 22201 22205
subst 22172 22173 21936 22183 22206
* 22171 22100
refl 22208
law 22209
subst 22170 22171 21936 22207 22210
subst 21478 22101 21938 22168 22211
subst 21478 21938 21486 22098 22212
subst 21478 21486 21489 21935 22213
subst 21473 208 5 21474 22214
mp 21467 21468 22215
intro 22216
mp 21464 3836 22217
intro 22218
gen 22219
mp 211 21458 22220
intro 22221
dne 22222
intro 22223
gen 22224
mp 377 21457 22225
intro 22226
imp 346 89
all 22228
= 17375 17
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
imp 646 22234
imp 22235 89
imp 22236 89
all 22237
imp 22238 89
* 208 5
spec 330 22240 3836
spec 22239 17 22241
imp 654 89
all 22243
imp 22244 89
spec 22243 1 3836
imp 17382 654
* 411 1
+ 22248 5
= 22249 542
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
imp 1032 22254
imp 22255 89
imp 22256 1041
all 22257
= 339 549
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
imp 337 22263
imp 22264 89
= 549 348
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
imp 337 22270
imp 22271 89
imp 22265 22272
all 22273
all 22274
spec 359 127 3836
spec 22275 17 22276
spec 22258 5 22277
spec 22247 1 22278
mp 346 22279 3836
mp 355 22246 22280
intro 22281
mp 22245 3836 22282
intro 22283
gen 22284
mp 22229 22242 22285
intro 22286
dne 22287
gen 22288
gen 22289
gen 22290
mp 366 22227 22291
intro 22292
mp 345 3836 17505
intro 22294
dne 22295
mp 337 3836 22296
mp 343 3836 3836
intro 22298
intro 22299
mp 345 3836 22300
intro 22301
dne 22302
spec 494 1 3836
= 1 17518
subst 22305 339 142 3836 17526
subst 4861 339 348 17527 22306
mp 349 22304 22307
intro 22308
mp 496 3836 22309
intro 22310
gen 22311
mp 342 22303 22312
intro 22313
dne 22314
mp 352 22297 22315
intro 22316
intro 22317
gen 22318
gen 22319
gen 22320
gen 22321
mp 360 22293 22322
intro 22323
= 8 313
imp 22325 89
all 22326
imp 22327 89
imp 22328 298
imp 259 22329
all 22330
imp 22331 302
imp 22332 89
imp 22333 89
imp 259 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 310 22339
all 22340
imp 1479 298
imp 259 22342
all 22343
imp 22344 215
imp 22345 89
imp 22346 89
imp 259 22347
imp 22348 89
imp 22349 89
all 22350
imp 22351 89
ind 310
= 59 183
imp 22354 89
all 22355
imp 22356 89
imp 1479 22357
imp 259 22358
all 22359
imp 117 89
imp 22360 22361
imp 22362 89
imp 22363 89
imp 250 22364
imp 22365 89
spec 22350 208 3836
mp 250 3836 20703
= 246 0
imp 22369 89
all 22370
imp 22371 89
spec 196 0 3836
spec 4520 1 4521
spec 4519 0 22374
mp 259 22375 3836
mp 1479 22376 3836
mp 22372 22373 22377
intro 22378
dne 22379
intro 22380
intro 22381
gen 22382
mp 22360 3836 22383
mp 117 22384 17357
intro 22385
mp 22363 22368 22386
intro 22387
mp 22366 22367 22388
intro 22389
mp 22352 22353 22390
= 8 591
imp 22392 89
all 22393
imp 22394 89
imp 22395 298
imp 259 22396
all 22397
imp 665 89
imp 22398 22399
imp 22400 89
imp 22401 89
imp 259 22402
imp 22403 89
imp 22404 89
all 22405
imp 22406 89
* 5 183
= 246 22408
imp 22409 89
all 22410
imp 22411 89
* 17 313
= 59 22413
imp 22414 89
all 22415
imp 22416 89
imp 22328 22417
imp 259 22418
all 22419
= 128 22408
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
imp 22420 22425
imp 22426 89
imp 22427 89
imp 22412 22428
imp 22429 89
spec 22405 21913 3836
spec 266 1 3836
spec 265 6 22432
mp 259 22433 3836
spec 250 5 3836
mp 4515 22434 22435
mp 22412 3836 22436
= 1 183
imp 22438 89
= 70 163
imp 22440 89
all 22441
imp 22442 89
imp 2786 22443
spec 279 1 3836
spec 278 5 22445
spec 22444 183 22446
imp 393 446
imp 259 22448
spec 22449 1 3836
mp 259 22450 3836
spec 281 17 8779
spec 224 183 5423
mp 22328 22453 3836
mp 22439 22454 3836
mp 317 22452 22455
mp 294 22451 22456
mp 298 22447 22457
mp 22417 3836 22458
intro 22459
= 64 22408
spec 22415 5 3836
= 2552 22413
subst 1205 1 183 3836 3877
* 1 313
= 318 22465
spec 66 183 3836
spec 22466 5 22467
subst 22463 183 1 22464 22468
mp 22461 22462 22469
intro 22470
mp 22417 3836 22471
intro 22472
mp 22439 22460 22473
intro 22474
dne 22475
intro 22476
intro 22477
gen 22478
mp 22420 3836 22479
= 8 22408
imp 22481 89
all 22482
imp 22483 89
spec 16724 1 16725
spec 8278 21913 22485
mp 136 22486 3836
spec 289 1 3836
spec 288 6 22488
mp 4515 22489 22435
mp 22484 22487 22490
mp 22424 22480 22491
intro 22492
mp 22427 22437 22493
intro 22494
mp 22430 22431 22495
intro 22496
intro 22497
mp 136 3836 3836
intro 22499
intro 22500
mp 303 3836 22501
intro 22502
dne 22503
mp 136 22498 22504
intro 22505
mp 301 3836 3836
intro 22507
intro 22508
mp 303 3836 22509
intro 22510
dne 22511
mp 301 22506 22512
intro 22513
mp 304 3836 3836
intro 22515
intro 22516
mp 306 3836 22517
intro 22518
dne 22519
mp 304 22514 22520
intro 22521
mp 306 3836 16876
intro 22523
dne 22524
mp 259 22522 22525
intro 22526
mp 307 22527 3836
mp 22407 3836 22528
intro 22529
gen 22530
mp 309 3836 22531
intro 22532
dne 22533
intro 22534
gen 22535
mp 22341 22391 22536
gen 22537
mp 312 22324 22538
intro 22539
+ 1233 1
= 22541 69
imp 22542 89
all 22543
imp 22544 89
= 22541 5
imp 22546 89
all 22547
imp 22548 89
imp 22549 259
imp 1237 22550
spec 4520 1233 4521
spec 22551 59 22552
= 51 1233
imp 12386 259
spec 125 51 3836
spec 22555 1233 22556
= 1 1233
refl 1233
law 22559
subst 22558 1233 51 10493 22560
mp 22554 22557 22561
mp 1237 22553 22562
= 22541 163
imp 22564 89
all 22565
imp 22566 89
imp 259 22567
imp 523 22568
= 17901 761
imp 22570 89
all 22571
imp 22572 89
imp 123 22573
imp 389 22574
all 22575
spec 17916 5 17917
spec 22576 51 22577
spec 22569 1 22578
mp 255 22579 3836
mp 259 22580 3836
mp 22545 22563 22581
intro 22582
intro 22583
gen 22584
gen 22585
mp 267 22540 22586
intro 22587
= 51 1959
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
imp 1957 22593
imp 22594 89
= 51 348
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
imp 337 22600
imp 22601 89
s 4077
+ 22603 1
= 22604 1976
imp 22605 89
all 22606
imp 22607 89
+ 1981 4077
= 51 22609
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
imp 22608 22614
imp 22615 89
imp 22602 22616
imp 1970 22617
all 22618
all 22619
imp 22595 89
imp 22620 22621
imp 22622 89
imp 22623 89
imp 22595 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
spec 2003 51 3836
s 1233
= 846 22631
imp 22632 89
all 22633
imp 22634 89
* 1 22631
+ 22636 51
= 51 22637
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 22635 22642
imp 22643 89
* 183 51
s 22645
= 7 22646
imp 22647 89
all 22648
imp 22649 89
* 1 22646
+ 22651 5
= 51 22652
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
imp 22650 22657
imp 22658 89
* 1974 51
s 22660
= 9673 22661
imp 22662 89
all 22663
imp 22664 89
* 1 22661
+ 22666 4081
= 51 22667
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
imp 22665 22672
imp 22673 89
imp 22659 22674
imp 1970 22675
all 22676
all 22677
imp 22644 89
imp 22678 22679
imp 22680 89
imp 22681 89
imp 22644 22682
imp 22683 89
spec 22627 51 3836
= 6732 22631
spec 22633 0 3836
= 1 22631
= 22631 1
= 22631 208
refl 22631
law 22691
subst 22690 1233 51 10493 22692
subst 22689 845 6736 6749 22693
subst 22688 22631 6736 22694 22692
subst 6735 6736 22631 22695 6760
mp 22686 22687 22696
intro 22697
mp 22635 3836 22698
* 0 22631
+ 22700 51
= 51 22701
spec 22639 0 3836
= 1 22701
= 22701 1
= 22701 10421
= 22700 1
* 0 6736
spec 49 6736 3836
= 22700 48
refl 22700
law 22711
subst 22710 22631 6736 22694 22712
subst 22707 22708 0 22709 22713
refl 22701
law 22715
subst 22706 22700 0 22714 22716
subst 22705 5628 51 5629 22717
subst 22704 22701 51 22718 22716
mp 22702 22703 22719
intro 22720
mp 22641 22699 22721
intro 22722
mp 22644 3836 22723
mp 22678 3836 10724
mp 22644 22725 22723
intro 22726
mp 22681 22724 22727
intro 22728
mp 22684 22685 22729
intro 22730
mp 22629 22630 22731
intro 22732
gen 22733
mp 2006 22588 22734
intro 22735
mp 1204 12385 3836
= 3147 751
imp 22738 89
all 22739
imp 22740 89
= 3147 4062
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
imp 1211 22746
spec 22747 1 3836
mp 1211 22748 3836
spec 10048 127 10050
mp 298 22750 3836
mp 2806 22751 3836
= 12406 4062
imp 22753 89
all 22754
imp 22755 89
imp 2602 1154
imp 1773 22757
imp 944 2602
imp 3854 22759
all 22760
spec 1158 5 3836
spec 22761 17 22762
spec 22758 127 22763
mp 2786 22764 3836
mp 1773 22765 3836
= 12412 2993
imp 22767 89
all 22768
imp 22769 89
* 1361 59
= 22771 4062
spec 22768 59 3836
* 12411 69
= 22774 4065
subst 3955 69 394 3836 3960
subst 2969 394 69 22776 9893
= 22774 1751
subst 4018 70 142 3836 4020
subst 4992 142 70 22779 4994
= 22774 1
* 69 70
* 378 163
= 1 22783
= 22783 1
* 1069 70
* 929 163
= 22787 4215
refl 22786
law 22789
subst 22788 70 2552 4211 22790
= 22783 19611
refl 22782
law 22793
subst 22792 69 1069 3958 22794
subst 22785 22786 20227 22791 22795
subst 22785 20227 20163 20282 22796
subst 22784 22782 20163 22797 22794
* 1361 64
* 12411 1069
= 22800 1
* 17 21421
* 127 21001
= 22803 268
refl 22802
law 22805
subst 22804 21421 12515 21439 22806
* 127 268
= 12412 22808
spec 4231 17 4232
spec 22809 64 22810
subst 22801 22802 20516 22807 22811
subst 22801 20516 20163 20563 22812
= 22774 12412
refl 22771
law 22815
subst 22814 59 64 9991 22816
subst 22781 22799 20163 22813 22817
subst 22781 20163 22782 22798 22818
subst 22778 70 142 22780 22819
subst 22775 69 394 22777 22820
mp 22772 22773 22821
intro 22822
mp 22770 3836 22823
intro 22824
gen 22825
mp 2805 22766 22826
intro 22827
dne 22828
mp 22756 3836 22829
intro 22830
gen 22831
mp 526 22752 22832
intro 22833
dne 22834
mp 22741 22749 22835
intro 22836
mp 298 22837 12596
intro 22838
mp 1211 22839 12603
intro 22840
mp 3191 22841 3836
mp 89 3836 22842
intro 22843
gen 22844
mp 3193 22737 22845
intro 22846
dne 22847
intro 22848
dne 22849
intro 22850
intro 22851
gen 22852
mp 1813 3836 22853
imp 22741 89
imp 1211 22855
spec 22856 1 3836
mp 1211 22857 3836
= 268 378
imp 22859 89
all 22860
imp 22861 89
= 12406 5
imp 22863 89
all 22864
imp 22865 89
imp 2602 22866
imp 12410 22867
= 12412 17
imp 22869 89
all 22870
imp 22871 89
imp 944 12434
imp 22872 22873
all 22874
spec 1158 12447 3836
spec 22875 17 22876
spec 22868 69 22877
mp 3170 22878 3836
= 69 69
spec 22860 5 3836
mp 22880 22881 3960
intro 22882
mp 22862 22879 22883
mp 3233 22858 22884
intro 22885
intro 22886
gen 22887
mp 3173 3836 22888
= 70 378
imp 22890 89
all 22891
imp 22892 89
= 12406 127
imp 22894 89
all 22895
imp 22896 89
imp 1154 22866
imp 22897 22898
spec 22875 5 22876
spec 22899 69 22900
mp 3155 22901 3836
= 1069 69
spec 22891 17 3836
mp 22903 22904 3961
intro 22905
mp 22893 22902 22906
mp 3233 22858 22907
intro 22908
intro 22909
gen 22910
mp 3214 22889 22911
intro 22912
mp 3239 22854 22913
intro 22914
intro 22915
mp 3243 3836 22916
imp 2806 89
= 70 761
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
imp 2935 22923
imp 22918 22924
imp 1405 22925
spec 3222 1 3836
spec 3221 17 22927
spec 22926 5 22928
mp 1211 22929 3836
mp 1170 22930 3836
mp 1126 22931 3836
= 59 369
imp 22933 89
all 22934
imp 22935 89
= 70 1361
imp 22937 89
all 22938
imp 22939 89
imp 22866 944
imp 22940 22941
spec 1157 12447 10049
spec 22942 69 22943
= 12447 12447
spec 22934 1 3836
refl 12447
law 22947
mp 22945 22946 22948
intro 22949
mp 22936 22944 22950
mp 3233 22951 3836
mp 1836 22932 22952
mp 89 3836 22953
intro 22954
= 3147 929
imp 22956 89
all 22957
imp 22958 89
imp 22959 3155
imp 3155 22959
imp 22961 89
imp 22960 22962
= 59 1361
imp 22964 89
all 22965
imp 22966 89
imp 22967 1846
all 22968
= 59 4070
imp 22970 89
all 22971
imp 22972 89
imp 22973 446
imp 446 22973
imp 22975 89
imp 22974 22976
imp 22977 89
imp 9946 22978
imp 9950 527
imp 527 9950
imp 22981 89
imp 22980 22982
imp 22983 89
imp 1832 22984
all 22985
spec 1844 5 3836
spec 22986 17 22987
spec 22979 12447 22988
imp 1848 89
imp 1848 22990
imp 22991 89
imp 22969 22992
imp 22992 22969
imp 22994 89
imp 22993 22995
= 59 12411
imp 22997 89
all 22998
imp 22999 89
imp 23000 1811
all 23001
imp 1813 3135
imp 23003 89
imp 23002 23004
imp 23004 23002
imp 23006 89
imp 23005 23007
imp 23008 89
spec 3144 1 3836
spec 3143 1 23010
spec 23009 17 23011
mp 22994 3836 3836
intro 23013
intro 23014
mp 22996 23012 23015
intro 23016
dne 23017
imp 1848 1170
imp 1170 1848
imp 23020 89
imp 23019 23021
spec 2942 1 3836
spec 2941 17 23023
mp 1211 23024 3836
mp 23020 3836 3836
intro 23026
intro 23027
mp 23022 23025 23028
intro 23029
dne 23030
mp 1120 12390 10102
mp 12386 23032 3878
intro 23033
imp 398 1846
all 23035
imp 23036 3224
imp 1777 1830
all 23038
imp 23039 3057
all 23040
spec 3228 17 3836
spec 23041 5 23042
spec 23037 1 23043
mp 3225 23044 3836
mp 446 23045 3836
mp 298 23046 3836
mp 1203 23034 23047
intro 23048
mp 1170 23031 23049
mp 1848 3836 23050
mp 1848 23051 23050
intro 23052
mp 22992 23018 23053
mp 22969 22989 23054
mp 22960 3836 3836
intro 23056
intro 23057
mp 22963 23055 23058
intro 23059
dne 23060
subst 22866 69 1069 3958 3836
mp 22959 23061 23062
mp 3155 13034 23063
mp 89 3836 23064
intro 23065
mp 1126 22955 23066
intro 23067
dne 23068
mp 89 3836 23069
intro 23070
spec 3287 1 3836
mp 1211 23072 3836
imp 3233 3170
imp 3170 3233
imp 23075 89
imp 23074 23076
imp 22967 1830
all 23078
imp 3132 527
imp 527 3132
imp 23081 89
imp 23080 23082
imp 23083 89
imp 1848 23084
= 59 3030
imp 23086 89
all 23087
imp 23088 89
imp 23089 398
imp 398 23089
imp 23091 89
imp 23090 23092
imp 23093 89
imp 1832 23094
all 23095
spec 1844 17 3836
spec 23096 5 23097
spec 23085 12447 23098
imp 1832 89
imp 1832 23100
imp 23101 89
imp 23079 23102
imp 23102 23079
imp 23104 89
imp 23103 23105
spec 23009 5 23011
mp 23104 3836 3836
intro 23108
intro 23109
mp 23106 23107 23110
intro 23111
dne 23112
imp 1832 1126
imp 1126 1832
imp 23115 89
imp 23114 23116
spec 2941 5 23023
mp 1211 23118 3836
mp 23115 3836 3836
intro 23120
intro 23121
mp 23117 23119 23122
intro 23123
dne 23124
mp 1126 23125 23049
mp 1832 3836 23126
mp 1832 23127 23126
intro 23128
mp 23102 23113 23129
mp 23079 23099 23130
mp 23074 3836 3836
intro 23132
intro 23133
mp 23077 23131 23134
intro 23135
dne 23136
mp 3233 23137 3836
mp 3170 23073 23138
mp 89 3836 23139
intro 23140
mp 1170 23071 23141
intro 23142
dne 23143
intro 23144
intro 23145
gen 23146
intro 23147
mp 3214 3836 3836
intro 23149
intro 23150
mp 3238 3836 23151
intro 23152
dne 23153
mp 3214 23148 23154
intro 23155
mp 3173 3836 3836
intro 23157
intro 23158
mp 3238 3836 23159
intro 23160
dne 23161
mp 3173 23156 23162
intro 23163
mp 3239 3836 3836
intro 23165
intro 23166
mp 3241 3836 23167
intro 23168
dne 23169
mp 3239 23164 23170
intro 23171
mp 1813 3836 3836
intro 23173
intro 23174
mp 3241 3836 23175
intro 23176
dne 23177
mp 1813 23172 23178
intro 23179
mp 3242 23180 3836
intro 23181
mp 3244 22917 23182
intro 23183
gen 23184
gen 23185
mp 3249 22736 23186
intro 23187
spec 3224 1 3836
mp 446 23189 3836
mp 298 23190 3836
intro 23191
intro 23192
intro 23193
gen 23194
gen 23195
gen 23196
mp 3229 23188 23197
intro 23198
mp 1154 3836 9984
intro 23200
intro 23201
intro 23202
intro 23203
gen 23204
gen 23205
gen 23206
mp 3223 23199 23207
intro 23208
= 1362 17
imp 23210 89
all 23211
imp 23212 89
= 184 1361
imp 23214 89
all 23215
imp 23216 89
= 695 12411
imp 23218 89
all 23219
imp 23220 89
+ 12411 1
= 23222 5
imp 23223 89
all 23224
imp 23225 89
imp 23226 5026
imp 23221 23227
spec 8133 369 8134
spec 23228 5 23229
= 7 12411
imp 23231 89
all 23232
imp 23233 89
+ 15318 1
= 23235 163
imp 23236 89
all 23237
imp 23238 89
imp 136 23239
imp 523 23240
imp 1861 23241
+ 14952 1
= 23243 761
imp 23244 89
all 23245
imp 23246 89
imp 123 23247
imp 255 23248
imp 2598 23249
all 23250
= 23243 163
imp 23252 89
all 23253
imp 23254 89
imp 123 23255
imp 255 23256
imp 1861 23257
all 23258
all 23259
spec 1306 51 3836
spec 23260 5 23261
spec 23251 5 23262
spec 23242 5 23263
spec 3165 5 3836
mp 1405 23265 3836
mp 1221 23264 23266
spec 3210 5 3836
mp 1405 23268 3836
mp 255 23267 23269
mp 10650 23270 10652
subst 23234 1952 5 10430 23271
mp 23217 23230 23272
= 12406 17
imp 23274 89
all 23275
imp 23276 89
imp 207 23226
imp 12434 23278
spec 1347 369 3836
spec 23279 5 23280
imp 298 1205
imp 1205 298
imp 23283 89
imp 23282 23284
spec 1885 1 3836
spec 1884 5 23286
mp 1211 23287 3836
mp 1405 23288 3836
mp 23282 3836 3836
intro 23290
intro 23291
mp 23285 23289 23292
intro 23293
dne 23294
spec 22942 5 22943
mp 22936 23296 22950
mp 3155 23297 3836
mp 298 23295 23298
subst 3170 1 5 23299 3836
mp 23277 23281 23300
intro 10179
intro 23302
mp 1404 3836 23303
intro 23304
dne 23305
mp 1221 12580 23306
mp 255 12578 23307
mp 12577 23308 12583
intro 23309
mp 1340 23301 23310
mp 23213 23273 23311
mp 8215 8216 23312
intro 23313
intro 23314
gen 23315
intro 23316
gen 23317
mp 3216 23209 23318
intro 23319
mp 1120 10230 10102
intro 23321
gen 23322
mp 3211 23320 23323
intro 23324
mp 844 23325 4505
intro 23326
mp 817 23327 4791
intro 23328
imp 3287 89
imp 23330 89
all 23331
imp 23332 89
= 3147 394
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
imp 1211 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 12410 89
imp 1405 23344
imp 23345 89
spec 23341 5 3836
mp 1405 3836 3836
mp 12410 23348 12566
intro 23349
mp 23346 23347 23350
intro 23351
mp 23343 3836 23352
intro 23353
gen 23354
mp 297 3836 23355
intro 23356
dne 23357
intro 23358
mp 298 23359 12596
intro 23360
mp 1211 23361 12603
intro 23362
mp 3191 23363 3836
mp 23333 3836 23364
intro 23365
gen 23366
mp 3193 22737 23367
intro 23368
dne 23369
intro 23370
intro 23371
gen 23372
gen 23373
mp 3209 23329 23374
intro 23375
spec 3195 1 3836
mp 1204 23377 3836
intro 23378
mp 3195 3836 23379
all 3190
imp 1211 1170
spec 23382 1 3836
mp 1211 23383 3836
mp 298 23384 3836
intro 23385
mp 298 23386 12596
intro 23387
mp 1211 23388 12603
intro 23389
mp 3191 23390 3836
mp 89 3836 23391
intro 23392
gen 23393
mp 3193 3836 23394
intro 23395
dne 23396
intro 23397
spec 1475 1 3836
mp 1211 23399 3836
subst 944 5 51 3836 3836
mp 1471 23400 23401
intro 23402
intro 23403
gen 23404
mp 23381 23398 23405
intro 23406
intro 23407
mp 3197 23380 23408
intro 23409
gen 23410
mp 3201 23376 23411
intro 23412
spec 1472 1 3836
mp 1471 23414 3836
mp 1203 23034 23415
intro 23416
intro 23417
gen 23418
mp 1476 23413 23419
intro 23420
spec 1466 1 3836
spec 1465 51 23422
mp 1471 23423 3836
spec 97 1 3836
mp 97 23424 23425
intro 23426
gen 23427
mp 1473 23421 23428
intro 23429
imp 207 136
imp 1154 23431
spec 1347 5 3836
spec 23432 1 23433
mp 944 23434 3836
mp 207 23435 3836
mp 123 8101 23436
mp 1340 12576 3836
mp 219 23437 23438
mp 119 3836 23439
intro 23440
subst 119 0 5 12583 3836
intro 23442
= 48 17
imp 23444 89
all 23445
imp 23446 89
spec 1338 5 3836
subst 446 1 0 3836 3836
mp 23447 23448 23449
mp 781 23443 23450
subst 1205 1 5 23451 3877
mp 119 3836 23452
intro 23453
mp 207 23441 23454
intro 23455
dne 23456
mp 119 3836 23457
intro 23458
subst 768 0 1 5446 3836
intro 23460
spec 1338 1 3836
subst 298 5 0 3836 3836
mp 1337 23462 23463
mp 206 23461 23464
mp 119 3836 23465
intro 23466
mp 1340 23459 23467
intro 23468
dne 23469
intro 23470
intro 23471
gen 23472
gen 23473
mp 1467 23430 23474
intro 23475
imp 409 3195
all 23477
all 23478
= 7 6
imp 23480 89
all 23481
imp 23482 89
= 7 183
imp 23484 89
all 23485
imp 23486 89
imp 23487 3195
spec 23478 208 3836
spec 23488 1 23489
spec 107 208 3836
mp 23483 23490 23491
gen 23492
intro 23493
all 23488
imp 23478 23495
all 23496
imp 9015 3195
all 23498
ind 23478
mp 23499 23500 19849
imp 12387 1120
imp 259 23502
spec 225 51 3836
spec 23503 1 23504
mp 259 23505 8802
subst 1203 51 1 3836 12950
mp 1203 3836 23507
intro 23508
mp 12387 23506 23509
mp 1120 10118 23510
mp 1212 23511 3836
imp 23382 89
imp 23513 89
all 23514
imp 23515 89
imp 453 3195
spec 23517 1 3836
mp 409 23518 3836
mp 1204 23519 12393
imp 1211 2787
imp 23521 89
imp 23522 89
all 23523
imp 23524 89
spec 23523 1 3836
mp 446 12405 10053
intro 23527
mp 23513 23526 23528
intro 23529
intro 23530
mp 298 23531 12596
intro 23532
mp 1211 23533 12603
intro 23534
mp 3191 23535 3836
mp 23525 3836 23536
intro 23537
gen 23538
mp 3193 23520 23539
intro 23540
dne 23541
intro 23542
mp 409 23543 10128
intro 23544
mp 1120 23545 10133
intro 23546
mp 1351 23547 10141
intro 23548
mp 298 23549 10146
intro 23550
mp 1354 23551 3836
mp 23516 3836 23552
intro 23553
gen 23554
mp 1356 23512 23555
intro 23556
dne 23557
mp 3194 3836 23558
intro 23559
imp 92 89
imp 1211 23561
imp 23562 89
spec 3192 1 3836
spec 92 1 3836
mp 92 12405 23565
intro 23566
mp 23563 23564 23567
intro 23568
mp 3194 3836 23569
intro 23570
mp 1212 23560 23571
intro 23572
dne 23573
mp 3194 3836 23574
intro 23575
imp 3189 1116
imp 23577 89
spec 3192 845 3836
spec 102 845 3836
subst 1115 0 1 5446 23580
mp 1115 12343 23581
intro 23582
mp 23578 23579 23583
intro 23584
mp 3194 3836 23585
intro 23586
mp 207 23576 23587
intro 23588
dne 23589
intro 23590
intro 23591
imp 786 3195
spec 23593 1 3836
imp 136 201
imp 2029 23595
spec 8191 5 8192
spec 23596 17 23597
mp 409 23598 3836
spec 15955 17 15956
mp 616 23600 3836
mp 405 23599 23601
mp 453 23594 23602
intro 23603
gen 23604
mp 23478 23592 23605
intro 23606
gen 23607
intro 23608
gen 23609
mp 23497 23501 23610
mp 23479 23494 23611
mp 3196 23476 23612
intro 23613
imp 3182 89
imp 8776 23615
imp 1120 23616
all 23617
* 845 845
= 3098 23619
imp 23620 89
all 23621
imp 23622 89
= 3098 1243
imp 23624 89
all 23625
imp 23626 89
imp 219 23615
imp 1120 23628
all 23629
imp 23630 3189
imp 23627 23631
imp 1135 23632
spec 1409 845 3836
spec 23633 51 23634
mp 1135 23635 6763
+ 1121 51
= 23637 23619
spec 23621 51 3836
= 23637 1
+ 51 6736
+ 51 23641
= 1 23619
= 23619 1
* 6736 6736
= 23645 1
+ 6736 6736
+ 6736 1
= 23648 21936
spec 10397 51 10398
spec 23649 6736 23650
* 51 6736
+ 23652 23652
= 23653 1
+ 6736 23652
= 23655 23648
= 23652 1
+ 1233 1233
= 23658 1
+ 51 1233
= 23660 246
refl 23660
law 23662
subst 23661 1233 51 10493 23663
+ 1 1233
= 23658 23665
refl 23658
law 23667
subst 23666 1233 51 10493 23668
subst 23659 23660 6736 23664 23669
spec 10500 51 10506
subst 23657 23658 6736 23670 23671
refl 23655
law 23673
subst 23656 23652 6736 23672 23674
+ 1 23652
= 23653 23676
refl 23653
law 23678
subst 23677 23652 6736 23672 23679
subst 23654 23655 23647 23675 23680
spec 8730 6736 8737
subst 23646 23653 23647 23681 23682
subst 23646 23647 23642 23651 23683
* 6736 845
= 23685 8711
refl 23685
law 23687
subst 23686 845 6736 6749 23688
* 1 845
= 23619 23690
refl 23619
law 23692
subst 23691 845 6736 6749 23693
subst 23644 23685 23645 23689 23694
subst 23644 23645 23642 23684 23695
subst 23643 23619 23642 23696 23693
+ 23641 51
= 23698 1
+ 6736 51
+ 51 23700
= 23701 246
spec 23649 51 23650
refl 23701
law 23704
subst 23702 23700 23641 23703 23705
+ 23641 1
+ 51 23648
= 23707 23708
spec 10397 6736 10398
spec 23709 51 23710
subst 23699 23701 23642 23706 23711
= 23637 10421
= 1121 1
s 6736
= 1 23700
= 23700 1
s 6753
= 23718 208
refl 23718
law 23720
subst 23719 6753 6736 6755 23721
addS 6736 0
law 23723
subst 23717 23718 23715 23722 23724
refl 23700
law 23726
subst 23716 23700 23715 23725 23727
= 1121 208
refl 1121
law 23730
subst 23729 845 6736 6749 23731
subst 23714 23715 23700 23728 23732
subst 23714 23700 23641 23703 23733
refl 23637
law 23735
subst 23713 1121 23641 23734 23736
subst 23640 23698 23642 23712 23737
subst 23640 23642 23619 23697 23738
mp 23638 23639 23739
intro 23740
mp 23623 23636 23741
= 846 51
imp 23743 89
all 23744
imp 23745 89
spec 196 51 3836
imp 123 1120
imp 1221 23748
all 23749
spec 140 845 3836
spec 23750 1 23751
spec 23749 51 23752
mp 1120 23753 3836
mp 8776 23754 3836
mp 23746 23747 23755
intro 23756
intro 23757
intro 23758
gen 23759
mp 23618 23742 23760
mp 3189 23614 23761
intro 23762
= 1249 142
imp 23764 89
all 23765
imp 23766 89
imp 10239 89
imp 23767 23768
imp 23769 89
imp 23770 123
all 23771
imp 23772 1170
imp 1120 23773
all 23774
imp 23775 89
imp 1221 23776
imp 23777 89
imp 1405 23778
imp 23778 1405
imp 23780 89
imp 23779 23781
spec 1394 5 3836
mp 23780 3836 3836
intro 23784
intro 23785
mp 23782 23783 23786
intro 23787
dne 23788
imp 294 2787
imp 1120 23790
spec 23791 1 3836
mp 1120 23792 3836
imp 5026 89
imp 23794 294
spec 1162 5 3836
spec 23795 1 23796
imp 23770 89
all 23798
spec 1289 17 3836
= 592 142
imp 23801 89
all 23802
imp 23803 89
spec 196 127 3836
* 313 313
+ 23806 1
= 23807 142
imp 23808 89
all 23809
imp 23810 89
= 592 23806
imp 23812 89
all 23813
imp 23814 89
* 591 591
= 4892 23816
imp 23817 89
all 23818
imp 23819 89
+ 23816 1
= 23821 5
imp 23822 89
all 23823
imp 23824 89
imp 23825 5054
imp 23820 23826
= 4944 17
imp 23828 89
all 23829
imp 23830 89
= 4944 5
imp 23832 89
all 23833
imp 23834 89
imp 123 23835
imp 23831 23836
all 23837
* 183 183
spec 140 313 3836
spec 23838 23839 23840
spec 23827 127 23841
mp 23815 23842 3836
= 23807 369
imp 23844 89
all 23845
imp 23846 89
= 23821 1361
imp 23848 89
all 23849
imp 23850 89
= 1362 5
imp 23852 89
all 23853
imp 23854 89
imp 23855 23825
imp 23851 23856
* 593 593
+ 23858 1
= 23859 17
imp 23860 89
all 23861
imp 23862 89
= 23859 5
imp 23864 89
all 23865
imp 23866 89
imp 123 23867
imp 23863 23868
all 23869
spec 140 23839 3836
spec 23870 12447 23871
spec 23857 127 23872
= 23821 69
imp 23874 89
all 23875
imp 23876 89
imp 4809 23877
imp 8130 23878
= 4892 127
imp 23880 89
all 23881
imp 23882 89
= 5200 163
imp 23884 89
all 23885
imp 23886 89
imp 123 23887
imp 23883 23888
all 23889
= 4944 127
imp 23891 89
all 23892
imp 23893 89
= 5271 163
imp 23895 89
all 23896
imp 23897 89
imp 123 23898
imp 23894 23899
all 23900
all 23901
spec 172 183 3836
spec 23902 1 23903
spec 23890 183 23904
spec 23879 1 23905
imp 136 4809
imp 1294 23907
= 4892 17
imp 23909 89
all 23910
imp 23911 89
imp 123 5054
imp 23912 23913
all 23914
spec 140 183 3836
spec 23915 5 23916
spec 23908 1 23917
mp 6898 23918 3836
= 1249 394
imp 23920 89
all 23921
imp 23922 89
= 4892 1243
imp 23924 89
all 23925
imp 23926 89
imp 23927 89
imp 23923 23928
imp 23929 89
imp 23930 136
spec 23931 1 3836
mp 23770 23932 3836
mp 123 23919 23933
mp 5026 23906 23934
mp 5026 23935 23934
mp 23847 23873 23936
mp 23767 3836 3836
intro 23938
intro 23939
mp 23769 3836 23940
intro 23941
dne 23942
mp 23767 23937 23943
mp 23811 23843 23944
mp 23804 23805 23945
mp 89 3836 23946
intro 23947
gen 23948
mp 23799 23800 23949
intro 23950
dne 23951
intro 23952
mp 1160 23797 23953
mp 219 23793 23954
mp 446 23955 3836
intro 23956
intro 23957
intro 23958
gen 23959
mp 23775 10179 23960
intro 23961
mp 23778 23789 23962
intro 23963
intro 23964
intro 23965
gen 23966
gen 23967
mp 1410 23763 23968
intro 23969
imp 1377 89
all 23971
spec 1289 5 3836
imp 5026 1212
imp 1861 23974
imp 1154 23975
spec 1225 5 3836
spec 23976 17 23977
mp 2786 23978 3836
mp 1221 23979 3836
imp 201 5026
imp 4869 23981
spec 8133 208 8134
spec 23982 17 23983
spec 17842 1 17843
imp 23770 136
spec 23986 1 3836
mp 1377 23987 3836
mp 123 23985 23988
mp 188 23984 23989
imp 23770 786
spec 1319 17 3836
mp 1861 3836 3836
intro 23993
intro 23994
mp 1866 3836 23995
intro 23996
dne 23997
mp 1861 23992 23998
spec 23991 1 23999
mp 1377 24000 3836
mp 453 23990 24001
mp 2029 23980 24002
mp 1867 24003 3836
mp 89 3836 24004
intro 24005
gen 24006
mp 23972 23973 24007
intro 24008
dne 24009
intro 24010
intro 24011
intro 24012
gen 24013
mp 1386 10103 24014
intro 24015
intro 24016
mp 1390 3836 24017
imp 23930 123
all 24019
imp 24020 2787
imp 1120 24021
spec 24022 1 3836
spec 1343 1 3836
spec 1342 17 24024
= 64 17
spec 444 5 3836
subst 9549 59 17 3836 9994
mp 24026 24027 24028
intro 24029
mp 446 24025 24030
spec 10226 17 10227
mp 3400 24032 10229
mp 1861 24033 3836
mp 523 4511 24034
mp 4508 24035 4538
intro 24036
mp 1760 24031 24037
mp 206 24038 8799
intro 24039
mp 4429 8798 24040
mp 259 23505 24041
imp 5026 769
spec 204 5 3836
spec 24043 17 24044
mp 2029 24045 3836
subst 1424 51 1 3878 3884
subst 9988 59 5 24047 9993
subst 768 59 17 3836 24048
mp 1714 24046 24049
intro 24050
mp 1203 24051 23507
intro 24052
mp 12387 24042 24053
mp 1120 24023 24054
= 1362 142
imp 24056 89
all 24057
imp 24058 89
= 23222 394
imp 24060 89
all 24061
imp 24062 89
imp 24063 23931
= 1362 542
imp 24065 89
all 24066
imp 24067 89
= 1249 542
imp 24069 89
all 24070
imp 24071 89
= 4944 1243
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
imp 24072 24077
imp 24078 89
imp 24079 123
imp 24068 24080
all 24081
spec 1381 127 3836
spec 24082 5 24083
spec 24064 1 24084
all 789
imp 24086 89
= 1362 378
imp 24088 89
all 24089
imp 24090 89
= 23222 751
imp 24092 89
all 24093
imp 24094 89
= 2980 5
imp 24096 89
all 24097
imp 24098 89
imp 24099 23226
imp 24095 24100
+ 12421 1
= 24102 17
imp 24103 89
all 24104
imp 24105 89
= 24102 5
imp 24107 89
all 24108
imp 24109 89
imp 123 24110
imp 24106 24111
all 24112
spec 140 369 3836
spec 24113 69 24114
spec 24101 127 24115
= 23222 761
imp 24117 89
all 24118
imp 24119 89
imp 136 24120
imp 20708 24121
= 143 394
imp 24123 89
all 24124
imp 24125 89
= 162 1586
imp 24127 89
all 24128
imp 24129 89
imp 123 24130
imp 24126 24131
all 24132
= 4396 163
imp 24134 89
all 24135
imp 24136 89
imp 123 24137
imp 4852 24138
all 24139
all 24140
spec 172 5 3836
spec 24141 17 24142
spec 24133 5 24143
spec 24122 5 24144
imp 132 89
imp 22399 393
spec 221 17 3836
spec 24147 5 24148
mp 24146 24149 3836
mp 405 24145 24150
mp 10650 24151 10652
mp 24091 24116 24152
imp 3908 24099
spec 125 69 3836
spec 24154 127 24155
mp 3146 24156 3836
mp 24087 24153 24157
mp 24059 24085 24158
mp 23770 24159 3836
intro 24160
gen 24161
mp 23772 24055 24162
mp 446 24163 24030
mp 89 3836 24164
intro 24165
all 23986
spec 24022 5 3836
mp 1221 24168 3836
= 23222 142
imp 24170 89
all 24171
imp 24172 89
= 24102 394
imp 24174 89
all 24175
imp 24176 89
imp 23930 665
imp 24177 24178
spec 24082 17 24083
spec 24179 1 24180
= 23222 378
imp 24182 89
all 24183
imp 24184 89
= 24102 751
imp 24186 89
all 24187
imp 24188 89
imp 24099 24110
imp 24189 24190
+ 12791 1
= 24192 17
imp 24193 89
all 24194
imp 24195 89
= 24192 5
imp 24197 89
all 24198
imp 24199 89
imp 123 24200
imp 24196 24201
all 24202
spec 140 1361 3836
spec 24203 69 24204
spec 24191 127 24205
= 24102 761
imp 24207 89
all 24208
imp 24209 89
imp 665 24210
imp 8337 24211
= 4396 1586
imp 24213 89
all 24214
imp 24215 89
imp 123 24216
imp 8351 24217
all 24218
= 4332 163
imp 24220 89
all 24221
imp 24222 89
imp 123 24223
imp 8363 24224
all 24225
all 24226
spec 172 17 3836
spec 24227 17 24228
spec 24219 17 24229
spec 24212 5 24230
mp 8333 24231 8378
mp 132 24232 3836
mp 24185 24206 24233
mp 24087 24234 24157
mp 24173 24181 24235
mp 23770 24236 3836
intro 24237
gen 24238
mp 24167 24169 24239
mp 2786 24240 3836
mp 89 3836 24241
intro 24242
mp 215 24166 24243
intro 24244
dne 24245
mp 89 3836 24246
intro 24247
gen 24248
mp 297 3836 24249
intro 24250
dne 24251
intro 24252
mp 409 24253 10128
intro 24254
mp 1120 24255 10133
intro 24256
mp 1351 24257 10141
intro 24258
mp 298 24259 10146
intro 24260
mp 1354 24261 3836
mp 89 3836 24262
intro 24263
gen 24264
mp 1356 10120 24265
intro 24266
dne 24267
intro 24268
dne 24269
intro 24270
mp 1386 3836 3836
intro 24272
intro 24273
mp 1388 3836 24274
intro 24275
dne 24276
mp 1386 24271 24277
intro 24278
mp 1388 3836 10088
intro 24280
dne 24281
mp 1120 24279 24282
intro 24283
mp 1389 24284 3836
intro 24285
mp 1391 24018 24286
intro 24287
gen 24288
mp 1395 23970 24289
intro 24290
spec 1161 5 10333
= 695 127
imp 24293 89
all 24294
imp 24295 89
spec 196 17 3836
+ 1243 1
= 24298 127
imp 24299 89
all 24300
imp 24301 89
= 592 23839
imp 24303 89
all 24304
imp 24305 89
+ 23839 1
= 24307 5
imp 24308 89
all 24309
imp 24310 89
imp 24311 4809
imp 24306 24312
spec 23915 21487 23916
spec 24313 17 24314
mp 1374 3836 3836
intro 24316
intro 24317
mp 1376 3836 24318
intro 24319
dne 24320
mp 1374 24315 24321
= 24298 1361
imp 24323 89
all 24324
imp 24325 89
= 24307 12411
imp 24327 89
all 24328
imp 24329 89
imp 23226 24311
imp 24330 24331
= 23807 17
imp 24333 89
all 24334
imp 24335 89
= 23807 5
imp 24337 89
all 24338
imp 24339 89
imp 123 24340
imp 24336 24341
all 24342
spec 140 21487 3836
spec 24343 369 24344
spec 24332 17 24345
= 24307 163
imp 24347 89
all 24348
imp 24349 89
imp 201 24350
imp 2029 24351
+ 20964 1
= 24353 761
imp 24354 89
all 24355
imp 24356 89
imp 123 24357
imp 7147 24358
all 24359
+ 20809 1
= 24361 163
imp 24362 89
all 24363
imp 24364 89
imp 123 24365
imp 1294 24366
all 24367
all 24368
spec 172 208 3836
spec 24369 5 24370
spec 24360 208 24371
spec 24352 5 24372
mp 409 24373 3836
mp 409 24374 3836
mp 24326 24346 24375
mp 1366 24376 3836
mp 24302 24322 24377
mp 24296 24297 24378
intro 24379
mp 1349 24292 24380
intro 24381
intro 24382
gen 24383
gen 24384
gen 24385
mp 1382 24291 24386
intro 24387
imp 1377 453
imp 1861 24389
spec 1316 5 3836
spec 24390 1 24391
mp 1221 24392 3836
mp 1268 24393 3836
intro 24394
gen 24395
intro 24396
gen 24397
mp 1320 24388 24398
intro 24399
spec 1312 5 3836
mp 1221 24401 3836
mp 23217 23230 24402
= 1362 369
imp 24404 89
all 24405
imp 24406 89
= 23222 1361
imp 24408 89
all 24409
imp 24410 89
imp 23855 23226
imp 24411 24412
spec 24113 12447 24114
spec 24413 5 24414
= 23222 69
imp 24416 89
all 24417
imp 24418 89
imp 136 24419
imp 132 24420
spec 24141 1 24142
spec 170 5 24422
spec 24421 1 24423
mp 123 24424 3836
mp 123 24425 3836
mp 24407 24415 24426
mp 1261 3836 3836
intro 24428
intro 24429
mp 1267 3836 24430
intro 24431
dne 24432
mp 1261 24427 24433
mp 23213 24403 24434
mp 8215 8216 24435
intro 24436
mp 215 8253 24437
intro 24438
intro 24439
gen 24440
gen 24441
mp 1317 24400 24442
intro 24443
+ 1953 1
= 24445 369
imp 24446 89
all 24447
imp 24448 89
= 7 1953
imp 24450 89
all 24451
imp 24452 89
= 184 14952
imp 24454 89
all 24455
imp 24456 89
= 23243 5
imp 24458 89
all 24459
imp 24460 89
imp 24461 201
imp 24457 24462
s 55
spec 8191 24464 8192
spec 24463 12447 24465
= 208 24464
imp 20738 201
spec 125 208 3836
spec 24468 24464 24469
= 1 1953
= 1953 1
= 1953 208
refl 24464
law 24474
subst 24473 55 1 8720 24475
subst 24472 208 10421 20755 24476
subst 24472 10421 246 20740 24477
subst 24471 24464 246 24478 24475
subst 20738 246 24464 24479 20756
mp 24467 24470 24480
mp 24453 24466 24481
= 23243 1361
imp 24483 89
all 24484
imp 24485 89
imp 23855 24461
imp 24486 24487
= 23235 17
imp 24489 89
all 24490
imp 24491 89
= 23235 5
imp 24493 89
all 24494
imp 24495 89
imp 123 24496
imp 24492 24497
all 24498
spec 140 24464 3836
spec 24499 12447 24500
spec 24488 12447 24501
= 23243 69
imp 24503 89
all 24504
imp 24505 89
imp 123 24506
imp 255 24507
imp 1221 24508
spec 23260 1 23261
spec 23259 1 24510
spec 24509 1 24511
mp 1120 24512 3836
mp 259 24513 10231
mp 107 24514 19810
mp 24449 24502 24515
= 369 1
imp 24517 23855
spec 125 12447 3836
spec 24518 12447 24519
mp 22945 24520 22948
mp 1253 24516 24521
mp 24449 24482 24522
intro 24523
gen 24524
mp 1313 24444 24525
intro 24526
= 1296 20809
imp 24528 89
all 24529
imp 24530 89
= 2328 16575
imp 24532 89
all 24533
imp 24534 89
+ 16575 1
= 24536 5
imp 24537 89
all 24538
imp 24539 89
= 2328 5
imp 24541 89
all 24542
imp 24543 89
imp 24540 24544
imp 24535 24545
= 14047 17
imp 24547 89
all 24548
imp 24549 89
= 14047 5
imp 24551 89
all 24552
imp 24553 89
imp 123 24554
imp 24550 24555
all 24556
spec 140 20156 3836
spec 24557 4897 24558
spec 24546 70 24559
+ 161 51
+ 24561 1
= 24562 20809
imp 24563 89
all 24564
imp 24565 89
= 1296 24561
imp 24567 89
all 24568
imp 24569 89
+ 2326 51
= 2328 24571
imp 24572 89
all 24573
imp 24574 89
+ 24571 1
= 24576 5
imp 24577 89
all 24578
imp 24579 89
imp 24580 24544
imp 24575 24581
+ 163 51
spec 24557 24583 24558
spec 24582 4897 24584
= 20156 24583
= 1295 1
imp 24587 24544
spec 125 20156 3836
spec 24588 24583 24589
= 1 24561
= 24561 1
spec 20998 51 20999
= 24561 10421
refl 24583
law 24595
subst 24594 163 4081 4098 24596
subst 24592 20352 20175 24593 24597
subst 24591 24583 20175 24598 24596
+ 945 51
= 1 24600
= 24600 1
+ 945 0
s 24603
= 24604 208
add0 4081
law 24606
refl 20358
law 24608
subst 24605 20357 4081 24607 24609
addS 4081 0
law 24611
subst 24602 20358 9672 24610 24612
refl 20352
law 24614
subst 24601 20352 9672 24613 24615
= 1295 208
refl 20156
law 24618
subst 24617 163 4081 4098 24619
subst 24587 9672 20352 24616 24620
subst 24587 20352 20175 24593 24621
subst 24587 20175 24583 24599 24622
mp 24586 24590 24623
mp 24570 24585 24624
+ 161 17
+ 24626 1
= 24627 20809
imp 24628 89
all 24629
imp 24630 89
= 24562 24626
imp 24632 89
all 24633
imp 24634 89
+ 2326 127
= 24576 24636
imp 24637 89
all 24638
imp 24639 89
+ 24636 1
= 24641 5
imp 24642 89
all 24643
imp 24644 89
imp 24645 24580
imp 24640 24646
+ 3007 51
+ 24648 1
= 24649 17
imp 24650 89
all 24651
imp 24652 89
= 24649 5
imp 24654 89
all 24655
imp 24656 89
imp 123 24657
imp 24653 24658
all 24659
+ 163 5
spec 140 24583 3836
spec 24660 24661 24662
spec 24647 4897 24663
= 162 161
imp 24665 89
all 24666
imp 24667 89
= 4296 2326
imp 24669 89
all 24670
imp 24671 89
+ 2326 5
= 24576 24673
imp 24674 89
all 24675
imp 24676 89
imp 259 24677
imp 24672 24678
+ 3007 1
= 24680 3007
imp 24681 89
all 24682
imp 24683 89
+ 3007 17
+ 24685 1
+ 3007 5
= 24686 24687
imp 24688 89
all 24689
imp 24690 89
imp 123 24691
imp 24684 24692
all 24693
+ 3012 1
= 24695 127
imp 24696 89
all 24697
imp 24698 89
+ 3012 17
+ 24700 1
= 24701 150
imp 24702 89
all 24703
imp 24704 89
imp 123 24705
imp 24699 24706
all 24707
all 24708
spec 159 163 3836
spec 24709 163 24710
spec 24694 51 24711
spec 24679 5 24712
spec 107 163 3836
mp 24668 24713 24714
mp 255 24715 3836
mp 24635 24664 24716
= 24661 4897
= 24626 1
imp 24719 24645
spec 125 24661 3836
spec 24720 4897 24721
= 1 20809
subst 24723 4897 21122 21272 21270
+ 4081 5
spec 20998 5 20999
= 24626 42
refl 24661
law 24728
subst 24727 163 4081 4098 24729
subst 24719 24725 21122 24726 24730
subst 24719 21122 4897 24724 24731
mp 24718 24722 24732
mp 24631 24717 24733
mp 24566 24625 24734
mp 24531 24560 24735
= 4892 142
imp 24737 89
all 24738
imp 24739 89
= 24536 761
imp 24741 89
all 24742
imp 24743 89
imp 136 24744
imp 24740 24745
= 4944 394
imp 24747 89
all 24748
imp 24749 89
= 5271 1586
imp 24751 89
all 24752
imp 24753 89
imp 123 24754
imp 24750 24755
all 24756
= 4957 127
imp 24758 89
all 24759
imp 24760 89
= 5351 163
imp 24762 89
all 24763
imp 24764 89
imp 123 24765
imp 24761 24766
all 24767
all 24768
spec 172 313 3836
spec 24769 17 24770
spec 24757 5 24771
spec 24746 1 24772
mp 1294 24773 3836
mp 123 24774 3836
mp 24365 24736 24775
intro 24776
intro 24777
intro 24778
gen 24779
gen 24780
gen 24781
gen 24782
mp 1307 24527 24783
intro 24784
imp 769 1212
imp 3285 24786
imp 1154 24787
spec 1216 5 3836
spec 24788 1 24789
mp 944 24790 3836
= 51 5
spec 12388 5 12389
mp 1221 24793 3836
subst 1399 5 51 3836 7999
mp 24792 24794 24795
intro 24796
mp 1202 24791 24797
spec 24043 1 24044
mp 201 24799 3836
mp 202 24798 24800
intro 24801
intro 24802
intro 24803
gen 24804
gen 24805
mp 1226 24785 24806
intro 24807
mp 1208 3836 3836
intro 24809
intro 24810
mp 1210 3836 24811
intro 24812
dne 24813
spec 1207 5 24814
mp 944 24815 3836
mp 1202 24816 3836
mp 119 3836 24817
intro 24818
intro 24819
intro 24820
intro 24821
gen 24822
gen 24823
mp 1217 24808 24824
intro 24825
= 1249 183
imp 24827 89
all 24828
imp 24829 89
= 15743 1243
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
imp 24830 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 1289 24840
all 24841
= 1249 0
imp 24843 89
all 24844
imp 24845 89
= 246 1243
imp 24847 89
all 24848
imp 24849 89
imp 24850 89
imp 24846 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
ind 1289
spec 24854 0 3836
mp 1240 24858 3836
intro 24859
mp 24856 24857 24860
= 1249 591
imp 24862 89
all 24863
imp 24864 89
+ 2089 1
= 24866 1243
imp 24867 89
all 24868
imp 24869 89
imp 24870 89
imp 24865 24871
imp 24872 89
imp 24873 89
all 24874
imp 24875 89
imp 1377 24876
spec 1285 5 3836
spec 24877 1 24878
mp 1268 24879 3836
mp 1283 3836 24880
intro 24881
gen 24882
mp 1288 3836 24883
intro 24884
dne 24885
intro 24886
gen 24887
mp 24842 24861 24888
mp 1290 24826 24889
intro 24890
= 24298 183
imp 24892 89
all 24893
imp 24894 89
* 15967 15967
= 15743 24896
imp 24897 89
all 24898
imp 24899 89
imp 24900 89
imp 24895 24901
imp 24902 89
spec 1281 208 3836
* 1974 1974
= 7 24905
imp 24906 89
all 24907
imp 24908 89
imp 24909 89
imp 24311 24910
imp 24911 89
= 8 23839
imp 24913 89
all 24914
imp 24915 89
imp 24916 21857
imp 24311 24917
spec 229 21487 3836
spec 24918 6 24919
= 1273 5
imp 24921 89
all 24922
imp 24923 89
imp 24924 89
imp 24925 22328
spec 1162 6 3836
spec 24926 21487 24927
mp 24835 24928 3836
mp 24895 24920 24929
mp 1265 3836 3836
intro 24931
intro 24932
mp 1267 3836 24933
intro 24934
dne 24935
mp 1265 24930 24936
spec 1256 208 3836
subst 24912 21487 6 24937 24938
mp 24903 24904 24939
intro 24940
mp 1283 3836 24941
intro 24942
spec 1281 1 3836
imp 136 23855
imp 1366 24945
= 23222 17
imp 24947 89
all 24948
imp 24949 89
imp 123 23226
imp 24950 24951
all 24952
spec 140 12447 3836
spec 24953 5 24954
spec 24946 6 24955
mp 1261 24956 24433
mp 8270 24957 8283
mp 24830 3836 24958
mp 24834 24959 3836
intro 24960
mp 24837 24944 24961
intro 24962
mp 1283 3836 24963
intro 24964
mp 24835 24943 24965
intro 24966
dne 24967
intro 24968
gen 24969
gen 24970
mp 1286 24891 24971
intro 24972
spec 107 12447 3836
mp 1253 3836 24974
spec 1247 1 3836
mp 1247 24975 24976
intro 24977
gen 24978
mp 1257 24973 24979
intro 24980
s 12447
+ 24982 3417
= 24983 21487
spec 1245 3417 3836
+ 1241 5959
= 24986 1
= 1 1243
subst 24988 21487 21673 21919 21916
+ 22108 3417
+ 51 369
+ 24991 5959
= 24992 1
+ 12447 3417
+ 51 24994
+ 369 5959
+ 51 24996
= 24997 246
= 24996 1
+ 12447 1
+ 1 25000
+ 369 5
+ 5 25002
= 25003 8
spec 22116 1 22117
refl 25001
law 25006
subst 25004 25000 21671 25005 25007
spec 21704 1 21705
subst 24999 25001 21672 25008 25009
refl 24995
law 25011
subst 24998 24994 21672 25010 25012
+ 24991 1
= 25014 21540
spec 10397 12447 10398
spec 25015 3417 25016
subst 24993 24995 21673 25013 25017
+ 1 5959
= 24986 25019
= 1241 1
= 1 22113
= 22113 1
+ 12447 0
s 25024
+ 369 0
s 25026
= 25027 208
add0 12447
law 25029
refl 25025
law 25031
subst 25028 25024 12447 25030 25032
addS 12447 0
law 25034
subst 25023 25025 24982 25033 25035
refl 22111
law 25037
subst 25022 22111 24982 25036 25038
subst 25021 22111 22108 22118 25039
refl 24983
law 25041
subst 25020 24982 22108 25040 25042
subst 24987 24990 21673 25018 25043
subst 24987 21673 21487 24989 25044
mp 24984 24985 25045
intro 25046
gen 25047
mp 1248 24981 25048
intro 25049
+ 1227 0
= 25051 0
spec 1230 0 3836
= 25051 1
= 25051 4452
mul0 0
law 25056
refl 25051
law 25058
subst 25055 1227 0 25057 25059
subst 25054 7411 0 7413 25060
mp 25052 25053 25061
intro 25062
mp 1232 3836 25063
= 5547 1233
spec 1235 0 3836
= 5547 1
subst 25067 51 1233 22561 5549
mp 25065 25066 25068
intro 25069
mp 1237 25064 25070
intro 25071
mp 1240 25050 25072
intro 25073
spec 1332 1 3836
mp 1120 25075 3836
mp 1212 25076 3836
imp 453 89
imp 1120 25078
imp 25079 89
imp 25080 89
imp 446 25081
imp 25082 89
imp 25083 89
all 25084
imp 25085 89
spec 25084 1 3836
spec 1342 5 24024
mp 298 25088 3836
mp 1340 25089 12585
mp 206 25090 8799
intro 25091
mp 4429 8798 25092
mp 259 23505 25093
mp 12387 25094 23509
mp 1120 3836 25095
mp 219 5424 12586
mp 1321 25097 3836
mp 409 25096 25098
intro 25099
mp 1351 10071 25100
intro 25101
mp 1354 25087 25102
intro 25103
intro 25104
mp 1321 3836 3836
intro 25106
intro 25107
mp 1323 3836 25108
intro 25109
dne 25110
mp 1321 25105 25111
intro 25112
mp 1204 3836 3836
intro 25114
intro 25115
mp 1323 3836 25116
intro 25117
dne 25118
mp 1204 25113 25119
intro 25120
mp 1324 3836 3836
intro 25122
intro 25123
mp 1326 3836 25124
intro 25125
dne 25126
mp 1324 25121 25127
intro 25128
mp 1326 3836 10073
intro 25130
dne 25131
mp 298 25129 25132
intro 25133
mp 1327 25134 3836
mp 25086 3836 25135
intro 25136
gen 25137
mp 1329 25077 25138
intro 25139
dne 25140
intro 25141
intro 25142
gen 25143
mp 1360 25074 25144
intro 25145
mp 206 3836 23464
intro 25147
intro 25148
intro 25149
gen 25150
gen 25151
mp 1344 25146 25152
intro 25153
imp 3032 89
imp 1204 25155
imp 25156 89
imp 25157 89
imp 446 25158
imp 25159 89
imp 25160 89
all 25161
imp 25162 89
spec 25161 1 3836
mp 1321 25114 3836
intro 25165
mp 1324 10071 25166
intro 25167
mp 1327 25164 25168
intro 25169
mp 25163 3836 25170
intro 25171
dne 25172
intro 25173
intro 25174
gen 25175
mp 1208 10043 25176
intro 25177
mp 1211 3836 25178
intro 25179
dne 25180
intro 25181
intro 25182
gen 25183
mp 1333 25154 25184
intro 25185
= 592 12411
imp 25187 89
all 25188
imp 25189 89
imp 23226 4809
imp 25190 25191
spec 23915 369 23916
spec 25192 17 25193
mp 10189 25194 3836
spec 24413 17 24414
spec 3165 1 3836
mp 1211 25197 3836
mp 1120 10044 25198
mp 409 25199 3836
spec 22942 17 22943
mp 22936 25201 22950
mp 3170 25202 3836
mp 446 25200 25203
intro 25204
mp 1349 24292 25205
mp 123 24424 25206
mp 123 25207 25206
mp 24407 25196 25208
imp 207 23855
imp 22866 25210
spec 1347 12447 3836
spec 25211 17 25212
mp 3170 25213 3836
mp 1760 25214 3836
mp 1370 25209 25215
mp 1366 25195 25216
mp 24296 24297 25217
intro 25218
intro 25219
gen 25220
intro 25221
intro 25222
intro 25223
gen 25224
gen 25225
mp 3178 25186 25226
intro 25227
intro 10102
gen 25229
mp 3166 25228 25230
intro 25231
imp 446 1399
imp 1399 446
imp 25234 89
imp 25233 25235
spec 1884 17 23286
mp 1211 25237 3836
mp 1867 25238 3836
mp 25233 3836 3836
intro 25240
intro 25241
mp 25236 25239 25242
intro 25243
dne 25244
mp 446 25245 3836
mp 1399 3836 25246
intro 25247
mp 1170 23031 25248
mp 1848 3836 25249
mp 1848 25250 25249
intro 25251
mp 22992 23018 25252
mp 22969 22989 25253
mp 22963 25254 23058
intro 25255
dne 25256
subst 3955 69 127 3836 3960
subst 3909 69 1069 3958 25258
subst 22866 127 1069 25259 3836
mp 22959 25257 25260
mp 3155 3836 25261
intro 25262
subst 23337 1 17 3836 3836
spec 1643 1 3836
spec 4509 127 4510
spec 10226 127 10227
mp 3400 25267 10229
mp 2598 3836 3836
intro 25269
intro 25270
mp 3052 3836 25271
intro 25272
dne 25273
mp 2598 25268 25274
mp 389 25266 25275
mp 4422 25276 4476
intro 25277
mp 2560 4040 25278
= 761 127
* 761 208
= 25281 3898
* 3030 208
= 25283 8870
= 3030 142
imp 25284 25285
* 7478 208
= 25287 236
= 7478 5
imp 25288 25289
all 25290
spec 244 761 3836
spec 25291 127 25292
spec 25286 1 25293
= 3995 1620
* 3030 394
= 25296 1
* 12421 5
* 12791 17
= 25299 1
= 1 4062
refl 751
law 25302
subst 25301 751 394 3836 25303
subst 9864 751 4070 4130 25304
subst 25300 394 4070 25305 3836
* 5 12421
= 1 25299
* 142 4077
* 394 1787
= 25310 1
* 4077 142
* 17 1588
= 19628 25313
spec 4089 142 4090
spec 25314 142 25315
* 761 142
= 25296 4065
refl 25317
law 25319
subst 25318 761 4077 4118 25320
= 1 25296
* 394 70
= 3995 25323
spec 18799 5 18800
spec 25324 142 25325
subst 25322 25317 25309 25326 25320
subst 25311 25317 25312 25321 25327
subst 25311 25312 25307 25316 25328
* 142 761
* 394 3030
= 25331 1588
refl 25330
law 25333
subst 25332 761 4077 4118 25334
* 12791 1
* 394 1588
= 25336 25337
spec 18799 142 18800
spec 25338 5 25339
subst 25300 25330 25309 25335 25340
subst 25300 25309 25307 25329 25341
refl 25298
law 25343
subst 25308 25298 25307 25342 25344
subst 25297 25312 25307 25316 25321
subst 25297 25307 25298 25345 25346
subst 25297 25298 4070 25306 25347
subst 25295 142 208 3836 25348
mp 25282 25294 25349
mp 25280 3836 25350
intro 25351
gen 25352
mp 4039 25279 25353
intro 25354
dne 25355
mp 269 25265 25356
intro 25357
mp 1645 3836 25358
mp 89 3836 25359
intro 25360
gen 25361
mp 12415 25264 25362
intro 25363
dne 25364
intro 25365
dne 25366
mp 3155 3836 25367
intro 25368
mp 3032 25263 25369
intro 25370
dne 25371
intro 25372
intro 25373
intro 25374
intro 25375
intro 25376
gen 25377
gen 25378
gen 25379
gen 25380
mp 3164 25232 25381
intro 25382
mp 1221 24793 23306
mp 24792 25384 24795
intro 25385
mp 1202 24816 25386
intro 25387
mp 1879 3836 25388
subst 1154 5 1 3836 10180
intro 25390
mp 1808 25389 25391
intro 25392
intro 25393
intro 25394
gen 25395
gen 25396
mp 1886 25383 25397
intro 25398
spec 1812 5 3836
mp 1427 25400 10180
mp 944 25401 3836
mp 1201 25386 25402
intro 25403
intro 25404
mp 2936 3836 25405
mp 1864 3836 3836
intro 25407
intro 25408
mp 1866 3836 25409
intro 25410
dne 25411
spec 1863 1 25412
mp 446 25413 3836
mp 1204 25414 3836
subst 446 1 17 25415 3836
mp 272 3836 25416
intro 25417
dne 25418
intro 25419
intro 25420
gen 25421
intro 25422
mp 2937 25406 25423
intro 25424
intro 25425
gen 25426
gen 25427
mp 2943 25399 25428
intro 25429
= 1620 751
imp 25431 89
all 25432
imp 25433 89
= 59 4062
imp 25435 89
all 25436
imp 25437 89
imp 25438 1811
all 25439
imp 25440 3058
imp 25434 25441
imp 1777 1811
all 25443
imp 1813 25444
imp 2564 25445
all 25446
spec 3127 17 3836
spec 25447 69 25448
spec 25442 1 25449
mp 22862 25450 22883
mp 3134 25451 3836
mp 3123 3836 25452
= 268 751
imp 25454 89
all 25455
imp 25456 89
imp 25440 3123
imp 25457 25458
imp 1813 3058
imp 3854 25460
all 25461
spec 3127 5 3836
spec 25462 69 25463
spec 25459 1 25464
mp 22893 25465 22906
mp 3134 25466 3836
mp 1813 25453 25467
intro 25468
intro 25469
mp 3138 3836 25470
imp 3132 446
imp 446 3132
imp 25473 89
imp 25472 25474
imp 1777 1203
imp 298 25476
all 25477
imp 25438 527
imp 527 25438
imp 25480 89
imp 25479 25481
imp 25482 89
imp 25478 25483
imp 2968 1203
imp 298 25485
all 25486
= 59 4331
imp 25488 89
all 25489
imp 25490 89
imp 25491 298
imp 298 25491
imp 25493 89
imp 25492 25494
imp 25495 89
imp 25487 25496
all 25497
spec 1856 127 3836
spec 25498 17 25499
spec 25484 1 25500
imp 446 9944
all 25502
imp 3123 1813
imp 2786 25504
spec 3127 1 3836
spec 3126 5 25506
spec 25505 127 25507
mp 298 25508 3836
imp 25444 25478
spec 2933 127 3836
spec 25510 5 25511
mp 3056 25512 3836
mp 25503 25509 25513
mp 9946 25501 25514
mp 25472 3836 3836
intro 25516
intro 25517
mp 25475 25515 25518
intro 25519
dne 25520
mp 3132 25521 3836
mp 446 23189 25522
mp 298 25523 3836
intro 25524
intro 25525
gen 25526
intro 25527
mp 3136 3836 23175
intro 25529
dne 25530
mp 1813 25528 25531
intro 25532
mp 3123 3836 3836
intro 25534
intro 25535
mp 3136 3836 25536
intro 25537
dne 25538
mp 3123 25533 25539
intro 25540
mp 3137 25541 3836
intro 25542
mp 3139 25471 25543
intro 25544
gen 25545
gen 25546
gen 25547
mp 3145 25430 25548
intro 25549
gen 23193
intro 25551
gen 25552
gen 25553
mp 2934 25550 25554
intro 25555
imp 1799 298
imp 298 1799
imp 25558 89
imp 25557 25559
spec 22979 1 22988
mp 1848 25561 3836
mp 25557 3836 3836
intro 25563
intro 25564
mp 25560 25562 25565
intro 25566
dne 25567
subst 944 69 1069 3958 3836
mp 1799 25568 25569
intro 25570
mp 1849 3836 25571
spec 22444 17 22446
mp 298 25573 3836
subst 944 1069 69 3961 25574
intro 25575
mp 1850 25572 25576
intro 25577
intro 25578
gen 25579
gen 25580
gen 25581
mp 1857 25556 25582
intro 25583
= 70 394
imp 25585 89
all 25586
imp 25587 89
imp 2461 944
imp 25588 25589
spec 1157 127 10049
spec 25590 17 25591
mp 527 25592 3836
mp 1645 25593 3836
mp 446 23189 25594
mp 298 25595 3836
intro 25596
intro 25597
gen 25598
intro 25599
intro 25600
gen 25601
gen 25602
gen 25603
mp 3128 25584 25604
intro 25605
= 59 163
imp 25607 89
all 25608
imp 25609 89
imp 446 1471
imp 298 25611
all 25612
imp 25613 89
imp 1817 25614
imp 25615 89
imp 25616 89
imp 97 25617
imp 25618 89
= 55 127
imp 25620 89
all 25621
imp 25622 89
imp 527 1471
imp 446 25624
all 25625
imp 25626 89
imp 25623 25627
imp 25628 89
imp 25629 89
imp 1817 25630
imp 25631 89
* 142 51
= 59 25633
imp 25634 89
all 25635
imp 25636 89
imp 3132 25637
imp 9950 25638
imp 25632 25639
= 55 142
imp 25641 89
all 25642
imp 25643 89
imp 398 1471
imp 527 25645
all 25646
imp 25647 89
imp 25644 25648
imp 25649 89
imp 25650 89
imp 25623 25651
imp 25652 89
= 59 3847
imp 25654 89
all 25655
imp 25656 89
imp 1795 25657
imp 1799 25658
imp 25653 25659
all 25660
imp 1777 527
imp 398 25662
all 25663
imp 25664 89
imp 1769 25665
imp 25666 89
imp 25667 89
imp 1773 25668
imp 25669 89
imp 1791 1799
imp 1795 25671
imp 25670 25672
all 25673
all 25674
spec 1806 1 3836
spec 1805 5 25676
spec 25675 51 25677
spec 25661 17 25678
spec 25640 1 25679
spec 1828 1 3836
spec 1827 5 25681
mp 1832 25682 3836
mp 25619 25680 25683
= 2552 70
spec 25608 17 3836
subst 4018 70 2552 4211 4020
mp 25685 25686 25687
intro 25688
mp 25610 25684 25689
mp 1836 25690 3836
subst 944 3847 17 19105 25691
intro 25692
mp 1837 3836 25693
imp 2806 22922
spec 278 17 22445
spec 25695 5 25696
mp 446 25697 3836
intro 25698
mp 1838 25694 25699
intro 25700
intro 25701
gen 25702
gen 25703
gen 25704
mp 1845 25606 25705
intro 25706
= 1620 378
imp 25708 89
all 25709
imp 25710 89
* 127 64
= 25712 69
spec 25709 64 3836
* 142 1069
= 25715 1
* 268 5
* 761 17
= 25718 2552
refl 25717
law 25720
subst 25719 268 17 3836 25721
= 1 25718
spec 4204 5 4205
subst 25723 25717 25712 25724 25721
subst 25716 25717 69 25722 25725
mp 25713 25714 25726
intro 25727
mp 25711 3836 25728
intro 25729
gen 25730
mp 271 3836 25731
intro 25732
dne 25733
intro 25734
gen 25735
gen 25736
gen 25737
mp 280 25707 25738
intro 25739
spec 97 5 3836
mp 1817 3836 25741
mp 97 3836 23425
spec 1809 1 3836
spec 1808 51 25744
mp 1203 25745 23191
intro 25746
intro 25747
gen 25748
mp 1820 25743 25749
intro 25750
mp 1823 25742 25751
intro 25752
intro 25753
gen 25754
gen 25755
mp 1829 25740 25756
intro 25757
gen 25391
gen 25759
mp 1810 25758 25760
intro 25761
= 59 12967
imp 25763 89
all 25764
imp 25765 89
= 59 2086
imp 25767 89
all 25768
imp 25769 89
* 142 549
= 59 25771
imp 25772 89
all 25773
imp 25774 89
= 59 15480
imp 25776 89
all 25777
imp 25778 89
imp 25779 298
imp 25775 25780
all 25781
imp 25782 89
imp 25770 25783
imp 25784 89
imp 25785 89
imp 25766 25786
imp 25787 89
imp 25788 89
all 25789
* 394 720
= 59 25791
imp 25792 89
all 25793
imp 25794 89
imp 25795 1538
all 25796
imp 25797 89
imp 298 25798
imp 25799 89
imp 25800 89
imp 25775 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
spec 1749 4077 3836
spec 25806 4081 25807
= 70 4070
imp 25809 89
all 25810
imp 25811 89
= 268 2086
imp 25813 89
all 25814
imp 25815 89
= 268 12967
imp 25817 89
all 25818
imp 25819 89
mp 25785 3836 3836
intro 25821
intro 25822
mp 25787 3836 25823
intro 25824
dne 25825
mp 25782 3836 3836
intro 25827
intro 25828
mp 25784 25826 25829
intro 25830
dne 25831
spec 25781 17 25832
= 1787 1787
spec 25818 394 3836
refl 1787
law 25836
mp 25834 25835 25837
intro 25838
mp 25820 25833 25839
= 945 945
spec 25814 142 3836
refl 945
law 25843
mp 25841 25842 25844
intro 25845
mp 25816 25840 25846
= 268 4074
imp 25848 89
all 25849
imp 25850 89
= 70 4074
imp 25852 89
all 25853
imp 25854 89
imp 1154 2602
imp 1645 25856
imp 944 2461
imp 2564 25858
all 25859
spec 1158 17 3836
spec 25860 5 25861
spec 25857 4070 25862
= 268 15480
imp 25864 89
all 25865
imp 25866 89
= 268 25771
imp 25868 89
all 25869
imp 25870 89
= 59 15507
imp 25872 89
all 25873
imp 25874 89
imp 25875 446
imp 25795 25876
= 70 15480
imp 25878 89
all 25879
imp 25880 89
all 25877
imp 25882 89
imp 25881 25883
= 70 25771
imp 25885 89
all 25886
imp 25887 89
imp 25884 89
imp 25889 89
imp 25888 25890
mp 25889 3836 3836
intro 25892
intro 25893
mp 25891 3836 25894
intro 25895
dne 25896
mp 25882 3836 3836
intro 25898
intro 25899
mp 25884 25897 25900
intro 25901
dne 25902
spec 25877 17 25903
mp 25871 25904 3836
mp 25867 25905 3836
mp 272 25863 25906
= 59 18190
imp 25908 89
all 25909
imp 25910 89
* 4331 1
= 25912 3549
imp 25913 89
all 25914
imp 25915 89
imp 944 25916
all 25917
spec 1758 127 3836
spec 25918 1 25919
spec 4000 142 25920
imp 2968 1777
imp 9425 25922
= 1588 542
imp 25924 89
all 25925
imp 25926 89
all 25923
imp 25928 89
imp 25927 25929
= 1588 549
imp 25931 89
all 25932
imp 25933 89
imp 25930 89
imp 25935 89
imp 25934 25936
mp 25935 3836 3836
intro 25938
intro 25939
mp 25937 3836 25940
intro 25941
dne 25942
mp 25928 3836 3836
intro 25944
intro 25945
mp 25930 25943 25946
intro 25947
dne 25948
spec 25923 1 25949
= 4202 25771
imp 25951 89
all 25952
imp 25953 89
imp 4321 89
imp 25916 944
imp 25955 25956
all 25957
spec 1764 127 3836
spec 25958 1 25959
spec 4012 542 25960
mp 2560 25961 3836
subst 4445 268 5 3836 4447
mp 25888 3836 3836
intro 25964
intro 25965
mp 25891 3836 25966
intro 25967
dne 25968
subst 25795 5 268 25963 25969
mp 25954 25962 25970
mp 2968 25950 25971
= 4202 15480
imp 25973 89
all 25974
imp 25975 89
spec 4012 394 25960
mp 2560 25977 3836
mp 25881 3836 3836
intro 25979
intro 25980
mp 25884 25897 25981
intro 25982
dne 25983
subst 25875 5 268 25963 25984
mp 25976 25978 25985
mp 1777 25972 25986
mp 398 25921 25987
subst 25911 268 5 3836 25988
mp 25855 25907 25989
mp 25851 3836 25990
intro 25991
gen 25992
mp 1153 25847 25993
intro 25994
dne 25995
mp 25812 3836 25996
intro 25997
gen 25998
mp 25790 25808 25999
intro 26000
dne 26001
mp 1799 3836 26002
intro 26003
= 1 929
= 2246 0
spec 49 17 3836
subst 26006 0 5 12583 26007
subst 26005 1069 0 26008 12112
spec 102 1 3836
subst 944 0 1069 26009 26010
mp 1799 3836 26011
intro 26012
mp 1340 26004 26013
intro 26014
dne 26015
intro 26016
intro 26017
intro 26018
gen 26019
gen 26020
gen 26021
gen 26022
gen 26023
mp 1807 25762 26024
intro 26025
mp 1765 26026 4159
intro 26027
mp 1759 26028 4268
intro 26029
imp 398 1538
all 26031
imp 26032 89
imp 298 26033
imp 26034 89
imp 26035 89
imp 527 26036
imp 26037 89
imp 26038 89
all 26039
imp 26040 89
imp 8333 26041
imp 17852 1744
all 26043
spec 1747 5 3836
spec 26044 5 26045
spec 26042 1 26046
mp 10650 26047 10652
gen 26048
gen 26049
mp 1750 26030 26050
intro 26051
= 25 313
imp 26053 89
all 26054
imp 26055 89
imp 26056 1744
all 26057
all 26058
imp 1747 26059
all 26060
= 25 0
imp 26062 89
all 26063
imp 26064 89
imp 26065 1744
all 26066
all 26067
ind 1747
imp 446 1482
all 26070
imp 26071 89
imp 92 26072
imp 26073 89
imp 26074 89
imp 298 26075
imp 26076 89
spec 1742 1 3836
imp 446 446
imp 298 26079
all 26080
imp 26081 89
imp 1427 26082
imp 26083 89
imp 26084 89
imp 944 26085
imp 26086 89
spec 1480 5 3836
mp 26065 26088 3836
subst 1399 5 0 26089 7999
spec 1490 1 3836
subst 26087 0 5 26090 26091
mp 26077 26078 26092
intro 26093
intro 26094
gen 26095
gen 26096
mp 26068 26069 26097
imp 780 1205
= 1503 17
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
imp 453 26104
imp 26105 89
imp 523 26106
imp 26107 89
imp 26099 26108
imp 26109 89
imp 26110 89
all 26111
spec 1535 5 6556
imp 1735 89
all 26114
imp 26115 89
imp 1671 89
all 26117
imp 17117 1744
imp 17220 1744
all 26120
spec 26121 1 3836
spec 26119 17 26122
spec 281 127 8779
= 128 591
imp 26125 89
all 26126
imp 26127 89
spec 8187 313 8193
mp 26107 3836 3836
intro 26130
intro 26131
mp 26109 3836 26132
intro 26133
dne 26134
mp 523 26135 4574
mp 26105 26136 4532
intro 26137
dne 26138
mp 453 26129 26139
mp 26128 26140 3836
mp 9218 26124 26141
mp 393 26123 26142
imp 1777 1655
all 26144
imp 26145 89
imp 527 26146
imp 26147 89
imp 26148 89
imp 398 26149
imp 26150 89
imp 26151 89
all 26152
imp 26153 89
spec 26152 1 3836
= 17 127
imp 2675 26156
+ 1588 127
= 26158 142
imp 26159 89
all 26160
imp 26161 89
imp 26162 89
imp 750 26163
imp 26164 89
imp 3523 26165
imp 26166 89
imp 26157 26167
imp 26168 89
imp 1777 298
imp 527 26170
all 26171
imp 26172 89
imp 398 26173
imp 26174 89
imp 26175 89
imp 446 26176
imp 26177 89
imp 26178 26151
imp 26169 26179
imp 4321 5496
= 7219 394
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
imp 713 26186
imp 26187 89
imp 4326 26188
imp 26189 89
imp 26181 26190
imp 26191 89
imp 2968 298
imp 446 26193
all 26194
imp 26195 89
imp 1777 26196
imp 26197 89
imp 26198 89
imp 298 26199
imp 26200 89
imp 2968 26170
all 26202
imp 26203 89
imp 398 26204
imp 26205 89
imp 26206 89
imp 1777 26207
imp 26208 89
imp 26201 26209
imp 26192 26210
all 26211
imp 7262 1714
= 7268 127
imp 26214 89
all 26215
imp 26216 89
imp 26217 89
imp 2199 26218
imp 26219 89
imp 7267 26220
imp 26221 89
imp 26213 26222
imp 26223 89
imp 9425 298
imp 446 26225
all 26226
imp 26227 89
imp 2968 26228
imp 26229 89
imp 26230 89
imp 298 26231
imp 26232 89
imp 9425 1547
all 26234
imp 26235 89
imp 446 26236
imp 26237 89
imp 26238 89
imp 2968 26239
imp 26240 89
imp 26233 26241
imp 26224 26242
all 26243
all 26244
spec 1740 127 3836
spec 26245 17 26246
spec 26212 5 26247
spec 26180 1 26248
mp 1727 26249 3836
mp 1671 26250 3836
mp 1735 26155 26251
intro 26252
mp 26154 3836 26253
intro 26254
gen 26255
mp 26118 26143 26256
intro 26257
dne 26258
mp 26116 3836 26259
intro 26260
gen 26261
mp 26112 26113 26262
intro 26263
dne 26264
mp 1744 3836 26265
intro 26266
subst 26087 0 5 12583 26091
mp 26077 26078 26268
intro 26269
mp 1744 3836 26270
intro 26271
mp 1340 26267 26272
intro 26273
dne 26274
intro 26275
gen 26276
gen 26277
intro 26278
gen 26279
mp 26061 26098 26280
mp 1748 26052 26281
intro 26282
imp 398 26170
all 26284
imp 26285 89
imp 398 26286
imp 26287 89
imp 26288 89
imp 527 26289
imp 26290 89
imp 26291 26151
imp 1777 1538
all 26293
imp 26294 89
imp 298 26295
imp 26296 89
imp 26297 89
imp 398 26298
imp 26299 89
imp 446 26170
all 26301
imp 26302 89
imp 398 26303
imp 26304 89
imp 26305 89
imp 298 26306
imp 26307 89
imp 26300 26308
all 26309
spec 1558 17 3836
spec 26310 127 26311
spec 26292 1 26312
= 1597 8159
imp 26314 89
all 26315
imp 26316 89
imp 26317 89
all 26318
imp 26319 89
= 6075 7652
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
all 26325
imp 26326 89
imp 26178 26291
imp 26327 26328
= 7755 7803
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
all 26334
imp 26335 89
imp 398 26193
all 26337
imp 26338 89
imp 1777 26339
imp 26340 89
imp 26341 89
imp 527 26342
imp 26343 89
imp 26344 26201
imp 26336 26345
all 26346
+ 142 4676
= 26348 7677
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 527 26225
all 26356
imp 26357 89
imp 2968 26358
imp 26359 89
imp 26360 89
imp 446 26361
imp 26362 89
imp 26363 26233
imp 26355 26364
all 26365
all 26366
spec 1676 127 3836
spec 26367 5 26368
spec 26347 17 26369
spec 26329 1 26370
imp 2675 1501
= 3537 142
imp 26373 89
all 26374
imp 26375 89
imp 26376 89
imp 760 26377
imp 26378 89
imp 3523 26379
imp 26380 89
imp 26372 26381
imp 26382 89
= 7787 7652
imp 26384 89
all 26385
imp 26386 89
imp 26387 89
all 26388
imp 26389 89
imp 26383 26390
spec 6532 127 6533
spec 26391 5 26392
mp 1727 26393 3836
mp 26320 26371 26394
mp 1671 26395 3836
mp 1663 26313 26396
intro 26397
intro 26398
gen 26399
gen 26400
gen 26401
gen 26402
mp 1741 26283 26403
intro 26404
imp 811 89
all 26406
imp 4414 89
all 26408
imp 26409 89
imp 255 26410
imp 26411 89
imp 1678 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
spec 1686 17 3836
spec 26417 5 26418
= 1619 7080
imp 26420 89
all 26421
imp 26422 89
imp 26423 89
all 26424
imp 26425 89
spec 26424 1 3836
+ 127 7408
= 8079 26428
spec 1703 0 3836
= 1574 1
+ 163 17
= 26432 1
* 127 0
+ 142 26434
= 1 26435
= 26435 1
= 26435 143
mul0 17
law 26439
refl 26428
law 26441
subst 26438 7408 0 26440 26442
subst 26437 8028 127 8030 26443
subst 26436 26428 127 26444 26442
imp 4585 89
imp 1713 3047
= 7115 394
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
imp 786 26452
imp 26453 89
imp 389 26454
imp 26455 89
imp 26447 26456
imp 26457 89
imp 26458 801
imp 26446 26459
= 4396 542
imp 26461 89
imp 3933 26462
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 3523 26467
imp 26468 89
imp 2737 26469
imp 26470 89
imp 2675 4992
= 3537 542
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
imp 760 26477
imp 26478 89
imp 3523 26479
imp 26480 89
imp 26472 26481
imp 26482 89
imp 26483 763
imp 26471 26484
all 26485
= 787 549
imp 26487 89
imp 786 26488
imp 26489 89
imp 26490 89
all 26491
imp 26492 89
imp 523 26493
imp 26494 89
imp 782 26495
imp 26496 89
imp 780 2969
= 1503 549
imp 26499 89
all 26500
imp 26501 89
imp 26502 89
imp 453 26503
imp 26504 89
imp 523 26505
imp 26506 89
imp 26498 26507
imp 26508 89
= 818 542
imp 26509 26510
imp 26497 26511
all 26512
all 26513
spec 1699 127 3836
spec 26514 17 26515
spec 26486 1 26516
spec 26460 5 26517
mp 811 26518 3836
mp 3583 26519 3836
subst 26433 127 26428 26445 26520
+ 2552 5
= 1 26432
= 26432 42
refl 1521
law 26525
subst 26524 70 2552 4211 26526
subst 26523 1521 26522 26527 26526
+ 5 2552
spec 5531 2552 5532
= 1574 25
refl 8079
law 26532
subst 26531 70 2552 4211 26533
subst 26431 26529 26522 26530 26534
subst 26431 26522 1521 26528 26535
subst 26431 1521 26428 26521 26536
mp 26429 26430 26537
intro 26538
mp 1705 26427 26539
intro 26540
mp 26426 3836 26541
intro 26542
gen 26543
mp 26407 26419 26544
intro 26545
dne 26546
intro 26547
gen 26548
gen 26549
gen 26550
mp 1712 26405 26551
intro 26552
imp 26458 791
imp 2991 26554
imp 389 26555
imp 26483 766
imp 26471 26557
imp 3523 26558
all 26559
imp 26510 89
imp 453 26561
imp 26562 89
imp 26509 26563
imp 26497 26564
imp 523 26565
all 26566
all 26567
spec 1693 127 3836
spec 26568 17 26569
spec 26560 5 26570
spec 26556 1 26571
mp 523 26572 4574
mp 798 26573 3836
mp 1514 26574 3836
mp 819 3836 3836
intro 26576
intro 26577
mp 821 26575 26578
intro 26579
dne 26580
mp 819 3836 26581
intro 26582
= 475 1
spec 3 1 3836
= 475 13
= 378 2552
subst 26587 17 0 3836 3960
subst 3908 3501 0 4484 26588
refl 818
law 26590
subst 26586 69 0 26589 26591
subst 26584 2 1 26585 26592
subst 26584 1 127 7594 26593
mp 819 3836 26594
intro 26595
mp 1760 26583 26596
intro 26597
dne 26598
intro 26599
intro 26600
gen 26601
gen 26602
gen 26603
gen 26604
mp 1700 26553 26605
intro 26606
mp 523 4562 3836
= 475 142
imp 26609 89
imp 1097 26610
imp 26611 89
+ 4062 1
= 26613 542
imp 26614 89
imp 3933 26615
imp 26616 89
imp 1714 89
imp 4628 26618
imp 7468 7497
imp 4604 26620
spec 4634 1 4704
spec 26621 17 26622
mp 4599 26623 3836
mp 7444 26624 3836
mp 1714 3836 3836
intro 26626
intro 26627
mp 26619 26625 26628
intro 26629
dne 26630
subst 26617 5 17 26631 3836
intro 26632
mp 7444 26633 7513
mp 756 3836 26634
intro 26635
gen 26636
mp 7438 3836 26637
intro 26638
dne 26639
intro 26640
mp 7439 26641 7527
intro 26642
mp 1097 26643 7535
intro 26644
mp 389 7547 3836
mp 7442 26645 26646
intro 26647
mp 788 26648 4745
intro 26649
mp 786 26650 4753
intro 26651
mp 791 26652 3836
mp 26612 3836 26653
intro 26654
gen 26655
mp 793 26608 26656
intro 26657
dne 26658
intro 26659
intro 26660
intro 26661
gen 26662
gen 26663
gen 26664
gen 26665
mp 1694 26607 26666
intro 26667
mp 779 26668 5075
intro 26669
mp 612 26670 5420
intro 26671
= 818 142
imp 26673 89
imp 453 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
imp 259 26682
spec 1499 5 3836
spec 26683 1 26684
mp 259 26685 8802
imp 26407 89
imp 3926 89
all 26688
imp 26689 89
spec 26688 5 3836
imp 791 2991
imp 766 26471
all 26693
imp 26563 26497
all 26695
all 26696
spec 826 127 3836
spec 26697 17 26698
spec 26694 5 26699
spec 26692 1 26700
mp 822 26701 3836
mp 798 26691 26702
intro 26703
mp 26690 3836 26704
intro 26705
gen 26706
mp 1493 3836 26707
intro 26708
dne 26709
mp 26687 3836 26710
intro 26711
gen 26712
mp 1496 26686 26713
intro 26714
dne 26715
mp 1685 3836 26716
intro 26717
imp 206 2638
+ 7404 1
= 26720 17
imp 26721 89
imp 409 26722
imp 26723 89
imp 26724 89
all 26725
imp 26726 89
imp 259 26727
imp 26728 89
imp 26719 26729
imp 26730 89
spec 1683 0 3836
mp 26719 3836 7401
dne 5448
intro 26734
mp 26728 26733 26735
intro 26736
mp 26731 26732 26737
intro 26738
mp 1685 3836 26739
intro 26740
mp 207 26718 26741
intro 26742
dne 26743
gen 26744
gen 26745
mp 1687 26672 26746
intro 26747
mp 827 26748 4554
intro 26749
spec 1584 1 3836
spec 1583 5 26751
= 3613 6855
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
all 26757
imp 26758 89
+ 142 70
= 6854 26760
imp 26761 89
all 26762
imp 26763 89
imp 26764 89
all 26765
imp 26766 89
= 7040 6588
imp 26768 89
all 26769
imp 26770 89
imp 26771 89
all 26772
imp 26773 89
= 6906 3491
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
= 7040 3491
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
imp 26781 26788
imp 26774 26789
= 7059 1630
imp 26791 89
all 26792
imp 26793 89
imp 26794 89
all 26795
imp 26796 89
imp 1628 7066
imp 26797 26798
all 26799
spec 1617 1 3836
spec 1616 5 26801
spec 26800 17 26802
spec 26790 0 26803
imp 26781 6595
spec 1640 1 3836
spec 1639 17 26806
spec 26805 5 26807
imp 7651 26781
imp 25588 26809
= 268 542
imp 26811 89
all 26812
imp 26813 89
imp 7802 1628
imp 26814 26815
all 26816
spec 1650 1 3836
spec 1649 127 26818
spec 26817 17 26819
spec 26810 5 26820
mp 1660 3836 3836
intro 26822
intro 26823
mp 1662 3836 26824
intro 26825
dne 26826
mp 527 3836 3836
intro 26828
intro 26829
mp 1659 26827 26830
intro 26831
dne 26832
mp 527 26821 26833
mp 1596 26834 3836
mp 3621 26808 26835
mp 26767 26804 26836
spec 1653 1 3836
spec 1652 17 26838
mp 446 3836 3836
intro 26840
intro 26841
mp 1662 3836 26842
intro 26843
dne 26844
mp 446 26839 26845
mp 26759 26837 26846
mp 6862 26752 26847
mp 298 3836 26848
mp 527 3836 26833
imp 1777 446
imp 398 26851
all 26852
imp 26853 89
imp 25588 26854
imp 26855 89
imp 26856 89
imp 2806 26857
mp 26856 3836 3836
intro 26859
intro 26860
mp 26858 3836 26861
intro 26862
dne 26863
mp 26853 3836 3836
intro 26865
intro 26866
mp 26855 26864 26867
intro 26868
dne 26869
spec 26852 1 26870
+ 394 69
= 26872 6855
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
all 26877
imp 26878 89
spec 1583 127 26751
= 26872 26760
imp 26881 89
all 26882
imp 26883 89
imp 26884 89
all 26885
imp 26886 89
+ 542 163
= 26888 6588
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
all 26893
imp 26894 89
= 26888 3491
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
all 26900
imp 26901 89
imp 26781 26902
imp 26895 26903
+ 549 761
= 26905 1630
imp 26906 89
all 26907
imp 26908 89
imp 26909 89
all 26910
imp 26911 89
= 26905 1621
imp 26913 89
all 26914
imp 26915 89
imp 26916 89
all 26917
imp 26918 89
imp 1628 26919
imp 26912 26920
all 26921
spec 1616 127 26801
spec 26922 17 26923
spec 26904 0 26924
= 3613 7935
imp 26926 89
all 26927
imp 26928 89
imp 26929 89
all 26930
imp 26931 89
spec 26805 127 26807
= 70 542
imp 26934 89
all 26935
imp 26936 89
imp 7762 26781
imp 26937 26938
= 268 549
imp 26940 89
all 26941
imp 26942 89
imp 7637 1628
imp 26943 26944
all 26945
spec 1649 142 26818
spec 26946 17 26947
spec 26939 127 26948
mp 398 26949 3836
imp 7674 7749
spec 7821 127 7822
spec 26951 17 26952
mp 3558 26953 3836
mp 26327 26950 26954
mp 26932 26933 26955
mp 26887 26925 26956
mp 446 26839 3836
mp 26759 26957 26958
mp 26879 26880 26959
mp 527 26871 26960
mp 398 26961 3836
intro 26962
intro 26963
gen 26964
mp 1665 26850 26965
intro 26966
mp 1668 26849 26967
intro 26968
intro 26969
intro 26970
gen 26971
gen 26972
gen 26973
gen 26974
mp 1677 26750 26975
intro 26976
= 1619 7048
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
+ 17 26434
= 26985 1575
imp 26986 89
all 26987
imp 26988 89
spec 26982 0 3836
= 8078 6855
spec 26987 1 3836
= 26985 1
= 163 1
+ 0 163
= 1 26995
= 26995 1
+ 0 2552
spec 3 2552 3836
= 26995 2
refl 6855
law 27001
subst 27000 70 2552 4211 27002
subst 26997 26998 2552 26999 27003
subst 26996 6855 2552 27004 27002
subst 26994 2552 6855 27005 4211
subst 4018 70 5 3836 4020
subst 768 70 6855 27006 27007
= 26985 25
refl 8078
law 27010
subst 27009 7408 0 26440 27011
subst 26993 8549 5 8552 27012
subst 26993 5 6855 27008 27013
mp 26991 26992 27014
intro 27015
mp 26989 26990 27016
intro 27017
mp 26984 3836 27018
intro 27019
gen 27020
mp 943 3836 27021
intro 27022
dne 27023
intro 27024
gen 27025
gen 27026
mp 1654 26977 27027
intro 27028
= 7755 7245
imp 27030 89
all 27031
imp 27032 89
imp 27033 89
all 27034
imp 27035 89
+ 542 4676
+ 394 7294
= 27037 27038
imp 27039 89
all 27040
imp 27041 89
imp 27042 89
all 27043
imp 27044 89
* 549 378
+ 394 27046
= 27047 7245
imp 27048 89
all 27049
imp 27050 89
spec 27043 69 3836
* 542 69
+ 142 27053
* 542 70
+ 127 27055
= 27054 27056
spec 27049 70 3836
= 27047 1
* 4331 5
+ 142 27060
* 6308 17
+ 394 27062
= 27063 1
+ 127 25912
* 6308 5
+ 142 27066
= 27067 1
* 1 6185
+ 27069 127
* 549 163
+ 142 27071
= 1 27072
= 27072 1
+ 127 27069
spec 6104 27069 6105
= 27072 143
= 27071 1
* 542 2552
* 549 4081
= 27080 1
* 1 4331
* 5 6308
= 27083 59
spec 21296 17 21297
refl 27082
law 27086
subst 27084 4331 6185 27085 27087
* 6124 17
* 2047 1
* 5 6053
= 27090 27091
spec 85 542 4191
spec 27092 17 27093
* 2719 17
* 4649 127
= 27096 2246
spec 21296 1 21297
refl 27095
law 27099
subst 27097 2719 6124 27098 27100
= 1 27096
* 4649 1
* 549 59
= 27103 27104
spec 21309 1 21310
spec 27105 17 27106
subst 27102 27095 27079 27107 27100
subst 27081 27095 27089 27101 27108
subst 27081 27089 27082 27094 27109
subst 27081 27082 27069 27088 27110
= 27071 6053
refl 27055
law 27113
subst 27112 70 2552 4211 27114
subst 27078 27079 27069 27111 27115
refl 27056
law 27117
subst 27077 27055 27069 27116 27118
subst 27074 27075 27070 27076 27119
subst 27073 27056 27070 27120 27118
= 27067 143
= 27066 1
* 6185 1
* 6202 5
= 27125 1
* 17 6124
* 127 2047
= 27128 1
* 2552 542
spec 4222 542 4223
* 70 542
* 163 549
= 27133 14024
refl 27132
law 27135
subst 27134 70 2552 4211 27136
= 1 27133
spec 4088 542 4233
subst 27138 27132 27127 27139 27136
subst 27129 27132 27130 27137 27140
subst 27129 27130 27069 27131 27141
* 17 2719
* 127 4649
= 27144 268
refl 27143
law 27146
subst 27145 2719 6124 27098 27147
* 6202 1
* 127 6053
= 27149 27150
spec 4231 542 4232
spec 27151 1 27152
subst 27126 27143 27127 27148 27153
subst 27126 27127 27069 27142 27154
= 27066 64
refl 25912
law 27157
subst 27156 4331 6185 27085 27158
subst 27123 27124 27069 27155 27159
refl 27065
law 27161
subst 27122 25912 27069 27160 27162
subst 27068 27075 27070 27076 27163
subst 27068 27070 27056 27121 27164
+ 142 64
= 6075 27166
= 1 6308
refl 4331
law 27169
subst 27168 4331 394 3836 27170
subst 27167 394 4331 27171 6168
subst 6165 27065 27056 27165 27172
subst 6212 1589 27056 27173 3836
+ 394 2552
= 27063 27175
refl 27061
law 27177
subst 27176 4331 394 3836 27178
subst 27064 1587 27056 27174 27179
* 5 6185
+ 27181 142
= 1 27063
+ 142 27181
spec 6193 27181 6194
= 27063 2518
= 27062 1
* 6185 5
* 6202 17
= 27189 1
* 17 2126
* 127 6153
= 27192 1
* 1069 542
spec 20278 542 20279
* 69 542
* 378 549
= 27197 14024
refl 27196
law 27199
subst 27198 69 1069 3958 27200
= 1 27197
spec 20541 542 20542
subst 27202 27196 27191 27203 27200
subst 27193 27196 27194 27201 27204
subst 27193 27194 27181 27195 27205
* 17 3549
* 549 17
* 127 27208
= 27209 268
spec 21296 5 21297
refl 27207
law 27212
subst 27210 3549 2126 27211 27213
spec 27151 5 27152
subst 27190 27207 27191 27214 27215
subst 27190 27191 27181 27206 27216
= 27062 2552
refl 27060
law 27219
subst 27218 4331 6185 27085 27220
subst 27187 27188 27181 27217 27221
subst 27186 27060 27181 27222 27178
subst 27064 27184 27182 27185 27223
subst 27183 27061 27182 27224 27178
= 27047 2518
= 27046 1
* 542 1069
* 549 929
= 27229 1
* 5 4331
* 17 6308
= 27232 70
refl 27231
law 27234
subst 27233 4331 6185 27085 27235
* 2126 17
* 6153 1
* 17 6053
= 27238 27239
spec 4089 542 4090
spec 27240 17 27241
* 3549 17
* 27208 127
= 27244 2246
refl 27243
law 27246
subst 27245 3549 2126 27211 27247
= 1 27244
* 27208 1
* 549 70
= 27250 27251
spec 21309 5 21310
spec 27252 17 27253
subst 27249 27243 27228 27254 27247
subst 27230 27243 27237 27248 27255
subst 27230 27237 27231 27242 27256
subst 27230 27231 27181 27236 27257
= 27046 6053
refl 27053
law 27260
subst 27259 69 1069 3958 27261
subst 27227 27228 27181 27258 27262
refl 27054
law 27264
subst 27226 27053 27181 27263 27265
subst 27059 27184 27182 27185 27266
subst 27059 27182 27061 27225 27267
subst 27059 27061 27056 27180 27268
mp 27057 27058 27269
intro 27270
mp 27051 27052 27271
intro 27272
mp 27045 3836 27273
intro 27274
gen 27275
mp 1592 3836 27276
intro 27277
dne 27278
mp 27036 3836 27279
intro 27280
gen 27281
mp 1595 3836 27282
intro 27283
dne 27284
mp 6939 3836 27285
intro 27286
gen 27287
mp 1644 3836 27288
intro 27289
dne 27290
intro 27291
intro 27292
gen 27293
gen 27294
gen 27295
gen 27296
mp 1651 27029 27297
intro 27298
spec 26325 1 3836
= 1621 1619
spec 26315 5 3836
+ 142 3030
= 1 27303
refl 1619
law 27305
subst 27304 1619 1621 3836 27306
mp 27301 27302 27307
intro 27308
mp 26317 27300 27309
intro 27310
mp 26327 3836 27311
intro 27312
gen 27313
mp 1624 3836 27314
intro 27315
dne 27316
mp 26320 3836 27317
intro 27318
gen 27319
mp 1627 3836 27320
intro 27321
dne 27322
intro 27323
gen 27324
gen 27325
gen 27326
mp 1641 27299 27327
intro 27328
= 7765 27038
imp 27330 89
all 27331
imp 27332 89
imp 27333 89
all 27334
imp 27335 89
+ 720 7695
+ 542 7697
= 27337 27338
imp 27339 89
all 27340
imp 27341 89
imp 27342 89
all 27343
imp 27344 89
* 720 148
+ 549 27346
= 27347 27038
imp 27348 89
all 27349
imp 27350 89
spec 27343 150 3836
* 549 150
+ 542 27353
* 549 25
+ 142 27355
= 27354 27356
spec 27349 25 3836
= 27347 1
+ 6309 4649
* 720 142
+ 549 27361
* 720 17
+ 27362 27363
= 27364 1
+ 394 27208
+ 27366 4649
+ 542 4666
+ 27368 27363
= 27369 1
+ 7755 27208
+ 542 27363
+ 27372 4666
= 27373 1
+ 7245 27208
+ 7293 4666
= 27376 1
+ 6153 142
+ 14024 27378
* 720 150
+ 394 27380
= 1 27381
= 27381 1
+ 14024 6153
+ 142 27384
* 127 720
+ 2200 27386
+ 394 27387
= 27388 1
+ 142 6153
+ 14024 27390
+ 394 27386
+ 2200 27392
+ 2200 1
= 27393 27394
spec 6193 6153 6194
refl 27391
law 27397
subst 27395 27390 27378 27396 27398
+ 394 27394
+ 2200 2518
= 27400 27401
spec 14195 14024 14196
spec 27402 6153 27403
subst 27389 27391 27379 27399 27404
= 27381 2518
= 27380 1
* 549 42
* 720 3475
= 27409 1
+ 6053 27208
+ 4676 4666
= 27412 1
+ 14024 27208
+ 2200 4666
= 27415 27394
= 7294 15784
spec 66 549 3836
spec 27417 17 27418
refl 27414
law 27420
subst 27416 27208 6153 27419 27421
+ 1 4666
= 27412 27423
spec 27417 1 27418
refl 27411
law 27426
subst 27424 6053 14024 27425 27427
subst 27413 27414 27384 27422 27428
* 720 8
+ 4676 7294
= 27430 27431
* 896 8
+ 7695 7697
= 27433 27434
all 27435
spec 74 549 3836
spec 27436 1 27437
spec 27432 17 27438
subst 27410 27411 27384 27429 27439
= 27380 7294
refl 27355
law 27442
subst 27441 25 42 8141 27443
subst 27407 27408 27384 27440 27444
refl 27356
law 27446
subst 27406 27355 27384 27445 27447
subst 27383 27385 27379 27405 27448
subst 27382 27356 27379 27449 27447
+ 14024 142
+ 27451 6153
+ 2200 394
+ 27453 27386
= 27454 1
+ 27453 1
= 27456 27401
* 17 896
+ 27458 5
+ 27459 1
+ 27458 8
= 27460 27461
all 27462
spec 23 14024 3836
spec 27463 142 27464
spec 27457 6153 27465
subst 27455 27391 27379 27399 27466
+ 27451 27208
+ 27453 4666
= 27469 27456
refl 27468
law 27471
subst 27470 27208 6153 27419 27472
= 27376 27423
= 7293 1
+ 142 14024
spec 6193 14024 6194
= 7293 2518
refl 7245
law 27479
subst 27478 6053 14024 27425 27480
subst 27475 27476 27451 27477 27481
refl 27375
law 27483
subst 27474 7245 27451 27482 27484
subst 27377 27468 27452 27473 27485
subst 27377 27452 27379 27467 27486
subst 27377 27379 27356 27450 27487
= 27373 27423
refl 27371
law 27490
subst 27489 7755 7245 3836 27491
subst 27374 27375 27356 27488 27492
+ 6153 394
+ 2047 27494
= 1 27373
+ 2047 394
+ 27497 6153
* 17 720
+ 27499 542
+ 27500 27386
= 27501 1
+ 394 6153
+ 2047 27503
+ 542 27386
+ 27499 27505
+ 27499 1
= 27506 27507
spec 18434 6153 18435
refl 27504
law 27510
subst 27508 27503 27494 27509 27511
+ 27500 1
+ 27499 2669
= 27513 27514
+ 14347 5
+ 27516 1
+ 14347 8
= 27517 27518
all 27519
spec 23 2047 3836
spec 27520 394 27521
spec 27515 6153 27522
subst 27502 27504 27495 27512 27523
+ 27497 27208
+ 27500 4666
= 27526 27513
refl 27525
law 27528
subst 27527 27208 6153 27419 27529
= 27372 1
+ 394 2047
spec 18434 2047 18435
= 27372 2669
spec 27417 5 27418
refl 7755
law 27536
subst 27534 4649 2047 27535 27537
subst 27531 27532 27497 27533 27538
subst 27489 7755 27497 27539 27491
subst 27374 27525 27498 27530 27540
subst 27374 27498 27495 27524 27541
subst 27496 27371 27495 27542 27491
+ 27494 2047
+ 27386 542
+ 27545 27499
= 27546 1
+ 6153 27497
+ 27386 27507
+ 27386 1
+ 27499 27550
= 27549 27551
* 142 896
+ 27553 8
+ 27553 1
+ 5 27555
= 27554 27556
all 27557
spec 34 6153 3836
spec 27558 2047 27559
spec 27552 394 27560
+ 6153 27532
+ 542 27499
+ 27386 27563
= 27564 27550
refl 27562
law 27566
subst 27565 27532 27497 27533 27567
+ 27545 1
+ 27386 2669
= 27569 27570
+ 27553 5
+ 27572 1
= 27573 27554
all 27574
spec 23 6153 3836
spec 27575 394 27576
spec 27571 2047 27577
subst 27547 27562 27548 27568 27578
subst 27547 27548 27495 27561 27579
+ 27494 4649
+ 27545 27363
= 27582 27569
refl 27581
law 27584
subst 27583 4649 2047 27535 27585
+ 1 27363
= 27369 27587
= 27368 1
= 27368 2669
refl 27366
law 27591
subst 27590 27208 6153 27419 27592
subst 27589 27503 27494 27509 27593
refl 27367
law 27595
subst 27588 27366 27494 27594 27596
subst 27370 27581 27544 27586 27597
subst 27370 27544 27495 27580 27598
subst 27370 27495 27371 27543 27599
subst 27370 27371 27356 27493 27600
= 27364 27587
refl 27360
law 27603
subst 27602 6309 27366 3836 27604
subst 27365 27367 27356 27601 27605
+ 6202 542
+ 2047 27607
= 1 27364
+ 27607 2047
* 142 720
+ 27611 549
+ 27612 27499
= 27613 1
+ 2047 542
+ 6202 27615
+ 27611 27507
+ 27611 1
+ 27499 27618
= 27617 27619
* 394 896
+ 27621 8
+ 27621 1
+ 5 27623
= 27622 27624
all 27625
spec 34 6202 3836
spec 27626 2047 27627
spec 27620 542 27628
+ 542 2047
+ 6202 27630
+ 549 27499
+ 27611 27632
= 27633 27618
+ 1 549
= 11175 27635
spec 15 542 3836
spec 27636 2047 27637
refl 27631
law 27639
subst 27634 27630 27615 27638 27640
+ 27612 1
+ 27611 11175
= 27642 27643
+ 27621 5
+ 27645 1
= 27646 27622
all 27647
spec 23 6202 3836
spec 27648 542 27649
spec 27644 2047 27650
subst 27614 27631 27616 27641 27651
subst 27614 27616 27608 27629 27652
+ 27607 4649
+ 27612 27363
= 27655 27642
refl 27654
law 27657
subst 27656 4649 2047 27535 27658
= 27362 1
+ 542 6202
spec 27636 6202 27637
= 27362 11175
spec 27417 127 27418
refl 6309
law 27665
subst 27663 6308 6202 27664 27666
subst 27660 27661 27607 27662 27667
subst 27602 6309 27607 27668 27604
subst 27365 27654 27610 27659 27669
subst 27365 27610 27608 27653 27670
subst 27609 27360 27608 27671 27604
+ 2047 6202
+ 542 27673
+ 27499 27611
+ 549 27675
= 27676 1
+ 2047 27661
+ 549 27611
+ 27499 27679
= 27680 27507
refl 27678
law 27682
subst 27681 27661 27607 27662 27683
+ 549 27507
+ 27499 11175
= 27685 27686
+ 720 8
+ 5 11190
= 27688 27689
all 27690
spec 34 542 3836
spec 27691 2047 27692
spec 27687 6202 27693
subst 27677 27678 27608 27684 27694
= 27347 11175
= 27346 1
* 549 3475
* 720 3428
= 27699 1
+ 4649 6308
+ 27363 27361
= 27702 1
+ 2047 6308
+ 27499 27361
= 27705 27507
refl 27704
law 27707
subst 27706 6308 6202 27664 27708
+ 1 27361
= 27702 27710
refl 27701
law 27712
subst 27711 4649 2047 27535 27713
subst 27703 27704 27673 27709 27714
* 720 25
+ 27363 7294
= 27716 27717
spec 27436 5 27437
spec 27718 127 27719
subst 27700 27701 27673 27715 27720
= 27346 7294
spec 6104 5 6105
refl 27353
law 27724
subst 27722 150 3475 27723 27725
subst 27697 27698 27673 27721 27726
refl 27354
law 27728
subst 27696 27353 27673 27727 27729
subst 27359 27674 27608 27695 27730
subst 27359 27608 27360 27672 27731
subst 27359 27360 27356 27606 27732
mp 27357 27358 27733
intro 27734
mp 27351 27352 27735
intro 27736
mp 27345 3836 27737
intro 27738
gen 27739
mp 27032 3836 27740
intro 27741
dne 27742
mp 27336 3836 27743
intro 27744
gen 27745
mp 27035 3836 27746
intro 27747
dne 27748
mp 7981 3836 27749
intro 27750
gen 27751
mp 1592 3836 27752
intro 27753
dne 27754
mp 7974 3836 27755
intro 27756
gen 27757
mp 1595 3836 27758
intro 27759
dne 27760
intro 27761
intro 27762
gen 27763
gen 27764
gen 27765
gen 27766
mp 1618 27329 27767
intro 27768
+ 127 161
= 1620 27770
imp 27771 89
all 27772
imp 27773 89
= 1620 161
imp 27775 89
all 27776
imp 27777 89
= 1588 6113
imp 27779 89
all 27780
imp 27781 89
= 1588 142
imp 27783 89
all 27784
imp 27785 89
imp 27782 27786
imp 2461 27787
= 2719 18
imp 27789 89
all 27790
imp 27791 89
imp 27792 9321
imp 2762 27793
all 27794
spec 1572 127 3836
spec 27795 17 27796
spec 27788 163 27797
= 163 163
spec 27776 5 3836
mp 27799 27800 4465
intro 27801
mp 27778 27798 27802
= 268 1574
spec 27772 1 3836
= 1 27770
refl 1574
law 27807
subst 27806 1574 1575 3836 27808
+ 0 761
= 1 27810
= 27810 1
+ 0 2246
spec 3 2246 3836
= 27810 2
refl 1575
law 27816
subst 27815 268 2246 4197 27817
subst 27812 27813 2246 27814 27818
subst 27811 1575 2246 27819 27817
subst 13304 2246 1575 27820 4197
subst 13304 1575 1574 27809 27821
mp 27804 27805 27822
intro 27823
mp 27774 27803 27824
mp 1645 3836 27825
intro 27826
gen 27827
mp 1578 3836 27828
intro 27829
dne 27830
mp 272 3836 27831
intro 27832
gen 27833
mp 1581 3836 27834
intro 27835
dne 27836
intro 27837
gen 27838
gen 27839
mp 1585 27769 27840
intro 27841
= 268 8188
imp 27843 89
all 27844
imp 27845 89
= 1620 18
imp 27847 89
all 27848
imp 27849 89
imp 27850 2602
imp 3854 27851
= 1588 18
imp 27853 89
all 27854
imp 27855 89
imp 27856 2461
imp 2564 27857
all 27858
spec 1567 17 3836
spec 27859 1 27860
spec 27852 5 27861
mp 1154 27862 3836
subst 2602 8 13 5533 3836
mp 27846 27863 27864
intro 27865
intro 27866
gen 27867
gen 27868
gen 27869
mp 1573 27842 27870
intro 27871
= 1620 3387
imp 27873 89
all 27874
= 1588 127
imp 27876 89
all 27877
imp 27878 89
+ 5840 1
= 27880 142
imp 27881 89
all 27882
imp 27883 89
spec 102 142 3836
subst 2762 0 17 4538 27885
intro 27886
= 128 0
imp 27888 89
all 27889
imp 27890 89
spec 1480 17 3836
+ 0 142
= 6110 27893
imp 27894 89
all 27895
imp 27896 89
+ 0 5
= 6114 27898
imp 27899 89
all 27900
imp 27901 89
= 143 0
imp 27903 89
all 27904
imp 27905 89
imp 27902 27906
+ 505 1
= 27908 18
imp 27909 89
all 27910
imp 27911 89
imp 27912 16721
all 27913
spec 181 17 3836
spec 27914 0 27915
spec 27907 127 27916
= 27880 27893
imp 27918 89
all 27919
imp 27920 89
= 6110 5840
imp 27922 89
all 27923
imp 27924 89
= 8299 5865
imp 27926 89
all 27927
imp 27928 89
+ 5865 1
= 27930 5
imp 27931 89
all 27932
imp 27933 89
imp 27934 8311
imp 27929 27935
+ 0 127
spec 8326 3387 8327
spec 27936 27937 27938
= 3430 3387
= 6083 1
imp 27941 8311
spec 125 3430 3836
spec 27942 3387 27943
= 1 5840
subst 27945 3387 3430 6133 8817
mp 27940 27944 27946
mp 27925 27939 27947
= 143 27893
imp 27949 89
all 27950
imp 27951 89
= 27930 394
imp 27953 89
all 27954
imp 27955 89
imp 8341 27934
imp 27956 27957
+ 542 394
+ 27959 1
= 27960 17
imp 27961 89
all 27962
imp 27963 89
= 27960 5
imp 27965 89
all 27966
imp 27967 89
imp 123 27968
imp 27964 27969
all 27970
spec 140 3387 3836
spec 27971 127 27972
spec 27958 27937 27973
mp 27884 27974 3836
= 127 27937
spec 17881 27937 17882
= 1 27893
spec 3 127 3836
refl 27937
law 27980
subst 27978 27937 127 27979 27981
mp 27976 27977 27982
mp 27952 27975 27983
mp 27921 27948 27984
mp 27897 27917 27985
mp 27891 27892 27986
mp 780 27887 27987
intro 27988
all 4309
imp 27990 89
= 27880 1586
imp 27992 89
all 27993
imp 27994 89
= 27930 4331
imp 27996 89
all 27997
imp 27998 89
= 4332 5
imp 28000 89
all 28001
imp 28002 89
imp 28003 27934
imp 27999 28004
spec 27971 1620 27972
spec 28005 127 28006
= 3387 1620
imp 8810 27934
spec 125 3387 3836
spec 28009 1620 28010
= 1 1586
refl 1620
law 28013
subst 28012 1620 3387 3836 28014
mp 28008 28011 28015
mp 27995 28007 28016
all 4398
imp 28018 89
= 3934 3030
imp 28020 89
all 28021
imp 28022 89
= 4332 7478
imp 28024 89
all 28025
imp 28026 89
+ 7478 1
= 28028 5
imp 28029 89
all 28030
imp 28031 89
imp 28032 28003
imp 28027 28033
+ 6308 1
= 28035 17
imp 28036 89
all 28037
imp 28038 89
= 28035 5
imp 28040 89
all 28041
imp 28042 89
imp 123 28043
imp 28039 28044
all 28045
spec 140 1620 3836
spec 28046 761 28047
spec 28034 127 28048
= 2669 542
imp 28050 89
all 28051
imp 28052 89
= 4332 3549
imp 28054 89
all 28055
imp 28056 89
imp 123 28057
imp 28053 28058
= 11175 549
imp 28060 89
all 28061
imp 28062 89
+ 27208 1
= 28064 4649
imp 28065 89
all 28066
imp 28067 89
imp 123 28068
imp 28063 28069
all 28070
= 11190 127
imp 28072 89
all 28073
imp 28074 89
+ 27363 1
= 28076 163
imp 28077 89
all 28078
imp 28079 89
imp 123 28080
imp 28075 28081
all 28082
all 28083
spec 172 142 3836
spec 28084 142 28085
spec 28071 1 28086
spec 28059 5 28087
spec 107 142 3836
mp 8351 28088 28089
mp 219 28090 5428
mp 28023 28049 28091
= 3030 1
imp 28093 28032
spec 125 761 3836
spec 28094 127 28095
mp 25280 28096 3836
mp 28019 28092 28097
mp 27991 28017 28098
mp 27884 27989 28099
mp 27879 3836 28100
intro 28101
= 2719 142
imp 28103 89
all 28104
imp 28105 89
spec 28104 1 3836
= 8159 5840
= 6131 4979
= 3549 142
imp 28109 28110
+ 1 27208
= 28112 13
= 27208 5
imp 28113 28114
all 28115
spec 46 1588 3836
spec 28116 127 28117
spec 28111 142 28118
= 3550 1
+ 3030 1588
+ 7478 3549
= 28122 1
* 394 25
* 542 150
= 28125 1
= 28125 2719
refl 28124
law 28128
subst 28127 25 5 3836 28129
subst 28126 1586 5840 3836 28130
= 1 28125
* 542 128
+ 7478 2719
= 28133 28134
* 549 8
+ 4649 6053
= 28136 28137
all 28138
spec 74 394 3836
spec 28139 17 28140
spec 28135 1 28141
subst 28132 28124 28121 28142 28129
subst 28123 28124 5840 28131 28143
= 3550 6131
= 1 7478
refl 3030
law 28147
subst 28146 3030 142 3836 28148
refl 8159
law 28150
subst 28145 142 3030 28149 28151
subst 28120 28121 5840 28144 28152
mp 28108 28119 28153
mp 27876 28107 28154
intro 28155
mp 28106 3836 28156
intro 28157
gen 28158
mp 122 3836 28159
intro 28160
dne 28161
mp 27879 3836 28162
intro 28163
mp 215 28102 28164
intro 28165
dne 28166
mp 27879 3836 28167
intro 28168
gen 28169
mp 27875 3836 28170
intro 28171
dne 28172
mp 3854 3836 28173
intro 28174
gen 28175
mp 271 3836 28176
intro 28177
dne 28178
intro 28179
intro 28180
gen 28181
gen 28182
gen 28183
mp 1568 27872 28184
intro 28185
mp 1543 3836 3836
intro 28187
intro 28188
mp 1545 3836 28189
intro 28190
dne 28191
mp 1542 28192 10073
intro 28193
dne 28194
mp 298 3836 28195
mp 1545 3836 26842
intro 28197
dne 28198
mp 446 3836 28199
imp 527 446
imp 398 28201
all 28202
imp 28203 89
imp 2786 28204
imp 28205 89
imp 28206 89
imp 2806 28207
mp 28206 3836 3836
intro 28209
intro 28210
mp 28208 3836 28211
intro 28212
dne 28213
mp 28203 3836 3836
intro 28215
intro 28216
mp 28205 28214 28217
intro 28218
dne 28219
spec 28202 1 28220
mp 527 28221 3836
mp 446 28222 3836
intro 28223
intro 28224
gen 28225
mp 1549 28200 28226
intro 28227
mp 1552 28196 28228
intro 28229
intro 28230
gen 28231
gen 28232
gen 28233
mp 1559 28186 28234
intro 28235
imp 1514 89
all 28237
imp 28238 89
imp 26458 89
all 28240
imp 28241 89
spec 28240 1 3836
imp 791 26458
imp 766 26483
all 28245
imp 26563 26509
all 28247
all 28248
spec 1518 127 3836
spec 28249 17 28250
spec 28246 5 28251
spec 28244 1 28252
mp 822 28253 3836
mp 1514 28243 28254
intro 28255
mp 28242 3836 28256
intro 28257
gen 28258
mp 1493 3836 28259
intro 28260
dne 28261
mp 28239 3836 28262
intro 28263
gen 28264
mp 1496 26686 28265
intro 28266
dne 28267
mp 1535 3836 28268
intro 28269
= 5 5
imp 206 28271
+ 59 17
= 28273 17
imp 28274 89
all 28275
imp 28276 89
imp 28277 89
imp 201 28278
imp 28279 89
imp 259 28280
imp 28281 89
imp 28272 28282
imp 28283 89
spec 1533 5 3836
intro 7999
mp 28272 3836 28286
mp 28281 28287 26735
intro 28288
mp 28284 28285 28289
intro 28290
mp 1535 3836 28291
intro 28292
mp 207 28270 28293
intro 28294
dne 28295
gen 28296
gen 28297
mp 1537 28236 28298
intro 28299
mp 1502 3836 4542
mp 453 3836 4535
spec 1505 5 3836
mp 821 3836 26578
intro 28304
dne 28305
mp 819 28303 28306
intro 28307
mp 1507 28302 28308
intro 28309
intro 28310
mp 1511 28301 28311
intro 28312
intro 28313
gen 28314
gen 28315
gen 28316
gen 28317
mp 1519 28300 28318
intro 28319
imp 807 89
all 28321
imp 28322 89
imp 26410 89
all 28324
imp 28325 89
+ 4885 5
= 28327 142
imp 28328 89
all 28329
imp 28330 89
imp 28331 89
imp 23487 28332
imp 28333 89
imp 28334 89
all 28335
spec 330 1 3836
spec 329 17 28337
+ 4897 1
= 28339 394
imp 28340 89
imp 9218 28341
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
imp 28346 89
all 28347
imp 28348 89
+ 598 1
= 28350 542
imp 28351 89
imp 9292 28352
imp 28353 89
imp 28354 89
all 28355
imp 28356 89
imp 28357 89
all 28358
imp 28359 89
spec 28358 1 3836
imp 616 28329
imp 28362 89
spec 28344 5 3836
mp 28328 17710 3836
intro 28365
mp 28363 28364 28366
intro 28367
mp 28346 28361 28368
intro 28369
mp 28360 3836 28370
intro 28371
gen 28372
mp 28330 3836 28373
intro 28374
dne 28375
intro 28376
mp 28331 3836 3836
intro 28378
intro 28379
mp 28333 3836 28380
intro 28381
dne 28382
mp 28331 28377 28383
intro 28384
mp 23487 3836 3836
intro 28386
intro 28387
mp 28333 3836 28388
intro 28389
dne 28390
mp 23487 28385 28391
intro 28392
mp 28334 28393 3836
mp 28349 3836 28394
intro 28395
gen 28396
mp 28336 28338 28397
intro 28398
dne 28399
subst 28326 208 5 21474 28400
mp 28323 3836 28401
intro 28402
gen 28403
mp 211 21458 28404
intro 28405
dne 28406
intro 28407
gen 28408
gen 28409
mp 1500 28320 28410
intro 28411
= 319 183
imp 28413 89
all 28414
imp 28415 89
imp 28416 89
imp 317 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 329 28422
all 28423
= 28327 0
imp 28425 89
all 28426
imp 28427 89
imp 28428 89
imp 23487 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
ind 329
+ 58 0
= 28436 0
imp 28437 89
all 28438
imp 28439 89
imp 28440 89
imp 250 28441
imp 28442 89
spec 28432 0 3836
* 208 0
+ 28445 0
= 28446 0
spec 28438 0 3836
* 6 0
+ 28449 0
= 28450 1
mul0 208
law 28452
add0 28445
law 28454
subst 28451 28445 0 28453 28455
mp 28447 28448 28456
intro 28457
mp 28440 22368 28458
intro 28459
mp 28443 28444 28460
intro 28461
mp 28434 28435 28462
+ 601 5
= 28464 313
imp 28465 89
all 28466
imp 28467 89
imp 28468 89
imp 9218 28469
imp 28470 89
imp 28471 89
all 28472
imp 28473 89
mp 323 3836 3836
intro 28475
intro 28476
mp 325 3836 28477
intro 28478
dne 28479
+ 17555 5
= 28481 591
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
imp 9292 28486
imp 28487 89
imp 28488 89
all 28489
imp 28490 89
= 6 313
imp 28492 89
= 15743 591
imp 28494 89
all 28495
imp 28496 89
+ 601 183
= 28498 313
imp 28499 89
all 28500
imp 28501 89
imp 28502 89
imp 28497 28503
imp 28504 89
spec 28489 6 3836
imp 10524 89
imp 28507 24924
imp 5026 28508
spec 225 6 3836
spec 28509 313 28510
mp 10675 28511 3836
mp 28493 28512 3836
mp 28497 3836 28513
+ 318 6
= 28515 183
spec 28500 1 3836
+ 598 183
= 28518 1
s 319
s 17548
= 28521 208
refl 28520
law 28523
subst 28522 319 17 3836 28524
addS 318 5
law 28526
subst 28519 28520 183 28525 28527
mp 28516 28517 28528
intro 28529
mp 28502 28514 28530
intro 28531
mp 28505 28506 28532
intro 28533
mp 28491 3836 28534
intro 28535
+ 601 0
= 28537 313
imp 28538 89
all 28539
imp 28540 89
imp 28541 89
imp 4805 28542
imp 28543 89
spec 28489 0 3836
spec 250 127 3836
mp 4805 3836 28546
* 313 208
+ 28548 0
= 28549 183
spec 28539 208 3836
+ 5316 0
= 28552 1
+ 318 313
= 5159 1
+ 64 1
+ 64 183
= 28556 28557
= 1 591
refl 6
law 28560
subst 22438 6 313 3836 28561
refl 313
law 28563
subst 28559 313 6 28562 28564
+ 58 6
refl 28566
law 28567
subst 28558 6 313 28565 28568
subst 28555 28515 183 28528 28569
mulS 313 1
law 28571
add0 28548
law 28573
subst 28553 28548 28554 28572 28574
subst 28553 28554 183 28570 28575
mp 28550 28551 28576
intro 28577
mp 28541 28547 28578
intro 28579
mp 28544 28545 28580
intro 28581
mp 28491 3836 28582
intro 28583
mp 28493 28536 28584
intro 28585
dne 28586
mp 28491 3836 28587
intro 28588
gen 28589
mp 322 28480 28590
intro 28591
dne 28592
intro 28593
mp 325 3836 17694
intro 28595
dne 28596
mp 317 28594 28597
mp 28474 3836 28598
intro 28599
gen 28600
mp 328 3836 28601
intro 28602
dne 28603
intro 28604
gen 28605
mp 28424 28463 28606
gen 28607
mp 331 28412 28608
intro 28609
gen 4528
mp 251 28610 28611
intro 28612
mp 368 28613 5451
intro 28614
mp 102 3836 26010
mp 92 3836 23565
intro 3836
intro 28618
gen 28619
mp 1484 28617 28620
intro 28621
mp 1487 28616 28622
intro 28623
gen 28624
mp 1491 28615 28625
intro 28626
spec 228 0 8777
mp 1479 28628 3836
mp 112 28629 4527
intro 28630
gen 28631
mp 1481 28627 28632
intro 28633
= 3098 17
imp 28635 89
all 28636
imp 28637 89
spec 2789 845 3836
mp 1135 28639 10592
mp 28638 28640 3836
= 17 3103
imp 28642 89
all 28643
* 845 208
= 28645 5
spec 1183 208 3836
spec 8099 183 8100
= 184 1072
imp 28649 89
all 28650
imp 28651 89
spec 15955 183 15956
+ 127 845
= 28654 1
+ 51 10456
= 1 1072
= 1072 1
+ 10456 51
+ 14180 51
= 28660 1
+ 51 3746
+ 51 3749
= 28663 246
refl 28662
law 28665
subst 28664 3746 10456 14202 28666
+ 14180 1
= 28668 14227
spec 10397 17 10398
spec 28669 51 28670
subst 28661 28662 28656 28667 28671
s 10456
= 1 28660
+ 10456 0
s 28675
+ 14180 0
s 28677
= 28678 208
add0 10456
law 28680
refl 28676
law 28682
subst 28679 28675 10456 28681 28683
addS 10456 0
law 28685
subst 28661 28676 28673 28684 28686
refl 28659
law 28688
subst 28674 28659 28673 28687 28689
= 1072 208
refl 1974
law 28692
subst 28691 183 10456 14215 28693
subst 28658 28673 28659 28690 28694
subst 28658 28659 28656 28672 28695
subst 28657 1974 28656 28696 28693
+ 17 6736
+ 127 6736
= 28699 1
spec 14228 51 14229
subst 28700 28662 28656 28667 28701
= 28654 128
refl 3108
law 28704
subst 28703 845 6736 6749 28705
subst 28655 28698 28656 28702 28706
subst 28655 28656 1974 28697 28707
subst 5026 3108 1974 28708 3836
mp 28652 28653 28709
mp 26056 28648 28710
imp 37 89
imp 4629 4809
imp 665 28713
spec 225 17 3836
spec 28714 5 28715
imp 2029 89
spec 23795 17 23796
mp 28717 28718 3836
mp 132 28716 28719
subst 1501 17 5 3836 3917
mp 1714 3836 28721
intro 28722
mp 28712 28720 28723
mp 6898 28711 28724
subst 1399 5 183 28725 7999
= 1 313
refl 183
law 28728
subst 28727 183 10456 14215 28729
subst 14203 10456 183 28730 14202
subst 14203 183 5 28726 28731
= 10288 10421
subst 1501 17 3103 3836 3917
+ 51 3417
+ 51 28735
+ 3103 51
+ 1175 51
= 1 28738
= 28738 1
+ 28735 51
= 10350 1
+ 3417 51
+ 51 28743
= 10355 246
= 10354 1
+ 1 246
spec 19708 1 19710
+ 1 10421
= 10371 8
refl 28749
law 28751
subst 28750 10421 246 20740 28752
+ 5959 1
+ 5 8
= 28754 28755
spec 22 1 18277
spec 28756 51 28757
subst 28746 28749 28747 28753 28758
subst 28746 28747 28735 28748 28759
refl 28744
law 28761
subst 28745 28743 28735 28760 28762
+ 10346 1
+ 51 28754
= 28764 28765
spec 10397 3417 10398
spec 28766 51 28767
subst 28742 28744 28736 28763 28768
= 28738 10421
= 1175 10421
refl 3103
law 28772
subst 28771 1111 3417 8744 28773
subst 10307 28743 28735 28760 28774
refl 28737
law 28776
subst 28770 3103 28735 28775 28777
subst 28740 28741 28736 28769 28778
subst 28739 28737 28736 28779 28777
* 6736 246
= 10455 1
+ 246 246
= 10459 1
+ 51 28747
= 10462 246
refl 28785
law 28787
subst 28786 28747 28735 28748 28788
spec 10396 246 20735
subst 28784 28785 28736 28789 28790
+ 10498 10498
= 10475 1
+ 246 10498
= 10479 10394
refl 28794
law 28796
subst 28795 10498 246 21899 28797
+ 1 10474
= 10475 28799
refl 28792
law 28801
subst 28800 10498 246 21899 28802
subst 28793 28794 28783 28798 28803
spec 8730 246 8737
subst 28782 28792 28783 28804 28805
subst 28782 28783 28736 28791 28806
* 6736 208
= 10521 8711
refl 28808
law 28810
subst 28809 208 246 20756 28811
= 10288 21913
refl 28645
law 28814
subst 28813 845 6736 6749 28815
subst 10289 28808 28781 28812 28816
subst 10289 28781 28736 28807 28817
subst 10289 28736 28737 28780 28818
subst 28733 3103 17 28734 28819
subst 10289 3746 5 28732 28820
mp 28646 28647 28821
intro 28822
mp 1185 3836 28823
intro 28824
gen 28825
mp 28644 3836 28826
intro 28827
dne 28828
mp 1115 10287 28829
mp 446 28830 3836
mp 6779 28641 28831
mp 89 3836 28832
intro 28833
subst 527 1 5 3836 3836
mp 2786 3836 28835
mp 89 3836 28836
intro 28837
mp 1321 28834 28838
intro 28839
dne 28840
mp 89 3836 28841
intro 28842
mp 446 10046 3836
mp 89 3836 28844
intro 28845
mp 1349 28843 28846
intro 28847
dne 28848
intro 28849
intro 28850
intro 28851
gen 28852
intro 28853
intro 28854
intro 28855
intro 28856
gen 28857
gen 28858
mp 3121 28634 28859
intro 28860
mp 201 3836 5408
intro 28862
dne 28863
intro 28864
gen 28865
gen 28866
mp 1163 28861 28867
intro 28868
mp 590 28869 5440
intro 28870
imp 760 2787
imp 1120 28872
spec 28873 1 3836
mp 1120 28874 3836
mp 786 28875 3836
mp 446 28876 10053
intro 28877
intro 28878
intro 28879
gen 28880
intro 28881
intro 28882
gen 28883
gen 28884
gen 28885
mp 3097 28871 28886
intro 28887
subst 446 1 845 10624 3836
mp 1185 3836 28889
intro 28890
intro 28891
intro 28892
gen 28893
intro 28894
gen 28895
mp 1131 28888 28896
intro 28897
+ 3746 1
= 28899 3718
imp 28900 89
all 28901
imp 28902 89
= 6114 18
imp 28904 89
all 28905
imp 28906 89
imp 28907 2503
all 28908
spec 181 5 3836
spec 28909 1 28910
spec 179 51 28911
= 184 3718
imp 28913 89
all 28914
imp 28915 89
= 28899 183
imp 28917 89
all 28918
imp 28919 89
+ 3749 1
= 28921 313
imp 28922 89
all 28923
imp 28924 89
= 28921 5
imp 28926 89
all 28927
imp 28928 89
imp 5026 28929
imp 28925 28930
+ 5482 1
= 28932 17
imp 28933 89
all 28934
imp 28935 89
= 28932 5
imp 28937 89
all 28938
imp 28939 89
imp 123 28940
imp 28936 28941
all 28942
spec 140 3718 3836
spec 28943 6 28944
spec 28931 10421 28945
= 3718 6
imp 10525 28929
spec 125 3718 3836
spec 28948 6 28949
subst 22438 6 8731 10538 28561
subst 10525 8731 6 28951 10374
mp 28947 28950 28952
mp 28920 28946 28953
= 7 3718
imp 28955 89
all 28956
imp 28957 89
spec 23982 10421 23983
mp 188 28959 3836
= 208 10421
spec 24468 10421 24469
subst 20741 10421 246 20740 20754
subst 20738 246 10421 28963 20756
mp 28961 28962 28964
mp 28958 28960 28965
mp 28916 28954 28966
mp 28903 28912 28967
intro 28968
gen 28969
gen 28970
mp 283 28898 28971
intro 28972
mp 781 12585 23450
intro 28974
mp 206 28975 8799
intro 28976
mp 4429 8798 28977
mp 259 23505 28978
mp 12387 28979 23509
mp 1120 10044 28980
mp 409 28981 25098
mp 446 28982 10053
intro 28983
dne 28984
intro 28985
intro 28986
gen 28987
mp 1208 10043 28988
intro 28989
intro 28990
intro 28991
intro 28992
gen 28993
gen 28994
mp 3086 28973 28995
intro 28996
= 4203 17
spec 27877 59 3836
* 394 69
= 29000 1
* 3030 5
= 29002 1
= 29002 64
refl 4202
law 29005
subst 29004 761 127 3836 29006
subst 29003 268 17 3836 29007
= 1 29002
spec 25324 1 25325
subst 29009 4202 4203 29010 29006
subst 29001 4202 17 29008 29011
mp 28998 28999 29012
intro 29013
mp 27879 3836 29014
intro 29015
gen 29016
mp 271 3836 29017
intro 29018
dne 29019
mp 3854 3836 29020
intro 29021
gen 29022
mp 271 3836 29023
intro 29024
dne 29025
intro 29026
intro 29027
gen 29028
gen 29029
gen 29030
mp 1159 28997 29031
intro 29032
all 829
imp 29034 89
= 128 163
imp 29036 89
all 29037
imp 29038 89
= 143 161
imp 29040 89
all 29041
imp 29042 89
= 162 5
imp 29044 89
all 29045
imp 29046 89
imp 29047 665
imp 29043 29048
spec 16724 70 16725
spec 29049 5 29050
= 143 761
imp 29052 89
all 29053
imp 29054 89
imp 259 29055
spec 289 17 3836
spec 29056 1 29057
mp 259 29058 8802
mp 29039 29051 29059
imp 26994 29047
spec 125 70 3836
spec 29061 5 29062
mp 839 29063 3836
mp 29035 29060 29064
intro 29065
= 163 268
subst 29067 1 0 3836 4020
subst 26994 7408 0 26440 29068
subst 768 70 0 29069 27007
mp 781 3836 29070
intro 29071
mp 207 29066 29072
mp 132 3836 29073
intro 29074
gen 29075
mp 943 3836 29076
intro 29077
dne 29078
intro 29079
intro 29080
gen 29081
gen 29082
mp 1348 29033 29083
intro 29084
+ 3847 1
= 29086 69
imp 29087 89
all 29088
imp 29089 89
= 25 3847
imp 29091 89
all 29092
imp 29093 89
= 128 19102
imp 29095 89
all 29096
imp 29097 89
+ 19102 1
= 29099 5
imp 29100 89
all 29101
imp 29102 89
imp 29103 136
imp 29098 29104
spec 8279 3846 8280
spec 29105 59 29106
= 5 3846
spec 5430 3846 5431
mp 29108 29109 3885
mp 29094 29107 29110
= 29099 163
imp 29112 89
all 29113
imp 29114 89
imp 259 29115
imp 8333 29116
= 162 761
imp 29118 89
all 29119
imp 29120 89
imp 123 29121
imp 8337 29122
all 29123
spec 24141 5 24142
spec 29124 51 29125
spec 29117 1 29126
mp 10650 29127 10652
mp 259 29128 3836
mp 29090 29111 29129
intro 29130
gen 29131
gen 29132
mp 290 29085 29133
intro 29134
subst 4481 48 5 3836 4478
subst 768 48 0 4482 29136
mp 781 3836 29137
intro 29138
gen 29139
mp 1336 3836 29140
intro 29141
dne 29142
intro 29143
gen 29144
mp 1339 29135 29145
intro 29146
mp 2931 3836 3836
mp 3078 29148 3836
intro 29149
mp 3081 29147 29150
intro 29151
mp 2955 3836 3836
mp 2964 3836 3836
mp 3046 3836 3836
mp 3069 29155 3836
intro 29156
mp 3072 29154 29157
intro 29158
mp 3075 29153 29159
intro 29160
mp 3078 29152 29161
intro 29162
imp 3854 89
imp 3056 29164
imp 29164 3056
imp 29166 89
imp 29165 29167
imp 1204 4992
imp 1777 29169
all 29170
imp 29171 89
imp 2424 29172
imp 29173 89
imp 25444 2462
imp 2462 25444
imp 29176 89
imp 29175 29177
imp 29178 89
imp 29174 29179
spec 2942 127 3836
spec 29180 5 29181
mp 3053 29182 3836
mp 29166 3836 3836
intro 29184
intro 29185
mp 29168 29183 29186
intro 29187
dne 29188
imp 1154 2461
imp 27879 29190
imp 944 2762
imp 9321 29192
all 29193
spec 1158 127 3836
spec 29194 5 29195
spec 29191 17 29196
mp 3854 29197 3836
mp 2786 29198 3836
mp 1645 3836 29199
intro 29200
mp 29164 29189 29201
mp 3056 3836 29202
imp 3058 2603
imp 2603 3058
imp 29205 89
imp 29204 29206
spec 29180 1 29181
mp 3053 29208 3836
mp 29205 3836 3836
intro 29210
intro 29211
mp 29207 29209 29212
intro 29213
dne 29214
spec 29194 1 29195
spec 25859 17 29216
mp 2602 29217 3836
subst 9549 59 17 3874 9994
mp 24026 24027 29219
intro 29220
mp 446 29218 29221
mp 1645 3836 29222
intro 29223
mp 2603 29215 29224
mp 3058 29203 29225
intro 29226
intro 29227
intro 29228
intro 29229
intro 29230
gen 29231
gen 29232
gen 29233
gen 29234
mp 3069 29163 29235
intro 29236
= 17 7478
= 235 25287
* 7490 208
= 3898 29240
= 127 7490
imp 29241 29242
spec 8873 7478 8874
spec 29243 1 29244
* 7490 1
= 268 29246
= 2086 1
* 7478 142
= 2326 1
= 4639 1
* 542 751
* 549 4062
= 29253 1
* 127 15480
* 7490 394
= 1 29256
= 29256 1
* 12967 142
* 25771 394
= 29260 1
* 127 3007
* 142 3012
= 29263 1620
spec 21296 142 21297
refl 29262
law 29266
subst 29264 3007 15480 29265 29267
* 25771 1
* 142 6053
= 29269 29270
spec 4108 542 4109
spec 29271 142 29272
subst 29261 29262 29255 29268 29273
= 29256 4065
spec 21296 127 21297
refl 29249
law 29277
subst 29275 7478 12967 29276 29278
subst 29258 29259 29255 29274 29279
subst 29257 29249 29255 29280 29278
* 542 4070
* 549 4074
= 29283 1
* 549 1620
= 29246 29285
spec 21309 127 21310
spec 29286 142 29287
subst 29257 29249 29282 29288 29278
subst 29284 29249 29259 29279 29289
subst 29284 29259 29262 29273 29290
subst 29284 29262 29255 29268 29291
= 29253 6053
refl 29252
law 29294
subst 29293 751 4070 4130 29295
subst 29254 29282 29255 29292 29296
subst 29254 29255 29249 29281 29297
= 4639 6053
imp 26617 89
all 29300
imp 29301 89
imp 3523 29302
imp 29303 89
imp 2676 29304
imp 29305 89
= 2719 549
imp 29307 89
all 29308
imp 29309 89
imp 4626 89
all 29311
imp 29312 89
imp 4326 29313
imp 29314 89
imp 4344 29315
imp 29316 89
imp 29317 25924
imp 29310 29318
imp 7262 206
= 4650 17
imp 29321 89
imp 4648 29322
imp 29323 89
imp 29324 89
all 29325
imp 29326 89
imp 7267 29327
imp 29328 89
imp 29320 29329
imp 29330 89
imp 29331 2759
imp 9440 29332
all 29333
spec 843 142 3836
spec 29334 394 29335
spec 29319 127 29336
mp 25927 29337 3836
mp 29306 29338 3836
subst 25301 751 394 29339 25303
refl 2993
law 29341
subst 29299 394 751 29340 29342
subst 29251 29252 29249 29298 29343
= 4296 4639
imp 29345 89
imp 3933 29346
imp 29347 89
imp 29348 89
all 29349
imp 29350 89
imp 3523 29351
imp 29352 89
imp 4295 29353
imp 29354 89
= 1588 4639
imp 29356 89
all 29357
imp 29358 89
* 720 549
= 2719 29360
imp 29361 89
all 29362
imp 29363 89
= 4345 29360
imp 29365 89
imp 4330 29366
imp 29367 89
imp 29368 89
all 29369
imp 29370 89
imp 4326 29371
imp 29372 89
imp 4344 29373
imp 29374 89
imp 29375 29356
imp 29364 29376
spec 29334 2993 29335
spec 29377 17 29378
= 2719 4639
imp 29380 89
all 29381
imp 29382 89
imp 9355 2762
imp 29310 29384
imp 944 9355
imp 9440 29386
all 29387
spec 1158 142 3836
spec 29388 394 29389
spec 29385 2993 29390
mp 25927 29391 3836
= 18190 2993
spec 29381 542 3836
= 1 4639
spec 21296 394 21297
subst 29395 2993 18190 29396 29342
mp 29393 29394 29397
intro 29398
mp 29383 29392 29399
mp 29359 29379 29400
mp 29355 29401 3836
subst 29250 2993 29249 29344 29402
= 1 2326
refl 161
law 29405
subst 29404 161 945 4068 29406
subst 29248 161 29249 29403 29407
subst 29247 142 208 3836 29408
mp 29239 29245 29409
mp 29238 3836 29410
intro 29411
gen 29412
mp 4039 4041 29413
intro 29414
dne 29415
mp 3031 3836 29416
= 3007 208
imp 29418 89
all 29419
imp 3005 89
spec 213 2326 3836
= 0 2326
spec 4509 2326 4510
= 246 4649
imp 29425 89
all 29426
imp 29427 89
imp 259 29428
imp 7267 29429
spec 266 394 3836
spec 29430 127 29431
= 0 394
imp 29433 89
= 2 542
imp 29435 89
all 29436
imp 29437 89
spec 4431 394 4432
spec 112 394 3836
mp 29438 29439 29440
spec 4509 394 4510
spec 10226 394 10227
mp 3400 29443 10229
mp 2717 3836 3836
intro 29445
intro 29446
mp 2974 3836 29447
intro 29448
dne 29449
mp 2717 29444 29450
mp 4326 29442 29451
subst 2969 394 0 3836 9893
mp 29433 29452 29453
intro 29454
subst 206 0 394 3836 4437
mp 4321 29455 29456
intro 29457
mp 29434 29441 29458
mp 4326 29432 29459
mp 389 29460 4441
mp 3011 29424 29461
= 1 3007
refl 2326
law 29464
subst 29463 2326 0 3836 29465
mp 29423 29462 29466
intro 29467
mp 29421 29422 29468
= 236 3898
= 235 8870
imp 29471 7142
spec 3901 127 3902
spec 29472 1 29473
= 70 1620
* 17 3012
= 29476 1
* 3012 17
= 29478 1
= 1 29263
subst 29480 29262 29255 29268 29267
subst 29254 29255 29262 29481 29297
subst 29251 29252 29262 29482 29343
= 3007 0
imp 29484 781
= 246 3012
imp 29486 89
all 29487
imp 29488 89
* 720 542
= 7 29490
imp 29491 89
all 29492
imp 29493 89
+ 29478 1
= 29495 4639
imp 29496 89
imp 29494 29497
imp 29498 89
imp 29499 89
all 29500
imp 29501 89
imp 29489 29502
imp 29503 89
imp 29485 29504
imp 29505 89
* 3012 1
= 29507 4639
imp 29508 89
all 29509
imp 29510 89
* 29490 1
= 29512 29360
imp 29513 89
all 29514
imp 29515 89
= 3012 0
imp 29517 206
= 246 29490
imp 29519 89
all 29520
imp 29521 89
* 896 549
= 7 29523
imp 29524 89
all 29525
imp 29526 89
* 29490 5
+ 29528 1
= 29529 29360
imp 29530 89
imp 29527 29531
imp 29532 89
imp 29533 89
all 29534
imp 29535 89
imp 29522 29536
imp 29537 89
imp 29518 29538
imp 29539 89
imp 29540 29508
imp 29516 29541
* 29523 1
= 29543 17
imp 29544 89
all 29545
imp 29546 89
= 29490 0
imp 29548 206
= 246 29523
imp 29550 89
all 29551
imp 29552 89
* 903 720
= 7 29554
imp 29555 89
all 29556
imp 29557 89
* 29523 5
+ 29559 1
= 29560 17
imp 29561 89
imp 29558 29562
imp 29563 89
imp 29564 89
all 29565
imp 29566 89
imp 29553 29567
imp 29568 89
imp 29549 29569
imp 29570 89
= 29512 5
imp 29571 29572
imp 29547 29573
all 29574
spec 843 3007 3836
spec 29575 2993 29576
spec 29542 5 29577
= 29512 4676
imp 29579 89
all 29580
imp 29581 89
imp 2762 29582
* 896 17
* 29584 1
= 29585 7695
imp 29586 89
all 29587
imp 29588 89
imp 944 29589
all 29590
spec 1758 542 3836
spec 29591 142 29592
spec 29583 394 29593
mp 25927 29594 3836
mp 29511 29578 29595
mp 29506 29596 3836
subst 29479 2993 29262 29483 29597
* 5 15480
= 1 29478
* 15480 5
* 15507 17
= 29602 1
* 394 6153
= 29604 1
* 4077 542
spec 25314 542 25315
* 3030 549
= 29608 14024
refl 14114
law 29610
subst 29609 761 4077 4118 29611
= 1 29608
spec 25324 542 25325
subst 29613 14114 14117 29614 29611
subst 29605 14114 29606 29612 29615
subst 29605 29606 29599 29607 29616
* 142 3549
* 394 27208
= 29619 1588
refl 29618
law 29621
subst 29620 3549 2126 27211 29622
* 15507 1
* 394 6053
= 29624 29625
spec 18799 542 18800
spec 29626 5 29627
subst 29603 29618 14117 29623 29628
subst 29603 14117 29599 29617 29629
= 29478 2552
refl 3017
law 29632
subst 29631 3007 15480 29265 29633
subst 29479 29601 29599 29630 29634
subst 29600 3017 29599 29635 29633
= 29476 70
* 5 3007
refl 29638
law 29639
subst 29637 3007 15480 29265 29640
subst 29477 29599 3017 29636 29641
subst 29477 3017 29262 29598 29642
subst 29475 3007 208 3836 29643
mp 29470 29474 29644
mp 3518 3836 29645
intro 29646
gen 29647
mp 29420 29469 29648
intro 29649
dne 29650
mp 1399 29417 29651
intro 29652
intro 29653
intro 29654
intro 29655
intro 29656
intro 29657
intro 29658
gen 29659
gen 29660
gen 29661
gen 29662
gen 29663
gen 29664
mp 3046 29237 29665
intro 29666
mp 267 29667 22586
intro 29668
intro 3874
mp 2956 3836 29670
spec 2784 1 3836
mp 295 29672 3836
intro 29673
intro 29674
mp 2957 29671 29675
intro 29676
intro 29677
gen 29678
gen 29679
gen 29680
mp 2964 29669 29681
intro 29682
mp 844 29683 4505
intro 29684
mp 817 29685 4791
intro 29686
imp 3058 9946
spec 2933 17 3836
spec 29688 1 29689
imp 3123 2648
imp 2648 3123
imp 29692 89
imp 29691 29693
imp 29207 89
imp 3053 29695
spec 2942 17 3836
spec 29696 1 29697
mp 1867 29698 3836
mp 29692 3836 3836
intro 29700
intro 29701
mp 29694 29699 29702
intro 29703
dne 29704
mp 2648 29705 3836
mp 3123 29690 29706
mp 1848 25561 29707
mp 25560 29708 25565
intro 29709
dne 29710
mp 1799 29711 25569
mp 298 3836 29712
intro 29713
dne 29714
intro 29715
mp 2950 3836 29716
intro 29717
= 17 1620
imp 29719 2787
imp 29720 89
imp 29721 89
all 29722
imp 29723 89
spec 29722 1 3836
mp 2944 3836 25963
= 4202 751
imp 29727 89
all 29728
imp 29729 89
spec 4012 17 25960
mp 2560 29731 25278
subst 25438 5 268 25963 3836
mp 29730 29732 29733
mp 446 29726 29734
intro 29735
mp 2946 29725 29736
intro 29737
mp 29724 3836 29738
intro 29739
gen 29740
mp 1153 3836 29741
intro 29742
dne 29743
intro 29744
mp 2950 3836 29745
intro 29746
mp 2648 29718 29747
intro 29748
dne 29749
intro 29750
intro 29751
gen 29752
gen 29753
gen 29754
mp 2955 29687 29755
intro 29756
mp 2943 29757 25428
intro 29758
mp 2934 29759 25554
intro 29760
mp 1845 29761 25705
intro 29762
mp 280 29763 25738
intro 29764
mp 1829 29765 25756
intro 29766
mp 1810 29767 25760
intro 29768
mp 1807 29769 26024
intro 29770
mp 1765 29771 4159
intro 29772
mp 1759 29773 4268
intro 29774
mp 1159 29775 29031
intro 29776
mp 1750 29777 26050
intro 29778
mp 1748 29779 26281
intro 29780
mp 1741 29781 26403
intro 29782
mp 1712 29783 26551
intro 29784
mp 1700 29785 26605
intro 29786
mp 1694 29787 26666
intro 29788
mp 779 29789 5075
intro 29790
mp 612 29791 5420
intro 29792
mp 590 29793 5440
intro 29794
mp 1687 29795 26746
intro 29796
mp 827 29797 4554
intro 29798
mp 1677 29799 26975
intro 29800
mp 1654 29801 27027
intro 29802
mp 1651 29803 27297
intro 29804
mp 1641 29805 27327
intro 29806
mp 1618 29807 27767
intro 29808
mp 1585 29809 27840
intro 29810
mp 1573 29811 27870
intro 29812
mp 1568 29813 28184
intro 29814
mp 1559 29815 28234
intro 29816
mp 283 29817 28971
intro 29818
mp 1537 29819 28298
intro 29820
mp 1519 29821 28318
intro 29822
mp 1500 29823 28410
intro 29824
mp 331 29825 28608
intro 29826
mp 251 29827 28611
intro 29828
mp 368 29829 5451
intro 29830
mp 1491 29831 28625
intro 29832
mp 1481 29833 28632
intro 29834
mp 2125 3836 3836
mp 2782 3836 3836
mp 2843 3836 3836
mp 2892 29838 3836
intro 29839
mp 2895 29837 29840
intro 29841
mp 2898 29836 29842
intro 29843
mp 2901 8837 29844
intro 29845
mp 2904 8836 29846
intro 29847
mp 2907 8835 29848
intro 29849
mp 2910 8834 29850
intro 29851
mp 2913 8833 29852
intro 29853
mp 2916 8832 29854
intro 29855
mp 2919 8831 29856
intro 29857
mp 2922 8830 29858
intro 29859
mp 2925 8829 29860
intro 29861
mp 2928 8828 29862
intro 29863
mp 2931 29835 29864
intro 29865
imp 11663 123
imp 9117 29867
imp 7147 29868
all 29869
all 29870
all 29871
imp 3933 29872
all 29873
= 695 16319
imp 29875 89
all 29876
imp 29877 89
+ 16324 127
= 720 29879
imp 29880 89
all 29881
imp 29882 89
imp 29883 89
imp 29878 29884
imp 29885 89
imp 8941 136
imp 29886 29887
imp 24740 29888
= 184 20062
imp 29890 89
all 29891
imp 29892 89
* 1 20062
+ 29894 17
= 896 29895
imp 29896 89
all 29897
imp 29898 89
imp 29899 89
imp 29893 29900
imp 29901 89
= 7 11422
imp 29903 89
all 29904
imp 29905 89
+ 11427 5
= 896 29907
imp 29908 89
all 29909
imp 29910 89
imp 29911 89
imp 29906 29912
imp 29913 89
imp 29914 123
imp 29902 29915
imp 24750 29916
all 29917
imp 10792 123
imp 912 29919
imp 895 29920
all 29921
all 29922
spec 29873 17 3836
mp 750 29924 3836
spec 29923 127 29925
spec 29918 5 29926
spec 29889 1 29927
mp 1294 29928 3836
mp 2858 29929 3836
mp 1068 29930 3836
intro 29931
+ 15967 1
= 29933 542
imp 29934 89
all 29935
imp 29936 89
= 695 591
imp 29938 89
all 29939
imp 29940 89
= 7 9497
imp 29942 89
all 29943
imp 29944 89
+ 9502 5
= 949 29946
imp 29947 89
all 29948
imp 29949 89
imp 29950 89
imp 29945 29951
imp 29952 89
imp 29953 123
imp 9117 29954
imp 29941 29955
all 29956
all 29957
all 29958
imp 29937 29959
imp 29873 29960
all 29961
imp 9099 123
imp 912 29963
imp 10710 29964
all 29965
all 29966
all 29967
imp 3523 29968
ind 29873
= 592 0
imp 29971 89
all 29972
imp 29973 89
imp 112 4809
imp 29974 29975
spec 23915 0 23916
spec 29976 17 29977
mp 10710 29978 3836
mp 4567 29979 4569
mp 24296 24297 29980
intro 29981
dne 29982
intro 29983
intro 29984
intro 29985
gen 29986
gen 29987
gen 29988
intro 29989
mp 29969 29970 29990
imp 9351 89
all 29992
imp 11161 89
all 29994
imp 29995 89
= 9590 348
imp 29997 89
all 29998
imp 29999 89
imp 30000 89
imp 337 30001
imp 30002 89
imp 30003 89
all 30004
imp 30005 89
all 30006
spec 365 903 3836
spec 30007 896 30008
spec 29996 127 30009
= 127 142
imp 30011 89
spec 8278 5 22485
* 591 949
s 30014
= 695 30015
imp 30016 89
all 30017
imp 30018 89
* 1 30015
+ 30020 127
= 956 30021
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
imp 30019 30026
imp 30027 89
* 593 956
s 30029
= 592 30030
imp 30031 89
all 30032
imp 30033 89
* 1 30030
+ 30035 142
= 9559 30036
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
imp 30034 30041
imp 30042 89
= 7 9694
imp 30044 89
all 30045
imp 30046 89
+ 9699 5
= 9559 30048
imp 30049 89
all 30050
imp 30051 89
imp 30052 89
imp 30047 30053
imp 30054 89
imp 30055 665
imp 30043 30056
imp 7459 30057
* 2078 9559
s 30059
= 184 30060
imp 30061 89
all 30062
imp 30063 89
* 1 30060
+ 30065 17
= 9590 30066
imp 30067 89
all 30068
imp 30069 89
imp 30070 89
imp 30064 30071
imp 30072 89
= 7 11793
imp 30074 89
all 30075
imp 30076 89
+ 11798 5
= 9590 30078
imp 30079 89
all 30080
imp 30081 89
imp 30082 89
imp 30077 30083
imp 30084 89
imp 30085 123
imp 30073 30086
imp 7477 30087
all 30088
= 7 12009
imp 30090 89
all 30091
imp 30092 89
+ 12014 5
= 9616 30094
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 30093 30099
imp 30100 89
imp 30101 123
imp 10900 30102
imp 4638 30103
all 30104
all 30105
= 4892 903
imp 30107 89
all 30108
imp 30109 89
imp 23835 23835
imp 5339 30111
= 4957 17
imp 30113 89
all 30114
imp 30115 89
imp 123 11183
imp 30116 30117
all 30118
spec 140 591 3836
spec 30119 591 30120
spec 30112 896 30121
mp 5335 30122 5378
+ 948 1
= 30124 903
imp 30125 89
all 30126
imp 30127 89
= 4892 948
imp 30129 89
all 30130
imp 30131 89
= 4944 9552
imp 30133 89
all 30134
imp 30135 89
+ 9552 1
= 30137 5
imp 30138 89
all 30139
imp 30140 89
imp 30141 23835
imp 30136 30142
spec 30119 2089 30120
spec 30143 896 30144
spec 117 591 3836
mp 30132 30145 30146
mp 30128 30147 3836
mp 30110 30123 30148
mp 30110 3836 30149
spec 30106 127 30150
spec 30089 17 30151
spec 30058 1 30152
spec 11218 142 11219
spec 11229 142 11230
mp 597 30155 3836
mp 24126 30154 30156
mp 30012 30157 3836
mp 7450 30153 30158
mp 30028 30159 3836
mp 9351 30160 3836
mp 136 30013 30161
= 184 951
imp 30163 89
all 30164
imp 30165 89
+ 957 17
= 956 30167
imp 30168 89
all 30169
imp 30170 89
imp 30171 89
imp 30166 30172
imp 30173 89
= 30137 949
imp 30175 89
all 30176
imp 30177 89
imp 9580 123
imp 9707 30179
imp 30178 30180
+ 10825 1
= 30182 956
imp 30183 89
all 30184
imp 30185 89
= 7 11671
imp 30187 89
all 30188
imp 30189 89
+ 11676 5
= 9590 30191
imp 30192 89
all 30193
imp 30194 89
imp 30195 89
imp 30190 30196
imp 30197 89
imp 30198 123
imp 11806 30199
imp 30186 30200
all 30201
= 1273 9559
imp 30203 89
all 30204
imp 30205 89
= 7 11080
imp 30207 89
all 30208
imp 30209 89
+ 11085 5
= 9616 30211
imp 30212 89
all 30213
imp 30214 89
imp 30215 89
imp 30210 30216
imp 30217 89
imp 30218 123
imp 10900 30219
imp 30206 30220
all 30221
all 30222
spec 30223 142 3836
spec 30202 1 30224
spec 30181 5 30225
mp 30128 30226 3836
mp 9351 30227 3836
mp 30174 30228 3836
mp 219 30162 30229
mp 132 3836 30230
intro 30231
= 592 9694
imp 30233 89
all 30234
imp 30235 89
+ 9699 142
= 9559 30237
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
imp 30236 30242
imp 30243 89
imp 30055 4628
imp 30244 30245
imp 30085 119
imp 11806 30247
all 30248
spec 10916 142 10938
spec 30249 17 30250
spec 30246 1 30251
* 6 956
s 30253
= 592 30254
imp 30255 89
all 30256
imp 30257 89
* 1 30254
+ 30259 142
= 9559 30260
imp 30261 89
all 30262
imp 30263 89
imp 30264 89
imp 30258 30265
imp 30266 89
subst 30267 127 142 3836 3836
mp 9656 30252 30268
mp 9351 30269 3836
subst 1501 17 1 30270 3917
subst 294 1 17 30271 30229
mp 132 3836 30272
intro 30273
mp 30012 30232 30274
intro 30275
dne 30276
mp 132 3836 30277
intro 30278
gen 30279
mp 29993 30010 30280
intro 30281
dne 30282
intro 30283
intro 30284
intro 30285
gen 30286
gen 30287
gen 30288
intro 30289
intro 30290
gen 30291
mp 29962 29991 30292
mp 29874 29932 30293
intro 30294
intro 30295
intro 30296
intro 30297
intro 30298
gen 30299
gen 30300
gen 30301
gen 30302
gen 30303
gen 30304
gen 30305
mp 2892 29866 30306
intro 30307
imp 1777 89
imp 786 30309
imp 1120 30310
all 30311
imp 30312 89
imp 1769 30313
imp 30314 89
imp 30315 89
imp 1861 30316
imp 30317 89
imp 398 136
imp 1120 30319
imp 30318 30320
imp 2968 89
imp 453 30322
imp 1120 30323
all 30324
imp 30325 89
imp 26937 30326
imp 30327 89
imp 30328 89
imp 1221 30329
imp 30330 89
imp 1777 123
imp 1120 30332
imp 30331 30333
all 30334
spec 2801 127 3836
spec 30335 5 30336
spec 30321 1 30337
mp 2816 30338 3836
mp 1120 30339 3836
imp 2602 944
imp 2806 30341
spec 1157 17 10049
spec 30342 127 30343
mp 446 30344 3836
spec 1771 5 3836
= 800 394
imp 30347 89
imp 786 30348
imp 30349 89
imp 30350 89
all 30351
imp 30352 89
imp 523 30353
imp 30354 89
imp 799 30355
imp 30356 89
imp 30357 2803
imp 1769 30358
spec 3869 127 3870
spec 30359 17 30360
mp 2806 30361 3836
mp 2836 30362 3836
subst 3908 1069 127 30363 3958
mp 3146 30346 30364
intro 30365
mp 1773 30345 30366
mp 527 30340 30367
intro 30368
mp 2819 3836 3836
intro 30370
intro 30371
mp 2821 3836 30372
intro 30373
dne 30374
mp 2819 30369 30375
intro 30376
mp 2821 3836 26842
intro 30378
dne 30379
mp 446 30377 30380
intro 30381
mp 2822 3836 3836
intro 30383
intro 30384
mp 2824 3836 30385
intro 30386
dne 30387
mp 2822 30382 30388
intro 30389
mp 2824 3836 10088
intro 30391
dne 30392
mp 1120 30390 30393
intro 30394
mp 2825 30395 3836
intro 30396
mp 2810 3836 3836
intro 30398
intro 30399
mp 2812 3836 30400
intro 30401
dne 30402
mp 2810 30397 30403
intro 30404
mp 2806 3836 3836
intro 30406
intro 30407
mp 2812 3836 30408
intro 30409
dne 30410
mp 2806 30405 30411
intro 30412
mp 2813 3836 3836
intro 30414
intro 30415
mp 2815 3836 30416
intro 30417
dne 30418
mp 2813 30413 30419
intro 30420
mp 2815 3836 23303
intro 30422
dne 30423
mp 1221 30421 30424
intro 30425
mp 2816 30426 3836
intro 30427
intro 30428
intro 30429
gen 30430
gen 30431
gen 30432
gen 30433
mp 2843 30308 30434
intro 30435
intro 28844
mp 1349 24292 30437
intro 30438
mp 2790 3836 3836
intro 30440
intro 30441
mp 2792 3836 30442
intro 30443
dne 30444
mp 2790 30439 30445
intro 30446
mp 2786 3836 3836
intro 30448
intro 30449
mp 2792 3836 30450
intro 30451
dne 30452
mp 2786 30447 30453
intro 30454
mp 2793 3836 3836
intro 30456
intro 30457
mp 2795 3836 30458
intro 30459
dne 30460
mp 2793 30455 30461
intro 30462
mp 2795 3836 23303
intro 30464
dne 30465
mp 1221 30463 30466
intro 30467
mp 2796 30468 3836
intro 30469
intro 30470
intro 30471
gen 30472
gen 30473
gen 30474
mp 2802 30436 30475
intro 30476
imp 2673 89
imp 16471 3909
imp 8341 30479
spec 229 127 3836
spec 30480 5 30481
imp 2706 1777
all 30483
imp 30484 2503
imp 2503 30484
imp 30486 89
imp 30485 30487
imp 2751 2752
all 30489
imp 2368 13174
all 30491
all 30492
imp 30493 2540
imp 30494 89
imp 30495 89
imp 1966 30496
imp 30497 89
imp 30498 89
all 30499
imp 30500 89
imp 30501 89
all 30502
imp 30503 89
= 64 542
imp 30504 30505
all 30506
imp 9355 89
imp 13303 2968
all 30509
imp 30510 4852
imp 4852 30510
imp 30512 89
imp 30511 30513
imp 30514 89
imp 30508 30515
imp 30507 30516
imp 25955 30517
imp 9421 30518
imp 7262 89
imp 2199 13326
all 30521
all 30522
imp 30523 2234
imp 30524 89
imp 30525 89
imp 1966 30526
imp 30527 89
imp 30528 89
all 30529
imp 30530 89
imp 30531 89
all 30532
imp 30533 89
= 64 549
imp 30534 30535
all 30536
imp 9476 89
imp 13380 9425
all 30539
imp 30540 9396
imp 9396 30540
imp 30542 89
imp 30541 30543
imp 30544 89
imp 30538 30545
imp 30537 30546
imp 30520 30547
imp 9452 30548
all 30549
= 846 896
imp 30551 89
all 30552
imp 30553 89
imp 13424 2455
all 30555
= 7697 5
imp 30557 89
all 30558
imp 30559 89
imp 30560 89
= 184 956
imp 30562 89
all 30563
imp 30564 89
imp 30565 13399
all 30566
all 30567
* 15612 5
s 30569
= 695 30570
imp 30571 89
all 30572
imp 30573 89
* 1 30570
+ 30575 127
= 17 30576
imp 30577 89
all 30578
imp 30579 89
imp 30580 89
imp 30574 30581
imp 30582 89
imp 30583 89
imp 30568 30584
imp 30585 89
imp 30586 89
imp 1966 30587
imp 30588 89
imp 30589 89
all 30590
imp 30591 89
imp 30592 89
all 30593
imp 30594 89
imp 30595 527
all 30596
imp 30597 16534
imp 16534 30597
imp 30599 89
imp 30598 30600
imp 30601 89
imp 30561 30602
imp 30556 30603
imp 1760 30604
imp 30554 30605
all 30606
all 30607
= 846 903
imp 30609 89
all 30610
imp 30611 89
imp 2199 13680
all 30613
all 30614
imp 30615 2234
imp 30616 89
imp 30617 89
imp 1966 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
imp 30623 89
all 30624
imp 30625 89
imp 30626 2455
all 30627
* 903 1
= 30629 5
imp 30630 89
all 30631
imp 30632 89
imp 30633 89
imp 2466 13680
all 30635
all 30636
imp 30637 2486
imp 30638 89
imp 30639 89
imp 1966 30640
imp 30641 89
imp 30642 89
all 30643
imp 30644 89
imp 30645 89
all 30646
imp 30647 89
imp 30648 527
all 30649
imp 30650 2503
imp 2503 30650
imp 30652 89
imp 30651 30653
imp 30654 89
imp 30634 30655
imp 30628 30656
imp 1760 30657
imp 30612 30658
all 30659
all 30660
all 30661
spec 2516 394 3836
spec 30662 127 30663
spec 30608 142 30664
spec 30550 5 30665
spec 30519 1 30666
imp 11187 89
imp 30668 4330
spec 589 394 3836
spec 30669 51 30670
mp 30478 30671 3836
mp 2717 30667 30672
mp 2718 30673 3836
= 11175 51
imp 30675 89
all 30676
imp 30677 89
imp 30678 780
imp 4321 780
imp 30505 89
imp 30504 30681
imp 30682 89
imp 30683 89
all 30684
imp 30685 89
imp 25955 30508
imp 9421 30687
imp 30688 89
imp 30686 30689
imp 30690 89
imp 30691 89
imp 30680 30692
imp 30693 89
imp 30694 89
imp 30679 30695
imp 30696 89
imp 30697 30507
= 11190 51
imp 30699 89
all 30700
imp 30701 89
imp 30702 781
imp 7262 781
imp 30535 89
imp 30534 30705
imp 30706 89
imp 30707 89
all 30708
imp 30709 89
imp 30520 30538
imp 9452 30711
imp 30712 89
imp 30710 30713
imp 30714 89
imp 30715 89
imp 30704 30716
imp 30717 89
imp 30718 89
imp 30703 30719
imp 30720 89
imp 30721 30537
all 30722
= 12087 51
imp 30724 89
all 30725
imp 30726 89
imp 30727 781
imp 13424 2589
imp 30729 89
imp 30730 89
all 30731
imp 30732 89
imp 1760 30561
imp 30554 30734
imp 30735 89
imp 30733 30736
imp 30737 89
imp 30738 89
imp 782 30739
imp 30740 89
imp 30741 89
imp 30728 30742
imp 30743 89
imp 30744 30556
all 30745
all 30746
spec 2619 394 3836
spec 30747 142 30748
spec 30723 5 30749
spec 30698 1 30750
mp 2774 30751 3836
mp 30490 30674 30752
imp 30697 30688
imp 30721 30712
all 30755
imp 30744 30735
all 30757
all 30758
spec 2624 394 3836
spec 30759 142 30760
spec 30756 5 30761
spec 30754 1 30762
mp 2774 30763 3836
mp 2717 30764 30672
mp 2718 30765 3836
mp 2763 30753 30766
mp 30485 3836 3836
intro 30768
intro 30769
mp 30488 30767 30770
intro 30771
dne 30772
imp 30678 2675
imp 4321 2675
imp 13303 30681
imp 30776 89
imp 30777 89
all 30778
imp 30779 89
imp 30780 30689
imp 30781 89
imp 30782 89
imp 30775 30783
imp 30784 89
imp 30785 89
imp 30774 30786
imp 30787 89
imp 30788 30510
imp 30534 9425
all 30790
imp 30721 30791
all 30792
imp 13424 527
all 30794
imp 30744 30795
all 30796
all 30797
spec 2631 394 3836
spec 30798 142 30799
spec 30793 127 30800
spec 30789 17 30801
mp 2735 30802 3836
mp 30484 30773 30803
mp 2503 30482 30804
imp 2751 1777
all 30806
imp 30807 17852
imp 17852 30807
imp 30809 89
imp 30808 30810
imp 2706 2707
all 30812
imp 13303 30505
all 30814
imp 30504 2968
all 30816
imp 30817 4848
imp 4848 30817
imp 30819 89
imp 30818 30820
imp 30821 89
imp 30508 30822
imp 30815 30823
imp 25955 30824
imp 9421 30825
imp 2466 13326
all 30827
all 30828
imp 30829 2486
imp 30830 89
imp 30831 89
imp 1966 30832
imp 30833 89
imp 30834 89
all 30835
imp 30836 89
imp 30837 89
all 30838
imp 30839 89
imp 30840 9425
all 30841
imp 30842 2503
imp 2503 30842
imp 30844 89
imp 30843 30845
imp 30846 89
imp 30538 30847
imp 30537 30848
imp 30520 30849
imp 9452 30850
all 30851
imp 13247 13399
all 30853
all 30854
imp 30855 13292
imp 30856 89
imp 30857 89
imp 1966 30858
imp 30859 89
imp 30860 89
all 30861
imp 30862 89
imp 30863 89
all 30864
imp 30865 89
imp 30866 527
all 30867
imp 30868 16721
imp 16721 30868
imp 30870 89
imp 30869 30871
imp 30872 89
imp 30561 30873
imp 30556 30874
imp 1760 30875
imp 30554 30876
all 30877
all 30878
spec 30662 5 30663
spec 30879 142 30880
spec 30852 127 30881
spec 30826 17 30882
mp 2717 30883 30672
mp 2718 30884 3836
imp 30788 30815
spec 30723 127 30749
spec 30886 17 30887
mp 2735 30888 3836
mp 30813 30885 30889
imp 30788 30688
spec 30756 127 30761
spec 30891 17 30892
mp 2735 30893 3836
mp 2717 30894 30672
mp 2718 30895 3836
mp 2724 30890 30896
mp 30808 3836 3836
intro 30898
intro 30899
mp 30811 30897 30900
intro 30901
dne 30902
imp 30697 30817
spec 30793 5 30800
spec 30904 1 30905
mp 2774 30906 3836
mp 30807 30903 30907
mp 17852 30805 30908
mp 767 3836 30909
intro 30910
imp 2751 2641
imp 30912 89
imp 30913 89
all 30914
imp 30915 89
imp 2647 2763
imp 2717 30917
imp 30918 89
imp 30916 30919
imp 30920 89
imp 30921 89
imp 2639 30922
imp 30923 89
imp 30924 89
imp 2736 30925
imp 30926 89
imp 2638 780
imp 30504 2641
imp 30929 89
imp 30930 89
all 30931
imp 30932 89
imp 2647 30508
imp 9421 30934
imp 30935 89
imp 30933 30936
imp 30937 89
imp 30938 89
imp 30928 30939
imp 30940 89
imp 30941 89
imp 30679 30942
imp 30943 89
imp 30944 780
imp 30534 2641
imp 30946 89
imp 30947 89
all 30948
imp 30949 89
imp 2647 30538
imp 9452 30951
imp 30952 89
imp 30950 30953
imp 30954 89
imp 30955 89
imp 2639 30956
imp 30957 89
imp 30958 89
imp 30703 30959
imp 30960 89
imp 30961 781
all 30962
spec 2662 394 3836
spec 30963 5 30964
spec 30945 1 30965
imp 206 780
= 2552 5
imp 30968 89
imp 30504 30969
imp 30970 89
imp 30971 89
all 30972
imp 30973 89
imp 207 9441
imp 9421 30975
imp 30976 89
imp 30974 30977
imp 30978 89
imp 30979 89
imp 30967 30980
imp 30981 89
imp 30982 89
imp 30679 30983
imp 30984 89
subst 30985 142 0 3836 3836
mp 30927 30966 30986
subst 1399 5 0 30987 7999
imp 2638 1713
imp 26006 89
imp 2706 30990
imp 30991 89
imp 30992 89
all 30993
imp 30994 89
imp 2647 2724
imp 2717 30996
imp 30997 89
imp 30995 30998
imp 30999 89
imp 31000 89
imp 30989 31001
imp 31002 89
imp 31003 89
imp 2674 31004
imp 31005 89
imp 2638 2675
imp 13303 2641
imp 31008 89
imp 31009 89
all 31010
imp 31011 89
imp 31012 30936
imp 31013 89
imp 31014 89
imp 31007 31015
imp 31016 89
imp 31017 89
imp 30774 31018
imp 31019 89
imp 31020 2675
spec 30963 127 30964
spec 31021 17 31022
imp 206 2675
= 4095 5
imp 31025 89
imp 13303 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
= 6053 142
imp 31032 89
all 31033
imp 31034 89
imp 31035 89
imp 207 31036
imp 9421 31037
imp 31038 89
imp 31031 31039
imp 31040 89
imp 31041 89
imp 31024 31042
imp 31043 89
imp 31044 89
imp 30774 31045
imp 31046 89
subst 31047 142 0 3836 3836
mp 31006 31023 31048
subst 3909 0 5 30988 31049
mp 767 3836 31050
intro 31051
mp 2718 30911 31052
intro 31053
dne 31054
mp 767 3836 31055
intro 31056
imp 30697 30679
imp 30721 30703
all 31059
imp 30744 30728
all 31061
all 31062
spec 2667 394 3836
spec 31063 142 31064
spec 31060 5 31065
spec 31058 1 31066
mp 2774 31067 3836
mp 2673 31068 3836
subst 1399 5 0 31069 7999
imp 30788 30774
spec 31060 127 31065
spec 31071 17 31072
mp 2735 31073 3836
mp 2673 31074 3836
subst 3909 0 5 31070 31075
mp 767 3836 31076
intro 31077
mp 30478 31057 31078
intro 31079
dne 31080
intro 31081
intro 31082
gen 31083
gen 31084
gen 31085
gen 31086
gen 31087
gen 31088
mp 2782 30477 31089
intro 31090
mp 2587 3836 3836
intro 31092
mp 2605 3836 3836
intro 31094
intro 31095
mp 2607 3836 31096
intro 31097
dne 31098
mp 2605 31093 31099
intro 31100
mp 2594 3836 3836
intro 31102
intro 31103
mp 2607 3836 31104
intro 31105
dne 31106
mp 2594 31101 31107
intro 31108
mp 2608 3836 3836
intro 31110
intro 31111
mp 2610 3836 31112
intro 31113
dne 31114
mp 2608 31109 31115
intro 31116
mp 2610 3836 4775
intro 31118
dne 31119
mp 782 31117 31120
intro 31121
mp 2611 3836 3836
intro 31123
intro 31124
mp 2613 3836 31125
intro 31126
dne 31127
mp 2611 31122 31128
intro 31129
mp 2588 3836 3836
intro 31131
intro 31132
mp 2613 3836 31133
intro 31134
dne 31135
mp 2588 31130 31136
intro 31137
mp 2614 31138 3836
intro 31139
intro 31140
gen 31141
gen 31142
gen 31143
gen 31144
mp 2668 31091 31145
intro 31146
mp 2638 3836 4437
intro 31148
mp 2650 3836 3836
intro 31150
intro 31151
mp 2652 3836 31152
intro 31153
dne 31154
mp 2650 31149 31155
intro 31156
mp 2646 3836 3836
intro 31158
intro 31159
mp 2652 3836 31160
intro 31161
dne 31162
mp 2646 31157 31163
intro 31164
mp 2653 3836 3836
intro 31166
intro 31167
mp 2655 3836 31168
intro 31169
dne 31170
mp 2653 31165 31171
intro 31172
mp 2639 3836 3836
intro 31174
intro 31175
mp 2655 3836 31176
intro 31177
dne 31178
mp 2639 31173 31179
intro 31180
mp 2656 3836 3836
intro 31182
intro 31183
mp 2658 3836 31184
intro 31185
dne 31186
mp 2656 31181 31187
intro 31188
mp 2637 3836 3836
intro 31190
intro 31191
mp 2658 3836 31192
intro 31193
dne 31194
mp 2637 31189 31195
intro 31196
mp 2659 31197 3836
intro 31198
gen 31199
gen 31200
gen 31201
mp 2663 31147 31202
intro 31203
spec 525 5 3836
imp 2551 2553
imp 2735 31206
= 2552 542
imp 31208 89
imp 13303 31209
imp 31210 89
imp 31211 89
all 31212
imp 31213 89
imp 25955 9441
imp 9421 31215
imp 31216 89
imp 31214 31217
imp 31218 89
imp 31219 89
imp 30775 31220
imp 31221 89
imp 31222 89
imp 30774 31223
imp 31224 89
imp 2706 2752
imp 31225 31226
all 31227
imp 30702 780
imp 7262 780
imp 2368 13326
all 31231
all 31232
imp 31233 2540
imp 31234 89
imp 31235 89
imp 1966 31236
imp 31237 89
imp 31238 89
all 31239
imp 31240 89
imp 31241 89
all 31242
imp 31243 89
= 2552 549
imp 31245 89
imp 31244 31246
imp 31247 89
imp 31248 89
all 31249
imp 31250 89
imp 30520 9472
imp 9452 31252
imp 31253 89
imp 31251 31254
imp 31255 89
imp 31256 89
imp 31230 31257
imp 31258 89
imp 31259 89
imp 31229 31260
imp 31261 89
imp 13473 30505
imp 31262 31263
all 31264
all 31265
imp 30727 780
imp 2368 13399
all 31268
all 31269
imp 31270 2540
imp 31271 89
imp 31272 89
imp 1966 31273
imp 31274 89
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
imp 31281 2554
imp 31282 89
imp 31283 89
all 31284
imp 31285 89
= 7697 17
imp 31287 89
all 31288
imp 31289 89
imp 31290 89
imp 2560 31291
imp 30554 31292
imp 31293 89
imp 31286 31294
imp 31295 89
imp 31296 89
imp 2524 31297
imp 31298 89
imp 31299 89
imp 31267 31300
imp 31301 89
imp 30534 2455
imp 31302 31303
all 31304
all 31305
all 31306
spec 2582 142 3836
spec 31307 127 31308
spec 31266 17 31309
spec 31228 5 31310
spec 31207 1 31311
mp 2576 31312 3836
mp 2412 31313 3836
mp 2455 31205 31314
intro 31315
intro 31316
gen 31317
intro 31318
gen 31319
gen 31320
gen 31321
gen 31322
mp 2632 31204 31323
intro 31324
mp 1760 25269 3836
intro 31326
mp 2605 31327 31099
intro 31328
mp 2594 31329 31107
intro 31330
mp 2608 31331 31115
intro 31332
mp 782 31333 31120
intro 31334
mp 2611 31335 31128
intro 31336
mp 2588 31337 31136
intro 31338
mp 2614 31339 3836
intro 31340
intro 31341
intro 31342
gen 31343
gen 31344
gen 31345
gen 31346
mp 2625 31325 31347
intro 31348
intro 31314
gen 31350
intro 31351
gen 31352
gen 31353
gen 31354
gen 31355
mp 2620 31349 31356
intro 31357
= 1069 142
imp 2527 2387
imp 31360 89
imp 31361 89
imp 1966 31362
imp 31363 89
imp 31364 89
all 31365
imp 31366 89
imp 31367 89
all 31368
imp 31369 89
imp 2695 14755
imp 31371 89
imp 31372 89
imp 1966 31373
imp 31374 89
imp 31375 89
all 31376
imp 31377 89
imp 31378 89
all 31379
imp 31380 89
imp 2706 119
imp 31381 31382
= 592 13254
imp 31384 89
all 31385
imp 31386 89
+ 13259 142
= 17 31388
imp 31389 89
all 31390
imp 31391 89
imp 31392 89
imp 31387 31393
imp 31394 89
imp 31395 89
imp 13250 31396
imp 31397 89
imp 31398 89
imp 1966 31399
imp 31400 89
imp 31401 89
all 31402
imp 31403 89
imp 31404 89
all 31405
imp 31406 89
imp 13303 119
imp 31407 31408
all 31409
imp 30523 2270
imp 31411 89
imp 31412 89
imp 1966 31413
imp 31414 89
imp 31415 89
all 31416
imp 31417 89
imp 31418 89
all 31419
imp 31420 89
imp 30534 119
imp 31421 31422
all 31423
all 31424
spec 2286 394 3836
spec 31425 127 31426
spec 31410 1 31427
spec 31383 5 31428
mp 2551 31429 3836
mp 31370 31430 3836
subst 2707 1 5 31431 3836
intro 31432
mp 2553 3836 3836
intro 31434
intro 31435
mp 2555 3836 31436
intro 31437
dne 31438
mp 2553 31433 31439
intro 31440
mp 2551 3836 3836
intro 31442
intro 31443
mp 2555 3836 31444
intro 31445
dne 31446
mp 2551 31441 31447
intro 31448
mp 2556 31449 3836
mp 31359 3836 31450
intro 31451
gen 31452
mp 2558 3836 31453
intro 31454
dne 31455
intro 31456
mp 2567 3836 3836
intro 31458
intro 31459
mp 2569 3836 31460
intro 31461
dne 31462
mp 2567 31457 31463
intro 31464
mp 2559 3836 3836
intro 31466
intro 31467
mp 2569 3836 31468
intro 31469
dne 31470
mp 2559 31465 31471
intro 31472
mp 2570 3836 3836
intro 31474
intro 31475
mp 2572 3836 31476
intro 31477
dne 31478
mp 2570 31473 31479
intro 31480
mp 2524 3836 3836
intro 31482
intro 31483
mp 2572 3836 31484
intro 31485
dne 31486
mp 2524 31481 31487
intro 31488
mp 2573 3836 3836
intro 31490
intro 31491
mp 2575 3836 31492
intro 31493
dne 31494
mp 2573 31489 31495
intro 31496
mp 2523 3836 3836
intro 31498
intro 31499
mp 2575 3836 31500
intro 31501
dne 31502
mp 2523 31497 31503
intro 31504
mp 2576 31505 3836
intro 31506
intro 31507
gen 31508
gen 31509
gen 31510
gen 31511
gen 31512
mp 2583 31358 31513
intro 31514
imp 2454 89
all 31516
imp 13158 89
spec 2124 142 3836
spec 31518 5 31519
imp 14724 89
all 31521
spec 13191 142 13192
= 27238 394
imp 31524 89
all 31525
imp 31526 89
= 6053 127
imp 31528 89
all 31529
imp 31530 89
= 27238 929
imp 31532 89
all 31533
imp 31534 89
* 27386 1
= 31536 163
imp 31537 89
all 31538
imp 31539 89
imp 31540 9476
imp 1760 31541
= 4057 761
imp 31543 89
all 31544
imp 31545 89
imp 31546 944
imp 2560 31547
all 31548
spec 1764 5 3836
spec 31549 542 31550
spec 31542 17 31551
subst 26005 1069 142 3836 12112
subst 4861 1069 0 26008 31553
mp 2675 3836 31554
intro 31555
mp 1340 31552 31556
= 31536 5
imp 31558 89
all 31559
imp 31560 89
subst 31561 142 1069 31553 3836
mp 31535 31557 31562
mp 31531 3836 31563
intro 31564
= 27238 5
imp 31566 89
all 31567
imp 31568 89
= 31536 17
imp 31570 89
all 31571
imp 31572 89
imp 944 31561
imp 31573 31574
* 27553 1
= 31576 17
imp 31577 89
all 31578
imp 31579 89
= 31576 5
imp 31581 89
all 31582
imp 31583 89
imp 944 31584
imp 31580 31585
all 31586
spec 1158 2126 3836
spec 31587 1 31588
spec 31575 142 31589
imp 14588 2692
all 31591
all 31592
s 27553
+ 31594 1
= 31595 14593
imp 31596 89
all 31597
imp 31598 89
+ 14598 27553
= 17 31600
imp 31601 89
all 31602
imp 31603 89
imp 31604 89
imp 31599 31605
imp 31606 89
imp 31607 89
imp 31593 31608
imp 31609 89
imp 31610 89
imp 1966 31611
imp 31612 89
imp 31613 89
all 31614
imp 31615 89
imp 31616 89
all 31617
imp 31618 89
imp 14683 13174
all 31620
all 31621
* 394 903
s 31623
+ 31624 1
= 31625 14688
imp 31626 89
all 31627
imp 31628 89
+ 14693 31623
= 17 31630
imp 31631 89
all 31632
imp 31633 89
imp 31634 89
imp 31629 31635
imp 31636 89
imp 31637 89
imp 31622 31638
imp 31639 89
imp 31640 89
imp 1966 31641
imp 31642 89
imp 31643 89
all 31644
imp 31645 89
imp 31646 89
all 31647
imp 31648 89
imp 13609 31561
imp 31649 31650
imp 11129 31651
imp 15616 13326
all 31653
all 31654
= 592 15624
imp 31656 89
all 31657
imp 31658 89
+ 15629 142
= 17 31660
imp 31661 89
all 31662
imp 31663 89
imp 31664 89
imp 31659 31665
imp 31666 89
imp 31667 89
imp 31655 31668
imp 31669 89
imp 31670 89
imp 1966 31671
imp 31672 89
imp 31673 89
all 31674
imp 31675 89
imp 31676 89
all 31677
imp 31678 89
imp 30565 13326
all 31680
all 31681
imp 31682 30584
imp 31683 89
imp 31684 89
imp 1966 31685
imp 31686 89
imp 31687 89
all 31688
imp 31689 89
imp 31690 89
all 31691
imp 31692 89
imp 31693 944
imp 31679 31694
imp 10960 31695
all 31696
imp 15836 13399
all 31698
all 31699
* 11823 5
s 31701
= 592 31702
imp 31703 89
all 31704
imp 31705 89
* 1 31702
+ 31707 142
= 17 31708
imp 31709 89
all 31710
imp 31711 89
imp 31712 89
imp 31706 31713
imp 31714 89
imp 31715 89
imp 31700 31716
imp 31717 89
imp 31718 89
imp 1966 31719
imp 31720 89
imp 31721 89
all 31722
imp 31723 89
imp 31724 89
all 31725
imp 31726 89
imp 13424 944
imp 31727 31728
imp 24761 31729
all 31730
all 31731
imp 2368 13680
all 31733
all 31734
imp 31735 2387
imp 31736 89
imp 31737 89
imp 1966 31738
imp 31739 89
imp 31740 89
all 31741
imp 31742 89
imp 31743 89
all 31744
imp 31745 89
imp 30626 944
imp 31746 31747
imp 147 31748
all 31749
all 31750
all 31751
spec 2419 542 3836
spec 31752 313 31753
spec 31732 394 31754
spec 31697 2126 31755
spec 31652 1 31756
= 2669 142
imp 31758 89
all 31759
imp 31760 89
imp 31761 89
spec 30669 127 30670
mp 31762 31763 3836
mp 11125 31757 31764
imp 2466 13174
all 31766
all 31767
imp 31768 2486
imp 31769 89
imp 31770 89
imp 1966 31771
imp 31772 89
imp 31773 89
all 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
= 14384 14688
imp 31780 89
all 31781
imp 31782 89
+ 14693 14382
= 17 31784
imp 31785 89
all 31786
imp 31787 89
imp 31788 89
imp 31783 31789
imp 31790 89
imp 31791 89
imp 31622 31792
imp 31793 89
imp 31794 89
imp 1966 31795
imp 31796 89
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 31779 31803
imp 2082 13326
all 31805
all 31806
* 127 949
s 31808
+ 31809 1
= 31810 2091
imp 31811 89
all 31812
imp 31813 89
+ 2096 31808
= 17 31815
imp 31816 89
all 31817
imp 31818 89
imp 31819 89
imp 31814 31820
imp 31821 89
imp 31822 89
imp 31807 31823
imp 31824 89
imp 31825 89
imp 1966 31826
imp 31827 89
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
imp 13527 31834
all 31835
spec 2119 542 3836
spec 31836 127 31837
spec 31804 5 31838
mp 12928 31839 3836
mp 31619 31765 31840
mp 14724 31841 3836
mp 31569 31590 31842
imp 13609 1777
spec 31844 1 3836
mp 14724 31845 3836
mp 398 31843 31846
mp 31527 31565 31847
intro 31848
imp 31779 2707
spec 31850 5 3836
mp 12928 31851 3836
mp 31359 31849 31852
mp 89 3836 31853
intro 31854
gen 31855
mp 31522 31523 31856
intro 31857
dne 31858
mp 89 3836 31859
intro 31860
gen 31861
mp 31517 31520 31862
intro 31863
dne 31864
intro 31865
dne 31866
intro 31867
mp 2504 3836 31868
imp 14001 89
all 31870
spec 13191 17 13192
spec 22761 1 22762
spec 1156 142 31873
imp 13571 31396
imp 31875 89
imp 31876 89
imp 1966 31877
imp 31878 89
imp 31879 89
all 31880
imp 31881 89
imp 31882 89
all 31883
imp 31884 89
= 11175 394
imp 31886 89
all 31887
imp 31888 89
= 4892 13331
imp 31890 89
all 31891
imp 31892 89
+ 13336 394
= 17 31894
imp 31895 89
all 31896
imp 31897 89
imp 31898 89
imp 31893 31899
imp 31900 89
imp 31901 89
imp 13598 31902
imp 31903 89
imp 31904 89
imp 1966 31905
imp 31906 89
imp 31907 89
all 31908
imp 31909 89
imp 31910 89
all 31911
imp 31912 89
imp 31779 1154
imp 31913 31914
imp 31889 31915
= 11190 542
imp 31917 89
all 31918
imp 31919 89
= 592 30570
imp 31921 89
all 31922
imp 31923 89
+ 30575 142
= 17 31925
imp 31926 89
all 31927
imp 31928 89
imp 31929 89
imp 31924 31930
imp 31931 89
imp 31932 89
imp 31682 31933
imp 31934 89
imp 31935 89
imp 1966 31936
imp 31937 89
imp 31938 89
all 31939
imp 31940 89
imp 31941 89
all 31942
imp 31943 89
imp 13247 13326
all 31945
all 31946
imp 31947 13292
imp 31948 89
imp 31949 89
imp 1966 31950
imp 31951 89
imp 31952 89
all 31953
imp 31954 89
imp 31955 89
all 31956
imp 31957 89
imp 31958 944
imp 31944 31959
imp 31920 31960
all 31961
= 12087 127
imp 31963 89
all 31964
imp 31965 89
= 184 9559
imp 31967 89
all 31968
imp 31969 89
imp 31970 13399
all 31971
all 31972
* 15832 5
s 31974
= 592 31975
imp 31976 89
all 31977
imp 31978 89
* 1 31975
+ 31980 142
= 17 31981
imp 31982 89
all 31983
imp 31984 89
imp 31985 89
imp 31979 31986
imp 31987 89
imp 31988 89
imp 31973 31989
imp 31990 89
imp 31991 89
imp 1966 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
imp 31997 89
all 31998
imp 31999 89
imp 32000 31728
imp 31966 32001
all 32002
all 32003
spec 31752 394 31753
spec 32004 127 32005
spec 31962 5 32006
spec 31916 1 32007
mp 31761 32008 3836
mp 31885 32009 3836
mp 14001 32010 3836
mp 944 31874 32011
spec 396 17 3836
spec 31850 1 3836
mp 14001 32014 3836
mp 2553 32013 32015
intro 32016
mp 398 32012 32017
mp 25588 3836 32018
intro 32019
gen 32020
mp 31871 31872 32021
intro 32022
dne 32023
intro 32024
gen 32025
intro 32026
mp 2505 31869 32027
intro 32028
intro 32029
intro 32030
intro 32031
intro 32032
gen 32033
gen 32034
gen 32035
gen 32036
gen 32037
mp 2517 31515 32038
intro 32039
mp 2420 32040 13750
intro 32041
mp 2364 32042 14476
intro 32043
mp 2287 32044 14856
intro 32045
mp 2257 32046 15289
intro 32047
mp 2171 32048 15418
intro 32049
mp 2125 32050 15477
intro 32051
mp 2120 32052 16270
intro 32053
mp 2046 32054 16414
intro 32055
mp 2006 32056 22734
intro 32057
mp 1951 32058 8898
intro 32059
mp 1945 32060 9937
intro 32061
mp 1886 32062 25397
intro 32063
mp 1878 32064 10033
intro 32065
mp 1857 32066 25582
intro 32067
mp 1845 32068 25705
intro 32069
mp 1829 32070 25756
intro 32071
mp 1810 32072 25760
intro 32073
mp 1807 32074 26024
intro 32075
mp 1765 32076 4159
intro 32077
mp 1759 32078 4268
intro 32079
mp 1750 32080 26050
intro 32081
mp 1748 32082 26281
intro 32083
mp 1741 32084 26403
intro 32085
mp 1712 32086 26551
intro 32087
mp 1700 32088 26605
intro 32089
mp 1694 32090 26666
intro 32091
mp 1687 32092 26746
intro 32093
mp 1677 32094 26975
intro 32095
mp 1654 32096 27027
intro 32097
mp 1651 32098 27297
intro 32099
mp 1641 32100 27327
intro 32101
mp 1618 32102 27767
intro 32103
mp 1585 32104 27840
intro 32105
mp 1573 32106 27870
intro 32107
mp 1568 32108 28184
intro 32109
mp 1559 32110 28234
intro 32111
mp 1537 32112 28298
intro 32113
mp 1519 32114 28318
intro 32115
mp 1500 32116 28410
intro 32117
mp 1491 32118 28625
intro 32119
mp 1481 32120 28632
intro 32121
mp 1476 32122 23419
intro 32123
mp 1473 32124 23428
intro 32125
mp 1467 32126 23474
intro 32127
mp 1463 32128 10097
intro 32129
mp 1454 32130 10176
intro 32131
mp 1442 32132 10221
intro 32133
mp 1423 32134 10276
intro 32135
mp 1410 32136 23968
intro 32137
mp 1395 32138 24289
intro 32139
mp 1382 32140 24386
intro 32141
mp 1360 32142 25144
intro 32143
mp 1348 32144 29083
intro 32145
mp 1344 32146 25152
intro 32147
mp 1339 32148 29145
intro 32149
mp 1333 32150 25184
intro 32151
mp 1320 32152 24398
intro 32153
mp 1317 32154 24442
intro 32155
mp 1313 32156 24525
intro 32157
mp 1307 32158 24783
intro 32159
mp 1290 32160 24889
intro 32161
mp 1286 32162 24971
intro 32163
mp 1257 32164 24979
intro 32165
mp 1248 32166 25048
intro 32167
mp 1240 32168 25072
intro 32169
mp 1226 32170 24806
intro 32171
mp 1217 32172 24824
intro 32173
mp 1200 32174 10589
intro 32175
mp 1163 32176 28867
intro 32177
mp 1159 32178 29031
intro 32179
mp 1150 32180 10613
intro 32181
mp 1131 32182 10631
intro 32183
mp 1110 32184 11383
intro 32185
mp 1013 32186 12333
intro 32187
mp 844 32188 4505
intro 32189
mp 827 32190 4554
intro 32191
mp 817 32192 4791
intro 32193
mp 779 32194 5075
intro 32195
mp 746 32196 16892
intro 32197
mp 694 32198 17372
intro 32199
mp 661 32200 17500
intro 32201
mp 642 32202 17543
intro 32203
mp 637 32204 17724
intro 32205
mp 612 32206 5420
intro 32207
mp 590 32208 5440
intro 32209
mp 587 32210 17747
intro 32211
mp 582 32212 18121
intro 32213
mp 519 32214 18900
intro 32215
mp 486 32216 19799
intro 32217
mp 473 32218 20153
intro 32219
mp 442 32220 20686
intro 32221
mp 431 32222 21394
intro 32223
mp 385 32224 21455
intro 32225
mp 377 32226 22225
intro 32227
mp 368 32228 5451
intro 32229
mp 366 32230 22291
intro 32231
mp 360 32232 22322
intro 32233
mp 331 32234 28608
intro 32235
mp 312 32236 22538
intro 32237
mp 290 32238 29133
intro 32239
mp 283 32240 28971
intro 32241
mp 280 32242 25738
intro 32243
mp 267 32244 22586
intro 32245
mp 251 32246 28611
intro 32247
= 236 235
= 235 3898
imp 32250 26156
imp 20708 32251
imp 2503 3900
all 32253
spec 241 5 3836
spec 32254 17 32255
spec 32252 1 32256
mp 405 32257 24150
* 127 6
= 1 32259
refl 235
law 32261
subst 32260 235 236 3836 32262
mp 32249 32258 32263
subst 1399 5 17 32264 7999
mp 37 3836 32265
intro 32266
imp 147 8869
imp 16721 8872
all 32269
spec 241 17 3836
spec 32270 5 32271
spec 32268 1 32272
mp 132 32273 3836
mp 237 32274 3836
mp 37 3836 32275
intro 32276
mp 24146 32267 32277
intro 32278
dne 32279
intro 32280
gen 32281
gen 32282
gen 32283
mp 245 32248 32284
intro 32285
= 21913 0
= 142 143
= 1 8584
refl 8028
law 32290
subst 32289 8028 127 8030 32291
subst 32288 0 1 5446 32292
subst 3909 128 17 3836 32293
intro 32294
= 28556 0
= 18940 0
imp 32297 206
spec 233 64 3836
spec 32298 1 32299
+ 1069 5
= 32301 1
= 1 22408
mulS 1 5
law 32304
refl 21913
law 32306
subst 32303 21913 28556 32305 32307
subst 32302 21913 0 3836 32308
mp 32296 32300 32309
mp 206 32295 32310
intro 32311
+ 32259 21913
+ 32259 0
= 32313 32314
+ 1 22408
= 32316 4452
= 22408 0
imp 32317 32318
+ 1 22413
= 32320 13
= 22413 5
imp 32321 32322
all 32323
spec 46 21913 3836
spec 32324 0 32325
spec 32319 32259 32326
* 142 183
+ 32328 22408
= 32329 1
* 128 6
* 6113 183
= 32332 1
* 17 6
* 127 183
= 32335 1
+ 32328 0
= 1 32337
add0 32259
law 32339
refl 32314
law 32341
subst 32338 32314 32259 32340 32342
= 1 32328
refl 32259
law 32345
subst 32344 32259 32334 3836 32346
subst 32336 32259 32314 32343 32347
= 32332 10542
refl 32331
law 32350
subst 32349 128 17 3836 32351
subst 32333 32334 32314 32348 32352
+ 4081 127
+ 64 32354
+ 1 32355
= 1 32332
* 6163 8731
* 8102 10456
= 32359 1
+ 1 64
+ 32361 32354
+ 20975 1
+ 5 18940
= 32363 32364
spec 22 64 18277
spec 32365 32354 32366
* 1 8731
* 127 8731
+ 32368 32369
* 5 10456
* 142 10456
+ 32371 32372
= 32373 1
+ 32361 32369
+ 20975 32372
= 32376 32363
= 32372 1
+ 127 4081
spec 6104 4081 6105
+ 19102 163
+ 25633 161
= 32382 1
+ 127 163
+ 142 161
= 32385 143
refl 32384
law 32387
subst 32386 163 4081 4098 32388
= 32382 21260
spec 53 127 3836
refl 32381
law 32392
subst 32390 19102 127 32391 32393
subst 32383 32384 32379 32389 32394
* 142 246
+ 25633 1620
= 32396 32397
spec 21045 51 21046
spec 32398 5 32399
subst 32378 32381 32379 32395 32400
subst 32378 32379 32354 32380 32401
refl 32375
law 32403
subst 32377 32369 32354 32402 32404
+ 1 32372
= 32373 32406
= 32371 1
+ 52 64
+ 3846 1069
+ 1 1069
= 32410 32411
refl 32409
law 32413
subst 32412 52 1 18386 32414
spec 18393 5 18394
subst 32408 32409 32361 32415 32416
refl 32370
law 32418
subst 32407 32368 32361 32417 32419
subst 32374 32375 32362 32405 32420
* 8102 1
+ 59 1620
= 32422 32423
spec 79 127 18404
spec 32424 8731 32425
subst 32360 32370 32362 32421 32426
subst 32360 32362 32356 32367 32427
* 6163 6
* 8102 183
= 32430 32422
refl 32429
law 32432
subst 32431 6 8731 10538 32433
spec 6104 1 6105
subst 32349 128 6163 32435 32351
subst 32333 32429 32358 32434 32436
subst 32333 32358 32356 32428 32437
subst 32357 32331 32356 32438 32351
+ 32354 32361
+ 945 142
+ 32441 20975
= 32442 1
+ 64 127
+ 1 32444
+ 4081 32445
+ 1069 142
+ 5 32447
+ 945 32448
= 32449 1
+ 4081 32444
+ 1 32451
+ 945 32447
+ 5 32453
= 32454 8
+ 945 18940
+ 1069 20195
= 32456 32457
spec 21152 64 21153
spec 32458 127 32459
refl 32452
law 32461
subst 32455 32451 32355 32460 32462
spec 21152 1 21153
spec 20197 32444 32464
subst 32450 32452 32356 32463 32465
+ 127 32361
+ 4081 32467
+ 142 20975
+ 945 32469
= 32470 20195
= 32469 1
+ 127 64
+ 1 32473
+ 142 1069
+ 5 32475
= 32476 8
spec 6104 64 6105
refl 32474
law 32479
subst 32477 32473 32444 32478 32480
spec 6094 64 18718
subst 32472 32474 32445 32481 32482
refl 32468
law 32484
subst 32471 32467 32445 32483 32485
+ 32441 1
+ 945 143
= 32487 32488
+ 2086 5
+ 32490 1
= 32491 21148
all 32492
spec 23 4081 3836
spec 32493 127 32494
spec 32489 32361 32495
subst 32443 32468 32446 32486 32496
subst 32443 32446 32356 32466 32497
+ 32354 21913
+ 32441 22408
= 32500 32487
= 22408 1
= 22408 59
subst 32503 6 8731 10538 32307
subst 32502 32368 32361 32417 32504
refl 32499
law 32506
subst 32501 21913 32361 32505 32507
= 32329 32316
= 32328 1
= 32328 1620
subst 32511 6 8731 10538 32346
subst 32510 32369 32354 32402 32512
refl 32313
law 32514
subst 32509 32259 32354 32513 32515
subst 32330 32499 32440 32508 32516
subst 32330 32440 32356 32498 32517
subst 32330 32356 32331 32439 32518
subst 32330 32331 32314 32353 32519
mp 32315 32327 32520
mp 32287 32312 32521
mp 4593 3836 32522
intro 32523
gen 32524
mp 131 3836 32525
intro 32526
dne 32527
intro 32528
intro 32529
gen 32530
gen 32531
gen 32532
mp 242 32286 32533
intro 32534
+ 5 208
= 32536 0
= 208 0
imp 32537 32538
imp 232 32539
all 32540
= 4452 0
imp 32542 2638
ind 232
mp 32543 32544 7401
= 9 0
nz 8
law 32547
s 18
= 32549 1
+ 17 6
= 1 32551
addS 5 1
law 32553
refl 32536
law 32555
subst 32552 32536 9 32554 32556
subst 32550 32536 0 3836 32557
mp 32546 32548 32558
intro 32559
dne 32560
intro 32561
intro 32562
gen 32563
mp 32541 32545 32564
gen 32565
mp 234 32535 32566
intro 32567
spec 8133 1 8134
spec 8190 5 32569
spec 15948 1 15949
mp 123 32571 3836
mp 202 32572 3836
mp 201 32570 32573
mp 219 32574 3836
mp 8215 8216 32575
intro 32576
dne 32577
intro 32578
intro 32579
gen 32580
gen 32581
mp 230 32568 32582
intro 32583
mp 207 5443 3836
spec 1292 1 3836
+ 591 5
= 32587 1
= 1 148
refl 150
law 32590
subst 32589 150 17 3836 32591
subst 1501 17 150 32592 3917
= 32587 143
+ 51 6163
+ 127 208
+ 142 6
= 1 32597
= 32597 1
+ 142 8731
= 32600 1
+ 51 6113
= 32602 246
refl 14227
law 32604
subst 32603 128 6163 32435 32605
+ 142 246
+ 51 143
= 32607 32608
spec 18710 51 18711
spec 32609 1 32610
subst 32601 14227 32595 32606 32611
= 32597 143
refl 32596
law 32614
subst 32613 208 246 20756 32615
subst 32599 14226 32595 32612 32616
subst 32598 32596 32595 32617 32615
+ 14224 5
= 32619 1
+ 14224 1
= 32621 32608
spec 10397 127 10398
spec 32622 1 32623
subst 32620 14227 32595 32606 32624
= 32587 13
refl 695
law 32627
subst 32626 313 14180 19262 32628
subst 32588 28668 32595 32625 32629
subst 32588 32595 32596 32618 32630
subst 32594 208 5 21474 32631
subst 32588 150 17 32593 32632
mp 6895 32586 32633
intro 32634
mp 1294 3836 32635
intro 32636
gen 32637
mp 211 32585 32638
intro 32639
dne 32640
mp 6898 3836 32641
intro 32642
= 127 128
subst 32644 0 1 5446 8460
subst 4628 25 5 3836 32645
mp 37 3836 32646
intro 32647
dne 32648
mp 6898 3836 32649
intro 32650
mp 207 32643 32651
intro 32652
dne 32653
mp 6898 3836 32654
intro 32655
gen 32656
mp 122 3836 32657
intro 32658
dne 32659
intro 32660
intro 32661
gen 32662
gen 32663
mp 226 32584 32664
intro 32665
= 8 183
imp 32667 89
all 32668
imp 32669 89
imp 1160 32670
all 32671
imp 221 32672
all 32673
imp 112 89
imp 32675 1479
all 32676
ind 221
mp 112 3836 4527
intro 32679
dne 32680
intro 32681
gen 32682
mp 32677 32678 32683
spec 189 17 10256
spec 24147 1 3836
imp 665 4832
spec 190 17 3836
spec 32687 1 32688
mp 136 32689 3836
subst 4809 208 5 21474 32690
mp 6898 3836 32691
intro 32692
mp 302 32686 32693
mp 294 32685 32694
subst 22395 208 5 21474 32695
mp 26056 3836 32696
intro 32697
gen 32698
mp 211 32585 32699
intro 32700
dne 32701
mp 32670 3836 32702
intro 32703
spec 112 6 3836
subst 22328 0 1 5446 32705
mp 32670 3836 32706
intro 32707
mp 207 32704 32708
intro 32709
dne 32710
intro 32711
gen 32712
intro 32713
gen 32714
mp 32674 32684 32715
mp 222 32666 32716
intro 32717
imp 32538 89
= 6 208
imp 32720 89
all 32721
imp 32722 89
imp 32719 32723
imp 213 32724
all 32725
= 0 208
imp 32727 89
all 32728
imp 32729 89
imp 2647 32730
ind 213
dne 31149
intro 32733
mp 32731 32732 32734
= 208 208
spec 32721 1 3836
refl 208
law 32738
mp 32736 32737 32739
intro 32740
intro 32741
intro 32742
gen 32743
mp 32726 32735 32744
mp 214 32718 32745
intro 32746
mp 201 32570 3836
spec 125 1 3836
spec 124 5 32749
mp 1205 32750 8000
mp 219 32748 32751
mp 8215 8216 32752
intro 32753
intro 32754
gen 32755
gen 32756
mp 205 32747 32757
intro 32758
nz 1
law 32760
= 32536 8549
+ 1 6
= 32763 4452
= 6 0
imp 32764 32765
+ 1 183
= 32767 13
= 183 5
imp 32768 32769
all 32770
spec 46 208 3836
spec 32771 0 32772
spec 32766 5 32773
= 32551 1
subst 20718 5 8549 8555 3836
+ 17 8731
= 32777 1
spec 10363 1 10369
subst 32778 10395 20715 20725 32779
= 32551 25
subst 32781 208 246 20756 32556
subst 32775 19707 20715 32780 32782
subst 32775 20715 7 20733 32783
subst 32775 7 8549 32776 32784
mp 32762 32774 32785
mp 32538 32761 32786
mp 89 3836 32787
intro 32788
gen 32789
mp 194 3836 32790
intro 32791
dne 32792
intro 32793
gen 32794
mp 197 32759 32795
intro 32796
spec 4867 1 3836
+ 313 5
= 32799 208
subst 1399 5 25 8435 7999
= 32799 1
+ 51 42
s 25
s 150
= 1 32805
= 32805 1
+ 42 51
+ 3475 51
= 32809 1
+ 1 10456
spec 19708 17 19710
+ 1 3746
+ 5 3749
= 32814 8
refl 32813
law 32816
subst 32815 3746 10456 14202 32817
= 8217 10365
spec 22 17 18277
spec 32819 51 32820
subst 32810 32813 32811 32818 32821
subst 32810 32811 32803 32812 32822
s 42
= 1 32809
+ 42 0
s 32826
+ 3475 0
s 32828
= 32829 208
add0 42
law 32831
refl 32827
law 32833
subst 32830 32826 42 32832 32834
addS 42 0
law 32836
subst 32810 32827 32824 32835 32837
refl 32808
law 32839
subst 32825 32808 32824 32838 32840
= 32805 208
refl 32804
law 32843
subst 32842 25 42 8141 32844
subst 32807 32824 32808 32841 32845
subst 32807 32808 32803 32823 32846
subst 32806 32804 32803 32847 32844
+ 14180 5
= 32849 1
+ 51 150
= 32851 246
refl 10362
law 32853
subst 32852 25 42 8141 32854
spec 28669 1 28670
subst 32850 10362 32803 32855 32856
= 32799 13
refl 184
law 32859
subst 32858 183 10456 14215 32860
subst 32802 10469 32803 32857 32861
subst 32802 32803 32804 32848 32862
subst 32800 25 5 32801 32863
mp 185 32798 32864
intro 32865
mp 4869 3836 32866
intro 32867
gen 32868
mp 122 3836 32869
intro 32870
dne 32871
intro 32872
gen 32873
gen 32874
mp 191 32797 32875
intro 32876
spec 145 1 3836
+ 128 5
= 32879 18
= 6114 128
= 6113 127
imp 32881 32882
= 8352 8
= 5799 5
imp 32884 32885
all 32886
spec 40 128 3836
spec 32887 17 32888
spec 32883 5 32889
+ 6113 17
= 32891 1
+ 1 3475
+ 148 5
= 1 32894
= 32894 1
+ 3428 5
= 32897 1
+ 5 6163
spec 32 127 18576
+ 17 6113
= 32901 25
refl 10365
law 32903
subst 32902 128 6163 32435 32904
+ 17 143
= 8226 32906
spec 10382 127 10383
spec 32907 1 32908
subst 32898 10365 32899 32905 32909
subst 32898 32899 32893 32900 32910
= 32894 13
refl 174
law 32913
subst 32912 150 3475 27723 32914
subst 32896 8217 32893 32911 32915
subst 32895 174 32893 32916 32914
+ 6163 5
+ 8102 17
= 32919 1
+ 1 150
+ 5 148
= 32922 8
refl 32921
law 32924
subst 32923 150 3475 27723 32925
+ 8102 1
= 32927 6093
spec 22 127 18277
spec 32928 5 32929
subst 32920 32921 32893 32926 32930
= 32891 42
refl 32879
law 32933
subst 32932 128 6163 32435 32934
subst 32892 32918 32893 32931 32935
subst 32892 32893 174 32917 32936
subst 32892 174 18 3836 32937
mp 32880 32890 32938
mp 129 32878 32939
intro 32940
mp 147 3836 32941
intro 32942
gen 32943
mp 177 3836 32944
intro 32945
dne 32946
intro 32947
gen 32948
gen 32949
gen 32950
mp 182 32877 32951
intro 32952
= 4296 161
imp 32954 89
all 32955
imp 32956 89
= 24680 2326
imp 32958 89
all 32959
imp 32960 89
+ 4081 1620
+ 2326 32962
= 32963 161
spec 32959 32962 3836
+ 945 64
+ 3007 32966
= 32967 2246
= 1 8364
refl 505
law 32970
subst 32969 505 142 3836 32971
subst 4992 142 505 32972 4994
* 8364 5
+ 945 32974
+ 3007 32975
* 8364 1
= 32976 32977
= 1 6113
refl 128
law 32980
subst 32979 128 17 3836 32981
subst 1501 17 128 32982 3917
= 32976 1
+ 4081 2086
+ 4065 32985
+ 64 32986
* 505 128
* 8364 6113
= 1 32989
= 32989 1
* 8109 6163
+ 17 542
* 32993 8102
= 32994 1
+ 64 4081
+ 4065 2086
+ 32996 32997
+ 1069 945
+ 2126 15480
+ 32999 33000
= 33001 1
+ 4081 32997
+ 64 33003
+ 945 33000
+ 1069 33005
= 33006 18940
+ 945 6088
+ 2126 20195
= 33008 33009
spec 21152 4065 21153
spec 33010 2086 33011
refl 33004
law 33013
subst 33007 33003 32986 33012 33014
+ 32999 1
= 33016 32457
spec 19049 4081 19050
spec 33017 32997 33018
subst 33002 33004 32987 33015 33019
* 5 6163
* 394 6163
+ 33021 33022
* 17 8102
* 542 8102
+ 33024 33025
= 33026 1
+ 32996 33022
+ 32999 33025
= 33029 33016
= 33025 1
+ 1588 2326
+ 3549 3007
= 33033 1
+ 4065 2326
+ 2126 3007
= 33036 6088
spec 6125 127 6126
refl 33035
law 33039
subst 33037 2326 2086 33038 33040
+ 1 3007
= 33033 33042
refl 33032
law 33044
subst 33043 1588 4065 6127 33045
subst 33034 33035 32997 33041 33046
* 542 8
+ 3549 2719
= 33048 33049
spec 28139 1 28140
spec 33050 127 33051
subst 33031 33032 32997 33047 33052
refl 33028
law 33054
subst 33030 33022 32997 33053 33055
+ 1 33025
= 33026 33057
= 33024 1
+ 59 4081
+ 69 945
= 33061 20997
refl 33060
law 33063
subst 33062 59 64 9991 33064
spec 18342 1 18343
spec 72 127 33066
subst 33059 33060 32996 33065 33067
refl 33023
law 33069
subst 33058 33021 32996 33068 33070
subst 33027 33028 32998 33056 33071
* 32993 1
+ 70 2719
= 33073 33074
* 150 1
+ 268 59
= 33076 33077
all 33078
spec 80 5 3836
spec 33079 394 33080
spec 33075 6163 33081
subst 32995 33023 32998 33072 33082
subst 32995 32998 32987 33020 33083
* 8109 128
* 32993 6113
= 33086 33073
refl 33085
law 33088
subst 33087 128 6163 32435 33089
* 1 6113
= 32989 33091
spec 18434 5 18435
refl 32988
law 33094
subst 33092 505 8109 33093 33095
subst 32991 33085 32992 33090 33096
subst 32991 32992 32987 33084 33097
subst 32990 32988 32987 33098 33095
+ 4065 4081
+ 64 33100
+ 2086 33101
+ 2126 945
+ 1069 33103
+ 15480 33104
= 33105 1
+ 2086 33100
+ 64 33107
+ 15480 33103
+ 1069 33109
= 33110 18940
= 33109 1
+ 2086 4081
+ 4065 33113
+ 15480 945
+ 2126 33115
= 33116 6088
+ 15480 1
+ 1 15480
= 33118 33119
spec 15 2086 3836
spec 33120 4081 33121
refl 33114
law 33123
subst 33117 33113 32985 33122 33124
+ 15480 6088
+ 2126 33118
= 33126 33127
+ 15507 8
+ 15507 1
+ 5 33130
= 33129 33131
all 33132
spec 34 2086 3836
spec 33133 4065 33134
spec 33128 4081 33135
subst 33112 33114 32986 33125 33136
refl 33108
law 33138
subst 33111 33107 32986 33137 33139
+ 15480 18940
+ 1069 33118
= 33141 33142
spec 33133 64 33134
spec 33143 33100 33144
subst 33106 33108 32987 33140 33145
* 505 1
+ 4081 33147
+ 2086 33148
+ 15480 32975
= 33150 33118
= 32975 1
+ 64 4065
+ 4081 33153
+ 1069 2126
+ 945 33155
= 33156 1
+ 4081 4065
+ 64 33158
+ 945 2126
+ 1069 33160
= 33161 18940
spec 20998 4065 20999
refl 33159
law 33164
subst 33162 33158 33100 33163 33165
spec 32458 4065 32459
subst 33157 33159 33101 33166 33167
= 32975 20195
= 32974 1
* 8109 1
* 32993 5
= 33172 1
+ 59 1588
+ 69 3549
= 33175 1
+ 64 1588
+ 1069 3549
= 33178 18940
refl 33177
law 33180
subst 33179 1588 4065 6127 33181
= 33175 6131
refl 33174
law 33184
subst 33183 59 64 9991 33185
subst 33176 33177 33153 33182 33186
spec 33075 1 33081
subst 33173 33174 33153 33187 33188
= 32974 64
refl 33147
law 33191
subst 33190 505 8109 33093 33192
subst 33170 33171 33153 33189 33193
refl 33148
law 33195
subst 33169 33147 33153 33194 33196
subst 33152 33154 33101 33168 33197
refl 33149
law 33199
subst 33151 33148 33101 33198 33200
+ 1 32975
= 32976 33202
+ 2326 33148
refl 33204
law 33205
subst 33203 2326 2086 33038 33206
subst 32984 33149 33102 33201 33207
subst 32984 33102 32987 33146 33208
subst 32984 32987 32988 33099 33209
subst 32978 128 17 32983 33210
subst 32968 505 142 32973 33211
mp 32964 32965 33212
intro 33213
mp 32961 3836 33214
intro 33215
gen 33216
mp 131 3836 33217
intro 33218
dne 33219
mp 32957 3836 33220
intro 33221
gen 33222
mp 146 3836 33223
intro 33224
dne 33225
intro 33226
intro 33227
gen 33228
gen 33229
gen 33230
gen 33231
mp 173 32953 33232
intro 33233
+ 6042 1
= 33235 148
imp 33236 89
all 33237
imp 33238 89
+ 2329 1
= 33240 6042
imp 33241 89
all 33242
imp 33243 89
+ 6042 8
= 33245 148
spec 33242 8 3836
+ 2329 18
= 33248 6163
= 33248 8365
= 33248 1
+ 5 6225
+ 1 33252
+ 505 128
+ 8364 6113
= 1 33255
= 33255 1
+ 8109 6163
+ 32993 8102
= 33259 1
+ 1 6225
+ 5 33261
spec 32 6225 18576
+ 394 6163
+ 5 33264
+ 542 8102
+ 17 33266
= 33267 25
= 33266 1
+ 1 6042
+ 5 2329
= 33271 8
spec 18434 127 18435
refl 33270
law 33274
subst 33272 6042 6225 33273 33275
+ 549 8
+ 5 11175
= 33277 33278
all 33279
spec 34 394 3836
spec 33280 1 33281
spec 14194 127 33282
subst 33269 33270 33261 33276 33283
refl 33265
law 33285
subst 33268 33264 33261 33284 33286
+ 32993 1
+ 17 2669
= 33288 33289
spec 10382 394 10383
spec 33290 6163 33291
subst 33260 33265 33262 33287 33292
subst 33260 33262 33253 33263 33293
+ 8109 128
+ 32993 6113
= 33296 33288
refl 33295
law 33298
subst 33297 128 6163 32435 33299
+ 1 6113
= 33255 33301
refl 33254
law 33303
subst 33302 505 8109 33093 33304
subst 33257 33295 33258 33300 33305
subst 33257 33258 33253 33294 33306
subst 33256 33254 33253 33307 33304
+ 6225 13
+ 8626 8188
= 33310 1
+ 1 8109
+ 127 33312
+ 5 32993
+ 142 33314
= 33315 1
+ 127 8109
+ 1 33317
+ 142 32993
+ 5 33319
= 33320 8
+ 142 25
= 33322 32906
spec 18710 5 18711
spec 33323 394 33324
refl 33318
law 33326
subst 33321 33317 33252 33325 33327
spec 6094 8109 18718
subst 33316 33318 33253 33328 33329
+ 394 13
+ 127 33331
+ 542 8188
+ 142 33333
= 33334 143
= 33333 1
+ 1 505
+ 5 8364
= 33338 8
refl 33337
law 33340
subst 33339 505 8109 33093 33341
spec 14194 5 33282
subst 33336 33337 33312 33342 33343
refl 33332
law 33345
subst 33335 33331 33312 33344 33346
+ 8626 1
+ 142 2669
= 33348 33349
= 27908 18707
all 33351
spec 23 127 3836
spec 33352 394 33353
spec 33350 13 33354
subst 33311 33332 33313 33347 33355
subst 33311 33313 33253 33330 33356
+ 6225 8
+ 8626 18
= 33359 33348
refl 33358
law 33361
subst 33360 8 13 5533 33362
+ 1 18
= 33248 33364
refl 33245
law 33366
subst 33365 6042 6225 33273 33367
subst 33251 33358 33309 33363 33368
subst 33251 33309 33253 33357 33369
subst 33251 33253 33254 33308 33370
subst 33250 128 17 32983 33371
subst 33249 505 142 32973 33372
mp 33246 33247 33373
intro 33374
mp 33244 3836 33375
intro 33376
gen 33377
mp 131 3836 33378
intro 33379
dne 33380
mp 33239 3836 33381
intro 33382
gen 33383
mp 146 3836 33384
intro 33385
dne 33386
intro 33387
intro 33388
gen 33389
gen 33390
gen 33391
gen 33392
mp 160 33234 33393
intro 33394
= 6092 17
spec 4850 8 3836
+ 394 18
= 33398 1
= 33398 13
= 1 5799
subst 33401 6113 127 3836 16544
subst 3047 127 6113 33402 4475
+ 1 8102
+ 5799 5
= 1 33405
= 33405 1
+ 8238 5
= 33408 1
+ 5 4979
spec 32 142 18576
+ 17 505
= 33412 25
spec 6193 1 6194
refl 6093
law 33415
subst 33413 143 4979 33414 33416
+ 17 2518
= 8239 33418
spec 10382 142 10383
spec 33419 1 33420
subst 33409 6093 33410 33417 33421
subst 33409 33410 33404 33411 33422
= 33405 13
spec 6193 5 6194
refl 6114
law 33426
subst 33424 6113 8102 33425 33427
subst 33407 32927 33404 33423 33428
subst 33406 6114 33404 33429 33427
+ 142 13
+ 394 8188
= 33432 1
+ 5 5799
= 33434 8
refl 33301
law 33436
subst 33435 6113 8102 33425 33437
spec 14195 1 14196
spec 18709 5 33439
subst 33433 33301 33404 33438 33440
= 33398 2518
refl 6092
law 33443
subst 33442 8 13 5533 33444
subst 33399 33431 33404 33441 33445
subst 33399 33404 6114 33430 33446
subst 33400 6113 127 33403 33447
subst 33399 128 17 32983 33448
mp 33396 33397 33449
intro 33450
mp 4852 3836 33451
intro 33452
gen 33453
mp 131 3836 33454
intro 33455
dne 33456
mp 2503 3836 33457
intro 33458
gen 33459
mp 131 3836 33460
intro 33461
dne 33462
intro 33463
intro 33464
gen 33465
gen 33466
gen 33467
mp 141 33395 33468
intro 33469
= 8549 1
spec 121 0 3836
= 8018 1
subst 33473 5 1 3836 8552
mp 33471 33472 33474
intro 33475
intro 33476
gen 33477
gen 33478
mp 126 33470 33479
intro 33480
= 10421 208
spec 115 51 3836
= 1 6
subst 33484 208 246 20756 32739
subst 20742 246 208 33485 20740
mp 33482 33483 33486
intro 33487
gen 33488
mp 118 33481 33489
intro 33490
spec 110 1 3836
mp 3 33492 26585
intro 33493
gen 33494
mp 113 33491 33495
intro 33496
= 4452 1
spec 105 0 3836
mp 33498 33499 20746
intro 33500
gen 33501
mp 108 33497 33502
intro 33503
* 1 0
= 33505 0
spec 100 0 3836
mul0 1
law 33508
mp 33506 33507 33509
intro 33510
gen 33511
mp 103 33504 33512
intro 33513
spec 95 1 3836
mp 56 33515 8720
intro 33516
gen 33517
mp 98 33514 33518
intro 33519
spec 90 51 3836
mp 53 33521 18386
intro 33522
gen 33523
mp 93 33520 33524
intro 33525
* 69 208
* 17 236
= 33527 33528
imp 84 33529
all 33530
* 59 0
* 5 33505
= 33532 33533
ind 84
* 69 0
= 33536 1
= 7408 70
= 1 7404
refl 33505
law 33540
subst 33539 33505 0 33509 33541
refl 7404
law 33543
subst 33538 0 33505 33542 33544
= 1 7408
subst 33546 7404 0 7416 33544
subst 4428 7404 33533 33545 33547
mul0 59
law 33549
subst 33537 0 33533 33548 33550
mp 33534 33535 33551
* 378 6
= 33553 1
+ 82 69
* 378 5
+ 33556 378
= 33557 1
+ 83 69
+ 21400 378
= 33560 1
+ 59 5
* 17 33562
+ 69 17
* 127 33564
= 33565 268
= 1 32334
mulS 5 1
law 33568
refl 236
law 33570
subst 33567 236 33562 33569 33571
refl 33563
law 33573
subst 33566 33562 236 33572 33574
= 1 33565
* 127 818
+ 21400 268
= 33577 33578
spec 19115 59 19116
spec 33579 5 33580
subst 33576 33563 33559 33581 33574
subst 33561 33563 33528 33575 33582
= 33557 20527
refl 33555
law 33585
subst 33584 82 83 3836 33586
subst 33558 33559 33528 33583 33587
mulS 69 1
law 33589
subst 33554 33555 33528 33588 33590
intro 33591
gen 33592
mp 33531 33552 33593
gen 33594
gen 33595
mp 87 33526 33596
intro 33597
* 3387 5
= 33599 1
* 1 18
* 5 3387
= 33602 1
+ 2552 64
+ 4081 1069
= 33605 1
+ 70 64
+ 163 1069
= 33608 800
spec 66 1 3836
spec 65 5 33610
refl 33607
law 33612
subst 33609 64 59 33611 33613
= 33605 32411
spec 65 17 33610
refl 33604
law 33617
subst 33615 2552 70 33616 33618
subst 33606 33607 77 33614 33619
* 5 128
+ 4081 59
= 33621 33622
spec 73 17 18378
spec 33623 5 33624
subst 33603 33604 77 33620 33625
* 3387 1
* 1 3387
= 33627 33628
spec 66 18 3836
spec 33629 1 33630
subst 33600 33601 77 33626 33631
gen 33632
gen 33633
gen 33634
mp 81 33598 33635
intro 33636
* 17 32536
+ 69 235
= 33638 33639
imp 72 33640
all 33641
* 5 4452
+ 59 7404
= 33643 33644
ind 72
* 17 8549
= 33647 1
= 69 1
+ 59 0
+ 69 0
= 33651 818
refl 33650
law 33653
subst 33652 0 7404 33547 33654
= 1 33651
add0 59
law 33657
subst 33656 33650 59 33658 33654
subst 33649 33650 33644 33655 33659
= 33647 70
refl 33643
law 33662
subst 33661 4452 1 20746 33663
subst 33648 59 33644 33660 33664
mp 33645 33646 33665
* 127 32551
= 33667 1
* 17 9
* 127 32549
= 33670 1
+ 68 17
* 127 18
+ 33673 127
= 33674 1
+ 71 17
+ 378 163
+ 33677 127
= 33678 1
+ 70 17
+ 69 33680
+ 163 127
+ 378 33682
= 33683 787
mulS 17 1
law 33685
subst 32260 235 33680 33686 32262
refl 33681
law 33688
subst 33684 33680 235 33687 33689
+ 33677 1
+ 378 800
= 33691 33692
+ 4595 1
+ 751 8
= 33694 33695
all 33696
spec 23 69 3836
spec 33697 70 33698
spec 33693 17 33699
subst 33679 33681 33639 33690 33700
= 33674 6163
refl 33672
law 33703
subst 33702 68 71 3836 33704
subst 33675 33676 33639 33701 33705
mulS 17 8
law 33707
subst 33671 33672 33639 33706 33708
= 33667 268
refl 33638
law 33711
subst 33710 32536 9 32554 33712
subst 33668 33669 33639 33709 33713
intro 33714
gen 33715
mp 33642 33666 33716
gen 33717
gen 33718
mp 75 33637 33719
intro 33720
= 236 22240
imp 65 33722
all 33723
= 33505 48
ind 65
= 7404 1
subst 33727 0 48 4483 33509
mp 33725 33726 33728
= 32334 1
= 33564 1
+ 64 5
* 6 17
= 1 33733
spec 62 1 3836
spec 61 5 33735
refl 22240
law 33737
subst 33734 22240 33732 33736 33738
= 33564 42
refl 33562
law 33741
subst 33740 59 64 3836 33742
subst 33731 33732 22240 33739 33743
subst 33730 33562 22240 33744 33569
intro 33745
gen 33746
mp 33724 33729 33747
gen 33748
mp 67 33721 33749
intro 33750
* 6 208
+ 236 208
= 33752 33753
imp 61 33754
all 33755
+ 33505 0
= 28445 33757
ind 61
= 28449 1
= 1 7405
add0 33505
law 33762
refl 33757
law 33764
subst 33761 33757 33505 33763 33765
subst 4428 33505 33757 33766 33542
subst 33760 0 33757 33767 28453
mp 33758 33759 33768
* 183 6
= 33770 1
+ 4882 183
= 33772 1
+ 60 6
+ 69 5
+ 33775 183
= 33776 1
+ 60 5
s 33778
+ 33775 17
s 33780
= 33781 1
+ 33562 1
s 33783
+ 33564 5
s 33785
= 33786 1
+ 33562 208
+ 33564 6
= 33789 32763
refl 33788
law 33791
subst 33790 33562 236 33572 33792
= 1 33789
addS 33562 1
law 33795
subst 33794 33788 33784 33796 33792
subst 33787 33788 33753 33793 33797
= 33781 208
+ 33775 1
+ 818 5
= 33800 33801
+ 475 1
+ 787 5
= 33803 33804
all 33805
spec 29 59 3836
spec 33806 1 33807
spec 33802 5 33808
refl 33779
law 33810
subst 33799 33778 33783 33809 33811
subst 33782 33784 33753 33798 33812
addS 60 5
law 33814
subst 33777 33779 33753 33813 33815
= 33772 32767
subst 33817 58 60 3836 28568
subst 33773 33774 33753 33816 33818
mulS 6 1
law 33820
subst 33771 28566 33753 33819 33821
intro 33822
gen 33823
mp 33756 33769 33824
gen 33825
mp 63 33751 33826
intro 33827
= 3894 208
imp 56 33829
all 33830
* 51 0
= 33832 0
ind 56
mul0 51
law 33835
mp 33833 33834 33836
* 51 6
= 33838 1
+ 55 51
+ 1952 51
= 33841 1
+ 55 0
s 33843
+ 1952 0
s 33845
= 33846 1
subst 24473 55 1 3836 24475
= 33846 208
add0 55
law 33850
refl 33844
law 33852
subst 33849 33843 55 33851 33853
subst 33847 24464 208 33848 33854
addS 55 0
law 33856
subst 33842 33844 208 33855 33857
mulS 51 1
law 33859
subst 33839 33840 208 33858 33860
intro 33861
gen 33862
mp 33831 33837 33863
mp 57 33828 33864
intro 33865
= 3846 1
+ 33505 1
+ 7404 5
= 33869 1
= 33869 13
refl 33868
law 33872
subst 33871 33505 0 33509 33873
subst 33870 2 1 26585 33874
mulS 1 0
law 33876
subst 33867 33868 1 33875 33877
gen 33878
mp 54 33866 33879
intro 33880
* 0 208
= 33882 0
imp 49 33883
all 33884
= 1227 0
ind 49
mp 33886 33887 25057
* 0 6
= 33889 1
+ 48 0
+ 3501 0
= 33892 1
add0 48
law 33894
subst 33893 48 0 3836 33895
mulS 0 1
law 33897
subst 33890 33891 0 33896 33898
intro 33899
gen 33900
mp 33885 33888 33901
mp 50 33881 33902
intro 33903
= 128 25
imp 33905 4593
= 143 8
imp 33907 5553
all 33908
spec 40 17 3836
spec 33909 5 33910
spec 33906 1 33911
= 3475 1
spec 14 5 20739
subst 33913 13 8 33914 3836
subst 8442 42 8 33915 8141
mp 36 33912 33916
intro 33917
gen 33918
gen 33919
gen 33920
mp 47 33904 33921
intro 33922
+ 17 208
= 33924 32536
imp 33925 37
imp 38 33926
all 33927
= 8549 4452
imp 33929 119
ind 38
subst 33473 4452 1 20746 3836
subst 768 8549 1 33932 8555
intro 33933
mp 33930 33931 33934
= 32804 9
inj 25 8
law 33937
+ 127 6
= 33939 1
subst 33940 32536 9 32554 3836
= 1 33939
addS 17 1
law 33943
refl 33924
law 33945
subst 33942 33924 32804 33944 33946
subst 32807 33924 9 33941 33947
mp 33936 33938 33948
mp 36 3836 33949
intro 33950
intro 33951
gen 33952
mp 33928 33935 33953
gen 33954
gen 33955
mp 41 33923 33956
intro 33957
+ 127 18
= 33959 1
+ 3387 5
= 33961 1
+ 8188 1
= 3465 18967
spec 10382 17 10383
spec 33964 1 33965
= 33961 13
refl 19
law 33968
subst 33967 18 8188 8198 33969
subst 33962 33963 31 33966 33970
= 1 33961
+ 3387 1
= 33973 18966
spec 6116 5 6117
spec 33974 1 33975
subst 33972 19 20 33976 33969
subst 33960 19 31 33971 33977
gen 33978
gen 33979
gen 33980
mp 35 33958 33981
intro 33982
+ 17 13
+ 150 17
= 1 33985
spec 6116 1 6117
spec 10381 5 33987
refl 26
law 33989
subst 33986 26 33984 33988 33990
= 33959 128
refl 20
law 33993
subst 33992 8 13 5533 33994
subst 33960 33984 26 33991 33995
subst 33962 20 26 33996 33976
gen 33997
gen 33998
gen 33999
mp 30 33983 34000
intro 34001
+ 18 208
+ 17 32536
= 34003 34004
imp 21 34005
all 34006
+ 8 0
+ 5 4452
= 34008 34009
ind 21
+ 18 0
= 34012 1
= 18 25
= 1 8549
refl 4452
law 34016
subst 34015 4452 1 20746 34017
subst 34014 1 4452 34018 8557
add0 8
law 34020
subst 34013 8 34009 34019 34021
mp 34010 34011 34022
+ 3387 6
= 34024 1
s 19
s 33961
= 34027 1
s 20
s 33959
= 34030 1
+ 17 9
+ 127 32549
= 34033 128
refl 34032
law 34035
subst 34034 9 32536 32557 34036
= 1 34033
addS 17 8
law 34039
subst 34038 34032 34029 34040 34036
subst 34031 34032 34004 34037 34041
= 34027 208
refl 34026
law 34044
subst 34043 19 20 3836 34045
subst 34028 34029 34004 34042 34046
addS 18 1
law 34048
subst 34025 34026 34004 34047 34049
intro 34050
gen 34051
mp 34007 34023 34052
gen 34053
gen 34054
mp 24 34002 34055
intro 34056
= 32536 20710
imp 14 34058
all 34059
= 4452 2
ind 14
= 1 27898
refl 2
law 34064
subst 34063 2 1 26585 34065
subst 33471 1 2 34066 20746
mp 34061 34062 34067
s 13
= 1 20713
spec 11 1 3836
spec 10 5 34071
subst 34070 20710 34069 34072 20758
= 32549 208
refl 9
law 34075
subst 34074 8 13 3836 34076
subst 32550 34069 20710 34073 34077
subst 32775 9 20710 34078 32554
intro 34079
gen 34080
mp 34060 34068 34081
gen 34082
mp 16 34057 34083
intro 34084
+ 6 208
s 32536
= 34086 34087
imp 10 34088
all 34089
+ 208 0
= 34091 20743
ind 10
+ 6 0
= 34094 1
subst 32720 1 4452 34018 32739
add0 208
law 34097
subst 34095 208 20743 34096 34098
mp 34092 34093 34099
+ 183 6
= 34101 1
s 7
s 20716
= 34104 1
s 9
s 32549
= 34107 208
refl 34106
law 34109
subst 34108 9 32536 32557 34110
= 34104 208
refl 34103
law 34113
subst 34112 7 9 3836 34114
subst 34105 34106 34087 34111 34115
addS 6 1
law 34117
subst 34102 34103 34087 34116 34118
intro 34119
gen 34120
mp 34090 34100 34121
gen 34122
mp 12 34085 34123
intro 34124
+ 0 208
= 34126 208
imp 3 34127
all 34128
= 7411 0
ind 3
mp 34130 34131 7413
+ 0 6
= 34133 1
s 2
s 27898
= 34136 208
refl 34135
law 34138
subst 34137 2 1 3836 34139
addS 0 1
law 34141
subst 34134 34135 208 34140 34142
intro 34143
gen 34144
mp 34129 34132 34145
mp 4 34125 34146"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, ((((n2 = (n0 * n3)) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((n1 * n2) = n0)) → ((((n1 * n2) = n0) → ((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n1) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 * n2) = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 * n2)) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 * n2)) → False)) → False) → (((((n0 * n2) * n5) + n6) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = (n0 * n3)) → ((n5 = n3) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → False) → (((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((n1 * n2) = n0) → ((((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → (((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (n0 = n1)) → (((n0 = n1) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False)) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False)))) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False)))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + n2) = (Nat.succ 0))))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n0) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((n1 * n2) * n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, ((((n1 * n2) * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((n2 = (Nat.succ 0)) → (n1 = n0)) → (((n1 = n0) → (n2 = (Nat.succ 0))) → False)) → False))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (((∃ n3 : Nat, ((n2 * n3) = n1)) → False) → (∃ n3 : Nat, ((n2 = (n0 * n3)) ∧ (∃ n4 : Nat, ((n3 * n4) = n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (((∃ n3 : Nat, ((n1 * n3) = n0)) → ((n1 * n2) = n0)) ∧ (((n1 * n2) = n0) → (∃ n3 : Nat, ((n1 * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (((n2 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n1)) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = n1))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = (n0 * n1)))))) → (((((n0 * n2) = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 * n2))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 * n2))) ∧ ((((n0 * n2) * n5) + n6) = (n0 * n1)))))) → ((n4 = (n0 * n3)) ∧ (n5 = n3)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, ((n0 * n4) = n1)) → False) → ((∃ n4 : Nat, ((n2 * n4) = n1)) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n1))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0)))))))))))))))))) ∧ ((((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → (((n1 * n2) = n0) → (((∃ n4 : Nat, ((n1 * n4) = n2)) → False) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → (∃ n4 : Nat, (((n3 * n3) * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, (((n2 * n2) * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (n0 = n1)) ∧ ((n0 = n1) → (∃ n2 : Nat, ((n0 * n2) = n1))))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False)))))) ∧ (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0)))) ∧ (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0))) → (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 + n3) = n1))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → ((n1 + n2) = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n0)) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n3) + n4) = n0))))) → (((∃ n4 : Nat, ((n2 * n4) = n3)) → (∃ n4 : Nat, (((n1 * n2) * n4) = n0))) ∧ ((∃ n4 : Nat, (((n1 * n2) * n4) = n0)) → (∃ n4 : Nat, ((n2 * n4) = n3))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((∃ n3 : Nat, ((n1 * n3) = n0)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (((n2 = (Nat.succ 0)) → (n1 = n0)) ∧ ((n1 = n0) → (n2 = (Nat.succ 0)))))))))))) :=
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
