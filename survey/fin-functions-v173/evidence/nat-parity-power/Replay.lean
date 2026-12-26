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
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 6 33
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
+ 2 2
= 6 136
imp 137 10
all 138
imp 139 10
= 0 136
imp 141 10
all 142
imp 143 10
= 6 82
imp 145 10
imp 146 10
imp 144 147
imp 148 10
imp 140 149
imp 149 140
imp 151 10
imp 150 152
imp 153 10
imp 135 154
all 155
all 156
all 157
imp 140 144
imp 144 140
imp 160 10
imp 159 161
imp 162 10
imp 135 163
imp 146 164
all 165
all 166
all 167
* 84 2
+ 169 83
= 6 170
imp 171 10
all 172
imp 173 10
= 0 170
imp 175 10
all 176
imp 177 10
imp 174 178
imp 178 174
imp 180 10
imp 179 181
imp 182 10
imp 135 183
imp 146 184
all 185
all 186
all 187
imp 174 10
imp 189 10
imp 140 190
imp 191 10
imp 192 10
imp 140 10
imp 194 10
imp 174 195
imp 196 10
imp 193 197
all 198
= 6 169
imp 172 10
imp 200 201
imp 202 10
imp 203 10
imp 200 10
imp 205 10
imp 171 206
imp 207 10
imp 204 208
imp 209 10
all 210
imp 211 10
all 212
imp 213 10
imp 199 214
imp 215 10
imp 216 10
imp 188 217
imp 218 10
imp 219 10
imp 168 220
imp 221 10
imp 222 10
imp 158 223
imp 224 10
imp 225 10
imp 81 226
imp 227 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
s 51
= 722 0
= 1 5
imp 723 724
= 221 722
imp 726 89
all 727
imp 728 89
= 7 722
imp 730 89
all 731
imp 732 89
* 722 1
+ 734 5
= 735 17
imp 736 89
all 737
imp 738 89
imp 739 89
imp 733 740
imp 741 89
imp 729 742
imp 743 89
imp 725 744
imp 745 89
= 1 51
imp 197 747
imp 746 748
all 749
all 750
+ 1 1
= 5 752
imp 753 89
all 754
imp 755 89
= 734 5
imp 757 89
all 758
imp 759 89
imp 756 760
imp 760 756
imp 762 89
imp 761 763
imp 764 89
all 765
= 8 0
imp 767 89
all 768
imp 769 89
imp 770 196
all 771
= 243 18
imp 773 89
all 774
imp 775 89
= 243 5
imp 777 89
all 778
imp 779 89
imp 776 780
imp 247 781
all 782
all 783
all 784
imp 776 247
imp 780 786
all 787
all 788
all 789
+ 17 153
+ 0 243
= 791 792
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
= 70 5
imp 800 89
all 801
imp 802 89
imp 799 803
all 804
all 805
* 132 5
+ 117 807
* 132 1
+ 17 809
= 808 810
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
+ 17 807
+ 117 809
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 817 826
all 827
all 828
all 829
+ 69 1
= 831 117
imp 832 89
imp 428 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 234 841
all 842
all 843
= 17 0
= 5 0
imp 845 846
= 7 132
imp 848 89
all 849
imp 850 89
+ 353 1
= 852 132
imp 853 89
imp 851 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 498 859
imp 860 89
imp 847 861
imp 862 89
imp 835 863
all 864
all 865
all 866
all 867
imp 846 196
imp 230 838
imp 870 89
imp 869 871
imp 872 89
imp 873 89
all 874
imp 875 89
all 876
all 877
= 670 369
imp 879 89
all 880
imp 881 89
* 132 117
+ 883 17
= 884 369
imp 885 89
imp 882 886
imp 887 89
= 7 369
imp 889 89
all 890
imp 891 89
+ 807 1
= 893 369
imp 894 89
imp 892 895
imp 896 89
= 117 5
= 17 1
imp 899 89
imp 898 900
imp 901 89
imp 897 902
imp 888 903
all 904
all 905
all 906
all 907
all 908
all 909
= 1 117
imp 845 911
+ 243 5
= 913 132
imp 914 89
all 915
imp 916 89
imp 917 89
imp 428 918
imp 919 89
imp 498 920
imp 921 89
imp 912 922
imp 923 89
imp 924 835
imp 863 925
imp 498 926
all 927
all 928
all 929
all 930
imp 924 832
imp 863 932
all 933
all 934
all 935
all 936
= 1 17
imp 846 938
+ 70 5
= 940 117
imp 941 89
all 942
imp 943 89
imp 944 89
imp 384 945
imp 946 89
imp 230 947
imp 948 89
imp 939 949
imp 950 89
+ 132 243
= 791 952
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 951 959
all 960
all 961
all 962
imp 835 924
all 964
all 965
all 966
all 967
imp 951 89
all 969
imp 970 89
all 971
all 972
imp 197 113
imp 803 974
all 975
all 976
+ 17 132
* 369 5
+ 978 979
+ 17 117
* 369 1
+ 981 982
= 980 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
+ 132 979
+ 117 982
= 991 992
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 990 999
all 1000
all 1001
all 1002
all 1003
imp 999 990
all 1005
all 1006
all 1007
all 1008
imp 803 799
all 1010
all 1011
+ 117 17
+ 1013 809
= 808 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 780
imp 780 1021
imp 1023 89
imp 1022 1024
imp 1025 89
all 1026
all 1027
all 1028
+ 981 1
= 1030 5
imp 1031 89
all 1032
imp 1033 89
imp 191 1034
imp 817 1035
all 1036
all 1037
all 1038
+ 5 117
= 174 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 113
imp 817 1045
all 1046
all 1047
all 1048
= 174 117
imp 1050 89
all 1051
imp 1052 89
imp 428 109
imp 1053 1054
imp 817 1055
all 1056
all 1057
all 1058
+ 117 979
+ 17 982
= 1060 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
= 991 1061
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1068 1075
imp 999 1076
all 1077
all 1078
all 1079
all 1080
+ 17 243
= 791 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
all 1089
all 1090
* 0 5
+ 117 1092
+ 17 48
= 1093 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 109
imp 109 1101
imp 1103 89
imp 1102 1104
imp 1105 89
all 1106
all 1107
= 132 0
= 5 117
imp 1109 1110
= 221 369
imp 1112 89
all 1113
imp 1114 89
+ 982 17
= 1116 132
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 516 1121
imp 1122 89
imp 1115 1123
imp 1124 89
imp 1111 1125
imp 1126 89
imp 1109 938
+ 982 5
= 1129 117
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 892 1134
imp 1135 89
imp 1115 1136
imp 1137 89
imp 1128 1138
imp 1139 89
* 517 5
+ 369 1141
* 517 1
+ 132 1143
= 1142 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 109
imp 109 1151
imp 1153 89
imp 1152 1154
imp 1155 89
imp 1140 1156
imp 1127 1157
all 1158
all 1159
all 1160
all 1161
all 1162
imp 845 1110
+ 243 17
= 1165 132
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1053 1170
imp 1171 89
imp 498 1172
imp 1173 89
imp 1164 1174
imp 1175 89
imp 924 109
imp 1176 1177
all 1178
all 1179
all 1180
all 1181
= 940 0
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 384 1187
imp 1188 89
imp 230 1189
imp 1190 89
imp 869 1191
imp 1192 89
imp 1193 196
all 1194
all 1195
= 70 117
imp 1197 89
all 1198
imp 1199 89
imp 196 1200
imp 1200 196
imp 1202 89
imp 1201 1203
imp 1204 89
imp 951 1205
all 1206
all 1207
all 1208
+ 132 69
+ 117 70
= 1210 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 846 911
= 940 132
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 384 1224
imp 1225 89
imp 230 1226
imp 1227 89
imp 1219 1228
imp 1229 89
imp 1230 938
all 1231
imp 191 1232
imp 1218 1233
all 1234
all 1235
all 1236
imp 746 196
all 1238
imp 756 1239
imp 1239 756
imp 1241 89
imp 1240 1242
imp 1243 89
all 1244
imp 756 89
imp 746 747
all 1247
imp 1246 1248
imp 1248 1246
imp 1250 89
imp 1249 1251
imp 1252 89
all 1253
= 51 752
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
+ 722 1
* 51 5
s 1261
= 1260 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 51
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
= 174 0
imp 1276 89
all 1277
imp 1278 89
* 5 517
s 1280
+ 1281 1
s 173
* 1283 117
s 1284
= 1282 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 1280
= 132 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
imp 330 1298
imp 1279 1299
all 1300
all 1301
= 670 1262
imp 1303 89
all 1304
imp 1305 89
+ 1267 117
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 1302 1315
imp 1316 89
imp 1317 89
imp 1275 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 747
all 1327
all 1328
s 517
= 174 1330
imp 1331 89
all 1332
imp 1333 89
* 5 524
s 1335
+ 1336 1
= 1337 1285
imp 1338 89
all 1339
imp 1340 89
+ 1290 1335
= 132 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 330 1349
imp 1334 1350
all 1351
all 1352
s 566
* 1354 5
s 1355
= 670 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 117
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
imp 1353 1370
imp 1371 89
imp 1372 89
imp 1275 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
= 174 524
imp 1382 89
all 1383
imp 1384 89
* 5 695
s 1386
+ 1387 1
= 1388 1285
imp 1389 89
all 1390
imp 1391 89
+ 1290 1386
= 132 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 330 1400
imp 1385 1401
all 1402
all 1403
* 568 5
s 1405
= 670 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 117
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 89
imp 1404 1420
imp 1421 89
imp 1422 89
imp 1275 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
* 1 117
= 5 1432
imp 1433 89
imp 1431 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1381 1439
all 1440
all 1441
all 1442
+ 151 979
+ 353 982
= 1444 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 999 1452
all 1453
all 1454
all 1455
all 1456
* 17 132
+ 1458 979
* 17 117
+ 1460 982
= 1459 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 999 1468
all 1469
all 1470
all 1471
all 1472
+ 117 1141
+ 17 1143
= 1474 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
* 369 117
+ 1483 1141
+ 151 1143
= 1484 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1482 1492
imp 1151 1493
all 1494
all 1495
all 1496
all 1497
all 1498
imp 723 938
= 735 117
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 733 1505
imp 1506 89
imp 729 1507
imp 1508 89
imp 1500 1509
imp 1510 89
imp 1511 747
all 1512
= 1 69
imp 723 1514
= 735 353
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 733 1520
imp 1521 89
imp 729 1522
imp 1523 89
imp 1515 1524
imp 1525 89
imp 1526 747
all 1527
imp 1248 1528
imp 1513 1529
all 1530
all 1531
= 69 752
imp 1533 89
all 1534
imp 1535 89
= 17 752
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1541 756
imp 1536 1542
imp 1542 1536
imp 1544 89
imp 1543 1545
imp 1546 89
all 1547
all 1548
imp 688 1350
all 1550
all 1551
imp 684 89
imp 1552 1553
imp 1554 89
imp 1555 89
imp 1275 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
= 117 752
imp 1565 89
all 1566
imp 1567 89
imp 846 89
imp 1569 89
imp 1568 1570
imp 1571 89
imp 756 1572
imp 1572 756
imp 1574 89
imp 1573 1575
imp 1576 89
imp 1564 1577
all 1578
all 1579
all 1580
imp 756 1568
imp 1568 756
imp 1583 89
imp 1582 1584
imp 1585 89
imp 1564 1586
imp 1569 1587
all 1588
all 1589
all 1590
* 722 5
+ 1592 51
= 734 1593
imp 1594 89
all 1595
all 1596
imp 1596 89
imp 1598 89
all 1599
= 1593 752
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
+ 734 51
= 5 1607
imp 1608 89
all 1609
imp 1610 89
imp 1246 1611
imp 1611 1246
imp 1613 89
imp 1612 1614
imp 1615 89
all 1616
= 117 1607
imp 1618 89
all 1619
imp 1620 89
imp 1611 1621
imp 1621 1611
imp 1623 89
imp 1622 1624
imp 1625 89
imp 1564 1626
imp 1569 1627
all 1628
all 1629
all 1630
imp 1611 89
imp 1632 89
imp 756 1633
imp 1634 89
imp 1635 89
imp 1246 89
imp 1611 1637
imp 1638 89
imp 1636 1639
all 1640
= 5 734
imp 1642 89
imp 1643 1608
imp 1644 89
all 1645
imp 1646 89
all 1647
imp 1609 89
imp 1642 1649
imp 1650 89
imp 1651 89
imp 1643 89
imp 1608 1653
imp 1654 89
imp 1652 1655
imp 1656 89
all 1657
imp 1658 89
all 1659
imp 1660 89
imp 1641 1661
imp 1662 89
imp 1663 89
imp 1631 1664
imp 1665 89
imp 1666 89
imp 1591 1667
imp 1668 89
imp 1669 89
imp 1581 1670
imp 1671 89
hyp
mp 721 1673 1673
mp 1581 1673 1673
mp 1591 1673 1673
mp 1631 1673 1673
mp 1641 1673 1673
mp 1660 1678 1673
intro 1679
mp 1663 1677 1680
intro 1681
mp 1666 1676 1682
intro 1683
mp 1669 1675 1684
intro 1685
mp 1672 1674 1686
intro 1687
intro 1688
spec 1647 1 1673
= 17 734
= 17 1607
imp 1692 89
imp 1693 89
imp 1691 1694
imp 1695 89
imp 1696 89
imp 1691 89
imp 1698 89
imp 1692 1699
imp 1700 89
imp 1697 1701
imp 1702 89
all 1703
imp 1704 89
spec 1703 1 1673
mp 1643 1673 1673
mp 1608 1673 1707
mp 1643 1708 1673
intro 1709
intro 1710
mp 1642 1673 1673
= 734 1607
s 1592
+ 1714 1
= 1715 1593
imp 1716 89
all 1717
imp 1718 89
* 722 17
s 1720
+ 1721 1
= 1722 5
imp 1723 89
all 1724
imp 1725 89
= 1592 1
imp 1727 89
imp 1726 1728
spec 194 734 1673
spec 1729 1607 1730
s 734
= 1732 1607
= 1714 1
imp 1734 1726
spec 115 1732 1673
spec 1735 1607 1736
+ 51 752
= 1 1593
= 1593 1
+ 752 51
+ 5 5
+ 1742 51
= 1743 1
+ 1 221
+ 5 221
+ 51 8
= 1746 1747
spec 34 1 1673
spec 33 51 1749
spec 1748 1 1750
+ 1 51
+ 1 1752
+ 5 51
+ 5 1754
= 1755 8
spec 15 1 1673
spec 14 51 1757
refl 1753
law 1759
subst 1756 1752 221 1758 1760
+ 1742 1
+ 5 8
= 1762 1763
spec 23 1 1673
spec 22 1 1765
spec 1764 51 1766
subst 1744 1753 1745 1761 1767
subst 1744 1745 1738 1751 1768
= 1593 1752
+ 51 51
* 1771 1
* 1771 5
= 1773 1
+ 55 55
+ 1261 1261
= 1776 1
+ 1 55
+ 5 1261
= 1779 8
spec 56 1 1673
refl 1778
law 1782
subst 1780 55 1 1781 1783
+ 1 1261
= 1776 1785
refl 1775
law 1787
subst 1786 55 1 1781 1788
subst 1777 1778 752 1784 1789
= 1772 1775
+ 51 5
* 1792 1
+ 55 59
= 1793 1794
all 1795
spec 80 51 1673
spec 1796 51 1797
spec 1791 1 1798
subst 1774 1775 752 1790 1799
= 1592 64
= 1 1771
= 1771 1
+ 51 0
s 1804
= 1805 198
add0 51
law 1807
refl 1805
law 1809
subst 1806 1804 51 1808 1810
addS 51 0
law 1812
subst 1803 1805 722 1811 1813
refl 1771
law 1815
subst 1802 1771 722 1814 1816
refl 734
law 1818
subst 1801 722 1771 1817 1819
subst 1727 1772 752 1800 1820
refl 1607
law 1822
subst 1770 734 752 1821 1823
subst 1740 1741 1738 1769 1824
subst 1739 1607 1738 1825 1823
s 752
= 1 1743
+ 752 0
s 1829
+ 1742 0
s 1831
= 1832 198
add0 752
law 1834
refl 1830
law 1836
subst 1833 1829 752 1835 1837
addS 752 0
law 1839
subst 1744 1830 1827 1838 1840
refl 1741
law 1842
subst 1828 1741 1827 1841 1843
= 1714 198
refl 1732
law 1846
subst 1845 734 752 1821 1847
subst 1734 1827 1741 1844 1848
subst 1734 1741 1738 1769 1849
subst 1734 1738 1607 1826 1850
mp 1733 1737 1851
mp 1719 1731 1852
refl 5
law 1854
subst 938 5 734 1673 1855
subst 1727 5 1607 1673 1856
mp 1713 1853 1857
intro 1858
mp 1609 1712 1859
intro 1860
mp 1651 1673 1861
intro 1862
mp 1643 1711 1863
intro 1864
mp 1656 1706 1865
intro 1866
mp 1705 1673 1867
intro 1868
gen 1869
mp 1646 1690 1870
intro 1871
dne 1872
gen 1873
mp 1660 1689 1874
intro 1875
imp 723 196
+ 1592 1
= 1878 17
imp 1879 89
imp 733 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 729 1885
imp 1886 89
imp 1877 1887
imp 1888 89
imp 1889 89
all 1890
spec 877 1 1673
spec 876 722 1892
imp 1698 1692
imp 1894 89
all 1895
imp 1896 89
imp 1511 89
all 1898
imp 1230 89
all 1900
imp 1901 89
spec 972 5 1673
spec 1902 722 1903
= 117 734
imp 1905 89
imp 1906 1618
imp 1907 89
all 1908
imp 1909 89
= 17 1592
imp 1911 89
= 17 1593
imp 1912 1913
spec 1908 5 1673
= 117 1
+ 1720 1
+ 1720 51
= 1917 1918
refl 1
law 1920
subst 724 1 51 1673 1921
refl 1593
law 1923
subst 1919 51 1 1922 1924
+ 1720 5
= 1 1926
imp 723 846
= 1917 117
imp 1929 89
imp 733 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 729 1935
imp 1936 89
imp 1928 1937
imp 1938 89
imp 723 845
* 722 117
+ 1941 1
= 1942 132
imp 1943 89
imp 733 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 729 1949
imp 1950 89
imp 1940 1951
imp 1952 89
imp 723 911
= 735 132
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 733 1959
imp 1960 89
imp 729 1961
imp 1962 89
imp 1954 1963
imp 1964 89
imp 1965 1929
imp 1953 1966
= 1917 369
imp 1968 89
imp 733 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 729 1974
imp 1975 89
imp 1928 1976
imp 1977 89
= 1 132
imp 723 1979
= 735 369
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 733 1985
imp 1986 89
imp 729 1987
imp 1988 89
imp 1980 1989
imp 1990 89
= 1878 132
imp 1991 1992
imp 1978 1993
all 1994
= 852 517
imp 1996 89
imp 851 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 498 2002
imp 2003 89
imp 847 2004
imp 2005 89
= 1 369
imp 845 2007
= 913 517
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 428 2013
imp 2014 89
imp 498 2015
imp 2016 89
imp 2008 2017
imp 2018 89
= 831 369
imp 2019 2020
imp 2006 2021
all 2022
all 2023
spec 936 17 1673
spec 2024 722 2025
spec 1995 5 2026
spec 1967 1 2027
mp 1939 2028 1673
mp 1511 2029 1673
refl 1878
law 2031
subst 1927 1878 17 2030 2032
subst 1916 1878 1593 1925 2033
intro 2034
imp 1965 748
spec 750 17 1673
spec 2036 1 2037
mp 1511 2038 1673
= 1917 1720
subst 724 1 0 1673 1921
+ 1720 0
= 2042 1
= 1 1720
= 1720 1
* 1771 17
= 2046 1
* 51 17
+ 2048 2048
= 2049 1
+ 17 2048
= 2051 25
spec 56 5 1673
refl 1779
law 2054
subst 2052 1261 5 2053 2055
+ 1 2048
= 2049 2057
refl 1776
law 2059
subst 2058 1261 5 2053 2060
subst 2050 1779 1742 2056 2061
spec 1791 5 1798
subst 2047 1776 1742 2062 2063
* 1 17
= 1720 2065
refl 1592
law 2067
subst 2066 722 1771 1817 2068
subst 2045 1773 1742 2064 2069
subst 2044 1592 1742 2070 2068
add0 1742
law 2072
+ 1 0
= 2042 2074
+ 1592 0
refl 2076
law 2077
subst 2075 1592 1742 2070 2078
subst 2043 1831 1742 2073 2079
subst 2043 1742 1592 2071 2080
subst 2040 0 1 2041 2081
subst 1916 1878 1592 2082 2033
mp 1911 1673 2083
intro 2084
mp 197 2039 2085
mp 747 2035 2086
intro 2087
mp 1914 1915 2088
intro 2089
mp 1910 1673 2090
intro 2091
gen 2092
mp 1899 1904 2093
intro 2094
dne 2095
mp 1897 1673 2096
intro 2097
gen 2098
mp 1891 1893 2099
intro 2100
dne 2101
gen 2102
mp 1648 1876 2103
intro 2104
spec 1616 1 1673
mp 1612 1673 1673
intro 2107
intro 2108
mp 1615 2106 2109
intro 2110
dne 2111
mp 1246 2112 1673
mp 1611 1673 2113
mp 1246 2114 1673
intro 2115
intro 2116
mp 756 1673 1673
mp 1613 1673 1673
intro 2119
intro 2120
mp 1615 2106 2121
intro 2122
dne 2123
mp 1611 2124 1673
mp 756 2125 1673
intro 2126
mp 1632 2118 2127
intro 2128
mp 1635 1673 2129
intro 2130
mp 1246 2117 2131
intro 2132
gen 2133
mp 1641 2105 2134
intro 2135
imp 1568 89
imp 2137 1621
imp 1621 2137
imp 2139 89
imp 2138 2140
spec 1616 17 1673
mp 2138 1673 1673
intro 2143
intro 2144
mp 2141 2142 2145
intro 2146
dne 2147
imp 845 89
= 132 752
imp 2150 89
all 2151
imp 2152 89
imp 756 2153
imp 2153 756
imp 2155 89
imp 2154 2156
imp 2157 89
imp 1431 2158
imp 2149 2159
v n9
* 5 2161
s 2162
+ 2163 1
= 2164 1285
imp 2165 89
all 2166
imp 2167 89
+ 1290 2162
= 132 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 330 2176
imp 688 2177
all 2178
all 2179
imp 2180 1553
imp 2181 89
imp 2182 89
imp 1275 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
= 369 752
imp 2192 89
all 2193
imp 2194 89
imp 756 2195
imp 2195 756
imp 2197 89
imp 2196 2198
imp 2199 89
imp 2191 2200
imp 1569 2201
all 2202
spec 1590 17 1673
spec 2203 5 2204
spec 2160 1 2205
mp 1569 2206 1673
mp 1564 2207 1673
mp 1583 1673 1673
intro 2209
intro 2210
mp 1585 2208 2211
intro 2212
dne 2213
mp 1568 2214 1673
mp 756 2125 2215
intro 2216
mp 2137 2148 2217
intro 2218
mp 1622 1673 2219
mp 2139 1673 1673
intro 2221
intro 2222
mp 2141 2142 2223
intro 2224
dne 2225
mp 1621 2226 1673
mp 1582 1673 1673
intro 2228
intro 2229
mp 1585 2208 2230
intro 2231
dne 2232
mp 756 2233 1673
mp 1568 2227 2234
intro 2235
mp 1246 2112 2236
intro 2237
mp 1623 2220 2238
intro 2239
intro 2240
intro 2241
gen 2242
gen 2243
gen 2244
mp 1631 2136 2245
intro 2246
all 1693
imp 2248 89
spec 1619 5 1673
= 1 1918
= 1918 1
= 1918 1917
imp 1965 747
all 2254
imp 2137 2255
imp 2255 2137
imp 2257 89
imp 2256 2258
spec 1253 17 1673
mp 2256 1673 1673
intro 2261
intro 2262
mp 2259 2260 2263
intro 2264
dne 2265
mp 2137 2266 1673
spec 2254 1 2267
mp 1511 2268 1673
subst 724 1 51 2269 1921
subst 2253 51 1 2270 1924
subst 2252 1878 17 2030 2271
subst 2251 1593 17 2272 1924
mp 1913 2250 2273
intro 2274
mp 1621 1673 2275
intro 2276
gen 2277
mp 1899 1904 2278
intro 2279
dne 2280
mp 2249 1673 2281
intro 2282
gen 2283
mp 1891 1893 2284
intro 2285
dne 2286
intro 2287
mp 1612 1673 2288
subst 938 5 1607 1673 1855
spec 1605 1 1673
subst 1246 1607 5 2290 2291
mp 1541 1673 2292
intro 2293
gen 2294
mp 1610 1673 2295
intro 2296
dne 2297
intro 2298
mp 1613 2289 2299
intro 2300
gen 2301
mp 1617 2247 2302
intro 2303
spec 1599 1 1673
imp 1604 1598
imp 1598 1604
imp 2307 89
imp 2306 2308
spec 765 1607 1673
mp 2306 1673 1673
intro 2311
intro 2312
mp 2309 2310 2313
intro 2314
dne 2315
mp 1604 2316 1673
mp 1598 2305 2317
intro 2318
gen 2319
mp 1606 2304 2320
intro 2321
= 734 1918
imp 2323 89
spec 1596 5 1673
spec 2324 1 2325
mp 1594 2326 1673
mp 89 1673 2327
intro 2328
gen 2329
mp 1596 1673 2330
intro 2331
dne 2332
intro 2333
gen 2334
mp 1600 2322 2335
intro 2336
imp 209 89
s 1918
+ 2339 1
= 2340 1918
imp 2341 89
all 2342
imp 2343 89
spec 186 1593 1673
+ 1918 1
= 2346 1918
imp 2347 89
all 2348
imp 2349 89
+ 1941 51
s 2351
+ 2352 1
= 2353 2351
imp 2354 89
all 2355
imp 2356 89
+ 2351 1
= 2358 5
imp 2359 89
all 2360
imp 2361 89
= 2353 5
imp 2363 89
all 2364
imp 2365 89
imp 2362 2366
imp 2357 2367
* 722 132
+ 2369 51
s 2370
+ 2371 1
= 2372 17
imp 2373 89
all 2374
imp 2375 89
= 2372 5
imp 2377 89
all 2378
imp 2379 89
imp 113 2380
imp 2376 2381
all 2382
s 1593
spec 130 2384 1673
spec 2383 1593 2385
spec 2368 1593 2386
* 722 173
+ 2388 1
= 2389 1918
imp 2390 89
all 2391
imp 2392 89
= 2340 2388
imp 2394 89
all 2395
imp 2396 89
* 722 288
= 2353 2398
imp 2399 89
all 2400
imp 2401 89
+ 2398 1
= 2403 5
imp 2404 89
all 2405
imp 2406 89
imp 2407 2366
imp 2402 2408
* 722 6
spec 2383 2410 2385
spec 2409 1593 2411
= 2384 2410
= 2339 1
imp 2414 2366
spec 115 2384 1673
spec 2415 2410 2416
+ 51 1742
+ 51 2418
= 1 2388
= 2388 1
* 1771 1792
+ 51 17
* 1771 2423
= 2424 1
+ 1792 1792
+ 2423 2423
= 2427 1
+ 5 1792
+ 51 2429
+ 17 2423
+ 51 2431
= 2432 221
+ 17 221
+ 51 25
= 2434 2435
+ 117 8
+ 5 118
= 2437 2438
all 2439
spec 34 5 1673
spec 2440 51 2441
spec 2436 5 2442
refl 2430
law 2444
subst 2433 2429 2418 2443 2445
+ 2423 1
= 2447 2435
+ 1792 1
= 2449 1747
all 2450
spec 23 51 1673
spec 2451 5 2452
spec 2448 1792 2453
subst 2428 2430 2419 2446 2454
* 51 1792
+ 2456 2456
* 51 2423
+ 2458 2458
= 2459 1
+ 1792 2456
+ 2423 2458
= 2462 2447
= 2458 1
* 51 51
+ 2465 1261
+ 2465 2048
= 2467 1
+ 51 1261
+ 51 2048
= 2470 221
refl 2469
law 2472
subst 2471 1261 5 2053 2473
= 2467 2057
spec 56 51 1673
refl 2466
law 2477
subst 2475 2465 51 2476 2478
subst 2468 2469 1792 2474 2479
* 51 221
+ 2465 55
= 2481 2482
* 51 8
+ 1261 55
= 2484 2485
all 2486
spec 74 51 1673
spec 2487 51 2488
spec 2483 5 2489
subst 2464 2466 1792 2480 2490
refl 2461
law 2492
subst 2463 2456 1792 2491 2493
+ 1 2458
= 2459 2495
refl 2457
law 2497
subst 2496 2456 1792 2491 2498
subst 2460 2461 2426 2494 2499
spec 1791 1792 1798
subst 2425 2457 2426 2500 2501
subst 2425 2426 2419 2455 2502
* 1771 6
* 1771 173
= 2505 1772
= 173 1
= 25 42
spec 15 5 1673
spec 2508 51 2509
+ 17 51
= 1 2511
= 2511 1
+ 5 0
s 2514
+ 17 0
s 2516
= 2517 198
add0 5
law 2519
refl 2515
law 2521
subst 2518 2514 5 2520 2522
addS 5 0
law 2524
subst 2513 2515 6 2523 2525
refl 1754
law 2527
subst 2512 1754 6 2526 2528
subst 2507 1754 1792 2510 2529
refl 2504
law 2531
subst 2506 6 1792 2530 2532
* 1 173
= 2388 2534
refl 2410
law 2536
subst 2535 722 1771 1817 2537
subst 2421 2504 2422 2533 2538
subst 2421 2422 2419 2503 2539
subst 2420 2410 2419 2540 2537
+ 2418 51
+ 17 17
+ 51 2543
+ 2544 51
= 2545 1
+ 51 1743
+ 2543 51
+ 51 2548
= 2549 221
= 2548 1
+ 17 2511
= 2552 25
refl 1755
law 2554
subst 2553 1754 1792 2510 2555
+ 2543 1
+ 17 25
= 2557 2558
= 164 2437
all 2560
spec 23 5 1673
spec 2561 5 2562
spec 2559 51 2563
subst 2551 1755 2429 2556 2564
subst 2551 2429 2418 2443 2565
refl 2547
law 2567
subst 2550 1743 2418 2566 2568
+ 2544 1
+ 51 2557
= 2570 2571
spec 2451 1742 2452
spec 2572 51 2573
subst 2546 2547 2419 2569 2574
s 2418
= 1 2545
+ 2418 0
s 2578
+ 2544 0
s 2580
= 2581 198
add0 2418
law 2583
refl 2579
law 2585
subst 2582 2578 2418 2584 2586
addS 2418 0
law 2588
subst 2546 2579 2576 2587 2589
refl 2542
law 2591
subst 2577 2542 2576 2590 2592
= 2339 198
= 1918 1752
subst 2595 1592 1742 2070 1924
subst 2252 1743 2418 2566 2596
refl 2384
law 2598
subst 2594 1593 2418 2597 2599
subst 2414 2576 2542 2593 2600
subst 2414 2542 2419 2575 2601
subst 2414 2419 2410 2541 2602
mp 2413 2417 2603
mp 2397 2412 2604
= 1878 1918
imp 2606 89
all 2607
imp 2608 89
= 2389 1592
imp 2610 89
all 2611
imp 2612 89
= 2403 1720
imp 2614 89
all 2615
imp 2616 89
= 1917 5
imp 2618 89
all 2619
imp 2620 89
imp 2621 2407
imp 2617 2622
* 722 566
+ 2624 1
= 2625 17
imp 2626 89
all 2627
imp 2628 89
= 2625 5
imp 2630 89
all 2631
imp 2632 89
imp 113 2633
imp 2629 2634
all 2635
spec 130 2410 1673
spec 2636 734 2637
spec 2623 1593 2638
= 1260 722
imp 2640 89
all 2641
imp 2642 89
= 670 5
imp 2644 89
all 2645
imp 2646 89
= 2403 1592
imp 2648 89
all 2649
imp 2650 89
imp 2647 2651
imp 2643 2652
= 1917 1592
imp 2654 89
all 2655
imp 2656 89
imp 113 2657
imp 2643 2658
all 2659
= 1260 117
imp 2661 89
all 2662
imp 2663 89
= 1917 153
imp 2665 89
all 2666
imp 2667 89
imp 113 2668
imp 2664 2669
all 2670
all 2671
spec 162 722 1673
spec 2672 722 2673
spec 2660 6 2674
spec 2653 1 2675
spec 97 722 1673
mp 2643 2676 2677
spec 564 1 1673
spec 563 5 2679
mp 2338 2680 1673
mp 191 2678 2681
mp 2613 2639 2682
imp 1727 2621
spec 115 734 1673
spec 2684 1593 2685
mp 1594 2686 1673
mp 2609 2683 2687
mp 2393 2605 2688
mp 2344 2387 2689
spec 97 1593 1673
mp 2350 2690 2691
mp 2344 2345 2692
mp 89 1673 2693
intro 2694
= 1722 1720
imp 2696 89
all 2697
imp 2698 89
spec 186 1592 1673
imp 2040 89
all 2701
imp 2702 89
s 1941
+ 2704 1
= 2705 1941
imp 2706 89
all 2707
imp 2708 89
= 1942 5
imp 2710 89
all 2711
imp 2712 89
= 2705 5
imp 2714 89
all 2715
imp 2716 89
imp 2713 2717
imp 2709 2718
s 2369
+ 2720 1
= 2721 17
imp 2722 89
all 2723
imp 2724 89
= 2721 5
imp 2726 89
all 2727
imp 2728 89
imp 113 2729
imp 2725 2730
all 2731
spec 130 1714 1673
spec 2732 1592 2733
spec 2719 1592 2734
= 1878 1720
imp 2736 89
all 2737
imp 2738 89
= 1722 1592
imp 2740 89
all 2741
imp 2742 89
= 2705 1720
imp 2744 89
all 2745
imp 2746 89
imp 2621 2717
imp 2747 2748
spec 2732 734 2733
spec 2749 1592 2750
= 1714 734
= 1721 1
imp 2753 2717
spec 115 1714 1673
spec 2754 734 2755
= 1 1592
subst 2757 734 1593 1673 1819
subst 2251 1593 2418 2597 1924
s 1742
= 1 2548
+ 2543 0
s 2762
= 2763 198
refl 1832
law 2765
subst 2764 1831 1742 2073 2766
addS 1742 0
law 2768
subst 2551 1832 2760 2767 2769
refl 1743
law 2771
subst 2761 1743 2760 2770 2772
= 1721 198
refl 1714
law 2775
subst 2774 1592 1742 2070 2776
subst 2753 2760 1743 2773 2777
subst 2753 1743 2418 2566 2778
subst 2753 2418 1593 2759 2779
subst 2753 1593 734 2758 2780
mp 2752 2756 2781
mp 2743 2751 2782
spec 2660 1 2674
spec 2659 5 2784
mp 2643 2785 2677
mp 209 2786 1673
mp 2739 2783 2787
mp 2699 2735 2788
spec 97 1592 1673
mp 2703 2789 2790
mp 2699 2700 2791
mp 89 1673 2792
intro 2793
mp 2338 2695 2794
intro 2795
dne 2796
intro 2797
gen 2798
gen 2799
mp 1597 2337 2800
intro 2801
imp 2149 89
imp 2153 2803
imp 2804 89
imp 756 2805
imp 2805 756
imp 2807 89
imp 2806 2808
imp 2809 89
imp 1431 2810
imp 2195 1570
imp 2812 89
imp 756 2813
imp 2813 756
imp 2815 89
imp 2814 2816
imp 2817 89
imp 2191 2818
all 2819
spec 1580 17 1673
spec 2820 5 2821
spec 2811 1 2822
mp 1564 2823 1673
mp 1573 1673 1673
intro 2825
intro 2826
mp 1576 2824 2827
intro 2828
dne 2829
mp 756 2830 1673
mp 1568 1673 1673
intro 2832
intro 2833
mp 1571 2831 2834
intro 2835
dne 2836
intro 2837
mp 1582 1673 2838
mp 1574 1673 1673
intro 2840
intro 2841
mp 1576 2824 2842
intro 2843
dne 2844
mp 1569 2832 1673
intro 2846
mp 1572 2845 2847
intro 2848
mp 1583 2839 2849
intro 2850
intro 2851
intro 2852
gen 2853
gen 2854
gen 2855
mp 1591 2802 2856
intro 2857
= 6 0
imp 2859 89
imp 2860 89
imp 1568 2861
imp 2862 89
imp 756 2863
imp 2863 756
imp 2865 89
imp 2864 2866
imp 2867 89
imp 1381 2868
all 2869
imp 1579 2870
all 2871
= 0 0
imp 2873 89
imp 2874 89
imp 1540 2875
imp 2876 89
imp 756 2877
imp 2877 756
imp 2879 89
imp 2878 2880
imp 2881 89
imp 1326 2882
all 2883
ind 1579
imp 1279 1350
all 2886
all 2887
imp 2888 1315
imp 2889 89
imp 2890 89
imp 1275 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 747
spec 1328 5 1673
spec 2900 1 2901
mp 1326 2902 1673
subst 756 1 51 2903 1673
mp 1258 1673 2904
intro 2905
dne 2906
intro 2907
mp 2878 1673 2908
mp 2874 1673 1673
intro 2910
intro 2911
mp 2876 1673 2912
intro 2913
dne 2914
refl 0
law 2916
mp 2873 2915 2917
intro 2918
dne 2919
intro 2920
mp 2879 2909 2921
intro 2922
intro 2923
gen 2924
mp 2884 2885 2925
s 524
= 174 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 1401
all 2932
all 2933
s 568
* 2935 5
s 2936
= 670 2937
imp 2938 89
all 2939
imp 2940 89
* 1 2937
+ 2942 117
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2941 2948
imp 2949 89
imp 2950 89
imp 2934 2951
imp 2952 89
imp 2953 89
imp 1275 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
= 174 695
imp 2963 89
all 2964
imp 2965 89
imp 2966 2177
all 2967
all 2968
* 1330 5
s 2970
= 670 2971
imp 2972 89
all 2973
imp 2974 89
* 1 2971
+ 2976 117
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2975 2982
imp 2983 89
imp 2984 89
imp 2969 2985
imp 2986 89
imp 2987 89
imp 1275 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
* 1 132
= 5 2997
imp 2998 89
imp 2996 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2962 3004
imp 1334 2177
all 3006
all 3007
imp 3008 1370
imp 3009 89
imp 3010 89
imp 1275 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
v n10
* 5 3020
s 3021
+ 3022 1
= 3023 1285
imp 3024 89
all 3025
imp 3026 89
+ 1290 3021
= 132 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3027 3033
imp 3034 89
imp 330 3035
imp 1385 3036
all 3037
all 3038
imp 3039 1420
imp 3040 89
imp 3041 89
imp 1275 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
* 1 369
= 5 3051
imp 3052 89
imp 3050 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3019 3058
all 3059
spec 1442 17 1673
spec 3060 5 3061
spec 3005 1 3062
mp 1381 3063 1673
= 173 0
imp 3065 89
imp 3066 89
imp 2153 3067
imp 3068 89
imp 1540 3069
imp 3069 1540
imp 3071 89
imp 3070 3072
imp 3073 89
* 5 132
= 3075 752
imp 3076 89
all 3077
imp 3078 89
imp 1246 2153
imp 3079 3080
imp 3080 3079
imp 3082 89
imp 3081 3083
spec 1548 1 1673
spec 1547 117 3085
mp 3081 1673 1673
intro 3087
intro 3088
mp 3084 3086 3089
intro 3090
dne 3091
subst 756 5 1432 1673 1673
mp 3079 3092 3093
mp 1246 3094 1673
mp 2153 1673 3095
intro 3096
= 117 0
imp 3098 89
imp 3099 89
imp 2195 3100
imp 3101 89
imp 756 3102
imp 3102 756
imp 3104 89
imp 3103 3105
imp 3106 89
imp 2996 3107
spec 3108 1 1673
mp 1431 3109 1673
mp 2806 1673 1673
intro 3111
intro 3112
mp 2809 3110 3113
intro 3114
dne 3115
mp 756 3116 1673
mp 2153 1673 1673
intro 3118
intro 3119
mp 2804 3117 3120
intro 3121
dne 3122
mp 2153 1673 3123
intro 3124
mp 1246 3097 3125
intro 3126
dne 3127
mp 2153 1673 3128
= 0 173
= 221 288
imp 3131 89
all 3132
imp 3133 89
= 0 1
imp 3135 89
imp 234 3136
spec 194 0 1673
spec 3137 173 3138
spec 225 17 1673
mp 3134 3139 3140
= 1 288
refl 173
law 3143
subst 3142 173 0 1673 3144
mp 3130 3141 3145
intro 3146
mp 3066 3129 3147
intro 3148
intro 3149
mp 3070 1673 3150
subst 938 5 1432 1673 1855
mp 3082 1673 1673
intro 3153
intro 3154
mp 3084 3086 3155
intro 3156
dne 3157
mp 3068 1673 3120
intro 3159
dne 3160
intro 3161
mp 3080 3158 3162
subst 756 1432 5 3152 3163
intro 3164
mp 3071 3151 3165
intro 3166
intro 3167
mp 1433 1673 1673
intro 3169
intro 3170
mp 1435 1673 3171
intro 3172
dne 3173
mp 1433 3168 3174
intro 3175
mp 1431 1673 1673
intro 3177
intro 3178
mp 1435 1673 3179
intro 3180
dne 3181
mp 1431 3176 3182
intro 3183
mp 1436 3184 1673
mp 3074 1673 3185
intro 3186
gen 3187
mp 1438 3064 3188
intro 3189
dne 3190
intro 3191
gen 3192
intro 3193
gen 3194
mp 2872 2926 3195
gen 3196
mp 1581 2858 3197
intro 3198
imp 1536 89
imp 3200 1528
imp 1528 3200
imp 3202 89
imp 3201 3203
spec 1253 59 1673
mp 3202 1673 1673
intro 3206
intro 3207
mp 3204 3205 3208
intro 3209
dne 3210
= 1 153
imp 723 3212
= 735 151
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 733 3218
imp 3219 89
imp 729 3220
imp 3221 89
imp 3213 3222
imp 3223 89
imp 3224 747
all 3225
imp 1248 3226
imp 2255 3227
spec 1531 5 1673
spec 3228 1 3229
imp 1541 1513
imp 1513 1541
imp 3232 89
imp 3231 3233
spec 1253 5 1673
mp 3231 1673 1673
intro 3236
intro 3237
mp 3234 3235 3238
intro 3239
dne 3240
mp 1541 3241 1673
mp 1513 3230 3242
spec 1253 1 1673
mp 1249 1673 1673
intro 3245
intro 3246
mp 1252 3244 3247
intro 3248
dne 3249
mp 1246 3250 1673
mp 1248 3243 3251
mp 1528 3211 3252
mp 1536 3253 1673
intro 3254
dne 3255
intro 3256
intro 3257
mp 1543 1673 3258
spec 765 1 1673
mp 761 1673 1673
intro 3261
intro 3262
mp 764 3260 3263
intro 3264
dne 3265
mp 756 3266 1673
= 353 752
imp 3268 89
all 3269
imp 3270 89
= 734 353
imp 3272 89
all 3273
imp 3274 89
imp 3271 3275
imp 3275 3271
imp 3277 89
imp 3276 3278
spec 765 69 1673
mp 3277 1673 1673
intro 3281
intro 3282
mp 3279 3280 3283
intro 3284
dne 3285
* 722 2065
= 3287 69
spec 3273 2065 1673
* 5 117
* 722 3290
= 3291 1
* 17 734
* 117 1592
= 3294 243
refl 3293
law 3296
subst 3295 734 5 1673 3297
+ 2065 2065
= 1 3294
= 3294 1
* 17 752
* 117 1742
= 3303 1
+ 70 70
+ 153 153
= 3306 1
+ 2065 70
+ 3290 153
+ 3290 1
= 3309 3310
= 243 1432
spec 66 17 1673
spec 3312 1 3313
refl 3308
law 3315
subst 3311 70 2065 3314 3316
+ 1 153
= 3306 3318
refl 3305
law 3320
subst 3319 70 2065 3314 3321
subst 3307 3308 3299 3317 3322
* 117 8
+ 153 243
= 3324 3325
* 132 8
+ 807 809
= 3327 3328
all 3329
spec 74 17 1673
spec 3330 1 3331
spec 3326 1 3332
subst 3304 3305 3299 3323 3333
subst 3295 734 752 1821 3297
subst 3301 3302 3299 3334 3335
subst 3300 3293 3299 3336 3297
* 1771 2065
* 1771 3290
= 3339 1
* 51 2065
+ 3341 3341
* 51 3290
+ 3343 3343
= 3344 1
+ 2065 3341
+ 3290 3343
= 3347 3310
spec 56 2065 1673
refl 3346
law 3350
subst 3348 3341 2065 3349 3351
+ 1 3343
= 3344 3353
refl 3342
law 3355
subst 3354 3341 2065 3349 3356
subst 3345 3346 3299 3352 3357
spec 1791 2065 1798
subst 3340 3342 3299 3358 3359
* 1 3290
= 3291 3361
refl 3287
law 3363
subst 3362 722 1771 1817 3364
subst 3292 3338 3299 3360 3365
subst 3292 3299 3293 3337 3366
subst 3292 3293 69 3298 3367
mp 3288 3289 3368
intro 3369
mp 3275 3286 3370
mp 3271 1673 3371
intro 3372
gen 3373
mp 759 3267 3374
intro 3375
dne 3376
intro 3377
mp 1541 1673 1673
mp 756 3378 3379
mp 1536 1673 3380
intro 3381
= 734 17
imp 3383 89
all 3384
imp 3385 89
imp 1540 3386
imp 3386 1540
imp 3388 89
imp 3387 3389
spec 765 5 1673
mp 3387 1673 1673
intro 3392
intro 3393
mp 3390 3391 3394
intro 3395
dne 3396
mp 1540 3397 1673
* 722 64
= 3399 69
spec 3273 64 1673
* 5 17
* 722 3402
= 3403 1
* 734 5
* 1592 17
= 3406 2065
refl 3405
law 3408
subst 3407 734 17 1673 3409
+ 64 64
= 1 3406
= 3406 1
* 752 5
* 1742 1
+ 59 59
= 3415 3416
spec 80 1 1673
spec 79 1 3418
spec 3417 5 3419
subst 3407 734 752 1821 3409
subst 3413 3414 3411 3420 3421
subst 3412 3405 3411 3422 3409
* 1771 64
* 1771 3402
= 3425 1
* 51 64
+ 3427 3427
* 51 3402
+ 3429 3429
= 3430 1
+ 64 3427
+ 3402 3429
+ 3402 1
= 3433 3434
spec 56 64 1673
refl 3432
law 3437
subst 3435 3427 64 3436 3438
+ 1 3429
= 3430 3440
refl 3428
law 3442
subst 3441 3427 64 3436 3443
subst 3431 3432 3411 3439 3444
spec 1791 64 1798
subst 3426 3428 3411 3445 3446
* 1 3402
= 3403 3448
refl 3399
law 3450
subst 3449 722 1771 1817 3451
subst 3404 3424 3411 3447 3452
subst 3404 3411 3405 3423 3453
subst 3404 3405 69 3410 3454
mp 3400 3401 3455
intro 3456
mp 3275 3286 3457
mp 3271 1673 3458
intro 3459
gen 3460
mp 3385 3398 3461
intro 3462
dne 3463
mp 1536 1673 3464
intro 3465
mp 1541 3382 3466
intro 3467
dne 3468
intro 3469
mp 1544 3259 3470
intro 3471
gen 3472
gen 3473
mp 1549 3199 3474
intro 3475
+ 353 1592
+ 51 734
= 3477 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
+ 883 69
+ 51 70
= 3486 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 1260 5
imp 3495 89
all 3496
imp 3497 89
= 1 353
imp 846 3499
= 940 883
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 384 3505
imp 3506 89
imp 230 3507
imp 3508 89
imp 3500 3509
imp 3510 89
imp 3511 747
all 3512
imp 3498 3513
imp 3494 3514
* 369 132
+ 3516 69
= 3517 1211
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
= 1 883
imp 846 3525
= 940 3516
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 384 3531
imp 3532 89
imp 230 3533
imp 3534 89
imp 3526 3535
imp 3536 89
imp 3537 938
all 3538
imp 191 3539
imp 3524 3540
all 3541
spec 1236 59 1673
spec 3542 51 3543
spec 3515 722 3544
+ 883 1592
+ 17 734
= 3546 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
+ 17 1592
+ 2465 734
= 3555 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
refl 59
law 3564
= 3555 3478
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
+ 117 1592
= 3573 3478
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
+ 132 1592
= 3581 3478
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
= 3573 3547
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
+ 2048 734
= 3546 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3595 3603
imp 3588 3604
+ 369 1592
= 3606 3478
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
+ 1483 1592
= 3614 3596
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3595 3621
imp 3613 3622
all 3623
+ 517 1592
+ 132 734
= 3625 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
* 517 117
+ 3634 1592
+ 151 734
= 3635 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3595 3643
imp 3633 3644
all 3645
all 3646
= 3606 3626
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
= 3614 3636
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3595 3661
imp 3654 3662
all 3663
all 3664
all 3665
spec 1498 722 1673
spec 3666 5 3667
spec 3647 51 3668
spec 3624 1 3669
spec 3605 51 3670
= 3606 3547
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
spec 2254 1 1673
mp 1511 3679 1673
= 3555 3626
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
+ 117 734
= 3555 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3595 3695
all 3696
spec 829 722 1673
spec 3697 1 3698
spec 3696 17 3699
+ 369 734
= 3555 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 1965 3708
imp 846 1979
= 940 369
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 384 3715
imp 3716 89
imp 230 3717
imp 3718 89
imp 3710 3719
imp 3720 89
+ 517 243
= 791 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3721 3729
all 3730
spec 962 17 1673
spec 3731 722 3732
spec 3709 1 3733
mp 1511 3734 1673
mp 3687 3700 3735
subst 3678 1 51 3680 3736
mp 3588 1673 3737
intro 3738
gen 3739
mp 1899 1904 3740
intro 3741
dne 3742
mp 3580 3671 3743
imp 746 89
all 3745
spec 972 1 1673
spec 971 722 3747
= 3581 3547
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
spec 1512 1 1673
mp 746 3756 1673
spec 3696 5 3699
imp 1511 3687
+ 369 243
= 791 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 1230 3767
all 3768
spec 962 5 1673
spec 3769 722 3770
spec 3759 1 3771
mp 746 3772 1673
mp 3695 3758 3773
subst 3755 1 51 3757 3774
mp 3580 1673 3775
intro 3776
gen 3777
mp 3746 3748 3778
intro 3779
dne 3780
mp 3572 3744 3781
subst 3563 59 59 3565 3782
subst 3554 2465 51 2476 3783
mp 3485 3545 3784
+ 722 0
= 3786 722
spec 2641 0 1673
= 3786 1
= 1 722
refl 722
law 3791
subst 3790 722 1771 1817 3792
+ 1771 0
add0 1771
law 3795
= 3786 2074
refl 3786
law 3798
subst 3797 722 1771 1817 3799
subst 3789 3794 1771 3796 3800
subst 3789 1771 722 3793 3801
mp 3787 3788 3802
intro 3803
mp 2643 3785 3804
intro 3805
intro 3806
gen 3807
gen 3808
mp 1532 3476 3809
intro 3810
+ 883 1141
= 3812 1485
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
+ 883 1143
= 1484 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
* 517 132
* 524 5
+ 3828 3829
* 524 1
+ 3516 3831
= 3830 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
+ 3516 3829
+ 17 3831
= 3840 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
= 3830 3841
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3848 3855
imp 3839 3856
* 524 369
* 695 5
+ 3858 3859
* 695 1
+ 117 3861
= 3860 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
+ 117 3859
+ 17 3861
= 3870 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
= 3860 3871
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3878 3885
imp 3869 3886
all 3887
* 2161 5
+ 132 3889
* 2161 1
+ 117 3891
= 3890 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
+ 117 3889
+ 17 3891
= 3900 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
= 3890 3901
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3908 3915
imp 3899 3916
all 3917
all 3918
spec 1080 132 1673
spec 3919 153 3920
spec 3888 69 3921
spec 3857 70 3922
+ 517 3829
+ 369 3831
= 3924 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
* 517 17
+ 3933 3829
* 369 17
+ 3935 3831
= 3934 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3932 3943
+ 524 3859
= 3945 3862
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
* 524 17
+ 3953 3859
+ 353 3861
= 3954 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3952 3962
all 3963
+ 151 3889
+ 353 3891
= 3965 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3899 3973
all 3974
all 3975
spec 1456 132 1673
spec 3976 117 3977
spec 3964 17 3978
spec 3944 5 3979
mp 1151 3980 1673
mp 3827 3923 3981
+ 132 3829
+ 117 3831
= 3983 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
+ 1458 3829
+ 1460 3831
= 3992 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 3991 4000
+ 369 3859
= 4002 3862
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
* 17 369
+ 4010 3859
+ 1460 3861
= 4011 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4009 4019
all 4020
+ 1458 3889
+ 1460 3891
= 4022 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3899 4030
all 4031
all 4032
spec 1472 132 1673
spec 4033 5 4034
spec 4021 1 4035
spec 4001 17 4036
mp 1482 4037 1673
mp 3819 3982 4038
intro 4039
intro 4040
gen 4041
gen 4042
gen 4043
gen 4044
gen 4045
mp 1499 3811 4046
intro 4047
* 117 369
+ 4049 1141
* 117 132
+ 4051 1143
= 4050 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
* 132 517
+ 4060 3829
* 132 369
+ 4062 3831
= 4061 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
* 517 353
+ 4049 4071
= 4072 4052
imp 4073 89
all 4074
imp 4075 89
spec 4068 69 1673
* 369 69
+ 1458 4078
* 369 70
+ 1460 4080
= 4079 4081
spec 4074 70 1673
= 4072 1
* 17 991
+ 369 3933
* 117 4086
= 4087 1
* 17 992
+ 132 1141
* 117 4090
= 4091 1
* 1 4010
+ 4093 1460
* 517 153
+ 4051 4095
= 1 4096
= 4096 1
+ 1460 4093
+ 4051 1
+ 1 4051
= 4100 4101
spec 15 1460 1673
spec 4102 4093 4103
= 4096 4100
= 4095 1
* 369 2065
* 517 3290
= 4108 1
* 1 3935
* 5 3634
= 4111 59
* 1 517
= 1143 4113
spec 66 369 1673
spec 4114 17 4115
refl 4110
law 4117
subst 4112 3935 4010 4116 4118
* 3051 17
* 1280 1
* 5 1143
= 4121 4122
spec 86 1 1673
spec 85 369 4124
spec 4123 17 4125
* 982 17
* 1141 117
= 4128 1432
spec 4114 1 4115
refl 4127
law 4131
subst 4129 982 3051 4130 4132
= 1 4128
* 1141 1
* 517 59
= 4135 4136
* 3829 1
* 524 59
= 4138 4139
all 4140
spec 86 369 1673
spec 4141 1 4142
spec 4137 17 4143
subst 4134 4127 4107 4144 4132
subst 4109 4127 4120 4133 4145
subst 4109 4120 4110 4126 4146
subst 4109 4110 4093 4119 4147
= 4095 1143
refl 4080
law 4150
subst 4149 70 2065 3314 4151
subst 4106 4107 4093 4148 4152
refl 4081
law 4154
subst 4105 4080 4093 4153 4155
subst 4098 4099 4094 4104 4156
subst 4097 4081 4094 4157 4155
+ 3051 117
* 17 4159
+ 1280 132
* 117 4161
= 4162 1
* 17 3051
+ 4164 1460
* 117 1280
+ 4166 4051
= 4167 4101
= 4166 1
* 2065 369
* 3290 1
* 5 243
= 4171 4172
spec 85 17 4124
spec 4173 369 4174
* 70 369
* 153 517
= 4177 4113
refl 4176
law 4179
subst 4178 70 2065 3314 4180
= 1 4177
* 153 1
* 117 59
= 4183 4184
* 807 1
* 132 59
= 4186 4187
all 4188
spec 86 17 1673
spec 4189 1 4190
spec 4185 369 4191
subst 4182 4176 4164 4192 4180
subst 4169 4176 4170 4181 4193
subst 4169 4170 4093 4175 4194
refl 4165
law 4196
subst 4168 4164 4093 4195 4197
+ 1280 1
* 117 4199
+ 4166 243
= 4200 4201
spec 3330 3051 3331
spec 4202 117 4203
subst 4163 4165 4094 4198 4204
= 4091 243
= 4090 1
+ 117 3051
+ 1 132
= 133 4209
spec 15 117 1673
spec 4210 3051 4211
= 4090 133
refl 992
law 4214
subst 4213 982 3051 4130 4215
subst 4207 4208 4159 4212 4216
refl 4089
law 4218
subst 4206 992 4159 4217 4219
subst 4092 4160 4094 4205 4220
subst 4092 4094 4081 4158 4221
= 4087 243
refl 4085
law 4224
subst 4223 991 992 1673 4225
subst 4088 4089 4081 4222 4226
* 5 4010
+ 4228 1458
= 1 4087
* 5 369
+ 4231 132
* 17 4232
* 17 517
+ 4234 369
* 117 4235
= 4236 1
* 17 4231
+ 4238 1458
* 117 4234
+ 4240 4049
+ 1 4049
= 4241 4242
= 4240 1
* 3402 369
* 1460 1
* 17 243
= 4246 4247
all 4185
spec 86 5 1673
spec 4249 17 4250
spec 4248 369 4251
* 69 369
* 353 517
= 4254 4113
spec 3312 5 3313
refl 4253
law 4257
subst 4255 69 3402 4256 4258
= 1 4254
* 353 1
* 117 70
= 4261 4262
spec 4189 5 4190
spec 4263 369 4264
subst 4260 4253 4238 4265 4258
subst 4244 4253 4245 4259 4266
subst 4244 4245 4228 4252 4267
refl 4239
law 4269
subst 4243 4238 4228 4268 4270
+ 4234 1
* 117 4272
+ 4240 243
= 4273 4274
spec 3330 4231 3331
spec 4275 132 4276
subst 4237 4239 4229 4271 4277
= 4086 1
+ 132 4231
+ 369 1
+ 1 369
= 4281 4282
spec 15 132 1673
spec 4283 4231 4284
= 4086 4281
spec 4114 5 4115
refl 991
law 4288
subst 4286 979 4231 4287 4289
subst 4279 4280 4232 4285 4290
subst 4223 991 4232 4291 4225
subst 4088 4233 4229 4278 4292
subst 4230 4085 4229 4293 4225
+ 1458 4228
+ 4049 1
= 4296 4242
spec 15 1458 1673
spec 4297 4228 4298
= 4072 4296
= 4071 1
* 369 3402
* 517 1460
= 4303 1
* 5 3935
* 17 3634
= 4306 70
refl 4305
law 4308
subst 4307 3935 4010 4116 4309
* 4231 17
* 4234 1
* 17 1143
= 4312 4313
spec 4249 369 4250
spec 4314 17 4315
* 979 17
* 3933 117
= 4318 1432
refl 4317
law 4320
subst 4319 979 4231 4287 4321
= 1 4318
* 3933 1
* 517 70
= 4324 4325
spec 4141 5 4142
spec 4326 17 4327
subst 4323 4317 4302 4328 4321
subst 4304 4317 4311 4322 4329
subst 4304 4311 4305 4316 4330
subst 4304 4305 4228 4310 4331
= 4071 1143
refl 4078
law 4334
subst 4333 69 3402 4256 4335
subst 4301 4302 4228 4332 4336
refl 4079
law 4338
subst 4300 4078 4228 4337 4339
subst 4084 4295 4229 4299 4340
subst 4084 4229 4085 4294 4341
subst 4084 4085 4081 4227 4342
mp 4082 4083 4343
intro 4344
mp 4076 4077 4345
intro 4346
mp 4070 1673 4347
intro 4348
gen 4349
mp 995 1673 4350
intro 4351
dne 4352
mp 4059 1673 4353
intro 4354
gen 4355
mp 998 1673 4356
intro 4357
dne 4358
intro 4359
gen 4360
gen 4361
gen 4362
gen 4363
mp 1473 4048 4364
intro 4365
+ 1483 4071
= 4367 3820
imp 4368 89
all 4369
imp 4370 89
spec 3837 69 1673
+ 151 4078
+ 353 4080
= 4373 4374
spec 4369 70 1673
= 4367 1
* 991 17
* 4086 117
= 4379 1
* 992 17
* 4090 117
= 4382 1
+ 883 4095
= 1 4384
= 4384 1
+ 1 4095
= 4384 4387
= 809 2997
spec 66 117 1673
spec 4389 17 4390
refl 4374
law 4392
subst 4388 353 1460 4391 4393
subst 4386 4081 4099 4156 4394
subst 4386 4099 4094 4104 4395
subst 4385 4374 4094 4396 4393
* 4159 17
* 4161 117
= 4399 1
+ 4120 353
* 1280 117
+ 4402 883
= 4403 1
+ 4093 353
* 117 517
* 5 4406
+ 4407 883
+ 4407 1
= 4408 4409
refl 4405
law 4411
subst 4410 353 1460 4391 4412
+ 1 883
= 4403 4414
= 4402 1
subst 4416 4110 4093 4119 4126
refl 4401
law 4418
subst 4415 4120 4093 4417 4419
subst 4404 4405 4094 4413 4420
* 4161 1
+ 4121 809
= 4422 4423
* 17 524
+ 4425 5
* 4426 1
* 4425 1
+ 4428 59
= 4427 4429
all 4430
spec 80 3051 1673
spec 4431 117 4432
spec 4424 17 4433
subst 4400 4401 4094 4421 4434
= 4382 1432
refl 4381
law 4437
subst 4436 992 4159 4217 4438
subst 4383 4398 4094 4435 4439
subst 4383 4094 4374 4397 4440
= 4379 1432
refl 4378
law 4443
subst 4442 991 992 1673 4444
subst 4380 4381 4374 4441 4445
= 1 4379
* 4232 17
* 4235 117
= 4449 1
+ 4311 151
* 4234 117
+ 4452 1483
= 4453 1
+ 4228 151
* 17 4406
+ 4456 1483
+ 4456 1
= 4457 4458
= 982 3051
spec 66 132 1673
spec 4460 17 4461
refl 4455
law 4463
subst 4459 151 1458 4462 4464
+ 1 1483
= 4453 4466
= 4452 1
subst 4468 4305 4228 4310 4316
refl 4451
law 4470
subst 4467 4311 4228 4469 4471
subst 4454 4455 4229 4465 4472
* 4235 1
+ 4312 982
= 4474 4475
* 117 524
+ 4477 5
* 4478 1
* 4477 1
+ 4480 59
= 4479 4481
all 4482
spec 80 4231 1673
spec 4483 132 4484
spec 4476 17 4485
subst 4450 4451 4229 4473 4486
subst 4442 991 4232 4291 4444
subst 4380 4448 4229 4487 4488
subst 4447 4378 4229 4489 4444
+ 1 4071
= 4367 4491
refl 4373
law 4493
subst 4492 151 1458 4462 4494
subst 4377 4079 4295 4340 4495
subst 4377 4295 4229 4299 4496
subst 4377 4229 4378 4490 4497
subst 4377 4378 4374 4446 4498
mp 4375 4376 4499
intro 4500
mp 4371 4372 4501
intro 4502
mp 3839 1673 4503
intro 4504
gen 4505
mp 995 1673 4506
intro 4507
dne 4508
mp 3827 1673 4509
intro 4510
gen 4511
mp 998 1673 4512
intro 4513
dne 4514
intro 4515
gen 4516
gen 4517
gen 4518
gen 4519
mp 1457 4366 4520
intro 4521
= 17 2997
imp 4523 89
imp 2996 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
= 174 2161
imp 4530 89
all 4531
imp 4532 89
imp 4533 3036
all 4534
all 4535
* 2927 5
s 4537
= 670 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 117
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
imp 4551 89
imp 4536 4552
imp 4553 89
imp 4554 89
imp 1275 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
= 117 3051
imp 4564 89
imp 4563 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
* 568 17
s 4571
= 7 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 5
= 117 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
all 4586
= 369 323
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 312 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
all 4597
spec 340 5 1673
spec 4598 1 4599
spec 338 117 4600
= 174 3020
imp 4602 89
all 4603
imp 4604 89
v n11
* 5 4606
s 4607
+ 4608 1
= 4609 1285
imp 4610 89
all 4611
imp 4612 89
+ 1290 4607
= 132 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4613 4619
imp 4620 89
imp 330 4621
imp 4605 4622
all 4623
all 4624
s 695
* 4626 5
s 4627
= 670 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 117
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 89
imp 4625 4642
imp 4643 89
imp 4644 89
imp 1275 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
= 132 4113
imp 4654 89
imp 4653 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
spec 4658 1 1673
= 132 1268
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 1266 4666
imp 4667 89
= 517 323
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 312 4673
imp 4674 89
= 517 2169
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 2168 4680
imp 4681 89
imp 4675 4682
imp 2966 4683
all 4684
all 4685
= 174 2971
imp 4687 89
all 4688
imp 4689 89
+ 2976 17
= 132 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4690 4696
imp 4697 89
imp 4698 89
imp 4686 4699
imp 4700 89
imp 4701 89
imp 4668 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
spec 4561 17 1673
s 2048
= 1260 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 51
= 117 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
= 369 648
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 646 4727
imp 4728 89
* 1283 132
s 4730
= 1388 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 1386
= 369 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
imp 4729 4744
imp 1385 4745
all 4746
all 4747
imp 4748 4586
imp 4749 89
imp 4750 89
imp 4722 4751
imp 4752 89
spec 4705 5 1673
mp 4722 1673 1673
= 670 4626
imp 4756 89
all 4757
imp 4758 89
= 7 389
imp 4760 89
all 4761
imp 4762 89
* 1 389
+ 4764 5
= 517 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
s 288
* 4773 369
s 4774
= 2164 4775
imp 4776 89
all 4777
imp 4778 89
* 1 4775
+ 4780 2162
= 517 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4779 4786
imp 4787 89
imp 4772 4788
imp 4759 4789
s 2161
= 174 4791
imp 4792 89
all 4793
imp 4794 89
* 1283 517
s 4796
= 3023 4797
imp 4798 89
all 4799
imp 4800 89
* 1 4797
+ 4802 3021
= 524 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4801 4808
imp 4809 89
imp 533 4810
imp 4795 4811
all 4812
spec 4813 5 1673
spec 4790 1 4814
+ 524 1
= 4816 2927
imp 4817 89
all 4818
imp 4819 89
= 670 695
imp 4821 89
all 4822
imp 4823 89
+ 695 1
= 4825 5
imp 4826 89
all 4827
imp 4828 89
imp 4829 2647
imp 4824 4830
= 567 17
imp 4832 89
all 4833
imp 4834 89
= 567 5
imp 4836 89
all 4837
imp 4838 89
imp 113 4839
imp 4835 4840
all 4841
spec 130 6 1673
spec 4842 517 4843
spec 4831 1330 4844
mp 1385 4845 1673
spec 107 517 1673
mp 4820 4846 4847
mp 2931 4815 4848
mp 4729 4849 1673
intro 4850
intro 4851
gen 4852
gen 4853
mp 4748 1673 4854
mp 4585 4855 1673
intro 4856
mp 4750 4755 4857
intro 4858
mp 4753 4754 4859
intro 4860
mp 4707 4708 4861
intro 4862
mp 4563 1673 4863
* 2935 17
s 4865
= 1282 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 1280
= 117 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
= 567 4866
imp 4880 89
all 4881
imp 4882 89
+ 4871 132
= 117 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4883 4889
imp 4890 89
+ 568 1
s 1330
* 4893 117
s 4894
= 4892 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 369
= 132 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
= 7 4895
imp 4909 89
all 4910
imp 4911 89
+ 4900 5
= 132 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
= 132 1
imp 4920 4921
imp 4908 4922
s 2927
* 4924 132
s 4925
= 174 4926
imp 4927 89
all 4928
imp 4929 89
* 1 4926
+ 4931 17
= 369 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4930 4937
imp 4938 89
= 7 4926
imp 4940 89
all 4941
imp 4942 89
+ 4931 5
= 369 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 4951 109
imp 4939 4952
all 4953
= 174 389
imp 4955 89
all 4956
imp 4957 89
+ 4764 17
= 517 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4772 109
imp 4966 4967
all 4968
all 4969
= 524 467
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 465 4975
imp 4976 89
= 524 622
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 621 4982
imp 4983 89
imp 4984 109
imp 4977 4985
all 4986
all 4987
all 4988
spec 635 17 1673
spec 4989 5 4990
spec 4970 566 4991
spec 4954 117 4992
spec 4923 3051 4993
mp 4891 4994 1673
= 4892 568
imp 4996 89
all 4997
imp 4998 89
+ 1330 1
= 5000 1330
imp 5001 89
all 5002
imp 5003 89
* 1330 117
s 5005
= 7 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 5
= 132 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
= 1337 4895
imp 5020 89
all 5021
imp 5022 89
+ 4900 1335
= 132 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 5019 5031
imp 5004 5032
imp 2931 4745
all 5034
spec 5035 132 1673
spec 5033 1 5036
spec 97 566 1673
mp 4999 5037 5038
mp 4585 5039 1673
mp 4879 4995 5040
mp 4564 4864 5041
intro 5042
mp 4567 4661 5043
intro 5044
mp 4660 1673 5045
intro 5046
gen 5047
mp 4587 4601 5048
intro 5049
dne 5050
intro 5051
mp 1369 1673 1673
intro 5053
intro 5054
mp 1371 1673 5055
intro 5056
dne 5057
mp 1369 5052 5058
intro 5059
mp 1353 1673 1673
intro 5061
intro 5062
mp 1371 1673 5063
intro 5064
dne 5065
mp 1353 5060 5066
intro 5067
mp 1372 1673 1673
intro 5069
intro 5070
mp 1374 1673 5071
intro 5072
dne 5073
mp 1372 5068 5074
intro 5075
mp 1275 1673 1673
intro 5077
intro 5078
mp 1374 1673 5079
intro 5080
dne 5081
mp 1275 5076 5082
intro 5083
mp 1375 5084 1673
mp 4570 1673 5085
intro 5086
gen 5087
mp 1377 1673 5088
intro 5089
dne 5090
mp 4529 1673 5091
intro 5092
gen 5093
mp 1380 1673 5094
intro 5095
dne 5096
intro 5097
gen 5098
gen 5099
gen 5100
mp 1443 4522 5101
intro 5102
= 5 51
= 17 51
= 567 4709
imp 5106 89
all 5107
imp 5108 89
+ 4714 132
= 117 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
= 7 4709
imp 5118 89
all 5119
imp 5120 89
+ 4714 5
= 117 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 5129 1916
imp 5117 5130
* 51 117
s 5132
= 174 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 17
= 132 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
= 7 5133
imp 5147 89
all 5148
imp 5149 89
+ 5138 5
= 132 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
imp 5158 109
imp 5146 5159
all 5160
= 517 467
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 465 5166
imp 5167 89
= 517 622
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 621 5173
imp 5174 89
imp 5175 109
imp 5168 5176
all 5177
all 5178
all 5179
spec 635 5 1673
spec 5180 1 5181
spec 633 0 5182
spec 5161 17 5183
spec 5131 51 5184
mp 1314 5185 1673
mp 1275 5186 1673
intro 5187
mp 1314 1673 1673
intro 5189
intro 5190
mp 1316 1673 5191
intro 5192
dne 5193
mp 1314 5188 5194
intro 5195
mp 1302 1673 1673
intro 5197
intro 5198
mp 1316 1673 5199
intro 5200
dne 5201
mp 1302 5196 5202
intro 5203
mp 1317 1673 1673
intro 5205
intro 5206
mp 1319 1673 5207
intro 5208
dne 5209
mp 1317 5204 5210
intro 5211
mp 1319 1673 5079
intro 5213
dne 5214
mp 1275 5212 5215
intro 5216
mp 1320 5217 1673
mp 5105 1673 5218
intro 5219
gen 5220
mp 1322 1673 5221
intro 5222
dne 5223
mp 5104 1673 5224
intro 5225
gen 5226
mp 1325 1673 5227
intro 5228
dne 5229
intro 5230
gen 5231
gen 5232
mp 1329 5103 5233
intro 5234
imp 723 747
= 735 51
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 733 5241
imp 5242 89
imp 729 5243
imp 5244 89
imp 5236 5245
imp 5246 89
imp 5247 747
all 5248
imp 1259 5249
imp 5249 1259
imp 5251 89
imp 5250 5252
spec 1253 51 1673
mp 5251 1673 1673
intro 5255
intro 5256
mp 5253 5254 5257
intro 5258
dne 5259
+ 51 1592
= 5261 3478
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
+ 51 69
= 5269 3487
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 846 747
= 940 51
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 384 5282
imp 5283 89
imp 230 5284
imp 5285 89
imp 5277 5286
imp 5287 89
imp 5288 747
all 5289
imp 3498 5290
imp 5276 5291
= 5269 1211
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5288 938
all 5300
imp 191 5301
imp 5299 5302
all 5303
spec 1236 51 1673
spec 5304 51 5305
spec 5292 722 5306
= 3555 3547
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
spec 1090 722 1673
spec 5314 51 5315
mp 5268 5307 5316
mp 2643 5317 3804
mp 5249 5260 5318
mp 1259 5235 5319
intro 5320
imp 1511 748
spec 750 5 1673
spec 5322 1 5323
mp 746 5324 1673
mp 3388 1673 1673
intro 5326
intro 5327
mp 3390 3391 5328
intro 5329
dne 5330
imp 196 3386
imp 3386 196
imp 5333 89
imp 5332 5334
= 734 117
imp 5336 89
all 5337
imp 5338 89
imp 196 5339
imp 5339 196
imp 5341 89
imp 5340 5342
imp 5343 89
imp 1511 5344
= 70 132
imp 5346 89
all 5347
imp 5348 89
imp 196 5349
imp 5349 196
imp 5351 89
imp 5350 5352
imp 5353 89
imp 1230 5354
all 5355
spec 1208 5 1673
spec 5356 722 5357
spec 5345 1 5358
mp 746 5359 1673
mp 5332 1673 1673
intro 5361
intro 5362
mp 5335 5360 5363
intro 5364
dne 5365
mp 196 5366 1673
mp 3386 5331 5367
mp 1540 1673 5368
intro 5369
mp 197 5325 5370
intro 5371
gen 5372
intro 5373
mp 1249 1673 5374
= 0 51
= 221 51
imp 5377 89
all 5378
imp 5379 89
spec 3137 51 3138
spec 225 0 1673
mp 5380 5381 5382
imp 1511 196
all 5384
imp 1540 5385
imp 5385 1540
imp 5387 89
imp 5386 5388
spec 1244 5 1673
mp 5386 1673 1673
intro 5391
intro 5392
mp 5389 5390 5393
intro 5394
dne 5395
mp 1540 5396 1673
spec 5384 1 5397
mp 746 5398 1673
subst 724 1 0 5399 1921
subst 3135 1 51 3757 5400
mp 5376 5383 5401
mp 89 1673 5402
intro 5403
gen 5404
mp 3746 3748 5405
intro 5406
dne 5407
intro 5408
intro 5409
mp 1250 5375 5410
intro 5411
gen 5412
mp 1254 5321 5413
intro 5414
+ 0 734
= 3555 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
+ 117 69
+ 0 70
= 5424 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 951 196
all 5433
imp 234 5434
imp 5432 5435
spec 1236 1 1673
spec 1235 0 5437
spec 5436 722 5438
imp 760 5423
spec 1011 722 1673
spec 5440 1 5441
mp 760 5442 3267
mp 5423 5439 5443
= 1771 722
spec 727 51 1673
mp 5445 5446 3793
intro 5447
mp 729 5444 5448
intro 5449
mp 1240 1673 5450
mp 762 1673 1673
intro 5452
intro 5453
mp 764 3260 5454
intro 5455
dne 5456
imp 5423 760
spec 805 722 1673
spec 5458 1 5459
= 3573 5416
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
spec 5384 1 1673
mp 746 5468 1673
subst 3755 1 0 5469 3774
mp 5467 1673 5470
intro 5471
gen 5472
mp 3746 3748 5473
intro 5474
dne 5475
mp 5423 5460 5476
mp 760 5457 5477
intro 5478
mp 1241 5451 5479
intro 5480
gen 5481
mp 1245 5415 5482
intro 5483
= 670 17
imp 5485 89
all 5486
imp 5487 89
= 174 132
imp 5489 89
all 5490
imp 5491 89
imp 851 109
imp 5492 5493
imp 1068 5494
all 5495
spec 1058 5 1673
spec 5496 1 5497
spec 1056 17 5498
+ 369 153
= 5500 952
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
+ 517 809
= 808 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
+ 517 807
= 5516 810
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 817
imp 5515 5524
+ 117 1143
= 4090 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
= 4090 1475
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 1482 5540
imp 5533 5541
all 5542
all 5543
spec 1080 5 1673
spec 5544 1 5545
spec 1078 117 5546
spec 5525 17 5547
imp 845 1979
= 913 369
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 428 5554
imp 5555 89
imp 498 5556
imp 5557 89
imp 5549 5558
imp 5559 89
= 818 5508
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5560 5567
imp 846 2007
= 940 517
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 384 5574
imp 5575 89
imp 230 5576
imp 5577 89
imp 5569 5578
imp 5579 89
+ 524 243
= 791 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5580 5588
all 5589
spec 962 117 1673
spec 5590 5 5591
spec 5568 1 5592
mp 1230 5593 1673
mp 3767 5548 5594
mp 5507 5595 1673
mp 959 5499 5596
mp 1227 1673 1673
intro 5598
intro 5599
mp 1229 1673 5600
intro 5601
dne 5602
= 221 566
imp 5604 89
all 5605
imp 5606 89
imp 4839 234
imp 5607 5608
imp 113 234
imp 230 5610
all 5611
spec 130 51 1673
spec 5612 173 5613
spec 5609 5 5614
= 2 117
imp 5616 89
all 5617
imp 5618 89
imp 102 225
spec 180 0 1673
spec 5620 17 5621
spec 102 17 1673
mp 5619 5622 5623
mp 3134 5615 5624
mp 5488 5625 1673
mp 230 5603 5626
mp 384 1673 1673
intro 5628
intro 5629
mp 1225 5627 5630
intro 5631
dne 5632
mp 384 5597 5633
mp 5488 5634 1673
intro 5635
gen 5636
intro 5637
intro 5638
gen 5639
gen 5640
gen 5641
mp 1237 5484 5642
intro 5643
+ 132 153
= 5645 792
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
+ 0 809
= 818 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 780
spec 805 5 1673
spec 5661 17 5662
+ 369 807
= 5664 810
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
+ 17 979
= 5672 992
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 1068 5679
all 5680
spec 829 5 1673
spec 5681 1 5682
spec 827 17 5683
+ 369 809
= 818 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 924 5692
spec 3731 5 3732
spec 5693 1 5694
mp 951 5695 1673
mp 959 5684 5696
subst 5671 1 0 1673 5697
mp 5652 5663 5698
intro 5699
mp 1201 1673 5700
imp 845 196
= 913 0
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 428 5707
imp 5708 89
imp 498 5709
imp 5710 89
imp 5702 5711
imp 5712 89
imp 5713 89
all 5714
imp 1193 89
all 5716
imp 5717 89
spec 972 0 1673
spec 5718 5 5719
imp 3098 196
+ 809 5
= 5722 0
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 851 5727
imp 5728 89
imp 364 5729
imp 5730 89
imp 5721 5731
imp 5732 89
imp 5733 196
spec 1195 17 1673
spec 5734 1 5735
mp 5713 5736 1673
= 5664 5653
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 109
imp 109 5744
imp 5746 89
imp 5745 5747
= 17 132
imp 3098 5749
= 670 132
imp 5751 89
all 5752
imp 5753 89
+ 809 117
= 5755 369
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 364 5762
imp 5763 89
imp 5750 5764
imp 5765 89
+ 517 979
+ 0 982
= 5767 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 899
imp 899 5775
imp 5777 89
imp 5776 5778
imp 5779 89
imp 5733 5780
imp 5766 5781
= 5 369
imp 1109 5783
= 1116 517
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 516 5789
imp 5790 89
imp 1115 5791
imp 5792 89
imp 5784 5793
imp 5794 89
imp 1109 196
= 1129 0
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 892 5801
imp 5802 89
imp 1115 5803
imp 5804 89
imp 5796 5805
imp 5806 89
+ 524 1141
+ 0 1143
= 5808 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 109
imp 109 5816
imp 5818 89
imp 5817 5819
imp 5820 89
imp 5807 5821
imp 5795 5822
all 5823
= 369 0
= 5 517
imp 5825 5826
= 221 517
imp 5828 89
all 5829
imp 5830 89
+ 1143 17
= 5832 524
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 688 5837
imp 5838 89
imp 5831 5839
imp 5840 89
imp 5827 5841
imp 5842 89
imp 5825 938
= 7 517
imp 5845 89
all 5846
imp 5847 89
+ 1143 5
= 5849 117
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5831 5856
imp 5857 89
imp 5844 5858
imp 5859 89
+ 695 3829
+ 132 3831
= 5861 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 109
imp 109 5869
imp 5871 89
imp 5870 5872
imp 5873 89
imp 5860 5874
imp 5843 5875
all 5876
all 5877
= 517 0
imp 5879 1110
= 221 524
imp 5881 89
all 5882
imp 5883 89
+ 3831 17
= 5885 132
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 1385 5890
imp 5891 89
imp 5884 5892
imp 5893 89
imp 5880 5894
imp 5895 89
imp 5879 938
= 7 524
imp 5898 89
all 5899
imp 5900 89
+ 3831 5
= 5902 117
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5901 5907
imp 5908 89
imp 5884 5909
imp 5910 89
imp 5897 5911
imp 5912 89
+ 132 3861
= 4002 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 109
imp 109 5921
imp 5923 89
imp 5922 5924
imp 5925 89
imp 5913 5926
imp 5896 5927
all 5928
all 5929
all 5930
spec 1162 17 1673
spec 5931 117 5932
spec 5878 0 5933
spec 5824 5 5934
spec 5782 1 5935
mp 1176 5936 1673
mp 5713 5937 1673
mp 5745 1673 1673
intro 5939
intro 5940
mp 5748 5938 5941
intro 5942
dne 5943
= 243 132
imp 5945 89
all 5946
imp 5947 89
= 809 5
imp 5949 89
all 5950
imp 5951 89
= 5672 5768
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5952 5959
spec 1011 17 1673
spec 5960 117 5961
mp 5948 5962 1673
mp 5744 5944 5963
subst 899 1 0 5737 5964
mp 846 1673 5965
intro 5966
gen 5967
mp 5715 5720 5968
intro 5969
dne 5970
intro 5971
mp 1202 5701 5972
intro 5973
intro 5974
gen 5975
gen 5976
gen 5977
mp 1209 5644 5978
intro 5979
imp 846 2873
+ 70 0
= 5982 0
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 230 5987
imp 5988 89
imp 230 5989
imp 5990 89
imp 5981 5991
imp 5992 89
= 1165 0
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 1053 5998
imp 5999 89
imp 498 6000
imp 6001 89
imp 847 6002
imp 6003 89
imp 5713 109
imp 6004 6005
imp 3098 846
+ 809 17
= 6008 0
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 5492 6013
imp 6014 89
imp 364 6015
imp 6016 89
imp 6007 6017
imp 6018 89
imp 5733 109
imp 6019 6020
all 6021
all 6006
all 6023
spec 1181 0 1673
spec 6024 5 6025
spec 6022 1 6026
spec 6006 0 6027
mp 1193 6028 1673
intro 2917
mp 5981 1673 6030
mp 230 1673 1673
* 5 0
+ 6033 0
= 6034 0
spec 5984 0 1673
* 17 0
+ 6037 0
= 6038 1
+ 0 0
add0 0
law 6041
= 6038 2074
mul0 5
law 6044
refl 6034
law 6046
subst 6043 6033 0 6045 6047
subst 6039 6040 0 6042 6048
mp 6035 6036 6049
intro 6050
mp 5986 6032 6051
intro 6052
intro 6053
mp 5990 6031 6054
intro 6055
mp 5993 6029 6056
intro 6057
gen 6058
gen 6059
mp 1196 5980 6060
intro 6061
imp 5754 1167
imp 6063 89
= 6008 369
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 5492 6069
imp 6070 89
= 117 17
imp 882 6066
imp 6073 89
imp 6072 89
imp 109 6075
= 567 369
imp 6077 89
all 6078
imp 6079 89
+ 807 117
= 6081 369
imp 6082 89
imp 6080 6083
imp 6084 89
= 4892 517
imp 6086 89
all 6087
imp 6088 89
+ 3935 132
= 6090 517
imp 6091 89
imp 6089 6092
imp 6093 89
+ 979 1
= 6095 517
imp 6096 89
imp 5848 6097
imp 6098 89
imp 4921 89
imp 37 6100
imp 6101 89
imp 6099 6102
imp 6094 6103
= 5000 524
imp 6105 89
all 6106
imp 6107 89
+ 3634 369
= 6109 524
imp 6110 89
imp 6108 6111
imp 6112 89
+ 1141 1
= 6114 524
imp 6115 89
imp 5901 6116
imp 6117 89
= 369 1
imp 6119 89
imp 898 6120
imp 6121 89
imp 6118 6122
imp 6113 6123
all 6124
* 524 132
+ 6126 17
= 6127 695
imp 6128 89
imp 4824 6129
imp 6130 89
= 7 695
imp 6132 89
all 6133
imp 6134 89
+ 3829 1
= 6136 695
imp 6137 89
imp 6135 6138
imp 6139 89
= 132 5
imp 6141 900
imp 6142 89
imp 6140 6143
imp 6131 6144
all 6145
all 6146
= 670 2161
imp 6148 89
all 6149
imp 6150 89
* 695 117
+ 6152 17
= 6153 2161
imp 6154 89
imp 6151 6155
imp 6156 89
= 7 2161
imp 6158 89
all 6159
imp 6160 89
+ 3859 1
= 6162 2161
imp 6163 89
imp 6161 6164
imp 6165 89
imp 6166 902
imp 6157 6167
all 6168
all 6169
all 6170
= 884 3020
imp 6172 89
imp 882 6173
imp 6174 89
= 893 3020
imp 6176 89
imp 892 6177
imp 6178 89
imp 6179 902
imp 6175 6180
all 6181
all 6182
all 6183
all 6184
spec 909 369 1673
spec 6185 132 6186
spec 6171 5 6187
spec 6147 117 6188
spec 6125 1 6189
spec 6104 17 6190
mp 6085 6191 1673
mp 6074 6192 1673
mp 6072 1673 1673
intro 6194
intro 6195
mp 6076 6193 6196
intro 6197
dne 6198
intro 6199
mp 882 1673 1673
mp 6065 6201 1673
intro 6202
mp 6074 6200 6203
mp 6072 1673 6204
intro 6205
gen 6206
mp 6067 1673 6207
intro 6208
dne 6209
intro 6210
mp 6068 1673 1673
intro 6212
intro 6213
mp 6070 1673 6214
intro 6215
dne 6216
mp 6068 6211 6217
intro 6218
mp 5492 1673 1673
intro 6220
intro 6221
mp 6070 1673 6222
intro 6223
dne 6224
mp 5492 6219 6225
intro 6226
= 5 132
imp 3098 6228
imp 364 6071
imp 6230 89
imp 6229 6231
mp 6230 1673 1673
intro 6233
intro 6234
mp 6232 1673 6235
intro 6236
dne 6237
= 0 117
imp 6239 89
= 2 132
imp 6241 89
all 6242
imp 6243 89
imp 3136 234
imp 102 6245
spec 215 0 1673
spec 6246 117 6247
spec 102 117 1673
mp 6244 6248 6249
subst 196 0 117 1673 2917
mp 3098 1673 6251
intro 6252
mp 6240 6250 6253
mp 364 6238 6254
mp 6071 6227 6255
intro 6256
mp 5754 1673 1673
mp 1166 6258 1673
intro 6259
mp 6064 6257 6260
mp 37 1673 6261
intro 6262
gen 6263
mp 1168 1673 6264
intro 6265
dne 6266
intro 6267
mp 1169 1673 1673
intro 6269
intro 6270
mp 1171 1673 6271
intro 6272
dne 6273
mp 1169 6268 6274
intro 6275
mp 1053 1673 1673
intro 6277
intro 6278
mp 1171 1673 6279
intro 6280
dne 6281
mp 1053 6276 6282
intro 6283
mp 1173 1673 1673
intro 6285
intro 6286
mp 1175 1673 6287
intro 6288
dne 6289
= 0 17
imp 6291 89
spec 6246 17 6247
mp 5619 6293 5623
subst 196 0 17 1673 2917
mp 845 1673 6295
intro 6296
mp 6292 6294 6297
mp 498 6290 6298
mp 1172 6284 6299
mp 109 1673 6300
intro 6301
mp 912 1673 1673
intro 6303
intro 6304
mp 923 1673 6305
intro 6306
dne 6307
mp 845 6308 1673
subst 724 1 117 6309 1921
mp 1164 1673 1673
intro 6311
intro 6312
mp 1175 1673 6313
intro 6314
dne 6315
mp 845 6316 1673
subst 899 117 1 6310 6317
mp 109 1673 6318
intro 6319
mp 2149 6302 6320
intro 6321
dne 6322
intro 6323
intro 6324
gen 6325
gen 6326
gen 6327
gen 6328
mp 1182 6062 6329
intro 6330
imp 1109 89
= 3983 3841
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
= 670 517
imp 6340 89
all 6341
imp 6342 89
imp 5848 899
imp 6343 6344
imp 6339 6345
imp 5901 109
imp 1385 6347
imp 3878 6348
all 6349
spec 1058 132 1673
spec 6350 5 6351
spec 6346 1 6352
= 1142 1475
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
+ 369 1143
= 1474 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
+ 517 3831
= 3983 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
= 3924 3841
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 6339
imp 6376 6384
= 4002 3871
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 3878 6392
imp 4009 6393
all 6394
spec 3919 5 3920
spec 6395 117 6396
spec 6385 1 6397
imp 5825 1979
= 5849 369
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 5848 6404
imp 6405 89
imp 5831 6406
imp 6407 89
imp 6399 6408
imp 6409 89
+ 17 3829
= 6411 6369
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6410 6418
spec 5590 132 5591
spec 6419 5 6420
mp 1127 6421 1673
mp 6368 6398 6422
+ 369 3829
= 6424 3841
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 6383
imp 3932 6432
= 3945 3871
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 3878 6440
imp 3952 6441
all 6442
spec 3919 117 3920
spec 6443 17 6444
spec 6433 1 6445
mp 1151 6446 1673
+ 17 1141
= 6448 1144
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
+ 117 3829
= 6456 3841
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
= 6411 3984
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6463 6470
+ 17 3859
= 6472 3862
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 3878 6479
all 6480
spec 829 132 1673
spec 6481 1 6482
spec 6471 17 6483
imp 5825 911
= 5849 132
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 5848 6490
imp 6491 89
imp 5831 6492
imp 6493 89
imp 6485 6494
imp 6495 89
= 6411 3925
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6496 6503
spec 3731 132 3732
spec 6504 1 6505
mp 1140 6506 1673
mp 6455 6484 6507
mp 5540 6447 6508
mp 6360 6423 6509
mp 1482 6353 6510
mp 1124 1673 1673
intro 6512
intro 6513
mp 1126 1673 6514
intro 6515
dne 6516
= 0 132
imp 6518 89
= 2 369
imp 6520 89
all 6521
imp 6522 89
spec 6246 132 6247
spec 102 132 1673
mp 6523 6524 6525
subst 196 0 132 1673 2917
mp 1109 1673 6527
intro 6528
mp 6519 6526 6529
mp 1115 6517 6530
mp 516 1673 1673
intro 6532
intro 6533
mp 1122 6531 6534
intro 6535
dne 6536
mp 516 6511 6537
mp 1137 1673 1673
intro 6539
intro 6540
mp 1139 1673 6541
intro 6542
dne 6543
mp 1115 6544 6530
mp 892 1673 1673
intro 6546
intro 6547
mp 1135 6545 6548
intro 6549
dne 6550
mp 892 6538 6551
mp 109 1673 6552
intro 6553
mp 1128 1673 1673
intro 6555
intro 6556
mp 1139 1673 6557
intro 6558
dne 6559
mp 1109 6560 1673
subst 724 1 17 6561 1921
+ 369 1092
+ 132 48
= 6563 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 6072
imp 6072 6571
imp 6573 89
imp 6572 6574
+ 517 1092
= 6576 1094
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 4921
imp 4921 6583
imp 6585 89
imp 6584 6586
imp 6587 89
spec 1107 117 1673
spec 6588 17 6589
mp 6572 1673 1673
intro 6591
intro 6592
mp 6575 6590 6593
intro 6594
dne 6595
+ 517 69
+ 369 70
= 6597 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
subst 6605 132 0 1673 1673
mp 6571 6596 6606
subst 4921 17 1 6562 6607
mp 1111 1673 1673
intro 6609
intro 6610
mp 1126 1673 6611
intro 6612
dne 6613
mp 1109 6614 1673
subst 899 117 1 6608 6615
mp 109 1673 6616
intro 6617
mp 6332 6554 6618
intro 6619
dne 6620
intro 6621
mp 1152 1673 6622
= 1474 1144
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
= 1142 5526
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
= 3924 5862
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6339 6383
imp 6644 6645
spec 6443 5 6444
spec 6646 17 6647
= 6411 5862
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6339 6655
spec 6481 5 6482
spec 6656 117 6657
mp 6368 6658 6422
mp 6637 6648 6659
subst 938 5 1 1673 1855
subst 6503 1 5 6661 6507
mp 6630 6660 6662
intro 6663
mp 1153 6623 6664
intro 6665
intro 6666
intro 6667
gen 6668
gen 6669
gen 6670
gen 6671
gen 6672
mp 1163 6331 6673
intro 6674
* 0 17
+ 132 6676
= 6677 1
= 1093 1
add0 17
law 6680
= 1093 118
spec 49 1 1673
refl 1094
law 6684
subst 6682 48 0 6683 6685
subst 6679 2516 17 6681 6686
subst 6678 1094 17 6687 1673
= 1 6677
+ 117 0
add0 117
law 6691
= 6677 133
spec 49 5 1673
refl 1093
law 6695
subst 6693 1092 0 6694 6696
subst 6678 6690 117 6692 6697
subst 6689 1093 117 6698 6696
subst 4921 1093 17 6688 6699
mp 6072 1673 6700
intro 6701
gen 6702
mp 1097 1673 6703
intro 6704
dne 6705
mp 37 1673 6706
intro 6707
gen 6708
mp 1100 1673 6709
intro 6710
dne 6711
intro 6712
mp 1102 1673 6713
+ 132 1092
= 6715 1094
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
+ 17 1092
= 6723 1094
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
spec 1090 0 1673
spec 6730 5 6731
subst 6722 5 1 1673 6732
intro 6733
mp 1103 6714 6734
intro 6735
gen 6736
gen 6737
mp 1108 6675 6738
intro 6739
+ 5 6037
+ 5 70
= 6741 6742
imp 6743 89
all 6744
imp 6745 89
spec 1087 0 1673
+ 1 6033
= 6748 6748
spec 6744 0 1673
refl 6748
law 6751
mp 6749 6750 6752
intro 6753
mp 6746 6747 6754
intro 6755
gen 6756
gen 6757
mp 1091 6740 6758
intro 6759
= 6424 5862
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
+ 369 3861
= 3945 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
+ 695 3889
+ 517 3891
= 6775 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
* 695 138
+ 524 6784
= 6785 6767
imp 6786 89
all 6787
imp 6788 89
spec 6781 140 1673
* 524 140
+ 517 6791
* 524 25
+ 132 6793
= 6792 6794
spec 6787 25 1673
= 6785 1
* 524 117
+ 517 6798
+ 6799 3829
* 695 132
+ 524 6801
* 695 17
+ 6802 6803
= 6804 1
+ 369 3953
+ 6806 3829
+ 517 6152
+ 6808 6803
= 6809 1
+ 6424 3953
+ 517 6803
+ 6812 6152
= 6813 1
+ 5862 3953
+ 4002 6152
= 6816 1
* 1 524
+ 4425 132
+ 6818 6819
* 695 140
+ 369 6821
= 1 6822
= 6822 1
+ 6818 4425
+ 132 6825
* 117 695
+ 1386 6827
+ 369 6828
= 6829 1
+ 132 4425
+ 6818 6831
+ 369 6827
+ 1386 6833
+ 1386 1
= 6834 6835
spec 4283 4425 4284
refl 6832
law 6838
subst 6836 6831 6819 6837 6839
+ 369 6835
+ 1386 4281
= 6841 6842
+ 517 8
+ 517 1
+ 5 6845
= 6844 6846
all 6847
spec 34 132 1673
spec 6848 6818 6849
spec 6843 4425 6850
subst 6830 6832 6820 6840 6851
= 6822 4281
= 6821 1
* 524 42
* 695 1040
= 6856 1
+ 3831 3953
+ 3859 6152
= 6859 1
+ 6818 3953
+ 1386 6152
= 6862 6835
* 1 695
= 3861 6864
spec 66 524 1673
spec 6865 17 6866
refl 6861
law 6868
subst 6863 3953 4425 6867 6869
+ 1 6152
= 6859 6871
spec 6865 1 6866
refl 6858
law 6874
subst 6872 3831 6818 6873 6875
subst 6860 6861 6825 6870 6876
* 695 8
+ 3859 3861
= 6878 6879
* 2161 8
+ 3889 3891
= 6881 6882
all 6883
spec 74 524 1673
spec 6884 1 6885
spec 6880 17 6886
subst 6857 6858 6825 6877 6887
= 6821 3861
+ 1 117
= 118 6890
spec 15 17 1673
spec 6891 1 6892
refl 6793
law 6894
subst 6889 25 42 6893 6895
subst 6854 6855 6825 6888 6896
refl 6794
law 6898
subst 6853 6793 6825 6897 6899
subst 6824 6826 6820 6852 6900
subst 6823 6794 6820 6901 6899
+ 6818 132
+ 6903 4425
+ 1386 369
+ 6905 6827
= 6906 1
+ 6905 1
= 6908 6842
* 17 2161
+ 6910 5
+ 6911 1
+ 6910 8
= 6912 6913
all 6914
spec 23 6818 1673
spec 6915 132 6916
spec 6909 4425 6917
subst 6907 6832 6820 6840 6918
+ 6903 3953
+ 6905 6152
= 6921 6908
refl 6920
law 6923
subst 6922 3953 4425 6867 6924
= 6816 6871
= 4002 1
+ 132 6818
spec 4283 6818 4284
= 4002 4281
refl 5862
law 6931
subst 6930 3831 6818 6873 6932
subst 6927 6928 6903 6929 6933
refl 6815
law 6935
subst 6926 5862 6903 6934 6936
subst 6817 6920 6904 6925 6937
subst 6817 6904 6820 6919 6938
subst 6817 6820 6794 6902 6939
= 6813 6871
refl 6811
law 6942
subst 6941 6424 5862 1673 6943
subst 6814 6815 6794 6940 6944
+ 4425 369
+ 1335 6946
= 1 6813
+ 1335 369
+ 6949 4425
* 17 695
+ 6951 517
+ 6952 6827
= 6953 1
+ 369 4425
+ 1335 6955
+ 517 6827
+ 6951 6957
+ 6951 1
= 6958 6959
+ 1 517
= 6845 6961
spec 15 369 1673
spec 6962 4425 6963
refl 6956
law 6965
subst 6960 6955 6946 6964 6966
+ 6952 1
+ 6951 6845
= 6968 6969
* 117 2161
+ 6971 5
+ 6972 1
+ 6971 8
= 6973 6974
all 6975
spec 23 1335 1673
spec 6976 369 6977
spec 6970 4425 6978
subst 6954 6956 6947 6967 6979
+ 6949 3953
+ 6952 6152
= 6982 6968
refl 6981
law 6984
subst 6983 3953 4425 6867 6985
= 6812 1
+ 369 1335
spec 6962 1335 6963
= 6812 6845
spec 6865 5 6866
refl 6424
law 6992
subst 6990 3829 1335 6991 6993
subst 6987 6988 6949 6989 6994
subst 6941 6424 6949 6995 6943
subst 6814 6981 6950 6986 6996
subst 6814 6950 6947 6980 6997
subst 6948 6811 6947 6998 6943
+ 6946 1335
+ 6827 517
+ 7001 6951
= 7002 1
+ 4425 6949
+ 6827 6959
+ 6827 1
+ 6951 7006
= 7005 7007
* 132 2161
+ 7009 8
+ 7009 1
+ 5 7011
= 7010 7012
all 7013
spec 34 4425 1673
spec 7014 1335 7015
spec 7008 369 7016
+ 4425 6988
+ 517 6951
+ 6827 7019
= 7020 7006
refl 7018
law 7022
subst 7021 6988 6949 6989 7023
+ 7001 1
+ 6827 6845
= 7025 7026
+ 7009 5
+ 7028 1
= 7029 7010
all 7030
spec 23 4425 1673
spec 7031 369 7032
spec 7027 1335 7033
subst 7003 7018 7004 7024 7034
subst 7003 7004 6947 7017 7035
+ 6946 3829
+ 7001 6803
= 7038 7025
refl 7037
law 7040
subst 7039 3829 1335 6991 7041
+ 1 6803
= 6809 7043
= 6808 1
= 6808 6845
refl 6806
law 7047
subst 7046 3953 4425 6867 7048
subst 7045 6955 6946 6964 7049
refl 6807
law 7051
subst 7044 6806 6946 7050 7052
subst 6810 7037 7000 7042 7053
subst 6810 7000 6947 7036 7054
subst 6810 6947 6811 6999 7055
subst 6810 6811 6794 6945 7056
= 6804 7043
refl 6800
law 7059
subst 7058 6799 6806 1673 7060
subst 6805 6807 6794 7057 7061
+ 4477 517
+ 1335 7063
= 1 6804
+ 7063 1335
* 132 695
+ 7067 524
+ 7068 6951
= 7069 1
+ 1335 517
+ 4477 7071
+ 7067 6959
+ 7067 1
+ 6951 7074
= 7073 7075
* 369 2161
+ 7077 8
+ 7077 1
+ 5 7079
= 7078 7080
all 7081
spec 34 4477 1673
spec 7082 1335 7083
spec 7076 517 7084
+ 517 1335
+ 4477 7086
+ 524 6951
+ 7067 7088
= 7089 7074
+ 1 524
= 4816 7091
spec 15 517 1673
spec 7092 1335 7093
refl 7087
law 7095
subst 7090 7086 7071 7094 7096
+ 7068 1
+ 7067 4816
= 7098 7099
+ 7077 5
+ 7101 1
= 7102 7078
all 7103
spec 23 4477 1673
spec 7104 517 7105
spec 7100 1335 7106
subst 7070 7087 7072 7097 7107
subst 7070 7072 7064 7085 7108
+ 7063 3829
+ 7068 6803
= 7111 7098
refl 7110
law 7113
subst 7112 3829 1335 6991 7114
= 6802 1
+ 517 4477
spec 7092 4477 7093
= 6802 4816
spec 6865 117 6866
refl 6799
law 7121
subst 7119 6798 4477 7120 7122
subst 7116 7117 7063 7118 7123
subst 7058 6799 7063 7124 7060
subst 6805 7110 7066 7115 7125
subst 6805 7066 7064 7109 7126
subst 7065 6800 7064 7127 7060
+ 1335 4477
+ 517 7129
+ 6951 7067
+ 524 7131
= 7132 1
+ 1335 7117
+ 524 7067
+ 6951 7135
= 7136 6959
refl 7134
law 7138
subst 7137 7117 7063 7118 7139
+ 524 6959
+ 6951 4816
= 7141 7142
+ 695 8
+ 5 4825
= 7144 7145
all 7146
spec 34 517 1673
spec 7147 1335 7148
spec 7143 4477 7149
subst 7133 7134 7064 7140 7150
= 6785 4816
= 6784 1
* 524 1040
* 695 978
= 7155 1
+ 3829 6798
+ 6803 6801
= 7158 1
+ 1335 6798
+ 6951 6801
= 7161 6959
refl 7160
law 7163
subst 7162 6798 4477 7120 7164
+ 1 6801
= 7158 7166
refl 7157
law 7168
subst 7167 3829 1335 6991 7169
subst 7159 7160 7129 7165 7170
* 695 25
+ 6803 3861
= 7172 7173
spec 6884 5 6885
spec 7174 117 7175
subst 7156 7157 7129 7171 7176
= 6784 3861
spec 4210 5 4211
refl 6791
law 7180
subst 7178 140 1040 7179 7181
subst 7153 7154 7129 7177 7182
refl 6792
law 7184
subst 7152 6791 7129 7183 7185
subst 6797 7130 7064 7151 7186
subst 6797 7064 6800 7128 7187
subst 6797 6800 6794 7062 7188
mp 6795 6796 7189
intro 7190
mp 6789 6790 7191
intro 7192
mp 6783 1673 7193
intro 7194
gen 7195
mp 6763 1673 7196
intro 7197
dne 7198
mp 6774 1673 7199
intro 7200
gen 7201
mp 6766 1673 7202
intro 7203
dne 7204
mp 6644 1673 7205
intro 7206
gen 7207
mp 995 1673 7208
intro 7209
dne 7210
mp 6637 1673 7211
intro 7212
gen 7213
mp 998 1673 7214
intro 7215
dne 7216
intro 7217
intro 7218
gen 7219
gen 7220
gen 7221
gen 7222
mp 1081 6760 7223
intro 7224
imp 269 899
imp 126 7226
spec 219 5 1673
spec 7227 1 7228
+ 5 132
= 670 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 126
imp 1075 7235
+ 5 369
= 174 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 113
imp 1482 7242
all 7243
spec 1048 17 1673
spec 7244 5 7245
spec 7236 1 7246
mp 817 7247 1673
= 118 1040
imp 7249 89
all 7250
imp 7251 89
imp 640 2647
imp 5754 7253
spec 4842 17 4843
spec 7254 42 7255
mp 1053 7256 1673
spec 7250 1 1673
mp 2508 7258 6893
intro 7259
mp 7252 7257 7260
mp 1044 7248 7261
mp 113 7229 7262
= 7 981
imp 7264 89
all 7265
imp 7266 89
= 174 7230
imp 7268 89
all 7269
imp 7270 89
imp 7271 113
imp 1068 7272
spec 7244 1 7245
spec 7273 5 7274
+ 132 982
= 5672 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 1075 7283
= 6448 5526
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 1482 7291
all 7292
spec 829 17 1673
spec 7293 5 7294
spec 7284 1 7295
mp 817 7296 1673
mp 826 7275 7297
= 118 981
imp 7299 89
all 7300
imp 7301 89
imp 640 191
imp 5492 7303
+ 5 17
imp 113 2647
imp 5488 7306
all 7307
spec 130 198 1673
spec 7308 17 7309
spec 7304 7305 7310
mp 428 7311 1673
= 18 7305
spec 7300 5 1673
spec 6891 5 6892
mp 7313 7314 7315
intro 7316
mp 7302 7312 7317
mp 7267 7298 7318
mp 209 7263 7319
intro 7320
intro 7321
intro 7322
gen 7323
gen 7324
gen 7325
mp 1059 7225 7326
intro 7327
= 174 17
imp 7329 89
all 7330
imp 7331 89
spec 186 5 1673
+ 1040 1
= 7334 17
imp 7335 89
all 7336
imp 7337 89
= 670 978
imp 7339 89
all 7340
imp 7341 89
+ 978 1
= 7343 5
imp 7344 89
all 7345
imp 7346 89
imp 7347 2647
imp 7342 7348
spec 4842 42 4843
spec 7349 5 7350
mp 1044 7351 1673
imp 191 7347
imp 1068 7353
+ 17 369
+ 7355 1
= 7356 5
imp 7357 89
all 7358
imp 7359 89
imp 191 7360
imp 1482 7361
all 7362
spec 1038 17 1673
spec 7363 1 7364
spec 7354 5 7365
mp 826 7366 7297
imp 277 428
spec 564 5 1673
spec 7368 1 7369
mp 205 7370 1673
mp 384 7367 7371
mp 7338 7352 7372
mp 7332 7333 7373
intro 7374
dne 7375
intro 7376
intro 7377
gen 7378
gen 7379
gen 7380
mp 1049 7328 7381
intro 7382
= 25 173
imp 7384 89
all 7385
imp 7386 89
= 118 288
imp 7388 89
all 7389
imp 7390 89
imp 2647 126
imp 7391 7392
= 133 17
imp 7394 89
all 7395
imp 7396 89
imp 113 640
imp 7397 7398
all 7399
spec 130 5 1673
spec 7400 6 7401
spec 7393 1 7402
spec 107 5 1673
mp 7387 7403 7404
mp 191 7405 1673
+ 117 132
+ 7407 1
= 7408 17
imp 7409 89
all 7410
imp 7411 89
= 164 17
imp 7413 89
all 7414
imp 7415 89
= 7408 140
imp 7417 89
all 7418
imp 7419 89
+ 132 369
+ 7421 1
= 7422 138
imp 7423 89
all 7424
imp 7425 89
= 139 5
imp 7427 89
all 7428
imp 7429 89
= 7422 5
imp 7431 89
all 7432
imp 7433 89
imp 7430 7434
imp 7426 7435
+ 369 517
+ 7437 1
= 7438 17
imp 7439 89
all 7440
imp 7441 89
= 7438 5
imp 7443 89
all 7444
imp 7445 89
imp 113 7446
imp 7442 7447
all 7448
spec 130 981 1673
spec 7449 25 7450
spec 7436 5 7451
= 118 117
imp 7453 89
all 7454
imp 7455 89
= 133 132
imp 7457 89
all 7458
imp 7459 89
= 4281 5
imp 7461 89
all 7462
imp 7463 89
+ 132 5
= 7422 7465
imp 7466 89
all 7467
imp 7468 89
imp 7464 7469
imp 7460 7470
= 4281 369
imp 7472 89
all 7473
imp 7474 89
+ 369 17
+ 7476 1
= 7477 480
imp 7478 89
all 7479
imp 7480 89
imp 113 7481
imp 7475 7482
all 7483
= 6845 117
imp 7485 89
all 7486
imp 7487 89
+ 517 17
+ 7489 1
= 7490 140
imp 7491 89
all 7492
imp 7493 89
imp 113 7494
imp 7488 7495
all 7496
all 7497
spec 149 17 1673
spec 7498 17 7499
spec 7484 117 7500
spec 7471 1 7501
spec 97 17 1673
mp 7456 7502 7503
= 982 5
imp 7505 89
all 7506
imp 7507 89
imp 197 7464
imp 7508 7509
spec 976 117 1673
spec 7510 1 7511
+ 138 982
= 991 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 5952
imp 5952 7520
imp 7522 89
imp 7521 7523
+ 7476 1143
= 1142 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 7508
imp 7508 7532
imp 7534 89
imp 7533 7535
imp 7536 89
+ 1013 3831
= 6456 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
= 1143 5
imp 7546 89
all 7547
imp 7548 89
imp 7545 7549
imp 7549 7545
imp 7551 89
imp 7550 7552
imp 7553 89
all 7554
spec 1028 117 1673
spec 7555 17 7556
spec 7537 1 7557
mp 7521 1673 1673
intro 7559
intro 7560
mp 7524 7558 7561
intro 7562
dne 7563
= 1 140
refl 25
law 7566
subst 7565 25 5 1673 7567
subst 6360 5 25 7568 1673
mp 7520 7564 7569
mp 5952 7512 7570
mp 197 7571 1673
mp 640 7504 7572
mp 7420 7452 7573
= 140 1
imp 7575 7430
spec 115 25 1673
spec 7576 5 7577
mp 110 7578 1673
mp 7416 7574 7579
intro 7580
imp 1916 89
imp 4839 7582
spec 194 17 1673
spec 7583 5 7584
mp 5488 7585 1673
= 6690 1
= 6690 118
refl 2516
law 7589
subst 7588 0 1 2041 7590
subst 7587 25 5 1673 7591
= 1 6690
subst 7593 2516 17 6681 7590
subst 1916 2516 5 7592 7594
mp 37 7586 7595
intro 7596
mp 197 7581 7597
mp 7412 1673 7598
intro 7599
gen 7600
mp 112 7406 7601
intro 7602
dne 7603
intro 7604
intro 7605
gen 7606
gen 7607
gen 7608
mp 1039 7383 7609
intro 7610
imp 5959 5952
spec 805 17 1673
spec 7612 1 7613
+ 1013 807
+ 6690 809
= 7615 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
+ 981 979
+ 2516 982
= 7624 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
= 1060 5768
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7632 7639
+ 978 1141
+ 981 1143
= 7641 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 5533
all 7650
+ 978 3829
+ 981 3831
= 7652 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 3991
all 7661
all 7662
spec 1003 17 1673
spec 7663 1 7664
spec 7651 0 7665
spec 7640 5 7666
+ 132 117
+ 7668 979
= 7669 1061
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
= 1 2516
refl 2514
law 7678
subst 7677 2514 5 2520 7679
refl 8
law 7681
spec 7284 8 7295
mp 1021 7683 1673
subst 7283 8 8 7682 7684
subst 7676 5 2514 7680 7685
mp 7623 7667 7686
mp 5660 7614 7687
intro 7688
mp 1022 1673 7689
= 7615 819
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
+ 7668 982
= 5672 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7676 7705
spec 7293 8 7294
spec 7706 5 7707
+ 132 0
+ 7709 982
= 5672 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7639 7632
imp 5533 7649
all 7719
imp 3991 7660
all 7721
all 7722
spec 1008 17 1673
spec 7723 1 7724
spec 7720 0 7725
spec 7718 5 7726
spec 5960 1 5961
mp 780 7728 1673
mp 5660 7727 7729
subst 7717 8 8 7682 7730
subst 7676 2514 5 2520 7731
mp 7697 7708 7732
intro 7733
mp 1023 7690 7734
intro 7735
gen 7736
gen 7737
gen 7738
mp 1029 7611 7739
intro 7740
= 808 5653
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
* 117 0
+ 17 7749
= 7750 792
imp 7751 89
all 7752
imp 7753 89
spec 7746 0 1673
= 6741 5425
spec 7752 1 1673
= 7750 1
= 153 1
+ 0 153
= 1 7760
= 7760 1
+ 0 2065
spec 3 2065 1673
= 7760 2
refl 5425
law 7766
subst 7765 70 2065 3314 7767
subst 7762 7763 2065 7764 7768
subst 7761 5425 2065 7769 7767
subst 7759 2065 5425 7770 3314
refl 70
law 7772
subst 3212 70 5 1673 7773
subst 899 70 5425 7771 7774
= 7750 25
mul0 17
law 7777
refl 6741
law 7779
subst 7776 6037 0 7778 7780
subst 7758 2514 5 2520 7781
subst 7758 5 5425 7775 7782
mp 7756 7757 7783
intro 7784
mp 7754 7755 7785
intro 7786
mp 7748 1673 7787
intro 7788
gen 7789
mp 802 1673 7790
intro 7791
dne 7792
intro 7793
gen 7794
gen 7795
mp 1012 7741 7796
intro 7797
+ 117 369
+ 7799 1141
+ 7407 1143
= 7800 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
+ 132 517
+ 7809 3829
+ 7421 3831
= 7810 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
+ 7799 3933
= 7819 7801
imp 7820 89
all 7821
imp 7822 89
spec 7816 5 1673
spec 7821 1 1673
= 7819 1
+ 17 991
+ 117 4086
= 7828 1
+ 17 992
+ 117 4090
= 7831 1
+ 3051 981
+ 7407 1141
= 1 7834
= 7834 1
+ 981 3051
+ 7407 1280
= 7838 1
+ 17 4159
+ 117 4199
+ 1280 118
= 7841 7842
+ 132 8
+ 5 133
= 7844 7845
all 7846
spec 34 17 1673
spec 7847 3051 7848
spec 7843 117 7849
+ 17 4208
+ 132 1280
+ 117 7852
= 7853 118
refl 7851
law 7855
subst 7854 4208 4159 4212 7856
+ 117 133
= 7408 7858
+ 7465 1
= 7860 7844
all 7861
spec 23 17 1673
spec 7862 117 7863
spec 7859 3051 7864
subst 7839 7851 7840 7857 7865
subst 7839 7840 7833 7850 7866
= 7834 7408
refl 983
law 7869
subst 7868 982 3051 4130 7870
subst 7836 7837 7833 7867 7871
subst 7835 983 7833 7872 7870
= 7831 118
refl 7830
law 7875
subst 7874 992 4159 4217 7876
subst 7832 7840 7833 7850 7877
subst 7832 7833 983 7873 7878
= 7828 118
refl 7827
law 7881
subst 7880 991 992 1673 7882
subst 7829 7830 983 7879 7883
+ 4231 978
= 1 7828
+ 17 4232
+ 117 4272
+ 4234 118
= 7888 7889
spec 7847 4231 7848
spec 7890 132 7891
subst 7880 991 4232 4291 7882
subst 7829 7887 7885 7892 7893
subst 7886 7827 7885 7894 7882
+ 978 4231
+ 7799 4234
= 7897 1
+ 17 4280
+ 369 4234
+ 117 7900
= 7901 118
refl 7899
law 7903
subst 7902 4280 4232 4285 7904
+ 7799 1
+ 117 4281
= 7906 7907
spec 7862 132 7863
spec 7908 4231 7909
subst 7898 7899 7887 7905 7910
subst 7898 7887 7885 7892 7911
= 7819 7906
refl 980
law 7914
subst 7913 979 4231 4287 7915
subst 7826 7896 7885 7912 7916
subst 7826 7885 7827 7895 7917
subst 7826 7827 983 7884 7918
mp 984 7825 7919
intro 7920
mp 7823 7824 7921
intro 7922
mp 7818 1673 7923
intro 7924
gen 7925
mp 995 1673 7926
intro 7927
dne 7928
mp 7808 1673 7929
intro 7930
gen 7931
mp 998 1673 7932
intro 7933
dne 7934
intro 7935
gen 7936
gen 7937
gen 7938
gen 7939
mp 1009 7798 7940
intro 7941
= 4086 1144
imp 7943 89
all 7944
imp 7945 89
spec 3930 5 1673
spec 7944 1 1673
= 7827 7830
+ 1 4086
+ 1 4090
= 7950 7951
= 4086 4090
imp 7952 7953
+ 1 6799
= 7955 13
= 6799 5
imp 7956 7957
all 7958
spec 46 991 1673
spec 7959 992 7960
spec 7954 17 7961
= 1 7831
subst 7963 7830 7833 7878 7876
subst 7836 7833 7830 7964 7872
subst 7826 983 7830 7965 1673
= 1 7819
subst 7967 980 7885 7917 7915
subst 7829 7885 980 7968 7894
subst 7829 980 7830 7966 7969
mp 7949 7962 7970
mp 993 7948 7971
intro 7972
mp 7946 7947 7973
intro 7974
mp 3932 1673 7975
intro 7976
gen 7977
mp 986 1673 7978
intro 7979
dne 7980
mp 1151 1673 7981
intro 7982
gen 7983
mp 989 1673 7984
intro 7985
dne 7986
intro 7987
gen 7988
gen 7989
gen 7990
gen 7991
mp 1004 7942 7992
intro 7993
+ 153 1
= 7995 17
imp 7996 89
all 7997
imp 7998 89
= 118 153
imp 8000 89
all 8001
imp 8002 89
= 133 151
imp 8004 89
all 8005
imp 8006 89
= 152 5
imp 8008 89
all 8009
imp 8010 89
imp 8011 640
imp 8007 8012
= 4281 17
imp 8014 89
all 8015
imp 8016 89
imp 113 7464
imp 8017 8018
all 8019
spec 130 17 1673
spec 8020 70 8021
spec 8013 5 8022
= 133 807
imp 8024 89
all 8025
imp 8026 89
imp 234 8027
spec 264 17 1673
spec 8028 1 8029
spec 6246 1 6247
spec 102 1 1673
mp 102 8031 8032
subst 196 0 1 1673 2917
mp 196 1673 8034
intro 8035
mp 3136 8033 8036
mp 234 8030 8037
mp 8003 8023 8038
imp 7759 8011
spec 115 70 1673
spec 8040 5 8041
mp 800 8042 1673
mp 7999 8039 8043
intro 8044
= 153 243
subst 8046 1 0 1673 7773
subst 7759 6037 0 7778 8047
subst 899 70 0 8048 7774
mp 846 1673 8049
intro 8050
mp 197 8045 8051
mp 122 1673 8052
intro 8053
gen 8054
mp 802 1673 8055
intro 8056
dne 8057
intro 8058
intro 8059
gen 8060
gen 8061
mp 977 7994 8062
intro 8063
= 831 132
imp 8065 89
imp 428 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 234 8074
spec 843 5 1673
spec 8075 1 8076
mp 234 8077 8037
imp 924 89
all 8079
imp 8080 89
imp 3098 1979
= 5722 369
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 851 8087
imp 8088 89
imp 364 8089
imp 8090 89
imp 8082 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
spec 8094 1 1673
imp 856 8093
imp 1109 2007
= 1129 517
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 892 8104
imp 8105 89
imp 1115 8106
imp 8107 89
imp 8099 8108
imp 8109 89
imp 897 8110
all 8111
= 831 517
imp 8113 89
imp 428 8114
imp 8115 89
= 1 517
imp 845 8117
= 913 524
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 428 8123
imp 8124 89
imp 498 8125
imp 8126 89
imp 8118 8127
imp 8128 89
imp 8116 8129
all 8130
all 8131
spec 967 117 1673
spec 8132 17 8133
spec 8112 5 8134
spec 8098 1 8135
mp 835 8136 1673
mp 924 8097 8137
intro 8138
mp 8096 1673 8139
intro 8140
gen 8141
mp 837 1673 8142
intro 8143
dne 8144
mp 8081 1673 8145
intro 8146
gen 8147
mp 840 8078 8148
intro 8149
dne 8150
mp 971 1673 8151
intro 8152
= 5 5
imp 196 8154
+ 59 17
= 8156 17
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 191 8161
imp 8162 89
imp 234 8163
imp 8164 89
imp 8155 8165
imp 8166 89
spec 969 5 1673
intro 1855
mp 8155 1673 8169
spec 3137 1 3138
mp 234 8171 1673
mp 3135 8172 2041
intro 8173
dne 8174
intro 8175
mp 8164 8170 8176
intro 8177
mp 8167 8168 8178
intro 8179
mp 971 1673 8180
intro 8181
mp 197 8153 8182
intro 8183
dne 8184
gen 8185
gen 8186
mp 973 8064 8187
intro 8188
spec 3137 17 3138
= 221 173
imp 8191 89
all 8192
imp 8193 89
imp 191 234
imp 8194 8195
spec 5612 198 5613
spec 8196 17 8197
spec 5620 1 5621
mp 102 8199 8032
mp 225 8198 8200
mp 428 1673 1673
intro 8202
intro 8203
mp 834 1673 8204
intro 8205
dne 8206
mp 428 8201 8207
mp 498 8190 8208
refl 17
law 8210
subst 911 17 0 1673 8211
mp 6291 8209 8212
intro 8213
dne 8214
intro 8215
mp 912 1673 8216
mp 428 1673 8207
spec 915 5 1673
mp 832 1673 1673
intro 8220
intro 8221
mp 834 1673 8222
intro 8223
dne 8224
mp 832 8219 8225
intro 8226
mp 917 8218 8227
intro 8228
intro 8229
mp 921 8217 8230
intro 8231
intro 8232
gen 8233
gen 8234
gen 8235
gen 8236
mp 968 8189 8237
intro 8238
= 7995 132
imp 8240 89
imp 851 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 498 8246
imp 8247 89
imp 5702 8248
imp 8249 89
imp 8250 89
all 8251
imp 2020 89
imp 428 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 230 8258
imp 8259 89
imp 869 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
spec 877 17 1673
spec 8265 5 8266
= 808 5685
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
spec 8272 1 1673
+ 117 6037
= 6742 8276
spec 954 0 1673
= 791 1
+ 153 17
= 8280 1
+ 132 7749
= 1 8282
= 8282 1
= 8282 133
refl 8276
law 8286
subst 8285 6037 0 7778 8287
subst 8284 6690 117 6692 8288
subst 8283 8276 117 8289 8287
= 152 369
imp 8291 89
imp 892 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 364 8297
imp 8298 89
imp 6007 8299
imp 8300 89
imp 8093 8240
imp 8301 8302
imp 1109 846
+ 3935 1
= 8305 517
imp 8306 89
imp 5848 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 1115 8312
imp 8313 89
imp 8304 8314
imp 8315 89
imp 8110 894
imp 8316 8317
all 8318
= 852 524
imp 8320 89
imp 851 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 498 8326
imp 8327 89
imp 847 8328
imp 8329 89
imp 8129 8113
imp 8330 8331
all 8332
all 8333
spec 936 117 1673
spec 8334 17 8335
spec 8319 1 8336
spec 8303 5 8337
mp 8250 8338 1673
mp 1176 8339 1673
subst 8281 117 8276 8290 8340
+ 2065 5
= 1 8280
= 8280 42
refl 940
law 8345
subst 8344 70 2065 3314 8346
subst 8343 940 8342 8347 8346
+ 5 2065
spec 2508 2065 2509
= 791 25
refl 6742
law 8352
subst 8351 70 2065 3314 8353
subst 8279 8349 8342 8350 8354
subst 8279 8342 940 8348 8355
subst 8279 940 8276 8341 8356
mp 8277 8278 8357
intro 8358
mp 956 8275 8359
intro 8360
mp 8274 1673 8361
intro 8362
gen 8363
mp 8252 8267 8364
intro 8365
dne 8366
intro 8367
gen 8368
gen 8369
gen 8370
mp 963 8239 8371
intro 8372
imp 3098 845
+ 883 1
= 8375 369
imp 8376 89
imp 892 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 364 8382
imp 8383 89
imp 8374 8384
imp 8385 89
imp 8093 856
imp 8386 8387
imp 364 8388
imp 8110 897
imp 8316 8390
imp 1115 8391
all 8392
imp 8129 8116
imp 8330 8394
imp 498 8395
all 8396
all 8397
spec 930 117 1673
spec 8398 17 8399
spec 8393 5 8400
spec 8389 1 8401
mp 498 8402 6298
mp 863 8403 1673
mp 924 8404 1673
mp 834 8405 8222
intro 8406
dne 8407
mp 832 1673 8408
intro 8409
= 450 1
spec 3 1 1673
= 450 13
= 353 1
= 353 2065
refl 69
law 8416
subst 8415 17 0 1673 8417
subst 8414 1092 0 6694 8418
refl 831
law 8420
subst 8413 69 0 8419 8421
subst 8411 2 1 8412 8422
subst 8411 1 117 6309 8423
mp 832 1673 8424
intro 8425
mp 2149 8410 8426
intro 8427
dne 8428
intro 8429
intro 8430
gen 8431
gen 8432
gen 8433
gen 8434
mp 937 8373 8435
intro 8436
mp 860 1673 1673
intro 8438
intro 8439
mp 862 1673 8440
intro 8441
dne 8442
mp 498 8443 1673
= 450 132
imp 8445 89
imp 5492 8446
imp 8447 89
+ 3516 1
= 8449 517
imp 8450 89
imp 5848 8451
imp 8452 89
= 5 17
imp 8454 89
imp 1916 8455
+ 883 5
= 8457 369
imp 8458 89
imp 516 8459
imp 8460 89
+ 3516 17
= 8462 517
imp 8463 89
imp 6343 8464
imp 8465 89
imp 6099 6143
imp 8466 8467
= 567 524
imp 8469 89
all 8470
imp 8471 89
* 517 369
+ 8473 117
= 8474 524
imp 8475 89
imp 8472 8476
imp 8477 89
= 369 5
imp 8479 7582
imp 8480 89
imp 6118 8481
imp 8478 8482
all 8483
* 524 517
+ 8485 17
= 8486 695
imp 8487 89
imp 4824 8488
imp 8489 89
= 517 5
imp 8491 900
imp 8492 89
imp 6140 8493
imp 8490 8494
all 8495
all 8496
spec 6171 117 6187
spec 8497 5 8498
spec 8484 1 8499
spec 8468 17 8500
mp 8461 8501 1673
mp 6074 8502 1673
mp 8454 1673 1673
intro 8504
intro 8505
mp 8456 8503 8506
intro 8507
dne 8508
subst 8453 5 17 8509 1673
intro 8510
mp 6074 8511 6203
mp 888 1673 8512
intro 8513
gen 8514
mp 6067 1673 8515
intro 8516
dne 8517
intro 8518
mp 6068 8519 6217
intro 8520
mp 5492 8521 6225
intro 8522
mp 364 6238 1673
mp 6071 8523 8524
intro 8525
mp 853 1673 1673
intro 8527
intro 8528
mp 855 1673 8529
intro 8530
dne 8531
mp 853 8526 8532
intro 8533
mp 851 1673 1673
intro 8535
intro 8536
mp 855 1673 8537
intro 8538
dne 8539
mp 851 8534 8540
intro 8541
mp 856 8542 1673
mp 8448 1673 8543
intro 8544
gen 8545
mp 858 8444 8546
intro 8547
dne 8548
intro 8549
intro 8550
intro 8551
gen 8552
gen 8553
gen 8554
gen 8555
mp 931 8437 8556
intro 8557
= 369 198
imp 8559 89
all 8560
spec 342 132 1673
spec 5609 132 5614
mp 3134 8563 5624
intro 6201
intro 8565
mp 887 1673 8566
intro 8567
dne 8568
mp 882 8564 8569
mp 1115 8562 8570
= 132 17
imp 898 89
imp 8572 8573
imp 8574 89
= 567 6
imp 8576 89
all 8577
imp 8578 89
* 198 132
+ 8580 117
= 8581 517
imp 8582 89
imp 8579 8583
imp 8584 89
* 198 17
+ 8586 5
= 8587 517
imp 8588 89
imp 178 8589
imp 8590 89
= 118 369
imp 8592 89
all 8593
imp 8594 89
= 4281 117
imp 8596 89
all 8597
imp 8598 89
= 6845 5
imp 8600 89
all 8601
imp 8602 89
= 8 517
imp 8604 89
all 8605
imp 8606 89
imp 8607 6119
imp 8603 8608
spec 219 132 1673
spec 8609 17 8610
= 670 173
imp 8612 89
all 8613
imp 8614 89
* 6 117
+ 8616 17
= 8617 524
+ 58 132
= 8619 524
imp 8620 368
imp 8618 8621
imp 8615 8622
= 567 288
imp 8624 89
all 8625
imp 8626 89
* 173 5
+ 8628 117
= 8629 695
* 173 1
+ 8631 369
= 8632 695
imp 8633 209
imp 8630 8634
imp 8627 8635
all 8636
= 4892 566
imp 8638 89
all 8639
imp 8640 89
* 288 5
+ 8642 132
= 8643 2161
= 592 2161
imp 8645 209
imp 8644 8646
imp 8641 8647
all 8648
all 8649
= 574 3020
= 577 3020
imp 8652 209
imp 8651 8653
imp 572 8654
all 8655
all 8656
all 8657
= 574 4606
= 577 4606
imp 8660 209
imp 8659 8661
imp 572 8662
all 8663
all 8664
all 8665
all 8666
spec 586 517 1673
spec 8667 1 8668
spec 8658 5 8669
spec 8650 117 8670
spec 8637 17 8671
spec 8623 132 8672
mp 178 8673 1673
mp 8588 8674 1673
mp 8582 8675 1673
mp 8599 8611 8676
= 4892 173
imp 8678 89
all 8679
imp 8680 89
* 6 369
+ 8682 132
= 8683 524
+ 58 17
= 8685 524
imp 8686 8607
imp 8684 8687
imp 8681 8688
= 5000 288
imp 8690 89
all 8691
imp 8692 89
+ 8628 369
= 8694 695
+ 8631 117
= 8696 695
imp 8697 209
imp 8695 8698
imp 8693 8699
all 8700
+ 2927 1
= 8702 566
imp 8703 89
all 8704
imp 8705 89
+ 8642 517
= 8707 2161
imp 8708 8646
imp 8706 8709
all 8710
all 8711
spec 8658 117 8669
spec 8712 5 8713
spec 8701 132 8714
spec 8689 17 8715
mp 8579 8716 1673
mp 8582 8717 1673
mp 8588 8718 1673
mp 8595 8677 8719
mp 8572 1673 8720
+ 8580 5
= 8581 8722
= 4209 42
imp 8724 8572
= 4282 13
imp 8726 8479
all 8727
spec 46 117 1673
spec 8728 5 8729
spec 8725 8580 8730
= 8683 1
= 524 1
= 8617 8685
refl 132
law 8735
subst 2007 132 17 8720 8736
refl 8587
law 8738
subst 8734 17 132 8737 8739
= 1 8617
subst 8741 8587 517 1673 8739
subst 8733 8587 8722 8740 8742
subst 8732 517 8722 8743 1673
mp 8723 8731 8744
mp 898 8721 8745
intro 8746
intro 8747
mp 8588 1673 1673
intro 8749
intro 8750
mp 8590 1673 8751
intro 8752
dne 8753
mp 8588 8748 8754
intro 8755
mp 178 1673 1673
intro 8757
intro 8758
mp 8590 1673 8759
intro 8760
dne 8761
mp 178 8756 8762
intro 8763
+ 1432 17
= 8765 524
imp 8766 89
imp 2647 8767
imp 8768 89
subst 8769 369 198 1673 1673
mp 8591 8764 8770
intro 8771
mp 8582 1673 1673
intro 8773
intro 8774
mp 8584 1673 8775
intro 8776
dne 8777
mp 8582 8772 8778
intro 8779
mp 8579 1673 1673
intro 8781
intro 8782
mp 8584 1673 8783
intro 8784
dne 8785
mp 8579 8780 8786
intro 8787
= 4892 5
imp 8789 89
all 8790
imp 8791 89
+ 3051 132
= 8793 524
imp 8794 89
imp 8792 8795
imp 8796 89
subst 8797 369 198 1673 1673
mp 8585 8788 8798
mp 8575 1673 8799
intro 8800
gen 8801
mp 8561 8571 8802
intro 8803
dne 8804
intro 8805
intro 8806
gen 8807
gen 8808
gen 8809
gen 8810
gen 8811
gen 8812
mp 910 8558 8813
intro 8814
imp 8252 89
imp 897 89
all 8817
imp 8818 89
imp 364 8819
imp 8820 89
imp 5721 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
spec 8824 5 1673
imp 856 8386
imp 897 8316
all 8829
imp 8116 8330
all 8831
all 8832
spec 867 117 1673
spec 8833 17 8834
spec 8830 5 8835
spec 8828 1 8836
mp 835 8837 1673
mp 863 8827 8838
intro 8839
mp 8826 1673 8840
intro 8841
gen 8842
mp 837 1673 8843
intro 8844
dne 8845
mp 8816 1673 8846
intro 8847
gen 8848
mp 840 8078 8849
intro 8850
dne 8851
mp 876 1673 8852
intro 8853
imp 196 2873
+ 6033 1
= 8856 17
imp 8857 89
imp 384 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 234 8863
imp 8864 89
imp 8855 8865
imp 8866 89
spec 874 0 1673
mp 8855 1673 6030
mp 8864 8869 8176
intro 8870
mp 8867 8868 8871
intro 8872
mp 876 1673 8873
intro 8874
mp 197 8854 8875
intro 8876
dne 8877
gen 8878
gen 8879
mp 878 8815 8880
intro 8881
mp 847 1673 8216
spec 857 1 1673
mp 835 8884 1673
intro 8885
intro 8886
mp 860 8883 8887
intro 8888
intro 8889
gen 8890
gen 8891
gen 8892
gen 8893
mp 868 8882 8894
intro 8895
spec 342 1 1673
mp 234 8897 1673
imp 8246 89
all 8899
imp 8900 89
imp 8258 89
all 8902
imp 8903 89
subst 938 5 198 1673 1855
= 7 173
imp 8906 89
all 8907
imp 8908 89
+ 8631 5
= 8910 132
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8909 8915
imp 8916 89
imp 8917 89
all 8918
spec 305 1 1673
spec 304 17 8920
= 7 566
imp 8922 89
all 8923
imp 8924 89
+ 8642 1
= 8926 369
imp 8927 89
imp 8925 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
= 7 568
imp 8937 89
all 8938
imp 8939 89
+ 573 1
= 8941 517
imp 8942 89
imp 8940 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
spec 8949 1 1673
imp 591 8912
imp 8953 89
spec 8931 5 1673
mp 591 1673 1673
mp 8911 8956 1673
intro 8957
mp 8954 8955 8958
intro 8959
mp 8933 8952 8960
intro 8961
mp 8951 1673 8962
intro 8963
gen 8964
mp 8913 1673 8965
intro 8966
dne 8967
intro 8968
mp 8914 1673 1673
intro 8970
intro 8971
mp 8916 1673 8972
intro 8973
dne 8974
mp 8914 8969 8975
intro 8976
mp 8909 1673 1673
intro 8978
intro 8979
mp 8916 1673 8980
intro 8981
dne 8982
mp 8909 8977 8983
intro 8984
mp 8917 8985 1673
mp 8936 1673 8986
intro 8987
gen 8988
mp 8919 8921 8989
intro 8990
dne 8991
subst 8904 198 5 8905 8992
mp 8901 1673 8993
intro 8994
gen 8995
mp 201 8898 8996
intro 8997
dne 8998
intro 8999
gen 9000
gen 9001
mp 844 8896 9002
intro 9003
= 1060 7276
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
= 4090 6361
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
spec 9016 1 1673
= 810 808
spec 9006 5 1673
+ 132 3935
= 1 9022
refl 808
law 9024
subst 9023 808 810 1673 9025
mp 9020 9021 9026
intro 9027
mp 9008 9019 9028
intro 9029
mp 9018 1673 9030
intro 9031
gen 9032
mp 813 1673 9033
intro 9034
dne 9035
mp 9011 1673 9036
intro 9037
gen 9038
mp 816 1673 9039
intro 9040
dne 9041
intro 9042
gen 9043
gen 9044
gen 9045
mp 830 9004 9046
intro 9047
= 809 117
imp 9049 89
all 9050
imp 9051 89
+ 117 151
= 809 9053
imp 9054 89
all 9055
imp 9056 89
= 809 151
imp 9058 89
all 9059
imp 9060 89
= 982 7465
imp 9062 89
all 9063
imp 9064 89
= 982 132
imp 9066 89
all 9067
imp 9068 89
imp 9065 9069
imp 7508 9070
= 1143 18
imp 9072 89
all 9073
imp 9074 89
= 1143 17
imp 9076 89
all 9077
imp 9078 89
imp 9075 9079
imp 7549 9080
all 9081
spec 789 117 1673
spec 9082 17 9083
spec 9071 153 9084
= 153 153
spec 9059 5 1673
refl 153
law 9088
mp 9086 9087 9089
intro 9090
mp 9061 9085 9091
= 243 791
spec 9055 1 1673
= 807 1
= 1 9053
refl 791
law 9097
subst 9096 791 792 1673 9098
+ 0 807
= 1 9100
= 9100 1
+ 0 1432
spec 3 1432 1673
= 9100 2
spec 4389 1 4390
refl 792
law 9107
subst 9105 243 1432 9106 9108
subst 9102 9103 1432 9104 9109
subst 9101 792 1432 9110 9108
subst 9095 1432 792 9111 9106
subst 9095 792 791 9099 9112
mp 9093 9094 9113
intro 9114
mp 9057 9092 9115
mp 9052 1673 9116
intro 9117
gen 9118
mp 795 1673 9119
intro 9120
dne 9121
mp 247 1673 9122
intro 9123
gen 9124
mp 798 1673 9125
intro 9126
dne 9127
intro 9128
gen 9129
gen 9130
mp 806 9048 9131
intro 9132
= 243 7305
imp 9134 89
all 9135
imp 9136 89
= 809 17
imp 9138 89
all 9139
imp 9140 89
= 809 18
imp 9142 89
all 9143
imp 9144 89
imp 9145 5952
imp 9141 9146
= 982 17
imp 9148 89
all 9149
imp 9150 89
= 982 18
imp 9152 89
all 9153
imp 9154 89
imp 9155 7508
imp 9151 9156
all 9157
spec 784 17 1673
spec 9158 1 9159
spec 9147 5 9160
mp 780 9161 1673
spec 2508 1 2509
subst 5952 8 13 9163 1673
mp 9137 9162 9164
intro 9165
intro 9166
gen 9167
gen 9168
gen 9169
mp 790 9133 9170
intro 9171
= 809 1013
imp 9173 89
all 9174
= 982 117
imp 9176 89
all 9177
imp 9178 89
+ 7668 1
= 9180 132
imp 9181 89
all 9182
imp 9183 89
spec 92 132 1673
subst 7549 0 17 8212 9185
intro 9186
= 118 0
imp 9188 89
all 9189
imp 9190 89
spec 771 17 1673
+ 0 132
= 7408 9193
imp 9194 89
all 9195
imp 9196 89
+ 0 5
= 7860 9198
imp 9199 89
all 9200
imp 9201 89
= 133 0
imp 9203 89
all 9204
imp 9205 89
imp 9202 9206
+ 480 1
= 9208 18
imp 9209 89
all 9210
imp 9211 89
imp 9212 8017
all 9213
spec 171 17 1673
spec 9214 0 9215
spec 9207 117 9216
= 9180 9193
imp 9218 89
all 9219
imp 9220 89
= 7408 7668
imp 9222 89
all 9223
imp 9224 89
+ 369 132
= 7422 9226
imp 9227 89
all 9228
imp 9229 89
+ 9226 1
= 9231 5
imp 9232 89
all 9233
imp 9234 89
imp 9235 7434
imp 9230 9236
+ 0 117
spec 7449 1013 7450
spec 9237 9238 9239
= 981 1013
= 7407 1
imp 9242 7434
spec 115 981 1673
spec 9243 1013 9244
= 1 7668
spec 4210 17 4211
refl 1013
law 9248
subst 9246 1013 981 9247 9249
mp 9241 9245 9250
mp 9225 9240 9251
= 133 9193
imp 9253 89
all 9254
imp 9255 89
= 9231 369
imp 9257 89
all 9258
imp 9259 89
imp 7464 9235
imp 9260 9261
+ 517 369
+ 9263 1
= 9264 17
imp 9265 89
all 9266
imp 9267 89
= 9264 5
imp 9269 89
all 9270
imp 9271 89
imp 113 9272
imp 9268 9273
all 9274
spec 130 1013 1673
spec 9275 117 9276
spec 9262 9238 9277
mp 9184 9278 1673
= 117 9238
imp 4921 7464
spec 115 117 1673
spec 9281 9238 9282
= 1 9193
spec 3 117 1673
refl 9238
law 9286
subst 9284 9238 117 9285 9287
mp 9280 9283 9288
mp 9256 9279 9289
mp 9221 9252 9290
mp 9197 9217 9291
mp 9191 9192 9292
mp 845 9187 9293
intro 9294
= 6095 132
imp 9296 89
all 9297
imp 9298 89
= 9180 979
imp 9300 89
all 9301
imp 9302 89
= 9231 3933
imp 9304 89
all 9305
imp 9306 89
+ 3933 1
= 9308 5
imp 9309 89
all 9310
imp 9311 89
imp 9312 9235
imp 9307 9313
spec 9275 809 9276
spec 9314 117 9315
= 1013 809
= 7668 1
imp 9318 9235
spec 115 1013 1673
spec 9319 809 9320
= 1 979
refl 809
law 9323
subst 9322 809 1013 1673 9324
mp 9317 9321 9325
mp 9303 9316 9326
= 8305 132
imp 9328 89
all 9329
imp 9330 89
= 6095 3935
imp 9332 89
all 9333
imp 9334 89
= 9308 3634
imp 9336 89
all 9337
imp 9338 89
+ 3634 1
= 9340 5
imp 9341 89
all 9342
imp 9343 89
imp 9344 9312
imp 9339 9345
+ 6798 1
= 9347 17
imp 9348 89
all 9349
imp 9350 89
= 9347 5
imp 9352 89
all 9353
imp 9354 89
imp 113 9355
imp 9351 9356
all 9357
spec 130 809 1673
spec 9358 807 9359
spec 9346 117 9360
= 6845 517
imp 9362 89
all 9363
imp 9364 89
= 9308 1141
imp 9366 89
all 9367
imp 9368 89
imp 113 9369
imp 9365 9370
= 4816 524
imp 9372 89
all 9373
imp 9374 89
+ 3953 1
= 9376 3829
imp 9377 89
all 9378
imp 9379 89
imp 113 9380
imp 9375 9381
all 9382
= 4825 117
imp 9384 89
all 9385
imp 9386 89
+ 6803 1
= 9388 153
imp 9389 89
all 9390
imp 9391 89
imp 113 9392
imp 9387 9393
all 9394
all 9395
spec 162 132 1673
spec 9396 132 9397
spec 9383 1 9398
spec 9371 5 9399
spec 97 132 1673
mp 7475 9400 9401
imp 277 269
spec 211 5 1673
spec 9403 1 9404
mp 205 9405 1673
mp 209 9402 9406
mp 9335 9361 9407
= 807 117
= 3935 1
imp 9410 9344
spec 115 807 1673
spec 9411 117 9412
mp 9409 9413 1673
mp 9331 9408 9414
mp 9299 9327 9415
mp 9184 9295 9416
mp 9179 1673 9417
intro 9418
= 1143 132
imp 9420 89
all 9421
imp 9422 89
spec 9421 1 1673
= 7276 7668
+ 1 1141
= 9426 4209
= 1141 132
imp 9427 9428
+ 1 3953
= 9430 13
= 3953 5
imp 9431 9432
all 9433
spec 46 982 1673
spec 9434 117 9435
spec 9429 132 9436
= 1142 1
+ 3935 982
+ 3634 1141
= 9440 1
* 369 25
* 517 140
= 9443 1
= 9443 1143
refl 9442
law 9446
subst 9445 25 5 1673 9447
subst 9444 979 7668 1673 9448
= 1 9443
* 517 118
+ 3634 1143
= 9451 9452
* 524 8
+ 3829 3831
= 9454 9455
all 9456
spec 74 369 1673
spec 9457 17 9458
spec 9453 1 9459
subst 9450 9442 9439 9460 9447
subst 9441 9442 7668 9449 9461
= 1142 9426
= 1 3634
refl 3935
law 9465
subst 9464 3935 132 1673 9466
refl 7276
law 9468
subst 9463 132 3935 9467 9469
subst 9438 9439 7668 9462 9470
mp 9425 9437 9471
mp 9176 9424 9472
intro 9473
mp 9423 1673 9474
intro 9475
gen 9476
mp 112 1673 9477
intro 9478
dne 9479
mp 9179 1673 9480
intro 9481
mp 205 9419 9482
intro 9483
dne 9484
mp 9179 1673 9485
intro 9486
gen 9487
mp 9175 1673 9488
intro 9489
dne 9490
mp 9141 1673 9491
intro 9492
gen 9493
mp 246 1673 9494
intro 9495
dne 9496
intro 9497
intro 9498
gen 9499
gen 9500
gen 9501
mp 785 9172 9502
intro 9503
spec 219 1 1673
spec 218 0 9505
mp 770 9506 1673
mp 102 9507 8032
intro 9508
gen 9509
mp 772 9504 9510
intro 9511
spec 3384 1 1673
subst 938 5 752 1673 1855
subst 1727 752 5 9514 1821
mp 757 9513 9515
intro 9516
mp 3386 1673 9517
intro 9518
gen 9519
mp 755 1673 9520
intro 9521
dne 9522
intro 9523
mp 761 1673 9524
spec 1538 1 1673
subst 2757 734 5 1673 1819
subst 899 734 752 1821 9527
mp 753 9526 9528
intro 9529
mp 1540 1673 9530
intro 9531
gen 9532
mp 759 1673 9533
intro 9534
dne 9535
intro 9536
mp 762 9525 9537
intro 9538
gen 9539
mp 766 9512 9540
intro 9541
= 8 51
imp 9543 89
all 9544
imp 9545 89
spec 218 51 9505
spec 257 1 1673
spec 256 51 9548
mp 743 1673 1673
intro 9550
intro 9551
mp 745 1673 9552
intro 9553
dne 9554
spec 225 51 1673
mp 729 9555 9556
mp 733 1673 1673
intro 9558
intro 9559
mp 741 9557 9560
intro 9561
dne 9562
mp 733 9549 9563
mp 9546 9547 9564
mp 234 9565 8037
intro 9566
intro 9567
gen 9568
gen 9569
mp 751 9542 9570
intro 9571
imp 368 273
imp 234 9573
all 9574
= 7477 5
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9575 9580
imp 9581 89
imp 9582 89
imp 234 9583
imp 9584 89
imp 9585 89
all 9586
+ 517 117
+ 9588 1
= 9589 5
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 276 9594
imp 9595 89
imp 9596 89
imp 234 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
spec 286 118 1673
spec 9602 5 9603
= 567 1406
imp 9605 89
all 9606
imp 9607 89
+ 1411 132
= 17 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9608 9614
imp 9615 89
* 173 695
s 9617
= 7 9618
imp 9619 89
all 9620
imp 9621 89
* 1 9618
+ 9623 5
= 2161 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9622 9629
imp 9630 89
imp 9631 330
imp 1385 9632
all 9633
all 9634
imp 9635 89
imp 9616 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 704 655
imp 688 9645
all 9646
all 9647
imp 9648 89
all 9649
= 8 369
imp 9651 89
all 9652
imp 9653 89
imp 9654 273
imp 234 9655
all 9656
imp 9631 655
imp 1385 9658
all 9659
all 9660
imp 9661 89
all 9662
imp 9663 89
imp 8603 9664
imp 9657 9665
imp 234 9666
= 4816 5
imp 9668 89
all 9669
imp 9670 89
* 173 2161
s 9672
= 7 9673
imp 9674 89
all 9675
imp 9676 89
* 1 9673
+ 9678 5
= 3020 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
imp 9686 655
imp 516 9687
all 9688
all 9689
imp 9690 89
all 9691
imp 9692 89
imp 9671 9693
imp 276 9694
imp 234 9695
all 9696
= 4606 526
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 523 9702
imp 9703 89
imp 9704 655
imp 516 9705
all 9706
all 9707
imp 9708 89
all 9709
imp 9710 89
imp 4829 9711
imp 276 9712
imp 234 9713
all 9714
all 9715
spec 668 132 1673
spec 9716 117 9717
spec 9697 17 9718
spec 9667 1 9719
mp 234 9720 1673
mp 9575 9721 1673
= 4281 7476
imp 9723 89
all 9724
imp 9725 89
= 6845 9588
imp 9727 89
all 9728
imp 9729 89
imp 9593 8603
imp 9730 9731
= 4816 17
imp 9733 89
all 9734
imp 9735 89
imp 113 9671
imp 9736 9737
all 9738
spec 130 132 1673
spec 9739 7465 9740
spec 9732 1 9741
= 7465 7465
spec 9724 5 1673
refl 7465
law 9745
mp 9743 9744 9746
intro 9747
mp 9726 9742 9748
mp 9579 9749 1673
mp 7464 9722 9750
= 4892 2971
imp 9752 89
all 9753
imp 9754 89
+ 2976 369
= 17 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9755 9761
imp 9762 89
imp 9686 330
imp 2966 9764
all 9765
all 9766
imp 9767 89
imp 9763 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
* 568 117
s 9777
= 567 9778
imp 9779 89
all 9780
imp 9781 89
* 1 9778
+ 9783 132
= 5 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9782 9789
imp 9790 89
= 7 386
imp 9792 89
all 9793
imp 9794 89
* 1 386
+ 9796 5
= 132 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9795 9802
imp 9803 89
= 117 9797
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9795 9809
imp 9810 89
imp 9804 9811
imp 1385 9812
all 9813
all 9814
imp 9815 89
imp 9791 9816
imp 9817 89
imp 9818 89
all 9819
imp 9654 421
imp 234 9821
all 9822
imp 8607 502
imp 234 9824
all 9825
* 1330 132
s 9827
= 174 9828
imp 9829 89
all 9830
imp 9831 89
* 1 9828
+ 9833 17
= 5 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9832 9839
imp 9840 89
= 369 526
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 523 9846
imp 9847 89
imp 9848 540
imp 2966 9849
all 9850
all 9851
imp 9852 89
imp 9841 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 269 9858
imp 9826 9859
imp 498 9860
imp 269 373
imp 234 9862
all 9863
= 5 4959
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 4958 9869
imp 9870 89
= 517 697
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 694 9876
imp 9877 89
= 117 697
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 694 9883
imp 9884 89
imp 9878 9885
imp 516 9886
all 9887
all 9888
imp 9889 89
imp 9871 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 368 9895
imp 9864 9896
imp 364 9897
all 9898
spec 556 1 1673
spec 555 5 9900
spec 9899 117 9901
spec 9861 17 9902
mp 230 9903 1673
mp 9823 9904 1673
= 9589 17
imp 9906 89
all 9907
imp 9908 89
= 118 9588
imp 9910 89
all 9911
imp 9912 89
+ 524 132
= 133 9914
imp 9915 89
all 9916
imp 9917 89
+ 9914 1
= 9919 5
imp 9920 89
all 9921
imp 9922 89
imp 9923 640
imp 9918 9924
spec 8020 7476 8021
spec 9925 5 9926
= 7355 7476
spec 9911 369 1673
spec 6891 369 6892
mp 9928 9929 9930
intro 9931
mp 9913 9927 9932
mp 9909 9933 1673
mp 122 9905 9934
= 5000 4538
imp 9936 89
all 9937
imp 9938 89
+ 4543 517
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
* 173 3020
s 9948
= 7 9949
imp 9950 89
all 9951
imp 9952 89
* 1 9949
+ 9954 5
= 4606 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9953 9960
imp 9961 89
imp 9962 330
imp 4533 9963
all 9964
all 9965
imp 9966 89
imp 9947 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
spec 9973 1 1673
imp 9631 9811
imp 1385 9977
all 9978
all 9979
imp 9980 89
imp 9791 9981
imp 9982 89
spec 9771 17 1673
mp 9791 1673 1673
* 288 517
s 9986
= 7 9987
imp 9988 89
all 9989
imp 9990 89
* 1 9987
+ 9992 5
= 369 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9991 9998
imp 9999 89
= 132 9993
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9991 10005
imp 10006 89
imp 10000 10007
imp 4824 10008
= 369 697
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 694 10014
imp 10015 89
imp 9878 10016
imp 4533 10017
all 10018
spec 10019 5 1673
spec 10009 1 10020
mp 1385 10021 1673
* 288 2161
s 10023
= 7 10024
imp 10025 89
all 10026
imp 10027 89
* 1 10024
+ 10029 5
= 3020 10030
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 10028 10035
imp 10036 89
imp 10037 10000
imp 4824 10038
imp 9962 9878
imp 4533 10040
all 10041
spec 10042 5 1673
spec 10039 1 10043
mp 1385 10044 1673
mp 9631 10045 1673
mp 9804 10022 10046
intro 10047
intro 10048
gen 10049
gen 10050
mp 9980 9985 10051
intro 10052
mp 9983 9984 10053
intro 10054
mp 9773 9976 10055
intro 10056
intro 10057
mp 9815 1673 1673
intro 10059
intro 10060
mp 9817 1673 10061
intro 10062
dne 10063
mp 9815 10058 10064
intro 10065
intro 9985
intro 10067
mp 9817 1673 10068
intro 10069
dne 10070
mp 9791 10066 10071
intro 10072
mp 9818 10073 1673
mp 9975 1673 10074
intro 10075
gen 10076
mp 9820 9935 10077
intro 10078
dne 10079
mp 9776 1673 10080
intro 10081
gen 10082
mp 9650 9751 10083
intro 10084
dne 10085
intro 10086
mp 9579 1673 1673
intro 10088
intro 10089
mp 9581 1673 10090
intro 10091
dne 10092
mp 9579 10087 10093
intro 10094
mp 9575 1673 1673
intro 10096
intro 10097
mp 9581 1673 10098
intro 10099
dne 10100
mp 9575 10095 10101
intro 10102
mp 9582 1673 1673
intro 10104
intro 10105
mp 9584 1673 10106
intro 10107
dne 10108
mp 9582 10103 10109
intro 10110
mp 234 1673 1673
intro 10112
intro 10113
mp 9584 1673 10114
intro 10115
dne 10116
mp 234 10111 10117
intro 10118
mp 9585 10119 1673
mp 9644 1673 10120
intro 10121
gen 10122
mp 9587 9604 10123
intro 10124
dne 10125
gen 10126
gen 10127
gen 10128
gen 10129
mp 721 9572 10130
intro 10131
imp 704 9811
imp 5492 10133
all 10134
all 10135
imp 10136 89
all 10137
imp 10138 89
imp 269 10139
all 10140
= 25 17
imp 10142 89
all 10143
imp 10144 89
spec 10140 5 1673
spec 97 5 1673
mp 10145 10146 10147
intro 10148
= 174 566
imp 10150 89
all 10151
imp 10152 89
imp 10153 10133
all 10154
all 10155
imp 10156 89
all 10157
imp 10158 89
imp 428 10159
imp 10140 10160
all 10161
= 2 17
imp 10163 89
all 10164
imp 10165 89
imp 1279 656
all 10167
all 10168
imp 10169 89
all 10170
imp 10171 89
imp 10166 10172
ind 10140
= 517 9797
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 9795 10179
imp 10180 89
= 0 323
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 312 10186
imp 10187 89
imp 10181 10188
imp 1279 10189
all 10190
all 10191
spec 10170 0 1673
= 670 0
imp 10194 89
all 10195
imp 10196 89
imp 102 2647
imp 10197 10198
spec 4842 0 4843
spec 10199 5 10200
mp 1279 10201 1673
spec 102 5 1673
mp 10166 10202 10203
mp 7332 7333 10204
intro 10205
dne 10206
intro 10207
intro 10208
gen 10209
gen 10210
mp 10192 10193 10211
intro 10212
intro 10213
mp 10173 10174 10214
mp 269 1673 1673
= 174 568
imp 10217 89
all 10218
imp 10219 89
imp 9631 540
imp 10220 10221
all 10222
all 10223
imp 10224 89
all 10225
imp 10226 89
= 524 9993
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 9991 10232
imp 10233 89
imp 10234 89
all 10235
imp 704 89
all 10237
imp 10238 89
= 2161 323
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 312 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
all 10249
spec 340 369 1673
spec 10250 132 10251
spec 10239 5 10252
imp 9686 9885
imp 1334 10254
all 10255
all 10256
imp 10257 89
all 10258
imp 10259 89
* 566 369
s 10261
= 174 10262
imp 10263 89
all 10264
imp 10265 89
* 1 10262
+ 10267 17
= 5 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10266 10273
imp 10274 89
imp 10016 9885
imp 688 10276
all 10277
all 10278
imp 10279 89
imp 10275 10280
imp 10281 89
imp 10282 89
all 10283
= 59 517
imp 10285 89
all 10286
imp 10287 89
imp 9654 10288
imp 234 10289
all 10290
* 568 517
s 10292
= 174 10293
imp 10294 89
all 10295
imp 10296 89
* 1 10293
+ 10298 17
= 5 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10297 10304
imp 10305 89
= 517 9624
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 9622 10311
imp 10312 89
= 117 9624
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 9622 10318
imp 10319 89
imp 10313 10320
imp 1385 10321
all 10322
all 10323
imp 10324 89
imp 10306 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 9654 10330
imp 10291 10331
imp 1115 10332
= 59 524
imp 10334 89
all 10335
imp 10336 89
imp 269 10337
imp 234 10338
all 10339
* 288 524
s 10341
= 174 10342
imp 10343 89
all 10344
imp 10345 89
* 1 10342
+ 10347 17
= 5 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 10346 10353
imp 10354 89
= 524 9679
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 9677 10360
imp 10361 89
= 117 9679
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 9677 10367
imp 10368 89
imp 10362 10369
imp 516 10370
all 10371
all 10372
imp 10373 89
imp 10355 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 8607 10379
imp 10340 10380
imp 5831 10381
all 10382
= 695 526
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 523 10388
imp 10389 89
imp 10390 540
imp 516 10391
all 10392
all 10393
imp 10394 89
imp 512 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 269 10400
imp 505 10401
imp 498 10402
all 10403
all 10404
spec 556 5 1673
spec 10405 117 10406
spec 10383 17 10407
spec 10333 1 10408
mp 364 10409 1673
= 8 524
imp 10411 89
all 10412
imp 10413 89
imp 10414 10288
imp 234 10415
spec 10416 1 1673
mp 234 10417 1673
= 133 517
imp 10419 89
all 10420
imp 10421 89
= 25 369
imp 10423 89
all 10424
imp 10425 89
imp 7464 113
imp 10426 10427
spec 130 1 1673
spec 129 117 10429
spec 10428 369 10430
mp 368 10431 1673
mp 10422 10432 1673
mp 8607 10418 10433
intro 10434
intro 10435
gen 10436
mp 376 10410 10437
= 4816 132
imp 10439 89
all 10440
imp 10441 89
= 25 695
imp 10443 89
all 10444
imp 10445 89
imp 4829 113
imp 10446 10447
spec 129 517 10429
spec 10448 117 10449
* 566 524
s 10451
= 7 10452
imp 10453 89
all 10454
imp 10455 89
* 1 10452
+ 10457 5
= 695 10458
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
imp 10456 10463
imp 10464 89
= 8 695
imp 10466 89
all 10467
imp 10468 89
imp 10465 10469
= 8 2161
imp 10471 89
all 10472
imp 10473 89
imp 9631 10474
all 10475
= 3020 323
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 312 10481
imp 10482 89
= 8 3020
imp 10484 89
all 10485
imp 10486 89
imp 10483 10487
all 10488
all 10489
spec 561 517 1673
spec 10490 369 10491
spec 10476 17 10492
spec 10470 1 10493
mp 10234 10494 1673
mp 10414 10450 10495
mp 10442 10496 1673
mp 368 10438 10497
imp 9962 10320
imp 2931 10499
all 10500
all 10501
imp 10502 89
all 10503
imp 10504 89
spec 10503 1 1673
imp 5783 89
= 670 524
imp 10508 89
all 10509
imp 10510 89
* 288 695
s 10512
= 7 10513
imp 10514 89
all 10515
imp 10516 89
* 1 10513
+ 10518 5
= 517 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10517 10524
imp 10525 89
= 132 10519
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 10517 10531
imp 10532 89
imp 10526 10533
imp 10511 10534
= 369 9679
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 9677 10540
imp 10541 89
imp 10362 10542
imp 2966 10543
all 10544
spec 10545 5 1673
spec 10535 1 10546
mp 688 10547 1673
* 288 3020
s 10549
= 7 10550
imp 10551 89
all 10552
imp 10553 89
* 1 10550
+ 10555 5
= 4606 10556
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
imp 10554 10561
imp 10562 89
imp 10563 10526
imp 10511 10564
* 173 4606
s 10566
= 7 10567
imp 10568 89
all 10569
imp 10570 89
v n12
* 1 10567
+ 10573 5
= 10572 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10571 10579
imp 10580 89
imp 10581 10362
imp 2966 10582
all 10583
spec 10584 5 1673
spec 10565 1 10585
mp 688 10586 1673
mp 9686 10587 1673
mp 10016 10548 10588
intro 10589
= 25 517
imp 10591 89
all 10592
imp 10593 89
imp 900 2647
imp 126 10595
spec 215 5 1673
spec 10596 369 10597
= 670 6
imp 10599 89
all 10600
imp 10601 89
imp 10602 126
spec 257 5 1673
spec 10603 369 10604
mp 1334 10605 1673
mp 10594 10598 10606
mp 10507 10607 1673
mp 688 10590 10608
mp 9885 1673 10609
intro 10610
* 6 695
s 10612
= 174 10613
imp 10614 89
all 10615
imp 10616 89
* 1 10613
+ 10618 17
= 132 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
subst 938 5 369 1673 1855
* 1330 2161
s 10628
= 7 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 5
= 3020 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
* 2927 695
s 10643
= 7 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 5
= 132 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
= 567 10629
imp 10658 89
all 10659
imp 10660 89
+ 10634 132
= 3020 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 10661 10667
imp 10668 89
* 2927 3020
s 10670
= 4892 10671
imp 10672 89
all 10673
imp 10674 89
* 1 10671
+ 10676 369
= 4606 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10675 10682
imp 10683 89
= 7 10671
imp 10685 89
all 10686
imp 10687 89
+ 10676 5
= 4606 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10688 10694
imp 10695 89
imp 10696 4921
imp 10684 10697
* 4626 4606
s 10699
= 174 10700
imp 10701 89
all 10702
imp 10703 89
* 1 10700
+ 10705 17
= 10572 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10704 10711
imp 10712 89
= 7 10700
imp 10714 89
all 10715
imp 10716 89
+ 10705 5
= 10572 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10717 10723
imp 10724 89
imp 10725 109
imp 10713 10726
all 10727
* 288 10572
s 10729
= 174 10730
imp 10731 89
all 10732
imp 10733 89
v n13
* 1 10730
+ 10736 17
= 10735 10737
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 10734 10742
imp 10743 89
= 7 10730
imp 10745 89
all 10746
imp 10747 89
+ 10736 5
= 10735 10749
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 10748 10754
imp 10755 89
imp 10756 109
imp 10744 10757
all 10758
all 10759
v n14
= 10761 467
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 465 10766
imp 10767 89
= 10761 622
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 621 10773
imp 10774 89
imp 10775 109
imp 10768 10776
all 10777
all 10778
all 10779
spec 635 2161 1673
spec 10780 695 10781
spec 10760 369 10782
spec 10728 117 10783
spec 10698 1 10784
mp 10669 10785 1673
mp 10642 10786 1673
subst 10657 117 1 10787 1673
intro 10788
* 6 3020
s 10790
= 174 10791
imp 10792 89
all 10793
imp 10794 89
* 1 10791
+ 10796 17
= 4606 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10795 10802
imp 10803 89
refl 369
law 10805
subst 8117 369 5 10627 10806
subst 10804 5 369 10807 1673
mp 10642 10789 10808
subst 10626 369 5 10627 10809
mp 9885 1673 10810
intro 10811
mp 10507 10611 10812
intro 10813
dne 10814
intro 10815
intro 10816
gen 10817
gen 10818
mp 10257 10506 10819
intro 10820
intro 10821
mp 10279 1673 1673
intro 10823
intro 10824
mp 10281 1673 10825
intro 10826
dne 10827
mp 10279 10822 10828
intro 10829
mp 10275 1673 1673
intro 10831
intro 10832
mp 10281 1673 10833
intro 10834
dne 10835
mp 10275 10830 10836
intro 10837
mp 10282 10838 1673
mp 10505 1673 10839
intro 10840
gen 10841
mp 10284 10498 10842
intro 10843
dne 10844
mp 10260 1673 10845
intro 10846
gen 10847
mp 10236 10253 10848
intro 10849
dne 10850
mp 10227 1673 10851
intro 10852
gen 10853
mp 10138 10216 10854
intro 10855
dne 10856
intro 10857
imp 191 113
imp 7387 10859
spec 129 198 10429
spec 10860 17 10861
spec 107 1 1673
mp 107 10862 10863
mp 428 10864 1673
mp 269 10858 10865
intro 10866
intro 10867
gen 10868
mp 10162 10215 10869
mp 10141 10149 10870
intro 10871
intro 10872
intro 10873
gen 10874
gen 10875
gen 10876
gen 10877
mp 669 10132 10878
intro 10879
+ 475 5
= 10881 369
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 621 10886
imp 10887 89
+ 475 17
= 10889 369
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 465 10894
imp 10895 89
= 670 10262
imp 10897 89
all 10898
imp 10899 89
* 10262 1
+ 10901 117
= 10902 517
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10900 10907
imp 10908 89
= 7 10262
imp 10910 89
all 10911
imp 10912 89
+ 10901 5
= 10914 517
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 899
imp 10909 10922
* 10293 1
+ 10924 17
= 10925 524
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 10297 10930
imp 10931 89
= 7 10293
imp 10933 89
all 10934
imp 10935 89
+ 10924 5
= 10937 524
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10936 10942
imp 10943 89
imp 10944 109
imp 10932 10945
all 10946
= 592 695
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 591 10952
imp 10953 89
= 294 695
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 292 10959
imp 10960 89
imp 10961 109
imp 10954 10962
all 10963
all 10964
spec 611 132 1673
spec 10965 307 10966
spec 10947 5 10967
spec 10923 1 10968
+ 10267 5
= 517 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10913 10975
imp 10976 89
imp 10977 10921
* 519 1
+ 10979 5
= 10980 524
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 523 10985
imp 10986 89
imp 533 10987
all 10988
= 695 323
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 312 10994
imp 10995 89
= 314 695
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 312 11001
imp 11002 89
imp 10996 11003
all 11004
all 11005
spec 616 132 1673
spec 11006 117 11007
spec 10989 17 11008
spec 10978 5 11009
mp 474 11010 1673
mp 10896 10969 11011
spec 10978 1 11009
mp 629 11013 1673
mp 10888 11012 11014
intro 11015
intro 11016
gen 11017
gen 11018
gen 11019
gen 11020
gen 11021
mp 636 10880 11022
intro 11023
mp 312 1673 1673
intro 11025
intro 11026
mp 329 1673 11027
intro 11028
dne 11029
mp 312 1673 11030
mp 327 1673 1673
intro 11032
intro 11033
mp 329 1673 11034
intro 11035
dne 11036
spec 10891 1 1673
* 433 5
+ 11039 17
= 11040 1
subst 2007 132 323 1673 8736
= 11040 42
= 475 466
spec 66 308 1673
spec 11044 1 11045
refl 314
law 11047
subst 11043 313 322 11046 11048
subst 11041 323 132 11042 11049
mp 315 11038 11050
intro 11051
mp 10893 1673 11052
intro 11053
gen 11054
mp 326 11037 11055
intro 11056
dne 11057
mp 318 11031 11058
intro 11059
intro 11060
gen 11061
gen 11062
gen 11063
gen 11064
mp 617 11024 11065
intro 11066
imp 578 89
all 11068
+ 573 17
= 574 11070
= 4209 6890
= 132 117
imp 11072 11073
spec 8728 17 8729
spec 11074 573 11075
+ 4571 132
= 11077 1
= 517 1
* 568 1
+ 11080 117
+ 4571 117
= 11081 11082
= 670 568
imp 11084 89
all 11085
imp 11086 89
= 567 1330
imp 11088 89
all 11089
imp 11090 89
+ 1405 117
= 11092 517
+ 11080 132
= 11094 517
imp 11095 209
imp 11093 11096
imp 11091 11097
= 4892 2927
imp 11099 89
all 11100
imp 11101 89
+ 2970 132
= 11103 524
* 1330 1
+ 11105 369
= 11106 524
imp 11107 209
imp 11104 11108
imp 11102 11109
all 11110
= 5000 4626
imp 11112 89
all 11113
imp 11114 89
+ 4537 369
= 11116 695
* 2927 1
+ 11118 17
= 11119 695
imp 11120 209
imp 11117 11121
imp 11115 11122
all 11123
all 11124
= 567 4791
imp 11126 89
all 11127
imp 11128 89
+ 4627 117
= 11130 2161
* 4626 1
+ 11132 17
= 11133 2161
imp 11134 209
imp 11131 11135
imp 11129 11136
all 11137
all 11138
all 11139
all 8658
spec 586 369 1673
spec 11141 132 11142
spec 11140 17 11143
spec 11125 117 11144
spec 11111 1 11145
spec 11098 5 11146
mp 11087 11147 1673
mp 578 11148 1673
mp 575 11149 1673
mp 113 7229 11150
= 4892 1330
imp 11152 89
all 11153
imp 11154 89
= 11077 517
= 11081 517
imp 11157 269
imp 11156 11158
imp 11155 11159
= 5000 2927
imp 11161 89
all 11162
imp 11163 89
+ 2970 369
= 11165 524
+ 11105 132
= 11167 524
imp 11168 209
imp 11166 11169
imp 11164 11170
all 11171
= 8702 4626
imp 11173 89
all 11174
imp 11175 89
+ 4537 517
= 11177 695
imp 11178 11121
imp 11176 11179
all 11180
all 11181
spec 11140 117 11143
spec 11182 17 11183
spec 11172 5 11184
spec 11160 1 11185
mp 572 11186 1673
mp 575 11187 1673
mp 578 11188 1673
mp 209 11151 11189
subst 938 5 1 11190 1855
subst 724 1 5 11191 1921
refl 11070
law 11193
subst 11083 5 1 11192 11194
= 1 11092
refl 577
law 11197
subst 11196 577 369 1673 11198
subst 11079 577 11070 11195 11199
subst 11078 369 11070 11200 1673
mp 11071 11076 11201
mp 6072 1673 11202
intro 11203
gen 11204
mp 11069 1673 11205
intro 11206
dne 11207
mp 37 1673 11208
intro 11209
gen 11210
mp 595 1673 11211
intro 11212
dne 11213
intro 11214
mp 603 1673 1673
intro 11216
intro 11217
mp 605 1673 11218
intro 11219
dne 11220
mp 603 11215 11221
intro 11222
mp 292 1673 1673
intro 11224
intro 11225
mp 605 1673 11226
intro 11227
dne 11228
mp 292 11223 11229
intro 11230
mp 606 11231 1673
intro 11232
mp 596 1673 1673
intro 11234
intro 11235
mp 598 1673 11236
intro 11237
dne 11238
mp 596 11233 11239
intro 11240
intro 8956
intro 11242
mp 598 1673 11243
intro 11244
dne 11245
mp 591 11241 11246
intro 11247
mp 599 11248 1673
intro 11249
intro 11250
gen 11251
gen 11252
gen 11253
gen 11254
mp 612 11067 11255
intro 11256
s 11077
+ 11258 1
= 11259 11077
imp 11260 89
all 11261
imp 11262 89
spec 186 574 1673
+ 11092 1
= 11265 11077
imp 11266 89
all 11267
imp 11268 89
= 11259 11092
imp 11270 89
all 11271
imp 11272 89
+ 5005 369
s 11274
+ 11275 1
* 1330 17
+ 11277 132
= 11276 11278
imp 11279 89
all 11280
imp 11281 89
+ 11278 1
= 11283 5
imp 11284 89
all 11285
imp 11286 89
= 11276 5
imp 11288 89
all 11289
imp 11290 89
imp 11287 11291
imp 11282 11292
* 2927 132
+ 11294 517
s 11295
+ 11296 1
= 11297 17
imp 11298 89
all 11299
imp 11300 89
= 11297 5
imp 11302 89
all 11303
imp 11304 89
imp 113 11305
imp 11301 11306
all 11307
s 574
spec 130 11309 1673
spec 11308 577 11310
spec 11293 574 11311
+ 4571 568
+ 11313 1
= 11314 11092
imp 11315 89
all 11316
imp 11317 89
= 11259 11313
imp 11319 89
all 11320
imp 11321 89
+ 5005 1330
= 11276 11323
imp 11324 89
all 11325
imp 11326 89
+ 11323 1
= 11328 5
imp 11329 89
all 11330
imp 11331 89
imp 11332 11291
imp 11327 11333
+ 573 566
spec 11308 11335 11310
spec 11334 577 11336
+ 4571 566
+ 11338 1
= 11339 11313
imp 11340 89
all 11341
imp 11342 89
= 11259 11338
imp 11344 89
all 11345
imp 11346 89
+ 5005 568
= 11276 11348
imp 11349 89
all 11350
imp 11351 89
+ 11348 1
= 11353 5
imp 11354 89
all 11355
imp 11356 89
imp 11357 11291
imp 11352 11358
+ 573 288
spec 11308 11360 11310
spec 11359 11335 11361
= 11309 11360
= 11258 1
imp 11364 11291
spec 115 11309 1673
spec 11365 11360 11366
= 1 11338
addS 573 117
law 11369
refl 11360
law 11371
subst 11368 11360 11309 11370 11372
mp 11363 11367 11373
mp 11347 11362 11374
+ 4571 1
= 11376 4571
imp 11377 89
all 11378
imp 11379 89
+ 5005 1
= 11381 5005
imp 11382 89
all 11383
imp 11384 89
+ 5005 5
= 11353 11386
imp 11387 89
all 11388
imp 11389 89
imp 8792 11390
imp 11385 11391
+ 11294 1
= 11393 11294
imp 11394 89
all 11395
imp 11396 89
+ 11294 17
+ 11398 1
+ 11294 5
= 11399 11400
imp 11401 89
all 11402
imp 11403 89
imp 113 11404
imp 11397 11405
all 11406
* 4626 369
+ 11408 1
= 11409 117
imp 11410 89
all 11411
imp 11412 89
+ 11408 17
+ 11414 1
= 11415 140
imp 11416 89
all 11417
imp 11418 89
imp 113 11419
imp 11413 11420
all 11421
all 11422
spec 149 573 1673
spec 11423 573 11424
spec 11407 288 11425
spec 11392 566 11426
spec 97 573 1673
mp 11380 11427 11428
mp 572 11429 1673
mp 11343 11375 11430
mp 11322 11337 11431
+ 1405 1
= 11433 11092
imp 11434 89
all 11435
imp 11436 89
= 11314 1405
imp 11438 89
all 11439
imp 11440 89
= 11328 11277
imp 11442 89
all 11443
imp 11444 89
+ 11277 1
= 11446 5
imp 11447 89
all 11448
imp 11449 89
imp 11450 11332
imp 11445 11451
+ 11294 2927
+ 11453 1
= 11454 17
imp 11455 89
all 11456
imp 11457 89
= 11454 5
imp 11459 89
all 11460
imp 11461 89
imp 113 11462
imp 11458 11463
all 11464
spec 130 11335 1673
spec 11465 576 11466
spec 11452 577 11467
* 568 173
+ 11469 1
= 11470 1405
imp 11471 89
all 11472
imp 11473 89
= 11314 11469
imp 11475 89
all 11476
imp 11477 89
* 1330 288
= 11328 11479
imp 11480 89
all 11481
imp 11482 89
+ 11479 1
= 11484 5
imp 11485 89
all 11486
imp 11487 89
imp 11488 11332
imp 11483 11489
* 566 6
spec 11465 11491 11466
spec 11490 576 11492
= 11335 11491
= 11313 1
imp 11495 11332
spec 115 11335 1673
spec 11496 11491 11497
= 1 11469
mulS 566 5
law 11500
refl 11491
law 11502
subst 11499 11491 11335 11501 11503
mp 11494 11498 11504
mp 11478 11493 11505
= 11484 2970
imp 11507 89
all 11508
imp 11509 89
imp 2647 11510
imp 5004 11511
= 8702 2927
imp 11513 89
all 11514
imp 11515 89
* 2927 17
+ 11517 1
= 11518 4537
imp 11519 89
all 11520
imp 11521 89
imp 113 11522
imp 11516 11523
all 11524
+ 4626 1
= 11526 117
imp 11527 89
all 11528
imp 11529 89
* 4626 17
+ 11531 1
= 11532 153
imp 11533 89
all 11534
imp 11535 89
imp 113 11536
imp 11530 11537
all 11538
all 11539
spec 162 566 1673
spec 11540 566 11541
spec 11525 6 11542
spec 11512 1 11543
mp 4999 11544 5038
mp 191 11545 1673
mp 11474 11506 11546
mp 11441 11468 11547
= 577 577
spec 11435 17 1673
mp 11549 11550 11198
intro 11551
mp 11437 11548 11552
mp 11318 11432 11553
mp 11273 11312 11554
= 577 574
= 11092 1
imp 11557 11287
spec 115 577 1673
spec 11558 574 11559
= 1 11077
refl 574
law 11562
subst 11561 574 369 1673 11563
subst 11557 369 574 11564 1673
mp 11556 11560 11565
mp 11269 11555 11566
mp 11263 11264 11567
intro 11568
mp 191 11569 2681
intro 11570
dne 11571
intro 11572
intro 11573
intro 11574
gen 11575
gen 11576
gen 11577
gen 11578
gen 11579
gen 11580
mp 587 11257 11581
intro 11582
imp 724 89
spec 215 1 1673
spec 214 5 11585
mp 209 11586 9406
imp 899 126
spec 115 5 1673
spec 11588 1 11589
subst 724 1 5 1673 1921
mp 109 11590 11591
mp 113 1673 11592
intro 11593
mp 11584 11587 11594
intro 11595
gen 11596
gen 11597
mp 565 11583 11598
intro 11599
+ 5 322
= 11601 132
spec 10424 322 1673
* 5 433
+ 17 11604
= 11605 1
spec 2508 322 2509
subst 11606 323 132 11042 11607
mp 11602 11603 11608
intro 11609
mp 10426 1673 11610
intro 11611
gen 11612
mp 326 11037 11613
intro 11614
dne 11615
intro 11616
gen 11617
gen 11618
gen 11619
gen 11620
mp 562 11600 11621
intro 11622
s 8682
* 11624 1
* 10262 17
s 11626
= 11625 11627
imp 11628 89
all 11629
imp 11630 89
imp 851 11631
all 11632
imp 11633 89
all 11634
imp 209 373
imp 234 11636
all 11637
* 6 517
s 11639
* 11640 1
* 9987 17
s 11642
= 11641 11643
imp 11644 89
all 11645
imp 11646 89
imp 428 11647
all 11648
imp 11649 89
all 11650
imp 11651 89
imp 11638 11652
imp 364 11653
spec 447 17 1673
spec 11654 5 11655
mp 498 11656 1673
mp 505 11657 1673
+ 10267 117
= 5 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
imp 10900 11664
imp 11665 89
imp 704 9885
imp 688 11667
all 11668
all 11669
imp 11670 89
imp 11666 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
s 11039
* 432 369
+ 11678 17
* 11677 11679
+ 369 11680
= 11681 467
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 465 11686
imp 11687 89
* 10293 117
s 11689
* 10292 524
+ 11691 132
* 11690 11692
+ 524 11693
= 11694 526
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
imp 523 11699
imp 11700 89
imp 533 11701
imp 516 11702
all 11703
all 11704
imp 11705 89
imp 11688 11706
imp 11707 89
s 313
* 307 132
+ 11710 5
* 11709 11711
+ 132 11712
spec 11674 11713 1673
= 25 432
imp 11715 89
all 11716
imp 11717 89
imp 126 10602
spec 180 5 1673
spec 11719 307 11720
= 133 432
imp 11722 89
all 11723
imp 11724 89
= 25 132
imp 11726 89
all 11727
imp 11728 89
imp 7464 126
imp 8595 11730
spec 7400 117 7401
spec 11731 307 11732
mp 11729 11733 1673
* 51 132
+ 11735 1
= 11736 432
imp 11737 89
all 11738
imp 11739 89
= 133 11735
imp 11741 89
all 11742
imp 11743 89
* 51 369
= 4281 11745
imp 11746 89
all 11747
imp 11748 89
+ 11745 1
= 11750 5
imp 11751 89
all 11752
imp 11753 89
imp 11754 7464
imp 11749 11755
= 6845 17
imp 11757 89
all 11758
imp 11759 89
imp 113 8603
imp 11760 11761
all 11762
spec 130 117 1673
spec 11763 5132 11764
spec 11756 307 11765
= 117 5132
spec 9281 5132 9282
= 1 11735
spec 56 117 1673
refl 5132
law 11771
subst 11769 5132 117 11770 11772
mp 11767 11768 11773
mp 11744 11766 11774
= 11750 573
imp 11776 89
all 11777
imp 11778 89
imp 7464 11779
imp 5607 11780
= 221 568
imp 11782 89
all 11783
imp 11784 89
+ 2048 1
= 11786 1405
imp 11787 89
all 11788
imp 11789 89
imp 113 11790
imp 11785 11791
all 11792
= 11786 153
imp 11794 89
all 11795
imp 11796 89
imp 113 11797
imp 498 11798
all 11799
all 11800
spec 162 51 1673
spec 11801 173 11802
spec 11793 117 11803
spec 11781 117 11804
mp 3134 11805 3140
spec 97 117 1673
mp 7460 11806 11807
mp 11740 11775 11808
mp 11725 11734 11809
mp 11718 11721 11810
mp 465 1673 11811
* 1 11711
+ 11813 132
* 11814 308
+ 11815 5
= 11713 11816
spec 11683 11814 1673
s 475
* 11819 11679
+ 369 11820
* 1 11679
+ 11822 369
* 11823 433
+ 11824 17
= 11821 11825
s 10901
* 10261 517
+ 11828 5
* 11827 11829
+ 517 11830
* 1 11829
+ 11832 517
* 11833 10262
+ 11834 5
= 11831 11835
all 11836
s 10924
* 10292 17
+ 11839 5
* 11838 11840
+ 17 11841
* 1 11840
+ 11843 17
* 11844 10293
+ 11845 5
= 11842 11846
all 11847
all 11848
spec 460 307 1673
spec 11849 132 11850
spec 11837 5 11851
spec 11826 1 11852
mp 11817 11818 11853
intro 11854
mp 11685 11812 11855
intro 11856
mp 11688 1673 11857
= 10979 11693
imp 11859 89
all 11860
imp 11861 89
= 695 10348
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 10346 11867
imp 11868 89
* 10342 1
= 11870 5
imp 11871 89
all 11872
imp 11873 89
+ 695 5
= 11875 10348
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 10346 11880
imp 11881 89
imp 11874 11882
imp 11869 11883
+ 11828 117
* 11627 11885
* 566 695
s 11887
= 174 11888
imp 11889 89
all 11890
imp 11891 89
* 1 11888
+ 11893 17
= 2161 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11892 11899
imp 11900 89
* 11888 1
= 11902 5
imp 11903 89
all 11904
imp 11905 89
+ 2161 5
= 11907 11894
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 11892 11912
imp 11913 89
imp 11906 11914
imp 11901 11915
all 11916
= 174 10024
imp 11918 89
all 11919
imp 11920 89
+ 10029 17
= 3020 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11921 11927
imp 11928 89
* 10024 1
= 11930 5
imp 11931 89
all 11932
imp 11933 89
+ 3020 5
= 11935 11922
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11921 11940
imp 11941 89
imp 11934 11942
imp 11929 11943
all 11944
all 11945
= 4606 467
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 465 11951
imp 11952 89
+ 4606 5
= 11954 467
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 465 11959
imp 11960 89
imp 479 11961
imp 11953 11962
all 11963
all 11964
all 11965
spec 493 517 1673
spec 11966 369 11967
spec 11946 5 11968
spec 11917 1 11969
spec 11884 11886 11970
mp 533 11971 1673
= 10979 11690
imp 11973 89
all 11974
imp 11975 89
* 1330 524
s 11977
* 11978 132
s 11979
= 11870 11980
imp 11981 89
all 11982
imp 11983 89
* 11980 5
= 11870 11985
imp 11986 89
all 11987
imp 11988 89
imp 11984 11989
= 11902 17
imp 11991 89
all 11992
imp 11993 89
= 11902 69
imp 11995 89
all 11996
imp 11997 89
imp 11994 11998
all 11999
spec 254 11624 1673
spec 12000 11627 12001
spec 11990 11885 12002
* 6 524
s 12004
* 12005 1
= 12006 11980
imp 12007 89
all 12008
imp 12009 89
imp 5848 12010
spec 12011 5 1673
mp 516 12012 1673
mp 11976 12003 12013
mp 11862 11972 12014
intro 12015
intro 12016
gen 12017
gen 12018
mp 11705 11858 12019
intro 12020
mp 11708 11714 12021
intro 12022
mp 11676 1673 12023
intro 12024
gen 12025
mp 11635 11658 12026
intro 12027
dne 12028
intro 12029
intro 12030
intro 12031
gen 12032
gen 12033
gen 12034
gen 12035
mp 557 11623 12036
intro 12037
mp 465 1673 1673
intro 12039
intro 12040
mp 473 1673 12041
intro 12042
dne 12043
mp 465 1673 12044
mp 471 1673 1673
intro 12046
intro 12047
mp 473 1673 12048
intro 12049
dne 12050
= 7489 11659
imp 12052 89
all 12053
imp 12054 89
= 10901 17
imp 12056 89
all 12057
+ 524 117
+ 10298 132
= 12059 12060
imp 12061 89
all 12062
imp 12063 89
* 8 10262
+ 12065 117
= 7489 12066
spec 12062 8 1673
* 18 10293
+ 12069 132
= 6890 12070
* 5 10262
+ 12072 117
= 1 524
refl 517
law 12075
subst 12074 517 12073 1673 12076
* 17 10293
+ 12078 132
+ 12079 1
= 12080 12070
* 10293 5
= 1 12082
refl 10901
law 12084
subst 12083 10901 17 1673 12085
subst 911 17 10901 12086 8211
+ 12079 12082
= 12088 1
* 1 4062
* 5 4062
+ 4231 117
+ 12091 12092
+ 5 12093
+ 3051 12094
+ 12090 12095
+ 1 12096
= 1 12070
= 12070 1
+ 12091 4231
+ 5 12100
+ 3051 12101
+ 12090 12102
+ 1 12103
+ 12104 117
* 369 517
* 5 12106
* 17 12106
+ 12108 4234
+ 17 12109
+ 1280 12110
+ 12107 12111
+ 5 12112
+ 12113 132
= 12114 1
+ 12103 117
+ 1 12116
+ 12112 132
+ 5 12118
= 12119 8
= 12118 1
+ 12102 117
+ 12090 12122
+ 12111 132
+ 12107 12124
+ 12107 1
= 12125 12126
= 12124 1
+ 12101 117
+ 3051 12129
+ 12110 132
+ 1280 12131
= 12132 4199
= 12131 1
+ 12100 117
+ 5 12135
+ 12109 132
+ 17 12137
= 12138 25
+ 12109 1
+ 12108 4272
= 12140 12141
* 517 524
* 117 12143
+ 12144 5
+ 12145 1
+ 12144 8
= 12146 12147
all 12148
spec 23 12091 1673
spec 12149 4231 12150
spec 12142 117 12151
refl 12136
law 12153
subst 12139 12135 12093 12152 12154
+ 12110 1
+ 17 12140
= 12156 12157
spec 2561 12100 2562
spec 12158 117 12159
subst 12134 12136 12094 12155 12160
refl 12130
law 12162
subst 12133 12129 12094 12161 12163
+ 12111 1
+ 1280 12156
= 12165 12166
+ 4426 1
+ 4425 8
= 12168 12169
all 12170
spec 23 3051 1673
spec 12171 12101 12172
spec 12167 117 12173
subst 12128 12130 12095 12164 12174
refl 12123
law 12176
subst 12127 12122 12095 12175 12177
+ 12112 1
+ 12107 12165
= 12179 12180
* 17 12143
+ 12182 5
+ 12183 1
+ 12182 8
= 12184 12185
all 12186
spec 23 12090 1673
spec 12187 12102 12188
spec 12181 117 12189
subst 12121 12123 12096 12178 12190
refl 12117
law 12192
subst 12120 12116 12096 12191 12193
+ 12113 1
+ 5 12179
= 12195 12196
spec 22 12103 1765
spec 12197 117 12198
subst 12115 12117 12097 12194 12199
= 12070 4209
= 12069 1
+ 4062 369
+ 51 12203
* 13 12204
+ 12106 517
+ 51 12206
* 7305 12207
= 12208 1
+ 12090 3051
+ 1 12210
+ 12211 12101
+ 12107 1280
+ 5 12213
+ 12214 12110
= 12215 1
+ 12210 12101
+ 1 12217
+ 12213 12110
+ 5 12219
= 12220 8
+ 12213 1
+ 12107 4199
= 12222 12223
spec 12187 3051 12188
spec 12224 12101 12225
refl 12218
law 12227
subst 12221 12217 12103 12226 12228
+ 12214 1
+ 5 12222
= 12230 12231
spec 22 12210 1765
spec 12232 12101 12233
subst 12216 12218 12104 12229 12234
* 1 12204
* 5 12204
+ 12236 12237
* 5 12207
* 17 12207
+ 12239 12240
= 12241 1
+ 12211 12237
+ 12214 12240
= 12244 12230
= 12240 1
* 5 51
* 5 12203
+ 12247 12248
* 17 51
* 17 12206
+ 12250 12251
= 12252 1
+ 5 12248
+ 17 12251
= 12255 25
+ 12106 1
* 17 12257
+ 12108 70
= 12258 12259
all 3326
spec 74 5 1673
spec 12261 4062 12262
spec 12260 369 12263
refl 12254
law 12265
subst 12256 12248 12100 12264 12266
+ 1 12251
= 12252 12268
spec 53 5 1673
refl 12249
law 12271
subst 12269 12247 5 12270 12272
subst 12253 12254 12101 12267 12273
* 17 221
+ 12250 70
= 12275 12276
spec 12261 51 12262
spec 12277 12203 12278
subst 12246 12249 12101 12274 12279
refl 12243
law 12281
subst 12245 12237 12101 12280 12282
+ 1 12240
= 12241 12284
= 12239 1
* 1 12203
+ 52 12287
* 5 12206
+ 12247 12289
= 12290 1
+ 1 12287
+ 5 12289
= 12293 8
* 5 12257
+ 12107 59
= 12295 12296
spec 74 1 1673
spec 73 4062 12298
spec 12297 369 12299
refl 12292
law 12301
subst 12294 12287 12210 12300 12302
+ 1 12289
= 12290 12304
spec 53 1 1673
refl 12288
law 12307
subst 12305 52 1 12306 12308
subst 12291 12292 12211 12303 12309
* 5 221
+ 12247 59
= 12311 12312
spec 73 51 12298
spec 12313 12203 12314
subst 12286 12288 12211 12310 12315
refl 12238
law 12317
subst 12285 12236 12211 12316 12318
subst 12242 12243 12212 12283 12319
* 7305 1
+ 59 70
= 12321 12322
spec 79 5 3418
spec 12323 12204 12324
subst 12209 12238 12212 12320 12325
subst 12209 12212 12104 12235 12326
* 13 10262
* 7305 10293
= 12329 12321
= 10293 1
+ 12203 51
+ 12206 51
= 12333 1
+ 51 369
+ 4062 12335
+ 12106 221
+ 51 12257
= 12337 12338
+ 12143 8
+ 12143 1
+ 5 12341
= 12340 12342
all 12343
spec 34 4062 1673
spec 12344 51 12345
spec 12339 369 12346
+ 369 51
+ 4062 12348
+ 517 51
+ 12106 12350
= 12351 12257
spec 6962 51 6963
refl 12349
law 12354
subst 12352 12348 12335 12353 12355
+ 12206 1
+ 12106 6845
= 12357 12358
+ 12143 5
+ 12360 1
= 12361 12340
all 12362
spec 23 4062 1673
spec 12363 369 12364
spec 12359 51 12365
subst 12334 12349 12336 12356 12366
subst 12334 12336 12204 12347 12367
s 12203
= 1 12333
+ 12203 0
s 12371
+ 12206 0
s 12373
= 12374 198
add0 12203
law 12376
refl 12372
law 12378
subst 12375 12371 12203 12377 12379
addS 12203 0
law 12381
subst 12334 12372 12369 12380 12382
refl 12332
law 12384
subst 12370 12332 12369 12383 12385
= 10293 198
= 10292 1
+ 51 132
* 12389 369
* 12335 517
= 12391 1
+ 369 4062
spec 6962 4062 6963
+ 11745 4062
* 51 517
+ 12396 12106
+ 1 12106
= 12397 12398
spec 56 369 1673
refl 12395
law 12401
subst 12399 11745 369 12400 12402
* 12335 1
+ 55 982
= 12404 12405
spec 1796 132 1797
spec 12406 369 12407
subst 12392 12395 12393 12403 12408
subst 12392 12393 12203 12394 12409
= 10292 4113
= 568 1
+ 132 51
spec 4283 51 4284
= 1 12348
= 12348 1
s 7709
+ 369 0
s 12418
= 12419 198
add0 132
law 12421
refl 12417
law 12423
subst 12420 7709 132 12422 12424
addS 132 0
law 12426
subst 12416 12417 566 12425 12427
refl 12413
law 12429
subst 12415 12413 566 12428 12430
subst 12412 12413 12389 12414 12431
refl 10261
law 12433
subst 12411 566 12389 12432 12434
subst 12388 12390 12203 12410 12435
refl 10262
law 12437
subst 12387 10261 12203 12436 12438
subst 12331 12369 12332 12386 12439
subst 12331 12332 12204 12368 12440
refl 12328
law 12442
subst 12330 10262 12204 12441 12443
= 12069 10298
refl 12065
law 12446
subst 12445 8 13 9163 12447
subst 12202 12328 12205 12444 12448
subst 12202 12205 12104 12327 12449
refl 12066
law 12451
subst 12201 12065 12104 12450 12452
subst 12099 12105 12097 12200 12453
subst 12098 12066 12097 12454 12452
+ 12094 12211
+ 4234 132
+ 12108 12457
+ 17 12458
+ 12459 12214
= 12460 1
+ 3051 12093
+ 12090 12462
+ 1 12463
+ 5 12464
+ 1280 12458
+ 12107 12466
+ 5 12467
+ 17 12468
= 12469 1
+ 5 12463
+ 1 12471
+ 17 12467
+ 5 12473
= 12474 8
= 12473 1
+ 5 12462
+ 12090 12477
+ 17 12466
+ 12107 12479
= 12480 12126
+ 17 4199
+ 1280 25
= 12482 12483
spec 2440 3051 2441
spec 12484 12093 12485
refl 12478
law 12487
subst 12481 12477 12095 12486 12488
+ 17 12126
+ 12107 25
= 12490 12491
spec 2440 12090 2441
spec 12492 12462 12493
subst 12476 12478 12096 12489 12494
refl 12472
law 12496
subst 12475 12471 12096 12495 12497
spec 2440 1 2441
spec 32 12463 12499
subst 12470 12472 12097 12498 12500
+ 12093 12211
+ 5 12502
+ 12458 12214
+ 17 12504
= 12505 25
= 12504 1
+ 3051 12092
+ 12090 12508
+ 1 12509
+ 12091 12510
+ 1280 12457
+ 12107 12512
+ 5 12513
+ 12108 12514
= 12515 1
+ 12091 12509
+ 1 12517
+ 12108 12513
+ 5 12519
= 12520 8
= 12519 1
+ 12091 12508
+ 12090 12523
+ 12108 12512
+ 12107 12525
= 12526 12126
+ 12108 4199
+ 12108 1
+ 1280 12529
= 12528 12530
+ 12144 1
+ 5 12532
= 12147 12533
all 12534
spec 34 12091 1673
spec 12535 3051 12536
spec 12531 12092 12537
refl 12524
law 12539
subst 12527 12523 12462 12538 12540
+ 12108 12126
+ 12107 12529
= 12542 12543
spec 12535 12090 12536
spec 12544 12508 12545
subst 12522 12524 12463 12541 12546
refl 12518
law 12548
subst 12521 12517 12463 12547 12549
+ 12108 8
+ 5 12529
= 12551 12552
spec 12535 1 12536
spec 12553 12509 12554
subst 12516 12518 12464 12550 12555
+ 12092 12211
+ 12091 12557
+ 12457 12214
+ 12108 12559
= 12560 12529
= 12559 1
+ 12090 4159
+ 1 12563
+ 4231 12564
+ 12107 4161
+ 5 12566
+ 4234 12567
= 12568 1
+ 4231 12563
+ 1 12570
+ 4234 12566
+ 5 12572
= 12573 8
= 12572 1
+ 4231 4159
+ 12090 12576
+ 4234 4161
+ 12107 12578
= 12579 12126
+ 4234 4199
+ 1280 4272
= 12581 12582
+ 4477 8
+ 4477 1
+ 5 12585
= 12584 12586
all 12587
spec 34 4231 1673
spec 12588 3051 12589
spec 12583 117 12590
refl 12577
law 12592
subst 12580 12576 12508 12591 12593
+ 4234 12126
+ 12107 4272
= 12595 12596
spec 12588 12090 12589
spec 12597 4159 12598
subst 12575 12577 12509 12594 12599
refl 12571
law 12601
subst 12574 12570 12509 12600 12602
+ 4234 8
+ 5 4272
= 12604 12605
spec 12588 1 12589
spec 12606 12563 12607
subst 12569 12571 12510 12603 12608
+ 117 12211
+ 4231 12610
+ 132 12214
+ 4234 12612
= 12613 4272
= 12612 1
+ 117 12210
+ 1 12616
+ 132 12213
+ 5 12618
= 12619 8
= 12618 1
+ 12090 4208
+ 12107 7852
= 12623 12126
refl 12622
law 12625
subst 12624 4208 4159 4212 12626
+ 132 12126
+ 12107 133
= 12628 12629
+ 369 8
+ 5 4281
= 12631 12632
all 12633
spec 34 117 1673
spec 12634 12090 12635
spec 12630 3051 12636
subst 12621 12622 12563 12627 12637
refl 12617
law 12639
subst 12620 12616 12563 12638 12640
spec 12634 1 12635
spec 7846 12210 12642
subst 12615 12617 12564 12641 12643
refl 12611
law 12645
subst 12614 12610 12564 12644 12646
+ 12457 1
+ 4234 133
= 12648 12649
+ 4478 1
= 12651 12584
all 12652
spec 23 4231 1673
spec 12653 117 12654
spec 12650 12211 12655
subst 12562 12611 12565 12647 12656
subst 12562 12565 12510 12609 12657
refl 12558
law 12659
subst 12561 12557 12510 12658 12660
+ 12458 1
+ 12108 12648
= 12662 12663
spec 12149 12092 12150
spec 12664 12211 12665
subst 12507 12558 12511 12661 12666
subst 12507 12511 12464 12556 12667
refl 12503
law 12669
subst 12506 12502 12464 12668 12670
+ 12459 1
+ 17 12662
= 12672 12673
spec 2561 12093 2562
spec 12674 12211 12675
subst 12461 12503 12465 12671 12676
subst 12461 12465 12097 12501 12677
+ 12094 10901
+ 12459 12082
= 12680 12672
= 12082 1
* 12204 1
* 12207 5
= 12684 1
* 12203 1
+ 55 12686
* 12206 5
+ 1261 12688
= 12689 1
+ 1 12686
+ 5 12688
= 12692 8
= 12688 1
* 4062 1
+ 12695 982
* 12106 5
+ 12697 1141
= 12698 1
+ 12090 982
+ 12107 1141
= 12701 12126
refl 12700
law 12703
subst 12702 982 3051 4130 12704
= 12698 9426
= 12697 1
* 132 3051
* 369 1280
= 12709 1
* 2997 369
* 4231 1
* 5 982
= 12712 12713
spec 85 132 4124
spec 12714 369 12715
* 809 369
* 979 517
= 12718 4113
spec 4460 1 4461
refl 12717
law 12721
subst 12719 809 2997 12720 12722
= 1 12718
* 979 1
* 369 59
= 12725 12726
all 4137
spec 86 132 1673
spec 12728 1 12729
spec 12727 369 12730
subst 12724 12717 12708 12731 12722
subst 12710 12717 12711 12723 12732
subst 12710 12711 12090 12716 12733
* 132 982
* 369 1141
= 12736 982
refl 12735
law 12738
subst 12737 982 3051 4130 12739
* 12106 1
* 369 1143
= 12741 12742
spec 12728 369 12729
spec 12743 1 12744
subst 12707 12735 12708 12740 12745
subst 12707 12708 12090 12734 12746
refl 12696
law 12748
subst 12706 12695 12090 12747 12749
subst 12699 12700 12210 12705 12750
* 12206 1
+ 12741 1143
= 12752 12753
* 12360 1
* 12143 1
+ 12756 59
= 12755 12757
all 12758
spec 80 4062 1673
spec 12759 369 12760
spec 12754 1 12761
subst 12694 12696 12210 12751 12762
refl 12691
law 12764
subst 12693 12686 12210 12763 12765
+ 1 12688
= 12689 12767
refl 12687
law 12769
subst 12768 55 1 1781 12770
subst 12690 12691 12211 12766 12771
* 12207 1
+ 55 12752
= 12773 12774
spec 1796 12203 1797
spec 12775 1 12776
subst 12685 12687 12211 12772 12777
= 12082 64
subst 12779 10262 12204 12441 12085
subst 12682 12683 12211 12778 12780
refl 12679
law 12782
subst 12681 10901 12211 12781 12783
+ 1 12082
= 12088 12785
= 12079 1
= 12079 4209
= 12078 1
= 12078 70
refl 12072
law 12791
subst 12790 10262 12204 12441 12792
subst 12789 12237 12101 12280 12793
refl 12073
law 12795
subst 12788 12072 12101 12794 12796
subst 12787 12129 12094 12161 12797
+ 12073 10901
refl 12799
law 12800
subst 12786 12073 12094 12798 12801
subst 12089 12679 12456 12784 12802
subst 12089 12456 12097 12678 12803
subst 12089 12097 12066 12455 12804
subst 12081 10901 17 12087 12805
subst 12071 12073 517 12077 12806
mp 12067 12068 12807
intro 12808
mp 12064 1673 12809
intro 12810
gen 12811
mp 12058 1673 12812
intro 12813
dne 12814
mp 12055 1673 12815
intro 12816
gen 12817
mp 470 12051 12818
intro 12819
dne 12820
mp 484 12045 12821
intro 12822
intro 12823
intro 12824
gen 12825
gen 12826
gen 12827
gen 12828
gen 12829
mp 494 12038 12830
intro 12831
* 671 884
+ 117 12833
= 12834 1
* 1 1460
* 117 117
* 17 12837
* 1 12838
+ 17 1460
+ 5 12840
+ 12839 12841
+ 12836 12842
+ 3361 12843
+ 64 12844
* 5 884
+ 12846 117
* 12847 566
+ 12848 17
= 1 12849
= 12849 1
+ 12839 12840
+ 12836 12852
+ 3361 12853
+ 64 12854
+ 12855 5
* 5 1458
* 5 4051
* 132 132
* 117 12859
* 5 12860
+ 117 4051
+ 12861 12862
+ 12858 12863
+ 12857 12864
+ 3402 12865
+ 12866 17
= 12867 1
+ 12854 5
+ 64 12869
+ 12865 17
+ 3402 12871
= 12872 3434
= 12871 1
+ 12853 5
+ 3361 12875
+ 12864 17
+ 12857 12877
+ 12857 1
= 12878 12879
= 12877 1
+ 12852 5
+ 12836 12882
+ 12863 17
+ 12858 12884
+ 12858 1
= 12885 12886
= 12884 1
+ 12840 5
+ 12839 12889
+ 12862 17
+ 12861 12891
+ 12861 1
= 12892 12893
= 12891 1
+ 5 1460
+ 17 12896
+ 117 25
+ 17 118
= 12898 12899
spec 7847 5 7848
spec 12900 1460 12901
+ 1460 5
+ 17 12903
+ 4051 17
+ 117 12905
= 12906 118
spec 4102 5 4103
refl 12904
law 12909
subst 12907 12903 12896 12908 12910
+ 12862 1
+ 117 4100
= 12912 12913
spec 7862 1460 7863
spec 12914 5 12915
subst 12895 12904 12897 12911 12916
subst 12895 12897 12841 12902 12917
refl 12890
law 12919
subst 12894 12889 12841 12918 12920
+ 12863 1
+ 12861 12912
= 12922 12923
* 369 369
* 132 12925
* 17 12926
+ 12927 5
+ 12928 1
+ 12927 8
= 12929 12930
all 12931
spec 23 12839 1673
spec 12932 12840 12933
spec 12924 5 12934
subst 12888 12890 12842 12921 12935
refl 12883
law 12937
subst 12887 12882 12842 12936 12938
+ 12864 1
+ 12858 12922
= 12940 12941
* 17 4062
+ 12943 5
+ 12944 1
+ 12943 8
= 12945 12946
all 12947
spec 23 12836 1673
spec 12948 12852 12949
spec 12942 5 12950
subst 12881 12883 12843 12939 12951
refl 12876
law 12953
subst 12880 12875 12843 12952 12954
+ 12865 1
+ 12857 12940
= 12956 12957
* 17 4049
+ 12959 5
+ 12960 1
+ 12959 8
= 12961 12962
all 12963
spec 23 3361 1673
spec 12964 12853 12965
spec 12958 5 12966
subst 12874 12876 12844 12955 12967
refl 12870
law 12969
subst 12873 12869 12844 12968 12970
+ 12866 1
+ 3402 12956
= 12972 12973
+ 12903 1
+ 1460 8
= 12975 12976
all 12977
spec 23 64 1673
spec 12978 12854 12979
spec 12974 5 12980
subst 12868 12870 12845 12971 12981
= 12849 42
= 12848 1
+ 12836 17
+ 64 12985
+ 51 117
* 12986 12987
+ 12858 117
+ 3402 12989
* 12990 12389
= 12991 1
+ 64 3361
+ 12993 12853
+ 3402 12857
+ 12995 1
+ 3402 12879
= 12996 12997
spec 12978 3361 12979
spec 12998 12853 12999
* 64 12987
* 12985 12987
+ 13001 13002
* 3402 12389
* 12989 12389
+ 13004 13005
= 13006 1
+ 12993 13002
+ 12995 13005
= 13009 12996
= 13005 1
+ 12836 12839
+ 13012 12840
+ 12858 12861
+ 13014 1
+ 12858 12893
= 13015 13016
spec 12948 12839 12949
spec 13017 12840 13018
* 12836 12987
* 17 12987
+ 13020 13021
* 12858 12389
* 117 12389
+ 13023 13024
= 13025 1
+ 13012 13021
+ 13014 13024
= 13028 13015
= 13024 1
+ 12250 1460
* 117 51
+ 13032 4051
= 13033 4101
spec 53 17 1673
refl 13031
law 13036
subst 13034 12250 17 13035 13037
* 117 221
+ 13032 243
= 13039 13040
spec 3330 51 3331
spec 13041 117 13042
subst 13030 13031 12840 13038 13043
refl 13027
law 13045
subst 13029 13021 12840 13044 13046
+ 1 13024
= 13025 13048
= 13023 1
* 12836 51
* 12836 117
+ 13051 13052
* 12858 51
* 12858 132
+ 13054 13055
= 13056 1
+ 12836 13052
+ 12858 13055
= 13059 12886
= 13055 1
* 1460 117
* 1 13062
* 4051 132
* 5 13064
= 13065 59
* 4051 1
* 117 809
= 13067 13068
spec 4189 117 4190
spec 13069 117 13070
refl 13063
law 13072
subst 13066 13062 12838 13071 13073
* 12858 1
* 5 13067
= 13075 13076
spec 85 1460 4124
spec 13077 117 13078
subst 13061 13063 12839 13074 13079
refl 13058
law 13081
subst 13060 13052 12839 13080 13082
+ 1 13055
= 13056 13084
spec 53 12836 1673
refl 13053
law 13087
subst 13085 13051 12836 13086 13088
subst 13057 13058 13012 13083 13089
* 12858 221
+ 13054 13075
= 13091 13092
* 12943 8
* 12943 5
* 12943 1
+ 13095 13096
= 13094 13097
all 13098
spec 74 12836 1673
spec 13099 51 13100
spec 13093 117 13101
subst 13050 13053 13012 13090 13102
refl 13022
law 13104
subst 13049 13020 13012 13103 13105
subst 13026 13027 13013 13047 13106
* 12989 1
+ 13075 243
= 13108 13109
* 12944 1
+ 13096 59
= 13111 13112
all 13113
spec 80 12836 1673
spec 13114 17 13115
spec 13110 12987 13116
subst 13011 13022 13013 13107 13117
subst 13011 13013 12853 13019 13118
refl 13008
law 13120
subst 13010 13002 12853 13119 13121
+ 1 13005
= 13006 13123
= 13004 1
* 64 51
* 64 117
+ 13126 13127
* 3402 51
* 3402 132
+ 13129 13130
= 13131 1
+ 64 13127
+ 3402 13130
= 13134 3434
* 3402 1
* 5 70
= 13136 13137
spec 85 5 4124
spec 13138 117 13139
refl 13133
law 13141
subst 13135 13127 3361 13140 13142
+ 1 13130
= 13131 13144
spec 53 64 1673
refl 13128
law 13147
subst 13145 13126 64 13146 13148
subst 13132 13133 12993 13143 13149
* 3402 221
+ 13129 13136
= 13151 13152
* 1460 8
* 1460 5
+ 13155 4246
= 13154 13156
all 13157
spec 74 64 1673
spec 13158 51 13159
spec 13153 117 13160
subst 13125 13128 12993 13150 13161
refl 13003
law 13163
subst 13124 13001 12993 13162 13164
subst 13007 13008 12994 13122 13165
* 12990 1
+ 13136 13108
= 13167 13168
* 12903 1
+ 4246 59
= 13170 13171
all 13172
spec 80 64 1673
spec 13173 12985 13174
spec 13169 12987 13175
subst 12992 13003 12994 13166 13176
subst 12992 12994 12855 13000 13177
* 12986 288
* 12990 566
= 13180 13167
= 566 1
+ 117 51
spec 4210 51 4211
= 1 12413
= 12413 1
s 6690
= 12417 198
refl 13187
law 13189
subst 13188 6690 117 6692 13190
addS 117 0
law 13192
subst 13186 13187 288 13191 13193
refl 13183
law 13195
subst 13185 13183 288 13194 13196
subst 13182 13183 12987 13184 13197
refl 13179
law 13199
subst 13181 288 12987 13198 13200
* 1 566
= 12848 13202
= 12847 1
+ 64 12836
+ 13205 17
+ 3402 12858
+ 13207 1
+ 3402 12886
= 13208 13209
spec 12978 12836 12979
spec 13210 17 13211
= 12847 6890
= 12846 1
* 1 12896
* 5 25
+ 3402 59
= 13216 13217
spec 73 5 12298
spec 13218 1460 13219
= 12846 59
= 884 1
= 884 42
refl 450
law 13224
subst 13223 353 1460 4391 13225
subst 13222 12903 12896 12908 13226
refl 453
law 13228
subst 13221 450 12896 13227 13229
subst 13214 13215 13205 13220 13230
refl 454
law 13232
subst 13213 453 13205 13231 13233
subst 13204 13206 12986 13212 13234
refl 455
law 13236
subst 13203 454 12986 13235 13237
subst 12984 13179 12988 13201 13238
subst 12984 12988 12855 13178 13239
refl 456
law 13241
subst 12983 455 12855 13240 13242
subst 12851 12856 12845 12982 13243
subst 12850 456 12845 13244 13242
+ 12839 12896
+ 12836 13246
+ 3361 13247
+ 64 13248
+ 17 13249
+ 17 4051
+ 12861 13251
+ 12858 13252
+ 12857 13253
+ 3402 13254
+ 117 13255
= 13256 1
+ 17 13248
+ 64 13258
+ 117 13254
+ 3402 13260
= 13261 3434
= 13260 1
+ 17 13247
+ 3361 13264
+ 117 13253
+ 12857 13266
= 13267 12879
= 13266 1
+ 17 13246
+ 12836 13270
+ 117 13252
+ 12858 13272
= 13273 12886
= 13272 1
+ 12839 12897
+ 117 13251
+ 12861 13277
= 13278 12893
refl 13276
law 13280
subst 13279 12897 12841 12902 13281
+ 117 12893
+ 12861 118
= 13283 13284
spec 7847 12839 7848
spec 13285 12896 13286
subst 13275 13276 12842 13282 13287
refl 13271
law 13289
subst 13274 13270 12842 13288 13290
+ 117 12886
+ 12858 118
= 13292 13293
spec 7847 12836 7848
spec 13294 13246 13295
subst 13269 13271 12843 13291 13296
refl 13265
law 13298
subst 13268 13264 12843 13297 13299
+ 117 12879
+ 12857 118
= 13301 13302
spec 7847 3361 7848
spec 13303 13247 13304
subst 13263 13265 12844 13300 13305
refl 13259
law 13307
subst 13262 13258 12844 13306 13308
+ 117 3434
+ 3402 118
= 13310 13311
spec 7847 64 7848
spec 13312 13248 13313
subst 13257 13259 12845 13309 13314
= 12834 118
= 12833 1
+ 1 1432
+ 51 13318
* 13319 12896
+ 5 3075
+ 51 13321
* 13322 13251
= 13323 1
+ 3361 13012
+ 64 13325
+ 12896 13326
+ 12857 13014
+ 3402 13328
+ 13251 13329
= 13330 1
+ 12839 1460
+ 12836 13332
+ 3361 13333
+ 64 13334
+ 5 13335
+ 12861 4051
+ 12858 13337
+ 12857 13338
+ 3402 13339
+ 17 13340
= 13341 1
+ 5 13334
+ 64 13343
+ 17 13339
+ 3402 13345
= 13346 3434
= 13345 1
+ 5 13333
+ 3361 13349
+ 17 13338
+ 12857 13351
= 13352 12879
= 13351 1
+ 5 13332
+ 12836 13355
+ 17 13337
+ 12858 13357
= 13358 12886
+ 17 12893
+ 12861 25
= 13360 13361
spec 2440 12839 2441
spec 13362 1460 13363
refl 13356
law 13365
subst 13359 13355 13246 13364 13366
+ 17 12886
+ 12858 25
= 13368 13369
spec 2440 12836 2441
spec 13370 13332 13371
subst 13354 13356 13247 13367 13372
refl 13350
law 13374
subst 13353 13349 13247 13373 13375
+ 17 12879
+ 12857 25
= 13377 13378
spec 2440 3361 2441
spec 13379 13333 13380
subst 13348 13350 13248 13376 13381
refl 13344
law 13383
subst 13347 13343 13248 13382 13384
+ 17 3434
+ 3402 25
= 13386 13387
spec 2440 64 2441
spec 13388 13334 13389
subst 13342 13344 13249 13385 13390
+ 1460 13326
+ 5 13392
+ 4051 13329
+ 17 13394
= 13395 25
= 13394 1
+ 1460 13325
+ 64 13398
+ 4051 13328
+ 3402 13400
= 13401 3434
= 13400 1
+ 1460 13012
+ 3361 13404
+ 4051 13014
+ 12857 13406
= 13407 12879
= 13406 1
+ 1460 12839
+ 12836 13410
+ 4051 12861
+ 12858 13412
= 13413 12886
spec 4102 12839 4103
refl 13411
law 13416
subst 13414 13410 13332 13415 13417
+ 4051 12886
+ 12858 4100
= 13419 13420
+ 4062 8
+ 4062 1
+ 5 13423
= 13422 13424
all 13425
spec 34 1460 1673
spec 13426 12836 13427
spec 13421 12839 13428
subst 13409 13411 13333 13418 13429
refl 13405
law 13431
subst 13408 13404 13333 13430 13432
+ 4051 12879
+ 12857 4100
= 13434 13435
spec 13426 3361 13427
spec 13436 13012 13437
subst 13403 13405 13334 13433 13438
refl 13399
law 13440
subst 13402 13398 13334 13439 13441
+ 4051 3434
+ 3402 4100
= 13443 13444
spec 13426 64 13427
spec 13445 13325 13446
subst 13397 13399 13335 13442 13447
refl 13393
law 13449
subst 13396 13392 13335 13448 13450
+ 13251 1
+ 17 4100
= 13452 13453
spec 2561 1460 2562
spec 13454 13326 13455
subst 13331 13393 13336 13451 13456
subst 13331 13336 13249 13391 13457
* 51 12896
* 13318 12896
+ 13459 13460
* 51 13251
* 13321 13251
+ 13462 13463
= 13464 1
+ 12896 13460
+ 13251 13463
= 13467 13452
= 13463 1
+ 3361 12839
+ 13205 13470
+ 12857 12861
+ 13207 13472
= 13473 1
+ 12836 13470
+ 64 13475
+ 12858 13472
+ 3402 13477
= 13478 3434
+ 12858 12879
+ 12857 12886
= 13480 13481
+ 12943 1
+ 5 13483
= 12946 13484
all 13485
spec 34 12836 1673
spec 13486 3361 13487
spec 13482 12839 13488
refl 13476
law 13490
subst 13479 13475 13325 13489 13491
spec 13210 13470 13211
subst 13474 13476 13326 13492 13493
* 1432 12896
+ 13215 13495
* 5 13251
* 3075 13251
+ 13497 13498
= 13499 1
+ 13205 13495
+ 13207 13498
= 13502 13208
= 13498 1
* 1432 5
* 1432 1460
+ 13505 13506
* 3075 17
* 3075 4051
+ 13508 13509
= 13510 1
+ 3361 13506
+ 12857 13509
= 13513 12879
= 13509 1
* 117 1460
* 1 13516
* 132 4051
* 5 13518
= 13519 59
= 13518 1
* 353 117
* 883 132
= 13523 2997
refl 13522
law 13525
subst 13524 353 1460 4391 13526
= 1 13523
* 883 1
* 132 243
= 13529 13530
all 12727
spec 86 117 1673
spec 13532 17 13533
spec 13531 117 13534
subst 13528 13522 13516 13535 13526
subst 13521 13522 13062 13527 13536
subst 13521 13062 12838 13071 13537
refl 13517
law 13539
subst 13520 13516 12838 13538 13540
* 3075 1
* 5 809
= 13542 13543
spec 85 117 4124
spec 13544 1460 13545
subst 13515 13517 12839 13541 13546
refl 13512
law 13548
subst 13514 13506 12839 13547 13549
+ 1 13509
= 13510 13551
= 13508 1
* 1 153
* 5 151
= 13555 59
spec 4389 5 4390
refl 13554
law 13558
subst 13556 153 3290 13557 13559
spec 13544 5 13545
subst 13553 13554 3361 13560 13561
refl 13507
law 13563
subst 13552 13505 3361 13562 13564
subst 13511 13512 13470 13550 13565
* 3075 25
+ 13508 13542
= 13567 13568
* 4010 8
* 4010 5
* 4010 1
+ 13571 13572
= 13570 13573
all 13574
spec 74 1432 1673
spec 13575 5 13576
spec 13569 1460 13577
subst 13504 13507 13470 13566 13578
refl 13501
law 13580
subst 13503 13495 13470 13579 13581
+ 1 13498
= 13499 13583
refl 13496
law 13585
subst 13584 13215 13205 13220 13586
subst 13500 13501 13471 13582 13587
* 13321 1
+ 59 13542
= 13589 13590
spec 79 1432 3418
spec 13591 12896 13592
subst 13469 13496 13471 13588 13593
subst 13469 13471 13326 13494 13594
refl 13466
law 13596
subst 13468 13460 13326 13595 13597
+ 1 13463
= 13464 13599
= 13462 1
* 51 1460
+ 1261 13602
* 51 4051
+ 2048 13604
= 13605 1
+ 5 13602
+ 17 13604
= 13608 25
spec 56 1460 1673
refl 13607
law 13611
subst 13609 13602 1460 13610 13612
+ 1 13604
= 13605 13614
refl 13603
law 13616
subst 13615 1261 5 2053 13617
subst 13606 13607 12896 13613 13618
* 51 25
+ 2048 55
= 13620 13621
spec 2487 5 2488
spec 13622 1460 13623
subst 13601 13603 12896 13619 13624
refl 13461
law 13626
subst 13600 13459 12896 13625 13627
subst 13465 13466 13327 13598 13628
* 13322 1
+ 55 13589
= 13630 13631
spec 1796 13318 1797
spec 13632 12896 13633
subst 13324 13461 13327 13629 13634
subst 13324 13327 13249 13458 13635
* 13319 450
* 13322 884
= 13638 13630
refl 13637
law 13640
subst 13639 450 12896 13227 13641
* 1 884
= 12833 13643
= 671 1
+ 13318 51
+ 13321 51
= 13647 1
+ 51 1432
+ 1 13649
spec 1748 1432 1750
+ 1432 51
+ 1 13652
+ 3075 51
+ 5 13654
= 13655 8
+ 3075 1
+ 1 3075
= 13657 13658
spec 15 1432 1673
spec 13659 51 13660
refl 13653
law 13662
subst 13656 13652 13649 13661 13663
+ 13321 1
+ 5 13657
= 13665 13666
spec 22 1432 1765
spec 13667 51 13668
subst 13648 13653 13650 13664 13669
subst 13648 13650 13319 13651 13670
s 13318
= 1 13647
+ 13318 0
s 13674
+ 13321 0
s 13676
= 13677 198
add0 13318
law 13679
refl 13675
law 13681
subst 13678 13674 13318 13680 13682
addS 13318 0
law 13684
subst 13648 13675 13672 13683 13685
refl 13646
law 13687
subst 13673 13646 13672 13686 13688
= 671 198
= 573 1
* 12987 1
* 12389 5
= 13693 1
+ 55 243
+ 1261 807
= 13696 1
+ 1 243
+ 5 807
= 13699 8
refl 13698
law 13701
subst 13700 243 1432 9106 13702
+ 1 807
= 13696 13704
refl 13695
law 13706
subst 13705 55 1 1781 13707
subst 13697 13698 13318 13703 13708
* 12389 1
+ 55 809
= 13710 13711
spec 1796 117 1797
spec 13712 1 13713
subst 13694 13695 13318 13709 13714
= 573 64
refl 293
law 13717
subst 13716 288 12987 13198 13718
subst 13691 13692 13318 13715 13719
refl 449
law 13721
subst 13690 293 13318 13720 13722
subst 13645 13672 13646 13689 13723
subst 13645 13646 13319 13671 13724
refl 451
law 13726
subst 13644 449 13319 13725 13727
subst 13317 13637 13320 13642 13728
subst 13317 13320 13249 13636 13729
refl 452
law 13731
subst 13316 451 13249 13730 13732
subst 12835 13250 12845 13315 13733
subst 12835 12845 456 13245 13734
gen 13735
gen 13736
gen 13737
gen 13738
mp 461 12832 13739
intro 13740
imp 428 11631
all 13742
imp 13743 89
all 13744
imp 13745 89
imp 209 13746
all 13747
spec 13747 1 1673
spec 97 1 1673
mp 97 13749 13750
intro 13751
imp 292 11631
all 13753
imp 13754 89
all 13755
imp 13756 89
imp 384 13757
imp 13747 13758
all 13759
= 7 0
imp 13761 89
all 13762
imp 13763 89
imp 13764 439
all 13765
imp 13766 89
all 13767
imp 13768 89
imp 102 13769
ind 13747
s 8616
* 13772 1
* 308 0
s 13774
= 13773 13775
imp 13776 89
all 13777
imp 13778 89
imp 13764 13779
all 13780
spec 13767 0 1673
spec 186 1 1673
imp 102 191
imp 1279 13784
spec 7308 0 7309
spec 13785 1 13786
mp 13764 13787 1673
mp 102 13788 8032
mp 185 13783 13789
intro 13790
dne 13791
intro 13792
gen 13793
mp 13781 13782 13794
intro 13795
intro 13796
mp 13770 13771 13797
spec 10860 5 10861
mp 107 13799 10863
mp 384 13800 1673
mp 209 1673 13801
* 10293 17
s 13803
= 11641 13804
imp 13805 89
all 13806
imp 13807 89
imp 8925 13808
all 13809
imp 13810 89
all 13811
imp 13812 89
* 389 5
= 13814 11827
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
* 519 5
= 13821 11838
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 851 13828
imp 7460 13829
imp 10291 13830
imp 1115 13831
imp 8607 10337
imp 234 13833
all 13834
* 690 5
s 11870
= 13836 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 384 13844
imp 10426 13845
imp 13835 13846
imp 5831 13847
all 13848
= 59 695
imp 13850 89
all 13851
imp 13852 89
imp 368 13853
imp 234 13854
all 13855
* 9618 5
* 10513 1
s 13858
= 13857 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 384 13866
imp 380 13867
imp 13856 13868
imp 5884 13869
all 13870
all 13871
spec 405 117 1673
spec 13872 17 13873
spec 13849 17 13874
spec 13832 5 13875
mp 364 13876 1673
mp 376 13877 1673
mp 7456 13878 7503
mp 1053 13879 1673
* 11978 17
s 13881
= 12006 13882
imp 13883 89
all 13884
imp 13885 89
imp 8940 13886
all 13887
imp 13888 89
all 13889
imp 13890 89
= 7 1330
imp 13892 89
all 13893
imp 13894 89
* 10613 1
* 10644 17
s 13897
= 13896 13898
imp 13899 89
all 13900
imp 13901 89
imp 13895 13902
all 13903
imp 13904 89
all 13905
imp 13906 89
* 132 13882
+ 13908 17
* 11978 13909
s 13910
= 12006 13911
imp 13912 89
all 13913
imp 13914 89
imp 8940 13915
all 13916
* 17 11827
+ 13918 1
spec 13905 13919 1673
* 9618 1
= 13921 5
imp 13922 89
all 13923
imp 13924 89
s 12082
* 11690 13926
* 117 13926
+ 13928 5
* 10293 13929
s 13930
= 1 13911
* 11978 1
s 13933
* 132 13934
+ 13935 1
* 11978 13936
s 13937
* 11980 13934
= 13938 13939
* 10644 1
s 13941
* 5 13942
+ 13943 1
* 10644 13944
s 13945
* 10644 5
s 13947
* 13948 13942
= 13946 13949
all 13950
spec 416 10293 1673
spec 13951 117 13952
spec 13940 5 13953
refl 13931
law 13955
subst 13932 13931 13927 13954 13956
imp 1979 89
* 11980 13882
= 12006 13959
imp 13960 89
all 13961
imp 13962 89
* 10644 369
s 13964
= 13921 13965
imp 13966 89
all 13967
imp 13968 89
* 13965 5
= 13921 13970
imp 13971 89
all 13972
imp 13973 89
imp 13969 13974
= 11930 17
imp 13976 89
all 13977
imp 13978 89
= 11930 69
imp 13980 89
all 13981
imp 13982 89
imp 13979 13983
all 13984
* 198 517
s 13986
spec 254 13987 1673
spec 13985 11690 13988
spec 13975 13926 13989
= 13896 13965
imp 13991 89
all 13992
imp 13993 89
imp 5848 13994
spec 13995 1 1673
spec 214 132 11585
spec 256 132 9548
mp 8940 13998 1673
mp 9654 13997 13999
mp 13958 14000 1673
mp 892 13996 14001
mp 12010 13990 14002
mp 13963 1673 14003
intro 14004
* 10644 117
s 14006
* 13965 14007
= 13896 14008
imp 14009 89
all 14010
imp 14011 89
subst 724 1 132 1673 1921
* 1330 695
s 14014
* 14015 1
= 14016 5
imp 14017 89
all 14018
imp 14019 89
* 13926 11690
= 1 13959
* 11980 1
* 1 11980
= 14023 14024
spec 66 11690 1673
spec 14025 13926 14026
refl 13927
law 14028
subst 14022 13927 14021 14027 14029
* 568 524
s 14031
* 14032 1
= 14033 13882
imp 14034 89
all 14035
imp 14036 89
= 14016 14007
imp 14038 89
all 14039
imp 14040 89
* 14007 5
= 14016 14042
imp 14043 89
all 14044
imp 14045 89
imp 14041 14046
* 2927 2161
s 14048
* 14049 1
= 14050 17
imp 14051 89
all 14052
imp 14053 89
= 14050 69
imp 14055 89
all 14056
imp 14057 89
imp 14054 14058
all 14059
* 566 517
s 14061
spec 254 14062 1673
spec 14060 13926 14063
spec 14047 11690 14064
* 14062 17
= 14066 13926
spec 14035 17 1673
mp 14067 14068 1673
intro 14069
mp 14037 14065 14070
subst 14020 14021 13927 14030 14071
subst 14012 132 1 14013 14072
mp 13963 1673 14073
intro 14074
mp 13958 14005 14075
intro 14076
dne 14077
subst 13925 13927 13931 13957 14078
intro 14079
gen 14080
mp 13917 13920 14081
intro 14082
mp 13907 1673 14083
intro 14084
gen 14085
mp 13817 1673 14086
intro 14087
dne 14088
mp 13891 1673 14089
intro 14090
gen 14091
mp 13820 13880 14092
intro 14093
dne 14094
mp 13813 1673 14095
intro 14096
gen 14097
mp 13745 13802 14098
intro 14099
dne 14100
intro 14101
intro 14102
gen 14103
mp 13760 13798 14104
mp 13748 13752 14105
intro 14106
intro 14107
gen 14108
gen 14109
mp 448 13741 14110
intro 14111
s 153
* 17 14113
+ 14114 5
* 117 14115
s 14116
= 14117 1
* 17 17
* 5 14119
* 1 14120
+ 2065 3402
+ 14121 14122
+ 51 14123
s 353
* 14125 14113
= 1 14126
= 14126 1
+ 51 3402
+ 51 2065
* 14129 14130
+ 51 1460
+ 51 3290
* 14132 14133
= 14134 1
+ 14121 3402
+ 14130 14136
* 5 12838
+ 14138 1460
+ 14133 14139
= 14140 1
+ 2065 14136
+ 51 14142
+ 3290 14139
+ 51 14144
= 14145 221
+ 14138 1
+ 3290 14147
+ 14138 3310
= 14148 14149
+ 1458 8
+ 1458 1
+ 5 14152
= 14151 14153
all 14154
spec 34 2065 1673
spec 14155 14121 14156
spec 14150 3402 14157
refl 14143
law 14159
subst 14146 14142 14123 14158 14160
+ 14133 1
+ 51 3310
= 14162 14163
spec 2451 2065 2452
spec 14164 14136 14165
subst 14141 14143 14124 14161 14166
* 51 14130
* 3402 14130
+ 14168 14169
* 51 14133
* 1460 14133
+ 14171 14172
= 14173 1
+ 14130 14169
+ 14133 14172
= 14176 14162
= 14172 1
+ 3402 14121
+ 1460 1
+ 1 1460
= 14180 14181
spec 15 3402 1673
spec 14182 14121 14183
* 3402 2065
+ 13129 14185
* 1460 51
* 1460 3290
+ 14187 14188
= 14189 1
+ 3402 14185
+ 1460 14188
= 14192 14180
= 14188 1
* 1 14119
* 5 14195
* 5 12837
* 17 14197
= 14198 1
* 64 14119
spec 13138 14119 13139
* 59 14119
* 69 12837
* 1 12837
= 14203 14204
= 70 2065
spec 66 5 1673
spec 14206 1 14207
refl 14202
law 14209
subst 14205 59 64 14208 14210
= 1 14203
spec 4249 1 4250
spec 84 14119 14213
subst 14212 14202 14196 14214 14210
subst 14199 14202 14200 14211 14215
subst 14199 14200 14121 14201 14216
* 17 2065
* 5 14218
* 117 3290
* 17 14220
= 14221 70
= 14220 1
* 2065 17
spec 4173 17 4174
* 70 17
* 153 117
= 14227 1432
refl 14226
law 14229
subst 14228 70 2065 3314 14230
= 1 14227
spec 4185 17 4191
subst 14232 14226 14218 14233 14230
subst 14223 14226 14224 14231 14234
subst 14223 14224 14195 14225 14235
refl 14219
law 14237
subst 14222 14218 14195 14236 14238
spec 4248 2065 4251
subst 14194 14219 14196 14239 14240
subst 14194 14196 14121 14217 14241
refl 14191
law 14243
subst 14193 14185 14121 14242 14244
+ 1 14188
= 14189 14246
spec 53 3402 1673
refl 14186
law 14249
subst 14247 13129 3402 14248 14250
subst 14190 14191 14179 14245 14251
* 1460 221
+ 14187 4246
= 14253 14254
* 4051 8
* 4051 5
+ 14257 13067
= 14256 14258
all 14259
spec 74 3402 1673
spec 14260 51 14261
spec 14255 2065 14262
subst 14178 14186 14179 14252 14263
subst 14178 14179 14136 14184 14264
refl 14175
law 14266
subst 14177 14169 14136 14265 14267
+ 1 14172
= 14173 14269
= 14171 1
+ 2465 3341
+ 2465 3343
= 14273 1
+ 51 3341
+ 51 3343
= 14276 221
refl 14275
law 14278
subst 14277 3341 2065 3349 14279
= 14273 3353
refl 14272
law 14282
subst 14281 2465 51 2476 14283
subst 14274 14275 14130 14280 14284
spec 2483 2065 2489
subst 14271 14272 14130 14285 14286
refl 14170
law 14288
subst 14270 14168 14130 14287 14289
subst 14174 14175 14137 14268 14290
* 14132 1
+ 55 4246
= 14292 14293
spec 1796 3402 1797
spec 14294 14130 14295
subst 14135 14170 14137 14291 14296
subst 14135 14137 14124 14167 14297
* 14129 407
* 14132 14113
= 14300 14292
= 14113 1
+ 2065 51
+ 1 3290
= 3310 14304
spec 15 2065 1673
spec 14305 51 14306
s 2065
+ 3290 51
= 1 14309
= 14309 1
+ 2065 0
s 14312
+ 3290 0
s 14314
= 14315 198
add0 2065
law 14317
refl 14313
law 14319
subst 14316 14312 2065 14318 14320
addS 2065 0
law 14322
subst 14311 14313 14308 14321 14323
refl 14303
law 14325
subst 14310 14303 14308 14324 14326
= 14113 198
refl 407
law 14329
subst 14328 70 2065 3314 14330
subst 14302 14308 14303 14327 14331
subst 14302 14303 14130 14307 14332
refl 14299
law 14334
subst 14301 407 14130 14333 14335
* 1 14113
= 14126 14337
= 14125 1
+ 3402 51
spec 14182 51 14183
s 3402
+ 1460 51
= 1 14343
= 14343 1
+ 3402 0
s 14346
+ 1460 0
s 14348
= 14349 198
add0 3402
law 14351
refl 14347
law 14353
subst 14350 14346 3402 14352 14354
addS 3402 0
law 14356
subst 14345 14347 14342 14355 14357
refl 14340
law 14359
subst 14344 14340 14342 14358 14360
= 14125 198
refl 412
law 14363
subst 14362 69 3402 4256 14364
subst 14339 14342 14340 14361 14365
subst 14339 14340 14129 14341 14366
refl 413
law 14368
subst 14338 412 14129 14367 14369
subst 14128 14299 14131 14336 14370
subst 14128 14131 14124 14298 14371
subst 14127 413 14124 14372 14369
+ 14123 51
+ 3290 1460
+ 14138 14375
+ 14376 51
= 14377 1
+ 51 14122
+ 14121 14379
+ 14138 221
+ 51 14147
= 14381 14382
* 17 12860
+ 14384 8
+ 14384 1
+ 5 14386
= 14385 14387
all 14388
spec 34 14121 1673
spec 14389 51 14390
spec 14383 14122 14391
+ 14122 51
+ 14121 14393
+ 14375 51
+ 14138 14395
= 14396 14147
= 14395 1
+ 2065 14129
+ 3290 221
= 14400 14163
spec 14155 51 14156
spec 14401 3402 14402
+ 2065 14340
+ 3290 14343
= 14405 3310
refl 14404
law 14407
subst 14406 14340 14129 14341 14408
+ 14375 1
+ 3290 14180
= 14410 14411
+ 1458 5
+ 14413 1
= 14414 14151
all 14415
spec 23 2065 1673
spec 14416 3402 14417
spec 14412 51 14418
subst 14398 14404 14399 14409 14419
subst 14398 14399 14379 14403 14420
refl 14394
law 14422
subst 14397 14393 14379 14421 14423
+ 14376 1
+ 14138 14410
= 14425 14426
+ 14384 5
+ 14428 1
= 14429 14385
all 14430
spec 23 14121 1673
spec 14431 14122 14432
spec 14427 51 14433
subst 14378 14394 14380 14424 14434
subst 14378 14380 14124 14392 14435
s 14123
= 1 14377
+ 14123 0
s 14439
+ 14376 0
s 14441
= 14442 198
add0 14123
law 14444
refl 14440
law 14446
subst 14443 14439 14123 14445 14447
addS 14123 0
law 14449
subst 14378 14440 14437 14448 14450
refl 14374
law 14452
subst 14438 14374 14437 14451 14453
= 14117 198
= 14116 1
+ 3448 5
+ 1 14457
* 17 14458
* 5 1460
+ 14460 17
+ 5 14461
* 117 14462
= 14463 1
* 17 14457
+ 70 14465
* 117 14461
+ 153 14467
= 14468 1
+ 2065 14465
+ 3290 14467
= 14471 3310
= 14467 1
* 17 3448
+ 14474 69
* 117 14460
+ 14476 353
= 14477 1
+ 14121 69
+ 14138 353
= 14480 14147
refl 14479
law 14482
subst 14481 69 3402 4256 14483
+ 1 353
= 14477 14485
= 14476 1
* 17 3402
* 1 14488
* 5 13516
= 14490 59
= 13516 1
* 3402 17
spec 4248 17 4251
* 69 17
= 13522 1432
refl 14495
law 14497
subst 14496 69 3402 4256 14498
= 1 13522
spec 4263 17 4264
subst 14500 14495 14488 14501 14498
subst 14492 14495 14493 14499 14502
subst 14492 14493 14120 14494 14503
refl 14489
law 14505
subst 14491 14488 14120 14504 14506
* 2065 3402
spec 4173 3402 4174
* 70 3402
* 153 1460
= 14511 12836
refl 14510
law 14513
subst 14512 70 2065 3314 14514
= 1 14511
spec 4185 3402 4191
subst 14516 14510 14474 14517 14514
subst 14487 14510 14508 14515 14518
subst 14487 14508 14489 14509 14519
subst 14487 14489 14121 14507 14520
refl 14475
law 14522
subst 14486 14474 14121 14521 14523
subst 14478 14479 14136 14484 14524
+ 14460 1
* 117 14526
+ 14476 243
= 14527 14528
spec 3330 3448 3331
spec 14529 5 14530
subst 14473 14475 14136 14525 14531
refl 14470
law 14533
subst 14472 14465 14136 14532 14534
+ 1 14467
= 14468 14536
refl 14466
law 14538
subst 14537 70 2065 3314 14539
subst 14469 14470 14142 14535 14540
spec 3326 14457 3332
subst 14464 14466 14142 14541 14542
subst 14464 14142 14123 14158 14543
= 14116 243
= 14115 1
+ 14457 1
+ 14461 5
= 14548 1
+ 3448 13
+ 14460 8
+ 5 14526
= 14551 14552
* 17 4051
+ 14554 8
+ 14554 1
+ 5 14556
= 14555 14557
all 14558
spec 34 3448 1673
spec 14559 1 14560
spec 14553 5 14561
+ 3448 8
+ 14460 18
= 14564 14526
refl 14563
law 14566
subst 14565 8 13 9163 14567
+ 14461 1
+ 14460 25
= 14569 14570
+ 14554 5
+ 14572 1
= 14573 14555
all 14574
spec 23 3448 1673
spec 14575 5 14576
spec 14571 1 14577
subst 14549 14563 14550 14568 14578
subst 14549 14550 14458 14562 14579
= 14115 13
= 14114 1
* 5 14130
* 17 14133
= 14584 1
+ 5 3448
spec 2508 3448 2509
* 5 2065
+ 12247 14588
* 17 3290
+ 12250 14590
= 14591 1
+ 5 14588
+ 17 14590
= 14594 25
= 14590 1
* 64 17
spec 13138 17 13139
* 59 17
* 69 117
= 14600 1432
refl 14599
law 14602
subst 14601 59 64 14208 14603
= 1 14600
spec 84 17 14213
subst 14605 14599 14588 14606 14603
subst 14596 14599 14597 14604 14607
subst 14596 14597 3448 14598 14608
refl 14593
law 14610
subst 14595 14588 3448 14609 14611
+ 1 14590
= 14591 14613
refl 14589
law 14615
subst 14614 12247 5 12270 14616
subst 14592 14593 14586 14612 14617
spec 12277 2065 12278
subst 14585 14589 14586 14618 14619
subst 14585 14586 14457 14587 14620
= 14114 70
refl 408
law 14623
subst 14622 407 14130 14333 14624
subst 14582 14583 14457 14621 14625
refl 409
law 14627
subst 14581 408 14457 14626 14628
subst 14546 14547 14458 14580 14629
refl 410
law 14631
subst 14545 409 14458 14630 14632
subst 14456 14459 14123 14544 14633
refl 411
law 14635
subst 14455 410 14123 14634 14636
subst 14118 14437 14374 14454 14637
subst 14118 14374 14124 14436 14638
subst 14118 14124 413 14373 14639
gen 14640
gen 14641
gen 14642
mp 417 14112 14643
intro 14644
* 9987 5
* 14062 1
s 14647
= 14646 14648
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
= 58 369
imp 14656 89
all 14657
spec 10290 198 1673
spec 225 1 1673
mp 225 14659 14660
= 118 132
imp 14662 89
all 14663
imp 14664 89
spec 7304 117 7310
+ 198 5
= 14667 17
spec 426 5 1673
+ 6 17
= 14670 1
+ 51 13
+ 173 5
= 1 14673
= 14673 1
+ 2423 5
= 14676 1
+ 51 18
= 14678 221
refl 1747
law 14680
subst 14679 8 13 9163 14681
spec 2448 1 2453
subst 14677 1747 14672 14682 14683
= 14673 13
refl 7
law 14686
subst 14685 6 1792 2530 14687
subst 14675 2449 14672 14684 14688
subst 14674 7 14672 14689 14687
+ 221 5
spec 2451 1 2452
spec 2450 5 14692
= 14670 42
= 6 1
= 1 1754
= 1754 1
s 2074
= 2515 198
add0 1
law 14700
refl 14698
law 14702
subst 14699 2074 1 14701 14703
addS 1 0
law 14705
subst 14697 14698 198 14704 14706
refl 1752
law 14708
subst 14696 1752 198 14707 14709
subst 14695 1752 221 1758 14710
refl 14667
law 14712
subst 14694 198 221 14711 14713
subst 14671 14691 14672 14693 14714
subst 14671 14672 7 14690 14715
subst 14671 7 17 1673 14716
mp 14668 14669 14717
intro 14718
mp 428 14666 14719
mp 14665 14720 1673
mp 851 14661 14721
* 10452 5
s 14033
= 14723 14724
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
* 9987 1
* 9986 9986
* 9986 14733
s 14734
= 14732 14735
imp 14736 89
all 14737
= 221 9986
imp 14739 89
all 14740
imp 14741 89
spec 351 385 1673
= 221 573
imp 14744 89
all 14745
imp 14746 89
imp 234 14747
imp 5607 14748
spec 241 173 1673
spec 14749 369 14750
mp 3134 14751 3140
mp 5831 14752 1673
mp 14742 14743 14753
* 568 695
s 14755
* 14756 5
s 14016
= 14757 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
* 566 17
* 566 10451
* 14766 14767
+ 14768 5
* 10452 14769
= 14770 14724
imp 14771 89
all 14772
imp 14773 89
* 288 9986
* 8642 14775
+ 14776 1
spec 14763 14777 1673
* 9987 14777
* 14062 14776
s 14780
= 14779 14781
spec 14772 14776 1673
= 14770 1
* 9987 14776
+ 14785 14732
* 10452 14768
+ 14787 14723
= 14788 1
+ 14785 14735
* 10451 10451
* 10451 14791
s 14792
+ 14787 14793
= 14794 1
* 518 14776
s 14796
+ 14785 14797
* 10341 14768
s 14799
+ 14787 14800
= 14801 1
+ 9987 518
* 14803 14776
s 14804
+ 10452 10341
* 14806 14768
s 14807
* 1 14768
s 14809
= 14808 14810
= 1 14032
= 14032 1
+ 288 173
* 14814 517
s 14815
+ 566 288
* 14817 524
s 14818
= 14819 1
+ 9986 518
s 14821
= 1 14806
+ 10452 1
+ 10451 1
s 14825
= 14824 14826
spec 11 9986 1673
spec 14827 518 14828
refl 14803
law 14830
subst 14823 14803 14822 14829 14831
= 14819 198
* 14817 1
+ 576 293
= 14834 14835
+ 568 5
* 14837 1
+ 11080 59
= 14838 14839
all 14840
spec 80 288 1673
spec 14841 173 14842
spec 14836 517 14843
refl 14816
law 14845
subst 14833 14815 14821 14844 14846
subst 14820 14822 14803 14832 14847
s 6818
= 14032 14849
+ 288 17
s 14851
= 1 14817
addS 288 17
law 14854
refl 14814
law 14856
subst 14853 14814 14852 14855 14857
= 568 198
+ 566 117
= 1 14860
refl 14851
law 14862
subst 14861 14851 132 1673 14863
refl 566
law 14865
subst 14859 132 14851 14864 14866
subst 12412 14852 14814 14858 14867
refl 14062
law 14869
subst 14850 566 14814 14868 14870
subst 14813 14816 14803 14848 14871
subst 14812 14062 14803 14872 14870
refl 14805
law 14874
subst 14811 14803 14062 14873 14875
+ 14785 14796
s 14877
+ 14787 14799
s 14879
= 14880 198
= 1 14807
* 14806 1
* 10452 1
* 10341 1
+ 14884 14885
= 14883 14886
+ 14756 5
* 14888 1
* 14756 1
+ 14890 59
= 14889 14891
all 14892
spec 80 9987 1673
spec 14893 518 14894
spec 14887 14776 14895
refl 14804
law 14897
subst 14882 14804 14877 14896 14898
refl 14878
law 14900
subst 14881 14877 14804 14899 14901
addS 14785 14796
law 14903
subst 14802 14878 14805 14902 14904
subst 14802 14805 14781 14876 14905
+ 14787 198
= 14794 14907
= 1 14799
= 14799 1
* 173 8642
* 517 14775
* 14911 14912
* 524 14767
* 1 14914
= 14915 14792
* 288 14766
= 1 14917
= 14917 1
* 288 8628
* 288 17
* 566 14921
= 14922 576
refl 14920
law 14924
subst 14923 8628 517 1673 14925
+ 14460 3290
+ 3402 14927
+ 5 14928
= 1 14922
= 14922 1
+ 5 3402
* 12987 14932
* 12389 12840
= 14934 1
+ 14932 14927
+ 12840 1
+ 17 14180
= 14937 14938
spec 2561 3402 2562
spec 14939 14927 14940
* 51 14932
* 117 14932
+ 14942 14943
* 51 12840
* 132 12840
+ 14945 14946
= 14947 1
+ 14932 14943
+ 12840 14946
= 14950 14937
= 14946 1
+ 3290 14460
+ 1 1458
= 14152 14954
spec 15 3290 1673
spec 14955 14460 14956
* 117 3402
+ 153 14958
* 132 1460
+ 151 14960
= 14961 1
+ 3290 14958
+ 1458 14960
= 14964 14152
= 14960 1
* 5 353
* 17 883
= 14968 70
refl 14967
law 14970
subst 14969 353 1460 4391 14971
* 3290 17
* 1458 1
* 17 809
= 14974 14975
spec 4249 117 4250
spec 14976 17 14977
* 153 17
* 151 117
= 14980 1432
refl 14979
law 14982
subst 14981 153 3290 13557 14983
= 1 14980
* 151 1
* 132 70
= 14986 14987
spec 13532 5 13533
spec 14988 17 14989
subst 14985 14979 14958 14990 14983
subst 14966 14979 14973 14984 14991
subst 14966 14973 14967 14978 14992
subst 14966 14967 14460 14972 14993
refl 14963
law 14995
subst 14965 14958 14460 14994 14996
+ 1 14960
= 14961 14998
refl 14959
law 15000
subst 14999 153 3290 13557 15001
subst 14962 14963 14953 14997 15002
* 132 25
+ 151 809
= 15004 15005
* 369 8
+ 979 982
= 15007 15008
all 15009
spec 74 117 1673
spec 15010 5 15011
spec 15006 3402 15012
subst 14952 14959 14953 15003 15013
subst 14952 14953 14927 14957 15014
refl 14949
law 15016
subst 14951 14943 14927 15015 15017
+ 1 14946
= 14947 15019
= 14945 1
+ 1261 3429
+ 2048 13602
= 15023 1
+ 5 3429
+ 17 13602
= 15026 25
spec 56 3402 1673
refl 15025
law 15029
subst 15027 3429 3402 15028 15030
+ 1 13602
= 15023 15032
refl 15022
law 15034
subst 15033 1261 5 2053 15035
subst 15024 15025 14932 15031 15036
spec 13622 3402 13623
subst 15021 15022 14932 15037 15038
refl 14944
law 15040
subst 15020 14942 14932 15039 15041
subst 14948 14949 14936 15018 15042
spec 13712 14932 13713
subst 14935 14944 14936 15043 15044
subst 14935 14936 14929 14941 15045
* 12987 8628
* 12389 14921
= 15048 13710
= 14921 1
* 2423 5
* 12987 17
= 15052 1
+ 1261 69
+ 2048 353
= 15055 1
+ 5 69
+ 17 353
= 15058 25
refl 15057
law 15060
subst 15059 69 3402 4256 15061
= 15055 14485
refl 15054
law 15064
subst 15063 1261 5 2053 15065
subst 15056 15057 14932 15062 15066
= 13692 13695
spec 1796 17 1797
spec 15068 5 15069
subst 15053 15054 14932 15067 15070
= 14921 2065
= 288 1
spec 6891 51 6892
= 1 13183
= 13183 1
= 13187 198
refl 2517
law 15078
subst 15077 2516 17 6681 15079
addS 17 0
law 15081
subst 15076 2517 173 15080 15082
refl 2511
law 15084
subst 15075 2511 173 15083 15085
subst 15073 2511 2423 15074 15086
refl 8628
law 15088
subst 15072 173 2423 15087 15089
subst 15050 15051 14932 15071 15090
refl 15047
law 15092
subst 15049 8628 14932 15091 15093
* 1 14921
= 14922 15095
subst 15096 288 12987 13198 14925
subst 14931 15047 14933 15094 15097
subst 14931 14933 14929 15046 15098
subst 14930 14920 14929 15099 14925
+ 5 3290
* 2423 15101
+ 17 1458
* 12987 15103
= 15104 1
+ 3402 14460
+ 15101 15106
+ 1460 14554
+ 15103 15108
= 15109 1
+ 3290 15106
+ 5 15111
+ 1458 15108
+ 17 15113
= 15114 25
= 15113 1
+ 3402 14953
+ 1458 14554
+ 1460 15118
= 15119 14180
refl 15117
law 15121
subst 15120 14953 14927 14957 15122
+ 1458 14180
+ 1460 14152
= 15124 15125
+ 4049 8
+ 5 4296
= 15127 15128
all 15129
spec 34 3290 1673
spec 15130 3402 15131
spec 15126 14460 15132
subst 15116 15117 14928 15123 15133
refl 15112
law 15135
subst 15115 15111 14928 15134 15136
+ 15103 1
+ 17 14152
= 15138 15139
spec 2561 3290 2562
spec 15140 15106 15141
subst 15110 15112 14929 15137 15142
* 51 15101
* 17 15101
+ 15144 15145
* 51 15103
* 117 15103
+ 15147 15148
= 15149 1
+ 15101 15145
+ 15103 15148
= 15152 15138
= 15148 1
+ 69 14590
* 117 1458
+ 353 15156
= 15157 1
+ 3402 14590
+ 1460 15156
= 15160 14180
= 15156 1
* 3402 117
spec 4248 117 4251
* 353 132
= 15165 2997
refl 14600
law 15167
subst 15166 69 3402 4256 15168
= 1 15165
spec 4263 117 4264
subst 15170 14600 14590 15171 15168
subst 15162 14600 15163 15169 15172
subst 15162 15163 14460 15164 15173
refl 15159
law 15175
subst 15161 14590 14460 15174 15176
+ 1 15156
= 15157 15178
refl 15155
law 15180
subst 15179 69 3402 4256 15181
subst 15158 15159 15106 15177 15182
* 117 25
+ 353 243
= 15184 15185
spec 3330 5 3331
spec 15186 3290 15187
subst 15154 15155 15106 15183 15188
refl 15151
law 15190
subst 15153 15145 15106 15189 15191
+ 1 15148
= 15149 15193
= 15147 1
+ 1261 3343
* 51 1458
+ 2048 15197
= 15198 1
+ 5 3343
+ 17 15197
= 15201 25
spec 56 3290 1673
refl 15200
law 15204
subst 15202 3343 3290 15203 15205
+ 1 15197
= 15198 15207
refl 15196
law 15209
subst 15208 1261 5 2053 15210
subst 15199 15200 15101 15206 15211
spec 13622 3290 13623
subst 15195 15196 15101 15212 15213
refl 15146
law 15215
subst 15194 15144 15101 15214 15216
subst 15150 15151 15107 15192 15217
spec 15068 15101 15069
subst 15105 15146 15107 15218 15219
subst 15105 15107 14929 15143 15220
* 2423 8642
* 12987 14766
= 15223 13692
= 14766 1
* 12987 5
* 12389 17
= 15227 1
+ 1261 153
+ 2048 151
= 15230 1
+ 5 153
+ 17 151
= 15233 25
refl 15232
law 15235
subst 15234 153 3290 13557 15236
+ 1 151
= 15230 15238
refl 15229
law 15240
subst 15239 1261 5 2053 15241
subst 15231 15232 15101 15237 15242
spec 13712 5 13713
subst 15228 15229 15101 15243 15244
= 14766 2065
refl 8642
law 15247
subst 15246 288 12987 13198 15248
subst 15225 15226 15101 15245 15249
refl 15222
law 15251
subst 15224 8642 15101 15250 15252
* 1 14766
= 14917 15254
refl 14911
law 15256
subst 15255 173 2423 15087 15257
subst 14919 15222 15102 15253 15258
subst 14919 15102 14929 15221 15259
subst 14919 14929 14920 15100 15260
subst 14919 14920 9986 14926 15261
subst 14918 14911 9986 15262 15257
* 10451 1
= 15264 14792
= 1 14914
= 14914 1
* 517 288
* 15268 9986
* 524 566
* 15270 10451
* 1 10451
= 15271 15272
= 3831 6818
spec 66 517 1673
spec 15274 288 15275
refl 15269
law 15277
subst 15273 15268 9986 15276 15278
= 1 15271
* 15270 1
* 524 576
= 15281 15282
* 3859 1
* 695 59
= 15284 15285
all 15286
spec 86 517 1673
spec 15287 288 15288
spec 15283 9986 15289
subst 15280 15269 14912 15290 15278
subst 15267 15269 14733 15279 15291
refl 14912
law 15293
subst 15266 14912 14733 15292 15294
refl 14734
law 15296
subst 15265 14733 14912 15295 15297
subst 14916 9986 14911 15263 15298
* 14766 1
* 10341 15300
* 14917 3831
= 15301 15302
* 11887 59
* 573 3861
= 15304 15305
all 15306
* 4571 59
* 1405 70
= 15308 15309
all 15310
all 15311
spec 359 173 1673
spec 15312 517 15313
spec 15307 8642 15314
spec 15303 14775 15315
subst 14910 14913 14734 15299 15316
refl 14796
law 15318
subst 14909 14796 14734 15317 15319
refl 14790
law 15321
subst 14908 14734 14796 15320 15322
subst 14795 14798 14781 14906 15323
+ 14787 1
= 14788 15325
refl 14786
law 15327
subst 15326 14732 14735 1673 15328
subst 14789 14790 14781 15324 15329
+ 14768 1
* 10452 15331
+ 14787 14884
= 15332 15333
* 14756 8
+ 14757 14890
= 15335 15336
all 15337
spec 74 9987 1673
spec 15338 14776 15339
spec 15334 1 15340
subst 14784 14786 14781 15330 15341
mp 14782 14783 15342
intro 15343
mp 14774 14778 15344
intro 15345
mp 14765 1673 15346
intro 15347
gen 15348
mp 14738 14754 15349
intro 15350
dne 15351
mp 14731 1673 15352
intro 15353
gen 15354
mp 14658 14722 15355
intro 15356
dne 15357
mp 14655 1673 15358
intro 15359
gen 15360
mp 383 1673 15361
intro 15362
dne 15363
intro 15364
intro 15365
intro 15366
intro 15367
gen 15368
gen 15369
gen 15370
gen 15371
mp 406 14645 15372
intro 15373
* 883 69
= 15375 1
* 117 83
* 117 69
* 132 15378
= 15379 1
* 117 13137
* 151 153
= 1 15382
spec 14988 70 14989
refl 355
law 15385
subst 15383 355 15381 15384 15386
= 15379 809
= 15378 1
* 17 153
= 1 15390
= 15390 1
= 15390 70
refl 13137
law 15394
subst 15393 70 2065 3314 15395
subst 15392 14588 3448 14609 15396
subst 15391 13137 3448 15397 15395
* 17 64
= 14958 1
* 1 69
= 14967 59
refl 15401
law 15403
subst 15402 69 3402 4256 15404
* 2065 5
spec 4173 5 4174
* 70 5
= 14979 2065
refl 15408
law 15410
subst 15409 70 2065 3314 15411
= 1 14979
spec 4185 5 4191
subst 15413 15408 15399 15414 15411
subst 15400 15408 15406 15412 15415
subst 15400 15406 15401 15407 15416
subst 15400 15401 3448 15405 15417
= 15378 243
refl 83
law 15420
subst 15419 59 64 14208 15421
subst 15389 15399 3448 15418 15422
subst 15389 3448 13137 15398 15423
refl 15377
law 15425
subst 15388 83 13137 15424 15426
subst 15380 15381 355 15387 15427
spec 13531 59 13534
subst 15376 15377 355 15428 15429
gen 15430
gen 15431
gen 15432
gen 15433
mp 360 15374 15434
intro 15435
* 17 14119
s 15437
= 8631 15438
imp 15439 89
all 15440
imp 15441 89
s 59
* 6 15443
= 15444 346
spec 15440 15443 1673
s 64
* 198 15447
* 1 1
* 1 15449
s 15450
= 15448 15451
s 6
* 6 5
s 15454
* 15453 15455
= 15456 1
+ 15449 15450
+ 15449 15458
+ 15449 15459
+ 1 15460
+ 1 15461
+ 1 15462
+ 51 15463
+ 51 15464
* 198 198
* 198 15466
s 15467
* 6 6
* 6 15469
s 15470
= 1 15471
= 15471 1
+ 15464 51
+ 344 345
+ 344 15475
+ 344 15476
+ 5 15477
+ 5 15478
+ 5 15479
+ 51 15480
+ 15481 51
= 15482 1
+ 15463 51
+ 51 15484
+ 15480 51
+ 51 15486
= 15487 221
= 15486 1
+ 51 15462
+ 1 15490
spec 1748 15462 1750
+ 15462 51
+ 1 15493
+ 15479 51
+ 5 15495
= 15496 8
= 15495 1
+ 51 15461
+ 1 15499
spec 1748 15461 1750
+ 15461 51
+ 1 15502
+ 15478 51
+ 5 15504
= 15505 8
= 15504 1
+ 51 15460
+ 1 15508
spec 1748 15460 1750
+ 15460 51
+ 1 15511
+ 15477 51
+ 5 15513
= 15514 8
= 15513 1
+ 51 15459
+ 15449 15517
+ 344 221
+ 344 1
+ 51 15520
= 15519 15521
+ 14119 8
+ 14119 1
+ 5 15524
= 15523 15525
all 15526
spec 34 15449 1673
spec 15527 51 15528
spec 15522 15459 15529
+ 15459 51
+ 15449 15531
+ 15476 51
+ 344 15533
= 15534 15520
= 15533 1
+ 51 15458
+ 15449 15537
spec 15522 15458 15529
+ 15458 51
+ 15449 15540
+ 15475 51
+ 344 15542
= 15543 15520
= 15542 1
+ 51 15450
+ 15449 15546
spec 15522 15450 15529
+ 15450 51
+ 15449 15549
+ 345 51
+ 344 15551
= 15552 15520
+ 345 1
+ 1 345
= 15554 15555
spec 15 15450 1673
spec 15556 51 15557
refl 15550
law 15559
subst 15553 15549 15546 15558 15560
+ 15475 1
+ 344 15554
= 15562 15563
+ 14119 5
+ 15565 1
= 15566 15523
all 15567
spec 23 15449 1673
spec 15568 15450 15569
spec 15564 51 15570
subst 15545 15550 15547 15561 15571
subst 15545 15547 15537 15548 15572
refl 15541
law 15574
subst 15544 15540 15537 15573 15575
+ 15476 1
+ 344 15562
= 15577 15578
spec 15568 15458 15569
spec 15579 51 15580
subst 15536 15541 15538 15576 15581
subst 15536 15538 15517 15539 15582
refl 15532
law 15584
subst 15535 15531 15517 15583 15585
+ 15477 1
+ 344 15577
= 15587 15588
spec 15568 15459 15569
spec 15589 51 15590
subst 15516 15532 15518 15586 15591
subst 15516 15518 15508 15530 15592
refl 15512
law 15594
subst 15515 15511 15508 15593 15595
+ 15478 1
+ 5 15587
= 15597 15598
spec 22 15460 1765
spec 15599 51 15600
subst 15507 15512 15509 15596 15601
subst 15507 15509 15499 15510 15602
refl 15503
law 15604
subst 15506 15502 15499 15603 15605
+ 15479 1
+ 5 15597
= 15607 15608
spec 22 15461 1765
spec 15609 51 15610
subst 15498 15503 15500 15606 15611
subst 15498 15500 15490 15501 15612
refl 15494
law 15614
subst 15497 15493 15490 15613 15615
+ 15480 1
+ 5 15607
= 15617 15618
spec 22 15462 1765
spec 15619 51 15620
subst 15489 15494 15491 15616 15621
subst 15489 15491 15464 15492 15622
refl 15485
law 15624
subst 15488 15484 15464 15623 15625
+ 15481 1
+ 51 15617
= 15627 15628
spec 2451 15463 2452
spec 15629 51 15630
subst 15483 15485 15465 15626 15631
s 15464
= 1 15482
+ 15464 0
s 15635
+ 15481 0
s 15637
= 15638 198
add0 15464
law 15640
refl 15636
law 15642
subst 15639 15635 15464 15641 15643
addS 15464 0
law 15645
subst 15483 15636 15633 15644 15646
refl 15474
law 15648
subst 15634 15474 15633 15647 15649
= 15471 198
= 15470 1
+ 1 15449
+ 1 15653
+ 51 15654
* 221 15655
+ 5 344
+ 5 15657
+ 51 15658
* 1792 15659
= 15660 1
+ 1 15459
+ 15655 15662
+ 5 15476
+ 15659 15664
= 15665 1
+ 15654 15662
+ 51 15667
+ 15658 15664
+ 51 15669
= 15670 221
= 15669 1
+ 15653 15662
+ 1 15673
+ 15657 15664
+ 5 15675
= 15676 8
= 15675 1
+ 15449 15662
+ 1 15679
+ 344 15664
+ 5 15681
= 15682 8
+ 344 8
+ 5 15520
= 15684 15685
spec 15527 1 15528
spec 15686 15459 15687
refl 15680
law 15689
subst 15683 15679 15461 15688 15690
+ 15657 1
= 15692 15685
spec 22 15449 1765
spec 15693 15662 15694
subst 15678 15680 15462 15691 15695
refl 15674
law 15697
subst 15677 15673 15462 15696 15698
+ 15658 1
+ 5 15692
= 15700 15701
spec 22 15653 1765
spec 15702 15662 15703
subst 15672 15674 15463 15699 15704
refl 15668
law 15706
subst 15671 15667 15463 15705 15707
+ 15659 1
+ 51 15700
= 15709 15710
spec 2451 15654 2452
spec 15711 15662 15712
subst 15666 15668 15464 15708 15713
* 51 15655
* 1 15655
+ 15715 15716
* 51 15659
* 5 15659
+ 15718 15719
= 15720 1
+ 15655 15716
+ 15659 15719
= 15723 15709
= 15719 1
* 1 15654
+ 52 15726
* 5 15658
+ 12247 15728
= 15729 1
+ 1 15726
+ 5 15728
= 15732 8
= 15728 1
* 1 15653
+ 15449 15735
* 5 15657
+ 344 15737
= 15738 15520
* 5 8
+ 344 59
= 15740 15741
spec 73 1 12298
spec 15742 15449 15743
refl 15736
law 15745
subst 15739 15735 15458 15744 15746
spec 15742 15653 15743
subst 15734 15736 15459 15747 15748
refl 15731
law 15750
subst 15733 15726 15459 15749 15751
+ 1 15728
= 15729 15753
refl 15727
law 15755
subst 15754 52 1 12306 15756
subst 15730 15731 15662 15752 15757
spec 12313 15654 12314
subst 15725 15727 15662 15758 15759
refl 15722
law 15761
subst 15724 15716 15662 15760 15762
+ 1 15719
= 15720 15764
= 15718 1
* 51 15654
+ 2465 15767
* 51 15658
+ 2465 15769
= 15770 1
+ 51 15767
+ 51 15769
= 15773 221
= 15769 1
* 51 15653
+ 55 15776
* 51 15657
+ 1261 15778
= 15779 1
+ 1 15776
+ 5 15778
= 15782 8
= 15778 1
* 51 15449
+ 55 15785
* 51 344
+ 1261 15787
= 15788 1
+ 1 15785
+ 5 15787
= 15791 8
spec 56 15449 1673
refl 15790
law 15794
subst 15792 15785 15449 15793 15795
+ 1 15787
= 15788 15797
refl 15786
law 15799
subst 15798 55 1 1781 15800
subst 15789 15790 15653 15796 15801
spec 2487 1 2488
spec 2486 15449 15803
subst 15784 15786 15653 15802 15804
refl 15781
law 15806
subst 15783 15776 15653 15805 15807
+ 1 15778
= 15779 15809
refl 15777
law 15811
subst 15810 55 1 1781 15812
subst 15780 15781 15654 15808 15813
spec 2486 15653 15803
subst 15775 15777 15654 15814 15815
refl 15772
law 15817
subst 15774 15767 15654 15816 15818
+ 1 15769
= 15770 15820
refl 15768
law 15822
subst 15821 2465 51 2476 15823
subst 15771 15772 15655 15819 15824
spec 2483 15654 2489
subst 15766 15768 15655 15825 15826
refl 15717
law 15828
subst 15765 15715 15655 15827 15829
subst 15721 15722 15663 15763 15830
spec 1796 1 1797
spec 1795 15655 15832
subst 15661 15717 15663 15831 15833
subst 15661 15663 15464 15714 15834
* 221 15466
* 1792 15469
= 15837 1793
= 15469 1
* 221 221
* 1792 1792
= 15841 1
+ 221 15653
spec 2450 15653 14692
* 1 221
+ 2481 15845
* 5 1792
+ 2456 15847
= 15848 1
+ 221 15845
+ 1792 15847
= 15851 2449
= 15847 1
+ 52 15449
+ 12247 344
+ 1 344
= 15855 15856
refl 15854
law 15858
subst 15857 52 1 12306 15859
spec 12313 1 12314
subst 15853 15854 15653 15860 15861
refl 15850
law 15863
subst 15852 15845 15653 15862 15864
+ 1 15847
= 15848 15866
= 2456 1
= 2466 1
+ 51 55
= 2469 221
refl 15870
law 15872
subst 15871 55 1 1781 15873
= 2466 1785
refl 2482
law 15876
subst 15875 2465 51 2476 15877
subst 15869 15870 221 15874 15878
spec 2483 1 2489
subst 15868 2482 221 15879 15880
refl 15846
law 15882
subst 15867 2481 221 15881 15883
subst 15849 15850 15843 15865 15884
spec 1795 221 15832
subst 15842 15846 15843 15885 15886
subst 15842 15843 15655 15844 15887
* 221 198
* 1792 6
= 15890 1793
refl 15889
law 15892
subst 15891 198 221 14711 15893
* 1 6
= 15469 15895
refl 15466
law 15897
subst 15896 198 221 14711 15898
subst 15839 15889 15840 15894 15899
subst 15839 15840 15655 15888 15900
refl 15836
law 15902
subst 15838 15466 15655 15901 15903
* 1 15469
= 15470 15905
refl 15467
law 15907
subst 15906 198 221 14711 15908
subst 15652 15836 15656 15904 15909
subst 15652 15656 15464 15835 15910
refl 15468
law 15912
subst 15651 15467 15464 15911 15913
subst 15473 15633 15474 15650 15914
subst 15473 15474 15465 15632 15915
subst 15472 15468 15465 15916 15913
+ 51 221
+ 51 15653
* 15918 15919
+ 51 1792
+ 51 15657
* 15921 15922
= 15923 1
+ 1 15662
+ 51 15925
+ 15919 15926
+ 5 15664
+ 51 15928
+ 15922 15929
= 15930 1
+ 15653 15926
+ 51 15932
+ 15657 15929
+ 51 15934
= 15935 221
= 15934 1
+ 15449 15926
+ 1 15938
+ 344 15929
+ 5 15940
= 15941 8
= 15940 1
+ 15449 15925
+ 51 15944
+ 344 15928
+ 51 15946
= 15947 221
= 15946 1
spec 15686 15662 15687
subst 15949 15680 15462 15691 15950
refl 15945
law 15952
subst 15948 15944 15462 15951 15953
spec 15522 15925 15529
subst 15943 15945 15490 15954 15955
refl 15939
law 15957
subst 15942 15938 15490 15956 15958
spec 15693 15926 15694
subst 15937 15939 15491 15959 15960
subst 15937 15491 15464 15492 15961
refl 15933
law 15963
subst 15936 15932 15464 15962 15964
+ 15922 1
+ 51 15692
= 15966 15967
spec 2451 15653 2452
spec 15968 15926 15969
subst 15931 15933 15465 15965 15970
* 51 15919
* 221 15919
+ 15972 15973
* 51 15922
* 1792 15922
+ 15975 15976
= 15977 1
+ 15919 15973
+ 15922 15976
= 15980 15966
= 15976 1
+ 1 15458
+ 15919 15983
+ 5 15475
+ 15922 15985
= 15986 1
+ 15653 15983
+ 51 15988
+ 15657 15985
+ 51 15990
= 15991 221
= 15990 1
+ 15449 15983
+ 1 15994
+ 344 15985
+ 5 15996
= 15997 8
spec 15686 15458 15687
refl 15995
law 16000
subst 15998 15994 15662 15999 16001
spec 15693 15983 15694
subst 15993 15995 15925 16002 16003
refl 15989
law 16005
subst 15992 15988 15925 16004 16006
spec 15968 15983 15969
subst 15987 15989 15926 16007 16008
* 1 15919
+ 15972 16010
* 5 15922
+ 15975 16012
= 16013 1
+ 15919 16010
+ 15922 16012
= 16016 15966
= 16012 1
+ 52 15735
+ 12247 15737
= 16020 1
+ 1 15735
+ 5 15737
= 16023 8
refl 16022
law 16025
subst 16024 15735 15458 15744 16026
+ 1 15737
= 16020 16028
refl 16019
law 16030
subst 16029 52 1 12306 16031
subst 16021 16022 15983 16027 16032
spec 12313 15653 12314
subst 16018 16019 15983 16033 16034
refl 16015
law 16036
subst 16017 16010 15983 16035 16037
+ 1 16012
= 16013 16039
= 15975 1
+ 2465 15776
+ 2465 15778
= 16043 1
+ 51 15776
+ 51 15778
= 16046 221
refl 16045
law 16048
subst 16047 15776 15653 15805 16049
= 16043 15809
refl 16042
law 16052
subst 16051 2465 51 2476 16053
subst 16044 16045 15919 16050 16054
spec 2483 15653 2489
subst 16041 16042 15919 16055 16056
refl 16011
law 16058
subst 16040 15972 15919 16057 16059
subst 16014 16015 15984 16038 16060
spec 1795 15919 15832
subst 15982 16011 15984 16061 16062
subst 15982 15984 15926 16009 16063
refl 15979
law 16065
subst 15981 15973 15926 16064 16066
+ 1 15976
= 15977 16068
refl 15974
law 16070
subst 16069 15972 15919 16057 16071
subst 15978 15979 15927 16067 16072
* 15921 1
+ 55 1793
= 16074 16075
spec 1796 221 1797
spec 16076 15919 16077
subst 15924 15974 15927 16073 16078
subst 15924 15927 15465 15971 16079
* 198 1
s 16081
* 15918 16082
* 15921 15455
= 16084 16074
= 15455 1
+ 15653 51
+ 15657 51
= 16088 1
+ 51 15449
+ 1 16090
spec 1748 15449 1750
+ 15449 51
+ 1 16093
+ 344 51
+ 5 16095
= 16096 8
= 15520 15856
spec 15 15449 1673
spec 16098 51 16099
refl 16094
law 16101
subst 16097 16093 16090 16100 16102
spec 15693 51 15694
subst 16089 16094 16091 16103 16104
subst 16089 16091 15919 16092 16105
s 15653
= 1 16088
+ 15653 0
s 16109
+ 15657 0
s 16111
= 16112 198
add0 15653
law 16114
refl 16110
law 16116
subst 16113 16109 15653 16115 16117
addS 15653 0
law 16119
subst 16089 16110 16107 16118 16120
refl 16087
law 16122
subst 16108 16087 16107 16121 16123
= 15455 198
= 15454 1
* 221 1
* 1792 5
= 16128 1
+ 55 15449
+ 1261 344
= 16131 15856
refl 16130
law 16133
subst 16132 55 1 1781 16134
spec 1795 1 15832
subst 16129 16130 15653 16135 16136
= 15454 64
refl 16081
law 16139
subst 16138 198 221 14711 16140
subst 16126 16127 15653 16137 16141
refl 16082
law 16143
subst 16125 16081 15653 16142 16144
subst 16086 16107 16087 16124 16145
subst 16086 16087 15919 16106 16146
refl 16083
law 16148
subst 16085 16082 15919 16147 16149
* 1 15455
= 15456 16151
s 198
= 15453 1
+ 221 51
+ 1792 51
= 16156 1
+ 51 1752
+ 51 1754
= 16159 221
refl 16158
law 16161
subst 16160 1752 221 1758 16162
spec 2450 51 14692
subst 16157 16158 15918 16163 16164
s 221
= 1 16156
+ 221 0
s 16168
+ 1792 0
s 16170
= 16171 198
add0 221
law 16173
refl 16169
law 16175
subst 16172 16168 221 16174 16176
addS 221 0
law 16178
subst 16157 16169 16166 16177 16179
refl 16155
law 16181
subst 16167 16155 16166 16180 16182
= 15453 198
refl 16153
law 16185
subst 16184 198 221 14711 16186
subst 16154 16166 16155 16183 16187
subst 16154 16155 15918 16165 16188
* 16153 16082
refl 16190
law 16191
subst 16152 16153 15918 16189 16192
subst 15457 16083 15920 16150 16193
subst 15457 15920 15465 16080 16194
subst 15457 15465 15468 15917 16195
subst 15452 198 5 8905 16196
mp 15445 15446 16197
intro 16198
mp 15442 1673 16199
intro 16200
gen 16201
mp 201 8898 16202
intro 16203
dne 16204
intro 16205
gen 16206
mp 352 15436 16207
intro 16208
spec 203 1 1673
mp 197 16210 8174
intro 16211
gen 16212
mp 343 16209 16213
intro 16214
imp 321 89
all 16216
= 10881 17
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 621 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
* 198 5
spec 305 16228 1673
spec 16227 17 16229
imp 629 89
all 16231
imp 16232 89
spec 16231 1 1673
imp 10888 629
* 386 1
+ 16236 5
= 16237 517
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 9795 16242
imp 16243 89
imp 16244 10181
all 16245
= 314 524
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
imp 312 16251
imp 16252 89
= 524 323
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 312 16258
imp 16259 89
imp 16253 16260
all 16261
all 16262
spec 334 117 1673
spec 16263 17 16264
spec 16246 5 16265
spec 16235 1 16266
mp 321 16267 1673
mp 330 16234 16268
intro 16269
mp 16233 1673 16270
intro 16271
gen 16272
mp 16217 16230 16273
intro 16274
dne 16275
gen 16276
gen 16277
gen 16278
mp 341 16215 16279
intro 16280
mp 320 1673 11027
intro 16282
dne 16283
mp 312 1673 16284
mp 318 1673 1673
intro 16286
intro 16287
mp 320 1673 16288
intro 16289
dne 16290
spec 469 1 1673
= 1 11040
subst 16293 314 132 1673 11048
subst 6119 314 323 11049 16294
mp 324 16292 16295
intro 16296
mp 471 1673 16297
intro 16298
gen 16299
mp 317 16291 16300
intro 16301
dne 16302
mp 327 16285 16303
intro 16304
intro 16305
gen 16306
gen 16307
gen 16308
gen 16309
mp 335 16281 16310
intro 16311
= 294 173
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 292 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 304 16322
all 16323
= 8910 0
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 8909 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
ind 304
+ 58 0
= 16336 0
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 225 16341
imp 16342 89
spec 16332 0 1673
mp 225 1673 14660
* 198 0
+ 16346 0
= 16347 0
spec 16338 0 1673
* 6 0
+ 16350 0
= 16351 1
mul0 198
law 16353
add0 16346
law 16355
subst 16352 16346 0 16354 16356
mp 16348 16349 16357
intro 16358
mp 16340 16345 16359
intro 16360
mp 16343 16344 16361
intro 16362
mp 16334 16335 16363
+ 576 5
= 16365 288
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 8925 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
mp 298 1673 1673
intro 16376
intro 16377
mp 300 1673 16378
intro 16379
dne 16380
+ 11080 5
= 16382 566
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 8940 16387
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
= 6 288
imp 16393 89
+ 1283 1
= 16395 566
imp 16396 89
all 16397
imp 16398 89
+ 576 173
= 16400 288
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
imp 16399 16405
imp 16406 89
spec 16390 6 1673
imp 2507 89
+ 4773 1
= 16410 5
imp 16411 89
all 16412
imp 16413 89
imp 16409 16414
imp 2647 16415
spec 215 6 1673
spec 16416 288 16417
mp 10153 16418 1673
mp 16394 16419 1673
mp 16399 1673 16420
+ 293 6
= 16422 173
spec 16402 1 1673
+ 573 173
= 16425 1
s 294
s 11070
= 16428 198
refl 16427
law 16430
subst 16429 294 17 1673 16431
addS 293 5
law 16433
subst 16426 16427 173 16432 16434
mp 16423 16424 16435
intro 16436
mp 16404 16421 16437
intro 16438
mp 16407 16408 16439
intro 16440
mp 16392 1673 16441
intro 16442
+ 576 0
= 16444 288
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 5607 16449
imp 16450 89
spec 16390 0 1673
spec 225 117 1673
mp 5607 1673 16453
* 288 198
+ 16455 0
= 16456 173
spec 16446 198 1673
+ 11491 0
= 16459 1
+ 293 288
= 11335 1
+ 64 1
+ 64 173
= 16463 16464
= 1 566
= 1 173
refl 6
law 16468
subst 16467 6 288 1673 16469
refl 288
law 16471
subst 16466 288 6 16470 16472
+ 58 6
refl 16474
law 16475
subst 16465 6 288 16473 16476
subst 16462 16422 173 16435 16477
mulS 288 1
law 16479
add0 16455
law 16481
subst 16460 16455 16461 16480 16482
subst 16460 16461 173 16478 16483
mp 16457 16458 16484
intro 16485
mp 16448 16454 16486
intro 16487
mp 16451 16452 16488
intro 16489
mp 16392 1673 16490
intro 16491
mp 16394 16443 16492
intro 16493
dne 16494
mp 16392 1673 16495
intro 16496
gen 16497
mp 297 16381 16498
intro 16499
dne 16500
intro 16501
mp 300 1673 11226
intro 16503
dne 16504
mp 292 16502 16505
mp 16375 1673 16506
intro 16507
gen 16508
mp 303 1673 16509
intro 16510
dne 16511
intro 16512
gen 16513
mp 16324 16364 16514
gen 16515
mp 306 16312 16516
intro 16517
= 8 288
imp 16519 89
all 16520
imp 16521 89
imp 16522 273
imp 234 16523
all 16524
imp 16525 277
imp 16526 89
imp 16527 89
imp 234 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 285 16533
all 16534
imp 770 273
imp 234 16536
all 16537
imp 16538 205
imp 16539 89
imp 16540 89
imp 234 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
ind 285
= 59 173
imp 16548 89
all 16549
imp 16550 89
imp 770 16551
imp 234 16552
all 16553
imp 107 89
imp 16554 16555
imp 16556 89
imp 16557 89
imp 225 16558
imp 16559 89
spec 16544 198 1673
= 221 0
imp 16562 89
all 16563
imp 16564 89
spec 186 0 1673
spec 5612 1 5613
spec 5611 0 16567
mp 234 16568 1673
mp 770 16569 1673
mp 16565 16566 16570
intro 16571
dne 16572
intro 16573
intro 16574
gen 16575
mp 16554 1673 16576
mp 107 16577 10863
intro 16578
mp 16557 16345 16579
intro 16580
mp 16560 16561 16581
intro 16582
mp 16546 16547 16583
= 8 566
imp 16585 89
all 16586
imp 16587 89
imp 16588 273
imp 234 16589
all 16590
imp 640 89
imp 16591 16592
imp 16593 89
imp 16594 89
imp 234 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
* 5 173
= 221 16601
imp 16602 89
all 16603
imp 16604 89
* 17 288
= 59 16606
imp 16607 89
all 16608
imp 16609 89
imp 16522 16610
imp 234 16611
all 16612
= 118 16601
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
imp 16613 16618
imp 16619 89
imp 16620 89
imp 16605 16621
imp 16622 89
spec 16598 15895 1673
spec 241 1 1673
spec 240 6 16625
mp 234 16626 1673
spec 225 5 1673
mp 8194 16627 16628
mp 16605 1673 16629
imp 16467 89
= 70 153
imp 16632 89
all 16633
imp 16634 89
imp 1200 16635
spec 254 1 1673
spec 253 5 16637
spec 16636 173 16638
imp 368 421
imp 234 16640
spec 16641 1 1673
mp 234 16642 1673
spec 256 17 9548
spec 214 173 11585
mp 16522 16645 1673
mp 16631 16646 1673
mp 292 16644 16647
mp 269 16643 16648
mp 273 16639 16649
mp 16610 1673 16650
intro 16651
= 64 16601
spec 16608 5 1673
= 2065 16606
subst 724 1 173 1673 1921
* 1 288
= 293 16657
spec 66 173 1673
spec 16658 5 16659
subst 16655 173 1 16656 16660
mp 16653 16654 16661
intro 16662
mp 16610 1673 16663
intro 16664
mp 16631 16652 16665
intro 16666
dne 16667
intro 16668
intro 16669
gen 16670
mp 16613 1673 16671
= 8 16601
imp 16673 89
all 16674
imp 16675 89
spec 8020 1 8021
spec 7399 15895 16677
mp 126 16678 1673
spec 264 1 1673
spec 263 6 16680
mp 8194 16681 16628
mp 16676 16679 16682
mp 16617 16672 16683
intro 16684
mp 16620 16630 16685
intro 16686
mp 16623 16624 16687
intro 16688
intro 16689
mp 126 1673 1673
intro 16691
intro 16692
mp 278 1673 16693
intro 16694
dne 16695
mp 126 16690 16696
intro 16697
mp 276 1673 1673
intro 16699
intro 16700
mp 278 1673 16701
intro 16702
dne 16703
mp 276 16698 16704
intro 16705
mp 279 1673 1673
intro 16707
intro 16708
mp 281 1673 16709
intro 16710
dne 16711
mp 279 16706 16712
intro 16713
mp 281 1673 10114
intro 16715
dne 16716
mp 234 16714 16717
intro 16718
mp 282 16719 1673
mp 16600 1673 16720
intro 16721
gen 16722
mp 284 1673 16723
intro 16724
dne 16725
intro 16726
gen 16727
mp 16535 16584 16728
gen 16729
mp 287 16518 16730
intro 16731
+ 12250 1
= 16733 69
imp 16734 89
all 16735
imp 16736 89
= 25 12250
imp 16738 89
all 16739
imp 16740 89
= 118 13032
imp 16742 89
all 16743
imp 16744 89
+ 13032 1
= 16746 5
imp 16747 89
all 16748
imp 16749 89
imp 16750 126
imp 16745 16751
spec 7400 12247 7401
spec 16752 59 16753
= 5 12247
spec 11588 12247 11589
= 1 12250
refl 12247
law 16758
subst 16757 12247 5 12270 16759
mp 16755 16756 16760
mp 16741 16754 16761
= 16746 153
imp 16763 89
all 16764
imp 16765 89
imp 234 16766
imp 7456 16767
= 152 807
imp 16769 89
all 16770
imp 16771 89
imp 113 16772
imp 7460 16773
all 16774
= 8305 153
imp 16776 89
all 16777
imp 16778 89
imp 113 16779
imp 8599 16780
all 16781
all 16782
spec 162 5 1673
spec 16783 5 16784
spec 16775 51 16785
spec 16768 1 16786
mp 10145 16787 10147
mp 234 16788 1673
mp 16737 16762 16789
intro 16790
gen 16791
gen 16792
mp 265 16732 16793
intro 16794
+ 2511 1
= 16796 1754
imp 16797 89
all 16798
imp 16799 89
= 7860 18
imp 16801 89
all 16802
imp 16803 89
imp 16804 7397
all 16805
spec 171 5 1673
spec 16806 1 16807
spec 169 51 16808
= 174 1754
imp 16810 89
all 16811
imp 16812 89
= 16796 173
imp 16814 89
all 16815
imp 16816 89
+ 13183 1
= 16818 288
imp 16819 89
all 16820
imp 16821 89
= 16818 5
imp 16823 89
all 16824
imp 16825 89
imp 2647 16826
imp 16822 16827
+ 12413 1
= 16829 17
imp 16830 89
all 16831
imp 16832 89
= 16829 5
imp 16834 89
all 16835
imp 16836 89
imp 113 16837
imp 16833 16838
all 16839
spec 130 1754 1673
spec 16840 6 16841
spec 16828 1752 16842
= 1754 6
imp 2513 16826
spec 115 1754 1673
spec 16845 6 16846
subst 16467 6 1792 2530 16469
subst 2513 1792 6 16848 2510
mp 16844 16847 16849
mp 16817 16843 16850
= 7 1754
imp 16852 89
all 16853
imp 16854 89
imp 191 2647
imp 8615 16856
spec 4842 198 4843
spec 16857 1752 16858
mp 178 16859 1673
= 198 1752
imp 14695 191
spec 115 198 1673
spec 16862 1752 16863
subst 14696 1752 221 1758 14709
subst 14695 221 1752 16865 14711
mp 16861 16864 16866
mp 16855 16860 16867
mp 16813 16851 16868
mp 16800 16809 16869
intro 16870
gen 16871
gen 16872
mp 258 16795 16873
intro 16874
= 809 353
imp 16876 89
all 16877
imp 16878 89
* 117 64
= 16880 69
spec 16877 64 1673
* 132 3402
= 16883 1
* 243 5
* 807 17
= 16886 2065
refl 16885
law 16888
subst 16887 243 17 1673 16889
= 1 16886
spec 13532 1 13533
spec 4188 5 16892
subst 16891 16885 16880 16893 16889
subst 16884 16885 69 16890 16894
mp 16881 16882 16895
intro 16896
mp 16879 1673 16897
intro 16898
gen 16899
mp 246 1673 16900
intro 16901
dne 16902
intro 16903
gen 16904
gen 16905
gen 16906
mp 255 16875 16907
intro 16908
+ 2465 1
= 16910 69
imp 16911 89
all 16912
imp 16913 89
= 221 2465
imp 16915 89
all 16916
imp 16917 89
= 16910 5
imp 16919 89
all 16920
imp 16921 89
imp 16922 234
imp 16918 16923
spec 5612 2465 5613
spec 16924 59 16925
= 51 2465
= 51 1
imp 16928 234
spec 115 51 1673
spec 16929 2465 16930
= 1 2465
refl 2465
law 16933
subst 16932 2465 51 2476 16934
mp 16927 16931 16935
mp 16918 16926 16936
= 16910 153
imp 16938 89
all 16939
imp 16940 89
imp 234 16941
imp 498 16942
= 11786 807
imp 16944 89
all 16945
imp 16946 89
imp 113 16947
imp 364 16948
all 16949
spec 11801 5 11802
spec 16950 51 16951
spec 16943 1 16952
mp 230 16953 1673
mp 234 16954 1673
mp 16914 16937 16955
intro 16956
intro 16957
gen 16958
gen 16959
mp 242 16909 16960
intro 16961
gen 8200
mp 226 16962 16963
intro 16964
spec 4842 1 4843
spec 7307 5 16966
spec 10596 1 10597
mp 113 16968 1673
mp 192 16969 1673
mp 191 16967 16970
mp 209 16971 1673
mp 7332 7333 16972
intro 16973
dne 16974
intro 16975
intro 16976
gen 16977
gen 16978
mp 220 16965 16979
intro 16980
mp 197 16210 1673
= 567 117
imp 16983 89
all 16984
imp 16985 89
spec 16984 1 1673
+ 566 5
= 16988 1
= 1 138
refl 140
law 16991
subst 16990 140 17 1673 16992
subst 911 17 140 16993 8211
= 16988 133
+ 51 6890
+ 117 198
+ 132 6
= 1 16998
= 16998 1
+ 117 221
+ 132 1792
= 17002 1
+ 51 118
+ 51 7465
= 17005 221
spec 4210 1 4211
refl 17004
law 17008
subst 17006 118 6890 17007 17009
+ 132 221
+ 51 133
= 17011 17012
spec 12634 51 12635
spec 17013 1 17014
subst 17003 17004 16996 17010 17015
= 16998 133
refl 16997
law 17018
subst 17017 198 221 14711 17019
subst 17000 17001 16996 17016 17020
subst 16999 16997 16996 17021 17019
+ 12987 1
+ 12389 5
= 17024 1
+ 12389 1
= 17026 17012
spec 2451 117 2452
spec 17027 1 17028
subst 17025 17004 16996 17010 17029
= 16988 13
refl 670
law 17032
subst 17031 288 12987 13198 17033
subst 16989 17023 16996 17030 17034
subst 16989 16996 16997 17022 17035
subst 16995 198 5 8905 17036
subst 16989 140 17 16994 17037
mp 5485 16987 17038
intro 17039
mp 16986 1673 17040
intro 17041
gen 17042
mp 201 16982 17043
intro 17044
dne 17045
mp 5488 1673 17046
intro 17047
= 117 118
subst 17049 0 1 2041 7594
subst 1916 25 5 1673 17050
mp 37 1673 17051
intro 17052
dne 17053
mp 5488 1673 17054
intro 17055
mp 197 17048 17056
intro 17057
dne 17058
mp 5488 1673 17059
intro 17060
gen 17061
mp 112 1673 17062
intro 17063
dne 17064
intro 17065
intro 17066
gen 17067
gen 17068
mp 216 16981 17069
intro 17070
imp 191 89
= 8 173
imp 17073 89
all 17074
imp 17075 89
imp 17072 17076
all 17077
imp 211 17078
all 17079
imp 102 89
imp 17081 770
all 17082
ind 211
mp 102 1673 8032
intro 17085
dne 17086
intro 17087
gen 17088
mp 17083 17084 17089
= 25 288
imp 17091 89
all 17092
imp 17093 89
spec 180 1 1673
spec 179 17 17095
imp 16592 368
spec 17097 1 1673
imp 640 8579
spec 180 17 1673
spec 17099 1 17100
mp 126 17101 1673
subst 4839 198 5 8905 17102
mp 5488 1673 17103
intro 17104
mp 277 17098 17105
mp 269 17096 17106
subst 16588 198 5 8905 17107
mp 17094 1673 17108
intro 17109
gen 17110
mp 201 16982 17111
intro 17112
dne 17113
mp 17076 1673 17114
intro 17115
spec 102 6 1673
subst 16522 0 1 2041 17117
mp 17076 1673 17118
intro 17119
mp 197 17116 17120
intro 17121
dne 17122
intro 17123
gen 17124
intro 17125
gen 17126
mp 17080 17090 17127
mp 212 17071 17128
intro 17129
= 198 0
imp 17131 89
= 6 198
imp 17133 89
all 17134
imp 17135 89
imp 17132 17136
imp 203 17137
all 17138
= 0 198
imp 17140 89
all 17141
imp 17142 89
imp 2874 17143
ind 203
mp 2873 1673 2917
intro 17146
dne 17147
intro 17148
mp 17144 17145 17149
= 198 198
spec 17134 1 1673
refl 198
law 17153
mp 17151 17152 17154
intro 17155
intro 17156
intro 17157
gen 17158
mp 17139 17150 17159
mp 204 17130 17160
intro 17161
mp 191 16967 1673
spec 115 1 1673
spec 114 5 17164
mp 724 17165 6661
mp 209 17163 17166
mp 7332 7333 17167
intro 17168
intro 17169
gen 17170
gen 17171
mp 195 17162 17172
intro 17173
nz 1
law 17175
+ 5 198
= 17177 2514
+ 1 6
= 17179 2074
imp 17180 2859
+ 1 173
= 17182 13
= 173 5
imp 17183 17184
all 17185
spec 46 198 1673
spec 17186 0 17187
spec 17181 5 17188
+ 17 6
= 17190 1
subst 14675 5 2514 7680 1673
+ 17 1792
= 17193 1
spec 2436 1 2442
subst 17194 1747 14672 14682 17195
= 17190 25
refl 17177
law 17198
subst 17197 198 221 14711 17199
subst 17191 1746 14672 17196 17200
subst 17191 14672 7 14690 17201
subst 17191 7 2514 17192 17202
mp 17178 17189 17203
mp 17131 17176 17204
mp 89 1673 17205
intro 17206
gen 17207
mp 184 1673 17208
intro 17209
dne 17210
intro 17211
gen 17212
mp 187 17174 17213
intro 17214
spec 8613 1 1673
+ 288 5
= 17217 198
subst 938 5 25 7568 1855
= 17217 1
+ 51 42
s 25
s 140
= 1 17223
= 17223 1
+ 42 51
+ 1040 51
= 17227 1
+ 1 2423
spec 1748 17 1750
+ 1 2511
+ 5 13183
= 17232 8
refl 17231
law 17234
subst 17233 2511 2423 15074 17235
= 7334 2438
spec 22 17 1765
spec 17237 51 17238
subst 17228 17231 17229 17236 17239
subst 17228 17229 17221 17230 17240
s 42
= 1 17227
+ 42 0
s 17244
+ 1040 0
s 17246
= 17247 198
add0 42
law 17249
refl 17245
law 17251
subst 17248 17244 42 17250 17252
addS 42 0
law 17254
subst 17228 17245 17242 17253 17255
refl 17226
law 17257
subst 17243 17226 17242 17256 17258
= 17223 198
refl 17222
law 17261
subst 17260 25 42 6893 17262
subst 17225 17242 17226 17259 17263
subst 17225 17226 17221 17241 17264
subst 17224 17222 17221 17265 17262
+ 12987 5
= 17267 1
+ 51 140
= 17269 221
refl 2435
law 17271
subst 17270 25 42 6893 17272
= 17023 17004
spec 2451 17 2452
spec 17274 1 17275
subst 17268 2435 17221 17273 17276
= 17217 13
refl 174
law 17279
subst 17278 173 2423 15087 17280
subst 17220 2447 17221 17277 17281
subst 17220 17221 17222 17266 17282
subst 17218 25 5 17219 17283
mp 175 17216 17284
intro 17285
mp 8615 1673 17286
intro 17287
gen 17288
mp 112 1673 17289
intro 17290
dne 17291
intro 17292
gen 17293
gen 17294
mp 181 17215 17295
intro 17296
spec 135 1 1673
+ 118 5
= 17299 18
= 7860 118
= 7465 117
imp 17301 17302
= 7477 8
= 7476 5
imp 17304 17305
all 17306
spec 40 118 1673
spec 17307 17 17308
spec 17303 5 17309
+ 7465 17
= 17311 1
+ 1 1040
+ 138 5
= 1 17314
= 17314 1
+ 978 5
= 17317 1
+ 5 6890
spec 32 117 12499
+ 17 7465
= 17321 25
refl 2438
law 17323
subst 17322 118 6890 17007 17324
+ 17 133
= 7343 17326
spec 2561 117 2562
spec 17327 1 17328
subst 17318 2438 17319 17325 17329
subst 17318 17319 17313 17320 17330
= 17314 13
refl 164
law 17333
subst 17332 140 1040 7179 17334
subst 17316 7334 17313 17331 17335
subst 17315 164 17313 17336 17334
+ 6890 5
+ 7230 17
= 17339 1
+ 1 140
+ 5 138
= 17342 8
refl 17341
law 17344
subst 17343 140 1040 7179 17345
+ 7230 1
= 17347 7845
spec 22 117 1765
spec 17348 5 17349
subst 17340 17341 17313 17346 17350
= 17311 42
refl 17299
law 17353
subst 17352 118 6890 17007 17354
subst 17312 17338 17313 17351 17355
subst 17312 17313 164 17337 17356
subst 17312 164 18 1673 17357
mp 17300 17310 17358
mp 119 17298 17359
intro 17360
mp 137 1673 17361
intro 17362
gen 17363
mp 167 1673 17364
intro 17365
dne 17366
intro 17367
gen 17368
gen 17369
gen 17370
mp 172 17297 17371
intro 17372
+ 1483 1
= 17374 151
imp 17375 89
all 17376
imp 17377 89
+ 3828 1
= 17379 1483
imp 17380 89
all 17381
imp 17382 89
+ 3290 809
+ 1483 17384
= 17385 151
spec 17381 17384 1673
+ 1458 64
+ 3828 17388
= 17389 1432
= 1 7489
refl 480
law 17392
subst 17391 480 132 1673 17393
subst 2007 132 480 17394 8736
* 7489 5
+ 1458 17396
+ 3828 17397
* 7489 1
= 17398 17399
= 1 7465
refl 118
law 17402
subst 17401 118 17 1673 17403
subst 911 17 118 17404 8211
= 17398 1
+ 3290 4049
+ 3051 17407
+ 64 17408
* 480 118
* 7489 7465
= 1 17411
= 17411 1
* 7237 6890
+ 17 517
* 17415 7230
= 17416 1
+ 64 3290
+ 3051 4049
+ 17418 17419
+ 3402 1458
+ 1280 4060
+ 17421 17422
= 17423 1
+ 3290 17419
+ 64 17425
+ 1458 17422
+ 3402 17427
= 17428 3434
+ 1458 4199
+ 1280 14152
= 17430 17431
spec 15130 3051 15131
spec 17432 4049 17433
refl 17426
law 17435
subst 17429 17425 17408 17434 17436
+ 17421 1
+ 3402 14152
= 17438 17439
spec 12978 3290 12979
spec 17440 17419 17441
subst 17424 17426 17409 17437 17442
* 5 6890
* 369 6890
+ 17444 17445
* 17 7230
* 517 7230
+ 17447 17448
= 17449 1
+ 17418 17445
+ 17421 17448
= 17452 17438
= 17448 1
+ 982 1483
+ 1141 3828
= 17456 1
+ 3051 1483
+ 1280 3828
= 17459 4199
spec 4114 117 4115
refl 17458
law 17462
subst 17460 1483 4049 17461 17463
+ 1 3828
= 17456 17465
refl 17455
law 17467
subst 17466 982 3051 4130 17468
subst 17457 17458 17419 17464 17469
* 517 8
+ 1141 1143
= 17471 17472
spec 9457 1 9458
spec 17473 117 17474
subst 17454 17455 17419 17470 17475
refl 17451
law 17477
subst 17453 17445 17419 17476 17478
+ 1 17448
= 17449 17480
= 17447 1
+ 59 3290
+ 69 1458
= 17484 14954
refl 17483
law 17486
subst 17485 59 64 14208 17487
spec 12261 1 12262
spec 72 117 17489
subst 17482 17483 17418 17488 17490
refl 17446
law 17492
subst 17481 17444 17418 17491 17493
subst 17450 17451 17420 17479 17494
* 17415 1
+ 70 1143
= 17496 17497
* 140 1
+ 243 59
= 17499 17500
all 17501
spec 80 5 1673
spec 17502 369 17503
spec 17498 6890 17504
subst 17417 17446 17420 17495 17505
subst 17417 17420 17409 17443 17506
* 7237 118
* 17415 7465
= 17509 17496
refl 17508
law 17511
subst 17510 118 6890 17007 17512
* 1 7465
= 17411 17514
spec 6962 5 6963
refl 17410
law 17517
subst 17515 480 7237 17516 17518
subst 17413 17508 17414 17513 17519
subst 17413 17414 17409 17507 17520
subst 17412 17410 17409 17521 17518
+ 3051 3290
+ 64 17523
+ 4049 17524
+ 1280 1458
+ 3402 17526
+ 4060 17527
= 17528 1
+ 4049 17523
+ 64 17530
+ 4060 17526
+ 3402 17532
= 17533 3434
= 17532 1
+ 4049 3290
+ 3051 17536
+ 4060 1458
+ 1280 17538
= 17539 4199
+ 4060 1
+ 1 4060
= 17541 17542
spec 15 4049 1673
spec 17543 3290 17544
refl 17537
law 17546
subst 17540 17536 17407 17545 17547
+ 4060 4199
+ 1280 17541
= 17549 17550
* 369 524
+ 17552 8
+ 17552 1
+ 5 17554
= 17553 17555
all 17556
spec 34 4049 1673
spec 17557 3051 17558
spec 17551 3290 17559
subst 17535 17537 17408 17548 17560
refl 17531
law 17562
subst 17534 17530 17408 17561 17563
+ 4060 3434
+ 3402 17541
= 17565 17566
spec 17557 64 17558
spec 17567 17523 17568
subst 17529 17531 17409 17564 17569
* 480 1
+ 3290 17571
+ 4049 17572
+ 4060 17397
= 17574 17541
= 17397 1
+ 64 3051
+ 3290 17577
+ 3402 1280
+ 1458 17579
= 17580 1
+ 3290 3051
+ 64 17582
+ 1458 1280
+ 3402 17584
= 17585 3434
spec 14955 3051 14956
refl 17583
law 17588
subst 17586 17582 17523 17587 17589
+ 1458 3434
= 17591 17439
spec 15130 64 15131
spec 17592 3051 17593
subst 17581 17583 17524 17590 17594
= 17397 14152
= 17396 1
* 7237 1
* 17415 5
= 17599 1
+ 59 982
+ 69 1141
= 17602 1
+ 64 982
+ 3402 1141
= 17605 3434
refl 17604
law 17607
subst 17606 982 3051 4130 17608
= 17602 9426
refl 17601
law 17611
subst 17610 59 64 14208 17612
subst 17603 17604 17577 17609 17613
spec 17498 1 17504
subst 17600 17601 17577 17614 17615
= 17396 64
refl 17571
law 17618
subst 17617 480 7237 17516 17619
subst 17597 17598 17577 17616 17620
refl 17572
law 17622
subst 17596 17571 17577 17621 17623
subst 17576 17578 17524 17595 17624
refl 17573
law 17626
subst 17575 17572 17524 17625 17627
+ 1 17397
= 17398 17629
+ 1483 17572
refl 17631
law 17632
subst 17630 1483 4049 17461 17633
subst 17406 17573 17525 17628 17634
subst 17406 17525 17409 17570 17635
subst 17406 17409 17410 17522 17636
subst 17400 118 17 17405 17637
subst 17390 480 132 17395 17638
mp 17386 17387 17639
intro 17640
mp 17383 1673 17641
intro 17642
gen 17643
mp 121 1673 17644
intro 17645
dne 17646
mp 17378 1673 17647
intro 17648
gen 17649
mp 136 1673 17650
intro 17651
dne 17652
intro 17653
intro 17654
gen 17655
gen 17656
gen 17657
gen 17658
mp 163 17373 17659
intro 17660
+ 369 117
+ 17662 1
= 17663 138
imp 17664 89
all 17665
imp 17666 89
+ 517 132
+ 17668 1
= 17669 17662
imp 17670 89
all 17671
imp 17672 89
+ 17662 8
= 17674 138
spec 17671 8 1673
+ 17668 18
= 17677 6890
= 17677 7490
= 17677 1
+ 5 7799
+ 1 17681
+ 480 118
+ 7489 7465
= 1 17684
= 17684 1
+ 7237 6890
+ 17415 7230
= 17688 1
+ 1 7799
+ 5 17690
spec 32 7799 12499
+ 369 6890
+ 5 17693
+ 517 7230
+ 17 17695
= 17696 25
= 17695 1
+ 1 17662
+ 5 17668
= 17700 8
spec 6962 117 6963
refl 17699
law 17703
subst 17701 17662 7799 17702 17704
+ 524 8
+ 5 4816
= 17706 17707
all 17708
spec 34 369 1673
spec 17709 1 17710
spec 6847 117 17711
subst 17698 17699 17690 17705 17712
refl 17694
law 17714
subst 17697 17693 17690 17713 17715
+ 17415 1
+ 17 6845
= 17717 17718
spec 2561 369 2562
spec 17719 6890 17720
subst 17689 17694 17691 17716 17721
subst 17689 17691 17682 17692 17722
+ 7237 118
+ 17415 7465
= 17725 17717
refl 17724
law 17727
subst 17726 118 6890 17007 17728
+ 1 7465
= 17684 17730
refl 17683
law 17732
subst 17731 480 7237 17516 17733
subst 17686 17724 17687 17729 17734
subst 17686 17687 17682 17723 17735
subst 17685 17683 17682 17736 17733
+ 7799 13
+ 7809 7305
= 17739 1
+ 1 7237
+ 117 17741
+ 5 17415
+ 132 17743
= 17744 1
+ 117 7237
+ 1 17746
+ 132 17415
+ 5 17748
= 17749 8
+ 132 25
= 17751 17326
spec 12634 5 12635
spec 17752 369 17753
refl 17747
law 17755
subst 17750 17746 17681 17754 17756
spec 7846 7237 12642
subst 17745 17747 17682 17757 17758
+ 369 13
+ 117 17760
+ 517 7305
+ 132 17762
= 17763 133
= 17762 1
+ 1 480
+ 5 7489
= 17767 8
refl 17766
law 17769
subst 17768 480 7237 17516 17770
spec 6847 5 17711
subst 17765 17766 17741 17771 17772
refl 17761
law 17774
subst 17764 17760 17741 17773 17775
+ 7809 1
+ 132 6845
= 17777 17778
= 9208 12631
all 17780
spec 23 117 1673
spec 17781 369 17782
spec 17779 13 17783
subst 17740 17761 17742 17776 17784
subst 17740 17742 17682 17759 17785
+ 7799 8
+ 7809 18
= 17788 17777
refl 17787
law 17790
subst 17789 8 13 9163 17791
+ 1 18
= 17677 17793
refl 17674
law 17795
subst 17794 17662 7799 17702 17796
subst 17680 17787 17738 17792 17797
subst 17680 17738 17682 17786 17798
subst 17680 17682 17683 17737 17799
subst 17679 118 17 17405 17800
subst 17678 480 132 17395 17801
mp 17675 17676 17802
intro 17803
mp 17673 1673 17804
intro 17805
gen 17806
mp 121 1673 17807
intro 17808
dne 17809
mp 17667 1673 17810
intro 17811
gen 17812
mp 136 1673 17813
intro 17814
dne 17815
intro 17816
intro 17817
gen 17818
gen 17819
gen 17820
gen 17821
mp 150 17661 17822
intro 17823
= 7844 17
spec 8597 8 1673
+ 369 18
= 17827 1
= 17827 13
= 1 7476
subst 17830 7465 117 1673 9746
refl 117
law 17832
subst 1979 117 7465 17831 17833
+ 1 7230
+ 7476 5
= 1 17836
= 17836 1
+ 7355 5
= 17839 1
+ 5 4209
spec 32 132 12499
+ 17 480
= 17843 25
spec 4283 1 4284
refl 7845
law 17846
subst 17844 133 4209 17845 17847
+ 17 4281
= 7356 17849
spec 2561 132 2562
spec 17850 1 17851
subst 17840 7845 17841 17848 17852
subst 17840 17841 17835 17842 17853
= 17836 13
spec 4283 5 4284
refl 7860
law 17857
subst 17855 7465 7230 17856 17858
subst 17838 17347 17835 17854 17859
subst 17837 7860 17835 17860 17858
+ 132 13
+ 369 7305
= 17863 1
+ 5 7476
= 17865 8
refl 17730
law 17867
subst 17866 7465 7230 17856 17868
spec 6848 1 6849
spec 12633 5 17870
subst 17864 17730 17835 17869 17871
= 17827 4281
refl 7844
law 17874
subst 17873 8 13 9163 17875
subst 17828 17862 17835 17872 17876
subst 17828 17835 7860 17861 17877
subst 17829 7465 117 17834 17878
subst 17828 118 17 17405 17879
mp 17825 17826 17880
intro 17881
mp 8599 1673 17882
intro 17883
gen 17884
mp 121 1673 17885
intro 17886
dne 17887
mp 7397 1673 17888
intro 17889
gen 17890
mp 121 1673 17891
intro 17892
dne 17893
intro 17894
intro 17895
gen 17896
gen 17897
gen 17898
mp 131 17824 17899
intro 17900
= 2514 1
spec 111 0 1673
= 2516 1
subst 17904 5 1 1673 2520
mp 17902 17903 17905
intro 17906
intro 17907
gen 17908
gen 17909
mp 116 17901 17910
intro 17911
= 1752 198
spec 105 51 1673
= 1 6
subst 17915 198 221 14711 17154
subst 14697 221 198 17916 1758
mp 17913 17914 17917
intro 17918
gen 17919
mp 108 17912 17920
intro 17921
spec 100 1 1673
mp 3 17923 8412
intro 17924
gen 17925
mp 103 17922 17926
intro 17927
= 2074 1
spec 95 0 1673
mp 17929 17930 14701
intro 17931
gen 17932
mp 98 17928 17933
intro 17934
* 1 0
= 17936 0
spec 90 0 1673
mul0 1
law 17939
mp 17937 17938 17940
intro 17941
gen 17942
mp 93 17935 17943
intro 17944
* 69 198
* 5 198
* 17 17947
= 17946 17948
imp 84 17949
all 17950
* 59 0
* 5 17936
= 17952 17953
ind 84
* 69 0
= 17956 1
= 6037 70
= 1 6033
refl 17936
law 17960
subst 17959 17936 0 17940 17961
refl 6033
law 17963
subst 17958 0 17936 17962 17964
= 1 6037
subst 17966 6033 0 6045 17964
subst 3135 6033 17953 17965 17967
mul0 59
law 17969
subst 17957 0 17953 17968 17970
mp 17954 17955 17971
* 353 6
= 17973 1
+ 82 69
* 353 5
+ 17976 353
= 17977 1
+ 83 69
+ 15378 353
= 17980 1
+ 59 5
* 17 17982
+ 69 17
* 117 17984
= 17985 243
* 17 6
= 1 17987
mulS 5 1
law 17989
refl 17947
law 17991
subst 17988 17947 17982 17990 17992
refl 17983
law 17994
subst 17986 17982 17947 17993 17995
= 1 17985
* 117 831
+ 15378 243
= 17998 17999
spec 3330 59 3331
spec 18000 5 18001
subst 17997 17983 17979 18002 17995
subst 17981 17983 17948 17996 18003
= 17977 14485
refl 17975
law 18006
subst 18005 82 83 1673 18007
subst 17978 17979 17948 18004 18008
mulS 69 1
law 18010
subst 17974 17975 17948 18009 18011
intro 18012
gen 18013
mp 17951 17972 18014
gen 18015
gen 18016
mp 87 17945 18017
intro 18018
* 1013 5
= 18020 1
* 1 18
* 5 1013
= 18023 1
+ 2065 64
+ 3290 3402
= 18026 1
+ 70 64
+ 153 3402
= 18029 7995
spec 66 1 1673
spec 65 5 18031
refl 18028
law 18033
subst 18030 64 59 18032 18034
+ 1 3402
= 18026 18036
spec 65 17 18031
refl 18025
law 18039
subst 18037 2065 70 18038 18040
subst 18027 18028 77 18035 18041
* 5 118
+ 3290 59
= 18043 18044
spec 73 17 12298
spec 18045 5 18046
subst 18024 18025 77 18042 18047
* 1013 1
* 1 1013
= 18049 18050
spec 66 18 1673
spec 18051 1 18052
subst 18021 18022 77 18048 18053
gen 18054
gen 18055
gen 18056
mp 81 18019 18057
intro 18058
* 17 17177
* 17 198
+ 69 18061
= 18060 18062
imp 72 18063
all 18064
* 5 2074
+ 59 6033
= 18066 18067
ind 72
* 17 2514
= 18070 1
= 69 1
+ 59 0
+ 69 0
= 18074 831
refl 18073
law 18076
subst 18075 0 6033 17967 18077
= 1 18074
add0 59
law 18080
subst 18079 18073 59 18081 18077
subst 18072 18073 18067 18078 18082
= 18070 70
refl 18066
law 18085
subst 18084 2074 1 14701 18086
subst 18071 59 18067 18083 18087
mp 18068 18069 18088
* 117 17190
= 18090 1
* 17 9
s 18
* 117 18093
= 18094 1
+ 68 17
* 117 18
+ 18097 117
= 18098 1
+ 71 17
+ 353 153
+ 18101 117
= 18102 1
+ 70 17
+ 69 18104
+ 153 117
+ 353 18106
= 18107 852
* 117 6
= 1 18109
mulS 17 1
law 18111
refl 18061
law 18113
subst 18110 18061 18104 18112 18114
refl 18105
law 18116
subst 18108 18104 18061 18115 18117
+ 18101 1
+ 353 7995
= 18119 18120
+ 8457 1
+ 883 8
= 18122 18123
all 18124
spec 23 69 1673
spec 18125 70 18126
spec 18121 17 18127
subst 18103 18105 18062 18118 18128
= 18098 6890
refl 18096
law 18131
subst 18130 68 71 1673 18132
subst 18099 18100 18062 18129 18133
mulS 17 8
law 18135
subst 18095 18096 18062 18134 18136
= 18090 243
addS 5 1
law 18139
refl 18060
law 18141
subst 18138 17177 9 18140 18142
subst 18091 18092 18062 18137 18143
intro 18144
gen 18145
mp 18065 18089 18146
gen 18147
gen 18148
mp 75 18059 18149
intro 18150
= 17947 16228
imp 65 18152
all 18153
= 17936 48
ind 65
= 6033 1
= 1 1092
refl 48
law 18159
subst 18158 48 0 6683 18160
subst 18157 0 48 18161 17940
mp 18155 18156 18162
= 17987 1
= 17984 1
+ 64 5
* 6 17
= 1 18167
spec 62 1 1673
spec 61 5 18169
refl 16228
law 18171
subst 18168 16228 18166 18170 18172
= 17984 42
refl 17982
law 18175
subst 18174 59 64 1673 18176
subst 18165 18166 16228 18173 18177
subst 18164 17982 16228 18178 17990
intro 18179
gen 18180
mp 18154 18163 18181
gen 18182
mp 67 18151 18183
intro 18184
* 6 198
+ 17947 198
= 18186 18187
imp 61 18188
all 18189
+ 17936 0
= 16346 18191
ind 61
= 16350 1
= 1 6034
add0 17936
law 18196
refl 18191
law 18198
subst 18195 18191 17936 18197 18199
subst 3135 17936 18191 18200 17962
subst 18194 0 18191 18201 16354
mp 18192 18193 18202
* 173 6
= 18204 1
+ 8628 173
= 18206 1
+ 60 6
+ 69 5
+ 18209 173
= 18210 1
+ 60 5
s 18212
+ 18209 17
s 18214
= 18215 1
+ 17982 1
s 18217
+ 17984 5
s 18219
= 18220 1
+ 17982 198
+ 17984 6
= 18223 17179
refl 18222
law 18225
subst 18224 17982 17947 17993 18226
= 1 18223
addS 17982 1
law 18229
subst 18228 18222 18218 18230 18226
subst 18221 18222 18187 18227 18231
= 18215 198
+ 18209 1
+ 831 5
= 18234 18235
+ 450 1
+ 852 5
= 18237 18238
all 18239
spec 29 59 1673
spec 18240 1 18241
spec 18236 5 18242
refl 18213
law 18244
subst 18233 18212 18217 18243 18245
subst 18216 18218 18187 18232 18246
addS 60 5
law 18248
subst 18211 18213 18187 18247 18249
= 18206 17182
subst 18251 58 60 1673 16476
subst 18207 18208 18187 18250 18252
mulS 6 1
law 18254
subst 18205 16474 18187 18253 18255
intro 18256
gen 18257
mp 18190 18203 18258
gen 18259
mp 63 18185 18260
intro 18261
* 51 198
= 18263 198
imp 56 18264
all 18265
* 51 0
= 18267 0
ind 56
mul0 51
law 18270
mp 18268 18269 18271
* 51 6
= 18273 1
+ 55 51
+ 1261 51
= 18276 1
+ 55 0
s 18278
+ 1261 0
s 18280
= 18281 1
s 55
= 1262 198
refl 18283
law 18285
subst 18284 55 1 1673 18286
= 18281 198
add0 55
law 18289
refl 18279
law 18291
subst 18288 18278 55 18290 18292
subst 18282 18283 198 18287 18293
addS 55 0
law 18295
subst 18277 18279 198 18294 18296
mulS 51 1
law 18298
subst 18274 18275 198 18297 18299
intro 18300
gen 18301
mp 18266 18272 18302
mp 57 18262 18303
intro 18304
= 12247 1
+ 17936 1
+ 6033 5
= 18308 1
= 18308 13
refl 18307
law 18311
subst 18310 17936 0 17940 18312
subst 18309 2 1 8412 18313
mulS 1 0
law 18315
subst 18306 18307 1 18314 18316
gen 18317
mp 54 18305 18318
intro 18319
* 0 198
= 18321 0
imp 49 18322
all 18323
* 0 0
= 18325 0
ind 49
mul0 0
law 18328
mp 18326 18327 18329
* 0 6
= 18331 1
+ 48 0
+ 1092 0
= 18334 1
add0 48
law 18336
subst 18335 48 0 1673 18337
mulS 0 1
law 18339
subst 18332 18333 0 18338 18340
intro 18341
gen 18342
mp 18324 18330 18343
mp 50 18320 18344
intro 18345
= 118 25
imp 18347 6072
= 133 8
imp 18349 6141
all 18350
spec 40 17 1673
spec 18351 5 18352
spec 18348 1 18353
= 1040 1
spec 14 5 1757
subst 18355 13 8 18356 1673
subst 7575 42 8 18357 6893
mp 36 18354 18358
intro 18359
gen 18360
gen 18361
gen 18362
mp 47 18346 18363
intro 18364
+ 17 198
= 18366 17177
imp 18367 37
imp 38 18368
all 18369
= 2514 2074
imp 18371 109
ind 38
subst 17904 2074 1 14701 1673
subst 899 2514 1 18374 7680
intro 18375
mp 18372 18373 18376
= 17222 9
inj 25 8
law 18379
+ 117 6
= 18381 1
subst 18382 17177 9 18140 1673
= 1 18381
addS 17 1
law 18385
refl 18366
law 18387
subst 18384 18366 17222 18386 18388
subst 17225 18366 9 18383 18389
mp 18378 18380 18390
mp 36 1673 18391
intro 18392
intro 18393
gen 18394
mp 18370 18377 18395
gen 18396
gen 18397
mp 41 18365 18398
intro 18399
+ 117 18
= 18401 1
+ 1013 5
= 18403 1
+ 7305 1
= 1030 12899
spec 2561 17 2562
spec 18406 1 18407
= 18403 13
refl 19
law 18410
subst 18409 18 7305 7315 18411
subst 18404 18405 31 18408 18412
= 1 18403
+ 1013 1
= 18415 12898
spec 7862 5 7863
spec 18416 1 18417
subst 18414 19 20 18418 18411
subst 18402 19 31 18413 18419
gen 18420
gen 18421
gen 18422
mp 35 18400 18423
intro 18424
+ 17 13
+ 140 17
= 1 18427
spec 7862 1 7863
spec 2560 5 18429
refl 26
law 18431
subst 18428 26 18426 18430 18432
= 18401 118
refl 20
law 18435
subst 18434 8 13 9163 18436
subst 18402 18426 26 18433 18437
subst 18404 20 26 18438 18418
gen 18439
gen 18440
gen 18441
mp 30 18425 18442
intro 18443
+ 18 198
+ 17 17177
= 18445 18446
imp 21 18447
all 18448
+ 8 0
+ 5 2074
= 18450 18451
ind 21
+ 18 0
= 18454 1
= 18 25
= 1 2514
refl 2074
law 18458
subst 18457 2074 1 14701 18459
subst 18456 1 2074 18460 7682
add0 8
law 18462
subst 18455 8 18451 18461 18463
mp 18452 18453 18464
+ 1013 6
= 18466 1
s 19
s 18403
= 18469 1
s 20
s 18401
= 18472 1
+ 17 9
+ 117 18093
= 18475 118
= 1 17190
subst 18477 17177 9 18140 17199
refl 18474
law 18479
subst 18476 9 17177 18478 18480
= 1 18475
addS 17 8
law 18483
subst 18482 18474 18471 18484 18480
subst 18473 18474 18446 18481 18485
= 18469 198
refl 18468
law 18488
subst 18487 19 20 1673 18489
subst 18470 18471 18446 18486 18490
addS 18 1
law 18492
subst 18467 18468 18446 18491 18493
intro 18494
gen 18495
mp 18449 18465 18496
gen 18497
gen 18498
mp 24 18444 18499
intro 18500
= 17177 14667
imp 14 18502
all 18503
= 2074 2
ind 14
= 1 9198
refl 2
law 18508
subst 18507 2 1 8412 18509
subst 17902 1 2 18510 14701
mp 18505 18506 18511
= 18093 1
s 13
= 1 14670
spec 11 1 1673
spec 10 5 18516
subst 18515 14667 18514 18517 14713
= 18093 198
refl 9
law 18520
subst 18519 8 13 1673 18521
subst 18513 18514 14667 18518 18522
subst 17191 9 14667 18523 18140
intro 18524
gen 18525
mp 18504 18512 18526
gen 18527
mp 16 18501 18528
intro 18529
+ 6 198
s 17177
= 18531 18532
imp 10 18533
all 18534
+ 198 0
= 18536 14698
ind 10
+ 6 0
= 18539 1
subst 17133 1 2074 18460 17154
add0 198
law 18542
subst 18540 198 14698 18541 18543
mp 18537 18538 18544
+ 173 6
= 18546 1
s 7
s 14673
= 18549 1
s 9
s 18093
= 18552 198
refl 18551
law 18554
subst 18553 9 17177 18478 18555
= 18549 198
refl 18548
law 18558
subst 18557 7 9 1673 18559
subst 18550 18551 18532 18556 18560
addS 6 1
law 18562
subst 18547 18548 18532 18561 18563
intro 18564
gen 18565
mp 18535 18545 18566
gen 18567
mp 12 18530 18568
intro 18569
+ 0 198
= 18571 198
imp 3 18572
all 18573
= 6040 0
ind 3
mp 18575 18576 6042
+ 0 6
= 18578 1
s 2
s 9198
= 18581 198
refl 18580
law 18583
subst 18582 2 1 1673 18584
addS 0 1
law 18586
subst 18579 18580 198 18585 18587
intro 18588
gen 18589
mp 18574 18577 18590
mp 4 18570 18591"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False) → ((((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → (((n1 = 0) → False) → False)) → False)) → ((((((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → (((n1 = 0) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False)) → ((((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)) → ((((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → ((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False) → False)) → False) → False) → ((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → False)) → False))) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((((((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → (((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False) → False)) → False) → False) → (((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → (((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∃ n3 : Nat, (n2 = (n3 + n3))) → ((∃ n3 : Nat, (n0 = (n3 + n3))) ∧ ((n1 = 0) → False))) ∧ (((∃ n3 : Nat, (n0 = (n3 + n3))) ∧ ((n1 = 0) → False)) → (∃ n3 : Nat, (n2 = (n3 + n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∃ n3 : Nat, (n2 = (n3 + n3))) → (∃ n3 : Nat, (n0 = (n3 + n3)))) ∧ ((∃ n3 : Nat, (n0 = (n3 + n3))) → (∃ n3 : Nat, (n2 = (n3 + n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))) ∧ ((∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, ((((∃ n1 : Nat, (n0 = (n1 + n1))) ∧ ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False)) → False) → ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (n0 = (n1 + n1))) → False)))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) ∧ ((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False)))))))))) :=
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
