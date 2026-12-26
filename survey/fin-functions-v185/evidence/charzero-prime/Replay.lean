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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
imp 25 7
s 12
+ 27 3
v n3
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
= 35 29
imp 36 7
all 37
imp 38 7
imp 39 14
imp 40 7
imp 41 7
imp 33 42
imp 43 7
imp 44 7
all 45
imp 46 7
imp 47 7
all 48
imp 49 7
imp 26 50
imp 50 26
imp 52 7
imp 51 53
imp 54 7
imp 10 55
all 56"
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
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
= 7 5
imp 153 83
all 154
imp 155 83
imp 156 83
all 157
s 17
+ 159 1
= 160 5
imp 161 83
all 162
imp 163 83
imp 98 83
imp 164 165
all 166
all 167
= 1 0
imp 169 83
s 1
= 5 171
imp 172 83
all 173
imp 174 83
imp 170 175
all 176
imp 165 164
imp 102 178
all 179
all 180
s 51
+ 182 1
= 183 5
imp 184 83
all 185
imp 186 83
= 59 17
imp 188 83
all 189
imp 190 83
= 1 51
imp 192 83
= 1 5
imp 193 194
imp 191 195
all 196
imp 197 83
imp 187 198
imp 199 83
imp 200 83
imp 194 83
imp 202 83
imp 193 203
imp 204 83
imp 205 83
imp 191 206
imp 207 83
imp 208 83
all 209
imp 210 83
imp 201 211
imp 187 212
all 213
= 48 5
imp 215 83
all 216
imp 217 83
imp 218 169
all 219
= 70 5
imp 221 83
all 222
imp 223 83
= 5 0
imp 225 83
imp 170 226
imp 224 227
all 228
all 229
+ 51 1
= 231 5
imp 232 83
all 233
imp 234 83
= 25 69
imp 236 83
all 237
imp 238 83
imp 235 239
all 240
all 241
imp 170 102
imp 224 243
all 244
all 245
= 7 17
imp 247 83
all 248
imp 249 83
imp 250 83
imp 187 251
imp 252 83
imp 253 83
imp 191 254
imp 255 83
imp 256 83
all 257
imp 258 83
imp 201 259
imp 187 260
all 261
s 121
+ 263 1
= 264 106
imp 265 83
all 266
imp 267 83
= 231 17
imp 269 83
all 270
imp 271 83
s 140
+ 273 1
= 274 142
imp 275 83
all 276
imp 277 83
imp 102 278
imp 272 279
imp 268 280
all 281
all 282
all 283
all 284
= 160 106
imp 286 83
all 287
imp 288 83
= 7 106
imp 290 83
all 291
imp 292 83
imp 293 189
imp 294 83
imp 295 83
imp 289 296
imp 297 83
imp 298 83
all 299
imp 300 83
imp 301 83
all 302
imp 303 83
imp 304 201
imp 201 304
hyp
spec 261 1 307
mp 187 308 307
mp 201 309 307
= 160 121
imp 311 83
all 312
imp 313 83
= 7 121
imp 315 83
all 316
imp 317 83
= 59 106
imp 319 83
imp 318 320
imp 321 83
imp 322 83
imp 314 323
imp 324 83
imp 325 83
all 326
imp 327 83
imp 328 83
all 329
imp 330 83
v n5
= 160 332
imp 333 83
all 334
imp 335 83
= 7 332
imp 337 83
all 338
imp 339 83
= 59 121
imp 341 83
imp 340 342
imp 343 83
imp 344 83
imp 336 345
imp 346 83
imp 347 83
all 348
imp 349 83
imp 350 83
all 351
imp 352 83
s 106
+ 354 1
= 355 121
imp 356 83
all 357
imp 358 83
= 70 106
imp 360 83
imp 318 361
imp 362 83
imp 363 83
imp 359 364
imp 365 83
imp 366 83
all 367
imp 368 83
spec 351 5 307
spec 367 1 307
mp 289 307 307
* 51 5
s 373
+ 374 1
= 375 106
imp 376 83
all 377
imp 378 83
= 7 374
imp 380 83
all 381
imp 382 83
* 51 17
s 384
= 160 385
imp 386 83
all 387
imp 388 83
+ 385 1
= 390 5
imp 391 83
all 392
imp 393 83
imp 394 164
imp 389 395
= 355 17
imp 397 83
all 398
imp 399 83
= 355 5
imp 401 83
all 402
imp 403 83
imp 102 404
imp 400 405
all 406
s 55
spec 119 171 307
spec 407 408 409
spec 396 17 410
= 171 408
= 6 1
imp 413 164
spec 104 171 307
spec 414 408 415
= 1 374
= 374 1
+ 1 51
spec 15 1 307
spec 14 51 420
+ 5 51
= 1 422
= 422 1
+ 1 0
s 425
+ 5 0
s 427
= 428 171
add0 1
law 430
refl 426
law 432
subst 429 425 1 431 433
addS 1 0
law 435
subst 424 426 171 434 436
refl 419
law 438
subst 423 419 171 437 439
= 374 171
spec 56 1 307
refl 408
law 443
subst 441 55 1 442 444
subst 418 171 419 440 445
subst 418 419 231 421 446
subst 417 408 231 447 444
subst 413 419 231 421 440
subst 413 231 408 448 449
mp 412 416 450
mp 383 411 451
+ 69 1
= 453 106
imp 454 83
all 455
imp 456 83
= 375 69
imp 458 83
all 459
imp 460 83
* 106 17
= 390 462
imp 463 83
all 464
imp 465 83
+ 462 1
= 467 5
imp 468 83
all 469
imp 470 83
imp 471 394
imp 466 472
* 51 106
s 474
+ 475 1
= 476 17
imp 477 83
all 478
imp 479 83
= 476 5
imp 481 83
all 482
imp 483 83
imp 102 484
imp 480 485
all 486
spec 119 408 307
spec 487 59 488
spec 473 17 489
= 183 17
imp 491 83
all 492
imp 493 83
= 183 106
imp 495 83
all 496
imp 497 83
= 390 142
imp 499 83
all 500
imp 501 83
imp 102 502
imp 272 503
imp 498 504
= 183 121
imp 506 83
all 507
imp 508 83
* 121 5
= 390 510
imp 511 83
all 512
imp 513 83
imp 102 514
imp 272 515
imp 509 516
all 517
all 505
all 519
spec 284 51 307
spec 520 5 521
spec 518 1 522
spec 505 1 523
mp 494 524 307
= 0 1
imp 526 83
imp 527 235
imp 91 528
spec 180 0 307
spec 529 1 530
spec 91 1 307
mp 91 531 532
= 17 0
imp 534 83
all 320
imp 536 83
spec 229 1 307
spec 228 17 538
= 64 17
spec 320 5 307
* 5 17
= 542 1
= 1 69
* 1 17
= 70 545
spec 66 5 307
spec 546 1 547
refl 59
law 549
subst 544 59 64 548 550
subst 543 59 17 307 551
mp 540 541 552
intro 553
mp 537 539 554
= 0 17
= 231 106
imp 557 83
all 558
imp 559 83
imp 235 527
spec 167 0 307
spec 561 17 562
= 231 182
imp 564 83
all 565
imp 566 83
imp 187 235
imp 567 568
imp 102 235
imp 272 570
all 571
spec 119 51 307
spec 572 182 573
spec 569 17 574
spec 96 51 307
mp 567 575 576
mp 498 577 307
mp 560 563 578
= 1 106
refl 17
law 581
subst 580 17 0 307 582
mp 556 579 583
intro 584
mp 535 555 585
refl 0
law 587
subst 169 0 1 307 588
mp 169 586 589
intro 590
mp 527 533 591
mp 235 525 592
spec 86 1 307
mp 86 593 594
mp 461 490 595
= 69 1
imp 597 471
spec 104 59 307
spec 598 17 599
mp 188 600 307
mp 457 596 601
mp 379 452 602
mp 293 307 603
mp 188 604 307
intro 605
mp 295 372 606
intro 607
mp 298 371 608
intro 609
mp 369 370 610
intro 611
mp 353 307 612
intro 613
gen 614
mp 190 307 615
intro 616
dne 617
intro 618
mp 250 307 307
intro 620
intro 621
mp 252 307 622
intro 623
dne 624
mp 250 619 625
intro 626
mp 187 307 307
intro 628
intro 629
mp 252 307 630
intro 631
dne 632
mp 187 627 633
intro 634
mp 253 307 307
intro 636
intro 637
mp 255 307 638
intro 639
dne 640
mp 253 635 641
intro 642
mp 191 307 307
intro 644
intro 645
mp 255 307 646
intro 647
dne 648
mp 191 643 649
intro 650
mp 256 651 307
mp 331 307 652
intro 653
gen 654
mp 258 310 655
intro 656
dne 657
intro 658
mp 306 307 659
= 1 17
imp 193 661
imp 537 662
all 663
imp 664 83
imp 494 665
imp 666 83
imp 667 83
all 342
imp 669 83
imp 193 580
imp 670 671
all 672
imp 673 83
imp 498 674
imp 675 83
imp 676 83
spec 167 1 307
spec 166 17 678
mp 293 679 307
= 64 5
= 5 17
= 17 1
imp 683 83
imp 404 684
spec 167 5 307
spec 685 17 686
mp 289 687 307
= 5 51
imp 689 83
all 361
imp 691 83
mp 673 307 307
intro 693
intro 694
mp 675 307 695
intro 696
dne 697
spec 672 5 698
spec 361 1 307
mp 188 700 307
intro 701
mp 692 699 702
mp 690 703 307
mp 682 688 704
intro 705
dne 706
refl 5
law 708
subst 661 5 51 707 709
subst 681 51 5 710 442
subst 544 59 1 711 550
subst 98 59 17 307 712
mp 661 680 713
intro 714
intro 715
mp 188 307 307
intro 717
intro 718
mp 294 307 719
intro 720
dne 721
mp 188 716 722
intro 723
mp 293 307 307
intro 725
intro 726
mp 294 307 727
intro 728
dne 729
mp 293 724 730
intro 731
mp 295 307 307
intro 733
intro 734
mp 297 307 735
intro 736
dne 737
mp 295 732 738
intro 739
intro 372
intro 741
mp 297 307 742
intro 743
dne 744
mp 289 740 745
intro 746
mp 298 747 307
mp 677 307 748
intro 749
gen 750
mp 300 307 751
intro 752
dne 753
mp 668 307 754
intro 755
gen 756
mp 303 307 757
intro 758
dne 759
intro 760
mp 305 660 761
intro 762
intro 763
gen 764
intro 765
* 263 17
+ 767 1
= 768 142
imp 769 83
all 770
imp 771 83
= 274 767
imp 773 83
all 774
imp 775 83
* 332 106
s 777
+ 778 1
s 332
* 780 106
= 779 781
imp 782 83
all 783
imp 784 83
+ 781 1
= 786 5
imp 787 83
all 788
imp 789 83
= 779 5
imp 791 83
all 792
imp 793 83
imp 790 794
imp 785 795
v n6
* 797 121
s 798
+ 799 1
= 800 17
imp 801 83
all 802
imp 803 83
= 800 5
imp 805 83
all 806
imp 807 83
imp 102 808
imp 804 809
all 810
* 354 5
s 142
spec 119 813 307
spec 811 812 814
spec 796 70 815
+ 140 51
+ 817 1
= 818 767
imp 819 83
all 820
imp 821 83
= 274 817
imp 823 83
all 824
imp 825 83
+ 777 51
= 779 827
imp 828 83
all 829
imp 830 83
+ 827 1
= 832 5
imp 833 83
all 834
imp 835 83
imp 836 794
imp 831 837
+ 142 51
spec 811 839 814
spec 838 812 840
= 813 839
= 273 1
imp 843 794
spec 104 813 307
spec 844 839 845
* 5 106
+ 51 847
= 1 817
= 817 1
+ 847 51
* 17 121
+ 852 1
+ 1 852
= 853 854
spec 15 847 307
spec 855 51 856
= 817 419
* 121 1
* 1 121
= 859 860
spec 66 106 307
spec 861 5 862
refl 839
law 864
subst 858 142 847 863 865
subst 850 851 848 857 866
subst 849 839 848 867 865
s 847
+ 852 51
= 1 870
= 870 1
+ 847 0
s 873
+ 852 0
s 875
= 876 171
add0 847
law 878
refl 874
law 880
subst 877 873 847 879 881
addS 847 0
law 883
subst 872 874 869 882 884
refl 851
law 886
subst 871 851 869 885 887
= 273 171
refl 813
law 890
subst 889 142 847 863 891
subst 843 869 851 888 892
subst 843 851 848 857 893
subst 843 848 839 868 894
mp 842 846 895
mp 826 841 896
+ 140 17
+ 898 1
= 899 767
imp 900 83
all 901
imp 902 83
= 818 898
imp 904 83
all 905
imp 906 83
+ 777 106
= 832 908
imp 909 83
all 910
imp 911 83
+ 908 1
= 913 5
imp 914 83
all 915
imp 916 83
imp 917 836
imp 912 918
+ 798 51
+ 920 1
= 921 17
imp 922 83
all 923
imp 924 83
= 921 5
imp 926 83
all 927
imp 928 83
imp 102 929
imp 925 930
all 931
+ 142 5
spec 119 839 307
spec 932 933 934
spec 919 812 935
= 141 140
imp 937 83
all 938
imp 939 83
+ 777 1
= 941 777
imp 942 83
all 943
imp 944 83
+ 777 5
= 832 946
imp 947 83
all 948
imp 949 83
imp 235 950
imp 945 951
+ 798 1
= 953 798
imp 954 83
all 955
imp 956 83
+ 798 17
+ 958 1
+ 798 5
= 959 960
imp 961 83
all 962
imp 963 83
imp 102 964
imp 957 965
all 966
v n7
* 968 332
+ 969 1
= 970 106
imp 971 83
all 972
imp 973 83
+ 969 17
+ 975 1
= 976 129
imp 977 83
all 978
imp 979 83
imp 102 980
imp 974 981
all 982
all 983
spec 138 142 307
spec 984 142 985
spec 967 51 986
spec 952 5 987
spec 86 142 307
mp 940 988 989
mp 272 990 307
mp 907 936 991
= 933 812
= 898 1
imp 994 917
spec 104 933 307
spec 995 812 996
+ 5 847
= 1 767
= 767 1
+ 51 106
* 1001 5
+ 51 121
* 1003 17
= 1004 1
+ 373 142
+ 384 140
= 1007 1
+ 5 142
+ 17 140
= 1010 25
refl 1009
law 1012
subst 1011 142 847 863 1013
+ 1 140
= 1007 1015
spec 56 5 307
refl 1006
law 1018
subst 1016 373 5 1017 1019
subst 1008 1009 998 1014 1020
* 1003 1
+ 55 859
= 1022 1023
+ 51 5
* 1025 1
+ 55 59
= 1026 1027
all 1028
spec 80 51 307
spec 1029 106 1030
spec 1024 5 1031
subst 1005 1006 998 1021 1032
= 767 545
= 263 1
+ 106 51
+ 1 121
= 122 1037
spec 15 106 307
spec 1038 51 1039
+ 121 51
= 1 1041
= 1041 1
+ 106 0
s 1044
+ 121 0
s 1046
= 1047 171
add0 106
law 1049
refl 1045
law 1051
subst 1048 1044 106 1050 1052
addS 106 0
law 1054
subst 1043 1045 354 1053 1055
refl 1036
law 1057
subst 1042 1036 354 1056 1058
subst 1035 1036 1001 1040 1059
refl 812
law 1061
subst 1034 354 1001 1060 1062
subst 1000 1002 998 1033 1063
subst 999 812 998 1064 1062
+ 847 5
spec 855 5 856
= 898 42
refl 933
law 1069
subst 1068 142 847 863 1070
subst 994 1066 998 1067 1071
subst 994 998 812 1065 1072
mp 993 997 1073
mp 903 992 1074
mp 822 897 1075
mp 776 816 1076
+ 780 1
= 1078 121
imp 1079 83
all 1080
imp 1081 83
= 786 510
imp 1083 83
all 1084
imp 1085 83
imp 115 1086
imp 1082 1087
s 797
+ 1089 1
= 1090 332
imp 1091 83
all 1092
imp 1093 83
* 1089 17
+ 1095 1
* 332 5
= 1096 1097
imp 1098 83
all 1099
imp 1100 83
imp 102 1101
imp 1094 1102
all 1103
s 968
+ 1105 1
= 1106 106
imp 1107 83
all 1108
imp 1109 83
* 1105 17
+ 1111 1
= 1112 142
imp 1113 83
all 1114
imp 1115 83
imp 102 1116
imp 1110 1117
all 1118
all 1119
spec 151 354 307
spec 1120 17 1121
spec 1104 5 1122
spec 1088 1 1123
mp 268 1124 307
mp 102 1125 307
mp 772 1077 1126
intro 1127
intro 1128
intro 1129
gen 1130
gen 1131
gen 1132
gen 1133
mp 285 766 1134
intro 1135
spec 213 1 307
mp 187 1137 307
mp 201 1138 307
imp 293 83
imp 187 1140
imp 1141 83
imp 1142 83
imp 537 1143
imp 1144 83
imp 1145 83
all 1146
imp 1147 83
spec 1146 1 307
= 51 1
imp 1150 83
imp 1151 187
imp 235 1152
spec 180 51 307
spec 1153 1 1154
spec 228 5 538
mp 191 1156 307
= 0 5
spec 561 5 562
spec 569 5 574
mp 567 1160 576
mp 494 1161 307
mp 272 1159 1162
subst 661 5 0 307 709
mp 1158 1163 1164
intro 1165
mp 226 1157 1166
mp 169 1167 589
intro 1168
mp 527 533 1169
mp 235 1155 1170
refl 51
law 1172
subst 192 51 1 307 1173
mp 192 307 1174
intro 1175
mp 1151 1171 1176
mp 187 307 1177
= 8 17
imp 1179 83
all 1180
imp 1181 83
spec 180 1 307
spec 179 5 1183
spec 245 1 307
spec 244 5 1185
mp 191 1186 307
mp 226 1187 1166
mp 1182 1184 1188
mp 202 1189 307
mp 250 1178 1190
intro 1191
mp 253 644 1192
intro 1193
mp 256 1149 1194
intro 1195
intro 1196
mp 202 307 307
intro 1198
intro 1199
mp 204 307 1200
intro 1201
dne 1202
mp 202 1197 1203
intro 1204
mp 193 307 307
intro 1206
intro 1207
mp 204 307 1208
intro 1209
dne 1210
mp 193 1205 1211
intro 1212
mp 205 307 307
intro 1214
intro 1215
mp 207 307 1216
intro 1217
dne 1218
mp 205 1213 1219
intro 1220
mp 207 307 646
intro 1222
dne 1223
mp 191 1221 1224
intro 1225
mp 208 1226 307
mp 1148 307 1227
intro 1228
gen 1229
mp 210 1139 1230
intro 1231
dne 1232
intro 1233
intro 1234
gen 1235
mp 262 1136 1236
intro 1237
+ 142 1
= 1239 17
imp 1240 83
all 1241
imp 1242 83
= 107 142
imp 1244 83
all 1245
imp 1246 83
= 122 140
imp 1248 83
all 1249
imp 1250 83
= 141 5
imp 1252 83
all 1253
imp 1254 83
= 122 5
imp 1256 83
all 1257
imp 1258 83
imp 1255 1259
imp 1251 1260
+ 332 1
= 1262 17
imp 1263 83
all 1264
imp 1265 83
= 1262 5
imp 1267 83
all 1268
imp 1269 83
imp 102 1270
imp 1266 1271
all 1272
spec 119 17 307
spec 1273 70 1274
spec 1261 5 1275
= 122 510
imp 1277 83
all 1278
imp 1279 83
imp 235 1280
spec 241 17 307
spec 1281 1 1282
mp 169 307 589
intro 1284
mp 527 533 1285
mp 235 1283 1286
mp 1247 1276 1287
= 142 1
imp 1289 1255
spec 104 70 307
spec 1290 5 1291
mp 221 1292 307
mp 1243 1288 1293
intro 1294
* 17 0
mul0 17
law 1297
* 106 1
= 142 1299
refl 70
law 1301
subst 1300 1 0 307 1302
subst 1289 1296 0 1298 1303
= 1 142
subst 1305 70 5 307 1302
subst 683 70 0 1304 1306
mp 225 307 1307
intro 1308
mp 170 1295 1309
mp 111 307 1310
intro 1311
gen 1312
mp 223 307 1313
intro 1314
dne 1315
intro 1316
intro 1317
gen 1318
gen 1319
mp 246 1238 1320
intro 1321
* 17 51
+ 1323 1
= 1324 69
imp 1325 83
all 1326
imp 1327 83
= 25 1323
imp 1329 83
all 1330
imp 1331 83
* 106 51
= 107 1333
imp 1334 83
all 1335
imp 1336 83
+ 1333 1
= 1338 5
imp 1339 83
all 1340
imp 1341 83
imp 1342 115
imp 1337 1343
= 122 17
imp 1345 83
all 1346
imp 1347 83
imp 102 1259
imp 1348 1349
all 1350
* 5 51
spec 119 5 307
spec 1351 1352 1353
spec 1344 59 1354
= 5 1352
imp 683 115
spec 104 5 307
spec 1357 1352 1358
= 1 1323
spec 53 5 307
refl 1352
law 1362
subst 1360 1352 5 1361 1363
mp 1356 1359 1364
mp 1332 1355 1365
= 25 17
imp 1367 83
all 1368
imp 1369 83
= 107 106
imp 1371 83
all 1372
imp 1373 83
= 1338 142
imp 1375 83
all 1376
imp 1377 83
imp 235 1378
imp 1374 1379
= 122 121
imp 1381 83
all 1382
imp 1383 83
= 141 510
imp 1385 83
all 1386
imp 1387 83
imp 102 1388
imp 1384 1389
all 1390
= 1262 106
imp 1392 83
all 1393
imp 1394 83
* 332 17
+ 1396 1
= 1397 142
imp 1398 83
all 1399
imp 1400 83
imp 102 1401
imp 1395 1402
all 1403
all 1404
spec 151 5 307
spec 1405 5 1406
spec 1391 51 1407
spec 1380 1 1408
spec 86 5 307
mp 1370 1409 1410
mp 235 1411 307
mp 1328 1366 1412
intro 1413
gen 1414
gen 1415
mp 242 1322 1416
intro 1417
spec 219 1 307
subst 191 5 0 307 307
mp 218 1419 1420
mp 169 307 1421
intro 1422
intro 1423
intro 1424
gen 1425
gen 1426
mp 230 1418 1427
intro 1428
spec 49 1 307
* 0 5
= 1 1431
refl 48
law 1433
subst 1432 48 5 307 1434
subst 683 48 0 1430 1435
mp 225 307 1436
intro 1437
gen 1438
mp 217 307 1439
intro 1440
dne 1441
intro 1442
gen 1443
mp 220 1429 1444
intro 1445
imp 661 83
imp 1447 83
imp 193 1448
imp 1449 83
imp 1450 83
imp 537 1451
imp 1452 83
imp 1453 83
all 1454
imp 1455 83
spec 1454 1 307
mp 202 1206 307
intro 1458
mp 205 644 1459
intro 1460
mp 208 1457 1461
intro 1462
mp 1456 307 1463
intro 1464
dne 1465
intro 1466
intro 1467
gen 1468
mp 197 628 1469
intro 1470
mp 200 307 1471
intro 1472
dne 1473
intro 1474
intro 1475
gen 1476
mp 214 1446 1477
intro 1478
spec 176 1 307
mp 170 1480 307
spec 266 1 307
+ 263 5
= 1483 1
= 1 127
refl 129
law 1486
subst 1485 129 17 307 1487
subst 580 17 129 1488 582
= 1483 122
subst 661 5 171 307 709
+ 1 106
+ 51 1492
+ 106 171
+ 121 6
= 1 1495
= 1495 1
+ 106 231
+ 121 1025
= 1499 1
+ 51 107
+ 121 5
+ 51 1502
= 1503 231
spec 1038 1 1039
refl 1501
law 1506
subst 1504 107 1492 1505 1507
+ 121 231
+ 51 122
= 1509 1510
+ 332 8
+ 5 1262
= 1512 1513
all 1514
spec 34 106 307
spec 1515 51 1516
spec 1511 1 1517
subst 1500 1501 1493 1508 1518
= 1495 122
refl 1494
law 1521
subst 1520 171 231 449 1522
subst 1497 1498 1493 1519 1523
subst 1496 1494 1493 1524 1522
+ 1001 1
+ 1003 5
= 1527 1
+ 1003 1
= 1529 1510
+ 1025 1
+ 51 8
= 1531 1532
all 1533
spec 23 51 307
spec 1534 106 1535
spec 1530 1 1536
subst 1528 1501 1493 1508 1537
= 1483 13
refl 355
law 1540
subst 1539 354 1001 1060 1541
subst 1484 1526 1493 1538 1542
subst 1484 1493 1494 1525 1543
subst 1490 171 5 1491 1544
subst 1484 129 17 1489 1545
mp 397 1482 1546
intro 1547
mp 268 307 1548
intro 1549
gen 1550
mp 174 1481 1551
intro 1552
dne 1553
mp 400 307 1554
intro 1555
= 106 1
= 106 107
refl 1
law 1559
subst 194 1 0 307 1560
= 1 1044
+ 17 0
add0 17
law 1564
refl 1563
law 1566
subst 1562 1563 17 1565 1567
subst 1558 0 1 1561 1568
subst 1557 25 5 307 1569
mp 37 307 1570
intro 1571
dne 1572
mp 400 307 1573
intro 1574
mp 170 1556 1575
intro 1576
dne 1577
mp 400 307 1578
intro 1579
gen 1580
mp 101 307 1581
intro 1582
dne 1583
intro 1584
intro 1585
gen 1586
gen 1587
mp 181 1479 1588
intro 1589
= 171 0
imp 1591 83
= 6 171
imp 1593 83
all 1594
imp 1595 83
imp 1592 1596
imp 176 1597
all 1598
= 0 0
imp 1600 83
= 0 171
imp 1602 83
all 1603
imp 1604 83
imp 1601 1605
ind 176
mp 1600 307 588
intro 1608
dne 1609
intro 1610
mp 1606 1607 1611
= 171 171
spec 1594 1 307
refl 171
law 1615
mp 1613 1614 1616
intro 1617
intro 1618
intro 1619
gen 1620
mp 1599 1612 1621
mp 177 1590 1622
intro 1623
= 160 17
imp 1625 83
all 1626
imp 1627 83
spec 157 5 307
= 264 17
imp 1630 83
all 1631
imp 1632 83
= 264 5
imp 1634 83
all 1635
imp 1636 83
imp 102 1637
imp 1633 1638
all 1639
spec 119 6 307
spec 1640 1 1641
spec 406 5 1642
mp 164 1643 307
spec 104 1 307
spec 103 5 1645
subst 661 5 1 307 709
mp 194 1646 1647
mp 1182 1644 1648
mp 1628 1629 1649
intro 1650
intro 1651
gen 1652
gen 1653
mp 168 1624 1654
intro 1655
nz 1
law 1657
+ 5 171
= 1659 427
+ 1 6
= 1661 425
= 6 0
imp 1662 1663
+ 1 159
= 1665 13
= 159 5
imp 1666 1667
all 1668
spec 46 171 307
spec 1669 0 1670
spec 1664 5 1671
+ 17 6
= 1673 1
+ 159 5
= 1675 1
= 1 1563
add0 5
law 1678
refl 427
law 1680
subst 1677 427 5 1679 1681
subst 1676 5 427 1682 307
+ 51 13
= 1 1675
+ 51 17
+ 1686 5
= 1687 1
+ 51 18
= 1689 231
= 25 42
spec 15 5 307
spec 1691 1 1692
refl 1532
law 1694
subst 1690 8 13 1693 1695
+ 1686 1
+ 51 25
= 1697 1698
spec 1534 5 1535
spec 1699 1 1700
subst 1688 1532 1684 1696 1701
= 1675 13
= 159 1
spec 1691 51 1692
+ 17 51
= 1 1706
= 1706 1
s 1563
= 1709 171
refl 428
law 1711
subst 1710 427 5 1679 1712
addS 5 0
law 1714
subst 1708 428 6 1713 1715
refl 422
law 1717
subst 1707 422 6 1716 1718
subst 1704 422 1025 1705 1719
refl 7
law 1721
subst 1703 6 1025 1720 1722
subst 1676 1531 1684 1702 1723
subst 1685 7 1684 1724 1722
+ 5 231
+ 17 1025
= 1727 1
+ 17 231
= 1729 1698
+ 106 8
+ 5 107
= 1731 1732
all 1733
spec 34 5 307
spec 1734 51 1735
spec 1730 1 1736
subst 1728 1532 1684 1696 1737
= 1673 25
refl 1659
law 1740
subst 1739 171 231 449 1741
subst 1674 1726 1684 1738 1742
subst 1674 1684 7 1725 1743
subst 1674 7 427 1683 1744
mp 1660 1672 1745
mp 1591 1658 1746
mp 83 307 1747
intro 1748
gen 1749
mp 155 307 1750
intro 1751
dne 1752
intro 1753
gen 1754
mp 158 1656 1755
intro 1756
= 941 140
imp 1758 83
all 1759
imp 1760 83
= 953 777
imp 1762 83
all 1763
imp 1764 83
+ 847 859
+ 777 1766
= 1767 140
spec 1763 1766 307
+ 852 64
+ 798 1770
* 1 106
= 1771 1772
+ 332 5
= 1 332
+ 797 17
= 1 1776
refl 1774
law 1778
subst 1777 1774 121 307 1779
refl 121
law 1781
subst 1775 121 1774 1780 1782
* 1776 5
+ 852 1784
+ 798 1785
* 1776 1
= 1786 1787
= 1 1502
refl 107
law 1790
subst 1789 107 17 307 1791
subst 580 17 107 1792 582
= 1786 1
* 1 332
* 106 332
+ 847 1796
+ 1795 1797
+ 64 1798
* 1774 107
* 1776 1502
= 1 1801
= 1801 1
+ 5 332
* 1804 1492
+ 17 797
+ 5 121
* 1806 1807
= 1808 1
+ 64 847
+ 1795 1796
+ 1810 1811
+ 542 852
* 5 797
* 121 797
+ 1814 1815
+ 1813 1816
= 1817 1
+ 847 1811
+ 64 1819
+ 852 1816
+ 542 1821
+ 542 1
= 1822 1823
+ 1814 1
+ 852 1825
+ 1814 853
= 1826 1827
+ 1796 8
+ 1796 1
+ 5 1830
= 1829 1831
all 1832
spec 34 847 307
spec 1833 1795 1834
spec 1828 1796 1835
refl 1820
law 1837
subst 1824 1819 1798 1836 1838
+ 1813 1
+ 542 853
= 1840 1841
* 17 106
+ 1843 5
+ 1844 1
+ 1843 8
= 1845 1846
all 1847
spec 23 64 307
spec 1848 847 1849
spec 1842 1811 1850
subst 1818 1820 1799 1839 1851
* 5 1492
* 332 1492
+ 1853 1854
* 17 1807
* 797 1807
+ 1856 1857
= 1858 1
+ 1810 1854
+ 1813 1857
= 1861 1840
= 1857 1
* 332 1
+ 1864 777
* 797 5
+ 1866 798
= 1867 1
+ 1795 777
+ 1814 798
= 1870 1825
* 797 1
* 1 797
= 1872 1873
spec 66 332 307
spec 1874 106 1875
refl 1869
law 1877
subst 1871 777 1796 1876 1878
+ 1 798
= 1867 1880
spec 1874 1 1875
refl 1865
law 1883
subst 1881 1864 1795 1882 1884
subst 1868 1869 1811 1879 1885
* 797 8
+ 1866 1872
= 1887 1888
* 968 8
* 968 5
* 968 1
+ 1891 1892
= 1890 1893
all 1894
spec 74 332 307
spec 1895 1 1896
spec 1889 106 1897
subst 1863 1865 1811 1886 1898
refl 1860
law 1900
subst 1862 1854 1811 1899 1901
+ 1 1857
= 1858 1903
= 1856 1
+ 59 847
+ 69 852
= 1907 854
refl 1906
law 1909
subst 1908 59 64 548 1910
* 106 8
+ 142 1299
= 1912 1913
all 1914
spec 74 5 307
spec 1915 1 1916
spec 72 106 1917
subst 1905 1906 1810 1911 1918
refl 1855
law 1920
subst 1904 1853 1810 1919 1921
subst 1859 1860 1812 1902 1922
* 1806 1
+ 70 1872
= 1924 1925
* 129 1
+ 1299 59
= 1927 1928
all 1929
spec 80 5 307
spec 1930 332 1931
spec 1926 1492 1932
subst 1809 1855 1812 1923 1933
subst 1809 1812 1799 1852 1934
* 1804 107
* 1806 1502
= 1937 1924
refl 1936
law 1939
subst 1938 107 1492 1505 1940
* 1 1502
= 1801 1942
+ 797 1
+ 1 797
= 1944 1945
spec 15 332 307
spec 1946 5 1947
refl 1800
law 1949
subst 1943 1774 1804 1948 1950
subst 1803 1936 1805 1941 1951
subst 1803 1805 1799 1935 1952
subst 1802 1800 1799 1953 1950
+ 1795 847
+ 64 1955
+ 1796 1956
+ 1814 852
+ 542 1958
+ 1815 1959
= 1960 1
+ 1796 1955
+ 64 1962
+ 1815 1958
+ 542 1964
= 1965 1823
= 1964 1
+ 1796 847
+ 1795 1968
+ 1815 852
+ 1814 1970
= 1971 1825
+ 1815 1
+ 1 1815
= 1973 1974
spec 15 1796 307
spec 1975 847 1976
refl 1969
law 1978
subst 1972 1968 1797 1977 1979
+ 1815 1825
+ 1814 1973
= 1981 1982
* 332 968
+ 1984 8
+ 1984 1
+ 5 1986
= 1985 1987
all 1988
spec 34 1796 307
spec 1989 1795 1990
spec 1983 847 1991
subst 1967 1969 1798 1980 1992
refl 1963
law 1994
subst 1966 1962 1798 1993 1995
+ 1815 1823
+ 542 1973
= 1997 1998
spec 1989 64 1990
spec 1999 1955 2000
subst 1961 1963 1799 1996 2001
* 1774 1
+ 847 2003
+ 1796 2004
+ 1815 1785
= 2006 1973
= 1785 1
+ 64 1795
+ 847 2009
+ 542 1814
+ 852 2011
= 2012 1
+ 847 1795
+ 64 2014
+ 852 1814
+ 542 2016
= 2017 1823
spec 855 1795 856
refl 2015
law 2020
subst 2018 2014 1955 2019 2021
+ 852 1823
= 2023 1841
spec 1833 64 1834
spec 2024 1795 2025
subst 2013 2015 1956 2022 2026
= 1785 853
= 1784 1
* 1804 1
* 1806 5
= 2031 1
+ 59 1864
+ 69 1866
= 2034 1
+ 64 1864
+ 542 1866
= 2037 1823
refl 2036
law 2039
subst 2038 1864 1795 1882 2040
+ 1 1866
= 2034 2042
refl 2033
law 2044
subst 2043 59 64 548 2045
subst 2035 2036 2009 2041 2046
spec 1926 1 1932
subst 2032 2033 2009 2047 2048
= 1784 64
refl 2003
law 2051
subst 2050 1774 1804 1948 2052
subst 2029 2030 2009 2049 2053
refl 2004
law 2055
subst 2028 2003 2009 2054 2056
subst 2008 2010 1956 2027 2057
refl 2005
law 2059
subst 2007 2004 1956 2058 2060
+ 1 1785
= 1786 2062
+ 777 2004
refl 2064
law 2065
subst 2063 777 1796 1876 2066
subst 1794 2005 1957 2061 2067
subst 1794 1957 1799 2002 2068
subst 1794 1799 1800 1954 2069
subst 1788 107 17 1793 2070
subst 1773 1774 121 1783 2071
mp 1768 1769 2072
intro 2073
mp 1765 307 2074
intro 2075
gen 2076
mp 110 307 2077
intro 2078
dne 2079
mp 1761 307 2080
intro 2081
gen 2082
mp 125 307 2083
intro 2084
dne 2085
intro 2086
intro 2087
gen 2088
gen 2089
gen 2090
gen 2091
mp 152 1757 2092
intro 2093
+ 332 106
+ 2095 1
= 2096 127
imp 2097 83
all 2098
imp 2099 83
+ 797 121
+ 2101 1
= 2102 2095
imp 2103 83
all 2104
imp 2105 83
+ 2095 8
= 2107 127
spec 2104 8 307
+ 2101 18
= 2110 1492
+ 1776 1
= 2110 2112
= 2110 1
+ 106 332
+ 5 2115
+ 1 2116
+ 1774 107
+ 1776 1502
= 1 2119
= 2119 1
+ 1804 1492
+ 1806 1807
= 2123 1
+ 1 2115
+ 5 2125
spec 1734 1 1735
spec 32 2115 2127
+ 332 1492
+ 5 2129
+ 797 1807
+ 17 2131
= 2132 25
= 2131 1
+ 1 2095
+ 5 2101
= 2136 8
spec 1946 106 1947
refl 2135
law 2139
subst 2137 2095 2115 2138 2140
+ 797 8
+ 5 1944
= 2142 2143
+ 968 8
+ 968 1
+ 5 2146
= 2145 2147
all 2148
spec 34 332 307
spec 2149 1 2150
spec 2144 106 2151
subst 2134 2135 2125 2141 2152
refl 2130
law 2154
subst 2133 2129 2125 2153 2155
+ 1806 1
+ 17 1944
= 2157 2158
+ 129 1
= 2160 1731
all 2161
spec 23 5 307
spec 2162 332 2163
spec 2159 1492 2164
subst 2124 2130 2126 2156 2165
subst 2124 2126 2117 2128 2166
+ 1804 107
+ 1806 1502
= 2169 2157
refl 2168
law 2171
subst 2170 107 1492 1505 2172
+ 1 1502
= 2119 2174
refl 2118
law 2176
subst 2175 1774 1804 1948 2177
subst 2121 2168 2122 2173 2178
subst 2121 2122 2117 2167 2179
subst 2120 2118 2117 2180 2177
+ 2115 13
+ 121 797
+ 5 17
+ 2183 2184
= 2185 1
+ 1 1804
+ 106 2187
+ 5 1806
+ 121 2189
= 2190 1
+ 106 1804
+ 1 2192
+ 121 1806
+ 5 2194
= 2195 8
+ 121 25
+ 17 122
= 2197 2198
spec 1515 5 1516
spec 2199 332 2200
refl 2193
law 2202
subst 2196 2192 2116 2201 2203
+ 121 8
+ 5 122
= 2205 2206
spec 1515 1 1516
spec 2207 1804 2208
subst 2191 2193 2117 2204 2209
+ 332 13
+ 106 2211
+ 797 2184
+ 121 2213
= 2214 122
= 2213 1
+ 1 1774
+ 5 1776
= 2218 8
refl 2217
law 2220
subst 2219 1774 1804 1948 2221
spec 2144 5 2151
subst 2216 2217 2187 2222 2223
refl 2212
law 2225
subst 2215 2211 2187 2224 2226
+ 2183 1
+ 121 1944
= 2228 2229
+ 1774 1
= 2231 1512
all 2232
spec 23 106 307
spec 2233 332 2234
spec 2230 13 2235
subst 2186 2212 2188 2227 2236
subst 2186 2188 2117 2210 2237
+ 2115 8
+ 2183 18
= 2240 2228
refl 2239
law 2242
subst 2241 8 13 1693 2243
+ 1 18
= 2110 2245
refl 2107
law 2247
subst 2246 2095 2115 2138 2248
subst 2114 2239 2182 2244 2249
subst 2114 2182 2117 2238 2250
subst 2114 2117 2118 2181 2251
subst 2113 107 17 1793 2252
subst 2111 1774 121 1783 2253
mp 2108 2109 2254
intro 2255
mp 2106 307 2256
intro 2257
gen 2258
mp 110 307 2259
intro 2260
dne 2261
mp 2100 307 2262
intro 2263
gen 2264
mp 125 307 2265
intro 2266
dne 2267
intro 2268
intro 2269
gen 2270
gen 2271
gen 2272
gen 2273
mp 139 2094 2274
intro 2275
= 2205 17
spec 1393 8 307
+ 332 18
= 2279 1
= 2279 13
= 1 121
+ 332 17
= 1 2283
refl 1502
law 2285
subst 2284 1502 106 307 2286
refl 106
law 2288
subst 2282 106 1502 2287 2289
+ 1 1807
+ 1502 1
+ 2283 5
= 1 2293
= 2293 1
+ 1807 1
+ 17 332
+ 2297 5
= 2298 1
+ 5 1037
spec 32 121 2127
+ 17 1774
= 2302 25
+ 1 332
= 1262 2304
spec 15 121 307
spec 2305 1 2306
refl 2206
law 2308
subst 2303 122 1037 2307 2309
+ 2297 1
+ 17 1262
= 2311 2312
spec 2162 121 2163
spec 2313 1 2314
subst 2299 2206 2300 2310 2315
subst 2299 2300 2291 2301 2316
= 2293 13
spec 2305 5 2306
refl 2292
law 2320
subst 2318 1502 1807 2319 2321
subst 2295 2296 2291 2317 2322
subst 2294 2292 2291 2323 2321
+ 121 13
+ 332 2184
= 2326 1
+ 5 2283
= 2328 8
refl 2174
law 2330
subst 2329 1502 1807 2319 2331
all 2144
spec 34 121 307
spec 2333 1 2334
spec 1514 5 2335
subst 2327 2174 2291 2332 2336
= 2279 1262
refl 2205
law 2339
subst 2338 8 13 1693 2340
subst 2280 2325 2291 2337 2341
subst 2280 2291 2292 2324 2342
subst 2281 1502 106 2290 2343
subst 2280 107 17 1793 2344
mp 2277 2278 2345
intro 2346
mp 1395 307 2347
intro 2348
gen 2349
mp 110 307 2350
intro 2351
dne 2352
mp 1348 307 2353
intro 2354
gen 2355
mp 110 307 2356
intro 2357
dne 2358
intro 2359
intro 2360
gen 2361
gen 2362
gen 2363
mp 120 2276 2364
intro 2365
= 427 1
spec 100 0 307
= 1563 1
subst 2369 5 1 307 1679
mp 2367 2368 2370
intro 2371
intro 2372
gen 2373
gen 2374
mp 105 2366 2375
intro 2376
= 419 171
spec 94 51 307
= 1 6
subst 2380 171 231 449 1616
subst 424 231 171 2381 421
mp 2378 2379 2382
intro 2383
gen 2384
mp 97 2377 2385
intro 2386
spec 89 1 307
spec 3 1 307
mp 3 2388 2389
intro 2390
gen 2391
mp 92 2387 2392
intro 2393
= 425 1
spec 84 0 307
mp 2395 2396 431
intro 2397
gen 2398
mp 87 2394 2399
intro 2400
+ 106 17
* 2402 5
= 2403 1
* 1 18
* 5 2402
= 2406 1
+ 545 64
+ 847 542
= 2409 1
+ 70 64
+ 142 542
= 2412 1239
spec 66 1 307
spec 65 5 2414
refl 2411
law 2416
subst 2413 64 59 2415 2417
+ 1 542
= 2409 2419
spec 65 17 2414
refl 2408
law 2422
subst 2420 545 70 2421 2423
subst 2410 2411 77 2418 2424
* 5 107
+ 847 59
= 2426 2427
spec 74 1 307
spec 73 17 2429
spec 2428 5 2430
subst 2407 2408 77 2425 2431
* 2402 1
* 1 2402
= 2433 2434
spec 66 18 307
spec 2435 1 2436
subst 2404 2405 77 2432 2437
gen 2438
gen 2439
gen 2440
mp 81 2401 2441
intro 2442
* 17 1659
* 17 171
+ 69 2445
= 2444 2446
imp 72 2447
all 2448
* 5 425
* 5 0
+ 59 2451
= 2450 2452
ind 72
* 17 427
= 2455 1
+ 59 0
+ 69 0
= 2458 453
= 1 1296
mul0 5
law 2461
refl 2451
law 2463
subst 2460 2451 0 2462 2464
refl 2457
law 2466
subst 2459 0 2451 2465 2467
= 1 2458
add0 59
law 2470
subst 2469 2457 59 2471 2467
subst 597 2457 2452 2468 2472
= 2455 70
refl 2450
law 2475
subst 2474 425 1 431 2476
subst 2456 59 2452 2473 2477
mp 2453 2454 2478
* 106 1673
= 2480 1
* 17 9
s 18
* 106 2483
= 2484 1
+ 68 17
* 106 18
+ 2487 106
= 2488 1
+ 71 17
+ 462 142
+ 2491 106
= 2492 1
+ 70 17
+ 69 2494
+ 142 106
+ 462 2496
= 2497 467
* 106 6
= 1 2499
mulS 17 1
law 2501
refl 2445
law 2503
subst 2500 2445 2494 2502 2504
refl 2495
law 2506
subst 2498 2494 2445 2505 2507
+ 2491 1
+ 462 1239
= 2509 2510
* 121 106
+ 2512 5
+ 2513 1
+ 2512 8
= 2514 2515
all 2516
spec 23 69 307
spec 2517 70 2518
spec 2511 17 2519
subst 2493 2495 2446 2508 2520
= 2488 1492
refl 2486
law 2523
subst 2522 68 71 307 2524
subst 2489 2490 2446 2521 2525
mulS 17 8
law 2527
subst 2485 2486 2446 2526 2528
= 2480 1299
addS 5 1
law 2531
refl 2444
law 2533
subst 2530 1659 9 2532 2534
subst 2481 2482 2446 2529 2535
intro 2536
gen 2537
mp 2449 2479 2538
gen 2539
gen 2540
mp 75 2443 2541
intro 2542
* 5 171
* 171 5
= 2544 2545
imp 65 2546
all 2547
* 1 0
= 2549 48
ind 65
= 2451 1
subst 1432 48 0 1430 1434
mul0 1
law 2554
subst 2552 0 48 2553 2555
mp 2550 2551 2556
* 17 6
= 2558 1
+ 59 5
+ 69 17
= 2561 1
+ 64 5
* 6 17
= 1 2564
spec 62 1 307
spec 61 5 2566
refl 2545
law 2568
subst 2565 2545 2563 2567 2569
= 2561 42
refl 2560
law 2572
subst 2571 59 64 307 2573
subst 2562 2563 2545 2570 2574
mulS 5 1
law 2576
subst 2559 2560 2545 2575 2577
intro 2578
gen 2579
mp 2548 2557 2580
gen 2581
mp 67 2543 2582
intro 2583
* 6 171
+ 2544 171
= 2585 2586
imp 61 2587
all 2588
* 171 0
+ 2549 0
= 2590 2591
ind 61
* 6 0
= 2594 1
+ 2451 0
= 1 2596
add0 2549
law 2598
refl 2591
law 2600
subst 2597 2591 2549 2599 2601
= 1 2451
refl 2549
law 2604
subst 2603 2549 0 2555 2605
subst 526 2549 2591 2602 2606
mul0 171
law 2608
subst 2595 0 2591 2607 2609
mp 2592 2593 2610
* 159 6
= 2612 1
+ 58 6
* 159 5
+ 2615 159
= 2616 1
+ 60 6
+ 69 5
+ 2619 159
= 2620 1
+ 60 5
s 2622
+ 2619 17
s 2624
= 2625 1
+ 2560 1
s 2627
+ 2561 5
s 2629
= 2630 1
+ 2560 171
+ 2561 6
= 2633 1661
= 1 2558
refl 2544
law 2636
subst 2635 2544 2560 2577 2637
refl 2632
law 2639
subst 2634 2560 2544 2638 2640
= 1 2633
addS 2560 1
law 2643
subst 2642 2632 2628 2644 2640
subst 2631 2632 2586 2641 2645
= 2625 171
+ 2619 1
+ 453 5
= 2648 2649
+ 462 5
+ 2651 1
+ 467 5
= 2652 2653
all 2654
spec 29 59 307
spec 2655 1 2656
spec 2650 5 2657
refl 2623
law 2659
subst 2647 2622 2627 2658 2660
subst 2626 2628 2586 2646 2661
addS 60 5
law 2663
subst 2621 2623 2586 2662 2664
= 2616 1665
refl 2614
law 2667
subst 2666 58 60 307 2668
subst 2617 2618 2586 2665 2669
mulS 6 1
law 2671
subst 2613 2614 2586 2670 2672
intro 2673
gen 2674
mp 2589 2611 2675
gen 2676
mp 63 2584 2677
intro 2678
* 51 171
= 2680 171
imp 56 2681
all 2682
* 51 0
= 2684 0
ind 56
mul0 51
law 2687
mp 2685 2686 2688
* 51 6
= 2690 1
+ 55 51
+ 373 51
= 2693 1
+ 55 0
s 2695
+ 373 0
s 2697
= 2698 1
subst 441 55 1 307 444
= 2698 171
add0 55
law 2702
refl 2696
law 2704
subst 2701 2695 55 2703 2705
subst 2699 408 171 2700 2706
addS 55 0
law 2708
subst 2694 2696 171 2707 2709
mulS 51 1
law 2711
subst 2691 2692 171 2710 2712
intro 2713
gen 2714
mp 2683 2689 2715
mp 57 2679 2716
intro 2717
= 1352 1
+ 2549 1
+ 2451 5
= 2721 1
= 2721 13
refl 2720
law 2724
subst 2723 2549 0 2555 2725
subst 2722 2 1 2389 2726
mulS 1 0
law 2728
subst 2719 2720 1 2727 2729
gen 2730
mp 54 2718 2731
intro 2732
* 0 171
= 2734 0
imp 49 2735
all 2736
* 0 0
= 2738 0
ind 49
mul0 0
law 2741
mp 2739 2740 2742
* 0 6
= 2744 1
+ 48 0
+ 1431 0
= 2747 1
add0 48
law 2749
subst 2748 48 0 307 2750
mulS 0 1
law 2752
subst 2745 2746 0 2751 2753
intro 2754
gen 2755
mp 2737 2743 2756
mp 50 2733 2757
intro 2758
= 107 25
= 106 17
imp 2760 2761
= 122 8
= 121 5
imp 2763 2764
all 2765
spec 40 17 307
spec 2766 5 2767
spec 2762 1 2768
= 129 1
+ 5 106
= 2771 1
spec 14 5 420
subst 2772 13 8 2773 307
= 107 1492
spec 15 17 307
spec 2775 1 2776
subst 2770 42 8 2774 2777
mp 36 2769 2778
intro 2779
gen 2780
gen 2781
gen 2782
mp 47 2759 2783
intro 2784
+ 17 171
= 2786 1659
imp 2787 37
imp 38 2788
all 2789
= 427 425
imp 2791 98
ind 38
subst 2369 425 1 431 307
subst 683 427 1 2794 1682
intro 2795
mp 2792 2793 2796
s 25
= 2798 9
inj 25 8
law 2800
s 129
= 2802 1
+ 106 6
= 2804 1
subst 2805 1659 9 2532 307
= 1 2804
addS 17 1
law 2808
refl 2786
law 2810
subst 2807 2786 2798 2809 2811
subst 2803 2786 9 2806 2812
mp 2799 2801 2813
mp 36 307 2814
intro 2815
intro 2816
gen 2817
mp 2790 2797 2818
gen 2819
gen 2820
mp 41 2785 2821
intro 2822
+ 106 18
= 2824 1
+ 2402 5
= 2826 1
+ 2184 1
+ 17 106
+ 2829 1
+ 17 107
= 2830 2831
spec 2162 17 2163
spec 2832 1 2833
= 2826 13
spec 2775 5 2776
refl 19
law 2837
subst 2835 18 2184 2836 2838
subst 2827 2828 31 2834 2839
= 1 2826
+ 2402 1
+ 106 25
= 2842 2843
= 2292 2205
all 2845
spec 23 17 307
spec 2846 5 2847
spec 2844 1 2848
subst 2841 19 20 2849 2838
subst 2825 19 31 2840 2850
gen 2851
gen 2852
gen 2853
mp 35 2823 2854
intro 2855
+ 17 13
+ 129 17
= 1 2858
spec 2846 1 2847
spec 2161 5 2860
refl 26
law 2862
subst 2859 26 2857 2861 2863
= 2824 107
refl 20
law 2866
subst 2865 8 13 1693 2867
subst 2825 2857 26 2864 2868
subst 2827 20 26 2869 2849
gen 2870
gen 2871
gen 2872
mp 30 2856 2873
intro 2874
+ 18 171
+ 17 1659
= 2876 2877
imp 21 2878
all 2879
+ 8 0
+ 5 425
= 2881 2882
ind 21
+ 18 0
= 2885 1
= 18 25
= 1 427
refl 425
law 2889
subst 2888 425 1 431 2890
refl 8
law 2892
subst 2887 1 425 2891 2893
add0 8
law 2895
subst 2886 8 2882 2894 2896
mp 2883 2884 2897
+ 2402 6
= 2899 1
s 19
s 2826
= 2902 1
s 20
s 2824
= 2905 1
+ 17 9
+ 106 2483
= 2908 107
= 1 1673
subst 2910 1659 9 2532 1741
refl 2907
law 2912
subst 2909 9 1659 2911 2913
= 1 2908
addS 17 8
law 2916
subst 2915 2907 2904 2917 2913
subst 2906 2907 2877 2914 2918
= 2902 171
refl 2901
law 2921
subst 2920 19 20 307 2922
subst 2903 2904 2877 2919 2923
addS 18 1
law 2925
subst 2900 2901 2877 2924 2926
intro 2927
gen 2928
mp 2880 2898 2929
gen 2930
gen 2931
mp 24 2875 2932
intro 2933
+ 171 5
= 1659 2935
imp 14 2936
all 2937
= 425 2
ind 14
+ 0 5
= 1 2941
refl 2
law 2943
subst 2942 2 1 2389 2944
subst 2367 1 2 2945 431
mp 2939 2940 2946
= 2483 1
s 13
+ 6 17
= 1 2950
spec 11 1 307
spec 10 5 2952
refl 2935
law 2954
subst 2951 2935 2949 2953 2955
= 2483 171
refl 9
law 2958
subst 2957 8 13 307 2959
subst 2948 2949 2935 2956 2960
subst 1674 9 2935 2961 2532
intro 2962
gen 2963
mp 2938 2947 2964
gen 2965
mp 16 2934 2966
intro 2967
+ 6 171
s 1659
= 2969 2970
imp 10 2971
all 2972
+ 171 0
= 2974 426
ind 10
+ 6 0
= 2977 1
subst 1593 1 425 2891 1616
add0 171
law 2980
subst 2978 171 426 2979 2981
mp 2975 2976 2982
+ 159 6
= 2984 1
s 7
s 1675
= 2987 1
s 9
s 2483
= 2990 171
refl 2989
law 2992
subst 2991 9 1659 2911 2993
= 2987 171
refl 2986
law 2996
subst 2995 7 9 307 2997
subst 2988 2989 2970 2994 2998
addS 6 1
law 3000
subst 2985 2986 2970 2999 3001
intro 3002
gen 3003
mp 2973 2983 3004
gen 3005
mp 12 2968 3006
intro 3007
+ 0 171
= 3009 171
imp 3 3010
all 3011
+ 0 0
= 3013 0
ind 3
add0 0
law 3016
mp 3014 3015 3017
+ 0 6
= 3019 1
s 2
s 2941
= 3022 171
refl 3021
law 3024
subst 3023 2 1 307 3025
addS 0 1
law 3027
subst 3020 3021 171 3026 3028
intro 3029
gen 3030
mp 3012 3018 3031
mp 4 3008 3032"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ ((n1 * n2) = n0)))))) → ((∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ ((n1 * n2) = n0))))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))))) → False))) :=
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
