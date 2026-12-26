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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 4 11
imp 12 7
all 13
imp 14 7
+ 3 5
+ 16 11
* 5 11
= 17 18
imp 19 7
all 20
imp 21 7
imp 15 22
imp 10 23
all 24
all 25
* 11 3
v n4
= 27 28
imp 29 7
all 30
imp 31 7
v n3
= 27 33
imp 34 7
all 35
imp 36 7
= 3 1
imp 37 38
imp 32 39
all 40
= 4 33
imp 42 7
all 43
imp 44 7
* 28 11
* 33 3
+ 46 47
= 48 5
imp 49 7
all 50
imp 51 7
imp 52 7
all 53
imp 54 7
imp 55 7
imp 19 56
imp 10 57
imp 45 58
imp 41 59
all 60
all 61
all 62
v n5
= 27 64
imp 65 7
all 66
imp 67 7
imp 32 38
imp 68 69
all 70
= 4 28
imp 72 7
all 73
imp 74 7
+ 11 33
+ 76 5
* 33 5
= 77 78
s 5
+ 80 3
= 81 11
imp 82 7
all 83
imp 84 7
* 64 11
* 28 3
+ 86 87
= 88 5
imp 89 7
all 90
imp 91 7
imp 92 7
all 93
imp 94 7
imp 85 95
imp 79 96
imp 45 97
imp 75 98
imp 71 99
all 100
all 101
all 102
all 103
imp 104 7
imp 63 105
imp 106 7
imp 107 7
imp 26 108
imp 109 7"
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
s 51
+ 246 1
= 247 17
imp 248 89
all 249
imp 250 89
= 247 5
imp 252 89
all 253
imp 254 89
+ 42 5
= 256 69
imp 257 89
all 258
imp 259 89
imp 255 260
imp 251 261
all 262
all 263
+ 51 1
= 265 17
imp 266 89
all 267
imp 268 89
= 265 5
imp 270 89
all 271
imp 272 89
= 265 69
imp 274 89
all 275
imp 276 89
imp 273 277
imp 269 278
all 279
all 280
= 265 6
imp 282 89
all 283
imp 284 89
all 285
= 25 69
imp 287 89
all 288
imp 289 89
imp 273 290
all 291
all 292
= 70 5
imp 294 89
all 295
imp 296 89
imp 207 123
imp 297 298
all 299
all 300
imp 231 89
all 302
imp 303 89
imp 304 206
all 305
= 59 17
imp 307 89
all 308
imp 309 89
imp 310 310
imp 102 311
all 312
imp 313 89
imp 92 314
imp 315 89
imp 316 89
imp 102 317
imp 318 89
all 319
imp 273 212
all 321
s 127
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 17
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
imp 336 89
all 337
imp 338 89
all 339
all 340
= 7 127
imp 342 89
all 343
imp 344 89
+ 69 1
= 346 127
imp 347 89
imp 345 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 273 356
all 357
all 358
= 17 0
= 1 127
imp 360 361
= 265 127
imp 363 89
all 364
imp 365 89
* 127 1
+ 367 5
= 368 142
imp 369 89
all 370
imp 371 89
imp 372 89
imp 345 373
imp 374 89
imp 366 375
imp 376 89
imp 362 377
imp 378 89
imp 350 379
all 380
all 381
all 382
all 383
= 5 0
= 1 17
imp 385 386
= 7 17
imp 388 89
all 389
imp 390 89
+ 70 5
= 392 127
imp 393 89
all 394
imp 395 89
imp 396 89
imp 391 397
imp 398 89
imp 269 399
imp 400 89
imp 387 401
imp 402 89
imp 403 89
all 404
imp 405 89
all 406
all 407
imp 188 123
all 409
all 410
= 59 127
imp 412 89
all 413
imp 414 89
= 59 142
imp 416 89
all 417
imp 418 89
imp 415 310
imp 419 420
all 421
imp 422 89
imp 310 423
imp 424 89
imp 425 89
imp 415 426
imp 427 89
imp 419 310
imp 415 429
all 430
imp 431 89
imp 415 432
imp 433 89
imp 434 89
imp 310 435
imp 436 89
imp 428 437
all 438
all 439
all 440
= 367 17
imp 442 89
all 443
imp 444 89
= 367 18
imp 446 89
all 447
imp 448 89
= 367 5
imp 450 89
all 451
imp 452 89
imp 449 453
imp 445 454
all 455
all 456
all 457
imp 449 445
imp 453 459
all 460
all 461
all 462
+ 17 163
+ 0 367
= 464 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 297
all 473
all 474
v n5
* 476 5
+ 142 477
* 476 1
+ 127 479
= 478 480
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
+ 127 477
+ 17 479
= 488 489
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 478 489
imp 497 89
all 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 496 503
imp 487 504
all 505
all 506
all 507
all 508
* 142 5
+ 127 510
* 142 1
+ 17 512
= 511 513
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
+ 17 510
+ 127 512
= 521 522
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 520 529
all 530
all 531
all 532
= 512 127
imp 534 89
all 535
imp 536 89
imp 520 496
imp 537 538
all 539
all 540
all 541
all 542
imp 297 472
all 544
all 545
= 59 476
imp 547 89
all 548
imp 549 89
imp 550 310
imp 419 551
all 552
imp 553 89
imp 419 554
imp 555 89
imp 556 89
imp 415 557
imp 558 89
imp 415 551
all 560
imp 561 89
imp 419 562
imp 563 89
imp 564 89
imp 310 565
imp 566 89
imp 559 567
imp 487 568
all 569
all 570
all 571
all 572
imp 360 385
= 7 142
imp 575 89
all 576
imp 577 89
* 127 17
+ 579 1
= 580 142
imp 581 89
imp 578 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 366 587
imp 588 89
imp 574 589
imp 590 89
imp 350 591
all 592
all 593
all 594
all 595
imp 385 206
imp 269 353
imp 598 89
imp 597 599
imp 600 89
imp 601 89
all 602
imp 603 89
all 604
all 605
imp 215 391
all 607
all 608
s 142
+ 610 1
s 476
= 611 612
imp 613 89
all 614
imp 615 89
* 610 5
+ 617 127
= 618 476
* 610 1
+ 620 17
= 621 476
imp 622 219
imp 619 623
imp 616 624
all 625
all 626
all 627
all 628
all 629
all 630
+ 323 1
= 632 476
imp 633 89
all 634
imp 635 89
* 142 127
+ 637 17
= 638 476
imp 639 89
imp 636 640
imp 641 89
= 7 476
imp 643 89
all 644
imp 645 89
+ 510 1
= 647 476
imp 648 89
imp 646 649
imp 650 89
= 127 5
= 17 1
imp 653 89
imp 652 654
imp 655 89
imp 651 656
imp 642 657
all 658
all 659
all 660
all 661
all 662
all 663
imp 379 350
imp 591 665
imp 366 666
all 667
all 668
all 669
all 670
imp 379 347
imp 591 672
all 673
all 674
all 675
all 676
+ 142 367
= 464 678
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 403 685
all 686
all 687
all 688
= 127 0
= 5 17
imp 690 691
= 265 142
imp 693 89
all 694
imp 695 89
= 184 142
imp 697 89
all 698
imp 699 89
+ 512 17
= 701 127
imp 702 89
all 703
imp 704 89
imp 705 89
imp 700 706
imp 707 89
imp 696 708
imp 709 89
imp 692 710
imp 711 89
imp 550 429
all 713
imp 714 89
imp 415 715
imp 716 89
imp 717 89
imp 419 718
imp 719 89
imp 567 720
imp 712 721
all 722
all 723
all 724
all 725
= 25 127
imp 727 89
all 728
imp 729 89
imp 428 89
all 731
imp 732 89
imp 730 733
all 734
all 735
all 736
all 733
all 738
imp 297 453
imp 445 740
all 741
all 742
all 743
* 579 1
= 745 163
imp 746 89
all 747
imp 748 89
imp 297 749
all 750
all 751
all 752
imp 360 89
imp 749 297
imp 754 755
all 756
all 757
all 758
= 367 476
imp 760 89
all 761
imp 762 89
= 367 142
imp 764 89
all 765
imp 766 89
v n6
= 59 768
imp 769 89
all 770
imp 771 89
imp 550 419
imp 772 773
all 774
imp 775 89
imp 767 776
imp 777 89
imp 778 89
imp 763 779
imp 780 89
* 17 476
= 59 782
imp 783 89
all 784
imp 785 89
* 17 142
= 59 787
imp 788 89
all 789
imp 790 89
* 17 127
= 59 792
imp 793 89
all 794
imp 795 89
imp 791 796
imp 786 797
imp 781 798
all 799
all 800
all 801
all 802
all 803
imp 119 297
all 805
all 806
= 1 51
imp 310 808
imp 415 809
all 810
= 55 17
imp 812 89
all 813
imp 814 89
= 59 51
imp 816 89
all 817
imp 818 89
imp 310 819
imp 415 820
all 821
imp 822 89
imp 97 823
imp 824 89
imp 825 89
imp 815 826
imp 827 89
imp 811 828
all 829
all 830
= 367 69
imp 832 89
all 833
imp 834 89
imp 445 835
all 836
all 837
all 838
imp 415 808
imp 310 840
all 841
= 59 579
imp 843 89
all 844
imp 845 89
imp 846 415
imp 415 846
imp 848 89
imp 847 849
imp 850 89
imp 842 851
all 852
all 853
all 854
imp 419 808
imp 310 856
all 857
imp 846 310
imp 310 846
imp 860 89
imp 859 861
imp 862 89
imp 858 863
all 864
all 865
all 866
imp 811 842
all 868
all 869
imp 419 840
all 871
= 247 127
imp 873 89
all 874
imp 875 89
+ 510 367
= 877 17
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
imp 257 885
imp 251 886
imp 876 887
imp 872 888
all 889
all 890
all 891
= 48 5
imp 893 89
all 894
imp 895 89
imp 896 206
all 897
imp 310 119
imp 297 899
all 900
all 901
= 70 142
imp 903 89
all 904
imp 905 89
= 70 127
imp 907 89
all 908
imp 909 89
imp 419 415
imp 550 911
all 912
imp 913 89
imp 910 914
imp 915 89
imp 916 89
imp 906 917
imp 918 89
imp 720 119
imp 919 920
all 921
all 922
all 923
all 924
v n8
* 926 476
+ 927 142
v n7
= 928 929
* 926 17
+ 637 931
* 926 1
+ 510 933
+ 934 768
= 932 935
+ 17 477
* 926 937
* 929 127
+ 938 939
* 476 127
+ 1 941
* 926 942
* 929 5
+ 943 944
+ 945 768
= 940 946
imp 936 947
imp 930 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
= 128 142
imp 959 89
all 960
imp 961 89
* 768 127
* 476 17
+ 963 964
* 768 5
+ 966 479
+ 967 142
= 965 968
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 428 981
imp 962 982
all 983
all 984
all 985
all 986
all 982
all 988
all 989
+ 964 510
= 991 522
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 269 1001
imp 428 1002
all 1003
all 1004
all 1005
+ 787 477
+ 792 479
= 1007 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 487 1015
all 1016
all 1017
all 1018
all 1019
+ 161 477
+ 579 479
= 1021 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 487 1029
all 1030
all 1031
all 1032
all 1033
* 768 17
+ 1035 477
= 1036 480
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 578 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 366 1049
imp 297 1050
imp 919 1051
all 1052
all 1053
all 1054
all 1055
imp 201 89
imp 1057 219
all 1058
all 1059
+ 17 142
+ 1061 477
+ 17 127
+ 1063 479
= 1062 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 487
all 1072
all 1073
all 1074
all 1075
imp 487 1071
all 1077
all 1078
all 1079
all 1080
+ 127 17
+ 1082 510
= 1083 522
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 453
imp 453 1090
imp 1092 89
imp 1091 1093
imp 1094 89
all 1095
all 1096
all 1097
imp 550 856
all 1099
= 247 142
imp 1101 89
all 1102
imp 1103 89
+ 5 127
+ 1105 17
= 1106 579
+ 477 512
= 1108 17
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 201 1115
imp 1107 1116
imp 876 1117
imp 1104 1118
imp 1100 1119
all 1120
all 1121
all 1122
all 1123
imp 1124 89
imp 892 1125
imp 1126 89
hyp
mp 264 1128 1128
mp 892 1128 1128
mp 1124 1130 1128
intro 1131
mp 1127 1129 1132
intro 1133
intro 1134
= 55 142
imp 1136 89
all 1137
imp 1138 89
= 55 127
imp 1140 89
all 1141
imp 1142 89
imp 419 819
imp 550 1144
all 1145
imp 1146 89
imp 1143 1147
imp 1148 89
imp 1149 89
imp 1139 1150
imp 1151 89
= 55 476
imp 1153 89
all 1154
imp 1155 89
imp 550 819
imp 772 1157
all 1158
imp 1159 89
imp 1139 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
* 929 17
+ 1166 966
* 768 1
+ 127 1168
= 1167 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 646 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 696 1182
imp 97 1183
imp 1165 1184
= 70 768
imp 1186 89
all 1187
imp 1188 89
= 70 476
imp 1190 89
all 1191
imp 1192 89
= 59 929
imp 1194 89
all 1195
imp 1196 89
imp 772 415
imp 1197 1198
all 1199
imp 1200 89
imp 1193 1201
imp 1202 89
imp 1203 89
imp 1189 1204
imp 1205 89
= 265 476
imp 1207 89
all 1208
imp 1209 89
= 7 768
imp 1211 89
all 1212
imp 1213 89
+ 931 944
* 929 1
+ 127 1216
= 1215 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1214 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1210 1230
imp 297 1231
imp 1206 1232
all 1233
= 70 929
imp 1235 89
all 1236
imp 1237 89
= 59 926
imp 1239 89
all 1240
imp 1241 89
imp 1242 911
all 1243
imp 1244 89
imp 910 1245
imp 1246 89
imp 1247 89
imp 1238 1248
imp 1249 89
v n9
* 1251 17
+ 1252 477
= 1253 480
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 578 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 366 1266
imp 297 1267
imp 1250 1268
all 1269
all 1270
spec 1055 127 1128
spec 1271 17 1272
spec 1234 51 1273
spec 1185 1 1274
spec 97 127 1128
mp 1139 1128 1276
spec 97 17 1128
mp 1143 1128 1278
spec 806 1 1128
spec 805 51 1280
imp 550 808
imp 772 1282
spec 1283 1 1128
mp 550 1284 1128
mp 419 1285 1128
mp 808 1281 1286
intro 1287
intro 1288
gen 1289
mp 1146 1279 1290
intro 1291
mp 1149 1277 1292
intro 1293
mp 1152 1275 1294
spec 97 1 1128
mp 97 1295 1296
= 265 246
imp 1298 89
all 1299
imp 1300 89
imp 255 273
imp 1301 1302
imp 123 273
imp 269 1304
all 1305
spec 140 51 1128
spec 1306 246 1307
spec 1303 17 1308
= 2 51
imp 1310 89
all 1311
imp 1312 89
imp 112 285
spec 190 0 1128
spec 1314 51 1315
spec 112 51 1128
mp 1313 1316 1317
mp 1301 1309 1318
mp 876 1319 1128
mp 366 1297 1320
= 967 127
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
+ 477 1
= 1329 17
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
= 25 477
imp 1335 89
all 1336
s 477
+ 1338 1
= 1339 17
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
s 1035
+ 1345 1
= 1346 5
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
= 8 1035
imp 1352 89
all 1353
imp 1354 89
imp 1351 1355
spec 1059 512 1128
spec 1356 5 1357
= 1329 1338
imp 1359 89
all 1360
imp 1361 89
+ 1035 1
= 1363 1345
imp 1364 89
all 1365
imp 1366 89
= 1363 5
imp 1368 89
all 1369
imp 1370 89
imp 1350 1371
imp 1367 1372
+ 939 1
= 1374 17
imp 1375 89
all 1376
imp 1377 89
= 1374 5
imp 1379 89
all 1380
imp 1381 89
imp 123 1382
imp 1378 1383
all 1384
s 512
spec 140 512 1128
spec 1385 1386 1387
spec 1373 5 1388
spec 117 512 1128
mp 1362 1389 1390
mp 1343 1391 1128
mp 1333 1128 1392
intro 1393
mp 1344 1358 1394
+ 944 1168
= 1396 142
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 611 142
imp 1404 89
all 1405
imp 1406 89
spec 196 127 1128
= 611 127
imp 1409 89
all 1410
imp 1411 89
+ 612 1
= 1413 142
imp 1414 89
all 1415
imp 1416 89
= 143 5
imp 1418 89
all 1419
imp 1420 89
= 1413 5
imp 1422 89
all 1423
imp 1424 89
imp 1421 1425
imp 1417 1426
s 768
+ 1428 1
= 1429 17
imp 1430 89
all 1431
imp 1432 89
= 1429 5
imp 1434 89
all 1435
imp 1436 89
imp 123 1437
imp 1433 1438
all 1439
spec 140 323 1128
spec 1440 17 1441
spec 1427 127 1442
mp 1412 1443 1128
+ 127 768
+ 1445 1
+ 142 768
= 1446 1447
imp 1448 89
all 1449
imp 1450 89
+ 142 5
+ 1452 1
+ 476 5
= 1453 1454
imp 1455 89
all 1456
imp 1457 89
= 143 476
imp 1459 89
all 1460
imp 1461 89
imp 1458 1462
+ 1454 1
= 1464 18
imp 1465 89
all 1466
imp 1467 89
+ 476 1
= 1469 17
imp 1470 89
all 1471
imp 1472 89
imp 1468 1473
all 1474
spec 181 17 1128
spec 1475 127 1476
spec 1463 476 1477
+ 1445 476
+ 1479 1
+ 1447 476
= 1480 1481
imp 1482 89
all 1483
imp 1484 89
+ 142 929
+ 1486 5
+ 1487 1
+ 476 929
+ 1489 5
= 1488 1490
imp 1491 89
all 1492
imp 1493 89
+ 1486 1
= 1495 1489
imp 1496 89
all 1497
imp 1498 89
imp 1494 1499
+ 476 926
+ 1501 5
+ 1502 1
= 1503 18
imp 1504 89
all 1505
imp 1506 89
+ 1501 1
= 1508 17
imp 1509 89
all 1510
imp 1511 89
imp 1507 1512
all 1513
+ 127 476
+ 17 476
spec 181 1516 1128
spec 1514 1515 1517
spec 1500 142 1518
+ 1515 768
+ 1520 1
= 1521 1481
imp 1522 89
all 1523
imp 1524 89
= 1480 1520
imp 1526 89
all 1527
imp 1528 89
+ 1486 768
+ 1530 1
+ 1447 929
= 1531 1532
imp 1533 89
all 1534
imp 1535 89
+ 1532 1
= 1537 5
imp 1538 89
all 1539
imp 1540 89
= 1531 5
imp 1542 89
all 1543
imp 1544 89
imp 1541 1545
imp 1536 1546
+ 1515 142
+ 1501 929
+ 1549 1
= 1550 17
imp 1551 89
all 1552
imp 1553 89
= 1550 5
imp 1555 89
all 1556
imp 1557 89
imp 123 1558
imp 1554 1559
all 1560
+ 1061 476
+ 1516 142
spec 140 1563 1128
spec 1561 1562 1564
spec 1547 1548 1565
= 1563 1562
= 1479 1
imp 1568 1545
spec 125 1563 1128
spec 1569 1562 1570
+ 142 476
+ 17 1572
= 1 1520
+ 1515 1
+ 127 1469
= 1575 1576
+ 142 8
= 1453 1578
all 1579
spec 23 17 1128
spec 1580 142 1581
spec 1577 476 1582
refl 1562
law 1584
subst 1574 1562 1573 1583 1585
+ 476 142
+ 17 1587
+ 768 476
+ 127 1589
= 1590 128
+ 768 1
+ 1 768
= 1592 1593
spec 15 476 1128
spec 1594 142 1595
refl 1588
law 1597
subst 1591 1587 1572 1596 1598
+ 127 1592
= 1446 1600
spec 1580 476 1581
spec 1601 142 1602
subst 1568 1588 1573 1599 1603
subst 1568 1573 1562 1586 1604
mp 1567 1571 1605
mp 1529 1566 1606
* 768 476
+ 1608 1
= 1609 1481
imp 1610 89
all 1611
imp 1612 89
= 1521 1608
imp 1614 89
all 1615
imp 1616 89
* 929 768
= 1537 1618
imp 1619 89
all 1620
imp 1621 89
+ 1618 1
= 1623 5
imp 1624 89
all 1625
imp 1626 89
imp 1627 1541
imp 1622 1628
+ 1489 926
+ 1630 1
= 1631 17
imp 1632 89
all 1633
imp 1634 89
= 1631 5
imp 1636 89
all 1637
imp 1638 89
imp 123 1639
imp 1635 1640
all 1641
* 476 142
spec 140 1562 1128
spec 1642 1643 1644
spec 1629 1548 1645
+ 1035 768
+ 1647 1
= 1648 1608
imp 1649 89
all 1650
imp 1651 89
= 1521 1647
imp 1653 89
all 1654
imp 1655 89
+ 939 929
= 1537 1657
imp 1658 89
all 1659
imp 1660 89
+ 1657 1
= 1662 5
imp 1663 89
all 1664
imp 1665 89
imp 1666 1541
imp 1661 1667
+ 477 476
spec 1642 1669 1644
spec 1668 1643 1670
= 1592 768
imp 1672 89
all 1673
imp 1674 89
= 1575 1035
imp 1676 89
all 1677
imp 1678 89
+ 1447 1
= 1680 939
imp 1681 89
all 1682
imp 1683 89
+ 929 1
= 1685 5
imp 1686 89
all 1687
imp 1688 89
+ 939 5
= 1537 1690
imp 1691 89
all 1692
imp 1693 89
imp 1689 1694
imp 1684 1695
+ 1489 1
* 926 142
= 1697 1698
imp 1699 89
all 1700
imp 1701 89
+ 1489 17
+ 1703 1
+ 1698 5
= 1704 1705
imp 1706 89
all 1707
imp 1708 89
imp 123 1709
imp 1702 1710
all 1711
+ 768 926
+ 1713 1
= 1714 127
imp 1715 89
all 1716
imp 1717 89
+ 1713 17
+ 1719 1
= 1720 150
imp 1721 89
all 1722
imp 1723 89
imp 123 1724
imp 1718 1725
all 1726
all 1727
spec 159 1061 1128
spec 1728 477 1729
spec 1712 476 1730
spec 1696 476 1731
= 1575 1515
imp 1733 89
all 1734
imp 1735 89
= 1680 1447
imp 1737 89
all 1738
imp 1739 89
= 1680 5
imp 1741 89
all 1742
imp 1743 89
imp 1744 1744
imp 1740 1745
= 1697 17
imp 1747 89
all 1748
imp 1749 89
= 1697 5
imp 1751 89
all 1752
imp 1753 89
imp 123 1754
imp 1750 1755
all 1756
spec 140 1061 1128
spec 1757 1061 1758
spec 1746 477 1759
= 1061 1061
= 1515 1
imp 1762 1744
spec 125 1061 1128
spec 1763 1061 1764
refl 1061
law 1766
mp 1761 1765 1767
mp 1736 1760 1768
= 174 1035
imp 1770 89
all 1771
imp 1772 89
= 1575 150
imp 1774 89
all 1775
imp 1776 89
= 1680 148
imp 1778 89
all 1779
imp 1780 89
= 149 5
imp 1782 89
all 1783
imp 1784 89
imp 1785 1744
imp 1781 1786
spec 1757 25 1758
spec 1787 477 1788
= 1469 5
imp 1790 89
all 1791
imp 1792 89
= 128 127
imp 1794 89
all 1795
imp 1796 89
= 143 142
imp 1798 89
all 1799
imp 1800 89
= 1592 5
imp 1802 89
all 1803
imp 1804 89
= 1680 1452
imp 1806 89
all 1807
imp 1808 89
imp 1805 1809
imp 1801 1810
= 1469 476
imp 1812 89
all 1813
imp 1814 89
+ 476 17
+ 1816 1
= 1817 1454
imp 1818 89
all 1819
imp 1820 89
imp 123 1821
imp 1815 1822
all 1823
= 1592 127
imp 1825 89
all 1826
imp 1827 89
+ 768 17
+ 1829 1
= 1830 150
imp 1831 89
all 1832
imp 1833 89
imp 123 1834
imp 1828 1835
all 1836
all 1837
spec 159 17 1128
spec 1838 17 1839
spec 1824 142 1840
spec 1811 1 1841
spec 107 17 1128
mp 1797 1842 1843
= 479 5
imp 1845 89
all 1846
imp 1847 89
= 1168 5
imp 1849 89
all 1850
imp 1851 89
imp 207 1805
imp 1852 1853
spec 300 142 1128
spec 1854 1 1855
+ 148 966
+ 142 1168
= 1857 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 1848
imp 1848 1865
imp 1867 89
imp 1866 1868
+ 1816 944
+ 476 1216
= 1870 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 1852
imp 1852 1878
imp 1880 89
imp 1879 1881
imp 1882 89
* 926 5
+ 1082 1884
+ 127 933
= 1885 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
= 1216 5
imp 1894 89
all 1895
imp 1896 89
imp 1893 1897
imp 1897 1893
imp 1899 89
imp 1898 1900
imp 1901 89
all 1902
spec 1097 142 1128
spec 1903 17 1904
spec 1883 1 1905
mp 1866 1128 1128
intro 1907
intro 1908
mp 1869 1906 1909
intro 1910
dne 1911
+ 17 944
= 1913 1871
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
= 1 150
refl 25
law 1922
subst 1921 25 477 1128 1923
subst 1920 477 25 1924 1128
mp 1865 1912 1925
mp 1848 1856 1926
= 0 1
imp 1928 89
imp 273 1929
spec 204 0 1128
spec 1930 1 1931
imp 1929 273
imp 112 1933
spec 225 0 1128
spec 1934 1 1935
spec 112 1 1128
mp 112 1936 1937
= 1363 127
imp 1939 89
all 1940
imp 1941 89
= 477 17
= 1035 1
imp 1944 1382
spec 125 477 1128
spec 1945 17 1946
= 150 1
+ 17 0
add0 17
law 1950
= 150 128
subst 1952 1 0 1128 1923
subst 1948 1949 17 1951 1953
subst 1944 25 17 1954 1924
mp 1943 1947 1955
mp 1942 1128 1956
intro 1957
mp 1929 1938 1958
mp 273 1932 1959
= 1 5
refl 1
law 1962
subst 1961 1 0 1128 1963
mp 1928 1960 1964
intro 1965
mp 207 1927 1966
mp 1793 1844 1967
mp 1777 1789 1968
imp 1948 1785
spec 125 25 1128
spec 1970 477 1971
mp 1335 1972 1128
mp 1773 1969 1973
mp 1679 1769 1974
mp 1679 1732 1975
spec 107 476 1128
mp 1675 1976 1977
mp 1656 1671 1978
* 768 183
+ 1980 1
= 1981 1608
imp 1982 89
all 1983
imp 1984 89
= 1648 1980
imp 1986 89
all 1987
imp 1988 89
* 929 323
= 1662 1990
imp 1991 89
all 1992
imp 1993 89
+ 1990 1
= 1995 5
imp 1996 89
all 1997
imp 1998 89
imp 1999 1666
imp 1994 2000
+ 1698 926
+ 2002 1
= 2003 17
imp 2004 89
all 2005
imp 2006 89
= 2003 5
imp 2008 89
all 2009
imp 2010 89
imp 123 2011
imp 2007 2012
all 2013
* 476 6
spec 140 1669 1128
spec 2014 2015 2016
spec 2001 1643 2017
= 1669 2015
= 1647 1
imp 2020 1666
spec 125 1669 1128
spec 2021 2015 2022
* 5 476
+ 2024 476
= 1 1980
= 1980 1
+ 51 5
* 476 2028
+ 51 17
* 768 2030
= 2031 1
+ 476 2024
spec 1594 2024 1595
* 476 51
+ 2035 477
* 768 51
+ 2037 1035
= 2038 1
+ 476 477
+ 768 1035
= 2041 1592
* 1 768
= 1168 2043
spec 66 476 1128
spec 2044 5 2045
refl 2040
law 2047
subst 2042 477 2024 2046 2048
+ 1 1035
= 2038 2050
spec 53 476 1128
refl 2036
law 2053
subst 2051 2035 476 2052 2054
subst 2039 2040 2033 2049 2055
* 768 265
+ 2037 1168
= 2057 2058
* 929 8
+ 944 1216
= 2060 2061
all 2062
spec 74 476 1128
spec 2063 51 2064
spec 2059 5 2065
subst 2032 2036 2033 2056 2066
subst 2032 2033 2025 2034 2067
= 1980 1168
= 183 1
+ 5 51
= 25 42
spec 15 5 1128
spec 2072 51 2073
+ 17 51
= 1 2075
= 2075 1
+ 5 0
s 2078
s 1949
= 2080 208
add0 5
law 2082
refl 2079
law 2084
subst 2081 2078 5 2083 2085
addS 5 0
law 2087
subst 2077 2079 6 2086 2088
refl 2071
law 2090
subst 2076 2071 6 2089 2091
subst 2070 2071 2028 2074 2092
refl 2015
law 2094
subst 2069 6 2028 2093 2095
subst 2027 2029 2025 2068 2096
subst 2026 2015 2025 2097 2095
= 1647 1593
refl 1669
law 2100
subst 2099 477 2024 2046 2101
subst 2020 2025 2015 2098 2102
mp 2019 2023 2103
mp 1989 2018 2104
= 1609 1608
imp 2106 89
all 2107
imp 2108 89
= 1995 1618
imp 2110 89
all 2111
imp 2112 89
imp 1627 1999
imp 2113 2114
* 926 610
+ 2116 1
= 2117 17
imp 2118 89
all 2119
imp 2120 89
= 2117 5
imp 2122 89
all 2123
imp 2124 89
imp 123 2125
imp 2121 2126
all 2127
spec 140 2015 1128
spec 2128 1643 2129
spec 2115 1643 2130
= 184 476
imp 2132 89
all 2133
imp 2134 89
= 1685 929
imp 2136 89
all 2137
imp 2138 89
= 632 5
imp 2140 89
all 2141
imp 2142 89
= 1995 944
imp 2144 89
all 2145
imp 2146 89
imp 2143 2147
imp 2139 2148
+ 926 1
= 2150 926
imp 2151 89
all 2152
imp 2153 89
+ 931 1
= 2155 1884
imp 2156 89
all 2157
imp 2158 89
imp 123 2159
imp 2154 2160
all 2161
+ 1251 1
= 2163 127
imp 2164 89
all 2165
imp 2166 89
+ 1252 1
= 2168 163
imp 2169 89
all 2170
imp 2171 89
imp 123 2172
imp 2167 2173
all 2174
all 2175
spec 172 476 1128
spec 2176 476 2177
spec 2162 6 2178
spec 2149 142 2179
mp 1675 2180 1977
mp 2135 2181 1128
mp 1985 2131 2182
= 1643 1643
= 1608 1
imp 2185 1627
spec 125 1643 1128
spec 2186 1643 2187
refl 1643
law 2189
mp 2184 2188 2190
mp 2109 2183 2191
mp 1985 2105 2192
mp 1652 1979 2193
mp 1617 1646 2194
= 1643 1548
spec 2186 1548 2187
= 1 1481
refl 1548
law 2199
subst 2198 1548 1643 1128 2200
mp 2196 2197 2201
mp 1613 2195 2202
mp 1525 1607 2203
mp 1485 1519 2204
mp 1451 1478 2205
mp 962 1444 2206
mp 1407 1408 2207
intro 2208
dne 2209
mp 1403 1128 2210
intro 2211
gen 2212
mp 1337 1395 2213
intro 2214
dne 2215
mp 1328 1128 2216
intro 2217
+ 1884 1216
= 2219 476
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 939 1168
= 2227 142
imp 2228 89
all 2229
imp 2230 89
spec 2224 17 1128
+ 1035 479
= 2233 127
spec 2229 1 1128
+ 939 966
= 2236 1
+ 1035 5
= 2236 1374
refl 2233
law 2240
subst 2239 479 5 1128 2241
subst 2237 2238 127 1128 2242
mp 2234 2235 2243
intro 2244
mp 2231 2232 2245
intro 2246
mp 2226 1128 2247
intro 2248
gen 2249
mp 1847 1128 2250
intro 2251
dne 2252
intro 2253
+ 939 17
+ 2255 966
= 2256 2227
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 1848
imp 1848 2263
imp 2265 89
imp 2264 2266
+ 1698 17
+ 2268 944
+ 1698 1216
= 2269 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 1852
imp 1852 2277
imp 2279 89
imp 2278 2280
imp 2281 89
spec 1903 477 1904
spec 2282 1 2283
mp 2264 1128 1128
intro 2285
intro 2286
mp 2267 2284 2287
intro 2288
dne 2289
= 1913 2270
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
= 1 2238
refl 1329
law 2299
subst 2298 1329 17 1128 2300
= 2236 1858
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
+ 1698 944
+ 17 1216
= 2309 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 2297
+ 127 1884
+ 17 933
= 2319 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
+ 17 1884
= 2328 1886
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2327 2335
all 2336
spec 532 142 1128
spec 2337 477 2338
spec 2318 17 2339
mp 2308 2340 1128
subst 2297 17 1329 2301 2341
mp 2263 2290 2342
mp 1848 2254 2343
mp 1403 1128 2344
intro 2345
gen 2346
mp 1332 1128 2347
intro 2348
dne 2349
mp 1328 1128 2350
intro 2351
mp 1334 2218 2352
intro 2353
dne 2354
intro 2355
mp 1043 1128 1128
intro 2357
intro 2358
mp 1045 1128 2359
intro 2360
dne 2361
mp 1043 2356 2362
intro 2363
mp 578 1128 1128
intro 2365
intro 2366
mp 1045 1128 2367
intro 2368
dne 2369
mp 578 2364 2370
intro 2371
mp 1046 2372 1128
mp 1328 1128 2373
intro 2374
gen 2375
mp 1048 1321 2376
intro 2377
dne 2378
intro 2379
intro 2380
intro 2381
intro 2382
intro 2383
gen 2384
gen 2385
gen 2386
gen 2387
mp 1124 1135 2388
intro 2389
+ 0 512
= 521 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
+ 0 479
= 937 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
= 512 5
imp 2407 89
all 2408
imp 2409 89
imp 2406 2410
spec 474 17 1128
spec 2411 1 2412
+ 127 0
+ 2414 512
= 1083 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
+ 1063 477
+ 1949 479
= 2423 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 488 2399
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2431 2438
+ 1061 966
+ 1063 1168
= 2440 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
+ 142 966
= 2449 1169
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2448 2456
all 2457
+ 1061 944
+ 1063 1216
= 2459 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
+ 142 944
= 2468 1217
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2467 2475
all 2476
all 2477
spec 1075 17 1128
spec 2478 1 2479
spec 2458 0 2480
spec 2439 5 2481
+ 142 127
+ 2483 477
= 2484 489
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
= 1 1949
refl 2078
law 2493
subst 2492 2078 5 2083 2494
+ 142 479
= 937 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
refl 8
law 2504
subst 2503 8 8 2505 1128
subst 2491 5 2078 2495 2506
mp 2422 2482 2507
mp 2398 2413 2508
intro 2509
mp 1091 1128 2510
+ 142 0
+ 2512 479
= 937 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2438 2431
imp 2456 2448
all 2522
imp 2475 2467
all 2524
all 2525
spec 1080 17 1128
spec 2526 1 2527
spec 2523 0 2528
spec 2521 5 2529
imp 2410 2406
spec 545 17 1128
spec 2531 1 2532
mp 453 2533 1128
mp 2398 2530 2534
subst 2520 8 8 2505 2535
subst 2491 2078 5 2083 2536
intro 2537
mp 1092 2511 2538
intro 2539
gen 2540
gen 2541
gen 2542
mp 1098 2390 2543
intro 2544
+ 1515 966
+ 127 142
+ 2547 1168
= 2546 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
+ 1447 944
+ 1572 1216
= 2556 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
+ 1515 1035
= 2565 2548
imp 2566 89
all 2567
imp 2568 89
spec 2562 5 1128
spec 2567 1 1128
= 2565 1
+ 17 478
+ 476 1035
+ 127 2574
= 2575 1
+ 17 480
+ 127 2449
= 2578 1
* 1 476
+ 2580 1063
+ 2547 966
= 1 2582
= 2582 1
+ 1063 2580
* 5 768
+ 2547 2586
= 2587 1
+ 2580 127
+ 17 2589
+ 2586 1
+ 127 2591
+ 2586 128
= 2592 2593
+ 5 143
= 1578 2595
all 2596
spec 34 17 1128
spec 2597 2580 2598
spec 2594 127 2599
+ 127 2580
+ 17 2601
+ 142 2586
+ 127 2603
= 2604 128
+ 1 142
= 143 2606
spec 15 127 1128
spec 2607 2580 2608
refl 2602
law 2610
subst 2605 2601 2589 2609 2611
+ 2547 1
+ 127 143
= 2613 2614
spec 1580 127 1581
spec 2615 2580 2616
subst 2588 2602 2590 2612 2617
subst 2588 2590 2581 2600 2618
= 2582 2613
spec 2044 1 2045
refl 1064
law 2622
subst 2620 479 2580 2621 2623
subst 2584 2585 2581 2619 2624
subst 2583 1064 2581 2625 2623
= 2578 128
= 2449 1
= 2449 143
refl 480
law 2630
subst 2629 479 2580 2621 2631
subst 2628 2601 2589 2609 2632
refl 2577
law 2634
subst 2627 480 2589 2633 2635
subst 2579 2590 2581 2600 2636
subst 2579 2581 1064 2626 2637
= 2575 128
refl 2573
law 2640
subst 2639 478 480 1128 2641
subst 2576 2577 1064 2638 2642
+ 2024 1061
= 1 2575
+ 2024 142
+ 17 2646
* 17 768
+ 2648 1
+ 127 2649
+ 2648 128
= 2650 2651
spec 2597 2024 2598
spec 2652 142 2653
= 2574 1
+ 142 2024
+ 1 476
= 1469 2657
spec 15 142 1128
spec 2658 2024 2659
= 2574 1469
refl 478
law 2662
subst 2661 477 2024 2046 2663
subst 2655 2656 2646 2660 2664
subst 2639 478 2646 2665 2641
subst 2576 2647 2644 2654 2666
subst 2645 2573 2644 2667 2641
+ 1061 2024
+ 1515 2648
= 2670 1
+ 17 2656
+ 476 2648
+ 127 2673
= 2674 128
refl 2672
law 2676
subst 2675 2656 2646 2660 2677
spec 1577 2024 1582
subst 2671 2672 2647 2678 2679
subst 2671 2647 2644 2654 2680
= 2565 1575
refl 1062
law 2683
subst 2682 477 2024 2046 2684
subst 2572 2669 2644 2681 2685
subst 2572 2644 2573 2668 2686
subst 2572 2573 1064 2643 2687
mp 1065 2571 2688
intro 2689
mp 2569 2570 2690
intro 2691
mp 2564 1128 2692
intro 2693
gen 2694
mp 483 1128 2695
intro 2696
dne 2697
mp 2555 1128 2698
intro 2699
gen 2700
mp 486 1128 2701
intro 2702
dne 2703
intro 2704
gen 2705
gen 2706
gen 2707
gen 2708
mp 1081 2545 2709
intro 2710
+ 476 966
= 2712 1858
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
+ 768 944
= 2720 1871
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
= 2574 1858
imp 2728 89
all 2729
imp 2730 89
spec 2725 5 1128
spec 2729 1 1128
= 2573 2577
+ 1 2574
+ 1 2449
= 2735 2736
= 2574 2449
imp 2737 2738
+ 768 939
+ 1 2740
= 2741 13
= 2740 5
imp 2742 2743
all 2744
spec 46 478 1128
spec 2745 480 2746
spec 2739 17 2747
= 1 2578
subst 2749 2577 2581 2637 2635
subst 2584 2581 2577 2750 2625
subst 2572 1064 2577 2751 1128
= 1 2565
subst 2753 1062 2644 2686 2684
subst 2576 2644 1062 2754 2667
subst 2576 1062 2577 2752 2755
mp 2734 2748 2756
mp 481 2733 2757
intro 2758
mp 2731 2732 2759
intro 2760
mp 2727 1128 2761
intro 2762
gen 2763
mp 1067 1128 2764
intro 2765
dne 2766
mp 2719 1128 2767
intro 2768
gen 2769
mp 1070 1128 2770
intro 2771
dne 2772
intro 2773
gen 2774
gen 2775
gen 2776
gen 2777
mp 1076 2711 2778
intro 2779
imp 219 89
spec 608 1 1128
spec 607 5 2782
mp 2781 2783 1128
mp 201 1128 2784
intro 2785
dne 2786
intro 2787
gen 2788
gen 2789
mp 1060 2780 2790
intro 2791
= 1167 1858
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 646 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
+ 476 1168
= 1167 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 772 310
imp 1197 2816
all 2817
imp 2818 89
imp 550 2819
imp 2820 89
imp 2821 89
imp 772 2822
imp 2823 89
all 1225
imp 2825 89
imp 1210 2826
imp 2824 2827
imp 1242 420
all 2829
imp 2830 89
imp 310 2831
imp 2832 89
imp 2833 89
imp 1197 2834
imp 2835 89
+ 1252 510
= 2837 522
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 269 2847
imp 2836 2848
all 2849
spec 1005 142 1128
spec 2850 127 2851
spec 2828 17 2852
mp 781 2853 1128
mp 696 2854 1128
= 1215 1871
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 1214 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
= 476 0
* 5 17
= 1 2870
imp 2869 2871
= 265 768
imp 2873 89
all 2874
imp 2875 89
+ 1168 5
= 2877 792
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 1214 2882
imp 2883 89
imp 2876 2884
imp 2885 89
imp 2872 2886
imp 2887 89
imp 2888 89
all 2889
= 1 792
imp 385 2891
* 127 142
= 392 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 391 2898
imp 2899 89
imp 269 2900
imp 2901 89
imp 2892 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
spec 407 64 1128
spec 2907 142 2908
= 7 929
imp 2910 89
all 2911
imp 2912 89
+ 1252 1884
+ 768 933
= 2914 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2913 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
spec 2926 1 1128
mp 2885 1128 1128
intro 2930
intro 2931
mp 2887 1128 2932
intro 2933
dne 2934
mp 2876 2935 1128
mp 1214 1128 1128
intro 2937
intro 2938
mp 2883 2936 2939
intro 2940
dne 2941
mp 1214 1128 2942
* 926 2893
+ 2944 944
= 2945 1871
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
+ 2944 1216
= 1215 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
* 1251 127
+ 2961 1884
* 142 476
* 1251 2963
+ 2964 933
= 2962 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
+ 2964 1884
= 2973 2320
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
= 2962 2320
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2980 2987
imp 2972 2988
v n10
* 2990 142
* 1251 5
+ 2991 2992
* 1251 1
+ 127 2994
= 2993 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
+ 127 2992
+ 17 2994
= 3003 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 2993 3004
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3011 3018
imp 3002 3019
all 3020
* 768 2870
* 2990 5
+ 142 3023
* 2990 1
+ 127 3025
= 3024 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
+ 127 3023
+ 17 3025
= 3034 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 3024 3035
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3042 3049
imp 3033 3050
all 3051
all 3052
spec 508 476 1128
spec 3053 1168 3054
spec 3021 3022 3055
spec 2989 127 3056
+ 2893 1216
= 1913 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
+ 2963 933
= 2319 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
+ 792 1884
* 17 2963
+ 3075 933
= 3074 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3073 3083
+ 142 2992
= 3085 2995
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
+ 787 2992
+ 792 2994
= 3093 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3092 3101
all 3102
+ 787 3023
+ 792 3025
= 3104 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3033 3112
all 3113
all 3114
spec 1019 476 1128
spec 3115 1 3116
spec 3103 2870 3117
spec 3084 768 3118
= 768 0
imp 3120 2891
= 265 929
imp 3122 89
all 3123
imp 3124 89
+ 1216 5
= 3126 2893
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 2913 3131
imp 3132 89
imp 3125 3133
imp 3134 89
imp 3121 3135
imp 3136 89
= 2328 3066
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3137 3144
= 1 2893
imp 385 3146
= 392 2963
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 391 3152
imp 3153 89
imp 269 3154
imp 3155 89
imp 3147 3156
imp 3157 89
* 476 768
+ 3159 367
= 464 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3158 3167
all 3168
spec 688 2870 1128
spec 3169 476 3170
spec 3145 1 3171
mp 2888 3172 1128
mp 3065 3119 3173
mp 2960 3057 3174
* 929 476
+ 3176 933
= 2328 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
* 966 17
* 1166 127
= 3186 1
* 5 2648
* 929 792
= 1 3189
= 3189 1
* 5 1035
* 17 939
= 3193 70
* 1 929
= 1216 3195
spec 66 768 1128
spec 3196 17 3197
refl 3192
law 3199
subst 3194 1035 2648 3198 3200
* 2586 17
* 17 929
* 3203 1
* 17 1216
= 3204 3205
* 163 1
* 127 59
= 3207 3208
all 3209
spec 86 5 1128
spec 3210 768 3211
spec 3206 17 3212
* 1 127
= 3186 3214
spec 3196 5 3197
refl 3185
law 3217
subst 3215 966 2586 3216 3218
= 1 3186
* 1166 1
* 929 70
= 3221 3222
* 1884 1
* 926 59
= 3224 3225
all 3226
spec 86 768 1128
spec 3227 5 3228
spec 3223 17 3229
subst 3220 3185 3022 3230 3218
subst 3191 3185 3202 3219 3231
subst 3191 3202 3192 3213 3232
subst 3191 3192 3188 3201 3233
refl 3022
law 3235
subst 3190 3022 3188 3234 3236
* 3203 127
= 3238 1
subst 3239 3192 3188 3201 3213
subst 3187 3202 3188 3240 3219
subst 3187 3188 3022 3237 3241
* 926 127
+ 3243 944
+ 768 1216
= 3244 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
* 1251 142
+ 3253 1884
+ 929 933
= 3254 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
* 3253 17
+ 3263 1884
+ 1166 933
= 3264 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3262 3272
* 2990 476
+ 3274 2992
= 3275 2995
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
* 3274 17
+ 3283 2992
+ 579 2994
= 3284 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3282 3292
all 3293
+ 161 3023
+ 579 3025
= 3295 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3033 3303
all 3304
all 3305
spec 1033 476 1128
spec 3306 966 3307
spec 3294 142 3308
spec 3273 17 3309
mp 3252 3310 1128
subst 3184 3185 3022 3242 3311
subst 2980 161 127 1128 3312
mp 2952 3175 3313
mp 2862 2943 3314
intro 3315
mp 2865 2929 3316
intro 3317
mp 2928 1128 3318
intro 3319
gen 3320
mp 2890 2909 3321
intro 3322
dne 3323
mp 2868 1128 3324
intro 3325
gen 3326
mp 2815 2855 3327
intro 3328
dne 3329
mp 2805 1128 3330
intro 3331
gen 3332
mp 296 1128 3333
intro 3334
dne 3335
intro 3336
intro 3337
intro 3338
gen 3339
gen 3340
gen 3341
gen 3342
mp 1056 2792 3343
intro 3344
+ 941 966
+ 637 1168
= 3346 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
* 768 142
+ 3355 944
+ 1643 1216
= 3356 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
* 768 579
+ 941 3365
= 3366 3347
imp 3367 89
all 3368
imp 3369 89
spec 3362 69 1128
* 476 69
+ 161 3372
* 476 70
+ 579 3374
= 3373 3375
spec 3368 70 1128
= 3366 1
* 478 17
* 2574 127
= 3380 1
* 480 17
* 2449 127
= 3383 1
* 1 782
+ 3385 792
* 768 163
+ 637 3387
= 1 3388
= 3388 1
+ 792 3385
+ 2893 1
+ 1 2893
= 3392 3393
spec 15 792 1128
spec 3394 3385 3395
+ 792 3374
+ 2893 3387
= 3398 3392
= 3387 1
* 1 17
* 476 3401
* 5 127
* 768 3403
= 3404 1
* 1 964
* 5 963
= 3407 59
spec 2044 17 2045
refl 3406
law 3410
subst 3408 964 782 3409 3411
* 2580 17
* 2586 1
* 5 1168
= 3414 3415
spec 86 1 1128
spec 85 476 3417
spec 3416 17 3418
* 479 17
* 966 127
= 3421 3214
refl 3420
law 3423
subst 3422 479 2580 2621 3424
= 1 3421
* 966 1
* 768 59
= 3427 3428
* 944 1
* 929 59
= 3430 3431
all 3432
spec 86 476 1128
spec 3433 1 3434
spec 3429 17 3435
subst 3426 3420 3402 3436 3424
subst 3405 3420 3413 3425 3437
subst 3405 3413 3406 3419 3438
subst 3405 3406 3385 3412 3439
= 3387 1168
= 367 3214
spec 66 17 1128
spec 3442 1 3443
refl 3374
law 3445
subst 3441 70 3401 3444 3446
subst 3400 3402 3385 3440 3447
refl 3397
law 3449
subst 3399 3374 3385 3448 3450
+ 1 3387
= 3388 3452
* 1 142
= 512 3454
spec 66 127 1128
spec 3455 17 3456
refl 3375
law 3458
subst 3453 579 792 3457 3459
subst 3390 3397 3391 3451 3460
subst 3390 3391 3386 3396 3461
subst 3389 3375 3386 3462 3459
* 2589 17
+ 2586 142
* 3465 127
= 3466 1
+ 3413 579
* 2586 127
+ 3469 637
= 3470 1
+ 3385 579
* 127 768
* 5 3473
+ 3474 637
+ 3474 1
= 3475 3476
refl 3472
law 3478
subst 3477 579 792 3457 3479
+ 1 637
= 3470 3481
= 3469 1
subst 3483 3406 3385 3412 3419
refl 3468
law 3485
subst 3482 3413 3385 3484 3486
subst 3471 3472 3386 3480 3487
* 3465 1
+ 3414 512
= 3489 3490
+ 3203 5
* 3492 1
+ 3204 59
= 3493 3494
all 3495
spec 80 2580 1128
spec 3496 127 3497
spec 3491 17 3498
subst 3467 3468 3386 3488 3499
= 3383 3214
refl 3382
law 3502
subst 3501 480 2589 2633 3503
subst 3384 3464 3386 3500 3504
subst 3384 3386 3375 3463 3505
= 3380 3214
refl 3379
law 3508
subst 3507 478 480 1128 3509
subst 3381 3382 3375 3506 3510
* 5 782
+ 3512 787
= 1 3380
* 2646 17
+ 2648 476
* 3516 127
= 3517 1
* 2024 17
+ 3519 161
* 2648 127
+ 3521 941
= 3522 1
+ 3512 161
* 17 3473
+ 3525 941
+ 3525 1
= 3526 3527
= 479 2580
spec 66 142 1128
spec 3529 17 3530
refl 3524
law 3532
subst 3528 161 787 3531 3533
= 3522 942
= 3521 1
* 5 964
* 17 963
= 3538 70
refl 3537
law 3540
subst 3539 964 782 3409 3541
* 2648 1
* 17 1168
= 3543 3544
spec 3210 476 3211
spec 3545 17 3546
subst 3536 3537 3512 3542 3547
refl 3520
law 3549
subst 3535 3519 3512 3548 3550
subst 3523 3524 3513 3534 3551
* 3516 1
+ 3543 479
= 3553 3554
* 127 929
+ 3556 5
* 3557 1
* 3556 1
+ 3559 59
= 3558 3560
all 3561
spec 80 2024 1128
spec 3562 142 3563
spec 3555 17 3564
subst 3518 3520 3513 3552 3565
subst 3507 478 2646 2665 3509
subst 3381 3515 3513 3566 3567
subst 3514 3379 3513 3568 3509
+ 787 3512
* 127 476
+ 3571 1
+ 1 3571
= 3572 3573
spec 15 787 1128
spec 3574 3512 3575
+ 787 3372
+ 3571 3365
= 3578 3572
= 3365 1
* 476 2870
* 768 792
= 3582 1
* 477 17
* 1035 127
= 3585 3214
refl 3584
law 3587
subst 3586 477 2024 2046 3588
= 1 3585
* 1035 1
* 768 70
= 3591 3592
spec 3433 5 3434
spec 3593 17 3594
subst 3590 3584 3581 3595 3588
subst 3583 3584 3519 3589 3596
subst 3583 3519 3537 3547 3597
subst 3583 3537 3512 3542 3598
= 3365 1168
spec 3442 5 3443
refl 3372
law 3602
subst 3600 69 2870 3601 3603
subst 3580 3581 3512 3599 3604
refl 3577
law 3606
subst 3579 3372 3512 3605 3607
+ 1 3365
= 3366 3609
refl 3373
law 3611
subst 3610 161 787 3531 3612
subst 3378 3577 3570 3608 3613
subst 3378 3570 3513 3576 3614
subst 3378 3513 3379 3569 3615
subst 3378 3379 3375 3511 3616
mp 3376 3377 3617
intro 3618
mp 3370 3371 3619
intro 3620
mp 3364 1128 3621
intro 3622
gen 3623
mp 483 1128 3624
intro 3625
dne 3626
mp 3354 1128 3627
intro 3628
gen 3629
mp 486 1128 3630
intro 3631
dne 3632
intro 3633
gen 3634
gen 3635
gen 3636
gen 3637
mp 1034 3345 3638
intro 3639
+ 3571 966
+ 2893 1168
= 3641 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
* 142 768
+ 3650 944
+ 2963 1216
= 3651 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 3578 3642
imp 3660 89
all 3661
imp 3662 89
spec 3657 69 1128
= 3577 3397
spec 3661 70 1128
= 3578 1
* 17 478
* 127 2574
= 3669 1
* 17 480
* 127 2449
= 3672 1
= 1 3398
= 3398 1
subst 3675 3391 3386 3396 3451
subst 3674 3397 3386 3676 3450
* 17 2589
* 127 3465
= 3679 1
* 17 2580
+ 3681 792
* 127 2586
+ 3683 2893
= 3684 3393
= 3683 1
* 3401 476
* 3403 1
* 5 367
= 3688 3689
spec 85 17 3417
spec 3690 476 3691
* 70 476
* 163 768
= 3694 2043
refl 3693
law 3696
subst 3695 70 3401 3444 3697
= 1 3694
* 510 1
* 142 59
= 3700 3701
all 3702
spec 86 17 1128
spec 3703 1 3704
spec 3209 476 3705
subst 3699 3693 3681 3706 3697
subst 3686 3693 3687 3698 3707
subst 3686 3687 3385 3692 3708
refl 3682
law 3710
subst 3685 3681 3385 3709 3711
* 127 2591
+ 3683 367
= 3713 3714
* 142 8
+ 510 512
= 3716 3717
all 3718
spec 74 17 1128
spec 3719 2580 3720
spec 3715 127 3721
subst 3680 3682 3386 3712 3722
= 3672 367
refl 3671
law 3725
subst 3724 480 2589 2633 3726
subst 3673 3678 3386 3723 3727
subst 3673 3386 3397 3677 3728
= 3669 367
refl 3668
law 3731
subst 3730 478 480 1128 3732
subst 3670 3671 3397 3729 3733
= 1 3669
* 17 2646
* 127 3516
= 3737 1
* 17 2024
+ 3739 787
* 127 2648
+ 3741 3571
= 3742 3573
= 3741 1
* 2870 476
* 792 1
* 17 367
= 3746 3747
spec 3210 17 3211
spec 3748 476 3749
* 69 476
* 579 768
= 3752 2043
refl 3751
law 3754
subst 3753 69 2870 3601 3755
= 1 3752
* 127 70
= 745 3758
spec 3703 5 3704
spec 3759 476 3760
subst 3757 3751 3739 3761 3755
subst 3744 3751 3745 3756 3762
subst 3744 3745 3512 3750 3763
refl 3740
law 3765
subst 3743 3739 3512 3764 3766
* 127 2649
+ 3741 367
= 3768 3769
spec 3719 2024 3720
spec 3770 142 3771
subst 3738 3740 3513 3767 3772
subst 3730 478 2646 2665 3732
subst 3670 3736 3513 3773 3774
subst 3735 3668 3513 3775 3732
subst 3667 3570 3513 3576 3608
subst 3667 3513 3668 3776 3777
subst 3667 3668 3397 3734 3778
mp 3665 3666 3779
intro 3780
mp 3663 3664 3781
intro 3782
mp 3659 1128 3783
intro 3784
gen 3785
mp 483 1128 3786
intro 3787
dne 3788
mp 3649 1128 3789
intro 3790
gen 3791
mp 486 1128 3792
intro 3793
dne 3794
intro 3795
gen 3796
gen 3797
gen 3798
gen 3799
mp 1020 3640 3800
intro 3801
+ 939 1035
+ 1396 142
= 3803 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 720 3817
imp 772 420
all 3819
imp 3820 89
imp 310 3821
imp 3822 89
imp 3823 89
imp 550 3824
imp 3825 89
+ 3243 964
+ 1884 479
+ 3828 142
= 3827 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3826 3842
all 3843
spec 989 17 1128
spec 3844 5 3845
spec 3818 1 3846
mp 428 3847 1128
= 1036 2496
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 2815 89
= 1215 3245
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
= 2914 3255
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 768 208
imp 3880 89
all 3881
spec 321 476 1128
mp 2876 3883 1128
* 2990 17
+ 3885 2992
+ 926 2994
= 3886 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
+ 768 787
* 1251 3898
+ 3899 1884
= 3900 3255
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
+ 142 3401
spec 3895 3908 1128
+ 476 3403
* 926 3910
* 929 142
+ 3911 3912
= 3913 3245
imp 3914 89
all 3915
imp 3916 89
spec 3905 127 1128
* 929 3908
+ 3919 963
+ 1166 5
* 768 3921
+ 476 3922
= 3920 3923
spec 3915 3921 1128
= 3913 1
+ 3912 963
* 1216 17
+ 3927 3928
+ 927 3912
* 1884 127
+ 3930 3931
= 3932 1
+ 1167 476
+ 3934 3928
+ 3243 3401
+ 3936 768
+ 3937 3931
+ 3243 17
* 1 3939
+ 768 3940
= 3938 3941
= 1 929
refl 768
law 3944
subst 3943 768 208 1128 3945
* 6 17
+ 3243 3947
+ 3948 768
+ 3949 3931
= 3950 1
* 1 3203
+ 3203 476
+ 5 3953
+ 3952 3954
+ 64 3955
* 208 3921
+ 476 3957
* 6 3939
+ 768 3959
= 1 3960
= 3960 1
+ 5 3203
+ 3952 3963
+ 64 3964
+ 476 3965
* 127 926
* 5 3967
+ 17 3967
+ 3968 3969
+ 2870 3970
+ 768 3971
= 3972 1
+ 476 3964
+ 64 3974
+ 768 3970
+ 2870 3976
+ 2870 1
= 3977 3978
= 3976 1
+ 476 3963
+ 3952 3981
+ 768 3969
+ 3968 3983
+ 3968 1
= 3984 3985
= 3983 1
+ 476 3203
+ 5 3988
+ 768 3967
+ 17 3990
= 3991 25
spec 1594 3203 1595
refl 3989
law 3994
subst 3992 3988 3953 3993 3995
+ 768 25
+ 17 1592
= 3997 3998
+ 929 8
+ 5 1685
= 4000 4001
all 4002
spec 34 476 1128
spec 4003 5 4004
spec 3999 3203 4005
subst 3987 3989 3954 3996 4006
refl 3982
law 4008
subst 3986 3981 3954 4007 4009
+ 768 3985
+ 3968 1592
= 4011 4012
spec 4003 3952 4004
spec 4013 3963 4014
subst 3980 3982 3955 4010 4015
refl 3975
law 4017
subst 3979 3974 3955 4016 4018
+ 768 3978
+ 2870 1592
= 4020 4021
spec 4003 64 4004
spec 4022 3964 4023
subst 3973 3975 3956 4019 4024
= 3960 1592
= 3959 1
* 265 3963
* 2028 3969
= 4029 1
+ 64 3952
+ 3963 4031
+ 2870 3968
+ 3969 4033
= 4034 1
+ 3952 3203
+ 64 4036
+ 5 4037
+ 3968 3967
+ 2870 4039
+ 17 4040
= 4041 1
+ 5 4036
+ 64 4043
+ 17 4039
+ 2870 4045
= 4046 3978
+ 17 3985
+ 3968 25
= 4048 4049
+ 127 8
+ 5 128
= 4051 4052
all 4053
spec 34 5 1128
spec 4054 3952 4055
spec 4050 3203 4056
refl 4044
law 4058
subst 4047 4043 3964 4057 4059
+ 17 3978
+ 2870 25
= 4061 4062
spec 4054 64 4055
spec 4063 4036 4064
subst 4042 4044 3965 4060 4065
+ 3203 4031
+ 5 4067
+ 3967 4033
+ 17 4069
= 4070 25
= 4069 1
+ 3203 3952
+ 64 4073
+ 3967 3968
+ 2870 4075
= 4076 3978
+ 3967 1
+ 1 3967
= 4078 4079
spec 15 3203 1128
spec 4080 3952 4081
refl 4074
law 4083
subst 4077 4073 4036 4082 4084
+ 3967 3978
+ 2870 4078
= 4086 4087
* 142 1251
+ 4089 8
+ 4089 1
+ 5 4091
= 4090 4092
all 4093
spec 34 3203 1128
spec 4094 64 4095
spec 4088 3952 4096
subst 4072 4074 4037 4085 4097
refl 4068
law 4099
subst 4071 4067 4037 4098 4100
+ 3969 1
+ 17 4078
= 4102 4103
= 174 4051
all 4105
spec 23 5 1128
spec 4106 3203 4107
spec 4104 4031 4108
subst 4035 4068 4038 4101 4109
subst 4035 4038 3965 4066 4110
* 51 3963
* 1 3963
+ 4112 4113
* 51 3969
* 5 3969
+ 4115 4116
= 4117 1
+ 3963 4113
+ 3969 4116
= 4120 4102
* 5 25
+ 2870 59
= 4122 4123
spec 74 1 1128
spec 73 5 4125
spec 4124 3203 4126
refl 4119
law 4128
subst 4121 4113 4031 4127 4129
+ 1 4116
= 4117 4131
= 4115 1
* 51 5
* 51 3203
+ 4134 4135
* 51 17
* 51 3967
+ 4137 4138
= 4139 1
+ 5 4135
+ 17 4138
= 4142 25
spec 56 3203 1128
refl 4141
law 4145
subst 4143 4135 3203 4144 4146
+ 1 4138
= 4139 4148
spec 56 5 1128
refl 4136
law 4151
subst 4149 4134 5 4150 4152
subst 4140 4141 3963 4147 4153
* 51 25
+ 4137 55
= 4155 4156
* 51 8
+ 4134 55
= 4158 4159
all 4160
spec 74 51 1128
spec 4161 5 4162
spec 4157 3203 4163
subst 4133 4136 3963 4154 4164
refl 4114
law 4166
subst 4132 4112 3963 4165 4167
subst 4118 4119 4032 4130 4168
* 2028 1
+ 55 59
= 4170 4171
all 4172
spec 80 51 1128
spec 4173 1 4174
spec 4172 3963 4175
subst 4030 4114 4032 4169 4176
subst 4030 4032 3965 4111 4177
* 265 3921
* 2028 3939
= 4180 4170
= 3939 1
spec 4080 5 4081
= 3939 42
* 1 926
= 933 4185
spec 66 929 1128
spec 4186 17 4187
refl 3921
law 4189
subst 4184 1166 3203 4188 4190
subst 4182 3492 3963 4183 4191
refl 4179
law 4193
subst 4181 3921 3963 4192 4194
= 3959 3940
= 6 1
+ 1 51
spec 15 1 1128
spec 14 51 4199
= 1 2071
= 2071 1
+ 1 0
s 4203
= 2079 208
add0 1
law 4206
refl 4204
law 4208
subst 4205 4203 1 4207 4209
addS 1 0
law 4211
subst 4202 4204 208 4210 4212
refl 4198
law 4214
subst 4201 4198 208 4213 4215
subst 4197 4198 265 4200 4216
refl 3957
law 4218
subst 4196 208 265 4217 4219
subst 4027 4179 4028 4195 4220
subst 4027 4028 3965 4178 4221
refl 3958
law 4223
subst 4026 3957 3965 4222 4224
subst 3962 3966 3956 4025 4225
subst 3961 3958 3956 4226 4224
+ 64 3954
+ 4228 3952
+ 3967 768
+ 17 4230
+ 2870 4231
+ 4232 3968
= 4233 1
+ 3954 3952
+ 64 4235
+ 4231 3968
+ 2870 4237
= 4238 3978
= 4237 1
+ 3952 3953
+ 5 4241
spec 4050 3953 4056
+ 3953 3952
+ 5 4244
+ 4230 3968
+ 17 4246
= 4247 25
= 4246 1
+ 3952 476
+ 3203 4250
+ 3967 3985
+ 3968 4078
= 4252 4253
spec 4094 3952 4095
spec 4254 476 4255
+ 476 3952
+ 3203 4257
+ 768 3968
+ 3967 4259
= 4260 4078
spec 1594 3952 1595
refl 4258
law 4263
subst 4261 4257 4250 4262 4264
+ 4230 1
+ 3967 1592
= 4266 4267
+ 4089 5
+ 4269 1
= 4270 4090
all 4271
spec 23 3203 1128
spec 4272 476 4273
spec 4268 3952 4274
subst 4249 4258 4251 4265 4275
subst 4249 4251 4241 4256 4276
refl 4245
law 4278
subst 4248 4244 4241 4277 4279
+ 4231 1
+ 17 4266
= 4281 4282
spec 4106 3953 4107
spec 4283 3952 4284
subst 4240 4245 4242 4280 4285
subst 4240 4242 3955 4243 4286
refl 4236
law 4288
subst 4239 4235 3955 4287 4289
+ 4232 1
+ 2870 4281
= 4291 4292
+ 792 5
+ 4294 1
+ 792 8
= 4295 4296
all 4297
spec 23 64 1128
spec 4298 3954 4299
spec 4293 3952 4300
subst 4234 4236 3956 4290 4301
+ 4228 3928
+ 4232 3931
= 4304 4291
= 3931 1
* 3195 17
* 5 926
* 4308 127
= 4309 1
* 1 1166
* 5 3243
= 4312 59
refl 4311
law 4314
subst 4313 1166 3203 4188 4315
* 4308 1
* 5 933
= 4317 4318
spec 85 929 3417
spec 4319 17 4320
subst 4310 4311 3952 4316 4321
= 3931 3214
spec 4186 1 4187
refl 3928
law 4325
subst 4323 1216 3195 4324 4326
subst 4306 4307 3952 4322 4327
refl 4303
law 4329
subst 4305 3928 3952 4328 4330
+ 1 3931
= 3950 4332
* 208 5
+ 1166 4334
+ 4335 476
= 3949 1
+ 64 3963
+ 4338 476
+ 2870 3969
+ 4340 768
= 4341 1
+ 3963 476
+ 64 4343
+ 3969 768
+ 2870 4345
= 4346 3978
spec 4104 476 4108
refl 4344
law 4349
subst 4347 4343 3954 4348 4350
+ 4340 1
+ 2870 4102
= 4352 4353
spec 4298 3963 4299
spec 4354 476 4355
subst 4342 4344 4228 4351 4356
= 3949 1593
= 3948 1
+ 64 5
+ 3203 4360
+ 2870 17
+ 3967 4362
= 4363 1
+ 64 3492
+ 3967 17
+ 2870 4366
= 4367 3978
refl 4365
law 4369
subst 4368 3492 3963 4183 4370
spec 4088 5 4096
subst 4364 4365 4338 4371 4372
+ 3203 4334
+ 3967 3947
= 4375 4078
= 3947 1
* 265 5
* 2028 17
= 4379 1
+ 5 64
spec 2072 64 2073
+ 4134 64
+ 4137 2870
+ 1 2870
= 4384 4385
refl 4383
law 4387
subst 4386 4134 5 4150 4388
spec 4172 5 4175
subst 4380 4383 4381 4389 4390
subst 4380 4381 4360 4382 4391
= 3947 3401
refl 4334
law 4394
subst 4393 208 265 4217 4395
subst 4377 4378 4360 4392 4396
refl 4374
law 4398
subst 4376 4334 4360 4397 4399
+ 1 3947
= 3948 4401
refl 4335
law 4403
subst 4402 1166 3203 4188 4404
subst 4359 4374 4361 4400 4405
subst 4359 4361 4338 4373 4406
refl 4336
law 4408
subst 4358 4335 4338 4407 4409
subst 4337 4339 4228 4357 4410
+ 4336 3928
refl 4412
law 4413
subst 4333 4336 4228 4411 4414
subst 3951 4303 4229 4331 4415
subst 3951 4229 3956 4302 4416
subst 3951 3956 3958 4227 4417
subst 3942 208 768 3946 4418
= 3932 4332
refl 3929
law 4421
subst 4420 3927 3934 1128 4422
subst 3933 3935 3923 4419 4423
* 142 929
+ 3473 4425
+ 3952 4426
= 1 3932
+ 4426 3952
* 476 926
+ 4425 4430
+ 4431 3968
= 4432 1
+ 3952 4425
+ 3473 4434
+ 4425 3985
+ 4425 1
+ 3968 4437
= 4436 4438
+ 4430 8
+ 4430 1
+ 5 4441
= 4440 4442
all 4443
spec 34 3473 1128
spec 4444 3952 4445
spec 4439 4425 4446
+ 4425 3952
+ 3473 4448
+ 4430 3968
+ 4425 4450
= 4451 4437
+ 1 4430
= 4441 4453
spec 15 4425 1128
spec 4454 3952 4455
refl 4449
law 4457
subst 4452 4448 4434 4456 4458
+ 4431 1
+ 4425 4441
= 4460 4461
+ 4430 5
+ 4463 1
= 4464 4440
all 4465
spec 23 3473 1128
spec 4466 4425 4467
spec 4462 3952 4468
subst 4433 4449 4435 4459 4469
subst 4433 4435 4427 4447 4470
+ 4426 3928
+ 4431 3931
= 4473 4460
refl 4472
law 4475
subst 4474 3928 3952 4328 4476
= 3930 1
+ 4425 3473
spec 4454 3473 4455
+ 4425 963
+ 4430 3912
= 4482 4441
spec 3196 127 3197
refl 4481
law 4485
subst 4483 963 3473 4484 4486
+ 1 3912
= 3930 4488
spec 4186 142 4187
refl 3927
law 4491
subst 4489 3912 4425 4490 4492
subst 4478 4481 4479 4487 4493
subst 4478 4479 4426 4480 4494
subst 4420 3927 4426 4495 4422
subst 3933 4472 4429 4477 4496
subst 3933 4429 4427 4471 4497
subst 4428 3929 4427 4498 4422
+ 4434 3473
+ 3968 4430
+ 4501 4425
= 4502 1
+ 3952 4479
+ 4430 4425
+ 3968 4505
= 4506 3985
refl 4504
law 4508
subst 4507 4479 4426 4480 4509
+ 4501 1
+ 3968 4441
= 4511 4512
* 17 4089
+ 4514 5
+ 4515 1
+ 4514 8
= 4516 4517
all 4518
spec 23 3952 1128
spec 4519 4425 4520
spec 4513 3473 4521
subst 4503 4504 4427 4510 4522
+ 4434 963
+ 4501 3912
= 4525 4511
refl 4524
law 4527
subst 4526 963 3473 4484 4528
= 3913 4488
= 3911 1
+ 3401 142
* 929 4532
+ 3403 476
* 926 4534
= 4535 1
* 929 3401
+ 4537 3912
* 926 3403
+ 4539 927
= 4540 1
+ 3952 3912
+ 3968 927
= 4543 3985
refl 4542
law 4545
subst 4544 3912 4425 4490 4546
+ 1 927
= 4540 4548
= 4539 1
= 1 3931
* 2992 1
* 1251 59
= 4552 4553
all 4554
spec 86 929 1128
spec 4555 1 4556
spec 3226 17 4557
subst 4551 3928 4537 4558 4326
subst 4550 3928 4307 4327 4559
subst 4550 4307 4311 4321 4560
subst 4550 4311 3952 4316 4561
refl 4538
law 4563
subst 4549 4537 3952 4562 4564
subst 4541 4542 4434 4547 4565
+ 3403 1
* 926 4567
+ 4539 933
= 4568 4569
* 1251 8
+ 2992 2994
= 4571 4572
all 4573
spec 74 929 1128
spec 4574 3401 4575
spec 4570 142 4576
subst 4536 4538 4434 4566 4577
= 3911 933
spec 2658 3401 2659
refl 3919
law 4581
subst 4579 3908 4532 4580 4582
subst 4531 4533 4434 4578 4583
refl 3920
law 4585
subst 4530 3919 4434 4584 4586
subst 3926 4524 4500 4529 4587
subst 3926 4500 4427 4523 4588
subst 3926 4427 3929 4499 4589
subst 3926 3929 3923 4424 4590
mp 3924 3925 4591
intro 4592
mp 3917 3918 4593
intro 4594
mp 3907 3909 4595
intro 4596
mp 3897 1128 4597
intro 4598
gen 4599
mp 3882 3884 4600
intro 4601
dne 4602
mp 3879 1128 4603
intro 4604
gen 4605
mp 971 1128 4606
intro 4607
dne 4608
mp 3869 1128 4609
intro 4610
gen 4611
mp 974 1128 4612
intro 4613
dne 4614
mp 3859 1128 4615
intro 4616
gen 4617
mp 977 1128 4618
intro 4619
dne 4620
mp 3858 1128 4621
intro 4622
gen 4623
mp 980 3848 4624
intro 4625
dne 4626
intro 4627
intro 4628
gen 4629
gen 4630
gen 4631
mp 1006 3802 4632
intro 4633
imp 1801 3818
imp 1815 3843
all 4636
= 128 768
imp 4638 89
all 4639
imp 4640 89
imp 4641 982
all 4642
all 4643
spec 986 17 1128
spec 4644 17 4645
spec 4637 5 4646
spec 4635 1 4647
mp 1797 4648 1843
mp 428 4649 1128
intro 4650
gen 4651
gen 4652
gen 4653
mp 990 4634 4654
intro 4655
= 128 610
imp 4657 89
all 4658
imp 4659 89
imp 4660 982
all 4661
all 4662
all 4663
imp 986 4664
all 4665
= 128 0
imp 4667 89
all 4668
imp 4669 89
imp 4670 982
all 4671
all 4672
all 4673
ind 986
* 476 0
+ 4676 161
+ 1108 127
= 4677 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
spec 979 0 1128
* 142 0
* 127 51
+ 4690 4691
+ 877 17
= 4692 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
spec 4686 51 1128
* 127 0
* 17 51
+ 4702 4703
+ 4702 70
+ 4705 5
= 4704 4706
imp 4707 89
all 4708
imp 4709 89
spec 4698 0 1128
* 17 0
* 5 51
+ 4712 4713
* 5 0
+ 4712 4715
+ 4716 1
= 4714 4717
spec 4708 0 1128
+ 4702 4712
+ 4720 1
= 4704 4721
= 70 17
imp 4723 89
all 4724
imp 4725 89
imp 415 415
imp 419 4727
all 4728
imp 4729 89
imp 4726 4730
imp 4731 89
imp 4732 89
imp 910 4733
imp 4734 89
imp 550 415
imp 772 4736
all 4737
imp 4738 89
imp 906 4739
imp 4740 89
imp 4741 89
imp 1193 4742
imp 4743 89
imp 772 551
all 4745
imp 4746 89
imp 419 4747
imp 4748 89
imp 4749 89
imp 550 4750
imp 4751 89
imp 4752 119
imp 4744 4753
all 4754
imp 1197 911
all 4756
imp 4757 89
imp 910 4758
imp 4759 89
imp 4760 89
imp 1189 4761
imp 4762 89
imp 1197 429
all 4764
imp 4765 89
imp 415 4766
imp 4767 89
imp 4768 89
imp 772 4769
imp 4770 89
imp 4771 119
imp 4763 4772
all 4773
all 4774
spec 924 17 1128
spec 4775 5 4776
spec 4755 1 4777
spec 921 5 4778
mp 428 4779 1128
= 367 127
imp 4781 89
all 4782
imp 4783 89
imp 419 419
imp 310 4785
all 4786
imp 4787 89
imp 4784 4788
imp 4789 89
imp 4790 89
imp 453 4791
imp 4792 89
spec 305 17 1128
mp 4670 4794 1128
refl 17
law 4796
subst 361 17 0 4795 4797
spec 319 5 1128
subst 4793 0 17 4798 4799
mp 4735 4780 4800
subst 1961 1 5 4801 1963
= 4704 1
+ 4716 5
+ 4720 17
= 1 4805
= 4805 1
+ 0 5
spec 3 5 1128
= 4805 42
= 4720 1
+ 0 0
add0 0
law 4813
+ 0 4715
+ 0 4712
= 4816 2
mul0 5
law 4818
refl 4815
law 4820
subst 4817 4715 0 4819 4821
+ 1 4712
= 4720 4823
mul0 17
law 4825
refl 4716
law 4827
subst 4824 4712 0 4826 4828
subst 4811 4815 4812 4822 4829
subst 4811 4812 0 4814 4830
refl 4804
law 4832
subst 4810 4716 0 4831 4833
subst 4807 4808 5 4809 4834
subst 4806 4804 5 4835 4833
+ 0 4713
+ 0 4703
= 4838 2
spec 53 5 1128
refl 4837
law 4841
subst 4839 4713 5 4840 4842
+ 1 4703
= 4704 4844
refl 4714
law 4846
subst 4845 4712 0 4826 4847
subst 4803 4837 4808 4843 4848
subst 4803 4808 5 4809 4849
subst 4803 5 4804 4836 4850
subst 4722 5 1 4802 4851
mp 4718 4719 4852
intro 4853
mp 4710 4711 4854
intro 4855
mp 4700 4701 4856
intro 4857
mp 4688 4689 4858
intro 4859
intro 4860
intro 4861
gen 4862
gen 4863
gen 4864
mp 4674 4675 4865
imp 690 386
+ 512 5
= 4868 127
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 578 4873
imp 4874 89
imp 696 4875
imp 4876 89
imp 4867 4877
imp 4878 89
imp 4879 89
all 4880
imp 385 361
= 392 142
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 391 4887
imp 4888 89
imp 269 4889
imp 4890 89
imp 4882 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
spec 407 5 1128
spec 4896 17 4897
+ 1396 476
= 3803 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
+ 3243 1166
+ 2219 768
= 4913 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 2135 4870
imp 4928 89
+ 941 931
+ 477 933
+ 4931 768
= 4930 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 772 419
imp 415 4945
all 4946
imp 4947 89
imp 763 4948
imp 4949 89
imp 4950 89
imp 445 4951
imp 4952 89
= 25 768
imp 4954 89
all 4955
imp 4956 89
= 128 929
imp 4958 89
all 4959
imp 4960 89
imp 1197 310
imp 419 4962
all 4963
imp 4964 89
imp 772 4965
imp 4966 89
imp 4967 89
imp 415 4968
imp 4969 89
+ 963 1252
+ 966 2994
+ 4972 142
= 4971 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4970 4986
imp 4961 4987
= 143 926
imp 4989 89
all 4990
imp 4991 89
imp 550 420
all 4993
imp 4994 89
imp 310 4995
imp 4996 89
imp 4997 89
imp 419 4998
imp 4999 89
+ 939 964
+ 944 479
+ 5002 142
= 5001 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5000 5016
imp 4992 5017
all 5018
= 128 1251
imp 5020 89
all 5021
imp 5022 89
imp 5023 982
all 5024
all 5025
spec 5026 5 1128
spec 5019 142 5027
spec 4988 17 5028
= 184 1428
imp 5030 89
all 5031
imp 5032 89
= 632 6
imp 5034 89
all 5035
imp 5036 89
imp 5037 136
spec 410 5 1128
spec 5038 476 5039
= 1469 1428
imp 5041 89
all 5042
imp 5043 89
= 632 768
imp 5045 89
all 5046
imp 5047 89
imp 1805 2143
imp 5048 5049
= 611 17
imp 5051 89
all 5052
imp 5053 89
= 611 5
imp 5055 89
all 5056
imp 5057 89
imp 123 5058
imp 5054 5059
all 5060
spec 140 6 1128
spec 5061 142 5062
spec 5050 612 5063
mp 2135 5064 1128
mp 5044 5065 1128
mp 5033 5040 5066
mp 4957 5029 5067
imp 550 4945
all 5069
imp 5070 89
imp 763 5071
imp 5072 89
imp 5073 89
imp 767 5074
imp 5075 89
= 2712 1169
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
+ 142 1216
= 2720 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 772 4962
all 5092
imp 5093 89
imp 772 5094
imp 5095 89
imp 5096 89
imp 550 5097
imp 5098 89
imp 5099 4970
imp 5091 5100
+ 929 1884
= 5102 1886
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 1242 310
imp 1197 5110
all 5111
imp 5112 89
imp 1197 5113
imp 5114 89
imp 5115 89
imp 772 5116
imp 5117 89
imp 415 5110
all 5119
imp 5120 89
imp 1197 5121
imp 5122 89
imp 5123 89
imp 310 5124
imp 5125 89
imp 5118 5126
imp 5109 5127
all 5128
= 59 1251
imp 5130 89
all 5131
imp 5132 89
imp 5133 310
imp 419 5134
all 5135
imp 5136 89
imp 1242 5137
imp 5138 89
imp 5139 89
imp 415 5140
imp 5141 89
imp 415 5134
all 5143
imp 5144 89
imp 1242 5145
imp 5146 89
imp 5147 89
imp 310 5148
imp 5149 89
imp 5142 5150
imp 3092 5151
all 5152
all 5153
spec 572 142 1128
spec 5154 127 5155
spec 5129 5 5156
spec 5101 17 5157
+ 127 966
= 5159 2806
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
= 2468 2310
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
= 1913 5084
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5173 5180
spec 2337 5 2338
spec 5181 127 5182
= 142 0
= 5 127
imp 5184 5185
+ 479 17
= 5187 142
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 2135 5192
imp 5193 89
imp 1210 5194
imp 5195 89
imp 5186 5196
imp 5197 89
= 1 142
imp 2869 5199
= 2877 476
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 1214 5205
imp 5206 89
imp 2876 5207
imp 5208 89
imp 5200 5209
imp 5210 89
= 1913 3245
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5211 5218
= 1 476
imp 385 5220
= 392 768
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 391 5226
imp 5227 89
imp 269 5228
imp 5229 89
imp 5221 5230
imp 5231 89
+ 929 367
= 464 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5232 5240
all 5241
spec 688 127 1128
spec 5242 142 5243
spec 5219 5 5244
mp 5198 5245 1128
mp 5166 5183 5246
mp 5083 5158 5247
imp 2824 5099
imp 2836 5126
all 5250
spec 440 142 1128
spec 5251 127 5252
spec 5249 17 5253
mp 781 5254 1128
mp 5076 5248 5255
mp 4953 5068 5256
+ 2961 931
+ 2992 933
+ 5259 929
= 5258 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
* 2990 127
+ 5274 1252
+ 3023 2994
+ 5276 926
= 5275 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
v n11
* 5291 127
+ 5292 3885
* 5291 5
+ 5294 3025
+ 5295 1251
= 5293 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
v n12
* 5310 127
* 5291 17
+ 5311 5312
* 5310 5
* 5291 1
+ 5314 5315
+ 5316 2990
= 5313 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
+ 476 3912
* 5291 5331
+ 5332 3885
= 5333 5296
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
spec 5328 521 1128
+ 142 963
* 2990 5345
* 1251 476
+ 5346 5347
= 5348 5277
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
spec 5341 127 1128
+ 127 964
* 1251 5357
+ 5358 1698
+ 5 1643
* 1251 5360
+ 5361 933
+ 5362 929
= 5359 5363
imp 5364 89
all 5365
imp 5366 89
spec 5353 3481 1128
* 926 521
+ 5369 939
* 926 3481
+ 5371 944
+ 5372 768
= 5370 5373
spec 5365 5 1128
+ 1698 476
= 5376 929
+ 5347 768
= 5378 926
+ 3355 2961
+ 1035 2994
+ 5381 929
= 5380 5382
+ 1 1643
* 1251 5384
+ 5385 931
+ 5386 929
= 5359 5387
imp 5383 5388
imp 5379 5389
* 2990 768
+ 5391 929
= 5392 1251
+ 3176 2991
+ 944 3025
+ 5395 926
= 5394 5396
* 2990 2449
+ 5398 5347
+ 1 1608
* 2990 5400
+ 5401 2992
+ 5402 926
= 5399 5403
imp 5397 5404
imp 5393 5405
all 5406
* 5291 929
+ 5408 926
= 5409 2990
* 926 768
+ 5411 5312
+ 1884 5315
+ 5413 1251
= 5412 5414
* 5291 1913
+ 5416 5391
+ 1 1618
* 5291 5418
+ 5419 3023
+ 5420 1251
= 5417 5421
imp 5415 5422
imp 5410 5423
all 5424
all 5425
* 5310 926
+ 5427 1251
= 5428 5291
* 5310 17
+ 2961 5430
* 5310 1
+ 2992 5432
+ 5433 2990
= 5431 5434
* 5310 2328
+ 5436 5292
+ 1 3243
* 5310 5438
+ 5439 5294
+ 5440 2990
= 5437 5441
imp 5435 5442
imp 5429 5443
all 5444
all 5445
all 5446
v n13
* 5448 1251
+ 5449 142
= 5450 5310
* 5448 17
+ 637 5452
* 5448 1
+ 510 5454
+ 5455 5291
= 5453 5456
+ 17 2992
* 5448 5458
+ 5459 5311
+ 1 2961
* 5448 5461
+ 5462 5314
+ 5463 5291
= 5460 5464
imp 5457 5465
imp 5451 5466
all 5467
all 5468
all 5469
all 5470
v n14
* 5472 476
+ 5473 142
= 5474 5448
* 5472 17
+ 637 5476
* 5472 1
+ 510 5478
+ 5479 5310
= 5477 5480
* 5472 937
* 5448 127
+ 5482 5483
* 5472 942
* 5448 5
+ 5485 5486
+ 5487 5310
= 5484 5488
imp 5481 5489
imp 5475 5490
all 5491
all 5492
all 5493
all 5494
all 5495
v n15
* 5497 476
+ 5498 142
= 5499 5472
* 5497 17
+ 637 5501
* 5497 1
+ 510 5503
+ 5504 768
= 5502 5505
* 5497 937
* 5472 127
+ 5507 5508
* 5497 942
* 5472 5
+ 5510 5511
+ 5512 768
= 5509 5513
imp 5506 5514
imp 5500 5515
all 5516
all 5517
all 5518
all 5519
all 5520
all 5521
v n16
* 5523 476
+ 5524 142
= 5525 929
* 5523 17
+ 637 5527
* 5523 1
+ 510 5529
+ 5530 768
= 5528 5531
* 5523 937
+ 5533 939
* 5523 942
+ 5535 944
+ 5536 768
= 5534 5537
imp 5532 5538
imp 5526 5539
all 5540
all 5541
all 5542
all 5543
all 5544
all 5545
all 5546
spec 957 926 1128
spec 5547 929 5548
spec 5522 768 5549
spec 5496 142 5550
spec 5471 476 5551
spec 5447 127 5552
spec 5426 17 5553
spec 5407 5 5554
spec 5390 1 5555
mp 5377 5556 1128
mp 4933 5557 1128
mp 5374 5375 5558
intro 5559
mp 5367 5368 5560
intro 5561
mp 5355 5356 5562
intro 5563
mp 5343 5344 5564
intro 5565
mp 5330 1128 5566
intro 5567
gen 5568
mp 4935 1128 5569
intro 5570
dne 5571
mp 5309 1128 5572
intro 5573
gen 5574
mp 4938 1128 5575
intro 5576
dne 5577
mp 5290 1128 5578
intro 5579
gen 5580
mp 4941 1128 5581
intro 5582
dne 5583
mp 5273 1128 5584
intro 5585
gen 5586
mp 4944 5257 5587
intro 5588
dne 5589
intro 5590
mp 2135 1128 1128
mp 4869 5592 1128
intro 5593
mp 4929 5591 5594
mp 4927 1128 5595
intro 5596
gen 5597
mp 4871 1128 5598
intro 5599
dne 5600
intro 5601
mp 4872 1128 1128
intro 5603
intro 5604
mp 4874 1128 5605
intro 5606
dne 5607
mp 4872 5602 5608
intro 5609
mp 4874 1128 2367
intro 5611
dne 5612
mp 578 5610 5613
intro 5614
mp 4876 1128 1128
intro 5616
intro 5617
mp 4878 1128 5618
intro 5619
dne 5620
= 0 127
imp 5622 89
= 2 142
imp 5624 89
all 5625
imp 5626 89
spec 1934 127 1935
spec 112 127 1128
mp 5627 5628 5629
refl 0
law 5631
subst 206 0 127 1128 5632
mp 690 1128 5633
intro 5634
mp 5623 5630 5635
mp 696 5621 5636
mp 4875 5615 5637
mp 4912 1128 5638
intro 5639
gen 5640
mp 4881 4898 5641
intro 5642
dne 5643
mp 981 1128 5644
intro 5645
subst 361 17 0 1128 4797
subst 4793 0 17 5647 4799
mp 4735 4780 5648
subst 1961 1 5 5649 1963
subst 4722 5 1 5650 4851
mp 4718 4719 5651
intro 5652
mp 4710 4711 5653
intro 5654
mp 4700 4701 5655
intro 5656
mp 4688 4689 5657
intro 5658
mp 981 1128 5659
intro 5660
mp 754 5646 5661
intro 5662
dne 5663
intro 5664
intro 5665
gen 5666
gen 5667
gen 5668
intro 5669
gen 5670
mp 4666 4866 5671
mp 987 4656 5672
intro 5673
+ 127 1035
* 1251 5675
+ 5676 3454
+ 5 3355
* 1251 5678
+ 5679 3401
+ 5680 929
= 5677 5681
= 1 926
* 1251 768
+ 5684 476
= 1 5685
refl 928
law 5687
subst 5686 928 929 1128 5688
refl 929
law 5690
subst 5683 929 928 5689 5691
* 5685 142
+ 5676 5693
= 5694 1
* 927 150
+ 932 5696
* 928 5
+ 943 5698
+ 5699 768
+ 1643 2961
* 5684 148
+ 5701 5702
= 5703 1
+ 935 5696
+ 964 2992
+ 5706 929
+ 5707 5702
= 5708 1
* 5 142
* 5 4430
* 127 4430
+ 5712 768
+ 5711 5713
+ 5710 5714
+ 4185 5715
* 5685 17
+ 5679 5717
+ 5718 929
= 1 5719
= 5719 1
+ 5711 5712
+ 5710 5722
+ 4185 5723
+ 5724 768
* 5 1251
* 768 1251
* 17 5727
* 142 5727
+ 5728 5729
+ 782 5730
+ 5726 5731
+ 5732 929
= 5733 1
+ 5723 768
+ 4185 5735
+ 5731 929
+ 5726 5737
+ 5726 1
= 5738 5739
= 5737 1
+ 5722 768
+ 5710 5742
+ 5730 929
+ 782 5744
+ 782 1
= 5745 5746
+ 5730 1
+ 5729 1
+ 5728 5749
= 5748 5750
* 929 2990
* 127 5752
+ 5753 5
+ 5754 1
+ 5753 8
= 5755 5756
all 5757
spec 23 5711 1128
spec 5758 5712 5759
spec 5751 768 5760
refl 5743
law 5762
subst 5747 5742 5714 5761 5763
+ 5731 1
+ 782 5748
= 5765 5766
+ 3473 5
+ 5768 1
+ 3473 8
= 5769 5770
all 5771
spec 23 5710 1128
spec 5772 5722 5773
spec 5767 768 5774
subst 5741 5743 5715 5764 5775
refl 5736
law 5777
subst 5740 5735 5715 5776 5778
+ 5732 1
+ 5726 5765
= 5780 5781
* 17 2990
+ 5783 5
+ 5784 1
+ 5783 8
= 5785 5786
all 5787
spec 23 4185 1128
spec 5788 5723 5789
spec 5782 768 5790
subst 5734 5736 5716 5779 5791
+ 1 929
= 5719 5793
= 5718 1
+ 4185 5712
+ 5710 5711
+ 5796 5797
+ 5726 5729
+ 782 5728
+ 5799 5800
= 5801 1
+ 5712 5797
+ 4185 5803
+ 5729 5800
+ 5726 5805
= 5806 5739
= 5805 1
+ 5712 5711
+ 5710 5809
+ 5729 5728
+ 782 5811
= 5812 5746
+ 1 5729
= 5749 5814
spec 15 5712 1128
spec 5815 5711 5816
refl 5810
law 5818
subst 5813 5809 5722 5817 5819
+ 5729 5746
+ 782 5749
= 5821 5822
* 476 5752
+ 5824 8
+ 5824 1
+ 5 5826
= 5825 5827
all 5828
spec 34 5712 1128
spec 5829 5710 5830
spec 5823 5711 5831
subst 5808 5810 5723 5820 5832
refl 5804
law 5834
subst 5807 5803 5723 5833 5835
+ 5799 1
+ 5726 5749
= 5837 5838
spec 5788 5712 5789
spec 5839 5797 5840
subst 5802 5804 5724 5836 5841
+ 5796 5698
+ 5799 5717
= 5844 5837
= 5717 1
+ 142 4430
* 5847 5
+ 476 5727
* 5849 17
= 5850 1
* 4430 5
+ 510 5852
* 5727 17
+ 964 5854
= 5855 1
+ 5710 5852
+ 782 5854
= 5858 5746
= 5854 1
* 476 4308
* 17 1251
* 768 5862
= 5863 1
* 2024 926
spec 3545 926 3546
* 477 926
* 1035 1251
* 1 1251
= 5868 5869
refl 5867
law 5871
subst 5870 477 2024 2046 5872
= 1 5868
spec 3593 926 3594
subst 5874 5867 5861 5875 5872
subst 5864 5867 5865 5873 5876
subst 5864 5865 5711 5866 5877
* 476 1884
* 768 1252
= 5880 1168
= 2994 5869
spec 66 926 1128
spec 5882 5 5883
refl 5879
law 5885
subst 5881 1884 4308 5884 5886
* 5727 1
* 768 2994
= 5888 5889
spec 3433 926 3434
spec 5890 5 5891
subst 5860 5879 5861 5887 5892
subst 5860 5861 5711 5878 5893
refl 5857
law 5895
subst 5859 5852 5711 5894 5896
+ 1 5854
= 5855 5898
spec 3529 5 3530
refl 5853
law 5901
subst 5899 510 5710 5900 5902
subst 5856 5857 5797 5897 5903
* 5849 1
+ 479 5888
= 5905 5906
+ 768 5
* 5908 1
+ 1168 59
= 5909 5910
all 5911
spec 80 142 1128
spec 5912 4430 5913
spec 5907 5 5914
subst 5851 5853 5797 5904 5915
= 5717 3401
= 5685 1
+ 4430 142
+ 5727 1
+ 1 5727
= 5920 5921
spec 15 4430 1128
spec 5922 142 5923
= 5685 2657
spec 5882 476 5883
subst 5925 927 4430 5926 5688
subst 5918 5919 5847 5924 5927
refl 5698
law 5929
subst 5917 928 5847 5928 5930
subst 5846 5848 5797 5916 5931
refl 5843
law 5933
subst 5845 5698 5797 5932 5934
+ 1 5717
= 5718 5936
= 5679 1
* 926 3573
+ 5 3650
* 1251 5940
= 5941 1
* 926 3571
+ 933 5943
* 1251 3650
+ 2992 5945
= 5946 1
+ 4185 5943
+ 5726 5945
= 5949 5739
= 5945 1
* 127 927
* 142 5684
= 5953 512
refl 5952
law 5955
subst 5954 927 4430 5926 5956
* 3967 476
* 4089 1
* 142 2994
= 5959 5960
* 477 1
* 476 59
= 5962 5963
all 5964
spec 86 127 1128
spec 5965 926 5966
spec 5961 476 5967
* 3243 476
* 3253 768
= 5970 2043
spec 5882 127 5883
refl 5969
law 5973
subst 5971 3243 3967 5972 5974
= 1 5970
* 3253 1
* 1251 512
= 5977 5978
* 3023 1
* 2990 59
= 5980 5981
all 5982
spec 86 926 1128
spec 5983 127 5984
spec 5979 476 5985
subst 5976 5969 5943 5986 5974
subst 5951 5969 5958 5975 5987
subst 5951 5958 5952 5968 5988
subst 5951 5952 5712 5957 5989
refl 5948
law 5991
subst 5950 5943 5712 5990 5992
+ 1 5945
= 5946 5994
spec 5882 1 5883
refl 5944
law 5997
subst 5995 933 4185 5996 5998
subst 5947 5948 5796 5993 5999
* 2990 8
+ 3023 3025
= 6001 6002
all 6003
spec 74 926 1128
spec 6004 1 6005
spec 4573 3571 6006
subst 5942 5944 5796 6000 6007
= 5679 2994
= 5678 8
spec 2044 127 2045
refl 942
law 6012
subst 6010 941 3571 6011 6013
refl 943
law 6015
subst 6009 942 3573 6014 6016
subst 5938 5939 5796 6008 6017
refl 5699
law 6019
subst 5937 943 5796 6018 6020
subst 5795 5843 5798 5935 6021
subst 5795 5798 5724 5842 6022
refl 5700
law 6024
subst 5794 5699 5724 6023 6025
subst 5721 5725 5716 5792 6026
subst 5720 5700 5716 6027 6025
+ 5710 768
+ 4185 6029
+ 6030 5722
+ 782 929
+ 5726 6032
+ 6033 5730
= 6034 1
+ 6029 5722
+ 4185 6036
+ 6032 5730
+ 5726 6038
= 6039 5739
= 6038 1
+ 768 5722
+ 5710 6042
+ 929 5730
+ 782 6044
= 6045 5746
= 6044 1
+ 768 5712
+ 5711 6048
+ 929 5729
+ 5728 6050
+ 5728 1
= 6051 6052
= 1685 5793
spec 15 768 1128
spec 6054 5712 6055
refl 6049
law 6057
subst 6053 6048 5713 6056 6058
+ 929 6052
+ 5728 1685
= 6060 6061
+ 926 8
+ 5 2150
= 6063 6064
all 6065
spec 34 768 1128
spec 6066 5711 6067
spec 6062 5712 6068
subst 6047 6049 5714 6059 6069
refl 6043
law 6071
subst 6046 6042 5714 6070 6072
+ 6032 1
+ 782 1685
= 6074 6075
spec 5772 768 5773
spec 6076 5722 6077
subst 6041 6043 5715 6073 6078
refl 6037
law 6080
subst 6040 6036 5715 6079 6081
+ 6033 1
+ 5726 6074
= 6083 6084
spec 5788 6029 5789
spec 6085 5722 6086
subst 6035 6037 5716 6082 6087
+ 6030 5696
+ 6033 5702
= 6090 6083
= 5702 1
* 4430 1105
* 5727 1061
= 6094 1
* 4430 127
+ 5852 6096
* 5727 142
+ 5854 6098
= 6099 1
+ 5711 6096
+ 5728 6098
= 6102 6052
= 6098 1
* 476 3967
* 768 4089
= 6106 1
* 3571 926
* 3650 1
* 142 1168
= 6109 6110
spec 5965 476 5966
spec 6111 926 6112
* 941 926
* 3355 1251
= 6115 5869
refl 6114
law 6117
subst 6116 941 3571 6011 6118
= 1 6115
* 3355 1
* 768 512
= 6121 6122
spec 3433 127 3434
spec 6123 926 6124
subst 6120 6114 6105 6125 6118
subst 6107 6114 6108 6119 6126
subst 6107 6108 5712 6113 6127
* 476 3243
* 768 3253
= 6130 1168
refl 6129
law 6132
subst 6131 3243 3967 5972 6133
spec 5890 127 5891
subst 6104 6129 6105 6134 6135
subst 6104 6105 5712 6128 6136
refl 6101
law 6138
subst 6103 6096 5712 6137 6139
+ 1 6098
= 6099 6141
refl 6097
law 6143
subst 6142 5852 5711 5894 6144
subst 6100 6101 5722 6140 6145
* 5727 25
+ 5854 5888
= 6147 6148
* 5752 8
* 5752 5
* 5752 1
+ 6151 6152
= 6150 6153
all 6154
spec 74 4430 1128
spec 6155 5 6156
spec 6149 127 6157
subst 6095 6097 5722 6146 6158
* 4430 150
* 5727 148
= 6161 5888
spec 2607 5 2608
refl 6160
law 6164
subst 6162 150 1105 6163 6165
* 1 148
= 5702 6167
refl 5696
law 6169
subst 6168 927 4430 5926 6170
subst 6092 6160 6093 6166 6171
subst 6092 6093 5722 6159 6172
refl 6089
law 6174
subst 6091 5696 5722 6173 6175
+ 1 5702
= 5708 6177
= 5707 1
+ 4185 5710
+ 6180 768
+ 5726 782
+ 6182 1
+ 5726 5746
= 6183 6184
spec 5788 5710 5789
spec 6185 768 6186
= 5707 5793
= 5706 1
+ 5710 4185
+ 1 782
= 5746 6191
spec 15 5710 1128
spec 6192 4185 6193
+ 5710 933
+ 782 2992
= 6196 5746
refl 6195
law 6198
subst 6197 933 4185 5996 6199
+ 1 2992
= 5706 6201
refl 934
law 6203
subst 6202 510 5710 5900 6204
subst 6189 6195 6190 6200 6205
subst 6189 6190 6180 6194 6206
refl 935
law 6208
subst 6188 934 6180 6207 6209
subst 6179 6181 6030 6187 6210
refl 5705
law 6212
subst 6178 935 6030 6211 6213
subst 5709 6089 6031 6176 6214
subst 5709 6031 5716 6088 6215
subst 5709 5716 5700 6028 6216
= 5703 6177
refl 5697
law 6219
subst 6218 932 935 1128 6220
subst 5704 5705 5700 6217 6221
* 17 926
+ 2893 5712
+ 6223 6224
+ 5711 6225
= 1 5703
+ 6223 2893
+ 6228 5722
* 127 1251
+ 6230 2963
+ 6231 5730
= 6232 1
+ 5711 6224
+ 6223 6234
+ 6230 6052
+ 6230 1
+ 5728 6237
= 6236 6238
* 142 2990
+ 6240 8
+ 6240 1
+ 5 6242
= 6241 6243
all 6244
spec 34 6223 1128
spec 6245 5711 6246
spec 6239 6224 6247
+ 2893 5722
+ 6223 6249
+ 2963 5730
+ 6230 6251
= 6252 6237
+ 2963 6052
+ 2963 1
+ 5728 6255
= 6254 6256
+ 3159 8
+ 3159 1
+ 5 6259
= 6258 6260
all 6261
spec 34 2893 1128
spec 6262 5711 6263
spec 6257 5712 6264
refl 6250
law 6266
subst 6253 6249 6234 6265 6267
+ 6231 1
+ 6230 6255
= 6269 6270
+ 6240 5
+ 6272 1
= 6273 6241
all 6274
spec 23 6223 1128
spec 6275 2893 6276
spec 6271 5722 6277
subst 6233 6250 6235 6268 6278
subst 6233 6235 6226 6248 6279
+ 6228 5696
+ 6231 5702
= 6282 6269
refl 6281
law 6284
subst 6283 5696 5722 6173 6285
= 5701 1
+ 2893 6223
+ 1 2963
= 6255 6289
spec 15 2893 1128
spec 6290 6223 6291
+ 2893 931
+ 2963 2961
= 6294 6255
spec 5882 17 5883
refl 6293
law 6297
subst 6295 931 6223 6296 6298
= 5701 5461
spec 3529 127 3530
refl 932
law 6302
subst 6300 637 2893 6301 6303
subst 6287 6293 6288 6299 6304
subst 6287 6288 6228 6292 6305
subst 6218 932 6228 6306 6220
subst 5704 6281 6229 6286 6307
subst 5704 6229 6226 6280 6308
subst 6227 5697 6226 6309 6220
+ 5711 6223
+ 6311 6224
+ 5728 6230
+ 6313 1
= 6314 6238
spec 5758 6223 5759
spec 6315 6224 6316
* 928 127
+ 6311 6318
+ 6313 5693
= 6320 6314
= 5693 1
* 5847 127
* 5849 142
= 6324 1
+ 637 6096
+ 1643 6098
= 6327 1
+ 2893 6096
+ 2963 6098
= 6330 6255
refl 6329
law 6332
subst 6331 6096 5712 6137 6333
= 6327 6141
refl 6326
law 6336
subst 6335 637 2893 6301 6337
subst 6328 6329 6224 6334 6338
spec 5907 127 5914
subst 6325 6326 6224 6339 6340
= 5693 3454
refl 6318
law 6343
subst 6342 928 5847 5928 6344
subst 6322 6323 6224 6341 6345
refl 6319
law 6347
subst 6321 6318 6224 6346 6348
+ 1 5693
= 5694 6350
= 5676 1
+ 2024 17
* 926 6353
+ 2648 127
* 1251 6355
= 6356 1
* 926 2024
+ 6358 931
* 1251 2648
+ 6360 2961
= 6361 1
+ 5711 931
+ 5728 2961
= 6364 6052
refl 6363
law 6366
subst 6365 931 6223 6296 6367
= 6361 5461
= 6360 1
* 5 927
* 17 5684
= 6372 70
refl 6371
law 6374
subst 6373 927 4430 5926 6375
* 4308 476
* 5862 1
* 17 2994
= 6378 6379
spec 3210 926 3211
spec 6380 476 6381
* 1884 476
* 1252 768
= 6384 2043
refl 6383
law 6386
subst 6385 1884 4308 5884 6387
= 1 6384
* 1252 1
* 1251 70
= 6390 6391
spec 5983 5 5984
spec 6392 476 6393
subst 6389 6383 6358 6394 6387
subst 6370 6383 6377 6388 6395
subst 6370 6377 6371 6382 6396
subst 6370 6371 5711 6376 6397
refl 6359
law 6399
subst 6369 6358 5711 6398 6400
subst 6362 6363 6311 6368 6401
* 1251 2649
+ 6360 2994
= 6403 6404
spec 6004 2024 6005
spec 6405 17 6406
subst 6357 6359 6311 6402 6407
= 5676 2994
= 5675 1
+ 17 2024
+ 1 127
= 128 6412
spec 15 17 1128
spec 6413 2024 6414
= 5675 128
refl 937
law 6417
subst 6416 477 2024 2046 6418
subst 6410 6411 6353 6415 6419
refl 938
law 6421
subst 6409 937 6353 6420 6422
subst 6352 6354 6311 6408 6423
+ 938 6318
refl 6425
law 6426
subst 6351 938 6311 6424 6427
subst 5695 6319 6312 6349 6428
subst 5695 6312 6226 6317 6429
subst 5695 6226 5697 6310 6430
subst 5695 5697 5700 6222 6431
subst 5682 928 929 5692 6432
intro 6433
intro 6434
gen 6435
gen 6436
gen 6437
gen 6438
gen 6439
gen 6440
gen 6441
gen 6442
gen 6443
mp 958 5674 6444
intro 6445
imp 415 653
imp 453 6447
spec 901 5 1128
spec 6448 1 6449
mp 717 1128 1128
intro 6451
intro 6452
mp 719 1128 6453
intro 6454
dne 6455
mp 714 1128 1128
intro 6457
intro 6458
mp 716 6456 6459
intro 6460
dne 6461
spec 713 5 6462
mp 906 1128 1128
intro 6464
intro 6465
mp 918 1128 6466
intro 6467
dne 6468
mp 906 6463 6469
mp 916 1128 1128
intro 6471
intro 6472
mp 918 1128 6473
intro 6474
dne 6475
mp 910 1128 1128
intro 6477
intro 6478
mp 915 6476 6479
intro 6480
dne 6481
mp 910 6470 6482
mp 297 6450 6483
mp 913 1128 1128
intro 6485
intro 6486
mp 915 6476 6487
intro 6488
dne 6489
spec 912 1 6490
mp 419 1128 1128
intro 6492
intro 6493
mp 719 1128 6494
intro 6495
dne 6496
mp 419 6491 6497
mp 415 1128 1128
intro 6499
intro 6500
mp 716 6456 6501
intro 6502
dne 6503
mp 415 6498 6504
mp 310 6484 6505
intro 6506
intro 6507
gen 6508
gen 6509
gen 6510
gen 6511
mp 925 6446 6512
intro 6513
imp 385 89
= 8 127
imp 6516 89
all 6517
imp 6518 89
imp 6519 653
imp 136 6520
spec 229 5 1128
spec 6521 1 6522
imp 207 136
imp 453 6524
spec 300 5 1128
spec 6525 1 6526
mp 297 6527 1128
mp 207 6528 1128
mp 123 6523 6529
spec 300 1 1128
spec 299 5 6531
mp 310 6532 1128
mp 6515 6533 1128
mp 219 6530 6534
mp 119 1128 6535
intro 6536
refl 5
law 6538
subst 386 5 0 1128 6539
subst 119 0 5 6540 1128
intro 6541
= 48 17
imp 6543 89
all 6544
imp 6545 89
spec 897 5 1128
subst 415 1 0 1128 1128
mp 6546 6547 6548
mp 385 6542 6549
subst 1961 1 5 6550 1963
mp 119 1128 6551
intro 6552
mp 207 6537 6553
intro 6554
dne 6555
mp 119 1128 6556
intro 6557
subst 653 0 1 1964 1128
intro 6559
spec 897 1 1128
subst 310 5 0 1128 1128
mp 896 6561 6562
mp 206 6560 6563
mp 119 1128 6564
intro 6565
mp 6515 6558 6566
intro 6567
dne 6568
intro 6569
intro 6570
gen 6571
gen 6572
mp 902 6514 6573
intro 6574
spec 49 1 1128
* 0 5
= 1 6577
refl 48
law 6579
subst 6578 48 5 1128 6580
subst 653 48 0 6576 6581
mp 385 1128 6582
intro 6583
gen 6584
mp 895 1128 6585
intro 6586
dne 6587
intro 6588
gen 6589
mp 898 6575 6590
intro 6591
* 142 6
* 127 208
+ 6593 6594
= 6595 637
s 1643
+ 6597 1
= 6598 1643
imp 6599 89
all 6600
imp 6601 89
spec 196 637 1128
* 476 183
+ 6604 6593
+ 6605 1
= 6606 1643
imp 6607 89
all 6608
imp 6609 89
= 6598 6605
imp 6611 89
all 6612
imp 6613 89
s 1608
+ 6615 1
* 768 323
+ 6617 6604
= 6616 6618
imp 6619 89
all 6620
imp 6621 89
+ 6618 1
= 6623 5
imp 6624 89
all 6625
imp 6626 89
= 6616 5
imp 6628 89
all 6629
imp 6630 89
imp 6627 6631
imp 6622 6632
s 1618
+ 6634 1
= 6635 17
imp 6636 89
all 6637
imp 6638 89
= 6635 5
imp 6640 89
all 6641
imp 6642 89
imp 123 6643
imp 6639 6644
all 6645
s 637
spec 140 6647 1128
spec 6646 6595 6648
spec 6633 637 6649
+ 51 1643
+ 6651 1
= 6652 6605
imp 6653 89
all 6654
imp 6655 89
= 6598 6651
imp 6657 89
all 6658
imp 6659 89
+ 51 1608
= 6616 6661
imp 6662 89
all 6663
imp 6664 89
+ 6661 1
= 6666 5
imp 6667 89
all 6668
imp 6669 89
imp 6670 6631
imp 6665 6671
+ 51 637
spec 6646 6673 6648
spec 6672 6595 6674
= 6647 6673
= 6597 1
imp 6677 6631
spec 125 6647 1128
spec 6678 6673 6679
+ 51 2893
= 1 6651
= 6651 265
refl 6673
law 6684
subst 6683 637 2893 6301 6685
subst 6682 6673 6681 6686 6685
+ 2893 51
spec 6290 51 6291
s 2893
+ 2963 51
= 1 6691
= 6691 1
+ 2893 0
s 6694
+ 2963 0
s 6696
= 6697 208
add0 2893
law 6699
refl 6695
law 6701
subst 6698 6694 2893 6700 6702
addS 2893 0
law 6704
subst 6693 6695 6690 6703 6705
refl 6688
law 6707
subst 6692 6688 6690 6706 6708
= 6597 208
refl 6647
law 6711
subst 6710 637 2893 6301 6712
subst 6677 6690 6688 6709 6713
subst 6677 6688 6681 6689 6714
subst 6677 6681 6673 6687 6715
mp 6676 6680 6716
mp 6660 6675 6717
+ 6593 6604
+ 6719 1
= 6720 6605
imp 6721 89
all 6722
imp 6723 89
= 6652 6719
imp 6725 89
all 6726
imp 6727 89
+ 6604 6617
= 6666 6729
imp 6730 89
all 6731
imp 6732 89
+ 6729 1
= 6734 5
imp 6735 89
all 6736
imp 6737 89
imp 6738 6670
imp 6733 6739
+ 51 1618
+ 6741 1
= 6742 17
imp 6743 89
all 6744
imp 6745 89
= 6742 5
imp 6747 89
all 6748
imp 6749 89
imp 123 6750
imp 6746 6751
all 6752
+ 6594 6593
spec 140 6673 1128
spec 6753 6754 6755
spec 6740 6595 6756
+ 1643 1
= 6758 6604
imp 6759 89
all 6760
imp 6761 89
= 265 6593
imp 6763 89
all 6764
imp 6765 89
= 265 6604
imp 6767 89
all 6768
imp 6769 89
= 1609 5
imp 6771 89
all 6772
imp 6773 89
+ 6604 5
= 6666 6775
imp 6776 89
all 6777
imp 6778 89
imp 6774 6779
imp 6770 6780
= 265 6617
imp 6782 89
all 6783
imp 6784 89
+ 2030 1
+ 6617 5
= 6786 6787
imp 6788 89
all 6789
imp 6790 89
imp 123 6791
imp 6785 6792
all 6793
= 6786 150
imp 6795 89
all 6796
imp 6797 89
imp 123 6798
imp 366 6799
all 6800
all 6801
spec 159 51 1128
spec 6802 6594 6803
spec 6794 637 6804
spec 6781 6593 6805
= 265 477
imp 6807 89
all 6808
imp 6809 89
imp 273 6810
imp 1210 6811
spec 280 127 1128
spec 6812 208 6813
spec 1303 127 1308
mp 1301 6815 1318
mp 1104 6816 1128
mp 696 6814 6817
spec 285 1 1128
mp 285 6818 6819
mp 6766 6806 6820
= 143 183
imp 6822 89
all 6823
imp 6824 89
= 1609 966
imp 6826 89
all 6827
imp 6828 89
imp 1793 6829
imp 1675 6830
+ 1166 1
= 6832 944
imp 6833 89
all 6834
imp 6835 89
imp 123 6836
imp 2139 6837
all 6838
= 2150 127
imp 6840 89
all 6841
imp 6842 89
= 2155 163
imp 6844 89
all 6845
imp 6846 89
imp 123 6847
imp 6843 6848
all 6849
all 6850
spec 172 142 1128
spec 6851 142 6852
spec 6839 127 6853
spec 6831 6 6854
spec 107 142 1128
mp 1815 6855 6856
= 6 0
imp 6858 89
= 512 183
imp 6860 89
all 6861
imp 6862 89
imp 207 1793
imp 1848 6864
spec 300 127 1128
spec 6865 6 6866
= 512 6604
imp 6868 89
all 6869
imp 6870 89
imp 6871 6863
imp 6863 6871
imp 6873 89
imp 6872 6874
imp 772 808
imp 550 6876
all 6877
imp 1197 808
imp 310 6879
all 6880
= 59 6617
imp 6882 89
all 6883
imp 6884 89
= 59 323
imp 6886 89
all 6887
imp 6888 89
imp 6885 6889
imp 6889 6885
imp 6891 89
imp 6890 6892
imp 6893 89
imp 6881 6894
imp 1242 808
imp 310 6896
all 6897
= 59 1166
imp 6899 89
all 6900
imp 6901 89
imp 6902 310
imp 310 6902
imp 6904 89
imp 6903 6905
imp 6906 89
imp 6898 6907
all 6908
spec 866 142 1128
spec 6909 6 6910
spec 6895 127 6911
all 1283
imp 1197 809
all 6914
imp 6915 6881
spec 869 142 1128
spec 6916 127 6917
mp 6913 6918 1128
mp 6878 6912 6919
mp 6872 1128 1128
intro 6921
intro 6922
mp 6875 6920 6923
intro 6924
dne 6925
= 512 6605
imp 6927 89
all 6928
imp 6929 89
= 512 6593
imp 6931 89
all 6932
imp 6933 89
= 479 6787
imp 6935 89
all 6936
imp 6937 89
= 479 6617
imp 6939 89
all 6940
imp 6941 89
imp 6938 6942
imp 1848 6943
= 1168 18
imp 6945 89
all 6946
imp 6947 89
= 1168 17
imp 6949 89
all 6950
imp 6951 89
imp 6948 6952
imp 1852 6953
all 6954
spec 462 127 1128
spec 6955 6593 6956
spec 6944 6594 6957
= 6594 6594
spec 6932 208 1128
refl 6594
law 6961
mp 6959 6960 6962
intro 6963
mp 6934 6958 6964
= 2893 6595
spec 6928 142 1128
= 2963 1
= 1 6605
refl 6595
law 6970
subst 6969 6595 637 1128 6971
= 1 1643
refl 637
law 6974
subst 6973 637 2893 6301 6975
subst 6968 637 6595 6972 6976
mp 6966 6967 6977
intro 6978
mp 6930 6965 6979
mp 6871 6926 6980
mp 6863 6867 6981
= 0 6
= 265 183
imp 6984 89
all 6985
imp 6986 89
spec 1930 6 1931
spec 285 5 1128
mp 6987 6988 6989
= 1 183
refl 6
law 6992
subst 6991 6 0 1128 6993
mp 6983 6990 6994
intro 6995
mp 6859 6982 6996
mp 6825 6857 6997
mp 6762 6821 6998
mp 6728 6757 6999
= 6754 6595
= 6719 1
imp 7002 6738
spec 125 6754 1128
spec 7003 6595 7004
+ 5710 2547
+ 3214 7006
= 6605 1
+ 5710 142
+ 3214 127
+ 7009 7010
+ 782 476
+ 7012 7009
= 7013 1
+ 3214 2547
+ 5710 7015
+ 5710 1
+ 782 7017
+ 5710 5746
= 7018 7019
+ 3473 1
+ 5 7021
= 5770 7022
all 7023
spec 34 5710 1128
spec 7024 3214 7025
spec 7020 2547 7026
+ 142 7010
+ 5710 7028
+ 476 7009
+ 782 7030
= 7031 5746
= 7030 1
+ 3214 2483
+ 5710 1587
= 7035 7017
spec 2658 127 2659
refl 7034
law 7038
subst 7036 2483 2547 7037 7039
+ 476 7017
+ 5710 1469
= 7041 7042
+ 768 8
+ 5 1592
= 7044 7045
all 7046
spec 34 142 1128
spec 7047 3214 7048
spec 7043 127 7049
subst 7033 7034 7015 7040 7050
refl 7029
law 7052
subst 7032 7028 7015 7051 7053
+ 7012 1
+ 782 1469
= 7055 7056
spec 5772 142 5773
spec 7057 7010 7058
subst 7014 7029 7016 7054 7059
subst 7014 7016 7007 7027 7060
+ 7009 6594
+ 7012 6593
= 7063 7055
= 6593 1
* 127 265
* 142 2028
= 7067 1
+ 127 3214
spec 2607 3214 2608
+ 4691 367
* 142 51
+ 7072 510
= 7073 1
+ 127 367
+ 142 510
= 7076 143
spec 3455 1 3456
refl 7075
law 7079
subst 7077 367 3214 7078 7080
+ 1 510
= 7073 7082
spec 53 127 1128
refl 7071
law 7085
subst 7083 4691 127 7084 7086
subst 7074 7075 7069 7081 7087
* 142 265
+ 7072 512
= 7089 7090
* 476 8
+ 477 479
= 7092 7093
all 7094
spec 74 127 1128
spec 7095 51 7096
spec 7091 1 7097
subst 7068 7071 7069 7088 7098
subst 7068 7069 7010 7070 7099
= 6593 512
subst 7101 208 265 4217 6962
subst 7065 7066 7010 7100 7102
refl 7062
law 7104
subst 7064 6594 7010 7103 7105
+ 1 6593
= 6605 7107
= 6604 1
* 476 2030
= 7110 1
+ 142 5710
spec 2658 5710 2659
+ 2035 964
= 7114 1
+ 476 964
= 7116 1469
refl 7076
law 7118
subst 7117 510 5710 5900 7119
+ 1 964
= 7114 7121
spec 53 142 1128
refl 7073
law 7124
subst 7122 7072 142 7123 7125
subst 7115 7076 7112 7120 7126
* 476 265
+ 2035 479
= 7128 7129
* 768 8
+ 966 1168
= 7131 7132
all 7133
spec 74 142 1128
spec 7134 51 7135
spec 7130 5 7136
subst 7111 7073 7112 7127 7137
subst 7111 7112 7009 7113 7138
= 6604 479
refl 6593
law 7141
subst 7140 6 2028 2093 7142
subst 7109 7067 7009 7139 7143
subst 7108 6593 7009 7144 6971
subst 7008 7062 7011 7106 7145
subst 7008 7011 7007 7061 7146
subst 6969 6595 7007 7147 6971
+ 7010 7009
+ 7009 7012
= 7150 1
+ 127 7009
+ 3214 7152
+ 142 7012
+ 5710 7154
= 7155 7017
+ 142 5746
+ 782 143
= 7157 7158
+ 476 8
+ 5 1469
= 7160 7161
all 7162
spec 34 127 1128
spec 7163 5710 7164
spec 7159 142 7165
refl 7153
law 7167
subst 7156 7152 7006 7166 7168
+ 7009 1
+ 5710 143
= 7170 7171
+ 782 5
+ 7173 1
+ 782 8
= 7174 7175
all 7176
spec 23 3214 1128
spec 7177 127 7178
spec 7172 7009 7179
subst 7151 7153 7007 7169 7180
+ 7010 6593
+ 7009 6604
= 7183 7170
refl 7182
law 7185
subst 7184 6593 7009 7144 7186
+ 1 6604
= 6719 7188
refl 6754
law 7190
subst 7189 6594 7010 7103 7191
subst 7002 7182 7149 7187 7192
subst 7002 7149 7007 7181 7193
subst 7002 7007 6595 7148 7194
mp 7001 7005 7195
mp 6724 7000 7196
mp 6656 6718 7197
mp 6614 6650 7198
imp 7008 6627
spec 125 6595 1128
spec 7200 637 7201
mp 6596 7202 1128
mp 6610 7199 7203
mp 6602 6603 7204
intro 7205
+ 877 142
+ 7207 127
+ 991 476
+ 7209 142
= 7210 1
+ 1061 127
+ 2657 142
= 7210 7213
refl 7208
law 7215
subst 7214 877 17 1128 7216
subst 7211 7212 637 1128 7217
= 1 7210
+ 3214 7009
+ 7220 127
+ 5710 7012
+ 7222 142
= 7223 1
+ 7009 127
+ 3214 7225
+ 7012 142
+ 5710 7227
= 7228 7017
= 7227 1
+ 5710 2483
+ 782 1587
= 7232 5746
refl 7231
law 7234
subst 7233 2483 2547 7037 7235
spec 7057 127 7058
subst 7230 7231 7006 7236 7237
refl 7226
law 7239
subst 7229 7225 7006 7238 7240
+ 7222 1
+ 5710 7055
= 7242 7243
spec 7177 7009 7178
spec 7244 127 7245
subst 7224 7226 7007 7241 7246
= 7210 2606
= 7209 1
+ 3214 5710
+ 7250 142
+ 5710 782
+ 7252 1
= 7253 7019
spec 7177 5710 7178
spec 7254 142 7255
= 7209 2657
= 991 1
+ 5710 3214
spec 6192 3214 6193
+ 5710 367
+ 782 510
= 7262 5746
refl 7261
law 7264
subst 7263 367 3214 7078 7265
= 991 7082
refl 877
law 7268
subst 7267 510 5710 5900 7269
subst 7258 7261 7259 7266 7270
subst 7258 7259 7250 7260 7271
refl 7207
law 7273
subst 7257 877 7250 7272 7274
subst 7249 7251 7220 7256 7275
subst 7248 7207 7220 7276 7216
subst 7211 7221 7007 7247 7277
subst 7219 7208 7007 7278 7216
subst 7008 7007 7208 7279 7147
subst 7008 7208 637 7218 7280
mp 6596 7206 7281
mp 89 1128 7282
intro 7283
gen 7284
mp 880 1128 7285
intro 7286
dne 7287
mp 89 1128 7288
intro 7289
gen 7290
mp 883 1128 7291
intro 7292
dne 7293
intro 7294
intro 7295
intro 7296
intro 7297
intro 7298
gen 7299
gen 7300
gen 7301
mp 892 6592 7302
intro 7303
spec 871 1 1128
mp 415 7305 1128
mp 310 7306 1128
intro 7307
intro 7308
gen 7309
intro 7310
gen 7311
gen 7312
mp 870 7304 7313
intro 7314
imp 796 310
imp 310 796
imp 7317 89
imp 7316 7318
imp 310 1282
all 7320
= 59 2893
imp 7322 89
all 7323
imp 7324 89
imp 7325 415
imp 415 7325
imp 7327 89
imp 7326 7328
imp 7329 89
imp 7321 7330
= 59 161
imp 7332 89
all 7333
imp 7334 89
imp 7335 419
imp 419 7335
imp 7337 89
imp 7336 7338
imp 7339 89
imp 842 7340
all 7341
spec 854 5 1128
spec 7342 17 7343
spec 7331 1 7344
mp 858 7345 1128
mp 7316 1128 1128
intro 7347
intro 7348
mp 7319 7346 7349
intro 7350
dne 7351
subst 297 69 2870 3601 1128
mp 796 7352 7353
intro 7354
mp 859 1128 7355
= 1 579
refl 69
law 7358
subst 7357 69 2870 3601 7359
= 70 163
imp 7361 89
all 7362
imp 7363 89
imp 910 7364
spec 838 1 1128
spec 837 5 7366
spec 7365 17 7367
mp 310 7368 1128
subst 297 2870 69 7360 7369
intro 7370
mp 860 7356 7371
intro 7372
intro 7373
gen 7374
gen 7375
gen 7376
mp 867 7315 7377
intro 7378
spec 53 17 1128
= 59 163
imp 7381 89
all 7382
imp 7383 89
imp 415 819
imp 310 7385
all 7386
imp 7387 89
imp 815 7388
imp 7389 89
imp 7390 89
imp 97 7391
imp 7392 89
imp 415 1144
all 7394
imp 7395 89
imp 1143 7396
imp 7397 89
imp 7398 89
imp 815 7399
imp 7400 89
= 59 637
imp 7402 89
all 7403
imp 7404 89
= 59 7072
imp 7406 89
all 7407
imp 7408 89
imp 7405 7409
imp 7335 7410
imp 7401 7411
imp 419 1157
all 7413
imp 7414 89
imp 1139 7415
imp 7416 89
imp 7417 89
imp 1143 7418
imp 7419 89
= 59 4703
imp 7421 89
all 7422
imp 7423 89
imp 791 7424
imp 796 7425
imp 7420 7426
all 7427
imp 786 796
imp 791 7429
imp 5076 7430
all 7431
all 7432
spec 803 1 1128
spec 802 5 7434
spec 7433 51 7435
spec 7428 17 7436
spec 7412 1 7437
spec 830 1 1128
spec 829 5 7439
mp 842 7440 1128
mp 7393 7438 7441
= 3401 70
spec 7382 17 1128
= 1 163
refl 70
law 7446
subst 7445 70 3401 3444 7447
mp 7443 7444 7448
intro 7449
mp 7384 7442 7450
mp 846 7451 1128
subst 297 4703 17 7380 7452
intro 7453
mp 847 1128 7454
= 70 510
imp 7456 89
all 7457
imp 7458 89
imp 906 7459
spec 837 17 7366
spec 7460 5 7461
mp 415 7462 1128
intro 7463
mp 848 7455 7464
intro 7465
intro 7466
gen 7467
gen 7468
gen 7469
mp 855 7379 7470
intro 7471
= 512 579
imp 7473 89
all 7474
imp 7475 89
* 127 64
= 7477 69
spec 7474 64 1128
* 142 2870
= 7480 1
* 367 5
* 510 17
= 7483 3401
refl 7482
law 7485
subst 7484 367 17 1128 7486
= 1 7483
spec 5965 1 5966
spec 3702 5 7489
subst 7488 7482 7477 7490 7486
subst 7481 7482 69 7487 7491
mp 7478 7479 7492
intro 7493
mp 7476 1128 7494
intro 7495
gen 7496
mp 444 1128 7497
intro 7498
dne 7499
intro 7500
gen 7501
gen 7502
gen 7503
mp 839 7472 7504
intro 7505
spec 97 5 1128
mp 815 1128 7507
mp 97 1128 1296
mp 808 1281 7307
intro 7510
intro 7511
gen 7512
mp 822 7509 7513
intro 7514
mp 825 7508 7515
intro 7516
intro 7517
gen 7518
gen 7519
mp 831 7506 7520
intro 7521
spec 92 5 1128
subst 453 5 1 1128 7523
intro 7524
gen 7525
gen 7526
mp 807 7522 7527
intro 7528
= 59 3473
imp 7530 89
all 7531
imp 7532 89
= 59 3571
imp 7534 89
all 7535
imp 7536 89
= 59 4425
imp 7538 89
all 7539
imp 7540 89
= 59 3650
imp 7542 89
all 7543
imp 7544 89
imp 7545 310
imp 7541 7546
all 7547
imp 7548 89
imp 7537 7549
imp 7550 89
imp 7551 89
imp 7533 7552
imp 7553 89
imp 7554 89
all 7555
= 59 4430
imp 7557 89
all 7558
imp 7559 89
imp 7560 420
all 7561
imp 7562 89
imp 310 7563
imp 7564 89
imp 7565 89
imp 7541 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
spec 738 5710 1128
spec 7571 3403 7572
= 70 2893
imp 7574 89
all 7575
imp 7576 89
= 367 3571
imp 7578 89
all 7579
imp 7580 89
= 367 3473
imp 7582 89
all 7583
imp 7584 89
mp 7551 1128 1128
intro 7586
intro 7587
mp 7553 1128 7588
intro 7589
dne 7590
mp 7548 1128 1128
intro 7592
intro 7593
mp 7550 7591 7594
intro 7595
dne 7596
spec 7547 17 7597
= 782 782
spec 7583 476 1128
refl 782
law 7601
mp 7599 7600 7602
intro 7603
mp 7585 7598 7604
= 787 787
spec 7579 142 1128
refl 787
law 7608
mp 7606 7607 7609
intro 7610
mp 7581 7605 7611
= 367 2963
imp 7613 89
all 7614
imp 7615 89
= 70 2963
imp 7617 89
all 7618
imp 7619 89
imp 453 2410
imp 537 7621
= 479 17
imp 7623 89
all 7624
imp 7625 89
imp 297 1848
imp 7626 7627
all 7628
spec 743 17 1128
spec 7629 5 7630
spec 7622 2893 7631
= 367 3650
imp 7633 89
all 7634
imp 7635 89
= 367 4425
imp 7637 89
all 7638
imp 7639 89
* 476 929
= 59 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 415
imp 7560 7646
= 70 3650
imp 7648 89
all 7649
imp 7650 89
all 7647
imp 7652 89
imp 7651 7653
= 70 4425
imp 7655 89
all 7656
imp 7657 89
imp 7654 89
imp 7659 89
imp 7658 7660
mp 7659 1128 1128
intro 7662
intro 7663
mp 7661 1128 7664
intro 7665
dne 7666
mp 7652 1128 1128
intro 7668
intro 7669
mp 7654 7667 7670
intro 7671
dne 7672
spec 7647 17 7673
mp 7640 7674 1128
mp 7636 7675 1128
mp 445 7632 7676
= 59 3159
imp 7678 89
all 7679
imp 7680 89
* 964 1
= 7682 477
imp 7683 89
all 7684
imp 7685 89
imp 297 7686
= 3591 966
imp 7688 89
all 7689
imp 7690 89
imp 297 7691
all 7692
spec 752 127 1128
spec 7693 1 7694
spec 7687 142 7695
imp 1197 772
imp 1242 7697
= 479 768
imp 7699 89
all 7700
imp 7701 89
all 7698
imp 7703 89
imp 7702 7704
= 479 929
imp 7706 89
all 7707
imp 7708 89
imp 7705 89
imp 7710 89
imp 7709 7711
mp 7710 1128 1128
intro 7713
intro 7714
mp 7712 1128 7715
intro 7716
dne 7717
mp 7703 1128 1128
intro 7719
intro 7720
mp 7705 7718 7721
intro 7722
dne 7723
spec 7698 1 7724
= 3700 4425
imp 7726 89
all 7727
imp 7728 89
imp 690 89
imp 5184 89
imp 7686 297
imp 7731 7732
imp 2869 89
imp 7691 297
imp 7734 7735
all 7736
spec 758 127 1128
spec 7737 1 7738
spec 7733 768 7739
mp 7730 7740 1128
= 1 510
refl 367
law 7743
subst 7742 367 5 1128 7744
mp 7658 1128 1128
intro 7746
intro 7747
mp 7661 1128 7748
intro 7749
dne 7750
subst 7560 5 367 7745 7751
mp 7729 7741 7752
mp 1197 7725 7753
= 3700 3650
imp 7755 89
all 7756
imp 7757 89
spec 7733 476 7739
mp 7730 7759 1128
mp 7651 1128 1128
intro 7761
intro 7762
mp 7654 7667 7763
intro 7764
dne 7765
subst 7645 5 367 7745 7766
mp 7758 7760 7767
mp 772 7754 7768
mp 550 7696 7769
subst 7681 367 5 1128 7770
mp 7620 7677 7771
mp 7616 1128 7772
intro 7773
gen 7774
mp 452 7612 7775
intro 7776
dne 7777
mp 7577 1128 7778
intro 7779
gen 7780
mp 7556 7573 7781
intro 7782
dne 7783
mp 796 1128 7784
intro 7785
= 3214 0
spec 49 17 1128
subst 7787 0 5 6540 7788
refl 2870
law 7790
subst 2891 2870 0 7789 7791
spec 102 1 1128
subst 297 0 2870 7792 7793
mp 796 1128 7794
intro 7795
mp 6515 7786 7796
intro 7797
dne 7798
intro 7799
intro 7800
intro 7801
gen 7802
gen 7803
gen 7804
gen 7805
gen 7806
mp 804 7529 7807
intro 7808
spec 443 1 1128
= 142 208
imp 7811 89
all 7812
spec 213 127 1128
mp 7730 7814 1128
= 163 17
* 163 208
= 7817 235
* 161 208
= 7819 6594
= 161 127
imp 7820 7821
* 941 208
= 7823 236
= 941 5
imp 7824 7825
all 7826
spec 244 163 1128
spec 7827 17 7828
spec 7822 1 7829
* 161 1
= 7831 367
* 161 476
= 7833 1
* 637 5
* 1643 17
= 7836 1
subst 7837 161 787 3531 1128
* 5 2893
= 1 7836
* 2893 5
* 2963 17
= 7842 1
* 127 5710
* 142 782
= 7845 1
* 3403 142
* 787 1
* 17 512
= 7848 7849
spec 3210 127 3211
spec 7850 142 7851
* 163 142
= 7833 2580
spec 3455 5 3456
refl 7853
law 7856
subst 7854 163 3403 7855 7857
= 1 7833
* 142 70
= 7831 7860
spec 5965 5 5966
spec 7861 142 7862
subst 7859 7853 7844 7863 7857
subst 7846 7853 7847 7858 7864
subst 7846 7847 7839 7852 7865
* 127 510
* 142 964
= 7868 512
refl 7867
law 7870
subst 7869 510 5710 5900 7871
* 2963 1
* 142 479
= 7873 7874
spec 5965 142 5966
spec 7875 5 7876
subst 7843 7867 7844 7872 7877
subst 7843 7844 7839 7866 7878
= 7836 3401
refl 7835
law 7881
subst 7880 637 2893 6301 7882
subst 7837 7841 7839 7879 7883
subst 7840 7835 7839 7884 7882
subst 7834 7847 7839 7852 7858
subst 7834 7839 7835 7885 7886
subst 7834 7835 787 7838 7887
subst 7832 142 208 1128 7888
mp 7818 7830 7889
mp 7816 1128 7890
intro 7891
gen 7892
mp 7813 7815 7893
intro 7894
dne 7895
mp 294 7810 7896
intro 7897
mp 445 1128 7898
intro 7899
gen 7900
mp 748 1128 7901
intro 7902
dne 7903
intro 7904
intro 7905
gen 7906
gen 7907
gen 7908
mp 759 7809 7909
intro 7910
* 637 1
= 7912 161
imp 7913 89
all 7914
imp 7915 89
spec 7914 1 1128
= 7835 1
* 142 163
= 7919 512
refl 3758
law 7921
subst 7920 70 5 1128 7922
* 1 792
= 1 7919
= 7919 1
* 127 3401
* 142 3403
= 7928 1
* 1 579
* 5 637
= 7931 59
refl 7930
law 7933
subst 7932 579 792 3457 7934
* 3214 17
* 5710 1
* 5 512
= 7937 7938
spec 85 127 3417
spec 7939 17 7940
* 367 17
* 510 127
= 7943 3214
refl 7942
law 7945
subst 7944 367 3214 7078 7946
= 1 7943
spec 3702 17 7489
subst 7948 7942 7927 7949 7946
subst 7929 7942 7936 7947 7950
subst 7929 7936 7930 7941 7951
subst 7929 7930 7924 7935 7952
subst 7920 70 3401 3444 7922
subst 7926 7927 7924 7953 7954
subst 7925 3758 7924 7955 7922
= 7841 1
* 17 3214
= 7844 1
* 3401 127
spec 3690 127 3691
* 70 127
= 7853 3454
refl 7962
law 7964
subst 7963 70 3401 3444 7965
= 1 7853
spec 3209 127 3705
subst 7967 7962 7958 7968 7965
subst 7959 7962 7960 7966 7969
subst 7959 7960 7924 7961 7970
= 7867 367
refl 3747
law 7973
subst 7972 367 3214 7078 7974
* 2893 1
* 127 512
= 7976 7977
spec 3703 127 3704
spec 7978 1 7979
subst 7957 3747 7958 7975 7980
subst 7957 7958 7924 7971 7981
= 7835 64
refl 745
law 7984
subst 7983 579 792 3457 7985
subst 7918 3746 7924 7982 7986
subst 7918 7924 3758 7956 7987
subst 7918 3758 163 7923 7988
mp 746 7917 7989
intro 7990
mp 7916 1128 7991
intro 7992
gen 7993
mp 296 1128 7994
intro 7995
dne 7996
intro 7997
gen 7998
gen 7999
gen 8000
mp 753 7911 8001
intro 8002
= 512 17
imp 8004 89
all 8005
imp 8006 89
= 479 127
imp 8008 89
all 8009
imp 8010 89
= 3701 17
spec 8009 59 1128
= 3372 1
* 964 5
= 8015 1
= 8015 64
refl 3700
law 8018
subst 8017 510 127 1128 8019
subst 8016 367 17 1128 8020
= 1 8015
= 7682 3374
all 3429
spec 86 142 1128
spec 8024 5 8025
spec 8023 1 8026
subst 8022 3700 3701 8027 8019
subst 8014 3700 17 8021 8028
mp 8012 8013 8029
intro 8030
mp 8011 1128 8031
intro 8032
gen 8033
mp 444 1128 8034
intro 8035
dne 8036
mp 8007 1128 8037
intro 8038
gen 8039
mp 444 1128 8040
intro 8041
dne 8042
intro 8043
intro 8044
gen 8045
gen 8046
gen 8047
mp 744 8003 8048
intro 8049
= 25 17
imp 8051 89
all 8052
imp 8053 89
imp 5000 89
all 8055
imp 8056 89
imp 1797 8057
= 25 142
imp 8059 89
all 8060
imp 8061 89
imp 8062 733
all 8063
spec 736 5 1128
spec 8064 5 8065
spec 8058 1 8066
spec 107 5 1128
mp 8054 8067 8068
gen 8069
gen 8070
mp 739 8050 8071
intro 8072
= 25 323
imp 8074 89
all 8075
imp 8076 89
imp 8077 733
all 8078
all 8079
imp 736 8080
all 8081
= 25 0
imp 8083 89
all 8084
imp 8085 89
imp 8086 733
all 8087
all 8088
ind 736
imp 415 311
all 8091
imp 8092 89
imp 92 8093
imp 8094 89
imp 8095 89
imp 310 8096
imp 8097 89
spec 731 1 1128
imp 310 4727
all 8100
imp 8101 89
imp 4726 8102
imp 8103 89
imp 8104 89
imp 297 8105
imp 8106 89
spec 305 5 1128
mp 8086 8108 1128
subst 386 5 0 8109 6539
spec 319 1 1128
subst 8107 0 5 8110 8111
mp 8098 8099 8112
intro 8113
intro 8114
gen 8115
gen 8116
mp 8089 8090 8117
imp 360 1961
= 368 17
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 345 8124
imp 8125 89
imp 366 8126
imp 8127 89
imp 8119 8128
imp 8129 89
imp 8130 89
all 8131
spec 407 1 1128
spec 406 5 8133
imp 720 89
all 8135
imp 8136 89
imp 567 89
all 8138
= 8 142
imp 8140 89
all 8141
imp 8142 89
= 25 476
imp 8144 89
all 8145
imp 8146 89
imp 8147 733
imp 4957 733
all 8149
spec 8150 1 1128
spec 8148 17 8151
= 7 610
imp 8153 89
all 8154
imp 8155 89
spec 410 1 1128
spec 409 127 8157
imp 1421 201
imp 700 8159
= 632 17
imp 8161 89
all 8162
imp 8163 89
imp 123 2143
imp 8164 8165
all 8166
spec 140 208 1128
spec 8167 17 8168
spec 8160 323 8169
mp 8127 1128 1128
intro 8171
intro 8172
mp 8129 1128 8173
intro 8174
dne 8175
= 0 17
imp 8177 89
= 2 127
imp 8179 89
all 8180
imp 8181 89
spec 1934 17 1935
spec 112 17 1128
mp 8182 8183 8184
subst 206 0 17 1128 5632
mp 360 1128 8186
intro 8187
mp 8178 8185 8188
mp 366 8176 8189
mp 345 1128 1128
intro 8191
intro 8192
mp 8125 8190 8193
intro 8194
dne 8195
mp 345 8170 8196
mp 4660 8197 1128
mp 8156 8158 8198
mp 8143 8152 8199
imp 4752 89
all 8201
imp 8202 89
spec 8201 1 1128
= 17 127
imp 5184 8205
+ 479 127
= 8207 142
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 636 8212
imp 8213 89
imp 1210 8214
imp 8215 89
imp 8206 8216
imp 8217 89
imp 419 2816
all 8219
imp 8220 89
imp 550 8221
imp 8222 89
imp 8223 89
imp 415 8224
imp 8225 89
imp 8226 4752
imp 8218 8227
= 5 142
imp 2869 8229
= 184 768
imp 8231 89
all 8232
imp 8233 89
+ 1168 17
= 8235 476
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8234 8240
imp 8241 89
imp 2876 8242
imp 8243 89
imp 8230 8244
imp 8245 89
imp 415 4962
all 8247
imp 8248 89
imp 772 8249
imp 8250 89
imp 8251 89
imp 310 8252
imp 8253 89
imp 8254 2824
imp 8246 8255
all 8256
imp 3120 691
= 184 929
imp 8259 89
all 8260
imp 8261 89
+ 1216 17
= 8263 127
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8262 8268
imp 8269 89
imp 3125 8270
imp 8271 89
imp 8258 8272
imp 8273 89
imp 1242 429
all 8275
imp 8276 89
imp 415 8277
imp 8278 89
imp 8279 89
imp 1197 8280
imp 8281 89
imp 5126 8282
imp 8274 8283
all 8284
all 8285
spec 725 127 1128
spec 8286 17 8287
spec 8257 5 8288
spec 8228 1 8289
mp 712 8290 1128
mp 567 8291 1128
mp 720 8204 8292
intro 8293
mp 8203 1128 8294
intro 8295
gen 8296
mp 8139 8200 8297
intro 8298
dne 8299
mp 8137 1128 8300
intro 8301
gen 8302
mp 8132 8134 8303
intro 8304
dne 8305
mp 733 1128 8306
intro 8307
subst 8107 0 5 6540 8111
mp 8098 8099 8309
intro 8310
mp 733 1128 8311
intro 8312
mp 6515 8308 8313
intro 8314
dne 8315
intro 8316
gen 8317
gen 8318
intro 8319
gen 8320
mp 8082 8118 8321
mp 737 8073 8322
intro 8323
imp 550 2816
all 8325
imp 8326 89
imp 550 8327
imp 8328 89
imp 8329 89
imp 419 8330
imp 8331 89
imp 8332 4752
imp 415 2816
all 8334
imp 8335 89
imp 550 8336
imp 8337 89
imp 8338 89
imp 310 8339
imp 8340 89
imp 3826 8341
all 8342
spec 440 17 1128
spec 8343 127 8344
spec 8333 1 8345
= 488 2496
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
= 2449 2806
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8226 8332
imp 8360 8361
+ 476 944
= 8363 1217
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 550 4962
all 8371
imp 8372 89
imp 772 8373
imp 8374 89
imp 8375 89
imp 419 8376
imp 8377 89
imp 8378 8254
imp 8370 8379
all 8380
+ 142 1884
= 8382 1886
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 419 5110
all 8390
imp 8391 89
imp 1197 8392
imp 8393 89
imp 8394 89
imp 415 8395
imp 8396 89
imp 8397 5126
imp 8389 8398
all 8399
all 8400
spec 572 127 1128
spec 8401 5 8402
spec 8381 17 8403
spec 8362 1 8404
imp 5184 361
+ 479 5
= 8407 142
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 646 8412
imp 8413 89
imp 1210 8414
imp 8415 89
imp 8406 8416
imp 8417 89
+ 17 966
= 8419 2806
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8418 8426
imp 385 5199
= 392 476
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 391 8433
imp 8434 89
imp 269 8435
imp 8436 89
imp 8428 8437
imp 8438 89
+ 768 367
= 464 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8439 8447
all 8448
spec 688 17 1128
spec 8449 127 8450
spec 8427 5 8451
mp 712 8452 1128
mp 8353 8405 8453
mp 567 8454 1128
mp 559 8346 8455
intro 8456
intro 8457
gen 8458
gen 8459
gen 8460
gen 8461
mp 726 8324 8462
intro 8463
imp 360 206
+ 163 1
= 8466 142
imp 8467 89
imp 578 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 366 8473
imp 8474 89
imp 8465 8475
imp 8476 89
imp 8477 89
all 8478
= 346 476
imp 8480 89
imp 345 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 269 8486
imp 8487 89
imp 597 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
spec 605 17 1128
spec 8493 5 8494
+ 476 512
= 511 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
spec 8501 1 1128
+ 5 70
+ 127 4712
= 8505 8506
spec 680 0 1128
= 464 1
+ 163 17
= 8510 1
+ 142 4702
= 1 8512
= 8512 1
add0 127
law 8515
= 8512 143
refl 8506
law 8518
subst 8517 4712 0 4826 8519
subst 8514 2414 127 8516 8520
subst 8513 8506 127 8521 8519
imp 360 5185
= 184 127
imp 8524 89
all 8525
imp 8526 89
+ 367 17
= 8528 142
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8527 8533
imp 8534 89
imp 366 8535
imp 8536 89
imp 8523 8537
imp 8538 89
imp 690 385
= 162 476
imp 8541 89
imp 646 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 696 8547
imp 8548 89
imp 8540 8549
imp 8550 89
imp 690 5199
= 4868 476
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 578 8557
imp 8558 89
imp 696 8559
imp 8560 89
imp 8552 8561
imp 8562 89
imp 8563 8467
imp 8551 8564
imp 5184 385
+ 964 1
= 8567 768
imp 8568 89
imp 1214 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 1210 8574
imp 8575 89
imp 8566 8576
imp 8577 89
imp 5184 5220
= 8407 768
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 646 8584
imp 8585 89
imp 1210 8586
imp 8587 89
imp 8579 8588
imp 8589 89
imp 8590 648
imp 8578 8591
all 8592
= 580 929
imp 8594 89
imp 578 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 366 8600
imp 8601 89
imp 574 8602
imp 8603 89
= 1 768
imp 360 8605
= 368 929
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 345 8611
imp 8612 89
imp 366 8613
imp 8614 89
imp 8606 8615
imp 8616 89
= 346 768
imp 8617 8618
imp 8604 8619
all 8620
all 8621
spec 676 127 1128
spec 8622 17 8623
spec 8593 1 8624
spec 8565 5 8625
mp 8477 8626 1128
mp 8539 8627 1128
subst 8511 127 8506 8522 8628
+ 3401 5
= 1 8510
= 8510 42
refl 392
law 8633
subst 8632 70 3401 3444 8634
subst 8631 392 8630 8635 8634
+ 5 3401
spec 2072 3401 2073
= 464 25
refl 8505
law 8640
subst 8639 70 3401 3444 8641
subst 8509 8637 8630 8638 8642
subst 8509 8630 392 8636 8643
subst 8509 392 8506 8629 8644
mp 8507 8508 8645
intro 8646
mp 682 8504 8647
intro 8648
mp 8503 1128 8649
intro 8650
gen 8651
mp 8479 8495 8652
intro 8653
dne 8654
intro 8655
gen 8656
gen 8657
gen 8658
mp 689 8464 8659
intro 8660
imp 690 360
+ 637 1
= 8663 476
imp 8664 89
imp 646 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 696 8670
imp 8671 89
imp 8662 8672
imp 8673 89
imp 8563 584
imp 8674 8675
imp 696 8676
imp 8590 651
imp 8578 8678
imp 1210 8679
all 8680
imp 8618 89
imp 345 8682
imp 8683 89
imp 8617 8684
imp 8604 8685
imp 366 8686
all 8687
all 8688
spec 670 127 1128
spec 8689 17 8690
spec 8681 5 8691
spec 8677 1 8692
mp 366 8693 8189
mp 591 8694 1128
mp 379 8695 1128
mp 347 1128 1128
intro 8697
intro 8698
mp 349 8696 8699
intro 8700
dne 8701
mp 347 1128 8702
intro 8703
+ 579 5
= 8705 1
mp 362 1128 1128
intro 8707
intro 8708
mp 378 1128 8709
intro 8710
dne 8711
mp 360 8712 1128
spec 3 1 1128
= 8705 13
= 579 1
spec 49 5 1128
= 579 3401
subst 8718 17 0 1128 7359
subst 8716 6577 0 8717 8719
refl 346
law 8721
subst 8715 69 0 8720 8722
subst 8706 2 1 8714 8723
subst 8706 1 127 8713 8724
mp 347 1128 8725
intro 8726
mp 754 8704 8727
intro 8728
dne 8729
intro 8730
intro 8731
gen 8732
gen 8733
gen 8734
gen 8735
mp 677 8661 8736
intro 8737
mp 588 1128 1128
intro 8739
intro 8740
mp 590 1128 8741
intro 8742
dne 8743
mp 366 8744 1128
= 8705 142
imp 8746 89
imp 700 8747
imp 8748 89
= 701 476
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 700 8754
imp 8755 89
imp 636 8751
imp 8757 89
= 6758 768
imp 8759 89
imp 1214 8760
imp 8761 89
= 127 1
imp 691 89
imp 8763 8764
+ 637 5
= 8766 476
imp 8767 89
imp 2135 8768
imp 8769 89
+ 1643 17
= 8771 768
imp 8772 89
imp 5048 8773
imp 8774 89
= 1329 768
imp 8776 89
imp 1214 8777
imp 8778 89
= 142 5
imp 8780 654
imp 8781 89
imp 8779 8782
imp 8775 8783
= 611 929
imp 8785 89
all 8786
imp 8787 89
+ 1608 127
= 8789 929
imp 8790 89
imp 8788 8791
imp 8792 89
+ 966 1
= 8794 929
imp 8795 89
imp 2913 8796
imp 8797 89
= 476 5
imp 8763 89
imp 8799 8800
imp 8801 89
imp 8798 8802
imp 8793 8803
all 8804
= 632 926
imp 8806 89
all 8807
imp 8808 89
+ 1618 17
= 8810 926
imp 8811 89
imp 8809 8812
imp 8813 89
= 7 926
imp 8815 89
all 8816
imp 8817 89
+ 944 1
= 8819 926
imp 8820 89
imp 8818 8821
imp 8822 89
= 768 5
imp 8824 654
imp 8825 89
imp 8823 8826
imp 8814 8827
all 8828
all 8829
= 632 1251
imp 8831 89
all 8832
imp 8833 89
= 3939 1251
imp 8835 89
imp 8834 8836
imp 8837 89
= 7 1251
imp 8839 89
all 8840
imp 8841 89
+ 1884 1
= 8843 1251
imp 8844 89
imp 8842 8845
imp 8846 89
imp 8847 656
imp 8838 8848
all 8849
all 8850
all 8851
= 638 2990
imp 8853 89
imp 636 8854
imp 8855 89
= 647 2990
imp 8857 89
imp 646 8858
imp 8859 89
imp 8860 656
imp 8856 8861
all 8862
all 8863
all 8864
all 8865
spec 663 476 1128
spec 8866 142 8867
spec 8852 127 8868
spec 8830 5 8869
spec 8805 1 8870
spec 8784 17 8871
mp 8770 8872 1128
mp 8758 8873 1128
mp 691 1128 1128
intro 8875
intro 8876
mp 8765 8874 8877
intro 8878
dne 8879
subst 8762 5 17 8880 1128
intro 8881
mp 636 1128 1128
mp 8750 8883 1128
intro 8884
mp 8758 8882 8885
mp 642 1128 8886
intro 8887
gen 8888
mp 8752 1128 8889
intro 8890
dne 8891
intro 8892
mp 8753 1128 1128
intro 8894
intro 8895
mp 8755 1128 8896
intro 8897
dne 8898
mp 8753 8893 8899
intro 8900
mp 700 1128 1128
intro 8902
intro 8903
mp 8755 1128 8904
intro 8905
dne 8906
mp 700 8901 8907
intro 8908
imp 690 8229
imp 696 8756
imp 8911 89
imp 8910 8912
mp 8911 1128 1128
intro 8914
intro 8915
mp 8913 1128 8916
intro 8917
dne 8918
mp 696 8919 1128
mp 8756 8909 8920
intro 8921
mp 581 1128 1128
intro 8923
intro 8924
mp 583 1128 8925
intro 8926
dne 8927
mp 581 8922 8928
intro 8929
mp 583 1128 2367
intro 8931
dne 8932
mp 578 8930 8933
intro 8934
mp 584 8935 1128
mp 8749 1128 8936
intro 8937
gen 8938
mp 586 8745 8939
intro 8940
dne 8941
intro 8942
intro 8943
intro 8944
gen 8945
gen 8946
gen 8947
gen 8948
mp 671 8738 8949
intro 8950
= 476 208
imp 8952 89
all 8953
spec 321 142 1128
= 265 323
imp 8956 89
all 8957
imp 8958 89
= 265 610
imp 8960 89
all 8961
imp 8962 89
imp 5058 273
imp 8963 8964
spec 1306 183 1307
spec 8965 142 8966
spec 1314 17 1315
mp 8182 8968 8184
mp 8959 8967 8969
intro 8883
intro 8971
mp 641 1128 8972
intro 8973
dne 8974
mp 636 8970 8975
mp 1210 8955 8976
= 142 17
imp 652 89
imp 8978 8979
imp 8980 89
= 611 6
imp 8982 89
all 8983
imp 8984 89
* 208 142
+ 8986 127
= 8987 768
imp 8988 89
imp 8985 8989
imp 8990 89
* 208 17
+ 8992 5
= 8993 768
imp 8994 89
imp 188 8995
imp 8996 89
= 128 476
imp 8998 89
all 8999
imp 9000 89
= 1469 127
imp 9002 89
all 9003
imp 9004 89
= 8 768
imp 9006 89
all 9007
imp 9008 89
= 476 1
imp 9009 9010
imp 1805 9011
spec 229 142 1128
spec 9012 17 9013
= 632 183
imp 9015 89
all 9016
imp 9017 89
* 6 127
+ 9019 17
= 9020 929
+ 58 142
= 9022 929
imp 9023 8143
imp 9021 9024
imp 9018 9025
= 611 323
imp 9027 89
all 9028
imp 9029 89
* 183 5
+ 9031 127
= 9032 926
* 183 1
+ 9034 476
= 9035 926
imp 9036 219
imp 9033 9037
imp 9030 9038
all 9039
= 1413 610
imp 9041 89
all 9042
imp 9043 89
* 323 5
+ 9045 142
= 9046 1251
+ 328 17
= 9048 1251
imp 9049 219
imp 9047 9050
imp 9044 9051
all 9052
all 9053
= 618 2990
= 621 2990
imp 9056 219
imp 9055 9057
imp 616 9058
all 9059
all 9060
all 9061
= 618 5291
= 621 5291
imp 9064 219
imp 9063 9065
imp 616 9066
all 9067
all 9068
all 9069
all 9070
spec 630 768 1128
spec 9071 1 9072
spec 9062 5 9073
spec 9054 127 9074
spec 9040 17 9075
spec 9026 142 9076
mp 188 9077 1128
mp 8994 9078 1128
mp 8988 9079 1128
mp 9005 9014 9080
= 1413 183
imp 9082 89
all 9083
imp 9084 89
* 6 476
+ 9086 142
= 9087 929
+ 58 17
= 9089 929
imp 9090 9009
imp 9088 9091
imp 9085 9092
= 1429 323
imp 9094 89
all 9095
imp 9096 89
+ 9031 476
= 9098 926
+ 9034 127
= 9100 926
imp 9101 219
imp 9099 9102
imp 9097 9103
all 9104
s 929
+ 9106 1
= 9107 610
imp 9108 89
all 9109
imp 9110 89
+ 9045 768
= 9112 1251
imp 9113 9050
imp 9111 9114
all 9115
all 9116
spec 9062 127 9073
spec 9117 5 9118
spec 9105 142 9119
spec 9093 17 9120
mp 8985 9121 1128
mp 8988 9122 1128
mp 8994 9123 1128
mp 9001 9081 9124
mp 8978 1128 9125
+ 8986 5
= 8987 9127
= 2606 42
imp 9129 8978
= 2657 13
imp 9131 8799
all 9132
spec 46 127 1128
spec 9133 5 9134
spec 9130 8986 9135
= 9087 1
= 929 1
= 9020 9089
refl 142
law 9140
subst 5220 142 17 9125 9141
refl 8993
law 9143
subst 9139 17 142 9142 9144
= 1 9020
subst 9146 8993 768 1128 9144
subst 9138 8993 9127 9145 9147
subst 9137 768 9127 9148 1128
mp 9128 9136 9149
mp 652 9126 9150
intro 9151
intro 9152
mp 8994 1128 1128
intro 9154
intro 9155
mp 8996 1128 9156
intro 9157
dne 9158
mp 8994 9153 9159
intro 9160
mp 188 1128 1128
intro 9162
intro 9163
mp 8996 1128 9164
intro 9165
dne 9166
mp 188 9161 9167
intro 9168
+ 3214 17
= 9170 929
imp 9171 89
imp 2143 9172
imp 9173 89
subst 9174 476 208 1128 1128
mp 8997 9169 9175
intro 9176
mp 8988 1128 1128
intro 9178
intro 9179
mp 8990 1128 9180
intro 9181
dne 9182
mp 8988 9177 9183
intro 9184
mp 8985 1128 1128
intro 9186
intro 9187
mp 8990 1128 9188
intro 9189
dne 9190
mp 8985 9185 9191
intro 9192
+ 2580 142
= 9194 929
imp 9195 89
imp 1425 9196
imp 9197 89
subst 9198 476 208 1128 1128
mp 8991 9193 9199
mp 8981 1128 9200
intro 9201
gen 9202
mp 8954 8977 9203
intro 9204
dne 9205
intro 9206
intro 9207
gen 9208
gen 9209
gen 9210
gen 9211
gen 9212
gen 9213
mp 664 8951 9214
intro 9215
* 612 17
+ 9217 142
s 9218
+ 9219 1
= 9220 9218
imp 9221 89
all 9222
imp 9223 89
spec 196 618 1128
* 612 5
+ 9226 127
+ 9227 1
= 9228 9218
imp 9229 89
all 9230
imp 9231 89
= 9220 9227
imp 9233 89
all 9234
imp 9235 89
* 1428 127
+ 9237 476
s 9238
+ 9239 1
* 1428 17
+ 9241 142
= 9240 9242
imp 9243 89
all 9244
imp 9245 89
+ 9242 1
= 9247 5
imp 9248 89
all 9249
imp 9250 89
= 9240 5
imp 9252 89
all 9253
imp 9254 89
imp 9251 9255
imp 9246 9256
* 9106 142
+ 9258 768
s 9259
+ 9260 1
= 9261 17
imp 9262 89
all 9263
imp 9264 89
= 9261 5
imp 9266 89
all 9267
imp 9268 89
imp 123 9269
imp 9265 9270
all 9271
s 618
spec 140 9273 1128
spec 9272 621 9274
spec 9257 618 9275
+ 9217 612
+ 9277 1
= 9278 9227
imp 9279 89
all 9280
imp 9281 89
= 9220 9277
imp 9283 89
all 9284
imp 9285 89
+ 9237 1428
= 9240 9287
imp 9288 89
all 9289
imp 9290 89
+ 9287 1
= 9292 5
imp 9293 89
all 9294
imp 9295 89
imp 9296 9255
imp 9291 9297
+ 617 610
spec 9272 9299 9274
spec 9298 621 9300
+ 9217 610
+ 9302 1
= 9303 9277
imp 9304 89
all 9305
imp 9306 89
= 9220 9302
imp 9308 89
all 9309
imp 9310 89
+ 9237 612
= 9240 9312
imp 9313 89
all 9314
imp 9315 89
+ 9312 1
= 9317 5
imp 9318 89
all 9319
imp 9320 89
imp 9321 9255
imp 9316 9322
+ 617 323
spec 9272 9324 9274
spec 9323 9299 9325
= 9273 9324
= 9219 1
imp 9328 9255
spec 125 9273 1128
spec 9329 9324 9330
= 1 9302
addS 617 127
law 9333
refl 9324
law 9335
subst 9332 9324 9273 9334 9336
mp 9327 9331 9337
mp 9311 9326 9338
+ 9217 1
= 9340 9217
imp 9341 89
all 9342
imp 9343 89
+ 9237 1
= 9345 9237
imp 9346 89
all 9347
imp 9348 89
+ 9237 5
= 9317 9350
imp 9351 89
all 9352
imp 9353 89
imp 1425 9354
imp 9349 9355
+ 9258 1
= 9357 9258
imp 9358 89
all 9359
imp 9360 89
+ 9258 17
+ 9362 1
+ 9258 5
= 9363 9364
imp 9365 89
all 9366
imp 9367 89
imp 123 9368
imp 9361 9369
all 9370
s 926
* 9372 476
+ 9373 1
= 9374 127
imp 9375 89
all 9376
imp 9377 89
+ 9373 17
+ 9379 1
= 9380 150
imp 9381 89
all 9382
imp 9383 89
imp 123 9384
imp 9378 9385
all 9386
all 9387
spec 159 617 1128
spec 9388 617 9389
spec 9371 323 9390
spec 9356 610 9391
spec 107 617 1128
mp 9344 9392 9393
mp 616 9394 1128
mp 9307 9339 9395
mp 9286 9301 9396
+ 9226 1
= 9398 9227
imp 9399 89
all 9400
imp 9401 89
= 9278 9226
imp 9403 89
all 9404
imp 9405 89
= 9292 9241
imp 9407 89
all 9408
imp 9409 89
+ 9241 1
= 9411 5
imp 9412 89
all 9413
imp 9414 89
imp 9415 9296
imp 9410 9416
+ 9258 9106
+ 9418 1
= 9419 17
imp 9420 89
all 9421
imp 9422 89
= 9419 5
imp 9424 89
all 9425
imp 9426 89
imp 123 9427
imp 9423 9428
all 9429
spec 140 9299 1128
spec 9430 620 9431
spec 9417 621 9432
* 612 183
+ 9434 1
= 9435 9226
imp 9436 89
all 9437
imp 9438 89
= 9278 9434
imp 9440 89
all 9441
imp 9442 89
* 1428 323
= 9292 9444
imp 9445 89
all 9446
imp 9447 89
+ 9444 1
= 9449 5
imp 9450 89
all 9451
imp 9452 89
imp 9453 9296
imp 9448 9454
* 610 6
spec 9430 9456 9431
spec 9455 620 9457
= 9299 9456
= 9277 1
imp 9460 9296
spec 125 9299 1128
spec 9461 9456 9462
= 1 9434
mulS 610 5
law 9465
refl 9456
law 9467
subst 9464 9456 9299 9466 9468
mp 9459 9463 9469
mp 9443 9458 9470
= 1413 612
imp 9472 89
all 9473
imp 9474 89
= 1429 1428
imp 9476 89
all 9477
imp 9478 89
* 1428 5
= 9449 9480
imp 9481 89
all 9482
imp 9483 89
imp 2143 9484
imp 9479 9485
= 9107 9106
imp 9487 89
all 9488
imp 9489 89
* 9106 17
+ 9491 1
* 9106 5
= 9492 9493
imp 9494 89
all 9495
imp 9496 89
imp 123 9497
imp 9490 9498
all 9499
+ 9372 1
= 9501 127
imp 9502 89
all 9503
imp 9504 89
* 9372 17
+ 9506 1
= 9507 163
imp 9508 89
all 9509
imp 9510 89
imp 123 9511
imp 9505 9512
all 9513
all 9514
spec 172 610 1128
spec 9515 610 9516
spec 9500 6 9517
spec 9486 1 9518
spec 107 610 1128
mp 9475 9519 9520
mp 201 9521 1128
mp 9439 9471 9522
mp 9406 9433 9523
= 621 621
spec 9400 17 1128
refl 621
law 9527
mp 9525 9526 9528
intro 9529
mp 9402 9524 9530
mp 9282 9397 9531
mp 9236 9276 9532
= 621 618
= 9227 1
imp 9535 9251
spec 125 621 1128
spec 9536 618 9537
= 1 9218
refl 618
law 9540
subst 9539 618 476 1128 9541
subst 9535 476 618 9542 1128
mp 9534 9538 9543
mp 9232 9533 9544
mp 9224 9225 9545
intro 9546
mp 201 9547 2784
intro 9548
dne 9549
intro 9550
intro 9551
intro 9552
gen 9553
gen 9554
gen 9555
gen 9556
gen 9557
gen 9558
mp 631 9216 9559
intro 9560
imp 1961 89
spec 225 1 1128
spec 224 5 9563
imp 136 89
imp 9565 6519
spec 221 5 1128
spec 9566 1 9567
mp 215 9568 1128
mp 219 9564 9569
imp 653 136
spec 125 5 1128
spec 9571 1 9572
subst 1961 1 5 1128 1963
mp 119 9573 9574
mp 123 1128 9575
intro 9576
mp 9562 9570 9577
intro 9578
gen 9579
gen 9580
mp 609 9561 9581
intro 9582
= 346 142
imp 9584 89
imp 345 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 273 9593
spec 358 5 1128
spec 9594 1 9595
subst 206 0 1 1128 5632
mp 206 1128 9597
intro 9598
mp 1929 1938 9599
mp 273 9596 9600
imp 8479 89
imp 690 206
imp 651 89
all 9604
imp 9605 89
imp 696 9606
imp 9607 89
imp 9603 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
spec 9611 5 1128
imp 584 8674
imp 651 8578
all 9616
imp 8684 8604
all 9618
all 9619
spec 595 127 1128
spec 9620 17 9621
spec 9617 5 9622
spec 9615 1 9623
mp 350 9624 1128
mp 591 9614 9625
intro 9626
mp 9613 1128 9627
intro 9628
gen 9629
mp 352 1128 9630
intro 9631
dne 9632
mp 9602 1128 9633
intro 9634
gen 9635
mp 355 9601 9636
intro 9637
dne 9638
mp 604 1128 9639
intro 9640
= 0 0
imp 206 9642
+ 4715 1
= 9644 17
imp 9645 89
imp 391 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 273 9651
imp 9652 89
imp 9643 9653
imp 9654 89
spec 602 0 1128
intro 5632
mp 9643 1128 9657
mp 273 1932 1128
mp 1928 9659 1964
intro 9660
dne 9661
intro 9662
mp 9652 9658 9663
intro 9664
mp 9655 9656 9665
intro 9666
mp 604 1128 9667
intro 9668
mp 207 9641 9669
intro 9670
dne 9671
gen 9672
gen 9673
mp 606 9583 9674
intro 9675
spec 1930 17 1931
imp 201 273
imp 6987 9678
spec 1306 208 1307
spec 9679 17 9680
spec 1314 1 1315
mp 112 9682 1937
mp 285 9681 9683
mp 349 1128 8193
intro 9685
dne 9686
mp 345 9684 9687
mp 366 9677 9688
mp 8177 9689 5647
intro 9690
dne 9691
intro 9692
mp 574 1128 9693
spec 585 1 1128
mp 350 9695 1128
intro 9696
intro 9697
mp 588 9694 9698
intro 9699
intro 9700
gen 9701
gen 9702
gen 9703
gen 9704
mp 596 9676 9705
intro 9706
+ 127 69
+ 0 70
= 9708 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
spec 474 1 1128
spec 473 5 9717
+ 142 69
= 9719 9709
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
+ 142 70
= 9708 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
+ 142 163
+ 476 367
= 9735 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
+ 476 163
+ 17 367
= 9744 9745
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
= 9735 9745
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9752 9759
imp 9743 9760
+ 476 510
= 9762 522
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
= 9762 513
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 520 9776
imp 9769 9777
all 9778
spec 508 1 1128
spec 507 5 9780
spec 9779 17 9781
spec 9761 0 9782
+ 127 70
= 9719 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
= 464 9736
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9752 9798
spec 532 1 1128
spec 531 17 9800
spec 9799 5 9801
+ 17 1168
= 2712 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 9752
imp 1193 9811
= 367 768
imp 9813 89
all 9814
imp 9815 89
+ 127 944
= 9817 2310
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 520
imp 9816 9825
all 9826
spec 542 1 1128
spec 541 127 9828
spec 9827 17 9829
spec 9812 5 9830
mp 556 1128 1128
intro 9832
intro 9833
mp 558 1128 9834
intro 9835
dne 9836
mp 555 9837 6494
intro 9838
dne 9839
mp 419 9831 9840
mp 487 9841 1128
mp 9791 9802 9842
mp 9734 9783 9843
spec 545 1 1128
spec 544 17 9845
mp 558 1128 6501
intro 9847
dne 9848
mp 415 9846 9849
mp 9726 9844 9850
mp 9716 9718 9851
mp 310 1128 9852
mp 419 1128 9840
imp 550 1198
all 9855
imp 9856 89
imp 1193 9857
imp 9858 89
imp 9859 89
imp 906 9860
mp 9859 1128 1128
intro 9862
intro 9863
mp 9861 1128 9864
intro 9865
dne 9866
mp 9856 1128 1128
intro 9868
intro 9869
mp 9858 9867 9870
intro 9871
dne 9872
spec 9855 1 9873
+ 476 69
= 9875 9709
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
spec 473 127 9717
= 9875 9727
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
+ 768 163
= 9891 9736
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
= 9891 9745
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9752 9905
imp 9898 9906
+ 929 510
= 9908 522
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
= 9908 513
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 520 9922
imp 9915 9923
all 9924
spec 507 127 9780
spec 9925 17 9926
spec 9907 0 9927
+ 476 70
= 9719 9929
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
spec 9799 127 9801
= 8363 2310
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 9752
imp 1189 9945
= 367 929
imp 9947 89
all 9948
imp 9949 89
imp 2327 520
imp 9950 9951
all 9952
spec 541 142 9828
spec 9953 17 9954
spec 9946 127 9955
mp 550 9956 1128
= 2720 2310
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 5218
spec 2337 127 2338
spec 9965 17 9966
mp 2719 9967 1128
mp 8360 9957 9968
mp 9936 9937 9969
mp 9890 9928 9970
mp 415 9846 1128
mp 9726 9971 9972
mp 9882 9883 9973
mp 419 9874 9974
mp 550 9975 1128
intro 9976
intro 9977
gen 9978
mp 561 9854 9979
intro 9980
mp 564 9853 9981
intro 9982
intro 9983
intro 9984
gen 9985
gen 9986
gen 9987
gen 9988
mp 573 9707 9989
intro 9990
= 511 2391
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
+ 17 4702
= 9999 465
imp 10000 89
all 10001
imp 10002 89
spec 9996 0 1128
+ 5 4712
= 10005 9709
spec 10001 1 1128
= 9999 1
= 163 1
+ 0 163
= 1 10010
= 10010 1
+ 0 3401
spec 3 3401 1128
= 10010 2
refl 9709
law 10016
subst 10015 70 3401 3444 10017
subst 10012 10013 3401 10014 10018
subst 10011 9709 3401 10019 10017
subst 10009 3401 9709 10020 3444
subst 7445 70 5 1128 7447
subst 653 70 9709 10021 10022
= 9999 25
refl 10005
law 10025
subst 10024 4712 0 4826 10026
subst 10008 2078 5 2083 10027
subst 10008 5 9709 10023 10028
mp 10006 10007 10029
intro 10030
mp 10003 10004 10031
intro 10032
mp 9998 1128 10033
intro 10034
gen 10035
mp 296 1128 10036
intro 10037
dne 10038
intro 10039
gen 10040
gen 10041
mp 546 9991 10042
intro 10043
= 8363 5084
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
+ 768 1884
+ 476 933
= 10052 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
* 929 579
+ 476 10061
= 10062 5084
imp 10063 89
all 10064
imp 10065 89
spec 10058 69 1128
* 768 69
+ 142 10068
+ 127 3592
= 10069 10070
spec 10064 70 1128
= 10062 1
* 1035 5
+ 142 10074
* 939 17
+ 476 10076
= 10077 1
+ 127 3591
* 939 5
+ 142 10080
= 10081 1
* 1 2648
+ 10083 127
* 929 163
+ 142 10085
= 1 10086
= 10086 1
+ 127 10083
spec 2607 10083 2608
= 10086 143
= 10085 1
* 768 3401
* 929 3403
= 10094 1
* 1 1035
* 5 939
= 10097 59
refl 10096
law 10099
subst 10098 1035 2648 3198 10100
* 2043 17
* 5 929
* 10103 1
* 5 1216
= 10104 10105
spec 85 768 3417
spec 10106 17 10107
* 1168 17
* 944 127
= 10110 3214
spec 3196 1 3197
refl 10109
law 10113
subst 10111 1168 2043 10112 10114
= 1 10110
spec 3227 1 3228
spec 3432 17 10117
subst 10116 10109 10093 10118 10114
subst 10095 10109 10102 10115 10119
subst 10095 10102 10096 10108 10120
subst 10095 10096 10083 10101 10121
= 10085 1216
refl 3592
law 10124
subst 10123 70 3401 3444 10125
subst 10092 10093 10083 10122 10126
refl 10070
law 10128
subst 10091 3592 10083 10127 10129
subst 10088 10089 10084 10090 10130
subst 10087 10070 10084 10131 10129
= 10081 143
= 10080 1
* 3556 5
= 10135 1
* 17 2043
* 127 10103
= 10138 1
* 3401 768
spec 3690 768 3691
* 70 768
* 163 929
= 10143 3195
refl 10142
law 10145
subst 10144 70 3401 3444 10146
= 1 10143
spec 3209 768 3705
subst 10148 10142 10137 10149 10146
subst 10139 10142 10140 10147 10150
subst 10139 10140 10083 10141 10151
* 127 944
= 10153 367
refl 3544
law 10155
subst 10154 1168 2043 10112 10156
* 127 1216
= 3559 10158
spec 3703 768 3704
spec 10159 1 10160
subst 10136 3544 10137 10157 10161
subst 10136 10137 10083 10152 10162
= 10080 64
refl 3591
law 10165
subst 10164 1035 2648 3198 10166
subst 10134 3543 10083 10163 10167
refl 10079
law 10169
subst 10133 3591 10083 10168 10170
subst 10082 10089 10084 10090 10171
subst 10082 10084 10070 10132 10172
+ 142 64
= 2449 10174
= 1 939
refl 1035
law 10177
subst 10176 1035 476 1128 10178
subst 10175 476 1035 10179 2631
subst 2628 10079 10070 10173 10180
subst 2655 480 10070 10181 1128
+ 476 3401
= 10077 10183
refl 10075
law 10185
subst 10184 1035 476 1128 10186
subst 10078 478 10070 10182 10187
+ 3188 142
= 1 10077
+ 142 3188
spec 2658 3188 2659
= 10077 1469
= 10076 1
* 2648 5
* 3556 17
= 10196 1
* 17 2586
* 127 3203
= 10199 1
* 2870 768
spec 3748 768 3749
* 69 768
* 579 929
= 10204 3195
refl 10203
law 10206
subst 10205 69 2870 3601 10207
= 1 10204
spec 3759 768 3760
subst 10209 10203 10198 10210 10207
subst 10200 10203 10201 10208 10211
subst 10200 10201 3188 10202 10212
* 17 966
* 127 1166
= 10215 367
refl 10214
law 10217
subst 10216 966 2586 3216 10218
spec 10159 5 10160
subst 10197 10214 10198 10219 10220
subst 10197 10198 3188 10213 10221
= 10076 3401
refl 10074
law 10224
subst 10223 1035 2648 3198 10225
subst 10194 10195 3188 10222 10226
subst 10193 10074 3188 10227 10186
subst 10078 10191 10189 10192 10228
subst 10190 10075 10189 10229 10186
= 10062 1469
= 10061 1
= 10061 1216
refl 10068
law 10234
subst 10233 69 2870 3601 10235
subst 10232 3022 3188 3234 10236
refl 10069
law 10238
subst 10231 10068 3188 10237 10239
subst 10073 10191 10189 10192 10240
subst 10073 10189 10075 10230 10241
subst 10073 10075 10070 10188 10242
mp 10071 10072 10243
intro 10244
mp 10066 10067 10245
intro 10246
mp 10060 1128 10247
intro 10248
gen 10249
mp 483 1128 10250
intro 10251
dne 10252
mp 10051 1128 10253
intro 10254
gen 10255
mp 486 1128 10256
intro 10257
dne 10258
mp 2456 1128 10259
intro 10260
gen 10261
mp 536 1128 10262
intro 10263
dne 10264
intro 10265
intro 10266
gen 10267
gen 10268
gen 10269
gen 10270
mp 543 10044 10271
intro 10272
spec 8358 1 1128
= 513 511
spec 8348 5 1128
+ 142 964
= 1 10277
refl 511
law 10279
subst 10278 511 513 1128 10280
mp 10275 10276 10281
intro 10282
mp 8350 10274 10283
intro 10284
mp 8360 1128 10285
intro 10286
gen 10287
mp 516 1128 10288
intro 10289
dne 10290
mp 8353 1128 10291
intro 10292
gen 10293
mp 519 1128 10294
intro 10295
dne 10296
intro 10297
gen 10298
gen 10299
gen 10300
mp 533 10273 10301
intro 10302
= 5102 10053
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
+ 926 2992
+ 768 2994
= 10311 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
* 926 148
+ 929 10320
= 10321 10053
imp 10322 89
all 10323
imp 10324 89
spec 10317 150 1128
* 929 150
+ 768 10327
* 929 25
+ 142 10329
= 10328 10330
spec 10323 25 1128
= 10321 1
+ 2740 944
+ 929 1698
+ 10335 931
= 10336 1
+ 476 1166
+ 10338 944
+ 768 3243
+ 10340 931
= 10341 1
+ 8363 1166
+ 768 931
+ 10344 3243
= 10345 1
+ 5084 1166
+ 476 1884
+ 10348 3243
= 10349 1
+ 3203 142
+ 3195 10351
* 926 150
+ 476 10353
= 1 10354
= 10354 1
+ 3195 3203
+ 142 10357
+ 4308 3967
+ 476 10359
= 10360 1
+ 142 3203
+ 3195 10362
+ 476 3967
+ 4308 10364
+ 4308 1
= 10365 10366
spec 2658 3203 2659
refl 10363
law 10369
subst 10367 10362 10351 10368 10370
+ 476 10366
+ 4308 1469
= 10372 10373
spec 7047 3195 7048
spec 10374 3203 10375
subst 10361 10363 10352 10371 10376
= 10354 1469
= 10353 1
* 929 42
* 926 1105
= 10381 1
+ 1216 1166
+ 1884 3243
= 10384 1
+ 3195 1166
+ 4308 3243
= 10387 10366
refl 10386
law 10389
subst 10388 1166 3203 4188 10390
= 10384 5438
refl 10383
law 10393
subst 10392 1216 3195 4324 10394
subst 10385 10386 10357 10391 10395
* 926 8
+ 1884 933
= 10397 10398
spec 4574 1 4575
spec 10399 17 10400
subst 10382 10383 10357 10396 10401
= 10353 933
spec 6413 1 6414
refl 10329
law 10405
subst 10403 25 42 10404 10406
subst 10379 10380 10357 10402 10407
refl 10330
law 10409
subst 10378 10329 10357 10408 10410
subst 10356 10358 10352 10377 10411
subst 10355 10330 10352 10412 10410
+ 3195 142
+ 10414 3203
+ 4308 476
+ 10416 3967
= 10417 1
+ 10416 1
= 10419 10373
+ 5862 5
+ 10421 1
+ 5862 8
= 10422 10423
all 10424
spec 23 3195 1128
spec 10425 142 10426
spec 10420 3203 10427
subst 10418 10363 10352 10371 10428
+ 10414 1166
+ 10416 3243
= 10431 10419
refl 10430
law 10433
subst 10432 1166 3203 4188 10434
= 10349 5438
= 10348 1
+ 142 3195
spec 2658 3195 2659
= 10348 1469
refl 5084
law 10441
subst 10440 1216 3195 4324 10442
subst 10437 10438 10414 10439 10443
refl 10347
law 10445
subst 10436 5084 10414 10444 10446
subst 10350 10430 10415 10435 10447
subst 10350 10415 10352 10429 10448
subst 10350 10352 10330 10413 10449
= 10345 5438
refl 10343
law 10452
subst 10451 8363 5084 1128 10453
subst 10346 10347 10330 10450 10454
+ 10103 3953
= 1 10345
+ 10103 476
+ 10458 3203
+ 6223 768
+ 10460 3967
= 10461 1
+ 10103 3988
+ 6223 3990
+ 6223 1
= 10464 10465
refl 10463
law 10467
subst 10466 3988 3953 3993 10468
+ 10460 1
+ 6223 1592
= 10470 10471
+ 6230 5
+ 10473 1
+ 6230 8
= 10474 10475
all 10476
spec 23 10103 1128
spec 10477 476 10478
spec 10472 3203 10479
subst 10462 10463 10456 10469 10480
+ 10458 1166
+ 10460 3243
= 10483 10470
refl 10482
law 10485
subst 10484 1166 3203 4188 10486
= 10344 1
+ 476 10103
spec 1594 10103 1595
= 10344 1592
spec 4186 5 4187
refl 8363
law 10493
subst 10491 944 10103 10492 10494
subst 10488 10489 10458 10490 10495
subst 10451 8363 10458 10496 10453
subst 10346 10482 10459 10487 10497
subst 10346 10459 10456 10481 10498
subst 10457 10343 10456 10499 10453
+ 3953 10103
+ 4230 6223
= 10502 1
+ 3203 10458
+ 3967 10465
+ 6223 4078
= 10505 10506
spec 4094 10103 4095
spec 10507 476 10508
+ 3203 10489
+ 768 6223
+ 3967 10511
= 10512 4078
refl 10510
law 10514
subst 10513 10489 10458 10490 10515
spec 4268 10103 4274
subst 10503 10510 10504 10516 10517
subst 10503 10504 10456 10509 10518
+ 3953 944
+ 4230 931
= 10521 4266
refl 10520
law 10523
subst 10522 944 10103 10492 10524
+ 1 931
= 10341 10526
= 10340 1
= 10340 1592
refl 10338
law 10530
subst 10529 1166 3203 4188 10531
subst 10528 3988 3953 3993 10532
refl 10339
law 10534
subst 10527 10338 3953 10533 10535
subst 10342 10520 10501 10525 10536
subst 10342 10501 10456 10519 10537
subst 10342 10456 10343 10500 10538
subst 10342 10343 10330 10455 10539
= 10336 10526
refl 10334
law 10542
subst 10541 2740 10338 1128 10543
subst 10337 10339 10330 10540 10544
+ 3556 768
+ 10103 10546
= 1 10336
+ 10546 10103
* 142 926
+ 10550 929
+ 10551 6223
= 10552 1
+ 10103 768
+ 3556 10554
+ 10550 10465
+ 10550 1
+ 6223 10557
= 10556 10558
* 476 1251
+ 10560 8
+ 10560 1
+ 5 10562
= 10561 10563
all 10564
spec 34 3556 1128
spec 10565 10103 10566
spec 10559 768 10567
+ 768 10103
+ 3556 10569
+ 929 6223
+ 10550 10571
= 10572 10557
spec 6054 10103 6055
refl 10570
law 10575
subst 10573 10569 10554 10574 10576
+ 10551 1
+ 10550 1685
= 10578 10579
+ 10560 5
+ 10581 1
= 10582 10561
all 10583
spec 23 3556 1128
spec 10584 768 10585
spec 10580 10103 10586
subst 10553 10570 10555 10577 10587
subst 10553 10555 10547 10568 10588
+ 10546 944
+ 10551 931
= 10591 10578
refl 10590
law 10593
subst 10592 944 10103 10492 10594
= 10335 1
+ 768 3556
spec 6054 3556 6055
= 10335 1685
spec 4186 127 4187
refl 2740
law 10601
subst 10599 939 3556 10600 10602
subst 10596 10597 10546 10598 10603
subst 10541 2740 10546 10604 10543
subst 10337 10590 10549 10595 10605
subst 10337 10549 10547 10589 10606
subst 10548 10334 10547 10607 10543
+ 10103 3556
+ 768 10609
+ 6223 10550
+ 929 10611
= 10612 1
+ 10103 10597
+ 929 10550
+ 6223 10615
= 10616 10465
refl 10614
law 10618
subst 10617 10597 10546 10598 10619
+ 929 10465
+ 6223 1685
= 10621 10622
spec 6066 10103 6067
spec 10623 3556 10624
subst 10613 10614 10547 10620 10625
= 10321 1685
= 10320 1
* 929 1105
* 926 1061
= 10630 1
+ 944 939
+ 931 1698
= 10633 1
+ 10103 939
+ 6223 1698
= 10636 10465
refl 10635
law 10638
subst 10637 939 3556 10600 10639
+ 1 1698
= 10633 10641
refl 10632
law 10643
subst 10642 944 10103 10492 10644
subst 10634 10635 10609 10640 10645
* 926 25
+ 931 933
= 10647 10648
spec 4574 5 4575
spec 10649 127 10650
subst 10631 10632 10609 10646 10651
= 10320 933
refl 10327
law 10654
subst 10653 150 1105 6163 10655
subst 10628 10629 10609 10652 10656
refl 10328
law 10658
subst 10627 10327 10609 10657 10659
subst 10333 10610 10547 10626 10660
subst 10333 10547 10334 10608 10661
subst 10333 10334 10330 10545 10662
mp 10331 10332 10663
intro 10664
mp 10325 10326 10665
intro 10666
mp 10319 1128 10667
intro 10668
gen 10669
mp 10047 1128 10670
intro 10671
dne 10672
mp 10310 1128 10673
intro 10674
gen 10675
mp 10050 1128 10676
intro 10677
dne 10678
mp 5091 1128 10679
intro 10680
gen 10681
mp 483 1128 10682
intro 10683
dne 10684
mp 5083 1128 10685
intro 10686
gen 10687
mp 486 1128 10688
intro 10689
dne 10690
intro 10691
intro 10692
gen 10693
gen 10694
gen 10695
gen 10696
mp 509 10303 10697
intro 10698
+ 127 161
= 512 10700
imp 10701 89
all 10702
imp 10703 89
= 512 161
imp 10705 89
all 10706
imp 10707 89
= 479 1452
imp 10709 89
all 10710
imp 10711 89
= 479 142
imp 10713 89
all 10714
imp 10715 89
imp 10712 10716
imp 1848 10717
spec 6955 17 6956
spec 10718 163 10719
= 163 163
spec 10706 5 1128
refl 163
law 10723
mp 10721 10722 10724
intro 10725
mp 10708 10720 10726
= 367 464
spec 10702 1 1128
= 510 1
= 1 10700
refl 464
law 10732
subst 10731 464 465 1128 10733
+ 0 510
= 1 10735
= 10735 1
+ 0 3214
spec 3 3214 1128
= 10735 2
refl 465
law 10741
subst 10740 367 3214 7078 10742
subst 10737 10738 3214 10739 10743
subst 10736 465 3214 10744 10742
subst 10730 3214 465 10745 7078
subst 10730 465 464 10734 10746
mp 10728 10729 10747
intro 10748
mp 10704 10727 10749
mp 537 1128 10750
intro 10751
gen 10752
mp 468 1128 10753
intro 10754
dne 10755
mp 445 1128 10756
intro 10757
gen 10758
mp 471 1128 10759
intro 10760
dne 10761
intro 10762
gen 10763
gen 10764
mp 475 10699 10765
intro 10766
+ 5 17
= 367 10768
imp 10769 89
all 10770
imp 10771 89
= 512 18
imp 10773 89
all 10774
imp 10775 89
imp 10776 2410
imp 8007 10777
= 479 18
imp 10779 89
all 10780
imp 10781 89
imp 10782 1848
imp 7626 10783
all 10784
spec 457 17 1128
spec 10785 1 10786
spec 10778 5 10787
mp 453 10788 1128
spec 2072 1 2073
subst 2410 8 13 10790 1128
mp 10772 10789 10791
intro 10792
intro 10793
gen 10794
gen 10795
gen 10796
mp 463 10767 10797
intro 10798
= 512 1082
imp 10800 89
all 10801
+ 2483 1
= 10803 142
imp 10804 89
all 10805
imp 10806 89
spec 102 142 1128
subst 1852 0 17 5647 10808
intro 10809
+ 0 142
= 2613 10811
imp 10812 89
all 10813
imp 10814 89
= 1453 4808
imp 10816 89
all 10817
imp 10818 89
= 143 0
imp 10820 89
all 10821
imp 10822 89
imp 10819 10823
spec 1475 0 1476
spec 10824 127 10825
= 10803 10811
imp 10827 89
all 10828
imp 10829 89
= 2613 2483
imp 10831 89
all 10832
imp 10833 89
+ 1572 1
= 10835 1587
imp 10836 89
all 10837
imp 10838 89
+ 1587 1
= 10840 5
imp 10841 89
all 10842
imp 10843 89
= 10835 5
imp 10845 89
all 10846
imp 10847 89
imp 10844 10848
imp 10839 10849
+ 0 127
+ 476 768
+ 10852 1
= 10853 17
imp 10854 89
all 10855
imp 10856 89
= 10853 5
imp 10858 89
all 10859
imp 10860 89
imp 123 10861
imp 10857 10862
all 10863
spec 140 1063 1128
spec 10864 1082 10865
spec 10850 10851 10866
= 1063 1082
= 2547 1
imp 10869 10848
spec 125 1063 1128
spec 10870 1082 10871
= 1 2483
spec 2607 17 2608
refl 1082
law 10875
subst 10873 1082 1063 10874 10876
mp 10868 10872 10877
mp 10834 10867 10878
= 143 10811
imp 10880 89
all 10881
imp 10882 89
= 10840 476
imp 10884 89
all 10885
imp 10886 89
imp 1793 10844
imp 10887 10888
+ 1589 1
= 10890 17
imp 10891 89
all 10892
imp 10893 89
= 10890 5
imp 10895 89
all 10896
imp 10897 89
imp 123 10898
imp 10894 10899
all 10900
spec 140 1082 1128
spec 10901 127 10902
spec 10889 10851 10903
mp 10807 10904 1128
= 127 10851
= 142 1
imp 10907 1793
spec 125 127 1128
spec 10908 10851 10909
= 1 10811
spec 3 127 1128
refl 10851
law 10913
subst 10911 10851 127 10912 10914
mp 10906 10910 10915
mp 10883 10905 10916
mp 10830 10879 10917
mp 10815 10826 10918
mp 4670 4794 10919
mp 360 10810 10920
intro 10921
= 1329 142
imp 10923 89
all 10924
imp 10925 89
= 10803 477
imp 10927 89
all 10928
imp 10929 89
= 10840 1035
imp 10931 89
all 10932
imp 10933 89
imp 1371 10844
imp 10934 10935
spec 10901 512 10902
spec 10936 127 10937
= 1082 512
= 2483 1
imp 10940 10844
spec 125 1082 1128
spec 10941 512 10942
= 1 477
refl 512
law 10945
subst 10944 512 1082 1128 10946
mp 10939 10943 10947
mp 10930 10938 10948
= 8567 142
imp 10950 89
all 10951
imp 10952 89
= 1329 964
imp 10954 89
all 10955
imp 10956 89
= 1363 963
imp 10958 89
all 10959
imp 10960 89
+ 963 1
= 10962 5
imp 10963 89
all 10964
imp 10965 89
imp 10966 1371
imp 10961 10967
spec 1385 510 1387
spec 10968 127 10969
= 1363 966
imp 10971 89
all 10972
imp 10973 89
imp 123 10974
imp 1675 10975
spec 6839 1 6853
spec 10976 5 10977
mp 1815 10978 6856
mp 219 10979 9569
mp 10957 10970 10980
= 510 127
= 964 1
imp 10983 10966
spec 125 510 1128
spec 10984 127 10985
mp 10982 10986 1128
mp 10953 10981 10987
mp 10926 10949 10988
mp 10807 10922 10989
mp 8011 1128 10990
intro 10991
= 1168 142
imp 10993 89
all 10994
imp 10995 89
spec 10994 1 1128
= 2496 2483
+ 1 966
= 10999 2606
= 966 142
imp 11000 11001
+ 1 1166
= 11003 13
= 1166 5
imp 11004 11005
all 11006
spec 46 479 1128
spec 11007 127 11008
spec 11002 142 11009
= 2712 1
+ 964 479
+ 963 966
= 11013 1
* 476 25
* 768 150
= 11016 1
= 11016 1168
refl 11015
law 11019
subst 11018 25 5 1128 11020
subst 11017 477 2483 1128 11021
= 1 11016
* 768 128
+ 963 1168
= 11024 11025
spec 2063 17 2064
spec 11026 1 11027
subst 11023 11015 11012 11028 11020
subst 11014 11015 2483 11022 11029
= 2712 10999
= 1 963
refl 964
law 11033
subst 11032 964 142 1128 11034
refl 2496
law 11036
subst 11031 142 964 11035 11037
subst 11011 11012 2483 11030 11038
mp 10998 11010 11039
mp 8008 10997 11040
intro 11041
mp 10996 1128 11042
intro 11043
gen 11044
mp 122 1128 11045
intro 11046
dne 11047
mp 8011 1128 11048
intro 11049
mp 215 10992 11050
intro 11051
dne 11052
mp 8011 1128 11053
intro 11054
gen 11055
mp 10802 1128 11056
intro 11057
dne 11058
mp 8007 1128 11059
intro 11060
gen 11061
mp 444 1128 11062
intro 11063
dne 11064
intro 11065
intro 11066
gen 11067
gen 11068
gen 11069
mp 458 10799 11070
intro 11071
mp 425 1128 1128
intro 11073
intro 11074
mp 427 1128 11075
intro 11076
dne 11077
mp 310 1128 1128
intro 11079
intro 11080
mp 424 11078 11081
intro 11082
dne 11083
mp 310 1128 11084
mp 427 1128 6501
intro 11086
dne 11087
mp 415 1128 11088
mp 419 6491 1128
mp 415 11090 1128
intro 11091
intro 11092
gen 11093
mp 431 11089 11094
intro 11095
mp 434 11085 11096
intro 11097
intro 11098
gen 11099
gen 11100
gen 11101
mp 441 11072 11102
intro 11103
+ 2075 1
= 11105 2071
imp 11106 89
all 11107
imp 11108 89
= 1453 18
imp 11110 89
all 11111
imp 11112 89
= 143 17
imp 11114 89
all 11115
imp 11116 89
imp 11113 11117
all 11118
spec 181 5 1128
spec 11119 1 11120
spec 179 51 11121
= 184 2071
imp 11123 89
all 11124
imp 11125 89
= 11105 183
imp 11127 89
all 11128
imp 11129 89
+ 127 51
+ 11131 1
= 11132 323
imp 11133 89
all 11134
imp 11135 89
= 11132 5
imp 11137 89
all 11138
imp 11139 89
imp 2143 11140
imp 11136 11141
+ 142 51
+ 11143 1
= 11144 17
imp 11145 89
all 11146
imp 11147 89
= 11144 5
imp 11149 89
all 11150
imp 11151 89
imp 123 11152
imp 11148 11153
all 11154
spec 140 2071 1128
spec 11155 6 11156
spec 11142 4198 11157
= 2071 6
imp 2077 11140
spec 125 2071 1128
spec 11160 6 11161
subst 6991 6 2028 2093 6993
subst 2077 2028 6 11163 2074
mp 11159 11162 11164
mp 11130 11158 11165
= 7 2071
imp 11167 89
all 11168
imp 11169 89
imp 201 2143
imp 9018 11171
spec 5061 208 5062
spec 11172 4198 11173
mp 188 11174 1128
= 208 4198
imp 4197 201
spec 125 208 1128
spec 11177 4198 11178
subst 4201 4198 265 4200 4215
subst 4197 265 4198 11180 4217
mp 11176 11179 11181
mp 11170 11175 11182
mp 11126 11166 11183
mp 11109 11122 11184
intro 11185
gen 11186
gen 11187
mp 411 11104 11188
intro 11189
imp 379 89
all 11191
imp 11192 89
imp 8563 89
all 11194
imp 11195 89
spec 11194 1 1128
imp 584 8563
imp 651 8590
all 11199
imp 8684 8617
all 11201
all 11202
spec 383 127 1128
spec 11203 17 11204
spec 11200 5 11205
spec 11198 1 11206
mp 350 11207 1128
mp 379 11197 11208
intro 11209
mp 11196 1128 11210
intro 11211
gen 11212
mp 352 1128 11213
intro 11214
dne 11215
mp 11193 1128 11216
intro 11217
gen 11218
mp 355 9601 11219
intro 11220
dne 11221
mp 406 1128 11222
intro 11223
= 5 5
imp 206 11225
+ 59 17
= 11227 17
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 201 11232
imp 11233 89
imp 273 11234
imp 11235 89
imp 11226 11236
imp 11237 89
spec 404 5 1128
intro 6539
mp 11226 1128 11240
mp 11235 11241 9663
intro 11242
mp 11238 11239 11243
intro 11244
mp 406 1128 11245
intro 11246
mp 207 11224 11247
intro 11248
dne 11249
gen 11250
gen 11251
mp 408 11190 11252
intro 11253
mp 362 1128 9693
mp 345 1128 9687
spec 370 5 1128
mp 349 1128 8699
intro 11258
dne 11259
mp 347 11257 11260
intro 11261
mp 372 11256 11262
intro 11263
intro 11264
mp 376 11255 11265
intro 11266
intro 11267
gen 11268
gen 11269
gen 11270
gen 11271
mp 384 11254 11272
intro 11273
spec 321 1 1128
mp 273 11275 1128
imp 8473 89
all 11277
imp 11278 89
imp 8486 89
all 11280
imp 11281 89
subst 386 5 208 1128 6539
= 7 183
imp 11284 89
all 11285
imp 11286 89
+ 9034 5
= 11288 142
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11287 11293
imp 11294 89
imp 11295 89
all 11296
spec 340 1 1128
spec 339 17 11298
+ 9045 1
= 11300 476
imp 11301 89
imp 8156 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
= 7 612
imp 11311 89
all 11312
imp 11313 89
+ 617 1
= 11315 768
imp 11316 89
imp 11314 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
spec 11323 1 1128
= 184 323
imp 11327 89
all 11328
imp 11329 89
imp 11330 11290
imp 11331 89
spec 11305 5 1128
mp 11330 1128 1128
mp 11289 11334 1128
intro 11335
mp 11332 11333 11336
intro 11337
mp 11307 11326 11338
intro 11339
mp 11325 1128 11340
intro 11341
gen 11342
mp 11291 1128 11343
intro 11344
dne 11345
intro 11346
mp 11292 1128 1128
intro 11348
intro 11349
mp 11294 1128 11350
intro 11351
dne 11352
mp 11292 11347 11353
intro 11354
mp 11287 1128 1128
intro 11356
intro 11357
mp 11294 1128 11358
intro 11359
dne 11360
mp 11287 11355 11361
intro 11362
mp 11295 11363 1128
mp 11310 1128 11364
intro 11365
gen 11366
mp 11297 11299 11367
intro 11368
dne 11369
subst 11282 208 5 11283 11370
mp 11279 1128 11371
intro 11372
gen 11373
mp 211 11276 11374
intro 11375
dne 11376
intro 11377
gen 11378
gen 11379
mp 359 11274 11380
intro 11381
= 329 183
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 327 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 339 11392
all 11393
= 11288 0
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 11287 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
ind 339
+ 58 0
= 11406 0
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 285 11411
imp 11412 89
spec 11402 0 1128
mp 285 1128 6819
* 208 0
+ 11416 0
= 11417 0
spec 11408 0 1128
* 6 0
+ 11420 0
= 11421 1
mul0 208
law 11423
add0 11416
law 11425
subst 11422 11416 0 11424 11426
mp 11418 11419 11427
intro 11428
mp 11410 11415 11429
intro 11430
mp 11413 11414 11431
intro 11432
mp 11404 11405 11433
+ 620 5
= 11435 323
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 8156 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
mp 333 1128 1128
intro 11446
intro 11447
mp 335 1128 11448
intro 11449
dne 11450
* 612 1
+ 11452 5
= 11453 610
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11314 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
= 6 323
imp 11464 89
s 183
+ 11466 1
= 11467 610
imp 11468 89
all 11469
imp 11470 89
+ 620 183
= 11472 323
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11471 11477
imp 11478 89
spec 11461 6 1128
= 184 610
imp 11481 89
all 11482
imp 11483 89
imp 2070 89
s 323
+ 11486 1
= 11487 5
imp 11488 89
all 11489
imp 11490 89
imp 11485 11491
imp 2143 11492
spec 225 6 1128
spec 11493 323 11494
mp 11484 11495 1128
mp 11465 11496 1128
mp 11471 1128 11497
+ 328 6
= 11499 183
spec 11474 1 1128
+ 617 183
= 11502 1
s 329
+ 617 17
s 11505
= 11506 208
refl 11504
law 11508
subst 11507 329 17 1128 11509
addS 328 5
law 11511
subst 11503 11504 183 11510 11512
mp 11500 11501 11513
intro 11514
mp 11476 11498 11515
intro 11516
mp 11479 11480 11517
intro 11518
mp 11463 1128 11519
intro 11520
+ 620 0
= 11522 323
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 8963 11527
imp 11528 89
spec 11461 0 1128
spec 285 127 1128
mp 8963 1128 11531
* 323 208
+ 11533 0
= 11534 183
spec 11524 208 1128
+ 9456 0
= 11537 1
+ 328 323
= 9299 1
+ 64 1
+ 64 183
= 11541 11542
= 1 610
subst 6991 6 323 1128 6993
refl 323
law 11546
subst 11544 323 6 11545 11547
+ 58 6
refl 11549
law 11550
subst 11543 6 323 11548 11551
subst 11540 11499 183 11513 11552
mulS 323 1
law 11554
add0 11533
law 11556
subst 11538 11533 11539 11555 11557
subst 11538 11539 183 11553 11558
mp 11535 11536 11559
intro 11560
mp 11526 11532 11561
intro 11562
mp 11529 11530 11563
intro 11564
mp 11463 1128 11565
intro 11566
mp 11465 11521 11567
intro 11568
dne 11569
mp 11463 1128 11570
intro 11571
gen 11572
mp 332 11451 11573
intro 11574
dne 11575
intro 11576
mp 327 1128 1128
intro 11578
intro 11579
mp 335 1128 11580
intro 11581
dne 11582
mp 327 11577 11583
mp 11445 1128 11584
intro 11585
gen 11586
mp 338 1128 11587
intro 11588
dne 11589
intro 11590
gen 11591
mp 11394 11434 11592
gen 11593
mp 341 11382 11594
intro 11595
spec 213 1 1128
mp 207 11597 9661
intro 11598
gen 11599
mp 322 11596 11600
intro 11601
mp 102 1128 7793
spec 92 1 1128
mp 92 1128 11604
intro 1128
intro 11606
gen 11607
mp 313 11605 11608
intro 11609
mp 316 11603 11610
intro 11611
gen 11612
mp 320 11602 11613
intro 11614
spec 229 1 1128
spec 228 0 11616
mp 304 11617 1128
mp 112 11618 1937
intro 11619
gen 11620
mp 306 11615 11621
intro 11622
= 8466 17
imp 11624 89
all 11625
imp 11626 89
= 128 163
imp 11628 89
all 11629
imp 11630 89
= 143 161
imp 11632 89
all 11633
imp 11634 89
= 162 5
imp 11636 89
all 11637
imp 11638 89
imp 11639 1421
imp 11635 11640
imp 123 1793
imp 1473 11642
all 11643
spec 140 17 1128
spec 11644 70 11645
spec 11641 5 11646
= 143 510
imp 11648 89
all 11649
imp 11650 89
imp 273 11651
spec 292 17 1128
spec 11652 1 11653
mp 273 11654 9600
mp 11631 11647 11655
imp 10009 11639
spec 125 70 1128
spec 11657 5 11658
mp 294 11659 1128
mp 11627 11656 11660
intro 11661
= 163 367
subst 11663 1 0 1128 7447
subst 10009 4712 0 4826 11664
subst 653 70 0 11665 10022
mp 385 1128 11666
intro 11667
mp 207 11662 11668
mp 132 1128 11669
intro 11670
gen 11671
mp 296 1128 11672
intro 11673
dne 11674
intro 11675
intro 11676
gen 11677
gen 11678
mp 301 11623 11679
intro 11680
+ 4703 1
= 11682 69
imp 11683 89
all 11684
imp 11685 89
= 25 4703
imp 11687 89
all 11688
imp 11689 89
= 128 4691
imp 11691 89
all 11692
imp 11693 89
+ 4691 1
= 11695 5
imp 11696 89
all 11697
imp 11698 89
imp 11699 136
imp 11694 11700
imp 123 1421
imp 11117 11702
all 11703
spec 140 5 1128
spec 11704 4713 11705
spec 11701 59 11706
= 5 4713
spec 9571 4713 9572
= 1 4703
refl 4713
law 11711
subst 11710 4713 5 4840 11712
mp 11708 11709 11713
mp 11690 11707 11714
= 11695 163
imp 11716 89
all 11717
imp 11718 89
imp 273 11719
imp 1797 11720
= 162 510
imp 11722 89
all 11723
imp 11724 89
imp 123 11725
imp 1801 11726
all 11727
= 8567 163
imp 11729 89
all 11730
imp 11731 89
imp 123 11732
imp 9005 11733
all 11734
all 11735
spec 172 5 1128
spec 11736 5 11737
spec 11728 51 11738
spec 11721 1 11739
mp 8054 11740 8068
mp 273 11741 1128
mp 11686 11715 11742
intro 11743
gen 11744
gen 11745
mp 293 11681 11746
intro 11747
gen 9683
mp 286 11748 11749
intro 11750
* 51 51
+ 11752 1
= 11753 69
imp 11754 89
all 11755
imp 11756 89
= 265 11752
imp 11758 89
all 11759
imp 11760 89
= 11753 5
imp 11762 89
all 11763
imp 11764 89
imp 11765 273
imp 11761 11766
spec 1306 11752 1307
spec 11767 59 11768
= 51 11752
= 51 1
imp 11771 273
spec 125 51 1128
spec 11772 11752 11773
= 1 11752
spec 56 51 1128
refl 11752
law 11777
subst 11775 11752 51 11776 11778
mp 11770 11774 11779
mp 11761 11769 11780
= 11753 163
imp 11782 89
all 11783
imp 11784 89
imp 273 11785
imp 366 11786
+ 4137 1
= 11788 510
imp 11789 89
all 11790
imp 11791 89
imp 123 11792
imp 696 11793
all 11794
= 11788 163
imp 11796 89
all 11797
imp 11798 89
imp 123 11799
imp 366 11800
all 11801
all 11802
spec 172 51 1128
spec 11803 5 11804
spec 11795 51 11805
spec 11787 1 11806
mp 269 11807 1128
mp 273 11808 1128
mp 11757 11781 11809
intro 11810
intro 11811
gen 11812
gen 11813
mp 281 11751 11814
intro 11815
+ 6412 17
= 11817 579
imp 11818 89
all 11819
imp 11820 89
+ 2606 127
= 11822 637
imp 11823 89
all 11824
imp 11825 89
+ 8 59
+ 11827 127
+ 11828 17
= 11829 579
spec 11824 11827 1128
+ 18 69
+ 11832 1
+ 11833 127
= 11834 637
+ 246 5
+ 246 17
+ 11832 11837
+ 11838 127
= 11839 1
+ 11827 11836
+ 11841 17
+ 11841 247
+ 11838 11836
= 11844 1
* 11836 247
* 11837 11836
= 11847 1
* 127 247
* 142 11836
= 11850 512
refl 11849
law 11852
subst 11851 247 17 1128 11853
* 1 11836
= 11847 11855
refl 11846
law 11857
subst 11856 11836 127 1128 11858
subst 11848 11849 579 11854 11859
+ 5 5
+ 64 11861
+ 1 11862
+ 1 11863
+ 51 11864
+ 51 11865
+ 51 11866
+ 51 11867
= 1 11847
+ 51 2028
+ 51 265
* 11870 11871
+ 51 2030
* 11873 11870
= 11874 1
+ 51 11863
+ 51 11876
+ 11871 11877
+ 17 17
+ 2870 11879
+ 5 11880
+ 51 11881
+ 51 11882
+ 11870 11883
= 11884 1
+ 265 11877
+ 51 11886
+ 2028 11883
+ 51 11888
= 11889 265
= 11888 1
+ 1 11877
+ 51 11892
+ 5 11883
+ 51 11894
= 11895 265
= 11894 1
+ 1 11876
+ 51 11898
+ 5 11882
+ 51 11900
= 11901 265
+ 5 265
+ 51 8
= 11903 11904
spec 34 1 1128
spec 33 51 11906
spec 11905 11863 11907
refl 11899
law 11909
subst 11902 11898 11865 11908 11910
spec 11905 11876 11907
subst 11897 11899 11866 11911 11912
refl 11893
law 11914
subst 11896 11892 11866 11913 11915
+ 2028 1
= 11917 11904
all 11918
spec 23 51 1128
spec 11919 1 11920
spec 11918 11877 11921
subst 11891 11893 11867 11916 11922
refl 11887
law 11924
subst 11890 11886 11867 11923 11925
+ 11870 1
+ 51 11917
= 11927 11928
spec 11919 265 11920
spec 11929 11877 11930
subst 11885 11887 11868 11926 11931
* 51 11871
* 2028 11871
+ 11933 11934
* 51 11870
* 2030 11870
+ 11936 11937
= 11938 1
+ 11871 11934
+ 11870 11937
= 11941 11927
= 11937 1
+ 11871 11862
+ 11870 11880
= 11945 1
+ 265 11862
+ 51 11947
+ 2028 11880
+ 51 11949
= 11950 265
spec 11918 11862 11921
refl 11948
law 11953
subst 11951 11947 11876 11952 11954
spec 11929 11862 11930
subst 11946 11948 11877 11955 11956
* 5 11871
+ 11933 11958
* 17 11870
+ 11936 11960
= 11961 1
+ 11871 11958
+ 11870 11960
= 11964 11927
= 11960 1
+ 5 4360
spec 4063 5 4064
* 5 265
+ 4713 11969
* 17 2028
+ 4703 11971
= 11972 1
+ 5 11969
+ 17 11971
= 11975 25
= 11971 1
+ 4713 59
+ 4703 69
= 11979 1
+ 5 59
+ 17 69
= 11982 25
= 70 3401
spec 66 5 1128
spec 11984 1 11985
refl 11981
law 11987
subst 11983 59 64 11986 11988
+ 1 69
= 11979 11990
refl 11978
law 11992
subst 11991 4713 5 4840 11993
subst 11980 11981 4381 11989 11994
* 17 265
+ 4703 70
= 11996 11997
* 127 8
+ 163 367
= 11999 12000
all 12001
spec 74 5 1128
spec 12002 51 12003
spec 11998 1 12004
subst 11977 11978 4381 11995 12005
subst 11977 4381 4360 4382 12006
refl 11974
law 12008
subst 11976 11969 4360 12007 12009
+ 1 11971
= 11972 12011
refl 11970
law 12013
subst 12012 4713 5 4840 12014
subst 11973 11974 11967 12010 12015
spec 11998 265 12004
subst 11966 11970 11967 12016 12017
subst 11966 11967 11862 11968 12018
refl 11963
law 12020
subst 11965 11958 11862 12019 12021
+ 1 11960
= 11961 12023
= 11936 1
* 51 265
+ 11752 12026
* 51 2028
+ 11752 12028
= 12029 1
+ 51 12026
+ 51 12028
= 12032 265
= 12028 1
+ 11752 55
+ 11752 4134
= 12036 1
+ 51 55
+ 51 4134
= 12039 265
spec 56 1 1128
refl 12038
law 12042
subst 12040 55 1 12041 12043
+ 1 4134
= 12036 12045
refl 12035
law 12047
subst 12046 11752 51 11776 12048
subst 12037 12038 265 12044 12049
= 12026 12035
spec 4161 51 4162
spec 12051 1 12052
subst 12034 12035 265 12050 12053
refl 12031
law 12055
subst 12033 12026 265 12054 12056
+ 1 12028
= 12029 12058
refl 12027
law 12060
subst 12059 11752 51 11776 12061
subst 12030 12031 11871 12057 12062
spec 12051 265 12052
subst 12025 12027 11871 12063 12064
refl 11959
law 12066
subst 12024 11933 11871 12065 12067
subst 11962 11963 11944 12022 12068
* 2030 1
+ 55 70
= 12070 12071
spec 4173 5 4174
spec 12072 11871 12073
subst 11943 11959 11944 12069 12074
subst 11943 11944 11877 11957 12075
refl 11940
law 12077
subst 11942 11934 11877 12076 12078
+ 1 11937
= 11938 12080
refl 11935
law 12082
subst 12081 11933 11871 12065 12083
subst 11939 11940 11878 12079 12084
* 11873 1
+ 55 12070
= 12086 12087
spec 4173 2028 4174
spec 12088 11871 12089
subst 11875 11935 11878 12085 12090
subst 11875 11878 11868 11932 12091
* 11870 247
* 11873 11836
= 12094 12086
= 11836 1
+ 51 51
+ 12097 1
= 12098 11871
spec 11919 51 11920
spec 12099 1 12100
= 11836 13
= 1 12097
= 12097 1
+ 51 0
s 12105
= 12106 208
add0 51
law 12108
refl 12106
law 12110
subst 12107 12105 51 12109 12111
addS 51 0
law 12113
subst 12104 12106 246 12112 12114
refl 12097
law 12116
subst 12103 12097 246 12115 12117
refl 247
law 12119
subst 12102 246 12097 12118 12120
subst 12096 12098 11871 12101 12121
refl 12093
law 12123
subst 12095 247 11871 12122 12124
= 11837 1
+ 12097 5
spec 12099 5 12100
= 11837 42
refl 11836
law 12130
subst 12129 246 12097 12118 12131
subst 12126 12127 11870 12128 12132
subst 11856 11836 11870 12133 11858
subst 11848 12093 11872 12125 12134
subst 11848 11872 11868 12092 12135
subst 11869 11846 11868 12136 11858
+ 11877 11871
+ 11883 11870
= 12139 1
+ 11876 11871
+ 51 12141
+ 11882 11870
+ 51 12143
= 12144 265
= 12143 1
+ 11863 11871
+ 51 12147
+ 11881 11870
+ 51 12149
= 12150 265
= 12149 1
+ 11862 11871
+ 1 12153
+ 11880 11870
+ 5 12155
= 12156 8
= 12155 1
+ 1 11861
+ 51 12159
+ 51 12160
+ 64 12161
+ 5 11879
+ 51 12163
+ 51 12164
+ 2870 12165
= 12166 1
+ 64 12160
+ 51 12168
+ 2870 12164
+ 51 12170
= 12171 265
= 12170 1
+ 64 12159
+ 51 12174
+ 2870 12163
+ 51 12176
= 12177 265
+ 2870 8
+ 5 3978
= 12179 12180
+ 792 1
+ 5 12182
= 4296 12183
all 12184
spec 34 64 1128
spec 12185 1 12186
spec 12181 11861 12187
refl 12175
law 12189
subst 12178 12174 11863 12188 12190
+ 2870 265
+ 51 3978
= 12192 12193
spec 12185 51 12186
spec 12194 12159 12195
subst 12173 12175 11876 12191 12196
refl 12169
law 12198
subst 12172 12168 11876 12197 12199
spec 12194 12160 12195
subst 12167 12169 11877 12200 12201
+ 11861 11871
+ 64 12203
+ 11879 11870
+ 2870 12205
= 12206 3978
= 12205 1
+ 51 13
+ 51 12209
+ 5 12210
+ 51 10768
+ 51 12212
+ 17 12213
= 12214 1
+ 5 12209
+ 51 12216
+ 17 12212
+ 51 12218
= 12219 265
= 12218 1
+ 5 13
+ 51 12222
+ 17 10768
+ 51 12224
= 12225 265
spec 4054 1 4055
spec 32 5 12227
refl 12223
law 12229
subst 12226 12222 12159 12228 12230
+ 17 265
+ 51 25
= 12232 12233
spec 4054 51 4055
spec 12234 13 12235
subst 12221 12223 12160 12231 12236
refl 12217
law 12238
subst 12220 12216 12160 12237 12239
spec 12234 12209 12235
subst 12215 12217 12161 12240 12241
+ 5 11871
+ 5 12243
+ 17 11870
+ 17 12245
= 12246 25
= 12245 1
+ 51 11903
+ 17 2028
+ 51 12250
= 12251 265
= 12250 1
+ 51 18
= 12254 265
refl 11904
law 12256
subst 12255 8 13 10790 12257
spec 12234 1 12235
subst 12253 11904 12209 12258 12259
refl 12249
law 12261
subst 12252 11903 12209 12260 12262
spec 12234 265 12235
subst 12248 12249 12210 12263 12264
refl 12244
law 12266
subst 12247 12243 12210 12265 12267
+ 11879 1
+ 17 25
= 12269 12270
spec 4106 5 4107
spec 12271 11871 12272
subst 12208 12244 12211 12268 12273
subst 12208 12211 12161 12242 12274
refl 12204
law 12276
subst 12207 12203 12161 12275 12277
+ 11880 1
+ 2870 12269
= 12279 12280
spec 4298 11861 4299
spec 12281 11871 12282
subst 12158 12204 12162 12278 12283
subst 12158 12162 11877 12202 12284
refl 12154
law 12286
subst 12157 12153 11877 12285 12287
+ 11881 1
+ 5 12279
= 12289 12290
spec 23 1 1128
spec 22 11862 12292
spec 12291 11871 12293
subst 12152 12154 11892 12288 12294
subst 12152 11892 11866 11913 12295
refl 12148
law 12297
subst 12151 12147 11866 12296 12298
+ 11882 1
+ 51 12289
= 12300 12301
spec 11919 11863 11920
spec 12302 11871 12303
subst 12146 12148 11867 12299 12304
refl 12142
law 12306
subst 12145 12141 11867 12305 12307
+ 11883 1
+ 51 12300
= 12309 12310
spec 11919 11876 11920
spec 12311 11871 12312
subst 12140 12142 11868 12308 12313
+ 11877 247
+ 11883 11836
= 12316 12309
refl 12315
law 12318
subst 12317 247 11871 12122 12319
+ 1 11836
= 11844 12321
= 11838 1
+ 1 4360
+ 12324 11870
+ 5 4362
+ 12326 11873
= 12327 1
+ 51 11862
+ 51 12329
+ 1 12330
+ 51 11880
+ 51 12332
+ 5 12333
= 12334 1
+ 1 12329
+ 51 12336
+ 5 12332
+ 51 12338
= 12339 265
spec 11905 11862 11907
refl 12337
law 12342
subst 12340 12336 11876 12341 12343
spec 11905 12329 11907
subst 12335 12337 11877 12344 12345
+ 4360 11870
+ 1 12347
+ 4362 11873
+ 5 12349
= 12350 8
= 12349 1
+ 51 11861
+ 51 12353
+ 64 12354
+ 51 11879
+ 51 12356
+ 2870 12357
= 12358 1
+ 64 12353
+ 51 12360
+ 2870 12356
+ 51 12362
= 12363 265
spec 12194 11861 12195
refl 12361
law 12366
subst 12364 12360 12329 12365 12367
spec 12194 12353 12195
subst 12359 12361 12330 12368 12369
+ 5 11870
+ 64 12371
+ 17 11873
+ 2870 12373
= 12374 3978
= 12373 1
+ 5 2028
+ 51 12377
+ 17 2030
+ 51 12379
= 12380 265
spec 12234 5 12235
refl 12378
law 12383
subst 12381 12377 12353 12382 12384
spec 12234 2028 12235
subst 12376 12378 12354 12385 12386
refl 12372
law 12388
subst 12375 12371 12354 12387 12389
+ 4362 1
= 12391 4062
spec 4298 5 4299
spec 12392 11870 12393
subst 12352 12372 12355 12390 12394
subst 12352 12355 12330 12370 12395
refl 12348
law 12397
subst 12351 12347 12330 12396 12398
+ 12326 1
+ 5 12391
= 12400 12401
spec 22 4360 12292
spec 12402 11870 12403
subst 12328 12348 12331 12399 12404
subst 12328 12331 11877 12346 12405
+ 12324 11836
+ 12326 11837
= 12408 12400
refl 12407
law 12410
subst 12409 11836 11870 12133 12411
+ 1 11837
= 11838 12413
= 11832 1
+ 13 64
+ 10768 2870
= 12417 1
+ 1 4381
+ 17 2870
+ 5 12420
= 12421 8
refl 12419
law 12423
subst 12422 4381 4360 4382 12424
+ 10768 1
= 12426 31
spec 22 5 12292
spec 12427 64 12428
subst 12418 12419 12324 12425 12429
+ 13 59
+ 10768 69
= 12432 12426
refl 12431
law 12434
subst 12433 59 64 11986 12435
= 11832 11990
refl 11827
law 12438
subst 12437 8 13 10790 12439
subst 12415 12431 12416 12436 12440
subst 12415 12416 12324 12430 12441
refl 11841
law 12443
subst 12414 11827 12324 12442 12444
subst 12323 12407 12325 12412 12445
subst 12323 12325 11877 12406 12446
refl 11843
law 12448
subst 12322 11841 11877 12447 12449
subst 11845 12315 12138 12320 12450
subst 11845 12138 11868 12314 12451
subst 11845 11868 11846 12137 12452
subst 11845 11846 579 11860 12453
+ 11838 1
= 11839 12455
= 1 11836
subst 12457 247 17 1128 12120
refl 11842
law 12459
subst 12456 17 247 12458 12460
subst 11840 11843 579 12454 12461
subst 11840 11842 579 12462 12460
subst 11835 11836 127 1128 12463
mp 11830 11831 12464
intro 12465
mp 11826 1128 12466
intro 12467
gen 12468
mp 250 1128 12469
intro 12470
dne 12471
mp 11821 1128 12472
intro 12473
gen 12474
mp 250 1128 12475
intro 12476
dne 12477
intro 12478
intro 12479
gen 12480
gen 12481
mp 264 11816 12482
intro 12483
imp 132 89
= 236 235
= 235 6594
imp 12487 8205
imp 962 12488
= 6594 236
imp 12490 652
imp 11117 12491
all 12492
spec 241 5 1128
spec 12493 17 12494
spec 12489 1 12495
imp 1421 89
imp 12497 8143
spec 221 17 1128
spec 12498 5 12499
mp 12485 12500 1128
mp 730 12496 12501
* 127 6
= 1 12503
refl 235
law 12505
subst 12504 235 236 1128 12506
mp 12486 12502 12507
subst 386 5 17 12508 6539
mp 37 1128 12509
intro 12510
= 6594 235
= 127 17
imp 12512 12513
imp 147 12514
* 142 208
= 12516 236
imp 12517 8780
imp 1473 12518
all 12519
spec 241 17 1128
spec 12520 5 12521
spec 12515 1 12522
mp 132 12523 1128
mp 237 12524 1128
mp 37 1128 12525
intro 12526
mp 12485 12511 12527
intro 12528
dne 12529
intro 12530
gen 12531
gen 12532
gen 12533
mp 245 12484 12534
intro 12535
* 1 6
= 12537 0
= 142 143
= 1 2512
refl 2414
law 12541
subst 12540 2414 127 8516 12542
subst 12539 0 1 1964 12543
subst 10907 128 17 1128 12544
intro 12545
= 11541 0
= 3978 0
imp 12548 206
spec 233 64 1128
spec 12549 1 12550
+ 2870 5
= 12552 1
* 5 183
= 1 12554
mulS 1 5
law 12556
refl 12537
law 12558
subst 12555 12537 11541 12557 12559
subst 12553 12537 0 1128 12560
mp 12547 12551 12561
mp 206 12546 12562
intro 12563
+ 12503 12537
+ 12503 0
= 12565 12566
+ 1 12554
= 12568 4203
= 12554 0
imp 12569 12570
* 17 323
+ 1 12572
= 12573 13
= 12572 5
imp 12574 12575
all 12576
spec 46 12537 1128
spec 12577 0 12578
spec 12571 12503 12579
* 142 183
+ 12581 12554
= 12582 1
* 128 6
* 1452 183
= 12585 1
* 17 6
* 127 183
= 12588 1
+ 12581 0
= 1 12590
add0 12503
law 12592
refl 12566
law 12594
subst 12591 12566 12503 12593 12595
= 1 12581
refl 12503
law 12598
subst 12597 12503 12587 1128 12599
subst 12589 12503 12566 12596 12600
* 1 183
= 12585 12602
refl 12584
law 12604
subst 12603 128 17 1128 12605
subst 12586 12587 12566 12601 12606
+ 3403 127
+ 64 12608
+ 1 12609
= 1 12585
* 6412 2028
+ 5 142
* 12613 2030
= 12614 1
+ 1 64
+ 12616 12608
+ 5 2870
+ 12618 1
= 12619 12180
spec 22 64 12292
spec 12620 12608 12621
* 1 2028
* 127 2028
+ 12623 12624
* 5 2030
* 142 2030
+ 12626 12627
= 12628 1
+ 12616 12624
+ 12618 12627
= 12631 12619
= 12627 1
+ 127 3403
spec 2607 3403 2608
+ 4691 163
+ 7072 161
= 12637 1
+ 127 163
+ 142 161
= 12640 143
refl 12639
law 12642
subst 12641 163 3403 7855 12643
+ 1 161
= 12637 12645
refl 12636
law 12647
subst 12646 4691 127 7084 12648
subst 12638 12639 12634 12644 12649
spec 7091 5 7097
subst 12633 12636 12634 12650 12651
subst 12633 12634 12608 12635 12652
refl 12630
law 12654
subst 12632 12624 12608 12653 12655
+ 1 12627
= 12628 12657
= 12626 1
+ 52 64
+ 4713 2870
= 12661 4385
spec 53 1 1128
refl 12660
law 12664
subst 12662 52 1 12663 12665
= 11969 11978
spec 73 51 4125
spec 12667 5 12668
subst 12659 12660 12616 12666 12669
refl 12625
law 12671
subst 12658 12623 12616 12670 12672
subst 12629 12630 12617 12656 12673
* 12613 1
+ 59 512
= 12675 12676
spec 80 1 1128
spec 79 127 12678
spec 12677 2028 12679
subst 12615 12625 12617 12674 12680
subst 12615 12617 12610 12622 12681
* 6412 6
* 12613 183
= 12684 12675
refl 12683
law 12686
subst 12685 6 2028 2093 12687
spec 2607 1 2608
subst 12603 128 6412 12689 12605
subst 12586 12683 12612 12688 12690
subst 12586 12612 12610 12682 12691
subst 12611 12584 12610 12692 12605
+ 12608 12616
+ 787 142
+ 12695 12618
= 12696 1
+ 64 127
+ 1 12698
+ 3403 12699
+ 2870 142
+ 5 12701
+ 787 12702
= 12703 1
+ 3403 12698
+ 1 12705
+ 787 12701
+ 5 12707
= 12708 8
+ 787 3978
+ 787 1
+ 2870 12711
= 12710 12712
+ 3571 8
+ 5 3572
= 12714 12715
all 12716
spec 34 3403 1128
spec 12717 64 12718
spec 12713 127 12719
refl 12706
law 12721
subst 12709 12705 12609 12720 12722
+ 787 8
+ 5 12711
= 12724 12725
spec 12717 1 12718
spec 12726 12698 12727
subst 12704 12706 12610 12723 12728
+ 127 12616
+ 3403 12730
+ 142 12618
+ 787 12732
= 12733 12711
= 12732 1
+ 127 64
+ 1 12736
+ 142 2870
+ 5 12738
= 12739 8
spec 2607 64 2608
refl 12737
law 12742
subst 12740 12736 12698 12741 12743
spec 7163 1 7164
spec 2596 64 12745
subst 12735 12737 12699 12744 12746
refl 12731
law 12748
subst 12734 12730 12699 12747 12749
+ 12695 1
+ 787 143
= 12751 12752
+ 3571 5
+ 12754 1
= 12755 12714
all 12756
spec 23 3403 1128
spec 12757 127 12758
spec 12753 12616 12759
subst 12697 12731 12700 12750 12760
subst 12697 12700 12610 12729 12761
+ 12608 12537
+ 12695 12554
= 12764 12751
= 12554 1
= 12554 59
subst 12767 6 2028 2093 12559
subst 12766 12623 12616 12670 12768
refl 12763
law 12770
subst 12765 12537 12616 12769 12771
= 12582 12568
= 12581 1
= 12581 512
subst 12775 6 2028 2093 12599
subst 12774 12624 12608 12653 12776
refl 12565
law 12778
subst 12773 12503 12608 12777 12779
subst 12583 12763 12694 12772 12780
subst 12583 12694 12610 12762 12781
subst 12583 12610 12584 12693 12782
subst 12583 12584 12566 12607 12783
mp 12567 12580 12784
mp 12538 12564 12785
mp 12513 1128 12786
intro 12787
gen 12788
mp 131 1128 12789
intro 12790
dne 12791
intro 12792
intro 12793
gen 12794
gen 12795
gen 12796
mp 242 12536 12797
intro 12798
+ 5 208
= 12800 0
= 208 0
imp 12801 12802
imp 232 12803
all 12804
= 4203 0
imp 12806 9642
ind 232
mp 12807 12808 9657
= 9 0
nz 8
law 12811
s 18
= 12813 1
+ 17 6
= 1 12815
addS 5 1
law 12817
refl 12800
law 12819
subst 12816 12800 9 12818 12820
subst 12814 12800 0 1128 12821
mp 12810 12812 12822
intro 12823
dne 12824
intro 12825
intro 12826
gen 12827
mp 12805 12809 12828
gen 12829
mp 234 12799 12830
intro 12831
= 184 17
imp 12833 89
all 12834
imp 12835 89
spec 196 5 1128
spec 5061 1 5062
spec 8166 5 12838
imp 654 2143
imp 136 12840
spec 225 5 1128
spec 12841 1 12842
mp 123 12843 1128
mp 202 12844 1128
mp 201 12839 12845
mp 219 12846 1128
mp 12836 12837 12847
intro 12848
dne 12849
intro 12850
intro 12851
gen 12852
gen 12853
mp 230 12832 12854
intro 12855
mp 207 11597 1128
spec 1410 1 1128
+ 610 5
= 12859 1
= 1 148
refl 150
law 12862
subst 12861 150 17 1128 12863
subst 361 17 150 12864 4797
= 12859 143
+ 51 6412
+ 127 208
+ 142 6
= 1 12869
= 12869 1
+ 127 265
+ 142 2028
= 12873 1
+ 51 128
+ 51 1452
= 12876 265
refl 12875
law 12878
subst 12877 128 6412 12689 12879
+ 142 265
+ 51 143
= 12881 12882
spec 7163 51 7164
spec 12883 1 12884
subst 12874 12875 12867 12880 12885
= 12869 143
refl 12868
law 12888
subst 12887 208 265 4217 12889
subst 12871 12872 12867 12886 12890
subst 12870 12868 12867 12891 12889
+ 51 127
+ 12893 1
+ 51 142
+ 12895 5
= 12896 1
+ 12895 1
= 12898 12882
spec 11919 127 11920
spec 12899 1 12900
subst 12897 12875 12867 12880 12901
= 12859 13
= 610 1
spec 2607 51 2608
= 1 11143
= 11143 1
s 2414
s 2512
= 12909 208
refl 12908
law 12911
subst 12910 2414 127 8516 12912
addS 127 0
law 12914
subst 12907 12908 323 12913 12915
refl 11131
law 12917
subst 12906 11131 323 12916 12918
subst 12904 11131 12893 12905 12919
refl 632
law 12921
subst 12903 323 12893 12920 12922
subst 12860 12894 12867 12902 12923
subst 12860 12867 12868 12892 12924
subst 12866 208 5 11283 12925
subst 12860 150 17 12865 12926
mp 8161 12858 12927
intro 12928
mp 1412 1128 12929
intro 12930
gen 12931
mp 211 12857 12932
intro 12933
dne 12934
mp 8164 1128 12935
intro 12936
= 127 128
= 1 2414
refl 1949
law 12940
subst 12939 1949 17 1951 12941
subst 12938 0 1 1964 12942
subst 8763 25 5 1128 12943
mp 37 1128 12944
intro 12945
dne 12946
mp 8164 1128 12947
intro 12948
mp 207 12937 12949
intro 12950
dne 12951
mp 8164 1128 12952
intro 12953
gen 12954
mp 122 1128 12955
intro 12956
dne 12957
intro 12958
intro 12959
gen 12960
gen 12961
mp 226 12856 12962
intro 12963
= 8 183
imp 12965 89
all 12966
imp 12967 89
imp 1057 12968
all 12969
imp 221 12970
all 12971
imp 112 89
imp 12973 304
all 12974
ind 221
mp 112 1128 1937
intro 12977
dne 12978
intro 12979
gen 12980
mp 12975 12976 12981
= 8 610
imp 12983 89
all 12984
imp 12985 89
spec 190 1 1128
spec 189 17 12987
spec 12498 1 1128
imp 1421 8985
spec 190 17 1128
spec 12990 1 12991
mp 136 12992 1128
subst 5058 208 5 11283 12993
mp 8164 1128 12994
intro 12995
mp 9565 12989 12996
mp 6519 12988 12997
subst 12986 208 5 11283 12998
mp 8077 1128 12999
intro 13000
gen 13001
mp 211 12857 13002
intro 13003
dne 13004
mp 12968 1128 13005
intro 13006
= 8 323
imp 13008 89
all 13009
imp 13010 89
spec 112 6 1128
subst 13011 0 1 1964 13012
mp 12968 1128 13013
intro 13014
mp 207 13007 13015
intro 13016
dne 13017
intro 13018
gen 13019
intro 13020
gen 13021
mp 12972 12982 13022
mp 222 12964 13023
intro 13024
imp 12802 89
= 6 208
imp 13027 89
all 13028
imp 13029 89
imp 13026 13030
imp 213 13031
all 13032
imp 9642 89
= 0 208
imp 13035 89
all 13036
imp 13037 89
imp 13034 13038
ind 213
mp 9642 1128 5632
intro 13041
dne 13042
intro 13043
mp 13039 13040 13044
= 208 208
spec 13028 1 1128
refl 208
law 13048
mp 13046 13047 13049
intro 13050
intro 13051
intro 13052
gen 13053
mp 13033 13045 13054
mp 214 13025 13055
intro 13056
mp 201 12839 1128
spec 125 1 1128
spec 124 5 13059
subst 386 5 1 1128 6539
mp 1961 13060 13061
mp 219 13058 13062
mp 12836 12837 13063
intro 13064
intro 13065
gen 13066
gen 13067
mp 205 13057 13068
intro 13069
nz 1
law 13071
= 12800 2078
+ 1 6
= 13074 4203
imp 13075 6858
+ 1 183
= 13077 13
= 183 5
imp 13078 13079
all 13080
spec 46 208 1128
spec 13081 0 13082
spec 13076 5 13083
= 12815 1
+ 183 5
= 13086 1
subst 13087 5 2078 2495 1128
= 1 13086
+ 2030 5
= 13090 1
= 6786 12233
spec 11919 5 11920
spec 13092 1 13093
subst 13091 11904 12209 12258 13094
= 13086 13
refl 7
law 13097
subst 13096 6 2028 2093 13098
subst 13087 11917 12209 13095 13099
subst 13089 7 12209 13100 13098
= 12815 25
subst 13102 208 265 4217 12820
subst 13085 11903 12209 12260 13103
subst 13085 12209 7 13101 13104
subst 13085 7 2078 13088 13105
mp 13073 13084 13106
mp 12802 13072 13107
mp 89 1128 13108
intro 13109
gen 13110
mp 194 1128 13111
intro 13112
dne 13113
intro 13114
gen 13115
mp 197 13070 13116
intro 13117
spec 9016 1 1128
+ 323 5
= 13120 208
subst 1921 25 5 1128 1923
subst 386 5 25 13122 6539
= 13120 1
+ 51 42
s 25
s 150
= 1 13127
= 13127 1
+ 42 51
+ 1105 51
= 13131 1
+ 1 2030
spec 11905 17 11907
+ 1 2075
+ 5 11131
= 13136 8
spec 6413 51 6414
refl 13135
law 13139
subst 13137 2075 2030 13138 13140
+ 1105 1
= 13142 4052
spec 22 17 12292
spec 13143 51 13144
subst 13132 13135 13133 13141 13145
subst 13132 13133 13125 13134 13146
s 42
= 1 13131
+ 42 0
s 13150
+ 1105 0
s 13152
= 13153 208
add0 42
law 13155
refl 13151
law 13157
subst 13154 13150 42 13156 13158
addS 42 0
law 13160
subst 13132 13151 13148 13159 13161
refl 13130
law 13163
subst 13149 13130 13148 13162 13164
= 13127 208
refl 13126
law 13167
subst 13166 25 42 10404 13168
subst 13129 13148 13130 13165 13169
subst 13129 13130 13125 13147 13170
subst 13128 13126 13125 13171 13168
+ 12893 5
= 13173 1
+ 51 150
= 13175 265
refl 12233
law 13177
subst 13176 25 42 10404 13178
= 12894 12875
spec 11919 17 11920
spec 13180 1 13181
subst 13174 12233 13125 13179 13182
= 13120 13
= 323 1
= 1 11131
= 11131 1
= 12908 208
refl 2080
law 13189
subst 13188 1949 17 1951 13190
addS 17 0
law 13192
subst 13187 2080 183 13191 13193
refl 2075
law 13195
subst 13186 2075 183 13194 13196
subst 13185 2075 2030 13138 13197
refl 184
law 13199
subst 13184 183 2030 13198 13200
subst 13124 6786 13125 13183 13201
subst 13124 13125 13126 13172 13202
subst 13121 25 5 13123 13203
mp 185 13119 13204
intro 13205
mp 9018 1128 13206
intro 13207
gen 13208
mp 122 1128 13209
intro 13210
dne 13211
intro 13212
gen 13213
gen 13214
mp 191 13118 13215
intro 13216
spec 145 1 1128
+ 128 5
= 13219 18
= 1453 128
= 1452 127
imp 13221 13222
= 1817 8
= 1816 5
imp 13224 13225
all 13226
spec 40 128 1128
spec 13227 17 13228
spec 13223 5 13229
+ 1452 17
= 13231 1
+ 1 1105
+ 148 5
= 1 13234
= 13234 1
+ 1061 5
= 13237 1
+ 5 6412
spec 32 127 12227
+ 17 1452
= 13241 25
refl 4052
law 13243
subst 13242 128 6412 12689 13244
+ 1061 1
+ 17 143
= 13246 13247
spec 4106 127 4107
spec 13248 1 13249
subst 13238 4052 13239 13245 13250
subst 13238 13239 13233 13240 13251
= 13234 13
refl 174
law 13254
subst 13253 150 1105 6163 13255
subst 13236 13142 13233 13252 13256
subst 13235 174 13233 13257 13255
+ 6412 5
+ 12613 17
= 13260 1
+ 1 150
+ 5 148
= 13263 8
refl 13262
law 13265
subst 13264 150 1105 6163 13266
+ 12613 1
= 13268 2595
spec 22 127 12292
spec 13269 5 13270
subst 13261 13262 13233 13267 13271
= 13231 42
refl 13219
law 13274
subst 13273 128 6412 12689 13275
subst 13232 13259 13233 13272 13276
subst 13232 13233 174 13258 13277
subst 13232 174 18 1128 13278
mp 13220 13230 13279
mp 129 13218 13280
intro 13281
mp 147 1128 13282
intro 13283
gen 13284
mp 177 1128 13285
intro 13286
dne 13287
intro 13288
gen 13289
gen 13290
gen 13291
mp 182 13217 13292
intro 13293
+ 941 1
= 13295 161
imp 13296 89
all 13297
imp 13298 89
+ 3355 1
= 13300 941
imp 13301 89
all 13302
imp 13303 89
+ 3403 512
+ 941 13305
= 13306 161
spec 13302 13305 1128
+ 787 64
+ 3355 13309
= 13310 3214
= 1 1829
refl 1454
law 13313
subst 13312 1454 142 1128 13314
subst 5220 142 1454 13315 9141
* 1829 5
+ 787 13317
+ 3355 13318
* 1829 1
= 13319 13320
= 1 1452
refl 128
law 13323
subst 13322 128 17 1128 13324
subst 361 17 128 13325 4797
= 13319 1
+ 3403 3571
+ 2580 13328
+ 64 13329
* 1454 128
* 1829 1452
= 1 13332
= 13332 1
+ 5 476
* 13335 6412
+ 17 768
* 13337 12613
= 13338 1
+ 64 3403
+ 2580 3571
+ 13340 13341
+ 2870 787
+ 2586 3650
+ 13343 13344
= 13345 1
+ 3403 13341
+ 64 13347
+ 787 13344
+ 2870 13349
= 13350 3978
+ 787 2591
+ 2586 12711
= 13352 13353
spec 12717 2580 12718
spec 13354 3571 13355
refl 13348
law 13357
subst 13351 13347 13329 13356 13358
+ 13343 1
= 13360 12712
spec 4298 3403 4299
spec 13361 13341 13362
subst 13346 13348 13330 13359 13363
* 5 6412
* 476 6412
+ 13365 13366
* 17 12613
* 768 12613
+ 13368 13369
= 13370 1
+ 13340 13366
+ 13343 13369
= 13373 13360
= 13369 1
+ 479 941
+ 966 3355
= 13377 1
+ 2580 941
+ 2586 3355
= 13380 2591
refl 13379
law 13382
subst 13381 941 3571 6011 13383
+ 1 3355
= 13377 13385
refl 13376
law 13387
subst 13386 479 2580 2621 13388
subst 13378 13379 13341 13384 13389
spec 2063 1 2064
spec 7133 127 13391
subst 13375 13376 13341 13390 13392
refl 13372
law 13394
subst 13374 13366 13341 13393 13395
+ 1 13369
= 13370 13397
= 13368 1
+ 59 3403
+ 69 787
+ 1 787
= 13401 13402
refl 13400
law 13404
subst 13403 59 64 11986 13405
spec 12002 1 12003
spec 72 127 13407
subst 13399 13400 13340 13406 13408
refl 13367
law 13410
subst 13398 13365 13340 13409 13411
subst 13371 13372 13342 13396 13412
* 13337 1
+ 70 1168
= 13414 13415
* 150 1
+ 367 59
= 13417 13418
all 13419
spec 80 5 1128
spec 13420 476 13421
spec 13416 6412 13422
subst 13339 13367 13342 13413 13423
subst 13339 13342 13330 13364 13424
* 13335 128
* 13337 1452
= 13427 13414
refl 13426
law 13429
subst 13428 128 6412 12689 13430
* 1 1452
= 13332 13432
spec 1594 5 1595
refl 13331
law 13435
subst 13433 1454 13335 13434 13436
subst 13334 13426 13336 13431 13437
subst 13334 13336 13330 13425 13438
subst 13333 13331 13330 13439 13436
+ 2580 3403
+ 64 13441
+ 3571 13442
+ 2586 787
+ 2870 13444
+ 3650 13445
= 13446 1
+ 3571 13441
+ 64 13448
+ 3650 13444
+ 2870 13450
= 13451 3978
= 13450 1
+ 3571 3403
+ 2580 13454
+ 3650 787
+ 2586 13456
= 13457 2591
+ 3650 1
+ 1 3650
= 13459 13460
spec 15 3571 1128
spec 13461 3403 13462
refl 13455
law 13464
subst 13458 13454 13328 13463 13465
+ 3650 2591
+ 2586 13459
= 13467 13468
+ 7641 8
+ 7641 1
+ 5 13471
= 13470 13472
all 13473
spec 34 3571 1128
spec 13474 2580 13475
spec 13469 3403 13476
subst 13453 13455 13329 13466 13477
refl 13449
law 13479
subst 13452 13448 13329 13478 13480
+ 3650 3978
+ 2870 13459
= 13482 13483
spec 13474 64 13475
spec 13484 13441 13485
subst 13447 13449 13330 13481 13486
* 1454 1
+ 3403 13488
+ 3571 13489
+ 3650 13318
= 13491 13459
= 13318 1
+ 64 2580
+ 3403 13494
+ 2870 2586
+ 787 13496
= 13497 1
+ 3403 2580
+ 64 13499
+ 787 2586
+ 2870 13501
= 13502 3978
= 12711 13402
spec 15 3403 1128
spec 13504 2580 13505
refl 13500
law 13507
subst 13503 13499 13441 13506 13508
spec 12713 2580 12719
subst 13498 13500 13442 13509 13510
= 13318 12711
= 13317 1
* 13335 1
* 13337 5
= 13515 1
+ 59 479
+ 69 966
= 13518 1
+ 64 479
+ 2870 966
= 13521 3978
refl 13520
law 13523
subst 13522 479 2580 2621 13524
= 13518 10999
refl 13517
law 13527
subst 13526 59 64 11986 13528
subst 13519 13520 13494 13525 13529
spec 13416 1 13422
subst 13516 13517 13494 13530 13531
= 13317 64
refl 13488
law 13534
subst 13533 1454 13335 13434 13535
subst 13513 13514 13494 13532 13536
refl 13489
law 13538
subst 13512 13488 13494 13537 13539
subst 13493 13495 13442 13511 13540
refl 13490
law 13542
subst 13492 13489 13442 13541 13543
+ 1 13318
= 13319 13545
+ 941 13489
refl 13547
law 13548
subst 13546 941 3571 6011 13549
subst 13327 13490 13443 13544 13550
subst 13327 13443 13330 13487 13551
subst 13327 13330 13331 13440 13552
subst 13321 128 17 13326 13553
subst 13311 1454 142 13316 13554
mp 13307 13308 13555
intro 13556
mp 13304 1128 13557
intro 13558
gen 13559
mp 131 1128 13560
intro 13561
dne 13562
mp 13299 1128 13563
intro 13564
gen 13565
mp 146 1128 13566
intro 13567
dne 13568
intro 13569
intro 13570
gen 13571
gen 13572
gen 13573
gen 13574
mp 173 13294 13575
intro 13576
+ 476 127
+ 13578 1
= 13579 148
imp 13580 89
all 13581
imp 13582 89
+ 768 142
+ 13584 1
= 13585 13578
imp 13586 89
all 13587
imp 13588 89
+ 13578 8
= 13590 148
spec 13587 8 1128
+ 13584 18
= 13593 6412
= 13593 1830
= 13593 1
+ 5 1515
+ 1 13597
+ 1454 128
+ 1829 1452
= 1 13600
= 13600 1
+ 13335 6412
+ 13337 12613
= 13604 1
+ 1 1515
+ 5 13606
spec 32 1515 12227
+ 476 6412
+ 5 13609
+ 768 12613
+ 17 13611
= 13612 25
= 13611 1
+ 1 13578
+ 5 13584
= 13616 8
spec 1594 127 1595
refl 13615
law 13619
subst 13617 13578 1515 13618 13620
spec 4003 1 4004
spec 7046 127 13622
subst 13614 13615 13606 13621 13623
refl 13610
law 13625
subst 13613 13609 13606 13624 13626
+ 13337 1
= 13628 3998
spec 4106 476 4107
spec 13629 6412 13630
subst 13605 13610 13607 13627 13631
subst 13605 13607 13598 13608 13632
+ 13335 128
+ 13337 1452
= 13635 13628
refl 13634
law 13637
subst 13636 128 6412 12689 13638
+ 1 1452
= 13600 13640
refl 13599
law 13642
subst 13641 1454 13335 13434 13643
subst 13602 13634 13603 13639 13644
subst 13602 13603 13598 13633 13645
subst 13601 13599 13598 13646 13643
+ 1515 13
+ 1447 10768
= 13649 1
+ 1 13335
+ 127 13651
+ 5 13337
+ 142 13653
= 13654 1
+ 127 13335
+ 1 13656
+ 142 13337
+ 5 13658
= 13659 8
+ 142 25
= 13661 13247
spec 7163 5 7164
spec 13662 476 13663
refl 13657
law 13665
subst 13660 13656 13597 13664 13666
spec 2596 13335 12745
subst 13655 13657 13598 13667 13668
+ 476 13
+ 127 13670
+ 768 10768
+ 142 13672
= 13673 143
= 13672 1
+ 1 1454
+ 5 1829
= 13677 8
refl 13676
law 13679
subst 13678 1454 13335 13434 13680
spec 7046 5 13622
subst 13675 13676 13651 13681 13682
refl 13671
law 13684
subst 13674 13670 13651 13683 13685
+ 142 1592
= 1680 13687
= 1464 7160
all 13689
spec 23 127 1128
spec 13690 476 13691
spec 13688 13 13692
subst 13650 13671 13652 13686 13693
subst 13650 13652 13598 13669 13694
+ 1515 8
+ 1447 18
= 13697 1680
refl 13696
law 13699
subst 13698 8 13 10790 13700
+ 1 18
= 13593 13702
refl 13590
law 13704
subst 13703 13578 1515 13618 13705
subst 13596 13696 13648 13701 13706
subst 13596 13648 13598 13695 13707
subst 13596 13598 13599 13647 13708
subst 13595 128 17 13326 13709
subst 13594 1454 142 13316 13710
mp 13591 13592 13711
intro 13712
mp 13589 1128 13713
intro 13714
gen 13715
mp 131 1128 13716
intro 13717
dne 13718
mp 13583 1128 13719
intro 13720
gen 13721
mp 146 1128 13722
intro 13723
dne 13724
intro 13725
intro 13726
gen 13727
gen 13728
gen 13729
gen 13730
mp 160 13577 13731
intro 13732
= 1578 17
spec 9003 8 1128
+ 476 18
= 13736 1
= 13736 13
= 1 1816
refl 1452
law 13740
subst 13739 1452 127 1128 13741
refl 127
law 13743
subst 5199 127 1452 13742 13744
+ 1 12613
+ 1816 5
= 1 13747
= 13747 1
+ 1516 5
= 13750 1
+ 5 2606
spec 32 142 12227
+ 17 1454
= 13754 25
spec 2658 1 2659
refl 2595
law 13757
subst 13755 143 2606 13756 13758
+ 1516 1
+ 17 1469
= 13760 13761
spec 4106 142 4107
spec 13762 1 13763
subst 13751 2595 13752 13759 13764
subst 13751 13752 13746 13753 13765
= 13747 13
spec 2658 5 2659
refl 1453
law 13769
subst 13767 1452 12613 13768 13770
subst 13749 13268 13746 13766 13771
subst 13748 1453 13746 13772 13770
+ 142 13
+ 476 10768
= 13775 1
+ 5 1816
= 13777 8
refl 13640
law 13779
subst 13778 1452 12613 13768 13780
spec 7047 1 7048
spec 7162 5 13782
subst 13776 13640 13746 13781 13783
= 13736 1469
refl 1578
law 13786
subst 13785 8 13 10790 13787
subst 13737 13774 13746 13784 13788
subst 13737 13746 1453 13773 13789
subst 13738 1452 127 13745 13790
subst 13737 128 17 13326 13791
mp 13734 13735 13792
intro 13793
mp 9005 1128 13794
intro 13795
gen 13796
mp 131 1128 13797
intro 13798
dne 13799
mp 11117 1128 13800
intro 13801
gen 13802
mp 131 1128 13803
intro 13804
dne 13805
intro 13806
intro 13807
gen 13808
gen 13809
gen 13810
mp 141 13733 13811
intro 13812
= 2078 1
spec 121 0 1128
= 1949 1
subst 13816 5 1 1128 2083
mp 13814 13815 13817
intro 13818
intro 13819
gen 13820
gen 13821
mp 126 13813 13822
intro 13823
= 4198 208
spec 115 51 1128
= 1 6
subst 13827 208 265 4217 13049
subst 4202 265 208 13828 4200
mp 13825 13826 13829
intro 13830
gen 13831
mp 118 13824 13832
intro 13833
spec 110 1 1128
mp 3 13835 8714
intro 13836
gen 13837
mp 113 13834 13838
intro 13839
= 4203 1
spec 105 0 1128
mp 13841 13842 4207
intro 13843
gen 13844
mp 108 13840 13845
intro 13846
* 1 0
= 13848 0
spec 100 0 1128
mul0 1
law 13851
mp 13849 13850 13852
intro 13853
gen 13854
mp 103 13847 13855
intro 13856
spec 95 1 1128
mp 56 13858 12041
intro 13859
gen 13860
mp 98 13857 13861
intro 13862
spec 90 51 1128
mp 53 13864 12663
intro 13865
gen 13866
mp 93 13863 13867
intro 13868
* 69 208
* 17 236
= 13870 13871
imp 84 13872
all 13873
* 59 0
* 5 13848
= 13875 13876
ind 84
* 69 0
= 13879 1
= 4712 70
= 1 4715
refl 13848
law 13883
subst 13882 13848 0 13852 13884
refl 4715
law 13886
subst 13881 0 13848 13885 13887
= 1 4712
subst 13889 4715 0 4819 13887
subst 1928 4715 13876 13888 13890
mul0 59
law 13892
subst 13880 0 13876 13891 13893
mp 13877 13878 13894
* 579 6
= 13896 1
+ 82 69
* 579 5
+ 13899 579
= 13900 1
+ 83 69
* 127 69
+ 13903 579
= 13904 1
+ 59 5
* 17 13906
+ 69 17
* 127 13908
= 13909 367
= 1 12587
mulS 5 1
law 13912
refl 236
law 13914
subst 13911 236 13906 13913 13915
refl 13907
law 13917
subst 13910 13906 236 13916 13918
= 1 13909
* 127 346
+ 13903 367
= 13921 13922
spec 3719 59 3720
spec 13923 5 13924
subst 13920 13907 13902 13925 13918
subst 13905 13907 13871 13919 13926
+ 1 579
= 13900 13928
refl 13898
law 13930
subst 13929 82 83 1128 13931
subst 13901 13902 13871 13927 13932
mulS 69 1
law 13934
subst 13897 13898 13871 13933 13935
intro 13936
gen 13937
mp 13874 13895 13938
gen 13939
gen 13940
mp 87 13869 13941
intro 13942
* 1082 5
= 13944 1
* 1 18
* 5 1082
= 13947 1
+ 3401 64
+ 3403 2870
= 13950 1
+ 70 64
+ 163 2870
= 13953 8466
spec 66 1 1128
spec 65 5 13955
refl 13952
law 13957
subst 13954 64 59 13956 13958
= 13950 4385
spec 65 17 13955
refl 13949
law 13962
subst 13960 3401 70 13961 13963
subst 13951 13952 77 13959 13964
* 5 128
+ 3403 59
= 13966 13967
spec 73 17 4125
spec 13968 5 13969
subst 13948 13949 77 13965 13970
* 1082 1
* 1 1082
= 13972 13973
spec 66 18 1128
spec 13974 1 13975
subst 13945 13946 77 13971 13976
gen 13977
gen 13978
gen 13979
mp 81 13943 13980
intro 13981
* 17 12800
+ 69 235
= 13983 13984
imp 72 13985
all 13986
* 5 4203
+ 59 4715
= 13988 13989
ind 72
* 17 2078
= 13992 1
= 69 1
+ 59 0
+ 69 0
= 13996 346
refl 13995
law 13998
subst 13997 0 4715 13890 13999
= 1 13996
add0 59
law 14002
subst 14001 13995 59 14003 13999
subst 13994 13995 13989 14000 14004
= 13992 70
refl 13988
law 14007
subst 14006 4203 1 4207 14008
subst 13993 59 13989 14005 14009
mp 13990 13991 14010
* 127 12815
= 14012 1
* 17 9
* 127 12813
= 14015 1
+ 68 17
* 127 18
+ 14018 127
= 14019 1
+ 71 17
+ 579 163
+ 14022 127
= 14023 1
+ 70 17
+ 69 14025
+ 163 127
+ 579 14027
= 14028 580
mulS 17 1
law 14030
subst 12504 235 14025 14031 12506
refl 14026
law 14033
subst 14029 14025 235 14032 14034
+ 14022 1
+ 579 8466
= 14036 14037
+ 8766 1
+ 637 8
= 14039 14040
all 14041
spec 23 69 1128
spec 14042 70 14043
spec 14038 17 14044
subst 14024 14026 13984 14035 14045
= 14019 6412
refl 14017
law 14048
subst 14047 68 71 1128 14049
subst 14020 14021 13984 14046 14050
mulS 17 8
law 14052
subst 14016 14017 13984 14051 14053
= 14012 367
refl 13983
law 14056
subst 14055 12800 9 12818 14057
subst 14013 14014 13984 14054 14058
intro 14059
gen 14060
mp 13987 14011 14061
gen 14062
gen 14063
mp 75 13982 14064
intro 14065
= 236 4334
imp 65 14067
all 14068
= 13848 48
ind 65
= 4715 1
subst 6578 48 0 6576 6580
subst 14072 0 48 14073 13852
mp 14070 14071 14074
= 12587 1
= 13908 1
= 1 3947
spec 62 1 1128
spec 61 5 14079
subst 14078 4334 4360 14080 4395
= 13908 42
refl 13906
law 14083
subst 14082 59 64 1128 14084
subst 14077 4360 4334 14081 14085
subst 14076 13906 4334 14086 13913
intro 14087
gen 14088
mp 14069 14075 14089
gen 14090
mp 67 14066 14091
intro 14092
* 6 208
+ 236 208
= 14094 14095
imp 61 14096
all 14097
+ 13848 0
= 11416 14099
ind 61
= 11420 1
+ 4715 0
= 1 14103
add0 13848
law 14105
refl 14099
law 14107
subst 14104 14099 13848 14106 14108
subst 1928 13848 14099 14109 13885
subst 14102 0 14099 14110 11424
mp 14100 14101 14111
* 183 6
= 14113 1
+ 9031 183
= 14115 1
+ 60 6
+ 69 5
+ 14118 183
= 14119 1
+ 60 5
s 14121
+ 14118 17
s 14123
= 14124 1
+ 13906 1
s 14126
+ 13908 5
s 14128
= 14129 1
+ 13906 208
+ 13908 6
= 14132 13074
refl 14131
law 14134
subst 14133 13906 236 13916 14135
= 1 14132
addS 13906 1
law 14138
subst 14137 14131 14127 14139 14135
subst 14130 14131 14095 14136 14140
= 14124 208
+ 14118 1
+ 346 5
= 14143 14144
+ 8705 1
+ 580 5
= 14146 14147
all 14148
spec 29 59 1128
spec 14149 1 14150
spec 14145 5 14151
refl 14122
law 14153
subst 14142 14121 14126 14152 14154
subst 14125 14127 14095 14141 14155
addS 60 5
law 14157
subst 14120 14122 14095 14156 14158
= 14115 13077
subst 14160 58 60 1128 11551
subst 14116 14117 14095 14159 14161
mulS 6 1
law 14163
subst 14114 11549 14095 14162 14164
intro 14165
gen 14166
mp 14098 14112 14167
gen 14168
mp 63 14093 14169
intro 14170
* 51 208
= 14172 208
imp 56 14173
all 14174
* 51 0
= 14176 0
ind 56
mul0 51
law 14179
mp 14177 14178 14180
* 51 6
= 14182 1
+ 55 51
+ 4134 51
= 14185 1
+ 55 0
s 14187
+ 4134 0
s 14189
= 14190 1
s 55
s 4134
= 14193 208
refl 14192
law 14195
subst 14194 55 1 1128 14196
= 14190 208
add0 55
law 14199
refl 14188
law 14201
subst 14198 14187 55 14200 14202
subst 14191 14192 208 14197 14203
addS 55 0
law 14205
subst 14186 14188 208 14204 14206
mulS 51 1
law 14208
subst 14183 14184 208 14207 14209
intro 14210
gen 14211
mp 14175 14181 14212
mp 57 14171 14213
intro 14214
= 4713 1
+ 13848 1
+ 4715 5
= 14218 1
= 14218 13
refl 14217
law 14221
subst 14220 13848 0 13852 14222
subst 14219 2 1 8714 14223
mulS 1 0
law 14225
subst 14216 14217 1 14224 14226
gen 14227
mp 54 14215 14228
intro 14229
* 0 208
= 14231 0
imp 49 14232
all 14233
* 0 0
= 14235 0
ind 49
mul0 0
law 14238
mp 14236 14237 14239
* 0 6
= 14241 1
+ 48 0
+ 6577 0
= 14244 1
add0 48
law 14246
subst 14245 48 0 1128 14247
mulS 0 1
law 14249
subst 14242 14243 0 14248 14250
intro 14251
gen 14252
mp 14234 14240 14253
mp 50 14230 14254
intro 14255
= 128 25
imp 14257 12513
= 143 8
imp 14259 8780
all 14260
spec 40 17 1128
spec 14261 5 14262
spec 14258 1 14263
= 1105 1
spec 14 5 4199
subst 14265 13 8 14266 1128
subst 1948 42 8 14267 10404
mp 36 14264 14268
intro 14269
gen 14270
gen 14271
gen 14272
mp 47 14256 14273
intro 14274
+ 17 208
= 14276 12800
imp 14277 37
imp 38 14278
all 14279
= 2078 4203
imp 14281 119
ind 38
subst 13816 4203 1 4207 1128
subst 653 2078 1 14284 2495
intro 14285
mp 14282 14283 14286
= 13126 9
inj 25 8
law 14289
+ 127 6
= 14291 1
subst 14292 12800 9 12818 1128
= 1 14291
addS 17 1
law 14295
refl 14276
law 14297
subst 14294 14276 13126 14296 14298
subst 13129 14276 9 14293 14299
mp 14288 14290 14300
mp 36 1128 14301
intro 14302
intro 14303
gen 14304
mp 14280 14287 14305
gen 14306
gen 14307
mp 41 14275 14308
intro 14309
+ 127 18
= 14311 1
+ 1082 5
= 14313 1
+ 1063 1
+ 17 128
= 14315 14316
spec 4106 17 4107
spec 14317 1 14318
= 14313 13
spec 6413 5 6414
refl 19
law 14322
subst 14320 18 10768 14321 14323
subst 14314 12426 31 14319 14324
= 1 14313
+ 1082 1
+ 127 25
= 14327 14328
spec 1580 5 1581
spec 14329 1 14330
subst 14326 19 20 14331 14323
subst 14312 19 31 14325 14332
gen 14333
gen 14334
gen 14335
mp 35 14310 14336
intro 14337
+ 17 13
+ 150 17
= 1 14340
spec 1580 1 1581
spec 4105 5 14342
refl 26
law 14344
subst 14341 26 14339 14343 14345
= 14311 128
refl 20
law 14348
subst 14347 8 13 10790 14349
subst 14312 14339 26 14346 14350
subst 14314 20 26 14351 14331
gen 14352
gen 14353
gen 14354
mp 30 14338 14355
intro 14356
+ 18 208
+ 17 12800
= 14358 14359
imp 21 14360
all 14361
+ 8 0
+ 5 4203
= 14363 14364
ind 21
+ 18 0
= 14367 1
= 18 25
= 1 2078
refl 4203
law 14371
subst 14370 4203 1 4207 14372
subst 14369 1 4203 14373 2505
add0 8
law 14375
subst 14368 8 14364 14374 14376
mp 14365 14366 14377
+ 1082 6
= 14379 1
s 19
s 14313
= 14382 1
s 20
s 14311
= 14385 1
+ 17 9
+ 127 12813
= 14388 128
refl 14387
law 14390
subst 14389 9 12800 12821 14391
= 1 14388
addS 17 8
law 14394
subst 14393 14387 14384 14395 14391
subst 14386 14387 14359 14392 14396
= 14382 208
refl 14381
law 14399
subst 14398 19 20 1128 14400
subst 14383 14384 14359 14397 14401
addS 18 1
law 14403
subst 14380 14381 14359 14402 14404
intro 14405
gen 14406
mp 14362 14378 14407
gen 14408
gen 14409
mp 24 14357 14410
intro 14411
+ 208 5
= 12800 14413
imp 14 14414
all 14415
= 4203 2
ind 14
= 1 4808
refl 2
law 14420
subst 14419 2 1 8714 14421
subst 13814 1 2 14422 4207
mp 14417 14418 14423
s 13
+ 6 17
= 1 14426
spec 11 1 1128
spec 10 5 14428
refl 14413
law 14430
subst 14427 14413 14425 14429 14431
= 12813 208
refl 9
law 14434
subst 14433 8 13 1128 14435
subst 12814 14425 14413 14432 14436
subst 13085 9 14413 14437 12818
intro 14438
gen 14439
mp 14416 14424 14440
gen 14441
mp 16 14412 14442
intro 14443
+ 6 208
s 12800
= 14445 14446
imp 10 14447
all 14448
+ 208 0
= 14450 4204
ind 10
+ 6 0
= 14453 1
subst 13027 1 4203 14373 13049
add0 208
law 14456
subst 14454 208 4204 14455 14457
mp 14451 14452 14458
+ 183 6
= 14460 1
s 7
s 13086
= 14463 1
s 9
s 12813
= 14466 208
refl 14465
law 14468
subst 14467 9 12800 12821 14469
= 14463 208
refl 14462
law 14472
subst 14471 7 9 1128 14473
subst 14464 14465 14446 14470 14474
addS 6 1
law 14476
subst 14461 14462 14446 14475 14477
intro 14478
gen 14479
mp 14449 14459 14480
gen 14481
mp 12 14444 14482
intro 14483
+ 0 208
= 14485 208
imp 3 14486
all 14487
= 4812 0
ind 3
mp 14489 14490 4814
+ 0 6
= 14492 1
s 2
s 4808
= 14495 208
refl 14494
law 14497
subst 14496 2 1 1128 14498
addS 0 1
law 14500
subst 14493 14494 208 14499 14501
intro 14502
gen 14503
mp 14488 14491 14504
mp 4 14484 14505"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n2 + n0) + n1) = (n0 * n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((((n2 + n0) + n1) = (n0 * n1)) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 * n3) + (n1 * n4)) = n2) → False)) → False) → False)) → False) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((((n2 + n0) + n1) = (n0 * n1)) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 * n4) + (n1 * n5)) = n3) → False)) → False) → False)) → False)))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∃ n2 : Nat, (((n2 + n0) + n1) = (n0 * n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n2 + n0) + n1) = (n0 * n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((n0 * n3) + (n1 * n4)) = n2))) → False)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((((n2 + n0) + n1) = (n0 * n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (∃ n5 : Nat, (((n0 * n4) + (n1 * n5)) = n3)))))))))))))) :=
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
