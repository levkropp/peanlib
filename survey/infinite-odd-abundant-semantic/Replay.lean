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
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n7
= 24 25
imp 26 8
all 27
imp 28 8
s 12
+ 30 2
v n4
* 23 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n5
* 2 34
+ 40 12
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 4
+ 49 2
s 23
* 51 32
s 52
= 50 53
imp 54 8
all 55
imp 56 8
* 2 53
+ 58 4
= 39 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 57 64
imp 65 8
= 3 22
imp 67 8
all 68
imp 69 8
* 22 2
= 71 25
imp 72 8
all 73
imp 74 8
imp 75 8
imp 70 76
imp 77 8
+ 4 12
= 2 79
imp 78 80
imp 78 8
= 2 4
imp 82 83
imp 84 8
imp 81 85
imp 86 8
imp 66 87
imp 48 88
imp 29 89
all 90
all 91
all 92
s 32
* 94 4
s 95
= 24 96
imp 97 8
all 98
imp 99 8
* 2 96
+ 101 22
= 12 102
imp 103 8
all 104
imp 105 8
imp 106 8
imp 100 107
imp 108 8
imp 109 8
imp 93 110
imp 111 8
imp 112 8
imp 21 113
imp 114 8
imp 115 8
all 116
imp 117 8
imp 118 8
all 119
imp 120 8
imp 121 8
all 122
imp 123 8
all 124
= 31 4
imp 126 8
all 127
imp 128 8
+ 2 2
= 4 130
imp 131 8
all 132
imp 133 8
imp 129 8
imp 121 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
imp 134 141
imp 142 8
imp 143 8
imp 129 144
imp 145 8
imp 146 8
all 147
imp 148 8
all 149
s 1
* 151 2
+ 152 1
= 4 153
imp 154 8
all 155
imp 156 8
imp 157 141
imp 158 8
imp 159 8
imp 129 160
imp 161 8
imp 162 8
all 163
imp 164 8
all 165
v n6
= 31 167
imp 168 8
all 169
imp 170 8
* 30 25
s 172
= 50 173
imp 174 8
all 175
imp 176 8
v n8
* 2 173
+ 179 4
= 178 180
imp 181 8
all 182
imp 183 8
imp 184 8
imp 177 185
imp 186 8
* 30 22
s 188
= 50 189
imp 190 8
all 191
imp 192 8
* 2 189
+ 194 4
= 32 195
imp 196 8
all 197
imp 198 8
imp 199 8
imp 193 200
imp 201 8
imp 187 202
imp 171 203
all 204
all 205
imp 206 8
imp 109 207
imp 208 8
imp 209 8
all 210
imp 211 8
imp 212 8
all 213
imp 214 8
all 215
all 216
all 217
all 218
imp 219 8
imp 166 220
imp 221 8
imp 222 8
imp 150 223
imp 224 8
imp 225 8
imp 125 226
imp 227 8"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 11 9
imp 105 95
all 106
imp 107 95
all 108
= 8 0
= 28 8
imp 111 95
all 112
imp 113 95
imp 110 114
all 115
all 116
v n3
+ 118 0
= 119 20
imp 120 95
all 121
imp 122 95
= 119 8
imp 124 95
all 125
imp 126 95
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 0
= 134 118
imp 135 95
all 136
imp 137 95
+ 133 20
+ 139 0
+ 118 8
= 140 141
imp 142 95
all 143
imp 144 95
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 20
+ 152 0
* 118 8
= 153 154
imp 155 95
all 156
imp 157 95
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 0
= 165 21
imp 166 95
all 167
imp 168 95
imp 169 123
all 170
all 171
all 172
s 20
+ 174 0
= 175 9
imp 176 95
all 177
imp 178 95
imp 114 179
all 180
all 181
= 10 8
imp 183 95
all 184
imp 185 95
imp 186 95
all 187
= 175 8
imp 189 95
all 190
imp 191 95
imp 110 95
imp 192 193
all 194
all 195
= 0 1
imp 197 95
s 0
= 8 199
imp 200 95
all 201
imp 202 95
imp 198 203
all 204
imp 114 95
= 11 20
imp 207 95
all 208
imp 209 95
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
+ 57 0
* 57 8
s 223
= 222 224
imp 225 95
all 226
imp 227 95
* 0 224
+ 229 1
= 20 230
imp 231 95
all 232
imp 233 95
imp 234 95
imp 228 235
imp 236 95
= 175 1
imp 238 95
all 239
imp 240 95
* 174 118
s 242
= 10 243
imp 244 95
all 245
imp 246 95
* 0 243
+ 248 8
= 133 249
imp 250 95
all 251
imp 252 95
imp 253 95
imp 247 254
imp 255 95
= 222 20
imp 257 95
all 258
imp 259 95
v n5
= 76 261
imp 262 95
all 263
imp 264 95
imp 265 95
imp 260 266
imp 267 95
+ 8 20
s 269
+ 270 0
s 174
* 272 118
s 273
= 271 274
imp 275 95
all 276
imp 277 95
* 0 274
+ 279 269
= 133 280
imp 281 95
all 282
imp 283 95
imp 284 95
imp 278 285
imp 286 95
imp 268 287
imp 268 95
= 10 274
imp 290 95
all 291
imp 292 95
+ 279 8
= 133 294
imp 295 95
all 296
imp 297 95
imp 298 95
imp 293 299
imp 300 95
imp 289 301
imp 302 95
imp 288 303
imp 304 95
imp 256 305
imp 241 306
all 307
all 308
imp 237 95
imp 309 310
imp 311 95
imp 312 95
imp 237 313
imp 314 95
imp 315 95
all 316
imp 317 95
imp 318 95
all 319
imp 320 95
all 321
= 222 9
imp 323 95
all 324
imp 325 95
all 326
= 222 8
imp 328 95
all 329
imp 330 95
= 222 75
imp 332 95
all 333
imp 334 95
imp 331 335
imp 260 336
all 337
all 338
* 118 0
= 340 20
imp 341 95
all 342
imp 343 95
= 340 75
imp 345 95
all 346
imp 347 95
imp 344 348
all 349
all 350
all 351
imp 179 114
all 353
all 354
= 28 75
imp 356 95
all 357
imp 358 95
imp 331 359
all 360
all 361
= 11 118
imp 363 95
all 364
imp 365 95
= 65 20
imp 367 95
all 368
imp 369 95
imp 366 370
imp 331 371
all 372
imp 127 95
imp 373 374
imp 375 95
imp 376 95
imp 331 377
imp 378 95
imp 379 95
all 380
imp 381 95
all 382
all 383
s 118
= 10 385
imp 386 95
all 387
imp 388 95
* 385 0
+ 390 8
= 391 20
imp 392 95
all 393
imp 394 95
imp 395 95
imp 389 396
imp 397 95
imp 398 95
all 399
imp 400 95
all 401
all 402
* 243 0
+ 404 8
= 405 133
imp 406 95
all 407
imp 408 95
imp 409 95
imp 247 410
imp 411 95
imp 412 256
all 413
all 414
all 415
all 416
imp 256 95
all 418
imp 419 95
all 420
all 421
all 422
imp 331 203
all 424
* 8 8
* 8 426
s 427
= 64 428
imp 429 95
all 430
imp 431 95
imp 331 432
all 433
* 118 20
* 435 65
* 154 76
= 436 437
all 438
all 439
all 440
all 441
= 222 133
imp 443 95
all 444
imp 445 95
= 11 133
imp 447 95
all 448
imp 449 95
= 65 261
imp 451 95
all 452
imp 453 95
imp 450 454
imp 331 455
all 456
= 28 118
imp 458 95
all 459
imp 460 95
= 10 20
imp 462 95
all 463
imp 464 95
* 174 261
s 466
* 467 8
* 385 261
s 469
* 470 0
s 471
= 468 472
imp 473 95
all 474
imp 475 95
imp 476 95
all 477
imp 478 95
imp 465 479
imp 461 480
imp 457 481
imp 446 482
all 483
all 484
all 485
all 486
s 76
* 8 488
+ 489 0
* 20 490
s 491
s 75
* 493 488
= 492 494
all 495
all 496
all 497
= 65 118
imp 499 95
all 500
imp 501 95
imp 210 502
imp 331 503
all 504
= 10 118
imp 506 95
all 507
imp 508 95
* 9 133
s 510
* 511 0
* 385 133
s 513
* 514 20
s 515
= 512 516
imp 517 95
all 518
imp 519 95
imp 509 520
all 521
imp 522 95
all 523
imp 524 95
imp 505 525
imp 260 526
all 527
all 528
s 390
+ 435 8
* 530 531
+ 20 532
* 0 531
+ 534 20
* 535 385
+ 536 8
= 533 537
all 538
all 539
all 540
all 541
= 175 514
imp 543 95
all 544
imp 545 95
* 0 514
+ 547 20
= 261 548
imp 549 95
all 550
imp 551 95
imp 552 95
imp 546 553
imp 554 95
* 514 0
= 556 8
imp 557 95
all 558
imp 559 95
+ 261 8
= 561 548
imp 562 95
all 563
imp 564 95
imp 565 95
imp 546 566
imp 567 95
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 222 118
imp 576 95
all 577
imp 578 95
= 65 133
imp 580 95
all 581
imp 582 95
imp 366 583
imp 331 584
all 585
= 8 548
imp 587 95
all 588
imp 589 95
imp 590 95
imp 546 591
imp 592 95
= 175 261
imp 594 95
all 595
imp 596 95
v n6
* 174 598
s 599
= 10 600
imp 601 95
all 602
imp 603 95
v n7
* 0 600
+ 606 8
= 605 607
imp 608 95
all 609
imp 610 95
imp 611 95
imp 604 612
imp 613 95
= 118 607
imp 615 95
all 616
imp 617 95
imp 618 95
imp 604 619
imp 620 95
imp 614 621
imp 597 622
all 623
all 624
imp 625 95
imp 593 626
imp 627 95
imp 628 95
all 629
imp 630 95
imp 366 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 256 450
all 639
all 640
all 641
all 642
imp 206 465
all 644
all 645
s 133
+ 647 0
s 261
= 648 649
imp 650 95
all 651
imp 652 95
* 647 8
+ 654 118
= 655 261
* 647 0
+ 657 20
= 658 261
imp 659 210
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 175 385
imp 669 95
all 670
imp 671 95
+ 390 20
= 673 133
imp 674 95
all 675
imp 676 95
imp 677 95
imp 672 678
imp 679 95
= 391 133
imp 681 95
all 682
imp 683 95
imp 684 95
imp 389 685
imp 686 95
imp 687 110
imp 680 688
all 689
all 690
all 691
all 692
imp 256 412
all 694
all 695
all 696
all 697
= 10 514
imp 699 95
all 700
imp 701 95
+ 547 8
= 261 703
imp 704 95
all 705
imp 706 95
imp 707 95
imp 702 708
imp 709 95
imp 710 110
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 134 8
imp 718 95
all 719
imp 720 95
* 174 133
s 722
= 10 723
imp 724 95
all 725
imp 726 95
* 0 723
+ 728 8
= 118 729
imp 730 95
all 731
imp 732 95
imp 733 95
imp 727 734
imp 735 95
imp 614 736
imp 597 737
all 738
all 739
imp 740 95
all 741
imp 742 95
imp 721 743
imp 373 744
imp 331 745
all 746
all 747
all 748
all 749
+ 385 0
s 654
= 751 752
imp 753 95
all 754
imp 755 95
* 0 752
+ 757 118
= 20 758
imp 759 95
all 760
imp 761 95
imp 762 95
imp 756 763
imp 764 95
= 175 598
imp 766 95
all 767
imp 768 95
* 174 605
s 770
= 10 771
imp 772 95
all 773
imp 774 95
v n8
* 0 771
+ 777 8
= 776 778
imp 779 95
all 780
imp 781 95
imp 782 95
imp 775 783
imp 784 95
imp 785 256
imp 769 786
all 787
all 788
imp 789 95
imp 765 790
imp 791 95
imp 792 95
all 793
imp 794 95
imp 795 95
all 796
imp 797 95
all 798
all 799
all 800
all 801
* 174 776
s 803
= 10 804
imp 805 95
all 806
imp 807 95
v n9
* 0 804
+ 810 8
= 809 811
imp 812 95
all 813
imp 814 95
imp 815 95
imp 808 816
imp 817 95
imp 818 614
imp 597 819
all 820
all 821
= 175 118
imp 823 95
all 824
imp 825 95
= 261 729
imp 827 95
all 828
imp 829 95
imp 830 95
imp 727 831
imp 832 95
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
= 76 605
imp 844 95
all 845
imp 846 95
imp 847 95
imp 260 848
imp 849 95
imp 850 287
imp 850 95
imp 852 301
imp 853 95
imp 851 854
imp 855 95
imp 256 856
imp 769 857
all 858
all 859
imp 765 95
imp 860 861
imp 862 95
imp 863 95
imp 237 864
imp 865 95
imp 866 95
all 867
imp 868 95
imp 869 95
all 870
imp 871 95
= 76 118
imp 873 95
all 874
imp 875 95
imp 876 95
imp 260 877
imp 878 95
imp 879 95
s 598
= 175 881
imp 882 95
all 883
imp 884 95
imp 885 857
all 886
all 887
s 647
* 889 8
s 890
= 751 891
imp 892 95
all 893
imp 894 95
* 0 891
+ 896 118
= 20 897
imp 898 95
all 899
imp 900 95
imp 901 95
imp 895 902
imp 903 95
imp 904 95
imp 888 905
imp 906 95
imp 907 95
imp 237 908
imp 909 95
imp 910 95
all 911
imp 912 95
imp 913 95
all 914
imp 915 95
imp 880 916
imp 872 917
all 918
all 919
all 920
+ 118 133
s 922
+ 923 0
= 924 891
imp 925 95
all 926
imp 927 95
+ 896 922
= 20 929
imp 930 95
all 931
imp 932 95
imp 933 95
imp 928 934
imp 935 95
imp 936 95
imp 888 937
imp 938 95
imp 939 95
imp 237 940
imp 941 95
imp 942 95
all 943
imp 944 95
imp 945 95
all 946
imp 947 95
imp 879 948
imp 872 949
all 950
all 951
all 952
imp 872 95
all 954
imp 955 95
all 956
all 957
= 76 598
imp 959 95
all 960
imp 961 95
imp 962 95
imp 260 963
imp 964 95
imp 965 287
imp 965 95
imp 967 301
imp 968 95
imp 966 969
imp 970 95
imp 256 971
imp 769 972
all 973
all 974
imp 975 861
imp 976 95
imp 977 95
imp 237 978
imp 979 95
imp 980 95
all 981
imp 982 95
imp 983 95
all 984
imp 985 95
= 751 605
imp 987 95
all 988
imp 989 95
s 385
* 991 133
s 992
= 10 993
imp 994 95
all 995
imp 996 95
* 0 993
+ 998 8
= 261 999
imp 1000 95
all 1001
imp 1002 95
imp 1003 95
imp 997 1004
imp 1005 95
= 340 605
imp 1007 95
all 1008
imp 1009 95
imp 1010 95
imp 579 1011
imp 1012 95
= 0 269
imp 1013 1014
imp 1013 95
= 0 8
imp 1016 1017
imp 1018 95
imp 1015 1019
imp 1020 95
imp 1006 1021
imp 555 1022
imp 990 1023
all 1024
all 1025
all 1026
imp 1027 861
imp 1028 95
imp 1029 95
imp 237 1030
imp 1031 95
imp 1032 95
all 1033
imp 1034 95
imp 1035 95
all 1036
imp 1037 95
imp 986 1038
all 1039
all 1040
imp 1038 95
all 1042
imp 1043 95
all 1044
+ 0 57
= 199 1046
all 1047
s 57
* 1049 118
+ 1050 8
* 1049 20
+ 1052 0
+ 1051 1053
+ 118 20
* 1049 1055
+ 1056 11
= 1054 1057
all 1058
all 1059
all 1060
all 1061
* 1049 0
+ 1063 1049
* 1049 1046
+ 1065 1
= 1064 1066
all 1067
+ 57 57
* 1049 57
+ 1070 1
= 1069 1071
= 1049 1071
* 1049 8
+ 1074 0
* 20 1075
* 1049 75
+ 1077 76
= 1076 1078
all 1079
all 1080
all 1081
* 1071 1071
* 1049 1071
+ 1084 1
= 1083 1085
+ 1085 57
+ 1084 57
= 1087 1088
* 1049 1085
+ 1090 1
+ 1091 1071
* 1049 1088
+ 1093 1
= 1092 1094
* 1071 1088
= 1096 1094
+ 1094 57
+ 1093 57
= 1098 1099
+ 1071 57
+ 1070 57
= 1101 1102
+ 1088 57
* 1049 1102
+ 1105 1
= 1104 1106
+ 57 1099
* 1049 1106
+ 1109 1
= 1108 1110
+ 1085 1071
= 1112 1106
* 1071 1102
= 1114 1106
* 1071 1106
= 1116 1110
s 1049
= 1118 1102
+ 1102 57
= 1120 1085
s 1118
= 1122 1085
s 1122
= 1124 1088
s 1124
= 1126 1106
= 648 118
imp 1128 95
all 1129
imp 1130 95
s 152
+ 1132 0
= 1133 154
imp 1134 95
all 1135
imp 1136 95
imp 114 1137
imp 260 1138
imp 1131 1139
all 1140
all 1141
all 1142
all 1143
+ 1110 57
+ 1109 57
= 1145 1146
+ 1106 57
+ 1105 57
= 1148 1149
+ 1149 57
= 1151 1091
+ 1146 1102
* 1049 1091
+ 1154 1
= 1153 1155
* 1071 1085
= 1157 1091
* 1071 1091
= 1159 1155
+ 1088 1102
= 1161 1091
+ 1094 1106
= 1163 1155
+ 1102 1071
= 1165 1088
+ 1106 1085
= 1167 1094
+ 1102 1102
= 1169 1106
+ 57 1071
= 1171 1102
+ 57 1088
= 1173 1106
+ 1071 1094
= 1175 1110
* 57 1102
= 1177 1102
* 57 1106
= 1179 1106
* 57 1110
= 1181 1110
* 1110 605
= 751 1183
imp 1184 95
all 1185
imp 1186 95
= 175 470
imp 1188 95
all 1189
imp 1190 95
* 0 470
+ 1192 20
= 598 1193
imp 1194 95
all 1195
imp 1196 95
imp 1197 95
imp 1191 1198
imp 1199 95
* 991 261
s 1201
= 10 1202
imp 1203 95
all 1204
imp 1205 95
* 0 1202
+ 1207 8
= 598 1208
imp 1209 95
all 1210
imp 1211 95
imp 1212 95
imp 1206 1213
imp 1214 95
= 340 1183
imp 1216 95
all 1217
imp 1218 95
imp 1219 95
imp 579 1220
imp 1221 95
imp 1222 1014
imp 1222 95
imp 1224 1017
imp 1225 95
imp 1223 1226
imp 1227 95
imp 1215 1228
imp 1200 1229
imp 1187 1230
all 1231
all 1232
all 1233
* 57 133
s 1235
s 1236
* 1237 20
s 1238
= 10 1239
imp 1240 95
all 1241
imp 1242 95
* 0 1239
+ 1244 8
= 118 1245
imp 1246 95
all 1247
imp 1248 95
imp 1249 95
imp 1243 1250
imp 1251 95
+ 1235 0
= 1253 8
imp 1254 95
all 1255
imp 1256 95
imp 1252 1257
imp 1234 1258
imp 446 1259
all 1260
all 1261
all 1262
all 1263
= 11 1
imp 1265 95
all 1266
imp 1267 95
imp 1268 197
all 1269
= 751 598
imp 1271 95
all 1272
imp 1273 95
= 340 598
imp 1275 95
all 1276
imp 1277 95
imp 1278 95
imp 579 1279
imp 1280 95
imp 1281 1014
imp 1281 95
imp 1283 1017
imp 1284 95
imp 1282 1285
imp 1286 95
imp 1006 1287
imp 555 1288
imp 1274 1289
all 1290
all 1291
all 1292
= 119 133
imp 1294 95
all 1295
imp 1296 95
= 134 605
imp 1298 95
all 1299
imp 1300 95
* 647 261
s 1302
= 10 1303
imp 1304 95
all 1305
imp 1306 95
* 0 1303
+ 1308 8
= 598 1309
imp 1310 95
all 1311
imp 1312 95
imp 1313 95
imp 1307 1314
imp 1315 95
imp 1316 114
imp 1200 1317
imp 1301 1318
imp 1297 1319
all 1320
all 1321
all 1322
all 1323
imp 1293 1324
all 1325
all 1326
all 1327
+ 1091 57
+ 1090 57
= 1329 1330
+ 57 1085
= 1332 1088
+ 1102 1330
= 1334 1110
* 1071 133
s 1336
s 1337
* 1338 20
s 1339
= 10 1340
imp 1341 95
all 1342
imp 1343 95
* 0 1340
+ 1345 8
= 118 1346
imp 1347 95
all 1348
imp 1349 95
imp 1350 95
imp 1344 1351
imp 1352 95
* 1102 133
+ 1354 0
= 1355 8
imp 1356 95
all 1357
imp 1358 95
imp 1353 1359
imp 1234 1360
imp 446 1361
all 1362
all 1363
all 1364
all 1365
+ 1071 1085
= 1367 1106
+ 1085 1091
= 1369 1110
* 1102 1071
= 1371 1106
* 1102 1085
= 1373 1110
s 1354
s 1375
* 1376 20
s 1377
= 10 1378
imp 1379 95
all 1380
imp 1381 95
* 0 1378
+ 1383 8
= 118 1384
imp 1385 95
all 1386
imp 1387 95
imp 1388 95
imp 1382 1389
imp 1390 95
* 1106 133
+ 1392 0
= 1393 8
imp 1394 95
all 1395
imp 1396 95
imp 1391 1397
imp 1234 1398
imp 446 1399
all 1400
all 1401
all 1402
all 1403
+ 1071 1102
= 1405 1088
+ 1088 1149
= 1407 1110
+ 57 1102
= 1409 1085
+ 1091 1085
= 1411 1110
* 1085 1102
= 1413 1110
* 1085 133
s 1415
s 1416
* 1417 20
s 1418
= 10 1419
imp 1420 95
all 1421
imp 1422 95
* 0 1419
+ 1424 8
= 118 1425
imp 1426 95
all 1427
imp 1428 95
imp 1429 95
imp 1423 1430
imp 1431 95
* 1094 133
+ 1433 0
= 1434 8
imp 1435 95
all 1436
imp 1437 95
imp 1432 1438
imp 1234 1439
imp 446 1440
all 1441
all 1442
all 1443
all 1444
+ 1149 1088
= 1446 1110
* 1106 1071
= 1448 1110
s 1392
s 1450
* 1451 20
s 1452
= 10 1453
imp 1454 95
all 1455
imp 1456 95
* 0 1453
+ 1458 8
= 118 1459
imp 1460 95
all 1461
imp 1462 95
imp 1463 95
imp 1457 1464
imp 1465 95
* 1155 133
+ 1467 0
= 1468 8
imp 1469 95
all 1470
imp 1471 95
imp 1466 1472
imp 1234 1473
imp 446 1474
all 1475
all 1476
all 1477
all 1478
imp 1006 1228
imp 555 1480
imp 1187 1481
all 1482
all 1483
all 1484
* 1110 133
s 1486
* 1487 8
s 1488
= 751 1489
imp 1490 95
all 1491
imp 1492 95
* 0 1489
+ 1494 118
= 20 1495
imp 1496 95
all 1497
imp 1498 95
imp 1499 95
imp 1493 1500
imp 1501 95
imp 1502 95
imp 1485 1503
imp 1504 95
imp 1505 95
imp 237 1506
imp 1507 95
imp 1508 95
all 1509
imp 1510 95
imp 1511 95
all 1512
imp 1513 95
* 1110 20
s 1515
+ 1516 0
= 1517 8
imp 1518 95
all 1519
imp 1520 95
imp 1521 95
imp 1514 1522
imp 1523 95
imp 1524 95
all 1525
imp 1526 95
imp 331 1527
all 1528
+ 0 0
= 8 1530
imp 1531 95
all 1532
imp 1533 95
imp 192 95
imp 1038 1535
imp 1536 95
imp 1537 95
all 1538
imp 1539 95
imp 1540 95
imp 1534 1541
imp 1542 95
imp 1543 95
imp 192 1544
imp 1545 95
imp 1546 95
all 1547
imp 1548 95
all 1549
+ 1110 1071
* 1049 1149
+ 1552 1
= 1551 1553
* 1071 1149
= 1555 1553
* 1071 1553
* 1049 1553
+ 1558 1
= 1557 1559
+ 1559 57
+ 1558 57
= 1561 1562
* 1049 1559
+ 1564 1
+ 1565 1071
* 1049 1562
+ 1567 1
= 1566 1568
* 1071 1562
= 1570 1568
+ 1568 57
+ 1567 57
= 1572 1573
* 1049 1568
+ 1575 1
+ 1576 1071
* 1049 1573
+ 1578 1
= 1577 1579
* 1071 1573
= 1581 1579
* 1071 1579
* 1049 1579
+ 1584 1
= 1583 1585
* 1071 1585
* 1049 1585
+ 1588 1
= 1587 1589
* 1071 1589
* 1049 1589
+ 1592 1
= 1591 1593
+ 57 1593
+ 1592 57
= 1595 1596
+ 1593 57
= 1598 1596
+ 1063 57
= 20 1600
+ 1074 57
* 20 1602
+ 75 0
* 1049 1604
+ 1605 57
= 1603 1606
imp 1601 1607
all 1608
all 1609
all 1610
+ 1589 57
+ 1588 57
= 1612 1613
+ 1596 57
* 1049 1613
+ 1616 1
= 1615 1617
+ 1585 57
+ 1584 57
= 1619 1620
+ 1613 1071
* 1049 1620
+ 1623 57
= 1622 1624
+ 1617 1085
* 1049 1624
+ 1627 1
= 1626 1628
+ 1589 1071
+ 1623 1
= 1630 1631
* 1071 1620
= 1633 1631
+ 1631 57
= 1635 1624
* 1049 1631
+ 1637 1
+ 1638 1071
= 1639 1628
* 1071 1624
= 1641 1628
+ 1155 1071
* 1049 1330
+ 1644 1
= 1643 1645
* 1071 1330
= 1647 1645
+ 1645 57
+ 1644 57
= 1649 1650
* 1049 1645
+ 1652 1
+ 1653 1071
* 1049 1650
+ 1655 1
= 1654 1656
* 1071 1650
= 1658 1656
+ 1656 57
+ 1655 57
= 1660 1661
* 1049 1656
+ 1663 1
+ 1664 1071
* 1049 1661
+ 1666 1
= 1665 1667
* 1071 1661
= 1669 1667
+ 1667 57
+ 1666 57
= 1671 1672
* 1049 1667
+ 1674 1
+ 1675 1071
* 1049 1672
+ 1677 1
= 1676 1678
* 1071 1672
= 1680 1678
* 1071 1678
* 1049 1678
+ 1683 1
= 1682 1684
+ 1684 57
+ 1683 57
= 1686 1687
* 1049 1684
+ 1689 1
+ 1690 1071
* 1049 1687
+ 1692 1
= 1691 1693
* 1071 1687
= 1695 1693
+ 1693 57
+ 1692 57
= 1697 1698
* 1071 1667
= 1700 1675
+ 1675 57
+ 1674 57
= 1702 1703
* 1049 1675
+ 1705 1
+ 1706 1071
* 1049 1703
+ 1708 1
= 1707 1709
* 1071 1703
= 1711 1709
+ 1709 57
+ 1708 57
= 1713 1714
+ 1330 1085
= 1716 1146
+ 1146 57
= 1718 1553
+ 1650 1330
= 1720 1559
+ 1661 1650
= 1722 1568
+ 1672 1661
= 1724 1579
+ 1678 1667
= 1726 1585
+ 1687 1703
= 1728 1631
+ 1698 1714
= 1730 1628
* 1049 1110
+ 1732 1
+ 1733 1071
* 1049 1146
+ 1735 1
= 1734 1736
* 1071 1146
= 1738 1736
+ 1736 57
+ 1735 57
= 1740 1741
* 1049 1736
+ 1743 1
+ 1744 1071
* 1049 1741
+ 1746 1
= 1745 1747
* 1071 1741
= 1749 1747
+ 1747 57
+ 1746 57
= 1751 1752
* 1049 1747
+ 1754 1
+ 1755 1071
* 1049 1752
+ 1757 1
= 1756 1758
* 1071 1752
= 1760 1758
+ 1758 57
+ 1757 57
= 1762 1763
* 1049 1758
+ 1765 1
+ 1766 1071
* 1049 1763
+ 1768 1
= 1767 1769
* 1071 1763
= 1771 1769
+ 1769 57
+ 1768 57
= 1773 1774
* 1049 1769
+ 1776 1
+ 1777 1071
* 1049 1774
+ 1779 1
= 1778 1780
* 1071 1774
= 1782 1780
* 1049 1094
+ 1784 1
+ 1785 1071
* 1049 1099
+ 1787 1
= 1786 1788
* 1071 1099
= 1790 1788
+ 1788 57
+ 1787 57
= 1792 1793
* 1049 1788
+ 1795 1
+ 1796 1071
* 1049 1793
+ 1798 1
= 1797 1799
* 1071 1793
= 1801 1799
+ 1799 57
+ 1798 57
= 1803 1804
* 1049 1799
+ 1806 1
+ 1807 1071
* 1049 1804
+ 1809 1
= 1808 1810
* 1071 1804
= 1812 1810
* 1071 1810
* 1049 1810
+ 1815 1
= 1814 1816
+ 1816 57
+ 1815 57
= 1818 1819
+ 1106 1071
= 1821 1091
+ 1146 1088
= 1823 1645
+ 1741 1099
= 1825 1656
+ 1752 1793
= 1827 1667
+ 1763 1804
= 1829 1678
+ 1774 1810
= 1831 1687
+ 1780 1819
= 1833 1698
* 1071 1656
= 1835 1664
+ 1664 57
+ 1663 57
= 1837 1838
* 1049 1664
+ 1840 1
+ 1841 1071
* 1049 1838
+ 1843 1
= 1842 1844
* 1071 1838
= 1846 1844
+ 1844 57
+ 1843 57
= 1848 1849
* 1049 1844
+ 1851 1
+ 1852 1071
* 1049 1849
+ 1854 1
= 1853 1855
* 1071 1849
= 1857 1855
+ 1855 57
+ 1854 57
= 1859 1860
* 1071 1155
* 1049 1155
+ 1863 1
= 1862 1864
+ 1864 57
+ 1863 57
= 1866 1867
* 1049 1864
+ 1869 1
+ 1870 1071
* 1049 1867
+ 1872 1
= 1871 1873
* 1071 1867
= 1875 1873
+ 1873 57
+ 1872 57
= 1877 1878
* 1049 1873
+ 1880 1
+ 1881 1071
* 1049 1878
+ 1883 1
= 1882 1884
* 1071 1878
= 1886 1884
+ 1884 57
+ 1883 57
= 1888 1889
+ 1650 1091
= 1891 1741
+ 1656 1155
= 1893 1747
+ 1838 1867
= 1895 1758
+ 1849 1878
= 1897 1769
+ 1860 1889
= 1899 1780
* 1071 1110
= 1901 1733
+ 1733 57
+ 1732 57
= 1903 1904
* 1049 1733
+ 1906 1
+ 1907 1071
* 1049 1904
+ 1909 1
= 1908 1910
* 1071 1904
= 1912 1910
+ 1910 57
+ 1909 57
= 1914 1915
* 1049 1910
+ 1917 1
+ 1918 1071
* 1049 1915
+ 1920 1
= 1919 1921
* 1071 1915
= 1923 1921
+ 1921 57
+ 1920 57
= 1925 1926
* 1049 1921
+ 1928 1
+ 1929 1071
* 1049 1926
+ 1931 1
= 1930 1932
* 1071 1926
= 1934 1932
* 1071 1736
= 1936 1744
* 1071 1744
* 1049 1744
+ 1939 1
= 1938 1940
+ 1940 57
+ 1939 57
= 1942 1943
+ 1106 1102
= 1945 1330
+ 1110 1106
= 1947 1645
+ 1904 1146
= 1949 1656
+ 1915 1736
= 1951 1838
+ 1926 1744
= 1953 1849
+ 1932 1943
= 1955 1860
+ 1155 57
+ 1154 57
= 1957 1958
+ 1864 1071
* 1049 1958
+ 1961 1
= 1960 1962
* 1071 1958
= 1964 1962
+ 1962 57
+ 1961 57
= 1966 1967
* 1049 1962
+ 1969 1
+ 1970 1071
* 1049 1967
+ 1972 1
= 1971 1973
* 1071 1967
= 1975 1973
+ 1973 57
+ 1972 57
= 1977 1978
* 1049 1973
+ 1980 1
+ 1981 1071
* 1049 1978
+ 1983 1
= 1982 1984
* 1071 1978
= 1986 1984
+ 1984 57
+ 1983 57
= 1988 1989
+ 1553 57
+ 1552 57
= 1991 1992
+ 1559 1071
* 1049 1992
+ 1995 1
= 1994 1996
* 1071 1992
= 1998 1996
+ 1996 57
+ 1995 57
= 2000 2001
* 1049 1996
+ 2003 1
+ 2004 1071
* 1049 2001
+ 2006 1
= 2005 2007
* 1071 2001
= 2009 2007
+ 2007 57
+ 2006 57
= 2011 2012
+ 1091 1102
= 2014 1099
+ 1099 57
= 2016 1110
+ 1958 1149
= 2018 1733
+ 1967 1992
= 2020 1910
+ 1978 2001
= 2022 1921
+ 1989 2012
= 2024 1932
* 1071 1733
= 2026 1907
+ 1907 57
+ 1906 57
= 2028 2029
* 1049 1907
+ 2031 1
+ 2032 1071
* 1049 2029
+ 2034 1
= 2033 2035
* 1071 2029
= 2037 2035
* 1071 1788
= 2039 1796
+ 1796 57
+ 1795 57
= 2041 2042
+ 1110 1088
= 2044 1958
+ 1733 1099
= 2046 1967
+ 2029 1788
= 2048 1978
+ 2035 2042
= 2050 1989
+ 1149 1085
= 2052 1099
+ 1992 1091
= 2054 1793
+ 1793 57
= 2056 1733
+ 2001 1958
= 2058 1907
+ 2012 1967
= 2060 2035
* 1071 1645
= 2062 1653
+ 1085 1102
= 2064 1149
+ 1330 1106
= 2066 1992
+ 1645 1146
= 2068 2001
+ 1653 1741
= 2070 2012
* 1071 1094
= 2072 1785
+ 1785 57
+ 1784 57
= 2074 2075
+ 1102 1088
= 2077 1091
+ 1149 1094
= 2079 1958
+ 1958 57
= 2081 1645
+ 1992 2075
= 2083 1653
+ 1992 57
= 2085 1155
* 1071 1568
= 2087 1576
* 1071 1576
* 1049 1576
+ 2090 1
= 2089 2091
* 1071 2091
* 1049 2091
+ 2094 1
= 2093 2095
* 1071 2095
* 1049 2095
+ 2098 1
= 2097 2099
+ 2099 57
+ 2098 57
= 2101 2102
+ 57 1568
= 2104 1573
+ 1071 1576
= 2106 1579
+ 1085 2091
= 2108 1585
+ 1091 2095
= 2110 1589
+ 1155 2102
= 2112 1596
+ 57 1553
= 2114 1992
+ 1149 1102
= 2116 1094
+ 1992 1149
= 2118 1788
+ 1996 1992
= 2120 2042
* 1992 1102
= 2122 2042
+ 1788 1102
= 2124 1904
+ 1904 57
= 2126 1736
+ 2042 1149
= 2128 1744
* 1049 2042
+ 2130 1
+ 2131 1992
= 2132 1943
* 1992 1149
= 2134 1943
+ 1744 1102
= 2136 1752
+ 1741 57
= 2138 1559
+ 1752 57
= 2140 1565
+ 1943 1149
* 1049 1565
+ 2143 1
= 2142 2144
* 1049 1943
+ 2146 1
+ 2147 1992
* 1049 2144
+ 2149 57
= 2148 2150
* 1992 1992
= 2152 2150
+ 1565 57
+ 1564 57
= 2154 2155
+ 2144 1102
* 1049 2155
+ 2158 57
= 2157 2159
+ 2155 57
= 2161 1568
+ 2159 57
= 2163 1576
+ 2150 1149
= 2165 2091
* 1049 2150
+ 2167 1
+ 2168 1992
+ 2094 57
= 2169 2170
* 1992 2001
= 2172 2170
+ 1576 57
+ 1575 57
= 2174 2175
+ 2091 1102
* 1049 2175
+ 2178 57
= 2177 2179
+ 2175 57
= 2181 1579
+ 2179 57
= 2183 1585
+ 2170 1149
= 2185 1589
* 1049 2170
+ 2187 1
+ 2188 1992
= 2189 1596
* 1992 2012
= 2191 1596
* 1596 605
= 751 2193
imp 2194 95
all 2195
imp 2196 95
= 340 2193
imp 2198 95
all 2199
imp 2200 95
imp 2201 95
imp 579 2202
imp 2203 95
imp 2204 1014
imp 2204 95
imp 2206 1017
imp 2207 95
imp 2205 2208
imp 2209 95
imp 1215 2210
imp 1200 2211
imp 2197 2212
all 2213
all 2214
all 2215
* 1992 133
s 2217
s 2218
* 2219 20
s 2220
= 10 2221
imp 2222 95
all 2223
imp 2224 95
* 0 2221
+ 2226 8
= 118 2227
imp 2228 95
all 2229
imp 2230 95
imp 2231 95
imp 2225 2232
imp 2233 95
+ 2217 0
= 2235 8
imp 2236 95
all 2237
imp 2238 95
imp 2234 2239
imp 2216 2240
imp 446 2241
all 2242
all 2243
all 2244
all 2245
+ 1155 1088
= 2247 2075
+ 2075 57
= 2249 1788
* 1071 1559
= 2251 1565
+ 2144 1071
+ 2158 1
= 2253 2254
* 1071 2155
= 2256 2254
+ 2254 57
= 2258 2159
* 1049 2254
+ 2260 1
+ 2261 1071
* 1049 2159
+ 2263 1
= 2262 2264
* 1071 2159
= 2266 2264
* 1071 2264
* 1049 2264
+ 2269 1
= 2268 2270
+ 2270 57
+ 2269 57
= 2272 2273
* 1049 2270
+ 2275 1
+ 2276 1071
* 1049 2273
+ 2278 1
= 2277 2279
* 1071 2273
= 2281 2279
+ 2279 57
+ 2278 57
= 2283 2284
+ 57 2155
= 2286 1568
+ 1071 2159
= 2288 2175
+ 1088 2264
= 2290 2179
+ 1099 2273
= 2292 1589
+ 1788 2284
= 2294 1596
+ 57 1785
= 2296 2075
* 2075 1071
* 1049 2075
+ 2299 1
= 2298 2300
+ 1094 1071
= 2302 1110
+ 2075 1088
= 2304 1736
+ 2300 1094
= 2306 1744
* 1049 2300
+ 2308 1
+ 2309 2075
= 2310 1943
* 2075 1088
= 2312 1943
+ 1736 1071
= 2314 1559
+ 1744 1088
= 2316 2155
+ 1943 1094
= 2318 2159
+ 2147 2075
+ 2263 57
= 2320 2321
* 2075 1099
= 2323 2321
* 2075 1788
* 1049 2321
+ 2326 1
= 2325 2327
+ 2159 1071
= 2329 2175
+ 2321 1088
= 2331 1585
+ 2327 1094
= 2333 1589
* 1049 2327
+ 2335 1
+ 2336 2075
= 2337 1596
* 2075 2042
= 2339 1596
* 2075 133
s 2341
s 2342
* 2343 20
s 2344
= 10 2345
imp 2346 95
all 2347
imp 2348 95
* 0 2345
+ 2350 8
= 118 2351
imp 2352 95
all 2353
imp 2354 95
imp 2355 95
imp 2349 2356
imp 2357 95
* 1653 133
+ 2359 0
= 2360 8
imp 2361 95
all 2362
imp 2363 95
imp 2358 2364
imp 2216 2365
imp 446 2366
all 2367
all 2368
all 2369
all 2370
+ 1099 1071
= 2372 1146
+ 1788 1088
= 2374 1741
* 1071 2254
= 2376 2261
+ 2261 57
+ 2260 57
= 2378 2379
* 1049 2261
+ 2381 1
+ 2382 1071
* 1049 2379
+ 2384 1
= 2383 2385
* 1071 2379
= 2387 2385
* 1071 2385
* 1049 2385
+ 2390 1
= 2389 2391
+ 2391 57
+ 2390 57
= 2393 2394
+ 1102 2254
= 2396 2175
+ 1149 2379
= 2398 1585
+ 1553 2385
= 2400 1589
+ 1559 2394
= 2402 1596
+ 57 1736
= 2404 1741
* 1741 1071
= 2406 1747
* 1741 1085
= 2408 1755
* 1741 1091
* 1049 1755
+ 2411 1
= 2410 2412
+ 1747 1102
= 2414 2155
+ 1755 1106
= 2416 2254
+ 2412 1146
= 2418 2379
* 1049 2412
+ 2420 1
+ 2421 1741
+ 2384 57
= 2422 2423
* 1741 1958
= 2425 2423
+ 2254 1102
= 2427 2175
+ 2379 1106
= 2429 2179
+ 2423 1146
= 2431 1589
* 1049 2423
+ 2433 1
+ 2434 1741
= 2435 1596
* 1741 1967
= 2437 1596
* 1741 133
s 2439
s 2440
* 2441 20
s 2442
= 10 2443
imp 2444 95
all 2445
imp 2446 95
* 0 2443
+ 2448 8
= 118 2449
imp 2450 95
all 2451
imp 2452 95
imp 2453 95
imp 2447 2454
imp 2455 95
* 2012 133
+ 2457 0
= 2458 8
imp 2459 95
all 2460
imp 2461 95
imp 2456 2462
imp 2216 2463
imp 446 2464
all 2465
all 2466
all 2467
all 2468
+ 1553 1102
= 2470 1958
+ 1559 1149
= 2472 1967
+ 1967 57
= 2474 1653
* 1071 1565
= 2476 2144
+ 2144 57
+ 2143 57
= 2478 2479
+ 2149 1
+ 2481 1071
* 1049 2479
+ 2483 1
= 2482 2484
* 1071 2479
= 2486 2484
+ 2484 57
+ 2483 57
= 2488 2489
* 1049 2484
+ 2491 1
+ 2492 1071
* 1049 2489
+ 2494 1
= 2493 2495
* 1071 2489
= 2497 2495
* 1071 2495
* 1049 2495
+ 2500 1
= 2499 2501
+ 2501 57
+ 2500 57
= 2503 2504
+ 57 1559
= 2506 1562
+ 1071 1565
= 2508 1568
+ 1085 2479
= 2510 2175
+ 1330 2489
= 2512 1585
+ 1645 2495
= 2514 1589
+ 1653 2504
= 2516 1596
+ 57 1962
= 2518 1967
+ 1958 1091
= 2520 1904
+ 1967 1958
= 2522 1744
+ 1973 1967
= 2524 1943
* 1967 1102
= 2526 1943
* 1967 1106
= 2528 2147
+ 1744 1085
= 2530 1565
+ 1943 1091
= 2532 2479
+ 2147 1958
= 2534 2489
* 1049 2147
+ 2536 1
+ 2537 1967
+ 2494 57
= 2538 2539
* 1967 1146
= 2541 2539
+ 2479 1085
= 2543 2175
+ 2489 1091
= 2545 2179
+ 2539 1958
= 2547 1589
* 1049 2539
+ 2549 1
+ 2550 1967
= 2551 1596
* 1967 1741
= 2553 1596
* 1967 133
s 2555
s 2556
* 2557 20
s 2558
= 10 2559
imp 2560 95
all 2561
imp 2562 95
* 0 2559
+ 2564 8
= 118 2565
imp 2566 95
all 2567
imp 2568 95
imp 2569 95
imp 2563 2570
imp 2571 95
* 2035 133
+ 2573 0
= 2574 8
imp 2575 95
all 2576
imp 2577 95
imp 2572 2578
imp 2216 2579
imp 446 2580
all 2581
all 2582
all 2583
all 2584
+ 1330 1071
= 2586 1099
+ 1645 1085
= 2588 1788
+ 1653 1330
= 2590 2042
+ 2042 57
= 2592 1799
* 1071 2144
= 2594 2481
* 1071 2481
* 1049 2481
+ 2597 1
= 2596 2598
+ 2598 57
+ 2597 57
= 2600 2601
* 1049 2598
+ 2603 1
+ 2604 1071
* 1049 2601
+ 2606 1
= 2605 2607
* 1071 2601
= 2609 2607
+ 2607 57
+ 2606 57
= 2611 2612
+ 1088 2144
= 2614 2175
+ 1099 2481
= 2616 2179
+ 1793 2601
= 2618 1589
+ 1799 2612
= 2620 1596
+ 57 1796
= 2622 2042
* 2042 1071
= 2624 2131
+ 2042 1099
= 2626 1565
+ 2131 1788
= 2628 2144
* 1049 2131
+ 2630 1
+ 2631 2042
= 2632 2150
* 2042 1088
= 2634 2150
* 2042 1094
= 2636 2168
+ 2144 1088
= 2638 2175
+ 2150 1099
= 2640 1585
+ 2168 1788
= 2642 1589
* 1049 2168
+ 2644 1
+ 2645 2042
= 2646 1596
* 2042 2075
= 2648 1596
* 2042 133
s 2650
s 2651
* 2652 20
s 2653
= 10 2654
imp 2655 95
all 2656
imp 2657 95
* 0 2654
+ 2659 8
= 118 2660
imp 2661 95
all 2662
imp 2663 95
imp 2664 95
imp 2658 2665
imp 2666 95
* 1989 133
+ 2668 0
= 2669 8
imp 2670 95
all 2671
imp 2672 95
imp 2667 2673
imp 2216 2674
imp 446 2675
all 2676
all 2677
all 2678
all 2679
+ 1088 1071
= 2681 1149
+ 1099 1085
= 2683 1992
+ 1793 1091
= 2685 2001
+ 1799 1958
= 2687 2012
+ 2001 57
= 2689 1864
+ 2012 57
= 2691 1870
* 1071 1758
= 2693 1766
* 1071 1766
* 1049 1766
+ 2696 1
= 2695 2697
* 1071 2697
* 1049 2697
+ 2700 1
= 2699 2701
+ 2701 57
+ 2700 57
= 2703 2704
+ 57 1146
= 2706 1553
+ 1071 1741
= 2708 1562
+ 1085 1752
= 2710 1573
+ 1091 1758
= 2712 1579
+ 1155 1766
= 2714 1585
+ 1864 2697
= 2716 1589
+ 1870 2704
= 2718 1596
+ 57 2007
= 2720 2012
+ 2001 1992
= 2722 1799
+ 2012 2001
= 2724 1810
* 1049 2012
+ 2726 1
+ 2727 2012
= 2728 1819
* 2012 1102
= 2730 1819
+ 1793 1102
= 2732 1736
+ 1804 1149
= 2734 1747
+ 1810 1992
+ 1754 57
= 2736 2737
+ 2737 57
= 2739 1758
+ 1819 2001
= 2741 1766
* 1049 1819
+ 2743 1
+ 2744 2012
+ 2696 57
= 2745 2746
* 2012 1149
= 2748 2746
+ 1752 1102
= 2750 1568
+ 1758 1149
= 2752 2175
+ 1766 1992
= 2754 2179
+ 2746 2001
= 2756 1589
* 1049 2746
+ 2758 1
+ 2759 2012
= 2760 1596
* 2012 1992
= 2762 1596
s 2457
s 2764
* 2765 20
s 2766
= 10 2767
imp 2768 95
all 2769
imp 2770 95
* 0 2767
+ 2772 8
= 118 2773
imp 2774 95
all 2775
imp 2776 95
imp 2777 95
imp 2771 2778
imp 2779 95
* 1932 133
+ 2781 0
= 2782 8
imp 2783 95
all 2784
imp 2785 95
imp 2780 2786
imp 2216 2787
imp 446 2788
all 2789
all 2790
all 2791
all 2792
* 1071 1785
* 1049 1785
+ 2795 1
= 2794 2796
+ 2796 57
+ 2795 57
= 2798 2799
+ 1091 1088
= 2801 1146
+ 1155 1094
= 2803 1736
+ 1864 1785
= 2805 1744
+ 1870 2799
= 2807 1943
+ 1744 57
+ 1743 57
= 2809 2810
+ 1943 57
* 1049 2810
+ 2813 1
= 2812 2814
* 1071 1940
* 1049 1940
+ 2817 1
= 2816 2818
+ 2818 57
+ 2817 57
= 2820 2821
* 1049 2818
+ 2823 1
+ 2824 1071
* 1049 2821
+ 2826 1
= 2825 2827
* 1071 2821
= 2829 2827
+ 2827 57
+ 2826 57
= 2831 2832
* 1049 2827
+ 2834 1
+ 2835 1071
* 1049 2832
+ 2837 1
= 2836 2838
* 1071 2832
= 2840 2838
+ 2838 57
+ 2837 57
= 2842 2843
+ 1102 1736
= 2845 1562
+ 1106 1744
= 2847 1568
+ 1146 1940
= 2849 2175
+ 1736 2821
= 2851 2179
+ 2810 2832
= 2853 1589
+ 2814 2843
= 2855 1596
+ 57 1940
= 2857 1943
* 1943 1071
= 2859 2147
* 1943 1085
= 2861 2537
+ 1736 1102
= 2863 1562
+ 1744 1106
= 2865 1568
+ 1943 1146
= 2867 1579
+ 2147 1736
= 2869 1585
+ 2537 1744
= 2871 1589
* 1049 2537
+ 2873 1
+ 2874 1943
= 2875 1596
* 1943 1330
= 2877 1596
* 1943 133
s 2879
s 2880
* 2881 20
s 2882
= 10 2883
imp 2884 95
all 2885
imp 2886 95
* 0 2883
+ 2888 8
= 118 2889
imp 2890 95
all 2891
imp 2892 95
imp 2893 95
imp 2887 2894
imp 2895 95
* 1860 133
+ 2897 0
= 2898 8
imp 2899 95
all 2900
imp 2901 95
imp 2896 2902
imp 2216 2903
imp 446 2904
all 2905
all 2906
all 2907
all 2908
+ 1736 1149
= 2910 1867
+ 2810 1553
= 2912 1878
+ 2814 1562
= 2914 1889
+ 1867 57
= 2916 1962
+ 1878 57
= 2918 1970
+ 1889 57
* 1049 1970
+ 2921 1
= 2920 2922
* 1071 1910
= 2924 1918
+ 1918 57
+ 1917 57
= 2926 2927
* 1049 1918
+ 2929 1
+ 2930 1071
* 1049 2927
+ 2932 1
= 2931 2933
* 1071 2927
= 2935 2933
* 1071 2933
* 1049 2933
+ 2938 1
= 2937 2939
* 1071 2939
* 1049 2939
+ 2942 1
= 2941 2943
+ 2943 57
+ 2942 57
= 2945 2946
+ 57 1106
= 2948 1149
+ 1071 1110
= 2950 1553
+ 1085 1904
= 2952 1562
+ 1091 1910
= 2954 1568
+ 1958 2927
= 2956 1579
+ 1962 2933
= 2958 1585
+ 1970 2939
= 2960 1589
+ 2922 2946
= 2962 1596
+ 57 1884
= 2964 1889
+ 1155 1091
= 2966 1733
+ 1867 1155
= 2968 2029
+ 2029 57
= 2970 1910
+ 1878 1867
= 2972 1918
+ 1889 1878
= 2974 2933
* 1049 1889
+ 2976 1
+ 2977 1889
+ 2938 57
= 2978 2979
* 1889 1102
= 2981 2979
+ 1904 1085
= 2983 1562
+ 1910 1091
= 2985 1568
+ 2927 1155
= 2987 2175
+ 2933 1867
= 2989 2179
+ 2979 1878
= 2991 1589
* 1049 2979
+ 2993 1
+ 2994 1889
= 2995 1596
* 1889 1149
= 2997 1596
* 1889 133
s 2999
s 3000
* 3001 20
s 3002
= 10 3003
imp 3004 95
all 3005
imp 3006 95
* 0 3003
+ 3008 8
= 118 3009
imp 3010 95
all 3011
imp 3012 95
imp 3013 95
imp 3007 3014
imp 3015 95
* 1780 133
+ 3017 0
= 3018 8
imp 3019 95
all 3020
imp 3021 95
imp 3016 3022
imp 2216 3023
imp 446 3024
all 3025
all 3026
all 3027
all 3028
+ 1958 1106
= 3030 1793
+ 1962 1146
= 3032 1804
+ 1970 1736
= 3034 1810
+ 2922 2810
= 3036 1819
+ 1810 57
+ 1809 57
= 3038 3039
+ 1819 57
* 1049 3039
+ 3042 1
= 3041 3043
* 1071 1816
* 1049 1816
+ 3046 1
= 3045 3047
+ 3047 57
+ 3046 57
= 3049 3050
* 1049 3047
+ 3052 1
+ 3053 1071
* 1049 3050
+ 3055 1
= 3054 3056
* 1071 3050
= 3058 3056
+ 3056 57
+ 3055 57
= 3060 3061
+ 1071 1099
= 3063 1146
+ 1088 1793
= 3065 1559
+ 1099 1804
= 3067 1568
+ 1793 1810
= 3069 2175
+ 1804 1816
= 3071 2179
+ 3039 3050
= 3073 1589
+ 3043 3061
= 3075 1596
+ 57 1816
= 3077 1819
* 1819 1071
= 3079 2744
+ 1793 1088
= 3081 1559
+ 1804 1099
= 3083 1568
+ 1810 1793
= 3085 2175
+ 1819 1804
= 3087 1585
+ 2744 1810
= 3089 1589
* 1049 2744
+ 3091 1
+ 3092 1819
= 3093 1596
* 1819 1088
= 3095 1596
* 1819 133
s 3097
s 3098
* 3099 20
s 3100
= 10 3101
imp 3102 95
all 3103
imp 3104 95
* 0 3101
+ 3106 8
= 118 3107
imp 3108 95
all 3109
imp 3110 95
imp 3111 95
imp 3105 3112
imp 3113 95
* 1698 133
+ 3115 0
= 3116 8
imp 3117 95
all 3118
imp 3119 95
imp 3114 3120
imp 2216 3121
imp 446 3122
all 3123
all 3124
all 3125
all 3126
* 1071 2007
* 1049 2007
+ 3129 1
= 3128 3130
+ 3130 57
+ 3129 57
= 3132 3133
+ 1099 1149
= 3135 1645
+ 1793 1992
= 3137 1656
+ 1804 2001
= 3139 1667
+ 3039 2007
= 3141 1703
+ 3043 3133
= 3143 1714
+ 1703 57
= 3145 1678
+ 1714 57
= 3147 1684
* 1071 1709
* 1049 1709
+ 3150 1
= 3149 3151
+ 3151 57
+ 3150 57
= 3153 3154
+ 1085 1330
= 3156 1146
+ 1330 1650
= 3158 1559
+ 1650 1661
= 3160 1568
+ 1661 1667
= 3162 2175
+ 1672 1703
= 3164 1585
+ 1678 1709
= 3166 1589
+ 1684 3154
= 3168 1596
+ 57 1709
= 3170 1714
+ 1667 1661
= 3172 2175
+ 1703 1667
= 3174 2179
+ 1714 1703
= 3176 1589
* 1049 1714
+ 3178 1
+ 3179 1714
= 3180 1596
* 1714 1102
= 3182 1596
* 1714 133
s 3184
s 3185
* 3186 20
s 3187
= 10 3188
imp 3189 95
all 3190
imp 3191 95
* 0 3188
+ 3193 8
= 118 3194
imp 3195 95
all 3196
imp 3197 95
imp 3198 95
imp 3192 3199
imp 3200 95
* 1628 133
+ 3202 0
= 3203 8
imp 3204 95
all 3205
imp 3206 95
imp 3201 3207
imp 2216 3208
imp 446 3209
all 3210
all 3211
all 3212
all 3213
imp 1006 2210
imp 555 3215
imp 2197 3216
all 3217
all 3218
all 3219
* 1596 133
s 3221
* 3222 8
s 3223
= 751 3224
imp 3225 95
all 3226
imp 3227 95
* 0 3224
+ 3229 118
= 20 3230
imp 3231 95
all 3232
imp 3233 95
imp 3234 95
imp 3228 3235
imp 3236 95
imp 3237 95
imp 3220 3238
imp 3239 95
imp 3240 95
imp 237 3241
imp 3242 95
imp 3243 95
all 3244
imp 3245 95
imp 3246 95
all 3247
imp 3248 95
* 1596 20
s 3250
+ 3251 0
= 3252 8
imp 3253 95
all 3254
imp 3255 95
imp 3256 95
imp 3249 3257
imp 3258 95
imp 3259 95
all 3260
imp 3261 95
imp 331 3262
all 3263
= 8 1600
imp 3265 95
all 3266
imp 3267 95
imp 3268 1541
imp 3269 95
imp 3270 95
imp 192 3271
imp 3272 95
imp 3273 95
all 3274
imp 3275 95
all 3276
imp 802 95
imp 3277 3278
imp 3279 95
imp 3280 95
imp 1550 3281
imp 3282 95
hyp
mp 1045 3284 3284
mp 1550 3284 3284
mp 3277 3284 3284
mp 802 3287 3284
intro 3288
mp 3280 3286 3289
intro 3290
mp 3283 3285 3291
intro 3292
intro 3293
* 1596 1602
= 10 3295
imp 3296 95
all 3297
imp 3298 95
= 3295 1600
imp 3300 95
all 3301
imp 3302 95
* 1049 605
+ 3304 57
* 1596 3305
= 751 3306
imp 3307 95
all 3308
imp 3309 95
= 340 3306
imp 3311 95
all 3312
imp 3313 95
imp 3314 95
imp 579 3315
imp 3316 95
imp 3317 1014
imp 3317 95
imp 3319 1017
imp 3320 95
imp 3318 3321
imp 3322 95
imp 1006 3323
imp 555 3324
imp 3310 3325
all 3326
all 3327
all 3328
* 1049 133
+ 3330 57
* 1596 3331
s 3332
* 3333 8
s 3334
= 751 3335
imp 3336 95
all 3337
imp 3338 95
* 0 3335
+ 3340 118
= 20 3341
imp 3342 95
all 3343
imp 3344 95
imp 3345 95
imp 3339 3346
imp 3347 95
imp 3348 95
imp 3329 3349
imp 3350 95
imp 3351 95
imp 237 3352
imp 3353 95
imp 3354 95
all 3355
imp 3356 95
imp 3357 95
all 3358
imp 3359 95
+ 1052 57
* 1596 3361
s 3362
+ 3363 0
= 3364 8
imp 3365 95
all 3366
imp 3367 95
imp 3368 95
imp 3360 3369
imp 3370 95
imp 3371 95
all 3372
imp 3373 95
imp 3374 95
imp 3303 3375
imp 3376 95
imp 3377 95
imp 3299 3378
imp 3379 95
* 1596 1600
spec 3274 3381 3284
+ 1602 0
= 3383 3295
imp 3384 95
all 3385
imp 3386 95
= 10 1602
imp 3388 95
all 3389
imp 3390 95
= 175 3361
imp 3392 95
all 3393
imp 3394 95
+ 3361 0
= 3396 8
imp 3397 95
all 3398
imp 3399 95
imp 3400 192
imp 3395 3401
= 751 20
imp 3403 95
all 3404
imp 3405 95
= 751 8
imp 3407 95
all 3408
imp 3409 95
imp 114 3410
imp 3406 3411
all 3412
spec 131 199 3284
spec 3413 1600 3414
spec 3402 3381 3415
+ 199 0
= 3417 1600
spec 3389 0 3284
+ 9 8
= 3420 0
+ 57 1530
= 0 1602
= 1602 0
+ 1530 57
+ 8 8
+ 3426 57
= 3427 0
+ 0 222
+ 8 222
+ 57 11
= 3430 3431
spec 37 0 3284
spec 36 57 3433
spec 3432 0 3434
+ 0 1046
+ 8 57
+ 8 3437
= 3438 11
spec 18 0 3284
spec 17 57 3440
refl 3436
law 3442
subst 3439 1046 222 3441 3443
+ 3426 0
+ 8 11
= 3445 3446
spec 26 0 3284
spec 25 0 3448
spec 3447 57 3449
subst 3428 3436 3429 3444 3450
subst 3428 3429 3422 3435 3451
= 1602 1046
= 1074 0
* 1069 0
* 1069 8
= 3456 0
+ 61 61
+ 223 223
= 3459 0
+ 0 61
+ 8 223
= 3462 11
spec 62 0 3284
refl 3461
law 3465
subst 3463 61 0 3464 3466
+ 0 223
= 3459 3468
refl 3458
law 3470
subst 3469 61 0 3464 3471
subst 3460 3461 1530 3467 3472
= 3455 3458
+ 57 8
* 3475 0
+ 61 65
= 3476 3477
all 3478
spec 86 57 3284
spec 3479 57 3480
spec 3474 0 3481
subst 3457 3458 1530 3473 3482
= 1074 70
= 0 1069
= 1069 0
+ 57 1
s 3487
= 3488 199
add0 57
law 3490
refl 3488
law 3492
subst 3489 3487 57 3491 3493
addS 57 1
law 3495
subst 3486 3488 1049 3494 3496
refl 1069
law 3498
subst 3485 1069 1049 3497 3499
refl 1063
law 3501
subst 3484 1049 1069 3500 3502
subst 3454 3455 1530 3483 3503
refl 1600
law 3505
subst 3453 1063 1530 3504 3506
subst 3424 3425 3422 3452 3507
subst 3423 1600 3422 3508 3506
+ 222 0
+ 3475 0
= 3511 3431
all 3512
spec 26 57 3284
spec 3513 0 3514
spec 3512 0 3515
= 3420 16
= 9 0
= 0 3437
= 3437 0
s 2
+ 8 1
s 3522
= 3523 199
add0 0
law 3525
refl 3521
law 3527
subst 3524 2 0 3526 3528
addS 0 1
law 3530
subst 3520 3521 199 3529 3531
refl 1046
law 3533
subst 3519 1046 199 3532 3534
subst 3518 1046 222 3441 3535
refl 3417
law 3537
subst 3517 199 222 3536 3538
subst 3421 3510 3422 3516 3539
subst 3421 3422 1600 3509 3540
mp 3418 3419 3541
intro 3542
mp 3391 3416 3543
* 1602 57
+ 3545 0
= 3546 3295
imp 3547 95
all 3548
imp 3549 95
= 3383 3545
imp 3551 95
all 3552
imp 3553 95
* 3361 57
= 3396 3555
imp 3556 95
all 3557
imp 3558 95
+ 3555 0
= 3560 8
imp 3561 95
all 3562
imp 3563 95
imp 3564 3400
imp 3559 3565
+ 1050 57
+ 3567 0
= 3568 20
imp 3569 95
all 3570
imp 3571 95
= 3568 8
imp 3573 95
all 3574
imp 3575 95
imp 114 3576
imp 3572 3577
all 3578
* 1600 57
spec 131 1600 3284
spec 3579 3580 3581
spec 3566 3381 3582
= 1600 3580
imp 3424 3400
spec 116 1600 3284
spec 3585 3580 3586
= 0 3545
spec 59 1600 3284
refl 3580
law 3590
subst 3588 3580 1600 3589 3591
mp 3584 3587 3592
mp 3554 3583 3593
* 1602 1596
+ 3595 0
= 3596 3295
imp 3597 95
all 3598
imp 3599 95
= 3546 3595
imp 3601 95
all 3602
imp 3603 95
* 3361 1596
= 3560 3605
imp 3606 95
all 3607
imp 3608 95
+ 3605 0
= 3610 8
imp 3611 95
all 3612
imp 3613 95
imp 3614 3564
imp 3609 3615
* 3567 57
+ 3617 0
= 3618 20
imp 3619 95
all 3620
imp 3621 95
= 3618 8
imp 3623 95
all 3624
imp 3625 95
imp 114 3626
imp 3622 3627
all 3628
* 1600 1596
spec 131 3580 3284
spec 3629 3630 3631
spec 3616 3381 3632
= 222 1596
imp 3634 95
all 3635
imp 3636 95
= 3383 1602
imp 3638 95
all 3639
imp 3640 95
= 3396 3361
imp 3642 95
all 3643
imp 3644 95
* 3361 8
= 3560 3646
imp 3647 95
all 3648
imp 3649 95
imp 331 3650
imp 3645 3651
= 3568 3567
imp 3653 95
all 3654
imp 3655 95
* 3567 20
+ 3657 0
* 3567 8
= 3658 3659
imp 3660 95
all 3661
imp 3662 95
imp 114 3663
imp 3656 3664
all 3665
+ 3331 0
= 3667 118
imp 3668 95
all 3669
imp 3670 95
* 3331 20
+ 3672 0
= 3673 154
imp 3674 95
all 3675
imp 3676 95
imp 114 3677
imp 3671 3678
all 3679
all 3680
spec 163 1600 3284
spec 3681 1600 3682
spec 3666 57 3683
spec 3652 1596 3684
spec 98 1600 3284
mp 3641 3685 3686
spec 3635 1593 3284
= 1595 0
= 0 1596
= 1596 0
+ 1593 0
= 1598 3692
refl 57
law 3694
refl 1598
law 3696
subst 3693 57 57 3695 3697
= 1596 1046
= 1592 0
* 1071 0
= 1591 3701
= 1589 0
+ 1589 1
spec 3 1589 3284
+ 1589 0
= 3704 3706
refl 1
law 3708
refl 3704
law 3710
subst 3707 1 1 3709 3711
= 1589 2
= 1588 0
= 1587 3701
= 1585 0
+ 1585 1
spec 3 1585 3284
+ 1585 0
= 3717 3719
refl 3717
law 3721
subst 3720 1 1 3709 3722
= 1585 2
= 1584 0
= 1583 3701
= 1579 0
+ 1579 1
spec 3 1579 3284
+ 1579 0
= 3728 3730
refl 3728
law 3732
subst 3731 1 1 3709 3733
= 1579 2
= 1578 0
= 1581 3701
= 1573 0
+ 1568 0
= 1572 3739
refl 1572
law 3741
subst 3740 57 57 3695 3742
= 1573 1046
= 1567 0
= 1570 3701
= 1562 0
+ 1559 0
= 1561 3748
refl 1561
law 3750
subst 3749 57 57 3695 3751
= 1562 1046
= 1558 0
= 1557 3701
= 1553 0
+ 1553 1
spec 3 1553 3284
+ 1553 0
= 3757 3759
refl 3757
law 3761
subst 3760 1 1 3709 3762
= 1553 2
= 1552 0
= 1555 3701
= 1149 0
+ 1106 0
= 1148 3768
refl 1148
law 3770
subst 3769 57 57 3695 3771
= 1149 1046
= 1105 0
= 1114 3701
= 1102 0
+ 1071 0
= 1101 3777
refl 1101
law 3779
subst 3778 57 57 3695 3780
= 1102 1046
= 1070 0
* 1071 57
spec 59 1071 3284
= 3784 3701
refl 3784
law 3787
subst 3786 57 57 3695 3788
= 1070 58
refl 1070
law 3791
subst 3790 1049 1071 3284 3792
subst 3783 3784 3784 3789 3793
subst 3783 3784 1071 3785 3794
refl 1102
law 3796
subst 3782 1070 1071 3795 3797
subst 3776 1101 1101 3781 3798
subst 3776 1101 1102 3284 3799
refl 1114
law 3801
subst 3775 1102 1102 3800 3802
* 0 1102
= 1105 3804
refl 1105
law 3806
subst 3805 1049 1071 3284 3807
subst 3774 1114 1114 3803 3808
subst 3774 1114 1106 3284 3809
refl 1149
law 3811
subst 3773 1105 1106 3810 3812
subst 3767 1148 1148 3772 3813
subst 3767 1148 1149 3284 3814
refl 1555
law 3816
subst 3766 1149 1149 3815 3817
* 0 1149
= 1552 3819
refl 1552
law 3821
subst 3820 1049 1071 3284 3822
subst 3765 1555 1555 3818 3823
subst 3765 1555 1553 3284 3824
refl 1553
law 3826
subst 3764 1552 1553 3825 3827
subst 3756 3757 3757 3763 3828
subst 3756 3757 1553 3758 3829
refl 1557
law 3831
subst 3755 1553 1553 3830 3832
* 0 1553
= 1558 3834
refl 1558
law 3836
subst 3835 1049 1071 3284 3837
subst 3754 1557 1557 3833 3838
subst 3754 1557 1559 3284 3839
refl 1562
law 3841
subst 3753 1558 1559 3840 3842
subst 3747 1561 1561 3752 3843
subst 3747 1561 1562 3284 3844
refl 1570
law 3846
subst 3746 1562 1562 3845 3847
* 0 1562
= 1567 3849
refl 1567
law 3851
subst 3850 1049 1071 3284 3852
subst 3745 1570 1570 3848 3853
subst 3745 1570 1568 3284 3854
refl 1573
law 3856
subst 3744 1567 1568 3855 3857
subst 3738 1572 1572 3743 3858
subst 3738 1572 1573 3284 3859
refl 1581
law 3861
subst 3737 1573 1573 3860 3862
* 0 1573
= 1578 3864
refl 1578
law 3866
subst 3865 1049 1071 3284 3867
subst 3736 1581 1581 3863 3868
subst 3736 1581 1579 3284 3869
refl 1579
law 3871
subst 3735 1578 1579 3870 3872
subst 3727 3728 3728 3734 3873
subst 3727 3728 1579 3729 3874
refl 1583
law 3876
subst 3726 1579 1579 3875 3877
* 0 1579
= 1584 3879
refl 1584
law 3881
subst 3880 1049 1071 3284 3882
subst 3725 1583 1583 3878 3883
subst 3725 1583 1585 3284 3884
refl 1585
law 3886
subst 3724 1584 1585 3885 3887
subst 3716 3717 3717 3723 3888
subst 3716 3717 1585 3718 3889
refl 1587
law 3891
subst 3715 1585 1585 3890 3892
* 0 1585
= 1588 3894
refl 1588
law 3896
subst 3895 1049 1071 3284 3897
subst 3714 1587 1587 3893 3898
subst 3714 1587 1589 3284 3899
refl 1589
law 3901
subst 3713 1588 1589 3900 3902
subst 3703 3704 3704 3712 3903
subst 3703 3704 1589 3705 3904
refl 1591
law 3906
subst 3702 1589 1589 3905 3907
* 0 1589
= 1592 3909
refl 1592
law 3911
subst 3910 1049 1071 3284 3912
subst 3700 1591 1591 3908 3913
subst 3700 1591 1593 3284 3914
refl 1596
law 3916
subst 3699 1592 1593 3915 3917
subst 3691 1598 1598 3698 3918
subst 3691 1598 1596 3284 3919
subst 3690 1596 1596 3920 3917
= 1595 222
= 1593 0
+ 1593 1
spec 3 1593 3284
= 3924 3692
refl 3924
law 3927
subst 3926 1 1 3709 3928
= 1593 2
refl 1593
law 3931
subst 3930 1592 1593 3915 3932
subst 3923 3924 3924 3929 3933
subst 3923 3924 1593 3925 3934
refl 1595
law 3936
subst 3922 1593 1593 3935 3937
+ 0 1593
= 1595 3939
subst 3940 57 57 3695 3937
subst 3689 1595 1595 3938 3941
subst 3689 1595 1596 3284 3942
subst 3689 1596 1596 3921 3943
mp 1597 3688 3944
intro 3945
mp 3637 3687 3946
mp 3604 3633 3947
= 3630 3381
= 3595 0
imp 3950 3614
spec 116 3630 3284
spec 3951 3381 3952
* 1602 0
* 0 1602
= 3954 3955
spec 72 1600 3284
spec 3956 1596 3957
mp 3949 3953 3958
mp 3600 3948 3959
mp 3550 3594 3960
mp 3387 3544 3961
mp 3299 3284 3962
* 1596 0
+ 3964 1589
* 1049 3965
+ 3966 57
= 3381 3967
spec 3301 3965 3284
= 1596 1596
= 1596 1600
* 1596 8
+ 3972 0
* 1049 3973
+ 3974 57
= 3295 3975
imp 3971 3976
all 3977
spec 1610 1596 3284
spec 3978 0 3979
spec 3977 1589 3980
subst 3691 1596 1596 3921 3920
mp 3970 3981 3982
mp 3968 3969 3983
intro 3984
mp 3303 3284 3985
= 222 1602
imp 3987 95
all 3988
imp 3989 95
spec 3263 1600 3284
= 222 174
imp 3992 95
all 3993
imp 3994 95
imp 192 331
imp 3995 3996
imp 114 331
imp 260 3998
all 3999
spec 131 57 3284
spec 4000 199 4001
spec 3997 1600 4002
imp 103 326
spec 181 1 3284
spec 4004 0 4005
spec 103 0 3284
mp 103 4006 4007
mp 326 4003 4008
mp 3391 4009 3543
mp 3990 3991 4010
mp 3374 3986 4011
intro 4012
mp 3377 3963 4013
intro 4014
mp 3380 3382 4015
intro 4016
gen 4017
mp 3277 3294 4018
intro 4019
imp 3249 95
all 4021
spec 1044 3964 3284
* 1596 776
= 751 4024
imp 4025 95
all 4026
imp 4027 95
= 340 4024
imp 4029 95
all 4030
imp 4031 95
imp 4032 95
imp 579 4033
imp 4034 95
imp 4035 1014
imp 4035 95
imp 4037 1017
imp 4038 95
imp 4036 4039
imp 4040 95
imp 1006 4041
imp 555 4042
imp 4028 4043
all 4044
all 4045
all 4046
* 1596 261
s 4048
* 4049 8
s 4050
= 751 4051
imp 4052 95
all 4053
imp 4054 95
* 0 4051
+ 4056 118
= 20 4057
imp 4058 95
all 4059
imp 4060 95
imp 4061 95
imp 4055 4062
imp 4063 95
imp 4064 95
imp 4047 4065
imp 4066 95
imp 4067 95
imp 237 4068
imp 4069 95
imp 4070 95
all 4071
imp 4072 95
imp 4073 95
all 4074
imp 4075 95
* 1596 118
s 4077
+ 4078 0
= 4079 8
imp 4080 95
all 4081
imp 4082 95
imp 4083 95
imp 4076 4084
imp 4085 95
imp 4086 95
all 4087
imp 4088 95
* 1596 809
= 751 4090
imp 4091 95
all 4092
imp 4093 95
= 340 4090
imp 4095 95
all 4096
imp 4097 95
imp 4098 95
imp 579 4099
imp 4100 95
imp 4101 1014
imp 4101 95
imp 4103 1017
imp 4104 95
imp 4102 4105
imp 4106 95
imp 1006 4107
imp 555 4108
imp 4094 4109
all 4110
all 4111
all 4112
* 1596 598
s 4114
* 4115 8
s 4116
= 751 4117
imp 4118 95
all 4119
imp 4120 95
* 0 4117
+ 4122 118
= 20 4123
imp 4124 95
all 4125
imp 4126 95
imp 4127 95
imp 4121 4128
imp 4129 95
imp 4130 95
imp 4113 4131
imp 4132 95
imp 4133 95
imp 237 4134
imp 4135 95
imp 4136 95
all 4137
imp 4138 95
imp 4139 95
all 4140
imp 4141 95
+ 3222 0
= 4143 8
imp 4144 95
all 4145
imp 4146 95
imp 4147 95
imp 4142 4148
imp 4149 95
imp 4150 95
all 4151
imp 4152 95
v n10
* 1596 4154
= 751 4155
imp 4156 95
all 4157
imp 4158 95
= 340 4155
imp 4160 95
all 4161
imp 4162 95
imp 4163 95
imp 579 4164
imp 4165 95
imp 4166 1014
imp 4166 95
imp 4168 1017
imp 4169 95
imp 4167 4170
imp 4171 95
imp 1006 4172
imp 555 4173
imp 4159 4174
all 4175
all 4176
all 4177
s 2193
* 4179 8
s 4180
= 751 4181
imp 4182 95
all 4183
imp 4184 95
* 0 4181
+ 4186 118
= 20 4187
imp 4188 95
all 4189
imp 4190 95
imp 4191 95
imp 4185 4192
imp 4193 95
imp 4194 95
imp 4178 4195
imp 4196 95
imp 4197 95
imp 237 4198
imp 4199 95
imp 4200 95
all 4201
imp 4202 95
imp 4203 95
all 4204
imp 4205 95
+ 4049 0
= 4207 8
imp 4208 95
all 4209
imp 4210 95
imp 4211 95
imp 4206 4212
imp 4213 95
imp 4214 95
all 4215
imp 4216 95
* 1714 261
s 4218
s 4219
* 4220 20
s 4221
= 10 4222
imp 4223 95
all 4224
imp 4225 95
* 0 4222
+ 4227 8
= 118 4228
imp 4229 95
all 4230
imp 4231 95
imp 4232 95
imp 4226 4233
imp 4234 95
imp 4235 95
all 4236
* 1714 118
s 4238
= 261 249
imp 4240 95
all 4241
imp 4242 95
imp 4243 95
imp 247 4244
imp 4245 95
imp 4246 95
all 4247
imp 4248 95
all 4249
spec 422 8 3284
spec 4250 0 4251
spec 420 4239 4252
v n11
* 1596 4254
= 751 4255
imp 4256 95
all 4257
imp 4258 95
= 340 4255
imp 4260 95
all 4261
imp 4262 95
imp 4263 95
imp 579 4264
imp 4265 95
imp 4266 1014
imp 4266 95
imp 4268 1017
imp 4269 95
imp 4267 4270
imp 4271 95
imp 1006 4272
imp 555 4273
imp 4259 4274
all 4275
all 4276
all 4277
s 4024
* 4279 8
s 4280
= 751 4281
imp 4282 95
all 4283
imp 4284 95
* 0 4281
+ 4286 118
= 20 4287
imp 4288 95
all 4289
imp 4290 95
imp 4291 95
imp 4285 4292
imp 4293 95
imp 4294 95
imp 4278 4295
imp 4296 95
imp 4297 95
imp 237 4298
imp 4299 95
imp 4300 95
all 4301
imp 4302 95
imp 4303 95
all 4304
imp 4305 95
+ 4115 0
= 4307 8
imp 4308 95
all 4309
imp 4310 95
imp 4311 95
imp 4306 4312
imp 4313 95
imp 4314 95
all 4315
imp 4316 95
+ 881 0
= 4318 4181
imp 4319 95
all 4320
imp 4321 95
+ 4186 598
= 20 4323
imp 4324 95
all 4325
imp 4326 95
imp 4327 95
imp 4322 4328
imp 4329 95
imp 4330 95
imp 4178 4331
imp 4332 95
imp 4333 95
imp 237 4334
imp 4335 95
imp 4336 95
all 4337
imp 4338 95
imp 4339 95
all 4340
imp 4341 95
= 4207 133
imp 4343 95
all 4344
imp 4345 95
imp 4346 95
imp 4342 4347
imp 4348 95
spec 4315 118 3284
mp 4342 3284 3284
* 1628 261
+ 4352 0
= 4353 133
imp 4354 95
all 4355
imp 4356 95
= 4207 4352
imp 4358 95
all 4359
imp 4360 95
* 1628 598
= 4307 4362
imp 4363 95
all 4364
imp 4365 95
+ 4362 0
= 4367 8
imp 4368 95
all 4369
imp 4370 95
imp 4371 4311
imp 4366 4372
+ 4179 0
= 4374 20
imp 4375 95
all 4376
imp 4377 95
= 4374 8
imp 4379 95
all 4380
imp 4381 95
imp 114 4382
imp 4378 4383
all 4384
spec 131 3222 3284
spec 4385 3202 4386
spec 4373 118 4387
+ 261 0
= 4389 261
imp 4390 95
all 4391
imp 4392 95
= 222 261
imp 4394 95
all 4395
imp 4396 95
s 1596
+ 4398 0
= 4399 1628
imp 4400 95
all 4401
imp 4402 95
= 222 598
imp 4404 95
all 4405
imp 4406 95
+ 598 0
= 4408 8
imp 4409 95
all 4410
imp 4411 95
* 1628 8
= 4307 4413
imp 4414 95
all 4415
imp 4416 95
imp 4412 4417
imp 4407 4418
imp 4403 4419
= 3252 4413
imp 4421 95
all 4422
imp 4423 95
imp 114 4424
imp 260 4425
imp 4403 4426
all 4427
= 4399 118
imp 4429 95
all 4430
imp 4431 95
= 3252 154
imp 4433 95
all 4434
imp 4435 95
imp 114 4436
imp 260 4437
imp 4432 4438
all 4439
all 4440
spec 1143 1596 3284
spec 4441 1628 4442
spec 4428 133 4443
spec 4420 133 4444
+ 4398 1085
= 4446 1628
spec 4401 1085 3284
= 4446 0
= 0 1628
= 1628 0
+ 1628 1
spec 3 1628 3284
+ 1628 0
= 4452 4454
refl 4452
law 4456
subst 4455 1 1 3709 4457
= 1628 2
= 1627 0
= 1641 3701
= 1624 0
+ 1631 0
= 1635 4463
refl 1635
law 4465
subst 4464 57 57 3695 4466
= 1624 1046
= 1623 0
= 1633 3701
= 1620 0
= 1619 3719
refl 1619
law 4473
subst 4472 57 57 3695 4474
= 1620 1046
refl 1620
law 4477
subst 4476 1584 1585 3885 4478
subst 4471 1619 1619 4475 4479
subst 4471 1619 1620 3284 4480
refl 1633
law 4482
subst 4470 1620 1620 4481 4483
* 0 1620
= 1623 4485
refl 1623
law 4487
subst 4486 1049 1071 3284 4488
subst 4469 1633 1633 4484 4489
subst 4469 1633 1631 3284 4490
refl 1624
law 4492
subst 4468 1623 1631 4491 4493
subst 4462 1635 1635 4467 4494
subst 4462 1635 1624 3284 4495
refl 1641
law 4497
subst 4461 1624 1624 4496 4498
* 0 1624
= 1627 4500
refl 1627
law 4502
subst 4501 1049 1071 3284 4503
subst 4460 1641 1641 4499 4504
subst 4460 1641 1628 3284 4505
refl 1628
law 4507
subst 4459 1627 1628 4506 4508
subst 4451 4452 4452 4458 4509
subst 4451 4452 1628 4453 4510
subst 4450 1628 1628 4511 4508
+ 1617 0
= 1626 4513
= 1085 0
+ 1085 1
spec 3 1085 3284
+ 1085 0
= 4516 4518
refl 4516
law 4520
subst 4519 1 1 3709 4521
= 1085 2
= 1084 0
= 1083 3701
= 1071 0
+ 1071 1
spec 3 1071 3284
= 4527 3777
refl 4527
law 4530
subst 4529 1 1 3709 4531
= 1071 2
refl 1071
law 4534
subst 4533 1070 1071 3795 4535
subst 4526 4527 4527 4532 4536
subst 4526 4527 1071 4528 4537
refl 1083
law 4539
subst 4525 1071 1071 4538 4540
* 0 1071
= 1084 4542
refl 1084
law 4544
subst 4543 1049 1071 3284 4545
subst 4524 1083 1083 4541 4546
subst 4524 1083 1085 3284 4547
refl 1085
law 4549
subst 4523 1084 1085 4548 4550
subst 4515 4516 4516 4522 4551
subst 4515 4516 1085 4517 4552
refl 1626
law 4554
subst 4514 1085 1085 4553 4555
+ 0 1085
= 4446 4557
= 4398 0
spec 1047 1596 3284
subst 4559 1615 1617 3284 4560
= 4398 199
refl 4398
law 4563
subst 4562 1596 1596 3920 4564
subst 4559 4398 1617 4561 4565
refl 4446
law 4567
subst 4558 4398 1617 4566 4568
subst 4449 1626 1626 4556 4569
subst 4449 1626 1628 3284 4570
subst 4449 1628 1628 4512 4571
mp 4447 4448 4572
intro 4573
mp 4403 4445 4574
mp 4397 4575 3284
spec 98 133 3284
mp 4393 4576 4577
mp 4361 4388 4578
= 4353 8
imp 4580 95
all 4581
imp 4582 95
= 4367 20
imp 4584 95
all 4585
imp 4586 95
imp 114 4371
imp 4587 4588
* 1628 605
+ 4590 0
= 4591 20
imp 4592 95
all 4593
imp 4594 95
= 4591 8
imp 4596 95
all 4597
imp 4598 95
imp 114 4599
imp 4595 4600
all 4601
spec 131 3202 3284
spec 4602 0 4603
spec 4589 118 4604
imp 1215 4041
imp 1200 4606
imp 4028 4607
all 4608
all 4609
all 4610
* 385 598
s 4612
= 175 4613
imp 4614 95
all 4615
imp 4616 95
* 0 4613
+ 4618 20
= 605 4619
imp 4620 95
all 4621
imp 4622 95
imp 4623 95
imp 4617 4624
imp 4625 95
* 991 598
s 4627
= 10 4628
imp 4629 95
all 4630
imp 4631 95
* 0 4628
+ 4633 8
= 605 4634
imp 4635 95
all 4636
imp 4637 95
imp 4638 95
imp 4632 4639
imp 4640 95
imp 4641 4107
imp 4626 4642
imp 4094 4643
all 4644
all 4645
all 4646
* 1714 598
s 4648
s 4649
* 4650 118
s 4651
= 10 4652
imp 4653 95
all 4654
imp 4655 95
* 0 4652
+ 4657 8
= 133 4658
imp 4659 95
all 4660
imp 4661 95
imp 4662 95
imp 4656 4663
imp 4664 95
imp 4665 4371
imp 4647 4666
imp 4407 4667
= 222 605
imp 4669 95
all 4670
imp 4671 95
= 776 1193
imp 4673 95
all 4674
imp 4675 95
imp 4676 95
imp 1191 4677
imp 4678 95
= 776 1208
imp 4680 95
all 4681
imp 4682 95
imp 4683 95
imp 1206 4684
imp 4685 95
imp 4686 4172
imp 4679 4687
imp 4159 4688
all 4689
all 4690
all 4691
* 1714 605
s 4693
s 4694
* 4695 20
s 4696
= 10 4697
imp 4698 95
all 4699
imp 4700 95
* 0 4697
+ 4702 8
= 261 4703
imp 4704 95
all 4705
imp 4706 95
imp 4707 95
imp 4701 4708
imp 4709 95
imp 4710 4599
imp 4692 4711
imp 4672 4712
all 4713
= 222 776
imp 4715 95
all 4716
imp 4717 95
imp 1215 4272
imp 1200 4719
imp 4259 4720
all 4721
all 4722
all 4723
* 1714 776
s 4725
s 4726
* 4727 20
s 4728
= 10 4729
imp 4730 95
all 4731
imp 4732 95
* 0 4729
+ 4734 8
= 118 4735
imp 4736 95
all 4737
imp 4738 95
imp 4739 95
imp 4733 4740
imp 4741 95
* 1628 776
+ 4743 0
= 4744 8
imp 4745 95
all 4746
imp 4747 95
imp 4742 4748
imp 4724 4749
imp 4718 4750
all 4751
all 4752
spec 3213 133 3284
spec 4753 20 4754
spec 4714 8 4755
spec 4668 0 4756
mp 4397 4757 3284
mp 4611 4758 3284
mp 4235 4759 3284
mp 4583 4605 4760
* 4049 20
s 4762
= 648 4763
imp 4764 95
all 4765
imp 4766 95
* 0 4763
+ 4768 133
= 118 4769
imp 4770 95
all 4771
imp 4772 95
imp 4773 95
imp 4767 4774
imp 4775 95
+ 4048 0
= 4777 4048
imp 4778 95
all 4779
imp 4780 95
+ 4219 0
= 4782 4048
imp 4783 95
all 4784
imp 4785 95
+ 4649 0
= 4787 4114
imp 4788 95
all 4789
imp 4790 95
+ 4114 0
= 4792 4114
imp 4793 95
all 4794
imp 4795 95
= 175 4652
imp 4797 95
all 4798
imp 4799 95
+ 4657 20
= 133 4801
imp 4802 95
all 4803
imp 4804 95
imp 4805 95
imp 4800 4806
imp 4807 95
* 4115 118
s 4809
= 10 4810
imp 4811 95
all 4812
imp 4813 95
* 0 4810
+ 4815 8
= 133 4816
imp 4817 95
all 4818
imp 4819 95
imp 4820 95
imp 4814 4821
imp 4822 95
imp 4823 114
imp 4808 4824
imp 4796 4825
imp 4791 4826
+ 4694 0
= 4828 2193
imp 4829 95
all 4830
imp 4831 95
+ 2193 0
= 4833 2193
imp 4834 95
all 4835
imp 4836 95
* 4695 133
s 4838
= 175 4839
imp 4840 95
all 4841
imp 4842 95
* 0 4839
+ 4844 20
= 261 4845
imp 4846 95
all 4847
imp 4848 95
imp 4849 95
imp 4843 4850
imp 4851 95
* 4179 133
s 4853
= 10 4854
imp 4855 95
all 4856
imp 4857 95
* 0 4854
+ 4859 8
= 261 4860
imp 4861 95
all 4862
imp 4863 95
imp 4864 95
imp 4858 4865
imp 4866 95
imp 4867 114
imp 4852 4868
imp 4837 4869
imp 4832 4870
all 4871
= 119 4024
imp 4873 95
all 4874
imp 4875 95
+ 4024 0
= 4877 4024
imp 4878 95
all 4879
imp 4880 95
* 4279 261
s 4882
= 10 4883
imp 4884 95
all 4885
imp 4886 95
* 0 4883
+ 4888 8
= 598 4889
imp 4890 95
all 4891
imp 4892 95
imp 4893 95
imp 4887 4894
imp 4895 95
imp 4896 114
imp 1200 4897
imp 4881 4898
imp 4876 4899
all 4900
all 4901
= 134 4090
imp 4903 95
all 4904
imp 4905 95
* 647 598
s 4907
= 10 4908
imp 4909 95
all 4910
imp 4911 95
* 0 4908
+ 4913 8
= 605 4914
imp 4915 95
all 4916
imp 4917 95
imp 4918 95
imp 4912 4919
imp 4920 95
imp 4921 114
imp 4626 4922
imp 4906 4923
imp 1297 4924
all 4925
all 4926
all 4927
= 605 548
imp 4929 95
all 4930
imp 4931 95
imp 4932 95
imp 546 4933
imp 4934 95
= 605 999
imp 4936 95
all 4937
imp 4938 95
imp 4939 95
imp 997 4940
imp 4941 95
imp 4942 4107
imp 4935 4943
imp 4094 4944
all 4945
all 4946
all 4947
= 134 4155
imp 4949 95
all 4950
imp 4951 95
= 776 1309
imp 4953 95
all 4954
imp 4955 95
imp 4956 95
imp 1307 4957
imp 4958 95
imp 4959 114
imp 4679 4960
imp 4952 4961
imp 1297 4962
all 4963
all 4964
all 4965
all 4966
imp 4948 4967
= 134 4255
imp 4969 95
all 4970
imp 4971 95
imp 4972 1318
imp 1297 4973
all 4974
all 4975
all 4976
all 4977
imp 4178 4978
all 4979
spec 1327 3221 3284
spec 4980 20 4981
spec 4968 8 4982
mp 4611 4983 3284
spec 4928 3221 4984
spec 4902 3185 4985
spec 4872 0 4986
spec 4827 118 4987
s 1714
+ 4989 0
= 4990 1596
imp 4991 95
all 4992
imp 4993 95
= 4787 3972
imp 4995 95
all 4996
imp 4997 95
imp 4412 4998
imp 4407 4999
imp 4994 5000
* 1714 20
s 5002
+ 5003 0
= 5004 3972
imp 5005 95
all 5006
imp 5007 95
imp 114 5008
imp 260 5009
imp 4994 5010
all 5011
= 4990 118
imp 5013 95
all 5014
imp 5015 95
= 5004 154
imp 5017 95
all 5018
imp 5019 95
imp 114 5020
imp 260 5021
imp 5016 5022
all 5023
all 5024
spec 1143 1714 3284
spec 5025 1596 5026
spec 5012 133 5027
spec 5001 133 5028
+ 4989 3154
= 5030 1596
spec 4992 3154 3284
= 5030 0
+ 1684 0
= 3168 5034
= 3154 0
+ 3151 0
= 3153 5037
refl 3153
law 5039
subst 5038 57 57 3695 5040
= 3154 1046
= 3150 0
= 3149 3701
= 1709 0
+ 1709 1
spec 3 1709 3284
+ 1709 0
= 5046 5048
refl 5046
law 5050
subst 5049 1 1 3709 5051
= 1709 2
= 1708 0
= 1711 3701
= 1703 0
+ 1675 0
= 1702 5057
refl 1702
law 5059
subst 5058 57 57 3695 5060
= 1703 1046
= 1674 0
= 1700 3701
= 1667 0
+ 1667 1
spec 3 1667 3284
+ 1667 0
= 5066 5068
refl 5066
law 5070
subst 5069 1 1 3709 5071
= 1667 2
= 1666 0
= 1669 3701
= 1661 0
+ 1656 0
= 1660 5077
refl 1660
law 5079
subst 5078 57 57 3695 5080
= 1661 1046
= 1655 0
= 1658 3701
= 1650 0
+ 1645 0
= 1649 5086
refl 1649
law 5088
subst 5087 57 57 3695 5089
= 1650 1046
= 1644 0
= 1647 3701
= 1330 0
+ 1091 0
= 1329 5095
refl 1329
law 5097
subst 5096 57 57 3695 5098
= 1330 1046
= 1090 0
= 1157 3701
refl 1157
law 5103
subst 5102 1085 1085 4553 5104
* 0 1085
= 1090 5106
refl 1090
law 5108
subst 5107 1049 1071 3284 5109
subst 5101 1157 1157 5105 5110
subst 5101 1157 1091 3284 5111
refl 1330
law 5113
subst 5100 1090 1091 5112 5114
subst 5094 1329 1329 5099 5115
subst 5094 1329 1330 3284 5116
refl 1647
law 5118
subst 5093 1330 1330 5117 5119
* 0 1330
= 1644 5121
refl 1644
law 5123
subst 5122 1049 1071 3284 5124
subst 5092 1647 1647 5120 5125
subst 5092 1647 1645 3284 5126
refl 1650
law 5128
subst 5091 1644 1645 5127 5129
subst 5085 1649 1649 5090 5130
subst 5085 1649 1650 3284 5131
refl 1658
law 5133
subst 5084 1650 1650 5132 5134
* 0 1650
= 1655 5136
refl 1655
law 5138
subst 5137 1049 1071 3284 5139
subst 5083 1658 1658 5135 5140
subst 5083 1658 1656 3284 5141
refl 1661
law 5143
subst 5082 1655 1656 5142 5144
subst 5076 1660 1660 5081 5145
subst 5076 1660 1661 3284 5146
refl 1669
law 5148
subst 5075 1661 1661 5147 5149
* 0 1661
= 1666 5151
refl 1666
law 5153
subst 5152 1049 1071 3284 5154
subst 5074 1669 1669 5150 5155
subst 5074 1669 1667 3284 5156
refl 1667
law 5158
subst 5073 1666 1667 5157 5159
subst 5065 5066 5066 5072 5160
subst 5065 5066 1667 5067 5161
refl 1700
law 5163
subst 5064 1667 1667 5162 5164
* 0 1667
= 1674 5166
refl 1674
law 5168
subst 5167 1049 1071 3284 5169
subst 5063 1700 1700 5165 5170
subst 5063 1700 1675 3284 5171
refl 1703
law 5173
subst 5062 1674 1675 5172 5174
subst 5056 1702 1702 5061 5175
subst 5056 1702 1703 3284 5176
refl 1711
law 5178
subst 5055 1703 1703 5177 5179
* 0 1703
= 1708 5181
refl 1708
law 5183
subst 5182 1049 1071 3284 5184
subst 5054 1711 1711 5180 5185
subst 5054 1711 1709 3284 5186
refl 1709
law 5188
subst 5053 1708 1709 5187 5189
subst 5045 5046 5046 5052 5190
subst 5045 5046 1709 5047 5191
refl 3149
law 5193
subst 5044 1709 1709 5192 5194
* 0 1709
= 3150 5196
refl 3150
law 5198
subst 5197 1049 1071 3284 5199
subst 5043 3149 3149 5195 5200
subst 5043 3149 3151 3284 5201
refl 3154
law 5203
subst 5042 3150 3151 5202 5204
subst 5036 3153 3153 5041 5205
subst 5036 3153 3154 3284 5206
refl 3168
law 5208
subst 5035 3154 3154 5207 5209
+ 0 3154
= 5030 5211
= 4989 0
spec 1047 1714 3284
subst 5213 3147 1684 3284 5214
= 4989 199
= 1714 0
= 1713 5048
refl 1713
law 5219
subst 5218 57 57 3695 5220
= 1714 1046
refl 1714
law 5223
subst 5222 1708 1709 5187 5224
subst 5217 1713 1713 5221 5225
subst 5217 1713 1714 3284 5226
refl 4989
law 5228
subst 5216 1714 1714 5227 5229
subst 5213 4989 1684 5215 5230
refl 5030
law 5232
subst 5212 4989 1684 5231 5233
subst 5033 3168 3168 5210 5234
subst 5033 3168 1596 3284 5235
subst 5033 1596 1596 3921 5236
mp 5031 5032 5237
intro 5238
mp 4994 5029 5239
mp 4397 5240 3284
mp 4393 5241 4577
mp 4786 4988 5242
spec 98 3221 3284
mp 4781 5243 5244
mp 4235 5245 3284
mp 4776 5246 3284
mp 450 4761 5247
mp 4357 4579 5248
mp 4346 4351 5249
intro 5250
mp 4349 4350 5251
intro 5252
mp 4317 3284 5253
intro 5254
gen 5255
mp 4237 4253 5256
intro 5257
dne 5258
intro 5259
mp 3237 3284 3284
intro 5261
intro 5262
mp 3239 3284 5263
intro 5264
dne 5265
mp 3237 5260 5266
intro 5267
mp 3220 3284 3284
intro 5269
intro 5270
mp 3239 3284 5271
intro 5272
dne 5273
mp 3220 5268 5274
intro 5275
mp 3240 3284 3284
intro 5277
intro 5278
mp 3242 3284 5279
intro 5280
dne 5281
mp 3240 5276 5282
intro 5283
mp 237 3284 3284
intro 5285
intro 5286
mp 3242 3284 5287
intro 5288
dne 5289
mp 237 5284 5290
intro 5291
mp 3243 5292 3284
mp 4217 3284 5293
intro 5294
gen 5295
mp 3245 3284 5296
intro 5297
dne 5298
mp 4153 3284 5299
intro 5300
gen 5301
mp 3248 3284 5302
intro 5303
dne 5304
intro 5305
mp 3249 5306 3284
mp 4089 3284 5307
intro 5308
gen 5309
mp 4022 4023 5310
intro 5311
dne 5312
intro 5313
gen 5314
mp 3264 4020 5315
intro 5316
* 4219 118
s 5318
= 10 5319
imp 5320 95
all 5321
imp 5322 95
* 0 5319
+ 5324 8
= 133 5325
imp 5326 95
all 5327
imp 5328 95
imp 5329 95
imp 5323 5330
imp 5331 95
imp 5332 95
all 5333
imp 833 95
all 5335
imp 5336 95
= 598 249
imp 5338 95
all 5339
imp 5340 95
imp 5341 95
imp 247 5342
imp 5343 95
imp 5344 95
all 5345
imp 5346 95
all 5347
spec 422 20 3284
spec 5348 8 5349
spec 5337 4238 5350
= 4353 20
imp 5352 95
all 5353
imp 5354 95
* 1819 598
s 5356
s 5357
* 5358 133
s 5359
= 10 5360
imp 5361 95
all 5362
imp 5363 95
* 0 5360
+ 5365 8
= 261 5366
imp 5367 95
all 5368
imp 5369 95
imp 5370 95
imp 5364 5371
imp 5372 95
imp 5373 95
all 5374
= 10 467
imp 5376 95
all 5377
imp 5378 95
* 0 467
+ 5380 8
= 598 5381
imp 5382 95
all 5383
imp 5384 95
imp 5385 95
imp 5379 5386
imp 5387 95
imp 5388 95
all 5389
imp 5390 95
= 605 249
imp 5392 95
all 5393
imp 5394 95
imp 5395 95
imp 247 5396
imp 5397 95
imp 5398 95
all 5399
imp 5400 95
all 5401
spec 422 118 3284
spec 5402 20 5403
spec 5391 3098 5404
= 4367 118
imp 5406 95
all 5407
imp 5408 95
* 1698 598
+ 5410 4648
+ 5411 0
= 5412 118
imp 5413 95
all 5414
imp 5415 95
= 4367 5411
imp 5417 95
all 5418
imp 5419 95
* 1698 605
+ 5421 4693
= 4591 5422
imp 5423 95
all 5424
imp 5425 95
+ 5422 0
= 5427 8
imp 5428 95
all 5429
imp 5430 95
imp 5431 4599
imp 5426 5432
= 4744 20
imp 5434 95
all 5435
imp 5436 95
imp 114 4748
imp 5437 5438
all 5439
* 1698 261
+ 5441 4218
spec 131 4352 3284
spec 5440 5442 5443
spec 5433 20 5444
= 4352 5442
= 4362 0
imp 5447 4599
spec 116 4352 3284
spec 5448 5442 5449
* 1730 261
* 1730 0
* 1698 0
* 1714 0
+ 5453 5454
= 5452 5455
+ 1698 8
* 5457 0
+ 5453 65
= 5458 5459
all 5460
spec 86 1698 3284
spec 5461 1714 5462
spec 5456 261 5463
* 0 598
= 4362 5465
= 0 1730
= 1730 0
+ 1698 0
= 1730 5469
refl 1730
law 5471
subst 5470 1714 1714 5227 5472
+ 0 1714
= 1730 5474
= 1698 0
+ 1693 0
= 1697 5477
refl 1697
law 5479
subst 5478 57 57 3695 5480
= 1698 1046
= 1692 0
= 1695 3701
= 1687 0
= 1686 5034
refl 1686
law 5487
subst 5486 57 57 3695 5488
= 1687 1046
= 1683 0
= 1682 3701
= 1678 0
+ 1678 1
spec 3 1678 3284
+ 1678 0
= 5494 5496
refl 5494
law 5498
subst 5497 1 1 3709 5499
= 1678 2
= 1677 0
= 1680 3701
= 1672 0
= 1671 5068
refl 1671
law 5506
subst 5505 57 57 3695 5507
= 1672 1046
refl 1672
law 5510
subst 5509 1666 1667 5157 5511
subst 5504 1671 1671 5508 5512
subst 5504 1671 1672 3284 5513
refl 1680
law 5515
subst 5503 1672 1672 5514 5516
* 0 1672
= 1677 5518
refl 1677
law 5520
subst 5519 1049 1071 3284 5521
subst 5502 1680 1680 5517 5522
subst 5502 1680 1678 3284 5523
refl 1678
law 5525
subst 5501 1677 1678 5524 5526
subst 5493 5494 5494 5500 5527
subst 5493 5494 1678 5495 5528
refl 1682
law 5530
subst 5492 1678 1678 5529 5531
* 0 1678
= 1683 5533
refl 1683
law 5535
subst 5534 1049 1071 3284 5536
subst 5491 1682 1682 5532 5537
subst 5491 1682 1684 3284 5538
refl 1687
law 5540
subst 5490 1683 1684 5539 5541
subst 5485 1686 1686 5489 5542
subst 5485 1686 1687 3284 5543
refl 1695
law 5545
subst 5484 1687 1687 5544 5546
* 0 1687
= 1692 5548
refl 1692
law 5550
subst 5549 1049 1071 3284 5551
subst 5483 1695 1695 5547 5552
subst 5483 1695 1693 3284 5553
refl 1698
law 5555
subst 5482 1692 1693 5554 5556
subst 5476 1697 1697 5481 5557
subst 5476 1697 1698 3284 5558
subst 5475 1698 1698 5559 5472
subst 5468 1730 1730 5473 5560
subst 5468 1730 1628 3284 5561
subst 5467 1730 1628 5562 5472
subst 4451 1628 1730 5563 4511
refl 4352
law 5565
subst 5466 1628 1730 5564 5566
subst 5447 5451 5442 5464 5567
mp 5446 5450 5568
mp 5420 5445 5569
+ 20 4648
+ 5571 0
= 5572 118
imp 5573 95
all 5574
imp 5575 95
= 5412 5571
imp 5577 95
all 5578
imp 5579 95
+ 118 4693
= 5427 5581
imp 5582 95
all 5583
imp 5584 95
+ 5581 0
= 5586 8
imp 5587 95
all 5588
imp 5589 95
imp 5590 5431
imp 5585 5591
* 1698 776
+ 5593 4725
+ 5594 0
= 5595 20
imp 5596 95
all 5597
imp 5598 95
= 5595 8
imp 5600 95
all 5601
imp 5602 95
imp 114 5603
imp 5599 5604
all 5605
+ 8 4218
spec 131 5442 3284
spec 5606 5607 5608
spec 5592 20 5609
+ 4648 0
= 5611 4648
imp 5612 95
all 5613
imp 5614 95
+ 5410 0
= 5616 20
imp 5617 95
all 5618
imp 5619 95
+ 5421 0
= 5621 118
imp 5622 95
all 5623
imp 5624 95
+ 4693 0
= 5626 8
imp 5627 95
all 5628
imp 5629 95
= 5427 141
imp 5631 95
all 5632
imp 5633 95
imp 5630 5634
imp 5625 5635
+ 5593 0
= 5637 133
imp 5638 95
all 5639
imp 5640 95
+ 5593 20
+ 5642 0
+ 133 8
= 5643 5644
imp 5645 95
all 5646
imp 5647 95
imp 114 5648
imp 5641 5649
all 5650
* 1698 809
+ 5652 0
= 5653 118
imp 5654 95
all 5655
imp 5656 95
+ 5652 20
+ 5658 0
= 5659 141
imp 5660 95
all 5661
imp 5662 95
imp 114 5663
imp 5657 5664
all 5665
all 5666
spec 150 5441 3284
spec 5667 8 5668
spec 5651 4218 5669
spec 5636 4218 5670
= 5616 8
imp 5672 95
all 5673
imp 5674 95
= 5621 20
imp 5676 95
all 5677
imp 5678 95
= 5621 8
imp 5680 95
all 5681
imp 5682 95
imp 114 5683
imp 5679 5684
= 5637 20
imp 5686 95
all 5687
imp 5688 95
= 5637 8
imp 5690 95
all 5691
imp 5692 95
imp 114 5693
imp 5689 5694
all 5695
spec 131 5441 3284
spec 5696 0 5697
spec 5685 8 5698
* 385 605
s 5700
= 175 5701
imp 5702 95
all 5703
imp 5704 95
* 0 5701
+ 5706 20
= 776 5707
imp 5708 95
all 5709
imp 5710 95
imp 5711 95
imp 5705 5712
imp 5713 95
* 991 605
s 5715
= 10 5716
imp 5717 95
all 5718
imp 5719 95
* 0 5716
+ 5721 8
= 776 5722
imp 5723 95
all 5724
imp 5725 95
imp 5726 95
imp 5720 5727
imp 5728 95
imp 5729 4107
imp 5714 5730
imp 4094 5731
all 5732
all 5733
all 5734
* 385 776
s 5736
= 175 5737
imp 5738 95
all 5739
imp 5740 95
* 0 5737
+ 5742 20
= 809 5743
imp 5744 95
all 5745
imp 5746 95
imp 5747 95
imp 5741 5748
imp 5749 95
* 991 776
s 5751
= 10 5752
imp 5753 95
all 5754
imp 5755 95
* 0 5752
+ 5757 8
= 809 5758
imp 5759 95
all 5760
imp 5761 95
imp 5762 95
imp 5756 5763
imp 5764 95
imp 5765 4172
imp 5750 5766
imp 4159 5767
all 5768
all 5769
all 5770
* 1819 605
s 5772
s 5773
* 5774 261
s 5775
= 10 5776
imp 5777 95
all 5778
imp 5779 95
* 0 5776
+ 5781 8
= 598 5782
imp 5783 95
all 5784
imp 5785 95
imp 5786 95
imp 5780 5787
imp 5788 95
imp 5789 5683
imp 5771 5790
imp 4672 5791
= 4154 1193
imp 5793 95
all 5794
imp 5795 95
imp 5796 95
imp 1191 5797
imp 5798 95
= 4154 1208
imp 5800 95
all 5801
imp 5802 95
imp 5803 95
imp 1206 5804
imp 5805 95
imp 5806 4272
imp 5799 5807
imp 4259 5808
all 5809
all 5810
all 5811
* 1819 776
s 5813
s 5814
* 5815 20
s 5816
= 10 5817
imp 5818 95
all 5819
imp 5820 95
* 0 5817
+ 5822 8
= 605 5823
imp 5824 95
all 5825
imp 5826 95
imp 5827 95
imp 5821 5828
imp 5829 95
imp 5830 5693
imp 5812 5831
imp 4718 5832
all 5833
= 222 809
imp 5835 95
all 5836
imp 5837 95
v n12
* 1596 5839
= 751 5840
imp 5841 95
all 5842
imp 5843 95
= 340 5840
imp 5845 95
all 5846
imp 5847 95
imp 5848 95
imp 579 5849
imp 5850 95
imp 5851 1014
imp 5851 95
imp 5853 1017
imp 5854 95
imp 5852 5855
imp 5856 95
imp 1215 5857
imp 1200 5858
imp 5844 5859
all 5860
all 5861
all 5862
* 1819 809
s 5864
s 5865
* 5866 20
s 5867
= 10 5868
imp 5869 95
all 5870
imp 5871 95
* 0 5868
+ 5873 8
= 118 5874
imp 5875 95
all 5876
imp 5877 95
imp 5878 95
imp 5872 5879
imp 5880 95
= 5653 8
imp 5882 95
all 5883
imp 5884 95
imp 5881 5885
imp 5863 5886
imp 5838 5887
all 5888
all 5889
spec 3126 261 3284
spec 5890 133 5891
spec 5834 118 5892
spec 5792 0 5893
mp 4407 5894 3284
mp 5735 5895 3284
mp 5373 5896 3284
mp 5675 5699 5897
* 4649 133
s 5899
= 175 5900
imp 5901 95
all 5902
imp 5903 95
* 0 5900
+ 5905 20
= 261 5906
imp 5907 95
all 5908
imp 5909 95
imp 5910 95
imp 5904 5911
imp 5912 95
= 5611 4114
imp 5914 95
all 5915
imp 5916 95
+ 5357 0
= 5918 4648
imp 5919 95
all 5920
imp 5921 95
+ 5773 0
= 5923 4693
imp 5924 95
all 5925
imp 5926 95
= 5626 2193
imp 5928 95
all 5929
imp 5930 95
= 175 5776
imp 5932 95
all 5933
imp 5934 95
+ 5781 20
= 598 5936
imp 5937 95
all 5938
imp 5939 95
imp 5940 95
imp 5935 5941
imp 5942 95
* 4694 261
s 5944
= 10 5945
imp 5946 95
all 5947
imp 5948 95
* 0 5945
+ 5950 8
= 598 5951
imp 5952 95
all 5953
imp 5954 95
imp 5955 95
imp 5949 5956
imp 5957 95
imp 5958 114
imp 5943 5959
imp 5931 5960
imp 5927 5961
+ 5814 0
= 5963 4725
imp 5964 95
all 5965
imp 5966 95
+ 4725 0
= 5968 4024
imp 5969 95
all 5970
imp 5971 95
* 5815 598
s 5973
= 175 5974
imp 5975 95
all 5976
imp 5977 95
* 0 5974
+ 5979 20
= 605 5980
imp 5981 95
all 5982
imp 5983 95
imp 5984 95
imp 5978 5985
imp 5986 95
* 4726 598
s 5988
= 10 5989
imp 5990 95
all 5991
imp 5992 95
* 0 5989
+ 5994 8
= 605 5995
imp 5996 95
all 5997
imp 5998 95
imp 5999 95
imp 5993 6000
imp 6001 95
imp 6002 114
imp 5987 6003
imp 5972 6004
imp 5967 6005
all 6006
* 1714 809
= 119 6008
imp 6009 95
all 6010
imp 6011 95
+ 6008 0
= 6013 4090
imp 6014 95
all 6015
imp 6016 95
s 6008
* 6018 605
s 6019
= 10 6020
imp 6021 95
all 6022
imp 6023 95
* 0 6020
+ 6025 8
= 776 6026
imp 6027 95
all 6028
imp 6029 95
imp 6030 95
imp 6024 6031
imp 6032 95
imp 6033 114
imp 5714 6034
imp 6017 6035
imp 6012 6036
all 6037
all 6038
* 1819 261
s 6040
* 647 776
s 6042
= 10 6043
imp 6044 95
all 6045
imp 6046 95
* 0 6043
+ 6048 8
= 809 6049
imp 6050 95
all 6051
imp 6052 95
imp 6053 95
imp 6047 6054
imp 6055 95
imp 6056 114
imp 5750 6057
imp 4952 6058
imp 1297 6059
all 6060
all 6061
all 6062
= 809 548
imp 6064 95
all 6065
imp 6066 95
imp 6067 95
imp 546 6068
imp 6069 95
= 809 999
imp 6071 95
all 6072
imp 6073 95
imp 6074 95
imp 997 6075
imp 6076 95
imp 6077 4172
imp 6070 6078
imp 4159 6079
all 6080
all 6081
all 6082
= 4154 1309
imp 6084 95
all 6085
imp 6086 95
imp 6087 95
imp 1307 6088
imp 6089 95
imp 6090 114
imp 5799 6091
imp 4972 6092
imp 1297 6093
all 6094
all 6095
all 6096
all 6097
imp 6083 6098
= 134 5840
imp 6100 95
all 6101
imp 6102 95
imp 6103 1318
imp 1297 6104
all 6105
all 6106
all 6107
all 6108
imp 4278 6109
all 6110
spec 1327 4048 3284
spec 6111 133 6112
spec 6099 118 6113
mp 5735 6114 3284
spec 6063 4218 6115
spec 6039 6041 6116
spec 6007 0 6117
spec 5962 8 6118
= 4408 598
imp 6120 95
all 6121
imp 6122 95
s 1819
+ 6124 0
= 6125 1714
imp 6126 95
all 6127
imp 6128 95
+ 605 0
= 6130 8
imp 6131 95
all 6132
imp 6133 95
* 1714 8
= 5923 6135
imp 6136 95
all 6137
imp 6138 95
imp 6134 6139
imp 4672 6140
imp 6129 6141
* 1819 20
s 6143
+ 6144 0
= 6145 6135
imp 6146 95
all 6147
imp 6148 95
imp 114 6149
imp 260 6150
imp 6129 6151
all 6152
= 6125 118
imp 6154 95
all 6155
imp 6156 95
= 6145 154
imp 6158 95
all 6159
imp 6160 95
imp 114 6161
imp 260 6162
imp 6157 6163
all 6164
all 6165
spec 1143 1819 3284
spec 6166 1714 6167
spec 6153 261 6168
spec 6142 261 6169
+ 6124 3133
= 6171 1714
spec 6127 3133 3284
= 6171 0
= 0 1714
subst 6175 1714 1714 5227 5224
+ 3043 0
= 3143 6177
= 3133 0
+ 3130 0
= 3132 6180
refl 3132
law 6182
subst 6181 57 57 3695 6183
= 3133 1046
= 3129 0
= 3128 3701
= 2007 0
+ 2007 1
spec 3 2007 3284
+ 2007 0
= 6189 6191
refl 6189
law 6193
subst 6192 1 1 3709 6194
= 2007 2
= 2006 0
= 2009 3701
= 2001 0
+ 1996 0
= 2000 6200
refl 2000
law 6202
subst 6201 57 57 3695 6203
= 2001 1046
= 1995 0
= 1998 3701
= 1992 0
= 1991 3759
refl 1991
law 6210
subst 6209 57 57 3695 6211
= 1992 1046
refl 1992
law 6214
subst 6213 1552 1553 3825 6215
subst 6208 1991 1991 6212 6216
subst 6208 1991 1992 3284 6217
refl 1998
law 6219
subst 6207 1992 1992 6218 6220
* 0 1992
= 1995 6222
refl 1995
law 6224
subst 6223 1049 1071 3284 6225
subst 6206 1998 1998 6221 6226
subst 6206 1998 1996 3284 6227
refl 2001
law 6229
subst 6205 1995 1996 6228 6230
subst 6199 2000 2000 6204 6231
subst 6199 2000 2001 3284 6232
refl 2009
law 6234
subst 6198 2001 2001 6233 6235
* 0 2001
= 2006 6237
refl 2006
law 6239
subst 6238 1049 1071 3284 6240
subst 6197 2009 2009 6236 6241
subst 6197 2009 2007 3284 6242
refl 2007
law 6244
subst 6196 2006 2007 6243 6245
subst 6188 6189 6189 6195 6246
subst 6188 6189 2007 6190 6247
refl 3128
law 6249
subst 6187 2007 2007 6248 6250
* 0 2007
= 3129 6252
refl 3129
law 6254
subst 6253 1049 1071 3284 6255
subst 6186 3128 3128 6251 6256
subst 6186 3128 3130 3284 6257
refl 3133
law 6259
subst 6185 3129 3130 6258 6260
subst 6179 3132 3132 6184 6261
subst 6179 3132 3133 3284 6262
refl 3143
law 6264
subst 6178 3133 3133 6263 6265
+ 0 3133
= 6171 6267
= 6124 0
spec 1047 1819 3284
subst 6269 3041 3043 3284 6270
= 6124 199
= 1819 0
+ 1816 0
= 1818 6274
refl 1818
law 6276
subst 6275 57 57 3695 6277
= 1819 1046
= 1815 0
= 1814 3701
= 1810 0
+ 1810 1
spec 3 1810 3284
+ 1810 0
= 6283 6285
refl 6283
law 6287
subst 6286 1 1 3709 6288
= 1810 2
= 1809 0
= 1812 3701
= 1804 0
+ 1799 0
= 1803 6294
refl 1803
law 6296
subst 6295 57 57 3695 6297
= 1804 1046
= 1798 0
= 1801 3701
= 1793 0
+ 1788 0
= 1792 6303
refl 1792
law 6305
subst 6304 57 57 3695 6306
= 1793 1046
= 1787 0
= 1790 3701
= 1099 0
+ 1094 0
= 1098 6312
refl 1098
law 6314
subst 6313 57 57 3695 6315
= 1099 1046
= 1093 0
= 1096 3701
= 1088 0
= 1087 4518
refl 1087
law 6322
subst 6321 57 57 3695 6323
= 1088 1046
refl 1088
law 6326
subst 6325 1084 1085 4548 6327
subst 6320 1087 1087 6324 6328
subst 6320 1087 1088 3284 6329
refl 1096
law 6331
subst 6319 1088 1088 6330 6332
* 0 1088
= 1093 6334
refl 1093
law 6336
subst 6335 1049 1071 3284 6337
subst 6318 1096 1096 6333 6338
subst 6318 1096 1094 3284 6339
refl 1099
law 6341
subst 6317 1093 1094 6340 6342
subst 6311 1098 1098 6316 6343
subst 6311 1098 1099 3284 6344
refl 1790
law 6346
subst 6310 1099 1099 6345 6347
* 0 1099
= 1787 6349
refl 1787
law 6351
subst 6350 1049 1071 3284 6352
subst 6309 1790 1790 6348 6353
subst 6309 1790 1788 3284 6354
refl 1793
law 6356
subst 6308 1787 1788 6355 6357
subst 6302 1792 1792 6307 6358
subst 6302 1792 1793 3284 6359
refl 1801
law 6361
subst 6301 1793 1793 6360 6362
* 0 1793
= 1798 6364
refl 1798
law 6366
subst 6365 1049 1071 3284 6367
subst 6300 1801 1801 6363 6368
subst 6300 1801 1799 3284 6369
refl 1804
law 6371
subst 6299 1798 1799 6370 6372
subst 6293 1803 1803 6298 6373
subst 6293 1803 1804 3284 6374
refl 1812
law 6376
subst 6292 1804 1804 6375 6377
* 0 1804
= 1809 6379
refl 1809
law 6381
subst 6380 1049 1071 3284 6382
subst 6291 1812 1812 6378 6383
subst 6291 1812 1810 3284 6384
refl 1810
law 6386
subst 6290 1809 1810 6385 6387
subst 6282 6283 6283 6289 6388
subst 6282 6283 1810 6284 6389
refl 1814
law 6391
subst 6281 1810 1810 6390 6392
* 0 1810
= 1815 6394
refl 1815
law 6396
subst 6395 1049 1071 3284 6397
subst 6280 1814 1814 6393 6398
subst 6280 1814 1816 3284 6399
refl 1819
law 6401
subst 6279 1815 1816 6400 6402
subst 6273 1818 1818 6278 6403
subst 6273 1818 1819 3284 6404
refl 6124
law 6406
subst 6272 1819 1819 6405 6407
subst 6269 6124 3043 6271 6408
refl 6171
law 6410
subst 6268 6124 3043 6409 6411
subst 6174 3143 3143 6266 6412
subst 6174 3143 1714 3284 6413
subst 6174 1714 1714 6176 6414
mp 6172 6173 6415
intro 6416
mp 6129 6170 6417
mp 4407 6418 3284
spec 98 261 3284
mp 6123 6419 6420
mp 5922 6119 6421
= 5611 4649
imp 6423 95
all 6424
imp 6425 95
= 5626 4694
imp 6427 95
all 6428
imp 6429 95
= 4828 8
imp 6431 95
all 6432
imp 6433 95
imp 6434 5630
imp 6430 6435
= 5968 20
imp 6437 95
all 6438
imp 6439 95
= 5968 8
imp 6441 95
all 6442
imp 6443 95
imp 114 6444
imp 6440 6445
all 6446
spec 131 4218 3284
spec 6447 4219 6448
spec 6436 4048 6449
spec 108 4218 3284
mp 6426 6450 6451
= 4828 3972
imp 6453 95
all 6454
imp 6455 95
imp 6134 6456
imp 4672 6457
imp 4994 6458
spec 5012 261 5027
spec 6459 261 6460
mp 4994 6461 5239
mp 4407 6462 3284
mp 6123 6463 6420
mp 4791 6452 6464
mp 5917 6422 6465
mp 5373 6466 3284
mp 5913 6467 3284
mp 210 5898 6468
mp 5620 5671 6469
spec 98 4218 3284
mp 5615 6470 6471
mp 5580 5610 6472
= 5607 20
= 5571 0
imp 6475 5590
spec 116 5607 3284
spec 6476 20 6477
= 0 118
= 222 4648
imp 6480 95
all 6481
imp 6482 95
* 4648 0
= 6484 4114
imp 6485 95
all 6486
imp 6487 95
imp 6488 95
imp 6483 6489
imp 6490 95
= 20 5607
imp 6491 6492
imp 6491 95
imp 6494 40
imp 6495 95
imp 6493 6496
* 4650 133
s 6498
= 751 6499
imp 6500 95
all 6501
imp 6502 95
* 0 6499
+ 6504 118
= 261 6505
imp 6506 95
all 6507
imp 6508 95
imp 6509 95
imp 6503 6510
imp 6511 95
= 751 5945
imp 6513 95
all 6514
imp 6515 95
+ 5950 118
= 598 6517
imp 6518 95
all 6519
imp 6520 95
imp 6521 95
imp 6516 6522
imp 6523 95
* 4695 261
s 6525
= 10 6526
imp 6527 95
all 6528
imp 6529 95
* 0 6526
+ 6531 8
= 598 6532
imp 6533 95
all 6534
imp 6535 95
imp 6536 95
imp 6530 6537
imp 6538 95
= 222 4693
imp 6540 95
all 6541
imp 6542 95
* 4693 0
= 6544 2193
imp 6545 95
all 6546
imp 6547 95
imp 6548 95
imp 6543 6549
imp 6550 95
= 0 5571
imp 6551 6552
imp 6551 95
= 0 20
imp 6554 6555
imp 6556 95
imp 6553 6557
imp 6558 95
imp 6539 6559
imp 6524 6560
imp 4832 6561
+ 4726 0
= 6563 4024
imp 6564 95
all 6565
imp 6566 95
= 175 5989
imp 6568 95
all 6569
imp 6570 95
+ 5994 20
= 605 6572
imp 6573 95
all 6574
imp 6575 95
imp 6576 95
imp 6571 6577
imp 6578 95
* 4727 598
s 6580
= 10 6581
imp 6582 95
all 6583
imp 6584 95
* 0 6581
+ 6586 8
= 605 6587
imp 6588 95
all 6589
imp 6590 95
imp 6591 95
imp 6585 6592
imp 6593 95
= 222 4725
imp 6595 95
all 6596
imp 6597 95
* 4725 0
= 6599 4024
imp 6600 95
all 6601
imp 6602 95
imp 6603 95
imp 6598 6604
imp 6605 95
+ 8 4693
= 0 6607
imp 6606 6608
imp 6606 95
imp 6610 1017
imp 6611 95
imp 6609 6612
imp 6613 95
imp 6594 6614
imp 6579 6615
imp 6567 6616
all 6617
spec 5734 4218 3284
spec 6618 8 6619
spec 6562 20 6620
mp 4791 6621 6464
mp 5913 6622 3284
mp 6512 6623 3284
mp 6493 3284 3284
intro 6625
intro 6626
mp 6497 6624 6627
intro 6628
dne 6629
= 222 1714
imp 6631 95
all 6632
imp 6633 95
= 222 6135
imp 6635 95
all 6636
imp 6637 95
imp 331 6638
imp 6634 6639
spec 338 1714 3284
spec 6640 261 6641
spec 6632 1709 3284
= 3170 0
= 3170 222
refl 3170
law 6646
subst 6645 1709 1709 5192 6647
+ 0 1709
= 3170 6649
= 57 0
+ 1 57
spec 6 57 3284
spec 1047 1 3284
subst 6651 6652 57 6653 6654
= 57 199
subst 6656 1 1 3709 3695
subst 6651 57 57 6655 6657
subst 6650 57 57 6658 6647
subst 6644 3170 3170 6648 6659
subst 6644 3170 1714 3284 6660
subst 6644 1714 1714 6176 6661
mp 3171 6643 6662
intro 6663
mp 6634 6642 6664
mp 4407 6665 3284
mp 6483 3284 6666
* 4218 1102
= 6668 4048
spec 6486 1102 3284
* 4648 1102
= 6671 0
* 261 1102
* 1714 6673
* 598 1102
* 1714 6675
= 6676 0
* 1102 261
* 1714 6678
* 1102 598
* 1714 6680
= 6681 0
* 3182 261
* 3182 598
= 6684 5465
= 3182 0
= 3182 5454
refl 3182
law 6688
subst 6687 1102 1102 3800 6689
= 3182 3804
subst 6691 1714 1714 5227 6689
subst 6686 3182 3182 6690 6692
subst 6686 3182 1596 3284 6693
subst 6686 1596 1596 3921 6694
refl 6683
law 6696
subst 6685 3182 1596 6695 6697
= 0 6684
* 3182 0
* 1102 0
* 1714 6701
= 6700 6702
* 6135 0
* 1714 65
= 6704 6705
all 6706
spec 92 1714 3284
spec 6707 1102 6708
spec 6703 261 6709
subst 6699 6683 6679 6710 6697
subst 6682 6683 4048 6698 6711
= 6676 5454
* 598 0
= 6714 5465
spec 72 261 3284
spec 6715 1102 6716
refl 6674
law 6718
subst 6713 6673 6678 6717 6719
subst 6677 6679 4048 6712 6720
* 1714 6714
= 6484 6722
spec 6707 261 6708
spec 6723 1102 6724
subst 6672 6674 4048 6721 6725
mp 6669 6670 6726
intro 6727
mp 6488 6667 6728
intro 6729
mp 6491 6630 6730
refl 20
law 6732
subst 6479 20 5607 6731 6733
mp 6474 6478 6734
mp 5576 6473 6735
mp 5416 5570 6736
mp 5409 3284 6737
intro 6738
gen 6739
mp 5375 5405 6740
intro 6741
dne 6742
mp 5355 3284 6743
intro 6744
gen 6745
mp 5334 5351 6746
intro 6747
dne 6748
intro 6749
intro 6750
intro 6751
gen 6752
gen 6753
gen 6754
gen 6755
mp 3214 5317 6756
intro 6757
* 1714 57
* 1049 6759
+ 6760 6759
= 6761 0
+ 3178 1714
= 6763 0
+ 3179 0
= 3180 6765
refl 3180
law 6767
subst 6766 1714 1714 5224 6768
= 6763 5474
= 0 3179
spec 3 3178 3284
refl 3179
law 6773
subst 6771 3179 3178 6772 6774
refl 6763
law 6776
subst 6770 3178 3179 6775 6777
subst 6764 3180 3180 6769 6778
subst 6764 3180 1596 3284 6779
+ 3178 6759
+ 3178 0
= 6781 6782
spec 59 1714 3284
refl 6781
law 6785
subst 6783 6759 1714 6784 6786
+ 0 6759
= 6761 6788
= 6760 1063
refl 6760
law 6791
subst 6790 6759 1714 6784 6792
refl 6761
law 6794
subst 6789 6760 3178 6793 6795
subst 6762 6781 6763 6787 6796
subst 6762 6763 1596 6780 6797
+ 1070 0
* 1714 6799
+ 6760 5454
= 6800 6801
* 1714 1075
* 1049 6135
+ 6804 5454
= 6803 6805
all 6806
spec 1081 1714 3284
spec 6807 57 6808
spec 6802 57 6809
subst 6686 6761 1596 6798 6810
subst 6687 1102 1102 3797 6689
subst 6686 3182 1596 6811 6812
mp 3183 6758 6813
intro 6814
= 3180 0
* 1049 3176
+ 6817 6652
= 6818 0
subst 3690 1596 1596 3917 3917
+ 1592 6652
+ 1592 0
= 6821 6822
refl 6821
law 6824
subst 6823 6652 57 6653 6825
+ 0 6652
= 6818 6827
= 6817 1063
refl 6817
law 6830
subst 6829 3176 1589 3284 6831
refl 6818
law 6833
subst 6828 6817 1592 6832 6834
subst 6819 6821 1596 6826 6835
subst 6819 1596 1596 6820 6836
+ 1708 0
+ 3179 6838
+ 6817 5
= 6839 6840
+ 3178 8
+ 6842 6838
+ 6817 11
= 6843 6844
all 6845
+ 6842 1053
+ 1714 20
* 1049 6848
+ 6849 11
= 6847 6850
all 6851
all 6852
spec 1061 1714 3284
spec 6853 1703 6854
spec 6846 1 6855
spec 6841 57 6856
subst 6816 6818 1596 6837 6857
= 3180 5474
subst 6859 3179 3179 6774 6768
subst 6816 3180 3180 6769 6860
subst 6816 3180 1596 6858 6861
mp 3181 6815 6862
intro 6863
= 3176 0
* 1049 3174
+ 6866 1069
= 6867 0
* 1049 2179
+ 6869 1049
= 6870 0
* 1049 2183
+ 6872 1
= 6873 0
= 0 1589
subst 6875 1589 1589 3902 3902
+ 1588 0
= 1589 6877
subst 6878 1 1 3709 3902
= 6873 2
= 6872 1063
refl 6872
law 6882
subst 6881 2183 1585 3284 6883
refl 6873
law 6885
subst 6880 6872 1588 6884 6886
subst 6874 1589 1589 6879 6887
subst 6874 1589 1589 6876 6888
spec 1067 2179 3284
subst 6871 6873 1589 6889 6890
+ 6869 1069
+ 6869 0
= 6892 6893
= 0 1049
refl 1049
law 6896
subst 6895 1049 1069 3500 6897
refl 6892
law 6899
subst 6894 1069 1049 6898 6900
+ 0 1069
= 6867 6902
= 6866 1063
refl 6866
law 6905
subst 6904 3174 2179 3284 6906
refl 6867
law 6908
subst 6903 6866 6869 6907 6909
subst 6868 6892 6870 6901 6910
subst 6868 6870 1589 6891 6911
+ 1674 0
+ 1714 6913
+ 6866 222
= 6914 6915
+ 1708 8
+ 6917 6913
+ 6866 11
= 6918 6919
all 6920
+ 6917 1053
+ 1703 20
* 1049 6923
+ 6924 11
= 6922 6925
all 6926
all 6927
spec 1061 1703 3284
spec 6928 1667 6929
spec 6921 57 6930
spec 6916 57 6931
subst 6865 6867 1589 6912 6932
+ 1714 0
= 3176 6934
refl 3176
law 6936
subst 6935 1703 1703 5174 6937
+ 0 1703
= 3176 6939
subst 6940 1714 1714 5224 6937
subst 6865 3176 3176 6938 6941
subst 6865 3176 1589 6933 6942
mp 3177 6864 6943
intro 6944
= 3174 0
* 1049 3172
+ 6947 3487
= 6948 0
= 0 2179
refl 2179
law 6951
subst 6950 2179 2179 6952 6952
+ 2178 3487
+ 2178 0
= 6954 6955
refl 6954
law 6957
subst 6956 3487 57 3491 6958
+ 0 3487
= 6948 6960
= 6947 1063
refl 6947
law 6963
subst 6962 3172 2175 3284 6964
refl 6948
law 6966
subst 6961 6947 2178 6965 6967
subst 6949 6954 2179 6959 6968
subst 6949 2179 2179 6953 6969
+ 1666 0
+ 1703 6971
+ 6947 222
= 6972 6973
+ 1674 8
+ 6975 6971
+ 6947 11
= 6976 6977
all 6978
+ 6975 1053
+ 1667 20
* 1049 6981
+ 6982 11
= 6980 6983
all 6984
all 6985
spec 1061 1667 3284
spec 6986 1661 6987
spec 6979 57 6988
spec 6974 1 6989
subst 6946 6948 2179 6970 6990
+ 1703 0
= 3174 6992
refl 3174
law 6994
subst 6993 1667 1667 5159 6995
+ 0 1667
= 3174 6997
subst 6998 1703 1703 5174 6995
subst 6946 3174 3174 6996 6999
subst 6946 3174 2179 6991 7000
mp 3175 6945 7001
intro 7002
= 3172 0
* 1049 1722
+ 7005 6652
= 7006 0
= 0 2175
refl 2175
law 7009
subst 7008 2175 2175 7010 7010
+ 1575 6652
+ 1575 0
= 7012 7013
refl 7012
law 7015
subst 7014 6652 57 6653 7016
= 7006 6827
= 7005 1063
refl 7005
law 7020
subst 7019 1722 1568 3284 7021
refl 7006
law 7023
subst 7018 7005 1575 7022 7024
subst 7007 7012 2175 7017 7025
subst 7007 2175 2175 7011 7026
+ 1655 0
+ 1667 7028
+ 7005 5
= 7029 7030
+ 1666 8
+ 7032 7028
+ 7005 11
= 7033 7034
all 7035
+ 7032 1053
+ 1661 20
* 1049 7038
+ 7039 11
= 7037 7040
all 7041
all 7042
spec 1061 1661 3284
spec 7043 1650 7044
spec 7036 1 7045
spec 7031 57 7046
subst 7004 7006 2175 7027 7047
= 3172 5068
refl 3172
law 7050
subst 7049 1661 1661 5144 7051
+ 0 1661
= 3172 7053
subst 7054 1667 1667 5159 7051
subst 7004 3172 3172 7052 7055
subst 7004 3172 2175 7048 7056
mp 3173 7003 7057
intro 7058
* 1049 1
+ 7060 57
+ 7061 1709
= 7062 0
+ 1 1703
* 1049 7064
+ 7065 3487
= 7066 0
subst 6175 1714 1714 5224 5224
+ 1708 3487
= 7069 6838
refl 7069
law 7071
subst 7070 3487 57 3491 7072
= 7066 6960
= 7065 1063
spec 6 1703 3284
refl 7065
law 7077
subst 7075 7064 1703 7076 7078
refl 7066
law 7080
subst 7074 7065 1708 7079 7081
subst 7067 7069 1714 7073 7082
subst 7067 1714 1714 7068 7083
+ 7061 6838
+ 7065 222
= 7085 7086
+ 7060 8
+ 7088 6838
+ 7065 11
= 7089 7090
all 7091
+ 7088 1053
+ 1 20
* 1049 7094
+ 7095 11
= 7093 7096
all 7097
all 7098
spec 1061 1 3284
spec 7099 1703 7100
spec 7092 57 7101
spec 7087 1 7102
subst 7063 7066 1714 7084 7103
+ 7061 0
= 7062 7105
refl 7062
law 7107
subst 7106 1709 1709 5189 7108
= 0 7061
= 7061 0
= 7061 1046
= 7060 0
* 1069 1
mul0 1069
law 7115
= 7060 51
refl 7060
law 7118
subst 7117 1049 1069 3500 7119
subst 7113 7114 1 7116 7120
refl 7061
law 7122
subst 7112 7060 1 7121 7123
subst 7111 6652 57 6653 7124
subst 7110 7061 57 7125 7123
subst 6650 57 7061 7126 6647
subst 6644 7062 7062 7109 7127
subst 6644 7062 1714 7104 7128
mp 3171 7059 7129
intro 7130
= 3168 0
* 1049 3166
+ 7133 6652
= 7134 0
= 7134 6827
= 7133 1063
refl 7133
law 7138
subst 7137 3166 1589 3284 7139
refl 7134
law 7141
subst 7136 7133 1592 7140 7142
subst 7135 6821 1596 6826 7143
subst 7135 1596 1596 6820 7144
+ 3150 0
+ 1684 7146
+ 7133 5
= 7147 7148
+ 1683 8
+ 7150 7146
+ 7133 11
= 7151 7152
all 7153
+ 7150 1053
+ 1678 20
* 1049 7156
+ 7157 11
= 7155 7158
all 7159
all 7160
spec 1061 1678 3284
spec 7161 1709 7162
spec 7154 1 7163
spec 7149 57 7164
subst 7132 7134 1596 7145 7165
subst 5035 3154 3154 5204 5209
= 3168 5211
refl 1684
law 7169
subst 7168 1684 1684 7170 5209
subst 7132 3168 3168 7167 7171
subst 7132 3168 1596 7166 7172
mp 3169 7131 7173
intro 7174
= 3166 0
* 1049 3164
+ 1 1
+ 7177 7178
= 7179 0
+ 1588 7178
= 7181 6877
add0 1
law 7183
refl 7181
law 7185
subst 7182 7178 1 7184 7186
+ 0 7178
= 7179 7188
= 7177 1063
refl 7177
law 7191
subst 7190 3164 1585 3284 7192
refl 7179
law 7194
subst 7189 7177 1588 7193 7195
subst 7180 7181 1589 7187 7196
subst 7180 1589 1589 6876 7197
+ 1678 6838
+ 7177 5
= 7199 7200
+ 1677 8
+ 7202 6838
+ 7177 11
= 7203 7204
all 7205
+ 7202 1053
+ 1672 20
* 1049 7208
+ 7209 11
= 7207 7210
all 7211
all 7212
spec 1061 1672 3284
spec 7213 1703 7214
spec 7206 1 7215
spec 7201 1 7216
subst 7176 7179 1589 7198 7217
= 3166 5496
refl 3166
law 7220
subst 7219 1709 1709 5189 7221
= 3166 6649
subst 7223 1678 1678 5526 7221
subst 7176 3166 3166 7222 7224
subst 7176 3166 1589 7218 7225
mp 3167 7175 7226
intro 7227
= 3164 0
* 1049 3162
+ 7230 1069
= 7231 0
+ 2178 1049
= 7233 0
* 1049 2181
+ 7235 1
= 7236 0
= 0 1585
subst 7238 1585 1585 3887 3887
+ 1584 0
= 1585 7240
subst 7241 1 1 3709 3887
= 7236 2
= 7235 1063
refl 7235
law 7245
subst 7244 2181 1579 3284 7246
refl 7236
law 7248
subst 7243 7235 1584 7247 7249
subst 7237 1585 1585 7242 7250
subst 7237 1585 1585 7239 7251
spec 1067 2175 3284
subst 7234 7236 1585 7252 7253
+ 2178 1069
= 7255 6955
refl 7255
law 7257
subst 7256 1069 1049 6898 7258
= 7231 6902
= 7230 1063
refl 7230
law 7262
subst 7261 3162 2175 3284 7263
refl 7231
law 7265
subst 7260 7230 2178 7264 7266
subst 7232 7255 7233 7259 7267
subst 7232 7233 1585 7254 7268
+ 1672 6913
+ 7230 222
= 7270 7271
+ 7032 6913
+ 7230 11
= 7273 7274
all 7275
spec 7043 1667 7044
spec 7276 57 7277
spec 7272 57 7278
subst 7229 7231 1585 7269 7279
+ 1672 0
= 3164 7281
refl 3164
law 7283
subst 7282 1703 1703 5174 7284
= 3164 6939
subst 7286 1672 1672 5511 7284
subst 7229 3164 3164 7285 7287
subst 7229 3164 1585 7280 7288
mp 3165 7228 7289
intro 7290
= 3162 0
* 1049 3160
+ 7293 3487
= 7294 0
+ 1575 3487
= 7296 7013
refl 7296
law 7298
subst 7297 3487 57 3491 7299
= 7294 6960
= 7293 1063
refl 7293
law 7303
subst 7302 3160 1568 3284 7304
refl 7294
law 7306
subst 7301 7293 1575 7305 7307
subst 7295 7296 2175 7300 7308
subst 7295 2175 2175 7011 7309
+ 1661 6971
+ 7293 222
= 7311 7312
+ 1655 8
+ 7314 6971
+ 7293 11
= 7315 7316
all 7317
+ 7314 1053
+ 1650 20
* 1049 7320
+ 7321 11
= 7319 7322
all 7323
all 7324
spec 1061 1650 3284
spec 7325 1661 7326
spec 7318 57 7327
spec 7313 1 7328
subst 7292 7294 2175 7310 7329
+ 1661 0
= 3162 7331
refl 3162
law 7333
subst 7332 1667 1667 5159 7334
= 3162 6997
subst 7336 1661 1661 5144 7334
subst 7292 3162 3162 7335 7337
subst 7292 3162 2175 7330 7338
mp 3163 7291 7339
intro 7340
= 3160 0
* 1049 3158
+ 7343 1069
= 7344 0
+ 1564 1049
= 7346 0
* 1049 1561
+ 7348 1
= 7349 0
= 0 1568
refl 1568
law 7352
subst 7351 1568 1568 7353 7353
+ 1567 0
= 1568 7355
subst 7356 1 1 3709 7353
= 7349 2
= 7348 1063
refl 7348
law 7360
subst 7359 1561 1562 3284 7361
refl 7349
law 7363
subst 7358 7348 1567 7362 7364
subst 7350 1568 1568 7357 7365
subst 7350 1568 1568 7354 7366
spec 1067 1559 3284
subst 7347 7349 1568 7367 7368
+ 1564 1069
+ 1564 0
= 7370 7371
refl 7370
law 7373
subst 7372 1069 1049 6898 7374
= 7344 6902
= 7343 1063
refl 7343
law 7378
subst 7377 3158 1559 3284 7379
refl 7344
law 7381
subst 7376 7343 1564 7380 7382
subst 7345 7370 7346 7375 7383
subst 7345 7346 1568 7369 7384
+ 1650 7028
+ 7343 222
= 7386 7387
+ 1644 8
+ 7389 7028
+ 7343 11
= 7390 7391
all 7392
+ 7389 1053
+ 1330 20
* 1049 7395
+ 7396 11
= 7394 7397
all 7398
all 7399
spec 1061 1330 3284
spec 7400 1650 7401
spec 7393 57 7402
spec 7388 57 7403
subst 7342 7344 1568 7385 7404
+ 1650 0
= 3160 7406
refl 3160
law 7408
subst 7407 1661 1661 5144 7409
= 3160 7053
subst 7411 1650 1650 5129 7409
subst 7342 3160 3160 7410 7412
subst 7342 3160 1568 7405 7413
mp 3161 7341 7414
intro 7415
= 3158 0
* 1049 3156
+ 7418 1069
= 7419 0
+ 1735 1049
= 7421 0
* 1049 1718
+ 7423 1
= 7424 0
= 0 1559
refl 1559
law 7427
subst 7426 1559 1559 7428 7428
+ 1558 0
= 1559 7430
subst 7431 1 1 3709 7428
= 7424 2
= 7423 1063
refl 7423
law 7435
subst 7434 1718 1553 3284 7436
refl 7424
law 7438
subst 7433 7423 1558 7437 7439
subst 7425 1559 1559 7432 7440
subst 7425 1559 1559 7429 7441
spec 1067 1146 3284
subst 7422 7424 1559 7442 7443
+ 1735 1069
+ 1735 0
= 7445 7446
refl 7445
law 7448
subst 7447 1069 1049 6898 7449
= 7419 6902
= 7418 1063
refl 7418
law 7453
subst 7452 3156 1146 3284 7454
refl 7419
law 7456
subst 7451 7418 1735 7455 7457
subst 7420 7445 7421 7450 7458
subst 7420 7421 1559 7444 7459
+ 1644 0
+ 1330 7461
+ 7418 222
= 7462 7463
+ 1090 8
+ 7465 7461
+ 7418 11
= 7466 7467
all 7468
+ 7465 1053
+ 1085 20
* 1049 7471
+ 7472 11
= 7470 7473
all 7474
all 7475
spec 1061 1085 3284
spec 7476 1330 7477
spec 7469 57 7478
spec 7464 57 7479
subst 7417 7419 1559 7460 7480
+ 1330 0
= 3158 7482
refl 3158
law 7484
subst 7483 1650 1650 5129 7485
+ 0 1650
= 3158 7487
subst 7488 1330 1330 5114 7485
subst 7417 3158 3158 7486 7489
subst 7417 3158 1559 7481 7490
mp 3159 7416 7491
intro 7492
= 3156 0
* 1049 1367
+ 7495 6652
= 7496 0
= 0 1146
refl 1146
law 7499
subst 7498 1146 1146 7500 7500
+ 1109 6652
+ 1109 0
= 7502 7503
refl 7502
law 7505
subst 7504 6652 57 6653 7506
= 7496 6827
= 7495 1063
refl 7495
law 7510
subst 7509 1367 1106 3284 7511
refl 7496
law 7513
subst 7508 7495 1109 7512 7514
subst 7497 7502 1146 7507 7515
subst 7497 1146 1146 7501 7516
+ 1090 0
+ 1085 7518
+ 7495 5
= 7519 7520
+ 1084 8
+ 7522 7518
+ 7495 11
= 7523 7524
all 7525
+ 7522 1053
+ 1071 20
* 1049 7528
+ 7529 11
= 7527 7530
all 7531
all 7532
spec 1061 1071 3284
spec 7533 1085 7534
spec 7526 1 7535
spec 7521 57 7536
subst 7494 7496 1146 7517 7537
= 3156 4518
refl 3156
law 7540
subst 7539 1330 1330 5114 7541
+ 0 1330
= 3156 7543
subst 7544 1085 1085 4550 7541
subst 7494 3156 3156 7542 7545
subst 7494 3156 1146 7538 7546
mp 3157 7493 7547
intro 7548
= 3153 0
+ 3151 7061
= 7551 0
* 1049 5046
+ 7553 6652
= 7554 0
= 0 3154
subst 7556 3154 3154 5204 5204
+ 3150 6652
= 7558 7146
refl 7558
law 7560
subst 7559 6652 57 6653 7561
= 7554 6827
= 7553 1063
refl 7553
law 7565
subst 7564 5046 1709 5047 7566
refl 7554
law 7568
subst 7563 7553 3150 7567 7569
subst 7555 7558 3154 7562 7570
subst 7555 3154 3154 7557 7571
+ 7060 0
+ 3151 7573
+ 7553 5
= 7574 7575
+ 3150 8
+ 7577 7573
+ 7553 11
= 7578 7579
all 7580
+ 7577 1053
+ 1709 20
* 1049 7583
+ 7584 11
= 7582 7585
all 7586
all 7587
spec 1061 1709 3284
spec 7588 1 7589
spec 7581 1 7590
spec 7576 57 7591
subst 7552 7554 3154 7572 7592
subst 5038 57 7061 7126 5040
= 3153 1046
refl 3151
law 7596
subst 7595 3151 3151 7597 5040
subst 7550 3153 7551 7594 7598
subst 7550 7551 3154 7593 7599
mp 3155 7549 7600
intro 7601
= 3149 0
* 1049 1711
* 1071 1
+ 7604 7605
= 7606 0
= 3151 0
+ 3151 1
spec 3 3151 3284
= 7609 5037
refl 7609
law 7612
subst 7611 1 1 3709 7613
= 3151 2
= 0 3151
spec 3 3150 3284
subst 7616 3151 3150 7617 7597
subst 7615 3150 3151 7618 7597
subst 7608 7609 7609 7614 7619
subst 7608 7609 3151 7610 7620
+ 3150 7605
= 7622 7146
spec 52 1071 3284
refl 7622
law 7625
subst 7623 7605 1 7624 7626
+ 0 7605
= 7606 7628
= 7604 1063
refl 7604
law 7631
subst 7630 1711 1709 3284 7632
refl 7606
law 7634
subst 7629 7604 3150 7633 7635
subst 7607 7622 3151 7627 7636
subst 7607 3151 3151 7621 7637
* 1071 6838
+ 7604 3701
= 7639 7640
* 1071 1075
* 1071 8
* 1049 7643
+ 7644 3701
= 7642 7645
all 7646
spec 1081 1071 3284
spec 7647 1703 7648
spec 7641 1 7649
subst 7603 7606 3151 7638 7650
subst 5044 1709 1709 5189 5194
subst 7603 3149 3151 7651 7652
mp 3152 7602 7653
intro 7654
= 3147 0
+ 1714 7061
= 7657 0
+ 1703 1
* 1049 7659
+ 7660 1069
= 7661 0
+ 1708 1049
= 7663 0
* 1049 3145
+ 7665 1
= 7666 0
= 0 1684
subst 7668 1684 1684 7170 7170
+ 1683 0
= 1684 7670
subst 7671 1 1 3709 7170
= 7666 2
= 7665 1063
refl 7665
law 7675
subst 7674 3145 1678 3284 7676
refl 7666
law 7678
subst 7673 7665 1683 7677 7679
subst 7667 1684 1684 7672 7680
subst 7667 1684 1684 7669 7681
spec 1067 1703 3284
subst 7664 7666 1684 7682 7683
+ 1708 1069
= 7685 6838
refl 7685
law 7687
subst 7686 1069 1049 6898 7688
= 7661 6902
= 7660 1063
spec 3 1703 3284
refl 7660
law 7693
subst 7691 7659 1703 7692 7694
refl 7661
law 7696
subst 7690 7660 1708 7695 7697
subst 7662 7685 7663 7689 7698
subst 7662 7663 1684 7684 7699
+ 1714 7573
+ 7660 222
= 7701 7702
+ 6917 7573
+ 7660 11
= 7704 7705
all 7706
spec 6928 1 6929
spec 7707 57 7708
spec 7703 57 7709
subst 7658 7661 1684 7700 7710
= 3147 6934
refl 3147
law 7713
subst 7712 57 7061 7126 7714
= 3147 1046
subst 7716 1714 1714 5224 7714
subst 7656 3147 7657 7715 7717
subst 7656 7657 1684 7711 7718
mp 3148 7655 7719
intro 7720
= 3145 0
+ 1703 7061
= 7723 0
* 1049 5066
+ 7725 1069
= 7726 0
+ 1674 1049
= 7728 0
* 1049 1671
+ 7730 1
= 7731 0
= 0 1678
subst 7733 1678 1678 5526 5526
+ 1677 0
= 1678 7735
subst 7736 1 1 3709 5526
= 7731 2
= 7730 1063
refl 7730
law 7740
subst 7739 1671 1672 3284 7741
refl 7731
law 7743
subst 7738 7730 1677 7742 7744
subst 7732 1678 1678 7737 7745
subst 7732 1678 1678 7734 7746
spec 1067 1667 3284
subst 7729 7731 1678 7747 7748
+ 1674 1069
= 7750 6913
refl 7750
law 7752
subst 7751 1069 1049 6898 7753
= 7726 6902
= 7725 1063
refl 7725
law 7757
subst 7756 5066 1667 5067 7758
refl 7726
law 7760
subst 7755 7725 1674 7759 7761
subst 7727 7750 7728 7754 7762
subst 7727 7728 1678 7749 7763
+ 1703 7573
+ 7725 222
= 7765 7766
+ 6975 7573
+ 7725 11
= 7768 7769
all 7770
spec 6986 1 6987
spec 7771 57 7772
spec 7767 57 7773
subst 7724 7726 1678 7764 7774
= 3145 6992
refl 3145
law 7777
subst 7776 57 7061 7126 7778
= 3145 1046
subst 7780 1703 1703 5174 7778
subst 7722 3145 7723 7779 7781
subst 7722 7723 1678 7775 7782
mp 3146 7721 7783
intro 7784
= 3143 0
* 1049 3141
+ 7787 6652
= 7788 0
+ 1708 6652
= 7790 6838
refl 7790
law 7792
subst 7791 6652 57 6653 7793
= 7788 6827
= 7787 1063
refl 7787
law 7797
subst 7796 3141 1703 3284 7798
refl 7788
law 7800
subst 7795 7787 1708 7799 7801
subst 7789 7790 1714 7794 7802
subst 7789 1714 1714 7068 7803
+ 3129 0
+ 3043 7805
+ 7787 5
= 7806 7807
+ 3042 8
+ 7809 7805
+ 7787 11
= 7810 7811
all 7812
+ 7809 1053
+ 3039 20
* 1049 7815
+ 7816 11
= 7814 7817
all 7818
all 7819
spec 1061 3039 3284
spec 7820 2007 7821
spec 7813 1 7822
spec 7808 57 7823
subst 7786 7788 1714 7804 7824
subst 6178 3133 3133 6260 6265
= 3143 6267
refl 3043
law 7828
subst 7827 3043 3043 7829 6265
subst 7786 3143 3143 7826 7830
subst 7786 3143 1714 7825 7831
mp 3144 7785 7832
intro 7833
= 3141 0
* 1049 3139
+ 7836 3487
= 7837 0
= 0 1703
subst 7839 1703 1703 5174 5174
+ 1674 3487
= 7841 6913
refl 7841
law 7843
subst 7842 3487 57 3491 7844
= 7837 6960
= 7836 1063
refl 7836
law 7848
subst 7847 3139 1667 3284 7849
refl 7837
law 7851
subst 7846 7836 1674 7850 7852
subst 7838 7841 1703 7845 7853
subst 7838 1703 1703 7840 7854
+ 2006 0
+ 3039 7856
+ 7836 222
= 7857 7858
+ 1809 8
+ 7860 7856
+ 7836 11
= 7861 7862
all 7863
+ 7860 1053
+ 1804 20
* 1049 7866
+ 7867 11
= 7865 7868
all 7869
all 7870
spec 1061 1804 3284
spec 7871 2001 7872
spec 7864 57 7873
spec 7859 1 7874
subst 7835 7837 1703 7855 7875
+ 3039 0
= 3141 7877
refl 3141
law 7879
subst 7878 2007 2007 6245 7880
+ 0 2007
= 3141 7882
refl 3039
law 7884
subst 7883 3039 3039 7885 7880
subst 7835 3141 3141 7881 7886
subst 7835 3141 1703 7876 7887
mp 3142 7834 7888
intro 7889
= 3139 0
* 1049 3137
+ 7892 1069
= 7893 0
+ 1663 1049
= 7895 0
* 1049 1660
+ 7897 1
= 7898 0
= 0 1667
subst 7900 1667 1667 5159 5159
= 1667 6971
subst 7902 1 1 3709 5159
= 7898 2
= 7897 1063
refl 7897
law 7906
subst 7905 1660 1661 3284 7907
refl 7898
law 7909
subst 7904 7897 1666 7908 7910
subst 7899 1667 1667 7903 7911
subst 7899 1667 1667 7901 7912
spec 1067 1656 3284
subst 7896 7898 1667 7913 7914
+ 1663 1069
+ 1663 0
= 7916 7917
refl 7916
law 7919
subst 7918 1069 1049 6898 7920
= 7893 6902
= 7892 1063
refl 7892
law 7924
subst 7923 3137 1656 3284 7925
refl 7893
law 7927
subst 7922 7892 1663 7926 7928
subst 7894 7916 7895 7921 7929
subst 7894 7895 1667 7915 7930
+ 1995 0
+ 1804 7932
+ 7892 222
= 7933 7934
+ 1798 8
+ 7936 7932
+ 7892 11
= 7937 7938
all 7939
+ 7936 1053
+ 1793 20
* 1049 7942
+ 7943 11
= 7941 7944
all 7945
all 7946
spec 1061 1793 3284
spec 7947 1992 7948
spec 7940 57 7949
spec 7935 57 7950
subst 7891 7893 1667 7931 7951
+ 1804 0
= 3139 7953
refl 3139
law 7955
subst 7954 2001 2001 6230 7956
+ 0 2001
= 3139 7958
subst 7959 1804 1804 6372 7956
subst 7891 3139 3139 7957 7960
subst 7891 3139 1667 7952 7961
mp 3140 7890 7962
intro 7963
= 3137 0
* 1049 3135
+ 7966 1069
= 7967 0
+ 1652 1049
= 7969 0
* 1049 1649
+ 7971 1
= 7972 0
= 0 1656
refl 1656
law 7975
subst 7974 1656 1656 7976 7976
= 1656 7028
subst 7978 1 1 3709 7976
= 7972 2
= 7971 1063
refl 7971
law 7982
subst 7981 1649 1650 3284 7983
refl 7972
law 7985
subst 7980 7971 1655 7984 7986
subst 7973 1656 1656 7979 7987
subst 7973 1656 1656 7977 7988
spec 1067 1645 3284
subst 7970 7972 1656 7989 7990
+ 1652 1069
+ 1652 0
= 7992 7993
refl 7992
law 7995
subst 7994 1069 1049 6898 7996
= 7967 6902
= 7966 1063
refl 7966
law 8000
subst 7999 3135 1645 3284 8001
refl 7967
law 8003
subst 7998 7966 1652 8002 8004
subst 7968 7992 7969 7997 8005
subst 7968 7969 1656 7991 8006
+ 1552 0
+ 1793 8008
+ 7966 222
= 8009 8010
+ 1787 8
+ 8012 8008
+ 7966 11
= 8013 8014
all 8015
+ 8012 1053
+ 1099 20
* 1049 8018
+ 8019 11
= 8017 8020
all 8021
all 8022
spec 1061 1099 3284
spec 8023 1149 8024
spec 8016 57 8025
spec 8011 57 8026
subst 7965 7967 1656 8007 8027
+ 1793 0
= 3137 8029
refl 3137
law 8031
subst 8030 1992 1992 6215 8032
+ 0 1992
= 3137 8034
subst 8035 1793 1793 6357 8032
subst 7965 3137 3137 8033 8036
subst 7965 3137 1656 8028 8037
mp 3138 7964 8038
intro 8039
= 3135 0
* 1049 1161
+ 8042 1069
= 8043 0
+ 1154 1049
= 8045 0
* 1049 1329
+ 8047 1
= 8048 0
= 0 1645
refl 1645
law 8051
subst 8050 1645 1645 8052 8052
= 1645 7461
subst 8054 1 1 3709 8052
= 8048 2
= 8047 1063
refl 8047
law 8058
subst 8057 1329 1330 3284 8059
refl 8048
law 8061
subst 8056 8047 1644 8060 8062
subst 8049 1645 1645 8055 8063
subst 8049 1645 1645 8053 8064
spec 1067 1091 3284
subst 8046 8048 1645 8065 8066
+ 1154 1069
+ 1154 0
= 8068 8069
refl 8068
law 8071
subst 8070 1069 1049 6898 8072
= 8043 6902
= 8042 1063
refl 8042
law 8076
subst 8075 1161 1091 3284 8077
refl 8043
law 8079
subst 8074 8042 1154 8078 8080
subst 8044 8068 8045 8073 8081
subst 8044 8045 1645 8067 8082
+ 1105 0
+ 1099 8084
+ 8042 222
= 8085 8086
+ 1093 8
+ 8088 8084
+ 8042 11
= 8089 8090
all 8091
+ 8088 1053
+ 1088 20
* 1049 8094
+ 8095 11
= 8093 8096
all 8097
all 8098
spec 1061 1088 3284
spec 8099 1102 8100
spec 8092 57 8101
spec 8087 57 8102
subst 8041 8043 1645 8083 8103
+ 1099 0
= 3135 8105
refl 3135
law 8107
subst 8106 1149 1149 3812 8108
+ 0 1149
= 3135 8110
subst 8111 1099 1099 6342 8108
subst 8041 3135 3135 8109 8112
subst 8041 3135 1645 8104 8113
mp 3136 8040 8114
intro 8115
= 3132 0
+ 3130 7061
= 8118 0
* 1049 6189
+ 8120 6652
= 8121 0
= 0 3133
subst 8123 3133 3133 6260 6260
+ 3129 6652
= 8125 7805
refl 8125
law 8127
subst 8126 6652 57 6653 8128
= 8121 6827
= 8120 1063
refl 8120
law 8132
subst 8131 6189 2007 6190 8133
refl 8121
law 8135
subst 8130 8120 3129 8134 8136
subst 8122 8125 3133 8129 8137
subst 8122 3133 3133 8124 8138
+ 3130 7573
+ 8120 5
= 8140 8141
+ 3129 8
+ 8143 7573
+ 8120 11
= 8144 8145
all 8146
+ 8143 1053
+ 2007 20
* 1049 8149
+ 8150 11
= 8148 8151
all 8152
all 8153
spec 1061 2007 3284
spec 8154 1 8155
spec 8147 1 8156
spec 8142 57 8157
subst 8119 8121 3133 8139 8158
subst 6181 57 7061 7126 6183
= 3132 1046
refl 3130
law 8162
subst 8161 3130 3130 8163 6183
subst 8117 3132 8118 8160 8164
subst 8117 8118 3133 8159 8165
mp 3134 8116 8166
intro 8167
= 3128 0
* 1049 2009
+ 8170 7605
= 8171 0
= 3130 0
+ 3130 1
spec 3 3130 3284
= 8174 6180
refl 8174
law 8177
subst 8176 1 1 3709 8178
= 3130 2
= 0 3130
spec 3 3129 3284
subst 8181 3130 3129 8182 8163
subst 8180 3129 3130 8183 8163
subst 8173 8174 8174 8179 8184
subst 8173 8174 3130 8175 8185
+ 3129 7605
= 8187 7805
refl 8187
law 8189
subst 8188 7605 1 7624 8190
= 8171 7628
= 8170 1063
refl 8170
law 8194
subst 8193 2009 2007 3284 8195
refl 8171
law 8197
subst 8192 8170 3129 8196 8198
subst 8172 8187 3130 8191 8199
subst 8172 3130 3130 8186 8200
* 1071 7856
+ 8170 3701
= 8202 8203
spec 7647 2001 7648
spec 8204 1 8205
subst 8169 8171 3130 8201 8206
subst 6187 2007 2007 6245 6250
subst 8169 3128 3130 8207 8208
mp 3131 8168 8209
intro 8210
* 6041 118
s 8212
= 10 8213
imp 8214 95
all 8215
imp 8216 95
* 0 8213
+ 8218 8
= 133 8219
imp 8220 95
all 8221
imp 8222 95
imp 8223 95
imp 8217 8224
imp 8225 95
imp 8226 95
all 8227
* 1819 118
spec 5337 8229 5350
+ 5441 0
= 8231 20
imp 8232 95
all 8233
imp 8234 95
* 1889 598
s 8236
s 8237
* 8238 133
s 8239
= 10 8240
imp 8241 95
all 8242
imp 8243 95
* 0 8240
+ 8245 8
= 261 8246
imp 8247 95
all 8248
imp 8249 95
imp 8250 95
imp 8244 8251
imp 8252 95
imp 8253 95
all 8254
spec 5391 3000 5404
= 5616 118
imp 8257 95
all 8258
imp 8259 95
* 1780 598
+ 8261 5356
+ 8262 0
= 8263 118
imp 8264 95
all 8265
imp 8266 95
= 5616 8262
imp 8268 95
all 8269
imp 8270 95
* 1780 605
+ 8272 5772
= 5621 8273
imp 8274 95
all 8275
imp 8276 95
+ 8273 0
= 8278 8
imp 8279 95
all 8280
imp 8281 95
imp 8282 5683
imp 8277 8283
* 1780 261
+ 8285 6040
spec 5696 8286 5697
spec 8284 20 8287
= 5441 8286
= 5410 0
imp 8290 5683
spec 116 5441 3284
spec 8291 8286 8292
* 1833 261
* 1833 0
* 1780 0
* 1819 0
+ 8296 8297
= 8295 8298
+ 1780 8
* 8300 0
+ 8296 65
= 8301 8302
all 8303
spec 86 1780 3284
spec 8304 1819 8305
spec 8299 261 8306
= 5410 5465
= 0 1833
= 1833 0
+ 1780 0
= 1833 8311
refl 1833
law 8313
subst 8312 1819 1819 6405 8314
+ 0 1819
= 1833 8316
= 1780 0
+ 1780 1
spec 3 1780 3284
= 8319 8311
refl 8319
law 8322
subst 8321 1 1 3709 8323
= 1780 2
= 1779 0
= 1782 3701
= 1774 0
+ 1769 0
= 1773 8329
refl 1773
law 8331
subst 8330 57 57 3695 8332
= 1774 1046
= 1768 0
= 1771 3701
= 1763 0
+ 1758 0
= 1762 8338
refl 1762
law 8340
subst 8339 57 57 3695 8341
= 1763 1046
= 1757 0
= 1760 3701
= 1752 0
+ 1747 0
= 1751 8347
refl 1751
law 8349
subst 8348 57 57 3695 8350
= 1752 1046
= 1746 0
= 1749 3701
= 1741 0
+ 1736 0
= 1740 8356
refl 1740
law 8358
subst 8357 57 57 3695 8359
= 1741 1046
= 1735 0
= 1738 3701
= 1146 0
+ 1110 0
= 1145 8365
refl 1145
law 8367
subst 8366 57 57 3695 8368
= 1146 1046
= 1109 0
= 1116 3701
= 1106 0
+ 1106 1
spec 3 1106 3284
= 8374 3768
refl 8374
law 8377
subst 8376 1 1 3709 8378
= 1106 2
refl 1106
law 8381
subst 8380 1105 1106 3810 8382
subst 8373 8374 8374 8379 8383
subst 8373 8374 1106 8375 8384
refl 1116
law 8386
subst 8372 1106 1106 8385 8387
* 0 1106
= 1109 8389
refl 1109
law 8391
subst 8390 1049 1071 3284 8392
subst 8371 1116 1116 8388 8393
subst 8371 1116 1110 3284 8394
subst 8370 1109 1110 8395 7500
subst 8364 1145 1145 8369 8396
subst 8364 1145 1146 3284 8397
refl 1738
law 8399
subst 8363 1146 1146 8398 8400
* 0 1146
= 1735 8402
refl 1735
law 8404
subst 8403 1049 1071 3284 8405
subst 8362 1738 1738 8401 8406
subst 8362 1738 1736 3284 8407
refl 1741
law 8409
subst 8361 1735 1736 8408 8410
subst 8355 1740 1740 8360 8411
subst 8355 1740 1741 3284 8412
refl 1749
law 8414
subst 8354 1741 1741 8413 8415
* 0 1741
= 1746 8417
refl 1746
law 8419
subst 8418 1049 1071 3284 8420
subst 8353 1749 1749 8416 8421
subst 8353 1749 1747 3284 8422
refl 1752
law 8424
subst 8352 1746 1747 8423 8425
subst 8346 1751 1751 8351 8426
subst 8346 1751 1752 3284 8427
refl 1760
law 8429
subst 8345 1752 1752 8428 8430
* 0 1752
= 1757 8432
refl 1757
law 8434
subst 8433 1049 1071 3284 8435
subst 8344 1760 1760 8431 8436
subst 8344 1760 1758 3284 8437
refl 1763
law 8439
subst 8343 1757 1758 8438 8440
subst 8337 1762 1762 8342 8441
subst 8337 1762 1763 3284 8442
refl 1771
law 8444
subst 8336 1763 1763 8443 8445
* 0 1763
= 1768 8447
refl 1768
law 8449
subst 8448 1049 1071 3284 8450
subst 8335 1771 1771 8446 8451
subst 8335 1771 1769 3284 8452
refl 1774
law 8454
subst 8334 1768 1769 8453 8455
subst 8328 1773 1773 8333 8456
subst 8328 1773 1774 3284 8457
refl 1782
law 8459
subst 8327 1774 1774 8458 8460
* 0 1774
= 1779 8462
refl 1779
law 8464
subst 8463 1049 1071 3284 8465
subst 8326 1782 1782 8461 8466
subst 8326 1782 1780 3284 8467
refl 1780
law 8469
subst 8325 1779 1780 8468 8470
subst 8318 8319 8319 8324 8471
subst 8318 8319 1780 8320 8472
subst 8317 1780 1780 8473 8314
subst 8310 1833 1833 8315 8474
subst 8310 1833 1698 3284 8475
subst 8309 1833 1698 8476 8314
subst 5476 1698 1833 8477 5559
refl 5441
law 8479
subst 8308 1698 1833 8478 8480
subst 8290 8294 8286 8307 8481
mp 8289 8293 8482
mp 8271 8288 8483
+ 20 5356
+ 8485 0
= 8486 118
imp 8487 95
all 8488
imp 8489 95
= 8263 8485
imp 8491 95
all 8492
imp 8493 95
+ 118 5772
= 8278 8495
imp 8496 95
all 8497
imp 8498 95
+ 8495 0
= 8500 8
imp 8501 95
all 8502
imp 8503 95
imp 8504 8282
imp 8499 8505
* 1780 776
+ 8507 5813
+ 8508 0
= 8509 20
imp 8510 95
all 8511
imp 8512 95
= 8509 8
imp 8514 95
all 8515
imp 8516 95
imp 114 8517
imp 8513 8518
all 8519
+ 8 6040
spec 131 8286 3284
spec 8520 8521 8522
spec 8506 20 8523
+ 5356 0
= 8525 5356
imp 8526 95
all 8527
imp 8528 95
+ 8261 0
= 8530 20
imp 8531 95
all 8532
imp 8533 95
+ 8272 0
= 8535 118
imp 8536 95
all 8537
imp 8538 95
+ 5772 0
= 8540 8
imp 8541 95
all 8542
imp 8543 95
= 8278 141
imp 8545 95
all 8546
imp 8547 95
imp 8544 8548
imp 8539 8549
+ 8507 0
= 8551 133
imp 8552 95
all 8553
imp 8554 95
+ 8507 20
+ 8556 0
= 8557 5644
imp 8558 95
all 8559
imp 8560 95
imp 114 8561
imp 8555 8562
all 8563
* 1780 809
+ 8565 0
= 8566 118
imp 8567 95
all 8568
imp 8569 95
+ 8565 20
+ 8571 0
= 8572 141
imp 8573 95
all 8574
imp 8575 95
imp 114 8576
imp 8570 8577
all 8578
all 8579
spec 150 8285 3284
spec 8580 8 8581
spec 8564 6040 8582
spec 8550 6040 8583
= 8530 8
imp 8585 95
all 8586
imp 8587 95
= 8535 20
imp 8589 95
all 8590
imp 8591 95
= 8535 8
imp 8593 95
all 8594
imp 8595 95
imp 114 8596
imp 8592 8597
= 8551 20
imp 8599 95
all 8600
imp 8601 95
= 8551 8
imp 8603 95
all 8604
imp 8605 95
imp 114 8606
imp 8602 8607
all 8608
spec 131 8285 3284
spec 8609 0 8610
spec 8598 8 8611
* 1889 605
s 8613
s 8614
* 8615 261
s 8616
= 10 8617
imp 8618 95
all 8619
imp 8620 95
* 0 8617
+ 8622 8
= 598 8623
imp 8624 95
all 8625
imp 8626 95
imp 8627 95
imp 8621 8628
imp 8629 95
imp 8630 8596
imp 5771 8631
imp 4672 8632
* 1889 776
s 8634
s 8635
* 8636 20
s 8637
= 10 8638
imp 8639 95
all 8640
imp 8641 95
* 0 8638
+ 8643 8
= 605 8644
imp 8645 95
all 8646
imp 8647 95
imp 8648 95
imp 8642 8649
imp 8650 95
imp 8651 8606
imp 5812 8652
imp 4718 8653
all 8654
* 1889 809
s 8656
s 8657
* 8658 20
s 8659
= 10 8660
imp 8661 95
all 8662
imp 8663 95
* 0 8660
+ 8665 8
= 118 8666
imp 8667 95
all 8668
imp 8669 95
imp 8670 95
imp 8664 8671
imp 8672 95
= 8566 8
imp 8674 95
all 8675
imp 8676 95
imp 8673 8677
imp 5863 8678
imp 5838 8679
all 8680
all 8681
spec 3028 261 3284
spec 8682 133 8683
spec 8655 118 8684
spec 8633 0 8685
mp 4407 8686 3284
mp 5735 8687 3284
mp 8253 8688 3284
mp 8588 8612 8689
* 5357 133
s 8691
= 175 8692
imp 8693 95
all 8694
imp 8695 95
* 0 8692
+ 8697 20
= 261 8698
imp 8699 95
all 8700
imp 8701 95
imp 8702 95
imp 8696 8703
imp 8704 95
= 8525 4114
imp 8706 95
all 8707
imp 8708 95
+ 8237 0
= 8710 5356
imp 8711 95
all 8712
imp 8713 95
+ 8614 0
= 8715 5772
imp 8716 95
all 8717
imp 8718 95
= 8540 2193
imp 8720 95
all 8721
imp 8722 95
= 175 8617
imp 8724 95
all 8725
imp 8726 95
+ 8622 20
= 598 8728
imp 8729 95
all 8730
imp 8731 95
imp 8732 95
imp 8727 8733
imp 8734 95
* 5773 261
s 8736
= 10 8737
imp 8738 95
all 8739
imp 8740 95
* 0 8737
+ 8742 8
= 598 8743
imp 8744 95
all 8745
imp 8746 95
imp 8747 95
imp 8741 8748
imp 8749 95
imp 8750 114
imp 8735 8751
imp 8723 8752
imp 8719 8753
+ 8635 0
= 8755 5813
imp 8756 95
all 8757
imp 8758 95
+ 5813 0
= 8760 4024
imp 8761 95
all 8762
imp 8763 95
* 8636 598
s 8765
= 175 8766
imp 8767 95
all 8768
imp 8769 95
* 0 8766
+ 8771 20
= 605 8772
imp 8773 95
all 8774
imp 8775 95
imp 8776 95
imp 8770 8777
imp 8778 95
* 5814 598
s 8780
= 10 8781
imp 8782 95
all 8783
imp 8784 95
* 0 8781
+ 8786 8
= 605 8787
imp 8788 95
all 8789
imp 8790 95
imp 8791 95
imp 8785 8792
imp 8793 95
imp 8794 114
imp 8779 8795
imp 8764 8796
imp 8759 8797
all 8798
= 119 5864
imp 8800 95
all 8801
imp 8802 95
+ 5864 0
= 8804 4090
imp 8805 95
all 8806
imp 8807 95
* 5865 605
s 8809
= 10 8810
imp 8811 95
all 8812
imp 8813 95
* 0 8810
+ 8815 8
= 776 8816
imp 8817 95
all 8818
imp 8819 95
imp 8820 95
imp 8814 8821
imp 8822 95
imp 8823 114
imp 5714 8824
imp 8808 8825
imp 8803 8826
all 8827
all 8828
* 1889 261
s 8830
spec 6063 6040 6115
spec 8829 8831 8832
spec 8799 0 8833
spec 8754 8 8834
s 1889
+ 8836 0
= 8837 1819
imp 8838 95
all 8839
imp 8840 95
* 1819 8
= 8715 8842
imp 8843 95
all 8844
imp 8845 95
imp 6134 8846
imp 4672 8847
imp 8841 8848
* 1889 20
s 8850
+ 8851 0
= 8852 8842
imp 8853 95
all 8854
imp 8855 95
imp 114 8856
imp 260 8857
imp 8841 8858
all 8859
= 8837 118
imp 8861 95
all 8862
imp 8863 95
= 8852 154
imp 8865 95
all 8866
imp 8867 95
imp 114 8868
imp 260 8869
imp 8864 8870
all 8871
all 8872
spec 1143 1889 3284
spec 8873 1819 8874
spec 8860 261 8875
spec 8849 261 8876
+ 8836 2810
= 8878 1819
spec 8839 2810 3284
= 8878 0
= 0 1819
subst 8882 1819 1819 6405 6402
+ 2922 0
= 3036 8884
= 2810 0
+ 1744 0
= 2809 8887
refl 2809
law 8889
subst 8888 57 57 3695 8890
= 2810 1046
= 1743 0
= 1936 3701
= 1736 0
+ 1736 1
spec 3 1736 3284
= 8896 8356
refl 8896
law 8899
subst 8898 1 1 3709 8900
= 1736 2
refl 1736
law 8903
subst 8902 1735 1736 8408 8904
subst 8895 8896 8896 8901 8905
subst 8895 8896 1736 8897 8906
refl 1936
law 8908
subst 8894 1736 1736 8907 8909
* 0 1736
= 1743 8911
refl 1743
law 8913
subst 8912 1049 1071 3284 8914
subst 8893 1936 1936 8910 8915
subst 8893 1936 1744 3284 8916
refl 2810
law 8918
subst 8892 1743 1744 8917 8919
subst 8886 2809 2809 8891 8920
subst 8886 2809 2810 3284 8921
refl 3036
law 8923
subst 8885 2810 2810 8922 8924
+ 0 2810
= 8878 8926
= 8836 0
spec 1047 1889 3284
subst 8928 2920 2922 3284 8929
= 8836 199
= 1889 0
+ 1884 0
= 1888 8933
refl 1888
law 8935
subst 8934 57 57 3695 8936
= 1889 1046
= 1883 0
= 1886 3701
= 1878 0
+ 1873 0
= 1877 8942
refl 1877
law 8944
subst 8943 57 57 3695 8945
= 1878 1046
= 1872 0
= 1875 3701
= 1867 0
+ 1864 0
= 1866 8951
refl 1866
law 8953
subst 8952 57 57 3695 8954
= 1867 1046
= 1863 0
= 1862 3701
= 1155 0
+ 1155 1
spec 3 1155 3284
+ 1155 0
= 8960 8962
refl 8960
law 8964
subst 8963 1 1 3709 8965
= 1155 2
= 1154 0
= 1159 3701
= 1091 0
+ 1091 1
spec 3 1091 3284
= 8971 5095
refl 8971
law 8974
subst 8973 1 1 3709 8975
= 1091 2
refl 1091
law 8978
subst 8977 1090 1091 5112 8979
subst 8970 8971 8971 8976 8980
subst 8970 8971 1091 8972 8981
refl 1159
law 8983
subst 8969 1091 1091 8982 8984
* 0 1091
= 1154 8986
refl 1154
law 8988
subst 8987 1049 1071 3284 8989
subst 8968 1159 1159 8985 8990
subst 8968 1159 1155 3284 8991
refl 1155
law 8993
subst 8967 1154 1155 8992 8994
subst 8959 8960 8960 8966 8995
subst 8959 8960 1155 8961 8996
refl 1862
law 8998
subst 8958 1155 1155 8997 8999
* 0 1155
= 1863 9001
refl 1863
law 9003
subst 9002 1049 1071 3284 9004
subst 8957 1862 1862 9000 9005
subst 8957 1862 1864 3284 9006
refl 1867
law 9008
subst 8956 1863 1864 9007 9009
subst 8950 1866 1866 8955 9010
subst 8950 1866 1867 3284 9011
refl 1875
law 9013
subst 8949 1867 1867 9012 9014
* 0 1867
= 1872 9016
refl 1872
law 9018
subst 9017 1049 1071 3284 9019
subst 8948 1875 1875 9015 9020
subst 8948 1875 1873 3284 9021
refl 1878
law 9023
subst 8947 1872 1873 9022 9024
subst 8941 1877 1877 8946 9025
subst 8941 1877 1878 3284 9026
refl 1886
law 9028
subst 8940 1878 1878 9027 9029
* 0 1878
= 1883 9031
refl 1883
law 9033
subst 9032 1049 1071 3284 9034
subst 8939 1886 1886 9030 9035
subst 8939 1886 1884 3284 9036
refl 1889
law 9038
subst 8938 1883 1884 9037 9039
subst 8932 1888 1888 8937 9040
subst 8932 1888 1889 3284 9041
refl 8836
law 9043
subst 8931 1889 1889 9042 9044
subst 8928 8836 2922 8930 9045
refl 8878
law 9047
subst 8927 8836 2922 9046 9048
subst 8881 3036 3036 8925 9049
subst 8881 3036 1819 3284 9050
subst 8881 1819 1819 8883 9051
mp 8879 8880 9052
intro 9053
mp 8841 8877 9054
mp 4407 9055 3284
mp 6123 9056 6420
mp 8714 8835 9057
= 5918 4114
imp 9059 95
all 9060
imp 9061 95
= 8525 5357
imp 9063 95
all 9064
imp 9065 95
= 8540 5773
imp 9067 95
all 9068
imp 9069 95
= 5923 8
imp 9071 95
all 9072
imp 9073 95
imp 9074 8544
imp 9070 9075
= 8760 20
imp 9077 95
all 9078
imp 9079 95
= 8760 8
imp 9081 95
all 9082
imp 9083 95
imp 114 9084
imp 9080 9085
all 9086
spec 131 6040 3284
spec 9087 6041 9088
spec 9076 4048 9089
spec 108 6040 3284
mp 9066 9090 9091
= 6125 1596
imp 9093 95
all 9094
imp 9095 95
= 5923 3972
imp 9097 95
all 9098
imp 9099 95
imp 6134 9100
imp 4672 9101
imp 9096 9102
= 6145 3972
imp 9104 95
all 9105
imp 9106 95
imp 114 9107
imp 260 9108
imp 9096 9109
all 9110
spec 6166 1596 6167
spec 9111 261 9112
spec 9103 261 9113
+ 6124 3061
= 9115 1596
spec 9094 3061 3284
= 9115 0
= 3075 6177
= 3061 0
+ 3056 0
= 3060 9121
refl 3060
law 9123
subst 9122 57 57 3695 9124
= 3061 1046
= 3055 0
= 3058 3701
= 3050 0
+ 3047 0
= 3049 9130
refl 3049
law 9132
subst 9131 57 57 3695 9133
= 3050 1046
= 3046 0
= 3045 3701
= 1816 0
+ 1816 1
spec 3 1816 3284
= 9139 6274
refl 9139
law 9142
subst 9141 1 1 3709 9143
= 1816 2
refl 1816
law 9146
subst 9145 1815 1816 6400 9147
subst 9138 9139 9139 9144 9148
subst 9138 9139 1816 9140 9149
refl 3045
law 9151
subst 9137 1816 1816 9150 9152
* 0 1816
= 3046 9154
refl 3046
law 9156
subst 9155 1049 1071 3284 9157
subst 9136 3045 3045 9153 9158
subst 9136 3045 3047 3284 9159
refl 3050
law 9161
subst 9135 3046 3047 9160 9162
subst 9129 3049 3049 9134 9163
subst 9129 3049 3050 3284 9164
refl 3058
law 9166
subst 9128 3050 3050 9165 9167
* 0 3050
= 3055 9169
refl 3055
law 9171
subst 9170 1049 1071 3284 9172
subst 9127 3058 3058 9168 9173
subst 9127 3058 3056 3284 9174
refl 3061
law 9176
subst 9126 3055 3056 9175 9177
subst 9120 3060 3060 9125 9178
subst 9120 3060 3061 3284 9179
refl 3075
law 9181
subst 9119 3061 3061 9180 9182
+ 0 3061
= 9115 9184
refl 9115
law 9186
subst 9185 6124 3043 6409 9187
subst 9118 3075 3075 9183 9188
subst 9118 3075 1596 3284 9189
subst 9118 1596 1596 3921 9190
mp 9116 9117 9191
intro 9192
mp 9096 9114 9193
mp 4407 9194 3284
mp 6123 9195 6420
mp 9062 9092 9196
mp 8709 9058 9197
mp 8253 9198 3284
mp 8705 9199 3284
mp 210 8690 9200
mp 8534 8584 9201
spec 98 6040 3284
mp 8529 9202 9203
mp 8494 8524 9204
= 8521 20
= 8485 0
imp 9207 8504
spec 116 8521 3284
spec 9208 20 9209
= 222 5356
imp 9211 95
all 9212
imp 9213 95
* 5356 0
= 9215 4114
imp 9216 95
all 9217
imp 9218 95
imp 9219 95
imp 9214 9220
imp 9221 95
= 20 8521
imp 9222 9223
imp 9222 95
imp 9225 40
imp 9226 95
imp 9224 9227
= 751 5360
imp 9229 95
all 9230
imp 9231 95
+ 5365 118
= 261 9233
imp 9234 95
all 9235
imp 9236 95
imp 9237 95
imp 9232 9238
imp 9239 95
= 5923 2193
imp 9241 95
all 9242
imp 9243 95
= 751 8737
imp 9245 95
all 9246
imp 9247 95
+ 8742 118
= 598 9249
imp 9250 95
all 9251
imp 9252 95
imp 9253 95
imp 9248 9254
imp 9255 95
= 222 5772
imp 9257 95
all 9258
imp 9259 95
* 5772 0
= 9261 2193
imp 9262 95
all 9263
imp 9264 95
imp 9265 95
imp 9260 9266
imp 9267 95
= 0 8485
imp 9268 9269
imp 9268 95
imp 9271 6555
imp 9272 95
imp 9270 9273
imp 9274 95
imp 5789 9275
imp 9256 9276
imp 9244 9277
= 5963 4024
imp 9279 95
all 9280
imp 9281 95
= 175 8781
imp 9283 95
all 9284
imp 9285 95
+ 8786 20
= 605 9287
imp 9288 95
all 9289
imp 9290 95
imp 9291 95
imp 9286 9292
imp 9293 95
= 10 5974
imp 9295 95
all 9296
imp 9297 95
+ 5979 8
= 605 9299
imp 9300 95
all 9301
imp 9302 95
imp 9303 95
imp 9298 9304
imp 9305 95
= 222 5813
imp 9307 95
all 9308
imp 9309 95
* 5813 0
= 9311 4024
imp 9312 95
all 9313
imp 9314 95
imp 9315 95
imp 9310 9316
imp 9317 95
+ 8 5772
= 0 9319
imp 9318 9320
imp 9318 95
imp 9322 1017
imp 9323 95
imp 9321 9324
imp 9325 95
imp 9306 9326
imp 9294 9327
imp 9282 9328
all 9329
spec 5734 6040 3284
spec 9330 8 9331
spec 9278 20 9332
mp 9062 9333 9196
mp 8705 9334 3284
mp 9240 9335 3284
mp 9224 3284 3284
intro 9337
intro 9338
mp 9228 9336 9339
intro 9340
dne 9341
= 222 1819
imp 9343 95
all 9344
imp 9345 95
= 222 8842
imp 9347 95
all 9348
imp 9349 95
imp 331 9350
imp 9346 9351
spec 338 1819 3284
spec 9352 261 9353
spec 9344 1816 3284
= 3077 0
= 3077 222
refl 3077
law 9358
subst 9357 1816 1816 9150 9359
+ 0 1816
= 3077 9361
subst 9362 57 57 6658 9359
subst 9356 3077 3077 9360 9363
subst 9356 3077 1819 3284 9364
subst 9356 1819 1819 8883 9365
mp 3078 9355 9366
intro 9367
mp 9346 9354 9368
mp 4407 9369 3284
mp 9214 3284 9370
* 6040 1088
= 9372 4048
spec 9217 1088 3284
* 5356 1088
= 9375 0
* 261 1088
* 1819 9377
* 598 1088
* 1819 9379
= 9380 0
* 1088 261
* 1819 9382
* 1088 598
* 1819 9384
= 9385 0
* 3095 261
* 3095 598
= 9388 5465
= 3095 0
= 3095 8297
refl 3095
law 9392
subst 9391 1088 1088 6330 9393
= 3095 6334
subst 9395 1819 1819 6405 9393
subst 9390 3095 3095 9394 9396
subst 9390 3095 1596 3284 9397
subst 9390 1596 1596 3921 9398
refl 9387
law 9400
subst 9389 3095 1596 9399 9401
= 0 9388
* 3095 0
* 1088 0
* 1819 9405
= 9404 9406
* 8842 0
* 1819 65
= 9408 9409
all 9410
spec 92 1819 3284
spec 9411 1088 9412
spec 9407 261 9413
subst 9403 9387 9383 9414 9401
subst 9386 9387 4048 9402 9415
= 9380 8297
spec 6715 1088 6716
refl 9378
law 9419
subst 9417 9377 9382 9418 9420
subst 9381 9383 4048 9416 9421
* 1819 6714
= 9215 9423
spec 9411 261 9412
spec 9424 1088 9425
subst 9376 9378 4048 9422 9426
mp 9373 9374 9427
intro 9428
mp 9219 9371 9429
intro 9430
mp 9222 9342 9431
subst 6479 20 8521 9432 6733
mp 9206 9210 9433
mp 8490 9205 9434
mp 8267 8484 9435
mp 8260 3284 9436
intro 9437
gen 9438
mp 8255 8256 9439
intro 9440
dne 9441
mp 8235 3284 9442
intro 9443
gen 9444
mp 8228 8230 9445
intro 9446
dne 9447
intro 9448
intro 9449
intro 9450
gen 9451
gen 9452
gen 9453
gen 9454
mp 3127 8211 9455
intro 9456
* 1049 3079
* 1819 57
+ 9458 9459
= 9460 0
+ 3091 1819
= 9462 0
+ 3092 0
= 3093 9464
refl 3093
law 9466
subst 9465 1819 1819 6402 9467
= 9462 8316
= 0 3092
spec 3 3091 3284
refl 3092
law 9472
subst 9470 3092 3091 9471 9473
refl 9462
law 9475
subst 9469 3091 3092 9474 9476
subst 9463 3093 3093 9468 9477
subst 9463 3093 1596 3284 9478
+ 3091 9459
+ 3091 0
= 9480 9481
spec 59 1819 3284
refl 9480
law 9484
subst 9482 9459 1819 9483 9485
+ 0 9459
= 9460 9487
= 9458 1063
refl 9458
law 9490
subst 9489 3079 2744 3284 9491
refl 9460
law 9493
subst 9488 9458 3091 9492 9494
subst 9461 9480 9462 9486 9495
subst 9461 9462 1596 9479 9496
+ 1084 0
* 1819 9498
+ 9458 8297
= 9499 9500
* 1819 1075
* 1049 8842
+ 9503 8297
= 9502 9504
all 9505
spec 1081 1819 3284
spec 9506 1071 9507
spec 9501 57 9508
subst 9390 9460 1596 9497 9509
subst 9391 1088 1088 6327 9393
subst 9390 3095 1596 9510 9511
mp 3096 9457 9512
intro 9513
= 3093 0
* 1049 3089
+ 9516 6652
= 9517 0
= 9517 6827
= 9516 1063
refl 9516
law 9521
subst 9520 3089 1589 3284 9522
refl 9517
law 9524
subst 9519 9516 1592 9523 9525
subst 9518 6821 1596 6826 9526
subst 9518 1596 1596 6820 9527
+ 1815 0
+ 3092 9529
+ 9516 5
= 9530 9531
+ 3091 8
+ 9533 9529
+ 9516 11
= 9534 9535
all 9536
+ 9533 1053
+ 2744 20
* 1049 9539
+ 9540 11
= 9538 9541
all 9542
all 9543
spec 1061 2744 3284
spec 9544 1810 9545
spec 9537 1 9546
spec 9532 57 9547
subst 9515 9517 1596 9528 9548
= 3093 8316
subst 9550 3092 3092 9473 9467
subst 9515 3093 3093 9468 9551
subst 9515 3093 1596 9549 9552
mp 3094 9514 9553
intro 9554
= 3089 0
* 1049 3087
+ 9557 7178
= 9558 0
= 9558 7188
= 9557 1063
refl 9557
law 9562
subst 9561 3087 1585 3284 9563
refl 9558
law 9565
subst 9560 9557 1588 9564 9566
subst 9559 7181 1589 7187 9567
subst 9559 1589 1589 6876 9568
+ 1809 0
+ 2744 9570
+ 9557 5
= 9571 9572
+ 2743 8
+ 9574 9570
+ 9557 11
= 9575 9576
all 9577
+ 9574 1053
+ 1819 20
* 1049 9580
+ 9581 11
= 9579 9582
all 9583
all 9584
spec 1061 1819 3284
spec 9585 1804 9586
spec 9578 1 9587
spec 9573 1 9588
subst 9556 9558 1589 9569 9589
+ 2744 0
= 3089 9591
refl 3089
law 9593
subst 9592 1810 1810 6387 9594
+ 0 1810
= 3089 9596
refl 2744
law 9598
subst 9597 2744 2744 9599 9594
subst 9556 3089 3089 9595 9600
subst 9556 3089 1589 9590 9601
mp 3090 9555 9602
intro 9603
= 3087 0
* 1049 3085
+ 9606 1069
= 9607 0
= 9607 6902
= 9606 1063
refl 9606
law 9611
subst 9610 3085 2175 3284 9612
refl 9607
law 9614
subst 9609 9606 2178 9613 9615
subst 9608 7255 7233 7259 9616
subst 9608 7233 1585 7254 9617
+ 1798 0
+ 1819 9619
+ 9606 222
= 9620 9621
+ 1815 8
+ 9623 9619
+ 9606 11
= 9624 9625
all 9626
+ 9623 1053
+ 1810 20
* 1049 9629
+ 9630 11
= 9628 9631
all 9632
all 9633
spec 1061 1810 3284
spec 9634 1793 9635
spec 9627 57 9636
spec 9622 57 9637
subst 9605 9607 1585 9618 9638
+ 1819 0
= 3087 9640
refl 3087
law 9642
subst 9641 1804 1804 6372 9643
+ 0 1804
= 3087 9645
subst 9646 1819 1819 6402 9643
subst 9605 3087 3087 9644 9647
subst 9605 3087 1585 9639 9648
mp 3088 9604 9649
intro 9650
= 3085 0
* 1049 3083
+ 9653 6652
= 9654 0
= 9654 6827
= 9653 1063
refl 9653
law 9658
subst 9657 3083 1568 3284 9659
refl 9654
law 9661
subst 9656 9653 1575 9660 9662
subst 9655 7012 2175 7017 9663
subst 9655 2175 2175 7011 9664
+ 1787 0
+ 1810 9666
+ 9653 5
= 9667 9668
+ 7860 9666
+ 9653 11
= 9670 9671
all 9672
spec 7871 1099 7872
spec 9673 1 9674
spec 9669 57 9675
subst 9652 9654 2175 9665 9676
= 3085 6285
refl 3085
law 9679
subst 9678 1793 1793 6357 9680
+ 0 1793
= 3085 9682
subst 9683 1810 1810 6387 9680
subst 9652 3085 3085 9681 9684
subst 9652 3085 2175 9677 9685
mp 3086 9651 9686
intro 9687
= 3083 0
* 1049 3081
+ 9690 1069
= 9691 0
= 9691 6902
= 9690 1063
refl 9690
law 9695
subst 9694 3081 1559 3284 9696
refl 9691
law 9698
subst 9693 9690 1564 9697 9699
subst 9692 7370 7346 7375 9700
subst 9692 7346 1568 7369 9701
+ 1093 0
+ 1804 9703
+ 9690 222
= 9704 9705
+ 7936 9703
+ 9690 11
= 9707 9708
all 9709
spec 7947 1088 7948
spec 9710 57 9711
spec 9706 57 9712
subst 9689 9691 1568 9702 9713
= 3083 7953
refl 3083
law 9716
subst 9715 1099 1099 6342 9717
+ 0 1099
= 3083 9719
subst 9720 1804 1804 6372 9717
subst 9689 3083 3083 9718 9721
subst 9689 3083 1568 9714 9722
mp 3084 9688 9723
intro 9724
= 3081 0
* 1049 2372
+ 9727 1069
= 9728 0
= 9728 6902
= 9727 1063
refl 9727
law 9732
subst 9731 2372 1146 3284 9733
refl 9728
law 9735
subst 9730 9727 1735 9734 9736
subst 9729 7445 7421 7450 9737
subst 9729 7421 1559 7444 9738
+ 1793 9498
+ 9727 222
= 9740 9741
+ 8012 9498
+ 9727 11
= 9743 9744
all 9745
spec 8023 1071 8024
spec 9746 57 9747
spec 9742 57 9748
subst 9726 9728 1559 9739 9749
= 3081 8029
refl 3081
law 9752
subst 9751 1088 1088 6327 9753
+ 0 1088
= 3081 9755
subst 9756 1793 1793 6357 9753
subst 9726 3081 3081 9754 9757
subst 9726 3081 1559 9750 9758
mp 3082 9725 9759
intro 9760
= 3079 0
* 1049 9459
* 1819 1
+ 9763 9764
= 9765 0
= 2744 0
+ 2744 1
spec 3 2744 3284
= 9768 9591
refl 9768
law 9771
subst 9770 1 1 3709 9772
= 2744 2
= 0 2744
spec 3 2743 3284
subst 9775 2744 2743 9776 9599
subst 9774 2743 2744 9777 9599
subst 9767 9768 9768 9773 9778
subst 9767 9768 2744 9769 9779
+ 2743 9764
+ 2743 0
= 9781 9782
spec 52 1819 3284
refl 9781
law 9785
subst 9783 9764 1 9784 9786
+ 0 9764
= 9765 9788
= 9763 1063
refl 9763
law 9791
subst 9790 9459 1819 9483 9792
refl 9765
law 9794
subst 9789 9763 2743 9793 9795
subst 9766 9781 2744 9787 9796
subst 9766 2744 2744 9780 9797
* 1819 6799
+ 9763 8297
= 9799 9800
spec 9506 57 9507
spec 9801 1 9802
subst 9762 9765 2744 9798 9803
= 3079 8297
refl 3079
law 9806
subst 9805 1071 1071 4535 9807
subst 9762 3079 2744 9804 9808
mp 3080 9761 9809
intro 9810
+ 7061 1816
= 9812 0
+ 1 1810
* 1049 9814
+ 9815 3487
= 9816 0
subst 8882 1819 1819 6402 6402
+ 1815 3487
= 9819 9529
refl 9819
law 9821
subst 9820 3487 57 3491 9822
= 9816 6960
= 9815 1063
spec 6 1810 3284
refl 9815
law 9827
subst 9825 9814 1810 9826 9828
refl 9816
law 9830
subst 9824 9815 1815 9829 9831
subst 9817 9819 1819 9823 9832
subst 9817 1819 1819 9818 9833
+ 7061 9529
+ 9815 222
= 9835 9836
+ 7088 9529
+ 9815 11
= 9838 9839
all 9840
spec 7099 1810 7100
spec 9841 57 9842
spec 9837 1 9843
subst 9813 9816 1819 9834 9844
= 9812 7105
refl 9812
law 9847
subst 9846 1816 1816 9147 9848
subst 9362 57 7061 7126 9359
subst 9356 9812 9812 9849 9850
subst 9356 9812 1819 9845 9851
mp 3078 9811 9852
intro 9853
= 3075 0
* 1049 3073
+ 9856 6652
= 9857 0
= 9857 6827
= 9856 1063
refl 9856
law 9861
subst 9860 3073 1589 3284 9862
refl 9857
law 9864
subst 9859 9856 1592 9863 9865
subst 9858 6821 1596 6826 9866
subst 9858 1596 1596 6820 9867
+ 3055 0
+ 3043 9869
+ 9856 5
= 9870 9871
+ 7809 9869
+ 9856 11
= 9873 9874
all 9875
spec 7820 3050 7821
spec 9876 1 9877
spec 9872 57 9878
subst 9855 9857 1596 9868 9879
subst 9119 3061 3061 9177 9182
= 3075 9184
subst 9882 3043 3043 7829 9182
subst 9855 3075 3075 9881 9883
subst 9855 3075 1596 9880 9884
mp 3076 9854 9885
intro 9886
= 3073 0
* 1049 3071
+ 9889 1069
= 9890 0
= 9890 6902
= 9889 1063
refl 9889
law 9894
subst 9893 3071 2179 3284 9895
refl 9890
law 9897
subst 9892 9889 6869 9896 9898
subst 9891 6892 6870 6901 9899
subst 9891 6870 1589 6891 9900
+ 3046 0
+ 3039 9902
+ 9889 222
= 9903 9904
+ 7860 9902
+ 9889 11
= 9906 9907
all 9908
spec 7871 1816 7872
spec 9909 57 9910
spec 9905 57 9911
subst 9888 9890 1589 9901 9912
= 3073 7877
refl 3073
law 9915
subst 9914 3050 3050 9162 9916
+ 0 3050
= 3073 9918
subst 9919 3039 3039 7885 9916
subst 9888 3073 3073 9917 9920
subst 9888 3073 1589 9913 9921
mp 3074 9887 9922
intro 9923
= 3071 0
* 1049 3069
+ 9926 3487
= 9927 0
= 9927 6960
= 9926 1063
refl 9926
law 9931
subst 9930 3069 2175 3284 9932
refl 9927
law 9934
subst 9929 9926 2178 9933 9935
subst 9928 6954 2179 6959 9936
subst 9928 2179 2179 6953 9937
+ 1804 9529
+ 9926 222
= 9939 9940
+ 7936 9529
+ 9926 11
= 9942 9943
all 9944
spec 7947 1810 7948
spec 9945 57 9946
spec 9941 1 9947
subst 9925 9927 2179 9938 9948
= 3071 7953
refl 3071
law 9951
subst 9950 1816 1816 9147 9952
= 3071 9361
subst 9954 1804 1804 6372 9952
subst 9925 3071 3071 9953 9955
subst 9925 3071 2179 9949 9956
mp 3072 9924 9957
intro 9958
= 3069 0
* 1049 3067
+ 9961 3487
= 9962 0
= 9962 6960
= 9961 1063
refl 9961
law 9966
subst 9965 3067 1568 3284 9967
refl 9962
law 9969
subst 9964 9961 1575 9968 9970
subst 9963 7296 2175 7300 9971
subst 9963 2175 2175 7011 9972
+ 1793 9570
+ 9961 222
= 9974 9975
+ 8012 9570
+ 9961 11
= 9977 9978
all 9979
spec 8023 1804 8024
spec 9980 57 9981
spec 9976 1 9982
subst 9960 9962 2175 9973 9983
= 3069 8029
refl 3069
law 9986
subst 9985 1810 1810 6387 9987
= 3069 9596
subst 9989 1793 1793 6357 9987
subst 9960 3069 3069 9988 9990
subst 9960 3069 2175 9984 9991
mp 3070 9959 9992
intro 9993
= 3067 0
* 1049 3065
+ 9996 1069
= 9997 0
= 9997 6902
= 9996 1063
refl 9996
law 10001
subst 10000 3065 1559 3284 10002
refl 9997
law 10004
subst 9999 9996 1564 10003 10005
subst 9998 7370 7346 7375 10006
subst 9998 7346 1568 7369 10007
+ 1099 9619
+ 9996 222
= 10009 10010
+ 8088 9619
+ 9996 11
= 10012 10013
all 10014
spec 8099 1793 8100
spec 10015 57 10016
spec 10011 57 10017
subst 9995 9997 1568 10008 10018
= 3067 8105
refl 3067
law 10021
subst 10020 1804 1804 6372 10022
= 3067 9645
subst 10024 1099 1099 6342 10022
subst 9995 3067 3067 10023 10025
subst 9995 3067 1568 10019 10026
mp 3068 9994 10027
intro 10028
= 3065 0
* 1049 3063
+ 10031 1069
= 10032 0
= 10032 6902
= 10031 1063
refl 10031
law 10036
subst 10035 3063 1146 3284 10037
refl 10032
law 10039
subst 10034 10031 1735 10038 10040
subst 10033 7445 7421 7450 10041
subst 10033 7421 1559 7444 10042
+ 1088 9666
+ 10031 222
= 10044 10045
+ 7522 9666
+ 10031 11
= 10047 10048
all 10049
spec 7533 1099 7534
spec 10050 57 10051
spec 10046 57 10052
subst 10030 10032 1559 10043 10053
+ 1088 0
= 3065 10055
refl 3065
law 10057
subst 10056 1793 1793 6357 10058
= 3065 9682
subst 10060 1088 1088 6327 10058
subst 10030 3065 3065 10059 10061
subst 10030 3065 1559 10054 10062
mp 3066 10029 10063
intro 10064
= 3063 0
* 1049 1173
+ 10067 6652
= 10068 0
= 10068 6827
= 10067 1063
refl 10067
law 10072
subst 10071 1173 1106 3284 10073
refl 10068
law 10075
subst 10070 10067 1109 10074 10076
subst 10069 7502 1146 7507 10077
subst 10069 1146 1146 7501 10078
+ 1071 9703
+ 10067 5
= 10080 10081
+ 1070 8
+ 10083 9703
+ 10067 11
= 10084 10085
all 10086
+ 10083 1053
+ 57 20
* 1049 10089
+ 10090 11
= 10088 10091
all 10092
all 10093
spec 1061 57 3284
spec 10094 1088 10095
spec 10087 1 10096
spec 10082 57 10097
subst 10066 10068 1146 10079 10098
= 3063 3777
refl 3063
law 10101
subst 10100 1099 1099 6342 10102
= 3063 9719
subst 10104 1071 1071 4535 10102
subst 10066 3063 3063 10103 10105
subst 10066 3063 1146 10099 10106
mp 3064 10065 10107
intro 10108
= 3060 0
+ 3056 7061
= 10111 0
+ 3050 1
* 1049 10113
+ 10114 6652
= 10115 0
= 0 3061
subst 10117 3061 3061 9177 9177
+ 3055 6652
= 10119 9869
refl 10119
law 10121
subst 10120 6652 57 6653 10122
= 10115 6827
= 10114 1063
spec 3 3050 3284
refl 10114
law 10127
subst 10125 10113 3050 10126 10128
refl 10115
law 10130
subst 10124 10114 3055 10129 10131
subst 10116 10119 3061 10123 10132
subst 10116 3061 3061 10118 10133
+ 3056 7573
+ 10114 5
= 10135 10136
+ 3055 8
+ 10138 7573
+ 10114 11
= 10139 10140
all 10141
+ 10138 1053
+ 3050 20
* 1049 10144
+ 10145 11
= 10143 10146
all 10147
all 10148
spec 1061 3050 3284
spec 10149 1 10150
spec 10142 1 10151
spec 10137 57 10152
subst 10112 10115 3061 10134 10153
subst 9122 57 7061 7126 9124
= 3060 1046
refl 3056
law 10157
subst 10156 3056 3056 10158 9124
subst 10110 3060 10111 10155 10159
subst 10110 10111 3061 10154 10160
mp 3062 10109 10161
intro 10162
= 3058 0
* 1049 3045
+ 10165 3784
= 10166 0
+ 3052 1071
= 10168 0
+ 3053 0
= 3054 10170
refl 3054
law 10172
subst 10171 1071 1071 4535 10173
+ 0 1071
= 10168 10175
= 0 3053
spec 3 3052 3284
refl 3053
law 10179
subst 10177 3053 3052 10178 10180
refl 10168
law 10182
subst 10176 3052 3053 10181 10183
subst 10169 3054 3054 10174 10184
subst 10169 3054 3056 3284 10185
+ 3052 3784
+ 3052 0
= 10187 10188
refl 10187
law 10190
subst 10189 3784 1071 3785 10191
+ 0 3784
= 10166 10193
= 10165 1063
refl 10165
law 10196
subst 10195 3045 3047 3284 10197
refl 10166
law 10199
subst 10194 10165 3052 10198 10200
subst 10167 10187 10168 10192 10201
subst 10167 10168 3056 10186 10202
* 1071 9902
+ 10165 3701
= 10204 10205
spec 7647 1816 7648
spec 10206 57 10207
subst 10164 10166 3056 10203 10208
subst 9128 3050 3050 9162 9167
subst 10164 3058 3056 10209 10210
mp 3059 10163 10211
intro 10212
= 3054 0
* 1049 3049
+ 10215 7178
= 10216 0
= 0 3056
subst 10218 3056 3056 10158 10158
+ 3055 7178
= 10220 9869
refl 10220
law 10222
subst 10221 7178 1 7184 10223
= 10216 7188
= 10215 1063
refl 10215
law 10227
subst 10226 3049 3050 3284 10228
refl 10216
law 10230
subst 10225 10215 3055 10229 10231
subst 10217 10220 3056 10224 10232
subst 10217 3056 3056 10219 10233
+ 3053 6799
+ 10215 5
= 10235 10236
+ 3052 8
+ 10238 6799
+ 10215 11
= 10239 10240
all 10241
+ 10238 1053
+ 3047 20
* 1049 10244
+ 10245 11
= 10243 10246
all 10247
all 10248
spec 1061 3047 3284
spec 10249 57 10250
spec 10242 1 10251
spec 10237 1 10252
subst 10214 10216 3056 10234 10253
= 3054 10175
subst 10255 3053 3053 10180 10173
subst 10214 3054 3054 10174 10256
subst 10214 3054 3056 10254 10257
mp 3057 10213 10258
intro 10259
= 3049 0
+ 3047 7061
= 10262 0
* 1049 9139
+ 10264 6652
= 10265 0
= 0 3050
subst 10267 3050 3050 9162 9162
+ 3046 6652
= 10269 9902
refl 10269
law 10271
subst 10270 6652 57 6653 10272
= 10265 6827
= 10264 1063
refl 10264
law 10276
subst 10275 9139 1816 9140 10277
refl 10265
law 10279
subst 10274 10264 3046 10278 10280
subst 10266 10269 3050 10273 10281
subst 10266 3050 3050 10268 10282
+ 3047 7573
+ 10264 5
= 10284 10285
+ 3046 8
+ 10287 7573
+ 10264 11
= 10288 10289
all 10290
+ 10287 1053
+ 1816 20
* 1049 10293
+ 10294 11
= 10292 10295
all 10296
all 10297
spec 1061 1816 3284
spec 10298 1 10299
spec 10291 1 10300
spec 10286 57 10301
subst 10263 10265 3050 10283 10302
subst 9131 57 7061 7126 9133
= 3049 1046
refl 3047
law 10306
subst 10305 3047 3047 10307 9133
subst 10261 3049 10262 10304 10308
subst 10261 10262 3050 10303 10309
mp 3051 10260 10310
intro 10311
= 3045 0
* 1049 1814
+ 10314 7605
= 10315 0
= 3047 0
+ 3047 1
spec 3 3047 3284
= 10318 9130
refl 10318
law 10321
subst 10320 1 1 3709 10322
= 3047 2
= 0 3047
spec 3 3046 3284
subst 10325 3047 3046 10326 10307
subst 10324 3046 3047 10327 10307
subst 10317 10318 10318 10323 10328
subst 10317 10318 3047 10319 10329
+ 3046 7605
= 10331 9902
refl 10331
law 10333
subst 10332 7605 1 7624 10334
= 10315 7628
= 10314 1063
refl 10314
law 10338
subst 10337 1814 1816 3284 10339
refl 10315
law 10341
subst 10336 10314 3046 10340 10342
subst 10316 10331 3047 10335 10343
subst 10316 3047 3047 10330 10344
* 1071 9529
+ 10314 3701
= 10346 10347
spec 7647 1810 7648
spec 10348 1 10349
subst 10313 10315 3047 10345 10350
subst 9137 1816 1816 9147 9152
subst 10313 3045 3047 10351 10352
mp 3048 10312 10353
intro 10354
= 3041 0
+ 1819 7061
= 10357 0
* 1049 6283
+ 10359 1069
= 10360 0
+ 1815 1049
= 10362 0
* 1049 3038
+ 10364 1
= 10365 0
= 0 3043
subst 10367 3043 3043 7829 7829
+ 3042 0
= 3043 10369
subst 10370 1 1 3709 7829
= 10365 2
= 10364 1063
refl 10364
law 10374
subst 10373 3038 3039 3284 10375
refl 10365
law 10377
subst 10372 10364 3042 10376 10378
subst 10366 3043 3043 10371 10379
subst 10366 3043 3043 10368 10380
spec 1067 1810 3284
subst 10363 10365 3043 10381 10382
+ 1815 1069
= 10384 9529
refl 10384
law 10386
subst 10385 1069 1049 6898 10387
= 10360 6902
= 10359 1063
refl 10359
law 10391
subst 10390 6283 1810 6284 10392
refl 10360
law 10394
subst 10389 10359 1815 10393 10395
subst 10361 10384 10362 10388 10396
subst 10361 10362 3043 10383 10397
+ 1819 7573
+ 10359 222
= 10399 10400
+ 9623 7573
+ 10359 11
= 10402 10403
all 10404
spec 9634 1 9635
spec 10405 57 10406
spec 10401 57 10407
subst 10358 10360 3043 10398 10408
= 3041 9640
refl 3041
law 10411
subst 10410 57 7061 7126 10412
= 3041 1046
subst 10414 1819 1819 6402 10412
subst 10356 3041 10357 10413 10415
subst 10356 10357 3043 10409 10416
mp 3044 10355 10417
intro 10418
= 3038 0
+ 1810 7061
= 10421 0
+ 1804 1
* 1049 10423
+ 10424 6652
= 10425 0
= 0 3039
subst 10427 3039 3039 7885 7885
+ 1809 6652
= 10429 9570
refl 10429
law 10431
subst 10430 6652 57 6653 10432
= 10425 6827
= 10424 1063
spec 3 1804 3284
refl 10424
law 10437
subst 10435 10423 1804 10436 10438
refl 10425
law 10440
subst 10434 10424 1809 10439 10441
subst 10426 10429 3039 10433 10442
subst 10426 3039 3039 10428 10443
+ 1810 7573
+ 10424 5
= 10445 10446
+ 7860 7573
+ 10424 11
= 10448 10449
all 10450
spec 7871 1 7872
spec 10451 1 10452
spec 10447 57 10453
subst 10422 10425 3039 10444 10454
= 3038 6285
refl 3038
law 10457
subst 10456 57 7061 7126 10458
= 3038 1046
subst 10460 1810 1810 6387 10458
subst 10420 3038 10421 10459 10461
subst 10420 10421 3039 10455 10462
mp 3040 10419 10463
intro 10464
= 3036 0
* 1049 3034
+ 10467 6652
= 10468 0
+ 1815 6652
= 10470 9529
refl 10470
law 10472
subst 10471 6652 57 6653 10473
= 10468 6827
= 10467 1063
refl 10467
law 10477
subst 10476 3034 1810 3284 10478
refl 10468
law 10480
subst 10475 10467 1815 10479 10481
subst 10469 10470 1819 10474 10482
subst 10469 1819 1819 9818 10483
+ 1743 0
+ 2922 10485
+ 10467 5
= 10486 10487
+ 2921 8
+ 10489 10485
+ 10467 11
= 10490 10491
all 10492
+ 10489 1053
+ 1970 20
* 1049 10495
+ 10496 11
= 10494 10497
all 10498
all 10499
spec 1061 1970 3284
spec 10500 1736 10501
spec 10493 1 10502
spec 10488 57 10503
subst 10466 10468 1819 10484 10504
subst 8885 2810 2810 8919 8924
= 3036 8926
refl 2922
law 10508
subst 10507 2922 2922 10509 8924
subst 10466 3036 3036 10506 10510
subst 10466 3036 1819 10505 10511
mp 3037 10465 10512
intro 10513
= 3034 0
* 1049 3032
+ 10516 7178
= 10517 0
= 0 1810
subst 10519 1810 1810 6387 6387
+ 1809 7178
= 10521 9570
refl 10521
law 10523
subst 10522 7178 1 7184 10524
= 10517 7188
= 10516 1063
refl 10516
law 10528
subst 10527 3032 1804 3284 10529
refl 10517
law 10531
subst 10526 10516 1809 10530 10532
subst 10518 10521 1810 10525 10533
subst 10518 1810 1810 10520 10534
+ 1970 7446
+ 10516 5
= 10536 10537
+ 1969 8
+ 10539 7446
+ 10516 11
= 10540 10541
all 10542
+ 10539 1053
+ 1962 20
* 1049 10545
+ 10546 11
= 10544 10547
all 10548
all 10549
spec 1061 1962 3284
spec 10550 1146 10551
spec 10543 1 10552
spec 10538 1 10553
subst 10515 10517 1810 10535 10554
+ 1970 0
= 3034 10556
refl 3034
law 10558
subst 10557 1736 1736 8904 10559
+ 0 1736
= 3034 10561
refl 1970
law 10563
subst 10562 1970 1970 10564 10559
subst 10515 3034 3034 10560 10565
subst 10515 3034 1810 10555 10566
mp 3035 10514 10567
intro 10568
= 3032 0
* 1049 3030
+ 10571 6652
= 10572 0
= 0 1804
subst 10574 1804 1804 6372 6372
+ 1798 6652
= 10576 9619
refl 10576
law 10578
subst 10577 6652 57 6653 10579
= 10572 6827
= 10571 1063
refl 10571
law 10583
subst 10582 3030 1793 3284 10584
refl 10572
law 10586
subst 10581 10571 1798 10585 10587
subst 10573 10576 1804 10580 10588
subst 10573 1804 1804 10575 10589
+ 1962 7503
+ 10571 5
= 10591 10592
+ 1961 8
+ 10594 7503
+ 10571 11
= 10595 10596
all 10597
+ 10594 1053
+ 1958 20
* 1049 10600
+ 10601 11
= 10599 10602
all 10603
all 10604
spec 1061 1958 3284
spec 10605 1106 10606
spec 10598 1 10607
spec 10593 57 10608
subst 10570 10572 1804 10590 10609
+ 1962 0
= 3032 10611
refl 3032
law 10613
subst 10612 1146 1146 7500 10614
+ 0 1146
= 3032 10616
refl 1962
law 10618
subst 10617 1962 1962 10619 10614
subst 10570 3032 3032 10615 10620
subst 10570 3032 1804 10610 10621
mp 3033 10569 10622
intro 10623
= 3030 0
* 1049 2014
+ 10626 3487
= 10627 0
= 0 1793
subst 10629 1793 1793 6357 6357
+ 1787 3487
= 10631 9666
refl 10631
law 10633
subst 10632 3487 57 3491 10634
= 10627 6960
= 10626 1063
refl 10626
law 10638
subst 10637 2014 1099 3284 10639
refl 10627
law 10641
subst 10636 10626 1787 10640 10642
subst 10628 10631 1793 10635 10643
subst 10628 1793 1793 10630 10644
+ 1958 8084
+ 10626 222
= 10646 10647
+ 1154 8
+ 10649 8084
+ 10626 11
= 10650 10651
all 10652
+ 10649 1053
+ 1091 20
* 1049 10655
+ 10656 11
= 10654 10657
all 10658
all 10659
spec 1061 1091 3284
spec 10660 1102 10661
spec 10653 57 10662
spec 10648 1 10663
subst 10625 10627 1793 10645 10664
+ 1958 0
= 3030 10666
refl 3030
law 10668
subst 10667 1106 1106 8382 10669
+ 0 1106
= 3030 10671
refl 1958
law 10673
subst 10672 1958 1958 10674 10669
subst 10625 3030 3030 10670 10675
subst 10625 3030 1793 10665 10676
mp 3031 10624 10677
intro 10678
* 8831 118
s 10680
= 10 10681
imp 10682 95
all 10683
imp 10684 95
* 0 10681
+ 10686 8
= 133 10687
imp 10688 95
all 10689
imp 10690 95
imp 10691 95
imp 10685 10692
imp 10693 95
imp 10694 95
all 10695
* 1889 118
spec 5337 10697 5350
+ 8285 0
= 10699 20
imp 10700 95
all 10701
imp 10702 95
* 1943 598
s 10704
s 10705
* 10706 133
s 10707
= 10 10708
imp 10709 95
all 10710
imp 10711 95
* 0 10708
+ 10713 8
= 261 10714
imp 10715 95
all 10716
imp 10717 95
imp 10718 95
imp 10712 10719
imp 10720 95
imp 10721 95
all 10722
spec 5391 2880 5404
= 8530 118
imp 10725 95
all 10726
imp 10727 95
* 1860 598
+ 10729 8236
+ 10730 0
= 10731 118
imp 10732 95
all 10733
imp 10734 95
= 8530 10730
imp 10736 95
all 10737
imp 10738 95
* 1860 605
+ 10740 8613
= 8535 10741
imp 10742 95
all 10743
imp 10744 95
+ 10741 0
= 10746 8
imp 10747 95
all 10748
imp 10749 95
imp 10750 8596
imp 10745 10751
* 1860 261
+ 10753 8830
spec 8609 10754 8610
spec 10752 20 10755
= 8285 10754
= 8261 0
imp 10758 8596
spec 116 8285 3284
spec 10759 10754 10760
* 1899 261
* 1899 0
* 1860 0
* 1889 0
+ 10764 10765
= 10763 10766
+ 1860 8
* 10768 0
+ 10764 65
= 10769 10770
all 10771
spec 86 1860 3284
spec 10772 1889 10773
spec 10767 261 10774
= 8261 5465
= 0 1899
= 1899 0
+ 1860 0
= 1899 10779
refl 1899
law 10781
subst 10780 1889 1889 9042 10782
+ 0 1889
= 1899 10784
= 1860 0
+ 1855 0
= 1859 10787
refl 1859
law 10789
subst 10788 57 57 3695 10790
= 1860 1046
= 1854 0
= 1857 3701
= 1849 0
+ 1844 0
= 1848 10796
refl 1848
law 10798
subst 10797 57 57 3695 10799
= 1849 1046
= 1843 0
= 1846 3701
= 1838 0
+ 1664 0
= 1837 10805
refl 1837
law 10807
subst 10806 57 57 3695 10808
= 1838 1046
= 1663 0
= 1835 3701
= 1656 0
+ 1656 1
spec 3 1656 3284
= 10814 5077
refl 10814
law 10817
subst 10816 1 1 3709 10818
= 1656 2
subst 10820 1655 1656 5142 7976
subst 10813 10814 10814 10819 10821
subst 10813 10814 1656 10815 10822
refl 1835
law 10824
subst 10812 1656 1656 10823 10825
* 0 1656
= 1663 10827
refl 1663
law 10829
subst 10828 1049 1071 3284 10830
subst 10811 1835 1835 10826 10831
subst 10811 1835 1664 3284 10832
refl 1838
law 10834
subst 10810 1663 1664 10833 10835
subst 10804 1837 1837 10809 10836
subst 10804 1837 1838 3284 10837
refl 1846
law 10839
subst 10803 1838 1838 10838 10840
* 0 1838
= 1843 10842
refl 1843
law 10844
subst 10843 1049 1071 3284 10845
subst 10802 1846 1846 10841 10846
subst 10802 1846 1844 3284 10847
refl 1849
law 10849
subst 10801 1843 1844 10848 10850
subst 10795 1848 1848 10800 10851
subst 10795 1848 1849 3284 10852
refl 1857
law 10854
subst 10794 1849 1849 10853 10855
* 0 1849
= 1854 10857
refl 1854
law 10859
subst 10858 1049 1071 3284 10860
subst 10793 1857 1857 10856 10861
subst 10793 1857 1855 3284 10862
refl 1860
law 10864
subst 10792 1854 1855 10863 10865
subst 10786 1859 1859 10791 10866
subst 10786 1859 1860 3284 10867
subst 10785 1860 1860 10868 10782
subst 10778 1899 1899 10783 10869
subst 10778 1899 1780 3284 10870
subst 10777 1899 1780 10871 10782
subst 8318 1780 1899 10872 8473
refl 8285
law 10874
subst 10776 1780 1899 10873 10875
subst 10758 10762 10754 10775 10876
mp 10757 10761 10877
mp 10739 10756 10878
+ 20 8236
+ 10880 0
= 10881 118
imp 10882 95
all 10883
imp 10884 95
= 10731 10880
imp 10886 95
all 10887
imp 10888 95
+ 118 8613
= 10746 10890
imp 10891 95
all 10892
imp 10893 95
+ 10890 0
= 10895 8
imp 10896 95
all 10897
imp 10898 95
imp 10899 10750
imp 10894 10900
* 1860 776
+ 10902 8634
+ 10903 0
= 10904 20
imp 10905 95
all 10906
imp 10907 95
= 10904 8
imp 10909 95
all 10910
imp 10911 95
imp 114 10912
imp 10908 10913
all 10914
+ 8 8830
spec 131 10754 3284
spec 10915 10916 10917
spec 10901 20 10918
+ 8236 0
= 10920 8236
imp 10921 95
all 10922
imp 10923 95
+ 10729 0
= 10925 20
imp 10926 95
all 10927
imp 10928 95
+ 10740 0
= 10930 118
imp 10931 95
all 10932
imp 10933 95
+ 8613 0
= 10935 8
imp 10936 95
all 10937
imp 10938 95
= 10746 141
imp 10940 95
all 10941
imp 10942 95
imp 10939 10943
imp 10934 10944
+ 10902 0
= 10946 133
imp 10947 95
all 10948
imp 10949 95
+ 10902 20
+ 10951 0
= 10952 5644
imp 10953 95
all 10954
imp 10955 95
imp 114 10956
imp 10950 10957
all 10958
* 1860 809
+ 10960 0
= 10961 118
imp 10962 95
all 10963
imp 10964 95
+ 10960 20
+ 10966 0
= 10967 141
imp 10968 95
all 10969
imp 10970 95
imp 114 10971
imp 10965 10972
all 10973
all 10974
spec 150 10753 3284
spec 10975 8 10976
spec 10959 8830 10977
spec 10945 8830 10978
= 10925 8
imp 10980 95
all 10981
imp 10982 95
= 10930 20
imp 10984 95
all 10985
imp 10986 95
= 10930 8
imp 10988 95
all 10989
imp 10990 95
imp 114 10991
imp 10987 10992
= 10946 20
imp 10994 95
all 10995
imp 10996 95
= 10946 8
imp 10998 95
all 10999
imp 11000 95
imp 114 11001
imp 10997 11002
all 11003
spec 131 10753 3284
spec 11004 0 11005
spec 10993 8 11006
* 1943 605
s 11008
s 11009
* 11010 261
s 11011
= 10 11012
imp 11013 95
all 11014
imp 11015 95
* 0 11012
+ 11017 8
= 598 11018
imp 11019 95
all 11020
imp 11021 95
imp 11022 95
imp 11016 11023
imp 11024 95
imp 11025 10991
imp 5771 11026
imp 4672 11027
* 1943 776
s 11029
s 11030
* 11031 20
s 11032
= 10 11033
imp 11034 95
all 11035
imp 11036 95
* 0 11033
+ 11038 8
= 605 11039
imp 11040 95
all 11041
imp 11042 95
imp 11043 95
imp 11037 11044
imp 11045 95
imp 11046 11001
imp 5812 11047
imp 4718 11048
all 11049
* 1943 809
s 11051
s 11052
* 11053 20
s 11054
= 10 11055
imp 11056 95
all 11057
imp 11058 95
* 0 11055
+ 11060 8
= 118 11061
imp 11062 95
all 11063
imp 11064 95
imp 11065 95
imp 11059 11066
imp 11067 95
= 10961 8
imp 11069 95
all 11070
imp 11071 95
imp 11068 11072
imp 5863 11073
imp 5838 11074
all 11075
all 11076
spec 2908 261 3284
spec 11077 133 11078
spec 11050 118 11079
spec 11028 0 11080
mp 4407 11081 3284
mp 5735 11082 3284
mp 10721 11083 3284
mp 10983 11007 11084
* 8237 133
s 11086
= 175 11087
imp 11088 95
all 11089
imp 11090 95
* 0 11087
+ 11092 20
= 261 11093
imp 11094 95
all 11095
imp 11096 95
imp 11097 95
imp 11091 11098
imp 11099 95
= 10920 4114
imp 11101 95
all 11102
imp 11103 95
+ 10705 0
= 11105 8236
imp 11106 95
all 11107
imp 11108 95
+ 11009 0
= 11110 8613
imp 11111 95
all 11112
imp 11113 95
= 10935 2193
imp 11115 95
all 11116
imp 11117 95
= 175 11012
imp 11119 95
all 11120
imp 11121 95
+ 11017 20
= 598 11123
imp 11124 95
all 11125
imp 11126 95
imp 11127 95
imp 11122 11128
imp 11129 95
* 8614 261
s 11131
= 10 11132
imp 11133 95
all 11134
imp 11135 95
* 0 11132
+ 11137 8
= 598 11138
imp 11139 95
all 11140
imp 11141 95
imp 11142 95
imp 11136 11143
imp 11144 95
imp 11145 114
imp 11130 11146
imp 11118 11147
imp 11114 11148
+ 11030 0
= 11150 8634
imp 11151 95
all 11152
imp 11153 95
+ 8634 0
= 11155 4024
imp 11156 95
all 11157
imp 11158 95
* 11031 598
s 11160
= 175 11161
imp 11162 95
all 11163
imp 11164 95
* 0 11161
+ 11166 20
= 605 11167
imp 11168 95
all 11169
imp 11170 95
imp 11171 95
imp 11165 11172
imp 11173 95
* 8635 598
s 11175
= 10 11176
imp 11177 95
all 11178
imp 11179 95
* 0 11176
+ 11181 8
= 605 11182
imp 11183 95
all 11184
imp 11185 95
imp 11186 95
imp 11180 11187
imp 11188 95
imp 11189 114
imp 11174 11190
imp 11159 11191
imp 11154 11192
all 11193
= 119 8656
imp 11195 95
all 11196
imp 11197 95
+ 8656 0
= 11199 4090
imp 11200 95
all 11201
imp 11202 95
* 8657 605
s 11204
= 10 11205
imp 11206 95
all 11207
imp 11208 95
* 0 11205
+ 11210 8
= 776 11211
imp 11212 95
all 11213
imp 11214 95
imp 11215 95
imp 11209 11216
imp 11217 95
imp 11218 114
imp 5714 11219
imp 11203 11220
imp 11198 11221
all 11222
all 11223
* 1943 261
s 11225
spec 6063 8830 6115
spec 11224 11226 11227
spec 11194 0 11228
spec 11149 8 11229
s 1943
+ 11231 0
= 11232 1889
imp 11233 95
all 11234
imp 11235 95
* 1889 8
= 11110 11237
imp 11238 95
all 11239
imp 11240 95
imp 6134 11241
imp 4672 11242
imp 11236 11243
* 1943 20
s 11245
+ 11246 0
= 11247 11237
imp 11248 95
all 11249
imp 11250 95
imp 114 11251
imp 260 11252
imp 11236 11253
all 11254
= 11232 118
imp 11256 95
all 11257
imp 11258 95
= 11247 154
imp 11260 95
all 11261
imp 11262 95
imp 114 11263
imp 260 11264
imp 11259 11265
all 11266
all 11267
spec 1143 1943 3284
spec 11268 1889 11269
spec 11255 261 11270
spec 11244 261 11271
+ 11231 1562
= 11273 1889
spec 11234 1562 3284
= 11273 0
= 0 1889
subst 11277 1889 1889 9042 9039
+ 2814 0
= 2914 11279
refl 2914
law 11281
subst 11280 1562 1562 3845 11282
+ 0 1562
= 11273 11284
= 11231 0
spec 1047 1943 3284
subst 11286 2812 2814 3284 11287
= 11231 199
= 1943 0
+ 1940 0
= 1942 11291
refl 1942
law 11293
subst 11292 57 57 3695 11294
= 1943 1046
= 1939 0
= 1938 3701
= 1744 0
+ 1744 1
spec 3 1744 3284
= 11300 8887
refl 11300
law 11303
subst 11302 1 1 3709 11304
= 1744 2
refl 1744
law 11307
subst 11306 1743 1744 8917 11308
subst 11299 11300 11300 11305 11309
subst 11299 11300 1744 11301 11310
refl 1938
law 11312
subst 11298 1744 1744 11311 11313
* 0 1744
= 1939 11315
refl 1939
law 11317
subst 11316 1049 1071 3284 11318
subst 11297 1938 1938 11314 11319
subst 11297 1938 1940 3284 11320
refl 1943
law 11322
subst 11296 1939 1940 11321 11323
subst 11290 1942 1942 11295 11324
subst 11290 1942 1943 3284 11325
refl 11231
law 11327
subst 11289 1943 1943 11326 11328
subst 11286 11231 2814 11288 11329
refl 11273
law 11331
subst 11285 11231 2814 11330 11332
subst 11276 2914 2914 11283 11333
subst 11276 2914 1889 3284 11334
subst 11276 1889 1889 11278 11335
mp 11274 11275 11336
intro 11337
mp 11236 11272 11338
mp 4407 11339 3284
mp 6123 11340 6420
mp 11109 11230 11341
= 8710 4114
imp 11343 95
all 11344
imp 11345 95
= 10920 8237
imp 11347 95
all 11348
imp 11349 95
= 10935 8614
imp 11351 95
all 11352
imp 11353 95
= 8715 8
imp 11355 95
all 11356
imp 11357 95
imp 11358 10939
imp 11354 11359
= 11155 20
imp 11361 95
all 11362
imp 11363 95
= 11155 8
imp 11365 95
all 11366
imp 11367 95
imp 114 11368
imp 11364 11369
all 11370
spec 131 8830 3284
spec 11371 8831 11372
spec 11360 4048 11373
spec 108 8830 3284
mp 11350 11374 11375
= 8837 1596
imp 11377 95
all 11378
imp 11379 95
= 8715 3972
imp 11381 95
all 11382
imp 11383 95
imp 6134 11384
imp 4672 11385
imp 11380 11386
= 8852 3972
imp 11388 95
all 11389
imp 11390 95
imp 114 11391
imp 260 11392
imp 11380 11393
all 11394
spec 8873 1596 8874
spec 11395 261 11396
spec 11387 261 11397
+ 8836 2946
= 11399 1596
spec 11378 2946 3284
= 11399 0
= 2962 8884
= 2946 0
+ 2943 0
= 2945 11405
refl 2945
law 11407
subst 11406 57 57 3695 11408
= 2946 1046
= 2942 0
= 2941 3701
= 2939 0
+ 2939 1
spec 3 2939 3284
+ 2939 0
= 11414 11416
refl 11414
law 11418
subst 11417 1 1 3709 11419
= 2939 2
= 2938 0
= 2937 3701
= 2933 0
+ 2933 1
spec 3 2933 3284
+ 2933 0
= 11425 11427
refl 11425
law 11429
subst 11428 1 1 3709 11430
= 2933 2
= 2932 0
= 2935 3701
= 2927 0
+ 1918 0
= 2926 11436
refl 2926
law 11438
subst 11437 57 57 3695 11439
= 2927 1046
= 1917 0
= 2924 3701
= 1910 0
+ 1910 1
spec 3 1910 3284
+ 1910 0
= 11445 11447
refl 11445
law 11449
subst 11448 1 1 3709 11450
= 1910 2
= 1909 0
= 1912 3701
= 1904 0
+ 1733 0
= 1903 11456
refl 1903
law 11458
subst 11457 57 57 3695 11459
= 1904 1046
= 1732 0
= 1901 3701
= 1110 0
+ 1110 1
spec 3 1110 3284
= 11465 8365
refl 11465
law 11468
subst 11467 1 1 3709 11469
= 1110 2
refl 1110
law 11472
subst 11471 1109 1110 8395 11473
subst 11464 11465 11465 11470 11474
subst 11464 11465 1110 11466 11475
refl 1901
law 11477
subst 11463 1110 1110 11476 11478
* 0 1110
= 1732 11480
refl 1732
law 11482
subst 11481 1049 1071 3284 11483
subst 11462 1901 1901 11479 11484
subst 11462 1901 1733 3284 11485
refl 1904
law 11487
subst 11461 1732 1733 11486 11488
subst 11455 1903 1903 11460 11489
subst 11455 1903 1904 3284 11490
refl 1912
law 11492
subst 11454 1904 1904 11491 11493
* 0 1904
= 1909 11495
refl 1909
law 11497
subst 11496 1049 1071 3284 11498
subst 11453 1912 1912 11494 11499
subst 11453 1912 1910 3284 11500
refl 1910
law 11502
subst 11452 1909 1910 11501 11503
subst 11444 11445 11445 11451 11504
subst 11444 11445 1910 11446 11505
refl 2924
law 11507
subst 11443 1910 1910 11506 11508
* 0 1910
= 1917 11510
refl 1917
law 11512
subst 11511 1049 1071 3284 11513
subst 11442 2924 2924 11509 11514
subst 11442 2924 1918 3284 11515
refl 2927
law 11517
subst 11441 1917 1918 11516 11518
subst 11435 2926 2926 11440 11519
subst 11435 2926 2927 3284 11520
refl 2935
law 11522
subst 11434 2927 2927 11521 11523
* 0 2927
= 2932 11525
refl 2932
law 11527
subst 11526 1049 1071 3284 11528
subst 11433 2935 2935 11524 11529
subst 11433 2935 2933 3284 11530
refl 2933
law 11532
subst 11432 2932 2933 11531 11533
subst 11424 11425 11425 11431 11534
subst 11424 11425 2933 11426 11535
refl 2937
law 11537
subst 11423 2933 2933 11536 11538
* 0 2933
= 2938 11540
refl 2938
law 11542
subst 11541 1049 1071 3284 11543
subst 11422 2937 2937 11539 11544
subst 11422 2937 2939 3284 11545
refl 2939
law 11547
subst 11421 2938 2939 11546 11548
subst 11413 11414 11414 11420 11549
subst 11413 11414 2939 11415 11550
refl 2941
law 11552
subst 11412 2939 2939 11551 11553
* 0 2939
= 2942 11555
refl 2942
law 11557
subst 11556 1049 1071 3284 11558
subst 11411 2941 2941 11554 11559
subst 11411 2941 2943 3284 11560
refl 2946
law 11562
subst 11410 2942 2943 11561 11563
subst 11404 2945 2945 11409 11564
subst 11404 2945 2946 3284 11565
refl 2962
law 11567
subst 11403 2946 2946 11566 11568
+ 0 2946
= 11399 11570
refl 11399
law 11572
subst 11571 8836 2922 9046 11573
subst 11402 2962 2962 11569 11574
subst 11402 2962 1596 3284 11575
subst 11402 1596 1596 3921 11576
mp 11400 11401 11577
intro 11578
mp 11380 11398 11579
mp 4407 11580 3284
mp 6123 11581 6420
mp 11346 11376 11582
mp 11104 11342 11583
mp 10721 11584 3284
mp 11100 11585 3284
mp 210 11085 11586
mp 10929 10979 11587
spec 98 8830 3284
mp 10924 11588 11589
mp 10889 10919 11590
= 10916 20
= 10880 0
imp 11593 10899
spec 116 10916 3284
spec 11594 20 11595
= 222 8236
imp 11597 95
all 11598
imp 11599 95
* 8236 0
= 11601 4114
imp 11602 95
all 11603
imp 11604 95
imp 11605 95
imp 11600 11606
imp 11607 95
= 20 10916
imp 11608 11609
imp 11608 95
imp 11611 40
imp 11612 95
imp 11610 11613
= 751 8240
imp 11615 95
all 11616
imp 11617 95
+ 8245 118
= 261 11619
imp 11620 95
all 11621
imp 11622 95
imp 11623 95
imp 11618 11624
imp 11625 95
= 8715 2193
imp 11627 95
all 11628
imp 11629 95
= 751 11132
imp 11631 95
all 11632
imp 11633 95
+ 11137 118
= 598 11635
imp 11636 95
all 11637
imp 11638 95
imp 11639 95
imp 11634 11640
imp 11641 95
= 222 8613
imp 11643 95
all 11644
imp 11645 95
* 8613 0
= 11647 2193
imp 11648 95
all 11649
imp 11650 95
imp 11651 95
imp 11646 11652
imp 11653 95
= 0 10880
imp 11654 11655
imp 11654 95
imp 11657 6555
imp 11658 95
imp 11656 11659
imp 11660 95
imp 8630 11661
imp 11642 11662
imp 11630 11663
= 8755 4024
imp 11665 95
all 11666
imp 11667 95
= 175 11176
imp 11669 95
all 11670
imp 11671 95
+ 11181 20
= 605 11673
imp 11674 95
all 11675
imp 11676 95
imp 11677 95
imp 11672 11678
imp 11679 95
= 10 8766
imp 11681 95
all 11682
imp 11683 95
+ 8771 8
= 605 11685
imp 11686 95
all 11687
imp 11688 95
imp 11689 95
imp 11684 11690
imp 11691 95
= 222 8634
imp 11693 95
all 11694
imp 11695 95
* 8634 0
= 11697 4024
imp 11698 95
all 11699
imp 11700 95
imp 11701 95
imp 11696 11702
imp 11703 95
+ 8 8613
= 0 11705
imp 11704 11706
imp 11704 95
imp 11708 1017
imp 11709 95
imp 11707 11710
imp 11711 95
imp 11692 11712
imp 11680 11713
imp 11668 11714
all 11715
spec 5734 8830 3284
spec 11716 8 11717
spec 11664 20 11718
mp 11346 11719 11582
mp 11100 11720 3284
mp 11626 11721 3284
mp 11610 3284 3284
intro 11723
intro 11724
mp 11614 11722 11725
intro 11726
dne 11727
= 222 1889
imp 11729 95
all 11730
imp 11731 95
= 222 11237
imp 11733 95
all 11734
imp 11735 95
imp 331 11736
imp 11732 11737
spec 338 1889 3284
spec 11738 261 11739
spec 11730 1884 3284
= 2964 0
= 2964 222
= 1884 0
+ 1884 1
spec 3 1884 3284
= 11745 8933
refl 11745
law 11748
subst 11747 1 1 3709 11749
= 1884 2
refl 1884
law 11752
subst 11751 1883 1884 9037 11753
subst 11744 11745 11745 11750 11754
subst 11744 11745 1884 11746 11755
refl 2964
law 11757
subst 11743 1884 1884 11756 11758
+ 0 1884
= 2964 11760
subst 11761 57 57 6658 11758
subst 11742 2964 2964 11759 11762
subst 11742 2964 1889 3284 11763
subst 11742 1889 1889 11278 11764
mp 2965 11741 11765
intro 11766
mp 11732 11740 11767
mp 4407 11768 3284
mp 11600 3284 11769
* 8830 1149
= 11771 4048
spec 11603 1149 3284
* 8236 1149
= 11774 0
* 261 1149
* 1889 11776
* 598 1149
* 1889 11778
= 11779 0
* 1149 261
* 1889 11781
* 1149 598
* 1889 11783
= 11784 0
* 2997 261
* 2997 598
= 11787 5465
= 2997 0
= 2997 10765
refl 2997
law 11791
subst 11790 1149 1149 3815 11792
= 2997 3819
subst 11794 1889 1889 9042 11792
subst 11789 2997 2997 11793 11795
subst 11789 2997 1596 3284 11796
subst 11789 1596 1596 3921 11797
refl 11786
law 11799
subst 11788 2997 1596 11798 11800
= 0 11787
* 2997 0
* 1149 0
* 1889 11804
= 11803 11805
* 11237 0
* 1889 65
= 11807 11808
all 11809
spec 92 1889 3284
spec 11810 1149 11811
spec 11806 261 11812
subst 11802 11786 11782 11813 11800
subst 11785 11786 4048 11801 11814
= 11779 10765
spec 6715 1149 6716
refl 11777
law 11818
subst 11816 11776 11781 11817 11819
subst 11780 11782 4048 11815 11820
* 1889 6714
= 11601 11822
spec 11810 261 11811
spec 11823 1149 11824
subst 11775 11777 4048 11821 11825
mp 11772 11773 11826
intro 11827
mp 11605 11770 11828
intro 11829
mp 11608 11728 11830
subst 6479 20 10916 11831 6733
mp 11592 11596 11832
mp 10885 11591 11833
mp 10735 10879 11834
mp 10728 3284 11835
intro 11836
gen 11837
mp 10723 10724 11838
intro 11839
dne 11840
mp 10703 3284 11841
intro 11842
gen 11843
mp 10696 10698 11844
intro 11845
dne 11846
intro 11847
intro 11848
intro 11849
gen 11850
gen 11851
gen 11852
gen 11853
mp 3029 10679 11854
intro 11855
* 1049 2981
* 1889 57
+ 11857 11858
= 11859 0
+ 2993 1889
= 11861 0
+ 2994 0
= 2995 11863
refl 2995
law 11865
subst 11864 1889 1889 9039 11866
= 11861 10784
= 0 2994
spec 3 2993 3284
refl 2994
law 11871
subst 11869 2994 2993 11870 11872
refl 11861
law 11874
subst 11868 2993 2994 11873 11875
subst 11862 2995 2995 11867 11876
subst 11862 2995 1596 3284 11877
+ 2993 11858
+ 2993 0
= 11879 11880
spec 59 1889 3284
refl 11879
law 11883
subst 11881 11858 1889 11882 11884
+ 0 11858
= 11859 11886
= 11857 1063
refl 11857
law 11889
subst 11888 2981 2979 3284 11890
refl 11859
law 11892
subst 11887 11857 2993 11891 11893
subst 11860 11879 11861 11885 11894
subst 11860 11861 1596 11878 11895
* 1889 8084
+ 11857 10765
= 11897 11898
* 1889 1075
* 1049 11237
+ 11901 10765
= 11900 11902
all 11903
spec 1081 1889 3284
spec 11904 1102 11905
spec 11899 57 11906
subst 11789 11859 1596 11896 11907
subst 11790 1149 1149 3812 11792
subst 11789 2997 1596 11908 11909
mp 2998 11856 11910
intro 11911
= 2995 0
* 1049 2991
+ 11914 6652
= 11915 0
= 11915 6827
= 11914 1063
refl 11914
law 11919
subst 11918 2991 1589 3284 11920
refl 11915
law 11922
subst 11917 11914 1592 11921 11923
subst 11916 6821 1596 6826 11924
subst 11916 1596 1596 6820 11925
+ 1883 0
+ 2994 11927
+ 11914 5
= 11928 11929
+ 2993 8
+ 11931 11927
+ 11914 11
= 11932 11933
all 11934
+ 11931 1053
+ 2979 20
* 1049 11937
+ 11938 11
= 11936 11939
all 11940
all 11941
spec 1061 2979 3284
spec 11942 1878 11943
spec 11935 1 11944
spec 11930 57 11945
subst 11913 11915 1596 11926 11946
= 2995 10784
subst 11948 2994 2994 11872 11866
subst 11913 2995 2995 11867 11949
subst 11913 2995 1596 11947 11950
mp 2996 11912 11951
intro 11952
= 2991 0
* 1049 2989
+ 11955 1069
= 11956 0
= 11956 6902
= 11955 1063
refl 11955
law 11960
subst 11959 2989 2179 3284 11961
refl 11956
law 11963
subst 11958 11955 6869 11962 11964
subst 11957 6892 6870 6901 11965
subst 11957 6870 1589 6891 11966
+ 1872 0
+ 2979 11968
+ 11955 222
= 11969 11970
+ 2938 8
+ 11972 11968
+ 11955 11
= 11973 11974
all 11975
+ 11972 1053
+ 2933 20
* 1049 11978
+ 11979 11
= 11977 11980
all 11981
all 11982
spec 1061 2933 3284
spec 11983 1867 11984
spec 11976 57 11985
spec 11971 57 11986
subst 11954 11956 1589 11967 11987
+ 2979 0
= 2991 11989
refl 2991
law 11991
subst 11990 1878 1878 9024 11992
+ 0 1878
= 2991 11994
refl 2979
law 11996
subst 11995 2979 2979 11997 11992
subst 11954 2991 2991 11993 11998
subst 11954 2991 1589 11988 11999
mp 2992 11953 12000
intro 12001
= 2989 0
* 1049 2987
+ 12004 6652
= 12005 0
+ 2178 6652
= 12007 6955
refl 12007
law 12009
subst 12008 6652 57 6653 12010
= 12005 6827
= 12004 1063
refl 12004
law 12014
subst 12013 2987 2175 3284 12015
refl 12005
law 12017
subst 12012 12004 2178 12016 12018
subst 12006 12007 2179 12011 12019
subst 12006 2179 2179 6953 12020
+ 1863 0
+ 2933 12022
+ 12004 5
= 12023 12024
+ 2932 8
+ 12026 12022
+ 12004 11
= 12027 12028
all 12029
+ 12026 1053
+ 2927 20
* 1049 12032
+ 12033 11
= 12031 12034
all 12035
all 12036
spec 1061 2927 3284
spec 12037 1155 12038
spec 12030 1 12039
spec 12025 57 12040
subst 12003 12005 2179 12021 12041
= 2989 11427
refl 2989
law 12044
subst 12043 1867 1867 9009 12045
+ 0 1867
= 2989 12047
subst 12048 2933 2933 11533 12045
subst 12003 2989 2989 12046 12049
subst 12003 2989 2179 12042 12050
mp 2990 12002 12051
intro 12052
= 2987 0
* 1049 2985
+ 12055 3487
= 12056 0
= 12056 6960
= 12055 1063
refl 12055
law 12060
subst 12059 2985 1568 3284 12061
refl 12056
law 12063
subst 12058 12055 1575 12062 12064
subst 12057 7296 2175 7300 12065
subst 12057 2175 2175 7011 12066
+ 2927 8069
+ 12055 222
= 12068 12069
+ 1917 8
+ 12071 8069
+ 12055 11
= 12072 12073
all 12074
+ 12071 1053
+ 1910 20
* 1049 12077
+ 12078 11
= 12076 12079
all 12080
all 12081
spec 1061 1910 3284
spec 12082 1091 12083
spec 12075 57 12084
spec 12070 1 12085
subst 12054 12056 2175 12067 12086
+ 2927 0
= 2987 12088
refl 2987
law 12090
subst 12089 1155 1155 8994 12091
+ 0 1155
= 2987 12093
subst 12094 2927 2927 11518 12091
subst 12054 2987 2987 12092 12095
subst 12054 2987 2175 12087 12096
mp 2988 12053 12097
intro 12098
= 2985 0
* 1049 2983
+ 12101 7178
= 12102 0
+ 1567 7178
= 12104 7355
refl 12104
law 12106
subst 12105 7178 1 7184 12107
= 12102 7188
= 12101 1063
refl 12101
law 12111
subst 12110 2983 1562 3284 12112
refl 12102
law 12114
subst 12109 12101 1567 12113 12115
subst 12103 12104 1568 12108 12116
subst 12103 1568 1568 7354 12117
+ 1910 7518
+ 12101 5
= 12119 12120
+ 1909 8
+ 12122 7518
+ 12101 11
= 12123 12124
all 12125
+ 12122 1053
+ 1904 20
* 1049 12128
+ 12129 11
= 12127 12130
all 12131
all 12132
spec 1061 1904 3284
spec 12133 1085 12134
spec 12126 1 12135
spec 12121 1 12136
subst 12100 12102 1568 12118 12137
= 2985 11447
refl 2985
law 12140
subst 12139 1091 1091 8979 12141
+ 0 1091
= 2985 12143
subst 12144 1910 1910 11503 12141
subst 12100 2985 2985 12142 12145
subst 12100 2985 1568 12138 12146
mp 2986 12099 12147
intro 12148
= 2983 0
* 1049 1551
+ 12151 3487
= 12152 0
= 0 1562
subst 12154 1562 1562 3842 3842
+ 1558 3487
= 12156 7430
refl 12156
law 12158
subst 12157 3487 57 3491 12159
= 12152 6960
= 12151 1063
refl 12151
law 12163
subst 12162 1551 1553 3284 12164
refl 12152
law 12166
subst 12161 12151 1558 12165 12167
subst 12153 12156 1562 12160 12168
subst 12153 1562 1562 12155 12169
+ 1904 9498
+ 12151 222
= 12171 12172
+ 1732 8
+ 12174 9498
+ 12151 11
= 12175 12176
all 12177
+ 12174 1053
+ 1110 20
* 1049 12180
+ 12181 11
= 12179 12182
all 12183
all 12184
spec 1061 1110 3284
spec 12185 1071 12186
spec 12178 57 12187
spec 12173 1 12188
subst 12150 12152 1562 12170 12189
+ 1904 0
= 2983 12191
refl 2983
law 12193
subst 12192 1085 1085 4550 12194
= 2983 4557
subst 12196 1904 1904 11488 12194
subst 12150 2983 2983 12195 12197
subst 12150 2983 1562 12190 12198
mp 2984 12149 12199
intro 12200
= 2981 0
* 1049 11858
+ 12203 11858
= 12204 0
+ 2976 1889
= 12206 0
+ 2977 0
= 2978 12208
refl 2978
law 12210
subst 12209 1889 1889 9039 12211
= 12206 10784
= 0 2977
spec 3 2976 3284
refl 2977
law 12216
subst 12214 2977 2976 12215 12217
refl 12206
law 12219
subst 12213 2976 2977 12218 12220
subst 12207 2978 2978 12212 12221
subst 12207 2978 2979 3284 12222
+ 2976 11858
+ 2976 0
= 12224 12225
refl 12224
law 12227
subst 12226 11858 1889 11882 12228
= 12204 11886
= 12203 1063
refl 12203
law 12232
subst 12231 11858 1889 11882 12233
refl 12204
law 12235
subst 12230 12203 2976 12234 12236
subst 12205 12224 12206 12229 12237
subst 12205 12206 2979 12223 12238
* 1889 6799
+ 12203 10765
= 12240 12241
spec 11904 57 11905
spec 12242 57 12243
subst 12202 12204 2979 12239 12244
= 2981 10765
refl 2981
law 12247
subst 12246 1102 1102 3797 12248
subst 12202 2981 2979 12245 12249
mp 2982 12201 12250
intro 12251
= 2978 0
* 1049 2974
+ 12254 6652
= 12255 0
= 0 2979
subst 12257 2979 2979 11997 11997
+ 2938 6652
+ 2938 0
= 12259 12260
refl 12259
law 12262
subst 12261 6652 57 6653 12263
= 12255 6827
= 12254 1063
refl 12254
law 12267
subst 12266 2974 2933 3284 12268
refl 12255
law 12270
subst 12265 12254 2938 12269 12271
subst 12256 12259 2979 12264 12272
subst 12256 2979 2979 12258 12273
+ 2977 11927
+ 12254 5
= 12275 12276
+ 2976 8
+ 12278 11927
+ 12254 11
= 12279 12280
all 12281
+ 12278 1053
+ 1889 20
* 1049 12284
+ 12285 11
= 12283 12286
all 12287
all 12288
spec 1061 1889 3284
spec 12289 1878 12290
spec 12282 1 12291
spec 12277 57 12292
subst 12253 12255 2979 12274 12293
= 2978 10784
subst 12295 2977 2977 12217 12211
subst 12253 2978 2978 12212 12296
subst 12253 2978 2979 12294 12297
mp 2980 12252 12298
intro 12299
= 2974 0
* 1049 2972
+ 12302 1069
= 12303 0
+ 2929 1049
= 12305 0
* 1049 2926
+ 12307 1
= 12308 0
= 0 2933
subst 12310 2933 2933 11533 11533
+ 2932 0
= 2933 12312
subst 12313 1 1 3709 11533
= 12308 2
= 12307 1063
refl 12307
law 12317
subst 12316 2926 2927 3284 12318
refl 12308
law 12320
subst 12315 12307 2932 12319 12321
subst 12309 2933 2933 12314 12322
subst 12309 2933 2933 12311 12323
spec 1067 1918 3284
subst 12306 12308 2933 12324 12325
+ 2929 1069
+ 2929 0
= 12327 12328
refl 12327
law 12330
subst 12329 1069 1049 6898 12331
= 12303 6902
= 12302 1063
refl 12302
law 12335
subst 12334 2972 1918 3284 12336
refl 12303
law 12338
subst 12333 12302 2929 12337 12339
subst 12304 12327 12305 12332 12340
subst 12304 12305 2933 12326 12341
+ 1889 11968
+ 12302 222
= 12343 12344
+ 1883 8
+ 12346 11968
+ 12302 11
= 12347 12348
all 12349
+ 12346 1053
+ 1878 20
* 1049 12352
+ 12353 11
= 12351 12354
all 12355
all 12356
spec 1061 1878 3284
spec 12357 1867 12358
spec 12350 57 12359
spec 12345 57 12360
subst 12301 12303 2933 12342 12361
+ 1889 0
= 2974 12363
refl 2974
law 12365
subst 12364 1878 1878 9024 12366
= 2974 11994
subst 12368 1889 1889 9039 12366
subst 12301 2974 2974 12367 12369
subst 12301 2974 2933 12362 12370
mp 2975 12300 12371
intro 12372
= 2972 0
* 1049 2968
+ 12375 1069
= 12376 0
+ 2034 1049
= 12378 0
* 1049 2970
+ 12380 1
= 12381 0
= 0 1918
refl 1918
law 12384
subst 12383 1918 1918 12385 12385
+ 1917 0
= 1918 12387
subst 12388 1 1 3709 12385
= 12381 2
= 12380 1063
refl 12380
law 12392
subst 12391 2970 1910 3284 12393
refl 12381
law 12395
subst 12390 12380 1917 12394 12396
subst 12382 1918 1918 12389 12397
subst 12382 1918 1918 12386 12398
spec 1067 2029 3284
subst 12379 12381 1918 12399 12400
+ 2034 1069
+ 2034 0
= 12402 12403
refl 12402
law 12405
subst 12404 1069 1049 6898 12406
= 12376 6902
= 12375 1063
refl 12375
law 12410
subst 12409 2968 2029 3284 12411
refl 12376
law 12413
subst 12408 12375 2034 12412 12414
subst 12377 12402 12378 12407 12415
subst 12377 12378 1918 12401 12416
+ 1878 12022
+ 12375 222
= 12418 12419
+ 1872 8
+ 12421 12022
+ 12375 11
= 12422 12423
all 12424
+ 12421 1053
+ 1867 20
* 1049 12427
+ 12428 11
= 12426 12429
all 12430
all 12431
spec 1061 1867 3284
spec 12432 1155 12433
spec 12425 57 12434
spec 12420 57 12435
subst 12374 12376 1918 12417 12436
+ 1878 0
= 2972 12438
refl 2972
law 12440
subst 12439 1867 1867 9009 12441
= 2972 12047
subst 12443 1878 1878 9024 12441
subst 12374 2972 2972 12442 12444
subst 12374 2972 1918 12437 12445
mp 2973 12373 12446
intro 12447
= 2970 0
+ 2029 7061
= 12450 0
+ 1733 1
* 1049 12452
+ 12453 1069
= 12454 0
+ 1906 1049
= 12456 0
* 1049 1903
+ 12458 1
= 12459 0
= 0 1910
subst 12461 1910 1910 11503 11503
+ 1909 0
= 1910 12463
subst 12464 1 1 3709 11503
= 12459 2
= 12458 1063
refl 12458
law 12468
subst 12467 1903 1904 3284 12469
refl 12459
law 12471
subst 12466 12458 1909 12470 12472
subst 12460 1910 1910 12465 12473
subst 12460 1910 1910 12462 12474
spec 1067 1733 3284
subst 12457 12459 1910 12475 12476
+ 1906 1069
+ 1906 0
= 12478 12479
refl 12478
law 12481
subst 12480 1069 1049 6898 12482
= 12454 6902
= 12453 1063
spec 3 1733 3284
refl 12453
law 12487
subst 12485 12452 1733 12486 12488
refl 12454
law 12490
subst 12484 12453 1906 12489 12491
subst 12455 12478 12456 12483 12492
subst 12455 12456 1910 12477 12493
+ 2029 7573
+ 12453 222
= 12495 12496
+ 1906 8
+ 12498 7573
+ 12453 11
= 12499 12500
all 12501
+ 12498 1053
+ 1733 20
* 1049 12504
+ 12505 11
= 12503 12506
all 12507
all 12508
spec 1061 1733 3284
spec 12509 1 12510
spec 12502 57 12511
spec 12497 57 12512
subst 12451 12454 1910 12494 12513
+ 2029 0
= 2970 12515
refl 2970
law 12517
subst 12516 57 7061 7126 12518
= 2970 1046
refl 2029
law 12521
subst 12520 2029 2029 12522 12518
subst 12449 2970 12450 12519 12523
subst 12449 12450 1910 12514 12524
mp 2971 12448 12525
intro 12526
= 2968 0
* 1049 2966
+ 12529 3487
= 12530 0
= 0 2029
subst 12532 2029 2029 12522 12522
+ 1906 3487
= 12534 12479
refl 12534
law 12536
subst 12535 3487 57 3491 12537
= 12530 6960
= 12529 1063
refl 12529
law 12541
subst 12540 2966 1733 3284 12542
refl 12530
law 12544
subst 12539 12529 1906 12543 12545
subst 12531 12534 2029 12538 12546
subst 12531 2029 2029 12533 12547
+ 1867 8069
+ 12529 222
= 12549 12550
+ 1863 8
+ 12552 8069
+ 12529 11
= 12553 12554
all 12555
+ 12552 1053
+ 1155 20
* 1049 12558
+ 12559 11
= 12557 12560
all 12561
all 12562
spec 1061 1155 3284
spec 12563 1091 12564
spec 12556 57 12565
spec 12551 1 12566
subst 12528 12530 2029 12548 12567
+ 1867 0
= 2968 12569
refl 2968
law 12571
subst 12570 1155 1155 8994 12572
= 2968 12093
subst 12574 1867 1867 9009 12572
subst 12528 2968 2968 12573 12575
subst 12528 2968 2029 12568 12576
mp 2969 12527 12577
intro 12578
= 2966 0
* 1049 1411
+ 12581 7178
= 12582 0
= 0 1733
refl 1733
law 12585
subst 12584 1733 1733 12586 12586
+ 1732 7178
+ 1732 0
= 12588 12589
refl 12588
law 12591
subst 12590 7178 1 7184 12592
= 12582 7188
= 12581 1063
refl 12581
law 12596
subst 12595 1411 1110 3284 12597
refl 12582
law 12599
subst 12594 12581 1732 12598 12600
subst 12583 12588 1733 12593 12601
subst 12583 1733 1733 12587 12602
+ 1155 7518
+ 12581 5
= 12604 12605
+ 10649 7518
+ 12581 11
= 12607 12608
all 12609
spec 10660 1085 10661
spec 12610 1 12611
spec 12606 1 12612
subst 12580 12582 1733 12603 12613
= 2966 8962
refl 2966
law 12616
subst 12615 1091 1091 8979 12617
= 2966 12143
subst 12619 1155 1155 8994 12617
subst 12580 2966 2966 12618 12620
subst 12580 2966 1733 12614 12621
mp 2967 12579 12622
intro 12623
+ 7061 1884
= 12625 0
+ 1 1878
* 1049 12627
+ 12628 3487
= 12629 0
subst 11277 1889 1889 9039 9039
+ 1883 3487
= 12632 11927
refl 12632
law 12634
subst 12633 3487 57 3491 12635
= 12629 6960
= 12628 1063
spec 6 1878 3284
refl 12628
law 12640
subst 12638 12627 1878 12639 12641
refl 12629
law 12643
subst 12637 12628 1883 12642 12644
subst 12630 12632 1889 12636 12645
subst 12630 1889 1889 12631 12646
+ 7061 11927
+ 12628 222
= 12648 12649
+ 7088 11927
+ 12628 11
= 12651 12652
all 12653
spec 7099 1878 7100
spec 12654 57 12655
spec 12650 1 12656
subst 12626 12629 1889 12647 12657
= 12625 7105
refl 12625
law 12660
subst 12659 1884 1884 11753 12661
subst 11761 57 7061 7126 11758
subst 11742 12625 12625 12662 12663
subst 11742 12625 1889 12658 12664
mp 2965 12624 12665
intro 12666
= 2962 0
* 1049 2960
+ 12669 6652
= 12670 0
= 12670 6827
= 12669 1063
refl 12669
law 12674
subst 12673 2960 1589 3284 12675
refl 12670
law 12677
subst 12672 12669 1592 12676 12678
subst 12671 6821 1596 6826 12679
subst 12671 1596 1596 6820 12680
+ 2942 0
+ 2922 12682
+ 12669 5
= 12683 12684
+ 10489 12682
+ 12669 11
= 12686 12687
all 12688
spec 10500 2939 10501
spec 12689 1 12690
spec 12685 57 12691
subst 12668 12670 1596 12681 12692
subst 11403 2946 2946 11563 11568
= 2962 11570
subst 12695 2922 2922 10509 11568
subst 12668 2962 2962 12694 12696
subst 12668 2962 1596 12693 12697
mp 2963 12667 12698
intro 12699
= 2960 0
* 1049 2958
+ 12702 7178
= 12703 0
= 12703 7188
= 12702 1063
refl 12702
law 12707
subst 12706 2958 1585 3284 12708
refl 12703
law 12710
subst 12705 12702 1588 12709 12711
subst 12704 7181 1589 7187 12712
subst 12704 1589 1589 6876 12713
+ 1970 12260
+ 12702 5
= 12715 12716
+ 10539 12260
+ 12702 11
= 12718 12719
all 12720
spec 10550 2933 10551
spec 12721 1 12722
spec 12717 1 12723
subst 12701 12703 1589 12714 12724
= 2960 10556
refl 2960
law 12727
subst 12726 2939 2939 11548 12728
+ 0 2939
= 2960 12730
subst 12731 1970 1970 10564 12728
subst 12701 2960 2960 12729 12732
subst 12701 2960 1589 12725 12733
mp 2961 12700 12734
intro 12735
= 2958 0
* 1049 2956
+ 12738 7178
= 12739 0
+ 1584 7178
= 12741 7240
refl 12741
law 12743
subst 12742 7178 1 7184 12744
= 12739 7188
= 12738 1063
refl 12738
law 12748
subst 12747 2956 1579 3284 12749
refl 12739
law 12751
subst 12746 12738 1584 12750 12752
subst 12740 12741 1585 12745 12753
subst 12740 1585 1585 7239 12754
+ 1962 12312
+ 12738 5
= 12756 12757
+ 10594 12312
+ 12738 11
= 12759 12760
all 12761
spec 10605 2927 10606
spec 12762 1 12763
spec 12758 1 12764
subst 12737 12739 1585 12755 12765
= 2958 10611
refl 2958
law 12768
subst 12767 2933 2933 11533 12769
+ 0 2933
= 2958 12771
subst 12772 1962 1962 10619 12769
subst 12737 2958 2958 12770 12773
subst 12737 2958 1585 12766 12774
mp 2959 12736 12775
intro 12776
= 2956 0
* 1049 2954
+ 12779 1069
= 12780 0
+ 1575 1049
= 12782 0
* 1049 1572
+ 12784 1
= 12785 0
= 0 1579
subst 12787 1579 1579 3872 3872
+ 1578 0
= 1579 12789
subst 12790 1 1 3709 3872
= 12785 2
= 12784 1063
refl 12784
law 12794
subst 12793 1572 1573 3284 12795
refl 12785
law 12797
subst 12792 12784 1578 12796 12798
subst 12786 1579 1579 12791 12799
subst 12786 1579 1579 12788 12800
spec 1067 1568 3284
subst 12783 12785 1579 12801 12802
+ 1575 1069
= 12804 7013
refl 12804
law 12806
subst 12805 1069 1049 6898 12807
= 12780 6902
= 12779 1063
refl 12779
law 12811
subst 12810 2954 1568 3284 12812
refl 12780
law 12814
subst 12809 12779 1575 12813 12815
subst 12781 12804 12782 12808 12816
subst 12781 12782 1579 12803 12817
+ 1958 12387
+ 12779 222
= 12819 12820
+ 10649 12387
+ 12779 11
= 12822 12823
all 12824
spec 10660 1910 10661
spec 12825 57 12826
spec 12821 57 12827
subst 12778 12780 1579 12818 12828
= 2956 10666
refl 2956
law 12831
subst 12830 2927 2927 11518 12832
+ 0 2927
= 2956 12834
subst 12835 1958 1958 10674 12832
subst 12778 2956 2956 12833 12836
subst 12778 2956 1579 12829 12837
mp 2957 12777 12838
intro 12839
= 2954 0
* 1049 2952
+ 12842 7178
= 12843 0
= 12843 7188
= 12842 1063
refl 12842
law 12847
subst 12846 2952 1562 3284 12848
refl 12843
law 12850
subst 12845 12842 1567 12849 12851
subst 12844 12104 1568 12108 12852
subst 12844 1568 1568 7354 12853
+ 1091 12463
+ 12842 5
= 12855 12856
+ 7465 12463
+ 12842 11
= 12858 12859
all 12860
spec 7476 1904 7477
spec 12861 1 12862
spec 12857 1 12863
subst 12841 12843 1568 12854 12864
= 2954 5095
refl 2954
law 12867
subst 12866 1910 1910 11503 12868
+ 0 1910
= 2954 12870
subst 12871 1091 1091 8979 12868
subst 12841 2954 2954 12869 12872
subst 12841 2954 1568 12865 12873
mp 2955 12840 12874
intro 12875
= 2952 0
* 1049 2950
+ 12878 6652
= 12879 0
+ 1558 6652
= 12881 7430
refl 12881
law 12883
subst 12882 6652 57 6653 12884
= 12879 6827
= 12878 1063
refl 12878
law 12888
subst 12887 2950 1553 3284 12889
refl 12879
law 12891
subst 12886 12878 1558 12890 12892
subst 12880 12881 1562 12885 12893
subst 12880 1562 1562 12155 12894
+ 1085 12589
+ 12878 5
= 12896 12897
+ 7522 12589
+ 12878 11
= 12899 12900
all 12901
spec 7533 1110 7534
spec 12902 1 12903
spec 12898 57 12904
subst 12877 12879 1562 12895 12905
= 2952 4518
refl 2952
law 12908
subst 12907 1904 1904 11488 12909
+ 0 1904
= 2952 12911
subst 12912 1085 1085 4550 12909
subst 12877 2952 2952 12910 12913
subst 12877 2952 1562 12906 12914
mp 2953 12876 12915
intro 12916
= 2950 0
* 1049 2948
+ 12919 7178
= 12920 0
= 0 1553
subst 12922 1553 1553 3827 3827
+ 1552 7178
= 12924 8008
refl 12924
law 12926
subst 12925 7178 1 7184 12927
= 12920 7188
= 12919 1063
refl 12919
law 12931
subst 12930 2948 1149 3284 12932
refl 12920
law 12934
subst 12929 12919 1552 12933 12935
subst 12921 12924 1553 12928 12936
subst 12921 1553 1553 12923 12937
+ 1071 7503
+ 12919 5
= 12939 12940
+ 10083 7503
+ 12919 11
= 12942 12943
all 12944
spec 10094 1106 10095
spec 12945 1 12946
spec 12941 1 12947
subst 12918 12920 1553 12938 12948
= 2950 3777
refl 2950
law 12951
subst 12950 1110 1110 11473 12952
+ 0 1110
= 2950 12954
subst 12955 1071 1071 4535 12952
subst 12918 2950 2950 12953 12956
subst 12918 2950 1553 12949 12957
mp 2951 12917 12958
intro 12959
= 2948 0
+ 7061 1106
= 12962 0
+ 1 1102
* 1049 12964
+ 12965 3487
= 12966 0
= 0 1149
subst 12968 1149 1149 3812 3812
+ 1105 3487
= 12970 8084
refl 12970
law 12972
subst 12971 3487 57 3491 12973
= 12966 6960
= 12965 1063
spec 6 1102 3284
refl 12965
law 12978
subst 12976 12964 1102 12977 12979
refl 12966
law 12981
subst 12975 12965 1105 12980 12982
subst 12967 12970 1149 12974 12983
subst 12967 1149 1149 12969 12984
+ 7061 8084
+ 12965 222
= 12986 12987
+ 7088 8084
+ 12965 11
= 12989 12990
all 12991
spec 7099 1102 7100
spec 12992 57 12993
spec 12988 1 12994
subst 12963 12966 1149 12985 12995
= 12962 7105
refl 12962
law 12998
subst 12997 1106 1106 8382 12999
= 2948 10671
refl 2948
law 13002
subst 13001 57 7061 7126 13003
subst 12961 12962 12962 13000 13004
subst 12961 12962 1149 12996 13005
mp 2949 12960 13006
intro 13007
= 2945 0
+ 2943 7061
= 13010 0
* 1049 11414
+ 13012 6652
= 13013 0
= 0 2946
subst 13015 2946 2946 11563 11563
+ 2942 6652
= 13017 12682
refl 13017
law 13019
subst 13018 6652 57 6653 13020
= 13013 6827
= 13012 1063
refl 13012
law 13024
subst 13023 11414 2939 11415 13025
refl 13013
law 13027
subst 13022 13012 2942 13026 13028
subst 13014 13017 2946 13021 13029
subst 13014 2946 2946 13016 13030
+ 2943 7573
+ 13012 5
= 13032 13033
+ 2942 8
+ 13035 7573
+ 13012 11
= 13036 13037
all 13038
+ 13035 1053
+ 2939 20
* 1049 13041
+ 13042 11
= 13040 13043
all 13044
all 13045
spec 1061 2939 3284
spec 13046 1 13047
spec 13039 1 13048
spec 13034 57 13049
subst 13011 13013 2946 13031 13050
subst 11406 57 7061 7126 11408
= 2945 1046
refl 2943
law 13054
subst 13053 2943 2943 13055 11408
subst 13009 2945 13010 13052 13056
subst 13009 13010 2946 13051 13057
mp 2947 13008 13058
intro 13059
= 2941 0
* 1049 2937
+ 13062 7605
= 13063 0
= 2943 0
+ 2943 1
spec 3 2943 3284
= 13066 11405
refl 13066
law 13069
subst 13068 1 1 3709 13070
= 2943 2
= 0 2943
spec 3 2942 3284
subst 13073 2943 2942 13074 13055
subst 13072 2942 2943 13075 13055
subst 13065 13066 13066 13071 13076
subst 13065 13066 2943 13067 13077
+ 2942 7605
= 13079 12682
refl 13079
law 13081
subst 13080 7605 1 7624 13082
= 13063 7628
= 13062 1063
refl 13062
law 13086
subst 13085 2937 2939 3284 13087
refl 13063
law 13089
subst 13084 13062 2942 13088 13090
subst 13064 13079 2943 13083 13091
subst 13064 2943 2943 13078 13092
* 1071 12260
+ 13062 3701
= 13094 13095
spec 7647 2933 7648
spec 13096 1 13097
subst 13061 13063 2943 13093 13098
subst 11412 2939 2939 11548 11553
subst 13061 2941 2943 13099 13100
mp 2944 13060 13101
intro 13102
= 2937 0
* 1049 2935
+ 13105 7605
= 13106 0
= 0 2939
spec 3 2938 3284
subst 13108 2939 2938 13109 11548
subst 11421 2938 2939 13110 11548
subst 11413 11414 11414 11420 13111
subst 11413 11414 2939 11415 13112
+ 2938 7605
= 13114 12260
refl 13114
law 13116
subst 13115 7605 1 7624 13117
= 13106 7628
= 13105 1063
refl 13105
law 13121
subst 13120 2935 2933 3284 13122
refl 13106
law 13124
subst 13119 13105 2938 13123 13125
subst 13107 13114 2939 13118 13126
subst 13107 2939 2939 13113 13127
* 1071 12312
+ 13105 3701
= 13129 13130
spec 7647 2927 7648
spec 13131 1 13132
subst 13104 13106 2939 13128 13133
subst 11423 2933 2933 11533 11538
subst 13104 2937 2939 13134 13135
mp 2940 13103 13136
intro 13137
= 2935 0
* 1049 2924
+ 13140 3784
= 13141 0
+ 2929 1071
= 13143 0
+ 2930 0
= 2931 13145
refl 2931
law 13147
subst 13146 1071 1071 4535 13148
= 13143 10175
= 0 2930
spec 3 2929 3284
refl 2930
law 13153
subst 13151 2930 2929 13152 13154
refl 13143
law 13156
subst 13150 2929 2930 13155 13157
subst 13144 2931 2931 13149 13158
subst 13144 2931 2933 3284 13159
+ 2929 3784
= 13161 12328
refl 13161
law 13163
subst 13162 3784 1071 3785 13164
= 13141 10193
= 13140 1063
refl 13140
law 13168
subst 13167 2924 1918 3284 13169
refl 13141
law 13171
subst 13166 13140 2929 13170 13172
subst 13142 13161 13143 13165 13173
subst 13142 13143 2933 13160 13174
* 1071 12387
+ 13140 3701
= 13176 13177
spec 7647 1910 7648
spec 13178 57 13179
subst 13139 13141 2933 13175 13180
subst 11434 2927 2927 11518 11523
subst 13139 2935 2933 13181 13182
mp 2936 13138 13183
intro 13184
= 2931 0
+ 12307 7178
= 13187 0
+ 2932 7178
= 13189 12312
refl 13189
law 13191
subst 13190 7178 1 7184 13192
= 13187 7188
refl 13187
law 13195
subst 13194 12307 2932 12319 13196
subst 13188 13189 2933 13193 13197
subst 13188 2933 2933 12311 13198
+ 2930 6799
+ 12307 5
= 13200 13201
+ 2929 8
+ 13203 6799
+ 12307 11
= 13204 13205
all 13206
+ 13203 1053
+ 1918 20
* 1049 13209
+ 13210 11
= 13208 13211
all 13212
all 13213
spec 1061 1918 3284
spec 13214 57 13215
spec 13207 1 13216
spec 13202 1 13217
subst 13186 13187 2933 13199 13218
= 2931 10175
subst 13220 2930 2930 13154 13148
subst 13186 2931 2931 13149 13221
subst 13186 2931 2933 13219 13222
mp 2934 13185 13223
intro 13224
= 2926 0
+ 1918 7061
= 13227 0
* 1049 11445
+ 13229 6652
= 13230 0
= 0 2927
subst 13232 2927 2927 11518 11518
+ 1917 6652
= 13234 12387
refl 13234
law 13236
subst 13235 6652 57 6653 13237
= 13230 6827
= 13229 1063
refl 13229
law 13241
subst 13240 11445 1910 11446 13242
refl 13230
law 13244
subst 13239 13229 1917 13243 13245
subst 13231 13234 2927 13238 13246
subst 13231 2927 2927 13233 13247
+ 1918 7573
+ 13229 5
= 13249 13250
+ 12071 7573
+ 13229 11
= 13252 13253
all 13254
spec 12082 1 12083
spec 13255 1 13256
spec 13251 57 13257
subst 13228 13230 2927 13248 13258
subst 11437 57 7061 7126 11439
= 2926 1046
subst 13261 1918 1918 12385 11439
subst 13226 2926 13227 13260 13262
subst 13226 13227 2927 13259 13263
mp 2928 13225 13264
intro 13265
= 2924 0
* 1049 1912
+ 13268 7605
= 13269 0
= 1918 0
+ 1918 1
spec 3 1918 3284
= 13272 11436
refl 13272
law 13275
subst 13274 1 1 3709 13276
= 1918 2
spec 3 1917 3284
subst 12383 1918 1917 13279 12385
subst 13278 1917 1918 13280 12385
subst 13271 13272 13272 13277 13281
subst 13271 13272 1918 13273 13282
+ 1917 7605
= 13284 12387
refl 13284
law 13286
subst 13285 7605 1 7624 13287
= 13269 7628
= 13268 1063
refl 13268
law 13291
subst 13290 1912 1910 3284 13292
refl 13269
law 13294
subst 13289 13268 1917 13293 13295
subst 13270 13284 1918 13288 13296
subst 13270 1918 1918 13283 13297
* 1071 12463
+ 13268 3701
= 13299 13300
spec 7647 1904 7648
spec 13301 1 13302
subst 13267 13269 1918 13298 13303
subst 11443 1910 1910 11503 11508
subst 13267 2924 1918 13304 13305
mp 2925 13266 13306
intro 13307
= 2920 0
+ 1889 7061
= 13310 0
+ 1878 1
* 1049 13312
+ 13313 1069
= 13314 0
+ 1883 1049
= 13316 0
* 1049 2918
+ 13318 1
= 13319 0
= 0 2922
subst 13321 2922 2922 10509 10509
+ 2921 0
= 2922 13323
subst 13324 1 1 3709 10509
= 13319 2
= 13318 1063
refl 13318
law 13328
subst 13327 2918 1970 3284 13329
refl 13319
law 13331
subst 13326 13318 2921 13330 13332
subst 13320 2922 2922 13325 13333
subst 13320 2922 2922 13322 13334
spec 1067 1878 3284
subst 13317 13319 2922 13335 13336
+ 1883 1069
= 13338 11927
refl 13338
law 13340
subst 13339 1069 1049 6898 13341
= 13314 6902
= 13313 1063
spec 3 1878 3284
refl 13313
law 13346
subst 13344 13312 1878 13345 13347
refl 13314
law 13349
subst 13343 13313 1883 13348 13350
subst 13315 13338 13316 13342 13351
subst 13315 13316 2922 13337 13352
+ 1889 7573
+ 13313 222
= 13354 13355
+ 12346 7573
+ 13313 11
= 13357 13358
all 13359
spec 12357 1 12358
spec 13360 57 13361
spec 13356 57 13362
subst 13311 13314 2922 13353 13363
= 2920 12363
refl 2920
law 13366
subst 13365 57 7061 7126 13367
= 2920 1046
subst 13369 1889 1889 9039 13367
subst 13309 2920 13310 13368 13370
subst 13309 13310 2922 13364 13371
mp 2923 13308 13372
intro 13373
= 2918 0
+ 1878 7061
= 13376 0
+ 1867 1
* 1049 13378
+ 13379 1069
= 13380 0
+ 1872 1049
= 13382 0
* 1049 2916
+ 13384 1
= 13385 0
= 0 1970
subst 13387 1970 1970 10564 10564
+ 1969 0
= 1970 13389
subst 13390 1 1 3709 10564
= 13385 2
= 13384 1063
refl 13384
law 13394
subst 13393 2916 1962 3284 13395
refl 13385
law 13397
subst 13392 13384 1969 13396 13398
subst 13386 1970 1970 13391 13399
subst 13386 1970 1970 13388 13400
spec 1067 1867 3284
subst 13383 13385 1970 13401 13402
+ 1872 1069
= 13404 11968
refl 13404
law 13406
subst 13405 1069 1049 6898 13407
= 13380 6902
= 13379 1063
spec 3 1867 3284
refl 13379
law 13412
subst 13410 13378 1867 13411 13413
refl 13380
law 13415
subst 13409 13379 1872 13414 13416
subst 13381 13404 13382 13408 13417
subst 13381 13382 1970 13403 13418
+ 1878 7573
+ 13379 222
= 13420 13421
+ 12421 7573
+ 13379 11
= 13423 13424
all 13425
spec 12432 1 12433
spec 13426 57 13427
spec 13422 57 13428
subst 13377 13380 1970 13419 13429
= 2918 12438
refl 2918
law 13432
subst 13431 57 7061 7126 13433
= 2918 1046
subst 13435 1878 1878 9024 13433
subst 13375 2918 13376 13434 13436
subst 13375 13376 1970 13430 13437
mp 2919 13374 13438
intro 13439
= 2916 0
+ 1867 7061
= 13442 0
* 1049 8960
+ 13444 1069
= 13445 0
+ 1863 1049
= 13447 0
* 1049 1957
+ 13449 1
= 13450 0
= 0 1962
subst 13452 1962 1962 10619 10619
+ 1961 0
= 1962 13454
subst 13455 1 1 3709 10619
= 13450 2
= 13449 1063
refl 13449
law 13459
subst 13458 1957 1958 3284 13460
refl 13450
law 13462
subst 13457 13449 1961 13461 13463
subst 13451 1962 1962 13456 13464
subst 13451 1962 1962 13453 13465
spec 1067 1155 3284
subst 13448 13450 1962 13466 13467
+ 1863 1069
= 13469 12022
refl 13469
law 13471
subst 13470 1069 1049 6898 13472
= 13445 6902
= 13444 1063
refl 13444
law 13476
subst 13475 8960 1155 8961 13477
refl 13445
law 13479
subst 13474 13444 1863 13478 13480
subst 13446 13469 13447 13473 13481
subst 13446 13447 1962 13468 13482
+ 1867 7573
+ 13444 222
= 13484 13485
+ 12552 7573
+ 13444 11
= 13487 13488
all 13489
spec 12563 1 12564
spec 13490 57 13491
spec 13486 57 13492
subst 13443 13445 1962 13483 13493
= 2916 12569
refl 2916
law 13496
subst 13495 57 7061 7126 13497
= 2916 1046
subst 13499 1867 1867 9009 13497
subst 13441 2916 13442 13498 13500
subst 13441 13442 1962 13494 13501
mp 2917 13440 13502
intro 13503
= 2914 0
* 1049 2912
+ 13506 6652
= 13507 0
+ 1883 6652
= 13509 11927
refl 13509
law 13511
subst 13510 6652 57 6653 13512
= 13507 6827
= 13506 1063
refl 13506
law 13516
subst 13515 2912 1878 3284 13517
refl 13507
law 13519
subst 13514 13506 1883 13518 13520
subst 13508 13509 1889 13513 13521
subst 13508 1889 1889 12631 13522
+ 2814 7430
+ 13506 5
= 13524 13525
+ 2813 8
+ 13527 7430
+ 13506 11
= 13528 13529
all 13530
+ 13527 1053
+ 2810 20
* 1049 13533
+ 13534 11
= 13532 13535
all 13536
all 13537
spec 1061 2810 3284
spec 13538 1553 13539
spec 13531 1 13540
spec 13526 57 13541
subst 13505 13507 1889 13523 13542
subst 11280 1562 1562 3842 11282
= 2914 11284
refl 2814
law 13546
subst 13545 2814 2814 13547 11282
subst 13505 2914 2914 13544 13548
subst 13505 2914 1889 13543 13549
mp 2915 13504 13550
intro 13551
= 2912 0
* 1049 2910
+ 13554 3487
= 13555 0
= 0 1878
subst 13557 1878 1878 9024 9024
+ 1872 3487
= 13559 11968
refl 13559
law 13561
subst 13560 3487 57 3491 13562
= 13555 6960
= 13554 1063
refl 13554
law 13566
subst 13565 2910 1867 3284 13567
refl 13555
law 13569
subst 13564 13554 1872 13568 13570
subst 13556 13559 1878 13563 13571
subst 13556 1878 1878 13558 13572
+ 2810 8008
+ 13554 222
= 13574 13575
+ 1743 8
+ 13577 8008
+ 13554 11
= 13578 13579
all 13580
+ 13577 1053
+ 1736 20
* 1049 13583
+ 13584 11
= 13582 13585
all 13586
all 13587
spec 1061 1736 3284
spec 13588 1149 13589
spec 13581 57 13590
spec 13576 1 13591
subst 13553 13555 1878 13573 13592
+ 2810 0
= 2912 13594
refl 2912
law 13596
subst 13595 1553 1553 3827 13597
+ 0 1553
= 2912 13599
subst 13600 2810 2810 8919 13597
subst 13553 2912 2912 13598 13601
subst 13553 2912 1878 13593 13602
mp 2913 13552 13603
intro 13604
= 2910 0
* 1049 1153
+ 13607 6652
= 13608 0
= 0 1867
subst 13610 1867 1867 9009 9009
+ 1863 6652
= 13612 12022
refl 13612
law 13614
subst 13613 6652 57 6653 13615
= 13608 6827
= 13607 1063
refl 13607
law 13619
subst 13618 1153 1155 3284 13620
refl 13608
law 13622
subst 13617 13607 1863 13621 13623
subst 13609 13612 1867 13616 13624
subst 13609 1867 1867 13611 13625
+ 1736 8084
+ 13607 5
= 13627 13628
+ 1735 8
+ 13630 8084
+ 13607 11
= 13631 13632
all 13633
+ 13630 1053
+ 1146 20
* 1049 13636
+ 13637 11
= 13635 13638
all 13639
all 13640
spec 1061 1146 3284
spec 13641 1102 13642
spec 13634 1 13643
spec 13629 57 13644
subst 13606 13608 1867 13626 13645
= 2910 8356
refl 2910
law 13648
subst 13647 1149 1149 3812 13649
= 2910 8110
subst 13651 1736 1736 8904 13649
subst 13606 2910 2910 13650 13652
subst 13606 2910 1867 13646 13653
mp 2911 13605 13654
intro 13655
* 11226 118
s 13657
= 10 13658
imp 13659 95
all 13660
imp 13661 95
* 0 13658
+ 13663 8
= 133 13664
imp 13665 95
all 13666
imp 13667 95
imp 13668 95
imp 13662 13669
imp 13670 95
imp 13671 95
all 13672
* 1943 118
spec 5337 13674 5350
+ 10753 0
= 13676 20
imp 13677 95
all 13678
imp 13679 95
* 2012 598
s 13681
s 13682
* 13683 133
s 13684
= 10 13685
imp 13686 95
all 13687
imp 13688 95
* 0 13685
+ 13690 8
= 261 13691
imp 13692 95
all 13693
imp 13694 95
imp 13695 95
imp 13689 13696
imp 13697 95
imp 13698 95
all 13699
spec 5391 2764 5404
= 10925 118
imp 13702 95
all 13703
imp 13704 95
* 1932 598
+ 13706 10704
+ 13707 0
= 13708 118
imp 13709 95
all 13710
imp 13711 95
= 10925 13707
imp 13713 95
all 13714
imp 13715 95
* 1932 605
+ 13717 11008
= 10930 13718
imp 13719 95
all 13720
imp 13721 95
+ 13718 0
= 13723 8
imp 13724 95
all 13725
imp 13726 95
imp 13727 10991
imp 13722 13728
* 1932 261
+ 13730 11225
spec 11004 13731 11005
spec 13729 20 13732
= 10753 13731
= 10729 0
imp 13735 10991
spec 116 10753 3284
spec 13736 13731 13737
* 1955 261
* 1955 0
* 1932 0
* 1943 0
+ 13741 13742
= 13740 13743
+ 1932 8
* 13745 0
+ 13741 65
= 13746 13747
all 13748
spec 86 1932 3284
spec 13749 1943 13750
spec 13744 261 13751
= 10729 5465
= 0 1955
= 1955 0
+ 1932 0
= 1955 13756
refl 1955
law 13758
subst 13757 1943 1943 11326 13759
+ 0 1943
= 1955 13761
= 1932 0
+ 1932 1
spec 3 1932 3284
= 13764 13756
refl 13764
law 13767
subst 13766 1 1 3709 13768
= 1932 2
= 1931 0
= 1934 3701
= 1926 0
+ 1921 0
= 1925 13774
refl 1925
law 13776
subst 13775 57 57 3695 13777
= 1926 1046
= 1920 0
= 1923 3701
= 1915 0
= 1914 11447
refl 1914
law 13784
subst 13783 57 57 3695 13785
= 1915 1046
refl 1915
law 13788
subst 13787 1909 1910 11501 13789
subst 13782 1914 1914 13786 13790
subst 13782 1914 1915 3284 13791
refl 1923
law 13793
subst 13781 1915 1915 13792 13794
* 0 1915
= 1920 13796
refl 1920
law 13798
subst 13797 1049 1071 3284 13799
subst 13780 1923 1923 13795 13800
subst 13780 1923 1921 3284 13801
refl 1926
law 13803
subst 13779 1920 1921 13802 13804
subst 13773 1925 1925 13778 13805
subst 13773 1925 1926 3284 13806
refl 1934
law 13808
subst 13772 1926 1926 13807 13809
* 0 1926
= 1931 13811
refl 1931
law 13813
subst 13812 1049 1071 3284 13814
subst 13771 1934 1934 13810 13815
subst 13771 1934 1932 3284 13816
refl 1932
law 13818
subst 13770 1931 1932 13817 13819
subst 13763 13764 13764 13769 13820
subst 13763 13764 1932 13765 13821
subst 13762 1932 1932 13822 13759
subst 13755 1955 1955 13760 13823
subst 13755 1955 1860 3284 13824
subst 13754 1955 1860 13825 13759
subst 10786 1860 1955 13826 10868
refl 10753
law 13828
subst 13753 1860 1955 13827 13829
subst 13735 13739 13731 13752 13830
mp 13734 13738 13831
mp 13716 13733 13832
+ 20 10704
+ 13834 0
= 13835 118
imp 13836 95
all 13837
imp 13838 95
= 13708 13834
imp 13840 95
all 13841
imp 13842 95
+ 118 11008
= 13723 13844
imp 13845 95
all 13846
imp 13847 95
+ 13844 0
= 13849 8
imp 13850 95
all 13851
imp 13852 95
imp 13853 13727
imp 13848 13854
* 1932 776
+ 13856 11029
+ 13857 0
= 13858 20
imp 13859 95
all 13860
imp 13861 95
= 13858 8
imp 13863 95
all 13864
imp 13865 95
imp 114 13866
imp 13862 13867
all 13868
+ 8 11225
spec 131 13731 3284
spec 13869 13870 13871
spec 13855 20 13872
+ 10704 0
= 13874 10704
imp 13875 95
all 13876
imp 13877 95
+ 13706 0
= 13879 20
imp 13880 95
all 13881
imp 13882 95
+ 13717 0
= 13884 118
imp 13885 95
all 13886
imp 13887 95
+ 11008 0
= 13889 8
imp 13890 95
all 13891
imp 13892 95
= 13723 141
imp 13894 95
all 13895
imp 13896 95
imp 13893 13897
imp 13888 13898
+ 13856 0
= 13900 133
imp 13901 95
all 13902
imp 13903 95
+ 13856 20
+ 13905 0
= 13906 5644
imp 13907 95
all 13908
imp 13909 95
imp 114 13910
imp 13904 13911
all 13912
* 1932 809
+ 13914 0
= 13915 118
imp 13916 95
all 13917
imp 13918 95
+ 13914 20
+ 13920 0
= 13921 141
imp 13922 95
all 13923
imp 13924 95
imp 114 13925
imp 13919 13926
all 13927
all 13928
spec 150 13730 3284
spec 13929 8 13930
spec 13913 11225 13931
spec 13899 11225 13932
= 13879 8
imp 13934 95
all 13935
imp 13936 95
= 13884 20
imp 13938 95
all 13939
imp 13940 95
= 13884 8
imp 13942 95
all 13943
imp 13944 95
imp 114 13945
imp 13941 13946
= 13900 20
imp 13948 95
all 13949
imp 13950 95
= 13900 8
imp 13952 95
all 13953
imp 13954 95
imp 114 13955
imp 13951 13956
all 13957
spec 131 13730 3284
spec 13958 0 13959
spec 13947 8 13960
* 2012 605
s 13962
s 13963
* 13964 261
s 13965
= 10 13966
imp 13967 95
all 13968
imp 13969 95
* 0 13966
+ 13971 8
= 598 13972
imp 13973 95
all 13974
imp 13975 95
imp 13976 95
imp 13970 13977
imp 13978 95
imp 13979 13945
imp 5771 13980
imp 4672 13981
* 2012 776
s 13983
s 13984
* 13985 20
s 13986
= 10 13987
imp 13988 95
all 13989
imp 13990 95
* 0 13987
+ 13992 8
= 605 13993
imp 13994 95
all 13995
imp 13996 95
imp 13997 95
imp 13991 13998
imp 13999 95
imp 14000 13955
imp 5812 14001
imp 4718 14002
all 14003
* 2012 809
s 14005
s 14006
* 14007 20
s 14008
= 10 14009
imp 14010 95
all 14011
imp 14012 95
* 0 14009
+ 14014 8
= 118 14015
imp 14016 95
all 14017
imp 14018 95
imp 14019 95
imp 14013 14020
imp 14021 95
= 13915 8
imp 14023 95
all 14024
imp 14025 95
imp 14022 14026
imp 5863 14027
imp 5838 14028
all 14029
all 14030
spec 2792 261 3284
spec 14031 133 14032
spec 14004 118 14033
spec 13982 0 14034
mp 4407 14035 3284
mp 5735 14036 3284
mp 13698 14037 3284
mp 13937 13961 14038
* 10705 133
s 14040
= 175 14041
imp 14042 95
all 14043
imp 14044 95
* 0 14041
+ 14046 20
= 261 14047
imp 14048 95
all 14049
imp 14050 95
imp 14051 95
imp 14045 14052
imp 14053 95
= 13874 4114
imp 14055 95
all 14056
imp 14057 95
+ 13682 0
= 14059 10704
imp 14060 95
all 14061
imp 14062 95
+ 13963 0
= 14064 11008
imp 14065 95
all 14066
imp 14067 95
= 13889 2193
imp 14069 95
all 14070
imp 14071 95
= 175 13966
imp 14073 95
all 14074
imp 14075 95
+ 13971 20
= 598 14077
imp 14078 95
all 14079
imp 14080 95
imp 14081 95
imp 14076 14082
imp 14083 95
* 11009 261
s 14085
= 10 14086
imp 14087 95
all 14088
imp 14089 95
* 0 14086
+ 14091 8
= 598 14092
imp 14093 95
all 14094
imp 14095 95
imp 14096 95
imp 14090 14097
imp 14098 95
imp 14099 114
imp 14084 14100
imp 14072 14101
imp 14068 14102
+ 13984 0
= 14104 11029
imp 14105 95
all 14106
imp 14107 95
+ 11029 0
= 14109 4024
imp 14110 95
all 14111
imp 14112 95
* 13985 598
s 14114
= 175 14115
imp 14116 95
all 14117
imp 14118 95
* 0 14115
+ 14120 20
= 605 14121
imp 14122 95
all 14123
imp 14124 95
imp 14125 95
imp 14119 14126
imp 14127 95
* 11030 598
s 14129
= 10 14130
imp 14131 95
all 14132
imp 14133 95
* 0 14130
+ 14135 8
= 605 14136
imp 14137 95
all 14138
imp 14139 95
imp 14140 95
imp 14134 14141
imp 14142 95
imp 14143 114
imp 14128 14144
imp 14113 14145
imp 14108 14146
all 14147
= 119 11051
imp 14149 95
all 14150
imp 14151 95
+ 11051 0
= 14153 4090
imp 14154 95
all 14155
imp 14156 95
* 11052 605
s 14158
= 10 14159
imp 14160 95
all 14161
imp 14162 95
* 0 14159
+ 14164 8
= 776 14165
imp 14166 95
all 14167
imp 14168 95
imp 14169 95
imp 14163 14170
imp 14171 95
imp 14172 114
imp 5714 14173
imp 14157 14174
imp 14152 14175
all 14176
all 14177
* 2012 261
s 14179
spec 6063 11225 6115
spec 14178 14180 14181
spec 14148 0 14182
spec 14103 8 14183
s 2012
+ 14185 0
= 14186 1943
imp 14187 95
all 14188
imp 14189 95
* 1943 8
= 14064 14191
imp 14192 95
all 14193
imp 14194 95
imp 6134 14195
imp 4672 14196
imp 14190 14197
* 2012 20
s 14199
+ 14200 0
= 14201 14191
imp 14202 95
all 14203
imp 14204 95
imp 114 14205
imp 260 14206
imp 14190 14207
all 14208
= 14186 118
imp 14210 95
all 14211
imp 14212 95
= 14201 154
imp 14214 95
all 14215
imp 14216 95
imp 114 14217
imp 260 14218
imp 14213 14219
all 14220
all 14221
spec 1143 2012 3284
spec 14222 1943 14223
spec 14209 261 14224
spec 14198 261 14225
+ 14185 2799
= 14227 1943
spec 14188 2799 3284
= 14227 0
= 0 1943
subst 14231 1943 1943 11326 11323
+ 1870 0
= 2807 14233
= 2799 0
+ 2796 0
= 2798 14236
refl 2798
law 14238
subst 14237 57 57 3695 14239
= 2799 1046
= 2795 0
= 2794 3701
= 1785 0
+ 1785 1
spec 3 1785 3284
+ 1785 0
= 14245 14247
refl 14245
law 14249
subst 14248 1 1 3709 14250
= 1785 2
= 1784 0
= 2072 3701
= 1094 0
+ 1094 1
spec 3 1094 3284
= 14256 6312
refl 14256
law 14259
subst 14258 1 1 3709 14260
= 1094 2
refl 1094
law 14263
subst 14262 1093 1094 6340 14264
subst 14255 14256 14256 14261 14265
subst 14255 14256 1094 14257 14266
refl 2072
law 14268
subst 14254 1094 1094 14267 14269
* 0 1094
= 1784 14271
refl 1784
law 14273
subst 14272 1049 1071 3284 14274
subst 14253 2072 2072 14270 14275
subst 14253 2072 1785 3284 14276
refl 1785
law 14278
subst 14252 1784 1785 14277 14279
subst 14244 14245 14245 14251 14280
subst 14244 14245 1785 14246 14281
refl 2794
law 14283
subst 14243 1785 1785 14282 14284
* 0 1785
= 2795 14286
refl 2795
law 14288
subst 14287 1049 1071 3284 14289
subst 14242 2794 2794 14285 14290
subst 14242 2794 2796 3284 14291
refl 2799
law 14293
subst 14241 2795 2796 14292 14294
subst 14235 2798 2798 14240 14295
subst 14235 2798 2799 3284 14296
refl 2807
law 14298
subst 14234 2799 2799 14297 14299
+ 0 2799
= 14227 14301
= 14185 0
spec 1047 2012 3284
subst 14303 2691 1870 3284 14304
= 14185 199
= 2012 0
= 2011 6191
refl 2011
law 14309
subst 14308 57 57 3695 14310
= 2012 1046
refl 2012
law 14313
subst 14312 2006 2007 6243 14314
subst 14307 2011 2011 14311 14315
subst 14307 2011 2012 3284 14316
refl 14185
law 14318
subst 14306 2012 2012 14317 14319
subst 14303 14185 1870 14305 14320
refl 14227
law 14322
subst 14302 14185 1870 14321 14323
subst 14230 2807 2807 14300 14324
subst 14230 2807 1943 3284 14325
subst 14230 1943 1943 14232 14326
mp 14228 14229 14327
intro 14328
mp 14190 14226 14329
mp 4407 14330 3284
mp 6123 14331 6420
mp 14063 14184 14332
= 11105 4114
imp 14334 95
all 14335
imp 14336 95
= 13874 10705
imp 14338 95
all 14339
imp 14340 95
= 13889 11009
imp 14342 95
all 14343
imp 14344 95
= 11110 8
imp 14346 95
all 14347
imp 14348 95
imp 14349 13893
imp 14345 14350
= 14109 20
imp 14352 95
all 14353
imp 14354 95
= 14109 8
imp 14356 95
all 14357
imp 14358 95
imp 114 14359
imp 14355 14360
all 14361
spec 131 11225 3284
spec 14362 11226 14363
spec 14351 4048 14364
spec 108 11225 3284
mp 14341 14365 14366
= 11232 1596
imp 14368 95
all 14369
imp 14370 95
= 11110 3972
imp 14372 95
all 14373
imp 14374 95
imp 6134 14375
imp 4672 14376
imp 14371 14377
= 11247 3972
imp 14379 95
all 14380
imp 14381 95
imp 114 14382
imp 260 14383
imp 14371 14384
all 14385
spec 11268 1596 11269
spec 14386 261 14387
spec 14378 261 14388
+ 11231 2843
= 14390 1596
spec 14369 2843 3284
= 14390 0
= 2855 11279
= 2843 0
+ 2838 0
= 2842 14396
refl 2842
law 14398
subst 14397 57 57 3695 14399
= 2843 1046
= 2837 0
= 2840 3701
= 2832 0
+ 2827 0
= 2831 14405
refl 2831
law 14407
subst 14406 57 57 3695 14408
= 2832 1046
= 2826 0
= 2829 3701
= 2821 0
+ 2818 0
= 2820 14414
refl 2820
law 14416
subst 14415 57 57 3695 14417
= 2821 1046
= 2817 0
= 2816 3701
= 1940 0
+ 1940 1
spec 3 1940 3284
= 14423 11291
refl 14423
law 14426
subst 14425 1 1 3709 14427
= 1940 2
refl 1940
law 14430
subst 14429 1939 1940 11321 14431
subst 14422 14423 14423 14428 14432
subst 14422 14423 1940 14424 14433
refl 2816
law 14435
subst 14421 1940 1940 14434 14436
* 0 1940
= 2817 14438
refl 2817
law 14440
subst 14439 1049 1071 3284 14441
subst 14420 2816 2816 14437 14442
subst 14420 2816 2818 3284 14443
refl 2821
law 14445
subst 14419 2817 2818 14444 14446
subst 14413 2820 2820 14418 14447
subst 14413 2820 2821 3284 14448
refl 2829
law 14450
subst 14412 2821 2821 14449 14451
* 0 2821
= 2826 14453
refl 2826
law 14455
subst 14454 1049 1071 3284 14456
subst 14411 2829 2829 14452 14457
subst 14411 2829 2827 3284 14458
refl 2832
law 14460
subst 14410 2826 2827 14459 14461
subst 14404 2831 2831 14409 14462
subst 14404 2831 2832 3284 14463
refl 2840
law 14465
subst 14403 2832 2832 14464 14466
* 0 2832
= 2837 14468
refl 2837
law 14470
subst 14469 1049 1071 3284 14471
subst 14402 2840 2840 14467 14472
subst 14402 2840 2838 3284 14473
refl 2843
law 14475
subst 14401 2837 2838 14474 14476
subst 14395 2842 2842 14400 14477
subst 14395 2842 2843 3284 14478
refl 2855
law 14480
subst 14394 2843 2843 14479 14481
+ 0 2843
= 14390 14483
refl 14390
law 14485
subst 14484 11231 2814 11330 14486
subst 14393 2855 2855 14482 14487
subst 14393 2855 1596 3284 14488
subst 14393 1596 1596 3921 14489
mp 14391 14392 14490
intro 14491
mp 14371 14389 14492
mp 4407 14493 3284
mp 6123 14494 6420
mp 14337 14367 14495
mp 14058 14333 14496
mp 13698 14497 3284
mp 14054 14498 3284
mp 210 14039 14499
mp 13883 13933 14500
spec 98 11225 3284
mp 13878 14501 14502
mp 13843 13873 14503
= 13870 20
= 13834 0
imp 14506 13853
spec 116 13870 3284
spec 14507 20 14508
= 222 10704
imp 14510 95
all 14511
imp 14512 95
* 10704 0
= 14514 4114
imp 14515 95
all 14516
imp 14517 95
imp 14518 95
imp 14513 14519
imp 14520 95
= 20 13870
imp 14521 14522
imp 14521 95
imp 14524 40
imp 14525 95
imp 14523 14526
= 751 10708
imp 14528 95
all 14529
imp 14530 95
+ 10713 118
= 261 14532
imp 14533 95
all 14534
imp 14535 95
imp 14536 95
imp 14531 14537
imp 14538 95
= 11110 2193
imp 14540 95
all 14541
imp 14542 95
= 751 14086
imp 14544 95
all 14545
imp 14546 95
+ 14091 118
= 598 14548
imp 14549 95
all 14550
imp 14551 95
imp 14552 95
imp 14547 14553
imp 14554 95
= 222 11008
imp 14556 95
all 14557
imp 14558 95
* 11008 0
= 14560 2193
imp 14561 95
all 14562
imp 14563 95
imp 14564 95
imp 14559 14565
imp 14566 95
= 0 13834
imp 14567 14568
imp 14567 95
imp 14570 6555
imp 14571 95
imp 14569 14572
imp 14573 95
imp 11025 14574
imp 14555 14575
imp 14543 14576
= 11150 4024
imp 14578 95
all 14579
imp 14580 95
= 175 14130
imp 14582 95
all 14583
imp 14584 95
+ 14135 20
= 605 14586
imp 14587 95
all 14588
imp 14589 95
imp 14590 95
imp 14585 14591
imp 14592 95
= 10 11161
imp 14594 95
all 14595
imp 14596 95
+ 11166 8
= 605 14598
imp 14599 95
all 14600
imp 14601 95
imp 14602 95
imp 14597 14603
imp 14604 95
= 222 11029
imp 14606 95
all 14607
imp 14608 95
* 11029 0
= 14610 4024
imp 14611 95
all 14612
imp 14613 95
imp 14614 95
imp 14609 14615
imp 14616 95
+ 8 11008
= 0 14618
imp 14617 14619
imp 14617 95
imp 14621 1017
imp 14622 95
imp 14620 14623
imp 14624 95
imp 14605 14625
imp 14593 14626
imp 14581 14627
all 14628
spec 5734 11225 3284
spec 14629 8 14630
spec 14577 20 14631
mp 14337 14632 14495
mp 14054 14633 3284
mp 14539 14634 3284
mp 14523 3284 3284
intro 14636
intro 14637
mp 14527 14635 14638
intro 14639
dne 14640
= 222 1943
imp 14642 95
all 14643
imp 14644 95
= 222 14191
imp 14646 95
all 14647
imp 14648 95
imp 331 14649
imp 14645 14650
spec 338 1943 3284
spec 14651 261 14652
spec 14643 1940 3284
= 2857 0
= 2857 222
refl 2857
law 14657
subst 14656 1940 1940 14434 14658
+ 0 1940
= 2857 14660
subst 14661 57 57 6658 14658
subst 14655 2857 2857 14659 14662
subst 14655 2857 1943 3284 14663
subst 14655 1943 1943 14232 14664
mp 2858 14654 14665
intro 14666
mp 14645 14653 14667
mp 4407 14668 3284
mp 14513 3284 14669
* 11225 1330
= 14671 4048
spec 14516 1330 3284
* 10704 1330
= 14674 0
* 261 1330
* 1943 14676
* 598 1330
* 1943 14678
= 14679 0
* 1330 261
* 1943 14681
* 1330 598
* 1943 14683
= 14684 0
* 2877 261
* 2877 598
= 14687 5465
= 2877 0
= 2877 13742
refl 2877
law 14691
subst 14690 1330 1330 5117 14692
= 2877 5121
subst 14694 1943 1943 11326 14692
subst 14689 2877 2877 14693 14695
subst 14689 2877 1596 3284 14696
subst 14689 1596 1596 3921 14697
refl 14686
law 14699
subst 14688 2877 1596 14698 14700
= 0 14687
* 2877 0
* 1330 0
* 1943 14704
= 14703 14705
* 14191 0
* 1943 65
= 14707 14708
all 14709
spec 92 1943 3284
spec 14710 1330 14711
spec 14706 261 14712
subst 14702 14686 14682 14713 14700
subst 14685 14686 4048 14701 14714
= 14679 13742
spec 6715 1330 6716
refl 14677
law 14718
subst 14716 14676 14681 14717 14719
subst 14680 14682 4048 14715 14720
* 1943 6714
= 14514 14722
spec 14710 261 14711
spec 14723 1330 14724
subst 14675 14677 4048 14721 14725
mp 14672 14673 14726
intro 14727
mp 14518 14670 14728
intro 14729
mp 14521 14641 14730
subst 6479 20 13870 14731 6733
mp 14505 14509 14732
mp 13839 14504 14733
mp 13712 13833 14734
mp 13705 3284 14735
intro 14736
gen 14737
mp 13700 13701 14738
intro 14739
dne 14740
mp 13680 3284 14741
intro 14742
gen 14743
mp 13673 13675 14744
intro 14745
dne 14746
intro 14747
intro 14748
intro 14749
gen 14750
gen 14751
gen 14752
gen 14753
mp 2909 13656 14754
intro 14755
* 1049 2861
* 1943 57
+ 14757 14758
= 14759 0
+ 2873 1943
= 14761 0
+ 2874 0
= 2875 14763
refl 2875
law 14765
subst 14764 1943 1943 11323 14766
= 14761 13761
= 0 2874
spec 3 2873 3284
refl 2874
law 14771
subst 14769 2874 2873 14770 14772
refl 14761
law 14774
subst 14768 2873 2874 14773 14775
subst 14762 2875 2875 14767 14776
subst 14762 2875 1596 3284 14777
+ 2873 14758
+ 2873 0
= 14779 14780
spec 59 1943 3284
refl 14779
law 14783
subst 14781 14758 1943 14782 14784
+ 0 14758
= 14759 14786
= 14757 1063
refl 14757
law 14789
subst 14788 2861 2537 3284 14790
refl 14759
law 14792
subst 14787 14757 2873 14791 14793
subst 14760 14779 14761 14785 14794
subst 14760 14761 1596 14778 14795
* 1943 7518
+ 14757 13742
= 14797 14798
* 1943 1075
* 1049 14191
+ 14801 13742
= 14800 14802
all 14803
spec 1081 1943 3284
spec 14804 1085 14805
spec 14799 57 14806
subst 14689 14759 1596 14796 14807
subst 14690 1330 1330 5114 14692
subst 14689 2877 1596 14808 14809
mp 2878 14756 14810
intro 14811
= 2875 0
* 1049 2871
+ 14814 6652
= 14815 0
= 14815 6827
= 14814 1063
refl 14814
law 14819
subst 14818 2871 1589 3284 14820
refl 14815
law 14822
subst 14817 14814 1592 14821 14823
subst 14816 6821 1596 6826 14824
subst 14816 1596 1596 6820 14825
+ 1939 0
+ 2874 14827
+ 14814 5
= 14828 14829
+ 2873 8
+ 14831 14827
+ 14814 11
= 14832 14833
all 14834
+ 14831 1053
+ 2537 20
* 1049 14837
+ 14838 11
= 14836 14839
all 14840
all 14841
spec 1061 2537 3284
spec 14842 1744 14843
spec 14835 1 14844
spec 14830 57 14845
subst 14813 14815 1596 14826 14846
= 2875 13761
subst 14848 2874 2874 14772 14766
subst 14813 2875 2875 14767 14849
subst 14813 2875 1596 14847 14850
mp 2876 14812 14851
intro 14852
= 2871 0
* 1049 2869
+ 14855 7178
= 14856 0
= 14856 7188
= 14855 1063
refl 14855
law 14860
subst 14859 2869 1585 3284 14861
refl 14856
law 14863
subst 14858 14855 1588 14862 14864
subst 14857 7181 1589 7187 14865
subst 14857 1589 1589 6876 14866
+ 2537 10485
+ 14855 5
= 14868 14869
+ 2536 8
+ 14871 10485
+ 14855 11
= 14872 14873
all 14874
+ 14871 1053
+ 2147 20
* 1049 14877
+ 14878 11
= 14876 14879
all 14880
all 14881
spec 1061 2147 3284
spec 14882 1736 14883
spec 14875 1 14884
spec 14870 1 14885
subst 14854 14856 1589 14867 14886
+ 2537 0
= 2871 14888
refl 2871
law 14890
subst 14889 1744 1744 11308 14891
+ 0 1744
= 2871 14893
refl 2537
law 14895
subst 14894 2537 2537 14896 14891
subst 14854 2871 2871 14892 14897
subst 14854 2871 1589 14887 14898
mp 2872 14853 14899
intro 14900
= 2869 0
* 1049 2867
+ 14903 7178
= 14904 0
= 14904 7188
= 14903 1063
refl 14903
law 14908
subst 14907 2867 1579 3284 14909
refl 14904
law 14911
subst 14906 14903 1584 14910 14912
subst 14905 12741 1585 12745 14913
subst 14905 1585 1585 7239 14914
+ 2147 7446
+ 14903 5
= 14916 14917
+ 2146 8
+ 14919 7446
+ 14903 11
= 14920 14921
all 14922
+ 14919 1053
+ 1943 20
* 1049 14925
+ 14926 11
= 14924 14927
all 14928
all 14929
spec 1061 1943 3284
spec 14930 1146 14931
spec 14923 1 14932
spec 14918 1 14933
subst 14902 14904 1585 14915 14934
+ 2147 0
= 2869 14936
refl 2869
law 14938
subst 14937 1736 1736 8904 14939
= 2869 10561
refl 2147
law 14942
subst 14941 2147 2147 14943 14939
subst 14902 2869 2869 14940 14944
subst 14902 2869 1585 14935 14945
mp 2870 14901 14946
intro 14947
= 2867 0
* 1049 2865
+ 14950 1069
= 14951 0
= 14951 6902
= 14950 1063
refl 14950
law 14955
subst 14954 2865 1568 3284 14956
refl 14951
law 14958
subst 14953 14950 1575 14957 14959
subst 14952 12804 12782 12808 14960
subst 14952 12782 1579 12803 14961
+ 1943 7503
+ 14950 222
= 14963 14964
+ 1939 8
+ 14966 7503
+ 14950 11
= 14967 14968
all 14969
+ 14966 1053
+ 1744 20
* 1049 14972
+ 14973 11
= 14971 14974
all 14975
all 14976
spec 1061 1744 3284
spec 14977 1106 14978
spec 14970 57 14979
spec 14965 57 14980
subst 14949 14951 1579 14962 14981
+ 1943 0
= 2867 14983
refl 2867
law 14985
subst 14984 1146 1146 7500 14986
= 2867 10616
subst 14988 1943 1943 11323 14986
subst 14949 2867 2867 14987 14989
subst 14949 2867 1579 14982 14990
mp 2868 14948 14991
intro 14992
= 2865 0
* 1049 2863
+ 14995 7178
= 14996 0
= 14996 7188
= 14995 1063
refl 14995
law 15000
subst 14999 2863 1562 3284 15001
refl 14996
law 15003
subst 14998 14995 1567 15002 15004
subst 14997 12104 1568 12108 15005
subst 14997 1568 1568 7354 15006
+ 1744 8084
+ 14995 5
= 15008 15009
+ 13577 8084
+ 14995 11
= 15011 15012
all 15013
spec 13588 1102 13589
spec 15014 1 15015
spec 15010 1 15016
subst 14994 14996 1568 15007 15017
= 2865 8887
refl 2865
law 15020
subst 15019 1106 1106 8382 15021
= 2865 10671
subst 15023 1744 1744 11308 15021
subst 14994 2865 2865 15022 15024
subst 14994 2865 1568 15018 15025
mp 2866 14993 15026
intro 15027
= 2863 0
+ 7423 6652
= 15030 0
= 15030 6827
refl 15030
law 15033
subst 15032 7423 1558 7437 15034
subst 15031 12881 1562 12885 15035
subst 15031 1562 1562 12155 15036
+ 1736 6799
+ 7423 5
= 15038 15039
+ 13630 6799
+ 7423 11
= 15041 15042
all 15043
spec 13641 57 13642
spec 15044 1 15045
spec 15040 57 15046
subst 15029 15030 1562 15037 15047
= 2863 8356
refl 2863
law 15050
subst 15049 1102 1102 3797 15051
+ 0 1102
= 2863 15053
subst 15054 1736 1736 8904 15051
subst 15029 2863 2863 15052 15055
subst 15029 2863 1562 15048 15056
mp 2864 15028 15057
intro 15058
= 2861 0
* 1049 2859
* 1943 1
+ 15061 15062
= 15063 0
= 2537 0
+ 2537 1
spec 3 2537 3284
= 15066 14888
refl 15066
law 15069
subst 15068 1 1 3709 15070
= 2537 2
= 0 2537
spec 3 2536 3284
subst 15073 2537 2536 15074 14896
subst 15072 2536 2537 15075 14896
subst 15065 15066 15066 15071 15076
subst 15065 15066 2537 15067 15077
+ 2536 15062
+ 2536 0
= 15079 15080
spec 52 1943 3284
refl 15079
law 15083
subst 15081 15062 1 15082 15084
+ 0 15062
= 15063 15086
= 15061 1063
refl 15061
law 15089
subst 15088 2859 2147 3284 15090
refl 15063
law 15092
subst 15087 15061 2536 15091 15093
subst 15064 15079 2537 15085 15094
subst 15064 2537 2537 15078 15095
* 1943 9498
+ 15061 13742
= 15097 15098
spec 14804 1071 14805
spec 15099 1 15100
subst 15060 15063 2537 15096 15101
= 2861 13742
refl 2861
law 15104
subst 15103 1085 1085 4550 15105
subst 15060 2861 2537 15102 15106
mp 2862 15059 15107
intro 15108
= 2859 0
* 1049 14758
+ 15111 15062
= 15112 0
= 2147 0
+ 2147 1
spec 3 2147 3284
= 15115 14936
refl 15115
law 15118
subst 15117 1 1 3709 15119
= 2147 2
= 0 2147
spec 3 2146 3284
subst 15122 2147 2146 15123 14943
subst 15121 2146 2147 15124 14943
subst 15114 15115 15115 15120 15125
subst 15114 15115 2147 15116 15126
+ 2146 15062
+ 2146 0
= 15128 15129
refl 15128
law 15131
subst 15130 15062 1 15082 15132
= 15112 15086
= 15111 1063
refl 15111
law 15136
subst 15135 14758 1943 14782 15137
refl 15112
law 15139
subst 15134 15111 2146 15138 15140
subst 15113 15128 2147 15133 15141
subst 15113 2147 2147 15127 15142
* 1943 6799
+ 15111 13742
= 15144 15145
spec 14804 57 14805
spec 15146 1 15147
subst 15110 15112 2147 15143 15148
= 2859 13742
refl 2859
law 15151
subst 15150 1071 1071 4535 15152
subst 15110 2859 2147 15149 15153
mp 2860 15109 15154
intro 15155
+ 7061 1940
= 15157 0
+ 1 1744
* 1049 15159
+ 15160 3487
= 15161 0
subst 14231 1943 1943 11323 11323
+ 1939 3487
= 15164 14827
refl 15164
law 15166
subst 15165 3487 57 3491 15167
= 15161 6960
= 15160 1063
spec 6 1744 3284
refl 15160
law 15172
subst 15170 15159 1744 15171 15173
refl 15161
law 15175
subst 15169 15160 1939 15174 15176
subst 15162 15164 1943 15168 15177
subst 15162 1943 1943 15163 15178
+ 7061 14827
+ 15160 222
= 15180 15181
+ 7088 14827
+ 15160 11
= 15183 15184
all 15185
spec 7099 1744 7100
spec 15186 57 15187
spec 15182 1 15188
subst 15158 15161 1943 15179 15189
= 15157 7105
refl 15157
law 15192
subst 15191 1940 1940 14431 15193
subst 14661 57 7061 7126 14658
subst 14655 15157 15157 15194 15195
subst 14655 15157 1943 15190 15196
mp 2858 15156 15197
intro 15198
= 2855 0
* 1049 2853
+ 15201 6652
= 15202 0
= 15202 6827
= 15201 1063
refl 15201
law 15206
subst 15205 2853 1589 3284 15207
refl 15202
law 15209
subst 15204 15201 1592 15208 15210
subst 15203 6821 1596 6826 15211
subst 15203 1596 1596 6820 15212
+ 2837 0
+ 2814 15214
+ 15201 5
= 15215 15216
+ 13527 15214
+ 15201 11
= 15218 15219
all 15220
spec 13538 2832 13539
spec 15221 1 15222
spec 15217 57 15223
subst 15200 15202 1596 15213 15224
subst 14394 2843 2843 14476 14481
= 2855 14483
subst 15227 2814 2814 13547 14481
subst 15200 2855 2855 15226 15228
subst 15200 2855 1596 15225 15229
mp 2856 15199 15230
intro 15231
= 2853 0
* 1049 2851
+ 15234 1069
= 15235 0
= 15235 6902
= 15234 1063
refl 15234
law 15239
subst 15238 2851 2179 3284 15240
refl 15235
law 15242
subst 15237 15234 6869 15241 15243
subst 15236 6892 6870 6901 15244
subst 15236 6870 1589 6891 15245
+ 2826 0
+ 2810 15247
+ 15234 222
= 15248 15249
+ 13577 15247
+ 15234 11
= 15251 15252
all 15253
spec 13588 2821 13589
spec 15254 57 15255
spec 15250 57 15256
subst 15233 15235 1589 15246 15257
= 2853 13594
refl 2853
law 15260
subst 15259 2832 2832 14461 15261
+ 0 2832
= 2853 15263
subst 15264 2810 2810 8919 15261
subst 15233 2853 2853 15262 15265
subst 15233 2853 1589 15258 15266
mp 2854 15232 15267
intro 15268
= 2851 0
* 1049 2849
+ 15271 6652
= 15272 0
= 15272 6827
= 15271 1063
refl 15271
law 15276
subst 15275 2849 2175 3284 15277
refl 15272
law 15279
subst 15274 15271 2178 15278 15280
subst 15273 12007 2179 12011 15281
subst 15273 2179 2179 6953 15282
+ 2817 0
+ 1736 15284
+ 15271 5
= 15285 15286
+ 13630 15284
+ 15271 11
= 15288 15289
all 15290
spec 13641 1940 13642
spec 15291 1 15292
spec 15287 57 15293
subst 15270 15272 2179 15283 15294
= 2851 8356
refl 2851
law 15297
subst 15296 2821 2821 14446 15298
+ 0 2821
= 2851 15300
subst 15301 1736 1736 8904 15298
subst 15270 2851 2851 15299 15302
subst 15270 2851 2179 15295 15303
mp 2852 15269 15304
intro 15305
= 2849 0
* 1049 2847
+ 15308 3487
= 15309 0
= 15309 6960
= 15308 1063
refl 15308
law 15313
subst 15312 2847 1568 3284 15314
refl 15309
law 15316
subst 15311 15308 1575 15315 15317
subst 15310 7296 2175 7300 15318
subst 15310 2175 2175 7011 15319
+ 1146 14827
+ 15308 222
= 15321 15322
+ 1109 8
+ 15324 14827
+ 15308 11
= 15325 15326
all 15327
+ 15324 1053
+ 1106 20
* 1049 15330
+ 15331 11
= 15329 15332
all 15333
all 15334
spec 1061 1106 3284
spec 15335 1744 15336
spec 15328 57 15337
spec 15323 1 15338
subst 15307 15309 2175 15320 15339
+ 1146 0
= 2849 15341
refl 2849
law 15343
subst 15342 1940 1940 14431 15344
= 2849 14660
subst 15346 1146 1146 7500 15344
subst 15307 2849 2849 15345 15347
subst 15307 2849 2175 15340 15348
mp 2850 15306 15349
intro 15350
= 2847 0
* 1049 2845
+ 15353 7178
= 15354 0
= 15354 7188
= 15353 1063
refl 15353
law 15358
subst 15357 2845 1562 3284 15359
refl 15354
law 15361
subst 15356 15353 1567 15360 15362
subst 15355 12104 1568 12108 15363
subst 15355 1568 1568 7354 15364
+ 1106 10485
+ 15353 5
= 15366 15367
+ 1105 8
+ 15369 10485
+ 15353 11
= 15370 15371
all 15372
+ 15369 1053
+ 1102 20
* 1049 15375
+ 15376 11
= 15374 15377
all 15378
all 15379
spec 1061 1102 3284
spec 15380 1736 15381
spec 15373 1 15382
spec 15368 1 15383
subst 15352 15354 1568 15365 15384
= 2847 3768
refl 2847
law 15387
subst 15386 1744 1744 11308 15388
= 2847 14893
subst 15390 1106 1106 8382 15388
subst 15352 2847 2847 15389 15391
subst 15352 2847 1568 15385 15392
mp 2848 15351 15393
intro 15394
= 2845 0
* 1049 2706
+ 15397 3487
= 15398 0
= 15398 6960
= 15397 1063
refl 15397
law 15402
subst 15401 2706 1553 3284 15403
refl 15398
law 15405
subst 15400 15397 1558 15404 15406
subst 15399 12156 1562 12160 15407
subst 15399 1562 1562 12155 15408
+ 1102 7446
+ 15397 222
= 15410 15411
+ 10083 7446
+ 15397 11
= 15413 15414
all 15415
spec 10094 1146 10095
spec 15416 57 15417
spec 15412 1 15418
subst 15396 15398 1562 15409 15419
+ 1102 0
= 2845 15421
refl 2845
law 15423
subst 15422 1736 1736 8904 15424
= 2845 10561
subst 15426 1102 1102 3797 15424
subst 15396 2845 2845 15425 15427
subst 15396 2845 1562 15420 15428
mp 2846 15395 15429
intro 15430
= 2842 0
+ 2838 7061
= 15433 0
+ 2832 1
* 1049 15435
+ 15436 6652
= 15437 0
= 0 2843
subst 15439 2843 2843 14476 14476
+ 2837 6652
= 15441 15214
refl 15441
law 15443
subst 15442 6652 57 6653 15444
= 15437 6827
= 15436 1063
spec 3 2832 3284
refl 15436
law 15449
subst 15447 15435 2832 15448 15450
refl 15437
law 15452
subst 15446 15436 2837 15451 15453
subst 15438 15441 2843 15445 15454
subst 15438 2843 2843 15440 15455
+ 2838 7573
+ 15436 5
= 15457 15458
+ 2837 8
+ 15460 7573
+ 15436 11
= 15461 15462
all 15463
+ 15460 1053
+ 2832 20
* 1049 15466
+ 15467 11
= 15465 15468
all 15469
all 15470
spec 1061 2832 3284
spec 15471 1 15472
spec 15464 1 15473
spec 15459 57 15474
subst 15434 15437 2843 15456 15475
subst 14397 57 7061 7126 14399
= 2842 1046
refl 2838
law 15479
subst 15478 2838 2838 15480 14399
subst 15432 2842 15433 15477 15481
subst 15432 15433 2843 15476 15482
mp 2844 15431 15483
intro 15484
= 2840 0
* 1049 2829
+ 15487 3784
= 15488 0
+ 2834 1071
= 15490 0
+ 2835 0
= 2836 15492
refl 2836
law 15494
subst 15493 1071 1071 4535 15495
= 15490 10175
= 0 2835
spec 3 2834 3284
refl 2835
law 15500
subst 15498 2835 2834 15499 15501
refl 15490
law 15503
subst 15497 2834 2835 15502 15504
subst 15491 2836 2836 15496 15505
subst 15491 2836 2838 3284 15506
+ 2834 3784
+ 2834 0
= 15508 15509
refl 15508
law 15511
subst 15510 3784 1071 3785 15512
= 15488 10193
= 15487 1063
refl 15487
law 15516
subst 15515 2829 2827 3284 15517
refl 15488
law 15519
subst 15514 15487 2834 15518 15520
subst 15489 15508 15490 15513 15521
subst 15489 15490 2838 15507 15522
* 1071 15247
+ 15487 3701
= 15524 15525
spec 7647 2821 7648
spec 15526 57 15527
subst 15486 15488 2838 15523 15528
subst 14403 2832 2832 14461 14466
subst 15486 2840 2838 15529 15530
mp 2841 15485 15531
intro 15532
= 2836 0
* 1049 2831
+ 15535 7178
= 15536 0
= 0 2838
subst 15538 2838 2838 15480 15480
+ 2837 7178
= 15540 15214
refl 15540
law 15542
subst 15541 7178 1 7184 15543
= 15536 7188
= 15535 1063
refl 15535
law 15547
subst 15546 2831 2832 3284 15548
refl 15536
law 15550
subst 15545 15535 2837 15549 15551
subst 15537 15540 2838 15544 15552
subst 15537 2838 2838 15539 15553
+ 2835 6799
+ 15535 5
= 15555 15556
+ 2834 8
+ 15558 6799
+ 15535 11
= 15559 15560
all 15561
+ 15558 1053
+ 2827 20
* 1049 15564
+ 15565 11
= 15563 15566
all 15567
all 15568
spec 1061 2827 3284
spec 15569 57 15570
spec 15562 1 15571
spec 15557 1 15572
subst 15534 15536 2838 15554 15573
= 2836 10175
subst 15575 2835 2835 15501 15495
subst 15534 2836 2836 15496 15576
subst 15534 2836 2838 15574 15577
mp 2839 15533 15578
intro 15579
= 2831 0
+ 2827 7061
= 15582 0
+ 2821 1
* 1049 15584
+ 15585 6652
= 15586 0
= 0 2832
subst 15588 2832 2832 14461 14461
+ 2826 6652
= 15590 15247
refl 15590
law 15592
subst 15591 6652 57 6653 15593
= 15586 6827
= 15585 1063
spec 3 2821 3284
refl 15585
law 15598
subst 15596 15584 2821 15597 15599
refl 15586
law 15601
subst 15595 15585 2826 15600 15602
subst 15587 15590 2832 15594 15603
subst 15587 2832 2832 15589 15604
+ 2827 7573
+ 15585 5
= 15606 15607
+ 2826 8
+ 15609 7573
+ 15585 11
= 15610 15611
all 15612
+ 15609 1053
+ 2821 20
* 1049 15615
+ 15616 11
= 15614 15617
all 15618
all 15619
spec 1061 2821 3284
spec 15620 1 15621
spec 15613 1 15622
spec 15608 57 15623
subst 15583 15586 2832 15605 15624
subst 14406 57 7061 7126 14408
= 2831 1046
refl 2827
law 15628
subst 15627 2827 2827 15629 14408
subst 15581 2831 15582 15626 15630
subst 15581 15582 2832 15625 15631
mp 2833 15580 15632
intro 15633
= 2829 0
* 1049 2816
+ 15636 3784
= 15637 0
+ 2823 1071
= 15639 0
+ 2824 0
= 2825 15641
refl 2825
law 15643
subst 15642 1071 1071 4535 15644
= 15639 10175
= 0 2824
spec 3 2823 3284
refl 2824
law 15649
subst 15647 2824 2823 15648 15650
refl 15639
law 15652
subst 15646 2823 2824 15651 15653
subst 15640 2825 2825 15645 15654
subst 15640 2825 2827 3284 15655
+ 2823 3784
+ 2823 0
= 15657 15658
refl 15657
law 15660
subst 15659 3784 1071 3785 15661
= 15637 10193
= 15636 1063
refl 15636
law 15665
subst 15664 2816 2818 3284 15666
refl 15637
law 15668
subst 15663 15636 2823 15667 15669
subst 15638 15657 15639 15662 15670
subst 15638 15639 2827 15656 15671
* 1071 15284
+ 15636 3701
= 15673 15674
spec 7647 1940 7648
spec 15675 57 15676
subst 15635 15637 2827 15672 15677
subst 14412 2821 2821 14446 14451
subst 15635 2829 2827 15678 15679
mp 2830 15634 15680
intro 15681
= 2825 0
* 1049 2820
+ 15684 7178
= 15685 0
= 0 2827
subst 15687 2827 2827 15629 15629
+ 2826 7178
= 15689 15247
refl 15689
law 15691
subst 15690 7178 1 7184 15692
= 15685 7188
= 15684 1063
refl 15684
law 15696
subst 15695 2820 2821 3284 15697
refl 15685
law 15699
subst 15694 15684 2826 15698 15700
subst 15686 15689 2827 15693 15701
subst 15686 2827 2827 15688 15702
+ 2824 6799
+ 15684 5
= 15704 15705
+ 2823 8
+ 15707 6799
+ 15684 11
= 15708 15709
all 15710
+ 15707 1053
+ 2818 20
* 1049 15713
+ 15714 11
= 15712 15715
all 15716
all 15717
spec 1061 2818 3284
spec 15718 57 15719
spec 15711 1 15720
spec 15706 1 15721
subst 15683 15685 2827 15703 15722
= 2825 10175
subst 15724 2824 2824 15650 15644
subst 15683 2825 2825 15645 15725
subst 15683 2825 2827 15723 15726
mp 2828 15682 15727
intro 15728
= 2820 0
+ 2818 7061
= 15731 0
* 1049 14423
+ 15733 6652
= 15734 0
= 0 2821
subst 15736 2821 2821 14446 14446
+ 2817 6652
= 15738 15284
refl 15738
law 15740
subst 15739 6652 57 6653 15741
= 15734 6827
= 15733 1063
refl 15733
law 15745
subst 15744 14423 1940 14424 15746
refl 15734
law 15748
subst 15743 15733 2817 15747 15749
subst 15735 15738 2821 15742 15750
subst 15735 2821 2821 15737 15751
+ 2818 7573
+ 15733 5
= 15753 15754
+ 2817 8
+ 15756 7573
+ 15733 11
= 15757 15758
all 15759
+ 15756 1053
+ 1940 20
* 1049 15762
+ 15763 11
= 15761 15764
all 15765
all 15766
spec 1061 1940 3284
spec 15767 1 15768
spec 15760 1 15769
spec 15755 57 15770
subst 15732 15734 2821 15752 15771
subst 14415 57 7061 7126 14417
= 2820 1046
refl 2818
law 15775
subst 15774 2818 2818 15776 14417
subst 15730 2820 15731 15773 15777
subst 15730 15731 2821 15772 15778
mp 2822 15729 15779
intro 15780
= 2816 0
* 1049 1938
+ 15783 7605
= 15784 0
= 2818 0
+ 2818 1
spec 3 2818 3284
= 15787 14414
refl 15787
law 15790
subst 15789 1 1 3709 15791
= 2818 2
= 0 2818
spec 3 2817 3284
subst 15794 2818 2817 15795 15776
subst 15793 2817 2818 15796 15776
subst 15786 15787 15787 15792 15797
subst 15786 15787 2818 15788 15798
+ 2817 7605
= 15800 15284
refl 15800
law 15802
subst 15801 7605 1 7624 15803
= 15784 7628
= 15783 1063
refl 15783
law 15807
subst 15806 1938 1940 3284 15808
refl 15784
law 15810
subst 15805 15783 2817 15809 15811
subst 15785 15800 2818 15804 15812
subst 15785 2818 2818 15799 15813
* 1071 14827
+ 15783 3701
= 15815 15816
spec 7647 1744 7648
spec 15817 1 15818
subst 15782 15784 2818 15814 15819
subst 14421 1940 1940 14431 14436
subst 15782 2816 2818 15820 15821
mp 2819 15781 15822
intro 15823
= 2812 0
+ 1943 7061
= 15826 0
* 1049 11300
+ 15828 1069
= 15829 0
+ 1939 1049
= 15831 0
* 1049 2809
+ 15833 1
= 15834 0
= 0 2814
subst 15836 2814 2814 13547 13547
+ 2813 0
= 2814 15838
subst 15839 1 1 3709 13547
= 15834 2
= 15833 1063
refl 15833
law 15843
subst 15842 2809 2810 3284 15844
refl 15834
law 15846
subst 15841 15833 2813 15845 15847
subst 15835 2814 2814 15840 15848
subst 15835 2814 2814 15837 15849
spec 1067 1744 3284
subst 15832 15834 2814 15850 15851
+ 1939 1069
= 15853 14827
refl 15853
law 15855
subst 15854 1069 1049 6898 15856
= 15829 6902
= 15828 1063
refl 15828
law 15860
subst 15859 11300 1744 11301 15861
refl 15829
law 15863
subst 15858 15828 1939 15862 15864
subst 15830 15853 15831 15857 15865
subst 15830 15831 2814 15852 15866
+ 1943 7573
+ 15828 222
= 15868 15869
+ 14966 7573
+ 15828 11
= 15871 15872
all 15873
spec 14977 1 14978
spec 15874 57 15875
spec 15870 57 15876
subst 15827 15829 2814 15867 15877
= 2812 14983
refl 2812
law 15880
subst 15879 57 7061 7126 15881
= 2812 1046
subst 15883 1943 1943 11323 15881
subst 15825 2812 15826 15882 15884
subst 15825 15826 2814 15878 15885
mp 2815 15824 15886
intro 15887
= 2809 0
+ 1744 7061
= 15890 0
* 1049 8896
+ 15892 6652
= 15893 0
= 0 2810
subst 15895 2810 2810 8919 8919
+ 1743 6652
= 15897 10485
refl 15897
law 15899
subst 15898 6652 57 6653 15900
= 15893 6827
= 15892 1063
refl 15892
law 15904
subst 15903 8896 1736 8897 15905
refl 15893
law 15907
subst 15902 15892 1743 15906 15908
subst 15894 15897 2810 15901 15909
subst 15894 2810 2810 15896 15910
+ 1744 7573
+ 15892 5
= 15912 15913
+ 13577 7573
+ 15892 11
= 15915 15916
all 15917
spec 13588 1 13589
spec 15918 1 15919
spec 15914 57 15920
subst 15891 15893 2810 15911 15921
subst 8888 57 7061 7126 8890
= 2809 1046
subst 15924 1744 1744 11308 8890
subst 15889 2809 15890 15923 15925
subst 15889 15890 2810 15922 15926
mp 2811 15888 15927
intro 15928
= 2807 0
* 1049 2805
+ 15931 6652
= 15932 0
+ 1939 6652
= 15934 14827
refl 15934
law 15936
subst 15935 6652 57 6653 15937
= 15932 6827
= 15931 1063
refl 15931
law 15941
subst 15940 2805 1744 3284 15942
refl 15932
law 15944
subst 15939 15931 1939 15943 15945
subst 15933 15934 1943 15938 15946
subst 15933 1943 1943 15163 15947
+ 2795 0
+ 1870 15949
+ 15931 5
= 15950 15951
+ 1869 8
+ 15953 15949
+ 15931 11
= 15954 15955
all 15956
+ 15953 1053
+ 1864 20
* 1049 15959
+ 15960 11
= 15958 15961
all 15962
all 15963
spec 1061 1864 3284
spec 15964 1785 15965
spec 15957 1 15966
spec 15952 57 15967
subst 15930 15932 1943 15948 15968
subst 14234 2799 2799 14294 14299
= 2807 14301
refl 1870
law 15972
subst 15971 1870 1870 15973 14299
subst 15930 2807 2807 15970 15974
subst 15930 2807 1943 15969 15975
mp 2808 15929 15976
intro 15977
= 2805 0
* 1049 2803
+ 15980 7178
= 15981 0
= 0 1744
subst 15983 1744 1744 11308 11308
+ 1743 7178
= 15985 10485
refl 15985
law 15987
subst 15986 7178 1 7184 15988
= 15981 7188
= 15980 1063
refl 15980
law 15992
subst 15991 2803 1736 3284 15993
refl 15981
law 15995
subst 15990 15980 1743 15994 15996
subst 15982 15985 1744 15989 15997
subst 15982 1744 1744 15984 15998
+ 1784 0
+ 1864 16000
+ 15980 5
= 16001 16002
+ 12552 16000
+ 15980 11
= 16004 16005
all 16006
spec 12563 1094 12564
spec 16007 1 16008
spec 16003 1 16009
subst 15979 15981 1744 15999 16010
= 2805 8951
refl 2805
law 16013
subst 16012 1785 1785 14279 16014
+ 0 1785
= 2805 16016
refl 1864
law 16018
subst 16017 1864 1864 16019 16014
subst 15979 2805 2805 16015 16020
subst 15979 2805 1744 16011 16021
mp 2806 15978 16022
intro 16023
= 2803 0
* 1049 2801
+ 16026 7178
= 16027 0
= 0 1736
subst 16029 1736 1736 8904 8904
+ 1735 7178
= 16031 7446
refl 16031
law 16033
subst 16032 7178 1 7184 16034
= 16027 7188
= 16026 1063
refl 16026
law 16038
subst 16037 2801 1146 3284 16039
refl 16027
law 16041
subst 16036 16026 1735 16040 16042
subst 16028 16031 1736 16035 16043
subst 16028 1736 1736 16030 16044
+ 1155 9703
+ 16026 5
= 16046 16047
+ 10649 9703
+ 16026 11
= 16049 16050
all 16051
spec 10660 1088 10661
spec 16052 1 16053
spec 16048 1 16054
subst 16025 16027 1736 16045 16055
= 2803 8962
refl 2803
law 16058
subst 16057 1094 1094 14264 16059
+ 0 1094
= 2803 16061
subst 16062 1155 1155 8994 16059
subst 16025 2803 2803 16060 16063
subst 16025 2803 1736 16056 16064
mp 2804 16024 16065
intro 16066
= 2801 0
* 1049 1112
+ 16069 6652
= 16070 0
= 16070 6827
= 16069 1063
refl 16069
law 16074
subst 16073 1112 1106 3284 16075
refl 16070
law 16077
subst 16072 16069 1109 16076 16078
subst 16071 7502 1146 7507 16079
subst 16071 1146 1146 7501 16080
+ 1091 9498
+ 16069 5
= 16082 16083
+ 7465 9498
+ 16069 11
= 16085 16086
all 16087
spec 7476 1071 7477
spec 16088 1 16089
spec 16084 57 16090
subst 16068 16070 1146 16081 16091
= 2801 5095
refl 2801
law 16094
subst 16093 1088 1088 6327 16095
= 2801 9755
subst 16097 1091 1091 8979 16095
subst 16068 2801 2801 16096 16098
subst 16068 2801 1146 16092 16099
mp 2802 16067 16100
intro 16101
= 2798 0
+ 2796 7061
= 16104 0
* 1049 14245
+ 16106 6652
= 16107 0
= 0 2799
subst 16109 2799 2799 14294 14294
+ 2795 6652
= 16111 15949
refl 16111
law 16113
subst 16112 6652 57 6653 16114
= 16107 6827
= 16106 1063
refl 16106
law 16118
subst 16117 14245 1785 14246 16119
refl 16107
law 16121
subst 16116 16106 2795 16120 16122
subst 16108 16111 2799 16115 16123
subst 16108 2799 2799 16110 16124
+ 2796 7573
+ 16106 5
= 16126 16127
+ 2795 8
+ 16129 7573
+ 16106 11
= 16130 16131
all 16132
+ 16129 1053
+ 1785 20
* 1049 16135
+ 16136 11
= 16134 16137
all 16138
all 16139
spec 1061 1785 3284
spec 16140 1 16141
spec 16133 1 16142
spec 16128 57 16143
subst 16105 16107 2799 16125 16144
subst 14237 57 7061 7126 14239
= 2798 1046
refl 2796
law 16148
subst 16147 2796 2796 16149 14239
subst 16103 2798 16104 16146 16150
subst 16103 16104 2799 16145 16151
mp 2800 16102 16152
intro 16153
= 2794 0
* 1049 2072
+ 16156 7605
= 16157 0
= 2796 0
+ 2796 1
spec 3 2796 3284
= 16160 14236
refl 16160
law 16163
subst 16162 1 1 3709 16164
= 2796 2
= 0 2796
spec 3 2795 3284
subst 16167 2796 2795 16168 16149
subst 16166 2795 2796 16169 16149
subst 16159 16160 16160 16165 16170
subst 16159 16160 2796 16161 16171
+ 2795 7605
= 16173 15949
refl 16173
law 16175
subst 16174 7605 1 7624 16176
= 16157 7628
= 16156 1063
refl 16156
law 16180
subst 16179 2072 1785 3284 16181
refl 16157
law 16183
subst 16178 16156 2795 16182 16184
subst 16158 16173 2796 16177 16185
subst 16158 2796 2796 16172 16186
* 1071 16000
+ 16156 3701
= 16188 16189
spec 7647 1094 7648
spec 16190 1 16191
subst 16155 16157 2796 16187 16192
subst 14243 1785 1785 14279 14284
subst 16155 2794 2796 16193 16194
mp 2797 16154 16195
intro 16196
* 14180 118
s 16198
= 10 16199
imp 16200 95
all 16201
imp 16202 95
* 0 16199
+ 16204 8
= 133 16205
imp 16206 95
all 16207
imp 16208 95
imp 16209 95
imp 16203 16210
imp 16211 95
imp 16212 95
all 16213
* 2012 118
spec 5337 16215 5350
+ 13730 0
= 16217 20
imp 16218 95
all 16219
imp 16220 95
* 2042 598
s 16222
s 16223
* 16224 133
s 16225
= 10 16226
imp 16227 95
all 16228
imp 16229 95
* 0 16226
+ 16231 8
= 261 16232
imp 16233 95
all 16234
imp 16235 95
imp 16236 95
imp 16230 16237
imp 16238 95
imp 16239 95
all 16240
spec 5391 2651 5404
= 13879 118
imp 16243 95
all 16244
imp 16245 95
* 1989 598
+ 16247 13681
+ 16248 0
= 16249 118
imp 16250 95
all 16251
imp 16252 95
= 13879 16248
imp 16254 95
all 16255
imp 16256 95
* 1989 605
+ 16258 13962
= 13884 16259
imp 16260 95
all 16261
imp 16262 95
+ 16259 0
= 16264 8
imp 16265 95
all 16266
imp 16267 95
imp 16268 13945
imp 16263 16269
* 1989 261
+ 16271 14179
spec 13958 16272 13959
spec 16270 20 16273
= 13730 16272
= 13706 0
imp 16276 13945
spec 116 13730 3284
spec 16277 16272 16278
* 2024 261
* 2024 0
* 1989 0
* 2012 0
+ 16282 16283
= 16281 16284
+ 1989 8
* 16286 0
+ 16282 65
= 16287 16288
all 16289
spec 86 1989 3284
spec 16290 2012 16291
spec 16285 261 16292
= 13706 5465
= 0 2024
= 2024 0
+ 1989 0
= 2024 16297
refl 2024
law 16299
subst 16298 2012 2012 14317 16300
+ 0 2012
= 2024 16302
= 1989 0
+ 1984 0
= 1988 16305
refl 1988
law 16307
subst 16306 57 57 3695 16308
= 1989 1046
= 1983 0
= 1986 3701
= 1978 0
+ 1973 0
= 1977 16314
refl 1977
law 16316
subst 16315 57 57 3695 16317
= 1978 1046
= 1972 0
= 1975 3701
= 1967 0
= 1966 10611
refl 1966
law 16324
subst 16323 57 57 3695 16325
= 1967 1046
= 1961 0
= 1964 3701
= 1958 0
= 1957 8962
refl 1957
law 16332
subst 16331 57 57 3695 16333
= 1958 1046
subst 16335 1154 1155 8992 10674
subst 16330 1957 1957 16334 16336
subst 16330 1957 1958 3284 16337
refl 1964
law 16339
subst 16329 1958 1958 16338 16340
* 0 1958
= 1961 16342
refl 1961
law 16344
subst 16343 1049 1071 3284 16345
subst 16328 1964 1964 16341 16346
subst 16328 1964 1962 3284 16347
refl 1967
law 16349
subst 16327 1961 1962 16348 16350
subst 16322 1966 1966 16326 16351
subst 16322 1966 1967 3284 16352
refl 1975
law 16354
subst 16321 1967 1967 16353 16355
* 0 1967
= 1972 16357
refl 1972
law 16359
subst 16358 1049 1071 3284 16360
subst 16320 1975 1975 16356 16361
subst 16320 1975 1973 3284 16362
refl 1978
law 16364
subst 16319 1972 1973 16363 16365
subst 16313 1977 1977 16318 16366
subst 16313 1977 1978 3284 16367
refl 1986
law 16369
subst 16312 1978 1978 16368 16370
* 0 1978
= 1983 16372
refl 1983
law 16374
subst 16373 1049 1071 3284 16375
subst 16311 1986 1986 16371 16376
subst 16311 1986 1984 3284 16377
refl 1989
law 16379
subst 16310 1983 1984 16378 16380
subst 16304 1988 1988 16309 16381
subst 16304 1988 1989 3284 16382
subst 16303 1989 1989 16383 16300
subst 16296 2024 2024 16301 16384
subst 16296 2024 1932 3284 16385
subst 16295 2024 1932 16386 16300
subst 13763 1932 2024 16387 13822
refl 13730
law 16389
subst 16294 1932 2024 16388 16390
subst 16276 16280 16272 16293 16391
mp 16275 16279 16392
mp 16257 16274 16393
+ 20 13681
+ 16395 0
= 16396 118
imp 16397 95
all 16398
imp 16399 95
= 16249 16395
imp 16401 95
all 16402
imp 16403 95
+ 118 13962
= 16264 16405
imp 16406 95
all 16407
imp 16408 95
+ 16405 0
= 16410 8
imp 16411 95
all 16412
imp 16413 95
imp 16414 16268
imp 16409 16415
* 1989 776
+ 16417 13983
+ 16418 0
= 16419 20
imp 16420 95
all 16421
imp 16422 95
= 16419 8
imp 16424 95
all 16425
imp 16426 95
imp 114 16427
imp 16423 16428
all 16429
+ 8 14179
spec 131 16272 3284
spec 16430 16431 16432
spec 16416 20 16433
+ 13681 0
= 16435 13681
imp 16436 95
all 16437
imp 16438 95
+ 16247 0
= 16440 20
imp 16441 95
all 16442
imp 16443 95
+ 16258 0
= 16445 118
imp 16446 95
all 16447
imp 16448 95
+ 13962 0
= 16450 8
imp 16451 95
all 16452
imp 16453 95
= 16264 141
imp 16455 95
all 16456
imp 16457 95
imp 16454 16458
imp 16449 16459
+ 16417 0
= 16461 133
imp 16462 95
all 16463
imp 16464 95
+ 16417 20
+ 16466 0
= 16467 5644
imp 16468 95
all 16469
imp 16470 95
imp 114 16471
imp 16465 16472
all 16473
* 1989 809
+ 16475 0
= 16476 118
imp 16477 95
all 16478
imp 16479 95
+ 16475 20
+ 16481 0
= 16482 141
imp 16483 95
all 16484
imp 16485 95
imp 114 16486
imp 16480 16487
all 16488
all 16489
spec 150 16271 3284
spec 16490 8 16491
spec 16474 14179 16492
spec 16460 14179 16493
= 16440 8
imp 16495 95
all 16496
imp 16497 95
= 16445 20
imp 16499 95
all 16500
imp 16501 95
= 16445 8
imp 16503 95
all 16504
imp 16505 95
imp 114 16506
imp 16502 16507
= 16461 20
imp 16509 95
all 16510
imp 16511 95
= 16461 8
imp 16513 95
all 16514
imp 16515 95
imp 114 16516
imp 16512 16517
all 16518
spec 131 16271 3284
spec 16519 0 16520
spec 16508 8 16521
* 2042 605
s 16523
s 16524
* 16525 261
s 16526
= 10 16527
imp 16528 95
all 16529
imp 16530 95
* 0 16527
+ 16532 8
= 598 16533
imp 16534 95
all 16535
imp 16536 95
imp 16537 95
imp 16531 16538
imp 16539 95
imp 16540 16506
imp 5771 16541
imp 4672 16542
* 2042 776
s 16544
s 16545
* 16546 20
s 16547
= 10 16548
imp 16549 95
all 16550
imp 16551 95
* 0 16548
+ 16553 8
= 605 16554
imp 16555 95
all 16556
imp 16557 95
imp 16558 95
imp 16552 16559
imp 16560 95
imp 16561 16516
imp 5812 16562
imp 4718 16563
all 16564
* 2042 809
s 16566
s 16567
* 16568 20
s 16569
= 10 16570
imp 16571 95
all 16572
imp 16573 95
* 0 16570
+ 16575 8
= 118 16576
imp 16577 95
all 16578
imp 16579 95
imp 16580 95
imp 16574 16581
imp 16582 95
= 16476 8
imp 16584 95
all 16585
imp 16586 95
imp 16583 16587
imp 5863 16588
imp 5838 16589
all 16590
all 16591
spec 2679 261 3284
spec 16592 133 16593
spec 16565 118 16594
spec 16543 0 16595
mp 4407 16596 3284
mp 5735 16597 3284
mp 16239 16598 3284
mp 16498 16522 16599
* 13682 133
s 16601
= 175 16602
imp 16603 95
all 16604
imp 16605 95
* 0 16602
+ 16607 20
= 261 16608
imp 16609 95
all 16610
imp 16611 95
imp 16612 95
imp 16606 16613
imp 16614 95
= 16435 4114
imp 16616 95
all 16617
imp 16618 95
+ 16223 0
= 16620 13681
imp 16621 95
all 16622
imp 16623 95
+ 16524 0
= 16625 13962
imp 16626 95
all 16627
imp 16628 95
= 16450 2193
imp 16630 95
all 16631
imp 16632 95
= 175 16527
imp 16634 95
all 16635
imp 16636 95
+ 16532 20
= 598 16638
imp 16639 95
all 16640
imp 16641 95
imp 16642 95
imp 16637 16643
imp 16644 95
* 13963 261
s 16646
= 10 16647
imp 16648 95
all 16649
imp 16650 95
* 0 16647
+ 16652 8
= 598 16653
imp 16654 95
all 16655
imp 16656 95
imp 16657 95
imp 16651 16658
imp 16659 95
imp 16660 114
imp 16645 16661
imp 16633 16662
imp 16629 16663
+ 16545 0
= 16665 13983
imp 16666 95
all 16667
imp 16668 95
+ 13983 0
= 16670 4024
imp 16671 95
all 16672
imp 16673 95
* 16546 598
s 16675
= 175 16676
imp 16677 95
all 16678
imp 16679 95
* 0 16676
+ 16681 20
= 605 16682
imp 16683 95
all 16684
imp 16685 95
imp 16686 95
imp 16680 16687
imp 16688 95
* 13984 598
s 16690
= 10 16691
imp 16692 95
all 16693
imp 16694 95
* 0 16691
+ 16696 8
= 605 16697
imp 16698 95
all 16699
imp 16700 95
imp 16701 95
imp 16695 16702
imp 16703 95
imp 16704 114
imp 16689 16705
imp 16674 16706
imp 16669 16707
all 16708
= 119 14005
imp 16710 95
all 16711
imp 16712 95
+ 14005 0
= 16714 4090
imp 16715 95
all 16716
imp 16717 95
* 14006 605
s 16719
= 10 16720
imp 16721 95
all 16722
imp 16723 95
* 0 16720
+ 16725 8
= 776 16726
imp 16727 95
all 16728
imp 16729 95
imp 16730 95
imp 16724 16731
imp 16732 95
imp 16733 114
imp 5714 16734
imp 16718 16735
imp 16713 16736
all 16737
all 16738
* 2042 261
s 16740
spec 6063 14179 6115
spec 16739 16741 16742
spec 16709 0 16743
spec 16664 8 16744
s 2042
+ 16746 0
= 16747 2012
imp 16748 95
all 16749
imp 16750 95
* 2012 8
= 16625 16752
imp 16753 95
all 16754
imp 16755 95
imp 6134 16756
imp 4672 16757
imp 16751 16758
* 2042 20
s 16760
+ 16761 0
= 16762 16752
imp 16763 95
all 16764
imp 16765 95
imp 114 16766
imp 260 16767
imp 16751 16768
all 16769
= 16747 118
imp 16771 95
all 16772
imp 16773 95
= 16762 154
imp 16775 95
all 16776
imp 16777 95
imp 114 16778
imp 260 16779
imp 16774 16780
all 16781
all 16782
spec 1143 2042 3284
spec 16783 2012 16784
spec 16770 261 16785
spec 16759 261 16786
+ 16746 1958
= 16788 2012
spec 16749 1958 3284
= 16788 0
= 0 2012
subst 16792 2012 2012 14317 14314
= 2687 6294
refl 2687
law 16795
subst 16794 1958 1958 16338 16796
+ 0 1958
= 16788 16798
= 16746 0
spec 1047 2042 3284
subst 16800 2592 1799 3284 16801
= 16746 199
= 2042 0
+ 1796 0
= 2041 16805
refl 2041
law 16807
subst 16806 57 57 3695 16808
= 2042 1046
= 1795 0
= 2039 3701
= 1788 0
+ 1788 1
spec 3 1788 3284
= 16814 6303
refl 16814
law 16817
subst 16816 1 1 3709 16818
= 1788 2
refl 1788
law 16821
subst 16820 1787 1788 6355 16822
subst 16813 16814 16814 16819 16823
subst 16813 16814 1788 16815 16824
refl 2039
law 16826
subst 16812 1788 1788 16825 16827
* 0 1788
= 1795 16829
refl 1795
law 16831
subst 16830 1049 1071 3284 16832
subst 16811 2039 2039 16828 16833
subst 16811 2039 1796 3284 16834
refl 2042
law 16836
subst 16810 1795 1796 16835 16837
subst 16804 2041 2041 16809 16838
subst 16804 2041 2042 3284 16839
refl 16746
law 16841
subst 16803 2042 2042 16840 16842
subst 16800 16746 1799 16802 16843
refl 16788
law 16845
subst 16799 16746 1799 16844 16846
subst 16791 2687 2687 16797 16847
subst 16791 2687 2012 3284 16848
subst 16791 2012 2012 16793 16849
mp 16789 16790 16850
intro 16851
mp 16751 16787 16852
mp 4407 16853 3284
mp 6123 16854 6420
mp 16624 16745 16855
= 14059 4114
imp 16857 95
all 16858
imp 16859 95
= 16435 13682
imp 16861 95
all 16862
imp 16863 95
= 16450 13963
imp 16865 95
all 16866
imp 16867 95
= 14064 8
imp 16869 95
all 16870
imp 16871 95
imp 16872 16454
imp 16868 16873
= 16670 20
imp 16875 95
all 16876
imp 16877 95
= 16670 8
imp 16879 95
all 16880
imp 16881 95
imp 114 16882
imp 16878 16883
all 16884
spec 131 14179 3284
spec 16885 14180 16886
spec 16874 4048 16887
spec 108 14179 3284
mp 16864 16888 16889
= 14186 1596
imp 16891 95
all 16892
imp 16893 95
= 14064 3972
imp 16895 95
all 16896
imp 16897 95
imp 6134 16898
imp 4672 16899
imp 16894 16900
= 14201 3972
imp 16902 95
all 16903
imp 16904 95
imp 114 16905
imp 260 16906
imp 16894 16907
all 16908
spec 14222 1596 14223
spec 16909 261 16910
spec 16901 261 16911
+ 14185 2704
= 16913 1596
spec 16892 2704 3284
= 16913 0
= 2718 14233
= 2704 0
+ 2701 0
= 2703 16919
refl 2703
law 16921
subst 16920 57 57 3695 16922
= 2704 1046
= 2700 0
= 2699 3701
= 2697 0
+ 2697 1
spec 3 2697 3284
+ 2697 0
= 16928 16930
refl 16928
law 16932
subst 16931 1 1 3709 16933
= 2697 2
= 2696 0
= 2695 3701
= 1766 0
+ 1766 1
spec 3 1766 3284
+ 1766 0
= 16939 16941
refl 16939
law 16943
subst 16942 1 1 3709 16944
= 1766 2
= 1765 0
= 2693 3701
= 1758 0
+ 1758 1
spec 3 1758 3284
= 16950 8338
refl 16950
law 16953
subst 16952 1 1 3709 16954
= 1758 2
refl 1758
law 16957
subst 16956 1757 1758 8438 16958
subst 16949 16950 16950 16955 16959
subst 16949 16950 1758 16951 16960
refl 2693
law 16962
subst 16948 1758 1758 16961 16963
* 0 1758
= 1765 16965
refl 1765
law 16967
subst 16966 1049 1071 3284 16968
subst 16947 2693 2693 16964 16969
subst 16947 2693 1766 3284 16970
refl 1766
law 16972
subst 16946 1765 1766 16971 16973
subst 16938 16939 16939 16945 16974
subst 16938 16939 1766 16940 16975
refl 2695
law 16977
subst 16937 1766 1766 16976 16978
* 0 1766
= 2696 16980
refl 2696
law 16982
subst 16981 1049 1071 3284 16983
subst 16936 2695 2695 16979 16984
subst 16936 2695 2697 3284 16985
refl 2697
law 16987
subst 16935 2696 2697 16986 16988
subst 16927 16928 16928 16934 16989
subst 16927 16928 2697 16929 16990
refl 2699
law 16992
subst 16926 2697 2697 16991 16993
* 0 2697
= 2700 16995
refl 2700
law 16997
subst 16996 1049 1071 3284 16998
subst 16925 2699 2699 16994 16999
subst 16925 2699 2701 3284 17000
refl 2704
law 17002
subst 16924 2700 2701 17001 17003
subst 16918 2703 2703 16923 17004
subst 16918 2703 2704 3284 17005
refl 2718
law 17007
subst 16917 2704 2704 17006 17008
+ 0 2704
= 16913 17010
refl 16913
law 17012
subst 17011 14185 1870 14321 17013
subst 16916 2718 2718 17009 17014
subst 16916 2718 1596 3284 17015
subst 16916 1596 1596 3921 17016
mp 16914 16915 17017
intro 17018
mp 16894 16912 17019
mp 4407 17020 3284
mp 6123 17021 6420
mp 16860 16890 17022
mp 16619 16856 17023
mp 16239 17024 3284
mp 16615 17025 3284
mp 210 16600 17026
mp 16444 16494 17027
spec 98 14179 3284
mp 16439 17028 17029
mp 16404 16434 17030
= 16431 20
= 16395 0
imp 17033 16414
spec 116 16431 3284
spec 17034 20 17035
= 222 13681
imp 17037 95
all 17038
imp 17039 95
* 13681 0
= 17041 4114
imp 17042 95
all 17043
imp 17044 95
imp 17045 95
imp 17040 17046
imp 17047 95
= 20 16431
imp 17048 17049
imp 17048 95
imp 17051 40
imp 17052 95
imp 17050 17053
= 751 13685
imp 17055 95
all 17056
imp 17057 95
+ 13690 118
= 261 17059
imp 17060 95
all 17061
imp 17062 95
imp 17063 95
imp 17058 17064
imp 17065 95
= 14064 2193
imp 17067 95
all 17068
imp 17069 95
= 751 16647
imp 17071 95
all 17072
imp 17073 95
+ 16652 118
= 598 17075
imp 17076 95
all 17077
imp 17078 95
imp 17079 95
imp 17074 17080
imp 17081 95
= 222 13962
imp 17083 95
all 17084
imp 17085 95
* 13962 0
= 17087 2193
imp 17088 95
all 17089
imp 17090 95
imp 17091 95
imp 17086 17092
imp 17093 95
= 0 16395
imp 17094 17095
imp 17094 95
imp 17097 6555
imp 17098 95
imp 17096 17099
imp 17100 95
imp 13979 17101
imp 17082 17102
imp 17070 17103
= 14104 4024
imp 17105 95
all 17106
imp 17107 95
= 175 16691
imp 17109 95
all 17110
imp 17111 95
+ 16696 20
= 605 17113
imp 17114 95
all 17115
imp 17116 95
imp 17117 95
imp 17112 17118
imp 17119 95
= 10 14115
imp 17121 95
all 17122
imp 17123 95
+ 14120 8
= 605 17125
imp 17126 95
all 17127
imp 17128 95
imp 17129 95
imp 17124 17130
imp 17131 95
= 222 13983
imp 17133 95
all 17134
imp 17135 95
* 13983 0
= 17137 4024
imp 17138 95
all 17139
imp 17140 95
imp 17141 95
imp 17136 17142
imp 17143 95
+ 8 13962
= 0 17145
imp 17144 17146
imp 17144 95
imp 17148 1017
imp 17149 95
imp 17147 17150
imp 17151 95
imp 17132 17152
imp 17120 17153
imp 17108 17154
all 17155
spec 5734 14179 3284
spec 17156 8 17157
spec 17104 20 17158
mp 16860 17159 17022
mp 16615 17160 3284
mp 17066 17161 3284
mp 17050 3284 3284
intro 17163
intro 17164
mp 17054 17162 17165
intro 17166
dne 17167
= 222 2012
imp 17169 95
all 17170
imp 17171 95
= 222 16752
imp 17173 95
all 17174
imp 17175 95
imp 331 17176
imp 17172 17177
spec 338 2012 3284
spec 17178 261 17179
spec 17170 2007 3284
= 2720 0
= 2720 222
refl 2720
law 17184
subst 17183 2007 2007 6248 17185
= 2720 7882
subst 17187 57 57 6658 17185
subst 17182 2720 2720 17186 17188
subst 17182 2720 2012 3284 17189
subst 17182 2012 2012 16793 17190
mp 2721 17181 17191
intro 17192
mp 17172 17180 17193
mp 4407 17194 3284
mp 17040 3284 17195
* 14179 1992
= 17197 4048
spec 17043 1992 3284
* 13681 1992
= 17200 0
* 261 1992
* 2012 17202
* 598 1992
* 2012 17204
= 17205 0
* 1992 261
* 2012 17207
* 1992 598
* 2012 17209
= 17210 0
* 2762 261
* 2762 598
= 17213 5465
= 2762 0
= 2762 16283
refl 2762
law 17217
subst 17216 1992 1992 6218 17218
= 2762 6222
subst 17220 2012 2012 14317 17218
subst 17215 2762 2762 17219 17221
subst 17215 2762 1596 3284 17222
subst 17215 1596 1596 3921 17223
refl 17212
law 17225
subst 17214 2762 1596 17224 17226
= 0 17213
* 2762 0
* 1992 0
* 2012 17230
= 17229 17231
* 16752 0
* 2012 65
= 17233 17234
all 17235
spec 92 2012 3284
spec 17236 1992 17237
spec 17232 261 17238
subst 17228 17212 17208 17239 17226
subst 17211 17212 4048 17227 17240
= 17205 16283
spec 6715 1992 6716
refl 17203
law 17244
subst 17242 17202 17207 17243 17245
subst 17206 17208 4048 17241 17246
* 2012 6714
= 17041 17248
spec 17236 261 17237
spec 17249 1992 17250
subst 17201 17203 4048 17247 17251
mp 17198 17199 17252
intro 17253
mp 17045 17196 17254
intro 17255
mp 17048 17168 17256
subst 6479 20 16431 17257 6733
mp 17032 17036 17258
mp 16400 17031 17259
mp 16253 16394 17260
mp 16246 3284 17261
intro 17262
gen 17263
mp 16241 16242 17264
intro 17265
dne 17266
mp 16221 3284 17267
intro 17268
gen 17269
mp 16214 16216 17270
intro 17271
dne 17272
intro 17273
intro 17274
intro 17275
gen 17276
gen 17277
gen 17278
gen 17279
mp 2793 16197 17280
intro 17281
* 1049 2748
* 2012 57
+ 17283 17284
= 17285 0
+ 2758 2012
= 17287 0
+ 2759 0
= 2760 17289
refl 2760
law 17291
subst 17290 2012 2012 14314 17292
= 17287 16302
= 0 2759
spec 3 2758 3284
refl 2759
law 17297
subst 17295 2759 2758 17296 17298
refl 17287
law 17300
subst 17294 2758 2759 17299 17301
subst 17288 2760 2760 17293 17302
subst 17288 2760 1596 3284 17303
+ 2758 17284
+ 2758 0
= 17305 17306
spec 59 2012 3284
refl 17305
law 17309
subst 17307 17284 2012 17308 17310
+ 0 17284
= 17285 17312
= 17283 1063
refl 17283
law 17315
subst 17314 2748 2746 3284 17316
refl 17285
law 17318
subst 17313 17283 2758 17317 17319
subst 17286 17305 17287 17311 17320
subst 17286 17287 1596 17304 17321
* 2012 8008
+ 17283 16283
= 17323 17324
* 2012 1075
* 1049 16752
+ 17327 16283
= 17326 17328
all 17329
spec 1081 2012 3284
spec 17330 1149 17331
spec 17325 57 17332
subst 17215 17285 1596 17322 17333
subst 17216 1992 1992 6215 17218
subst 17215 2762 1596 17334 17335
mp 2763 17282 17336
intro 17337
= 2760 0
* 1049 2756
+ 17340 6652
= 17341 0
= 17341 6827
= 17340 1063
refl 17340
law 17345
subst 17344 2756 1589 3284 17346
refl 17341
law 17348
subst 17343 17340 1592 17347 17349
subst 17342 6821 1596 6826 17350
subst 17342 1596 1596 6820 17351
+ 2759 7856
+ 17340 5
= 17353 17354
+ 2758 8
+ 17356 7856
+ 17340 11
= 17357 17358
all 17359
+ 17356 1053
+ 2746 20
* 1049 17362
+ 17363 11
= 17361 17364
all 17365
all 17366
spec 1061 2746 3284
spec 17367 2001 17368
spec 17360 1 17369
spec 17355 57 17370
subst 17339 17341 1596 17352 17371
= 2760 16302
subst 17373 2759 2759 17298 17292
subst 17339 2760 2760 17293 17374
subst 17339 2760 1596 17372 17375
mp 2761 17338 17376
intro 17377
= 2756 0
* 1049 2754
+ 17380 1069
= 17381 0
= 17381 6902
= 17380 1063
refl 17380
law 17385
subst 17384 2754 2179 3284 17386
refl 17381
law 17388
subst 17383 17380 6869 17387 17389
subst 17382 6892 6870 6901 17390
subst 17382 6870 1589 6891 17391
+ 2746 7932
+ 17380 222
= 17393 17394
+ 2696 8
+ 17396 7932
+ 17380 11
= 17397 17398
all 17399
+ 17396 1053
+ 1766 20
* 1049 17402
+ 17403 11
= 17401 17404
all 17405
all 17406
spec 1061 1766 3284
spec 17407 1992 17408
spec 17400 57 17409
spec 17395 57 17410
subst 17379 17381 1589 17392 17411
+ 2746 0
= 2756 17413
refl 2756
law 17415
subst 17414 2001 2001 6230 17416
= 2756 7958
refl 2746
law 17419
subst 17418 2746 2746 17420 17416
subst 17379 2756 2756 17417 17421
subst 17379 2756 1589 17412 17422
mp 2757 17378 17423
intro 17424
= 2754 0
* 1049 2752
+ 17427 6652
= 17428 0
= 17428 6827
= 17427 1063
refl 17427
law 17432
subst 17431 2752 2175 3284 17433
refl 17428
law 17435
subst 17430 17427 2178 17434 17436
subst 17429 12007 2179 12011 17437
subst 17429 2179 2179 6953 17438
+ 1766 8008
+ 17427 5
= 17440 17441
+ 1765 8
+ 17443 8008
+ 17427 11
= 17444 17445
all 17446
+ 17443 1053
+ 1758 20
* 1049 17449
+ 17450 11
= 17448 17451
all 17452
all 17453
spec 1061 1758 3284
spec 17454 1149 17455
spec 17447 1 17456
spec 17442 57 17457
subst 17426 17428 2179 17439 17458
= 2754 16941
refl 2754
law 17461
subst 17460 1992 1992 6215 17462
= 2754 8034
subst 17464 1766 1766 16973 17462
subst 17426 2754 2754 17463 17465
subst 17426 2754 2179 17459 17466
mp 2755 17425 17467
intro 17468
= 2752 0
* 1049 2750
+ 17471 6652
= 17472 0
= 17472 6827
= 17471 1063
refl 17471
law 17476
subst 17475 2750 1568 3284 17477
refl 17472
law 17479
subst 17474 17471 1575 17478 17480
subst 17473 7012 2175 7017 17481
subst 17473 2175 2175 7011 17482
+ 1758 8084
+ 17471 5
= 17484 17485
+ 1757 8
+ 17487 8084
+ 17471 11
= 17488 17489
all 17490
+ 17487 1053
+ 1752 20
* 1049 17493
+ 17494 11
= 17492 17495
all 17496
all 17497
spec 1061 1752 3284
spec 17498 1102 17499
spec 17491 1 17500
spec 17486 57 17501
subst 17470 17472 2175 17483 17502
= 2752 8338
refl 2752
law 17505
subst 17504 1149 1149 3812 17506
= 2752 8110
subst 17508 1758 1758 16958 17506
subst 17470 2752 2752 17507 17509
subst 17470 2752 2175 17503 17510
mp 2753 17469 17511
intro 17512
= 2750 0
* 1049 2138
+ 17515 1069
= 17516 0
= 17516 6902
= 17515 1063
refl 17515
law 17520
subst 17519 2138 1559 3284 17521
refl 17516
law 17523
subst 17518 17515 1564 17522 17524
subst 17517 7370 7346 7375 17525
subst 17517 7346 1568 7369 17526
+ 1752 6799
+ 17515 222
= 17528 17529
+ 1746 8
+ 17531 6799
+ 17515 11
= 17532 17533
all 17534
+ 17531 1053
+ 1741 20
* 1049 17537
+ 17538 11
= 17536 17539
all 17540
all 17541
spec 1061 1741 3284
spec 17542 57 17543
spec 17535 57 17544
spec 17530 57 17545
subst 17514 17516 1568 17527 17546
+ 1752 0
= 2750 17548
refl 2750
law 17550
subst 17549 1102 1102 3797 17551
= 2750 15053
subst 17553 1752 1752 8425 17551
subst 17514 2750 2750 17552 17554
subst 17514 2750 1568 17547 17555
mp 2751 17513 17556
intro 17557
= 2748 0
* 1049 2730
+ 17560 17284
= 17561 0
+ 2743 2012
= 17563 0
= 2745 9591
refl 2745
law 17566
subst 17565 2012 2012 14314 17567
= 17563 16302
refl 17563
law 17570
subst 17569 2743 2744 9777 17571
subst 17564 2745 2745 17568 17572
subst 17564 2745 2746 3284 17573
+ 2743 17284
= 17575 9782
refl 17575
law 17577
subst 17576 17284 2012 17308 17578
= 17561 17312
= 17560 1063
refl 17560
law 17582
subst 17581 2730 1819 3284 17583
refl 17561
law 17585
subst 17580 17560 2743 17584 17586
subst 17562 17575 17563 17579 17587
subst 17562 17563 2746 17574 17588
* 2012 8084
+ 17560 16283
= 17590 17591
spec 17330 1102 17331
spec 17592 57 17593
subst 17559 17561 2746 17589 17594
= 2748 16283
refl 2748
law 17597
subst 17596 1149 1149 3812 17598
subst 17559 2748 2746 17595 17599
mp 2749 17558 17600
intro 17601
= 2745 0
* 1049 2741
+ 17604 6652
= 17605 0
= 0 2746
subst 17607 2746 2746 17420 17420
+ 2696 6652
+ 2696 0
= 17609 17610
refl 17609
law 17612
subst 17611 6652 57 6653 17613
= 17605 6827
= 17604 1063
refl 17604
law 17617
subst 17616 2741 1766 3284 17618
refl 17605
law 17620
subst 17615 17604 2696 17619 17621
subst 17606 17609 2746 17614 17622
subst 17606 2746 2746 17608 17623
+ 2744 7856
+ 17604 5
= 17625 17626
+ 9574 7856
+ 17604 11
= 17628 17629
all 17630
spec 9585 2001 9586
spec 17631 1 17632
spec 17627 57 17633
subst 17603 17605 2746 17624 17634
= 2745 16302
subst 17636 2744 2744 9599 17567
subst 17603 2745 2745 17568 17637
subst 17603 2745 2746 17635 17638
mp 2747 17602 17639
intro 17640
= 2741 0
* 1049 2736
+ 17643 1069
= 17644 0
* 1049 2737
+ 17646 1049
= 17647 0
* 1049 2739
+ 17649 1
= 17650 0
= 0 1766
subst 17652 1766 1766 16973 16973
+ 1765 0
= 1766 17654
subst 17655 1 1 3709 16973
= 17650 2
= 17649 1063
refl 17649
law 17659
subst 17658 2739 1758 3284 17660
refl 17650
law 17662
subst 17657 17649 1765 17661 17663
subst 17651 1766 1766 17656 17664
subst 17651 1766 1766 17653 17665
spec 1067 2737 3284
subst 17648 17650 1766 17666 17667
+ 17646 1069
+ 17646 0
= 17669 17670
refl 17669
law 17672
subst 17671 1069 1049 6898 17673
= 17644 6902
= 17643 1063
refl 17643
law 17677
subst 17676 2736 2737 3284 17678
refl 17644
law 17680
subst 17675 17643 17646 17679 17681
subst 17645 17669 17647 17674 17682
subst 17645 17647 1766 17668 17683
+ 1819 7932
+ 17643 222
= 17685 17686
+ 9623 7932
+ 17643 11
= 17688 17689
all 17690
spec 9634 1992 9635
spec 17691 57 17692
spec 17687 57 17693
subst 17642 17644 1766 17684 17694
= 2741 9640
refl 2741
law 17697
subst 17696 2001 2001 6230 17698
= 2741 7958
subst 17700 1819 1819 6402 17698
subst 17642 2741 2741 17699 17701
subst 17642 2741 1766 17695 17702
mp 2742 17641 17703
intro 17704
= 2739 0
+ 2737 7061
= 17707 0
+ 1747 1
* 1049 17709
+ 17710 1069
= 17711 0
+ 1754 1049
= 17713 0
* 1049 1751
+ 17715 1
= 17716 0
= 0 1758
subst 17718 1758 1758 16958 16958
+ 1757 0
= 1758 17720
subst 17721 1 1 3709 16958
= 17716 2
= 17715 1063
refl 17715
law 17725
subst 17724 1751 1752 3284 17726
refl 17716
law 17728
subst 17723 17715 1757 17727 17729
subst 17717 1758 1758 17722 17730
subst 17717 1758 1758 17719 17731
spec 1067 1747 3284
subst 17714 17716 1758 17732 17733
+ 1754 1069
+ 1754 0
= 17735 17736
refl 17735
law 17738
subst 17737 1069 1049 6898 17739
= 17711 6902
= 17710 1063
spec 3 1747 3284
refl 17710
law 17744
subst 17742 17709 1747 17743 17745
refl 17711
law 17747
subst 17741 17710 1754 17746 17748
subst 17712 17735 17713 17740 17749
subst 17712 17713 1758 17734 17750
+ 2737 7573
+ 17710 222
= 17752 17753
+ 1754 8
+ 17755 7573
+ 17710 11
= 17756 17757
all 17758
+ 17755 1053
+ 1747 20
* 1049 17761
+ 17762 11
= 17760 17763
all 17764
all 17765
spec 1061 1747 3284
spec 17766 1 17767
spec 17759 57 17768
spec 17754 57 17769
subst 17708 17711 1758 17751 17770
+ 2737 0
= 2739 17772
refl 2739
law 17774
subst 17773 57 7061 7126 17775
= 2739 1046
refl 2737
law 17778
subst 17777 2737 2737 17779 17775
subst 17706 2739 17707 17776 17780
subst 17706 17707 1758 17771 17781
mp 2740 17705 17782
intro 17783
= 2736 0
* 1049 2734
+ 17786 6652
= 17787 0
= 0 2737
subst 17789 2737 2737 17779 17779
+ 1754 6652
= 17791 17736
refl 17791
law 17793
subst 17792 6652 57 6653 17794
= 17787 6827
= 17786 1063
refl 17786
law 17798
subst 17797 2734 1747 3284 17799
refl 17787
law 17801
subst 17796 17786 1754 17800 17802
subst 17788 17791 2737 17795 17803
subst 17788 2737 2737 17790 17804
+ 1810 8008
+ 17786 5
= 17806 17807
+ 7860 8008
+ 17786 11
= 17809 17810
all 17811
spec 7871 1149 7872
spec 17812 1 17813
spec 17808 57 17814
subst 17785 17787 2737 17805 17815
= 2736 6285
refl 2736
law 17818
subst 17817 1992 1992 6215 17819
= 2736 8034
subst 17821 1810 1810 6387 17819
subst 17785 2736 2736 17820 17822
subst 17785 2736 2737 17816 17823
mp 2738 17784 17824
intro 17825
= 2734 0
* 1049 2732
+ 17828 1069
= 17829 0
+ 1743 1049
= 17831 0
* 1049 1740
+ 17833 1
= 17834 0
= 0 1747
refl 1747
law 17837
subst 17836 1747 1747 17838 17838
+ 1746 0
= 1747 17840
subst 17841 1 1 3709 17838
= 17834 2
= 17833 1063
refl 17833
law 17845
subst 17844 1740 1741 3284 17846
refl 17834
law 17848
subst 17843 17833 1746 17847 17849
subst 17835 1747 1747 17842 17850
subst 17835 1747 1747 17839 17851
spec 1067 1736 3284
subst 17832 17834 1747 17852 17853
+ 1743 1069
= 17855 10485
refl 17855
law 17857
subst 17856 1069 1049 6898 17858
= 17829 6902
= 17828 1063
refl 17828
law 17862
subst 17861 2732 1736 3284 17863
refl 17829
law 17865
subst 17860 17828 1743 17864 17866
subst 17830 17855 17831 17859 17867
subst 17830 17831 1747 17854 17868
+ 1804 8084
+ 17828 222
= 17870 17871
+ 7936 8084
+ 17828 11
= 17873 17874
all 17875
spec 7947 1102 7948
spec 17876 57 17877
spec 17872 57 17878
subst 17827 17829 1747 17869 17879
= 2734 7953
refl 2734
law 17882
subst 17881 1149 1149 3812 17883
= 2734 8110
subst 17885 1804 1804 6372 17883
subst 17827 2734 2734 17884 17886
subst 17827 2734 1747 17880 17887
mp 2735 17826 17888
intro 17889
= 2732 0
* 1049 2016
+ 17892 1069
= 17893 0
+ 1732 1049
= 17895 0
* 1049 1145
+ 17897 1
= 17898 0
= 1736 7446
subst 17900 1 1 3709 8904
= 17898 2
= 17897 1063
refl 17897
law 17904
subst 17903 1145 1146 3284 17905
refl 17898
law 17907
subst 17902 17897 1735 17906 17908
subst 17899 1736 1736 17901 17909
subst 17899 1736 1736 16030 17910
spec 1067 1110 3284
subst 17896 17898 1736 17911 17912
+ 1732 1069
= 17914 12589
refl 17914
law 17916
subst 17915 1069 1049 6898 17917
= 17893 6902
= 17892 1063
refl 17892
law 17921
subst 17920 2016 1110 3284 17922
refl 17893
law 17924
subst 17919 17892 1732 17923 17925
subst 17894 17914 17895 17918 17926
subst 17894 17895 1736 17913 17927
+ 1793 6799
+ 17892 222
= 17929 17930
+ 8012 6799
+ 17892 11
= 17932 17933
all 17934
spec 8023 57 8024
spec 17935 57 17936
spec 17931 57 17937
subst 17891 17893 1736 17928 17938
= 2732 8029
refl 2732
law 17941
subst 17940 1102 1102 3797 17942
= 2732 15053
subst 17944 1793 1793 6357 17942
subst 17891 2732 2732 17943 17945
subst 17891 2732 1736 17939 17946
mp 2733 17890 17947
intro 17948
= 2730 0
* 1049 17284
+ 17951 17284
= 17952 0
+ 2726 2012
= 17954 0
+ 2727 0
= 2728 17956
refl 2728
law 17958
subst 17957 2012 2012 14314 17959
= 17954 16302
= 0 2727
spec 3 2726 3284
refl 2727
law 17964
subst 17962 2727 2726 17963 17965
refl 17954
law 17967
subst 17961 2726 2727 17966 17968
subst 17955 2728 2728 17960 17969
subst 17955 2728 1819 3284 17970
+ 2726 17284
+ 2726 0
= 17972 17973
refl 17972
law 17975
subst 17974 17284 2012 17308 17976
= 17952 17312
= 17951 1063
refl 17951
law 17980
subst 17979 17284 2012 17308 17981
refl 17952
law 17983
subst 17978 17951 2726 17982 17984
subst 17953 17972 17954 17977 17985
subst 17953 17954 1819 17971 17986
* 2012 6799
+ 17951 16283
= 17988 17989
spec 17330 57 17331
spec 17990 57 17991
subst 17950 17952 1819 17987 17992
= 2730 16283
refl 2730
law 17995
subst 17994 1102 1102 3797 17996
subst 17950 2730 1819 17993 17997
mp 2731 17949 17998
intro 17999
= 2728 0
* 1049 2724
+ 18002 6652
= 18003 0
= 18003 6827
= 18002 1063
refl 18002
law 18007
subst 18006 2724 1810 3284 18008
refl 18003
law 18010
subst 18005 18002 1815 18009 18011
subst 18004 10470 1819 10474 18012
subst 18004 1819 1819 9818 18013
+ 2727 7856
+ 18002 5
= 18015 18016
+ 2726 8
+ 18018 7856
+ 18002 11
= 18019 18020
all 18021
+ 18018 1053
+ 2012 20
* 1049 18024
+ 18025 11
= 18023 18026
all 18027
all 18028
spec 1061 2012 3284
spec 18029 2001 18030
spec 18022 1 18031
spec 18017 57 18032
subst 18001 18003 1819 18014 18033
= 2728 16302
subst 18035 2727 2727 17965 17959
subst 18001 2728 2728 17960 18036
subst 18001 2728 1819 18034 18037
mp 2729 18000 18038
intro 18039
= 2724 0
* 1049 2722
+ 18042 1069
= 18043 0
+ 1806 1049
= 18045 0
* 1049 1803
+ 18047 1
= 18048 0
= 1810 9570
subst 18050 1 1 3709 6387
= 18048 2
= 18047 1063
refl 18047
law 18054
subst 18053 1803 1804 3284 18055
refl 18048
law 18057
subst 18052 18047 1809 18056 18058
subst 18049 1810 1810 18051 18059
subst 18049 1810 1810 10520 18060
spec 1067 1799 3284
subst 18046 18048 1810 18061 18062
+ 1806 1069
+ 1806 0
= 18064 18065
refl 18064
law 18067
subst 18066 1069 1049 6898 18068
= 18043 6902
= 18042 1063
refl 18042
law 18072
subst 18071 2722 1799 3284 18073
refl 18043
law 18075
subst 18070 18042 1806 18074 18076
subst 18044 18064 18045 18069 18077
subst 18044 18045 1810 18063 18078
+ 2012 7932
+ 18042 222
= 18080 18081
+ 2006 8
+ 18083 7932
+ 18042 11
= 18084 18085
all 18086
+ 18083 1053
+ 2001 20
* 1049 18089
+ 18090 11
= 18088 18091
all 18092
all 18093
spec 1061 2001 3284
spec 18094 1992 18095
spec 18087 57 18096
spec 18082 57 18097
subst 18041 18043 1810 18079 18098
+ 2012 0
= 2724 18100
refl 2724
law 18102
subst 18101 2001 2001 6230 18103
= 2724 7958
subst 18105 2012 2012 14314 18103
subst 18041 2724 2724 18104 18106
subst 18041 2724 1810 18099 18107
mp 2725 18040 18108
intro 18109
= 2722 0
* 1049 2118
+ 18112 1069
= 18113 0
+ 1795 1049
= 18115 0
* 1049 1792
+ 18117 1
= 18118 0
= 0 1799
refl 1799
law 18121
subst 18120 1799 1799 18122 18122
= 1799 9619
subst 18124 1 1 3709 18122
= 18118 2
= 18117 1063
refl 18117
law 18128
subst 18127 1792 1793 3284 18129
refl 18118
law 18131
subst 18126 18117 1798 18130 18132
subst 18119 1799 1799 18125 18133
subst 18119 1799 1799 18123 18134
spec 1067 1788 3284
subst 18116 18118 1799 18135 18136
+ 1795 1069
+ 1795 0
= 18138 18139
refl 18138
law 18141
subst 18140 1069 1049 6898 18142
= 18113 6902
= 18112 1063
refl 18112
law 18146
subst 18145 2118 1788 3284 18147
refl 18113
law 18149
subst 18144 18112 1795 18148 18150
subst 18114 18138 18115 18143 18151
subst 18114 18115 1799 18137 18152
+ 2001 8008
+ 18112 222
= 18154 18155
+ 1995 8
+ 18157 8008
+ 18112 11
= 18158 18159
all 18160
+ 18157 1053
+ 1992 20
* 1049 18163
+ 18164 11
= 18162 18165
all 18166
all 18167
spec 1061 1992 3284
spec 18168 1149 18169
spec 18161 57 18170
spec 18156 57 18171
subst 18111 18113 1799 18153 18172
+ 2001 0
= 2722 18174
refl 2722
law 18176
subst 18175 1992 1992 6215 18177
= 2722 8034
subst 18179 2001 2001 6230 18177
subst 18111 2722 2722 18178 18180
subst 18111 2722 1799 18173 18181
mp 2723 18110 18182
intro 18183
+ 7061 2007
= 18185 0
+ 1 2001
* 1049 18187
+ 18188 3487
= 18189 0
subst 16792 2012 2012 14314 14314
+ 2006 3487
= 18192 7856
refl 18192
law 18194
subst 18193 3487 57 3491 18195
= 18189 6960
= 18188 1063
spec 6 2001 3284
refl 18188
law 18200
subst 18198 18187 2001 18199 18201
refl 18189
law 18203
subst 18197 18188 2006 18202 18204
subst 18190 18192 2012 18196 18205
subst 18190 2012 2012 18191 18206
+ 7061 7856
+ 18188 222
= 18208 18209
+ 7088 7856
+ 18188 11
= 18211 18212
all 18213
spec 7099 2001 7100
spec 18214 57 18215
spec 18210 1 18216
subst 18186 18189 2012 18207 18217
= 18185 7105
refl 18185
law 18220
subst 18219 2007 2007 6245 18221
subst 17187 57 7061 7126 17185
subst 17182 18185 18185 18222 18223
subst 17182 18185 2012 18218 18224
mp 2721 18184 18225
intro 18226
= 2718 0
* 1049 2716
+ 18229 6652
= 18230 0
= 18230 6827
= 18229 1063
refl 18229
law 18234
subst 18233 2716 1589 3284 18235
refl 18230
law 18237
subst 18232 18229 1592 18236 18238
subst 18231 6821 1596 6826 18239
subst 18231 1596 1596 6820 18240
+ 2700 0
+ 1870 18242
+ 18229 5
= 18243 18244
+ 15953 18242
+ 18229 11
= 18246 18247
all 18248
spec 15964 2697 15965
spec 18249 1 18250
spec 18245 57 18251
subst 18228 18230 1596 18241 18252
subst 16917 2704 2704 17003 17008
= 2718 17010
subst 18255 1870 1870 15973 17008
subst 18228 2718 2718 18254 18256
subst 18228 2718 1596 18253 18257
mp 2719 18227 18258
intro 18259
= 2716 0
* 1049 2714
+ 18262 7178
= 18263 0
= 18263 7188
= 18262 1063
refl 18262
law 18267
subst 18266 2714 1585 3284 18268
refl 18263
law 18270
subst 18265 18262 1588 18269 18271
subst 18264 7181 1589 7187 18272
subst 18264 1589 1589 6876 18273
+ 1864 17610
+ 18262 5
= 18275 18276
+ 12552 17610
+ 18262 11
= 18278 18279
all 18280
spec 12563 1766 12564
spec 18281 1 18282
spec 18277 1 18283
subst 18261 18263 1589 18274 18284
= 2716 8951
refl 2716
law 18287
subst 18286 2697 2697 16988 18288
+ 0 2697
= 2716 18290
subst 18291 1864 1864 16019 18288
subst 18261 2716 2716 18289 18292
subst 18261 2716 1589 18285 18293
mp 2717 18260 18294
intro 18295
= 2714 0
* 1049 2712
+ 18298 7178
= 18299 0
= 18299 7188
= 18298 1063
refl 18298
law 18303
subst 18302 2712 1579 3284 18304
refl 18299
law 18306
subst 18301 18298 1584 18305 18307
subst 18300 12741 1585 12745 18308
subst 18300 1585 1585 7239 18309
+ 1155 17654
+ 18298 5
= 18311 18312
+ 10649 17654
+ 18298 11
= 18314 18315
all 18316
spec 10660 1758 10661
spec 18317 1 18318
spec 18313 1 18319
subst 18297 18299 1585 18310 18320
= 2714 8962
refl 2714
law 18323
subst 18322 1766 1766 16973 18324
+ 0 1766
= 2714 18326
subst 18327 1155 1155 8994 18324
subst 18297 2714 2714 18325 18328
subst 18297 2714 1585 18321 18329
mp 2715 18296 18330
intro 18331
= 2712 0
* 1049 2710
+ 18334 7178
= 18335 0
+ 1578 7178
= 18337 12789
refl 18337
law 18339
subst 18338 7178 1 7184 18340
= 18335 7188
= 18334 1063
refl 18334
law 18344
subst 18343 2710 1573 3284 18345
refl 18335
law 18347
subst 18342 18334 1578 18346 18348
subst 18336 18337 1579 18341 18349
subst 18336 1579 1579 12788 18350
+ 1091 17720
+ 18334 5
= 18352 18353
+ 7465 17720
+ 18334 11
= 18355 18356
all 18357
spec 7476 1752 7477
spec 18358 1 18359
spec 18354 1 18360
subst 18333 18335 1579 18351 18361
= 2712 5095
refl 2712
law 18364
subst 18363 1758 1758 16958 18365
+ 0 1758
= 2712 18367
subst 18368 1091 1091 8979 18365
subst 18333 2712 2712 18366 18369
subst 18333 2712 1579 18362 18370
mp 2713 18332 18371
intro 18372
= 2710 0
* 1049 2708
+ 18375 6652
= 18376 0
= 0 1573
subst 18378 1573 1573 3857 3857
+ 1567 6652
= 18380 7355
refl 18380
law 18382
subst 18381 6652 57 6653 18383
= 18376 6827
= 18375 1063
refl 18375
law 18387
subst 18386 2708 1562 3284 18388
refl 18376
law 18390
subst 18385 18375 1567 18389 18391
subst 18377 18380 1573 18384 18392
subst 18377 1573 1573 18379 18393
+ 1085 17840
+ 18375 5
= 18395 18396
+ 7522 17840
+ 18375 11
= 18398 18399
all 18400
spec 7533 1741 7534
spec 18401 1 18402
spec 18397 57 18403
subst 18374 18376 1573 18394 18404
= 2710 4518
refl 2710
law 18407
subst 18406 1752 1752 8425 18408
+ 0 1752
= 2710 18410
subst 18411 1085 1085 4550 18408
subst 18374 2710 2710 18409 18412
subst 18374 2710 1573 18405 18413
mp 2711 18373 18414
intro 18415
= 2708 0
+ 15397 6652
= 18418 0
= 18418 6827
refl 18418
law 18421
subst 18420 15397 1558 15404 18422
subst 18419 12881 1562 12885 18423
subst 18419 1562 1562 12155 18424
+ 1071 7446
+ 15397 5
= 18426 18427
spec 15416 1 15417
spec 18428 57 18429
subst 18417 18418 1562 18425 18430
= 2708 3777
refl 2708
law 18433
subst 18432 1741 1741 8410 18434
+ 0 1741
= 2708 18436
subst 18437 1071 1071 4535 18434
subst 18417 2708 2708 18435 18438
subst 18417 2708 1562 18431 18439
mp 2709 18416 18440
intro 18441
= 2706 0
+ 7061 1146
= 18444 0
+ 1 1106
* 1049 18446
+ 18447 1069
= 18448 0
+ 1109 1049
= 18450 0
* 1049 1148
+ 18452 1
= 18453 0
= 1553 8008
subst 18455 1 1 3709 3827
= 18453 2
= 18452 1063
refl 18452
law 18459
subst 18458 1148 1149 3284 18460
refl 18453
law 18462
subst 18457 18452 1552 18461 18463
subst 18454 1553 1553 18456 18464
subst 18454 1553 1553 12923 18465
spec 1067 1106 3284
subst 18451 18453 1553 18466 18467
+ 1109 1069
= 18469 7503
refl 18469
law 18471
subst 18470 1069 1049 6898 18472
= 18448 6902
= 18447 1063
spec 6 1106 3284
refl 18447
law 18477
subst 18475 18446 1106 18476 18478
refl 18448
law 18480
subst 18474 18447 1109 18479 18481
subst 18449 18469 18450 18473 18482
subst 18449 18450 1553 18468 18483
+ 7061 7503
+ 18447 222
= 18485 18486
+ 7088 7503
+ 18447 11
= 18488 18489
all 18490
spec 7099 1106 7100
spec 18491 57 18492
spec 18487 57 18493
subst 18445 18448 1553 18484 18494
= 18444 7105
refl 18444
law 18497
subst 18496 1146 1146 7500 18498
= 2706 10616
refl 2706
law 18501
subst 18500 57 7061 7126 18502
subst 18443 18444 18444 18499 18503
subst 18443 18444 1553 18495 18504
mp 2707 18442 18505
intro 18506
= 2703 0
+ 2701 7061
= 18509 0
* 1049 16928
+ 18511 6652
= 18512 0
= 0 2704
subst 18514 2704 2704 17003 17003
+ 2700 6652
= 18516 18242
refl 18516
law 18518
subst 18517 6652 57 6653 18519
= 18512 6827
= 18511 1063
refl 18511
law 18523
subst 18522 16928 2697 16929 18524
refl 18512
law 18526
subst 18521 18511 2700 18525 18527
subst 18513 18516 2704 18520 18528
subst 18513 2704 2704 18515 18529
+ 2701 7573
+ 18511 5
= 18531 18532
+ 2700 8
+ 18534 7573
+ 18511 11
= 18535 18536
all 18537
+ 18534 1053
+ 2697 20
* 1049 18540
+ 18541 11
= 18539 18542
all 18543
all 18544
spec 1061 2697 3284
spec 18545 1 18546
spec 18538 1 18547
spec 18533 57 18548
subst 18510 18512 2704 18530 18549
subst 16920 57 7061 7126 16922
= 2703 1046
refl 2701
law 18553
subst 18552 2701 2701 18554 16922
subst 18508 2703 18509 18551 18555
subst 18508 18509 2704 18550 18556
mp 2705 18507 18557
intro 18558
= 2699 0
* 1049 2695
+ 18561 7605
= 18562 0
= 2701 0
+ 2701 1
spec 3 2701 3284
= 18565 16919
refl 18565
law 18568
subst 18567 1 1 3709 18569
= 2701 2
= 0 2701
spec 3 2700 3284
subst 18572 2701 2700 18573 18554
subst 18571 2700 2701 18574 18554
subst 18564 18565 18565 18570 18575
subst 18564 18565 2701 18566 18576
+ 2700 7605
= 18578 18242
refl 18578
law 18580
subst 18579 7605 1 7624 18581
= 18562 7628
= 18561 1063
refl 18561
law 18585
subst 18584 2695 2697 3284 18586
refl 18562
law 18588
subst 18583 18561 2700 18587 18589
subst 18563 18578 2701 18582 18590
subst 18563 2701 2701 18577 18591
* 1071 17610
+ 18561 3701
= 18593 18594
spec 7647 1766 7648
spec 18595 1 18596
subst 18560 18562 2701 18592 18597
subst 16926 2697 2697 16988 16993
subst 18560 2699 2701 18598 18599
mp 2702 18559 18600
intro 18601
= 2695 0
* 1049 2693
+ 18604 7605
= 18605 0
= 0 2697
spec 3 2696 3284
subst 18607 2697 2696 18608 16988
subst 16935 2696 2697 18609 16988
subst 16927 16928 16928 16934 18610
subst 16927 16928 2697 16929 18611
+ 2696 7605
= 18613 17610
refl 18613
law 18615
subst 18614 7605 1 7624 18616
= 18605 7628
= 18604 1063
refl 18604
law 18620
subst 18619 2693 1766 3284 18621
refl 18605
law 18623
subst 18618 18604 2696 18622 18624
subst 18606 18613 2697 18617 18625
subst 18606 2697 2697 18612 18626
* 1071 17654
+ 18604 3701
= 18628 18629
spec 7647 1758 7648
spec 18630 1 18631
subst 18603 18605 2697 18627 18632
subst 16937 1766 1766 16973 16978
subst 18603 2695 2697 18633 18634
mp 2698 18602 18635
intro 18636
= 2693 0
* 1049 1760
+ 18639 7605
= 18640 0
spec 3 1765 3284
subst 17652 1766 1765 18642 16973
subst 16946 1765 1766 18643 16973
subst 16938 16939 16939 16945 18644
subst 16938 16939 1766 16940 18645
+ 1765 7605
= 18647 17654
refl 18647
law 18649
subst 18648 7605 1 7624 18650
= 18640 7628
= 18639 1063
refl 18639
law 18654
subst 18653 1760 1758 3284 18655
refl 18640
law 18657
subst 18652 18639 1765 18656 18658
subst 18641 18647 1766 18651 18659
subst 18641 1766 1766 18646 18660
* 1071 17720
+ 18639 3701
= 18662 18663
spec 7647 1752 7648
spec 18664 1 18665
subst 18638 18640 1766 18661 18666
subst 16948 1758 1758 16958 16963
subst 18638 2693 1766 18667 18668
mp 2694 18637 18669
intro 18670
= 2691 0
+ 2012 7061
= 18673 0
+ 2001 1
* 1049 18675
+ 18676 1069
= 18677 0
+ 2006 1049
= 18679 0
* 1049 2689
+ 18681 1
= 18682 0
= 0 1870
subst 18684 1870 1870 15973 15973
+ 1869 0
= 1870 18686
subst 18687 1 1 3709 15973
= 18682 2
= 18681 1063
refl 18681
law 18691
subst 18690 2689 1864 3284 18692
refl 18682
law 18694
subst 18689 18681 1869 18693 18695
subst 18683 1870 1870 18688 18696
subst 18683 1870 1870 18685 18697
spec 1067 2001 3284
subst 18680 18682 1870 18698 18699
+ 2006 1069
= 18701 7856
refl 18701
law 18703
subst 18702 1069 1049 6898 18704
= 18677 6902
= 18676 1063
spec 3 2001 3284
refl 18676
law 18709
subst 18707 18675 2001 18708 18710
refl 18677
law 18712
subst 18706 18676 2006 18711 18713
subst 18678 18701 18679 18705 18714
subst 18678 18679 1870 18700 18715
+ 2012 7573
+ 18676 222
= 18717 18718
+ 18083 7573
+ 18676 11
= 18720 18721
all 18722
spec 18094 1 18095
spec 18723 57 18724
spec 18719 57 18725
subst 18674 18677 1870 18716 18726
= 2691 18100
refl 2691
law 18729
subst 18728 57 7061 7126 18730
= 2691 1046
subst 18732 2012 2012 14314 18730
subst 18672 2691 18673 18731 18733
subst 18672 18673 1870 18727 18734
mp 2692 18671 18735
intro 18736
= 2689 0
+ 2001 7061
= 18739 0
+ 1992 1
* 1049 18741
+ 18742 1069
= 18743 0
+ 1995 1049
= 18745 0
* 1049 2085
+ 18747 1
= 18748 0
= 0 1864
subst 18750 1864 1864 16019 16019
= 1864 12022
subst 18752 1 1 3709 16019
= 18748 2
= 18747 1063
refl 18747
law 18756
subst 18755 2085 1155 3284 18757
refl 18748
law 18759
subst 18754 18747 1863 18758 18760
subst 18749 1864 1864 18753 18761
subst 18749 1864 1864 18751 18762
spec 1067 1992 3284
subst 18746 18748 1864 18763 18764
+ 1995 1069
= 18766 7932
refl 18766
law 18768
subst 18767 1069 1049 6898 18769
= 18743 6902
= 18742 1063
spec 3 1992 3284
refl 18742
law 18774
subst 18772 18741 1992 18773 18775
refl 18743
law 18777
subst 18771 18742 1995 18776 18778
subst 18744 18766 18745 18770 18779
subst 18744 18745 1864 18765 18780
+ 2001 7573
+ 18742 222
= 18782 18783
+ 18157 7573
+ 18742 11
= 18785 18786
all 18787
spec 18168 1 18169
spec 18788 57 18789
spec 18784 57 18790
subst 18740 18743 1864 18781 18791
= 2689 18174
refl 2689
law 18794
subst 18793 57 7061 7126 18795
= 2689 1046
subst 18797 2001 2001 6230 18795
subst 18738 2689 18739 18796 18798
subst 18738 18739 1864 18792 18799
mp 2690 18737 18800
intro 18801
= 2687 0
* 1049 2685
+ 18804 6652
= 18805 0
+ 2006 6652
= 18807 7856
refl 18807
law 18809
subst 18808 6652 57 6653 18810
= 18805 6827
= 18804 1063
refl 18804
law 18814
subst 18813 2685 2001 3284 18815
refl 18805
law 18817
subst 18812 18804 2006 18816 18818
subst 18806 18807 2012 18811 18819
subst 18806 2012 2012 18191 18820
+ 1799 8069
+ 18804 5
= 18822 18823
+ 7936 8069
+ 18804 11
= 18825 18826
all 18827
spec 7947 1091 7948
spec 18828 1 18829
spec 18824 57 18830
subst 18803 18805 2012 18821 18831
subst 16794 1958 1958 10674 16796
= 2687 16798
subst 18834 1799 1799 18122 16796
subst 18803 2687 2687 18833 18835
subst 18803 2687 2012 18832 18836
mp 2688 18802 18837
intro 18838
= 2685 0
* 1049 2683
+ 18841 3487
= 18842 0
= 0 2001
subst 18844 2001 2001 6230 6230
+ 1995 3487
= 18846 7932
refl 18846
law 18848
subst 18847 3487 57 3491 18849
= 18842 6960
= 18841 1063
refl 18841
law 18853
subst 18852 2683 1992 3284 18854
refl 18842
law 18856
subst 18851 18841 1995 18855 18857
subst 18843 18846 2001 18850 18858
subst 18843 2001 2001 18845 18859
+ 1793 7518
+ 18841 222
= 18861 18862
+ 8012 7518
+ 18841 11
= 18864 18865
all 18866
spec 8023 1085 8024
spec 18867 57 18868
spec 18863 1 18869
subst 18840 18842 2001 18860 18870
= 2685 8029
refl 2685
law 18873
subst 18872 1091 1091 8979 18874
= 2685 12143
subst 18876 1793 1793 6357 18874
subst 18840 2685 2685 18875 18877
subst 18840 2685 2001 18871 18878
mp 2686 18839 18879
intro 18880
= 2683 0
* 1049 2681
+ 18883 3487
= 18884 0
= 0 1992
subst 18886 1992 1992 6215 6215
+ 1552 3487
= 18888 8008
refl 18888
law 18890
subst 18889 3487 57 3491 18891
= 18884 6960
= 18883 1063
refl 18883
law 18895
subst 18894 2681 1149 3284 18896
refl 18884
law 18898
subst 18893 18883 1552 18897 18899
subst 18885 18888 1992 18892 18900
subst 18885 1992 1992 18887 18901
+ 1099 9498
+ 18883 222
= 18903 18904
+ 8088 9498
+ 18883 11
= 18906 18907
all 18908
spec 8099 1071 8100
spec 18909 57 18910
spec 18905 1 18911
subst 18882 18884 1992 18902 18912
= 2683 8105
refl 2683
law 18915
subst 18914 1085 1085 4550 18916
= 2683 4557
subst 18918 1099 1099 6342 18916
subst 18882 2683 2683 18917 18919
subst 18882 2683 1992 18913 18920
mp 2684 18881 18921
intro 18922
= 2681 0
* 1049 1101
+ 18925 3487
= 18926 0
= 18926 6960
= 18925 1063
refl 18925
law 18930
subst 18929 1101 1102 3284 18931
refl 18926
law 18933
subst 18928 18925 1105 18932 18934
subst 18927 12970 1149 12974 18935
subst 18927 1149 1149 12969 18936
+ 1088 6799
+ 18925 222
= 18938 18939
+ 7522 6799
+ 18925 11
= 18941 18942
all 18943
spec 7533 57 7534
spec 18944 57 18945
spec 18940 1 18946
subst 18924 18926 1149 18937 18947
= 2681 10055
refl 2681
law 18950
subst 18949 1071 1071 4535 18951
= 2681 10175
subst 18953 1088 1088 6327 18951
subst 18924 2681 2681 18952 18954
subst 18924 2681 1149 18948 18955
mp 2682 18923 18956
intro 18957
* 16741 118
s 18959
= 10 18960
imp 18961 95
all 18962
imp 18963 95
* 0 18960
+ 18965 8
= 133 18966
imp 18967 95
all 18968
imp 18969 95
imp 18970 95
imp 18964 18971
imp 18972 95
imp 18973 95
all 18974
* 2042 118
spec 5337 18976 5350
+ 16271 0
= 18978 20
imp 18979 95
all 18980
imp 18981 95
* 1967 598
s 18983
s 18984
* 18985 133
s 18986
= 10 18987
imp 18988 95
all 18989
imp 18990 95
* 0 18987
+ 18992 8
= 261 18993
imp 18994 95
all 18995
imp 18996 95
imp 18997 95
imp 18991 18998
imp 18999 95
imp 19000 95
all 19001
spec 5391 2556 5404
= 16440 118
imp 19004 95
all 19005
imp 19006 95
* 2035 598
+ 19008 16222
+ 19009 0
= 19010 118
imp 19011 95
all 19012
imp 19013 95
= 16440 19009
imp 19015 95
all 19016
imp 19017 95
* 2035 605
+ 19019 16523
= 16445 19020
imp 19021 95
all 19022
imp 19023 95
+ 19020 0
= 19025 8
imp 19026 95
all 19027
imp 19028 95
imp 19029 16506
imp 19024 19030
* 2035 261
+ 19032 16740
spec 16519 19033 16520
spec 19031 20 19034
= 16271 19033
= 16247 0
imp 19037 16506
spec 116 16271 3284
spec 19038 19033 19039
* 2050 261
* 2050 0
* 2035 0
* 2042 0
+ 19043 19044
= 19042 19045
+ 2035 8
* 19047 0
+ 19043 65
= 19048 19049
all 19050
spec 86 2035 3284
spec 19051 2042 19052
spec 19046 261 19053
= 16247 5465
= 0 2050
= 2050 0
+ 2035 0
= 2050 19058
refl 2050
law 19060
subst 19059 2042 2042 16840 19061
+ 0 2042
= 2050 19063
= 2035 0
+ 2035 1
spec 3 2035 3284
= 19066 19058
refl 19066
law 19069
subst 19068 1 1 3709 19070
= 2035 2
= 2034 0
= 2037 3701
= 2029 0
+ 1907 0
= 2028 19076
refl 2028
law 19078
subst 19077 57 57 3695 19079
= 2029 1046
= 1906 0
= 2026 3701
= 1733 0
= 12452 11456
refl 12452
law 19086
subst 19085 1 1 3709 19087
= 1733 2
subst 19089 1732 1733 11486 12586
subst 19084 12452 12452 19088 19090
subst 19084 12452 1733 12486 19091
refl 2026
law 19093
subst 19083 1733 1733 19092 19094
* 0 1733
= 1906 19096
refl 1906
law 19098
subst 19097 1049 1071 3284 19099
subst 19082 2026 2026 19095 19100
subst 19082 2026 1907 3284 19101
subst 19081 1906 1907 19102 12522
subst 19075 2028 2028 19080 19103
subst 19075 2028 2029 3284 19104
refl 2037
law 19106
subst 19074 2029 2029 19105 19107
* 0 2029
= 2034 19109
refl 2034
law 19111
subst 19110 1049 1071 3284 19112
subst 19073 2037 2037 19108 19113
subst 19073 2037 2035 3284 19114
refl 2035
law 19116
subst 19072 2034 2035 19115 19117
subst 19065 19066 19066 19071 19118
subst 19065 19066 2035 19067 19119
subst 19064 2035 2035 19120 19061
subst 19057 2050 2050 19062 19121
subst 19057 2050 1989 3284 19122
subst 19056 2050 1989 19123 19061
subst 16304 1989 2050 19124 16383
refl 16271
law 19126
subst 19055 1989 2050 19125 19127
subst 19037 19041 19033 19054 19128
mp 19036 19040 19129
mp 19018 19035 19130
+ 20 16222
+ 19132 0
= 19133 118
imp 19134 95
all 19135
imp 19136 95
= 19010 19132
imp 19138 95
all 19139
imp 19140 95
+ 118 16523
= 19025 19142
imp 19143 95
all 19144
imp 19145 95
+ 19142 0
= 19147 8
imp 19148 95
all 19149
imp 19150 95
imp 19151 19029
imp 19146 19152
* 2035 776
+ 19154 16544
+ 19155 0
= 19156 20
imp 19157 95
all 19158
imp 19159 95
= 19156 8
imp 19161 95
all 19162
imp 19163 95
imp 114 19164
imp 19160 19165
all 19166
+ 8 16740
spec 131 19033 3284
spec 19167 19168 19169
spec 19153 20 19170
+ 16222 0
= 19172 16222
imp 19173 95
all 19174
imp 19175 95
+ 19008 0
= 19177 20
imp 19178 95
all 19179
imp 19180 95
+ 19019 0
= 19182 118
imp 19183 95
all 19184
imp 19185 95
+ 16523 0
= 19187 8
imp 19188 95
all 19189
imp 19190 95
= 19025 141
imp 19192 95
all 19193
imp 19194 95
imp 19191 19195
imp 19186 19196
+ 19154 0
= 19198 133
imp 19199 95
all 19200
imp 19201 95
+ 19154 20
+ 19203 0
= 19204 5644
imp 19205 95
all 19206
imp 19207 95
imp 114 19208
imp 19202 19209
all 19210
* 2035 809
+ 19212 0
= 19213 118
imp 19214 95
all 19215
imp 19216 95
+ 19212 20
+ 19218 0
= 19219 141
imp 19220 95
all 19221
imp 19222 95
imp 114 19223
imp 19217 19224
all 19225
all 19226
spec 150 19032 3284
spec 19227 8 19228
spec 19211 16740 19229
spec 19197 16740 19230
= 19177 8
imp 19232 95
all 19233
imp 19234 95
= 19182 20
imp 19236 95
all 19237
imp 19238 95
= 19182 8
imp 19240 95
all 19241
imp 19242 95
imp 114 19243
imp 19239 19244
= 19198 20
imp 19246 95
all 19247
imp 19248 95
= 19198 8
imp 19250 95
all 19251
imp 19252 95
imp 114 19253
imp 19249 19254
all 19255
spec 131 19032 3284
spec 19256 0 19257
spec 19245 8 19258
* 1967 605
s 19260
s 19261
* 19262 261
s 19263
= 10 19264
imp 19265 95
all 19266
imp 19267 95
* 0 19264
+ 19269 8
= 598 19270
imp 19271 95
all 19272
imp 19273 95
imp 19274 95
imp 19268 19275
imp 19276 95
imp 19277 19243
imp 5771 19278
imp 4672 19279
* 1967 776
s 19281
s 19282
* 19283 20
s 19284
= 10 19285
imp 19286 95
all 19287
imp 19288 95
* 0 19285
+ 19290 8
= 605 19291
imp 19292 95
all 19293
imp 19294 95
imp 19295 95
imp 19289 19296
imp 19297 95
imp 19298 19253
imp 5812 19299
imp 4718 19300
all 19301
* 1967 809
s 19303
s 19304
* 19305 20
s 19306
= 10 19307
imp 19308 95
all 19309
imp 19310 95
* 0 19307
+ 19312 8
= 118 19313
imp 19314 95
all 19315
imp 19316 95
imp 19317 95
imp 19311 19318
imp 19319 95
= 19213 8
imp 19321 95
all 19322
imp 19323 95
imp 19320 19324
imp 5863 19325
imp 5838 19326
all 19327
all 19328
spec 2584 261 3284
spec 19329 133 19330
spec 19302 118 19331
spec 19280 0 19332
mp 4407 19333 3284
mp 5735 19334 3284
mp 19000 19335 3284
mp 19235 19259 19336
* 16223 133
s 19338
= 175 19339
imp 19340 95
all 19341
imp 19342 95
* 0 19339
+ 19344 20
= 261 19345
imp 19346 95
all 19347
imp 19348 95
imp 19349 95
imp 19343 19350
imp 19351 95
= 19172 4114
imp 19353 95
all 19354
imp 19355 95
+ 18984 0
= 19357 16222
imp 19358 95
all 19359
imp 19360 95
+ 19261 0
= 19362 16523
imp 19363 95
all 19364
imp 19365 95
= 19187 2193
imp 19367 95
all 19368
imp 19369 95
= 175 19264
imp 19371 95
all 19372
imp 19373 95
+ 19269 20
= 598 19375
imp 19376 95
all 19377
imp 19378 95
imp 19379 95
imp 19374 19380
imp 19381 95
* 16524 261
s 19383
= 10 19384
imp 19385 95
all 19386
imp 19387 95
* 0 19384
+ 19389 8
= 598 19390
imp 19391 95
all 19392
imp 19393 95
imp 19394 95
imp 19388 19395
imp 19396 95
imp 19397 114
imp 19382 19398
imp 19370 19399
imp 19366 19400
+ 19282 0
= 19402 16544
imp 19403 95
all 19404
imp 19405 95
+ 16544 0
= 19407 4024
imp 19408 95
all 19409
imp 19410 95
* 19283 598
s 19412
= 175 19413
imp 19414 95
all 19415
imp 19416 95
* 0 19413
+ 19418 20
= 605 19419
imp 19420 95
all 19421
imp 19422 95
imp 19423 95
imp 19417 19424
imp 19425 95
* 16545 598
s 19427
= 10 19428
imp 19429 95
all 19430
imp 19431 95
* 0 19428
+ 19433 8
= 605 19434
imp 19435 95
all 19436
imp 19437 95
imp 19438 95
imp 19432 19439
imp 19440 95
imp 19441 114
imp 19426 19442
imp 19411 19443
imp 19406 19444
all 19445
= 119 16566
imp 19447 95
all 19448
imp 19449 95
+ 16566 0
= 19451 4090
imp 19452 95
all 19453
imp 19454 95
* 16567 605
s 19456
= 10 19457
imp 19458 95
all 19459
imp 19460 95
* 0 19457
+ 19462 8
= 776 19463
imp 19464 95
all 19465
imp 19466 95
imp 19467 95
imp 19461 19468
imp 19469 95
imp 19470 114
imp 5714 19471
imp 19455 19472
imp 19450 19473
all 19474
all 19475
* 1967 261
s 19477
spec 6063 16740 6115
spec 19476 19478 19479
spec 19446 0 19480
spec 19401 8 19481
s 1967
+ 19483 0
= 19484 2042
imp 19485 95
all 19486
imp 19487 95
* 2042 8
= 19362 19489
imp 19490 95
all 19491
imp 19492 95
imp 6134 19493
imp 4672 19494
imp 19488 19495
* 1967 20
s 19497
+ 19498 0
= 19499 19489
imp 19500 95
all 19501
imp 19502 95
imp 114 19503
imp 260 19504
imp 19488 19505
all 19506
= 19484 118
imp 19508 95
all 19509
imp 19510 95
= 19499 154
imp 19512 95
all 19513
imp 19514 95
imp 114 19515
imp 260 19516
imp 19511 19517
all 19518
all 19519
spec 1143 1967 3284
spec 19520 2042 19521
spec 19507 261 19522
spec 19496 261 19523
+ 19483 1330
= 19525 2042
spec 19486 1330 3284
= 19525 0
= 0 2042
subst 19529 2042 2042 16840 16837
+ 1653 0
= 2590 19531
refl 2590
law 19533
subst 19532 1330 1330 5117 19534
= 19525 7543
= 19483 0
spec 1047 1967 3284
subst 19537 2474 1653 3284 19538
= 19483 199
refl 19483
law 19541
subst 19540 1967 1967 16353 19542
subst 19537 19483 1653 19539 19543
refl 19525
law 19545
subst 19536 19483 1653 19544 19546
subst 19528 2590 2590 19535 19547
subst 19528 2590 2042 3284 19548
subst 19528 2042 2042 19530 19549
mp 19526 19527 19550
intro 19551
mp 19488 19524 19552
mp 4407 19553 3284
mp 6123 19554 6420
mp 19361 19482 19555
= 16620 4114
imp 19557 95
all 19558
imp 19559 95
= 19172 16223
imp 19561 95
all 19562
imp 19563 95
= 19187 16524
imp 19565 95
all 19566
imp 19567 95
= 16625 8
imp 19569 95
all 19570
imp 19571 95
imp 19572 19191
imp 19568 19573
= 19407 20
imp 19575 95
all 19576
imp 19577 95
= 19407 8
imp 19579 95
all 19580
imp 19581 95
imp 114 19582
imp 19578 19583
all 19584
spec 131 16740 3284
spec 19585 16741 19586
spec 19574 4048 19587
spec 108 16740 3284
mp 19564 19588 19589
= 16747 1596
imp 19591 95
all 19592
imp 19593 95
= 16625 3972
imp 19595 95
all 19596
imp 19597 95
imp 6134 19598
imp 4672 19599
imp 19594 19600
= 16762 3972
imp 19602 95
all 19603
imp 19604 95
imp 114 19605
imp 260 19606
imp 19594 19607
all 19608
spec 16783 1596 16784
spec 19609 261 19610
spec 19601 261 19611
+ 16746 2612
= 19613 1596
spec 19592 2612 3284
= 19613 0
= 2620 6294
= 2612 0
+ 2607 0
= 2611 19619
refl 2611
law 19621
subst 19620 57 57 3695 19622
= 2612 1046
= 2606 0
= 2609 3701
= 2601 0
+ 2598 0
= 2600 19628
refl 2600
law 19630
subst 19629 57 57 3695 19631
= 2601 1046
= 2597 0
= 2596 3701
= 2481 0
+ 2481 1
spec 3 2481 3284
+ 2481 0
= 19637 19639
refl 19637
law 19641
subst 19640 1 1 3709 19642
= 2481 2
= 2149 0
= 2594 3701
= 2144 0
+ 2144 1
spec 3 2144 3284
+ 2144 0
= 19648 19650
refl 19648
law 19652
subst 19651 1 1 3709 19653
= 2144 2
= 2143 0
= 2476 3701
= 1565 0
+ 1565 1
spec 3 1565 3284
+ 1565 0
= 19659 19661
refl 19659
law 19663
subst 19662 1 1 3709 19664
= 1565 2
= 1564 0
= 2251 3701
= 1559 0
+ 1559 1
spec 3 1559 3284
= 19670 3748
refl 19670
law 19673
subst 19672 1 1 3709 19674
= 1559 2
subst 19676 1558 1559 3840 7428
subst 19669 19670 19670 19675 19677
subst 19669 19670 1559 19671 19678
refl 2251
law 19680
subst 19668 1559 1559 19679 19681
* 0 1559
= 1564 19683
refl 1564
law 19685
subst 19684 1049 1071 3284 19686
subst 19667 2251 2251 19682 19687
subst 19667 2251 1565 3284 19688
refl 1565
law 19690
subst 19666 1564 1565 19689 19691
subst 19658 19659 19659 19665 19692
subst 19658 19659 1565 19660 19693
refl 2476
law 19695
subst 19657 1565 1565 19694 19696
* 0 1565
= 2143 19698
refl 2143
law 19700
subst 19699 1049 1071 3284 19701
subst 19656 2476 2476 19697 19702
subst 19656 2476 2144 3284 19703
refl 2144
law 19705
subst 19655 2143 2144 19704 19706
subst 19647 19648 19648 19654 19707
subst 19647 19648 2144 19649 19708
refl 2594
law 19710
subst 19646 2144 2144 19709 19711
* 0 2144
= 2149 19713
refl 2149
law 19715
subst 19714 1049 1071 3284 19716
subst 19645 2594 2594 19712 19717
subst 19645 2594 2481 3284 19718
refl 2481
law 19720
subst 19644 2149 2481 19719 19721
subst 19636 19637 19637 19643 19722
subst 19636 19637 2481 19638 19723
refl 2596
law 19725
subst 19635 2481 2481 19724 19726
* 0 2481
= 2597 19728
refl 2597
law 19730
subst 19729 1049 1071 3284 19731
subst 19634 2596 2596 19727 19732
subst 19634 2596 2598 3284 19733
refl 2601
law 19735
subst 19633 2597 2598 19734 19736
subst 19627 2600 2600 19632 19737
subst 19627 2600 2601 3284 19738
refl 2609
law 19740
subst 19626 2601 2601 19739 19741
* 0 2601
= 2606 19743
refl 2606
law 19745
subst 19744 1049 1071 3284 19746
subst 19625 2609 2609 19742 19747
subst 19625 2609 2607 3284 19748
refl 2612
law 19750
subst 19624 2606 2607 19749 19751
subst 19618 2611 2611 19623 19752
subst 19618 2611 2612 3284 19753
refl 2620
law 19755
subst 19617 2612 2612 19754 19756
+ 0 2612
= 19613 19758
refl 19613
law 19760
subst 19759 16746 1799 16844 19761
subst 19616 2620 2620 19757 19762
subst 19616 2620 1596 3284 19763
subst 19616 1596 1596 3921 19764
mp 19614 19615 19765
intro 19766
mp 19594 19612 19767
mp 4407 19768 3284
mp 6123 19769 6420
mp 19560 19590 19770
mp 19356 19556 19771
mp 19000 19772 3284
mp 19352 19773 3284
mp 210 19337 19774
mp 19181 19231 19775
spec 98 16740 3284
mp 19176 19776 19777
mp 19141 19171 19778
= 19168 20
= 19132 0
imp 19781 19151
spec 116 19168 3284
spec 19782 20 19783
= 222 16222
imp 19785 95
all 19786
imp 19787 95
* 16222 0
= 19789 4114
imp 19790 95
all 19791
imp 19792 95
imp 19793 95
imp 19788 19794
imp 19795 95
= 20 19168
imp 19796 19797
imp 19796 95
imp 19799 40
imp 19800 95
imp 19798 19801
= 751 16226
imp 19803 95
all 19804
imp 19805 95
+ 16231 118
= 261 19807
imp 19808 95
all 19809
imp 19810 95
imp 19811 95
imp 19806 19812
imp 19813 95
= 16625 2193
imp 19815 95
all 19816
imp 19817 95
= 751 19384
imp 19819 95
all 19820
imp 19821 95
+ 19389 118
= 598 19823
imp 19824 95
all 19825
imp 19826 95
imp 19827 95
imp 19822 19828
imp 19829 95
= 222 16523
imp 19831 95
all 19832
imp 19833 95
* 16523 0
= 19835 2193
imp 19836 95
all 19837
imp 19838 95
imp 19839 95
imp 19834 19840
imp 19841 95
= 0 19132
imp 19842 19843
imp 19842 95
imp 19845 6555
imp 19846 95
imp 19844 19847
imp 19848 95
imp 16540 19849
imp 19830 19850
imp 19818 19851
= 16665 4024
imp 19853 95
all 19854
imp 19855 95
= 175 19428
imp 19857 95
all 19858
imp 19859 95
+ 19433 20
= 605 19861
imp 19862 95
all 19863
imp 19864 95
imp 19865 95
imp 19860 19866
imp 19867 95
= 10 16676
imp 19869 95
all 19870
imp 19871 95
+ 16681 8
= 605 19873
imp 19874 95
all 19875
imp 19876 95
imp 19877 95
imp 19872 19878
imp 19879 95
= 222 16544
imp 19881 95
all 19882
imp 19883 95
* 16544 0
= 19885 4024
imp 19886 95
all 19887
imp 19888 95
imp 19889 95
imp 19884 19890
imp 19891 95
+ 8 16523
= 0 19893
imp 19892 19894
imp 19892 95
imp 19896 1017
imp 19897 95
imp 19895 19898
imp 19899 95
imp 19880 19900
imp 19868 19901
imp 19856 19902
all 19903
spec 5734 16740 3284
spec 19904 8 19905
spec 19852 20 19906
mp 19560 19907 19770
mp 19352 19908 3284
mp 19814 19909 3284
mp 19798 3284 3284
intro 19911
intro 19912
mp 19802 19910 19913
intro 19914
dne 19915
= 222 2042
imp 19917 95
all 19918
imp 19919 95
= 222 19489
imp 19921 95
all 19922
imp 19923 95
imp 331 19924
imp 19920 19925
spec 338 2042 3284
spec 19926 261 19927
spec 19918 1796 3284
= 2622 0
= 2622 222
= 1796 0
+ 1796 1
spec 3 1796 3284
= 19933 16805
refl 19933
law 19936
subst 19935 1 1 3709 19937
= 1796 2
refl 1796
law 19940
subst 19939 1795 1796 16835 19941
subst 19932 19933 19933 19938 19942
subst 19932 19933 1796 19934 19943
refl 2622
law 19945
subst 19931 1796 1796 19944 19946
+ 0 1796
= 2622 19948
subst 19949 57 57 6658 19946
subst 19930 2622 2622 19947 19950
subst 19930 2622 2042 3284 19951
subst 19930 2042 2042 19530 19952
mp 2623 19929 19953
intro 19954
mp 19920 19928 19955
mp 4407 19956 3284
mp 19788 3284 19957
* 16740 2075
= 19959 4048
spec 19791 2075 3284
* 16222 2075
= 19962 0
* 261 2075
* 2042 19964
* 598 2075
* 2042 19966
= 19967 0
* 2075 261
* 2042 19969
* 2075 598
* 2042 19971
= 19972 0
* 2648 261
* 2648 598
= 19975 5465
= 2648 0
= 2648 19044
= 2075 0
= 2074 14247
refl 2074
law 19981
subst 19980 57 57 3695 19982
= 2075 1046
refl 2075
law 19985
subst 19984 1784 1785 14277 19986
subst 19979 2074 2074 19983 19987
subst 19979 2074 2075 3284 19988
refl 2648
law 19990
subst 19978 2075 2075 19989 19991
* 0 2075
= 2648 19993
subst 19994 2042 2042 16840 19991
subst 19977 2648 2648 19992 19995
subst 19977 2648 1596 3284 19996
subst 19977 1596 1596 3921 19997
refl 19974
law 19999
subst 19976 2648 1596 19998 20000
= 0 19975
* 2648 0
* 2075 0
* 2042 20004
= 20003 20005
* 19489 0
* 2042 65
= 20007 20008
all 20009
spec 92 2042 3284
spec 20010 2075 20011
spec 20006 261 20012
subst 20002 19974 19970 20013 20000
subst 19973 19974 4048 20001 20014
= 19967 19044
spec 6715 2075 6716
refl 19965
law 20018
subst 20016 19964 19969 20017 20019
subst 19968 19970 4048 20015 20020
* 2042 6714
= 19789 20022
spec 20010 261 20011
spec 20023 2075 20024
subst 19963 19965 4048 20021 20025
mp 19960 19961 20026
intro 20027
mp 19793 19958 20028
intro 20029
mp 19796 19916 20030
subst 6479 20 19168 20031 6733
mp 19780 19784 20032
mp 19137 19779 20033
mp 19014 19131 20034
mp 19007 3284 20035
intro 20036
gen 20037
mp 19002 19003 20038
intro 20039
dne 20040
mp 18982 3284 20041
intro 20042
gen 20043
mp 18975 18977 20044
intro 20045
dne 20046
intro 20047
intro 20048
intro 20049
gen 20050
gen 20051
gen 20052
gen 20053
mp 2680 18958 20054
intro 20055
* 1049 2636
* 2042 57
+ 20057 20058
= 20059 0
+ 2644 2042
= 20061 0
+ 2645 0
= 2646 20063
refl 2646
law 20065
subst 20064 2042 2042 16837 20066
= 20061 19063
= 0 2645
spec 3 2644 3284
refl 2645
law 20071
subst 20069 2645 2644 20070 20072
refl 20061
law 20074
subst 20068 2644 2645 20073 20075
subst 20062 2646 2646 20067 20076
subst 20062 2646 1596 3284 20077
+ 2644 20058
+ 2644 0
= 20079 20080
spec 59 2042 3284
refl 20079
law 20083
subst 20081 20058 2042 20082 20084
+ 0 20058
= 20059 20086
= 20057 1063
refl 20057
law 20089
subst 20088 2636 2168 3284 20090
refl 20059
law 20092
subst 20087 20057 2644 20091 20093
subst 20060 20079 20061 20085 20094
subst 20060 20061 1596 20078 20095
* 2042 16000
+ 20057 19044
= 20097 20098
* 2042 1075
* 1049 19489
+ 20101 19044
= 20100 20102
all 20103
spec 1081 2042 3284
spec 20104 1094 20105
spec 20099 57 20106
subst 19977 20059 1596 20096 20107
subst 19978 2075 2075 19986 19991
subst 19977 2648 1596 20108 20109
mp 2649 20056 20110
intro 20111
= 2646 0
* 1049 2642
+ 20114 6652
= 20115 0
= 20115 6827
= 20114 1063
refl 20114
law 20119
subst 20118 2642 1589 3284 20120
refl 20115
law 20122
subst 20117 20114 1592 20121 20123
subst 20116 6821 1596 6826 20124
subst 20116 1596 1596 6820 20125
+ 2645 18139
+ 20114 5
= 20127 20128
+ 2644 8
+ 20130 18139
+ 20114 11
= 20131 20132
all 20133
+ 20130 1053
+ 2168 20
* 1049 20136
+ 20137 11
= 20135 20138
all 20139
all 20140
spec 1061 2168 3284
spec 20141 1788 20142
spec 20134 1 20143
spec 20129 57 20144
subst 20113 20115 1596 20126 20145
= 2646 19063
subst 20147 2645 2645 20072 20066
subst 20113 2646 2646 20067 20148
subst 20113 2646 1596 20146 20149
mp 2647 20112 20150
intro 20151
= 2642 0
* 1049 2640
+ 20154 7178
= 20155 0
= 20155 7188
= 20154 1063
refl 20154
law 20159
subst 20158 2640 1585 3284 20160
refl 20155
law 20162
subst 20157 20154 1588 20161 20163
subst 20156 7181 1589 7187 20164
subst 20156 1589 1589 6876 20165
+ 2168 9666
+ 20154 5
= 20167 20168
+ 2167 8
+ 20170 9666
+ 20154 11
= 20171 20172
all 20173
+ 20170 1053
+ 2150 20
* 1049 20176
+ 20177 11
= 20175 20178
all 20179
all 20180
spec 1061 2150 3284
spec 20181 1099 20182
spec 20174 1 20183
spec 20169 1 20184
subst 20153 20155 1589 20166 20185
+ 2168 0
= 2642 20187
refl 2642
law 20189
subst 20188 1788 1788 16822 20190
+ 0 1788
= 2642 20192
refl 2168
law 20194
subst 20193 2168 2168 20195 20190
subst 20153 2642 2642 20191 20196
subst 20153 2642 1589 20186 20197
mp 2643 20152 20198
intro 20199
= 2640 0
* 1049 2638
+ 20202 1069
= 20203 0
= 20203 6902
= 20202 1063
refl 20202
law 20207
subst 20206 2638 2175 3284 20208
refl 20203
law 20210
subst 20205 20202 2178 20209 20211
subst 20204 7255 7233 7259 20212
subst 20204 7233 1585 7254 20213
+ 2150 9703
+ 20202 222
= 20215 20216
+ 2149 8
+ 20218 9703
+ 20202 11
= 20219 20220
all 20221
+ 20218 1053
+ 2144 20
* 1049 20224
+ 20225 11
= 20223 20226
all 20227
all 20228
spec 1061 2144 3284
spec 20229 1088 20230
spec 20222 57 20231
spec 20217 57 20232
subst 20201 20203 1585 20214 20233
+ 2150 0
= 2640 20235
refl 2640
law 20237
subst 20236 1099 1099 6342 20238
= 2640 9719
refl 2150
law 20241
subst 20240 2150 2150 20242 20238
subst 20201 2640 2640 20239 20243
subst 20201 2640 1585 20234 20244
mp 2641 20200 20245
intro 20246
= 2638 0
* 1049 1566
+ 20249 6652
= 20250 0
= 20250 6827
= 20249 1063
refl 20249
law 20254
subst 20253 1566 1568 3284 20255
refl 20250
law 20257
subst 20252 20249 1575 20256 20258
subst 20251 7012 2175 7017 20259
subst 20251 2175 2175 7011 20260
+ 2144 9498
+ 20249 5
= 20262 20263
+ 2143 8
+ 20265 9498
+ 20249 11
= 20266 20267
all 20268
+ 20265 1053
+ 1565 20
* 1049 20271
+ 20272 11
= 20270 20273
all 20274
all 20275
spec 1061 1565 3284
spec 20276 1071 20277
spec 20269 1 20278
spec 20264 57 20279
subst 20248 20250 2175 20261 20280
= 2638 19650
refl 2638
law 20283
subst 20282 1088 1088 6327 20284
= 2638 9755
subst 20286 2144 2144 19706 20284
subst 20248 2638 2638 20285 20287
subst 20248 2638 2175 20281 20288
mp 2639 20247 20289
intro 20290
= 2636 0
* 1049 2634
* 2042 1
+ 20293 20294
= 20295 0
= 2168 0
+ 2168 1
spec 3 2168 3284
= 20298 20187
refl 20298
law 20301
subst 20300 1 1 3709 20302
= 2168 2
= 0 2168
spec 3 2167 3284
subst 20305 2168 2167 20306 20195
subst 20304 2167 2168 20307 20195
subst 20297 20298 20298 20303 20308
subst 20297 20298 2168 20299 20309
+ 2167 20294
+ 2167 0
= 20311 20312
spec 52 2042 3284
refl 20311
law 20315
subst 20313 20294 1 20314 20316
+ 0 20294
= 20295 20318
= 20293 1063
refl 20293
law 20321
subst 20320 2634 2150 3284 20322
refl 20295
law 20324
subst 20319 20293 2167 20323 20325
subst 20296 20311 2168 20317 20326
subst 20296 2168 2168 20310 20327
* 2042 9703
+ 20293 19044
= 20329 20330
spec 20104 1088 20105
spec 20331 1 20332
subst 20292 20295 2168 20328 20333
= 2636 19044
refl 2636
law 20336
subst 20335 1094 1094 14264 20337
subst 20292 2636 2168 20334 20338
mp 2637 20291 20339
intro 20340
= 2634 0
* 1049 2624
+ 20343 20058
= 20344 0
+ 2630 2042
= 20346 0
+ 2631 0
= 2632 20348
refl 2632
law 20350
subst 20349 2042 2042 16837 20351
= 20346 19063
= 0 2631
spec 3 2630 3284
refl 2631
law 20356
subst 20354 2631 2630 20355 20357
refl 20346
law 20359
subst 20353 2630 2631 20358 20360
subst 20347 2632 2632 20352 20361
subst 20347 2632 2150 3284 20362
+ 2630 20058
+ 2630 0
= 20364 20365
refl 20364
law 20367
subst 20366 20058 2042 20082 20368
= 20344 20086
= 20343 1063
refl 20343
law 20372
subst 20371 2624 2131 3284 20373
refl 20344
law 20375
subst 20370 20343 2630 20374 20376
subst 20345 20364 20346 20369 20377
subst 20345 20346 2150 20363 20378
* 2042 9498
+ 20343 19044
= 20380 20381
spec 20104 1071 20105
spec 20382 57 20383
subst 20342 20344 2150 20379 20384
= 2634 19044
refl 2634
law 20387
subst 20386 1088 1088 6327 20388
subst 20342 2634 2150 20385 20389
mp 2635 20341 20390
intro 20391
= 2632 0
* 1049 2628
+ 20394 6652
= 20395 0
= 0 2150
subst 20397 2150 2150 20242 20242
+ 2149 6652
+ 2149 0
= 20399 20400
refl 20399
law 20402
subst 20401 6652 57 6653 20403
= 20395 6827
= 20394 1063
refl 20394
law 20407
subst 20406 2628 2144 3284 20408
refl 20395
law 20410
subst 20405 20394 2149 20409 20411
subst 20396 20399 2150 20404 20412
subst 20396 2150 2150 20398 20413
+ 2631 18139
+ 20394 5
= 20415 20416
+ 2630 8
+ 20418 18139
+ 20394 11
= 20419 20420
all 20421
+ 20418 1053
+ 2131 20
* 1049 20424
+ 20425 11
= 20423 20426
all 20427
all 20428
spec 1061 2131 3284
spec 20429 1788 20430
spec 20422 1 20431
spec 20417 57 20432
subst 20393 20395 2150 20414 20433
= 2632 19063
subst 20435 2631 2631 20357 20351
subst 20393 2632 2632 20352 20436
subst 20393 2632 2150 20434 20437
mp 2633 20392 20438
intro 20439
= 2628 0
* 1049 2626
+ 20442 7178
= 20443 0
= 0 2144
subst 20445 2144 2144 19706 19706
+ 2143 7178
+ 2143 0
= 20447 20448
refl 20447
law 20450
subst 20449 7178 1 7184 20451
= 20443 7188
= 20442 1063
refl 20442
law 20455
subst 20454 2626 1565 3284 20456
refl 20443
law 20458
subst 20453 20442 2143 20457 20459
subst 20444 20447 2144 20452 20460
subst 20444 2144 2144 20446 20461
+ 2131 9666
+ 20442 5
= 20463 20464
+ 2130 8
+ 20466 9666
+ 20442 11
= 20467 20468
all 20469
+ 20466 1053
+ 2042 20
* 1049 20472
+ 20473 11
= 20471 20474
all 20475
all 20476
spec 1061 2042 3284
spec 20477 1099 20478
spec 20470 1 20479
spec 20465 1 20480
subst 20441 20443 2144 20462 20481
+ 2131 0
= 2628 20483
refl 2628
law 20485
subst 20484 1788 1788 16822 20486
= 2628 20192
refl 2131
law 20489
subst 20488 2131 2131 20490 20486
subst 20441 2628 2628 20487 20491
subst 20441 2628 2144 20482 20492
mp 2629 20440 20493
intro 20494
= 2626 0
* 1049 2374
+ 20497 1069
= 20498 0
+ 1746 1049
= 20500 0
+ 17515 1
= 20502 0
= 0 1565
subst 20504 1565 1565 19691 19691
= 1565 7371
subst 20506 1 1 3709 19691
= 20502 2
refl 20502
law 20509
subst 20508 17515 1564 17522 20510
subst 20503 1565 1565 20507 20511
subst 20503 1565 1565 20505 20512
spec 1067 1741 3284
subst 20501 20502 1565 20513 20514
+ 1746 1069
= 20516 17840
refl 20516
law 20518
subst 20517 1069 1049 6898 20519
= 20498 6902
= 20497 1063
refl 20497
law 20523
subst 20522 2374 1741 3284 20524
refl 20498
law 20526
subst 20521 20497 1746 20525 20527
subst 20499 20516 20500 20520 20528
subst 20499 20500 1565 20515 20529
+ 2042 9703
+ 20497 222
= 20531 20532
+ 1795 8
+ 20534 9703
+ 20497 11
= 20535 20536
all 20537
+ 20534 1053
+ 1788 20
* 1049 20540
+ 20541 11
= 20539 20542
all 20543
all 20544
spec 1061 1788 3284
spec 20545 1088 20546
spec 20538 57 20547
spec 20533 57 20548
subst 20496 20498 1565 20530 20549
+ 2042 0
= 2626 20551
refl 2626
law 20553
subst 20552 1099 1099 6342 20554
= 2626 9719
subst 20556 2042 2042 16837 20554
subst 20496 2626 2626 20555 20557
subst 20496 2626 1565 20550 20558
mp 2627 20495 20559
intro 20560
= 2624 0
* 1049 20058
+ 20563 20294
= 20564 0
= 2131 0
+ 2131 1
spec 3 2131 3284
= 20567 20483
refl 20567
law 20570
subst 20569 1 1 3709 20571
= 2131 2
= 0 2131
spec 3 2130 3284
subst 20574 2131 2130 20575 20490
subst 20573 2130 2131 20576 20490
subst 20566 20567 20567 20572 20577
subst 20566 20567 2131 20568 20578
+ 2130 20294
+ 2130 0
= 20580 20581
refl 20580
law 20583
subst 20582 20294 1 20314 20584
= 20564 20318
= 20563 1063
refl 20563
law 20588
subst 20587 20058 2042 20082 20589
refl 20564
law 20591
subst 20586 20563 2130 20590 20592
subst 20565 20580 2131 20585 20593
subst 20565 2131 2131 20579 20594
* 2042 6799
+ 20563 19044
= 20596 20597
spec 20104 57 20105
spec 20598 1 20599
subst 20562 20564 2131 20595 20600
= 2624 19044
refl 2624
law 20603
subst 20602 1071 1071 4535 20604
subst 20562 2624 2131 20601 20605
mp 2625 20561 20606
intro 20607
+ 7061 1796
= 20609 0
+ 1 1788
* 1049 20611
+ 20612 3487
= 20613 0
subst 19529 2042 2042 16837 16837
+ 1795 3487
= 20616 18139
refl 20616
law 20618
subst 20617 3487 57 3491 20619
= 20613 6960
= 20612 1063
spec 6 1788 3284
refl 20612
law 20624
subst 20622 20611 1788 20623 20625
refl 20613
law 20627
subst 20621 20612 1795 20626 20628
subst 20614 20616 2042 20620 20629
subst 20614 2042 2042 20615 20630
+ 7061 18139
+ 20612 222
= 20632 20633
+ 7088 18139
+ 20612 11
= 20635 20636
all 20637
spec 7099 1788 7100
spec 20638 57 20639
spec 20634 1 20640
subst 20610 20613 2042 20631 20641
= 20609 7105
refl 20609
law 20644
subst 20643 1796 1796 19941 20645
subst 19949 57 7061 7126 19946
subst 19930 20609 20609 20646 20647
subst 19930 20609 2042 20642 20648
mp 2623 20608 20649
intro 20650
= 2620 0
* 1049 2618
+ 20653 6652
= 20654 0
= 20654 6827
= 20653 1063
refl 20653
law 20658
subst 20657 2618 1589 3284 20659
refl 20654
law 20661
subst 20656 20653 1592 20660 20662
subst 20655 6821 1596 6826 20663
subst 20655 1596 1596 6820 20664
+ 2606 0
+ 1799 20666
+ 20653 5
= 20667 20668
+ 7936 20666
+ 20653 11
= 20670 20671
all 20672
spec 7947 2601 7948
spec 20673 1 20674
spec 20669 57 20675
subst 20652 20654 1596 20665 20676
subst 19617 2612 2612 19751 19756
= 2620 19758
subst 20679 1799 1799 18122 19756
subst 20652 2620 2620 20678 20680
subst 20652 2620 1596 20677 20681
mp 2621 20651 20682
intro 20683
= 2618 0
* 1049 2616
+ 20686 1069
= 20687 0
= 20687 6902
= 20686 1063
refl 20686
law 20691
subst 20690 2616 2179 3284 20692
refl 20687
law 20694
subst 20689 20686 6869 20693 20695
subst 20688 6892 6870 6901 20696
subst 20688 6870 1589 6891 20697
+ 2597 0
+ 1793 20699
+ 20686 222
= 20700 20701
+ 8012 20699
+ 20686 11
= 20703 20704
all 20705
spec 8023 2481 8024
spec 20706 57 20707
spec 20702 57 20708
subst 20685 20687 1589 20698 20709
= 2618 8029
refl 2618
law 20712
subst 20711 2601 2601 19736 20713
+ 0 2601
= 2618 20715
subst 20716 1793 1793 6357 20713
subst 20685 2618 2618 20714 20717
subst 20685 2618 1589 20710 20718
mp 2619 20684 20719
intro 20720
= 2616 0
* 1049 2614
+ 20723 3487
= 20724 0
= 20724 6960
= 20723 1063
refl 20723
law 20728
subst 20727 2614 2175 3284 20729
refl 20724
law 20731
subst 20726 20723 2178 20730 20732
subst 20725 6954 2179 6959 20733
subst 20725 2179 2179 6953 20734
+ 1099 20400
+ 20723 222
= 20736 20737
+ 8088 20400
+ 20723 11
= 20739 20740
all 20741
spec 8099 2144 8100
spec 20742 57 20743
spec 20738 1 20744
subst 20722 20724 2179 20735 20745
= 2616 8105
refl 2616
law 20748
subst 20747 2481 2481 19721 20749
+ 0 2481
= 2616 20751
subst 20752 1099 1099 6342 20749
subst 20722 2616 2616 20750 20753
subst 20722 2616 2179 20746 20754
mp 2617 20721 20755
intro 20756
= 2614 0
* 1049 2508
+ 20759 3487
= 20760 0
= 20760 6960
= 20759 1063
refl 20759
law 20764
subst 20763 2508 1568 3284 20765
refl 20760
law 20767
subst 20762 20759 1575 20766 20768
subst 20761 7296 2175 7300 20769
subst 20761 2175 2175 7011 20770
+ 1088 20448
+ 20759 222
= 20772 20773
+ 7522 20448
+ 20759 11
= 20775 20776
all 20777
spec 7533 1565 7534
spec 20778 57 20779
spec 20774 1 20780
subst 20758 20760 2175 20771 20781
= 2614 10055
refl 2614
law 20784
subst 20783 2144 2144 19706 20785
+ 0 2144
= 2614 20787
subst 20788 1088 1088 6327 20785
subst 20758 2614 2614 20786 20789
subst 20758 2614 2175 20782 20790
mp 2615 20757 20791
intro 20792
= 2611 0
+ 2607 7061
= 20795 0
+ 2601 1
* 1049 20797
+ 20798 6652
= 20799 0
= 0 2612
subst 20801 2612 2612 19751 19751
+ 2606 6652
= 20803 20666
refl 20803
law 20805
subst 20804 6652 57 6653 20806
= 20799 6827
= 20798 1063
spec 3 2601 3284
refl 20798
law 20811
subst 20809 20797 2601 20810 20812
refl 20799
law 20814
subst 20808 20798 2606 20813 20815
subst 20800 20803 2612 20807 20816
subst 20800 2612 2612 20802 20817
+ 2607 7573
+ 20798 5
= 20819 20820
+ 2606 8
+ 20822 7573
+ 20798 11
= 20823 20824
all 20825
+ 20822 1053
+ 2601 20
* 1049 20828
+ 20829 11
= 20827 20830
all 20831
all 20832
spec 1061 2601 3284
spec 20833 1 20834
spec 20826 1 20835
spec 20821 57 20836
subst 20796 20799 2612 20818 20837
subst 19620 57 7061 7126 19622
= 2611 1046
refl 2607
law 20841
subst 20840 2607 2607 20842 19622
subst 20794 2611 20795 20839 20843
subst 20794 20795 2612 20838 20844
mp 2613 20793 20845
intro 20846
= 2609 0
* 1049 2596
+ 20849 3784
= 20850 0
+ 2603 1071
= 20852 0
+ 2604 0
= 2605 20854
refl 2605
law 20856
subst 20855 1071 1071 4535 20857
= 20852 10175
= 0 2604
spec 3 2603 3284
refl 2604
law 20862
subst 20860 2604 2603 20861 20863
refl 20852
law 20865
subst 20859 2603 2604 20864 20866
subst 20853 2605 2605 20858 20867
subst 20853 2605 2607 3284 20868
+ 2603 3784
+ 2603 0
= 20870 20871
refl 20870
law 20873
subst 20872 3784 1071 3785 20874
= 20850 10193
= 20849 1063
refl 20849
law 20878
subst 20877 2596 2598 3284 20879
refl 20850
law 20881
subst 20876 20849 2603 20880 20882
subst 20851 20870 20852 20875 20883
subst 20851 20852 2607 20869 20884
* 1071 20699
+ 20849 3701
= 20886 20887
spec 7647 2481 7648
spec 20888 57 20889
subst 20848 20850 2607 20885 20890
subst 19626 2601 2601 19736 19741
subst 20848 2609 2607 20891 20892
mp 2610 20847 20893
intro 20894
= 2605 0
* 1049 2600
+ 20897 7178
= 20898 0
= 0 2607
subst 20900 2607 2607 20842 20842
+ 2606 7178
= 20902 20666
refl 20902
law 20904
subst 20903 7178 1 7184 20905
= 20898 7188
= 20897 1063
refl 20897
law 20909
subst 20908 2600 2601 3284 20910
refl 20898
law 20912
subst 20907 20897 2606 20911 20913
subst 20899 20902 2607 20906 20914
subst 20899 2607 2607 20901 20915
+ 2604 6799
+ 20897 5
= 20917 20918
+ 2603 8
+ 20920 6799
+ 20897 11
= 20921 20922
all 20923
+ 20920 1053
+ 2598 20
* 1049 20926
+ 20927 11
= 20925 20928
all 20929
all 20930
spec 1061 2598 3284
spec 20931 57 20932
spec 20924 1 20933
spec 20919 1 20934
subst 20896 20898 2607 20916 20935
= 2605 10175
subst 20937 2604 2604 20863 20857
subst 20896 2605 2605 20858 20938
subst 20896 2605 2607 20936 20939
mp 2608 20895 20940
intro 20941
= 2600 0
+ 2598 7061
= 20944 0
* 1049 19637
+ 20946 6652
= 20947 0
= 0 2601
subst 20949 2601 2601 19736 19736
+ 2597 6652
= 20951 20699
refl 20951
law 20953
subst 20952 6652 57 6653 20954
= 20947 6827
= 20946 1063
refl 20946
law 20958
subst 20957 19637 2481 19638 20959
refl 20947
law 20961
subst 20956 20946 2597 20960 20962
subst 20948 20951 2601 20955 20963
subst 20948 2601 2601 20950 20964
+ 2598 7573
+ 20946 5
= 20966 20967
+ 2597 8
+ 20969 7573
+ 20946 11
= 20970 20971
all 20972
+ 20969 1053
+ 2481 20
* 1049 20975
+ 20976 11
= 20974 20977
all 20978
all 20979
spec 1061 2481 3284
spec 20980 1 20981
spec 20973 1 20982
spec 20968 57 20983
subst 20945 20947 2601 20965 20984
subst 19629 57 7061 7126 19631
= 2600 1046
refl 2598
law 20988
subst 20987 2598 2598 20989 19631
subst 20943 2600 20944 20986 20990
subst 20943 20944 2601 20985 20991
mp 2602 20942 20992
intro 20993
= 2596 0
* 1049 2594
+ 20996 7605
= 20997 0
= 2598 0
+ 2598 1
spec 3 2598 3284
= 21000 19628
refl 21000
law 21003
subst 21002 1 1 3709 21004
= 2598 2
= 0 2598
spec 3 2597 3284
subst 21007 2598 2597 21008 20989
subst 21006 2597 2598 21009 20989
subst 20999 21000 21000 21005 21010
subst 20999 21000 2598 21001 21011
+ 2597 7605
= 21013 20699
refl 21013
law 21015
subst 21014 7605 1 7624 21016
= 20997 7628
= 20996 1063
refl 20996
law 21020
subst 21019 2594 2481 3284 21021
refl 20997
law 21023
subst 21018 20996 2597 21022 21024
subst 20998 21013 2598 21017 21025
subst 20998 2598 2598 21012 21026
* 1071 20400
+ 20996 3701
= 21028 21029
spec 7647 2144 7648
spec 21030 1 21031
subst 20995 20997 2598 21027 21032
subst 19635 2481 2481 19721 19726
subst 20995 2596 2598 21033 21034
mp 2599 20994 21035
intro 21036
= 2594 0
* 1049 2476
+ 21039 7605
= 21040 0
= 0 2481
spec 3 2149 3284
subst 21042 2481 2149 21043 19721
subst 19644 2149 2481 21044 19721
subst 19636 19637 19637 19643 21045
subst 19636 19637 2481 19638 21046
+ 2149 7605
= 21048 20400
refl 21048
law 21050
subst 21049 7605 1 7624 21051
= 21040 7628
= 21039 1063
refl 21039
law 21055
subst 21054 2476 2144 3284 21056
refl 21040
law 21058
subst 21053 21039 2149 21057 21059
subst 21041 21048 2481 21052 21060
subst 21041 2481 2481 21047 21061
* 1071 20448
+ 21039 3701
= 21063 21064
spec 7647 1565 7648
spec 21065 1 21066
subst 21038 21040 2481 21062 21067
subst 19646 2144 2144 19706 19711
subst 21038 2594 2481 21068 21069
mp 2595 21037 21070
intro 21071
= 2592 0
+ 2042 7061
= 21074 0
* 1049 16814
+ 21076 1069
= 21077 0
= 21077 6902
= 21076 1063
refl 21076
law 21081
subst 21080 16814 1788 16815 21082
refl 21077
law 21084
subst 21079 21076 1795 21083 21085
subst 21078 18138 18115 18143 21086
subst 21078 18115 1799 18137 21087
+ 2042 7573
+ 21076 222
= 21089 21090
+ 20534 7573
+ 21076 11
= 21092 21093
all 21094
spec 20545 1 20546
spec 21095 57 21096
spec 21091 57 21097
subst 21075 21077 1799 21088 21098
= 2592 20551
refl 2592
law 21101
subst 21100 57 7061 7126 21102
= 2592 1046
subst 21104 2042 2042 16837 21102
subst 21073 2592 21074 21103 21105
subst 21073 21074 1799 21099 21106
mp 2593 21072 21107
intro 21108
= 2590 0
* 1049 2588
+ 21111 6652
= 21112 0
+ 1795 6652
= 21114 18139
refl 21114
law 21116
subst 21115 6652 57 6653 21117
= 21112 6827
= 21111 1063
refl 21111
law 21121
subst 21120 2588 1788 3284 21122
refl 21112
law 21124
subst 21119 21111 1795 21123 21125
subst 21113 21114 2042 21118 21126
subst 21113 2042 2042 20615 21127
+ 1653 7518
+ 21111 5
= 21129 21130
+ 1652 8
+ 21132 7518
+ 21111 11
= 21133 21134
all 21135
+ 21132 1053
+ 1645 20
* 1049 21138
+ 21139 11
= 21137 21140
all 21141
all 21142
spec 1061 1645 3284
spec 21143 1085 21144
spec 21136 1 21145
spec 21131 57 21146
subst 21110 21112 2042 21128 21147
subst 19532 1330 1330 5114 19534
= 2590 7543
refl 1653
law 21151
subst 21150 1653 1653 21152 19534
subst 21110 2590 2590 21149 21153
subst 21110 2590 2042 21148 21154
mp 2591 21109 21155
intro 21156
= 2588 0
* 1049 2586
+ 21159 7178
= 21160 0
= 0 1788
subst 21162 1788 1788 16822 16822
+ 1787 7178
= 21164 9666
refl 21164
law 21166
subst 21165 7178 1 7184 21167
= 21160 7188
= 21159 1063
refl 21159
law 21171
subst 21170 2586 1099 3284 21172
refl 21160
law 21174
subst 21169 21159 1787 21173 21175
subst 21161 21164 1788 21168 21176
subst 21161 1788 1788 21163 21177
+ 1645 9498
+ 21159 5
= 21179 21180
+ 7389 9498
+ 21159 11
= 21182 21183
all 21184
spec 7400 1071 7401
spec 21185 1 21186
spec 21181 1 21187
subst 21158 21160 1788 21178 21188
= 2588 5086
refl 2588
law 21191
subst 21190 1085 1085 4550 21192
= 2588 4557
subst 21194 1645 1645 8052 21192
subst 21158 2588 2588 21193 21195
subst 21158 2588 1788 21189 21196
mp 2589 21157 21197
intro 21198
= 2586 0
* 1049 1087
+ 21201 3487
= 21202 0
= 0 1099
subst 21204 1099 1099 6342 6342
+ 1093 3487
= 21206 9703
refl 21206
law 21208
subst 21207 3487 57 3491 21209
= 21202 6960
= 21201 1063
refl 21201
law 21213
subst 21212 1087 1088 3284 21214
refl 21202
law 21216
subst 21211 21201 1093 21215 21217
subst 21203 21206 1099 21210 21218
subst 21203 1099 1099 21205 21219
+ 1330 6799
+ 21201 222
= 21221 21222
+ 7465 6799
+ 21201 11
= 21224 21225
all 21226
spec 7476 57 7477
spec 21227 57 21228
spec 21223 1 21229
subst 21200 21202 1099 21220 21230
= 2586 7482
refl 2586
law 21233
subst 21232 1071 1071 4535 21234
= 2586 10175
subst 21236 1330 1330 5114 21234
subst 21200 2586 2586 21235 21237
subst 21200 2586 1099 21231 21238
mp 2587 21199 21239
intro 21240
* 19478 118
s 21242
= 10 21243
imp 21244 95
all 21245
imp 21246 95
* 0 21243
+ 21248 8
= 133 21249
imp 21250 95
all 21251
imp 21252 95
imp 21253 95
imp 21247 21254
imp 21255 95
imp 21256 95
all 21257
* 1967 118
spec 5337 21259 5350
+ 19032 0
= 21261 20
imp 21262 95
all 21263
imp 21264 95
* 1741 598
s 21266
s 21267
* 21268 133
s 21269
= 10 21270
imp 21271 95
all 21272
imp 21273 95
* 0 21270
+ 21275 8
= 261 21276
imp 21277 95
all 21278
imp 21279 95
imp 21280 95
imp 21274 21281
imp 21282 95
imp 21283 95
all 21284
spec 5391 2440 5404
= 19177 118
imp 21287 95
all 21288
imp 21289 95
+ 13681 18983
+ 21291 0
= 21292 118
imp 21293 95
all 21294
imp 21295 95
= 19177 21291
imp 21297 95
all 21298
imp 21299 95
+ 13962 19260
= 19182 21301
imp 21302 95
all 21303
imp 21304 95
+ 21301 0
= 21306 8
imp 21307 95
all 21308
imp 21309 95
imp 21310 19243
imp 21305 21311
+ 14179 19477
spec 19256 21313 19257
spec 21312 20 21314
= 19032 21313
= 19008 0
imp 21317 19243
spec 116 19032 3284
spec 21318 21313 21319
* 2060 261
* 2060 0
* 1967 0
+ 16283 21323
= 21322 21324
+ 2012 8
* 21326 0
+ 16283 65
= 21327 21328
all 21329
spec 86 2012 3284
spec 21330 1967 21331
spec 21325 261 21332
= 19008 5465
= 0 2060
= 2060 0
= 2060 18100
refl 2060
law 21338
subst 21337 1967 1967 16353 21339
+ 0 1967
= 2060 21341
subst 21342 2012 2012 14317 21339
subst 21336 2060 2060 21340 21343
subst 21336 2060 2035 3284 21344
subst 21335 2060 2035 21345 21339
subst 19065 2035 2060 21346 19120
refl 19032
law 21348
subst 21334 2035 2060 21347 21349
subst 21317 21321 21313 21333 21350
mp 21316 21320 21351
mp 21300 21315 21352
+ 20 18983
+ 21354 0
= 21355 118
imp 21356 95
all 21357
imp 21358 95
= 21292 21354
imp 21360 95
all 21361
imp 21362 95
+ 118 19260
= 21306 21364
imp 21365 95
all 21366
imp 21367 95
+ 21364 0
= 21369 8
imp 21370 95
all 21371
imp 21372 95
imp 21373 21310
imp 21368 21374
+ 13983 19281
+ 21376 0
= 21377 20
imp 21378 95
all 21379
imp 21380 95
= 21377 8
imp 21382 95
all 21383
imp 21384 95
imp 114 21385
imp 21381 21386
all 21387
+ 8 19477
spec 131 21313 3284
spec 21388 21389 21390
spec 21375 20 21391
+ 18983 0
= 21393 18983
imp 21394 95
all 21395
imp 21396 95
= 16435 20
imp 21398 95
all 21399
imp 21400 95
= 16450 118
imp 21402 95
all 21403
imp 21404 95
+ 19260 0
= 21406 8
imp 21407 95
all 21408
imp 21409 95
= 21306 141
imp 21411 95
all 21412
imp 21413 95
imp 21410 21414
imp 21405 21415
= 16670 133
imp 21417 95
all 21418
imp 21419 95
+ 13983 20
+ 21421 0
= 21422 5644
imp 21423 95
all 21424
imp 21425 95
imp 114 21426
imp 21420 21427
all 21428
= 16714 118
imp 21430 95
all 21431
imp 21432 95
+ 14005 20
+ 21434 0
= 21435 141
imp 21436 95
all 21437
imp 21438 95
imp 114 21439
imp 21433 21440
all 21441
all 21442
spec 150 14179 3284
spec 21443 8 21444
spec 21429 19477 21445
spec 21416 19477 21446
= 16435 8
imp 21448 95
all 21449
imp 21450 95
= 16450 20
imp 21452 95
all 21453
imp 21454 95
imp 114 16454
imp 21455 21456
spec 16885 0 16886
spec 21457 8 21458
* 1741 605
s 21460
s 21461
* 21462 261
s 21463
= 10 21464
imp 21465 95
all 21466
imp 21467 95
* 0 21464
+ 21469 8
= 598 21470
imp 21471 95
all 21472
imp 21473 95
imp 21474 95
imp 21468 21475
imp 21476 95
imp 21477 16454
imp 5771 21478
imp 4672 21479
* 1741 776
s 21481
s 21482
* 21483 20
s 21484
= 10 21485
imp 21486 95
all 21487
imp 21488 95
* 0 21485
+ 21490 8
= 605 21491
imp 21492 95
all 21493
imp 21494 95
imp 21495 95
imp 21489 21496
imp 21497 95
imp 21498 16882
imp 5812 21499
imp 4718 21500
all 21501
* 1741 809
s 21503
s 21504
* 21505 20
s 21506
= 10 21507
imp 21508 95
all 21509
imp 21510 95
* 0 21507
+ 21512 8
= 118 21513
imp 21514 95
all 21515
imp 21516 95
imp 21517 95
imp 21511 21518
imp 21519 95
= 16714 8
imp 21521 95
all 21522
imp 21523 95
imp 21520 21524
imp 5863 21525
imp 5838 21526
all 21527
all 21528
spec 2468 261 3284
spec 21529 133 21530
spec 21502 118 21531
spec 21480 0 21532
mp 4407 21533 3284
mp 5735 21534 3284
mp 21283 21535 3284
mp 21451 21459 21536
* 18984 133
s 21538
= 175 21539
imp 21540 95
all 21541
imp 21542 95
* 0 21539
+ 21544 20
= 261 21545
imp 21546 95
all 21547
imp 21548 95
imp 21549 95
imp 21543 21550
imp 21551 95
= 21393 4114
imp 21553 95
all 21554
imp 21555 95
+ 21267 0
= 21557 18983
imp 21558 95
all 21559
imp 21560 95
+ 21461 0
= 21562 19260
imp 21563 95
all 21564
imp 21565 95
= 21406 2193
imp 21567 95
all 21568
imp 21569 95
= 175 21464
imp 21571 95
all 21572
imp 21573 95
+ 21469 20
= 598 21575
imp 21576 95
all 21577
imp 21578 95
imp 21579 95
imp 21574 21580
imp 21581 95
* 19261 261
s 21583
= 10 21584
imp 21585 95
all 21586
imp 21587 95
* 0 21584
+ 21589 8
= 598 21590
imp 21591 95
all 21592
imp 21593 95
imp 21594 95
imp 21588 21595
imp 21596 95
imp 21597 114
imp 21582 21598
imp 21570 21599
imp 21566 21600
+ 21482 0
= 21602 19281
imp 21603 95
all 21604
imp 21605 95
+ 19281 0
= 21607 4024
imp 21608 95
all 21609
imp 21610 95
* 21483 598
s 21612
= 175 21613
imp 21614 95
all 21615
imp 21616 95
* 0 21613
+ 21618 20
= 605 21619
imp 21620 95
all 21621
imp 21622 95
imp 21623 95
imp 21617 21624
imp 21625 95
* 19282 598
s 21627
= 10 21628
imp 21629 95
all 21630
imp 21631 95
* 0 21628
+ 21633 8
= 605 21634
imp 21635 95
all 21636
imp 21637 95
imp 21638 95
imp 21632 21639
imp 21640 95
imp 21641 114
imp 21626 21642
imp 21611 21643
imp 21606 21644
all 21645
= 119 19303
imp 21647 95
all 21648
imp 21649 95
+ 19303 0
= 21651 4090
imp 21652 95
all 21653
imp 21654 95
* 19304 605
s 21656
= 10 21657
imp 21658 95
all 21659
imp 21660 95
* 0 21657
+ 21662 8
= 776 21663
imp 21664 95
all 21665
imp 21666 95
imp 21667 95
imp 21661 21668
imp 21669 95
imp 21670 114
imp 5714 21671
imp 21655 21672
imp 21650 21673
all 21674
all 21675
* 1741 261
s 21677
spec 6063 19477 6115
spec 21676 21678 21679
spec 21646 0 21680
spec 21601 8 21681
s 1741
+ 21683 0
= 21684 1967
imp 21685 95
all 21686
imp 21687 95
* 1967 8
= 21562 21689
imp 21690 95
all 21691
imp 21692 95
imp 6134 21693
imp 4672 21694
imp 21688 21695
* 1741 20
s 21697
+ 21698 0
= 21699 21689
imp 21700 95
all 21701
imp 21702 95
imp 114 21703
imp 260 21704
imp 21688 21705
all 21706
= 21684 118
imp 21708 95
all 21709
imp 21710 95
= 21699 154
imp 21712 95
all 21713
imp 21714 95
imp 114 21715
imp 260 21716
imp 21711 21717
all 21718
all 21719
spec 1143 1741 3284
spec 21720 1967 21721
spec 21707 261 21722
spec 21696 261 21723
+ 21683 1149
= 21725 1967
spec 21686 1149 3284
= 21725 0
= 0 1967
subst 21729 1967 1967 16353 16350
= 2472 3748
refl 2472
law 21732
subst 21731 1149 1149 3815 21733
= 21725 8110
= 21683 0
spec 1047 1741 3284
subst 21736 2138 1559 3284 21737
= 21683 199
refl 21683
law 21740
subst 21739 1741 1741 8413 21741
subst 21736 21683 1559 21738 21742
refl 21725
law 21744
subst 21735 21683 1559 21743 21745
subst 21728 2472 2472 21734 21746
subst 21728 2472 1967 3284 21747
subst 21728 1967 1967 21730 21748
mp 21726 21727 21749
intro 21750
mp 21688 21724 21751
mp 4407 21752 3284
mp 6123 21753 6420
mp 21561 21682 21754
= 19357 4114
imp 21756 95
all 21757
imp 21758 95
= 21393 18984
imp 21760 95
all 21761
imp 21762 95
= 21406 19261
imp 21764 95
all 21765
imp 21766 95
= 19362 8
imp 21768 95
all 21769
imp 21770 95
imp 21771 21410
imp 21767 21772
= 21607 20
imp 21774 95
all 21775
imp 21776 95
= 21607 8
imp 21778 95
all 21779
imp 21780 95
imp 114 21781
imp 21777 21782
all 21783
spec 131 19477 3284
spec 21784 19478 21785
spec 21773 4048 21786
spec 108 19477 3284
mp 21763 21787 21788
= 19484 1596
imp 21790 95
all 21791
imp 21792 95
= 19362 3972
imp 21794 95
all 21795
imp 21796 95
imp 6134 21797
imp 4672 21798
imp 21793 21799
= 19499 3972
imp 21801 95
all 21802
imp 21803 95
imp 114 21804
imp 260 21805
imp 21793 21806
all 21807
spec 19520 1596 19521
spec 21808 261 21809
spec 21800 261 21810
+ 19483 2504
= 21812 1596
spec 21791 2504 3284
= 21812 0
= 2516 19531
= 2504 0
+ 2501 0
= 2503 21818
refl 2503
law 21820
subst 21819 57 57 3695 21821
= 2504 1046
= 2500 0
= 2499 3701
= 2495 0
+ 2495 1
spec 3 2495 3284
+ 2495 0
= 21827 21829
refl 21827
law 21831
subst 21830 1 1 3709 21832
= 2495 2
= 2494 0
= 2497 3701
= 2489 0
+ 2484 0
= 2488 21838
refl 2488
law 21840
subst 21839 57 57 3695 21841
= 2489 1046
= 2483 0
= 2486 3701
= 2479 0
= 2478 19650
refl 2478
law 21848
subst 21847 57 57 3695 21849
= 2479 1046
refl 2479
law 21852
subst 21851 2143 2144 19704 21853
subst 21846 2478 2478 21850 21854
subst 21846 2478 2479 3284 21855
refl 2486
law 21857
subst 21845 2479 2479 21856 21858
* 0 2479
= 2483 21860
refl 2483
law 21862
subst 21861 1049 1071 3284 21863
subst 21844 2486 2486 21859 21864
subst 21844 2486 2484 3284 21865
refl 2489
law 21867
subst 21843 2483 2484 21866 21868
subst 21837 2488 2488 21842 21869
subst 21837 2488 2489 3284 21870
refl 2497
law 21872
subst 21836 2489 2489 21871 21873
* 0 2489
= 2494 21875
refl 2494
law 21877
subst 21876 1049 1071 3284 21878
subst 21835 2497 2497 21874 21879
subst 21835 2497 2495 3284 21880
refl 2495
law 21882
subst 21834 2494 2495 21881 21883
subst 21826 21827 21827 21833 21884
subst 21826 21827 2495 21828 21885
refl 2499
law 21887
subst 21825 2495 2495 21886 21888
* 0 2495
= 2500 21890
refl 2500
law 21892
subst 21891 1049 1071 3284 21893
subst 21824 2499 2499 21889 21894
subst 21824 2499 2501 3284 21895
refl 2504
law 21897
subst 21823 2500 2501 21896 21898
subst 21817 2503 2503 21822 21899
subst 21817 2503 2504 3284 21900
refl 2516
law 21902
subst 21816 2504 2504 21901 21903
+ 0 2504
= 21812 21905
refl 21812
law 21907
subst 21906 19483 1653 19544 21908
subst 21815 2516 2516 21904 21909
subst 21815 2516 1596 3284 21910
subst 21815 1596 1596 3921 21911
mp 21813 21814 21912
intro 21913
mp 21793 21811 21914
mp 4407 21915 3284
mp 6123 21916 6420
mp 21759 21789 21917
mp 21556 21755 21918
mp 21283 21919 3284
mp 21552 21920 3284
mp 210 21537 21921
mp 21401 21447 21922
spec 98 19477 3284
mp 21397 21923 21924
mp 21363 21392 21925
= 21389 20
= 21354 0
imp 21928 21373
spec 116 21389 3284
spec 21929 20 21930
= 222 18983
imp 21932 95
all 21933
imp 21934 95
* 18983 0
= 21936 4114
imp 21937 95
all 21938
imp 21939 95
imp 21940 95
imp 21935 21941
imp 21942 95
= 20 21389
imp 21943 21944
imp 21943 95
imp 21946 40
imp 21947 95
imp 21945 21948
= 751 18987
imp 21950 95
all 21951
imp 21952 95
+ 18992 118
= 261 21954
imp 21955 95
all 21956
imp 21957 95
imp 21958 95
imp 21953 21959
imp 21960 95
= 19362 2193
imp 21962 95
all 21963
imp 21964 95
= 751 21584
imp 21966 95
all 21967
imp 21968 95
+ 21589 118
= 598 21970
imp 21971 95
all 21972
imp 21973 95
imp 21974 95
imp 21969 21975
imp 21976 95
= 222 19260
imp 21978 95
all 21979
imp 21980 95
* 19260 0
= 21982 2193
imp 21983 95
all 21984
imp 21985 95
imp 21986 95
imp 21981 21987
imp 21988 95
= 0 21354
imp 21989 21990
imp 21989 95
imp 21992 6555
imp 21993 95
imp 21991 21994
imp 21995 95
imp 19277 21996
imp 21977 21997
imp 21965 21998
= 19402 4024
imp 22000 95
all 22001
imp 22002 95
= 175 21628
imp 22004 95
all 22005
imp 22006 95
+ 21633 20
= 605 22008
imp 22009 95
all 22010
imp 22011 95
imp 22012 95
imp 22007 22013
imp 22014 95
= 10 19413
imp 22016 95
all 22017
imp 22018 95
+ 19418 8
= 605 22020
imp 22021 95
all 22022
imp 22023 95
imp 22024 95
imp 22019 22025
imp 22026 95
= 222 19281
imp 22028 95
all 22029
imp 22030 95
* 19281 0
= 22032 4024
imp 22033 95
all 22034
imp 22035 95
imp 22036 95
imp 22031 22037
imp 22038 95
+ 8 19260
= 0 22040
imp 22039 22041
imp 22039 95
imp 22043 1017
imp 22044 95
imp 22042 22045
imp 22046 95
imp 22027 22047
imp 22015 22048
imp 22003 22049
all 22050
spec 5734 19477 3284
spec 22051 8 22052
spec 21999 20 22053
mp 21759 22054 21917
mp 21552 22055 3284
mp 21961 22056 3284
mp 21945 3284 3284
intro 22058
intro 22059
mp 21949 22057 22060
intro 22061
dne 22062
= 222 1967
imp 22064 95
all 22065
imp 22066 95
= 222 21689
imp 22068 95
all 22069
imp 22070 95
imp 331 22071
imp 22067 22072
spec 338 1967 3284
spec 22073 261 22074
spec 22065 1962 3284
= 2518 0
= 2518 222
= 1962 0
+ 1962 1
spec 3 1962 3284
= 22080 10611
refl 22080
law 22083
subst 22082 1 1 3709 22084
= 1962 2
subst 22086 1961 1962 16348 10619
subst 22079 22080 22080 22085 22087
subst 22079 22080 1962 22081 22088
refl 2518
law 22090
subst 22078 1962 1962 22089 22091
+ 0 1962
= 2518 22093
subst 22094 57 57 6658 22091
subst 22077 2518 2518 22092 22095
subst 22077 2518 1967 3284 22096
subst 22077 1967 1967 21730 22097
mp 2519 22076 22098
intro 22099
mp 22067 22075 22100
mp 4407 22101 3284
mp 21935 3284 22102
* 19477 1741
= 22104 4048
spec 21938 1741 3284
* 18983 1741
= 22107 0
* 261 1741
* 1967 22109
* 598 1741
* 1967 22111
= 22112 0
* 1967 21677
* 1967 21266
= 22115 0
* 2553 261
* 2553 598
= 22118 5465
= 2553 0
= 2553 21323
refl 2553
law 22122
subst 22121 1741 1741 8413 22123
= 2553 8417
subst 22125 1967 1967 16353 22123
subst 22120 2553 2553 22124 22126
subst 22120 2553 1596 3284 22127
subst 22120 1596 1596 3921 22128
refl 22117
law 22130
subst 22119 2553 1596 22129 22131
= 0 22118
* 2553 0
* 1741 0
* 1967 22135
= 22134 22136
* 21689 0
* 1967 65
= 22138 22139
all 22140
spec 92 1967 3284
spec 22141 1741 22142
spec 22137 261 22143
subst 22133 22117 22114 22144 22131
subst 22116 22117 4048 22132 22145
= 22112 21323
spec 6715 1741 6716
refl 22110
law 22149
subst 22147 22109 21677 22148 22150
subst 22113 22114 4048 22146 22151
* 1967 6714
= 21936 22153
spec 22141 261 22142
spec 22154 1741 22155
subst 22108 22110 4048 22152 22156
mp 22105 22106 22157
intro 22158
mp 21940 22103 22159
intro 22160
mp 21943 22063 22161
subst 6479 20 21389 22162 6733
mp 21927 21931 22163
mp 21359 21926 22164
mp 21296 21353 22165
mp 21290 3284 22166
intro 22167
gen 22168
mp 21285 21286 22169
intro 22170
dne 22171
mp 21265 3284 22172
intro 22173
gen 22174
mp 21258 21260 22175
intro 22176
dne 22177
intro 22178
intro 22179
intro 22180
gen 22181
gen 22182
gen 22183
gen 22184
mp 2585 21241 22185
intro 22186
* 1049 2541
* 1967 57
+ 22188 22189
= 22190 0
+ 2549 1967
= 22192 0
+ 2550 0
= 2551 22194
refl 2551
law 22196
subst 22195 1967 1967 16350 22197
= 22192 21341
= 0 2550
spec 3 2549 3284
refl 2550
law 22202
subst 22200 2550 2549 22201 22203
refl 22192
law 22205
subst 22199 2549 2550 22204 22206
subst 22193 2551 2551 22198 22207
subst 22193 2551 1596 3284 22208
+ 2549 22189
+ 2549 0
= 22210 22211
spec 59 1967 3284
refl 22210
law 22214
subst 22212 22189 1967 22213 22215
+ 0 22189
= 22190 22217
= 22188 1063
refl 22188
law 22220
subst 22219 2541 2539 3284 22221
refl 22190
law 22223
subst 22218 22188 2549 22222 22224
subst 22191 22210 22192 22216 22225
subst 22191 22192 1596 22209 22226
* 1967 7446
+ 22188 21323
= 22228 22229
* 1967 1075
* 1049 21689
+ 22232 21323
= 22231 22233
all 22234
spec 1081 1967 3284
spec 22235 1146 22236
spec 22230 57 22237
subst 22120 22190 1596 22227 22238
subst 22121 1741 1741 8410 22123
subst 22120 2553 1596 22239 22240
mp 2554 22187 22241
intro 22242
= 2551 0
* 1049 2547
+ 22245 6652
= 22246 0
= 22246 6827
= 22245 1063
refl 22245
law 22250
subst 22249 2547 1589 3284 22251
refl 22246
law 22253
subst 22248 22245 1592 22252 22254
subst 22247 6821 1596 6826 22255
subst 22247 1596 1596 6820 22256
+ 2550 13454
+ 22245 5
= 22258 22259
+ 2549 8
+ 22261 13454
+ 22245 11
= 22262 22263
all 22264
+ 22261 1053
+ 2539 20
* 1049 22267
+ 22268 11
= 22266 22269
all 22270
all 22271
spec 1061 2539 3284
spec 22272 1958 22273
spec 22265 1 22274
spec 22260 57 22275
subst 22244 22246 1596 22257 22276
= 2551 21341
subst 22278 2550 2550 22203 22197
subst 22244 2551 2551 22198 22279
subst 22244 2551 1596 22277 22280
mp 2552 22243 22281
intro 22282
= 2547 0
* 1049 2545
+ 22285 1069
= 22286 0
= 22286 6902
= 22285 1063
refl 22285
law 22290
subst 22289 2545 2179 3284 22291
refl 22286
law 22293
subst 22288 22285 6869 22292 22294
subst 22287 6892 6870 6901 22295
subst 22287 6870 1589 6891 22296
+ 2539 8069
+ 22285 222
= 22298 22299
+ 2494 8
+ 22301 8069
+ 22285 11
= 22302 22303
all 22304
+ 22301 1053
+ 2489 20
* 1049 22307
+ 22308 11
= 22306 22309
all 22310
all 22311
spec 1061 2489 3284
spec 22312 1091 22313
spec 22305 57 22314
spec 22300 57 22315
subst 22284 22286 1589 22297 22316
+ 2539 0
= 2547 22318
refl 2547
law 22320
subst 22319 1958 1958 10674 22321
= 2547 16798
refl 2539
law 22324
subst 22323 2539 2539 22325 22321
subst 22284 2547 2547 22322 22326
subst 22284 2547 1589 22317 22327
mp 2548 22283 22328
intro 22329
= 2545 0
* 1049 2543
+ 22332 3487
= 22333 0
= 22333 6960
= 22332 1063
refl 22332
law 22337
subst 22336 2543 2175 3284 22338
refl 22333
law 22340
subst 22335 22332 2178 22339 22341
subst 22334 6954 2179 6959 22342
subst 22334 2179 2179 6953 22343
+ 2489 7518
+ 22332 222
= 22345 22346
+ 2483 8
+ 22348 7518
+ 22332 11
= 22349 22350
all 22351
+ 22348 1053
+ 2479 20
* 1049 22354
+ 22355 11
= 22353 22356
all 22357
all 22358
spec 1061 2479 3284
spec 22359 1085 22360
spec 22352 57 22361
spec 22347 1 22362
subst 22331 22333 2179 22344 22363
+ 2489 0
= 2545 22365
refl 2545
law 22367
subst 22366 1091 1091 8979 22368
= 2545 12143
subst 22370 2489 2489 21868 22368
subst 22331 2545 2545 22369 22371
subst 22331 2545 2179 22364 22372
mp 2546 22330 22373
intro 22374
= 2543 0
+ 20249 3487
= 22377 0
= 22377 6960
refl 22377
law 22380
subst 22379 20249 1575 20256 22381
subst 22378 7296 2175 7300 22382
subst 22378 2175 2175 7011 22383
+ 2479 9498
+ 20249 222
= 22385 22386
spec 20269 57 20278
spec 22387 1 22388
subst 22376 22377 2175 22384 22389
+ 2479 0
= 2543 22391
refl 2543
law 22393
subst 22392 1085 1085 4550 22394
= 2543 4557
subst 22396 2479 2479 21853 22394
subst 22376 2543 2543 22395 22397
subst 22376 2543 2175 22390 22398
mp 2544 22375 22399
intro 22400
= 2541 0
* 1049 2528
+ 22403 22189
= 22404 0
+ 2536 1967
= 22406 0
= 2538 14888
refl 2538
law 22409
subst 22408 1967 1967 16350 22410
= 22406 21341
refl 22406
law 22413
subst 22412 2536 2537 15075 22414
subst 22407 2538 2538 22411 22415
subst 22407 2538 2539 3284 22416
+ 2536 22189
= 22418 15080
refl 22418
law 22420
subst 22419 22189 1967 22213 22421
= 22404 22217
= 22403 1063
refl 22403
law 22425
subst 22424 2528 2147 3284 22426
refl 22404
law 22428
subst 22423 22403 2536 22427 22429
subst 22405 22418 22406 22422 22430
subst 22405 22406 2539 22417 22431
* 1967 7503
+ 22403 21323
= 22433 22434
spec 22235 1106 22236
spec 22435 57 22436
subst 22402 22404 2539 22432 22437
= 2541 21323
refl 2541
law 22440
subst 22439 1146 1146 7500 22441
subst 22402 2541 2539 22438 22442
mp 2542 22401 22443
intro 22444
= 2538 0
* 1049 2534
+ 22447 6652
= 22448 0
= 0 2539
subst 22450 2539 2539 22325 22325
+ 2494 6652
+ 2494 0
= 22452 22453
refl 22452
law 22455
subst 22454 6652 57 6653 22456
= 22448 6827
= 22447 1063
refl 22447
law 22460
subst 22459 2534 2489 3284 22461
refl 22448
law 22463
subst 22458 22447 2494 22462 22464
subst 22449 22452 2539 22457 22465
subst 22449 2539 2539 22451 22466
+ 2537 13454
+ 22447 5
= 22468 22469
+ 14871 13454
+ 22447 11
= 22471 22472
all 22473
spec 14882 1958 14883
spec 22474 1 22475
spec 22470 57 22476
subst 22446 22448 2539 22467 22477
= 2538 21341
subst 22479 2537 2537 14896 22410
subst 22446 2538 2538 22411 22480
subst 22446 2538 2539 22478 22481
mp 2540 22445 22482
intro 22483
= 2534 0
* 1049 2532
+ 22486 6652
= 22487 0
= 0 2489
subst 22489 2489 2489 21868 21868
+ 2483 6652
+ 2483 0
= 22491 22492
refl 22491
law 22494
subst 22493 6652 57 6653 22495
= 22487 6827
= 22486 1063
refl 22486
law 22499
subst 22498 2532 2479 3284 22500
refl 22487
law 22502
subst 22497 22486 2483 22501 22503
subst 22488 22491 2489 22496 22504
subst 22488 2489 2489 22490 22505
+ 2147 8069
+ 22486 5
= 22507 22508
+ 14919 8069
+ 22486 11
= 22510 22511
all 22512
spec 14930 1091 14931
spec 22513 1 22514
spec 22509 57 22515
subst 22485 22487 2489 22506 22516
= 2534 14936
refl 2534
law 22519
subst 22518 1958 1958 10674 22520
= 2534 16798
subst 22522 2147 2147 14943 22520
subst 22485 2534 2534 22521 22523
subst 22485 2534 2489 22517 22524
mp 2535 22484 22525
intro 22526
= 2532 0
* 1049 2530
+ 22529 3487
= 22530 0
= 0 2479
subst 22532 2479 2479 21853 21853
+ 2143 3487
= 22534 20448
refl 22534
law 22536
subst 22535 3487 57 3491 22537
= 22530 6960
= 22529 1063
refl 22529
law 22541
subst 22540 2530 1565 3284 22542
refl 22530
law 22544
subst 22539 22529 2143 22543 22545
subst 22531 22534 2479 22538 22546
subst 22531 2479 2479 22533 22547
+ 1943 7518
+ 22529 222
= 22549 22550
+ 14966 7518
+ 22529 11
= 22552 22553
all 22554
spec 14977 1085 14978
spec 22555 57 22556
spec 22551 1 22557
subst 22528 22530 2479 22548 22558
= 2532 14983
refl 2532
law 22561
subst 22560 1091 1091 8979 22562
= 2532 12143
subst 22564 1943 1943 11323 22562
subst 22528 2532 2532 22563 22565
subst 22528 2532 2479 22559 22566
mp 2533 22527 22567
intro 22568
= 2530 0
* 1049 2314
+ 22571 7178
= 22572 0
+ 1564 7178
= 22574 7371
refl 22574
law 22576
subst 22575 7178 1 7184 22577
= 22572 7188
= 22571 1063
refl 22571
law 22581
subst 22580 2314 1559 3284 22582
refl 22572
law 22584
subst 22579 22571 1564 22583 22585
subst 22573 22574 1565 22578 22586
subst 22573 1565 1565 20505 22587
+ 1744 9498
+ 22571 5
= 22589 22590
+ 13577 9498
+ 22571 11
= 22592 22593
all 22594
spec 13588 1071 13589
spec 22595 1 22596
spec 22591 1 22597
subst 22570 22572 1565 22588 22598
= 2530 8887
refl 2530
law 22601
subst 22600 1085 1085 4550 22602
= 2530 4557
subst 22604 1744 1744 11308 22602
subst 22570 2530 2530 22603 22605
subst 22570 2530 1565 22599 22606
mp 2531 22569 22607
intro 22608
= 2528 0
* 1049 2526
* 1967 1
+ 22611 22612
= 22613 0
+ 2146 22612
= 22615 15129
spec 52 1967 3284
refl 22615
law 22618
subst 22616 22612 1 22617 22619
+ 0 22612
= 22613 22621
= 22611 1063
refl 22611
law 22624
subst 22623 2526 1943 3284 22625
refl 22613
law 22627
subst 22622 22611 2146 22626 22628
subst 22614 22615 2147 22620 22629
subst 22614 2147 2147 15127 22630
* 1967 8084
+ 22611 21323
= 22632 22633
spec 22235 1102 22236
spec 22634 1 22635
subst 22610 22613 2147 22631 22636
= 2528 21323
refl 2528
law 22639
subst 22638 1106 1106 8382 22640
subst 22610 2528 2147 22637 22641
mp 2529 22609 22642
intro 22643
= 2526 0
* 1049 22189
+ 22646 22189
= 22647 0
+ 1972 1967
= 22649 0
= 2524 16314
refl 2524
law 22652
subst 22651 1967 1967 16350 22653
= 22649 21341
= 0 1973
spec 3 1972 3284
refl 1973
law 22658
subst 22656 1973 1972 22657 22659
refl 22649
law 22661
subst 22655 1972 1973 22660 22662
subst 22650 2524 2524 22654 22663
subst 22650 2524 1943 3284 22664
+ 1972 22189
+ 1972 0
= 22666 22667
refl 22666
law 22669
subst 22668 22189 1967 22213 22670
= 22647 22217
= 22646 1063
refl 22646
law 22674
subst 22673 22189 1967 22213 22675
refl 22647
law 22677
subst 22672 22646 1972 22676 22678
subst 22648 22666 22649 22671 22679
subst 22648 22649 1943 22665 22680
* 1967 6799
+ 22646 21323
= 22682 22683
spec 22235 57 22236
spec 22684 57 22685
subst 22645 22647 1943 22681 22686
= 2526 21323
refl 2526
law 22689
subst 22688 1102 1102 3797 22690
subst 22645 2526 1943 22687 22691
mp 2527 22644 22692
intro 22693
= 2524 0
* 1049 2522
+ 22696 6652
= 22697 0
= 22697 6827
= 22696 1063
refl 22696
law 22701
subst 22700 2522 1744 3284 22702
refl 22697
law 22704
subst 22699 22696 1939 22703 22705
subst 22698 15934 1943 15938 22706
subst 22698 1943 1943 15163 22707
+ 1973 13454
+ 22696 5
= 22709 22710
+ 1972 8
+ 22712 13454
+ 22696 11
= 22713 22714
all 22715
+ 22712 1053
+ 1967 20
* 1049 22718
+ 22719 11
= 22717 22720
all 22721
all 22722
spec 1061 1967 3284
spec 22723 1958 22724
spec 22716 1 22725
spec 22711 57 22726
subst 22695 22697 1943 22708 22727
= 2524 21341
subst 22729 1973 1973 22659 22653
subst 22695 2524 2524 22654 22730
subst 22695 2524 1943 22728 22731
mp 2525 22694 22732
intro 22733
= 2522 0
* 1049 2520
+ 22736 1069
= 22737 0
+ 1909 1049
= 22739 0
* 1049 2126
+ 22741 1
= 22742 0
= 1744 10485
subst 22744 1 1 3709 11308
= 22742 2
= 22741 1063
refl 22741
law 22748
subst 22747 2126 1736 3284 22749
refl 22742
law 22751
subst 22746 22741 1743 22750 22752
subst 22743 1744 1744 22745 22753
subst 22743 1744 1744 15984 22754
spec 1067 1904 3284
subst 22740 22742 1744 22755 22756
+ 1909 1069
= 22758 12463
refl 22758
law 22760
subst 22759 1069 1049 6898 22761
= 22737 6902
= 22736 1063
refl 22736
law 22765
subst 22764 2520 1904 3284 22766
refl 22737
law 22768
subst 22763 22736 1909 22767 22769
subst 22738 22758 22739 22762 22770
subst 22738 22739 1744 22757 22771
+ 1967 8069
+ 22736 222
= 22773 22774
+ 10594 8069
+ 22736 11
= 22776 22777
all 22778
spec 10605 1091 10606
spec 22779 57 22780
spec 22775 57 22781
subst 22735 22737 1744 22772 22782
+ 1967 0
= 2522 22784
refl 2522
law 22786
subst 22785 1958 1958 10674 22787
= 2522 16798
subst 22789 1967 1967 16350 22787
subst 22735 2522 2522 22788 22790
subst 22735 2522 1744 22783 22791
mp 2523 22734 22792
intro 22793
= 2520 0
+ 12581 3487
= 22796 0
= 0 1904
subst 22798 1904 1904 11488 11488
+ 1732 3487
= 22800 12589
refl 22800
law 22802
subst 22801 3487 57 3491 22803
= 22796 6960
refl 22796
law 22806
subst 22805 12581 1732 12598 22807
subst 22797 22800 1904 22804 22808
subst 22797 1904 1904 22799 22809
+ 1958 7518
+ 12581 222
= 22811 22812
spec 12610 57 12611
spec 22813 1 22814
subst 22795 22796 1904 22810 22815
= 2520 10666
refl 2520
law 22818
subst 22817 1091 1091 8979 22819
= 2520 12143
subst 22821 1958 1958 10674 22819
subst 22795 2520 2520 22820 22822
subst 22795 2520 1904 22816 22823
mp 2521 22794 22824
intro 22825
+ 7061 1962
= 22827 0
+ 1 1958
* 1049 22829
+ 22830 3487
= 22831 0
subst 21729 1967 1967 16350 16350
+ 1961 3487
= 22834 13454
refl 22834
law 22836
subst 22835 3487 57 3491 22837
= 22831 6960
= 22830 1063
spec 6 1958 3284
refl 22830
law 22842
subst 22840 22829 1958 22841 22843
refl 22831
law 22845
subst 22839 22830 1961 22844 22846
subst 22832 22834 1967 22838 22847
subst 22832 1967 1967 22833 22848
+ 7061 13454
+ 22830 222
= 22850 22851
+ 7088 13454
+ 22830 11
= 22853 22854
all 22855
spec 7099 1958 7100
spec 22856 57 22857
spec 22852 1 22858
subst 22828 22831 1967 22849 22859
= 22827 7105
refl 22827
law 22862
subst 22861 1962 1962 10619 22863
subst 22094 57 7061 7126 22091
subst 22077 22827 22827 22864 22865
subst 22077 22827 1967 22860 22866
mp 2519 22826 22867
intro 22868
= 2516 0
* 1049 2514
+ 22871 6652
= 22872 0
= 22872 6827
= 22871 1063
refl 22871
law 22876
subst 22875 2514 1589 3284 22877
refl 22872
law 22879
subst 22874 22871 1592 22878 22880
subst 22873 6821 1596 6826 22881
subst 22873 1596 1596 6820 22882
+ 2500 0
+ 1653 22884
+ 22871 5
= 22885 22886
+ 21132 22884
+ 22871 11
= 22888 22889
all 22890
spec 21143 2495 21144
spec 22891 1 22892
spec 22887 57 22893
subst 22870 22872 1596 22883 22894
subst 21816 2504 2504 21898 21903
= 2516 21905
subst 22897 1653 1653 21152 21903
subst 22870 2516 2516 22896 22898
subst 22870 2516 1596 22895 22899
mp 2517 22869 22900
intro 22901
= 2514 0
* 1049 2512
+ 22904 7178
= 22905 0
= 22905 7188
= 22904 1063
refl 22904
law 22909
subst 22908 2512 1585 3284 22910
refl 22905
law 22912
subst 22907 22904 1588 22911 22913
subst 22906 7181 1589 7187 22914
subst 22906 1589 1589 6876 22915
+ 1645 22453
+ 22904 5
= 22917 22918
+ 7389 22453
+ 22904 11
= 22920 22921
all 22922
spec 7400 2489 7401
spec 22923 1 22924
spec 22919 1 22925
subst 22903 22905 1589 22916 22926
= 2514 5086
refl 2514
law 22929
subst 22928 2495 2495 21883 22930
+ 0 2495
= 2514 22932
subst 22933 1645 1645 8052 22930
subst 22903 2514 2514 22931 22934
subst 22903 2514 1589 22927 22935
mp 2515 22902 22936
intro 22937
= 2512 0
* 1049 2510
+ 22940 1069
= 22941 0
= 22941 6902
= 22940 1063
refl 22940
law 22945
subst 22944 2510 2175 3284 22946
refl 22941
law 22948
subst 22943 22940 2178 22947 22949
subst 22942 7255 7233 7259 22950
subst 22942 7233 1585 7254 22951
+ 1330 22492
+ 22940 222
= 22953 22954
+ 7465 22492
+ 22940 11
= 22956 22957
all 22958
spec 7476 2479 7477
spec 22959 57 22960
spec 22955 57 22961
subst 22939 22941 1585 22952 22962
= 2512 7482
refl 2512
law 22965
subst 22964 2489 2489 21868 22966
+ 0 2489
= 2512 22968
subst 22969 1330 1330 5114 22966
subst 22939 2512 2512 22967 22970
subst 22939 2512 1585 22963 22971
mp 2513 22938 22972
intro 22973
= 2510 0
+ 20759 6652
= 22976 0
= 22976 6827
refl 22976
law 22979
subst 22978 20759 1575 20766 22980
subst 22977 7012 2175 7017 22981
subst 22977 2175 2175 7011 22982
+ 1085 20448
+ 20759 5
= 22984 22985
spec 20778 1 20779
spec 22986 57 22987
subst 22975 22976 2175 22983 22988
= 2510 4518
refl 2510
law 22991
subst 22990 2479 2479 21853 22992
+ 0 2479
= 2510 22994
subst 22995 1085 1085 4550 22992
subst 22975 2510 2510 22993 22996
subst 22975 2510 2175 22989 22997
mp 2511 22974 22998
intro 22999
= 2508 0
* 1049 2506
+ 23002 7178
= 23003 0
= 23003 7188
= 23002 1063
refl 23002
law 23007
subst 23006 2506 1562 3284 23008
refl 23003
law 23010
subst 23005 23002 1567 23009 23011
subst 23004 12104 1568 12108 23012
subst 23004 1568 1568 7354 23013
+ 1071 7371
+ 23002 5
= 23015 23016
+ 10083 7371
+ 23002 11
= 23018 23019
all 23020
spec 10094 1559 10095
spec 23021 1 23022
spec 23017 1 23023
subst 23001 23003 1568 23014 23024
= 2508 3777
refl 2508
law 23027
subst 23026 1565 1565 19691 23028
+ 0 1565
= 2508 23030
subst 23031 1071 1071 4535 23028
subst 23001 2508 2508 23029 23032
subst 23001 2508 1568 23025 23033
mp 2509 23000 23034
intro 23035
= 2506 0
+ 7061 1559
= 23038 0
+ 1 1553
* 1049 23040
+ 23041 3487
= 23042 0
= 23042 6960
= 23041 1063
spec 6 1553 3284
refl 23041
law 23047
subst 23045 23040 1553 23046 23048
refl 23042
law 23050
subst 23044 23041 1558 23049 23051
subst 23043 12156 1562 12160 23052
subst 23043 1562 1562 12155 23053
+ 7061 7430
+ 23041 222
= 23055 23056
+ 7088 7430
+ 23041 11
= 23058 23059
all 23060
spec 7099 1553 7100
spec 23061 57 23062
spec 23057 1 23063
subst 23039 23042 1562 23054 23064
= 23038 7105
refl 23038
law 23067
subst 23066 1559 1559 7428 23068
+ 0 1559
= 2506 23070
refl 2506
law 23072
subst 23071 57 7061 7126 23073
subst 23037 23038 23038 23069 23074
subst 23037 23038 1562 23065 23075
mp 2507 23036 23076
intro 23077
= 2503 0
+ 2501 7061
= 23080 0
* 1049 21827
+ 23082 6652
= 23083 0
= 0 2504
subst 23085 2504 2504 21898 21898
+ 2500 6652
= 23087 22884
refl 23087
law 23089
subst 23088 6652 57 6653 23090
= 23083 6827
= 23082 1063
refl 23082
law 23094
subst 23093 21827 2495 21828 23095
refl 23083
law 23097
subst 23092 23082 2500 23096 23098
subst 23084 23087 2504 23091 23099
subst 23084 2504 2504 23086 23100
+ 2501 7573
+ 23082 5
= 23102 23103
+ 2500 8
+ 23105 7573
+ 23082 11
= 23106 23107
all 23108
+ 23105 1053
+ 2495 20
* 1049 23111
+ 23112 11
= 23110 23113
all 23114
all 23115
spec 1061 2495 3284
spec 23116 1 23117
spec 23109 1 23118
spec 23104 57 23119
subst 23081 23083 2504 23101 23120
subst 21819 57 7061 7126 21821
= 2503 1046
refl 2501
law 23124
subst 23123 2501 2501 23125 21821
subst 23079 2503 23080 23122 23126
subst 23079 23080 2504 23121 23127
mp 2505 23078 23128
intro 23129
= 2499 0
* 1049 2497
+ 23132 7605
= 23133 0
= 2501 0
+ 2501 1
spec 3 2501 3284
= 23136 21818
refl 23136
law 23139
subst 23138 1 1 3709 23140
= 2501 2
= 0 2501
spec 3 2500 3284
subst 23143 2501 2500 23144 23125
subst 23142 2500 2501 23145 23125
subst 23135 23136 23136 23141 23146
subst 23135 23136 2501 23137 23147
+ 2500 7605
= 23149 22884
refl 23149
law 23151
subst 23150 7605 1 7624 23152
= 23133 7628
= 23132 1063
refl 23132
law 23156
subst 23155 2497 2495 3284 23157
refl 23133
law 23159
subst 23154 23132 2500 23158 23160
subst 23134 23149 2501 23153 23161
subst 23134 2501 2501 23148 23162
* 1071 22453
+ 23132 3701
= 23164 23165
spec 7647 2489 7648
spec 23166 1 23167
subst 23131 23133 2501 23163 23168
subst 21825 2495 2495 21883 21888
subst 23131 2499 2501 23169 23170
mp 2502 23130 23171
intro 23172
= 2497 0
* 1049 2486
+ 23175 3784
= 23176 0
+ 2491 1071
= 23178 0
+ 2492 0
= 2493 23180
refl 2493
law 23182
subst 23181 1071 1071 4535 23183
= 23178 10175
= 0 2492
spec 3 2491 3284
refl 2492
law 23188
subst 23186 2492 2491 23187 23189
refl 23178
law 23191
subst 23185 2491 2492 23190 23192
subst 23179 2493 2493 23184 23193
subst 23179 2493 2495 3284 23194
+ 2491 3784
+ 2491 0
= 23196 23197
refl 23196
law 23199
subst 23198 3784 1071 3785 23200
= 23176 10193
= 23175 1063
refl 23175
law 23204
subst 23203 2486 2484 3284 23205
refl 23176
law 23207
subst 23202 23175 2491 23206 23208
subst 23177 23196 23178 23201 23209
subst 23177 23178 2495 23195 23210
* 1071 22492
+ 23175 3701
= 23212 23213
spec 7647 2479 7648
spec 23214 57 23215
subst 23174 23176 2495 23211 23216
subst 21836 2489 2489 21868 21873
subst 23174 2497 2495 23217 23218
mp 2498 23173 23219
intro 23220
= 2493 0
* 1049 2488
+ 23223 7178
= 23224 0
= 0 2495
subst 23226 2495 2495 21883 21883
+ 2494 7178
= 23228 22453
refl 23228
law 23230
subst 23229 7178 1 7184 23231
= 23224 7188
= 23223 1063
refl 23223
law 23235
subst 23234 2488 2489 3284 23236
refl 23224
law 23238
subst 23233 23223 2494 23237 23239
subst 23225 23228 2495 23232 23240
subst 23225 2495 2495 23227 23241
+ 2492 6799
+ 23223 5
= 23243 23244
+ 2491 8
+ 23246 6799
+ 23223 11
= 23247 23248
all 23249
+ 23246 1053
+ 2484 20
* 1049 23252
+ 23253 11
= 23251 23254
all 23255
all 23256
spec 1061 2484 3284
spec 23257 57 23258
spec 23250 1 23259
spec 23245 1 23260
subst 23222 23224 2495 23242 23261
= 2493 10175
subst 23263 2492 2492 23189 23183
subst 23222 2493 2493 23184 23264
subst 23222 2493 2495 23262 23265
mp 2496 23221 23266
intro 23267
= 2488 0
+ 2484 7061
= 23270 0
+ 2479 1
* 1049 23272
+ 23273 6652
= 23274 0
= 23274 6827
= 23273 1063
spec 3 2479 3284
refl 23273
law 23279
subst 23277 23272 2479 23278 23280
refl 23274
law 23282
subst 23276 23273 2483 23281 23283
subst 23275 22491 2489 22496 23284
subst 23275 2489 2489 22490 23285
+ 2484 7573
+ 23273 5
= 23287 23288
+ 22348 7573
+ 23273 11
= 23290 23291
all 23292
spec 22359 1 22360
spec 23293 1 23294
spec 23289 57 23295
subst 23271 23274 2489 23286 23296
subst 21839 57 7061 7126 21841
= 2488 1046
refl 2484
law 23300
subst 23299 2484 2484 23301 21841
subst 23269 2488 23270 23298 23302
subst 23269 23270 2489 23297 23303
mp 2490 23268 23304
intro 23305
= 2486 0
+ 21039 3784
= 23308 0
+ 2149 1071
= 23310 0
= 2482 19639
refl 2482
law 23313
subst 23312 1071 1071 4535 23314
= 23310 10175
refl 23310
law 23317
subst 23316 2149 2481 21044 23318
subst 23311 2482 2482 23315 23319
subst 23311 2482 2484 3284 23320
+ 2149 3784
= 23322 20400
refl 23322
law 23324
subst 23323 3784 1071 3785 23325
= 23308 10193
refl 23308
law 23328
subst 23327 21039 2149 21057 23329
subst 23309 23322 23310 23326 23330
subst 23309 23310 2484 23321 23331
spec 21065 57 21066
subst 23307 23308 2484 23332 23333
subst 21845 2479 2479 21853 21858
subst 23307 2486 2484 23334 23335
mp 2487 23306 23336
intro 23337
= 2482 0
* 1049 2478
+ 23340 7178
= 23341 0
= 0 2484
subst 23343 2484 2484 23301 23301
+ 2483 7178
= 23345 22492
refl 23345
law 23347
subst 23346 7178 1 7184 23348
= 23341 7188
= 23340 1063
refl 23340
law 23352
subst 23351 2478 2479 3284 23353
refl 23341
law 23355
subst 23350 23340 2483 23354 23356
subst 23342 23345 2484 23349 23357
subst 23342 2484 2484 23344 23358
+ 2481 6799
+ 23340 5
= 23360 23361
+ 20218 6799
+ 23340 11
= 23363 23364
all 23365
spec 20229 57 20230
spec 23366 1 23367
spec 23362 1 23368
subst 23339 23341 2484 23359 23369
= 2482 10175
subst 23371 2481 2481 19721 23314
subst 23339 2482 2482 23315 23372
subst 23339 2482 2484 23370 23373
mp 2485 23338 23374
intro 23375
= 2478 0
+ 2144 7061
= 23378 0
* 1049 19659
+ 23380 6652
= 23381 0
+ 2143 6652
= 23383 20448
refl 23383
law 23385
subst 23384 6652 57 6653 23386
= 23381 6827
= 23380 1063
refl 23380
law 23390
subst 23389 19659 1565 19660 23391
refl 23381
law 23393
subst 23388 23380 2143 23392 23394
subst 23382 23383 2479 23387 23395
subst 23382 2479 2479 22533 23396
+ 2144 7573
+ 23380 5
= 23398 23399
+ 20265 7573
+ 23380 11
= 23401 23402
all 23403
spec 20276 1 20277
spec 23404 1 23405
spec 23400 57 23406
subst 23379 23381 2479 23397 23407
subst 21847 57 7061 7126 21849
= 2478 1046
subst 23410 2144 2144 19706 21849
subst 23377 2478 23378 23409 23411
subst 23377 23378 2479 23408 23412
mp 2480 23376 23413
intro 23414
= 2476 0
* 1049 2251
+ 23417 7605
= 23418 0
spec 3 2143 3284
subst 20445 2144 2143 23420 19706
subst 19655 2143 2144 23421 19706
subst 19647 19648 19648 19654 23422
subst 19647 19648 2144 19649 23423
+ 2143 7605
= 23425 20448
refl 23425
law 23427
subst 23426 7605 1 7624 23428
= 23418 7628
= 23417 1063
refl 23417
law 23432
subst 23431 2251 1565 3284 23433
refl 23418
law 23435
subst 23430 23417 2143 23434 23436
subst 23419 23425 2144 23429 23437
subst 23419 2144 2144 23424 23438
* 1071 7371
+ 23417 3701
= 23440 23441
spec 7647 1559 7648
spec 23442 1 23443
subst 23416 23418 2144 23439 23444
subst 19657 1565 1565 19691 19696
subst 23416 2476 2144 23445 23446
mp 2477 23415 23447
intro 23448
= 2474 0
+ 1967 7061
= 23451 0
+ 1958 1
* 1049 23453
+ 23454 1069
= 23455 0
+ 1961 1049
= 23457 0
* 1049 2081
+ 23459 1
= 23460 0
= 0 1653
subst 23462 1653 1653 21152 21152
= 1653 7993
subst 23464 1 1 3709 21152
= 23460 2
= 23459 1063
refl 23459
law 23468
subst 23467 2081 1645 3284 23469
refl 23460
law 23471
subst 23466 23459 1652 23470 23472
subst 23461 1653 1653 23465 23473
subst 23461 1653 1653 23463 23474
spec 1067 1958 3284
subst 23458 23460 1653 23475 23476
+ 1961 1069
= 23478 13454
refl 23478
law 23480
subst 23479 1069 1049 6898 23481
= 23455 6902
= 23454 1063
spec 3 1958 3284
refl 23454
law 23486
subst 23484 23453 1958 23485 23487
refl 23455
law 23489
subst 23483 23454 1961 23488 23490
subst 23456 23478 23457 23482 23491
subst 23456 23457 1653 23477 23492
+ 1967 7573
+ 23454 222
= 23494 23495
+ 10594 7573
+ 23454 11
= 23497 23498
all 23499
spec 10605 1 10606
spec 23500 57 23501
spec 23496 57 23502
subst 23452 23455 1653 23493 23503
= 2474 22784
refl 2474
law 23506
subst 23505 57 7061 7126 23507
= 2474 1046
subst 23509 1967 1967 16350 23507
subst 23450 2474 23451 23508 23510
subst 23450 23451 1653 23504 23511
mp 2475 23449 23512
intro 23513
= 2472 0
* 1049 2470
+ 23516 6652
= 23517 0
+ 1961 6652
= 23519 13454
refl 23519
law 23521
subst 23520 6652 57 6653 23522
= 23517 6827
= 23516 1063
refl 23516
law 23526
subst 23525 2470 1958 3284 23527
refl 23517
law 23529
subst 23524 23516 1961 23528 23530
subst 23518 23519 1967 23523 23531
subst 23518 1967 1967 22833 23532
+ 1559 8084
+ 23516 5
= 23534 23535
+ 1558 8
+ 23537 8084
+ 23516 11
= 23538 23539
all 23540
+ 23537 1053
+ 1553 20
* 1049 23543
+ 23544 11
= 23542 23545
all 23546
all 23547
spec 1061 1553 3284
spec 23548 1102 23549
spec 23541 1 23550
spec 23536 57 23551
subst 23515 23517 1967 23533 23552
subst 21731 1149 1149 3812 21733
= 2472 8110
subst 23555 1559 1559 7428 21733
subst 23515 2472 2472 23554 23556
subst 23515 2472 1967 23553 23557
mp 2473 23514 23558
intro 23559
= 2470 0
* 1049 1151
+ 23562 6652
= 23563 0
= 0 1958
subst 23565 1958 1958 10674 10674
+ 1154 6652
= 23567 8069
refl 23567
law 23569
subst 23568 6652 57 6653 23570
= 23563 6827
= 23562 1063
refl 23562
law 23574
subst 23573 1151 1091 3284 23575
refl 23563
law 23577
subst 23572 23562 1154 23576 23578
subst 23564 23567 1958 23571 23579
subst 23564 1958 1958 23566 23580
+ 1553 6799
+ 23562 5
= 23582 23583
+ 1552 8
+ 23585 6799
+ 23562 11
= 23586 23587
all 23588
+ 23585 1053
+ 1149 20
* 1049 23591
+ 23592 11
= 23590 23593
all 23594
all 23595
spec 1061 1149 3284
spec 23596 57 23597
spec 23589 1 23598
spec 23584 57 23599
subst 23561 23563 1958 23581 23600
= 2470 3759
refl 2470
law 23603
subst 23602 1102 1102 3797 23604
= 2470 15053
subst 23606 1553 1553 3827 23604
subst 23561 2470 2470 23605 23607
subst 23561 2470 1958 23601 23608
mp 2471 23560 23609
intro 23610
* 21678 118
s 23612
= 10 23613
imp 23614 95
all 23615
imp 23616 95
* 0 23613
+ 23618 8
= 133 23619
imp 23620 95
all 23621
imp 23622 95
imp 23623 95
imp 23617 23624
imp 23625 95
imp 23626 95
all 23627
* 1741 118
spec 5337 23629 5350
+ 14179 0
= 23631 20
imp 23632 95
all 23633
imp 23634 95
s 19971
s 23636
* 23637 133
s 23638
= 10 23639
imp 23640 95
all 23641
imp 23642 95
* 0 23639
+ 23644 8
= 261 23645
imp 23646 95
all 23647
imp 23648 95
imp 23649 95
imp 23643 23650
imp 23651 95
imp 23652 95
all 23653
spec 5391 2342 5404
= 16435 118
imp 23656 95
all 23657
imp 23658 95
* 1653 598
+ 23660 21266
+ 23661 0
= 23662 118
imp 23663 95
all 23664
imp 23665 95
= 16435 23661
imp 23667 95
all 23668
imp 23669 95
* 1653 605
+ 23671 21460
= 16450 23672
imp 23673 95
all 23674
imp 23675 95
+ 23672 0
= 23677 8
imp 23678 95
all 23679
imp 23680 95
imp 23681 16454
imp 23676 23682
* 1653 261
+ 23684 21677
spec 16885 23685 16886
spec 23683 20 23686
= 14179 23685
= 13681 0
imp 23689 16454
spec 116 14179 3284
spec 23690 23685 23691
* 2070 261
* 2070 0
* 1653 0
+ 23695 22135
= 23694 23696
+ 1653 8
* 23698 0
+ 23695 65
= 23699 23700
all 23701
spec 86 1653 3284
spec 23702 1741 23703
spec 23697 261 23704
= 13681 5465
= 0 2070
= 2070 0
= 2070 19531
refl 2070
law 23710
subst 23709 1741 1741 8413 23711
= 2070 18436
= 1653 0
+ 1653 1
spec 3 1653 3284
= 23715 19531
refl 23715
law 23718
subst 23717 1 1 3709 23719
= 1653 2
= 1652 0
= 2062 3701
= 1645 0
+ 1645 1
spec 3 1645 3284
= 23725 5086
refl 23725
law 23728
subst 23727 1 1 3709 23729
= 1645 2
subst 23731 1644 1645 5127 8052
subst 23724 23725 23725 23730 23732
subst 23724 23725 1645 23726 23733
refl 2062
law 23735
subst 23723 1645 1645 23734 23736
* 0 1645
= 1652 23738
refl 1652
law 23740
subst 23739 1049 1071 3284 23741
subst 23722 2062 2062 23737 23742
subst 23722 2062 1653 3284 23743
subst 23721 1652 1653 23744 21152
subst 23714 23715 23715 23720 23745
subst 23714 23715 1653 23716 23746
subst 23713 1653 1653 23747 23711
subst 23708 2070 2070 23712 23748
subst 23708 2070 2012 3284 23749
subst 23707 2070 2012 23750 23711
subst 14307 2012 2070 23751 14317
refl 14179
law 23753
subst 23706 2012 2070 23752 23754
subst 23689 23693 23685 23705 23755
mp 23688 23692 23756
mp 23670 23687 23757
+ 20 21266
+ 23759 0
= 23760 118
imp 23761 95
all 23762
imp 23763 95
= 23662 23759
imp 23765 95
all 23766
imp 23767 95
+ 118 21460
= 23677 23769
imp 23770 95
all 23771
imp 23772 95
+ 23769 0
= 23774 8
imp 23775 95
all 23776
imp 23777 95
imp 23778 23681
imp 23773 23779
* 1653 776
+ 23781 21481
+ 23782 0
= 23783 20
imp 23784 95
all 23785
imp 23786 95
= 23783 8
imp 23788 95
all 23789
imp 23790 95
imp 114 23791
imp 23787 23792
all 23793
+ 8 21677
spec 131 23685 3284
spec 23794 23795 23796
spec 23780 20 23797
+ 21266 0
= 23799 21266
imp 23800 95
all 23801
imp 23802 95
+ 23660 0
= 23804 20
imp 23805 95
all 23806
imp 23807 95
+ 23671 0
= 23809 118
imp 23810 95
all 23811
imp 23812 95
+ 21460 0
= 23814 8
imp 23815 95
all 23816
imp 23817 95
= 23677 141
imp 23819 95
all 23820
imp 23821 95
imp 23818 23822
imp 23813 23823
+ 23781 0
= 23825 133
imp 23826 95
all 23827
imp 23828 95
+ 23781 20
+ 23830 0
= 23831 5644
imp 23832 95
all 23833
imp 23834 95
imp 114 23835
imp 23829 23836
all 23837
* 1653 809
+ 23839 0
= 23840 118
imp 23841 95
all 23842
imp 23843 95
+ 23839 20
+ 23845 0
= 23846 141
imp 23847 95
all 23848
imp 23849 95
imp 114 23850
imp 23844 23851
all 23852
all 23853
spec 150 23684 3284
spec 23854 8 23855
spec 23838 21677 23856
spec 23824 21677 23857
= 23804 8
imp 23859 95
all 23860
imp 23861 95
= 23809 20
imp 23863 95
all 23864
imp 23865 95
= 23809 8
imp 23867 95
all 23868
imp 23869 95
imp 114 23870
imp 23866 23871
= 23825 20
imp 23873 95
all 23874
imp 23875 95
= 23825 8
imp 23877 95
all 23878
imp 23879 95
imp 114 23880
imp 23876 23881
all 23882
spec 131 23684 3284
spec 23883 0 23884
spec 23872 8 23885
* 2075 605
s 23887
s 23888
* 23889 261
s 23890
= 10 23891
imp 23892 95
all 23893
imp 23894 95
* 0 23891
+ 23896 8
= 598 23897
imp 23898 95
all 23899
imp 23900 95
imp 23901 95
imp 23895 23902
imp 23903 95
imp 23904 23870
imp 5771 23905
imp 4672 23906
* 2075 776
s 23908
s 23909
* 23910 20
s 23911
= 10 23912
imp 23913 95
all 23914
imp 23915 95
* 0 23912
+ 23917 8
= 605 23918
imp 23919 95
all 23920
imp 23921 95
imp 23922 95
imp 23916 23923
imp 23924 95
imp 23925 23880
imp 5812 23926
imp 4718 23927
all 23928
* 2075 809
s 23930
s 23931
* 23932 20
s 23933
= 10 23934
imp 23935 95
all 23936
imp 23937 95
* 0 23934
+ 23939 8
= 118 23940
imp 23941 95
all 23942
imp 23943 95
imp 23944 95
imp 23938 23945
imp 23946 95
= 23840 8
imp 23948 95
all 23949
imp 23950 95
imp 23947 23951
imp 5863 23952
imp 5838 23953
all 23954
all 23955
spec 2370 261 3284
spec 23956 133 23957
spec 23929 118 23958
spec 23907 0 23959
mp 4407 23960 3284
mp 5735 23961 3284
mp 23652 23962 3284
mp 23862 23886 23963
* 21267 133
s 23965
= 175 23966
imp 23967 95
all 23968
imp 23969 95
* 0 23966
+ 23971 20
= 261 23972
imp 23973 95
all 23974
imp 23975 95
imp 23976 95
imp 23970 23977
imp 23978 95
= 23799 4114
imp 23980 95
all 23981
imp 23982 95
+ 23636 0
= 23984 21266
imp 23985 95
all 23986
imp 23987 95
+ 23888 0
= 23989 21460
imp 23990 95
all 23991
imp 23992 95
= 23814 2193
imp 23994 95
all 23995
imp 23996 95
= 175 23891
imp 23998 95
all 23999
imp 24000 95
+ 23896 20
= 598 24002
imp 24003 95
all 24004
imp 24005 95
imp 24006 95
imp 24001 24007
imp 24008 95
* 21461 261
s 24010
= 10 24011
imp 24012 95
all 24013
imp 24014 95
* 0 24011
+ 24016 8
= 598 24017
imp 24018 95
all 24019
imp 24020 95
imp 24021 95
imp 24015 24022
imp 24023 95
imp 24024 114
imp 24009 24025
imp 23997 24026
imp 23993 24027
+ 23909 0
= 24029 21481
imp 24030 95
all 24031
imp 24032 95
+ 21481 0
= 24034 4024
imp 24035 95
all 24036
imp 24037 95
* 23910 598
s 24039
= 175 24040
imp 24041 95
all 24042
imp 24043 95
* 0 24040
+ 24045 20
= 605 24046
imp 24047 95
all 24048
imp 24049 95
imp 24050 95
imp 24044 24051
imp 24052 95
* 21482 598
s 24054
= 10 24055
imp 24056 95
all 24057
imp 24058 95
* 0 24055
+ 24060 8
= 605 24061
imp 24062 95
all 24063
imp 24064 95
imp 24065 95
imp 24059 24066
imp 24067 95
imp 24068 114
imp 24053 24069
imp 24038 24070
imp 24033 24071
all 24072
= 119 21503
imp 24074 95
all 24075
imp 24076 95
+ 21503 0
= 24078 4090
imp 24079 95
all 24080
imp 24081 95
* 21504 605
s 24083
= 10 24084
imp 24085 95
all 24086
imp 24087 95
* 0 24084
+ 24089 8
= 776 24090
imp 24091 95
all 24092
imp 24093 95
imp 24094 95
imp 24088 24095
imp 24096 95
imp 24097 114
imp 5714 24098
imp 24082 24099
imp 24077 24100
all 24101
all 24102
s 19969
spec 6063 21677 6115
spec 24103 24104 24105
spec 24073 0 24106
spec 24028 8 24107
s 2075
+ 24109 0
= 24110 1741
imp 24111 95
all 24112
imp 24113 95
* 1741 8
= 23989 24115
imp 24116 95
all 24117
imp 24118 95
imp 6134 24119
imp 4672 24120
imp 24114 24121
* 2075 20
s 24123
+ 24124 0
= 24125 24115
imp 24126 95
all 24127
imp 24128 95
imp 114 24129
imp 260 24130
imp 24114 24131
all 24132
= 24110 118
imp 24134 95
all 24135
imp 24136 95
= 24125 154
imp 24138 95
all 24139
imp 24140 95
imp 114 24141
imp 260 24142
imp 24137 24143
all 24144
all 24145
spec 1143 2075 3284
spec 24146 1741 24147
spec 24133 261 24148
spec 24122 261 24149
+ 24109 1088
= 24151 1741
spec 24112 1088 3284
= 24151 0
= 0 1741
subst 24155 1741 1741 8413 8410
= 2374 6303
refl 2374
law 24158
subst 24157 1088 1088 6330 24159
= 24151 9755
= 24109 0
spec 1047 2075 3284
subst 24162 2249 1788 3284 24163
= 24109 199
refl 24109
law 24166
subst 24165 2075 2075 19989 24167
subst 24162 24109 1788 24164 24168
refl 24151
law 24170
subst 24161 24109 1788 24169 24171
subst 24154 2374 2374 24160 24172
subst 24154 2374 1741 3284 24173
subst 24154 1741 1741 24156 24174
mp 24152 24153 24175
intro 24176
mp 24114 24150 24177
mp 4407 24178 3284
mp 6123 24179 6420
mp 23988 24108 24180
= 21557 4114
imp 24182 95
all 24183
imp 24184 95
= 23799 21267
imp 24186 95
all 24187
imp 24188 95
= 23814 21461
imp 24190 95
all 24191
imp 24192 95
= 21562 8
imp 24194 95
all 24195
imp 24196 95
imp 24197 23818
imp 24193 24198
= 24034 20
imp 24200 95
all 24201
imp 24202 95
= 24034 8
imp 24204 95
all 24205
imp 24206 95
imp 114 24207
imp 24203 24208
all 24209
spec 131 21677 3284
spec 24210 21678 24211
spec 24199 4048 24212
spec 108 21677 3284
mp 24189 24213 24214
= 21684 1596
imp 24216 95
all 24217
imp 24218 95
= 21562 3972
imp 24220 95
all 24221
imp 24222 95
imp 6134 24223
imp 4672 24224
imp 24219 24225
= 21699 3972
imp 24227 95
all 24228
imp 24229 95
imp 114 24230
imp 260 24231
imp 24219 24232
all 24233
spec 21720 1596 21721
spec 24234 261 24235
spec 24226 261 24236
+ 21683 2394
= 24238 1596
spec 24217 2394 3284
= 24238 0
= 2402 3748
= 2394 0
+ 2391 0
= 2393 24244
refl 2393
law 24246
subst 24245 57 57 3695 24247
= 2394 1046
= 2390 0
= 2389 3701
= 2385 0
+ 2385 1
spec 3 2385 3284
+ 2385 0
= 24253 24255
refl 24253
law 24257
subst 24256 1 1 3709 24258
= 2385 2
= 2384 0
= 2387 3701
= 2379 0
+ 2261 0
= 2378 24264
refl 2378
law 24266
subst 24265 57 57 3695 24267
= 2379 1046
= 2260 0
= 2376 3701
= 2254 0
+ 2254 1
spec 3 2254 3284
+ 2254 0
= 24273 24275
refl 24273
law 24277
subst 24276 1 1 3709 24278
= 2254 2
= 2158 0
= 2256 3701
= 2155 0
= 2154 19661
refl 2154
law 24285
subst 24284 57 57 3695 24286
= 2155 1046
refl 2155
law 24289
subst 24288 1564 1565 19689 24290
subst 24283 2154 2154 24287 24291
subst 24283 2154 2155 3284 24292
refl 2256
law 24294
subst 24282 2155 2155 24293 24295
* 0 2155
= 2158 24297
refl 2158
law 24299
subst 24298 1049 1071 3284 24300
subst 24281 2256 2256 24296 24301
subst 24281 2256 2254 3284 24302
refl 2254
law 24304
subst 24280 2158 2254 24303 24305
subst 24272 24273 24273 24279 24306
subst 24272 24273 2254 24274 24307
refl 2376
law 24309
subst 24271 2254 2254 24308 24310
* 0 2254
= 2260 24312
refl 2260
law 24314
subst 24313 1049 1071 3284 24315
subst 24270 2376 2376 24311 24316
subst 24270 2376 2261 3284 24317
refl 2379
law 24319
subst 24269 2260 2261 24318 24320
subst 24263 2378 2378 24268 24321
subst 24263 2378 2379 3284 24322
refl 2387
law 24324
subst 24262 2379 2379 24323 24325
* 0 2379
= 2384 24327
refl 2384
law 24329
subst 24328 1049 1071 3284 24330
subst 24261 2387 2387 24326 24331
subst 24261 2387 2385 3284 24332
refl 2385
law 24334
subst 24260 2384 2385 24333 24335
subst 24252 24253 24253 24259 24336
subst 24252 24253 2385 24254 24337
refl 2389
law 24339
subst 24251 2385 2385 24338 24340
* 0 2385
= 2390 24342
refl 2390
law 24344
subst 24343 1049 1071 3284 24345
subst 24250 2389 2389 24341 24346
subst 24250 2389 2391 3284 24347
refl 2394
law 24349
subst 24249 2390 2391 24348 24350
subst 24243 2393 2393 24248 24351
subst 24243 2393 2394 3284 24352
refl 2402
law 24354
subst 24242 2394 2394 24353 24355
+ 0 2394
= 24238 24357
refl 24238
law 24359
subst 24358 21683 1559 21743 24360
subst 24241 2402 2402 24356 24361
subst 24241 2402 1596 3284 24362
subst 24241 1596 1596 3921 24363
mp 24239 24240 24364
intro 24365
mp 24219 24237 24366
mp 4407 24367 3284
mp 6123 24368 6420
mp 24185 24215 24369
mp 23983 24181 24370
mp 23652 24371 3284
mp 23979 24372 3284
mp 210 23964 24373
mp 23808 23858 24374
spec 98 21677 3284
mp 23803 24375 24376
mp 23768 23798 24377
= 23795 20
= 23759 0
imp 24380 23778
spec 116 23795 3284
spec 24381 20 24382
= 222 21266
imp 24384 95
all 24385
imp 24386 95
* 21266 0
= 24388 4114
imp 24389 95
all 24390
imp 24391 95
imp 24392 95
imp 24387 24393
imp 24394 95
= 20 23795
imp 24395 24396
imp 24395 95
imp 24398 40
imp 24399 95
imp 24397 24400
= 751 21270
imp 24402 95
all 24403
imp 24404 95
+ 21275 118
= 261 24406
imp 24407 95
all 24408
imp 24409 95
imp 24410 95
imp 24405 24411
imp 24412 95
= 21562 2193
imp 24414 95
all 24415
imp 24416 95
= 751 24011
imp 24418 95
all 24419
imp 24420 95
+ 24016 118
= 598 24422
imp 24423 95
all 24424
imp 24425 95
imp 24426 95
imp 24421 24427
imp 24428 95
= 222 21460
imp 24430 95
all 24431
imp 24432 95
* 21460 0
= 24434 2193
imp 24435 95
all 24436
imp 24437 95
imp 24438 95
imp 24433 24439
imp 24440 95
= 0 23759
imp 24441 24442
imp 24441 95
imp 24444 6555
imp 24445 95
imp 24443 24446
imp 24447 95
imp 21477 24448
imp 24429 24449
imp 24417 24450
= 21602 4024
imp 24452 95
all 24453
imp 24454 95
= 175 24055
imp 24456 95
all 24457
imp 24458 95
+ 24060 20
= 605 24460
imp 24461 95
all 24462
imp 24463 95
imp 24464 95
imp 24459 24465
imp 24466 95
= 10 21613
imp 24468 95
all 24469
imp 24470 95
+ 21618 8
= 605 24472
imp 24473 95
all 24474
imp 24475 95
imp 24476 95
imp 24471 24477
imp 24478 95
= 222 21481
imp 24480 95
all 24481
imp 24482 95
* 21481 0
= 24484 4024
imp 24485 95
all 24486
imp 24487 95
imp 24488 95
imp 24483 24489
imp 24490 95
+ 8 21460
= 0 24492
imp 24491 24493
imp 24491 95
imp 24495 1017
imp 24496 95
imp 24494 24497
imp 24498 95
imp 24479 24499
imp 24467 24500
imp 24455 24501
all 24502
spec 5734 21677 3284
spec 24503 8 24504
spec 24451 20 24505
mp 24185 24506 24369
mp 23979 24507 3284
mp 24413 24508 3284
mp 24397 3284 3284
intro 24510
intro 24511
mp 24401 24509 24512
intro 24513
dne 24514
= 222 1741
imp 24516 95
all 24517
imp 24518 95
= 222 24115
imp 24520 95
all 24521
imp 24522 95
imp 331 24523
imp 24519 24524
spec 338 1741 3284
spec 24525 261 24526
spec 24517 1736 3284
= 2404 0
= 2404 222
refl 2404
law 24531
subst 24530 1736 1736 8907 24532
= 2404 10561
subst 24534 57 57 6658 24532
subst 24529 2404 2404 24533 24535
subst 24529 2404 1741 3284 24536
subst 24529 1741 1741 24156 24537
mp 2405 24528 24538
intro 24539
mp 24519 24527 24540
mp 4407 24541 3284
mp 24387 3284 24542
* 21677 1967
= 24544 4048
spec 24390 1967 3284
* 21266 1967
= 24547 0
* 261 1967
* 1741 24549
* 598 1967
* 1741 24551
= 24552 0
* 1741 19477
* 1741 18983
= 24555 0
* 2437 261
* 2437 598
= 24558 5465
= 2437 0
= 2437 22135
refl 2437
law 24562
subst 24561 1967 1967 16353 24563
= 2437 16357
subst 24565 1741 1741 8413 24563
subst 24560 2437 2437 24564 24566
subst 24560 2437 1596 3284 24567
subst 24560 1596 1596 3921 24568
refl 24557
law 24570
subst 24559 2437 1596 24569 24571
= 0 24558
* 2437 0
* 1741 21323
= 24574 24575
* 24115 0
* 1741 65
= 24577 24578
all 24579
spec 92 1741 3284
spec 24580 1967 24581
spec 24576 261 24582
subst 24573 24557 24554 24583 24571
subst 24556 24557 4048 24572 24584
= 24552 22135
spec 6715 1967 6716
refl 24550
law 24588
subst 24586 24549 19477 24587 24589
subst 24553 24554 4048 24585 24590
* 1741 6714
= 24388 24592
spec 24580 261 24581
spec 24593 1967 24594
subst 24548 24550 4048 24591 24595
mp 24545 24546 24596
intro 24597
mp 24392 24543 24598
intro 24599
mp 24395 24515 24600
subst 6479 20 23795 24601 6733
mp 24379 24383 24602
mp 23764 24378 24603
mp 23666 23758 24604
mp 23659 3284 24605
intro 24606
gen 24607
mp 23654 23655 24608
intro 24609
dne 24610
mp 23635 3284 24611
intro 24612
gen 24613
mp 23628 23630 24614
intro 24615
dne 24616
intro 24617
intro 24618
intro 24619
gen 24620
gen 24621
gen 24622
gen 24623
mp 2469 23611 24624
intro 24625
* 1049 2425
* 1741 57
+ 24627 24628
= 24629 0
+ 2433 1741
= 24631 0
+ 2434 0
= 2435 24633
refl 2435
law 24635
subst 24634 1741 1741 8410 24636
= 24631 18436
= 0 2434
spec 3 2433 3284
refl 2434
law 24641
subst 24639 2434 2433 24640 24642
refl 24631
law 24644
subst 24638 2433 2434 24643 24645
subst 24632 2435 2435 24637 24646
subst 24632 2435 1596 3284 24647
+ 2433 24628
+ 2433 0
= 24649 24650
spec 59 1741 3284
refl 24649
law 24653
subst 24651 24628 1741 24652 24654
+ 0 24628
= 24629 24656
= 24627 1063
refl 24627
law 24659
subst 24658 2425 2423 3284 24660
refl 24629
law 24662
subst 24657 24627 2433 24661 24663
subst 24630 24649 24631 24655 24664
subst 24630 24631 1596 24648 24665
* 1741 13454
+ 24627 22135
= 24667 24668
* 1741 1075
* 1049 24115
+ 24671 22135
= 24670 24672
all 24673
spec 1081 1741 3284
spec 24674 1958 24675
spec 24669 57 24676
subst 24560 24629 1596 24666 24677
subst 24561 1967 1967 16350 24563
subst 24560 2437 1596 24678 24679
mp 2438 24626 24680
intro 24681
= 2435 0
* 1049 2431
+ 24684 6652
= 24685 0
= 24685 6827
= 24684 1063
refl 24684
law 24689
subst 24688 2431 1589 3284 24690
refl 24685
law 24692
subst 24687 24684 1592 24691 24693
subst 24686 6821 1596 6826 24694
subst 24686 1596 1596 6820 24695
+ 2434 7446
+ 24684 5
= 24697 24698
+ 2433 8
+ 24700 7446
+ 24684 11
= 24701 24702
all 24703
+ 24700 1053
+ 2423 20
* 1049 24706
+ 24707 11
= 24705 24708
all 24709
all 24710
spec 1061 2423 3284
spec 24711 1146 24712
spec 24704 1 24713
spec 24699 57 24714
subst 24683 24685 1596 24696 24715
= 2435 18436
subst 24717 2434 2434 24642 24636
subst 24683 2435 2435 24637 24718
subst 24683 2435 1596 24716 24719
mp 2436 24682 24720
intro 24721
= 2431 0
* 1049 2429
+ 24724 1069
= 24725 0
= 24725 6902
= 24724 1063
refl 24724
law 24729
subst 24728 2429 2179 3284 24730
refl 24725
law 24732
subst 24727 24724 6869 24731 24733
subst 24726 6892 6870 6901 24734
subst 24726 6870 1589 6891 24735
+ 2423 7503
+ 24724 222
= 24737 24738
+ 2384 8
+ 24740 7503
+ 24724 11
= 24741 24742
all 24743
+ 24740 1053
+ 2379 20
* 1049 24746
+ 24747 11
= 24745 24748
all 24749
all 24750
spec 1061 2379 3284
spec 24751 1106 24752
spec 24744 57 24753
spec 24739 57 24754
subst 24723 24725 1589 24736 24755
+ 2423 0
= 2431 24757
refl 2431
law 24759
subst 24758 1146 1146 7500 24760
= 2431 10616
refl 2423
law 24763
subst 24762 2423 2423 24764 24760
subst 24723 2431 2431 24761 24765
subst 24723 2431 1589 24756 24766
mp 2432 24722 24767
intro 24768
= 2429 0
* 1049 2427
+ 24771 3487
= 24772 0
= 24772 6960
= 24771 1063
refl 24771
law 24776
subst 24775 2427 2175 3284 24777
refl 24772
law 24779
subst 24774 24771 2178 24778 24780
subst 24773 6954 2179 6959 24781
subst 24773 2179 2179 6953 24782
+ 2379 8084
+ 24771 222
= 24784 24785
+ 2260 8
+ 24787 8084
+ 24771 11
= 24788 24789
all 24790
+ 24787 1053
+ 2254 20
* 1049 24793
+ 24794 11
= 24792 24795
all 24796
all 24797
spec 1061 2254 3284
spec 24798 1102 24799
spec 24791 57 24800
spec 24786 1 24801
subst 24770 24772 2179 24783 24802
+ 2379 0
= 2429 24804
refl 2429
law 24806
subst 24805 1106 1106 8382 24807
= 2429 10671
subst 24809 2379 2379 24320 24807
subst 24770 2429 2429 24808 24810
subst 24770 2429 2179 24803 24811
mp 2430 24769 24812
intro 24813
= 2427 0
* 1049 2161
+ 24816 6652
= 24817 0
= 24817 6827
= 24816 1063
refl 24816
law 24821
subst 24820 2161 1568 3284 24822
refl 24817
law 24824
subst 24819 24816 1575 24823 24825
subst 24818 7012 2175 7017 24826
subst 24818 2175 2175 7011 24827
+ 2254 6799
+ 24816 5
= 24829 24830
+ 2158 8
+ 24832 6799
+ 24816 11
= 24833 24834
all 24835
+ 24832 1053
+ 2155 20
* 1049 24838
+ 24839 11
= 24837 24840
all 24841
all 24842
spec 1061 2155 3284
spec 24843 57 24844
spec 24836 1 24845
spec 24831 57 24846
subst 24815 24817 2175 24828 24847
= 2427 24275
refl 2427
law 24850
subst 24849 1102 1102 3797 24851
= 2427 15053
subst 24853 2254 2254 24305 24851
subst 24815 2427 2427 24852 24854
subst 24815 2427 2175 24848 24855
mp 2428 24814 24856
intro 24857
= 2425 0
* 1049 2410
+ 24860 24628
= 24861 0
+ 2420 1741
= 24863 0
+ 2421 0
= 2422 24865
refl 2422
law 24867
subst 24866 1741 1741 8410 24868
= 24863 18436
= 0 2421
spec 3 2420 3284
refl 2421
law 24873
subst 24871 2421 2420 24872 24874
refl 24863
law 24876
subst 24870 2420 2421 24875 24877
subst 24864 2422 2422 24869 24878
subst 24864 2422 2423 3284 24879
+ 2420 24628
+ 2420 0
= 24881 24882
refl 24881
law 24884
subst 24883 24628 1741 24652 24885
= 24861 24656
= 24860 1063
refl 24860
law 24889
subst 24888 2410 2412 3284 24890
refl 24861
law 24892
subst 24887 24860 2420 24891 24893
subst 24862 24881 24863 24886 24894
subst 24862 24863 2423 24880 24895
* 1741 8069
+ 24860 22135
= 24897 24898
spec 24674 1091 24675
spec 24899 57 24900
subst 24859 24861 2423 24896 24901
= 2425 22135
refl 2425
law 24904
subst 24903 1958 1958 10674 24905
subst 24859 2425 2423 24902 24906
mp 2426 24858 24907
intro 24908
= 2422 0
* 1049 2418
+ 24911 6652
= 24912 0
= 0 2423
subst 24914 2423 2423 24764 24764
+ 2384 6652
+ 2384 0
= 24916 24917
refl 24916
law 24919
subst 24918 6652 57 6653 24920
= 24912 6827
= 24911 1063
refl 24911
law 24924
subst 24923 2418 2379 3284 24925
refl 24912
law 24927
subst 24922 24911 2384 24926 24928
subst 24913 24916 2423 24921 24929
subst 24913 2423 2423 24915 24930
+ 2421 7446
+ 24911 5
= 24932 24933
+ 2420 8
+ 24935 7446
+ 24911 11
= 24936 24937
all 24938
+ 24935 1053
+ 2412 20
* 1049 24941
+ 24942 11
= 24940 24943
all 24944
all 24945
spec 1061 2412 3284
spec 24946 1146 24947
spec 24939 1 24948
spec 24934 57 24949
subst 24910 24912 2423 24931 24950
= 2422 18436
subst 24952 2421 2421 24874 24868
subst 24910 2422 2422 24869 24953
subst 24910 2422 2423 24951 24954
mp 2424 24909 24955
intro 24956
= 2418 0
* 1049 2416
+ 24959 6652
= 24960 0
= 0 2379
subst 24962 2379 2379 24320 24320
+ 2260 6652
+ 2260 0
= 24964 24965
refl 24964
law 24967
subst 24966 6652 57 6653 24968
= 24960 6827
= 24959 1063
refl 24959
law 24972
subst 24971 2416 2254 3284 24973
refl 24960
law 24975
subst 24970 24959 2260 24974 24976
subst 24961 24964 2379 24969 24977
subst 24961 2379 2379 24963 24978
+ 2412 7503
+ 24959 5
= 24980 24981
+ 2411 8
+ 24983 7503
+ 24959 11
= 24984 24985
all 24986
+ 24983 1053
+ 1755 20
* 1049 24989
+ 24990 11
= 24988 24991
all 24992
all 24993
spec 1061 1755 3284
spec 24994 1106 24995
spec 24987 1 24996
spec 24982 57 24997
subst 24958 24960 2379 24979 24998
+ 2412 0
= 2418 25000
refl 2418
law 25002
subst 25001 1146 1146 7500 25003
= 2418 10616
refl 2412
law 25006
subst 25005 2412 2412 25007 25003
subst 24958 2418 2418 25004 25008
subst 24958 2418 2379 24999 25009
mp 2419 24957 25010
intro 25011
= 2416 0
* 1049 2414
+ 25014 7178
= 25015 0
= 0 2254
subst 25017 2254 2254 24305 24305
+ 2158 7178
+ 2158 0
= 25019 25020
refl 25019
law 25022
subst 25021 7178 1 7184 25023
= 25015 7188
= 25014 1063
refl 25014
law 25027
subst 25026 2414 2155 3284 25028
refl 25015
law 25030
subst 25025 25014 2158 25029 25031
subst 25016 25019 2254 25024 25032
subst 25016 2254 2254 25018 25033
+ 1755 8084
+ 25014 5
= 25035 25036
+ 17755 8084
+ 25014 11
= 25038 25039
all 25040
spec 17766 1102 17767
spec 25041 1 25042
spec 25037 1 25043
subst 25013 25015 2254 25034 25044
+ 1755 0
= 2416 25046
refl 2416
law 25048
subst 25047 1106 1106 8382 25049
= 2416 10671
refl 1755
law 25052
subst 25051 1755 1755 25053 25049
subst 25013 2416 2416 25050 25054
subst 25013 2416 2254 25045 25055
mp 2417 25012 25056
intro 25057
= 2414 0
+ 17515 6652
= 25060 0
= 0 2155
subst 25062 2155 2155 24290 24290
+ 1564 6652
= 25064 7371
refl 25064
law 25066
subst 25065 6652 57 6653 25067
= 25060 6827
refl 25060
law 25070
subst 25069 17515 1564 17522 25071
subst 25061 25064 2155 25068 25072
subst 25061 2155 2155 25063 25073
+ 1747 6799
+ 17515 5
= 25075 25076
spec 17535 1 17544
spec 25077 57 25078
subst 25059 25060 2155 25074 25079
= 2414 8347
refl 2414
law 25082
subst 25081 1102 1102 3797 25083
= 2414 15053
subst 25085 1747 1747 17838 25083
subst 25059 2414 2414 25084 25086
subst 25059 2414 2155 25080 25087
mp 2415 25058 25088
intro 25089
= 2410 0
* 1049 2408
* 1741 1
+ 25092 25093
= 25094 0
= 2412 0
+ 2412 1
spec 3 2412 3284
= 25097 25000
refl 25097
law 25100
subst 25099 1 1 3709 25101
= 2412 2
= 0 2412
spec 3 2411 3284
subst 25104 2412 2411 25105 25007
subst 25103 2411 2412 25106 25007
subst 25096 25097 25097 25102 25107
subst 25096 25097 2412 25098 25108
+ 2411 25093
+ 2411 0
= 25110 25111
spec 52 1741 3284
refl 25110
law 25114
subst 25112 25093 1 25113 25115
+ 0 25093
= 25094 25117
= 25092 1063
refl 25092
law 25120
subst 25119 2408 1755 3284 25121
refl 25094
law 25123
subst 25118 25092 2411 25122 25124
subst 25095 25110 2412 25116 25125
subst 25095 2412 2412 25109 25126
* 1741 7518
+ 25092 22135
= 25128 25129
spec 24674 1085 24675
spec 25130 1 25131
subst 25091 25094 2412 25127 25132
= 2410 22135
refl 2410
law 25135
subst 25134 1091 1091 8979 25136
subst 25091 2410 2412 25133 25137
mp 2413 25090 25138
intro 25139
= 2408 0
* 1049 2406
+ 25142 25093
= 25143 0
= 1755 0
+ 1755 1
spec 3 1755 3284
= 25146 25046
refl 25146
law 25149
subst 25148 1 1 3709 25150
= 1755 2
= 0 1755
spec 3 1754 3284
subst 25153 1755 1754 25154 25053
subst 25152 1754 1755 25155 25053
subst 25145 25146 25146 25151 25156
subst 25145 25146 1755 25147 25157
+ 1754 25093
= 25159 17736
refl 25159
law 25161
subst 25160 25093 1 25113 25162
= 25143 25117
= 25142 1063
refl 25142
law 25166
subst 25165 2406 1747 3284 25167
refl 25143
law 25169
subst 25164 25142 1754 25168 25170
subst 25144 25159 1755 25163 25171
subst 25144 1755 1755 25158 25172
* 1741 9498
+ 25142 22135
= 25174 25175
spec 24674 1071 24675
spec 25176 1 25177
subst 25141 25143 1755 25173 25178
= 2408 22135
refl 2408
law 25181
subst 25180 1085 1085 4550 25182
subst 25141 2408 1755 25179 25183
mp 2409 25140 25184
intro 25185
= 2406 0
* 1049 24628
+ 25188 25093
= 25189 0
= 1747 0
= 17709 8347
refl 17709
law 25193
subst 25192 1 1 3709 25194
= 1747 2
spec 3 1746 3284
subst 17836 1747 1746 25197 17838
subst 25196 1746 1747 25198 17838
subst 25191 17709 17709 25195 25199
subst 25191 17709 1747 17743 25200
+ 1746 25093
= 25202 17840
refl 25202
law 25204
subst 25203 25093 1 25113 25205
= 25189 25117
= 25188 1063
refl 25188
law 25209
subst 25208 24628 1741 24652 25210
refl 25189
law 25212
subst 25207 25188 1746 25211 25213
subst 25190 25202 1747 25206 25214
subst 25190 1747 1747 25201 25215
* 1741 6799
+ 25188 22135
= 25217 25218
spec 24674 57 24675
spec 25219 1 25220
subst 25187 25189 1747 25216 25221
= 2406 22135
refl 2406
law 25224
subst 25223 1071 1071 4535 25225
subst 25187 2406 1747 25222 25226
mp 2407 25186 25227
intro 25228
+ 7061 1736
= 25230 0
+ 1 1146
* 1049 25232
+ 25233 3487
= 25234 0
subst 24155 1741 1741 8410 8410
+ 1735 3487
= 25237 7446
refl 25237
law 25239
subst 25238 3487 57 3491 25240
= 25234 6960
= 25233 1063
spec 6 1146 3284
refl 25233
law 25245
subst 25243 25232 1146 25244 25246
refl 25234
law 25248
subst 25242 25233 1735 25247 25249
subst 25235 25237 1741 25241 25250
subst 25235 1741 1741 25236 25251
+ 7061 7446
+ 25233 222
= 25253 25254
+ 7088 7446
+ 25233 11
= 25256 25257
all 25258
spec 7099 1146 7100
spec 25259 57 25260
spec 25255 1 25261
subst 25231 25234 1741 25252 25262
= 25230 7105
refl 25230
law 25265
subst 25264 1736 1736 8904 25266
subst 24534 57 7061 7126 24532
subst 24529 25230 25230 25267 25268
subst 24529 25230 1741 25263 25269
mp 2405 25229 25270
intro 25271
= 2402 0
* 1049 2400
+ 25274 6652
= 25275 0
= 25275 6827
= 25274 1063
refl 25274
law 25279
subst 25278 2400 1589 3284 25280
refl 25275
law 25282
subst 25277 25274 1592 25281 25283
subst 25276 6821 1596 6826 25284
subst 25276 1596 1596 6820 25285
+ 2390 0
+ 1559 25287
+ 25274 5
= 25288 25289
+ 23537 25287
+ 25274 11
= 25291 25292
all 25293
spec 23548 2385 23549
spec 25294 1 25295
spec 25290 57 25296
subst 25273 25275 1596 25286 25297
subst 24242 2394 2394 24350 24355
= 2402 24357
subst 25300 1559 1559 7428 24355
subst 25273 2402 2402 25299 25301
subst 25273 2402 1596 25298 25302
mp 2403 25272 25303
intro 25304
= 2400 0
* 1049 2398
+ 25307 7178
= 25308 0
= 25308 7188
= 25307 1063
refl 25307
law 25312
subst 25311 2398 1585 3284 25313
refl 25308
law 25315
subst 25310 25307 1588 25314 25316
subst 25309 7181 1589 7187 25317
subst 25309 1589 1589 6876 25318
+ 1553 24917
+ 25307 5
= 25320 25321
+ 23585 24917
+ 25307 11
= 25323 25324
all 25325
spec 23596 2379 23597
spec 25326 1 25327
spec 25322 1 25328
subst 25306 25308 1589 25319 25329
= 2400 3759
refl 2400
law 25332
subst 25331 2385 2385 24335 25333
+ 0 2385
= 2400 25335
subst 25336 1553 1553 3827 25333
subst 25306 2400 2400 25334 25337
subst 25306 2400 1589 25330 25338
mp 2401 25305 25339
intro 25340
= 2398 0
* 1049 2396
+ 25343 1069
= 25344 0
= 25344 6902
= 25343 1063
refl 25343
law 25348
subst 25347 2396 2175 3284 25349
refl 25344
law 25351
subst 25346 25343 2178 25350 25352
subst 25345 7255 7233 7259 25353
subst 25345 7233 1585 7254 25354
+ 1149 24965
+ 25343 222
= 25356 25357
+ 15369 24965
+ 25343 11
= 25359 25360
all 25361
spec 15380 2254 15381
spec 25362 57 25363
spec 25358 57 25364
subst 25342 25344 1585 25355 25365
+ 1149 0
= 2398 25367
refl 2398
law 25369
subst 25368 2379 2379 24320 25370
+ 0 2379
= 2398 25372
subst 25373 1149 1149 3812 25370
subst 25342 2398 2398 25371 25374
subst 25342 2398 1585 25366 25375
mp 2399 25341 25376
intro 25377
= 2396 0
* 1049 2286
+ 25380 3487
= 25381 0
= 25381 6960
= 25380 1063
refl 25380
law 25385
subst 25384 2286 1568 3284 25386
refl 25381
law 25388
subst 25383 25380 1575 25387 25389
subst 25382 7296 2175 7300 25390
subst 25382 2175 2175 7011 25391
+ 1102 25020
+ 25380 222
= 25393 25394
+ 10083 25020
+ 25380 11
= 25396 25397
all 25398
spec 10094 2155 10095
spec 25399 57 25400
spec 25395 1 25401
subst 25379 25381 2175 25392 25402
= 2396 15421
refl 2396
law 25405
subst 25404 2254 2254 24305 25406
+ 0 2254
= 2396 25408
subst 25409 1102 1102 3797 25406
subst 25379 2396 2396 25407 25410
subst 25379 2396 2175 25403 25411
mp 2397 25378 25412
intro 25413
= 2393 0
+ 2391 7061
= 25416 0
* 1049 24253
+ 25418 6652
= 25419 0
= 0 2394
subst 25421 2394 2394 24350 24350
+ 2390 6652
= 25423 25287
refl 25423
law 25425
subst 25424 6652 57 6653 25426
= 25419 6827
= 25418 1063
refl 25418
law 25430
subst 25429 24253 2385 24254 25431
refl 25419
law 25433
subst 25428 25418 2390 25432 25434
subst 25420 25423 2394 25427 25435
subst 25420 2394 2394 25422 25436
+ 2391 7573
+ 25418 5
= 25438 25439
+ 2390 8
+ 25441 7573
+ 25418 11
= 25442 25443
all 25444
+ 25441 1053
+ 2385 20
* 1049 25447
+ 25448 11
= 25446 25449
all 25450
all 25451
spec 1061 2385 3284
spec 25452 1 25453
spec 25445 1 25454
spec 25440 57 25455
subst 25417 25419 2394 25437 25456
subst 24245 57 7061 7126 24247
= 2393 1046
refl 2391
law 25460
subst 25459 2391 2391 25461 24247
subst 25415 2393 25416 25458 25462
subst 25415 25416 2394 25457 25463
mp 2395 25414 25464
intro 25465
= 2389 0
* 1049 2387
+ 25468 7605
= 25469 0
= 2391 0
+ 2391 1
spec 3 2391 3284
= 25472 24244
refl 25472
law 25475
subst 25474 1 1 3709 25476
= 2391 2
= 0 2391
spec 3 2390 3284
subst 25479 2391 2390 25480 25461
subst 25478 2390 2391 25481 25461
subst 25471 25472 25472 25477 25482
subst 25471 25472 2391 25473 25483
+ 2390 7605
= 25485 25287
refl 25485
law 25487
subst 25486 7605 1 7624 25488
= 25469 7628
= 25468 1063
refl 25468
law 25492
subst 25491 2387 2385 3284 25493
refl 25469
law 25495
subst 25490 25468 2390 25494 25496
subst 25470 25485 2391 25489 25497
subst 25470 2391 2391 25484 25498
* 1071 24917
+ 25468 3701
= 25500 25501
spec 7647 2379 7648
spec 25502 1 25503
subst 25467 25469 2391 25499 25504
subst 24251 2385 2385 24335 24340
subst 25467 2389 2391 25505 25506
mp 2392 25466 25507
intro 25508
= 2387 0
* 1049 2376
+ 25511 3784
= 25512 0
+ 2381 1071
= 25514 0
+ 2382 0
= 2383 25516
refl 2383
law 25518
subst 25517 1071 1071 4535 25519
= 25514 10175
= 0 2382
spec 3 2381 3284
refl 2382
law 25524
subst 25522 2382 2381 25523 25525
refl 25514
law 25527
subst 25521 2381 2382 25526 25528
subst 25515 2383 2383 25520 25529
subst 25515 2383 2385 3284 25530
+ 2381 3784
+ 2381 0
= 25532 25533
refl 25532
law 25535
subst 25534 3784 1071 3785 25536
= 25512 10193
= 25511 1063
refl 25511
law 25540
subst 25539 2376 2261 3284 25541
refl 25512
law 25543
subst 25538 25511 2381 25542 25544
subst 25513 25532 25514 25537 25545
subst 25513 25514 2385 25531 25546
* 1071 24965
+ 25511 3701
= 25548 25549
spec 7647 2254 7648
spec 25550 57 25551
subst 25510 25512 2385 25547 25552
subst 24262 2379 2379 24320 24325
subst 25510 2387 2385 25553 25554
mp 2388 25509 25555
intro 25556
= 2383 0
* 1049 2378
+ 25559 7178
= 25560 0
= 0 2385
subst 25562 2385 2385 24335 24335
+ 2384 7178
= 25564 24917
refl 25564
law 25566
subst 25565 7178 1 7184 25567
= 25560 7188
= 25559 1063
refl 25559
law 25571
subst 25570 2378 2379 3284 25572
refl 25560
law 25574
subst 25569 25559 2384 25573 25575
subst 25561 25564 2385 25568 25576
subst 25561 2385 2385 25563 25577
+ 2382 6799
+ 25559 5
= 25579 25580
+ 2381 8
+ 25582 6799
+ 25559 11
= 25583 25584
all 25585
+ 25582 1053
+ 2261 20
* 1049 25588
+ 25589 11
= 25587 25590
all 25591
all 25592
spec 1061 2261 3284
spec 25593 57 25594
spec 25586 1 25595
spec 25581 1 25596
subst 25558 25560 2385 25578 25597
= 2383 10175
subst 25599 2382 2382 25525 25519
subst 25558 2383 2383 25520 25600
subst 25558 2383 2385 25598 25601
mp 2386 25557 25602
intro 25603
= 2378 0
+ 2261 7061
= 25606 0
* 1049 24273
+ 25608 6652
= 25609 0
= 25609 6827
= 25608 1063
refl 25608
law 25613
subst 25612 24273 2254 24274 25614
refl 25609
law 25616
subst 25611 25608 2260 25615 25617
subst 25610 24964 2379 24969 25618
subst 25610 2379 2379 24963 25619
+ 2261 7573
+ 25608 5
= 25621 25622
+ 24787 7573
+ 25608 11
= 25624 25625
all 25626
spec 24798 1 24799
spec 25627 1 25628
spec 25623 57 25629
subst 25607 25609 2379 25620 25630
subst 24265 57 7061 7126 24267
= 2378 1046
refl 2261
law 25634
subst 25633 2261 2261 25635 24267
subst 25605 2378 25606 25632 25636
subst 25605 25606 2379 25631 25637
mp 2380 25604 25638
intro 25639
= 2376 0
* 1049 2256
+ 25642 7605
= 25643 0
= 2261 0
+ 2261 1
spec 3 2261 3284
= 25646 24264
refl 25646
law 25649
subst 25648 1 1 3709 25650
= 2261 2
= 0 2261
spec 3 2260 3284
subst 25653 2261 2260 25654 25635
subst 25652 2260 2261 25655 25635
subst 25645 25646 25646 25651 25656
subst 25645 25646 2261 25647 25657
+ 2260 7605
= 25659 24965
refl 25659
law 25661
subst 25660 7605 1 7624 25662
= 25643 7628
= 25642 1063
refl 25642
law 25666
subst 25665 2256 2254 3284 25667
refl 25643
law 25669
subst 25664 25642 2260 25668 25670
subst 25644 25659 2261 25663 25671
subst 25644 2261 2261 25658 25672
* 1071 25020
+ 25642 3701
= 25674 25675
spec 7647 2155 7648
spec 25676 1 25677
subst 25641 25643 2261 25673 25678
subst 24271 2254 2254 24305 24310
subst 25641 2376 2261 25679 25680
mp 2377 25640 25681
intro 25682
= 2374 0
+ 9727 6652
= 25685 0
+ 1735 6652
= 25687 7446
refl 25687
law 25689
subst 25688 6652 57 6653 25690
= 25685 6827
refl 25685
law 25693
subst 25692 9727 1735 9734 25694
subst 25686 25687 1741 25691 25695
subst 25686 1741 1741 25236 25696
+ 1788 9498
+ 9727 5
= 25698 25699
spec 9746 1 9747
spec 25700 57 25701
subst 25684 25685 1741 25697 25702
subst 24157 1088 1088 6327 24159
= 2374 9755
subst 25705 1788 1788 16822 24159
subst 25684 2374 2374 25704 25706
subst 25684 2374 1741 25703 25707
mp 2375 25683 25708
intro 25709
= 2372 0
* 1049 1104
+ 25712 3487
= 25713 0
+ 1109 3487
= 25715 7503
refl 25715
law 25717
subst 25716 3487 57 3491 25718
= 25713 6960
= 25712 1063
refl 25712
law 25722
subst 25721 1104 1106 3284 25723
refl 25713
law 25725
subst 25720 25712 1109 25724 25726
subst 25714 25715 1146 25719 25727
subst 25714 1146 1146 7501 25728
+ 1099 6799
+ 25712 222
= 25730 25731
+ 8088 6799
+ 25712 11
= 25733 25734
all 25735
spec 8099 57 8100
spec 25736 57 25737
spec 25732 1 25738
subst 25711 25713 1146 25729 25739
= 2372 8105
refl 2372
law 25742
subst 25741 1071 1071 4535 25743
= 2372 10175
subst 25745 1099 1099 6342 25743
subst 25711 2372 2372 25744 25746
subst 25711 2372 1146 25740 25747
mp 2373 25710 25748
intro 25749
* 24104 118
s 25751
= 10 25752
imp 25753 95
all 25754
imp 25755 95
* 0 25752
+ 25757 8
= 133 25758
imp 25759 95
all 25760
imp 25761 95
imp 25762 95
imp 25756 25763
imp 25764 95
imp 25765 95
all 25766
* 2075 118
spec 5337 25768 5350
+ 23684 0
= 25770 20
imp 25771 95
all 25772
imp 25773 95
s 17209
s 25775
* 25776 133
s 25777
= 10 25778
imp 25779 95
all 25780
imp 25781 95
* 0 25778
+ 25783 8
= 261 25784
imp 25785 95
all 25786
imp 25787 95
imp 25788 95
imp 25782 25789
imp 25790 95
imp 25791 95
all 25792
spec 5391 2218 5404
= 23804 118
imp 25795 95
all 25796
imp 25797 95
+ 17209 19971
+ 25799 0
= 25800 118
imp 25801 95
all 25802
imp 25803 95
= 23804 25799
imp 25805 95
all 25806
imp 25807 95
* 1992 605
+ 25809 23887
= 23809 25810
imp 25811 95
all 25812
imp 25813 95
+ 25810 0
= 25815 8
imp 25816 95
all 25817
imp 25818 95
imp 25819 23870
imp 25814 25820
+ 17207 19969
spec 23883 25822 23884
spec 25821 20 25823
= 23684 25822
= 23660 0
imp 25826 23870
spec 116 23684 3284
spec 25827 25822 25828
* 2083 261
* 2083 0
+ 17230 20004
= 25831 25832
+ 1992 8
* 25834 0
+ 17230 65
= 25835 25836
all 25837
spec 86 1992 3284
spec 25838 2075 25839
spec 25833 261 25840
= 23660 5465
= 0 2083
= 2083 0
+ 1992 0
= 2083 25845
refl 2083
law 25847
subst 25846 2075 2075 19989 25848
+ 0 2075
= 2083 25850
subst 25851 1992 1992 6218 25848
subst 25844 2083 2083 25849 25852
subst 25844 2083 1653 3284 25853
subst 25843 2083 1653 25854 25848
subst 23714 1653 2083 25855 23747
refl 23684
law 25857
subst 25842 1653 2083 25856 25858
subst 25826 25830 25822 25841 25859
mp 25825 25829 25860
mp 25808 25824 25861
+ 20 19971
+ 25863 0
= 25864 118
imp 25865 95
all 25866
imp 25867 95
= 25800 25863
imp 25869 95
all 25870
imp 25871 95
+ 118 23887
= 25815 25873
imp 25874 95
all 25875
imp 25876 95
+ 25873 0
= 25878 8
imp 25879 95
all 25880
imp 25881 95
imp 25882 25819
imp 25877 25883
* 1992 776
+ 25885 23908
+ 25886 0
= 25887 20
imp 25888 95
all 25889
imp 25890 95
= 25887 8
imp 25892 95
all 25893
imp 25894 95
imp 114 25895
imp 25891 25896
all 25897
+ 8 19969
spec 131 25822 3284
spec 25898 25899 25900
spec 25884 20 25901
+ 19971 0
= 25903 19971
imp 25904 95
all 25905
imp 25906 95
+ 17209 0
= 25908 20
imp 25909 95
all 25910
imp 25911 95
+ 25809 0
= 25913 118
imp 25914 95
all 25915
imp 25916 95
+ 23887 0
= 25918 8
imp 25919 95
all 25920
imp 25921 95
= 25815 141
imp 25923 95
all 25924
imp 25925 95
imp 25922 25926
imp 25917 25927
+ 25885 0
= 25929 133
imp 25930 95
all 25931
imp 25932 95
+ 25885 20
+ 25934 0
= 25935 5644
imp 25936 95
all 25937
imp 25938 95
imp 114 25939
imp 25933 25940
all 25941
* 1992 809
+ 25943 0
= 25944 118
imp 25945 95
all 25946
imp 25947 95
+ 25943 20
+ 25949 0
= 25950 141
imp 25951 95
all 25952
imp 25953 95
imp 114 25954
imp 25948 25955
all 25956
all 25957
spec 150 17207 3284
spec 25958 8 25959
spec 25942 19969 25960
spec 25928 19969 25961
= 25908 8
imp 25963 95
all 25964
imp 25965 95
= 25913 20
imp 25967 95
all 25968
imp 25969 95
= 25913 8
imp 25971 95
all 25972
imp 25973 95
imp 114 25974
imp 25970 25975
= 25929 20
imp 25977 95
all 25978
imp 25979 95
= 25929 8
imp 25981 95
all 25982
imp 25983 95
imp 114 25984
imp 25980 25985
all 25986
spec 131 17207 3284
spec 25987 0 25988
spec 25976 8 25989
s 25809
s 25991
* 25992 261
s 25993
= 10 25994
imp 25995 95
all 25996
imp 25997 95
* 0 25994
+ 25999 8
= 598 26000
imp 26001 95
all 26002
imp 26003 95
imp 26004 95
imp 25998 26005
imp 26006 95
imp 26007 25974
imp 5771 26008
imp 4672 26009
s 25885
s 26011
* 26012 20
s 26013
= 10 26014
imp 26015 95
all 26016
imp 26017 95
* 0 26014
+ 26019 8
= 605 26020
imp 26021 95
all 26022
imp 26023 95
imp 26024 95
imp 26018 26025
imp 26026 95
imp 26027 25984
imp 5812 26028
imp 4718 26029
all 26030
s 25943
s 26032
* 26033 20
s 26034
= 10 26035
imp 26036 95
all 26037
imp 26038 95
* 0 26035
+ 26040 8
= 118 26041
imp 26042 95
all 26043
imp 26044 95
imp 26045 95
imp 26039 26046
imp 26047 95
= 25944 8
imp 26049 95
all 26050
imp 26051 95
imp 26048 26052
imp 5863 26053
imp 5838 26054
all 26055
all 26056
spec 2245 261 3284
spec 26057 133 26058
spec 26031 118 26059
spec 26010 0 26060
mp 4407 26061 3284
mp 5735 26062 3284
mp 25791 26063 3284
mp 25966 25990 26064
* 23636 133
s 26066
= 175 26067
imp 26068 95
all 26069
imp 26070 95
* 0 26067
+ 26072 20
= 261 26073
imp 26074 95
all 26075
imp 26076 95
imp 26077 95
imp 26071 26078
imp 26079 95
= 25903 4114
imp 26081 95
all 26082
imp 26083 95
+ 25775 0
= 26085 19971
imp 26086 95
all 26087
imp 26088 95
+ 25991 0
= 26090 23887
imp 26091 95
all 26092
imp 26093 95
= 25918 2193
imp 26095 95
all 26096
imp 26097 95
= 175 25994
imp 26099 95
all 26100
imp 26101 95
+ 25999 20
= 598 26103
imp 26104 95
all 26105
imp 26106 95
imp 26107 95
imp 26102 26108
imp 26109 95
* 23888 261
s 26111
= 10 26112
imp 26113 95
all 26114
imp 26115 95
* 0 26112
+ 26117 8
= 598 26118
imp 26119 95
all 26120
imp 26121 95
imp 26122 95
imp 26116 26123
imp 26124 95
imp 26125 114
imp 26110 26126
imp 26098 26127
imp 26094 26128
+ 26011 0
= 26130 23908
imp 26131 95
all 26132
imp 26133 95
+ 23908 0
= 26135 4024
imp 26136 95
all 26137
imp 26138 95
* 26012 598
s 26140
= 175 26141
imp 26142 95
all 26143
imp 26144 95
* 0 26141
+ 26146 20
= 605 26147
imp 26148 95
all 26149
imp 26150 95
imp 26151 95
imp 26145 26152
imp 26153 95
* 23909 598
s 26155
= 10 26156
imp 26157 95
all 26158
imp 26159 95
* 0 26156
+ 26161 8
= 605 26162
imp 26163 95
all 26164
imp 26165 95
imp 26166 95
imp 26160 26167
imp 26168 95
imp 26169 114
imp 26154 26170
imp 26139 26171
imp 26134 26172
all 26173
= 119 23930
imp 26175 95
all 26176
imp 26177 95
+ 23930 0
= 26179 4090
imp 26180 95
all 26181
imp 26182 95
* 23931 605
s 26184
= 10 26185
imp 26186 95
all 26187
imp 26188 95
* 0 26185
+ 26190 8
= 776 26191
imp 26192 95
all 26193
imp 26194 95
imp 26195 95
imp 26189 26196
imp 26197 95
imp 26198 114
imp 5714 26199
imp 26183 26200
imp 26178 26201
all 26202
all 26203
s 17207
spec 6063 19969 6115
spec 26204 26205 26206
spec 26174 0 26207
spec 26129 8 26208
s 1992
+ 26210 0
= 26211 2075
imp 26212 95
all 26213
imp 26214 95
* 2075 8
= 26090 26216
imp 26217 95
all 26218
imp 26219 95
imp 6134 26220
imp 4672 26221
imp 26215 26222
* 1992 20
s 26224
+ 26225 0
= 26226 26216
imp 26227 95
all 26228
imp 26229 95
imp 114 26230
imp 260 26231
imp 26215 26232
all 26233
= 26211 118
imp 26235 95
all 26236
imp 26237 95
= 26226 154
imp 26239 95
all 26240
imp 26241 95
imp 114 26242
imp 260 26243
imp 26238 26244
all 26245
all 26246
spec 1143 1992 3284
spec 26247 2075 26248
spec 26234 261 26249
spec 26223 261 26250
+ 26210 1088
= 26252 2075
spec 26213 1088 3284
= 26252 0
= 0 2075
subst 26256 2075 2075 19989 19986
= 2247 8962
refl 2247
law 26259
subst 26258 1088 1088 6330 26260
= 26252 9755
= 26210 0
spec 1047 1992 3284
subst 26263 2085 1155 3284 26264
= 26210 199
refl 26210
law 26267
subst 26266 1992 1992 6218 26268
subst 26263 26210 1155 26265 26269
refl 26252
law 26271
subst 26262 26210 1155 26270 26272
subst 26255 2247 2247 26261 26273
subst 26255 2247 2075 3284 26274
subst 26255 2075 2075 26257 26275
mp 26253 26254 26276
intro 26277
mp 26215 26251 26278
mp 4407 26279 3284
mp 6123 26280 6420
mp 26089 26209 26281
= 23984 4114
imp 26283 95
all 26284
imp 26285 95
= 25903 23636
imp 26287 95
all 26288
imp 26289 95
= 25918 23888
imp 26291 95
all 26292
imp 26293 95
= 23989 8
imp 26295 95
all 26296
imp 26297 95
imp 26298 25922
imp 26294 26299
= 26135 20
imp 26301 95
all 26302
imp 26303 95
= 26135 8
imp 26305 95
all 26306
imp 26307 95
imp 114 26308
imp 26304 26309
all 26310
spec 131 19969 3284
spec 26311 24104 26312
spec 26300 4048 26313
spec 108 19969 3284
mp 26290 26314 26315
= 24110 1596
imp 26317 95
all 26318
imp 26319 95
= 23989 3972
imp 26321 95
all 26322
imp 26323 95
imp 6134 26324
imp 4672 26325
imp 26320 26326
= 24125 3972
imp 26328 95
all 26329
imp 26330 95
imp 114 26331
imp 260 26332
imp 26320 26333
all 26334
spec 24146 1596 24147
spec 26335 261 26336
spec 26327 261 26337
+ 24109 2284
= 26339 1596
spec 26318 2284 3284
= 26339 0
= 2294 6303
= 2284 0
+ 2279 0
= 2283 26345
refl 2283
law 26347
subst 26346 57 57 3695 26348
= 2284 1046
= 2278 0
= 2281 3701
= 2273 0
+ 2270 0
= 2272 26354
refl 2272
law 26356
subst 26355 57 57 3695 26357
= 2273 1046
= 2269 0
= 2268 3701
= 2264 0
+ 2264 1
spec 3 2264 3284
+ 2264 0
= 26363 26365
refl 26363
law 26367
subst 26366 1 1 3709 26368
= 2264 2
= 2263 0
= 2266 3701
= 2159 0
= 2258 24275
refl 2258
law 26375
subst 26374 57 57 3695 26376
= 2159 1046
refl 2159
law 26379
subst 26378 2158 2254 24303 26380
subst 26373 2258 2258 26377 26381
subst 26373 2258 2159 3284 26382
refl 2266
law 26384
subst 26372 2159 2159 26383 26385
* 0 2159
= 2263 26387
refl 2263
law 26389
subst 26388 1049 1071 3284 26390
subst 26371 2266 2266 26386 26391
subst 26371 2266 2264 3284 26392
refl 2264
law 26394
subst 26370 2263 2264 26393 26395
subst 26362 26363 26363 26369 26396
subst 26362 26363 2264 26364 26397
refl 2268
law 26399
subst 26361 2264 2264 26398 26400
* 0 2264
= 2269 26402
refl 2269
law 26404
subst 26403 1049 1071 3284 26405
subst 26360 2268 2268 26401 26406
subst 26360 2268 2270 3284 26407
refl 2273
law 26409
subst 26359 2269 2270 26408 26410
subst 26353 2272 2272 26358 26411
subst 26353 2272 2273 3284 26412
refl 2281
law 26414
subst 26352 2273 2273 26413 26415
* 0 2273
= 2278 26417
refl 2278
law 26419
subst 26418 1049 1071 3284 26420
subst 26351 2281 2281 26416 26421
subst 26351 2281 2279 3284 26422
refl 2284
law 26424
subst 26350 2278 2279 26423 26425
subst 26344 2283 2283 26349 26426
subst 26344 2283 2284 3284 26427
refl 2294
law 26429
subst 26343 2284 2284 26428 26430
+ 0 2284
= 26339 26432
refl 26339
law 26434
subst 26433 24109 1788 24169 26435
subst 26342 2294 2294 26431 26436
subst 26342 2294 1596 3284 26437
subst 26342 1596 1596 3921 26438
mp 26340 26341 26439
intro 26440
mp 26320 26338 26441
mp 4407 26442 3284
mp 6123 26443 6420
mp 26286 26316 26444
mp 26084 26282 26445
mp 25791 26446 3284
mp 26080 26447 3284
mp 210 26065 26448
mp 25912 25962 26449
spec 98 19969 3284
mp 25907 26450 26451
mp 25872 25902 26452
= 25899 20
= 25863 0
imp 26455 25882
spec 116 25899 3284
spec 26456 20 26457
= 222 19971
imp 26459 95
all 26460
imp 26461 95
* 19971 0
= 26463 4114
imp 26464 95
all 26465
imp 26466 95
imp 26467 95
imp 26462 26468
imp 26469 95
= 20 25899
imp 26470 26471
imp 26470 95
imp 26473 40
imp 26474 95
imp 26472 26475
= 751 23639
imp 26477 95
all 26478
imp 26479 95
+ 23644 118
= 261 26481
imp 26482 95
all 26483
imp 26484 95
imp 26485 95
imp 26480 26486
imp 26487 95
= 23989 2193
imp 26489 95
all 26490
imp 26491 95
= 751 26112
imp 26493 95
all 26494
imp 26495 95
+ 26117 118
= 598 26497
imp 26498 95
all 26499
imp 26500 95
imp 26501 95
imp 26496 26502
imp 26503 95
= 222 23887
imp 26505 95
all 26506
imp 26507 95
* 23887 0
= 26509 2193
imp 26510 95
all 26511
imp 26512 95
imp 26513 95
imp 26508 26514
imp 26515 95
= 0 25863
imp 26516 26517
imp 26516 95
imp 26519 6555
imp 26520 95
imp 26518 26521
imp 26522 95
imp 23904 26523
imp 26504 26524
imp 26492 26525
= 24029 4024
imp 26527 95
all 26528
imp 26529 95
= 175 26156
imp 26531 95
all 26532
imp 26533 95
+ 26161 20
= 605 26535
imp 26536 95
all 26537
imp 26538 95
imp 26539 95
imp 26534 26540
imp 26541 95
= 10 24040
imp 26543 95
all 26544
imp 26545 95
+ 24045 8
= 605 26547
imp 26548 95
all 26549
imp 26550 95
imp 26551 95
imp 26546 26552
imp 26553 95
= 222 23908
imp 26555 95
all 26556
imp 26557 95
* 23908 0
= 26559 4024
imp 26560 95
all 26561
imp 26562 95
imp 26563 95
imp 26558 26564
imp 26565 95
+ 8 23887
= 0 26567
imp 26566 26568
imp 26566 95
imp 26570 1017
imp 26571 95
imp 26569 26572
imp 26573 95
imp 26554 26574
imp 26542 26575
imp 26530 26576
all 26577
spec 5734 19969 3284
spec 26578 8 26579
spec 26526 20 26580
mp 26286 26581 26444
mp 26080 26582 3284
mp 26488 26583 3284
mp 26472 3284 3284
intro 26585
intro 26586
mp 26476 26584 26587
intro 26588
dne 26589
= 222 2075
imp 26591 95
all 26592
imp 26593 95
= 222 26216
imp 26595 95
all 26596
imp 26597 95
imp 331 26598
imp 26594 26599
spec 338 2075 3284
spec 26600 261 26601
spec 26592 1785 3284
= 2296 0
= 2296 222
refl 2296
law 26606
subst 26605 1785 1785 14282 26607
= 2296 16016
subst 26609 57 57 6658 26607
subst 26604 2296 2296 26608 26610
subst 26604 2296 2075 3284 26611
subst 26604 2075 2075 26257 26612
mp 2297 26603 26613
intro 26614
mp 26594 26602 26615
mp 4407 26616 3284
mp 26462 3284 26617
* 19969 2042
= 26619 4048
spec 26465 2042 3284
* 19971 2042
= 26622 0
* 261 2042
* 2075 26624
* 598 2042
* 2075 26626
= 26627 0
* 2075 16740
* 2075 16222
= 26630 0
* 2339 261
* 2339 598
= 26633 5465
= 2339 0
= 2339 20004
refl 2339
law 26637
subst 26636 2042 2042 16840 26638
* 0 2042
= 2339 26640
subst 26641 2075 2075 19989 26638
subst 26635 2339 2339 26639 26642
subst 26635 2339 1596 3284 26643
subst 26635 1596 1596 3921 26644
refl 26632
law 26646
subst 26634 2339 1596 26645 26647
= 0 26633
* 2339 0
* 2075 19044
= 26650 26651
* 26216 0
* 2075 65
= 26653 26654
all 26655
spec 92 2075 3284
spec 26656 2042 26657
spec 26652 261 26658
subst 26649 26632 26629 26659 26647
subst 26631 26632 4048 26648 26660
= 26627 20004
spec 6715 2042 6716
refl 26625
law 26664
subst 26662 26624 16740 26663 26665
subst 26628 26629 4048 26661 26666
* 2075 6714
= 26463 26668
spec 26656 261 26657
spec 26669 2042 26670
subst 26623 26625 4048 26667 26671
mp 26620 26621 26672
intro 26673
mp 26467 26618 26674
intro 26675
mp 26470 26590 26676
subst 6479 20 25899 26677 6733
mp 26454 26458 26678
mp 25868 26453 26679
mp 25804 25862 26680
mp 25798 3284 26681
intro 26682
gen 26683
mp 25793 25794 26684
intro 26685
dne 26686
mp 25774 3284 26687
intro 26688
gen 26689
mp 25767 25769 26690
intro 26691
dne 26692
intro 26693
intro 26694
intro 26695
gen 26696
gen 26697
gen 26698
gen 26699
mp 2371 25750 26700
intro 26701
* 1049 2325
* 2075 57
+ 26703 26704
= 26705 0
+ 2335 2075
= 26707 0
+ 2336 0
= 2337 26709
refl 2337
law 26711
subst 26710 2075 2075 19986 26712
= 26707 25850
= 0 2336
spec 3 2335 3284
refl 2336
law 26717
subst 26715 2336 2335 26716 26718
refl 26707
law 26720
subst 26714 2335 2336 26719 26721
subst 26708 2337 2337 26713 26722
subst 26708 2337 1596 3284 26723
+ 2335 26704
+ 2335 0
= 26725 26726
spec 59 2075 3284
refl 26725
law 26729
subst 26727 26704 2075 26728 26730
+ 0 26704
= 26705 26732
= 26703 1063
refl 26703
law 26735
subst 26734 2325 2327 3284 26736
refl 26705
law 26738
subst 26733 26703 2335 26737 26739
subst 26706 26725 26707 26731 26740
subst 26706 26707 1596 26724 26741
* 2075 18139
+ 26703 20004
= 26743 26744
* 2075 1075
* 1049 26216
+ 26747 20004
= 26746 26748
all 26749
spec 1081 2075 3284
spec 26750 1788 26751
spec 26745 57 26752
subst 26635 26705 1596 26742 26753
subst 26636 2042 2042 16837 26638
subst 26635 2339 1596 26754 26755
mp 2340 26702 26756
intro 26757
= 2337 0
* 1049 2333
+ 26760 6652
= 26761 0
= 26761 6827
= 26760 1063
refl 26760
law 26765
subst 26764 2333 1589 3284 26766
refl 26761
law 26768
subst 26763 26760 1592 26767 26769
subst 26762 6821 1596 6826 26770
subst 26762 1596 1596 6820 26771
+ 2336 16000
+ 26760 5
= 26773 26774
+ 2335 8
+ 26776 16000
+ 26760 11
= 26777 26778
all 26779
+ 26776 1053
+ 2327 20
* 1049 26782
+ 26783 11
= 26781 26784
all 26785
all 26786
spec 1061 2327 3284
spec 26787 1094 26788
spec 26780 1 26789
spec 26775 57 26790
subst 26759 26761 1596 26772 26791
= 2337 25850
subst 26793 2336 2336 26718 26712
subst 26759 2337 2337 26713 26794
subst 26759 2337 1596 26792 26795
mp 2338 26758 26796
intro 26797
= 2333 0
* 1049 2331
+ 26800 7178
= 26801 0
= 26801 7188
= 26800 1063
refl 26800
law 26805
subst 26804 2331 1585 3284 26806
refl 26801
law 26808
subst 26803 26800 1588 26807 26809
subst 26802 7181 1589 7187 26810
subst 26802 1589 1589 6876 26811
+ 2327 9703
+ 26800 5
= 26813 26814
+ 2326 8
+ 26816 9703
+ 26800 11
= 26817 26818
all 26819
+ 26816 1053
+ 2321 20
* 1049 26822
+ 26823 11
= 26821 26824
all 26825
all 26826
spec 1061 2321 3284
spec 26827 1088 26828
spec 26820 1 26829
spec 26815 1 26830
subst 26799 26801 1589 26812 26831
+ 2327 0
= 2333 26833
refl 2333
law 26835
subst 26834 1094 1094 14264 26836
= 2333 16061
refl 2327
law 26839
subst 26838 2327 2327 26840 26836
subst 26799 2333 2333 26837 26841
subst 26799 2333 1589 26832 26842
mp 2334 26798 26843
intro 26844
= 2331 0
* 1049 2329
+ 26847 1069
= 26848 0
= 26848 6902
= 26847 1063
refl 26847
law 26852
subst 26851 2329 2175 3284 26853
refl 26848
law 26855
subst 26850 26847 2178 26854 26856
subst 26849 7255 7233 7259 26857
subst 26849 7233 1585 7254 26858
+ 2321 9498
+ 26847 222
= 26860 26861
+ 2263 8
+ 26863 9498
+ 26847 11
= 26864 26865
all 26866
+ 26863 1053
+ 2159 20
* 1049 26869
+ 26870 11
= 26868 26871
all 26872
all 26873
spec 1061 2159 3284
spec 26874 1071 26875
spec 26867 57 26876
spec 26862 57 26877
subst 26846 26848 1585 26859 26878
+ 2321 0
= 2331 26880
refl 2331
law 26882
subst 26881 1088 1088 6327 26883
= 2331 9755
refl 2321
law 26886
subst 26885 2321 2321 26887 26883
subst 26846 2331 2331 26884 26888
subst 26846 2331 1585 26879 26889
mp 2332 26845 26890
intro 26891
= 2329 0
+ 24816 3487
= 26894 0
= 26894 6960
refl 26894
law 26897
subst 26896 24816 1575 24823 26898
subst 26895 7296 2175 7300 26899
subst 26895 2175 2175 7011 26900
+ 2159 6799
+ 24816 222
= 26902 26903
spec 24836 57 24845
spec 26904 1 26905
subst 26893 26894 2175 26901 26906
+ 2159 0
= 2329 26908
refl 2329
law 26910
subst 26909 1071 1071 4535 26911
= 2329 10175
subst 26913 2159 2159 26380 26911
subst 26893 2329 2329 26912 26914
subst 26893 2329 2175 26907 26915
mp 2330 26892 26916
intro 26917
= 2325 0
* 1049 2323
* 2075 1
+ 26920 26921
= 26922 0
= 2327 0
+ 2327 1
spec 3 2327 3284
= 26925 26833
refl 26925
law 26928
subst 26927 1 1 3709 26929
= 2327 2
= 0 2327
spec 3 2326 3284
subst 26932 2327 2326 26933 26840
subst 26931 2326 2327 26934 26840
subst 26924 26925 26925 26930 26935
subst 26924 26925 2327 26926 26936
+ 2326 26921
+ 2326 0
= 26938 26939
spec 52 2075 3284
refl 26938
law 26942
subst 26940 26921 1 26941 26943
+ 0 26921
= 26922 26945
= 26920 1063
refl 26920
law 26948
subst 26947 2323 2321 3284 26949
refl 26922
law 26951
subst 26946 26920 2326 26950 26952
subst 26923 26938 2327 26944 26953
subst 26923 2327 2327 26937 26954
* 2075 9666
+ 26920 20004
= 26956 26957
spec 26750 1099 26751
spec 26958 1 26959
subst 26919 26922 2327 26955 26960
= 2325 20004
refl 2325
law 26963
subst 26962 1788 1788 16822 26964
subst 26919 2325 2327 26961 26965
mp 2328 26918 26966
intro 26967
= 2323 0
* 1049 2312
+ 26970 26704
= 26971 0
+ 2146 2075
= 26973 0
= 2320 14936
refl 2320
law 26976
subst 26975 2075 2075 19986 26977
= 26973 25850
refl 26973
law 26980
subst 26979 2146 2147 15124 26981
subst 26974 2320 2320 26978 26982
subst 26974 2320 2321 3284 26983
+ 2146 26704
= 26985 15129
refl 26985
law 26987
subst 26986 26704 2075 26728 26988
= 26971 26732
= 26970 1063
refl 26970
law 26992
subst 26991 2312 1943 3284 26993
refl 26971
law 26995
subst 26990 26970 2146 26994 26996
subst 26972 26985 26973 26989 26997
subst 26972 26973 2321 26984 26998
* 2075 9703
+ 26970 20004
= 27000 27001
spec 26750 1088 26751
spec 27002 57 27003
subst 26969 26971 2321 26999 27004
= 2323 20004
refl 2323
law 27007
subst 27006 1099 1099 6342 27008
subst 26969 2323 2321 27005 27009
mp 2324 26968 27010
intro 27011
= 2320 0
* 1049 2318
+ 27014 6652
= 27015 0
= 0 2321
subst 27017 2321 2321 26887 26887
+ 2263 6652
+ 2263 0
= 27019 27020
refl 27019
law 27022
subst 27021 6652 57 6653 27023
= 27015 6827
= 27014 1063
refl 27014
law 27027
subst 27026 2318 2159 3284 27028
refl 27015
law 27030
subst 27025 27014 2263 27029 27031
subst 27016 27019 2321 27024 27032
subst 27016 2321 2321 27018 27033
+ 2147 16000
+ 27014 5
= 27035 27036
+ 14919 16000
+ 27014 11
= 27038 27039
all 27040
spec 14930 1094 14931
spec 27041 1 27042
spec 27037 57 27043
subst 27013 27015 2321 27034 27044
= 2320 25850
subst 27046 2147 2147 14943 26977
subst 27013 2320 2320 26978 27047
subst 27013 2320 2321 27045 27048
mp 2322 27012 27049
intro 27050
= 2318 0
* 1049 2316
+ 27053 3487
= 27054 0
= 0 2159
subst 27056 2159 2159 26380 26380
+ 2158 3487
= 27058 25020
refl 27058
law 27060
subst 27059 3487 57 3491 27061
= 27054 6960
= 27053 1063
refl 27053
law 27065
subst 27064 2316 2155 3284 27066
refl 27054
law 27068
subst 27063 27053 2158 27067 27069
subst 27055 27058 2159 27062 27070
subst 27055 2159 2159 27057 27071
+ 1943 9703
+ 27053 222
= 27073 27074
+ 14966 9703
+ 27053 11
= 27076 27077
all 27078
spec 14977 1088 14978
spec 27079 57 27080
spec 27075 1 27081
subst 27052 27054 2159 27072 27082
= 2318 14983
refl 2318
law 27085
subst 27084 1094 1094 14264 27086
= 2318 16061
subst 27088 1943 1943 11323 27086
subst 27052 2318 2318 27087 27089
subst 27052 2318 2159 27083 27090
mp 2319 27051 27091
intro 27092
= 2316 0
+ 22571 6652
= 27095 0
= 27095 6827
refl 27095
law 27098
subst 27097 22571 1564 22583 27099
subst 27096 25064 2155 25068 27100
subst 27096 2155 2155 25063 27101
spec 22591 57 22597
subst 27094 27095 2155 27102 27103
= 2316 8887
refl 2316
law 27106
subst 27105 1088 1088 6327 27107
= 2316 9755
subst 27109 1744 1744 11308 27107
subst 27094 2316 2316 27108 27110
subst 27094 2316 2155 27104 27111
mp 2317 27093 27112
intro 27113
= 2314 0
+ 7423 7178
= 27116 0
+ 1558 7178
= 27118 7430
refl 27118
law 27120
subst 27119 7178 1 7184 27121
= 27116 7188
refl 27116
law 27124
subst 27123 7423 1558 7437 27125
subst 27117 27118 1559 27122 27126
subst 27117 1559 1559 7429 27127
spec 15040 1 15046
subst 27115 27116 1559 27128 27129
= 2314 8356
refl 2314
law 27132
subst 27131 1071 1071 4535 27133
= 2314 10175
subst 27135 1736 1736 8904 27133
subst 27115 2314 2314 27134 27136
subst 27115 2314 1559 27130 27137
mp 2315 27114 27138
intro 27139
= 2312 0
* 1049 2298
+ 27142 26704
= 27143 0
+ 2308 2075
= 27145 0
+ 2309 0
= 2310 27147
refl 2310
law 27149
subst 27148 2075 2075 19986 27150
= 27145 25850
= 0 2309
spec 3 2308 3284
refl 2309
law 27155
subst 27153 2309 2308 27154 27156
refl 27145
law 27158
subst 27152 2308 2309 27157 27159
subst 27146 2310 2310 27151 27160
subst 27146 2310 1943 3284 27161
+ 2308 26704
+ 2308 0
= 27163 27164
refl 27163
law 27166
subst 27165 26704 2075 26728 27167
= 27143 26732
= 27142 1063
refl 27142
law 27171
subst 27170 2298 2300 3284 27172
refl 27143
law 27174
subst 27169 27142 2308 27173 27175
subst 27144 27163 27145 27168 27176
subst 27144 27145 1943 27162 27177
* 2075 9498
+ 27142 20004
= 27179 27180
spec 26750 1071 26751
spec 27181 57 27182
subst 27141 27143 1943 27178 27183
= 2312 20004
refl 2312
law 27186
subst 27185 1088 1088 6327 27187
subst 27141 2312 1943 27184 27188
mp 2313 27140 27189
intro 27190
= 2310 0
* 1049 2306
+ 27193 6652
= 27194 0
= 27194 6827
= 27193 1063
refl 27193
law 27198
subst 27197 2306 1744 3284 27199
refl 27194
law 27201
subst 27196 27193 1939 27200 27202
subst 27195 15934 1943 15938 27203
subst 27195 1943 1943 15163 27204
+ 2309 16000
+ 27193 5
= 27206 27207
+ 2308 8
+ 27209 16000
+ 27193 11
= 27210 27211
all 27212
+ 27209 1053
+ 2300 20
* 1049 27215
+ 27216 11
= 27214 27217
all 27218
all 27219
spec 1061 2300 3284
spec 27220 1094 27221
spec 27213 1 27222
spec 27208 57 27223
subst 27192 27194 1943 27205 27224
= 2310 25850
subst 27226 2309 2309 27156 27150
subst 27192 2310 2310 27151 27227
subst 27192 2310 1943 27225 27228
mp 2311 27191 27229
intro 27230
= 2306 0
* 1049 2304
+ 27233 7178
= 27234 0
= 27234 7188
= 27233 1063
refl 27233
law 27238
subst 27237 2304 1736 3284 27239
refl 27234
law 27241
subst 27236 27233 1743 27240 27242
subst 27235 15985 1744 15989 27243
subst 27235 1744 1744 15984 27244
+ 2300 9703
+ 27233 5
= 27246 27247
+ 2299 8
+ 27249 9703
+ 27233 11
= 27250 27251
all 27252
+ 27249 1053
+ 2075 20
* 1049 27255
+ 27256 11
= 27254 27257
all 27258
all 27259
spec 1061 2075 3284
spec 27260 1088 27261
spec 27253 1 27262
spec 27248 1 27263
subst 27232 27234 1744 27245 27264
+ 2300 0
= 2306 27266
refl 2306
law 27268
subst 27267 1094 1094 14264 27269
= 2306 16061
refl 2300
law 27272
subst 27271 2300 2300 27273 27269
subst 27232 2306 2306 27270 27274
subst 27232 2306 1744 27265 27275
mp 2307 27231 27276
intro 27277
= 2304 0
* 1049 2302
+ 27280 1069
= 27281 0
= 27281 6902
= 27280 1063
refl 27280
law 27285
subst 27284 2302 1110 3284 27286
refl 27281
law 27288
subst 27283 27280 1732 27287 27289
subst 27282 17914 17895 17918 27290
subst 27282 17895 1736 17913 27291
+ 2075 9498
+ 27280 222
= 27293 27294
+ 1784 8
+ 27296 9498
+ 27280 11
= 27297 27298
all 27299
+ 27296 1053
+ 1094 20
* 1049 27302
+ 27303 11
= 27301 27304
all 27305
all 27306
spec 1061 1094 3284
spec 27307 1071 27308
spec 27300 57 27309
spec 27295 57 27310
subst 27279 27281 1736 27292 27311
+ 2075 0
= 2304 27313
refl 2304
law 27315
subst 27314 1088 1088 6327 27316
= 2304 9755
subst 27318 2075 2075 19986 27316
subst 27279 2304 2304 27317 27319
subst 27279 2304 1736 27312 27320
mp 2305 27278 27321
intro 27322
= 2302 0
+ 25712 7178
= 27325 0
= 0 1110
subst 27327 1110 1110 11473 11473
+ 1109 7178
= 27329 7503
refl 27329
law 27331
subst 27330 7178 1 7184 27332
= 27325 7188
refl 27325
law 27335
subst 27334 25712 1109 25724 27336
subst 27326 27329 1110 27333 27337
subst 27326 1110 1110 27328 27338
+ 1094 6799
+ 25712 5
= 27340 27341
spec 25736 1 25737
spec 27342 1 27343
subst 27324 27325 1110 27339 27344
= 2302 6312
refl 2302
law 27347
subst 27346 1071 1071 4535 27348
= 2302 10175
subst 27350 1094 1094 14264 27348
subst 27324 2302 2302 27349 27351
subst 27324 2302 1110 27345 27352
mp 2303 27323 27353
intro 27354
= 2298 0
* 1049 26704
+ 27357 26921
= 27358 0
= 2300 0
+ 2300 1
spec 3 2300 3284
= 27361 27266
refl 27361
law 27364
subst 27363 1 1 3709 27365
= 2300 2
= 0 2300
spec 3 2299 3284
subst 27368 2300 2299 27369 27273
subst 27367 2299 2300 27370 27273
subst 27360 27361 27361 27366 27371
subst 27360 27361 2300 27362 27372
+ 2299 26921
+ 2299 0
= 27374 27375
refl 27374
law 27377
subst 27376 26921 1 26941 27378
= 27358 26945
= 27357 1063
refl 27357
law 27382
subst 27381 26704 2075 26728 27383
refl 27358
law 27385
subst 27380 27357 2299 27384 27386
subst 27359 27374 2300 27379 27387
subst 27359 2300 2300 27373 27388
* 2075 6799
+ 27357 20004
= 27390 27391
spec 26750 57 26751
spec 27392 1 27393
subst 27356 27358 2300 27389 27394
= 2298 20004
refl 2298
law 27397
subst 27396 1071 1071 4535 27398
subst 27356 2298 2300 27395 27399
mp 2301 27355 27400
intro 27401
+ 7061 1785
= 27403 0
+ 1 1094
* 1049 27405
+ 27406 3487
= 27407 0
subst 26256 2075 2075 19986 19986
+ 1784 3487
= 27410 16000
refl 27410
law 27412
subst 27411 3487 57 3491 27413
= 27407 6960
= 27406 1063
spec 6 1094 3284
refl 27406
law 27418
subst 27416 27405 1094 27417 27419
refl 27407
law 27421
subst 27415 27406 1784 27420 27422
subst 27408 27410 2075 27414 27423
subst 27408 2075 2075 27409 27424
+ 7061 16000
+ 27406 222
= 27426 27427
+ 7088 16000
+ 27406 11
= 27429 27430
all 27431
spec 7099 1094 7100
spec 27432 57 27433
spec 27428 1 27434
subst 27404 27407 2075 27425 27435
= 27403 7105
refl 27403
law 27438
subst 27437 1785 1785 14279 27439
subst 26609 57 7061 7126 26607
subst 26604 27403 27403 27440 27441
subst 26604 27403 2075 27436 27442
mp 2297 27402 27443
intro 27444
= 2294 0
* 1049 2292
+ 27447 6652
= 27448 0
= 27448 6827
= 27447 1063
refl 27447
law 27452
subst 27451 2292 1589 3284 27453
refl 27448
law 27455
subst 27450 27447 1592 27454 27456
subst 27449 6821 1596 6826 27457
subst 27449 1596 1596 6820 27458
+ 2278 0
+ 1788 27460
+ 27447 5
= 27461 27462
+ 8012 27460
+ 27447 11
= 27464 27465
all 27466
spec 8023 2273 8024
spec 27467 1 27468
spec 27463 57 27469
subst 27446 27448 1596 27459 27470
subst 26343 2284 2284 26425 26430
= 2294 26432
subst 27473 1788 1788 16822 26430
subst 27446 2294 2294 27472 27474
subst 27446 2294 1596 27471 27475
mp 2295 27445 27476
intro 27477
= 2292 0
* 1049 2290
+ 27480 1069
= 27481 0
= 27481 6902
= 27480 1063
refl 27480
law 27485
subst 27484 2290 2179 3284 27486
refl 27481
law 27488
subst 27483 27480 6869 27487 27489
subst 27482 6892 6870 6901 27490
subst 27482 6870 1589 6891 27491
+ 2269 0
+ 1099 27493
+ 27480 222
= 27494 27495
+ 8088 27493
+ 27480 11
= 27497 27498
all 27499
spec 8099 2264 8100
spec 27500 57 27501
spec 27496 57 27502
subst 27479 27481 1589 27492 27503
= 2292 8105
refl 2292
law 27506
subst 27505 2273 2273 26410 27507
+ 0 2273
= 2292 27509
subst 27510 1099 1099 6342 27507
subst 27479 2292 2292 27508 27511
subst 27479 2292 1589 27504 27512
mp 2293 27478 27513
intro 27514
= 2290 0
* 1049 2288
+ 27517 3487
= 27518 0
= 27518 6960
= 27517 1063
refl 27517
law 27522
subst 27521 2288 2175 3284 27523
refl 27518
law 27525
subst 27520 27517 2178 27524 27526
subst 27519 6954 2179 6959 27527
subst 27519 2179 2179 6953 27528
+ 1088 27020
+ 27517 222
= 27530 27531
+ 7522 27020
+ 27517 11
= 27533 27534
all 27535
spec 7533 2159 7534
spec 27536 57 27537
spec 27532 1 27538
subst 27516 27518 2179 27529 27539
= 2290 10055
refl 2290
law 27542
subst 27541 2264 2264 26395 27543
+ 0 2264
= 2290 27545
subst 27546 1088 1088 6327 27543
subst 27516 2290 2290 27544 27547
subst 27516 2290 2179 27540 27548
mp 2291 27515 27549
intro 27550
= 2288 0
+ 25380 6652
= 27553 0
= 27553 6827
refl 27553
law 27556
subst 27555 25380 1575 25387 27557
subst 27554 7012 2175 7017 27558
subst 27554 2175 2175 7011 27559
+ 1071 25020
+ 25380 5
= 27561 27562
spec 25399 1 25400
spec 27563 57 27564
subst 27552 27553 2175 27560 27565
= 2288 3777
refl 2288
law 27568
subst 27567 2159 2159 26380 27569
+ 0 2159
= 2288 27571
subst 27572 1071 1071 4535 27569
subst 27552 2288 2288 27570 27573
subst 27552 2288 2175 27566 27574
mp 2289 27551 27575
intro 27576
= 2286 0
+ 7061 2155
= 27579 0
+ 1 1559
* 1049 27581
+ 27582 1069
= 27583 0
= 27583 6902
= 27582 1063
spec 6 1559 3284
refl 27582
law 27588
subst 27586 27581 1559 27587 27589
refl 27583
law 27591
subst 27585 27582 1564 27590 27592
subst 27584 7370 7346 7375 27593
subst 27584 7346 1568 7369 27594
+ 7061 7371
+ 27582 222
= 27596 27597
+ 7088 7371
+ 27582 11
= 27599 27600
all 27601
spec 7099 1559 7100
spec 27602 57 27603
spec 27598 57 27604
subst 27580 27583 1568 27595 27605
= 27579 7105
refl 27579
law 27608
subst 27607 2155 2155 24290 27609
+ 0 2155
= 2286 27611
refl 2286
law 27613
subst 27612 57 7061 7126 27614
subst 27578 27579 27579 27610 27615
subst 27578 27579 1568 27606 27616
mp 2287 27577 27617
intro 27618
= 2283 0
+ 2279 7061
= 27621 0
+ 2273 1
* 1049 27623
+ 27624 6652
= 27625 0
= 0 2284
subst 27627 2284 2284 26425 26425
+ 2278 6652
= 27629 27460
refl 27629
law 27631
subst 27630 6652 57 6653 27632
= 27625 6827
= 27624 1063
spec 3 2273 3284
refl 27624
law 27637
subst 27635 27623 2273 27636 27638
refl 27625
law 27640
subst 27634 27624 2278 27639 27641
subst 27626 27629 2284 27633 27642
subst 27626 2284 2284 27628 27643
+ 2279 7573
+ 27624 5
= 27645 27646
+ 2278 8
+ 27648 7573
+ 27624 11
= 27649 27650
all 27651
+ 27648 1053
+ 2273 20
* 1049 27654
+ 27655 11
= 27653 27656
all 27657
all 27658
spec 1061 2273 3284
spec 27659 1 27660
spec 27652 1 27661
spec 27647 57 27662
subst 27622 27625 2284 27644 27663
subst 26346 57 7061 7126 26348
= 2283 1046
refl 2279
law 27667
subst 27666 2279 2279 27668 26348
subst 27620 2283 27621 27665 27669
subst 27620 27621 2284 27664 27670
mp 2285 27619 27671
intro 27672
= 2281 0
* 1049 2268
+ 27675 3784
= 27676 0
+ 2275 1071
= 27678 0
+ 2276 0
= 2277 27680
refl 2277
law 27682
subst 27681 1071 1071 4535 27683
= 27678 10175
= 0 2276
spec 3 2275 3284
refl 2276
law 27688
subst 27686 2276 2275 27687 27689
refl 27678
law 27691
subst 27685 2275 2276 27690 27692
subst 27679 2277 2277 27684 27693
subst 27679 2277 2279 3284 27694
+ 2275 3784
+ 2275 0
= 27696 27697
refl 27696
law 27699
subst 27698 3784 1071 3785 27700
= 27676 10193
= 27675 1063
refl 27675
law 27704
subst 27703 2268 2270 3284 27705
refl 27676
law 27707
subst 27702 27675 2275 27706 27708
subst 27677 27696 27678 27701 27709
subst 27677 27678 2279 27695 27710
* 1071 27493
+ 27675 3701
= 27712 27713
spec 7647 2264 7648
spec 27714 57 27715
subst 27674 27676 2279 27711 27716
subst 26352 2273 2273 26410 26415
subst 27674 2281 2279 27717 27718
mp 2282 27673 27719
intro 27720
= 2277 0
* 1049 2272
+ 27723 7178
= 27724 0
= 0 2279
subst 27726 2279 2279 27668 27668
+ 2278 7178
= 27728 27460
refl 27728
law 27730
subst 27729 7178 1 7184 27731
= 27724 7188
= 27723 1063
refl 27723
law 27735
subst 27734 2272 2273 3284 27736
refl 27724
law 27738
subst 27733 27723 2278 27737 27739
subst 27725 27728 2279 27732 27740
subst 27725 2279 2279 27727 27741
+ 2276 6799
+ 27723 5
= 27743 27744
+ 2275 8
+ 27746 6799
+ 27723 11
= 27747 27748
all 27749
+ 27746 1053
+ 2270 20
* 1049 27752
+ 27753 11
= 27751 27754
all 27755
all 27756
spec 1061 2270 3284
spec 27757 57 27758
spec 27750 1 27759
spec 27745 1 27760
subst 27722 27724 2279 27742 27761
= 2277 10175
subst 27763 2276 2276 27689 27683
subst 27722 2277 2277 27684 27764
subst 27722 2277 2279 27762 27765
mp 2280 27721 27766
intro 27767
= 2272 0
+ 2270 7061
= 27770 0
* 1049 26363
+ 27772 6652
= 27773 0
= 0 2273
subst 27775 2273 2273 26410 26410
+ 2269 6652
= 27777 27493
refl 27777
law 27779
subst 27778 6652 57 6653 27780
= 27773 6827
= 27772 1063
refl 27772
law 27784
subst 27783 26363 2264 26364 27785
refl 27773
law 27787
subst 27782 27772 2269 27786 27788
subst 27774 27777 2273 27781 27789
subst 27774 2273 2273 27776 27790
+ 2270 7573
+ 27772 5
= 27792 27793
+ 2269 8
+ 27795 7573
+ 27772 11
= 27796 27797
all 27798
+ 27795 1053
+ 2264 20
* 1049 27801
+ 27802 11
= 27800 27803
all 27804
all 27805
spec 1061 2264 3284
spec 27806 1 27807
spec 27799 1 27808
spec 27794 57 27809
subst 27771 27773 2273 27791 27810
subst 26355 57 7061 7126 26357
= 2272 1046
refl 2270
law 27814
subst 27813 2270 2270 27815 26357
subst 27769 2272 27770 27812 27816
subst 27769 27770 2273 27811 27817
mp 2274 27768 27818
intro 27819
= 2268 0
* 1049 2266
+ 27822 7605
= 27823 0
= 2270 0
+ 2270 1
spec 3 2270 3284
= 27826 26354
refl 27826
law 27829
subst 27828 1 1 3709 27830
= 2270 2
= 0 2270
spec 3 2269 3284
subst 27833 2270 2269 27834 27815
subst 27832 2269 2270 27835 27815
subst 27825 27826 27826 27831 27836
subst 27825 27826 2270 27827 27837
+ 2269 7605
= 27839 27493
refl 27839
law 27841
subst 27840 7605 1 7624 27842
= 27823 7628
= 27822 1063
refl 27822
law 27846
subst 27845 2266 2264 3284 27847
refl 27823
law 27849
subst 27844 27822 2269 27848 27850
subst 27824 27839 2270 27843 27851
subst 27824 2270 2270 27838 27852
* 1071 27020
+ 27822 3701
= 27854 27855
spec 7647 2159 7648
spec 27856 1 27857
subst 27821 27823 2270 27853 27858
subst 26361 2264 2264 26395 26400
subst 27821 2268 2270 27859 27860
mp 2271 27820 27861
intro 27862
= 2266 0
+ 25642 3784
= 27865 0
+ 2260 1071
= 27867 0
= 2262 24264
refl 2262
law 27870
subst 27869 1071 1071 4535 27871
= 27867 10175
refl 27867
law 27874
subst 27873 2260 2261 25655 27875
subst 27868 2262 2262 27872 27876
subst 27868 2262 2264 3284 27877
+ 2260 3784
= 27879 24965
refl 27879
law 27881
subst 27880 3784 1071 3785 27882
= 27865 10193
refl 27865
law 27885
subst 27884 25642 2260 25668 27886
subst 27866 27879 27867 27883 27887
subst 27866 27867 2264 27878 27888
spec 25676 57 25677
subst 27864 27865 2264 27889 27890
subst 26372 2159 2159 26380 26385
subst 27864 2266 2264 27891 27892
mp 2267 27863 27893
intro 27894
= 2262 0
* 1049 2258
+ 27897 7178
= 27898 0
= 0 2264
subst 27900 2264 2264 26395 26395
+ 2263 7178
= 27902 27020
refl 27902
law 27904
subst 27903 7178 1 7184 27905
= 27898 7188
= 27897 1063
refl 27897
law 27909
subst 27908 2258 2159 3284 27910
refl 27898
law 27912
subst 27907 27897 2263 27911 27913
subst 27899 27902 2264 27906 27914
subst 27899 2264 2264 27901 27915
+ 2261 6799
+ 27897 5
= 27917 27918
+ 24787 6799
+ 27897 11
= 27920 27921
all 27922
spec 24798 57 24799
spec 27923 1 27924
spec 27919 1 27925
subst 27896 27898 2264 27916 27926
= 2262 10175
subst 27928 2261 2261 25635 27871
subst 27896 2262 2262 27872 27929
subst 27896 2262 2264 27927 27930
mp 2265 27895 27931
intro 27932
= 2258 0
+ 2254 7061
= 27935 0
+ 2155 1
* 1049 27937
+ 27938 6652
= 27939 0
+ 2158 6652
= 27941 25020
refl 27941
law 27943
subst 27942 6652 57 6653 27944
= 27939 6827
= 27938 1063
spec 3 2155 3284
refl 27938
law 27949
subst 27947 27937 2155 27948 27950
refl 27939
law 27952
subst 27946 27938 2158 27951 27953
subst 27940 27941 2159 27945 27954
subst 27940 2159 2159 27057 27955
+ 2254 7573
+ 27938 5
= 27957 27958
+ 24832 7573
+ 27938 11
= 27960 27961
all 27962
spec 24843 1 24844
spec 27963 1 27964
spec 27959 57 27965
subst 27936 27939 2159 27956 27966
subst 26374 57 7061 7126 26376
= 2258 1046
subst 27969 2254 2254 24305 26376
subst 27934 2258 27935 27968 27970
subst 27934 27935 2159 27967 27971
mp 2259 27933 27972
intro 27973
= 2256 0
+ 23417 3784
= 27976 0
+ 2143 1071
= 27978 0
= 2253 19650
refl 2253
law 27981
subst 27980 1071 1071 4535 27982
= 27978 10175
refl 27978
law 27985
subst 27984 2143 2144 23421 27986
subst 27979 2253 2253 27983 27987
subst 27979 2253 2254 3284 27988
+ 2143 3784
= 27990 20448
refl 27990
law 27992
subst 27991 3784 1071 3785 27993
= 27976 10193
refl 27976
law 27996
subst 27995 23417 2143 23434 27997
subst 27977 27990 27978 27994 27998
subst 27977 27978 2254 27989 27999
spec 23442 57 23443
subst 27975 27976 2254 28000 28001
subst 24282 2155 2155 24290 24295
subst 27975 2256 2254 28002 28003
mp 2257 27974 28004
intro 28005
= 2253 0
* 1049 2154
+ 28008 7178
= 28009 0
= 28009 7188
= 28008 1063
refl 28008
law 28013
subst 28012 2154 2155 3284 28014
refl 28009
law 28016
subst 28011 28008 2158 28015 28017
subst 28010 25019 2254 25024 28018
subst 28010 2254 2254 25018 28019
+ 2144 6799
+ 28008 5
= 28021 28022
+ 20265 6799
+ 28008 11
= 28024 28025
all 28026
spec 20276 57 20277
spec 28027 1 28028
spec 28023 1 28029
subst 28007 28009 2254 28020 28030
= 2253 10175
subst 28032 2144 2144 19706 27982
subst 28007 2253 2253 27983 28033
subst 28007 2253 2254 28031 28034
mp 2255 28006 28035
intro 28036
= 2251 0
* 1049 1557
+ 28039 7605
= 28040 0
spec 3 1564 3284
subst 20504 1565 1564 28042 19691
subst 19666 1564 1565 28043 19691
subst 19658 19659 19659 19665 28044
subst 19658 19659 1565 19660 28045
+ 1564 7605
= 28047 7371
refl 28047
law 28049
subst 28048 7605 1 7624 28050
= 28040 7628
= 28039 1063
refl 28039
law 28054
subst 28053 1557 1559 3284 28055
refl 28040
law 28057
subst 28052 28039 1564 28056 28058
subst 28041 28047 1565 28051 28059
subst 28041 1565 1565 28046 28060
* 1071 7430
+ 28039 3701
= 28062 28063
spec 7647 1553 7648
spec 28064 1 28065
subst 28038 28040 1565 28061 28066
subst 19668 1559 1559 7428 19681
subst 28038 2251 1565 28067 28068
mp 2252 28037 28069
intro 28070
= 2249 0
+ 2075 7061
= 28073 0
* 1049 14256
+ 28075 1069
= 28076 0
+ 1784 1049
= 28078 0
* 1049 1098
+ 28080 1
= 28081 0
= 1788 9666
subst 28083 1 1 3709 16822
= 28081 2
= 28080 1063
refl 28080
law 28087
subst 28086 1098 1099 3284 28088
refl 28081
law 28090
subst 28085 28080 1787 28089 28091
subst 28082 1788 1788 28084 28092
subst 28082 1788 1788 21163 28093
spec 1067 1094 3284
subst 28079 28081 1788 28094 28095
+ 1784 1069
= 28097 16000
refl 28097
law 28099
subst 28098 1069 1049 6898 28100
= 28076 6902
= 28075 1063
refl 28075
law 28104
subst 28103 14256 1094 14257 28105
refl 28076
law 28107
subst 28102 28075 1784 28106 28108
subst 28077 28097 28078 28101 28109
subst 28077 28078 1788 28096 28110
+ 2075 7573
+ 28075 222
= 28112 28113
+ 27296 7573
+ 28075 11
= 28115 28116
all 28117
spec 27307 1 27308
spec 28118 57 28119
spec 28114 57 28120
subst 28074 28076 1788 28111 28121
= 2249 27313
refl 2249
law 28124
subst 28123 57 7061 7126 28125
= 2249 1046
subst 28127 2075 2075 19986 28125
subst 28072 2249 28073 28126 28128
subst 28072 28073 1788 28122 28129
mp 2250 28071 28130
intro 28131
= 2247 0
* 1049 1092
+ 28134 6652
= 28135 0
+ 1784 6652
= 28137 16000
refl 28137
law 28139
subst 28138 6652 57 6653 28140
= 28135 6827
= 28134 1063
refl 28134
law 28144
subst 28143 1092 1094 3284 28145
refl 28135
law 28147
subst 28142 28134 1784 28146 28148
subst 28136 28137 2075 28141 28149
subst 28136 2075 2075 27409 28150
+ 1155 9498
+ 28134 5
= 28152 28153
+ 10649 9498
+ 28134 11
= 28155 28156
all 28157
spec 10660 1071 10661
spec 28158 1 28159
spec 28154 57 28160
subst 28133 28135 2075 28151 28161
subst 26258 1088 1088 6327 26260
= 2247 9755
subst 28164 1155 1155 8994 26260
subst 28133 2247 2247 28163 28165
subst 28133 2247 2075 28162 28166
mp 2248 28132 28167
intro 28168
* 26205 118
s 28170
= 10 28171
imp 28172 95
all 28173
imp 28174 95
* 0 28171
+ 28176 8
= 133 28177
imp 28178 95
all 28179
imp 28180 95
imp 28181 95
imp 28175 28182
imp 28183 95
imp 28184 95
all 28185
* 1992 118
spec 5337 28187 5350
+ 17207 0
= 28189 20
imp 28190 95
all 28191
imp 28192 95
* 1 261
+ 28194 17207
+ 28195 0
= 28196 20
imp 28197 95
all 28198
imp 28199 95
= 28189 28195
imp 28201 95
all 28202
imp 28203 95
* 1 598
+ 28205 17209
= 25908 28206
imp 28207 95
all 28208
imp 28209 95
+ 28206 0
= 28211 8
imp 28212 95
all 28213
imp 28214 95
imp 28215 25966
imp 28210 28216
all 25976
* 1 133
+ 28219 2217
spec 131 2217 3284
spec 28218 28220 28221
spec 28217 8 28222
= 2217 28220
= 17207 0
imp 28225 25966
spec 116 2217 3284
spec 28226 28220 28227
+ 1 1992
* 28229 133
* 28229 0
+ 54 17230
= 28231 28232
+ 1 8
* 28234 0
+ 54 65
= 28235 28236
all 28237
spec 86 1 3284
spec 28238 1992 28239
spec 28233 133 28240
* 0 261
= 17207 28242
= 0 28229
= 28229 0
spec 6 1992 3284
= 28229 5
refl 28229
law 28248
subst 28247 1992 1992 6218 28249
= 28229 8034
subst 28251 1 1 3709 28249
subst 28245 28229 28229 28250 28252
subst 28245 28229 1992 28246 28253
subst 28244 28229 1992 28254 28249
subst 6208 1992 28229 28255 6218
refl 2217
law 28257
subst 28243 1992 28229 28256 28258
subst 28225 28230 28220 28241 28259
mp 28224 28228 28260
mp 28204 28223 28261
+ 8 17207
+ 28263 0
= 28264 20
imp 28265 95
all 28266
imp 28267 95
= 28196 28263
imp 28269 95
all 28270
imp 28271 95
+ 20 17209
= 28211 28273
imp 28274 95
all 28275
imp 28276 95
+ 28273 0
= 28278 8
imp 28279 95
all 28280
imp 28281 95
imp 28282 28215
imp 28277 28283
* 1 605
+ 28285 25809
+ 28286 0
= 28287 20
imp 28288 95
all 28289
imp 28290 95
= 28287 8
imp 28292 95
all 28293
imp 28294 95
imp 114 28295
imp 28291 28296
all 28297
+ 0 2217
spec 131 28220 3284
spec 28298 28299 28300
spec 28284 8 28301
= 28189 17207
imp 28303 95
all 28304
imp 28305 95
+ 28194 0
= 28307 8
imp 28308 95
all 28309
imp 28310 95
+ 28205 0
= 28312 20
imp 28313 95
all 28314
imp 28315 95
= 28211 21
imp 28317 95
all 28318
imp 28319 95
imp 25966 28320
imp 28316 28321
+ 28285 0
= 28323 118
imp 28324 95
all 28325
imp 28326 95
+ 28285 20
+ 28328 0
= 28329 141
imp 28330 95
all 28331
imp 28332 95
imp 114 28333
imp 28327 28334
all 28335
* 1 776
+ 28337 0
= 28338 118
imp 28339 95
all 28340
imp 28341 95
+ 28337 20
+ 28343 0
= 28344 141
imp 28345 95
all 28346
imp 28347 95
imp 114 28348
imp 28342 28349
all 28350
all 28351
spec 150 28219 3284
spec 28352 0 28353
spec 28336 2217 28354
spec 28322 2217 28355
= 28307 1
imp 28357 95
all 28358
imp 28359 95
= 28312 1
imp 28361 95
all 28362
imp 28363 95
= 28312 8
imp 28365 95
all 28366
imp 28367 95
imp 103 28368
imp 28364 28369
= 28323 20
imp 28371 95
all 28372
imp 28373 95
= 28323 8
imp 28375 95
all 28376
imp 28377 95
imp 114 28378
imp 28374 28379
all 28380
spec 131 28219 3284
spec 28381 1 28382
spec 28370 0 28383
= 28219 1
= 28194 0
imp 28386 28368
spec 116 28219 3284
spec 28387 1 28388
spec 55 133 3284
mp 28385 28389 28390
mp 28360 28384 28391
= 5 20
imp 28393 95
all 28394
imp 28395 95
imp 114 103
imp 28396 28397
all 28398
spec 131 1 3284
spec 28399 0 28400
spec 28398 0 28401
mp 103 28402 4007
= 0 0
spec 116 0 3284
spec 115 0 28405
refl 0
law 28407
mp 28404 28406 28408
mp 98 28403 28409
mp 103 28392 28410
mp 28311 28356 28411
spec 98 2217 3284
mp 28306 28412 28413
mp 28272 28302 28414
= 28299 8
= 28263 0
imp 28417 28282
spec 116 28299 3284
spec 28418 8 28419
= 222 17207
imp 28421 95
all 28422
imp 28423 95
* 17207 0
= 28425 4048
imp 28426 95
all 28427
imp 28428 95
imp 28429 95
imp 28424 28430
imp 28431 95
= 8 28299
imp 28432 28433
imp 28432 95
imp 28435 110
imp 28436 95
imp 28434 28437
s 26205
* 28439 118
s 28440
= 175 28441
imp 28442 95
all 28443
imp 28444 95
* 0 28441
+ 28446 20
= 133 28447
imp 28448 95
all 28449
imp 28450 95
imp 28451 95
imp 28445 28452
imp 28453 95
+ 26205 0
= 28455 4048
imp 28456 95
all 28457
imp 28458 95
= 26085 4114
imp 28460 95
all 28461
imp 28462 95
* 25775 133
s 28464
= 175 28465
imp 28466 95
all 28467
imp 28468 95
* 0 28465
+ 28470 20
= 261 28471
imp 28472 95
all 28473
imp 28474 95
imp 28475 95
imp 28469 28476
imp 28477 95
= 222 17209
imp 28479 95
all 28480
imp 28481 95
* 17209 0
= 28483 4114
imp 28484 95
all 28485
imp 28486 95
imp 28487 95
imp 28482 28488
imp 28489 95
= 0 28263
imp 28490 28491
imp 28490 95
imp 28493 1017
imp 28494 95
imp 28492 28495
imp 28496 95
imp 25791 28497
imp 28478 28498
imp 28463 28499
= 26090 2193
imp 28501 95
all 28502
imp 28503 95
* 25991 261
s 28505
= 175 28506
imp 28507 95
all 28508
imp 28509 95
* 0 28506
+ 28511 20
= 598 28512
imp 28513 95
all 28514
imp 28515 95
imp 28516 95
imp 28510 28517
imp 28518 95
= 222 25809
imp 28520 95
all 28521
imp 28522 95
* 25809 0
= 28524 2193
imp 28525 95
all 28526
imp 28527 95
imp 28528 95
imp 28523 28529
imp 28530 95
+ 8 17209
= 0 28532
imp 28531 28533
imp 28531 95
imp 28535 1017
imp 28536 95
imp 28534 28537
imp 28538 95
imp 26007 28539
imp 28519 28540
imp 28504 28541
all 28542
imp 4641 4041
imp 4626 28544
imp 4028 28545
all 28546
all 28547
spec 28548 2217 3284
spec 28543 0 28549
spec 28500 8 28550
= 26211 1596
imp 28552 95
all 28553
imp 28554 95
= 26085 3972
imp 28556 95
all 28557
imp 28558 95
imp 4412 28559
imp 4407 28560
imp 28555 28561
= 26226 3972
imp 28563 95
all 28564
imp 28565 95
imp 114 28566
imp 260 28567
imp 28555 28568
all 28569
spec 26247 1596 26248
spec 28570 133 28571
spec 28562 133 28572
+ 26210 2102
= 28574 1596
spec 28553 2102 3284
= 28574 0
= 2112 8962
= 2102 0
+ 2099 0
= 2101 28580
refl 2101
law 28582
subst 28581 57 57 3695 28583
= 2102 1046
= 2098 0
= 2097 3701
= 2095 0
+ 2095 1
spec 3 2095 3284
+ 2095 0
= 28589 28591
refl 28589
law 28593
subst 28592 1 1 3709 28594
= 2095 2
= 2094 0
= 2093 3701
= 2091 0
+ 2091 1
spec 3 2091 3284
+ 2091 0
= 28600 28602
refl 28600
law 28604
subst 28603 1 1 3709 28605
= 2091 2
= 2090 0
= 2089 3701
= 1576 0
+ 1576 1
spec 3 1576 3284
+ 1576 0
= 28611 28613
refl 28611
law 28615
subst 28614 1 1 3709 28616
= 1576 2
= 1575 0
= 2087 3701
= 1568 0
+ 1568 1
spec 3 1568 3284
= 28622 3739
refl 28622
law 28625
subst 28624 1 1 3709 28626
= 1568 2
subst 28628 1567 1568 3855 7353
subst 28621 28622 28622 28627 28629
subst 28621 28622 1568 28623 28630
refl 2087
law 28632
subst 28620 1568 1568 28631 28633
* 0 1568
= 1575 28635
refl 1575
law 28637
subst 28636 1049 1071 3284 28638
subst 28619 2087 2087 28634 28639
subst 28619 2087 1576 3284 28640
refl 1576
law 28642
subst 28618 1575 1576 28641 28643
subst 28610 28611 28611 28617 28644
subst 28610 28611 1576 28612 28645
refl 2089
law 28647
subst 28609 1576 1576 28646 28648
* 0 1576
= 2090 28650
refl 2090
law 28652
subst 28651 1049 1071 3284 28653
subst 28608 2089 2089 28649 28654
subst 28608 2089 2091 3284 28655
refl 2091
law 28657
subst 28607 2090 2091 28656 28658
subst 28599 28600 28600 28606 28659
subst 28599 28600 2091 28601 28660
refl 2093
law 28662
subst 28598 2091 2091 28661 28663
* 0 2091
= 2094 28665
refl 2094
law 28667
subst 28666 1049 1071 3284 28668
subst 28597 2093 2093 28664 28669
subst 28597 2093 2095 3284 28670
refl 2095
law 28672
subst 28596 2094 2095 28671 28673
subst 28588 28589 28589 28595 28674
subst 28588 28589 2095 28590 28675
refl 2097
law 28677
subst 28587 2095 2095 28676 28678
* 0 2095
= 2098 28680
refl 2098
law 28682
subst 28681 1049 1071 3284 28683
subst 28586 2097 2097 28679 28684
subst 28586 2097 2099 3284 28685
refl 2102
law 28687
subst 28585 2098 2099 28686 28688
subst 28579 2101 2101 28584 28689
subst 28579 2101 2102 3284 28690
refl 2112
law 28692
subst 28578 2102 2102 28691 28693
+ 0 2102
= 28574 28695
refl 28574
law 28697
subst 28696 26210 1155 26270 28698
subst 28577 2112 2112 28694 28699
subst 28577 2112 1596 3284 28700
subst 28577 1596 1596 3921 28701
mp 28575 28576 28702
intro 28703
mp 28555 28573 28704
mp 4397 28705 3284
mp 4393 28706 4577
mp 28459 28551 28707
mp 28184 28708 3284
mp 28454 28709 3284
mp 28434 3284 3284
intro 28711
intro 28712
mp 28438 28710 28713
intro 28714
dne 28715
= 222 1992
imp 28717 95
all 28718
imp 28719 95
* 1992 8
= 222 28721
imp 28722 95
all 28723
imp 28724 95
imp 331 28725
imp 28720 28726
spec 338 1992 3284
spec 28727 133 28728
spec 28718 1553 3284
= 2114 0
subst 18886 1992 1992 6218 6215
= 2114 222
refl 2114
law 28734
subst 28733 1553 1553 3830 28735
= 2114 13599
subst 28737 57 57 6658 28735
subst 28731 2114 2114 28736 28738
subst 28731 2114 1992 3284 28739
subst 28731 1992 1992 28732 28740
mp 2115 28730 28741
intro 28742
mp 28720 28729 28743
mp 4397 28744 3284
mp 28424 3284 28745
* 2217 2012
= 28747 3221
spec 28427 2012 3284
* 17207 2012
= 28750 0
* 133 2012
* 1992 28752
* 261 2012
* 1992 28754
= 28755 0
* 1992 2457
* 1992 14179
= 28758 0
* 2191 133
* 2191 261
= 28761 28242
= 2191 0
= 2191 17230
refl 2191
law 28765
subst 28764 2012 2012 14317 28766
* 0 2012
= 2191 28768
subst 28769 1992 1992 6218 28766
subst 28763 2191 2191 28767 28770
subst 28763 2191 1596 3284 28771
subst 28763 1596 1596 3921 28772
refl 28760
law 28774
subst 28762 2191 1596 28773 28775
= 0 28761
* 2191 0
* 1992 16283
= 28778 28779
* 28721 0
* 1992 65
= 28781 28782
all 28783
spec 92 1992 3284
spec 28784 2012 28785
spec 28780 133 28786
subst 28777 28760 28757 28787 28775
subst 28759 28760 3221 28776 28788
= 28755 17230
* 261 0
= 28791 28242
spec 72 133 3284
spec 28792 2012 28793
refl 28753
law 28795
subst 28790 28752 2457 28794 28796
subst 28756 28757 3221 28789 28797
* 1992 28791
= 28425 28799
spec 28784 133 28785
spec 28800 2012 28801
subst 28751 28753 3221 28798 28802
mp 28748 28749 28803
intro 28804
mp 28429 28746 28805
intro 28806
mp 28432 28716 28807
refl 8
law 28809
subst 6555 8 28299 28808 28810
mp 28416 28420 28811
mp 28268 28415 28812
mp 28200 28262 28813
mp 28193 3284 28814
intro 28815
gen 28816
mp 28186 28188 28817
intro 28818
dne 28819
intro 28820
intro 28821
intro 28822
gen 28823
gen 28824
gen 28825
gen 28826
mp 2246 28169 28827
intro 28828
* 1049 2172
* 1992 57
+ 28830 28831
= 28832 0
+ 2187 1992
= 28834 0
+ 2188 0
= 2189 28836
refl 2189
law 28838
subst 28837 1992 1992 6215 28839
= 28834 8034
= 0 2188
spec 3 2187 3284
refl 2188
law 28844
subst 28842 2188 2187 28843 28845
refl 28834
law 28847
subst 28841 2187 2188 28846 28848
subst 28835 2189 2189 28840 28849
subst 28835 2189 1596 3284 28850
+ 2187 28831
+ 2187 0
= 28852 28853
spec 59 1992 3284
refl 28852
law 28856
subst 28854 28831 1992 28855 28857
+ 0 28831
= 28832 28859
= 28830 1063
refl 28830
law 28862
subst 28861 2172 2170 3284 28863
refl 28832
law 28865
subst 28860 28830 2187 28864 28866
subst 28833 28852 28834 28858 28867
subst 28833 28834 1596 28851 28868
* 1992 7856
+ 28830 17230
= 28870 28871
* 1992 1075
* 1049 28721
+ 28874 17230
= 28873 28875
all 28876
spec 1081 1992 3284
spec 28877 2001 28878
spec 28872 57 28879
subst 28763 28832 1596 28869 28880
subst 28764 2012 2012 14314 28766
subst 28763 2191 1596 28881 28882
mp 2192 28829 28883
intro 28884
= 2189 0
* 1049 2185
+ 28887 6652
= 28888 0
= 28888 6827
= 28887 1063
refl 28887
law 28892
subst 28891 2185 1589 3284 28893
refl 28888
law 28895
subst 28890 28887 1592 28894 28896
subst 28889 6821 1596 6826 28897
subst 28889 1596 1596 6820 28898
+ 2188 8008
+ 28887 5
= 28900 28901
+ 2187 8
+ 28903 8008
+ 28887 11
= 28904 28905
all 28906
+ 28903 1053
+ 2170 20
* 1049 28909
+ 28910 11
= 28908 28911
all 28912
all 28913
spec 1061 2170 3284
spec 28914 1149 28915
spec 28907 1 28916
spec 28902 57 28917
subst 28886 28888 1596 28899 28918
= 2189 8034
subst 28920 2188 2188 28845 28839
subst 28886 2189 2189 28840 28921
subst 28886 2189 1596 28919 28922
mp 2190 28885 28923
intro 28924
= 2185 0
* 1049 2177
+ 28927 1069
= 28928 0
= 28928 6902
= 28927 1063
refl 28927
law 28932
subst 28931 2177 2179 3284 28933
refl 28928
law 28935
subst 28930 28927 6869 28934 28936
subst 28929 6892 6870 6901 28937
subst 28929 6870 1589 6891 28938
+ 2170 8084
+ 28927 222
= 28940 28941
+ 2094 8
+ 28943 8084
+ 28927 11
= 28944 28945
all 28946
+ 28943 1053
+ 2091 20
* 1049 28949
+ 28950 11
= 28948 28951
all 28952
all 28953
spec 1061 2091 3284
spec 28954 1102 28955
spec 28947 57 28956
spec 28942 57 28957
subst 28926 28928 1589 28939 28958
+ 2170 0
= 2185 28960
refl 2185
law 28962
subst 28961 1149 1149 3812 28963
= 2185 8110
refl 2170
law 28966
subst 28965 2170 2170 28967 28963
subst 28926 2185 2185 28964 28968
subst 28926 2185 1589 28959 28969
mp 2186 28925 28970
intro 28971
= 2183 0
+ 2179 7061
= 28974 0
+ 2175 1
* 1049 28976
+ 28977 1069
= 28978 0
= 28978 6902
= 28977 1063
spec 3 2175 3284
refl 28977
law 28983
subst 28981 28976 2175 28982 28984
refl 28978
law 28986
subst 28980 28977 2178 28985 28987
subst 28979 7255 7233 7259 28988
subst 28979 7233 1585 7254 28989
+ 2179 7573
+ 28977 222
= 28991 28992
+ 2178 8
+ 28994 7573
+ 28977 11
= 28995 28996
all 28997
+ 28994 1053
+ 2175 20
* 1049 29000
+ 29001 11
= 28999 29002
all 29003
all 29004
spec 1061 2175 3284
spec 29005 1 29006
spec 28998 57 29007
spec 28993 57 29008
subst 28975 28978 1585 28990 29009
+ 2179 0
= 2183 29011
refl 2183
law 29013
subst 29012 57 7061 7126 29014
= 2183 1046
subst 29016 2179 2179 6952 29014
subst 28973 2183 28974 29015 29017
subst 28973 28974 1585 29010 29018
mp 2184 28972 29019
intro 29020
= 2181 0
+ 2175 7061
= 29023 0
* 1049 28622
+ 29025 1069
= 29026 0
= 29026 6902
= 29025 1063
refl 29025
law 29030
subst 29029 28622 1568 28623 29031
refl 29026
law 29033
subst 29028 29025 1575 29032 29034
subst 29027 12804 12782 12808 29035
subst 29027 12782 1579 12803 29036
+ 2175 7573
+ 29025 222
= 29038 29039
+ 1575 8
+ 29041 7573
+ 29025 11
= 29042 29043
all 29044
+ 29041 1053
+ 1568 20
* 1049 29047
+ 29048 11
= 29046 29049
all 29050
all 29051
spec 1061 1568 3284
spec 29052 1 29053
spec 29045 57 29054
spec 29040 57 29055
subst 29024 29026 1579 29037 29056
+ 2175 0
= 2181 29058
refl 2181
law 29060
subst 29059 57 7061 7126 29061
= 2181 1046
subst 29063 2175 2175 7010 29061
subst 29022 2181 29023 29062 29064
subst 29022 29023 1579 29057 29065
mp 2182 29021 29066
intro 29067
= 2177 0
* 1049 2174
+ 29070 6652
= 29071 0
= 29071 6827
= 29070 1063
refl 29070
law 29075
subst 29074 2174 2175 3284 29076
refl 29071
law 29078
subst 29073 29070 2178 29077 29079
subst 29072 12007 2179 12011 29080
subst 29072 2179 2179 6953 29081
+ 2091 6799
+ 29070 5
= 29083 29084
+ 2090 8
+ 29086 6799
+ 29070 11
= 29087 29088
all 29089
+ 29086 1053
+ 1576 20
* 1049 29092
+ 29093 11
= 29091 29094
all 29095
all 29096
spec 1061 1576 3284
spec 29097 57 29098
spec 29090 1 29099
spec 29085 57 29100
subst 29069 29071 2179 29082 29101
= 2177 28602
refl 2177
law 29104
subst 29103 1102 1102 3797 29105
= 2177 15053
subst 29107 2091 2091 28658 29105
subst 29069 2177 2177 29106 29108
subst 29069 2177 2179 29102 29109
mp 2180 29068 29110
intro 29111
= 2174 0
+ 1576 7061
= 29114 0
+ 29025 6652
= 29116 0
= 29116 6827
refl 29116
law 29119
subst 29118 29025 1575 29032 29120
subst 29117 7012 2175 7017 29121
subst 29117 2175 2175 7011 29122
+ 1576 7573
+ 29025 5
= 29124 29125
spec 29045 1 29054
spec 29126 57 29127
subst 29115 29116 2175 29123 29128
= 2174 28613
refl 2174
law 29131
subst 29130 57 7061 7126 29132
= 2174 1046
subst 29134 1576 1576 28643 29132
subst 29113 2174 29114 29133 29135
subst 29113 29114 2175 29129 29136
mp 2176 29112 29137
intro 29138
= 2172 0
* 1049 2152
+ 29141 28831
= 29142 0
+ 2167 1992
= 29144 0
= 2169 20187
refl 2169
law 29147
subst 29146 1992 1992 6215 29148
= 29144 8034
refl 29144
law 29151
subst 29150 2167 2168 20307 29152
subst 29145 2169 2169 29149 29153
subst 29145 2169 2170 3284 29154
+ 2167 28831
= 29156 20312
refl 29156
law 29158
subst 29157 28831 1992 28855 29159
= 29142 28859
= 29141 1063
refl 29141
law 29163
subst 29162 2152 2150 3284 29164
refl 29142
law 29166
subst 29161 29141 2167 29165 29167
subst 29143 29156 29144 29160 29168
subst 29143 29144 2170 29155 29169
* 1992 7932
+ 29141 17230
= 29171 29172
spec 28877 1992 28878
spec 29173 57 29174
subst 29140 29142 2170 29170 29175
= 2172 17230
refl 2172
law 29178
subst 29177 2001 2001 6230 29179
subst 29140 2172 2170 29176 29180
mp 2173 29139 29181
intro 29182
= 2169 0
* 1049 2165
+ 29185 6652
= 29186 0
= 0 2170
subst 29188 2170 2170 28967 28967
+ 2094 6652
+ 2094 0
= 29190 29191
refl 29190
law 29193
subst 29192 6652 57 6653 29194
= 29186 6827
= 29185 1063
refl 29185
law 29198
subst 29197 2165 2091 3284 29199
refl 29186
law 29201
subst 29196 29185 2094 29200 29202
subst 29187 29190 2170 29195 29203
subst 29187 2170 2170 29189 29204
+ 2168 8008
+ 29185 5
= 29206 29207
+ 20170 8008
+ 29185 11
= 29209 29210
all 29211
spec 20181 1149 20182
spec 29212 1 29213
spec 29208 57 29214
subst 29184 29186 2170 29205 29215
= 2169 8034
subst 29217 2168 2168 20195 29148
subst 29184 2169 2169 29149 29218
subst 29184 2169 2170 29216 29219
mp 2171 29183 29220
intro 29221
= 2165 0
* 1049 2157
+ 29224 1069
= 29225 0
+ 2263 1049
= 29227 0
* 1049 2163
+ 29229 1
= 29230 0
= 0 2091
subst 29232 2091 2091 28658 28658
+ 2090 0
= 2091 29234
subst 29235 1 1 3709 28658
= 29230 2
= 29229 1063
refl 29229
law 29239
subst 29238 2163 1576 3284 29240
refl 29230
law 29242
subst 29237 29229 2090 29241 29243
subst 29231 2091 2091 29236 29244
subst 29231 2091 2091 29233 29245
spec 1067 2159 3284
subst 29228 29230 2091 29246 29247
+ 2263 1069
= 29249 27020
refl 29249
law 29251
subst 29250 1069 1049 6898 29252
= 29225 6902
= 29224 1063
refl 29224
law 29256
subst 29255 2157 2159 3284 29257
refl 29225
law 29259
subst 29254 29224 2263 29258 29260
subst 29226 29249 29227 29253 29261
subst 29226 29227 2091 29248 29262
+ 2150 8084
+ 29224 222
= 29264 29265
+ 20218 8084
+ 29224 11
= 29267 29268
all 29269
spec 20229 1102 20230
spec 29270 57 29271
spec 29266 57 29272
subst 29223 29225 2091 29263 29273
= 2165 20235
refl 2165
law 29276
subst 29275 1149 1149 3812 29277
= 2165 8110
subst 29279 2150 2150 20242 29277
subst 29223 2165 2165 29278 29280
subst 29223 2165 2091 29274 29281
mp 2166 29222 29282
intro 29283
= 2163 0
+ 2159 7061
= 29286 0
+ 27938 1069
= 29288 0
+ 2158 1049
= 29290 0
+ 24816 1
= 29292 0
= 0 1576
subst 29294 1576 1576 28643 28643
= 1576 7013
subst 29296 1 1 3709 28643
= 29292 2
refl 29292
law 29299
subst 29298 24816 1575 24823 29300
subst 29293 1576 1576 29297 29301
subst 29293 1576 1576 29295 29302
spec 1067 2155 3284
subst 29291 29292 1576 29303 29304
+ 2158 1069
= 29306 25020
refl 29306
law 29308
subst 29307 1069 1049 6898 29309
= 29288 6902
refl 29288
law 29312
subst 29311 27938 2158 27951 29313
subst 29289 29306 29290 29310 29314
subst 29289 29290 1576 29305 29315
+ 2159 7573
+ 27938 222
= 29317 29318
spec 27963 57 27964
spec 29319 57 29320
subst 29287 29288 1576 29316 29321
= 2163 26908
refl 2163
law 29324
subst 29323 57 7061 7126 29325
= 2163 1046
subst 29327 2159 2159 26380 29325
subst 29285 2163 29286 29326 29328
subst 29285 29286 1576 29322 29329
mp 2164 29284 29330
intro 29331
= 2161 0
+ 2155 7061
= 29334 0
* 1049 19670
+ 29336 1069
= 29337 0
= 29337 6902
= 29336 1063
refl 29336
law 29341
subst 29340 19670 1559 19671 29342
refl 29337
law 29344
subst 29339 29336 1564 29343 29345
subst 29338 7370 7346 7375 29346
subst 29338 7346 1568 7369 29347
+ 2155 7573
+ 29336 222
= 29349 29350
+ 1564 8
+ 29352 7573
+ 29336 11
= 29353 29354
all 29355
+ 29352 1053
+ 1559 20
* 1049 29358
+ 29359 11
= 29357 29360
all 29361
all 29362
spec 1061 1559 3284
spec 29363 1 29364
spec 29356 57 29365
spec 29351 57 29366
subst 29335 29337 1568 29348 29367
+ 2155 0
= 2161 29369
refl 2161
law 29371
subst 29370 57 7061 7126 29372
= 2161 1046
subst 29374 2155 2155 24290 29372
subst 29333 2161 29334 29373 29375
subst 29333 29334 1568 29368 29376
mp 2162 29332 29377
intro 29378
= 2157 0
+ 28008 6652
= 29381 0
= 29381 6827
refl 29381
law 29384
subst 29383 28008 2158 28015 29385
subst 29382 27941 2159 27945 29386
subst 29382 2159 2159 27057 29387
spec 28023 57 28029
subst 29380 29381 2159 29388 29389
= 2157 19650
refl 2157
law 29392
subst 29391 1102 1102 3797 29393
= 2157 15053
subst 29395 2144 2144 19706 29393
subst 29380 2157 2157 29394 29396
subst 29380 2157 2159 29390 29397
mp 2160 29379 29398
intro 29399
= 2154 0
+ 1565 7061
= 29402 0
+ 29336 6652
= 29404 0
= 29404 6827
refl 29404
law 29407
subst 29406 29336 1564 29343 29408
subst 29405 25064 2155 25068 29409
subst 29405 2155 2155 25063 29410
+ 1565 7573
+ 29336 5
= 29412 29413
spec 29356 1 29365
spec 29414 57 29415
subst 29403 29404 2155 29411 29416
subst 24284 57 7061 7126 24286
= 2154 1046
subst 29419 1565 1565 19691 24286
subst 29401 2154 29402 29418 29420
subst 29401 29402 2155 29417 29421
mp 2156 29400 29422
intro 29423
= 2152 0
* 1049 2134
+ 29426 28831
= 29427 0
+ 2146 1992
= 29429 0
= 2148 14936
refl 2148
law 29432
subst 29431 1992 1992 6215 29433
= 29429 8034
refl 29429
law 29436
subst 29435 2146 2147 15124 29437
subst 29430 2148 2148 29434 29438
subst 29430 2148 2150 3284 29439
+ 2146 28831
= 29441 15129
refl 29441
law 29443
subst 29442 28831 1992 28855 29444
= 29427 28859
= 29426 1063
refl 29426
law 29448
subst 29447 2134 1943 3284 29449
refl 29427
law 29451
subst 29446 29426 2146 29450 29452
subst 29428 29441 29429 29445 29453
subst 29428 29429 2150 29440 29454
* 1992 8008
+ 29426 17230
= 29456 29457
spec 28877 1149 28878
spec 29458 57 29459
subst 29425 29427 2150 29455 29460
= 2152 17230
refl 2152
law 29463
subst 29462 1992 1992 6215 29464
subst 29425 2152 2150 29461 29465
mp 2153 29424 29466
intro 29467
= 2148 0
* 1049 2142
+ 29470 6652
= 29471 0
= 29471 6827
= 29470 1063
refl 29470
law 29475
subst 29474 2142 2144 3284 29476
refl 29471
law 29478
subst 29473 29470 2149 29477 29479
subst 29472 20399 2150 20404 29480
subst 29472 2150 2150 20398 29481
+ 2147 8008
+ 29470 5
= 29483 29484
+ 14919 8008
+ 29470 11
= 29486 29487
all 29488
spec 14930 1149 14931
spec 29489 1 29490
spec 29485 57 29491
subst 29469 29471 2150 29482 29492
= 2148 8034
subst 29494 2147 2147 14943 29433
subst 29469 2148 2148 29434 29495
subst 29469 2148 2150 29493 29496
mp 2151 29468 29497
intro 29498
= 2142 0
* 1049 2136
+ 29501 1069
= 29502 0
+ 1757 1049
= 29504 0
* 1049 2140
+ 29506 1
= 29507 0
= 2144 20448
subst 29509 1 1 3709 19706
= 29507 2
= 29506 1063
refl 29506
law 29513
subst 29512 2140 1565 3284 29514
refl 29507
law 29516
subst 29511 29506 2143 29515 29517
subst 29508 2144 2144 29510 29518
subst 29508 2144 2144 20446 29519
spec 1067 1752 3284
subst 29505 29507 2144 29520 29521
+ 1757 1069
= 29523 17720
refl 29523
law 29525
subst 29524 1069 1049 6898 29526
= 29502 6902
= 29501 1063
refl 29501
law 29530
subst 29529 2136 1752 3284 29531
refl 29502
law 29533
subst 29528 29501 1757 29532 29534
subst 29503 29523 29504 29527 29535
subst 29503 29504 2144 29522 29536
+ 1943 8084
+ 29501 222
= 29538 29539
+ 14966 8084
+ 29501 11
= 29541 29542
all 29543
spec 14977 1102 14978
spec 29544 57 29545
spec 29540 57 29546
subst 29500 29502 2144 29537 29547
= 2142 14983
refl 2142
law 29550
subst 29549 1149 1149 3812 29551
= 2142 8110
subst 29553 1943 1943 11323 29551
subst 29500 2142 2142 29552 29554
subst 29500 2142 2144 29548 29555
mp 2145 29499 29556
intro 29557
= 2140 0
+ 1752 7061
= 29560 0
+ 1741 1
* 1049 29562
+ 29563 1069
= 29564 0
= 29564 6902
= 29563 1063
spec 3 1741 3284
refl 29563
law 29569
subst 29567 29562 1741 29568 29570
refl 29564
law 29572
subst 29566 29563 1746 29571 29573
subst 29565 20516 20500 20520 29574
subst 29565 20500 1565 20515 29575
+ 1752 7573
+ 29563 222
= 29577 29578
+ 17531 7573
+ 29563 11
= 29580 29581
all 29582
spec 17542 1 17543
spec 29583 57 29584
spec 29579 57 29585
subst 29561 29564 1565 29576 29586
= 2140 17548
refl 2140
law 29589
subst 29588 57 7061 7126 29590
= 2140 1046
subst 29592 1752 1752 8425 29590
subst 29559 2140 29560 29591 29593
subst 29559 29560 1565 29587 29594
mp 2141 29558 29595
intro 29596
= 2138 0
+ 1741 7061
= 29599 0
+ 1146 1
* 1049 29601
+ 29602 1069
= 29603 0
= 29603 6902
= 29602 1063
spec 3 1146 3284
refl 29602
law 29608
subst 29606 29601 1146 29607 29609
refl 29603
law 29611
subst 29605 29602 1735 29610 29612
subst 29604 7445 7421 7450 29613
subst 29604 7421 1559 7444 29614
+ 1741 7573
+ 29602 222
= 29616 29617
+ 13630 7573
+ 29602 11
= 29619 29620
all 29621
spec 13641 1 13642
spec 29622 57 29623
spec 29618 57 29624
subst 29600 29603 1559 29615 29625
+ 1741 0
= 2138 29627
refl 2138
law 29629
subst 29628 57 7061 7126 29630
= 2138 1046
subst 29632 1741 1741 8410 29630
subst 29598 2138 29599 29631 29633
subst 29598 29599 1559 29626 29634
mp 2139 29597 29635
intro 29636
= 2136 0
+ 17833 6652
= 29639 0
= 0 1752
subst 29641 1752 1752 8425 8425
+ 1746 6652
= 29643 17840
refl 29643
law 29645
subst 29644 6652 57 6653 29646
= 29639 6827
refl 29639
law 29649
subst 29648 17833 1746 17847 29650
subst 29640 29643 1752 29647 29651
subst 29640 1752 1752 29642 29652
+ 1744 6799
+ 17833 5
= 29654 29655
+ 13577 6799
+ 17833 11
= 29657 29658
all 29659
spec 13588 57 13589
spec 29660 1 29661
spec 29656 57 29662
subst 29638 29639 1752 29653 29663
= 2136 8887
refl 2136
law 29666
subst 29665 1102 1102 3797 29667
= 2136 15053
subst 29669 1744 1744 11308 29667
subst 29638 2136 2136 29668 29670
subst 29638 2136 1752 29664 29671
mp 2137 29637 29672
intro 29673
= 2134 0
* 1049 2122
+ 29676 28831
= 29677 0
+ 2130 1992
= 29679 0
= 2132 20483
refl 2132
law 29682
subst 29681 1992 1992 6215 29683
= 29679 8034
refl 29679
law 29686
subst 29685 2130 2131 20576 29687
subst 29680 2132 2132 29684 29688
subst 29680 2132 1943 3284 29689
+ 2130 28831
= 29691 20581
refl 29691
law 29693
subst 29692 28831 1992 28855 29694
= 29677 28859
= 29676 1063
refl 29676
law 29698
subst 29697 2122 2042 3284 29699
refl 29677
law 29701
subst 29696 29676 2130 29700 29702
subst 29678 29691 29679 29695 29703
subst 29678 29679 1943 29690 29704
* 1992 8084
+ 29676 17230
= 29706 29707
spec 28877 1102 28878
spec 29708 57 29709
subst 29675 29677 1943 29705 29710
= 2134 17230
refl 2134
law 29713
subst 29712 1149 1149 3812 29714
subst 29675 2134 1943 29711 29715
mp 2135 29674 29716
intro 29717
= 2132 0
* 1049 2128
+ 29720 6652
= 29721 0
= 29721 6827
= 29720 1063
refl 29720
law 29725
subst 29724 2128 1744 3284 29726
refl 29721
law 29728
subst 29723 29720 1939 29727 29729
subst 29722 15934 1943 15938 29730
subst 29722 1943 1943 15163 29731
+ 2131 8008
+ 29720 5
= 29733 29734
+ 20466 8008
+ 29720 11
= 29736 29737
all 29738
spec 20477 1149 20478
spec 29739 1 29740
spec 29735 57 29741
subst 29719 29721 1943 29732 29742
= 2132 8034
subst 29744 2131 2131 20490 29683
subst 29719 2132 2132 29684 29745
subst 29719 2132 1943 29743 29746
mp 2133 29718 29747
intro 29748
= 2128 0
* 1049 2124
+ 29751 1069
= 29752 0
= 29752 6902
= 29751 1063
refl 29751
law 29756
subst 29755 2124 1904 3284 29757
refl 29752
law 29759
subst 29754 29751 1909 29758 29760
subst 29753 22758 22739 22762 29761
subst 29753 22739 1744 22757 29762
+ 2042 8084
+ 29751 222
= 29764 29765
+ 20534 8084
+ 29751 11
= 29767 29768
all 29769
spec 20545 1102 20546
spec 29770 57 29771
spec 29766 57 29772
subst 29750 29752 1744 29763 29773
= 2128 20551
refl 2128
law 29776
subst 29775 1149 1149 3812 29777
= 2128 8110
subst 29779 2042 2042 16837 29777
subst 29750 2128 2128 29778 29780
subst 29750 2128 1744 29774 29781
mp 2129 29749 29782
intro 29783
= 2126 0
+ 1904 7061
= 29786 0
* 1049 11465
+ 29788 1069
= 29789 0
= 29789 6902
= 29788 1063
refl 29788
law 29793
subst 29792 11465 1110 11466 29794
refl 29789
law 29796
subst 29791 29788 1732 29795 29797
subst 29790 17914 17895 17918 29798
subst 29790 17895 1736 17913 29799
+ 1904 7573
+ 29788 222
= 29801 29802
+ 12174 7573
+ 29788 11
= 29804 29805
all 29806
spec 12185 1 12186
spec 29807 57 29808
spec 29803 57 29809
subst 29787 29789 1736 29800 29810
= 2126 12191
refl 2126
law 29813
subst 29812 57 7061 7126 29814
= 2126 1046
subst 29816 1904 1904 11488 29814
subst 29785 2126 29786 29815 29817
subst 29785 29786 1736 29811 29818
mp 2127 29784 29819
intro 29820
= 2124 0
+ 17892 6652
= 29823 0
+ 1732 6652
= 29825 12589
refl 29825
law 29827
subst 29826 6652 57 6653 29828
= 29823 6827
refl 29823
law 29831
subst 29830 17892 1732 17923 29832
subst 29824 29825 1904 29829 29833
subst 29824 1904 1904 22799 29834
+ 1788 6799
+ 17892 5
= 29836 29837
spec 17935 1 17936
spec 29838 57 29839
subst 29822 29823 1904 29835 29840
= 2124 6303
refl 2124
law 29843
subst 29842 1102 1102 3797 29844
= 2124 15053
subst 29846 1788 1788 16822 29844
subst 29822 2124 2124 29845 29847
subst 29822 2124 1904 29841 29848
mp 2125 29821 29849
intro 29850
= 2122 0
* 1049 28831
+ 29853 28831
= 29854 0
+ 1995 1992
= 29856 0
= 2120 6200
refl 2120
law 29859
subst 29858 1992 1992 6215 29860
= 29856 8034
= 0 1996
spec 3 1995 3284
refl 1996
law 29865
subst 29863 1996 1995 29864 29866
refl 29856
law 29868
subst 29862 1995 1996 29867 29869
subst 29857 2120 2120 29861 29870
subst 29857 2120 2042 3284 29871
+ 1995 28831
= 29873 7932
refl 29873
law 29875
subst 29874 28831 1992 28855 29876
= 29854 28859
= 29853 1063
refl 29853
law 29880
subst 29879 28831 1992 28855 29881
refl 29854
law 29883
subst 29878 29853 1995 29882 29884
subst 29855 29873 29856 29877 29885
subst 29855 29856 2042 29872 29886
* 1992 6799
+ 29853 17230
= 29888 29889
spec 28877 57 28878
spec 29890 57 29891
subst 29852 29854 2042 29887 29892
= 2122 17230
refl 2122
law 29895
subst 29894 1102 1102 3797 29896
subst 29852 2122 2042 29893 29897
mp 2123 29851 29898
intro 29899
= 2120 0
+ 18112 6652
= 29902 0
= 29902 6827
refl 29902
law 29905
subst 29904 18112 1795 18148 29906
subst 29903 21114 2042 21118 29907
subst 29903 2042 2042 20615 29908
+ 1996 8008
+ 18112 5
= 29910 29911
spec 18161 1 18170
spec 29912 57 29913
subst 29901 29902 2042 29909 29914
= 2120 8034
subst 29916 1996 1996 29866 29860
subst 29901 2120 2120 29861 29917
subst 29901 2120 2042 29915 29918
mp 2121 29900 29919
intro 29920
= 2118 0
* 1049 2116
+ 29923 1069
= 29924 0
= 29924 6902
= 29923 1063
refl 29923
law 29928
subst 29927 2116 1094 3284 29929
refl 29924
law 29931
subst 29926 29923 1784 29930 29932
subst 29925 28097 28078 28101 29933
subst 29925 28078 1788 28096 29934
+ 1992 8084
+ 29923 222
= 29936 29937
+ 23585 8084
+ 29923 11
= 29939 29940
all 29941
spec 23596 1102 23597
spec 29942 57 29943
spec 29938 57 29944
subst 29922 29924 1788 29935 29945
= 2118 25845
refl 2118
law 29948
subst 29947 1149 1149 3812 29949
= 2118 8110
subst 29951 1992 1992 6215 29949
subst 29922 2118 2118 29950 29952
subst 29922 2118 1788 29946 29953
mp 2119 29921 29954
intro 29955
= 2116 0
* 1049 1120
+ 29958 1069
= 29959 0
+ 1090 1049
= 29961 0
+ 21201 1
= 29963 0
= 0 1094
subst 29965 1094 1094 14264 14264
= 1094 9703
subst 29967 1 1 3709 14264
= 29963 2
refl 29963
law 29970
subst 29969 21201 1093 21215 29971
subst 29964 1094 1094 29968 29972
subst 29964 1094 1094 29966 29973
spec 1067 1085 3284
subst 29962 29963 1094 29974 29975
+ 1090 1069
= 29977 7518
refl 29977
law 29979
subst 29978 1069 1049 6898 29980
= 29959 6902
= 29958 1063
refl 29958
law 29984
subst 29983 1120 1085 3284 29985
refl 29959
law 29987
subst 29982 29958 1090 29986 29988
subst 29960 29977 29961 29981 29989
subst 29960 29961 1094 29976 29990
+ 1149 6799
+ 29958 222
= 29992 29993
+ 15369 6799
+ 29958 11
= 29995 29996
all 29997
spec 15380 57 15381
spec 29998 57 29999
spec 29994 57 30000
subst 29957 29959 1094 29991 30001
= 2116 25367
refl 2116
law 30004
subst 30003 1102 1102 3797 30005
= 2116 15053
subst 30007 1149 1149 3812 30005
subst 29957 2116 2116 30006 30008
subst 29957 2116 1094 30002 30009
mp 2117 29956 30010
intro 30011
+ 7061 1553
= 30013 0
+ 1 1149
* 1049 30015
+ 30016 3487
= 30017 0
= 30017 6960
= 30016 1063
spec 6 1149 3284
refl 30016
law 30022
subst 30020 30015 1149 30021 30023
refl 30017
law 30025
subst 30019 30016 1552 30024 30026
subst 30018 18888 1992 18892 30027
subst 30018 1992 1992 18887 30028
+ 7061 8008
+ 30016 222
= 30030 30031
+ 7088 8008
+ 30016 11
= 30033 30034
all 30035
spec 7099 1149 7100
spec 30036 57 30037
spec 30032 1 30038
subst 30014 30017 1992 30029 30039
= 30013 7105
refl 30013
law 30042
subst 30041 1553 1553 3827 30043
subst 28737 57 7061 7126 28735
subst 28731 30013 30013 30044 30045
subst 28731 30013 1992 30040 30046
mp 2115 30012 30047
intro 30048
= 2112 0
* 1049 2110
+ 30051 6652
= 30052 0
= 30052 6827
= 30051 1063
refl 30051
law 30056
subst 30055 2110 1589 3284 30057
refl 30052
law 30059
subst 30054 30051 1592 30058 30060
subst 30053 6821 1596 6826 30061
subst 30053 1596 1596 6820 30062
+ 2098 0
+ 1155 30064
+ 30051 5
= 30065 30066
+ 10649 30064
+ 30051 11
= 30068 30069
all 30070
spec 10660 2095 10661
spec 30071 1 30072
spec 30067 57 30073
subst 30050 30052 1596 30063 30074
subst 28578 2102 2102 28688 28693
= 2112 28695
subst 30077 1155 1155 8994 28693
subst 30050 2112 2112 30076 30078
subst 30050 2112 1596 30075 30079
mp 2113 30049 30080
intro 30081
= 2110 0
* 1049 2108
+ 30084 7178
= 30085 0
= 30085 7188
= 30084 1063
refl 30084
law 30089
subst 30088 2108 1585 3284 30090
refl 30085
law 30092
subst 30087 30084 1588 30091 30093
subst 30086 7181 1589 7187 30094
subst 30086 1589 1589 6876 30095
+ 1091 29191
+ 30084 5
= 30097 30098
+ 7465 29191
+ 30084 11
= 30100 30101
all 30102
spec 7476 2091 7477
spec 30103 1 30104
spec 30099 1 30105
subst 30083 30085 1589 30096 30106
= 2110 5095
refl 2110
law 30109
subst 30108 2095 2095 28673 30110
+ 0 2095
= 2110 30112
subst 30113 1091 1091 8979 30110
subst 30083 2110 2110 30111 30114
subst 30083 2110 1589 30107 30115
mp 2111 30082 30116
intro 30117
= 2108 0
* 1049 2106
+ 30120 7178
= 30121 0
= 30121 7188
= 30120 1063
refl 30120
law 30125
subst 30124 2106 1579 3284 30126
refl 30121
law 30128
subst 30123 30120 1584 30127 30129
subst 30122 12741 1585 12745 30130
subst 30122 1585 1585 7239 30131
+ 1085 29234
+ 30120 5
= 30133 30134
+ 7522 29234
+ 30120 11
= 30136 30137
all 30138
spec 7533 1576 7534
spec 30139 1 30140
spec 30135 1 30141
subst 30119 30121 1585 30132 30142
= 2108 4518
refl 2108
law 30145
subst 30144 2091 2091 28658 30146
+ 0 2091
= 2108 30148
subst 30149 1085 1085 4550 30146
subst 30119 2108 2108 30147 30150
subst 30119 2108 1585 30143 30151
mp 2109 30118 30152
intro 30153
= 2106 0
* 1049 2104
+ 30156 7178
= 30157 0
= 30157 7188
= 30156 1063
refl 30156
law 30161
subst 30160 2104 1573 3284 30162
refl 30157
law 30164
subst 30159 30156 1578 30163 30165
subst 30158 18337 1579 18341 30166
subst 30158 1579 1579 12788 30167
+ 1071 7013
+ 30156 5
= 30169 30170
+ 10083 7013
+ 30156 11
= 30172 30173
all 30174
spec 10094 1568 10095
spec 30175 1 30176
spec 30171 1 30177
subst 30155 30157 1579 30168 30178
= 2106 3777
refl 2106
law 30181
subst 30180 1576 1576 28643 30182
+ 0 1576
= 2106 30184
subst 30185 1071 1071 4535 30182
subst 30155 2106 2106 30183 30186
subst 30155 2106 1579 30179 30187
mp 2107 30154 30188
intro 30189
= 2104 0
+ 7061 1568
= 30192 0
+ 1 1562
* 1049 30194
+ 30195 3487
= 30196 0
+ 1567 3487
= 30198 7355
refl 30198
law 30200
subst 30199 3487 57 3491 30201
= 30196 6960
= 30195 1063
spec 6 1562 3284
refl 30195
law 30206
subst 30204 30194 1562 30205 30207
refl 30196
law 30209
subst 30203 30195 1567 30208 30210
subst 30197 30198 1573 30202 30211
subst 30197 1573 1573 18379 30212
+ 7061 7355
+ 30195 222
= 30214 30215
+ 7088 7355
+ 30195 11
= 30217 30218
all 30219
spec 7099 1562 7100
spec 30220 57 30221
spec 30216 1 30222
subst 30193 30196 1573 30213 30223
= 30192 7105
refl 30192
law 30226
subst 30225 1568 1568 7353 30227
+ 0 1568
= 2104 30229
refl 2104
law 30231
subst 30230 57 7061 7126 30232
subst 30191 30192 30192 30228 30233
subst 30191 30192 1573 30224 30234
mp 2105 30190 30235
intro 30236
= 2101 0
+ 2099 7061
= 30239 0
* 1049 28589
+ 30241 6652
= 30242 0
= 0 2102
subst 30244 2102 2102 28688 28688
+ 2098 6652
= 30246 30064
refl 30246
law 30248
subst 30247 6652 57 6653 30249
= 30242 6827
= 30241 1063
refl 30241
law 30253
subst 30252 28589 2095 28590 30254
refl 30242
law 30256
subst 30251 30241 2098 30255 30257
subst 30243 30246 2102 30250 30258
subst 30243 2102 2102 30245 30259
+ 2099 7573
+ 30241 5
= 30261 30262
+ 2098 8
+ 30264 7573
+ 30241 11
= 30265 30266
all 30267
+ 30264 1053
+ 2095 20
* 1049 30270
+ 30271 11
= 30269 30272
all 30273
all 30274
spec 1061 2095 3284
spec 30275 1 30276
spec 30268 1 30277
spec 30263 57 30278
subst 30240 30242 2102 30260 30279
subst 28581 57 7061 7126 28583
= 2101 1046
refl 2099
law 30283
subst 30282 2099 2099 30284 28583
subst 30238 2101 30239 30281 30285
subst 30238 30239 2102 30280 30286
mp 2103 30237 30287
intro 30288
= 2097 0
* 1049 2093
+ 30291 7605
= 30292 0
= 2099 0
+ 2099 1
spec 3 2099 3284
= 30295 28580
refl 30295
law 30298
subst 30297 1 1 3709 30299
= 2099 2
= 0 2099
spec 3 2098 3284
subst 30302 2099 2098 30303 30284
subst 30301 2098 2099 30304 30284
subst 30294 30295 30295 30300 30305
subst 30294 30295 2099 30296 30306
+ 2098 7605
= 30308 30064
refl 30308
law 30310
subst 30309 7605 1 7624 30311
= 30292 7628
= 30291 1063
refl 30291
law 30315
subst 30314 2093 2095 3284 30316
refl 30292
law 30318
subst 30313 30291 2098 30317 30319
subst 30293 30308 2099 30312 30320
subst 30293 2099 2099 30307 30321
* 1071 29191
+ 30291 3701
= 30323 30324
spec 7647 2091 7648
spec 30325 1 30326
subst 30290 30292 2099 30322 30327
subst 28587 2095 2095 28673 28678
subst 30290 2097 2099 30328 30329
mp 2100 30289 30330
intro 30331
= 2093 0
* 1049 2089
+ 30334 7605
= 30335 0
= 0 2095
spec 3 2094 3284
subst 30337 2095 2094 30338 28673
subst 28596 2094 2095 30339 28673
subst 28588 28589 28589 28595 30340
subst 28588 28589 2095 28590 30341
+ 2094 7605
= 30343 29191
refl 30343
law 30345
subst 30344 7605 1 7624 30346
= 30335 7628
= 30334 1063
refl 30334
law 30350
subst 30349 2089 2091 3284 30351
refl 30335
law 30353
subst 30348 30334 2094 30352 30354
subst 30336 30343 2095 30347 30355
subst 30336 2095 2095 30342 30356
* 1071 29234
+ 30334 3701
= 30358 30359
spec 7647 1576 7648
spec 30360 1 30361
subst 30333 30335 2095 30357 30362
subst 28598 2091 2091 28658 28663
subst 30333 2093 2095 30363 30364
mp 2096 30332 30365
intro 30366
= 2089 0
* 1049 2087
+ 30369 7605
= 30370 0
spec 3 2090 3284
subst 29232 2091 2090 30372 28658
subst 28607 2090 2091 30373 28658
subst 28599 28600 28600 28606 30374
subst 28599 28600 2091 28601 30375
+ 2090 7605
= 30377 29234
refl 30377
law 30379
subst 30378 7605 1 7624 30380
= 30370 7628
= 30369 1063
refl 30369
law 30384
subst 30383 2087 1576 3284 30385
refl 30370
law 30387
subst 30382 30369 2090 30386 30388
subst 30371 30377 2091 30381 30389
subst 30371 2091 2091 30376 30390
* 1071 7013
+ 30369 3701
= 30392 30393
spec 7647 1568 7648
spec 30394 1 30395
subst 30368 30370 2091 30391 30396
subst 28609 1576 1576 28643 28648
subst 30368 2089 2091 30397 30398
mp 2092 30367 30399
intro 30400
= 2087 0
* 1049 1570
+ 30403 7605
= 30404 0
spec 3 1575 3284
subst 29294 1576 1575 30406 28643
subst 28618 1575 1576 30407 28643
subst 28610 28611 28611 28617 30408
subst 28610 28611 1576 28612 30409
+ 1575 7605
= 30411 7013
refl 30411
law 30413
subst 30412 7605 1 7624 30414
= 30404 7628
= 30403 1063
refl 30403
law 30418
subst 30417 1570 1568 3284 30419
refl 30404
law 30421
subst 30416 30403 1575 30420 30422
subst 30405 30411 1576 30415 30423
subst 30405 1576 1576 30410 30424
* 1071 7355
+ 30403 3701
= 30426 30427
spec 7647 1562 7648
spec 30428 1 30429
subst 30402 30404 1576 30425 30430
subst 28620 1568 1568 7353 28633
subst 30402 2087 1576 30431 30432
mp 2088 30401 30433
intro 30434
= 2085 0
+ 1992 7061
= 30437 0
+ 1149 1
* 1049 30439
+ 30440 1069
= 30441 0
+ 1552 1049
= 30443 0
+ 23562 1
= 30445 0
= 0 1155
subst 30447 1155 1155 8994 8994
= 1155 8069
subst 30449 1 1 3709 8994
= 30445 2
refl 30445
law 30452
subst 30451 23562 1154 23576 30453
subst 30446 1155 1155 30450 30454
subst 30446 1155 1155 30448 30455
spec 1067 1149 3284
subst 30444 30445 1155 30456 30457
+ 1552 1069
= 30459 8008
refl 30459
law 30461
subst 30460 1069 1049 6898 30462
= 30441 6902
= 30440 1063
spec 3 1149 3284
refl 30440
law 30467
subst 30465 30439 1149 30466 30468
refl 30441
law 30470
subst 30464 30440 1552 30469 30471
subst 30442 30459 30443 30463 30472
subst 30442 30443 1155 30458 30473
+ 1992 7573
+ 30440 222
= 30475 30476
+ 23585 7573
+ 30440 11
= 30478 30479
all 30480
spec 23596 1 23597
spec 30481 57 30482
spec 30477 57 30483
subst 30438 30441 1155 30474 30484
= 2085 25845
refl 2085
law 30487
subst 30486 57 7061 7126 30488
= 2085 1046
subst 30490 1992 1992 6215 30488
subst 30436 2085 30437 30489 30491
subst 30436 30437 1155 30485 30492
mp 2086 30435 30493
intro 30494
* 1049 2079
+ 30496 1069
= 30497 0
= 30497 6902
= 30496 1063
refl 30496
law 30501
subst 30500 2079 1958 3284 30502
refl 30497
law 30504
subst 30499 30496 1961 30503 30505
subst 30498 23478 23457 23482 30506
subst 30498 23457 1653 23477 30507
+ 1992 16000
+ 30496 222
= 30509 30510
+ 23585 16000
+ 30496 11
= 30512 30513
all 30514
spec 23596 1094 23597
spec 30515 57 30516
spec 30511 57 30517
subst 25844 30497 1653 30508 30518
subst 25846 2075 2075 19986 25848
subst 25851 1992 1992 6215 25848
subst 25844 2083 2083 30520 30521
subst 25844 2083 1653 30519 30522
mp 2084 30495 30523
intro 30524
= 2081 0
+ 1958 7061
= 30527 0
* 1049 8971
+ 30529 1069
= 30530 0
= 30530 6902
= 30529 1063
refl 30529
law 30534
subst 30533 8971 1091 8972 30535
refl 30530
law 30537
subst 30532 30529 1154 30536 30538
subst 30531 8068 8045 8073 30539
subst 30531 8045 1645 8067 30540
+ 1958 7573
+ 30529 222
= 30542 30543
+ 10649 7573
+ 30529 11
= 30545 30546
all 30547
spec 10660 1 10661
spec 30548 57 30549
spec 30544 57 30550
subst 30528 30530 1645 30541 30551
= 2081 10666
refl 2081
law 30554
subst 30553 57 7061 7126 30555
= 2081 1046
subst 30557 1958 1958 10674 30555
subst 30526 2081 30527 30556 30558
subst 30526 30527 1645 30552 30559
mp 2082 30525 30560
intro 30561
= 2079 0
* 1049 2077
+ 30564 3487
= 30565 0
+ 1154 3487
= 30567 8069
refl 30567
law 30569
subst 30568 3487 57 3491 30570
= 30565 6960
= 30564 1063
refl 30564
law 30574
subst 30573 2077 1091 3284 30575
refl 30565
law 30577
subst 30572 30564 1154 30576 30578
subst 30566 30567 1958 30571 30579
subst 30566 1958 1958 23566 30580
+ 1149 9703
+ 30564 222
= 30582 30583
+ 15369 9703
+ 30564 11
= 30585 30586
all 30587
spec 15380 1088 15381
spec 30588 57 30589
spec 30584 1 30590
subst 30563 30565 1958 30581 30591
= 2079 25367
refl 2079
law 30594
subst 30593 1094 1094 14264 30595
= 2079 16061
subst 30597 1149 1149 3812 30595
subst 30563 2079 2079 30596 30598
subst 30563 2079 1958 30592 30599
mp 2080 30562 30600
intro 30601
= 2077 0
* 1049 1171
+ 30604 1069
= 30605 0
+ 1105 1049
= 30607 0
+ 29958 1
= 30609 0
= 0 1091
subst 30611 1091 1091 8979 8979
= 1091 7518
subst 30613 1 1 3709 8979
= 30609 2
refl 30609
law 30616
subst 30615 29958 1090 29986 30617
subst 30610 1091 1091 30614 30618
subst 30610 1091 1091 30612 30619
spec 1067 1102 3284
subst 30608 30609 1091 30620 30621
+ 1105 1069
= 30623 8084
refl 30623
law 30625
subst 30624 1069 1049 6898 30626
= 30605 6902
= 30604 1063
refl 30604
law 30630
subst 30629 1171 1102 3284 30631
refl 30605
law 30633
subst 30628 30604 1105 30632 30634
subst 30606 30623 30607 30627 30635
subst 30606 30607 1091 30622 30636
+ 1102 9498
+ 30604 222
= 30638 30639
+ 10083 9498
+ 30604 11
= 30641 30642
all 30643
spec 10094 1071 10095
spec 30644 57 30645
spec 30640 57 30646
subst 30603 30605 1091 30637 30647
= 2077 15421
refl 2077
law 30650
subst 30649 1088 1088 6327 30651
= 2077 9755
subst 30653 1102 1102 3797 30651
subst 30603 2077 2077 30652 30654
subst 30603 2077 1091 30648 30655
mp 2078 30602 30656
intro 30657
= 2074 0
+ 1785 7061
= 30660 0
+ 28075 6652
= 30662 0
= 30662 6827
refl 30662
law 30665
subst 30664 28075 1784 28106 30666
subst 30663 28137 2075 28141 30667
subst 30663 2075 2075 27409 30668
+ 1785 7573
+ 28075 5
= 30670 30671
spec 28118 1 28119
spec 30672 57 30673
subst 30661 30662 2075 30669 30674
subst 19980 57 7061 7126 19982
= 2074 1046
subst 30677 1785 1785 14279 19982
subst 30659 2074 30660 30676 30678
subst 30659 30660 2075 30675 30679
mp 2076 30658 30680
intro 30681
= 2072 0
* 1049 1096
+ 30684 7605
= 30685 0
= 0 1785
spec 3 1784 3284
subst 30687 1785 1784 30688 14279
subst 14252 1784 1785 30689 14279
subst 14244 14245 14245 14251 30690
subst 14244 14245 1785 14246 30691
+ 1784 7605
= 30693 16000
refl 30693
law 30695
subst 30694 7605 1 7624 30696
= 30685 7628
= 30684 1063
refl 30684
law 30700
subst 30699 1096 1094 3284 30701
refl 30685
law 30703
subst 30698 30684 1784 30702 30704
subst 30686 30693 1785 30697 30705
subst 30686 1785 1785 30692 30706
* 1071 9703
+ 30684 3701
= 30708 30709
spec 7647 1088 7648
spec 30710 1 30711
subst 30683 30685 1785 30707 30712
subst 14254 1094 1094 14264 14269
subst 30683 2072 1785 30713 30714
mp 2073 30682 30715
intro 30716
* 1049 2068
+ 30718 6652
= 30719 0
= 30719 6827
= 30718 1063
refl 30718
law 30723
subst 30722 2068 2001 3284 30724
refl 30719
law 30726
subst 30721 30718 2006 30725 30727
subst 30720 18807 2012 18811 30728
subst 30720 2012 2012 18191 30729
+ 1653 7446
+ 30718 5
= 30731 30732
+ 21132 7446
+ 30718 11
= 30734 30735
all 30736
spec 21143 1146 21144
spec 30737 1 30738
spec 30733 57 30739
subst 23708 30719 2012 30730 30740
subst 23709 1741 1741 8410 23711
subst 23713 1653 1653 21152 23711
subst 23708 2070 2070 30742 30743
subst 23708 2070 2012 30741 30744
mp 2071 30717 30745
intro 30746
= 2068 0
* 1049 2066
+ 30749 6652
= 30750 0
+ 1995 6652
= 30752 7932
refl 30752
law 30754
subst 30753 6652 57 6653 30755
= 30750 6827
= 30749 1063
refl 30749
law 30759
subst 30758 2066 1992 3284 30760
refl 30750
law 30762
subst 30757 30749 1995 30761 30763
subst 30751 30752 2001 30756 30764
subst 30751 2001 2001 18845 30765
+ 1645 7503
+ 30749 5
= 30767 30768
+ 7389 7503
+ 30749 11
= 30770 30771
all 30772
spec 7400 1106 7401
spec 30773 1 30774
spec 30769 57 30775
subst 30748 30750 2001 30766 30776
= 2068 5086
refl 2068
law 30779
subst 30778 1146 1146 7500 30780
= 2068 10616
subst 30782 1645 1645 8052 30780
subst 30748 2068 2068 30781 30783
subst 30748 2068 2001 30777 30784
mp 2069 30747 30785
intro 30786
= 2066 0
* 1049 2064
+ 30789 3487
= 30790 0
= 30790 6960
= 30789 1063
refl 30789
law 30794
subst 30793 2064 1149 3284 30795
refl 30790
law 30797
subst 30792 30789 1552 30796 30798
subst 30791 18888 1992 18892 30799
subst 30791 1992 1992 18887 30800
+ 1330 8084
+ 30789 222
= 30802 30803
+ 7465 8084
+ 30789 11
= 30805 30806
all 30807
spec 7476 1102 7477
spec 30808 57 30809
spec 30804 1 30810
subst 30788 30790 1992 30801 30811
= 2066 7482
refl 2066
law 30814
subst 30813 1106 1106 8382 30815
= 2066 10671
subst 30817 1330 1330 5114 30815
subst 30788 2066 2066 30816 30818
subst 30788 2066 1992 30812 30819
mp 2067 30787 30820
intro 30821
= 2064 0
+ 18925 6652
= 30824 0
+ 1105 6652
= 30826 8084
refl 30826
law 30828
subst 30827 6652 57 6653 30829
= 30824 6827
refl 30824
law 30832
subst 30831 18925 1105 18932 30833
subst 30825 30826 1149 30830 30834
subst 30825 1149 1149 12969 30835
+ 1085 6799
+ 18925 5
= 30837 30838
spec 18944 1 18945
spec 30839 57 30840
subst 30823 30824 1149 30836 30841
= 2064 4518
refl 2064
law 30844
subst 30843 1102 1102 3797 30845
= 2064 15053
subst 30847 1085 1085 4550 30845
subst 30823 2064 2064 30846 30848
subst 30823 2064 1149 30842 30849
mp 2065 30822 30850
intro 30851
= 2062 0
* 1049 1647
+ 30854 7605
= 30855 0
spec 3 1652 3284
subst 23462 1653 1652 30857 21152
subst 23721 1652 1653 30858 21152
subst 23714 23715 23715 23720 30859
subst 23714 23715 1653 23716 30860
+ 1652 7605
= 30862 7993
refl 30862
law 30864
subst 30863 7605 1 7624 30865
= 30855 7628
= 30854 1063
refl 30854
law 30869
subst 30868 1647 1645 3284 30870
refl 30855
law 30872
subst 30867 30854 1652 30871 30873
subst 30856 30862 1653 30866 30874
subst 30856 1653 1653 30861 30875
* 1071 7461
+ 30854 3701
= 30877 30878
spec 7647 1330 7648
spec 30879 1 30880
subst 30853 30855 1653 30876 30881
subst 23723 1645 1645 8052 23736
subst 30853 2062 1653 30882 30883
mp 2063 30852 30884
intro 30885
* 1049 2058
+ 30887 1069
= 30888 0
+ 2031 1049
= 30890 0
* 1049 2028
+ 30892 1
= 30893 0
= 0 2035
subst 30895 2035 2035 19117 19117
= 2035 12403
subst 30897 1 1 3709 19117
= 30893 2
= 30892 1063
refl 30892
law 30901
subst 30900 2028 2029 3284 30902
refl 30893
law 30904
subst 30899 30892 2034 30903 30905
subst 30894 2035 2035 30898 30906
subst 30894 2035 2035 30896 30907
spec 1067 1907 3284
subst 30891 30893 2035 30908 30909
+ 2031 1069
+ 2031 0
= 30911 30912
refl 30911
law 30914
subst 30913 1069 1049 6898 30915
= 30888 6902
= 30887 1063
refl 30887
law 30919
subst 30918 2058 1907 3284 30920
refl 30888
law 30922
subst 30917 30887 2031 30921 30923
subst 30889 30911 30890 30916 30924
subst 30889 30890 2035 30910 30925
+ 2012 13454
+ 30887 222
= 30927 30928
+ 18083 13454
+ 30887 11
= 30930 30931
all 30932
spec 18094 1958 18095
spec 30933 57 30934
spec 30929 57 30935
subst 21336 30888 2035 30926 30936
subst 21337 1967 1967 16350 21339
subst 21342 2012 2012 14314 21339
subst 21336 2060 2060 30938 30939
subst 21336 2060 2035 30937 30940
mp 2061 30886 30941
intro 30942
= 2058 0
* 1049 2054
+ 30945 1069
= 30946 0
+ 1798 1049
= 30948 0
* 1049 2056
+ 30950 1
= 30951 0
= 0 1907
refl 1907
law 30954
subst 30953 1907 1907 30955 30955
= 1907 12479
subst 30957 1 1 3709 30955
= 30951 2
= 30950 1063
refl 30950
law 30961
subst 30960 2056 1733 3284 30962
refl 30951
law 30964
subst 30959 30950 1906 30963 30965
subst 30952 1907 1907 30958 30966
subst 30952 1907 1907 30956 30967
spec 1067 1793 3284
subst 30949 30951 1907 30968 30969
+ 1798 1069
= 30971 9619
refl 30971
law 30973
subst 30972 1069 1049 6898 30974
= 30946 6902
= 30945 1063
refl 30945
law 30978
subst 30977 2054 1793 3284 30979
refl 30946
law 30981
subst 30976 30945 1798 30980 30982
subst 30947 30971 30948 30975 30983
subst 30947 30948 1907 30970 30984
+ 2001 8069
+ 30945 222
= 30986 30987
+ 18157 8069
+ 30945 11
= 30989 30990
all 30991
spec 18168 1091 18169
spec 30992 57 30993
spec 30988 57 30994
subst 30944 30946 1907 30985 30995
= 2058 18174
refl 2058
law 30998
subst 30997 1958 1958 10674 30999
= 2058 16798
subst 31001 2001 2001 6230 30999
subst 30944 2058 2058 31000 31002
subst 30944 2058 1907 30996 31003
mp 2059 30943 31004
intro 31005
= 2056 0
+ 1793 7061
= 31008 0
+ 1099 1
* 1049 31010
+ 31011 1069
= 31012 0
+ 1787 1049
= 31014 0
+ 17892 1
= 31016 0
= 1733 12589
subst 31018 1 1 3709 12586
= 31016 2
refl 31016
law 31021
subst 31020 17892 1732 17923 31022
subst 31017 1733 1733 31019 31023
subst 31017 1733 1733 12587 31024
spec 1067 1099 3284
subst 31015 31016 1733 31025 31026
+ 1787 1069
= 31028 9666
refl 31028
law 31030
subst 31029 1069 1049 6898 31031
= 31012 6902
= 31011 1063
spec 3 1099 3284
refl 31011
law 31036
subst 31034 31010 1099 31035 31037
refl 31012
law 31039
subst 31033 31011 1787 31038 31040
subst 31013 31028 31014 31032 31041
subst 31013 31014 1733 31027 31042
+ 1793 7573
+ 31011 222
= 31044 31045
+ 8012 7573
+ 31011 11
= 31047 31048
all 31049
spec 8023 1 8024
spec 31050 57 31051
spec 31046 57 31052
subst 31009 31012 1733 31043 31053
= 2056 8029
refl 2056
law 31056
subst 31055 57 7061 7126 31057
= 2056 1046
subst 31059 1793 1793 6357 31057
subst 31007 2056 31008 31058 31060
subst 31007 31008 1733 31054 31061
mp 2057 31006 31062
intro 31063
= 2054 0
* 1049 2052
+ 31066 3487
= 31067 0
= 31067 6960
= 31066 1063
refl 31066
law 31071
subst 31070 2052 1099 3284 31072
refl 31067
law 31074
subst 31069 31066 1787 31073 31075
subst 31068 10631 1793 10635 31076
subst 31068 1793 1793 10630 31077
+ 1992 7518
+ 31066 222
= 31079 31080
+ 23585 7518
+ 31066 11
= 31082 31083
all 31084
spec 23596 1085 23597
spec 31085 57 31086
spec 31081 1 31087
subst 31065 31067 1793 31078 31088
= 2054 25845
refl 2054
law 31091
subst 31090 1091 1091 8979 31092
= 2054 12143
subst 31094 1992 1992 6215 31092
subst 31065 2054 2054 31093 31095
subst 31065 2054 1793 31089 31096
mp 2055 31064 31097
intro 31098
= 2052 0
* 1049 1165
+ 31101 3487
= 31102 0
= 31102 6960
= 31101 1063
refl 31101
law 31106
subst 31105 1165 1088 3284 31107
refl 31102
law 31109
subst 31104 31101 1093 31108 31110
subst 31103 21206 1099 21210 31111
subst 31103 1099 1099 21205 31112
+ 1149 9498
+ 31101 222
= 31114 31115
+ 15369 9498
+ 31101 11
= 31117 31118
all 31119
spec 15380 1071 15381
spec 31120 57 31121
spec 31116 1 31122
subst 31100 31102 1099 31113 31123
= 2052 25367
refl 2052
law 31126
subst 31125 1085 1085 4550 31127
= 2052 4557
subst 31129 1149 1149 3812 31127
subst 31100 2052 2052 31128 31130
subst 31100 2052 1099 31124 31131
mp 2053 31099 31132
intro 31133
* 1049 2048
+ 31135 6652
= 31136 0
= 0 1989
subst 31138 1989 1989 16380 16380
+ 1983 6652
+ 1983 0
= 31140 31141
refl 31140
law 31143
subst 31142 6652 57 6653 31144
= 31136 6827
= 31135 1063
refl 31135
law 31148
subst 31147 2048 1978 3284 31149
refl 31136
law 31151
subst 31146 31135 1983 31150 31152
subst 31137 31140 1989 31145 31153
subst 31137 1989 1989 31139 31154
+ 2035 18139
+ 31135 5
= 31156 31157
+ 2034 8
+ 31159 18139
+ 31135 11
= 31160 31161
all 31162
+ 31159 1053
+ 2029 20
* 1049 31165
+ 31166 11
= 31164 31167
all 31168
all 31169
spec 1061 2029 3284
spec 31170 1788 31171
spec 31163 1 31172
spec 31158 57 31173
subst 19057 31136 1989 31155 31174
subst 19059 2042 2042 16837 19061
subst 19064 2035 2035 19117 19061
subst 19057 2050 2050 31176 31177
subst 19057 2050 1989 31175 31178
mp 2051 31134 31179
intro 31180
= 2048 0
* 1049 2046
+ 31183 3487
= 31184 0
= 0 1978
subst 31186 1978 1978 16365 16365
+ 1972 3487
= 31188 22667
refl 31188
law 31190
subst 31189 3487 57 3491 31191
= 31184 6960
= 31183 1063
refl 31183
law 31195
subst 31194 2046 1967 3284 31196
refl 31184
law 31198
subst 31193 31183 1972 31197 31199
subst 31185 31188 1978 31192 31200
subst 31185 1978 1978 31187 31201
+ 2029 9666
+ 31183 222
= 31203 31204
+ 12498 9666
+ 31183 11
= 31206 31207
all 31208
spec 12509 1099 12510
spec 31209 57 31210
spec 31205 1 31211
subst 31182 31184 1978 31202 31212
= 2048 12515
refl 2048
law 31215
subst 31214 1788 1788 16822 31216
= 2048 20192
subst 31218 2029 2029 12522 31216
subst 31182 2048 2048 31217 31219
subst 31182 2048 1978 31213 31220
mp 2049 31181 31221
intro 31222
= 2046 0
* 1049 2044
+ 31225 6652
= 31226 0
= 31226 6827
= 31225 1063
refl 31225
law 31230
subst 31229 2044 1958 3284 31231
refl 31226
law 31233
subst 31228 31225 1961 31232 31234
subst 31227 23519 1967 23523 31235
subst 31227 1967 1967 22833 31236
+ 1733 9703
+ 31225 5
= 31238 31239
+ 12174 9703
+ 31225 11
= 31241 31242
all 31243
spec 12185 1088 12186
spec 31244 1 31245
spec 31240 57 31246
subst 31224 31226 1967 31237 31247
= 2046 11456
refl 2046
law 31250
subst 31249 1099 1099 6342 31251
= 2046 9719
subst 31253 1733 1733 12586 31251
subst 31224 2046 2046 31252 31254
subst 31224 2046 1967 31248 31255
mp 2047 31223 31256
intro 31257
= 2044 0
* 1049 1821
+ 31260 6652
= 31261 0
= 31261 6827
= 31260 1063
refl 31260
law 31265
subst 31264 1821 1091 3284 31266
refl 31261
law 31268
subst 31263 31260 1154 31267 31269
subst 31262 23567 1958 23571 31270
subst 31262 1958 1958 23566 31271
+ 1110 9498
+ 31260 5
= 31273 31274
+ 15324 9498
+ 31260 11
= 31276 31277
all 31278
spec 15335 1071 15336
spec 31279 1 31280
spec 31275 57 31281
subst 31259 31261 1958 31272 31282
= 2044 8365
refl 2044
law 31285
subst 31284 1088 1088 6327 31286
= 2044 9755
subst 31288 1110 1110 11473 31286
subst 31259 2044 2044 31287 31289
subst 31259 2044 1958 31283 31290
mp 2045 31258 31291
intro 31292
= 2041 0
+ 1796 7061
= 31295 0
+ 21076 6652
= 31297 0
= 31297 6827
refl 31297
law 31300
subst 31299 21076 1795 21083 31301
subst 31298 21114 2042 21118 31302
subst 31298 2042 2042 20615 31303
+ 1796 7573
+ 21076 5
= 31305 31306
spec 21095 1 21096
spec 31307 57 31308
subst 31296 31297 2042 31304 31309
subst 16806 57 7061 7126 16808
= 2041 1046
subst 31312 1796 1796 19941 16808
subst 31294 2041 31295 31311 31313
subst 31294 31295 2042 31310 31314
mp 2043 31293 31315
intro 31316
= 2039 0
* 1049 1790
+ 31319 7605
= 31320 0
= 0 1796
spec 3 1795 3284
subst 31322 1796 1795 31323 19941
subst 19939 1795 1796 31324 19941
subst 19932 19933 19933 19938 31325
subst 19932 19933 1796 19934 31326
+ 1795 7605
= 31328 18139
refl 31328
law 31330
subst 31329 7605 1 7624 31331
= 31320 7628
= 31319 1063
refl 31319
law 31335
subst 31334 1790 1788 3284 31336
refl 31320
law 31338
subst 31333 31319 1795 31337 31339
subst 31321 31328 1796 31332 31340
subst 31321 1796 1796 31327 31341
* 1071 9666
+ 31319 3701
= 31343 31344
spec 7647 1099 7648
spec 31345 1 31346
subst 31318 31320 1796 31342 31347
subst 16812 1788 1788 16822 16827
subst 31318 2039 1796 31348 31349
mp 2040 31317 31350
intro 31351
= 2037 0
* 1049 2026
+ 31354 3784
= 31355 0
+ 2031 1071
= 31357 0
+ 2032 0
= 2033 31359
refl 2033
law 31361
subst 31360 1071 1071 4535 31362
= 31357 10175
= 0 2032
spec 3 2031 3284
refl 2032
law 31367
subst 31365 2032 2031 31366 31368
refl 31357
law 31370
subst 31364 2031 2032 31369 31371
subst 31358 2033 2033 31363 31372
subst 31358 2033 2035 3284 31373
+ 2031 3784
= 31375 30912
refl 31375
law 31377
subst 31376 3784 1071 3785 31378
= 31355 10193
= 31354 1063
refl 31354
law 31382
subst 31381 2026 1907 3284 31383
refl 31355
law 31385
subst 31380 31354 2031 31384 31386
subst 31356 31375 31357 31379 31387
subst 31356 31357 2035 31374 31388
* 1071 12479
+ 31354 3701
= 31390 31391
spec 7647 1733 7648
spec 31392 57 31393
subst 31353 31355 2035 31389 31394
subst 19074 2029 2029 12522 19107
subst 31353 2037 2035 31395 31396
mp 2038 31352 31397
intro 31398
= 2033 0
+ 30892 7178
= 31401 0
+ 2034 7178
= 31403 12403
refl 31403
law 31405
subst 31404 7178 1 7184 31406
= 31401 7188
refl 31401
law 31409
subst 31408 30892 2034 30903 31410
subst 31402 31403 2035 31407 31411
subst 31402 2035 2035 30896 31412
+ 2032 6799
+ 30892 5
= 31414 31415
+ 2031 8
+ 31417 6799
+ 30892 11
= 31418 31419
all 31420
+ 31417 1053
+ 1907 20
* 1049 31423
+ 31424 11
= 31422 31425
all 31426
all 31427
spec 1061 1907 3284
spec 31428 57 31429
spec 31421 1 31430
spec 31416 1 31431
subst 31400 31401 2035 31413 31432
= 2033 10175
subst 31434 2032 2032 31368 31362
subst 31400 2033 2033 31363 31435
subst 31400 2033 2035 31433 31436
mp 2036 31399 31437
intro 31438
= 2028 0
+ 1907 7061
= 31441 0
+ 12453 6652
= 31443 0
+ 1906 6652
= 31445 12479
refl 31445
law 31447
subst 31446 6652 57 6653 31448
= 31443 6827
refl 31443
law 31451
subst 31450 12453 1906 12489 31452
subst 31444 31445 2029 31449 31453
subst 31444 2029 2029 12533 31454
+ 1907 7573
+ 12453 5
= 31456 31457
spec 12502 1 12511
spec 31458 57 31459
subst 31442 31443 2029 31455 31460
subst 19077 57 7061 7126 19079
= 2028 1046
subst 31463 1907 1907 30955 19079
subst 31440 2028 31441 31462 31464
subst 31440 31441 2029 31461 31465
mp 2030 31439 31466
intro 31467
= 2026 0
* 1049 1901
+ 31470 7605
= 31471 0
= 1907 0
+ 1907 1
spec 3 1907 3284
= 31474 19076
refl 31474
law 31477
subst 31476 1 1 3709 31478
= 1907 2
spec 3 1906 3284
subst 30953 1907 1906 31481 30955
subst 31480 1906 1907 31482 30955
subst 31473 31474 31474 31479 31483
subst 31473 31474 1907 31475 31484
+ 1906 7605
= 31486 12479
refl 31486
law 31488
subst 31487 7605 1 7624 31489
= 31471 7628
= 31470 1063
refl 31470
law 31493
subst 31492 1901 1733 3284 31494
refl 31471
law 31496
subst 31491 31470 1906 31495 31497
subst 31472 31486 1907 31490 31498
subst 31472 1907 1907 31485 31499
* 1071 12589
+ 31470 3701
= 31501 31502
spec 7647 1110 7648
spec 31503 1 31504
subst 31469 31471 1907 31500 31505
subst 19083 1733 1733 12586 19094
subst 31469 2026 1907 31506 31507
mp 2027 31468 31508
intro 31509
* 1049 2022
+ 31511 1069
= 31512 0
+ 1928 1049
= 31514 0
* 1049 1925
+ 31516 1
= 31517 0
= 0 1932
subst 31519 1932 1932 13819 13819
+ 1931 0
= 1932 31521
subst 31522 1 1 3709 13819
= 31517 2
= 31516 1063
refl 31516
law 31526
subst 31525 1925 1926 3284 31527
refl 31517
law 31529
subst 31524 31516 1931 31528 31530
subst 31518 1932 1932 31523 31531
subst 31518 1932 1932 31520 31532
spec 1067 1921 3284
subst 31515 31517 1932 31533 31534
+ 1928 1069
+ 1928 0
= 31536 31537
refl 31536
law 31539
subst 31538 1069 1049 6898 31540
= 31512 6902
= 31511 1063
refl 31511
law 31544
subst 31543 2022 1921 3284 31545
refl 31512
law 31547
subst 31542 31511 1928 31546 31548
subst 31513 31536 31514 31541 31549
subst 31513 31514 1932 31535 31550
+ 1989 7856
+ 31511 222
= 31552 31553
+ 1983 8
+ 31555 7856
+ 31511 11
= 31556 31557
all 31558
+ 31555 1053
+ 1978 20
* 1049 31561
+ 31562 11
= 31560 31563
all 31564
all 31565
spec 1061 1978 3284
spec 31566 2001 31567
spec 31559 57 31568
spec 31554 57 31569
subst 16296 31512 1932 31551 31570
subst 16298 2012 2012 14314 16300
subst 16303 1989 1989 16380 16300
subst 16296 2024 2024 31572 31573
subst 16296 2024 1932 31571 31574
mp 2025 31510 31575
intro 31576
= 2022 0
* 1049 2020
+ 31579 1069
= 31580 0
+ 1917 1049
= 31582 0
* 1049 1914
+ 31584 1
= 31585 0
= 0 1921
refl 1921
law 31588
subst 31587 1921 1921 31589 31589
+ 1920 0
= 1921 31591
subst 31592 1 1 3709 31589
= 31585 2
= 31584 1063
refl 31584
law 31596
subst 31595 1914 1915 3284 31597
refl 31585
law 31599
subst 31594 31584 1920 31598 31600
subst 31586 1921 1921 31593 31601
subst 31586 1921 1921 31590 31602
spec 1067 1910 3284
subst 31583 31585 1921 31603 31604
+ 1917 1069
= 31606 12387
refl 31606
law 31608
subst 31607 1069 1049 6898 31609
= 31580 6902
= 31579 1063
refl 31579
law 31613
subst 31612 2020 1910 3284 31614
refl 31580
law 31616
subst 31611 31579 1917 31615 31617
subst 31581 31606 31582 31610 31618
subst 31581 31582 1921 31605 31619
+ 1978 7932
+ 31579 222
= 31621 31622
+ 22712 7932
+ 31579 11
= 31624 31625
all 31626
spec 22723 1992 22724
spec 31627 57 31628
spec 31623 57 31629
subst 31578 31580 1921 31620 31630
+ 1978 0
= 2022 31632
refl 2022
law 31634
subst 31633 2001 2001 6230 31635
= 2022 7958
subst 31637 1978 1978 16365 31635
subst 31578 2022 2022 31636 31638
subst 31578 2022 1921 31631 31639
mp 2023 31577 31640
intro 31641
= 2020 0
* 1049 2018
+ 31644 1069
= 31645 0
= 31645 6902
= 31644 1063
refl 31644
law 31649
subst 31648 2018 1733 3284 31650
refl 31645
law 31652
subst 31647 31644 1906 31651 31653
subst 31646 12478 12456 12483 31654
subst 31646 12456 1910 12477 31655
+ 1967 8008
+ 31644 222
= 31657 31658
+ 10594 8008
+ 31644 11
= 31660 31661
all 31662
spec 10605 1149 10606
spec 31663 57 31664
spec 31659 57 31665
subst 31643 31645 1910 31656 31666
= 2020 22784
refl 2020
law 31669
subst 31668 1992 1992 6215 31670
= 2020 8034
subst 31672 1967 1967 16350 31670
subst 31643 2020 2020 31671 31673
subst 31643 2020 1910 31667 31674
mp 2021 31642 31675
intro 31676
= 2018 0
+ 10626 1069
= 31679 0
= 31679 6902
refl 31679
law 31682
subst 31681 10626 1787 10640 31683
subst 31680 31028 31014 31032 31684
subst 31680 31014 1733 31027 31685
spec 10648 57 10663
subst 31678 31679 1733 31686 31687
= 2018 10666
refl 2018
law 31690
subst 31689 1149 1149 3812 31691
= 2018 8110
subst 31693 1958 1958 10674 31691
subst 31678 2018 2018 31692 31694
subst 31678 2018 1733 31688 31695
mp 2019 31677 31696
intro 31697
= 2016 0
+ 1099 7061
= 31700 0
+ 1088 1
* 1049 31702
+ 31703 1069
= 31704 0
+ 1093 1049
= 31706 0
+ 25712 1
= 31708 0
= 1110 7503
subst 31710 1 1 3709 11473
= 31708 2
refl 31708
law 31713
subst 31712 25712 1109 25724 31714
subst 31709 1110 1110 31711 31715
subst 31709 1110 1110 27328 31716
spec 1067 1088 3284
subst 31707 31708 1110 31717 31718
+ 1093 1069
= 31720 9703
refl 31720
law 31722
subst 31721 1069 1049 6898 31723
= 31704 6902
= 31703 1063
spec 3 1088 3284
refl 31703
law 31728
subst 31726 31702 1088 31727 31729
refl 31704
law 31731
subst 31725 31703 1093 31730 31732
subst 31705 31720 31706 31724 31733
subst 31705 31706 1110 31719 31734
+ 1099 7573
+ 31703 222
= 31736 31737
+ 8088 7573
+ 31703 11
= 31739 31740
all 31741
spec 8099 1 8100
spec 31742 57 31743
spec 31738 57 31744
subst 31701 31704 1110 31735 31745
= 2016 8105
refl 2016
law 31748
subst 31747 57 7061 7126 31749
= 2016 1046
subst 31751 1099 1099 6342 31749
subst 31699 2016 31700 31750 31752
subst 31699 31700 1110 31746 31753
mp 2017 31698 31754
intro 31755
= 2014 0
+ 21201 6652
= 31758 0
+ 1093 6652
= 31760 9703
refl 31760
law 31762
subst 31761 6652 57 6653 31763
= 31758 6827
refl 31758
law 31766
subst 31765 21201 1093 21215 31767
subst 31759 31760 1099 31764 31768
subst 31759 1099 1099 21205 31769
+ 1091 6799
+ 21201 5
= 31771 31772
spec 21227 1 21228
spec 31773 57 31774
subst 31757 31758 1099 31770 31775
= 2014 5095
refl 2014
law 31778
subst 31777 1102 1102 3797 31779
= 2014 15053
subst 31781 1091 1091 8979 31779
subst 31757 2014 2014 31780 31782
subst 31757 2014 1099 31776 31783
mp 2015 31756 31784
intro 31785
= 2011 0
+ 2007 7061
= 31788 0
+ 18676 6652
= 31790 0
= 31790 6827
refl 31790
law 31793
subst 31792 18676 2006 18711 31794
subst 31791 18807 2012 18811 31795
subst 31791 2012 2012 18191 31796
+ 2007 7573
+ 18676 5
= 31798 31799
spec 18723 1 18724
spec 31800 57 31801
subst 31789 31790 2012 31797 31802
subst 14308 57 7061 7126 14310
= 2011 1046
subst 31805 2007 2007 6245 14310
subst 31787 2011 31788 31804 31806
subst 31787 31788 2012 31803 31807
mp 2013 31786 31808
intro 31809
= 2009 0
* 1049 1998
+ 31812 3784
= 31813 0
+ 2003 1071
= 31815 0
+ 2004 0
= 2005 31817
refl 2005
law 31819
subst 31818 1071 1071 4535 31820
= 31815 10175
= 0 2004
spec 3 2003 3284
refl 2004
law 31825
subst 31823 2004 2003 31824 31826
refl 31815
law 31828
subst 31822 2003 2004 31827 31829
subst 31816 2005 2005 31821 31830
subst 31816 2005 2007 3284 31831
+ 2003 3784
+ 2003 0
= 31833 31834
refl 31833
law 31836
subst 31835 3784 1071 3785 31837
= 31813 10193
= 31812 1063
refl 31812
law 31841
subst 31840 1998 1996 3284 31842
refl 31813
law 31844
subst 31839 31812 2003 31843 31845
subst 31814 31833 31815 31838 31846
subst 31814 31815 2007 31832 31847
* 1071 7932
+ 31812 3701
= 31849 31850
spec 7647 1992 7648
spec 31851 57 31852
subst 31811 31813 2007 31848 31853
subst 6198 2001 2001 6230 6235
subst 31811 2009 2007 31854 31855
mp 2010 31810 31856
intro 31857
= 2005 0
* 1049 2000
+ 31860 7178
= 31861 0
= 0 2007
subst 31863 2007 2007 6245 6245
+ 2006 7178
= 31865 7856
refl 31865
law 31867
subst 31866 7178 1 7184 31868
= 31861 7188
= 31860 1063
refl 31860
law 31872
subst 31871 2000 2001 3284 31873
refl 31861
law 31875
subst 31870 31860 2006 31874 31876
subst 31862 31865 2007 31869 31877
subst 31862 2007 2007 31864 31878
+ 2004 6799
+ 31860 5
= 31880 31881
+ 2003 8
+ 31883 6799
+ 31860 11
= 31884 31885
all 31886
+ 31883 1053
+ 1996 20
* 1049 31889
+ 31890 11
= 31888 31891
all 31892
all 31893
spec 1061 1996 3284
spec 31894 57 31895
spec 31887 1 31896
spec 31882 1 31897
subst 31859 31861 2007 31879 31898
= 2005 10175
subst 31900 2004 2004 31826 31820
subst 31859 2005 2005 31821 31901
subst 31859 2005 2007 31899 31902
mp 2008 31858 31903
intro 31904
= 2000 0
+ 1996 7061
= 31907 0
+ 18742 6652
= 31909 0
= 31909 6827
refl 31909
law 31912
subst 31911 18742 1995 18776 31913
subst 31910 30752 2001 30756 31914
subst 31910 2001 2001 18845 31915
+ 1996 7573
+ 18742 5
= 31917 31918
spec 18788 1 18789
spec 31919 57 31920
subst 31908 31909 2001 31916 31921
subst 6201 57 7061 7126 6203
= 2000 1046
subst 31924 1996 1996 29866 6203
subst 31906 2000 31907 31923 31925
subst 31906 31907 2001 31922 31926
mp 2002 31905 31927
intro 31928
= 1998 0
* 1049 1555
+ 31931 3784
= 31932 0
+ 1558 1071
= 31934 0
= 1994 3748
refl 1994
law 31937
subst 31936 1071 1071 4535 31938
= 31934 10175
spec 3 1558 3284
subst 7426 1559 1558 31941 7428
refl 31934
law 31943
subst 31940 1558 1559 31942 31944
subst 31935 1994 1994 31939 31945
subst 31935 1994 1996 3284 31946
+ 1558 3784
= 31948 7430
refl 31948
law 31950
subst 31949 3784 1071 3785 31951
= 31932 10193
= 31931 1063
refl 31931
law 31955
subst 31954 1555 1553 3284 31956
refl 31932
law 31958
subst 31953 31931 1558 31957 31959
subst 31933 31948 31934 31952 31960
subst 31933 31934 1996 31947 31961
* 1071 8008
+ 31931 3701
= 31963 31964
spec 7647 1149 7648
spec 31965 57 31966
subst 31930 31932 1996 31962 31967
subst 6207 1992 1992 6215 6220
subst 31930 1998 1996 31968 31969
mp 1999 31929 31970
intro 31971
= 1994 0
* 1049 1991
+ 31974 7178
= 31975 0
subst 29863 1996 1996 29866 29866
+ 1995 7178
= 31978 7932
refl 31978
law 31980
subst 31979 7178 1 7184 31981
= 31975 7188
= 31974 1063
refl 31974
law 31985
subst 31984 1991 1992 3284 31986
refl 31975
law 31988
subst 31983 31974 1995 31987 31989
subst 31976 31978 1996 31982 31990
subst 31976 1996 1996 31977 31991
+ 1559 6799
+ 31974 5
= 31993 31994
+ 23537 6799
+ 31974 11
= 31996 31997
all 31998
spec 23548 57 23549
spec 31999 1 32000
spec 31995 1 32001
subst 31973 31975 1996 31992 32002
= 1994 10175
subst 32004 1559 1559 7428 31938
subst 31973 1994 1994 31939 32005
subst 31973 1994 1996 32003 32006
mp 1997 31972 32007
intro 32008
= 1991 0
+ 1553 7061
= 32011 0
+ 30440 6652
= 32013 0
+ 1552 6652
= 32015 8008
refl 32015
law 32017
subst 32016 6652 57 6653 32018
= 32013 6827
refl 32013
law 32021
subst 32020 30440 1552 30469 32022
subst 32014 32015 1992 32019 32023
subst 32014 1992 1992 18887 32024
+ 1553 7573
+ 30440 5
= 32026 32027
spec 30481 1 30482
spec 32028 57 32029
subst 32012 32013 1992 32025 32030
subst 6209 57 7061 7126 6211
= 1991 1046
subst 32033 1553 1553 3827 6211
subst 32010 1991 32011 32032 32034
subst 32010 32011 1992 32031 32035
mp 1993 32009 32036
intro 32037
= 1988 0
+ 1984 7061
= 32040 0
+ 1978 1
* 1049 32042
+ 32043 6652
= 32044 0
= 32044 6827
= 32043 1063
spec 3 1978 3284
refl 32043
law 32049
subst 32047 32042 1978 32048 32050
refl 32044
law 32052
subst 32046 32043 1983 32051 32053
subst 32045 31140 1989 31145 32054
subst 32045 1989 1989 31139 32055
+ 1984 7573
+ 32043 5
= 32057 32058
+ 31555 7573
+ 32043 11
= 32060 32061
all 32062
spec 31566 1 31567
spec 32063 1 32064
spec 32059 57 32065
subst 32041 32044 1989 32056 32066
subst 16306 57 7061 7126 16308
= 1988 1046
refl 1984
law 32070
subst 32069 1984 1984 32071 16308
subst 32039 1988 32040 32068 32072
subst 32039 32040 1989 32067 32073
mp 1990 32038 32074
intro 32075
= 1986 0
* 1049 1975
+ 32078 3784
= 32079 0
+ 1980 1071
= 32081 0
+ 1981 0
= 1982 32083
refl 1982
law 32085
subst 32084 1071 1071 4535 32086
= 32081 10175
= 0 1981
spec 3 1980 3284
refl 1981
law 32091
subst 32089 1981 1980 32090 32092
refl 32081
law 32094
subst 32088 1980 1981 32093 32095
subst 32082 1982 1982 32087 32096
subst 32082 1982 1984 3284 32097
+ 1980 3784
+ 1980 0
= 32099 32100
refl 32099
law 32102
subst 32101 3784 1071 3785 32103
= 32079 10193
= 32078 1063
refl 32078
law 32107
subst 32106 1975 1973 3284 32108
refl 32079
law 32110
subst 32105 32078 1980 32109 32111
subst 32080 32099 32081 32104 32112
subst 32080 32081 1984 32098 32113
* 1071 22667
+ 32078 3701
= 32115 32116
spec 7647 1967 7648
spec 32117 57 32118
subst 32077 32079 1984 32114 32119
subst 16312 1978 1978 16365 16370
subst 32077 1986 1984 32120 32121
mp 1987 32076 32122
intro 32123
= 1982 0
* 1049 1977
+ 32126 7178
= 32127 0
= 0 1984
subst 32129 1984 1984 32071 32071
+ 1983 7178
= 32131 31141
refl 32131
law 32133
subst 32132 7178 1 7184 32134
= 32127 7188
= 32126 1063
refl 32126
law 32138
subst 32137 1977 1978 3284 32139
refl 32127
law 32141
subst 32136 32126 1983 32140 32142
subst 32128 32131 1984 32135 32143
subst 32128 1984 1984 32130 32144
+ 1981 6799
+ 32126 5
= 32146 32147
+ 1980 8
+ 32149 6799
+ 32126 11
= 32150 32151
all 32152
+ 32149 1053
+ 1973 20
* 1049 32155
+ 32156 11
= 32154 32157
all 32158
all 32159
spec 1061 1973 3284
spec 32160 57 32161
spec 32153 1 32162
spec 32148 1 32163
subst 32125 32127 1984 32145 32164
= 1982 10175
subst 32166 1981 1981 32092 32086
subst 32125 1982 1982 32087 32167
subst 32125 1982 1984 32165 32168
mp 1985 32124 32169
intro 32170
= 1977 0
+ 1973 7061
= 32173 0
+ 1967 1
* 1049 32175
+ 32176 6652
= 32177 0
+ 1972 6652
= 32179 22667
refl 32179
law 32181
subst 32180 6652 57 6653 32182
= 32177 6827
= 32176 1063
spec 3 1967 3284
refl 32176
law 32187
subst 32185 32175 1967 32186 32188
refl 32177
law 32190
subst 32184 32176 1972 32189 32191
subst 32178 32179 1978 32183 32192
subst 32178 1978 1978 31187 32193
+ 1973 7573
+ 32176 5
= 32195 32196
+ 22712 7573
+ 32176 11
= 32198 32199
all 32200
spec 22723 1 22724
spec 32201 1 32202
spec 32197 57 32203
subst 32174 32177 1978 32194 32204
subst 16315 57 7061 7126 16317
= 1977 1046
subst 32207 1973 1973 22659 16317
subst 32172 1977 32173 32206 32208
subst 32172 32173 1978 32205 32209
mp 1979 32171 32210
intro 32211
= 1975 0
* 1049 1964
+ 32214 3784
= 32215 0
+ 1969 1071
= 32217 0
= 1971 10556
refl 1971
law 32220
subst 32219 1071 1071 4535 32221
= 32217 10175
spec 3 1969 3284
subst 13387 1970 1969 32224 10564
refl 32217
law 32226
subst 32223 1969 1970 32225 32227
subst 32218 1971 1971 32222 32228
subst 32218 1971 1973 3284 32229
+ 1969 3784
= 32231 13389
refl 32231
law 32233
subst 32232 3784 1071 3785 32234
= 32215 10193
= 32214 1063
refl 32214
law 32238
subst 32237 1964 1962 3284 32239
refl 32215
law 32241
subst 32236 32214 1969 32240 32242
subst 32216 32231 32217 32235 32243
subst 32216 32217 1973 32230 32244
* 1071 13454
+ 32214 3701
= 32246 32247
spec 7647 1958 7648
spec 32248 57 32249
subst 32213 32215 1973 32245 32250
subst 16321 1967 1967 16350 16355
subst 32213 1975 1973 32251 32252
mp 1976 32212 32253
intro 32254
= 1971 0
* 1049 1966
+ 32257 7178
= 32258 0
subst 22656 1973 1973 22659 22659
+ 1972 7178
= 32261 22667
refl 32261
law 32263
subst 32262 7178 1 7184 32264
= 32258 7188
= 32257 1063
refl 32257
law 32268
subst 32267 1966 1967 3284 32269
refl 32258
law 32271
subst 32266 32257 1972 32270 32272
subst 32259 32261 1973 32265 32273
subst 32259 1973 1973 32260 32274
+ 1970 6799
+ 32257 5
= 32276 32277
+ 10539 6799
+ 32257 11
= 32279 32280
all 32281
spec 10550 57 10551
spec 32282 1 32283
spec 32278 1 32284
subst 32256 32258 1973 32275 32285
= 1971 10175
subst 32287 1970 1970 10564 32221
subst 32256 1971 1971 32222 32288
subst 32256 1971 1973 32286 32289
mp 1974 32255 32290
intro 32291
= 1966 0
+ 1962 7061
= 32294 0
+ 23454 6652
= 32296 0
= 32296 6827
refl 32296
law 32299
subst 32298 23454 1961 23488 32300
subst 32297 23519 1967 23523 32301
subst 32297 1967 1967 22833 32302
+ 1962 7573
+ 23454 5
= 32304 32305
spec 23500 1 23501
spec 32306 57 32307
subst 32295 32296 1967 32303 32308
subst 16323 57 7061 7126 16325
= 1966 1046
subst 32311 1962 1962 10619 16325
subst 32293 1966 32294 32310 32312
subst 32293 32294 1967 32309 32313
mp 1968 32292 32314
intro 32315
= 1964 0
* 1049 1159
+ 32318 3784
= 32319 0
+ 1863 1071
= 32321 0
= 1960 8951
refl 1960
law 32324
subst 32323 1071 1071 4535 32325
= 32321 10175
spec 3 1863 3284
subst 18750 1864 1863 32328 16019
refl 32321
law 32330
subst 32327 1863 1864 32329 32331
subst 32322 1960 1960 32326 32332
subst 32322 1960 1962 3284 32333
+ 1863 3784
= 32335 12022
refl 32335
law 32337
subst 32336 3784 1071 3785 32338
= 32319 10193
= 32318 1063
refl 32318
law 32342
subst 32341 1159 1155 3284 32343
refl 32319
law 32345
subst 32340 32318 1863 32344 32346
subst 32320 32335 32321 32339 32347
subst 32320 32321 1962 32334 32348
* 1071 8069
+ 32318 3701
= 32350 32351
spec 7647 1091 7648
spec 32352 57 32353
subst 32317 32319 1962 32349 32354
subst 16329 1958 1958 10674 16340
subst 32317 1964 1962 32355 32356
mp 1965 32316 32357
intro 32358
= 1960 0
+ 13449 7178
= 32361 0
+ 1961 7178
= 32363 13454
refl 32363
law 32365
subst 32364 7178 1 7184 32366
= 32361 7188
refl 32361
law 32369
subst 32368 13449 1961 13461 32370
subst 32362 32363 1962 32367 32371
subst 32362 1962 1962 13453 32372
+ 1864 6799
+ 13449 5
= 32374 32375
+ 12552 6799
+ 13449 11
= 32377 32378
all 32379
spec 12563 57 12564
spec 32380 1 32381
spec 32376 1 32382
subst 32360 32361 1962 32373 32383
= 1960 10175
subst 32385 1864 1864 16019 32325
subst 32360 1960 1960 32326 32386
subst 32360 1960 1962 32384 32387
mp 1963 32359 32388
intro 32389
= 1957 0
+ 1155 7061
= 32392 0
+ 30529 6652
= 32394 0
= 32394 6827
refl 32394
law 32397
subst 32396 30529 1154 30536 32398
subst 32395 23567 1958 23571 32399
subst 32395 1958 1958 23566 32400
+ 1155 7573
+ 30529 5
= 32402 32403
spec 30548 1 30549
spec 32404 57 32405
subst 32393 32394 1958 32401 32406
subst 16331 57 7061 7126 16333
= 1957 1046
subst 32409 1155 1155 8994 16333
subst 32391 1957 32392 32408 32410
subst 32391 32392 1958 32407 32411
mp 1959 32390 32412
intro 32413
* 1049 1953
+ 32415 6652
= 32416 0
= 0 1860
subst 32418 1860 1860 10865 10865
+ 1854 6652
+ 1854 0
= 32420 32421
refl 32420
law 32423
subst 32422 6652 57 6653 32424
= 32416 6827
= 32415 1063
refl 32415
law 32428
subst 32427 1953 1849 3284 32429
refl 32416
law 32431
subst 32426 32415 1854 32430 32432
subst 32417 32420 1860 32425 32433
subst 32417 1860 1860 32419 32434
+ 1932 14827
+ 32415 5
= 32436 32437
+ 1931 8
+ 32439 14827
+ 32415 11
= 32440 32441
all 32442
+ 32439 1053
+ 1926 20
* 1049 32445
+ 32446 11
= 32444 32447
all 32448
all 32449
spec 1061 1926 3284
spec 32450 1744 32451
spec 32443 1 32452
spec 32438 57 32453
subst 13755 32416 1860 32435 32454
subst 13757 1943 1943 11323 13759
subst 13762 1932 1932 13819 13759
subst 13755 1955 1955 32456 32457
subst 13755 1955 1860 32455 32458
mp 1956 32414 32459
intro 32460
= 1953 0
* 1049 1951
+ 32463 3487
= 32464 0
= 0 1849
subst 32466 1849 1849 10850 10850
+ 1843 3487
+ 1843 0
= 32468 32469
refl 32468
law 32471
subst 32470 3487 57 3491 32472
= 32464 6960
= 32463 1063
refl 32463
law 32476
subst 32475 1951 1838 3284 32477
refl 32464
law 32479
subst 32474 32463 1843 32478 32480
subst 32465 32468 1849 32473 32481
subst 32465 1849 1849 32467 32482
+ 1926 10485
+ 32463 222
= 32484 32485
+ 1920 8
+ 32487 10485
+ 32463 11
= 32488 32489
all 32490
+ 32487 1053
+ 1915 20
* 1049 32493
+ 32494 11
= 32492 32495
all 32496
all 32497
spec 1061 1915 3284
spec 32498 1736 32499
spec 32491 57 32500
spec 32486 1 32501
subst 32462 32464 1849 32483 32502
+ 1926 0
= 1953 32504
refl 1953
law 32506
subst 32505 1744 1744 11308 32507
= 1953 14893
subst 32509 1926 1926 13804 32507
subst 32462 1953 1953 32508 32510
subst 32462 1953 1849 32503 32511
mp 1954 32461 32512
intro 32513
= 1951 0
* 1049 1949
+ 32516 3487
= 32517 0
= 0 1838
subst 32519 1838 1838 10835 10835
+ 1663 3487
= 32521 7917
refl 32521
law 32523
subst 32522 3487 57 3491 32524
= 32517 6960
= 32516 1063
refl 32516
law 32528
subst 32527 1949 1656 3284 32529
refl 32517
law 32531
subst 32526 32516 1663 32530 32532
subst 32518 32521 1838 32525 32533
subst 32518 1838 1838 32520 32534
+ 1915 7446
+ 32516 222
= 32536 32537
+ 12122 7446
+ 32516 11
= 32539 32540
all 32541
spec 12133 1146 12134
spec 32542 57 32543
spec 32538 1 32544
subst 32515 32517 1838 32535 32545
+ 1915 0
= 1951 32547
refl 1951
law 32549
subst 32548 1736 1736 8904 32550
= 1951 10561
subst 32552 1915 1915 13789 32550
subst 32515 1951 1951 32551 32553
subst 32515 1951 1838 32546 32554
mp 1952 32514 32555
intro 32556
= 1949 0
* 1049 1947
+ 32559 1069
= 32560 0
= 32560 6902
= 32559 1063
refl 32559
law 32564
subst 32563 1947 1645 3284 32565
refl 32560
law 32567
subst 32562 32559 1652 32566 32568
subst 32561 7992 7969 7997 32569
subst 32561 7969 1656 7991 32570
+ 1904 7503
+ 32559 222
= 32572 32573
+ 12174 7503
+ 32559 11
= 32575 32576
all 32577
spec 12185 1106 12186
spec 32578 57 32579
spec 32574 57 32580
subst 32558 32560 1656 32571 32581
= 1949 12191
refl 1949
law 32584
subst 32583 1146 1146 7500 32585
= 1949 10616
subst 32587 1904 1904 11488 32585
subst 32558 1949 1949 32586 32588
subst 32558 1949 1656 32582 32589
mp 1950 32557 32590
intro 32591
= 1947 0
* 1049 1945
+ 32594 7178
= 32595 0
+ 1644 7178
= 32597 7461
refl 32597
law 32599
subst 32598 7178 1 7184 32600
= 32595 7188
= 32594 1063
refl 32594
law 32604
subst 32603 1945 1330 3284 32605
refl 32595
law 32607
subst 32602 32594 1644 32606 32608
subst 32596 32597 1645 32601 32609
subst 32596 1645 1645 8053 32610
+ 1110 8084
+ 32594 5
= 32612 32613
+ 15324 8084
+ 32594 11
= 32615 32616
all 32617
spec 15335 1102 15336
spec 32618 1 32619
spec 32614 1 32620
subst 32593 32595 1645 32611 32621
= 1947 8365
refl 1947
law 32624
subst 32623 1106 1106 8382 32625
= 1947 10671
subst 32627 1110 1110 11473 32625
subst 32593 1947 1947 32626 32628
subst 32593 1947 1645 32622 32629
mp 1948 32592 32630
intro 32631
= 1945 0
+ 29958 6652
= 32634 0
= 0 1330
subst 32636 1330 1330 5114 5114
+ 1090 6652
= 32638 7518
refl 32638
law 32640
subst 32639 6652 57 6653 32641
= 32634 6827
refl 32634
law 32644
subst 32643 29958 1090 29986 32645
subst 32635 32638 1330 32642 32646
subst 32635 1330 1330 32637 32647
+ 1106 6799
+ 29958 5
= 32649 32650
spec 29998 1 29999
spec 32651 57 32652
subst 32633 32634 1330 32648 32653
= 1945 3768
refl 1945
law 32656
subst 32655 1102 1102 3797 32657
= 1945 15053
subst 32659 1106 1106 8382 32657
subst 32633 1945 1945 32658 32660
subst 32633 1945 1330 32654 32661
mp 1946 32632 32662
intro 32663
= 1942 0
+ 1940 7061
= 32666 0
+ 15828 6652
= 32668 0
= 32668 6827
refl 32668
law 32671
subst 32670 15828 1939 15862 32672
subst 32669 15934 1943 15938 32673
subst 32669 1943 1943 15163 32674
+ 1940 7573
+ 15828 5
= 32676 32677
spec 15874 1 15875
spec 32678 57 32679
subst 32667 32668 1943 32675 32680
subst 11292 57 7061 7126 11294
= 1942 1046
subst 32683 1940 1940 14431 11294
subst 32665 1942 32666 32682 32684
subst 32665 32666 1943 32681 32685
mp 1944 32664 32686
intro 32687
= 1938 0
* 1049 1936
+ 32690 7605
= 32691 0
= 0 1940
spec 3 1939 3284
subst 32693 1940 1939 32694 14431
subst 14429 1939 1940 32695 14431
subst 14422 14423 14423 14428 32696
subst 14422 14423 1940 14424 32697
+ 1939 7605
= 32699 14827
refl 32699
law 32701
subst 32700 7605 1 7624 32702
= 32691 7628
= 32690 1063
refl 32690
law 32706
subst 32705 1936 1744 3284 32707
refl 32691
law 32709
subst 32704 32690 1939 32708 32710
subst 32692 32699 1940 32703 32711
subst 32692 1940 1940 32698 32712
* 1071 10485
+ 32690 3701
= 32714 32715
spec 7647 1736 7648
spec 32716 1 32717
subst 32689 32691 1940 32713 32718
subst 11298 1744 1744 11308 11313
subst 32689 1938 1940 32719 32720
mp 1941 32688 32721
intro 32722
= 1936 0
* 1049 1738
+ 32725 7605
= 32726 0
spec 3 1743 3284
subst 15983 1744 1743 32728 11308
subst 11306 1743 1744 32729 11308
subst 11299 11300 11300 11305 32730
subst 11299 11300 1744 11301 32731
+ 1743 7605
= 32733 10485
refl 32733
law 32735
subst 32734 7605 1 7624 32736
= 32726 7628
= 32725 1063
refl 32725
law 32740
subst 32739 1738 1736 3284 32741
refl 32726
law 32743
subst 32738 32725 1743 32742 32744
subst 32727 32733 1744 32737 32745
subst 32727 1744 1744 32732 32746
* 1071 7446
+ 32725 3701
= 32748 32749
spec 7647 1146 7648
spec 32750 1 32751
subst 32724 32726 1744 32747 32752
subst 8894 1736 1736 8904 8909
subst 32724 1936 1744 32753 32754
mp 1937 32723 32755
intro 32756
= 1934 0
* 1049 1923
+ 32759 3784
= 32760 0
+ 1928 1071
= 32762 0
+ 1929 0
= 1930 32764
refl 1930
law 32766
subst 32765 1071 1071 4535 32767
= 32762 10175
= 0 1929
spec 3 1928 3284
refl 1929
law 32772
subst 32770 1929 1928 32771 32773
refl 32762
law 32775
subst 32769 1928 1929 32774 32776
subst 32763 1930 1930 32768 32777
subst 32763 1930 1932 3284 32778
+ 1928 3784
= 32780 31537
refl 32780
law 32782
subst 32781 3784 1071 3785 32783
= 32760 10193
= 32759 1063
refl 32759
law 32787
subst 32786 1923 1921 3284 32788
refl 32760
law 32790
subst 32785 32759 1928 32789 32791
subst 32761 32780 32762 32784 32792
subst 32761 32762 1932 32779 32793
* 1071 31591
+ 32759 3701
= 32795 32796
spec 7647 1915 7648
spec 32797 57 32798
subst 32758 32760 1932 32794 32799
subst 13772 1926 1926 13804 13809
subst 32758 1934 1932 32800 32801
mp 1935 32757 32802
intro 32803
= 1930 0
+ 31516 7178
= 32806 0
+ 1931 7178
= 32808 31521
refl 32808
law 32810
subst 32809 7178 1 7184 32811
= 32806 7188
refl 32806
law 32814
subst 32813 31516 1931 31528 32815
subst 32807 32808 1932 32812 32816
subst 32807 1932 1932 31520 32817
+ 1929 6799
+ 31516 5
= 32819 32820
+ 1928 8
+ 32822 6799
+ 31516 11
= 32823 32824
all 32825
+ 32822 1053
+ 1921 20
* 1049 32828
+ 32829 11
= 32827 32830
all 32831
all 32832
spec 1061 1921 3284
spec 32833 57 32834
spec 32826 1 32835
spec 32821 1 32836
subst 32805 32806 1932 32818 32837
= 1930 10175
subst 32839 1929 1929 32773 32767
subst 32805 1930 1930 32768 32840
subst 32805 1930 1932 32838 32841
mp 1933 32804 32842
intro 32843
= 1925 0
+ 1921 7061
= 32846 0
+ 1915 1
* 1049 32848
+ 32849 6652
= 32850 0
= 0 1926
subst 32852 1926 1926 13804 13804
+ 1920 6652
= 32854 31591
refl 32854
law 32856
subst 32855 6652 57 6653 32857
= 32850 6827
= 32849 1063
spec 3 1915 3284
refl 32849
law 32862
subst 32860 32848 1915 32861 32863
refl 32850
law 32865
subst 32859 32849 1920 32864 32866
subst 32851 32854 1926 32858 32867
subst 32851 1926 1926 32853 32868
+ 1921 7573
+ 32849 5
= 32870 32871
+ 32487 7573
+ 32849 11
= 32873 32874
all 32875
spec 32498 1 32499
spec 32876 1 32877
spec 32872 57 32878
subst 32847 32850 1926 32869 32879
subst 13775 57 7061 7126 13777
= 1925 1046
subst 32882 1921 1921 31589 13777
subst 32845 1925 32846 32881 32883
subst 32845 32846 1926 32880 32884
mp 1927 32844 32885
intro 32886
= 1923 0
+ 13268 3784
= 32889 0
+ 1917 1071
= 32891 0
= 1919 11436
refl 1919
law 32894
subst 32893 1071 1071 4535 32895
= 32891 10175
refl 32891
law 32898
subst 32897 1917 1918 13280 32899
subst 32892 1919 1919 32896 32900
subst 32892 1919 1921 3284 32901
+ 1917 3784
= 32903 12387
refl 32903
law 32905
subst 32904 3784 1071 3785 32906
= 32889 10193
refl 32889
law 32909
subst 32908 13268 1917 13293 32910
subst 32890 32903 32891 32907 32911
subst 32890 32891 1921 32902 32912
spec 13301 57 13302
subst 32888 32889 1921 32913 32914
subst 13781 1915 1915 13789 13794
subst 32888 1923 1921 32915 32916
mp 1924 32887 32917
intro 32918
= 1919 0
+ 31584 7178
= 32921 0
+ 1920 7178
= 32923 31591
refl 32923
law 32925
subst 32924 7178 1 7184 32926
= 32921 7188
refl 32921
law 32929
subst 32928 31584 1920 31598 32930
subst 32922 32923 1921 32927 32931
subst 32922 1921 1921 31590 32932
+ 1918 6799
+ 31584 5
= 32934 32935
+ 12071 6799
+ 31584 11
= 32937 32938
all 32939
spec 12082 57 12083
spec 32940 1 32941
spec 32936 1 32942
subst 32920 32921 1921 32933 32943
= 1919 10175
subst 32945 1918 1918 12385 32895
subst 32920 1919 1919 32896 32946
subst 32920 1919 1921 32944 32947
mp 1922 32919 32948
intro 32949
= 1914 0
+ 1910 7061
= 32952 0
+ 1904 1
* 1049 32954
+ 32955 6652
= 32956 0
= 0 1915
subst 32958 1915 1915 13789 13789
+ 1909 6652
= 32960 12463
refl 32960
law 32962
subst 32961 6652 57 6653 32963
= 32956 6827
= 32955 1063
spec 3 1904 3284
refl 32955
law 32968
subst 32966 32954 1904 32967 32969
refl 32956
law 32971
subst 32965 32955 1909 32970 32972
subst 32957 32960 1915 32964 32973
subst 32957 1915 1915 32959 32974
+ 1910 7573
+ 32955 5
= 32976 32977
+ 12122 7573
+ 32955 11
= 32979 32980
all 32981
spec 12133 1 12134
spec 32982 1 32983
spec 32978 57 32984
subst 32953 32956 1915 32975 32985
subst 13783 57 7061 7126 13785
= 1914 1046
subst 32988 1910 1910 11503 13785
subst 32951 1914 32952 32987 32989
subst 32951 32952 1915 32986 32990
mp 1916 32950 32991
intro 32992
= 1912 0
+ 31470 3784
= 32995 0
+ 1906 1071
= 32997 0
= 1908 19076
refl 1908
law 33000
subst 32999 1071 1071 4535 33001
= 32997 10175
refl 32997
law 33004
subst 33003 1906 1907 31482 33005
subst 32998 1908 1908 33002 33006
subst 32998 1908 1910 3284 33007
+ 1906 3784
= 33009 12479
refl 33009
law 33011
subst 33010 3784 1071 3785 33012
= 32995 10193
refl 32995
law 33015
subst 33014 31470 1906 31495 33016
subst 32996 33009 32997 33013 33017
subst 32996 32997 1910 33008 33018
spec 31503 57 31504
subst 32994 32995 1910 33019 33020
subst 11454 1904 1904 11488 11493
subst 32994 1912 1910 33021 33022
mp 1913 32993 33023
intro 33024
= 1908 0
+ 12458 7178
= 33027 0
+ 1909 7178
= 33029 12463
refl 33029
law 33031
subst 33030 7178 1 7184 33032
= 33027 7188
refl 33027
law 33035
subst 33034 12458 1909 12470 33036
subst 33028 33029 1910 33033 33037
subst 33028 1910 1910 12462 33038
+ 1907 6799
+ 12458 5
= 33040 33041
+ 12498 6799
+ 12458 11
= 33043 33044
all 33045
spec 12509 57 12510
spec 33046 1 33047
spec 33042 1 33048
subst 33026 33027 1910 33039 33049
= 1908 10175
subst 33051 1907 1907 30955 33001
subst 33026 1908 1908 33002 33052
subst 33026 1908 1910 33050 33053
mp 1911 33025 33054
intro 33055
= 1903 0
+ 1733 7061
= 33058 0
+ 29788 6652
= 33060 0
= 33060 6827
refl 33060
law 33063
subst 33062 29788 1732 29795 33064
subst 33061 29825 1904 29829 33065
subst 33061 1904 1904 22799 33066
+ 1733 7573
+ 29788 5
= 33068 33069
spec 29807 1 29808
spec 33070 57 33071
subst 33059 33060 1904 33067 33072
subst 11457 57 7061 7126 11459
= 1903 1046
subst 33075 1733 1733 12586 11459
subst 33057 1903 33058 33074 33076
subst 33057 33058 1904 33073 33077
mp 1905 33056 33078
intro 33079
= 1901 0
* 1049 1116
+ 33082 7605
= 33083 0
spec 3 1732 3284
subst 12584 1733 1732 33085 12586
subst 19089 1732 1733 33086 12586
subst 19084 12452 12452 19088 33087
subst 19084 12452 1733 12486 33088
+ 1732 7605
= 33090 12589
refl 33090
law 33092
subst 33091 7605 1 7624 33093
= 33083 7628
= 33082 1063
refl 33082
law 33097
subst 33096 1116 1110 3284 33098
refl 33083
law 33100
subst 33095 33082 1732 33099 33101
subst 33084 33090 1733 33094 33102
subst 33084 1733 1733 33089 33103
* 1071 7503
+ 33082 3701
= 33105 33106
spec 7647 1106 7648
spec 33107 1 33108
subst 33081 33083 1733 33104 33109
subst 11463 1110 1110 11473 11478
subst 33081 1901 1733 33110 33111
mp 1902 33080 33112
intro 33113
* 1049 1897
+ 33115 1069
= 33116 0
+ 1776 1049
= 33118 0
* 1049 1773
+ 33120 1
= 33121 0
= 0 1780
subst 33123 1780 1780 8470 8470
+ 1779 0
= 1780 33125
subst 33126 1 1 3709 8470
= 33121 2
= 33120 1063
refl 33120
law 33130
subst 33129 1773 1774 3284 33131
refl 33121
law 33133
subst 33128 33120 1779 33132 33134
subst 33122 1780 1780 33127 33135
subst 33122 1780 1780 33124 33136
spec 1067 1769 3284
subst 33119 33121 1780 33137 33138
+ 1776 1069
+ 1776 0
= 33140 33141
refl 33140
law 33143
subst 33142 1069 1049 6898 33144
= 33116 6902
= 33115 1063
refl 33115
law 33148
subst 33147 1897 1769 3284 33149
refl 33116
law 33151
subst 33146 33115 1776 33150 33152
subst 33117 33140 33118 33145 33153
subst 33117 33118 1780 33139 33154
+ 1860 11927
+ 33115 222
= 33156 33157
+ 1854 8
+ 33159 11927
+ 33115 11
= 33160 33161
all 33162
+ 33159 1053
+ 1849 20
* 1049 33165
+ 33166 11
= 33164 33167
all 33168
all 33169
spec 1061 1849 3284
spec 33170 1878 33171
spec 33163 57 33172
spec 33158 57 33173
subst 10778 33116 1780 33155 33174
subst 10780 1889 1889 9039 10782
subst 10785 1860 1860 10865 10782
subst 10778 1899 1899 33176 33177
subst 10778 1899 1780 33175 33178
mp 1900 33114 33179
intro 33180
= 1897 0
* 1049 1895
+ 33183 1069
= 33184 0
+ 1765 1049
= 33186 0
* 1049 1762
+ 33188 1
= 33189 0
= 0 1769
refl 1769
law 33192
subst 33191 1769 1769 33193 33193
+ 1768 0
= 1769 33195
subst 33196 1 1 3709 33193
= 33189 2
= 33188 1063
refl 33188
law 33200
subst 33199 1762 1763 3284 33201
refl 33189
law 33203
subst 33198 33188 1768 33202 33204
subst 33190 1769 1769 33197 33205
subst 33190 1769 1769 33194 33206
spec 1067 1758 3284
subst 33187 33189 1769 33207 33208
+ 1765 1069
= 33210 17654
refl 33210
law 33212
subst 33211 1069 1049 6898 33213
= 33184 6902
= 33183 1063
refl 33183
law 33217
subst 33216 1895 1758 3284 33218
refl 33184
law 33220
subst 33215 33183 1765 33219 33221
subst 33185 33210 33186 33214 33222
subst 33185 33186 1769 33209 33223
+ 1849 11968
+ 33183 222
= 33225 33226
+ 1843 8
+ 33228 11968
+ 33183 11
= 33229 33230
all 33231
+ 33228 1053
+ 1838 20
* 1049 33234
+ 33235 11
= 33233 33236
all 33237
all 33238
spec 1061 1838 3284
spec 33239 1867 33240
spec 33232 57 33241
spec 33227 57 33242
subst 33182 33184 1769 33224 33243
+ 1849 0
= 1897 33245
refl 1897
law 33247
subst 33246 1878 1878 9024 33248
= 1897 11994
subst 33250 1849 1849 10850 33248
subst 33182 1897 1897 33249 33251
subst 33182 1897 1769 33244 33252
mp 1898 33181 33253
intro 33254
= 1895 0
* 1049 1893
+ 33257 1069
= 33258 0
= 33258 6902
= 33257 1063
refl 33257
law 33262
subst 33261 1893 1747 3284 33263
refl 33258
law 33265
subst 33260 33257 1754 33264 33266
subst 33259 17735 17713 17740 33267
subst 33259 17713 1758 17734 33268
+ 1838 12022
+ 33257 222
= 33270 33271
+ 1663 8
+ 33273 12022
+ 33257 11
= 33274 33275
all 33276
+ 33273 1053
+ 1656 20
* 1049 33279
+ 33280 11
= 33278 33281
all 33282
all 33283
spec 1061 1656 3284
spec 33284 1155 33285
spec 33277 57 33286
spec 33272 57 33287
subst 33256 33258 1758 33269 33288
+ 1838 0
= 1895 33290
refl 1895
law 33292
subst 33291 1867 1867 9009 33293
= 1895 12047
subst 33295 1838 1838 10835 33293
subst 33256 1895 1895 33294 33296
subst 33256 1895 1758 33289 33297
mp 1896 33255 33298
intro 33299
= 1893 0
* 1049 1891
+ 33302 7178
= 33303 0
+ 1746 7178
= 33305 17840
refl 33305
law 33307
subst 33306 7178 1 7184 33308
= 33303 7188
= 33302 1063
refl 33302
law 33312
subst 33311 1891 1741 3284 33313
refl 33303
law 33315
subst 33310 33302 1746 33314 33316
subst 33304 33305 1747 33309 33317
subst 33304 1747 1747 17839 33318
+ 1656 8069
+ 33302 5
= 33320 33321
+ 7314 8069
+ 33302 11
= 33323 33324
all 33325
spec 7325 1091 7326
spec 33326 1 33327
spec 33322 1 33328
subst 33301 33303 1747 33319 33329
= 1893 5077
refl 1893
law 33332
subst 33331 1155 1155 8994 33333
= 1893 12093
subst 33335 1656 1656 7976 33333
subst 33301 1893 1893 33334 33336
subst 33301 1893 1747 33330 33337
mp 1894 33300 33338
intro 33339
= 1891 0
* 1049 1716
+ 33342 3487
= 33343 0
= 33343 6960
= 33342 1063
refl 33342
law 33347
subst 33346 1716 1146 3284 33348
refl 33343
law 33350
subst 33345 33342 1735 33349 33351
subst 33344 25237 1741 25241 33352
subst 33344 1741 1741 25236 33353
+ 1650 7518
+ 33342 222
= 33355 33356
+ 7389 7518
+ 33342 11
= 33358 33359
all 33360
spec 7400 1085 7401
spec 33361 57 33362
spec 33357 1 33363
subst 33341 33343 1741 33354 33364
= 1891 7406
refl 1891
law 33367
subst 33366 1091 1091 8979 33368
= 1891 12143
subst 33370 1650 1650 5129 33368
subst 33341 1891 1891 33369 33371
subst 33341 1891 1741 33365 33372
mp 1892 33340 33373
intro 33374
= 1888 0
+ 1884 7061
= 33377 0
+ 13313 6652
= 33379 0
= 33379 6827
refl 33379
law 33382
subst 33381 13313 1883 13348 33383
subst 33380 13509 1889 13513 33384
subst 33380 1889 1889 12631 33385
+ 1884 7573
+ 13313 5
= 33387 33388
spec 13360 1 13361
spec 33389 57 33390
subst 33378 33379 1889 33386 33391
subst 8934 57 7061 7126 8936
= 1888 1046
subst 33394 1884 1884 11753 8936
subst 33376 1888 33377 33393 33395
subst 33376 33377 1889 33392 33396
mp 1890 33375 33397
intro 33398
= 1886 0
* 1049 1875
+ 33401 3784
= 33402 0
+ 1880 1071
= 33404 0
+ 1881 0
= 1882 33406
refl 1882
law 33408
subst 33407 1071 1071 4535 33409
= 33404 10175
= 0 1881
spec 3 1880 3284
refl 1881
law 33414
subst 33412 1881 1880 33413 33415
refl 33404
law 33417
subst 33411 1880 1881 33416 33418
subst 33405 1882 1882 33410 33419
subst 33405 1882 1884 3284 33420
+ 1880 3784
+ 1880 0
= 33422 33423
refl 33422
law 33425
subst 33424 3784 1071 3785 33426
= 33402 10193
= 33401 1063
refl 33401
law 33430
subst 33429 1875 1873 3284 33431
refl 33402
law 33433
subst 33428 33401 1880 33432 33434
subst 33403 33422 33404 33427 33435
subst 33403 33404 1884 33421 33436
* 1071 11968
+ 33401 3701
= 33438 33439
spec 7647 1867 7648
spec 33440 57 33441
subst 33400 33402 1884 33437 33442
subst 8940 1878 1878 9024 9029
subst 33400 1886 1884 33443 33444
mp 1887 33399 33445
intro 33446
= 1882 0
* 1049 1877
+ 33449 7178
= 33450 0
= 0 1884
subst 33452 1884 1884 11753 11753
+ 1883 7178
= 33454 11927
refl 33454
law 33456
subst 33455 7178 1 7184 33457
= 33450 7188
= 33449 1063
refl 33449
law 33461
subst 33460 1877 1878 3284 33462
refl 33450
law 33464
subst 33459 33449 1883 33463 33465
subst 33451 33454 1884 33458 33466
subst 33451 1884 1884 33453 33467
+ 1881 6799
+ 33449 5
= 33469 33470
+ 1880 8
+ 33472 6799
+ 33449 11
= 33473 33474
all 33475
+ 33472 1053
+ 1873 20
* 1049 33478
+ 33479 11
= 33477 33480
all 33481
all 33482
spec 1061 1873 3284
spec 33483 57 33484
spec 33476 1 33485
spec 33471 1 33486
subst 33448 33450 1884 33468 33487
= 1882 10175
subst 33489 1881 1881 33415 33409
subst 33448 1882 1882 33410 33490
subst 33448 1882 1884 33488 33491
mp 1885 33447 33492
intro 33493
= 1877 0
+ 1873 7061
= 33496 0
+ 13379 6652
= 33498 0
+ 1872 6652
= 33500 11968
refl 33500
law 33502
subst 33501 6652 57 6653 33503
= 33498 6827
refl 33498
law 33506
subst 33505 13379 1872 13414 33507
subst 33499 33500 1878 33504 33508
subst 33499 1878 1878 13558 33509
+ 1873 7573
+ 13379 5
= 33511 33512
spec 13426 1 13427
spec 33513 57 33514
subst 33497 33498 1878 33510 33515
subst 8943 57 7061 7126 8945
= 1877 1046
refl 1873
law 33519
subst 33518 1873 1873 33520 8945
subst 33495 1877 33496 33517 33521
subst 33495 33496 1878 33516 33522
mp 1879 33494 33523
intro 33524
= 1875 0
* 1049 1862
+ 33527 3784
= 33528 0
+ 1869 1071
= 33530 0
= 1871 14233
refl 1871
law 33533
subst 33532 1071 1071 4535 33534
= 33530 10175
spec 3 1869 3284
subst 18684 1870 1869 33537 15973
refl 33530
law 33539
subst 33536 1869 1870 33538 33540
subst 33531 1871 1871 33535 33541
subst 33531 1871 1873 3284 33542
+ 1869 3784
= 33544 18686
refl 33544
law 33546
subst 33545 3784 1071 3785 33547
= 33528 10193
= 33527 1063
refl 33527
law 33551
subst 33550 1862 1864 3284 33552
refl 33528
law 33554
subst 33549 33527 1869 33553 33555
subst 33529 33544 33530 33548 33556
subst 33529 33530 1873 33543 33557
* 1071 12022
+ 33527 3701
= 33559 33560
spec 7647 1155 7648
spec 33561 57 33562
subst 33526 33528 1873 33558 33563
subst 8949 1867 1867 9009 9014
subst 33526 1875 1873 33564 33565
mp 1876 33525 33566
intro 33567
= 1871 0
* 1049 1866
+ 33570 7178
= 33571 0
= 0 1873
subst 33573 1873 1873 33520 33520
+ 1872 7178
= 33575 11968
refl 33575
law 33577
subst 33576 7178 1 7184 33578
= 33571 7188
= 33570 1063
refl 33570
law 33582
subst 33581 1866 1867 3284 33583
refl 33571
law 33585
subst 33580 33570 1872 33584 33586
subst 33572 33575 1873 33579 33587
subst 33572 1873 1873 33574 33588
+ 1870 6799
+ 33570 5
= 33590 33591
+ 15953 6799
+ 33570 11
= 33593 33594
all 33595
spec 15964 57 15965
spec 33596 1 33597
spec 33592 1 33598
subst 33569 33571 1873 33589 33599
= 1871 10175
subst 33601 1870 1870 15973 33534
subst 33569 1871 1871 33535 33602
subst 33569 1871 1873 33600 33603
mp 1874 33568 33604
intro 33605
= 1866 0
+ 1864 7061
= 33608 0
+ 13444 6652
= 33610 0
= 33610 6827
refl 33610
law 33613
subst 33612 13444 1863 13478 33614
subst 33611 13612 1867 13616 33615
subst 33611 1867 1867 13611 33616
+ 1864 7573
+ 13444 5
= 33618 33619
spec 13490 1 13491
spec 33620 57 33621
subst 33609 33610 1867 33617 33622
subst 8952 57 7061 7126 8954
= 1866 1046
subst 33625 1864 1864 16019 8954
subst 33607 1866 33608 33624 33626
subst 33607 33608 1867 33623 33627
mp 1868 33606 33628
intro 33629
= 1862 0
+ 32318 7605
= 33632 0
= 1864 0
+ 1864 1
spec 3 1864 3284
= 33635 8951
refl 33635
law 33638
subst 33637 1 1 3709 33639
= 1864 2
subst 33641 1863 1864 32329 16019
subst 33634 33635 33635 33640 33642
subst 33634 33635 1864 33636 33643
+ 1863 7605
= 33645 12022
refl 33645
law 33647
subst 33646 7605 1 7624 33648
= 33632 7628
refl 33632
law 33651
subst 33650 32318 1863 32344 33652
subst 33633 33645 1864 33649 33653
subst 33633 1864 1864 33644 33654
spec 32352 1 32353
subst 33631 33632 1864 33655 33656
subst 8958 1155 1155 8994 8999
subst 33631 1862 1864 33657 33658
mp 1865 33630 33659
intro 33660
= 1859 0
+ 1855 7061
= 33663 0
+ 1849 1
* 1049 33665
+ 33666 6652
= 33667 0
= 33667 6827
= 33666 1063
spec 3 1849 3284
refl 33666
law 33672
subst 33670 33665 1849 33671 33673
refl 33667
law 33675
subst 33669 33666 1854 33674 33676
subst 33668 32420 1860 32425 33677
subst 33668 1860 1860 32419 33678
+ 1855 7573
+ 33666 5
= 33680 33681
+ 33159 7573
+ 33666 11
= 33683 33684
all 33685
spec 33170 1 33171
spec 33686 1 33687
spec 33682 57 33688
subst 33664 33667 1860 33679 33689
subst 10788 57 7061 7126 10790
= 1859 1046
refl 1855
law 33693
subst 33692 1855 1855 33694 10790
subst 33662 1859 33663 33691 33695
subst 33662 33663 1860 33690 33696
mp 1861 33661 33697
intro 33698
= 1857 0
* 1049 1846
+ 33701 3784
= 33702 0
+ 1851 1071
= 33704 0
+ 1852 0
= 1853 33706
refl 1853
law 33708
subst 33707 1071 1071 4535 33709
= 33704 10175
= 0 1852
spec 3 1851 3284
refl 1852
law 33714
subst 33712 1852 1851 33713 33715
refl 33704
law 33717
subst 33711 1851 1852 33716 33718
subst 33705 1853 1853 33710 33719
subst 33705 1853 1855 3284 33720
+ 1851 3784
+ 1851 0
= 33722 33723
refl 33722
law 33725
subst 33724 3784 1071 3785 33726
= 33702 10193
= 33701 1063
refl 33701
law 33730
subst 33729 1846 1844 3284 33731
refl 33702
law 33733
subst 33728 33701 1851 33732 33734
subst 33703 33722 33704 33727 33735
subst 33703 33704 1855 33721 33736
* 1071 32469
+ 33701 3701
= 33738 33739
spec 7647 1838 7648
spec 33740 57 33741
subst 33700 33702 1855 33737 33742
subst 10794 1849 1849 10850 10855
subst 33700 1857 1855 33743 33744
mp 1858 33699 33745
intro 33746
= 1853 0
* 1049 1848
+ 33749 7178
= 33750 0
= 0 1855
subst 33752 1855 1855 33694 33694
+ 1854 7178
= 33754 32421
refl 33754
law 33756
subst 33755 7178 1 7184 33757
= 33750 7188
= 33749 1063
refl 33749
law 33761
subst 33760 1848 1849 3284 33762
refl 33750
law 33764
subst 33759 33749 1854 33763 33765
subst 33751 33754 1855 33758 33766
subst 33751 1855 1855 33753 33767
+ 1852 6799
+ 33749 5
= 33769 33770
+ 1851 8
+ 33772 6799
+ 33749 11
= 33773 33774
all 33775
+ 33772 1053
+ 1844 20
* 1049 33778
+ 33779 11
= 33777 33780
all 33781
all 33782
spec 1061 1844 3284
spec 33783 57 33784
spec 33776 1 33785
spec 33771 1 33786
subst 33748 33750 1855 33768 33787
= 1853 10175
subst 33789 1852 1852 33715 33709
subst 33748 1853 1853 33710 33790
subst 33748 1853 1855 33788 33791
mp 1856 33747 33792
intro 33793
= 1848 0
+ 1844 7061
= 33796 0
+ 1838 1
* 1049 33798
+ 33799 6652
= 33800 0
+ 1843 6652
= 33802 32469
refl 33802
law 33804
subst 33803 6652 57 6653 33805
= 33800 6827
= 33799 1063
spec 3 1838 3284
refl 33799
law 33810
subst 33808 33798 1838 33809 33811
refl 33800
law 33813
subst 33807 33799 1843 33812 33814
subst 33801 33802 1849 33806 33815
subst 33801 1849 1849 32467 33816
+ 1844 7573
+ 33799 5
= 33818 33819
+ 33228 7573
+ 33799 11
= 33821 33822
all 33823
spec 33239 1 33240
spec 33824 1 33825
spec 33820 57 33826
subst 33797 33800 1849 33817 33827
subst 10797 57 7061 7126 10799
= 1848 1046
refl 1844
law 33831
subst 33830 1844 1844 33832 10799
subst 33795 1848 33796 33829 33833
subst 33795 33796 1849 33828 33834
mp 1850 33794 33835
intro 33836
= 1846 0
* 1049 1835
+ 33839 3784
= 33840 0
+ 1840 1071
= 33842 0
+ 1841 0
= 1842 33844
refl 1842
law 33846
subst 33845 1071 1071 4535 33847
= 33842 10175
= 0 1841
spec 3 1840 3284
refl 1841
law 33852
subst 33850 1841 1840 33851 33853
refl 33842
law 33855
subst 33849 1840 1841 33854 33856
subst 33843 1842 1842 33848 33857
subst 33843 1842 1844 3284 33858
+ 1840 3784
+ 1840 0
= 33860 33861
refl 33860
law 33863
subst 33862 3784 1071 3785 33864
= 33840 10193
= 33839 1063
refl 33839
law 33868
subst 33867 1835 1664 3284 33869
refl 33840
law 33871
subst 33866 33839 1840 33870 33872
subst 33841 33860 33842 33865 33873
subst 33841 33842 1844 33859 33874
* 1071 7917
+ 33839 3701
= 33876 33877
spec 7647 1656 7648
spec 33878 57 33879
subst 33838 33840 1844 33875 33880
subst 10803 1838 1838 10835 10840
subst 33838 1846 1844 33881 33882
mp 1847 33837 33883
intro 33884
= 1842 0
* 1049 1837
+ 33887 7178
= 33888 0
= 0 1844
subst 33890 1844 1844 33832 33832
+ 1843 7178
= 33892 32469
refl 33892
law 33894
subst 33893 7178 1 7184 33895
= 33888 7188
= 33887 1063
refl 33887
law 33899
subst 33898 1837 1838 3284 33900
refl 33888
law 33902
subst 33897 33887 1843 33901 33903
subst 33889 33892 1844 33896 33904
subst 33889 1844 1844 33891 33905
+ 1841 6799
+ 33887 5
= 33907 33908
+ 1840 8
+ 33910 6799
+ 33887 11
= 33911 33912
all 33913
+ 33910 1053
+ 1664 20
* 1049 33916
+ 33917 11
= 33915 33918
all 33919
all 33920
spec 1061 1664 3284
spec 33921 57 33922
spec 33914 1 33923
spec 33909 1 33924
subst 33886 33888 1844 33906 33925
= 1842 10175
subst 33927 1841 1841 33853 33847
subst 33886 1842 1842 33848 33928
subst 33886 1842 1844 33926 33929
mp 1845 33885 33930
intro 33931
= 1837 0
+ 1664 7061
= 33934 0
* 1049 10814
+ 33936 6652
= 33937 0
+ 1663 6652
= 33939 7917
refl 33939
law 33941
subst 33940 6652 57 6653 33942
= 33937 6827
= 33936 1063
refl 33936
law 33946
subst 33945 10814 1656 10815 33947
refl 33937
law 33949
subst 33944 33936 1663 33948 33950
subst 33938 33939 1838 33943 33951
subst 33938 1838 1838 32520 33952
+ 1664 7573
+ 33936 5
= 33954 33955
+ 33273 7573
+ 33936 11
= 33957 33958
all 33959
spec 33284 1 33285
spec 33960 1 33961
spec 33956 57 33962
subst 33935 33937 1838 33953 33963
subst 10806 57 7061 7126 10808
= 1837 1046
refl 1664
law 33967
subst 33966 1664 1664 33968 10808
subst 33933 1837 33934 33965 33969
subst 33933 33934 1838 33964 33970
mp 1839 33932 33971
intro 33972
= 1835 0
* 1049 1658
+ 33975 7605
= 33976 0
= 1664 0
+ 1664 1
spec 3 1664 3284
= 33979 10805
refl 33979
law 33982
subst 33981 1 1 3709 33983
= 1664 2
= 0 1664
spec 3 1663 3284
subst 33986 1664 1663 33987 33968
subst 33985 1663 1664 33988 33968
subst 33978 33979 33979 33984 33989
subst 33978 33979 1664 33980 33990
+ 1663 7605
= 33992 7917
refl 33992
law 33994
subst 33993 7605 1 7624 33995
= 33976 7628
= 33975 1063
refl 33975
law 33999
subst 33998 1658 1656 3284 34000
refl 33976
law 34002
subst 33997 33975 1663 34001 34003
subst 33977 33992 1664 33996 34004
subst 33977 1664 1664 33991 34005
* 1071 7028
+ 33975 3701
= 34007 34008
spec 7647 1650 7648
spec 34009 1 34010
subst 33974 33976 1664 34006 34011
subst 10812 1656 1656 7976 10825
subst 33974 1835 1664 34012 34013
mp 1836 33973 34014
intro 34015
* 1049 1831
+ 34017 6652
= 34018 0
= 0 1698
subst 34020 1698 1698 5556 5556
+ 1692 6652
+ 1692 0
= 34022 34023
refl 34022
law 34025
subst 34024 6652 57 6653 34026
= 34018 6827
= 34017 1063
refl 34017
law 34030
subst 34029 1831 1687 3284 34031
refl 34018
law 34033
subst 34028 34017 1692 34032 34034
subst 34019 34022 1698 34027 34035
subst 34019 1698 1698 34021 34036
+ 1780 9529
+ 34017 5
= 34038 34039
+ 1779 8
+ 34041 9529
+ 34017 11
= 34042 34043
all 34044
+ 34041 1053
+ 1774 20
* 1049 34047
+ 34048 11
= 34046 34049
all 34050
all 34051
spec 1061 1774 3284
spec 34052 1810 34053
spec 34045 1 34054
spec 34040 57 34055
subst 8310 34018 1698 34037 34056
subst 8312 1819 1819 6402 8314
subst 8317 1780 1780 8470 8314
subst 8310 1833 1833 34058 34059
subst 8310 1833 1698 34057 34060
mp 1834 34016 34061
intro 34062
= 1831 0
* 1049 1829
+ 34065 3487
= 34066 0
= 0 1687
subst 34068 1687 1687 5541 5541
+ 1683 3487
= 34070 7670
refl 34070
law 34072
subst 34071 3487 57 3491 34073
= 34066 6960
= 34065 1063
refl 34065
law 34077
subst 34076 1829 1678 3284 34078
refl 34066
law 34080
subst 34075 34065 1683 34079 34081
subst 34067 34070 1687 34074 34082
subst 34067 1687 1687 34069 34083
+ 1774 9570
+ 34065 222
= 34085 34086
+ 1768 8
+ 34088 9570
+ 34065 11
= 34089 34090
all 34091
+ 34088 1053
+ 1763 20
* 1049 34094
+ 34095 11
= 34093 34096
all 34097
all 34098
spec 1061 1763 3284
spec 34099 1804 34100
spec 34092 57 34101
spec 34087 1 34102
subst 34064 34066 1687 34084 34103
+ 1774 0
= 1831 34105
refl 1831
law 34107
subst 34106 1810 1810 6387 34108
= 1831 9596
subst 34110 1774 1774 8455 34108
subst 34064 1831 1831 34109 34111
subst 34064 1831 1687 34104 34112
mp 1832 34063 34113
intro 34114
= 1829 0
* 1049 1827
+ 34117 1069
= 34118 0
= 34118 6902
= 34117 1063
refl 34117
law 34122
subst 34121 1827 1667 3284 34123
refl 34118
law 34125
subst 34120 34117 1674 34124 34126
subst 34119 7750 7728 7754 34127
subst 34119 7728 1678 7749 34128
+ 1763 9619
+ 34117 222
= 34130 34131
+ 17487 9619
+ 34117 11
= 34133 34134
all 34135
spec 17498 1793 17499
spec 34136 57 34137
spec 34132 57 34138
subst 34116 34118 1678 34129 34139
+ 1763 0
= 1829 34141
refl 1829
law 34143
subst 34142 1804 1804 6372 34144
= 1829 9645
subst 34146 1763 1763 8440 34144
subst 34116 1829 1829 34145 34147
subst 34116 1829 1678 34140 34148
mp 1830 34115 34149
intro 34150
= 1827 0
* 1049 1825
+ 34153 1069
= 34154 0
= 34154 6902
= 34153 1063
refl 34153
law 34158
subst 34157 1825 1656 3284 34159
refl 34154
law 34161
subst 34156 34153 1663 34160 34162
subst 34155 7916 7895 7921 34163
subst 34155 7895 1667 7915 34164
+ 1752 9666
+ 34153 222
= 34166 34167
+ 17531 9666
+ 34153 11
= 34169 34170
all 34171
spec 17542 1099 17543
spec 34172 57 34173
spec 34168 57 34174
subst 34152 34154 1667 34165 34175
= 1827 17548
refl 1827
law 34178
subst 34177 1793 1793 6357 34179
= 1827 9682
subst 34181 1752 1752 8425 34179
subst 34152 1827 1827 34180 34182
subst 34152 1827 1667 34176 34183
mp 1828 34151 34184
intro 34185
= 1825 0
* 1049 1823
+ 34188 1069
= 34189 0
= 34189 6902
= 34188 1063
refl 34188
law 34193
subst 34192 1823 1645 3284 34194
refl 34189
law 34196
subst 34191 34188 1652 34195 34197
subst 34190 7992 7969 7997 34198
subst 34190 7969 1656 7991 34199
+ 1741 9703
+ 34188 222
= 34201 34202
+ 13630 9703
+ 34188 11
= 34204 34205
all 34206
spec 13641 1088 13642
spec 34207 57 34208
spec 34203 57 34209
subst 34187 34189 1656 34200 34210
= 1825 29627
refl 1825
law 34213
subst 34212 1099 1099 6342 34214
= 1825 9719
subst 34216 1741 1741 8410 34214
subst 34187 1825 1825 34215 34217
subst 34187 1825 1656 34211 34218
mp 1826 34186 34219
intro 34220
= 1823 0
+ 31260 1069
= 34223 0
= 34223 6902
refl 34223
law 34226
subst 34225 31260 1154 31267 34227
subst 34224 8068 8045 8073 34228
subst 34224 8045 1645 8067 34229
+ 1146 9498
+ 31260 222
= 34231 34232
spec 31279 57 31280
spec 34233 57 34234
subst 34222 34223 1645 34230 34235
= 1823 15341
refl 1823
law 34238
subst 34237 1088 1088 6327 34239
= 1823 9755
subst 34241 1146 1146 7500 34239
subst 34222 1823 1823 34240 34242
subst 34222 1823 1645 34236 34243
mp 1824 34221 34244
intro 34245
= 1821 0
+ 29958 7178
= 34248 0
+ 1090 7178
= 34250 7518
refl 34250
law 34252
subst 34251 7178 1 7184 34253
= 34248 7188
refl 34248
law 34256
subst 34255 29958 1090 29986 34257
subst 34249 34250 1091 34254 34258
subst 34249 1091 1091 30612 34259
spec 32651 1 32652
subst 34247 34248 1091 34260 34261
= 1821 3768
refl 1821
law 34264
subst 34263 1071 1071 4535 34265
= 1821 10175
subst 34267 1106 1106 8382 34265
subst 34247 1821 1821 34266 34268
subst 34247 1821 1091 34262 34269
mp 1822 34246 34270
intro 34271
= 1818 0
+ 1816 7061
= 34274 0
+ 10359 6652
= 34276 0
= 34276 6827
refl 34276
law 34279
subst 34278 10359 1815 10393 34280
subst 34277 10470 1819 10474 34281
subst 34277 1819 1819 9818 34282
+ 1816 7573
+ 10359 5
= 34284 34285
spec 10405 1 10406
spec 34286 57 34287
subst 34275 34276 1819 34283 34288
subst 6275 57 7061 7126 6277
= 1818 1046
subst 34291 1816 1816 9147 6277
subst 34273 1818 34274 34290 34292
subst 34273 34274 1819 34289 34293
mp 1820 34272 34294
intro 34295
= 1814 0
* 1049 1812
+ 34298 7605
= 34299 0
= 0 1816
spec 3 1815 3284
subst 34301 1816 1815 34302 9147
subst 9145 1815 1816 34303 9147
subst 9138 9139 9139 9144 34304
subst 9138 9139 1816 9140 34305
+ 1815 7605
= 34307 9529
refl 34307
law 34309
subst 34308 7605 1 7624 34310
= 34299 7628
= 34298 1063
refl 34298
law 34314
subst 34313 1812 1810 3284 34315
refl 34299
law 34317
subst 34312 34298 1815 34316 34318
subst 34300 34307 1816 34311 34319
subst 34300 1816 1816 34306 34320
* 1071 9570
+ 34298 3701
= 34322 34323
spec 7647 1804 7648
spec 34324 1 34325
subst 34297 34299 1816 34321 34326
subst 6281 1810 1810 6387 6392
subst 34297 1814 1816 34327 34328
mp 1817 34296 34329
intro 34330
= 1812 0
* 1049 1801
+ 34333 3784
= 34334 0
+ 1806 1071
= 34336 0
+ 1807 0
= 1808 34338
refl 1808
law 34340
subst 34339 1071 1071 4535 34341
= 34336 10175
= 0 1807
spec 3 1806 3284
refl 1807
law 34346
subst 34344 1807 1806 34345 34347
refl 34336
law 34349
subst 34343 1806 1807 34348 34350
subst 34337 1808 1808 34342 34351
subst 34337 1808 1810 3284 34352
+ 1806 3784
= 34354 18065
refl 34354
law 34356
subst 34355 3784 1071 3785 34357
= 34334 10193
= 34333 1063
refl 34333
law 34361
subst 34360 1801 1799 3284 34362
refl 34334
law 34364
subst 34359 34333 1806 34363 34365
subst 34335 34354 34336 34358 34366
subst 34335 34336 1810 34353 34367
* 1071 9619
+ 34333 3701
= 34369 34370
spec 7647 1793 7648
spec 34371 57 34372
subst 34332 34334 1810 34368 34373
subst 6292 1804 1804 6372 6377
subst 34332 1812 1810 34374 34375
mp 1813 34331 34376
intro 34377
= 1808 0
+ 18047 7178
= 34380 0
= 34380 7188
refl 34380
law 34383
subst 34382 18047 1809 18056 34384
subst 34381 10521 1810 10525 34385
subst 34381 1810 1810 10520 34386
+ 1807 6799
+ 18047 5
= 34388 34389
+ 1806 8
+ 34391 6799
+ 18047 11
= 34392 34393
all 34394
+ 34391 1053
+ 1799 20
* 1049 34397
+ 34398 11
= 34396 34399
all 34400
all 34401
spec 1061 1799 3284
spec 34402 57 34403
spec 34395 1 34404
spec 34390 1 34405
subst 34379 34380 1810 34387 34406
= 1808 10175
subst 34408 1807 1807 34347 34341
subst 34379 1808 1808 34342 34409
subst 34379 1808 1810 34407 34410
mp 1811 34378 34411
intro 34412
= 1803 0
+ 1799 7061
= 34415 0
+ 1793 1
* 1049 34417
+ 34418 6652
= 34419 0
= 34419 6827
= 34418 1063
spec 3 1793 3284
refl 34418
law 34424
subst 34422 34417 1793 34423 34425
refl 34419
law 34427
subst 34421 34418 1798 34426 34428
subst 34420 10576 1804 10580 34429
subst 34420 1804 1804 10575 34430
+ 1799 7573
+ 34418 5
= 34432 34433
+ 7936 7573
+ 34418 11
= 34435 34436
all 34437
spec 7947 1 7948
spec 34438 1 34439
spec 34434 57 34440
subst 34416 34419 1804 34431 34441
subst 6295 57 7061 7126 6297
= 1803 1046
subst 34444 1799 1799 18122 6297
subst 34414 1803 34415 34443 34445
subst 34414 34415 1804 34442 34446
mp 1805 34413 34447
intro 34448
= 1801 0
+ 31319 3784
= 34451 0
+ 1795 1071
= 34453 0
= 1797 16805
refl 1797
law 34456
subst 34455 1071 1071 4535 34457
= 34453 10175
refl 34453
law 34460
subst 34459 1795 1796 31324 34461
subst 34454 1797 1797 34458 34462
subst 34454 1797 1799 3284 34463
+ 1795 3784
= 34465 18139
refl 34465
law 34467
subst 34466 3784 1071 3785 34468
= 34451 10193
refl 34451
law 34471
subst 34470 31319 1795 31337 34472
subst 34452 34465 34453 34469 34473
subst 34452 34453 1799 34464 34474
spec 31345 57 31346
subst 34450 34451 1799 34475 34476
subst 6301 1793 1793 6357 6362
subst 34450 1801 1799 34477 34478
mp 1802 34449 34479
intro 34480
= 1797 0
+ 18117 7178
= 34483 0
+ 1798 7178
= 34485 9619
refl 34485
law 34487
subst 34486 7178 1 7184 34488
= 34483 7188
refl 34483
law 34491
subst 34490 18117 1798 18130 34492
subst 34484 34485 1799 34489 34493
subst 34484 1799 1799 18123 34494
+ 1796 6799
+ 18117 5
= 34496 34497
+ 20534 6799
+ 18117 11
= 34499 34500
all 34501
spec 20545 57 20546
spec 34502 1 34503
spec 34498 1 34504
subst 34482 34483 1799 34495 34505
= 1797 10175
subst 34507 1796 1796 19941 34457
subst 34482 1797 1797 34458 34508
subst 34482 1797 1799 34506 34509
mp 1800 34481 34510
intro 34511
= 1792 0
+ 1788 7061
= 34514 0
+ 31011 6652
= 34516 0
+ 1787 6652
= 34518 9666
refl 34518
law 34520
subst 34519 6652 57 6653 34521
= 34516 6827
refl 34516
law 34524
subst 34523 31011 1787 31038 34525
subst 34517 34518 1793 34522 34526
subst 34517 1793 1793 10630 34527
+ 1788 7573
+ 31011 5
= 34529 34530
spec 31050 1 31051
spec 34531 57 34532
subst 34515 34516 1793 34528 34533
subst 6304 57 7061 7126 6306
= 1792 1046
subst 34536 1788 1788 16822 6306
subst 34513 1792 34514 34535 34537
subst 34513 34514 1793 34534 34538
mp 1794 34512 34539
intro 34540
= 1790 0
+ 30684 3784
= 34543 0
+ 1784 1071
= 34545 0
= 1786 14247
refl 1786
law 34548
subst 34547 1071 1071 4535 34549
= 34545 10175
refl 34545
law 34552
subst 34551 1784 1785 30689 34553
subst 34546 1786 1786 34550 34554
subst 34546 1786 1788 3284 34555
+ 1784 3784
= 34557 16000
refl 34557
law 34559
subst 34558 3784 1071 3785 34560
= 34543 10193
refl 34543
law 34563
subst 34562 30684 1784 30702 34564
subst 34544 34557 34545 34561 34565
subst 34544 34545 1788 34556 34566
spec 30710 57 30711
subst 34542 34543 1788 34567 34568
subst 6310 1099 1099 6342 6347
subst 34542 1790 1788 34569 34570
mp 1791 34541 34571
intro 34572
= 1786 0
+ 28080 7178
= 34575 0
= 34575 7188
refl 34575
law 34578
subst 34577 28080 1787 28089 34579
subst 34576 21164 1788 21168 34580
subst 34576 1788 1788 21163 34581
+ 1785 6799
+ 28080 5
= 34583 34584
+ 27296 6799
+ 28080 11
= 34586 34587
all 34588
spec 27307 57 27308
spec 34589 1 34590
spec 34585 1 34591
subst 34574 34575 1788 34582 34592
= 1786 10175
subst 34594 1785 1785 14279 34549
subst 34574 1786 1786 34550 34595
subst 34574 1786 1788 34593 34596
mp 1789 34573 34597
intro 34598
= 1782 0
* 1049 1771
+ 34601 3784
= 34602 0
+ 1776 1071
= 34604 0
+ 1777 0
= 1778 34606
refl 1778
law 34608
subst 34607 1071 1071 4535 34609
= 34604 10175
= 0 1777
spec 3 1776 3284
refl 1777
law 34614
subst 34612 1777 1776 34613 34615
refl 34604
law 34617
subst 34611 1776 1777 34616 34618
subst 34605 1778 1778 34610 34619
subst 34605 1778 1780 3284 34620
+ 1776 3784
= 34622 33141
refl 34622
law 34624
subst 34623 3784 1071 3785 34625
= 34602 10193
= 34601 1063
refl 34601
law 34629
subst 34628 1771 1769 3284 34630
refl 34602
law 34632
subst 34627 34601 1776 34631 34633
subst 34603 34622 34604 34626 34634
subst 34603 34604 1780 34621 34635
* 1071 33195
+ 34601 3701
= 34637 34638
spec 7647 1763 7648
spec 34639 57 34640
subst 34600 34602 1780 34636 34641
subst 8327 1774 1774 8455 8460
subst 34600 1782 1780 34642 34643
mp 1783 34599 34644
intro 34645
= 1778 0
+ 33120 7178
= 34648 0
+ 1779 7178
= 34650 33125
refl 34650
law 34652
subst 34651 7178 1 7184 34653
= 34648 7188
refl 34648
law 34656
subst 34655 33120 1779 33132 34657
subst 34649 34650 1780 34654 34658
subst 34649 1780 1780 33124 34659
+ 1777 6799
+ 33120 5
= 34661 34662
+ 1776 8
+ 34664 6799
+ 33120 11
= 34665 34666
all 34667
+ 34664 1053
+ 1769 20
* 1049 34670
+ 34671 11
= 34669 34672
all 34673
all 34674
spec 1061 1769 3284
spec 34675 57 34676
spec 34668 1 34677
spec 34663 1 34678
subst 34647 34648 1780 34660 34679
= 1778 10175
subst 34681 1777 1777 34615 34609
subst 34647 1778 1778 34610 34682
subst 34647 1778 1780 34680 34683
mp 1781 34646 34684
intro 34685
= 1773 0
+ 1769 7061
= 34688 0
+ 1763 1
* 1049 34690
+ 34691 6652
= 34692 0
= 0 1774
subst 34694 1774 1774 8455 8455
+ 1768 6652
= 34696 33195
refl 34696
law 34698
subst 34697 6652 57 6653 34699
= 34692 6827
= 34691 1063
spec 3 1763 3284
refl 34691
law 34704
subst 34702 34690 1763 34703 34705
refl 34692
law 34707
subst 34701 34691 1768 34706 34708
subst 34693 34696 1774 34700 34709
subst 34693 1774 1774 34695 34710
+ 1769 7573
+ 34691 5
= 34712 34713
+ 34088 7573
+ 34691 11
= 34715 34716
all 34717
spec 34099 1 34100
spec 34718 1 34719
spec 34714 57 34720
subst 34689 34692 1774 34711 34721
subst 8330 57 7061 7126 8332
= 1773 1046
subst 34724 1769 1769 33193 8332
subst 34687 1773 34688 34723 34725
subst 34687 34688 1774 34722 34726
mp 1775 34686 34727
intro 34728
= 1771 0
+ 18639 3784
= 34731 0
+ 1765 1071
= 34733 0
= 1767 16941
refl 1767
law 34736
subst 34735 1071 1071 4535 34737
= 34733 10175
refl 34733
law 34740
subst 34739 1765 1766 18643 34741
subst 34734 1767 1767 34738 34742
subst 34734 1767 1769 3284 34743
+ 1765 3784
= 34745 17654
refl 34745
law 34747
subst 34746 3784 1071 3785 34748
= 34731 10193
refl 34731
law 34751
subst 34750 18639 1765 18656 34752
subst 34732 34745 34733 34749 34753
subst 34732 34733 1769 34744 34754
spec 18664 57 18665
subst 34730 34731 1769 34755 34756
subst 8336 1763 1763 8440 8445
subst 34730 1771 1769 34757 34758
mp 1772 34729 34759
intro 34760
= 1767 0
+ 33188 7178
= 34763 0
+ 1768 7178
= 34765 33195
refl 34765
law 34767
subst 34766 7178 1 7184 34768
= 34763 7188
refl 34763
law 34771
subst 34770 33188 1768 33202 34772
subst 34764 34765 1769 34769 34773
subst 34764 1769 1769 33194 34774
+ 1766 6799
+ 33188 5
= 34776 34777
+ 17443 6799
+ 33188 11
= 34779 34780
all 34781
spec 17454 57 17455
spec 34782 1 34783
spec 34778 1 34784
subst 34762 34763 1769 34775 34785
= 1767 10175
subst 34787 1766 1766 16973 34737
subst 34762 1767 1767 34738 34788
subst 34762 1767 1769 34786 34789
mp 1770 34761 34790
intro 34791
= 1762 0
+ 1758 7061
= 34794 0
+ 1752 1
* 1049 34796
+ 34797 6652
= 34798 0
= 0 1763
subst 34800 1763 1763 8440 8440
+ 1757 6652
= 34802 17720
refl 34802
law 34804
subst 34803 6652 57 6653 34805
= 34798 6827
= 34797 1063
spec 3 1752 3284
refl 34797
law 34810
subst 34808 34796 1752 34809 34811
refl 34798
law 34813
subst 34807 34797 1757 34812 34814
subst 34799 34802 1763 34806 34815
subst 34799 1763 1763 34801 34816
+ 1758 7573
+ 34797 5
= 34818 34819
+ 17487 7573
+ 34797 11
= 34821 34822
all 34823
spec 17498 1 17499
spec 34824 1 34825
spec 34820 57 34826
subst 34795 34798 1763 34817 34827
subst 8339 57 7061 7126 8341
= 1762 1046
subst 34830 1758 1758 16958 8341
subst 34793 1762 34794 34829 34831
subst 34793 34794 1763 34828 34832
mp 1764 34792 34833
intro 34834
= 1760 0
* 1049 1749
+ 34837 3784
= 34838 0
+ 1754 1071
= 34840 0
= 1756 25046
refl 1756
law 34843
subst 34842 1071 1071 4535 34844
= 34840 10175
refl 34840
law 34847
subst 34846 1754 1755 25155 34848
subst 34841 1756 1756 34845 34849
subst 34841 1756 1758 3284 34850
+ 1754 3784
= 34852 17736
refl 34852
law 34854
subst 34853 3784 1071 3785 34855
= 34838 10193
= 34837 1063
refl 34837
law 34859
subst 34858 1749 1747 3284 34860
refl 34838
law 34862
subst 34857 34837 1754 34861 34863
subst 34839 34852 34840 34856 34864
subst 34839 34840 1758 34851 34865
* 1071 17840
+ 34837 3701
= 34867 34868
spec 7647 1741 7648
spec 34869 57 34870
subst 34836 34838 1758 34866 34871
subst 8345 1752 1752 8425 8430
subst 34836 1760 1758 34872 34873
mp 1761 34835 34874
intro 34875
= 1756 0
+ 17715 7178
= 34878 0
+ 1757 7178
= 34880 17720
refl 34880
law 34882
subst 34881 7178 1 7184 34883
= 34878 7188
refl 34878
law 34886
subst 34885 17715 1757 17727 34887
subst 34879 34880 1758 34884 34888
subst 34879 1758 1758 17719 34889
+ 1755 6799
+ 17715 5
= 34891 34892
+ 17755 6799
+ 17715 11
= 34894 34895
all 34896
spec 17766 57 17767
spec 34897 1 34898
spec 34893 1 34899
subst 34877 34878 1758 34890 34900
= 1756 10175
subst 34902 1755 1755 25053 34844
subst 34877 1756 1756 34845 34903
subst 34877 1756 1758 34901 34904
mp 1759 34876 34905
intro 34906
= 1751 0
+ 1747 7061
= 34909 0
+ 29563 6652
= 34911 0
= 34911 6827
refl 34911
law 34914
subst 34913 29563 1746 29571 34915
subst 34912 29643 1752 29647 34916
subst 34912 1752 1752 29642 34917
+ 1747 7573
+ 29563 5
= 34919 34920
spec 29583 1 29584
spec 34921 57 34922
subst 34910 34911 1752 34918 34923
subst 8348 57 7061 7126 8350
= 1751 1046
subst 34926 1747 1747 17838 8350
subst 34908 1751 34909 34925 34927
subst 34908 34909 1752 34924 34928
mp 1753 34907 34929
intro 34930
= 1749 0
+ 32725 3784
= 34933 0
+ 1743 1071
= 34935 0
= 1745 8887
refl 1745
law 34938
subst 34937 1071 1071 4535 34939
= 34935 10175
refl 34935
law 34942
subst 34941 1743 1744 32729 34943
subst 34936 1745 1745 34940 34944
subst 34936 1745 1747 3284 34945
+ 1743 3784
= 34947 10485
refl 34947
law 34949
subst 34948 3784 1071 3785 34950
= 34933 10193
refl 34933
law 34953
subst 34952 32725 1743 32742 34954
subst 34934 34947 34935 34951 34955
subst 34934 34935 1747 34946 34956
spec 32750 57 32751
subst 34932 34933 1747 34957 34958
subst 8354 1741 1741 8410 8415
subst 34932 1749 1747 34959 34960
mp 1750 34931 34961
intro 34962
= 1745 0
+ 17833 7178
= 34965 0
= 34965 7188
refl 34965
law 34968
subst 34967 17833 1746 17847 34969
subst 34966 33305 1747 33309 34970
subst 34966 1747 1747 17839 34971
spec 29656 1 29662
subst 34964 34965 1747 34972 34973
= 1745 10175
subst 34975 1744 1744 11308 34939
subst 34964 1745 1745 34940 34976
subst 34964 1745 1747 34974 34977
mp 1748 34963 34978
intro 34979
= 1740 0
+ 1736 7061
= 34982 0
+ 29602 6652
= 34984 0
= 34984 6827
refl 34984
law 34987
subst 34986 29602 1735 29610 34988
subst 34985 25687 1741 25691 34989
subst 34985 1741 1741 25236 34990
+ 1736 7573
+ 29602 5
= 34992 34993
spec 29622 1 29623
spec 34994 57 34995
subst 34983 34984 1741 34991 34996
subst 8357 57 7061 7126 8359
= 1740 1046
subst 34999 1736 1736 8904 8359
subst 34981 1740 34982 34998 35000
subst 34981 34982 1741 34997 35001
mp 1742 34980 35002
intro 35003
= 1738 0
+ 33082 3784
= 35006 0
+ 1732 1071
= 35008 0
= 1734 11456
refl 1734
law 35011
subst 35010 1071 1071 4535 35012
= 35008 10175
refl 35008
law 35015
subst 35014 1732 1733 33086 35016
subst 35009 1734 1734 35013 35017
subst 35009 1734 1736 3284 35018
+ 1732 3784
= 35020 12589
refl 35020
law 35022
subst 35021 3784 1071 3785 35023
= 35006 10193
refl 35006
law 35026
subst 35025 33082 1732 33099 35027
subst 35007 35020 35008 35024 35028
subst 35007 35008 1736 35019 35029
spec 33107 57 33108
subst 35005 35006 1736 35030 35031
subst 8363 1146 1146 7500 8400
subst 35005 1738 1736 35032 35033
mp 1739 35004 35034
intro 35035
= 1734 0
+ 17897 7178
= 35038 0
= 35038 7188
refl 35038
law 35041
subst 35040 17897 1735 17906 35042
subst 35039 16031 1736 16035 35043
subst 35039 1736 1736 16030 35044
+ 1733 6799
+ 17897 5
= 35046 35047
+ 12174 6799
+ 17897 11
= 35049 35050
all 35051
spec 12185 57 12186
spec 35052 1 35053
spec 35048 1 35054
subst 35037 35038 1736 35045 35055
= 1734 10175
subst 35057 1733 1733 12586 35012
subst 35037 1734 1734 35013 35058
subst 35037 1734 1736 35056 35059
mp 1737 35036 35060
intro 35061
* 1049 1728
+ 35063 1069
= 35064 0
+ 1637 1049
= 35066 0
* 1049 1635
+ 35068 1
= 35069 0
subst 4450 1628 1628 4508 4508
+ 1627 0
= 1628 35072
subst 35073 1 1 3709 4508
= 35069 2
= 35068 1063
refl 35068
law 35077
subst 35076 1635 1624 3284 35078
refl 35069
law 35080
subst 35075 35068 1627 35079 35081
subst 35070 1628 1628 35074 35082
subst 35070 1628 1628 35071 35083
spec 1067 1631 3284
subst 35067 35069 1628 35084 35085
+ 1637 1069
+ 1637 0
= 35087 35088
refl 35087
law 35090
subst 35089 1069 1049 6898 35091
= 35064 6902
= 35063 1063
refl 35063
law 35095
subst 35094 1728 1631 3284 35096
refl 35064
law 35098
subst 35093 35063 1637 35097 35099
subst 35065 35087 35066 35092 35100
subst 35065 35066 1628 35086 35101
+ 1698 6838
+ 35063 222
= 35103 35104
+ 1692 8
+ 35106 6838
+ 35063 11
= 35107 35108
all 35109
+ 35106 1053
+ 1687 20
* 1049 35112
+ 35113 11
= 35111 35114
all 35115
all 35116
spec 1061 1687 3284
spec 35117 1703 35118
spec 35110 57 35119
spec 35105 57 35120
subst 5468 35064 1628 35102 35121
subst 5470 1714 1714 5224 5472
subst 5475 1698 1698 5556 5472
subst 5468 1730 1730 35123 35124
subst 5468 1730 1628 35122 35125
mp 1731 35062 35126
intro 35127
= 1728 0
* 1049 1726
+ 35130 1069
= 35131 0
+ 1588 1049
= 35133 0
* 1049 1619
+ 35135 1
= 35136 0
= 0 1631
refl 1631
law 35139
subst 35138 1631 1631 35140 35140
+ 1623 0
= 1631 35142
subst 35143 1 1 3709 35140
= 35136 2
= 35135 1063
refl 35135
law 35147
subst 35146 1619 1620 3284 35148
refl 35136
law 35150
subst 35145 35135 1623 35149 35151
subst 35137 1631 1631 35144 35152
subst 35137 1631 1631 35141 35153
spec 1067 1585 3284
subst 35134 35136 1631 35154 35155
+ 1588 1069
= 35157 6877
refl 35157
law 35159
subst 35158 1069 1049 6898 35160
= 35131 6902
= 35130 1063
refl 35130
law 35164
subst 35163 1726 1585 3284 35165
refl 35131
law 35167
subst 35162 35130 1588 35166 35168
subst 35132 35157 35133 35161 35169
subst 35132 35133 1631 35156 35170
+ 1687 6913
+ 35130 222
= 35172 35173
+ 7150 6913
+ 35130 11
= 35175 35176
all 35177
spec 7161 1667 7162
spec 35178 57 35179
spec 35174 57 35180
subst 35129 35131 1631 35171 35181
+ 1687 0
= 1728 35183
refl 1728
law 35185
subst 35184 1703 1703 5174 35186
= 1728 6939
subst 35188 1687 1687 5541 35186
subst 35129 1728 1728 35187 35189
subst 35129 1728 1631 35182 35190
mp 1729 35128 35191
intro 35192
= 1726 0
* 1049 1724
+ 35195 7178
= 35196 0
= 35196 7188
= 35195 1063
refl 35195
law 35200
subst 35199 1724 1579 3284 35201
refl 35196
law 35203
subst 35198 35195 1584 35202 35204
subst 35197 12741 1585 12745 35205
subst 35197 1585 1585 7239 35206
+ 1678 6971
+ 35195 5
= 35208 35209
+ 7202 6971
+ 35195 11
= 35211 35212
all 35213
spec 7213 1661 7214
spec 35214 1 35215
spec 35210 1 35216
subst 35194 35196 1585 35207 35217
= 1726 5496
refl 1726
law 35220
subst 35219 1667 1667 5159 35221
= 1726 6997
subst 35223 1678 1678 5526 35221
subst 35194 1726 1726 35222 35224
subst 35194 1726 1585 35218 35225
mp 1727 35193 35226
intro 35227
= 1724 0
+ 7005 1069
= 35230 0
= 35230 6902
refl 35230
law 35233
subst 35232 7005 1575 7022 35234
subst 35231 12804 12782 12808 35235
subst 35231 12782 1579 12803 35236
+ 1672 7028
+ 7005 222
= 35238 35239
spec 7036 57 7045
spec 35240 57 35241
subst 35229 35230 1579 35237 35242
= 1724 7281
refl 1724
law 35245
subst 35244 1661 1661 5144 35246
= 1724 7053
subst 35248 1672 1672 5511 35246
subst 35229 1724 1724 35247 35249
subst 35229 1724 1579 35243 35250
mp 1725 35228 35251
intro 35252
= 1722 0
* 1049 1720
+ 35255 1069
= 35256 0
= 35256 6902
= 35255 1063
refl 35255
law 35260
subst 35259 1720 1559 3284 35261
refl 35256
law 35263
subst 35258 35255 1564 35262 35264
subst 35257 7370 7346 7375 35265
subst 35257 7346 1568 7369 35266
+ 1661 7461
+ 35255 222
= 35268 35269
+ 7314 7461
+ 35255 11
= 35271 35272
all 35273
spec 7325 1330 7326
spec 35274 57 35275
spec 35270 57 35276
subst 35254 35256 1568 35267 35277
= 1722 7331
refl 1722
law 35280
subst 35279 1650 1650 5129 35281
= 1722 7487
subst 35283 1661 1661 5144 35281
subst 35254 1722 1722 35282 35284
subst 35254 1722 1568 35278 35285
mp 1723 35253 35286
intro 35287
= 1720 0
+ 33342 1069
= 35290 0
= 35290 6902
refl 35290
law 35293
subst 35292 33342 1735 33349 35294
subst 35291 7445 7421 7450 35295
subst 35291 7421 1559 7444 35296
spec 33357 57 33363
subst 35289 35290 1559 35297 35298
= 1720 7406
refl 1720
law 35301
subst 35300 1330 1330 5114 35302
= 1720 7543
subst 35304 1650 1650 5129 35302
subst 35289 1720 1720 35303 35305
subst 35289 1720 1559 35299 35306
mp 1721 35288 35307
intro 35308
= 1718 0
+ 1146 7061
= 35311 0
* 1049 8374
+ 35313 1069
= 35314 0
= 35314 6902
= 35313 1063
refl 35313
law 35318
subst 35317 8374 1106 8375 35319
refl 35314
law 35321
subst 35316 35313 1109 35320 35322
subst 35315 18469 18450 18473 35323
subst 35315 18450 1553 18468 35324
+ 1146 7573
+ 35313 222
= 35326 35327
+ 15324 7573
+ 35313 11
= 35329 35330
all 35331
spec 15335 1 15336
spec 35332 57 35333
spec 35328 57 35334
subst 35312 35314 1553 35325 35335
= 1718 15341
refl 1718
law 35338
subst 35337 57 7061 7126 35339
= 1718 1046
subst 35341 1146 1146 7500 35339
subst 35310 1718 35311 35340 35342
subst 35310 35311 1553 35336 35343
mp 1719 35309 35344
intro 35345
= 1716 0
+ 16069 3487
= 35348 0
= 35348 6960
refl 35348
law 35351
subst 35350 16069 1109 16076 35352
subst 35349 25715 1146 25719 35353
subst 35349 1146 1146 7501 35354
+ 1330 9498
+ 16069 222
= 35356 35357
spec 16088 57 16089
spec 35358 1 35359
subst 35347 35348 1146 35355 35360
= 1716 7482
refl 1716
law 35363
subst 35362 1085 1085 4550 35364
= 1716 4557
subst 35366 1330 1330 5114 35364
subst 35347 1716 1716 35365 35367
subst 35347 1716 1146 35361 35368
mp 1717 35346 35369
intro 35370
= 1713 0
+ 1709 7061
= 35373 0
+ 7660 6652
= 35375 0
= 35375 6827
refl 35375
law 35378
subst 35377 7660 1708 7695 35379
subst 35376 7790 1714 7794 35380
subst 35376 1714 1714 7068 35381
+ 1709 7573
+ 7660 5
= 35383 35384
spec 7707 1 7708
spec 35385 57 35386
subst 35374 35375 1714 35382 35387
subst 5218 57 7061 7126 5220
= 1713 1046
subst 35390 1709 1709 5189 5220
subst 35372 1713 35373 35389 35391
subst 35372 35373 1714 35388 35392
mp 1715 35371 35393
intro 35394
= 1711 0
* 1049 1700
+ 35397 3784
= 35398 0
+ 1705 1071
= 35400 0
+ 1706 0
= 1707 35402
refl 1707
law 35404
subst 35403 1071 1071 4535 35405
= 35400 10175
= 0 1706
spec 3 1705 3284
refl 1706
law 35410
subst 35408 1706 1705 35409 35411
refl 35400
law 35413
subst 35407 1705 1706 35412 35414
subst 35401 1707 1707 35406 35415
subst 35401 1707 1709 3284 35416
+ 1705 3784
+ 1705 0
= 35418 35419
refl 35418
law 35421
subst 35420 3784 1071 3785 35422
= 35398 10193
= 35397 1063
refl 35397
law 35426
subst 35425 1700 1675 3284 35427
refl 35398
law 35429
subst 35424 35397 1705 35428 35430
subst 35399 35418 35400 35423 35431
subst 35399 35400 1709 35417 35432
* 1071 6913
+ 35397 3701
= 35434 35435
spec 7647 1667 7648
spec 35436 57 35437
subst 35396 35398 1709 35433 35438
subst 5055 1703 1703 5174 5179
subst 35396 1711 1709 35439 35440
mp 1712 35395 35441
intro 35442
= 1707 0
* 1049 1702
+ 35445 7178
= 35446 0
= 0 1709
subst 35448 1709 1709 5189 5189
+ 1708 7178
= 35450 6838
refl 35450
law 35452
subst 35451 7178 1 7184 35453
= 35446 7188
= 35445 1063
refl 35445
law 35457
subst 35456 1702 1703 3284 35458
refl 35446
law 35460
subst 35455 35445 1708 35459 35461
subst 35447 35450 1709 35454 35462
subst 35447 1709 1709 35449 35463
+ 1706 6799
+ 35445 5
= 35465 35466
+ 1705 8
+ 35468 6799
+ 35445 11
= 35469 35470
all 35471
+ 35468 1053
+ 1675 20
* 1049 35474
+ 35475 11
= 35473 35476
all 35477
all 35478
spec 1061 1675 3284
spec 35479 57 35480
spec 35472 1 35481
spec 35467 1 35482
subst 35444 35446 1709 35464 35483
= 1707 10175
subst 35485 1706 1706 35411 35405
subst 35444 1707 1707 35406 35486
subst 35444 1707 1709 35484 35487
mp 1710 35443 35488
intro 35489
= 1702 0
+ 1675 7061
= 35492 0
+ 7725 6652
= 35494 0
+ 1674 6652
= 35496 6913
refl 35496
law 35498
subst 35497 6652 57 6653 35499
= 35494 6827
refl 35494
law 35502
subst 35501 7725 1674 7759 35503
subst 35495 35496 1703 35500 35504
subst 35495 1703 1703 7840 35505
+ 1675 7573
+ 7725 5
= 35507 35508
spec 7771 1 7772
spec 35509 57 35510
subst 35493 35494 1703 35506 35511
subst 5058 57 7061 7126 5060
= 1702 1046
refl 1675
law 35515
subst 35514 1675 1675 35516 5060
subst 35491 1702 35492 35513 35517
subst 35491 35492 1703 35512 35518
mp 1704 35490 35519
intro 35520
= 1700 0
* 1049 1669
+ 35523 7605
= 35524 0
= 1675 0
+ 1675 1
spec 3 1675 3284
= 35527 5057
refl 35527
law 35530
subst 35529 1 1 3709 35531
= 1675 2
= 0 1675
spec 3 1674 3284
subst 35534 1675 1674 35535 35516
subst 35533 1674 1675 35536 35516
subst 35526 35527 35527 35532 35537
subst 35526 35527 1675 35528 35538
+ 1674 7605
= 35540 6913
refl 35540
law 35542
subst 35541 7605 1 7624 35543
= 35524 7628
= 35523 1063
refl 35523
law 35547
subst 35546 1669 1667 3284 35548
refl 35524
law 35550
subst 35545 35523 1674 35549 35551
subst 35525 35540 1675 35544 35552
subst 35525 1675 1675 35539 35553
* 1071 6971
+ 35523 3701
= 35555 35556
spec 7647 1661 7648
spec 35557 1 35558
subst 35522 35524 1675 35554 35559
subst 5064 1667 1667 5159 5164
subst 35522 1700 1675 35560 35561
mp 1701 35521 35562
intro 35563
= 1697 0
+ 1693 7061
= 35566 0
+ 1687 1
* 1049 35568
+ 35569 6652
= 35570 0
= 35570 6827
= 35569 1063
spec 3 1687 3284
refl 35569
law 35575
subst 35573 35568 1687 35574 35576
refl 35570
law 35578
subst 35572 35569 1692 35577 35579
subst 35571 34022 1698 34027 35580
subst 35571 1698 1698 34021 35581
+ 1693 7573
+ 35569 5
= 35583 35584
+ 35106 7573
+ 35569 11
= 35586 35587
all 35588
spec 35117 1 35118
spec 35589 1 35590
spec 35585 57 35591
subst 35567 35570 1698 35582 35592
subst 5478 57 7061 7126 5480
= 1697 1046
refl 1693
law 35596
subst 35595 1693 1693 35597 5480
subst 35565 1697 35566 35594 35598
subst 35565 35566 1698 35593 35599
mp 1699 35564 35600
intro 35601
= 1695 0
* 1049 1682
+ 35604 3784
= 35605 0
+ 1689 1071
= 35607 0
+ 1690 0
= 1691 35609
refl 1691
law 35611
subst 35610 1071 1071 4535 35612
= 35607 10175
= 0 1690
spec 3 1689 3284
refl 1690
law 35617
subst 35615 1690 1689 35616 35618
refl 35607
law 35620
subst 35614 1689 1690 35619 35621
subst 35608 1691 1691 35613 35622
subst 35608 1691 1693 3284 35623
+ 1689 3784
+ 1689 0
= 35625 35626
refl 35625
law 35628
subst 35627 3784 1071 3785 35629
= 35605 10193
= 35604 1063
refl 35604
law 35633
subst 35632 1682 1684 3284 35634
refl 35605
law 35636
subst 35631 35604 1689 35635 35637
subst 35606 35625 35607 35630 35638
subst 35606 35607 1693 35624 35639
* 1071 7670
+ 35604 3701
= 35641 35642
spec 7647 1678 7648
spec 35643 57 35644
subst 35603 35605 1693 35640 35645
subst 5484 1687 1687 5541 5546
subst 35603 1695 1693 35646 35647
mp 1696 35602 35648
intro 35649
= 1691 0
* 1049 1686
+ 35652 7178
= 35653 0
= 0 1693
subst 35655 1693 1693 35597 35597
+ 1692 7178
= 35657 34023
refl 35657
law 35659
subst 35658 7178 1 7184 35660
= 35653 7188
= 35652 1063
refl 35652
law 35664
subst 35663 1686 1687 3284 35665
refl 35653
law 35667
subst 35662 35652 1692 35666 35668
subst 35654 35657 1693 35661 35669
subst 35654 1693 1693 35656 35670
+ 1690 6799
+ 35652 5
= 35672 35673
+ 1689 8
+ 35675 6799
+ 35652 11
= 35676 35677
all 35678
+ 35675 1053
+ 1684 20
* 1049 35681
+ 35682 11
= 35680 35683
all 35684
all 35685
spec 1061 1684 3284
spec 35686 57 35687
spec 35679 1 35688
spec 35674 1 35689
subst 35651 35653 1693 35671 35690
= 1691 10175
subst 35692 1690 1690 35618 35612
subst 35651 1691 1691 35613 35693
subst 35651 1691 1693 35691 35694
mp 1694 35650 35695
intro 35696
= 1686 0
+ 1684 7061
= 35699 0
* 1049 5494
+ 35701 6652
= 35702 0
+ 1683 6652
= 35704 7670
refl 35704
law 35706
subst 35705 6652 57 6653 35707
= 35702 6827
= 35701 1063
refl 35701
law 35711
subst 35710 5494 1678 5495 35712
refl 35702
law 35714
subst 35709 35701 1683 35713 35715
subst 35703 35704 1687 35708 35716
subst 35703 1687 1687 34069 35717
+ 1684 7573
+ 35701 5
= 35719 35720
+ 7150 7573
+ 35701 11
= 35722 35723
all 35724
spec 7161 1 7162
spec 35725 1 35726
spec 35721 57 35727
subst 35700 35702 1687 35718 35728
subst 5486 57 7061 7126 5488
= 1686 1046
subst 35731 1684 1684 7170 5488
subst 35698 1686 35699 35730 35732
subst 35698 35699 1687 35729 35733
mp 1688 35697 35734
intro 35735
= 1682 0
* 1049 1680
+ 35738 7605
= 35739 0
= 1684 0
+ 1684 1
spec 3 1684 3284
= 35742 5034
refl 35742
law 35745
subst 35744 1 1 3709 35746
= 1684 2
spec 3 1683 3284
subst 7668 1684 1683 35749 7170
subst 35748 1683 1684 35750 7170
subst 35741 35742 35742 35747 35751
subst 35741 35742 1684 35743 35752
+ 1683 7605
= 35754 7670
refl 35754
law 35756
subst 35755 7605 1 7624 35757
= 35739 7628
= 35738 1063
refl 35738
law 35761
subst 35760 1680 1678 3284 35762
refl 35739
law 35764
subst 35759 35738 1683 35763 35765
subst 35740 35754 1684 35758 35766
subst 35740 1684 1684 35753 35767
* 1071 7735
+ 35738 3701
= 35769 35770
spec 7647 1672 7648
spec 35771 1 35772
subst 35737 35739 1684 35768 35773
subst 5492 1678 1678 5526 5531
subst 35737 1682 1684 35774 35775
mp 1685 35736 35776
intro 35777
= 1680 0
+ 35523 3784
= 35780 0
+ 1674 1071
= 35782 0
= 1676 5057
refl 1676
law 35785
subst 35784 1071 1071 4535 35786
= 35782 10175
refl 35782
law 35789
subst 35788 1674 1675 35536 35790
subst 35783 1676 1676 35787 35791
subst 35783 1676 1678 3284 35792
+ 1674 3784
= 35794 6913
refl 35794
law 35796
subst 35795 3784 1071 3785 35797
= 35780 10193
refl 35780
law 35800
subst 35799 35523 1674 35549 35801
subst 35781 35794 35782 35798 35802
subst 35781 35782 1678 35793 35803
spec 35557 57 35558
subst 35779 35780 1678 35804 35805
subst 5503 1672 1672 5511 5516
subst 35779 1680 1678 35806 35807
mp 1681 35778 35808
intro 35809
= 1676 0
+ 7730 7178
= 35812 0
+ 1677 7178
= 35814 7735
refl 35814
law 35816
subst 35815 7178 1 7184 35817
= 35812 7188
refl 35812
law 35820
subst 35819 7730 1677 7742 35821
subst 35813 35814 1678 35818 35822
subst 35813 1678 1678 7734 35823
+ 1675 6799
+ 7730 5
= 35825 35826
+ 6975 6799
+ 7730 11
= 35828 35829
all 35830
spec 6986 57 6987
spec 35831 1 35832
spec 35827 1 35833
subst 35811 35812 1678 35824 35834
= 1676 10175
subst 35836 1675 1675 35516 35786
subst 35811 1676 1676 35787 35837
subst 35811 1676 1678 35835 35838
mp 1679 35810 35839
intro 35840
= 1671 0
+ 1667 7061
= 35843 0
+ 1661 1
* 1049 35845
+ 35846 6652
= 35847 0
= 0 1672
subst 35849 1672 1672 5511 5511
+ 1666 6652
= 35851 6971
refl 35851
law 35853
subst 35852 6652 57 6653 35854
= 35847 6827
= 35846 1063
spec 3 1661 3284
refl 35846
law 35859
subst 35857 35845 1661 35858 35860
refl 35847
law 35862
subst 35856 35846 1666 35861 35863
subst 35848 35851 1672 35855 35864
subst 35848 1672 1672 35850 35865
+ 1667 7573
+ 35846 5
= 35867 35868
+ 7032 7573
+ 35846 11
= 35870 35871
all 35872
spec 7043 1 7044
spec 35873 1 35874
spec 35869 57 35875
subst 35844 35847 1672 35866 35876
subst 5505 57 7061 7126 5507
= 1671 1046
subst 35879 1667 1667 5159 5507
subst 35842 1671 35843 35878 35880
subst 35842 35843 1672 35877 35881
mp 1673 35841 35882
intro 35883
= 1669 0
+ 33975 3784
= 35886 0
+ 1663 1071
= 35888 0
= 1665 10805
refl 1665
law 35891
subst 35890 1071 1071 4535 35892
= 35888 10175
refl 35888
law 35895
subst 35894 1663 1664 33988 35896
subst 35889 1665 1665 35893 35897
subst 35889 1665 1667 3284 35898
+ 1663 3784
= 35900 7917
refl 35900
law 35902
subst 35901 3784 1071 3785 35903
= 35886 10193
refl 35886
law 35906
subst 35905 33975 1663 34001 35907
subst 35887 35900 35888 35904 35908
subst 35887 35888 1667 35899 35909
spec 34009 57 34010
subst 35885 35886 1667 35910 35911
subst 5075 1661 1661 5144 5149
subst 35885 1669 1667 35912 35913
mp 1670 35884 35914
intro 35915
= 1665 0
+ 7897 7178
= 35918 0
+ 1666 7178
= 35920 6971
refl 35920
law 35922
subst 35921 7178 1 7184 35923
= 35918 7188
refl 35918
law 35926
subst 35925 7897 1666 7908 35927
subst 35919 35920 1667 35924 35928
subst 35919 1667 1667 7901 35929
+ 1664 6799
+ 7897 5
= 35931 35932
+ 33273 6799
+ 7897 11
= 35934 35935
all 35936
spec 33284 57 33285
spec 35937 1 35938
spec 35933 1 35939
subst 35917 35918 1667 35930 35940
= 1665 10175
subst 35942 1664 1664 33968 35892
subst 35917 1665 1665 35893 35943
subst 35917 1665 1667 35941 35944
mp 1668 35916 35945
intro 35946
= 1660 0
+ 1656 7061
= 35949 0
+ 1650 1
* 1049 35951
+ 35952 6652
= 35953 0
= 0 1661
subst 35955 1661 1661 5144 5144
+ 1655 6652
= 35957 7028
refl 35957
law 35959
subst 35958 6652 57 6653 35960
= 35953 6827
= 35952 1063
spec 3 1650 3284
refl 35952
law 35965
subst 35963 35951 1650 35964 35966
refl 35953
law 35968
subst 35962 35952 1655 35967 35969
subst 35954 35957 1661 35961 35970
subst 35954 1661 1661 35956 35971
+ 1656 7573
+ 35952 5
= 35973 35974
+ 7314 7573
+ 35952 11
= 35976 35977
all 35978
spec 7325 1 7326
spec 35979 1 35980
spec 35975 57 35981
subst 35950 35953 1661 35972 35982
subst 5078 57 7061 7126 5080
= 1660 1046
subst 35985 1656 1656 7976 5080
subst 35948 1660 35949 35984 35986
subst 35948 35949 1661 35983 35987
mp 1662 35947 35988
intro 35989
= 1658 0
+ 30854 3784
= 35992 0
+ 1652 1071
= 35994 0
= 1654 19531
refl 1654
law 35997
subst 35996 1071 1071 4535 35998
= 35994 10175
refl 35994
law 36001
subst 36000 1652 1653 30858 36002
subst 35995 1654 1654 35999 36003
subst 35995 1654 1656 3284 36004
+ 1652 3784
= 36006 7993
refl 36006
law 36008
subst 36007 3784 1071 3785 36009
= 35992 10193
refl 35992
law 36012
subst 36011 30854 1652 30871 36013
subst 35993 36006 35994 36010 36014
subst 35993 35994 1656 36005 36015
spec 30879 57 30880
subst 35991 35992 1656 36016 36017
subst 5084 1650 1650 5129 5134
subst 35991 1658 1656 36018 36019
mp 1659 35990 36020
intro 36021
= 1654 0
+ 7971 7178
= 36024 0
+ 1655 7178
= 36026 7028
refl 36026
law 36028
subst 36027 7178 1 7184 36029
= 36024 7188
refl 36024
law 36032
subst 36031 7971 1655 7984 36033
subst 36025 36026 1656 36030 36034
subst 36025 1656 1656 7977 36035
+ 1653 6799
+ 7971 5
= 36037 36038
+ 21132 6799
+ 7971 11
= 36040 36041
all 36042
spec 21143 57 21144
spec 36043 1 36044
spec 36039 1 36045
subst 36023 36024 1656 36036 36046
= 1654 10175
subst 36048 1653 1653 21152 35998
subst 36023 1654 1654 35999 36049
subst 36023 1654 1656 36047 36050
mp 1657 36022 36051
intro 36052
= 1649 0
+ 1645 7061
= 36055 0
+ 1330 1
* 1049 36057
+ 36058 6652
= 36059 0
= 0 1650
subst 36061 1650 1650 5129 5129
+ 1644 6652
= 36063 7461
refl 36063
law 36065
subst 36064 6652 57 6653 36066
= 36059 6827
= 36058 1063
spec 3 1330 3284
refl 36058
law 36071
subst 36069 36057 1330 36070 36072
refl 36059
law 36074
subst 36068 36058 1644 36073 36075
subst 36060 36063 1650 36067 36076
subst 36060 1650 1650 36062 36077
+ 1645 7573
+ 36058 5
= 36079 36080
+ 7389 7573
+ 36058 11
= 36082 36083
all 36084
spec 7400 1 7401
spec 36085 1 36086
spec 36081 57 36087
subst 36056 36059 1650 36078 36088
subst 5087 57 7061 7126 5089
= 1649 1046
subst 36091 1645 1645 8052 5089
subst 36054 1649 36055 36090 36092
subst 36054 36055 1650 36089 36093
mp 1651 36053 36094
intro 36095
= 1647 0
* 1049 1157
+ 36098 3784
= 36099 0
+ 1154 1071
= 36101 0
= 1643 8962
refl 1643
law 36104
subst 36103 1071 1071 4535 36105
= 36101 10175
spec 3 1154 3284
subst 30447 1155 1154 36108 8994
refl 36101
law 36110
subst 36107 1154 1155 36109 36111
subst 36102 1643 1643 36106 36112
subst 36102 1643 1645 3284 36113
+ 1154 3784
= 36115 8069
refl 36115
law 36117
subst 36116 3784 1071 3785 36118
= 36099 10193
= 36098 1063
refl 36098
law 36122
subst 36121 1157 1091 3284 36123
refl 36099
law 36125
subst 36120 36098 1154 36124 36126
subst 36100 36115 36101 36119 36127
subst 36100 36101 1645 36114 36128
* 1071 7518
+ 36098 3701
= 36130 36131
spec 7647 1085 7648
spec 36132 57 36133
subst 36097 36099 1645 36129 36134
subst 5093 1330 1330 5114 5119
subst 36097 1647 1645 36135 36136
mp 1648 36096 36137
intro 36138
= 1643 0
+ 8047 7178
= 36141 0
= 36141 7188
refl 36141
law 36144
subst 36143 8047 1644 8060 36145
subst 36142 32597 1645 32601 36146
subst 36142 1645 1645 8053 36147
+ 1155 6799
+ 8047 5
= 36149 36150
+ 10649 6799
+ 8047 11
= 36152 36153
all 36154
spec 10660 57 10661
spec 36155 1 36156
spec 36151 1 36157
subst 36140 36141 1645 36148 36158
= 1643 10175
subst 36160 1155 1155 8994 36105
subst 36140 1643 1643 36106 36161
subst 36140 1643 1645 36159 36162
mp 1646 36139 36163
intro 36164
= 1641 0
* 1049 1633
+ 36167 3784
= 36168 0
+ 1637 1071
= 36170 0
+ 1638 0
= 1639 36172
refl 1639
law 36174
subst 36173 1071 1071 4535 36175
= 36170 10175
= 0 1638
spec 3 1637 3284
refl 1638
law 36180
subst 36178 1638 1637 36179 36181
refl 36170
law 36183
subst 36177 1637 1638 36182 36184
subst 36171 1639 1639 36176 36185
subst 36171 1639 1628 3284 36186
+ 1637 3784
= 36188 35088
refl 36188
law 36190
subst 36189 3784 1071 3785 36191
= 36168 10193
= 36167 1063
refl 36167
law 36195
subst 36194 1633 1631 3284 36196
refl 36168
law 36198
subst 36193 36167 1637 36197 36199
subst 36169 36188 36170 36192 36200
subst 36169 36170 1628 36187 36201
* 1071 35142
+ 36167 3701
= 36203 36204
spec 7647 1620 7648
spec 36205 57 36206
subst 36166 36168 1628 36202 36207
subst 4461 1624 1624 4493 4498
subst 36166 1641 1628 36208 36209
mp 1642 36165 36210
intro 36211
= 1639 0
+ 35068 7178
= 36214 0
+ 1627 7178
= 36216 35072
refl 36216
law 36218
subst 36217 7178 1 7184 36219
= 36214 7188
refl 36214
law 36222
subst 36221 35068 1627 35079 36223
subst 36215 36216 1628 36220 36224
subst 36215 1628 1628 35071 36225
+ 1638 6799
+ 35068 5
= 36227 36228
+ 1637 8
+ 36230 6799
+ 35068 11
= 36231 36232
all 36233
+ 36230 1053
+ 1631 20
* 1049 36236
+ 36237 11
= 36235 36238
all 36239
all 36240
spec 1061 1631 3284
spec 36241 57 36242
spec 36234 1 36243
spec 36229 1 36244
subst 36213 36214 1628 36226 36245
= 1639 10175
subst 36247 1638 1638 36181 36175
subst 36213 1639 1639 36176 36248
subst 36213 1639 1628 36246 36249
mp 1640 36212 36250
intro 36251
= 1635 0
+ 1631 7061
= 36254 0
+ 1620 1
* 1049 36256
+ 36257 6652
= 36258 0
= 0 1624
subst 36260 1624 1624 4493 4493
+ 1623 6652
= 36262 35142
refl 36262
law 36264
subst 36263 6652 57 6653 36265
= 36258 6827
= 36257 1063
spec 3 1620 3284
refl 36257
law 36270
subst 36268 36256 1620 36269 36271
refl 36258
law 36273
subst 36267 36257 1623 36272 36274
subst 36259 36262 1624 36266 36275
subst 36259 1624 1624 36261 36276
+ 1631 7573
+ 36257 5
= 36278 36279
+ 1623 8
+ 36281 7573
+ 36257 11
= 36282 36283
all 36284
+ 36281 1053
+ 1620 20
* 1049 36287
+ 36288 11
= 36286 36289
all 36290
all 36291
spec 1061 1620 3284
spec 36292 1 36293
spec 36285 1 36294
spec 36280 57 36295
subst 36255 36258 1624 36277 36296
subst 4464 57 7061 7126 4466
= 1635 1046
subst 36299 1631 1631 35140 4466
subst 36253 1635 36254 36298 36300
subst 36253 36254 1624 36297 36301
mp 1636 36252 36302
intro 36303
= 1633 0
* 1049 1583
+ 36306 3784
= 36307 0
+ 1588 1071
= 36309 0
= 1630 3706
refl 1630
law 36312
subst 36311 1071 1071 4535 36313
= 36309 10175
spec 3 1588 3284
subst 6875 1589 1588 36316 3902
refl 36309
law 36318
subst 36315 1588 1589 36317 36319
subst 36310 1630 1630 36314 36320
subst 36310 1630 1631 3284 36321
+ 1588 3784
= 36323 6877
refl 36323
law 36325
subst 36324 3784 1071 3785 36326
= 36307 10193
= 36306 1063
refl 36306
law 36330
subst 36329 1583 1585 3284 36331
refl 36307
law 36333
subst 36328 36306 1588 36332 36334
subst 36308 36323 36309 36327 36335
subst 36308 36309 1631 36322 36336
* 1071 7240
+ 36306 3701
= 36338 36339
spec 7647 1579 7648
spec 36340 57 36341
subst 36305 36307 1631 36337 36342
subst 4470 1620 1620 4478 4483
subst 36305 1633 1631 36343 36344
mp 1634 36304 36345
intro 36346
= 1630 0
+ 35135 7178
= 36349 0
+ 1623 7178
= 36351 35142
refl 36351
law 36353
subst 36352 7178 1 7184 36354
= 36349 7188
refl 36349
law 36357
subst 36356 35135 1623 35149 36358
subst 36350 36351 1631 36355 36359
subst 36350 1631 1631 35141 36360
+ 1589 6799
+ 35135 5
= 36362 36363
+ 1588 8
+ 36365 6799
+ 35135 11
= 36366 36367
all 36368
+ 36365 1053
+ 1585 20
* 1049 36371
+ 36372 11
= 36370 36373
all 36374
all 36375
spec 1061 1585 3284
spec 36376 57 36377
spec 36369 1 36378
spec 36364 1 36379
subst 36348 36349 1631 36361 36380
= 1630 10175
subst 36382 1589 1589 3902 36313
subst 36348 1630 1630 36314 36383
subst 36348 1630 1631 36381 36384
mp 1632 36347 36385
intro 36386
= 1626 0
* 1049 1622
+ 36389 7178
= 36390 0
= 36390 7188
= 36389 1063
refl 36389
law 36394
subst 36393 1622 1624 3284 36395
refl 36390
law 36397
subst 36392 36389 1627 36396 36398
subst 36391 36216 1628 36220 36399
subst 36391 1628 1628 35071 36400
+ 1617 9498
+ 36389 5
= 36402 36403
+ 1616 8
+ 36405 9498
+ 36389 11
= 36406 36407
all 36408
+ 36405 1053
+ 1613 20
* 1049 36411
+ 36412 11
= 36410 36413
all 36414
all 36415
spec 1061 1613 3284
spec 36416 1071 36417
spec 36409 1 36418
spec 36404 1 36419
subst 36388 36390 1628 36401 36420
subst 4514 1085 1085 4550 4555
= 1626 4557
refl 1617
law 36424
subst 36423 1617 1617 36425 4555
subst 36388 1626 1626 36422 36426
subst 36388 1626 1628 36421 36427
mp 1629 36387 36428
intro 36429
= 1622 0
+ 35135 3487
= 36432 0
+ 1623 3487
= 36434 35142
refl 36434
law 36436
subst 36435 3487 57 3491 36437
= 36432 6960
refl 36432
law 36440
subst 36439 35135 1623 35149 36441
subst 36433 36434 1624 36438 36442
subst 36433 1624 1624 36261 36443
+ 1613 6799
+ 35135 222
= 36445 36446
spec 36369 57 36378
spec 36447 1 36448
subst 36431 36432 1624 36444 36449
+ 1613 0
= 1622 36451
refl 1622
law 36453
subst 36452 1071 1071 4535 36454
= 1622 10175
refl 1613
law 36457
subst 36456 1613 1613 36458 36454
subst 36431 1622 1622 36455 36459
subst 36431 1622 1624 36450 36460
mp 1625 36430 36461
intro 36462
= 1619 0
+ 1585 7061
= 36465 0
* 1049 3728
+ 36467 6652
= 36468 0
= 0 1620
subst 36470 1620 1620 4478 4478
+ 1584 6652
= 36472 7240
refl 36472
law 36474
subst 36473 6652 57 6653 36475
= 36468 6827
= 36467 1063
refl 36467
law 36479
subst 36478 3728 1579 3729 36480
refl 36468
law 36482
subst 36477 36467 1584 36481 36483
subst 36469 36472 1620 36476 36484
subst 36469 1620 1620 36471 36485
+ 1585 7573
+ 36467 5
= 36487 36488
+ 1584 8
+ 36490 7573
+ 36467 11
= 36491 36492
all 36493
+ 36490 1053
+ 1579 20
* 1049 36496
+ 36497 11
= 36495 36498
all 36499
all 36500
spec 1061 1579 3284
spec 36501 1 36502
spec 36494 1 36503
spec 36489 57 36504
subst 36466 36468 1620 36486 36505
subst 4472 57 7061 7126 4474
= 1619 1046
subst 36508 1585 1585 3887 4474
subst 36464 1619 36465 36507 36509
subst 36464 36465 1620 36506 36510
mp 1621 36463 36511
intro 36512
= 1615 0
+ 1596 7061
= 36515 0
* 1049 3704
+ 36517 1069
= 36518 0
+ 1592 1049
= 36520 0
* 1049 1612
+ 36522 1
= 36523 0
= 0 1617
subst 36525 1617 1617 36425 36425
+ 1616 0
= 1617 36527
subst 36528 1 1 3709 36425
= 36523 2
= 36522 1063
refl 36522
law 36532
subst 36531 1612 1613 3284 36533
refl 36523
law 36535
subst 36530 36522 1616 36534 36536
subst 36524 1617 1617 36529 36537
subst 36524 1617 1617 36526 36538
spec 1067 1589 3284
subst 36521 36523 1617 36539 36540
+ 1592 1069
= 36542 6822
refl 36542
law 36544
subst 36543 1069 1049 6898 36545
= 36518 6902
= 36517 1063
refl 36517
law 36549
subst 36548 3704 1589 3705 36550
refl 36518
law 36552
subst 36547 36517 1592 36551 36553
subst 36519 36542 36520 36546 36554
subst 36519 36520 1617 36541 36555
+ 1596 7573
+ 36517 222
= 36557 36558
+ 1592 8
+ 36560 7573
+ 36517 11
= 36561 36562
all 36563
+ 36560 1053
+ 1589 20
* 1049 36566
+ 36567 11
= 36565 36568
all 36569
all 36570
spec 1061 1589 3284
spec 36571 1 36572
spec 36564 57 36573
spec 36559 57 36574
subst 36516 36518 1617 36556 36575
+ 1596 0
= 1615 36577
refl 1615
law 36579
subst 36578 57 7061 7126 36580
= 1615 1046
subst 36582 1596 1596 3917 36580
subst 36514 1615 36515 36581 36583
subst 36514 36515 1617 36576 36584
mp 1618 36513 36585
intro 36586
= 1612 0
+ 1589 7061
= 36589 0
* 1049 3717
+ 36591 6652
= 36592 0
= 0 1613
subst 36594 1613 1613 36458 36458
+ 1588 6652
= 36596 6877
refl 36596
law 36598
subst 36597 6652 57 6653 36599
= 36592 6827
= 36591 1063
refl 36591
law 36603
subst 36602 3717 1585 3718 36604
refl 36592
law 36606
subst 36601 36591 1588 36605 36607
subst 36593 36596 1613 36600 36608
subst 36593 1613 1613 36595 36609
+ 1589 7573
+ 36591 5
= 36611 36612
+ 36365 7573
+ 36591 11
= 36614 36615
all 36616
spec 36376 1 36377
spec 36617 1 36618
spec 36613 57 36619
subst 36590 36592 1613 36610 36620
= 1612 3706
refl 1612
law 36623
subst 36622 57 7061 7126 36624
= 1612 1046
subst 36626 1589 1589 3902 36624
subst 36588 1612 36589 36625 36627
subst 36588 36589 1613 36621 36628
mp 1614 36587 36629
intro 36630
* 118 3361
= 36632 0
+ 1077 20
* 1049 435
+ 36635 118
= 36636 0
+ 1077 1600
+ 36635 1602
= 36639 0
* 8 20
+ 36641 36641
+ 0 36642
+ 0 36643
+ 57 36644
* 1049 531
+ 36646 57
= 0 36647
= 36647 0
+ 36644 57
* 20 118
+ 36651 36651
+ 8 36652
+ 8 36653
+ 36654 57
= 36655 0
+ 57 36643
+ 0 36657
spec 3432 36643 3434
+ 36643 57
+ 0 36660
+ 36653 57
+ 8 36662
= 36663 11
= 36662 0
+ 57 36642
+ 0 36666
spec 3432 36642 3434
+ 36642 57
+ 0 36669
+ 36652 57
+ 8 36671
= 36672 11
= 36671 0
+ 57 36641
+ 36641 36675
+ 36651 222
+ 36651 0
+ 57 36678
= 36677 36679
* 118 133
+ 36681 11
+ 36681 0
+ 8 36683
= 36682 36684
all 36685
spec 37 36641 3284
spec 36686 57 36687
spec 36680 36641 36688
+ 36641 57
+ 36641 36690
+ 36651 57
+ 36651 36692
= 36693 36678
+ 0 36651
= 36678 36695
spec 18 36641 3284
spec 36696 57 36697
refl 36691
law 36699
subst 36694 36690 36675 36698 36700
+ 36652 0
+ 36651 36678
= 36702 36703
+ 36681 8
+ 36705 0
= 36706 36682
all 36707
spec 26 36641 3284
spec 36708 36641 36709
spec 36704 57 36710
subst 36674 36691 36676 36701 36711
subst 36674 36676 36666 36689 36712
refl 36670
law 36714
subst 36673 36669 36666 36713 36715
+ 36653 0
+ 8 36702
= 36717 36718
spec 25 36642 3448
spec 36719 57 36720
subst 36665 36670 36667 36716 36721
subst 36665 36667 36657 36668 36722
refl 36661
law 36724
subst 36664 36660 36657 36723 36725
+ 36654 0
+ 8 36717
= 36727 36728
spec 25 36643 3448
spec 36729 57 36730
subst 36656 36661 36658 36726 36731
subst 36656 36658 36645 36659 36732
= 36647 1046
= 36646 0
+ 0 36641
* 1069 36736
+ 8 36651
* 1069 36738
= 36739 0
+ 36736 36736
+ 36738 36738
= 36742 0
+ 36641 36736
+ 0 36744
+ 36651 36738
+ 8 36746
= 36747 11
+ 36651 11
+ 8 36678
= 36749 36750
spec 36686 0 36687
spec 36751 36641 36752
refl 36745
law 36754
subst 36748 36744 36643 36753 36755
+ 36738 0
= 36757 36750
spec 25 36641 3448
spec 36758 36736 36759
subst 36743 36745 36644 36756 36760
* 57 36736
+ 36762 36762
* 57 36738
+ 36764 36764
= 36765 0
+ 36736 36762
+ 36738 36764
= 36768 36757
= 36764 0
* 57 36641
+ 61 36771
* 57 36651
+ 223 36773
= 36774 0
+ 0 36771
+ 8 36773
= 36777 11
spec 62 36641 3284
refl 36776
law 36780
subst 36778 36771 36641 36779 36781
+ 0 36773
= 36774 36783
refl 36772
law 36785
subst 36784 61 0 3464 36786
subst 36775 36776 36736 36782 36787
* 57 11
+ 223 61
= 36789 36790
all 36791
spec 80 57 3284
spec 36792 0 36793
spec 36791 36641 36794
subst 36770 36772 36736 36788 36795
refl 36767
law 36797
subst 36769 36762 36736 36796 36798
+ 0 36764
= 36765 36800
refl 36763
law 36802
subst 36801 36762 36736 36796 36803
subst 36766 36767 36741 36799 36804
spec 3474 36736 3481
subst 36740 36763 36741 36805 36806
subst 36740 36741 36644 36761 36807
* 1069 1604
* 1069 531
= 36810 3455
= 531 0
+ 36641 0
spec 36696 0 36697
= 531 16
* 0 118
= 340 36816
spec 72 20 3284
spec 36817 8 36818
refl 1604
law 36820
subst 36815 75 36641 36819 36821
subst 36812 36813 36736 36814 36822
refl 36809
law 36824
subst 36811 1604 36736 36823 36825
= 36646 534
refl 1605
law 36828
subst 36827 1049 1069 3500 36829
subst 36735 36809 36737 36826 36830
subst 36735 36737 36644 36808 36831
refl 1606
law 36833
subst 36734 1605 36644 36832 36834
subst 36649 36650 36645 36733 36835
subst 36648 1606 36645 36836 36834
+ 36642 3422
+ 57 3426
+ 36652 36839
= 36840 0
+ 0 36736
+ 57 36842
+ 36641 36843
+ 8 36738
+ 57 36845
+ 36651 36846
= 36847 0
+ 36641 36842
+ 57 36849
+ 36651 36845
+ 57 36851
= 36852 222
= 36851 0
spec 36751 36736 36752
subst 36854 36745 36644 36756 36855
refl 36850
law 36857
subst 36853 36849 36644 36856 36858
spec 36680 36842 36688
subst 36848 36850 36645 36859 36860
+ 36641 3422
+ 36641 36862
+ 36651 36839
+ 36651 36864
= 36865 36678
= 36864 0
+ 36641 1530
+ 57 36868
+ 36651 3426
+ 57 36870
= 36871 222
= 36870 0
+ 0 36813
+ 36651 8
+ 8 36875
= 36876 11
refl 36874
law 36878
subst 36877 36813 36736 36814 36879
spec 36751 0 36752
subst 36873 36874 36842 36880 36881
refl 36869
law 36883
subst 36872 36868 36842 36882 36884
spec 36680 1530 36688
subst 36867 36869 36843 36885 36886
refl 36863
law 36888
subst 36866 36862 36843 36887 36889
spec 36704 3422 36710
subst 36841 36863 36844 36890 36891
subst 36841 36844 36645 36861 36892
+ 36642 1600
+ 36652 1602
= 36895 36702
refl 36894
law 36897
subst 36896 1600 3422 3508 36898
+ 0 1602
= 36639 36900
= 36635 0
* 1069 36641
* 1069 36651
= 36904 0
+ 36771 36771
+ 36773 36773
= 36907 0
+ 36641 36771
+ 36651 36773
= 36910 36678
refl 36909
law 36912
subst 36911 36771 36641 36779 36913
= 36907 36783
refl 36906
law 36916
subst 36915 36771 36641 36779 36917
subst 36908 36909 36642 36914 36918
spec 3474 36641 3481
subst 36905 36906 36642 36919 36920
* 1069 75
* 1069 435
= 36923 3455
refl 36922
law 36925
subst 36924 75 36641 36819 36926
* 0 435
= 36635 36928
refl 1077
law 36930
subst 36929 1049 1069 3500 36931
subst 36902 36922 36903 36927 36932
subst 36902 36903 36642 36921 36933
refl 36638
law 36935
subst 36901 1077 36642 36934 36936
subst 36640 36894 36838 36899 36937
subst 36640 36838 36645 36893 36938
subst 36640 36645 1606 36837 36939
+ 36635 0
= 36636 36941
refl 36634
law 36943
subst 36942 20 1600 3284 36944
subst 36637 36638 1606 36940 36945
+ 36641 20
+ 36641 36947
= 0 36636
+ 36642 20
spec 36704 20 36710
+ 0 118
= 36636 36952
subst 36953 1077 36642 36934 36944
subst 36637 36950 36948 36951 36954
subst 36949 36634 36948 36955 36944
* 20 36839
+ 20 20
+ 57 36958
* 118 36959
= 36960 0
+ 20 36642
+ 118 36652
= 36963 0
+ 20 36641
+ 36641 36965
+ 118 36651
+ 36651 36967
= 36968 36678
= 119 36952
spec 18 20 3284
spec 36970 36641 36971
refl 36966
law 36973
subst 36969 36965 36947 36972 36974
+ 118 36678
+ 36651 119
= 36976 36977
+ 133 11
+ 8 134
= 36979 36980
all 36981
spec 37 20 3284
spec 36982 36641 36983
spec 36978 36641 36984
subst 36964 36966 36948 36975 36985
* 20 57
* 20 3426
+ 36987 36988
* 118 57
* 118 36958
+ 36990 36991
= 36992 0
+ 20 36988
+ 118 36991
= 36995 119
= 36991 0
+ 75 75
+ 435 435
= 36999 0
+ 36641 75
+ 36651 435
= 37002 36678
refl 37001
law 37004
subst 37003 75 36641 36819 37005
+ 0 435
= 36999 37007
refl 36998
law 37009
subst 37008 75 36641 36819 37010
subst 37000 37001 36642 37006 37011
* 118 28
+ 435 340
= 37013 37014
* 133 11
* 133 8
* 133 0
+ 37017 37018
= 37016 37019
all 37020
spec 80 20 3284
spec 37021 8 37022
spec 37015 8 37023
subst 36997 36998 36642 37012 37024
refl 36994
law 37026
subst 36996 36988 36642 37025 37027
+ 0 36991
= 36992 37029
spec 59 20 3284
refl 36989
law 37032
subst 37030 36987 20 37031 37033
subst 36993 36994 36962 37028 37034
* 118 222
+ 36990 340
= 37036 37037
spec 37021 57 37022
spec 37038 3426 37039
subst 36961 36989 36962 37035 37040
subst 36961 36962 36948 36986 37041
= 36632 340
= 3361 0
+ 36958 57
= 37045 0
+ 8 3475
+ 20 222
+ 57 28
= 37048 37049
+ 118 11
+ 8 119
= 37051 37052
all 37053
spec 37 8 3284
spec 37054 57 37055
spec 37050 8 37056
+ 20 57
+ 20 37058
= 37059 28
= 28 45
spec 18 8 3284
spec 37061 57 37062
refl 3438
law 37064
subst 37060 3437 3475 37063 37065
+ 36958 0
+ 20 28
= 37067 37068
= 165 37051
all 37070
spec 26 8 3284
spec 37071 8 37072
spec 37069 57 37073
subst 37046 3438 37047 37066 37074
subst 37046 37047 36839 37057 37075
= 3361 1046
= 1052 0
* 1069 20
= 37079 0
* 57 20
+ 37081 37081
= 37082 0
+ 20 37081
= 37084 28
spec 62 8 3284
refl 3462
law 37087
subst 37085 223 8 37086 37088
+ 0 37081
= 37082 37090
refl 3459
law 37092
subst 37091 223 8 37086 37093
subst 37083 3462 3426 37089 37094
spec 3474 8 3481
subst 37080 3459 3426 37095 37096
* 0 20
= 1052 37098
refl 1074
law 37100
subst 37099 1049 1069 3500 37101
subst 37078 3456 3426 37097 37102
refl 1602
law 37104
subst 37077 1074 3426 37103 37105
subst 37044 3427 36839 37076 37106
refl 1603
law 37108
subst 37043 1602 36839 37107 37109
subst 36633 36957 36948 37042 37110
subst 36633 36948 36634 36956 37111
subst 36633 36634 1606 36946 37112
intro 37113
gen 37114
gen 37115
gen 37116
mp 1611 36631 37117
intro 37118
= 1598 0
+ 1593 7061
= 37121 0
+ 36517 6652
= 37123 0
= 37123 6827
refl 37123
law 37126
subst 37125 36517 1592 36551 37127
subst 37124 6821 1596 6826 37128
subst 37124 1596 1596 6820 37129
+ 1593 7573
+ 36517 5
= 37131 37132
spec 36564 1 36573
spec 37133 57 37134
subst 37122 37123 1596 37130 37135
subst 3693 57 7061 7126 3697
= 1598 1046
subst 37138 1593 1593 3932 3697
subst 37120 1598 37121 37137 37139
subst 37120 37121 1596 37136 37140
mp 1599 37119 37141
intro 37142
+ 7061 1593
= 37144 0
+ 1 1589
* 1049 37146
+ 37147 3487
= 37148 0
+ 1592 3487
= 37150 6822
refl 37150
law 37152
subst 37151 3487 57 3491 37153
= 37148 6960
= 37147 1063
spec 6 1589 3284
refl 37147
law 37158
subst 37156 37146 1589 37157 37159
refl 37148
law 37161
subst 37155 37147 1592 37160 37162
subst 37149 37150 1596 37154 37163
subst 37149 1596 1596 6820 37164
+ 7061 6822
+ 37147 222
= 37166 37167
+ 7088 6822
+ 37147 11
= 37169 37170
all 37171
spec 7099 1589 7100
spec 37172 57 37173
spec 37168 1 37174
subst 37145 37148 1596 37165 37175
= 37144 7105
refl 37144
law 37178
subst 37177 1593 1593 3932 37179
subst 3940 57 7061 7126 3937
subst 3689 37144 37144 37180 37181
subst 3689 37144 1596 37176 37182
mp 1597 37143 37183
intro 37184
= 1591 0
* 1049 1587
+ 37187 7605
= 37188 0
= 0 1593
spec 3 1592 3284
subst 37190 1593 1592 37191 3932
subst 3930 1592 1593 37192 3932
subst 3923 3924 3924 3929 37193
subst 3923 3924 1593 3925 37194
+ 1592 7605
= 37196 6822
refl 37196
law 37198
subst 37197 7605 1 7624 37199
= 37188 7628
= 37187 1063
refl 37187
law 37203
subst 37202 1587 1589 3284 37204
refl 37188
law 37206
subst 37201 37187 1592 37205 37207
subst 37189 37196 1593 37200 37208
subst 37189 1593 1593 37195 37209
* 1071 6877
+ 37187 3701
= 37211 37212
spec 7647 1585 7648
spec 37213 1 37214
subst 37186 37188 1593 37210 37215
subst 3702 1589 1589 3902 3907
subst 37186 1591 1593 37216 37217
mp 1594 37185 37218
intro 37219
= 1587 0
+ 36306 7605
= 37222 0
subst 3713 1588 1589 36317 3902
subst 3703 3704 3704 3712 37224
subst 3703 3704 1589 3705 37225
+ 1588 7605
= 37227 6877
refl 37227
law 37229
subst 37228 7605 1 7624 37230
= 37222 7628
refl 37222
law 37233
subst 37232 36306 1588 36332 37234
subst 37223 37227 1589 37231 37235
subst 37223 1589 1589 37226 37236
spec 36340 1 36341
subst 37221 37222 1589 37237 37238
subst 3715 1585 1585 3887 3892
subst 37221 1587 1589 37239 37240
mp 1590 37220 37241
intro 37242
= 1583 0
* 1049 1581
+ 37245 7605
= 37246 0
spec 3 1584 3284
subst 7238 1585 1584 37248 3887
subst 3724 1584 1585 37249 3887
subst 3716 3717 3717 3723 37250
subst 3716 3717 1585 3718 37251
+ 1584 7605
= 37253 7240
refl 37253
law 37255
subst 37254 7605 1 7624 37256
= 37246 7628
= 37245 1063
refl 37245
law 37260
subst 37259 1581 1579 3284 37261
refl 37246
law 37263
subst 37258 37245 1584 37262 37264
subst 37247 37253 1585 37257 37265
subst 37247 1585 1585 37252 37266
* 1071 12789
+ 37245 3701
= 37268 37269
spec 7647 1573 7648
spec 37270 1 37271
subst 37244 37246 1585 37267 37272
subst 3726 1579 1579 3872 3877
subst 37244 1583 1585 37273 37274
mp 1586 37243 37275
intro 37276
= 1581 0
+ 30403 3784
= 37279 0
+ 1575 1071
= 37281 0
= 1577 28613
refl 1577
law 37284
subst 37283 1071 1071 4535 37285
= 37281 10175
refl 37281
law 37288
subst 37287 1575 1576 30407 37289
subst 37282 1577 1577 37286 37290
subst 37282 1577 1579 3284 37291
+ 1575 3784
= 37293 7013
refl 37293
law 37295
subst 37294 3784 1071 3785 37296
= 37279 10193
refl 37279
law 37299
subst 37298 30403 1575 30420 37300
subst 37280 37293 37281 37297 37301
subst 37280 37281 1579 37292 37302
spec 30428 57 30429
subst 37278 37279 1579 37303 37304
subst 3737 1573 1573 3857 3862
subst 37278 1581 1579 37305 37306
mp 1582 37277 37307
intro 37308
= 1577 0
+ 12784 7178
= 37311 0
= 37311 7188
refl 37311
law 37314
subst 37313 12784 1578 12796 37315
subst 37312 18337 1579 18341 37316
subst 37312 1579 1579 12788 37317
+ 1576 6799
+ 12784 5
= 37319 37320
+ 29041 6799
+ 12784 11
= 37322 37323
all 37324
spec 29052 57 29053
spec 37325 1 37326
spec 37321 1 37327
subst 37310 37311 1579 37318 37328
= 1577 10175
subst 37330 1576 1576 28643 37285
subst 37310 1577 1577 37286 37331
subst 37310 1577 1579 37329 37332
mp 1580 37309 37333
intro 37334
= 1572 0
+ 1568 7061
= 37337 0
+ 1562 1
* 1049 37339
+ 37340 6652
= 37341 0
= 37341 6827
= 37340 1063
spec 3 1562 3284
refl 37340
law 37346
subst 37344 37339 1562 37345 37347
refl 37341
law 37349
subst 37343 37340 1567 37348 37350
subst 37342 18380 1573 18384 37351
subst 37342 1573 1573 18379 37352
+ 1568 7573
+ 37340 5
= 37354 37355
+ 1567 8
+ 37357 7573
+ 37340 11
= 37358 37359
all 37360
+ 37357 1053
+ 1562 20
* 1049 37363
+ 37364 11
= 37362 37365
all 37366
all 37367
spec 1061 1562 3284
spec 37368 1 37369
spec 37361 1 37370
spec 37356 57 37371
subst 37338 37341 1573 37353 37372
subst 3740 57 7061 7126 3742
= 1572 1046
subst 37375 1568 1568 7353 3742
subst 37336 1572 37337 37374 37376
subst 37336 37337 1573 37373 37377
mp 1574 37335 37378
intro 37379
= 1570 0
+ 28039 3784
= 37382 0
+ 1564 1071
= 37384 0
= 1566 19661
refl 1566
law 37387
subst 37386 1071 1071 4535 37388
= 37384 10175
refl 37384
law 37391
subst 37390 1564 1565 28043 37392
subst 37385 1566 1566 37389 37393
subst 37385 1566 1568 3284 37394
+ 1564 3784
= 37396 7371
refl 37396
law 37398
subst 37397 3784 1071 3785 37399
= 37382 10193
refl 37382
law 37402
subst 37401 28039 1564 28056 37403
subst 37383 37396 37384 37400 37404
subst 37383 37384 1568 37395 37405
spec 28064 57 28065
subst 37381 37382 1568 37406 37407
subst 3746 1562 1562 3842 3847
subst 37381 1570 1568 37408 37409
mp 1571 37380 37410
intro 37411
= 1566 0
+ 7348 7178
= 37414 0
= 37414 7188
refl 37414
law 37417
subst 37416 7348 1567 7362 37418
subst 37415 12104 1568 12108 37419
subst 37415 1568 1568 7354 37420
+ 1565 6799
+ 7348 5
= 37422 37423
+ 29352 6799
+ 7348 11
= 37425 37426
all 37427
spec 29363 57 29364
spec 37428 1 37429
spec 37424 1 37430
subst 37413 37414 1568 37421 37431
= 1566 10175
subst 37433 1565 1565 19691 37388
subst 37413 1566 1566 37389 37434
subst 37413 1566 1568 37432 37435
mp 1569 37412 37436
intro 37437
= 1561 0
+ 1559 7061
= 37440 0
* 1049 3757
+ 37442 6652
= 37443 0
= 37443 6827
= 37442 1063
refl 37442
law 37447
subst 37446 3757 1553 3758 37448
refl 37443
law 37450
subst 37445 37442 1558 37449 37451
subst 37444 12881 1562 12885 37452
subst 37444 1562 1562 12155 37453
+ 1559 7573
+ 37442 5
= 37455 37456
+ 23537 7573
+ 37442 11
= 37458 37459
all 37460
spec 23548 1 23549
spec 37461 1 37462
spec 37457 57 37463
subst 37441 37443 1562 37454 37464
subst 3749 57 7061 7126 3751
= 1561 1046
subst 37467 1559 1559 7428 3751
subst 37439 1561 37440 37466 37468
subst 37439 37440 1562 37465 37469
mp 1563 37438 37470
intro 37471
= 1557 0
+ 31931 7605
= 37474 0
subst 19676 1558 1559 31942 7428
subst 19669 19670 19670 19675 37476
subst 19669 19670 1559 19671 37477
+ 1558 7605
= 37479 7430
refl 37479
law 37481
subst 37480 7605 1 7624 37482
= 37474 7628
refl 37474
law 37485
subst 37484 31931 1558 31957 37486
subst 37475 37479 1559 37483 37487
subst 37475 1559 1559 37478 37488
spec 31965 1 31966
subst 37473 37474 1559 37489 37490
subst 3755 1553 1553 3827 3832
subst 37473 1557 1559 37491 37492
mp 1560 37472 37493
intro 37494
= 1555 0
* 1049 1114
+ 37497 3784
= 37498 0
+ 1109 1071
= 37500 0
= 1551 8365
refl 1551
law 37503
subst 37502 1071 1071 4535 37504
= 37500 10175
spec 3 1109 3284
subst 27327 1110 1109 37507 11473
refl 37500
law 37509
subst 37506 1109 1110 37508 37510
subst 37501 1551 1551 37505 37511
subst 37501 1551 1553 3284 37512
+ 1109 3784
= 37514 7503
refl 37514
law 37516
subst 37515 3784 1071 3785 37517
= 37498 10193
= 37497 1063
refl 37497
law 37521
subst 37520 1114 1106 3284 37522
refl 37498
law 37524
subst 37519 37497 1109 37523 37525
subst 37499 37514 37500 37518 37526
subst 37499 37500 1553 37513 37527
* 1071 8084
+ 37497 3701
= 37529 37530
spec 7647 1102 7648
spec 37531 57 37532
subst 37496 37498 1553 37528 37533
subst 3766 1149 1149 3812 3817
subst 37496 1555 1553 37534 37535
mp 1556 37495 37536
intro 37537
= 1551 0
+ 18452 7178
= 37540 0
= 37540 7188
refl 37540
law 37543
subst 37542 18452 1552 18461 37544
subst 37541 12924 1553 12928 37545
subst 37541 1553 1553 12923 37546
+ 1110 6799
+ 18452 5
= 37548 37549
+ 15324 6799
+ 18452 11
= 37551 37552
all 37553
spec 15335 57 15336
spec 37554 1 37555
spec 37550 1 37556
subst 37539 37540 1553 37547 37557
= 1551 10175
subst 37559 1110 1110 11473 37504
subst 37539 1551 1551 37505 37560
subst 37539 1551 1553 37558 37561
mp 1554 37538 37562
intro 37563
* 1110 9
= 10 37565
imp 37566 95
all 37567
imp 37568 95
= 37565 1530
imp 37570 95
all 37571
imp 37572 95
s 605
* 1110 37574
= 751 37575
imp 37576 95
all 37577
imp 37578 95
= 340 37575
imp 37580 95
all 37581
imp 37582 95
imp 37583 95
imp 579 37584
imp 37585 95
imp 37586 1014
imp 37586 95
imp 37588 1017
imp 37589 95
imp 37587 37590
imp 37591 95
imp 1006 37592
imp 555 37593
imp 37579 37594
all 37595
all 37596
all 37597
* 1110 647
s 37599
* 37600 8
s 37601
= 751 37602
imp 37603 95
all 37604
imp 37605 95
* 0 37602
+ 37607 118
= 20 37608
imp 37609 95
all 37610
imp 37611 95
imp 37612 95
imp 37606 37613
imp 37614 95
imp 37615 95
imp 37598 37616
imp 37617 95
imp 37618 95
imp 237 37619
imp 37620 95
imp 37621 95
all 37622
imp 37623 95
imp 37624 95
all 37625
imp 37626 95
* 1110 174
s 37628
+ 37629 0
= 37630 8
imp 37631 95
all 37632
imp 37633 95
imp 37634 95
imp 37627 37635
imp 37636 95
imp 37637 95
all 37638
imp 37639 95
imp 37640 95
imp 37573 37641
imp 37642 95
imp 37643 95
imp 37569 37644
imp 37645 95
* 1110 199
spec 1547 37647 3284
= 10 9
imp 37649 95
all 37650
imp 37651 95
= 175 174
imp 37653 95
all 37654
imp 37655 95
imp 192 192
imp 37656 37657
spec 3413 199 3414
spec 37658 37647 37659
spec 98 199 3284
mp 37652 37660 37661
* 9 57
+ 37663 0
= 37664 37565
imp 37665 95
all 37666
imp 37667 95
= 10 37663
imp 37669 95
all 37670
imp 37671 95
* 174 57
= 175 37673
imp 37674 95
all 37675
imp 37676 95
+ 37673 0
= 37678 8
imp 37679 95
all 37680
imp 37681 95
imp 37682 192
imp 37677 37683
* 199 57
spec 3413 37685 3414
spec 37684 37647 37686
= 199 37685
imp 3518 192
spec 116 199 3284
spec 37689 37685 37690
= 0 37663
spec 59 199 3284
refl 37685
law 37694
subst 37692 37685 199 37693 37695
mp 37688 37691 37696
mp 37672 37687 37697
* 9 1110
+ 37699 0
= 37700 37565
imp 37701 95
all 37702
imp 37703 95
= 37664 37699
imp 37705 95
all 37706
imp 37707 95
* 174 1110
= 37678 37709
imp 37710 95
all 37711
imp 37712 95
+ 37709 0
= 37714 8
imp 37715 95
all 37716
imp 37717 95
imp 37718 37682
imp 37713 37719
* 385 57
+ 37721 0
= 37722 20
imp 37723 95
all 37724
imp 37725 95
= 37722 8
imp 37727 95
all 37728
imp 37729 95
imp 114 37730
imp 37726 37731
all 37732
* 199 1110
spec 131 37685 3284
spec 37733 37734 37735
spec 37720 37647 37736
= 222 1110
imp 37738 95
all 37739
imp 37740 95
* 174 8
= 37678 37742
imp 37743 95
all 37744
imp 37745 95
imp 331 37746
imp 37656 37747
= 751 385
imp 37749 95
all 37750
imp 37751 95
* 385 20
+ 37753 0
* 385 8
= 37754 37755
imp 37756 95
all 37757
imp 37758 95
imp 114 37759
imp 37752 37760
all 37761
* 647 20
+ 37763 0
= 37764 154
imp 37765 95
all 37766
imp 37767 95
imp 114 37768
imp 1131 37769
all 37770
all 37771
spec 163 199 3284
spec 37772 199 37773
spec 37762 57 37774
spec 37748 1110 37775
mp 37652 37776 37661
spec 37739 1099 3284
= 1108 0
subst 27327 1110 1110 11476 11473
= 1108 222
refl 1108
law 37782
subst 37781 1099 1099 6345 37783
= 1108 9719
subst 37785 57 57 3695 37783
subst 37779 1108 1108 37784 37786
subst 37779 1108 1110 3284 37787
subst 37779 1110 1110 37780 37788
mp 1111 37778 37789
intro 37790
mp 37741 37777 37791
mp 37708 37737 37792
= 37734 37647
= 37699 0
imp 37795 37718
spec 116 37734 3284
spec 37796 37647 37797
* 0 9
= 64 37799
spec 72 199 3284
spec 37800 1110 37801
mp 37794 37798 37802
mp 37704 37793 37803
mp 37668 37698 37804
mp 37569 37662 37805
mp 37569 3284 37806
* 1126 199
+ 37808 37808
= 37647 37809
spec 37571 37808 3284
= 37565 0
* 1049 1126
* 37813 199
* 37813 9
= 37815 0
* 1049 37808
* 1126 9
* 1049 37818
= 37819 0
+ 0 1530
+ 0 37821
+ 0 37822
+ 0 37823
+ 0 37824
+ 0 37825
+ 0 37826
+ 0 37827
+ 0 37828
+ 0 37829
+ 57 37830
+ 57 37831
+ 57 37832
+ 57 37833
+ 57 37834
+ 57 37835
+ 57 37836
+ 57 37837
+ 57 37838
+ 57 37839
+ 57 37840
+ 57 37841
+ 37818 37818
= 0 37843
= 37843 0
+ 57 37824
+ 57 37846
+ 57 37847
+ 57 37848
+ 57 37849
+ 57 37850
+ 37851 37851
+ 8 3426
+ 8 37853
+ 8 37854
+ 8 37855
+ 57 37856
+ 57 37857
+ 57 37858
+ 57 37859
+ 57 37860
+ 57 37861
+ 37862 37862
= 37863 0
+ 37850 37851
+ 57 37865
+ 37861 37862
+ 57 37867
= 37868 222
= 37867 0
+ 37849 37851
+ 57 37871
+ 37860 37862
+ 57 37873
= 37874 222
= 37873 0
+ 37848 37851
+ 57 37877
+ 37859 37862
+ 57 37879
= 37880 222
= 37879 0
+ 37847 37851
+ 57 37883
+ 37858 37862
+ 57 37885
= 37886 222
= 37885 0
+ 37846 37851
+ 57 37889
+ 37857 37862
+ 57 37891
= 37892 222
= 37891 0
+ 37824 37851
+ 57 37895
+ 37856 37862
+ 57 37897
= 37898 222
= 37897 0
+ 57 37829
+ 57 37901
+ 57 37902
+ 57 37903
+ 57 37904
+ 57 37905
+ 0 37906
+ 8 37856
+ 8 37908
+ 8 37909
+ 8 37910
+ 8 37911
+ 57 37912
+ 57 37913
+ 57 37914
+ 57 37915
+ 57 37916
+ 57 37917
+ 8 37918
= 37919 0
+ 0 37905
+ 57 37921
+ 8 37917
+ 57 37923
= 37924 222
= 37923 0
+ 0 37904
+ 57 37927
+ 8 37916
+ 57 37929
= 37930 222
= 37929 0
+ 0 37903
+ 57 37933
+ 8 37915
+ 57 37935
= 37936 222
= 37935 0
+ 0 37902
+ 57 37939
+ 8 37914
+ 57 37941
= 37942 222
= 37941 0
+ 0 37901
+ 57 37945
+ 8 37913
+ 57 37947
= 37948 222
spec 3432 37829 3434
refl 37946
law 37951
subst 37949 37945 37831 37950 37952
spec 3432 37901 3434
subst 37944 37946 37832 37953 37954
refl 37940
law 37956
subst 37943 37939 37832 37955 37957
spec 3432 37902 3434
subst 37938 37940 37833 37958 37959
refl 37934
law 37961
subst 37937 37933 37833 37960 37962
spec 3432 37903 3434
subst 37932 37934 37834 37963 37964
refl 37928
law 37966
subst 37931 37927 37834 37965 37967
spec 3432 37904 3434
subst 37926 37928 37835 37968 37969
refl 37922
law 37971
subst 37925 37921 37835 37970 37972
spec 3432 37905 3434
subst 37920 37922 37836 37973 37974
+ 37823 37851
+ 0 37976
+ 37855 37862
+ 8 37978
= 37979 11
= 37978 0
+ 57 37828
+ 57 37982
+ 57 37983
+ 57 37984
+ 57 37985
+ 57 37986
+ 0 37987
+ 57 37911
+ 57 37989
+ 57 37990
+ 57 37991
+ 57 37992
+ 57 37993
+ 8 37994
= 37995 0
+ 0 37986
+ 57 37997
+ 8 37993
+ 57 37999
= 38000 222
= 37999 0
+ 0 37985
+ 57 38003
+ 8 37992
+ 57 38005
= 38006 222
= 38005 0
+ 0 37984
+ 57 38009
+ 8 37991
+ 57 38011
= 38012 222
= 38011 0
+ 0 37983
+ 57 38015
+ 8 37990
+ 57 38017
= 38018 222
= 38017 0
+ 0 37982
+ 57 38021
+ 8 37989
+ 57 38023
= 38024 222
spec 3432 37828 3434
refl 38022
law 38027
subst 38025 38021 37901 38026 38028
spec 3432 37982 3434
subst 38020 38022 37902 38029 38030
refl 38016
law 38032
subst 38019 38015 37902 38031 38033
spec 3432 37983 3434
subst 38014 38016 37903 38034 38035
refl 38010
law 38037
subst 38013 38009 37903 38036 38038
spec 3432 37984 3434
subst 38008 38010 37904 38039 38040
refl 38004
law 38042
subst 38007 38003 37904 38041 38043
spec 3432 37985 3434
subst 38002 38004 37905 38044 38045
refl 37998
law 38047
subst 38001 37997 37905 38046 38048
spec 3432 37986 3434
subst 37996 37998 37906 38049 38050
+ 37822 37851
+ 0 38052
+ 37854 37862
+ 8 38054
= 38055 11
= 38054 0
+ 57 37827
+ 57 38058
+ 57 38059
+ 57 38060
+ 57 38061
+ 57 38062
+ 0 38063
+ 57 37910
+ 57 38065
+ 57 38066
+ 57 38067
+ 57 38068
+ 57 38069
+ 8 38070
= 38071 0
+ 0 38062
+ 57 38073
+ 8 38069
+ 57 38075
= 38076 222
= 38075 0
+ 0 38061
+ 57 38079
+ 8 38068
+ 57 38081
= 38082 222
= 38081 0
+ 0 38060
+ 57 38085
+ 8 38067
+ 57 38087
= 38088 222
= 38087 0
+ 0 38059
+ 57 38091
+ 8 38066
+ 57 38093
= 38094 222
= 38093 0
+ 0 38058
+ 57 38097
+ 8 38065
+ 57 38099
= 38100 222
spec 3432 37827 3434
refl 38098
law 38103
subst 38101 38097 37982 38102 38104
spec 3432 38058 3434
subst 38096 38098 37983 38105 38106
refl 38092
law 38108
subst 38095 38091 37983 38107 38109
spec 3432 38059 3434
subst 38090 38092 37984 38110 38111
refl 38086
law 38113
subst 38089 38085 37984 38112 38114
spec 3432 38060 3434
subst 38084 38086 37985 38115 38116
refl 38080
law 38118
subst 38083 38079 37985 38117 38119
spec 3432 38061 3434
subst 38078 38080 37986 38120 38121
refl 38074
law 38123
subst 38077 38073 37986 38122 38124
spec 3432 38062 3434
subst 38072 38074 37987 38125 38126
+ 37821 37851
+ 0 38128
+ 37853 37862
+ 8 38130
= 38131 11
= 38130 0
+ 57 37826
+ 57 38134
+ 57 38135
+ 57 38136
+ 57 38137
+ 57 38138
+ 0 38139
+ 57 37909
+ 57 38141
+ 57 38142
+ 57 38143
+ 57 38144
+ 57 38145
+ 8 38146
= 38147 0
+ 0 38138
+ 57 38149
+ 8 38145
+ 57 38151
= 38152 222
= 38151 0
+ 0 38137
+ 57 38155
+ 8 38144
+ 57 38157
= 38158 222
= 38157 0
+ 0 38136
+ 57 38161
+ 8 38143
+ 57 38163
= 38164 222
= 38163 0
+ 0 38135
+ 57 38167
+ 8 38142
+ 57 38169
= 38170 222
= 38169 0
+ 0 38134
+ 57 38173
+ 8 38141
+ 57 38175
= 38176 222
spec 3432 37826 3434
refl 38174
law 38179
subst 38177 38173 38058 38178 38180
spec 3432 38134 3434
subst 38172 38174 38059 38181 38182
refl 38168
law 38184
subst 38171 38167 38059 38183 38185
spec 3432 38135 3434
subst 38166 38168 38060 38186 38187
refl 38162
law 38189
subst 38165 38161 38060 38188 38190
spec 3432 38136 3434
subst 38160 38162 38061 38191 38192
refl 38156
law 38194
subst 38159 38155 38061 38193 38195
spec 3432 38137 3434
subst 38154 38156 38062 38196 38197
refl 38150
law 38199
subst 38153 38149 38062 38198 38200
spec 3432 38138 3434
subst 38148 38150 38063 38201 38202
+ 1530 37851
+ 0 38204
+ 3426 37862
+ 8 38206
= 38207 11
= 38206 0
+ 57 37825
+ 57 38210
+ 57 38211
+ 57 38212
+ 57 38213
+ 57 38214
+ 0 38215
+ 57 37908
+ 57 38217
+ 57 38218
+ 57 38219
+ 57 38220
+ 57 38221
+ 8 38222
= 38223 0
+ 0 38214
+ 57 38225
+ 8 38221
+ 57 38227
= 38228 222
= 38227 0
+ 0 38213
+ 57 38231
+ 8 38220
+ 57 38233
= 38234 222
= 38233 0
+ 0 38212
+ 57 38237
+ 8 38219
+ 57 38239
= 38240 222
= 38239 0
+ 0 38211
+ 57 38243
+ 8 38218
+ 57 38245
= 38246 222
= 38245 0
+ 0 38210
+ 57 38249
+ 8 38217
+ 57 38251
= 38252 222
spec 3432 37825 3434
refl 38250
law 38255
subst 38253 38249 38134 38254 38256
spec 3432 38210 3434
subst 38248 38250 38135 38257 38258
refl 38244
law 38260
subst 38247 38243 38135 38259 38261
spec 3432 38211 3434
subst 38242 38244 38136 38262 38263
refl 38238
law 38265
subst 38241 38237 38136 38264 38266
spec 3432 38212 3434
subst 38236 38238 38137 38267 38268
refl 38232
law 38270
subst 38235 38231 38137 38269 38271
spec 3432 38213 3434
subst 38230 38232 38138 38272 38273
refl 38226
law 38275
subst 38229 38225 38138 38274 38276
spec 3432 38214 3434
subst 38224 38226 38139 38277 38278
+ 0 37851
+ 0 38280
+ 8 37862
+ 8 38282
= 38283 11
= 38282 0
+ 0 37850
+ 57 38286
+ 8 37861
+ 57 38288
= 38289 222
= 38288 0
+ 0 37849
+ 57 38292
+ 8 37860
+ 57 38294
= 38295 222
= 38294 0
+ 0 37848
+ 57 38298
+ 8 37859
+ 57 38300
= 38301 222
= 38300 0
+ 0 37847
+ 57 38304
+ 8 37858
+ 57 38306
= 38307 222
= 38306 0
+ 0 37846
+ 57 38310
+ 8 37857
+ 57 38312
= 38313 222
spec 3432 37824 3434
refl 38311
law 38316
subst 38314 38310 38210 38315 38317
spec 3432 37846 3434
subst 38309 38311 38211 38318 38319
refl 38305
law 38321
subst 38308 38304 38211 38320 38322
spec 3432 37847 3434
subst 38303 38305 38212 38323 38324
refl 38299
law 38326
subst 38302 38298 38212 38325 38327
spec 3432 37848 3434
subst 38297 38299 38213 38328 38329
refl 38293
law 38331
subst 38296 38292 38213 38330 38332
spec 3432 37849 3434
subst 38291 38293 38214 38333 38334
refl 38287
law 38336
subst 38290 38286 38214 38335 38337
spec 3432 37850 3434
subst 38285 38287 38215 38338 38339
refl 38281
law 38341
subst 38284 38280 38215 38340 38342
spec 3447 37851 3449
subst 38209 38281 38216 38343 38344
subst 38209 38216 38139 38279 38345
refl 38205
law 38347
subst 38208 38204 38139 38346 38348
+ 37853 0
+ 8 3445
= 38350 38351
spec 25 1530 3448
spec 38352 37851 38353
subst 38133 38205 38140 38349 38354
subst 38133 38140 38063 38203 38355
refl 38129
law 38357
subst 38132 38128 38063 38356 38358
+ 37854 0
+ 8 38350
= 38360 38361
spec 25 37821 3448
spec 38362 37851 38363
subst 38057 38129 38064 38359 38364
subst 38057 38064 37987 38127 38365
refl 38053
law 38367
subst 38056 38052 37987 38366 38368
+ 37855 0
+ 8 38360
= 38370 38371
spec 25 37822 3448
spec 38372 37851 38373
subst 37981 38053 37988 38369 38374
subst 37981 37988 37906 38051 38375
refl 37977
law 38377
subst 37980 37976 37906 38376 38378
+ 37856 0
+ 8 38370
= 38380 38381
spec 25 37823 3448
spec 38382 37851 38383
subst 37900 37977 37907 38379 38384
subst 37900 37907 37836 37975 38385
refl 37896
law 38387
subst 37899 37895 37836 38386 38388
+ 37857 0
+ 57 38380
= 38390 38391
spec 3513 37824 3514
spec 38392 37851 38393
subst 37894 37896 37837 38389 38394
refl 37890
law 38396
subst 37893 37889 37837 38395 38397
+ 37858 0
+ 57 38390
= 38399 38400
spec 3513 37846 3514
spec 38401 37851 38402
subst 37888 37890 37838 38398 38403
refl 37884
law 38405
subst 37887 37883 37838 38404 38406
+ 37859 0
+ 57 38399
= 38408 38409
spec 3513 37847 3514
spec 38410 37851 38411
subst 37882 37884 37839 38407 38412
refl 37878
law 38414
subst 37881 37877 37839 38413 38415
+ 37860 0
+ 57 38408
= 38417 38418
spec 3513 37848 3514
spec 38419 37851 38420
subst 37876 37878 37840 38416 38421
refl 37872
law 38423
subst 37875 37871 37840 38422 38424
+ 37861 0
+ 57 38417
= 38426 38427
spec 3513 37849 3514
spec 38428 37851 38429
subst 37870 37872 37841 38425 38430
refl 37866
law 38432
subst 37869 37865 37841 38431 38433
+ 37862 0
+ 57 38426
= 38435 38436
spec 3513 37850 3514
spec 38437 37851 38438
subst 37864 37866 37842 38434 38439
+ 37851 37808
+ 37862 37818
= 38442 38435
= 37818 0
+ 57 1069
+ 57 38445
+ 57 38446
+ 57 38447
* 38448 222
* 38448 3475
= 38450 0
+ 57 37823
+ 57 38452
+ 57 38453
+ 57 38454
+ 57 38455
+ 222 38456
+ 57 37855
+ 57 38458
+ 57 38459
+ 57 38460
+ 57 38461
+ 3475 38462
= 38463 0
+ 0 38456
+ 57 38465
+ 8 38462
+ 57 38467
= 38468 222
= 38467 0
+ 0 38455
+ 57 38471
+ 8 38461
+ 57 38473
= 38474 222
= 38473 0
+ 0 38454
+ 57 38477
+ 8 38460
+ 57 38479
= 38480 222
= 38479 0
+ 0 38453
+ 57 38483
+ 8 38459
+ 57 38485
= 38486 222
= 38485 0
+ 0 38452
+ 57 38489
+ 8 38458
+ 57 38491
= 38492 222
spec 3432 37823 3434
refl 38490
law 38495
subst 38493 38489 37846 38494 38496
spec 3432 38452 3434
subst 38488 38490 37847 38497 38498
refl 38484
law 38500
subst 38487 38483 37847 38499 38501
spec 3432 38453 3434
subst 38482 38484 37848 38502 38503
refl 38478
law 38505
subst 38481 38477 37848 38504 38506
spec 3432 38454 3434
subst 38476 38478 37849 38507 38508
refl 38472
law 38510
subst 38475 38471 37849 38509 38511
spec 3432 38455 3434
subst 38470 38472 37850 38512 38513
refl 38466
law 38515
subst 38469 38465 37850 38514 38516
spec 3512 38456 3515
subst 38464 38466 37851 38517 38518
* 57 222
* 38447 222
+ 38520 38521
* 57 3475
* 38447 3475
+ 38523 38524
= 38525 0
+ 222 38521
+ 3475 38524
= 38528 3511
= 38524 0
+ 57 37822
+ 57 38531
+ 57 38532
+ 57 38533
+ 222 38534
+ 57 37854
+ 57 38536
+ 57 38537
+ 57 38538
+ 3475 38539
= 38540 0
+ 0 38534
+ 57 38542
+ 8 38539
+ 57 38544
= 38545 222
= 38544 0
+ 0 38533
+ 57 38548
+ 8 38538
+ 57 38550
= 38551 222
= 38550 0
+ 0 38532
+ 57 38554
+ 8 38537
+ 57 38556
= 38557 222
= 38556 0
+ 0 38531
+ 57 38560
+ 8 38536
+ 57 38562
= 38563 222
spec 3432 37822 3434
refl 38561
law 38566
subst 38564 38560 38452 38565 38567
spec 3432 38531 3434
subst 38559 38561 38453 38568 38569
refl 38555
law 38571
subst 38558 38554 38453 38570 38572
spec 3432 38532 3434
subst 38553 38555 38454 38573 38574
refl 38549
law 38576
subst 38552 38548 38454 38575 38577
spec 3432 38533 3434
subst 38547 38549 38455 38578 38579
refl 38543
law 38581
subst 38546 38542 38455 38580 38582
spec 3512 38534 3515
subst 38541 38543 38456 38583 38584
* 38446 222
+ 38520 38586
* 38446 3475
+ 38523 38588
= 38589 0
+ 222 38586
+ 3475 38588
= 38592 3511
= 38588 0
+ 57 37821
+ 57 38595
+ 57 38596
+ 222 38597
+ 57 37853
+ 57 38599
+ 57 38600
+ 3475 38601
= 38602 0
+ 0 38597
+ 57 38604
+ 8 38601
+ 57 38606
= 38607 222
= 38606 0
+ 0 38596
+ 57 38610
+ 8 38600
+ 57 38612
= 38613 222
= 38612 0
+ 0 38595
+ 57 38616
+ 8 38599
+ 57 38618
= 38619 222
spec 3432 37821 3434
refl 38617
law 38622
subst 38620 38616 38531 38621 38623
spec 3432 38595 3434
subst 38615 38617 38532 38624 38625
refl 38611
law 38627
subst 38614 38610 38532 38626 38628
spec 3432 38596 3434
subst 38609 38611 38533 38629 38630
refl 38605
law 38632
subst 38608 38604 38533 38631 38633
spec 3512 38597 3515
subst 38603 38605 38534 38634 38635
* 38445 222
+ 38520 38637
* 38445 3475
+ 38523 38639
= 38640 0
+ 222 38637
+ 3475 38639
= 38643 3511
= 38639 0
+ 57 3422
+ 222 38646
+ 57 36839
+ 3475 38648
= 38649 0
+ 0 38646
+ 57 38651
+ 8 38648
+ 57 38653
= 38654 222
= 38653 0
+ 0 3422
+ 57 38657
+ 8 36839
+ 57 38659
= 38660 222
spec 3432 1530 3434
refl 38658
law 38663
subst 38661 38657 38595 38662 38664
spec 3432 3422 3434
subst 38656 38658 38596 38665 38666
refl 38652
law 38668
subst 38655 38651 38596 38667 38669
spec 3512 38646 3515
subst 38650 38652 38597 38670 38671
* 1069 222
+ 38520 38673
* 1069 3475
+ 38523 38675
= 38676 0
+ 222 38673
+ 3475 38675
= 38679 3511
= 38675 0
+ 222 222
+ 3475 3475
= 38683 0
+ 57 3429
+ 57 37047
= 38686 222
refl 38685
law 38688
subst 38687 3429 3422 3435 38689
spec 3512 222 3515
subst 38684 38685 38646 38690 38691
+ 38520 38520
+ 38523 38523
= 38694 0
+ 222 38520
+ 3475 38523
= 38697 3511
= 38523 0
* 57 57
+ 38700 61
+ 38700 223
= 38702 0
+ 57 61
+ 57 223
= 38705 222
refl 38704
law 38707
subst 38706 61 0 3464 38708
= 38702 3468
spec 62 57 3284
refl 38701
law 38712
subst 38710 38700 57 38711 38713
subst 38703 38704 222 38709 38714
= 38520 38701
spec 36792 57 36793
spec 38716 0 38717
subst 38699 38701 222 38715 38718
refl 38696
law 38720
subst 38698 38520 222 38719 38721
+ 0 38523
= 38694 38723
refl 38693
law 38725
subst 38724 38520 222 38719 38726
subst 38695 38696 38682 38722 38727
spec 3474 222 3481
subst 38681 38693 38682 38728 38729
subst 38681 38682 38646 38692 38730
refl 38678
law 38732
subst 38680 38673 38646 38731 38733
+ 0 38675
= 38676 38735
refl 38674
law 38737
subst 38736 38520 222 38719 38738
subst 38677 38678 38647 38734 38739
* 38445 0
+ 61 3455
= 38741 38742
spec 3479 1069 3480
spec 38743 222 38744
subst 38645 38674 38647 38740 38745
subst 38645 38647 38597 38672 38746
refl 38642
law 38748
subst 38644 38637 38597 38747 38749
+ 0 38639
= 38640 38751
refl 38638
law 38753
subst 38752 38520 222 38719 38754
subst 38641 38642 38598 38750 38755
* 38446 0
+ 61 38741
= 38757 38758
spec 3479 38445 3480
spec 38759 222 38760
subst 38594 38638 38598 38756 38761
subst 38594 38598 38534 38636 38762
refl 38591
law 38764
subst 38593 38586 38534 38763 38765
+ 0 38588
= 38589 38767
refl 38587
law 38769
subst 38768 38520 222 38719 38770
subst 38590 38591 38535 38766 38771
* 38447 0
+ 61 38757
= 38773 38774
spec 3479 38446 3480
spec 38775 222 38776
subst 38530 38587 38535 38772 38777
subst 38530 38535 38456 38585 38778
refl 38527
law 38780
subst 38529 38521 38456 38779 38781
+ 0 38524
= 38525 38783
refl 38522
law 38785
subst 38784 38520 222 38719 38786
subst 38526 38527 38457 38782 38787
* 38448 0
+ 61 38773
= 38789 38790
spec 3479 38447 3480
spec 38791 222 38792
subst 38451 38522 38457 38788 38793
subst 38451 38457 37851 38519 38794
* 38448 199
* 38448 9
= 38797 38789
refl 38796
law 38799
subst 38798 199 222 3536 38800
= 37818 37799
= 1126 0
+ 38447 57
= 38804 0
+ 38446 57
+ 57 38806
= 38807 222
= 38806 0
+ 38445 57
+ 57 38810
= 38811 222
= 38810 0
+ 1069 57
+ 57 38814
= 38815 222
+ 1069 0
+ 57 222
= 38817 38818
spec 3513 57 3514
spec 38819 57 38820
refl 38815
law 38822
subst 38816 38814 38445 38821 38823
+ 38445 0
+ 57 38817
= 38825 38826
spec 3513 1069 3514
spec 38827 57 38828
subst 38813 38815 38446 38824 38829
refl 38811
law 38831
subst 38812 38810 38446 38830 38832
+ 38446 0
+ 57 38825
= 38834 38835
spec 3513 38445 3514
spec 38836 57 38837
subst 38809 38811 38447 38833 38838
refl 38807
law 38840
subst 38808 38806 38447 38839 38841
+ 38447 0
+ 57 38834
= 38843 38844
spec 3513 38446 3514
spec 38845 57 38846
subst 38805 38807 38448 38842 38847
s 38447
= 0 38804
+ 38447 1
s 38851
= 38852 199
add0 38447
law 38854
refl 38852
law 38856
subst 38853 38851 38447 38855 38857
addS 38447 1
law 38859
subst 38805 38852 38849 38858 38860
refl 38804
law 38862
subst 38850 38804 38849 38861 38863
= 1126 199
= 1124 0
s 38446
= 0 38806
+ 38446 1
s 38869
= 38870 199
add0 38446
law 38872
refl 38870
law 38874
subst 38871 38869 38446 38873 38875
addS 38446 1
law 38877
subst 38809 38870 38867 38876 38878
refl 38806
law 38880
subst 38868 38806 38867 38879 38881
= 1124 199
= 1122 0
s 38445
= 0 38810
+ 38445 1
s 38887
= 38888 199
add0 38445
law 38890
refl 38888
law 38892
subst 38889 38887 38445 38891 38893
addS 38445 1
law 38895
subst 38813 38888 38885 38894 38896
refl 38810
law 38898
subst 38886 38810 38885 38897 38899
= 1122 199
= 1118 0
s 1069
= 0 38814
= 38814 0
+ 1069 1
s 38906
= 38907 199
add0 1069
law 38909
refl 38907
law 38911
subst 38908 38906 1069 38910 38912
addS 1069 1
law 38914
subst 38905 38907 38903 38913 38915
refl 38814
law 38917
subst 38904 38814 38903 38916 38918
= 1118 199
refl 1118
law 38921
subst 38920 1049 1069 3500 38922
subst 38902 38903 38814 38919 38923
subst 38902 38814 38445 38821 38924
refl 1122
law 38926
subst 38901 1118 38445 38925 38927
subst 38884 38885 38810 38900 38928
subst 38884 38810 38446 38830 38929
refl 1124
law 38931
subst 38883 1122 38446 38930 38932
subst 38866 38867 38806 38882 38933
subst 38866 38806 38447 38839 38934
refl 1126
law 38936
subst 38865 1124 38447 38935 38937
subst 38803 38849 38804 38864 38938
subst 38803 38804 38448 38848 38939
refl 37808
law 38941
subst 38802 1126 38448 38940 38942
subst 38444 38796 38449 38801 38943
subst 38444 38449 37851 38795 38944
refl 38441
law 38946
subst 38443 37808 37851 38945 38947
+ 0 37818
= 37843 38949
refl 37809
law 38951
subst 38950 37808 37851 38945 38952
subst 37845 38441 37852 38948 38953
subst 37845 37852 37842 38440 38954
subst 37844 37809 37842 38955 38952
* 1069 37851
* 1069 37862
= 38958 0
* 57 37851
+ 38960 38960
* 57 37862
+ 38962 38962
= 38963 0
+ 37851 38960
+ 37862 38962
= 38966 38435
= 38962 0
* 57 37850
+ 38700 38969
* 57 37861
+ 38700 38971
= 38972 0
+ 57 38969
+ 57 38971
= 38975 222
= 38971 0
* 57 37849
+ 38700 38978
* 57 37860
+ 38700 38980
= 38981 0
+ 57 38978
+ 57 38980
= 38984 222
= 38980 0
* 57 37848
+ 38700 38987
* 57 37859
+ 38700 38989
= 38990 0
+ 57 38987
+ 57 38989
= 38993 222
= 38989 0
* 57 37847
+ 38700 38996
* 57 37858
+ 38700 38998
= 38999 0
+ 57 38996
+ 57 38998
= 39002 222
= 38998 0
* 57 37846
+ 38700 39005
* 57 37857
+ 38700 39007
= 39008 0
+ 57 39005
+ 57 39007
= 39011 222
= 39007 0
* 57 37824
+ 38700 39014
* 57 37856
+ 38700 39016
= 39017 0
+ 57 39014
+ 57 39016
= 39020 222
= 39016 0
* 57 37823
+ 61 39023
* 57 37855
+ 223 39025
= 39026 0
+ 0 39023
+ 8 39025
= 39029 11
= 39025 0
* 57 37822
+ 61 39032
* 57 37854
+ 223 39034
= 39035 0
+ 0 39032
+ 8 39034
= 39038 11
= 39034 0
* 57 37821
+ 61 39041
* 57 37853
+ 223 39043
= 39044 0
+ 0 39041
+ 8 39043
= 39047 11
= 39043 0
* 57 1530
+ 61 39050
* 57 3426
+ 223 39052
= 39053 0
+ 0 39050
+ 8 39052
= 39056 11
= 39052 0
spec 36791 0 36794
subst 39058 3458 1530 3473 39059
refl 39055
law 39061
subst 39057 39050 1530 39060 39062
+ 0 39052
= 39053 39064
refl 39051
law 39066
subst 39065 61 0 3464 39067
subst 39054 39055 37821 39063 39068
spec 36791 1530 36794
subst 39049 39051 37821 39069 39070
refl 39046
law 39072
subst 39048 39041 37821 39071 39073
+ 0 39043
= 39044 39075
refl 39042
law 39077
subst 39076 61 0 3464 39078
subst 39045 39046 37822 39074 39079
spec 36791 37821 36794
subst 39040 39042 37822 39080 39081
refl 39037
law 39083
subst 39039 39032 37822 39082 39084
+ 0 39034
= 39035 39086
refl 39033
law 39088
subst 39087 61 0 3464 39089
subst 39036 39037 37823 39085 39090
spec 36791 37822 36794
subst 39031 39033 37823 39091 39092
refl 39028
law 39094
subst 39030 39023 37823 39093 39095
+ 0 39025
= 39026 39097
refl 39024
law 39099
subst 39098 61 0 3464 39100
subst 39027 39028 37824 39096 39101
spec 36791 37823 36794
subst 39022 39024 37824 39102 39103
refl 39019
law 39105
subst 39021 39014 37824 39104 39106
+ 0 39016
= 39017 39108
refl 39015
law 39110
subst 39109 38700 57 38711 39111
subst 39018 39019 37846 39107 39112
spec 38716 37824 38717
subst 39013 39015 37846 39113 39114
refl 39010
law 39116
subst 39012 39005 37846 39115 39117
+ 0 39007
= 39008 39119
refl 39006
law 39121
subst 39120 38700 57 38711 39122
subst 39009 39010 37847 39118 39123
spec 38716 37846 38717
subst 39004 39006 37847 39124 39125
refl 39001
law 39127
subst 39003 38996 37847 39126 39128
+ 0 38998
= 38999 39130
refl 38997
law 39132
subst 39131 38700 57 38711 39133
subst 39000 39001 37848 39129 39134
spec 38716 37847 38717
subst 38995 38997 37848 39135 39136
refl 38992
law 39138
subst 38994 38987 37848 39137 39139
+ 0 38989
= 38990 39141
refl 38988
law 39143
subst 39142 38700 57 38711 39144
subst 38991 38992 37849 39140 39145
spec 38716 37848 38717
subst 38986 38988 37849 39146 39147
refl 38983
law 39149
subst 38985 38978 37849 39148 39150
+ 0 38980
= 38981 39152
refl 38979
law 39154
subst 39153 38700 57 38711 39155
subst 38982 38983 37850 39151 39156
spec 38716 37849 38717
subst 38977 38979 37850 39157 39158
refl 38974
law 39160
subst 38976 38969 37850 39159 39161
+ 0 38971
= 38972 39163
refl 38970
law 39165
subst 39164 38700 57 38711 39166
subst 38973 38974 37851 39162 39167
spec 38716 37850 38717
subst 38968 38970 37851 39168 39169
refl 38965
law 39171
subst 38967 38960 37851 39170 39172
+ 0 38962
= 38963 39174
refl 38961
law 39176
subst 39175 38960 37851 39170 39177
subst 38964 38965 37852 39173 39178
spec 3474 37851 3481
subst 38959 38961 37852 39179 39180
subst 38959 37852 37842 38440 39181
* 1069 37808
* 1069 37818
= 39184 3455
refl 39183
law 39186
subst 39185 37808 37851 38945 39187
* 0 37818
= 37819 39189
refl 37817
law 39191
subst 39190 1049 1069 3500 39192
subst 37820 39183 38957 39188 39193
subst 37820 38957 37842 39182 39194
subst 37820 37842 37809 38956 39195
* 37813 0
* 1126 0
* 1049 39198
= 39197 39199
* 1074 0
* 1049 65
= 39201 39202
all 39203
spec 92 1049 3284
spec 39204 1126 39205
spec 39200 199 39206
subst 37816 37817 37809 39196 39207
= 37565 37799
= 0 37813
= 37813 0
* 1071 1126
= 39212 3701
refl 39212
law 39214
subst 39213 1126 1106 3284 39215
* 0 1126
= 37813 39217
refl 37813
law 39219
subst 39218 1049 1071 3284 39220
subst 39211 39212 1116 39216 39221
subst 39211 1116 1110 3284 39222
subst 39210 37813 1110 39223 39220
subst 11464 1110 37813 39224 11476
refl 37647
law 39226
subst 39209 1110 37813 39225 39227
subst 37812 37814 37809 39208 39228
mp 37810 37811 39229
intro 39230
mp 37573 3284 39231
spec 1528 199 3284
spec 3997 199 4002
mp 326 39234 4008
mp 37652 39235 37661
mp 326 39233 39236
mp 37640 39232 39237
intro 39238
mp 37643 37807 39239
intro 39240
mp 37646 37648 39241
intro 39242
gen 39243
mp 1550 37564 39244
intro 39245
imp 1514 95
all 39247
* 1110 0
spec 1044 39249 3284
* 1110 776
= 751 39251
imp 39252 95
all 39253
imp 39254 95
= 340 39251
imp 39256 95
all 39257
imp 39258 95
imp 39259 95
imp 579 39260
imp 39261 95
imp 39262 1014
imp 39262 95
imp 39264 1017
imp 39265 95
imp 39263 39266
imp 39267 95
imp 1006 39268
imp 555 39269
imp 39255 39270
all 39271
all 39272
all 39273
* 1110 261
s 39275
* 39276 8
s 39277
= 751 39278
imp 39279 95
all 39280
imp 39281 95
* 0 39278
+ 39283 118
= 20 39284
imp 39285 95
all 39286
imp 39287 95
imp 39288 95
imp 39282 39289
imp 39290 95
imp 39291 95
imp 39274 39292
imp 39293 95
imp 39294 95
imp 237 39295
imp 39296 95
imp 39297 95
all 39298
imp 39299 95
imp 39300 95
all 39301
imp 39302 95
* 1110 118
s 39304
+ 39305 0
= 39306 8
imp 39307 95
all 39308
imp 39309 95
imp 39310 95
imp 39303 39311
imp 39312 95
imp 39313 95
all 39314
imp 39315 95
* 1110 809
= 751 39317
imp 39318 95
all 39319
imp 39320 95
= 340 39317
imp 39322 95
all 39323
imp 39324 95
imp 39325 95
imp 579 39326
imp 39327 95
imp 39328 1014
imp 39328 95
imp 39330 1017
imp 39331 95
imp 39329 39332
imp 39333 95
imp 1006 39334
imp 555 39335
imp 39321 39336
all 39337
all 39338
all 39339
* 1110 598
s 39341
* 39342 8
s 39343
= 751 39344
imp 39345 95
all 39346
imp 39347 95
* 0 39344
+ 39349 118
= 20 39350
imp 39351 95
all 39352
imp 39353 95
imp 39354 95
imp 39348 39355
imp 39356 95
imp 39357 95
imp 39340 39358
imp 39359 95
imp 39360 95
imp 237 39361
imp 39362 95
imp 39363 95
all 39364
imp 39365 95
imp 39366 95
all 39367
imp 39368 95
+ 1487 0
= 39370 8
imp 39371 95
all 39372
imp 39373 95
imp 39374 95
imp 39369 39375
imp 39376 95
imp 39377 95
all 39378
imp 39379 95
* 1110 4154
= 751 39381
imp 39382 95
all 39383
imp 39384 95
= 340 39381
imp 39386 95
all 39387
imp 39388 95
imp 39389 95
imp 579 39390
imp 39391 95
imp 39392 1014
imp 39392 95
imp 39394 1017
imp 39395 95
imp 39393 39396
imp 39397 95
imp 1006 39398
imp 555 39399
imp 39385 39400
all 39401
all 39402
all 39403
s 1183
* 39405 8
s 39406
= 751 39407
imp 39408 95
all 39409
imp 39410 95
* 0 39407
+ 39412 118
= 20 39413
imp 39414 95
all 39415
imp 39416 95
imp 39417 95
imp 39411 39418
imp 39419 95
imp 39420 95
imp 39404 39421
imp 39422 95
imp 39423 95
imp 237 39424
imp 39425 95
imp 39426 95
all 39427
imp 39428 95
imp 39429 95
all 39430
imp 39431 95
+ 39276 0
= 39433 8
imp 39434 95
all 39435
imp 39436 95
imp 39437 95
imp 39432 39438
imp 39439 95
imp 39440 95
all 39441
imp 39442 95
* 1106 261
s 39444
s 39445
* 39446 20
s 39447
= 10 39448
imp 39449 95
all 39450
imp 39451 95
* 0 39448
+ 39453 8
= 118 39454
imp 39455 95
all 39456
imp 39457 95
imp 39458 95
imp 39452 39459
imp 39460 95
imp 39461 95
all 39462
* 1106 118
s 39464
spec 420 39465 4252
* 1110 4254
= 751 39467
imp 39468 95
all 39469
imp 39470 95
= 340 39467
imp 39472 95
all 39473
imp 39474 95
imp 39475 95
imp 579 39476
imp 39477 95
imp 39478 1014
imp 39478 95
imp 39480 1017
imp 39481 95
imp 39479 39482
imp 39483 95
imp 1006 39484
imp 555 39485
imp 39471 39486
all 39487
all 39488
all 39489
s 39251
* 39491 8
s 39492
= 751 39493
imp 39494 95
all 39495
imp 39496 95
* 0 39493
+ 39498 118
= 20 39499
imp 39500 95
all 39501
imp 39502 95
imp 39503 95
imp 39497 39504
imp 39505 95
imp 39506 95
imp 39490 39507
imp 39508 95
imp 39509 95
imp 237 39510
imp 39511 95
imp 39512 95
all 39513
imp 39514 95
imp 39515 95
all 39516
imp 39517 95
+ 39342 0
= 39519 8
imp 39520 95
all 39521
imp 39522 95
imp 39523 95
imp 39518 39524
imp 39525 95
imp 39526 95
all 39527
imp 39528 95
= 4318 39407
imp 39530 95
all 39531
imp 39532 95
+ 39412 598
= 20 39534
imp 39535 95
all 39536
imp 39537 95
imp 39538 95
imp 39533 39539
imp 39540 95
imp 39541 95
imp 39404 39542
imp 39543 95
imp 39544 95
imp 237 39545
imp 39546 95
imp 39547 95
all 39548
imp 39549 95
imp 39550 95
all 39551
imp 39552 95
= 39433 133
imp 39554 95
all 39555
imp 39556 95
imp 39557 95
imp 39553 39558
imp 39559 95
spec 39527 118 3284
mp 39553 3284 3284
* 1155 261
+ 39563 0
= 39564 133
imp 39565 95
all 39566
imp 39567 95
= 39433 39563
imp 39569 95
all 39570
imp 39571 95
* 1155 598
= 39519 39573
imp 39574 95
all 39575
imp 39576 95
+ 39573 0
= 39578 8
imp 39579 95
all 39580
imp 39581 95
imp 39582 39523
imp 39577 39583
+ 39405 0
= 39585 20
imp 39586 95
all 39587
imp 39588 95
= 39585 8
imp 39590 95
all 39591
imp 39592 95
imp 114 39593
imp 39589 39594
all 39595
spec 131 1487 3284
spec 39596 1467 39597
spec 39584 118 39598
s 1110
+ 39600 0
= 39601 1155
imp 39602 95
all 39603
imp 39604 95
* 1155 8
= 39519 39606
imp 39607 95
all 39608
imp 39609 95
imp 4412 39610
imp 4407 39611
imp 39605 39612
= 1517 39606
imp 39614 95
all 39615
imp 39616 95
imp 114 39617
imp 260 39618
imp 39605 39619
all 39620
= 39601 118
imp 39622 95
all 39623
imp 39624 95
= 1517 154
imp 39626 95
all 39627
imp 39628 95
imp 114 39629
imp 260 39630
imp 39625 39631
all 39632
all 39633
spec 1143 1110 3284
spec 39634 1155 39635
spec 39621 133 39636
spec 39613 133 39637
+ 39600 1102
= 39639 1155
spec 39603 1102 3284
= 39639 0
subst 30447 1155 1155 8997 8994
= 1153 15341
refl 1153
law 39645
subst 39644 1102 1102 3800 39646
= 39639 15053
= 39600 0
spec 1047 1110 3284
subst 39649 1145 1146 3284 39650
= 39600 199
refl 39600
law 39653
subst 39652 1110 1110 11476 39654
subst 39649 39600 1146 39651 39655
refl 39639
law 39657
subst 39648 39600 1146 39656 39658
subst 39642 1153 1153 39647 39659
subst 39642 1153 1155 3284 39660
subst 39642 1155 1155 39643 39661
mp 39640 39641 39662
intro 39663
mp 39605 39638 39664
mp 4397 39665 3284
mp 4393 39666 4577
mp 39572 39599 39667
= 39564 8
imp 39669 95
all 39670
imp 39671 95
= 39578 20
imp 39673 95
all 39674
imp 39675 95
imp 114 39582
imp 39676 39677
* 1155 605
+ 39679 0
= 39680 20
imp 39681 95
all 39682
imp 39683 95
= 39680 8
imp 39685 95
all 39686
imp 39687 95
imp 114 39688
imp 39684 39689
all 39690
spec 131 1467 3284
spec 39691 0 39692
spec 39678 118 39693
imp 1215 39268
imp 1200 39695
imp 39255 39696
all 39697
all 39698
all 39699
imp 4641 39334
imp 4626 39701
imp 39321 39702
all 39703
all 39704
all 39705
* 1106 598
s 39707
s 39708
* 39709 118
s 39710
= 10 39711
imp 39712 95
all 39713
imp 39714 95
* 0 39711
+ 39716 8
= 133 39717
imp 39718 95
all 39719
imp 39720 95
imp 39721 95
imp 39715 39722
imp 39723 95
imp 39724 39582
imp 39706 39725
imp 4407 39726
imp 4686 39398
imp 4679 39728
imp 39385 39729
all 39730
all 39731
all 39732
* 1106 605
s 39734
s 39735
* 39736 20
s 39737
= 10 39738
imp 39739 95
all 39740
imp 39741 95
* 0 39738
+ 39743 8
= 261 39744
imp 39745 95
all 39746
imp 39747 95
imp 39748 95
imp 39742 39749
imp 39750 95
imp 39751 39688
imp 39733 39752
imp 4672 39753
all 39754
imp 1215 39484
imp 1200 39756
imp 39471 39757
all 39758
all 39759
all 39760
* 1106 776
s 39762
s 39763
* 39764 20
s 39765
= 10 39766
imp 39767 95
all 39768
imp 39769 95
* 0 39766
+ 39771 8
= 118 39772
imp 39773 95
all 39774
imp 39775 95
imp 39776 95
imp 39770 39777
imp 39778 95
* 1155 776
+ 39780 0
= 39781 8
imp 39782 95
all 39783
imp 39784 95
imp 39779 39785
imp 39761 39786
imp 4718 39787
all 39788
all 39789
spec 1478 133 3284
spec 39790 20 39791
spec 39755 8 39792
spec 39727 0 39793
mp 4397 39794 3284
mp 39700 39795 3284
mp 39461 39796 3284
mp 39672 39694 39797
* 39276 20
s 39799
= 648 39800
imp 39801 95
all 39802
imp 39803 95
* 0 39800
+ 39805 133
= 118 39806
imp 39807 95
all 39808
imp 39809 95
imp 39810 95
imp 39804 39811
imp 39812 95
+ 39275 0
= 39814 39275
imp 39815 95
all 39816
imp 39817 95
+ 39445 0
= 39819 39275
imp 39820 95
all 39821
imp 39822 95
+ 39708 0
= 39824 39341
imp 39825 95
all 39826
imp 39827 95
+ 39341 0
= 39829 39341
imp 39830 95
all 39831
imp 39832 95
= 175 39711
imp 39834 95
all 39835
imp 39836 95
+ 39716 20
= 133 39838
imp 39839 95
all 39840
imp 39841 95
imp 39842 95
imp 39837 39843
imp 39844 95
* 39342 118
s 39846
= 10 39847
imp 39848 95
all 39849
imp 39850 95
* 0 39847
+ 39852 8
= 133 39853
imp 39854 95
all 39855
imp 39856 95
imp 39857 95
imp 39851 39858
imp 39859 95
imp 39860 114
imp 39845 39861
imp 39833 39862
imp 39828 39863
+ 39735 0
= 39865 1183
imp 39866 95
all 39867
imp 39868 95
+ 1183 0
= 39870 1183
imp 39871 95
all 39872
imp 39873 95
* 39736 133
s 39875
= 175 39876
imp 39877 95
all 39878
imp 39879 95
* 0 39876
+ 39881 20
= 261 39882
imp 39883 95
all 39884
imp 39885 95
imp 39886 95
imp 39880 39887
imp 39888 95
* 39405 133
s 39890
= 10 39891
imp 39892 95
all 39893
imp 39894 95
* 0 39891
+ 39896 8
= 261 39897
imp 39898 95
all 39899
imp 39900 95
imp 39901 95
imp 39895 39902
imp 39903 95
imp 39904 114
imp 39889 39905
imp 39874 39906
imp 39869 39907
all 39908
= 119 39251
imp 39910 95
all 39911
imp 39912 95
+ 39251 0
= 39914 39251
imp 39915 95
all 39916
imp 39917 95
* 39491 261
s 39919
= 10 39920
imp 39921 95
all 39922
imp 39923 95
* 0 39920
+ 39925 8
= 598 39926
imp 39927 95
all 39928
imp 39929 95
imp 39930 95
imp 39924 39931
imp 39932 95
imp 39933 114
imp 1200 39934
imp 39918 39935
imp 39913 39936
all 39937
all 39938
= 134 39317
imp 39940 95
all 39941
imp 39942 95
imp 39943 4923
imp 1297 39944
all 39945
all 39946
all 39947
imp 4942 39334
imp 4935 39949
imp 39321 39950
all 39951
all 39952
all 39953
= 134 39381
imp 39955 95
all 39956
imp 39957 95
imp 39958 4961
imp 1297 39959
all 39960
all 39961
all 39962
all 39963
imp 39954 39964
= 134 39467
imp 39966 95
all 39967
imp 39968 95
imp 39969 1318
imp 1297 39970
all 39971
all 39972
all 39973
all 39974
imp 39404 39975
all 39976
spec 1327 1486 3284
spec 39977 20 39978
spec 39965 8 39979
mp 39700 39980 3284
spec 39948 1486 39981
spec 39939 1450 39982
spec 39909 0 39983
spec 39864 118 39984
s 1106
+ 39986 0
= 39987 1110
imp 39988 95
all 39989
imp 39990 95
* 1110 8
= 39824 39992
imp 39993 95
all 39994
imp 39995 95
imp 4412 39996
imp 4407 39997
imp 39991 39998
* 1106 20
s 40000
+ 40001 0
= 40002 39992
imp 40003 95
all 40004
imp 40005 95
imp 114 40006
imp 260 40007
imp 39991 40008
all 40009
= 39987 118
imp 40011 95
all 40012
imp 40013 95
= 40002 154
imp 40015 95
all 40016
imp 40017 95
imp 114 40018
imp 260 40019
imp 40014 40020
all 40021
all 40022
spec 1143 1106 3284
spec 40023 1110 40024
spec 40010 133 40025
spec 39999 133 40026
+ 39986 1088
= 40028 1110
spec 39989 1088 3284
= 40028 0
= 1446 25367
refl 1446
law 40033
subst 40032 1088 1088 6330 40034
= 40028 9755
= 39986 0
spec 1047 1106 3284
subst 40037 1148 1149 3284 40038
= 39986 199
refl 39986
law 40041
subst 40040 1106 1106 8385 40042
subst 40037 39986 1149 40039 40043
refl 40028
law 40045
subst 40036 39986 1149 40044 40046
subst 40031 1446 1446 40035 40047
subst 40031 1446 1110 3284 40048
subst 40031 1110 1110 37780 40049
mp 40029 40030 40050
intro 40051
mp 39991 40027 40052
mp 4397 40053 3284
mp 4393 40054 4577
mp 39823 39985 40055
spec 98 1486 3284
mp 39818 40056 40057
mp 39461 40058 3284
mp 39813 40059 3284
mp 450 39798 40060
mp 39568 39668 40061
mp 39557 39562 40062
intro 40063
mp 39560 39561 40064
intro 40065
mp 39529 3284 40066
intro 40067
gen 40068
mp 39463 39466 40069
intro 40070
dne 40071
intro 40072
mp 1502 3284 3284
intro 40074
intro 40075
mp 1504 3284 40076
intro 40077
dne 40078
mp 1502 40073 40079
intro 40080
mp 1485 3284 3284
intro 40082
intro 40083
mp 1504 3284 40084
intro 40085
dne 40086
mp 1485 40081 40087
intro 40088
mp 1505 3284 3284
intro 40090
intro 40091
mp 1507 3284 40092
intro 40093
dne 40094
mp 1505 40089 40095
intro 40096
mp 1507 3284 5287
intro 40098
dne 40099
mp 237 40097 40100
intro 40101
mp 1508 40102 3284
mp 39443 3284 40103
intro 40104
gen 40105
mp 1510 3284 40106
intro 40107
dne 40108
mp 39380 3284 40109
intro 40110
gen 40111
mp 1513 3284 40112
intro 40113
dne 40114
intro 40115
mp 1514 40116 3284
mp 39316 3284 40117
intro 40118
gen 40119
mp 39248 39250 40120
intro 40121
dne 40122
intro 40123
gen 40124
mp 1529 39246 40125
intro 40126
* 39445 118
s 40128
= 10 40129
imp 40130 95
all 40131
imp 40132 95
* 0 40129
+ 40134 8
= 133 40135
imp 40136 95
all 40137
imp 40138 95
imp 40139 95
imp 40133 40140
imp 40141 95
imp 40142 95
all 40143
spec 5337 39464 5350
= 39564 20
imp 40146 95
all 40147
imp 40148 95
* 1085 598
s 40150
s 40151
* 40152 133
s 40153
= 10 40154
imp 40155 95
all 40156
imp 40157 95
* 0 40154
+ 40159 8
= 261 40160
imp 40161 95
all 40162
imp 40163 95
imp 40164 95
imp 40158 40165
imp 40166 95
imp 40167 95
all 40168
spec 5391 1416 5404
= 39578 118
imp 40171 95
all 40172
imp 40173 95
* 1094 598
+ 40175 39707
+ 40176 0
= 40177 118
imp 40178 95
all 40179
imp 40180 95
= 39578 40176
imp 40182 95
all 40183
imp 40184 95
* 1094 605
+ 40186 39734
= 39680 40187
imp 40188 95
all 40189
imp 40190 95
+ 40187 0
= 40192 8
imp 40193 95
all 40194
imp 40195 95
imp 40196 39688
imp 40191 40197
= 39781 20
imp 40199 95
all 40200
imp 40201 95
imp 114 39785
imp 40202 40203
all 40204
* 1094 261
+ 40206 39444
spec 131 39563 3284
spec 40205 40207 40208
spec 40198 20 40209
= 39563 40207
= 39573 0
imp 40212 39688
spec 116 39563 3284
spec 40213 40207 40214
* 1163 261
* 1163 0
* 1094 0
* 1106 0
+ 40218 40219
= 40217 40220
+ 1094 8
* 40222 0
+ 40218 65
= 40223 40224
all 40225
spec 86 1094 3284
spec 40226 1106 40227
spec 40221 261 40228
= 39573 5465
= 0 1163
= 1163 0
= 1163 6312
refl 1163
law 40234
subst 40233 1106 1106 8385 40235
= 1163 10671
subst 40237 1094 1094 14267 40235
subst 40232 1163 1163 40236 40238
subst 40232 1163 1155 3284 40239
subst 40231 1163 1155 40240 40235
subst 8959 1155 1163 40241 8997
refl 39563
law 40243
subst 40230 1155 1163 40242 40244
subst 40212 40216 40207 40229 40245
mp 40211 40215 40246
mp 40185 40210 40247
+ 20 39707
+ 40249 0
= 40250 118
imp 40251 95
all 40252
imp 40253 95
= 40177 40249
imp 40255 95
all 40256
imp 40257 95
+ 118 39734
= 40192 40259
imp 40260 95
all 40261
imp 40262 95
+ 40259 0
= 40264 8
imp 40265 95
all 40266
imp 40267 95
imp 40268 40196
imp 40263 40269
* 1094 776
+ 40271 39762
+ 40272 0
= 40273 20
imp 40274 95
all 40275
imp 40276 95
= 40273 8
imp 40278 95
all 40279
imp 40280 95
imp 114 40281
imp 40277 40282
all 40283
+ 8 39444
spec 131 40207 3284
spec 40284 40285 40286
spec 40270 20 40287
+ 39707 0
= 40289 39707
imp 40290 95
all 40291
imp 40292 95
+ 40175 0
= 40294 20
imp 40295 95
all 40296
imp 40297 95
+ 40186 0
= 40299 118
imp 40300 95
all 40301
imp 40302 95
+ 39734 0
= 40304 8
imp 40305 95
all 40306
imp 40307 95
= 40192 141
imp 40309 95
all 40310
imp 40311 95
imp 40308 40312
imp 40303 40313
+ 40271 0
= 40315 133
imp 40316 95
all 40317
imp 40318 95
+ 40271 20
+ 40320 0
= 40321 5644
imp 40322 95
all 40323
imp 40324 95
imp 114 40325
imp 40319 40326
all 40327
* 1094 809
+ 40329 0
= 40330 118
imp 40331 95
all 40332
imp 40333 95
+ 40329 20
+ 40335 0
= 40336 141
imp 40337 95
all 40338
imp 40339 95
imp 114 40340
imp 40334 40341
all 40342
all 40343
spec 150 40206 3284
spec 40344 8 40345
spec 40328 39444 40346
spec 40314 39444 40347
= 40294 8
imp 40349 95
all 40350
imp 40351 95
= 40299 20
imp 40353 95
all 40354
imp 40355 95
= 40299 8
imp 40357 95
all 40358
imp 40359 95
imp 114 40360
imp 40356 40361
= 40315 20
imp 40363 95
all 40364
imp 40365 95
= 40315 8
imp 40367 95
all 40368
imp 40369 95
imp 114 40370
imp 40366 40371
all 40372
spec 131 40206 3284
spec 40373 0 40374
spec 40362 8 40375
imp 5729 39334
imp 5714 40377
imp 39321 40378
all 40379
all 40380
all 40381
imp 5765 39398
imp 5750 40383
imp 39385 40384
all 40385
all 40386
all 40387
* 1085 605
s 40389
s 40390
* 40391 261
s 40392
= 10 40393
imp 40394 95
all 40395
imp 40396 95
* 0 40393
+ 40398 8
= 598 40399
imp 40400 95
all 40401
imp 40402 95
imp 40403 95
imp 40397 40404
imp 40405 95
imp 40406 40360
imp 40388 40407
imp 4672 40408
imp 5806 39484
imp 5799 40410
imp 39471 40411
all 40412
all 40413
all 40414
* 1085 776
s 40416
s 40417
* 40418 20
s 40419
= 10 40420
imp 40421 95
all 40422
imp 40423 95
* 0 40420
+ 40425 8
= 605 40426
imp 40427 95
all 40428
imp 40429 95
imp 40430 95
imp 40424 40431
imp 40432 95
imp 40433 40370
imp 40415 40434
imp 4718 40435
all 40436
* 1110 5839
= 751 40438
imp 40439 95
all 40440
imp 40441 95
= 340 40438
imp 40443 95
all 40444
imp 40445 95
imp 40446 95
imp 579 40447
imp 40448 95
imp 40449 1014
imp 40449 95
imp 40451 1017
imp 40452 95
imp 40450 40453
imp 40454 95
imp 1215 40455
imp 1200 40456
imp 40442 40457
all 40458
all 40459
all 40460
* 1085 809
s 40462
s 40463
* 40464 20
s 40465
= 10 40466
imp 40467 95
all 40468
imp 40469 95
* 0 40466
+ 40471 8
= 118 40472
imp 40473 95
all 40474
imp 40475 95
imp 40476 95
imp 40470 40477
imp 40478 95
= 40330 8
imp 40480 95
all 40481
imp 40482 95
imp 40479 40483
imp 40461 40484
imp 5838 40485
all 40486
all 40487
spec 1444 261 3284
spec 40488 133 40489
spec 40437 118 40490
spec 40409 0 40491
mp 4407 40492 3284
mp 40382 40493 3284
mp 40167 40494 3284
mp 40352 40376 40495
* 39708 133
s 40497
= 175 40498
imp 40499 95
all 40500
imp 40501 95
* 0 40498
+ 40503 20
= 261 40504
imp 40505 95
all 40506
imp 40507 95
imp 40508 95
imp 40502 40509
imp 40510 95
= 40289 39341
imp 40512 95
all 40513
imp 40514 95
+ 40151 0
= 40516 39707
imp 40517 95
all 40518
imp 40519 95
+ 40390 0
= 40521 39734
imp 40522 95
all 40523
imp 40524 95
= 40304 1183
imp 40526 95
all 40527
imp 40528 95
= 175 40393
imp 40530 95
all 40531
imp 40532 95
+ 40398 20
= 598 40534
imp 40535 95
all 40536
imp 40537 95
imp 40538 95
imp 40533 40539
imp 40540 95
* 39735 261
s 40542
= 10 40543
imp 40544 95
all 40545
imp 40546 95
* 0 40543
+ 40548 8
= 598 40549
imp 40550 95
all 40551
imp 40552 95
imp 40553 95
imp 40547 40554
imp 40555 95
imp 40556 114
imp 40541 40557
imp 40529 40558
imp 40525 40559
+ 40417 0
= 40561 39762
imp 40562 95
all 40563
imp 40564 95
+ 39762 0
= 40566 39251
imp 40567 95
all 40568
imp 40569 95
* 40418 598
s 40571
= 175 40572
imp 40573 95
all 40574
imp 40575 95
* 0 40572
+ 40577 20
= 605 40578
imp 40579 95
all 40580
imp 40581 95
imp 40582 95
imp 40576 40583
imp 40584 95
* 39763 598
s 40586
= 10 40587
imp 40588 95
all 40589
imp 40590 95
* 0 40587
+ 40592 8
= 605 40593
imp 40594 95
all 40595
imp 40596 95
imp 40597 95
imp 40591 40598
imp 40599 95
imp 40600 114
imp 40585 40601
imp 40570 40602
imp 40565 40603
all 40604
* 1106 809
= 119 40606
imp 40607 95
all 40608
imp 40609 95
+ 40606 0
= 40611 39317
imp 40612 95
all 40613
imp 40614 95
s 40606
* 40616 605
s 40617
= 10 40618
imp 40619 95
all 40620
imp 40621 95
* 0 40618
+ 40623 8
= 776 40624
imp 40625 95
all 40626
imp 40627 95
imp 40628 95
imp 40622 40629
imp 40630 95
imp 40631 114
imp 5714 40632
imp 40615 40633
imp 40610 40634
all 40635
all 40636
* 1085 261
s 40638
imp 39958 6058
imp 1297 40640
all 40641
all 40642
all 40643
imp 6077 39398
imp 6070 40645
imp 39385 40646
all 40647
all 40648
all 40649
imp 39969 6092
imp 1297 40651
all 40652
all 40653
all 40654
all 40655
imp 40650 40656
= 134 40438
imp 40658 95
all 40659
imp 40660 95
imp 40661 1318
imp 1297 40662
all 40663
all 40664
all 40665
all 40666
imp 39490 40667
all 40668
spec 1327 39275 3284
spec 40669 133 40670
spec 40657 118 40671
mp 40382 40672 3284
spec 40644 39444 40673
spec 40637 40639 40674
spec 40605 0 40675
spec 40560 8 40676
s 1085
+ 40678 0
= 40679 1106
imp 40680 95
all 40681
imp 40682 95
* 1106 8
= 40521 40684
imp 40685 95
all 40686
imp 40687 95
imp 6134 40688
imp 4672 40689
imp 40683 40690
* 1085 20
s 40692
+ 40693 0
= 40694 40684
imp 40695 95
all 40696
imp 40697 95
imp 114 40698
imp 260 40699
imp 40683 40700
all 40701
= 40679 118
imp 40703 95
all 40704
imp 40705 95
= 40694 154
imp 40707 95
all 40708
imp 40709 95
imp 114 40710
imp 260 40711
imp 40706 40712
all 40713
all 40714
spec 1143 1085 3284
spec 40715 1106 40716
spec 40702 261 40717
spec 40691 261 40718
+ 40678 57
= 40720 1106
spec 40681 57 3284
= 40720 0
= 0 1106
subst 40724 1106 1106 8385 8382
= 1104 10055
refl 1104
law 40727
subst 40726 57 57 3695 40728
= 40720 1046
= 40678 0
spec 1047 1085 3284
subst 40731 1087 1088 3284 40732
= 40678 199
refl 40678
law 40735
subst 40734 1085 1085 4553 40736
subst 40731 40678 1088 40733 40737
refl 40720
law 40739
subst 40730 40678 1088 40738 40740
subst 40723 1104 1104 40729 40741
subst 40723 1104 1106 3284 40742
subst 40723 1106 1106 40725 40743
mp 40721 40722 40744
intro 40745
mp 40683 40719 40746
mp 4407 40747 3284
mp 6123 40748 6420
mp 40520 40677 40749
= 40289 39708
imp 40751 95
all 40752
imp 40753 95
= 40304 39735
imp 40755 95
all 40756
imp 40757 95
= 39865 8
imp 40759 95
all 40760
imp 40761 95
imp 40762 40308
imp 40758 40763
= 40566 20
imp 40765 95
all 40766
imp 40767 95
= 40566 8
imp 40769 95
all 40770
imp 40771 95
imp 114 40772
imp 40768 40773
all 40774
spec 131 39444 3284
spec 40775 39445 40776
spec 40764 39275 40777
spec 108 39444 3284
mp 40754 40778 40779
= 39865 39992
imp 40781 95
all 40782
imp 40783 95
imp 6134 40784
imp 4672 40785
imp 39991 40786
spec 40010 261 40025
spec 40787 261 40788
mp 39991 40789 40052
mp 4407 40790 3284
mp 6123 40791 6420
mp 39828 40780 40792
mp 40515 40750 40793
mp 40167 40794 3284
mp 40511 40795 3284
mp 210 40496 40796
mp 40298 40348 40797
spec 98 39444 3284
mp 40293 40798 40799
mp 40258 40288 40800
= 40285 20
= 40249 0
imp 40803 40268
spec 116 40285 3284
spec 40804 20 40805
= 222 39707
imp 40807 95
all 40808
imp 40809 95
* 39707 0
= 40811 39341
imp 40812 95
all 40813
imp 40814 95
imp 40815 95
imp 40810 40816
imp 40817 95
= 20 40285
imp 40818 40819
imp 40818 95
imp 40821 40
imp 40822 95
imp 40820 40823
* 39709 133
s 40825
= 751 40826
imp 40827 95
all 40828
imp 40829 95
* 0 40826
+ 40831 118
= 261 40832
imp 40833 95
all 40834
imp 40835 95
imp 40836 95
imp 40830 40837
imp 40838 95
= 751 40543
imp 40840 95
all 40841
imp 40842 95
+ 40548 118
= 598 40844
imp 40845 95
all 40846
imp 40847 95
imp 40848 95
imp 40843 40849
imp 40850 95
* 39736 261
s 40852
= 10 40853
imp 40854 95
all 40855
imp 40856 95
* 0 40853
+ 40858 8
= 598 40859
imp 40860 95
all 40861
imp 40862 95
imp 40863 95
imp 40857 40864
imp 40865 95
= 222 39734
imp 40867 95
all 40868
imp 40869 95
* 39734 0
= 40871 1183
imp 40872 95
all 40873
imp 40874 95
imp 40875 95
imp 40870 40876
imp 40877 95
= 0 40249
imp 40878 40879
imp 40878 95
imp 40881 6555
imp 40882 95
imp 40880 40883
imp 40884 95
imp 40866 40885
imp 40851 40886
imp 39869 40887
+ 39763 0
= 40889 39251
imp 40890 95
all 40891
imp 40892 95
= 175 40587
imp 40894 95
all 40895
imp 40896 95
+ 40592 20
= 605 40898
imp 40899 95
all 40900
imp 40901 95
imp 40902 95
imp 40897 40903
imp 40904 95
* 39764 598
s 40906
= 10 40907
imp 40908 95
all 40909
imp 40910 95
* 0 40907
+ 40912 8
= 605 40913
imp 40914 95
all 40915
imp 40916 95
imp 40917 95
imp 40911 40918
imp 40919 95
= 222 39762
imp 40921 95
all 40922
imp 40923 95
* 39762 0
= 40925 39251
imp 40926 95
all 40927
imp 40928 95
imp 40929 95
imp 40924 40930
imp 40931 95
+ 8 39734
= 0 40933
imp 40932 40934
imp 40932 95
imp 40936 1017
imp 40937 95
imp 40935 40938
imp 40939 95
imp 40920 40940
imp 40905 40941
imp 40893 40942
all 40943
spec 40381 39444 3284
spec 40944 8 40945
spec 40888 20 40946
mp 39828 40947 40792
mp 40511 40948 3284
mp 40839 40949 3284
mp 40820 3284 3284
intro 40951
intro 40952
mp 40824 40950 40953
intro 40954
dne 40955
= 222 1106
imp 40957 95
all 40958
imp 40959 95
= 222 40684
imp 40961 95
all 40962
imp 40963 95
imp 331 40964
imp 40960 40965
spec 338 1106 3284
spec 40966 261 40967
spec 40958 1088 3284
= 1173 0
= 1173 222
refl 1173
law 40972
subst 40971 1088 1088 6330 40973
= 1173 9755
subst 40975 57 57 6658 40973
subst 40970 1173 1173 40974 40976
subst 40970 1173 1106 3284 40977
subst 40970 1106 1106 40725 40978
mp 1174 40969 40979
intro 40980
mp 40960 40968 40981
mp 4407 40982 3284
mp 40810 3284 40983
* 39444 1071
= 40985 39275
spec 40813 1071 3284
* 39707 1071
= 40988 0
* 261 1071
* 1106 40990
* 598 1071
* 1106 40992
= 40993 0
* 1071 261
* 1106 40995
* 1071 598
* 1106 40997
= 40998 0
* 1448 261
* 1448 598
= 41001 5465
= 1448 0
= 1448 40219
refl 1448
law 41005
subst 41004 1071 1071 4538 41006
= 1448 4542
subst 41008 1106 1106 8385 41006
subst 41003 1448 1448 41007 41009
subst 41003 1448 1110 3284 41010
subst 41003 1110 1110 37780 41011
refl 41000
law 41013
subst 41002 1448 1110 41012 41014
= 0 41001
* 1448 0
* 1106 3701
= 41017 41018
* 40684 0
* 1106 65
= 41020 41021
all 41022
spec 92 1106 3284
spec 41023 1071 41024
spec 41019 261 41025
subst 41016 41000 40996 41026 41014
subst 40999 41000 39275 41015 41027
= 40993 40219
spec 6715 1071 6716
refl 40991
law 41031
subst 41029 40990 40995 41030 41032
subst 40994 40996 39275 41028 41033
* 1106 6714
= 40811 41035
spec 41023 261 41024
spec 41036 1071 41037
subst 40989 40991 39275 41034 41038
mp 40986 40987 41039
intro 41040
mp 40815 40984 41041
intro 41042
mp 40818 40956 41043
subst 6479 20 40285 41044 6733
mp 40802 40806 41045
mp 40254 40801 41046
mp 40181 40248 41047
mp 40174 3284 41048
intro 41049
gen 41050
mp 40169 40170 41051
intro 41052
dne 41053
mp 40149 3284 41054
intro 41055
gen 41056
mp 40144 40145 41057
intro 41058
dne 41059
intro 41060
intro 41061
intro 41062
gen 41063
gen 41064
gen 41065
gen 41066
mp 1479 40127 41067
intro 41068
* 1106 57
* 1049 41070
* 1106 1
+ 41071 41072
= 41073 0
subst 11471 1109 1110 37508 11473
subst 11464 11465 11465 11470 41075
subst 11464 11465 1110 11466 41076
+ 1109 41072
= 41078 7503
spec 52 1106 3284
refl 41078
law 41081
subst 41079 41072 1 41080 41082
+ 0 41072
= 41073 41084
= 41071 1063
spec 59 1106 3284
refl 41071
law 41088
subst 41086 41070 1106 41087 41089
refl 41073
law 41091
subst 41085 41071 1109 41090 41092
subst 41074 41078 1110 41083 41093
subst 41074 1110 1110 41077 41094
* 1106 6799
+ 41071 40219
= 41096 41097
* 1106 1075
* 1049 40684
+ 41100 40219
= 41099 41101
all 41102
spec 1081 1106 3284
spec 41103 57 41104
spec 41098 1 41105
subst 41003 41073 1110 41095 41106
subst 41004 1071 1071 4535 41006
subst 41003 1448 1110 41107 41108
mp 1449 41069 41109
intro 41110
= 1446 0
+ 31101 1069
= 41113 0
= 41113 6902
refl 41113
law 41116
subst 41115 31101 1093 31108 41117
subst 41114 31720 31706 31724 41118
subst 41114 31706 1110 31719 41119
spec 31116 57 31122
subst 41112 41113 1110 41120 41121
subst 40032 1088 1088 6327 40034
= 1446 9755
subst 41124 1149 1149 3812 40034
subst 41112 1446 1446 41123 41125
subst 41112 1446 1110 41122 41126
mp 1447 41111 41127
intro 41128
* 40639 118
s 41130
= 10 41131
imp 41132 95
all 41133
imp 41134 95
* 0 41131
+ 41136 8
= 133 41137
imp 41138 95
all 41139
imp 41140 95
imp 41141 95
imp 41135 41142
imp 41143 95
imp 41144 95
all 41145
* 1085 118
spec 5337 41147 5350
+ 40206 0
= 41149 20
imp 41150 95
all 41151
imp 41152 95
s 6680
s 41154
* 41155 133
s 41156
= 10 41157
imp 41158 95
all 41159
imp 41160 95
* 0 41157
+ 41162 8
= 261 41163
imp 41164 95
all 41165
imp 41166 95
imp 41167 95
imp 41161 41168
imp 41169 95
imp 41170 95
all 41171
spec 5391 1375 5404
= 40294 118
imp 41174 95
all 41175
imp 41176 95
+ 39707 40150
+ 41178 0
= 41179 118
imp 41180 95
all 41181
imp 41182 95
= 40294 41178
imp 41184 95
all 41185
imp 41186 95
+ 39734 40389
= 40299 41188
imp 41189 95
all 41190
imp 41191 95
+ 41188 0
= 41193 8
imp 41194 95
all 41195
imp 41196 95
imp 41197 40360
imp 41192 41198
+ 39444 40638
spec 40373 41200 40374
spec 41199 20 41201
= 40206 41200
= 40175 0
imp 41204 40360
spec 116 40206 3284
spec 41205 41200 41206
* 1167 261
* 1167 0
* 1085 0
+ 40219 41210
= 41209 41211
+ 1106 8
* 41213 0
+ 40219 65
= 41214 41215
all 41216
spec 86 1106 3284
spec 41217 1085 41218
spec 41212 261 41219
= 40175 5465
= 0 1167
= 1167 0
= 1167 3768
refl 1167
law 41225
subst 41224 1085 1085 4553 41226
= 1167 4557
subst 41228 1106 1106 8385 41226
subst 41223 1167 1167 41227 41229
subst 41223 1167 1094 3284 41230
subst 41222 1167 1094 41231 41226
subst 14255 1094 1167 41232 14267
refl 40206
law 41234
subst 41221 1094 1167 41233 41235
subst 41204 41208 41200 41220 41236
mp 41203 41207 41237
mp 41187 41202 41238
+ 20 40150
+ 41240 0
= 41241 118
imp 41242 95
all 41243
imp 41244 95
= 41179 41240
imp 41246 95
all 41247
imp 41248 95
+ 118 40389
= 41193 41250
imp 41251 95
all 41252
imp 41253 95
+ 41250 0
= 41255 8
imp 41256 95
all 41257
imp 41258 95
imp 41259 41197
imp 41254 41260
+ 39762 40416
+ 41262 0
= 41263 20
imp 41264 95
all 41265
imp 41266 95
= 41263 8
imp 41268 95
all 41269
imp 41270 95
imp 114 41271
imp 41267 41272
all 41273
+ 8 40638
spec 131 41200 3284
spec 41274 41275 41276
spec 41261 20 41277
+ 40150 0
= 41279 40150
imp 41280 95
all 41281
imp 41282 95
= 40289 20
imp 41284 95
all 41285
imp 41286 95
= 40304 118
imp 41288 95
all 41289
imp 41290 95
+ 40389 0
= 41292 8
imp 41293 95
all 41294
imp 41295 95
= 41193 141
imp 41297 95
all 41298
imp 41299 95
imp 41296 41300
imp 41291 41301
= 40566 133
imp 41303 95
all 41304
imp 41305 95
+ 39762 20
+ 41307 0
= 41308 5644
imp 41309 95
all 41310
imp 41311 95
imp 114 41312
imp 41306 41313
all 41314
= 40611 118
imp 41316 95
all 41317
imp 41318 95
+ 40606 20
+ 41320 0
= 41321 141
imp 41322 95
all 41323
imp 41324 95
imp 114 41325
imp 41319 41326
all 41327
all 41328
spec 150 39444 3284
spec 41329 8 41330
spec 41315 40638 41331
spec 41302 40638 41332
= 40289 8
imp 41334 95
all 41335
imp 41336 95
= 40304 20
imp 41338 95
all 41339
imp 41340 95
imp 114 40308
imp 41341 41342
spec 40775 0 40776
spec 41343 8 41344
* 1102 605
s 41346
s 41347
* 41348 261
s 41349
= 10 41350
imp 41351 95
all 41352
imp 41353 95
* 0 41350
+ 41355 8
= 598 41356
imp 41357 95
all 41358
imp 41359 95
imp 41360 95
imp 41354 41361
imp 41362 95
imp 41363 40308
imp 40388 41364
imp 4672 41365
* 1102 776
s 41367
s 41368
* 41369 20
s 41370
= 10 41371
imp 41372 95
all 41373
imp 41374 95
* 0 41371
+ 41376 8
= 605 41377
imp 41378 95
all 41379
imp 41380 95
imp 41381 95
imp 41375 41382
imp 41383 95
imp 41384 40772
imp 40415 41385
imp 4718 41386
all 41387
* 1102 809
s 41389
s 41390
* 41391 20
s 41392
= 10 41393
imp 41394 95
all 41395
imp 41396 95
* 0 41393
+ 41398 8
= 118 41399
imp 41400 95
all 41401
imp 41402 95
imp 41403 95
imp 41397 41404
imp 41405 95
= 40611 8
imp 41407 95
all 41408
imp 41409 95
imp 41406 41410
imp 40461 41411
imp 5838 41412
all 41413
all 41414
spec 1403 261 3284
spec 41415 133 41416
spec 41388 118 41417
spec 41366 0 41418
mp 4407 41419 3284
mp 40382 41420 3284
mp 41170 41421 3284
mp 41337 41345 41422
* 40151 133
s 41424
= 175 41425
imp 41426 95
all 41427
imp 41428 95
* 0 41425
+ 41430 20
= 261 41431
imp 41432 95
all 41433
imp 41434 95
imp 41435 95
imp 41429 41436
imp 41437 95
= 41279 39341
imp 41439 95
all 41440
imp 41441 95
+ 41154 0
= 41443 40150
imp 41444 95
all 41445
imp 41446 95
+ 41347 0
= 41448 40389
imp 41449 95
all 41450
imp 41451 95
= 41292 1183
imp 41453 95
all 41454
imp 41455 95
= 175 41350
imp 41457 95
all 41458
imp 41459 95
+ 41355 20
= 598 41461
imp 41462 95
all 41463
imp 41464 95
imp 41465 95
imp 41460 41466
imp 41467 95
* 40390 261
s 41469
= 10 41470
imp 41471 95
all 41472
imp 41473 95
* 0 41470
+ 41475 8
= 598 41476
imp 41477 95
all 41478
imp 41479 95
imp 41480 95
imp 41474 41481
imp 41482 95
imp 41483 114
imp 41468 41484
imp 41456 41485
imp 41452 41486
+ 41368 0
= 41488 40416
imp 41489 95
all 41490
imp 41491 95
+ 40416 0
= 41493 39251
imp 41494 95
all 41495
imp 41496 95
* 41369 598
s 41498
= 175 41499
imp 41500 95
all 41501
imp 41502 95
* 0 41499
+ 41504 20
= 605 41505
imp 41506 95
all 41507
imp 41508 95
imp 41509 95
imp 41503 41510
imp 41511 95
* 40417 598
s 41513
= 10 41514
imp 41515 95
all 41516
imp 41517 95
* 0 41514
+ 41519 8
= 605 41520
imp 41521 95
all 41522
imp 41523 95
imp 41524 95
imp 41518 41525
imp 41526 95
imp 41527 114
imp 41512 41528
imp 41497 41529
imp 41492 41530
all 41531
= 119 40462
imp 41533 95
all 41534
imp 41535 95
+ 40462 0
= 41537 39317
imp 41538 95
all 41539
imp 41540 95
* 40463 605
s 41542
= 10 41543
imp 41544 95
all 41545
imp 41546 95
* 0 41543
+ 41548 8
= 776 41549
imp 41550 95
all 41551
imp 41552 95
imp 41553 95
imp 41547 41554
imp 41555 95
imp 41556 114
imp 5714 41557
imp 41541 41558
imp 41536 41559
all 41560
all 41561
s 6678
spec 40644 40638 40673
spec 41562 41563 41564
spec 41532 0 41565
spec 41487 8 41566
s 1102
+ 41568 0
= 41569 1085
imp 41570 95
all 41571
imp 41572 95
* 1085 8
= 41448 41574
imp 41575 95
all 41576
imp 41577 95
imp 6134 41578
imp 4672 41579
imp 41573 41580
* 1102 20
s 41582
+ 41583 0
= 41584 41574
imp 41585 95
all 41586
imp 41587 95
imp 114 41588
imp 260 41589
imp 41573 41590
all 41591
= 41569 118
imp 41593 95
all 41594
imp 41595 95
= 41584 154
imp 41597 95
all 41598
imp 41599 95
imp 114 41600
imp 260 41601
imp 41596 41602
all 41603
all 41604
spec 1143 1102 3284
spec 41605 1085 41606
spec 41592 261 41607
spec 41581 261 41608
+ 41568 1
= 41610 1085
spec 41571 1 3284
= 41610 0
= 0 1085
subst 41614 1085 1085 4553 4550
= 41610 2
= 41568 0
spec 1047 1102 3284
subst 41617 1120 1085 3284 41618
= 41568 199
refl 41568
law 41621
subst 41620 1102 1102 3800 41622
subst 41617 41568 1085 41619 41623
refl 41610
law 41625
subst 41616 41568 1085 41624 41626
subst 41613 4516 4516 4522 41627
subst 41613 4516 1085 4517 41628
subst 41613 1085 1085 41615 41629
mp 41611 41612 41630
intro 41631
mp 41573 41609 41632
mp 4407 41633 3284
mp 6123 41634 6420
mp 41447 41567 41635
= 40516 39341
imp 41637 95
all 41638
imp 41639 95
= 41279 40151
imp 41641 95
all 41642
imp 41643 95
= 41292 40390
imp 41645 95
all 41646
imp 41647 95
= 40521 8
imp 41649 95
all 41650
imp 41651 95
imp 41652 41296
imp 41648 41653
= 41493 20
imp 41655 95
all 41656
imp 41657 95
= 41493 8
imp 41659 95
all 41660
imp 41661 95
imp 114 41662
imp 41658 41663
all 41664
spec 131 40638 3284
spec 41665 40639 41666
spec 41654 39275 41667
spec 108 40638 3284
mp 41644 41668 41669
= 40679 1110
imp 41671 95
all 41672
imp 41673 95
= 40521 39992
imp 41675 95
all 41676
imp 41677 95
imp 6134 41678
imp 4672 41679
imp 41674 41680
= 40694 39992
imp 41682 95
all 41683
imp 41684 95
imp 114 41685
imp 260 41686
imp 41674 41687
all 41688
spec 40715 1110 40716
spec 41689 261 41690
spec 41681 261 41691
+ 40678 1149
= 41693 1110
spec 41672 1149 3284
= 41693 0
= 1407 10055
refl 1407
law 41698
subst 41697 1149 1149 3815 41699
= 41693 8110
refl 41693
law 41702
subst 41701 40678 1088 40738 41703
subst 41696 1407 1407 41700 41704
subst 41696 1407 1110 3284 41705
subst 41696 1110 1110 37780 41706
mp 41694 41695 41707
intro 41708
mp 41674 41692 41709
mp 4407 41710 3284
mp 6123 41711 6420
mp 41640 41670 41712
mp 41442 41636 41713
mp 41170 41714 3284
mp 41438 41715 3284
mp 210 41423 41716
mp 41287 41333 41717
spec 98 40638 3284
mp 41283 41718 41719
mp 41249 41278 41720
= 41275 20
= 41240 0
imp 41723 41259
spec 116 41275 3284
spec 41724 20 41725
= 222 40150
imp 41727 95
all 41728
imp 41729 95
* 40150 0
= 41731 39341
imp 41732 95
all 41733
imp 41734 95
imp 41735 95
imp 41730 41736
imp 41737 95
= 20 41275
imp 41738 41739
imp 41738 95
imp 41741 40
imp 41742 95
imp 41740 41743
= 751 40154
imp 41745 95
all 41746
imp 41747 95
+ 40159 118
= 261 41749
imp 41750 95
all 41751
imp 41752 95
imp 41753 95
imp 41748 41754
imp 41755 95
= 40521 1183
imp 41757 95
all 41758
imp 41759 95
= 751 41470
imp 41761 95
all 41762
imp 41763 95
+ 41475 118
= 598 41765
imp 41766 95
all 41767
imp 41768 95
imp 41769 95
imp 41764 41770
imp 41771 95
= 222 40389
imp 41773 95
all 41774
imp 41775 95
* 40389 0
= 41777 1183
imp 41778 95
all 41779
imp 41780 95
imp 41781 95
imp 41776 41782
imp 41783 95
= 0 41240
imp 41784 41785
imp 41784 95
imp 41787 6555
imp 41788 95
imp 41786 41789
imp 41790 95
imp 40406 41791
imp 41772 41792
imp 41760 41793
= 40561 39251
imp 41795 95
all 41796
imp 41797 95
= 175 41514
imp 41799 95
all 41800
imp 41801 95
+ 41519 20
= 605 41803
imp 41804 95
all 41805
imp 41806 95
imp 41807 95
imp 41802 41808
imp 41809 95
= 10 40572
imp 41811 95
all 41812
imp 41813 95
+ 40577 8
= 605 41815
imp 41816 95
all 41817
imp 41818 95
imp 41819 95
imp 41814 41820
imp 41821 95
= 222 40416
imp 41823 95
all 41824
imp 41825 95
* 40416 0
= 41827 39251
imp 41828 95
all 41829
imp 41830 95
imp 41831 95
imp 41826 41832
imp 41833 95
+ 8 40389
= 0 41835
imp 41834 41836
imp 41834 95
imp 41838 1017
imp 41839 95
imp 41837 41840
imp 41841 95
imp 41822 41842
imp 41810 41843
imp 41798 41844
all 41845
spec 40381 40638 3284
spec 41846 8 41847
spec 41794 20 41848
mp 41640 41849 41712
mp 41438 41850 3284
mp 41756 41851 3284
mp 41740 3284 3284
intro 41853
intro 41854
mp 41744 41852 41855
intro 41856
dne 41857
= 222 1085
imp 41859 95
all 41860
imp 41861 95
= 222 41574
imp 41863 95
all 41864
imp 41865 95
imp 331 41866
imp 41862 41867
spec 338 1085 3284
spec 41868 261 41869
spec 41860 1102 3284
= 1409 0
= 1409 222
refl 1409
law 41874
subst 41873 1102 1102 3800 41875
= 1409 15053
subst 41877 57 57 6658 41875
subst 41872 1409 1409 41876 41878
subst 41872 1409 1085 3284 41879
subst 41872 1085 1085 41615 41880
mp 1410 41871 41881
intro 41882
mp 41862 41870 41883
mp 4407 41884 3284
mp 41730 3284 41885
* 40638 1102
= 41887 39275
spec 41733 1102 3284
* 40150 1102
= 41890 0
* 1085 6673
* 1085 6675
= 41893 0
* 1085 6678
* 1085 6680
= 41896 0
* 1413 261
* 1413 598
= 41899 5465
= 1413 0
= 1413 41210
refl 1413
law 41903
subst 41902 1102 1102 3800 41904
= 1413 3804
subst 41906 1085 1085 4553 41904
subst 41901 1413 1413 41905 41907
subst 41901 1413 1110 3284 41908
subst 41901 1110 1110 37780 41909
refl 41898
law 41911
subst 41900 1413 1110 41910 41912
= 0 41899
* 1413 0
* 1085 6701
= 41915 41916
* 41574 0
* 1085 65
= 41918 41919
all 41920
spec 92 1085 3284
spec 41921 1102 41922
spec 41917 261 41923
subst 41914 41898 41895 41924 41912
subst 41897 41898 39275 41913 41925
= 41893 41210
refl 41892
law 41928
subst 41927 6673 6678 6717 41929
subst 41894 41895 39275 41926 41930
* 1085 6714
= 41731 41932
spec 41921 261 41922
spec 41933 1102 41934
subst 41891 41892 39275 41931 41935
mp 41888 41889 41936
intro 41937
mp 41735 41886 41938
intro 41939
mp 41738 41858 41940
subst 6479 20 41275 41941 6733
mp 41722 41726 41942
mp 41245 41721 41943
mp 41183 41239 41944
mp 41177 3284 41945
intro 41946
gen 41947
mp 41172 41173 41948
intro 41949
dne 41950
mp 41153 3284 41951
intro 41952
gen 41953
mp 41146 41148 41954
intro 41955
dne 41956
intro 41957
intro 41958
intro 41959
gen 41960
gen 41961
gen 41962
gen 41963
mp 1445 41129 41964
intro 41965
* 1085 57
* 1049 41967
+ 41968 41967
= 41969 0
+ 1090 1085
= 41971 0
= 1411 5095
refl 1411
law 41974
subst 41973 1085 1085 4550 41975
= 41971 4557
spec 3 1090 3284
subst 30611 1091 1090 41978 8979
refl 41971
law 41980
subst 41977 1090 1091 41979 41981
subst 41972 1411 1411 41976 41982
subst 41972 1411 1110 3284 41983
+ 1090 41967
= 41985 7518
spec 59 1085 3284
refl 41985
law 41988
subst 41986 41967 1085 41987 41989
+ 0 41967
= 41969 41991
= 41968 1063
refl 41968
law 41994
subst 41993 41967 1085 41987 41995
refl 41969
law 41997
subst 41992 41968 1090 41996 41998
subst 41970 41985 41971 41990 41999
subst 41970 41971 1110 41984 42000
* 1085 6799
+ 41968 41210
= 42002 42003
* 1085 1075
* 1049 41574
+ 42006 41210
= 42005 42007
all 42008
spec 1081 1085 3284
spec 42009 57 42010
spec 42004 57 42011
subst 41901 41969 1110 42001 42012
subst 41902 1102 1102 3797 41904
subst 41901 1413 1110 42013 42014
mp 1414 41966 42015
intro 42016
= 1411 0
+ 16069 7178
= 42019 0
= 42019 7188
refl 42019
law 42022
subst 42021 16069 1109 16076 42023
subst 42020 27329 1110 27333 42024
subst 42020 1110 1110 27328 42025
spec 16084 1 16090
subst 42018 42019 1110 42026 42027
= 1411 4557
subst 42029 1091 1091 8979 41975
subst 42018 1411 1411 41976 42030
subst 42018 1411 1110 42028 42031
mp 1412 42017 42032
intro 42033
+ 7061 1102
= 42035 0
* 1049 6652
+ 42037 1069
= 42038 0
+ 1070 1049
= 42040 0
* 1049 1069
+ 42042 1
= 42043 0
subst 41614 1085 1085 4550 4550
= 1085 9498
subst 42046 1 1 3709 4550
= 42043 2
= 42042 1063
refl 42042
law 42050
subst 42049 1069 1071 3284 42051
refl 42043
law 42053
subst 42048 42042 1084 42052 42054
subst 42044 1085 1085 42047 42055
subst 42044 1085 1085 42045 42056
spec 1067 57 3284
subst 42041 42043 1085 42057 42058
+ 1070 1069
= 42060 6799
refl 42060
law 42062
subst 42061 1069 1049 6898 42063
= 42038 6902
= 42037 1063
refl 42037
law 42067
subst 42066 6652 57 6653 42068
refl 42038
law 42070
subst 42065 42037 1070 42069 42071
subst 42039 42060 42040 42064 42072
subst 42039 42040 1085 42059 42073
+ 7061 6799
+ 42037 222
= 42075 42076
+ 7088 6799
+ 42037 11
= 42078 42079
all 42080
spec 7099 57 7100
spec 42081 57 42082
spec 42077 57 42083
subst 42036 42038 1085 42074 42084
= 42035 7105
refl 42035
law 42087
subst 42086 1102 1102 3797 42088
subst 41877 57 7061 7126 41875
subst 41872 42035 42035 42089 42090
subst 41872 42035 1085 42085 42091
mp 1410 42034 42092
intro 42093
= 1407 0
* 1049 1405
+ 42096 1069
= 42097 0
= 42097 6902
= 42096 1063
refl 42096
law 42101
subst 42100 1405 1088 3284 42102
refl 42097
law 42104
subst 42099 42096 1093 42103 42105
subst 42098 31720 31706 31724 42106
subst 42098 31706 1110 31719 42107
+ 1088 8084
+ 42096 222
= 42109 42110
+ 7522 8084
+ 42096 11
= 42112 42113
all 42114
spec 7533 1102 7534
spec 42115 57 42116
spec 42111 57 42117
subst 42095 42097 1110 42108 42118
subst 41697 1149 1149 3812 41699
= 1407 8110
subst 42121 1088 1088 6327 41699
subst 42095 1407 1407 42120 42122
subst 42095 1407 1110 42119 42123
mp 1408 42094 42124
intro 42125
= 1405 0
+ 42042 6652
= 42128 0
= 0 1088
subst 42130 1088 1088 6327 6327
+ 1084 6652
= 42132 9498
refl 42132
law 42134
subst 42133 6652 57 6653 42135
= 42128 6827
refl 42128
law 42138
subst 42137 42042 1084 42052 42139
subst 42129 42132 1088 42136 42140
subst 42129 1088 1088 42131 42141
+ 1071 6799
+ 42042 5
= 42143 42144
+ 10083 6799
+ 42042 11
= 42146 42147
all 42148
spec 10094 57 10095
spec 42149 1 42150
spec 42145 57 42151
subst 42127 42128 1088 42142 42152
= 1405 3777
refl 1405
law 42155
subst 42154 1102 1102 3797 42156
= 1405 15053
subst 42158 1071 1071 4535 42156
subst 42127 1405 1405 42157 42159
subst 42127 1405 1088 42153 42160
mp 1406 42126 42161
intro 42162
* 41563 118
s 42164
= 10 42165
imp 42166 95
all 42167
imp 42168 95
* 0 42165
+ 42170 8
= 133 42171
imp 42172 95
all 42173
imp 42174 95
imp 42175 95
imp 42169 42176
imp 42177 95
imp 42178 95
all 42179
* 1102 118
spec 5337 42181 5350
+ 39444 0
= 42183 20
imp 42184 95
all 42185
imp 42186 95
s 40997
s 42188
* 42189 133
s 42190
= 10 42191
imp 42192 95
all 42193
imp 42194 95
* 0 42191
+ 42196 8
= 261 42197
imp 42198 95
all 42199
imp 42200 95
imp 42201 95
imp 42195 42202
imp 42203 95
imp 42204 95
all 42205
spec 5391 1337 5404
= 40289 118
imp 42208 95
all 42209
imp 42210 95
+ 6680 6680
+ 42212 0
= 42213 118
imp 42214 95
all 42215
imp 42216 95
= 40289 42212
imp 42218 95
all 42219
imp 42220 95
+ 41346 41346
= 40304 42222
imp 42223 95
all 42224
imp 42225 95
+ 42222 0
= 42227 8
imp 42228 95
all 42229
imp 42230 95
imp 42231 40308
imp 42226 42232
+ 6678 6678
spec 40775 42234 40776
spec 42233 20 42235
= 39444 42234
= 39707 0
imp 42238 40308
spec 116 39444 3284
spec 42239 42234 42240
* 1169 261
* 1169 0
+ 6701 6701
= 42243 42244
+ 1102 8
* 42246 0
+ 6701 65
= 42247 42248
all 42249
spec 86 1102 3284
spec 42250 1102 42251
spec 42245 261 42252
= 39707 5465
= 0 1169
= 1169 0
= 1169 15421
refl 1169
law 42258
subst 42257 1102 1102 3800 42259
= 1169 15053
subst 42261 1102 1102 3800 42259
subst 42256 1169 1169 42260 42262
subst 42256 1169 1106 3284 42263
subst 42255 1169 1106 42264 42259
subst 8373 1106 1169 42265 8385
refl 39444
law 42267
subst 42254 1106 1169 42266 42268
subst 42238 42242 42234 42253 42269
mp 42237 42241 42270
mp 42221 42236 42271
+ 20 6680
+ 42273 0
= 42274 118
imp 42275 95
all 42276
imp 42277 95
= 42213 42273
imp 42279 95
all 42280
imp 42281 95
+ 118 41346
= 42227 42283
imp 42284 95
all 42285
imp 42286 95
+ 42283 0
= 42288 8
imp 42289 95
all 42290
imp 42291 95
imp 42292 42231
imp 42287 42293
+ 41367 41367
+ 42295 0
= 42296 20
imp 42297 95
all 42298
imp 42299 95
= 42296 8
imp 42301 95
all 42302
imp 42303 95
imp 114 42304
imp 42300 42305
all 42306
+ 8 6678
spec 131 42234 3284
spec 42307 42308 42309
spec 42294 20 42310
+ 6680 0
= 42312 6680
imp 42313 95
all 42314
imp 42315 95
= 42312 20
imp 42317 95
all 42318
imp 42319 95
+ 41346 0
= 42321 118
imp 42322 95
all 42323
imp 42324 95
= 42321 8
imp 42326 95
all 42327
imp 42328 95
= 42227 141
imp 42330 95
all 42331
imp 42332 95
imp 42329 42333
imp 42325 42334
+ 41367 0
= 42336 133
imp 42337 95
all 42338
imp 42339 95
+ 41367 20
+ 42341 0
= 42342 5644
imp 42343 95
all 42344
imp 42345 95
imp 114 42346
imp 42340 42347
all 42348
+ 41389 0
= 42350 118
imp 42351 95
all 42352
imp 42353 95
+ 41389 20
+ 42355 0
= 42356 141
imp 42357 95
all 42358
imp 42359 95
imp 114 42360
imp 42354 42361
all 42362
all 42363
spec 150 6678 3284
spec 42364 8 42365
spec 42349 6678 42366
spec 42335 6678 42367
= 42312 8
imp 42369 95
all 42370
imp 42371 95
= 42321 20
imp 42373 95
all 42374
imp 42375 95
imp 114 42329
imp 42376 42377
= 42336 20
imp 42379 95
all 42380
imp 42381 95
= 42336 8
imp 42383 95
all 42384
imp 42385 95
imp 114 42386
imp 42382 42387
all 42388
spec 131 6678 3284
spec 42389 0 42390
spec 42378 8 42391
* 1071 605
s 42393
s 42394
* 42395 261
s 42396
= 10 42397
imp 42398 95
all 42399
imp 42400 95
* 0 42397
+ 42402 8
= 598 42403
imp 42404 95
all 42405
imp 42406 95
imp 42407 95
imp 42401 42408
imp 42409 95
imp 42410 42329
imp 40388 42411
imp 4672 42412
* 1071 776
s 42414
s 42415
* 42416 20
s 42417
= 10 42418
imp 42419 95
all 42420
imp 42421 95
* 0 42418
+ 42423 8
= 605 42424
imp 42425 95
all 42426
imp 42427 95
imp 42428 95
imp 42422 42429
imp 42430 95
imp 42431 42386
imp 40415 42432
imp 4718 42433
all 42434
* 1071 809
s 42436
s 42437
* 42438 20
s 42439
= 10 42440
imp 42441 95
all 42442
imp 42443 95
* 0 42440
+ 42445 8
= 118 42446
imp 42447 95
all 42448
imp 42449 95
imp 42450 95
imp 42444 42451
imp 42452 95
= 42350 8
imp 42454 95
all 42455
imp 42456 95
imp 42453 42457
imp 40461 42458
imp 5838 42459
all 42460
all 42461
spec 1365 261 3284
spec 42462 133 42463
spec 42435 118 42464
spec 42413 0 42465
mp 4407 42466 3284
mp 40382 42467 3284
mp 42204 42468 3284
mp 42372 42392 42469
* 41154 133
s 42471
= 175 42472
imp 42473 95
all 42474
imp 42475 95
* 0 42472
+ 42477 20
= 261 42478
imp 42479 95
all 42480
imp 42481 95
imp 42482 95
imp 42476 42483
imp 42484 95
= 42312 39341
imp 42486 95
all 42487
imp 42488 95
+ 42188 0
= 42490 6680
imp 42491 95
all 42492
imp 42493 95
+ 42394 0
= 42495 41346
imp 42496 95
all 42497
imp 42498 95
= 42321 1183
imp 42500 95
all 42501
imp 42502 95
= 175 42397
imp 42504 95
all 42505
imp 42506 95
+ 42402 20
= 598 42508
imp 42509 95
all 42510
imp 42511 95
imp 42512 95
imp 42507 42513
imp 42514 95
* 41347 261
s 42516
= 10 42517
imp 42518 95
all 42519
imp 42520 95
* 0 42517
+ 42522 8
= 598 42523
imp 42524 95
all 42525
imp 42526 95
imp 42527 95
imp 42521 42528
imp 42529 95
imp 42530 114
imp 42515 42531
imp 42503 42532
imp 42499 42533
+ 42415 0
= 42535 41367
imp 42536 95
all 42537
imp 42538 95
= 42336 39251
imp 42540 95
all 42541
imp 42542 95
* 42416 598
s 42544
= 175 42545
imp 42546 95
all 42547
imp 42548 95
* 0 42545
+ 42550 20
= 605 42551
imp 42552 95
all 42553
imp 42554 95
imp 42555 95
imp 42549 42556
imp 42557 95
* 41368 598
s 42559
= 10 42560
imp 42561 95
all 42562
imp 42563 95
* 0 42560
+ 42565 8
= 605 42566
imp 42567 95
all 42568
imp 42569 95
imp 42570 95
imp 42564 42571
imp 42572 95
imp 42573 114
imp 42558 42574
imp 42543 42575
imp 42539 42576
all 42577
= 119 41389
imp 42579 95
all 42580
imp 42581 95
= 42350 39317
imp 42583 95
all 42584
imp 42585 95
* 41390 605
s 42587
= 10 42588
imp 42589 95
all 42590
imp 42591 95
* 0 42588
+ 42593 8
= 776 42594
imp 42595 95
all 42596
imp 42597 95
imp 42598 95
imp 42592 42599
imp 42600 95
imp 42601 114
imp 5714 42602
imp 42586 42603
imp 42582 42604
all 42605
all 42606
s 40995
spec 40644 6678 40673
spec 42607 42608 42609
spec 42578 0 42610
spec 42534 8 42611
s 1071
+ 42613 0
= 42614 1102
imp 42615 95
all 42616
imp 42617 95
* 1102 8
= 42495 42619
imp 42620 95
all 42621
imp 42622 95
imp 6134 42623
imp 4672 42624
imp 42618 42625
* 1071 20
s 42627
+ 42628 0
= 42629 42619
imp 42630 95
all 42631
imp 42632 95
imp 114 42633
imp 260 42634
imp 42618 42635
all 42636
= 42614 118
imp 42638 95
all 42639
imp 42640 95
= 42629 154
imp 42642 95
all 42643
imp 42644 95
imp 114 42645
imp 260 42646
imp 42641 42647
all 42648
all 42649
spec 1143 1071 3284
spec 42650 1102 42651
spec 42637 261 42652
spec 42626 261 42653
+ 42613 1
= 42655 1102
spec 42616 1 3284
= 42655 0
= 0 1102
subst 42659 1102 1102 3800 3797
+ 1102 1
spec 3 1102 3284
= 42661 15421
refl 42661
law 42664
subst 42663 1 1 3709 42665
= 42655 2
= 42613 0
spec 1047 1071 3284
subst 42668 1101 1102 3284 42669
= 42613 199
refl 42613
law 42672
subst 42671 1071 1071 4538 42673
subst 42668 42613 1102 42670 42674
refl 42655
law 42676
subst 42667 42613 1102 42675 42677
subst 42658 42661 42661 42666 42678
subst 42658 42661 1102 42662 42679
subst 42658 1102 1102 42660 42680
mp 42656 42657 42681
intro 42682
mp 42618 42654 42683
mp 4407 42684 3284
mp 6123 42685 6420
mp 42494 42612 42686
= 41443 39341
imp 42688 95
all 42689
imp 42690 95
= 42312 41154
imp 42692 95
all 42693
imp 42694 95
= 42321 41347
imp 42696 95
all 42697
imp 42698 95
= 41448 8
imp 42700 95
all 42701
imp 42702 95
imp 42703 42329
imp 42699 42704
spec 42389 41563 42390
spec 42705 39275 42706
spec 108 6678 3284
mp 42695 42707 42708
= 41569 1110
imp 42710 95
all 42711
imp 42712 95
= 41448 39992
imp 42714 95
all 42715
imp 42716 95
imp 6134 42717
imp 4672 42718
imp 42713 42719
= 41584 39992
imp 42721 95
all 42722
imp 42723 95
imp 114 42724
imp 260 42725
imp 42713 42726
all 42727
spec 41605 1110 41606
spec 42728 261 42729
spec 42720 261 42730
+ 41568 1091
= 42732 1110
spec 42711 1091 3284
= 42732 0
= 1369 4518
refl 1369
law 42737
subst 42736 1091 1091 8982 42738
= 42732 12143
refl 42732
law 42741
subst 42740 41568 1085 41624 42742
subst 42735 1369 1369 42739 42743
subst 42735 1369 1110 3284 42744
subst 42735 1110 1110 37780 42745
mp 42733 42734 42746
intro 42747
mp 42713 42731 42748
mp 4407 42749 3284
mp 6123 42750 6420
mp 42691 42709 42751
mp 42489 42687 42752
mp 42204 42753 3284
mp 42485 42754 3284
mp 210 42470 42755
mp 42320 42368 42756
spec 98 6678 3284
mp 42316 42757 42758
mp 42282 42311 42759
= 42308 20
= 42273 0
imp 42762 42292
spec 116 42308 3284
spec 42763 20 42764
= 222 6680
imp 42766 95
all 42767
imp 42768 95
* 6680 0
= 42770 39341
imp 42771 95
all 42772
imp 42773 95
imp 42774 95
imp 42769 42775
imp 42776 95
= 20 42308
imp 42777 42778
imp 42777 95
imp 42780 40
imp 42781 95
imp 42779 42782
= 751 41157
imp 42784 95
all 42785
imp 42786 95
+ 41162 118
= 261 42788
imp 42789 95
all 42790
imp 42791 95
imp 42792 95
imp 42787 42793
imp 42794 95
= 41448 1183
imp 42796 95
all 42797
imp 42798 95
= 751 42517
imp 42800 95
all 42801
imp 42802 95
+ 42522 118
= 598 42804
imp 42805 95
all 42806
imp 42807 95
imp 42808 95
imp 42803 42809
imp 42810 95
= 222 41346
imp 42812 95
all 42813
imp 42814 95
* 41346 0
= 42816 1183
imp 42817 95
all 42818
imp 42819 95
imp 42820 95
imp 42815 42821
imp 42822 95
= 0 42273
imp 42823 42824
imp 42823 95
imp 42826 6555
imp 42827 95
imp 42825 42828
imp 42829 95
imp 41363 42830
imp 42811 42831
imp 42799 42832
= 41488 39251
imp 42834 95
all 42835
imp 42836 95
= 175 42560
imp 42838 95
all 42839
imp 42840 95
+ 42565 20
= 605 42842
imp 42843 95
all 42844
imp 42845 95
imp 42846 95
imp 42841 42847
imp 42848 95
= 10 41499
imp 42850 95
all 42851
imp 42852 95
+ 41504 8
= 605 42854
imp 42855 95
all 42856
imp 42857 95
imp 42858 95
imp 42853 42859
imp 42860 95
= 222 41367
imp 42862 95
all 42863
imp 42864 95
* 41367 0
= 42866 39251
imp 42867 95
all 42868
imp 42869 95
imp 42870 95
imp 42865 42871
imp 42872 95
+ 8 41346
= 0 42874
imp 42873 42875
imp 42873 95
imp 42877 1017
imp 42878 95
imp 42876 42879
imp 42880 95
imp 42861 42881
imp 42849 42882
imp 42837 42883
all 42884
spec 40381 6678 3284
spec 42885 8 42886
spec 42833 20 42887
mp 42691 42888 42751
mp 42485 42889 3284
mp 42795 42890 3284
mp 42779 3284 3284
intro 42892
intro 42893
mp 42783 42891 42894
intro 42895
dne 42896
= 222 1102
imp 42898 95
all 42899
imp 42900 95
= 222 42619
imp 42902 95
all 42903
imp 42904 95
imp 331 42905
imp 42901 42906
spec 338 1102 3284
spec 42907 261 42908
spec 42899 1071 3284
= 1171 0
= 1171 222
refl 1171
law 42913
subst 42912 1071 1071 4538 42914
= 1171 10175
subst 42916 57 57 6658 42914
subst 42911 1171 1171 42915 42917
subst 42911 1171 1102 3284 42918
subst 42911 1102 1102 42660 42919
mp 1172 42910 42920
intro 42921
mp 42901 42909 42922
mp 4407 42923 3284
mp 42769 3284 42924
* 6678 1085
= 42926 39275
spec 42772 1085 3284
* 6680 1085
= 42929 0
* 261 1085
* 1102 42931
* 598 1085
* 1102 42933
= 42934 0
* 1102 40638
* 1102 40150
= 42937 0
* 1373 261
* 1373 598
= 42940 5465
= 1373 0
= 1373 6701
refl 1373
law 42944
subst 42943 1085 1085 4553 42945
= 1373 5106
subst 42947 1102 1102 3800 42945
subst 42942 1373 1373 42946 42948
subst 42942 1373 1110 3284 42949
subst 42942 1110 1110 37780 42950
refl 42939
law 42952
subst 42941 1373 1110 42951 42953
= 0 42940
* 1373 0
* 1102 41210
= 42956 42957
* 42619 0
* 1102 65
= 42959 42960
all 42961
spec 92 1102 3284
spec 42962 1085 42963
spec 42958 261 42964
subst 42955 42939 42936 42965 42953
subst 42938 42939 39275 42954 42966
= 42934 6701
spec 6715 1085 6716
refl 42932
law 42970
subst 42968 42931 40638 42969 42971
subst 42935 42936 39275 42967 42972
* 1102 6714
= 42770 42974
spec 42962 261 42963
spec 42975 1085 42976
subst 42930 42932 39275 42973 42977
mp 42927 42928 42978
intro 42979
mp 42774 42925 42980
intro 42981
mp 42777 42897 42982
subst 6479 20 42308 42983 6733
mp 42761 42765 42984
mp 42278 42760 42985
mp 42217 42272 42986
mp 42211 3284 42987
intro 42988
gen 42989
mp 42206 42207 42990
intro 42991
dne 42992
mp 42187 3284 42993
intro 42994
gen 42995
mp 42180 42182 42996
intro 42997
dne 42998
intro 42999
intro 43000
intro 43001
gen 43002
gen 43003
gen 43004
gen 43005
mp 1404 42163 43006
intro 43007
* 1049 1371
* 1102 1
+ 43009 43010
= 43011 0
+ 1109 43010
= 43013 7503
spec 52 1102 3284
refl 43013
law 43016
subst 43014 43010 1 43015 43017
+ 0 43010
= 43011 43019
= 43009 1063
refl 43009
law 43022
subst 43021 1371 1106 3284 43023
refl 43011
law 43025
subst 43020 43009 1109 43024 43026
subst 43012 43013 1110 43018 43027
subst 43012 1110 1110 41077 43028
* 1102 9498
+ 43009 6701
= 43030 43031
* 1102 1075
* 1049 42619
+ 43034 6701
= 43033 43035
all 43036
spec 1081 1102 3284
spec 43037 1071 43038
spec 43032 1 43039
subst 42942 43011 1110 43029 43040
subst 42943 1085 1085 4550 42945
subst 42942 1373 1110 43041 43042
mp 1374 43008 43043
intro 43044
= 1371 0
* 1102 57
* 1049 43047
+ 43048 43010
= 43049 0
spec 3 1105 3284
subst 40724 1106 1105 43051 8382
subst 8380 1105 1106 43052 8382
subst 8373 8374 8374 8379 43053
subst 8373 8374 1106 8375 43054
+ 1105 43010
= 43056 8084
refl 43056
law 43058
subst 43057 43010 1 43015 43059
= 43049 43019
= 43048 1063
spec 59 1102 3284
refl 43048
law 43064
subst 43062 43047 1102 43063 43065
refl 43049
law 43067
subst 43061 43048 1105 43066 43068
subst 43050 43056 1106 43060 43069
subst 43050 1106 1106 43055 43070
* 1102 6799
+ 43048 6701
= 43072 43073
spec 43037 57 43038
spec 43074 1 43075
subst 43046 43049 1106 43071 43076
= 1371 6701
refl 1371
law 43079
subst 43078 1071 1071 4535 43080
subst 43046 1371 1106 43077 43081
mp 1372 43045 43082
intro 43083
= 1369 0
+ 7495 7178
= 43086 0
= 43086 7188
refl 43086
law 43089
subst 43088 7495 1109 7512 43090
subst 43087 27329 1110 27333 43091
subst 43087 1110 1110 27328 43092
spec 7521 1 7536
subst 43085 43086 1110 43093 43094
subst 42736 1091 1091 8979 42738
= 1369 12143
subst 43097 1085 1085 4550 42738
subst 43085 1369 1369 43096 43098
subst 43085 1369 1110 43095 43099
mp 1370 43084 43100
intro 43101
= 1367 0
+ 30604 7178
= 43104 0
subst 40724 1106 1106 8382 8382
+ 1105 7178
= 43107 8084
refl 43107
law 43109
subst 43108 7178 1 7184 43110
= 43104 7188
refl 43104
law 43113
subst 43112 30604 1105 30632 43114
subst 43105 43107 1106 43111 43115
subst 43105 1106 1106 43106 43116
+ 1071 9498
+ 30604 5
= 43118 43119
spec 30644 1 30645
spec 43120 1 43121
subst 43103 43104 1106 43117 43122
= 1367 3777
refl 1367
law 43125
subst 43124 1085 1085 4550 43126
= 1367 4557
subst 43128 1071 1071 4535 43126
subst 43103 1367 1367 43127 43129
subst 43103 1367 1106 43123 43130
mp 1368 43102 43131
intro 43132
* 42608 118
s 43134
= 10 43135
imp 43136 95
all 43137
imp 43138 95
* 0 43135
+ 43140 8
= 133 43141
imp 43142 95
all 43143
imp 43144 95
imp 43145 95
imp 43139 43146
imp 43147 95
imp 43148 95
all 43149
* 1071 118
spec 5337 43151 5350
+ 6678 0
= 43153 20
imp 43154 95
all 43155
imp 43156 95
* 57 598
s 43158
s 43159
* 43160 133
s 43161
= 10 43162
imp 43163 95
all 43164
imp 43165 95
* 0 43162
+ 43167 8
= 261 43168
imp 43169 95
all 43170
imp 43171 95
imp 43172 95
imp 43166 43173
imp 43174 95
imp 43175 95
all 43176
spec 5391 1236 5404
= 42312 118
imp 43179 95
all 43180
imp 43181 95
+ 43158 40997
+ 43183 0
= 43184 118
imp 43185 95
all 43186
imp 43187 95
= 42312 43183
imp 43189 95
all 43190
imp 43191 95
* 57 605
+ 43193 42393
= 42321 43194
imp 43195 95
all 43196
imp 43197 95
+ 43194 0
= 43199 8
imp 43200 95
all 43201
imp 43202 95
imp 43203 42329
imp 43198 43204
* 57 261
+ 43206 40995
spec 42389 43207 42390
spec 43205 20 43208
= 6678 43207
= 6680 0
imp 43211 42329
spec 116 6678 3284
spec 43212 43207 43213
* 1171 261
* 1171 0
+ 61 3701
= 43216 43217
spec 3479 1071 3480
spec 43218 261 43219
= 6680 5465
= 0 1171
subst 42916 57 57 3695 42914
subst 42911 1171 1171 42915 43223
subst 42911 1171 1102 3284 43224
subst 43222 1171 1102 43225 42914
subst 3776 1102 1171 43226 3800
refl 6678
law 43228
subst 43221 1102 1171 43227 43229
subst 43211 43215 43207 43220 43230
mp 43210 43214 43231
mp 43192 43209 43232
+ 20 40997
+ 43234 0
= 43235 118
imp 43236 95
all 43237
imp 43238 95
= 43184 43234
imp 43240 95
all 43241
imp 43242 95
+ 118 42393
= 43199 43244
imp 43245 95
all 43246
imp 43247 95
+ 43244 0
= 43249 8
imp 43250 95
all 43251
imp 43252 95
imp 43253 43203
imp 43248 43254
* 57 776
+ 43256 42414
+ 43257 0
= 43258 20
imp 43259 95
all 43260
imp 43261 95
= 43258 8
imp 43263 95
all 43264
imp 43265 95
imp 114 43266
imp 43262 43267
all 43268
+ 8 40995
spec 131 43207 3284
spec 43269 43270 43271
spec 43255 20 43272
+ 40997 0
= 43274 40997
imp 43275 95
all 43276
imp 43277 95
+ 43158 0
= 43279 20
imp 43280 95
all 43281
imp 43282 95
+ 43193 0
= 43284 118
imp 43285 95
all 43286
imp 43287 95
+ 42393 0
= 43289 8
imp 43290 95
all 43291
imp 43292 95
= 43199 141
imp 43294 95
all 43295
imp 43296 95
imp 43293 43297
imp 43288 43298
+ 43256 0
= 43300 133
imp 43301 95
all 43302
imp 43303 95
+ 43256 20
+ 43305 0
= 43306 5644
imp 43307 95
all 43308
imp 43309 95
imp 114 43310
imp 43304 43311
all 43312
* 57 809
+ 43314 0
= 43315 118
imp 43316 95
all 43317
imp 43318 95
+ 43314 20
+ 43320 0
= 43321 141
imp 43322 95
all 43323
imp 43324 95
imp 114 43325
imp 43319 43326
all 43327
all 43328
spec 150 43206 3284
spec 43329 8 43330
spec 43313 40995 43331
spec 43299 40995 43332
= 43279 8
imp 43334 95
all 43335
imp 43336 95
= 43284 20
imp 43338 95
all 43339
imp 43340 95
= 43284 8
imp 43342 95
all 43343
imp 43344 95
imp 114 43345
imp 43341 43346
= 43300 20
imp 43348 95
all 43349
imp 43350 95
= 43300 8
imp 43352 95
all 43353
imp 43354 95
imp 114 43355
imp 43351 43356
all 43357
spec 131 43206 3284
spec 43358 0 43359
spec 43347 8 43360
s 43193
s 43362
* 43363 261
s 43364
= 10 43365
imp 43366 95
all 43367
imp 43368 95
* 0 43365
+ 43370 8
= 598 43371
imp 43372 95
all 43373
imp 43374 95
imp 43375 95
imp 43369 43376
imp 43377 95
imp 43378 43345
imp 40388 43379
imp 4672 43380
s 43256
s 43382
* 43383 20
s 43384
= 10 43385
imp 43386 95
all 43387
imp 43388 95
* 0 43385
+ 43390 8
= 605 43391
imp 43392 95
all 43393
imp 43394 95
imp 43395 95
imp 43389 43396
imp 43397 95
imp 43398 43355
imp 40415 43399
imp 4718 43400
all 43401
s 43314
s 43403
* 43404 20
s 43405
= 10 43406
imp 43407 95
all 43408
imp 43409 95
* 0 43406
+ 43411 8
= 118 43412
imp 43413 95
all 43414
imp 43415 95
imp 43416 95
imp 43410 43417
imp 43418 95
= 43315 8
imp 43420 95
all 43421
imp 43422 95
imp 43419 43423
imp 40461 43424
imp 5838 43425
all 43426
all 43427
spec 1263 261 3284
spec 43428 133 43429
spec 43402 118 43430
spec 43381 0 43431
mp 4407 43432 3284
mp 40382 43433 3284
mp 43175 43434 3284
mp 43337 43361 43435
* 42188 133
s 43437
= 175 43438
imp 43439 95
all 43440
imp 43441 95
* 0 43438
+ 43443 20
= 261 43444
imp 43445 95
all 43446
imp 43447 95
imp 43448 95
imp 43442 43449
imp 43450 95
= 43274 39341
imp 43452 95
all 43453
imp 43454 95
+ 43159 0
= 43456 40997
imp 43457 95
all 43458
imp 43459 95
+ 43362 0
= 43461 42393
imp 43462 95
all 43463
imp 43464 95
= 43289 1183
imp 43466 95
all 43467
imp 43468 95
= 175 43365
imp 43470 95
all 43471
imp 43472 95
+ 43370 20
= 598 43474
imp 43475 95
all 43476
imp 43477 95
imp 43478 95
imp 43473 43479
imp 43480 95
* 42394 261
s 43482
= 10 43483
imp 43484 95
all 43485
imp 43486 95
* 0 43483
+ 43488 8
= 598 43489
imp 43490 95
all 43491
imp 43492 95
imp 43493 95
imp 43487 43494
imp 43495 95
imp 43496 114
imp 43481 43497
imp 43469 43498
imp 43465 43499
+ 43382 0
= 43501 42414
imp 43502 95
all 43503
imp 43504 95
+ 42414 0
= 43506 39251
imp 43507 95
all 43508
imp 43509 95
* 43383 598
s 43511
= 175 43512
imp 43513 95
all 43514
imp 43515 95
* 0 43512
+ 43517 20
= 605 43518
imp 43519 95
all 43520
imp 43521 95
imp 43522 95
imp 43516 43523
imp 43524 95
* 42415 598
s 43526
= 10 43527
imp 43528 95
all 43529
imp 43530 95
* 0 43527
+ 43532 8
= 605 43533
imp 43534 95
all 43535
imp 43536 95
imp 43537 95
imp 43531 43538
imp 43539 95
imp 43540 114
imp 43525 43541
imp 43510 43542
imp 43505 43543
all 43544
= 119 42436
imp 43546 95
all 43547
imp 43548 95
+ 42436 0
= 43550 39317
imp 43551 95
all 43552
imp 43553 95
* 42437 605
s 43555
= 10 43556
imp 43557 95
all 43558
imp 43559 95
* 0 43556
+ 43561 8
= 776 43562
imp 43563 95
all 43564
imp 43565 95
imp 43566 95
imp 43560 43567
imp 43568 95
imp 43569 114
imp 5714 43570
imp 43554 43571
imp 43549 43572
all 43573
all 43574
s 43206
spec 40644 40995 40673
spec 43575 43576 43577
spec 43545 0 43578
spec 43500 8 43579
+ 1049 0
= 43581 1071
imp 43582 95
all 43583
imp 43584 95
= 43461 7643
imp 43586 95
all 43587
imp 43588 95
imp 6134 43589
imp 4672 43590
imp 43585 43591
s 37081
+ 43593 0
= 43594 7643
imp 43595 95
all 43596
imp 43597 95
imp 114 43598
imp 260 43599
imp 43585 43600
all 43601
= 43581 118
imp 43603 95
all 43604
imp 43605 95
= 43594 154
imp 43607 95
all 43608
imp 43609 95
imp 114 43610
imp 260 43611
imp 43606 43612
all 43613
all 43614
spec 1143 57 3284
spec 43615 1071 43616
spec 43602 261 43617
spec 43592 261 43618
+ 1049 1
= 43620 1071
spec 43583 1 3284
= 43620 0
= 0 1071
subst 43624 1071 1071 4538 4535
= 43620 2
= 1049 0
spec 1047 57 3284
subst 43627 1069 1071 3284 43628
= 1049 199
subst 43630 57 57 3695 6897
subst 43627 1049 1071 43629 43631
refl 43620
law 43633
subst 43626 1049 1071 43632 43634
subst 43623 4527 4527 4532 43635
subst 43623 4527 1071 4528 43636
subst 43623 1071 1071 43625 43637
mp 43621 43622 43638
intro 43639
mp 43585 43619 43640
mp 4407 43641 3284
mp 6123 43642 6420
mp 43460 43580 43643
= 42490 39341
imp 43645 95
all 43646
imp 43647 95
= 43274 42188
imp 43649 95
all 43650
imp 43651 95
= 43289 42394
imp 43653 95
all 43654
imp 43655 95
= 42495 8
imp 43657 95
all 43658
imp 43659 95
imp 43660 43293
imp 43656 43661
= 43506 20
imp 43663 95
all 43664
imp 43665 95
= 43506 8
imp 43667 95
all 43668
imp 43669 95
imp 114 43670
imp 43666 43671
all 43672
spec 131 40995 3284
spec 43673 42608 43674
spec 43662 39275 43675
spec 108 40995 3284
mp 43652 43676 43677
= 42614 1110
imp 43679 95
all 43680
imp 43681 95
= 42495 39992
imp 43683 95
all 43684
imp 43685 95
imp 6134 43686
imp 4672 43687
imp 43682 43688
= 42629 39992
imp 43690 95
all 43691
imp 43692 95
imp 114 43693
imp 260 43694
imp 43682 43695
all 43696
spec 42650 1110 42651
spec 43697 261 43698
spec 43689 261 43699
+ 42613 1330
= 43701 1110
spec 43680 1330 3284
= 43701 0
= 1334 15421
refl 1334
law 43706
subst 43705 1330 1330 5117 43707
= 43701 7543
refl 43701
law 43710
subst 43709 42613 1102 42675 43711
subst 43704 1334 1334 43708 43712
subst 43704 1334 1110 3284 43713
subst 43704 1110 1110 37780 43714
mp 43702 43703 43715
intro 43716
mp 43682 43700 43717
mp 4407 43718 3284
mp 6123 43719 6420
mp 43648 43678 43720
mp 43455 43644 43721
mp 43175 43722 3284
mp 43451 43723 3284
mp 210 43436 43724
mp 43283 43333 43725
spec 98 40995 3284
mp 43278 43726 43727
mp 43243 43273 43728
= 43270 20
= 43234 0
imp 43731 43253
spec 116 43270 3284
spec 43732 20 43733
= 222 40997
imp 43735 95
all 43736
imp 43737 95
* 40997 0
= 43739 39341
imp 43740 95
all 43741
imp 43742 95
imp 43743 95
imp 43738 43744
imp 43745 95
= 20 43270
imp 43746 43747
imp 43746 95
imp 43749 40
imp 43750 95
imp 43748 43751
= 751 42191
imp 43753 95
all 43754
imp 43755 95
+ 42196 118
= 261 43757
imp 43758 95
all 43759
imp 43760 95
imp 43761 95
imp 43756 43762
imp 43763 95
= 42495 1183
imp 43765 95
all 43766
imp 43767 95
= 751 43483
imp 43769 95
all 43770
imp 43771 95
+ 43488 118
= 598 43773
imp 43774 95
all 43775
imp 43776 95
imp 43777 95
imp 43772 43778
imp 43779 95
= 222 42393
imp 43781 95
all 43782
imp 43783 95
* 42393 0
= 43785 1183
imp 43786 95
all 43787
imp 43788 95
imp 43789 95
imp 43784 43790
imp 43791 95
= 0 43234
imp 43792 43793
imp 43792 95
imp 43795 6555
imp 43796 95
imp 43794 43797
imp 43798 95
imp 42410 43799
imp 43780 43800
imp 43768 43801
= 42535 39251
imp 43803 95
all 43804
imp 43805 95
= 175 43527
imp 43807 95
all 43808
imp 43809 95
+ 43532 20
= 605 43811
imp 43812 95
all 43813
imp 43814 95
imp 43815 95
imp 43810 43816
imp 43817 95
= 10 42545
imp 43819 95
all 43820
imp 43821 95
+ 42550 8
= 605 43823
imp 43824 95
all 43825
imp 43826 95
imp 43827 95
imp 43822 43828
imp 43829 95
= 222 42414
imp 43831 95
all 43832
imp 43833 95
* 42414 0
= 43835 39251
imp 43836 95
all 43837
imp 43838 95
imp 43839 95
imp 43834 43840
imp 43841 95
+ 8 42393
= 0 43843
imp 43842 43844
imp 43842 95
imp 43846 1017
imp 43847 95
imp 43845 43848
imp 43849 95
imp 43830 43850
imp 43818 43851
imp 43806 43852
all 43853
spec 40381 40995 3284
spec 43854 8 43855
spec 43802 20 43856
mp 43648 43857 43720
mp 43451 43858 3284
mp 43764 43859 3284
mp 43748 3284 3284
intro 43861
intro 43862
mp 43752 43860 43863
intro 43864
dne 43865
= 222 1071
imp 43867 95
all 43868
imp 43869 95
= 222 7643
imp 43871 95
all 43872
imp 43873 95
imp 331 43874
imp 43870 43875
spec 338 1071 3284
spec 43876 261 43877
spec 43868 57 3284
= 1069 222
subst 43880 57 57 3695 3499
= 1069 1046
subst 43882 57 57 6658 3499
subst 3486 1069 1069 43881 43883
subst 3486 1069 1071 3284 43884
subst 3486 1071 1071 43625 43885
mp 1072 43879 43886
intro 43887
mp 43870 43878 43888
mp 4407 43889 3284
mp 43738 3284 43890
* 40995 1106
= 43892 39275
spec 43741 1106 3284
* 40997 1106
= 43895 0
* 261 1106
* 1071 43897
* 598 1106
* 1071 43899
= 43900 0
* 1071 39444
* 1071 39707
= 43903 0
* 1116 261
* 1116 598
= 43906 5465
= 1116 0
= 1116 8389
subst 43909 1071 1071 4538 8387
subst 43908 1116 1116 8388 43910
subst 43908 1116 1110 3284 43911
subst 43908 1110 1110 37780 43912
refl 43905
law 43914
subst 43907 1116 1110 43913 43915
= 0 43906
* 1116 0
* 1071 40219
= 43918 43919
* 7643 0
* 1071 65
= 43921 43922
all 43923
spec 92 1071 3284
spec 43924 1106 43925
spec 43920 261 43926
subst 43917 43905 43902 43927 43915
subst 43904 43905 39275 43916 43928
= 43900 3701
spec 6715 1106 6716
refl 43898
law 43932
subst 43930 43897 39444 43931 43933
subst 43901 43902 39275 43929 43934
* 1071 6714
= 43739 43936
spec 43924 261 43925
spec 43937 1106 43938
subst 43896 43898 39275 43935 43939
mp 43893 43894 43940
intro 43941
mp 43743 43891 43942
intro 43943
mp 43746 43866 43944
subst 6479 20 43270 43945 6733
mp 43730 43734 43946
mp 43239 43729 43947
mp 43188 43233 43948
mp 43182 3284 43949
intro 43950
gen 43951
mp 43177 43178 43952
intro 43953
dne 43954
mp 43157 3284 43955
intro 43956
gen 43957
mp 43150 43152 43958
intro 43959
dne 43960
intro 43961
intro 43962
intro 43963
gen 43964
gen 43965
gen 43966
gen 43967
mp 1366 43133 43968
intro 43969
= 1334 0
* 1049 1332
+ 43972 1069
= 43973 0
= 43973 6902
= 43972 1063
refl 43972
law 43977
subst 43976 1332 1088 3284 43978
refl 43973
law 43980
subst 43975 43972 1093 43979 43981
subst 43974 31720 31706 31724 43982
subst 43974 31706 1110 31719 43983
+ 1102 7518
+ 43972 222
= 43985 43986
+ 10083 7518
+ 43972 11
= 43988 43989
all 43990
spec 10094 1085 10095
spec 43991 57 43992
spec 43987 57 43993
subst 43971 43973 1110 43984 43994
subst 43705 1330 1330 5114 43707
= 1334 7543
subst 43997 1102 1102 3797 43707
subst 43971 1334 1334 43996 43998
subst 43971 1334 1110 43995 43999
mp 1335 43970 44000
intro 44001
= 1332 0
+ 7061 1085
= 44004 0
+ 1 1071
* 1049 44006
+ 44007 3487
= 44008 0
+ 1084 3487
= 44010 9498
refl 44010
law 44012
subst 44011 3487 57 3491 44013
= 44008 6960
= 44007 1063
spec 6 1071 3284
refl 44007
law 44018
subst 44016 44006 1071 44017 44019
refl 44008
law 44021
subst 44015 44007 1084 44020 44022
subst 44009 44010 1088 44014 44023
subst 44009 1088 1088 42131 44024
+ 7061 9498
+ 44007 222
= 44026 44027
+ 7088 9498
+ 44007 11
= 44029 44030
all 44031
spec 7099 1071 7100
spec 44032 57 44033
spec 44028 1 44034
subst 44005 44008 1088 44025 44035
= 44004 7105
refl 44004
law 44038
subst 44037 1085 1085 4550 44039
= 1332 4557
refl 1332
law 44042
subst 44041 57 7061 7126 44043
subst 44003 44004 44004 44040 44044
subst 44003 44004 1088 44036 44045
mp 1333 44002 44046
intro 44047
= 1329 0
+ 1091 7061
= 44050 0
* 1049 4516
+ 44052 6652
= 44053 0
= 44053 6827
= 44052 1063
refl 44052
law 44057
subst 44056 4516 1085 4517 44058
refl 44053
law 44060
subst 44055 44052 1090 44059 44061
subst 44054 32638 1330 32642 44062
subst 44054 1330 1330 32637 44063
+ 1091 7573
+ 44052 5
= 44065 44066
+ 7465 7573
+ 44052 11
= 44068 44069
all 44070
spec 7476 1 7477
spec 44071 1 44072
spec 44067 57 44073
subst 44051 44053 1330 44064 44074
subst 5096 57 7061 7126 5098
= 1329 1046
subst 44077 1091 1091 8979 5098
subst 44049 1329 44050 44076 44078
subst 44049 44050 1330 44075 44079
mp 1331 44048 44080
intro 44081
= 119 647
imp 44083 95
all 44084
imp 44085 95
= 648 605
imp 44087 95
all 44088
imp 44089 95
* 889 261
s 44091
= 10 44092
imp 44093 95
all 44094
imp 44095 95
* 0 44092
+ 44097 8
= 598 44098
imp 44099 95
all 44100
imp 44101 95
imp 44102 95
imp 44096 44103
imp 44104 95
imp 44105 114
imp 1200 44106
imp 44090 44107
imp 44086 44108
all 44109
all 44110
all 44111
imp 1323 44112
all 44113
= 119 1
imp 44115 95
all 44116
imp 44117 95
= 5 598
imp 44119 95
all 44120
imp 44121 95
= 10 1236
imp 44123 95
all 44124
imp 44125 95
* 0 1236
+ 44127 8
= 261 44128
imp 44129 95
all 44130
imp 44131 95
imp 44132 95
imp 44126 44133
imp 44134 95
imp 44135 114
imp 555 44136
imp 44122 44137
imp 44118 44138
all 44139
all 44140
all 44141
ind 1323
= 20 0
imp 44144 127
spec 116 8 3284
spec 44145 0 44146
= 175 1236
imp 44148 95
all 44149
imp 44150 95
+ 44127 20
= 261 44152
imp 44153 95
all 44154
imp 44155 95
imp 44156 95
imp 44151 44157
imp 44158 95
= 751 43576
imp 44160 95
all 44161
imp 44162 95
* 0 43576
+ 44164 118
= 598 44165
imp 44166 95
all 44167
imp 44168 95
imp 44169 95
imp 44163 44170
imp 44171 95
= 10 43576
imp 44173 95
all 44174
imp 44175 95
+ 44164 8
= 598 44177
imp 44178 95
all 44179
imp 44180 95
imp 44181 95
imp 44176 44182
imp 44183 95
imp 44184 44144
imp 44172 44185
= 175 43159
imp 44187 95
all 44188
imp 44189 95
* 0 43159
+ 44191 20
= 605 44192
imp 44193 95
all 44194
imp 44195 95
imp 44196 95
imp 44190 44197
imp 44198 95
= 10 43159
imp 44200 95
all 44201
imp 44202 95
+ 44191 8
= 605 44204
imp 44205 95
all 44206
imp 44207 95
imp 44208 95
imp 44203 44209
imp 44210 95
imp 44211 110
imp 44199 44212
all 44213
= 10 5701
imp 44215 95
all 44216
imp 44217 95
+ 5706 8
= 776 44219
imp 44220 95
all 44221
imp 44222 95
imp 44223 95
imp 44218 44224
imp 44225 95
imp 44226 110
imp 5714 44227
all 44228
all 44229
= 809 703
imp 44231 95
all 44232
imp 44233 95
imp 44234 95
imp 702 44235
imp 44236 95
imp 44237 110
imp 6070 44238
all 44239
all 44240
all 44241
spec 716 133 3284
spec 44242 118 44243
spec 44230 1 44244
spec 44214 8 44245
spec 44186 0 44246
* 9 261
s 44248
= 751 44249
imp 44250 95
all 44251
imp 44252 95
* 0 44249
+ 44254 118
= 598 44255
imp 44256 95
all 44257
imp 44258 95
imp 44259 95
imp 44253 44260
imp 44261 95
spec 1269 20 3284
mp 44118 44263 3284
subst 44262 20 1 44264 3284
mp 44159 44247 44265
mp 44135 44266 3284
mp 110 44147 44267
intro 44268
intro 44269
intro 44270
intro 44271
gen 44272
gen 44273
gen 44274
mp 44142 44143 44275
= 20 385
imp 44277 95
* 649 598
s 44279
= 10 44280
imp 44281 95
all 44282
imp 44283 95
* 0 44280
+ 44285 8
= 605 44286
imp 44287 95
all 44288
imp 44289 95
imp 44290 95
imp 44284 44291
imp 44292 95
imp 44293 95
all 44294
imp 785 95
all 44296
imp 44297 95
= 809 249
imp 44299 95
all 44300
imp 44301 95
imp 44302 95
imp 247 44303
imp 44304 95
imp 44305 95
all 44306
imp 44307 95
all 44308
spec 422 261 3284
spec 44309 133 44310
spec 44298 118 44311
= 28791 776
imp 44313 95
all 44314
imp 44315 95
imp 44316 95
imp 4397 44317
imp 44318 95
+ 0 133
= 8 44320
imp 44319 44321
imp 44319 95
imp 44323 110
imp 44324 95
imp 44322 44325
imp 44326 95
= 134 20
imp 44328 95
all 44329
imp 44330 95
imp 114 721
imp 44331 44332
= 4389 20
imp 44334 95
all 44335
imp 44336 95
= 4389 8
imp 44338 95
all 44339
imp 44340 95
imp 114 44341
imp 44337 44342
all 44343
spec 131 20 3284
spec 44344 0 44345
spec 44333 8 44346
= 751 4908
imp 44348 95
all 44349
imp 44350 95
+ 4913 118
= 605 44352
imp 44353 95
all 44354
imp 44355 95
imp 44356 95
imp 44351 44357
imp 44358 95
= 4389 776
imp 44360 95
all 44361
imp 44362 95
= 134 261
imp 44364 95
all 44365
imp 44366 95
= 4389 598
imp 44368 95
all 44369
imp 44370 95
= 4408 809
imp 44372 95
all 44373
imp 44374 95
* 649 605
s 44376
= 648 44377
imp 44378 95
all 44379
imp 44380 95
* 0 44377
+ 44382 133
= 776 44383
imp 44384 95
all 44385
imp 44386 95
imp 44387 95
imp 44381 44388
imp 44389 95
* 881 605
s 44391
= 10 44392
imp 44393 95
all 44394
imp 44395 95
* 0 44392
+ 44397 8
= 776 44398
imp 44399 95
all 44400
imp 44401 95
imp 44402 95
imp 44396 44403
imp 44404 95
imp 44405 721
imp 44390 44406
imp 44375 44407
imp 44371 44408
= 4408 605
imp 44410 95
all 44411
imp 44412 95
= 6130 4154
imp 44414 95
all 44415
imp 44416 95
* 881 776
s 44418
= 175 44419
imp 44420 95
all 44421
imp 44422 95
* 0 44419
+ 44424 20
= 809 44425
imp 44426 95
all 44427
imp 44428 95
imp 44429 95
imp 44423 44430
imp 44431 95
* 37574 776
s 44433
= 10 44434
imp 44435 95
all 44436
imp 44437 95
* 0 44434
+ 44439 8
= 809 44440
imp 44441 95
all 44442
imp 44443 95
imp 44444 95
imp 44438 44445
imp 44446 95
imp 44447 114
imp 44432 44448
imp 44417 44449
imp 44413 44450
all 44451
= 119 776
imp 44453 95
all 44454
imp 44455 95
+ 776 0
= 44457 4254
imp 44458 95
all 44459
imp 44460 95
* 385 809
s 44462
= 175 44463
imp 44464 95
all 44465
imp 44466 95
* 0 44463
+ 44468 20
= 4154 44469
imp 44470 95
all 44471
imp 44472 95
imp 44473 95
imp 44467 44474
imp 44475 95
s 776
* 44477 809
s 44478
= 10 44479
imp 44480 95
all 44481
imp 44482 95
* 0 44479
+ 44484 8
= 4154 44485
imp 44486 95
all 44487
imp 44488 95
imp 44489 95
imp 44483 44490
imp 44491 95
imp 44492 114
imp 44476 44493
imp 44461 44494
imp 44456 44495
all 44496
all 44497
spec 44498 118 3284
spec 44452 20 44499
spec 44409 0 44500
+ 649 0
= 44502 9
imp 44503 95
all 44504
imp 44505 95
imp 44506 44341
spec 354 118 3284
spec 44507 133 44508
= 118 647
imp 44510 95
= 134 649
imp 44512 95
all 44513
imp 44514 95
= 133 0
imp 44516 95
= 44502 8
imp 44518 95
all 44519
imp 44520 95
imp 44517 44521
imp 44341 44522
spec 216 118 3284
spec 44523 647 44524
mp 44515 44525 3284
mp 44511 44526 3284
mp 653 44509 44527
mp 44367 44501 44528
= 44502 776
imp 44530 95
all 44531
imp 44532 95
= 4389 649
imp 44534 95
all 44535
imp 44536 95
= 4408 881
imp 44538 95
all 44539
imp 44540 95
= 4318 8
imp 44542 95
all 44543
imp 44544 95
imp 44545 4412
imp 44541 44546
= 6130 20
imp 44548 95
all 44549
imp 44550 95
imp 114 6134
imp 44551 44552
all 44553
spec 131 133 3284
spec 44554 647 44555
spec 44547 605 44556
spec 108 133 3284
mp 44537 44557 44558
mp 44533 44559 3284
mp 44363 44529 44560
mp 44359 44561 3284
mp 44293 44562 3284
mp 127 44347 44563
spec 115 8 28405
mp 44324 3284 3284
intro 44566
intro 44567
mp 44326 3284 44568
intro 44569
dne 44570
mp 44323 44571 3284
subst 6555 8 0 44572 28810
mp 1017 44565 44573
mp 210 3284 44574
intro 44575
mp 44322 3284 3284
intro 44577
intro 44578
mp 44326 3284 44579
intro 44580
dne 44581
mp 44319 44582 3284
subst 6555 8 44320 44583 28810
= 44320 44320
+ 8 261
= 11 44586
imp 44587 95
spec 44588 133 3284
refl 44320
law 44590
mp 44585 44589 44591
intro 44592
subst 114 44320 8 44584 44593
mp 210 3284 44594
intro 44595
mp 44323 44576 44596
intro 44597
dne 44598
mp 210 44564 44599
intro 44600
s 649
* 44602 598
s 44603
= 175 44604
imp 44605 95
all 44606
imp 44607 95
* 0 44604
+ 44609 20
= 605 44610
imp 44611 95
all 44612
imp 44613 95
imp 44614 95
imp 44608 44615
imp 44616 95
= 4318 809
imp 44618 95
all 44619
imp 44620 95
= 175 44392
imp 44622 95
all 44623
imp 44624 95
+ 44397 20
= 776 44626
imp 44627 95
all 44628
imp 44629 95
imp 44630 95
imp 44625 44631
imp 44632 95
s 881
* 44634 605
s 44635
= 10 44636
imp 44637 95
all 44638
imp 44639 95
* 0 44636
+ 44641 8
= 776 44642
imp 44643 95
all 44644
imp 44645 95
imp 44646 95
imp 44640 44647
imp 44648 95
= 6714 809
imp 44650 95
all 44651
imp 44652 95
imp 44653 95
imp 4407 44654
imp 44655 95
= 0 44586
imp 44656 44657
imp 44656 95
imp 44659 1017
imp 44660 95
imp 44658 44661
imp 44662 95
imp 44649 44663
imp 44633 44664
imp 44621 44665
+ 37574 0
= 44667 4154
imp 44668 95
all 44669
imp 44670 95
= 175 44434
imp 44672 95
all 44673
imp 44674 95
+ 44439 20
= 809 44676
imp 44677 95
all 44678
imp 44679 95
imp 44680 95
imp 44675 44681
imp 44682 95
s 37574
* 44684 776
s 44685
= 10 44686
imp 44687 95
all 44688
imp 44689 95
* 0 44686
+ 44691 8
= 809 44692
imp 44693 95
all 44694
imp 44695 95
imp 44696 95
imp 44690 44697
imp 44698 95
* 605 0
= 44700 4154
imp 44701 95
all 44702
imp 44703 95
imp 44704 95
imp 4672 44705
imp 44706 95
+ 8 598
= 0 44708
imp 44707 44709
imp 44707 95
imp 44711 1017
imp 44712 95
imp 44710 44713
imp 44714 95
imp 44699 44715
imp 44683 44716
imp 44671 44717
all 44718
= 751 4254
imp 44720 95
all 44721
imp 44722 95
* 991 809
s 44724
= 10 44725
imp 44726 95
all 44727
imp 44728 95
* 0 44725
+ 44730 8
= 4154 44731
imp 44732 95
all 44733
imp 44734 95
imp 44735 95
imp 44729 44736
imp 44737 95
= 340 4254
imp 44739 95
all 44740
imp 44741 95
imp 44742 95
imp 579 44743
imp 44744 95
imp 44745 1014
imp 44745 95
imp 44747 1017
imp 44748 95
imp 44746 44749
imp 44750 95
imp 44738 44751
imp 44476 44752
imp 44723 44753
all 44754
all 44755
spec 44756 133 3284
spec 44719 0 44757
spec 44666 8 44758
mp 44533 44759 3284
mp 44293 44760 3284
mp 44617 44761 3284
mp 44327 44601 44762
mp 123 3284 44763
intro 44764
gen 44765
mp 44295 44312 44766
intro 44767
dne 44768
mp 114 3284 44769
intro 44770
= 175 44092
imp 44772 95
all 44773
imp 44774 95
+ 44097 20
= 598 44776
imp 44777 95
all 44778
imp 44779 95
imp 44780 95
imp 44775 44781
imp 44782 95
= 751 44604
imp 44784 95
all 44785
imp 44786 95
+ 44609 118
= 605 44788
imp 44789 95
all 44790
imp 44791 95
imp 44792 95
imp 44787 44793
imp 44794 95
= 10 44604
imp 44796 95
all 44797
imp 44798 95
+ 44609 8
= 605 44800
imp 44801 95
all 44802
imp 44803 95
imp 44804 95
imp 44799 44805
imp 44806 95
imp 44807 44144
imp 44795 44808
= 175 44636
imp 44810 95
all 44811
imp 44812 95
+ 44641 20
= 776 44814
imp 44815 95
all 44816
imp 44817 95
imp 44818 95
imp 44813 44819
imp 44820 95
imp 44649 110
imp 44821 44822
all 44823
= 10 5737
imp 44825 95
all 44826
imp 44827 95
+ 5742 8
= 809 44829
imp 44830 95
all 44831
imp 44832 95
imp 44833 95
imp 44828 44834
imp 44835 95
imp 44836 110
imp 5750 44837
all 44838
all 44839
= 4154 548
imp 44841 95
all 44842
imp 44843 95
imp 44844 95
imp 546 44845
imp 44846 95
= 4154 703
imp 44848 95
all 44849
imp 44850 95
imp 44851 95
imp 702 44852
imp 44853 95
imp 44854 110
imp 44847 44855
all 44856
all 44857
all 44858
spec 716 261 3284
spec 44859 133 44860
spec 44840 385 44861
spec 44824 8 44862
spec 44809 0 44863
* 9 598
s 44865
= 751 44866
imp 44867 95
all 44868
imp 44869 95
* 0 44866
+ 44871 118
= 605 44872
imp 44873 95
all 44874
imp 44875 95
imp 44876 95
imp 44870 44877
imp 44878 95
subst 44879 20 385 3284 3284
mp 44783 44864 44880
mp 44105 44881 3284
mp 110 44147 44882
mp 114 3284 44883
intro 44884
mp 44278 44771 44885
intro 44886
dne 44887
intro 44888
intro 44889
intro 44890
intro 44891
gen 44892
gen 44893
gen 44894
intro 44895
gen 44896
mp 44114 44276 44897
intro 44898
gen 44899
gen 44900
gen 44901
mp 1328 44082 44902
intro 44903
spec 220 0 3284
spec 219 1 44905
mp 1268 44906 3284
mp 103 44907 4007
intro 44908
gen 44909
mp 1270 44904 44910
intro 44911
* 43576 118
s 44913
= 10 44914
imp 44915 95
all 44916
imp 44917 95
* 0 44914
+ 44919 8
= 133 44920
imp 44921 95
all 44922
imp 44923 95
imp 44924 95
imp 44918 44925
imp 44926 95
imp 44927 95
all 44928
* 57 118
spec 5337 44930 5350
+ 43206 0
= 44932 20
imp 44933 95
all 44934
imp 44935 95
+ 28194 43206
+ 44937 0
= 44938 20
imp 44939 95
all 44940
imp 44941 95
= 44932 44937
imp 44943 95
all 44944
imp 44945 95
+ 28205 43158
= 43279 44947
imp 44948 95
all 44949
imp 44950 95
+ 44947 0
= 44952 8
imp 44953 95
all 44954
imp 44955 95
imp 44956 43337
imp 44951 44957
all 43347
+ 28219 1235
spec 131 1235 3284
spec 44959 44960 44961
spec 44958 8 44962
= 1235 44960
= 43206 0
imp 44965 43337
spec 116 1235 3284
spec 44966 44960 44967
* 6652 133
* 6652 0
+ 54 61
= 44970 44971
spec 28238 57 28239
spec 44972 133 44973
= 43206 28242
= 0 6652
= 6652 0
= 6652 5
refl 6652
law 44979
subst 44978 57 57 3695 44980
= 6652 1046
subst 44982 1 1 3709 44980
subst 44977 6652 6652 44981 44983
subst 44977 6652 57 6653 44984
subst 44976 6652 57 44985 44980
subst 6651 57 6652 44986 3695
refl 1235
law 44988
subst 44975 57 6652 44987 44989
subst 44965 44969 44960 44974 44990
mp 44964 44968 44991
mp 44946 44963 44992
+ 8 43206
+ 44994 0
= 44995 20
imp 44996 95
all 44997
imp 44998 95
= 44938 44994
imp 45000 95
all 45001
imp 45002 95
+ 20 43158
= 44952 45004
imp 45005 95
all 45006
imp 45007 95
+ 45004 0
= 45009 8
imp 45010 95
all 45011
imp 45012 95
imp 45013 44956
imp 45008 45014
+ 28285 43193
+ 45016 0
= 45017 20
imp 45018 95
all 45019
imp 45020 95
= 45017 8
imp 45022 95
all 45023
imp 45024 95
imp 114 45025
imp 45021 45026
all 45027
+ 0 1235
spec 131 44960 3284
spec 45028 45029 45030
spec 45015 8 45031
= 44932 43206
imp 45033 95
all 45034
imp 45035 95
= 44952 21
imp 45037 95
all 45038
imp 45039 95
imp 43337 45040
imp 28316 45041
spec 28336 1235 28354
spec 45042 1235 45043
mp 28311 45044 28411
spec 98 1235 3284
mp 45036 45045 45046
mp 45003 45032 45047
= 45029 8
= 44994 0
imp 45050 45013
spec 116 45029 3284
spec 45051 8 45052
= 222 43206
imp 45054 95
all 45055
imp 45056 95
* 43206 0
= 45058 39275
imp 45059 95
all 45060
imp 45061 95
imp 45062 95
imp 45057 45063
imp 45064 95
= 8 45029
imp 45065 45066
imp 45065 95
imp 45068 110
imp 45069 95
imp 45067 45070
s 43576
* 45072 118
s 45073
= 175 45074
imp 45075 95
all 45076
imp 45077 95
* 0 45074
+ 45079 20
= 133 45080
imp 45081 95
all 45082
imp 45083 95
imp 45084 95
imp 45078 45085
imp 45086 95
+ 43576 0
= 45088 39275
imp 45089 95
all 45090
imp 45091 95
= 43456 39341
imp 45093 95
all 45094
imp 45095 95
* 43159 133
s 45097
= 175 45098
imp 45099 95
all 45100
imp 45101 95
* 0 45098
+ 45103 20
= 261 45104
imp 45105 95
all 45106
imp 45107 95
imp 45108 95
imp 45102 45109
imp 45110 95
= 222 43158
imp 45112 95
all 45113
imp 45114 95
* 43158 0
= 45116 39341
imp 45117 95
all 45118
imp 45119 95
imp 45120 95
imp 45115 45121
imp 45122 95
= 0 44994
imp 45123 45124
imp 45123 95
imp 45126 1017
imp 45127 95
imp 45125 45128
imp 45129 95
imp 43175 45130
imp 45111 45131
imp 45096 45132
= 43461 1183
imp 45134 95
all 45135
imp 45136 95
* 43362 261
s 45138
= 175 45139
imp 45140 95
all 45141
imp 45142 95
* 0 45139
+ 45144 20
= 598 45145
imp 45146 95
all 45147
imp 45148 95
imp 45149 95
imp 45143 45150
imp 45151 95
= 222 43193
imp 45153 95
all 45154
imp 45155 95
* 43193 0
= 45157 1183
imp 45158 95
all 45159
imp 45160 95
imp 45161 95
imp 45156 45162
imp 45163 95
+ 8 43158
= 0 45165
imp 45164 45166
imp 45164 95
imp 45168 1017
imp 45169 95
imp 45167 45170
imp 45171 95
imp 43378 45172
imp 45152 45173
imp 45137 45174
all 45175
imp 4641 39268
imp 4626 45177
imp 39255 45178
all 45179
all 45180
spec 45181 1235 3284
spec 45176 0 45182
spec 45133 8 45183
= 43581 1110
imp 45185 95
all 45186
imp 45187 95
= 43456 39992
imp 45189 95
all 45190
imp 45191 95
imp 4412 45192
imp 4407 45193
imp 45188 45194
= 43594 39992
imp 45196 95
all 45197
imp 45198 95
imp 114 45199
imp 260 45200
imp 45188 45201
all 45202
spec 43615 1110 43616
spec 45203 133 45204
spec 45195 133 45205
+ 1049 1094
= 45207 1110
spec 45186 1094 3284
= 45207 0
= 1175 3777
refl 1175
law 45212
subst 45211 1094 1094 14267 45213
= 45207 16061
refl 45207
law 45216
subst 45215 1049 1071 43632 45217
subst 45210 1175 1175 45214 45218
subst 45210 1175 1110 3284 45219
subst 45210 1110 1110 37780 45220
mp 45208 45209 45221
intro 45222
mp 45188 45206 45223
mp 4397 45224 3284
mp 4393 45225 4577
mp 45092 45184 45226
mp 44927 45227 3284
mp 45087 45228 3284
mp 45067 3284 3284
intro 45230
intro 45231
mp 45071 45229 45232
intro 45233
dne 45234
= 222 57
imp 45236 95
all 45237
imp 45238 95
= 222 223
imp 45240 95
all 45241
imp 45242 95
imp 331 45243
imp 45239 45244
spec 338 57 3284
spec 45245 133 45246
= 3487 57
spec 45237 1 3284
= 3487 0
= 0 57
subst 45251 57 57 3695 3695
spec 3 57 3284
= 3487 222
refl 3487
law 45255
subst 45254 1 1 3709 45256
= 3487 2
subst 45258 57 57 6658 45256
subst 45250 3487 3487 45257 45259
subst 45250 3487 57 45253 45260
subst 45250 57 57 45252 45261
mp 45248 45249 45262
intro 45263
mp 45239 45247 45264
mp 4397 45265 3284
mp 45057 3284 45266
* 1235 1110
= 45268 1486
spec 45060 1110 3284
* 43206 1110
= 45271 0
* 133 1110
* 57 45273
* 261 1110
* 57 45275
= 45276 0
* 57 1486
* 57 39275
= 45279 0
* 1181 133
* 1181 261
= 45282 28242
= 1181 0
= 1181 61
refl 1181
law 45286
subst 45285 1110 1110 11476 45287
= 1181 11480
subst 45289 57 57 3695 45287
subst 45284 1181 1181 45288 45290
subst 45284 1181 1110 3284 45291
subst 45284 1110 1110 37780 45292
refl 45281
law 45294
subst 45283 1181 1110 45293 45295
= 0 45282
* 1181 0
* 57 39249
= 45298 45299
* 223 0
* 57 65
= 45301 45302
all 45303
spec 92 57 3284
spec 45304 1110 45305
spec 45300 133 45306
subst 45297 45281 45278 45307 45295
subst 45280 45281 1486 45296 45308
= 45276 61
spec 28792 1110 28793
refl 45274
law 45312
subst 45310 45273 1486 45311 45313
subst 45277 45278 1486 45309 45314
* 57 28791
= 45058 45316
spec 45304 133 45305
spec 45317 1110 45318
subst 45272 45274 1486 45315 45319
mp 45269 45270 45320
intro 45321
mp 45062 45267 45322
intro 45323
mp 45065 45235 45324
subst 6555 8 45029 45325 28810
mp 45049 45053 45326
mp 44999 45048 45327
mp 44942 44993 45328
mp 44936 3284 45329
intro 45330
gen 45331
mp 44929 44931 45332
intro 45333
dne 45334
intro 45335
intro 45336
intro 45337
gen 45338
gen 45339
gen 45340
gen 45341
mp 1264 44912 45342
intro 45343
* 1049 1179
* 57 1
+ 45345 45346
= 45347 0
+ 1109 45346
= 45349 7503
spec 52 57 3284
refl 45349
law 45352
subst 45350 45346 1 45351 45353
+ 0 45346
= 45347 45355
= 45345 1063
refl 45345
law 45358
subst 45357 1179 1106 3284 45359
refl 45347
law 45361
subst 45356 45345 1109 45360 45362
subst 45348 45349 1110 45354 45363
subst 45348 1110 1110 41077 45364
* 57 7503
+ 45345 61
= 45366 45367
* 57 1075
* 1049 223
+ 45370 61
= 45369 45371
all 45372
spec 1081 57 3284
spec 45373 1106 45374
spec 45368 1 45375
subst 45284 45347 1110 45365 45376
subst 45285 1110 1110 11473 45287
subst 45284 1181 1110 45377 45378
mp 1182 45344 45379
intro 45380
= 1179 0
* 1049 1177
+ 45383 45346
= 45384 0
+ 1105 45346
= 45386 8084
refl 45386
law 45388
subst 45387 45346 1 45351 45389
= 45384 45355
= 45383 1063
refl 45383
law 45393
subst 45392 1177 1102 3284 45394
refl 45384
law 45396
subst 45391 45383 1105 45395 45397
subst 45385 45386 1106 45390 45398
subst 45385 1106 1106 43055 45399
* 57 8084
+ 45383 61
= 45401 45402
spec 45373 1102 45374
spec 45403 1 45404
subst 45382 45384 1106 45400 45405
= 1179 61
refl 1179
law 45408
subst 45407 1106 1106 8382 45409
subst 45382 1179 1106 45406 45410
mp 1180 45381 45411
intro 45412
= 1177 0
* 1049 38700
+ 45415 38700
= 45416 0
spec 3 1070 3284
subst 43624 1071 1070 45418 4535
subst 3782 1070 1071 45419 3797
subst 3776 1101 1101 3781 45420
subst 3776 1101 1102 3284 45421
+ 1070 38700
= 45423 6799
spec 59 57 3284
refl 45423
law 45426
subst 45424 38700 57 45425 45427
+ 0 38700
= 45416 45429
= 45415 1063
refl 45415
law 45432
subst 45431 38700 57 45425 45433
refl 45416
law 45435
subst 45430 45415 1070 45434 45436
subst 45417 45423 1102 45428 45437
subst 45417 1102 1102 45422 45438
* 57 6799
+ 45415 61
= 45440 45441
spec 45373 57 45374
spec 45442 57 45443
subst 45414 45416 1102 45439 45444
= 1177 61
refl 1177
law 45447
subst 45446 1102 1102 3797 45448
subst 45414 1177 1102 45445 45449
mp 1178 45413 45450
intro 45451
= 1175 0
+ 10067 7178
= 45454 0
= 45454 7188
refl 45454
law 45457
subst 45456 10067 1109 10074 45458
subst 45455 27329 1110 27333 45459
subst 45455 1110 1110 27328 45460
spec 10082 1 10097
subst 45453 45454 1110 45461 45462
subst 45211 1094 1094 14264 45213
= 1175 16061
subst 45465 1071 1071 4535 45213
subst 45453 1175 1175 45464 45466
subst 45453 1175 1110 45463 45467
mp 1176 45452 45468
intro 45469
+ 7061 1088
= 45471 0
+ 44007 1069
= 45473 0
+ 1084 1049
= 45475 0
+ 18925 1
= 45477 0
= 1106 8084
subst 45479 1 1 3709 8382
= 45477 2
refl 45477
law 45482
subst 45481 18925 1105 18932 45483
subst 45478 1106 1106 45480 45484
subst 45478 1106 1106 43106 45485
spec 1067 1071 3284
subst 45476 45477 1106 45486 45487
+ 1084 1069
= 45489 9498
refl 45489
law 45491
subst 45490 1069 1049 6898 45492
= 45473 6902
refl 45473
law 45495
subst 45494 44007 1084 44020 45496
subst 45474 45489 45475 45493 45497
subst 45474 45475 1106 45488 45498
spec 44028 57 44034
subst 45472 45473 1106 45499 45500
= 45471 7105
refl 45471
law 45503
subst 45502 1088 1088 6327 45504
subst 40975 57 7061 7126 40973
subst 40970 45471 45471 45505 45506
subst 40970 45471 1106 45501 45507
mp 1174 45470 45508
intro 45509
+ 7061 1071
= 45511 0
+ 42037 3487
= 45513 0
subst 42659 1102 1102 3797 3797
+ 1070 3487
= 45516 6799
refl 45516
law 45518
subst 45517 3487 57 3491 45519
= 45513 6960
refl 45513
law 45522
subst 45521 42037 1070 42069 45523
subst 45514 45516 1102 45520 45524
subst 45514 1102 1102 45515 45525
spec 42077 1 42083
subst 45512 45513 1102 45526 45527
= 45511 7105
refl 45511
law 45530
subst 45529 1071 1071 4535 45531
subst 42916 57 7061 7126 42914
subst 42911 45511 45511 45532 45533
subst 42911 45511 1102 45528 45534
mp 1172 45510 45535
intro 45536
+ 42042 1069
= 45538 0
= 45538 6902
refl 45538
law 45541
subst 45540 42042 1084 42052 45542
subst 45539 45489 45475 45493 45543
subst 45539 45475 1106 45488 45544
+ 1102 6799
+ 42042 222
= 45546 45547
spec 42149 57 42150
spec 45548 57 45549
subst 42256 45538 1106 45545 45550
subst 42257 1102 1102 3797 42259
subst 42261 1102 1102 3797 42259
subst 42256 1169 1169 45552 45553
subst 42256 1169 1106 45551 45554
mp 1170 45537 45555
intro 45556
+ 31101 7178
= 45558 0
+ 1093 7178
= 45560 9703
refl 45560
law 45562
subst 45561 7178 1 7184 45563
= 45558 7188
refl 45558
law 45566
subst 45565 31101 1093 31108 45567
subst 45559 45560 1094 45564 45568
subst 45559 1094 1094 29966 45569
+ 1106 9498
+ 31101 5
= 45571 45572
spec 31120 1 31121
spec 45573 1 45574
subst 41223 45558 1094 45570 45575
subst 41224 1085 1085 4550 41226
subst 41228 1106 1106 8382 41226
subst 41223 1167 1167 45577 45578
subst 41223 1167 1094 45576 45579
mp 1168 45557 45580
intro 45581
= 1165 0
+ 42042 3487
= 45584 0
= 45584 6960
refl 45584
law 45587
subst 45586 42042 1084 42052 45588
subst 45585 44010 1088 44014 45589
subst 45585 1088 1088 42131 45590
spec 45548 1 45549
subst 45583 45584 1088 45591 45592
= 1165 15421
refl 1165
law 45595
subst 45594 1071 1071 4535 45596
= 1165 10175
subst 45598 1102 1102 3797 45596
subst 45583 1165 1165 45597 45599
subst 45583 1165 1088 45593 45600
mp 1166 45582 45601
intro 45602
+ 8042 7178
= 45604 0
+ 1154 7178
= 45606 8069
refl 45606
law 45608
subst 45607 7178 1 7184 45609
= 45604 7188
refl 45604
law 45612
subst 45611 8042 1154 8078 45613
subst 45605 45606 1155 45610 45614
subst 45605 1155 1155 30448 45615
+ 1094 8084
+ 8042 5
= 45617 45618
spec 8092 1 8101
spec 45619 1 45620
subst 40232 45604 1155 45616 45621
subst 40233 1106 1106 8382 40235
subst 40237 1094 1094 14264 40235
subst 40232 1163 1163 45623 45624
subst 40232 1163 1155 45622 45625
mp 1164 45603 45626
intro 45627
= 1161 0
+ 18925 1069
= 45630 0
= 45630 6902
refl 45630
law 45633
subst 45632 18925 1105 18932 45634
subst 45631 30623 30607 30627 45635
subst 45631 30607 1091 30622 45636
spec 18940 57 18946
subst 45629 45630 1091 45637 45638
= 1161 10055
refl 1161
law 45641
subst 45640 1102 1102 3797 45642
= 1161 15053
subst 45644 1088 1088 6327 45642
subst 45629 1161 1161 45643 45645
subst 45629 1161 1091 45639 45646
mp 1162 45628 45647
intro 45648
= 1159 0
+ 36098 7605
= 45651 0
subst 8967 1154 1155 36109 8994
subst 8959 8960 8960 8966 45653
subst 8959 8960 1155 8961 45654
+ 1154 7605
= 45656 8069
refl 45656
law 45658
subst 45657 7605 1 7624 45659
= 45651 7628
refl 45651
law 45662
subst 45661 36098 1154 36124 45663
subst 45652 45656 1155 45660 45664
subst 45652 1155 1155 45655 45665
spec 36132 1 36133
subst 45650 45651 1155 45666 45667
subst 8969 1091 1091 8979 8984
subst 45650 1159 1155 45668 45669
mp 1160 45649 45670
intro 45671
= 1157 0
* 1049 1083
+ 45674 7605
= 45675 0
subst 8977 1090 1091 41979 8979
subst 8970 8971 8971 8976 45677
subst 8970 8971 1091 8972 45678
+ 1090 7605
= 45680 7518
refl 45680
law 45682
subst 45681 7605 1 7624 45683
= 45675 7628
= 45674 1063
refl 45674
law 45687
subst 45686 1083 1085 3284 45688
refl 45675
law 45690
subst 45685 45674 1090 45689 45691
subst 45676 45680 1091 45684 45692
subst 45676 1091 1091 45679 45693
* 1071 9498
+ 45674 3701
= 45695 45696
spec 7647 1071 7648
spec 45697 1 45698
subst 45673 45675 1091 45694 45699
subst 5102 1085 1085 4550 5104
subst 45673 1157 1091 45700 45701
mp 1158 45672 45702
intro 45703
= 1153 0
+ 18452 1069
= 45706 0
= 45706 6902
refl 45706
law 45709
subst 45708 18452 1552 18461 45710
subst 45707 30459 30443 30463 45711
subst 45707 30443 1155 30458 45712
+ 1146 6799
+ 18452 222
= 45714 45715
spec 37554 57 37555
spec 45716 57 45717
subst 45705 45706 1155 45713 45718
subst 39644 1102 1102 3797 39646
= 1153 15053
subst 45721 1146 1146 7500 39646
subst 45705 1153 1153 45720 45722
subst 45705 1153 1155 45719 45723
mp 1156 45704 45724
intro 45725
= 1151 0
+ 1149 7061
= 45728 0
* 1049 42661
+ 45730 1069
= 45731 0
= 45731 6902
= 45730 1063
refl 45730
law 45735
subst 45734 42661 1102 42662 45736
refl 45731
law 45738
subst 45733 45730 1105 45737 45739
subst 45732 30623 30607 30627 45740
subst 45732 30607 1091 30622 45741
+ 1149 7573
+ 45730 222
= 45743 45744
+ 15369 7573
+ 45730 11
= 45746 45747
all 45748
spec 15380 1 15381
spec 45749 57 45750
spec 45745 57 45751
subst 45729 45731 1091 45742 45752
= 1151 25367
refl 1151
law 45755
subst 45754 57 7061 7126 45756
= 1151 1046
subst 45758 1149 1149 3812 45756
subst 45727 1151 45728 45757 45759
subst 45727 45728 1091 45753 45760
mp 1152 45726 45761
intro 45762
= 1148 0
+ 1106 7061
= 45765 0
+ 45730 6652
= 45767 0
= 45767 6827
refl 45767
law 45770
subst 45769 45730 1105 45737 45771
subst 45768 30826 1149 30830 45772
subst 45768 1149 1149 12969 45773
+ 1106 7573
+ 45730 5
= 45775 45776
spec 45749 1 45750
spec 45777 57 45778
subst 45766 45767 1149 45774 45779
subst 3769 57 7061 7126 3771
= 1148 1046
subst 45782 1106 1106 8382 3771
subst 45764 1148 45765 45781 45783
subst 45764 45765 1149 45780 45784
mp 1150 45763 45785
intro 45786
= 1145 0
+ 1110 7061
= 45789 0
+ 35313 6652
= 45791 0
= 45791 6827
refl 45791
law 45794
subst 45793 35313 1109 35320 45795
subst 45792 7502 1146 7507 45796
subst 45792 1146 1146 7501 45797
+ 1110 7573
+ 35313 5
= 45799 45800
spec 35332 1 35333
spec 45801 57 45802
subst 45790 45791 1146 45798 45803
subst 8366 57 7061 7126 8368
= 1145 1046
subst 45806 1110 1110 11473 8368
subst 45788 1145 45789 45805 45807
subst 45788 45789 1146 45804 45808
mp 1147 45787 45809
intro 45810
= 1133 37763
imp 45812 95
all 45813
imp 45814 95
* 261 118
s 45816
+ 45817 0
* 649 118
= 45818 45819
imp 45820 95
all 45821
imp 45822 95
+ 45819 0
= 45824 8
imp 45825 95
all 45826
imp 45827 95
= 45818 8
imp 45829 95
all 45830
imp 45831 95
imp 45828 45832
imp 45823 45833
* 598 133
s 45835
+ 45836 0
= 45837 20
imp 45838 95
all 45839
imp 45840 95
= 45837 8
imp 45842 95
all 45843
imp 45844 95
imp 114 45845
imp 45841 45846
all 45847
s 154
spec 131 45849 3284
spec 45848 37755 45850
spec 45834 76 45851
+ 152 57
+ 45853 0
= 45854 37763
imp 45855 95
all 45856
imp 45857 95
= 1133 45853
imp 45859 95
all 45860
imp 45861 95
+ 45816 57
= 45818 45863
imp 45864 95
all 45865
imp 45866 95
+ 45863 0
= 45868 8
imp 45869 95
all 45870
imp 45871 95
imp 45872 45832
imp 45867 45873
+ 154 57
spec 45848 45875 45850
spec 45874 37755 45876
= 45849 45875
= 1132 0
imp 45879 45832
spec 116 45849 3284
spec 45880 45875 45881
* 8 118
+ 57 45883
= 0 45853
= 45853 0
+ 45883 57
* 20 133
+ 45888 0
+ 0 45888
= 45889 45890
spec 18 45883 3284
spec 45891 57 45892
= 45853 1046
* 0 133
= 37018 45895
spec 72 118 3284
spec 45896 8 45897
refl 45875
law 45899
subst 45894 154 45883 45898 45900
subst 45886 45887 45884 45893 45901
subst 45885 45875 45884 45902 45900
s 45883
+ 45888 57
= 0 45905
= 45905 0
+ 45883 1
s 45908
+ 45888 1
s 45910
= 45911 199
add0 45883
law 45913
refl 45909
law 45915
subst 45912 45908 45883 45914 45916
addS 45883 1
law 45918
subst 45907 45909 45904 45917 45919
refl 45887
law 45921
subst 45906 45887 45904 45920 45922
= 1132 199
refl 45849
law 45925
subst 45924 154 45883 45898 45926
subst 45879 45904 45887 45923 45927
subst 45879 45887 45884 45893 45928
subst 45879 45884 45875 45903 45929
mp 45878 45882 45930
mp 45862 45877 45931
+ 152 20
+ 45933 0
= 45934 37763
imp 45935 95
all 45936
imp 45937 95
= 45854 45933
imp 45939 95
all 45940
imp 45941 95
+ 45816 118
= 45868 45943
imp 45944 95
all 45945
imp 45946 95
+ 45943 0
= 45948 8
imp 45949 95
all 45950
imp 45951 95
imp 45952 45872
imp 45947 45953
+ 45835 57
+ 45955 0
= 45956 20
imp 45957 95
all 45958
imp 45959 95
= 45956 8
imp 45961 95
all 45962
imp 45963 95
imp 114 45964
imp 45960 45965
all 45966
+ 154 8
spec 131 45875 3284
spec 45967 45968 45969
spec 45954 37755 45970
= 153 152
imp 45972 95
all 45973
imp 45974 95
+ 45816 0
= 45976 45816
imp 45977 95
all 45978
imp 45979 95
+ 45816 8
= 45868 45981
imp 45982 95
all 45983
imp 45984 95
imp 331 45985
imp 45980 45986
+ 45835 0
= 45988 45835
imp 45989 95
all 45990
imp 45991 95
+ 45835 20
+ 45993 0
+ 45835 8
= 45994 45995
imp 45996 95
all 45997
imp 45998 95
imp 114 45999
imp 45992 46000
all 46001
* 605 261
+ 46003 0
= 46004 118
imp 46005 95
all 46006
imp 46007 95
+ 46003 20
+ 46009 0
= 46010 141
imp 46011 95
all 46012
imp 46013 95
imp 114 46014
imp 46008 46015
all 46016
all 46017
spec 150 154 3284
spec 46018 154 46019
spec 46002 57 46020
spec 45987 8 46021
spec 98 154 3284
mp 45975 46022 46023
mp 260 46024 3284
mp 45942 45971 46025
= 45968 37755
= 45933 0
imp 46028 45952
spec 116 45968 3284
spec 46029 37755 46030
+ 8 45883
= 0 37763
= 37763 0
+ 57 118
* 46035 8
+ 57 133
* 46037 20
= 46038 0
+ 223 154
+ 37081 152
= 46041 0
+ 8 154
+ 20 152
= 46044 28
refl 46043
law 46046
subst 46045 154 45883 45898 46047
+ 0 152
= 46041 46049
refl 46040
law 46051
subst 46050 223 8 37086 46052
subst 46042 46043 46032 46048 46053
* 46037 0
+ 61 37018
= 46055 46056
spec 3479 118 3480
spec 46057 8 46058
subst 46039 46040 46032 46054 46059
= 37763 37098
= 647 0
+ 118 57
= 134 44320
spec 18 118 3284
spec 46064 57 46065
+ 133 57
= 0 46067
= 46067 0
+ 118 1
s 46070
+ 133 1
s 46072
= 46073 199
add0 118
law 46075
refl 46071
law 46077
subst 46074 46070 118 46076 46078
addS 118 1
law 46080
subst 46069 46071 385 46079 46081
refl 46063
law 46083
subst 46068 46063 385 46082 46084
subst 46062 46063 46035 46066 46085
refl 37755
law 46087
subst 46061 385 46035 46086 46088
subst 46034 46036 46032 46060 46089
subst 46033 37755 46032 46090 46088
+ 45883 8
spec 45891 8 45892
= 45933 45
refl 45968
law 46095
subst 46094 154 45883 45898 46096
subst 46028 46092 46032 46093 46097
subst 46028 46032 37755 46091 46098
mp 46027 46031 46099
mp 45938 46026 46100
mp 45858 45932 46101
mp 45815 45852 46102
= 44502 133
imp 46104 95
all 46105
imp 46106 95
= 45824 37017
imp 46108 95
all 46109
imp 46110 95
imp 127 46111
imp 46107 46112
= 4318 261
imp 46114 95
all 46115
imp 46116 95
* 881 20
+ 46118 0
* 261 8
= 46119 46120
imp 46121 95
all 46122
imp 46123 95
imp 114 46124
imp 46117 46125
all 46126
= 44667 118
imp 46128 95
all 46129
imp 46130 95
* 37574 20
+ 46132 0
= 46133 154
imp 46134 95
all 46135
imp 46136 95
imp 114 46137
imp 46131 46138
all 46139
all 46140
spec 163 385 3284
spec 46141 20 46142
spec 46127 8 46143
spec 46113 0 46144
mp 1131 46145 3284
mp 114 46146 3284
mp 37768 46103 46147
intro 46148
intro 46149
intro 46150
gen 46151
gen 46152
gen 46153
gen 46154
mp 1144 45811 46155
intro 46156
s 1088
= 46158 0
spec 1047 1088 3284
subst 46159 1104 1106 3284 46160
subst 38865 1124 1088 3284 38937
subst 38803 46158 1106 46161 46162
mp 1127 46157 46163
intro 46164
subst 38883 1122 1085 3284 38932
subst 38866 40678 1088 40733 46166
mp 1125 46165 46167
intro 46168
subst 38901 1118 1102 3284 38927
subst 38884 41568 1085 41619 46170
mp 1123 46169 46171
intro 46172
= 1120 0
+ 1102 7061
= 46175 0
* 1049 3487
+ 46177 1069
= 46178 0
= 46178 6902
= 46177 1063
refl 46177
law 46182
subst 46181 3487 57 45253 46183
refl 46178
law 46185
subst 46180 46177 1070 46184 46186
subst 46179 42060 42040 42064 46187
subst 46179 42040 1085 42059 46188
+ 1102 7573
+ 46177 222
= 46190 46191
+ 10083 7573
+ 46177 11
= 46193 46194
all 46195
spec 10094 1 10095
spec 46196 57 46197
spec 46192 57 46198
subst 46176 46178 1085 46189 46199
= 1120 15421
refl 1120
law 46202
subst 46201 57 7061 7126 46203
= 1120 1046
subst 46205 1102 1102 3797 46203
subst 46174 1120 46175 46204 46206
subst 46174 46175 1085 46200 46207
mp 1121 46173 46208
intro 46209
subst 38920 1049 1071 3284 38922
subst 38902 42613 1102 42670 46211
mp 1119 46210 46212
intro 46213
+ 37497 7605
= 46215 0
+ 1109 7605
= 46217 7503
refl 46217
law 46219
subst 46218 7605 1 7624 46220
= 46215 7628
refl 46215
law 46223
subst 46222 37497 1109 37523 46224
subst 46216 46217 1110 46221 46225
subst 46216 1110 1110 41077 46226
spec 37531 1 37532
subst 43908 46215 1110 46227 46228
subst 8372 1106 1106 8382 8387
subst 43908 1116 1110 46229 46230
mp 1117 46214 46231
intro 46232
= 1114 0
* 1049 3784
+ 46235 3784
= 46236 0
+ 1084 1071
= 46238 0
= 1112 4518
refl 1112
law 46241
subst 46240 1071 1071 4535 46242
= 46238 10175
spec 3 1084 3284
subst 41614 1085 1084 46245 4550
refl 46238
law 46247
subst 46244 1084 1085 46246 46248
subst 46239 1112 1112 46243 46249
subst 46239 1112 1106 3284 46250
+ 1084 3784
= 46252 9498
refl 46252
law 46254
subst 46253 3784 1071 3785 46255
= 46236 10193
= 46235 1063
refl 46235
law 46259
subst 46258 3784 1071 3785 46260
refl 46236
law 46262
subst 46257 46235 1084 46261 46263
subst 46237 46252 46238 46256 46264
subst 46237 46238 1106 46251 46265
* 1071 6799
+ 46235 3701
= 46267 46268
spec 7647 57 7648
spec 46269 57 46270
subst 46234 46236 1106 46266 46271
subst 3775 1102 1102 3797 3802
subst 46234 1114 1106 46272 46273
mp 1115 46233 46274
intro 46275
= 1112 0
+ 18925 7178
= 46278 0
= 46278 7188
refl 46278
law 46281
subst 46280 18925 1105 18932 46282
subst 46279 43107 1106 43111 46283
subst 46279 1106 1106 43106 46284
spec 30839 1 30840
subst 46277 46278 1106 46285 46286
= 1112 10175
subst 46288 1085 1085 4550 46242
subst 46277 1112 1112 46243 46289
subst 46277 1112 1106 46287 46290
mp 1113 46276 46291
intro 46292
+ 7061 1099
= 46294 0
+ 1 1088
* 1049 46296
+ 46297 1069
= 46298 0
= 46298 6902
= 46297 1063
spec 6 1088 3284
refl 46297
law 46303
subst 46301 46296 1088 46302 46304
refl 46298
law 46306
subst 46300 46297 1093 46305 46307
subst 46299 31720 31706 31724 46308
subst 46299 31706 1110 31719 46309
+ 7061 9703
+ 46297 222
= 46311 46312
+ 7088 9703
+ 46297 11
= 46314 46315
all 46316
spec 7099 1088 7100
spec 46317 57 46318
spec 46313 57 46319
subst 46295 46298 1110 46310 46320
= 46294 7105
refl 46294
law 46323
subst 46322 1099 1099 6342 46324
subst 37785 57 7061 7126 37783
subst 37779 46294 46294 46325 46326
subst 37779 46294 1110 46321 46327
mp 1111 46293 46328
intro 46329
= 1104 0
+ 1088 7061
= 46332 0
* 1049 4527
+ 46334 1069
= 46335 0
= 46335 6902
= 46334 1063
refl 46334
law 46339
subst 46338 4527 1071 4528 46340
refl 46335
law 46342
subst 46337 46334 1084 46341 46343
subst 46336 45489 45475 45493 46344
subst 46336 45475 1106 45488 46345
+ 1088 7573
+ 46334 222
= 46347 46348
+ 7522 7573
+ 46334 11
= 46350 46351
all 46352
spec 7533 1 7534
spec 46353 57 46354
spec 46349 57 46355
subst 46333 46335 1106 46346 46356
subst 40726 57 7061 7126 40728
= 1104 1046
subst 46359 1088 1088 6327 40728
subst 46331 1104 46332 46358 46360
subst 46331 46332 1106 46357 46361
mp 1107 46330 46362
intro 46363
= 1101 0
+ 1071 7061
= 46366 0
+ 46177 6652
= 46368 0
+ 1070 6652
= 46370 6799
refl 46370
law 46372
subst 46371 6652 57 6653 46373
= 46368 6827
refl 46368
law 46376
subst 46375 46177 1070 46184 46377
subst 46369 46370 1102 46374 46378
subst 46369 1102 1102 45515 46379
+ 1071 7573
+ 46177 5
= 46381 46382
spec 46196 1 46197
spec 46383 57 46384
subst 46367 46368 1102 46380 46385
subst 3778 57 7061 7126 3780
= 1101 1046
subst 46388 1071 1071 4535 3780
subst 46365 1101 46366 46387 46389
subst 46365 46366 1102 46386 46390
mp 1103 46364 46391
intro 46392
= 1098 0
+ 1094 7061
= 46395 0
+ 31703 6652
= 46397 0
= 46397 6827
refl 46397
law 46400
subst 46399 31703 1093 31730 46401
subst 46398 31760 1099 31764 46402
subst 46398 1099 1099 21205 46403
+ 1094 7573
+ 31703 5
= 46405 46406
spec 31742 1 31743
spec 46407 57 46408
subst 46396 46397 1099 46404 46409
subst 6313 57 7061 7126 6315
= 1098 1046
subst 46412 1094 1094 14264 6315
subst 46394 1098 46395 46411 46413
subst 46394 46395 1099 46410 46414
mp 1100 46393 46415
intro 46416
= 1096 0
+ 45674 3784
= 46419 0
+ 1090 1071
= 46421 0
= 1092 5095
refl 1092
law 46424
subst 46423 1071 1071 4535 46425
= 46421 10175
refl 46421
law 46428
subst 46427 1090 1091 41979 46429
subst 46422 1092 1092 46426 46430
subst 46422 1092 1094 3284 46431
+ 1090 3784
= 46433 7518
refl 46433
law 46435
subst 46434 3784 1071 3785 46436
= 46419 10193
refl 46419
law 46439
subst 46438 45674 1090 45689 46440
subst 46420 46433 46421 46437 46441
subst 46420 46421 1094 46432 46442
spec 45697 57 45698
subst 46418 46419 1094 46443 46444
subst 6319 1088 1088 6327 6332
subst 46418 1096 1094 46445 46446
mp 1097 46417 46447
intro 46448
= 1092 0
+ 21201 7178
= 46451 0
= 46451 7188
refl 46451
law 46454
subst 46453 21201 1093 21215 46455
subst 46452 45560 1094 45564 46456
subst 46452 1094 1094 29966 46457
spec 31773 1 31774
subst 46450 46451 1094 46458 46459
= 1092 10175
subst 46461 1091 1091 8979 46425
subst 46450 1092 1092 46426 46462
subst 46450 1092 1094 46460 46463
mp 1095 46449 46464
intro 46465
= 1087 0
+ 1085 7061
= 46468 0
+ 46334 6652
= 46470 0
= 46470 6827
refl 46470
law 46473
subst 46472 46334 1084 46341 46474
subst 46471 42132 1088 42136 46475
subst 46471 1088 1088 42131 46476
+ 1085 7573
+ 46334 5
= 46478 46479
spec 46353 1 46354
spec 46480 57 46481
subst 46469 46470 1088 46477 46482
subst 6321 57 7061 7126 6323
= 1087 1046
subst 46485 1085 1085 4550 6323
subst 46467 1087 46468 46484 46486
subst 46467 46468 1088 46483 46487
mp 1089 46466 46488
intro 46489
= 1083 0
+ 46235 7605
= 46492 0
subst 4523 1084 1085 46246 4550
subst 4515 4516 4516 4522 46494
subst 4515 4516 1085 4517 46495
+ 1084 7605
= 46497 9498
refl 46497
law 46499
subst 46498 7605 1 7624 46500
= 46492 7628
refl 46492
law 46503
subst 46502 46235 1084 46261 46504
subst 46493 46497 1085 46501 46505
subst 46493 1085 1085 46496 46506
spec 46269 1 46270
subst 46491 46492 1085 46507 46508
subst 4525 1071 1071 4535 4540
subst 46491 1083 1085 46509 46510
mp 1086 46490 46511
intro 46512
+ 1052 8
* 118 46514
= 46515 0
+ 37098 36642
+ 36635 154
= 0 46518
= 46518 0
+ 36642 37098
+ 36652 45883
= 46522 0
+ 37098 36641
+ 36641 46524
+ 45883 0
+ 36651 46526
+ 45883 36678
= 46527 46528
spec 36686 37098 36687
spec 46529 36641 46530
+ 36641 37098
+ 36641 46532
+ 36651 45883
+ 36651 46534
= 46535 36678
spec 36696 37098 36697
refl 46533
law 46538
subst 46536 46532 46524 46537 46539
spec 36704 37098 36710
subst 46523 46533 46525 46540 46541
subst 46523 46525 46517 46531 46542
+ 36642 76
+ 36652 154
= 46545 36702
spec 36817 0 36818
refl 46544
law 46548
subst 46546 76 37098 46547 46549
+ 0 154
= 46518 46551
refl 1078
law 46553
subst 46552 1077 36642 36934 46554
subst 46520 46544 46521 46550 46555
subst 46520 46521 46517 46543 46556
subst 46519 1078 46517 46557 46554
+ 0 3426
* 20 46559
+ 8 36958
* 118 46561
= 46562 0
+ 76 36988
+ 154 36991
= 46565 0
+ 37098 36988
+ 45883 36991
= 46568 46526
refl 46567
law 46570
subst 46569 36988 36642 37025 46571
= 46565 37029
refl 46564
law 46574
subst 46573 76 37098 46547 46575
subst 46566 46567 46517 46572 46576
* 118 11
+ 154 340
= 46578 46579
spec 37021 0 37022
spec 46580 3426 46581
subst 46563 46564 46517 46577 46582
= 46515 340
= 46514 0
+ 36958 8
= 46586 0
+ 8 16
spec 37054 0 37055
spec 35 8 46589
+ 20 21
= 46591 28
spec 37061 0 37062
refl 3446
law 46594
subst 46592 11 16 46593 46595
spec 37069 0 37073
subst 46587 3446 46588 46596 46597
subst 46587 46588 46559 46590 46598
= 46514 16
refl 1075
law 46601
subst 46600 1074 3426 37103 46602
subst 46585 3445 46559 46599 46603
refl 1076
law 46605
subst 46584 1075 46559 46604 46606
subst 46516 46560 46517 46583 46607
subst 46516 46517 1078 46558 46608
gen 46609
gen 46610
gen 46611
mp 1082 46513 46612
intro 46613
mp 1073 46614 43632
intro 46615
+ 7061 7061
= 46617 0
* 1049 7178
+ 46619 1069
= 46620 0
+ 7060 1049
= 46622 0
+ 42037 1
= 46624 0
subst 43624 1071 1071 4535 4535
= 1071 6799
subst 46627 1 1 3709 4535
= 46624 2
refl 46624
law 46630
subst 46629 42037 1070 42069 46631
subst 46625 1071 1071 46628 46632
subst 46625 1071 1071 46626 46633
spec 1067 1 3284
subst 46623 46624 1071 46634 46635
+ 7060 1069
= 46637 7573
refl 46637
law 46639
subst 46638 1069 1049 6898 46640
= 46620 6902
= 46619 1063
spec 6 1 3284
refl 46619
law 46645
subst 46643 7178 1 46644 46646
refl 46620
law 46648
subst 46642 46619 7060 46647 46649
subst 46621 46637 46622 46641 46650
subst 46621 46622 1071 46636 46651
+ 7061 7573
+ 46619 222
= 46653 46654
+ 7088 7573
+ 46619 11
= 46656 46657
all 46658
spec 7099 1 7100
spec 46659 57 46660
spec 46655 57 46661
subst 46618 46620 1071 46652 46662
+ 7061 57
= 46664 7105
refl 46664
law 46666
subst 46665 57 7061 7126 46667
subst 43882 57 7061 7126 3499
subst 3486 46664 46617 46668 46669
subst 3486 46617 1071 46663 46670
mp 1072 46616 46671
intro 46672
+ 1074 1049
= 46674 0
* 1049 3437
+ 46676 1
= 0 46677
= 46677 0
+ 38646 1
add0 38646
law 46681
= 46677 2
= 46676 0
* 1069 1046
* 1069 3437
= 46686 3455
refl 46685
law 46688
subst 46687 1046 222 3441 46689
* 0 3437
= 46676 46691
refl 1065
law 46693
subst 46692 1049 1069 3500 46694
subst 46684 46685 38673 46690 46695
subst 46684 38673 38646 38731 46696
refl 1066
law 46698
subst 46683 1065 38646 46697 46699
subst 46679 46680 38646 46682 46700
subst 46678 1066 38646 46701 46699
+ 1530 1069
+ 3426 1069
= 46704 0
+ 0 38818
+ 57 3475
+ 8 46707
= 46708 0
spec 3432 222 3434
subst 46709 38685 38646 38690 46710
+ 0 6902
+ 8 1069
+ 8 46713
= 46714 11
= 46713 0
+ 57 1046
+ 57 3437
= 46718 222
refl 46717
law 46720
subst 46719 1046 222 3441 46721
spec 3432 57 3434
subst 46716 46717 38818 46722 46723
refl 46712
law 46725
subst 46715 6902 38818 46724 46726
spec 3447 1069 3449
subst 46705 46712 46706 46727 46728
subst 46705 46706 38646 46711 46729
+ 1530 1049
+ 3426 1049
= 46732 3445
refl 46731
law 46734
subst 46733 1049 1069 3500 46735
+ 0 1049
= 46674 46737
refl 1064
law 46739
subst 46738 1063 1530 3504 46740
subst 46675 46731 46703 46736 46741
subst 46675 46703 38646 46730 46742
subst 46675 38646 1066 46702 46743
gen 46744
mp 1068 46673 46745
intro 46746
+ 3330 20
+ 46748 1051
= 46749 0
+ 118 118
+ 20 46751
+ 20 46752
+ 8 46753
+ 0 46754
+ 133 118
* 1049 46756
+ 46757 21
= 0 46758
= 46758 0
+ 46753 16
+ 133 133
+ 118 46762
+ 118 46763
+ 46764 269
= 46765 0
+ 8 46752
+ 0 46767
+ 20 46768
+ 20 46763
+ 8 46770
+ 118 46771
= 46772 0
+ 20 46767
+ 0 46774
+ 118 46770
+ 8 46776
= 46777 11
+ 118 28
+ 20 119
= 46779 46780
spec 36982 8 36983
spec 46781 46752 46782
refl 46775
law 46784
subst 46778 46774 46754 46783 46785
spec 36982 0 36983
spec 37053 46767 46787
subst 46773 46775 46755 46786 46788
+ 46752 16
+ 20 46790
+ 46763 269
+ 118 46792
= 46793 119
= 46792 0
+ 8 46751
+ 0 46796
+ 20 46797
+ 20 46762
+ 8 46799
+ 118 46800
= 46801 0
+ 20 46796
+ 0 46803
+ 118 46799
+ 8 46805
= 46806 11
spec 46781 46751 46782
refl 46804
law 46809
subst 46807 46803 46767 46808 46810
spec 37053 46796 46787
subst 46802 46804 46768 46811 46812
+ 46751 16
+ 20 46814
+ 46762 269
+ 118 46816
= 46817 119
= 46816 0
+ 8 118
+ 0 46820
+ 118 46821
+ 20 133
+ 8 46823
+ 133 46824
= 46825 0
+ 118 46820
+ 0 46827
+ 133 46823
+ 8 46829
= 46830 11
+ 133 28
+ 20 134
= 46832 46833
+ 261 11
+ 8 4389
= 46835 46836
all 46837
spec 37 118 3284
spec 46838 8 46839
spec 46834 118 46840
refl 46828
law 46842
subst 46831 46827 46796 46841 46843
spec 46838 0 46839
spec 36981 46820 46845
subst 46826 46828 46797 46844 46846
+ 118 16
+ 118 46848
+ 133 269
+ 133 46850
= 46851 134
= 46850 0
+ 0 141
+ 8 139
= 46855 11
spec 46064 8 46065
refl 46854
law 46858
subst 46856 141 46820 46857 46859
spec 36981 8 46845
subst 46853 46854 46821 46860 46861
refl 46849
law 46863
subst 46852 46848 46821 46862 46864
+ 46762 0
+ 133 134
= 46866 46867
+ 561 0
= 46869 46835
all 46870
spec 26 118 3284
spec 46871 118 46872
spec 46868 16 46873
subst 46819 46849 46822 46865 46874
subst 46819 46822 46797 46847 46875
refl 46815
law 46877
subst 46818 46814 46797 46876 46878
+ 46763 0
+ 118 46866
= 46880 46881
+ 5644 0
= 46883 36979
all 46884
spec 26 20 3284
spec 46885 46751 46886
spec 46882 16 46887
subst 46795 46815 46798 46879 46888
subst 46795 46798 46768 46813 46889
refl 46791
law 46891
subst 46794 46790 46768 46890 46892
+ 46764 0
+ 118 46880
= 46894 46895
spec 46885 46752 46886
spec 46896 16 46897
subst 46766 46791 46769 46893 46898
subst 46766 46769 46755 46789 46899
+ 46753 11
+ 46764 21
= 46902 46894
refl 46901
law 46904
subst 46903 11 16 46593 46905
+ 0 21
= 46758 46907
= 46757 0
+ 20 118
* 1069 46910
* 1069 922
= 46912 0
+ 46910 46910
+ 922 922
= 46915 0
+ 118 46910
+ 20 46917
+ 133 922
+ 118 46919
= 46920 119
+ 133 119
+ 118 134
= 46922 46923
spec 46838 20 46839
spec 46924 118 46925
refl 46918
law 46927
subst 46921 46917 46752 46926 46928
+ 922 0
= 46930 46923
spec 46885 118 46886
spec 46931 46910 46932
subst 46916 46918 46753 46929 46933
* 57 46910
+ 46935 46935
* 57 922
+ 46937 46937
= 46938 0
+ 46910 46935
+ 922 46937
= 46941 46930
= 46937 0
+ 37081 44930
+ 44930 1235
= 46945 0
+ 20 44930
+ 118 1235
= 46948 119
spec 62 118 3284
refl 46947
law 46951
subst 46949 44930 118 46950 46952
= 46945 45029
spec 62 20 3284
refl 46944
law 46956
subst 46954 37081 20 46955 46957
subst 46946 46947 46910 46953 46958
* 57 119
+ 44930 61
= 46960 46961
spec 36792 20 36793
spec 46962 118 46963
subst 46943 46944 46910 46959 46964
refl 46940
law 46966
subst 46942 46935 46910 46965 46967
+ 0 46937
= 46938 46969
refl 46936
law 46971
subst 46970 46935 46910 46965 46972
subst 46939 46940 46914 46968 46973
spec 3474 46910 3481
subst 46913 46936 46914 46974 46975
subst 46913 46914 46753 46934 46976
* 1069 1055
* 1069 46756
= 46979 3455
spec 46064 20 46065
refl 46978
law 46982
subst 46980 1055 46910 46981 46983
* 0 46756
= 46757 46985
refl 1056
law 46987
subst 46986 1049 1069 3500 46988
subst 46909 46978 46911 46984 46989
subst 46909 46911 46753 46977 46990
refl 1057
law 46992
subst 46908 1056 46753 46991 46993
subst 46760 46901 46761 46906 46994
subst 46760 46761 46755 46900 46995
subst 46759 1057 46755 46996 46993
+ 0 36958
+ 46796 46998
+ 46799 46796
= 47000 0
+ 0 46753
+ 8 47002
spec 35 46753 46589
+ 46751 46998
+ 8 47005
+ 46762 46796
+ 20 47007
= 47008 28
= 47007 0
+ 20 46910
+ 0 47011
+ 118 47012
+ 118 922
+ 8 47014
+ 133 47015
= 47016 0
+ 118 47011
+ 0 47018
+ 133 47014
+ 8 47020
= 47021 11
= 47020 0
spec 46924 46910 46925
subst 47023 46918 46753 46929 47024
refl 47019
law 47026
subst 47022 47018 46753 47025 47027
spec 36981 47011 46845
subst 47017 47019 47002 47028 47029
+ 118 46998
+ 118 47031
+ 133 46796
+ 133 47033
= 47034 134
= 47033 0
+ 118 36958
+ 0 47037
+ 133 46751
+ 8 47039
= 47040 11
= 47039 0
+ 20 1055
+ 118 46756
= 47044 119
refl 47043
law 47046
subst 47045 1055 46910 46981 47047
spec 46924 20 46925
subst 47042 47043 47011 47048 47049
refl 47038
law 47051
subst 47041 47037 47011 47050 47052
spec 36981 36958 46845
subst 47036 47038 47012 47053 47054
refl 47032
law 47056
subst 47035 47031 47012 47055 47057
spec 46868 46998 46873
subst 47010 47032 47013 47058 47059
subst 47010 47013 47002 47030 47060
refl 47006
law 47062
subst 47009 47005 47002 47061 47063
+ 46799 0
+ 20 46866
= 47065 47066
spec 37071 46751 37072
spec 47067 46998 47068
subst 47001 47006 47003 47064 47069
subst 47001 47003 46755 47004 47070
+ 46796 1053
+ 46799 1051
= 47073 47065
= 1051 0
+ 46751 8
= 47076 0
+ 20 45
spec 37053 20 46787
+ 118 141
= 47080 119
spec 36970 0 36971
refl 37068
law 47083
subst 47081 28 45 47082 47084
+ 46751 0
+ 118 119
= 47086 47087
spec 46885 20 46886
spec 47088 0 47089
subst 47077 37068 47078 47085 47090
subst 47077 47078 46998 47079 47091
= 1051 16
= 1050 0
* 1069 118
= 47095 0
+ 44930 44930
= 47097 0
+ 118 44930
= 47099 119
refl 37084
law 47101
subst 47100 37081 20 46955 47102
+ 0 44930
= 47097 47104
refl 37082
law 47106
subst 47105 37081 20 46955 47107
subst 47098 37084 36958 47103 47108
spec 3474 20 3481
subst 47096 37082 36958 47109 47110
= 1050 36816
refl 1052
law 47113
subst 47112 1049 1069 3500 47114
subst 47094 37079 36958 47111 47115
refl 1053
law 47117
subst 47093 1052 36958 47116 47118
subst 47075 37067 46998 47092 47119
refl 47072
law 47121
subst 47074 1053 46998 47120 47122
+ 0 1051
= 46749 47124
= 46748 0
+ 46762 20
= 47127 0
+ 133 139
= 47129 134
refl 47080
law 47131
subst 47130 141 46820 46857 47132
spec 46868 8 46873
subst 47128 47080 46827 47133 47134
subst 47128 46827 46796 46841 47135
= 46748 45
= 3330 0
* 1069 133
= 47139 0
+ 1235 1235
= 47141 0
+ 133 1235
= 47143 134
refl 47099
law 47145
subst 47144 44930 118 46950 47146
= 47141 45029
refl 47097
law 47149
subst 47148 44930 118 46950 47150
subst 47142 47099 46751 47147 47151
spec 3474 118 3481
subst 47140 47097 46751 47152 47153
= 3330 45895
refl 1050
law 47156
subst 47155 1049 1069 3500 47157
subst 47138 47095 46751 47154 47158
refl 1051
law 47160
subst 47137 1050 46751 47159 47161
subst 47126 47076 46796 47136 47162
refl 1054
law 47164
subst 47125 1051 46796 47163 47165
subst 46750 47072 46999 47123 47166
subst 46750 46999 46755 47071 47167
subst 46750 46755 1057 46997 47168
gen 47169
gen 47170
gen 47171
gen 47172
mp 1062 46747 47173
intro 47174
subst 3519 1046 222 3441 3534
subst 3518 222 1046 47176 3536
gen 47177
mp 1048 47175 47178
intro 47179
imp 986 95
all 47181
spec 957 0 3284
spec 956 0 47183
= 751 776
imp 47185 95
all 47186
imp 47187 95
= 340 776
imp 47189 95
all 47190
imp 47191 95
imp 47192 95
imp 579 47193
imp 47194 95
imp 47195 1014
imp 47195 95
imp 47197 1017
imp 47198 95
imp 47196 47199
imp 47200 95
imp 1006 47201
imp 555 47202
imp 47188 47203
all 47204
all 47205
all 47206
* 649 8
s 47208
= 751 47209
imp 47210 95
all 47211
imp 47212 95
* 0 47209
+ 47214 118
= 20 47215
imp 47216 95
all 47217
imp 47218 95
imp 47219 95
imp 47213 47220
imp 47221 95
imp 47222 95
imp 47207 47223
imp 47224 95
imp 47225 95
imp 237 47226
imp 47227 95
imp 47228 95
all 47229
imp 47230 95
imp 47231 95
all 47232
imp 47233 95
imp 47234 95
all 47235
imp 47236 95
spec 47235 0 3284
= 175 605
imp 47239 95
all 47240
imp 47241 95
imp 47242 857
all 47243
all 47244
imp 47245 47223
imp 47246 95
imp 47247 95
imp 237 47248
imp 47249 95
imp 47250 95
all 47251
imp 47252 95
imp 47253 95
all 47254
imp 47255 95
imp 47256 47234
spec 1040 8 3284
spec 47257 0 47258
mp 986 47259 3284
mp 1038 47238 47260
intro 47261
mp 47237 3284 47262
intro 47263
gen 47264
mp 47182 47184 47265
intro 47266
dne 47267
gen 47268
mp 1045 47180 47269
intro 47270
= 648 47209
imp 47272 95
all 47273
imp 47274 95
+ 47214 133
= 20 47276
imp 47277 95
all 47278
imp 47279 95
imp 47280 95
imp 47275 47281
imp 47282 95
imp 47283 95
imp 47207 47284
imp 47285 95
imp 47286 95
imp 237 47287
imp 47288 95
imp 47289 95
all 47290
imp 47291 95
imp 47292 95
all 47293
imp 47294 95
= 751 809
imp 47296 95
all 47297
imp 47298 95
= 340 809
imp 47300 95
all 47301
imp 47302 95
imp 47303 95
imp 579 47304
imp 47305 95
imp 47306 1014
imp 47306 95
imp 47308 1017
imp 47309 95
imp 47307 47310
imp 47311 95
imp 1006 47312
imp 555 47313
imp 47299 47314
all 47315
all 47316
all 47317
* 881 8
s 47319
= 44502 47320
imp 47321 95
all 47322
imp 47323 95
* 0 47320
+ 47325 261
= 20 47326
imp 47327 95
all 47328
imp 47329 95
imp 47330 95
imp 47324 47331
imp 47332 95
imp 47333 95
imp 47318 47334
imp 47335 95
imp 47336 95
imp 237 47337
imp 47338 95
imp 47339 95
all 47340
imp 47341 95
imp 47342 95
all 47343
imp 47344 95
= 118 230
imp 47346 95
all 47347
imp 47348 95
imp 47349 95
imp 228 47350
imp 47351 95
= 598 548
imp 47353 95
all 47354
imp 47355 95
imp 47356 95
imp 546 47357
imp 47358 95
= 598 999
imp 47360 95
all 47361
imp 47362 95
imp 47363 95
imp 997 47364
imp 47365 95
imp 47366 47201
imp 47359 47367
imp 47188 47368
all 47369
all 47370
all 47371
= 118 47276
imp 47373 95
all 47374
imp 47375 95
imp 47376 95
imp 47275 47377
imp 47378 95
imp 47379 95
imp 47372 47380
imp 47381 95
imp 47382 95
imp 47352 47383
imp 47384 95
imp 47385 95
all 47386
imp 47387 95
spec 47343 8 3284
spec 47386 0 3284
s 46910
+ 47391 0
= 47392 993
imp 47393 95
all 47394
imp 47395 95
+ 998 46910
= 261 47397
imp 47398 95
all 47399
imp 47400 95
imp 47401 95
imp 47396 47402
imp 47403 95
imp 1013 47404
= 175 993
imp 47406 95
all 47407
imp 47408 95
+ 998 20
= 261 47410
imp 47411 95
all 47412
imp 47413 95
imp 47414 95
imp 47409 47415
imp 47416 95
imp 1016 47417
imp 47418 95
imp 47405 47419
imp 47420 95
imp 44105 110
imp 44783 47422
imp 44807 110
imp 44617 47424
all 47425
spec 44230 174 44244
spec 47426 0 47427
spec 47423 269 47428
mp 1006 47429 3284
mp 47405 3284 3284
intro 47431
intro 47432
mp 47420 3284 47433
intro 47434
dne 47435
mp 1013 47436 3284
mp 47404 47430 47437
intro 47438
mp 1015 3284 47439
spec 47423 8 47428
mp 1006 47441 3284
mp 47418 3284 3284
intro 47443
intro 47444
mp 47420 3284 47445
intro 47446
dne 47447
mp 1016 47448 3284
mp 47417 47442 47449
intro 47450
mp 1018 47440 47451
intro 47452
intro 47453
= 648 776
imp 47455 95
all 47456
imp 47457 95
= 37018 776
imp 47459 95
all 47460
imp 47461 95
imp 47462 95
imp 446 47463
imp 47464 95
+ 8 133
s 47466
+ 47467 0
= 47468 44092
imp 47469 95
all 47470
imp 47471 95
+ 44097 47466
= 598 47473
imp 47474 95
all 47475
imp 47476 95
imp 47477 95
imp 47472 47478
imp 47479 95
imp 47465 47480
imp 47465 95
imp 47482 44105
imp 47483 95
imp 47481 47484
imp 47485 95
imp 1316 47486
imp 47458 47487
= 175 809
imp 47489 95
all 47490
imp 47491 95
= 76 809
imp 47493 95
all 47494
imp 47495 95
imp 47496 95
imp 260 47497
imp 47498 95
* 272 598
s 47500
= 271 47501
imp 47502 95
all 47503
imp 47504 95
* 0 47501
+ 47506 269
= 605 47507
imp 47508 95
all 47509
imp 47510 95
imp 47511 95
imp 47505 47512
imp 47513 95
imp 47499 47514
imp 47499 95
= 10 47501
imp 47517 95
all 47518
imp 47519 95
+ 47506 8
= 605 47521
imp 47522 95
all 47523
imp 47524 95
imp 47525 95
imp 47520 47526
imp 47527 95
imp 47516 47528
imp 47529 95
imp 47515 47530
imp 47531 95
imp 614 47532
imp 47492 47533
all 47534
spec 47535 20 3284
spec 47488 8 47536
mp 990 47537 3284
mp 555 47538 3284
mp 47421 47454 47539
intro 47540
intro 47541
intro 47542
gen 47543
gen 47544
gen 47545
mp 1027 3284 47546
mp 765 47547 3284
intro 47548
mp 1029 5285 47549
intro 47550
mp 1032 47390 47551
intro 47552
mp 47388 47389 47553
intro 47554
intro 47555
mp 765 3284 3284
intro 47557
intro 47558
mp 976 3284 47559
intro 47560
dne 47561
mp 765 47556 47562
intro 47563
mp 975 3284 3284
intro 47565
intro 47566
mp 976 3284 47567
intro 47568
dne 47569
mp 975 47564 47570
intro 47571
mp 977 3284 3284
intro 47573
intro 47574
mp 979 3284 47575
intro 47576
dne 47577
mp 977 47572 47578
intro 47579
mp 979 3284 5287
intro 47581
dne 47582
mp 237 47580 47583
intro 47584
mp 980 47585 3284
mp 47345 3284 47586
intro 47587
gen 47588
mp 982 3284 47589
intro 47590
dne 47591
mp 47295 3284 47592
intro 47593
gen 47594
mp 985 3284 47595
intro 47596
dne 47597
intro 47598
gen 47599
gen 47600
mp 1041 47271 47601
intro 47602
imp 916 95
all 47604
imp 47605 95
imp 956 47606
all 47607
imp 241 972
all 47609
all 47610
= 751 224
imp 47612 95
all 47613
imp 47614 95
+ 229 118
= 20 47616
imp 47617 95
all 47618
imp 47619 95
imp 47620 95
imp 47615 47621
imp 47622 95
imp 47623 95
imp 47611 47624
imp 47625 95
imp 47626 95
imp 237 47627
imp 47628 95
imp 47629 95
all 47630
imp 47631 95
imp 47632 95
all 47633
imp 47634 95
imp 47635 95
all 47636
imp 47637 95
ind 956
spec 47636 1 3284
spec 321 0 3284
mp 321 47640 47641
intro 47642
mp 47638 47639 47643
= 175 37574
imp 47645 95
all 47646
imp 47647 95
= 76 776
imp 47649 95
all 47650
imp 47651 95
imp 47652 95
imp 260 47653
imp 47654 95
imp 47655 287
imp 47655 95
imp 47657 301
imp 47658 95
imp 47656 47659
imp 47660 95
imp 256 47661
imp 47648 47662
all 47663
all 47664
* 44602 8
s 47666
= 751 47667
imp 47668 95
all 47669
imp 47670 95
* 0 47667
+ 47672 118
= 20 47673
imp 47674 95
all 47675
imp 47676 95
imp 47677 95
imp 47671 47678
imp 47679 95
imp 47680 95
imp 47665 47681
imp 47682 95
imp 47683 95
imp 237 47684
imp 47685 95
imp 47686 95
all 47687
imp 47688 95
imp 47689 95
all 47690
imp 47691 95
imp 47692 95
all 47693
imp 47694 95
spec 47693 0 3284
imp 47242 47662
all 47697
all 47698
imp 47699 47223
imp 47700 95
imp 47701 95
imp 237 47702
imp 47703 95
imp 47704 95
all 47705
imp 47706 95
imp 47707 95
all 47708
imp 47709 95
= 340 133
imp 47711 95
all 47712
imp 47713 95
imp 47714 95
imp 579 47715
imp 47716 95
imp 47717 95
imp 47718 47692
imp 47710 47719
imp 47499 287
imp 47516 301
imp 47722 95
imp 47721 47723
imp 47724 95
imp 256 47725
imp 769 47726
all 47727
all 47728
imp 47729 861
imp 47730 95
imp 47731 95
imp 237 47732
imp 47733 95
imp 47734 95
all 47735
imp 47736 95
imp 47737 95
all 47738
imp 47739 95
imp 885 47726
all 47741
all 47742
imp 47743 905
imp 47744 95
imp 47745 95
imp 237 47746
imp 47747 95
imp 47748 95
all 47749
imp 47750 95
imp 47751 95
all 47752
imp 47753 95
imp 289 47754
imp 47740 47755
all 47756
spec 920 20 3284
spec 47757 8 47758
spec 47720 0 47759
mp 872 47760 3284
mp 880 47761 3284
mp 916 47696 47762
intro 47763
mp 47695 3284 47764
intro 47765
spec 47693 16 3284
+ 118 261
s 47768
+ 47769 0
= 47770 47667
imp 47771 95
all 47772
imp 47773 95
+ 47672 47768
= 20 47775
imp 47776 95
all 47777
imp 47778 95
imp 47779 95
imp 47774 47780
imp 47781 95
imp 47782 95
imp 47665 47783
imp 47784 95
imp 47785 95
imp 237 47786
imp 47787 95
imp 47788 95
all 47789
imp 47790 95
imp 47791 95
all 47792
imp 47793 95
imp 47717 47794
imp 47710 47795
imp 47743 937
imp 47797 95
imp 47798 95
imp 237 47799
imp 47800 95
imp 47801 95
all 47802
imp 47803 95
imp 47804 95
all 47805
imp 47806 95
imp 268 47807
imp 47740 47808
all 47809
spec 952 20 3284
spec 47810 8 47811
spec 47796 0 47812
mp 872 47813 3284
mp 879 47814 3284
mp 948 47767 47815
intro 47816
mp 47695 3284 47817
intro 47818
mp 880 47766 47819
intro 47820
dne 47821
mp 47695 3284 47822
intro 47823
gen 47824
mp 955 3284 47825
intro 47826
dne 47827
intro 47828
gen 47829
mp 47608 47644 47830
gen 47831
mp 958 47603 47832
intro 47833
+ 133 261
s 47835
+ 47836 0
= 47837 47667
imp 47838 95
all 47839
imp 47840 95
+ 47672 47835
= 20 47842
imp 47843 95
all 47844
imp 47845 95
imp 47846 95
imp 47841 47847
imp 47848 95
imp 47849 95
imp 47665 47850
imp 47851 95
imp 47852 95
imp 237 47853
imp 47854 95
imp 47855 95
all 47856
imp 47857 95
imp 47858 95
all 47859
imp 47860 95
= 175 44477
imp 47862 95
all 47863
imp 47864 95
imp 47865 47726
all 47866
all 47867
+ 261 598
s 47869
+ 47870 0
* 44634 8
s 47872
= 47871 47873
imp 47874 95
all 47875
imp 47876 95
* 0 47873
+ 47878 47869
= 20 47879
imp 47880 95
all 47881
imp 47882 95
imp 47883 95
imp 47877 47884
imp 47885 95
imp 47886 95
imp 47868 47887
imp 47888 95
imp 47889 95
imp 237 47890
imp 47891 95
imp 47892 95
all 47893
imp 47894 95
imp 47895 95
all 47896
imp 47897 95
imp 5388 256
imp 47865 47899
all 47900
all 47901
imp 47902 95
imp 47886 47903
imp 47904 95
imp 47905 95
all 47906
imp 47907 95
imp 47908 95
all 47909
* 44684 8
s 47911
= 751 47912
imp 47913 95
all 47914
imp 47915 95
* 0 47912
+ 47917 118
= 20 47918
imp 47919 95
all 47920
imp 47921 95
imp 47922 95
imp 47916 47923
imp 47924 95
s 809
= 175 47926
imp 47927 95
all 47928
imp 47929 95
imp 614 256
imp 47930 47931
all 47932
all 47933
imp 47934 95
imp 47925 47935
imp 47936 95
imp 47937 95
all 47938
imp 47939 95
imp 47940 95
all 47941
imp 47942 95
= 809 778
imp 47944 95
all 47945
imp 47946 95
imp 47947 95
imp 775 47948
imp 47949 95
imp 47950 256
imp 769 47951
all 47952
all 47953
imp 47954 95
imp 765 47955
imp 47956 95
imp 47957 95
all 47958
imp 47959 95
imp 47960 95
all 47961
imp 47962 95
all 47963
all 47964
spec 801 8 3284
spec 47965 0 47966
spec 799 385 47967
spec 47943 46910 47968
= 76 4154
imp 47970 95
all 47971
imp 47972 95
imp 47973 95
imp 260 47974
imp 47975 95
imp 47976 287
imp 47976 95
imp 47978 301
imp 47979 95
imp 47977 47980
imp 47981 95
imp 256 47982
imp 47930 47983
all 47984
all 47985
+ 598 605
s 47987
+ 47988 0
= 47989 47912
imp 47990 95
all 47991
imp 47992 95
+ 47917 47987
= 20 47994
imp 47995 95
all 47996
imp 47997 95
imp 47998 95
imp 47993 47999
imp 48000 95
imp 48001 95
imp 47986 48002
imp 48003 95
imp 48004 95
imp 237 48005
imp 48006 95
imp 48007 95
all 48008
imp 48009 95
imp 48010 95
all 48011
imp 48012 95
s 4154
= 175 48014
imp 48015 95
all 48016
imp 48017 95
= 76 4254
imp 48019 95
all 48020
imp 48021 95
imp 48022 95
imp 260 48023
imp 48024 95
imp 48025 287
imp 48025 95
imp 48027 301
imp 48028 95
imp 48026 48029
imp 48030 95
imp 256 48031
imp 48018 48032
all 48033
all 48034
+ 605 776
s 48036
+ 48037 0
s 44477
* 48039 8
s 48040
= 48038 48041
imp 48042 95
all 48043
imp 48044 95
* 0 48041
+ 48046 48036
= 20 48047
imp 48048 95
all 48049
imp 48050 95
imp 48051 95
imp 48045 48052
imp 48053 95
imp 48054 95
imp 48035 48055
imp 48056 95
imp 48057 95
imp 237 48058
imp 48059 95
imp 48060 95
all 48061
imp 48062 95
imp 48063 95
all 48064
imp 48065 95
= 261 280
imp 48067 95
all 48068
imp 48069 95
imp 48070 95
imp 278 48071
imp 48072 95
imp 47976 48073
= 261 294
imp 48075 95
all 48076
imp 48077 95
imp 48078 95
imp 293 48079
imp 48080 95
imp 47978 48081
imp 48082 95
imp 48074 48083
imp 48084 95
imp 4246 48085
imp 47930 48086
all 48087
all 48088
= 118 47994
imp 48090 95
all 48091
imp 48092 95
imp 48093 95
imp 47993 48094
imp 48095 95
imp 48096 95
imp 48089 48097
imp 48098 95
imp 48099 95
imp 47352 48100
imp 48101 95
imp 48102 95
all 48103
imp 48104 95
spec 48064 8 3284
spec 48103 0 3284
s 44930
= 222 48108
imp 48109 95
all 48110
imp 48111 95
* 0 48108
+ 48113 1
= 133 48114
imp 48115 95
all 48116
imp 48117 95
imp 48118 95
imp 48112 48119
imp 48120 95
= 222 881
imp 48122 95
all 48123
imp 48124 95
= 222 37574
imp 48126 95
all 48127
imp 48128 95
= 10 43593
imp 48130 95
all 48131
imp 48132 95
* 0 43593
+ 48134 8
= 118 48135
imp 48136 95
all 48137
imp 48138 95
imp 48139 95
imp 48133 48140
imp 48141 95
imp 44135 48142
imp 48129 48143
spec 47901 1 3284
spec 48144 1 48145
spec 326 261 3284
mp 48125 48146 48147
mp 48121 48148 3284
mp 237 3284 48149
= 8 605
imp 48151 95
= 175 776
imp 48153 95
all 48154
imp 48155 95
* 272 261
s 48157
= 271 48158
imp 48159 95
all 48160
imp 48161 95
* 0 48158
+ 48163 269
= 598 48164
imp 48165 95
all 48166
imp 48167 95
imp 48168 95
imp 48162 48169
imp 48170 95
imp 47499 48171
= 10 48158
imp 48173 95
all 48174
imp 48175 95
+ 48163 8
= 598 48177
imp 48178 95
all 48179
imp 48180 95
imp 48181 95
imp 48176 48182
imp 48183 95
imp 47516 48184
imp 48185 95
imp 48172 48186
imp 48187 95
+ 272 0
= 48189 44477
imp 48190 95
all 48191
imp 48192 95
+ 991 0
= 48194 47926
imp 48195 95
all 48196
imp 48197 95
imp 4641 1006
imp 48198 48199
imp 785 5388
imp 48018 48201
all 48202
spec 48203 9 3284
spec 48200 16 48204
= 48194 9
imp 48206 95
all 48207
imp 48208 95
imp 3410 48209
spec 181 9 3284
spec 48210 605 48211
mp 48156 48212 3284
mp 48193 48205 48213
mp 48172 3284 3284
intro 48215
intro 48216
mp 48187 3284 48217
intro 48218
dne 48219
mp 47499 48220 3284
mp 48171 48214 48221
intro 48222
mp 47721 3284 48223
spec 48200 0 48204
mp 48193 48225 48213
mp 48185 3284 3284
intro 48227
intro 48228
mp 48187 3284 48229
intro 48230
dne 48231
mp 47516 48232 3284
mp 48184 48226 48233
intro 48234
mp 47722 48224 48235
intro 48236
intro 48237
= 10 4613
imp 48239 95
all 48240
imp 48241 95
+ 4618 8
= 605 48243
imp 48244 95
all 48245
imp 48246 95
imp 48247 95
imp 48242 48248
imp 48249 95
= 340 4154
imp 48251 95
all 48252
imp 48253 95
imp 48254 95
imp 579 48255
imp 48256 95
s 46820
+ 48258 0
= 48259 4628
imp 48260 95
all 48261
imp 48262 95
+ 4633 46820
= 605 48264
imp 48265 95
all 48266
imp 48267 95
imp 48268 95
imp 48263 48269
imp 48270 95
imp 48257 48271
imp 48257 95
imp 48273 4641
imp 48274 95
imp 48272 48275
imp 48276 95
imp 48250 48277
imp 47299 48278
= 175 4154
imp 48280 95
all 48281
imp 48282 95
* 272 605
s 48284
= 271 48285
imp 48286 95
all 48287
imp 48288 95
* 0 48285
+ 48290 269
= 776 48291
imp 48292 95
all 48293
imp 48294 95
imp 48295 95
imp 48289 48296
imp 48297 95
imp 48025 48298
= 10 48285
imp 48300 95
all 48301
imp 48302 95
+ 48290 8
= 776 48304
imp 48305 95
all 48306
imp 48307 95
imp 48308 95
imp 48303 48309
imp 48310 95
imp 48027 48311
imp 48312 95
imp 48299 48313
imp 48314 95
imp 785 48315
imp 48283 48316
all 48317
spec 48318 8 3284
spec 48279 0 48319
mp 48156 48320 3284
all 48203
s 4254
= 175 48323
imp 48324 95
all 48325
imp 48326 95
imp 48327 819
all 48328
all 48329
= 751 47926
imp 48331 95
all 48332
imp 48333 95
imp 710 48250
imp 48334 48335
imp 48330 48336
s 5839
= 175 48338
imp 48339 95
all 48340
imp 48341 95
* 174 809
s 48343
= 10 48344
imp 48345 95
all 48346
imp 48347 95
* 0 48344
+ 48349 8
= 4154 48350
imp 48351 95
all 48352
imp 48353 95
imp 48354 95
imp 48348 48355
imp 48356 95
imp 48357 785
imp 48342 48358
all 48359
all 48360
imp 5388 785
imp 48018 48362
imp 48361 48363
all 48364
* 174 4154
s 48366
= 10 48367
imp 48368 95
all 48369
imp 48370 95
* 0 48367
+ 48372 8
= 4254 48373
imp 48374 95
all 48375
imp 48376 95
imp 48377 95
imp 48371 48378
imp 48379 95
imp 48380 818
imp 597 48381
all 48382
all 48383
imp 614 818
imp 826 48385
imp 48384 48386
all 48387
all 48388
* 174 4254
s 48390
= 10 48391
imp 48392 95
all 48393
imp 48394 95
* 0 48391
+ 48396 8
= 5839 48397
imp 48398 95
all 48399
imp 48400 95
imp 48401 95
imp 48395 48402
imp 48403 95
= 4154 607
imp 48405 95
all 48406
imp 48407 95
imp 48408 95
imp 604 48409
imp 48410 95
imp 48404 48411
imp 597 48412
all 48413
all 48414
= 776 729
imp 48416 95
all 48417
imp 48418 95
imp 48419 95
imp 727 48420
imp 48421 95
imp 48422 48357
imp 826 48423
imp 48415 48424
all 48425
all 48426
all 48427
* 174 5839
s 48429
= 10 48430
imp 48431 95
all 48432
imp 48433 95
v n13
* 0 48430
+ 48436 8
= 48435 48437
imp 48438 95
all 48439
imp 48440 95
imp 48441 95
imp 48434 48442
imp 48443 95
imp 48444 614
imp 597 48445
all 48446
all 48447
imp 833 48380
imp 826 48449
imp 48448 48450
all 48451
all 48452
all 48453
all 48454
v n14
= 48456 811
imp 48457 95
all 48458
imp 48459 95
imp 48460 95
imp 808 48461
imp 48462 95
imp 48463 614
imp 597 48464
all 48465
all 48466
= 5839 607
imp 48468 95
all 48469
imp 48470 95
imp 48471 95
imp 604 48472
imp 48473 95
imp 833 48474
imp 826 48475
imp 48467 48476
all 48477
all 48478
all 48479
all 48480
all 48481
spec 842 261 3284
spec 48482 133 48483
spec 48455 118 48484
spec 48428 20 48485
spec 48389 37574 48486
spec 48365 8 48487
spec 48337 0 48488
mp 48322 48489 3284
mp 47865 48490 3284
mp 256 48491 3284
mp 5388 48321 48492
mp 48188 48238 48493
intro 48494
= 28 776
imp 48496 95
all 48497
imp 48498 95
imp 44144 95
imp 48500 3410
imp 127 48501
spec 216 8 3284
spec 48502 605 48503
= 751 9
imp 48505 95
all 48506
imp 48507 95
imp 48508 127
spec 354 8 3284
spec 48509 605 48510
mp 47865 48511 3284
mp 48499 48504 48512
mp 48152 48513 3284
mp 48156 48495 48514
mp 47725 3284 48515
intro 48516
= 65 4154
imp 48518 95
all 48519
imp 48520 95
imp 48521 95
imp 331 48522
imp 48523 95
s 21
+ 48525 0
s 9
* 48527 133
s 48528
= 48526 48529
imp 48530 95
all 48531
imp 48532 95
* 0 48529
+ 48534 21
= 261 48535
imp 48536 95
all 48537
imp 48538 95
imp 48539 95
imp 48533 48540
imp 48541 95
imp 48524 48542
imp 48524 95
= 175 48529
imp 48545 95
all 48546
imp 48547 95
+ 48534 20
= 261 48549
imp 48550 95
all 48551
imp 48552 95
imp 48553 95
imp 48548 48554
imp 48555 95
imp 48544 48556
imp 48557 95
imp 48543 48558
imp 48559 95
subst 6555 8 605 3284 28810
* 809 0
= 48562 4154
imp 48563 95
all 48564
imp 48565 95
imp 48566 95
imp 5838 48567
imp 48568 95
+ 8 809
s 48570
+ 48571 0
s 47926
* 48573 133
s 48574
= 48572 48575
imp 48576 95
all 48577
imp 48578 95
* 0 48575
+ 48580 48570
= 261 48581
imp 48582 95
all 48583
imp 48584 95
imp 48585 95
imp 48579 48586
imp 48587 95
imp 48569 48588
imp 48569 95
= 10 48575
imp 48591 95
all 48592
imp 48593 95
+ 48580 8
= 261 48595
imp 48596 95
all 48597
imp 48598 95
imp 48599 95
imp 48594 48600
imp 48601 95
imp 48590 48602
imp 48603 95
imp 48589 48604
imp 48605 95
* 44477 118
s 48607
= 10 48608
imp 48609 95
all 48610
imp 48611 95
* 0 48608
+ 48613 8
= 133 48614
imp 48615 95
all 48616
imp 48617 95
imp 48618 95
imp 48612 48619
imp 48620 95
= 44667 48608
imp 48622 95
all 48623
imp 48624 95
+ 48613 605
= 133 48626
imp 48627 95
all 48628
imp 48629 95
imp 48630 95
imp 48625 48631
imp 48632 95
+ 44477 0
* 47926 133
s 48635
= 48634 48636
imp 48637 95
all 48638
imp 48639 95
* 0 48636
+ 48641 776
= 261 48642
imp 48643 95
all 48644
imp 48645 95
imp 48646 95
imp 48640 48647
imp 48648 95
= 10 48636
imp 48650 95
all 48651
imp 48652 95
+ 48641 8
= 261 48654
imp 48655 95
all 48656
imp 48657 95
imp 48658 95
imp 48653 48659
imp 48660 95
= 605 0
imp 48661 48662
imp 48649 48663
* 48014 261
s 48665
= 175 48666
imp 48667 95
all 48668
imp 48669 95
* 0 48666
+ 48671 20
= 598 48672
imp 48673 95
all 48674
imp 48675 95
imp 48676 95
imp 48670 48677
imp 48678 95
= 10 48666
imp 48680 95
all 48681
imp 48682 95
+ 48671 8
= 598 48684
imp 48685 95
all 48686
imp 48687 95
imp 48688 95
imp 48683 48689
imp 48690 95
imp 48691 110
imp 48679 48692
all 48693
imp 48250 110
imp 4626 48695
all 48696
all 48697
= 776 548
imp 48699 95
all 48700
imp 48701 95
imp 48702 95
imp 546 48703
imp 48704 95
= 776 703
imp 48706 95
all 48707
imp 48708 95
imp 48709 95
imp 702 48710
imp 48711 95
imp 48712 110
imp 48705 48713
all 48714
all 48715
all 48716
spec 716 118 3284
spec 48717 20 48718
spec 48698 605 48719
spec 48694 598 48720
spec 48664 0 48721
* 44477 261
s 48723
= 44667 48724
imp 48725 95
all 48726
imp 48727 95
* 0 48724
+ 48729 605
= 598 48730
imp 48731 95
all 48732
imp 48733 95
imp 48734 95
imp 48728 48735
imp 48736 95
= 48634 44477
imp 48738 95
all 48739
imp 48740 95
+ 47926 0
= 48742 47926
imp 48743 95
all 48744
imp 48745 95
* 47926 598
s 48747
= 10 48748
imp 48749 95
all 48750
imp 48751 95
* 0 48748
+ 48753 8
= 605 48754
imp 48755 95
all 48756
imp 48757 95
imp 48758 95
imp 48752 48759
imp 48760 95
imp 48761 48661
imp 48746 48762
spec 48203 605 3284
spec 48763 598 48764
spec 98 37574 3284
mp 48741 48765 48766
mp 48737 48767 3284
mp 48633 48722 48768
= 175 511
imp 48770 95
all 48771
imp 48772 95
* 0 511
+ 48774 20
= 261 48775
imp 48776 95
all 48777
imp 48778 95
imp 48779 95
imp 48773 48780
imp 48781 95
subst 48782 8 605 3284 3284
mp 48621 48769 48783
* 776 0
= 48785 809
imp 48786 95
all 48787
imp 48788 95
imp 48789 95
imp 4718 48790
imp 48791 95
imp 48792 95
* 48039 118
s 48794
= 44667 48795
imp 48796 95
all 48797
imp 48798 95
* 0 48795
+ 48800 605
= 133 48801
imp 48802 95
all 48803
imp 48804 95
imp 48805 95
imp 48799 48806
imp 48807 95
imp 48793 48808
= 48038 48795
imp 48810 95
all 48811
imp 48812 95
+ 48800 48036
= 133 48814
imp 48815 95
all 48816
imp 48817 95
imp 48818 95
imp 48813 48819
imp 48820 95
imp 48792 48821
intro 3284
mp 48822 3284 48823
mp 48792 3284 3284
intro 48825
dne 48826
intro 48827
mp 48809 48824 48828
intro 48829
subst 48606 598 0 48784 48830
subst 48560 605 8 48561 48831
mp 47725 3284 48832
intro 48833
mp 48152 48517 48834
intro 48835
dne 48836
intro 48837
intro 48838
gen 48839
gen 48840
mp 47868 3284 48841
mp 47886 48842 3284
intro 48843
mp 47889 48150 48844
intro 48845
mp 47892 48107 48846
intro 48847
mp 48105 48106 48848
intro 48849
intro 48850
mp 47902 3284 3284
intro 48852
intro 48853
mp 47904 3284 48854
intro 48855
dne 48856
mp 47902 48851 48857
intro 48858
mp 47886 3284 3284
intro 48860
intro 48861
mp 47904 3284 48862
intro 48863
dne 48864
mp 47886 48859 48865
intro 48866
mp 47905 48867 3284
mp 48066 3284 48868
intro 48869
gen 48870
mp 47907 3284 48871
intro 48872
dne 48873
mp 48013 3284 48874
intro 48875
gen 48876
mp 47910 47969 48877
intro 48878
dne 48879
intro 48880
mp 862 3284 47559
intro 48882
dne 48883
mp 765 48881 48884
intro 48885
mp 860 3284 3284
intro 48887
intro 48888
mp 862 3284 48889
intro 48890
dne 48891
mp 860 48886 48892
intro 48893
mp 863 3284 3284
intro 48895
intro 48896
mp 865 3284 48897
intro 48898
dne 48899
mp 863 48894 48900
intro 48901
mp 865 3284 5287
intro 48903
dne 48904
mp 237 48902 48905
intro 48906
mp 866 48907 3284
mp 47898 3284 48908
intro 48909
gen 48910
mp 868 3284 48911
intro 48912
dne 48913
mp 47861 3284 48914
intro 48915
gen 48916
mp 871 3284 48917
intro 48918
dne 48919
intro 48920
intro 48921
gen 48922
gen 48923
gen 48924
mp 953 47834 48925
intro 48926
= 648 47667
imp 48928 95
all 48929
imp 48930 95
+ 47672 133
= 20 48932
imp 48933 95
all 48934
imp 48935 95
imp 48936 95
imp 48931 48937
imp 48938 95
imp 48939 95
imp 47665 48940
imp 48941 95
imp 48942 95
imp 237 48943
imp 48944 95
imp 48945 95
all 48946
imp 48947 95
imp 48948 95
all 48949
imp 48950 95
= 44502 47873
imp 48952 95
all 48953
imp 48954 95
+ 47878 261
= 20 48956
imp 48957 95
all 48958
imp 48959 95
imp 48960 95
imp 48955 48961
imp 48962 95
imp 48963 95
imp 47868 48964
imp 48965 95
imp 48966 95
imp 237 48967
imp 48968 95
imp 48969 95
all 48970
imp 48971 95
imp 48972 95
all 48973
imp 48974 95
imp 48963 47903
imp 48976 95
imp 48977 95
all 48978
imp 48979 95
imp 48980 95
all 48981
spec 47943 20 47968
= 4318 47912
imp 48984 95
all 48985
imp 48986 95
+ 47917 598
= 20 48988
imp 48989 95
all 48990
imp 48991 95
imp 48992 95
imp 48987 48993
imp 48994 95
imp 48995 95
imp 47986 48996
imp 48997 95
imp 48998 95
imp 237 48999
imp 49000 95
imp 49001 95
all 49002
imp 49003 95
imp 49004 95
all 49005
imp 49006 95
= 44667 48041
imp 49008 95
all 49009
imp 49010 95
+ 48046 605
= 20 49012
imp 49013 95
all 49014
imp 49015 95
imp 49016 95
imp 49011 49017
imp 49018 95
imp 49019 95
imp 48035 49020
imp 49021 95
imp 49022 95
imp 237 49023
imp 49024 95
imp 49025 95
all 49026
imp 49027 95
imp 49028 95
all 49029
imp 49030 95
= 118 48988
imp 49032 95
all 49033
imp 49034 95
imp 49035 95
imp 48987 49036
imp 49037 95
imp 49038 95
imp 48089 49039
imp 49040 95
imp 49041 95
imp 47352 49042
imp 49043 95
imp 49044 95
all 49045
imp 49046 95
spec 49029 8 3284
spec 49045 0 3284
mp 48822 3284 48828
mp 48809 49050 48823
intro 49051
subst 48606 598 0 48784 49052
subst 48560 605 8 48561 49053
mp 47725 3284 49054
intro 49055
mp 48152 48517 49056
intro 49057
dne 49058
intro 49059
intro 49060
gen 49061
gen 49062
mp 47868 3284 49063
mp 48963 49064 3284
intro 49065
mp 48966 48150 49066
intro 49067
mp 48969 49049 49068
intro 49069
mp 49047 49048 49070
intro 49071
intro 49072
mp 48976 3284 48854
intro 49074
dne 49075
mp 47902 49073 49076
intro 49077
mp 48963 3284 3284
intro 49079
intro 49080
mp 48976 3284 49081
intro 49082
dne 49083
mp 48963 49078 49084
intro 49085
mp 48977 49086 3284
mp 49031 3284 49087
intro 49088
gen 49089
mp 48979 3284 49090
intro 49091
dne 49092
mp 49007 3284 49093
intro 49094
gen 49095
mp 48982 48983 49096
intro 49097
dne 49098
intro 49099
mp 765 49100 48884
intro 49101
mp 860 49102 48892
intro 49103
mp 863 49104 48900
intro 49105
mp 237 49106 48905
intro 49107
mp 866 49108 3284
mp 48975 3284 49109
intro 49110
gen 49111
mp 868 3284 49112
intro 49113
dne 49114
mp 48951 3284 49115
intro 49116
gen 49117
mp 871 3284 49118
intro 49119
dne 49120
intro 49121
intro 49122
gen 49123
gen 49124
gen 49125
mp 921 48927 49126
intro 49127
imp 44226 95
all 49129
imp 818 95
all 49131
imp 49132 95
= 4154 249
imp 49134 95
all 49135
imp 49136 95
imp 49137 95
imp 247 49138
imp 49139 95
imp 49140 95
all 49141
imp 49142 95
all 49143
spec 422 598 3284
spec 49144 261 49145
spec 49133 8 49146
= 10 470
imp 49148 95
all 49149
imp 49150 95
+ 1192 8
= 598 49152
imp 49153 95
all 49154
imp 49155 95
imp 49156 95
imp 49151 49157
imp 49158 95
= 175 4908
imp 49160 95
all 49161
imp 49162 95
+ 4913 20
= 605 49164
imp 49165 95
all 49166
imp 49167 95
imp 49168 95
imp 49163 49169
imp 49170 95
imp 4921 110
imp 49171 49172
= 175 44377
imp 49174 95
all 49175
imp 49176 95
+ 44382 20
= 776 49178
imp 49179 95
all 49180
imp 49181 95
imp 49182 95
imp 49177 49183
imp 49184 95
= 10 44377
imp 49186 95
all 49187
imp 49188 95
+ 44382 8
= 776 49190
imp 49191 95
all 49192
imp 49193 95
imp 49194 95
imp 49189 49195
imp 49196 95
imp 49197 110
imp 49185 49198
all 49199
spec 44840 20 44861
spec 49200 0 49201
spec 49173 8 49202
= 751 133
imp 49204 95
all 49205
imp 49206 95
= 648 261
imp 49208 95
all 49209
imp 49210 95
imp 6056 4921
imp 49211 49212
imp 769 48358
all 49214
spec 49215 20 3284
spec 49213 0 49216
mp 49207 49217 3284
mp 44226 49218 3284
mp 49159 49203 49219
mp 1200 49220 3284
subst 6056 0 8 49221 3284
mp 5714 3284 49222
intro 49223
gen 49224
mp 49130 49147 49225
intro 49226
dne 49227
intro 49228
intro 49229
intro 49230
gen 49231
gen 49232
gen 49233
gen 49234
gen 49235
gen 49236
gen 49237
mp 843 49128 49238
intro 49239
imp 450 370
imp 331 49241
all 49242
+ 261 20
+ 49244 0
= 49245 8
imp 49246 95
all 49247
imp 49248 95
imp 49249 95
imp 49243 49250
imp 49251 95
imp 49252 95
imp 331 49253
imp 49254 95
imp 49255 95
all 49256
+ 598 118
+ 49258 0
= 49259 8
imp 49260 95
all 49261
imp 49262 95
imp 49263 95
imp 373 49264
imp 49265 95
imp 49266 95
imp 331 49267
imp 49268 95
imp 49269 95
all 49270
imp 49271 95
spec 383 119 3284
spec 49272 8 49273
imp 818 256
imp 47242 49275
all 49276
all 49277
imp 49278 95
imp 47283 49279
imp 49280 95
imp 49281 95
all 49282
imp 49283 95
imp 49284 95
all 49285
imp 49286 95
imp 785 736
imp 769 49288
all 49289
all 49290
imp 49291 95
all 49292
= 11 261
imp 49294 95
all 49295
imp 49296 95
imp 49297 370
imp 331 49298
all 49299
imp 818 736
imp 47242 49301
all 49302
all 49303
imp 49304 95
all 49305
imp 49306 95
imp 4412 49307
imp 49300 49308
imp 331 49309
imp 48357 736
imp 597 49311
all 49312
all 49313
imp 49314 95
all 49315
imp 49316 95
imp 6134 49317
imp 373 49318
imp 331 49319
all 49320
= 44457 8
imp 49322 95
all 49323
imp 49324 95
= 4254 607
imp 49326 95
all 49327
imp 49328 95
imp 49329 95
imp 604 49330
imp 49331 95
imp 49332 736
imp 597 49333
all 49334
all 49335
imp 49336 95
all 49337
imp 49338 95
imp 49325 49339
imp 373 49340
imp 331 49341
all 49342
all 49343
spec 749 133 3284
spec 49344 118 49345
spec 49321 20 49346
spec 49310 0 49347
mp 331 49348 3284
mp 49243 49349 3284
= 4389 49244
imp 49351 95
all 49352
imp 49353 95
= 4408 49258
imp 49355 95
all 49356
imp 49357 95
imp 49263 4412
imp 49358 49359
spec 44554 5644 44555
spec 49360 0 49361
= 5644 5644
spec 49352 8 3284
refl 5644
law 49365
mp 49363 49364 49366
intro 49367
mp 49354 49362 49368
mp 49249 49369 3284
mp 44341 49350 49370
imp 48357 256
imp 48156 49372
all 49373
all 49374
imp 49375 95
imp 47333 49376
imp 49377 95
imp 49378 95
all 49379
imp 49380 95
imp 49381 95
all 49382
imp 49383 95
s 45819
= 648 49385
imp 49386 95
all 49387
imp 49388 95
* 0 49385
+ 49390 133
= 8 49391
imp 49392 95
all 49393
imp 49394 95
imp 49395 95
imp 49389 49396
imp 49397 95
= 133 5381
imp 49399 95
all 49400
imp 49401 95
imp 49402 95
imp 5379 49403
imp 49404 95
= 118 5381
imp 49406 95
all 49407
imp 49408 95
imp 49409 95
imp 5379 49410
imp 49411 95
imp 49405 49412
imp 47242 49413
all 49414
all 49415
imp 49416 95
imp 49398 49417
imp 49418 95
imp 49419 95
all 49420
imp 49297 502
imp 331 49422
all 49423
= 11 598
imp 49425 95
all 49426
imp 49427 95
imp 49428 583
imp 331 49429
all 49430
* 881 133
s 49432
= 175 49433
imp 49434 95
all 49435
imp 49436 95
* 0 49433
+ 49438 20
= 8 49439
imp 49440 95
all 49441
imp 49442 95
imp 49443 95
imp 49437 49444
imp 49445 95
= 261 607
imp 49447 95
all 49448
imp 49449 95
imp 49450 95
imp 604 49451
imp 49452 95
imp 49453 621
imp 48156 49454
all 49455
all 49456
imp 49457 95
imp 49446 49458
imp 49459 95
imp 49460 95
all 49461
imp 49462 95
imp 366 49463
imp 49431 49464
imp 579 49465
imp 366 454
imp 331 49467
all 49468
= 8 1193
imp 49470 95
all 49471
imp 49472 95
imp 49473 95
imp 1191 49474
imp 49475 95
= 598 778
imp 49477 95
all 49478
imp 49479 95
imp 49480 95
imp 775 49481
imp 49482 95
= 118 778
imp 49484 95
all 49485
imp 49486 95
imp 49487 95
imp 775 49488
imp 49489 95
imp 49483 49490
imp 597 49491
all 49492
all 49493
imp 49494 95
imp 49476 49495
imp 49496 95
imp 49497 95
all 49498
imp 49499 95
imp 450 49500
imp 49469 49501
imp 446 49502
all 49503
spec 637 0 3284
spec 636 8 49505
spec 49504 118 49506
spec 49466 20 49507
mp 260 49508 3284
mp 49424 49509 3284
= 49259 20
imp 49511 95
all 49512
imp 49513 95
= 119 49258
imp 49515 95
all 49516
imp 49517 95
+ 605 133
= 134 49519
imp 49520 95
all 49521
imp 49522 95
+ 49519 0
= 49524 8
imp 49525 95
all 49526
imp 49527 95
imp 49528 721
imp 49523 49529
spec 44344 49244 44345
spec 49530 8 49531
+ 20 261
= 49533 49244
spec 49516 261 3284
spec 36970 261 36971
mp 49534 49535 49536
intro 49537
mp 49518 49532 49538
mp 49514 49539 3284
mp 123 49510 49540
* 37574 8
s 49542
= 4318 49543
imp 49544 95
all 49545
imp 49546 95
* 0 49543
+ 49548 598
= 20 49549
imp 49550 95
all 49551
imp 49552 95
imp 49553 95
imp 49547 49554
imp 49555 95
imp 48380 256
imp 47492 49557
all 49558
all 49559
imp 49560 95
imp 49556 49561
imp 49562 95
imp 49563 95
all 49564
imp 49565 95
imp 49566 95
all 49567
imp 49568 95
spec 49567 0 3284
imp 818 49412
imp 47242 49571
all 49572
all 49573
imp 49574 95
imp 49398 49575
imp 49576 95
spec 49379 20 3284
mp 49398 3284 3284
= 261 48243
imp 49580 95
all 49581
imp 49582 95
imp 49583 95
imp 48242 49584
imp 49585 95
= 133 48243
imp 49587 95
all 49588
imp 49589 95
imp 49590 95
imp 48242 49591
imp 49592 95
imp 49586 49593
imp 47188 49594
= 261 778
imp 49596 95
all 49597
imp 49598 95
imp 49599 95
imp 775 49600
imp 49601 95
imp 49483 49602
imp 47492 49603
all 49604
spec 49605 8 3284
spec 49595 0 49606
mp 47242 49607 3284
= 10 44463
imp 49609 95
all 49610
imp 49611 95
+ 44468 8
= 4154 49613
imp 49614 95
all 49615
imp 49616 95
imp 49617 95
imp 49612 49618
imp 49619 95
imp 49620 49586
imp 47188 49621
imp 48380 49483
imp 47492 49623
all 49624
spec 49625 8 3284
spec 49622 0 49626
mp 47242 49627 3284
mp 818 49628 3284
mp 49405 49608 49629
intro 49630
intro 49631
gen 49632
gen 49633
mp 49574 49579 49634
intro 49635
mp 49577 49578 49636
intro 49637
mp 49381 49570 49638
intro 49639
intro 49640
mp 49416 3284 3284
intro 49642
intro 49643
mp 49418 3284 49644
intro 49645
dne 49646
mp 49416 49641 49647
intro 49648
intro 49579
intro 49650
mp 49418 3284 49651
intro 49652
dne 49653
mp 49398 49649 49654
intro 49655
mp 49419 49656 3284
mp 49569 3284 49657
intro 49658
gen 49659
mp 49421 49541 49660
intro 49661
dne 49662
mp 49384 3284 49663
intro 49664
gen 49665
mp 49293 49371 49666
intro 49667
dne 49668
intro 49669
mp 49249 3284 3284
intro 49671
intro 49672
mp 49251 3284 49673
intro 49674
dne 49675
mp 49249 49670 49676
intro 49677
mp 49243 3284 3284
intro 49679
intro 49680
mp 49251 3284 49681
intro 49682
dne 49683
mp 49243 49678 49684
intro 49685
mp 49252 3284 3284
intro 49687
intro 49688
mp 49254 3284 49689
intro 49690
dne 49691
mp 49252 49686 49692
intro 49693
mp 331 3284 3284
intro 49695
intro 49696
mp 49254 3284 49697
intro 49698
dne 49699
mp 331 49694 49700
intro 49701
mp 49255 49702 3284
mp 49287 3284 49703
intro 49704
gen 49705
mp 49257 49274 49706
intro 49707
dne 49708
gen 49709
gen 49710
gen 49711
gen 49712
mp 802 49240 49713
intro 49714
= 175 133
imp 49716 95
all 49717
imp 49718 95
imp 785 49412
imp 49719 49720
all 49721
all 49722
imp 49723 95
all 49724
imp 49725 95
imp 366 49726
all 49727
= 28 20
imp 49729 95
all 49730
imp 49731 95
spec 49727 8 3284
spec 98 8 3284
mp 49732 49733 49734
intro 49735
= 175 647
imp 49737 95
all 49738
imp 49739 95
imp 49740 49720
all 49741
all 49742
imp 49743 95
all 49744
imp 49745 95
imp 509 49746
imp 49727 49747
all 49748
imp 241 737
all 49750
all 49751
imp 49752 95
all 49753
imp 49754 95
imp 28396 49755
ind 49727
= 1 249
imp 49758 95
all 49759
imp 49760 95
imp 49761 95
imp 247 49762
imp 49763 95
imp 5388 49764
imp 241 49765
all 49766
all 49767
spec 49753 1 3284
= 175 20
imp 49770 95
all 49771
imp 49772 95
spec 187 8 3284
= 751 1
imp 49775 95
all 49776
imp 49777 95
imp 103 3410
imp 49778 49779
= 648 20
imp 49781 95
all 49782
imp 49783 95
= 648 8
imp 49785 95
all 49786
imp 49787 95
imp 114 49788
imp 49784 49789
all 49790
spec 131 9 3284
spec 49791 1 49792
spec 49780 8 49793
mp 241 49794 3284
spec 103 8 3284
mp 28396 49795 49796
mp 49773 49774 49797
intro 49798
dne 49799
intro 49800
intro 49801
gen 49802
gen 49803
mp 49768 49769 49804
intro 49805
intro 49806
mp 49756 49757 49807
mp 366 3284 3284
= 175 649
imp 49810 95
all 49811
imp 49812 95
imp 818 621
imp 49813 49814
all 49815
all 49816
imp 49817 95
all 49818
imp 49819 95
imp 48250 95
all 49821
spec 44298 8 44311
imp 48357 49490
imp 885 49824
all 49825
all 49826
imp 49827 95
all 49828
imp 49829 95
= 175 1303
imp 49831 95
all 49832
imp 49833 95
+ 1308 20
= 8 49835
imp 49836 95
all 49837
imp 49838 95
imp 49839 95
imp 49834 49840
imp 49841 95
imp 49602 49490
imp 769 49843
all 49844
all 49845
imp 49846 95
imp 49842 49847
imp 49848 95
imp 49849 95
all 49850
= 65 598
imp 49852 95
all 49853
imp 49854 95
imp 49297 49855
imp 331 49856
all 49857
= 175 44280
imp 49859 95
all 49860
imp 49861 95
+ 44285 20
= 8 49863
imp 49864 95
all 49865
imp 49866 95
imp 49867 95
imp 49862 49868
imp 49869 95
= 598 811
imp 49871 95
all 49872
imp 49873 95
imp 49874 95
imp 808 49875
imp 49876 95
= 118 811
imp 49878 95
all 49879
imp 49880 95
imp 49881 95
imp 808 49882
imp 49883 95
imp 49877 49884
imp 47242 49885
all 49886
all 49887
imp 49888 95
imp 49870 49889
imp 49890 95
imp 49891 95
all 49892
imp 49893 95
imp 49297 49894
imp 49858 49895
imp 4397 49896
= 65 605
imp 49898 95
all 49899
imp 49900 95
imp 366 49901
imp 331 49902
all 49903
= 8 5707
imp 49905 95
all 49906
imp 49907 95
imp 49908 95
imp 5705 49909
imp 49910 95
= 605 48350
imp 49912 95
all 49913
imp 49914 95
imp 49915 95
imp 48348 49916
imp 49917 95
= 118 48350
imp 49919 95
all 49920
imp 49921 95
imp 49922 95
imp 48348 49923
imp 49924 95
imp 49918 49925
imp 597 49926
all 49927
all 49928
imp 49929 95
imp 49911 49930
imp 49931 95
imp 49932 95
all 49933
imp 49934 95
imp 49428 49935
imp 49904 49936
imp 4407 49937
all 49938
= 776 607
imp 49940 95
all 49941
imp 49942 95
imp 49943 95
imp 604 49944
imp 49945 95
imp 49946 621
imp 597 49947
all 49948
all 49949
imp 49950 95
imp 593 49951
imp 49952 95
imp 49953 95
all 49954
imp 49955 95
imp 366 49956
imp 586 49957
imp 579 49958
all 49959
all 49960
spec 637 8 3284
spec 49961 118 49962
spec 49939 20 49963
spec 49897 0 49964
mp 446 49965 3284
= 11 605
imp 49967 95
all 49968
imp 49969 95
imp 49970 49855
imp 331 49971
spec 49972 0 3284
mp 331 49973 3284
= 134 598
imp 49975 95
all 49976
imp 49977 95
= 28 261
imp 49979 95
all 49980
imp 49981 95
imp 44341 114
imp 49982 49983
spec 131 0 3284
spec 130 118 49985
spec 49984 261 49986
mp 450 49987 3284
mp 49978 49988 3284
mp 49428 49974 49989
intro 49990
intro 49991
gen 49992
mp 457 49966 49993
= 6130 133
imp 49995 95
all 49996
imp 49997 95
imp 49325 114
imp 48499 49999
spec 130 598 49985
spec 50000 118 50001
* 647 605
s 50003
= 10 50004
imp 50005 95
all 50006
imp 50007 95
* 0 50004
+ 50009 8
= 776 50010
imp 50011 95
all 50012
imp 50013 95
imp 50014 95
imp 50008 50015
imp 50016 95
= 11 776
imp 50018 95
all 50019
imp 50020 95
imp 50017 50021
= 11 809
imp 50023 95
all 50024
imp 50025 95
imp 818 50026
all 50027
= 11 4154
imp 50029 95
all 50030
imp 50031 95
imp 49140 50032
all 50033
all 50034
spec 642 598 3284
spec 50035 261 50036
spec 50028 20 50037
spec 50022 0 50038
mp 48250 50039 3284
mp 49970 50002 50040
mp 49998 50041 3284
mp 450 49994 50042
imp 48380 49884
imp 47648 50044
all 50045
all 50046
imp 50047 95
all 50048
imp 50049 95
spec 50048 0 3284
= 8 261
imp 50052 95
= 598 44829
imp 50054 95
all 50055
imp 50056 95
imp 50057 95
imp 44828 50058
imp 50059 95
= 133 44829
imp 50061 95
all 50062
imp 50063 95
imp 50064 95
imp 44828 50065
imp 50066 95
imp 50060 50067
imp 990 50068
= 261 48350
imp 50070 95
all 50071
imp 50072 95
imp 50073 95
imp 48348 50074
imp 50075 95
imp 49918 50076
imp 48156 50077
all 50078
spec 50079 8 3284
spec 50069 0 50080
mp 769 50081 3284
* 385 4154
s 50083
= 10 50084
imp 50085 95
all 50086
imp 50087 95
* 0 50084
+ 50089 8
= 4254 50090
imp 50091 95
all 50092
imp 50093 95
imp 50094 95
imp 50088 50095
imp 50096 95
imp 50097 50060
imp 990 50098
imp 48404 49918
imp 48156 50100
all 50101
spec 50102 8 3284
spec 50099 0 50103
mp 769 50104 3284
mp 48357 50105 3284
mp 49602 50082 50106
intro 50107
= 28 598
imp 50109 95
all 50110
imp 50111 95
spec 48502 261 48503
spec 48509 261 48510
mp 885 50114 3284
mp 50112 50113 50115
mp 50053 50116 3284
mp 769 50108 50117
mp 49490 3284 50118
intro 50119
* 9 776
s 50121
= 175 50122
imp 50123 95
all 50124
imp 50125 95
* 0 50122
+ 50127 20
= 133 50128
imp 50129 95
all 50130
imp 50131 95
imp 50132 95
imp 50126 50133
imp 50134 95
subst 6555 8 261 3284 28810
* 881 809
s 50137
= 10 50138
imp 50139 95
all 50140
imp 50141 95
* 0 50138
+ 50143 8
= 4154 50144
imp 50145 95
all 50146
imp 50147 95
imp 50148 95
imp 50142 50149
imp 50150 95
= 133 44440
imp 50152 95
all 50153
imp 50154 95
imp 50155 95
imp 44438 50156
imp 50157 95
= 648 50138
imp 50159 95
all 50160
imp 50161 95
+ 50143 133
= 4154 50163
imp 50164 95
all 50165
imp 50166 95
imp 50167 95
imp 50162 50168
imp 50169 95
* 37574 4154
s 50171
= 44502 50172
imp 50173 95
all 50174
imp 50175 95
* 0 50172
+ 50177 261
= 4254 50178
imp 50179 95
all 50180
imp 50181 95
imp 50182 95
imp 50176 50183
imp 50184 95
= 10 50172
imp 50186 95
all 50187
imp 50188 95
+ 50177 8
= 4254 50190
imp 50191 95
all 50192
imp 50193 95
imp 50194 95
imp 50189 50195
imp 50196 95
imp 50197 44516
imp 50185 50198
* 44477 4254
s 50200
= 175 50201
imp 50202 95
all 50203
imp 50204 95
* 0 50201
+ 50206 20
= 5839 50207
imp 50208 95
all 50209
imp 50210 95
imp 50211 95
imp 50205 50212
imp 50213 95
= 10 50201
imp 50215 95
all 50216
imp 50217 95
+ 50206 8
= 5839 50219
imp 50220 95
all 50221
imp 50222 95
imp 50223 95
imp 50218 50224
imp 50225 95
imp 50226 110
imp 50214 50227
all 50228
* 385 5839
s 50230
= 175 50231
imp 50232 95
all 50233
imp 50234 95
* 0 50231
+ 50236 20
= 48435 50237
imp 50238 95
all 50239
imp 50240 95
imp 50241 95
imp 50235 50242
imp 50243 95
= 10 50231
imp 50245 95
all 50246
imp 50247 95
+ 50236 8
= 48435 50249
imp 50250 95
all 50251
imp 50252 95
imp 50253 95
imp 50248 50254
imp 50255 95
imp 50256 110
imp 50244 50257
all 50258
all 50259
= 48456 548
imp 50261 95
all 50262
imp 50263 95
imp 50264 95
imp 546 50265
imp 50266 95
= 48456 703
imp 50268 95
all 50269
imp 50270 95
imp 50271 95
imp 702 50272
imp 50273 95
imp 50274 110
imp 50267 50275
all 50276
all 50277
all 50278
spec 716 809 3284
spec 50279 776 50280
spec 50260 261 50281
spec 50229 118 50282
spec 50199 0 50283
mp 50170 50284 3284
mp 50151 50285 3284
subst 50158 118 0 50286 3284
intro 50287
* 9 4154
s 50289
= 175 50290
imp 50291 95
all 50292
imp 50293 95
* 0 50290
+ 50295 20
= 4254 50296
imp 50297 95
all 50298
imp 50299 95
imp 50300 95
imp 50294 50301
imp 50302 95
= 0 598
refl 261
law 50305
subst 50304 261 8 50136 50306
subst 50303 8 261 50307 3284
mp 50151 50288 50308
subst 50135 261 8 50136 50309
mp 49490 3284 50310
intro 50311
mp 50053 50120 50312
intro 50313
dne 50314
intro 50315
intro 50316
gen 50317
gen 50318
mp 49827 50051 50319
intro 50320
intro 50321
mp 49846 3284 3284
intro 50323
intro 50324
mp 49848 3284 50325
intro 50326
dne 50327
mp 49846 50322 50328
intro 50329
mp 49842 3284 3284
intro 50331
intro 50332
mp 49848 3284 50333
intro 50334
dne 50335
mp 49842 50330 50336
intro 50337
mp 49849 50338 3284
mp 50050 3284 50339
intro 50340
gen 50341
mp 49851 50043 50342
intro 50343
dne 50344
mp 49830 3284 50345
intro 50346
gen 50347
mp 49822 49823 50348
intro 50349
dne 50350
mp 49820 3284 50351
intro 50352
gen 50353
mp 49725 49809 50354
intro 50355
dne 50356
intro 50357
= 28 174
imp 50359 95
all 50360
imp 50361 95
imp 192 114
imp 50362 50363
spec 130 199 49985
spec 50364 20 50365
spec 108 0 3284
mp 108 50366 50367
mp 509 50368 3284
mp 366 50358 50369
intro 50370
intro 50371
gen 50372
mp 49749 49808 50373
mp 49728 49736 50374
intro 50375
intro 50376
intro 50377
gen 50378
gen 50379
gen 50380
gen 50381
mp 750 49715 50382
intro 50383
+ 556 8
= 50385 261
imp 50386 95
all 50387
imp 50388 95
imp 50389 95
imp 702 50390
imp 50391 95
+ 556 20
= 50393 261
imp 50394 95
all 50395
imp 50396 95
imp 50397 95
imp 546 50398
imp 50399 95
= 751 1303
imp 50401 95
all 50402
imp 50403 95
* 1303 0
+ 50405 118
= 50406 598
imp 50407 95
all 50408
imp 50409 95
imp 50410 95
imp 50404 50411
imp 50412 95
+ 50405 8
= 50414 598
imp 50415 95
all 50416
imp 50417 95
imp 50418 95
imp 1307 50419
imp 50420 95
imp 50421 44144
imp 50413 50422
* 44280 0
+ 50424 20
= 50425 605
imp 50426 95
all 50427
imp 50428 95
imp 50429 95
imp 49862 50430
imp 50431 95
+ 50424 8
= 50433 605
imp 50434 95
all 50435
imp 50436 95
imp 50437 95
imp 44284 50438
imp 50439 95
imp 50440 110
imp 50432 50441
all 50442
= 673 776
imp 50444 95
all 50445
imp 50446 95
imp 50447 95
imp 672 50448
imp 50449 95
= 391 776
imp 50451 95
all 50452
imp 50453 95
imp 50454 95
imp 389 50455
imp 50456 95
imp 50457 110
imp 50450 50458
all 50459
all 50460
spec 692 133 3284
spec 50461 242 50462
spec 50443 8 50463
spec 50423 0 50464
imp 1316 50421
* 600 0
+ 50467 8
= 50468 605
imp 50469 95
all 50470
imp 50471 95
imp 50472 95
imp 604 50473
imp 50474 95
imp 614 50475
all 50476
= 776 249
imp 50478 95
all 50479
imp 50480 95
imp 50481 95
imp 247 50482
imp 50483 95
= 405 776
imp 50485 95
all 50486
imp 50487 95
imp 50488 95
imp 247 50489
imp 50490 95
imp 50484 50491
all 50492
all 50493
spec 697 133 3284
spec 50494 118 50495
spec 50477 20 50496
spec 50466 8 50497
mp 555 50498 3284
mp 50400 50465 50499
spec 50466 0 50497
mp 710 50501 3284
mp 50392 50500 50502
intro 50503
intro 50504
gen 50505
gen 50506
gen 50507
gen 50508
gen 50509
mp 717 50384 50510
intro 50511
mp 247 3284 3284
intro 50513
intro 50514
mp 255 3284 50515
intro 50516
dne 50517
mp 247 3284 50518
mp 253 3284 3284
intro 50520
intro 50521
mp 255 3284 50522
intro 50523
dne 50524
spec 50395 0 3284
* 514 8
+ 50527 20
= 50528 0
= 0 261
refl 133
law 50531
subst 50530 133 249 3284 50532
= 50528 45
= 556 547
spec 72 243 3284
spec 50535 0 50536
refl 405
law 50538
subst 50534 404 248 50537 50539
subst 50529 249 133 50533 50540
mp 406 50526 50541
intro 50542
mp 50397 3284 50543
intro 50544
gen 50545
mp 252 50525 50546
intro 50547
dne 50548
mp 409 50519 50549
intro 50550
intro 50551
gen 50552
gen 50553
gen 50554
gen 50555
mp 698 50512 50556
intro 50557
imp 659 95
all 50559
= 118 20
+ 654 20
= 655 50562
= 44320 36952
= 133 118
imp 50564 50565
+ 0 261
= 50567 16
= 261 8
imp 50568 50569
all 50570
spec 49 118 3284
spec 50571 20 50572
spec 50566 654 50573
* 649 20
+ 50575 133
= 50576 0
= 598 0
* 649 0
+ 50579 118
+ 50575 118
= 50580 50581
imp 366 44144
imp 127 50583
spec 220 8 3284
spec 50584 0 50585
= 751 649
imp 50587 95
all 50588
imp 50589 95
= 648 881
imp 50591 95
all 50592
imp 50593 95
+ 47208 118
= 50595 598
+ 50579 133
= 50597 598
imp 50598 210
imp 50596 50599
imp 50594 50600
= 44502 37574
imp 50602 95
all 50603
imp 50604 95
+ 47319 133
= 50606 605
* 881 0
+ 50608 261
= 50609 605
imp 50610 210
imp 50607 50611
imp 50605 50612
all 50613
= 4318 44477
imp 50615 95
all 50616
imp 50617 95
+ 49542 261
= 50619 776
* 37574 0
+ 50621 20
= 50622 776
imp 50623 210
imp 50620 50624
imp 50618 50625
all 50626
all 50627
= 648 47926
imp 50629 95
all 50630
imp 50631 95
* 44477 8
+ 50633 118
= 50634 809
* 44477 0
+ 50636 20
= 50637 809
imp 50638 210
imp 50635 50639
imp 50632 50640
all 50641
all 50642
all 50643
= 655 4154
= 658 4154
imp 50646 210
imp 50645 50647
imp 653 50648
all 50649
all 50650
all 50651
all 50652
spec 667 261 3284
spec 50653 133 50654
spec 50644 20 50655
spec 50628 118 50656
spec 50614 0 50657
spec 50601 8 50658
mp 50590 50659 3284
mp 659 50660 3284
mp 656 50661 3284
mp 114 50586 50662
= 44502 881
imp 50664 95
all 50665
imp 50666 95
= 50576 598
= 50580 598
imp 50669 366
imp 50668 50670
imp 50667 50671
= 4318 37574
imp 50673 95
all 50674
imp 50675 95
+ 47319 261
= 50677 605
+ 50608 133
= 50679 605
imp 50680 210
imp 50678 50681
imp 50676 50682
all 50683
= 44667 44477
imp 50685 95
all 50686
imp 50687 95
+ 49542 598
= 50689 776
imp 50690 50624
imp 50688 50691
all 50692
all 50693
spec 50644 118 50655
spec 50694 20 50695
spec 50684 8 50696
spec 50672 0 50697
mp 653 50698 3284
mp 656 50699 3284
mp 659 50700 3284
mp 210 50663 50701
subst 6555 8 0 50702 28810
subst 1017 0 8 50703 28408
refl 50562
law 50705
subst 50582 8 0 50704 50706
= 0 50595
refl 658
law 50709
subst 50708 658 261 3284 50710
subst 50578 658 50562 50707 50711
subst 50577 261 50562 50712 3284
mp 50563 50574 50713
mp 50561 3284 50714
intro 50715
gen 50716
mp 50560 3284 50717
intro 50718
dne 50719
mp 40 3284 50720
intro 50721
gen 50722
mp 676 3284 50723
intro 50724
dne 50725
intro 50726
mp 684 3284 3284
intro 50728
intro 50729
mp 686 3284 50730
intro 50731
dne 50732
mp 684 50727 50733
intro 50734
mp 389 3284 3284
intro 50736
intro 50737
mp 686 3284 50738
intro 50739
dne 50740
mp 389 50735 50741
intro 50742
mp 687 50743 3284
intro 50744
mp 677 3284 3284
intro 50746
intro 50747
mp 679 3284 50748
intro 50749
dne 50750
mp 677 50745 50751
intro 50752
mp 672 3284 3284
intro 50754
intro 50755
mp 679 3284 50756
intro 50757
dne 50758
mp 672 50753 50759
intro 50760
mp 680 50761 3284
intro 50762
intro 50763
gen 50764
gen 50765
gen 50766
gen 50767
mp 693 50558 50768
intro 50769
s 50576
+ 50771 0
= 50772 50576
imp 50773 95
all 50774
imp 50775 95
spec 187 655 3284
+ 50595 0
= 50778 50576
imp 50779 95
all 50780
imp 50781 95
= 50772 50595
imp 50783 95
all 50784
imp 50785 95
* 881 118
+ 50787 261
s 50788
+ 50789 0
+ 46118 133
= 50790 50791
imp 50792 95
all 50793
imp 50794 95
+ 50791 0
= 50796 8
imp 50797 95
all 50798
imp 50799 95
= 50790 8
imp 50801 95
all 50802
imp 50803 95
imp 50800 50804
imp 50795 50805
* 37574 133
+ 50807 598
s 50808
+ 50809 0
= 50810 20
imp 50811 95
all 50812
imp 50813 95
= 50810 8
imp 50815 95
all 50816
imp 50817 95
imp 114 50818
imp 50814 50819
all 50820
s 655
spec 131 50822 3284
spec 50821 658 50823
spec 50806 655 50824
+ 50575 649
+ 50826 0
= 50827 50595
imp 50828 95
all 50829
imp 50830 95
= 50772 50826
imp 50832 95
all 50833
imp 50834 95
+ 50787 881
= 50790 50836
imp 50837 95
all 50838
imp 50839 95
+ 50836 0
= 50841 8
imp 50842 95
all 50843
imp 50844 95
imp 50845 50804
imp 50840 50846
+ 654 647
spec 50821 50848 50823
spec 50847 658 50849
+ 50575 647
+ 50851 0
= 50852 50826
imp 50853 95
all 50854
imp 50855 95
= 50772 50851
imp 50857 95
all 50858
imp 50859 95
+ 50787 649
= 50790 50861
imp 50862 95
all 50863
imp 50864 95
+ 50861 0
= 50866 8
imp 50867 95
all 50868
imp 50869 95
imp 50870 50804
imp 50865 50871
+ 654 385
spec 50821 50873 50823
spec 50872 50848 50874
= 50822 50873
= 50771 0
imp 50877 50804
spec 116 50822 3284
spec 50878 50873 50879
= 0 50851
addS 654 118
law 50882
refl 50873
law 50884
subst 50881 50873 50822 50883 50885
mp 50876 50880 50886
mp 50860 50875 50887
+ 50575 0
= 50889 50575
imp 50890 95
all 50891
imp 50892 95
+ 50787 0
= 50894 50787
imp 50895 95
all 50896
imp 50897 95
+ 50787 8
= 50866 50899
imp 50900 95
all 50901
imp 50902 95
imp 44521 50903
imp 50898 50904
+ 50807 0
= 50906 50807
imp 50907 95
all 50908
imp 50909 95
+ 50807 20
+ 50911 0
+ 50807 8
= 50912 50913
imp 50914 95
all 50915
imp 50916 95
imp 114 50917
imp 50910 50918
all 50919
+ 48723 0
= 50921 118
imp 50922 95
all 50923
imp 50924 95
+ 48723 20
+ 50926 0
= 50927 141
imp 50928 95
all 50929
imp 50930 95
imp 114 50931
imp 50925 50932
all 50933
all 50934
spec 150 654 3284
spec 50935 654 50936
spec 50920 385 50937
spec 50905 647 50938
spec 98 654 3284
mp 50893 50939 50940
mp 653 50941 3284
mp 50856 50888 50942
mp 50835 50850 50943
+ 47208 0
= 50945 50595
imp 50946 95
all 50947
imp 50948 95
= 50827 47208
imp 50950 95
all 50951
imp 50952 95
= 50841 46118
imp 50954 95
all 50955
imp 50956 95
= 46119 8
imp 50958 95
all 50959
imp 50960 95
imp 50961 50845
imp 50957 50962
+ 50807 37574
+ 50964 0
= 50965 20
imp 50966 95
all 50967
imp 50968 95
= 50965 8
imp 50970 95
all 50971
imp 50972 95
imp 114 50973
imp 50969 50974
all 50975
spec 131 50848 3284
spec 50976 657 50977
spec 50963 658 50978
* 649 174
+ 50980 0
= 50981 47208
imp 50982 95
all 50983
imp 50984 95
= 50827 50980
imp 50986 95
all 50987
imp 50988 95
* 881 385
= 50841 50990
imp 50991 95
all 50992
imp 50993 95
+ 50990 0
= 50995 8
imp 50996 95
all 50997
imp 50998 95
imp 50999 50845
imp 50994 51000
* 647 9
spec 50976 51002 50977
spec 51001 657 51003
= 50848 51002
= 50826 0
imp 51006 50845
spec 116 50848 3284
spec 51007 51002 51008
= 0 50980
mulS 647 8
law 51011
refl 51002
law 51013
subst 51010 51002 50848 51012 51014
mp 51005 51009 51015
mp 50989 51004 51016
= 44502 649
imp 51018 95
all 51019
imp 51020 95
= 4318 881
imp 51022 95
all 51023
imp 51024 95
= 50995 47319
imp 51026 95
all 51027
imp 51028 95
imp 3410 51029
imp 51025 51030
= 44667 37574
imp 51032 95
all 51033
imp 51034 95
= 46133 49542
imp 51036 95
all 51037
imp 51038 95
imp 114 51039
imp 51035 51040
all 51041
= 48634 118
imp 51043 95
all 51044
imp 51045 95
* 44477 20
+ 51047 0
= 51048 154
imp 51049 95
all 51050
imp 51051 95
imp 114 51052
imp 51046 51053
all 51054
all 51055
spec 163 647 3284
spec 51056 647 51057
spec 51042 9 51058
spec 51031 0 51059
spec 98 647 3284
mp 51021 51060 51061
mp 192 51062 3284
mp 50985 51017 51063
mp 50953 50979 51064
= 658 658
spec 50947 20 3284
mp 51066 51067 50710
intro 51068
mp 50949 51065 51069
mp 50831 50944 51070
mp 50786 50825 51071
= 658 655
= 50595 0
imp 51074 50800
spec 116 658 3284
spec 51075 655 51076
= 0 50576
refl 655
law 51079
subst 51078 655 261 3284 51080
subst 51074 261 655 51081 3284
mp 51073 51077 51082
mp 50782 51072 51083
mp 50776 50777 51084
intro 51085
imp 210 95
spec 645 0 3284
spec 644 8 51088
mp 51087 51089 3284
mp 192 51086 51090
intro 51091
dne 51092
intro 51093
intro 51094
intro 51095
gen 51096
gen 51097
gen 51098
gen 51099
gen 51100
gen 51101
mp 668 50770 51102
intro 51103
imp 1017 95
spec 216 0 3284
spec 215 8 51106
imp 374 366
spec 212 8 3284
spec 51108 0 51109
mp 206 51110 3284
mp 210 51107 51111
subst 1017 0 8 3284 28408
mp 110 44147 51113
mp 114 3284 51114
intro 51115
mp 51105 51112 51116
intro 51117
gen 51118
gen 51119
mp 646 51104 51120
intro 51121
+ 8 248
= 51123 133
spec 49980 248 3284
* 8 514
+ 20 51126
= 51127 0
spec 37061 248 37062
subst 51128 249 133 50533 51129
mp 51124 51125 51130
intro 51131
mp 49982 3284 51132
intro 51133
gen 51134
mp 252 50525 51135
intro 51136
dne 51137
intro 51138
gen 51139
gen 51140
gen 51141
gen 51142
mp 643 51122 51143
intro 51144
= 10 133
imp 51146 95
all 51147
imp 51148 95
* 44249 0
* 1303 20
s 51151
= 51150 51152
imp 51153 95
all 51154
imp 51155 95
imp 51149 51156
all 51157
imp 51158 95
all 51159
imp 210 454
imp 331 51161
all 51162
* 44866 0
* 4613 20
s 51165
= 51164 51166
imp 51167 95
all 51168
imp 51169 95
imp 509 51170
all 51171
imp 51172 95
all 51173
imp 51174 95
imp 51163 51175
imp 446 51176
spec 528 20 3284
spec 51177 8 51178
mp 579 51179 3284
mp 586 51180 3284
+ 1308 118
= 8 51182
imp 51183 95
all 51184
imp 51185 95
imp 51186 95
imp 50404 51187
imp 51188 95
imp 785 49490
imp 769 51190
all 51191
all 51192
imp 51193 95
imp 51189 51194
imp 51195 95
imp 51196 95
all 51197
imp 51198 95
s 50527
* 513 261
+ 51201 20
* 51200 51202
+ 261 51203
= 51204 548
imp 51205 95
all 51206
imp 51207 95
imp 51208 95
imp 546 51209
imp 51210 95
* 44280 118
s 51212
* 44279 605
+ 51214 133
* 51213 51215
+ 605 51216
= 51217 607
imp 51218 95
all 51219
imp 51220 95
imp 51221 95
imp 604 51222
imp 51223 95
imp 614 51224
imp 597 51225
all 51226
all 51227
imp 51228 95
imp 51211 51229
imp 51230 95
s 404
* 242 133
+ 51233 8
* 51232 51234
+ 133 51235
spec 51197 51236 3284
= 28 513
imp 51238 95
all 51239
imp 51240 95
imp 127 48508
spec 181 8 3284
spec 51242 242 51243
= 134 513
imp 51245 95
all 51246
imp 51247 95
= 28 133
imp 51249 95
all 51250
imp 51251 95
= 119 261
imp 51253 95
all 51254
imp 51255 95
imp 44341 127
imp 51256 51257
all 44333
spec 131 8 3284
spec 51259 118 51260
spec 51258 242 51261
mp 51252 51262 3284
= 1253 513
imp 51264 95
all 51265
imp 51266 95
= 134 1235
imp 51268 95
all 51269
imp 51270 95
= 4389 43206
imp 51272 95
all 51273
imp 51274 95
= 44932 8
imp 51276 95
all 51277
imp 51278 95
imp 51279 44341
imp 51275 51280
= 4408 20
imp 51282 95
all 51283
imp 51284 95
imp 114 4412
imp 51285 51286
all 51287
spec 131 118 3284
spec 51288 44930 51289
spec 51281 242 51290
= 118 44930
imp 44516 44341
spec 116 118 3284
spec 51293 44930 51294
= 0 1235
refl 44930
law 51297
subst 51296 44930 118 46950 51298
mp 51292 51295 51299
mp 51271 51291 51300
= 134 133
imp 51302 95
all 51303
imp 51304 95
= 222 385
imp 51306 95
all 51307
imp 51308 95
= 222 647
imp 51310 95
all 51311
imp 51312 95
= 44932 654
imp 51314 95
all 51315
imp 51316 95
imp 44341 51317
imp 51313 51318
= 222 649
imp 51320 95
all 51321
imp 51322 95
+ 37081 0
= 51324 47208
imp 51325 95
all 51326
imp 51327 95
imp 114 51328
imp 51323 51329
all 51330
= 51324 154
imp 51332 95
all 51333
imp 51334 95
imp 114 51335
imp 579 51336
all 51337
all 51338
spec 163 57 3284
spec 51339 174 51340
spec 51331 118 51341
spec 51319 118 51342
spec 326 20 3284
mp 51309 51343 51344
spec 98 118 3284
mp 51305 51345 51346
mp 51267 51301 51347
mp 51248 51263 51348
mp 51241 51244 51349
mp 546 3284 51350
* 0 51234
+ 51352 133
* 51353 243
+ 51354 8
= 51236 51355
spec 51206 51353 3284
s 556
* 51358 51202
+ 261 51359
* 0 51202
+ 51361 261
* 51362 514
+ 51363 20
= 51360 51364
s 50405
* 1302 598
+ 51367 8
* 51366 51368
+ 598 51369
* 0 51368
+ 51371 598
* 51372 1303
+ 51373 8
= 51370 51374
all 51375
s 50424
* 44279 20
+ 51378 8
* 51377 51379
+ 20 51380
* 0 51379
+ 51382 20
* 51383 44280
+ 51384 8
= 51381 51385
all 51386
all 51387
spec 541 242 3284
spec 51388 133 51389
spec 51376 8 51390
spec 51365 0 51391
mp 51356 51357 51392
intro 51393
mp 51208 51351 51394
intro 51395
mp 51211 3284 51396
= 50467 51216
imp 51398 95
all 51399
imp 51400 95
* 5701 0
= 51402 8
imp 51403 95
all 51404
imp 51405 95
+ 776 8
= 51407 5707
imp 51408 95
all 51409
imp 51410 95
imp 51411 95
imp 5705 51412
imp 51413 95
imp 51406 51414
imp 5714 51415
+ 51367 118
* 51152 51417
= 175 6043
imp 51419 95
all 51420
imp 51421 95
+ 6048 20
= 809 51423
imp 51424 95
all 51425
imp 51426 95
imp 51427 95
imp 51422 51428
imp 51429 95
* 6043 0
= 51431 8
imp 51432 95
all 51433
imp 51434 95
+ 809 8
= 51436 51423
imp 51437 95
all 51438
imp 51439 95
imp 51440 95
imp 51422 51441
imp 51442 95
imp 51435 51443
imp 51430 51444
all 51445
* 44463 0
= 51447 8
imp 51448 95
all 51449
imp 51450 95
+ 4154 8
= 51452 44469
imp 51453 95
all 51454
imp 51455 95
imp 51456 95
imp 44467 51457
imp 51458 95
imp 51451 51459
imp 44476 51460
all 51461
all 51462
= 4254 548
imp 51464 95
all 51465
imp 51466 95
imp 51467 95
imp 546 51468
imp 51469 95
+ 4254 8
= 51471 548
imp 51472 95
all 51473
imp 51474 95
imp 51475 95
imp 546 51476
imp 51477 95
imp 560 51478
imp 51470 51479
all 51480
all 51481
all 51482
spec 574 598 3284
spec 51483 261 51484
spec 51463 8 51485
spec 51446 0 51486
spec 51416 51418 51487
mp 614 51488 3284
= 50467 51213
imp 51490 95
all 51491
imp 51492 95
* 44392 133
s 51494
= 51402 51495
imp 51496 95
all 51497
imp 51498 95
* 51495 8
= 51402 51500
imp 51501 95
all 51502
imp 51503 95
imp 51499 51504
= 51431 20
imp 51506 95
all 51507
imp 51508 95
= 51431 75
imp 51510 95
all 51511
imp 51512 95
imp 51509 51513
all 51514
spec 351 44249 3284
spec 51515 51152 51516
spec 51505 51417 51517
= 10 598
imp 51519 95
all 51520
imp 51521 95
* 9 605
s 51523
* 51524 0
= 51525 51495
imp 51526 95
all 51527
imp 51528 95
imp 51522 51529
spec 51530 8 3284
mp 597 51531 3284
mp 51493 51518 51532
mp 51401 51489 51533
intro 51534
intro 51535
gen 51536
gen 51537
mp 51228 51397 51538
intro 51539
mp 51231 51237 51540
intro 51541
mp 51199 3284 51542
intro 51543
gen 51544
mp 51160 51181 51545
intro 51546
dne 51547
intro 51548
intro 51549
intro 51550
gen 51551
gen 51552
gen 51553
gen 51554
mp 638 51145 51555
intro 51556
mp 546 3284 3284
intro 51558
intro 51559
mp 554 3284 51560
intro 51561
dne 51562
mp 546 3284 51563
mp 552 3284 3284
intro 51565
intro 51566
mp 554 3284 51567
intro 51568
dne 51569
+ 598 20
= 51571 51182
imp 51572 95
all 51573
imp 51574 95
= 50405 20
imp 51576 95
all 51577
+ 605 118
+ 44285 133
= 51579 51580
imp 51581 95
all 51582
imp 51583 95
* 11 1303
+ 51585 118
= 51571 51586
spec 51582 11 3284
* 21 44280
+ 51589 133
= 36952 51590
* 8 1303
+ 51592 118
= 0 605
refl 598
law 51595
subst 51594 598 51593 3284 51596
* 20 44280
+ 51598 133
+ 51599 0
= 51600 51590
* 44280 8
= 0 51602
refl 50405
law 51604
subst 51603 50405 20 3284 51605
subst 6479 20 50405 51606 6733
+ 51599 51602
= 51608 0
* 133 261
* 0 51610
* 8 51610
* 8 261
+ 51613 118
+ 51612 51614
+ 8 51615
+ 28242 51616
+ 51611 51617
+ 0 51618
= 0 51590
= 51590 0
+ 51612 51613
+ 8 51622
+ 28242 51623
+ 51611 51624
+ 0 51625
+ 51626 118
* 261 598
* 8 51628
* 8 598
* 20 51628
* 20 598
+ 51631 51632
+ 20 51633
+ 51630 51634
+ 51629 51635
+ 8 51636
+ 51637 133
= 51638 0
+ 51625 118
+ 0 51640
+ 51636 133
+ 8 51642
= 51643 11
= 51642 0
+ 51624 118
+ 51611 51646
+ 51635 133
+ 51629 51648
+ 51629 0
= 51649 51650
= 51648 0
+ 51623 118
+ 28242 51653
+ 51634 133
+ 51630 51655
+ 51630 0
= 51656 51657
= 51655 0
+ 51622 118
+ 8 51660
+ 51633 133
+ 20 51662
= 51663 28
+ 51633 0
+ 51632 0
+ 51631 51666
= 51665 51667
* 598 605
* 118 51669
+ 51670 8
+ 51671 0
+ 51670 11
= 51672 51673
all 51674
spec 26 51612 3284
spec 51675 51613 51676
spec 51668 118 51677
refl 51661
law 51679
subst 51664 51660 51615 51678 51680
+ 51634 0
+ 20 51665
= 51682 51683
spec 37071 51622 37072
spec 51684 118 51685
subst 51659 51661 51616 51681 51686
refl 51654
law 51688
subst 51658 51653 51616 51687 51689
+ 51635 0
+ 51630 51682
= 51691 51692
* 20 605
+ 51694 8
+ 51695 0
+ 51694 11
= 51696 51697
all 51698
spec 26 28242 3284
spec 51699 51623 51700
spec 51693 118 51701
subst 51652 51654 51617 51690 51702
refl 51647
law 51704
subst 51651 51646 51617 51703 51705
+ 51636 0
+ 51629 51691
= 51707 51708
* 20 51669
+ 51710 8
+ 51711 0
+ 51710 11
= 51712 51713
all 51714
spec 26 51611 3284
spec 51715 51624 51716
spec 51709 118 51717
subst 51645 51647 51618 51706 51718
refl 51641
law 51720
subst 51644 51640 51618 51719 51721
+ 51637 0
+ 8 51707
= 51723 51724
spec 25 51625 3448
spec 51725 118 51726
subst 51639 51641 51619 51722 51727
= 51590 44320
= 51589 0
+ 51610 261
+ 57 51731
* 16 51732
+ 51628 598
+ 57 51734
* 269 51735
= 51736 0
+ 51611 28242
+ 0 51738
+ 51739 51623
+ 51629 51630
+ 8 51741
+ 51742 51634
= 51743 0
+ 51738 51623
+ 0 51745
+ 51741 51634
+ 8 51747
= 51748 11
+ 51741 0
+ 51629 51657
= 51750 51751
spec 51715 28242 51716
spec 51752 51623 51753
refl 51746
law 51755
subst 51749 51745 51625 51754 51756
+ 51742 0
+ 8 51750
= 51758 51759
spec 25 51738 3448
spec 51760 51623 51761
subst 51744 51746 51626 51757 51762
* 0 51732
* 8 51732
+ 51764 51765
* 8 51735
* 20 51735
+ 51767 51768
= 51769 0
+ 51739 51765
+ 51742 51768
= 51772 51758
= 51768 0
* 8 57
* 8 51731
+ 51775 51776
* 20 51734
+ 36987 51778
= 51779 0
+ 8 51776
+ 20 51778
= 51782 28
+ 51628 0
* 20 51784
+ 51631 76
= 51785 51786
all 46580
spec 80 8 3284
spec 51788 51610 51789
spec 51787 261 51790
refl 51781
law 51792
subst 51783 51776 51622 51791 51793
+ 0 51778
= 51779 51795
spec 59 8 3284
refl 51777
law 51798
subst 51796 51775 8 51797 51799
subst 51780 51781 51623 51794 51800
* 20 222
+ 36987 76
= 51802 51803
spec 51788 57 51789
spec 51804 51731 51805
subst 51774 51777 51623 51801 51806
refl 51771
law 51808
subst 51773 51765 51623 51807 51809
+ 0 51768
= 51769 51811
= 51767 0
* 0 51731
+ 58 51814
* 8 51734
+ 51775 51816
= 51817 0
+ 0 51814
+ 8 51816
= 51820 11
* 8 51784
+ 51629 65
= 51822 51823
spec 80 0 3284
spec 79 51610 51825
spec 51824 261 51826
refl 51819
law 51828
subst 51821 51814 51738 51827 51829
+ 0 51816
= 51817 51831
spec 59 0 3284
refl 51815
law 51834
subst 51832 58 0 51833 51835
subst 51818 51819 51739 51830 51836
* 8 222
+ 51775 65
= 51838 51839
spec 79 57 51825
spec 51840 51731 51841
subst 51813 51815 51739 51837 51842
refl 51766
law 51844
subst 51812 51764 51739 51843 51845
subst 51770 51771 51740 51810 51846
* 269 0
+ 65 76
= 51848 51849
spec 86 0 3284
spec 85 8 51851
spec 51850 51732 51852
subst 51737 51766 51740 51847 51853
subst 51737 51740 51626 51763 51854
* 16 1303
* 269 44280
= 51857 51848
= 44280 0
+ 51731 57
+ 51734 57
= 51861 0
+ 57 261
+ 51610 51863
+ 51628 222
+ 57 51784
= 51865 51866
+ 51669 11
+ 51669 0
+ 8 51869
= 51868 51870
all 51871
spec 37 51610 3284
spec 51872 57 51873
spec 51867 261 51874
+ 261 57
+ 51610 51876
+ 598 57
+ 51628 51878
= 51879 51784
+ 0 598
= 4408 51881
spec 18 261 3284
spec 51882 57 51883
refl 51877
law 51885
subst 51880 51876 51863 51884 51886
+ 51734 0
+ 51628 4408
= 51888 51889
+ 51669 8
+ 51891 0
= 51892 51868
all 51893
spec 26 51610 3284
spec 51894 261 51895
spec 51890 57 51896
subst 51862 51877 51864 51887 51897
subst 51862 51864 51732 51875 51898
s 51731
= 0 51861
+ 51731 1
s 51902
+ 51734 1
s 51904
= 51905 199
add0 51731
law 51907
refl 51903
law 51909
subst 51906 51902 51731 51908 51910
addS 51731 1
law 51912
subst 51862 51903 51900 51911 51913
refl 51860
law 51915
subst 51901 51860 51900 51914 51916
= 44280 199
= 44279 0
* 46037 261
* 51863 598
= 51921 0
+ 261 51610
spec 51882 51610 51883
+ 43206 51610
+ 43158 51628
+ 0 51628
= 51926 51927
spec 62 261 3284
refl 51925
law 51930
subst 51928 43206 261 51929 51931
* 51863 0
+ 61 28791
= 51933 51934
spec 3479 133 3480
spec 51935 261 51936
subst 51922 51925 51923 51932 51937
subst 51922 51923 51731 51924 51938
= 44279 5465
= 649 0
= 4389 50567
spec 18 133 3284
spec 51942 57 51943
= 0 51876
= 51876 0
+ 261 1
s 51947
= 51948 199
add0 133
law 51950
refl 46073
law 51952
subst 51949 46072 133 51951 51953
addS 133 1
law 51955
subst 51946 46073 647 51954 51956
refl 46067
law 51958
subst 51945 46067 647 51957 51959
subst 51941 46067 46037 51944 51960
refl 1302
law 51962
subst 51940 647 46037 51961 51963
subst 51919 51920 51731 51939 51964
refl 1303
law 51966
subst 51918 1302 51731 51965 51967
subst 51859 51900 51860 51917 51968
subst 51859 51860 51732 51899 51969
refl 51856
law 51971
subst 51858 1303 51732 51970 51972
= 51589 44285
refl 51585
law 51975
subst 51974 11 16 46593 51976
subst 51730 51856 51733 51973 51977
subst 51730 51733 51626 51855 51978
refl 51586
law 51980
subst 51729 51585 51626 51979 51981
subst 51621 51627 51619 51728 51982
subst 51620 51586 51619 51983 51981
+ 51616 51739
+ 51632 133
+ 51631 51986
+ 20 51987
+ 51988 51742
= 51989 0
+ 28242 51615
+ 51611 51991
+ 0 51992
+ 8 51993
+ 51630 51987
+ 51629 51995
+ 8 51996
+ 20 51997
= 51998 0
+ 8 51992
+ 0 52000
+ 20 51996
+ 8 52002
= 52003 11
= 52002 0
+ 8 51991
+ 51611 52006
+ 20 51995
+ 51629 52008
= 52009 51650
+ 20 51657
+ 51630 28
= 52011 52012
spec 37054 28242 37055
spec 52013 51615 52014
refl 52007
law 52016
subst 52010 52006 51617 52015 52017
+ 20 51650
+ 51629 28
= 52019 52020
spec 37054 51611 37055
spec 52021 51991 52022
subst 52005 52007 51618 52018 52023
refl 52001
law 52025
subst 52004 52000 51618 52024 52026
spec 35 51992 46589
subst 51999 52001 51619 52027 52028
+ 51615 51739
+ 8 52030
+ 51987 51742
+ 20 52032
= 52033 28
= 52032 0
+ 28242 51614
+ 51611 52036
+ 0 52037
+ 51612 52038
+ 51630 51986
+ 51629 52040
+ 8 52041
+ 51631 52042
= 52043 0
+ 51612 52037
+ 0 52045
+ 51631 52041
+ 8 52047
= 52048 11
= 52047 0
+ 51612 52036
+ 51611 52051
+ 51631 52040
+ 51629 52053
= 52054 51650
+ 51631 51657
+ 51631 0
+ 51630 52057
= 52056 52058
+ 51670 0
+ 8 52060
= 51673 52061
all 52062
spec 37 51612 3284
spec 52063 28242 52064
spec 52059 51614 52065
refl 52052
law 52067
subst 52055 52051 51991 52066 52068
+ 51631 51650
+ 51629 52057
= 52070 52071
spec 52063 51611 52064
spec 52072 52036 52073
subst 52050 52052 51992 52069 52074
refl 52046
law 52076
subst 52049 52045 51992 52075 52077
+ 51631 11
+ 8 52057
= 52079 52080
spec 52063 0 52064
spec 52081 52037 52082
subst 52044 52046 51993 52078 52083
+ 51614 51739
+ 51612 52085
+ 51986 51742
+ 51631 52087
= 52088 52057
= 52087 0
+ 28242 118
+ 51611 52091
+ 0 52092
+ 51613 52093
+ 51630 133
+ 51629 52095
+ 8 52096
+ 51632 52097
= 52098 0
+ 51613 52092
+ 0 52100
+ 51632 52096
+ 8 52102
= 52103 11
= 52102 0
+ 51613 52091
+ 51611 52106
+ 51632 52095
+ 51629 52108
= 52109 51650
+ 51632 51657
+ 51630 51666
= 52111 52112
* 118 605
+ 52114 11
+ 52114 0
+ 8 52116
= 52115 52117
all 52118
spec 37 51613 3284
spec 52119 28242 52120
spec 52113 118 52121
refl 52107
law 52123
subst 52110 52106 52036 52122 52124
+ 51632 51650
+ 51629 51666
= 52126 52127
spec 52119 51611 52120
spec 52128 52091 52129
subst 52105 52107 52037 52125 52130
refl 52101
law 52132
subst 52104 52100 52037 52131 52133
+ 51632 11
+ 8 51666
= 52135 52136
spec 52119 0 52120
spec 52137 52092 52138
subst 52099 52101 52038 52134 52139
+ 118 51739
+ 51613 52141
+ 133 51742
+ 51632 52143
= 52144 51666
= 52143 0
+ 118 51738
+ 0 52147
+ 133 51741
+ 8 52149
= 52150 11
= 52149 0
+ 118 28242
+ 51611 52153
+ 133 51630
+ 51629 52155
= 52156 51650
spec 46064 28242 46065
refl 52154
law 52159
subst 52157 52153 52091 52158 52160
+ 133 51650
+ 51629 134
= 52162 52163
spec 46838 51611 46839
spec 52164 28242 52165
subst 52152 52154 52092 52161 52166
refl 52148
law 52168
subst 52151 52147 52092 52167 52169
spec 36981 51738 46845
subst 52146 52148 52093 52170 52171
refl 52142
law 52173
subst 52145 52141 52093 52172 52174
+ 51986 0
+ 51632 134
= 52176 52177
+ 52114 8
+ 52179 0
= 52180 52115
all 52181
spec 26 51613 3284
spec 52182 118 52183
spec 52178 51739 52184
subst 52090 52142 52094 52175 52185
subst 52090 52094 52038 52140 52186
refl 52086
law 52188
subst 52089 52085 52038 52187 52189
+ 51987 0
+ 51631 52176
= 52191 52192
spec 51675 51614 51676
spec 52193 51739 52194
subst 52035 52086 52039 52190 52195
subst 52035 52039 51993 52084 52196
refl 52031
law 52198
subst 52034 52030 51993 52197 52199
+ 51988 0
+ 20 52191
= 52201 52202
spec 37071 51615 37072
spec 52203 51739 52204
subst 51990 52031 51994 52200 52205
subst 51990 51994 51619 52029 52206
+ 51616 50405
+ 51988 51602
= 52209 52201
= 51602 0
* 51732 0
* 51735 8
= 52213 0
* 51731 0
+ 61 52215
* 51734 8
+ 223 52217
= 52218 0
+ 0 52215
+ 8 52217
= 52221 11
= 52217 0
* 51610 0
+ 52224 28791
* 51628 8
* 598 8
+ 52226 52227
= 52228 0
+ 51611 28791
+ 51629 52227
= 52231 51650
spec 6715 0 6716
refl 52230
law 52234
subst 52232 28791 28242 52233 52235
+ 0 52227
= 52228 52237
= 52226 0
* 133 28242
* 261 51630
= 52241 0
* 45895 261
* 51613 0
* 8 28791
= 52244 52245
spec 92 0 3284
spec 91 133 52247
spec 52246 261 52248
* 37018 261
* 46120 598
= 52251 5465
spec 28792 0 28793
refl 52250
law 52254
subst 52252 37018 45895 52253 52255
= 0 52251
* 46120 0
* 261 65
= 52258 52259
* 52227 0
* 598 65
= 52261 52262
all 52263
spec 92 133 3284
spec 52264 0 52265
spec 52260 261 52266
subst 52257 52250 52240 52267 52255
subst 52242 52250 52243 52256 52268
subst 52242 52243 51611 52249 52269
* 133 28791
* 261 52227
= 52272 28791
refl 52271
law 52274
subst 52273 28791 28242 52233 52275
* 51628 0
* 261 6714
= 52277 52278
spec 52264 261 52265
spec 52279 0 52280
subst 52239 52271 52240 52276 52281
subst 52239 52240 51611 52270 52282
refl 52225
law 52284
subst 52238 52224 51611 52283 52285
subst 52229 52230 51738 52236 52286
* 51734 0
+ 52277 6714
= 52288 52289
* 51891 0
* 51669 0
+ 52292 65
= 52291 52293
all 52294
spec 86 51610 3284
spec 52295 261 52296
spec 52290 0 52297
subst 52223 52225 51738 52287 52298
refl 52220
law 52300
subst 52222 52215 51738 52299 52301
+ 0 52217
= 52218 52303
refl 52216
law 52305
subst 52304 61 0 3464 52306
subst 52219 52220 51739 52302 52307
* 51735 0
+ 61 52288
= 52309 52310
spec 3479 51731 3480
spec 52311 0 52312
subst 52214 52216 51739 52308 52313
= 51602 70
subst 52315 1303 51732 51970 51605
subst 52211 52212 51739 52314 52316
refl 52208
law 52318
subst 52210 50405 51739 52317 52319
+ 0 51602
= 51608 52321
= 51599 0
= 51599 44320
= 51598 0
= 51598 76
refl 51592
law 52327
subst 52326 1303 51732 51970 52328
subst 52325 51765 51623 51807 52329
refl 51593
law 52331
subst 52324 51592 51623 52330 52332
subst 52323 51653 51616 51687 52333
+ 51593 50405
refl 52335
law 52336
subst 52322 51593 51616 52334 52337
subst 51609 52208 51985 52320 52338
subst 51609 51985 51619 52207 52339
subst 51609 51619 51586 51984 52340
subst 51601 50405 20 51607 52341
subst 51591 51593 598 51597 52342
mp 51587 51588 52343
intro 52344
mp 51584 3284 52345
intro 52346
gen 52347
mp 51578 3284 52348
intro 52349
dne 52350
mp 51575 3284 52351
intro 52352
gen 52353
mp 551 51570 52354
intro 52355
dne 52356
mp 565 51564 52357
intro 52358
intro 52359
intro 52360
gen 52361
gen 52362
gen 52363
gen 52364
gen 52365
mp 575 51557 52366
intro 52367
* 133 118
+ 52369 20
* 752 52370
+ 118 52371
= 52372 0
* 0 45883
* 0 36651
* 118 118
* 20 52376
* 0 52377
+ 20 36651
+ 8 52379
+ 52378 52380
+ 52375 52381
+ 52374 52382
+ 70 52383
* 8 52370
+ 52385 118
* 52386 647
+ 52387 20
= 0 52388
= 52388 0
+ 52378 52379
+ 52375 52391
+ 52374 52392
+ 70 52393
+ 52394 8
* 8 45888
* 8 36681
* 133 133
* 118 52398
* 8 52399
+ 118 36681
+ 52400 52401
+ 52397 52402
+ 52396 52403
+ 36641 52404
+ 52405 20
= 52406 0
+ 52393 8
+ 70 52408
+ 52404 20
+ 36641 52410
= 52411 36813
= 52410 0
+ 52392 8
+ 52374 52414
+ 52403 20
+ 52396 52416
+ 52396 0
= 52417 52418
= 52416 0
+ 52391 8
+ 52375 52421
+ 52402 20
+ 52397 52423
+ 52397 0
= 52424 52425
= 52423 0
+ 52379 8
+ 52378 52428
+ 52401 20
+ 52400 52430
+ 52400 0
= 52431 52432
= 52430 0
+ 20 36738
spec 46781 36651 46782
+ 20 36875
+ 36681 20
+ 118 52438
= 52439 119
+ 0 36681
= 36683 52441
spec 18 36651 3284
spec 52442 8 52443
refl 52437
law 52445
subst 52440 36875 36738 52444 52446
+ 52401 0
+ 118 36683
= 52448 52449
spec 46885 36651 46886
spec 52450 8 52451
subst 52434 52437 52435 52447 52452
subst 52434 52435 52380 52436 52453
refl 52429
law 52455
subst 52433 52428 52380 52454 52456
+ 52402 0
+ 52400 52448
= 52458 52459
* 261 261
* 133 52461
* 20 52462
+ 52463 8
+ 52464 0
+ 52463 11
= 52465 52466
all 52467
spec 26 52378 3284
spec 52468 52379 52469
spec 52460 8 52470
subst 52427 52429 52381 52457 52471
refl 52422
law 52473
subst 52426 52421 52381 52472 52474
+ 52403 0
+ 52397 52458
= 52476 52477
* 20 51610
+ 52479 8
+ 52480 0
+ 52479 11
= 52481 52482
all 52483
spec 26 52375 3284
spec 52484 52391 52485
spec 52478 8 52486
subst 52420 52422 52382 52475 52487
refl 52415
law 52489
subst 52419 52414 52382 52488 52490
+ 52404 0
+ 52396 52476
= 52492 52493
* 118 261
* 20 52495
+ 52496 8
+ 52497 0
+ 52496 11
= 52498 52499
all 52500
spec 26 52374 3284
spec 52501 52392 52502
spec 52494 8 52503
subst 52413 52415 52383 52491 52504
refl 52409
law 52506
subst 52412 52408 52383 52505 52507
+ 52405 0
+ 36641 52492
= 52509 52510
+ 36875 0
= 52512 36749
all 52513
spec 26 70 3284
spec 52514 52393 52515
spec 52511 8 52516
subst 52407 52409 52384 52508 52517
= 52388 45
= 52387 0
+ 52375 20
+ 70 52521
* 52522 46035
+ 52397 118
+ 36641 52524
* 52525 46037
= 52526 0
+ 70 52374
+ 52528 52392
+ 36641 52396
+ 52530 0
+ 36641 52418
= 52531 52532
spec 52514 52374 52515
spec 52533 52392 52534
* 70 46035
* 52521 46035
+ 52536 52537
* 36641 46037
* 52524 46037
+ 52539 52540
= 52541 0
+ 52528 52537
+ 52530 52540
= 52544 52531
= 52540 0
+ 52375 52378
+ 52547 52379
+ 52397 52400
+ 52549 0
+ 52397 52432
= 52550 52551
spec 52484 52378 52485
spec 52552 52379 52553
* 52375 46035
* 20 46035
+ 52555 52556
* 52397 46037
* 118 46037
+ 52558 52559
= 52560 0
+ 52547 52556
+ 52549 52559
= 52563 52550
= 52559 0
+ 36987 36651
+ 36990 36681
= 52567 52441
refl 52566
law 52569
subst 52568 36987 20 37031 52570
spec 37038 118 37039
subst 52565 52566 52379 52571 52572
refl 52562
law 52574
subst 52564 52556 52379 52573 52575
+ 0 52559
= 52560 52577
= 52558 0
* 52375 57
* 52375 118
+ 52580 52581
* 52397 57
* 52397 133
+ 52583 52584
= 52585 0
+ 52375 52581
+ 52397 52584
= 52588 52425
= 52584 0
* 36651 118
* 0 52591
* 36681 133
* 8 52593
= 52594 65
* 36681 0
* 118 37018
= 52596 52597
* 37017 0
* 133 65
= 52599 52600
all 52601
spec 92 20 3284
spec 52602 118 52603
spec 52598 118 52604
refl 52592
law 52606
subst 52595 52591 52377 52605 52607
* 52397 0
* 8 52596
= 52609 52610
spec 91 36651 52247
spec 52611 118 52612
subst 52590 52592 52378 52608 52613
refl 52587
law 52615
subst 52589 52581 52378 52614 52616
+ 0 52584
= 52585 52618
spec 59 52375 3284
refl 52582
law 52621
subst 52619 52580 52375 52620 52622
subst 52586 52587 52547 52617 52623
* 52397 222
+ 52583 52609
= 52625 52626
* 52479 11
* 52479 8
* 52479 0
+ 52629 52630
= 52628 52631
all 52632
spec 80 52375 3284
spec 52633 57 52634
spec 52627 118 52635
subst 52579 52582 52547 52624 52636
refl 52557
law 52638
subst 52578 52555 52547 52637 52639
subst 52561 52562 52548 52576 52640
* 52524 0
+ 52609 340
= 52642 52643
* 52480 0
+ 52630 65
= 52645 52646
all 52647
spec 86 52375 3284
spec 52648 20 52649
spec 52644 46035 52650
subst 52546 52557 52548 52641 52651
subst 52546 52548 52392 52554 52652
refl 52543
law 52654
subst 52545 52537 52392 52653 52655
+ 0 52540
= 52541 52657
= 52539 0
* 70 57
* 70 118
+ 52660 52661
* 36641 57
* 36641 133
+ 52663 52664
= 52665 0
+ 70 52661
+ 36641 52664
= 52668 36813
* 36641 0
* 8 76
= 52670 52671
spec 91 8 52247
spec 52672 118 52673
refl 52667
law 52675
subst 52669 52661 52374 52674 52676
+ 0 52664
= 52665 52678
spec 59 70 3284
refl 52662
law 52681
subst 52679 52660 70 52680 52682
subst 52666 52667 52528 52677 52683
* 36641 222
+ 52663 52670
= 52685 52686
* 36651 11
* 36651 8
* 36651 0
+ 52689 52690
= 52688 52691
all 52692
spec 80 70 3284
spec 52693 57 52694
spec 52687 118 52695
subst 52659 52662 52528 52684 52696
refl 52538
law 52698
subst 52658 52536 52528 52697 52699
subst 52542 52543 52529 52656 52700
* 52525 0
+ 52670 52642
= 52702 52703
* 36875 0
+ 52690 65
= 52705 52706
all 52707
spec 86 70 3284
spec 52708 52521 52709
spec 52704 46035 52710
subst 52527 52538 52529 52701 52711
subst 52527 52529 52394 52535 52712
* 52522 385
* 52525 647
= 52715 52702
refl 52714
law 52717
subst 52716 385 46035 46086 52718
* 0 647
= 52387 52720
= 52386 0
+ 70 52375
+ 52723 20
+ 36641 52397
+ 52725 0
+ 36641 52425
= 52726 52727
spec 52514 52375 52515
spec 52728 20 52729
= 52386 36952
= 52385 0
* 0 36738
* 8 28
+ 36641 65
= 52734 52735
spec 79 8 51825
spec 52736 36651 52737
= 52385 65
= 52370 0
= 52370 45
spec 45896 20 45897
refl 531
law 52743
subst 52741 435 36651 52742 52744
subst 52740 36875 36738 52444 52745
refl 534
law 52747
subst 52739 531 36738 52746 52748
subst 52732 52733 52723 52738 52749
refl 535
law 52751
subst 52731 534 52723 52750 52752
subst 52722 52724 52522 52730 52753
refl 536
law 52755
subst 52721 535 52522 52754 52756
subst 52520 52714 52523 52719 52757
subst 52520 52523 52394 52713 52758
refl 537
law 52760
subst 52519 536 52394 52759 52761
subst 52390 52395 52384 52518 52762
subst 52389 537 52384 52763 52761
+ 52378 36738
+ 52375 52765
+ 52374 52766
+ 70 52767
+ 20 52768
+ 20 36681
+ 52400 52770
+ 52397 52771
+ 52396 52772
+ 36641 52773
+ 118 52774
= 52775 0
+ 20 52767
+ 70 52777
+ 118 52773
+ 36641 52779
= 52780 36813
= 52779 0
+ 20 52766
+ 52374 52783
+ 118 52772
+ 52396 52785
= 52786 52418
= 52785 0
+ 20 52765
+ 52375 52789
+ 118 52771
+ 52397 52791
= 52792 52425
= 52791 0
+ 52378 52435
+ 118 52770
+ 52400 52796
= 52797 52432
refl 52795
law 52799
subst 52798 52435 52380 52436 52800
+ 118 52432
+ 52400 119
= 52802 52803
spec 36982 52378 36983
spec 52804 36738 52805
subst 52794 52795 52381 52801 52806
refl 52790
law 52808
subst 52793 52789 52381 52807 52809
+ 118 52425
+ 52397 119
= 52811 52812
spec 36982 52375 36983
spec 52813 52765 52814
subst 52788 52790 52382 52810 52815
refl 52784
law 52817
subst 52787 52783 52382 52816 52818
+ 118 52418
+ 52396 119
= 52820 52821
spec 36982 52374 36983
spec 52822 52766 52823
subst 52782 52784 52383 52819 52824
refl 52778
law 52826
subst 52781 52777 52383 52825 52827
+ 118 36813
+ 36641 119
= 52829 52830
spec 36982 70 36983
spec 52831 52767 52832
subst 52776 52778 52384 52828 52833
= 52372 119
= 52371 0
+ 0 36816
+ 57 52837
* 52838 36738
* 8 133
+ 8 52840
+ 57 52841
* 52842 52770
= 52843 0
+ 52374 52547
+ 70 52845
+ 36738 52846
+ 52396 52549
+ 36641 52848
+ 52770 52849
= 52850 0
+ 52378 36651
+ 52375 52852
+ 52374 52853
+ 70 52854
+ 8 52855
+ 52400 36681
+ 52397 52857
+ 52396 52858
+ 36641 52859
+ 20 52860
= 52861 0
+ 8 52854
+ 70 52863
+ 20 52859
+ 36641 52865
= 52866 36813
= 52865 0
+ 8 52853
+ 52374 52869
+ 20 52858
+ 52396 52871
= 52872 52418
= 52871 0
+ 8 52852
+ 52375 52875
+ 20 52857
+ 52397 52877
= 52878 52425
+ 20 52432
+ 52400 28
= 52880 52881
spec 37054 52378 37055
spec 52882 36651 52883
refl 52876
law 52885
subst 52879 52875 52765 52884 52886
+ 20 52425
+ 52397 28
= 52888 52889
spec 37054 52375 37055
spec 52890 52852 52891
subst 52874 52876 52766 52887 52892
refl 52870
law 52894
subst 52873 52869 52766 52893 52895
+ 20 52418
+ 52396 28
= 52897 52898
spec 37054 52374 37055
spec 52899 52853 52900
subst 52868 52870 52767 52896 52901
refl 52864
law 52903
subst 52867 52863 52767 52902 52904
+ 20 36813
+ 36641 28
= 52906 52907
spec 37054 70 37055
spec 52908 52854 52909
subst 52862 52864 52768 52905 52910
+ 36651 52846
+ 8 52912
+ 36681 52849
+ 20 52914
= 52915 28
= 52914 0
+ 36651 52845
+ 70 52918
+ 36681 52848
+ 36641 52920
= 52921 36813
= 52920 0
+ 36651 52547
+ 52374 52924
+ 36681 52549
+ 52396 52926
= 52927 52418
= 52926 0
+ 36651 52378
+ 52375 52930
+ 36681 52400
+ 52397 52932
= 52933 52425
spec 52442 52378 52443
refl 52931
law 52936
subst 52934 52930 52852 52935 52937
+ 36681 52425
+ 52397 36683
= 52939 52940
+ 51610 11
+ 51610 0
+ 8 52943
= 52942 52944
all 52945
spec 37 36651 3284
spec 52946 52375 52947
spec 52941 52378 52948
subst 52929 52931 52853 52938 52949
refl 52925
law 52951
subst 52928 52924 52853 52950 52952
+ 36681 52418
+ 52396 36683
= 52954 52955
spec 52946 52374 52947
spec 52956 52547 52957
subst 52923 52925 52854 52953 52958
refl 52919
law 52960
subst 52922 52918 52854 52959 52961
+ 36681 36813
+ 36641 36683
= 52963 52964
spec 52946 70 52947
spec 52965 52845 52966
subst 52917 52919 52855 52962 52967
refl 52913
law 52969
subst 52916 52912 52855 52968 52970
+ 52770 0
+ 20 36683
= 52972 52973
spec 37071 36651 37072
spec 52974 52846 52975
subst 52851 52913 52856 52971 52976
subst 52851 52856 52768 52911 52977
* 52837 36738
+ 36764 52979
* 57 52770
* 52841 52770
+ 52981 52982
= 52983 0
+ 36738 52979
+ 52770 52982
= 52986 52972
= 52982 0
+ 52374 52378
+ 52723 52989
+ 52396 52400
+ 52725 52991
= 52992 0
+ 52375 52989
+ 70 52994
+ 52397 52991
+ 36641 52996
= 52997 36813
+ 52397 52418
+ 52396 52425
= 52999 53000
+ 52479 0
+ 8 53002
= 52482 53003
all 53004
spec 37 52375 3284
spec 53005 52374 53006
spec 53001 52378 53007
refl 52995
law 53009
subst 52998 52994 52845 53008 53010
spec 52728 52989 52729
subst 52993 52995 52846 53011 53012
* 36816 36738
+ 52733 53014
* 8 52770
* 52840 52770
+ 53016 53017
= 53018 0
+ 52723 53014
+ 52725 53017
= 53021 52726
= 53017 0
* 36816 8
* 36816 36651
+ 53024 53025
* 52840 20
* 52840 36681
+ 53027 53028
= 53029 0
+ 52374 53025
+ 52396 53028
= 53032 52418
= 53028 0
* 118 36651
* 0 53035
* 133 36681
* 8 53037
= 53038 65
= 53037 0
* 435 118
* 52369 133
= 53042 45895
refl 53041
law 53044
subst 53043 435 36651 52742 53045
= 0 53042
* 52369 0
* 133 340
= 53048 53049
all 52260
spec 92 118 3284
spec 53051 20 53052
spec 53050 118 53053
subst 53047 53041 53035 53054 53045
subst 53040 53041 52591 53046 53055
subst 53040 52591 52377 52605 53056
refl 53036
law 53058
subst 53039 53035 52377 53057 53059
* 52840 0
* 8 37018
= 53061 53062
spec 91 118 52247
spec 53063 36651 53064
subst 53034 53036 52378 53060 53065
refl 53031
law 53067
subst 53033 53025 52378 53066 53068
+ 0 53028
= 53029 53070
= 53027 0
* 0 154
* 8 152
= 53074 65
refl 53073
law 53076
subst 53075 154 45883 45898 53077
spec 53063 8 53064
subst 53072 53073 52374 53078 53079
refl 53026
law 53081
subst 53071 53024 52374 53080 53082
subst 53030 53031 52989 53069 53083
* 52840 28
+ 53027 53061
= 53085 53086
* 20 261
* 53088 11
* 53088 8
* 53088 0
+ 53090 53091
= 53089 53092
all 53093
spec 80 36816 3284
spec 53094 8 53095
spec 53087 36651 53096
subst 53023 53026 52989 53084 53097
refl 53020
law 53099
subst 53022 53014 52989 53098 53100
+ 0 53017
= 53018 53102
refl 53015
law 53104
subst 53103 52733 52723 52738 53105
subst 53019 53020 52990 53101 53106
* 52841 0
+ 65 53061
= 53108 53109
spec 85 36816 51851
spec 53110 36738 53111
subst 52988 53015 52990 53107 53112
subst 52988 52990 52846 53013 53113
refl 52985
law 53115
subst 52987 52979 52846 53114 53116
+ 0 52982
= 52983 53118
= 52981 0
* 57 36681
+ 37081 53121
= 53122 0
+ 20 53121
= 53124 28
spec 62 36651 3284
refl 36777
law 53127
subst 53125 36773 36651 53126 53128
+ 0 53121
= 53122 53130
refl 36774
law 53132
subst 53131 223 8 37086 53133
subst 53123 36777 36738 53129 53134
* 57 28
+ 37081 61
= 53136 53137
spec 36792 8 36793
spec 53138 36651 53139
subst 53120 36774 36738 53135 53140
refl 52980
law 53142
subst 53119 36764 36738 53141 53143
subst 52984 52985 52847 53117 53144
* 52842 0
+ 61 53108
= 53146 53147
spec 3479 52837 3480
spec 53148 36738 53149
subst 52844 52980 52847 53145 53150
subst 52844 52847 52768 52978 53151
* 52838 531
* 52842 52370
= 53154 53146
refl 53153
law 53156
subst 53155 531 36738 52746 53157
* 0 52370
= 52371 53159
= 752 0
+ 52837 57
+ 52841 57
= 53163 0
+ 57 36816
+ 0 53165
spec 3432 36816 3434
+ 36816 57
+ 0 53168
+ 52840 57
+ 8 53170
= 53171 11
+ 52840 0
+ 0 52840
= 53173 53174
spec 18 36816 3284
spec 53175 57 53176
refl 53169
law 53178
subst 53172 53168 53165 53177 53179
+ 52841 0
+ 8 53173
= 53181 53182
spec 25 36816 3448
spec 53183 57 53184
subst 53164 53169 53166 53180 53185
subst 53164 53166 52838 53167 53186
s 52837
= 0 53163
+ 52837 1
s 53190
+ 52841 1
s 53192
= 53193 199
add0 52837
law 53195
refl 53191
law 53197
subst 53194 53190 52837 53196 53198
addS 52837 1
law 53200
subst 53164 53191 53188 53199 53201
refl 53162
law 53203
subst 53189 53162 53188 53202 53204
= 752 199
= 654 0
* 46035 0
* 46037 8
= 53209 0
+ 61 340
+ 223 37017
= 53212 0
+ 0 340
+ 8 37017
= 53215 11
spec 45896 0 45897
refl 53214
law 53218
subst 53216 340 36816 53217 53219
+ 0 37017
= 53212 53221
refl 53211
law 53223
subst 53222 61 0 3464 53224
subst 53213 53214 52837 53220 53225
spec 46057 0 46058
subst 53210 53211 52837 53226 53227
= 654 70
refl 390
law 53230
subst 53229 385 46035 46086 53231
subst 53207 53208 52837 53228 53232
refl 530
law 53234
subst 53206 390 52837 53233 53235
subst 53161 53188 53162 53205 53236
subst 53161 53162 52838 53187 53237
refl 532
law 53239
subst 53160 530 52838 53238 53240
subst 52836 53153 52839 53158 53241
subst 52836 52839 52768 53152 53242
refl 533
law 53244
subst 52835 532 52768 53243 53245
subst 52373 52769 52384 52834 53246
subst 52373 52384 537 52764 53247
gen 53248
gen 53249
gen 53250
gen 53251
mp 542 52368 53252
intro 53253
imp 509 51156
all 53255
imp 53256 95
all 53257
imp 53258 95
imp 210 53259
all 53260
spec 53260 0 3284
spec 98 0 3284
mp 98 53262 53263
intro 53264
imp 389 51156
all 53266
imp 53267 95
all 53268
imp 53269 95
imp 465 53270
imp 53260 53271
all 53272
= 10 1
imp 53274 95
all 53275
imp 53276 95
imp 53277 520
all 53278
imp 53279 95
all 53280
imp 53281 95
imp 103 53282
ind 53260
* 9 118
s 53285
* 53286 0
* 243 1
s 53288
= 53287 53289
imp 53290 95
all 53291
imp 53292 95
imp 53277 53293
all 53294
spec 53280 1 3284
spec 187 0 3284
imp 103 192
imp 241 53298
spec 3413 1 3414
spec 53299 0 53300
mp 53277 53301 3284
mp 103 53302 4007
mp 186 53297 53303
intro 53304
dne 53305
intro 53306
gen 53307
mp 53295 53296 53308
intro 53309
intro 53310
mp 53283 53284 53311
spec 50364 8 50365
mp 108 53313 50367
mp 465 53314 3284
mp 210 3284 53315
= 10 647
imp 53317 95
all 53318
imp 53319 95
* 44280 20
s 53321
= 51164 53322
imp 53323 95
all 53324
imp 53325 95
imp 53320 53326
all 53327
imp 53328 95
all 53329
imp 53330 95
* 470 8
= 53332 51366
imp 53333 95
all 53334
imp 53335 95
imp 53336 95
all 53337
= 119 118
imp 53339 95
all 53340
imp 53341 95
* 600 8
= 53343 51377
imp 53344 95
all 53345
imp 53346 95
imp 53347 95
all 53348
imp 53349 95
imp 51149 53350
imp 51305 53351
imp 49858 53352
imp 4397 53353
imp 49428 49901
imp 331 53355
all 53356
* 771 8
s 51402
= 53358 53359
imp 53360 95
all 53361
imp 53362 95
imp 53363 95
all 53364
imp 53365 95
imp 465 53366
imp 49982 53367
imp 53357 53368
imp 4407 53369
all 53370
= 65 776
imp 53372 95
all 53373
imp 53374 95
imp 450 53375
imp 331 53376
all 53377
* 804 8
* 5737 0
s 53380
= 53379 53381
imp 53382 95
all 53383
imp 53384 95
imp 53385 95
all 53386
imp 53387 95
imp 465 53388
imp 461 53389
imp 53378 53390
imp 4672 53391
all 53392
all 53393
spec 486 118 3284
spec 53394 20 53395
spec 53371 20 53396
spec 53354 8 53397
mp 446 53398 3284
mp 457 53399 3284
spec 98 20 3284
mp 53342 53400 53401
mp 826 53402 3284
= 10 649
imp 53404 95
all 53405
imp 53406 95
* 44392 20
s 53408
= 51525 53409
imp 53410 95
all 53411
imp 53412 95
imp 53407 53413
all 53414
imp 53415 95
all 53416
imp 53417 95
= 10 881
imp 53419 95
all 53420
imp 53421 95
* 50122 0
* 44434 20
s 53424
= 53423 53425
imp 53426 95
all 53427
imp 53428 95
imp 53422 53429
all 53430
imp 53431 95
all 53432
imp 53433 95
* 133 53409
+ 53435 20
* 44392 53436
s 53437
= 51525 53438
imp 53439 95
all 53440
imp 53441 95
imp 53407 53442
all 53443
* 20 51366
+ 53445 0
spec 53432 53446 3284
* 804 0
= 53448 8
imp 53449 95
all 53450
imp 53451 95
s 51602
* 51213 53453
* 118 53453
+ 53455 8
* 44280 53456
s 53457
= 0 53438
* 44392 0
s 53460
* 133 53461
+ 53462 0
* 44392 53463
s 53464
* 51495 53461
= 53465 53466
* 44434 0
s 53468
* 8 53469
+ 53470 0
* 44434 53471
s 53472
* 44434 8
s 53474
* 53475 53469
= 53473 53476
all 53477
spec 497 44280 3284
spec 53478 118 53479
spec 53467 8 53480
refl 53458
law 53482
subst 53459 53458 53454 53481 53483
= 0 133
imp 53485 95
* 51495 53409
= 51525 53487
imp 53488 95
all 53489
imp 53490 95
* 44434 261
s 53492
= 53448 53493
imp 53494 95
all 53495
imp 53496 95
* 53493 8
= 53448 53498
imp 53499 95
all 53500
imp 53501 95
imp 53497 53502
= 51447 20
imp 53504 95
all 53505
imp 53506 95
= 51447 75
imp 53508 95
all 53509
imp 53510 95
imp 53507 53511
all 53512
* 199 598
s 53514
spec 351 53515 3284
spec 53513 51213 53516
spec 53503 53453 53517
= 10 261
imp 53519 95
all 53520
imp 53521 95
= 53423 53493
imp 53523 95
all 53524
imp 53525 95
imp 51522 53526
spec 53527 0 3284
spec 215 133 51106
spec 354 0 3284
spec 353 133 53530
mp 53407 53531 3284
mp 49297 53529 53532
mp 53486 53533 3284
mp 53522 53528 53534
mp 51529 53518 53535
mp 53491 3284 53536
intro 53537
* 44434 118
s 53539
* 53493 53540
= 53423 53541
imp 53542 95
all 53543
imp 53544 95
subst 1017 0 133 3284 28408
* 44419 0
= 53547 8
imp 53548 95
all 53549
imp 53550 95
* 53453 51213
= 0 53487
* 51495 0
* 0 51495
= 53554 53555
spec 72 51213 3284
spec 53556 53453 53557
refl 53454
law 53559
subst 53553 53454 53552 53558 53560
* 44377 0
= 53562 53409
imp 53563 95
all 53564
imp 53565 95
= 53547 53540
imp 53567 95
all 53568
imp 53569 95
* 53540 8
= 53547 53571
imp 53572 95
all 53573
imp 53574 95
imp 53570 53575
* 37574 809
s 53577
* 53578 0
= 53579 20
imp 53580 95
all 53581
imp 53582 95
= 53579 75
imp 53584 95
all 53585
imp 53586 95
imp 53583 53587
all 53588
spec 351 4908 3284
spec 53589 53453 53590
spec 53576 51213 53591
* 4908 20
= 53593 53453
spec 53564 20 3284
mp 53594 53595 3284
intro 53596
mp 53566 53592 53597
subst 53551 53552 53454 53561 53598
subst 53545 133 0 53546 53599
mp 53491 3284 53600
intro 53601
mp 53486 53538 53602
intro 53603
dne 53604
subst 53452 53454 53458 53484 53605
intro 53606
gen 53607
mp 53444 53447 53608
intro 53609
mp 53434 3284 53610
intro 53611
gen 53612
mp 53335 3284 53613
intro 53614
dne 53615
mp 53418 3284 53616
intro 53617
gen 53618
mp 53338 53403 53619
intro 53620
dne 53621
mp 53331 3284 53622
intro 53623
gen 53624
mp 53258 53316 53625
intro 53626
dne 53627
intro 53628
intro 53629
gen 53630
mp 53273 53312 53631
mp 53261 53265 53632
intro 53633
intro 53634
gen 53635
gen 53636
mp 529 53254 53637
intro 53638
* 20 45849
+ 53640 8
* 118 53641
s 53642
= 53643 0
* 20 20
* 8 53645
* 0 53646
+ 53647 46524
+ 57 53648
s 435
* 53650 45849
= 0 53651
= 53651 0
+ 57 37098
* 36675 53654
+ 57 36651
* 53656 45884
= 53657 0
+ 53647 36641
+ 53654 53659
* 8 52377
+ 53661 36651
+ 45884 53662
= 53663 0
+ 37098 53659
+ 57 53665
+ 45883 53662
+ 57 53667
= 53668 222
+ 53661 0
+ 45883 53670
+ 53661 46526
= 53671 53672
+ 45888 11
+ 8 45889
= 53674 53675
all 53676
spec 37 37098 3284
spec 53677 53647 53678
spec 53673 36641 53679
refl 53666
law 53681
subst 53669 53665 53648 53680 53682
+ 45884 0
+ 57 46526
= 53684 53685
spec 3513 37098 3514
spec 53686 53659 53687
subst 53664 53666 53649 53683 53688
* 57 53654
* 36641 53654
+ 53690 53691
* 57 45884
* 36651 45884
+ 53693 53694
= 53695 0
+ 53654 53691
+ 45884 53694
= 53698 53684
= 53694 0
+ 36641 53647
spec 36696 53647 36697
* 36641 37098
+ 52663 53703
* 36651 57
* 36651 45883
+ 53705 53706
= 53707 0
+ 36641 53703
+ 36651 53706
= 53710 36678
= 53706 0
* 0 53645
* 8 53713
* 8 52376
* 20 53715
= 53716 0
* 70 53645
spec 52672 53645 52673
* 65 53645
* 75 52376
* 0 52376
= 53721 53722
= 76 37098
spec 72 8 3284
spec 53724 0 53725
refl 53720
law 53727
subst 53723 65 70 53726 53728
= 0 53721
* 154 0
* 118 65
= 53731 53732
all 53733
spec 92 8 3284
spec 53734 0 53735
spec 90 53645 53736
subst 53730 53720 53714 53737 53728
subst 53717 53720 53718 53729 53738
subst 53717 53718 53647 53719 53739
* 20 37098
* 8 53741
* 118 45883
* 20 53743
= 53744 76
= 53743 0
* 37098 20
* 45883 0
* 8 340
= 53748 53749
spec 91 20 52247
spec 53750 20 53751
* 76 20
* 154 118
= 53754 36816
refl 53753
law 53756
subst 53755 76 37098 46547 53757
= 0 53754
spec 52602 0 52603
spec 53733 20 53760
subst 53759 53753 53741 53761 53757
subst 53746 53753 53747 53758 53762
subst 53746 53747 53713 53752 53763
refl 53742
law 53765
subst 53745 53741 53713 53764 53766
* 20 340
= 52690 53768
spec 53734 20 53735
spec 53769 37098 53770
subst 53712 53742 53714 53767 53771
subst 53712 53714 53647 53740 53772
refl 53709
law 53774
subst 53711 53703 53647 53773 53775
+ 0 53706
= 53707 53777
spec 59 36641 3284
refl 53704
law 53780
subst 53778 52663 36641 53779 53781
subst 53708 53709 53701 53776 53782
* 36651 222
+ 53705 52690
= 53784 53785
* 36681 11
* 36681 8
+ 53788 52596
= 53787 53789
all 53790
spec 80 36641 3284
spec 53791 57 53792
spec 53786 37098 53793
subst 53700 53704 53701 53783 53794
subst 53700 53701 53659 53702 53795
refl 53697
law 53797
subst 53699 53691 53659 53796 53798
+ 0 53694
= 53695 53800
= 53693 0
* 57 37098
+ 38700 53803
* 57 45883
+ 38700 53805
= 53806 0
+ 57 53803
+ 57 53805
= 53809 222
spec 62 37098 3284
refl 53808
law 53812
subst 53810 53803 37098 53811 53813
+ 0 53805
= 53806 53815
refl 53804
law 53817
subst 53816 38700 57 38711 53818
subst 53807 53808 53654 53814 53819
spec 38716 37098 38717
subst 53802 53804 53654 53820 53821
refl 53692
law 53823
subst 53801 53690 53654 53822 53824
subst 53696 53697 53660 53799 53825
* 53656 0
+ 61 52690
= 53827 53828
spec 3479 36641 3480
spec 53829 53654 53830
subst 53658 53692 53660 53826 53831
subst 53658 53660 53649 53689 53832
* 36675 488
* 53656 45849
= 53835 53827
= 45849 0
+ 37098 57
+ 0 45883
= 46526 53839
spec 18 37098 3284
spec 53840 57 53841
s 37098
= 0 45887
= 45887 0
+ 37098 1
s 53846
= 45909 199
add0 37098
law 53849
refl 53847
law 53851
subst 53848 53846 37098 53850 53852
addS 37098 1
law 53854
subst 53845 53847 53843 53853 53855
refl 53838
law 53857
subst 53844 53838 53843 53856 53858
= 45849 199
refl 488
law 53861
subst 53860 76 37098 46547 53862
subst 53837 53843 53838 53859 53863
subst 53837 53838 53654 53842 53864
refl 53834
law 53866
subst 53836 488 53654 53865 53867
* 0 45849
= 53651 53869
= 53650 0
s 36641
= 0 36692
= 36692 0
+ 36641 1
s 53875
+ 36651 1
s 53877
= 53878 199
add0 36641
law 53880
refl 53876
law 53882
subst 53879 53875 36641 53881 53883
addS 36641 1
law 53885
subst 53874 53876 53872 53884 53886
refl 36690
law 53888
subst 53873 36690 53872 53887 53889
= 53650 199
refl 493
law 53892
subst 53891 75 36641 36819 53893
subst 53871 53872 36690 53890 53894
subst 53871 36690 36675 36698 53895
refl 494
law 53897
subst 53870 493 36675 53896 53898
subst 53653 53834 53655 53868 53899
subst 53653 53655 53649 53833 53900
subst 53652 494 53649 53901 53898
+ 53648 57
+ 45883 36651
+ 53661 53904
+ 53905 57
= 53906 0
+ 57 46524
+ 53647 53908
+ 53661 222
+ 57 53670
= 53910 53911
* 20 52399
+ 53913 11
+ 53913 0
+ 8 53915
= 53914 53916
all 53917
spec 37 53647 3284
spec 53918 57 53919
spec 53912 46524 53920
+ 46524 57
+ 53647 53922
+ 53904 57
+ 53661 53924
= 53925 53670
= 53924 0
+ 37098 36675
+ 45883 222
= 53929 53685
spec 53677 57 53678
spec 53930 36641 53931
+ 37098 36690
+ 45883 36692
= 53934 46526
refl 53933
law 53936
subst 53935 36690 36675 36698 53937
+ 53904 0
= 53939 46528
+ 45888 8
+ 53941 0
= 53942 53674
all 53943
spec 26 37098 3284
spec 53944 36641 53945
spec 53940 57 53946
subst 53927 53933 53928 53938 53947
subst 53927 53928 53908 53932 53948
refl 53923
law 53950
subst 53926 53922 53908 53949 53951
+ 53905 0
+ 53661 53939
= 53953 53954
+ 53913 8
+ 53956 0
= 53957 53914
all 53958
spec 26 53647 3284
spec 53959 46524 53960
spec 53955 57 53961
subst 53907 53923 53909 53952 53962
subst 53907 53909 53649 53921 53963
s 53648
= 0 53906
+ 53648 1
s 53967
+ 53905 1
s 53969
= 53970 199
add0 53648
law 53972
refl 53968
law 53974
subst 53971 53967 53648 53973 53975
addS 53648 1
law 53977
subst 53907 53968 53965 53976 53978
refl 53903
law 53980
subst 53966 53903 53965 53979 53981
= 53643 199
= 53642 0
* 0 36641
+ 53985 8
+ 0 53986
* 20 53987
* 8 36651
+ 53989 20
+ 8 53990
* 118 53991
= 53992 0
* 20 53986
+ 76 53994
* 118 53990
+ 154 53996
= 53997 0
+ 37098 53994
+ 45883 53996
= 54000 46526
= 53996 0
* 20 53985
+ 54003 75
* 118 53989
+ 54005 435
= 54006 0
+ 53647 75
+ 53661 435
= 54009 53670
refl 54008
law 54011
subst 54010 75 36641 36819 54012
= 54006 37007
= 54005 0
* 20 36641
* 0 54016
* 8 53035
= 54018 65
= 53035 0
* 36641 20
spec 53769 20 53770
* 75 20
= 53041 36816
refl 54023
law 54025
subst 54024 75 36641 36819 54026
= 0 53041
* 435 0
* 118 76
= 54029 54030
spec 52602 8 52603
spec 54031 20 54032
subst 54028 54023 54016 54033 54026
subst 54020 54023 54021 54027 54034
subst 54020 54021 53646 54022 54035
refl 54017
law 54037
subst 54019 54016 53646 54036 54038
* 37098 36641
spec 53750 36641 53751
* 76 36641
* 154 36651
= 54043 52375
refl 54042
law 54045
subst 54044 76 37098 46547 54046
= 0 54043
spec 53733 36641 53760
subst 54048 54042 54003 54049 54046
subst 54015 54042 54040 54047 54050
subst 54015 54040 54017 54041 54051
subst 54015 54017 53647 54039 54052
refl 54004
law 54054
subst 54014 54003 53647 54053 54055
subst 54007 54008 53659 54013 54056
+ 53989 0
* 118 54058
+ 54005 340
= 54059 54060
spec 37021 53985 37022
spec 54061 8 54062
subst 54002 54004 53659 54057 54063
refl 53999
law 54065
subst 54001 53994 53659 54064 54066
+ 0 53996
= 53997 54068
refl 53995
law 54070
subst 54069 76 37098 46547 54071
subst 53998 53999 53665 54067 54072
spec 46580 53986 46581
subst 53993 53995 53665 54073 54074
subst 53993 53665 53648 53680 54075
= 53642 340
= 53641 0
+ 53986 0
+ 53990 8
= 54080 0
+ 53985 16
+ 53989 11
+ 8 54058
= 54083 54084
* 20 36681
+ 54086 11
+ 54086 0
+ 8 54088
= 54087 54089
all 54090
spec 37 53985 3284
spec 54091 0 54092
spec 54085 8 54093
+ 53985 11
+ 53989 21
= 54096 54058
refl 54095
law 54098
subst 54097 11 16 46593 54099
+ 53990 0
+ 53989 28
= 54101 54102
+ 54086 8
+ 54104 0
= 54105 54087
all 54106
spec 26 53985 3284
spec 54107 8 54108
spec 54103 0 54109
subst 54081 54095 54082 54100 54110
subst 54081 54082 53987 54094 54111
= 53641 16
= 53640 0
* 8 53654
* 20 45884
= 54116 0
+ 8 53985
spec 37061 53985 37062
* 8 37098
+ 51775 54120
* 20 45883
+ 36987 54122
= 54123 0
+ 8 54120
+ 20 54122
= 54126 28
= 54122 0
* 70 20
spec 52672 20 52673
* 65 20
* 75 118
= 54132 36816
refl 54131
law 54134
subst 54133 65 70 53726 54135
= 0 54132
spec 90 20 53736
subst 54137 54131 54120 54138 54135
subst 54128 54131 54129 54136 54139
subst 54128 54129 53985 54130 54140
refl 54125
law 54142
subst 54127 54120 53985 54141 54143
+ 0 54122
= 54123 54145
refl 54121
law 54147
subst 54146 51775 8 51797 54148
subst 54124 54125 54118 54144 54149
spec 51804 37098 51805
subst 54117 54121 54118 54150 54151
subst 54117 54118 53986 54119 54152
= 53640 76
refl 489
law 54155
subst 54154 488 53654 53865 54156
subst 54114 54115 53986 54153 54157
refl 490
law 54159
subst 54113 489 53986 54158 54160
subst 54078 54079 53987 54112 54161
refl 491
law 54163
subst 54077 490 53987 54162 54164
subst 53984 53988 53648 54076 54165
refl 492
law 54167
subst 53983 491 53648 54166 54168
subst 53644 53965 53903 53982 54169
subst 53644 53903 53649 53964 54170
subst 53644 53649 494 53902 54171
gen 54172
gen 54173
gen 54174
mp 498 53639 54175
intro 54176
* 4613 8
* 4908 0
s 54179
= 54178 54180
imp 54181 95
all 54182
imp 54183 95
imp 54184 95
all 54185
imp 54186 95
= 64 261
imp 54188 95
all 54189
spec 49857 199 3284
spec 326 0 3284
mp 326 54191 54192
imp 721 192
imp 49719 54194
spec 3413 20 3414
spec 54195 118 54196
+ 199 8
= 54198 20
spec 507 8 3284
+ 9 20
= 54201 0
+ 57 16
+ 174 8
= 0 54204
= 54204 0
+ 10089 8
= 54207 0
+ 57 21
= 54209 222
refl 3431
law 54211
subst 54210 11 16 46593 54212
+ 10089 0
= 54214 37049
spec 3513 8 3514
spec 54215 0 54216
subst 54208 3431 54203 54213 54217
= 54204 16
= 174 0
= 0 37058
= 37058 0
+ 20 1
s 54223
= 54224 199
add0 8
law 54226
refl 3523
law 54228
subst 54225 3522 8 54227 54229
addS 8 1
law 54231
subst 54222 3523 9 54230 54232
refl 3437
law 54234
subst 54221 3437 9 54233 54235
subst 54220 3437 3475 37063 54236
refl 10
law 54238
subst 54219 9 3475 54237 54239
subst 54206 3511 54203 54218 54240
subst 54205 10 54203 54241 54239
+ 222 8
spec 3512 8 3515
= 54201 45
refl 54198
law 54246
subst 54245 199 222 3536 54247
subst 54202 54243 54203 54244 54248
subst 54202 54203 10 54242 54249
subst 54202 10 20 3284 54250
mp 54199 54200 54251
intro 54252
mp 509 54197 54253
mp 1297 54254 3284
mp 51149 54193 54255
* 50004 8
s 53562
= 54257 54258
imp 54259 95
all 54260
imp 54261 95
imp 54262 95
all 54263
imp 54264 95
* 4613 0
* 4612 4612
* 4612 54267
s 54268
= 54266 54269
imp 54270 95
all 54271
= 222 4612
imp 54273 95
all 54274
imp 54275 95
spec 433 466 3284
= 222 654
imp 54278 95
all 54279
imp 54280 95
imp 331 54281
imp 51313 54282
spec 338 174 3284
spec 54283 261 54284
mp 51309 54285 51344
mp 4407 54286 3284
mp 54276 54277 54287
* 649 776
s 54289
* 54290 8
s 53547
= 54291 54292
imp 54293 95
all 54294
imp 54295 95
imp 54296 95
all 54297
imp 54298 95
* 647 50003
* 37763 54300
+ 54301 8
* 50004 54302
= 54303 54258
imp 54304 95
all 54305
imp 54306 95
* 385 4612
* 37755 54308
+ 54309 0
spec 54297 54310 3284
* 4613 54310
* 4908 54309
s 54313
= 54312 54314
spec 54305 54309 3284
= 54303 0
* 4613 54309
+ 54318 54266
* 50004 54301
+ 54320 54257
= 54321 0
+ 54318 54269
* 50003 50003
* 50003 54324
s 54325
+ 54320 54326
= 54327 0
* 599 54309
s 54329
+ 54318 54330
* 5700 54301
s 54332
+ 54320 54333
= 54334 0
+ 4613 599
* 54336 54309
s 54337
+ 50004 5700
* 54339 54301
s 54340
* 0 54301
s 54342
= 54341 54343
= 0 44377
= 44377 0
+ 385 174
* 54347 598
s 54348
+ 647 385
* 54350 605
s 54351
= 54352 0
+ 4612 599
s 54354
= 0 54339
+ 50004 0
+ 50003 0
s 54358
= 54357 54359
spec 14 4612 3284
spec 54360 599 54361
refl 54336
law 54363
subst 54356 54336 54355 54362 54364
= 54352 199
* 54350 0
+ 657 390
= 54367 54368
+ 649 8
* 54370 0
+ 50579 65
= 54371 54372
all 54373
spec 86 385 3284
spec 54374 174 54375
spec 54369 598 54376
refl 54349
law 54378
subst 54366 54348 54354 54377 54379
subst 54353 54355 54336 54365 54380
* 0 605
s 54382
= 44377 54383
+ 385 20
s 54385
= 0 54350
addS 385 20
law 54388
refl 54347
law 54390
subst 54387 54347 54386 54389 54391
= 649 199
+ 647 118
= 0 54394
refl 54385
law 54396
subst 54395 54385 133 3284 54397
refl 647
law 54399
subst 54393 133 54385 54398 54400
subst 51941 54386 54347 54392 54401
refl 4908
law 54403
subst 54384 647 54347 54402 54404
subst 54346 54349 54336 54381 54405
subst 54345 4908 54336 54406 54404
refl 54338
law 54408
subst 54344 54336 4908 54407 54409
+ 54318 54329
s 54411
+ 54320 54332
s 54413
= 54414 199
= 0 54340
* 54339 0
* 50004 0
* 5700 0
+ 54418 54419
= 54417 54420
+ 54290 8
* 54422 0
* 54290 0
+ 54424 65
= 54423 54425
all 54426
spec 86 4613 3284
spec 54427 599 54428
spec 54421 54309 54429
refl 54337
law 54431
subst 54416 54337 54411 54430 54432
refl 54412
law 54434
subst 54415 54411 54337 54433 54435
addS 54318 54329
law 54437
subst 54335 54412 54338 54436 54438
subst 54335 54338 54314 54410 54439
+ 54320 199
= 54327 54441
= 0 54332
= 54332 0
* 174 37755
* 598 54308
* 54445 54446
* 605 54300
* 0 54448
= 54449 54325
* 385 37763
= 0 54451
= 54451 0
* 385 37742
* 647 37753
= 54455 657
refl 54454
law 54457
subst 54456 37742 598 3284 54458
+ 53989 45883
+ 36641 54460
+ 8 54461
= 0 54455
= 54455 0
+ 8 36641
* 46035 54465
* 46037 52379
= 54467 0
+ 54465 54460
+ 52379 0
+ 20 36678
= 54470 54471
spec 37071 36641 37072
spec 54472 54460 54473
* 57 54465
* 118 54465
+ 54475 54476
* 57 52379
* 133 52379
+ 54478 54479
= 54480 0
+ 54465 54476
+ 52379 54479
= 54483 54470
= 54479 0
+ 45883 53989
spec 45891 53989 45892
* 118 36641
+ 154 54488
* 133 36651
+ 152 54490
= 54491 0
+ 45883 54488
+ 45888 54490
= 54494 45889
= 54490 0
* 8 435
* 20 52369
= 54498 76
refl 54497
law 54500
subst 54499 435 36651 52742 54501
* 45883 20
* 45888 0
* 20 37018
= 54504 54505
spec 53734 118 53735
spec 54506 20 54507
* 154 20
* 152 118
= 54510 36816
refl 54509
law 54512
subst 54511 154 45883 45898 54513
= 0 54510
* 152 0
* 133 76
= 54516 54517
spec 53051 8 53052
spec 54518 20 54519
subst 54515 54509 54488 54520 54513
subst 54496 54509 54503 54514 54521
subst 54496 54503 54497 54508 54522
subst 54496 54497 53989 54502 54523
refl 54493
law 54525
subst 54495 54488 53989 54524 54526
+ 0 54490
= 54491 54528
refl 54489
law 54530
subst 54529 154 45883 45898 54531
subst 54492 54493 54486 54527 54532
* 133 28
+ 152 37018
= 54534 54535
* 261 11
+ 46120 28791
= 54537 54538
all 54539
spec 80 118 3284
spec 54540 8 54541
spec 54536 36641 54542
subst 54485 54489 54486 54533 54543
subst 54485 54486 54460 54487 54544
refl 54482
law 54546
subst 54484 54476 54460 54545 54547
+ 0 54479
= 54480 54549
= 54478 0
+ 223 36771
+ 37081 36773
= 54553 0
+ 8 36771
+ 20 36773
= 54556 28
refl 54555
law 54558
subst 54557 36771 36641 36779 54559
= 54553 36783
refl 54552
law 54562
subst 54561 223 8 37086 54563
subst 54554 54555 54465 54560 54564
spec 53138 36641 53139
subst 54551 54552 54465 54565 54566
refl 54477
law 54568
subst 54550 54475 54465 54567 54569
subst 54481 54482 54469 54548 54570
spec 46057 54465 46058
subst 54468 54477 54469 54571 54572
subst 54468 54469 54462 54474 54573
* 46035 37742
* 46037 37753
= 54576 46055
= 37753 0
* 10089 8
* 46035 20
= 54580 0
+ 223 75
+ 37081 435
= 54583 0
+ 8 75
+ 20 435
= 54586 28
refl 54585
law 54588
subst 54587 75 36641 36819 54589
= 54583 37007
refl 54582
law 54592
subst 54591 223 8 37086 54593
subst 54584 54585 54465 54590 54594
= 53208 53211
spec 3479 20 3480
spec 54596 8 54597
subst 54581 54582 54465 54595 54598
= 37753 37098
= 385 0
spec 36970 57 36971
= 0 46063
= 46063 0
= 46071 199
add0 20
law 54606
refl 54224
law 54608
subst 54605 54223 20 54607 54609
addS 20 1
law 54611
subst 54604 54224 174 54610 54612
refl 37058
law 54614
subst 54603 37058 174 54613 54615
subst 54601 37058 10089 54602 54616
refl 37742
law 54618
subst 54600 174 10089 54617 54619
subst 54578 54579 54465 54599 54620
refl 54575
law 54622
subst 54577 37742 54465 54621 54623
* 0 37753
= 54455 54625
subst 54626 385 46035 46086 54458
subst 54464 54575 54466 54624 54627
subst 54464 54466 54462 54574 54628
subst 54463 54454 54462 54629 54458
* 10089 46032
+ 20 45888
* 46035 54632
= 54633 0
+ 36641 53989
+ 46032 54635
+ 36651 54086
+ 54632 54637
= 54638 0
+ 45883 54635
+ 8 54640
+ 45888 54637
+ 20 54642
= 54643 28
= 54642 0
+ 36641 54486
+ 45888 54086
+ 36651 54647
= 54648 36678
refl 54646
law 54650
subst 54649 54486 54460 54487 54651
+ 45888 36678
+ 36651 45889
= 54653 54654
+ 52495 11
+ 52495 0
+ 8 54657
= 54656 54658
all 54659
spec 37 45883 3284
spec 54660 36641 54661
spec 54655 53989 54662
subst 54645 54646 54461 54652 54663
refl 54641
law 54665
subst 54644 54640 54461 54664 54666
+ 54632 0
+ 20 45889
= 54668 54669
spec 37071 45883 37072
spec 54670 54635 54671
subst 54639 54641 54462 54667 54672
* 57 46032
* 20 46032
+ 54674 54675
* 57 54632
* 118 54632
+ 54677 54678
= 54679 0
+ 46032 54675
+ 54632 54678
= 54682 54668
= 54678 0
+ 75 54122
* 118 45888
+ 435 54686
= 54687 0
+ 36641 54122
+ 36651 54686
= 54690 36678
= 54686 0
* 36641 118
spec 53769 118 53770
* 435 133
= 54695 45895
refl 54132
law 54697
subst 54696 75 36641 36819 54698
= 0 54695
spec 54031 118 54032
subst 54700 54132 54122 54701 54698
subst 54692 54132 54693 54699 54702
subst 54692 54693 53989 54694 54703
refl 54689
law 54705
subst 54691 54122 53989 54704 54706
+ 0 54686
= 54687 54708
refl 54685
law 54710
subst 54709 75 36641 36819 54711
subst 54688 54689 54635 54707 54712
spec 37015 45883 37023
subst 54684 54685 54635 54713 54714
refl 54681
law 54716
subst 54683 54675 54635 54715 54717
+ 0 54678
= 54679 54719
= 54677 0
+ 223 53805
* 57 45888
+ 37081 54723
= 54724 0
+ 8 53805
+ 20 54723
= 54727 28
spec 62 45883 3284
refl 54726
law 54730
subst 54728 53805 45883 54729 54731
+ 0 54723
= 54724 54733
refl 54722
law 54735
subst 54734 223 8 37086 54736
subst 54725 54726 46032 54732 54737
spec 53138 45883 53139
subst 54721 54722 46032 54738 54739
refl 54676
law 54741
subst 54720 54674 46032 54740 54742
subst 54680 54681 54636 54718 54743
spec 54596 46032 54597
subst 54634 54676 54636 54744 54745
subst 54634 54636 54462 54673 54746
* 10089 37755
* 46035 37763
= 54749 53208
refl 54748
law 54751
subst 54750 37755 46032 46090 54752
* 0 37763
= 54451 54754
refl 54445
law 54756
subst 54755 174 10089 54617 54757
subst 54453 54748 54631 54753 54758
subst 54453 54631 54462 54747 54759
subst 54453 54462 54454 54630 54760
subst 54453 54454 4612 54459 54761
subst 54452 54445 4612 54762 54757
* 50003 0
= 54764 54325
= 0 54448
= 54448 0
* 598 385
* 54768 4612
* 605 647
* 54770 50003
* 0 50003
= 54771 54772
= 44700 54382
spec 72 598 3284
spec 54774 385 54775
refl 54769
law 54777
subst 54773 54768 4612 54776 54778
= 0 54771
* 54770 0
* 605 657
= 54781 54782
* 776 8
* 54784 0
* 776 65
= 54785 54786
all 54787
spec 92 598 3284
spec 54788 385 54789
spec 54783 4612 54790
subst 54780 54769 54446 54791 54778
subst 54767 54769 54267 54779 54792
refl 54446
law 54794
subst 54766 54446 54267 54793 54795
refl 54268
law 54797
subst 54765 54267 54446 54796 54798
subst 54450 4612 54445 54763 54799
* 37763 0
* 5700 54801
* 54451 44700
= 54802 54803
* 6042 65
* 654 48785
= 54805 54806
all 54807
* 50575 65
* 47208 76
= 54809 54810
all 54811
all 54812
spec 441 174 3284
spec 54813 598 54814
spec 54808 37755 54815
spec 54804 54308 54816
subst 54444 54447 54268 54800 54817
refl 54329
law 54819
subst 54443 54329 54268 54818 54820
refl 54323
law 54822
subst 54442 54268 54329 54821 54823
subst 54328 54331 54314 54440 54824
+ 54320 0
= 54321 54826
refl 54319
law 54828
subst 54827 54266 54269 3284 54829
subst 54322 54323 54314 54825 54830
+ 54301 0
* 50004 54832
+ 54320 54418
= 54833 54834
* 54290 11
+ 54291 54424
= 54836 54837
all 54838
spec 80 4613 3284
spec 54839 54309 54840
spec 54835 0 54841
subst 54317 54319 54314 54831 54842
mp 54315 54316 54843
intro 54844
mp 54307 54311 54845
intro 54846
mp 54299 3284 54847
intro 54848
gen 54849
mp 54272 54288 54850
intro 54851
dne 54852
mp 54265 3284 54853
intro 54854
gen 54855
mp 54190 54256 54856
intro 54857
dne 54858
mp 54187 3284 54859
intro 54860
gen 54861
mp 464 3284 54862
intro 54863
dne 54864
intro 54865
intro 54866
intro 54867
intro 54868
gen 54869
gen 54870
gen 54871
gen 54872
mp 487 54177 54873
intro 54874
* 52369 75
= 54876 0
* 118 89
* 118 75
* 133 54879
= 54880 0
* 118 52671
* 152 154
= 0 54883
spec 54518 76 54519
refl 437
law 54886
subst 54884 437 54882 54885 54887
= 54880 37018
= 54879 0
* 20 154
= 0 54891
= 54891 0
= 54891 76
refl 52671
law 54895
subst 54894 76 37098 46547 54896
subst 54893 54120 53985 54141 54897
subst 54892 52671 53985 54898 54896
* 20 70
= 54488 0
* 0 75
= 54497 65
refl 54902
law 54904
subst 54903 75 36641 36819 54905
* 37098 8
spec 53750 8 53751
* 76 8
= 54509 37098
refl 54909
law 54911
subst 54910 76 37098 46547 54912
= 0 54509
spec 53733 8 53760
subst 54914 54909 54900 54915 54912
subst 54901 54909 54907 54913 54916
subst 54901 54907 54902 54908 54917
subst 54901 54902 53985 54906 54918
= 54879 340
refl 89
law 54921
subst 54920 65 70 53726 54922
subst 54890 54900 53985 54919 54923
subst 54890 53985 52671 54899 54924
refl 54878
law 54926
subst 54889 89 52671 54925 54927
subst 54881 54882 437 54888 54928
spec 53050 65 53053
subst 54877 54878 437 54929 54930
gen 54931
gen 54932
gen 54933
gen 54934
mp 442 54875 54935
intro 54936
spec 424 0 3284
mp 331 54938 3284
* 174 0
* 20 53645
s 54941
= 54940 54942
imp 54943 95
all 54944
imp 54945 95
s 65
* 9 54947
= 54948 428
spec 54944 54947 3284
s 70
* 199 54951
* 0 0
* 0 54953
s 54954
= 54952 54955
subst 6555 8 199 3284 28810
* 9 8
s 54958
* 48527 54959
= 54960 0
+ 54953 54954
+ 54953 54962
+ 54953 54963
+ 0 54964
+ 0 54965
+ 0 54966
+ 57 54967
+ 57 54968
* 199 199
* 199 54970
s 54971
* 9 9
* 9 54973
s 54974
= 0 54975
= 54975 0
+ 54968 57
+ 426 427
+ 426 54979
+ 426 54980
+ 8 54981
+ 8 54982
+ 8 54983
+ 57 54984
+ 54985 57
= 54986 0
+ 54967 57
+ 57 54988
+ 54984 57
+ 57 54990
= 54991 222
= 54990 0
+ 57 54966
+ 0 54994
spec 3432 54966 3434
+ 54966 57
+ 0 54997
+ 54983 57
+ 8 54999
= 55000 11
= 54999 0
+ 57 54965
+ 0 55003
spec 3432 54965 3434
+ 54965 57
+ 0 55006
+ 54982 57
+ 8 55008
= 55009 11
= 55008 0
+ 57 54964
+ 0 55012
spec 3432 54964 3434
+ 54964 57
+ 0 55015
+ 54981 57
+ 8 55017
= 55018 11
= 55017 0
+ 57 54963
+ 54953 55021
+ 426 222
+ 426 0
+ 57 55024
= 55023 55025
+ 53645 11
+ 53645 0
+ 8 55028
= 55027 55029
all 55030
spec 37 54953 3284
spec 55031 57 55032
spec 55026 54963 55033
+ 54963 57
+ 54953 55035
+ 54980 57
+ 426 55037
= 55038 55024
= 55037 0
+ 57 54962
+ 54953 55041
spec 55026 54962 55033
+ 54962 57
+ 54953 55044
+ 54979 57
+ 426 55046
= 55047 55024
= 55046 0
+ 57 54954
+ 54953 55050
spec 55026 54954 55033
+ 54954 57
+ 54953 55053
+ 427 57
+ 426 55055
= 55056 55024
+ 427 0
+ 0 427
= 55058 55059
spec 18 54954 3284
spec 55060 57 55061
refl 55054
law 55063
subst 55057 55053 55050 55062 55064
+ 54979 0
+ 426 55058
= 55066 55067
+ 53645 8
+ 55069 0
= 55070 55027
all 55071
spec 26 54953 3284
spec 55072 54954 55073
spec 55068 57 55074
subst 55049 55054 55051 55065 55075
subst 55049 55051 55041 55052 55076
refl 55045
law 55078
subst 55048 55044 55041 55077 55079
+ 54980 0
+ 426 55066
= 55081 55082
spec 55072 54962 55073
spec 55083 57 55084
subst 55040 55045 55042 55080 55085
subst 55040 55042 55021 55043 55086
refl 55036
law 55088
subst 55039 55035 55021 55087 55089
+ 54981 0
+ 426 55081
= 55091 55092
spec 55072 54963 55073
spec 55093 57 55094
subst 55020 55036 55022 55090 55095
subst 55020 55022 55012 55034 55096
refl 55016
law 55098
subst 55019 55015 55012 55097 55099
+ 54982 0
+ 8 55091
= 55101 55102
spec 25 54964 3448
spec 55103 57 55104
subst 55011 55016 55013 55100 55105
subst 55011 55013 55003 55014 55106
refl 55007
law 55108
subst 55010 55006 55003 55107 55109
+ 54983 0
+ 8 55101
= 55111 55112
spec 25 54965 3448
spec 55113 57 55114
subst 55002 55007 55004 55110 55115
subst 55002 55004 54994 55005 55116
refl 54998
law 55118
subst 55001 54997 54994 55117 55119
+ 54984 0
+ 8 55111
= 55121 55122
spec 25 54966 3448
spec 55123 57 55124
subst 54993 54998 54995 55120 55125
subst 54993 54995 54968 54996 55126
refl 54989
law 55128
subst 54992 54988 54968 55127 55129
+ 54985 0
+ 57 55121
= 55131 55132
spec 3513 54967 3514
spec 55133 57 55134
subst 54987 54989 54969 55130 55135
s 54968
= 0 54986
+ 54968 1
s 55139
+ 54985 1
s 55141
= 55142 199
add0 54968
law 55144
refl 55140
law 55146
subst 55143 55139 54968 55145 55147
addS 54968 1
law 55149
subst 54987 55140 55137 55148 55150
refl 54978
law 55152
subst 55138 54978 55137 55151 55153
= 54975 199
= 54974 0
+ 0 54953
+ 0 55157
+ 57 55158
* 222 55159
+ 8 426
+ 8 55161
+ 57 55162
* 3475 55163
= 55164 0
+ 0 54963
+ 55159 55166
+ 8 54980
+ 55163 55168
= 55169 0
+ 55158 55166
+ 57 55171
+ 55162 55168
+ 57 55173
= 55174 222
= 55173 0
+ 55157 55166
+ 0 55177
+ 55161 55168
+ 8 55179
= 55180 11
= 55179 0
+ 54953 55166
+ 0 55183
+ 426 55168
+ 8 55185
= 55186 11
+ 426 11
+ 8 55024
= 55188 55189
spec 55031 0 55032
spec 55190 54963 55191
refl 55184
law 55193
subst 55187 55183 54965 55192 55194
+ 55161 0
= 55196 55189
spec 25 54953 3448
spec 55197 55166 55198
subst 55182 55184 54966 55195 55199
refl 55178
law 55201
subst 55181 55177 54966 55200 55202
+ 55162 0
+ 8 55196
= 55204 55205
spec 25 55157 3448
spec 55206 55166 55207
subst 55176 55178 54967 55203 55208
refl 55172
law 55210
subst 55175 55171 54967 55209 55211
+ 55163 0
+ 57 55204
= 55213 55214
spec 3513 55158 3514
spec 55215 55166 55216
subst 55170 55172 54968 55212 55217
* 57 55159
* 0 55159
+ 55219 55220
* 57 55163
* 8 55163
+ 55222 55223
= 55224 0
+ 55159 55220
+ 55163 55223
= 55227 55213
= 55223 0
* 0 55158
+ 58 55230
* 8 55162
+ 51775 55232
= 55233 0
+ 0 55230
+ 8 55232
= 55236 11
= 55232 0
* 0 55157
+ 54953 55239
* 8 55161
+ 426 55241
= 55242 55024
* 8 11
+ 426 65
= 55244 55245
spec 79 0 51825
spec 55246 54953 55247
refl 55240
law 55249
subst 55243 55239 54962 55248 55250
spec 55246 55157 55247
subst 55238 55240 54963 55251 55252
refl 55235
law 55254
subst 55237 55230 54963 55253 55255
+ 0 55232
= 55233 55257
refl 55231
law 55259
subst 55258 58 0 51833 55260
subst 55234 55235 55166 55256 55261
spec 51840 55158 51841
subst 55229 55231 55166 55262 55263
refl 55226
law 55265
subst 55228 55220 55166 55264 55266
+ 0 55223
= 55224 55268
= 55222 0
* 57 55158
+ 38700 55271
* 57 55162
+ 38700 55273
= 55274 0
+ 57 55271
+ 57 55273
= 55277 222
= 55273 0
* 57 55157
+ 61 55280
* 57 55161
+ 223 55282
= 55283 0
+ 0 55280
+ 8 55282
= 55286 11
= 55282 0
* 57 54953
+ 61 55289
* 57 426
+ 223 55291
= 55292 0
+ 0 55289
+ 8 55291
= 55295 11
spec 62 54953 3284
refl 55294
law 55298
subst 55296 55289 54953 55297 55299
+ 0 55291
= 55292 55301
refl 55290
law 55303
subst 55302 61 0 3464 55304
subst 55293 55294 55157 55300 55305
spec 36791 54953 36794
subst 55288 55290 55157 55306 55307
refl 55285
law 55309
subst 55287 55280 55157 55308 55310
+ 0 55282
= 55283 55312
refl 55281
law 55314
subst 55313 61 0 3464 55315
subst 55284 55285 55158 55311 55316
spec 36791 55157 36794
subst 55279 55281 55158 55317 55318
refl 55276
law 55320
subst 55278 55271 55158 55319 55321
+ 0 55273
= 55274 55323
refl 55272
law 55325
subst 55324 38700 57 38711 55326
subst 55275 55276 55159 55322 55327
spec 38716 55158 38717
subst 55270 55272 55159 55328 55329
refl 55221
law 55331
subst 55269 55219 55159 55330 55332
subst 55225 55226 55167 55267 55333
spec 3479 0 3480
spec 3478 55159 55335
subst 55165 55221 55167 55334 55336
subst 55165 55167 54968 55218 55337
* 222 54970
* 3475 54973
= 55340 3476
= 54973 0
* 222 222
* 3475 3475
= 55344 0
+ 222 55157
spec 3512 55157 3515
* 0 222
+ 38520 55348
* 8 3475
+ 38523 55350
= 55351 0
+ 222 55348
+ 3475 55350
= 55354 3511
= 55350 0
+ 58 54953
+ 51775 426
+ 0 426
= 55358 55359
refl 55357
law 55361
subst 55360 58 0 51833 55362
spec 51840 0 51841
subst 55356 55357 55157 55363 55364
refl 55353
law 55366
subst 55355 55348 55157 55365 55367
+ 0 55350
= 55351 55369
refl 55349
law 55371
subst 55370 38520 222 38719 55372
subst 55352 55353 55346 55368 55373
spec 3478 222 55335
subst 55345 55349 55346 55374 55375
subst 55345 55346 55159 55347 55376
* 222 199
* 3475 9
= 55379 3476
refl 55378
law 55381
subst 55380 199 222 3536 55382
= 54973 37799
refl 54970
law 55385
subst 55384 199 222 3536 55386
subst 55342 55378 55343 55383 55387
subst 55342 55343 55159 55377 55388
refl 55339
law 55390
subst 55341 54970 55159 55389 55391
* 0 54973
= 54974 55393
refl 54971
law 55395
subst 55394 199 222 3536 55396
subst 55156 55339 55160 55392 55397
subst 55156 55160 54968 55338 55398
refl 54972
law 55400
subst 55155 54971 54968 55399 55401
subst 54977 55137 54978 55154 55402
subst 54977 54978 54969 55136 55403
subst 54976 54972 54969 55404 55401
+ 57 55157
* 38818 55406
+ 57 55161
* 46707 55408
= 55409 0
+ 0 55166
+ 57 55411
+ 55406 55412
+ 8 55168
+ 57 55414
+ 55408 55415
= 55416 0
+ 55157 55412
+ 57 55418
+ 55161 55415
+ 57 55420
= 55421 222
= 55420 0
+ 54953 55412
+ 0 55424
+ 426 55415
+ 8 55426
= 55427 11
= 55426 0
+ 54953 55411
+ 57 55430
+ 426 55414
+ 57 55432
= 55433 222
= 55432 0
spec 55190 55166 55191
subst 55435 55184 54966 55195 55436
refl 55431
law 55438
subst 55434 55430 54966 55437 55439
spec 55026 55411 55033
subst 55429 55431 54994 55440 55441
refl 55425
law 55443
subst 55428 55424 54994 55442 55444
spec 55197 55412 55198
subst 55423 55425 54995 55445 55446
subst 55423 54995 54968 54996 55447
refl 55419
law 55449
subst 55422 55418 54968 55448 55450
+ 55408 0
+ 57 55196
= 55452 55453
spec 3513 55157 3514
spec 55454 55412 55455
subst 55417 55419 54969 55451 55456
* 57 55406
* 222 55406
+ 55458 55459
* 57 55408
* 3475 55408
+ 55461 55462
= 55463 0
+ 55406 55459
+ 55408 55462
= 55466 55452
= 55462 0
+ 0 54962
+ 55406 55469
+ 8 54979
+ 55408 55471
= 55472 0
+ 55157 55469
+ 57 55474
+ 55161 55471
+ 57 55476
= 55477 222
= 55476 0
+ 54953 55469
+ 0 55480
+ 426 55471
+ 8 55482
= 55483 11
spec 55190 54962 55191
refl 55481
law 55486
subst 55484 55480 55166 55485 55487
spec 55197 55469 55198
subst 55479 55481 55411 55488 55489
refl 55475
law 55491
subst 55478 55474 55411 55490 55492
spec 55454 55469 55455
subst 55473 55475 55412 55493 55494
* 0 55406
+ 55458 55496
* 8 55408
+ 55461 55498
= 55499 0
+ 55406 55496
+ 55408 55498
= 55502 55452
= 55498 0
+ 58 55239
+ 51775 55241
= 55506 0
+ 0 55239
+ 8 55241
= 55509 11
refl 55508
law 55511
subst 55510 55239 54962 55248 55512
+ 0 55241
= 55506 55514
refl 55505
law 55516
subst 55515 58 0 51833 55517
subst 55507 55508 55469 55513 55518
spec 51840 55157 51841
subst 55504 55505 55469 55519 55520
refl 55501
law 55522
subst 55503 55496 55469 55521 55523
+ 0 55498
= 55499 55525
= 55461 0
+ 38700 55280
+ 38700 55282
= 55529 0
+ 57 55280
+ 57 55282
= 55532 222
refl 55531
law 55534
subst 55533 55280 55157 55308 55535
= 55529 55312
refl 55528
law 55538
subst 55537 38700 57 38711 55539
subst 55530 55531 55406 55536 55540
spec 38716 55157 38717
subst 55527 55528 55406 55541 55542
refl 55497
law 55544
subst 55526 55458 55406 55543 55545
subst 55500 55501 55470 55524 55546
spec 3478 55406 55335
subst 55468 55497 55470 55547 55548
subst 55468 55470 55412 55495 55549
refl 55465
law 55551
subst 55467 55459 55412 55550 55552
+ 0 55462
= 55463 55554
refl 55460
law 55556
subst 55555 55458 55406 55543 55557
subst 55464 55465 55413 55553 55558
* 46707 0
+ 61 3476
= 55560 55561
spec 3479 222 3480
spec 55562 55406 55563
subst 55410 55460 55413 55559 55564
subst 55410 55413 54969 55457 55565
* 199 0
s 55567
* 38818 55568
* 46707 54959
= 55570 55560
= 54959 0
+ 55157 57
+ 55161 57
= 55574 0
+ 57 54953
+ 0 55576
spec 3432 54953 3434
+ 54953 57
+ 0 55579
+ 426 57
+ 8 55581
= 55582 11
= 55024 55359
spec 18 54953 3284
spec 55584 57 55585
refl 55580
law 55587
subst 55583 55579 55576 55586 55588
spec 55197 57 55198
subst 55575 55580 55577 55589 55590
subst 55575 55577 55406 55578 55591
s 55157
= 0 55574
+ 55157 1
s 55595
+ 55161 1
s 55597
= 55598 199
add0 55157
law 55600
refl 55596
law 55602
subst 55599 55595 55157 55601 55603
addS 55157 1
law 55605
subst 55575 55596 55593 55604 55606
refl 55573
law 55608
subst 55594 55573 55593 55607 55609
= 54959 199
= 54958 0
* 222 0
* 3475 8
= 55614 0
+ 61 54953
+ 223 426
= 55617 55359
refl 55616
law 55619
subst 55618 61 0 3464 55620
spec 3478 0 55335
subst 55615 55616 55157 55621 55622
= 54958 70
refl 55567
law 55625
subst 55624 199 222 3536 55626
subst 55612 55613 55157 55623 55627
refl 55568
law 55629
subst 55611 55567 55157 55628 55630
subst 55572 55593 55573 55610 55631
subst 55572 55573 55406 55592 55632
refl 55569
law 55634
subst 55571 55568 55406 55633 55635
* 0 54959
= 54960 55637
s 199
= 48527 0
+ 222 57
+ 3475 57
= 55642 0
spec 3512 57 3515
subst 55643 46717 38818 46722 55644
s 222
= 0 55642
+ 222 1
s 55648
+ 3475 1
s 55650
= 55651 199
add0 222
law 55653
refl 55649
law 55655
subst 55652 55648 222 55654 55656
addS 222 1
law 55658
subst 55643 55649 55646 55657 55659
refl 55641
law 55661
subst 55647 55641 55646 55660 55662
= 48527 199
refl 55639
law 55665
subst 55664 199 222 3536 55666
subst 55640 55646 55641 55663 55667
subst 55640 55641 38818 55645 55668
* 55639 55568
refl 55670
law 55671
subst 55638 55639 38818 55669 55672
subst 54961 55569 55407 55636 55673
subst 54961 55407 54969 55566 55674
subst 54961 54969 54972 55405 55675
subst 54956 199 8 54957 55676
mp 54949 54950 55677
intro 55678
mp 54946 3284 55679
intro 55680
gen 55681
mp 202 54939 55682
intro 55683
dne 55684
intro 55685
gen 55686
mp 434 54937 55687
intro 55688
spec 204 0 3284
= 1 0
imp 55691 95
imp 331 55692
spec 195 1 3284
spec 55693 0 55694
mp 331 55695 3284
subst 1017 0 1 3284 28408
mp 55691 55696 55697
intro 55698
mp 198 55690 55699
intro 55700
gen 55701
mp 425 55689 55702
intro 55703
imp 412 95
all 55705
= 50385 20
imp 55707 95
all 55708
imp 55709 95
imp 55710 95
imp 702 55711
imp 55712 95
imp 55713 95
all 55714
imp 55715 95
* 199 8
spec 402 55717 3284
spec 55716 20 55718
imp 710 95
all 55720
imp 55721 95
spec 55720 0 3284
imp 50392 710
* 467 0
+ 55725 8
= 55726 598
imp 55727 95
all 55728
imp 55729 95
imp 55730 95
imp 5379 55731
imp 55732 95
imp 55733 5388
all 55734
= 405 605
imp 55736 95
all 55737
imp 55738 95
imp 55739 95
imp 247 55740
imp 55741 95
imp 55742 5398
all 55743
all 55744
spec 416 118 3284
spec 55745 20 55746
spec 55735 8 55747
spec 55724 0 55748
mp 412 55749 3284
mp 256 55723 55750
intro 55751
mp 55722 3284 55752
intro 55753
gen 55754
mp 55706 55719 55755
intro 55756
dne 55757
gen 55758
gen 55759
gen 55760
mp 423 55704 55761
intro 55762
mp 411 3284 50515
intro 55764
dne 55765
mp 247 3284 55766
mp 409 3284 3284
intro 55768
intro 55769
mp 411 3284 55770
intro 55771
dne 55772
spec 550 0 3284
= 261 0
= 0 50528
subst 55776 405 133 3284 50539
subst 55775 405 249 50540 55777
mp 250 55774 55778
intro 55779
mp 552 3284 55780
intro 55781
gen 55782
mp 408 55773 55783
intro 55784
dne 55785
mp 253 55767 55786
intro 55787
intro 55788
gen 55789
gen 55790
gen 55791
gen 55792
mp 417 55763 55793
intro 55794
= 391 174
imp 55796 95
all 55797
imp 55798 95
imp 55799 95
imp 389 55800
imp 55801 95
imp 55802 95
all 55803
imp 55804 95
imp 401 55805
all 55806
= 10 174
imp 55808 95
all 55809
imp 55810 95
+ 54940 8
= 55812 1
imp 55813 95
all 55814
imp 55815 95
imp 55816 95
imp 55811 55817
imp 55818 95
imp 55819 95
all 55820
imp 55821 95
ind 401
+ 64 1
= 55824 1
imp 55825 95
all 55826
imp 55827 95
imp 55828 95
imp 326 55829
imp 55830 95
spec 55820 1 3284
mp 326 3284 54192
* 199 1
+ 55834 1
= 55835 1
spec 55826 1 3284
* 9 1
+ 55838 1
= 55839 0
mul0 199
law 55841
add0 55834
law 55843
subst 55840 55834 1 55842 55844
mp 55836 55837 55845
intro 55846
mp 55828 55833 55847
intro 55848
mp 55831 55832 55849
intro 55850
mp 55822 55823 55851
+ 657 8
= 55853 385
imp 55854 95
all 55855
imp 55856 95
imp 55857 95
imp 53320 55858
imp 55859 95
imp 55860 95
all 55861
imp 55862 95
mp 395 3284 3284
intro 55864
intro 55865
mp 397 3284 55866
intro 55867
dne 55868
+ 50579 8
= 55870 647
imp 55871 95
all 55872
imp 55873 95
imp 55874 95
imp 53407 55875
imp 55876 95
imp 55877 95
all 55878
imp 55879 95
= 9 385
imp 55881 95
= 48189 647
imp 55883 95
all 55884
imp 55885 95
+ 657 174
= 55887 385
imp 55888 95
all 55889
imp 55890 95
imp 55891 95
imp 55886 55892
imp 55893 95
spec 55878 9 3284
imp 54220 95
= 48194 8
imp 55897 95
all 55898
imp 55899 95
imp 55896 55900
imp 3410 55901
spec 216 9 3284
spec 55902 385 55903
mp 49740 55904 3284
mp 55882 55905 3284
mp 55886 3284 55906
+ 390 9
= 55908 174
spec 55889 0 3284
+ 654 174
= 55911 0
s 391
s 50562
= 55914 199
refl 55913
law 55916
subst 55915 391 20 3284 55917
addS 390 8
law 55919
subst 55912 55913 174 55918 55920
mp 55909 55910 55921
intro 55922
mp 55891 55907 55923
intro 55924
mp 55894 55895 55925
intro 55926
mp 55880 3284 55927
intro 55928
+ 657 1
= 55930 385
imp 55931 95
all 55932
imp 55933 95
imp 55934 95
imp 51313 55935
imp 55936 95
spec 55878 1 3284
spec 326 118 3284
mp 51313 3284 55939
* 385 199
+ 55941 1
= 55942 174
spec 55932 199 3284
+ 51002 1
= 55945 0
+ 390 385
= 50848 0
+ 70 0
+ 70 174
= 55949 55950
= 0 647
= 0 174
refl 9
law 55954
subst 55953 9 385 3284 55955
refl 385
law 55957
subst 55952 385 9 55956 55958
+ 64 9
refl 55960
law 55961
subst 55951 9 385 55959 55962
subst 55948 55908 174 55921 55963
mulS 385 0
law 55965
add0 55941
law 55967
subst 55946 55941 55947 55966 55968
subst 55946 55947 174 55964 55969
mp 55943 55944 55970
intro 55971
mp 55934 55940 55972
intro 55973
mp 55937 55938 55974
intro 55975
mp 55880 3284 55976
intro 55977
mp 55882 55929 55978
intro 55979
dne 55980
mp 55880 3284 55981
intro 55982
gen 55983
mp 394 55869 55984
intro 55985
dne 55986
intro 55987
mp 397 3284 50738
intro 55989
dne 55990
mp 389 55988 55991
mp 55863 3284 55992
intro 55993
gen 55994
mp 400 3284 55995
intro 55996
dne 55997
intro 55998
gen 55999
mp 55807 55852 56000
gen 56001
mp 403 55795 56002
intro 56003
= 11 385
imp 56005 95
all 56006
imp 56007 95
imp 56008 370
imp 331 56009
all 56010
imp 56011 374
imp 56012 95
imp 56013 95
imp 331 56014
imp 56015 95
imp 56016 95
all 56017
imp 56018 95
imp 382 56019
all 56020
imp 1268 370
imp 331 56022
all 56023
imp 56024 206
imp 56025 95
imp 56026 95
imp 331 56027
imp 56028 95
imp 56029 95
all 56030
imp 56031 95
ind 382
= 65 174
imp 56034 95
all 56035
imp 56036 95
imp 1268 56037
imp 331 56038
all 56039
imp 108 95
imp 56040 56041
imp 56042 95
imp 56043 95
imp 326 56044
imp 56045 95
spec 56030 199 3284
= 222 1
imp 56048 95
all 56049
imp 56050 95
spec 187 1 3284
spec 4000 0 4001
spec 3999 1 56053
mp 331 56054 3284
mp 1268 56055 3284
mp 56051 56052 56056
intro 56057
dne 56058
intro 56059
intro 56060
gen 56061
mp 56040 3284 56062
mp 108 56063 50367
intro 56064
mp 56043 55833 56065
intro 56066
mp 56046 56047 56067
intro 56068
mp 56032 56033 56069
= 11 647
imp 56071 95
all 56072
imp 56073 95
imp 56074 370
imp 331 56075
all 56076
imp 721 95
imp 56077 56078
imp 56079 95
imp 56080 95
imp 331 56081
imp 56082 95
imp 56083 95
all 56084
imp 56085 95
* 8 174
= 222 56087
imp 56088 95
all 56089
imp 56090 95
* 20 385
= 65 56092
imp 56093 95
all 56094
imp 56095 95
imp 56008 56096
imp 331 56097
all 56098
= 119 56087
imp 56100 95
all 56101
imp 56102 95
imp 56103 95
imp 56099 56104
imp 56105 95
imp 56106 95
imp 56091 56107
imp 56108 95
spec 56084 37799 3284
spec 338 0 3284
spec 337 9 56111
mp 331 56112 3284
spec 326 8 3284
mp 3995 56113 56114
mp 56091 3284 56115
imp 55953 95
= 76 154
imp 56118 95
all 56119
imp 56120 95
imp 876 56121
spec 351 0 3284
spec 350 8 56123
spec 56122 174 56124
imp 450 502
imp 331 56126
spec 56127 0 3284
mp 331 56128 3284
spec 353 20 53530
spec 215 174 51106
mp 56008 56131 3284
mp 56117 56132 3284
mp 389 56130 56133
mp 366 56129 56134
mp 370 56125 56135
mp 56096 3284 56136
intro 56137
= 70 56087
spec 56094 8 3284
= 37098 56092
subst 1017 0 174 3284 28408
* 0 385
= 390 56143
spec 72 174 3284
spec 56144 8 56145
subst 56141 174 0 56142 56146
mp 56139 56140 56147
intro 56148
mp 56096 3284 56149
intro 56150
mp 56117 56138 56151
intro 56152
dne 56153
intro 56154
intro 56155
gen 56156
mp 56099 3284 56157
= 11 56087
imp 56159 95
all 56160
imp 56161 95
spec 44333 37799 44346
mp 127 56163 3284
spec 361 0 3284
spec 360 9 56165
mp 3995 56166 56114
mp 56162 56164 56167
mp 56103 56158 56168
intro 56169
mp 56106 56116 56170
intro 56171
mp 56109 56110 56172
intro 56173
intro 56174
mp 127 3284 3284
intro 56176
intro 56177
mp 375 3284 56178
intro 56179
dne 56180
mp 127 56175 56181
intro 56182
mp 373 3284 3284
intro 56184
intro 56185
mp 375 3284 56186
intro 56187
dne 56188
mp 373 56183 56189
intro 56190
mp 376 3284 3284
intro 56192
intro 56193
mp 378 3284 56194
intro 56195
dne 56196
mp 376 56191 56197
intro 56198
mp 378 3284 49697
intro 56200
dne 56201
mp 331 56199 56202
intro 56203
mp 379 56204 3284
mp 56086 3284 56205
intro 56206
gen 56207
mp 381 3284 56208
intro 56209
dne 56210
intro 56211
gen 56212
mp 56021 56070 56213
gen 56214
mp 384 56004 56215
intro 56216
+ 36987 0
= 56218 75
imp 56219 95
all 56220
imp 56221 95
= 28 36987
imp 56223 95
all 56224
imp 56225 95
= 119 36990
imp 56227 95
all 56228
imp 56229 95
+ 36990 0
= 56231 8
imp 56232 95
all 56233
imp 56234 95
imp 56235 127
imp 56230 56236
spec 51259 51775 51260
spec 56237 65 56238
= 8 51775
spec 44145 51775 44146
= 0 36987
refl 51775
law 56243
subst 56242 51775 8 51797 56244
mp 56240 56241 56245
mp 56226 56239 56246
= 56231 154
imp 56248 95
all 56249
imp 56250 95
imp 331 56251
imp 53342 56252
= 153 37017
imp 56254 95
all 56255
imp 56256 95
imp 114 56257
imp 51305 56258
all 56259
= 4389 118
imp 56261 95
all 56262
imp 56263 95
* 261 20
+ 56265 0
= 56266 154
imp 56267 95
all 56268
imp 56269 95
imp 114 56270
imp 56264 56271
all 56272
all 56273
spec 163 8 3284
spec 56274 8 56275
spec 56260 57 56276
spec 56253 0 56277
mp 49732 56278 49734
mp 331 56279 3284
mp 56222 56247 56280
intro 56281
gen 56282
gen 56283
mp 362 56217 56284
intro 56285
+ 37058 0
= 56287 3437
imp 56288 95
all 56289
imp 56290 95
= 46883 21
imp 56292 95
all 56293
imp 56294 95
imp 56295 44331
all 56296
spec 172 8 3284
spec 56297 0 56298
spec 170 57 56299
= 175 3437
imp 56301 95
all 56302
imp 56303 95
= 56287 174
imp 56305 95
all 56306
imp 56307 95
+ 46063 0
= 56309 385
imp 56310 95
all 56311
imp 56312 95
= 56309 8
imp 56314 95
all 56315
imp 56316 95
imp 3410 56317
imp 56313 56318
+ 46067 0
= 56320 20
imp 56321 95
all 56322
imp 56323 95
= 56320 8
imp 56325 95
all 56326
imp 56327 95
imp 114 56328
imp 56324 56329
all 56330
spec 131 3437 3284
spec 56331 9 56332
spec 56319 1046 56333
= 3437 9
imp 54222 56317
spec 116 3437 3284
spec 56336 9 56337
subst 55953 9 3475 54237 55955
subst 54222 3475 9 56339 37063
mp 56335 56338 56340
mp 56308 56334 56341
= 10 3437
imp 56343 95
all 56344
imp 56345 95
= 751 174
imp 56347 95
all 56348
imp 56349 95
imp 192 3410
imp 56350 56351
spec 49791 199 49792
spec 56352 1046 56353
mp 179 56354 3284
spec 37689 1046 37690
mp 1047 56356 47177
mp 56346 56355 56357
mp 56304 56342 56358
mp 56291 56300 56359
intro 56360
gen 56361
gen 56362
mp 355 56286 56363
intro 56364
= 37018 435
imp 56366 95
all 56367
imp 56368 95
* 118 70
= 56370 75
spec 56367 70 3284
* 133 36641
= 56373 0
* 340 8
* 37017 20
= 56376 37098
refl 56375
law 56378
subst 56377 340 20 3284 56379
= 0 56376
spec 53051 0 53052
spec 52601 8 56382
subst 56381 56375 56370 56383 56379
subst 56374 56375 75 56380 56384
mp 56371 56372 56385
intro 56386
mp 56369 3284 56387
intro 56388
gen 56389
mp 343 3284 56390
intro 56391
dne 56392
intro 56393
gen 56394
gen 56395
gen 56396
mp 352 56365 56397
intro 56398
+ 38700 0
= 56400 75
imp 56401 95
all 56402
imp 56403 95
= 222 38700
imp 56405 95
all 56406
imp 56407 95
= 56400 8
imp 56409 95
all 56410
imp 56411 95
imp 56412 331
imp 56408 56413
spec 4000 38700 4001
spec 56414 65 56415
= 57 38700
imp 6651 331
spec 116 57 3284
spec 56418 38700 56419
= 0 38700
refl 38700
law 56422
subst 56421 38700 57 38711 56423
mp 56417 56420 56424
mp 56408 56416 56425
= 56400 154
imp 56427 95
all 56428
imp 56429 95
imp 331 56430
imp 579 56431
= 51324 37017
imp 56433 95
all 56434
imp 56435 95
imp 114 56436
imp 446 56437
all 56438
spec 51339 8 51340
spec 56439 57 56440
spec 56432 0 56441
mp 260 56442 3284
mp 331 56443 3284
mp 56404 56426 56444
intro 56445
intro 56446
gen 56447
gen 56448
mp 339 56399 56449
intro 56450
gen 4008
mp 327 56451 56452
intro 56453
= 1 230
imp 56455 95
all 56456
imp 56457 95
imp 56458 95
imp 228 56459
imp 56460 95
= 76 133
imp 56462 95
all 56463
imp 56464 95
imp 56465 95
imp 260 56466
imp 56467 95
= 1 280
imp 56469 95
all 56470
imp 56471 95
imp 56472 95
imp 278 56473
imp 56474 95
imp 56468 56475
imp 56468 95
= 1 294
imp 56478 95
all 56479
imp 56480 95
imp 56481 95
imp 293 56482
imp 56483 95
imp 56477 56484
imp 56485 95
imp 56476 56486
imp 56487 95
imp 49764 56488
imp 241 56489
all 56490
all 56491
imp 56461 95
imp 56492 56493
imp 56494 95
imp 56495 95
imp 56461 56496
imp 56497 95
imp 56498 95
all 56499
imp 56500 95
spec 319 1 3284
s 45346
= 222 56503
imp 56504 95
all 56505
imp 56506 95
* 0 56503
+ 56508 1
= 1 56509
imp 56510 95
all 56511
imp 56512 95
imp 56513 95
imp 56507 56514
imp 56515 95
* 174 1
s 56517
= 10 56518
imp 56519 95
all 56520
imp 56521 95
* 0 56518
+ 56523 8
= 1 56524
imp 56525 95
all 56526
imp 56527 95
imp 56528 95
imp 56522 56529
imp 56530 95
* 272 1
s 56532
= 271 56533
imp 56534 95
all 56535
imp 56536 95
* 0 56533
+ 56538 269
= 1 56539
imp 56540 95
all 56541
imp 56542 95
imp 56543 95
imp 56537 56544
imp 56545 95
imp 879 56546
= 10 56533
imp 56548 95
all 56549
imp 56550 95
+ 56538 8
= 1 56552
imp 56553 95
all 56554
imp 56555 95
imp 56556 95
imp 56551 56557
imp 56558 95
imp 880 56559
imp 56560 95
imp 56547 56561
imp 56562 95
imp 56531 56563
imp 241 56564
all 56565
all 56566
imp 56516 95
imp 56567 56568
imp 56569 95
imp 56570 95
imp 56516 56571
imp 56572 95
spec 56499 1 3284
= 3487 56503
spec 56505 1 3284
= 0 56503
= 56503 199
mul0 57
law 56579
refl 56503
law 56581
subst 56578 45346 1 56580 56582
subst 56577 56503 57 56583 56582
subst 45250 57 56503 56584 3491
mp 56575 56576 56585
intro 56586
mp 56507 3284 56587
* 1 56503
+ 56589 1
= 1 56590
spec 56511 1 3284
= 0 56590
= 56590 0
= 56590 2
= 56589 0
* 1 57
spec 55 57 3284
= 56589 54
refl 56589
law 56600
subst 56599 56503 57 56583 56601
subst 56596 56597 1 56598 56602
refl 56590
law 56604
subst 56595 56589 1 56603 56605
subst 56594 7178 1 7184 56606
subst 56593 56590 1 56607 56605
mp 56591 56592 56608
intro 56609
mp 56513 56588 56610
intro 56611
mp 56516 3284 56612
mp 56567 3284 49804
mp 56516 56614 56612
intro 56615
mp 56570 56613 56616
intro 56617
mp 56573 56574 56618
intro 56619
mp 56501 56502 56620
intro 56621
gen 56622
mp 322 56454 56623
intro 56624
spec 49791 0 49792
spec 3412 8 56626
spec 48502 0 48503
mp 114 56628 3284
mp 193 56629 3284
mp 192 56627 56630
mp 210 56631 3284
mp 49773 49774 56632
intro 56633
dne 56634
intro 56635
intro 56636
gen 56637
gen 56638
mp 221 56625 56639
intro 56640
mp 198 55690 3284
spec 1129 0 3284
+ 647 8
= 56644 0
= 0 139
refl 141
law 56647
subst 56646 141 20 3284 56648
subst 6479 20 141 56649 6733
= 56644 134
+ 57 36952
+ 118 199
+ 133 9
= 0 56654
= 56654 0
+ 118 222
+ 133 3475
= 56658 0
+ 57 119
+ 57 5644
= 56661 222
spec 46064 0 46065
refl 56660
law 56664
subst 56662 119 36952 56663 56665
+ 133 222
+ 57 134
= 56667 56668
spec 46838 57 46839
spec 56669 0 56670
subst 56659 56660 56652 56666 56671
= 56654 134
refl 56653
law 56674
subst 56673 199 222 3536 56675
subst 56656 56657 56652 56672 56676
subst 56655 56653 56652 56677 56675
+ 46035 0
+ 46037 8
= 56680 0
+ 46037 0
= 56682 56668
spec 3513 118 3514
spec 56683 0 56684
subst 56681 56660 56652 56666 56685
= 56644 16
refl 751
law 56688
subst 56687 385 46035 46086 56689
subst 56645 56679 56652 56686 56690
subst 56645 56652 56653 56678 56691
subst 56651 199 8 54957 56692
subst 56645 141 20 56650 56693
mp 3403 56643 56694
intro 56695
mp 1131 3284 56696
intro 56697
gen 56698
mp 202 56642 56699
intro 56700
dne 56701
mp 3406 3284 56702
intro 56703
= 118 0
= 118 119
= 0 46070
refl 54223
law 56708
subst 56707 54223 20 54607 56709
subst 56706 1 0 55697 56710
subst 56705 28 8 3284 56711
mp 40 3284 56712
intro 56713
dne 56714
mp 3406 3284 56715
intro 56716
mp 198 56704 56717
intro 56718
dne 56719
mp 3406 3284 56720
intro 56721
gen 56722
mp 113 3284 56723
intro 56724
dne 56725
intro 56726
intro 56727
gen 56728
gen 56729
mp 217 56641 56730
intro 56731
= 11 174
imp 56733 95
all 56734
imp 56735 95
imp 1535 56736
all 56737
imp 212 56738
all 56739
imp 103 95
imp 56741 1268
all 56742
ind 212
mp 103 3284 4007
intro 56745
dne 56746
intro 56747
gen 56748
mp 56743 56744 56749
= 28 385
imp 56751 95
all 56752
imp 56753 95
spec 181 0 3284
spec 180 20 56755
imp 56078 450
spec 56757 0 3284
= 648 9
imp 56759 95
all 56760
imp 56761 95
imp 721 56762
spec 181 20 3284
spec 56763 0 56764
mp 127 56765 3284
subst 49788 199 8 54957 56766
mp 3406 3284 56767
intro 56768
mp 374 56758 56769
mp 366 56756 56770
subst 56074 199 8 54957 56771
mp 56754 3284 56772
intro 56773
gen 56774
mp 202 56642 56775
intro 56776
dne 56777
mp 56736 3284 56778
intro 56779
spec 103 9 3284
subst 56008 1 0 55697 56781
mp 56736 3284 56782
intro 56783
mp 198 56780 56784
intro 56785
dne 56786
intro 56787
gen 56788
intro 56789
gen 56790
mp 56740 56750 56791
mp 213 56732 56792
intro 56793
= 199 1
imp 56795 95
= 9 199
imp 56797 95
all 56798
imp 56799 95
imp 56796 56800
imp 204 56801
all 56802
= 1 1
imp 56804 95
= 1 199
imp 56806 95
all 56807
imp 56808 95
imp 56805 56809
ind 204
mp 56804 3284 3709
intro 56812
dne 56813
intro 56814
mp 56810 56811 56815
= 199 199
spec 56798 0 3284
refl 199
law 56819
mp 56817 56818 56820
intro 56821
intro 56822
intro 56823
gen 56824
mp 56803 56816 56825
mp 205 56794 56826
intro 56827
mp 192 56627 3284
subst 6555 8 0 3284 28810
mp 1017 44565 56830
mp 210 56829 56831
mp 49773 49774 56832
intro 56833
intro 56834
gen 56835
gen 56836
mp 196 56828 56837
intro 56838
nz 0
law 56840
+ 8 199
= 56842 3522
+ 0 9
= 56844 2
= 9 1
imp 56845 56846
+ 0 174
= 56848 16
= 174 8
imp 56849 56850
all 56851
spec 49 199 3284
spec 56852 1 56853
spec 56847 8 56854
+ 20 9
= 56856 0
= 0 54223
refl 3522
law 56859
subst 56858 3522 8 54227 56860
subst 54206 8 3522 56861 3284
+ 20 3475
= 56863 0
spec 37050 0 37056
subst 56864 3431 54203 54213 56865
= 56856 28
refl 56842
law 56868
subst 56867 199 222 3536 56869
subst 56857 3430 54203 56866 56870
subst 56857 54203 10 54242 56871
subst 56857 10 3522 56862 56872
mp 56843 56855 56873
mp 56795 56841 56874
mp 95 3284 56875
intro 56876
gen 56877
mp 185 3284 56878
intro 56879
dne 56880
intro 56881
gen 56882
mp 188 56839 56883
intro 56884
spec 56348 0 3284
+ 385 8
= 56887 199
= 0 141
refl 28
law 56890
subst 56889 28 8 3284 56891
subst 6555 8 28 56892 28810
= 56887 0
+ 57 45
s 28
s 141
= 0 56897
= 56897 0
+ 45 57
+ 46820 57
= 56901 0
+ 0 10089
spec 3432 20 3434
+ 0 37058
+ 8 46063
= 56906 11
refl 56905
law 56908
subst 56907 37058 10089 54602 56909
+ 46820 0
= 56911 37052
spec 25 20 3448
spec 56912 57 56913
subst 56902 56905 56903 56910 56914
subst 56902 56903 56895 56904 56915
s 45
= 0 56901
+ 45 1
s 56919
+ 46820 1
s 56921
= 56922 199
add0 45
law 56924
refl 56920
law 56926
subst 56923 56919 45 56925 56927
addS 45 1
law 56929
subst 56902 56920 56917 56928 56930
refl 56900
law 56932
subst 56918 56900 56917 56931 56933
= 56897 199
refl 56896
law 56936
subst 56935 28 45 47082 56937
subst 56899 56917 56900 56934 56938
subst 56899 56900 56895 56916 56939
subst 56898 56896 56895 56940 56937
+ 46035 8
= 56942 0
+ 57 141
= 56944 222
refl 37049
law 56946
subst 56945 28 45 47082 56947
= 56679 56660
spec 3513 20 3514
spec 56949 0 56950
subst 56943 37049 56895 56948 56951
= 56887 16
refl 175
law 56954
subst 56953 174 10089 54617 56955
subst 56894 54214 56895 56952 56956
subst 56894 56895 56896 56941 56957
subst 56888 28 8 56893 56958
mp 176 56886 56959
intro 56960
mp 56350 3284 56961
intro 56962
gen 56963
mp 113 3284 56964
intro 56965
dne 56966
intro 56967
gen 56968
gen 56969
mp 182 56885 56970
intro 56971
spec 136 0 3284
+ 119 8
= 56974 21
= 46883 119
= 5644 118
imp 56976 56977
= 49245 11
= 49244 8
imp 56979 56980
all 56981
spec 43 119 3284
spec 56982 20 56983
spec 56978 8 56984
+ 5644 20
= 56986 0
+ 139 8
= 0 56988
= 56988 0
+ 46823 8
= 56991 0
+ 8 36952
spec 35 118 46589
+ 20 5644
= 56995 28
refl 37052
law 56997
subst 56996 119 36952 56663 56998
+ 46823 0
= 57000 46833
spec 37071 118 37072
spec 57001 0 57002
subst 56992 37052 56993 56999 57003
subst 56992 56993 46821 56994 57004
= 56988 16
refl 165
law 57007
subst 57006 141 46820 46857 57008
subst 56990 56911 46821 57005 57009
subst 56989 165 46821 57010 57008
+ 36952 8
+ 47466 20
= 57013 0
+ 47466 0
= 57015 36980
spec 25 118 3448
spec 57016 8 57017
subst 57014 46854 46821 46860 57018
= 56986 45
refl 56974
law 57021
subst 57020 119 36952 56663 57022
subst 56987 57012 46821 57019 57023
subst 56987 46821 165 57011 57024
subst 56987 165 21 3284 57025
mp 56975 56985 57026
mp 120 56973 57027
intro 57028
mp 138 3284 57029
intro 57030
gen 57031
mp 168 3284 57032
intro 57033
dne 57034
intro 57035
gen 57036
gen 57037
gen 57038
mp 173 56972 57039
intro 57040
= 45976 152
imp 57042 95
all 57043
imp 57044 95
= 45988 45816
imp 57046 95
all 57047
imp 57048 95
+ 45883 37018
+ 45816 57050
= 57051 152
spec 57047 57050 3284
+ 45888 70
+ 45835 57054
= 57055 36816
= 0 51571
refl 561
law 57058
subst 57057 561 133 3284 57059
subst 50530 133 561 57060 50532
* 51571 8
+ 45888 57062
+ 45835 57063
* 51571 0
= 57064 57065
= 0 5644
refl 119
law 57068
subst 57067 119 20 3284 57069
subst 6479 20 119 57070 6733
= 57064 0
+ 45883 52495
+ 28242 57073
+ 70 57074
* 561 119
* 51571 5644
= 0 57077
= 57077 0
* 44586 36952
+ 20 598
* 57081 47466
= 57082 0
+ 70 45883
+ 28242 52495
+ 57084 57085
+ 36641 45888
* 133 598
+ 51630 57088
+ 57087 57089
= 57090 0
+ 45883 57085
+ 70 57092
+ 45888 57089
+ 36641 57094
= 57095 36813
+ 45888 51657
+ 51630 45889
= 57097 57098
spec 54660 28242 54661
spec 57099 52495 57100
refl 57093
law 57102
subst 57096 57092 57074 57101 57103
+ 57087 0
+ 36641 45889
= 57105 57106
spec 52514 45883 52515
spec 57107 57085 57108
subst 57091 57093 57075 57104 57109
* 8 36952
* 261 36952
+ 57111 57112
* 20 47466
* 598 47466
+ 57114 57115
= 57116 0
+ 57084 57112
+ 57087 57115
= 57119 57105
= 57115 0
+ 28791 45816
+ 52227 45835
= 57123 0
+ 28242 45816
+ 51630 45835
= 57126 51657
spec 6715 118 6716
refl 57125
law 57129
subst 57127 45816 52495 57128 57130
+ 0 45835
= 57123 57132
refl 57122
law 57134
subst 57133 28791 28242 52233 57135
subst 57124 57125 57085 57131 57136
* 598 11
+ 52227 6714
= 57138 57139
* 605 11
* 605 8
+ 57142 44700
= 57141 57143
all 57144
spec 80 261 3284
spec 57145 0 57146
spec 57140 118 57147
subst 57121 57122 57085 57137 57148
refl 57118
law 57150
subst 57120 57112 57085 57149 57151
+ 0 57115
= 57116 57153
= 57114 0
+ 65 45883
+ 75 45888
= 57157 45890
refl 57156
law 57159
subst 57158 65 70 53726 57160
spec 51788 0 51789
spec 78 118 57162
subst 57155 57156 57084 57161 57163
refl 57113
law 57165
subst 57154 57111 57084 57164 57166
subst 57117 57118 57086 57152 57167
* 57081 0
+ 76 6714
= 57169 57170
* 141 0
+ 340 65
= 57172 57173
all 57174
spec 86 8 3284
spec 57175 261 57176
spec 57171 36952 57177
subst 57083 57113 57086 57168 57178
subst 57083 57086 57075 57110 57179
* 44586 119
* 57081 5644
= 57182 57169
refl 57181
law 57184
subst 57183 119 36952 56663 57185
* 0 5644
= 57077 57187
spec 51882 8 51883
refl 57076
law 57190
subst 57188 561 44586 57189 57191
subst 57079 57181 57080 57186 57192
subst 57079 57080 57075 57180 57193
subst 57078 57076 57075 57194 57191
+ 28242 45883
+ 70 57196
+ 52495 57197
+ 51630 45888
+ 36641 57199
+ 57088 57200
= 57201 0
+ 52495 57196
+ 70 57203
+ 57088 57199
+ 36641 57205
= 57206 36813
= 57205 0
+ 52495 45883
+ 28242 57209
+ 57088 45888
+ 51630 57211
= 57212 51657
+ 57088 0
+ 0 57088
= 57214 57215
spec 18 52495 3284
spec 57216 45883 57217
refl 57210
law 57219
subst 57213 57209 57073 57218 57220
+ 57088 51657
+ 51630 57214
= 57222 57223
* 261 605
+ 57225 11
+ 57225 0
+ 8 57227
= 57226 57228
all 57229
spec 37 52495 3284
spec 57230 28242 57231
spec 57224 45883 57232
subst 57208 57210 57074 57221 57233
refl 57204
law 57235
subst 57207 57203 57074 57234 57236
+ 57088 36813
+ 36641 57214
= 57238 57239
spec 57230 70 57231
spec 57240 57196 57241
subst 57202 57204 57075 57237 57242
* 561 0
+ 45883 57244
+ 52495 57245
+ 57088 57063
= 57247 57214
= 57063 0
+ 70 28242
+ 45883 57250
+ 36641 51630
+ 45888 57252
= 57253 0
+ 45883 28242
+ 70 57255
+ 45888 51630
+ 36641 57257
= 57258 36813
spec 45891 28242 45892
refl 57256
law 57261
subst 57259 57255 57196 57260 57262
+ 45888 36813
= 57264 57106
spec 54660 70 54661
spec 57265 28242 57266
subst 57254 57256 57197 57263 57267
= 57063 45889
= 57062 0
* 44586 0
* 57081 8
= 57272 0
+ 65 28791
+ 75 52227
= 57275 0
+ 70 28791
+ 36641 52227
= 57278 36813
refl 57277
law 57280
subst 57279 28791 28242 52233 57281
= 57275 52237
refl 57274
law 57284
subst 57283 65 70 53726 57285
subst 57276 57277 57250 57282 57286
spec 57171 0 57177
subst 57273 57274 57250 57287 57288
= 57062 70
refl 57244
law 57291
subst 57290 561 44586 57189 57292
subst 57270 57271 57250 57289 57293
refl 57245
law 57295
subst 57269 57244 57250 57294 57296
subst 57249 57251 57197 57268 57297
refl 57246
law 57299
subst 57248 57245 57197 57298 57300
+ 0 57063
= 57064 57302
+ 45816 57245
refl 57304
law 57305
subst 57303 45816 52495 57128 57306
subst 57072 57246 57198 57301 57307
subst 57072 57198 57075 57243 57308
subst 57072 57075 57076 57195 57309
subst 57066 119 20 57071 57310
subst 57056 561 133 57061 57311
mp 57052 57053 57312
intro 57313
mp 57049 3284 57314
intro 57315
gen 57316
mp 122 3284 57317
intro 57318
dne 57319
mp 57045 3284 57320
intro 57321
gen 57322
mp 137 3284 57323
intro 57324
dne 57325
intro 57326
intro 57327
gen 57328
gen 57329
gen 57330
gen 57331
mp 164 57041 57332
intro 57333
+ 261 118
+ 57335 0
= 57336 139
imp 57337 95
all 57338
imp 57339 95
+ 598 133
+ 57341 0
= 57342 57335
imp 57343 95
all 57344
imp 57345 95
+ 57335 11
= 57347 139
spec 57344 11 3284
+ 57341 21
= 57350 36952
+ 51571 0
= 57350 57352
= 57350 0
+ 8 47768
+ 0 57355
+ 561 119
+ 51571 5644
= 0 57358
= 57358 0
+ 44586 36952
+ 57081 47466
= 57362 0
+ 0 47768
+ 8 57364
spec 35 47768 46589
+ 261 36952
+ 8 57367
+ 598 47466
+ 20 57369
= 57370 28
= 57369 0
+ 0 57335
+ 8 57341
= 57374 11
spec 51882 118 51883
refl 57373
law 57377
subst 57375 57335 47768 57376 57378
+ 598 11
+ 8 4408
= 57380 57381
+ 605 11
+ 8 6130
= 57383 57384
all 57385
spec 37 261 3284
spec 57386 0 57387
spec 57382 118 57388
subst 57372 57373 57364 57379 57389
refl 57368
law 57391
subst 57371 57367 57364 57390 57392
+ 57081 0
+ 20 4408
= 57394 57395
spec 37071 261 37072
spec 57396 36952 57397
subst 57363 57368 57365 57393 57398
subst 57363 57365 57356 57366 57399
+ 44586 119
+ 57081 5644
= 57402 57394
refl 57401
law 57404
subst 57403 119 36952 56663 57405
+ 0 5644
= 57358 57407
refl 57357
law 57409
subst 57408 561 44586 57189 57410
subst 57360 57401 57361 57406 57411
subst 57360 57361 57356 57400 57412
subst 57359 57357 57356 57413 57410
+ 47768 16
+ 133 598
+ 57416 269
= 57417 0
+ 0 44586
+ 118 57419
+ 8 57081
+ 133 57421
= 57422 0
+ 118 44586
+ 0 57424
+ 133 57081
+ 8 57426
= 57427 11
spec 46834 261 46840
refl 57425
law 57430
subst 57428 57424 57355 57429 57431
spec 36981 44586 46845
subst 57423 57425 57356 57432 57433
+ 261 16
+ 118 57435
+ 598 269
+ 133 57437
= 57438 134
= 57437 0
+ 0 561
+ 8 51571
= 57442 11
refl 57441
law 57444
subst 57443 561 44586 57189 57445
spec 57382 8 57388
subst 57440 57441 57419 57446 57447
refl 57436
law 57449
subst 57439 57435 57419 57448 57450
+ 57416 0
+ 133 4408
= 57452 57453
spec 46871 261 46872
spec 57454 16 57455
subst 57418 57436 57420 57451 57456
subst 57418 57420 57356 57434 57457
+ 47768 11
+ 57416 21
= 57460 57452
refl 57459
law 57462
subst 57461 11 16 46593 57463
= 57350 46907
refl 57347
law 57466
subst 57465 57335 47768 57376 57467
subst 57354 57459 57415 57464 57468
subst 57354 57415 57356 57458 57469
subst 57354 57356 57357 57414 57470
subst 57353 119 20 57071 57471
subst 57351 561 133 57061 57472
mp 57348 57349 57473
intro 57474
mp 57346 3284 57475
intro 57476
gen 57477
mp 122 3284 57478
intro 57479
dne 57480
mp 57340 3284 57481
intro 57482
gen 57483
mp 137 3284 57484
intro 57485
dne 57486
intro 57487
intro 57488
gen 57489
gen 57490
gen 57491
gen 57492
mp 151 57334 57493
intro 57494
= 36979 20
spec 56262 11 3284
+ 261 21
= 57498 0
= 57498 16
= 0 49244
subst 57501 5644 118 3284 49366
refl 118
law 57503
subst 53485 118 5644 57502 57504
+ 0 47466
+ 49244 8
= 0 57507
= 57507 0
+ 49533 8
= 57510 0
+ 8 44320
spec 35 133 46589
+ 20 561
= 57514 28
spec 51942 0 51943
refl 36980
law 57517
subst 57515 134 44320 57516 57518
+ 49533 0
+ 20 4389
= 57520 57521
spec 37071 133 37072
spec 57522 0 57523
subst 57511 36980 57512 57519 57524
subst 57511 57512 57506 57513 57525
= 57507 16
spec 51942 8 51943
refl 46883
law 57529
subst 57527 5644 47466 57528 57530
subst 57509 57015 57506 57526 57531
subst 57508 46883 57506 57532 57530
+ 133 16
+ 261 269
= 57535 0
+ 8 49244
= 57537 11
refl 57407
law 57539
subst 57538 5644 47466 57528 57540
all 57382
spec 37 133 3284
spec 57542 0 57543
spec 46837 8 57544
subst 57536 57407 57506 57541 57545
= 57498 4389
refl 36979
law 57548
subst 57547 11 16 46593 57549
subst 57499 57534 57506 57546 57550
subst 57499 57506 46883 57533 57551
subst 57500 5644 118 57505 57552
subst 57499 119 20 57071 57553
mp 57496 57497 57554
intro 57555
mp 56264 3284 57556
intro 57557
gen 57558
mp 122 3284 57559
intro 57560
dne 57561
mp 44331 3284 57562
intro 57563
gen 57564
mp 122 3284 57565
intro 57566
dne 57567
intro 57568
intro 57569
gen 57570
gen 57571
gen 57572
mp 132 57495 57573
intro 57574
= 3522 0
spec 112 1 3284
= 54223 0
subst 57578 8 0 3284 54227
mp 57576 57577 57579
intro 57580
intro 57581
gen 57582
gen 57583
mp 117 57575 57584
intro 57585
= 1046 199
spec 106 57 3284
= 0 9
subst 57589 199 222 3536 56820
subst 3520 222 199 57590 3441
mp 57587 57588 57591
intro 57592
gen 57593
mp 109 57586 57594
intro 57595
spec 101 0 3284
spec 6 0 3284
mp 6 57597 57598
intro 57599
gen 57600
mp 104 57596 57601
intro 57602
spec 96 1 3284
mp 3 57604 3526
intro 57605
gen 57606
mp 99 57603 57607
intro 57608
* 75 199
* 8 199
* 20 57611
= 57610 57612
imp 90 57613
all 57614
* 65 1
* 8 51
= 57616 57617
ind 90
* 75 1
= 57620 0
* 8 1
* 20 1
= 57623 76
= 0 57622
mul0 0
law 57626
refl 51
law 57628
subst 57625 51 1 57627 57629
refl 57622
law 57631
subst 57624 1 51 57630 57632
= 0 57623
mul0 8
law 57635
subst 57634 57622 1 57636 57632
subst 55691 57622 57617 57633 57637
mul0 65
law 57639
subst 57621 1 57617 57638 57640
mp 57618 57619 57641
* 435 9
= 57643 0
+ 88 75
* 435 8
+ 57646 435
= 57647 0
+ 89 75
+ 54879 435
= 57650 0
+ 65 8
* 20 57652
+ 75 20
* 118 57654
= 57655 340
* 20 9
= 0 57657
mulS 8 0
law 57659
refl 57611
law 57661
subst 57658 57611 57652 57660 57662
refl 57653
law 57664
subst 57656 57652 57611 57663 57665
= 0 57655
* 118 1604
+ 54879 340
= 57668 57669
spec 37021 65 37022
spec 57670 8 57671
subst 57667 57653 57649 57672 57665
subst 57651 57653 57612 57666 57673
= 57647 37007
refl 57645
law 57676
subst 57675 88 89 3284 57677
subst 57648 57649 57612 57674 57678
mulS 75 0
law 57680
subst 57644 57645 57612 57679 57681
intro 57682
gen 57683
mp 57615 57642 57684
gen 57685
gen 57686
mp 93 57609 57687
intro 57688
* 1055 8
= 57690 0
* 0 21
* 8 1055
= 57693 0
+ 37098 70
+ 45883 36641
= 57696 0
+ 76 70
+ 154 36641
+ 154 0
= 57699 57700
spec 72 0 3284
spec 71 8 57702
refl 57698
law 57704
subst 57701 70 65 57703 57705
= 57696 36736
spec 71 20 57702
refl 57695
law 57709
subst 57707 37098 76 57708 57710
subst 57697 57698 83 57706 57711
* 8 119
+ 45883 65
= 57713 57714
spec 79 20 51825
spec 57715 8 57716
subst 57694 57695 83 57712 57717
* 1055 0
* 0 1055
= 57719 57720
spec 72 21 3284
spec 57721 0 57722
subst 57691 57692 83 57718 57723
gen 57724
gen 57725
gen 57726
mp 87 57689 57727
intro 57728
* 20 56842
* 20 199
+ 75 57731
= 57730 57732
imp 78 57733
all 57734
* 8 2
+ 65 57622
= 57736 57737
ind 78
* 20 3522
= 57740 0
= 75 0
+ 65 1
+ 75 1
= 57744 1604
refl 57743
law 57746
subst 57745 1 57622 57637 57747
= 0 57744
add0 65
law 57750
subst 57749 57743 65 57751 57747
subst 57742 57743 57737 57748 57752
= 57740 76
refl 57736
law 57755
subst 57754 2 0 3526 57756
subst 57741 65 57737 57753 57757
mp 57738 57739 57758
* 118 56856
= 57760 0
* 20 12
* 118 48525
= 57763 0
+ 74 20
* 118 21
+ 57766 118
= 57767 0
+ 77 20
+ 435 154
+ 57770 118
= 57771 0
+ 76 20
+ 75 57773
+ 154 118
+ 435 57775
+ 435 0
= 57776 57777
* 118 9
= 0 57779
mulS 20 0
law 57781
refl 57731
law 57783
subst 57780 57731 57773 57782 57784
refl 57774
law 57786
subst 57778 57773 57731 57785 57787
+ 57770 0
+ 435 57700
= 57789 57790
+ 52369 8
+ 57792 0
+ 52369 11
= 57793 57794
all 57795
spec 26 75 3284
spec 57796 76 57797
spec 57791 20 57798
subst 57772 57774 57732 57788 57799
= 57767 36952
refl 57765
law 57802
subst 57801 74 77 3284 57803
subst 57768 57769 57732 57800 57804
mulS 20 11
law 57806
subst 57764 57765 57732 57805 57807
= 57760 340
addS 8 0
law 57810
refl 57730
law 57812
subst 57809 56842 12 57811 57813
subst 57761 57762 57732 57808 57814
intro 57815
gen 57816
mp 57735 57759 57817
gen 57818
gen 57819
mp 81 57729 57820
intro 57821
= 57611 55717
imp 71 57823
all 57824
= 51 54
ind 71
= 57622 0
* 1 8
= 0 57829
spec 55 0 3284
refl 54
law 57832
subst 57830 54 1 57831 57833
subst 57828 1 54 57834 57627
mp 57826 57827 57835
= 57657 0
= 57654 0
+ 70 8
* 9 20
= 0 57840
spec 68 0 3284
spec 67 8 57842
refl 55717
law 57844
subst 57841 55717 57839 57843 57845
= 57654 45
refl 57652
law 57848
subst 57847 65 70 3284 57849
subst 57838 57839 55717 57846 57850
subst 57837 57652 55717 57851 57660
intro 57852
gen 57853
mp 57825 57836 57854
gen 57855
mp 73 57822 57856
intro 57857
* 9 199
+ 57611 199
= 57859 57860
imp 67 57861
all 57862
+ 51 1
= 55834 57864
ind 67
= 55838 0
+ 57622 1
= 0 57868
add0 51
law 57870
refl 57864
law 57872
subst 57869 57864 51 57871 57873
subst 55691 51 57864 57874 57630
subst 57867 1 57864 57875 55842
mp 57865 57866 57876
* 174 9
= 57878 0
+ 37742 174
= 57880 0
+ 66 9
+ 75 8
+ 57883 174
= 57884 0
+ 66 8
s 57886
+ 57883 20
s 57888
= 57889 0
+ 57652 0
s 57891
+ 57654 8
s 57893
= 57894 0
+ 57652 199
+ 57654 9
= 57897 56844
refl 57896
law 57899
subst 57898 57652 57611 57663 57900
= 0 57897
addS 57652 0
law 57903
subst 57902 57896 57892 57904 57900
subst 57895 57896 57860 57901 57905
= 57889 199
+ 57883 0
+ 1604 8
= 57908 57909
+ 531 0
+ 57777 8
= 57911 57912
all 57913
spec 32 65 3284
spec 57914 0 57915
spec 57910 8 57916
refl 57887
law 57918
subst 57907 57886 57891 57917 57919
subst 57890 57892 57860 57906 57920
addS 66 8
law 57922
subst 57885 57887 57860 57921 57923
= 57880 56848
subst 57925 64 66 3284 55962
subst 57881 57882 57860 57924 57926
mulS 9 0
law 57928
subst 57879 55960 57860 57927 57929
intro 57930
gen 57931
mp 57863 57877 57932
gen 57933
mp 69 57858 57934
intro 57935
* 57 199
= 57937 199
imp 62 57938
all 57939
= 45346 1
ind 62
mp 57941 57942 56580
* 57 9
= 57944 0
+ 61 57
+ 223 57
= 57947 0
+ 61 1
s 57949
+ 223 1
s 57951
= 57952 0
s 61
= 224 199
refl 57954
law 57956
subst 57955 61 0 3284 57957
= 57952 199
add0 61
law 57960
refl 57950
law 57962
subst 57959 57949 61 57961 57963
subst 57953 57954 199 57958 57964
addS 61 1
law 57966
subst 57948 57950 199 57965 57967
mulS 57 0
law 57969
subst 57945 57946 199 57968 57970
intro 57971
gen 57972
mp 57940 57943 57973
mp 63 57936 57974
intro 57975
= 51775 0
+ 51 0
+ 57622 8
= 57979 0
= 57979 16
refl 57978
law 57982
subst 57981 51 1 57627 57983
subst 57980 5 0 57598 57984
mulS 0 1
law 57986
subst 57977 57978 0 57985 57987
gen 57988
mp 60 57976 57989
intro 57990
* 1 199
= 57992 1
imp 55 57993
all 57994
* 1 1
= 57996 1
ind 55
mul0 1
law 57999
mp 57997 57998 58000
* 1 9
= 58002 0
+ 54 1
+ 57829 1
= 58005 0
add0 54
law 58007
subst 58006 54 1 3284 58008
mulS 1 0
law 58010
subst 58003 58004 1 58009 58011
intro 58012
gen 58013
mp 57995 58001 58014
mp 56 57991 58015
intro 58016
gen 57627
mp 53 58017 58018
intro 58019
= 119 28
imp 58021 50561
= 134 11
= 133 8
imp 58023 58024
all 58025
spec 43 20 3284
spec 58026 8 58027
spec 58022 0 58028
= 141 0
= 46820 0
spec 17 8 3440
subst 58031 16 11 58032 3284
subst 58030 45 11 58033 47082
mp 39 58029 58034
intro 58035
gen 58036
gen 58037
gen 58038
mp 50 58020 58039
intro 58040
+ 20 199
= 58042 56842
imp 58043 40
imp 41 58044
all 58045
= 3522 2
imp 58047 110
ind 41
subst 57578 2 0 3526 3284
subst 44144 3522 0 58050 56861
intro 58051
mp 58048 58049 58052
= 56896 12
inj 28 11
law 58055
+ 118 9
= 58057 0
subst 58058 56842 12 57811 3284
= 0 58057
addS 20 0
law 58061
refl 58042
law 58063
subst 58060 58042 56896 58062 58064
subst 56899 58042 12 58059 58065
mp 58054 58056 58066
mp 39 3284 58067
intro 58068
intro 58069
gen 58070
mp 58046 58053 58071
gen 58072
gen 58073
mp 44 58041 58074
intro 58075
+ 118 21
= 58077 0
+ 1055 8
= 58079 0
+ 269 0
+ 46910 0
= 58082 46780
spec 37071 20 37072
spec 58083 0 58084
= 58079 16
spec 36970 8 36971
refl 22
law 58088
subst 58086 21 269 58087 58089
subst 58080 58081 34 58085 58090
= 0 58079
+ 1055 0
= 58093 46779
spec 46885 8 46886
spec 58094 0 58095
subst 58092 22 23 58096 58089
subst 58078 22 34 58091 58097
gen 58098
gen 58099
gen 58100
mp 38 58076 58101
intro 58102
+ 20 16
+ 141 20
= 0 58105
spec 46885 0 46886
spec 37070 8 58107
refl 29
law 58109
subst 58106 29 58104 58108 58110
= 58077 119
refl 23
law 58113
subst 58112 11 16 46593 58114
subst 58078 58104 29 58111 58115
subst 58080 23 29 58116 58096
gen 58117
gen 58118
gen 58119
mp 33 58103 58120
intro 58121
+ 21 199
+ 20 56842
= 58123 58124
imp 24 58125
all 58126
+ 11 1
+ 8 2
= 58128 58129
ind 24
+ 21 1
= 58132 0
= 21 28
= 0 3522
refl 2
law 58136
subst 58135 2 0 3526 58137
refl 11
law 58139
subst 58134 0 2 58138 58140
add0 11
law 58142
subst 58133 11 58129 58141 58143
mp 58130 58131 58144
+ 1055 9
= 58146 0
s 22
s 58079
= 58149 0
s 23
s 58077
= 58152 0
+ 20 12
+ 118 48525
= 58155 119
= 0 56856
subst 58157 56842 12 57811 56869
refl 58154
law 58159
subst 58156 12 56842 58158 58160
= 0 58155
addS 20 11
law 58163
subst 58162 58154 58151 58164 58160
subst 58153 58154 58124 58161 58165
= 58149 199
refl 58148
law 58168
subst 58167 22 23 3284 58169
subst 58150 58151 58124 58166 58170
addS 21 0
law 58172
subst 58147 58148 58124 58171 58173
intro 58174
gen 58175
mp 58127 58145 58176
gen 58177
gen 58178
mp 27 58122 58179
intro 58180
= 56842 54198
imp 17 58182
all 58183
= 2 5
ind 17
= 0 28234
refl 5
law 58188
subst 58187 5 0 57598 58189
subst 57576 0 5 58190 3526
mp 58185 58186 58191
= 48525 0
s 16
= 0 54201
spec 14 0 3284
spec 13 8 58196
subst 58195 54198 58194 58197 54247
= 48525 199
refl 12
law 58200
subst 58199 11 16 3284 58201
subst 58193 58194 54198 58198 58202
subst 56857 12 54198 58203 57811
intro 58204
gen 58205
mp 58184 58192 58206
gen 58207
mp 19 58181 58208
intro 58209
+ 9 199
s 56842
= 58211 58212
imp 13 58213
all 58214
+ 199 1
= 58216 3521
ind 13
+ 9 1
= 58219 0
subst 56797 0 2 58138 56820
add0 199
law 58222
subst 58220 199 3521 58221 58223
mp 58217 58218 58224
+ 174 9
= 58226 0
s 10
s 54204
= 58229 0
s 12
s 48525
= 58232 199
refl 58231
law 58234
subst 58233 12 56842 58158 58235
= 58229 199
refl 58228
law 58238
subst 58237 10 12 3284 58239
subst 58230 58231 58212 58236 58240
addS 9 0
law 58242
subst 58227 58228 58212 58241 58243
intro 58244
gen 58245
mp 58215 58225 58246
gen 58247
mp 15 58210 58248
intro 58249
+ 1 199
= 58251 199
imp 6 58252
all 58253
= 7178 1
ind 6
mp 58255 58256 7184
+ 1 9
= 58258 0
s 5
s 28234
= 58261 199
refl 58260
law 58263
subst 58262 5 0 3284 58264
addS 1 0
law 58266
subst 58259 58260 199 58265 58267
intro 58268
gen 58269
mp 58254 58257 58270
mp 7 58250 58271
intro 58272
gen 3526
mp 4 58273 58274"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → (n6 = (n5 + n4))) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → (n7 = (n6 + n5))) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → (n7 = (n6 + n5))) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → (n6 = (n5 + n4))) ∧ ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → False) → (n6 = n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → (n7 = (n6 + n5))) ∧ ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → False) → (n7 = n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → (n7 = (n6 + n5))) ∧ ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → False) → (n7 = n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))))))))))))))))) :=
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
