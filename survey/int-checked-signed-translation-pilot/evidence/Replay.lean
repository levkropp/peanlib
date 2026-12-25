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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 0
imp 8 11
+ 3 1
= 13 0
imp 14 5
all 15
imp 16 5
z
= 1 18
imp 17 19
imp 20 5
imp 12 21
imp 22 5
+ 0 9
= 13 24
imp 25 5
all 26
imp 27 5
imp 23 28
all 29
all 30
all 31
v n10
+ 33 3
+ 34 1
v n9
v n4
+ 36 37
= 35 38
imp 39 5
all 40
imp 41 5
v n7
+ 37 43
s 44
+ 45 1
v n8
+ 3 47
= 46 48
imp 49 5
all 50
imp 51 5
v n5
v n6
* 54 9
* 43 1
+ 55 56
+ 0 57
+ 53 58
* 43 9
* 54 1
+ 60 61
+ 3 62
+ 37 63
= 59 64
imp 65 5
all 66
imp 67 5
imp 68 5
all 69
imp 70 5
imp 71 5
imp 52 72
imp 73 5
imp 74 5
imp 42 75
imp 76 5
+ 33 9
+ 3 0
+ 78 79
+ 80 1
+ 36 0
+ 37 9
+ 82 83
= 81 84
imp 85 5
all 86
imp 87 5
+ 43 0
+ 83 89
s 90
+ 91 1
+ 47 9
+ 79 93
= 92 94
imp 95 5
all 96
imp 97 5
+ 53 0
+ 18 57
+ 99 100
+ 37 3
+ 18 62
+ 102 103
= 101 104
imp 105 5
all 106
imp 107 5
imp 108 5
all 109
imp 110 5
imp 111 5
imp 98 112
imp 113 5
imp 114 5
imp 88 115
imp 116 5
imp 77 117
imp 117 77
imp 119 5
imp 118 120
imp 121 5
all 122
all 123
all 124
all 125
all 126
all 127
all 128
all 129
all 130
all 131
s 34
+ 133 1
= 134 38
imp 135 5
all 136
imp 137 5
+ 44 1
= 139 48
imp 140 5
all 141
imp 142 5
imp 143 72
imp 144 5
imp 145 5
imp 138 146
imp 147 5
s 80
+ 149 1
= 150 84
imp 151 5
all 152
imp 153 5
+ 90 1
= 155 94
imp 156 5
all 157
imp 158 5
imp 159 112
imp 160 5
imp 161 5
imp 154 162
imp 163 5
imp 148 164
imp 164 148
imp 166 5
imp 165 167
imp 168 5
all 169
all 170
all 171
all 172
all 173
all 174
all 175
all 176
all 177
all 178
imp 179 5
imp 132 180
imp 181 5
imp 182 5
imp 32 183
imp 184 5"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
= 8 5
bot
imp 55 56
all 57
imp 58 56
all 59
= 2 5
imp 61 56
all 62
imp 63 56
all 64
= 5 1
= 25 5
imp 67 56
all 68
imp 69 56
imp 66 70
all 71
all 72
v n3
+ 74 1
= 75 17
imp 76 56
all 77
imp 78 56
= 75 5
imp 80 56
all 81
imp 82 56
imp 70 83
imp 79 84
all 85
all 86
all 87
v n4
+ 89 1
= 90 74
imp 91 56
all 92
imp 93 56
+ 89 17
+ 95 1
+ 74 5
= 96 97
imp 98 56
all 99
imp 100 56
imp 70 101
imp 94 102
all 103
all 104
all 105
all 106
+ 97 1
= 108 18
imp 109 56
all 110
imp 111 56
imp 112 79
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 56
all 120
imp 121 56
imp 70 122
all 123
all 124
= 1 0
imp 126 56
s 1
= 5 128
imp 129 56
all 130
imp 131 56
imp 127 132
all 133
imp 70 56
= 8 17
imp 136 56
all 137
imp 138 56
imp 135 139
all 140
all 141
= 25 74
imp 143 56
all 144
imp 145 56
imp 146 136
imp 79 126
imp 148 56
imp 147 149
imp 150 56
= 75 18
imp 152 56
all 153
imp 154 56
imp 151 155
all 156
all 157
all 158
v n6
+ 160 74
+ 161 1
v n5
+ 163 89
= 162 164
imp 165 56
all 166
imp 167 56
+ 160 5
+ 74 17
+ 169 170
+ 171 1
+ 163 17
+ 89 5
+ 173 174
= 172 175
imp 176 56
all 177
imp 178 56
imp 168 179
imp 179 168
imp 181 56
imp 180 182
imp 183 56
all 184
all 185
all 186
all 187
all 188
all 189
s 89
+ 191 1
= 192 74
imp 193 56
all 194
imp 195 56
s 95
+ 197 1
= 198 97
imp 199 56
all 200
imp 201 56
imp 70 202
imp 196 203
all 204
all 205
all 206
all 207
s 97
+ 209 1
= 210 18
imp 211 56
all 212
imp 213 56
s 74
+ 215 1
= 216 17
imp 217 56
all 218
imp 219 56
imp 214 220
all 221
all 222
all 223
s 161
+ 225 1
= 226 164
imp 227 56
all 228
imp 229 56
s 171
+ 231 1
= 232 175
imp 233 56
all 234
imp 235 56
imp 230 236
imp 236 230
imp 238 56
imp 237 239
imp 240 56
all 241
all 242
all 243
all 244
all 245
all 246
* 160 5
v n7
* 249 1
+ 248 250
+ 17 251
+ 163 252
* 249 5
* 160 1
+ 254 255
+ 74 256
+ 89 257
= 253 258
imp 259 56
all 260
imp 261 56
imp 262 56
all 263
imp 264 56
+ 0 251
+ 173 266
+ 89 74
+ 0 256
+ 268 269
= 267 270
imp 271 56
all 272
imp 273 56
imp 274 56
all 275
imp 276 56
imp 265 277
imp 277 265
imp 279 56
imp 278 280
imp 281 56
all 282
all 283
all 284
all 285
all 286
all 287
v n10
+ 289 74
+ 290 1
v n9
+ 292 89
= 291 293
imp 294 56
all 295
imp 296 56
+ 89 249
s 298
+ 299 1
v n8
+ 74 301
= 300 302
imp 303 56
all 304
imp 305 56
imp 265 56
imp 306 307
imp 308 56
imp 309 56
imp 297 310
imp 311 56
+ 289 5
+ 313 170
+ 314 1
+ 292 17
+ 316 174
= 315 317
imp 318 56
all 319
imp 320 56
+ 249 17
+ 174 322
s 323
+ 324 1
+ 301 5
+ 170 326
= 325 327
imp 328 56
all 329
imp 330 56
imp 277 56
imp 331 332
imp 333 56
imp 334 56
imp 321 335
imp 336 56
imp 312 337
imp 337 312
imp 339 56
imp 338 340
imp 341 56
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
all 350
all 351
s 290
+ 353 1
= 354 293
imp 355 56
all 356
imp 357 56
+ 298 1
= 359 302
imp 360 56
all 361
imp 362 56
imp 363 307
imp 364 56
imp 365 56
imp 358 366
imp 367 56
s 314
+ 369 1
= 370 317
imp 371 56
all 372
imp 373 56
+ 323 1
= 375 327
imp 376 56
all 377
imp 378 56
imp 379 332
imp 380 56
imp 381 56
imp 374 382
imp 383 56
imp 368 384
imp 384 368
imp 386 56
imp 385 387
imp 388 56
all 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
imp 399 56
imp 352 400
imp 401 56
hyp
mp 159 403 403
mp 352 403 403
mp 399 405 403
intro 406
mp 402 404 407
intro 408
intro 409
imp 358 374
imp 374 358
imp 412 56
imp 411 413
v n11
+ 415 89
s 416
+ 417 1
+ 289 163
= 418 419
imp 420 56
all 421
imp 422 56
+ 415 5
+ 424 268
s 425
+ 426 1
+ 163 5
+ 290 428
= 427 429
imp 430 56
all 431
imp 432 56
imp 423 433
imp 433 423
imp 435 56
imp 434 436
imp 437 56
v n12
+ 439 163
s 440
+ 441 1
+ 415 160
= 442 443
imp 444 56
all 445
imp 446 56
+ 439 5
+ 448 173
s 449
+ 450 1
+ 415 17
+ 452 169
= 451 453
imp 454 56
all 455
imp 456 56
imp 447 457
imp 457 447
imp 459 56
imp 458 460
imp 461 56
all 462
v n13
+ 464 74
s 465
+ 466 1
+ 439 249
= 467 468
imp 469 56
all 470
imp 471 56
+ 464 5
+ 473 170
s 474
+ 475 1
+ 439 17
+ 249 5
+ 477 478
= 476 479
imp 480 56
all 481
imp 482 56
imp 472 483
imp 483 472
imp 485 56
imp 484 486
imp 487 56
all 488
all 489
v n14
+ 491 74
s 492
+ 493 1
+ 464 89
= 494 495
imp 496 56
all 497
imp 498 56
+ 491 5
+ 500 170
s 501
+ 502 1
+ 464 17
+ 504 174
= 503 505
imp 506 56
all 507
imp 508 56
imp 499 509
imp 509 499
imp 511 56
imp 510 512
imp 513 56
all 514
all 515
all 516
v n15
+ 518 74
s 519
+ 520 1
= 521 164
imp 522 56
all 523
imp 524 56
+ 518 5
+ 526 170
s 527
+ 528 1
= 529 175
imp 530 56
all 531
imp 532 56
imp 525 533
imp 533 525
imp 535 56
imp 534 536
imp 537 56
all 538
all 539
all 540
all 541
spec 246 292 403
spec 542 301 543
spec 517 74 544
spec 490 17 545
spec 463 5 546
spec 438 1 547
mp 411 403 403
intro 549
intro 550
mp 414 548 551
intro 552
dne 553
mp 358 554 403
mp 374 403 555
imp 363 379
imp 379 363
imp 558 56
imp 557 559
+ 163 301
+ 561 1
+ 89 292
= 562 563
imp 564 56
all 565
imp 566 56
+ 301 74
+ 428 568
+ 569 1
+ 292 5
+ 268 571
= 570 572
imp 573 56
all 574
imp 575 56
imp 567 576
imp 576 567
imp 578 56
imp 577 579
imp 580 56
+ 160 292
+ 582 1
+ 163 289
= 583 584
imp 585 56
all 586
imp 587 56
+ 169 316
+ 589 1
+ 173 313
= 590 591
imp 592 56
all 593
imp 594 56
imp 588 595
imp 595 588
imp 597 56
imp 596 598
imp 599 56
all 600
+ 249 74
+ 602 1
+ 160 415
= 603 604
imp 605 56
all 606
imp 607 56
+ 478 170
+ 609 1
+ 160 17
+ 611 424
= 610 612
imp 613 56
all 614
imp 615 56
imp 608 616
imp 616 608
imp 618 56
imp 617 619
imp 620 56
all 621
all 622
+ 568 1
+ 249 89
= 624 625
imp 626 56
all 627
imp 628 56
+ 326 170
+ 630 1
+ 322 174
= 631 632
imp 633 56
all 634
imp 635 56
imp 629 636
imp 636 629
imp 638 56
imp 637 639
imp 640 56
all 641
all 642
all 643
+ 292 74
+ 645 1
= 646 164
imp 647 56
all 648
imp 649 56
+ 571 170
+ 651 1
= 652 175
imp 653 56
all 654
imp 655 56
imp 650 656
imp 656 650
imp 658 56
imp 657 659
imp 660 56
all 661
all 662
all 663
all 664
spec 189 74 403
spec 665 17 666
spec 644 249 667
spec 623 160 668
spec 601 5 669
spec 581 1 670
mp 557 403 403
intro 672
intro 673
mp 560 671 674
intro 675
dne 676
mp 363 677 403
mp 379 403 678
* 301 1
+ 254 680
+ 17 681
+ 160 682
* 301 5
+ 684 250
+ 89 685
+ 163 686
= 683 687
imp 688 56
all 689
imp 690 56
imp 691 56
all 692
imp 693 56
+ 0 681
+ 611 695
+ 0 685
+ 164 697
= 696 698
imp 699 56
all 700
imp 701 56
imp 702 56
all 703
imp 704 56
imp 694 705
imp 705 694
imp 707 56
imp 706 708
imp 709 56
* 292 1
+ 684 711
+ 17 712
+ 249 713
* 292 5
+ 715 680
+ 74 716
+ 160 717
= 714 718
imp 719 56
all 720
imp 721 56
imp 722 56
all 723
imp 724 56
+ 0 712
+ 322 726
+ 0 716
+ 161 728
= 727 729
imp 730 56
all 731
imp 732 56
imp 733 56
all 734
imp 735 56
imp 725 736
imp 736 725
imp 738 56
imp 737 739
imp 740 56
all 741
* 289 1
+ 715 743
+ 17 744
+ 301 745
* 289 5
+ 747 711
+ 74 748
+ 89 749
= 746 750
imp 751 56
all 752
imp 753 56
imp 754 56
all 755
imp 756 56
+ 301 17
+ 0 744
+ 758 759
+ 0 748
+ 268 761
= 760 762
imp 763 56
all 764
imp 765 56
imp 766 56
all 767
imp 768 56
imp 757 769
imp 769 757
imp 771 56
imp 770 772
imp 773 56
all 774
all 775
* 415 1
+ 747 777
+ 17 778
+ 163 779
* 415 5
+ 781 743
+ 74 782
+ 89 783
= 780 784
imp 785 56
all 786
imp 787 56
imp 788 56
all 789
imp 790 56
+ 0 778
+ 173 792
+ 0 782
+ 268 794
= 793 795
imp 796 56
all 797
imp 798 56
imp 799 56
all 800
imp 801 56
imp 791 802
imp 802 791
imp 804 56
imp 803 805
imp 806 56
all 807
all 808
all 809
* 439 1
+ 248 811
+ 17 812
+ 163 813
* 439 5
+ 815 255
+ 74 816
+ 89 817
= 814 818
imp 819 56
all 820
imp 821 56
imp 822 56
all 823
imp 824 56
+ 0 812
+ 173 826
+ 0 816
+ 268 828
= 827 829
imp 830 56
all 831
imp 832 56
imp 833 56
all 834
imp 835 56
imp 825 836
imp 836 825
imp 838 56
imp 837 839
imp 840 56
all 841
all 842
all 843
all 844
spec 287 163 403
spec 845 89 846
spec 810 74 847
spec 776 17 848
spec 742 5 849
spec 710 1 850
mp 278 403 403
intro 852
intro 853
mp 281 851 854
intro 855
dne 856
mp 265 857 403
mp 277 679 858
intro 859
mp 381 556 860
intro 861
intro 862
mp 265 403 403
intro 864
intro 865
mp 364 403 866
intro 867
dne 868
mp 265 863 869
intro 870
mp 363 403 403
intro 872
intro 873
mp 364 403 874
intro 875
dne 876
mp 363 871 877
intro 878
mp 365 403 403
intro 880
intro 881
mp 367 403 882
intro 883
dne 884
mp 365 879 885
intro 886
mp 358 403 403
intro 888
intro 889
mp 367 403 890
intro 891
dne 892
mp 358 887 893
intro 894
mp 368 895 403
intro 896
mp 385 403 897
mp 412 403 403
intro 899
intro 900
mp 414 548 901
intro 902
dne 903
mp 374 904 403
mp 358 403 905
mp 558 403 403
intro 907
intro 908
mp 560 671 909
intro 910
dne 911
mp 379 912 403
mp 363 403 913
mp 279 403 403
intro 915
intro 916
mp 281 851 917
intro 918
dne 919
mp 277 920 403
mp 265 914 921
intro 922
mp 365 906 923
intro 924
intro 925
mp 277 403 403
intro 927
intro 928
mp 380 403 929
intro 930
dne 931
mp 277 926 932
intro 933
mp 379 403 403
intro 935
intro 936
mp 380 403 937
intro 938
dne 939
mp 379 934 940
intro 941
mp 381 403 403
intro 943
intro 944
mp 383 403 945
intro 946
dne 947
mp 381 942 948
intro 949
mp 374 403 403
intro 951
intro 952
mp 383 403 953
intro 954
dne 955
mp 374 950 956
intro 957
mp 384 958 403
intro 959
mp 386 898 960
intro 961
gen 962
gen 963
gen 964
gen 965
gen 966
gen 967
gen 968
gen 969
gen 970
gen 971
mp 399 410 972
intro 973
imp 297 321
imp 321 297
imp 976 56
imp 975 977
+ 416 1
= 979 419
imp 980 56
all 981
imp 982 56
+ 425 1
= 984 429
imp 985 56
all 986
imp 987 56
imp 983 988
imp 988 983
imp 990 56
imp 989 991
imp 992 56
+ 440 1
= 994 443
imp 995 56
all 996
imp 997 56
+ 449 1
= 999 453
imp 1000 56
all 1001
imp 1002 56
imp 998 1003
imp 1003 998
imp 1005 56
imp 1004 1006
imp 1007 56
all 1008
+ 465 1
= 1010 468
imp 1011 56
all 1012
imp 1013 56
+ 474 1
= 1015 479
imp 1016 56
all 1017
imp 1018 56
imp 1014 1019
imp 1019 1014
imp 1021 56
imp 1020 1022
imp 1023 56
all 1024
all 1025
+ 492 1
= 1027 495
imp 1028 56
all 1029
imp 1030 56
+ 501 1
= 1032 505
imp 1033 56
all 1034
imp 1035 56
imp 1031 1036
imp 1036 1031
imp 1038 56
imp 1037 1039
imp 1040 56
all 1041
all 1042
all 1043
+ 519 1
= 1045 164
imp 1046 56
all 1047
imp 1048 56
+ 527 1
= 1050 175
imp 1051 56
all 1052
imp 1053 56
imp 1049 1054
imp 1054 1049
imp 1056 56
imp 1055 1057
imp 1058 56
all 1059
all 1060
all 1061
all 1062
spec 189 292 403
spec 1063 301 1064
spec 1044 74 1065
spec 1026 17 1066
spec 1009 5 1067
spec 993 1 1068
mp 975 403 403
intro 1070
intro 1071
mp 978 1069 1072
intro 1073
dne 1074
mp 297 1075 403
mp 321 403 1076
imp 306 331
imp 331 306
imp 1079 56
imp 1078 1080
s 561
+ 1082 1
= 1083 563
imp 1084 56
all 1085
imp 1086 56
s 569
+ 1088 1
= 1089 572
imp 1090 56
all 1091
imp 1092 56
imp 1087 1093
imp 1093 1087
imp 1095 56
imp 1094 1096
imp 1097 56
s 582
+ 1099 1
= 1100 584
imp 1101 56
all 1102
imp 1103 56
s 589
+ 1105 1
= 1106 591
imp 1107 56
all 1108
imp 1109 56
imp 1104 1110
imp 1110 1104
imp 1112 56
imp 1111 1113
imp 1114 56
all 1115
s 602
+ 1117 1
= 1118 604
imp 1119 56
all 1120
imp 1121 56
s 609
+ 1123 1
= 1124 612
imp 1125 56
all 1126
imp 1127 56
imp 1122 1128
imp 1128 1122
imp 1130 56
imp 1129 1131
imp 1132 56
all 1133
all 1134
s 568
+ 1136 1
= 1137 625
imp 1138 56
all 1139
imp 1140 56
s 630
+ 1142 1
= 1143 632
imp 1144 56
all 1145
imp 1146 56
imp 1141 1147
imp 1147 1141
imp 1149 56
imp 1148 1150
imp 1151 56
all 1152
all 1153
all 1154
s 645
+ 1156 1
= 1157 164
imp 1158 56
all 1159
imp 1160 56
s 651
+ 1162 1
= 1163 175
imp 1164 56
all 1165
imp 1166 56
imp 1161 1167
imp 1167 1161
imp 1169 56
imp 1168 1170
imp 1171 56
all 1172
all 1173
all 1174
all 1175
spec 246 74 403
spec 1176 17 1177
spec 1155 249 1178
spec 1135 160 1179
spec 1116 5 1180
spec 1098 1 1181
mp 1078 403 403
intro 1183
intro 1184
mp 1081 1182 1185
intro 1186
dne 1187
mp 306 1188 403
mp 331 403 1189
mp 277 1190 858
intro 1191
mp 334 1077 1192
intro 1193
intro 1194
mp 308 403 866
intro 1196
dne 1197
mp 265 1195 1198
intro 1199
mp 306 403 403
intro 1201
intro 1202
mp 308 403 1203
intro 1204
dne 1205
mp 306 1200 1206
intro 1207
mp 309 403 403
intro 1209
intro 1210
mp 311 403 1211
intro 1212
dne 1213
mp 309 1208 1214
intro 1215
mp 297 403 403
intro 1217
intro 1218
mp 311 403 1219
intro 1220
dne 1221
mp 297 1216 1222
intro 1223
mp 312 1224 403
intro 1225
mp 338 403 1226
mp 976 403 403
intro 1228
intro 1229
mp 978 1069 1230
intro 1231
dne 1232
mp 321 1233 403
mp 297 403 1234
mp 1079 403 403
intro 1236
intro 1237
mp 1081 1182 1238
intro 1239
dne 1240
mp 331 1241 403
mp 306 403 1242
mp 265 1243 921
intro 1244
mp 309 1235 1245
intro 1246
intro 1247
mp 333 403 929
intro 1249
dne 1250
mp 277 1248 1251
intro 1252
mp 331 403 403
intro 1254
intro 1255
mp 333 403 1256
intro 1257
dne 1258
mp 331 1253 1259
intro 1260
mp 334 403 403
intro 1262
intro 1263
mp 336 403 1264
intro 1265
dne 1266
mp 334 1261 1267
intro 1268
mp 321 403 403
intro 1270
intro 1271
mp 336 403 1272
intro 1273
dne 1274
mp 321 1269 1275
intro 1276
mp 337 1277 403
intro 1278
mp 339 1227 1279
intro 1280
gen 1281
gen 1282
gen 1283
gen 1284
gen 1285
gen 1286
gen 1287
gen 1288
gen 1289
gen 1290
mp 352 974 1291
intro 1292
+ 161 695
= 1294 698
imp 1295 56
all 1296
imp 1297 56
imp 1298 56
all 1299
imp 1300 56
+ 625 726
+ 160 163
+ 1303 728
= 1302 1304
imp 1305 56
all 1306
imp 1307 56
imp 1308 56
all 1309
imp 1310 56
* 249 17
+ 1312 680
+ 0 1313
+ 161 1314
* 301 17
+ 1316 250
+ 0 1317
+ 164 1318
= 1315 1319
imp 1320 56
all 1321
imp 1322 56
spec 1309 5 403
spec 1321 1 403
+ 1312 684
+ 0 1326
+ 161 1327
= 1328 1
+ 74 1326
+ 160 1330
= 1331 1
+ 1316 254
+ 89 1333
+ 163 1334
= 1335 1
* 1 160
* 5 249
+ 74 89
+ 1338 1339
+ 1337 1340
+ 0 1333
+ 164 1342
= 1 1343
= 1343 1
+ 1337 1338
+ 1339 1346
+ 89 163
* 17 301
+ 1338 1349
+ 1348 1350
= 1351 1
+ 1338 89
+ 1337 1353
+ 74 1354
+ 1349 163
+ 1338 1356
+ 89 1357
= 1358 1
+ 74 1353
+ 1337 1360
+ 89 1356
+ 1338 1362
+ 1338 1
= 1363 1364
+ 1349 1
+ 89 1366
+ 1349 90
= 1367 1368
+ 163 8
+ 163 1
+ 5 1371
= 1370 1372
all 1373
spec 34 74 403
spec 1374 1338 1375
spec 1369 89 1376
refl 1361
law 1378
subst 1365 1360 1340 1377 1379
+ 89 1364
+ 1338 90
= 1381 1382
spec 1374 1337 1375
spec 1383 1353 1384
subst 1359 1361 1341 1380 1385
+ 89 1346
+ 74 1387
+ 163 1350
+ 89 1389
= 1390 90
= 1389 1
+ 89 1338
+ 1337 1393
+ 163 1349
+ 1338 1395
= 1396 1364
+ 1 163
= 1371 1398
spec 15 89 403
spec 1399 1338 1400
refl 1394
law 1402
subst 1397 1393 1353 1401 1403
+ 163 1364
+ 1338 1371
= 1405 1406
+ 160 8
+ 160 1
+ 5 1409
= 1408 1410
all 1411
spec 34 89 403
spec 1412 1337 1413
spec 1407 1338 1414
subst 1392 1394 1354 1404 1415
refl 1388
law 1417
subst 1391 1387 1354 1416 1418
+ 1348 1
+ 89 1371
= 1420 1421
+ 428 1
= 1423 1370
all 1424
spec 23 74 403
spec 1425 89 1426
spec 1422 1346 1427
subst 1352 1388 1355 1419 1428
subst 1352 1355 1341 1386 1429
+ 1339 269
+ 1348 1342
= 1432 1420
= 1342 1
+ 0 1346
spec 3 1346 403
= 1342 2
= 1333 1
+ 1338 1337
+ 1 1349
= 1366 1440
spec 15 1338 403
spec 1441 1337 1442
+ 1338 255
+ 1349 254
= 1445 1366
* 1 249
= 250 1447
spec 53 160 403
spec 1448 1 1449
refl 1444
law 1451
subst 1446 255 1337 1450 1452
+ 1 254
= 1333 1454
* 1 301
= 680 1456
spec 53 249 403
spec 1457 5 1458
refl 256
law 1460
subst 1455 254 1338 1459 1461
subst 1438 1444 1439 1453 1462
subst 1438 1439 1346 1443 1463
refl 269
law 1465
subst 1437 256 1346 1464 1466
subst 1434 1435 1346 1436 1467
refl 1431
law 1469
subst 1433 269 1346 1468 1470
+ 1 1342
= 1343 1472
spec 1399 74 1400
refl 270
law 1475
subst 1473 268 1339 1474 1476
subst 1345 1431 1347 1471 1477
subst 1345 1347 1341 1430 1478
subst 1344 270 1341 1479 1476
+ 1338 74
+ 1337 1481
+ 89 1482
+ 1349 89
+ 1338 1484
+ 163 1485
= 1486 1
+ 89 1481
+ 1337 1488
+ 163 1484
+ 1338 1490
= 1491 1364
= 1490 1
+ 1338 268
+ 1349 164
= 1495 1366
refl 1494
law 1497
subst 1496 268 1339 1474 1498
+ 163 1366
+ 1349 1371
= 1500 1501
spec 1412 1338 1413
spec 1502 74 1503
subst 1493 1494 1340 1499 1504
refl 1489
law 1506
subst 1492 1488 1340 1505 1507
spec 1407 1481 1414
subst 1487 1489 1341 1508 1509
= 1335 1371
= 1334 1
+ 74 1346
+ 89 1350
= 1514 1
+ 74 1338
+ 1337 1516
+ 89 1349
+ 1338 1518
= 1519 1364
+ 1 89
= 90 1521
spec 15 74 403
spec 1522 1338 1523
refl 1517
law 1525
subst 1520 1516 1481 1524 1526
spec 1383 1338 1384
subst 1515 1517 1482 1527 1528
= 1334 90
refl 257
law 1531
subst 1530 256 1346 1464 1532
subst 1512 1513 1482 1529 1533
refl 258
law 1535
subst 1511 257 1482 1534 1536
subst 1336 1483 1341 1510 1537
subst 1336 1341 270 1480 1538
subst 1332 258 270 1539 403
* 5 160
+ 17 163
+ 1541 1542
+ 1447 1543
= 1 1331
+ 1541 17
+ 1447 1546
+ 163 1547
* 5 301
* 17 249
+ 1550 74
+ 1549 1551
+ 160 1552
= 1553 1
+ 163 1546
+ 1447 1555
+ 160 1551
+ 1549 1557
+ 1549 1
= 1558 1559
= 1557 1
+ 1541 173
+ 1550 161
+ 1550 1
= 1563 1564
+ 1 160
= 1409 1566
spec 15 163 403
spec 1567 17 1568
refl 1562
law 1570
subst 1565 173 1542 1569 1571
+ 160 1564
+ 1550 1409
= 1573 1574
+ 249 8
+ 249 1
+ 5 1577
= 1576 1578
all 1579
spec 34 163 403
spec 1580 1541 1581
spec 1575 17 1582
subst 1561 1562 1543 1572 1583
refl 1556
law 1585
subst 1560 1555 1543 1584 1586
+ 160 1559
+ 1549 1409
= 1588 1589
spec 1580 1447 1581
spec 1590 1546 1591
subst 1554 1556 1544 1587 1592
= 1331 1409
= 1330 1
+ 1447 1541
+ 17 1596
+ 1549 1550
+ 74 1598
= 1599 1
+ 17 1541
+ 1447 1601
+ 74 1550
+ 1549 1603
= 1604 1559
+ 1 74
= 75 1606
spec 15 17 403
spec 1607 1541 1608
refl 1602
law 1610
subst 1605 1601 1546 1609 1611
+ 74 1559
+ 1549 75
= 1613 1614
+ 89 8
+ 5 90
= 1616 1617
all 1618
spec 34 17 403
spec 1619 1447 1620
spec 1615 1541 1621
subst 1600 1602 1547 1612 1622
= 1330 75
= 1326 1
+ 1541 1447
+ 1 1550
= 1564 1627
spec 15 1541 403
spec 1628 1447 1629
+ 1541 250
+ 1550 684
= 1632 1564
spec 1457 1 1458
refl 1631
law 1635
subst 1633 250 1447 1634 1636
+ 1 684
= 1326 1638
spec 1448 5 1449
refl 251
law 1641
subst 1639 248 1541 1640 1642
subst 1625 1631 1626 1637 1643
subst 1625 1626 1596 1630 1644
refl 252
law 1646
subst 1624 251 1596 1645 1647
subst 1595 1597 1547 1623 1648
refl 253
law 1650
subst 1594 252 1547 1649 1651
subst 1332 1548 1544 1593 1652
subst 1545 253 1544 1653 1651
+ 1542 1596
+ 74 160
+ 1656 1598
= 1657 1
+ 1541 163
+ 1447 1659
+ 17 1660
+ 1550 160
+ 1549 1662
+ 74 1663
= 1664 1
+ 17 1659
+ 1447 1666
+ 74 1662
+ 1549 1668
= 1669 1559
+ 74 1564
+ 1550 75
= 1671 1672
spec 1619 1541 1620
spec 1673 163 1674
refl 1667
law 1676
subst 1670 1666 1543 1675 1677
spec 1615 1659 1621
subst 1665 1667 1544 1678 1679
+ 163 1596
+ 17 1681
+ 160 1598
+ 74 1683
= 1684 75
= 1683 1
+ 163 1541
+ 1447 1687
+ 160 1550
+ 1549 1689
= 1690 1559
spec 1567 1541 1568
refl 1688
law 1693
subst 1691 1687 1659 1692 1694
spec 1590 1541 1591
subst 1686 1688 1660 1695 1696
refl 1682
law 1698
subst 1685 1681 1660 1697 1699
+ 1656 1
+ 74 1409
= 1701 1702
+ 174 1
= 1704 1616
all 1705
spec 23 17 403
spec 1706 163 1707
spec 1703 1596 1708
subst 1658 1682 1661 1700 1709
subst 1658 1661 1544 1680 1710
+ 1542 266
+ 1656 1327
= 1713 1701
= 1327 1
+ 0 1596
spec 3 1596 403
= 1327 2
refl 266
law 1719
subst 1718 251 1596 1645 1720
subst 1715 1716 1596 1717 1721
refl 1712
law 1723
subst 1714 266 1596 1722 1724
+ 1 1327
= 1328 1726
refl 267
law 1728
subst 1727 173 1542 1569 1729
subst 1329 1712 1655 1725 1730
subst 1329 1655 1544 1711 1731
subst 1329 1544 253 1654 1732
subst 1329 253 270 1540 1733
mp 271 1325 1734
intro 1735
mp 1323 1324 1736
intro 1737
mp 1311 403 1738
intro 1739
gen 1740
mp 261 403 1741
intro 1742
dne 1743
mp 1301 403 1744
intro 1745
gen 1746
mp 264 403 1747
intro 1748
dne 1749
intro 1750
mp 278 403 1751
+ 74 681
+ 160 1753
= 1754 687
imp 1755 56
all 1756
imp 1757 56
imp 1758 56
all 1759
imp 1760 56
+ 89 712
+ 249 1762
+ 163 716
+ 160 1764
= 1763 1765
imp 1766 56
all 1767
imp 1768 56
imp 1769 56
all 1770
imp 1771 56
+ 74 1313
+ 160 1773
+ 89 1317
+ 163 1775
= 1774 1776
imp 1777 56
all 1778
imp 1779 56
spec 1770 5 403
spec 1778 1 403
= 1 1335
subst 1783 258 1341 1538 1536
subst 1345 1341 258 1784 1479
subst 1329 270 258 1785 403
= 1 1328
subst 1787 267 1544 1732 1729
subst 1332 1544 267 1788 1653
subst 1332 267 258 1786 1789
mp 259 1782 1790
intro 1791
mp 1780 1781 1792
intro 1793
mp 1772 403 1794
intro 1795
gen 1796
mp 273 403 1797
intro 1798
dne 1799
mp 1761 403 1800
intro 1801
gen 1802
mp 276 403 1803
intro 1804
dne 1805
intro 1806
mp 279 1752 1807
intro 1808
gen 1809
gen 1810
gen 1811
gen 1812
gen 1813
gen 1814
mp 288 1293 1815
intro 1816
+ 161 18
s 1818
+ 1819 1
= 1820 175
imp 1821 56
all 1822
imp 1823 56
= 232 1819
imp 1825 56
all 1826
imp 1827 56
+ 322 268
s 1829
+ 1830 1
+ 625 170
s 1832
= 1831 1833
imp 1834 56
all 1835
imp 1836 56
+ 1833 1
= 1838 5
imp 1839 56
all 1840
imp 1841 56
= 1831 5
imp 1843 56
all 1844
imp 1845 56
imp 1842 1846
imp 1837 1847
+ 174 75
+ 568 164
s 1850
+ 1851 1
= 1852 17
imp 1853 56
all 1854
imp 1855 56
= 1852 5
imp 1857 56
all 1858
imp 1859 56
imp 70 1860
imp 1856 1861
all 1862
+ 173 8
s 1864
+ 1371 18
s 1866
spec 87 1867 403
spec 1863 1865 1868
spec 1848 1849 1869
= 1867 1865
= 231 1
imp 1872 1846
spec 72 1867 403
spec 1873 1865 1874
s 0
+ 5 1542
+ 1 1877
+ 1876 1878
= 1 1819
= 1819 1
+ 1878 1876
+ 17 1656
+ 5 1883
+ 1884 1876
= 1885 1
+ 1876 1877
+ 1 1887
+ 1876 1
+ 5 1889
+ 1876 8
= 1890 1891
spec 34 1 403
spec 33 1876 1893
spec 1892 1877 1894
+ 1877 1876
+ 1 1896
+ 1883 1876
+ 5 1898
= 1899 8
= 1898 1
+ 1876 1542
+ 5 1902
+ 17 1889
+ 1876 25
= 1904 1905
+ 74 8
+ 5 75
= 1907 1908
all 1909
spec 34 5 403
spec 1910 1876 1911
spec 1906 1542 1912
+ 1542 1876
+ 5 1914
+ 1656 1876
+ 17 1916
= 1917 25
= 1916 1
+ 1876 163
+ 17 1920
+ 74 1889
+ 1876 75
= 1922 1923
spec 1619 1876 1620
spec 1924 163 1925
+ 163 1876
+ 17 1927
+ 160 1876
+ 74 1929
= 1930 75
spec 1567 1876 1568
refl 1928
law 1933
subst 1931 1927 1920 1932 1934
spec 1703 1876 1708
subst 1919 1928 1921 1935 1936
subst 1919 1921 1902 1926 1937
refl 1915
law 1939
subst 1918 1914 1902 1938 1940
+ 1883 1
+ 17 1701
= 1942 1943
= 108 1907
all 1945
spec 23 5 403
spec 1946 1542 1947
spec 1944 1876 1948
subst 1901 1915 1903 1941 1949
subst 1901 1903 1887 1913 1950
refl 1897
law 1952
subst 1900 1896 1887 1951 1953
+ 1884 1
+ 5 1942
= 1955 1956
spec 23 1 403
spec 22 1877 1958
spec 1957 1876 1959
subst 1886 1897 1888 1954 1960
subst 1886 1888 1879 1895 1961
s 1878
= 1 1885
+ 1878 0
s 1965
+ 1884 0
s 1967
= 1968 128
add0 1878
law 1970
refl 1966
law 1972
subst 1969 1965 1878 1971 1973
addS 1878 0
law 1975
subst 1886 1966 1963 1974 1976
refl 1882
law 1978
subst 1964 1882 1963 1977 1979
= 1819 128
= 1818 1
+ 1542 13
+ 5 17
+ 1656 1984
= 1985 1
+ 5 163
+ 1 1987
+ 17 1988
+ 17 160
+ 5 1990
+ 74 1991
= 1992 1
+ 17 1987
+ 1 1994
+ 74 1990
+ 5 1996
= 1997 8
+ 74 25
+ 17 75
= 1999 2000
spec 1619 5 1620
spec 2001 163 2002
refl 1995
law 2004
subst 1998 1994 1877 2003 2005
spec 1619 1 1620
spec 1909 1987 2007
subst 1993 1995 1878 2006 2008
+ 163 13
+ 17 2010
+ 160 1984
+ 74 2012
= 2013 75
= 2012 1
+ 1 428
+ 5 611
= 2017 8
spec 1567 5 1568
refl 2016
law 2020
subst 2018 428 1987 2019 2021
spec 1580 1 1581
spec 1411 5 2023
subst 2015 2016 1988 2022 2024
refl 2011
law 2026
subst 2014 2010 1988 2025 2027
spec 1703 13 1708
subst 1986 2011 1989 2028 2029
subst 1986 1989 1878 2009 2030
+ 1542 8
+ 1656 18
= 2033 1701
+ 1 17
= 25 2035
spec 15 5 403
spec 2036 1 2037
refl 2032
law 2039
subst 2034 8 13 2038 2040
+ 1 18
= 1818 2042
refl 1864
law 2044
subst 2043 173 1542 1569 2045
subst 1982 2032 1983 2041 2046
subst 1982 1983 1878 2031 2047
refl 1865
law 2049
subst 1981 1864 1878 2048 2050
subst 1881 1963 1882 1980 2051
subst 1881 1882 1879 1962 2052
subst 1880 1865 1879 2053 2050
= 231 128
= 171 1
+ 1398 1984
+ 5 160
+ 17 74
+ 2058 2059
= 2060 1
+ 163 1984
+ 1 2062
+ 160 2059
+ 5 2064
= 2065 8
= 2064 1
+ 5 173
+ 17 161
= 2069 25
refl 2068
law 2071
subst 2070 173 1542 1569 2072
+ 160 25
+ 17 1409
= 2074 2075
spec 1580 5 1581
spec 2076 17 2077
subst 2067 2068 1877 2073 2078
refl 2063
law 2080
subst 2066 2062 1877 2079 2081
+ 2058 1
= 2083 1410
spec 22 163 1958
spec 2084 1984 2085
subst 2061 2063 1878 2082 2086
+ 1398 18
+ 2058 170
= 2089 2083
spec 1607 5 1608
refl 2088
law 2092
subst 2090 18 1984 2091 2093
+ 1 170
= 171 2095
spec 1567 1 1568
refl 1866
law 2098
subst 2096 1371 1398 2097 2099
subst 2056 2088 2057 2094 2100
subst 2056 2057 1878 2087 2101
refl 1867
law 2103
subst 2055 1866 1878 2102 2104
subst 1872 1963 1882 1980 2105
subst 1872 1882 1879 1962 2106
subst 1872 1879 1865 2054 2107
mp 1871 1875 2108
mp 1828 1870 2109
+ 164 18
+ 2111 1
= 2112 175
imp 2113 56
all 2114
imp 2115 56
= 1820 2111
imp 2117 56
all 2118
imp 2119 56
+ 1303 170
= 1838 2121
imp 2122 56
all 2123
imp 2124 56
+ 2121 1
= 2126 5
imp 2127 56
all 2128
imp 2129 56
imp 2130 1842
imp 2125 2131
+ 301 163
+ 2133 268
s 2134
+ 2135 1
= 2136 17
imp 2137 56
all 2138
imp 2139 56
= 2136 5
imp 2141 56
all 2142
imp 2143 56
imp 70 2144
imp 2140 2145
all 2146
+ 268 8
spec 87 1865 403
spec 2147 2148 2149
spec 2132 1849 2150
= 19 18
imp 2152 56
all 2153
imp 2154 56
s 625
+ 2156 1
= 2157 1303
imp 2158 56
all 2159
imp 2160 56
+ 170 1
= 2162 5
imp 2163 56
all 2164
imp 2165 56
+ 1303 5
= 1838 2167
imp 2168 56
all 2169
imp 2170 56
imp 2166 2171
imp 2161 2172
s 2133
+ 2174 1
+ 249 160
= 2175 2176
imp 2177 56
all 2178
imp 2179 56
+ 2133 17
s 2181
+ 2182 1
+ 2176 5
= 2183 2184
imp 2185 56
all 2186
imp 2187 56
imp 70 2188
imp 2180 2189
all 2190
+ 292 160
s 2192
+ 2193 1
= 2194 74
imp 2195 56
all 2196
imp 2197 56
+ 2192 17
s 2199
+ 2200 1
= 2201 97
imp 2202 56
all 2203
imp 2204 56
imp 70 2205
imp 2198 2206
all 2207
all 2208
spec 207 173 403
spec 2209 268 2210
spec 2191 8 2211
spec 2173 8 2212
mp 230 2213 403
spec 59 8 403
mp 2155 2214 2215
mp 2120 2151 2216
= 2148 1849
= 2111 1
imp 2219 2130
spec 72 2148 403
spec 2220 1849 2221
+ 5 1339
+ 1 2223
= 1 175
= 175 1
+ 5 89
+ 2227 1606
+ 1542 2227
= 2229 1
+ 1 1339
+ 5 2231
spec 1910 1 1911
spec 32 1339 2233
+ 89 1606
+ 5 2235
+ 163 2227
+ 17 2237
= 2238 25
= 2237 1
+ 1 268
+ 5 164
= 2242 8
refl 2241
law 2244
subst 2243 268 1339 1474 2245
spec 1412 1 1413
spec 1373 74 2247
subst 2240 2241 2231 2246 2248
refl 2236
law 2250
subst 2239 2235 2231 2249 2251
+ 1542 1
+ 17 1371
= 2253 2254
spec 1946 89 1947
spec 2255 1606 2256
subst 2230 2236 2232 2252 2257
subst 2230 2232 2224 2234 2258
+ 2227 75
+ 1542 174
= 2261 2253
spec 1522 1 1523
refl 2260
law 2264
subst 2262 75 1606 2263 2265
+ 1 174
= 175 2267
spec 1399 5 1400
refl 1849
law 2270
subst 2268 174 2227 2269 2271
subst 2226 2260 2228 2266 2272
subst 2226 2228 2224 2259 2273
subst 2225 1849 2224 2274 2271
+ 1339 13
+ 1348 1984
= 2277 1
+ 1 2227
+ 74 2279
+ 89 1877
= 2281 1
+ 74 2227
+ 1 2283
+ 89 1542
+ 5 2285
= 2286 8
+ 89 25
+ 17 90
= 2288 2289
spec 1374 5 1375
spec 2290 89 2291
refl 2284
law 2293
subst 2287 2283 2223 2292 2294
spec 1374 1 1375
spec 1618 2227 2296
subst 2282 2284 2224 2295 2297
+ 89 13
+ 74 2299
+ 89 2062
= 2301 90
= 2062 1
= 2068 8
refl 2267
law 2305
subst 2304 174 2227 2269 2306
spec 1373 5 2247
subst 2303 2267 2279 2307 2308
refl 2300
law 2310
subst 2302 2299 2279 2309 2311
spec 1422 13 1427
subst 2278 2300 2280 2312 2313
subst 2278 2280 2224 2298 2314
+ 1339 8
+ 1348 18
= 2317 1420
refl 2316
law 2319
subst 2318 8 13 2038 2320
= 2111 2042
refl 2148
law 2323
subst 2322 268 1339 1474 2324
subst 2219 2316 2276 2321 2325
subst 2219 2276 2224 2315 2326
subst 2219 2224 1849 2275 2327
mp 2218 2222 2328
mp 2116 2217 2329
mp 1824 2110 2330
intro 2331
mp 237 403 2332
+ 625 5
s 2334
+ 2335 1
= 2336 2167
imp 2337 56
all 2338
imp 2339 56
imp 2340 2161
+ 2133 5
s 2342
+ 2343 1
= 2344 18
imp 2345 56
all 2346
imp 2347 56
= 2175 17
imp 2349 56
all 2350
imp 2351 56
imp 2348 2352
all 2353
spec 223 173 403
spec 2354 268 2355
spec 2341 8 2356
= 232 2111
imp 2358 56
all 2359
imp 2360 56
= 1820 231
imp 2362 56
all 2363
imp 2364 56
= 1838 1830
imp 2366 56
all 2367
imp 2368 56
imp 1846 1842
imp 2369 2370
spec 2147 1867 2149
spec 2371 2148 2372
= 1865 1867
imp 1881 1842
spec 72 1865 403
spec 2375 1867 2376
= 1 231
subst 2378 1867 1879 2107 2104
subst 1881 1879 1867 2379 2053
mp 2374 2377 2380
mp 2365 2373 2381
+ 175 1
= 2383 2111
imp 2384 56
all 2385
imp 2386 56
+ 161 173
= 1831 2388
imp 2389 56
all 2390
imp 2391 56
+ 2388 1
= 2393 5
imp 2394 56
all 2395
imp 2396 56
imp 2397 1846
imp 2392 2398
spec 1863 1849 1868
spec 2399 2148 2400
mp 236 2401 403
= 1849 2148
imp 2226 2397
spec 72 1849 403
spec 2404 2148 2405
= 1 2111
subst 2407 2148 2224 2327 2324
subst 2226 2224 2148 2408 2274
mp 2403 2406 2409
mp 2387 2402 2410
mp 2361 2382 2411
mp 2120 2357 2412
intro 2413
mp 238 2333 2414
intro 2415
gen 2416
gen 2417
gen 2418
gen 2419
gen 2420
gen 2421
mp 247 1817 2422
intro 2423
+ 215 5
+ 2425 1
= 2426 18
imp 2427 56
all 2428
imp 2429 56
+ 191 5
+ 2431 1
= 2432 97
imp 2433 56
all 2434
imp 2435 56
imp 2436 196
s 163
+ 2438 5
+ 2439 1
= 2440 18
imp 2441 56
all 2442
imp 2443 56
+ 2438 1
= 2445 17
imp 2446 56
all 2447
imp 2448 56
imp 2444 2449
all 2450
spec 115 117 403
spec 2451 5 2452
spec 2437 1 2453
= 2426 209
imp 2455 56
all 2456
imp 2457 56
+ 191 17
+ 2459 1
= 2460 197
imp 2461 56
all 2462
imp 2463 56
= 198 5
imp 2465 56
all 2466
imp 2467 56
= 2460 5
imp 2469 56
all 2470
imp 2471 56
imp 2468 2472
imp 2464 2473
+ 2438 74
+ 2475 1
= 2476 17
imp 2477 56
all 2478
imp 2479 56
= 2476 5
imp 2481 56
all 2482
imp 2483 56
imp 70 2484
imp 2480 2485
all 2486
s 25
spec 87 118 403
spec 2487 2488 2489
spec 2474 8 2490
= 118 2488
= 2425 1
imp 2493 2472
spec 72 118 403
spec 2494 2488 2495
s 75
= 216 2497
spec 11 17 403
spec 2498 1 2499
mp 2492 2496 2500
mp 2458 2491 2501
mp 214 2502 403
mp 2430 2454 2503
intro 2504
gen 2505
gen 2506
gen 2507
mp 224 2424 2508
intro 2509
= 2460 97
imp 2511 56
all 2512
imp 2513 56
= 198 2459
imp 2515 56
all 2516
imp 2517 56
+ 163 74
s 2519
+ 2520 1
= 2521 2475
imp 2522 56
all 2523
imp 2524 56
= 2521 5
imp 2526 56
all 2527
imp 2528 56
imp 2484 2529
imp 2525 2530
+ 160 89
s 2532
+ 2533 1
= 2534 17
imp 2535 56
all 2536
imp 2537 56
= 2534 5
imp 2539 56
all 2540
imp 2541 56
imp 70 2542
imp 2538 2543
all 2544
spec 87 209 403
spec 2545 2425 2546
spec 2531 25 2547
= 209 2425
= 197 1
imp 2550 2529
spec 72 209 403
spec 2551 2425 2552
= 1 2459
s 90
= 192 2555
spec 11 74 403
spec 2556 5 2557
refl 2425
law 2559
subst 2554 2425 209 2558 2560
mp 2549 2553 2561
mp 2518 2548 2562
= 2445 89
imp 2564 56
all 2565
imp 2566 56
= 2476 174
imp 2568 56
all 2569
imp 2570 56
imp 83 2571
imp 2567 2572
s 160
+ 2574 1
= 2575 163
imp 2576 56
all 2577
imp 2578 56
+ 2574 17
+ 2580 1
= 2581 428
imp 2582 56
all 2583
imp 2584 56
imp 70 2585
imp 2579 2586
all 2587
s 249
+ 2589 1
= 2590 74
imp 2591 56
all 2592
imp 2593 56
+ 2589 17
+ 2595 1
= 2596 97
imp 2597 56
all 2598
imp 2599 56
imp 70 2600
imp 2594 2601
all 2602
all 2603
spec 106 215 403
spec 2604 17 2605
spec 2588 5 2606
spec 2573 1 2607
mp 196 2608 403
mp 70 2609 403
mp 2514 2563 2610
intro 2611
intro 2612
gen 2613
gen 2614
gen 2615
gen 2616
mp 208 2510 2617
intro 2618
+ 1818 1
= 2620 175
imp 2621 56
all 2622
imp 2623 56
= 172 1818
imp 2625 56
all 2626
imp 2627 56
+ 1829 1
= 2629 1832
imp 2630 56
all 2631
imp 2632 56
+ 1832 1
= 2634 5
imp 2635 56
all 2636
imp 2637 56
= 2629 5
imp 2639 56
all 2640
imp 2641 56
imp 2638 2642
imp 2633 2643
+ 1850 1
= 2645 17
imp 2646 56
all 2647
imp 2648 56
= 2645 5
imp 2650 56
all 2651
imp 2652 56
imp 70 2653
imp 2649 2654
all 2655
spec 87 1866 403
spec 2656 1864 2657
spec 2644 1849 2658
= 1866 1864
imp 2056 2642
spec 72 1866 403
spec 2661 1864 2662
= 1 1818
subst 2664 1864 1878 2048 2045
subst 2056 1878 1864 2665 2102
mp 2660 2663 2666
mp 2628 2659 2667
= 2620 2111
imp 2669 56
all 2670
imp 2671 56
= 2634 2121
imp 2673 56
all 2674
imp 2675 56
imp 2130 2638
imp 2676 2677
+ 2134 1
= 2679 17
imp 2680 56
all 2681
imp 2682 56
= 2679 5
imp 2684 56
all 2685
imp 2686 56
imp 70 2687
imp 2683 2688
all 2689
spec 87 1864 403
spec 2690 2148 2691
spec 2678 1849 2692
+ 625 1
= 2694 1303
imp 2695 56
all 2696
imp 2697 56
= 2634 2167
imp 2699 56
all 2700
imp 2701 56
imp 2166 2702
imp 2698 2703
+ 2133 1
= 2705 2176
imp 2706 56
all 2707
imp 2708 56
+ 2181 1
= 2710 2184
imp 2711 56
all 2712
imp 2713 56
imp 70 2714
imp 2709 2715
all 2716
+ 2192 1
= 2718 74
imp 2719 56
all 2720
imp 2721 56
+ 2199 1
= 2723 97
imp 2724 56
all 2725
imp 2726 56
imp 70 2727
imp 2722 2728
all 2729
all 2730
spec 106 173 403
spec 2731 268 2732
spec 2717 8 2733
spec 2704 8 2734
mp 168 2735 403
mp 2155 2736 2215
mp 2672 2693 2737
mp 2116 2738 2329
mp 2624 2668 2739
intro 2740
mp 180 403 2741
+ 2334 1
= 2743 2167
imp 2744 56
all 2745
imp 2746 56
imp 2747 2698
+ 2342 1
= 2749 18
imp 2750 56
all 2751
imp 2752 56
= 2705 17
imp 2754 56
all 2755
imp 2756 56
imp 2753 2757
all 2758
spec 115 173 403
spec 2759 268 2760
spec 2748 8 2761
= 172 2111
imp 2763 56
all 2764
imp 2765 56
= 2620 171
imp 2767 56
all 2768
imp 2769 56
= 2634 1829
imp 2771 56
all 2772
imp 2773 56
imp 2642 2638
imp 2774 2775
spec 2690 1866 2691
spec 2776 2148 2777
= 1864 1866
imp 1982 2638
spec 72 1864 403
spec 2780 1866 2781
= 1 171
subst 2783 1866 1878 2102 2099
subst 1982 1878 1866 2784 2048
mp 2779 2782 2785
mp 2770 2778 2786
= 2629 2388
imp 2788 56
all 2789
imp 2790 56
imp 2397 2642
imp 2791 2792
spec 2656 1849 2657
spec 2793 2148 2794
mp 179 2795 403
mp 2387 2796 2410
mp 2766 2787 2797
mp 2672 2762 2798
intro 2799
mp 181 2742 2800
intro 2801
gen 2802
gen 2803
gen 2804
gen 2805
gen 2806
gen 2807
mp 190 2619 2808
intro 2809
imp 146 56
= 25 18
imp 2812 56
all 2813
imp 2814 56
= 90 5
imp 2816 56
all 2817
imp 2818 56
imp 83 2819
imp 94 2820
= 1371 17
imp 2822 56
all 2823
imp 2824 56
= 1371 5
imp 2826 56
all 2827
imp 2828 56
imp 70 2829
imp 2825 2830
all 2831
spec 87 17 403
spec 2832 5 2833
spec 2821 8 2834
imp 83 56
= 8 74
imp 2837 56
all 2838
imp 2839 56
imp 2836 2840
spec 141 5 403
spec 2841 17 2842
mp 2811 2843 403
mp 79 2835 2844
= 8 8
spec 2813 1 403
refl 8
law 2848
mp 2846 2847 2849
intro 2850
mp 2815 2845 2851
mp 155 403 2852
intro 2853
= 17 8
= 74 1
imp 2856 2819
spec 72 17 403
spec 2857 8 2858
= 1 18
mp 147 403 403
intro 2861
intro 2862
mp 150 403 2863
intro 2864
dne 2865
mp 146 2866 403
subst 2860 8 17 2867 2849
mp 2855 2859 2868
mp 155 403 2869
intro 2870
mp 2811 2854 2871
intro 2872
dne 2873
intro 2874
gen 2875
gen 2876
gen 2877
mp 159 2810 2878
intro 2879
= 118 5
imp 2881 56
all 2882
imp 2883 56
imp 2884 56
= 8 117
imp 2886 56
all 2887
imp 2888 56
imp 2885 2889
all 2890
imp 141 2891
all 2892
imp 64 56
= 8 0
imp 2895 56
all 2896
imp 2897 56
imp 2894 2898
all 2899
ind 141
spec 64 1 403
mp 64 403 2902
intro 2903
dne 2904
intro 2905
gen 2906
mp 2900 2901 2907
spec 133 1 403
mp 127 2909 403
= 25 215
imp 2911 56
all 2912
imp 2913 56
= 8 191
imp 2915 56
all 2916
imp 2917 56
= 1 17
refl 5
law 2920
subst 2919 5 128 403 2921
spec 124 1 403
spec 123 17 2923
imp 2819 56
= 8 89
imp 2926 56
all 2927
imp 2928 56
imp 2925 2929
spec 2930 1 403
= 192 5
imp 2932 56
all 2933
imp 2934 56
= 192 6
imp 2936 56
all 2937
imp 2938 56
imp 2819 2939
spec 124 17 403
spec 2940 1 2941
mp 83 2942 403
subst 2935 128 5 2922 2943
mp 220 403 2944
intro 2945
mp 2836 2931 2946
mp 2840 2924 2947
subst 2918 128 5 2922 2948
mp 2914 403 2949
intro 2950
gen 2951
mp 131 2910 2952
intro 2953
dne 2954
mp 2889 403 2955
intro 2956
= 8 215
imp 2958 56
all 2959
imp 2960 56
= 1 5
refl 1
law 2963
subst 2962 1 0 403 2964
spec 64 6 403
subst 2961 0 1 2965 2966
mp 2889 403 2967
intro 2968
mp 127 2957 2969
intro 2970
dne 2971
intro 2972
gen 2973
intro 2974
gen 2975
mp 2893 2908 2976
mp 142 2880 2977
intro 2978
= 128 0
imp 2980 56
= 6 128
imp 2982 56
all 2983
imp 2984 56
imp 2981 2985
imp 133 2986
all 2987
= 0 0
imp 2989 56
= 0 128
imp 2991 56
all 2992
imp 2993 56
imp 2990 2994
ind 133
refl 0
law 2997
mp 2989 403 2998
intro 2999
dne 3000
intro 3001
mp 2995 2996 3002
= 128 128
spec 2983 1 403
refl 128
law 3006
mp 3004 3005 3007
intro 3008
intro 3009
intro 3010
gen 3011
mp 2988 3003 3012
mp 134 2979 3013
intro 3014
= 216 117
imp 3016 56
all 3017
imp 3018 56
spec 3017 1 403
= 2425 128
= 1 97
refl 25
law 3023
subst 3022 25 5 403 3024
subst 2919 5 25 3025 2921
+ 1876 2035
= 1 209
= 209 1
+ 2035 1876
+ 5 74
+ 3031 1876
= 3032 1
+ 1876 17
+ 1 3034
spec 1892 17 1894
+ 17 1876
+ 1 3037
+ 74 1876
+ 5 3039
= 3040 8
spec 1607 1876 1608
refl 3038
law 3043
subst 3041 3037 3034 3042 3044
+ 3031 1
= 3046 1908
spec 22 17 1958
spec 3047 1876 3048
subst 3033 3038 3035 3045 3049
subst 3033 3035 3027 3036 3050
s 2035
= 1 3032
+ 2035 0
s 3054
+ 3031 0
s 3056
= 3057 128
add0 2035
law 3059
refl 3055
law 3061
subst 3058 3054 2035 3060 3062
addS 2035 0
law 3064
subst 3033 3055 3052 3063 3065
refl 3030
law 3067
subst 3053 3030 3052 3066 3068
= 209 128
spec 1607 1 1608
refl 2488
law 3072
subst 3070 25 2035 3071 3073
subst 3029 3052 3030 3069 3074
subst 3029 3030 3027 3051 3075
subst 3028 2488 3027 3076 3073
+ 3034 1
+ 1876 74
+ 3079 5
= 3080 1
+ 1876 97
= 3082 1889
refl 1905
law 3084
subst 3083 25 2035 3071 3085
+ 3079 1
= 3087 1923
+ 1876 5
+ 3089 1
= 3090 1891
all 3091
spec 23 1876 403
spec 3092 17 3093
spec 3088 1 3094
subst 3081 1905 3027 3086 3095
= 2425 13
= 215 1
= 1 3039
= 3039 1
+ 17 0
s 3101
+ 74 0
s 3103
= 3104 128
add0 17
law 3106
refl 3102
law 3108
subst 3105 3101 17 3107 3109
addS 17 0
law 3111
subst 3100 3102 117 3110 3112
refl 3037
law 3114
subst 3099 3037 117 3113 3115
subst 3098 3037 3034 3042 3116
refl 118
law 3118
subst 3097 117 3034 3117 3119
subst 2493 3078 3027 3096 3120
subst 2493 3027 2488 3077 3121
subst 3021 25 5 3026 3122
mp 119 3020 3123
intro 3124
mp 3019 403 3125
intro 3126
gen 3127
mp 69 403 3128
intro 3129
dne 3130
intro 3131
gen 3132
gen 3133
mp 125 3015 3134
intro 3135
spec 92 1 403
+ 75 5
= 3138 18
= 1704 75
= 174 74
imp 3140 3141
+ 173 1
= 3143 8
= 173 5
imp 3144 3145
all 3146
spec 40 75 403
spec 3147 17 3148
spec 3142 5 3149
+ 174 17
= 3151 1
+ 1 3031
+ 95 5
= 1 3154
= 3154 1
+ 17 89
+ 3157 5
= 3158 1
+ 5 1606
spec 32 74 2233
+ 17 174
= 3162 25
refl 1908
law 3164
subst 3163 75 1606 2263 3165
+ 3157 1
= 3167 2289
spec 1946 74 1947
spec 3168 1 3169
subst 3159 1908 3160 3166 3170
subst 3159 3160 3153 3161 3171
= 3154 13
spec 1522 5 1523
refl 108
law 3175
subst 3173 97 3031 3174 3176
subst 3156 3046 3153 3172 3177
subst 3155 108 3153 3178 3176
+ 1606 5
+ 2227 17
= 3181 1
+ 1 97
+ 5 95
= 3184 8
refl 3183
law 3186
subst 3185 97 3031 3174 3187
+ 2227 1
= 3189 1617
spec 22 74 1958
spec 3190 5 3191
subst 3182 3183 3153 3188 3192
= 3151 2035
refl 3138
law 3195
subst 3194 75 1606 2263 3196
subst 3152 3180 3153 3193 3197
subst 3152 3153 108 3179 3198
subst 3152 108 18 403 3199
mp 3139 3150 3200
mp 76 3137 3201
intro 3202
mp 94 403 3203
intro 3204
gen 3205
mp 111 403 3206
intro 3207
dne 3208
intro 3209
gen 3210
gen 3211
gen 3212
mp 116 3136 3213
intro 3214
+ 2519 1
= 3216 95
imp 3217 56
all 3218
imp 3219 56
+ 2532 1
= 3221 2519
imp 3222 56
all 3223
imp 3224 56
+ 2519 8
= 3226 95
spec 3223 8 403
+ 2532 18
= 3229 1606
= 1 163
= 1 611
refl 428
law 3233
subst 3232 428 89 403 3234
refl 89
law 3236
subst 3231 89 428 3235 3237
+ 611 1
= 3229 3239
= 1 74
= 1 174
refl 75
law 3243
subst 3242 75 17 403 3244
refl 17
law 3246
subst 3241 17 75 3245 3247
= 3229 1
+ 74 163
+ 5 3250
+ 1 3251
+ 428 75
+ 611 174
= 1 3254
= 3254 1
+ 1987 1606
+ 1990 2227
= 3258 1
+ 1 3250
+ 5 3260
spec 32 3250 2233
+ 163 1606
+ 5 3263
+ 160 2227
+ 17 3265
= 3266 25
= 3265 1
+ 1 2519
+ 5 2532
= 3270 8
spec 1567 74 1568
refl 3269
law 3273
subst 3271 2519 3250 3272 3274
spec 1411 74 2023
subst 3268 3269 3260 3275 3276
refl 3264
law 3278
subst 3267 3263 3260 3277 3279
+ 1990 1
= 3281 2075
spec 1946 163 1947
spec 3282 1606 3283
subst 3259 3264 3261 3280 3284
subst 3259 3261 3252 3262 3285
+ 1987 75
+ 1990 174
= 3288 3281
refl 3287
law 3290
subst 3289 75 1606 2263 3291
= 3254 2267
refl 3253
law 3294
subst 3293 428 1987 2019 3295
subst 3256 3287 3257 3292 3296
subst 3256 3257 3252 3286 3297
subst 3255 3253 3252 3298 3295
+ 3250 13
+ 89 160
+ 3301 1984
= 3302 1
+ 74 1988
+ 89 1991
= 3305 1
+ 74 1987
+ 1 3307
+ 89 1990
+ 5 3309
= 3310 8
spec 2290 163 2291
refl 3308
law 3313
subst 3311 3307 3251 3312 3314
spec 1618 1987 2296
subst 3306 3308 3252 3315 3316
+ 74 2010
+ 89 2012
= 3319 90
refl 3318
law 3321
subst 3320 2010 1988 2025 3322
+ 3301 1
+ 89 1409
= 3324 3325
spec 1425 163 1426
spec 3326 13 3327
subst 3303 3318 3304 3323 3328
subst 3303 3304 3252 3317 3329
+ 3250 8
+ 3301 18
= 3332 3324
refl 3331
law 3334
subst 3333 8 13 2038 3335
= 3229 2042
refl 3226
law 3338
subst 3337 2519 3250 3272 3339
subst 3249 3331 3300 3336 3340
subst 3249 3300 3252 3330 3341
subst 3249 3252 3253 3299 3342
subst 3240 75 17 3248 3343
subst 3230 428 89 3238 3344
mp 3227 3228 3345
intro 3346
mp 3225 403 3347
intro 3348
gen 3349
mp 78 403 3350
intro 3351
dne 3352
mp 3220 403 3353
intro 3354
gen 3355
mp 93 403 3356
intro 3357
dne 3358
intro 3359
intro 3360
gen 3361
gen 3362
gen 3363
gen 3364
mp 107 3215 3365
intro 3366
= 90 17
imp 3368 56
all 3369
imp 3370 56
= 1371 74
imp 3372 56
all 3373
imp 3374 56
= 1616 17
spec 3373 8 403
+ 163 18
= 3378 1
= 3378 13
= 1 89
= 1 173
refl 174
law 3383
subst 3382 174 74 403 3384
refl 74
law 3386
subst 3381 74 174 3385 3387
+ 173 5
= 1 3389
= 3389 1
+ 1542 5
= 3392 1
+ 5 1521
spec 32 89 2233
+ 17 428
= 3396 25
spec 1399 1 1400
refl 1617
law 3399
subst 3397 90 1521 3398 3400
spec 2255 1 2256
subst 3393 1617 3394 3401 3402
subst 3393 3394 2279 3395 3403
= 3389 13
refl 1704
law 3406
subst 3405 174 2227 2269 3407
subst 3391 3189 2279 3404 3408
subst 3390 1704 2279 3409 3407
= 3378 1371
refl 1616
law 3412
subst 3411 8 13 2038 3413
subst 3379 2299 2279 2309 3414
subst 3379 2279 1704 3410 3415
subst 3380 174 74 3388 3416
subst 3379 75 17 3248 3417
mp 3376 3377 3418
intro 3419
mp 3375 403 3420
intro 3421
gen 3422
mp 78 403 3423
intro 3424
dne 3425
mp 3371 403 3426
intro 3427
gen 3428
mp 78 403 3429
intro 3430
dne 3431
intro 3432
intro 3433
gen 3434
gen 3435
gen 3436
mp 88 3367 3437
intro 3438
+ 5 0
= 3440 1
spec 68 0 403
= 3101 1
add0 5
law 3444
subst 3443 5 1 403 3445
mp 3441 3442 3446
intro 3447
intro 3448
gen 3449
gen 3450
mp 73 3439 3451
intro 3452
spec 62 1 403
spec 3 1 403
mp 3 3454 3455
intro 3456
gen 3457
mp 65 3453 3458
intro 3459
+ 1 0
= 3461 1
spec 57 0 403
add0 1
law 3464
mp 3462 3463 3465
intro 3466
gen 3467
mp 60 3460 3468
intro 3469
* 5 128
* 128 5
= 3471 3472
imp 52 3473
all 3474
* 1 0
= 3476 42
ind 52
* 5 0
= 3479 1
* 0 5
= 1 3481
spec 43 1 403
refl 42
law 3484
subst 3482 42 0 3483 3485
mul0 1
law 3487
subst 3480 0 42 3486 3488
mp 3477 3478 3489
* 17 6
= 3491 1
+ 46 5
* 17 5
+ 3494 17
= 3495 1
+ 51 5
* 6 17
= 1 3498
spec 49 1 403
spec 48 5 3500
refl 3472
law 3502
subst 3499 3472 3497 3501 3503
= 3495 2035
refl 3493
law 3506
subst 3505 46 51 403 3507
subst 3496 3497 3472 3504 3508
mulS 5 1
law 3510
subst 3492 3493 3472 3509 3511
intro 3512
gen 3513
mp 3475 3490 3514
gen 3515
mp 54 3470 3516
intro 3517
* 6 128
+ 3471 128
= 3519 3520
imp 48 3521
all 3522
* 128 0
+ 3476 0
= 3524 3525
ind 48
* 6 0
= 3528 1
= 0 1
+ 3479 0
= 1 3531
add0 3476
law 3533
refl 3525
law 3535
subst 3532 3525 3476 3534 3536
= 1 3479
refl 3476
law 3539
subst 3538 3476 0 3488 3540
subst 3530 3476 3525 3537 3541
mul0 128
law 3543
subst 3529 0 3525 3542 3544
mp 3526 3527 3545
* 117 6
= 3547 1
+ 45 6
* 117 5
+ 3550 117
= 3551 1
+ 47 6
+ 3494 5
+ 3554 117
= 3555 1
+ 47 5
s 3557
+ 3554 17
s 3559
= 3560 1
+ 3493 1
s 3562
+ 3495 5
s 3564
= 3565 1
+ 3493 128
+ 3495 6
+ 1 6
= 3568 3569
= 1 3491
refl 3471
law 3572
subst 3571 3471 3493 3511 3573
refl 3567
law 3575
subst 3570 3493 3471 3574 3576
= 1 3568
addS 3493 1
law 3579
subst 3578 3567 3563 3580 3576
subst 3566 3567 3520 3577 3581
= 3560 128
+ 3554 1
+ 3494 1
+ 3585 5
= 3584 3586
* 74 17
+ 3588 5
+ 3589 1
+ 3588 1
+ 3591 5
= 3590 3592
all 3593
spec 29 46 403
spec 3594 1 3595
spec 3587 5 3596
refl 3558
law 3598
subst 3583 3557 3562 3597 3599
subst 3561 3563 3520 3582 3600
addS 47 5
law 3602
subst 3556 3558 3520 3601 3603
+ 1 117
= 3551 3605
refl 3549
law 3607
subst 3606 45 47 403 3608
subst 3552 3553 3520 3604 3609
mulS 6 1
law 3611
subst 3548 3549 3520 3610 3612
intro 3613
gen 3614
mp 3523 3546 3615
gen 3616
mp 50 3518 3617
intro 3618
* 0 128
= 3620 0
imp 43 3621
all 3622
* 0 0
= 3624 0
ind 43
mul0 0
law 3627
mp 3625 3626 3628
* 0 6
= 3630 1
+ 42 0
+ 3481 0
= 3633 1
add0 42
law 3635
subst 3634 42 0 403 3636
mulS 0 1
law 3638
subst 3631 3632 0 3637 3639
intro 3640
gen 3641
mp 3623 3629 3642
mp 44 3619 3643
intro 3644
+ 17 128
+ 5 128
= 3646 3647
imp 3648 37
imp 38 3649
all 3650
= 3440 3461
imp 3652 66
ind 38
= 17 1
subst 3443 3461 1 3465 403
= 1 3101
refl 3440
law 3658
subst 3657 3440 5 3445 3659
subst 3655 3440 1 3656 3660
intro 3661
mp 3653 3654 3662
= 2488 9
inj 25 8
law 3665
+ 74 6
= 3667 1
addS 5 1
law 3669
subst 3668 3647 9 3670 403
= 1 3667
addS 17 1
law 3673
refl 3646
law 3675
subst 3672 3646 2488 3674 3676
subst 3029 3646 9 3671 3677
mp 3664 3666 3678
mp 36 403 3679
intro 3680
intro 3681
gen 3682
mp 3651 3663 3683
gen 3684
gen 3685
mp 41 3645 3686
intro 3687
+ 74 18
= 3689 1
+ 170 5
= 3691 1
+ 1984 1
+ 2059 1
= 3694 2000
spec 1946 17 1947
spec 3695 1 3696
= 3691 13
refl 19
law 3699
subst 3698 18 1984 2091 3700
subst 3692 3693 31 3697 3701
= 1 3691
= 2162 1999
spec 1706 5 1707
spec 3704 1 3705
subst 3703 19 20 3706 3700
subst 3690 19 31 3702 3707
gen 3708
gen 3709
gen 3710
mp 35 3688 3711
intro 3712
+ 17 13
+ 97 17
= 1 3715
spec 1706 1 1707
spec 1945 5 3717
refl 26
law 3719
subst 3716 26 3714 3718 3720
= 3689 75
refl 20
law 3723
subst 3722 8 13 2038 3724
subst 3690 3714 26 3721 3725
subst 3692 20 26 3726 3706
gen 3727
gen 3728
gen 3729
mp 30 3713 3730
intro 3731
+ 18 128
+ 17 3647
= 3733 3734
imp 21 3735
all 3736
+ 8 0
+ 5 3461
= 3738 3739
ind 21
+ 18 0
= 3742 1
= 18 25
= 1 3440
refl 3461
law 3746
subst 3745 3461 1 3465 3747
subst 3744 1 3461 3748 2849
add0 8
law 3750
subst 3743 8 3739 3749 3751
mp 3740 3741 3752
+ 170 6
= 3754 1
s 19
s 3691
= 3757 1
s 20
s 3689
= 3760 1
+ 17 9
s 18
+ 74 3763
= 3764 75
+ 17 6
= 1 3766
refl 3647
law 3768
subst 3767 3647 9 3670 3769
refl 3762
law 3771
subst 3765 9 3647 3770 3772
= 1 3764
addS 17 8
law 3775
subst 3774 3762 3759 3776 3772
subst 3761 3762 3734 3773 3777
= 3757 128
refl 3756
law 3780
subst 3779 19 20 403 3781
subst 3758 3759 3734 3778 3782
addS 18 1
law 3784
subst 3755 3756 3734 3783 3785
intro 3786
gen 3787
mp 3737 3753 3788
gen 3789
gen 3790
mp 24 3732 3791
intro 3792
+ 128 5
= 3647 3794
imp 14 3795
all 3796
= 3461 2
ind 14
+ 0 5
= 1 3800
refl 2
law 3802
subst 3801 2 1 3455 3803
subst 3441 1 2 3804 3465
mp 3798 3799 3805
= 3766 1
= 3763 1
s 13
+ 6 17
= 1 3810
spec 11 1 403
spec 10 5 3812
refl 3794
law 3814
subst 3811 3794 3809 3813 3815
= 3763 128
refl 9
law 3818
subst 3817 8 13 403 3819
subst 3808 3809 3794 3816 3820
subst 3807 9 3794 3821 3670
intro 3822
gen 3823
mp 3797 3806 3824
gen 3825
mp 16 3793 3826
intro 3827
+ 6 128
s 3647
= 3829 3830
imp 10 3831
all 3832
+ 128 0
s 3461
= 3834 3835
ind 10
+ 6 0
= 3838 1
subst 2982 1 3461 3748 3007
add0 128
law 3841
subst 3839 128 3835 3840 3842
mp 3836 3837 3843
+ 117 6
= 3845 1
s 7
+ 117 5
s 3848
= 3849 1
s 9
s 3763
= 3852 128
refl 3851
law 3854
subst 3853 9 3647 3770 3855
= 3849 128
refl 3847
law 3858
subst 3857 7 9 403 3859
subst 3850 3851 3830 3856 3860
addS 6 1
law 3862
subst 3846 3847 3830 3861 3863
intro 3864
gen 3865
mp 3833 3844 3866
gen 3867
mp 12 3828 3868
intro 3869
+ 0 128
= 3871 128
imp 3 3872
all 3873
+ 0 0
= 3875 0
ind 3
add0 0
law 3878
mp 3876 3877 3879
+ 0 6
= 3881 1
s 2
s 3800
= 3884 128
refl 3883
law 3886
subst 3885 2 1 403 3887
addS 0 1
law 3889
subst 3882 3883 128 3888 3890
intro 3891
gen 3892
mp 3874 3880 3893
mp 4 3870 3894"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = (n1 + n2)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((((∀ n10 : Nat, ((((n0 + n7) + n10) = (n1 + n6)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n6 + n3)) + n10) = (n7 + n2)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((((n0 + n9) + (n7 + n8)) + n10) = ((n1 + n8) + (n6 + n9))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ ((n6 + n9) + (n3 + n8))) + n10) = ((n7 + n8) + (n2 + n9))) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n10 : Nat, (((((n0 + n9) + (n7 + n8)) + n10) = ((n1 + n8) + (n6 + n9))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ ((n6 + n9) + (n3 + n8))) + n10) = ((n7 + n8) + (n2 + n9))) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((n0 + n7) + n10) = (n1 + n6)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n6 + n3)) + n10) = (n7 + n2)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (n0 + n7)) + n10) = (n1 + n6)) → False)) → False) → (((((∀ n10 : Nat, ((((n6 + n3) + n10) = (n7 + n2)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((n0 + n9) + (n7 + n8))) + n10) = ((n1 + n8) + (n6 + n9))) → False)) → False) → (((((∀ n10 : Nat, (((((n6 + n9) + (n3 + n8)) + n10) = ((n7 + n8) + (n2 + n9))) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n10 : Nat, ((((Nat.succ ((n0 + n9) + (n7 + n8))) + n10) = ((n1 + n8) + (n6 + n9))) → False)) → False) → (((((∀ n10 : Nat, (((((n6 + n9) + (n3 + n8)) + n10) = ((n7 + n8) + (n2 + n9))) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n0 + n7)) + n10) = (n1 + n6)) → False)) → False) → (((((∀ n10 : Nat, ((((n6 + n3) + n10) = (n7 + n2)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, ((n0 + n3) = (n1 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((∃ n10 : Nat, (((n0 + n7) + n10) = (n1 + n6))) ∧ ((∃ n10 : Nat, (((Nat.succ (n6 + n3)) + n10) = (n7 + n2))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))))))) → ((∃ n10 : Nat, ((((n0 + n9) + (n7 + n8)) + n10) = ((n1 + n8) + (n6 + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ ((n6 + n9) + (n3 + n8))) + n10) = ((n7 + n8) + (n2 + n9)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, (((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11)))))))))) ∧ (((∃ n10 : Nat, ((((n0 + n9) + (n7 + n8)) + n10) = ((n1 + n8) + (n6 + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ ((n6 + n9) + (n3 + n8))) + n10) = ((n7 + n8) + (n2 + n9)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, (((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11))))))))) → ((∃ n10 : Nat, (((n0 + n7) + n10) = (n1 + n6))) ∧ ((∃ n10 : Nat, (((Nat.succ (n6 + n3)) + n10) = (n7 + n2))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ (n0 + n7)) + n10) = (n1 + n6))) ∧ ((∃ n10 : Nat, (((n6 + n3) + n10) = (n7 + n2))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))))))) → ((∃ n10 : Nat, (((Nat.succ ((n0 + n9) + (n7 + n8))) + n10) = ((n1 + n8) + (n6 + n9)))) ∧ ((∃ n10 : Nat, ((((n6 + n9) + (n3 + n8)) + n10) = ((n7 + n8) + (n2 + n9)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, (((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11)))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ ((n0 + n9) + (n7 + n8))) + n10) = ((n1 + n8) + (n6 + n9)))) ∧ ((∃ n10 : Nat, ((((n6 + n9) + (n3 + n8)) + n10) = ((n7 + n8) + (n2 + n9)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, (((n6 + n9) + (0 + ((n5 * n10) + (n4 * n11)))) = ((n7 + n8) + (0 + ((n4 * n10) + (n5 * n11))))))))) → ((∃ n10 : Nat, (((Nat.succ (n0 + n7)) + n10) = (n1 + n6))) ∧ ((∃ n10 : Nat, (((n6 + n3) + n10) = (n7 + n2))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n5 * n10) + (n4 * n11)))) = (n7 + (n8 + ((n4 * n10) + (n5 * n11))))))))))))))))))))))) :=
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
