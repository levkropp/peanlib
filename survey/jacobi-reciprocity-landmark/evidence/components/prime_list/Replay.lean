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
= 85 0
imp 86 10
all 87
imp 88 10
* 6 2
= 90 4
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 0
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
v n5
* 4 6
+ 104 105
* 4 2
+ 82 107
= 106 108
imp 109 10
all 110
imp 111 10
imp 112 10
all 113
imp 114 10
imp 115 10
= 84 82
= 6 82
imp 117 118
+ 83 2
= 120 84
imp 121 10
all 122
imp 123 10
= 32 84
imp 125 10
all 126
imp 127 10
* 84 14
+ 129 2
= 130 0
imp 131 10
imp 128 132
imp 133 10
imp 134 10
all 135
imp 136 10
imp 124 137
imp 138 10
imp 119 139
imp 140 10
* 83 6
s 142
= 85 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 83
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
* 6 40
s 157
+ 158 2
s 24
* 160 0
s 161
= 159 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 157
= 4 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
imp 64 175
imp 30 176
all 177
all 178
imp 23 10
imp 179 180
imp 181 10
imp 182 10
imp 156 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 188 10
all 189
imp 190 10
* 14 14
* 104 6
+ 192 193
* 104 2
+ 26 195
= 194 196
imp 197 10
all 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 203 10
all 204
imp 205 10
+ 14 105
+ 83 107
= 207 208
imp 209 10
all 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 206 215
imp 215 206
imp 217 10
imp 216 218
imp 219 10
imp 191 220
imp 141 221
imp 116 222
imp 103 223
all 224
all 225
all 226
all 227
= 85 4
imp 229 10
all 230
imp 231 10
= 90 104
imp 233 10
all 234
imp 235 10
= 2 4
imp 96 237
imp 236 238
all 239
imp 240 10
imp 232 241
imp 242 10
+ 26 193
+ 82 195
= 244 245
imp 246 10
all 247
imp 248 10
imp 249 10
all 250
imp 251 10
imp 252 10
= 120 4
imp 254 10
all 255
imp 256 10
+ 83 14
= 258 0
imp 257 259
+ 4 2
= 261 83
imp 262 10
all 263
imp 264 10
= 14 82
imp 265 266
imp 267 10
imp 260 268
imp 269 10
= 130 4
imp 271 10
imp 128 272
imp 273 10
imp 274 10
all 275
imp 276 10
imp 124 277
imp 278 10
imp 119 279
imp 280 10
v n9
* 6 282
s 283
+ 284 2
= 285 162
imp 286 10
all 287
imp 288 10
+ 167 283
= 4 290
imp 291 10
all 292
imp 293 10
imp 294 10
imp 289 295
imp 296 10
imp 64 297
imp 30 298
all 299
all 300
imp 301 180
imp 302 10
imp 303 10
imp 156 304
imp 305 10
imp 306 10
all 307
imp 308 10
imp 309 10
all 310
imp 311 10
+ 14 193
+ 4 195
= 313 314
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 321 10
+ 83 195
= 313 323
imp 324 10
all 325
imp 326 10
imp 327 10
all 328
imp 329 10
imp 322 330
imp 312 331
imp 281 332
imp 270 333
imp 253 334
imp 243 335
all 336
all 337
all 338
all 339
all 340
imp 341 10
imp 228 342
imp 343 10
imp 344 10
imp 81 345
imp 346 10
= 85 14
imp 348 10
all 349
imp 350 10
= 90 0
imp 352 10
all 353
imp 354 10
= 2 14
imp 96 356
imp 355 357
all 358
imp 359 10
imp 351 360
imp 361 10
= 85 6
imp 363 10
all 364
imp 365 10
= 90 14
imp 367 10
all 368
imp 369 10
= 2 6
imp 96 371
imp 370 372
all 373
imp 374 10
imp 366 375
imp 376 10
= 6 84
imp 378 10
= 2 84
imp 380 10
= 6 2
imp 382 10
= 2 82
imp 117 384
* 84 6
+ 386 2
= 387 0
imp 388 10
imp 128 389
imp 390 10
imp 391 10
all 392
imp 393 10
imp 124 394
imp 395 10
imp 385 396
imp 397 10
* 14 6
+ 2 2
= 399 400
imp 401 10
all 402
imp 403 10
* 26 6
+ 192 405
* 26 2
+ 104 407
= 406 408
imp 409 10
all 410
imp 411 10
imp 412 10
all 413
imp 414 10
imp 415 10
all 416
imp 417 10
imp 418 206
imp 206 418
imp 420 10
imp 419 421
imp 422 10
imp 404 423
imp 423 404
imp 425 10
imp 424 426
imp 427 10
imp 428 10
imp 398 429
imp 430 10
imp 431 10
imp 281 432
imp 433 10
imp 434 10
all 435
imp 436 10
imp 437 10
all 438
imp 439 10
imp 383 440
imp 381 441
imp 379 442
imp 377 443
imp 362 444
all 445
all 446
= 14 84
imp 448 10
= 25 33
imp 450 10
all 451
imp 452 10
* 24 40
s 454
= 32 455
imp 456 10
all 457
imp 458 10
* 2 455
+ 460 6
= 282 461
imp 462 10
all 463
imp 464 10
imp 465 10
imp 459 466
imp 467 10
imp 381 10
imp 377 469
imp 470 10
imp 468 471
imp 453 472
all 473
all 474
s 26
+ 476 2
s 33
* 478 6
s 479
= 477 480
imp 481 10
all 482
imp 483 10
* 2 480
+ 485 26
= 14 486
imp 487 10
all 488
imp 489 10
imp 490 10
imp 484 491
imp 492 10
= 32 40
imp 494 10
all 495
imp 496 10
* 1 4
s 498
= 25 499
imp 500 10
all 501
imp 502 10
* 2 499
+ 504 14
= 104 505
imp 506 10
all 507
imp 508 10
imp 509 10
imp 503 510
imp 511 10
v n11
* 1 513
s 514
= 32 515
imp 516 10
all 517
imp 518 10
v n12
* 2 515
+ 521 6
= 520 522
imp 523 10
all 524
imp 525 10
imp 526 10
imp 519 527
imp 528 10
s 399
+ 530 2
s 1
* 532 4
s 533
= 531 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 399
= 104 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 547 10
imp 529 548
imp 549 10
imp 550 10
imp 512 551
imp 552 10
imp 553 10
all 554
imp 555 10
imp 556 10
all 557
imp 558 10
imp 497 559
all 560
imp 561 10
imp 493 562
imp 563 10
imp 564 10
imp 156 565
imp 566 10
imp 567 10
all 568
imp 569 10
imp 570 10
all 571
imp 572 10
s 104
+ 574 2
= 575 480
imp 576 10
all 577
imp 578 10
+ 485 104
= 14 580
imp 581 10
all 582
imp 583 10
imp 584 10
imp 579 585
imp 586 10
* 5 520
s 588
= 32 589
imp 590 10
all 591
imp 592 10
v n13
* 2 589
+ 595 6
= 594 596
imp 597 10
all 598
imp 599 10
imp 600 10
imp 593 601
imp 602 10
v n14
= 90 604
imp 605 10
all 606
imp 607 10
imp 608 118
imp 608 10
* 0 6
+ 192 611
v n16
* 0 2
+ 613 614
= 612 615
imp 616 10
all 617
imp 618 10
imp 619 10
all 620
imp 621 10
imp 622 10
all 623
imp 624 10
= 6 83
imp 625 626
imp 625 10
imp 628 378
imp 629 10
imp 627 630
imp 631 10
imp 610 632
imp 633 10
imp 609 634
imp 635 10
imp 636 10
imp 603 637
imp 638 10
imp 639 10
all 640
imp 641 10
imp 642 548
imp 643 10
imp 644 10
imp 512 645
imp 646 10
imp 647 10
all 648
imp 649 10
imp 650 10
all 651
imp 652 10
imp 497 653
all 654
imp 655 10
imp 587 656
imp 657 10
imp 658 10
imp 156 659
imp 660 10
imp 661 10
all 662
imp 663 10
imp 664 10
all 665
imp 666 10
* 40 2
= 668 4
imp 669 10
all 670
imp 671 10
imp 672 118
imp 672 10
v n10
* 675 6
+ 192 676
* 675 2
+ 26 678
= 677 679
imp 680 10
all 681
imp 682 10
imp 683 10
all 684
imp 685 10
imp 686 10
all 687
imp 688 10
imp 689 626
imp 689 10
imp 691 378
imp 692 10
imp 690 693
imp 694 10
imp 674 695
imp 696 10
imp 673 697
imp 698 10
= 130 675
imp 700 10
imp 128 701
imp 702 10
imp 703 10
all 704
imp 705 10
imp 124 706
imp 707 10
imp 119 708
imp 709 10
= 387 26
imp 711 10
imp 128 712
imp 713 10
imp 714 10
all 715
imp 716 10
imp 124 717
imp 718 10
imp 385 719
imp 720 10
= 14 83
imp 404 722
imp 404 10
imp 724 448
imp 725 10
imp 723 726
imp 727 10
imp 728 10
imp 721 729
imp 730 10
imp 731 10
imp 710 732
imp 733 10
imp 734 10
all 735
imp 736 10
imp 737 10
all 738
imp 739 10
s 84
* 741 6
+ 4 742
* 14 0
* 741 2
+ 744 745
= 743 746
imp 747 10
all 748
imp 749 10
imp 750 10
all 751
imp 752 10
imp 740 753
imp 699 754
imp 667 755
imp 573 756
imp 475 757
all 758
all 759
all 760
all 761
all 762
imp 449 763
imp 103 764
all 765
all 766
all 767
imp 447 768
imp 347 769"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
+ 276 1
= 388 374
imp 389 89
all 390
imp 391 89
+ 379 127
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 392 398
imp 399 89
= 7 0
imp 401 89
all 402
imp 403 89
v n7
* 276 405
s 406
= 7 407
imp 408 89
all 409
imp 410 89
v n8
* 1 407
+ 413 5
= 412 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 411 419
imp 420 89
s 69
+ 422 1
s 276
* 424 142
s 425
= 423 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 69
= 255 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
imp 439 89
imp 421 440
imp 441 89
imp 442 89
imp 351 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 404 451
all 452
imp 453 89
imp 400 454
imp 455 89
imp 456 89
imp 387 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
= 1 51
imp 465 466
all 467
all 468
all 469
* 253 412
s 471
= 7 472
imp 473 89
all 474
imp 475 89
v n9
* 1 472
+ 478 5
= 477 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 476 484
imp 485 89
v n10
= 59 487
imp 488 89
all 489
imp 490 89
= 5 0
imp 491 492
imp 491 89
* 17 17
+ 495 163
v n12
* 127 1
+ 497 498
= 496 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
= 5 51
imp 509 510
imp 509 89
= 5 371
imp 512 513
imp 514 89
imp 511 515
imp 516 89
imp 494 517
imp 518 89
imp 493 519
imp 520 89
imp 521 89
imp 486 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 527 440
imp 528 89
imp 529 89
imp 351 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 404 538
all 539
imp 540 89
imp 400 541
imp 542 89
imp 543 89
imp 387 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 466
all 553
all 554
all 555
all 556
+ 51 1
= 558 5
imp 559 89
all 560
imp 561 89
= 25 69
imp 563 89
all 564
imp 565 89
imp 562 566
all 567
all 568
= 70 5
imp 570 89
all 571
imp 572 89
imp 207 123
imp 573 574
all 575
all 576
= 48 5
imp 578 89
all 579
imp 580 89
imp 581 206
all 582
= 59 17
imp 584 89
all 585
imp 586 89
imp 587 119
imp 573 588
all 589
all 590
= 59 51
imp 592 89
all 593
imp 594 89
imp 595 466
all 596
= 372 5
imp 598 89
all 599
imp 600 89
imp 466 89
= 1 5
imp 602 603
imp 587 604
all 605
imp 606 89
imp 601 607
imp 608 89
imp 595 89
imp 609 610
all 611
= 372 17
imp 613 89
all 614
imp 615 89
= 59 127
imp 617 89
all 618
imp 619 89
= 1 17
imp 602 621
imp 620 622
all 623
imp 624 89
imp 616 625
imp 626 89
= 70 51
imp 628 89
all 629
imp 630 89
imp 631 206
imp 631 89
* 142 5
+ 495 634
* 142 1
+ 51 636
= 635 637
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 466
imp 647 89
= 1 371
imp 649 650
imp 651 89
imp 648 652
imp 653 89
imp 633 654
imp 655 89
imp 632 656
imp 657 89
imp 658 466
imp 627 659
all 660
all 661
imp 562 212
all 663
= 388 255
imp 665 89
all 666
imp 667 89
* 142 127
+ 669 17
= 670 255
imp 671 89
imp 668 672
imp 673 89
= 7 255
imp 675 89
all 676
imp 677 89
+ 634 1
= 679 255
imp 680 89
imp 678 681
imp 682 89
= 127 5
= 17 1
imp 685 89
imp 684 686
imp 687 89
imp 683 688
imp 674 689
all 690
all 691
all 692
all 693
all 694
all 695
= 17 0
imp 697 492
= 558 127
imp 699 89
all 700
imp 701 89
= 7 142
imp 703 89
all 704
imp 705 89
* 127 17
+ 707 1
= 708 142
imp 709 89
imp 706 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 702 715
imp 716 89
imp 698 717
imp 718 89
imp 697 206
+ 163 1
= 721 142
imp 722 89
imp 706 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 702 728
imp 729 89
imp 720 730
imp 731 89
imp 732 119
imp 719 733
all 734
all 735
all 736
all 737
= 7 127
imp 739 89
all 740
imp 741 89
+ 69 1
= 743 127
imp 744 89
imp 742 745
imp 746 89
imp 747 719
all 748
all 749
all 750
all 751
= 371 0
imp 753 492
= 558 371
imp 755 89
all 756
imp 757 89
= 7 371
imp 759 89
all 760
imp 761 89
* 371 17
+ 763 1
= 764 51
imp 765 89
imp 762 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 758 771
imp 772 89
imp 754 773
imp 774 89
imp 753 206
* 371 5
+ 777 1
= 778 142
imp 779 89
imp 762 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 758 785
imp 786 89
imp 776 787
imp 788 89
+ 1 1
= 69 790
imp 791 89
all 792
imp 793 89
= 17 51
imp 794 795
imp 794 89
= 17 371
imp 797 798
imp 799 89
imp 796 800
imp 801 89
imp 802 89
imp 789 803
imp 804 89
imp 805 89
imp 775 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 466
all 815
all 816
= 764 255
imp 818 89
imp 762 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 758 824
imp 825 89
imp 754 826
imp 827 89
imp 828 806
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
= 764 142
imp 837 89
imp 762 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 758 843
imp 844 89
imp 754 845
imp 846 89
= 778 255
imp 848 89
imp 762 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 758 854
imp 855 89
imp 776 856
imp 857 89
imp 858 803
imp 859 89
imp 860 89
imp 847 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 836 869
all 870
all 871
all 872
s 253
* 874 5
s 875
= 388 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 127
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
= 7 256
imp 890 89
all 891
imp 892 89
* 276 412
s 894
= 7 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 5
= 477 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
imp 908 440
imp 909 89
imp 910 89
imp 351 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 893 919
all 920
imp 921 89
imp 889 922
imp 923 89
imp 924 89
imp 387 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
v n6
s 934
* 935 5
s 936
= 254 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 142
= 17 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
= 7 405
imp 951 89
all 952
imp 953 89
* 276 487
s 955
= 7 956
imp 957 89
all 958
imp 959 89
v n11
* 1 956
+ 962 5
= 961 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 960 968
imp 969 89
imp 970 440
imp 971 89
imp 972 89
imp 351 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 954 981
all 982
imp 983 89
imp 950 984
imp 985 89
imp 986 89
imp 387 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
* 253 255
s 996
= 7 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 5
= 934 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
= 17 59
imp 1011 89
imp 1010 1012
imp 1013 89
imp 1014 89
imp 995 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 933 1023
all 1024
all 1025
all 1026
all 1027
* 253 477
s 1029
= 7 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 5
= 487 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
= 59 961
imp 1044 89
all 1045
imp 1046 89
imp 1047 492
imp 1047 89
v n13
+ 1050 498
= 496 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 510
imp 1061 89
imp 1063 513
imp 1064 89
imp 1062 1065
imp 1066 89
imp 1049 1067
imp 1068 89
imp 1048 1069
imp 1070 89
imp 1071 89
imp 1043 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 440
imp 1078 89
imp 1079 89
imp 351 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 893 1088
all 1089
imp 1090 89
imp 889 1091
imp 1092 89
imp 1093 89
imp 387 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
* 253 961
s 1103
= 7 1104
imp 1105 89
all 1106
imp 1107 89
* 1 1104
+ 1109 5
= 497 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1108 1115
imp 1116 89
= 59 1050
imp 1118 89
all 1119
imp 1120 89
imp 1121 492
imp 1121 89
v n15
+ 1124 498
= 496 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 510
imp 1135 89
imp 1137 513
imp 1138 89
imp 1136 1139
imp 1140 89
imp 1123 1141
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 1117 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 440
imp 1152 89
imp 1153 89
imp 351 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 954 1162
all 1163
imp 1164 89
imp 950 1165
imp 1166 89
imp 1167 89
imp 387 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
* 256 934
s 1177
= 7 1178
imp 1179 89
all 1180
imp 1181 89
* 1 1178
+ 1183 5
= 405 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1182 1189
imp 1190 89
= 59 412
imp 1192 89
all 1193
imp 1194 89
imp 1195 492
imp 1195 89
+ 487 498
= 496 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 510
imp 1208 89
imp 1210 513
imp 1211 89
imp 1209 1212
imp 1213 89
imp 1197 1214
imp 1215 89
imp 1196 1216
imp 1217 89
imp 1218 89
imp 1191 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 1012
imp 1225 89
imp 1226 89
imp 1176 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1102 1235
all 1236
all 1237
all 1238
all 1239
all 1240
= 498 17
imp 1242 89
all 1243
imp 1244 89
imp 1245 206
imp 1245 89
* 255 5
+ 495 1248
* 255 1
+ 142 1250
= 1249 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 466
imp 1261 89
imp 1263 650
imp 1264 89
imp 1262 1265
imp 1266 89
imp 1247 1267
imp 1268 89
imp 1246 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
all 1274
all 1275
= 558 6
imp 1277 89
all 1278
imp 1279 89
all 1280
= 294 17
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 293 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
all 1291
all 1292
imp 747 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 562 1299
all 1300
all 1301
imp 492 206
= 558 17
imp 1304 89
all 1305
imp 1306 89
imp 1307 1296
imp 1308 89
imp 1303 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
all 1314
all 1315
= 17 790
imp 1317 89
all 1318
imp 1319 89
imp 1320 466
imp 1320 89
imp 1322 650
imp 1323 89
imp 1321 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
all 1329
imp 836 89
all 1331
imp 1332 89
all 1333
all 1334
+ 142 1248
+ 127 1250
= 1336 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
+ 127 1248
+ 17 1250
= 1345 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
= 1336 1346
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1353 1360
imp 1344 1361
all 1362
all 1363
all 1364
all 1365
+ 161 1248
+ 707 1250
= 1367 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1344 1375
all 1376
all 1377
all 1378
all 1379
* 17 142
+ 1381 1248
* 17 127
+ 1383 1250
= 1382 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1344 1391
all 1392
all 1393
all 1394
all 1395
* 934 5
+ 255 1397
* 934 1
+ 142 1399
= 1398 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
+ 127 1397
+ 17 1399
= 1408 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
* 255 127
+ 1417 1397
+ 161 1399
= 1418 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1416 1426
imp 1407 1427
all 1428
all 1429
all 1430
all 1431
all 1432
* 183 142
s 1434
= 7 1435
imp 1436 89
all 1437
imp 1438 89
* 1 1435
+ 1440 5
= 255 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
imp 650 89
imp 1449 89
imp 609 1450
imp 1451 89
imp 1448 1452
imp 280 1453
all 1454
all 1455
= 184 127
imp 1457 89
all 1458
imp 1459 89
imp 1460 1453
all 1461
all 1462
imp 1456 1463
all 1464
all 1465
all 1466
imp 573 119
imp 119 573
imp 1469 89
imp 1468 1470
imp 1471 89
imp 609 1472
imp 627 1473
all 1474
all 1475
imp 573 89
imp 202 1477
imp 609 1478
imp 627 1479
all 1480
all 1481
imp 513 89
= 778 127
imp 1484 89
imp 762 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 758 1490
imp 1491 89
imp 776 1492
imp 1493 89
+ 495 1397
+ 255 1399
= 1495 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
+ 934 1250
= 1249 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1506 1517
imp 1517 1506
imp 1519 89
imp 1518 1520
imp 1521 89
imp 794 1522
imp 1522 794
imp 1524 89
imp 1523 1525
imp 1526 89
imp 1527 89
imp 1494 1528
imp 1529 89
imp 1530 89
imp 847 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 202 1539
imp 1449 1540
imp 1483 1541
imp 609 1542
imp 627 1543
all 1544
all 1545
= 372 255
imp 1547 89
all 1548
imp 1549 89
= 59 934
imp 1551 89
all 1552
imp 1553 89
= 1 255
imp 602 1555
imp 1554 1556
all 1557
imp 1558 89
imp 1550 1559
imp 1560 89
= 372 142
imp 1562 89
all 1563
imp 1564 89
= 59 255
imp 1566 89
all 1567
imp 1568 89
= 1 142
imp 602 1570
imp 1569 1571
all 1572
imp 1573 89
imp 1565 1574
imp 1575 89
= 142 371
imp 1577 89
= 127 371
imp 1579 89
= 636 255
imp 1581 89
all 1582
imp 1583 89
imp 1584 697
imp 1584 89
+ 405 1399
= 1495 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 795
imp 1597 89
imp 1599 798
imp 1600 89
imp 1598 1601
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1585 1605
imp 1606 89
= 1250 142
imp 1608 89
all 1609
imp 1610 89
imp 1611 492
imp 1611 89
* 405 5
+ 495 1614
* 405 1
+ 934 1616
= 1615 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 510
imp 1627 89
imp 1629 513
imp 1630 89
imp 1628 1631
imp 1632 89
imp 1613 1633
imp 1634 89
imp 1612 1635
imp 1636 89
= 764 405
imp 1638 89
imp 762 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 758 1644
imp 1645 89
imp 754 1646
imp 1647 89
= 778 934
imp 1649 89
imp 762 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 758 1655
imp 1656 89
imp 776 1657
imp 1658 89
imp 1659 803
imp 1660 89
imp 1661 89
imp 1648 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
s 371
* 1671 5
+ 142 1672
* 1671 1
+ 1383 1674
= 1673 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1670 1682
imp 1637 1683
imp 1607 1684
imp 1580 1685
imp 1578 1686
imp 1576 1687
imp 1561 1688
imp 1546 1689
all 1690
all 1691
all 1692
all 1693
all 1694
+ 127 634
+ 17 636
= 1696 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
+ 17 634
+ 127 636
= 1705 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1704 1713
all 1714
all 1715
all 1716
= 5 790
imp 1718 89
all 1719
imp 1720 89
* 371 1
= 1722 5
imp 1723 89
all 1724
imp 1725 89
imp 1721 1726
imp 1726 1721
imp 1728 89
imp 1727 1729
imp 1730 89
all 1731
imp 231 89
all 1733
imp 1734 89
imp 1735 206
all 1736
= 498 18
imp 1738 89
all 1739
imp 1740 89
= 498 5
imp 1742 89
all 1743
imp 1744 89
imp 1741 1745
imp 1245 1746
all 1747
all 1748
all 1749
imp 1741 1245
imp 1745 1751
all 1752
all 1753
all 1754
+ 17 163
+ 0 498
= 1756 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 573
all 1765
all 1766
imp 573 1764
all 1768
all 1769
= 1 127
imp 697 1771
+ 498 5
= 1773 142
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 742 1778
imp 1779 89
imp 702 1780
imp 1781 89
imp 1772 1782
imp 1783 89
imp 747 1784
all 1785
all 1786
all 1787
all 1788
imp 492 621
+ 70 5
= 1791 127
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 249 1796
imp 1797 89
imp 1307 1798
imp 1799 89
imp 1790 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
all 1805
all 1806
imp 188 123
all 1808
all 1809
imp 753 603
+ 1722 5
= 1812 17
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 762 1817
imp 1818 89
imp 758 1819
imp 1820 89
imp 1811 1821
imp 1822 89
imp 207 466
imp 1823 1824
all 1825
all 1826
imp 1784 747
imp 719 1828
imp 702 1829
all 1830
all 1831
all 1832
all 1833
imp 1784 744
imp 719 1835
all 1836
all 1837
all 1838
all 1839
+ 142 498
= 1756 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1802 1848
all 1849
all 1850
all 1851
+ 17 142
+ 1853 1248
+ 17 127
+ 1855 1250
= 1854 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 1344
all 1864
all 1865
all 1866
all 1867
imp 1344 1863
all 1869
all 1870
all 1871
all 1872
+ 127 17
+ 1874 636
= 1696 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 1745
imp 1745 1882
imp 1884 89
imp 1883 1885
imp 1886 89
all 1887
all 1888
all 1889
+ 1855 1
= 1891 5
imp 1892 89
all 1893
imp 1894 89
imp 201 1895
imp 1704 1896
all 1897
all 1898
all 1899
+ 5 127
= 184 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 123
imp 1704 1906
all 1907
all 1908
all 1909
imp 742 119
imp 1460 1911
imp 1704 1912
all 1913
all 1914
all 1915
+ 17 498
= 1756 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
all 1924
all 1925
* 0 5
+ 127 1927
+ 17 48
= 1928 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 119
imp 119 1936
imp 1938 89
imp 1937 1939
imp 1940 89
all 1941
all 1942
= 142 0
= 5 127
imp 1944 1945
= 558 255
imp 1947 89
all 1948
imp 1949 89
= 184 255
imp 1951 89
all 1952
imp 1953 89
+ 1250 17
= 1955 142
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1954 1960
imp 1961 89
imp 1950 1962
imp 1963 89
imp 1946 1964
imp 1965 89
imp 1944 621
+ 1250 5
= 1968 127
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 678 1973
imp 1974 89
imp 1950 1975
imp 1976 89
imp 1967 1977
imp 1978 89
imp 1407 119
imp 119 1407
imp 1981 89
imp 1980 1982
imp 1983 89
imp 1979 1984
imp 1966 1985
all 1986
all 1987
all 1988
all 1989
all 1990
imp 697 1945
+ 498 17
= 1993 142
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1460 1998
imp 1999 89
imp 702 2000
imp 2001 89
imp 1992 2002
imp 2003 89
imp 1784 119
imp 2004 2005
all 2006
all 2007
all 2008
all 2009
= 1791 0
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 249 2015
imp 2016 89
imp 1307 2017
imp 2018 89
imp 1303 2019
imp 2020 89
imp 2021 206
all 2022
all 2023
= 70 127
imp 2025 89
all 2026
imp 2027 89
imp 206 2028
imp 2028 206
imp 2030 89
imp 2029 2031
imp 2032 89
imp 1802 2033
all 2034
all 2035
all 2036
+ 142 69
+ 127 70
= 2038 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 492 1771
= 1791 142
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 249 2052
imp 2053 89
imp 1307 2054
imp 2055 89
imp 2047 2056
imp 2057 89
imp 2058 621
all 2059
imp 201 2060
imp 2046 2061
all 2062
all 2063
all 2064
imp 1823 206
all 2066
imp 1721 2067
imp 2067 1721
imp 2069 89
imp 2068 2070
imp 2071 89
all 2072
imp 1721 89
imp 1823 466
all 2075
imp 2074 2076
imp 2076 2074
imp 2078 89
imp 2077 2079
imp 2080 89
all 2081
+ 127 777
+ 17 1722
= 2083 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 1320 1721
imp 1721 1320
imp 2093 89
imp 2092 2094
imp 2095 89
imp 2091 2096
imp 2096 2091
imp 2098 89
imp 2097 2099
imp 2100 89
all 2101
all 2102
imp 753 621
= 1812 127
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 762 2109
imp 2110 89
imp 758 2111
imp 2112 89
imp 2104 2113
imp 2114 89
imp 2115 466
all 2116
imp 753 697
* 371 127
+ 2119 1
* 255 142
= 2120 2121
imp 2122 89
imp 762 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 758 2128
imp 2129 89
imp 2118 2130
imp 2131 89
= 17 679
imp 858 2133
imp 847 2134
imp 2132 2135
all 2136
all 2137
all 2138
imp 2076 2139
imp 2117 2140
all 2141
all 2142
+ 148 1248
+ 1874 1250
= 2144 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 1344 2152
all 2153
all 2154
all 2155
all 2156
+ 255 127
+ 2158 1397
+ 148 1399
= 2159 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 1416 2167
imp 1407 2168
all 2169
all 2170
all 2171
all 2172
all 2173
imp 2152 1344
all 2175
all 2176
all 2177
all 2178
= 18 790
imp 2180 89
all 2181
imp 2182 89
imp 2183 2096
imp 2096 2183
imp 2185 89
imp 2184 2186
imp 2187 89
all 2188
all 2189
= 1 934
imp 753 2191
= 1812 405
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 762 2197
imp 2198 89
imp 758 2199
imp 2200 89
imp 2192 2201
imp 2202 89
imp 2203 466
all 2204
imp 753 1555
= 1812 934
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 762 2211
imp 2212 89
imp 758 2213
imp 2214 89
imp 2206 2215
imp 2216 89
imp 2217 466
all 2218
= 764 412
imp 2220 89
imp 762 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 758 2226
imp 2227 89
imp 754 2228
imp 2229 89
= 142 51
imp 794 2231
imp 797 1577
imp 2233 89
imp 2232 2234
imp 2235 89
imp 2236 89
imp 1659 2237
imp 2238 89
imp 2239 89
imp 2230 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
= 127 51
imp 794 2249
imp 797 1579
imp 2251 89
imp 2250 2252
imp 2253 89
imp 2254 89
imp 1659 2255
imp 2256 89
imp 2257 89
imp 1648 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
* 412 405
= 764 2267
imp 2268 89
imp 762 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 758 2274
imp 2275 89
imp 754 2276
imp 2277 89
imp 2278 1662
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
+ 17 1672
+ 669 1674
= 2287 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2286 2295
imp 2266 2296
imp 2248 2297
imp 2219 2298
imp 2205 2299
all 2300
all 2301
all 2302
all 2303
all 2304
all 2305
= 1 69
imp 753 2307
= 1812 707
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 762 2313
imp 2314 89
imp 758 2315
imp 2316 89
imp 2308 2317
imp 2318 89
imp 2319 466
all 2320
imp 2076 2321
imp 2117 2322
all 2323
all 2324
+ 777 51
= 1722 2326
imp 2327 89
all 2328
all 2329
imp 2329 89
imp 2331 89
all 2332
= 2326 790
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
+ 1722 51
= 5 2340
imp 2341 89
all 2342
imp 2343 89
imp 2074 2344
imp 2344 2074
imp 2346 89
imp 2345 2347
imp 2348 89
all 2349
imp 1726 89
imp 2344 2351
all 2352
imp 573 1483
imp 2344 2354
all 2355
all 2356
* 0 0
+ 2358 1
= 2359 0
imp 2360 89
all 2361
imp 2362 89
* 51 51
= 558 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 201 89
imp 2372 219
all 2373
all 2374
* 5 5
s 2376
+ 2377 1
* 6 6
= 2378 2379
imp 2380 89
all 2381
imp 2382 89
all 2383
+ 2376 1
= 2385 2376
imp 2386 89
all 2387
imp 2388 89
imp 2383 89
imp 2389 2390
imp 2391 89
all 2392
= 2385 17
imp 2394 89
all 2395
imp 2396 89
= 184 2379
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2397 2402
imp 2403 89
= 2385 276
imp 2405 89
all 2406
imp 2407 89
+ 424 1
= 2409 2379
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2408 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2404 2419
all 2420
all 2421
imp 2404 89
all 2423
imp 2424 89
all 2425
imp 510 89
imp 609 89
imp 202 2428
imp 2427 2429
imp 573 2430
all 2431
all 2432
imp 201 2428
imp 616 2434
imp 573 2435
all 2436
all 2437
= 254 127
imp 2439 89
all 2440
imp 2441 89
s 161
+ 2443 1
= 2444 163
imp 2445 89
all 2446
imp 2447 89
imp 123 2448
imp 1307 2449
imp 2442 2450
all 2451
all 2452
all 2453
all 2454
= 7 2376
imp 2456 89
all 2457
imp 2458 89
imp 601 2459
all 2460
imp 2404 249
imp 616 2462
all 2463
all 2464
all 2462
imp 601 2466
all 2467
imp 603 89
imp 2469 89
imp 602 2470
imp 2471 89
imp 2472 89
imp 587 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2428 2478
imp 601 2479
all 2480
imp 492 89
imp 207 2482
imp 573 2483
all 2484
all 2485
imp 249 89
imp 601 2487
imp 2488 89
imp 2489 89
imp 587 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2428 2495
imp 601 2496
all 2497
+ 495 1
= 2499 127
imp 2500 89
all 2501
imp 2502 89
= 2385 127
imp 2504 89
all 2505
imp 2506 89
= 388 2379
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2507 2512
imp 2513 89
imp 2514 123
imp 2503 2515
all 2516
all 2517
all 2518
all 2515
imp 587 89
imp 2520 2521
imp 601 2522
all 2523
imp 2524 89
imp 601 2525
imp 2526 89
imp 609 2527
imp 2527 609
imp 2529 89
imp 2528 2530
imp 2531 89
all 2532
imp 620 89
imp 219 2534
imp 601 2535
all 2536
imp 2537 627
imp 2401 2538
imp 616 2539
all 2540
all 2541
= 372 371
imp 2543 89
all 2544
imp 2545 89
= 59 371
imp 2547 89
all 2548
imp 2549 89
imp 602 650
imp 2550 2551
all 2552
imp 2553 89
imp 2546 2554
imp 2555 89
imp 2076 1449
imp 1449 2076
imp 2558 89
imp 2557 2559
imp 2560 89
imp 609 2561
all 2562
= 184 142
imp 2564 89
all 2565
imp 2566 89
* 183 255
s 2568
= 7 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 5
= 934 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 1452
imp 2567 2583
all 2584
all 2585
s 261
= 388 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 678 919
all 2601
imp 2602 89
imp 2600 2603
imp 2604 89
imp 2605 89
imp 387 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 2076
imp 2586 2615
all 2616
all 2617
all 2618
all 2619
imp 587 587
imp 102 2621
all 2622
imp 2623 89
imp 92 2624
imp 2625 89
imp 2626 89
imp 102 2627
imp 2628 89
all 2629
= 59 142
imp 2631 89
all 2632
imp 2633 89
imp 620 587
imp 2634 2635
all 2636
imp 2637 89
imp 587 2638
imp 2639 89
imp 2640 89
imp 620 2641
imp 2642 89
imp 2634 587
imp 620 2644
all 2645
imp 2646 89
imp 620 2647
imp 2648 89
imp 2649 89
imp 587 2650
imp 2651 89
imp 2643 2652
all 2653
all 2654
all 2655
= 636 127
imp 2657 89
all 2658
imp 2659 89
imp 1704 1353
imp 2660 2661
all 2662
all 2663
all 2664
all 2665
imp 1569 587
imp 2634 2667
all 2668
imp 2669 89
imp 2634 2670
imp 2671 89
imp 2672 89
imp 620 2673
imp 2674 89
imp 620 2667
all 2676
imp 2677 89
imp 2634 2678
imp 2679 89
imp 2680 89
imp 587 2681
imp 2682 89
imp 2675 2683
imp 1344 2684
all 2685
all 2686
all 2687
all 2688
= 127 0
= 5 17
imp 2690 2691
= 558 142
imp 2693 89
all 2694
imp 2695 89
+ 636 17
= 2697 127
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2567 2702
imp 2703 89
imp 2696 2704
imp 2705 89
imp 2692 2706
imp 2707 89
imp 1569 2644
all 2709
imp 2710 89
imp 620 2711
imp 2712 89
imp 2713 89
imp 2634 2714
imp 2715 89
imp 2683 2716
imp 2708 2717
all 2718
all 2719
all 2720
all 2721
= 25 127
imp 2723 89
all 2724
imp 2725 89
imp 2643 89
all 2727
imp 2728 89
imp 2726 2729
all 2730
all 2731
all 2732
all 2729
all 2734
imp 573 1745
imp 1245 2736
all 2737
all 2738
all 2739
* 707 1
= 2741 163
imp 2742 89
all 2743
imp 2744 89
imp 573 2745
all 2746
all 2747
all 2748
imp 697 89
imp 2745 573
imp 2750 2751
all 2752
all 2753
all 2754
= 498 255
imp 2756 89
all 2757
imp 2758 89
= 498 142
imp 2760 89
all 2761
imp 2762 89
imp 1569 2634
imp 1554 2764
all 2765
imp 2766 89
imp 2763 2767
imp 2768 89
imp 2769 89
imp 2759 2770
imp 2771 89
* 17 255
= 59 2773
imp 2774 89
all 2775
imp 2776 89
= 59 1381
imp 2778 89
all 2779
imp 2780 89
= 59 1383
imp 2782 89
all 2783
imp 2784 89
imp 2781 2785
imp 2777 2786
imp 2772 2787
all 2788
all 2789
all 2790
all 2791
all 2792
all 1469
all 2794
imp 587 466
imp 620 2796
all 2797
= 55 17
imp 2799 89
all 2800
imp 2801 89
imp 587 595
imp 620 2803
all 2804
imp 2805 89
imp 97 2806
imp 2807 89
imp 2808 89
imp 2802 2809
imp 2810 89
imp 2798 2811
all 2812
all 2813
= 498 69
imp 2815 89
all 2816
imp 2817 89
imp 1245 2818
all 2819
all 2820
all 2821
imp 620 466
imp 587 2823
all 2824
= 59 707
imp 2826 89
all 2827
imp 2828 89
imp 2829 620
imp 620 2829
imp 2831 89
imp 2830 2832
imp 2833 89
imp 2825 2834
all 2835
all 2836
all 2837
imp 2634 466
imp 587 2839
all 2840
imp 2829 587
imp 587 2829
imp 2843 89
imp 2842 2844
imp 2845 89
imp 2841 2846
all 2847
all 2848
all 2849
= 372 127
imp 2851 89
all 2852
imp 2853 89
imp 602 1771
imp 2634 2855
all 2856
imp 2857 89
imp 2854 2858
imp 2859 89
imp 1745 89
imp 2818 89
imp 2861 2862
imp 1247 2863
imp 2860 2864
all 2865
all 2866
all 2867
imp 609 601
all 2869
= 184 0
imp 2871 89
all 2872
imp 2873 89
* 5 255
s 2875
+ 2876 1
s 183
* 2878 127
s 2879
= 2877 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 2875
= 142 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
imp 322 2893
imp 2874 2894
all 2895
all 2896
imp 387 89
imp 2897 2898
imp 2899 89
imp 2900 89
imp 387 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
all 2909
= 558 69
imp 2911 89
all 2912
imp 2913 89
imp 562 2914
imp 1307 2915
all 2916
all 2917
= 8 127
imp 2919 89
all 2920
imp 2921 89
imp 2922 587
imp 562 2923
all 2924
imp 136 89
imp 2925 2926
imp 2927 89
imp 2928 89
imp 562 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
all 2934
all 2935
imp 331 322
all 2937
all 2938
all 2939
all 2940
imp 322 89
all 2942
imp 2943 89
all 2944
all 2945
all 2946
* 5 2376
s 2948
= 58 2949
imp 2950 89
all 2951
imp 2952 89
imp 562 2953
all 2954
* 707 59
* 163 70
= 2956 2957
all 2958
all 2959
all 2960
all 2961
= 8 142
imp 2963 89
all 2964
imp 2965 89
imp 2966 1569
imp 562 2967
all 2968
* 2569 5
* 276 255
s 2971
* 2972 1
s 2973
= 2970 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 249 2981
imp 2726 2982
imp 2969 2983
imp 2696 2984
all 2985
all 2986
all 2987
all 2988
s 70
* 5 2990
+ 2991 1
* 17 2992
s 2993
* 422 2990
= 2994 2995
all 2996
all 2997
all 2998
imp 219 620
imp 562 3000
all 3001
* 6 142
s 3003
* 3004 1
* 338 17
s 3006
= 3005 3007
imp 3008 89
all 3009
imp 3010 89
imp 742 3011
all 3012
imp 3013 89
all 3014
imp 3015 89
imp 3002 3016
imp 1307 3017
all 3018
all 3019
s 281
+ 707 5
* 3021 3022
+ 17 3023
* 1 3022
+ 3025 17
* 3026 276
+ 3027 5
= 3024 3028
all 3029
all 3030
all 3031
all 3032
* 338 1
= 3034 5
imp 3035 89
all 3036
imp 3037 89
+ 255 5
= 3039 344
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 342 3044
imp 3045 89
imp 3038 3046
imp 351 3047
all 3048
all 3049
all 3050
all 3051
all 3052
imp 2922 2634
imp 562 3054
all 3055
= 5 344
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 342 3061
imp 3062 89
* 183 934
s 3064
= 7 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 5
= 405 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
= 127 3071
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3069 3083
imp 3084 89
imp 3078 3085
imp 1954 3086
all 3087
all 3088
imp 3089 89
imp 3063 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 2922 3095
imp 3056 3096
imp 702 3097
all 3098
all 3099
all 3100
all 3101
imp 322 2966
all 3103
all 3104
all 3105
all 3106
= 143 5
imp 3108 89
all 3109
imp 3110 89
= 127 1441
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 1439 3116
imp 3117 89
imp 3078 3118
imp 1954 3119
all 3120
all 3121
imp 3122 89
all 3123
imp 3124 89
imp 3111 3125
imp 2925 3126
imp 562 3127
all 3128
all 3129
all 3130
all 3131
= 184 934
imp 3133 89
all 3134
imp 3135 89
* 183 405
s 3137
= 7 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 5
= 412 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 322
imp 3136 3152
all 3153
all 3154
imp 3155 89
imp 2600 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
all 3164
all 3165
all 3166
all 3167
* 183 412
s 3169
= 7 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 5
= 477 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
imp 3183 3078
imp 1954 3184
all 3185
all 3186
imp 1448 3078
imp 1460 3188
imp 3187 3189
all 3190
all 3191
all 3192
all 3193
all 3194
all 3195
all 3196
* 5 405
s 3198
+ 3199 1
= 3200 2880
imp 3201 89
all 3202
imp 3203 89
+ 2885 3198
= 142 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 322 3212
imp 3136 3213
all 3214
all 3215
imp 2600 89
imp 3216 3217
imp 3218 89
imp 3219 89
imp 387 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
= 184 935
imp 3229 89
all 3230
imp 3231 89
imp 3232 3213
all 3233
all 3234
* 127 255
s 3236
+ 3237 1
= 3238 876
imp 3239 89
all 3240
imp 3241 89
+ 881 3236
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 3250 89
imp 3235 3251
imp 3252 89
imp 3253 89
imp 387 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3228 3262
all 3263
all 3264
all 3265
imp 3228 89
all 3267
imp 3268 89
all 3269
all 3270
* 5 934
s 3272
+ 3273 1
= 3274 2880
imp 3275 89
all 3276
imp 3277 89
+ 2885 3272
= 142 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 322 3286
imp 2874 3287
all 3288
all 3289
imp 400 89
imp 3290 3291
imp 3292 89
imp 3293 89
imp 387 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 466
all 3303
all 3304
imp 889 89
imp 3235 3306
imp 3307 89
imp 3308 89
imp 387 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
= 184 405
imp 3318 89
all 3319
imp 3320 89
* 5 412
s 3322
+ 3323 1
= 3324 2880
imp 3325 89
all 3326
imp 3327 89
+ 2885 3322
= 142 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 322 3336
imp 3321 3337
all 3338
all 3339
* 256 5
s 3341
= 388 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 127
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
imp 3355 89
imp 3340 3356
imp 3357 89
imp 3358 89
imp 387 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
* 1 127
= 5 3368
imp 3369 89
imp 3367 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3317 3375
all 3376
all 3377
all 3378
* 5 477
s 3380
+ 3381 1
= 3382 2880
imp 3383 89
all 3384
imp 3385 89
+ 2885 3380
= 142 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 322 3394
imp 3321 3395
all 3396
all 3397
= 254 3342
imp 3399 89
all 3400
imp 3401 89
+ 3347 142
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 89
imp 3398 3411
imp 3412 89
imp 3413 89
imp 387 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
* 477 412
* 5 3423
s 3424
+ 3425 1
= 3426 2880
imp 3427 89
all 3428
imp 3429 89
+ 2885 3424
= 142 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 322 3438
imp 3321 3439
all 3440
all 3441
s 669
+ 3443 1
= 3444 3342
imp 3445 89
all 3446
imp 3447 89
+ 3347 669
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 3442 3457
imp 3458 89
imp 3459 89
imp 387 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3367 3468
imp 3422 3469
all 3470
all 3471
all 3472
all 3473
all 3474
+ 51 498
= 496 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 562 3483
imp 209 3484
all 3485
all 3486
imp 609 602
all 3488
+ 255 634
+ 0 636
= 3490 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
= 764 127
imp 3500 89
imp 762 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 758 3506
imp 3507 89
imp 754 3508
imp 3509 89
imp 3136 3337
all 3511
all 3512
imp 3513 3217
imp 3514 89
imp 3515 89
imp 387 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
= 1705 637
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 1517 3531
imp 3531 1517
imp 3533 89
imp 3532 3534
imp 3535 89
imp 3524 3536
imp 3510 3537
imp 3499 3538
imp 2860 3539
all 3540
all 3541
all 3542
all 3543
+ 934 1248
+ 0 1250
= 3545 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
+ 51 17
= 3555 127
imp 2696 3556
= 143 51
imp 3558 89
all 3559
imp 3560 89
imp 3561 697
imp 3562 89
imp 3557 3563
imp 3564 89
imp 3136 3395
all 3566
all 3567
imp 3568 3217
imp 3569 89
imp 3570 89
imp 387 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
+ 17 1248
= 3580 1251
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
+ 51 1250
= 3580 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3588 3596
imp 3579 3597
imp 847 3598
imp 3565 3599
imp 3554 3600
imp 1576 3601
all 3602
all 3603
all 3604
all 3605
all 3606
imp 3607 89
imp 3544 3608
imp 3609 89
imp 3610 89
imp 3168 3611
imp 3612 89
= 372 405
imp 3614 89
all 3615
imp 3616 89
= 1 405
imp 602 3618
imp 1195 3619
all 3620
imp 3621 89
imp 3617 3622
imp 3623 89
= 934 371
imp 3625 89
= 1616 934
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
= 1616 255
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 753 2690
* 371 142
+ 3638 1
= 3639 405
imp 3640 89
imp 762 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 758 3646
imp 3647 89
imp 3637 3648
imp 3649 89
= 934 183
= 184 412
imp 3652 89
all 3653
imp 3654 89
* 5 487
s 3656
+ 3657 1
= 3658 2880
imp 3659 89
all 3660
imp 3661 89
+ 2885 3656
= 142 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3662 3668
imp 3669 89
imp 322 3670
imp 3655 3671
all 3672
all 3673
imp 950 89
imp 3674 3675
imp 3676 89
imp 3677 89
imp 387 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3655 3395
all 3687
all 3688
= 388 937
imp 3690 89
all 3691
imp 3692 89
+ 942 127
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 3701 89
imp 3689 3702
imp 3703 89
imp 3704 89
imp 387 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
* 477 5
+ 495 3714
* 477 1
+ 2267 3716
= 3715 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
+ 412 3716
= 3715 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
+ 405 3716
= 3715 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3738 3749
imp 3749 3738
imp 3751 89
imp 3750 3752
imp 3753 89
imp 3727 3754
imp 3754 3727
imp 3756 89
imp 3755 3757
imp 3758 89
imp 3713 3759
imp 3686 3760
imp 3651 3761
imp 3650 3762
imp 3636 3763
imp 3631 3764
imp 3626 3765
imp 3624 3766
imp 3613 3767
all 3768
all 3769
all 3770
all 3771
all 3772
all 3773
all 3774
imp 798 89
+ 669 1250
= 1249 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
= 1249 1337
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 1261 3797
imp 3797 1261
imp 3799 89
imp 3798 3800
imp 3801 89
imp 3787 3802
imp 3802 3787
imp 3804 89
imp 3803 3805
imp 3806 89
imp 2861 3807
imp 1247 3808
imp 3776 3809
imp 2860 3810
imp 3613 3811
all 3812
all 3813
all 3814
imp 1247 1745
imp 2818 3816
imp 3816 2818
imp 3818 89
imp 3817 3819
imp 3820 89
imp 2860 3821
all 3822
all 3823
all 3824
= 372 934
imp 3826 89
all 3827
imp 3828 89
= 59 405
imp 3830 89
all 3831
imp 3832 89
imp 602 2191
imp 3833 3834
all 3835
imp 3836 89
imp 3829 3837
imp 3838 89
= 255 371
imp 3840 89
= 1399 255
imp 3842 89
all 3843
imp 3844 89
imp 3845 697
imp 3845 89
* 412 5
+ 495 3848
* 412 1
+ 405 3850
= 3849 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 795
imp 3861 89
imp 3863 798
imp 3864 89
imp 3862 3865
imp 3866 89
imp 3847 3867
imp 3868 89
imp 3846 3869
imp 3870 89
= 1399 142
imp 3872 89
all 3873
imp 3874 89
imp 3875 492
imp 3875 89
+ 934 3850
= 3849 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 510
imp 3888 89
imp 3890 513
imp 3891 89
imp 3889 3892
imp 3893 89
imp 3877 3894
imp 3895 89
imp 3876 3896
imp 3897 89
= 1399 2121
imp 3899 89
all 3900
imp 3901 89
imp 3902 206
imp 3902 89
* 405 934
+ 3905 3850
= 3849 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 466
imp 3916 89
imp 3918 650
imp 3919 89
imp 3917 3920
imp 3921 89
imp 3904 3922
imp 3923 89
imp 3903 3924
imp 3925 89
imp 3926 2295
imp 3898 3927
imp 3871 3928
imp 3841 3929
imp 3839 3930
imp 3613 3931
all 3932
all 3933
all 3934
all 3935
all 3936
all 3937
imp 3183 1452
imp 3321 3939
all 3940
all 3941
+ 935 1
s 405
* 3944 5
s 3945
= 3943 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 934
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
= 7 412
imp 3960 89
all 3961
imp 3962 89
* 276 961
s 3964
= 7 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 5
= 497 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
imp 3978 440
imp 3979 89
imp 3980 89
imp 351 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3963 3989
all 3990
imp 3991 89
imp 3959 3992
imp 3993 89
imp 3994 89
imp 387 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
+ 256 1
= 4004 3946
imp 4005 89
all 4006
imp 4007 89
+ 3951 255
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
* 253 497
s 4017
= 7 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 5
= 1050 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
v n14
= 59 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 492
imp 4036 89
v n16
+ 4039 498
= 496 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 510
imp 4050 89
imp 4052 513
imp 4053 89
imp 4051 4054
imp 4055 89
imp 4038 4056
imp 4057 89
imp 4037 4058
imp 4059 89
imp 4060 89
imp 4031 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 440
imp 4067 89
imp 4068 89
imp 351 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 3963 4077
all 4078
imp 4079 89
imp 4016 4080
imp 4081 89
imp 4082 89
imp 387 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
= 3850 142
imp 4092 89
all 4093
imp 4094 89
imp 4095 492
imp 4095 89
* 487 5
+ 495 4098
* 487 1
+ 934 4100
= 4099 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 510
imp 4111 89
imp 4113 513
imp 4114 89
imp 4112 4115
imp 4116 89
imp 4097 4117
imp 4118 89
imp 4096 4119
imp 4120 89
= 764 487
imp 4122 89
imp 762 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 758 4128
imp 4129 89
imp 754 4130
imp 4131 89
imp 4132 1662
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 1682
imp 4121 4141
imp 4091 4142
imp 4003 4143
imp 3942 4144
all 4145
all 4146
all 4147
all 4148
all 4149
imp 3776 4150
imp 2860 4151
imp 1546 4152
imp 3613 4153
all 4154
all 4155
all 4156
= 487 3176
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 3174 4162
imp 4163 89
imp 4164 1452
imp 3321 4165
all 4166
all 4167
= 1050 3971
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 3969 4173
imp 4174 89
imp 4175 440
imp 4176 89
imp 4177 89
imp 351 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 3963 4186
all 4187
imp 4188 89
imp 3959 4189
imp 4190 89
imp 4191 89
imp 387 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
= 4032 4024
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4022 4205
imp 4206 89
= 59 1124
imp 4208 89
all 4209
imp 4210 89
imp 4211 492
imp 4211 89
v n17
+ 4214 498
= 496 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 510
imp 4225 89
imp 4227 513
imp 4228 89
imp 4226 4229
imp 4230 89
imp 4213 4231
imp 4232 89
imp 4212 4233
imp 4234 89
imp 4235 89
imp 4207 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 440
imp 4242 89
imp 4243 89
imp 351 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 3963 4252
all 4253
imp 4254 89
imp 4016 4255
imp 4256 89
imp 4257 89
imp 387 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
= 3716 142
imp 4267 89
all 4268
imp 4269 89
imp 4270 492
imp 4270 89
* 961 5
+ 495 4273
* 961 1
+ 934 4275
= 4274 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 510
imp 4286 89
imp 4288 513
imp 4289 89
imp 4287 4290
imp 4291 89
imp 4272 4292
imp 4293 89
imp 4271 4294
imp 4295 89
= 764 961
imp 4297 89
imp 762 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 758 4303
imp 4304 89
imp 754 4305
imp 4306 89
imp 4307 1662
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 1682
imp 4296 4316
imp 4266 4317
imp 4200 4318
imp 4168 4319
all 4320
all 4321
all 4322
all 4323
all 4324
imp 1580 4325
imp 1576 4326
imp 1546 4327
imp 3613 4328
= 59 4039
imp 4330 89
all 4331
imp 4332 89
imp 4333 492
imp 4333 89
v n18
+ 4336 498
= 496 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 510
imp 4347 89
imp 4349 513
imp 4350 89
imp 4348 4351
imp 4352 89
imp 4335 4353
imp 4354 89
imp 4334 4355
imp 4356 89
imp 4357 89
imp 4031 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 440
imp 4364 89
imp 4365 89
imp 351 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 3963 4374
all 4375
imp 4376 89
imp 4016 4377
imp 4378 89
imp 4379 89
imp 387 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
= 4100 142
imp 4389 89
all 4390
imp 4391 89
imp 4392 492
imp 4392 89
* 497 5
+ 495 4395
* 497 1
+ 934 4397
= 4396 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 510
imp 4408 89
imp 4410 513
imp 4411 89
imp 4409 4412
imp 4413 89
imp 4394 4414
imp 4415 89
imp 4393 4416
imp 4417 89
= 764 497
imp 4419 89
imp 762 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 758 4425
imp 4426 89
imp 754 4427
imp 4428 89
imp 4429 1662
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 1682
imp 4418 4438
imp 4388 4439
imp 4003 4440
imp 3942 4441
all 4442
all 4443
all 4444
all 4445
all 4446
imp 1578 4447
imp 1561 4448
imp 1546 4449
imp 3613 4450
all 4451
hyp
spec 4156 17 4453
spec 4452 5 4454
spec 4329 1 4455
mp 3613 4456 4453
mp 1546 4457 4453
mp 2860 4458 4453
mp 3776 4459 4453
intro 4460
intro 4461
gen 4462
gen 4463
gen 4464
intro 4465
intro 4466
intro 4467
= 184 3944
imp 4469 89
all 4470
imp 4471 89
imp 4472 3939
all 4473
all 4474
s 3944
* 4476 5
s 4477
= 3943 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 934
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
s 412
= 7 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 3989
all 4497
imp 4498 89
imp 4491 4499
imp 4500 89
imp 4501 89
imp 387 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
= 4004 4478
imp 4511 89
all 4512
imp 4513 89
+ 4483 255
= 17 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4496 4077
all 4523
imp 4524 89
imp 4522 4525
imp 4526 89
imp 4527 89
imp 387 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 4142
imp 4510 4537
imp 4475 4538
all 4539
all 4540
all 4541
all 4542
imp 4149 4543
all 4544
imp 3151 1452
imp 2874 4546
all 4547
all 4548
= 3943 374
imp 4550 89
all 4551
imp 4552 89
+ 379 934
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4553 4559
imp 4560 89
imp 404 981
all 4562
imp 4563 89
imp 4561 4564
imp 4565 89
imp 4566 89
imp 387 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
= 4004 374
imp 4576 89
all 4577
imp 4578 89
+ 379 255
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4579 4585
imp 4586 89
imp 404 1162
all 4588
imp 4589 89
imp 4587 4590
imp 4591 89
imp 4592 89
imp 387 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
= 1616 142
imp 4602 89
all 4603
imp 4604 89
imp 4605 492
imp 4605 89
+ 934 3716
= 3715 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 510
imp 4618 89
imp 4620 513
imp 4621 89
imp 4619 4622
imp 4623 89
imp 4607 4624
imp 4625 89
imp 4606 4626
imp 4627 89
= 764 477
imp 4629 89
imp 762 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 758 4635
imp 4636 89
imp 754 4637
imp 4638 89
imp 4639 1662
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 1682
imp 4628 4648
imp 4601 4649
imp 4575 4650
imp 4549 4651
all 4652
all 4653
all 4654
all 4655
ind 4149
= 1616 51
imp 4658 89
all 4659
imp 4660 89
imp 4661 492
imp 4661 89
+ 51 3716
= 3715 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 510
imp 4674 89
imp 4676 513
imp 4677 89
imp 4675 4678
imp 4679 89
imp 4663 4680
imp 4681 89
imp 4662 4682
imp 4683 89
= 778 51
imp 4685 89
imp 762 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 758 4691
imp 4692 89
imp 776 4693
imp 4694 89
imp 4695 803
imp 4696 89
imp 4697 89
imp 4639 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
* 127 142
+ 4707 1674
= 2287 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 404 4077
all 4716
imp 4717 89
imp 400 4718
imp 4719 89
imp 4720 89
imp 387 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 466
= 4032 479
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 476 4735
imp 4736 89
imp 4737 4236
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 440
imp 4743 89
imp 4744 89
imp 351 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 404 4753
all 4754
imp 4755 89
imp 400 4756
imp 4757 89
imp 4758 89
imp 387 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 466
all 4768
imp 486 4358
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 440
imp 4775 89
imp 4776 89
imp 351 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 404 4785
all 4786
imp 4787 89
imp 400 4788
imp 4789 89
imp 4790 89
imp 387 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 466
all 4800
all 4801
spec 556 934 4453
spec 4802 255 4803
spec 4769 142 4804
spec 4730 17 4805
mp 4601 4806 4453
refl 17
law 4808
subst 1771 17 51 4807 4809
+ 51 1672
+ 707 1674
= 4811 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
= 372 412
imp 4820 89
all 4821
imp 4822 89
= 59 477
imp 4824 89
all 4825
imp 4826 89
= 1 412
imp 602 4828
imp 4827 4829
all 4830
imp 4831 89
imp 4823 4832
imp 4833 89
= 3850 51
imp 4835 89
all 4836
imp 4837 89
imp 4838 206
imp 4838 89
+ 51 4100
= 4099 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 466
imp 4851 89
imp 4853 650
imp 4854 89
imp 4852 4855
imp 4856 89
imp 4840 4857
imp 4858 89
imp 4839 4859
imp 4860 89
imp 4861 466
imp 4834 4862
spec 661 934 4453
spec 4863 5 4864
mp 3624 4865 4453
mp 4684 4866 4453
refl 5
law 4868
subst 621 5 51 4867 4869
* 17 51
+ 4871 1674
= 4811 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
= 778 477
imp 4880 89
imp 762 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 758 4886
imp 4887 89
imp 776 4888
imp 4889 89
imp 4890 803
imp 4891 89
imp 4892 89
imp 775 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
= 778 487
imp 4902 89
imp 762 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 758 4908
imp 4909 89
imp 776 4910
imp 4911 89
imp 4912 803
imp 4913 89
imp 4914 89
imp 775 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 466
spec 816 934 4453
spec 4924 1 4925
imp 4132 4698
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 4923
imp 4307 806
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 778 961
imp 4944 89
imp 762 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 758 4950
imp 4951 89
imp 776 4952
imp 4953 89
imp 4954 803
imp 4955 89
imp 4956 89
imp 847 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4943 4965
all 4966
spec 872 934 4453
spec 4967 51 4968
spec 4935 1 4969
mp 4706 4970 4453
mp 4901 4926 4971
refl 1
law 4973
subst 603 1 51 4972 4974
* 1671 0
+ 51 4976
+ 2364 1674
= 4977 4978
imp 4979 89
all 4980
imp 4981 89
= 4811 4978
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
spec 4987 0 4453
+ 2364 4976
= 4977 4989
spec 4980 0 4453
= 4977 1
= 1 4989
= 4989 1
+ 51 0
add0 51
law 4996
= 4977 558
= 4976 1
+ 51 51
+ 51 5000
* 5001 0
mul0 5001
law 5003
* 1 0
= 4976 5005
= 1671 1
+ 5000 51
+ 5000 1
+ 51 558
= 5009 5010
+ 51 5
+ 5012 1
+ 51 8
= 5013 5014
all 5015
spec 23 51 4453
spec 5016 51 5017
spec 5011 51 5018
s 5000
= 1 5008
= 5008 1
+ 5000 0
s 5023
= 5024 208
add0 5000
law 5026
refl 5024
law 5028
subst 5025 5023 5000 5027 5029
addS 5000 0
law 5031
subst 5022 5024 5020 5030 5032
refl 5008
law 5034
subst 5021 5008 5020 5033 5035
= 1671 208
= 1 5000
= 5000 1
s 4995
= 5040 208
refl 5040
law 5042
subst 5041 4995 51 4997 5043
addS 51 0
law 5045
subst 5039 5040 371 5044 5046
refl 5000
law 5048
subst 5038 5000 371 5047 5049
refl 1671
law 5051
subst 5037 371 5000 5050 5052
subst 5007 5020 5008 5036 5053
subst 5007 5008 5001 5019 5054
refl 4976
law 5056
subst 5006 1671 5001 5055 5057
subst 4999 5002 0 5004 5058
refl 4977
law 5060
subst 4998 4976 0 5059 5061
+ 1 4976
= 4989 5063
spec 56 51 4453
refl 4989
law 5066
subst 5064 2364 51 5065 5067
subst 4994 4977 4995 5062 5068
subst 4994 4995 51 4997 5069
subst 4993 4989 51 5070 5067
subst 4992 4995 51 4997 5062
subst 4992 51 4989 5071 5072
mp 4990 4991 5073
intro 5074
mp 4982 4988 5075
intro 5076
subst 4879 51 1 4975 5077
subst 4819 51 5 4870 5078
subst 4715 51 17 4810 5079
intro 5080
imp 1494 2255
imp 5082 89
imp 5083 89
imp 4132 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
subst 5092 127 51 4453 4453
mp 4706 5081 5093
intro 5094
= 3850 5
imp 5096 89
all 5097
imp 5098 89
imp 5099 697
imp 5099 89
+ 127 4100
= 4099 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 795
imp 5112 89
imp 5114 798
imp 5115 89
imp 5113 5116
imp 5117 89
imp 5101 5118
imp 5119 89
imp 5100 5120
imp 5121 89
subst 5122 127 51 4453 4453
mp 4684 5095 5123
intro 5124
imp 404 3989
all 5126
imp 5127 89
imp 400 5128
imp 5129 89
imp 5130 89
imp 387 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 466
= 1050 414
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 411 5145
imp 5146 89
imp 5147 440
imp 5148 89
imp 5149 89
imp 351 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 404 5158
all 5159
imp 5160 89
imp 400 5161
imp 5162 89
imp 5163 89
imp 387 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 466
all 5173
spec 469 255 4453
spec 5174 142 5175
spec 5140 127 5176
mp 4575 5177 4453
mp 2249 5125 5178
intro 5179
intro 5180
intro 5181
intro 5182
intro 5183
gen 5184
gen 5185
gen 5186
gen 5187
mp 4656 4657 5188
s 477
* 5190 5
s 5191
= 254 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 142
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
= 7 487
imp 5206 89
all 5207
imp 5208 89
* 276 1050
s 5210
= 7 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 5
= 4032 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
imp 5224 440
imp 5225 89
imp 5226 89
imp 351 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5209 5235
all 5236
imp 5237 89
imp 5205 5238
imp 5239 89
imp 5240 89
imp 387 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
* 3944 412
s 5250
= 7 5251
imp 5252 89
all 5253
imp 5254 89
* 1 5251
+ 5256 5
= 477 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5255 5262
imp 5263 89
= 255 59
imp 5265 89
imp 5264 5266
imp 5267 89
imp 5268 89
imp 5249 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
s 4492
* 5277 5
s 5278
= 388 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 127
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
= 7 5190
imp 5293 89
all 5294
imp 5295 89
* 276 497
s 5297
= 7 5298
imp 5299 89
all 5300
imp 5301 89
* 1 5298
+ 5303 5
= 1050 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
imp 5311 440
imp 5312 89
imp 5313 89
imp 351 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5296 5322
all 5323
imp 5324 89
imp 5292 5325
imp 5326 89
imp 5327 89
imp 387 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
s 487
* 5337 5
s 5338
= 254 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 142
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
= 7 961
imp 5353 89
all 5354
imp 5355 89
* 276 4032
s 5357
= 7 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 5
= 1124 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5371 440
imp 5372 89
imp 5373 89
imp 351 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5356 5382
all 5383
imp 5384 89
imp 5352 5385
imp 5386 89
imp 5387 89
imp 387 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
* 4492 477
s 5397
= 7 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 5
= 487 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5411 1012
imp 5412 89
imp 5413 89
imp 5396 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5336 5422
imp 893 5235
all 5424
imp 5425 89
imp 889 5426
imp 5427 89
imp 5428 89
imp 387 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
* 276 1124
s 5438
= 7 5439
imp 5440 89
all 5441
imp 5442 89
* 1 5439
+ 5444 5
= 4039 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5443 5450
imp 5451 89
imp 5452 440
imp 5453 89
imp 5454 89
imp 351 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 954 5463
all 5464
imp 5465 89
imp 950 5466
imp 5467 89
imp 5468 89
imp 387 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
* 253 487
s 5478
= 7 5479
imp 5480 89
all 5481
imp 5482 89
* 1 5479
+ 5484 5
= 961 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5483 5490
imp 5491 89
imp 5492 1012
imp 5493 89
imp 5494 89
imp 5477 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5437 5503
all 5504
= 1124 901
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 899 5510
imp 5511 89
imp 5512 440
imp 5513 89
imp 5514 89
imp 351 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 893 5523
all 5524
imp 5525 89
imp 889 5526
imp 5527 89
imp 5528 89
imp 387 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
= 4214 963
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 960 5542
imp 5543 89
imp 5544 440
imp 5545 89
imp 5546 89
imp 351 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 954 5555
all 5556
imp 5557 89
imp 950 5558
imp 5559 89
imp 5560 89
imp 387 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
= 497 1003
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 1001 5574
imp 5575 89
imp 5576 1012
imp 5577 89
imp 5578 89
imp 5569 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5537 5587
all 5588
all 5589
spec 1027 934 4453
spec 5590 255 5591
spec 5505 142 5592
spec 5423 127 5593
mp 4510 5594 4453
+ 255 1672
= 5596 4708
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
+ 934 1672
* 142 255
+ 5605 1674
= 5604 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
s 961
* 5614 5
s 5615
= 254 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 142
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
= 7 497
imp 5630 89
all 5631
imp 5632 89
* 253 4039
s 5634
= 7 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 5
= 4214 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
= 59 4336
imp 5649 89
all 5650
imp 5651 89
imp 5652 492
imp 5652 89
v n20
+ 5655 498
= 496 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 510
imp 5666 89
imp 5668 513
imp 5669 89
imp 5667 5670
imp 5671 89
imp 5654 5672
imp 5673 89
imp 5653 5674
imp 5675 89
imp 5676 89
imp 5648 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 440
imp 5683 89
imp 5684 89
imp 351 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5633 5693
all 5694
imp 5695 89
imp 5629 5696
imp 5697 89
imp 5698 89
imp 387 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
* 5337 961
s 5708
= 7 5709
imp 5710 89
all 5711
imp 5712 89
* 1 5709
+ 5714 5
= 497 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5713 5720
imp 5721 89
imp 5722 1146
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
= 934 59
imp 5728 89
imp 5727 5729
imp 5730 89
imp 5731 89
imp 5707 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
+ 3944 1
s 5190
* 5741 5
s 5742
= 5740 5743
imp 5744 89
all 5745
imp 5746 89
* 1 5743
+ 5748 405
= 17 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5747 5754
imp 5755 89
= 7 5337
imp 5757 89
all 5758
imp 5759 89
* 253 4032
s 5761
= 7 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 5
= 1124 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
imp 5775 4358
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 440
imp 5781 89
imp 5782 89
imp 351 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5760 5791
all 5792
imp 5793 89
imp 5756 5794
imp 5795 89
imp 5796 89
imp 387 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
s 5337
* 5806 5
s 5807
= 388 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 127
= 17 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
= 7 5614
imp 5822 89
all 5823
imp 5824 89
* 253 1124
s 5826
= 7 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 5
= 4039 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
= 59 4214
imp 5841 89
all 5842
imp 5843 89
imp 5844 492
imp 5844 89
v n19
+ 5847 498
= 496 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 510
imp 5858 89
imp 5860 513
imp 5861 89
imp 5859 5862
imp 5863 89
imp 5846 5864
imp 5865 89
imp 5845 5866
imp 5867 89
imp 5868 89
imp 5840 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 440
imp 5875 89
imp 5876 89
imp 351 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5825 5885
all 5886
imp 5887 89
imp 5821 5888
imp 5889 89
imp 5890 89
imp 387 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
s 497
* 5900 5
s 5901
= 254 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 142
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
= 7 1050
imp 5916 89
all 5917
imp 5918 89
* 253 4214
s 5920
= 7 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 5
= 4336 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
= 59 5847
imp 5935 89
all 5936
imp 5937 89
imp 5938 492
imp 5938 89
v n21
+ 5941 498
= 496 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 510
imp 5952 89
imp 5954 513
imp 5955 89
imp 5953 5956
imp 5957 89
imp 5940 5958
imp 5959 89
imp 5939 5960
imp 5961 89
imp 5962 89
imp 5934 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 440
imp 5969 89
imp 5970 89
imp 351 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5919 5979
all 5980
imp 5981 89
imp 5915 5982
imp 5983 89
imp 5984 89
imp 387 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
* 5614 497
s 5994
= 7 5995
imp 5996 89
all 5997
imp 5998 89
* 1 5995
+ 6000 5
= 1050 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 5999 6006
imp 6007 89
imp 6008 4061
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 1012
imp 6014 89
imp 6015 89
imp 5993 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 5899 6024
imp 893 5693
all 6026
imp 6027 89
imp 889 6028
imp 6029 89
imp 6030 89
imp 387 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
* 253 4336
s 6040
= 7 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 5
= 5847 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
= 59 5655
imp 6055 89
all 6056
imp 6057 89
imp 6058 492
imp 6058 89
v n22
+ 6061 498
= 496 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 510
imp 6072 89
imp 6074 513
imp 6075 89
imp 6073 6076
imp 6077 89
imp 6060 6078
imp 6079 89
imp 6059 6080
imp 6081 89
imp 6082 89
imp 6054 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 440
imp 6089 89
imp 6090 89
imp 351 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 954 6099
all 6100
imp 6101 89
imp 950 6102
imp 6103 89
imp 6104 89
imp 387 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
* 256 1050
s 6114
= 7 6115
imp 6116 89
all 6117
imp 6118 89
* 1 6115
+ 6120 5
= 4032 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6119 6126
imp 6127 89
imp 6128 4236
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 1012
imp 6134 89
imp 6135 89
imp 6113 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6039 6144
all 6145
= 4336 1036
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 1034 6151
imp 6152 89
imp 6153 5963
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 440
imp 6159 89
imp 6160 89
imp 351 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 893 6169
all 6170
imp 6171 89
imp 889 6172
imp 6173 89
imp 6174 89
imp 387 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
= 5655 1110
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 1108 6188
imp 6189 89
= 59 5941
imp 6191 89
all 6192
imp 6193 89
imp 6194 492
imp 6194 89
v n23
+ 6197 498
= 496 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 510
imp 6208 89
imp 6210 513
imp 6211 89
imp 6209 6212
imp 6213 89
imp 6196 6214
imp 6215 89
imp 6195 6216
imp 6217 89
imp 6218 89
imp 6190 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 440
imp 6225 89
imp 6226 89
imp 351 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 954 6235
all 6236
imp 6237 89
imp 950 6238
imp 6239 89
imp 6240 89
imp 387 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
= 1124 1184
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 1182 6254
imp 6255 89
imp 6256 4358
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 1012
imp 6262 89
imp 6263 89
imp 6249 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6183 6272
all 6273
all 6274
imp 1043 6083
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 440
imp 6281 89
imp 6282 89
imp 351 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 893 6291
all 6292
imp 6293 89
imp 889 6294
imp 6295 89
imp 6296 89
imp 387 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
= 59 6061
imp 6306 89
all 6307
imp 6308 89
imp 6309 492
imp 6309 89
v n24
+ 6312 498
= 496 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 510
imp 6323 89
imp 6325 513
imp 6326 89
imp 6324 6327
imp 6328 89
imp 6311 6329
imp 6330 89
imp 6310 6331
imp 6332 89
imp 6333 89
imp 1117 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 440
imp 6340 89
imp 6341 89
imp 351 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 954 6350
all 6351
imp 6352 89
imp 950 6353
imp 6354 89
imp 6355 89
imp 387 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 1191 5869
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 1012
imp 6370 89
imp 6371 89
imp 6364 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6305 6380
all 6381
all 6382
all 6383
spec 1240 477 4453
spec 6384 412 6385
spec 6275 405 6386
spec 6146 934 6387
spec 6025 142 6388
mp 5805 6389 4453
+ 405 1672
* 255 934
+ 6392 1674
= 6391 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
+ 412 1672
* 934 405
+ 6402 1674
= 6401 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
+ 477 1672
* 405 412
+ 6412 1674
= 6411 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
= 636 1050
imp 6421 89
all 6422
imp 6423 89
imp 6424 492
imp 6424 89
+ 1124 1399
= 1495 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 510
imp 6437 89
imp 6439 513
imp 6440 89
imp 6438 6441
imp 6442 89
imp 6426 6443
imp 6444 89
imp 6425 6445
imp 6446 89
* 1050 1
= 6448 2121
imp 6449 89
all 6450
imp 6451 89
= 934 0
imp 6452 6453
imp 6452 89
* 1124 5
+ 495 6456
* 1124 1
+ 3905 6458
= 6457 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
= 934 51
imp 6469 6470
imp 6469 89
imp 6472 3625
imp 6473 89
imp 6471 6474
imp 6475 89
imp 6455 6476
imp 6477 89
imp 6454 6478
imp 6479 89
= 764 1124
imp 6481 89
imp 762 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 758 6487
imp 6488 89
imp 754 6489
imp 6490 89
= 778 3905
imp 6492 89
imp 762 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 758 6498
imp 6499 89
imp 776 6500
imp 6501 89
= 405 51
imp 794 6503
= 405 371
imp 797 6505
imp 6506 89
imp 6504 6507
imp 6508 89
imp 6509 89
imp 6502 6510
imp 6511 89
imp 6512 89
imp 6491 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
* 4032 1
= 6522 934
imp 6523 89
all 6524
imp 6525 89
imp 6526 206
imp 6526 89
* 4039 5
+ 495 6529
* 4039 1
+ 412 6531
= 6530 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 466
imp 6542 89
imp 6544 650
imp 6545 89
imp 6543 6546
imp 6547 89
imp 6528 6548
imp 6549 89
imp 6527 6550
imp 6551 89
imp 6552 89
all 6553
= 6458 17
imp 6555 89
all 6556
imp 6557 89
imp 6558 206
imp 6558 89
* 4214 5
+ 495 6561
* 4214 1
+ 142 6563
= 6562 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 466
imp 6574 89
imp 6576 650
imp 6577 89
imp 6575 6578
imp 6579 89
imp 6560 6580
imp 6581 89
imp 6559 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
spec 1275 497 4453
spec 6587 142 6588
+ 487 1672
* 412 477
+ 6591 1674
= 6590 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
= 6458 934
imp 6600 89
all 6601
imp 6602 89
imp 6603 206
imp 6603 89
+ 412 6563
= 6562 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 466
imp 6616 89
imp 6618 650
imp 6619 89
imp 6617 6620
imp 6621 89
imp 6605 6622
imp 6623 89
imp 6604 6624
imp 6625 89
imp 6626 89
all 6627
= 6531 17
imp 6629 89
all 6630
imp 6631 89
imp 6632 206
imp 6632 89
* 4336 5
+ 495 6635
* 4336 1
+ 142 6637
= 6636 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 466
imp 6648 89
imp 6650 650
imp 6651 89
imp 6649 6652
imp 6653 89
imp 6634 6654
imp 6655 89
imp 6633 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
spec 1275 1050 4453
spec 6661 142 6662
+ 961 1672
* 477 487
+ 6665 1674
= 6664 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
= 764 4336
imp 6674 89
imp 762 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 758 6680
imp 6681 89
imp 754 6682
imp 6683 89
imp 6684 4915
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
= 764 5847
imp 6695 89
imp 762 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 758 6701
imp 6702 89
imp 754 6703
imp 6704 89
imp 6705 806
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
spec 1334 4032 4453
spec 6716 934 6717
+ 497 1672
* 487 961
+ 6720 1674
= 6719 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6705 4915
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
= 764 5655
imp 6739 89
imp 762 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 758 6745
imp 6746 89
imp 754 6747
imp 6748 89
imp 6749 806
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
spec 1334 1124 4453
spec 6760 934 6761
+ 1050 1672
* 961 497
+ 6764 1674
= 6763 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
* 707 2121
+ 6773 1672
= 6774 6765
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
+ 6773 1674
= 6763 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
+ 4032 1672
* 934 255
* 669 6791
+ 6792 1674
= 6790 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
+ 6792 1672
+ 17 1674
= 6801 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
= 6790 6802
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6809 6816
imp 6800 6817
+ 1124 1672
+ 127 1674
= 6819 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
+ 127 1672
= 6828 6802
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
= 6819 6802
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6835 6842
imp 6827 6843
all 6844
* 59 707
= 1673 6820
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
= 1673 6802
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6835 6860
imp 6853 6861
all 6862
all 6863
spec 1365 1671 4453
spec 6864 961 6865
spec 6845 6846 6866
spec 6818 6665 6867
* 5 127
* 1 17
* 6869 6870
* 1381 6869
= 6872 1
* 5 1383
* 1 6874
* 69 669
= 1 6876
= 6876 1
* 64 1383
* 5 17
* 6880 1
* 5 70
= 6881 6882
spec 86 1 4453
spec 85 5 6884
spec 6883 1383 6885
* 64 707
* 6880 669
= 6888 6881
* 1 142
= 636 6890
spec 66 127 4453
spec 6891 17 6892
refl 6887
law 6894
subst 6889 707 1383 6893 6895
* 1 669
= 6876 6897
= 70 6870
spec 66 5 4453
spec 6899 1 6900
refl 6846
law 6902
subst 6898 59 64 6901 6903
subst 6878 6887 6879 6896 6904
subst 6878 6879 6875 6886 6905
subst 6877 6846 6875 6906 6903
* 1 1383
* 5 6908
* 5 4707
* 17 6910
= 6911 1
* 59 1383
* 69 4707
* 1 4707
= 6914 6915
refl 6913
law 6917
subst 6916 59 64 6901 6918
= 1 6914
* 163 1
* 127 59
= 6921 6922
all 6923
spec 86 5 4453
spec 6924 1 6925
spec 84 1383 6926
subst 6920 6913 6909 6927 6918
subst 6912 6913 6879 6919 6928
subst 6912 6879 6875 6886 6929
* 127 6870
* 5 6931
* 142 6869
* 17 6933
= 6934 70
= 6933 1
* 1 707
* 5 669
= 6938 59
refl 6937
law 6940
subst 6939 707 1383 6893 6941
* 3368 17
* 5 142
* 6944 1
* 5 636
= 6945 6946
spec 85 127 6884
spec 6947 17 6948
* 498 17
* 634 127
= 6951 3368
spec 6891 1 6892
refl 6950
law 6954
subst 6952 498 3368 6953 6955
= 1 6951
* 634 1
* 142 59
= 6958 6959
* 1248 1
* 255 59
= 6961 6962
all 6963
spec 86 127 4453
spec 6964 1 6965
spec 6960 17 6966
subst 6957 6950 6931 6967 6955
subst 6936 6950 6943 6956 6968
subst 6936 6943 6937 6949 6969
subst 6936 6937 6908 6942 6970
refl 6932
law 6972
subst 6935 6931 6908 6971 6973
* 1381 1
* 17 636
= 6975 6976
spec 6924 127 6925
spec 6977 6870 6978
subst 6873 6932 6909 6974 6979
subst 6873 6909 6875 6930 6980
subst 6873 6875 6846 6907 6981
* 142 934
* 6983 3236
+ 6984 1674
= 2287 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
= 1 497
refl 961
law 6994
subst 6993 961 6791 4453 6995
+ 1381 1674
= 6391 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
+ 3236 1674
= 6401 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
+ 6983 1674
= 6411 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
= 6401 6802
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
+ 3423 1672
* 6983 17
+ 7029 1674
= 7028 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7027 7037
imp 7020 7038
* 255 405
+ 7040 1674
= 6590 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
* 487 127
+ 7049 1672
* 7040 17
+ 7051 1674
= 7050 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 6835 7059
imp 7048 7060
all 7061
+ 142 1674
= 6664 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
* 961 127
+ 7071 1672
+ 161 1674
= 7072 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 6835 7080
imp 7070 7081
all 7082
all 7083
= 5596 7063
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
+ 1417 1672
= 7092 7073
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 6835 7099
imp 7091 7100
all 7101
all 7102
all 7103
spec 1432 1671 4453
spec 7104 934 7105
spec 7084 6869 7106
spec 7062 255 7107
spec 7039 6870 7108
imp 4954 2255
imp 7110 89
imp 7111 89
imp 6705 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
= 6563 477
imp 7121 89
all 7122
imp 7123 89
imp 7124 2690
imp 7124 89
* 5847 5
+ 495 7127
* 5847 1
+ 961 7129
= 7128 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 2249
imp 7140 89
imp 7142 1579
imp 7143 89
imp 7141 7144
imp 7145 89
imp 7126 7146
imp 7147 89
imp 7125 7148
imp 7149 89
+ 5190 1
s 4039
* 7152 5
s 7153
= 7151 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 477
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
= 7 4214
imp 7168 89
all 7169
imp 7170 89
* 253 5941
s 7172
= 7 7173
imp 7174 89
all 7175
imp 7176 89
* 1 7173
+ 7178 5
= 6061 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7177 7184
imp 7185 89
= 59 6197
imp 7187 89
all 7188
imp 7189 89
imp 7190 492
imp 7190 89
v n25
+ 7193 498
= 496 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 510
imp 7204 89
imp 7206 513
imp 7207 89
imp 7205 7208
imp 7209 89
imp 7192 7210
imp 7211 89
imp 7191 7212
imp 7213 89
imp 7214 89
imp 7186 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 440
imp 7221 89
imp 7222 89
imp 351 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7171 7231
all 7232
imp 7233 89
imp 7167 7234
imp 7235 89
imp 7236 89
imp 387 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
+ 5614 1
= 7246 7154
imp 7247 89
all 7248
imp 7249 89
+ 7159 961
= 17 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
* 276 5655
s 7259
= 7 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 5
= 5941 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
imp 7273 440
imp 7274 89
imp 7275 89
imp 351 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7171 7284
all 7285
imp 7286 89
imp 7258 7287
imp 7288 89
imp 7289 89
imp 387 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
= 184 4039
imp 7299 89
all 7300
imp 7301 89
* 183 4214
s 7303
= 7 7304
imp 7305 89
all 7306
imp 7307 89
* 1 7304
+ 7309 5
= 4336 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
imp 7317 1452
imp 7302 7318
all 7319
all 7320
= 184 4214
imp 7322 89
all 7323
imp 7324 89
* 183 4336
s 7326
= 7 7327
imp 7328 89
all 7329
imp 7330 89
* 1 7327
+ 7332 5
= 5847 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7331 7338
imp 7339 89
imp 7340 1452
imp 7325 7341
all 7342
all 7343
+ 5900 1
s 4214
* 7346 5
s 7347
= 7345 7348
imp 7349 89
all 7350
imp 7351 89
* 1 7348
+ 7353 497
= 17 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7352 7359
imp 7360 89
= 7 4336
imp 7362 89
all 7363
imp 7364 89
* 276 5941
s 7366
= 7 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 5
= 6061 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
imp 7380 440
imp 7381 89
imp 7382 89
imp 351 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7365 7391
all 7392
imp 7393 89
imp 7361 7394
imp 7395 89
imp 7396 89
imp 387 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
+ 5337 1
= 7406 7348
imp 7407 89
all 7408
imp 7409 89
+ 7353 487
= 17 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7410 7416
imp 7417 89
* 253 6061
s 7419
= 7 7420
imp 7421 89
all 7422
imp 7423 89
* 1 7420
+ 7425 5
= 6197 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7424 7431
imp 7432 89
= 59 6312
imp 7434 89
all 7435
imp 7436 89
imp 7437 492
imp 7437 89
v n26
+ 7440 498
= 496 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 510
imp 7451 89
imp 7453 513
imp 7454 89
imp 7452 7455
imp 7456 89
imp 7439 7457
imp 7458 89
imp 7438 7459
imp 7460 89
imp 7461 89
imp 7433 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 440
imp 7468 89
imp 7469 89
imp 351 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7365 7478
all 7479
imp 7480 89
imp 7418 7481
imp 7482 89
imp 7483 89
imp 387 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
= 6637 487
imp 7493 89
all 7494
imp 7495 89
imp 7496 1944
imp 7496 89
* 5655 5
+ 495 7499
* 5655 1
+ 497 7501
= 7500 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 2231
imp 7512 89
imp 7514 1577
imp 7515 89
imp 7513 7516
imp 7517 89
imp 7498 7518
imp 7519 89
imp 7497 7520
imp 7521 89
= 778 497
imp 7523 89
imp 762 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 758 7529
imp 7530 89
imp 776 7531
imp 7532 89
imp 7533 803
imp 7534 89
imp 7535 89
imp 6749 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
* 17 934
+ 7545 1674
= 6411 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7544 7553
imp 7522 7554
imp 7492 7555
imp 7405 7556
imp 7344 7557
= 184 4336
imp 7559 89
all 7560
imp 7561 89
* 183 5847
s 7563
= 7 7564
imp 7565 89
all 7566
imp 7567 89
* 1 7564
+ 7569 5
= 5655 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7568 7575
imp 7576 89
imp 7577 1452
imp 7562 7578
all 7579
all 7580
s 1050
+ 7582 1
s 4336
* 7584 5
s 7585
= 7583 7586
imp 7587 89
all 7588
imp 7589 89
* 1 7586
+ 7591 1050
= 17 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7590 7597
imp 7598 89
= 7 5847
imp 7600 89
all 7601
imp 7602 89
* 276 6061
s 7604
= 7 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 5
= 6197 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
imp 7618 440
imp 7619 89
imp 7620 89
imp 351 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7603 7629
all 7630
imp 7631 89
imp 7599 7632
imp 7633 89
imp 7634 89
imp 387 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
= 7246 7586
imp 7644 89
all 7645
imp 7646 89
+ 7591 961
= 17 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
* 253 6197
s 7656
= 7 7657
imp 7658 89
all 7659
imp 7660 89
* 1 7657
+ 7662 5
= 6312 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7661 7668
imp 7669 89
= 59 7193
imp 7671 89
all 7672
imp 7673 89
imp 7674 492
imp 7674 89
v n27
+ 7677 498
= 496 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 510
imp 7688 89
imp 7690 513
imp 7691 89
imp 7689 7692
imp 7693 89
imp 7676 7694
imp 7695 89
imp 7675 7696
imp 7697 89
imp 7698 89
imp 7670 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 440
imp 7705 89
imp 7706 89
imp 351 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7603 7715
all 7716
imp 7717 89
imp 7655 7718
imp 7719 89
imp 7720 89
imp 387 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
= 7129 961
imp 7730 89
all 7731
imp 7732 89
imp 7733 492
imp 7733 89
* 5941 5
+ 495 7736
* 5941 1
+ 1050 7738
= 7737 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 510
imp 7749 89
imp 7751 513
imp 7752 89
imp 7750 7753
imp 7754 89
imp 7735 7755
imp 7756 89
imp 7734 7757
imp 7758 89
= 764 5941
imp 7760 89
imp 762 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 758 7766
imp 7767 89
imp 754 7768
imp 7769 89
= 778 1050
imp 7771 89
imp 762 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 758 7777
imp 7778 89
imp 776 7779
imp 7780 89
imp 7781 803
imp 7782 89
imp 7783 89
imp 7770 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
= 6590 1675
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7792 7799
imp 7759 7800
imp 7729 7801
imp 7643 7802
imp 7581 7803
all 7804
= 184 5847
imp 7806 89
all 7807
imp 7808 89
* 183 5655
s 7810
= 7 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 5
= 5941 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
imp 7824 1452
imp 7809 7825
all 7826
all 7827
s 4032
+ 7829 1
s 5847
* 7831 5
s 7832
= 7830 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 4032
= 17 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
= 7 5655
imp 7847 89
all 7848
imp 7849 89
* 276 6197
s 7851
= 7 7852
imp 7853 89
all 7854
imp 7855 89
* 1 7852
+ 7857 5
= 6312 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7856 7863
imp 7864 89
imp 7865 440
imp 7866 89
imp 7867 89
imp 351 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7850 7876
all 7877
imp 7878 89
imp 7846 7879
imp 7880 89
imp 7881 89
imp 387 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
= 4004 7833
imp 7891 89
all 7892
imp 7893 89
+ 7838 255
= 17 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
* 253 6312
s 7903
= 7 7904
imp 7905 89
all 7906
imp 7907 89
* 1 7904
+ 7909 5
= 7193 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7908 7915
imp 7916 89
= 59 7440
imp 7918 89
all 7919
imp 7920 89
imp 7921 492
imp 7921 89
v n28
+ 7924 498
= 496 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 510
imp 7935 89
imp 7937 513
imp 7938 89
imp 7936 7939
imp 7940 89
imp 7923 7941
imp 7942 89
imp 7922 7943
imp 7944 89
imp 7945 89
imp 7917 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 440
imp 7952 89
imp 7953 89
imp 351 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7850 7962
all 7963
imp 7964 89
imp 7902 7965
imp 7966 89
imp 7967 89
imp 387 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
= 7501 497
imp 7977 89
all 7978
imp 7979 89
imp 7980 492
imp 7980 89
* 6061 5
+ 495 7983
* 6061 1
+ 4032 7985
= 7984 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 510
imp 7996 89
imp 7998 513
imp 7999 89
imp 7997 8000
imp 8001 89
imp 7982 8002
imp 8003 89
imp 7981 8004
imp 8005 89
= 764 6061
imp 8007 89
imp 762 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 758 8013
imp 8014 89
imp 754 8015
imp 8016 89
= 778 4032
imp 8018 89
imp 762 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 758 8024
imp 8025 89
imp 776 8026
imp 8027 89
imp 8028 803
imp 8029 89
imp 8030 89
imp 8017 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 1682
imp 8006 8040
imp 7976 8041
imp 7890 8042
imp 7828 8043
all 8044
all 8045
= 184 5655
imp 8047 89
all 8048
imp 8049 89
* 183 5941
s 8051
= 7 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 5
= 6061 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
imp 8065 1452
imp 8050 8066
all 8067
all 8068
s 5655
* 8070 5
s 8071
= 3943 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 934
= 17 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
= 7 5941
imp 8086 89
all 8087
imp 8088 89
* 276 6312
s 8090
= 7 8091
imp 8092 89
all 8093
imp 8094 89
* 1 8091
+ 8096 5
= 7193 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8095 8102
imp 8103 89
imp 8104 440
imp 8105 89
imp 8106 89
imp 351 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8089 8115
all 8116
imp 8117 89
imp 8085 8118
imp 8119 89
imp 8120 89
imp 387 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
= 4004 8072
imp 8130 89
all 8131
imp 8132 89
+ 8077 255
= 17 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8133 8139
imp 8140 89
* 253 7193
s 8142
= 7 8143
imp 8144 89
all 8145
imp 8146 89
* 1 8143
+ 8148 5
= 7440 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8147 8154
imp 8155 89
= 59 7677
imp 8157 89
all 8158
imp 8159 89
imp 8160 492
imp 8160 89
v n29
+ 8163 498
= 496 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 510
imp 8174 89
imp 8176 513
imp 8177 89
imp 8175 8178
imp 8179 89
imp 8162 8180
imp 8181 89
imp 8161 8182
imp 8183 89
imp 8184 89
imp 8156 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 440
imp 8191 89
imp 8192 89
imp 351 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8089 8201
all 8202
imp 8203 89
imp 8141 8204
imp 8205 89
imp 8206 89
imp 387 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
= 7738 142
imp 8216 89
all 8217
imp 8218 89
imp 8219 492
imp 8219 89
* 6197 5
+ 495 8222
* 6197 1
+ 934 8224
= 8223 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 510
imp 8235 89
imp 8237 513
imp 8238 89
imp 8236 8239
imp 8240 89
imp 8221 8241
imp 8242 89
imp 8220 8243
imp 8244 89
= 764 6197
imp 8246 89
imp 762 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 758 8252
imp 8253 89
imp 754 8254
imp 8255 89
imp 8256 1662
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 1682
imp 8245 8265
imp 8215 8266
imp 8129 8267
imp 8069 8268
all 8269
all 8270
all 8271
spec 8272 412 4453
spec 8046 934 8273
spec 7805 127 8274
spec 7558 5 8275
= 184 7152
imp 8277 89
all 8278
imp 8279 89
imp 8280 7318
all 8281
all 8282
imp 280 7341
all 8284
all 8285
imp 1460 7341
all 8287
all 8288
imp 8286 8289
= 5655 1441
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 1439 8295
imp 8296 89
imp 8297 1452
imp 280 8298
all 8299
all 8300
imp 1460 8298
all 8302
all 8303
imp 8301 8304
all 8305
spec 1466 1124 4453
spec 8306 4032 8307
spec 8290 1050 8308
mp 8283 8309 4453
mp 7321 8276 8310
mp 7298 8311 4453
mp 7245 8312 4453
mp 7150 8313 4453
mp 7120 8314 4453
mp 7012 7109 8315
= 6563 412
imp 8317 89
all 8318
imp 8319 89
imp 8320 697
imp 8320 89
+ 487 7129
= 7128 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 795
imp 8333 89
imp 8335 798
imp 8336 89
imp 8334 8337
imp 8338 89
imp 8322 8339
imp 8340 89
imp 8321 8341
imp 8342 89
= 3850 4214
imp 8344 89
all 8345
imp 8346 89
= 255 0
imp 8347 8348
imp 8347 89
+ 5847 4100
= 4099 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
= 255 51
imp 8361 8362
imp 8361 89
imp 8364 3840
imp 8365 89
imp 8363 8366
imp 8367 89
imp 8350 8368
imp 8369 89
imp 8349 8370
imp 8371 89
imp 6505 89
= 4039 371
imp 8374 89
= 372 4214
imp 8376 89
all 8377
imp 8378 89
= 1 4214
imp 602 8380
imp 5652 8381
all 8382
imp 8383 89
imp 8379 8384
imp 8385 89
= 372 4336
imp 8387 89
all 8388
imp 8389 89
= 1 4336
imp 602 8391
imp 5938 8392
all 8393
imp 8394 89
imp 8390 8395
imp 8396 89
= 372 477
imp 8398 89
all 8399
imp 8400 89
= 1 477
imp 602 8402
imp 491 8403
all 8404
imp 8405 89
imp 8401 8406
imp 8407 89
= 4214 371
imp 8409 89
= 412 371
imp 8411 89
= 3716 4336
imp 8413 89
all 8414
imp 8415 89
imp 8416 6453
imp 8416 89
+ 5655 4275
= 4274 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 6470
imp 8429 89
imp 8431 3625
imp 8432 89
imp 8430 8433
imp 8434 89
imp 8418 8435
imp 8436 89
imp 8417 8437
imp 8438 89
= 6637 477
imp 8440 89
all 8441
imp 8442 89
imp 8443 2690
imp 8443 89
+ 961 7501
= 7500 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 2249
imp 8456 89
imp 8458 1579
imp 8459 89
imp 8457 8460
imp 8461 89
imp 8445 8462
imp 8463 89
imp 8444 8464
imp 8465 89
imp 6749 4957
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
+ 2773 1674
= 6401 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8474 8482
imp 8466 8483
imp 8439 8484
imp 8412 8485
imp 8410 8486
imp 8408 8487
imp 8397 8488
imp 1546 8489
= 372 5847
imp 8491 89
all 8492
imp 8493 89
= 1 5847
imp 602 8495
imp 6058 8496
all 8497
imp 8498 89
imp 8494 8499
imp 8500 89
= 372 487
imp 8502 89
all 8503
imp 8504 89
= 1 487
imp 602 8506
imp 1047 8507
all 8508
imp 8509 89
imp 8505 8510
imp 8511 89
= 4336 371
imp 8513 89
= 477 371
imp 8515 89
= 4100 5847
imp 8517 89
all 8518
imp 8519 89
= 405 0
imp 8520 8521
imp 8520 89
+ 5941 4397
= 4396 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 6503
imp 8534 89
imp 8536 6505
imp 8537 89
imp 8535 8538
imp 8539 89
imp 8523 8540
imp 8541 89
imp 8522 8542
imp 8543 89
= 7129 487
imp 8545 89
all 8546
imp 8547 89
imp 8548 492
imp 8548 89
+ 497 7738
= 7737 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 510
imp 8561 89
imp 8563 513
imp 8564 89
imp 8562 8565
imp 8566 89
imp 8550 8567
imp 8568 89
imp 8549 8569
imp 8570 89
imp 7770 7536
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
= 6411 1675
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8579 8586
imp 8571 8587
imp 8544 8588
imp 8516 8589
imp 8514 8590
imp 8512 8591
imp 8501 8592
imp 1546 8593
all 8594
= 372 5655
imp 8596 89
all 8597
imp 8598 89
= 1 5655
imp 602 8600
imp 6194 8601
all 8602
imp 8603 89
imp 8599 8604
imp 8605 89
= 372 961
imp 8607 89
all 8608
imp 8609 89
= 59 497
imp 8611 89
all 8612
imp 8613 89
= 1 961
imp 602 8615
imp 8614 8616
all 8617
imp 8618 89
imp 8610 8619
imp 8620 89
= 5847 371
imp 8622 89
= 487 371
imp 8624 89
= 4275 5655
imp 8626 89
all 8627
imp 8628 89
imp 8629 697
imp 8629 89
* 1050 5
+ 495 8632
+ 6061 6448
= 8633 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 795
imp 8644 89
imp 8646 798
imp 8647 89
imp 8645 8648
imp 8649 89
imp 8631 8650
imp 8651 89
imp 8630 8652
imp 8653 89
= 7501 961
imp 8655 89
all 8656
imp 8657 89
imp 8658 492
imp 8658 89
+ 1050 7985
= 7984 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 510
imp 8671 89
imp 8673 513
imp 8674 89
imp 8672 8675
imp 8676 89
imp 8660 8677
imp 8678 89
imp 8659 8679
imp 8680 89
imp 8017 7784
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 1682
imp 8681 8690
imp 8654 8691
imp 8625 8692
imp 8623 8693
imp 8621 8694
imp 8606 8695
imp 1546 8696
all 8697
all 8698
= 372 5941
imp 8700 89
all 8701
imp 8702 89
= 1 5941
imp 602 8704
imp 6309 8705
all 8706
imp 8707 89
imp 8703 8708
imp 8709 89
= 5655 371
imp 8711 89
= 636 5941
imp 8713 89
all 8714
imp 8715 89
imp 8716 697
imp 8716 89
+ 6197 1399
= 1495 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 795
imp 8729 89
imp 8731 798
imp 8732 89
imp 8730 8733
imp 8734 89
imp 8718 8735
imp 8736 89
imp 8717 8737
imp 8738 89
imp 8739 8266
imp 1580 8740
imp 8712 8741
imp 1576 8742
imp 8710 8743
imp 1546 8744
all 8745
all 8746
all 8747
spec 1694 4039 4453
spec 8748 405 8749
spec 8699 255 8750
spec 8595 17 8751
spec 8490 1 8752
mp 1546 8753 4453
mp 8386 8754 4453
mp 4834 8755 4453
mp 8375 8756 4453
mp 8373 8757 4453
mp 8372 8758 4453
mp 8343 8759 4453
mp 6736 8760 4453
mp 7004 8316 8761
subst 6992 6791 961 6996 8762
subst 6816 6871 6846 6982 8763
mp 6789 6868 8764
+ 6764 1672
= 8766 6782
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
* 497 1050
+ 8774 1672
= 8775 6802
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
+ 8774 1674
= 2287 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8782 8790
= 2287 6820
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 6835 8798
all 8799
spec 1716 1671 4453
spec 8800 6665 8801
spec 8791 6846 8802
+ 2121 1674
= 6719 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
= 6664 4812
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
= 6719 2288
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
= 6763 6802
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
* 669 17
+ 8833 1674
= 8775 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8832 8841
imp 8825 8842
= 6763 8804
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
* 1050 127
+ 8851 1672
* 2121 17
+ 8853 1674
= 8852 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 6835 8861
imp 8850 8862
all 8863
= 6790 7063
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
* 4032 127
+ 8872 1672
= 8873 7073
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 6835 8880
imp 8871 8881
all 8882
all 8883
spec 7104 477 7105
spec 8884 59 8885
spec 8864 487 8886
spec 8843 707 8887
* 961 487
= 764 8889
imp 8890 89
imp 762 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 758 8896
imp 8897 89
imp 754 8898
imp 8899 89
= 778 5847
imp 8901 89
imp 762 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 758 8907
imp 8908 89
imp 776 8909
imp 8910 89
= 961 51
imp 794 8912
= 961 371
imp 797 8914
imp 8915 89
imp 8913 8916
imp 8917 89
imp 8918 89
imp 8911 8919
imp 8920 89
imp 8921 89
imp 8900 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8911 803
imp 8931 89
imp 8932 89
imp 4132 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8911 2255
imp 8942 89
imp 8943 89
imp 4307 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 753 4828
= 1812 477
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
imp 762 8958
imp 8959 89
imp 758 8960
imp 8961 89
imp 8953 8962
imp 8963 89
imp 8964 466
all 8965
imp 753 8402
= 1812 487
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 762 8972
imp 8973 89
imp 758 8974
imp 8975 89
imp 8967 8976
imp 8977 89
imp 8978 466
all 8979
imp 753 8506
= 1812 961
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 762 8986
imp 8987 89
imp 758 8988
imp 8989 89
imp 8981 8990
imp 8991 89
imp 8992 466
all 8993
= 778 5655
imp 8995 89
imp 762 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 758 9001
imp 9002 89
imp 776 9003
imp 9004 89
imp 9005 2237
imp 9006 89
imp 9007 89
imp 4429 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9005 2255
imp 9017 89
imp 9018 89
imp 4307 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
* 497 961
= 764 9028
imp 9029 89
imp 762 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 758 9035
imp 9036 89
imp 754 9037
imp 9038 89
imp 9005 803
imp 9040 89
imp 9041 89
imp 9039 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 2295
imp 9027 9051
imp 9016 9052
imp 8980 9053
imp 8994 9054
imp 753 8615
= 1812 497
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 762 9061
imp 9062 89
imp 758 9063
imp 9064 89
imp 9056 9065
imp 9066 89
imp 9067 466
all 9068
= 764 1050
imp 9070 89
imp 762 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 758 9076
imp 9077 89
imp 754 9078
imp 9079 89
= 778 5941
imp 9081 89
imp 762 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 758 9087
imp 9088 89
imp 776 9089
imp 9090 89
imp 794 8362
imp 797 3840
imp 9093 89
imp 9092 9094
imp 9095 89
imp 9096 89
imp 9091 9097
imp 9098 89
imp 9099 89
imp 9080 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9091 2255
imp 9109 89
imp 9110 89
imp 4429 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
* 1050 497
= 764 9120
imp 9121 89
imp 762 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 758 9127
imp 9128 89
imp 754 9129
imp 9130 89
imp 9091 803
imp 9132 89
imp 9133 89
imp 9131 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
+ 1417 1674
= 2287 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9142 9150
imp 9119 9151
imp 9108 9152
imp 8994 9153
imp 9069 9154
all 9155
imp 753 6993
= 1812 1050
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 762 9162
imp 9163 89
imp 758 9164
imp 9165 89
imp 9157 9166
imp 9167 89
imp 9168 466
all 9169
= 764 4032
imp 9171 89
imp 762 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 758 9177
imp 9178 89
imp 754 9179
imp 9180 89
= 778 6061
imp 9182 89
imp 762 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 758 9188
imp 9189 89
imp 776 9190
imp 9191 89
imp 9192 2237
imp 9193 89
imp 9194 89
imp 9181 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9192 2255
imp 9204 89
imp 9205 89
imp 9080 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
* 4032 1050
= 764 9215
imp 9216 89
imp 762 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 758 9222
imp 9223 89
imp 754 9224
imp 9225 89
imp 9192 803
imp 9227 89
imp 9228 89
imp 9226 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 2295
imp 9214 9238
imp 9203 9239
imp 9069 9240
imp 9170 9241
all 9242
all 9243
= 1 1050
imp 753 9245
= 1812 4032
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 762 9251
imp 9252 89
imp 758 9253
imp 9254 89
imp 9246 9255
imp 9256 89
imp 9257 466
all 9258
imp 6491 2240
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9181 2258
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
* 1124 4032
= 764 9276
imp 9277 89
imp 762 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 758 9283
imp 9284 89
imp 754 9285
imp 9286 89
imp 9287 1662
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 2295
imp 9275 9296
imp 9267 9297
imp 9170 9298
imp 9259 9299
all 9300
all 9301
all 9302
= 1 4032
imp 753 9304
= 1812 1124
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 762 9310
imp 9311 89
imp 758 9312
imp 9313 89
imp 9305 9314
imp 9315 89
imp 9316 466
all 9317
= 764 4039
imp 9319 89
imp 762 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 758 9325
imp 9326 89
imp 754 9327
imp 9328 89
imp 9329 2240
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
* 4039 405
= 764 9338
imp 9339 89
imp 762 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 758 9345
imp 9346 89
imp 754 9347
imp 9348 89
imp 9349 1662
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 2295
imp 2266 9358
imp 9337 9359
imp 2219 9360
imp 9318 9361
all 9362
all 9363
all 9364
all 9365
spec 2305 412 4453
spec 9366 405 9367
spec 9303 4039 9368
spec 9244 5 9369
spec 9156 1 9370
spec 9055 477 9371
= 388 7348
imp 9373 89
all 9374
imp 9375 89
+ 7353 127
= 17 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9376 9382
imp 9383 89
imp 9384 7394
imp 9385 89
imp 9386 89
imp 387 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 2076
imp 7344 9396
imp 2567 7578
all 9398
all 9399
imp 678 7629
all 9401
imp 9402 89
imp 2600 9403
imp 9404 89
imp 9405 89
imp 387 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 2076
imp 9400 9415
all 9416
= 5941 2575
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 2573 9422
imp 9423 89
imp 9424 1452
imp 2567 9425
all 9426
all 9427
= 6312 901
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 899 9433
imp 9434 89
imp 9435 440
imp 9436 89
imp 9437 89
imp 351 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 678 9446
all 9447
imp 9448 89
imp 2600 9449
imp 9450 89
imp 9451 89
imp 387 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 2076
imp 9428 9461
all 9462
all 9463
spec 2619 1124 4453
spec 9464 4032 9465
spec 9417 1050 9466
spec 9397 412 9467
mp 7321 9468 8310
mp 7298 9469 4453
mp 8980 9372 9470
imp 8966 8373
imp 8373 8966
imp 9473 89
imp 9472 9474
spec 2562 405 4453
mp 4834 9476 4453
mp 9473 4453 4453
intro 9478
intro 9479
mp 9475 9477 9480
intro 9481
dne 9482
mp 8373 9483 4453
mp 8966 9471 9484
imp 4429 9042
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 7544 9493
imp 7770 806
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 847 9134
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9502 9510
all 9511
spec 872 4039 4453
spec 9512 412 9513
spec 9494 5 9514
mp 7120 9515 4453
mp 8952 9485 9516
imp 4307 9042
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 8474 9525
spec 9512 405 9513
spec 9526 1 9527
mp 6736 9528 4453
mp 8941 9517 9529
= 778 8889
imp 9531 89
imp 762 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 758 9537
imp 9538 89
imp 776 9539
imp 9540 89
imp 9541 8919
imp 9542 89
imp 9543 89
imp 6705 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
= 778 9028
imp 9553 89
imp 762 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 758 9559
imp 9560 89
imp 776 9561
imp 9562 89
imp 9563 803
imp 9564 89
imp 9565 89
imp 6749 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 9050
spec 9512 2267 9513
spec 9575 477 9576
mp 9552 9577 4453
mp 8930 9530 9578
mp 8818 8888 9579
= 6563 3423
imp 9581 89
all 9582
imp 9583 89
= 487 0
imp 9584 9585
imp 9584 89
+ 8889 7129
= 7128 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
= 487 51
imp 9598 9599
imp 9598 89
imp 9601 8624
imp 9602 89
imp 9600 9603
imp 9604 89
imp 9587 9605
imp 9606 89
imp 9586 9607
imp 9608 89
* 487 477
= 6637 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 206
imp 9614 89
+ 9028 7501
= 7500 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 466
imp 9627 89
imp 9629 650
imp 9630 89
imp 9628 9631
imp 9632 89
imp 9616 9633
imp 9634 89
imp 9615 9635
imp 9636 89
+ 6791 1674
= 2287 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9637 9645
imp 8466 9646
imp 7522 9647
imp 8410 9648
imp 8397 9649
imp 3613 9650
imp 7733 8348
imp 7749 8362
imp 7751 3840
imp 9654 89
imp 9653 9655
imp 9656 89
imp 7735 9657
imp 9658 89
imp 9652 9659
imp 9660 89
= 7129 8889
imp 9662 89
all 9663
imp 9664 89
imp 9665 206
imp 9665 89
+ 9120 7738
= 7737 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 466
imp 9678 89
imp 9680 650
imp 9681 89
imp 9679 9682
imp 9683 89
imp 9667 9684
imp 9685 89
imp 9666 9686
imp 9687 89
* 405 127
+ 9689 1674
= 2287 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9688 9697
imp 8571 9698
imp 9661 9699
imp 8514 9700
imp 8501 9701
imp 3613 9702
all 9703
imp 7980 697
imp 7996 795
imp 7998 798
imp 9707 89
imp 9706 9708
imp 9709 89
imp 7982 9710
imp 9711 89
imp 9705 9712
imp 9713 89
= 7501 9028
imp 9715 89
all 9716
imp 9717 89
imp 9718 206
imp 9718 89
+ 9215 7985
= 7984 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 466
imp 9731 89
imp 9733 650
imp 9734 89
imp 9732 9735
imp 9736 89
imp 9720 9737
imp 9738 89
imp 9719 9739
imp 9740 89
imp 9741 2295
imp 8681 9742
imp 9714 9743
imp 8623 9744
imp 8606 9745
imp 3613 9746
all 9747
all 9748
= 7738 1050
imp 9750 89
all 9751
imp 9752 89
imp 9753 697
imp 9753 89
+ 1124 8224
= 8223 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 795
imp 9766 89
imp 9768 798
imp 9769 89
imp 9767 9770
imp 9771 89
imp 9755 9772
imp 9773 89
imp 9754 9774
imp 9775 89
* 1050 142
= 7738 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 206
imp 9781 89
* 1124 934
+ 9784 8224
= 8223 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 466
imp 9795 89
imp 9797 650
imp 9798 89
imp 9796 9799
imp 9800 89
imp 9783 9801
imp 9802 89
imp 9782 9803
imp 9804 89
imp 9805 2295
imp 8245 9806
imp 9776 9807
imp 8712 9808
imp 8710 9809
imp 3613 9810
all 9811
all 9812
all 9813
= 372 6061
imp 9815 89
all 9816
imp 9817 89
= 1 6061
imp 602 9819
imp 7190 9820
all 9821
imp 9822 89
imp 9818 9823
imp 9824 89
= 5941 371
imp 9826 89
= 7985 255
imp 9828 89
all 9829
imp 9830 89
imp 9831 697
imp 9831 89
* 6312 5
+ 495 9834
* 6312 1
+ 405 9836
= 9835 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 795
imp 9847 89
imp 9849 798
imp 9850 89
imp 9848 9851
imp 9852 89
imp 9833 9853
imp 9854 89
imp 9832 9855
imp 9856 89
= 7985 142
imp 9858 89
all 9859
imp 9860 89
imp 9861 492
imp 9861 89
+ 934 9836
= 9835 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 510
imp 9874 89
imp 9876 513
imp 9877 89
imp 9875 9878
imp 9879 89
imp 9863 9880
imp 9881 89
imp 9862 9882
imp 9883 89
= 7985 2121
imp 9885 89
all 9886
imp 9887 89
imp 9888 206
imp 9888 89
+ 3905 9836
= 9835 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 466
imp 9901 89
imp 9903 650
imp 9904 89
imp 9902 9905
imp 9906 89
imp 9890 9907
imp 9908 89
imp 9889 9909
imp 9910 89
imp 9911 2295
imp 9884 9912
imp 9857 9913
imp 9827 9914
imp 9825 9915
imp 3613 9916
all 9917
all 9918
all 9919
all 9920
spec 3937 4039 4453
spec 9921 412 9922
spec 9814 405 9923
spec 9749 127 9924
spec 9704 17 9925
spec 9651 487 9926
mp 3613 9927 4453
mp 8386 9928 4453
mp 8375 9929 4453
mp 7150 9930 4453
mp 8343 9931 4453
mp 9609 9932 4453
mp 8811 9580 9933
mp 8773 8803 9934
mp 6781 8765 9935
mp 6772 4453 9936
intro 9937
gen 9938
mp 6738 6762 9939
intro 9940
dne 9941
mp 6728 4453 9942
intro 9943
gen 9944
mp 6694 6718 9945
intro 9946
dne 9947
mp 6673 4453 9948
intro 9949
gen 9950
mp 6628 6663 9951
intro 9952
dne 9953
mp 6599 4453 9954
intro 9955
gen 9956
mp 6554 6589 9957
intro 9958
dne 9959
intro 9960
= 412 51
imp 794 9962
imp 797 8411
imp 9964 89
imp 9963 9965
imp 9966 89
imp 9967 89
imp 1494 9968
imp 9969 89
imp 9970 89
imp 9329 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
subst 9979 412 669 4453 4453
mp 6521 9961 9980
intro 9981
= 6522 5
imp 9983 89
all 9984
imp 9985 89
imp 9986 8521
imp 9986 89
+ 127 6531
= 6530 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 6503
imp 9999 89
imp 10001 6505
imp 10002 89
imp 10000 10003
imp 10004 89
imp 9988 10005
imp 10006 89
imp 9987 10007
imp 10008 89
subst 10009 412 669 4453 4453
mp 6480 9982 10010
intro 10011
imp 4036 697
imp 4050 795
imp 4052 798
imp 10015 89
imp 10014 10016
imp 10017 89
imp 4038 10018
imp 10019 89
imp 10013 10020
imp 10021 89
= 254 5709
imp 10023 89
all 10024
imp 10025 89
+ 5714 142
= 497 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10026 10032
imp 10033 89
= 184 5995
imp 10035 89
all 10036
imp 10037 89
+ 6000 17
= 1050 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10038 10044
imp 10045 89
imp 6008 119
imp 10046 10047
* 5900 1050
s 10049
= 184 10050
imp 10051 89
all 10052
imp 10053 89
* 1 10050
+ 10055 17
= 4032 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
= 7 10050
imp 10064 89
all 10065
imp 10066 89
+ 10055 5
= 4032 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10067 10073
imp 10074 89
imp 10075 119
imp 10063 10076
all 10077
= 184 5358
imp 10079 89
all 10080
imp 10081 89
+ 5363 17
= 1124 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10082 10088
imp 10089 89
imp 5371 119
imp 10090 10091
all 10092
all 10093
= 4039 344
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 342 10099
imp 10100 89
= 4039 356
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 355 10106
imp 10107 89
imp 10108 119
imp 10101 10109
all 10110
all 10111
all 10112
spec 369 961 4453
spec 10113 487 10114
spec 10094 477 10115
spec 10078 1 10116
spec 10048 127 10117
mp 5722 10118 4453
mp 10034 10119 4453
subst 10022 1 127 10120 4453
mp 6447 10012 10121
intro 10122
mp 1145 4453 4453
intro 10124
intro 10125
mp 5723 4453 10126
intro 10127
dne 10128
mp 1145 10123 10129
intro 10130
mp 5722 4453 4453
intro 10132
intro 10133
mp 5723 4453 10134
intro 10135
dne 10136
mp 5722 10131 10137
intro 10138
mp 5724 10139 4453
mp 6420 4453 10140
intro 10141
gen 10142
mp 5726 4453 10143
intro 10144
dne 10145
intro 10146
mp 5728 4453 4453
intro 10148
intro 10149
mp 5730 4453 10150
intro 10151
dne 10152
mp 5728 10147 10153
intro 10154
mp 5727 4453 4453
intro 10156
intro 10157
mp 5730 4453 10158
intro 10159
dne 10160
mp 5727 10155 10161
intro 10162
mp 5731 4453 4453
intro 10164
intro 10165
mp 5733 4453 10166
intro 10167
dne 10168
mp 5731 10163 10169
intro 10170
mp 5707 4453 4453
intro 10172
intro 10173
mp 5733 4453 10174
intro 10175
dne 10176
mp 5707 10171 10177
intro 10178
mp 5734 10179 4453
mp 6410 4453 10180
intro 10181
gen 10182
mp 5736 4453 10183
intro 10184
dne 10185
mp 6400 4453 10186
intro 10187
gen 10188
mp 5739 6390 10189
intro 10190
dne 10191
intro 10192
mp 1449 4453 4453
intro 10194
intro 10195
mp 1451 4453 10196
intro 10197
dne 10198
mp 1449 10193 10199
intro 10200
mp 609 4453 4453
intro 10202
intro 10203
mp 1451 4453 10204
intro 10205
dne 10206
mp 609 10201 10207
intro 10208
= 5740 3944
imp 10210 89
all 10211
imp 10212 89
+ 4492 1
= 10214 4492
imp 10215 89
all 10216
imp 10217 89
imp 5411 1452
imp 10218 10219
= 184 5190
imp 10221 89
all 10222
imp 10223 89
* 183 487
s 10225
= 7 10226
imp 10227 89
all 10228
imp 10229 89
* 1 10226
+ 10231 5
= 961 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10230 10237
imp 10238 89
imp 10239 1452
imp 10224 10240
all 10241
spec 10242 934 4453
spec 10220 1 10243
spec 107 935 4453
mp 10213 10244 10245
mp 5264 10246 4453
mp 1452 10209 10247
intro 10248
mp 5265 4453 4453
intro 10250
intro 10251
mp 5267 4453 10252
intro 10253
dne 10254
mp 5265 10249 10255
intro 10256
mp 5264 4453 4453
intro 10258
intro 10259
mp 5267 4453 10260
intro 10261
dne 10262
mp 5264 10257 10263
intro 10264
mp 5268 4453 4453
intro 10266
intro 10267
mp 5270 4453 10268
intro 10269
dne 10270
mp 5268 10265 10271
intro 10272
mp 5249 4453 4453
intro 10274
intro 10275
mp 5270 4453 10276
intro 10277
dne 10278
mp 5249 10273 10279
intro 10280
mp 5271 10281 4453
mp 5613 4453 10282
intro 10283
gen 10284
mp 5273 4453 10285
intro 10286
dne 10287
mp 5603 4453 10288
intro 10289
gen 10290
mp 5276 5595 10291
intro 10292
dne 10293
intro 10294
intro 10295
intro 10296
intro 10297
intro 10298
gen 10299
gen 10300
gen 10301
gen 10302
intro 10303
gen 10304
mp 4545 5189 10305
intro 10306
intro 10307
intro 10308
intro 10309
gen 10310
gen 10311
gen 10312
mp 4157 4468 10313
intro 10314
= 2287 8804
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
mp 3923 4453 4453
intro 10323
intro 10324
mp 3925 4453 10325
intro 10326
dne 10327
mp 3904 10328 4453
mp 3917 4453 4453
intro 10330
intro 10331
mp 3921 10329 10332
intro 10333
dne 10334
mp 3916 10335 4453
subst 603 1 51 10336 4974
= 4811 6997
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
mp 3868 4453 4453
intro 10345
intro 10346
mp 3870 4453 10347
intro 10348
dne 10349
mp 3847 10350 4453
mp 3864 4453 4453
intro 10352
intro 10353
mp 3866 10351 10354
intro 10355
dne 10356
mp 3863 10357 4453
subst 1771 17 371 10358 4809
+ 763 1674
= 4811 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
mp 3895 4453 4453
intro 10368
intro 10369
mp 3897 4453 10370
intro 10371
dne 10372
mp 3877 10373 4453
mp 3891 4453 4453
intro 10375
intro 10376
mp 3893 10374 10377
intro 10378
dne 10379
mp 3890 10380 4453
subst 621 5 371 10381 4869
* 1671 51
+ 51 10383
* 371 371
+ 10385 1674
= 10384 10386
imp 10387 89
all 10388
imp 10389 89
= 4811 10386
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
spec 10395 51 4453
+ 10385 4976
= 10384 10397
spec 10388 0 4453
= 10384 1
+ 51 5001
= 1 10397
= 10397 1
+ 10401 0
add0 10401
law 10405
+ 10401 4976
+ 10401 1
= 10407 10408
refl 10407
law 10410
subst 10409 4976 0 5059 10411
= 10397 5063
= 10385 1
* 5000 5000
= 10415 1
+ 5000 5000
spec 5011 5000 5018
* 51 5000
+ 10419 10419
= 10420 1
+ 5000 10419
= 10422 5009
= 10419 1
+ 2364 2364
= 10425 1
+ 51 2364
= 10427 558
refl 10427
law 10429
subst 10428 2364 51 5065 10430
+ 1 2364
= 10425 10432
refl 10425
law 10434
subst 10433 2364 51 5065 10435
subst 10426 10427 5000 10431 10436
* 51 558
+ 2364 55
= 10438 10439
* 51 8
+ 373 55
= 10441 10442
all 10443
spec 74 51 4453
spec 10444 51 10445
spec 10440 51 10446
subst 10424 10425 5000 10437 10447
refl 10422
law 10449
subst 10423 10419 5000 10448 10450
+ 1 10419
= 10420 10452
refl 10420
law 10454
subst 10453 10419 5000 10448 10455
subst 10421 10422 10417 10451 10456
* 5000 1
+ 55 55
= 10458 10459
* 5012 1
+ 55 59
= 10461 10462
all 10463
spec 80 51 4453
spec 10464 51 10465
spec 10460 5000 10466
subst 10416 10420 10417 10457 10467
subst 10416 10417 10401 10418 10468
* 5000 371
= 10470 10458
refl 10470
law 10472
subst 10471 371 5000 5050 10473
* 1 371
= 10385 10475
refl 10385
law 10477
subst 10476 371 5000 5050 10478
subst 10414 10470 10415 10474 10479
subst 10414 10415 10401 10469 10480
refl 10397
law 10482
subst 10413 10385 10401 10481 10483
subst 10403 10407 10404 10412 10484
subst 10403 10404 10401 10406 10485
subst 10402 10397 10401 10486 10483
= 10384 558
= 10383 1
* 5001 51
= 10490 1
* 5000 51
+ 2364 10492
= 10493 1
+ 51 10492
= 10495 558
= 10492 1
spec 10460 51 10466
subst 10497 10425 5000 10437 10498
refl 10495
law 10500
subst 10496 10492 5000 10499 10501
+ 1 10492
= 10493 10503
refl 10493
law 10505
subst 10504 2364 51 5065 10506
subst 10494 10495 5001 10502 10507
* 5001 1
+ 55 10458
= 10509 10510
spec 10464 5000 10465
spec 10511 51 10512
subst 10491 10493 5001 10508 10513
= 10383 52
refl 10383
law 10516
subst 10515 1671 5001 5055 10517
subst 10489 10490 5001 10514 10518
refl 10384
law 10520
subst 10488 10383 5001 10519 10521
subst 10400 10401 10397 10487 10522
mp 10398 10399 10523
intro 10524
mp 10390 10396 10525
intro 10526
subst 10367 371 5 10382 10527
subst 10344 371 17 10359 10528
subst 10322 51 1 10337 10529
intro 10530
imp 3861 3888
imp 3888 3861
imp 10533 89
imp 10532 10534
imp 10535 89
imp 3916 10536
imp 10536 3916
imp 10538 89
imp 10537 10539
= 1616 5
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
* 412 127
+ 10546 3716
= 3715 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
+ 127 3716
= 3715 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 3738 10568
imp 10568 3738
imp 10570 89
imp 10569 10571
imp 10572 89
imp 10557 10573
imp 10573 10557
imp 10575 89
imp 10574 10576
imp 10577 89
imp 10545 10578
imp 3631 10579
imp 3626 10580
imp 3624 10581
imp 3613 10582
= 3850 17
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
+ 669 4100
= 4099 10589
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
+ 142 4100
= 4099 10600
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 5112
imp 5112 10610
imp 10612 89
imp 10611 10613
imp 10614 89
imp 10599 10615
imp 10615 10599
imp 10617 89
imp 10616 10618
imp 10619 89
imp 5101 10620
imp 10588 10621
imp 8373 10622
imp 4834 10623
imp 3613 10624
all 10625
spec 3814 255 4453
spec 10626 142 10627
spec 10583 127 10628
mp 3613 10629 4453
mp 3839 10630 4453
mp 3841 10631 4453
mp 3847 10632 4453
mp 3877 10633 4453
mp 10538 4453 4453
intro 10635
intro 10636
mp 10540 10634 10637
intro 10638
dne 10639
mp 3861 4453 4453
intro 10641
dne 10642
intro 10643
mp 10532 4453 10644
mp 3888 4453 4453
intro 10646
dne 10647
intro 10648
mp 10533 10645 10649
intro 10650
mp 10536 10640 10651
mp 3916 10531 10652
mp 2295 4453 10653
intro 10654
mp 3919 4453 4453
intro 10656
intro 10657
mp 3921 10329 10658
intro 10659
dne 10660
mp 3918 10661 4453
subst 603 1 371 10662 4974
+ 371 1672
= 10664 6997
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
= 10664 10360
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
mp 3889 4453 4453
intro 10679
intro 10680
mp 3893 10374 10681
intro 10682
dne 10683
mp 3888 10684 4453
subst 621 5 51 10685 4869
+ 371 4976
* 371 51
+ 10688 1674
= 10687 10689
imp 10690 89
all 10691
imp 10692 89
= 10664 10689
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
spec 10698 0 4453
+ 10688 4976
= 10687 10700
spec 10691 0 4453
= 10687 1
= 1 10700
= 10700 1
+ 5000 4976
= 10706 5009
refl 10706
law 10708
subst 10707 4976 0 5059 10709
= 10700 5063
= 10688 1
= 10688 52
refl 10688
law 10714
subst 10713 371 5000 5050 10715
subst 10712 10492 5000 10499 10716
refl 10700
law 10718
subst 10711 10688 5000 10717 10719
subst 10705 10706 5023 10710 10720
subst 10705 5023 5000 5027 10721
subst 10704 10700 5000 10722 10719
= 10687 5063
refl 10687
law 10725
subst 10724 371 5000 5050 10726
subst 10703 10706 5023 10710 10727
subst 10703 5023 5000 5027 10728
subst 10703 5000 10700 10723 10729
mp 10701 10702 10730
intro 10731
mp 10693 10699 10732
intro 10733
subst 10678 51 5 10686 10734
subst 10671 371 17 10359 10735
subst 10322 371 1 10663 10736
intro 10737
mp 10533 4453 4453
intro 10739
intro 10740
mp 10535 4453 10741
intro 10742
dne 10743
mp 3888 10744 4453
mp 3861 4453 10745
intro 10746
mp 10537 4453 4453
intro 10748
intro 10749
mp 10540 10634 10750
intro 10751
dne 10752
mp 3916 10753 4453
mp 10536 10747 10754
intro 10755
mp 3918 10738 10756
mp 2295 4453 10757
intro 10758
mp 3890 10655 10759
intro 10760
dne 10761
mp 2295 4453 10762
intro 10763
mp 3862 4453 4453
intro 10765
intro 10766
mp 3866 10351 10767
intro 10768
dne 10769
mp 3861 10770 4453
subst 1771 17 51 10771 4809
* 51 17
+ 10773 1674
= 10664 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
* 51 371
+ 10782 1674
= 10687 10783
imp 10784 89
all 10785
imp 10786 89
= 10664 10783
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
spec 10792 0 4453
+ 10782 4976
= 10687 10794
spec 10785 0 4453
= 1 10794
= 10794 1
= 10794 5063
= 10782 1
= 10782 55
refl 10782
law 10802
subst 10801 371 5000 5050 10803
subst 10800 10419 5000 10448 10804
refl 10794
law 10806
subst 10799 10782 5000 10805 10807
subst 10798 10706 5023 10710 10808
subst 10798 5023 5000 5027 10809
subst 10797 10794 5000 10810 10807
subst 10703 5000 10794 10811 10729
mp 10795 10796 10812
intro 10813
mp 10787 10793 10814
intro 10815
subst 10781 371 5 10382 10816
subst 10671 51 17 10772 10817
subst 10322 371 1 10663 10818
intro 10819
mp 10532 4453 4453
intro 10821
intro 10822
mp 10535 4453 10823
intro 10824
dne 10825
mp 3861 10826 4453
mp 3888 4453 10827
intro 10828
mp 10536 10829 10754
intro 10830
mp 3918 10820 10831
mp 2295 4453 10832
intro 10833
= 4811 10774
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
subst 10841 51 5 10686 5077
subst 10344 51 17 10772 10842
subst 10322 51 1 10337 10843
intro 10844
intro 4453
mp 10532 4453 10846
mp 10533 10847 10846
intro 10848
mp 10536 10640 10849
mp 3916 10845 10850
mp 2295 4453 10851
intro 10852
mp 3890 10834 10853
intro 10854
dne 10855
mp 2295 4453 10856
intro 10857
mp 3863 10764 10858
intro 10859
dne 10860
intro 10861
= 1616 1397
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10545 10867
imp 3631 10868
imp 3624 10869
= 3850 69
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 5101 10875
imp 10588 10876
imp 4834 10877
all 10878
spec 2867 255 4453
spec 10879 142 10880
spec 10870 127 10881
mp 3839 10882 4453
mp 3847 10883 4453
mp 3877 10884 4453
mp 3904 10862 10885
mp 2295 4453 10886
intro 10887
mp 3903 4453 4453
intro 10889
intro 10890
mp 3925 4453 10891
intro 10892
dne 10893
mp 3902 10894 4453
subst 603 1 0 10895 4974
+ 0 1672
* 255 17
+ 10898 1674
= 10897 10899
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
mp 3876 4453 4453
intro 10907
intro 10908
mp 3897 4453 10909
intro 10910
dne 10911
mp 3875 10912 4453
subst 621 5 0 10913 4869
+ 0 4976
* 127 0
+ 10916 1674
= 10915 10917
imp 10918 89
all 10919
imp 10920 89
* 142 0
+ 10922 1674
= 10897 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
spec 10928 0 4453
* 17 0
+ 10930 4976
= 10915 10931
spec 10919 0 4453
= 10915 1
+ 10916 4976
= 1 10935
= 10935 1
+ 0 0
add0 0
law 10939
= 10915 2
refl 10915
law 10942
subst 10941 4976 0 5059 10943
= 10935 5063
mul0 17
law 10946
refl 10931
law 10948
subst 10945 10930 0 10947 10949
subst 10937 10915 10938 10944 10950
subst 10937 10938 0 10940 10951
subst 10936 10931 0 10952 10949
subst 10934 10938 0 10940 10944
subst 10934 0 10931 10953 10954
mp 10932 10933 10955
intro 10956
mp 10921 10929 10957
intro 10958
subst 10906 0 5 10914 10959
subst 10322 0 1 10896 10960
intro 10961
imp 3847 3875
imp 3902 10963
imp 10963 3902
imp 10965 89
imp 10964 10966
imp 3631 10544
imp 10866 10968
imp 10968 10866
imp 10970 89
imp 10969 10971
imp 10972 89
imp 3624 10973
imp 10588 5099
imp 10874 10975
imp 10975 10874
imp 10977 89
imp 10976 10978
imp 10979 89
imp 4834 10980
all 10981
spec 3824 255 4453
spec 10982 142 10983
spec 10974 127 10984
mp 3839 10985 4453
mp 10965 4453 4453
intro 10987
intro 10988
mp 10967 10986 10989
intro 10990
dne 10991
mp 10963 10992 10846
mp 3902 10962 10993
mp 2295 4453 10994
intro 10995
mp 3877 10888 10996
intro 10997
dne 10998
mp 2295 4453 10999
intro 11000
= 10897 6997
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
mp 3846 4453 4453
intro 11009
intro 11010
mp 3870 4453 11011
intro 11012
dne 11013
mp 3845 11014 4453
subst 1771 17 0 11015 4809
* 0 17
+ 11017 1674
= 10915 11018
imp 11019 89
all 11020
imp 11021 89
* 0 127
+ 11023 1674
= 10897 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
spec 11029 0 4453
+ 1927 4976
= 10915 11031
spec 11020 0 4453
+ 11017 4976
= 1 11034
= 11034 1
= 11034 5063
spec 49 5 4453
refl 11031
law 11039
subst 11037 1927 0 11038 11040
subst 11036 10915 10938 10944 11041
subst 11036 10938 0 10940 11042
subst 11035 11031 0 11043 11040
subst 10934 0 11031 11044 10954
mp 11032 11033 11045
intro 11046
mp 11022 11030 11047
intro 11048
subst 11008 0 17 11016 11049
subst 10322 0 1 10896 11050
intro 11051
mp 3845 4453 4453
intro 11053
dne 11054
intro 11055
mp 10963 10992 11056
mp 3902 11052 11057
mp 2295 4453 11058
intro 11059
mp 3847 11001 11060
intro 11061
dne 11062
intro 11063
intro 11064
intro 11065
intro 11066
intro 11067
intro 11068
gen 11069
gen 11070
gen 11071
gen 11072
gen 11073
gen 11074
mp 3938 10315 11075
intro 11076
imp 2818 1745
imp 1745 2818
imp 11079 89
imp 11078 11080
imp 2634 2823
all 11082
imp 1569 466
imp 587 11084
all 11085
= 59 161
imp 11087 89
all 11088
imp 11089 89
imp 11090 587
imp 587 11090
imp 11092 89
imp 11091 11093
imp 11094 89
imp 11086 11095
all 11096
spec 2849 5 4453
spec 11097 1 11098
spec 2847 17 11099
mp 1573 4453 4453
intro 11101
intro 11102
mp 1575 4453 11103
intro 11104
dne 11105
spec 1572 1 11106
mp 2634 11107 4453
mp 602 11108 4453
subst 2634 1 127 11109 4453
mp 2660 4453 11110
intro 11111
dne 11112
intro 11113
intro 11114
gen 11115
mp 11083 11100 11116
mp 11078 4453 4453
intro 11118
intro 11119
mp 11081 11117 11120
intro 11121
dne 11122
mp 2818 11123 4453
intro 11124
intro 11125
mp 3817 4453 11126
= 636 5
imp 11128 89
all 11129
imp 11130 89
refl 59
law 11132
subst 2307 59 64 6901 11133
= 636 17
imp 11135 89
all 11136
imp 11137 89
= 636 69
imp 11139 89
all 11140
imp 11141 89
imp 11138 11142
= 1250 17
imp 11144 89
all 11145
imp 11146 89
= 1250 69
imp 11148 89
all 11149
imp 11150 89
imp 11147 11151
all 11152
spec 2821 17 4453
spec 11153 1 11154
spec 11143 5 11155
mp 1247 4453 4453
mp 1745 11156 11157
subst 11131 64 59 11134 11158
mp 2818 4453 11159
intro 11160
= 636 163
imp 11162 89
all 11163
imp 11164 89
imp 2660 11165
spec 11153 5 11154
spec 11166 1 11167
mp 1245 11168 4453
mp 2818 4453 11169
intro 11170
mp 1247 11161 11171
intro 11172
dne 11173
intro 11174
mp 3818 11127 11175
intro 11176
intro 11177
gen 11178
gen 11179
gen 11180
mp 3825 11077 11181
intro 11182
imp 789 89
all 11184
= 743 255
imp 11186 89
imp 742 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 1307 11192
imp 11193 89
imp 1303 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
spec 1315 17 4453
spec 11199 371 11200
+ 2121 1399
= 1495 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
= 1495 1400
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 1506 11222
imp 11222 1506
imp 11224 89
imp 11223 11225
imp 11226 89
imp 11212 11227
imp 11227 11212
imp 11229 89
imp 11228 11230
imp 11231 89
= 142 208
imp 11233 89
all 11234
spec 663 127 4453
= 558 51
imp 11237 89
all 11238
imp 11239 89
imp 562 562
imp 11240 11241
imp 123 562
imp 1307 11243
all 11244
spec 140 51 4453
spec 11245 51 11246
spec 11242 127 11247
spec 1280 0 4453
mp 11240 11248 11249
imp 601 562
imp 758 11251
spec 11245 371 11246
spec 11252 127 11253
spec 117 51 4453
mp 758 11254 11255
spec 2869 127 4453
mp 1576 11257 4453
mp 1565 11256 11258
mp 2696 11250 11259
mp 2696 11236 11260
+ 6791 1616
= 1615 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
+ 255 1616
= 1615 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 1627 11283
imp 11283 1627
imp 11285 89
imp 11284 11286
imp 11287 89
imp 11272 11288
imp 11288 11272
imp 11290 89
imp 11289 11291
imp 11292 89
imp 3398 3356
imp 11294 89
imp 11295 89
imp 387 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 3136 3671
all 11307
all 11308
imp 11309 3217
imp 11310 89
imp 11311 89
imp 387 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
spec 3270 127 4453
spec 11323 5 11324
imp 10540 89
imp 3713 89
all 11327
spec 11323 17 11324
= 3850 405
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
= 3850 934
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 753 1944
* 371 255
+ 11341 1
= 11342 412
imp 11343 89
imp 762 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 758 11349
imp 11350 89
imp 11340 11351
imp 11352 89
= 405 276
= 184 477
imp 11355 89
all 11356
imp 11357 89
* 5 961
s 11359
+ 11360 1
= 11361 2880
imp 11362 89
all 11363
imp 11364 89
+ 2885 11359
= 142 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
imp 322 11373
imp 11358 11374
all 11375
all 11376
imp 4016 89
imp 11377 11378
imp 11379 89
imp 11380 89
imp 387 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11358 3671
all 11390
all 11391
= 388 3946
imp 11393 89
all 11394
imp 11395 89
+ 3951 127
= 17 11397
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 11396 11402
imp 11403 89
imp 11404 89
imp 11392 11405
imp 11406 89
imp 11407 89
imp 387 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
+ 3423 4100
= 4099 11417
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
+ 477 4100
= 4099 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
+ 412 4100
= 4099 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11438 11449
imp 11449 11438
imp 11451 89
imp 11450 11452
imp 11453 89
imp 11427 11454
imp 11454 11427
imp 11456 89
imp 11455 11457
imp 11458 89
imp 11416 11459
imp 11389 11460
imp 11354 11461
imp 11353 11462
imp 11339 11463
imp 11334 11464
imp 8373 11465
imp 4834 11466
imp 3613 11467
= 3716 412
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
= 3716 405
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 753 8348
* 371 934
+ 11480 1
= 11481 477
imp 11482 89
imp 762 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 758 11488
imp 11489 89
imp 11479 11490
imp 11491 89
= 412 253
= 184 487
imp 11494 89
all 11495
imp 11496 89
* 5 497
s 11498
+ 11499 1
= 11500 2880
imp 11501 89
all 11502
imp 11503 89
+ 2885 11498
= 142 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11504 11510
imp 11511 89
imp 322 11512
imp 11497 11513
all 11514
all 11515
* 4492 5
s 11517
= 254 11518
imp 11519 89
all 11520
imp 11521 89
* 1 11518
+ 11523 142
= 17 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11522 11529
imp 11530 89
imp 11531 89
imp 11516 11532
imp 11533 89
imp 11534 89
imp 387 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11497 11374
all 11544
all 11545
= 388 11518
imp 11547 89
all 11548
imp 11549 89
+ 11523 127
= 17 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11550 11556
imp 11557 89
imp 11558 89
imp 11546 11559
imp 11560 89
imp 11561 89
imp 387 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
+ 9610 4275
= 4274 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
+ 487 4275
= 4274 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
+ 477 4275
= 4274 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11592 11603
imp 11603 11592
imp 11605 89
imp 11604 11606
imp 11607 89
imp 11581 11608
imp 11608 11581
imp 11610 89
imp 11609 11611
imp 11612 89
imp 11570 11613
imp 11543 11614
imp 11493 11615
imp 11492 11616
imp 11478 11617
imp 11473 11618
imp 8412 11619
imp 8408 11620
imp 3613 11621
all 11622
= 4100 477
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
= 4100 412
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 753 6453
* 371 405
+ 11635 1
= 11636 487
imp 11637 89
imp 762 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 758 11643
imp 11644 89
imp 11634 11645
imp 11646 89
= 477 183
= 184 961
imp 11649 89
all 11650
imp 11651 89
* 5 1050
s 11653
+ 11654 1
= 11655 2880
imp 11656 89
all 11657
imp 11658 89
+ 2885 11653
= 142 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11659 11665
imp 11666 89
imp 322 11667
imp 11652 11668
all 11669
all 11670
imp 5205 89
imp 11671 11672
imp 11673 89
imp 11674 89
imp 387 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11652 11513
all 11684
all 11685
= 388 5192
imp 11687 89
all 11688
imp 11689 89
+ 5197 127
= 17 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11690 11696
imp 11697 89
imp 11698 89
imp 11686 11699
imp 11700 89
imp 11701 89
imp 387 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
+ 8889 4397
= 4396 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
+ 961 4397
= 4396 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
+ 487 4397
= 4396 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11732 11743
imp 11743 11732
imp 11745 89
imp 11744 11746
imp 11747 89
imp 11721 11748
imp 11748 11721
imp 11750 89
imp 11749 11751
imp 11752 89
imp 11710 11753
imp 11683 11754
imp 11648 11755
imp 11647 11756
imp 11633 11757
imp 11628 11758
imp 8516 11759
imp 8512 11760
imp 3613 11761
all 11762
all 11763
= 4275 487
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
= 4275 477
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
= 3639 961
imp 11775 89
imp 762 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 758 11781
imp 11782 89
imp 3637 11783
imp 11784 89
= 487 183
* 5 4032
s 11787
+ 11788 1
= 11789 2880
imp 11790 89
all 11791
imp 11792 89
+ 2885 11787
= 142 11794
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 11793 11799
imp 11800 89
imp 322 11801
imp 3655 11802
all 11803
all 11804
imp 11805 3675
imp 11806 89
imp 11807 89
imp 387 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 3655 11668
all 11817
all 11818
imp 11819 3702
imp 11820 89
imp 11821 89
imp 387 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
+ 9028 6448
= 8633 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
+ 497 6448
= 8633 11842
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
+ 961 6448
= 8633 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11852 11863
imp 11863 11852
imp 11865 89
imp 11864 11866
imp 11867 89
imp 11841 11868
imp 11868 11841
imp 11870 89
imp 11869 11871
imp 11872 89
imp 11830 11873
imp 11816 11874
imp 11786 11875
imp 11785 11876
imp 11774 11877
imp 11769 11878
imp 8625 11879
imp 8621 11880
imp 3613 11881
all 11882
all 11883
all 11884
= 372 497
imp 11886 89
all 11887
imp 11888 89
imp 602 6993
imp 1121 11890
all 11891
imp 11892 89
imp 11889 11893
imp 11894 89
imp 8914 89
= 4397 961
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
= 4397 255
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
= 3639 497
imp 11907 89
imp 762 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 758 11913
imp 11914 89
imp 3637 11915
imp 11916 89
= 961 183
* 5 1124
s 11919
+ 11920 1
= 11921 2880
imp 11922 89
all 11923
imp 11924 89
+ 2885 11919
= 142 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11925 11931
imp 11932 89
imp 322 11933
imp 3655 11934
all 11935
all 11936
imp 11937 3675
imp 11938 89
imp 11939 89
imp 387 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
* 4032 5
+ 495 11949
* 1050 405
+ 11951 6522
= 11950 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
+ 1050 6522
= 11950 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
+ 405 6522
= 11950 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11973 11984
imp 11984 11973
imp 11986 89
imp 11985 11987
imp 11988 89
imp 11962 11989
imp 11989 11962
imp 11991 89
imp 11990 11992
imp 11993 89
imp 3713 11994
imp 11948 11995
imp 11918 11996
imp 11917 11997
imp 11906 11998
imp 11901 11999
imp 11896 12000
imp 11895 12001
imp 3613 12002
all 12003
all 12004
all 12005
all 12006
= 372 1050
imp 12008 89
all 12009
imp 12010 89
imp 602 9245
imp 4036 12012
all 12013
imp 12014 89
imp 12011 12015
imp 12016 89
= 497 371
imp 12018 89
= 6448 934
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
= 6448 255
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
= 3639 1050
imp 12030 89
imp 762 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 758 12036
imp 12037 89
imp 3637 12038
imp 12039 89
= 497 183
+ 2267 6458
= 6457 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
+ 412 6458
= 6457 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
+ 405 6458
= 6457 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12063 12074
imp 12074 12063
imp 12076 89
imp 12075 12077
imp 12078 89
imp 12052 12079
imp 12079 12052
imp 12081 89
imp 12080 12082
imp 12083 89
imp 3713 12084
imp 3686 12085
imp 12041 12086
imp 12040 12087
imp 12029 12088
imp 12024 12089
imp 12019 12090
imp 12017 12091
imp 3613 12092
all 12093
all 12094
all 12095
all 12096
all 12097
spec 3774 934 4453
spec 12098 255 12099
spec 12007 142 12100
spec 11885 127 12101
spec 11764 17 12102
spec 11623 5 12103
spec 11468 1 12104
mp 3613 12105 4453
mp 3624 12106 4453
mp 3626 12107 4453
mp 3631 12108 4453
mp 3636 12109 4453
mp 3650 12110 4453
mp 3651 12111 4453
mp 3686 12112 4453
mp 3713 12113 4453
mp 3759 4453 12114
intro 12115
gen 12116
mp 11328 11329 12117
intro 12118
dne 12119
mp 11326 4453 12120
intro 12121
gen 12122
mp 11306 11325 12123
intro 12124
dne 12125
mp 11293 4453 12126
intro 12127
gen 12128
mp 11235 11261 12129
intro 12130
dne 12131
mp 11232 4453 12132
intro 12133
gen 12134
mp 11185 11201 12135
intro 12136
dne 12137
intro 12138
intro 12139
intro 12140
intro 12141
intro 12142
gen 12143
gen 12144
gen 12145
mp 3815 11183 12146
intro 12147
= 1616 6791
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
* 5 9610
s 12154
+ 12155 1
= 12156 2880
imp 12157 89
all 12158
imp 12159 89
+ 2885 12154
= 142 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12160 12166
imp 12167 89
imp 322 12168
imp 3655 12169
all 12170
all 12171
= 3444 937
imp 12173 89
all 12174
imp 12175 89
+ 942 669
= 17 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 12176 12182
imp 12183 89
imp 12184 89
imp 12172 12185
imp 12186 89
imp 12187 89
imp 387 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 3738 89
imp 3749 89
mp 3738 4453 4453
intro 12199
dne 12200
intro 12201
mp 3750 4453 12202
mp 3749 4453 4453
intro 12204
dne 12205
intro 12206
mp 3751 12203 12207
intro 12208
intro 12209
mp 3755 4453 12210
+ 707 3848
+ 51 3850
= 12212 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 3727 12220
imp 12220 3727
imp 12222 89
imp 12221 12223
+ 3905 3848
+ 0 3850
= 12225 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
+ 2267 3714
+ 0 3716
= 12235 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
* 5 8889
s 12245
+ 12246 1
= 12247 2880
imp 12248 89
all 12249
imp 12250 89
+ 2885 12245
= 142 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12251 12257
imp 12258 89
imp 322 12259
imp 11358 12260
all 12261
all 12262
imp 12263 11405
imp 12264 89
imp 12265 89
imp 387 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
+ 17 3714
= 12275 4664
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 11427 12282
imp 12282 11427
imp 12284 89
imp 12283 12285
imp 12286 89
imp 12274 12287
imp 11353 12288
imp 12244 12289
imp 4834 12290
+ 3423 4098
+ 0 4100
= 12292 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
* 5 9028
s 12302
+ 12303 1
= 12304 2880
imp 12305 89
all 12306
imp 12307 89
+ 2885 12302
= 142 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 322 12316
imp 3136 12317
all 12318
all 12319
imp 12320 3217
imp 12321 89
imp 12322 89
imp 387 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
+ 17 4098
= 12332 4841
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 11581 12339
imp 12339 11581
imp 12341 89
imp 12340 12342
imp 12343 89
imp 12331 12344
imp 4639 12345
imp 12301 12346
imp 8408 12347
all 12348
+ 9610 634
= 12350 3491
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
* 5 9120
s 12359
+ 12360 1
= 12361 2880
imp 12362 89
all 12363
imp 12364 89
+ 2885 12359
= 142 12366
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
imp 12365 12371
imp 12372 89
imp 322 12373
imp 3136 12374
all 12375
all 12376
imp 12377 3217
imp 12378 89
imp 12379 89
imp 387 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
+ 8889 1250
= 1249 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 3531
imp 3531 12399
imp 12401 89
imp 12400 12402
imp 12403 89
imp 12388 12404
imp 3510 12405
imp 12358 12406
imp 2860 12407
all 12408
all 12409
mp 3610 4453 4453
intro 12411
intro 12412
mp 3612 4453 12413
intro 12414
dne 12415
mp 3544 4453 4453
intro 12417
intro 12418
mp 3609 12416 12419
intro 12420
dne 12421
spec 3543 2121 12422
spec 12410 934 12423
spec 12349 127 12424
spec 12291 59 12425
mp 3624 12426 4453
= 12275 12236
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 5099
spec 1766 934 4453
spec 12435 2121 12436
mp 12233 12437 4453
mp 12152 4453 12438
intro 12439
mp 12234 12427 12440
mp 3650 12441 4453
mp 12196 12442 4453
mp 12222 4453 4453
intro 12444
intro 12445
mp 12224 12443 12446
intro 12447
dne 12448
* 142 142
+ 12450 3848
= 12451 12213
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
+ 12450 3850
= 12212 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
+ 669 3714
* 255 255
+ 12468 3716
= 12467 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
+ 12468 3714
+ 17 3716
= 12477 12478
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
= 12467 12478
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12485 12492
imp 12476 12493
+ 2121 4098
= 12495 5102
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
+ 127 4098
+ 17 4100
= 12503 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
= 12495 12504
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12511 12518
imp 12502 12519
all 12520
+ 142 4273
+ 127 4275
= 12522 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
+ 127 4273
+ 17 4275
= 12531 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
= 12522 12532
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12539 12546
imp 12530 12547
all 12548
all 12549
spec 1365 934 4453
spec 12550 59 12551
spec 12521 495 12552
spec 12494 51 12553
+ 17 3848
+ 142 3850
= 12555 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
+ 127 3848
= 12564 12556
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
+ 142 3714
+ 255 3716
= 12572 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
+ 127 3714
= 12581 12478
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
+ 10898 3716
= 12467 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12588 12596
imp 12580 12597
+ 255 4098
= 12599 4101
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
+ 1417 4098
* 934 17
+ 12608 4100
= 12607 12609
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12511 12616
imp 12606 12617
all 12618
+ 934 4273
+ 142 4275
= 12620 12621
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
* 934 127
+ 12629 4273
+ 161 4275
= 12630 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12539 12638
imp 12628 12639
all 12640
all 12641
+ 255 4395
+ 142 4397
= 12643 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
+ 127 4395
+ 17 4397
= 12652 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
+ 1417 4395
+ 161 4397
= 12661 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12660 12669
imp 12651 12670
all 12671
all 12672
all 12673
spec 1432 934 4453
spec 12674 5 12675
spec 12642 17 12676
spec 12619 1 12677
spec 12598 17 12678
= 12564 12213
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 3738 12686
imp 12686 3738
imp 12688 89
imp 12687 12689
+ 405 3848
= 12691 12226
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
+ 412 3714
= 12700 12236
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 11377 11405
imp 12709 89
imp 12710 89
imp 387 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 11438 12282
imp 12282 11438
imp 12721 89
imp 12720 12722
imp 12723 89
imp 12719 12724
imp 11353 12725
imp 12708 12726
imp 4834 12727
+ 477 4098
= 12729 12293
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 3136 11513
all 12738
all 12739
imp 12740 3217
imp 12741 89
imp 12742 89
imp 387 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 11592 12339
imp 12339 11592
imp 12753 89
imp 12752 12754
imp 12755 89
imp 12751 12756
imp 4639 12757
imp 12737 12758
imp 8408 12759
all 12760
+ 487 634
= 12762 3491
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
imp 3136 11668
all 12771
all 12772
imp 12773 3217
imp 12774 89
imp 12775 89
imp 387 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
+ 961 1250
= 1249 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 3531
imp 3531 12795
imp 12797 89
imp 12796 12798
imp 12799 89
imp 12784 12800
imp 3510 12801
imp 12770 12802
imp 2860 12803
all 12804
all 12805
spec 3543 255 12422
spec 12806 934 12807
spec 12761 127 12808
spec 12728 5 12809
mp 3624 12810 4453
spec 12435 255 12436
mp 12698 12812 4453
mp 3630 4453 12813
intro 12814
mp 12699 12811 12815
mp 3650 12816 4453
mp 3686 12817 4453
mp 12688 4453 4453
intro 12819
intro 12820
mp 12690 12818 12821
intro 12822
dne 12823
imp 12571 89
= 558 405
imp 12826 89
all 12827
imp 12828 89
= 3555 934
imp 12829 12830
+ 405 1
= 12832 51
imp 12833 89
all 12834
imp 12835 89
imp 12836 697
imp 12837 89
imp 12831 12838
imp 12839 89
= 558 412
imp 12841 89
all 12842
imp 12843 89
+ 51 127
= 12845 405
imp 12844 12846
+ 412 1
= 12848 51
imp 12849 89
all 12850
imp 12851 89
imp 12852 2690
imp 12853 89
imp 12847 12854
imp 12855 89
= 12275 12573
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12864 12282
imp 12719 12865
imp 11353 12866
imp 12856 12867
imp 12708 12868
imp 4834 12869
= 558 477
imp 12871 89
all 12872
imp 12873 89
+ 51 142
= 12875 412
imp 12874 12876
+ 477 1
= 12878 51
imp 12879 89
all 12880
imp 12881 89
imp 12882 1944
imp 12883 89
imp 12877 12884
imp 12885 89
= 12332 4101
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 12894 12339
imp 12751 12895
imp 4639 12896
imp 12886 12897
imp 12737 12898
imp 8408 12899
all 12900
+ 487 4273
+ 0 4275
= 12902 12903
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
= 558 487
imp 12912 89
all 12913
imp 12914 89
= 3555 477
imp 12915 12916
+ 487 1
= 12918 51
imp 12919 89
all 12920
imp 12921 89
imp 12922 697
imp 12923 89
imp 12917 12924
imp 12925 89
+ 17 4273
= 12927 12621
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
+ 51 4275
= 12927 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12935 12943
imp 12784 12944
imp 4132 12945
imp 12926 12946
imp 12911 12947
imp 8512 12948
all 12949
all 12950
+ 961 1248
= 12952 3546
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 3136 11802
all 12961
all 12962
imp 12963 3217
imp 12964 89
imp 12965 89
imp 387 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 3597
imp 847 12975
imp 3565 12976
imp 12960 12977
imp 1576 12978
all 12979
all 12980
all 12981
mp 3607 4453 4453
intro 12983
intro 12984
mp 3609 12416 12985
intro 12986
dne 12987
spec 3606 255 12988
spec 12982 934 12989
spec 12951 17 12990
spec 12901 127 12991
spec 12870 5 12992
mp 3624 12993 4453
mp 12699 12994 12815
= 12845 1
refl 934
law 12997
subst 3618 934 183 4453 12998
= 1 276
= 276 1
+ 17 51
+ 1 127
= 128 13003
spec 15 17 4453
spec 13004 51 13005
+ 127 51
= 1 13007
= 13007 1
+ 17 0
s 13010
+ 127 0
s 13012
= 13013 208
add0 17
law 13015
refl 13011
law 13017
subst 13014 13010 17 13016 13018
addS 17 0
law 13020
subst 13009 13011 183 13019 13021
refl 13002
law 13023
subst 13008 13002 183 13022 13024
subst 13001 13002 3555 13006 13025
refl 183
law 13027
subst 13000 183 3555 13026 13028
subst 12996 183 934 12999 13029
intro 13030
mp 12831 4453 13031
= 372 51
imp 13033 89
all 13034
imp 13035 89
spec 196 51 4453
= 12848 5
imp 13038 89
all 13039
imp 13040 89
imp 13041 601
imp 4823 13042
imp 123 601
imp 616 13044
all 13045
spec 140 371 4453
spec 13046 934 13047
spec 13043 51 13048
spec 2869 934 4453
mp 3624 13050 4453
mp 3617 13049 13051
mp 12836 13052 4453
mp 13036 13037 13053
intro 13054
dne 13055
intro 13056
mp 12837 13032 13057
intro 13058
mp 12840 12995 13059
mp 3650 13060 4453
mp 3686 13061 4453
mp 12825 13062 4453
mp 12686 12824 13063
mp 3738 4453 13064
intro 13065
dne 13066
mp 12571 12679 13067
= 12555 12213
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 3749 13075
imp 13075 3749
imp 13077 89
imp 13076 13078
+ 934 3848
= 13080 12226
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
+ 405 3714
= 13089 12236
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
imp 11449 12282
imp 12282 11449
imp 13099 89
imp 13098 13100
imp 13101 89
imp 11416 13102
imp 11353 13103
imp 13097 13104
imp 4834 13105
+ 412 4098
= 13107 12293
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 3136 11374
all 13116
all 13117
imp 13118 3217
imp 13119 89
imp 13120 89
imp 387 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 11603 12339
imp 12339 11603
imp 13131 89
imp 13130 13132
imp 13133 89
imp 13129 13134
imp 4639 13135
imp 13115 13136
imp 8408 13137
all 13138
+ 477 634
= 13140 3491
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
+ 487 1250
= 1249 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 3531
imp 3531 13159
imp 13161 89
imp 13160 13162
imp 13163 89
imp 12751 13164
imp 3510 13165
imp 13148 13166
imp 2860 13167
all 13168
all 13169
spec 3543 142 12422
spec 13170 934 13171
spec 13139 127 13172
spec 13106 1 13173
mp 3624 13174 4453
spec 12435 142 12436
mp 13087 13176 4453
mp 3635 4453 13177
intro 13178
mp 13088 13175 13179
mp 3650 13180 4453
mp 3713 13181 4453
mp 13077 4453 4453
intro 13183
intro 13184
mp 13079 13182 13185
intro 13186
dne 13187
imp 12563 89
imp 11416 12865
imp 11353 13190
imp 12856 13191
imp 13097 13192
imp 4834 13193
imp 13129 12895
imp 4639 13195
imp 12886 13196
imp 13115 13197
imp 8408 13198
all 13199
+ 477 4273
= 13201 12903
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 12751 12944
imp 4132 13210
imp 12926 13211
imp 13209 13212
imp 8512 13213
all 13214
all 13215
+ 487 1248
= 13217 3546
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 12784 3597
imp 847 13226
imp 3565 13227
imp 13225 13228
imp 1576 13229
all 13230
all 13231
all 13232
spec 3606 142 12988
spec 13233 934 13234
spec 13216 17 13235
spec 13200 127 13236
spec 13194 1 13237
mp 3624 13238 4453
mp 13088 13239 13179
mp 12840 13240 13059
mp 3650 13241 4453
mp 3713 13242 4453
mp 13189 13243 4453
mp 13075 13188 13244
mp 3749 4453 13245
intro 13246
dne 13247
mp 12563 13068 13248
mp 12466 12554 13249
= 405 208
imp 562 4671
imp 13251 13252
spec 3486 934 4453
spec 13253 17 13254
mp 3651 13255 4453
= 0 17
imp 13257 89
= 2 127
imp 13259 89
all 13260
imp 13261 89
= 0 1
imp 13263 89
imp 13264 562
imp 112 13265
spec 225 0 4453
spec 13266 17 13267
spec 112 17 4453
mp 13262 13268 13269
spec 3488 934 4453
mp 3624 13271 4453
= 405 1
= 208 51
subst 1771 17 0 4453 4809
refl 51
law 13276
subst 13274 0 17 13275 13277
subst 13273 183 51 13278 4453
mp 6470 13272 13279
intro 13280
refl 0
law 13282
subst 206 0 17 4453 13283
mp 697 13281 13284
intro 13285
mp 13258 13270 13286
mp 702 13256 13287
mp 12458 13250 13288
mp 12220 12449 13289
intro 13290
mp 3756 12211 13291
intro 13292
mp 3759 4453 13293
intro 13294
+ 142 3848
= 13296 12213
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
= 208 371
subst 1771 17 51 4453 4809
refl 371
law 13306
subst 13304 51 17 13305 13307
subst 13273 183 371 13308 4453
mp 3625 4453 13309
intro 13310
= 388 405
imp 13312 89
all 13313
imp 13314 89
+ 255 3714
= 13316 12478
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
= 254 412
imp 13324 89
all 13325
imp 13326 89
= 127 1
imp 3963 13328
imp 13327 13329
imp 13323 13330
= 7 477
imp 13332 89
all 13333
imp 13334 89
imp 13335 119
imp 11358 13336
imp 12511 13337
all 13338
spec 1915 934 4453
spec 13339 17 13340
spec 13331 51 13341
mp 13303 13342 4453
= 183 934
= 254 5
imp 13345 89
all 13346
imp 13347 89
imp 13001 13348
spec 125 183 4453
spec 13349 934 13350
mp 13344 13351 12999
mp 13315 13343 13352
mp 3617 13353 13051
mp 795 13311 13354
intro 13355
+ 707 3850
= 13296 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
+ 669 3716
= 13316 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 12492 13323
imp 13372 13373
+ 934 4098
= 13375 5102
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
= 13375 12504
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 12511 13389
imp 13382 13390
all 13391
spec 12550 17 12551
spec 13392 59 13393
spec 13374 51 13394
= 12212 12556
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
= 12275 13365
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 12492 13409
= 12332 5102
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 12511 13417
all 13418
spec 1716 934 4453
spec 13419 59 13420
spec 13410 17 13421
spec 53 17 4453
* 255 51
+ 13424 3716
= 12275 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
spec 12598 51 12678
mp 12571 13433 13067
mp 13076 4453 4453
intro 13435
intro 13436
mp 13079 13182 13437
intro 13438
dne 13439
mp 3749 13440 4453
mp 13075 13434 13441
subst 13432 59 59 11133 13442
subst 12492 4871 17 13423 13443
mp 13402 13422 13444
mp 13364 13395 13445
mp 12221 4453 4453
intro 13447
intro 13448
mp 12224 12443 13449
intro 13450
dne 13451
mp 3727 13452 4453
mp 12220 13446 13453
mp 13303 13356 13454
intro 13455
mp 3727 13456 4453
intro 13457
dne 13458
intro 13459
mp 3755 4453 13460
mp 3751 4453 4453
intro 13462
intro 13463
mp 3753 4453 13464
intro 13465
dne 13466
mp 3749 13467 4453
mp 3738 4453 13468
intro 13469
mp 3754 13470 4453
intro 13471
dne 13472
intro 13473
mp 3756 13461 13474
intro 13475
mp 3759 4453 13476
intro 13477
mp 12198 13295 13478
intro 13479
dne 13480
mp 3759 4453 13481
intro 13482
spec 56 17 4453
* 51 255
+ 13485 3716
= 12275 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
= 12572 4664
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
+ 10773 3716
= 12467 13501
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 12588 13508
imp 13500 13509
= 12599 4841
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
+ 10773 4100
= 12607 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 12511 13525
imp 13517 13526
all 13527
spec 12642 51 12676
spec 13528 1 13529
spec 13510 17 13530
mp 12687 4453 4453
intro 13532
intro 13533
mp 12690 12818 13534
intro 13535
dne 13536
mp 3738 13537 4453
mp 12686 13531 13538
mp 12563 13539 13248
subst 13493 59 59 11133 13540
subst 12492 10773 17 13484 13541
mp 13402 13422 13542
mp 13364 13395 13543
mp 12220 13544 13453
mp 13303 13356 13545
intro 13546
mp 3727 13547 4453
intro 13548
dne 13549
intro 13550
mp 3755 4453 13551
mp 3750 4453 4453
intro 13553
intro 13554
mp 3753 4453 13555
intro 13556
dne 13557
mp 3738 13558 4453
mp 3749 4453 13559
intro 13560
mp 3754 13561 4453
intro 13562
dne 13563
intro 13564
mp 3756 13552 13565
intro 13566
mp 3759 4453 13567
intro 13568
mp 3750 4453 10846
mp 3751 13570 10846
intro 13571
intro 13572
mp 3755 4453 13573
+ 2364 3716
= 12275 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
spec 13510 51 13530
mp 12686 13583 13538
mp 13075 13584 13441
subst 13582 59 59 11133 13585
subst 12492 2364 51 5065 13586
mp 12220 12449 13587
intro 13588
mp 3756 13574 13589
intro 13590
mp 3759 4453 13591
intro 13592
mp 12198 13569 13593
intro 13594
dne 13595
mp 3759 4453 13596
intro 13597
mp 12197 13483 13598
intro 13599
dne 13600
intro 13601
s 1417
+ 13603 1
= 13604 3946
imp 13605 89
all 13606
imp 13607 89
+ 3951 1417
= 17 13609
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 13608 13614
imp 13615 89
imp 13616 89
imp 12263 13617
imp 13618 89
imp 13619 89
imp 387 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 11416 13628
imp 11389 13629
imp 11497 12317
all 13631
all 13632
= 3444 11518
imp 13634 89
all 13635
imp 13636 89
+ 11523 669
= 17 13638
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 13637 13643
imp 13644 89
imp 13645 89
imp 13633 13646
imp 13647 89
imp 13648 89
imp 387 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 11570 13657
imp 11543 13658
all 13659
imp 3321 11668
all 13661
all 13662
imp 13663 3411
imp 13664 89
imp 13665 89
imp 387 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 3321 11513
all 13675
all 13676
imp 13677 3356
imp 13678 89
imp 13679 89
imp 387 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 3321 12374
all 13689
all 13690
imp 13691 3457
imp 13692 89
imp 13693 89
imp 387 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13688 13702
imp 13674 13703
all 13704
all 13705
imp 3321 11802
all 13707
all 13708
imp 13709 3411
imp 13710 89
imp 13711 89
imp 387 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
* 4032 412
* 5 13721
s 13722
+ 13723 1
= 13724 2880
imp 13725 89
all 13726
imp 13727 89
+ 2885 13722
= 142 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
imp 322 13736
imp 3321 13737
all 13738
all 13739
imp 13740 3457
imp 13741 89
imp 13742 89
imp 387 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 3367 13751
imp 13720 13752
all 13753
all 13754
all 13755
spec 3474 255 4453
spec 13756 142 13757
spec 13706 127 13758
spec 13660 5 13759
spec 13630 1 13760
mp 3686 13761 4453
mp 3713 13762 4453
mp 12196 13602 13763
intro 13764
= 3850 1614
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 5101 13770
imp 11334 13771
imp 4834 13772
= 3716 17
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
= 3716 5
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
= 3716 69
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13783 13788
imp 13778 13789
imp 8408 13790
all 13791
spec 2867 934 4453
spec 13792 255 13793
spec 13773 142 13794
mp 3624 13795 4453
mp 3631 13796 4453
mp 3636 13797 4453
mp 12153 13765 13798
intro 13799
intro 13800
intro 13801
intro 13802
intro 13803
intro 13804
intro 13805
intro 13806
intro 13807
gen 13808
gen 13809
gen 13810
gen 13811
gen 13812
gen 13813
gen 13814
mp 3775 12148 13815
intro 13816
= 51 1
imp 13818 89
imp 601 13819
spec 204 51 4453
spec 13820 1 13821
mp 601 4453 4453
intro 13823
intro 13824
mp 608 4453 13825
intro 13826
dne 13827
mp 601 13822 13828
subst 603 1 51 4453 4974
mp 13818 13829 13830
intro 13831
intro 13832
gen 13833
mp 3489 13817 13834
intro 13835
spec 663 1 4453
mp 562 13837 4453
* 127 127
+ 13839 634
= 13840 637
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
+ 495 10916
= 13848 3476
imp 13849 89
all 13850
imp 13851 89
spec 13845 0 4453
+ 2376 10930
+ 51 70
= 13854 13855
spec 13850 1 4453
+ 495 5005
+ 51 64
= 13858 13859
subst 1771 17 6 4453 4809
* 1 1
* 208 0
+ 13862 13863
* 208 5
+ 51 13865
= 13864 13866
subst 621 5 208 4453 4869
s 6
* 13869 0
+ 2379 13870
= 13871 1
+ 1 13862
+ 1 13873
+ 51 13874
s 208
* 13876 1
+ 51 13877
* 13869 5
+ 51 13879
= 1 13880
= 13880 558
= 13879 1
* 5010 1
+ 51 5012
* 13885 5
= 13886 1
* 558 1
+ 55 13888
* 5012 5
+ 373 13890
= 13891 1
+ 1 13888
+ 5 13890
= 13894 8
= 13890 1
+ 55 13862
+ 373 2376
+ 1 2376
= 13898 13899
spec 56 1 4453
refl 13897
law 13902
subst 13900 55 1 13901 13903
spec 10464 1 10465
spec 10463 1 13905
subst 13896 13897 13873 13904 13906
refl 13893
law 13908
subst 13895 13888 13873 13907 13909
+ 1 13890
= 13891 13911
refl 13889
law 13913
subst 13912 55 1 13901 13914
subst 13892 13893 13874 13910 13915
* 13885 1
+ 55 10461
= 13917 13918
spec 10464 558 10465
spec 13919 1 13920
subst 13887 13889 13874 13916 13921
= 13879 64
= 13869 1
+ 558 51
+ 5012 51
= 13926 1
+ 1 51
+ 51 13928
+ 5 51
+ 51 13930
= 13931 558
spec 15 1 4453
spec 14 51 13933
refl 13929
law 13935
subst 13932 13928 558 13934 13936
spec 5016 1 5017
spec 5015 51 13938
subst 13927 13929 5010 13937 13939
s 558
= 1 13926
+ 558 0
s 13943
+ 5012 0
s 13945
= 13946 208
add0 558
law 13948
refl 13944
law 13950
subst 13947 13943 558 13949 13951
addS 558 0
law 13953
subst 13927 13944 13941 13952 13954
refl 13925
law 13956
subst 13942 13925 13941 13955 13957
= 13869 208
= 6 1
= 1 13930
= 13930 1
+ 1 0
s 13963
+ 5 0
s 13965
= 13966 208
add0 1
law 13968
refl 13964
law 13970
subst 13967 13963 1 13969 13971
addS 1 0
law 13973
subst 13962 13964 208 13972 13974
refl 13928
law 13976
subst 13961 13928 208 13975 13977
subst 13960 13928 558 13934 13978
refl 13876
law 13980
subst 13959 208 558 13979 13981
subst 13924 13941 13925 13958 13982
subst 13924 13925 5010 13940 13983
refl 13877
law 13985
subst 13923 13876 5010 13984 13986
subst 13883 13884 13874 13922 13987
refl 13878
law 13989
subst 13882 13877 13874 13988 13990
subst 13881 13878 13875 13991 13990
+ 13875 0
add0 13875
law 13994
* 13876 0
+ 13875 13996
+ 5 2376
+ 5 13998
+ 51 13999
+ 14000 13870
+ 14000 1
= 14001 14002
= 13870 1
* 5010 0
mul0 5010
law 14006
= 13870 5005
refl 13996
law 14009
subst 14008 13876 5010 13984 14010
subst 14004 14005 0 14007 14011
refl 13997
law 14013
subst 14003 13996 0 14012 14014
+ 1 13870
= 13871 14016
* 208 208
= 2379 1
* 558 558
* 5012 5012
= 14021 1
+ 558 13873
spec 5015 13873 13938
* 1 558
+ 10438 14025
* 51 5012
* 5 5012
+ 14027 14028
= 14029 1
+ 558 14025
+ 5012 14028
= 14032 5013
= 14028 1
+ 52 13862
* 5 51
+ 14036 2376
= 14037 13899
spec 53 1 4453
refl 14035
law 14040
subst 14038 52 1 14039 14041
* 5 558
+ 14036 59
= 14043 14044
spec 74 1 4453
spec 73 51 14046
spec 14045 1 14047
subst 14034 14035 13873 14042 14048
refl 14031
law 14050
subst 14033 14025 13873 14049 14051
+ 1 14028
= 14029 14053
= 14027 1
+ 2364 373
= 14056 1
+ 51 55
+ 51 373
= 14059 558
refl 14058
law 14061
subst 14060 55 1 13901 14062
+ 1 373
= 14056 14064
refl 10439
law 14066
subst 14065 2364 51 5065 14067
subst 14057 14058 558 14063 14068
spec 10440 1 10446
subst 14055 10439 558 14069 14070
refl 14026
law 14072
subst 14054 10438 558 14071 14073
subst 14030 14031 14023 14052 14074
spec 10463 558 13905
subst 14022 14026 14023 14075 14076
subst 14022 14023 13875 14024 14077
* 558 208
* 5012 6
= 14080 10461
refl 14079
law 14082
subst 14081 208 558 13979 14083
* 1 6
= 2379 14085
refl 14018
law 14087
subst 14086 208 558 13979 14088
subst 14019 14079 14020 14084 14089
subst 14019 14020 13875 14078 14090
+ 14018 13996
refl 14092
law 14093
subst 14017 14018 13875 14091 14094
subst 13872 13997 13993 14015 14095
subst 13872 13993 13875 13995 14096
subst 13872 13875 13878 13992 14097
subst 13867 208 5 13868 14098
subst 13860 6 17 13861 14099
mp 13856 13857 14100
intro 14101
mp 13852 13853 14102
intro 14103
mp 13847 4453 14104
intro 14105
gen 14106
mp 211 13838 14107
intro 14108
dne 14109
intro 14110
intro 14111
gen 14112
gen 14113
mp 3487 13836 14114
intro 14115
imp 4472 3395
all 14117
all 14118
s 256
* 14120 5
s 14121
= 254 14122
imp 14123 89
all 14124
imp 14125 89
* 1 14122
+ 14127 142
= 17 14128
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 14126 14133
imp 14134 89
imp 14135 89
imp 14119 14136
imp 14137 89
imp 14138 89
imp 387 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
imp 4472 3337
all 14148
all 14149
= 388 14122
imp 14151 89
all 14152
imp 14153 89
+ 14127 127
= 17 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14154 14160
imp 14161 89
imp 14162 89
imp 14150 14163
imp 14164 89
imp 14165 89
imp 387 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 4472 3439
all 14175
all 14176
= 3444 14122
imp 14178 89
all 14179
imp 14180 89
+ 14127 669
= 17 14182
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 14181 14187
imp 14188 89
imp 14189 89
imp 14177 14190
imp 14191 89
imp 14192 89
imp 387 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14174 14201
imp 14147 14202
all 14203
all 14204
imp 3472 14205
all 14206
imp 2874 3337
all 14208
all 14209
= 254 374
imp 14211 89
all 14212
imp 14213 89
+ 379 142
= 17 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 14214 14220
imp 14221 89
imp 14222 89
imp 14210 14223
imp 14224 89
imp 14225 89
imp 387 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 2874 3213
all 14235
all 14236
imp 14237 3291
imp 14238 89
imp 14239 89
imp 387 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
* 5 2267
s 14249
+ 14250 1
= 14251 2880
imp 14252 89
all 14253
imp 14254 89
+ 2885 14249
= 142 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 14255 14261
imp 14262 89
imp 322 14263
imp 2874 14264
all 14265
all 14266
= 3444 374
imp 14268 89
all 14269
imp 14270 89
+ 379 669
= 17 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
imp 14279 89
imp 14267 14280
imp 14281 89
imp 14282 89
imp 387 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14248 14291
imp 14234 14292
all 14293
all 14294
ind 3472
imp 2874 3439
all 14297
all 14298
imp 14299 3291
imp 14300 89
imp 14301 89
imp 387 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
= 64 51
imp 2874 3395
all 14312
all 14313
imp 14314 3291
imp 14315 89
imp 14316 89
imp 387 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 466
spec 3304 127 4453
spec 14326 5 14327
mp 14234 14328 4453
subst 621 5 51 14329 4869
= 55 51
imp 14210 3291
imp 14332 89
imp 14333 89
imp 387 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 466
spec 3304 17 4453
spec 14343 1 14344
mp 14248 14345 4453
subst 603 1 51 14346 4974
subst 14331 51 1 14347 5065
subst 14311 51 5 14330 14348
subst 2307 59 51 14349 11133
spec 2909 707 4453
subst 14310 51 59 14350 14351
intro 14352
intro 14353
gen 14354
gen 14355
mp 14295 14296 14356
imp 3674 3702
imp 14358 89
imp 14359 89
imp 387 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
* 1 255
= 17 14369
imp 14370 89
imp 14368 14371
imp 14372 89
imp 14373 89
all 14374
= 184 4492
imp 14376 89
all 14377
imp 14378 89
imp 14379 3671
all 14380
all 14381
s 935
* 14383 5
s 14384
= 388 14385
imp 14386 89
all 14387
imp 14388 89
* 1 14385
+ 14390 127
= 17 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14389 14396
imp 14397 89
imp 14398 89
imp 14382 14399
imp 14400 89
imp 14401 89
imp 387 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
* 1 934
= 5 14411
imp 14412 89
imp 12719 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14410 14418
imp 3232 11374
all 14420
all 14421
imp 14422 3306
imp 14423 89
imp 14424 89
imp 387 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
* 1 405
= 5 14434
imp 14435 89
imp 13688 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14433 14441
all 14442
spec 3378 142 4453
spec 14443 17 14444
spec 14419 5 14445
mp 14147 14446 4453
imp 14379 12169
all 14448
all 14449
s 2121
+ 14451 1
= 14452 14385
imp 14453 89
all 14454
imp 14455 89
+ 14390 2121
= 17 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14456 14462
imp 14463 89
imp 14464 89
imp 14450 14465
imp 14466 89
imp 14467 89
imp 387 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 11416 14371
imp 14477 89
imp 14478 89
all 14479
imp 14379 3395
all 14481
all 14482
= 254 14385
imp 14484 89
all 14485
imp 14486 89
+ 14390 142
= 17 14488
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 14487 14493
imp 14494 89
imp 14495 89
imp 14483 14496
imp 14497 89
imp 14498 89
imp 387 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 10224 3671
all 14508
all 14509
= 388 4478
imp 14511 89
all 14512
imp 14513 89
+ 4483 127
= 17 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14514 14520
imp 14521 89
imp 14522 89
imp 14510 14523
imp 14524 89
imp 14525 89
imp 387 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 11570 14413
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14534 14539
spec 14443 127 14444
spec 14540 5 14541
mp 14507 14542 4453
imp 10224 12260
all 14544
all 14545
s 6791
+ 14547 1
= 14548 4478
imp 14549 89
all 14550
imp 14551 89
+ 4483 6791
= 17 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14552 14558
imp 14559 89
imp 14560 89
imp 14546 14561
imp 14562 89
imp 14563 89
imp 387 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
= 184 5337
imp 14573 89
all 14574
imp 14575 89
imp 14576 12317
all 14577
all 14578
imp 5292 89
imp 14579 14580
imp 14581 89
imp 14582 89
imp 387 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
* 59 6791
= 1 669
* 69 3905
= 3368 14594
refl 127
law 14596
subst 1570 127 3272 4453 14597
* 17 405
* 14599 1
= 14600 14594
subst 1771 17 14369 4453 4809
* 14599 3272
= 14603 1
* 5 6392
* 1 14605
= 1 14594
= 14594 1
* 64 6392
spec 6883 6392 6885
* 64 6791
* 6880 3905
= 14612 6881
= 1616 14434
spec 66 934 4453
spec 14614 255 14615
refl 14611
law 14617
subst 14613 6791 6392 14616 14618
* 1 3905
= 14594 14620
refl 14592
law 14622
subst 14621 59 64 6901 14623
subst 14608 14611 14609 14619 14624
subst 14608 14609 14606 14610 14625
subst 14607 14592 14606 14626 14623
* 1 6392
* 5 14628
* 5 6402
* 17 14630
= 14631 1
* 59 6392
* 69 6402
* 1 6402
= 14634 14635
refl 14633
law 14637
subst 14636 59 64 6901 14638
= 1 14634
spec 84 6392 6926
subst 14640 14633 14629 14641 14638
subst 14632 14633 14609 14639 14642
subst 14632 14609 14606 14610 14643
* 934 14369
* 5 14645
* 405 3272
* 17 14647
= 14648 70
= 14647 1
* 1 6791
* 5 3905
= 14652 59
refl 14651
law 14654
subst 14653 6791 6392 14616 14655
* 14411 255
* 3198 1
* 5 1616
= 14658 14659
spec 85 934 6884
spec 14660 255 14661
* 1399 255
* 1614 934
= 14664 14411
spec 14614 1 14615
refl 14663
law 14667
subst 14665 1399 14411 14666 14668
= 1 14664
* 1614 1
* 405 59
= 14671 14672
* 3848 1
* 412 59
= 14674 14675
all 14676
spec 86 934 4453
spec 14677 1 14678
spec 14673 255 14679
subst 14670 14663 14645 14680 14668
subst 14650 14663 14657 14669 14681
subst 14650 14657 14651 14662 14682
subst 14650 14651 14628 14656 14683
refl 14646
law 14685
subst 14649 14645 14628 14684 14686
* 17 1616
= 14600 14688
spec 6924 934 6925
spec 14689 14369 14690
subst 14604 14646 14629 14687 14691
subst 14604 14629 14606 14644 14692
subst 14604 14606 14592 14627 14693
subst 14601 14369 17 14602 14694
subst 14595 3272 127 14598 14695
refl 707
law 14697
subst 14593 707 14592 14696 14698
= 3444 3946
imp 14700 89
all 14701
imp 14702 89
+ 3951 669
= 17 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14703 14709
imp 14710 89
imp 14711 89
imp 12263 14712
imp 14713 89
imp 14714 89
imp 387 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 13633 11559
imp 14724 89
imp 14725 89
imp 387 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
* 127 9610
s 14735
+ 14736 1
= 14737 5279
imp 14738 89
all 14739
imp 14740 89
+ 5284 14735
= 17 14742
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 14741 14747
imp 14748 89
imp 14749 89
imp 14579 14750
imp 14751 89
imp 14752 89
imp 387 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14734 14761
imp 3232 12374
all 14763
all 14764
* 127 8889
s 14766
+ 14767 1
= 14768 876
imp 14769 89
all 14770
imp 14771 89
+ 881 14766
= 17 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 14772 14778
imp 14779 89
imp 14780 89
imp 14765 14781
imp 14782 89
imp 14783 89
imp 387 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 12388 14792
all 14793
spec 3265 6791 4453
spec 14794 142 14795
spec 14762 59 14796
= 254 3946
imp 14798 89
all 14799
imp 14800 89
+ 3951 142
= 17 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14801 14807
imp 14808 89
imp 14809 89
imp 11377 14810
imp 14811 89
imp 14812 89
imp 387 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
= 4004 11518
imp 14822 89
all 14823
imp 14824 89
+ 11523 255
= 17 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
imp 14833 89
imp 11516 14834
imp 14835 89
imp 14836 89
imp 387 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
= 13604 11518
imp 14846 89
all 14847
imp 14848 89
+ 11523 1417
= 17 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14849 14855
imp 14856 89
imp 14857 89
imp 13633 14858
imp 14859 89
imp 14860 89
imp 387 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 11570 14869
imp 14845 14870
imp 11652 12374
all 14872
all 14873
= 3444 5192
imp 14875 89
all 14876
imp 14877 89
+ 5197 669
= 17 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
imp 14886 89
imp 14874 14887
imp 14888 89
imp 14889 89
imp 387 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 11710 14898
imp 11683 14899
all 14900
spec 14901 5 4453
spec 14871 1 14902
mp 14821 14903 4453
mp 11416 14904 4453
mp 14723 14797 14905
subst 14591 14592 707 14699 14906
intro 14907
mp 14370 4453 4453
intro 14909
intro 14910
mp 14477 4453 14911
intro 14912
dne 14913
mp 14370 14908 14914
intro 14915
mp 11416 4453 4453
intro 14917
intro 14918
mp 14477 4453 14919
intro 14920
dne 14921
mp 11416 14916 14922
intro 14923
mp 14478 14924 4453
mp 14572 4453 14925
intro 14926
gen 14927
mp 14480 14543 14928
intro 14929
dne 14930
intro 14931
mp 14372 4453 14911
intro 14933
dne 14934
mp 14370 14932 14935
intro 14936
mp 14368 4453 4453
intro 14938
intro 14939
mp 14372 4453 14940
intro 14941
dne 14942
mp 14368 14937 14943
intro 14944
mp 14373 14945 4453
mp 14476 4453 14946
intro 14947
gen 14948
mp 14375 14447 14949
intro 14950
dne 14951
intro 14952
intro 14953
gen 14954
gen 14955
intro 14956
gen 14957
mp 14207 14357 14958
gen 14959
gen 14960
mp 3475 14116 14961
intro 14962
= 17 6890
imp 14964 89
imp 3713 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
= 127 14369
imp 14971 89
imp 11416 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
* 256 17
s 14978
= 7 14979
imp 14980 89
all 14981
imp 14982 89
* 1 14979
+ 14984 5
= 127 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14983 14990
imp 14991 89
imp 14992 89
all 14993
= 255 315
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 313 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
all 15004
spec 2946 5 4453
spec 15005 1 15006
spec 2944 127 15007
= 142 14411
imp 15009 89
imp 11570 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
spec 15013 1 4453
= 142 380
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 378 15021
imp 15022 89
= 934 315
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 313 15028
imp 15029 89
= 934 3387
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 3386 15035
imp 15036 89
imp 15030 15037
imp 3655 15038
all 15039
all 15040
= 184 937
imp 15042 89
all 15043
imp 15044 89
+ 942 17
= 142 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15045 15051
imp 15052 89
imp 15053 89
imp 15041 15054
imp 15055 89
imp 15056 89
imp 15023 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
spec 11414 17 4453
s 10773
= 372 15064
imp 15065 89
all 15066
imp 15067 89
* 1 15064
+ 15069 51
= 127 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15068 15075
imp 15076 89
* 2878 142
s 15078
= 3324 15079
imp 15080 89
all 15081
imp 15082 89
* 1 15079
+ 15084 3322
= 255 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15083 15090
imp 15091 89
imp 1448 15092
imp 3321 15093
all 15094
all 15095
imp 15096 14993
imp 15097 89
imp 15098 89
imp 15077 15099
imp 15100 89
spec 15060 5 4453
mp 15077 4453 4453
= 388 4492
imp 15104 89
all 15105
imp 15106 89
= 7 2972
imp 15108 89
all 15109
imp 15110 89
* 1 2972
+ 15112 5
= 934 15113
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
imp 15111 15118
imp 15119 89
* 424 255
s 15121
= 3382 15122
imp 15123 89
all 15124
imp 15125 89
* 1 15122
+ 15127 3380
= 934 15128
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
imp 15126 15133
imp 15134 89
imp 15120 15135
imp 15107 15136
* 2878 934
s 15138
= 3658 15139
imp 15140 89
all 15141
imp 15142 89
* 1 15139
+ 15144 3656
= 405 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 15143 15150
imp 15151 89
imp 3078 15152
imp 10224 15153
all 15154
spec 15155 5 4453
spec 15137 1 15156
= 12832 3944
imp 15158 89
all 15159
imp 15160 89
= 388 412
imp 15162 89
all 15163
imp 15164 89
= 388 5
imp 15166 89
all 15167
imp 15168 89
imp 13041 15169
imp 15165 15170
= 254 17
imp 15172 89
all 15173
imp 15174 89
imp 123 13348
imp 15175 15176
all 15177
spec 140 6 4453
spec 15178 934 15179
spec 15171 935 15180
mp 3321 15181 4453
spec 117 934 4453
mp 15161 15182 15183
mp 4472 15157 15184
mp 1448 15185 4453
intro 15186
intro 15187
gen 15188
gen 15189
mp 15096 4453 15190
mp 14992 15191 4453
intro 15192
mp 15098 15103 15193
intro 15194
mp 15101 15102 15195
intro 15196
mp 15062 15063 15197
intro 15198
mp 11416 4453 15199
* 14120 17
s 15201
= 3274 15202
imp 15203 89
all 15204
imp 15205 89
* 1 15202
+ 15207 3272
= 127 15208
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 15206 15213
imp 15214 89
= 254 15202
imp 15216 89
all 15217
imp 15218 89
+ 15207 142
= 127 15220
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 15219 15225
imp 15226 89
* 14383 127
s 15228
= 4004 15229
imp 15230 89
all 15231
imp 15232 89
* 1 15229
+ 15234 255
= 142 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 15233 15240
imp 15241 89
= 7 15229
imp 15243 89
all 15244
imp 15245 89
+ 15234 5
= 142 15247
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 15246 15252
imp 15253 89
= 142 1
imp 15254 15255
imp 15242 15256
* 4476 142
s 15258
= 184 15259
imp 15260 89
all 15261
imp 15262 89
* 1 15259
+ 15264 17
= 255 15265
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15263 15270
imp 15271 89
= 7 15259
imp 15273 89
all 15274
imp 15275 89
+ 15264 5
= 255 15277
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 15276 15282
imp 15283 89
imp 15284 119
imp 15272 15285
all 15286
= 184 2972
imp 15288 89
all 15289
imp 15290 89
+ 15112 17
= 934 15292
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 15291 15297
imp 15298 89
imp 15120 119
imp 15299 15300
all 15301
all 15302
= 405 344
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 342 15308
imp 15309 89
= 405 356
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 355 15315
imp 15316 89
imp 15317 119
imp 15310 15318
all 15319
all 15320
all 15321
spec 369 17 4453
spec 15322 5 15323
spec 15303 253 15324
spec 15287 127 15325
spec 15257 14369 15326
mp 15227 15327 4453
= 4004 256
imp 15329 89
all 15330
imp 15331 89
= 3943 935
imp 15333 89
all 15334
imp 15335 89
* 935 127
s 15337
= 7 15338
imp 15339 89
all 15340
imp 15341 89
* 1 15338
+ 15343 5
= 142 15344
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 15342 15349
imp 15350 89
= 3200 15229
imp 15352 89
all 15353
imp 15354 89
+ 15234 3198
= 142 15356
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 15355 15361
imp 15362 89
imp 15351 15363
imp 15336 15364
imp 4472 15093
all 15366
spec 15367 142 4453
spec 15365 1 15368
spec 107 253 4453
mp 15332 15369 15370
mp 14992 15371 4453
mp 15215 15328 15372
mp 14971 15200 15373
intro 15374
mp 14974 15016 15375
intro 15376
mp 15015 4453 15377
intro 15378
gen 15379
mp 14994 15008 15380
intro 15381
dne 15382
intro 15383
mp 889 4453 4453
intro 15385
intro 15386
mp 3307 4453 15387
intro 15388
dne 15389
mp 889 15384 15390
intro 15391
mp 3235 4453 4453
intro 15393
intro 15394
mp 3307 4453 15395
intro 15396
dne 15397
mp 3235 15392 15398
intro 15399
mp 3308 4453 4453
intro 15401
intro 15402
mp 3310 4453 15403
intro 15404
dne 15405
mp 3308 15400 15406
intro 15407
mp 387 4453 4453
intro 15409
intro 15410
mp 3310 4453 15411
intro 15412
dne 15413
mp 387 15408 15414
intro 15415
mp 3311 15416 4453
mp 14977 4453 15417
intro 15418
gen 15419
mp 3313 4453 15420
intro 15421
dne 15422
mp 14970 4453 15423
intro 15424
gen 15425
mp 3316 4453 15426
intro 15427
dne 15428
intro 15429
gen 15430
gen 15431
gen 15432
mp 3379 14963 15433
intro 15434
= 254 15064
imp 15436 89
all 15437
imp 15438 89
+ 15069 142
= 127 15440
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
imp 15439 15445
imp 15446 89
= 7 15064
imp 15448 89
all 15449
imp 15450 89
+ 15069 5
= 127 15452
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
imp 15451 15457
imp 15458 89
imp 15459 13328
imp 15447 15460
* 51 127
s 15462
= 184 15463
imp 15464 89
all 15465
imp 15466 89
* 1 15463
+ 15468 17
= 142 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 15467 15474
imp 15475 89
= 7 15463
imp 15477 89
all 15478
imp 15479 89
+ 15468 5
= 142 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
imp 15488 119
imp 15476 15489
all 15490
= 934 344
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 342 15496
imp 15497 89
= 934 356
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 355 15503
imp 15504 89
imp 15505 119
imp 15498 15506
all 15507
all 15508
all 15509
spec 369 5 4453
spec 15510 1 15511
spec 367 0 15512
spec 15491 17 15513
spec 15461 51 15514
mp 400 15515 4453
mp 387 15516 4453
intro 15517
mp 400 4453 4453
intro 15519
intro 15520
mp 3292 4453 15521
intro 15522
dne 15523
mp 400 15518 15524
intro 15525
mp 3290 4453 4453
intro 15527
intro 15528
mp 3292 4453 15529
intro 15530
dne 15531
mp 3290 15526 15532
intro 15533
mp 3293 4453 4453
intro 15535
intro 15536
mp 3295 4453 15537
intro 15538
dne 15539
mp 3293 15534 15540
intro 15541
mp 3295 4453 15411
intro 15543
dne 15544
mp 387 15542 15545
intro 15546
mp 3296 15547 4453
mp 795 4453 15548
intro 15549
gen 15550
mp 3298 4453 15551
intro 15552
dne 15553
mp 510 4453 15554
intro 15555
gen 15556
mp 3301 4453 15557
intro 15558
dne 15559
intro 15560
gen 15561
gen 15562
mp 3305 15435 15563
intro 15564
imp 3317 89
all 15566
imp 15567 89
imp 3269 15568
all 15569
imp 3302 89
all 15571
imp 15572 89
ind 3269
spec 15571 51 4453
spec 2909 1 4453
mp 2909 15575 15576
intro 15577
mp 15573 15574 15578
imp 14174 89
all 15580
imp 15581 89
spec 15580 6870 4453
* 127 934
s 15584
+ 15585 1
= 15586 14122
imp 15587 89
all 15588
imp 15589 89
+ 14127 15584
= 17 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15590 15596
imp 15597 89
imp 15598 89
imp 14150 15599
imp 15600 89
imp 15601 89
imp 387 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 3367 15610
imp 3232 3395
all 15612
all 15613
* 127 405
s 15615
+ 15616 1
= 15617 876
imp 15618 89
all 15619
imp 15620 89
+ 881 15615
= 17 15622
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
imp 15621 15627
imp 15628 89
imp 15629 89
imp 15614 15630
imp 15631 89
imp 15632 89
imp 387 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 3579 15641
all 15642
spec 3265 17 4453
spec 15643 5 15644
spec 15611 1 15645
mp 3228 15646 4453
mp 3262 15583 15647
intro 15648
mp 15582 4453 15649
intro 15650
gen 15651
mp 3268 4453 15652
intro 15653
dne 15654
intro 15655
gen 15656
mp 15570 15579 15657
gen 15658
mp 3271 15565 15659
intro 15660
s 6983
+ 15662 1
= 15663 14122
imp 15664 89
all 15665
imp 15666 89
+ 14127 6983
= 17 15668
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 15667 15673
imp 15674 89
imp 15675 89
imp 14150 15676
imp 15677 89
imp 15678 89
imp 387 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
s 7040
+ 15688 1
= 15689 14385
imp 15690 89
all 15691
imp 15692 89
+ 14390 7040
= 17 15694
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15693 15699
imp 15700 89
imp 15701 89
imp 14483 15702
imp 15703 89
imp 15704 89
imp 387 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 2582 322
imp 14379 15714
all 15715
all 15716
imp 15717 89
imp 15701 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 3078 322
imp 10224 15726
all 15727
all 15728
imp 15729 89
imp 14522 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
= 477 3144
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 3142 15743
imp 15744 89
imp 15745 322
imp 3136 15746
all 15747
all 15748
imp 15749 89
imp 2600 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
all 15758
all 15759
spec 3167 5 4453
spec 15760 1 15761
spec 3165 276 15762
spec 15738 1381 15763
* 934 412
s 15765
+ 15766 1
= 15767 4478
imp 15768 89
all 15769
imp 15770 89
+ 4483 15765
= 17 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15771 15777
imp 15778 89
imp 15779 89
imp 14510 15780
imp 15781 89
imp 15782 89
imp 387 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 14576 11374
all 15792
all 15793
* 405 477
s 15795
+ 15796 1
= 15797 5279
imp 15798 89
all 15799
imp 15800 89
+ 5284 15795
= 17 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15801 15807
imp 15808 89
imp 15809 89
imp 15794 15810
imp 15811 89
imp 15812 89
imp 387 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
= 127 380
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 378 15826
imp 15827 89
= 255 3663
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 3662 15833
imp 15834 89
imp 15001 15835
imp 10224 15836
all 15837
all 15838
= 127 15772
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15771 15844
imp 15845 89
imp 15846 89
imp 15839 15847
imp 15848 89
imp 15849 89
imp 15828 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
spec 15819 5 4453
spec 15853 1 4453
= 372 15463
imp 15858 89
all 15859
imp 15860 89
+ 15468 51
= 142 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15861 15867
imp 15868 89
= 558 935
imp 15870 89
all 15871
imp 15872 89
= 558 3944
imp 15874 89
all 15875
imp 15876 89
* 51 142
s 15878
= 7 15879
imp 15880 89
all 15881
imp 15882 89
* 1 15879
+ 15884 5
= 255 15885
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 15883 15890
imp 15891 89
imp 15892 15459
imp 15877 15893
spec 15716 0 4453
spec 15894 51 15895
spec 1280 255 4453
mp 15873 15896 15897
mp 15869 15898 4453
mp 387 4453 15899
= 5 405
imp 15901 89
* 2878 255
s 15903
= 3382 15904
imp 15905 89
all 15906
imp 15907 89
* 1 15904
+ 15909 3380
= 934 15910
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
imp 15908 15915
imp 15916 89
+ 2878 1
= 15918 4492
imp 15919 89
all 15920
imp 15921 89
= 2409 5190
imp 15923 89
all 15924
imp 15925 89
* 424 934
s 15927
= 7 15928
imp 15929 89
all 15930
imp 15931 89
* 1 15928
+ 15933 5
= 405 15934
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
imp 15932 15939
imp 15940 89
= 7 426
imp 15942 89
all 15943
imp 15944 89
+ 431 5
= 255 15946
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 15945 15951
imp 15952 89
imp 15941 15953
imp 15926 15954
* 1 412
imp 3151 2582
imp 14576 15957
all 15958
spec 15959 6 4453
spec 15955 15956 15960
= 2409 6
imp 15962 89
all 15963
imp 15964 89
imp 15169 15965
spec 190 6 4453
spec 15966 405 15967
mp 3655 15968 4453
mp 15922 15961 15969
= 388 477
imp 15971 89
all 15972
imp 15973 89
* 276 934
s 15975
= 7 15976
imp 15977 89
all 15978
imp 15979 89
* 1 15976
+ 15981 5
= 405 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 15980 15987
imp 15988 89
= 3658 15928
imp 15990 89
all 15991
imp 15992 89
+ 15933 3656
= 405 15994
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15993 15999
imp 16000 89
imp 15989 16001
imp 15974 16002
* 2878 405
s 16004
= 11361 16005
imp 16006 89
all 16007
imp 16008 89
* 1 16005
+ 16010 11359
= 412 16011
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
imp 16009 16016
imp 16017 89
imp 3151 16018
imp 11497 16019
all 16020
spec 16021 5 4453
spec 16003 1 16022
mp 3655 16023 4453
all 15959
= 184 5614
imp 16026 89
all 16027
imp 16028 89
imp 16029 3184
all 16030
all 16031
= 388 5190
imp 16033 89
all 16034
imp 16035 89
imp 363 15989
imp 16036 16037
imp 16032 16038
= 184 5900
imp 16040 89
all 16041
imp 16042 89
* 183 477
s 16044
= 7 16045
imp 16046 89
all 16047
imp 16048 89
* 1 16045
+ 16050 5
= 487 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 16049 16056
imp 16057 89
imp 16058 3151
imp 16043 16059
all 16060
all 16061
imp 2582 3151
imp 14576 16063
imp 16062 16064
all 16065
imp 10239 3183
imp 1954 16067
all 16068
all 16069
imp 3078 3183
imp 1460 16071
imp 16070 16072
all 16073
all 16074
* 183 961
s 16076
= 7 16077
imp 16078 89
all 16079
imp 16080 89
* 1 16077
+ 16082 5
= 497 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16081 16088
imp 16089 89
= 487 3071
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 3069 16095
imp 16096 89
imp 16090 16097
imp 1954 16098
all 16099
all 16100
= 412 1441
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 1439 16106
imp 16107 89
imp 16108 16058
imp 1460 16109
imp 16101 16110
all 16111
all 16112
all 16113
* 183 497
s 16115
= 7 16116
imp 16117 89
all 16118
imp 16119 89
* 1 16116
+ 16121 5
= 1050 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16120 16127
imp 16128 89
imp 16129 3078
imp 1954 16130
all 16131
all 16132
imp 1448 10239
imp 1460 16134
imp 16133 16135
all 16136
all 16137
all 16138
all 16139
= 4032 3176
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 3174 16145
imp 16146 89
imp 16147 3078
imp 1954 16148
all 16149
all 16150
= 497 3071
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 3069 16156
imp 16157 89
imp 1448 16158
imp 1460 16159
imp 16151 16160
all 16161
all 16162
all 16163
all 16164
all 16165
spec 3196 255 4453
spec 16166 142 16167
spec 16140 127 16168
spec 16114 17 16169
spec 16075 3944 16170
spec 16066 5 16171
spec 16039 1 16172
mp 16025 16173 4453
mp 14379 16174 4453
mp 322 16175 4453
mp 2582 16024 16176
mp 15917 15970 16177
intro 16178
= 25 412
imp 16180 89
all 16181
imp 16182 89
imp 686 15169
imp 136 16184
spec 225 5 4453
spec 16185 405 16186
= 388 6
imp 16188 89
all 16189
imp 16190 89
imp 16191 136
spec 1809 5 4453
spec 16192 405 16193
mp 14379 16194 4453
mp 16183 16187 16195
mp 15902 16196 4453
mp 3655 16179 16197
mp 3394 4453 16198
intro 16199
* 17 487
s 16201
+ 16202 1
* 13869 142
s 16204
= 16203 16205
imp 16206 89
all 16207
imp 16208 89
* 1 16205
+ 16210 16201
= 255 16211
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 16209 16216
imp 16217 89
subst 621 5 405 4453 4869
* 5741 142
s 16220
= 3658 16221
imp 16222 89
all 16223
imp 16224 89
* 1 16221
+ 16226 3656
= 255 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 16225 16232
imp 16233 89
* 4492 127
s 16235
= 7 16236
imp 16237 89
all 16238
imp 16239 89
* 1 16236
+ 16241 5
= 142 16242
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 16240 16247
imp 16248 89
= 5740 16236
imp 16250 89
all 16251
imp 16252 89
+ 16241 405
= 142 16254
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 16253 16259
imp 16260 89
* 5190 142
s 16262
= 10214 16263
imp 16264 89
all 16265
imp 16266 89
* 1 16263
+ 16268 412
= 255 16269
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 16267 16274
imp 16275 89
= 7 16263
imp 16277 89
all 16278
imp 16279 89
+ 16268 5
= 255 16281
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 16280 16286
imp 16287 89
imp 16288 13273
imp 16276 16289
* 5337 255
s 16291
= 184 16292
imp 16293 89
all 16294
imp 16295 89
* 1 16292
+ 16297 17
= 934 16298
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 16296 16303
imp 16304 89
= 7 16292
imp 16306 89
all 16307
imp 16308 89
+ 16297 5
= 934 16310
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
imp 16309 16315
imp 16316 89
imp 16317 119
imp 16305 16318
all 16319
= 184 15976
imp 16321 89
all 16322
imp 16323 89
+ 15981 17
= 405 16325
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16324 16330
imp 16331 89
imp 15989 119
imp 16332 16333
all 16334
all 16335
= 412 344
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 342 16341
imp 16342 89
= 412 356
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 355 16348
imp 16349 89
imp 16350 119
imp 16343 16351
all 16352
all 16353
all 16354
spec 369 127 4453
spec 16355 17 16356
spec 16336 405 16357
spec 16320 934 16358
spec 16290 1 16359
* 4492 255
s 16361
= 5740 16362
imp 16363 89
all 16364
imp 16365 89
* 1 16362
+ 16367 405
= 934 16368
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
imp 16366 16373
imp 16374 89
= 7151 5190
imp 16376 89
all 16377
imp 16378 89
* 5190 934
s 16380
= 7 16381
imp 16382 89
all 16383
imp 16384 89
* 1 16381
+ 16386 5
= 405 16387
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
imp 16385 16392
imp 16393 89
imp 16394 16288
imp 16379 16395
spec 15959 405 4453
spec 16396 934 16397
spec 107 3944 4453
mp 10218 16398 16399
mp 16375 16400 4453
mp 16261 16360 16401
= 184 3004
imp 16403 89
all 16404
imp 16405 89
* 1 3004
+ 16407 17
= 255 16408
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 16406 16413
imp 16414 89
subst 16415 5 405 4453 4453
mp 16249 16402 16416
subst 16234 934 1 16417 4453
subst 16218 405 5 16219 16418
mp 3394 4453 16419
intro 16420
mp 15902 16200 16421
intro 16422
dne 16423
intro 16424
intro 16425
gen 16426
gen 16427
mp 14483 4453 16428
mp 15701 16429 4453
intro 16430
mp 15704 15900 16431
intro 16432
mp 15707 15857 16433
intro 16434
mp 15855 15856 16435
intro 16436
intro 16437
mp 15717 4453 4453
intro 16439
intro 16440
mp 15719 4453 16441
intro 16442
dne 16443
mp 15717 16438 16444
intro 16445
mp 15701 4453 4453
intro 16447
intro 16448
mp 15719 4453 16449
intro 16450
dne 16451
mp 15701 16446 16452
intro 16453
mp 15720 16454 4453
mp 15821 4453 16455
intro 16456
gen 16457
mp 15722 4453 16458
intro 16459
dne 16460
mp 15791 4453 16461
intro 16462
gen 16463
mp 15725 15764 16464
intro 16465
dne 16466
intro 16467
mp 2600 4453 4453
intro 16469
intro 16470
mp 3218 4453 16471
intro 16472
dne 16473
mp 2600 16468 16474
intro 16475
mp 3216 4453 4453
intro 16477
intro 16478
mp 3218 4453 16479
intro 16480
dne 16481
mp 3216 16476 16482
intro 16483
mp 3219 4453 4453
intro 16485
intro 16486
mp 3221 4453 16487
intro 16488
dne 16489
mp 3219 16484 16490
intro 16491
mp 3221 4453 15411
intro 16493
dne 16494
mp 387 16492 16495
intro 16496
mp 3222 16497 4453
mp 15713 4453 16498
intro 16499
gen 16500
mp 3224 4453 16501
intro 16502
dne 16503
mp 15687 4453 16504
intro 16505
gen 16506
mp 3227 4453 16507
intro 16508
dne 16509
intro 16510
gen 16511
gen 16512
gen 16513
mp 3266 15661 16514
intro 16515
imp 421 89
all 16517
imp 3183 89
all 16519
imp 16520 89
= 487 315
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 313 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
all 16531
spec 2946 934 4453
spec 16532 255 16533
spec 16521 5 16534
= 184 407
imp 16536 89
all 16537
imp 16538 89
+ 413 17
= 412 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16539 16545
imp 16546 89
* 253 934
s 16548
= 184 16549
imp 16550 89
all 16551
imp 16552 89
* 1 16549
+ 16554 17
= 405 16555
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
imp 16553 16560
imp 16561 89
= 7 16549
imp 16563 89
all 16564
imp 16565 89
+ 16554 5
= 405 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16566 16572
imp 16573 89
imp 16574 119
imp 16562 16575
* 256 405
s 16577
= 184 16578
imp 16579 89
all 16580
imp 16581 89
* 1 16578
+ 16583 17
= 412 16584
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 16582 16589
imp 16590 89
= 7 16578
imp 16592 89
all 16593
imp 16594 89
+ 16583 5
= 412 16596
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 16595 16601
imp 16602 89
imp 16603 119
imp 16591 16604
all 16605
= 184 895
imp 16607 89
all 16608
imp 16609 89
+ 900 17
= 477 16611
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 16610 16616
imp 16617 89
imp 908 119
imp 16618 16619
all 16620
all 16621
= 487 344
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 342 16627
imp 16628 89
= 487 356
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 355 16634
imp 16635 89
imp 16636 119
imp 16629 16637
all 16638
all 16639
all 16640
spec 369 255 4453
spec 16641 142 16642
spec 16622 17 16643
spec 16606 1 16644
spec 16576 5 16645
= 388 142
imp 16647 89
all 16648
imp 16649 89
= 254 255
imp 16651 89
all 16652
imp 16653 89
imp 486 16574
imp 16654 16655
imp 3136 16059
all 16657
spec 16658 17 4453
spec 16656 1 16659
mp 16650 16660 4453
mp 421 16661 4453
mp 15120 16646 16662
mp 15299 16663 4453
subst 486 1 5 16664 4453
mp 16547 4453 16665
intro 16666
gen 16667
mp 16518 16535 16668
intro 16669
dne 16670
intro 16671
intro 16672
intro 16673
gen 16674
gen 16675
gen 16676
gen 16677
gen 16678
gen 16679
gen 16680
mp 3197 16516 16681
intro 16682
imp 2966 587
imp 562 16684
all 16685
+ 255 17
+ 16687 1
= 16688 5
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
imp 16686 16693
imp 16694 89
imp 16695 89
imp 562 16696
imp 16697 89
imp 16698 89
all 16699
+ 934 127
+ 16701 1
= 16702 5
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
imp 2925 16707
imp 16708 89
imp 16709 89
imp 562 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
spec 2935 128 4453
spec 16715 5 16716
imp 3183 322
imp 3321 16718
all 16719
all 16720
imp 16721 89
imp 3410 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 3151 3118
imp 3136 16731
all 16732
all 16733
imp 16734 89
all 16735
+ 255 1
= 16737 5
imp 16738 89
all 16739
imp 16740 89
= 8 255
imp 16742 89
all 16743
imp 16744 89
imp 16745 587
imp 562 16746
all 16747
+ 934 1
= 16749 5
imp 16750 89
all 16751
imp 16752 89
imp 3183 3118
imp 3321 16754
all 16755
all 16756
imp 16757 89
all 16758
imp 16759 89
imp 16753 16760
imp 16748 16761
imp 562 16762
= 12832 5
imp 16764 89
all 16765
imp 16766 89
imp 16058 3118
imp 1954 16768
all 16769
all 16770
imp 16771 89
all 16772
imp 16773 89
imp 16767 16774
imp 2925 16775
imp 562 16776
all 16777
= 961 3071
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 3069 16783
imp 16784 89
imp 16785 3118
imp 1954 16786
all 16787
all 16788
imp 16789 89
all 16790
imp 16791 89
imp 13041 16792
imp 2925 16793
imp 562 16794
all 16795
all 16796
spec 3131 142 4453
spec 16797 127 16798
spec 16778 17 16799
spec 16763 1 16800
mp 562 16801 4453
mp 16686 16802 4453
= 16737 16687
imp 16804 89
all 16805
imp 16806 89
= 16749 16701
imp 16808 89
all 16809
imp 16810 89
imp 16706 16753
imp 16811 16812
= 12832 17
imp 16814 89
all 16815
imp 16816 89
imp 123 16767
imp 16817 16818
all 16819
+ 142 5
spec 140 142 4453
spec 16820 16821 16822
spec 16813 1 16823
= 16821 16821
spec 16805 5 4453
refl 16821
law 16827
mp 16825 16826 16828
intro 16829
mp 16807 16824 16830
mp 16692 16831 4453
mp 16741 16803 16832
= 4004 937
imp 16834 89
all 16835
imp 16836 89
+ 942 255
= 17 16838
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 16837 16843
imp 16844 89
imp 16058 322
imp 3655 16846
all 16847
all 16848
imp 16849 89
imp 16845 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
* 256 127
s 16859
= 254 16860
imp 16861 89
all 16862
imp 16863 89
* 1 16860
+ 16865 142
= 5 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16864 16871
imp 16872 89
= 142 2575
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 2573 16878
imp 16879 89
= 127 2575
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 2573 16885
imp 16886 89
imp 16880 16887
imp 3321 16888
all 16889
all 16890
imp 16891 89
imp 16873 16892
imp 16893 89
imp 16894 89
all 16895
imp 16745 620
imp 562 16897
all 16898
= 8 934
imp 16900 89
all 16901
imp 16902 89
imp 16903 2634
imp 562 16904
all 16905
* 935 142
s 16907
= 184 16908
imp 16909 89
all 16910
imp 16911 89
* 1 16908
+ 16913 17
= 5 16914
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 16912 16919
imp 16920 89
= 255 3071
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 3069 16926
imp 16927 89
imp 16928 3085
imp 3655 16929
all 16930
all 16931
imp 16932 89
imp 16921 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 2922 16938
imp 16906 16939
imp 702 16940
imp 2922 1569
imp 562 16942
all 16943
= 5 15292
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
imp 15291 16949
imp 16950 89
= 934 3144
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
imp 3142 16956
imp 16957 89
= 127 3144
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 3142 16963
imp 16964 89
imp 16958 16965
imp 1954 16966
all 16967
all 16968
imp 16969 89
imp 16951 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 2966 16975
imp 16944 16976
imp 2696 16977
all 16978
spec 3101 1 4453
spec 3100 5 16980
spec 16979 127 16981
spec 16941 17 16982
mp 1307 16983 4453
mp 16899 16984 4453
= 16702 17
imp 16986 89
all 16987
imp 16988 89
= 128 16701
imp 16990 89
all 16991
imp 16992 89
+ 405 142
= 143 16994
imp 16995 89
all 16996
imp 16997 89
+ 16994 1
= 16999 5
imp 17000 89
all 17001
imp 17002 89
imp 17003 3111
imp 16998 17004
= 16737 17
imp 17006 89
all 17007
imp 17008 89
imp 123 16741
imp 17009 17010
all 17011
spec 140 17 4453
spec 17012 16687 17013
spec 17005 5 17014
+ 17 255
= 17016 16687
spec 16991 255 4453
spec 13004 255 13005
mp 17017 17018 17019
intro 17020
mp 16993 17015 17021
mp 16989 17022 4453
mp 132 16985 17023
imp 10239 322
imp 11358 17025
all 17026
all 17027
imp 17028 89
imp 3959 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
spec 17035 1 4453
imp 3183 16887
imp 3321 17039
all 17040
all 17041
imp 17042 89
imp 16873 17043
imp 17044 89
spec 16853 17 4453
mp 16873 4453 4453
= 255 15982
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
imp 15980 17052
imp 17053 89
= 142 15982
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 15980 17059
imp 17060 89
imp 17054 17061
imp 15165 17062
= 255 3144
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
imp 3142 17068
imp 17069 89
imp 16958 17070
imp 11358 17071
all 17072
spec 17073 5 4453
spec 17063 1 17074
mp 3321 17075 4453
* 276 477
s 17077
= 7 17078
imp 17079 89
all 17080
imp 17081 89
* 1 17078
+ 17083 5
= 487 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17082 17089
imp 17090 89
imp 17091 17054
imp 15165 17092
imp 10239 16958
imp 11358 17094
all 17095
spec 17096 5 4453
spec 17093 1 17097
mp 3321 17098 4453
mp 3183 17099 4453
mp 16880 17076 17100
intro 17101
intro 17102
gen 17103
gen 17104
mp 17042 17047 17105
intro 17106
mp 17045 17046 17107
intro 17108
mp 16855 17038 17109
intro 17110
intro 17111
mp 16891 4453 4453
intro 17113
intro 17114
mp 16893 4453 17115
intro 17116
dne 17117
mp 16891 17112 17118
intro 17119
intro 17047
intro 17121
mp 16893 4453 17122
intro 17123
dne 17124
mp 16873 17120 17125
intro 17126
mp 16894 17127 4453
mp 17037 4453 17128
intro 17129
gen 17130
mp 16896 17024 17131
intro 17132
dne 17133
mp 16858 4453 17134
intro 17135
gen 17136
mp 16736 16833 17137
intro 17138
dne 17139
intro 17140
mp 16692 4453 4453
intro 17142
intro 17143
mp 16694 4453 17144
intro 17145
dne 17146
mp 16692 17141 17147
intro 17148
mp 16686 4453 4453
intro 17150
intro 17151
mp 16694 4453 17152
intro 17153
dne 17154
mp 16686 17149 17155
intro 17156
mp 16695 4453 4453
intro 17158
intro 17159
mp 16697 4453 17160
intro 17161
dne 17162
mp 16695 17157 17163
intro 17164
mp 562 4453 4453
intro 17166
intro 17167
mp 16697 4453 17168
intro 17169
dne 17170
mp 562 17165 17171
intro 17172
mp 16698 17173 4453
mp 16730 4453 17174
intro 17175
gen 17176
mp 16700 16717 17177
intro 17178
dne 17179
gen 17180
gen 17181
gen 17182
gen 17183
mp 3168 16683 17184
intro 17185
imp 3151 16887
imp 2567 17187
all 17188
all 17189
imp 17190 89
all 17191
imp 17192 89
imp 2922 17193
all 17194
= 25 17
imp 17196 89
all 17197
imp 17198 89
spec 17194 5 4453
spec 107 5 4453
mp 17199 17200 17201
intro 17202
= 184 253
imp 17204 89
all 17205
imp 17206 89
imp 17207 17187
all 17208
all 17209
imp 17210 89
all 17211
imp 17212 89
imp 742 17213
imp 17194 17214
all 17215
= 2 17
imp 17217 89
all 17218
imp 17219 89
imp 2874 3119
all 17221
all 17222
imp 17223 89
all 17224
imp 17225 89
imp 17220 17226
ind 17194
= 0 315
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
imp 313 17233
imp 17234 89
imp 2582 17235
imp 2874 17236
all 17237
all 17238
spec 17224 0 4453
= 184 17
imp 17241 89
all 17242
imp 17243 89
spec 196 5 4453
= 388 0
imp 17246 89
all 17247
imp 17248 89
imp 112 15169
imp 17249 17250
spec 15178 0 15179
spec 17251 5 17252
mp 2874 17253 4453
spec 112 5 4453
mp 17220 17254 17255
mp 17244 17245 17256
intro 17257
dne 17258
intro 17259
intro 17260
gen 17261
gen 17262
mp 17239 17240 17263
intro 17264
intro 17265
mp 17227 17228 17266
mp 2922 4453 4453
= 184 256
imp 17269 89
all 17270
imp 17271 89
imp 3183 3085
imp 17272 17273
all 17274
all 17275
imp 17276 89
all 17277
imp 17278 89
imp 15989 89
all 17280
imp 3151 89
all 17282
imp 17283 89
= 477 315
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
imp 313 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
all 17294
spec 2946 255 4453
spec 17295 142 17296
spec 17284 5 17297
imp 16058 16965
imp 3232 17299
all 17300
all 17301
imp 17302 89
all 17303
imp 17304 89
= 184 997
imp 17306 89
all 17307
imp 17308 89
+ 1002 17
= 5 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 17309 17315
imp 17316 89
imp 17070 16965
imp 3136 17318
all 17319
all 17320
imp 17321 89
imp 17317 17322
imp 17323 89
imp 17324 89
all 17325
imp 16745 1554
imp 562 17327
all 17328
= 184 1178
imp 17330 89
all 17331
imp 17332 89
+ 1183 17
= 5 17334
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17333 17339
imp 17340 89
= 934 3176
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
imp 3174 17346
imp 17347 89
= 127 3176
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
imp 3174 17353
imp 17354 89
imp 17348 17355
imp 3321 17356
all 17357
all 17358
imp 17359 89
imp 17341 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 16745 17365
imp 17329 17366
imp 1950 17367
= 558 934
imp 17369 89
all 17370
imp 17371 89
imp 2922 3833
imp 562 17373
all 17374
= 5 16540
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 16539 17380
imp 17381 89
= 405 16051
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 16049 17387
imp 17388 89
= 127 16051
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
imp 16049 17394
imp 17395 89
imp 17389 17396
imp 1954 17397
all 17398
all 17399
imp 17400 89
imp 17382 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 16903 17406
imp 17375 17407
imp 17372 17408
all 17409
= 412 3071
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 3069 17415
imp 17416 89
imp 17417 3085
imp 1954 17418
all 17419
all 17420
imp 17421 89
imp 3063 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 2922 17427
imp 3056 17428
imp 702 17429
all 17430
all 17431
spec 3101 5 4453
spec 17432 127 17433
spec 17410 17 17434
spec 17368 1 17435
mp 2696 17436 4453
= 8 405
imp 17438 89
all 17439
imp 17440 89
imp 17441 1554
imp 562 17442
spec 17443 1 4453
mp 562 17444 4453
= 143 934
imp 17446 89
all 17447
imp 17448 89
= 25 255
imp 17450 89
all 17451
imp 17452 89
imp 16741 123
imp 17453 17454
spec 140 1 4453
spec 139 127 17456
spec 17455 255 17457
mp 2966 17458 4453
mp 17449 17459 4453
mp 16903 17445 17460
intro 17461
intro 17462
gen 17463
mp 2969 17437 17464
= 12832 142
imp 17466 89
all 17467
imp 17468 89
imp 13041 123
imp 16183 17470
spec 139 934 17456
spec 17471 127 17472
* 253 405
s 17474
= 7 17475
imp 17476 89
all 17477
imp 17478 89
* 1 17475
+ 17480 5
= 412 17481
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 17479 17486
imp 17487 89
= 8 412
imp 17489 89
all 17490
imp 17491 89
imp 17488 17492
= 8 477
imp 17494 89
all 17495
imp 17496 89
imp 3183 17497
all 17498
= 8 487
imp 17500 89
all 17501
imp 17502 89
imp 16528 17503
all 17504
all 17505
spec 3106 934 4453
spec 17506 255 17507
spec 17499 17 17508
spec 17493 1 17509
mp 15989 17510 4453
mp 17441 17473 17511
mp 17469 17512 4453
mp 2966 17465 17513
imp 10239 17355
imp 4472 17515
all 17516
all 17517
imp 17518 89
all 17519
imp 17520 89
spec 17519 1 4453
= 5 255
imp 17523 89
= 934 901
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
imp 899 17529
imp 17530 89
= 142 901
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 899 17536
imp 17537 89
imp 17531 17538
imp 13315 17539
= 255 16051
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
imp 16049 17545
imp 17546 89
imp 17389 17547
imp 3655 17548
all 17549
spec 17550 5 4453
spec 17540 1 17551
mp 3136 17552 4453
imp 970 17531
imp 13315 17554
imp 16090 17389
imp 3655 17556
all 17557
spec 17558 5 4453
spec 17555 1 17559
mp 3136 17560 4453
mp 16058 17561 4453
mp 17070 17553 17562
intro 17563
= 25 934
imp 17565 89
all 17566
imp 17567 89
spec 16185 255 16186
spec 16192 255 16193
mp 3232 17570 4453
mp 17568 17569 17571
mp 17524 17572 4453
mp 3136 17564 17573
mp 16965 4453 17574
intro 17575
* 6 412
s 17577
= 184 17578
imp 17579 89
all 17580
imp 17581 89
* 1 17578
+ 17583 17
= 142 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 17582 17589
imp 17590 89
subst 621 5 255 4453 4869
* 935 477
s 17593
= 7 17594
imp 17595 89
all 17596
imp 17597 89
* 1 17594
+ 17599 5
= 487 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 17598 17605
imp 17606 89
= 142 5257
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 5255 17612
imp 17613 89
= 254 17594
imp 17615 89
all 17616
imp 17617 89
+ 17599 142
= 487 17619
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 17618 17624
imp 17625 89
* 3944 487
s 17627
= 4004 17628
imp 17629 89
all 17630
imp 17631 89
* 1 17628
+ 17633 255
= 961 17634
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 17632 17639
imp 17640 89
= 7 17628
imp 17642 89
all 17643
imp 17644 89
+ 17633 5
= 961 17646
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
imp 17645 17651
imp 17652 89
imp 17653 15255
imp 17641 17654
* 4492 961
s 17656
= 184 17657
imp 17658 89
all 17659
imp 17660 89
* 1 17657
+ 17662 17
= 497 17663
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
imp 17661 17668
imp 17669 89
= 7 17657
imp 17671 89
all 17672
imp 17673 89
+ 17662 5
= 497 17675
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
imp 17674 17680
imp 17681 89
imp 17682 119
imp 17670 17683
all 17684
= 184 5298
imp 17686 89
all 17687
imp 17688 89
+ 5303 17
= 1050 17690
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
imp 17689 17695
imp 17696 89
imp 5311 119
imp 17697 17698
all 17699
all 17700
= 4032 344
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 342 17706
imp 17707 89
= 4032 356
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 355 17713
imp 17714 89
imp 17715 119
imp 17708 17716
all 17717
all 17718
all 17719
spec 369 477 4453
spec 17720 412 17721
spec 17701 255 17722
spec 17685 127 17723
spec 17655 1 17724
mp 17626 17725 4453
mp 17607 17726 4453
subst 17614 127 1 17727 4453
intro 17728
* 6 487
s 17730
= 184 17731
imp 17732 89
all 17733
imp 17734 89
* 1 17731
+ 17736 17
= 961 17737
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
imp 17735 17742
imp 17743 89
refl 255
law 17745
subst 2191 255 5 17592 17746
subst 17744 5 255 17747 4453
mp 17607 17729 17748
subst 17591 255 5 17592 17749
mp 16965 4453 17750
intro 17751
mp 17524 17576 17752
intro 17753
dne 17754
intro 17755
intro 17756
gen 17757
gen 17758
mp 17302 17522 17759
intro 17760
intro 17761
mp 17321 4453 4453
intro 17763
intro 17764
mp 17323 4453 17765
intro 17766
dne 17767
mp 17321 17762 17768
intro 17769
mp 17317 4453 4453
intro 17771
intro 17772
mp 17323 4453 17773
intro 17774
dne 17775
mp 17317 17770 17776
intro 17777
mp 17324 17778 4453
mp 17521 4453 17779
intro 17780
gen 17781
mp 17326 17514 17782
intro 17783
dne 17784
mp 17305 4453 17785
intro 17786
gen 17787
mp 17281 17298 17788
intro 17789
dne 17790
mp 17279 4453 17791
intro 17792
gen 17793
mp 17192 17268 17794
intro 17795
dne 17796
intro 17797
= 25 183
imp 17799 89
all 17800
imp 17801 89
imp 201 123
imp 17802 17803
spec 139 208 17456
spec 17804 17 17805
spec 117 1 4453
mp 117 17806 17807
mp 742 17808 4453
mp 2922 17798 17809
intro 17810
intro 17811
gen 17812
mp 17216 17267 17813
mp 17195 17203 17814
intro 17815
intro 17816
intro 17817
gen 17818
gen 17819
gen 17820
gen 17821
mp 3132 17186 17822
intro 17823
mp 319 4453 4453
intro 17825
intro 17826
mp 321 4453 17827
intro 17828
dne 17829
+ 5 314
= 17831 142
spec 17451 314 4453
* 5 338
+ 17 17834
= 17835 1
refl 142
law 17837
subst 1555 142 315 4453 17838
= 25 42
spec 15 5 4453
spec 17840 314 17841
subst 17836 315 142 17839 17842
mp 17832 17833 17843
intro 17844
mp 17453 4453 17845
intro 17846
gen 17847
mp 318 17830 17848
intro 17849
dne 17850
intro 17851
gen 17852
gen 17853
gen 17854
gen 17855
mp 3107 17824 17856
intro 17857
* 6 255
s 17859
* 17860 1
* 997 17
s 17862
= 17861 17863
imp 17864 89
all 17865
imp 17866 89
imp 706 17867
all 17868
imp 17869 89
all 17870
imp 219 1569
imp 562 17872
all 17873
* 6 934
s 17875
* 17876 1
* 15976 17
s 17878
= 17877 17879
imp 17880 89
all 17881
imp 17882 89
imp 742 17883
all 17884
imp 17885 89
all 17886
imp 17887 89
imp 17874 17888
imp 2696 17889
spec 3019 17 4453
spec 17890 5 17891
mp 702 17892 4453
mp 3056 17893 4453
= 388 997
imp 17895 89
all 17896
imp 17897 89
+ 1002 127
= 5 17899
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 17898 17904
imp 17905 89
imp 3151 16965
imp 3136 17907
all 17908
all 17909
imp 17910 89
imp 17906 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
* 338 5
s 17917
* 337 255
+ 17919 17
* 17918 17920
+ 255 17921
= 17922 344
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
imp 342 17927
imp 17928 89
* 1178 127
s 17930
* 1177 405
+ 17932 142
* 17931 17933
+ 405 17934
= 17935 3071
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 3069 17940
imp 17941 89
imp 3078 17942
imp 1954 17943
all 17944
all 17945
imp 17946 89
imp 17929 17947
imp 17948 89
s 323
* 308 142
+ 17951 5
* 17950 17952
+ 142 17953
spec 17914 17954 4453
= 25 337
imp 17956 89
all 17957
imp 17958 89
imp 136 16191
spec 190 5 4453
spec 17960 308 17961
= 143 337
imp 17963 89
all 17964
imp 17965 89
= 25 142
imp 17967 89
all 17968
imp 17969 89
= 128 255
imp 17971 89
all 17972
imp 17973 89
imp 16741 136
imp 17974 17975
= 143 17
imp 17977 89
all 17978
imp 17979 89
imp 123 3111
imp 17980 17981
all 17982
spec 140 5 4453
spec 17983 127 17984
spec 17976 308 17985
mp 17970 17986 4453
+ 15878 1
= 17988 337
imp 17989 89
all 17990
imp 17991 89
= 143 15878
imp 17993 89
all 17994
imp 17995 89
= 16737 13485
imp 17997 89
all 17998
imp 17999 89
+ 13485 1
= 18001 5
imp 18002 89
all 18003
imp 18004 89
imp 18005 16741
imp 18000 18006
= 16749 17
imp 18008 89
all 18009
imp 18010 89
imp 123 16753
imp 18011 18012
all 18013
spec 140 127 4453
spec 18014 15462 18015
spec 18007 308 18016
= 127 15462
imp 15255 16741
spec 125 127 4453
spec 18019 15462 18020
= 1 15878
spec 56 127 4453
refl 15462
law 18024
subst 18022 15462 127 18023 18025
mp 18018 18021 18026
mp 17996 18017 18027
= 143 142
imp 18029 89
all 18030
imp 18031 89
= 558 276
imp 18033 89
all 18034
imp 18035 89
= 558 253
imp 18037 89
all 18038
imp 18039 89
= 18001 261
imp 18041 89
all 18042
imp 18043 89
imp 16741 18044
imp 18040 18045
= 558 256
imp 18047 89
all 18048
imp 18049 89
+ 10773 1
= 18051 3341
imp 18052 89
all 18053
imp 18054 89
imp 123 18055
imp 18050 18056
all 18057
= 18051 163
imp 18059 89
all 18060
imp 18061 89
imp 123 18062
imp 702 18063
all 18064
all 18065
spec 172 51 4453
spec 18066 183 18067
spec 18058 127 18068
spec 18046 127 18069
spec 1280 17 4453
mp 18036 18070 18071
spec 107 127 4453
mp 18032 18072 18073
mp 17992 18028 18074
mp 17966 17987 18075
mp 17959 17962 18076
mp 342 4453 18077
* 1 17952
+ 18079 142
* 18080 309
+ 18081 5
= 17954 18082
spec 17924 18080 4453
s 3034
* 18085 17920
+ 255 18086
* 1 17920
+ 18088 255
* 18089 338
+ 18090 17
= 18087 18091
* 997 1
s 18093
* 996 934
+ 18095 5
* 18094 18096
+ 934 18097
* 1 18096
+ 18099 934
* 18100 997
+ 18101 5
= 18098 18102
all 18103
* 1178 1
s 18105
* 1177 17
+ 18107 5
* 18106 18108
+ 17 18109
* 1 18108
+ 18111 17
* 18112 1178
+ 18113 5
= 18110 18114
all 18115
all 18116
spec 3032 308 4453
spec 18117 142 18118
spec 18104 5 18119
spec 18092 1 18120
mp 18083 18084 18121
intro 18122
mp 17926 18078 18123
intro 18124
mp 17929 4453 18125
* 3065 1
= 18127 17934
imp 18128 89
all 18129
imp 18130 89
* 407 1
= 18132 5
imp 18133 89
all 18134
imp 18135 89
+ 412 5
= 18137 16540
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 16539 18142
imp 18143 89
imp 18136 18144
imp 16547 18145
+ 18095 127
* 17863 18147
= 184 472
imp 18149 89
all 18150
imp 18151 89
+ 478 17
= 477 18153
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
imp 18152 18158
imp 18159 89
* 472 1
= 18161 5
imp 18162 89
all 18163
imp 18164 89
+ 477 5
= 18166 18153
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
imp 18152 18171
imp 18172 89
imp 18165 18173
imp 18160 18174
all 18175
= 184 17078
imp 18177 89
all 18178
imp 18179 89
+ 17083 17
= 487 18181
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
imp 18180 18186
imp 18187 89
* 17078 1
= 18189 5
imp 18190 89
all 18191
imp 18192 89
+ 487 5
= 18194 18181
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
imp 18180 18199
imp 18200 89
imp 18193 18201
imp 18188 18202
all 18203
all 18204
= 961 344
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 342 18210
imp 18211 89
+ 961 5
= 18213 344
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
imp 342 18218
imp 18219 89
imp 3038 18220
imp 18212 18221
all 18222
all 18223
all 18224
spec 3052 934 4453
spec 18225 255 18226
spec 18205 5 18227
spec 18176 1 18228
spec 18146 18148 18229
mp 3078 18230 4453
= 18127 17931
imp 18232 89
all 18233
imp 18234 89
* 935 405
s 18236
* 18237 142
s 18238
= 18132 18239
imp 18240 89
all 18241
imp 18242 89
* 18239 5
= 18132 18244
imp 18245 89
all 18246
imp 18247 89
imp 18243 18248
= 18161 17
imp 18250 89
all 18251
imp 18252 89
= 18161 69
imp 18254 89
all 18255
imp 18256 89
imp 18253 18257
all 18258
spec 2821 17860 4453
spec 18259 17863 18260
spec 18249 18147 18261
= 7 934
imp 18263 89
all 18264
imp 18265 89
* 6 405
s 18267
* 18268 1
= 18269 18239
imp 18270 89
all 18271
imp 18272 89
imp 18266 18273
spec 18274 5 4453
mp 1954 18275 4453
mp 18235 18262 18276
mp 18131 18231 18277
intro 18278
intro 18279
gen 18280
gen 18281
mp 17946 18126 18282
intro 18283
mp 17949 17955 18284
intro 18285
mp 17916 4453 18286
intro 18287
gen 18288
mp 17871 17894 18289
intro 18290
dne 18291
intro 18292
intro 18293
intro 18294
gen 18295
gen 18296
gen 18297
gen 18298
mp 3102 17858 18299
intro 18300
mp 342 4453 4453
intro 18302
intro 18303
mp 350 4453 18304
intro 18305
dne 18306
mp 342 4453 18307
mp 348 4453 4453
intro 18309
intro 18310
mp 350 4453 18311
intro 18312
dne 18313
+ 934 17
= 18315 17899
imp 18316 89
all 18317
imp 18318 89
= 18093 17
imp 18320 89
all 18321
+ 405 127
+ 1183 142
= 18323 18324
imp 18325 89
all 18326
imp 18327 89
* 8 997
+ 18329 127
= 18315 18330
spec 18326 8 4453
* 18 1178
+ 18333 142
= 13003 18334
* 5 997
+ 18336 127
subst 3618 934 18337 4453 12998
* 17 1178
+ 18339 142
+ 18340 1
= 18341 18334
* 1178 5
= 1 18343
refl 18093
law 18345
subst 18344 18093 17 4453 18346
subst 1771 17 18093 18347 4809
+ 18340 18343
= 18349 1
* 1 5605
* 5 5605
+ 2875 127
+ 18352 18353
+ 5 18354
+ 14369 18355
+ 18351 18356
+ 1 18357
= 1 18334
= 18334 1
+ 18352 2875
+ 5 18361
+ 14369 18362
+ 18351 18363
+ 1 18364
+ 18365 127
* 17 6392
+ 18367 7545
+ 17 18368
+ 3272 18369
+ 14605 18370
+ 5 18371
+ 18372 142
= 18373 1
+ 18364 127
+ 1 18375
+ 18371 142
+ 5 18377
= 18378 8
= 18377 1
+ 18363 127
+ 18351 18381
+ 18370 142
+ 14605 18383
+ 14605 1
= 18384 18385
= 18383 1
+ 18362 127
+ 14369 18388
+ 18369 142
+ 3272 18390
+ 3272 1
= 18391 18392
= 18390 1
+ 18361 127
+ 5 18395
+ 18368 142
+ 17 18397
= 18398 25
+ 18368 1
+ 7545 1
+ 18367 18401
= 18400 18402
* 127 6402
+ 18404 5
+ 18405 1
+ 18404 8
= 18406 18407
all 18408
spec 23 18352 4453
spec 18409 2875 18410
spec 18403 127 18411
refl 18396
law 18413
subst 18399 18395 18354 18412 18414
+ 18369 1
+ 17 18400
= 18416 18417
+ 127 8
= 174 18419
all 18420
spec 23 5 4453
spec 18421 18361 18422
spec 18418 127 18423
subst 18394 18396 18355 18415 18424
refl 18389
law 18426
subst 18393 18388 18355 18425 18427
+ 18370 1
+ 3272 18416
= 18429 18430
+ 14599 5
+ 18432 1
+ 14599 8
= 18433 18434
all 18435
spec 23 14369 4453
spec 18436 18362 18437
spec 18431 127 18438
subst 18387 18389 18356 18428 18439
refl 18382
law 18441
subst 18386 18381 18356 18440 18442
+ 18371 1
+ 14605 18429
= 18444 18445
* 17 6402
+ 18447 5
+ 18448 1
+ 18447 8
= 18449 18450
all 18451
spec 23 18351 4453
spec 18452 18363 18453
spec 18446 127 18454
subst 18380 18382 18357 18443 18455
refl 18376
law 18457
subst 18379 18375 18357 18456 18458
+ 18372 1
+ 5 18444
= 18460 18461
spec 23 1 4453
spec 22 18364 18463
spec 18462 127 18464
subst 18374 18376 18358 18459 18465
+ 1 142
= 18334 18467
= 18333 1
+ 5605 255
+ 51 18470
* 13 18471
+ 5 17
+ 6392 934
+ 51 18474
* 18473 18475
= 18476 1
+ 18351 14369
+ 1 18478
+ 18479 18362
+ 14605 3272
+ 5 18481
+ 18482 18369
= 18483 1
+ 18478 18362
+ 1 18485
+ 18481 18369
+ 5 18487
= 18488 8
+ 18481 1
+ 14605 18392
= 18490 18491
spec 18452 14369 18453
spec 18492 18362 18493
refl 18486
law 18495
subst 18489 18485 18364 18494 18496
+ 18482 1
+ 5 18490
= 18498 18499
spec 22 18478 18463
spec 18500 18362 18501
subst 18484 18486 18365 18497 18502
* 1 18471
* 5 18471
+ 18504 18505
* 5 18475
* 17 18475
+ 18507 18508
= 18509 1
+ 18479 18505
+ 18482 18508
= 18512 18498
= 18508 1
* 5 18470
+ 14036 18515
* 17 18474
+ 4871 18517
= 18518 1
+ 5 18515
+ 17 18517
= 18521 25
+ 6392 1
* 17 18523
+ 18367 70
= 18524 18525
* 127 8
+ 163 498
= 18527 18528
all 18529
spec 74 5 4453
spec 18530 5605 18531
spec 18526 255 18532
refl 18520
law 18534
subst 18522 18515 18361 18533 18535
+ 1 18517
= 18518 18537
spec 53 5 4453
refl 18516
law 18540
subst 18538 14036 5 18539 18541
subst 18519 18520 18362 18536 18542
* 17 558
+ 4871 70
= 18544 18545
spec 18530 51 18531
spec 18546 18470 18547
subst 18514 18516 18362 18543 18548
refl 18511
law 18550
subst 18513 18505 18362 18549 18551
+ 1 18508
= 18509 18553
= 18507 1
* 1 18470
+ 52 18556
* 5 18474
+ 14036 18558
= 18559 1
+ 1 18556
+ 5 18558
= 18562 8
* 5 18523
+ 14605 59
= 18564 18565
spec 73 5605 14046
spec 18566 255 18567
refl 18561
law 18569
subst 18563 18556 18478 18568 18570
+ 1 18558
= 18559 18572
refl 18557
law 18574
subst 18573 52 1 14039 18575
subst 18560 18561 18479 18571 18576
spec 14045 18470 14047
subst 18555 18557 18479 18577 18578
refl 18506
law 18580
subst 18554 18504 18479 18579 18581
subst 18510 18511 18480 18552 18582
* 18473 1
+ 59 70
= 18584 18585
spec 80 1 4453
spec 79 5 18587
spec 18586 18471 18588
subst 18477 18506 18480 18583 18589
subst 18477 18480 18365 18503 18590
* 13 997
* 18473 1178
= 18593 18584
= 1178 1
+ 18470 51
+ 18474 51
= 18597 1
+ 51 255
+ 5605 18599
+ 6392 558
+ 51 18523
= 18601 18602
+ 6402 8
+ 6402 1
+ 5 18605
= 18604 18606
all 18607
spec 34 5605 4453
spec 18608 51 18609
spec 18603 255 18610
+ 255 51
+ 5605 18612
+ 934 51
+ 6392 18614
= 18615 18523
+ 1 934
= 16749 18617
spec 15 255 4453
spec 18618 51 18619
refl 18613
law 18621
subst 18616 18612 18599 18620 18622
+ 18474 1
+ 6392 16749
= 18624 18625
+ 6402 5
+ 18627 1
= 18628 18604
all 18629
spec 23 5605 4453
spec 18630 255 18631
spec 18626 51 18632
subst 18598 18613 18600 18623 18633
subst 18598 18600 18471 18611 18634
s 18470
= 1 18597
+ 18470 0
s 18638
+ 18474 0
s 18640
= 18641 208
add0 18470
law 18643
refl 18639
law 18645
subst 18642 18638 18470 18644 18646
addS 18470 0
law 18648
subst 18598 18639 18636 18647 18649
refl 18596
law 18651
subst 18637 18596 18636 18650 18652
= 1178 208
= 1177 1
* 12875 255
* 18599 934
= 18657 1
+ 255 5605
spec 18618 5605 18619
+ 13485 5605
* 51 934
+ 18662 6392
+ 1 6392
= 18663 18664
spec 56 255 4453
refl 18661
law 18667
subst 18665 13485 255 18666 18668
* 18599 1
+ 55 1250
= 18670 18671
spec 10464 142 10465
spec 18672 255 18673
subst 18658 18661 18659 18669 18674
subst 18658 18659 18470 18660 18675
= 1177 14411
= 256 1
+ 142 51
+ 1 255
= 16737 18680
spec 15 142 4453
spec 18681 51 18682
= 1 18612
= 18612 1
+ 142 0
s 18686
+ 255 0
s 18688
= 18689 208
add0 142
law 18691
refl 18687
law 18693
subst 18690 18686 142 18692 18694
addS 142 0
law 18696
subst 18685 18687 253 18695 18697
refl 18679
law 18699
subst 18684 18679 253 18698 18700
subst 18678 18679 12875 18683 18701
refl 996
law 18703
subst 18677 253 12875 18702 18704
subst 18655 18656 18470 18676 18705
refl 997
law 18707
subst 18654 996 18470 18706 18708
subst 18595 18636 18596 18653 18709
subst 18595 18596 18471 18635 18710
refl 18592
law 18712
subst 18594 997 18471 18711 18713
= 18333 1183
spec 17840 1 17841
refl 18329
law 18717
subst 18715 8 13 18716 18718
subst 18469 18592 18472 18714 18719
subst 18469 18472 18365 18591 18720
refl 18330
law 18722
subst 18468 18329 18365 18721 18723
subst 18360 18366 18358 18466 18724
subst 18359 18330 18358 18725 18723
+ 18355 18479
+ 7545 142
+ 18367 18728
+ 17 18729
+ 18730 18482
= 18731 1
+ 14369 18354
+ 18351 18733
+ 1 18734
+ 5 18735
+ 3272 18729
+ 14605 18737
+ 5 18738
+ 17 18739
= 18740 1
+ 5 18734
+ 1 18742
+ 17 18738
+ 5 18744
= 18745 8
= 18744 1
+ 5 18733
+ 18351 18748
+ 17 18737
+ 14605 18750
= 18751 18385
+ 17 18392
+ 3272 25
= 18753 18754
+ 5 128
= 18419 18756
all 18757
spec 34 5 4453
spec 18758 14369 18759
spec 18755 18354 18760
refl 18749
law 18762
subst 18752 18748 18356 18761 18763
+ 17 18385
+ 14605 25
= 18765 18766
spec 18758 18351 18759
spec 18767 18733 18768
subst 18747 18749 18357 18764 18769
refl 18743
law 18771
subst 18746 18742 18357 18770 18772
spec 18758 1 18759
spec 32 18734 18774
subst 18741 18743 18358 18773 18775
+ 18354 18479
+ 5 18777
+ 18729 18482
+ 17 18779
= 18780 25
= 18779 1
+ 14369 18353
+ 18351 18783
+ 1 18784
+ 18352 18785
+ 3272 18728
+ 14605 18787
+ 5 18788
+ 18367 18789
= 18790 1
+ 18352 18784
+ 1 18792
+ 18367 18788
+ 5 18794
= 18795 8
= 18794 1
+ 18352 18783
+ 18351 18798
+ 18367 18787
+ 14605 18800
= 18801 18385
+ 18367 18392
+ 18367 1
+ 3272 18804
= 18803 18805
+ 18404 1
+ 5 18807
= 18407 18808
all 18809
spec 34 18352 4453
spec 18810 14369 18811
spec 18806 18353 18812
refl 18799
law 18814
subst 18802 18798 18733 18813 18815
+ 18367 18385
+ 14605 18804
= 18817 18818
spec 18810 18351 18811
spec 18819 18783 18820
subst 18797 18799 18734 18816 18821
refl 18793
law 18823
subst 18796 18792 18734 18822 18824
+ 18367 8
+ 5 18804
= 18826 18827
spec 18810 1 18811
spec 18828 18784 18829
subst 18791 18793 18735 18825 18830
+ 18353 18479
+ 18352 18832
+ 18728 18482
+ 18367 18834
= 18835 18804
= 18834 1
+ 14369 127
+ 18351 18838
+ 1 18839
+ 2875 18840
+ 3272 142
+ 14605 18842
+ 5 18843
+ 7545 18844
= 18845 1
+ 2875 18839
+ 1 18847
+ 7545 18843
+ 5 18849
= 18850 8
= 18849 1
+ 2875 18838
+ 18351 18853
+ 7545 18842
+ 14605 18855
= 18856 18385
+ 7545 18392
+ 3272 18401
= 18858 18859
+ 15615 8
+ 15615 1
+ 5 18862
= 18861 18863
all 18864
spec 34 2875 4453
spec 18865 14369 18866
spec 18860 127 18867
refl 18854
law 18869
subst 18857 18853 18783 18868 18870
+ 7545 18385
+ 14605 18401
= 18872 18873
spec 18865 18351 18866
spec 18874 18838 18875
subst 18852 18854 18784 18871 18876
refl 18848
law 18878
subst 18851 18847 18784 18877 18879
+ 7545 8
+ 5 18401
= 18881 18882
spec 18865 1 18866
spec 18883 18839 18884
subst 18846 18848 18785 18880 18885
+ 127 18479
+ 2875 18887
+ 142 18482
+ 7545 18889
= 18890 18401
= 18889 1
+ 127 18478
+ 1 18893
+ 142 18481
+ 5 18895
= 18896 8
= 18895 1
+ 127 14369
+ 18351 18899
+ 142 3272
+ 14605 18901
= 18902 18385
= 143 18467
spec 15 127 4453
spec 18904 14369 18905
refl 18900
law 18907
subst 18903 18899 18838 18906 18908
+ 142 18385
+ 14605 143
= 18910 18911
+ 255 8
+ 5 16737
= 18913 18914
all 18915
spec 34 127 4453
spec 18916 18351 18917
spec 18912 14369 18918
subst 18898 18900 18839 18909 18919
refl 18894
law 18921
subst 18897 18893 18839 18920 18922
+ 142 8
+ 5 143
= 18924 18925
spec 18916 1 18917
spec 18926 18478 18927
subst 18892 18894 18840 18923 18928
refl 18888
law 18930
subst 18891 18887 18840 18929 18931
+ 18728 1
+ 7545 143
= 18933 18934
+ 15615 5
+ 18936 1
= 18937 18861
all 18938
spec 23 2875 4453
spec 18939 127 18940
spec 18935 18479 18941
subst 18837 18888 18841 18932 18942
subst 18837 18841 18785 18886 18943
refl 18833
law 18945
subst 18836 18832 18785 18944 18946
+ 18729 1
+ 18367 18933
= 18948 18949
spec 18409 18353 18410
spec 18950 18479 18951
subst 18782 18833 18786 18947 18952
subst 18782 18786 18735 18831 18953
refl 18778
law 18955
subst 18781 18777 18735 18954 18956
+ 18730 1
+ 17 18948
= 18958 18959
spec 18421 18354 18422
spec 18960 18479 18961
subst 18732 18778 18736 18957 18962
subst 18732 18736 18358 18776 18963
+ 18355 18093
+ 18730 18343
= 18966 18958
= 18343 1
* 18471 1
* 18475 5
= 18970 1
* 18470 1
+ 55 18972
* 18474 5
+ 373 18974
= 18975 1
+ 1 18972
+ 5 18974
= 18978 8
= 18974 1
* 5605 1
+ 18981 1250
* 6392 5
+ 18983 1397
= 18984 1
+ 18351 1250
+ 14605 1397
= 18987 18385
= 1399 14411
spec 66 255 4453
spec 18989 1 18990
refl 18986
law 18992
subst 18988 1250 14369 18991 18993
+ 1 1397
= 18984 18995
= 18983 1
* 142 14369
* 255 3272
= 18999 1
* 6890 255
* 2875 1
* 5 1250
= 19002 19003
spec 85 142 6884
spec 19004 255 19005
* 636 255
* 1248 934
= 19008 14411
= 1250 14369
spec 66 142 4453
spec 19010 1 19011
refl 19007
law 19013
subst 19009 636 6890 19012 19014
= 1 19008
* 1397 1
* 934 59
= 19017 19018
all 19019
spec 86 142 4453
spec 19020 1 19021
spec 6963 255 19022
subst 19016 19007 18998 19023 19014
subst 19000 19007 19001 19015 19024
subst 19000 19001 18351 19006 19025
* 142 1250
* 255 1397
= 19028 1250
refl 19027
law 19030
subst 19029 1250 14369 18991 19031
* 6392 1
* 255 1399
= 19033 19034
spec 19020 255 19021
spec 19035 1 19036
subst 18997 19027 18998 19032 19037
subst 18997 18998 18351 19026 19038
refl 18982
law 19040
subst 18996 18981 18351 19039 19041
subst 18985 18986 18478 18994 19042
* 18474 1
+ 19033 1399
= 19044 19045
* 18627 1
* 6402 1
+ 19048 59
= 19047 19049
all 19050
spec 80 5605 4453
spec 19051 255 19052
spec 19046 1 19053
subst 18980 18982 18478 19043 19054
refl 18977
law 19056
subst 18979 18972 18478 19055 19057
+ 1 18974
= 18975 19059
refl 18973
law 19061
subst 19060 55 1 13901 19062
subst 18976 18977 18479 19058 19063
* 18475 1
+ 55 19044
= 19065 19066
spec 10464 18470 10465
spec 19067 1 19068
subst 18971 18973 18479 19064 19069
= 18343 64
subst 19071 997 18471 18711 18346
subst 18968 18969 18479 19070 19072
refl 18965
law 19074
subst 18967 18093 18479 19073 19075
+ 1 18343
= 18349 19077
= 18340 1
= 18340 18467
= 18339 1
= 18339 70
refl 18336
law 19083
subst 19082 997 18471 18711 19084
subst 19081 18505 18362 18549 19085
refl 18337
law 19087
subst 19080 18336 18362 19086 19088
subst 19079 18388 18355 18425 19089
+ 18337 18093
refl 19091
law 19092
subst 19078 18337 18355 19090 19093
subst 18350 18965 18727 19076 19094
subst 18350 18727 18358 18964 19095
subst 18350 18358 18330 18726 19096
subst 18342 18093 17 18348 19097
subst 18335 18337 934 18338 19098
mp 18331 18332 19099
intro 19100
mp 18328 4453 19101
intro 19102
gen 19103
mp 18322 4453 19104
intro 19105
dne 19106
mp 18319 4453 19107
intro 19108
gen 19109
mp 347 18314 19110
intro 19111
dne 19112
mp 3043 18308 19113
intro 19114
intro 19115
intro 19116
gen 19117
gen 19118
gen 19119
gen 19120
gen 19121
mp 3053 18301 19122
intro 19123
* 2587 670
+ 127 19125
= 19126 1
* 1 6869
* 17 13839
* 1 19129
+ 17 1383
+ 5 19131
+ 19130 19132
+ 6908 19133
+ 19128 19134
+ 64 19135
* 5 670
+ 19137 127
* 19138 253
+ 19139 17
= 1 19140
= 19140 1
+ 19130 19131
+ 6908 19143
+ 19128 19144
+ 64 19145
+ 19146 5
* 5 1381
* 127 12450
* 5 19149
+ 127 4707
+ 19150 19151
+ 6910 19152
+ 19148 19153
+ 6880 19154
+ 19155 17
= 19156 1
+ 19145 5
+ 64 19158
+ 19154 17
+ 6880 19160
+ 6880 1
= 19161 19162
= 19160 1
+ 19144 5
+ 19128 19165
+ 19153 17
+ 19148 19167
+ 19148 1
= 19168 19169
= 19167 1
+ 19143 5
+ 6908 19172
+ 19152 17
+ 6910 19174
+ 6910 1
= 19175 19176
= 19174 1
+ 19131 5
+ 19130 19179
+ 19151 17
+ 19150 19181
+ 19150 1
= 19182 19183
= 19181 1
+ 5 1383
+ 17 19186
+ 127 25
+ 17 128
= 19188 19189
all 18926
spec 34 17 4453
spec 19191 5 19192
spec 19190 1383 19193
+ 1383 5
+ 17 19195
+ 4707 17
+ 127 19197
= 19198 128
+ 4707 1
+ 1 4707
= 19200 19201
spec 15 1383 4453
spec 19202 5 19203
refl 19196
law 19205
subst 19199 19195 19186 19204 19206
+ 19151 1
+ 127 19200
= 19208 19209
+ 16821 1
= 19211 18924
all 19212
spec 23 17 4453
spec 19213 1383 19214
spec 19210 5 19215
subst 19185 19196 19187 19207 19216
subst 19185 19187 19132 19194 19217
refl 19180
law 19219
subst 19184 19179 19132 19218 19220
+ 19152 1
+ 19150 19208
= 19222 19223
* 142 12468
* 17 19225
+ 19226 5
+ 19227 1
+ 19226 8
= 19228 19229
all 19230
spec 23 19130 4453
spec 19231 19131 19232
spec 19224 5 19233
subst 19178 19180 19133 19221 19234
refl 19173
law 19236
subst 19177 19172 19133 19235 19237
+ 19153 1
+ 6910 19222
= 19239 19240
* 17 5605
+ 19242 5
+ 19243 1
+ 19242 8
= 19244 19245
all 19246
spec 23 6908 4453
spec 19247 19143 19248
spec 19241 5 19249
subst 19171 19173 19134 19238 19250
refl 19166
law 19252
subst 19170 19165 19134 19251 19253
+ 19154 1
+ 19148 19239
= 19255 19256
* 17 3236
+ 19258 5
+ 19259 1
+ 19258 8
= 19260 19261
all 19262
spec 23 19128 4453
spec 19263 19144 19264
spec 19257 5 19265
subst 19164 19166 19135 19254 19266
refl 19159
law 19268
subst 19163 19158 19135 19267 19269
+ 19155 1
+ 6880 19255
= 19271 19272
+ 19195 1
+ 1383 8
= 19274 19275
all 19276
spec 23 64 4453
spec 19277 19145 19278
spec 19273 5 19279
subst 19157 19159 19136 19270 19280
= 19140 42
= 19139 1
+ 6908 17
+ 64 19284
* 19285 12845
+ 6910 127
+ 6880 19287
* 19288 12875
= 19289 1
+ 64 19128
+ 19291 19144
+ 6880 19148
+ 19293 1
+ 6880 19169
= 19294 19295
spec 19277 19128 19278
spec 19296 19144 19297
* 64 12845
* 19284 12845
+ 19299 19300
* 6880 12875
* 19287 12875
+ 19302 19303
= 19304 1
+ 19291 19300
+ 19293 19303
= 19307 19294
= 19303 1
+ 6908 19130
+ 19310 19131
+ 6910 19150
+ 19312 1
+ 6910 19183
= 19313 19314
spec 19247 19130 19248
spec 19315 19131 19316
* 6908 12845
* 17 12845
+ 19318 19319
* 6910 12875
* 127 12875
+ 19321 19322
= 19323 1
+ 19310 19319
+ 19312 19322
= 19326 19313
= 19322 1
+ 4871 1383
* 127 51
+ 19330 4707
= 19331 19201
refl 19329
law 19333
subst 19332 4871 17 13423 19334
* 127 558
+ 19330 498
= 19336 19337
* 142 8
+ 634 636
= 19339 19340
all 19341
spec 74 17 4453
spec 19342 51 19343
spec 19338 127 19344
subst 19328 19329 19131 19335 19345
refl 19325
law 19347
subst 19327 19319 19131 19346 19348
+ 1 19322
= 19323 19350
= 19321 1
* 6908 51
* 6908 127
+ 19353 19354
* 6910 51
* 6910 142
+ 19356 19357
= 19358 1
+ 6908 19354
+ 6910 19357
= 19361 19176
= 19357 1
* 1383 127
* 1 19364
* 4707 142
* 5 19366
= 19367 59
* 4707 1
* 127 636
= 19369 19370
all 6960
spec 86 17 4453
spec 19372 127 19373
spec 19371 127 19374
refl 19365
law 19376
subst 19368 19364 19129 19375 19377
* 6910 1
* 5 19369
= 19379 19380
spec 85 1383 6884
spec 19381 127 19382
subst 19363 19365 19130 19378 19383
refl 19360
law 19385
subst 19362 19354 19130 19384 19386
+ 1 19357
= 19358 19388
spec 53 6908 4453
refl 19355
law 19391
subst 19389 19353 6908 19390 19392
subst 19359 19360 19310 19387 19393
* 6910 558
+ 19356 19379
= 19395 19396
* 19242 8
* 19242 5
* 19242 1
+ 19399 19400
= 19398 19401
all 19402
spec 74 6908 4453
spec 19403 51 19404
spec 19397 127 19405
subst 19352 19355 19310 19394 19406
refl 19320
law 19408
subst 19351 19318 19310 19407 19409
subst 19324 19325 19311 19349 19410
* 19287 1
+ 19379 498
= 19412 19413
* 19243 1
+ 19400 59
= 19415 19416
all 19417
spec 80 6908 4453
spec 19418 17 19419
spec 19414 12845 19420
subst 19309 19320 19311 19411 19421
subst 19309 19311 19144 19317 19422
refl 19306
law 19424
subst 19308 19300 19144 19423 19425
+ 1 19303
= 19304 19427
= 19302 1
* 64 51
* 64 127
+ 19430 19431
* 6880 51
* 6880 142
+ 19433 19434
= 19435 1
+ 64 19431
+ 6880 19434
= 19438 19162
spec 6883 127 6885
refl 19437
law 19441
subst 19439 19431 19128 19440 19442
+ 1 19434
= 19435 19444
spec 53 64 4453
refl 19432
law 19447
subst 19445 19430 64 19446 19448
subst 19436 19437 19291 19443 19449
* 6880 558
+ 19433 6881
= 19451 19452
* 1383 8
* 1383 5
* 1383 1
+ 19455 19456
= 19454 19457
all 19458
spec 74 64 4453
spec 19459 51 19460
spec 19453 127 19461
subst 19429 19432 19291 19450 19462
refl 19301
law 19464
subst 19428 19299 19291 19463 19465
subst 19305 19306 19292 19426 19466
* 19288 1
+ 6881 19412
= 19468 19469
* 19195 1
+ 19456 59
= 19471 19472
all 19473
spec 80 64 4453
spec 19474 19284 19475
spec 19470 12845 19476
subst 19290 19301 19292 19467 19477
subst 19290 19292 19146 19298 19478
* 19285 276
* 19288 253
= 19481 19468
= 253 1
spec 18904 51 18905
= 1 18679
= 18679 1
= 18687 208
add0 127
law 19488
refl 13013
law 19490
subst 19487 13012 127 19489 19491
addS 127 0
law 19493
subst 19486 13013 276 19492 19494
refl 13007
law 19496
subst 19485 13007 276 19495 19497
subst 19483 13007 12845 19484 19498
refl 19480
law 19500
subst 19482 276 12845 19499 19501
* 1 253
= 19139 19503
= 19138 1
+ 64 6908
+ 19506 17
+ 6880 6910
+ 19508 1
+ 6880 19176
= 19509 19510
spec 19277 6908 19278
spec 19511 17 19512
= 19138 13003
= 19137 1
* 1 19186
* 5 25
+ 6880 59
= 19517 19518
spec 73 5 14046
spec 19519 1383 19520
= 19137 59
= 670 1
= 670 42
refl 3022
law 19525
subst 19524 707 1383 6893 19526
subst 19523 19195 19186 19204 19527
refl 3025
law 19529
subst 19522 3022 19186 19528 19530
subst 19515 19516 19506 19521 19531
refl 3026
law 19533
subst 19514 3025 19506 19532 19534
subst 19505 19507 19285 19513 19535
refl 3027
law 19537
subst 19504 3026 19285 19536 19538
subst 19283 19480 19286 19502 19539
subst 19283 19286 19146 19479 19540
refl 3028
law 19542
subst 19282 3027 19146 19541 19543
subst 19142 19147 19136 19281 19544
subst 19141 3028 19136 19545 19543
+ 19130 19186
+ 6908 19547
+ 19128 19548
+ 64 19549
+ 17 19550
+ 17 4707
+ 19150 19552
+ 6910 19553
+ 19148 19554
+ 6880 19555
+ 127 19556
= 19557 1
+ 17 19549
+ 64 19559
+ 127 19555
+ 6880 19561
= 19562 19162
= 19561 1
+ 17 19548
+ 19128 19565
+ 127 19554
+ 19148 19567
= 19568 19169
= 19567 1
+ 17 19547
+ 6908 19571
+ 127 19553
+ 6910 19573
= 19574 19176
= 19573 1
+ 19130 19187
+ 127 19552
+ 19150 19578
= 19579 19183
refl 19577
law 19581
subst 19580 19187 19132 19194 19582
+ 127 19183
+ 19150 128
= 19584 19585
spec 19191 19130 19192
spec 19586 19186 19587
subst 19576 19577 19133 19583 19588
refl 19572
law 19590
subst 19575 19571 19133 19589 19591
+ 127 19176
+ 6910 128
= 19593 19594
spec 19191 6908 19192
spec 19595 19547 19596
subst 19570 19572 19134 19592 19597
refl 19566
law 19599
subst 19569 19565 19134 19598 19600
+ 127 19169
+ 19148 128
= 19602 19603
spec 19191 19128 19192
spec 19604 19548 19605
subst 19564 19566 19135 19601 19606
refl 19560
law 19608
subst 19563 19559 19135 19607 19609
+ 127 19162
+ 6880 128
= 19611 19612
spec 19191 64 19192
spec 19613 19549 19614
subst 19558 19560 19136 19610 19615
= 19126 128
= 19125 1
+ 1 3368
+ 51 19619
* 19620 19186
+ 5 6944
+ 51 19622
* 19623 19552
= 19624 1
+ 19128 19310
+ 64 19626
+ 19186 19627
+ 19148 19312
+ 6880 19629
+ 19552 19630
= 19631 1
+ 19130 1383
+ 6908 19633
+ 19128 19634
+ 64 19635
+ 5 19636
+ 19150 4707
+ 6910 19638
+ 19148 19639
+ 6880 19640
+ 17 19641
= 19642 1
+ 5 19635
+ 64 19644
+ 17 19640
+ 6880 19646
= 19647 19162
= 19646 1
+ 5 19634
+ 19128 19650
+ 17 19639
+ 19148 19652
= 19653 19169
= 19652 1
+ 5 19633
+ 6908 19656
+ 17 19638
+ 6910 19658
= 19659 19176
+ 17 19183
+ 19150 25
= 19661 19662
spec 18758 19130 18759
spec 19663 1383 19664
refl 19657
law 19666
subst 19660 19656 19547 19665 19667
+ 17 19176
+ 6910 25
= 19669 19670
spec 18758 6908 18759
spec 19671 19633 19672
subst 19655 19657 19548 19668 19673
refl 19651
law 19675
subst 19654 19650 19548 19674 19676
+ 17 19169
+ 19148 25
= 19678 19679
spec 18758 19128 18759
spec 19680 19634 19681
subst 19649 19651 19549 19677 19682
refl 19645
law 19684
subst 19648 19644 19549 19683 19685
+ 17 19162
+ 6880 25
= 19687 19688
spec 18758 64 18759
spec 19689 19635 19690
subst 19643 19645 19550 19686 19691
+ 1383 19627
+ 5 19693
+ 4707 19630
+ 17 19695
= 19696 25
= 19695 1
+ 1383 19626
+ 64 19699
+ 4707 19629
+ 6880 19701
= 19702 19162
= 19701 1
+ 1383 19310
+ 19128 19705
+ 4707 19312
+ 19148 19707
= 19708 19169
= 19707 1
+ 1383 19130
+ 6908 19711
+ 4707 19150
+ 6910 19713
= 19714 19176
spec 19202 19130 19203
refl 19712
law 19717
subst 19715 19711 19633 19716 19718
+ 4707 19176
+ 6910 19200
= 19720 19721
+ 5605 8
+ 5605 1
+ 5 19724
= 19723 19725
all 19726
spec 34 1383 4453
spec 19727 6908 19728
spec 19722 19130 19729
subst 19710 19712 19634 19719 19730
refl 19706
law 19732
subst 19709 19705 19634 19731 19733
+ 4707 19169
+ 19148 19200
= 19735 19736
spec 19727 19128 19728
spec 19737 19310 19738
subst 19704 19706 19635 19734 19739
refl 19700
law 19741
subst 19703 19699 19635 19740 19742
+ 4707 19162
+ 6880 19200
= 19744 19745
spec 19727 64 19728
spec 19746 19626 19747
subst 19698 19700 19636 19743 19748
refl 19694
law 19750
subst 19697 19693 19636 19749 19751
+ 19552 1
+ 17 19200
= 19753 19754
spec 18421 1383 18422
spec 19755 19627 19756
subst 19632 19694 19637 19752 19757
subst 19632 19637 19550 19692 19758
* 51 19186
* 19619 19186
+ 19760 19761
* 51 19552
* 19622 19552
+ 19763 19764
= 19765 1
+ 19186 19761
+ 19552 19764
= 19768 19753
= 19764 1
+ 19128 19130
+ 19506 19771
+ 19148 19150
+ 19508 19773
= 19774 1
+ 6908 19771
+ 64 19776
+ 6910 19773
+ 6880 19778
= 19779 19162
+ 6910 19169
+ 19148 19176
= 19781 19782
+ 19242 1
+ 5 19784
= 19245 19785
all 19786
spec 34 6908 4453
spec 19787 19128 19788
spec 19783 19130 19789
refl 19777
law 19791
subst 19780 19776 19626 19790 19792
spec 19511 19771 19512
subst 19775 19777 19627 19793 19794
* 3368 19186
+ 19516 19796
* 5 19552
* 6944 19552
+ 19798 19799
= 19800 1
+ 19506 19796
+ 19508 19799
= 19803 19509
= 19799 1
* 3368 5
* 3368 1383
+ 19806 19807
* 6944 17
* 6944 4707
+ 19809 19810
= 19811 1
+ 19128 19807
+ 19148 19810
= 19814 19169
= 19810 1
* 127 1383
* 1 19817
* 142 4707
* 5 19819
= 19820 59
= 19819 1
* 707 127
* 669 142
= 19824 6890
refl 19823
law 19826
subst 19825 707 1383 6893 19827
= 1 19824
* 669 1
* 142 498
= 19830 19831
spec 6964 17 6965
spec 19832 127 19833
subst 19829 19823 19817 19834 19827
subst 19822 19823 19364 19828 19835
subst 19822 19364 19129 19375 19836
refl 19818
law 19838
subst 19821 19817 19129 19837 19839
spec 6947 1383 6948
subst 19816 19818 19130 19840 19841
refl 19813
law 19843
subst 19815 19807 19130 19842 19844
+ 1 19810
= 19811 19846
= 19809 1
* 1 163
* 5 161
= 19850 59
spec 6891 5 6892
refl 19849
law 19853
subst 19851 163 6869 19852 19854
spec 6947 5 6948
subst 19848 19849 19128 19855 19856
refl 19808
law 19858
subst 19847 19806 19128 19857 19859
subst 19812 19813 19771 19845 19860
* 6944 25
+ 19809 6945
= 19862 19863
* 2773 8
* 2773 5
* 2773 1
+ 19866 19867
= 19865 19868
all 19869
spec 74 3368 4453
spec 19870 5 19871
spec 19864 1383 19872
subst 19805 19808 19771 19861 19873
refl 19802
law 19875
subst 19804 19796 19771 19874 19876
+ 1 19799
= 19800 19878
refl 19797
law 19880
subst 19879 19516 19506 19521 19881
subst 19801 19802 19772 19877 19882
* 19622 1
+ 59 6945
= 19884 19885
spec 79 3368 18587
spec 19886 19186 19887
subst 19770 19797 19772 19883 19888
subst 19770 19772 19627 19795 19889
refl 19767
law 19891
subst 19769 19761 19627 19890 19892
+ 1 19764
= 19765 19894
= 19763 1
* 51 1383
+ 373 19897
* 51 4707
+ 10773 19899
= 19900 1
+ 5 19897
+ 17 19899
= 19903 25
spec 56 1383 4453
refl 19902
law 19906
subst 19904 19897 1383 19905 19907
+ 1 19899
= 19900 19909
spec 56 5 4453
refl 19898
law 19912
subst 19910 373 5 19911 19913
subst 19901 19902 19186 19908 19914
* 51 25
+ 10773 55
= 19916 19917
spec 10444 5 10445
spec 19918 1383 19919
subst 19896 19898 19186 19915 19920
refl 19762
law 19922
subst 19895 19760 19186 19921 19923
subst 19766 19767 19628 19893 19924
* 19623 1
+ 55 19884
= 19926 19927
spec 10464 19619 10465
spec 19928 19186 19929
subst 19625 19762 19628 19925 19930
subst 19625 19628 19550 19759 19931
* 19620 3022
* 19623 670
= 19934 19926
refl 19933
law 19936
subst 19935 3022 19186 19528 19937
* 1 670
= 19125 19939
= 2587 1
+ 19619 51
+ 19622 51
= 19943 1
+ 51 3368
+ 1 19945
+ 5 558
= 19947 5014
spec 34 1 4453
spec 33 51 19949
spec 19948 3368 19950
+ 3368 51
+ 1 19952
+ 6944 51
+ 5 19954
= 19955 8
+ 6944 1
+ 1 6944
= 19957 19958
spec 15 3368 4453
spec 19959 51 19960
refl 19953
law 19962
subst 19956 19952 19945 19961 19963
+ 19622 1
+ 5 19957
= 19965 19966
spec 22 3368 18463
spec 19967 51 19968
subst 19944 19953 19946 19964 19969
subst 19944 19946 19620 19951 19970
s 19619
= 1 19943
+ 19619 0
s 19974
+ 19622 0
s 19976
= 19977 208
add0 19619
law 19979
refl 19975
law 19981
subst 19978 19974 19619 19980 19982
addS 19619 0
law 19984
subst 19944 19975 19972 19983 19985
refl 19942
law 19987
subst 19973 19942 19972 19986 19988
= 2587 208
= 261 1
* 12845 1
* 12875 5
= 19993 1
+ 55 498
+ 373 634
= 19996 1
+ 1 498
+ 5 634
= 19999 8
refl 19998
law 20001
subst 20000 498 3368 6953 20002
+ 1 634
= 19996 20004
refl 19995
law 20006
subst 20005 55 1 13901 20007
subst 19997 19998 19619 20003 20008
* 12875 1
+ 55 636
= 20010 20011
spec 10464 127 10465
spec 20012 1 20013
subst 19994 19995 19619 20009 20014
= 261 64
refl 281
law 20017
subst 20016 276 12845 19499 20018
subst 19991 19992 19619 20015 20019
refl 3021
law 20021
subst 19990 281 19619 20020 20022
subst 19941 19972 19942 19989 20023
subst 19941 19942 19620 19971 20024
refl 3023
law 20026
subst 19940 3021 19620 20025 20027
subst 19618 19933 19621 19938 20028
subst 19618 19621 19550 19932 20029
refl 3024
law 20031
subst 19617 3023 19550 20030 20032
subst 19127 19551 19136 19616 20033
subst 19127 19136 3028 19546 20034
gen 20035
gen 20036
gen 20037
gen 20038
mp 3033 19124 20039
intro 20040
imp 742 17867
all 20042
imp 20043 89
all 20044
imp 20045 89
imp 219 20046
all 20047
spec 20047 1 4453
spec 107 1 4453
mp 107 20049 20050
intro 20051
imp 293 17867
all 20053
imp 20054 89
all 20055
imp 20056 89
imp 249 20057
imp 20047 20058
all 20059
imp 404 3011
all 20061
imp 20062 89
all 20063
imp 20064 89
imp 112 20065
ind 20047
* 6 127
s 20068
* 20069 1
* 309 0
s 20071
= 20070 20072
imp 20073 89
all 20074
imp 20075 89
imp 404 20076
all 20077
spec 20063 0 4453
spec 196 1 4453
imp 112 201
imp 2874 20081
= 388 17
imp 20083 89
all 20084
imp 20085 89
imp 123 15169
imp 20086 20087
all 20088
spec 140 208 4453
spec 20089 0 20090
spec 20082 1 20091
mp 404 20092 4453
spec 112 1 4453
mp 112 20093 20094
mp 195 20080 20095
intro 20096
dne 20097
intro 20098
gen 20099
mp 20078 20079 20100
intro 20101
intro 20102
mp 20066 20067 20103
spec 17804 5 17805
mp 117 20105 17807
mp 249 20106 4453
mp 219 4453 20107
= 7 253
imp 20109 89
all 20110
imp 20111 89
* 1178 17
s 20113
= 17877 20114
imp 20115 89
all 20116
imp 20117 89
imp 20112 20118
all 20119
imp 20120 89
all 20121
imp 20122 89
* 2972 5
= 20124 18094
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
all 20129
= 128 127
imp 20131 89
all 20132
imp 20133 89
* 3065 5
= 20135 18106
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 706 20142
imp 18032 20143
imp 17329 20144
imp 1950 20145
imp 16903 3833
imp 562 20147
all 20148
* 3138 5
s 18132
= 20150 20151
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
imp 249 20158
imp 17453 20159
imp 20149 20160
imp 17372 20161
all 20162
imp 2966 1195
imp 562 20164
all 20165
* 3170 5
* 895 1
s 20168
= 20167 20169
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
imp 249 20176
imp 2726 20177
imp 20166 20178
imp 12829 20179
all 20180
all 20181
spec 2988 127 4453
spec 20182 17 20183
spec 20163 17 20184
spec 20146 5 20185
mp 2696 20186 4453
mp 2969 20187 4453
spec 107 17 4453
mp 20134 20188 20189
mp 1460 20190 4453
* 18237 17
s 20192
= 18269 20193
imp 20194 89
all 20195
imp 20196 89
imp 893 20197
all 20198
imp 20199 89
all 20200
imp 20201 89
= 7 935
imp 20203 89
all 20204
imp 20205 89
* 17578 1
* 5251 17
s 20208
= 20207 20209
imp 20210 89
all 20211
imp 20212 89
imp 20206 20213
all 20214
imp 20215 89
all 20216
imp 20217 89
* 142 20193
+ 20219 17
* 18237 20220
s 20221
= 18269 20222
imp 20223 89
all 20224
imp 20225 89
imp 893 20226
all 20227
* 17 18094
+ 20229 1
spec 20216 20230 4453
* 3170 1
= 20232 5
imp 20233 89
all 20234
imp 20235 89
s 18343
* 17931 20237
* 127 20237
+ 20239 5
* 1178 20240
s 20241
= 1 20222
* 18237 1
s 20244
* 142 20245
+ 20246 1
* 18237 20247
s 20248
* 18239 20245
= 20249 20250
* 5251 1
s 20252
* 5 20253
+ 20254 1
* 5251 20255
s 20256
* 5251 5
s 20258
* 20259 20253
= 20257 20260
all 20261
spec 2998 1178 4453
spec 20262 127 20263
spec 20251 5 20264
refl 20242
law 20266
subst 20243 20242 20238 20265 20267
imp 1570 89
* 18239 20193
= 18269 20270
imp 20271 89
all 20272
imp 20273 89
* 5251 255
s 20275
= 20232 20276
imp 20277 89
all 20278
imp 20279 89
* 20276 5
= 20232 20281
imp 20282 89
all 20283
imp 20284 89
imp 20280 20285
= 18189 17
imp 20287 89
all 20288
imp 20289 89
= 18189 69
imp 20291 89
all 20292
imp 20293 89
imp 20290 20294
all 20295
* 208 934
s 20297
spec 2821 20298 4453
spec 20296 17931 20299
spec 20286 20237 20300
= 20207 20276
imp 20302 89
all 20303
imp 20304 89
imp 18266 20305
spec 20306 1 4453
spec 225 1 4453
spec 224 142 20308
spec 1809 1 4453
spec 1808 142 20310
mp 893 20311 4453
mp 16745 20309 20312
mp 20269 20313 4453
mp 678 20307 20314
mp 18273 20301 20315
mp 20274 4453 20316
intro 20317
* 5251 127
s 20319
* 20276 20320
= 20207 20321
imp 20322 89
all 20323
imp 20324 89
subst 603 1 142 4453 4974
* 935 412
s 20327
* 20328 1
= 20329 5
imp 20330 89
all 20331
imp 20332 89
* 20237 17931
= 1 20270
* 18239 1
* 1 18239
= 20336 20337
spec 66 17931 4453
spec 20338 20237 20339
refl 20238
law 20341
subst 20335 20238 20334 20340 20342
* 16578 1
= 20344 20193
imp 20345 89
all 20346
imp 20347 89
= 20329 20320
imp 20349 89
all 20350
imp 20351 89
* 20320 5
= 20329 20353
imp 20354 89
all 20355
imp 20356 89
imp 20352 20357
* 3944 477
s 20359
* 20360 1
= 20361 17
imp 20362 89
all 20363
imp 20364 89
= 20361 69
imp 20366 89
all 20367
imp 20368 89
imp 20365 20369
all 20370
spec 2821 16549 4453
spec 20371 20237 20372
spec 20358 17931 20373
* 16549 17
= 20375 20237
spec 20346 17 4453
mp 20376 20377 4453
intro 20378
mp 20348 20374 20379
subst 20333 20334 20238 20343 20380
subst 20325 142 1 20326 20381
mp 20274 4453 20382
intro 20383
mp 20269 20318 20384
intro 20385
dne 20386
subst 20236 20238 20242 20268 20387
intro 20388
gen 20389
mp 20228 20231 20390
intro 20391
mp 20218 4453 20392
intro 20393
gen 20394
mp 20127 4453 20395
intro 20396
dne 20397
mp 20202 4453 20398
intro 20399
gen 20400
mp 20130 20191 20401
intro 20402
dne 20403
mp 20123 4453 20404
intro 20405
gen 20406
mp 20045 20108 20407
intro 20408
dne 20409
intro 20410
intro 20411
gen 20412
mp 20060 20104 20413
mp 20048 20052 20414
intro 20415
intro 20416
gen 20417
gen 20418
mp 3020 20041 20419
intro 20420
s 163
* 17 20422
+ 20423 5
* 127 20424
s 20425
= 20426 1
* 5 495
* 1 20428
+ 6870 6880
+ 20429 20430
+ 51 20431
s 707
* 20433 20422
= 1 20434
= 20434 1
+ 51 6880
+ 51 6870
* 20437 20438
+ 51 1383
+ 51 6869
* 20440 20441
= 20442 1
+ 20429 6880
+ 20438 20444
* 5 19129
+ 20446 1383
+ 20441 20447
= 20448 1
+ 6870 20444
+ 51 20450
+ 6869 20447
+ 51 20452
= 20453 558
+ 20446 1
+ 6869 20455
+ 6869 1
+ 20446 20457
= 20456 20458
+ 1381 8
+ 1381 1
+ 5 20461
= 20460 20462
all 20463
spec 34 6870 4453
spec 20464 20429 20465
spec 20459 6880 20466
refl 20451
law 20468
subst 20454 20450 20431 20467 20469
+ 20441 1
+ 51 20457
= 20471 20472
spec 5016 6870 5017
spec 20473 20444 20474
subst 20449 20451 20432 20470 20475
* 51 20438
* 6880 20438
+ 20477 20478
* 51 20441
* 1383 20441
+ 20480 20481
= 20482 1
+ 20438 20478
+ 20441 20481
= 20485 20471
= 20481 1
+ 6880 20429
+ 1383 1
+ 1 1383
= 20489 20490
spec 15 6880 4453
spec 20491 20429 20492
* 6880 6870
+ 19433 20494
* 1383 51
* 1383 6869
+ 20496 20497
= 20498 1
+ 6880 20494
+ 1383 20497
= 20501 20489
= 20497 1
* 1 495
* 5 20504
* 5 13839
* 17 20506
= 20507 1
* 64 495
spec 6883 495 6885
* 59 495
* 69 13839
* 1 13839
= 20512 20513
refl 20511
law 20515
subst 20514 59 64 6901 20516
= 1 20512
spec 84 495 6926
subst 20518 20511 20505 20519 20516
subst 20508 20511 20509 20517 20520
subst 20508 20509 20429 20510 20521
* 17 6870
* 5 20523
* 127 6869
* 17 20525
= 20526 70
= 20525 1
* 6870 17
* 6869 1
* 5 498
= 20530 20531
spec 85 17 6884
spec 20532 17 20533
* 70 17
* 163 127
= 20536 3368
= 498 3368
spec 66 17 4453
spec 20538 1 20539
refl 20535
law 20541
subst 20537 70 6870 20540 20542
= 1 20536
spec 19372 1 19373
spec 6923 17 20545
subst 20544 20535 20523 20546 20542
subst 20528 20535 20529 20543 20547
subst 20528 20529 20504 20534 20548
refl 20524
law 20550
subst 20527 20523 20504 20549 20551
* 17 498
= 19456 20553
spec 6924 17 6925
spec 20554 6870 20555
subst 20503 20524 20505 20552 20556
subst 20503 20505 20429 20522 20557
refl 20500
law 20559
subst 20502 20494 20429 20558 20560
+ 1 20497
= 20498 20562
spec 53 6880 4453
refl 20495
law 20565
subst 20563 19433 6880 20564 20566
subst 20499 20500 20488 20561 20567
* 1383 558
+ 20496 19456
= 20569 20570
* 4707 8
* 4707 5
+ 20573 19369
= 20572 20574
all 20575
spec 74 6880 4453
spec 20576 51 20577
spec 20571 6870 20578
subst 20487 20495 20488 20568 20579
subst 20487 20488 20444 20493 20580
refl 20484
law 20582
subst 20486 20478 20444 20581 20583
+ 1 20481
= 20482 20585
= 20480 1
* 51 6870
+ 2364 20588
* 51 6869
+ 2364 20590
= 20591 1
+ 51 20588
+ 51 20590
= 20594 558
spec 56 6870 4453
refl 20593
law 20597
subst 20595 20588 6870 20596 20598
+ 1 20590
= 20591 20600
refl 20589
law 20602
subst 20601 2364 51 5065 20603
subst 20592 20593 20438 20599 20604
spec 10440 6870 10446
subst 20587 20589 20438 20605 20606
refl 20479
law 20608
subst 20586 20477 20438 20607 20609
subst 20483 20484 20445 20584 20610
* 20440 1
+ 55 19456
= 20612 20613
spec 10464 6880 10465
spec 20614 20438 20615
subst 20443 20479 20445 20611 20616
subst 20443 20445 20432 20476 20617
* 20437 2990
* 20440 20422
= 20620 20612
= 20422 1
+ 6870 51
+ 1 6869
= 20457 20624
spec 15 6870 4453
spec 20625 51 20626
s 6870
+ 6869 51
= 1 20629
= 20629 1
+ 6870 0
s 20632
+ 6869 0
s 20634
= 20635 208
add0 6870
law 20637
refl 20633
law 20639
subst 20636 20632 6870 20638 20640
addS 6870 0
law 20642
subst 20631 20633 20628 20641 20643
refl 20623
law 20645
subst 20630 20623 20628 20644 20646
= 20422 208
refl 2990
law 20649
subst 20648 70 6870 20540 20650
subst 20622 20628 20623 20647 20651
subst 20622 20623 20438 20627 20652
refl 20619
law 20654
subst 20621 2990 20438 20653 20655
* 1 20422
= 20434 20657
= 20433 1
+ 6880 51
spec 20491 51 20492
s 6880
+ 1383 51
= 1 20663
= 20663 1
+ 6880 0
s 20666
+ 1383 0
s 20668
= 20669 208
add0 6880
law 20671
refl 20667
law 20673
subst 20670 20666 6880 20672 20674
addS 6880 0
law 20676
subst 20665 20667 20662 20675 20677
refl 20660
law 20679
subst 20664 20660 20662 20678 20680
= 20433 208
spec 20538 5 20539
refl 422
law 20684
subst 20682 69 6880 20683 20685
subst 20659 20662 20660 20681 20686
subst 20659 20660 20437 20661 20687
refl 2995
law 20689
subst 20658 422 20437 20688 20690
subst 20436 20619 20439 20656 20691
subst 20436 20439 20432 20618 20692
subst 20435 2995 20432 20693 20690
+ 20431 51
+ 6869 1383
+ 20446 20696
+ 20697 51
= 20698 1
+ 51 20430
+ 20429 20700
+ 20446 558
+ 51 20455
= 20702 20703
* 17 19149
+ 20705 8
+ 20705 1
+ 5 20707
= 20706 20708
all 20709
spec 34 20429 4453
spec 20710 51 20711
spec 20704 20430 20712
+ 20430 51
+ 20429 20714
+ 20696 51
+ 20446 20716
= 20717 20455
= 20716 1
+ 6870 20437
+ 6869 558
= 20721 20472
spec 20464 51 20465
spec 20722 6880 20723
+ 6870 20660
+ 6869 20663
= 20726 20457
refl 20725
law 20728
subst 20727 20660 20437 20661 20729
+ 20696 1
+ 6869 20489
= 20731 20732
+ 1381 5
+ 20734 1
= 20735 20460
all 20736
spec 23 6870 4453
spec 20737 6880 20738
spec 20733 51 20739
subst 20719 20725 20720 20730 20740
subst 20719 20720 20700 20724 20741
refl 20715
law 20743
subst 20718 20714 20700 20742 20744
+ 20697 1
+ 20446 20731
= 20746 20747
+ 20705 5
+ 20749 1
= 20750 20706
all 20751
spec 23 20429 4453
spec 20752 20430 20753
spec 20748 51 20754
subst 20699 20715 20701 20745 20755
subst 20699 20701 20432 20713 20756
s 20431
= 1 20698
+ 20431 0
s 20760
+ 20697 0
s 20762
= 20763 208
add0 20431
law 20765
refl 20761
law 20767
subst 20764 20760 20431 20766 20768
addS 20431 0
law 20770
subst 20699 20761 20758 20769 20771
refl 20695
law 20773
subst 20759 20695 20758 20772 20774
= 20426 208
= 20425 1
* 1 6880
+ 20778 5
+ 1 20779
* 17 20780
+ 6874 17
+ 5 20782
* 127 20783
= 20784 1
* 17 20779
+ 70 20786
* 127 20782
+ 163 20788
= 20789 1
+ 6870 20786
+ 6869 20788
= 20792 20457
= 20788 1
* 17 20778
+ 20795 69
* 127 6874
+ 20797 707
= 20798 1
+ 20429 69
+ 20446 707
= 20801 20455
refl 20800
law 20803
subst 20802 69 6880 20683 20804
+ 1 707
= 20798 20806
= 20797 1
* 17 6880
* 1 20809
* 5 19817
= 20811 59
= 19817 1
* 6880 17
spec 20554 17 20555
* 69 17
= 19823 3368
refl 20816
law 20818
subst 20817 69 6880 20683 20819
= 1 19823
* 127 70
= 2741 20822
spec 19372 5 19373
spec 20823 17 20824
subst 20821 20816 20809 20825 20819
subst 20813 20816 20814 20820 20826
subst 20813 20814 20428 20815 20827
refl 20810
law 20829
subst 20812 20809 20428 20828 20830
* 6870 6880
spec 20532 6880 20533
* 70 6880
* 163 1383
= 20835 6908
refl 20834
law 20837
subst 20836 70 6870 20540 20838
= 1 20835
spec 6923 6880 20545
subst 20840 20834 20795 20841 20838
subst 20808 20834 20832 20839 20842
subst 20808 20832 20810 20833 20843
subst 20808 20810 20429 20831 20844
refl 20796
law 20846
subst 20807 20795 20429 20845 20847
subst 20799 20800 20444 20805 20848
+ 6874 1
* 127 20850
+ 20797 498
= 20851 20852
spec 19342 20778 19343
spec 20853 5 20854
subst 20794 20796 20444 20849 20855
refl 20791
law 20857
subst 20793 20786 20444 20856 20858
+ 1 20788
= 20789 20860
refl 20787
law 20862
subst 20861 70 6870 20540 20863
subst 20790 20791 20450 20859 20864
spec 19342 1 19343
spec 18529 20779 20866
subst 20785 20787 20450 20865 20867
subst 20785 20450 20431 20467 20868
= 20425 498
= 20424 1
+ 20779 1
+ 20782 5
= 20873 1
+ 20778 13
+ 6874 8
+ 5 20850
= 20876 20877
* 17 4707
+ 20879 8
+ 20879 1
+ 5 20881
= 20880 20882
all 20883
spec 34 20778 4453
spec 20884 1 20885
spec 20878 5 20886
+ 20778 8
+ 6874 18
= 20889 20850
refl 20888
law 20891
subst 20890 8 13 18716 20892
+ 20782 1
+ 6874 25
= 20894 20895
+ 20879 5
+ 20897 1
= 20898 20880
all 20899
spec 23 20778 4453
spec 20900 5 20901
spec 20896 1 20902
subst 20874 20888 20875 20893 20903
subst 20874 20875 20780 20887 20904
= 20424 13
= 20423 1
* 5 20438
* 17 20441
= 20909 1
+ 5 20778
spec 17840 20778 17841
* 5 6870
+ 14036 20913
* 17 6869
+ 4871 20915
= 20916 1
+ 5 20913
+ 17 20915
= 20919 25
= 20915 1
* 64 17
spec 6883 17 6885
* 59 17
* 69 127
= 20925 3368
refl 20924
law 20927
subst 20926 59 64 6901 20928
= 1 20925
spec 84 17 6926
subst 20930 20924 20913 20931 20928
subst 20921 20924 20922 20929 20932
subst 20921 20922 20778 20923 20933
refl 20918
law 20935
subst 20920 20913 20778 20934 20936
+ 1 20915
= 20916 20938
refl 20914
law 20940
subst 20939 14036 5 18539 20941
subst 20917 20918 20911 20937 20942
spec 18546 6870 18547
subst 20910 20914 20911 20943 20944
subst 20910 20911 20779 20912 20945
= 20423 70
refl 2991
law 20948
subst 20947 2990 20438 20653 20949
subst 20907 20908 20779 20946 20950
refl 2992
law 20952
subst 20906 2991 20779 20951 20953
subst 20871 20872 20780 20905 20954
refl 2993
law 20956
subst 20870 2992 20780 20955 20957
subst 20777 20781 20431 20869 20958
refl 2994
law 20960
subst 20776 2993 20431 20959 20961
subst 20427 20758 20695 20775 20962
subst 20427 20695 20432 20757 20963
subst 20427 20432 2995 20694 20964
gen 20965
gen 20966
gen 20967
mp 2999 20421 20968
intro 20969
* 15976 5
* 16549 1
s 20972
= 20971 20973
imp 20974 89
all 20975
imp 20976 89
imp 20977 89
all 20978
imp 20979 89
= 58 255
imp 20981 89
all 20982
spec 17328 208 4453
spec 1280 1 4453
mp 1280 20984 20985
= 128 142
imp 20987 89
all 20988
imp 20989 89
imp 3111 201
imp 2567 20991
spec 20089 17 20090
spec 20992 127 20993
+ 208 5
= 20995 17
spec 740 5 4453
+ 6 17
= 20998 1
+ 51 13
+ 183 5
= 1 21001
= 21001 1
+ 3555 5
= 21004 1
+ 51 18
= 21006 558
refl 5014
law 21008
subst 21007 8 13 18716 21009
+ 3555 1
+ 51 25
= 21011 21012
spec 5016 5 5017
spec 21013 1 21014
subst 21005 5014 21000 21010 21015
= 21001 13
= 183 1
spec 17840 51 17841
= 1 13002
= 13002 1
= 13011 208
add0 5
law 21023
refl 13966
law 21025
subst 21022 13965 5 21024 21026
addS 5 0
law 21028
subst 21021 13966 6 21027 21029
refl 13930
law 21031
subst 21020 13930 6 21030 21032
subst 21018 13930 5012 21019 21033
refl 7
law 21035
subst 21017 6 5012 21034 21036
subst 21003 5013 21000 21016 21037
subst 21002 7 21000 21038 21036
+ 558 5
spec 5015 5 13938
= 20998 42
refl 20995
law 21043
subst 21042 208 558 13979 21044
subst 20999 21040 21000 21041 21045
subst 20999 21000 7 21039 21046
subst 20999 7 17 4453 21047
mp 20996 20997 21048
intro 21049
mp 742 20994 21050
mp 20990 21051 4453
mp 706 20986 21052
* 17475 5
s 20344
= 21054 21055
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
* 15976 1
* 15975 15975
* 15975 21064
s 21065
= 21063 21066
imp 21067 89
all 21068
= 558 15975
imp 21070 89
all 21071
imp 21072 89
spec 2954 2568 4453
= 558 261
imp 21075 89
all 21076
imp 21077 89
imp 562 21078
imp 18040 21079
spec 2917 183 4453
spec 21080 255 21081
mp 18036 21082 18071
mp 17372 21083 4453
mp 21073 21074 21084
* 256 412
s 21086
* 21087 5
s 20329
= 21088 21089
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
* 253 17
* 253 17474
* 21097 21098
+ 21099 5
* 17475 21100
= 21101 21055
imp 21102 89
all 21103
imp 21104 89
* 276 5
* 276 15975
* 21106 21107
+ 21108 1
spec 21094 21109 4453
* 15976 21109
* 16549 21108
s 21112
= 21111 21113
spec 21103 21108 4453
= 21101 1
* 15976 21108
+ 21117 21063
* 17475 21099
+ 21119 21054
= 21120 1
+ 21117 21066
* 17474 17474
* 17474 21123
s 21124
+ 21119 21125
= 21126 1
* 3064 21108
s 21128
+ 21117 21129
* 406 21099
s 21131
+ 21119 21132
= 21133 1
+ 15976 3064
* 21135 21108
s 21136
+ 17475 406
* 21138 21099
s 21139
* 1 21099
s 21141
= 21140 21142
= 1 16578
= 16578 1
+ 276 183
* 21146 934
s 21147
+ 253 276
* 21149 405
s 21150
= 21151 1
+ 15975 3064
s 21153
= 1 21138
+ 17475 1
+ 17474 1
s 21157
= 21156 21158
spec 11 15975 4453
spec 21159 3064 21160
refl 21135
law 21162
subst 21155 21135 21154 21161 21163
= 21151 208
* 21149 1
+ 264 281
= 21166 21167
+ 256 5
* 21169 1
* 256 1
+ 21171 59
= 21170 21172
all 21173
spec 80 276 4453
spec 21174 183 21175
spec 21168 934 21176
refl 21148
law 21178
subst 21165 21147 21153 21177 21179
subst 21152 21154 21135 21164 21180
s 14434
= 16578 21182
+ 276 17
s 21184
= 1 21149
addS 276 17
law 21187
refl 21146
law 21189
subst 21186 21146 21185 21188 21190
= 256 208
+ 253 127
= 1 21193
refl 21184
law 21195
subst 21194 21184 142 4453 21196
refl 253
law 21198
subst 21192 142 21184 21197 21199
subst 18678 21185 21146 21191 21200
refl 16549
law 21202
subst 21183 253 21146 21201 21203
subst 21145 21148 21135 21181 21204
subst 21144 16549 21135 21205 21203
refl 21137
law 21207
subst 21143 21135 16549 21206 21208
+ 21117 21128
s 21210
+ 21119 21131
s 21212
= 21213 208
= 1 21139
* 21138 1
* 17475 1
* 406 1
+ 21217 21218
= 21216 21219
+ 21087 5
* 21221 1
* 21087 1
+ 21223 59
= 21222 21224
all 21225
spec 80 15976 4453
spec 21226 3064 21227
spec 21220 21108 21228
refl 21136
law 21230
subst 21215 21136 21210 21229 21231
refl 21211
law 21233
subst 21214 21210 21136 21232 21234
addS 21117 21128
law 21236
subst 21134 21211 21137 21235 21237
subst 21134 21137 21113 21209 21238
+ 21119 208
= 21126 21240
= 1 21131
= 21131 1
* 183 21106
* 934 21107
* 21244 21245
* 405 21098
* 1 21247
= 21248 21124
* 276 21097
= 1 21250
= 21250 1
* 183 5
* 276 21253
* 276 17
* 253 21255
= 21256 264
refl 21254
law 21258
subst 21257 21253 934 4453 21259
+ 6874 6869
+ 6880 21261
+ 5 21262
= 1 21256
= 21256 1
+ 5 6880
* 12845 21266
* 12875 19131
= 21268 1
+ 21266 21261
+ 19131 1
+ 17 20489
= 21271 21272
spec 18421 6880 18422
spec 21273 21261 21274
* 51 21266
* 127 21266
+ 21276 21277
* 51 19131
* 142 19131
+ 21279 21280
= 21281 1
+ 21266 21277
+ 19131 21280
= 21284 21271
= 21280 1
+ 6869 6874
+ 1 1381
= 20461 21288
spec 15 6869 4453
spec 21289 6874 21290
* 127 6880
+ 163 21292
* 142 1383
+ 161 21294
= 21295 1
+ 6869 21292
+ 1381 21294
= 21298 20461
= 21294 1
* 5 707
* 17 669
= 21302 70
refl 21301
law 21304
subst 21303 707 1383 6893 21305
* 6869 17
spec 6977 17 6978
* 163 17
* 161 127
= 21310 3368
refl 21309
law 21312
subst 21311 163 6869 19852 21313
= 1 21310
* 161 1
* 142 70
= 21316 21317
spec 6964 5 6965
spec 21318 17 21319
subst 21315 21309 21292 21320 21313
subst 21300 21309 21307 21314 21321
subst 21300 21307 21301 21308 21322
subst 21300 21301 6874 21306 21323
refl 21297
law 21325
subst 21299 21292 6874 21324 21326
+ 1 21294
= 21295 21328
refl 21293
law 21330
subst 21329 163 6869 19852 21331
subst 21296 21297 21287 21327 21332
* 142 25
+ 161 636
= 21334 21335
* 255 8
+ 1248 1250
= 21337 21338
all 21339
spec 74 127 4453
spec 21340 5 21341
spec 21336 6880 21342
subst 21286 21293 21287 21333 21343
subst 21286 21287 21261 21291 21344
refl 21283
law 21346
subst 21285 21277 21261 21345 21347
+ 1 21280
= 21281 21349
= 21279 1
* 51 6880
+ 373 21352
+ 10773 19897
= 21354 1
+ 5 21352
+ 17 19897
= 21357 25
spec 56 6880 4453
refl 21356
law 21360
subst 21358 21352 6880 21359 21361
+ 1 19897
= 21354 21363
refl 21353
law 21365
subst 21364 373 5 19911 21366
subst 21355 21356 21266 21362 21367
spec 19918 6880 19919
subst 21351 21353 21266 21368 21369
refl 21278
law 21371
subst 21350 21276 21266 21370 21372
subst 21282 21283 21270 21348 21373
spec 20012 21266 20013
subst 21269 21278 21270 21374 21375
subst 21269 21270 21263 21275 21376
* 12845 21253
* 12875 21255
= 21379 20010
= 21255 1
* 3555 5
* 12845 17
= 21383 1
+ 373 69
+ 10773 707
= 21386 1
+ 5 69
+ 17 707
= 21389 25
refl 21388
law 21391
subst 21390 69 6880 20683 21392
= 21386 20806
refl 21385
law 21395
subst 21394 373 5 19911 21396
subst 21387 21388 21266 21393 21397
= 19992 19995
spec 10464 17 10465
spec 21399 5 21400
subst 21384 21385 21266 21398 21401
= 21255 6870
refl 21253
law 21404
subst 21403 183 3555 13026 21405
subst 21381 21382 21266 21402 21406
refl 21378
law 21408
subst 21380 21253 21266 21407 21409
* 1 21255
= 21256 21411
subst 21412 276 12845 19499 21259
subst 21265 21378 21267 21410 21413
subst 21265 21267 21263 21377 21414
subst 21264 21254 21263 21415 21259
+ 5 6869
* 3555 21417
+ 17 1381
* 12845 21419
= 21420 1
+ 6880 6874
+ 21417 21422
+ 1383 20879
+ 21419 21424
= 21425 1
+ 6869 21422
+ 5 21427
+ 1381 21424
+ 17 21429
= 21430 25
= 21429 1
+ 6880 21287
+ 1381 20879
+ 1383 21434
= 21435 20489
refl 21433
law 21437
subst 21436 21287 21261 21291 21438
+ 1381 20489
+ 1383 20461
= 21440 21441
+ 3236 8
+ 3236 1
+ 5 21444
= 21443 21445
all 21446
spec 34 6869 4453
spec 21447 6880 21448
spec 21442 6874 21449
subst 21432 21433 21262 21439 21450
refl 21428
law 21452
subst 21431 21427 21262 21451 21453
+ 21419 1
+ 17 20461
= 21455 21456
spec 18421 6869 18422
spec 21457 21422 21458
subst 21426 21428 21263 21454 21459
* 51 21417
* 17 21417
+ 21461 21462
* 51 21419
* 127 21419
+ 21464 21465
= 21466 1
+ 21417 21462
+ 21419 21465
= 21469 21455
= 21465 1
+ 69 20915
* 127 1381
+ 707 21473
= 21474 1
+ 6880 20915
+ 1383 21473
= 21477 20489
= 21473 1
* 6880 127
spec 20554 127 20555
* 707 142
= 21482 6890
refl 20925
law 21484
subst 21483 69 6880 20683 21485
= 1 21482
spec 20823 127 20824
subst 21487 20925 20915 21488 21485
subst 21479 20925 21480 21486 21489
subst 21479 21480 6874 21481 21490
refl 21476
law 21492
subst 21478 20915 6874 21491 21493
+ 1 21473
= 21474 21495
refl 21472
law 21497
subst 21496 69 6880 20683 21498
subst 21475 21476 21422 21494 21499
* 127 25
+ 707 498
= 21501 21502
spec 19342 5 19343
spec 21503 6869 21504
subst 21471 21472 21422 21500 21505
refl 21468
law 21507
subst 21470 21462 21422 21506 21508
+ 1 21465
= 21466 21510
= 21464 1
+ 373 20590
* 51 1381
+ 10773 21514
= 21515 1
+ 5 20590
+ 17 21514
= 21518 25
spec 56 6869 4453
refl 21517
law 21521
subst 21519 20590 6869 21520 21522
+ 1 21514
= 21515 21524
refl 21513
law 21526
subst 21525 373 5 19911 21527
subst 21516 21517 21417 21523 21528
spec 19918 6869 19919
subst 21512 21513 21417 21529 21530
refl 21463
law 21532
subst 21511 21461 21417 21531 21533
subst 21467 21468 21423 21509 21534
spec 21399 21417 21400
subst 21421 21463 21423 21535 21536
subst 21421 21423 21263 21460 21537
* 3555 21106
* 12845 21097
= 21540 19992
= 21097 1
* 12845 5
* 12875 17
= 21544 1
+ 373 163
+ 10773 161
= 21547 1
+ 5 163
+ 17 161
= 21550 25
refl 21549
law 21552
subst 21551 163 6869 19852 21553
+ 1 161
= 21547 21555
refl 21546
law 21557
subst 21556 373 5 19911 21558
subst 21548 21549 21417 21554 21559
spec 20012 5 20013
subst 21545 21546 21417 21560 21561
= 21097 6870
refl 21106
law 21564
subst 21563 276 12845 19499 21565
subst 21542 21543 21417 21562 21566
refl 21539
law 21568
subst 21541 21106 21417 21567 21569
* 1 21097
= 21250 21571
refl 21244
law 21573
subst 21572 183 3555 13026 21574
subst 21252 21539 21418 21570 21575
subst 21252 21418 21263 21538 21576
subst 21252 21263 21254 21416 21577
subst 21252 21254 15975 21260 21578
subst 21251 21244 15975 21579 21574
* 17474 1
= 21581 21124
= 1 21247
= 21247 1
* 934 276
* 21585 15975
* 405 253
* 21587 17474
* 1 17474
= 21588 21589
spec 14614 276 14615
refl 21586
law 21592
subst 21590 21585 15975 21591 21593
= 1 21588
* 21587 1
* 405 264
= 21596 21597
spec 14677 276 14678
spec 21598 15975 21599
subst 21595 21586 21245 21600 21593
subst 21584 21586 21064 21594 21601
refl 21245
law 21603
subst 21583 21245 21064 21602 21604
refl 21065
law 21606
subst 21582 21064 21245 21605 21607
subst 21249 15975 21244 21580 21608
* 21097 1
* 406 21610
* 21250 1616
= 21611 21612
* 471 59
* 261 3850
= 21614 21615
all 21616
* 14978 59
* 3341 70
= 21618 21619
all 21620
all 21621
spec 2961 183 4453
spec 21622 934 21623
spec 21617 21106 21624
spec 21613 21107 21625
subst 21243 21246 21065 21609 21626
refl 21128
law 21628
subst 21242 21128 21065 21627 21629
refl 21122
law 21631
subst 21241 21065 21128 21630 21632
subst 21127 21130 21113 21239 21633
+ 21119 1
= 21120 21635
refl 21118
law 21637
subst 21636 21063 21066 4453 21638
subst 21121 21122 21113 21634 21639
+ 21099 1
* 17475 21641
+ 21119 21217
= 21642 21643
* 21087 8
+ 21088 21223
= 21645 21646
all 21647
spec 74 15976 4453
spec 21648 21108 21649
spec 21644 1 21650
subst 21116 21118 21113 21640 21651
mp 21114 21115 21652
intro 21653
mp 21105 21110 21654
intro 21655
mp 21096 4453 21656
intro 21657
gen 21658
mp 21069 21085 21659
intro 21660
dne 21661
mp 21062 4453 21662
intro 21663
gen 21664
mp 20983 21053 21665
intro 21666
dne 21667
mp 20980 4453 21668
intro 21669
gen 21670
mp 248 4453 21671
intro 21672
dne 21673
intro 21674
intro 21675
intro 21676
intro 21677
gen 21678
gen 21679
gen 21680
gen 21681
mp 2989 20970 21682
intro 21683
* 669 69
= 21685 1
* 127 83
* 127 69
* 142 21688
= 21689 1
* 127 6882
* 161 163
= 1 21692
spec 21318 70 21319
refl 2957
law 21695
subst 21693 2957 21691 21694 21696
= 21689 636
= 21688 1
* 17 163
= 1 21700
= 21700 1
= 21700 70
refl 6882
law 21704
subst 21703 70 6870 20540 21705
subst 21702 20913 20778 20934 21706
subst 21701 6882 20778 21707 21705
* 17 64
= 21292 1
* 1 69
= 21301 59
refl 21711
law 21713
subst 21712 69 6880 20683 21714
* 6870 5
spec 20532 5 20533
* 70 5
= 21309 6870
refl 21718
law 21720
subst 21719 70 6870 20540 21721
= 1 21309
spec 6923 5 20545
subst 21723 21718 21709 21724 21721
subst 21710 21718 21716 21722 21725
subst 21710 21716 21711 21717 21726
subst 21710 21711 20778 21715 21727
= 21688 498
refl 83
law 21730
subst 21729 59 64 6901 21731
subst 21699 21709 20778 21728 21732
subst 21699 20778 6882 21708 21733
refl 21687
law 21735
subst 21698 83 6882 21734 21736
subst 21690 21691 2957 21697 21737
spec 19832 59 19833
subst 21686 21687 2957 21738 21739
gen 21740
gen 21741
gen 21742
gen 21743
mp 2962 21684 21744
intro 21745
* 183 1
* 17 495
s 21748
= 21747 21749
imp 21750 89
all 21751
imp 21752 89
s 59
* 6 21754
= 21755 2949
spec 21751 21754 4453
s 64
* 208 21758
* 1 13862
s 21760
= 21759 21761
* 6 5
s 21763
* 13869 21764
= 21765 1
+ 13862 21760
+ 13862 21767
+ 13862 21768
+ 1 21769
+ 1 21770
+ 1 21771
+ 51 21772
+ 51 21773
* 208 14018
s 21775
* 6 2379
s 21777
= 1 21778
= 21778 1
+ 21773 51
+ 2376 2948
+ 2376 21782
+ 2376 21783
+ 5 21784
+ 5 21785
+ 5 21786
+ 51 21787
+ 21788 51
= 21789 1
+ 21772 51
+ 51 21791
+ 21787 51
+ 51 21793
= 21794 558
= 21793 1
+ 51 21771
+ 1 21797
spec 19948 21771 19950
+ 21771 51
+ 1 21800
+ 21786 51
+ 5 21802
= 21803 8
= 21802 1
+ 51 21770
+ 1 21806
spec 19948 21770 19950
+ 21770 51
+ 1 21809
+ 21785 51
+ 5 21811
= 21812 8
= 21811 1
+ 51 21769
+ 1 21815
spec 19948 21769 19950
+ 21769 51
+ 1 21818
+ 21784 51
+ 5 21820
= 21821 8
= 21820 1
+ 51 21768
+ 13862 21824
+ 2376 558
+ 51 2385
= 21826 21827
+ 495 8
+ 5 2499
= 21829 21830
all 21831
spec 34 13862 4453
spec 21832 51 21833
spec 21828 21768 21834
+ 21768 51
+ 13862 21836
+ 21783 51
+ 2376 21838
= 21839 2385
= 21838 1
+ 51 21767
+ 13862 21842
spec 21828 21767 21834
+ 21767 51
+ 13862 21845
+ 21782 51
+ 2376 21847
= 21848 2385
= 21847 1
+ 51 21760
+ 13862 21851
spec 21828 21760 21834
+ 21760 51
+ 13862 21854
+ 2948 51
+ 2376 21856
= 21857 2385
+ 2948 1
+ 1 2948
= 21859 21860
spec 15 21760 4453
spec 21861 51 21862
refl 21855
law 21864
subst 21858 21854 21851 21863 21865
+ 21782 1
+ 2376 21859
= 21867 21868
+ 495 5
+ 21870 1
= 21871 21829
all 21872
spec 23 13862 4453
spec 21873 21760 21874
spec 21869 51 21875
subst 21850 21855 21852 21866 21876
subst 21850 21852 21842 21853 21877
refl 21846
law 21879
subst 21849 21845 21842 21878 21880
+ 21783 1
+ 2376 21867
= 21882 21883
spec 21873 21767 21874
spec 21884 51 21885
subst 21841 21846 21843 21881 21886
subst 21841 21843 21824 21844 21887
refl 21837
law 21889
subst 21840 21836 21824 21888 21890
+ 21784 1
+ 2376 21882
= 21892 21893
spec 21873 21768 21874
spec 21894 51 21895
subst 21823 21837 21825 21891 21896
subst 21823 21825 21815 21835 21897
refl 21819
law 21899
subst 21822 21818 21815 21898 21900
+ 21785 1
+ 5 21892
= 21902 21903
spec 22 21769 18463
spec 21904 51 21905
subst 21814 21819 21816 21901 21906
subst 21814 21816 21806 21817 21907
refl 21810
law 21909
subst 21813 21809 21806 21908 21910
+ 21786 1
+ 5 21902
= 21912 21913
spec 22 21770 18463
spec 21914 51 21915
subst 21805 21810 21807 21911 21916
subst 21805 21807 21797 21808 21917
refl 21801
law 21919
subst 21804 21800 21797 21918 21920
+ 21787 1
+ 5 21912
= 21922 21923
spec 22 21771 18463
spec 21924 51 21925
subst 21796 21801 21798 21921 21926
subst 21796 21798 21773 21799 21927
refl 21792
law 21929
subst 21795 21791 21773 21928 21930
+ 21788 1
+ 51 21922
= 21932 21933
spec 5016 21772 5017
spec 21934 51 21935
subst 21790 21792 21774 21931 21936
s 21773
= 1 21789
+ 21773 0
s 21940
+ 21788 0
s 21942
= 21943 208
add0 21773
law 21945
refl 21941
law 21947
subst 21944 21940 21773 21946 21948
addS 21773 0
law 21950
subst 21790 21941 21938 21949 21951
refl 21781
law 21953
subst 21939 21781 21938 21952 21954
= 21778 208
= 21777 1
* 558 13875
* 5012 14000
= 21959 1
+ 1 21768
+ 13875 21961
+ 5 21783
+ 14000 21963
= 21964 1
+ 13874 21961
+ 51 21966
+ 13999 21963
+ 51 21968
= 21969 558
= 21968 1
+ 13873 21961
+ 1 21972
+ 13998 21963
+ 5 21974
= 21975 8
= 21974 1
+ 13862 21961
+ 1 21978
+ 2376 21963
+ 5 21980
= 21981 8
+ 2376 8
+ 5 2385
= 21983 21984
spec 21832 1 21833
spec 21985 21768 21986
refl 21979
law 21988
subst 21982 21978 21770 21987 21989
+ 13998 1
= 21991 21984
spec 22 13862 18463
spec 21992 21961 21993
subst 21977 21979 21771 21990 21994
refl 21973
law 21996
subst 21976 21972 21771 21995 21997
+ 13999 1
+ 5 21991
= 21999 22000
spec 22 13873 18463
spec 22001 21961 22002
subst 21971 21973 21772 21998 22003
refl 21967
law 22005
subst 21970 21966 21772 22004 22006
+ 51 21999
= 14002 22008
spec 5016 13874 5017
spec 22009 21961 22010
subst 21965 21967 21773 22007 22011
* 51 13875
* 1 13875
+ 22013 22014
* 51 14000
* 5 14000
+ 22016 22017
= 22018 1
+ 13875 22014
+ 14000 22017
= 22021 14002
= 22017 1
* 1 13874
+ 52 22024
* 5 13999
+ 14036 22026
= 22027 1
+ 1 22024
+ 5 22026
= 22030 8
= 22026 1
* 1 13873
+ 13862 22033
* 5 13998
+ 2376 22035
= 22036 2385
* 5 8
+ 2376 59
= 22038 22039
spec 73 1 14046
spec 22040 13862 22041
refl 22034
law 22043
subst 22037 22033 21767 22042 22044
spec 22040 13873 22041
subst 22032 22034 21768 22045 22046
refl 22029
law 22048
subst 22031 22024 21768 22047 22049
+ 1 22026
= 22027 22051
refl 22025
law 22053
subst 22052 52 1 14039 22054
subst 22028 22029 21961 22050 22055
spec 14045 13874 14047
subst 22023 22025 21961 22056 22057
refl 22020
law 22059
subst 22022 22014 21961 22058 22060
+ 1 22017
= 22018 22062
= 22016 1
* 51 13874
+ 2364 22065
* 51 13999
+ 2364 22067
= 22068 1
+ 51 22065
+ 51 22067
= 22071 558
= 22067 1
* 51 13873
+ 55 22074
* 51 13998
+ 373 22076
= 22077 1
+ 1 22074
+ 5 22076
= 22080 8
= 22076 1
* 51 13862
+ 55 22083
* 51 2376
+ 373 22085
= 22086 1
+ 1 22083
+ 5 22085
= 22089 8
spec 56 13862 4453
refl 22088
law 22092
subst 22090 22083 13862 22091 22093
+ 1 22085
= 22086 22095
refl 22084
law 22097
subst 22096 55 1 13901 22098
subst 22087 22088 13873 22094 22099
spec 10444 1 10445
spec 10443 13862 22101
subst 22082 22084 13873 22100 22102
refl 22079
law 22104
subst 22081 22074 13873 22103 22105
+ 1 22076
= 22077 22107
refl 22075
law 22109
subst 22108 55 1 13901 22110
subst 22078 22079 13874 22106 22111
spec 10443 13873 22101
subst 22073 22075 13874 22112 22113
refl 22070
law 22115
subst 22072 22065 13874 22114 22116
+ 1 22067
= 22068 22118
refl 22066
law 22120
subst 22119 2364 51 5065 22121
subst 22069 22070 13875 22117 22122
spec 10440 13874 10446
subst 22064 22066 13875 22123 22124
refl 22015
law 22126
subst 22063 22013 13875 22125 22127
subst 22019 22020 21962 22061 22128
spec 10463 13875 13905
subst 21960 22015 21962 22129 22130
subst 21960 21962 21773 22012 22131
* 558 14018
* 5012 2379
= 22134 10461
refl 22133
law 22136
subst 22135 14018 13875 14091 22137
* 1 2379
= 21777 22139
refl 21775
law 22141
subst 22140 208 558 13979 22142
subst 21957 22133 21958 22138 22143
subst 21957 21958 21773 22132 22144
refl 21776
law 22146
subst 21956 21775 21773 22145 22147
subst 21780 21938 21781 21955 22148
subst 21780 21781 21774 21937 22149
subst 21779 21776 21774 22150 22147
+ 51 13873
* 5010 22152
+ 51 13998
* 13885 22154
= 22155 1
+ 1 21961
+ 51 22157
+ 22152 22158
+ 5 21963
+ 51 22160
+ 22154 22161
= 22162 1
+ 13873 22158
+ 51 22164
+ 13998 22161
+ 51 22166
= 22167 558
= 22166 1
+ 13862 22158
+ 1 22170
+ 2376 22161
+ 5 22172
= 22173 8
= 22172 1
+ 13862 22157
+ 51 22176
+ 2376 22160
+ 51 22178
= 22179 558
= 22178 1
spec 21985 21961 21986
subst 22181 21979 21771 21990 22182
refl 22177
law 22184
subst 22180 22176 21771 22183 22185
spec 21828 22157 21834
subst 22175 22177 21797 22186 22187
refl 22171
law 22189
subst 22174 22170 21797 22188 22190
spec 21992 22158 21993
subst 22169 22171 21798 22191 22192
subst 22169 21798 21773 21799 22193
refl 22165
law 22195
subst 22168 22164 21773 22194 22196
+ 22154 1
+ 51 21991
= 22198 22199
spec 5016 13873 5017
spec 22200 22158 22201
subst 22163 22165 21774 22197 22202
* 51 22152
* 558 22152
+ 22204 22205
* 51 22154
* 5012 22154
+ 22207 22208
= 22209 1
+ 22152 22205
+ 22154 22208
= 22212 22198
= 22208 1
+ 1 21767
+ 22152 22215
+ 5 21782
+ 22154 22217
= 22218 1
+ 13873 22215
+ 51 22220
+ 13998 22217
+ 51 22222
= 22223 558
= 22222 1
+ 13862 22215
+ 1 22226
+ 2376 22217
+ 5 22228
= 22229 8
spec 21985 21767 21986
refl 22227
law 22232
subst 22230 22226 21961 22231 22233
spec 21992 22215 21993
subst 22225 22227 22157 22234 22235
refl 22221
law 22237
subst 22224 22220 22157 22236 22238
spec 22200 22215 22201
subst 22219 22221 22158 22239 22240
* 1 22152
+ 22204 22242
* 5 22154
+ 22207 22244
= 22245 1
+ 22152 22242
+ 22154 22244
= 22248 22198
= 22244 1
+ 52 22033
+ 14036 22035
= 22252 1
+ 1 22033
+ 5 22035
= 22255 8
refl 22254
law 22257
subst 22256 22033 21767 22042 22258
+ 1 22035
= 22252 22260
refl 22251
law 22262
subst 22261 52 1 14039 22263
subst 22253 22254 22215 22259 22264
spec 14045 13873 14047
subst 22250 22251 22215 22265 22266
refl 22247
law 22268
subst 22249 22242 22215 22267 22269
+ 1 22244
= 22245 22271
= 22207 1
+ 2364 22074
+ 2364 22076
= 22275 1
+ 51 22074
+ 51 22076
= 22278 558
refl 22277
law 22280
subst 22279 22074 13873 22103 22281
= 22275 22107
refl 22274
law 22284
subst 22283 2364 51 5065 22285
subst 22276 22277 22152 22282 22286
spec 10440 13873 10446
subst 22273 22274 22152 22287 22288
refl 22243
law 22290
subst 22272 22204 22152 22289 22291
subst 22246 22247 22216 22270 22292
spec 10463 22152 13905
subst 22214 22243 22216 22293 22294
subst 22214 22216 22158 22241 22295
refl 22211
law 22297
subst 22213 22205 22158 22296 22298
+ 1 22208
= 22209 22300
refl 22206
law 22302
subst 22301 22204 22152 22289 22303
subst 22210 22211 22159 22299 22304
spec 13919 22152 13920
subst 22156 22206 22159 22305 22306
subst 22156 22159 21774 22203 22307
* 208 1
s 22309
* 5010 22310
* 13885 21764
= 22312 13917
= 21764 1
+ 13873 51
+ 13998 51
= 22316 1
+ 51 13862
+ 1 22318
spec 19948 13862 19950
+ 13862 51
+ 1 22321
+ 2376 51
+ 5 22323
= 22324 8
= 2385 13899
spec 15 13862 4453
spec 22326 51 22327
refl 22322
law 22329
subst 22325 22321 22318 22328 22330
spec 21992 51 21993
subst 22317 22322 22319 22331 22332
subst 22317 22319 22152 22320 22333
s 13873
= 1 22316
+ 13873 0
s 22337
+ 13998 0
s 22339
= 22340 208
add0 13873
law 22342
refl 22338
law 22344
subst 22341 22337 13873 22343 22345
addS 13873 0
law 22347
subst 22317 22338 22335 22346 22348
refl 22315
law 22350
subst 22336 22315 22335 22349 22351
= 21764 208
= 21763 1
= 21763 64
refl 22309
law 22356
subst 22355 208 558 13979 22357
subst 22354 13888 13873 13907 22358
refl 22310
law 22360
subst 22353 22309 13873 22359 22361
subst 22314 22335 22315 22352 22362
subst 22314 22315 22152 22334 22363
refl 22311
law 22365
subst 22313 22310 22152 22364 22366
* 1 21764
= 21765 22368
* 13876 22310
refl 22370
law 22371
subst 22369 13876 5010 13984 22372
subst 21766 22311 22153 22367 22373
subst 21766 22153 21774 22308 22374
subst 21766 21774 21776 22151 22375
subst 21762 208 5 13868 22376
mp 21756 21757 22377
intro 22378
mp 21753 4453 22379
intro 22380
gen 22381
mp 211 13838 22382
intro 22383
dne 22384
intro 22385
gen 22386
mp 2955 21746 22387
intro 22388
imp 331 89
all 22390
+ 3034 5
= 22392 17
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
imp 355 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
spec 1292 13865 4453
spec 22402 17 22403
imp 363 89
all 22405
imp 22406 89
spec 22405 1 4453
= 22392 255
imp 22409 89
all 22410
imp 22411 89
imp 22412 89
imp 355 22413
imp 22414 89
imp 22415 363
* 2569 1
+ 22417 5
= 22418 934
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
imp 2573 22423
imp 22424 89
imp 22425 2582
all 22426
= 324 405
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
imp 313 22432
imp 22433 89
= 405 315
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
imp 313 22439
imp 22440 89
imp 22434 22441
all 22442
all 22443
spec 2940 127 4453
spec 22444 17 22445
spec 22427 5 22446
spec 22416 1 22447
mp 331 22448 4453
mp 322 22408 22449
intro 22450
mp 22407 4453 22451
intro 22452
gen 22453
mp 22391 22404 22454
intro 22455
dne 22456
gen 22457
gen 22458
gen 22459
mp 2947 22389 22460
intro 22461
mp 313 4453 4453
intro 22463
intro 22464
mp 330 4453 22465
intro 22466
dne 22467
mp 313 4453 22468
mp 328 4453 4453
intro 22470
intro 22471
mp 330 4453 22472
intro 22473
dne 22474
spec 346 1 4453
= 255 1
+ 17917 17
= 22478 42
= 3034 343
spec 66 309 4453
spec 22480 1 22481
refl 324
law 22483
subst 22479 323 314 22482 22484
= 1 22478
subst 22486 324 142 4453 22484
subst 22477 324 315 22485 22487
mp 316 22476 22488
intro 22489
mp 348 4453 22490
intro 22491
gen 22492
mp 327 22475 22493
intro 22494
dne 22495
mp 319 22469 22496
intro 22497
intro 22498
gen 22499
gen 22500
gen 22501
gen 22502
mp 2941 22462 22503
intro 22504
= 8 276
imp 22506 89
all 22507
imp 22508 89
imp 22509 587
imp 562 22510
all 22511
imp 22512 2926
imp 22513 89
imp 22514 89
imp 562 22515
imp 22516 89
imp 22517 89
all 22518
imp 22519 89
imp 2934 22520
all 22521
imp 1735 587
imp 562 22523
all 22524
imp 22525 215
imp 22526 89
imp 22527 89
imp 562 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
ind 2934
= 59 183
imp 22535 89
all 22536
imp 22537 89
imp 1735 22538
imp 562 22539
all 22540
imp 117 89
imp 22541 22542
imp 22543 89
imp 22544 89
imp 1280 22545
imp 22546 89
spec 22531 208 4453
mp 1280 4453 20985
= 558 0
imp 22550 89
all 22551
imp 22552 89
spec 196 0 4453
spec 11245 1 11246
spec 11244 0 22555
mp 562 22556 4453
mp 1735 22557 4453
mp 22553 22554 22558
intro 22559
dne 22560
intro 22561
intro 22562
gen 22563
mp 22541 4453 22564
mp 117 22565 17807
intro 22566
mp 22544 22549 22567
intro 22568
mp 22547 22548 22569
intro 22570
mp 22533 22534 22571
= 8 253
imp 22573 89
all 22574
imp 22575 89
imp 22576 587
imp 562 22577
all 22578
imp 3111 89
imp 22579 22580
imp 22581 89
imp 22582 89
imp 562 22583
imp 22584 89
imp 22585 89
all 22586
imp 22587 89
* 5 183
= 558 22589
imp 22590 89
all 22591
imp 22592 89
* 17 276
= 59 22594
imp 22595 89
all 22596
imp 22597 89
imp 22509 22598
imp 562 22599
all 22600
= 128 22589
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
imp 22601 22606
imp 22607 89
imp 22608 89
imp 22593 22609
imp 22610 89
spec 22586 14085 4453
= 558 183
imp 22613 89
all 22614
imp 22615 89
spec 2917 1 4453
spec 2916 6 22617
mp 562 22618 4453
spec 1280 5 4453
mp 22616 22619 22620
mp 22593 4453 22621
= 1 183
imp 22623 89
= 70 163
imp 22625 89
all 22626
imp 22627 89
imp 2028 22628
spec 2821 1 4453
spec 2820 5 22630
spec 22629 183 22631
imp 2966 620
imp 562 22633
spec 22634 1 4453
mp 562 22635 4453
spec 1808 17 20310
spec 224 183 20308
mp 22509 22638 4453
mp 22624 22639 4453
mp 293 22637 22640
mp 2922 22636 22641
mp 587 22632 22642
mp 22598 4453 22643
intro 22644
= 64 22589
spec 22596 5 4453
= 6870 22594
subst 603 1 183 4453 4974
* 1 276
= 281 22650
spec 66 183 4453
spec 22651 5 22652
subst 22648 183 1 22649 22653
mp 22646 22647 22654
intro 22655
mp 22598 4453 22656
intro 22657
mp 22624 22645 22658
intro 22659
dne 22660
intro 22661
intro 22662
gen 22663
mp 22601 4453 22664
= 8 22589
imp 22666 89
all 22667
imp 22668 89
spec 17012 1 17013
spec 17982 14085 22670
mp 136 22671 4453
spec 568 1 4453
spec 567 6 22673
mp 22616 22674 22620
mp 22669 22672 22675
mp 22605 22665 22676
intro 22677
mp 22608 22622 22678
intro 22679
mp 22611 22612 22680
intro 22681
intro 22682
mp 136 4453 4453
intro 22684
intro 22685
mp 2927 4453 22686
intro 22687
dne 22688
mp 136 22683 22689
intro 22690
mp 2925 4453 4453
intro 22692
intro 22693
mp 2927 4453 22694
intro 22695
dne 22696
mp 2925 22691 22697
intro 22698
mp 2928 4453 4453
intro 22700
intro 22701
mp 2930 4453 22702
intro 22703
dne 22704
mp 2928 22699 22705
intro 22706
mp 2930 4453 17168
intro 22708
dne 22709
mp 562 22707 22710
intro 22711
mp 2931 22712 4453
mp 22588 4453 22713
intro 22714
gen 22715
mp 2933 4453 22716
intro 22717
dne 22718
intro 22719
gen 22720
mp 22522 22572 22721
gen 22722
mp 2936 22505 22723
intro 22724
+ 2364 1
= 22726 69
imp 22727 89
all 22728
imp 22729 89
= 22726 5
imp 22731 89
all 22732
imp 22733 89
imp 22734 562
imp 2368 22735
spec 11245 2364 11246
spec 22736 59 22737
= 51 2364
imp 13818 562
spec 125 51 4453
spec 22740 2364 22741
= 1 2364
refl 2364
law 22744
subst 22743 2364 51 5065 22745
mp 22739 22742 22746
mp 2368 22738 22747
= 22726 163
imp 22749 89
all 22750
imp 22751 89
imp 562 22752
imp 702 22753
= 18051 634
imp 22755 89
all 22756
imp 22757 89
imp 123 22758
imp 2696 22759
all 22760
spec 18066 5 18067
spec 22761 51 22762
spec 22754 1 22763
mp 1307 22764 4453
mp 562 22765 4453
mp 22730 22748 22766
intro 22767
intro 22768
gen 22769
gen 22770
mp 2918 22725 22771
intro 22772
= 51 380
imp 22774 89
all 22775
imp 22776 89
imp 22777 89
imp 378 22778
imp 22779 89
= 51 315
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
imp 313 22785
imp 22786 89
s 6944
+ 22788 1
= 22789 2880
imp 22790 89
all 22791
imp 22792 89
+ 2885 6944
= 51 22794
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 22793 22799
imp 22800 89
imp 22787 22801
imp 2874 22802
all 22803
all 22804
imp 22780 89
imp 22805 22806
imp 22807 89
imp 22808 89
imp 22780 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
spec 2907 51 4453
s 2364
= 372 22816
imp 22817 89
all 22818
imp 22819 89
* 1 22816
+ 22821 51
= 51 22822
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
imp 22820 22827
imp 22828 89
* 183 51
s 22830
= 7 22831
imp 22832 89
all 22833
imp 22834 89
* 1 22831
+ 22836 5
= 51 22837
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
imp 22835 22842
imp 22843 89
s 6869
+ 22845 1
* 2878 51
s 22847
= 22846 22848
imp 22849 89
all 22850
imp 22851 89
* 1 22848
+ 22853 6869
= 51 22854
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
imp 22852 22859
imp 22860 89
imp 22844 22861
imp 2874 22862
all 22863
all 22864
imp 22829 89
imp 22865 22866
imp 22867 89
imp 22868 89
imp 22829 22869
imp 22870 89
spec 22812 51 4453
+ 371 0
= 22873 22816
spec 22818 0 4453
= 22873 1
= 1 22816
= 22816 1
= 22816 208
refl 22816
law 22880
subst 22879 2364 51 5065 22881
subst 22878 371 5000 5050 22882
subst 22877 22816 5000 22883 22881
= 22873 13963
refl 22873
law 22886
subst 22885 371 5000 5050 22887
subst 22876 5023 5000 5027 22888
subst 22876 5000 22816 22884 22889
mp 22874 22875 22890
intro 22891
mp 22820 4453 22892
* 0 22816
+ 22894 51
= 51 22895
spec 22824 0 4453
= 1 22895
= 22895 1
+ 0 51
spec 3 51 4453
= 22895 13928
= 22894 1
* 0 5000
spec 49 5000 4453
= 22894 48
refl 22894
law 22907
subst 22906 22816 5000 22883 22908
subst 22903 22904 0 22905 22909
refl 22895
law 22911
subst 22902 22894 0 22910 22912
subst 22899 22900 51 22901 22913
subst 22898 22895 51 22914 22912
mp 22896 22897 22915
intro 22916
mp 22826 22893 22917
intro 22918
mp 22829 4453 22919
mp 22865 4453 17263
mp 22829 22921 22919
intro 22922
mp 22868 22920 22923
intro 22924
mp 22871 22872 22925
intro 22926
mp 22814 22815 22927
intro 22928
gen 22929
mp 2910 22773 22930
intro 22931
intro 13828
gen 22933
mp 2870 22932 22934
intro 22935
mp 1745 4453 11124
intro 22937
intro 22938
intro 22939
intro 22940
gen 22941
gen 22942
gen 22943
mp 2868 22936 22944
intro 22945
imp 2785 587
imp 587 2785
imp 22948 89
imp 22947 22949
= 59 4707
imp 22951 89
all 22952
imp 22953 89
imp 22954 620
imp 620 22954
imp 22956 89
imp 22955 22957
imp 22958 89
imp 11086 22959
imp 11090 2634
imp 2634 11090
imp 22962 89
imp 22961 22963
imp 22964 89
imp 2825 22965
all 22966
spec 2837 5 4453
spec 22967 17 22968
spec 22960 1 22969
mp 2841 22970 4453
mp 22947 4453 4453
intro 22972
intro 22973
mp 22950 22971 22974
intro 22975
dne 22976
subst 573 69 6880 20683 4453
mp 2785 22977 22978
intro 22979
mp 2842 4453 22980
= 1 707
refl 69
law 22983
subst 22982 69 6880 20683 22984
spec 22629 17 22631
mp 587 22986 4453
subst 573 6880 69 22985 22987
intro 22988
mp 2843 22981 22989
intro 22990
intro 22991
gen 22992
gen 22993
gen 22994
mp 2850 22946 22995
intro 22996
= 59 163
imp 22998 89
all 22999
imp 23000 89
imp 620 595
imp 587 23002
all 23003
imp 23004 89
imp 2802 23005
imp 23006 89
imp 23007 89
imp 97 23008
imp 23009 89
= 55 127
imp 23011 89
all 23012
imp 23013 89
imp 2634 595
imp 620 23015
all 23016
imp 23017 89
imp 23014 23018
imp 23019 89
imp 23020 89
imp 2802 23021
imp 23022 89
= 59 669
imp 23024 89
all 23025
imp 23026 89
* 142 51
= 59 23028
imp 23029 89
all 23030
imp 23031 89
imp 23027 23032
imp 11090 23033
imp 23023 23034
= 55 142
imp 23036 89
all 23037
imp 23038 89
imp 1569 595
imp 2634 23040
all 23041
imp 23042 89
imp 23039 23043
imp 23044 89
imp 23045 89
imp 23014 23046
imp 23047 89
= 59 4871
imp 23049 89
all 23050
imp 23051 89
imp 2781 23052
imp 2785 23053
imp 23048 23054
all 23055
imp 1554 2634
imp 1569 23057
all 23058
imp 23059 89
imp 2759 23060
imp 23061 89
imp 23062 89
imp 2763 23063
imp 23064 89
imp 2777 2785
imp 2781 23066
imp 23065 23067
all 23068
all 23069
spec 2792 1 4453
spec 2791 5 23071
spec 23070 51 23072
spec 23056 17 23073
spec 23035 1 23074
spec 2813 1 4453
spec 2812 5 23076
mp 2825 23077 4453
mp 23010 23075 23078
= 6870 70
spec 22999 17 4453
= 1 163
refl 70
law 23083
subst 23082 70 6870 20540 23084
mp 23080 23081 23085
intro 23086
mp 23001 23079 23087
mp 2829 23088 4453
subst 573 4871 17 13423 23089
intro 23090
mp 2830 4453 23091
= 70 142
imp 23093 89
all 23094
imp 23095 89
= 70 634
imp 23097 89
all 23098
imp 23099 89
imp 23096 23100
spec 2820 17 22630
spec 23101 5 23102
mp 620 23103 4453
intro 23104
mp 2831 23092 23105
intro 23106
intro 23107
gen 23108
gen 23109
gen 23110
mp 2838 22997 23111
intro 23112
= 636 707
imp 23114 89
all 23115
imp 23116 89
* 127 64
= 23118 69
spec 23115 64 4453
* 142 6880
= 23121 1
* 498 5
* 634 17
= 23124 6870
refl 23123
law 23126
subst 23125 498 17 4453 23127
= 1 23124
spec 6960 5 6966
subst 23129 23123 23118 23130 23127
subst 23122 23123 69 23128 23131
mp 23119 23120 23132
intro 23133
mp 23117 4453 23134
intro 23135
gen 23136
mp 1244 4453 23137
intro 23138
dne 23139
intro 23140
gen 23141
gen 23142
gen 23143
mp 2822 23113 23144
intro 23145
spec 97 5 4453
mp 2802 4453 23147
spec 97 1 4453
mp 97 4453 23149
spec 2794 1 4453
spec 1469 51 23151
spec 11082 1 4453
mp 620 23153 4453
mp 587 23154 4453
mp 466 23152 23155
intro 23156
intro 23157
gen 23158
mp 2805 23150 23159
intro 23160
mp 2808 23148 23161
intro 23162
intro 23163
gen 23164
gen 23165
mp 2814 23146 23166
intro 23167
spec 92 5 4453
subst 1745 5 1 4453 23169
intro 23170
gen 23171
gen 23172
mp 2795 23168 23173
intro 23174
= 59 15584
imp 23176 89
all 23177
imp 23178 89
= 59 3236
imp 23180 89
all 23181
imp 23182 89
* 142 405
= 59 23184
imp 23185 89
all 23186
imp 23187 89
= 59 6983
imp 23189 89
all 23190
imp 23191 89
imp 23192 587
imp 23188 23193
all 23194
imp 23195 89
imp 23183 23196
imp 23197 89
imp 23198 89
imp 23179 23199
imp 23200 89
imp 23201 89
all 23202
* 255 412
= 59 23204
imp 23205 89
all 23206
imp 23207 89
imp 23208 2635
all 23209
imp 23210 89
imp 587 23211
imp 23212 89
imp 23213 89
imp 23188 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
spec 2734 6944 4453
spec 23219 6869 23220
= 70 4707
imp 23222 89
all 23223
imp 23224 89
= 498 3236
imp 23226 89
all 23227
imp 23228 89
= 498 15584
imp 23230 89
all 23231
imp 23232 89
mp 23198 4453 4453
intro 23234
intro 23235
mp 23200 4453 23236
intro 23237
dne 23238
mp 23195 4453 4453
intro 23240
intro 23241
mp 23197 23239 23242
intro 23243
dne 23244
spec 23194 17 23245
= 2773 2773
spec 23231 255 4453
refl 2773
law 23249
mp 23247 23248 23250
intro 23251
mp 23233 23246 23252
= 1381 1381
spec 23227 142 4453
refl 1381
law 23256
mp 23254 23255 23257
intro 23258
mp 23229 23253 23259
= 498 5605
imp 23261 89
all 23262
imp 23263 89
= 70 5605
imp 23265 89
all 23266
imp 23267 89
imp 1745 11131
imp 2660 23269
= 1250 5
imp 23271 89
all 23272
imp 23273 89
imp 573 23274
imp 11147 23275
all 23276
spec 2739 17 4453
spec 23277 5 23278
spec 23270 4707 23279
= 498 6983
imp 23281 89
all 23282
imp 23283 89
= 498 23184
imp 23285 89
all 23286
imp 23287 89
= 59 7040
imp 23289 89
all 23290
imp 23291 89
imp 23292 620
imp 23208 23293
= 70 6983
imp 23295 89
all 23296
imp 23297 89
all 23294
imp 23299 89
imp 23298 23300
= 70 23184
imp 23302 89
all 23303
imp 23304 89
imp 23301 89
imp 23306 89
imp 23305 23307
mp 23306 4453 4453
intro 23309
intro 23310
mp 23308 4453 23311
intro 23312
dne 23313
mp 23299 4453 4453
intro 23315
intro 23316
mp 23301 23314 23317
intro 23318
dne 23319
spec 23294 17 23320
mp 23288 23321 4453
mp 23284 23322 4453
mp 1245 23280 23323
= 59 6392
imp 23325 89
all 23326
imp 23327 89
* 10898 1
= 23329 1248
imp 23330 89
all 23331
imp 23332 89
imp 573 23333
* 12608 1
= 23335 1397
imp 23336 89
all 23337
imp 23338 89
imp 573 23339
all 23340
spec 2748 127 4453
spec 23341 1 23342
spec 23334 142 23343
imp 3833 1554
imp 1195 23345
= 1250 934
imp 23347 89
all 23348
imp 23349 89
all 23346
imp 23351 89
imp 23350 23352
= 1250 405
imp 23354 89
all 23355
imp 23356 89
imp 23353 89
imp 23358 89
imp 23357 23359
mp 23358 4453 4453
intro 23361
intro 23362
mp 23360 4453 23363
intro 23364
dne 23365
mp 23351 4453 4453
intro 23367
intro 23368
mp 23353 23366 23369
intro 23370
dne 23371
spec 23346 1 23372
= 6958 23184
imp 23374 89
all 23375
imp 23376 89
imp 2690 89
imp 1944 89
imp 23333 573
imp 23379 23380
imp 8348 89
imp 23339 573
imp 23382 23383
all 23384
spec 2754 127 4453
spec 23385 1 23386
spec 23381 934 23387
mp 23378 23388 4453
= 1 634
refl 498
law 23391
subst 23390 498 5 4453 23392
mp 23305 4453 4453
intro 23394
intro 23395
mp 23308 4453 23396
intro 23397
dne 23398
subst 23208 5 498 23393 23399
mp 23377 23389 23400
mp 3833 23373 23401
= 6958 6983
imp 23403 89
all 23404
imp 23405 89
spec 23381 255 23387
mp 23378 23407 4453
mp 23298 4453 4453
intro 23409
intro 23410
mp 23301 23314 23411
intro 23412
dne 23413
subst 23292 5 498 23393 23414
mp 23406 23408 23415
mp 1554 23402 23416
mp 1569 23344 23417
subst 23328 498 5 4453 23418
mp 23268 23324 23419
mp 23264 4453 23420
intro 23421
gen 23422
mp 1744 23260 23423
intro 23424
dne 23425
mp 23225 4453 23426
intro 23427
gen 23428
mp 23203 23221 23429
intro 23430
dne 23431
mp 2785 4453 23432
intro 23433
= 1 1383
= 3368 0
subst 621 5 0 4453 4869
spec 49 17 4453
subst 23436 0 5 23437 23438
refl 6880
law 23440
subst 23435 6880 0 23439 23441
spec 102 1 4453
subst 573 0 6880 23442 23443
mp 2785 4453 23444
intro 23445
mp 2482 23434 23446
intro 23447
dne 23448
intro 23449
intro 23450
intro 23451
gen 23452
gen 23453
gen 23454
gen 23455
gen 23456
mp 2793 23175 23457
intro 23458
spec 1243 1 4453
spec 213 127 4453
mp 23378 23461 4453
= 163 17
* 163 208
= 23464 235
* 161 208
* 127 208
= 23466 23467
= 161 127
imp 23468 23469
* 1417 208
= 23471 236
= 1417 5
imp 23472 23473
all 23474
spec 244 163 4453
spec 23475 17 23476
spec 23470 1 23477
= 21316 498
* 161 255
= 23480 1
* 669 5
= 8853 1
spec 19010 17 19011
subst 23483 161 1381 23484 4453
= 1 8853
* 5605 17
= 23487 1
* 127 6944
* 142 2773
= 23490 1
* 6869 142
spec 6977 142 6978
* 163 142
= 23480 14369
refl 23494
law 23496
subst 23495 163 6869 19852 23497
= 1 23480
spec 21318 142 21319
subst 23499 23494 23489 23500 23497
subst 23491 23494 23492 23498 23501
subst 23491 23492 6910 23493 23502
* 127 634
* 142 10898
= 23505 636
spec 19010 5 19011
refl 23504
law 23508
subst 23506 634 6944 23507 23509
= 18981 19027
spec 6964 142 6965
spec 23511 5 23512
subst 23488 23504 23489 23510 23513
subst 23488 23489 6910 23503 23514
= 8853 6870
spec 19010 127 19011
refl 23482
law 23518
subst 23516 669 4707 23517 23519
subst 23483 20573 6910 23515 23520
subst 23486 23482 6910 23521 23519
subst 23481 23492 6910 23493 23498
subst 23481 6910 23482 23522 23523
subst 23481 23482 1381 23485 23524
subst 23479 142 208 4453 23525
mp 23465 23478 23526
mp 23463 4453 23527
intro 23528
gen 23529
mp 11235 23462 23530
intro 23531
dne 23532
mp 570 23460 23533
intro 23534
mp 1245 4453 23535
intro 23536
gen 23537
mp 2744 4453 23538
intro 23539
dne 23540
intro 23541
intro 23542
gen 23543
gen 23544
gen 23545
mp 2755 23459 23546
intro 23547
= 19830 161
imp 23549 89
all 23550
imp 23551 89
spec 23550 1 4453
= 23482 1
* 142 163
= 23555 636
refl 20822
law 23557
subst 23556 70 5 4453 23558
= 1 23555
= 23555 1
subst 23556 70 6870 20540 23558
subst 23561 6931 6908 6971 23562
subst 23560 20822 6908 23563 23558
= 20573 1
* 17 3368
= 23489 1
* 6870 127
spec 20532 127 20533
* 70 127
= 23494 6890
refl 23570
law 23572
subst 23571 70 6870 20540 23573
= 1 23494
spec 6923 127 20545
subst 23575 23570 23566 23576 23573
subst 23567 23570 23568 23574 23577
subst 23567 23568 6908 23569 23578
= 23504 498
refl 20553
law 23581
subst 23580 498 3368 6953 23582
spec 19371 1 19374
subst 23565 20553 23566 23583 23584
subst 23565 23566 6908 23579 23585
= 23482 64
refl 2741
law 23588
subst 23587 707 1383 6893 23589
subst 23554 19456 6908 23586 23590
subst 23554 6908 20822 23564 23591
subst 23554 20822 163 23559 23592
mp 2742 23553 23593
intro 23594
mp 23552 4453 23595
intro 23596
gen 23597
mp 572 4453 23598
intro 23599
dne 23600
intro 23601
gen 23602
gen 23603
gen 23604
mp 2749 23548 23605
intro 23606
= 1250 127
imp 23608 89
all 23609
imp 23610 89
= 6959 17
spec 23609 59 4453
* 255 69
= 23614 1
* 10898 5
= 23616 1
= 23616 64
refl 6958
law 23619
subst 23618 634 127 4453 23620
subst 23617 498 17 4453 23621
= 1 23616
* 255 70
= 23329 23624
spec 19020 5 19021
spec 23625 1 23626
subst 23623 6958 6959 23627 23620
subst 23615 6958 17 23622 23628
mp 23612 23613 23629
intro 23630
mp 23611 4453 23631
intro 23632
gen 23633
mp 1244 4453 23634
intro 23635
dne 23636
mp 11138 4453 23637
intro 23638
gen 23639
mp 1244 4453 23640
intro 23641
dne 23642
intro 23643
intro 23644
gen 23645
gen 23646
gen 23647
mp 2740 23607 23648
intro 23649
imp 1569 2635
all 23651
imp 23652 89
imp 587 23653
imp 23654 89
imp 23655 89
imp 2634 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 20134 23661
imp 17970 2729
all 23663
spec 2732 5 4453
spec 23664 5 23665
spec 23662 1 23666
mp 17199 23667 17201
gen 23668
gen 23669
mp 2735 23650 23670
intro 23671
= 25 276
imp 23673 89
all 23674
imp 23675 89
imp 23676 2729
all 23677
all 23678
imp 2732 23679
all 23680
= 25 0
imp 23682 89
all 23683
imp 23684 89
imp 23685 2729
all 23686
all 23687
ind 2732
imp 620 2621
all 23690
imp 23691 89
imp 92 23692
imp 23693 89
imp 23694 89
imp 587 23695
imp 23696 89
spec 2727 1 4453
= 70 17
imp 23699 89
all 23700
imp 23701 89
imp 620 620
imp 587 23703
all 23704
imp 23705 89
imp 23702 23706
imp 23707 89
imp 23708 89
imp 573 23709
imp 23710 89
spec 1736 5 4453
mp 23685 23712 4453
subst 621 5 0 23713 4869
spec 2629 1 4453
subst 23711 0 5 23714 23715
mp 23697 23698 23716
intro 23717
intro 23718
gen 23719
gen 23720
mp 23688 23689 23721
imp 697 603
= 1773 17
imp 23724 89
all 23725
imp 23726 89
imp 23727 89
imp 742 23728
imp 23729 89
imp 702 23730
imp 23731 89
imp 23723 23732
imp 23733 89
imp 23734 89
all 23735
spec 1806 1 4453
spec 1805 5 23737
imp 2716 89
all 23739
imp 23740 89
imp 2683 89
all 23742
imp 17453 2729
imp 17568 2729
all 23745
spec 23746 1 4453
spec 23744 17 23747
spec 1808 127 20310
= 128 253
imp 23750 89
all 23751
imp 23752 89
spec 20992 276 20993
mp 23731 4453 4453
intro 23755
intro 23756
mp 23733 4453 23757
intro 23758
dne 23759
mp 697 4453 13284
intro 23761
mp 13258 13270 23762
mp 702 23760 23763
mp 742 4453 4453
intro 23765
intro 23766
mp 23729 23764 23767
intro 23768
dne 23769
mp 742 23754 23770
mp 23753 23771 4453
mp 20112 23749 23772
mp 2966 23748 23773
imp 1554 2667
all 23775
imp 23776 89
imp 2634 23777
imp 23778 89
imp 23779 89
imp 1569 23780
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
spec 23783 1 4453
= 17 127
imp 1944 23787
+ 1250 127
= 23789 142
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 668 23794
imp 23795 89
imp 1950 23796
imp 23797 89
imp 23788 23798
imp 23799 89
imp 1554 587
imp 2634 23801
all 23802
imp 23803 89
imp 1569 23804
imp 23805 89
imp 23806 89
imp 620 23807
imp 23808 89
imp 23809 23782
imp 23800 23810
= 5 142
imp 8348 23812
+ 1399 17
= 23814 255
imp 23815 89
all 23816
imp 23817 89
imp 23818 89
imp 3136 23819
imp 23820 89
imp 17372 23821
imp 23822 89
imp 23813 23823
imp 23824 89
imp 3833 587
imp 620 23826
all 23827
imp 23828 89
imp 1554 23829
imp 23830 89
imp 23831 89
imp 587 23832
imp 23833 89
imp 3833 23801
all 23835
imp 23836 89
imp 1569 23837
imp 23838 89
imp 23839 89
imp 1554 23840
imp 23841 89
imp 23834 23842
imp 23825 23843
all 23844
imp 6453 2691
+ 1616 17
= 23847 127
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
imp 3321 23852
imp 23853 89
imp 12829 23854
imp 23855 89
imp 23846 23856
imp 23857 89
imp 1195 587
imp 620 23859
all 23860
imp 23861 89
imp 3833 23862
imp 23863 89
imp 23864 89
imp 587 23865
imp 23866 89
imp 1195 2644
all 23868
imp 23869 89
imp 620 23870
imp 23871 89
imp 23872 89
imp 3833 23873
imp 23874 89
imp 23867 23875
imp 23858 23876
all 23877
all 23878
spec 2721 127 4453
spec 23879 17 23880
spec 23845 5 23881
spec 23811 1 23882
mp 2708 23883 4453
mp 2683 23884 4453
mp 2716 23786 23885
intro 23886
mp 23785 4453 23887
intro 23888
gen 23889
mp 23743 23774 23890
intro 23891
dne 23892
mp 23741 4453 23893
intro 23894
gen 23895
mp 23736 23738 23896
intro 23897
dne 23898
mp 2729 4453 23899
intro 23900
subst 23711 0 5 23437 23715
mp 23697 23698 23902
intro 23903
mp 2729 4453 23904
intro 23905
mp 2482 23901 23906
intro 23907
dne 23908
intro 23909
gen 23910
gen 23911
intro 23912
gen 23913
mp 23681 23722 23914
mp 2733 23672 23915
intro 23916
imp 1569 23801
all 23918
imp 23919 89
imp 1569 23920
imp 23921 89
imp 23922 89
imp 2634 23923
imp 23924 89
imp 23925 23782
imp 1554 2635
all 23927
imp 23928 89
imp 587 23929
imp 23930 89
imp 23931 89
imp 1569 23932
imp 23933 89
imp 620 23801
all 23935
imp 23936 89
imp 1569 23937
imp 23938 89
imp 23939 89
imp 587 23940
imp 23941 89
imp 23934 23942
all 23943
spec 2655 17 4453
spec 23944 127 23945
spec 23926 1 23946
= 1345 1251
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
+ 142 1397
= 23955 1496
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
imp 23809 23925
imp 23962 23963
+ 255 1614
+ 127 1616
= 23965 23966
imp 23967 89
all 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 1569 23826
all 23974
imp 23975 89
imp 1554 23976
imp 23977 89
imp 23978 89
imp 2634 23979
imp 23980 89
imp 23981 23834
imp 23973 23982
all 23983
+ 127 3850
= 13296 23985
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
imp 2634 23859
all 23993
imp 23994 89
imp 3833 23995
imp 23996 89
imp 23997 89
imp 620 23998
imp 23999 89
imp 24000 23867
imp 23992 24001
all 24002
all 24003
spec 2688 127 4453
spec 24004 5 24005
spec 23984 17 24006
spec 23964 1 24007
imp 1944 1771
= 1968 142
imp 24010 89
all 24011
imp 24012 89
imp 24013 89
imp 678 24014
imp 24015 89
imp 1950 24016
imp 24017 89
imp 24009 24018
imp 24019 89
+ 17 1397
= 24021 1496
imp 24022 89
all 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 24020 24028
imp 492 1570
= 1791 255
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
imp 249 24035
imp 24036 89
imp 1307 24037
imp 24038 89
imp 24030 24039
imp 24040 89
+ 934 498
= 1756 24042
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 24041 24049
all 24050
spec 1851 17 4453
spec 24051 127 24052
spec 24029 5 24053
mp 2708 24054 4453
mp 23954 24008 24055
mp 2683 24056 4453
mp 2675 23947 24057
intro 24058
intro 24059
gen 24060
gen 24061
gen 24062
gen 24063
mp 2722 23917 24064
intro 24065
+ 127 69
+ 0 70
= 24067 24068
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
all 24073
imp 24074 89
spec 1766 1 4453
spec 1765 5 24076
= 2038 24068
imp 24078 89
all 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
+ 142 70
= 24067 24085
imp 24086 89
all 24087
imp 24088 89
imp 24089 89
all 24090
imp 24091 89
+ 142 163
+ 255 498
= 24093 24094
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
+ 255 163
= 24102 1917
imp 24103 89
all 24104
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
= 24093 1917
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
all 24114
imp 24115 89
imp 24109 24116
imp 24101 24117
= 3490 1706
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
= 3490 1697
imp 24126 89
all 24127
imp 24128 89
imp 24129 89
all 24130
imp 24131 89
imp 1704 24132
imp 24125 24133
all 24134
spec 1365 1 4453
spec 1364 5 24136
spec 24135 17 24137
spec 24118 0 24138
= 1756 24094
imp 24140 89
all 24141
imp 24142 89
imp 24143 89
all 24144
imp 24145 89
imp 24109 24146
spec 1716 1 4453
spec 1715 17 24148
spec 24147 5 24149
= 70 255
imp 24151 89
all 24152
imp 24153 89
= 1398 1409
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
all 24159
imp 24160 89
imp 24161 24109
imp 24154 24162
= 498 934
imp 24164 89
all 24165
imp 24166 89
+ 127 1614
+ 17 1616
= 24168 24169
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 24176 1704
imp 24167 24177
all 24178
spec 2665 1 4453
spec 2664 127 24180
spec 24179 17 24181
spec 24163 5 24182
mp 2672 4453 4453
intro 24184
intro 24185
mp 2674 4453 24186
intro 24187
dne 24188
mp 2634 4453 4453
intro 24190
intro 24191
mp 2671 24189 24192
intro 24193
dne 24194
mp 2634 24183 24195
mp 1344 24196 4453
mp 2046 24150 24197
mp 24092 24139 24198
spec 1769 1 4453
spec 1768 17 24200
mp 620 4453 4453
intro 24202
intro 24203
mp 2674 4453 24204
intro 24205
dne 24206
mp 620 24201 24207
mp 24084 24199 24208
mp 24075 24077 24209
mp 587 4453 24210
mp 2634 4453 24195
imp 1554 620
imp 1569 24213
all 24214
imp 24215 89
imp 24154 24216
imp 24217 89
imp 24218 89
imp 23096 24219
mp 24218 4453 4453
intro 24221
intro 24222
mp 24220 4453 24223
intro 24224
dne 24225
mp 24215 4453 4453
intro 24227
intro 24228
mp 24217 24226 24229
intro 24230
dne 24231
spec 24214 1 24232
+ 255 69
= 24234 24068
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
all 24239
imp 24240 89
spec 1765 127 24076
= 24234 24085
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
all 24247
imp 24248 89
+ 934 163
= 24250 24094
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
= 24250 1917
imp 24258 89
all 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
imp 24109 24264
imp 24257 24265
+ 405 634
= 24267 1706
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
= 24267 1697
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
imp 1704 24281
imp 24274 24282
all 24283
spec 1364 127 24136
spec 24284 17 24285
spec 24266 0 24286
+ 255 70
= 2038 24288
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
all 24293
imp 24294 89
spec 24147 127 24149
= 70 934
imp 24297 89
all 24298
imp 24299 89
= 23965 24169
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
all 24305
imp 24306 89
imp 24307 24109
imp 24300 24308
= 498 405
imp 24310 89
all 24311
imp 24312 89
+ 17 3850
= 12564 24314
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
all 24319
imp 24320 89
imp 24321 1704
imp 24313 24322
all 24323
spec 2664 142 24180
spec 24324 17 24325
spec 24309 127 24326
mp 1569 24327 4453
+ 934 1614
= 24329 24169
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
all 24334
imp 24335 89
+ 17 1614
= 24337 1617
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
imp 24336 24344
= 12555 23985
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
imp 24321 24352
all 24353
spec 1716 142 4453
spec 24354 127 24355
spec 24345 17 24356
mp 1407 24357 4453
mp 23962 24328 24358
mp 24295 24296 24359
mp 24249 24287 24360
mp 620 24201 4453
mp 24084 24361 24362
mp 24241 24242 24363
mp 2634 24233 24364
mp 1569 24365 4453
intro 24366
intro 24367
gen 24368
mp 2677 24212 24369
intro 24370
mp 2680 24211 24371
intro 24372
intro 24373
intro 24374
gen 24375
gen 24376
gen 24377
gen 24378
mp 2689 24066 24379
intro 24380
+ 127 1399
= 23955 24382
imp 24383 89
all 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
+ 142 1616
= 23965 24390
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
+ 255 3850
= 13080 24398
imp 24399 89
all 24400
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
* 405 707
+ 255 24406
= 24407 24390
imp 24408 89
all 24409
imp 24410 89
spec 24403 69 4453
* 934 69
+ 142 24413
* 934 70
+ 127 24415
= 24414 24416
spec 24409 70 4453
= 24407 1
* 12608 5
+ 142 24420
* 9689 17
+ 255 24422
= 24423 1
+ 255 12608
= 24425 1
= 23955 1
+ 127 23335
* 9689 5
+ 142 24429
= 24430 1
* 1 7545
+ 24432 127
* 405 163
+ 142 24434
= 1 24435
= 24435 1
+ 127 24432
spec 18904 24432 18905
= 24435 143
= 24434 1
* 934 6870
* 405 6869
= 24443 1
* 1 12608
* 5 9689
= 24446 59
spec 14614 17 14615
refl 24445
law 24449
subst 24447 12608 7545 24448 24450
* 14411 17
spec 14660 17 14661
* 1399 17
* 1614 127
= 24455 3368
refl 24454
law 24457
subst 24456 1399 14411 14666 24458
= 1 24455
spec 14673 17 14679
subst 24460 24454 24442 24461 24458
subst 24444 24454 24452 24459 24462
subst 24444 24452 24445 24453 24463
subst 24444 24445 24432 24451 24464
= 24434 1616
refl 24415
law 24467
subst 24466 70 6870 20540 24468
subst 24441 24442 24432 24465 24469
refl 24416
law 24471
subst 24440 24415 24432 24470 24472
subst 24437 24438 24433 24439 24473
subst 24436 24416 24433 24474 24472
= 24430 143
= 24429 1
* 7545 1
* 15615 5
= 24479 1
* 17 14411
* 127 3198
= 24482 1
* 6870 934
spec 20532 934 20533
* 70 934
* 163 405
= 24487 14434
refl 24486
law 24489
subst 24488 70 6870 20540 24490
= 1 24487
spec 6923 934 20545
subst 24492 24486 24481 24493 24490
subst 24483 24486 24484 24491 24494
subst 24483 24484 24432 24485 24495
* 17 1399
* 127 1614
= 24498 498
refl 24497
law 24500
subst 24499 1399 14411 14666 24501
* 15615 1
* 127 1616
= 24503 24504
spec 19372 934 19373
spec 24505 1 24506
subst 24480 24497 24481 24502 24507
subst 24480 24481 24432 24496 24508
= 24429 64
refl 23335
law 24511
subst 24510 12608 7545 24448 24512
subst 24477 24478 24432 24509 24513
refl 24428
law 24515
subst 24476 23335 24432 24514 24516
subst 24431 24438 24433 24439 24517
subst 24431 24433 24416 24475 24518
+ 142 64
= 23955 24520
= 1 9689
refl 12608
law 24523
subst 24522 12608 255 4453 24524
refl 1337
law 24526
subst 24521 255 12608 24525 24527
subst 24427 24428 24416 24519 24528
subst 24426 1337 24416 24529 4453
+ 255 6870
= 24423 24531
refl 24421
law 24533
subst 24532 12608 255 4453 24534
subst 24424 1336 24416 24530 24535
* 5 7545
+ 24537 142
= 1 24423
+ 142 24537
spec 18681 24537 18682
= 24423 16737
= 24422 1
* 7545 5
* 15615 17
= 24545 1
* 17 3272
* 127 14599
= 24548 1
* 6880 934
spec 20554 934 20555
* 69 934
* 707 405
= 24553 14434
refl 24552
law 24555
subst 24554 69 6880 20683 24556
= 1 24553
spec 20823 934 20824
subst 24558 24552 24547 24559 24556
subst 24549 24552 24550 24557 24560
subst 24549 24550 24537 24551 24561
* 17 1397
* 405 17
* 127 24564
= 24565 498
spec 14614 5 14615
refl 24563
law 24568
subst 24566 1397 3272 24567 24569
spec 24505 5 24506
subst 24546 24563 24547 24570 24571
subst 24546 24547 24537 24562 24572
= 24422 6870
refl 24420
law 24575
subst 24574 12608 7545 24448 24576
subst 24543 24544 24537 24573 24577
subst 24542 24420 24537 24578 24534
subst 24424 24540 24538 24541 24579
subst 24539 24421 24538 24580 24534
= 24407 16737
= 24406 1
* 934 6880
* 405 1383
= 24585 1
* 5 12608
* 17 9689
= 24588 70
refl 24587
law 24590
subst 24589 12608 7545 24448 24591
* 3272 17
spec 14689 17 14690
* 1397 17
* 24564 127
= 24596 3368
refl 24595
law 24598
subst 24597 1397 3272 24567 24599
= 1 24596
* 24564 1
* 405 70
= 24602 24603
spec 14677 5 14678
spec 24604 17 24605
subst 24601 24595 24584 24606 24599
subst 24586 24595 24593 24600 24607
subst 24586 24593 24587 24594 24608
subst 24586 24587 24537 24592 24609
= 24406 1616
refl 24413
law 24612
subst 24611 69 6880 20683 24613
subst 24583 24584 24537 24610 24614
refl 24414
law 24616
subst 24582 24413 24537 24615 24617
subst 24419 24540 24538 24541 24618
subst 24419 24538 24421 24581 24619
subst 24419 24421 24416 24536 24620
mp 24417 24418 24621
intro 24622
mp 24411 24412 24623
intro 24624
mp 24405 4453 24625
intro 24626
gen 24627
mp 1340 4453 24628
intro 24629
dne 24630
mp 24397 4453 24631
intro 24632
gen 24633
mp 1343 4453 24634
intro 24635
dne 24636
mp 24389 4453 24637
intro 24638
gen 24639
mp 2659 4453 24640
intro 24641
dne 24642
intro 24643
intro 24644
gen 24645
gen 24646
gen 24647
gen 24648
mp 2666 24381 24649
intro 24650
mp 2640 4453 4453
intro 24652
intro 24653
mp 2642 4453 24654
intro 24655
dne 24656
mp 587 4453 4453
intro 24658
intro 24659
mp 2639 24657 24660
intro 24661
dne 24662
mp 587 4453 24663
mp 2642 4453 24204
intro 24665
dne 24666
mp 620 4453 24667
imp 2634 620
imp 1569 24669
all 24670
imp 24671 89
imp 2028 24672
imp 24673 89
imp 24674 89
imp 23096 24675
mp 24674 4453 4453
intro 24677
intro 24678
mp 24676 4453 24679
intro 24680
dne 24681
mp 24671 4453 4453
intro 24683
intro 24684
mp 24673 24682 24685
intro 24686
dne 24687
spec 24670 1 24688
mp 2634 24689 4453
mp 620 24690 4453
intro 24691
intro 24692
gen 24693
mp 2646 24668 24694
intro 24695
mp 2649 24664 24696
intro 24697
intro 24698
gen 24699
gen 24700
gen 24701
mp 2656 24651 24702
intro 24703
mp 102 4453 23443
spec 92 1 4453
mp 92 4453 24706
intro 10846
gen 24708
mp 2623 24707 24709
intro 24710
mp 2626 24705 24711
intro 24712
gen 24713
mp 2630 24704 24714
intro 24715
imp 17207 2583
all 24717
all 24718
imp 933 2076
imp 24719 24720
all 24721
imp 2617 24722
all 24723
imp 2874 1453
all 24725
all 24726
imp 465 2076
imp 24727 24728
all 24729
ind 2617
imp 404 919
all 24732
imp 24733 89
imp 400 24734
imp 24735 89
imp 24736 89
imp 387 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 24745 466
= 487 414
imp 24747 89
all 24748
imp 24749 89
imp 24750 89
imp 411 24751
imp 24752 89
imp 24753 440
imp 24754 89
imp 24755 89
imp 351 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
imp 404 24764
all 24765
imp 24766 89
imp 400 24767
imp 24768 89
imp 24769 89
imp 387 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
imp 24775 89
all 24776
imp 24777 89
imp 24778 466
all 24779
spec 469 17 4453
spec 24780 5 24781
spec 24746 1 24782
mp 465 24783 4453
subst 603 1 51 24784 4974
+ 51 777
+ 51 1722
= 24786 24787
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
all 24792
imp 24793 89
+ 51 69
= 24795 13855
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
imp 492 466
= 1791 51
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
imp 249 24808
imp 24809 89
imp 1307 24810
imp 24811 89
imp 24803 24812
imp 24813 89
imp 24814 466
all 24815
imp 601 24816
imp 24802 24817
= 24795 2039
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24814 621
all 24826
imp 201 24827
imp 24825 24828
all 24829
spec 2064 51 4453
spec 24830 51 24831
spec 24818 371 24832
+ 17 777
= 24834 2084
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
spec 1925 371 4453
spec 24841 51 24842
mp 24794 24833 24843
= 22873 371
spec 2544 0 4453
subst 650 371 5000 5050 13307
subst 22876 5000 371 24847 22889
mp 24845 24846 24848
intro 24849
mp 2546 24844 24850
subst 2076 51 1 24785 24851
intro 24852
intro 24853
gen 24854
mp 24730 24731 24855
imp 17091 440
imp 24857 89
imp 24858 89
imp 351 24859
imp 24860 89
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
all 24865
imp 24866 89
imp 20206 24867
all 24868
imp 24869 89
imp 14162 24870
imp 24871 89
imp 24872 89
imp 387 24873
imp 24874 89
imp 24875 89
all 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 14809 3992
imp 24882 89
imp 24883 89
imp 387 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
imp 1191 1012
imp 24893 89
imp 24894 89
imp 24892 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 24900 89
all 24901
imp 24902 89
imp 24881 24903
imp 893 981
all 24905
imp 24906 89
imp 889 24907
imp 24908 89
imp 24909 89
imp 387 24910
imp 24911 89
imp 24912 89
all 24913
imp 24914 89
imp 24915 89
all 24916
imp 24917 89
imp 954 5322
all 24919
imp 24920 89
imp 950 24921
imp 24922 89
imp 24923 89
imp 387 24924
imp 24925 89
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
all 24930
imp 24931 89
imp 17488 1012
imp 24933 89
imp 24934 89
imp 24932 24935
imp 24936 89
imp 24937 89
all 24938
imp 24939 89
imp 24940 89
all 24941
imp 24942 89
imp 24918 24943
all 24944
= 497 901
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 899 24950
imp 24951 89
imp 24952 440
imp 24953 89
imp 24954 89
imp 351 24955
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 893 24963
all 24964
imp 24965 89
imp 889 24966
imp 24967 89
imp 24968 89
imp 387 24969
imp 24970 89
imp 24971 89
all 24972
imp 24973 89
imp 24974 89
all 24975
imp 24976 89
= 4032 963
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
imp 960 24982
imp 24983 89
imp 24984 440
imp 24985 89
imp 24986 89
imp 351 24987
imp 24988 89
imp 24989 89
all 24990
imp 24991 89
imp 24992 89
all 24993
imp 24994 89
imp 954 24995
all 24996
imp 24997 89
imp 950 24998
imp 24999 89
imp 25000 89
imp 387 25001
imp 25002 89
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
= 477 1003
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
imp 1001 25014
imp 25015 89
imp 25016 1012
imp 25017 89
imp 25018 89
imp 25009 25019
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
imp 25024 89
all 25025
imp 25026 89
imp 24977 25027
all 25028
all 25029
spec 1027 127 4453
spec 25030 17 25031
spec 24945 5 25032
spec 24904 1 25033
mp 933 25034 4453
imp 753 1771
= 1812 142
imp 25037 89
all 25038
imp 25039 89
imp 25040 89
imp 762 25041
imp 25042 89
imp 758 25043
imp 25044 89
imp 25036 25045
imp 25046 89
imp 25047 466
all 25048
subst 1771 17 59 4453 4809
imp 753 23082
= 1812 161
imp 25052 89
all 25053
imp 25054 89
imp 25055 89
imp 762 25056
imp 25057 89
imp 758 25058
imp 25059 89
imp 25051 25060
imp 25061 89
imp 25062 466
all 25063
imp 2076 25064
imp 25049 25065
spec 2324 5 4453
spec 25066 1 25067
imp 3136 4546
all 25069
all 25070
imp 11404 3992
imp 25072 89
imp 25073 89
imp 387 25074
imp 25075 89
imp 25076 89
all 25077
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 25082 2076
imp 3942 25083
spec 25084 5 4453
imp 3232 4546
all 25086
all 25087
imp 280 3939
all 25089
all 25090
imp 1460 3939
all 25092
all 25093
imp 25091 25094
= 487 1441
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 1439 25100
imp 25101 89
imp 25102 1452
imp 280 25103
all 25104
all 25105
imp 1460 25103
all 25107
all 25108
imp 25106 25109
all 25110
spec 1466 255 4453
spec 25111 142 25112
spec 25095 127 25113
mp 25088 25114 4453
mp 25071 25085 25115
mp 995 25116 4453
mp 2117 25068 25117
spec 2562 1 4453
mp 609 25119 4453
mp 2558 4453 4453
intro 25121
intro 25122
mp 2560 25120 25123
intro 25124
dne 25125
mp 1449 25126 4453
mp 2076 25118 25127
subst 2076 59 17 25050 25128
intro 25129
mp 1449 25130 10199
intro 25131
mp 609 25132 10207
intro 25133
= 254 253
imp 25135 89
all 25136
imp 25137 89
imp 1191 1452
imp 15332 25139
spec 25087 127 4453
spec 25140 1 25141
spec 107 276 4453
mp 25138 25142 25143
mp 1010 25144 4453
mp 1452 25134 25145
intro 25146
mp 1011 4453 4453
intro 25148
intro 25149
mp 1013 4453 25150
intro 25151
dne 25152
mp 1011 25147 25153
intro 25154
mp 1010 4453 4453
intro 25156
intro 25157
mp 1013 4453 25158
intro 25159
dne 25160
mp 1010 25155 25161
intro 25162
mp 1014 4453 4453
intro 25164
intro 25165
mp 1016 4453 25166
intro 25167
dne 25168
mp 1014 25163 25169
intro 25170
mp 995 4453 4453
intro 25172
intro 25173
mp 1016 4453 25174
intro 25175
dne 25176
mp 995 25171 25177
intro 25178
mp 1017 25179 4453
mp 25049 4453 25180
intro 25181
gen 25182
mp 1019 4453 25183
intro 25184
dne 25185
mp 2117 4453 25186
intro 25187
gen 25188
mp 1022 25035 25189
intro 25190
dne 25191
intro 25192
intro 25193
gen 25194
intro 25195
gen 25196
mp 24724 24856 25197
gen 25198
gen 25199
mp 2620 24716 25200
intro 25201
spec 2356 1 4453
spec 2355 1 25203
mp 2344 25204 4453
mp 92 25205 24706
intro 25206
spec 2349 1 4453
mp 2345 4453 4453
intro 25209
intro 25210
mp 2348 25208 25211
intro 25212
dne 25213
spec 2081 1 4453
mp 2078 4453 4453
intro 25216
intro 25217
mp 2080 25215 25218
intro 25219
dne 25220
mp 2076 25221 4453
mp 2074 25214 25222
mp 2344 25207 25223
intro 25224
mp 2557 4453 25225
mp 2077 4453 4453
intro 25227
intro 25228
mp 2080 25215 25229
intro 25230
dne 25231
mp 2346 4453 4453
intro 25233
intro 25234
mp 2348 25208 25235
intro 25236
dne 25237
= 371 51
imp 25239 89
mp 606 4453 4453
intro 25241
intro 25242
mp 608 4453 25243
intro 25244
dne 25245
spec 605 371 25246
spec 1731 1 4453
mp 1727 4453 4453
intro 25249
intro 25250
mp 1730 25248 25251
intro 25252
dne 25253
mp 1721 25254 4453
mp 1726 25247 25255
= 51 371
spec 13820 371 13821
mp 2546 4453 4453
intro 25259
intro 25260
mp 2555 4453 25261
intro 25262
dne 25263
mp 2546 25258 25264
subst 650 371 51 4453 13307
mp 25257 25265 25266
intro 25267
mp 25240 25256 25268
subst 650 371 1 25269 13307
mp 650 4453 25270
intro 25271
mp 2074 25214 25272
mp 2344 25238 25273
mp 2074 25232 25274
intro 25275
mp 2558 25226 25276
intro 25277
intro 25278
gen 25279
mp 2563 25202 25280
intro 25281
= 8 51
imp 25283 89
all 25284
imp 25285 89
imp 2550 89
imp 25286 25287
imp 601 25288
all 25289
+ 1671 1
= 25291 10385
imp 25292 89
all 25293
imp 25294 89
= 25291 2379
imp 25296 89
all 25297
imp 25298 89
imp 219 25287
imp 601 25300
all 25301
imp 25302 2556
imp 25299 25303
imp 2546 25304
spec 2541 371 4453
spec 25305 51 25306
mp 2546 25307 24850
+ 1671 51
= 25309 10385
spec 25293 51 4453
= 25309 1
= 1 10385
subst 25313 10385 10401 10481 10478
+ 5001 51
= 25315 1
+ 51 5008
= 25317 558
refl 25317
law 25319
subst 25318 5008 5001 5019 25320
+ 5001 1
+ 51 5009
= 25322 25323
spec 5016 5000 5017
spec 25324 51 25325
subst 25316 25317 10401 25321 25326
= 25309 13928
refl 25309
law 25329
subst 25328 1671 5001 5055 25330
subst 25312 25315 10401 25327 25331
subst 25312 10401 10385 25314 25332
mp 25310 25311 25333
intro 25334
mp 25295 25308 25335
spec 13046 1 13047
spec 13045 51 25337
mp 601 25338 4453
mp 25286 25339 4453
mp 13036 13037 25340
intro 25341
intro 25342
intro 25343
gen 25344
mp 25290 25336 25345
mp 2556 25282 25346
intro 25347
= 2385 142
imp 25349 89
all 25350
imp 25351 89
= 254 2379
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
imp 25352 25357
imp 25358 89
imp 25359 123
all 25360
imp 25361 2534
imp 601 25362
all 25363
imp 25364 89
imp 616 25365
imp 25366 89
imp 627 25367
imp 25367 627
imp 25369 89
imp 25368 25370
spec 2532 5 4453
mp 25369 4453 4453
intro 25373
intro 25374
mp 25371 25372 25375
intro 25376
dne 25377
mp 616 4453 4453
imp 2634 89
imp 2922 25380
imp 601 25381
spec 25382 1 4453
mp 601 25383 4453
imp 15169 89
imp 25385 2922
spec 2374 5 4453
spec 25386 1 25387
imp 25359 89
all 25389
spec 2425 17 4453
= 254 142
imp 25392 89
all 25393
imp 25394 89
spec 196 127 4453
* 276 276
+ 25397 1
= 25398 142
imp 25399 89
all 25400
imp 25401 89
= 254 25397
imp 25403 89
all 25404
imp 25405 89
* 253 253
= 4004 25407
imp 25408 89
all 25409
imp 25410 89
+ 25407 1
= 25412 5
imp 25413 89
all 25414
imp 25415 89
= 4004 5
imp 25417 89
all 25418
imp 25419 89
imp 25416 25420
imp 25411 25421
= 3943 17
imp 25423 89
all 25424
imp 25425 89
= 3943 5
imp 25427 89
all 25428
imp 25429 89
imp 123 25430
imp 25426 25431
all 25432
* 183 183
spec 140 276 4453
spec 25433 25434 25435
spec 25422 127 25436
mp 25406 25437 4453
= 25398 2376
imp 25439 89
all 25440
imp 25441 89
= 25412 495
imp 25443 89
all 25444
imp 25445 89
= 2499 5
imp 25447 89
all 25448
imp 25449 89
imp 25450 25416
imp 25446 25451
* 256 256
+ 25453 1
= 25454 17
imp 25455 89
all 25456
imp 25457 89
= 25454 5
imp 25459 89
all 25460
imp 25461 89
imp 123 25462
imp 25458 25463
all 25464
spec 140 25434 4453
spec 25465 13862 25466
spec 25452 127 25467
= 25412 69
imp 25469 89
all 25470
imp 25471 89
imp 13348 25472
imp 15175 25473
= 4004 127
imp 25475 89
all 25476
imp 25477 89
+ 14978 1
= 25479 163
imp 25480 89
all 25481
imp 25482 89
imp 123 25483
imp 25478 25484
all 25485
= 3943 127
imp 25487 89
all 25488
imp 25489 89
* 935 17
+ 25491 1
= 25492 163
imp 25493 89
all 25494
imp 25495 89
imp 123 25496
imp 25490 25497
all 25498
all 25499
spec 172 183 4453
spec 25500 1 25501
spec 25486 183 25502
spec 25474 1 25503
imp 136 13348
imp 2442 25505
= 4004 17
imp 25507 89
all 25508
imp 25509 89
imp 123 25420
imp 25510 25511
all 25512
spec 140 183 4453
spec 25513 5 25514
spec 25506 1 25515
mp 20086 25516 4453
= 2385 255
imp 25518 89
all 25519
imp 25520 89
= 4004 2379
imp 25522 89
all 25523
imp 25524 89
imp 25525 89
imp 25521 25526
imp 25527 89
imp 25528 136
spec 25529 1 4453
mp 25359 25530 4453
mp 123 25517 25531
mp 15169 25504 25532
mp 15169 25533 25532
mp 25442 25468 25534
mp 25352 4453 4453
intro 25536
intro 25537
mp 25358 4453 25538
intro 25539
dne 25540
mp 25352 25535 25541
mp 25402 25438 25542
mp 25395 25396 25543
mp 89 4453 25544
intro 25545
gen 25546
mp 25390 25391 25547
intro 25548
dne 25549
intro 25550
mp 2372 25388 25551
mp 219 25384 25552
mp 620 25553 4453
intro 25554
intro 25555
intro 25556
gen 25557
mp 25364 25379 25558
intro 25559
mp 25367 25378 25560
intro 25561
intro 25562
intro 25563
gen 25564
gen 25565
mp 2542 25348 25566
intro 25567
mp 601 4453 13828
imp 2514 89
all 25570
spec 2425 5 4453
imp 15169 2428
imp 2854 25573
imp 1745 25574
spec 2437 5 4453
spec 25575 17 25576
mp 2028 25577 4453
mp 616 25578 4453
= 388 183
imp 25580 89
all 25581
imp 25582 89
imp 201 15169
imp 25583 25584
spec 15178 208 15179
spec 25585 17 25586
spec 17960 1 17961
imp 25359 136
spec 25589 1 4453
mp 2514 25590 4453
mp 123 25588 25591
mp 188 25587 25592
imp 25359 706
spec 2467 17 4453
mp 2854 4453 4453
intro 25596
intro 25597
mp 2859 4453 25598
intro 25599
dne 25600
mp 2854 25595 25601
spec 25594 1 25602
mp 2514 25603 4453
mp 742 25593 25604
mp 1460 25579 25605
mp 2860 25606 4453
mp 89 4453 25607
intro 25608
gen 25609
mp 25571 25572 25610
intro 25611
dne 25612
intro 25613
intro 25614
intro 25615
gen 25616
mp 2524 25569 25617
intro 25618
intro 25619
mp 2528 4453 25620
spec 2497 1 4453
mp 601 25622 4453
mp 2428 25623 4453
imp 25528 123
all 25625
imp 25626 25380
imp 601 25627
spec 25628 1 4453
imp 13819 601
imp 562 25630
spec 225 51 4453
spec 25631 1 25632
spec 13266 1 13267
mp 112 25634 20094
spec 2485 1 4453
spec 2484 17 25636
= 64 17
spec 618 5 4453
= 6880 1
subst 25640 59 17 4453 11134
mp 25638 25639 25641
intro 25642
mp 620 25637 25643
imp 562 13264
spec 204 0 4453
spec 25645 17 25646
spec 11252 17 11253
mp 758 25648 11255
mp 2854 25649 4453
mp 702 25647 25650
mp 13257 25651 13275
intro 25652
mp 2750 25644 25653
subst 206 0 1 4453 13283
mp 206 25654 25655
intro 25656
mp 13264 25635 25657
mp 562 25633 25658
imp 15169 686
spec 204 5 4453
spec 25660 17 25661
mp 1460 25662 4453
subst 23699 51 1 13830 18539
subst 2307 59 5 25664 11133
subst 685 59 17 4453 25665
mp 2691 25663 25666
intro 25667
subst 466 51 1 4453 13277
mp 466 25668 25669
intro 25670
mp 13819 25659 25671
mp 601 25629 25672
= 2499 142
imp 25674 89
all 25675
imp 25676 89
+ 13839 1
= 25678 255
imp 25679 89
all 25680
imp 25681 89
imp 25682 25529
= 2499 934
imp 25684 89
all 25685
imp 25686 89
= 2385 934
imp 25688 89
all 25689
imp 25690 89
= 3943 2379
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
imp 25691 25696
imp 25697 89
imp 25698 123
imp 25687 25699
all 25700
spec 2518 127 4453
spec 25701 5 25702
spec 25683 1 25703
all 710
imp 25705 89
= 2499 707
imp 25707 89
all 25708
imp 25709 89
= 25678 669
imp 25711 89
all 25712
imp 25713 89
+ 669 1
= 25715 5
imp 25716 89
all 25717
imp 25718 89
= 25678 5
imp 25720 89
all 25721
imp 25722 89
imp 25719 25723
imp 25714 25724
+ 12450 1
= 25726 17
imp 25727 89
all 25728
imp 25729 89
= 25726 5
imp 25731 89
all 25732
imp 25733 89
imp 123 25734
imp 25730 25735
all 25736
spec 140 2376 4453
spec 25737 69 25738
spec 25725 127 25739
= 25678 634
imp 25741 89
all 25742
imp 25743 89
imp 136 25744
imp 20990 25745
= 143 255
imp 25747 89
all 25748
imp 25749 89
= 162 1248
imp 25751 89
all 25752
imp 25753 89
imp 123 25754
imp 25750 25755
all 25756
= 16737 127
imp 25758 89
all 25759
imp 25760 89
+ 10898 1
= 25762 163
imp 25763 89
all 25764
imp 25765 89
imp 123 25766
imp 25761 25767
all 25768
all 25769
spec 172 5 4453
spec 25770 17 25771
spec 25757 5 25772
spec 25746 5 25773
imp 132 89
imp 22580 2966
spec 221 17 4453
spec 25776 5 25777
mp 25775 25778 4453
mp 2726 25774 25779
mp 17199 25780 17201
mp 25710 25740 25781
= 69 127
= 707 1
imp 25784 25719
spec 125 69 4453
spec 25785 127 25786
mp 25783 25787 4453
mp 25706 25782 25788
mp 25677 25704 25789
mp 25359 25790 4453
intro 25791
gen 25792
mp 25361 25673 25793
mp 620 25794 25643
mp 89 4453 25795
intro 25796
all 25589
spec 25628 5 4453
mp 616 25799 4453
= 25678 142
imp 25801 89
all 25802
imp 25803 89
= 25726 255
imp 25805 89
all 25806
imp 25807 89
imp 25528 3111
imp 25808 25809
spec 25701 17 25702
spec 25810 1 25811
= 25678 707
imp 25813 89
all 25814
imp 25815 89
= 25726 669
imp 25817 89
all 25818
imp 25819 89
imp 25719 25734
imp 25820 25821
+ 12468 1
= 25823 17
imp 25824 89
all 25825
imp 25826 89
= 25823 5
imp 25828 89
all 25829
imp 25830 89
imp 123 25831
imp 25827 25832
all 25833
spec 140 495 4453
spec 25834 69 25835
spec 25822 127 25836
= 25726 634
imp 25838 89
all 25839
imp 25840 89
imp 3111 25841
imp 18032 25842
= 16737 255
imp 25844 89
all 25845
imp 25846 89
= 25762 1248
imp 25848 89
all 25849
imp 25850 89
imp 123 25851
imp 25847 25852
all 25853
= 16749 127
imp 25855 89
all 25856
imp 25857 89
+ 12608 1
= 25859 163
imp 25860 89
all 25861
imp 25862 89
imp 123 25863
imp 25858 25864
all 25865
all 25866
spec 172 17 4453
spec 25867 17 25868
spec 25854 17 25869
spec 25843 5 25870
mp 20134 25871 20189
mp 132 25872 4453
mp 25816 25837 25873
mp 25706 25874 25788
mp 25804 25812 25875
mp 25359 25876 4453
intro 25877
gen 25878
mp 25798 25800 25879
mp 2028 25880 4453
mp 89 4453 25881
intro 25882
mp 215 25797 25883
intro 25884
dne 25885
mp 89 4453 25886
intro 25887
gen 25888
mp 586 4453 25889
intro 25890
dne 25891
intro 25892
mp 249 4453 4453
intro 25894
intro 25895
mp 2488 4453 25896
intro 25897
dne 25898
mp 249 25893 25899
intro 25900
mp 2488 4453 13825
intro 25902
dne 25903
mp 601 25901 25904
intro 25905
mp 2489 4453 4453
intro 25907
intro 25908
mp 2491 4453 25909
intro 25910
dne 25911
mp 2489 25906 25912
intro 25913
mp 2491 4453 24660
intro 25915
dne 25916
mp 587 25914 25917
intro 25918
mp 2492 25919 4453
mp 89 4453 25920
intro 25921
gen 25922
mp 2494 25624 25923
intro 25924
dne 25925
intro 25926
dne 25927
intro 25928
mp 2524 4453 4453
intro 25930
intro 25931
mp 2526 4453 25932
intro 25933
dne 25934
mp 2524 25929 25935
intro 25936
mp 2526 4453 13825
intro 25938
dne 25939
mp 601 25937 25940
intro 25941
mp 2527 25942 4453
intro 25943
mp 2529 25621 25944
intro 25945
gen 25946
mp 2533 25568 25947
intro 25948
spec 2374 1 4453
spec 2373 5 25950
= 388 127
imp 25952 89
all 25953
imp 25954 89
spec 196 17 4453
+ 2379 1
= 25957 127
imp 25958 89
all 25959
imp 25960 89
= 254 25434
imp 25962 89
all 25963
imp 25964 89
+ 25434 1
= 25966 5
imp 25967 89
all 25968
imp 25969 89
imp 25970 13348
imp 25965 25971
spec 25513 14018 25514
spec 25972 17 25973
mp 2511 4453 4453
intro 25975
intro 25976
mp 2513 4453 25977
intro 25978
dne 25979
mp 2511 25974 25980
= 25957 495
imp 25982 89
all 25983
imp 25984 89
= 25966 13839
imp 25986 89
all 25987
imp 25988 89
imp 25723 25970
imp 25989 25990
= 25398 17
imp 25992 89
all 25993
imp 25994 89
= 25398 5
imp 25996 89
all 25997
imp 25998 89
imp 123 25999
imp 25995 26000
all 26001
spec 140 14018 4453
spec 26002 2376 26003
spec 25991 17 26004
= 25966 163
imp 26006 89
all 26007
imp 26008 89
imp 201 26009
imp 1460 26010
+ 21255 1
= 26012 634
imp 26013 89
all 26014
imp 26015 89
imp 123 26016
imp 16650 26017
all 26018
+ 21097 1
= 26020 163
imp 26021 89
all 26022
imp 26023 89
imp 123 26024
imp 2442 26025
all 26026
all 26027
spec 172 208 4453
spec 26028 5 26029
spec 26019 208 26030
spec 26011 5 26031
mp 249 26032 4453
mp 249 26033 4453
mp 25985 26005 26034
mp 2503 26035 4453
mp 25961 25981 26036
mp 25955 25956 26037
intro 26038
mp 2487 25951 26039
intro 26040
intro 26041
gen 26042
gen 26043
gen 26044
mp 2519 25949 26045
intro 26046
spec 2480 1 4453
mp 601 26048 4453
mp 2428 26049 4453
imp 742 89
imp 601 26051
imp 26052 89
imp 26053 89
imp 620 26054
imp 26055 89
imp 26056 89
all 26057
imp 26058 89
spec 26057 1 4453
spec 2484 5 25636
mp 587 26061 4453
= 0 5
spec 25645 5 25646
spec 11252 5 11253
mp 758 26065 11255
mp 616 26066 4453
mp 1307 26064 26067
mp 26063 26068 23437
intro 26069
mp 2482 26062 26070
mp 206 26071 25655
intro 26072
mp 13264 25635 26073
mp 562 25633 26074
mp 466 4453 25669
intro 26076
mp 13819 26075 26077
mp 601 4453 26078
spec 224 5 20308
spec 576 1 4453
spec 575 5 26081
mp 587 26082 4453
mp 2482 26083 26070
mp 219 26080 26084
mp 2469 26085 4453
mp 249 26079 26086
intro 26087
mp 2489 24658 26088
intro 26089
mp 2492 26060 26090
intro 26091
intro 26092
mp 2469 4453 4453
intro 26094
intro 26095
mp 2471 4453 26096
intro 26097
dne 26098
mp 2469 26093 26099
intro 26100
mp 602 4453 4453
intro 26102
intro 26103
mp 2471 4453 26104
intro 26105
dne 26106
mp 602 26101 26107
intro 26108
mp 2472 4453 4453
intro 26110
intro 26111
mp 2474 4453 26112
intro 26113
dne 26114
mp 2472 26109 26115
intro 26116
mp 2474 4453 24660
intro 26118
dne 26119
mp 587 26117 26120
intro 26121
mp 2475 26122 4453
mp 26059 4453 26123
intro 26124
gen 26125
mp 2477 26050 26126
intro 26127
dne 26128
intro 26129
intro 26130
gen 26131
mp 2498 26047 26132
intro 26133
spec 582 1 4453
subst 587 5 0 4453 4453
mp 581 26135 26136
mp 206 4453 26137
intro 26138
intro 26139
intro 26140
gen 26141
gen 26142
mp 2486 26134 26143
intro 26144
imp 621 89
imp 26146 89
imp 602 26147
imp 26148 89
imp 26149 89
imp 620 26150
imp 26151 89
imp 26152 89
all 26153
imp 26154 89
spec 26153 1 4453
mp 2469 26102 4453
intro 26157
mp 2472 24658 26158
intro 26159
mp 2475 26156 26160
intro 26161
mp 26155 4453 26162
intro 26163
dne 26164
intro 26165
intro 26166
gen 26167
mp 606 13823 26168
intro 26169
mp 609 4453 26170
intro 26171
dne 26172
intro 26173
intro 26174
gen 26175
mp 2481 26145 26176
intro 26177
imp 2514 742
imp 2854 26179
spec 2464 5 4453
spec 26180 1 26181
mp 616 26182 4453
mp 2404 26183 4453
intro 26184
gen 26185
intro 26186
gen 26187
mp 2468 26178 26188
intro 26189
imp 2926 742
spec 251 5 4453
spec 26191 1 26192
= 2499 17
imp 26194 89
all 26195
imp 26196 89
= 184 495
imp 26198 89
all 26199
imp 26200 89
= 388 13839
imp 26202 89
all 26203
imp 26204 89
imp 25723 15169
imp 26205 26206
spec 15178 2376 15179
spec 26207 5 26208
spec 2460 5 4453
mp 616 26210 4453
mp 26201 26209 26211
= 2499 2376
imp 26213 89
all 26214
imp 26215 89
= 25678 495
imp 26217 89
all 26218
imp 26219 89
imp 25450 25723
imp 26220 26221
spec 25737 13862 25738
spec 26222 5 26223
= 25678 69
imp 26225 89
all 26226
imp 26227 89
imp 136 26228
imp 132 26229
spec 25770 1 25771
spec 170 5 26231
spec 26230 1 26232
mp 123 26233 4453
mp 123 26234 4453
mp 26216 26224 26235
mp 2397 4453 4453
intro 26237
intro 26238
mp 2403 4453 26239
intro 26240
dne 26241
mp 2397 26236 26242
mp 26197 26212 26243
mp 17244 17245 26244
intro 26245
mp 215 26193 26246
intro 26247
intro 26248
gen 26249
gen 26250
mp 2465 26190 26251
intro 26252
+ 374 1
= 26254 2376
imp 26255 89
all 26256
imp 26257 89
= 7 374
imp 26259 89
all 26260
imp 26261 89
= 184 15064
imp 26263 89
all 26264
imp 26265 89
+ 15064 1
= 26267 5
imp 26268 89
all 26269
imp 26270 89
imp 26271 201
imp 26266 26272
s 55
spec 20089 26274 20090
spec 26273 13862 26275
= 208 26274
imp 13960 201
spec 125 208 4453
spec 26278 26274 26279
= 1 374
= 374 1
= 374 208
refl 26274
law 26284
subst 26283 55 1 13901 26285
subst 26282 208 13928 13978 26286
subst 26282 13928 558 13934 26287
subst 26281 26274 558 26288 26285
subst 13960 558 26274 26289 13979
mp 26277 26280 26290
mp 26262 26276 26291
= 26267 495
imp 26293 89
all 26294
imp 26295 89
imp 25450 26271
imp 26296 26297
+ 15463 1
= 26299 17
imp 26300 89
all 26301
imp 26302 89
= 26299 5
imp 26304 89
all 26305
imp 26306 89
imp 123 26307
imp 26303 26308
all 26309
spec 140 26274 4453
spec 26310 13862 26311
spec 26298 13862 26312
= 26267 69
imp 26314 89
all 26315
imp 26316 89
imp 123 26317
imp 1307 26318
imp 616 26319
= 26267 163
imp 26321 89
all 26322
imp 26323 89
imp 123 26324
imp 1307 26325
imp 2854 26326
all 26327
all 26328
spec 2454 51 4453
spec 26329 1 26330
spec 26328 1 26331
spec 26320 1 26332
mp 601 26333 4453
spec 11252 1 11253
mp 758 26335 11255
mp 601 26336 4453
mp 562 26334 26337
mp 107 26338 20050
mp 26258 26313 26339
= 13862 13862
= 2376 1
imp 26342 25450
spec 125 13862 4453
spec 26343 13862 26344
refl 13862
law 26346
mp 26341 26345 26347
mp 2389 26340 26348
mp 26258 26292 26349
intro 26350
gen 26351
mp 2461 26253 26352
intro 26353
= 2444 21097
imp 26355 89
all 26356
imp 26357 89
= 13604 16859
imp 26359 89
all 26360
imp 26361 89
+ 16859 1
= 26363 5
imp 26364 89
all 26365
imp 26366 89
= 13604 5
imp 26368 89
all 26369
imp 26370 89
imp 26367 26371
imp 26362 26372
* 934 142
s 26374
+ 26375 1
= 26376 17
imp 26377 89
all 26378
imp 26379 89
= 26376 5
imp 26381 89
all 26382
imp 26383 89
imp 123 26384
imp 26380 26385
all 26386
spec 140 20422 4453
spec 26387 21106 26388
spec 26373 70 26389
+ 161 51
+ 26391 1
= 26392 21097
imp 26393 89
all 26394
imp 26395 89
= 2444 26391
imp 26397 89
all 26398
imp 26399 89
+ 1417 51
= 13604 26401
imp 26402 89
all 26403
imp 26404 89
+ 26401 1
= 26406 5
imp 26407 89
all 26408
imp 26409 89
imp 26410 26371
imp 26405 26411
+ 163 51
spec 26387 26413 26388
spec 26412 21106 26414
= 20422 26413
= 2443 1
imp 26417 26371
spec 125 20422 4453
spec 26418 26413 26419
= 1 26391
= 26391 1
spec 21289 51 21290
= 26391 13928
refl 26413
law 26425
subst 26424 163 6869 19852 26426
subst 26422 20629 20441 26423 26427
subst 26421 26413 20441 26428 26426
+ 1381 51
= 1 26430
= 26430 1
+ 1381 0
s 26433
= 26434 208
add0 6869
law 26436
refl 20635
law 26438
subst 26435 20634 6869 26437 26439
addS 6869 0
law 26441
subst 26432 20635 22845 26440 26442
refl 20629
law 26444
subst 26431 20629 22845 26443 26445
= 2443 208
refl 20422
law 26448
subst 26447 163 6869 19852 26449
subst 26417 22845 20629 26446 26450
subst 26417 20629 20441 26423 26451
subst 26417 20441 26413 26429 26452
mp 26416 26420 26453
mp 26400 26415 26454
+ 161 17
+ 26456 1
= 26457 21097
imp 26458 89
all 26459
imp 26460 89
= 26392 26456
imp 26462 89
all 26463
imp 26464 89
+ 1417 127
= 26406 26466
imp 26467 89
all 26468
imp 26469 89
+ 26466 1
= 26471 5
imp 26472 89
all 26473
imp 26474 89
imp 26475 26410
imp 26470 26476
+ 26374 51
+ 26478 1
= 26479 17
imp 26480 89
all 26481
imp 26482 89
= 26479 5
imp 26484 89
all 26485
imp 26486 89
imp 123 26487
imp 26483 26488
all 26489
+ 163 5
spec 140 26413 4453
spec 26490 26491 26492
spec 26477 21106 26493
= 162 161
imp 26495 89
all 26496
imp 26497 89
+ 1417 1
= 26499 1417
imp 26500 89
all 26501
imp 26502 89
+ 1417 5
= 26406 26504
imp 26505 89
all 26506
imp 26507 89
imp 562 26508
imp 26503 26509
+ 26374 1
= 26511 26374
imp 26512 89
all 26513
imp 26514 89
+ 26374 17
+ 26516 1
+ 26374 5
= 26517 26518
imp 26519 89
all 26520
imp 26521 89
imp 123 26522
imp 26515 26523
all 26524
* 405 255
+ 26526 1
= 26527 127
imp 26528 89
all 26529
imp 26530 89
+ 26526 17
+ 26532 1
= 26533 150
imp 26534 89
all 26535
imp 26536 89
imp 123 26537
imp 26531 26538
all 26539
all 26540
spec 159 163 4453
spec 26541 163 26542
spec 26525 51 26543
spec 26510 5 26544
spec 107 163 4453
mp 26498 26545 26546
mp 1307 26547 4453
mp 26465 26494 26548
= 26491 21106
= 26456 1
imp 26551 26475
spec 125 26491 4453
spec 26552 21106 26553
= 1 21097
subst 26555 21106 21417 21567 21565
+ 6869 5
spec 21289 5 21290
= 26456 42
refl 26491
law 26560
subst 26559 163 6869 19852 26561
subst 26551 26557 21417 26558 26562
subst 26551 21417 21106 26556 26563
mp 26550 26554 26564
mp 26461 26549 26565
mp 26396 26455 26566
mp 26358 26390 26567
= 4004 142
imp 26569 89
all 26570
imp 26571 89
= 26363 634
imp 26573 89
all 26574
imp 26575 89
imp 136 26576
imp 26572 26577
= 3943 255
imp 26579 89
all 26580
imp 26581 89
= 25492 1248
imp 26583 89
all 26584
imp 26585 89
imp 123 26586
imp 26582 26587
all 26588
= 5740 127
imp 26590 89
all 26591
imp 26592 89
* 3944 17
+ 26594 1
= 26595 163
imp 26596 89
all 26597
imp 26598 89
imp 123 26599
imp 26593 26600
all 26601
all 26602
spec 172 276 4453
spec 26603 17 26604
spec 26589 5 26605
spec 26578 1 26606
mp 2442 26607 4453
mp 123 26608 4453
mp 26024 26568 26609
intro 26610
intro 26611
intro 26612
gen 26613
gen 26614
gen 26615
gen 26616
mp 2455 26354 26617
intro 26618
imp 795 89
imp 686 2428
imp 26620 26621
imp 1745 26622
spec 2432 5 4453
spec 26623 1 26624
mp 573 26625 4453
= 51 5
spec 13820 5 13821
mp 616 26628 4453
subst 621 5 51 4453 4869
mp 26627 26629 26630
intro 26631
mp 2427 26626 26632
spec 25660 1 25661
mp 201 26634 4453
mp 202 26633 26635
intro 26636
intro 26637
intro 26638
gen 26639
gen 26640
mp 2438 26619 26641
intro 26642
spec 605 5 25246
mp 573 26644 4453
mp 2427 26645 4453
mp 119 4453 26646
intro 26647
intro 26648
intro 26649
intro 26650
gen 26651
gen 26652
mp 2433 26643 26653
intro 26654
= 2385 183
imp 26656 89
all 26657
imp 26658 89
= 15918 2379
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
imp 26659 26664
imp 26665 89
imp 26666 89
all 26667
imp 26668 89
imp 2425 26669
all 26670
= 2385 0
imp 26672 89
all 26673
imp 26674 89
= 558 2379
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
imp 26675 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
ind 2425
spec 26683 0 4453
mp 2371 26687 4453
intro 26688
mp 26685 26686 26689
= 2385 253
imp 26691 89
all 26692
imp 26693 89
+ 874 1
= 26695 2379
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
imp 26694 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 2514 26705
spec 2421 5 4453
spec 26706 1 26707
mp 2404 26708 4453
mp 2419 4453 26709
intro 26710
gen 26711
mp 2424 4453 26712
intro 26713
dne 26714
intro 26715
gen 26716
mp 26671 26690 26717
mp 2426 26655 26718
intro 26719
= 25957 183
imp 26721 89
all 26722
imp 26723 89
* 13869 13869
= 15918 26725
imp 26726 89
all 26727
imp 26728 89
imp 26729 89
imp 26724 26730
imp 26731 89
spec 2417 208 4453
* 2878 2878
= 7 26734
imp 26735 89
all 26736
imp 26737 89
imp 26738 89
imp 25970 26739
imp 26740 89
= 8 25434
imp 26742 89
all 26743
imp 26744 89
imp 26745 14019
imp 25970 26746
spec 229 14018 4453
spec 26747 6 26748
= 2409 5
imp 26750 89
all 26751
imp 26752 89
imp 26753 89
imp 26754 22509
spec 2374 6 4453
spec 26755 14018 26756
mp 26664 26757 4453
mp 26724 26749 26758
mp 2401 4453 4453
intro 26760
intro 26761
mp 2403 4453 26762
intro 26763
dne 26764
mp 2401 26759 26765
spec 2392 208 4453
subst 26741 14018 6 26766 26767
mp 26732 26733 26768
intro 26769
mp 2419 4453 26770
intro 26771
spec 2417 1 4453
imp 136 25450
imp 2503 26774
= 25678 17
imp 26776 89
all 26777
imp 26778 89
imp 123 25723
imp 26779 26780
all 26781
spec 140 13862 4453
spec 26782 5 26783
spec 26775 6 26784
mp 2397 26785 26242
spec 117 5 4453
mp 17802 26786 26787
mp 26659 4453 26788
mp 26663 26789 4453
intro 26790
mp 26666 26773 26791
intro 26792
mp 2419 4453 26793
intro 26794
mp 26664 26772 26795
intro 26796
dne 26797
intro 26798
gen 26799
gen 26800
mp 2422 26720 26801
intro 26802
spec 107 13862 4453
mp 2389 4453 26804
spec 2383 1 4453
mp 2383 26805 26806
intro 26807
gen 26808
mp 2393 26803 26809
intro 26810
s 13862
+ 26812 790
= 26813 14018
spec 2381 790 4453
+ 5 5
+ 2377 26816
= 26817 1
= 1 2379
subst 26819 14018 13875 14091 14088
+ 22318 790
+ 51 2376
+ 26822 26816
= 26823 1
+ 13862 790
+ 51 26825
+ 2376 26816
+ 51 26827
= 26828 558
= 26827 1
+ 13862 1
+ 1 26831
+ 2376 5
+ 5 26833
= 26834 8
spec 22326 1 22327
refl 26832
law 26837
subst 26835 26831 13873 26836 26838
spec 21985 1 21986
subst 26830 26832 13874 26839 26840
refl 26826
law 26842
subst 26829 26825 13874 26841 26843
+ 26822 1
= 26845 21827
spec 5016 13862 5017
spec 26846 790 26847
subst 26824 26826 13875 26844 26848
+ 1 26816
= 26817 26850
= 2377 1
= 1 22323
= 22323 1
+ 13862 0
s 26855
+ 2376 0
s 26857
= 26858 208
add0 13862
law 26860
refl 26856
law 26862
subst 26859 26855 13862 26861 26863
addS 13862 0
law 26865
subst 26854 26856 26812 26864 26866
refl 22321
law 26868
subst 26853 22321 26812 26867 26869
subst 26852 22321 22318 22328 26870
refl 26813
law 26872
subst 26851 26812 22318 26871 26873
subst 26818 26821 13875 26849 26874
subst 26818 13875 14018 26820 26875
mp 26814 26815 26876
intro 26877
gen 26878
mp 2384 26811 26879
intro 26880
imp 219 89
spec 251 1 4453
spec 250 5 26883
mp 26882 26884 4453
mp 201 4453 26885
intro 26886
dne 26887
intro 26888
gen 26889
gen 26890
mp 2375 26881 26891
intro 26892
+ 2358 0
= 26894 0
spec 2361 0 4453
= 26894 1
= 26894 13963
mul0 0
law 26899
refl 26894
law 26901
subst 26898 2358 0 26900 26902
subst 26897 10938 0 10940 26903
mp 26895 26896 26904
intro 26905
mp 2363 4453 26906
= 4995 2364
spec 2366 0 4453
= 4995 1
subst 26910 51 2364 22746 4997
mp 26908 26909 26911
intro 26912
mp 2368 26907 26913
intro 26914
mp 2371 26893 26915
intro 26916
spec 2352 1 4453
mp 2344 26918 4453
subst 587 5 371 4453 4453
mp 1726 26919 26920
intro 26921
intro 26922
intro 26923
gen 26924
gen 26925
mp 2357 26917 26926
intro 26927
mp 2344 25238 4453
mp 1728 4453 4453
intro 26930
intro 26931
mp 1730 25248 26932
intro 26933
dne 26934
mp 1726 26935 4453
mp 1721 26929 26936
intro 26937
intro 26938
gen 26939
mp 2353 26928 26940
intro 26941
= 778 17
imp 26943 89
imp 762 26944
imp 26945 89
imp 26946 89
all 26947
imp 26948 89
imp 758 26949
imp 26950 89
imp 776 26951
imp 26952 89
imp 26953 89
all 26954
spec 1315 1 4453
spec 1314 371 26956
= 17 2340
imp 26958 89
all 26959
imp 26960 89
imp 2115 89
all 26962
imp 2058 89
all 26964
imp 26965 89
spec 1806 5 4453
spec 26966 371 26967
= 127 2340
imp 26969 89
all 26970
imp 26971 89
= 17 2326
spec 26970 5 4453
+ 763 51
= 1 26975
= 26975 1
= 2120 142
imp 26978 89
imp 762 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
imp 758 26984
imp 26985 89
imp 2118 26986
imp 26987 89
imp 25047 3500
imp 26988 26989
imp 753 1570
= 1812 255
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
imp 762 26996
imp 26997 89
imp 758 26998
imp 26999 89
imp 26991 27000
imp 27001 89
imp 27002 779
imp 828 27003
all 27004
= 708 934
imp 27006 89
imp 706 27007
imp 27008 89
imp 27009 89
all 27010
imp 27011 89
imp 702 27012
imp 27013 89
imp 698 27014
imp 27015 89
imp 697 1555
= 1773 934
imp 27018 89
all 27019
imp 27020 89
imp 27021 89
imp 742 27022
imp 27023 89
imp 702 27024
imp 27025 89
imp 27017 27026
imp 27027 89
imp 27028 11186
imp 27016 27029
all 27030
all 27031
spec 1839 17 4453
spec 27032 371 27033
spec 27005 5 27034
spec 26990 1 27035
mp 3510 27036 4453
mp 2115 27037 4453
= 26975 764
= 127 790
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
imp 27044 25049
imp 25049 27044
imp 27046 89
imp 27045 27047
spec 2081 17 4453
mp 27045 4453 4453
intro 27050
intro 27051
mp 27048 27049 27052
intro 27053
dne 27054
mp 27044 27055 4453
spec 25048 1 27056
mp 2115 27057 4453
subst 603 1 51 27058 4974
refl 2326
law 27060
subst 27039 51 1 27059 27061
subst 26977 778 17 27038 27062
subst 26976 2326 17 27063 27061
mp 26973 26974 27064
intro 27065
mp 26972 4453 27066
intro 27067
gen 27068
mp 26963 26968 27069
intro 27070
dne 27071
mp 26961 4453 27072
intro 27073
gen 27074
mp 26955 26957 27075
intro 27076
dne 27077
intro 27078
mp 2345 4453 27079
subst 621 5 2340 4453 4869
spec 2338 1 4453
subst 2074 2340 5 27081 27082
mp 1322 4453 27083
intro 27084
gen 27085
mp 2343 4453 27086
intro 27087
dne 27088
intro 27089
mp 2346 27080 27090
intro 27091
gen 27092
mp 2350 26942 27093
intro 27094
spec 2332 1 4453
imp 2337 2331
imp 2331 2337
imp 27098 89
imp 27097 27099
spec 1731 2340 4453
mp 27097 4453 4453
intro 27102
intro 27103
mp 27100 27101 27104
intro 27105
dne 27106
mp 2337 27107 4453
mp 2331 27096 27108
intro 27109
gen 27110
mp 2339 27095 27111
intro 27112
= 1722 26975
imp 27114 89
spec 2329 5 4453
spec 27115 1 27116
mp 2327 27117 4453
mp 89 4453 27118
intro 27119
gen 27120
mp 2329 4453 27121
intro 27122
dne 27123
intro 27124
gen 27125
mp 2333 27113 27126
intro 27127
s 26975
+ 27129 1
= 27130 26975
imp 27131 89
all 27132
imp 27133 89
spec 196 2326 4453
+ 26975 1
= 27136 26975
imp 27137 89
all 27138
imp 27139 89
+ 2119 51
s 27141
+ 27142 1
= 27143 27141
imp 27144 89
all 27145
imp 27146 89
+ 27141 1
= 27148 5
imp 27149 89
all 27150
imp 27151 89
= 27143 5
imp 27153 89
all 27154
imp 27155 89
imp 27152 27156
imp 27147 27157
+ 3638 51
s 27159
+ 27160 1
= 27161 17
imp 27162 89
all 27163
imp 27164 89
= 27161 5
imp 27166 89
all 27167
imp 27168 89
imp 123 27169
imp 27165 27170
all 27171
s 2326
spec 140 27173 4453
spec 27172 2326 27174
spec 27158 2326 27175
* 371 183
+ 27177 1
= 27178 26975
imp 27179 89
all 27180
imp 27181 89
= 27130 27177
imp 27183 89
all 27184
imp 27185 89
* 371 276
= 27143 27187
imp 27188 89
all 27189
imp 27190 89
+ 27187 1
= 27192 5
imp 27193 89
all 27194
imp 27195 89
imp 27196 27156
imp 27191 27197
* 371 6
spec 27172 27199 27174
spec 27198 2326 27200
= 27173 27199
= 27129 1
imp 27203 27156
spec 125 27173 4453
spec 27204 27199 27205
+ 51 26816
+ 51 27207
= 1 27177
= 27177 1
* 5000 5012
* 5000 3555
= 27212 1
+ 5012 5012
+ 3555 3555
= 27215 1
+ 5 5012
+ 51 27217
+ 17 3555
+ 51 27219
= 27220 558
+ 17 558
= 27222 21012
spec 18758 51 18759
spec 27223 5 27224
refl 27218
law 27226
subst 27221 27217 27207 27225 27227
spec 21013 5012 21014
subst 27216 27218 27208 27228 27229
+ 14027 14027
* 51 3555
+ 27232 27232
= 27233 1
+ 5012 14027
+ 3555 27232
= 27236 21011
= 27232 1
+ 2364 10773
= 27239 1
+ 51 10773
= 27241 558
refl 14059
law 27243
subst 27242 373 5 19911 27244
+ 1 10773
= 27239 27246
refl 14056
law 27248
subst 27247 2364 51 5065 27249
subst 27240 14059 5012 27245 27250
spec 10440 5 10446
subst 27238 14056 5012 27251 27252
refl 27235
law 27254
subst 27237 14027 5012 27253 27255
+ 1 27232
= 27233 27257
refl 27231
law 27259
subst 27258 14027 5012 27253 27260
subst 27234 27235 27214 27256 27261
spec 10460 5012 10466
subst 27213 27231 27214 27262 27263
subst 27213 27214 27208 27230 27264
* 5000 6
* 5000 183
= 27267 10458
refl 27266
law 27269
subst 27268 6 5012 21034 27270
* 1 183
= 27177 27272
refl 27199
law 27274
subst 27273 371 5000 5050 27275
subst 27210 27266 27211 27271 27276
subst 27210 27211 27208 27265 27277
subst 27209 27199 27208 27278 27275
+ 27207 51
+ 17 17
+ 51 27281
+ 27282 51
= 27283 1
+ 26816 51
+ 51 27285
+ 27281 51
+ 51 27287
= 27288 558
= 27287 1
+ 5 13930
+ 17 13002
= 27292 25
refl 27291
law 27294
subst 27293 13930 5012 21019 27295
+ 27281 1
+ 17 25
= 27297 27298
spec 18421 5 18422
spec 27299 51 27300
subst 27290 27291 27217 27296 27301
subst 27290 27217 27207 27225 27302
refl 27286
law 27304
subst 27289 27285 27207 27303 27305
+ 27282 1
+ 51 27297
= 27307 27308
spec 5016 26816 5017
spec 27309 51 27310
subst 27284 27286 27208 27306 27311
s 27207
= 1 27283
+ 27207 0
s 27315
+ 27282 0
s 27317
= 27318 208
add0 27207
law 27320
refl 27316
law 27322
subst 27319 27315 27207 27321 27323
addS 27207 0
law 27325
subst 27284 27316 27313 27324 27326
refl 27280
law 27328
subst 27314 27280 27313 27327 27329
= 27129 208
= 26975 13928
= 763 1
* 5000 5
* 5000 17
= 27335 1
+ 373 373
+ 10773 10773
= 27338 1
+ 5 373
+ 17 10773
= 27341 25
refl 27340
law 27343
subst 27342 373 5 19911 27344
= 27338 27246
refl 27337
law 27347
subst 27346 373 5 19911 27348
subst 27339 27340 26816 27345 27349
spec 10460 5 10466
subst 27336 27337 26816 27350 27351
= 763 6870
refl 777
law 27354
subst 27353 371 5000 5050 27355
subst 27333 27334 26816 27352 27356
subst 27332 777 26816 27357 27061
subst 26977 27285 27207 27303 27358
refl 27173
law 27360
subst 27331 2326 27207 27359 27361
subst 27203 27313 27280 27330 27362
subst 27203 27280 27208 27312 27363
subst 27203 27208 27199 27279 27364
mp 27202 27206 27365
mp 27186 27201 27366
= 778 26975
imp 27368 89
all 27369
imp 27370 89
= 27178 777
imp 27372 89
all 27373
imp 27374 89
= 27192 763
imp 27376 89
all 27377
imp 27378 89
= 764 5
imp 27380 89
all 27381
imp 27382 89
imp 27383 27196
imp 27379 27384
* 371 253
+ 27386 1
= 27387 17
imp 27388 89
all 27389
imp 27390 89
= 27387 5
imp 27392 89
all 27393
imp 27394 89
imp 123 27395
imp 27391 27396
all 27397
spec 140 27199 4453
spec 27398 1722 27399
spec 27385 2326 27400
= 27192 777
imp 27402 89
all 27403
imp 27404 89
imp 15169 27405
imp 2546 27406
= 764 777
imp 27408 89
all 27409
imp 27410 89
imp 123 27411
imp 2546 27412
all 27413
= 764 163
imp 27415 89
all 27416
imp 27417 89
imp 123 27418
imp 2854 27419
all 27420
all 27421
spec 172 371 4453
spec 27422 371 27423
spec 27414 6 27424
spec 27407 1 27425
spec 107 371 4453
mp 2546 27426 27427
mp 201 27428 26885
mp 27375 27401 27429
= 777 1
imp 27431 27383
spec 125 1722 4453
spec 27432 2326 27433
mp 2327 27434 4453
mp 27371 27430 27435
mp 27182 27367 27436
mp 27134 27176 27437
spec 107 2326 4453
mp 27140 27438 27439
mp 27134 27135 27440
mp 89 4453 27441
intro 27442
s 763
+ 27444 1
= 27445 763
imp 27446 89
all 27447
imp 27448 89
spec 196 777 4453
= 764 763
imp 27451 89
all 27452
imp 27453 89
s 2119
+ 27455 1
= 27456 2119
imp 27457 89
all 27458
imp 27459 89
= 2120 5
imp 27461 89
all 27462
imp 27463 89
= 27456 5
imp 27465 89
all 27466
imp 27467 89
imp 27464 27468
imp 27460 27469
s 3638
+ 27471 1
= 27472 17
imp 27473 89
all 27474
imp 27475 89
= 27472 5
imp 27477 89
all 27478
imp 27479 89
imp 123 27480
imp 27476 27481
all 27482
s 777
spec 140 27484 4453
spec 27483 777 27485
spec 27470 777 27486
= 778 763
imp 27488 89
all 27489
imp 27490 89
= 27445 777
imp 27492 89
all 27493
imp 27494 89
= 27456 763
imp 27496 89
all 27497
imp 27498 89
imp 27383 27468
imp 27499 27500
spec 27483 1722 27485
spec 27501 777 27502
= 27484 1722
= 27444 1
imp 27505 27468
spec 125 27484 4453
spec 27506 1722 27507
= 1 777
refl 1722
law 27510
subst 27509 1722 2326 4453 27511
subst 26976 2326 27207 27359 27061
s 26816
= 1 27287
+ 26816 0
s 27516
+ 27281 0
s 27518
= 27519 208
add0 26816
law 27521
refl 27517
law 27523
subst 27520 27516 26816 27522 27524
addS 26816 0
law 27526
subst 27290 27517 27514 27525 27527
refl 27285
law 27529
subst 27515 27285 27514 27528 27530
= 27444 208
refl 27484
law 27533
subst 27532 777 26816 27357 27534
subst 27505 27514 27285 27531 27535
subst 27505 27285 27207 27303 27536
subst 27505 27207 2326 27513 27537
subst 27505 2326 1722 27512 27538
mp 27504 27508 27539
mp 27495 27503 27540
spec 27414 1 27424
spec 27413 5 27542
mp 2546 27543 27427
mp 219 27544 4453
mp 27491 27541 27545
mp 27449 27487 27546
spec 107 777 4453
mp 27454 27547 27548
mp 27449 27450 27549
mp 89 4453 27550
intro 27551
mp 26882 27443 27552
intro 27553
dne 27554
intro 27555
gen 27556
gen 27557
mp 2330 27128 27558
intro 27559
+ 707 777
= 27561 24787
imp 27562 89
all 27563
imp 27564 89
imp 27565 89
all 27566
imp 27567 89
+ 669 69
= 27569 13855
imp 27570 89
all 27571
imp 27572 89
imp 27573 89
all 27574
imp 27575 89
imp 492 22982
= 1791 669
imp 27578 89
all 27579
imp 27580 89
imp 27581 89
imp 249 27582
imp 27583 89
imp 1307 27584
imp 27585 89
imp 27577 27586
imp 27587 89
imp 27588 466
all 27589
imp 601 27590
imp 27576 27591
+ 2121 69
= 27593 2039
imp 27594 89
all 27595
imp 27596 89
imp 27597 89
all 27598
imp 27599 89
imp 492 14593
= 1791 2121
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
imp 249 27606
imp 27607 89
imp 1307 27608
imp 27609 89
imp 27601 27610
imp 27611 89
imp 27612 621
all 27613
imp 201 27614
imp 27600 27615
all 27616
spec 2064 59 4453
spec 27617 51 27618
spec 27592 371 27619
+ 669 777
= 27621 2084
imp 27622 89
all 27623
imp 27624 89
imp 27625 89
all 27626
imp 27627 89
+ 2364 1722
= 24834 27629
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
all 27634
imp 27635 89
= 24834 24787
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
all 27641
imp 27642 89
= 2083 24787
imp 27644 89
all 27645
imp 27646 89
imp 27647 89
all 27648
imp 27649 89
+ 142 777
= 27651 24787
imp 27652 89
all 27653
imp 27654 89
imp 27655 89
all 27656
imp 27657 89
+ 10773 1722
= 27621 27659
imp 27660 89
all 27661
imp 27662 89
imp 27663 89
all 27664
imp 27665 89
imp 2091 27666
imp 27658 27667
+ 255 777
= 27669 24787
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
all 27674
imp 27675 89
+ 1417 777
= 27677 27659
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
all 27682
imp 27683 89
imp 2091 27684
imp 27676 27685
all 27686
+ 934 777
+ 142 1722
= 27688 27689
imp 27690 89
all 27691
imp 27692 89
imp 27693 89
all 27694
imp 27695 89
+ 12629 777
+ 161 1722
= 27697 27698
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
all 27703
imp 27704 89
imp 2091 27705
imp 27696 27706
all 27707
all 27708
= 27669 27689
imp 27710 89
all 27711
imp 27712 89
imp 27713 89
all 27714
imp 27715 89
= 27677 27698
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 2091 27723
imp 27716 27724
all 27725
all 27726
all 27727
spec 1432 371 4453
spec 27728 5 27729
spec 27709 51 27730
spec 27687 1 27731
spec 27668 51 27732
= 27669 2084
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
all 27738
imp 27739 89
spec 25048 1 4453
mp 2115 27741 4453
= 24834 27689
imp 27743 89
all 27744
imp 27745 89
imp 27746 89
all 27747
imp 27748 89
+ 127 1722
= 24834 27750
imp 27751 89
all 27752
imp 27753 89
imp 27754 89
all 27755
imp 27756 89
imp 2091 27757
all 27758
spec 1716 371 4453
spec 27759 1 27760
spec 27758 17 27761
+ 255 1722
= 24834 27763
imp 27764 89
all 27765
imp 27766 89
imp 27767 89
all 27768
imp 27769 89
imp 25047 27770
spec 24051 371 24052
spec 27771 1 27772
mp 2115 27773 4453
mp 27749 27762 27774
subst 27740 1 51 27742 27775
mp 27658 4453 27776
intro 27777
gen 27778
mp 26963 26968 27779
intro 27780
dne 27781
mp 27650 27733 27782
imp 1823 89
all 27784
spec 1805 371 23737
= 27651 2084
imp 27787 89
all 27788
imp 27789 89
imp 27790 89
all 27791
imp 27792 89
spec 2116 1 4453
mp 1823 27794 4453
spec 27758 5 27761
imp 2115 27749
imp 2058 24146
all 27798
spec 1851 5 4453
spec 27799 371 27800
spec 27797 1 27801
mp 1823 27802 4453
mp 27757 27796 27803
subst 27793 1 51 27795 27804
mp 27650 4453 27805
intro 27806
gen 27807
mp 27785 27786 27808
intro 27809
dne 27810
mp 27643 27783 27811
subst 27636 59 59 11133 27812
subst 27628 2364 51 5065 27813
mp 27568 27620 27814
mp 2546 27815 24850
intro 27816
intro 27817
gen 27818
gen 27819
mp 2325 27560 27820
intro 27821
= 6828 8804
imp 27823 89
all 27824
imp 27825 89
imp 27826 89
all 27827
imp 27828 89
= 1673 9638
imp 27830 89
all 27831
imp 27832 89
imp 27833 89
all 27834
imp 27835 89
= 778 412
imp 27837 89
imp 762 27838
imp 27839 89
imp 27840 89
all 27841
imp 27842 89
imp 758 27843
imp 27844 89
imp 776 27845
imp 27846 89
imp 27847 9097
imp 27848 89
imp 27849 89
imp 4639 27850
imp 27851 89
imp 27852 89
all 27853
imp 27854 89
imp 27855 89
all 27856
+ 3905 1674
= 5596 27858
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
all 27863
imp 27864 89
+ 2267 1674
= 5604 27866
imp 27867 89
all 27868
imp 27869 89
imp 27870 89
all 27871
imp 27872 89
imp 794 6470
imp 797 3625
imp 27875 89
imp 27874 27876
imp 27877 89
imp 27878 89
imp 4912 27879
imp 27880 89
imp 27881 89
imp 9039 27882
imp 27883 89
imp 27884 89
all 27885
imp 27886 89
imp 27887 89
all 27888
+ 3423 1674
= 6391 27890
imp 27891 89
all 27892
imp 27893 89
imp 27894 89
all 27895
imp 27896 89
+ 9610 1674
= 6401 27898
imp 27899 89
all 27900
imp 27901 89
imp 27902 89
all 27903
imp 27904 89
= 5605 790
imp 27906 89
all 27907
imp 27908 89
imp 27909 6503
imp 27909 89
imp 27911 6505
imp 27912 89
imp 27910 27913
imp 27914 89
= 2773 790
imp 27916 89
all 27917
imp 27918 89
imp 27919 6470
imp 27919 89
imp 27921 3625
imp 27922 89
imp 27920 27923
imp 27924 89
= 6791 790
imp 27926 89
all 27927
imp 27928 89
imp 27929 89
+ 8889 1674
= 2287 27931
imp 27932 89
all 27933
imp 27934 89
imp 27935 89
all 27936
imp 27937 89
mp 27920 4453 4453
intro 27939
intro 27940
mp 27924 4453 27941
intro 27942
dne 27943
mp 27919 27944 4453
subst 3618 934 51 27945 12998
+ 16201 1674
= 4811 27947
imp 27948 89
all 27949
imp 27950 89
imp 27951 89
all 27952
imp 27953 89
imp 27929 9962
imp 27930 8411
imp 27956 89
imp 27955 27957
mp 27956 4453 4453
intro 27959
intro 27960
mp 27958 4453 27961
intro 27962
dne 27963
mp 27930 27964 4453
refl 412
law 27966
subst 8402 412 371 27965 27967
mp 27912 4453 4453
intro 27969
intro 27970
mp 27914 4453 27971
intro 27972
dne 27973
mp 27911 27974 4453
refl 405
law 27976
subst 4828 405 371 27975 27977
subst 10367 371 405 27978 10527
subst 27954 371 412 27968 27979
subst 27938 51 934 27946 27980
intro 27981
+ 6791 5605
= 27983 790
imp 27984 89
all 27985
imp 27986 89
imp 27919 27987
imp 27987 27919
imp 27989 89
imp 27988 27990
+ 15584 777
+ 3905 6392
+ 27993 1722
= 27992 27994
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
all 27999
imp 28000 89
imp 27991 89
imp 28001 28002
imp 28002 28001
imp 28004 89
imp 28003 28005
+ 23184 777
= 28007 2084
imp 28008 89
all 28009
imp 28010 89
imp 28011 89
all 28012
imp 28013 89
= 15584 790
imp 28015 89
all 28016
imp 28017 89
imp 28018 1721
imp 1721 28018
imp 28020 89
imp 28019 28021
imp 28022 89
imp 28014 28023
imp 28023 28014
imp 28025 89
imp 28024 28026
imp 28027 89
+ 2121 4707
spec 2102 6944 4453
spec 28028 28029 28030
mp 28003 4453 4453
intro 28032
intro 28033
mp 28006 28031 28034
intro 28035
dne 28036
+ 127 255
* 28038 142
+ 142 934
* 28040 255
= 28041 1
+ 4707 5605
= 1 27983
= 27983 1
+ 5605 4707
= 18523 18664
spec 15 5605 4453
spec 28047 4707 28048
+ 1 5605
= 27983 28050
spec 18989 142 18990
refl 28029
law 28053
subst 28051 2121 5605 28052 28054
subst 28045 28046 28043 28049 28055
subst 28044 28029 28043 28056 28054
+ 4707 2121
+ 5605 6791
= 28059 19724
refl 28058
law 28061
subst 28060 2121 5605 28052 28062
* 28040 1
+ 636 1399
= 28064 28065
* 3039 1
+ 1250 59
= 28067 28068
all 28069
spec 80 127 4453
spec 28070 255 28071
spec 28066 142 28072
subst 28042 28058 28043 28063 28073
subst 28042 28043 28029 28057 28074
+ 934 412
* 28076 405
+ 28077 1722
= 24834 28078
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
all 28083
imp 28084 89
+ 7071 255
* 28086 142
* 497 142
+ 28088 934
* 28089 255
= 28090 14369
= 11481 497
imp 28092 89
imp 762 28093
imp 28094 89
imp 28095 89
all 28096
imp 28097 89
imp 758 28098
imp 28099 89
imp 11479 28100
imp 28101 89
= 2120 9120
imp 28103 89
imp 762 28104
imp 28105 89
imp 28106 89
all 28107
imp 28108 89
imp 758 28109
imp 28110 89
imp 2118 28111
imp 28112 89
= 11342 497
imp 28114 89
imp 762 28115
imp 28116 89
imp 28117 89
all 28118
imp 28119 89
imp 758 28120
imp 28121 89
imp 11340 28122
imp 28123 89
+ 28088 1
= 17 28125
imp 7781 28126
imp 28124 28127
imp 28113 28128
= 3639 9215
imp 28130 89
imp 762 28131
imp 28132 89
imp 28133 89
all 28134
imp 28135 89
imp 758 28136
imp 28137 89
imp 3637 28138
imp 28139 89
+ 8632 1
= 127 28141
imp 8028 28142
imp 9080 28143
imp 28140 28144
all 28145
= 2120 9276
imp 28147 89
imp 762 28148
imp 28149 89
imp 28150 89
all 28151
imp 28152 89
imp 758 28153
imp 28154 89
imp 2118 28155
imp 28156 89
= 778 1124
imp 28158 89
imp 762 28159
imp 28160 89
imp 28161 89
all 28162
imp 28163 89
imp 758 28164
imp 28165 89
imp 776 28166
imp 28167 89
+ 11949 1
= 17 28169
imp 28168 28170
imp 9181 28171
imp 28157 28172
all 28173
all 28174
* 4039 142
= 2120 28176
imp 28177 89
imp 762 28178
imp 28179 89
imp 28180 89
all 28181
imp 28182 89
imp 758 28183
imp 28184 89
imp 2118 28185
imp 28186 89
= 778 4039
imp 28188 89
imp 762 28189
imp 28190 89
imp 28191 89
all 28192
imp 28193 89
imp 758 28194
imp 28195 89
imp 776 28196
imp 28197 89
+ 6456 1
= 17 28199
imp 28198 28200
imp 847 28201
imp 28187 28202
all 28203
all 28204
all 28205
imp 2076 28206
imp 9259 28207
spec 2142 961 4453
spec 28208 487 28209
mp 9170 28210 4453
mp 9069 28211 4453
spec 28175 5 28212
spec 28146 127 28213
spec 28129 255 28214
mp 9039 28215 4453
mp 11785 28216 4453
mp 28102 28217 4453
subst 621 5 28086 28218 4869
refl 28087
law 28220
subst 28091 28086 5 28219 28221
+ 934 1722
= 27688 28223
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
all 28228
imp 28229 89
* 1050 255
+ 28231 405
+ 28232 777
+ 255 405
+ 28234 1722
= 28233 28235
imp 28236 89
all 28237
imp 28238 89
imp 28239 89
all 28240
imp 28241 89
* 4032 934
+ 28243 412
+ 28244 777
+ 28076 1722
= 28245 28246
imp 28247 89
all 28248
imp 28249 89
imp 28250 89
all 28251
imp 28252 89
+ 405 777
= 28254 2084
imp 28255 89
all 28256
imp 28257 89
imp 28258 89
all 28259
imp 28260 89
* 28244 405
+ 28262 777
* 28076 17
+ 28264 1722
= 28263 28265
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
all 28270
imp 28271 89
imp 28261 28272
imp 28253 28273
* 1124 405
+ 28275 477
+ 28276 777
+ 405 477
+ 28278 1722
= 28277 28279
imp 28280 89
all 28281
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
* 28276 127
+ 28287 777
* 28278 17
+ 28289 1722
= 28288 28290
imp 28291 89
all 28292
imp 28293 89
imp 28294 89
all 28295
imp 28296 89
imp 2091 28297
imp 28286 28298
all 28299
* 4039 412
+ 28301 487
+ 28302 777
= 28303 27689
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
all 28308
imp 28309 89
* 28302 127
+ 28311 777
= 28312 27698
imp 28313 89
all 28314
imp 28315 89
imp 28316 89
all 28317
imp 28318 89
imp 2091 28319
imp 28310 28320
all 28321
all 28322
spec 27728 28086 27729
spec 28323 28038 28324
spec 28300 142 28325
spec 28274 142 28326
+ 405 1722
= 28254 28328
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
+ 28231 777
= 28336 27763
imp 28337 89
all 28338
imp 28339 89
imp 28340 89
all 28341
imp 28342 89
+ 28243 777
= 28344 28223
imp 28345 89
all 28346
imp 28347 89
imp 28348 89
all 28349
imp 28350 89
+ 412 777
= 28352 2084
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
+ 18315 1722
= 28245 28360
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 28359 28367
imp 28351 28368
+ 28275 777
= 28370 28328
imp 28371 89
all 28372
imp 28373 89
imp 28374 89
all 28375
imp 28376 89
+ 28275 127
+ 28378 777
+ 405 17
+ 28380 1722
= 28379 28381
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
all 28386
imp 28387 89
imp 2091 28388
imp 28377 28389
all 28390
+ 28301 777
= 28392 27689
imp 28393 89
all 28394
imp 28395 89
imp 28396 89
all 28397
imp 28398 89
+ 28301 127
+ 28400 777
+ 148 1722
= 28401 28402
imp 28403 89
all 28404
imp 28405 89
imp 28406 89
all 28407
imp 28408 89
imp 2091 28409
imp 28399 28410
all 28411
all 28412
+ 2158 777
= 28414 28402
imp 28415 89
all 28416
imp 28417 89
imp 28418 89
all 28419
imp 28420 89
imp 2091 28421
imp 27716 28422
all 28423
all 28424
all 28425
spec 2173 371 4453
spec 28426 7071 28427
spec 28413 127 28428
spec 28391 255 28429
spec 28369 255 28430
= 28344 2084
imp 28432 89
all 28433
imp 28434 89
imp 28435 89
all 28436
imp 28437 89
+ 18662 1722
= 24834 28439
imp 28440 89
all 28441
imp 28442 89
imp 28443 89
all 28444
imp 28445 89
refl 7071
law 28447
= 27669 27763
imp 28449 89
all 28450
imp 28451 89
imp 28452 89
all 28453
imp 28454 89
+ 1050 777
= 28456 24787
imp 28457 89
all 28458
imp 28459 89
imp 28460 89
all 28461
imp 28462 89
+ 4032 777
= 28464 24787
imp 28465 89
all 28466
imp 28467 89
imp 28468 89
all 28469
imp 28470 89
= 27688 2084
imp 28472 89
all 28473
imp 28474 89
imp 28475 89
all 28476
imp 28477 89
= 28344 27659
imp 28479 89
all 28480
imp 28481 89
imp 28482 89
all 28483
imp 28484 89
imp 28478 28485
imp 28471 28486
+ 1124 777
= 28488 24787
imp 28489 89
all 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
* 1124 127
+ 28496 777
= 28497 27659
imp 28498 89
all 28499
imp 28500 89
imp 28501 89
all 28502
imp 28503 89
imp 2091 28504
imp 28495 28505
all 28506
+ 4039 777
= 28508 27689
imp 28509 89
all 28510
imp 28511 89
imp 28512 89
all 28513
imp 28514 89
* 4039 127
+ 28516 777
= 28517 27698
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 2091 28524
imp 28515 28525
all 28526
all 28527
spec 27728 961 27729
spec 28528 51 28529
spec 28507 127 28530
spec 28487 127 28531
imp 9168 89
all 28533
imp 492 9245
= 1791 4032
imp 28536 89
all 28537
imp 28538 89
imp 28539 89
imp 249 28540
imp 28541 89
imp 1307 28542
imp 28543 89
imp 28535 28544
imp 28545 89
imp 28546 89
all 28547
imp 28548 89
spec 1806 961 4453
spec 28549 371 28550
= 28488 2084
imp 28552 89
all 28553
imp 28554 89
imp 28555 89
all 28556
imp 28557 89
spec 9258 1 4453
mp 9168 28559 4453
+ 4032 1722
= 24834 28561
imp 28562 89
all 28563
imp 28564 89
imp 28565 89
all 28566
imp 28567 89
spec 27758 497 27761
+ 1124 1722
= 24834 28570
imp 28571 89
all 28572
imp 28573 89
imp 28574 89
all 28575
imp 28576 89
imp 9257 28577
imp 492 9304
= 1791 1124
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
imp 249 28584
imp 28585 89
imp 1307 28586
imp 28587 89
imp 28579 28588
imp 28589 89
= 1756 4040
imp 28591 89
all 28592
imp 28593 89
imp 28594 89
all 28595
imp 28596 89
imp 28590 28597
all 28598
spec 1851 497 4453
spec 28599 371 28600
spec 28578 1 28601
mp 9168 28602 4453
mp 28568 28569 28603
subst 28558 1 51 28560 28604
mp 28471 4453 28605
intro 28606
gen 28607
mp 28534 28551 28608
intro 28609
dne 28610
mp 28463 28532 28611
spec 24841 127 24842
mp 28455 28612 28613
subst 28446 7071 7071 28448 28614
subst 28438 15462 127 18023 28615
mp 28343 28431 28616
spec 24841 255 24842
mp 28335 28617 28618
mp 28242 28327 28619
spec 24841 142 24842
mp 28230 28620 28621
subst 28085 28087 6944 28222 28622
subst 28014 28039 28029 28075 28623
mp 28001 28037 28624
mp 27989 4453 4453
intro 28626
intro 28627
mp 27991 28625 28628
intro 28629
dne 28630
imp 27929 27909
imp 27909 27929
imp 28633 89
imp 28632 28634
imp 28635 89
imp 27987 28636
imp 28636 27987
imp 28638 89
imp 28637 28639
+ 3905 5
= 28641 790
imp 28642 89
all 28643
imp 28644 89
= 3905 790
imp 28646 89
all 28647
imp 28648 89
imp 28649 1721
imp 1721 28649
imp 28651 89
imp 28650 28652
imp 28653 89
imp 28645 28654
imp 28654 28645
imp 28656 89
imp 28655 28657
imp 28658 89
spec 2189 2121 4453
spec 28659 4707 28660
mp 28638 4453 4453
intro 28662
intro 28663
mp 28640 28661 28664
intro 28665
dne 28666
mp 27929 4453 4453
intro 28668
dne 28669
intro 28670
mp 28632 4453 28671
mp 27909 4453 4453
intro 28673
dne 28674
intro 28675
mp 28633 28672 28676
intro 28677
mp 28636 28667 28678
mp 27987 28631 28679
mp 27919 27982 28680
mp 27905 4453 28681
intro 28682
mp 27922 4453 4453
intro 28684
intro 28685
mp 27924 4453 28686
intro 28687
dne 28688
mp 27921 28689 4453
subst 3618 934 371 28690 12998
= 10664 27947
imp 28692 89
all 28693
imp 28694 89
imp 28695 89
all 28696
imp 28697 89
mp 27910 4453 4453
intro 28699
intro 28700
mp 27914 4453 28701
intro 28702
dne 28703
mp 27909 28704 4453
subst 4828 405 51 28705 27977
subst 10678 51 405 28706 10734
subst 28698 371 412 27968 28707
subst 27938 371 934 28691 28708
intro 28709
mp 28633 4453 4453
intro 28711
intro 28712
mp 28635 4453 28713
intro 28714
dne 28715
mp 27909 28716 4453
mp 27929 4453 28717
intro 28718
mp 28637 4453 4453
intro 28720
intro 28721
mp 28640 28661 28722
intro 28723
dne 28724
mp 27988 4453 4453
intro 28726
intro 28727
mp 27991 28625 28728
intro 28729
dne 28730
mp 27919 28731 4453
mp 27987 28725 28732
mp 28636 28719 28733
intro 28734
mp 27921 28710 28735
mp 27905 4453 28736
intro 28737
mp 27911 28683 28738
intro 28739
dne 28740
mp 27905 4453 28741
intro 28742
mp 27955 4453 4453
intro 28744
intro 28745
mp 27958 4453 28746
intro 28747
dne 28748
mp 27929 28749 4453
subst 8402 412 51 28750 27967
subst 10781 371 405 27978 10816
subst 28698 51 412 28751 28752
subst 27938 371 934 28691 28753
intro 28754
mp 28632 4453 4453
intro 28756
intro 28757
mp 28635 4453 28758
intro 28759
dne 28760
mp 27929 28761 4453
mp 27909 4453 28762
intro 28763
mp 28636 28764 28733
intro 28765
mp 27921 28755 28766
mp 27905 4453 28767
intro 28768
subst 10841 51 405 28706 5077
subst 27954 51 412 28751 28770
subst 27938 51 934 27946 28771
intro 28772
mp 28632 4453 10846
mp 28633 28774 10846
intro 28775
mp 28636 28667 28776
mp 27987 28631 28777
mp 27919 28773 28778
mp 27905 4453 28779
intro 28780
mp 27911 28769 28781
intro 28782
dne 28783
mp 27905 4453 28784
intro 28785
mp 27930 28743 28786
intro 28787
dne 28788
intro 28789
= 163 790
imp 28791 89
all 28792
imp 28793 89
imp 28794 6503
imp 28794 89
imp 28796 6505
imp 28797 89
imp 28795 28798
imp 28799 89
= 11342 487
imp 28801 89
imp 762 28802
imp 28803 89
imp 28804 89
all 28805
imp 28806 89
imp 758 28807
imp 28808 89
imp 11340 28809
imp 28810 89
imp 4954 119
imp 4307 28812
imp 7533 119
imp 4429 28814
all 28815
= 708 1050
imp 28817 89
imp 706 28818
imp 28819 89
imp 28820 89
all 28821
imp 28822 89
imp 702 28823
imp 28824 89
imp 698 28825
imp 28826 89
= 721 1050
imp 28828 89
imp 706 28829
imp 28830 89
imp 28831 89
all 28832
imp 28833 89
imp 702 28834
imp 28835 89
imp 720 28836
imp 28837 89
imp 28838 119
imp 28827 28839
all 28840
all 28841
spec 737 477 4453
spec 28842 371 28843
spec 28816 1 28844
spec 28813 142 28845
mp 4912 28846 4453
mp 28811 28847 4453
subst 28800 1 142 28848 4453
mp 27925 28790 28849
intro 28850
= 1248 790
imp 28852 89
all 28853
imp 28854 89
imp 28855 9962
imp 28855 89
imp 28857 8411
imp 28858 89
imp 28856 28859
imp 28860 89
= 2120 487
imp 28862 89
imp 762 28863
imp 28864 89
imp 28865 89
all 28866
imp 28867 89
imp 758 28868
imp 28869 89
imp 2118 28870
imp 28871 89
imp 4954 13328
imp 11785 28873
spec 28816 17 28844
spec 28874 142 28875
mp 28872 28876 4453
mp 28811 28877 4453
subst 28861 17 142 28878 4453
mp 27915 28851 28879
intro 28880
mp 27878 4453 4453
intro 28882
intro 28883
mp 27880 4453 28884
intro 28885
dne 28886
mp 27878 28881 28887
intro 28888
mp 4912 4453 4453
intro 28890
intro 28891
mp 27880 4453 28892
intro 28893
dne 28894
mp 4912 28889 28895
intro 28896
mp 27881 4453 4453
intro 28898
intro 28899
mp 27883 4453 28900
intro 28901
dne 28902
mp 27881 28897 28903
intro 28904
mp 9039 4453 4453
intro 28906
intro 28907
mp 27883 4453 28908
intro 28909
dne 28910
mp 9039 28905 28911
intro 28912
mp 27884 28913 4453
mp 27905 4453 28914
intro 28915
gen 28916
mp 27886 4453 28917
intro 28918
dne 28919
mp 27897 4453 28920
intro 28921
gen 28922
mp 27889 4453 28923
intro 28924
dne 28925
intro 28926
mp 9096 4453 4453
intro 28928
intro 28929
mp 27848 4453 28930
intro 28931
dne 28932
mp 9096 28927 28933
intro 28934
mp 27847 4453 4453
intro 28936
intro 28937
mp 27848 4453 28938
intro 28939
dne 28940
mp 27847 28935 28941
intro 28942
mp 27849 4453 4453
intro 28944
intro 28945
mp 27851 4453 28946
intro 28947
dne 28948
mp 27849 28943 28949
intro 28950
mp 4639 4453 4453
intro 28952
intro 28953
mp 27851 4453 28954
intro 28955
dne 28956
mp 4639 28951 28957
intro 28958
mp 27852 28959 4453
mp 27873 4453 28960
intro 28961
gen 28962
mp 27854 4453 28963
intro 28964
dne 28965
mp 27865 4453 28966
intro 28967
gen 28968
mp 27857 4453 28969
intro 28970
dne 28971
intro 28972
mp 2236 4453 4453
intro 28974
intro 28975
mp 2238 4453 28976
intro 28977
dne 28978
mp 2236 28973 28979
intro 28980
mp 1659 4453 4453
intro 28982
intro 28983
mp 2238 4453 28984
intro 28985
dne 28986
mp 1659 28981 28987
intro 28988
mp 2239 4453 4453
intro 28990
intro 28991
mp 2241 4453 28992
intro 28993
dne 28994
mp 2239 28989 28995
intro 28996
mp 2230 4453 4453
intro 28998
intro 28999
mp 2241 4453 29000
intro 29001
dne 29002
mp 2230 28997 29003
intro 29004
mp 2242 29005 4453
mp 27836 4453 29006
intro 29007
gen 29008
mp 2244 4453 29009
intro 29010
dne 29011
mp 27829 4453 29012
intro 29013
gen 29014
mp 2247 4453 29015
intro 29016
dne 29017
intro 29018
intro 29019
intro 29020
intro 29021
intro 29022
gen 29023
gen 29024
gen 29025
gen 29026
gen 29027
gen 29028
mp 2306 27822 29029
intro 29030
imp 27043 1721
imp 1721 27043
imp 29033 89
imp 29032 29034
imp 29035 89
imp 27793 29036
imp 29036 27793
imp 29038 89
imp 29037 29039
imp 29040 89
spec 2102 5 4453
spec 29041 1 29042
mp 2097 4453 4453
intro 29044
intro 29045
mp 2100 29043 29046
intro 29047
dne 29048
+ 1874 777
+ 27281 1722
= 29050 29051
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
all 29056
imp 29057 89
+ 148 777
+ 1874 1722
= 29059 29060
imp 29061 89
all 29062
imp 29063 89
imp 29064 89
all 29065
imp 29066 89
= 27651 27750
imp 29068 89
all 29069
imp 29070 89
imp 29071 89
all 29072
imp 29073 89
imp 29067 29074
+ 16687 777
= 29076 29060
imp 29077 89
all 29078
imp 29079 89
imp 29080 89
all 29081
imp 29082 89
= 27669 27750
imp 29084 89
all 29085
imp 29086 89
imp 29087 89
all 29088
imp 29089 89
imp 29083 29090
all 29091
all 29075
all 29093
spec 2178 371 4453
spec 29094 5 29095
spec 29092 1 29096
spec 29075 1 29097
+ 0 777
= 29099 29051
imp 29100 89
all 29101
imp 29102 89
imp 29103 89
all 29104
imp 29105 89
+ 0 1722
= 29050 29107
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
all 29112
imp 29113 89
+ 142 127
+ 29115 777
= 29116 29107
imp 29117 89
all 29118
imp 29119 89
imp 29120 89
all 29121
imp 29122 89
= 29099 2084
imp 29124 89
all 29125
imp 29126 89
imp 29127 89
all 29128
imp 29129 89
= 29116 2084
imp 29131 89
all 29132
imp 29133 89
imp 29134 89
all 29135
imp 29136 89
imp 29130 29137
imp 29123 29138
+ 255 142
+ 29140 777
= 29141 27750
imp 29142 89
all 29143
imp 29144 89
imp 29145 89
all 29146
imp 29147 89
= 29141 2084
imp 29149 89
all 29150
imp 29151 89
imp 29152 89
all 29153
imp 29154 89
imp 2091 29155
imp 29148 29156
all 29157
imp 2091 27793
imp 29074 29159
all 29160
all 29161
spec 1365 371 4453
spec 29162 8 29163
spec 29158 0 29164
spec 29139 790 29165
= 1722 18
imp 29167 89
all 29168
imp 29169 89
= 24834 29107
imp 29171 89
all 29172
imp 29173 89
imp 29174 89
all 29175
imp 29176 89
imp 1726 29177
spec 1769 371 4453
spec 29178 8 29179
imp 2183 29170
imp 29170 2183
imp 29182 89
imp 29181 29183
spec 1731 8 4453
mp 29181 4453 4453
intro 29186
intro 29187
mp 29184 29185 29188
intro 29189
dne 29190
mp 2183 29191 4453
mp 29170 29180 29192
mp 29114 29166 29193
+ 27281 777
= 29195 29107
imp 29196 89
all 29197
imp 29198 89
imp 29199 89
all 29200
imp 29201 89
+ 127 127
+ 29203 777
= 29204 2084
imp 29205 89
all 29206
imp 29207 89
imp 29208 89
all 29209
imp 29210 89
+ 29203 1722
= 24834 29212
imp 29213 89
all 29214
imp 29215 89
imp 29216 89
all 29217
imp 29218 89
imp 29211 29219
spec 27759 790 27760
spec 29220 0 29221
= 1722 26816
imp 29223 89
all 29224
imp 29225 89
spec 29178 790 29179
= 26816 790
imp 29228 89
all 29229
imp 29230 89
imp 29231 29226
imp 29226 29231
imp 29233 89
imp 29232 29234
spec 1731 790 4453
mp 29232 4453 4453
intro 29237
intro 29238
mp 29235 29236 29239
intro 29240
dne 29241
= 790 790
spec 29229 1 4453
refl 790
law 29245
mp 29243 29244 29246
intro 29247
mp 29231 29242 29248
mp 29226 29227 29249
mp 29202 29222 29250
mp 29106 29194 29251
mp 29058 29098 29252
mp 2091 29049 29253
intro 29254
mp 2184 4453 29255
mp 29182 4453 4453
intro 29257
intro 29258
mp 29184 29185 29259
intro 29260
dne 29261
imp 29177 1726
spec 1766 371 4453
spec 29263 8 29264
= 29116 29212
imp 29266 89
all 29267
imp 29268 89
imp 29269 89
all 29270
imp 29271 89
imp 29211 29137
imp 29272 29273
spec 29158 790 29164
spec 29274 0 29275
imp 29074 29067
imp 29090 29083
all 29278
all 29277
all 29280
spec 2156 371 4453
spec 29281 5 29282
spec 29279 1 29283
spec 29277 1 29284
mp 2098 4453 4453
intro 29286
intro 29287
mp 2100 29043 29288
intro 29289
dne 29290
mp 2096 29291 4453
mp 2091 29285 29292
mp 29058 29276 29293
mp 29202 29294 29250
mp 29114 29265 29295
mp 29170 29262 29296
intro 29297
mp 2185 29256 29298
intro 29299
gen 29300
gen 29301
mp 2190 29031 29302
intro 29303
= 24329 11273
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
all 29309
imp 29310 89
= 24425 1400
imp 29312 89
all 29313
imp 29314 89
spec 29309 5 4453
spec 29313 1 4453
+ 17 1336
+ 17 1337
= 29318 29319
+ 1 24425
+ 1 23955
= 29321 29322
= 24425 23955
imp 29323 29324
+ 934 9689
+ 1 29326
= 29327 13
= 29326 5
imp 29328 29329
all 29330
spec 46 1336 4453
spec 29331 1337 29332
spec 29325 17 29333
+ 127 24425
= 29335 1
+ 2158 12608
= 29337 1
+ 29115 1397
= 29339 1
+ 14369 1855
+ 127 23955
= 1 29342
= 29342 1
+ 17 18838
+ 127 18392
+ 3272 128
= 29346 29347
spec 19191 14369 19192
spec 29348 127 29349
= 29342 128
= 23955 143
subst 29352 1250 14369 18991 24527
subst 24427 18899 18838 18906 29353
refl 29319
law 29355
subst 29351 1337 18838 29354 29356
subst 29344 29345 29341 29350 29357
subst 29343 29319 29341 29358 29356
+ 1855 14369
+ 127 142
+ 29361 3272
= 29362 1
+ 17 18899
+ 127 18901
= 29365 128
refl 29364
law 29367
subst 29366 18899 18838 18906 29368
+ 29361 1
+ 127 143
= 29370 29371
spec 19213 127 19214
spec 29372 14369 29373
subst 29363 29364 29345 29369 29374
subst 29363 29345 29341 29350 29375
+ 29361 1397
= 29377 29370
refl 1856
law 29379
subst 29378 1250 14369 18991 29380
= 29339 18995
spec 18904 17 18905
refl 2145
law 29384
subst 29382 1874 1855 29383 29385
subst 29340 1856 29360 29381 29386
subst 29340 29360 29341 29376 29387
subst 29340 29341 29319 29359 29388
subst 29338 2145 29319 29389 4453
+ 2875 1853
= 1 29337
+ 1853 2875
+ 28038 7545
= 29394 1
+ 2875 142
+ 17 29396
+ 127 18401
+ 7545 128
= 29398 29399
spec 19191 2875 19192
spec 29400 142 29401
+ 142 2875
+ 17 29403
+ 255 7545
+ 127 29405
= 29406 128
spec 18681 2875 18682
refl 29404
law 29409
subst 29407 29403 29396 29408 29410
+ 28038 1
+ 127 16737
= 29412 29413
spec 19213 142 19214
spec 29414 2875 29415
subst 29395 29404 29397 29411 29416
subst 29395 29397 29391 29402 29417
+ 28038 12608
= 29419 29412
spec 18989 5 18990
refl 1854
law 29422
subst 29420 1248 2875 29421 29423
+ 1 12608
= 29337 29425
spec 18681 17 18682
refl 2144
law 29428
subst 29426 148 1853 29427 29429
subst 29338 1854 29393 29424 29430
subst 29338 29393 29391 29418 29431
subst 29392 2144 29391 29432 29429
= 29335 128
= 24425 16737
refl 1336
law 29436
subst 29435 1248 2875 29421 29437
subst 24426 29403 29396 29408 29438
refl 29318
law 29440
subst 29434 1336 29396 29439 29441
subst 29336 29397 29391 29402 29442
subst 29336 29391 2144 29433 29443
subst 29336 2144 29319 29390 29444
mp 29320 29334 29445
mp 1338 29317 29446
intro 29447
mp 29315 29316 29448
intro 29449
mp 29311 4453 29450
intro 29451
gen 29452
mp 2148 4453 29453
intro 29454
dne 29455
mp 1407 4453 29456
intro 29457
gen 29458
mp 2151 4453 29459
intro 29460
dne 29461
intro 29462
gen 29463
gen 29464
gen 29465
gen 29466
mp 2179 29304 29467
intro 29468
= 29339 2160
imp 29470 89
all 29471
imp 29472 89
imp 29473 89
all 29474
imp 29475 89
+ 29115 1399
= 2159 29477
imp 29478 89
all 29479
imp 29480 89
imp 29481 89
all 29482
imp 29483 89
+ 934 142
+ 29485 1614
+ 29140 1616
= 29486 29487
imp 29488 89
all 29489
imp 29490 89
imp 29491 89
all 29492
imp 29493 89
+ 29140 1614
= 29495 24169
imp 29496 89
all 29497
imp 29498 89
imp 29499 89
all 29500
imp 29501 89
= 29486 24169
imp 29503 89
all 29504
imp 29505 89
imp 29506 89
all 29507
imp 29508 89
imp 29502 29509
imp 29494 29510
+ 405 255
+ 29512 3848
= 29513 23985
imp 29514 89
all 29515
imp 29516 89
imp 29517 89
all 29518
imp 29519 89
= 29513 24314
imp 29521 89
all 29522
imp 29523 89
imp 29524 89
all 29525
imp 29526 89
imp 24321 29527
imp 29520 29528
all 29529
= 12572 10558
imp 29531 89
all 29532
imp 29533 89
imp 29534 89
all 29535
imp 29536 89
= 12572 12478
imp 29538 89
all 29539
imp 29540 89
imp 29541 89
all 29542
imp 29543 89
imp 12588 29544
imp 29537 29545
all 29546
all 29547
spec 1365 142 4453
spec 29548 150 29549
spec 29530 18 29550
spec 29511 25 29551
+ 18315 1614
+ 16687 1616
= 29553 29554
imp 29555 89
all 29556
imp 29557 89
imp 29558 89
all 29559
imp 29560 89
imp 29311 29561
= 12691 23985
imp 29563 89
all 29564
imp 29565 89
imp 29566 89
all 29567
imp 29568 89
+ 28380 3848
+ 1874 3850
= 29570 29571
imp 29572 89
all 29573
imp 29574 89
imp 29575 89
all 29576
imp 29577 89
imp 29569 29578
all 29579
+ 148 3714
+ 1874 3716
= 29581 29582
imp 29583 89
all 29584
imp 29585 89
imp 29586 89
all 29587
imp 29588 89
imp 29537 29589
all 29590
all 29591
spec 2156 142 4453
spec 29592 127 29593
spec 29580 17 29594
spec 29562 5 29595
mp 1407 29596 4453
mp 29484 29552 29597
+ 142 1614
= 29599 23966
imp 29600 89
all 29601
imp 29602 89
imp 29603 89
all 29604
imp 29605 89
+ 1853 1614
+ 1855 1616
= 29607 29608
imp 29609 89
all 29610
imp 29611 89
imp 29612 89
all 29613
imp 29614 89
imp 29606 29615
+ 255 3848
= 29617 23985
imp 29618 89
all 29619
imp 29620 89
imp 29621 89
all 29622
imp 29623 89
+ 17016 3848
+ 1855 3850
= 29625 29626
imp 29627 89
all 29628
imp 29629 89
imp 29630 89
all 29631
imp 29632 89
imp 29624 29633
all 29634
+ 1853 3714
+ 1855 3716
= 29636 29637
imp 29638 89
all 29639
imp 29640 89
imp 29641 89
all 29642
imp 29643 89
imp 29537 29644
all 29645
all 29646
spec 1872 142 4453
spec 29647 5 29648
spec 29635 1 29649
spec 29616 17 29650
mp 1416 29651 4453
mp 29476 29598 29652
intro 29653
intro 29654
gen 29655
gen 29656
gen 29657
gen 29658
gen 29659
mp 2174 29469 29660
intro 29661
= 29337 29477
imp 29663 89
all 29664
imp 29665 89
spec 29492 5 4453
spec 29664 1 4453
+ 1336 17
+ 24425 127
= 29670 1
+ 1337 17
+ 23955 127
= 29673 1
= 1 29339
subst 29675 2145 29341 29388 29385
+ 18838 17
+ 18842 127
= 29678 1
+ 14369 1874
+ 3272 29115
= 29681 18392
refl 29680
law 29683
subst 29682 1874 1855 29383 29684
+ 18842 1
+ 3272 143
= 29686 29687
spec 18436 127 18437
spec 29688 17 29689
subst 29679 29680 29341 29685 29690
= 29673 13003
refl 29672
law 29693
subst 29692 1337 18838 29354 29694
subst 29674 29677 29341 29691 29695
subst 29674 29341 2145 29676 29696
= 29670 13003
refl 29669
law 29699
subst 29698 1336 1337 4453 29700
subst 29671 29672 2145 29697 29701
= 1 29670
+ 29396 17
+ 7545 255
+ 29705 127
= 29706 1
+ 2875 148
+ 7545 2158
= 29709 18401
refl 29708
law 29711
subst 29710 148 1853 29427 29712
+ 29705 1
+ 7545 16737
= 29714 29715
spec 18939 142 18940
spec 29716 17 29717
subst 29707 29708 29391 29713 29718
subst 29698 1336 29396 29439 29700
subst 29671 29704 29391 29719 29720
subst 29703 29669 29391 29721 29700
subst 29338 29391 29669 29722 29432
subst 29338 29669 2145 29702 29723
mp 2146 29668 29724
intro 29725
mp 29666 29667 29726
intro 29727
mp 29494 4453 29728
intro 29729
gen 29730
mp 1340 4453 29731
intro 29732
dne 29733
mp 29484 4453 29734
intro 29735
gen 29736
mp 1343 4453 29737
intro 29738
dne 29739
intro 29740
gen 29741
gen 29742
gen 29743
gen 29744
mp 2157 29662 29745
intro 29746
= 679 0
imp 753 29748
+ 10898 5
* 371 29750
+ 29751 1
= 29752 2121
imp 29753 89
imp 762 29754
imp 29755 89
imp 29756 89
all 29757
imp 29758 89
imp 758 29759
imp 29760 89
imp 29749 29761
imp 29762 89
= 3639 6791
imp 29764 89
imp 762 29765
imp 29766 89
imp 29767 89
all 29768
imp 29769 89
imp 758 29770
imp 29771 89
imp 3637 29772
imp 29773 89
= 778 6791
imp 29775 89
imp 762 29776
imp 29777 89
imp 29778 89
all 29779
imp 29780 89
imp 758 29781
imp 29782 89
imp 776 29783
imp 29784 89
imp 29785 13328
imp 29774 29786
= 764 3905
imp 29788 89
imp 762 29789
imp 29790 89
imp 29791 89
all 29792
imp 29793 89
imp 758 29794
imp 29795 89
imp 754 29796
imp 29797 89
imp 6502 119
imp 29798 29799
all 29800
= 708 2267
imp 29802 89
imp 706 29803
imp 29804 89
imp 29805 89
all 29806
imp 29807 89
imp 702 29808
imp 29809 89
imp 698 29810
imp 29811 89
= 721 2267
imp 29813 89
imp 706 29814
imp 29815 89
imp 29816 89
all 29817
imp 29818 89
imp 702 29819
imp 29820 89
imp 720 29821
imp 29822 89
imp 29823 119
imp 29812 29824
all 29825
all 29826
spec 737 669 4453
spec 29827 371 29828
spec 29801 17 29829
spec 29787 679 29830
mp 2132 29831 4453
* 371 679
+ 29833 51
= 29834 669
imp 29835 89
imp 2546 29836
imp 29837 89
= 29750 0
imp 753 29839
+ 12629 17
* 371 29841
+ 29842 1
= 29843 6791
imp 29844 89
imp 762 29845
imp 29846 89
imp 29847 89
all 29848
imp 29849 89
imp 758 29850
imp 29851 89
imp 29840 29852
imp 29853 89
imp 29756 29854
imp 29778 29798
all 29856
= 743 3905
imp 29858 89
imp 742 29859
imp 29860 89
imp 29861 29812
all 29862
all 29863
spec 751 669 4453
spec 29864 371 29865
spec 29857 679 29866
spec 29855 51 29867
mp 2546 4453 24850
+ 29751 51
= 29870 1
* 142 777
+ 29872 2340
* 255 763
+ 29874 2326
= 29875 1
+ 29872 142
+ 29874 255
= 29878 1
* 142 2326
* 255 26975
= 29881 1250
imp 27002 89
all 29883
imp 492 1555
= 1791 934
imp 29886 89
all 29887
imp 29888 89
imp 29889 89
imp 249 29890
imp 29891 89
imp 1307 29892
imp 29893 89
imp 29885 29894
imp 29895 89
imp 29896 89
all 29897
imp 29898 89
spec 1806 127 4453
spec 29899 371 29900
= 26975 142
= 27141 1
= 2120 255
imp 29904 89
imp 762 29905
imp 29906 89
imp 29907 89
all 29908
imp 29909 89
imp 758 29910
imp 29911 89
imp 2118 29912
imp 29913 89
= 3639 934
imp 29915 89
imp 762 29916
imp 29917 89
imp 29918 89
all 29919
imp 29920 89
imp 758 29921
imp 29922 89
imp 3637 29923
imp 29924 89
imp 2217 29904
imp 29925 29926
imp 2203 1649
imp 1648 29928
all 29929
= 708 412
imp 29931 89
imp 706 29932
imp 29933 89
imp 29934 89
all 29935
imp 29936 89
imp 702 29937
imp 29938 89
imp 698 29939
imp 29940 89
imp 697 3618
= 1773 412
imp 29943 89
all 29944
imp 29945 89
imp 29946 89
imp 742 29947
imp 29948 89
imp 702 29949
imp 29950 89
imp 29942 29951
imp 29952 89
= 743 405
imp 29953 29954
imp 29941 29955
all 29956
all 29957
spec 1839 142 4453
spec 29958 371 29959
spec 29930 17 29960
spec 29927 1 29961
mp 29914 29962 4453
mp 27002 29963 4453
= 27141 2120
spec 2218 1 4453
mp 27002 29966 4453
subst 603 1 51 29967 4974
refl 26975
law 29969
subst 29965 51 1 29968 29970
subst 29903 764 142 29964 29971
mp 29902 4453 29972
intro 29973
gen 29974
mp 29884 29901 29975
intro 29976
dne 29977
refl 29880
law 29979
subst 29882 2326 127 29978 29980
+ 6944 142
+ 6944 29982
= 1 29881
= 29881 1
* 142 27207
* 255 27282
= 29987 1
+ 6944 6944
+ 142 29989
+ 2773 2773
+ 255 29991
= 29992 1
+ 142 6944
+ 6944 29994
+ 255 2773
+ 2773 29996
+ 2773 1
= 29997 29998
spec 18681 6944 18682
refl 29995
law 30001
subst 29999 29994 29982 30000 30002
+ 255 29998
+ 2773 16737
= 30004 30005
+ 934 8
+ 5 16749
= 30007 30008
all 30009
spec 34 142 4453
spec 30010 6944 30011
spec 30006 6944 30012
subst 29993 29995 29983 30003 30013
* 142 26816
+ 23028 30015
* 255 27281
+ 13424 30017
= 30018 1
+ 142 30015
+ 255 30017
= 30021 16737
= 30017 1
+ 634 634
+ 10898 10898
= 30025 1
+ 6944 634
+ 2773 10898
= 30028 29998
refl 30027
law 30030
subst 30029 634 6944 23507 30031
+ 1 10898
= 30025 30033
refl 30024
law 30035
subst 30034 634 6944 23507 30036
subst 30026 30027 29989 30032 30037
* 255 25
+ 10898 1250
= 30039 30040
* 934 8
+ 1397 1399
= 30042 30043
all 30044
spec 74 142 4453
spec 30045 5 30046
spec 30041 5 30047
subst 30023 30024 29989 30038 30048
refl 30020
law 30050
subst 30022 30015 29989 30049 30051
+ 1 30017
= 30018 30053
spec 53 142 4453
refl 30016
law 30056
subst 30054 23028 142 30055 30057
subst 30019 30020 29990 30052 30058
* 255 558
+ 13424 1250
= 30060 30061
spec 30045 51 30046
spec 30062 26816 30063
subst 29988 30016 29990 30059 30064
subst 29988 29990 29983 30014 30065
subst 29882 2326 27207 27359 29980
subst 29985 29986 29983 30066 30067
subst 29984 29880 29983 30068 29980
+ 29989 142
+ 29991 1
+ 2773 29998
= 30071 30072
+ 15584 5
+ 30074 1
+ 15584 8
= 30075 30076
all 30077
spec 23 6944 4453
spec 30078 6944 30079
spec 30073 142 30080
= 29878 18680
= 29874 1
= 29874 1250
refl 29872
law 30085
subst 30084 777 26816 27357 30086
subst 30083 30015 29989 30049 30087
refl 29877
law 30089
subst 30082 29872 29989 30088 30090
subst 29879 30070 29983 30081 30091
subst 29879 29983 29880 30069 30092
subst 29879 29880 669 29981 30093
+ 29874 1
= 29875 30095
imp 2217 89
all 30097
imp 492 2191
= 1791 405
imp 30100 89
all 30101
imp 30102 89
imp 30103 89
imp 249 30104
imp 30105 89
imp 1307 30106
imp 30107 89
imp 30099 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
spec 1806 142 4453
spec 30113 371 30114
= 2326 255
= 764 934
imp 30117 89
imp 762 30118
imp 30119 89
imp 30120 89
all 30121
imp 30122 89
imp 758 30123
imp 30124 89
imp 754 30125
imp 30126 89
= 2120 405
imp 30128 89
imp 762 30129
imp 30130 89
imp 30131 89
all 30132
imp 30133 89
imp 758 30134
imp 30135 89
imp 2118 30136
imp 30137 89
imp 2203 30117
imp 30138 30139
imp 753 3618
= 1812 412
imp 30142 89
all 30143
imp 30144 89
imp 30145 89
imp 762 30146
imp 30147 89
imp 758 30148
imp 30149 89
imp 30141 30150
imp 30151 89
= 778 405
imp 30152 30153
imp 2230 30154
all 30155
= 708 477
imp 30157 89
imp 706 30158
imp 30159 89
imp 30160 89
all 30161
imp 30162 89
imp 702 30163
imp 30164 89
imp 698 30165
imp 30166 89
imp 697 4828
= 1773 477
imp 30169 89
all 30170
imp 30171 89
imp 30172 89
imp 742 30173
imp 30174 89
imp 702 30175
imp 30176 89
imp 30168 30177
imp 30178 89
= 743 412
imp 30179 30180
imp 30167 30181
all 30182
all 30183
spec 1839 255 4453
spec 30184 371 30185
spec 30156 5 30186
spec 30140 1 30187
mp 30127 30188 4453
mp 2217 30189 4453
spec 2204 1 4453
mp 2217 30191 4453
subst 603 1 51 30192 4974
subst 27039 51 1 30193 27061
subst 26977 778 255 30190 30194
mp 30116 4453 30195
intro 30196
gen 30197
mp 30098 30115 30198
intro 30199
dne 30200
refl 29873
law 30202
subst 30096 2340 142 30201 30203
subst 29876 29877 669 30094 30204
+ 1 29989
+ 1 30206
+ 51 30207
= 1 29875
+ 51 790
+ 29989 30210
+ 29991 27207
= 30212 1
+ 1 19958
+ 51 30214
+ 6944 30215
+ 5 2773
+ 5 30217
+ 51 30218
+ 2773 30219
= 30220 1
+ 6944 30214
+ 51 30222
+ 2773 30218
+ 51 30224
= 30225 558
= 30224 1
+ 6944 19958
+ 1 30228
+ 2773 30217
+ 5 30230
= 30231 8
+ 2773 8
+ 5 29998
= 30233 30234
+ 15584 1
+ 5 30236
= 30076 30237
all 30238
spec 34 6944 4453
spec 30239 1 30240
spec 30235 6944 30241
refl 30229
law 30243
subst 30232 30228 30206 30242 30244
spec 30235 19958 30241
subst 30227 30229 30207 30245 30246
refl 30223
law 30248
subst 30226 30222 30207 30247 30249
+ 2773 558
+ 51 29998
= 30251 30252
spec 30239 51 30240
spec 30253 30214 30254
subst 30221 30223 30208 30250 30255
+ 6944 30210
+ 6944 30257
+ 2773 27207
+ 2773 30259
= 30260 29998
= 30259 1
+ 6944 790
+ 51 30263
+ 2773 26816
+ 51 30265
= 30266 558
= 30265 1
+ 1 19957
+ 2773 5
+ 5 30270
= 30271 8
+ 1 2773
= 29998 30273
spec 15 6944 4453
spec 30274 1 30275
refl 30269
law 30277
subst 30272 19957 19958 30276 30278
spec 30235 1 30241
subst 30268 30269 30214 30279 30280
refl 30264
law 30282
subst 30267 30263 30214 30281 30283
spec 30253 790 30254
subst 30262 30264 30215 30284 30285
refl 30258
law 30287
subst 30261 30257 30215 30286 30288
spec 30073 30210 30080
subst 30213 30258 30216 30289 30290
subst 30213 30216 30208 30256 30291
+ 29989 2340
+ 29991 2326
= 30294 30071
= 2326 1
+ 790 51
= 27285 1
+ 1 558
spec 19948 1 19950
+ 1 13928
= 27291 8
refl 30301
law 30303
subst 30302 13928 558 13934 30304
+ 26816 1
+ 5 8
= 30306 30307
spec 22 1 18463
spec 30308 51 30309
subst 30298 30301 30299 30305 30310
subst 30298 30299 30210 30300 30311
= 2326 13928
= 27334 1
= 27337 1
+ 1 55
= 27340 8
refl 30316
law 30318
subst 30317 55 1 13901 30319
= 27337 14064
refl 10459
law 30322
subst 30321 55 1 13901 30323
subst 30315 30316 790 30320 30324
spec 10460 1 10466
subst 30314 10459 790 30325 30326
= 777 64
subst 30328 371 5000 5050 27511
subst 27431 10458 790 30327 30329
refl 2340
law 30331
subst 30313 1722 790 30330 30332
subst 30296 30297 30210 30312 30333
refl 30293
law 30335
subst 30295 2340 30210 30334 30336
+ 1 2326
= 29875 30338
subst 30339 29872 29989 30088 30203
subst 29876 30293 30211 30337 30340
subst 29876 30211 30208 30292 30341
subst 30209 29873 30208 30342 30203
+ 30207 51
+ 5 29991
+ 5 30345
+ 30346 51
= 30347 1
+ 51 30206
+ 1 30349
spec 19948 30206 19950
+ 30206 51
+ 1 30352
+ 30345 51
+ 5 30354
= 30355 8
= 30354 1
+ 51 29989
+ 1 30358
spec 19948 29989 19950
+ 29989 51
+ 1 30361
+ 29991 51
+ 5 30363
= 30364 8
= 30363 1
+ 51 6944
+ 6944 30367
spec 30253 6944 30254
+ 6944 19954
+ 2773 51
+ 2773 30371
= 30372 29998
spec 30274 51 30275
refl 30370
law 30375
subst 30373 19954 30367 30374 30376
spec 30073 51 30080
subst 30366 30370 30368 30377 30378
subst 30366 30368 30358 30369 30379
refl 30362
law 30381
subst 30365 30361 30358 30380 30382
+ 30345 1
+ 5 30071
= 30384 30385
spec 22 29989 18463
spec 30386 51 30387
subst 30357 30362 30359 30383 30388
subst 30357 30359 30349 30360 30389
refl 30353
law 30391
subst 30356 30352 30349 30390 30392
+ 30346 1
+ 5 30384
= 30394 30395
spec 22 30206 18463
spec 30396 51 30397
subst 30348 30353 30350 30393 30398
subst 30348 30350 30208 30351 30399
= 29870 13928
= 29751 1
* 5000 19958
* 5000 30217
= 30404 1
+ 19958 19958
+ 30217 30217
= 30407 1
+ 30217 1
= 30409 30234
spec 22 6944 18463
spec 30410 19958 30411
subst 30408 30229 30207 30245 30412
* 51 19958
+ 30414 30414
* 51 30217
+ 30416 30416
= 30417 1
+ 19958 30414
+ 30217 30416
= 30420 30409
= 30416 1
* 51 6944
+ 55 30423
* 51 2773
+ 373 30425
= 30426 1
+ 1 30423
+ 5 30425
= 30429 8
spec 56 6944 4453
refl 30428
law 30432
subst 30430 30423 6944 30431 30433
+ 1 30425
= 30426 30435
refl 30424
law 30437
subst 30436 55 1 13901 30438
subst 30427 30428 19958 30434 30439
spec 10443 6944 22101
subst 30422 30424 19958 30440 30441
refl 30419
law 30443
subst 30421 30414 19958 30442 30444
+ 1 30416
= 30417 30446
refl 30415
law 30448
subst 30447 30414 19958 30442 30449
subst 30418 30419 30406 30445 30450
spec 10460 19958 10466
subst 30405 30415 30406 30451 30452
subst 30405 30406 30207 30413 30453
* 5000 679
* 5000 29750
= 30456 10458
= 29750 1
= 29750 13
refl 679
law 30460
subst 30459 634 6944 23507 30461
subst 30458 19957 19958 30276 30462
refl 30455
law 30464
subst 30457 679 19958 30463 30465
* 1 29750
= 29751 30467
refl 29833
law 30469
subst 30468 371 5000 5050 30470
subst 30402 30455 30403 30466 30471
subst 30402 30403 30207 30454 30472
refl 29834
law 30474
subst 30401 29833 30207 30473 30475
subst 29871 30344 30208 30400 30476
subst 29871 30208 29873 30343 30477
subst 29871 29873 669 30205 30478
mp 29835 29869 30479
intro 30480
mp 29838 29868 30481
mp 29763 29832 30482
intro 30483
intro 30484
intro 30485
gen 30486
gen 30487
gen 30488
intro 30489
intro 30490
gen 30491
gen 30492
mp 2143 29747 30493
intro 30494
spec 29263 1 29264
= 2083 29107
imp 30497 89
all 30498
imp 30499 89
imp 30500 89
all 30501
imp 30502 89
= 2083 27689
imp 30504 89
all 30505
imp 30506 89
imp 30507 89
all 30508
imp 30509 89
imp 27793 2091
imp 30510 30511
spec 29162 1 29163
spec 29161 5 30513
spec 30512 0 30514
imp 27793 27749
spec 27759 5 27760
spec 30516 1 30517
mp 2091 30518 4453
mp 27757 30515 30519
= 1722 17
imp 30521 89
all 30522
imp 30523 89
spec 29178 5 29179
imp 1320 30524
imp 30524 1320
imp 30527 89
imp 30526 30528
spec 1731 5 4453
mp 30526 4453 4453
intro 30531
intro 30532
mp 30529 30530 30533
intro 30534
dne 30535
mp 1320 30536 4453
mp 30524 30525 30537
mp 30503 30520 30538
mp 29177 30496 30539
mp 1726 26935 30540
intro 30541
mp 2092 4453 30542
mp 30527 4453 4453
intro 30544
intro 30545
mp 30529 30530 30546
intro 30547
dne 30548
spec 29263 5 29264
imp 2091 27740
imp 29090 30551
all 30552
spec 29162 5 29163
spec 30553 1 30554
spec 29160 0 30555
mp 27757 27796 30519
mp 2091 30556 30557
spec 29178 1 29179
mp 1726 30559 25255
mp 29177 30558 30560
mp 30503 30550 30561
mp 30524 30549 30562
intro 30563
mp 2093 30543 30564
intro 30565
intro 30566
mp 2097 4453 30567
= 24786 2084
imp 30569 89
all 30570
imp 30571 89
imp 30572 89
all 30573
imp 30574 89
imp 30575 27793
imp 27658 30576
spec 30553 51 30554
spec 30577 1 30578
subst 27740 1 51 27058 27775
mp 27658 4453 30580
intro 30581
gen 30582
mp 26963 26968 30583
intro 30584
dne 30585
mp 27650 30579 30586
spec 27758 51 27761
imp 1322 2117
imp 2117 1322
imp 30590 89
imp 30589 30591
spec 2081 5 4453
mp 30589 4453 4453
intro 30594
intro 30595
mp 30592 30593 30596
intro 30597
dne 30598
imp 27043 1320
imp 1320 27043
imp 30601 89
imp 30600 30602
mp 30601 4453 4453
intro 30604
intro 30605
mp 30603 4453 30606
intro 30607
dne 30608
mp 1320 30609 4453
mp 27043 4453 30610
intro 30611
mp 1322 30599 30612
spec 2116 1 30613
mp 1823 30614 4453
subst 27793 1 51 30615 27804
mp 27650 4453 30616
intro 30617
gen 30618
mp 27785 27786 30619
intro 30620
dne 30621
mp 27643 30588 30622
mp 30575 30587 30623
mp 2091 4453 30624
intro 30625
= 27651 29107
imp 30627 89
all 30628
imp 30629 89
imp 30630 89
all 30631
imp 30632 89
imp 29130 27793
imp 30633 30634
spec 30553 0 30554
spec 30635 1 30636
mp 30503 30637 30538
spec 27758 0 27761
mp 2092 4453 4453
intro 30640
intro 30641
mp 2095 4453 30642
intro 30643
dne 30644
mp 1320 30645 4453
mp 1721 25254 30646
mp 1726 30559 30647
mp 29177 30639 30648
mp 29130 30638 30649
mp 2091 4453 30650
intro 30651
mp 1322 30626 30652
intro 30653
dne 30654
intro 30655
mp 2098 30568 30656
intro 30657
gen 30658
gen 30659
mp 2103 30495 30660
intro 30661
imp 2115 1824
spec 1826 5 4453
spec 30663 1 30664
mp 1823 30665 4453
imp 206 30524
imp 30524 206
imp 30668 89
imp 30667 30669
= 1722 127
imp 30671 89
all 30672
imp 30673 89
imp 206 30674
imp 30674 206
imp 30676 89
imp 30675 30677
imp 30678 89
imp 2115 30679
imp 206 23096
imp 23096 206
imp 30682 89
imp 30681 30683
imp 30684 89
imp 2058 30685
all 30686
spec 2036 5 4453
spec 30687 371 30688
spec 30680 1 30689
mp 1823 30690 4453
mp 30667 4453 4453
intro 30692
intro 30693
mp 30670 30691 30694
intro 30695
dne 30696
mp 206 30697 4453
mp 30524 30549 30698
mp 1320 4453 30699
intro 30700
mp 207 30666 30701
intro 30702
gen 30703
intro 30704
mp 2077 4453 30705
= 0 51
spec 25645 51 25646
mp 11240 30708 11249
imp 2115 206
all 30710
imp 1320 30711
imp 30711 1320
imp 30713 89
imp 30712 30714
spec 2072 5 4453
mp 30712 4453 4453
intro 30717
intro 30718
mp 30715 30716 30719
intro 30720
dne 30721
mp 1320 30722 4453
spec 30710 1 30723
mp 1823 30724 4453
subst 603 1 0 30725 4974
subst 13263 1 51 27795 30726
mp 30707 30709 30727
mp 89 4453 30728
intro 30729
gen 30730
mp 27785 27786 30731
intro 30732
dne 30733
intro 30734
intro 30735
mp 2078 30706 30736
intro 30737
gen 30738
mp 2082 30662 30739
intro 30740
imp 1802 206
all 30742
imp 562 30743
imp 24075 30744
spec 2064 1 4453
spec 2063 0 30746
spec 30745 371 30747
mp 29177 30748 30560
= 5000 371
spec 756 51 4453
mp 30750 30751 24847
intro 30752
mp 758 30749 30753
intro 30754
mp 2068 4453 30755
spec 30710 1 4453
mp 1823 30757 4453
subst 27793 1 0 30758 27804
mp 30503 4453 30759
intro 30760
gen 30761
mp 27785 27786 30762
intro 30763
dne 30764
mp 29177 30496 30765
mp 1726 26935 30766
intro 30767
mp 2069 30756 30768
intro 30769
gen 30770
mp 2073 30741 30771
intro 30772
imp 706 119
imp 2567 30774
imp 1353 30775
all 30776
spec 1915 5 4453
spec 30777 1 30778
spec 1913 17 30779
= 24102 1841
imp 30781 89
all 30782
imp 30783 89
imp 30784 89
all 30785
imp 30786 89
+ 934 636
= 1696 30788
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
+ 934 634
= 30796 1697
imp 30797 89
all 30798
imp 30799 89
imp 30800 89
all 30801
imp 30802 89
imp 30803 1704
imp 30795 30804
= 23955 1409
imp 30806 89
all 30807
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
imp 1416 30812
imp 24389 30813
all 30814
all 30815
spec 1365 5 4453
spec 30816 1 30817
spec 1363 127 30818
spec 30805 17 30819
imp 697 1570
= 1773 255
imp 30822 89
all 30823
imp 30824 89
imp 30825 89
imp 742 30826
imp 30827 89
imp 702 30828
imp 30829 89
imp 30821 30830
imp 30831 89
= 1705 30788
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
all 30837
imp 30838 89
imp 30832 30839
+ 405 498
= 1756 30841
imp 30842 89
all 30843
imp 30844 89
imp 30845 89
all 30846
imp 30847 89
imp 29896 30848
all 30849
spec 1851 127 4453
spec 30850 5 30851
spec 30840 1 30852
mp 2058 30853 4453
mp 24146 30820 30854
mp 30787 30855 4453
mp 1848 30780 30856
mp 2055 4453 4453
intro 30858
intro 30859
mp 2057 4453 30860
intro 30861
dne 30862
imp 13348 562
imp 18040 30864
spec 11245 183 11246
spec 30865 5 30866
imp 112 1280
spec 190 0 4453
spec 30868 17 30869
mp 13262 30870 13269
mp 18036 30867 30871
mp 20086 30872 4453
mp 1307 30863 30873
mp 2053 30874 25896
intro 30875
dne 30876
mp 249 30857 30877
mp 20086 30878 4453
intro 30879
gen 30880
intro 30881
intro 30882
gen 30883
gen 30884
gen 30885
mp 2065 30773 30886
intro 30887
= 24093 1757
imp 30889 89
all 30890
imp 30891 89
imp 30892 89
all 30893
imp 30894 89
= 1705 3491
imp 30896 89
all 30897
imp 30898 89
imp 30899 89
all 30900
imp 30901 89
imp 30902 1745
spec 1766 5 4453
spec 30903 17 30904
= 3580 1337
imp 30906 89
all 30907
imp 30908 89
imp 30909 89
all 30910
imp 30911 89
imp 1353 30912
all 30913
spec 1716 5 4453
spec 30914 1 30915
spec 1714 17 30916
+ 255 636
= 1705 30918
imp 30919 89
all 30920
imp 30921 89
imp 30922 89
all 30923
imp 30924 89
imp 1784 30925
spec 24051 5 24052
spec 30926 1 30927
mp 1802 30928 4453
mp 1848 30917 30929
subst 24132 1 0 4453 30930
mp 30895 30905 30931
intro 30932
mp 2029 4453 30933
= 1773 0
imp 30935 89
all 30936
imp 30937 89
imp 30938 89
imp 742 30939
imp 30940 89
imp 702 30941
imp 30942 89
imp 720 30943
imp 30944 89
imp 30945 89
all 30946
imp 2021 89
all 30948
imp 30949 89
spec 1806 0 4453
spec 30950 5 30951
imp 2690 206
+ 636 5
= 30954 0
imp 30955 89
all 30956
imp 30957 89
imp 30958 89
imp 706 30959
imp 30960 89
imp 2696 30961
imp 30962 89
imp 30953 30963
imp 30964 89
imp 30965 206
spec 2023 17 4453
spec 30966 1 30967
mp 30945 30968 4453
imp 3498 119
imp 119 3498
imp 30971 89
imp 30970 30972
= 17 142
imp 2690 30974
+ 636 127
= 30976 255
imp 30977 89
all 30978
imp 30979 89
imp 30980 89
imp 16650 30981
imp 30982 89
imp 2696 30983
imp 30984 89
imp 30975 30985
imp 30986 89
imp 3553 685
imp 685 3553
imp 30989 89
imp 30988 30990
imp 30991 89
imp 30965 30992
imp 30987 30993
imp 1944 17523
= 1955 934
imp 30996 89
all 30997
imp 30998 89
imp 30999 89
imp 1954 31000
imp 31001 89
imp 1950 31002
imp 31003 89
imp 30995 31004
imp 31005 89
imp 1944 206
= 1968 0
imp 31008 89
all 31009
imp 31010 89
imp 31011 89
imp 678 31012
imp 31013 89
imp 1950 31014
imp 31015 89
imp 31007 31016
imp 31017 89
+ 405 1397
+ 0 1399
= 31019 31020
imp 31021 89
all 31022
imp 31023 89
imp 31024 89
all 31025
imp 31026 89
imp 31027 119
imp 119 31027
imp 31029 89
imp 31028 31030
imp 31031 89
imp 31018 31032
imp 31006 31033
all 31034
= 5 934
imp 8348 31036
= 23814 405
imp 31038 89
all 31039
imp 31040 89
imp 31041 89
imp 3136 31042
imp 31043 89
imp 17372 31044
imp 31045 89
imp 31037 31046
imp 31047 89
imp 8348 621
+ 1399 5
= 31050 127
imp 31051 89
all 31052
imp 31053 89
imp 31054 89
imp 18266 31055
imp 31056 89
imp 17372 31057
imp 31058 89
imp 31049 31059
imp 31060 89
+ 412 1614
= 31062 24390
imp 31063 89
all 31064
imp 31065 89
imp 31066 89
all 31067
imp 31068 89
imp 31069 119
imp 119 31069
imp 31071 89
imp 31070 31072
imp 31073 89
imp 31061 31074
imp 31048 31075
all 31076
all 31077
imp 6453 1945
= 23847 142
imp 31080 89
all 31081
imp 31082 89
imp 31083 89
imp 3321 31084
imp 31085 89
imp 12829 31086
imp 31087 89
imp 31079 31088
imp 31089 89
imp 6453 621
+ 1616 5
= 31092 127
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
imp 954 31097
imp 31098 89
imp 12829 31099
imp 31100 89
imp 31091 31101
imp 31102 89
= 29617 12556
imp 31104 89
all 31105
imp 31106 89
imp 31107 89
all 31108
imp 31109 89
imp 31110 119
imp 119 31110
imp 31112 89
imp 31111 31113
imp 31114 89
imp 31103 31115
imp 31090 31116
all 31117
all 31118
all 31119
spec 1990 17 4453
spec 31120 127 31121
spec 31078 0 31122
spec 31035 5 31123
spec 30994 1 31124
mp 2004 31125 4453
mp 30945 31126 4453
mp 30970 4453 4453
intro 31128
intro 31129
mp 30973 31127 31130
intro 31131
dne 31132
= 3580 3546
imp 31134 89
all 31135
imp 31136 89
imp 31137 89
all 31138
imp 31139 89
imp 11131 31140
spec 1769 17 4453
spec 31141 127 31142
mp 2763 31143 4453
mp 3498 31133 31144
subst 685 1 0 30969 31145
mp 492 4453 31146
intro 31147
gen 31148
mp 30947 30952 31149
intro 31150
dne 31151
intro 31152
mp 2030 30934 31153
intro 31154
intro 31155
gen 31156
gen 31157
gen 31158
mp 2037 30888 31159
intro 31160
= 0 0
imp 492 31162
+ 70 0
= 31164 0
imp 31165 89
all 31166
imp 31167 89
imp 31168 89
imp 1307 31169
imp 31170 89
imp 1307 31171
imp 31172 89
imp 31163 31173
imp 31174 89
= 1993 0
imp 31176 89
all 31177
imp 31178 89
imp 31179 89
imp 1460 31180
imp 31181 89
imp 702 31182
imp 31183 89
imp 698 31184
imp 31185 89
imp 30945 119
imp 31186 31187
imp 2690 492
= 2697 0
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
imp 2567 31194
imp 31195 89
imp 2696 31196
imp 31197 89
imp 31189 31198
imp 31199 89
imp 30965 119
imp 31200 31201
all 31202
all 31188
all 31204
spec 2009 0 4453
spec 31205 5 31206
spec 31203 1 31207
spec 31188 0 31208
mp 2021 31209 4453
intro 13283
mp 31163 4453 31211
mp 1307 4453 4453
* 5 0
+ 31214 0
= 31215 0
spec 31166 0 4453
+ 10930 0
= 31218 1
= 31218 13963
mul0 5
law 31221
refl 31215
law 31223
subst 31220 31214 0 31222 31224
subst 31219 10938 0 10940 31225
mp 31216 31217 31226
intro 31227
mp 31168 31213 31228
intro 31229
intro 31230
mp 31172 31212 31231
intro 31232
mp 31175 31210 31233
intro 31234
gen 31235
gen 31236
mp 2024 31161 31237
intro 31238
imp 16650 1995
imp 31240 89
= 2697 255
imp 31242 89
all 31243
imp 31244 89
imp 31245 89
imp 2567 31246
imp 31247 89
= 127 17
imp 668 31243
imp 31250 89
imp 31249 89
imp 119 31252
+ 634 127
= 31254 255
imp 31255 89
imp 16654 31256
imp 31257 89
= 4004 934
imp 31259 89
all 31260
imp 31261 89
+ 10898 142
= 31263 934
imp 31264 89
imp 31262 31265
imp 31266 89
+ 1248 1
= 31268 934
imp 31269 89
imp 18266 31270
imp 31271 89
imp 15255 89
imp 37 31273
imp 31274 89
imp 31272 31275
imp 31267 31276
= 3943 405
imp 31278 89
all 31279
imp 31280 89
+ 12629 255
= 31282 405
imp 31283 89
imp 31281 31284
imp 31285 89
+ 1397 1
= 31287 405
imp 31288 89
imp 954 31289
imp 31290 89
imp 22477 89
imp 684 31292
imp 31293 89
imp 31291 31294
imp 31286 31295
all 31296
* 405 142
+ 31298 17
= 31299 412
imp 31300 89
imp 15165 31301
imp 31302 89
+ 1614 1
= 31304 412
imp 31305 89
imp 3963 31306
imp 31307 89
= 142 5
imp 31309 686
imp 31310 89
imp 31308 31311
imp 31303 31312
all 31313
all 31314
+ 10546 17
= 31316 477
imp 31317 89
imp 15974 31318
imp 31319 89
+ 3848 1
= 31321 477
imp 31322 89
imp 13335 31323
imp 31324 89
imp 31325 688
imp 31320 31326
all 31327
all 31328
all 31329
= 670 487
imp 31331 89
imp 668 31332
imp 31333 89
= 679 487
imp 31335 89
imp 678 31336
imp 31337 89
imp 31338 688
imp 31334 31339
all 31340
all 31341
all 31342
all 31343
spec 695 255 4453
spec 31344 142 31345
spec 31330 5 31346
spec 31315 127 31347
spec 31297 1 31348
spec 31277 17 31349
mp 31258 31350 4453
mp 31251 31351 4453
mp 31249 4453 4453
intro 31353
intro 31354
mp 31253 31352 31355
intro 31356
dne 31357
intro 31358
mp 668 4453 4453
mp 31242 31360 4453
intro 31361
mp 31251 31359 31362
mp 31249 4453 31363
intro 31364
gen 31365
mp 31244 4453 31366
intro 31367
dne 31368
intro 31369
mp 31245 4453 4453
intro 31371
intro 31372
mp 31247 4453 31373
intro 31374
dne 31375
mp 31245 31370 31376
intro 31377
mp 2567 4453 4453
intro 31379
intro 31380
mp 31247 4453 31381
intro 31382
dne 31383
mp 2567 31378 31384
intro 31385
imp 2690 23812
imp 2696 31248
imp 31388 89
imp 31387 31389
mp 31388 4453 4453
intro 31391
intro 31392
mp 31390 4453 31393
intro 31394
dne 31395
= 0 127
imp 31397 89
= 2 142
imp 31399 89
all 31400
imp 31401 89
spec 13266 127 13267
spec 112 127 4453
mp 31402 31403 31404
subst 206 0 127 4453 13283
mp 2690 4453 31406
intro 31407
mp 31398 31405 31408
mp 2696 31396 31409
mp 31248 31386 31410
intro 31411
mp 16650 4453 4453
mp 1994 31413 4453
intro 31414
mp 31241 31412 31415
mp 37 4453 31416
intro 31417
gen 31418
mp 1996 4453 31419
intro 31420
dne 31421
intro 31422
mp 1997 4453 4453
intro 31424
intro 31425
mp 1999 4453 31426
intro 31427
dne 31428
mp 1997 31423 31429
intro 31430
mp 1460 4453 4453
intro 31432
intro 31433
mp 1999 4453 31434
intro 31435
dne 31436
mp 1460 31431 31437
intro 31438
mp 2001 4453 4453
intro 31440
intro 31441
mp 2003 4453 31442
intro 31443
dne 31444
mp 702 31445 23763
mp 2000 31439 31446
mp 119 4453 31447
intro 31448
mp 1772 4453 4453
intro 31450
intro 31451
mp 1783 4453 31452
intro 31453
dne 31454
mp 697 31455 4453
subst 603 1 127 31456 4974
mp 1992 4453 4453
intro 31458
intro 31459
mp 2003 4453 31460
intro 31461
dne 31462
mp 697 31463 4453
subst 685 127 1 31457 31464
mp 119 4453 31465
intro 31466
mp 2750 31449 31467
intro 31468
dne 31469
intro 31470
intro 31471
gen 31472
gen 31473
gen 31474
gen 31475
mp 2010 31239 31476
intro 31477
= 29599 24169
imp 31479 89
all 31480
imp 31481 89
imp 31482 89
all 31483
imp 31484 89
= 388 934
imp 31486 89
all 31487
imp 31488 89
imp 18266 685
imp 31489 31490
imp 31485 31491
imp 954 119
imp 3321 31493
imp 24321 31494
all 31495
spec 1915 142 4453
spec 31496 5 31497
spec 31492 1 31498
= 1408 1496
imp 31500 89
all 31501
imp 31502 89
imp 31503 89
all 31504
imp 31505 89
= 29599 1617
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
all 31511
imp 31512 89
imp 24336 31485
imp 31513 31514
= 29617 24314
imp 31516 89
all 31517
imp 31518 89
imp 31519 89
all 31520
imp 31521 89
imp 24321 31522
imp 29624 31523
all 31524
spec 29548 5 29549
spec 31525 127 31526
spec 31515 1 31527
imp 8348 1570
= 31050 255
imp 31530 89
all 31531
imp 31532 89
imp 31533 89
imp 18266 31534
imp 31535 89
imp 17372 31536
imp 31537 89
imp 31529 31538
imp 31539 89
imp 31540 24344
spec 30850 142 30851
spec 31541 5 31542
mp 1966 31543 4453
mp 31506 31528 31544
imp 24307 24336
imp 29311 31546
= 12691 24314
imp 31548 89
all 31549
imp 31550 89
imp 31551 89
all 31552
imp 31553 89
imp 24321 31554
imp 29569 31555
all 31556
spec 29548 127 29549
spec 31557 17 31558
spec 31547 1 31559
mp 1407 31560 4453
= 24021 1400
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
= 24337 23966
imp 31569 89
all 31570
imp 31571 89
imp 31572 89
all 31573
imp 31574 89
imp 24176 31575
spec 24354 1 24355
spec 31576 17 31577
imp 8348 1771
= 31050 142
imp 31580 89
all 31581
imp 31582 89
imp 31583 89
imp 18266 31584
imp 31585 89
imp 17372 31586
imp 31587 89
imp 31579 31588
imp 31589 89
= 24337 11273
imp 31591 89
all 31592
imp 31593 89
imp 31594 89
all 31595
imp 31596 89
imp 31590 31597
spec 24051 142 24052
spec 31598 1 31599
mp 1979 31600 4453
mp 31568 31578 31601
mp 30812 31561 31602
mp 24161 31545 31603
mp 1416 31499 31604
mp 1963 4453 4453
intro 31606
intro 31607
mp 1965 4453 31608
intro 31609
dne 31610
= 0 142
imp 31612 89
= 2 255
imp 31614 89
all 31615
imp 31616 89
spec 13266 142 13267
spec 112 142 4453
mp 31617 31618 31619
subst 206 0 142 4453 13283
mp 1944 4453 31621
intro 31622
mp 31613 31620 31623
mp 1950 31611 31624
mp 1954 4453 4453
intro 31626
intro 31627
mp 1961 31625 31628
intro 31629
dne 31630
mp 1954 31605 31631
mp 1976 4453 4453
intro 31633
intro 31634
mp 1978 4453 31635
intro 31636
dne 31637
mp 1950 31638 31624
mp 678 4453 4453
intro 31640
intro 31641
mp 1974 31639 31642
intro 31643
dne 31644
mp 678 31632 31645
mp 119 4453 31646
intro 31647
mp 1967 4453 4453
intro 31649
intro 31650
mp 1978 4453 31651
intro 31652
dne 31653
mp 1944 31654 4453
subst 603 1 17 31655 4974
+ 255 1927
+ 142 48
= 31657 31658
imp 31659 89
all 31660
imp 31661 89
imp 31662 89
all 31663
imp 31664 89
imp 31665 31249
imp 31249 31665
imp 31667 89
imp 31666 31668
+ 934 1927
= 31670 1929
imp 31671 89
all 31672
imp 31673 89
imp 31674 89
all 31675
imp 31676 89
imp 31677 15255
imp 15255 31677
imp 31679 89
imp 31678 31680
imp 31681 89
spec 1942 127 4453
spec 31682 17 31683
mp 31666 4453 4453
intro 31685
intro 31686
mp 31669 31684 31687
intro 31688
dne 31689
+ 934 69
= 31691 24288
imp 31692 89
all 31693
imp 31694 89
imp 31695 89
all 31696
imp 31697 89
subst 31698 142 0 4453 4453
mp 31665 31690 31699
subst 15255 17 1 31656 31700
mp 1946 4453 4453
intro 31702
intro 31703
mp 1965 4453 31704
intro 31705
dne 31706
mp 1944 31707 4453
subst 685 127 1 31701 31708
mp 119 4453 31709
intro 31710
mp 23379 31648 31711
intro 31712
dne 31713
intro 31714
mp 1980 4453 31715
= 1408 1400
imp 31717 89
all 31718
imp 31719 89
imp 31720 89
all 31721
imp 31722 89
= 1398 24382
imp 31724 89
all 31725
imp 31726 89
imp 31727 89
all 31728
imp 31729 89
= 24329 24390
imp 31731 89
all 31732
imp 31733 89
imp 31734 89
all 31735
imp 31736 89
imp 31485 24336
imp 31737 31738
spec 31557 5 31558
spec 31739 17 31740
= 24337 24390
imp 31742 89
all 31743
imp 31744 89
imp 31745 89
all 31746
imp 31747 89
imp 31485 31748
spec 24354 5 24355
spec 31749 127 31750
mp 31506 31751 31544
mp 31730 31741 31752
subst 621 5 1 4453 4869
subst 31597 1 5 31754 31601
mp 31723 31753 31755
intro 31756
mp 1981 31716 31757
intro 31758
intro 31759
intro 31760
gen 31761
gen 31762
gen 31763
gen 31764
gen 31765
mp 1991 31478 31766
intro 31767
+ 142 11017
= 31769 1
= 1928 1
= 1928 128
spec 49 1 4453
refl 1929
law 31774
subst 31772 48 0 31773 31775
subst 31771 13010 17 13016 31776
subst 31770 1929 17 31777 4453
= 1 31769
= 31769 143
refl 1928
law 31781
subst 31780 1927 0 11038 31782
subst 31770 13012 127 19489 31783
subst 31779 1928 127 31784 31782
subst 15255 1928 17 31778 31785
mp 31249 4453 31786
intro 31787
gen 31788
mp 1932 4453 31789
intro 31790
dne 31791
mp 37 4453 31792
intro 31793
gen 31794
mp 1935 4453 31795
intro 31796
dne 31797
intro 31798
mp 1937 4453 31799
+ 142 1927
= 31801 1929
imp 31802 89
all 31803
imp 31804 89
imp 31805 89
all 31806
imp 31807 89
+ 17 1927
= 31809 1929
imp 31810 89
all 31811
imp 31812 89
imp 31813 89
all 31814
imp 31815 89
spec 1925 0 4453
spec 31816 5 31817
subst 31808 5 1 4453 31818
intro 31819
mp 1938 31800 31820
intro 31821
gen 31822
gen 31823
mp 1943 31768 31824
intro 31825
+ 5 10930
+ 5 70
= 31827 31828
imp 31829 89
all 31830
imp 31831 89
spec 1922 0 4453
+ 1 31214
= 31834 31834
spec 31830 0 4453
refl 31834
law 31837
mp 31835 31836 31838
intro 31839
mp 31832 31833 31840
intro 31841
gen 31842
gen 31843
mp 1926 31826 31844
intro 31845
imp 2922 685
imp 136 31847
spec 229 5 4453
spec 31848 1 31849
+ 5 142
= 388 31851
imp 31852 89
all 31853
imp 31854 89
imp 31855 136
imp 1360 31856
+ 5 255
= 184 31858
imp 31859 89
all 31860
imp 31861 89
imp 31862 123
imp 1416 31863
all 31864
spec 1909 17 4453
spec 31865 5 31866
spec 31857 1 31867
mp 1704 31868 4453
= 128 1901
imp 31870 89
all 31871
imp 31872 89
imp 3111 15169
imp 16650 31874
spec 15178 17 15179
spec 31875 42 31876
mp 1460 31877 4453
spec 31871 1 4453
spec 13004 1 13005
mp 17840 31879 31880
intro 31881
mp 31873 31878 31882
mp 1905 31869 31883
mp 123 31850 31884
= 7 1855
imp 31886 89
all 31887
imp 31888 89
= 184 31851
imp 31890 89
all 31891
imp 31892 89
imp 31893 123
imp 1353 31894
spec 31865 1 31866
spec 31895 5 31896
imp 1360 3587
= 24021 24382
imp 31899 89
all 31900
imp 31901 89
imp 31902 89
all 31903
imp 31904 89
imp 1416 31905
all 31906
spec 1716 17 4453
spec 31907 5 31908
spec 31898 1 31909
mp 1704 31910 4453
mp 1713 31897 31911
= 128 1855
imp 31913 89
all 31914
imp 31915 89
spec 20992 18473 20993
mp 742 31917 4453
= 18 18473
spec 31914 5 4453
spec 13004 5 13005
mp 31919 31920 31921
intro 31922
mp 31916 31918 31923
mp 31889 31912 31924
mp 219 31885 31925
intro 31926
intro 31927
intro 31928
gen 31929
gen 31930
gen 31931
mp 1916 31846 31932
intro 31933
+ 1901 1
= 31935 17
imp 31936 89
all 31937
imp 31938 89
= 388 1853
imp 31940 89
all 31941
imp 31942 89
+ 1853 1
= 31944 5
imp 31945 89
all 31946
imp 31947 89
imp 31948 15169
imp 31943 31949
spec 15178 42 15179
spec 31950 5 31951
mp 1905 31952 4453
imp 201 31948
imp 1353 31954
+ 17016 1
= 31956 5
imp 31957 89
all 31958
imp 31959 89
imp 201 31960
imp 1416 31961
all 31962
spec 1899 17 4453
spec 31963 1 31964
spec 31955 5 31965
mp 1713 31966 31911
mp 215 26193 4453
mp 249 31967 31968
mp 31939 31953 31969
mp 17244 17245 31970
intro 31971
dne 31972
intro 31973
intro 31974
gen 31975
gen 31976
gen 31977
mp 1910 31934 31978
intro 31979
= 128 276
imp 31981 89
all 31982
imp 31983 89
imp 15169 136
imp 31984 31985
spec 17983 6 17984
spec 31986 1 31987
mp 17802 31988 26787
mp 201 31989 4453
= 29370 17
imp 31991 89
all 31992
imp 31993 89
= 174 17
imp 31995 89
all 31996
imp 31997 89
= 29370 150
imp 31999 89
all 32000
imp 32001 89
+ 142 255
+ 32003 1
= 32004 148
imp 32005 89
all 32006
imp 32007 89
= 149 5
imp 32009 89
all 32010
imp 32011 89
= 32004 5
imp 32013 89
all 32014
imp 32015 89
imp 32012 32016
imp 32008 32017
+ 255 934
+ 32019 1
= 32020 17
imp 32021 89
all 32022
imp 32023 89
= 32020 5
imp 32025 89
all 32026
imp 32027 89
imp 123 32028
imp 32024 32029
all 32030
spec 140 1855 4453
spec 32031 25 32032
spec 32018 5 32033
= 32004 16821
imp 32035 89
all 32036
imp 32037 89
imp 16741 32038
imp 18032 32039
= 16688 3039
imp 32041 89
all 32042
imp 32043 89
imp 123 32044
imp 25847 32045
all 32046
+ 18315 1
= 32048 150
imp 32049 89
all 32050
imp 32051 89
imp 123 32052
imp 25858 32053
all 32054
all 32055
spec 159 17 4453
spec 32056 17 32057
spec 32047 127 32058
spec 32040 1 32059
mp 20134 32060 20189
imp 207 16741
imp 23274 32062
spec 576 127 4453
spec 32063 1 32064
+ 148 1250
= 1336 32066
imp 32067 89
all 32068
imp 32069 89
imp 32070 89
all 32071
imp 32072 89
imp 32073 11131
imp 11131 32073
imp 32075 89
imp 32074 32076
+ 16687 1399
= 1398 32078
imp 32079 89
all 32080
imp 32081 89
imp 32082 89
all 32083
imp 32084 89
imp 32085 23274
imp 23274 32085
imp 32087 89
imp 32086 32088
imp 32089 89
+ 1874 1616
= 24168 32091
imp 32092 89
all 32093
imp 32094 89
imp 32095 89
all 32096
imp 32097 89
= 1399 5
imp 32099 89
all 32100
imp 32101 89
imp 32098 32102
imp 32102 32098
imp 32104 89
imp 32103 32105
imp 32106 89
all 32107
spec 1889 127 4453
spec 32108 17 32109
spec 32090 1 32110
mp 32074 4453 4453
intro 32112
intro 32113
mp 32077 32111 32114
intro 32115
dne 32116
= 1 150
refl 25
law 32119
subst 32118 25 5 4453 32120
subst 24161 5 25 32121 4453
mp 32073 32117 32122
mp 11131 32065 32123
mp 207 32124 4453
mp 3111 32061 32125
mp 32002 32034 32126
= 150 1
imp 32128 32012
spec 125 25 4453
spec 32129 5 32130
mp 120 32131 4453
mp 31998 32127 32132
intro 32133
imp 13328 89
imp 13348 32135
spec 204 17 4453
spec 32136 5 32137
mp 20086 32138 4453
= 13012 1
= 13012 128
subst 603 1 0 4453 4974
refl 13010
law 32143
subst 32141 0 1 32142 32144
subst 32140 25 5 4453 32145
= 1 13012
subst 32147 13010 17 13016 32144
subst 13328 13010 5 32146 32148
mp 37 32139 32149
intro 32150
mp 207 32134 32151
mp 31994 4453 32152
intro 32153
gen 32154
mp 122 31990 32155
intro 32156
dne 32157
intro 32158
intro 32159
gen 32160
gen 32161
gen 32162
mp 1900 31980 32163
intro 32164
imp 31140 11131
spec 1766 17 4453
spec 32166 1 32167
+ 1874 634
+ 13012 636
= 32169 32170
imp 32171 89
all 32172
imp 32173 89
imp 32174 89
all 32175
imp 32176 89
+ 1855 1248
+ 13010 1250
= 32178 32179
imp 32180 89
all 32181
imp 32182 89
imp 32183 89
all 32184
imp 32185 89
= 1345 3546
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
all 32191
imp 32192 89
imp 32186 32193
+ 1853 1397
+ 1855 1399
= 32195 32196
imp 32197 89
all 32198
imp 32199 89
imp 32200 89
all 32201
imp 32202 89
imp 32203 24389
all 32204
imp 29615 29606
all 32206
all 32207
spec 1867 17 4453
spec 32208 1 32209
spec 32205 0 32210
spec 32194 5 32211
+ 29115 1248
= 32213 1346
imp 32214 89
all 32215
imp 32216 89
imp 32217 89
all 32218
imp 32219 89
= 1 13010
refl 13965
law 32222
subst 32221 13965 5 21024 32223
refl 8
law 32225
spec 31898 8 31909
mp 1882 32227 4453
subst 3587 8 8 32226 32228
subst 32220 5 13965 32224 32229
mp 32177 32212 32230
mp 30902 32168 32231
intro 32232
mp 1883 4453 32233
= 32169 1706
imp 32235 89
all 32236
imp 32237 89
imp 32238 89
all 32239
imp 32240 89
+ 29115 1250
= 3580 32242
imp 32243 89
all 32244
imp 32245 89
imp 32246 89
all 32247
imp 32248 89
imp 32220 32249
spec 31907 8 31908
spec 32250 5 32251
+ 18686 1250
= 3580 32253
imp 32254 89
all 32255
imp 32256 89
imp 32257 89
all 32258
imp 32259 89
imp 32193 32186
imp 24389 32203
all 32262
all 29616
all 32264
spec 1872 17 4453
spec 32265 1 32266
spec 32263 0 32267
spec 32261 5 32268
spec 31141 1 31142
mp 1745 32270 4453
mp 30902 32269 32271
subst 32260 8 8 32226 32272
subst 32220 13965 5 21024 32273
mp 32241 32252 32274
intro 32275
mp 1884 32234 32276
intro 32277
gen 32278
gen 32279
gen 32280
mp 1890 32165 32281
intro 32282
+ 28038 1397
+ 29361 1399
= 32284 32285
imp 32286 89
all 32287
imp 32288 89
imp 32289 89
all 32290
imp 32291 89
+ 28040 1614
+ 32003 1616
= 32293 32294
imp 32295 89
all 32296
imp 32297 89
imp 32298 89
all 32299
imp 32300 89
= 29419 32285
imp 32302 89
all 32303
imp 32304 89
spec 32299 5 4453
spec 32303 1 4453
= 29419 1
= 1 29377
= 29377 1
subst 32310 29360 29341 29376 29381
subst 32309 1856 29341 32311 29380
subst 29344 29341 1856 32312 29358
subst 29434 1336 1337 4453 29441
subst 29336 29319 1856 32313 32314
= 1 29335
subst 32316 29318 29391 29443 29441
subst 32308 29393 29391 29418 29424
subst 32308 29391 29318 32317 32318
subst 32308 29318 1856 32315 32319
mp 1857 32307 32320
intro 32321
mp 32305 32306 32322
intro 32323
mp 32301 4453 32324
intro 32325
gen 32326
mp 1340 4453 32327
intro 32328
dne 32329
mp 32292 4453 32330
intro 32331
gen 32332
mp 1343 4453 32333
intro 32334
dne 32335
intro 32336
gen 32337
gen 32338
gen 32339
gen 32340
mp 1873 32283 32341
intro 32342
subst 32310 29341 29319 29359 32311
subst 32308 1856 29319 32344 4453
= 1 29419
subst 32346 1854 29391 32318 29423
subst 29336 29391 1854 32347 29443
subst 29336 1854 29319 32345 32348
mp 29320 29334 32349
mp 1338 29317 32350
intro 32351
mp 29315 29316 32352
intro 32353
mp 29311 4453 32354
intro 32355
gen 32356
mp 1859 4453 32357
intro 32358
dne 32359
mp 1407 4453 32360
intro 32361
gen 32362
mp 1862 4453 32363
intro 32364
dne 32365
intro 32366
gen 32367
gen 32368
gen 32369
gen 32370
mp 1868 32343 32371
intro 32372
imp 732 89
all 32374
spec 11199 5 11200
= 1696 30918
imp 32377 89
all 32378
imp 32379 89
imp 32380 89
all 32381
imp 32382 89
spec 32381 1 4453
+ 127 10930
= 31828 32385
spec 1843 0 4453
= 1756 1
+ 163 17
= 32389 1
+ 142 10916
= 1 32391
= 32391 1
= 32391 143
refl 32385
law 32395
subst 32394 10930 0 10947 32396
subst 32393 13012 127 19489 32397
subst 32392 32385 127 32398 32396
= 162 255
imp 32400 89
imp 678 32401
imp 32402 89
imp 32403 89
all 32404
imp 32405 89
imp 2696 32406
imp 32407 89
imp 31189 32408
imp 32409 89
imp 2690 1570
= 30954 255
imp 32412 89
all 32413
imp 32414 89
imp 32415 89
imp 706 32416
imp 32417 89
imp 2696 32418
imp 32419 89
imp 32411 32420
imp 32421 89
imp 32422 722
imp 32410 32423
imp 1944 492
= 25762 934
imp 32426 89
imp 18266 32427
imp 32428 89
imp 32429 89
all 32430
imp 32431 89
imp 1950 32432
imp 32433 89
imp 32425 32434
imp 32435 89
imp 1944 1555
= 1968 934
imp 32438 89
all 32439
imp 32440 89
imp 32441 89
imp 678 32442
imp 32443 89
imp 1950 32444
imp 32445 89
imp 32437 32446
imp 32447 89
imp 32448 680
imp 32436 32449
all 32450
= 708 405
imp 32452 89
imp 706 32453
imp 32454 89
imp 32455 89
all 32456
imp 32457 89
imp 702 32458
imp 32459 89
imp 698 32460
imp 32461 89
imp 697 2191
= 1773 405
imp 32464 89
all 32465
imp 32466 89
imp 32467 89
imp 742 32468
imp 32469 89
imp 702 32470
imp 32471 89
imp 32463 32472
imp 32473 89
= 743 934
imp 32474 32475
imp 32462 32476
all 32477
all 32478
spec 1839 127 4453
spec 32479 17 32480
spec 32451 1 32481
spec 32424 5 32482
mp 732 32483 4453
mp 2004 32484 4453
subst 32390 127 32385 32399 32485
+ 6870 5
= 1 32389
= 32389 42
refl 1791
law 32490
subst 32489 70 6870 20540 32491
subst 32488 1791 32487 32492 32491
+ 5 6870
spec 17840 6870 17841
= 1756 25
refl 31828
law 32497
subst 32496 70 6870 20540 32498
subst 32388 32494 32487 32495 32499
subst 32388 32487 1791 32493 32500
subst 32388 1791 32385 32486 32501
mp 32386 32387 32502
intro 32503
mp 1845 32384 32504
intro 32505
mp 32383 4453 32506
intro 32507
gen 32508
mp 32375 32376 32509
intro 32510
dne 32511
intro 32512
gen 32513
gen 32514
gen 32515
mp 1852 32373 32516
intro 32517
imp 2690 697
= 25715 255
imp 32520 89
imp 678 32521
imp 32522 89
imp 32523 89
all 32524
imp 32525 89
imp 2696 32526
imp 32527 89
imp 32519 32528
imp 32529 89
imp 32422 712
imp 32530 32531
imp 2696 32532
imp 32448 683
imp 32436 32534
imp 1950 32535
all 32536
imp 32475 89
imp 742 32538
imp 32539 89
imp 32474 32540
imp 32462 32541
imp 702 32542
all 32543
all 32544
spec 1833 127 4453
spec 32545 17 32546
spec 32537 5 32547
spec 32533 1 32548
mp 702 32549 23763
mp 719 32550 4453
mp 1784 32551 4453
mp 744 4453 4453
intro 32553
intro 32554
mp 746 32552 32555
intro 32556
dne 32557
mp 744 4453 32558
intro 32559
= 3022 1
spec 3 1 4453
= 3022 13
= 707 6870
subst 32564 17 0 4453 22984
subst 25784 1927 0 11038 32565
refl 743
law 32567
subst 32563 69 0 32566 32568
subst 32561 2 1 32562 32569
subst 32561 1 127 31456 32570
mp 744 4453 32571
intro 32572
mp 2750 32560 32573
intro 32574
dne 32575
intro 32576
intro 32577
gen 32578
gen 32579
gen 32580
gen 32581
mp 1840 32518 32582
intro 32583
mp 716 4453 4453
intro 32585
intro 32586
mp 718 4453 32587
intro 32588
dne 32589
mp 702 32590 4453
= 3022 142
imp 32592 89
imp 2567 32593
imp 32594 89
+ 2121 1
= 32596 934
imp 32597 89
imp 18266 32598
imp 32599 89
imp 2691 89
imp 13328 32601
+ 669 5
= 32603 255
imp 32604 89
imp 1954 32605
imp 32606 89
+ 2121 17
= 32608 934
imp 32609 89
imp 31489 32610
imp 32611 89
imp 31272 31311
imp 32612 32613
= 254 405
imp 32615 89
all 32616
imp 32617 89
+ 6791 127
= 32619 405
imp 32620 89
imp 32618 32621
imp 32622 89
= 255 5
imp 32624 32135
imp 32625 89
imp 31291 32626
imp 32623 32627
all 32628
+ 3905 17
= 32630 412
imp 32631 89
imp 15165 32632
imp 32633 89
= 934 5
imp 32635 686
imp 32636 89
imp 31308 32637
imp 32634 32638
all 32639
all 32640
spec 31330 127 31346
spec 32641 5 32642
spec 32629 1 32643
spec 32614 17 32644
mp 32607 32645 4453
mp 31251 32646 4453
mp 2691 4453 4453
intro 32648
intro 32649
mp 32602 32647 32650
intro 32651
dne 32652
subst 32600 5 17 32653 4453
intro 32654
mp 31251 32655 31362
mp 674 4453 32656
intro 32657
gen 32658
mp 31244 4453 32659
intro 32660
dne 32661
intro 32662
mp 31245 32663 31376
intro 32664
mp 2567 32665 31384
intro 32666
mp 2696 31396 4453
mp 31248 32667 32668
intro 32669
mp 709 4453 4453
intro 32671
intro 32672
mp 711 4453 32673
intro 32674
dne 32675
mp 709 32670 32676
intro 32677
mp 706 4453 4453
intro 32679
intro 32680
mp 711 4453 32681
intro 32682
dne 32683
mp 706 32678 32684
intro 32685
mp 712 32686 4453
mp 32595 4453 32687
intro 32688
gen 32689
mp 714 32591 32690
intro 32691
dne 32692
intro 32693
intro 32694
intro 32695
gen 32696
gen 32697
gen 32698
gen 32699
mp 1834 32584 32700
intro 32701
spec 229 1 4453
spec 228 51 32703
spec 1808 51 20310
mp 1820 4453 4453
intro 32706
intro 32707
mp 1822 4453 32708
intro 32709
dne 32710
spec 1280 51 4453
mp 758 32711 32712
mp 762 4453 4453
intro 32714
intro 32715
mp 1818 32713 32716
intro 32717
dne 32718
mp 762 32705 32719
mp 25286 32704 32720
mp 206 4453 25655
intro 32722
mp 13264 25635 32723
mp 562 32721 32724
intro 32725
intro 32726
gen 32727
gen 32728
mp 1827 32702 32729
intro 32730
+ 13002 1
= 32732 13930
imp 32733 89
all 32734
imp 32735 89
= 19211 18
imp 32737 89
all 32738
imp 32739 89
imp 32740 17980
all 32741
spec 181 5 4453
spec 32742 1 32743
spec 179 51 32744
= 184 13930
imp 32746 89
all 32747
imp 32748 89
= 32732 183
imp 32750 89
all 32751
imp 32752 89
+ 13007 1
= 32754 276
imp 32755 89
all 32756
imp 32757 89
= 32754 5
imp 32759 89
all 32760
imp 32761 89
imp 15169 32762
imp 32758 32763
+ 18679 1
= 32765 17
imp 32766 89
all 32767
imp 32768 89
= 32765 5
imp 32770 89
all 32771
imp 32772 89
imp 123 32773
imp 32769 32774
all 32775
spec 140 13930 4453
spec 32776 6 32777
spec 32764 13928 32778
= 13930 6
imp 21021 32762
spec 125 13930 4453
spec 32781 6 32782
refl 6
law 32784
subst 22623 6 5012 21034 32785
subst 21021 5012 6 32786 21019
mp 32780 32783 32787
mp 32753 32779 32788
= 7 13930
imp 32790 89
all 32791
imp 32792 89
spec 25585 13928 25586
mp 188 32794 4453
= 208 13928
spec 26278 13928 26279
subst 13961 13928 558 13934 13977
subst 13960 558 13928 32798 13979
mp 32796 32797 32799
mp 32793 32795 32800
mp 32749 32789 32801
mp 32736 32745 32802
intro 32803
gen 32804
gen 32805
mp 1810 32731 32806
intro 32807
= 743 142
imp 32809 89
imp 742 32810
imp 32811 89
imp 32812 89
all 32813
imp 32814 89
imp 32815 89
all 32816
imp 32817 89
imp 562 32818
spec 1301 5 4453
spec 32819 1 32820
mp 562 32821 32724
imp 1784 89
all 32823
imp 32824 89
imp 32422 89
all 32826
imp 32827 89
spec 32826 1 4453
imp 712 32422
imp 683 32448
all 32831
imp 32540 32474
all 32833
all 32834
spec 1788 127 4453
spec 32835 17 32836
spec 32832 5 32837
spec 32830 1 32838
mp 747 32839 4453
mp 1784 32829 32840
intro 32841
mp 32828 4453 32842
intro 32843
gen 32844
mp 1295 4453 32845
intro 32846
dne 32847
mp 32825 4453 32848
intro 32849
gen 32850
mp 1298 32822 32851
intro 32852
dne 32853
mp 1805 4453 32854
intro 32855
= 5 5
imp 206 32857
+ 59 17
= 32859 17
imp 32860 89
all 32861
imp 32862 89
imp 32863 89
imp 201 32864
imp 32865 89
imp 562 32866
imp 32867 89
imp 32858 32868
imp 32869 89
spec 1803 5 4453
intro 4869
mp 32858 4453 32872
spec 25645 1 25646
mp 562 32874 4453
mp 13263 32875 32142
intro 32876
dne 32877
intro 32878
mp 32867 32873 32879
intro 32880
mp 32870 32871 32881
intro 32882
mp 1805 4453 32883
intro 32884
mp 207 32856 32885
intro 32886
dne 32887
gen 32888
gen 32889
mp 1807 32808 32890
intro 32891
imp 201 562
imp 22616 32893
spec 11245 208 11246
spec 32894 17 32895
spec 30868 1 30869
mp 112 32897 20094
mp 1280 32896 32898
mp 746 4453 23767
intro 32900
dne 32901
mp 742 32899 32902
mp 702 25647 32903
mp 13257 32904 13275
intro 32905
dne 32906
intro 32907
mp 1772 4453 32908
mp 742 4453 32902
spec 1775 5 4453
mp 746 4453 32555
intro 32912
dne 32913
mp 744 32911 32914
intro 32915
mp 1777 32910 32916
intro 32917
intro 32918
mp 1781 32909 32919
intro 32920
intro 32921
gen 32922
gen 32923
gen 32924
gen 32925
mp 1789 32892 32926
intro 32927
= 1696 3491
imp 32929 89
all 32930
imp 32931 89
imp 32932 89
all 32933
imp 32934 89
+ 17 10916
= 32936 1757
imp 32937 89
all 32938
imp 32939 89
spec 32933 0 4453
= 31827 24068
spec 32938 1 4453
= 32936 1
= 163 1
+ 0 163
= 1 32946
= 32946 1
+ 0 6870
spec 3 6870 4453
= 32946 2
refl 24068
law 32952
subst 32951 70 6870 20540 32953
subst 32948 32949 6870 32950 32954
subst 32947 24068 6870 32955 32953
subst 32945 6870 24068 32956 20540
subst 23082 70 5 4453 23084
subst 685 70 24068 32957 32958
= 32936 25
refl 31827
law 32961
subst 32960 10930 0 10947 32962
subst 32944 13965 5 21024 32963
subst 32944 5 24068 32959 32964
mp 32942 32943 32965
intro 32966
mp 32940 32941 32967
intro 32968
mp 32935 4453 32969
intro 32970
gen 32971
mp 572 4453 32972
intro 32973
dne 32974
intro 32975
gen 32976
gen 32977
mp 1770 32928 32978
intro 32979
+ 127 161
= 636 32981
imp 32982 89
all 32983
imp 32984 89
= 636 161
imp 32986 89
all 32987
imp 32988 89
= 1250 16821
imp 32990 89
all 32991
imp 32992 89
imp 32993 1611
imp 23274 32994
= 1399 18
imp 32996 89
all 32997
imp 32998 89
= 1399 17
imp 33000 89
all 33001
imp 33002 89
imp 32999 33003
imp 32102 33004
all 33005
spec 1754 127 4453
spec 33006 17 33007
spec 32995 163 33008
= 163 163
spec 32987 5 4453
refl 163
law 33012
mp 33010 33011 33013
intro 33014
mp 32989 33009 33015
= 498 1756
spec 32983 1 4453
= 634 1
= 1 32981
refl 1756
law 33021
subst 33020 1756 1757 4453 33022
+ 0 634
= 1 33024
= 33024 1
+ 0 3368
spec 3 3368 4453
= 33024 2
refl 1757
law 33030
subst 33029 498 3368 6953 33031
subst 33026 33027 3368 33028 33032
subst 33025 1757 3368 33033 33031
subst 33019 3368 1757 33034 6953
subst 33019 1757 1756 33023 33035
mp 33017 33018 33036
intro 33037
mp 32985 33016 33038
mp 2660 4453 33039
intro 33040
gen 33041
mp 1760 4453 33042
intro 33043
dne 33044
mp 1245 4453 33045
intro 33046
gen 33047
mp 1763 4453 33048
intro 33049
dne 33050
intro 33051
gen 33052
gen 33053
mp 1767 32980 33054
intro 33055
= 498 18473
imp 33057 89
all 33058
imp 33059 89
= 636 18
imp 33061 89
all 33062
imp 33063 89
imp 33064 11131
imp 11138 33065
= 1250 18
imp 33067 89
all 33068
imp 33069 89
imp 33070 23274
imp 11147 33071
all 33072
spec 1749 17 4453
spec 33073 1 33074
spec 33066 5 33075
mp 1745 33076 4453
subst 11131 8 13 18716 4453
mp 33060 33077 33078
intro 33079
intro 33080
gen 33081
gen 33082
gen 33083
mp 1755 33056 33084
intro 33085
= 636 1874
imp 33087 89
all 33088
+ 29115 1
= 33090 142
imp 33091 89
all 33092
imp 33093 89
spec 102 142 4453
subst 32102 0 17 13275 33095
intro 33096
= 128 0
imp 33098 89
all 33099
imp 33100 89
spec 1736 17 4453
+ 0 142
= 29370 33103
imp 33104 89
all 33105
imp 33106 89
+ 0 5
= 19211 33108
imp 33109 89
all 33110
imp 33111 89
= 143 0
imp 33113 89
all 33114
imp 33115 89
imp 33112 33116
+ 3039 1
= 33118 18
imp 33119 89
all 33120
imp 33121 89
imp 33122 17009
all 33123
spec 181 17 4453
spec 33124 0 33125
spec 33117 127 33126
= 33090 33103
imp 33128 89
all 33129
imp 33130 89
= 29370 29115
imp 33132 89
all 33133
imp 33134 89
= 32004 29140
imp 33136 89
all 33137
imp 33138 89
+ 29140 1
= 33140 5
imp 33141 89
all 33142
imp 33143 89
imp 33144 32016
imp 33139 33145
+ 0 127
spec 32031 1874 32032
spec 33146 33147 33148
= 1855 1874
= 29361 1
imp 33151 32016
spec 125 1855 4453
spec 33152 1874 33153
= 1 29115
refl 1874
law 33156
subst 33155 1874 1855 29383 33157
mp 33150 33154 33158
mp 33135 33149 33159
= 143 33103
imp 33161 89
all 33162
imp 33163 89
= 33140 255
imp 33165 89
all 33166
imp 33167 89
imp 16741 33144
imp 33168 33169
+ 934 255
+ 33171 1
= 33172 17
imp 33173 89
all 33174
imp 33175 89
= 33172 5
imp 33177 89
all 33178
imp 33179 89
imp 123 33180
imp 33176 33181
all 33182
spec 140 1874 4453
spec 33183 127 33184
spec 33170 33147 33185
mp 33094 33186 4453
= 127 33147
spec 18019 33147 18020
= 1 33103
spec 3 127 4453
refl 33147
law 33192
subst 33190 33147 127 33191 33193
mp 33188 33189 33194
mp 33164 33187 33195
mp 33131 33160 33196
mp 33107 33127 33197
mp 33101 33102 33198
mp 697 33097 33199
intro 33200
= 31268 142
imp 33202 89
all 33203
imp 33204 89
= 33090 1248
imp 33206 89
all 33207
imp 33208 89
= 33140 12608
imp 33210 89
all 33211
imp 33212 89
= 25859 5
imp 33214 89
all 33215
imp 33216 89
imp 33217 33144
imp 33213 33218
spec 33183 636 33184
spec 33219 127 33220
= 1874 636
= 29115 1
imp 33223 33144
spec 125 1874 4453
spec 33224 636 33225
= 1 1248
refl 636
law 33228
subst 33227 636 1874 4453 33229
mp 33222 33226 33230
mp 33209 33221 33231
= 25762 142
imp 33233 89
all 33234
imp 33235 89
= 31268 10898
imp 33237 89
all 33238
imp 33239 89
= 25859 12629
imp 33241 89
all 33242
imp 33243 89
+ 12629 1
= 33245 5
imp 33246 89
all 33247
imp 33248 89
imp 33249 33217
imp 33244 33250
+ 9689 1
= 33252 17
imp 33253 89
all 33254
imp 33255 89
= 33252 5
imp 33257 89
all 33258
imp 33259 89
imp 123 33260
imp 33256 33261
all 33262
spec 140 636 4453
spec 33263 634 33264
spec 33251 127 33265
= 16749 934
imp 33267 89
all 33268
imp 33269 89
= 25859 1397
imp 33271 89
all 33272
imp 33273 89
imp 123 33274
imp 33270 33275
= 12832 405
imp 33277 89
all 33278
imp 33279 89
+ 24564 1
= 33281 1614
imp 33282 89
all 33283
imp 33284 89
imp 123 33285
imp 33280 33286
all 33287
= 12848 127
imp 33289 89
all 33290
imp 33291 89
* 412 17
+ 33293 1
= 33294 163
imp 33295 89
all 33296
imp 33297 89
imp 123 33298
imp 33292 33299
all 33300
all 33301
spec 172 142 4453
spec 33302 142 33303
spec 33288 1 33304
spec 33276 5 33305
spec 107 142 4453
mp 25847 33306 33307
imp 2926 2922
spec 221 5 4453
spec 33309 1 33310
mp 215 33311 4453
mp 219 33308 33312
mp 33240 33266 33313
= 634 127
= 10898 1
imp 33316 33249
spec 125 634 4453
spec 33317 127 33318
mp 33315 33319 4453
mp 33236 33314 33320
mp 33205 33232 33321
mp 33094 33201 33322
mp 23611 4453 33323
intro 33324
spec 3873 1 4453
= 1251 29115
= 18995 18467
= 1397 142
imp 33328 33329
+ 1 24564
= 33331 13
= 24564 5
imp 33332 33333
all 33334
spec 46 1250 4453
spec 33335 127 33336
spec 33330 142 33337
= 1398 1
+ 12629 1397
= 33340 1
* 934 150
= 33342 1
= 33342 1399
refl 30039
law 33345
subst 33344 25 5 4453 33346
subst 33343 1248 29115 4453 33347
= 1 33342
* 934 128
+ 12629 1399
= 33350 33351
* 405 8
+ 1614 1616
= 33353 33354
all 33355
spec 74 255 4453
spec 33356 17 33357
spec 33352 1 33358
subst 33349 30039 30040 33359 33346
subst 33341 30039 29115 33348 33360
= 1398 18995
= 1 12629
refl 10898
law 33364
subst 33363 10898 142 4453 33365
refl 1251
law 33367
subst 33362 142 10898 33366 33368
subst 33339 30040 29115 33361 33369
mp 33327 33338 33370
mp 23608 33326 33371
intro 33372
mp 3875 4453 33373
intro 33374
gen 33375
mp 122 4453 33376
intro 33377
dne 33378
mp 23611 4453 33379
intro 33380
mp 215 33325 33381
intro 33382
dne 33383
mp 23611 4453 33384
intro 33385
gen 33386
mp 33089 4453 33387
intro 33388
dne 33389
mp 11138 4453 33390
intro 33391
gen 33392
mp 1244 4453 33393
intro 33394
dne 33395
intro 33396
intro 33397
gen 33398
gen 33399
gen 33400
mp 1750 33086 33401
intro 33402
spec 228 0 32703
mp 1735 33404 4453
mp 112 33405 20094
intro 33406
gen 33407
mp 1737 33403 33408
intro 33409
spec 30522 1 4453
subst 621 5 790 4453 4869
subst 27431 790 5 33412 30330
mp 1723 33411 33413
intro 33414
mp 30524 4453 33415
intro 33416
gen 33417
mp 1720 4453 33418
intro 33419
dne 33420
intro 33421
mp 1727 4453 33422
spec 1318 1 4453
subst 27509 1722 5 4453 27511
subst 685 1722 790 30330 33425
mp 1718 33424 33426
intro 33427
mp 1320 4453 33428
intro 33429
gen 33430
mp 1725 4453 33431
intro 33432
dne 33433
intro 33434
mp 1728 33423 33435
intro 33436
gen 33437
mp 1732 33410 33438
intro 33439
spec 23960 1 4453
= 1697 1696
spec 23949 5 4453
+ 142 10898
= 1 33444
refl 1696
law 33446
subst 33445 1696 1697 4453 33447
mp 33442 33443 33448
intro 33449
mp 23951 33441 33450
intro 33451
mp 23962 4453 33452
intro 33453
gen 33454
mp 1700 4453 33455
intro 33456
dne 33457
mp 23954 4453 33458
intro 33459
gen 33460
mp 1703 4453 33461
intro 33462
dne 33463
intro 33464
gen 33465
gen 33466
gen 33467
mp 1717 33440 33468
intro 33469
= 142 127
imp 33471 89
+ 961 4100
= 4099 33473
imp 33474 89
all 33475
imp 33476 89
imp 33477 89
all 33478
imp 33479 89
imp 33480 89
all 33481
imp 33482 89
imp 11592 33483
imp 33483 11592
imp 33485 89
imp 33484 33486
imp 33487 89
imp 794 33488
imp 33488 794
imp 33490 89
imp 33489 33491
imp 33492 89
imp 33493 89
imp 27847 33494
imp 33495 89
imp 33496 89
imp 4639 33497
imp 33498 89
imp 33499 89
all 33500
imp 33501 89
imp 33502 89
all 33503
= 934 255
imp 33505 89
imp 13273 89
+ 255 4397
= 4396 33508
imp 33509 89
all 33510
imp 33511 89
imp 33512 89
all 33513
imp 33514 89
imp 33515 89
all 33516
imp 33517 89
+ 497 1250
= 1249 33519
imp 33520 89
all 33521
imp 33522 89
imp 33523 89
all 33524
imp 33525 89
imp 33526 89
all 33527
imp 33528 89
imp 33518 33529
imp 33529 33518
imp 33531 89
imp 33530 33532
imp 33533 89
imp 794 33534
imp 33534 794
imp 33536 89
imp 33535 33537
imp 33538 89
imp 33539 89
imp 1494 33540
imp 33541 89
imp 33542 89
imp 4132 33543
imp 33544 89
imp 33545 89
all 33546
imp 33547 89
imp 33548 89
all 33549
imp 33550 89
imp 33507 33551
imp 1449 33552
imp 8373 33553
imp 609 33554
imp 4834 33555
spec 1545 934 4453
spec 33556 255 33557
mp 3624 33558 4453
mp 3839 33559 4453
mp 3626 33560 4453
mp 3841 33561 4453
mp 33506 33562 4453
= 669 790
imp 33564 89
all 33565
imp 33566 89
imp 33567 33488
imp 33488 33567
imp 33569 89
imp 33568 33570
imp 33571 89
imp 11592 89
imp 33483 89
= 2287 6413
imp 33575 89
all 33576
imp 33577 89
imp 33578 89
all 33579
imp 33580 89
imp 33483 6470
imp 33574 3625
imp 33583 89
imp 33582 33584
= 3850 477
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
imp 33589 6453
imp 33585 89
imp 33590 33592
imp 33593 89
imp 33591 33594
mp 33593 4453 4453
intro 33596
intro 33597
mp 33595 4453 33598
intro 33599
dne 33600
mp 33590 33601 4453
mp 33583 4453 4453
intro 33603
intro 33604
mp 33585 33602 33605
intro 33606
dne 33607
mp 33574 33608 4453
subst 3618 934 371 33609 12998
* 17 412
+ 33611 1674
= 10664 33612
imp 33613 89
all 33614
imp 33615 89
imp 33616 89
all 33617
imp 33618 89
imp 33567 2231
imp 33567 89
imp 33621 1577
imp 33622 89
imp 33620 33623
mp 33620 4453 4453
intro 33625
intro 33626
mp 33624 4453 33627
intro 33628
dne 33629
mp 33567 33630 4453
subst 1555 142 51 33631 17838
imp 11592 8362
imp 33573 3840
imp 33634 89
imp 33633 33635
imp 11472 8348
imp 33636 89
imp 11473 33638
imp 33639 89
imp 33637 33640
mp 33639 4453 4453
intro 33642
intro 33643
mp 33641 4453 33644
intro 33645
dne 33646
mp 11473 33647 4453
mp 33634 4453 4453
intro 33649
intro 33650
mp 33636 33648 33651
intro 33652
dne 33653
mp 33573 33654 4453
subst 2191 255 371 33655 17746
subst 10781 371 255 33656 10816
subst 33619 51 142 33632 33657
subst 33581 371 934 33610 33658
intro 33659
mp 33569 4453 4453
intro 33661
intro 33662
mp 33571 4453 33663
intro 33664
dne 33665
mp 11592 4453 4453
intro 33667
dne 33668
intro 33669
mp 33484 4453 33670
mp 33483 4453 4453
intro 33672
dne 33673
intro 33674
mp 33485 33671 33675
intro 33676
mp 33488 33666 33677
mp 33567 33660 33678
mp 6410 4453 33679
intro 33680
mp 33582 4453 4453
intro 33682
intro 33683
mp 33585 33602 33684
intro 33685
dne 33686
mp 33483 33687 4453
subst 3618 934 51 33688 12998
= 4811 33612
imp 33690 89
all 33691
imp 33692 89
imp 33693 89
all 33694
imp 33695 89
mp 33622 4453 4453
intro 33697
intro 33698
mp 33624 4453 33699
intro 33700
dne 33701
mp 33621 33702 4453
subst 1555 142 371 33703 17838
subst 10367 371 255 33656 10527
subst 33696 371 142 33704 33705
subst 33581 51 934 33689 33706
intro 33707
mp 33485 4453 4453
intro 33709
intro 33710
mp 33487 4453 33711
intro 33712
dne 33713
mp 33483 33714 4453
mp 11592 4453 33715
intro 33716
mp 33568 4453 4453
intro 33718
intro 33719
mp 33571 4453 33720
intro 33721
dne 33722
mp 33567 33723 4453
mp 33488 33717 33724
intro 33725
mp 33621 33708 33726
mp 6410 4453 33727
intro 33728
mp 33574 33681 33729
intro 33730
dne 33731
mp 6410 4453 33732
intro 33733
mp 33633 4453 4453
intro 33735
intro 33736
mp 33636 33648 33737
intro 33738
dne 33739
mp 11592 33740 4453
subst 2191 255 51 33741 17746
subst 10678 51 255 33742 10734
subst 33619 371 142 33704 33743
subst 33581 371 934 33610 33744
intro 33745
mp 33484 4453 4453
intro 33747
intro 33748
mp 33487 4453 33749
intro 33750
dne 33751
mp 11592 33752 4453
mp 33483 4453 33753
intro 33754
mp 33488 33755 33724
intro 33756
mp 33621 33746 33757
mp 6410 4453 33758
intro 33759
subst 10841 51 255 33742 5077
subst 33696 51 142 33632 33761
subst 33581 51 934 33689 33762
intro 33763
mp 33484 4453 10846
mp 33485 33765 10846
intro 33766
mp 33488 33666 33767
mp 33567 33764 33768
mp 6410 4453 33769
intro 33770
mp 33574 33760 33771
intro 33772
dne 33773
mp 6410 4453 33774
intro 33775
mp 33573 33734 33776
intro 33777
dne 33778
intro 33779
= 6944 790
imp 33781 89
all 33782
imp 33783 89
+ 497 4275
= 4274 33785
imp 33786 89
all 33787
imp 33788 89
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
all 33793
imp 33794 89
imp 11732 33795
imp 33795 11732
imp 33797 89
imp 33796 33798
imp 33799 89
imp 33784 33800
imp 33800 33784
imp 33802 89
imp 33801 33803
imp 33804 89
= 3639 477
imp 33806 89
imp 762 33807
imp 33808 89
imp 33809 89
all 33810
imp 33811 89
imp 758 33812
imp 33813 89
imp 3637 33814
imp 33815 89
imp 4912 685
imp 28872 33817
all 28813
= 708 497
imp 33820 89
imp 706 33821
imp 33822 89
imp 33823 89
all 33824
imp 33825 89
imp 702 33826
imp 33827 89
imp 698 33828
imp 33829 89
= 721 497
imp 33831 89
imp 706 33832
imp 33833 89
imp 33834 89
all 33835
imp 33836 89
imp 702 33837
imp 33838 89
imp 720 33839
imp 33840 89
imp 33841 119
imp 33830 33842
all 33843
all 33844
spec 737 412 4453
spec 33845 371 33846
spec 33819 5 33847
spec 33818 127 33848
mp 4639 33849 4453
mp 33816 33850 4453
imp 28794 33800
imp 33800 28794
imp 33853 89
imp 33852 33854
imp 33855 89
= 2120 412
imp 33857 89
imp 762 33858
imp 33859 89
imp 33860 89
all 33861
imp 33862 89
imp 758 33863
imp 33864 89
imp 2118 33865
imp 33866 89
imp 4890 119
imp 4639 33868
imp 4912 119
imp 4132 33870
all 33871
= 708 961
imp 33873 89
imp 706 33874
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 702 33879
imp 33880 89
imp 698 33881
imp 33882 89
= 721 961
imp 33884 89
imp 706 33885
imp 33886 89
imp 33887 89
all 33888
imp 33889 89
imp 702 33890
imp 33891 89
imp 720 33892
imp 33893 89
imp 33894 119
imp 33883 33895
all 33896
all 33897
spec 737 405 4453
spec 33898 371 33899
spec 33872 1 33900
spec 33869 17 33901
mp 27847 33902 4453
mp 33867 33903 4453
subst 33856 1 17 33904 4453
subst 33805 5 127 33851 33905
mp 33572 33780 33906
intro 33907
mp 33493 4453 4453
intro 33909
intro 33910
mp 33495 4453 33911
intro 33912
dne 33913
mp 33493 33908 33914
intro 33915
mp 33495 4453 28938
intro 33917
dne 33918
mp 27847 33916 33919
intro 33920
mp 33496 4453 4453
intro 33922
intro 33923
mp 33498 4453 33924
intro 33925
dne 33926
mp 33496 33921 33927
intro 33928
mp 33498 4453 28954
intro 33930
dne 33931
mp 4639 33929 33932
intro 33933
mp 33499 33934 4453
mp 6410 4453 33935
intro 33936
gen 33937
mp 33501 4453 33938
intro 33939
dne 33940
mp 6400 4453 33941
intro 33942
gen 33943
mp 33504 33563 33944
intro 33945
dne 33946
intro 33947
mp 802 4453 4453
intro 33949
intro 33950
mp 1660 4453 33951
intro 33952
dne 33953
mp 802 33948 33954
intro 33955
mp 1660 4453 28984
intro 33957
dne 33958
mp 1659 33956 33959
intro 33960
mp 1661 4453 4453
intro 33962
intro 33963
mp 1663 4453 33964
intro 33965
dne 33966
mp 1661 33961 33967
intro 33968
mp 1648 4453 4453
intro 33970
intro 33971
mp 1663 4453 33972
intro 33973
dne 33974
mp 1648 33969 33975
intro 33976
mp 1664 33977 4453
mp 5613 4453 33978
intro 33979
gen 33980
mp 1666 4453 33981
intro 33982
dne 33983
mp 5603 4453 33984
intro 33985
gen 33986
mp 1669 4453 33987
intro 33988
dne 33989
intro 33990
= 127 142
imp 33992 89
imp 23274 89
imp 31273 33994
imp 609 33995
imp 1561 33996
spec 1481 127 4453
spec 33997 142 33998
mp 1576 33999 4453
mp 1561 34000 4453
subst 1570 127 142 4453 14597
mp 33471 4453 34002
intro 34003
mp 33993 34001 34004
mp 1586 33991 34005
intro 34006
imp 32102 89
imp 31292 34008
imp 609 34009
imp 3839 34010
spec 1481 142 4453
spec 34011 127 34012
mp 1561 34013 4453
mp 1576 34014 4453
mp 33472 34015 4453
mp 1613 34007 34016
mp 1682 4453 34017
intro 34018
mp 1585 4453 4453
intro 34020
intro 34021
mp 1606 4453 34022
intro 34023
dne 34024
mp 1584 34025 4453
subst 1771 17 0 34026 4809
= 10897 4812
imp 34028 89
all 34029
imp 34030 89
imp 34031 89
all 34032
imp 34033 89
mp 1612 4453 4453
intro 34035
intro 34036
mp 1636 4453 34037
intro 34038
dne 34039
mp 1611 34040 4453
subst 621 5 0 34041 4869
+ 31214 1674
= 10915 34043
imp 34044 89
all 34045
imp 34046 89
+ 10930 1674
= 10897 34048
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
spec 34053 0 4453
+ 5005 4976
= 10915 34055
spec 34045 0 4453
+ 31214 4976
= 1 34058
= 34058 1
= 34058 5063
mul0 1
law 34062
refl 34055
law 34064
subst 34061 5005 0 34063 34065
subst 34060 10915 10938 10944 34066
subst 34060 10938 0 10940 34067
subst 34059 34055 0 34068 34065
subst 10934 0 34055 34069 10954
mp 34056 34057 34070
intro 34071
mp 34047 34054 34072
intro 34073
subst 34034 0 5 34042 34074
subst 4715 0 17 34027 34075
intro 34076
subst 1555 142 127 4453 17838
= 19330 127
= 636 142
imp 34080 89
spec 34081 51 4453
spec 53 127 4453
mp 34079 34082 34083
intro 34084
subst 23274 127 142 34078 34085
mp 1584 34077 34086
intro 34087
= 23028 142
= 1250 255
imp 34090 89
spec 34091 51 4453
mp 34089 34092 30055
intro 34093
subst 32102 142 127 4453 34094
mp 1611 34088 34095
mp 1682 4453 34096
intro 34097
mp 33472 34019 34098
intro 34099
dne 34100
intro 34101
intro 34102
intro 34103
intro 34104
intro 34105
intro 34106
intro 34107
intro 34108
gen 34109
gen 34110
gen 34111
gen 34112
gen 34113
mp 1695 33470 34114
intro 34115
imp 1745 685
imp 685 1745
imp 34118 89
imp 34117 34119
imp 34120 89
imp 609 34121
imp 2860 34122
spec 1475 5 4453
spec 34123 1 34124
mp 627 34125 4453
mp 609 34126 4453
mp 1468 4453 4453
intro 34128
intro 34129
mp 1471 34127 34130
intro 34131
dne 34132
mp 573 34133 4453
mp 119 4453 34134
intro 34135
intro 34136
intro 34137
intro 34138
gen 34139
gen 34140
mp 1482 34116 34141
intro 34142
intro 25379
intro 34144
mp 626 4453 34145
intro 34146
dne 34147
mp 616 26628 34148
mp 26627 34149 26630
intro 34150
mp 2427 26645 34151
intro 34152
mp 1468 4453 34153
mp 1469 34154 23171
intro 34155
intro 34156
intro 34157
gen 34158
gen 34159
mp 1476 34143 34160
intro 34161
= 388 253
imp 34163 89
all 34164
imp 34165 89
imp 15120 1452
imp 34166 34167
imp 3078 1452
imp 17272 34169
all 34170
spec 34171 5 4453
spec 34168 1 34172
spec 31875 183 31876
mp 1460 34174 4453
spec 117 17 4453
mp 31984 34175 34176
mp 280 34173 34177
mp 1448 34178 4453
intro 34179
intro 34180
gen 34181
gen 34182
intro 34183
gen 34184
gen 34185
gen 34186
mp 1467 34162 34187
intro 34188
+ 669 1397
= 34190 1419
imp 34191 89
all 34192
imp 34193 89
imp 34194 89
all 34195
imp 34196 89
+ 669 1399
= 1418 34198
imp 34199 89
all 34200
imp 34201 89
imp 34202 89
all 34203
imp 34204 89
+ 26374 1614
+ 2121 1616
= 34206 34207
imp 34208 89
all 34209
imp 34210 89
imp 34211 89
all 34212
imp 34213 89
+ 2121 1614
= 34215 24169
imp 34216 89
all 34217
imp 34218 89
imp 34219 89
all 34220
imp 34221 89
= 34206 24169
imp 34223 89
all 34224
imp 34225 89
imp 34226 89
all 34227
imp 34228 89
imp 34222 34229
imp 34214 34230
+ 26526 3848
= 34232 23985
imp 34233 89
all 34234
imp 34235 89
imp 34236 89
all 34237
imp 34238 89
= 34232 24314
imp 34240 89
all 34241
imp 34242 89
imp 34243 89
all 34244
imp 34245 89
imp 24321 34246
imp 34239 34247
all 34248
spec 29548 163 29549
spec 34249 69 34250
spec 34231 70 34251
+ 12608 1614
+ 10898 1616
= 34253 34254
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
all 34259
imp 34260 89
imp 29311 34261
+ 24564 3848
= 34263 13357
imp 34264 89
all 34265
imp 34266 89
imp 34267 89
all 34268
imp 34269 89
imp 29569 34270
all 34271
+ 161 3714
+ 707 3716
= 34273 34274
imp 34275 89
all 34276
imp 34277 89
imp 34278 89
all 34279
imp 34280 89
imp 29537 34281
all 34282
all 34283
spec 1379 142 4453
spec 34284 127 34285
spec 34272 17 34286
spec 34262 5 34287
mp 1407 34288 4453
mp 34205 34252 34289
+ 1381 1614
+ 1383 1616
= 34291 34292
imp 34293 89
all 34294
imp 34295 89
imp 34296 89
all 34297
imp 34298 89
imp 29606 34299
+ 2773 3848
+ 1383 3850
= 34301 34302
imp 34303 89
all 34304
imp 34305 89
imp 34306 89
all 34307
imp 34308 89
imp 29624 34309
all 34310
+ 1381 3714
+ 1383 3716
= 34312 34313
imp 34314 89
all 34315
imp 34316 89
imp 34317 89
all 34318
imp 34319 89
imp 29537 34320
all 34321
all 34322
spec 1395 142 4453
spec 34323 5 34324
spec 34311 1 34325
spec 34300 17 34326
mp 1416 34327 4453
mp 34197 34290 34328
intro 34329
intro 34330
gen 34331
gen 34332
gen 34333
gen 34334
gen 34335
mp 1433 34189 34336
intro 34337
+ 3236 1397
+ 4707 1399
= 34339 34340
imp 34341 89
all 34342
imp 34343 89
imp 34344 89
all 34345
imp 34346 89
+ 6983 1614
+ 5605 1616
= 34348 34349
imp 34350 89
all 34351
imp 34352 89
imp 34353 89
all 34354
imp 34355 89
* 934 707
+ 3236 34357
= 34358 34340
imp 34359 89
all 34360
imp 34361 89
spec 34354 69 4453
+ 1381 23614
+ 1383 23624
= 34364 34365
spec 34360 70 4453
= 34358 1
* 17 1336
* 127 24425
= 34370 1
* 17 1337
* 127 23955
= 34373 1
* 1 2773
+ 34375 1383
* 934 163
+ 4707 34377
= 1 34378
= 34378 1
+ 1383 34375
spec 19202 34375 19203
= 34378 19200
= 34377 1
* 255 6870
* 934 6869
= 34386 1
* 1 10898
* 5 12629
= 34389 59
spec 18989 17 18990
refl 34388
law 34392
subst 34390 10898 2773 34391 34393
* 14369 17
* 3272 1
* 5 1399
= 34396 34397
spec 85 255 6884
spec 34398 17 34399
* 1250 17
* 1397 127
= 34402 3368
refl 34401
law 34404
subst 34403 1250 14369 18991 34405
= 1 34402
all 14673
spec 86 255 4453
spec 34408 1 34409
spec 19019 17 34410
subst 34407 34401 34385 34411 34405
subst 34387 34401 34395 34406 34412
subst 34387 34395 34388 34400 34413
subst 34387 34388 34375 34394 34414
= 34377 1399
refl 23624
law 34417
subst 34416 70 6870 20540 34418
subst 34384 34385 34375 34415 34419
refl 34365
law 34421
subst 34383 23624 34375 34420 34422
subst 34380 34381 34376 34382 34423
subst 34379 34365 34376 34424 34422
* 17 18838
* 127 18842
= 34427 1
* 17 14369
+ 34429 1383
* 127 3272
+ 34431 4707
= 34432 19201
= 34431 1
* 6870 255
spec 20532 255 20533
* 70 255
* 163 934
= 34438 14411
refl 34437
law 34440
subst 34439 70 6870 20540 34441
= 1 34438
spec 6923 255 20545
subst 34443 34437 34429 34444 34441
subst 34434 34437 34435 34442 34445
subst 34434 34435 34375 34436 34446
refl 34430
law 34448
subst 34433 34429 34375 34447 34449
* 127 18392
+ 34431 498
= 34451 34452
spec 19342 14369 19343
spec 34453 127 34454
subst 34428 34430 34376 34450 34455
= 34373 498
refl 34372
law 34458
subst 34457 1337 18838 29354 34459
subst 34374 34426 34376 34456 34460
subst 34374 34376 34365 34425 34461
= 34370 498
refl 34369
law 34464
subst 34463 1336 1337 4453 34465
subst 34371 34372 34365 34462 34466
* 5 2773
+ 34468 1381
= 1 34370
* 17 29396
* 127 29705
= 34472 1
* 17 2875
+ 34474 1381
* 127 7545
+ 34476 3236
+ 1 3236
= 34477 34478
= 34476 1
* 6880 255
spec 20554 255 20555
* 69 255
* 707 934
= 34484 14411
refl 34483
law 34486
subst 34485 69 6880 20683 34487
= 1 34484
spec 20823 255 20824
subst 34489 34483 34474 34490 34487
subst 34480 34483 34481 34488 34491
subst 34480 34481 34468 34482 34492
refl 34475
law 34494
subst 34479 34474 34468 34493 34495
* 127 18401
+ 34476 498
= 34497 34498
spec 19342 2875 19343
spec 34499 142 34500
subst 34473 34475 34469 34496 34501
subst 34463 1336 29396 29439 34465
subst 34371 34471 34469 34502 34503
subst 34470 34369 34469 34504 34465
+ 1381 34468
= 21444 34478
spec 15 1381 4453
spec 34507 34468 34508
= 34358 21444
= 34357 1
* 255 6880
* 934 1383
= 34513 1
* 5 10898
* 17 12629
= 34516 70
refl 34515
law 34518
subst 34517 10898 2773 34391 34519
* 2875 17
= 24478 24497
spec 6924 255 6925
spec 34522 17 34523
* 1248 17
* 12608 127
= 34526 3368
refl 34525
law 34528
subst 34527 1248 2875 29421 34529
= 1 34526
= 23335 24415
spec 34408 5 34409
spec 34532 17 34533
subst 34531 34525 34512 34534 34529
subst 34514 34525 34521 34530 34535
subst 34514 34521 34515 34524 34536
subst 34514 34515 34468 34520 34537
= 34357 1399
refl 23614
law 34540
subst 34539 69 6880 20683 34541
subst 34511 34512 34468 34538 34542
refl 34364
law 34544
subst 34510 23614 34468 34543 34545
subst 34368 34506 34469 34509 34546
subst 34368 34469 34369 34505 34547
subst 34368 34369 34365 34467 34548
mp 34366 34367 34549
intro 34550
mp 34362 34363 34551
intro 34552
mp 34356 4453 34553
intro 34554
gen 34555
mp 1340 4453 34556
intro 34557
dne 34558
mp 34347 4453 34559
intro 34560
gen 34561
mp 1343 4453 34562
intro 34563
dne 34564
intro 34565
gen 34566
gen 34567
gen 34568
gen 34569
mp 1396 34338 34570
intro 34571
+ 1417 34357
= 34573 34198
imp 34574 89
all 34575
imp 34576 89
spec 34212 69 4453
+ 161 23614
+ 707 23624
= 34579 34580
spec 34575 70 4453
= 34573 1
* 1336 17
* 24425 127
= 34585 1
* 1337 17
* 23955 127
= 34588 1
+ 669 34377
= 1 34590
= 34590 1
+ 1 34377
= 34590 34593
refl 34580
law 34595
subst 34594 707 1383 6893 34596
subst 34592 34365 34381 34423 34597
subst 34592 34381 34376 34382 34598
subst 34591 34580 34376 34599 34596
* 18838 17
* 18842 127
= 34602 1
+ 34395 707
* 3272 127
+ 34605 669
= 34606 1
+ 34375 707
* 5 15584
+ 34609 669
+ 34609 1
= 34610 34611
refl 34608
law 34613
subst 34612 707 1383 6893 34614
+ 1 669
= 34606 34616
= 34605 1
subst 34618 34388 34375 34394 34400
refl 34604
law 34620
subst 34617 34395 34375 34619 34621
subst 34607 34608 34376 34615 34622
* 18842 1
+ 34396 636
= 34624 34625
* 18432 1
+ 14600 59
= 34627 34628
all 34629
spec 80 14369 4453
spec 34630 127 34631
spec 34626 17 34632
subst 34603 34604 34376 34623 34633
= 34588 3368
refl 34587
law 34636
subst 34635 1337 18838 29354 34637
subst 34589 34601 34376 34634 34638
subst 34589 34376 34580 34600 34639
= 34585 3368
refl 34584
law 34642
subst 34641 1336 1337 4453 34643
subst 34586 34587 34580 34640 34644
= 1 34585
* 29396 17
* 29705 127
= 34648 1
+ 34521 161
* 7545 127
+ 34651 1417
= 34652 1
+ 34468 161
* 17 15584
+ 34655 1417
+ 34655 1
= 34656 34657
refl 34654
law 34659
subst 34658 161 1381 23484 34660
+ 1 1417
= 34652 34662
= 34651 1
subst 34664 34515 34468 34520 34524
refl 34650
law 34666
subst 34663 34521 34468 34665 34667
subst 34653 34654 34469 34661 34668
* 29705 1
+ 24478 1250
= 34670 34671
* 18936 1
+ 24503 59
= 34673 34674
all 34675
spec 80 2875 4453
spec 34676 142 34677
spec 34672 17 34678
subst 34649 34650 34469 34669 34679
subst 34641 1336 29396 29439 34643
subst 34586 34647 34469 34680 34681
subst 34646 34584 34469 34682 34643
+ 1 34357
= 34573 34684
refl 34579
law 34686
subst 34685 161 1381 23484 34687
subst 34583 34364 34506 34546 34688
subst 34583 34506 34469 34509 34689
subst 34583 34469 34584 34683 34690
subst 34583 34584 34580 34645 34691
mp 34581 34582 34692
intro 34693
mp 34577 34578 34694
intro 34695
mp 34214 4453 34696
intro 34697
gen 34698
mp 1340 4453 34699
intro 34700
dne 34701
mp 34205 4453 34702
intro 34703
gen 34704
mp 1343 4453 34705
intro 34706
dne 34707
intro 34708
gen 34709
gen 34710
gen 34711
gen 34712
mp 1380 34572 34713
intro 34714
= 12691 24398
imp 34716 89
all 34717
imp 34718 89
imp 34719 89
all 34720
imp 34721 89
= 12700 4608
imp 34723 89
all 34724
imp 34725 89
imp 34726 89
all 34727
imp 34728 89
* 412 148
+ 405 34730
= 34731 24398
imp 34732 89
all 34733
imp 34734 89
spec 34727 150 4453
* 405 150
+ 934 34737
* 405 25
+ 142 34739
= 34738 34740
spec 34733 25 4453
= 34731 1
+ 29326 1614
* 412 142
+ 405 34745
+ 34746 33293
= 34747 1
+ 255 24564
+ 34749 1614
+ 934 10546
+ 34751 33293
= 34752 1
+ 23965 24564
+ 934 33293
+ 34755 10546
= 34756 1
+ 24390 24564
+ 29617 10546
= 34759 1
+ 14599 142
+ 14434 34761
* 412 150
+ 255 34763
= 1 34764
= 34764 1
+ 14434 14599
+ 142 34767
* 127 412
+ 3322 34769
+ 255 34770
= 34771 1
+ 142 14599
+ 14434 34773
+ 255 34769
+ 3322 34775
+ 3322 1
= 34776 34777
spec 18681 14599 18682
refl 34774
law 34780
subst 34778 34773 34761 34779 34781
+ 255 34777
+ 3322 16737
= 34783 34784
spec 30010 14434 30011
spec 34785 14599 34786
subst 34772 34774 34762 34782 34787
= 34764 16737
= 34763 1
* 405 42
* 412 1901
= 34792 1
+ 1616 24564
+ 3848 10546
= 34795 1
+ 14434 24564
+ 3322 10546
= 34798 34777
= 3850 15956
spec 66 405 4453
spec 34800 17 34801
refl 34797
law 34803
subst 34799 24564 14599 34802 34804
+ 1 10546
= 34795 34806
spec 34800 1 34801
refl 34794
law 34809
subst 34807 1616 14434 34808 34810
subst 34796 34797 34767 34805 34811
* 412 8
+ 3848 3850
= 34813 34814
* 477 8
+ 3714 3716
= 34816 34817
all 34818
spec 74 405 4453
spec 34819 1 34820
spec 34815 17 34821
subst 34793 34794 34767 34812 34822
= 34763 3850
refl 34739
law 34825
subst 34824 25 42 31880 34826
subst 34790 34791 34767 34823 34827
refl 34740
law 34829
subst 34789 34739 34767 34828 34830
subst 34766 34768 34762 34788 34831
subst 34765 34740 34762 34832 34830
+ 14434 142
+ 34834 14599
+ 3322 255
+ 34836 34769
= 34837 1
+ 34836 1
= 34839 34784
* 17 477
+ 34841 5
+ 34842 1
+ 34841 8
= 34843 34844
all 34845
spec 23 14434 4453
spec 34846 142 34847
spec 34840 14599 34848
subst 34838 34774 34762 34782 34849
+ 34834 24564
+ 34836 10546
= 34852 34839
refl 34851
law 34854
subst 34853 24564 14599 34802 34855
= 34759 34806
= 29617 1
+ 142 14434
spec 18681 14434 18682
= 29617 16737
refl 24390
law 34862
subst 34861 1616 14434 34808 34863
subst 34858 34859 34834 34860 34864
refl 34758
law 34866
subst 34857 24390 34834 34865 34867
subst 34760 34851 34835 34856 34868
subst 34760 34835 34762 34850 34869
subst 34760 34762 34740 34833 34870
= 34756 34806
refl 34754
law 34873
subst 34872 23965 24390 4453 34874
subst 34757 34758 34740 34871 34875
+ 14599 255
+ 3198 34877
= 1 34756
+ 3198 255
+ 34880 14599
+ 33611 934
+ 34882 34769
= 34883 1
+ 255 14599
+ 3198 34885
+ 934 34769
+ 33611 34887
+ 33611 1
= 34888 34889
spec 18618 14599 18619
refl 34886
law 34892
subst 34890 34885 34877 34891 34893
+ 34882 1
+ 33611 16749
= 34895 34896
* 127 477
+ 34898 5
+ 34899 1
+ 34898 8
= 34900 34901
all 34902
spec 23 3198 4453
spec 34903 255 34904
spec 34897 14599 34905
subst 34884 34886 34878 34894 34906
+ 34880 24564
+ 34882 10546
= 34909 34895
refl 34908
law 34911
subst 34910 24564 14599 34802 34912
= 34755 1
+ 255 3198
spec 18618 3198 18619
= 34755 16749
spec 34800 5 34801
refl 23965
law 34919
subst 34917 1614 3198 34918 34920
subst 34914 34915 34880 34916 34921
subst 34872 23965 34880 34922 34874
subst 34757 34908 34881 34913 34923
subst 34757 34881 34878 34907 34924
subst 34879 34754 34878 34925 34874
+ 34877 3198
+ 34769 934
+ 34928 33611
= 34929 1
+ 14599 34880
+ 34769 34889
+ 34769 1
+ 33611 34933
= 34932 34934
* 142 477
+ 34936 8
+ 34936 1
+ 5 34938
= 34937 34939
all 34940
spec 34 14599 4453
spec 34941 3198 34942
spec 34935 255 34943
+ 14599 34915
+ 934 33611
+ 34769 34946
= 34947 34933
refl 34945
law 34949
subst 34948 34915 34880 34916 34950
+ 34928 1
+ 34769 16749
= 34952 34953
+ 34936 5
+ 34955 1
= 34956 34937
all 34957
spec 23 14599 4453
spec 34958 255 34959
spec 34954 3198 34960
subst 34930 34945 34931 34951 34961
subst 34930 34931 34878 34944 34962
+ 34877 1614
+ 34928 33293
= 34965 34952
refl 34964
law 34967
subst 34966 1614 3198 34918 34968
+ 1 33293
= 34752 34970
= 34751 1
= 34751 16749
refl 34749
law 34974
subst 34973 24564 14599 34802 34975
subst 34972 34885 34877 34891 34976
refl 34750
law 34978
subst 34971 34749 34877 34977 34979
subst 34753 34964 34927 34969 34980
subst 34753 34927 34878 34963 34981
subst 34753 34878 34754 34926 34982
subst 34753 34754 34740 34876 34983
= 34747 34970
refl 34744
law 34986
subst 34985 29326 34749 4453 34987
subst 34748 34750 34740 34984 34988
+ 15615 934
+ 3198 34990
= 1 34747
+ 34990 3198
* 142 412
+ 34994 405
+ 34995 33611
= 34996 1
+ 3198 934
+ 15615 34998
+ 34994 34889
+ 34994 1
+ 33611 35001
= 35000 35002
* 255 477
+ 35004 8
+ 35004 1
+ 5 35006
= 35005 35007
all 35008
spec 34 15615 4453
spec 35009 3198 35010
spec 35003 934 35011
+ 934 3198
+ 15615 35013
+ 405 33611
+ 34994 35015
= 35016 35001
+ 1 405
= 12832 35018
spec 15 934 4453
spec 35019 3198 35020
refl 35014
law 35022
subst 35017 35013 34998 35021 35023
+ 34995 1
+ 34994 12832
= 35025 35026
+ 35004 5
+ 35028 1
= 35029 35005
all 35030
spec 23 15615 4453
spec 35031 934 35032
spec 35027 3198 35033
subst 34997 35014 34999 35024 35034
subst 34997 34999 34991 35012 35035
+ 34990 1614
+ 34995 33293
= 35038 35025
refl 35037
law 35040
subst 35039 1614 3198 34918 35041
= 34746 1
+ 934 15615
spec 35019 15615 35020
= 34746 12832
spec 34800 127 34801
refl 29326
law 35048
subst 35046 9689 15615 35047 35049
subst 35043 35044 34990 35045 35050
subst 34985 29326 34990 35051 34987
subst 34748 35037 34993 35042 35052
subst 34748 34993 34991 35036 35053
subst 34992 34744 34991 35054 34987
+ 3198 15615
+ 934 35056
+ 33611 34994
+ 405 35058
= 35059 1
+ 3198 35044
+ 405 34994
+ 33611 35062
= 35063 34889
refl 35061
law 35065
subst 35064 35044 34990 35045 35066
+ 405 34889
+ 33611 12832
= 35068 35069
+ 412 8
+ 5 12848
= 35071 35072
all 35073
spec 34 934 4453
spec 35074 3198 35075
spec 35070 15615 35076
subst 35060 35061 34991 35067 35077
= 34731 12832
= 34730 1
* 405 1901
* 412 1853
= 35082 1
+ 1614 9689
+ 33293 34745
= 35085 1
+ 3198 9689
+ 33611 34745
= 35088 34889
refl 35087
law 35090
subst 35089 9689 15615 35047 35091
+ 1 34745
= 35085 35093
refl 35084
law 35095
subst 35094 1614 3198 34918 35096
subst 35086 35087 35056 35092 35097
* 412 25
+ 33293 3850
= 35099 35100
spec 34819 5 34820
spec 35101 127 35102
subst 35083 35084 35056 35098 35103
= 34730 3850
spec 18904 5 18905
refl 34737
law 35107
subst 35105 150 1901 35106 35108
subst 35080 35081 35056 35104 35109
refl 34738
law 35111
subst 35079 34737 35056 35110 35112
subst 34743 35057 34991 35078 35113
subst 34743 34991 34744 35055 35114
subst 34743 34744 34740 34989 35115
mp 34741 34742 35116
intro 35117
mp 34735 34736 35118
intro 35119
mp 34729 4453 35120
intro 35121
gen 35122
mp 24393 4453 35123
intro 35124
dne 35125
mp 34722 4453 35126
intro 35127
gen 35128
mp 24396 4453 35129
intro 35130
dne 35131
mp 31737 4453 35132
intro 35133
gen 35134
mp 1340 4453 35135
intro 35136
dne 35137
mp 31730 4453 35138
intro 35139
gen 35140
mp 1343 4453 35141
intro 35142
dne 35143
intro 35144
intro 35145
gen 35146
gen 35147
gen 35148
gen 35149
mp 1366 34715 35150
intro 35151
imp 1494 89
all 35153
imp 1307 32815
imp 35155 89
imp 1303 35156
imp 35157 89
imp 35158 89
all 35159
imp 35160 89
spec 1315 5 4453
spec 35161 371 35162
imp 30127 861
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
imp 35168 89
all 35169
imp 35170 89
imp 35171 89
all 35172
imp 35173 89
imp 1670 89
all 35175
imp 35176 89
= 707 790
imp 35178 89
all 35179
imp 35180 89
imp 35181 466
imp 35181 89
imp 35183 650
imp 35184 89
imp 35182 35185
imp 35186 89
imp 35187 89
all 35188
spec 1329 59 4453
imp 30153 89
imp 762 35191
imp 35192 89
imp 35193 89
all 35194
imp 35195 89
imp 758 35196
imp 35197 89
imp 776 35198
imp 35199 89
imp 35200 803
imp 35201 89
imp 35202 89
imp 2230 35203
imp 35204 89
imp 35205 89
all 35206
imp 35207 89
imp 35208 89
all 35209
imp 35210 89
imp 35211 89
all 35212
imp 35213 89
spec 35212 1 4453
= 634 790
imp 35216 89
all 35217
imp 35218 89
imp 35219 510
imp 35219 89
imp 35221 513
imp 35222 89
imp 35220 35223
imp 35224 89
imp 35225 89
imp 858 35226
imp 35227 89
imp 35228 89
imp 29925 35229
imp 35230 89
imp 35231 89
all 35232
imp 35233 89
spec 1668 17 4453
imp 847 35188
imp 35236 89
imp 35237 89
imp 29914 35238
imp 35239 89
spec 35232 5 4453
mp 29914 4453 4453
mp 847 4453 4453
mp 35187 35243 4453
intro 35244
mp 35237 35242 35245
intro 35246
mp 35240 35241 35247
intro 35248
mp 35234 35235 35249
intro 35250
mp 1670 35215 35251
intro 35252
mp 35214 4453 35253
intro 35254
gen 35255
mp 35189 35190 35256
intro 35257
dne 35258
mp 35177 4453 35259
intro 35260
gen 35261
mp 35154 35163 35262
intro 35263
dne 35264
mp 35174 4453 35265
intro 35266
gen 35267
mp 35154 35163 35268
intro 35269
dne 35270
gen 35271
gen 35272
mp 1335 35152 35273
intro 35274
imp 1721 25239
= 371 371
imp 2074 35277
imp 35278 89
imp 35276 35279
imp 35280 89
spec 1327 371 4453
mp 1721 4453 4453
intro 35283
dne 35284
intro 35285
mp 35276 4453 35286
intro 13307
mp 35278 35287 35288
intro 35289
mp 35281 35282 35290
intro 35291
mp 1329 4453 35292
intro 35293
= 51 51
imp 1721 35295
imp 2074 25257
imp 35297 89
imp 35296 35298
imp 35299 89
spec 1327 51 4453
intro 13277
mp 35296 4453 35302
mp 35297 35303 35286
intro 35304
mp 35300 35301 35305
intro 35306
mp 1329 4453 35307
intro 35308
mp 2074 35294 35309
intro 35310
dne 35311
gen 35312
mp 1330 35275 35313
intro 35314
imp 32375 89
imp 683 89
all 35317
imp 35318 89
imp 2696 35319
imp 35320 89
imp 30953 35321
imp 35322 89
imp 35323 89
all 35324
imp 35325 89
spec 35324 5 4453
imp 712 32530
imp 683 32436
all 35329
imp 32540 32462
all 35331
all 35332
spec 751 127 4453
spec 35333 17 35334
spec 35330 5 35335
spec 35328 1 35336
mp 747 35337 4453
mp 719 35327 35338
intro 35339
mp 35326 4453 35340
intro 35341
gen 35342
mp 1295 4453 35343
intro 35344
dne 35345
mp 35316 4453 35346
intro 35347
gen 35348
mp 1298 32822 35349
intro 35350
dne 35351
mp 1314 4453 35352
intro 35353
imp 206 31162
+ 31214 1
= 35356 17
imp 35357 89
imp 249 35358
imp 35359 89
imp 35360 89
all 35361
imp 35362 89
imp 562 35363
imp 35364 89
imp 35355 35365
imp 35366 89
spec 1312 0 4453
mp 35355 4453 31211
mp 35364 35369 32879
intro 35370
mp 35367 35368 35371
intro 35372
mp 1314 4453 35373
intro 35374
mp 207 35354 35375
intro 35376
dne 35377
gen 35378
gen 35379
mp 1316 35315 35380
intro 35381
imp 728 89
all 35383
imp 35384 89
imp 11192 89
all 35386
imp 35387 89
= 7 183
imp 35389 89
all 35390
imp 35391 89
+ 21747 5
= 35393 142
imp 35394 89
all 35395
imp 35396 89
imp 35397 89
imp 35392 35398
imp 35399 89
imp 35400 89
all 35401
spec 1292 1 4453
spec 1291 17 35403
+ 21106 1
= 35405 255
imp 35406 89
imp 20112 35407
imp 35408 89
imp 35409 89
all 35410
imp 35411 89
imp 35412 89
all 35413
imp 35414 89
+ 261 1
= 35416 934
imp 35417 89
imp 893 35418
imp 35419 89
imp 35420 89
all 35421
imp 35422 89
imp 35423 89
all 35424
imp 35425 89
spec 35424 1 4453
imp 280 35395
imp 35428 89
spec 35410 5 4453
mp 280 4453 4453
mp 35394 35431 4453
intro 35432
mp 35429 35430 35433
intro 35434
mp 35412 35427 35435
intro 35436
mp 35426 4453 35437
intro 35438
gen 35439
mp 35396 4453 35440
intro 35441
dne 35442
intro 35443
mp 35397 4453 4453
intro 35445
intro 35446
mp 35399 4453 35447
intro 35448
dne 35449
mp 35397 35444 35450
intro 35451
mp 35392 4453 4453
intro 35453
intro 35454
mp 35399 4453 35455
intro 35456
dne 35457
mp 35392 35452 35458
intro 35459
mp 35400 35460 4453
mp 35415 4453 35461
intro 35462
gen 35463
mp 35402 35404 35464
intro 35465
dne 35466
subst 35388 208 5 13868 35467
mp 35385 4453 35468
intro 35469
gen 35470
mp 211 13838 35471
intro 35472
dne 35473
intro 35474
gen 35475
gen 35476
mp 1302 35382 35477
intro 35478
= 294 183
imp 35480 89
all 35481
imp 35482 89
imp 35483 89
imp 293 35484
imp 35485 89
imp 35486 89
all 35487
imp 35488 89
imp 1291 35489
all 35490
= 35393 0
imp 35492 89
all 35493
imp 35494 89
imp 35495 89
imp 35392 35496
imp 35497 89
imp 35498 89
all 35499
imp 35500 89
ind 1291
+ 58 0
= 35503 0
imp 35504 89
all 35505
imp 35506 89
imp 35507 89
imp 1280 35508
imp 35509 89
spec 35499 0 4453
+ 13863 0
= 35512 0
spec 35505 0 4453
* 6 0
+ 35515 0
= 35516 1
mul0 208
law 35518
add0 13863
law 35520
subst 35517 13863 0 35519 35521
mp 35513 35514 35522
intro 35523
mp 35507 22549 35524
intro 35525
mp 35510 35511 35526
intro 35527
mp 35501 35502 35528
+ 264 5
= 35530 276
imp 35531 89
all 35532
imp 35533 89
imp 35534 89
imp 20112 35535
imp 35536 89
imp 35537 89
all 35538
imp 35539 89
mp 1285 4453 4453
intro 35541
intro 35542
mp 1287 4453 35543
intro 35544
dne 35545
+ 21171 5
= 35547 253
imp 35548 89
all 35549
imp 35550 89
imp 35551 89
imp 893 35552
imp 35553 89
imp 35554 89
all 35555
imp 35556 89
= 6 276
imp 35558 89
= 15918 253
imp 35560 89
all 35561
imp 35562 89
+ 264 183
= 35564 276
imp 35565 89
all 35566
imp 35567 89
imp 35568 89
imp 35563 35569
imp 35570 89
spec 35555 6 4453
imp 21018 89
imp 35573 26753
imp 15169 35574
spec 225 6 4453
spec 35575 276 35576
mp 17207 35577 4453
mp 35559 35578 4453
mp 35563 4453 35579
+ 281 6
= 35581 183
spec 35566 1 4453
+ 261 183
= 35584 1
s 294
+ 261 17
s 35587
= 35588 208
refl 35586
law 35590
subst 35589 294 17 4453 35591
addS 281 5
law 35593
subst 35585 35586 183 35592 35594
mp 35582 35583 35595
intro 35596
mp 35568 35580 35597
intro 35598
mp 35571 35572 35599
intro 35600
mp 35557 4453 35601
intro 35602
+ 264 0
= 35604 276
imp 35605 89
all 35606
imp 35607 89
imp 35608 89
imp 18040 35609
imp 35610 89
spec 35555 0 4453
spec 1280 127 4453
mp 18040 4453 35613
* 276 208
+ 35615 0
= 35616 183
spec 35606 208 4453
* 253 6
+ 35619 0
= 35620 1
+ 281 276
+ 261 253
= 35623 1
+ 64 1
+ 64 183
= 35625 35626
= 1 253
subst 22623 6 276 4453 32785
refl 276
law 35630
subst 35628 276 6 35629 35631
+ 58 6
refl 35633
law 35634
subst 35627 6 276 35632 35635
subst 35624 35581 183 35595 35636
mulS 276 1
law 35638
add0 35615
law 35640
subst 35621 35615 35622 35639 35641
subst 35621 35622 183 35637 35642
mp 35617 35618 35643
intro 35644
mp 35608 35614 35645
intro 35646
mp 35611 35612 35647
intro 35648
mp 35557 4453 35649
intro 35650
mp 35559 35603 35651
intro 35652
dne 35653
mp 35557 4453 35654
intro 35655
gen 35656
mp 1284 35546 35657
intro 35658
dne 35659
intro 35660
mp 293 4453 4453
intro 35662
intro 35663
mp 1287 4453 35664
intro 35665
dne 35666
mp 293 35661 35667
mp 35540 4453 35668
intro 35669
gen 35670
mp 1290 4453 35671
intro 35672
dne 35673
intro 35674
gen 35675
mp 35491 35529 35676
gen 35677
mp 1293 35479 35678
intro 35679
gen 32898
mp 1281 35680 35681
intro 35682
= 635 1706
imp 35684 89
all 35685
imp 35686 89
imp 35687 89
all 35688
imp 35689 89
imp 35690 89
all 35691
imp 35692 89
imp 35693 89
imp 573 753
imp 35693 25239
imp 35694 35277
imp 35697 89
imp 35696 35698
imp 35699 89
imp 1477 35700
imp 35701 89
imp 35695 35702
imp 35703 89
spec 1272 371 4453
mp 573 4453 4453
intro 35706
dne 35707
intro 35708
mp 35695 4453 35709
mp 35693 4453 4453
intro 35711
dne 35712
intro 35713
mp 35696 4453 35714
mp 35697 35715 35288
intro 35716
intro 35717
mp 35701 35710 35718
intro 35719
mp 35704 35705 35720
intro 35721
mp 1274 4453 35722
intro 35723
= 51 0
imp 573 35725
imp 35693 35295
imp 35694 25257
imp 35728 89
imp 35727 35729
imp 35730 89
imp 1477 35731
imp 35732 89
imp 35726 35733
imp 35734 89
spec 1272 51 4453
mp 35726 4453 35709
mp 35727 4453 35302
mp 35728 35738 35714
intro 35739
intro 35740
mp 35732 35737 35741
intro 35742
mp 35735 35736 35743
intro 35744
mp 1274 4453 35745
intro 35746
mp 35694 35724 35747
intro 35748
dne 35749
mp 1274 4453 35750
intro 35751
imp 573 31162
imp 35693 30707
= 0 371
imp 35694 35755
imp 35756 89
imp 35754 35757
imp 35758 89
imp 1477 35759
imp 35760 89
imp 35753 35761
imp 35762 89
spec 1272 0 4453
mp 35753 4453 31211
mp 35760 35765 35709
intro 35766
mp 35763 35764 35767
intro 35768
mp 1274 4453 35769
intro 35770
mp 1477 35752 35771
intro 35772
dne 35773
gen 35774
gen 35775
mp 1276 35683 35776
intro 35777
imp 14809 4080
imp 35779 89
imp 35780 89
imp 387 35781
imp 35782 89
imp 35783 89
all 35784
imp 35785 89
imp 35786 89
all 35787
imp 35788 89
= 7 18237
imp 35790 89
all 35791
imp 35792 89
* 1 18237
+ 35794 5
= 412 35795
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
imp 35793 35800
imp 35801 89
imp 4827 492
imp 4827 89
+ 961 498
= 496 35805
imp 35806 89
all 35807
imp 35808 89
imp 35809 89
all 35810
imp 35811 89
imp 35812 89
all 35813
imp 35814 89
imp 35815 510
imp 35815 89
imp 35817 513
imp 35818 89
imp 35816 35819
imp 35820 89
imp 35804 35821
imp 35822 89
imp 35803 35823
imp 35824 89
imp 35825 89
imp 35802 35826
imp 35827 89
imp 35828 89
all 35829
imp 35830 89
= 127 59
imp 35832 89
imp 35831 35833
imp 35834 89
imp 35835 89
imp 35789 35836
imp 35837 89
imp 35838 89
all 35839
imp 35840 89
imp 35841 89
all 35842
imp 35843 89
* 253 1050
s 35845
= 7 35846
imp 35847 89
all 35848
imp 35849 89
* 1 35846
+ 35851 5
= 4032 35852
imp 35853 89
all 35854
imp 35855 89
imp 35856 89
imp 35850 35857
imp 35858 89
imp 35859 4236
imp 35860 89
imp 35861 89
all 35862
imp 35863 89
imp 35864 440
imp 35865 89
imp 35866 89
imp 351 35867
imp 35868 89
imp 35869 89
all 35870
imp 35871 89
imp 35872 89
all 35873
imp 35874 89
imp 13335 35875
all 35876
imp 35877 89
imp 11531 35878
imp 35879 89
imp 35880 89
imp 387 35881
imp 35882 89
imp 35883 89
all 35884
imp 35885 89
imp 35886 89
all 35887
imp 35888 89
imp 5264 522
imp 35890 89
imp 35891 89
all 35892
imp 35893 89
= 142 59
imp 35895 89
imp 35894 35896
imp 35897 89
imp 35898 89
imp 35889 35899
imp 35900 89
imp 35901 89
all 35902
imp 35903 89
imp 35904 89
all 35905
imp 35906 89
= 184 15338
imp 35908 89
all 35909
imp 35910 89
+ 15343 17
= 142 35912
imp 35913 89
all 35914
imp 35915 89
imp 35916 89
imp 35911 35917
imp 35918 89
= 423 15229
imp 35920 89
all 35921
imp 35922 89
+ 15234 69
= 142 35924
imp 35925 89
all 35926
imp 35927 89
imp 35928 89
imp 35923 35929
imp 35930 89
imp 35931 89
imp 35894 35932
imp 35933 89
imp 35934 89
imp 35919 35935
imp 35936 89
imp 35937 89
all 35938
imp 35939 89
imp 35940 89
all 35941
spec 1089 127 4453
mp 25138 35943 25143
imp 5209 5791
all 35945
imp 35946 89
imp 5205 35947
imp 35948 89
imp 35949 89
imp 387 35950
imp 35951 89
imp 35952 89
all 35953
imp 35954 89
imp 35955 89
all 35956
imp 35957 89
imp 5411 1072
imp 35959 89
imp 35960 89
all 35961
imp 35962 89
imp 35963 5266
imp 35964 89
imp 35965 89
imp 35958 35966
imp 35967 89
imp 35968 89
all 35969
imp 35970 89
imp 35971 89
all 35972
imp 35973 89
imp 5356 5885
all 35975
imp 35976 89
imp 5352 35977
imp 35978 89
imp 35979 89
imp 387 35980
imp 35981 89
imp 35982 89
all 35983
imp 35984 89
imp 35985 89
all 35986
imp 35987 89
* 5190 487
s 35989
= 7 35990
imp 35991 89
all 35992
imp 35993 89
* 1 35990
+ 35995 5
= 961 35996
imp 35997 89
all 35998
imp 35999 89
imp 36000 89
imp 35994 36001
imp 36002 89
imp 8614 492
imp 8614 89
+ 4032 498
= 496 36006
imp 36007 89
all 36008
imp 36009 89
imp 36010 89
all 36011
imp 36012 89
imp 36013 89
all 36014
imp 36015 89
imp 36016 510
imp 36016 89
imp 36018 513
imp 36019 89
imp 36017 36020
imp 36021 89
imp 36005 36022
imp 36023 89
imp 36004 36024
imp 36025 89
imp 36026 89
imp 36003 36027
imp 36028 89
imp 36029 89
all 36030
imp 36031 89
imp 36032 5729
imp 36033 89
imp 36034 89
imp 35988 36035
imp 36036 89
imp 36037 89
all 36038
imp 36039 89
imp 36040 89
all 36041
imp 36042 89
= 4004 5192
imp 36044 89
all 36045
imp 36046 89
+ 5197 255
= 17 36048
imp 36049 89
all 36050
imp 36051 89
imp 36052 89
imp 36047 36053
imp 36054 89
imp 36055 35947
imp 36056 89
imp 36057 89
imp 387 36058
imp 36059 89
imp 36060 89
all 36061
imp 36062 89
imp 36063 89
all 36064
imp 36065 89
= 255 70
imp 36067 89
imp 35963 36068
imp 36069 89
imp 36070 89
imp 36066 36071
imp 36072 89
imp 36073 89
all 36074
imp 36075 89
spec 36041 5 4453
spec 36074 1 4453
= 255 380
imp 36079 89
all 36080
imp 36081 89
imp 36082 89
imp 378 36083
imp 36084 89
= 255 11397
imp 36086 89
all 36087
imp 36088 89
imp 36089 89
imp 11396 36090
imp 36091 89
= 412 432
imp 36093 89
all 36094
imp 36095 89
imp 36096 89
imp 430 36097
imp 36098 89
imp 36099 89
imp 4066 36100
imp 36101 89
imp 36102 89
imp 16343 36103
imp 36104 89
imp 36105 89
all 36106
imp 36107 89
imp 36108 89
all 36109
imp 36110 89
imp 3963 36111
all 36112
imp 36113 89
imp 36092 36114
imp 36115 89
imp 36116 89
imp 36085 36117
imp 36118 89
imp 36119 89
all 36120
imp 36121 89
spec 35887 127 4453
= 423 15928
imp 36124 89
all 36125
imp 36126 89
+ 15933 69
= 405 36128
imp 36129 89
all 36130
imp 36131 89
imp 36132 89
imp 36127 36133
imp 36134 89
imp 36135 89
imp 1151 36136
imp 36137 89
imp 36138 89
imp 16332 36139
imp 36140 89
imp 36141 89
all 36142
imp 36143 89
imp 36144 89
all 36145
imp 36146 89
imp 954 36147
all 36148
imp 36149 89
imp 35919 36150
imp 36151 89
imp 36152 89
imp 15869 36153
imp 36154 89
spec 36120 17 4453
mp 15869 4453 4453
mp 35919 4453 4453
= 7 3944
imp 36159 89
all 36160
imp 36161 89
* 424 405
s 36163
= 423 36164
imp 36165 89
all 36166
imp 36167 89
* 1 36164
+ 36169 69
= 412 36170
imp 36171 89
all 36172
imp 36173 89
imp 36174 89
imp 36168 36175
imp 36176 89
imp 36177 89
imp 4066 36178
imp 36179 89
imp 36180 89
imp 16547 36181
imp 36182 89
imp 36183 89
all 36184
imp 36185 89
imp 36186 89
all 36187
imp 36188 89
imp 4496 36189
spec 36190 1 4453
imp 13041 201
imp 3655 36192
spec 20089 934 20090
spec 36193 935 36194
mp 954 36195 4453
mp 15161 36196 15183
mp 36162 36191 36197
intro 36198
gen 36199
mp 36149 36158 36200
intro 36201
mp 36152 36157 36202
intro 36203
mp 36155 36156 36204
intro 36205
mp 36122 36123 36206
intro 36207
mp 35889 4453 36208
mp 35894 4453 4453
= 3943 15259
imp 36211 89
all 36212
imp 36213 89
+ 15264 934
= 255 36215
imp 36216 89
all 36217
imp 36218 89
imp 36219 89
imp 36214 36220
imp 36221 89
imp 15284 22477
imp 36222 36223
* 5277 255
s 36225
= 184 36226
imp 36227 89
all 36228
imp 36229 89
* 1 36226
+ 36231 17
= 934 36232
imp 36233 89
all 36234
imp 36235 89
imp 36236 89
imp 36230 36237
imp 36238 89
= 7 36226
imp 36240 89
all 36241
imp 36242 89
+ 36231 5
= 934 36244
imp 36245 89
all 36246
imp 36247 89
imp 36248 89
imp 36243 36249
imp 36250 89
imp 36251 119
imp 36239 36252
all 36253
spec 16336 256 16357
spec 36254 142 36255
spec 36224 59 36256
mp 15242 36257 4453
mp 35931 36258 4453
mp 35895 36210 36259
intro 36260
mp 35898 36209 36261
intro 36262
mp 35901 36078 36263
intro 36264
mp 36076 36077 36265
intro 36266
intro 36267
mp 35931 4453 4453
intro 36269
intro 36270
mp 35933 4453 36271
intro 36272
dne 36273
mp 35931 36268 36274
intro 36275
intro 36210
intro 36277
mp 35933 4453 36278
intro 36279
dne 36280
mp 35894 36276 36281
intro 36282
mp 35934 4453 4453
intro 36284
intro 36285
mp 35936 4453 36286
intro 36287
dne 36288
mp 35934 36283 36289
intro 36290
intro 36158
intro 36292
mp 35936 4453 36293
intro 36294
dne 36295
mp 35919 36291 36296
intro 36297
mp 35937 36298 4453
mp 36043 4453 36299
intro 36300
gen 36301
mp 35939 4453 36302
intro 36303
dne 36304
mp 35974 4453 36305
intro 36306
gen 36307
mp 35942 35944 36308
intro 36309
dne 36310
intro 36311
mp 1090 4453 4453
intro 36313
intro 36314
mp 1092 4453 36315
intro 36316
dne 36317
mp 1090 36312 36318
intro 36319
mp 1092 4453 15387
intro 36321
dne 36322
mp 889 36320 36323
intro 36324
mp 1093 4453 4453
intro 36326
intro 36327
mp 1095 4453 36328
intro 36329
dne 36330
mp 1093 36325 36331
intro 36332
mp 1095 4453 15411
intro 36334
dne 36335
mp 387 36333 36336
intro 36337
mp 1096 36338 4453
mp 35907 4453 36339
intro 36340
gen 36341
mp 1098 4453 36342
intro 36343
dne 36344
mp 35844 4453 36345
intro 36346
gen 36347
mp 1101 4453 36348
intro 36349
dne 36350
intro 36351
gen 36352
gen 36353
gen 36354
gen 36355
gen 36356
mp 1241 35778 36357
intro 36358
imp 1191 35833
imp 36360 89
imp 36361 89
imp 24892 36362
imp 36363 89
imp 36364 89
all 36365
imp 36366 89
imp 36367 89
all 36368
imp 36369 89
imp 13335 5322
all 36371
imp 36372 89
imp 11531 36373
imp 36374 89
imp 36375 89
imp 387 36376
imp 36377 89
imp 36378 89
all 36379
imp 36380 89
imp 36381 89
all 36382
imp 36383 89
imp 35802 35896
imp 36385 89
imp 36386 89
imp 36384 36387
imp 36388 89
imp 36389 89
all 36390
imp 36391 89
imp 36392 89
all 36393
imp 36394 89
imp 35802 35932
imp 36396 89
imp 36397 89
imp 35919 36398
imp 36399 89
imp 36400 89
all 36401
imp 36402 89
imp 36403 89
all 36404
spec 920 127 4453
mp 25138 36406 25143
imp 5276 89
imp 5411 5729
imp 36409 89
imp 36410 89
imp 5396 36411
imp 36412 89
imp 36413 89
all 36414
imp 36415 89
imp 36416 89
all 36417
imp 36418 89
imp 36055 5238
imp 36420 89
imp 36421 89
imp 387 36422
imp 36423 89
imp 36424 89
all 36425
imp 36426 89
imp 36427 89
all 36428
imp 36429 89
imp 5264 36068
imp 36431 89
imp 36432 89
imp 36430 36433
imp 36434 89
imp 36435 89
all 36436
imp 36437 89
spec 36417 5 4453
spec 36436 1 4453
imp 3978 36100
imp 36441 89
imp 36442 89
imp 16343 36443
imp 36444 89
imp 36445 89
all 36446
imp 36447 89
imp 36448 89
all 36449
imp 36450 89
imp 3963 36451
all 36452
imp 36453 89
imp 36092 36454
imp 36455 89
imp 36456 89
imp 36085 36457
imp 36458 89
imp 36459 89
all 36460
imp 36461 89
spec 36382 127 4453
imp 970 36136
imp 36464 89
imp 36465 89
imp 16332 36466
imp 36467 89
imp 36468 89
all 36469
imp 36470 89
imp 36471 89
all 36472
imp 36473 89
imp 954 36474
all 36475
imp 36476 89
imp 35919 36477
imp 36478 89
imp 36479 89
imp 15869 36480
imp 36481 89
spec 36460 17 4453
imp 3978 36178
imp 36484 89
imp 36485 89
imp 16547 36486
imp 36487 89
imp 36488 89
all 36489
imp 36490 89
imp 36491 89
all 36492
imp 36493 89
imp 4496 36494
spec 36495 1 4453
mp 36162 36496 36197
intro 36497
gen 36498
mp 36476 36158 36499
intro 36500
mp 36479 36157 36501
intro 36502
mp 36482 36483 36503
intro 36504
mp 36462 36463 36505
intro 36506
mp 36384 4453 36507
mp 35802 4453 4453
mp 35895 36509 36259
intro 36510
mp 36386 36508 36511
intro 36512
mp 36389 36440 36513
intro 36514
mp 36438 36439 36515
intro 36516
intro 36517
mp 36396 4453 36271
intro 36519
dne 36520
mp 35931 36518 36521
intro 36522
intro 36509
intro 36524
mp 36396 4453 36525
intro 36526
dne 36527
mp 35802 36523 36528
intro 36529
mp 36397 4453 4453
intro 36531
intro 36532
mp 36399 4453 36533
intro 36534
dne 36535
mp 36397 36530 36536
intro 36537
mp 36399 4453 36293
intro 36539
dne 36540
mp 35919 36538 36541
intro 36542
mp 36400 36543 4453
mp 36419 4453 36544
intro 36545
gen 36546
mp 36402 4453 36547
intro 36548
dne 36549
mp 36408 4453 36550
intro 36551
gen 36552
mp 36405 36407 36553
intro 36554
dne 36555
intro 36556
mp 921 4453 4453
intro 36558
intro 36559
mp 923 4453 36560
intro 36561
dne 36562
mp 921 36557 36563
intro 36564
mp 923 4453 15387
intro 36566
dne 36567
mp 889 36565 36568
intro 36569
mp 924 4453 4453
intro 36571
intro 36572
mp 926 4453 36573
intro 36574
dne 36575
mp 924 36570 36576
intro 36577
mp 926 4453 15411
intro 36579
dne 36580
mp 387 36578 36581
intro 36582
mp 927 36583 4453
mp 36395 4453 36584
intro 36585
gen 36586
mp 929 4453 36587
intro 36588
dne 36589
mp 36370 4453 36590
intro 36591
gen 36592
mp 932 4453 36593
intro 36594
dne 36595
intro 36596
gen 36597
gen 36598
gen 36599
gen 36600
mp 1028 36359 36601
intro 36602
imp 828 2258
imp 36604 89
imp 36605 89
all 36606
imp 36607 89
imp 36608 89
all 36609
imp 36610 89
imp 35200 2237
imp 36612 89
imp 36613 89
imp 30127 36614
imp 36615 89
imp 36616 89
all 36617
imp 36618 89
imp 36619 89
all 36620
imp 36621 89
spec 36620 1 4453
= 6880 790
imp 36624 89
all 36625
imp 36626 89
imp 36627 795
imp 36627 89
imp 36629 798
imp 36630 89
imp 36628 36631
imp 36632 89
imp 36633 89
imp 828 36634
imp 36635 89
imp 36636 89
imp 789 36637
imp 36638 89
spec 36606 5 4453
mp 789 4453 4453
mp 828 4453 4453
imp 1721 2249
imp 2074 1579
imp 36644 89
imp 36643 36645
imp 36646 89
subst 36647 59 64 6901 4453
mp 36633 36642 36648
intro 36649
mp 36636 36641 36650
intro 36651
mp 36639 36640 36652
intro 36653
mp 36608 36623 36654
intro 36655
intro 36656
mp 804 4453 33951
intro 36658
dne 36659
mp 802 36657 36660
intro 36661
intro 36641
intro 36663
mp 804 4453 36664
intro 36665
dne 36666
mp 789 36662 36667
intro 36668
mp 805 4453 4453
intro 36670
intro 36671
mp 829 4453 36672
intro 36673
dne 36674
mp 805 36669 36675
intro 36676
intro 36642
intro 36678
mp 829 4453 36679
intro 36680
dne 36681
mp 828 36677 36682
intro 36683
mp 830 36684 4453
mp 36622 4453 36685
intro 36686
gen 36687
mp 832 4453 36688
intro 36689
dne 36690
mp 36611 4453 36691
intro 36692
gen 36693
mp 835 4453 36694
intro 36695
dne 36696
intro 36697
gen 36698
gen 36699
gen 36700
mp 873 36603 36701
intro 36702
mp 796 4453 4453
intro 36704
intro 36705
mp 801 4453 36706
intro 36707
dne 36708
mp 794 36709 4453
intro 36710
= 59 10938
spec 792 0 4453
= 64 10938
imp 753 31162
* 371 0
+ 36716 1
= 36717 51
imp 36718 89
imp 762 36719
imp 36720 89
imp 36721 89
all 36722
imp 36723 89
imp 758 36724
imp 36725 89
imp 36715 36726
imp 36727 89
= 2120 51
imp 36729 89
imp 762 36730
imp 36731 89
imp 36732 89
all 36733
imp 36734 89
imp 758 36735
imp 36736 89
imp 2118 36737
imp 36738 89
imp 4695 685
imp 36739 36740
imp 4695 119
imp 775 36742
all 36743
= 708 51
imp 36745 89
imp 706 36746
imp 36747 89
imp 36748 89
all 36749
imp 36750 89
imp 702 36751
imp 36752 89
imp 698 36753
imp 36754 89
= 721 51
imp 36756 89
imp 706 36757
imp 36758 89
imp 36759 89
all 36760
imp 36761 89
imp 702 36762
imp 36763 89
imp 720 36764
imp 36765 89
imp 36766 119
imp 36755 36767
all 36768
all 36769
spec 737 51 4453
spec 36770 371 36771
spec 36744 5 36772
spec 36741 0 36773
mp 775 36774 4453
+ 36716 51
= 36776 51
imp 36777 89
imp 2546 36778
imp 36779 89
imp 36721 36728
imp 4688 775
all 36782
= 743 51
imp 36784 89
imp 742 36785
imp 36786 89
imp 36787 36755
all 36788
all 36789
spec 751 51 4453
spec 36790 371 36791
spec 36783 0 36792
spec 36781 51 36793
= 36776 1
= 36776 13928
= 36716 1
* 5000 0
mul0 5000
law 36799
= 36716 5005
refl 36716
law 36802
subst 36801 371 5000 5050 36803
subst 36797 36798 0 36800 36804
refl 36776
law 36806
subst 36796 36716 0 36805 36807
subst 36795 22900 51 22901 36808
mp 36777 29869 36809
intro 36810
mp 36780 36794 36811
mp 36728 36775 36812
subst 621 5 0 36813 4869
= 1927 1
= 1 10938
refl 10938
law 36817
subst 36816 10938 0 10940 36818
subst 36815 0 10938 36819 31773
subst 36714 0 5 36814 36820
mp 36712 36713 36821
intro 36822
mp 794 36711 36823
intro 36824
mp 802 36825 36660
intro 36826
mp 789 36827 36667
intro 36828
mp 807 4453 36672
intro 36830
dne 36831
mp 805 36829 36832
intro 36833
mp 775 4453 4453
intro 36835
intro 36836
mp 807 4453 36837
intro 36838
dne 36839
mp 775 36834 36840
intro 36841
mp 808 36842 4453
mp 795 4453 36843
intro 36844
gen 36845
mp 810 4453 36846
intro 36847
dne 36848
mp 510 4453 36849
intro 36850
gen 36851
mp 813 4453 36852
intro 36853
dne 36854
intro 36855
gen 36856
gen 36857
mp 817 36703 36858
intro 36859
mp 698 4453 32908
spec 713 1 4453
mp 747 36862 4453
intro 36863
intro 36864
mp 716 36861 36865
intro 36866
intro 36867
gen 36868
gen 36869
gen 36870
gen 36871
mp 752 36860 36872
intro 36873
mp 702 32590 23763
mp 32407 4453 4453
intro 36876
intro 36877
mp 32409 4453 36878
intro 36879
dne 36880
mp 2696 36881 31409
imp 31249 202
= 26499 934
imp 36884 89
imp 18266 36885
imp 36886 89
imp 33471 686
imp 36888 89
imp 36887 36889
imp 32612 36890
spec 32629 17 32643
spec 36891 1 36892
mp 32607 36893 4453
mp 32403 36894 4453
mp 36883 36895 31355
intro 36896
dne 36897
intro 36898
mp 32400 4453 4453
intro 36900
intro 36901
mp 32402 4453 36902
intro 36903
dne 36904
mp 32400 36899 36905
intro 36906
mp 32402 4453 31642
intro 36908
dne 36909
mp 678 36907 36910
intro 36911
mp 32403 36912 4453
mp 31249 4453 36913
intro 36914
gen 36915
mp 32405 36882 36916
intro 36917
dne 36918
intro 36919
mp 709 36920 32676
intro 36921
mp 706 36922 32684
intro 36923
mp 712 36924 4453
mp 37 4453 36925
intro 36926
gen 36927
mp 714 36875 36928
intro 36929
dne 36930
mp 119 4453 36931
intro 36932
mp 720 4453 4453
intro 36934
intro 36935
mp 731 4453 36936
intro 36937
dne 36938
mp 697 36939 4453
subst 603 1 0 36940 4974
mp 698 4453 4453
intro 36942
intro 36943
mp 718 4453 36944
intro 36945
dne 36946
mp 697 36947 4453
subst 685 0 1 36941 36948
mp 119 4453 36949
intro 36950
mp 2750 36933 36951
intro 36952
dne 36953
intro 36954
intro 36955
gen 36956
gen 36957
gen 36958
gen 36959
mp 738 36874 36960
intro 36961
= 255 208
imp 36963 89
all 36964
spec 663 142 4453
spec 30865 142 30866
mp 18036 36967 30871
intro 31360
intro 36969
mp 673 4453 36970
intro 36971
dne 36972
mp 668 36968 36973
mp 1950 36966 36974
= 142 17
imp 684 89
imp 36976 36977
imp 36978 89
= 254 6
imp 36980 89
all 36981
imp 36982 89
* 208 142
+ 36984 127
= 36985 934
imp 36986 89
imp 36983 36987
imp 36988 89
* 208 17
+ 36990 5
= 36991 934
imp 36992 89
imp 188 36993
imp 36994 89
imp 16903 22477
imp 16753 36996
spec 229 142 4453
spec 36997 17 36998
+ 20068 17
= 37000 405
+ 58 142
= 37002 405
imp 37003 2966
imp 37001 37004
imp 25583 37005
= 254 276
imp 37007 89
all 37008
imp 37009 89
+ 21253 127
= 37011 412
+ 21747 255
= 37013 412
imp 37014 219
imp 37012 37015
imp 37010 37016
all 37017
= 4004 253
imp 37019 89
all 37020
imp 37021 89
+ 21106 142
= 37023 477
= 282 477
imp 37025 219
imp 37024 37026
imp 37022 37027
all 37028
all 37029
= 262 487
= 265 487
imp 37032 219
imp 37031 37033
imp 260 37034
all 37035
all 37036
all 37037
= 262 961
= 265 961
imp 37040 219
imp 37039 37041
imp 260 37042
all 37043
all 37044
all 37045
all 37046
spec 274 934 4453
spec 37047 1 37048
spec 37038 5 37049
spec 37030 127 37050
spec 37018 17 37051
spec 37006 142 37052
mp 188 37053 4453
mp 36992 37054 4453
mp 36986 37055 4453
mp 25761 36999 37056
= 4004 183
imp 37058 89
all 37059
imp 37060 89
+ 17859 142
= 37062 405
+ 58 17
= 37064 405
imp 37065 16903
imp 37063 37066
imp 37061 37067
= 3943 276
imp 37069 89
all 37070
imp 37071 89
+ 21253 255
= 37073 412
+ 21747 127
= 37075 412
imp 37076 219
imp 37074 37077
imp 37072 37078
all 37079
= 5740 253
imp 37081 89
all 37082
imp 37083 89
+ 21106 934
= 37085 477
imp 37086 37026
imp 37084 37087
all 37088
all 37089
spec 37038 127 37049
spec 37090 5 37091
spec 37080 142 37092
spec 37068 17 37093
mp 36983 37094 4453
mp 36986 37095 4453
mp 36992 37096 4453
mp 17974 37057 37097
mp 36976 4453 37098
+ 36984 5
= 36985 37100
= 18467 42
imp 37102 36976
= 18680 13
imp 37104 32624
all 37105
spec 46 127 4453
spec 37106 5 37107
spec 37103 36984 37108
= 37062 1
= 37000 37064
subst 1555 142 17 37098 17838
refl 36991
law 37113
subst 37111 17 142 37112 37114
= 1 37000
subst 37116 36991 934 4453 37114
subst 13273 36991 37100 37115 37117
subst 37110 934 37100 37118 4453
mp 37101 37109 37119
mp 684 37099 37120
intro 37121
intro 37122
mp 36992 4453 4453
intro 37124
intro 37125
mp 36994 4453 37126
intro 37127
dne 37128
mp 36992 37123 37129
intro 37130
mp 188 4453 4453
intro 37132
intro 37133
mp 36994 4453 37134
intro 37135
dne 37136
mp 188 37131 37137
intro 37138
+ 3368 17
= 37140 405
imp 37141 89
imp 15169 37142
imp 37143 89
subst 37144 255 208 4453 4453
mp 36995 37139 37145
intro 37146
mp 36986 4453 4453
intro 37148
intro 37149
mp 36988 4453 37150
intro 37151
dne 37152
mp 36986 37147 37153
intro 37154
mp 36983 4453 4453
intro 37156
intro 37157
mp 36988 4453 37158
intro 37159
dne 37160
mp 36983 37155 37161
intro 37162
+ 14369 142
= 37164 405
imp 37165 89
imp 25420 37166
imp 37167 89
subst 37168 255 208 4453 4453
mp 36989 37163 37169
mp 36979 4453 37170
intro 37171
gen 37172
mp 36965 36975 37173
intro 37174
dne 37175
intro 37176
intro 37177
gen 37178
gen 37179
gen 37180
gen 37181
gen 37182
gen 37183
mp 696 36962 37184
intro 37185
spec 213 1 4453
mp 207 37187 32877
intro 37188
gen 37189
mp 664 37186 37190
intro 37191
mp 655 4453 4453
intro 37193
intro 37194
mp 657 4453 37195
intro 37196
dne 37197
mp 633 37198 4453
mp 648 4453 4453
intro 37200
intro 37201
mp 653 37199 37202
intro 37203
dne 37204
mp 647 37205 4453
intro 37206
+ 2364 163
= 37208 3476
imp 37209 89
all 37210
imp 37211 89
imp 37212 89
all 37213
imp 37214 89
spec 645 51 4453
+ 2364 10930
= 37217 13855
imp 37218 89
all 37219
imp 37220 89
spec 37213 0 4453
+ 2364 31214
+ 51 31214
= 37223 37224
spec 37219 0 4453
= 37217 1
+ 51 10930
= 1 37228
= 37228 1
= 37228 558
refl 37224
law 37232
subst 37231 31214 0 31222 37233
subst 37230 4995 51 4997 37234
subst 37229 37224 51 37235 37233
+ 1 10930
= 37217 37237
refl 37223
law 37239
subst 37238 2364 51 5065 37240
subst 37227 37224 4995 37234 37241
subst 37227 4995 51 4997 37242
subst 37227 51 37224 37236 37243
mp 37225 37226 37244
intro 37245
mp 37221 37222 37246
intro 37247
mp 37215 37216 37248
intro 37249
mp 647 37207 37250
intro 37251
spec 611 5 4453
mp 627 37253 4453
mp 633 37252 37254
intro 37255
intro 37256
gen 37257
gen 37258
mp 662 37192 37259
intro 37260
spec 596 1 4453
mp 595 37262 4453
mp 466 13832 37263
intro 37264
intro 37265
gen 37266
mp 612 37261 37267
intro 37268
spec 590 1 4453
spec 589 51 37270
mp 595 37271 4453
mp 97 37272 23149
intro 37273
gen 37274
mp 597 37269 37275
intro 37276
imp 207 136
imp 1745 37278
spec 576 5 4453
spec 37279 1 37280
mp 573 37281 4453
mp 207 37282 4453
mp 123 31850 37283
mp 2482 26083 4453
mp 219 37284 37285
mp 119 4453 37286
intro 37287
subst 119 0 5 23437 4453
intro 37289
= 48 17
imp 37291 89
all 37292
imp 37293 89
spec 582 5 4453
subst 620 1 0 4453 4453
mp 37294 37295 37296
mp 492 37290 37297
subst 603 1 5 37298 4974
mp 119 4453 37299
intro 37300
mp 207 37288 37301
intro 37302
dne 37303
mp 119 4453 37304
intro 37305
subst 685 0 1 32142 4453
intro 37307
mp 206 37308 26137
mp 119 4453 37309
intro 37310
mp 2482 37306 37311
intro 37312
dne 37313
intro 37314
intro 37315
gen 37316
gen 37317
mp 591 37277 37318
intro 37319
= 1 1927
refl 48
law 37322
subst 37321 48 5 4453 37323
subst 685 48 0 31773 37324
mp 492 4453 37325
intro 37326
gen 37327
mp 580 4453 37328
intro 37329
dne 37330
intro 37331
gen 37332
mp 583 37320 37333
intro 37334
= 721 17
imp 37336 89
all 37337
imp 37338 89
= 128 163
imp 37340 89
all 37341
imp 37342 89
= 143 161
imp 37344 89
all 37345
imp 37346 89
= 162 5
imp 37348 89
all 37349
imp 37350 89
imp 37351 3111
imp 37347 37352
spec 17012 70 17013
spec 37353 5 37354
= 143 634
imp 37356 89
all 37357
imp 37358 89
imp 562 37359
spec 568 17 4453
spec 37360 1 37361
mp 562 37362 32724
mp 37343 37355 37363
imp 32945 37351
spec 125 70 4453
spec 37365 5 37366
mp 570 37367 4453
mp 37339 37364 37368
intro 37369
= 163 498
subst 37371 1 0 4453 23084
subst 32945 10930 0 10947 37372
subst 685 70 0 37373 32958
mp 492 4453 37374
intro 37375
mp 207 37370 37376
mp 132 4453 37377
intro 37378
gen 37379
mp 572 4453 37380
intro 37381
dne 37382
intro 37383
intro 37384
gen 37385
gen 37386
mp 577 37335 37387
intro 37388
+ 4871 1
= 37390 69
imp 37391 89
all 37392
imp 37393 89
= 25 4871
imp 37395 89
all 37396
imp 37397 89
= 128 19330
imp 37399 89
all 37400
imp 37401 89
+ 19330 1
= 37403 5
imp 37404 89
all 37405
imp 37406 89
imp 37407 136
imp 37402 37408
spec 17983 14036 17984
spec 37409 59 37410
= 5 14036
imp 685 136
spec 125 5 4453
spec 37413 14036 37414
= 1 4871
refl 14036
law 37417
subst 37416 14036 5 18539 37418
mp 37412 37415 37419
mp 37398 37411 37420
= 37403 163
imp 37422 89
all 37423
imp 37424 89
imp 562 37425
imp 20134 37426
= 162 634
imp 37428 89
all 37429
imp 37430 89
imp 123 37431
imp 18032 37432
all 37433
spec 25770 5 25771
spec 37434 51 37435
spec 37427 1 37436
mp 17199 37437 17201
mp 562 37438 4453
mp 37394 37421 37439
intro 37440
gen 37441
gen 37442
mp 569 37389 37443
intro 37444
mp 540 4453 4453
intro 37446
intro 37447
mp 542 4453 37448
intro 37449
dne 37450
mp 540 15518 37451
intro 37452
mp 542 4453 15521
intro 37454
dne 37455
mp 400 37453 37456
intro 37457
mp 543 4453 4453
intro 37459
intro 37460
mp 545 4453 37461
intro 37462
dne 37463
mp 543 37458 37464
intro 37465
mp 545 4453 15411
intro 37467
dne 37468
mp 387 37466 37469
intro 37470
mp 546 37471 4453
mp 795 4453 37472
intro 37473
gen 37474
mp 548 4453 37475
intro 37476
dne 37477
mp 510 4453 37478
intro 37479
gen 37480
mp 551 4453 37481
intro 37482
dne 37483
intro 37484
gen 37485
gen 37486
gen 37487
gen 37488
mp 557 37445 37489
intro 37490
mp 453 4453 4453
intro 37492
intro 37493
mp 455 4453 37494
intro 37495
dne 37496
mp 453 15518 37497
intro 37498
mp 455 4453 15521
intro 37500
dne 37501
mp 400 37499 37502
intro 37503
mp 456 4453 4453
intro 37505
intro 37506
mp 458 4453 37507
intro 37508
dne 37509
mp 456 37504 37510
intro 37511
mp 458 4453 15411
intro 37513
dne 37514
mp 387 37512 37515
intro 37516
mp 459 37517 4453
mp 795 4453 37518
intro 37519
gen 37520
mp 461 4453 37521
intro 37522
dne 37523
mp 510 4453 37524
intro 37525
gen 37526
mp 464 4453 37527
intro 37528
dne 37529
intro 37530
gen 37531
gen 37532
gen 37533
mp 470 37491 37534
intro 37535
+ 3034 17
= 37537 255
imp 37538 89
all 37539
imp 37540 89
imp 37541 89
imp 342 37542
imp 37543 89
+ 18093 127
= 37545 934
imp 37546 89
all 37547
imp 37548 89
imp 37549 89
imp 17898 37550
imp 37551 89
+ 18093 5
= 37553 934
imp 37554 89
all 37555
imp 37556 89
imp 37557 89
imp 1001 37558
imp 37559 89
imp 37560 685
imp 37552 37561
+ 18105 17
= 37563 405
imp 37564 89
all 37565
imp 37566 89
imp 37567 89
imp 17333 37568
imp 37569 89
+ 18105 5
= 37571 405
imp 37572 89
all 37573
imp 37574 89
imp 37575 89
imp 1182 37576
imp 37577 89
imp 37578 119
imp 37570 37579
all 37580
= 282 412
imp 37582 89
all 37583
imp 37584 89
imp 37585 89
imp 280 37586
imp 37587 89
= 294 412
imp 37589 89
all 37590
imp 37591 89
imp 37592 89
imp 293 37593
imp 37594 89
imp 37595 119
imp 37588 37596
all 37597
all 37598
spec 306 142 4453
spec 37599 308 37600
spec 37581 5 37601
spec 37562 1 37602
imp 1010 37560
+ 18127 5
= 37605 405
imp 37606 89
all 37607
imp 37608 89
imp 37609 89
imp 3069 37610
imp 37611 89
imp 3078 37612
all 37613
= 412 315
imp 37615 89
all 37616
imp 37617 89
imp 37618 89
imp 313 37619
imp 37620 89
= 324 412
imp 37622 89
all 37623
imp 37624 89
imp 37625 89
imp 313 37626
imp 37627 89
imp 37621 37628
all 37629
all 37630
spec 335 142 4453
spec 37631 127 37632
spec 37614 17 37633
spec 37604 5 37634
mp 351 37635 4453
mp 37544 37603 37636
spec 37604 1 37634
mp 363 37638 4453
mp 22415 37637 37639
intro 37640
intro 37641
gen 37642
gen 37643
gen 37644
gen 37645
gen 37646
mp 370 37536 37647
intro 37648
mp 321 4453 22465
intro 37650
dne 37651
mp 313 4453 37652
spec 37539 1 4453
= 22478 1
subst 37655 315 142 17839 22485
mp 325 37654 37656
intro 37657
mp 37541 4453 37658
intro 37659
gen 37660
mp 318 17830 37661
intro 37662
dne 37663
mp 328 37653 37664
intro 37665
intro 37666
gen 37667
gen 37668
gen 37669
gen 37670
mp 336 37649 37671
intro 37672
imp 266 89
all 37674
= 262 35587
= 18467 13003
imp 37677 33471
spec 37106 17 37107
spec 37678 261 37679
+ 14978 142
= 37681 1
= 934 1
+ 21171 127
+ 14978 127
= 37684 37685
= 388 256
imp 37687 89
all 37688
imp 37689 89
= 254 935
imp 37691 89
all 37692
imp 37693 89
+ 3341 127
= 37695 934
+ 21171 142
= 37697 934
imp 37698 219
imp 37696 37699
imp 37694 37700
= 4004 3944
imp 37702 89
all 37703
imp 37704 89
+ 936 142
= 37706 405
* 935 1
+ 37708 255
= 37709 405
imp 37710 219
imp 37707 37711
imp 37705 37712
all 37713
= 3943 4492
imp 37715 89
all 37716
imp 37717 89
+ 3945 255
= 37719 412
* 3944 1
+ 37721 17
= 37722 412
imp 37723 219
imp 37720 37724
imp 37718 37725
all 37726
all 37727
= 254 5190
imp 37729 89
all 37730
imp 37731 89
+ 11517 127
= 37733 477
* 4492 1
+ 37735 17
= 37736 477
imp 37737 219
imp 37734 37738
imp 37732 37739
all 37740
all 37741
all 37742
all 37038
spec 274 255 4453
spec 37744 142 37745
spec 37743 17 37746
spec 37728 127 37747
spec 37714 1 37748
spec 37701 5 37749
mp 37690 37750 4453
mp 266 37751 4453
mp 263 37752 4453
mp 123 31850 37753
= 4004 935
imp 37755 89
all 37756
imp 37757 89
= 37681 934
= 37684 934
imp 37760 2922
imp 37759 37761
imp 37758 37762
= 3943 3944
imp 37764 89
all 37765
imp 37766 89
+ 936 255
= 37768 405
+ 37708 142
= 37770 405
imp 37771 219
imp 37769 37772
imp 37767 37773
all 37774
= 5740 4492
imp 37776 89
all 37777
imp 37778 89
+ 3945 934
= 37780 412
imp 37781 37724
imp 37779 37782
all 37783
all 37784
spec 37743 127 37746
spec 37785 17 37786
spec 37775 5 37787
spec 37763 1 37788
mp 260 37789 4453
mp 263 37790 4453
mp 266 37791 4453
mp 219 37754 37792
subst 621 5 1 37793 4869
subst 603 1 5 37794 4974
refl 35587
law 37796
subst 37686 5 1 37795 37797
= 1 37695
refl 265
law 37800
subst 37799 265 255 4453 37801
subst 37683 265 35587 37798 37802
subst 37682 255 35587 37803 4453
mp 37676 37680 37804
mp 31249 4453 37805
intro 37806
gen 37807
mp 37675 4453 37808
intro 37809
dne 37810
mp 37 4453 37811
intro 37812
gen 37813
mp 285 4453 37814
intro 37815
dne 37816
intro 37817
mp 298 4453 4453
intro 37819
intro 37820
mp 300 4453 37821
intro 37822
dne 37823
mp 298 37818 37824
intro 37825
mp 300 4453 35664
intro 37827
dne 37828
mp 293 37826 37829
intro 37830
mp 301 37831 4453
intro 37832
mp 286 4453 4453
intro 37834
intro 37835
mp 288 4453 37836
intro 37837
dne 37838
mp 286 37833 37839
intro 37840
intro 35431
intro 37842
mp 288 4453 37843
intro 37844
dne 37845
mp 280 37841 37846
intro 37847
mp 289 37848 4453
intro 37849
intro 37850
gen 37851
gen 37852
gen 37853
gen 37854
mp 307 37673 37855
intro 37856
s 37681
+ 37858 1
= 37859 37681
imp 37860 89
all 37861
imp 37862 89
spec 196 262 4453
+ 37695 1
= 37865 37681
imp 37866 89
all 37867
imp 37868 89
= 37859 37695
imp 37870 89
all 37871
imp 37872 89
+ 15337 255
s 37874
+ 37875 1
+ 25491 142
= 37876 37877
imp 37878 89
all 37879
imp 37880 89
+ 37877 1
= 37882 5
imp 37883 89
all 37884
imp 37885 89
= 37876 5
imp 37887 89
all 37888
imp 37889 89
imp 37886 37890
imp 37881 37891
* 3944 142
+ 37893 934
s 37894
+ 37895 1
= 37896 17
imp 37897 89
all 37898
imp 37899 89
= 37896 5
imp 37901 89
all 37902
imp 37903 89
imp 123 37904
imp 37900 37905
all 37906
s 262
spec 140 37908 4453
spec 37907 265 37909
spec 37892 262 37910
+ 14978 256
+ 37912 1
= 37913 37695
imp 37914 89
all 37915
imp 37916 89
= 37859 37912
imp 37918 89
all 37919
imp 37920 89
+ 15337 935
= 37876 37922
imp 37923 89
all 37924
imp 37925 89
+ 37922 1
= 37927 5
imp 37928 89
all 37929
imp 37930 89
imp 37931 37890
imp 37926 37932
spec 37907 35623 37909
spec 37933 265 37934
+ 14978 253
+ 37936 1
= 37937 37912
imp 37938 89
all 37939
imp 37940 89
= 37859 37936
imp 37942 89
all 37943
imp 37944 89
+ 15337 256
= 37876 37946
imp 37947 89
all 37948
imp 37949 89
+ 37946 1
= 37951 5
imp 37952 89
all 37953
imp 37954 89
imp 37955 37890
imp 37950 37956
+ 261 276
spec 37907 37958 37909
spec 37957 35623 37959
= 37908 37958
= 37858 1
imp 37962 37890
spec 125 37908 4453
spec 37963 37958 37964
= 1 37936
addS 261 127
law 37967
refl 37958
law 37969
subst 37966 37958 37908 37968 37970
mp 37961 37965 37971
mp 37945 37960 37972
= 25479 14978
imp 37974 89
all 37975
imp 37976 89
+ 15337 1
= 37978 15337
imp 37979 89
all 37980
imp 37981 89
+ 15337 5
= 37951 37983
imp 37984 89
all 37985
imp 37986 89
imp 25420 37987
imp 37982 37988
+ 37893 1
= 37990 37893
imp 37991 89
all 37992
imp 37993 89
+ 37893 17
+ 37995 1
+ 37893 5
= 37996 37997
imp 37998 89
all 37999
imp 38000 89
imp 123 38001
imp 37994 38002
all 38003
+ 16361 1
= 38005 127
imp 38006 89
all 38007
imp 38008 89
+ 16361 17
+ 38010 1
= 38011 150
imp 38012 89
all 38013
imp 38014 89
imp 123 38015
imp 38009 38016
all 38017
all 38018
spec 159 261 4453
spec 38019 261 38020
spec 38004 276 38021
spec 37989 253 38022
spec 107 261 4453
mp 37977 38023 38024
mp 260 38025 4453
mp 37941 37973 38026
mp 37921 37935 38027
+ 3341 1
= 38029 37695
imp 38030 89
all 38031
imp 38032 89
= 37913 3341
imp 38034 89
all 38035
imp 38036 89
= 37927 25491
imp 38038 89
all 38039
imp 38040 89
= 25492 5
imp 38042 89
all 38043
imp 38044 89
imp 38045 37931
imp 38041 38046
+ 37893 3944
+ 38048 1
= 38049 17
imp 38050 89
all 38051
imp 38052 89
= 38049 5
imp 38054 89
all 38055
imp 38056 89
imp 123 38057
imp 38053 38058
all 38059
spec 140 35623 4453
spec 38060 264 38061
spec 38047 265 38062
* 256 183
+ 38064 1
= 38065 3341
imp 38066 89
all 38067
imp 38068 89
= 37913 38064
imp 38070 89
all 38071
imp 38072 89
* 935 276
= 37927 38074
imp 38075 89
all 38076
imp 38077 89
+ 38074 1
= 38079 5
imp 38080 89
all 38081
imp 38082 89
imp 38083 37931
imp 38078 38084
spec 38060 35619 38061
spec 38085 264 38086
= 35623 35619
= 37912 1
imp 38089 37931
spec 125 35623 4453
spec 38090 35619 38091
= 1 38064
mulS 253 5
law 38094
refl 35619
law 38096
subst 38093 35619 35623 38095 38097
mp 38088 38092 38098
mp 38073 38087 38099
= 38079 936
imp 38101 89
all 38102
imp 38103 89
imp 15169 38104
imp 15336 38105
= 26595 3945
imp 38107 89
all 38108
imp 38109 89
imp 123 38110
imp 10213 38111
all 38112
= 10214 127
imp 38114 89
all 38115
imp 38116 89
* 4492 17
+ 38118 1
= 38119 163
imp 38120 89
all 38121
imp 38122 89
imp 123 38123
imp 38117 38124
all 38125
all 38126
spec 172 253 4453
spec 38127 253 38128
spec 38113 6 38129
spec 38106 1 38130
mp 15332 38131 15370
mp 201 38132 4453
mp 38069 38100 38133
mp 38037 38063 38134
= 265 265
spec 38031 17 4453
mp 38136 38137 37801
intro 38138
mp 38033 38135 38139
mp 37917 38028 38140
mp 37873 37911 38141
= 265 262
= 37695 1
imp 38144 37886
spec 125 265 4453
spec 38145 262 38146
= 1 37681
refl 262
law 38149
subst 38148 262 255 4453 38150
subst 38144 255 262 38151 4453
mp 38143 38147 38152
mp 37869 38142 38153
mp 37863 37864 38154
intro 38155
mp 201 38156 26885
intro 38157
dne 38158
intro 38159
intro 38160
intro 38161
gen 38162
gen 38163
gen 38164
gen 38165
gen 38166
gen 38167
mp 275 37857 38168
intro 38169
mp 219 26080 33312
spec 37413 1 37414
subst 603 1 5 4453 4974
mp 119 38172 38173
mp 123 4453 38174
intro 38175
mp 2469 38171 38176
intro 38177
gen 38178
gen 38179
mp 252 38170 38180
intro 38181
= 236 235
= 235 23467
imp 38184 23787
imp 20990 38185
= 23467 236
imp 38187 684
imp 17980 38188
all 38189
spec 241 5 4453
spec 38190 17 38191
spec 38186 1 38192
mp 2726 38193 25779
* 127 6
= 1 38195
refl 235
law 38197
subst 38196 235 236 4453 38198
mp 38183 38194 38199
subst 621 5 17 38200 4869
mp 37 4453 38201
intro 38202
= 23467 235
imp 38204 31249
imp 147 38205
* 142 208
= 38207 236
imp 38208 31309
imp 17009 38209
all 38210
spec 241 17 4453
spec 38211 5 38212
spec 38206 1 38213
mp 132 38214 4453
mp 237 38215 4453
mp 37 4453 38216
intro 38217
mp 25775 38203 38218
intro 38219
dne 38220
intro 38221
gen 38222
gen 38223
gen 38224
mp 245 38182 38225
intro 38226
= 14085 0
= 142 143
= 1 18686
refl 13012
law 38231
subst 38230 13012 127 19489 38232
subst 38229 0 1 32142 38233
subst 15255 128 17 4453 38234
intro 38235
= 35625 0
= 19162 0
imp 38238 206
spec 233 64 4453
spec 38239 1 38240
+ 6880 5
= 38242 1
= 1 22589
mulS 1 5
law 38245
refl 14085
law 38247
subst 38244 14085 35625 38246 38248
subst 38243 14085 0 4453 38249
mp 38237 38241 38250
mp 206 38236 38251
intro 38252
+ 38195 14085
+ 38195 0
= 38254 38255
+ 1 22589
= 38257 13963
= 22589 0
imp 38258 38259
+ 1 22594
= 38261 13
= 22594 5
imp 38262 38263
all 38264
spec 46 14085 4453
spec 38265 0 38266
spec 38260 38195 38267
* 142 183
+ 38269 22589
= 38270 1
* 128 6
* 16821 183
= 38273 1
* 17 6
* 127 183
= 38276 1
+ 38269 0
= 1 38278
add0 38195
law 38280
refl 38255
law 38282
subst 38279 38255 38195 38281 38283
= 1 38269
refl 38195
law 38286
subst 38285 38195 38275 4453 38287
subst 38277 38195 38255 38284 38288
= 38273 27272
refl 38272
law 38291
subst 38290 128 17 4453 38292
subst 38274 38275 38255 38289 38293
+ 6869 127
+ 64 38295
+ 1 38296
= 1 38273
* 13003 5012
* 31851 3555
= 38300 1
+ 1 64
+ 38302 38295
+ 21266 1
+ 5 19162
= 38304 38305
spec 22 64 18463
spec 38306 38295 38307
* 1 5012
* 127 5012
+ 38309 38310
* 5 3555
* 142 3555
+ 38312 38313
= 38314 1
+ 38302 38310
+ 21266 38313
= 38317 38304
= 38313 1
+ 127 6869
spec 18904 6869 18905
+ 19330 163
+ 23028 161
= 38323 1
+ 127 163
+ 142 161
= 38326 143
refl 38325
law 38328
subst 38327 163 6869 19852 38329
= 38323 21555
refl 38322
law 38332
subst 38331 19330 127 34083 38333
subst 38324 38325 38320 38330 38334
* 142 558
+ 23028 636
= 38336 38337
spec 21340 51 21341
spec 38338 5 38339
subst 38319 38322 38320 38335 38340
subst 38319 38320 38295 38321 38341
refl 38316
law 38343
subst 38318 38310 38295 38342 38344
+ 1 38313
= 38314 38346
= 38312 1
+ 52 64
+ 14036 6880
+ 1 6880
= 38350 38351
refl 38349
law 38353
subst 38352 52 1 14039 38354
spec 14045 5 14047
subst 38348 38349 38302 38355 38356
refl 38311
law 38358
subst 38347 38309 38302 38357 38359
subst 38315 38316 38303 38345 38360
* 31851 1
+ 59 636
= 38362 38363
spec 79 127 18587
spec 38364 5012 38365
subst 38301 38311 38303 38361 38366
subst 38301 38303 38297 38308 38367
* 13003 6
* 31851 183
= 38370 38362
refl 38369
law 38372
subst 38371 6 5012 21034 38373
spec 18904 1 18905
subst 38290 128 13003 38375 38292
subst 38274 38369 38299 38374 38376
subst 38274 38299 38297 38368 38377
subst 38298 38272 38297 38378 38292
+ 38295 38302
+ 1381 142
+ 38381 21266
= 38382 1
+ 64 127
+ 1 38384
+ 6869 38385
+ 6880 142
+ 5 38387
+ 1381 38388
= 38389 1
+ 6869 38384
+ 1 38391
+ 1381 38387
+ 5 38393
= 38394 8
+ 1381 19162
+ 6880 20461
= 38396 38397
spec 21447 64 21448
spec 38398 127 38399
refl 38392
law 38401
subst 38395 38391 38296 38400 38402
spec 21447 1 21448
spec 20463 38384 38404
subst 38390 38392 38297 38403 38405
+ 127 38302
+ 6869 38407
+ 142 21266
+ 1381 38409
= 38410 20461
= 38409 1
+ 127 64
+ 1 38413
+ 142 6880
+ 5 38415
= 38416 8
spec 18904 64 18905
refl 38414
law 38419
subst 38417 38413 38384 38418 38420
spec 18926 64 18927
subst 38412 38414 38385 38421 38422
refl 38408
law 38424
subst 38411 38407 38385 38423 38425
+ 38381 1
+ 1381 143
= 38427 38428
+ 3236 5
+ 38430 1
= 38431 21443
all 38432
spec 23 6869 4453
spec 38433 127 38434
spec 38429 38302 38435
subst 38383 38408 38386 38426 38436
subst 38383 38386 38297 38406 38437
+ 38295 14085
+ 38381 22589
= 38440 38427
= 22589 1
= 22589 59
subst 38443 6 5012 21034 38248
subst 38442 38309 38302 38357 38444
refl 38439
law 38446
subst 38441 14085 38302 38445 38447
= 38270 38257
= 38269 1
= 38269 636
subst 38451 6 5012 21034 38287
subst 38450 38310 38295 38342 38452
refl 38254
law 38454
subst 38449 38195 38295 38453 38455
subst 38271 38439 38380 38448 38456
subst 38271 38380 38297 38438 38457
subst 38271 38297 38272 38379 38458
subst 38271 38272 38255 38294 38459
mp 38256 38268 38460
mp 38228 38253 38461
mp 31249 4453 38462
intro 38463
gen 38464
mp 131 4453 38465
intro 38466
dne 38467
intro 38468
intro 38469
gen 38470
gen 38471
gen 38472
mp 242 38227 38473
intro 38474
+ 5 208
= 38476 0
= 208 0
imp 38477 38478
imp 232 38479
all 38480
= 13963 0
imp 38482 31162
ind 232
mp 38483 38484 31211
= 9 0
nz 8
law 38487
s 18
= 38489 1
+ 17 6
= 1 38491
addS 5 1
law 38493
refl 38476
law 38495
subst 38492 38476 9 38494 38496
subst 38490 38476 0 4453 38497
mp 38486 38488 38498
intro 38499
dne 38500
intro 38501
intro 38502
gen 38503
mp 38481 38485 38504
gen 38505
mp 234 38475 38506
intro 38507
spec 15178 1 15179
spec 20088 5 38509
spec 16185 1 16186
mp 123 38511 4453
mp 202 38512 4453
mp 201 38510 38513
mp 219 38514 4453
mp 17244 17245 38515
intro 38516
dne 38517
intro 38518
intro 38519
gen 38520
gen 38521
mp 230 38508 38522
intro 38523
mp 207 37187 4453
spec 2440 1 4453
+ 253 5
= 38527 1
= 1 148
refl 150
law 38530
subst 38529 150 17 4453 38531
subst 1771 17 150 38532 4809
= 38527 143
+ 51 13003
+ 127 208
+ 142 6
= 1 38537
= 38537 1
+ 127 558
+ 142 5012
= 38541 1
+ 51 128
+ 51 16821
= 38544 558
refl 38543
law 38546
subst 38545 128 13003 38375 38547
+ 142 558
+ 51 143
= 38549 38550
spec 18916 51 18917
spec 38551 1 38552
subst 38542 38543 38535 38548 38553
= 38537 143
refl 38536
law 38556
subst 38555 208 558 13979 38557
subst 38539 38540 38535 38554 38558
subst 38538 38536 38535 38559 38557
+ 12845 1
+ 12875 5
= 38562 1
+ 12875 1
= 38564 38550
spec 5016 127 5017
spec 38565 1 38566
subst 38563 38543 38535 38548 38567
= 38527 13
refl 388
law 38570
subst 38569 276 12845 19499 38571
subst 38528 38561 38535 38568 38572
subst 38528 38535 38536 38560 38573
subst 38534 208 5 13868 38574
subst 38528 150 17 38533 38575
mp 20083 38526 38576
intro 38577
mp 2442 4453 38578
intro 38579
gen 38580
mp 211 38525 38581
intro 38582
dne 38583
mp 20086 4453 38584
intro 38585
= 127 128
subst 38587 0 1 32142 32148
subst 13328 25 5 4453 38588
mp 37 4453 38589
intro 38590
dne 38591
mp 20086 4453 38592
intro 38593
mp 207 38586 38594
intro 38595
dne 38596
mp 20086 4453 38597
intro 38598
gen 38599
mp 122 4453 38600
intro 38601
dne 38602
intro 38603
intro 38604
gen 38605
gen 38606
mp 226 38524 38607
intro 38608
= 8 183
imp 38610 89
all 38611
imp 38612 89
imp 2372 38613
all 38614
imp 221 38615
all 38616
imp 112 89
imp 38618 1735
all 38619
ind 221
mp 112 4453 20094
intro 38622
dne 38623
intro 38624
gen 38625
mp 38620 38621 38626
spec 190 1 4453
spec 189 17 38628
spec 25776 1 4453
imp 3111 36983
spec 190 17 4453
spec 38631 1 38632
mp 136 38633 4453
subst 13348 208 5 13868 38634
mp 20086 4453 38635
intro 38636
mp 2926 38630 38637
mp 2922 38629 38638
subst 22576 208 5 13868 38639
mp 23676 4453 38640
intro 38641
gen 38642
mp 211 38525 38643
intro 38644
dne 38645
mp 38613 4453 38646
intro 38647
spec 112 6 4453
subst 22509 0 1 32142 38649
mp 38613 4453 38650
intro 38651
mp 207 38648 38652
intro 38653
dne 38654
intro 38655
gen 38656
intro 38657
gen 38658
mp 38617 38627 38659
mp 222 38609 38660
intro 38661
imp 38478 89
= 6 208
imp 38664 89
all 38665
imp 38666 89
imp 38663 38667
imp 213 38668
all 38669
imp 31162 89
= 0 208
imp 38672 89
all 38673
imp 38674 89
imp 38671 38675
ind 213
mp 31162 4453 13283
intro 38678
dne 38679
intro 38680
mp 38676 38677 38681
= 208 208
spec 38665 1 4453
refl 208
law 38685
mp 38683 38684 38686
intro 38687
intro 38688
intro 38689
gen 38690
mp 38670 38682 38691
mp 214 38662 38692
intro 38693
mp 201 38510 4453
spec 125 1 4453
spec 124 5 38696
mp 603 38697 31754
mp 219 38695 38698
mp 17244 17245 38699
intro 38700
intro 38701
gen 38702
gen 38703
mp 205 38694 38704
intro 38705
nz 1
law 38707
= 38476 13965
+ 1 6
= 38710 13963
= 6 0
imp 38711 38712
+ 1 183
= 38714 13
= 183 5
imp 38715 38716
all 38717
spec 46 208 4453
spec 38718 0 38719
spec 38713 5 38720
= 38491 1
subst 21003 5 13965 32224 4453
+ 17 5012
= 38724 1
spec 27223 1 27224
subst 38725 5014 21000 21010 38726
= 38491 25
subst 38728 208 558 13979 38496
subst 38722 19947 21000 38727 38729
subst 38722 21000 7 21039 38730
subst 38722 7 13965 38723 38731
mp 38709 38721 38732
mp 38478 38708 38733
mp 89 4453 38734
intro 38735
gen 38736
mp 194 4453 38737
intro 38738
dne 38739
intro 38740
gen 38741
mp 197 38706 38742
intro 38743
spec 25581 1 4453
+ 276 5
= 38746 208
subst 621 5 25 32121 4869
= 38746 1
+ 51 42
s 25
s 150
= 1 38752
= 38752 1
+ 42 51
+ 1901 51
= 38756 1
+ 1 3555
spec 19948 17 19950
+ 1 13002
+ 5 13007
= 38761 8
refl 38760
law 38763
subst 38762 13002 3555 13006 38764
= 31935 18756
spec 22 17 18463
spec 38766 51 38767
subst 38757 38760 38758 38765 38768
subst 38757 38758 38750 38759 38769
s 42
= 1 38756
+ 42 0
s 38773
+ 1901 0
s 38775
= 38776 208
add0 42
law 38778
refl 38774
law 38780
subst 38777 38773 42 38779 38781
addS 42 0
law 38783
subst 38757 38774 38771 38782 38784
refl 38755
law 38786
subst 38772 38755 38771 38785 38787
= 38752 208
refl 38751
law 38790
subst 38789 25 42 31880 38791
subst 38754 38771 38755 38788 38792
subst 38754 38755 38750 38770 38793
subst 38753 38751 38750 38794 38791
+ 12845 5
= 38796 1
+ 51 150
= 38798 558
refl 21012
law 38800
subst 38799 25 42 31880 38801
= 38561 38543
spec 5016 17 5017
spec 38803 1 38804
subst 38797 21012 38750 38802 38805
= 38746 13
refl 184
law 38808
subst 38807 183 3555 13026 38809
subst 38749 21011 38750 38806 38810
subst 38749 38750 38751 38795 38811
subst 38747 25 5 38748 38812
mp 185 38745 38813
intro 38814
mp 25583 4453 38815
intro 38816
gen 38817
mp 122 4453 38818
intro 38819
dne 38820
intro 38821
gen 38822
gen 38823
mp 191 38744 38824
intro 38825
spec 145 1 4453
+ 128 5
= 38828 18
= 19211 128
= 16821 127
imp 38830 38831
= 16688 8
= 16687 5
imp 38833 38834
all 38835
spec 40 128 4453
spec 38836 17 38837
spec 38832 5 38838
+ 16821 17
= 38840 1
+ 1 1901
+ 148 5
= 1 38843
= 38843 1
+ 1853 5
= 38846 1
+ 5 13003
spec 32 127 18774
+ 17 16821
= 38850 25
refl 18756
law 38852
subst 38851 128 13003 38375 38853
+ 17 143
= 31944 38855
spec 18421 127 18422
spec 38856 1 38857
subst 38847 18756 38848 38854 38858
subst 38847 38848 38842 38849 38859
= 38843 13
refl 174
law 38862
subst 38861 150 1901 35106 38863
subst 38845 31935 38842 38860 38864
subst 38844 174 38842 38865 38863
+ 13003 5
+ 31851 17
= 38868 1
+ 1 150
+ 5 148
= 38871 8
refl 38870
law 38873
subst 38872 150 1901 35106 38874
+ 31851 1
= 38876 18925
spec 22 127 18463
spec 38877 5 38878
subst 38869 38870 38842 38875 38879
= 38840 42
refl 38828
law 38882
subst 38881 128 13003 38375 38883
subst 38841 38867 38842 38880 38884
subst 38841 38842 174 38866 38885
subst 38841 174 18 4453 38886
mp 38829 38839 38887
mp 129 38827 38888
intro 38889
mp 147 4453 38890
intro 38891
gen 38892
mp 177 4453 38893
intro 38894
dne 38895
intro 38896
gen 38897
gen 38898
gen 38899
mp 182 38826 38900
intro 38901
= 26499 161
imp 38903 89
all 38904
imp 38905 89
= 26511 1417
imp 38907 89
all 38908
imp 38909 89
+ 6869 636
+ 1417 38911
= 38912 161
spec 38908 38911 4453
+ 1381 64
+ 26374 38915
= 38916 3368
= 1 18315
refl 3039
law 38919
subst 38918 3039 142 4453 38920
subst 1555 142 3039 38921 17838
* 18315 5
+ 1381 38923
+ 26374 38924
* 18315 1
= 38925 38926
= 1 16821
refl 128
law 38929
subst 38928 128 17 4453 38930
subst 1771 17 128 38931 4809
= 38925 1
+ 6869 3236
+ 14369 38934
+ 64 38935
* 3039 128
* 18315 16821
= 1 38938
= 38938 1
* 31858 13003
+ 17 934
* 38942 31851
= 38943 1
+ 64 6869
+ 14369 3236
+ 38945 38946
+ 6880 1381
+ 3272 6983
+ 38948 38949
= 38950 1
+ 6869 38946
+ 64 38952
+ 1381 38949
+ 6880 38954
= 38955 19162
+ 1381 18392
+ 3272 20461
= 38957 38958
spec 21447 14369 21448
spec 38959 3236 38960
refl 38953
law 38962
subst 38956 38952 38935 38961 38963
+ 38948 1
= 38965 38397
spec 19277 6869 19278
spec 38966 38946 38967
subst 38951 38953 38936 38964 38968
* 5 13003
* 255 13003
+ 38970 38971
* 17 31851
* 934 31851
+ 38973 38974
= 38975 1
+ 38945 38971
+ 38948 38974
= 38978 38965
= 38974 1
+ 1250 1417
+ 1397 26374
= 38982 1
+ 14369 1417
+ 3272 26374
= 38985 18392
spec 18989 127 18990
refl 38984
law 38988
subst 38986 1417 3236 38987 38989
+ 1 26374
= 38982 38991
refl 38981
law 38993
subst 38992 1250 14369 18991 38994
subst 38983 38984 38946 38990 38995
spec 33356 1 33357
spec 30044 127 38997
subst 38980 38981 38946 38996 38998
refl 38977
law 39000
subst 38979 38971 38946 38999 39001
+ 1 38974
= 38975 39003
= 38973 1
+ 59 6869
+ 69 1381
= 39007 21288
refl 39006
law 39009
subst 39008 59 64 6901 39010
spec 18530 1 18531
spec 72 127 39012
subst 39005 39006 38945 39011 39013
refl 38972
law 39015
subst 39004 38970 38945 39014 39016
subst 38976 38977 38947 39002 39017
* 38942 1
+ 70 1399
= 39019 39020
* 150 1
+ 498 59
= 39022 39023
all 39024
spec 80 5 4453
spec 39025 255 39026
spec 39021 13003 39027
subst 38944 38972 38947 39018 39028
subst 38944 38947 38936 38969 39029
* 31858 128
* 38942 16821
= 39032 39019
refl 39031
law 39034
subst 39033 128 13003 38375 39035
* 1 16821
= 38938 39037
spec 18618 5 18619
refl 38937
law 39040
subst 39038 3039 31858 39039 39041
subst 38940 39031 38941 39036 39042
subst 38940 38941 38936 39030 39043
subst 38939 38937 38936 39044 39041
+ 14369 6869
+ 64 39046
+ 3236 39047
+ 3272 1381
+ 6880 39049
+ 6983 39050
= 39051 1
+ 3236 39046
+ 64 39053
+ 6983 39049
+ 6880 39055
= 39056 19162
= 39055 1
+ 3236 6869
+ 14369 39059
+ 6983 1381
+ 3272 39061
= 39062 18392
+ 6983 1
+ 1 6983
= 39064 39065
spec 15 3236 4453
spec 39066 6869 39067
refl 39060
law 39069
subst 39063 39059 38934 39068 39070
+ 6983 18392
+ 3272 39064
= 39072 39073
+ 7040 8
+ 7040 1
+ 5 39076
= 39075 39077
all 39078
spec 34 3236 4453
spec 39079 14369 39080
spec 39074 6869 39081
subst 39058 39060 38935 39071 39082
refl 39054
law 39084
subst 39057 39053 38935 39083 39085
+ 6983 19162
+ 6880 39064
= 39087 39088
spec 39079 64 39080
spec 39089 39046 39090
subst 39052 39054 38936 39086 39091
+ 6869 28067
+ 3236 39093
+ 6983 38924
= 39095 39064
= 38924 1
+ 64 14369
+ 6869 39098
+ 6880 3272
+ 1381 39100
= 39101 1
+ 6869 14369
+ 64 39103
+ 1381 3272
+ 6880 39105
= 39106 19162
spec 21289 14369 21290
refl 39104
law 39109
subst 39107 39103 39046 39108 39110
spec 38398 14369 38399
subst 39102 39104 39047 39111 39112
= 38924 20461
= 38923 1
* 31858 1
* 38942 5
= 39117 1
+ 59 1250
+ 69 1397
= 39120 1
+ 64 1250
+ 6880 1397
= 39123 19162
refl 39122
law 39125
subst 39124 1250 14369 18991 39126
= 39120 18995
refl 39119
law 39129
subst 39128 59 64 6901 39130
subst 39121 39122 39098 39127 39131
spec 39021 1 39027
subst 39118 39119 39098 39132 39133
= 38923 64
refl 28067
law 39136
subst 39135 3039 31858 39039 39137
subst 39115 39116 39098 39134 39138
refl 39093
law 39140
subst 39114 28067 39098 39139 39141
subst 39097 39099 39047 39113 39142
refl 39094
law 39144
subst 39096 39093 39047 39143 39145
+ 1 38924
= 38925 39147
+ 1417 39093
refl 39149
law 39150
subst 39148 1417 3236 38987 39151
subst 38933 39094 39048 39146 39152
subst 38933 39048 38936 39092 39153
subst 38933 38936 38937 39045 39154
subst 38927 128 17 38932 39155
subst 38917 3039 142 38922 39156
mp 38913 38914 39157
intro 39158
mp 38910 4453 39159
intro 39160
gen 39161
mp 131 4453 39162
intro 39163
dne 39164
mp 38906 4453 39165
intro 39166
gen 39167
mp 146 4453 39168
intro 39169
dne 39170
intro 39171
intro 39172
gen 39173
gen 39174
gen 39175
gen 39176
mp 173 38902 39177
intro 39178
+ 2158 1
= 39180 148
imp 39181 89
all 39182
imp 39183 89
+ 29485 1
= 39185 2158
imp 39186 89
all 39187
imp 39188 89
+ 2158 8
= 39190 148
spec 39187 8 4453
+ 29485 18
= 39193 13003
= 39193 32048
= 39193 1
+ 5 28038
+ 1 39197
+ 3039 128
+ 18315 16821
= 1 39200
= 39200 1
+ 31858 13003
+ 38942 31851
= 39204 1
+ 1 28038
+ 5 39206
spec 32 28038 18774
+ 255 13003
+ 5 39209
+ 934 31851
+ 17 39211
= 39212 25
= 39211 1
+ 1 2158
+ 5 29485
= 39216 8
spec 18618 127 18619
refl 39215
law 39219
subst 39217 2158 28038 39218 39220
+ 405 8
+ 5 12832
= 39222 39223
all 39224
spec 34 255 4453
spec 39225 1 39226
spec 30009 127 39227
subst 39214 39215 39206 39221 39228
refl 39210
law 39230
subst 39213 39209 39206 39229 39231
+ 38942 1
+ 17 16749
= 39233 39234
spec 18421 255 18422
spec 39235 13003 39236
subst 39205 39210 39207 39232 39237
subst 39205 39207 39198 39208 39238
+ 31858 128
+ 38942 16821
= 39241 39233
refl 39240
law 39243
subst 39242 128 13003 38375 39244
+ 1 16821
= 39200 39246
refl 39199
law 39248
subst 39247 3039 31858 39039 39249
subst 39202 39240 39203 39245 39250
subst 39202 39203 39198 39239 39251
subst 39201 39199 39198 39252 39249
+ 28038 13
+ 28040 18473
= 39255 1
+ 1 31858
+ 127 39257
+ 5 38942
+ 142 39259
= 39260 1
+ 127 31858
+ 1 39262
+ 142 38942
+ 5 39264
= 39265 8
+ 142 25
= 39267 38855
spec 18916 5 18917
spec 39268 255 39269
refl 39263
law 39271
subst 39266 39262 39197 39270 39272
spec 18926 31858 18927
subst 39261 39263 39198 39273 39274
+ 255 13
+ 127 39276
+ 934 18473
+ 142 39278
= 39279 143
= 39278 1
+ 1 3039
+ 5 18315
= 39283 8
refl 39282
law 39285
subst 39284 3039 31858 39039 39286
spec 30009 5 39227
subst 39281 39282 39257 39287 39288
refl 39277
law 39290
subst 39280 39276 39257 39289 39291
+ 28040 1
+ 142 16749
= 39293 39294
= 33118 18913
all 39296
spec 23 127 4453
spec 39297 255 39298
spec 39295 13 39299
subst 39256 39277 39258 39292 39300
subst 39256 39258 39198 39275 39301
+ 28038 8
+ 28040 18
= 39304 39293
refl 39303
law 39306
subst 39305 8 13 18716 39307
+ 1 18
= 39193 39309
refl 39190
law 39311
subst 39310 2158 28038 39218 39312
subst 39196 39303 39254 39308 39313
subst 39196 39254 39198 39302 39314
subst 39196 39198 39199 39253 39315
subst 39195 128 17 38932 39316
subst 39194 3039 142 38922 39317
mp 39191 39192 39318
intro 39319
mp 39189 4453 39320
intro 39321
gen 39322
mp 131 4453 39323
intro 39324
dne 39325
mp 39184 4453 39326
intro 39327
gen 39328
mp 146 4453 39329
intro 39330
dne 39331
intro 39332
intro 39333
gen 39334
gen 39335
gen 39336
gen 39337
mp 160 39179 39338
intro 39339
= 18924 17
spec 25759 8 4453
+ 255 18
= 39343 1
= 39343 13
= 1 16687
subst 39346 16821 127 4453 16828
subst 1570 127 16821 39347 14597
+ 1 31851
+ 16687 5
= 1 39350
= 39350 1
+ 17016 5
= 39353 1
+ 5 18467
spec 32 142 18774
+ 17 3039
= 39357 25
spec 18681 1 18682
refl 18925
law 39360
subst 39358 143 18467 39359 39361
+ 17 16737
= 31956 39363
spec 18421 142 18422
spec 39364 1 39365
subst 39354 18925 39355 39362 39366
subst 39354 39355 39349 39356 39367
= 39350 13
spec 18681 5 18682
refl 19211
law 39371
subst 39369 16821 31851 39370 39372
subst 39352 38876 39349 39368 39373
subst 39351 19211 39349 39374 39372
+ 142 13
+ 255 18473
= 39377 1
+ 5 16687
= 39379 8
refl 39246
law 39381
subst 39380 16821 31851 39370 39382
spec 30010 1 30011
spec 18915 5 39384
subst 39378 39246 39349 39383 39385
= 39343 16737
refl 18924
law 39388
subst 39387 8 13 18716 39389
subst 39344 39376 39349 39386 39390
subst 39344 39349 19211 39375 39391
subst 39345 16821 127 39348 39392
subst 39344 128 17 38932 39393
mp 39341 39342 39394
intro 39395
mp 25761 4453 39396
intro 39397
gen 39398
mp 131 4453 39399
intro 39400
dne 39401
mp 17980 4453 39402
intro 39403
gen 39404
mp 131 4453 39405
intro 39406
dne 39407
intro 39408
intro 39409
gen 39410
gen 39411
gen 39412
mp 141 39340 39413
intro 39414
= 13965 1
spec 121 0 4453
= 13010 1
subst 39418 5 1 4453 21024
mp 39416 39417 39419
intro 39420
intro 39421
gen 39422
gen 39423
mp 126 39415 39424
intro 39425
= 13928 208
spec 115 51 4453
= 1 6
subst 39429 208 558 13979 38686
subst 13962 558 208 39430 13934
mp 39427 39428 39431
intro 39432
gen 39433
mp 118 39426 39434
intro 39435
spec 110 1 4453
mp 3 39437 32562
intro 39438
gen 39439
mp 113 39436 39440
intro 39441
= 13963 1
spec 105 0 4453
mp 39443 39444 13969
intro 39445
gen 39446
mp 108 39442 39447
intro 39448
= 5005 0
spec 100 0 4453
mp 39450 39451 34063
intro 39452
gen 39453
mp 103 39449 39454
intro 39455
spec 95 1 4453
mp 56 39457 13901
intro 39458
gen 39459
mp 98 39456 39460
intro 39461
spec 90 51 4453
mp 53 39463 14039
intro 39464
gen 39465
mp 93 39462 39466
intro 39467
* 69 208
* 17 236
= 39469 39470
imp 84 39471
all 39472
* 59 0
* 5 5005
= 39474 39475
ind 84
* 69 0
= 39478 1
= 10930 70
= 1 31214
refl 5005
law 39482
subst 39481 5005 0 34063 39483
refl 31214
law 39485
subst 39480 0 5005 39484 39486
= 1 10930
subst 39488 31214 0 31222 39486
subst 13263 31214 39475 39487 39489
mul0 59
law 39491
subst 39479 0 39475 39490 39492
mp 39476 39477 39493
* 707 6
= 39495 1
+ 82 69
* 707 5
+ 39498 707
= 39499 1
+ 83 69
+ 21688 707
= 39502 1
+ 59 5
* 17 39504
+ 69 17
* 127 39506
= 39507 498
= 1 38275
mulS 5 1
law 39510
refl 236
law 39512
subst 39509 236 39504 39511 39513
refl 39505
law 39515
subst 39508 39504 236 39514 39516
= 1 39507
* 127 743
+ 21688 498
= 39519 39520
spec 19342 59 19343
spec 39521 5 39522
subst 39518 39505 39501 39523 39516
subst 39503 39505 39470 39517 39524
= 39499 20806
refl 39497
law 39527
subst 39526 82 83 4453 39528
subst 39500 39501 39470 39525 39529
mulS 69 1
law 39531
subst 39496 39497 39470 39530 39532
intro 39533
gen 39534
mp 39473 39494 39535
gen 39536
gen 39537
mp 87 39468 39538
intro 39539
* 1874 5
= 39541 1
* 1 18
* 5 1874
= 39544 1
+ 6870 64
+ 6869 6880
= 39547 1
+ 70 64
+ 163 6880
= 39550 721
spec 66 1 4453
spec 65 5 39552
refl 39549
law 39554
subst 39551 64 59 39553 39555
= 39547 38351
spec 65 17 39552
refl 39546
law 39559
subst 39557 6870 70 39558 39560
subst 39548 39549 77 39556 39561
* 5 128
+ 6869 59
= 39563 39564
spec 73 17 14046
spec 39565 5 39566
subst 39545 39546 77 39562 39567
* 1874 1
* 1 1874
= 39569 39570
spec 66 18 4453
spec 39571 1 39572
subst 39542 39543 77 39568 39573
gen 39574
gen 39575
gen 39576
mp 81 39540 39577
intro 39578
* 17 38476
+ 69 235
= 39580 39581
imp 72 39582
all 39583
* 5 13963
+ 59 31214
= 39585 39586
ind 72
* 17 13965
= 39589 1
= 69 1
+ 59 0
+ 69 0
= 39593 743
refl 39592
law 39595
subst 39594 0 31214 39489 39596
= 1 39593
add0 59
law 39599
subst 39598 39592 59 39600 39596
subst 39591 39592 39586 39597 39601
= 39589 70
refl 39585
law 39604
subst 39603 13963 1 13969 39605
subst 39590 59 39586 39602 39606
mp 39587 39588 39607
* 127 38491
= 39609 1
* 17 9
* 127 38489
= 39612 1
+ 68 17
* 127 18
+ 39615 127
= 39616 1
+ 71 17
+ 707 163
+ 39619 127
= 39620 1
+ 70 17
+ 69 39622
+ 163 127
+ 707 39624
= 39625 708
mulS 17 1
law 39627
subst 38196 235 39622 39628 38198
refl 39623
law 39630
subst 39626 39622 235 39629 39631
+ 39619 1
+ 707 721
= 39633 39634
+ 32603 1
+ 669 8
= 39636 39637
all 39638
spec 23 69 4453
spec 39639 70 39640
spec 39635 17 39641
subst 39621 39623 39581 39632 39642
= 39616 13003
refl 39614
law 39645
subst 39644 68 71 4453 39646
subst 39617 39618 39581 39643 39647
mulS 17 8
law 39649
subst 39613 39614 39581 39648 39650
= 39609 498
refl 39580
law 39653
subst 39652 38476 9 38494 39654
subst 39610 39611 39581 39651 39655
intro 39656
gen 39657
mp 39584 39608 39658
gen 39659
gen 39660
mp 75 39579 39661
intro 39662
= 236 13865
imp 65 39664
all 39665
= 5005 48
ind 65
= 31214 1
subst 37321 48 0 31773 37323
subst 39669 0 48 39670 34063
mp 39667 39668 39671
= 38275 1
= 39506 1
+ 64 5
* 6 17
= 1 39676
spec 62 1 4453
spec 61 5 39678
refl 13865
law 39680
subst 39677 13865 39675 39679 39681
= 39506 42
refl 39504
law 39684
subst 39683 59 64 4453 39685
subst 39674 39675 13865 39682 39686
subst 39673 39504 13865 39687 39511
intro 39688
gen 39689
mp 39666 39672 39690
gen 39691
mp 67 39663 39692
intro 39693
* 6 208
+ 236 208
= 39695 39696
imp 61 39697
all 39698
+ 5005 0
= 13863 39700
ind 61
= 35515 1
= 1 31215
add0 5005
law 39705
refl 39700
law 39707
subst 39704 39700 5005 39706 39708
subst 13263 5005 39700 39709 39484
subst 39703 0 39700 39710 35519
mp 39701 39702 39711
* 183 6
= 39713 1
+ 21253 183
= 39715 1
+ 60 6
+ 69 5
+ 39718 183
= 39719 1
+ 60 5
s 39721
+ 39718 17
s 39723
= 39724 1
+ 39504 1
s 39726
+ 39506 5
s 39728
= 39729 1
+ 39504 208
+ 39506 6
= 39732 38710
refl 39731
law 39734
subst 39733 39504 236 39514 39735
= 1 39732
addS 39504 1
law 39738
subst 39737 39731 39727 39739 39735
subst 39730 39731 39696 39736 39740
= 39724 208
+ 39718 1
+ 743 5
= 39743 39744
+ 3022 1
+ 708 5
= 39746 39747
all 39748
spec 29 59 4453
spec 39749 1 39750
spec 39745 5 39751
refl 39722
law 39753
subst 39742 39721 39726 39752 39754
subst 39725 39727 39696 39741 39755
addS 60 5
law 39757
subst 39720 39722 39696 39756 39758
= 39715 38714
subst 39760 58 60 4453 35635
subst 39716 39717 39696 39759 39761
mulS 6 1
law 39763
subst 39714 35633 39696 39762 39764
intro 39765
gen 39766
mp 39699 39712 39767
gen 39768
mp 63 39694 39769
intro 39770
* 51 208
= 39772 208
imp 56 39773
all 39774
* 51 0
= 39776 0
ind 56
mul0 51
law 39779
mp 39777 39778 39780
* 51 6
= 39782 1
+ 55 51
+ 373 51
= 39785 1
+ 55 0
s 39787
+ 373 0
s 39789
= 39790 1
subst 26283 55 1 4453 26285
= 39790 208
add0 55
law 39794
refl 39788
law 39796
subst 39793 39787 55 39795 39797
subst 39791 26274 208 39792 39798
addS 55 0
law 39800
subst 39786 39788 208 39799 39801
mulS 51 1
law 39803
subst 39783 39784 208 39802 39804
intro 39805
gen 39806
mp 39775 39781 39807
mp 57 39771 39808
intro 39809
= 14036 1
+ 5005 1
+ 31214 5
= 39813 1
= 39813 13
refl 39812
law 39816
subst 39815 5005 0 34063 39817
subst 39814 2 1 32562 39818
mulS 1 0
law 39820
subst 39811 39812 1 39819 39821
gen 39822
mp 54 39810 39823
intro 39824
* 0 208
= 39826 0
imp 49 39827
all 39828
= 2358 0
ind 49
mp 39830 39831 26900
* 0 6
= 39833 1
+ 48 0
+ 1927 0
= 39836 1
add0 48
law 39838
subst 39837 48 0 4453 39839
mulS 0 1
law 39841
subst 39834 39835 0 39840 39842
intro 39843
gen 39844
mp 39829 39832 39845
mp 50 39825 39846
intro 39847
= 128 25
imp 39849 31249
= 143 8
imp 39851 31309
all 39852
spec 40 17 4453
spec 39853 5 39854
spec 39850 1 39855
= 1901 1
spec 14 5 13933
subst 39857 13 8 39858 4453
subst 32128 42 8 39859 31880
mp 36 39856 39860
intro 39861
gen 39862
gen 39863
gen 39864
mp 47 39848 39865
intro 39866
+ 17 208
= 39868 38476
imp 39869 37
imp 38 39870
all 39871
= 13965 13963
imp 39873 119
ind 38
subst 39418 13963 1 13969 4453
subst 685 13965 1 39876 32224
intro 39877
mp 39874 39875 39878
= 38751 9
inj 25 8
law 39881
+ 127 6
= 39883 1
subst 39884 38476 9 38494 4453
= 1 39883
addS 17 1
law 39887
refl 39868
law 39889
subst 39886 39868 38751 39888 39890
subst 38754 39868 9 39885 39891
mp 39880 39882 39892
mp 36 4453 39893
intro 39894
intro 39895
gen 39896
mp 39872 39879 39897
gen 39898
gen 39899
mp 41 39867 39900
intro 39901
+ 127 18
= 39903 1
+ 1874 5
= 39905 1
+ 18473 1
= 1891 19189
spec 18421 17 18422
spec 39908 1 39909
= 39905 13
refl 19
law 39912
subst 39911 18 18473 31921 39913
subst 39906 39907 31 39910 39914
= 1 39905
+ 1874 1
= 39917 19188
spec 19213 5 19214
spec 39918 1 39919
subst 39916 19 20 39920 39913
subst 39904 19 31 39915 39921
gen 39922
gen 39923
gen 39924
mp 35 39902 39925
intro 39926
+ 17 13
+ 150 17
= 1 39929
spec 19213 1 19214
spec 18420 5 39931
refl 26
law 39933
subst 39930 26 39928 39932 39934
= 39903 128
refl 20
law 39937
subst 39936 8 13 18716 39938
subst 39904 39928 26 39935 39939
subst 39906 20 26 39940 39920
gen 39941
gen 39942
gen 39943
mp 30 39927 39944
intro 39945
+ 18 208
+ 17 38476
= 39947 39948
imp 21 39949
all 39950
+ 8 0
+ 5 13963
= 39952 39953
ind 21
+ 18 0
= 39956 1
= 18 25
= 1 13965
refl 13963
law 39960
subst 39959 13963 1 13969 39961
subst 39958 1 13963 39962 32226
add0 8
law 39964
subst 39957 8 39953 39963 39965
mp 39954 39955 39966
+ 1874 6
= 39968 1
s 19
s 39905
= 39971 1
s 20
s 39903
= 39974 1
+ 17 9
+ 127 38489
= 39977 128
refl 39976
law 39979
subst 39978 9 38476 38497 39980
= 1 39977
addS 17 8
law 39983
subst 39982 39976 39973 39984 39980
subst 39975 39976 39948 39981 39985
= 39971 208
refl 39970
law 39988
subst 39987 19 20 4453 39989
subst 39972 39973 39948 39986 39990
addS 18 1
law 39992
subst 39969 39970 39948 39991 39993
intro 39994
gen 39995
mp 39951 39967 39996
gen 39997
gen 39998
mp 24 39946 39999
intro 40000
= 38476 20995
imp 14 40002
all 40003
= 13963 2
ind 14
= 1 33108
refl 2
law 40008
subst 40007 2 1 32562 40009
subst 39416 1 2 40010 13969
mp 40005 40006 40011
s 13
= 1 20998
spec 11 1 4453
spec 10 5 40015
subst 40014 20995 40013 40016 21044
= 38489 208
refl 9
law 40019
subst 40018 8 13 4453 40020
subst 38490 40013 20995 40017 40021
subst 38722 9 20995 40022 38494
intro 40023
gen 40024
mp 40004 40012 40025
gen 40026
mp 16 40001 40027
intro 40028
+ 6 208
s 38476
= 40030 40031
imp 10 40032
all 40033
+ 208 0
= 40035 13964
ind 10
+ 6 0
= 40038 1
subst 38664 1 13963 39962 38686
add0 208
law 40041
subst 40039 208 13964 40040 40042
mp 40036 40037 40043
+ 183 6
= 40045 1
s 7
s 21001
= 40048 1
s 9
s 38489
= 40051 208
refl 40050
law 40053
subst 40052 9 38476 38497 40054
= 40048 208
refl 40047
law 40057
subst 40056 7 9 4453 40058
subst 40049 40050 40031 40055 40059
addS 6 1
law 40061
subst 40046 40047 40031 40060 40062
intro 40063
gen 40064
mp 40034 40044 40065
gen 40066
mp 12 40029 40067
intro 40068
+ 0 208
= 40070 208
imp 3 40071
all 40072
= 10938 0
ind 3
mp 40074 40075 10940
+ 0 6
= 40077 1
s 2
s 33108
= 40080 208
refl 40079
law 40082
subst 40081 2 1 4453 40083
addS 0 1
law 40085
subst 40078 40079 208 40084 40086
intro 40087
gen 40088
mp 40073 40076 40089
mp 4 40069 40090"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → (((((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ n8) * n2))) + n9)) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9)))) → False)) → False) → (((n9 = (Nat.succ (Nat.succ 0))) → False) → False)) → False))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ n10) * n2))) + n12)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n2))) → False)) → False) → (((∀ n14 : Nat, ((n1 = ((n14 * (Nat.succ ((Nat.succ n10) * n2))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, (((n13 * n14) = n0) → False)) → False) → (n12 = 0)) → (((((∀ n14 : Nat, (((n13 * n14) = n0) → False)) → False) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16))) → False)) → False) → False)) → False) → False)) → False) → (n12 = (Nat.succ 0))) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → (n12 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n0 * n8) = n4) → False)) → False) → (n6 = 0)) → (((((∀ n8 : Nat, (((n0 * n8) = n4) → False)) → False) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → (n6 = (Nat.succ 0))) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False) → (n6 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n8) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n9) + n10) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, (((n8 * n9) = (n10 + n10)) → False)) → False) → (n7 = (Nat.succ 0))) → (((((∀ n10 : Nat, (((n8 * n9) = (n10 + n10)) → False)) → False) → False) → (n7 = (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n7 * n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1))))) ∧ (((∃ n4 : Nat, ((n2 * n3) = (n4 + n4))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))))))))) ∧ ((((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))))) → (∃ n4 : Nat, ((n2 * n3) = (n4 + n4)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ n8) * n2))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n9)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9))))) ∧ ((n9 = (Nat.succ (Nat.succ 0))) → False)))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ n10) * n2))) + n12)))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n2)))) ∧ (∃ n14 : Nat, (n1 = ((n14 * (Nat.succ ((Nat.succ n10) * n2))) + n13)))) ∧ (((∃ n14 : Nat, ((n13 * n14) = n0)) → (n12 = 0)) ∧ (((∃ n14 : Nat, ((n13 * n14) = n0)) → False) → (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16)))))) → (n12 = (Nat.succ 0))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16)))))) → False) → (n12 = (Nat.succ (Nat.succ 0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))))))))))))))) → ((((∃ n8 : Nat, ((n0 * n8) = n4)) → (n6 = 0)) ∧ (((∃ n8 : Nat, ((n0 * n8) = n4)) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10)))))) → (n6 = (Nat.succ 0))) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10)))))) → False) → (n6 = (Nat.succ (Nat.succ 0))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n8) + n10) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n9) + n10) = n4))))) ∧ (((∃ n10 : Nat, ((n8 * n9) = (n10 + n10))) → (n7 = (Nat.succ 0))) ∧ (((∃ n10 : Nat, ((n8 * n9) = (n10 + n10))) → False) → (n7 = (Nat.succ (Nat.succ 0))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n7 * n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)))))))))))))))))))))) :=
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
