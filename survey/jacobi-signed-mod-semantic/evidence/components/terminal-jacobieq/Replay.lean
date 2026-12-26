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
+ 33 4
* 40 6
+ 348 349
+ 104 26
* 40 2
+ 351 352
= 350 353
imp 354 10
all 355
imp 356 10
imp 357 10
all 358
imp 359 10
= 85 33
imp 361 10
all 362
imp 363 10
= 90 40
imp 365 10
all 366
imp 367 10
= 2 33
imp 96 369
imp 368 370
all 371
imp 372 10
imp 364 373
imp 374 10
= 26 82
imp 376 118
imp 376 10
* 282 6
+ 40 379
+ 33 14
* 282 2
+ 381 382
= 380 383
imp 384 10
all 385
imp 386 10
imp 387 10
all 388
imp 389 10
= 352 6
imp 391 10
all 392
imp 393 10
imp 394 266
imp 394 10
v n10
* 397 6
+ 192 398
* 397 2
+ 0 400
= 399 401
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
imp 408 10
all 409
imp 410 10
= 14 83
imp 411 412
imp 411 10
= 14 84
imp 414 415
imp 416 10
imp 413 417
imp 418 10
imp 396 419
imp 420 10
imp 395 421
imp 422 10
imp 423 10
imp 390 424
imp 425 10
imp 426 10
all 427
imp 428 10
imp 378 429
imp 430 10
imp 377 431
imp 432 10
= 2 82
imp 376 434
+ 26 379
+ 104 14
+ 437 382
= 436 438
imp 439 10
all 440
imp 441 10
imp 442 10
all 443
imp 444 10
imp 394 118
= 6 83
imp 411 447
= 6 84
imp 414 449
imp 450 10
imp 448 451
imp 452 10
imp 396 453
imp 454 10
imp 446 455
imp 456 10
imp 457 10
imp 445 458
imp 459 10
imp 460 10
all 461
imp 462 10
imp 378 463
imp 464 10
imp 435 465
imp 466 10
= 6 2
imp 467 468
imp 433 469
imp 375 470
imp 360 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
= 85 6
imp 480 10
all 481
imp 482 10
= 90 14
imp 484 10
all 485
imp 486 10
= 2 6
imp 96 488
imp 487 489
all 490
imp 491 10
imp 483 492
imp 493 10
imp 49 494
imp 30 495
all 496
all 497
s 104
+ 499 2
s 26
* 501 6
s 502
= 500 503
imp 504 10
all 505
imp 506 10
* 2 503
+ 508 104
= 14 509
imp 510 10
all 511
imp 512 10
imp 513 10
imp 507 514
imp 515 10
= 32 33
imp 517 10
all 518
imp 519 10
* 1 4
s 521
= 25 522
imp 523 10
all 524
imp 525 10
* 2 522
+ 527 14
= 104 528
imp 529 10
all 530
imp 531 10
imp 532 10
imp 526 533
imp 534 10
* 1 397
s 536
= 32 537
imp 538 10
all 539
imp 540 10
v n11
* 2 537
+ 543 6
= 542 544
imp 545 10
all 546
imp 547 10
imp 548 10
imp 541 549
imp 550 10
* 14 6
s 552
+ 553 2
s 1
* 555 4
s 556
= 554 557
imp 558 10
all 559
imp 560 10
* 2 557
+ 562 552
= 104 563
imp 564 10
all 565
imp 566 10
imp 567 10
imp 561 568
imp 569 10
imp 570 10
imp 551 571
imp 572 10
imp 573 10
imp 535 574
imp 575 10
imp 576 10
all 577
imp 578 10
imp 579 10
all 580
imp 581 10
imp 520 582
all 583
imp 584 10
imp 516 585
imp 586 10
imp 587 10
imp 156 588
imp 589 10
imp 590 10
all 591
imp 592 10
imp 593 10
all 594
imp 595 10
+ 542 40
+ 597 105
+ 282 397
+ 599 107
= 598 600
imp 601 10
all 602
imp 603 10
imp 604 10
all 605
imp 606 10
+ 5 2
= 608 503
imp 609 10
all 610
imp 611 10
+ 508 4
= 14 613
imp 614 10
all 615
imp 616 10
imp 617 10
imp 612 618
imp 619 10
* 5 542
s 621
= 32 622
imp 623 10
all 624
imp 625 10
v n12
* 2 622
+ 628 6
= 627 629
imp 630 10
all 631
imp 632 10
imp 633 10
imp 626 634
imp 635 10
imp 434 118
imp 434 10
v n18
* 0 6
+ 639 640
v n17
+ 642 14
* 0 2
+ 643 644
= 641 645
imp 646 10
all 647
imp 648 10
imp 649 10
all 650
imp 651 10
* 14 2
= 653 6
imp 654 10
all 655
imp 656 10
imp 657 266
imp 657 10
+ 192 105
+ 0 107
= 660 661
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
imp 668 10
all 669
imp 670 10
imp 671 412
imp 671 10
imp 673 415
imp 674 10
imp 672 675
imp 676 10
imp 659 677
imp 678 10
imp 658 679
imp 680 10
imp 681 10
imp 652 682
imp 683 10
imp 684 10
all 685
imp 686 10
imp 638 687
imp 688 10
imp 637 689
imp 690 10
imp 691 10
imp 636 692
imp 693 10
imp 694 10
all 695
imp 696 10
imp 697 571
imp 698 10
imp 699 10
imp 535 700
imp 701 10
imp 702 10
all 703
imp 704 10
imp 705 10
all 706
imp 707 10
imp 520 708
all 709
imp 710 10
imp 620 711
imp 712 10
imp 713 10
imp 156 714
imp 715 10
imp 716 10
all 717
imp 718 10
imp 719 10
all 720
imp 721 10
= 3 503
imp 723 10
all 724
imp 725 10
+ 508 0
= 14 727
imp 728 10
all 729
imp 730 10
imp 731 10
imp 726 732
imp 733 10
v n16
+ 735 640
v n15
+ 737 14
+ 738 644
= 736 739
imp 740 10
all 741
imp 742 10
imp 743 10
all 744
imp 745 10
imp 746 682
imp 747 10
imp 748 10
all 749
imp 750 10
imp 638 751
imp 752 10
imp 637 753
imp 754 10
imp 755 10
imp 636 756
imp 757 10
imp 758 10
all 759
imp 760 10
imp 761 571
imp 762 10
imp 763 10
imp 535 764
imp 765 10
imp 766 10
all 767
imp 768 10
imp 769 10
all 770
imp 771 10
imp 520 772
all 773
imp 774 10
imp 734 775
imp 776 10
imp 777 10
imp 156 778
imp 779 10
imp 780 10
all 781
imp 782 10
imp 783 10
all 784
imp 785 10
imp 786 468
imp 722 787
imp 607 788
imp 596 789
imp 498 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
imp 801 10
imp 479 802
imp 803 10
imp 804 10
imp 81 805
imp 806 10
imp 347 807"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 8 6
imp 97 82
all 98
imp 99 82
all 100
= 5 1
= 25 5
imp 103 82
all 104
imp 105 82
imp 102 106
all 107
all 108
v n3
+ 110 1
= 111 17
imp 112 82
all 113
imp 114 82
= 111 5
imp 116 82
all 117
imp 118 82
imp 106 119
imp 115 120
all 121
all 122
all 123
v n4
+ 125 1
= 126 110
imp 127 82
all 128
imp 129 82
+ 125 17
+ 131 1
+ 110 5
= 132 133
imp 134 82
all 135
imp 136 82
imp 106 137
imp 130 138
all 139
all 140
all 141
all 142
* 125 17
+ 144 1
* 110 5
= 145 146
imp 147 82
all 148
imp 149 82
imp 106 150
imp 130 151
all 152
all 153
all 154
all 155
+ 133 1
= 157 18
imp 158 82
all 159
imp 160 82
imp 161 115
all 162
all 163
all 164
s 17
+ 166 1
= 167 6
imp 168 82
all 169
imp 170 82
imp 106 171
all 172
all 173
= 7 5
imp 175 82
all 176
imp 177 82
imp 178 82
all 179
= 167 5
imp 181 82
all 182
imp 183 82
imp 102 82
imp 184 185
all 186
all 187
= 1 0
imp 189 82
s 1
= 5 191
imp 192 82
all 193
imp 194 82
imp 190 195
all 196
imp 106 82
= 8 17
imp 199 82
all 200
imp 201 82
imp 198 202
all 203
all 204
imp 185 184
imp 106 206
all 207
all 208
imp 202 102
imp 106 210
all 211
all 212
s 0
s 214
+ 215 1
= 216 5
imp 217 82
all 218
imp 219 82
= 52 17
imp 221 82
all 222
imp 223 82
= 1 214
imp 225 82
= 1 5
imp 226 227
imp 224 228
all 229
imp 230 82
imp 220 231
imp 232 82
imp 233 190
all 234
= 8 0
imp 236 82
all 237
imp 238 82
imp 239 189
all 240
* 110 1
= 242 17
imp 243 82
all 244
imp 245 82
= 242 18
imp 247 82
all 248
imp 249 82
= 242 5
imp 251 82
all 252
imp 253 82
imp 250 254
imp 246 255
all 256
all 257
all 258
imp 250 246
imp 254 260
all 261
all 262
all 263
+ 17 146
+ 0 242
= 265 266
imp 267 82
all 268
imp 269 82
imp 270 82
all 271
imp 272 82
= 63 5
imp 274 82
all 275
imp 276 82
imp 273 277
all 278
all 279
v n5
* 281 5
+ 125 282
* 281 1
+ 110 284
= 283 285
imp 286 82
all 287
imp 288 82
imp 289 82
all 290
imp 291 82
+ 110 282
+ 17 284
= 293 294
imp 295 82
all 296
imp 297 82
imp 298 82
all 299
imp 300 82
= 283 294
imp 302 82
all 303
imp 304 82
imp 305 82
all 306
imp 307 82
imp 301 308
imp 292 309
all 310
all 311
all 312
all 313
* 125 5
+ 110 315
* 125 1
+ 17 317
= 316 318
imp 319 82
all 320
imp 321 82
imp 322 82
all 323
imp 324 82
+ 17 315
+ 110 317
= 326 327
imp 328 82
all 329
imp 330 82
imp 331 82
all 332
imp 333 82
imp 325 334
all 335
all 336
all 337
imp 277 273
all 339
all 340
imp 246 254
imp 254 246
imp 343 82
imp 342 344
imp 345 82
imp 325 346
all 347
all 348
all 349
* 17 17
+ 351 282
+ 125 284
= 352 353
imp 354 82
all 355
imp 356 82
imp 357 82
all 358
imp 359 82
imp 360 82
all 361
imp 362 82
= 352 285
imp 364 82
all 365
imp 366 82
imp 367 82
all 368
imp 369 82
imp 370 82
all 371
imp 372 82
imp 363 373
imp 373 363
imp 375 82
imp 374 376
imp 377 82
imp 325 378
all 379
all 380
all 381
v n6
* 383 5
+ 281 384
* 383 1
+ 125 386
= 385 387
imp 388 82
all 389
imp 390 82
imp 391 82
all 392
imp 393 82
= 284 125
imp 395 82
all 396
imp 397 82
= 5 0
imp 398 399
imp 398 82
v n7
* 402 5
+ 351 403
* 402 1
+ 383 405
= 404 406
imp 407 82
all 408
imp 409 82
imp 410 82
all 411
imp 412 82
imp 413 82
all 414
imp 415 82
= 5 214
imp 416 417
imp 416 82
= 5 215
imp 419 420
imp 421 82
imp 418 422
imp 423 82
imp 401 424
imp 425 82
imp 400 426
imp 427 82
= 284 110
imp 429 82
all 430
imp 431 82
imp 432 189
imp 432 82
+ 281 405
= 404 435
imp 436 82
all 437
imp 438 82
imp 439 82
all 440
imp 441 82
imp 442 82
all 443
imp 444 82
imp 445 225
imp 445 82
= 1 215
imp 447 448
imp 449 82
imp 446 450
imp 451 82
imp 434 452
imp 453 82
imp 433 454
imp 455 82
imp 456 102
imp 428 457
imp 394 458
all 459
all 460
all 461
all 462
all 463
+ 17 125
+ 465 282
+ 17 110
+ 467 284
= 466 468
imp 469 82
all 470
imp 471 82
imp 472 82
all 473
imp 474 82
imp 475 292
all 476
all 477
all 478
all 479
+ 131 282
+ 110 17
+ 482 284
= 481 483
imp 484 82
all 485
imp 486 82
imp 487 82
all 488
imp 489 82
imp 292 490
all 491
all 492
all 493
all 494
+ 402 125
v n8
* 497 5
+ 496 498
+ 281 383
* 497 1
+ 500 501
= 499 502
imp 503 82
all 504
imp 505 82
imp 506 82
all 507
imp 508 82
+ 402 498
+ 383 110
+ 511 501
= 510 512
imp 513 82
all 514
imp 515 82
imp 516 82
all 517
imp 518 82
+ 281 498
+ 131 501
= 520 521
imp 522 82
all 523
imp 524 82
imp 525 82
all 526
imp 527 82
+ 110 498
+ 17 501
= 529 530
imp 531 82
all 532
imp 533 82
imp 534 82
all 535
imp 536 82
imp 528 537
imp 519 538
imp 509 539
all 540
all 541
all 542
all 543
all 544
all 545
all 546
= 216 402
imp 548 82
all 549
imp 550 82
= 52 497
imp 552 82
all 553
imp 554 82
= 1 402
imp 226 556
imp 555 557
all 558
imp 559 82
imp 551 560
imp 561 82
= 383 0
imp 563 399
imp 563 82
v n9
* 566 5
+ 497 567
+ 402 17
* 566 1
+ 569 570
= 568 571
imp 572 82
all 573
imp 574 82
imp 575 82
all 576
imp 577 82
= 501 5
imp 579 82
all 580
imp 581 82
= 17 0
imp 582 583
imp 582 82
v n10
* 586 5
+ 351 587
* 586 1
+ 110 589
= 588 590
imp 591 82
all 592
imp 593 82
imp 594 82
all 595
imp 596 82
imp 597 82
all 598
imp 599 82
= 17 214
imp 600 601
imp 600 82
= 17 215
imp 603 604
imp 605 82
imp 602 606
imp 607 82
imp 585 608
imp 609 82
imp 584 610
imp 611 82
imp 612 82
imp 578 613
imp 614 82
imp 615 82
all 616
imp 617 82
imp 565 618
imp 619 82
imp 564 620
imp 621 82
imp 563 189
+ 383 567
+ 281 17
+ 625 570
= 624 626
imp 627 82
all 628
imp 629 82
imp 630 82
all 631
imp 632 82
imp 582 399
imp 600 417
imp 603 420
imp 636 82
imp 635 637
imp 638 82
imp 585 639
imp 640 82
imp 634 641
imp 642 82
imp 643 82
imp 633 644
imp 645 82
imp 646 82
all 647
imp 648 82
imp 565 649
imp 650 82
imp 623 651
imp 652 82
imp 653 102
imp 622 654
imp 562 655
imp 509 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
= 7 17
imp 665 82
all 666
imp 667 82
imp 198 668
all 669
all 670
s 125
+ 672 1
s 281
= 673 674
imp 675 82
all 676
imp 677 82
* 672 5
+ 679 110
= 680 281
* 672 1
+ 682 17
= 683 281
imp 684 202
imp 681 685
imp 678 686
all 687
all 688
all 689
all 690
all 691
all 692
s 110
= 167 694
imp 695 82
all 696
imp 697 82
* 694 1
+ 699 17
= 700 125
imp 701 82
all 702
imp 703 82
imp 704 82
imp 698 705
imp 706 82
= 7 694
imp 708 82
all 709
imp 710 82
+ 699 5
= 712 125
imp 713 82
all 714
imp 715 82
imp 716 82
imp 711 717
imp 718 82
imp 719 102
imp 707 720
all 721
all 722
all 723
all 724
* 166 110
s 726
= 7 727
imp 728 82
all 729
imp 730 82
* 1 727
+ 732 5
= 125 733
imp 734 82
all 735
imp 736 82
imp 737 82
imp 731 738
imp 739 82
* 727 1
+ 741 5
= 742 125
imp 743 82
all 744
imp 745 82
imp 746 82
imp 731 747
imp 748 82
imp 740 749
all 750
all 751
all 752
all 753
* 694 125
s 755
= 167 756
imp 757 82
all 758
imp 759 82
* 1 756
+ 761 17
= 281 762
imp 763 82
all 764
imp 765 82
imp 766 82
imp 760 767
imp 768 82
= 7 756
imp 770 82
all 771
imp 772 82
+ 761 5
= 281 774
imp 775 82
all 776
imp 777 82
imp 778 82
imp 773 779
imp 780 82
imp 781 102
imp 769 782
all 783
all 784
all 785
all 786
all 787
* 214 5
s 789
= 216 790
imp 791 82
all 792
imp 793 82
* 1 790
+ 795 214
= 17 796
imp 797 82
all 798
imp 799 82
imp 800 82
imp 794 801
imp 802 82
+ 694 1
= 804 790
imp 805 82
all 806
imp 807 82
+ 795 110
= 17 809
imp 810 82
all 811
imp 812 82
imp 813 82
imp 808 814
imp 815 82
= 7 0
imp 817 82
all 818
imp 819 82
* 672 497
s 821
= 7 822
imp 823 82
all 824
imp 825 82
* 1 822
+ 827 5
= 566 828
imp 829 82
all 830
imp 831 82
imp 832 82
imp 826 833
imp 834 82
imp 189 399
v n13
+ 837 146
v n12
+ 839 17
+ 840 242
= 838 841
imp 842 82
all 843
imp 844 82
imp 845 82
all 846
imp 847 82
imp 277 583
imp 277 82
+ 351 315
= 851 327
imp 852 82
all 853
imp 854 82
imp 855 82
all 856
imp 857 82
imp 858 82
all 859
imp 860 82
imp 861 601
imp 861 82
imp 863 604
imp 864 82
imp 862 865
imp 866 82
imp 850 867
imp 868 82
imp 849 869
imp 870 82
imp 871 82
imp 848 872
imp 873 82
imp 874 82
all 875
imp 876 82
imp 190 877
imp 878 82
imp 836 879
imp 880 82
imp 881 82
imp 835 882
imp 883 82
imp 884 82
all 885
imp 886 82
s 62
+ 888 1
s 694
* 890 125
s 891
= 889 892
imp 893 82
all 894
imp 895 82
* 1 892
+ 897 62
= 281 898
imp 899 82
all 900
imp 901 82
imp 902 82
imp 896 903
imp 904 82
imp 905 82
imp 887 906
imp 907 82
imp 908 82
imp 769 909
imp 910 82
imp 911 82
all 912
imp 913 82
imp 914 82
all 915
imp 916 82
imp 820 917
all 918
imp 919 82
imp 816 920
imp 921 82
imp 922 82
imp 803 923
imp 924 82
imp 925 82
all 926
imp 927 82
imp 928 82
all 929
imp 930 82
imp 931 225
all 932
all 933
all 934
all 935
all 936
s 672
* 938 5
s 939
= 804 940
imp 941 82
all 942
imp 943 82
* 1 940
+ 945 110
= 17 946
imp 947 82
all 948
imp 949 82
imp 950 82
imp 944 951
imp 952 82
= 7 674
imp 954 82
all 955
imp 956 82
* 694 497
s 958
= 7 959
imp 960 82
all 961
imp 962 82
* 1 959
+ 964 5
= 566 965
imp 966 82
all 967
imp 968 82
imp 969 82
imp 963 970
imp 971 82
imp 972 906
imp 973 82
imp 974 82
imp 769 975
imp 976 82
imp 977 82
all 978
imp 979 82
imp 980 82
all 981
imp 982 82
imp 957 983
all 984
imp 985 82
imp 953 986
imp 987 82
imp 988 82
imp 803 989
imp 990 82
imp 991 82
all 992
imp 993 82
imp 994 82
all 995
imp 996 82
s 383
* 998 5
s 999
= 673 1000
imp 1001 82
all 1002
imp 1003 82
* 1 1000
+ 1005 125
= 17 1006
imp 1007 82
all 1008
imp 1009 82
imp 1010 82
imp 1004 1011
imp 1012 82
= 7 402
imp 1014 82
all 1015
imp 1016 82
* 694 586
s 1018
= 7 1019
imp 1020 82
all 1021
imp 1022 82
v n11
* 1 1019
+ 1025 5
= 1024 1026
imp 1027 82
all 1028
imp 1029 82
imp 1030 82
imp 1023 1031
imp 1032 82
imp 1033 906
imp 1034 82
imp 1035 82
imp 769 1036
imp 1037 82
imp 1038 82
all 1039
imp 1040 82
imp 1041 82
all 1042
imp 1043 82
imp 1017 1044
all 1045
imp 1046 82
imp 1013 1047
imp 1048 82
imp 1049 82
imp 803 1050
imp 1051 82
imp 1052 82
all 1053
imp 1054 82
imp 1055 82
all 1056
imp 1057 82
* 672 281
s 1059
= 7 1060
imp 1061 82
all 1062
imp 1063 82
* 1 1060
+ 1065 5
= 383 1066
imp 1067 82
all 1068
imp 1069 82
imp 1070 82
imp 1064 1071
imp 1072 82
= 17 52
imp 1074 82
imp 1073 1075
imp 1076 82
imp 1077 82
imp 1058 1078
imp 1079 82
imp 1080 82
all 1081
imp 1082 82
imp 1083 82
all 1084
imp 1085 82
imp 997 1086
all 1087
all 1088
all 1089
all 1090
* 672 566
s 1092
= 7 1093
imp 1094 82
all 1095
imp 1096 82
* 1 1093
+ 1098 5
= 586 1099
imp 1100 82
all 1101
imp 1102 82
imp 1103 82
imp 1097 1104
imp 1105 82
v n14
+ 1107 146
+ 837 17
+ 1109 242
= 1108 1110
imp 1111 82
all 1112
imp 1113 82
imp 1114 82
all 1115
imp 1116 82
imp 1117 872
imp 1118 82
imp 1119 82
all 1120
imp 1121 82
imp 190 1122
imp 1123 82
imp 836 1124
imp 1125 82
imp 1126 82
imp 1106 1127
imp 1128 82
imp 1129 82
all 1130
imp 1131 82
imp 1132 906
imp 1133 82
imp 1134 82
imp 769 1135
imp 1136 82
imp 1137 82
all 1138
imp 1139 82
imp 1140 82
all 1141
imp 1142 82
imp 957 1143
all 1144
imp 1145 82
imp 953 1146
imp 1147 82
imp 1148 82
imp 803 1149
imp 1150 82
imp 1151 82
all 1152
imp 1153 82
imp 1154 82
all 1155
imp 1156 82
* 672 1024
s 1158
= 7 1159
imp 1160 82
all 1161
imp 1162 82
* 1 1159
+ 1164 5
= 839 1165
imp 1166 82
all 1167
imp 1168 82
imp 1169 82
imp 1163 1170
imp 1171 82
v n16
+ 1173 146
v n15
+ 1175 17
+ 1176 242
= 1174 1177
imp 1178 82
all 1179
imp 1180 82
imp 1181 82
all 1182
imp 1183 82
imp 1184 872
imp 1185 82
imp 1186 82
all 1187
imp 1188 82
imp 190 1189
imp 1190 82
imp 836 1191
imp 1192 82
imp 1193 82
imp 1172 1194
imp 1195 82
imp 1196 82
all 1197
imp 1198 82
imp 1199 906
imp 1200 82
imp 1201 82
imp 769 1202
imp 1203 82
imp 1204 82
all 1205
imp 1206 82
imp 1207 82
all 1208
imp 1209 82
imp 1017 1210
all 1211
imp 1212 82
imp 1013 1213
imp 1214 82
imp 1215 82
imp 803 1216
imp 1217 82
imp 1218 82
all 1219
imp 1220 82
imp 1221 82
all 1222
imp 1223 82
* 674 383
s 1225
= 7 1226
imp 1227 82
all 1228
imp 1229 82
* 1 1226
+ 1231 5
= 402 1232
imp 1233 82
all 1234
imp 1235 82
imp 1236 82
imp 1230 1237
imp 1238 82
+ 1024 146
+ 586 17
+ 1241 242
= 1240 1242
imp 1243 82
all 1244
imp 1245 82
imp 1246 82
all 1247
imp 1248 82
imp 1249 872
imp 1250 82
imp 1251 82
all 1252
imp 1253 82
imp 190 1254
imp 1255 82
imp 836 1256
imp 1257 82
imp 1258 82
imp 1239 1259
imp 1260 82
imp 1261 82
all 1262
imp 1263 82
imp 1264 1075
imp 1265 82
imp 1266 82
imp 1224 1267
imp 1268 82
imp 1269 82
all 1270
imp 1271 82
imp 1272 82
all 1273
imp 1274 82
imp 1157 1275
all 1276
all 1277
all 1278
all 1279
all 1280
all 1281
* 166 125
s 1283
= 7 1284
imp 1285 82
all 1286
imp 1287 82
* 1 1284
+ 1289 5
= 281 1290
imp 1291 82
all 1292
imp 1293 82
imp 1294 82
imp 1288 1295
imp 1296 82
imp 1297 233
imp 698 1298
all 1299
all 1300
= 167 110
imp 1302 82
all 1303
imp 1304 82
imp 1305 1298
all 1306
all 1307
imp 1301 1308
all 1309
all 1310
all 1311
= 317 110
imp 1313 82
all 1314
imp 1315 82
imp 325 301
imp 1316 1317
all 1318
all 1319
all 1320
all 1321
= 167 383
imp 1323 82
all 1324
imp 1325 82
* 166 402
s 1327
= 7 1328
imp 1329 82
all 1330
imp 1331 82
* 1 1328
+ 1333 5
= 497 1334
imp 1335 82
all 1336
imp 1337 82
imp 1338 82
imp 1332 1339
imp 1340 82
imp 1341 233
imp 1326 1342
all 1343
all 1344
+ 674 1
= 1346 1000
imp 1347 82
all 1348
imp 1349 82
+ 1005 281
= 17 1351
imp 1352 82
all 1353
imp 1354 82
imp 1355 82
imp 1350 1356
imp 1357 82
imp 1358 1047
imp 1359 82
imp 1360 82
imp 803 1361
imp 1362 82
imp 1363 82
all 1364
imp 1365 82
imp 1366 82
all 1367
imp 1368 82
+ 1024 497
+ 1370 315
+ 566 586
+ 1372 317
= 1371 1373
imp 1374 82
all 1375
imp 1376 82
imp 1377 82
all 1378
imp 1379 82
v n18
+ 1381 146
v n17
+ 1383 17
+ 1384 242
= 1382 1385
imp 1386 82
all 1387
imp 1388 82
imp 1389 82
all 1390
imp 1391 82
imp 1392 872
imp 1393 82
imp 1394 82
all 1395
imp 1396 82
imp 190 1397
imp 1398 82
imp 836 1399
imp 1400 82
imp 1401 82
imp 1172 1402
imp 1403 82
imp 1404 82
all 1405
imp 1406 82
imp 1407 906
imp 1408 82
imp 1409 82
imp 769 1410
imp 1411 82
imp 1412 82
all 1413
imp 1414 82
imp 1415 82
all 1416
imp 1417 82
imp 1017 1418
all 1419
imp 1420 82
imp 1013 1421
imp 1422 82
imp 1423 82
imp 803 1424
imp 1425 82
imp 1426 82
all 1427
imp 1428 82
imp 1429 82
all 1430
imp 1431 82
= 804 1000
imp 1433 82
all 1434
imp 1435 82
+ 1005 110
= 17 1437
imp 1438 82
all 1439
imp 1440 82
imp 1441 82
imp 1436 1442
imp 1443 82
imp 1444 1213
imp 1445 82
imp 1446 82
imp 803 1447
imp 1448 82
imp 1449 82
all 1450
imp 1451 82
imp 1452 82
all 1453
imp 1454 82
imp 1455 102
imp 1432 1456
imp 1380 1457
imp 1369 1458
imp 1345 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
imp 1470 82
imp 664 1471
imp 1472 82
s 679
= 804 1474
imp 1475 82
all 1476
imp 1477 82
* 1 1474
+ 1479 110
= 17 1480
imp 1481 82
all 1482
imp 1483 82
imp 1484 82
imp 1478 1485
imp 1486 82
imp 1341 740
imp 1326 1488
all 1489
all 1490
imp 1491 82
imp 1487 1492
imp 1493 82
imp 1494 82
all 1495
imp 1496 82
imp 1497 82
all 1498
imp 1499 82
all 1500
all 1501
all 1502
all 1503
hyp
= 216 110
imp 1506 82
all 1507
imp 1508 82
= 52 125
imp 1510 82
all 1511
imp 1512 82
= 1 110
imp 226 1514
imp 1513 1515
all 1516
imp 1517 82
imp 1509 1518
imp 1519 82
+ 281 315
+ 0 317
= 1521 1522
imp 1523 82
all 1524
imp 1525 82
imp 1526 82
all 1527
imp 1528 82
imp 1529 82
= 215 0
imp 1531 399
+ 214 1
= 1533 215
imp 1534 82
all 1535
imp 1536 82
= 7 215
imp 1538 82
all 1539
imp 1540 82
* 215 17
+ 1542 1
= 1543 110
imp 1544 82
imp 1541 1545
imp 1546 82
imp 1547 82
all 1548
imp 1549 82
imp 1537 1550
imp 1551 82
imp 1532 1552
imp 1553 82
* 5 497
s 1555
+ 1556 1
s 166
* 1558 110
s 1559
= 1557 1560
imp 1561 82
all 1562
imp 1563 82
* 1 1560
+ 1565 1555
= 125 1566
imp 1567 82
all 1568
imp 1569 82
imp 1570 82
imp 1564 1571
imp 1572 82
imp 740 1573
imp 1326 1574
all 1575
all 1576
imp 1487 82
imp 1577 1578
imp 1579 82
imp 1580 82
imp 803 1581
imp 1582 82
imp 1583 82
all 1584
imp 1585 82
imp 1586 82
all 1587
imp 1588 82
+ 383 284
= 352 1590
imp 1591 82
all 1592
imp 1593 82
imp 1594 82
all 1595
imp 1596 82
imp 1597 82
all 1598
imp 1599 82
+ 214 317
= 326 1601
imp 1602 82
all 1603
imp 1604 82
imp 1605 82
all 1606
imp 1607 82
imp 1600 1608
imp 1608 1600
imp 1610 82
imp 1609 1611
imp 1612 82
imp 1589 1613
imp 1554 1614
imp 1530 1615
imp 1520 1616
all 1617
all 1618
all 1619
all 1620
= 216 125
imp 1622 82
all 1623
imp 1624 82
= 52 281
imp 1626 82
all 1627
imp 1628 82
= 1 125
imp 226 1630
imp 1629 1631
all 1632
imp 1633 82
imp 1625 1634
imp 1635 82
+ 383 282
+ 0 284
= 1637 1638
imp 1639 82
all 1640
imp 1641 82
imp 1642 82
all 1643
imp 1644 82
imp 1645 82
= 1533 125
imp 1647 82
all 1648
imp 1649 82
+ 214 17
= 1651 110
imp 1650 1652
= 126 214
imp 1654 82
all 1655
imp 1656 82
imp 1657 583
imp 1658 82
imp 1653 1659
imp 1660 82
= 1543 125
imp 1662 82
imp 1541 1663
imp 1664 82
imp 1665 82
all 1666
imp 1667 82
imp 1537 1668
imp 1669 82
imp 1532 1670
imp 1671 82
* 5 566
s 1673
+ 1674 1
= 1675 1560
imp 1676 82
all 1677
imp 1678 82
+ 1565 1673
= 125 1680
imp 1681 82
all 1682
imp 1683 82
imp 1684 82
imp 1679 1685
imp 1686 82
imp 740 1687
imp 1326 1688
all 1689
all 1690
imp 1691 1578
imp 1692 82
imp 1693 82
imp 803 1694
imp 1695 82
imp 1696 82
all 1697
imp 1698 82
imp 1699 82
all 1700
imp 1701 82
+ 17 282
= 1703 353
imp 1704 82
all 1705
imp 1706 82
imp 1707 82
all 1708
imp 1709 82
imp 1710 82
+ 214 284
= 1703 1712
imp 1713 82
all 1714
imp 1715 82
imp 1716 82
all 1717
imp 1718 82
imp 1711 1719
imp 1702 1720
imp 1672 1721
imp 1661 1722
imp 1646 1723
imp 1636 1724
all 1725
all 1726
all 1727
all 1728
all 1729
imp 1730 82
imp 1621 1731
imp 1732 82
imp 1733 82
imp 1504 1734
mp 1504 1505 1505
intro 1736
intro 1737
mp 1735 1505 1738
intro 1739
dne 1740
mp 1504 1505 1741
+ 497 281
+ 1743 567
+ 383 402
+ 1745 570
= 1744 1746
imp 1747 82
all 1748
imp 1749 82
imp 1750 82
all 1751
imp 1752 82
= 216 497
imp 1754 82
all 1755
imp 1756 82
= 52 566
imp 1758 82
all 1759
imp 1760 82
= 1 497
imp 226 1762
imp 1761 1763
all 1764
imp 1765 82
imp 1757 1766
imp 1767 82
= 402 0
imp 1769 583
imp 1769 82
+ 566 587
+ 497 17
+ 1773 589
= 1772 1774
imp 1775 82
all 1776
imp 1777 82
imp 1778 82
all 1779
imp 1780 82
= 570 5
imp 1782 82
all 1783
imp 1784 82
= 110 0
imp 1785 1786
imp 1785 82
* 1024 5
+ 351 1789
* 1024 1
+ 110 1791
= 1790 1792
imp 1793 82
all 1794
imp 1795 82
imp 1796 82
all 1797
imp 1798 82
imp 1799 82
all 1800
imp 1801 82
= 110 214
imp 1802 1803
imp 1802 82
= 110 215
imp 1805 1806
imp 1807 82
imp 1804 1808
imp 1809 82
imp 1788 1810
imp 1811 82
imp 1787 1812
imp 1813 82
imp 1814 82
imp 1781 1815
imp 1816 82
imp 1817 82
all 1818
imp 1819 82
imp 1771 1820
imp 1821 82
imp 1770 1822
imp 1823 82
imp 1769 189
+ 402 587
+ 383 17
+ 1827 589
= 1826 1828
imp 1829 82
all 1830
imp 1831 82
imp 1832 82
all 1833
imp 1834 82
imp 1785 399
imp 1802 417
imp 1805 420
imp 1838 82
imp 1837 1839
imp 1840 82
imp 1788 1841
imp 1842 82
imp 1836 1843
imp 1844 82
imp 1845 82
imp 1835 1846
imp 1847 82
imp 1848 82
all 1849
imp 1850 82
imp 1771 1851
imp 1852 82
imp 1825 1853
imp 1854 82
= 17 1
imp 1855 1856
imp 1824 1857
imp 1768 1858
imp 1753 1859
+ 566 383
+ 1861 587
+ 402 497
+ 1863 589
= 1862 1864
imp 1865 82
all 1866
imp 1867 82
imp 1868 82
all 1869
imp 1870 82
= 216 566
imp 1872 82
all 1873
imp 1874 82
= 52 586
imp 1876 82
all 1877
imp 1878 82
= 1 566
imp 226 1880
imp 1879 1881
all 1882
imp 1883 82
imp 1875 1884
imp 1885 82
= 497 0
imp 1887 399
imp 1887 82
+ 586 1789
+ 566 17
+ 1891 1791
= 1890 1892
imp 1893 82
all 1894
imp 1895 82
imp 1896 82
all 1897
imp 1898 82
= 589 5
imp 1900 82
all 1901
imp 1902 82
imp 1903 583
imp 1903 82
* 839 5
+ 351 1906
* 839 1
+ 110 1908
= 1907 1909
imp 1910 82
all 1911
imp 1912 82
imp 1913 82
all 1914
imp 1915 82
imp 1916 82
all 1917
imp 1918 82
imp 1919 601
imp 1919 82
imp 1921 604
imp 1922 82
imp 1920 1923
imp 1924 82
imp 1905 1925
imp 1926 82
imp 1904 1927
imp 1928 82
imp 1929 82
imp 1899 1930
imp 1931 82
imp 1932 82
all 1933
imp 1934 82
imp 1889 1935
imp 1936 82
imp 1888 1937
imp 1938 82
imp 1887 189
+ 497 1789
+ 569 1791
= 1941 1942
imp 1943 82
all 1944
imp 1945 82
imp 1946 82
all 1947
imp 1948 82
imp 1903 399
imp 1919 417
imp 1921 420
imp 1952 82
imp 1951 1953
imp 1954 82
imp 1905 1955
imp 1956 82
imp 1950 1957
imp 1958 82
imp 1959 82
imp 1949 1960
imp 1961 82
imp 1962 82
all 1963
imp 1964 82
imp 1889 1965
imp 1966 82
imp 1940 1967
imp 1968 82
imp 1969 102
imp 1939 1970
imp 1886 1971
imp 1871 1972
all 1973
+ 586 125
+ 1975 1789
+ 497 566
+ 1977 1791
= 1976 1978
imp 1979 82
all 1980
imp 1981 82
imp 1982 82
all 1983
imp 1984 82
= 216 586
imp 1986 82
all 1987
imp 1988 82
= 52 1024
imp 1990 82
all 1991
imp 1992 82
= 1 586
imp 226 1994
imp 1993 1995
all 1996
imp 1997 82
imp 1989 1998
imp 1999 82
= 566 0
imp 2001 399
imp 2001 82
+ 1024 1906
+ 1241 1908
= 2004 2005
imp 2006 82
all 2007
imp 2008 82
imp 2009 82
all 2010
imp 2011 82
= 1791 5
imp 2013 82
all 2014
imp 2015 82
imp 2016 583
imp 2016 82
* 837 5
+ 351 2019
* 837 1
+ 110 2021
= 2020 2022
imp 2023 82
all 2024
imp 2025 82
imp 2026 82
all 2027
imp 2028 82
imp 2029 82
all 2030
imp 2031 82
imp 2032 601
imp 2032 82
imp 2034 604
imp 2035 82
imp 2033 2036
imp 2037 82
imp 2018 2038
imp 2039 82
imp 2017 2040
imp 2041 82
imp 2042 82
imp 2012 2043
imp 2044 82
imp 2045 82
all 2046
imp 2047 82
imp 2003 2048
imp 2049 82
imp 2002 2050
imp 2051 82
imp 2001 189
+ 566 1906
+ 625 1908
= 2054 2055
imp 2056 82
all 2057
imp 2058 82
imp 2059 82
all 2060
imp 2061 82
imp 2016 399
imp 2032 417
imp 2034 420
imp 2065 82
imp 2064 2066
imp 2067 82
imp 2018 2068
imp 2069 82
imp 2063 2070
imp 2071 82
imp 2072 82
imp 2062 2073
imp 2074 82
imp 2075 82
all 2076
imp 2077 82
imp 2003 2078
imp 2079 82
imp 2053 2080
imp 2081 82
imp 2082 102
imp 2052 2083
imp 2000 2084
imp 1985 2085
all 2086
all 2087
+ 1024 125
+ 2089 1906
+ 281 586
+ 2091 1908
= 2090 2092
imp 2093 82
all 2094
imp 2095 82
imp 2096 82
all 2097
imp 2098 82
= 216 1024
imp 2100 82
all 2101
imp 2102 82
= 52 839
imp 2104 82
all 2105
imp 2106 82
= 1 1024
imp 226 2108
imp 2107 2109
all 2110
imp 2111 82
imp 2103 2112
imp 2113 82
= 586 0
imp 2115 399
imp 2115 82
+ 839 2019
+ 1024 17
+ 2119 2021
= 2118 2120
imp 2121 82
all 2122
imp 2123 82
imp 2124 82
all 2125
imp 2126 82
= 1908 5
imp 2128 82
all 2129
imp 2130 82
imp 2131 583
imp 2131 82
* 1107 5
+ 351 2134
* 1107 1
+ 110 2136
= 2135 2137
imp 2138 82
all 2139
imp 2140 82
imp 2141 82
all 2142
imp 2143 82
imp 2144 82
all 2145
imp 2146 82
imp 2147 601
imp 2147 82
imp 2149 604
imp 2150 82
imp 2148 2151
imp 2152 82
imp 2133 2153
imp 2154 82
imp 2132 2155
imp 2156 82
imp 2157 82
imp 2127 2158
imp 2159 82
imp 2160 82
all 2161
imp 2162 82
imp 2117 2163
imp 2164 82
imp 2116 2165
imp 2166 82
imp 2115 189
+ 383 2019
+ 625 2021
= 2169 2170
imp 2171 82
all 2172
imp 2173 82
imp 2174 82
all 2175
imp 2176 82
imp 2131 399
imp 2147 417
imp 2149 420
imp 2180 82
imp 2179 2181
imp 2182 82
imp 2133 2183
imp 2184 82
imp 2178 2185
imp 2186 82
imp 2187 82
imp 2177 2188
imp 2189 82
imp 2190 82
all 2191
imp 2192 82
imp 2117 2193
imp 2194 82
imp 2168 2195
imp 2196 82
imp 2197 102
imp 2167 2198
imp 2114 2199
imp 2099 2200
all 2201
all 2202
all 2203
+ 839 125
+ 2205 2019
+ 500 2021
= 2206 2207
imp 2208 82
all 2209
imp 2210 82
imp 2211 82
all 2212
imp 2213 82
= 216 839
imp 2215 82
all 2216
imp 2217 82
= 52 837
imp 2219 82
all 2220
imp 2221 82
= 1 839
imp 226 2223
imp 2222 2224
all 2225
imp 2226 82
imp 2218 2227
imp 2228 82
= 1024 0
imp 2230 399
imp 2230 82
+ 837 2134
+ 569 2136
= 2233 2234
imp 2235 82
all 2236
imp 2237 82
imp 2238 82
all 2239
imp 2240 82
= 2021 5
imp 2242 82
all 2243
imp 2244 82
imp 2245 583
imp 2245 82
* 1175 5
+ 351 2248
* 1175 1
+ 110 2250
= 2249 2251
imp 2252 82
all 2253
imp 2254 82
imp 2255 82
all 2256
imp 2257 82
imp 2258 82
all 2259
imp 2260 82
imp 2261 601
imp 2261 82
imp 2263 604
imp 2264 82
imp 2262 2265
imp 2266 82
imp 2247 2267
imp 2268 82
imp 2246 2269
imp 2270 82
imp 2271 82
imp 2241 2272
imp 2273 82
imp 2274 82
all 2275
imp 2276 82
imp 2232 2277
imp 2278 82
imp 2231 2279
imp 2280 82
imp 2230 189
+ 383 2134
+ 625 2136
= 2283 2284
imp 2285 82
all 2286
imp 2287 82
imp 2288 82
all 2289
imp 2290 82
imp 2245 399
imp 2261 417
imp 2263 420
imp 2294 82
imp 2293 2295
imp 2296 82
imp 2247 2297
imp 2298 82
imp 2292 2299
imp 2300 82
imp 2301 82
imp 2291 2302
imp 2303 82
imp 2304 82
all 2305
imp 2306 82
imp 2232 2307
imp 2308 82
imp 2282 2309
imp 2310 82
imp 2311 102
imp 2281 2312
imp 2229 2313
imp 2214 2314
all 2315
all 2316
all 2317
all 2318
+ 496 2134
+ 500 2136
= 2320 2321
imp 2322 82
all 2323
imp 2324 82
imp 2325 82
all 2326
imp 2327 82
= 216 837
imp 2329 82
all 2330
imp 2331 82
= 52 1107
imp 2333 82
all 2334
imp 2335 82
= 1 837
imp 226 2337
imp 2336 2338
all 2339
imp 2340 82
imp 2332 2341
imp 2342 82
= 839 0
imp 2344 399
imp 2344 82
+ 497 2248
+ 569 2250
= 2347 2348
imp 2349 82
all 2350
imp 2351 82
imp 2352 82
all 2353
imp 2354 82
= 2136 5
imp 2356 82
all 2357
imp 2358 82
imp 2359 583
imp 2359 82
* 1173 5
+ 351 2362
* 1173 1
+ 110 2364
= 2363 2365
imp 2366 82
all 2367
imp 2368 82
imp 2369 82
all 2370
imp 2371 82
imp 2372 82
all 2373
imp 2374 82
imp 2375 601
imp 2375 82
imp 2377 604
imp 2378 82
imp 2376 2379
imp 2380 82
imp 2361 2381
imp 2382 82
imp 2360 2383
imp 2384 82
imp 2385 82
imp 2355 2386
imp 2387 82
imp 2388 82
all 2389
imp 2390 82
imp 2346 2391
imp 2392 82
imp 2345 2393
imp 2394 82
imp 2344 189
+ 383 2248
+ 625 2250
= 2397 2398
imp 2399 82
all 2400
imp 2401 82
imp 2402 82
all 2403
imp 2404 82
imp 2359 399
imp 2375 417
imp 2377 420
imp 2408 82
imp 2407 2409
imp 2410 82
imp 2361 2411
imp 2412 82
imp 2406 2413
imp 2414 82
imp 2415 82
imp 2405 2416
imp 2417 82
imp 2418 82
all 2419
imp 2420 82
imp 2346 2421
imp 2422 82
imp 2396 2423
imp 2424 82
imp 2425 102
imp 2395 2426
imp 2343 2427
imp 2328 2428
all 2429
all 2430
all 2431
all 2432
all 2433
spec 663 383 1505
spec 2434 281 2435
spec 2319 125 2436
spec 2204 110 2437
spec 2088 17 2438
spec 1974 5 2439
spec 1860 1 2440
mp 509 2441 1505
mp 562 2442 1505
mp 622 2443 1505
mp 653 2444 1505
intro 2445
intro 2446
intro 2447
intro 2448
gen 2449
gen 2450
gen 2451
gen 2452
gen 2453
gen 2454
gen 2455
mp 664 1505 2456
= 566 1334
imp 2458 82
all 2459
imp 2460 82
imp 2461 82
imp 1332 2462
imp 2463 82
imp 2464 233
imp 1326 2465
all 2466
all 2467
= 839 1026
imp 2469 82
all 2470
imp 2471 82
imp 2472 82
imp 1023 2473
imp 2474 82
imp 2475 906
imp 2476 82
imp 2477 82
imp 769 2478
imp 2479 82
imp 2480 82
all 2481
imp 2482 82
imp 2483 82
all 2484
imp 2485 82
imp 1017 2486
all 2487
imp 2488 82
imp 1358 2489
imp 2490 82
imp 2491 82
imp 803 2492
imp 2493 82
imp 2494 82
all 2495
imp 2496 82
imp 2497 82
all 2498
imp 2499 82
+ 839 566
+ 2501 315
+ 586 1024
+ 2503 317
= 2502 2504
imp 2505 82
all 2506
imp 2507 82
imp 2508 82
all 2509
imp 2510 82
= 837 1165
imp 2512 82
all 2513
imp 2514 82
imp 2515 82
imp 1163 2516
imp 2517 82
v n19
+ 2519 146
+ 1381 17
+ 2521 242
= 2520 2522
imp 2523 82
all 2524
imp 2525 82
imp 2526 82
all 2527
imp 2528 82
imp 2529 872
imp 2530 82
imp 2531 82
all 2532
imp 2533 82
imp 190 2534
imp 2535 82
imp 836 2536
imp 2537 82
imp 2538 82
imp 2518 2539
imp 2540 82
imp 2541 82
all 2542
imp 2543 82
imp 2544 906
imp 2545 82
imp 2546 82
imp 769 2547
imp 2548 82
imp 2549 82
all 2550
imp 2551 82
imp 2552 82
all 2553
imp 2554 82
imp 1017 2555
all 2556
imp 2557 82
imp 1013 2558
imp 2559 82
imp 2560 82
imp 803 2561
imp 2562 82
imp 2563 82
all 2564
imp 2565 82
imp 2566 82
all 2567
imp 2568 82
+ 1383 146
+ 1173 17
+ 2571 242
= 2570 2572
imp 2573 82
all 2574
imp 2575 82
imp 2576 82
all 2577
imp 2578 82
imp 2579 872
imp 2580 82
imp 2581 82
all 2582
imp 2583 82
imp 190 2584
imp 2585 82
imp 836 2586
imp 2587 82
imp 2588 82
imp 2518 2589
imp 2590 82
imp 2591 82
all 2592
imp 2593 82
imp 2594 906
imp 2595 82
imp 2596 82
imp 769 2597
imp 2598 82
imp 2599 82
all 2600
imp 2601 82
imp 2602 82
all 2603
imp 2604 82
imp 1017 2605
all 2606
imp 2607 82
imp 1444 2608
imp 2609 82
imp 2610 82
imp 803 2611
imp 2612 82
imp 2613 82
all 2614
imp 2615 82
imp 2616 82
all 2617
imp 2618 82
imp 2619 102
imp 2569 2620
imp 2511 2621
imp 2500 2622
imp 2468 2623
all 2624
all 2625
all 2626
all 2627
+ 837 586
+ 2629 315
+ 1024 839
+ 2631 317
= 2630 2632
imp 2633 82
all 2634
imp 2635 82
imp 2636 82
all 2637
imp 2638 82
v n20
+ 2640 146
+ 2519 17
+ 2642 242
= 2641 2643
imp 2644 82
all 2645
imp 2646 82
imp 2647 82
all 2648
imp 2649 82
imp 2650 872
imp 2651 82
imp 2652 82
all 2653
imp 2654 82
imp 190 2655
imp 2656 82
imp 836 2657
imp 2658 82
imp 2659 82
imp 1172 2660
imp 2661 82
imp 2662 82
all 2663
imp 2664 82
imp 2665 906
imp 2666 82
imp 2667 82
imp 769 2668
imp 2669 82
imp 2670 82
all 2671
imp 2672 82
imp 2673 82
all 2674
imp 2675 82
imp 1017 2676
all 2677
imp 2678 82
imp 1013 2679
imp 2680 82
imp 2681 82
imp 803 2682
imp 2683 82
imp 2684 82
all 2685
imp 2686 82
imp 2687 82
all 2688
imp 2689 82
imp 1444 1421
imp 2691 82
imp 2692 82
imp 803 2693
imp 2694 82
imp 2695 82
all 2696
imp 2697 82
imp 2698 82
all 2699
imp 2700 82
imp 2701 102
imp 2690 2702
imp 2639 2703
imp 1369 2704
imp 1345 2705
all 2706
all 2707
all 2708
all 2709
all 2710
+ 1107 497
+ 2712 315
+ 839 837
+ 2714 317
= 2713 2715
imp 2716 82
all 2717
imp 2718 82
imp 2719 82
all 2720
imp 2721 82
v n21
+ 2723 146
+ 2640 17
+ 2725 242
= 2724 2726
imp 2727 82
all 2728
imp 2729 82
imp 2730 82
all 2731
imp 2732 82
imp 2733 872
imp 2734 82
imp 2735 82
all 2736
imp 2737 82
imp 190 2738
imp 2739 82
imp 836 2740
imp 2741 82
imp 2742 82
imp 1172 2743
imp 2744 82
imp 2745 82
all 2746
imp 2747 82
imp 2748 906
imp 2749 82
imp 2750 82
imp 769 2751
imp 2752 82
imp 2753 82
all 2754
imp 2755 82
imp 2756 82
all 2757
imp 2758 82
imp 1017 2759
all 2760
imp 2761 82
imp 1013 2762
imp 2763 82
imp 2764 82
imp 803 2765
imp 2766 82
imp 2767 82
all 2768
imp 2769 82
imp 2770 82
all 2771
imp 2772 82
= 2520 1177
imp 2774 82
all 2775
imp 2776 82
imp 2777 82
all 2778
imp 2779 82
imp 2780 872
imp 2781 82
imp 2782 82
all 2783
imp 2784 82
imp 190 2785
imp 2786 82
imp 836 2787
imp 2788 82
imp 2789 82
imp 1172 2790
imp 2791 82
imp 2792 82
all 2793
imp 2794 82
imp 2795 906
imp 2796 82
imp 2797 82
imp 769 2798
imp 2799 82
imp 2800 82
all 2801
imp 2802 82
imp 2803 82
all 2804
imp 2805 82
imp 1017 2806
all 2807
imp 2808 82
imp 1444 2809
imp 2810 82
imp 2811 82
imp 803 2812
imp 2813 82
imp 2814 82
all 2815
imp 2816 82
imp 2817 82
all 2818
imp 2819 82
imp 2820 102
imp 2773 2821
imp 2722 2822
imp 1369 2823
imp 1345 2824
all 2825
all 2826
all 2827
all 2828
all 2829
all 2830
+ 1175 497
+ 2832 315
+ 566 1107
+ 2834 317
= 2833 2835
imp 2836 82
all 2837
imp 2838 82
imp 2839 82
all 2840
imp 2841 82
v n22
+ 2843 146
+ 2723 17
+ 2845 242
= 2844 2846
imp 2847 82
all 2848
imp 2849 82
imp 2850 82
all 2851
imp 2852 82
imp 2853 872
imp 2854 82
imp 2855 82
all 2856
imp 2857 82
imp 190 2858
imp 2859 82
imp 836 2860
imp 2861 82
imp 2862 82
imp 1172 2863
imp 2864 82
imp 2865 82
all 2866
imp 2867 82
imp 2868 906
imp 2869 82
imp 2870 82
imp 769 2871
imp 2872 82
imp 2873 82
all 2874
imp 2875 82
imp 2876 82
all 2877
imp 2878 82
imp 1017 2879
all 2880
imp 2881 82
imp 1013 2882
imp 2883 82
imp 2884 82
imp 803 2885
imp 2886 82
imp 2887 82
all 2888
imp 2889 82
imp 2890 82
all 2891
imp 2892 82
imp 2893 1456
imp 2842 2894
imp 1369 2895
imp 1345 2896
all 2897
all 2898
all 2899
all 2900
all 2901
all 2902
all 2903
+ 1173 497
+ 2905 315
= 2906 1373
imp 2907 82
all 2908
imp 2909 82
imp 2910 82
all 2911
imp 2912 82
v n23
+ 2914 146
= 2915 1385
imp 2916 82
all 2917
imp 2918 82
imp 2919 82
all 2920
imp 2921 82
imp 2922 872
imp 2923 82
imp 2924 82
all 2925
imp 2926 82
imp 190 2927
imp 2928 82
imp 836 2929
imp 2930 82
imp 2931 82
imp 1172 2932
imp 2933 82
imp 2934 82
all 2935
imp 2936 82
imp 2937 906
imp 2938 82
imp 2939 82
imp 769 2940
imp 2941 82
imp 2942 82
all 2943
imp 2944 82
imp 2945 82
all 2946
imp 2947 82
imp 1017 2948
all 2949
imp 2950 82
imp 1013 2951
imp 2952 82
imp 2953 82
imp 803 2954
imp 2955 82
imp 2956 82
all 2957
imp 2958 82
imp 2959 82
all 2960
imp 2961 82
imp 2962 1456
imp 2913 2963
imp 1369 2964
imp 1345 2965
all 2966
all 2967
all 2968
all 2969
all 2970
all 2971
all 2972
all 2973
spec 1469 281 1505
spec 2974 125 2975
spec 2904 110 2976
spec 2831 17 2977
spec 2711 5 2978
spec 2628 1 2979
gen 2980
gen 2981
gen 2982
gen 2983
gen 2984
gen 2985
mp 1470 2457 2986
intro 2987
mp 1473 1742 2988
intro 2989
intro 2990
intro 2991
= 167 998
imp 2993 82
all 2994
imp 2995 82
imp 2996 1342
all 2997
all 2998
s 998
* 3000 5
s 3001
= 1346 3002
imp 3003 82
all 3004
imp 3005 82
* 1 3002
+ 3007 281
= 17 3008
imp 3009 82
all 3010
imp 3011 82
imp 3012 82
imp 3006 3013
imp 3014 82
s 402
= 7 3016
imp 3017 82
all 3018
imp 3019 82
imp 3020 1044
all 3021
imp 3022 82
imp 3015 3023
imp 3024 82
imp 3025 82
imp 803 3026
imp 3027 82
imp 3028 82
all 3029
imp 3030 82
imp 3031 82
all 3032
imp 3033 82
= 673 3002
imp 3035 82
all 3036
imp 3037 82
+ 3007 125
= 17 3039
imp 3040 82
all 3041
imp 3042 82
imp 3043 82
imp 3038 3044
imp 3045 82
imp 3020 1418
all 3047
imp 3048 82
imp 3046 3049
imp 3050 82
imp 3051 82
imp 803 3052
imp 3053 82
imp 3054 82
all 3055
imp 3056 82
imp 3057 82
all 3058
imp 3059 82
= 804 3002
imp 3061 82
all 3062
imp 3063 82
+ 3007 110
= 17 3065
imp 3066 82
all 3067
imp 3068 82
imp 3069 82
imp 3064 3070
imp 3071 82
imp 3020 1210
all 3073
imp 3074 82
imp 3072 3075
imp 3076 82
imp 3077 82
imp 803 3078
imp 3079 82
imp 3080 82
all 3081
imp 3082 82
imp 3083 82
all 3084
imp 3085 82
imp 3086 102
imp 3060 3087
imp 1380 3088
imp 3034 3089
imp 2999 3090
all 3091
all 3092
all 3093
imp 1463 3094
all 3095
= 167 0
imp 3097 82
all 3098
imp 3099 82
* 166 383
s 3101
= 7 3102
imp 3103 82
all 3104
imp 3105 82
* 1 3102
+ 3107 5
= 402 3108
imp 3109 82
all 3110
imp 3111 82
imp 3112 82
imp 3106 3113
imp 3114 82
imp 3115 233
imp 3100 3116
all 3117
all 3118
= 1346 790
imp 3120 82
all 3121
imp 3122 82
+ 795 281
= 17 3124
imp 3125 82
all 3126
imp 3127 82
imp 3128 82
imp 3123 3129
imp 3130 82
* 694 566
s 3132
= 7 3133
imp 3134 82
all 3135
imp 3136 82
* 1 3133
+ 3138 5
= 586 3139
imp 3140 82
all 3141
imp 3142 82
imp 3143 82
imp 3137 3144
imp 3145 82
imp 3146 906
imp 3147 82
imp 3148 82
imp 769 3149
imp 3150 82
imp 3151 82
all 3152
imp 3153 82
imp 3154 82
all 3155
imp 3156 82
imp 820 3157
all 3158
imp 3159 82
imp 3131 3160
imp 3161 82
imp 3162 82
imp 803 3163
imp 3164 82
imp 3165 82
all 3166
imp 3167 82
imp 3168 82
all 3169
imp 3170 82
+ 586 402
+ 3172 315
+ 1977 317
= 3173 3174
imp 3175 82
all 3176
imp 3177 82
imp 3178 82
all 3179
imp 3180 82
= 673 790
imp 3182 82
all 3183
imp 3184 82
+ 795 125
= 17 3186
imp 3187 82
all 3188
imp 3189 82
imp 3190 82
imp 3185 3191
imp 3192 82
* 672 586
s 3194
= 7 3195
imp 3196 82
all 3197
imp 3198 82
* 1 3195
+ 3200 5
= 1024 3201
imp 3202 82
all 3203
imp 3204 82
imp 3205 82
imp 3199 3206
imp 3207 82
imp 3208 2589
imp 3209 82
imp 3210 82
all 3211
imp 3212 82
imp 3213 906
imp 3214 82
imp 3215 82
imp 769 3216
imp 3217 82
imp 3218 82
all 3219
imp 3220 82
imp 3221 82
all 3222
imp 3223 82
imp 820 3224
all 3225
imp 3226 82
imp 3193 3227
imp 3228 82
imp 3229 82
imp 803 3230
imp 3231 82
imp 3232 82
all 3233
imp 3234 82
imp 3235 82
all 3236
imp 3237 82
+ 1175 146
+ 1107 17
+ 3240 242
= 3239 3241
imp 3242 82
all 3243
imp 3244 82
imp 3245 82
all 3246
imp 3247 82
imp 3248 872
imp 3249 82
imp 3250 82
all 3251
imp 3252 82
imp 190 3253
imp 3254 82
imp 836 3255
imp 3256 82
imp 3257 82
imp 3208 3258
imp 3259 82
imp 3260 82
all 3261
imp 3262 82
imp 3263 906
imp 3264 82
imp 3265 82
imp 769 3266
imp 3267 82
imp 3268 82
all 3269
imp 3270 82
imp 3271 82
all 3272
imp 3273 82
imp 820 3274
all 3275
imp 3276 82
imp 816 3277
imp 3278 82
imp 3279 82
imp 803 3280
imp 3281 82
imp 3282 82
all 3283
imp 3284 82
imp 3285 82
all 3286
imp 3287 82
imp 3288 102
imp 3238 3289
imp 3181 3290
imp 3171 3291
imp 3119 3292
all 3293
all 3294
all 3295
ind 1463
imp 820 1210
all 3298
imp 3299 82
imp 816 3300
imp 3301 82
imp 3302 82
imp 803 3303
imp 3304 82
imp 3305 82
all 3306
imp 3307 82
imp 3308 82
all 3309
imp 3310 82
imp 3311 225
= 837 828
imp 3313 82
all 3314
imp 3315 82
imp 3316 82
imp 826 3317
imp 3318 82
imp 3319 2589
imp 3320 82
imp 3321 82
all 3322
imp 3323 82
imp 3324 906
imp 3325 82
imp 3326 82
imp 769 3327
imp 3328 82
imp 3329 82
all 3330
imp 3331 82
imp 3332 82
all 3333
imp 3334 82
imp 820 3335
all 3336
imp 3337 82
imp 816 3338
imp 3339 82
imp 3340 82
imp 803 3341
imp 3342 82
imp 3343 82
all 3344
imp 3345 82
imp 3346 82
all 3347
imp 3348 82
imp 3349 225
all 3350
imp 835 1402
imp 3352 82
imp 3353 82
all 3354
imp 3355 82
imp 3356 906
imp 3357 82
imp 3358 82
imp 769 3359
imp 3360 82
imp 3361 82
all 3362
imp 3363 82
imp 3364 82
all 3365
imp 3366 82
imp 820 3367
all 3368
imp 3369 82
imp 816 3370
imp 3371 82
imp 3372 82
imp 803 3373
imp 3374 82
imp 3375 82
all 3376
imp 3377 82
imp 3378 82
all 3379
imp 3380 82
imp 3381 225
all 3382
all 3383
= 2520 841
imp 3385 82
all 3386
imp 3387 82
imp 3388 82
all 3389
imp 3390 82
imp 3391 872
imp 3392 82
imp 3393 82
all 3394
imp 3395 82
imp 190 3396
imp 3397 82
imp 836 3398
imp 3399 82
imp 3400 82
imp 835 3401
imp 3402 82
imp 3403 82
all 3404
imp 3405 82
imp 3406 906
imp 3407 82
imp 3408 82
imp 769 3409
imp 3410 82
imp 3411 82
all 3412
imp 3413 82
imp 3414 82
all 3415
imp 3416 82
imp 820 3417
all 3418
imp 3419 82
imp 816 3420
imp 3421 82
imp 3422 82
imp 803 3423
imp 3424 82
imp 3425 82
all 3426
imp 3427 82
imp 3428 82
all 3429
imp 3430 82
imp 3431 225
all 3432
all 3433
all 3434
spec 936 383 1505
spec 3435 281 3436
spec 3384 125 3437
spec 3351 110 3438
spec 3312 1 3439
mp 3288 3440 1505
refl 1
law 3442
subst 227 1 214 3441 3443
imp 820 1418
all 3445
imp 3446 82
imp 816 3447
imp 3448 82
imp 3449 82
imp 803 3450
imp 3451 82
imp 3452 82
all 3453
imp 3454 82
imp 3455 82
all 3456
imp 3457 82
imp 3458 225
imp 3319 2539
imp 3460 82
imp 3461 82
all 3462
imp 3463 82
imp 3464 906
imp 3465 82
imp 3466 82
imp 769 3467
imp 3468 82
imp 3469 82
all 3470
imp 3471 82
imp 3472 82
all 3473
imp 3474 82
imp 820 3475
all 3476
imp 3477 82
imp 816 3478
imp 3479 82
imp 3480 82
imp 803 3481
imp 3482 82
imp 3483 82
all 3484
imp 3485 82
imp 3486 82
all 3487
imp 3488 82
imp 3489 225
all 3490
imp 835 2660
imp 3492 82
imp 3493 82
all 3494
imp 3495 82
imp 3496 906
imp 3497 82
imp 3498 82
imp 769 3499
imp 3500 82
imp 3501 82
all 3502
imp 3503 82
imp 3504 82
all 3505
imp 3506 82
imp 820 3507
all 3508
imp 3509 82
imp 816 3510
imp 3511 82
imp 3512 82
imp 803 3513
imp 3514 82
imp 3515 82
all 3516
imp 3517 82
imp 3518 82
all 3519
imp 3520 82
imp 3521 225
all 3522
all 3523
= 2724 841
imp 3525 82
all 3526
imp 3527 82
imp 3528 82
all 3529
imp 3530 82
imp 3531 872
imp 3532 82
imp 3533 82
all 3534
imp 3535 82
imp 190 3536
imp 3537 82
imp 836 3538
imp 3539 82
imp 3540 82
imp 835 3541
imp 3542 82
imp 3543 82
all 3544
imp 3545 82
imp 3546 906
imp 3547 82
imp 3548 82
imp 769 3549
imp 3550 82
imp 3551 82
all 3552
imp 3553 82
imp 3554 82
all 3555
imp 3556 82
imp 820 3557
all 3558
imp 3559 82
imp 816 3560
imp 3561 82
imp 3562 82
imp 803 3563
imp 3564 82
imp 3565 82
all 3566
imp 3567 82
imp 3568 82
all 3569
imp 3570 82
imp 3571 225
all 3572
all 3573
all 3574
spec 936 497 1505
spec 3575 402 3576
spec 3524 125 3577
spec 3491 110 3578
spec 3459 5 3579
mp 3238 3580 1505
subst 1856 214 1 3444 3581
intro 3582
intro 3583
intro 3584
intro 3585
intro 3586
gen 3587
gen 3588
gen 3589
mp 3296 3297 3590
s 497
* 3592 5
s 3593
= 673 3594
imp 3595 82
all 3596
imp 3597 82
* 1 3594
+ 3599 125
= 17 3600
imp 3601 82
all 3602
imp 3603 82
imp 3604 82
imp 3598 3605
imp 3606 82
= 7 566
imp 3608 82
all 3609
imp 3610 82
* 694 839
s 3612
= 7 3613
imp 3614 82
all 3615
imp 3616 82
* 1 3613
+ 3618 5
= 837 3619
imp 3620 82
all 3621
imp 3622 82
imp 3623 82
imp 3617 3624
imp 3625 82
imp 3626 906
imp 3627 82
imp 3628 82
imp 769 3629
imp 3630 82
imp 3631 82
all 3632
imp 3633 82
imp 3634 82
all 3635
imp 3636 82
imp 3611 3637
all 3638
imp 3639 82
imp 3607 3640
imp 3641 82
imp 3642 82
imp 803 3643
imp 3644 82
imp 3645 82
all 3646
imp 3647 82
imp 3648 82
all 3649
imp 3650 82
* 998 402
s 3652
= 7 3653
imp 3654 82
all 3655
imp 3656 82
* 1 3653
+ 3658 5
= 497 3659
imp 3660 82
all 3661
imp 3662 82
imp 3663 82
imp 3657 3664
imp 3665 82
= 125 52
imp 3667 82
imp 3666 3668
imp 3669 82
imp 3670 82
imp 3651 3671
imp 3672 82
imp 3673 82
all 3674
imp 3675 82
imp 3676 82
all 3677
s 3016
* 3679 5
s 3680
= 804 3681
imp 3682 82
all 3683
imp 3684 82
* 1 3681
+ 3686 110
= 17 3687
imp 3688 82
all 3689
imp 3690 82
imp 3691 82
imp 3685 3692
imp 3693 82
= 7 3592
imp 3695 82
all 3696
imp 3697 82
* 694 1024
s 3699
= 7 3700
imp 3701 82
all 3702
imp 3703 82
* 1 3700
+ 3705 5
= 839 3706
imp 3707 82
all 3708
imp 3709 82
imp 3710 82
imp 3704 3711
imp 3712 82
imp 3713 906
imp 3714 82
imp 3715 82
imp 769 3716
imp 3717 82
imp 3718 82
all 3719
imp 3720 82
imp 3721 82
all 3722
imp 3723 82
imp 3698 3724
all 3725
imp 3726 82
imp 3694 3727
imp 3728 82
imp 3729 82
imp 803 3730
imp 3731 82
imp 3732 82
all 3733
imp 3734 82
imp 3735 82
all 3736
imp 3737 82
s 566
* 3739 5
s 3740
= 673 3741
imp 3742 82
all 3743
imp 3744 82
* 1 3741
+ 3746 125
= 17 3747
imp 3748 82
all 3749
imp 3750 82
imp 3751 82
imp 3745 3752
imp 3753 82
= 7 586
imp 3755 82
all 3756
imp 3757 82
* 694 837
s 3759
= 7 3760
imp 3761 82
all 3762
imp 3763 82
* 1 3760
+ 3765 5
= 1107 3766
imp 3767 82
all 3768
imp 3769 82
imp 3770 82
imp 3764 3771
imp 3772 82
imp 3773 906
imp 3774 82
imp 3775 82
imp 769 3776
imp 3777 82
imp 3778 82
all 3779
imp 3780 82
imp 3781 82
all 3782
imp 3783 82
imp 3758 3784
all 3785
imp 3786 82
imp 3754 3787
imp 3788 82
imp 3789 82
imp 803 3790
imp 3791 82
imp 3792 82
all 3793
imp 3794 82
imp 3795 82
all 3796
imp 3797 82
* 3016 497
s 3799
= 7 3800
imp 3801 82
all 3802
imp 3803 82
* 1 3800
+ 3805 5
= 566 3806
imp 3807 82
all 3808
imp 3809 82
imp 3810 82
imp 3804 3811
imp 3812 82
imp 3813 1075
imp 3814 82
imp 3815 82
imp 3798 3816
imp 3817 82
imp 3818 82
all 3819
imp 3820 82
imp 3821 82
all 3822
imp 3823 82
imp 3738 3824
imp 957 3637
all 3826
imp 3827 82
imp 953 3828
imp 3829 82
imp 3830 82
imp 803 3831
imp 3832 82
imp 3833 82
all 3834
imp 3835 82
imp 3836 82
all 3837
imp 3838 82
* 694 1107
s 3840
= 7 3841
imp 3842 82
all 3843
imp 3844 82
* 1 3841
+ 3846 5
= 1175 3847
imp 3848 82
all 3849
imp 3850 82
imp 3851 82
imp 3845 3852
imp 3853 82
imp 3854 906
imp 3855 82
imp 3856 82
imp 769 3857
imp 3858 82
imp 3859 82
all 3860
imp 3861 82
imp 3862 82
all 3863
imp 3864 82
imp 1017 3865
all 3866
imp 3867 82
imp 1013 3868
imp 3869 82
imp 3870 82
imp 803 3871
imp 3872 82
imp 3873 82
all 3874
imp 3875 82
imp 3876 82
all 3877
imp 3878 82
imp 1106 1075
imp 3880 82
imp 3881 82
imp 3879 3882
imp 3883 82
imp 3884 82
all 3885
imp 3886 82
imp 3887 82
all 3888
imp 3889 82
imp 3839 3890
all 3891
= 1107 965
imp 3893 82
all 3894
imp 3895 82
imp 3896 82
imp 963 3897
imp 3898 82
imp 3899 906
imp 3900 82
imp 3901 82
imp 769 3902
imp 3903 82
imp 3904 82
all 3905
imp 3906 82
imp 3907 82
all 3908
imp 3909 82
imp 957 3910
all 3911
imp 3912 82
imp 953 3913
imp 3914 82
imp 3915 82
imp 803 3916
imp 3917 82
imp 3918 82
all 3919
imp 3920 82
imp 3921 82
all 3922
imp 3923 82
= 1173 1026
imp 3925 82
all 3926
imp 3927 82
imp 3928 82
imp 1023 3929
imp 3930 82
imp 3931 906
imp 3932 82
imp 3933 82
imp 769 3934
imp 3935 82
imp 3936 82
all 3937
imp 3938 82
imp 3939 82
all 3940
imp 3941 82
imp 1017 3942
all 3943
imp 3944 82
imp 1013 3945
imp 3946 82
imp 3947 82
imp 803 3948
imp 3949 82
imp 3950 82
all 3951
imp 3952 82
imp 3953 82
all 3954
imp 3955 82
= 1024 1066
imp 3957 82
all 3958
imp 3959 82
imp 3960 82
imp 1064 3961
imp 3962 82
imp 3963 1075
imp 3964 82
imp 3965 82
imp 3956 3966
imp 3967 82
imp 3968 82
all 3969
imp 3970 82
imp 3971 82
all 3972
imp 3973 82
imp 3924 3974
all 3975
all 3976
spec 1090 281 1505
spec 3977 125 3978
spec 3892 110 3979
spec 3825 17 3980
mp 3034 3981 1505
= 110 17
s 586
* 3984 5
s 3985
= 673 3986
imp 3987 82
all 3988
imp 3989 82
* 1 3986
+ 3991 125
= 17 3992
imp 3993 82
all 3994
imp 3995 82
imp 3996 82
imp 3990 3997
imp 3998 82
= 7 1024
imp 4000 82
all 4001
imp 4002 82
* 672 1175
s 4004
= 7 4005
imp 4006 82
all 4007
imp 4008 82
* 1 4005
+ 4010 5
= 1173 4011
imp 4012 82
all 4013
imp 4014 82
imp 4015 82
imp 4009 4016
imp 4017 82
imp 4018 2863
imp 4019 82
imp 4020 82
all 4021
imp 4022 82
imp 4023 906
imp 4024 82
imp 4025 82
imp 769 4026
imp 4027 82
imp 4028 82
all 4029
imp 4030 82
imp 4031 82
all 4032
imp 4033 82
imp 4003 4034
all 4035
imp 4036 82
imp 3999 4037
imp 4038 82
imp 4039 82
imp 803 4040
imp 4041 82
imp 4042 82
all 4043
imp 4044 82
imp 4045 82
all 4046
imp 4047 82
* 3739 586
s 4049
= 7 4050
imp 4051 82
all 4052
imp 4053 82
* 1 4050
+ 4055 5
= 1024 4056
imp 4057 82
all 4058
imp 4059 82
imp 4060 82
imp 4054 4061
imp 4062 82
imp 4063 2589
imp 4064 82
imp 4065 82
all 4066
imp 4067 82
= 281 52
imp 4069 82
imp 4068 4070
imp 4071 82
imp 4072 82
imp 4048 4073
imp 4074 82
imp 4075 82
all 4076
imp 4077 82
imp 4078 82
all 4079
+ 998 1
s 3592
* 4082 5
s 4083
= 4081 4084
imp 4085 82
all 4086
imp 4087 82
* 1 4084
+ 4089 383
= 17 4090
imp 4091 82
all 4092
imp 4093 82
imp 4094 82
imp 4088 4095
imp 4096 82
= 7 3739
imp 4098 82
all 4099
imp 4100 82
* 672 837
s 4102
= 7 4103
imp 4104 82
all 4105
imp 4106 82
* 1 4103
+ 4108 5
= 1107 4109
imp 4110 82
all 4111
imp 4112 82
imp 4113 82
imp 4107 4114
imp 4115 82
imp 4116 2660
imp 4117 82
imp 4118 82
all 4119
imp 4120 82
imp 4121 906
imp 4122 82
imp 4123 82
imp 769 4124
imp 4125 82
imp 4126 82
all 4127
imp 4128 82
imp 4129 82
all 4130
imp 4131 82
imp 4101 4132
all 4133
imp 4134 82
imp 4097 4135
imp 4136 82
imp 4137 82
imp 803 4138
imp 4139 82
imp 4140 82
all 4141
imp 4142 82
imp 4143 82
all 4144
imp 4145 82
s 3739
* 4147 5
s 4148
= 804 4149
imp 4150 82
all 4151
imp 4152 82
* 1 4149
+ 4154 110
= 17 4155
imp 4156 82
all 4157
imp 4158 82
imp 4159 82
imp 4153 4160
imp 4161 82
= 7 3984
imp 4163 82
all 4164
imp 4165 82
* 672 1107
s 4167
= 7 4168
imp 4169 82
all 4170
imp 4171 82
* 1 4168
+ 4173 5
= 1175 4174
imp 4175 82
all 4176
imp 4177 82
imp 4178 82
imp 4172 4179
imp 4180 82
imp 4181 2743
imp 4182 82
imp 4183 82
all 4184
imp 4185 82
imp 4186 906
imp 4187 82
imp 4188 82
imp 769 4189
imp 4190 82
imp 4191 82
all 4192
imp 4193 82
imp 4194 82
all 4195
imp 4196 82
imp 4166 4197
all 4198
imp 4199 82
imp 4162 4200
imp 4201 82
imp 4202 82
imp 803 4203
imp 4204 82
imp 4205 82
all 4206
imp 4207 82
imp 4208 82
all 4209
imp 4210 82
s 1024
* 4212 5
s 4213
= 673 4214
imp 4215 82
all 4216
imp 4217 82
* 1 4214
+ 4219 125
= 17 4220
imp 4221 82
all 4222
imp 4223 82
imp 4224 82
imp 4218 4225
imp 4226 82
= 7 839
imp 4228 82
all 4229
imp 4230 82
* 672 1173
s 4232
= 7 4233
imp 4234 82
all 4235
imp 4236 82
* 1 4233
+ 4238 5
= 1383 4239
imp 4240 82
all 4241
imp 4242 82
imp 4243 82
imp 4237 4244
imp 4245 82
+ 2843 17
+ 4247 242
= 2915 4248
imp 4249 82
all 4250
imp 4251 82
imp 4252 82
all 4253
imp 4254 82
imp 4255 872
imp 4256 82
imp 4257 82
all 4258
imp 4259 82
imp 190 4260
imp 4261 82
imp 836 4262
imp 4263 82
imp 4264 82
imp 4246 4265
imp 4266 82
imp 4267 82
all 4268
imp 4269 82
imp 4270 906
imp 4271 82
imp 4272 82
imp 769 4273
imp 4274 82
imp 4275 82
all 4276
imp 4277 82
imp 4278 82
all 4279
imp 4280 82
imp 4231 4281
all 4282
imp 4283 82
imp 4227 4284
imp 4285 82
imp 4286 82
imp 803 4287
imp 4288 82
imp 4289 82
all 4290
imp 4291 82
imp 4292 82
all 4293
imp 4294 82
* 3984 1024
s 4296
= 7 4297
imp 4298 82
all 4299
imp 4300 82
* 1 4297
+ 4302 5
= 839 4303
imp 4304 82
all 4305
imp 4306 82
imp 4307 82
imp 4301 4308
imp 4309 82
imp 4310 1402
imp 4311 82
imp 4312 82
all 4313
imp 4314 82
imp 4315 1075
imp 4316 82
imp 4317 82
imp 4295 4318
imp 4319 82
imp 4320 82
all 4321
imp 4322 82
imp 4323 82
all 4324
imp 4325 82
imp 4211 4326
imp 957 4034
all 4328
imp 4329 82
imp 953 4330
imp 4331 82
imp 4332 82
imp 803 4333
imp 4334 82
imp 4335 82
all 4336
imp 4337 82
imp 4338 82
all 4339
imp 4340 82
* 672 1383
s 4342
= 7 4343
imp 4344 82
all 4345
imp 4346 82
* 1 4343
+ 4348 5
= 1381 4349
imp 4350 82
all 4351
imp 4352 82
imp 4353 82
imp 4347 4354
imp 4355 82
v n24
+ 4357 146
+ 2914 17
+ 4359 242
= 4358 4360
imp 4361 82
all 4362
imp 4363 82
imp 4364 82
all 4365
imp 4366 82
imp 4367 872
imp 4368 82
imp 4369 82
all 4370
imp 4371 82
imp 190 4372
imp 4373 82
imp 836 4374
imp 4375 82
imp 4376 82
imp 4356 4377
imp 4378 82
imp 4379 82
all 4380
imp 4381 82
imp 4382 906
imp 4383 82
imp 4384 82
imp 769 4385
imp 4386 82
imp 4387 82
all 4388
imp 4389 82
imp 4390 82
all 4391
imp 4392 82
imp 1017 4393
all 4394
imp 4395 82
imp 1013 4396
imp 4397 82
imp 4398 82
imp 803 4399
imp 4400 82
imp 4401 82
all 4402
imp 4403 82
imp 4404 82
all 4405
imp 4406 82
* 674 839
s 4408
= 7 4409
imp 4410 82
all 4411
imp 4412 82
* 1 4409
+ 4414 5
= 837 4415
imp 4416 82
all 4417
imp 4418 82
imp 4419 82
imp 4413 4420
imp 4421 82
imp 4422 2539
imp 4423 82
imp 4424 82
all 4425
imp 4426 82
imp 4427 1075
imp 4428 82
imp 4429 82
imp 4407 4430
imp 4431 82
imp 4432 82
all 4433
imp 4434 82
imp 4435 82
all 4436
imp 4437 82
imp 4341 4438
all 4439
= 1383 1099
imp 4441 82
all 4442
imp 4443 82
imp 4444 82
imp 1097 4445
imp 4446 82
imp 4447 4265
imp 4448 82
imp 4449 82
all 4450
imp 4451 82
imp 4452 906
imp 4453 82
imp 4454 82
imp 769 4455
imp 4456 82
imp 4457 82
all 4458
imp 4459 82
imp 4460 82
all 4461
imp 4462 82
imp 957 4463
all 4464
imp 4465 82
imp 953 4466
imp 4467 82
imp 4468 82
imp 803 4469
imp 4470 82
imp 4471 82
all 4472
imp 4473 82
imp 4474 82
all 4475
imp 4476 82
= 2519 1165
imp 4478 82
all 4479
imp 4480 82
imp 4481 82
imp 1163 4482
imp 4483 82
v n25
+ 4485 146
+ 4357 17
+ 4487 242
= 4486 4488
imp 4489 82
all 4490
imp 4491 82
imp 4492 82
all 4493
imp 4494 82
imp 4495 872
imp 4496 82
imp 4497 82
all 4498
imp 4499 82
imp 190 4500
imp 4501 82
imp 836 4502
imp 4503 82
imp 4504 82
imp 4484 4505
imp 4506 82
imp 4507 82
all 4508
imp 4509 82
imp 4510 906
imp 4511 82
imp 4512 82
imp 769 4513
imp 4514 82
imp 4515 82
all 4516
imp 4517 82
imp 4518 82
all 4519
imp 4520 82
imp 1017 4521
all 4522
imp 4523 82
imp 1013 4524
imp 4525 82
imp 4526 82
imp 803 4527
imp 4528 82
imp 4529 82
all 4530
imp 4531 82
imp 4532 82
all 4533
imp 4534 82
= 1107 1232
imp 4536 82
all 4537
imp 4538 82
imp 4539 82
imp 1230 4540
imp 4541 82
imp 4542 2660
imp 4543 82
imp 4544 82
all 4545
imp 4546 82
imp 4547 1075
imp 4548 82
imp 4549 82
imp 4535 4550
imp 4551 82
imp 4552 82
all 4553
imp 4554 82
imp 4555 82
all 4556
imp 4557 82
imp 4477 4558
all 4559
all 4560
imp 1106 4377
imp 4562 82
imp 4563 82
all 4564
imp 4565 82
imp 4566 906
imp 4567 82
imp 4568 82
imp 769 4569
imp 4570 82
imp 4571 82
all 4572
imp 4573 82
imp 4574 82
all 4575
imp 4576 82
imp 957 4577
all 4578
imp 4579 82
imp 953 4580
imp 4581 82
imp 4582 82
imp 803 4583
imp 4584 82
imp 4585 82
all 4586
imp 4587 82
imp 4588 82
all 4589
imp 4590 82
v n26
+ 4592 146
+ 4485 17
+ 4594 242
= 4593 4595
imp 4596 82
all 4597
imp 4598 82
imp 4599 82
all 4600
imp 4601 82
imp 4602 872
imp 4603 82
imp 4604 82
all 4605
imp 4606 82
imp 190 4607
imp 4608 82
imp 836 4609
imp 4610 82
imp 4611 82
imp 1172 4612
imp 4613 82
imp 4614 82
all 4615
imp 4616 82
imp 4617 906
imp 4618 82
imp 4619 82
imp 769 4620
imp 4621 82
imp 4622 82
all 4623
imp 4624 82
imp 4625 82
all 4626
imp 4627 82
imp 1017 4628
all 4629
imp 4630 82
imp 1013 4631
imp 4632 82
imp 4633 82
imp 803 4634
imp 4635 82
imp 4636 82
all 4637
imp 4638 82
imp 4639 82
all 4640
imp 4641 82
imp 1239 2743
imp 4643 82
imp 4644 82
all 4645
imp 4646 82
imp 4647 1075
imp 4648 82
imp 4649 82
imp 4642 4650
imp 4651 82
imp 4652 82
all 4653
imp 4654 82
imp 4655 82
all 4656
imp 4657 82
imp 4591 4658
all 4659
all 4660
all 4661
= 4486 1110
imp 4663 82
all 4664
imp 4665 82
imp 4666 82
all 4667
imp 4668 82
imp 4669 872
imp 4670 82
imp 4671 82
all 4672
imp 4673 82
imp 190 4674
imp 4675 82
imp 836 4676
imp 4677 82
imp 4678 82
imp 1106 4679
imp 4680 82
imp 4681 82
all 4682
imp 4683 82
imp 4684 906
imp 4685 82
imp 4686 82
imp 769 4687
imp 4688 82
imp 4689 82
all 4690
imp 4691 82
imp 4692 82
all 4693
imp 4694 82
imp 957 4695
all 4696
imp 4697 82
imp 953 4698
imp 4699 82
imp 4700 82
imp 803 4701
imp 4702 82
imp 4703 82
all 4704
imp 4705 82
imp 4706 82
all 4707
imp 4708 82
v n27
+ 4710 146
= 4711 1177
imp 4712 82
all 4713
imp 4714 82
imp 4715 82
all 4716
imp 4717 82
imp 4718 872
imp 4719 82
imp 4720 82
all 4721
imp 4722 82
imp 190 4723
imp 4724 82
imp 836 4725
imp 4726 82
imp 4727 82
imp 1172 4728
imp 4729 82
imp 4730 82
all 4731
imp 4732 82
imp 4733 906
imp 4734 82
imp 4735 82
imp 769 4736
imp 4737 82
imp 4738 82
all 4739
imp 4740 82
imp 4741 82
all 4742
imp 4743 82
imp 1017 4744
all 4745
imp 4746 82
imp 1013 4747
imp 4748 82
imp 4749 82
imp 803 4750
imp 4751 82
imp 4752 82
all 4753
imp 4754 82
imp 4755 82
all 4756
imp 4757 82
= 2844 1242
imp 4759 82
all 4760
imp 4761 82
imp 4762 82
all 4763
imp 4764 82
imp 4765 872
imp 4766 82
imp 4767 82
all 4768
imp 4769 82
imp 190 4770
imp 4771 82
imp 836 4772
imp 4773 82
imp 4774 82
imp 1239 4775
imp 4776 82
imp 4777 82
all 4778
imp 4779 82
imp 4780 1075
imp 4781 82
imp 4782 82
imp 4758 4783
imp 4784 82
imp 4785 82
all 4786
imp 4787 82
imp 4788 82
all 4789
imp 4790 82
imp 4709 4791
all 4792
all 4793
all 4794
all 4795
spec 1281 1024 1505
spec 4796 586 4797
spec 4662 402 4798
spec 4561 383 4799
spec 4440 281 4800
spec 4327 110 4801
mp 4146 4802 1505
= 125 110
= 281 125
s 839
* 4806 5
s 4807
= 673 4808
imp 4809 82
all 4810
imp 4811 82
* 1 4808
+ 4813 125
= 17 4814
imp 4815 82
all 4816
imp 4817 82
imp 4818 82
imp 4812 4819
imp 4820 82
= 7 837
imp 4822 82
all 4823
imp 4824 82
imp 4356 2863
imp 4826 82
imp 4827 82
all 4828
imp 4829 82
imp 4830 906
imp 4831 82
imp 4832 82
imp 769 4833
imp 4834 82
imp 4835 82
all 4836
imp 4837 82
imp 4838 82
all 4839
imp 4840 82
imp 4825 4841
all 4842
imp 4843 82
imp 4821 4844
imp 4845 82
imp 4846 82
imp 803 4847
imp 4848 82
imp 4849 82
all 4850
imp 4851 82
imp 4852 82
all 4853
imp 4854 82
* 4212 839
s 4856
= 7 4857
imp 4858 82
all 4859
imp 4860 82
* 1 4857
+ 4862 5
= 837 4863
imp 4864 82
all 4865
imp 4866 82
imp 4867 82
imp 4861 4868
imp 4869 82
imp 4870 2589
imp 4871 82
imp 4872 82
all 4873
imp 4874 82
= 383 52
imp 4876 82
imp 4875 4877
imp 4878 82
imp 4879 82
imp 4855 4880
imp 4881 82
imp 4882 82
all 4883
imp 4884 82
imp 4885 82
all 4886
+ 3016 1
s 3984
* 4889 5
s 4890
= 4888 4891
imp 4892 82
all 4893
imp 4894 82
* 1 4891
+ 4896 402
= 17 4897
imp 4898 82
all 4899
imp 4900 82
imp 4901 82
imp 4895 4902
imp 4903 82
= 7 4212
imp 4905 82
all 4906
imp 4907 82
imp 4018 2660
imp 4909 82
imp 4910 82
all 4911
imp 4912 82
imp 4913 906
imp 4914 82
imp 4915 82
imp 769 4916
imp 4917 82
imp 4918 82
all 4919
imp 4920 82
imp 4921 82
all 4922
imp 4923 82
imp 4908 4924
all 4925
imp 4926 82
imp 4904 4927
imp 4928 82
imp 4929 82
imp 803 4930
imp 4931 82
imp 4932 82
all 4933
imp 4934 82
imp 4935 82
all 4936
imp 4937 82
s 4212
* 4939 5
s 4940
= 804 4941
imp 4942 82
all 4943
imp 4944 82
* 1 4941
+ 4946 110
= 17 4947
imp 4948 82
all 4949
imp 4950 82
imp 4951 82
imp 4945 4952
imp 4953 82
= 7 4806
imp 4955 82
all 4956
imp 4957 82
imp 4246 2743
imp 4959 82
imp 4960 82
all 4961
imp 4962 82
imp 4963 906
imp 4964 82
imp 4965 82
imp 769 4966
imp 4967 82
imp 4968 82
all 4969
imp 4970 82
imp 4971 82
all 4972
imp 4973 82
imp 4958 4974
all 4975
imp 4976 82
imp 4954 4977
imp 4978 82
imp 4979 82
imp 803 4980
imp 4981 82
imp 4982 82
all 4983
imp 4984 82
imp 4985 82
all 4986
imp 4987 82
s 837
* 4989 5
s 4990
= 673 4991
imp 4992 82
all 4993
imp 4994 82
* 1 4991
+ 4996 125
= 17 4997
imp 4998 82
all 4999
imp 5000 82
imp 5001 82
imp 4995 5002
imp 5003 82
= 7 1107
imp 5005 82
all 5006
imp 5007 82
* 672 1381
s 5009
= 7 5010
imp 5011 82
all 5012
imp 5013 82
* 1 5010
+ 5015 5
= 2519 5016
imp 5017 82
all 5018
imp 5019 82
imp 5020 82
imp 5014 5021
imp 5022 82
imp 5023 4265
imp 5024 82
imp 5025 82
all 5026
imp 5027 82
imp 5028 906
imp 5029 82
imp 5030 82
imp 769 5031
imp 5032 82
imp 5033 82
all 5034
imp 5035 82
imp 5036 82
all 5037
imp 5038 82
imp 5008 5039
all 5040
imp 5041 82
imp 5004 5042
imp 5043 82
imp 5044 82
imp 803 5045
imp 5046 82
imp 5047 82
all 5048
imp 5049 82
imp 5050 82
all 5051
imp 5052 82
* 4806 837
s 5054
= 7 5055
imp 5056 82
all 5057
imp 5058 82
* 1 5055
+ 5060 5
= 1107 5061
imp 5062 82
all 5063
imp 5064 82
imp 5065 82
imp 5059 5066
imp 5067 82
imp 5068 1402
imp 5069 82
imp 5070 82
all 5071
imp 5072 82
imp 5073 1075
imp 5074 82
imp 5075 82
imp 5053 5076
imp 5077 82
imp 5078 82
all 5079
imp 5080 82
imp 5081 82
all 5082
imp 5083 82
imp 4988 5084
imp 957 4841
all 5086
imp 5087 82
imp 953 5088
imp 5089 82
imp 5090 82
imp 803 5091
imp 5092 82
imp 5093 82
all 5094
imp 5095 82
imp 5096 82
all 5097
imp 5098 82
* 672 2519
s 5100
= 7 5101
imp 5102 82
all 5103
imp 5104 82
* 1 5101
+ 5106 5
= 2640 5107
imp 5108 82
all 5109
imp 5110 82
imp 5111 82
imp 5105 5112
imp 5113 82
imp 5114 4377
imp 5115 82
imp 5116 82
all 5117
imp 5118 82
imp 5119 906
imp 5120 82
imp 5121 82
imp 769 5122
imp 5123 82
imp 5124 82
all 5125
imp 5126 82
imp 5127 82
all 5128
imp 5129 82
imp 1017 5130
all 5131
imp 5132 82
imp 1013 5133
imp 5134 82
imp 5135 82
imp 803 5136
imp 5137 82
imp 5138 82
all 5139
imp 5140 82
imp 5141 82
all 5142
imp 5143 82
* 674 1107
s 5145
= 7 5146
imp 5147 82
all 5148
imp 5149 82
* 1 5146
+ 5151 5
= 1175 5152
imp 5153 82
all 5154
imp 5155 82
imp 5156 82
imp 5150 5157
imp 5158 82
imp 5159 2539
imp 5160 82
imp 5161 82
all 5162
imp 5163 82
imp 5164 1075
imp 5165 82
imp 5166 82
imp 5144 5167
imp 5168 82
imp 5169 82
all 5170
imp 5171 82
imp 5172 82
all 5173
imp 5174 82
imp 5099 5175
all 5176
= 2519 1099
imp 5178 82
all 5179
imp 5180 82
imp 5181 82
imp 1097 5182
imp 5183 82
imp 5184 4265
imp 5185 82
imp 5186 82
all 5187
imp 5188 82
imp 5189 906
imp 5190 82
imp 5191 82
imp 769 5192
imp 5193 82
imp 5194 82
all 5195
imp 5196 82
imp 5197 82
all 5198
imp 5199 82
imp 957 5200
all 5201
imp 5202 82
imp 953 5203
imp 5204 82
imp 5205 82
imp 803 5206
imp 5207 82
imp 5208 82
all 5209
imp 5210 82
imp 5211 82
all 5212
imp 5213 82
= 2723 1165
imp 5215 82
all 5216
imp 5217 82
imp 5218 82
imp 1163 5219
imp 5220 82
imp 5221 4505
imp 5222 82
imp 5223 82
all 5224
imp 5225 82
imp 5226 906
imp 5227 82
imp 5228 82
imp 769 5229
imp 5230 82
imp 5231 82
all 5232
imp 5233 82
imp 5234 82
all 5235
imp 5236 82
imp 1017 5237
all 5238
imp 5239 82
imp 1013 5240
imp 5241 82
imp 5242 82
imp 803 5243
imp 5244 82
imp 5245 82
all 5246
imp 5247 82
imp 5248 82
all 5249
imp 5250 82
= 1173 1232
imp 5252 82
all 5253
imp 5254 82
imp 5255 82
imp 1230 5256
imp 5257 82
imp 5258 2660
imp 5259 82
imp 5260 82
all 5261
imp 5262 82
imp 5263 1075
imp 5264 82
imp 5265 82
imp 5251 5266
imp 5267 82
imp 5268 82
all 5269
imp 5270 82
imp 5271 82
all 5272
imp 5273 82
imp 5214 5274
all 5275
all 5276
spec 4662 566 4798
spec 5277 497 5278
spec 5177 402 5279
spec 5085 125 5280
mp 4938 5281 1505
= 383 281
= 402 383
imp 189 1786
= 125 0
imp 277 5286
= 125 214
imp 861 5288
= 125 215
imp 863 5290
imp 5291 82
imp 5289 5292
imp 5293 82
imp 850 5294
imp 5295 82
imp 5287 5296
imp 5297 82
imp 5298 82
imp 2529 5299
imp 5300 82
imp 5301 82
all 5302
imp 5303 82
imp 190 5304
imp 5305 82
imp 5285 5306
imp 5307 82
imp 5308 82
imp 4870 5309
imp 5310 82
imp 5311 82
all 5312
= 497 402
imp 189 583
imp 277 1786
imp 861 1803
imp 863 1806
imp 5318 82
imp 5317 5319
imp 5320 82
imp 850 5321
imp 5322 82
imp 5316 5323
imp 5324 82
imp 5325 82
imp 1392 5326
imp 5327 82
imp 5328 82
all 5329
imp 5330 82
imp 190 5331
imp 5332 82
imp 5315 5333
imp 5334 82
imp 5335 82
imp 5068 5336
imp 5337 82
imp 5338 82
all 5339
= 566 497
imp 563 5286
+ 2640 567
+ 2642 570
= 5343 5344
imp 5345 82
all 5346
imp 5347 82
imp 5348 82
all 5349
imp 5350 82
= 281 0
imp 582 5352
= 281 214
imp 600 5354
= 281 215
imp 603 5356
imp 5357 82
imp 5355 5358
imp 5359 82
imp 585 5360
imp 5361 82
imp 5353 5362
imp 5363 82
imp 5364 82
imp 5351 5365
imp 5366 82
imp 5367 82
all 5368
imp 5369 82
imp 565 5370
imp 5371 82
imp 5342 5372
imp 5373 82
imp 563 583
+ 1381 567
+ 1384 570
= 5376 5377
imp 5378 82
all 5379
imp 5380 82
imp 5381 82
all 5382
imp 5383 82
imp 582 1786
imp 600 1803
imp 603 1806
imp 5387 82
imp 5386 5388
imp 5389 82
imp 585 5390
imp 5391 82
imp 5385 5392
imp 5393 82
imp 5394 82
imp 5384 5395
imp 5396 82
imp 5397 82
all 5398
imp 5399 82
imp 565 5400
imp 5401 82
imp 5375 5402
imp 5403 82
= 586 1
* 281 125
* 383 281
= 5407 1
* 110 17
refl 497
law 5410
subst 1880 497 5409 1505 5411
* 1 281
* 125 110
= 5413 5414
= 1 383
s 1107
* 5417 5
s 5418
= 4081 5419
imp 5420 82
all 5421
imp 5422 82
* 1 5419
+ 5424 383
= 17 5425
imp 5426 82
all 5427
imp 5428 82
imp 5429 82
imp 5423 5430
imp 5431 82
= 7 1175
imp 5433 82
all 5434
imp 5435 82
imp 5436 5130
all 5437
imp 5438 82
imp 5432 5439
imp 5440 82
imp 5441 82
imp 803 5442
imp 5443 82
imp 5444 82
all 5445
imp 5446 82
imp 5447 82
all 5448
imp 5449 82
+ 3592 1
= 5451 5419
imp 5452 82
all 5453
imp 5454 82
+ 5424 497
= 17 5456
imp 5457 82
all 5458
imp 5459 82
imp 5460 82
imp 5455 5461
imp 5462 82
imp 5114 4612
imp 5464 82
imp 5465 82
all 5466
imp 5467 82
imp 5468 906
imp 5469 82
imp 5470 82
imp 769 5471
imp 5472 82
imp 5473 82
all 5474
imp 5475 82
imp 5476 82
all 5477
imp 5478 82
imp 5436 5479
all 5480
imp 5481 82
imp 5463 5482
imp 5483 82
imp 5484 82
imp 803 5485
imp 5486 82
imp 5487 82
all 5488
imp 5489 82
imp 5490 82
all 5491
imp 5492 82
+ 2519 1173
+ 5494 567
+ 1383 1381
+ 5496 570
= 5495 5497
imp 5498 82
all 5499
imp 5500 82
imp 5501 82
all 5502
imp 5503 82
+ 3984 1
= 5505 5419
imp 5506 82
all 5507
imp 5508 82
+ 5424 586
= 17 5510
imp 5511 82
all 5512
imp 5513 82
imp 5514 82
imp 5509 5515
imp 5516 82
* 694 1381
s 5518
= 7 5519
imp 5520 82
all 5521
imp 5522 82
* 1 5519
+ 5524 5
= 2519 5525
imp 5526 82
all 5527
imp 5528 82
imp 5529 82
imp 5523 5530
imp 5531 82
imp 5532 906
imp 5533 82
imp 5534 82
imp 769 5535
imp 5536 82
imp 5537 82
all 5538
imp 5539 82
imp 5540 82
all 5541
imp 5542 82
imp 5436 5543
all 5544
imp 5545 82
imp 5517 5546
imp 5547 82
imp 5548 82
imp 803 5549
imp 5550 82
imp 5551 82
all 5552
imp 5553 82
imp 5554 82
all 5555
imp 5556 82
= 167 1107
imp 5558 82
all 5559
imp 5560 82
* 166 1175
s 5562
= 7 5563
imp 5564 82
all 5565
imp 5566 82
* 1 5563
+ 5568 5
= 1173 5569
imp 5570 82
all 5571
imp 5572 82
imp 5573 82
imp 5567 5574
imp 5575 82
imp 5576 233
imp 5561 5577
all 5578
all 5579
= 167 1175
imp 5581 82
all 5582
imp 5583 82
* 166 1173
s 5585
= 7 5586
imp 5587 82
all 5588
imp 5589 82
* 1 5586
+ 5591 5
= 1383 5592
imp 5593 82
all 5594
imp 5595 82
imp 5596 82
imp 5590 5597
imp 5598 82
imp 5599 233
imp 5584 5600
all 5601
all 5602
+ 4212 1
s 1175
* 5605 5
s 5606
= 5604 5607
imp 5608 82
all 5609
imp 5610 82
* 1 5607
+ 5612 1024
= 17 5613
imp 5614 82
all 5615
imp 5616 82
imp 5617 82
imp 5611 5618
imp 5619 82
= 7 1173
imp 5621 82
all 5622
imp 5623 82
* 694 2519
s 5625
= 7 5626
imp 5627 82
all 5628
imp 5629 82
* 1 5626
+ 5631 5
= 2640 5632
imp 5633 82
all 5634
imp 5635 82
imp 5636 82
imp 5630 5637
imp 5638 82
imp 5639 906
imp 5640 82
imp 5641 82
imp 769 5642
imp 5643 82
imp 5644 82
all 5645
imp 5646 82
imp 5647 82
all 5648
imp 5649 82
imp 5624 5650
all 5651
imp 5652 82
imp 5620 5653
imp 5654 82
imp 5655 82
imp 803 5656
imp 5657 82
imp 5658 82
all 5659
imp 5660 82
imp 5661 82
all 5662
imp 5663 82
+ 2640 1383
+ 5665 587
+ 1381 2519
+ 5667 589
= 5666 5668
imp 5669 82
all 5670
imp 5671 82
imp 5672 82
all 5673
imp 5674 82
+ 3739 1
= 5676 5607
imp 5677 82
all 5678
imp 5679 82
+ 5612 566
= 17 5681
imp 5682 82
all 5683
imp 5684 82
imp 5685 82
imp 5680 5686
imp 5687 82
* 672 2640
s 5689
= 7 5690
imp 5691 82
all 5692
imp 5693 82
* 1 5690
+ 5695 5
= 2723 5696
imp 5697 82
all 5698
imp 5699 82
imp 5700 82
imp 5694 5701
imp 5702 82
+ 4592 17
+ 5704 242
= 4711 5705
imp 5706 82
all 5707
imp 5708 82
imp 5709 82
all 5710
imp 5711 82
imp 5712 872
imp 5713 82
imp 5714 82
all 5715
imp 5716 82
imp 190 5717
imp 5718 82
imp 836 5719
imp 5720 82
imp 5721 82
imp 5703 5722
imp 5723 82
imp 5724 82
all 5725
imp 5726 82
imp 5727 906
imp 5728 82
imp 5729 82
imp 769 5730
imp 5731 82
imp 5732 82
all 5733
imp 5734 82
imp 5735 82
all 5736
imp 5737 82
imp 5624 5738
all 5739
imp 5740 82
imp 5688 5741
imp 5742 82
imp 5743 82
imp 803 5744
imp 5745 82
imp 5746 82
all 5747
imp 5748 82
imp 5749 82
all 5750
imp 5751 82
= 804 5607
imp 5753 82
all 5754
imp 5755 82
+ 5612 110
= 17 5757
imp 5758 82
all 5759
imp 5760 82
imp 5761 82
imp 5756 5762
imp 5763 82
imp 5703 4505
imp 5765 82
imp 5766 82
all 5767
imp 5768 82
imp 5769 906
imp 5770 82
imp 5771 82
imp 769 5772
imp 5773 82
imp 5774 82
all 5775
imp 5776 82
imp 5777 82
all 5778
imp 5779 82
imp 5624 5780
all 5781
imp 5782 82
imp 5764 5783
imp 5784 82
imp 5785 82
imp 803 5786
imp 5787 82
imp 5788 82
all 5789
imp 5790 82
imp 5791 82
all 5792
imp 5793 82
= 383 1
imp 5794 5795
imp 5752 5796
imp 5675 5797
imp 5664 5798
imp 5603 5799
= 167 1173
imp 5801 82
all 5802
imp 5803 82
* 166 1383
s 5805
= 7 5806
imp 5807 82
all 5808
imp 5809 82
* 1 5806
+ 5811 5
= 1381 5812
imp 5813 82
all 5814
imp 5815 82
imp 5816 82
imp 5810 5817
imp 5818 82
imp 5819 233
imp 5804 5820
all 5821
all 5822
+ 4806 1
s 1173
* 5825 5
s 5826
= 5824 5827
imp 5828 82
all 5829
imp 5830 82
* 1 5827
+ 5832 839
= 17 5833
imp 5834 82
all 5835
imp 5836 82
imp 5837 82
imp 5831 5838
imp 5839 82
= 7 1383
imp 5841 82
all 5842
imp 5843 82
* 694 2640
s 5845
= 7 5846
imp 5847 82
all 5848
imp 5849 82
* 1 5846
+ 5851 5
= 2723 5852
imp 5853 82
all 5854
imp 5855 82
imp 5856 82
imp 5850 5857
imp 5858 82
imp 5859 906
imp 5860 82
imp 5861 82
imp 769 5862
imp 5863 82
imp 5864 82
all 5865
imp 5866 82
imp 5867 82
all 5868
imp 5869 82
imp 5844 5870
all 5871
imp 5872 82
imp 5840 5873
imp 5874 82
imp 5875 82
imp 803 5876
imp 5877 82
imp 5878 82
all 5879
imp 5880 82
imp 5881 82
all 5882
imp 5883 82
+ 2723 1381
+ 5885 1789
+ 2519 2640
+ 5887 1791
= 5886 5888
imp 5889 82
all 5890
imp 5891 82
imp 5892 82
all 5893
imp 5894 82
= 673 5827
imp 5896 82
all 5897
imp 5898 82
+ 5832 125
= 17 5900
imp 5901 82
all 5902
imp 5903 82
imp 5904 82
imp 5899 5905
imp 5906 82
* 672 2723
s 5908
= 7 5909
imp 5910 82
all 5911
imp 5912 82
* 1 5909
+ 5914 5
= 2843 5915
imp 5916 82
all 5917
imp 5918 82
imp 5919 82
imp 5913 5920
imp 5921 82
v n28
+ 5923 146
+ 4710 17
+ 5925 242
= 5924 5926
imp 5927 82
all 5928
imp 5929 82
imp 5930 82
all 5931
imp 5932 82
imp 5933 872
imp 5934 82
imp 5935 82
all 5936
imp 5937 82
imp 190 5938
imp 5939 82
imp 836 5940
imp 5941 82
imp 5942 82
imp 5922 5943
imp 5944 82
imp 5945 82
all 5946
imp 5947 82
imp 5948 906
imp 5949 82
imp 5950 82
imp 769 5951
imp 5952 82
imp 5953 82
all 5954
imp 5955 82
imp 5956 82
all 5957
imp 5958 82
imp 5844 5959
all 5960
imp 5961 82
imp 5907 5962
imp 5963 82
imp 5964 82
imp 803 5965
imp 5966 82
imp 5967 82
all 5968
imp 5969 82
imp 5970 82
all 5971
imp 5972 82
= 804 5827
imp 5974 82
all 5975
imp 5976 82
+ 5832 110
= 17 5978
imp 5979 82
all 5980
imp 5981 82
imp 5982 82
imp 5977 5983
imp 5984 82
imp 5922 4612
imp 5986 82
imp 5987 82
all 5988
imp 5989 82
imp 5990 906
imp 5991 82
imp 5992 82
imp 769 5993
imp 5994 82
imp 5995 82
all 5996
imp 5997 82
imp 5998 82
all 5999
imp 6000 82
imp 5844 6001
all 6002
imp 6003 82
imp 5985 6004
imp 6005 82
imp 6006 82
imp 803 6007
imp 6008 82
imp 6009 82
all 6010
imp 6011 82
imp 6012 82
all 6013
imp 6014 82
imp 6015 102
imp 5973 6016
imp 5895 6017
imp 5884 6018
imp 5823 6019
all 6020
= 167 1383
imp 6022 82
all 6023
imp 6024 82
* 166 1381
s 6026
= 7 6027
imp 6028 82
all 6029
imp 6030 82
* 1 6027
+ 6032 5
= 2519 6033
imp 6034 82
all 6035
imp 6036 82
imp 6037 82
imp 6031 6038
imp 6039 82
imp 6040 233
imp 6025 6041
all 6042
all 6043
s 1383
* 6045 5
s 6046
= 1346 6047
imp 6048 82
all 6049
imp 6050 82
* 1 6047
+ 6052 281
= 17 6053
imp 6054 82
all 6055
imp 6056 82
imp 6057 82
imp 6051 6058
imp 6059 82
= 7 1381
imp 6061 82
all 6062
imp 6063 82
* 694 2723
s 6065
= 7 6066
imp 6067 82
all 6068
imp 6069 82
* 1 6066
+ 6071 5
= 2843 6072
imp 6073 82
all 6074
imp 6075 82
imp 6076 82
imp 6070 6077
imp 6078 82
imp 6079 906
imp 6080 82
imp 6081 82
imp 769 6082
imp 6083 82
imp 6084 82
all 6085
imp 6086 82
imp 6087 82
all 6088
imp 6089 82
imp 6064 6090
all 6091
imp 6092 82
imp 6060 6093
imp 6094 82
imp 6095 82
imp 803 6096
imp 6097 82
imp 6098 82
all 6099
imp 6100 82
imp 6101 82
all 6102
imp 6103 82
+ 2843 2519
+ 6105 315
+ 2640 2723
+ 6107 317
= 6106 6108
imp 6109 82
all 6110
imp 6111 82
imp 6112 82
all 6113
imp 6114 82
= 673 6047
imp 6116 82
all 6117
imp 6118 82
+ 6052 125
= 17 6120
imp 6121 82
all 6122
imp 6123 82
imp 6124 82
imp 6119 6125
imp 6126 82
* 672 2843
s 6128
= 7 6129
imp 6130 82
all 6131
imp 6132 82
* 1 6129
+ 6134 5
= 2914 6135
imp 6136 82
all 6137
imp 6138 82
imp 6139 82
imp 6133 6140
imp 6141 82
v n29
+ 6143 146
+ 5923 17
+ 6145 242
= 6144 6146
imp 6147 82
all 6148
imp 6149 82
imp 6150 82
all 6151
imp 6152 82
imp 6153 872
imp 6154 82
imp 6155 82
all 6156
imp 6157 82
imp 190 6158
imp 6159 82
imp 836 6160
imp 6161 82
imp 6162 82
imp 6142 6163
imp 6164 82
imp 6165 82
all 6166
imp 6167 82
imp 6168 906
imp 6169 82
imp 6170 82
imp 769 6171
imp 6172 82
imp 6173 82
all 6174
imp 6175 82
imp 6176 82
all 6177
imp 6178 82
imp 6064 6179
all 6180
imp 6181 82
imp 6127 6182
imp 6183 82
imp 6184 82
imp 803 6185
imp 6186 82
imp 6187 82
all 6188
imp 6189 82
imp 6190 82
all 6191
imp 6192 82
= 804 6047
imp 6194 82
all 6195
imp 6196 82
+ 6052 110
= 17 6198
imp 6199 82
all 6200
imp 6201 82
imp 6202 82
imp 6197 6203
imp 6204 82
imp 6142 5722
imp 6206 82
imp 6207 82
all 6208
imp 6209 82
imp 6210 906
imp 6211 82
imp 6212 82
imp 769 6213
imp 6214 82
imp 6215 82
all 6216
imp 6217 82
imp 6218 82
all 6219
imp 6220 82
imp 6064 6221
all 6222
imp 6223 82
imp 6205 6224
imp 6225 82
imp 6226 82
imp 803 6227
imp 6228 82
imp 6229 82
all 6230
imp 6231 82
imp 6232 82
all 6233
imp 6234 82
imp 6235 102
imp 6193 6236
imp 6115 6237
imp 6104 6238
imp 6044 6239
all 6240
all 6241
spec 6242 402 1505
spec 6021 281 6243
spec 5800 110 6244
= 167 5417
imp 6246 82
all 6247
imp 6248 82
imp 6249 5577
all 6250
all 6251
imp 698 5600
all 6253
all 6254
imp 1305 5600
all 6256
all 6257
imp 6255 6258
= 1381 1290
imp 6260 82
all 6261
imp 6262 82
imp 6263 82
imp 1288 6264
imp 6265 82
imp 6266 233
imp 698 6267
all 6268
all 6269
imp 1305 6267
all 6271
all 6272
imp 6270 6273
all 6274
spec 1311 837 1505
spec 6275 839 6276
spec 6259 1024 6277
mp 6252 6278 1505
mp 5580 6245 6279
mp 5557 6280 1505
+ 5494 1906
+ 5496 1908
= 6282 6283
imp 6284 82
all 6285
imp 6286 82
imp 6287 82
all 6288
imp 6289 82
= 501 1024
imp 6291 82
all 6292
imp 6293 82
= 570 839
imp 6295 82
all 6296
imp 6297 82
+ 5665 2019
+ 17 2021
= 6299 6300
imp 6301 82
all 6302
imp 6303 82
imp 6304 82
all 6305
imp 6306 82
+ 17 589
= 5666 6308
imp 6309 82
all 6310
imp 6311 82
imp 6312 82
all 6313
imp 6314 82
imp 6307 6315
imp 6298 6316
+ 1175 1173
= 589 837
imp 6319 82
all 6320
imp 6321 82
+ 110 2134
+ 17 2136
= 6323 6324
imp 6325 82
all 6326
imp 6327 82
imp 6328 82
all 6329
imp 6330 82
+ 110 1789
+ 17 1791
= 6332 6333
imp 6334 82
all 6335
imp 6336 82
imp 6337 82
all 6338
imp 6339 82
imp 6331 6340
imp 6322 6341
all 6342
+ 1383 1107
= 1791 110
imp 6345 82
all 6346
imp 6347 82
+ 110 1906
+ 17 1908
= 6349 6350
imp 6351 82
all 6352
imp 6353 82
imp 6354 82
all 6355
imp 6356 82
imp 325 6357
imp 6348 6358
all 6359
all 6360
spec 1321 402 1505
spec 6361 586 6362
spec 6343 6344 6363
spec 6317 6318 6364
* 402 383
refl 586
law 6367
subst 2108 586 6366 1505 6368
= 6366 6366
* 497 402
= 501 6371
imp 6372 82
spec 6373 383 1505
refl 6366
law 6375
mp 6370 6374 6376
intro 6377
subst 1785 6366 586 6369 6378
mp 6294 6365 6379
mp 6290 6380 1505
mp 5504 6281 6381
mp 5493 6382 1505
mp 5450 6383 1505
refl 281
law 6385
subst 5416 281 110 6384 6386
= 317 5414
= 1 281
+ 5494 498
+ 5496 501
= 6390 6391
imp 6392 82
all 6393
imp 6394 82
imp 6395 82
all 6396
imp 6397 82
+ 5665 567
+ 5667 570
= 6399 6400
imp 6401 82
all 6402
imp 6403 82
imp 6404 82
all 6405
imp 6406 82
imp 1769 5352
+ 2723 587
+ 2725 589
= 6409 6410
imp 6411 82
all 6412
imp 6413 82
imp 6414 82
all 6415
imp 6416 82
imp 1785 563
= 383 214
imp 1802 6419
= 383 215
imp 1805 6421
imp 6422 82
imp 6420 6423
imp 6424 82
imp 1788 6425
imp 6426 82
imp 6418 6427
imp 6428 82
imp 6429 82
imp 6417 6430
imp 6431 82
imp 6432 82
all 6433
imp 6434 82
imp 1771 6435
imp 6436 82
imp 6408 6437
imp 6438 82
+ 2519 587
+ 2521 589
= 6440 6441
imp 6442 82
all 6443
imp 6444 82
imp 6445 82
all 6446
imp 6447 82
imp 6448 1846
imp 6449 82
imp 6450 82
all 6451
imp 6452 82
imp 1771 6453
imp 6454 82
imp 1825 6455
imp 6456 82
= 281 1
imp 6457 6458
imp 6439 6459
imp 1768 6460
imp 6407 6461
+ 5885 587
+ 5887 589
= 6463 6464
imp 6465 82
all 6466
imp 6467 82
imp 6468 82
all 6469
imp 6470 82
+ 2843 1789
+ 2845 1791
= 6472 6473
imp 6474 82
all 6475
imp 6476 82
imp 6477 82
all 6478
imp 6479 82
imp 6480 1930
imp 6481 82
imp 6482 82
all 6483
imp 6484 82
imp 1889 6485
imp 6486 82
imp 1888 6487
imp 6488 82
+ 2640 1789
+ 2642 1791
= 6490 6491
imp 6492 82
all 6493
imp 6494 82
imp 6495 82
all 6496
imp 6497 82
imp 6498 1960
imp 6499 82
imp 6500 82
all 6501
imp 6502 82
imp 1889 6503
imp 6504 82
imp 1940 6505
imp 6506 82
imp 6507 102
imp 6489 6508
imp 1886 6509
imp 6471 6510
all 6511
+ 2843 125
+ 6513 1789
+ 6107 1791
= 6514 6515
imp 6516 82
all 6517
imp 6518 82
imp 6519 82
all 6520
imp 6521 82
+ 2914 1906
+ 4247 1908
= 6523 6524
imp 6525 82
all 6526
imp 6527 82
imp 6528 82
all 6529
imp 6530 82
imp 6531 2043
imp 6532 82
imp 6533 82
all 6534
imp 6535 82
imp 2003 6536
imp 6537 82
imp 2002 6538
imp 6539 82
+ 2723 1906
= 6541 2055
imp 6542 82
all 6543
imp 6544 82
imp 6545 82
all 6546
imp 6547 82
imp 6548 2073
imp 6549 82
imp 6550 82
all 6551
imp 6552 82
imp 2003 6553
imp 6554 82
imp 2053 6555
imp 6556 82
imp 6557 102
imp 6540 6558
imp 2000 6559
imp 6522 6560
all 6561
all 6562
+ 2914 125
+ 6564 1906
+ 281 2843
+ 6566 1908
= 6565 6567
imp 6568 82
all 6569
imp 6570 82
imp 6571 82
all 6572
imp 6573 82
+ 4357 2019
+ 4359 2021
= 6575 6576
imp 6577 82
all 6578
imp 6579 82
imp 6580 82
all 6581
imp 6582 82
imp 6583 2158
imp 6584 82
imp 6585 82
all 6586
imp 6587 82
imp 2117 6588
imp 6589 82
imp 2116 6590
imp 6591 82
imp 6592 2198
imp 2114 6593
imp 6574 6594
all 6595
all 6596
all 6597
+ 4357 125
+ 6599 2019
= 6600 2207
imp 6601 82
all 6602
imp 6603 82
imp 6604 82
all 6605
imp 6606 82
+ 4485 2134
= 6608 2234
imp 6609 82
all 6610
imp 6611 82
imp 6612 82
all 6613
imp 6614 82
imp 6615 2272
imp 6616 82
imp 6617 82
all 6618
imp 6619 82
imp 2232 6620
imp 6621 82
imp 2231 6622
imp 6623 82
imp 6624 2312
imp 2229 6625
imp 6607 6626
all 6627
all 6628
all 6629
all 6630
spec 2434 1383 2435
spec 6631 1173 6632
spec 6598 1175 6633
spec 6563 1107 6634
spec 6512 125 6635
spec 6462 17 6636
= 405 1024
imp 6638 82
all 6639
imp 6640 82
= 501 839
imp 6642 82
all 6643
imp 6644 82
+ 17 570
= 6399 6646
imp 6647 82
all 6648
imp 6649 82
imp 6650 82
all 6651
imp 6652 82
imp 6307 6653
imp 6645 6654
= 570 837
imp 6656 82
all 6657
imp 6658 82
+ 110 587
= 6660 6308
imp 6661 82
all 6662
imp 6663 82
imp 6664 82
all 6665
imp 6666 82
imp 6331 6667
imp 6659 6668
all 6669
= 589 110
imp 6671 82
all 6672
imp 6673 82
imp 325 6340
imp 6674 6675
all 6676
all 6677
spec 1321 383 1505
spec 6678 586 6679
spec 6670 6344 6680
spec 6655 6318 6681
* 383 402
= 6683 6366
= 405 6371
imp 6685 82
spec 6686 402 1505
= 1 6371
* 1 497
= 501 6689
spec 59 402 1505
spec 6690 383 6691
subst 6688 6366 6683 6692 6376
mp 6684 6687 6693
intro 6694
subst 582 6366 586 6369 6695
mp 6641 6682 6696
mp 6290 6697 1505
mp 6398 6637 6698
mp 562 6699 1505
mp 5374 6700 1505
mp 5404 6701 1505
refl 125
law 6703
subst 6389 125 17 6702 6704
refl 5409
law 6706
subst 6388 17 125 6705 6707
subst 5415 110 281 6387 6708
subst 5408 5409 497 5412 6709
subst 5405 5406 497 6710 1505
intro 6711
= 4888 5055
imp 6713 82
all 6714
imp 6715 82
+ 5060 402
= 1107 6717
imp 6718 82
all 6719
imp 6720 82
imp 6721 82
imp 6716 6722
imp 6723 82
* 4989 1107
s 6725
= 167 6726
imp 6727 82
all 6728
imp 6729 82
* 1 6726
+ 6731 17
= 1175 6732
imp 6733 82
all 6734
imp 6735 82
imp 6736 82
imp 6730 6737
imp 6738 82
= 7 6726
imp 6740 82
all 6741
imp 6742 82
+ 6731 5
= 1175 6744
imp 6745 82
all 6746
imp 6747 82
imp 6748 82
imp 6743 6749
imp 6750 82
imp 6751 102
imp 6739 6752
* 5417 1175
s 6754
= 167 6755
imp 6756 82
all 6757
imp 6758 82
* 1 6755
+ 6760 17
= 1173 6761
imp 6762 82
all 6763
imp 6764 82
imp 6765 82
imp 6759 6766
imp 6767 82
= 7 6755
imp 6769 82
all 6770
imp 6771 82
+ 6760 5
= 1173 6773
imp 6774 82
all 6775
imp 6776 82
imp 6777 82
imp 6772 6778
imp 6779 82
imp 6780 102
imp 6768 6781
all 6782
* 694 1173
s 6784
= 167 6785
imp 6786 82
all 6787
imp 6788 82
* 1 6785
+ 6790 17
= 1383 6791
imp 6792 82
all 6793
imp 6794 82
imp 6795 82
imp 6789 6796
imp 6797 82
= 7 6785
imp 6799 82
all 6800
imp 6801 82
+ 6790 5
= 1383 6803
imp 6804 82
all 6805
imp 6806 82
imp 6807 82
imp 6802 6808
imp 6809 82
imp 6810 102
imp 6798 6811
all 6812
all 6813
= 1381 762
imp 6815 82
all 6816
imp 6817 82
imp 6818 82
imp 760 6819
imp 6820 82
= 1381 774
imp 6822 82
all 6823
imp 6824 82
imp 6825 82
imp 773 6826
imp 6827 82
imp 6828 102
imp 6821 6829
all 6830
all 6831
all 6832
spec 787 837 1505
spec 6833 839 6834
spec 6814 1024 6835
spec 6783 1 6836
spec 6753 383 6837
mp 5068 6838 1505
mp 6724 6839 1505
subst 5308 1 383 6840 1505
mp 5404 6712 6841
intro 6842
imp 189 5352
imp 277 563
imp 861 6419
imp 863 6421
imp 6847 82
imp 6846 6848
imp 6849 82
imp 850 6850
imp 6851 82
imp 6845 6852
imp 6853 82
imp 6854 82
imp 2733 6855
imp 6856 82
imp 6857 82
all 6858
imp 6859 82
imp 190 6860
imp 6861 82
imp 6844 6862
imp 6863 82
= 167 5055
imp 6865 82
all 6866
imp 6867 82
+ 5060 17
= 1107 6869
imp 6870 82
all 6871
imp 6872 82
imp 6873 82
imp 6868 6874
imp 6875 82
= 804 6726
imp 6877 82
all 6878
imp 6879 82
+ 6731 110
= 1175 6881
imp 6882 82
all 6883
imp 6884 82
imp 6885 82
imp 6880 6886
imp 6887 82
imp 6751 1856
imp 6888 6889
spec 6783 5 6836
spec 6890 383 6891
mp 6876 6892 1505
mp 6724 6893 1505
subst 6864 5 383 6894 1505
mp 5374 6843 6895
intro 6896
mp 5335 1505 1505
intro 6898
intro 6899
mp 5337 1505 6900
intro 6901
dne 6902
mp 5335 6897 6903
intro 6904
mp 5068 1505 1505
intro 6906
intro 6907
mp 5337 1505 6908
intro 6909
dne 6910
mp 5068 6905 6911
intro 6912
mp 5338 6913 1505
mp 5341 1505 6914
intro 6915
gen 6916
mp 5340 1505 6917
intro 6918
dne 6919
intro 6920
mp 5308 1505 1505
intro 6922
intro 6923
mp 5310 1505 6924
intro 6925
dne 6926
mp 5308 6921 6927
intro 6928
mp 4870 1505 1505
intro 6930
intro 6931
mp 5310 1505 6932
intro 6933
dne 6934
mp 4870 6929 6935
intro 6936
mp 5311 6937 1505
mp 5314 1505 6938
intro 6939
gen 6940
mp 5313 1505 6941
intro 6942
dne 6943
intro 6944
mp 4876 1505 1505
intro 6946
intro 6947
mp 4878 1505 6948
intro 6949
dne 6950
mp 4876 6945 6951
intro 6952
mp 4875 1505 1505
intro 6954
intro 6955
mp 4878 1505 6956
intro 6957
dne 6958
mp 4875 6953 6959
intro 6960
mp 4879 1505 1505
intro 6962
intro 6963
mp 4881 1505 6964
intro 6965
dne 6966
mp 4879 6961 6967
intro 6968
mp 4855 1505 1505
intro 6970
intro 6971
mp 4881 1505 6972
intro 6973
dne 6974
mp 4855 6969 6975
intro 6976
mp 4882 6977 1505
mp 5284 1505 6978
intro 6979
gen 6980
mp 4884 1505 6981
intro 6982
dne 6983
mp 5283 1505 6984
intro 6985
gen 6986
mp 4887 5282 6987
intro 6988
dne 6989
intro 6990
mp 4069 1505 1505
intro 6992
intro 6993
mp 4071 1505 6994
intro 6995
dne 6996
mp 4069 6991 6997
intro 6998
mp 4068 1505 1505
intro 7000
intro 7001
mp 4071 1505 7002
intro 7003
dne 7004
mp 4068 6999 7005
intro 7006
mp 4072 1505 1505
intro 7008
intro 7009
mp 4074 1505 7010
intro 7011
dne 7012
mp 4072 7007 7013
intro 7014
mp 4048 1505 1505
intro 7016
intro 7017
mp 4074 1505 7018
intro 7019
dne 7020
mp 4048 7015 7021
intro 7022
mp 4075 7023 1505
mp 4805 1505 7024
intro 7025
gen 7026
mp 4077 1505 7027
intro 7028
dne 7029
mp 4804 1505 7030
intro 7031
gen 7032
mp 4080 4803 7033
intro 7034
dne 7035
intro 7036
= 4081 998
imp 7038 82
all 7039
imp 7040 82
= 4888 3016
imp 7042 82
all 7043
imp 7044 82
imp 3813 233
imp 7045 7046
= 167 3592
imp 7048 82
all 7049
imp 7050 82
* 166 566
s 7052
= 7 7053
imp 7054 82
all 7055
imp 7056 82
* 1 7053
+ 7058 5
= 586 7059
imp 7060 82
all 7061
imp 7062 82
imp 7063 82
imp 7057 7064
imp 7065 82
imp 7066 233
imp 7051 7067
all 7068
spec 7069 281 1505
spec 7047 1 7070
spec 90 674 1505
mp 7041 7071 7072
mp 3666 7073 1505
mp 233 7037 7074
intro 7075
mp 3667 1505 1505
intro 7077
intro 7078
mp 3669 1505 7079
intro 7080
dne 7081
mp 3667 7076 7082
intro 7083
mp 3666 1505 1505
intro 7085
intro 7086
mp 3669 1505 7087
intro 7088
dne 7089
mp 3666 7084 7090
intro 7091
mp 3670 1505 1505
intro 7093
intro 7094
mp 3672 1505 7095
intro 7096
dne 7097
mp 3670 7092 7098
intro 7099
mp 3651 1505 1505
intro 7101
intro 7102
mp 3672 1505 7103
intro 7104
dne 7105
mp 3651 7100 7106
intro 7107
mp 3673 7108 1505
mp 3983 1505 7109
intro 7110
gen 7111
mp 3675 1505 7112
intro 7113
dne 7114
mp 37 1505 7115
intro 7116
gen 7117
mp 3678 3982 7118
intro 7119
dne 7120
intro 7121
intro 7122
intro 7123
intro 7124
intro 7125
gen 7126
gen 7127
gen 7128
intro 7129
gen 7130
mp 3096 3591 7131
gen 7132
gen 7133
gen 7134
gen 7135
gen 7136
gen 7137
mp 1470 2992 7138
intro 7139
+ 125 384
+ 110 386
= 7141 7142
imp 7143 82
all 7144
imp 7145 82
imp 7146 82
all 7147
imp 7148 82
+ 281 403
+ 125 405
= 7150 7151
imp 7152 82
all 7153
imp 7154 82
imp 7155 82
all 7156
imp 7157 82
+ 383 498
+ 281 501
= 7159 7160
imp 7161 82
all 7162
imp 7163 82
imp 7164 82
all 7165
imp 7166 82
* 402 5409
+ 281 7168
= 7169 7151
imp 7170 82
all 7171
imp 7172 82
spec 7165 62 1505
* 383 62
+ 125 7175
* 383 63
+ 110 7177
= 7176 7178
spec 7171 63 1505
= 7169 1
* 383 17
* 7182 5
+ 125 7183
* 402 110
* 7185 17
+ 281 7186
= 7187 1
+ 281 7182
= 7189 1
= 7141 1
* 7182 1
+ 110 7192
* 7185 5
+ 125 7194
= 7195 1
* 17 383
* 1 7197
+ 7198 110
* 402 146
+ 125 7200
= 1 7201
= 7201 1
+ 110 7198
+ 1 125
= 126 7205
spec 15 110 1505
spec 7206 7198 7207
= 7201 126
= 7200 1
* 1 17
* 383 7211
* 5 110
* 402 7213
= 7214 1
* 1 7182
* 5 7185
= 7217 52
* 1 402
= 405 7219
spec 59 383 1505
spec 7220 17 7221
refl 7216
law 7223
subst 7218 7182 7197 7222 7224
* 1 383
* 7226 17
* 5 402
* 7228 1
* 5 405
= 7229 7230
spec 79 1 1505
spec 78 383 7232
spec 7231 17 7233
* 386 17
* 403 110
* 1 110
= 7236 7237
spec 7220 1 7221
refl 7235
law 7240
subst 7238 386 7226 7239 7241
= 1 7236
* 403 1
* 402 52
= 7244 7245
* 498 1
* 497 52
= 7247 7248
all 7249
spec 79 383 1505
spec 7250 1 7251
spec 7246 17 7252
subst 7243 7235 7212 7253 7241
subst 7215 7235 7227 7242 7254
subst 7215 7227 7216 7234 7255
subst 7215 7216 7198 7225 7256
= 7200 405
= 242 7237
spec 59 17 1505
spec 7259 1 7260
refl 7177
law 7262
subst 7258 63 7211 7261 7263
subst 7210 7212 7198 7257 7264
refl 7178
law 7266
subst 7209 7177 7198 7265 7267
subst 7203 7204 7199 7208 7268
subst 7202 7178 7199 7269 7267
= 7195 126
= 7194 1
* 7197 1
* 110 402
* 7274 5
= 7275 1
* 17 7226
* 110 7228
= 7278 1
* 7211 383
* 7213 1
* 5 242
= 7281 7282
spec 78 17 7232
spec 7283 383 7284
* 63 383
* 146 402
= 7287 7219
refl 7286
law 7289
subst 7288 63 7211 7261 7290
= 1 7287
* 146 1
* 110 52
= 7293 7294
* 315 1
* 125 52
= 7296 7297
all 7298
spec 79 17 1505
spec 7299 1 7300
spec 7295 383 7301
subst 7292 7286 7277 7302 7290
subst 7279 7286 7280 7291 7303
subst 7279 7280 7198 7285 7304
* 17 386
* 110 403
= 7307 242
refl 7306
law 7309
subst 7308 386 7226 7239 7310
* 7274 1
* 110 405
= 7312 7313
spec 7299 383 7300
spec 7314 1 7315
subst 7276 7306 7277 7311 7316
subst 7276 7277 7198 7305 7317
= 7194 57
refl 7192
law 7320
subst 7319 7182 7197 7222 7321
subst 7272 7273 7198 7318 7322
refl 7193
law 7324
subst 7271 7192 7198 7323 7325
subst 7196 7204 7199 7208 7326
subst 7196 7199 7178 7270 7327
+ 125 57
= 7141 7329
= 1 7185
refl 7182
law 7332
subst 7331 7182 281 1505 7333
refl 285
law 7335
subst 7330 281 7182 7334 7336
subst 7191 7193 7178 7328 7337
subst 7190 285 7178 7338 1505
+ 281 7211
= 7187 7340
refl 7184
law 7342
subst 7341 7182 281 1505 7343
subst 7188 283 7178 7339 7344
* 5 7197
+ 7346 125
= 1 7187
+ 125 7346
+ 281 1
+ 1 281
= 7350 7351
spec 15 125 1505
spec 7352 7346 7353
= 7187 7350
= 7186 1
* 7197 5
* 7274 17
= 7358 1
* 5 383
* 17 7360
* 17 402
* 110 7362
= 7363 1
* 5 17
* 7365 383
* 17 110
* 7367 1
* 17 242
= 7368 7369
all 7295
spec 79 5 1505
spec 7371 17 7372
spec 7370 383 7373
* 62 383
* 5409 402
= 7376 7219
spec 7259 5 7260
refl 7375
law 7379
subst 7377 62 7365 7378 7380
= 1 7376
* 5409 1
* 110 63
= 7383 7384
spec 7299 5 7300
spec 7385 383 7386
subst 7382 7375 7361 7387 7380
subst 7364 7375 7366 7381 7388
subst 7364 7366 7346 7374 7389
* 17 384
* 402 17
* 110 7392
= 7393 242
spec 7220 5 7221
refl 7391
law 7396
subst 7394 384 7360 7395 7397
spec 7314 5 7315
subst 7359 7391 7361 7398 7399
subst 7359 7361 7346 7390 7400
= 7186 7211
refl 7183
law 7403
subst 7402 7182 7197 7222 7404
subst 7356 7357 7346 7401 7405
subst 7355 7183 7346 7406 7343
subst 7188 7349 7347 7354 7407
subst 7348 7184 7347 7408 7343
= 7169 7350
= 7168 1
* 383 7365
* 402 7367
= 7413 1
* 5 7182
* 17 7185
= 7416 63
refl 7415
law 7418
subst 7417 7182 7197 7222 7419
* 7360 17
* 7362 1
* 17 405
= 7422 7423
spec 7371 383 7372
spec 7424 17 7425
* 384 17
* 7392 110
= 7428 7237
refl 7427
law 7430
subst 7429 384 7360 7395 7431
= 1 7428
* 7392 1
* 402 63
= 7434 7435
spec 7250 5 7251
spec 7436 17 7437
subst 7433 7427 7412 7438 7431
subst 7414 7427 7421 7432 7439
subst 7414 7421 7415 7426 7440
subst 7414 7415 7346 7420 7441
= 7168 405
refl 7175
law 7444
subst 7443 62 7365 7378 7445
subst 7411 7412 7346 7442 7446
refl 7176
law 7448
subst 7410 7175 7346 7447 7449
subst 7181 7349 7347 7354 7450
subst 7181 7347 7184 7409 7451
subst 7181 7184 7178 7345 7452
mp 7179 7180 7453
intro 7454
mp 7173 7174 7455
intro 7456
mp 7167 1505 7457
intro 7458
gen 7459
mp 288 1505 7460
intro 7461
dne 7462
mp 7158 1505 7463
intro 7464
gen 7465
mp 291 1505 7466
intro 7467
dne 7468
mp 7149 1505 7469
intro 7470
gen 7471
mp 1315 1505 7472
intro 7473
dne 7474
intro 7475
intro 7476
gen 7477
gen 7478
gen 7479
gen 7480
mp 1322 7140 7481
intro 7482
= 804 672
imp 7484 82
all 7485
imp 7486 82
* 694 281
s 7488
= 7 7489
imp 7490 82
all 7491
imp 7492 82
* 1 7489
+ 7494 5
= 383 7495
imp 7496 82
all 7497
imp 7498 82
imp 7499 82
imp 7493 7500
imp 7501 82
imp 7502 233
imp 7487 7503
= 167 674
imp 7505 82
all 7506
imp 7507 82
imp 7508 3116
all 7509
spec 7510 5 1505
spec 7504 1 7511
= 111 694
imp 7513 82
all 7514
imp 7515 82
= 804 125
imp 7517 82
all 7518
imp 7519 82
= 126 5
imp 7521 82
all 7522
imp 7523 82
= 804 5
imp 7525 82
all 7526
imp 7527 82
imp 7524 7528
imp 7520 7529
= 673 17
imp 7531 82
all 7532
imp 7533 82
= 673 5
imp 7535 82
all 7536
imp 7537 82
imp 106 7538
imp 7534 7539
all 7540
spec 123 6 1505
spec 7541 17 7542
spec 7530 166 7543
mp 1305 7544 1505
spec 100 17 1505
mp 7516 7545 7546
mp 698 7512 7547
mp 1297 7548 1505
intro 7549
intro 7550
gen 7551
gen 7552
intro 7553
gen 7554
gen 7555
gen 7556
mp 1312 7483 7557
intro 7558
* 3016 5
s 7560
= 673 7561
imp 7562 82
all 7563
imp 7564 82
* 1 7561
+ 7566 125
= 17 7567
imp 7568 82
all 7569
imp 7570 82
imp 7571 82
imp 7565 7572
imp 7573 82
= 7 497
imp 7575 82
all 7576
imp 7577 82
* 672 839
s 7579
= 7 7580
imp 7581 82
all 7582
imp 7583 82
* 1 7580
+ 7585 5
= 837 7586
imp 7587 82
all 7588
imp 7589 82
imp 7590 82
imp 7584 7591
imp 7592 82
imp 7593 2589
imp 7594 82
imp 7595 82
all 7596
imp 7597 82
imp 7598 906
imp 7599 82
imp 7600 82
imp 769 7601
imp 7602 82
imp 7603 82
all 7604
imp 7605 82
imp 7606 82
all 7607
imp 7608 82
imp 7578 7609
all 7610
imp 7611 82
imp 7574 7612
imp 7613 82
imp 7614 82
imp 803 7615
imp 7616 82
imp 7617 82
all 7618
imp 7619 82
imp 7620 82
all 7621
imp 7622 82
+ 839 146
+ 2119 242
= 7624 7625
imp 7626 82
all 7627
imp 7628 82
imp 7629 82
all 7630
imp 7631 82
imp 7632 872
imp 7633 82
imp 7634 82
all 7635
imp 7636 82
imp 190 7637
imp 7638 82
imp 836 7639
imp 7640 82
imp 7641 82
imp 3666 7642
imp 7643 82
imp 7644 82
all 7645
imp 7646 82
= 110 52
imp 7648 82
imp 7647 7649
imp 7650 82
imp 7651 82
imp 7623 7652
imp 7653 82
imp 7654 82
all 7655
imp 7656 82
imp 7657 82
all 7658
imp 7659 82
imp 4116 1402
imp 7661 82
imp 7662 82
all 7663
imp 7664 82
imp 7665 906
imp 7666 82
imp 7667 82
imp 769 7668
imp 7669 82
imp 7670 82
all 7671
imp 7672 82
imp 7673 82
all 7674
imp 7675 82
imp 3611 7676
all 7677
imp 7678 82
imp 3607 7679
imp 7680 82
imp 7681 82
imp 803 7682
imp 7683 82
imp 7684 82
all 7685
imp 7686 82
imp 7687 82
all 7688
imp 7689 82
imp 3813 882
imp 7691 82
imp 7692 82
all 7693
imp 7694 82
imp 7695 3668
imp 7696 82
imp 7697 82
imp 7690 7698
imp 7699 82
imp 7700 82
all 7701
imp 7702 82
imp 7703 82
all 7704
imp 7705 82
* 998 110
s 7707
= 167 7708
imp 7709 82
all 7710
imp 7711 82
* 1 7708
+ 7713 17
= 125 7714
imp 7715 82
all 7716
imp 7717 82
imp 7718 82
imp 7712 7719
imp 7720 82
* 3000 110
s 7722
= 889 7723
imp 7724 82
all 7725
imp 7726 82
* 1 7723
+ 7728 62
= 125 7729
imp 7730 82
all 7731
imp 7732 82
imp 7733 82
imp 7727 7734
imp 7735 82
imp 7736 82
imp 7695 7737
imp 7738 82
imp 7739 82
imp 7721 7740
imp 7741 82
imp 7742 82
all 7743
imp 7744 82
imp 7745 82
all 7746
= 673 672
imp 7748 82
all 7749
imp 7750 82
spec 1144 110 1505
spec 90 694 1505
mp 7751 7752 7753
imp 4181 2539
imp 7755 82
imp 7756 82
all 7757
imp 7758 82
imp 7759 906
imp 7760 82
imp 7761 82
imp 769 7762
imp 7763 82
imp 7764 82
all 7765
imp 7766 82
imp 7767 82
all 7768
imp 7769 82
imp 3758 7770
all 7771
imp 7772 82
imp 3754 7773
imp 7774 82
imp 7775 82
imp 803 7776
imp 7777 82
imp 7778 82
all 7779
imp 7780 82
imp 7781 82
all 7782
imp 7783 82
* 3592 566
s 7785
= 7 7786
imp 7787 82
all 7788
imp 7789 82
* 1 7786
+ 7791 5
= 586 7792
imp 7793 82
all 7794
imp 7795 82
imp 7796 82
imp 7790 7797
imp 7798 82
imp 7799 1127
imp 7800 82
imp 7801 82
all 7802
imp 7803 82
imp 7804 4070
imp 7805 82
imp 7806 82
imp 7784 7807
imp 7808 82
imp 7809 82
all 7810
imp 7811 82
imp 7812 82
all 7813
imp 7814 82
imp 4003 4924
all 7816
imp 7817 82
imp 3999 7818
imp 7819 82
imp 7820 82
imp 803 7821
imp 7822 82
imp 7823 82
all 7824
imp 7825 82
imp 7826 82
all 7827
imp 7828 82
imp 4063 3258
imp 7830 82
imp 7831 82
all 7832
imp 7833 82
imp 7834 4877
imp 7835 82
imp 7836 82
imp 7829 7837
imp 7838 82
imp 7839 82
all 7840
imp 7841 82
imp 7842 82
all 7843
imp 7844 82
= 1346 3741
imp 7846 82
all 7847
imp 7848 82
+ 3746 281
= 17 7850
imp 7851 82
all 7852
imp 7853 82
imp 7854 82
imp 7849 7855
imp 7856 82
imp 7857 7773
imp 7858 82
imp 7859 82
imp 803 7860
imp 7861 82
imp 7862 82
all 7863
imp 7864 82
imp 7865 82
all 7866
imp 7867 82
= 281 63
imp 7869 82
imp 7804 7870
imp 7871 82
imp 7872 82
imp 7868 7873
imp 7874 82
imp 7875 82
all 7876
imp 7877 82
spec 7843 5 1505
spec 7876 1 1505
= 281 796
imp 7881 82
all 7882
imp 7883 82
imp 7884 82
imp 794 7885
imp 7886 82
= 804 7561
imp 7888 82
all 7889
imp 7890 82
+ 7566 110
= 281 7892
imp 7893 82
all 7894
imp 7895 82
imp 7896 82
imp 7891 7897
imp 7898 82
= 497 762
imp 7900 82
all 7901
imp 7902 82
imp 7903 82
imp 760 7904
imp 7905 82
= 497 898
imp 7907 82
all 7908
imp 7909 82
imp 7910 82
imp 896 7911
imp 7912 82
imp 7913 82
imp 7598 7914
imp 7915 82
imp 7916 82
imp 7906 7917
imp 7918 82
imp 7919 82
all 7920
imp 7921 82
imp 7922 82
all 7923
imp 7924 82
imp 7578 7925
all 7926
imp 7927 82
imp 7899 7928
imp 7929 82
imp 7930 82
imp 7887 7931
imp 7932 82
imp 7933 82
all 7934
imp 7935 82
spec 7688 110 1505
* 214 110
s 7938
= 216 7939
imp 7940 82
all 7941
imp 7942 82
* 1 7939
+ 7944 214
= 125 7945
imp 7946 82
all 7947
imp 7948 82
imp 7949 82
imp 7943 7950
imp 7951 82
* 694 383
s 7953
= 167 7954
imp 7955 82
all 7956
imp 7957 82
* 1 7954
+ 7959 17
= 402 7960
imp 7961 82
all 7962
imp 7963 82
imp 7964 82
imp 7958 7965
imp 7966 82
* 890 383
s 7968
= 889 7969
imp 7970 82
all 7971
imp 7972 82
* 1 7969
+ 7974 62
= 402 7975
imp 7976 82
all 7977
imp 7978 82
imp 7979 82
imp 7973 7980
imp 7981 82
imp 7982 82
imp 1199 7983
imp 7984 82
imp 7985 82
imp 7967 7986
imp 7987 82
imp 7988 82
all 7989
imp 7990 82
imp 7991 82
all 7992
imp 7993 82
imp 1017 7994
all 7995
imp 7996 82
imp 7721 7997
imp 7998 82
imp 7999 82
imp 7952 8000
imp 8001 82
spec 7934 17 1505
mp 7952 1505 1505
mp 7721 1505 1505
* 694 402
s 8006
= 167 8007
imp 8008 82
all 8009
imp 8010 82
* 1 8007
+ 8012 17
= 497 8013
imp 8014 82
all 8015
imp 8016 82
imp 8017 82
imp 8011 8018
imp 8019 82
* 890 402
s 8021
= 889 8022
imp 8023 82
all 8024
imp 8025 82
* 1 8022
+ 8027 62
= 497 8028
imp 8029 82
all 8030
imp 8031 82
imp 8032 82
imp 8026 8033
imp 8034 82
imp 8035 82
imp 7598 8036
imp 8037 82
imp 8038 82
imp 8020 8039
imp 8040 82
imp 8041 82
all 8042
imp 8043 82
imp 8044 82
all 8045
imp 8046 82
imp 3698 8047
spec 8048 1 1505
+ 402 1
= 8050 3016
imp 8051 82
all 8052
imp 8053 82
= 167 497
imp 8055 82
all 8056
imp 8057 82
+ 497 1
= 8059 5
imp 8060 82
all 8061
imp 8062 82
imp 8063 184
imp 8058 8064
= 804 17
imp 8066 82
all 8067
imp 8068 82
imp 106 7528
imp 8069 8070
all 8071
spec 123 191 1505
spec 8072 383 8073
spec 8065 998 8074
mp 1017 8075 1505
spec 100 383 1505
mp 8054 8076 8077
mp 3020 8049 8078
intro 8079
gen 8080
mp 7996 8005 8081
intro 8082
mp 7999 8004 8083
intro 8084
mp 8002 8003 8085
intro 8086
mp 7936 7937 8087
intro 8088
mp 7690 1505 8089
mp 7695 1505 1505
= 1346 7723
imp 8092 82
all 8093
imp 8094 82
+ 7728 281
= 125 8096
imp 8097 82
all 8098
imp 8099 82
imp 8100 82
imp 8095 8101
imp 8102 82
* 3679 125
s 8104
= 4081 8105
imp 8106 82
all 8107
imp 8108 82
* 1 8105
+ 8110 383
= 281 8111
imp 8112 82
all 8113
imp 8114 82
imp 8115 82
imp 8109 8116
imp 8117 82
= 7 8105
imp 8119 82
all 8120
imp 8121 82
+ 8110 5
= 281 8123
imp 8124 82
all 8125
imp 8126 82
imp 8127 82
imp 8122 8128
imp 8129 82
imp 8130 6458
imp 8118 8131
* 4082 281
s 8133
= 167 8134
imp 8135 82
all 8136
imp 8137 82
* 1 8134
+ 8139 17
= 383 8140
imp 8141 82
all 8142
imp 8143 82
imp 8144 82
imp 8138 8145
imp 8146 82
= 7 8134
imp 8148 82
all 8149
imp 8150 82
+ 8139 5
= 383 8152
imp 8153 82
all 8154
imp 8155 82
imp 8156 82
imp 8151 8157
imp 8158 82
imp 8159 102
imp 8147 8160
all 8161
= 7 7954
imp 8163 82
all 8164
imp 8165 82
+ 7959 5
= 402 8167
imp 8168 82
all 8169
imp 8170 82
imp 8171 82
imp 8166 8172
imp 8173 82
imp 8174 102
imp 7967 8175
all 8176
all 8177
= 497 774
imp 8179 82
all 8180
imp 8181 82
imp 8182 82
imp 773 8183
imp 8184 82
imp 8185 102
imp 7906 8186
all 8187
all 8188
all 8189
spec 787 110 1505
spec 8190 17 8191
spec 8178 674 8192
spec 8162 125 8193
spec 8132 52 8194
mp 8103 8195 1505
mp 7736 8196 1505
mp 3667 8091 8197
intro 8198
mp 7697 8090 8199
intro 8200
mp 7700 7880 8201
intro 8202
mp 7878 7879 8203
intro 8204
intro 8205
mp 7736 1505 1505
intro 8207
intro 8208
mp 7738 1505 8209
intro 8210
dne 8211
mp 7736 8206 8212
intro 8213
intro 8091
intro 8215
mp 7738 1505 8216
intro 8217
dne 8218
mp 7695 8214 8219
intro 8220
mp 7739 1505 1505
intro 8222
intro 8223
mp 7741 1505 8224
intro 8225
dne 8226
mp 7739 8221 8227
intro 8228
intro 8005
intro 8230
mp 7741 1505 8231
intro 8232
dne 8233
mp 7721 8229 8234
intro 8235
mp 7742 8236 1505
mp 7845 1505 8237
intro 8238
gen 8239
mp 7744 1505 8240
intro 8241
dne 8242
mp 7815 1505 8243
intro 8244
gen 8245
mp 7747 7754 8246
intro 8247
dne 8248
intro 8249
mp 1145 1505 1505
intro 8251
intro 8252
mp 1147 1505 8253
intro 8254
dne 8255
mp 1145 8250 8256
intro 8257
mp 953 1505 1505
intro 8259
intro 8260
mp 1147 1505 8261
intro 8262
dne 8263
mp 953 8258 8264
intro 8265
mp 1148 1505 1505
intro 8267
intro 8268
mp 1150 1505 8269
intro 8270
dne 8271
mp 1148 8266 8272
intro 8273
mp 803 1505 1505
intro 8275
intro 8276
mp 1150 1505 8277
intro 8278
dne 8279
mp 803 8274 8280
intro 8281
mp 1151 8282 1505
mp 7706 1505 8283
intro 8284
gen 8285
mp 1153 1505 8286
intro 8287
dne 8288
mp 7660 1505 8289
intro 8290
gen 8291
mp 1156 1505 8292
intro 8293
dne 8294
intro 8295
gen 8296
gen 8297
gen 8298
gen 8299
gen 8300
gen 8301
mp 1282 7559 8302
intro 8303
imp 7578 3724
all 8305
imp 8306 82
imp 7574 8307
imp 8308 82
imp 8309 82
imp 803 8310
imp 8311 82
imp 8312 82
all 8313
imp 8314 82
imp 8315 82
all 8316
imp 8317 82
imp 1239 7649
imp 8319 82
imp 8320 82
imp 8318 8321
imp 8322 82
imp 8323 82
all 8324
imp 8325 82
imp 8326 82
all 8327
imp 8328 82
imp 3678 82
imp 3666 7737
imp 8331 82
imp 8332 82
imp 7721 8333
imp 8334 82
imp 8335 82
all 8336
imp 8337 82
imp 8338 82
all 8339
spec 984 110 1505
mp 7751 8341 7753
imp 3813 4070
imp 8343 82
imp 8344 82
imp 3798 8345
imp 8346 82
imp 8347 82
all 8348
imp 8349 82
imp 8350 82
all 8351
imp 8352 82
imp 4003 3865
all 8354
imp 8355 82
imp 3999 8356
imp 8357 82
imp 8358 82
imp 803 8359
imp 8360 82
imp 8361 82
all 8362
imp 8363 82
imp 8364 82
all 8365
imp 8366 82
imp 7799 4877
imp 8368 82
imp 8369 82
imp 8367 8370
imp 8371 82
imp 8372 82
all 8373
imp 8374 82
imp 8375 82
all 8376
imp 8377 82
imp 7857 3787
imp 8379 82
imp 8380 82
imp 803 8381
imp 8382 82
imp 8383 82
all 8384
imp 8385 82
imp 8386 82
all 8387
imp 8388 82
imp 3813 7870
imp 8390 82
imp 8391 82
imp 8389 8392
imp 8393 82
imp 8394 82
all 8395
imp 8396 82
spec 8376 5 1505
spec 8395 1 1505
imp 3713 7914
imp 8400 82
imp 8401 82
imp 7906 8402
imp 8403 82
imp 8404 82
all 8405
imp 8406 82
imp 8407 82
all 8408
imp 8409 82
imp 7578 8410
all 8411
imp 8412 82
imp 7899 8413
imp 8414 82
imp 8415 82
imp 7887 8416
imp 8417 82
imp 8418 82
all 8419
imp 8420 82
spec 3649 110 1505
imp 1033 7983
imp 8423 82
imp 8424 82
imp 7967 8425
imp 8426 82
imp 8427 82
all 8428
imp 8429 82
imp 8430 82
all 8431
imp 8432 82
imp 1017 8433
all 8434
imp 8435 82
imp 7721 8436
imp 8437 82
imp 8438 82
imp 7952 8439
imp 8440 82
spec 8419 17 1505
imp 3713 8036
imp 8443 82
imp 8444 82
imp 8020 8445
imp 8446 82
imp 8447 82
all 8448
imp 8449 82
imp 8450 82
all 8451
imp 8452 82
imp 3698 8453
spec 8454 1 1505
mp 3020 8455 8078
intro 8456
gen 8457
mp 8435 8005 8458
intro 8459
mp 8438 8004 8460
intro 8461
mp 8441 8442 8462
intro 8463
mp 8421 8422 8464
intro 8465
mp 3651 1505 8466
mp 3667 7085 8197
intro 8468
mp 3670 8467 8469
intro 8470
mp 3673 8399 8471
intro 8472
mp 8397 8398 8473
intro 8474
intro 8475
mp 8331 1505 8209
intro 8477
dne 8478
mp 7736 8476 8479
intro 8480
mp 8331 1505 7087
intro 8482
dne 8483
mp 3666 8481 8484
intro 8485
mp 8332 1505 1505
intro 8487
intro 8488
mp 8334 1505 8489
intro 8490
dne 8491
mp 8332 8486 8492
intro 8493
mp 8334 1505 8231
intro 8495
dne 8496
mp 7721 8494 8497
intro 8498
mp 8335 8499 1505
mp 8378 1505 8500
intro 8501
gen 8502
mp 8337 1505 8503
intro 8504
dne 8505
mp 8353 1505 8506
intro 8507
gen 8508
mp 8340 8342 8509
intro 8510
dne 8511
intro 8512
mp 985 1505 1505
intro 8514
intro 8515
mp 987 1505 8516
intro 8517
dne 8518
mp 985 8513 8519
intro 8520
mp 987 1505 8261
intro 8522
dne 8523
mp 953 8521 8524
intro 8525
mp 988 1505 1505
intro 8527
intro 8528
mp 990 1505 8529
intro 8530
dne 8531
mp 988 8526 8532
intro 8533
mp 990 1505 8277
intro 8535
dne 8536
mp 803 8534 8537
intro 8538
mp 991 8539 1505
mp 8330 1505 8540
intro 8541
gen 8542
mp 993 1505 8543
intro 8544
dne 8545
mp 8329 1505 8546
intro 8547
gen 8548
mp 996 1505 8549
intro 8550
dne 8551
intro 8552
gen 8553
gen 8554
gen 8555
gen 8556
mp 1091 8304 8557
intro 8558
* 214 17
s 8560
= 673 8561
imp 8562 82
all 8563
imp 8564 82
* 1 8561
+ 8566 125
= 110 8567
imp 8568 82
all 8569
imp 8570 82
imp 8571 82
imp 8565 8572
imp 8573 82
= 7 8561
imp 8575 82
all 8576
imp 8577 82
+ 8566 5
= 110 8579
imp 8580 82
all 8581
imp 8582 82
imp 8583 82
imp 8578 8584
imp 8585 82
= 110 1
imp 8586 8587
imp 8574 8588
= 167 7939
imp 8590 82
all 8591
imp 8592 82
+ 7944 17
= 125 8594
imp 8595 82
all 8596
imp 8597 82
imp 8598 82
imp 8593 8599
imp 8600 82
= 7 7939
imp 8602 82
all 8603
imp 8604 82
+ 7944 5
= 125 8606
imp 8607 82
all 8608
imp 8609 82
imp 8610 82
imp 8605 8611
imp 8612 82
imp 8613 102
imp 8601 8614
all 8615
= 383 762
imp 8617 82
all 8618
imp 8619 82
imp 8620 82
imp 760 8621
imp 8622 82
= 383 774
imp 8624 82
all 8625
imp 8626 82
imp 8627 82
imp 773 8628
imp 8629 82
imp 8630 102
imp 8623 8631
all 8632
all 8633
all 8634
spec 787 5 1505
spec 8635 1 8636
spec 785 0 8637
spec 8616 17 8638
spec 8589 214 8639
mp 816 8640 1505
mp 803 8641 1505
intro 8642
mp 919 1505 1505
intro 8644
intro 8645
mp 921 1505 8646
intro 8647
dne 8648
mp 919 8643 8649
intro 8650
mp 816 1505 1505
intro 8652
intro 8653
mp 921 1505 8654
intro 8655
dne 8656
mp 816 8651 8657
intro 8658
mp 922 1505 1505
intro 8660
intro 8661
mp 924 1505 8662
intro 8663
dne 8664
mp 922 8659 8665
intro 8666
mp 924 1505 8277
intro 8668
dne 8669
mp 803 8667 8670
intro 8671
mp 925 8672 1505
mp 601 1505 8673
intro 8674
gen 8675
mp 927 1505 8676
intro 8677
dne 8678
mp 417 1505 8679
intro 8680
gen 8681
mp 930 1505 8682
intro 8683
dne 8684
intro 8685
gen 8686
gen 8687
gen 8688
gen 8689
gen 8690
mp 937 8559 8691
intro 8692
* 756 1
+ 8694 5
= 8695 281
imp 8696 82
all 8697
imp 8698 82
imp 8699 82
imp 773 8700
imp 8701 82
+ 8694 17
= 8703 281
imp 8704 82
all 8705
imp 8706 82
imp 8707 82
imp 760 8708
imp 8709 82
= 804 1060
imp 8711 82
all 8712
imp 8713 82
* 1060 1
+ 8715 110
= 8716 383
imp 8717 82
all 8718
imp 8719 82
imp 8720 82
imp 8714 8721
imp 8722 82
+ 8715 5
= 8724 383
imp 8725 82
all 8726
imp 8727 82
imp 8728 82
imp 1064 8729
imp 8730 82
imp 8731 1856
imp 8723 8732
= 167 1226
imp 8734 82
all 8735
imp 8736 82
* 1226 1
+ 8738 17
= 8739 402
imp 8740 82
all 8741
imp 8742 82
imp 8743 82
imp 8737 8744
imp 8745 82
+ 8738 5
= 8747 402
imp 8748 82
all 8749
imp 8750 82
imp 8751 82
imp 1230 8752
imp 8753 82
imp 8754 102
imp 8746 8755
all 8756
= 700 497
imp 8758 82
all 8759
imp 8760 82
imp 8761 82
imp 698 8762
imp 8763 82
= 712 497
imp 8765 82
all 8766
imp 8767 82
imp 8768 82
imp 711 8769
imp 8770 82
imp 8771 102
imp 8764 8772
all 8773
all 8774
spec 724 125 1505
spec 8775 726 8776
spec 8757 5 8777
spec 8733 1 8778
imp 1073 8731
* 3102 1
+ 8781 5
= 8782 402
imp 8783 82
all 8784
imp 8785 82
imp 8786 82
imp 3106 8787
imp 8788 82
imp 3115 8789
all 8790
= 497 733
imp 8792 82
all 8793
imp 8794 82
imp 8795 82
imp 731 8796
imp 8797 82
= 742 497
imp 8799 82
all 8800
imp 8801 82
imp 8802 82
imp 731 8803
imp 8804 82
imp 8798 8805
all 8806
all 8807
spec 753 125 1505
spec 8808 110 8809
spec 8791 17 8810
spec 8780 5 8811
mp 769 8812 1505
mp 8710 8779 8813
spec 8780 1 8811
mp 781 8815 1505
mp 8702 8814 8816
intro 8817
intro 8818
gen 8819
gen 8820
gen 8821
gen 8822
gen 8823
mp 788 8693 8824
intro 8825
mp 731 1505 1505
intro 8827
intro 8828
mp 739 1505 8829
intro 8830
dne 8831
mp 731 1505 8832
mp 737 1505 1505
intro 8834
intro 8835
mp 739 1505 8836
intro 8837
dne 8838
spec 8705 1 1505
* 756 5
+ 8841 17
= 8842 1
subst 6389 125 733 1505 6704
= 8842 42
= 8694 761
spec 59 727 1505
spec 8846 1 8847
refl 742
law 8849
subst 8845 741 732 8848 8850
subst 8843 733 125 8844 8851
mp 743 8840 8852
intro 8853
mp 8707 1505 8854
intro 8855
gen 8856
mp 736 8839 8857
intro 8858
dne 8859
mp 746 8833 8860
intro 8861
intro 8862
gen 8863
gen 8864
gen 8865
gen 8866
mp 754 8826 8867
intro 8868
imp 684 82
all 8870
+ 679 17
= 680 8872
+ 1 110
= 7205 8874
imp 8875 4804
= 7351 13
= 281 5
imp 8877 8878
all 8879
spec 46 110 1505
spec 8880 17 8881
spec 8876 679 8882
* 674 17
+ 8884 125
= 8885 1
* 674 1
+ 8887 110
+ 8884 110
= 8888 8889
= 1 17
= 8 110
imp 8892 82
all 8893
imp 8894 82
imp 8895 1856
imp 119 8896
spec 212 5 1505
spec 8897 1 8898
= 804 674
imp 8900 82
all 8901
imp 8902 82
= 673 998
imp 8904 82
all 8905
imp 8906 82
* 674 5
+ 8908 110
= 8909 383
+ 8887 125
= 8911 383
imp 8912 202
imp 8910 8913
imp 8907 8914
= 1346 3016
imp 8916 82
all 8917
imp 8918 82
+ 999 125
= 8920 402
* 998 1
+ 8922 281
= 8923 402
imp 8924 202
imp 8921 8925
imp 8919 8926
all 8927
= 4081 3592
imp 8929 82
all 8930
imp 8931 82
+ 7560 281
= 8933 497
* 3016 1
+ 8935 17
= 8936 497
imp 8937 202
imp 8934 8938
imp 8932 8939
all 8940
all 8941
= 673 3739
imp 8943 82
all 8944
imp 8945 82
+ 3593 110
= 8947 566
* 3592 1
+ 8949 17
= 8950 566
imp 8951 202
imp 8948 8952
imp 8946 8953
all 8954
all 8955
all 8956
= 680 586
= 683 586
imp 8959 202
imp 8958 8960
imp 678 8961
all 8962
all 8963
all 8964
all 8965
spec 692 281 1505
spec 8966 125 8967
spec 8957 17 8968
spec 8942 110 8969
spec 8928 1 8970
spec 8915 5 8971
mp 8903 8972 1505
mp 684 8973 1505
mp 681 8974 1505
mp 106 8899 8975
= 1346 998
imp 8977 82
all 8978
imp 8979 82
= 8885 383
= 8888 383
imp 8982 8895
imp 8981 8983
imp 8980 8984
= 4081 3016
imp 8986 82
all 8987
imp 8988 82
+ 999 281
= 8990 402
+ 8922 125
= 8992 402
imp 8993 202
imp 8991 8994
imp 8989 8995
all 8996
= 4888 3592
imp 8998 82
all 8999
imp 9000 82
+ 7560 383
= 9002 497
imp 9003 8938
imp 9001 9004
all 9005
all 9006
spec 8957 110 8968
spec 9007 17 9008
spec 8997 5 9009
spec 8985 1 9010
mp 678 9011 1505
mp 681 9012 1505
mp 684 9013 1505
mp 202 8976 9014
refl 5
law 9016
subst 8891 5 1 9015 9017
subst 227 1 5 9018 3443
refl 8872
law 9020
subst 8890 5 1 9019 9021
= 1 8909
refl 683
law 9024
subst 9023 683 281 1505 9025
subst 5795 683 8872 9022 9026
subst 8886 281 8872 9027 1505
mp 8873 8883 9028
mp 3983 1505 9029
intro 9030
gen 9031
mp 8871 1505 9032
intro 9033
dne 9034
mp 37 1505 9035
intro 9036
gen 9037
mp 703 1505 9038
intro 9039
dne 9040
intro 9041
mp 716 1505 1505
intro 9043
intro 9044
mp 718 1505 9045
intro 9046
dne 9047
mp 716 9042 9048
intro 9049
mp 711 1505 1505
intro 9051
intro 9052
mp 718 1505 9053
intro 9054
dne 9055
mp 711 9050 9056
intro 9057
mp 719 9058 1505
intro 9059
mp 704 1505 1505
intro 9061
intro 9062
mp 706 1505 9063
intro 9064
dne 9065
mp 704 9060 9066
intro 9067
mp 698 1505 1505
intro 9069
intro 9070
mp 706 1505 9071
intro 9072
dne 9073
mp 698 9068 9074
intro 9075
mp 707 9076 1505
intro 9077
intro 9078
gen 9079
gen 9080
gen 9081
gen 9082
mp 725 8869 9083
intro 9084
s 8885
+ 9086 1
= 9087 8885
imp 9088 82
all 9089
imp 9090 82
spec 179 680 1505
+ 8909 1
= 9093 8885
imp 9094 82
all 9095
imp 9096 82
= 9087 8909
imp 9098 82
all 9099
imp 9100 82
+ 7707 281
s 9102
+ 9103 1
* 998 17
+ 9105 125
= 9104 9106
imp 9107 82
all 9108
imp 9109 82
+ 9106 1
= 9111 5
imp 9112 82
all 9113
imp 9114 82
= 9104 5
imp 9116 82
all 9117
imp 9118 82
imp 9115 9119
imp 9110 9120
* 3016 125
+ 9122 383
s 9123
+ 9124 1
= 9125 17
imp 9126 82
all 9127
imp 9128 82
= 9125 5
imp 9130 82
all 9131
imp 9132 82
imp 106 9133
imp 9129 9134
all 9135
s 680
spec 123 9137 1505
spec 9136 683 9138
spec 9121 680 9139
+ 8884 674
+ 9141 1
= 9142 8909
imp 9143 82
all 9144
imp 9145 82
= 9087 9141
imp 9147 82
all 9148
imp 9149 82
+ 7707 998
= 9104 9151
imp 9152 82
all 9153
imp 9154 82
+ 9151 1
= 9156 5
imp 9157 82
all 9158
imp 9159 82
imp 9160 9119
imp 9155 9161
+ 679 672
spec 9136 9163 9138
spec 9162 683 9164
+ 8884 672
+ 9166 1
= 9167 9141
imp 9168 82
all 9169
imp 9170 82
= 9087 9166
imp 9172 82
all 9173
imp 9174 82
+ 7707 674
= 9104 9176
imp 9177 82
all 9178
imp 9179 82
+ 9176 1
= 9181 5
imp 9182 82
all 9183
imp 9184 82
imp 9185 9119
imp 9180 9186
+ 679 694
spec 9136 9188 9138
spec 9187 9163 9189
= 9137 9188
= 9086 1
imp 9192 9119
spec 108 9137 1505
spec 9193 9188 9194
= 1 9166
addS 679 110
law 9197
refl 9188
law 9199
subst 9196 9188 9137 9198 9200
mp 9191 9195 9201
mp 9175 9190 9202
+ 8884 1
= 9204 8884
imp 9205 82
all 9206
imp 9207 82
+ 7707 1
= 9209 7707
imp 9210 82
all 9211
imp 9212 82
= 1346 5
imp 9214 82
all 9215
imp 9216 82
+ 7707 5
= 9181 9218
imp 9219 82
all 9220
imp 9221 82
imp 9217 9222
imp 9213 9223
+ 9122 1
= 9225 9122
imp 9226 82
all 9227
imp 9228 82
+ 9122 17
+ 9230 1
+ 9122 5
= 9231 9232
imp 9233 82
all 9234
imp 9235 82
imp 106 9236
imp 9229 9237
all 9238
* 3592 281
+ 9240 1
= 9241 110
imp 9242 82
all 9243
imp 9244 82
+ 9240 17
+ 9246 1
= 9247 133
imp 9248 82
all 9249
imp 9250 82
imp 106 9251
imp 9245 9252
all 9253
all 9254
spec 142 679 1505
spec 9255 679 9256
spec 9239 694 9257
spec 9224 672 9258
spec 90 679 1505
mp 9208 9259 9260
mp 678 9261 1505
mp 9171 9203 9262
mp 9150 9165 9263
+ 8908 1
= 9265 8909
imp 9266 82
all 9267
imp 9268 82
= 9142 8908
imp 9270 82
all 9271
imp 9272 82
= 9156 9105
imp 9274 82
all 9275
imp 9276 82
+ 9105 1
= 9278 5
imp 9279 82
all 9280
imp 9281 82
imp 9282 9160
imp 9277 9283
+ 9122 3016
+ 9285 1
= 9286 17
imp 9287 82
all 9288
imp 9289 82
= 9286 5
imp 9291 82
all 9292
imp 9293 82
imp 106 9294
imp 9290 9295
all 9296
spec 123 9163 1505
spec 9297 682 9298
spec 9284 683 9299
* 674 166
+ 9301 1
= 9302 8908
imp 9303 82
all 9304
imp 9305 82
= 9142 9301
imp 9307 82
all 9308
imp 9309 82
* 998 694
= 9156 9311
imp 9312 82
all 9313
imp 9314 82
+ 9311 1
= 9316 5
imp 9317 82
all 9318
imp 9319 82
imp 9320 9160
imp 9315 9321
* 672 6
spec 9297 9323 9298
spec 9322 682 9324
= 9163 9323
= 9141 1
imp 9327 9160
spec 108 9163 1505
spec 9328 9323 9329
= 1 9301
mulS 672 5
law 9332
refl 9323
law 9334
subst 9331 9323 9163 9333 9335
mp 9326 9330 9336
mp 9310 9325 9337
= 1346 674
imp 9339 82
all 9340
imp 9341 82
= 9316 999
imp 9343 82
all 9344
imp 9345 82
imp 7528 9346
imp 7041 9347
* 3016 17
+ 9349 1
= 9350 7560
imp 9351 82
all 9352
imp 9353 82
imp 106 9354
imp 7045 9355
all 9356
= 5451 110
imp 9358 82
all 9359
imp 9360 82
* 3592 17
+ 9362 1
= 9363 146
imp 9364 82
all 9365
imp 9366 82
imp 106 9367
imp 9361 9368
all 9369
all 9370
spec 155 672 1505
spec 9371 672 9372
spec 9357 6 9373
spec 9348 1 9374
spec 90 672 1505
mp 9342 9375 9376
mp 184 9377 1505
mp 9306 9338 9378
mp 9273 9300 9379
= 683 683
spec 9267 17 1505
mp 9381 9382 9025
intro 9383
mp 9269 9380 9384
mp 9146 9264 9385
mp 9101 9140 9386
= 683 680
= 8909 1
imp 9389 9115
spec 108 683 1505
spec 9390 680 9391
= 1 8885
refl 680
law 9394
subst 9393 680 281 1505 9395
subst 9389 281 680 9396 1505
mp 9388 9392 9397
mp 9097 9387 9398
mp 9091 9092 9399
intro 9400
imp 202 82
spec 670 1 1505
spec 669 5 9403
mp 9402 9404 1505
mp 184 9401 9405
intro 9406
dne 9407
intro 9408
intro 9409
intro 9410
gen 9411
gen 9412
gen 9413
gen 9414
gen 9415
gen 9416
mp 693 9085 9417
intro 9418
imp 227 82
spec 208 1 1505
spec 207 5 9421
imp 119 82
imp 9423 8895
spec 204 5 1505
spec 9424 1 9425
mp 198 9426 1505
mp 202 9422 9427
imp 1856 119
spec 108 5 1505
spec 9429 1 9430
subst 227 1 5 1505 3443
mp 102 9431 9432
mp 106 1505 9433
intro 9434
mp 9420 9428 9435
intro 9436
gen 9437
gen 9438
mp 671 9419 9439
intro 9440
mp 619 1505 1505
intro 9442
intro 9443
mp 621 1505 9444
intro 9445
dne 9446
mp 565 9447 1505
imp 1785 583
imp 1802 601
imp 1805 604
imp 9451 82
imp 9450 9452
imp 9453 82
imp 1788 9454
imp 9455 82
imp 9449 9456
imp 9457 82
imp 9458 82
imp 1835 9459
imp 9460 82
imp 9461 82
all 9462
imp 1769 399
imp 9463 82
imp 1771 9465
imp 9466 82
imp 9464 9467
mp 9466 1505 1505
intro 9469
intro 9470
mp 9468 1505 9471
intro 9472
dne 9473
mp 1771 9474 1505
= 570 17
imp 9476 82
all 9477
imp 9478 82
imp 9479 1786
imp 9479 82
+ 125 1791
= 1790 9482
imp 9483 82
all 9484
imp 9485 82
imp 9486 82
all 9487
imp 9488 82
imp 9489 82
all 9490
imp 9491 82
imp 9492 1803
imp 9492 82
imp 9494 1806
imp 9495 82
imp 9493 9496
imp 9497 82
imp 9481 9498
imp 9499 82
imp 9480 9500
imp 9501 82
+ 125 1789
= 9503 1792
imp 9504 82
all 9505
imp 9506 82
imp 9507 82
all 9508
imp 9509 82
imp 6674 5286
imp 6674 82
+ 281 1908
= 1907 9513
imp 9514 82
all 9515
imp 9516 82
imp 9517 82
all 9518
imp 9519 82
imp 9520 82
all 9521
imp 9522 82
imp 9523 5288
imp 9523 82
imp 9525 5290
imp 9526 82
imp 9524 9527
imp 9528 82
imp 9512 9529
imp 9530 82
imp 9511 9531
imp 9532 82
= 589 17
imp 9534 82
all 9535
imp 9536 82
imp 9537 189
imp 9537 82
+ 125 1908
= 1907 9540
imp 9541 82
all 9542
imp 9543 82
imp 9544 82
all 9545
imp 9546 82
imp 9547 82
all 9548
imp 9549 82
imp 9550 225
imp 9550 82
imp 9552 448
imp 9553 82
imp 9551 9554
imp 9555 82
imp 9539 9556
imp 9557 82
imp 9538 9558
imp 9559 82
= 125 1
imp 9560 9561
imp 9533 9562
imp 9510 9563
+ 281 1906
= 9565 9540
imp 9566 82
all 9567
imp 9568 82
imp 9569 82
all 9570
imp 9571 82
= 1791 125
imp 9573 82
all 9574
imp 9575 82
imp 9576 399
imp 9576 82
+ 383 2021
= 2020 9579
imp 9580 82
all 9581
imp 9582 82
imp 9583 82
all 9584
imp 9585 82
imp 9586 82
all 9587
imp 9588 82
imp 9589 417
imp 9589 82
imp 9591 420
imp 9592 82
imp 9590 9593
imp 9594 82
imp 9578 9595
imp 9596 82
imp 9577 9597
imp 9598 82
imp 6348 189
imp 6348 82
+ 281 2021
= 2020 9602
imp 9603 82
all 9604
imp 9605 82
imp 9606 82
all 9607
imp 9608 82
imp 9609 82
all 9610
imp 9611 82
imp 9612 225
imp 9612 82
imp 9614 448
imp 9615 82
imp 9613 9616
imp 9617 82
imp 9601 9618
imp 9619 82
imp 9600 9620
imp 9621 82
imp 9622 102
imp 9599 9623
imp 9572 9624
all 9625
+ 125 2021
= 2169 9627
imp 9628 82
all 9629
imp 9630 82
imp 9631 82
all 9632
imp 9633 82
= 1908 281
imp 9635 82
all 9636
imp 9637 82
imp 9638 399
imp 9638 82
+ 402 2136
= 2135 9641
imp 9642 82
all 9643
imp 9644 82
imp 9645 82
all 9646
imp 9647 82
imp 9648 82
all 9649
imp 9650 82
imp 9651 417
imp 9651 82
imp 9653 420
imp 9654 82
imp 9652 9655
imp 9656 82
imp 9640 9657
imp 9658 82
imp 9639 9659
imp 9660 82
= 1908 110
imp 9662 82
all 9663
imp 9664 82
imp 9665 189
imp 9665 82
+ 281 2136
= 2135 9668
imp 9669 82
all 9670
imp 9671 82
imp 9672 82
all 9673
imp 9674 82
imp 9675 82
all 9676
imp 9677 82
imp 9678 225
imp 9678 82
imp 9680 448
imp 9681 82
imp 9679 9682
imp 9683 82
imp 9667 9684
imp 9685 82
imp 9666 9686
imp 9687 82
imp 9688 102
imp 9661 9689
imp 9634 9690
all 9691
all 9692
+ 281 2134
+ 125 2136
= 9694 9695
imp 9696 82
all 9697
imp 9698 82
imp 9699 82
all 9700
imp 9701 82
= 2021 125
imp 9703 82
all 9704
imp 9705 82
imp 9706 399
imp 9706 82
+ 383 2250
= 2249 9709
imp 9710 82
all 9711
imp 9712 82
imp 9713 82
all 9714
imp 9715 82
imp 9716 82
all 9717
imp 9718 82
imp 9719 417
imp 9719 82
imp 9721 420
imp 9722 82
imp 9720 9723
imp 9724 82
imp 9708 9725
imp 9726 82
imp 9707 9727
imp 9728 82
= 2021 110
imp 9730 82
all 9731
imp 9732 82
imp 9733 189
imp 9733 82
+ 281 2250
= 2249 9736
imp 9737 82
all 9738
imp 9739 82
imp 9740 82
all 9741
imp 9742 82
imp 9743 82
all 9744
imp 9745 82
imp 9746 225
imp 9746 82
imp 9748 448
imp 9749 82
imp 9747 9750
imp 9751 82
imp 9735 9752
imp 9753 82
imp 9734 9754
imp 9755 82
imp 9756 102
imp 9729 9757
imp 9702 9758
all 9759
all 9760
all 9761
spec 463 497 1505
spec 9762 5 9763
spec 9693 1 9764
spec 9626 110 9765
spec 9564 17 9766
+ 497 110
+ 9768 589
= 1772 9769
imp 9770 82
all 9771
imp 9772 82
imp 9773 82
all 9774
imp 9775 82
+ 3172 1789
= 9777 1978
imp 9778 82
all 9779
imp 9780 82
imp 9781 82
all 9782
imp 9783 82
+ 566 125
+ 9785 1791
= 1890 9786
imp 9787 82
all 9788
imp 9789 82
imp 9790 82
all 9791
imp 9792 82
= 9503 6333
imp 9794 82
all 9795
imp 9796 82
imp 9797 82
all 9798
imp 9799 82
imp 1949 9800
imp 9793 9801
imp 9784 9802
+ 1370 1906
+ 1372 1908
= 9804 9805
imp 9806 82
all 9807
imp 9808 82
imp 9809 82
all 9810
imp 9811 82
+ 586 110
+ 9813 1908
= 2004 9814
imp 9815 82
all 9816
imp 9817 82
imp 9818 82
all 9819
imp 9820 82
+ 1773 1908
= 2054 9822
imp 9823 82
all 9824
imp 9825 82
imp 9826 82
all 9827
imp 9828 82
imp 9829 6357
imp 9821 9830
imp 9812 9831
all 9832
+ 2503 2021
= 2206 9834
imp 9835 82
all 9836
imp 9837 82
imp 9838 82
all 9839
imp 9840 82
+ 1024 110
+ 9842 2021
= 2118 9843
imp 9844 82
all 9845
imp 9846 82
imp 9847 82
all 9848
imp 9849 82
+ 586 2019
+ 131 2021
= 9851 9852
imp 9853 82
all 9854
imp 9855 82
imp 9856 82
all 9857
imp 9858 82
+ 110 2019
= 9860 6300
imp 9861 82
all 9862
imp 9863 82
imp 9864 82
all 9865
imp 9866 82
imp 9859 9867
imp 9850 9868
imp 9841 9869
all 9870
all 9871
+ 837 125
+ 9873 2134
+ 281 839
+ 9875 2136
= 9874 9876
imp 9877 82
all 9878
imp 9879 82
imp 9880 82
all 9881
imp 9882 82
+ 839 110
+ 9884 2136
= 2233 9885
imp 9886 82
all 9887
imp 9888 82
imp 9889 82
all 9890
imp 9891 82
+ 131 2136
= 9694 9893
imp 9894 82
all 9895
imp 9896 82
imp 9897 82
all 9898
imp 9899 82
imp 9900 6331
imp 9892 9901
imp 9883 9902
all 9903
all 9904
all 9905
+ 1107 125
+ 9907 2248
+ 500 2250
= 9908 9909
imp 9910 82
all 9911
imp 9912 82
imp 9913 82
all 9914
imp 9915 82
+ 1107 2248
+ 511 2250
= 9917 9918
imp 9919 82
all 9920
imp 9921 82
imp 9922 82
all 9923
imp 9924 82
+ 281 2248
+ 131 2250
= 9926 9927
imp 9928 82
all 9929
imp 9930 82
imp 9931 82
all 9932
imp 9933 82
+ 110 2248
+ 17 2250
= 9935 9936
imp 9937 82
all 9938
imp 9939 82
imp 9940 82
all 9941
imp 9942 82
imp 9934 9943
imp 9925 9944
imp 9916 9945
all 9946
all 9947
all 9948
all 9949
+ 496 2362
+ 500 2364
= 9951 9952
imp 9953 82
all 9954
imp 9955 82
imp 9956 82
all 9957
imp 9958 82
+ 402 2362
+ 511 2364
= 9960 9961
imp 9962 82
all 9963
imp 9964 82
imp 9965 82
all 9966
imp 9967 82
+ 281 2362
+ 131 2364
= 9969 9970
imp 9971 82
all 9972
imp 9973 82
imp 9974 82
all 9975
imp 9976 82
+ 110 2362
+ 17 2364
= 9978 9979
imp 9980 82
all 9981
imp 9982 82
imp 9983 82
all 9984
imp 9985 82
imp 9977 9986
imp 9968 9987
imp 9959 9988
all 9989
all 9990
all 9991
all 9992
all 9993
spec 546 497 1505
spec 9994 402 9995
spec 9950 383 9996
spec 9906 281 9997
spec 9872 125 9998
spec 9833 5 9999
spec 9803 1 10000
mp 1871 10001 1505
mp 9776 10002 1505
mp 1835 10003 1505
mp 6667 9767 10004
mp 9502 10005 1505
mp 9458 10006 1505
intro 10007
mp 9458 1505 1505
intro 10009
intro 10010
mp 9460 1505 10011
intro 10012
dne 10013
mp 9458 10008 10014
intro 10015
mp 1835 1505 1505
intro 10017
intro 10018
mp 9460 1505 10019
intro 10020
dne 10021
mp 1835 10016 10022
intro 10023
mp 9461 10024 1505
mp 3983 1505 10025
intro 10026
gen 10027
mp 9463 9475 10028
intro 10029
dne 10030
intro 10031
mp 612 1505 1505
intro 10033
intro 10034
mp 614 1505 10035
intro 10036
dne 10037
mp 612 10032 10038
intro 10039
mp 578 1505 1505
intro 10041
intro 10042
mp 614 1505 10043
intro 10044
dne 10045
mp 578 10040 10046
intro 10047
mp 615 10048 1505
mp 37 1505 10049
intro 10050
gen 10051
mp 617 9448 10052
intro 10053
dne 10054
intro 10055
spec 234 383 1505
mp 562 10057 1505
mp 565 10056 10058
intro 10059
intro 10060
intro 10061
intro 10062
gen 10063
gen 10064
gen 10065
gen 10066
gen 10067
gen 10068
gen 10069
mp 664 9441 10070
intro 10071
+ 383 125
+ 10073 110
+ 10074 498
+ 10073 17
+ 10076 501
= 10075 10077
imp 10078 82
all 10079
imp 10080 82
imp 10081 82
all 10082
imp 10083 82
+ 465 567
+ 467 570
= 10085 10086
imp 10087 82
all 10088
imp 10089 82
imp 10090 82
all 10091
imp 10092 82
+ 125 567
+ 110 570
= 10094 10095
imp 10096 82
all 10097
imp 10098 82
imp 10099 82
all 10100
imp 10101 82
imp 10093 10102
+ 17 281
+ 10104 587
+ 467 589
= 10105 10106
imp 10107 82
all 10108
imp 10109 82
imp 10110 82
all 10111
imp 10112 82
+ 281 587
= 10114 590
imp 10115 82
all 10116
imp 10117 82
imp 10118 82
all 10119
imp 10120 82
imp 10113 10121
all 10122
+ 465 1789
+ 467 1791
= 10124 10125
imp 10126 82
all 10127
imp 10128 82
imp 10129 82
all 10130
imp 10131 82
imp 10132 9510
all 10133
all 10134
spec 479 383 1505
spec 10135 5 10136
spec 10123 1 10137
spec 10103 131 10138
= 499 10077
imp 10140 82
all 10141
imp 10142 82
imp 10143 82
all 10144
imp 10145 82
+ 496 501
= 10075 10147
imp 10148 82
all 10149
imp 10150 82
imp 10151 82
all 10152
imp 10153 82
+ 402 281
+ 10155 125
+ 10156 567
+ 1743 570
= 10157 10158
imp 10159 82
all 10160
imp 10161 82
imp 10162 82
all 10163
imp 10164 82
= 1744 6646
imp 10166 82
all 10167
imp 10168 82
imp 10169 82
all 10170
imp 10171 82
= 10157 6646
imp 10173 82
all 10174
imp 10175 82
imp 10176 82
all 10177
imp 10178 82
imp 10172 10179
imp 10165 10180
+ 497 383
+ 10182 281
+ 10183 587
= 10184 590
imp 10185 82
all 10186
imp 10187 82
imp 10188 82
all 10189
imp 10190 82
= 10184 6308
imp 10192 82
all 10193
imp 10194 82
imp 10195 82
all 10196
imp 10197 82
imp 6667 10198
imp 10191 10199
all 10200
imp 6340 9800
imp 9510 10202
all 10203
all 10204
+ 131 5
spec 313 383 1505
spec 10205 10206 10207
spec 10201 625 10208
spec 10181 132 10209
+ 10074 501
= 499 10211
imp 10212 82
all 10213
imp 10214 82
imp 10215 82
all 10216
imp 10217 82
+ 17 567
= 10219 10158
imp 10220 82
all 10221
imp 10222 82
imp 10223 82
all 10224
imp 10225 82
imp 10172 10226
+ 17 587
= 10228 590
imp 10229 82
all 10230
imp 10231 82
imp 10232 82
all 10233
imp 10234 82
imp 6667 10235
all 10236
spec 337 383 1505
spec 10237 625 10238
spec 10227 10206 10239
+ 125 5
+ 10241 17
+ 625 110
= 10243 1
+ 5 465
+ 281 110
+ 10246 17
= 1 10247
= 10247 1
+ 465 5
+ 110 281
+ 10251 17
= 10252 1
+ 5 125
+ 17 10254
+ 110 25
+ 17 111
= 10256 10257
+ 125 8
+ 5 126
= 10259 10260
all 10261
spec 34 17 1505
spec 10262 5 10263
spec 10258 125 10264
+ 17 10241
+ 110 625
= 10267 111
spec 7352 5 7353
refl 10266
law 10270
subst 10268 10241 10254 10269 10271
+ 10251 1
+ 110 7350
= 10273 10274
+ 10241 1
= 10276 10259
all 10277
spec 23 17 1505
spec 10278 125 10279
spec 10275 5 10280
subst 10253 10266 10255 10272 10281
subst 10253 10255 10245 10265 10282
= 10247 42
spec 7352 17 7353
refl 10206
law 10286
subst 10284 131 465 10285 10287
subst 10249 10250 10245 10283 10288
subst 10248 10206 10245 10289 10287
+ 10254 17
+ 10104 110
= 10292 1
+ 5 131
+ 17 10246
= 10295 25
refl 10294
law 10297
subst 10296 131 465 10285 10298
+ 10104 1
+ 17 7350
= 10300 10301
+ 110 8
= 157 10303
all 10304
spec 23 5 1505
spec 10305 125 10306
spec 10302 17 10307
subst 10293 10294 10245 10299 10308
= 10243 8874
refl 10242
law 10311
subst 10310 10241 10254 10269 10312
subst 10244 10291 10245 10309 10313
subst 10244 10245 10206 10290 10314
+ 496 281
+ 10316 570
= 10219 10317
imp 10318 82
all 10319
imp 10320 82
imp 10321 82
all 10322
imp 10323 82
refl 625
law 10325
+ 496 570
= 568 10327
imp 10328 82
all 10329
imp 10330 82
imp 10331 82
all 10332
imp 10333 82
+ 1773 567
+ 496 17
+ 10336 570
= 10335 10337
imp 10338 82
all 10339
imp 10340 82
imp 10341 82
all 10342
imp 10343 82
imp 10334 10344
= 1772 590
imp 10346 82
all 10347
imp 10348 82
imp 10349 82
all 10350
imp 10351 82
+ 1891 587
+ 482 589
= 10353 10354
imp 10355 82
all 10356
imp 10357 82
imp 10358 82
all 10359
imp 10360 82
imp 10352 10361
all 10362
+ 131 1789
+ 482 1791
= 10364 10365
imp 10366 82
all 10367
imp 10368 82
imp 10369 82
all 10370
imp 10371 82
imp 9510 10372
all 10373
all 10374
spec 494 383 1505
spec 10375 281 10376
spec 10363 10241 10377
spec 10345 17 10378
mp 519 10379 1505
subst 10324 625 625 10326 10380
subst 10172 10242 10206 10315 10381
mp 10218 10240 10382
mp 10154 10210 10383
+ 500 498
= 10385 10077
imp 10386 82
all 10387
imp 10388 82
imp 10389 82
all 10390
imp 10391 82
+ 1745 567
= 10393 6646
imp 10394 82
all 10395
imp 10396 82
imp 10397 82
all 10398
imp 10399 82
imp 10400 10172
imp 1753 10401
= 1862 590
imp 10403 82
all 10404
imp 10405 82
imp 10406 82
all 10407
imp 10408 82
= 1862 6308
imp 10410 82
all 10411
imp 10412 82
imp 10413 82
all 10414
imp 10415 82
imp 6667 10416
imp 10409 10417
all 10418
+ 110 125
spec 10205 625 10207
spec 10419 10420 10421
spec 10402 132 10422
mp 509 10423 1505
+ 25 125
+ 133 281
= 10426 1
+ 1 465
+ 10246 5
= 1 10429
= 10429 1
+ 465 1
+ 10251 5
= 10433 1
+ 17 7205
+ 5 111
= 10303 10436
spec 10262 1 10263
spec 10437 125 10438
+ 17 126
+ 281 5
+ 110 10441
= 10442 111
spec 7352 1 7353
refl 10440
law 10445
subst 10443 126 7205 10444 10446
spec 10275 1 10280
subst 10434 10440 10435 10447 10448
subst 10434 10435 10428 10439 10449
= 10429 13
refl 132
law 10452
subst 10451 131 465 10285 10453
subst 10431 10432 10428 10450 10454
subst 10430 132 10428 10455 10453
+ 42 125
+ 5 110
+ 10458 1
= 10459 10436
spec 23 1 1505
spec 22 17 10461
spec 10460 125 10462
= 10426 7351
= 111 8874
spec 15 17 1505
spec 10465 1 10466
refl 10425
law 10468
subst 10464 25 42 10467 10469
subst 10427 10457 10428 10463 10470
subst 10427 10428 132 10456 10471
+ 10246 402
+ 10473 570
= 10219 10474
imp 10475 82
all 10476
imp 10477 82
imp 10478 82
all 10479
imp 10480 82
refl 10420
law 10482
+ 10246 570
= 624 10484
imp 10485 82
all 10486
imp 10487 82
imp 10488 82
all 10489
imp 10490 82
+ 1827 567
+ 10247 570
= 10492 10493
imp 10494 82
all 10495
imp 10496 82
imp 10497 82
all 10498
imp 10499 82
imp 10491 10500
= 1826 590
imp 10502 82
all 10503
imp 10504 82
imp 10505 82
all 10506
imp 10507 82
+ 569 587
= 10509 10354
imp 10510 82
all 10511
imp 10512 82
imp 10513 82
all 10514
imp 10515 82
imp 10508 10516
all 10517
spec 10375 110 10376
spec 10518 25 10519
spec 10501 125 10520
mp 528 10521 1505
subst 10481 10420 10420 10483 10522
subst 10400 10425 132 10472 10523
mp 10392 10424 10524
mp 10146 10384 10525
mp 10084 10139 10526
intro 10527
intro 10528
intro 10529
gen 10530
gen 10531
gen 10532
gen 10533
gen 10534
gen 10535
gen 10536
mp 547 10072 10537
intro 10538
+ 10246 384
+ 125 110
+ 10541 386
= 10540 10542
imp 10543 82
all 10544
imp 10545 82
imp 10546 82
all 10547
imp 10548 82
+ 10073 403
+ 281 125
+ 10551 405
= 10550 10552
imp 10553 82
all 10554
imp 10555 82
imp 10556 82
all 10557
imp 10558 82
+ 10246 7182
= 10560 10542
imp 10561 82
all 10562
imp 10563 82
spec 10557 5 1505
spec 10562 1 1505
= 10560 1
+ 283 17
+ 7189 110
= 10569 1
+ 285 17
+ 7141 110
= 10572 1
+ 5413 467
+ 10541 384
= 1 10575
= 10575 1
+ 467 5413
+ 10420 7360
= 10579 1
+ 5413 110
+ 17 10581
+ 7360 1
+ 110 10583
+ 7360 111
= 10584 10585
spec 10262 5413 10263
spec 10586 110 10587
+ 110 5413
+ 17 10589
+ 125 7360
+ 110 10591
= 10592 111
spec 7206 5413 7207
refl 10590
law 10595
subst 10593 10589 10581 10594 10596
+ 10420 1
+ 110 126
= 10598 10599
spec 10278 110 10279
spec 10600 5413 10601
subst 10580 10590 10582 10597 10602
subst 10580 10582 10574 10588 10603
+ 10420 384
= 10605 10598
= 386 7226
spec 59 281 1505
spec 10607 1 10608
refl 468
law 10610
subst 10606 284 5413 10609 10611
+ 1 384
= 10575 10613
spec 7206 17 7207
refl 483
law 10616
subst 10614 482 467 10615 10617
subst 10577 468 10578 10612 10618
subst 10577 10578 10574 10604 10619
subst 10576 483 10574 10620 10617
+ 10581 17
+ 7360 125
+ 10623 110
= 10624 1
+ 5413 482
+ 7360 10541
= 10627 10583
refl 10626
law 10629
subst 10628 482 467 10615 10630
+ 10623 1
+ 7360 126
= 10632 10633
+ 7362 5
+ 10635 1
+ 7362 8
= 10636 10637
all 10638
spec 23 5413 1505
spec 10639 110 10640
spec 10634 17 10641
subst 10625 10626 10574 10631 10642
= 10572 8874
= 7141 126
subst 10645 284 5413 10609 7336
subst 7191 10589 10581 10594 10646
refl 10571
law 10648
subst 10644 285 10581 10647 10649
subst 10573 10622 10574 10643 10650
subst 10573 10574 483 10621 10651
= 10569 8874
refl 10568
law 10654
subst 10653 283 285 1505 10655
subst 10570 10571 483 10652 10656
* 5 281
+ 10658 465
= 1 10569
+ 10658 125
+ 10661 17
+ 7197 281
+ 10663 110
= 10664 1
+ 10658 131
+ 7197 10246
+ 7197 1
= 10667 10668
refl 10666
law 10670
subst 10669 131 465 10285 10671
+ 10663 1
+ 7197 7350
= 10673 10674
+ 7274 5
+ 10676 1
+ 7274 8
= 10677 10678
all 10679
spec 23 10658 1505
spec 10680 125 10681
spec 10675 17 10682
subst 10665 10666 10659 10672 10683
+ 125 10658
spec 7352 10658 7353
= 7189 7350
spec 10607 5 10608
refl 283
law 10689
subst 10687 282 10658 10688 10690
subst 7190 10685 10661 10686 10691
subst 10653 283 10661 10692 10655
subst 10570 10662 10659 10684 10693
subst 10660 10568 10659 10694 10655
+ 465 10658
+ 10251 7197
= 10697 1
+ 17 10661
+ 110 10668
+ 7197 111
= 10700 10701
spec 10262 10658 10263
spec 10702 125 10703
+ 17 10685
+ 281 7197
+ 110 10706
= 10707 111
refl 10705
law 10709
subst 10708 10685 10661 10686 10710
spec 10275 10658 10280
subst 10698 10705 10699 10711 10712
subst 10698 10699 10659 10704 10713
+ 10251 7182
= 10715 10273
refl 466
law 10717
subst 10716 282 10658 10688 10718
+ 1 7182
= 10560 10720
refl 481
law 10722
subst 10721 131 465 10285 10723
subst 10567 466 10696 10719 10724
subst 10567 10696 10659 10714 10725
subst 10567 10659 10568 10695 10726
subst 10567 10568 483 10657 10727
mp 484 10566 10728
intro 10729
mp 10564 10565 10730
intro 10731
mp 10559 1505 10732
intro 10733
gen 10734
mp 288 1505 10735
intro 10736
dne 10737
mp 10549 1505 10738
intro 10739
gen 10740
mp 291 1505 10741
intro 10742
dne 10743
intro 10744
gen 10745
gen 10746
gen 10747
gen 10748
mp 495 10539 10749
intro 10750
+ 383 403
= 10752 435
imp 10753 82
all 10754
imp 10755 82
imp 10756 82
all 10757
imp 10758 82
= 7189 387
imp 10760 82
all 10761
imp 10762 82
spec 10757 5 1505
spec 10761 1 1505
+ 17 283
+ 17 285
= 10766 10767
+ 1 7189
+ 1 7141
= 10769 10770
= 7189 7141
imp 10771 10772
+ 383 7185
+ 1 10774
= 10775 13
= 10774 5
imp 10776 10777
all 10778
spec 46 283 1505
spec 10779 285 10780
spec 10773 17 10781
+ 110 7189
= 10783 1
= 10715 1
= 10605 1
+ 110 7141
= 1 10787
= 10787 1
= 10787 111
refl 10767
law 10791
subst 10790 285 10581 10647 10792
subst 10789 10582 10574 10588 10793
subst 10788 10767 10574 10794 10792
subst 10786 10578 10574 10604 10612
subst 10786 10574 10767 10795 10796
subst 10785 468 10767 10797 1505
= 1 10715
subst 10785 10696 10659 10714 10719
subst 10799 466 10659 10800 10718
= 10783 111
refl 10766
law 10803
subst 10802 283 10661 10692 10804
subst 10784 10699 10659 10704 10805
subst 10784 10659 466 10801 10806
subst 10784 466 10767 10798 10807
mp 10768 10782 10808
mp 286 10765 10809
intro 10810
mp 10763 10764 10811
intro 10812
mp 10759 1505 10813
intro 10814
gen 10815
mp 471 1505 10816
intro 10817
dne 10818
mp 394 1505 10819
intro 10820
gen 10821
mp 474 1505 10822
intro 10823
dne 10824
intro 10825
gen 10826
gen 10827
gen 10828
gen 10829
mp 480 10751 10830
intro 10831
mp 453 1505 1505
intro 10833
intro 10834
mp 455 1505 10835
intro 10836
dne 10837
mp 434 10838 1505
mp 449 1505 1505
intro 10840
intro 10841
mp 451 10839 10842
intro 10843
dne 10844
mp 447 10845 1505
subst 227 1 215 10846 3443
mp 425 1505 1505
intro 10848
intro 10849
mp 427 1505 10850
intro 10851
dne 10852
mp 401 10853 1505
mp 421 1505 1505
intro 10855
intro 10856
mp 423 10854 10857
intro 10858
dne 10859
mp 419 10860 1505
subst 1856 215 1 10847 10861
intro 10862
imp 416 445
imp 445 416
imp 10865 82
imp 10864 10866
+ 17 405
= 10752 10868
imp 10869 82
all 10870
imp 10871 82
imp 10872 82
all 10873
imp 10874 82
+ 351 498
+ 402 501
= 10876 10877
imp 10878 82
all 10879
imp 10880 82
imp 10881 82
all 10882
imp 10883 82
imp 10884 82
all 10885
imp 10886 82
+ 110 501
= 10876 10888
imp 10889 82
all 10890
imp 10891 82
imp 10892 82
all 10893
imp 10894 82
imp 10895 82
all 10896
imp 10897 82
imp 10887 10898
imp 10898 10887
imp 10900 82
imp 10899 10901
imp 10902 82
imp 10875 10903
+ 351 567
+ 125 570
= 10905 10906
imp 10907 82
all 10908
imp 10909 82
imp 10910 82
all 10911
imp 10912 82
imp 10913 82
all 10914
imp 10915 82
= 10905 10095
imp 10917 82
all 10918
imp 10919 82
imp 10920 82
all 10921
imp 10922 82
imp 10923 82
all 10924
imp 10925 82
imp 10916 10926
imp 10926 10916
imp 10928 82
imp 10927 10929
imp 10930 82
imp 537 10931
all 10932
spec 381 125 1505
spec 10933 110 10934
spec 10904 17 10935
mp 394 10936 1505
mp 10865 1505 1505
intro 10938
intro 10939
mp 10867 10937 10940
intro 10941
dne 10942
mp 445 10943 1505
mp 416 1505 10944
intro 10945
mp 447 10863 10946
mp 102 1505 10947
intro 10948
mp 446 1505 1505
intro 10950
intro 10951
mp 451 10839 10952
intro 10953
dne 10954
mp 445 10955 1505
subst 227 1 214 10956 3443
mp 418 1505 1505
intro 10958
intro 10959
mp 423 10854 10960
intro 10961
dne 10962
mp 416 10963 1505
subst 1856 214 1 10957 10964
intro 10965
mp 10864 1505 1505
intro 10967
intro 10968
mp 10867 10937 10969
intro 10970
dne 10971
mp 416 10972 1505
mp 445 10966 10973
mp 102 1505 10974
intro 10975
mp 419 10949 10976
intro 10977
dne 10978
intro 10979
imp 398 432
imp 432 398
imp 10982 82
imp 10981 10983
= 386 281
imp 10985 82
all 10986
imp 10987 82
= 386 5
imp 10989 82
all 10990
imp 10991 82
imp 10988 10992
imp 10992 10988
imp 10994 82
imp 10993 10995
imp 10996 82
imp 10875 10997
= 405 17
imp 10999 82
all 11000
imp 11001 82
= 405 5
imp 11003 82
all 11004
imp 11005 82
imp 11002 11006
imp 11006 11002
imp 11008 82
imp 11007 11009
imp 11010 82
imp 537 11011
all 11012
spec 349 125 1505
spec 11013 110 11014
spec 10998 17 11015
mp 394 11016 1505
mp 10982 1505 1505
intro 11018
intro 11019
mp 10984 11017 11020
intro 11021
dne 11022
mp 432 11023 1505
mp 398 1505 11024
intro 11025
mp 434 10980 11026
mp 102 1505 11027
intro 11028
mp 433 1505 1505
intro 11030
intro 11031
mp 455 1505 11032
intro 11033
dne 11034
mp 432 11035 1505
subst 227 1 0 11036 3443
mp 400 1505 1505
intro 11038
intro 11039
mp 427 1505 11040
intro 11041
dne 11042
mp 398 11043 1505
subst 1856 0 1 11037 11044
intro 11045
mp 10981 1505 1505
intro 11047
intro 11048
mp 10984 11017 11049
intro 11050
dne 11051
mp 398 11052 1505
mp 432 11046 11053
mp 102 1505 11054
intro 11055
mp 401 11029 11056
intro 11057
dne 11058
intro 11059
intro 11060
intro 11061
gen 11062
gen 11063
gen 11064
gen 11065
gen 11066
mp 464 10832 11067
intro 11068
+ 351 384
= 11070 387
imp 11071 82
all 11072
imp 11073 82
imp 11074 82
all 11075
imp 11076 82
imp 11077 82
all 11078
imp 11079 82
spec 11078 1 1505
* 110 110
+ 11082 384
+ 281 386
= 11083 11084
imp 11085 82
all 11086
imp 11087 82
imp 11088 82
all 11089
imp 11090 82
+ 17 386
= 385 11092
imp 11093 82
all 11094
imp 11095 82
imp 11096 82
all 11097
imp 11098 82
= 11083 11092
imp 11100 82
all 11101
imp 11102 82
imp 11103 82
all 11104
imp 11105 82
imp 11099 11106
imp 11091 11107
* 125 125
+ 11109 403
+ 110 405
= 11110 11111
imp 11112 82
all 11113
imp 11114 82
imp 11115 82
all 11116
imp 11117 82
+ 110 403
= 11119 10868
imp 11120 82
all 11121
imp 11122 82
imp 11123 82
all 11124
imp 11125 82
= 11110 10868
imp 11127 82
all 11128
imp 11129 82
imp 11130 82
all 11131
imp 11132 82
imp 11126 11133
imp 11118 11134
all 11135
+ 125 498
= 11137 10888
imp 11138 82
all 11139
imp 11140 82
imp 11141 82
all 11142
imp 11143 82
= 11137 530
imp 11145 82
all 11146
imp 11147 82
imp 11148 82
all 11149
imp 11150 82
imp 537 11151
imp 11144 11152
all 11153
all 11154
* 1 1
spec 313 110 1505
spec 11155 11156 11157
spec 11136 17 11158
spec 11108 5 11159
mp 360 11160 1505
mp 292 11161 1505
mp 370 11081 11162
intro 11163
mp 11080 1505 11164
intro 11165
gen 11166
mp 362 1505 11167
intro 11168
dne 11169
intro 11170
mp 374 1505 11171
= 11070 11084
imp 11173 82
all 11174
imp 11175 82
imp 11176 82
all 11177
imp 11178 82
imp 11179 82
all 11180
imp 11181 82
spec 11180 1 1505
= 293 353
imp 11184 82
all 11185
imp 11186 82
imp 11187 82
all 11188
imp 11189 82
= 11083 387
imp 11191 82
all 11192
imp 11193 82
imp 11194 82
all 11195
imp 11196 82
= 7141 11092
imp 11198 82
all 11199
imp 11200 82
imp 11201 82
all 11202
imp 11203 82
imp 11204 11106
imp 11197 11205
spec 11136 5 11158
spec 11206 17 11207
mp 370 11208 1505
+ 17 384
= 11210 11084
imp 11211 82
all 11212
imp 11213 82
imp 11214 82
all 11215
imp 11216 82
imp 11099 11217
+ 17 403
= 11219 11111
imp 11220 82
all 11221
imp 11222 82
imp 11223 82
all 11224
imp 11225 82
imp 11126 11226
all 11227
spec 337 110 1505
spec 11228 17 11229
spec 11218 5 11230
mp 292 11231 1505
mp 11190 11209 11232
mp 360 11183 11233
intro 11234
mp 11182 1505 11235
intro 11236
gen 11237
mp 372 1505 11238
intro 11239
dne 11240
intro 11241
mp 375 11172 11242
intro 11243
intro 11244
gen 11245
gen 11246
gen 11247
mp 382 11069 11248
intro 11249
= 326 1522
imp 11251 82
all 11252
imp 11253 82
imp 11254 82
all 11255
imp 11256 82
= 1703 1638
imp 11258 82
all 11259
imp 11260 82
imp 11261 82
all 11262
imp 11263 82
= 317 5
imp 11265 82
all 11266
imp 11267 82
imp 11264 11268
spec 279 17 1505
spec 11269 1 11270
= 316 1522
imp 11272 82
all 11273
imp 11274 82
imp 11275 82
all 11276
imp 11277 82
imp 308 301
imp 11190 11279
+ 110 384
= 11281 11092
imp 11282 82
all 11283
imp 11284 82
imp 11285 82
all 11286
imp 11287 82
imp 11288 11204
imp 7149 11289
all 11290
+ 125 403
= 11292 11111
imp 11293 82
all 11294
imp 11295 82
imp 11296 82
all 11297
imp 11298 82
= 11292 10868
imp 11300 82
all 11301
imp 11302 82
imp 11303 82
all 11304
imp 11305 82
imp 11126 11306
imp 11299 11307
all 11308
all 11309
spec 313 17 1505
spec 11310 1 11311
spec 11291 5 11312
spec 11280 0 11313
imp 308 1710
= 11210 7142
imp 11316 82
all 11317
imp 11318 82
imp 11319 82
all 11320
imp 11321 82
imp 11288 11322
all 11323
spec 337 17 1505
spec 11324 5 11325
spec 11315 1 11326
mp 325 11327 1505
mp 334 11314 11328
imp 11268 11264
spec 340 17 1505
spec 11330 5 11331
mp 246 11332 1505
mp 11278 11329 11333
mp 11257 11271 11334
intro 11335
mp 342 1505 11336
spec 11269 5 11270
= 385 7142
imp 11339 82
all 11340
imp 11341 82
imp 11342 82
all 11343
imp 11344 82
imp 11288 11099
imp 11345 11346
all 11347
spec 11310 5 11311
spec 11348 1 11349
spec 310 0 11350
= 1703 285
imp 11352 82
all 11353
imp 11354 82
imp 11355 82
all 11356
imp 11357 82
imp 301 11358
spec 11324 1 11325
spec 11359 5 11360
mp 334 11361 11328
mp 325 11351 11362
spec 11330 1 11331
mp 254 11364 1505
mp 11257 11363 11365
mp 11278 11338 11366
intro 11367
mp 343 11337 11368
intro 11369
intro 11370
gen 11371
gen 11372
gen 11373
mp 350 11250 11374
intro 11375
* 110 0
+ 17 11377
= 11378 266
imp 11379 82
all 11380
imp 11381 82
spec 11276 0 1505
* 17 0
+ 5 11384
+ 0 63
= 11385 11386
spec 11380 1 1505
= 11378 1
= 146 1
+ 0 146
= 1 11391
= 11391 1
+ 0 7211
spec 3 7211 1505
= 11391 2
refl 11386
law 11397
subst 11396 63 7211 7261 11398
subst 11393 11394 7211 11395 11399
subst 11392 11386 7211 11400 11398
subst 11390 7211 11386 11401 7261
= 1 146
refl 63
law 11404
subst 11403 63 5 1505 11405
subst 1856 63 11386 11402 11406
+ 5 0
add0 5
law 11409
= 11378 25
mul0 17
law 11412
refl 11385
law 11414
subst 11411 11384 0 11413 11415
subst 11389 11408 5 11410 11416
subst 11389 5 11386 11407 11417
mp 11387 11388 11418
intro 11419
mp 11382 11383 11420
intro 11421
mp 11278 1505 11422
intro 11423
gen 11424
mp 276 1505 11425
intro 11426
dne 11427
intro 11428
gen 11429
gen 11430
mp 341 11376 11431
intro 11432
= 7141 11084
imp 11434 82
all 11435
imp 11436 82
imp 11437 82
all 11438
imp 11439 82
spec 11438 1 1505
= 318 316
spec 11185 5 1505
* 281 17
+ 125 11444
= 1 11445
refl 316
law 11447
subst 11446 316 318 1505 11448
mp 11442 11443 11449
intro 11450
mp 11187 11441 11451
intro 11452
mp 11440 1505 11453
intro 11454
gen 11455
mp 321 1505 11456
intro 11457
dne 11458
mp 11190 1505 11459
intro 11460
gen 11461
mp 324 1505 11462
intro 11463
dne 11464
intro 11465
gen 11466
gen 11467
gen 11468
mp 338 11433 11469
intro 11470
= 10752 7151
imp 11472 82
all 11473
imp 11474 82
imp 11475 82
all 11476
imp 11477 82
= 510 7160
imp 11479 82
all 11480
imp 11481 82
imp 11482 82
all 11483
imp 11484 82
+ 383 570
= 568 11486
imp 11487 82
all 11488
imp 11489 82
imp 11490 82
all 11491
imp 11492 82
* 497 131
+ 402 11494
= 11495 7160
imp 11496 82
all 11497
imp 11498 82
spec 11491 133 1505
* 402 133
+ 383 11501
* 402 25
+ 125 11503
= 11502 11504
spec 11497 25 1505
= 11495 1
+ 10774 403
* 497 125
+ 402 11509
* 497 17
+ 11510 11511
= 11512 1
+ 281 7392
+ 11514 403
* 497 110
+ 383 11516
+ 11517 11511
= 11518 1
+ 7150 7392
+ 383 11511
+ 11521 11516
= 11522 1
+ 7151 7392
+ 520 11516
= 11525 1
+ 7362 125
+ 7219 11527
* 497 133
+ 281 11529
= 1 11530
= 11530 1
+ 7219 7362
+ 125 11533
* 110 497
+ 1555 11535
+ 281 11536
= 11537 1
+ 125 7362
+ 7219 11539
+ 281 11535
+ 1555 11541
+ 1555 1
= 11542 11543
spec 7352 7362 7353
refl 11540
law 11546
subst 11544 11539 11527 11545 11547
+ 281 11543
+ 1555 7350
= 11549 11550
+ 383 8
+ 383 1
+ 5 11553
= 11552 11554
all 11555
spec 34 125 1505
spec 11556 7219 11557
spec 11551 7362 11558
subst 11538 11540 11528 11548 11559
= 11530 7350
= 11529 1
* 402 42
* 497 10458
= 11564 1
+ 405 7392
+ 498 11516
= 11567 1
+ 7219 7392
+ 1555 11516
= 11570 11543
spec 6690 17 6691
refl 11569
law 11573
subst 11571 7392 7362 11572 11574
+ 1 11516
= 11567 11576
spec 6690 1 6691
refl 11566
law 11579
subst 11577 405 7219 11578 11580
subst 11568 11569 11533 11575 11581
* 497 8
+ 498 501
= 11583 11584
* 566 8
+ 567 570
= 11586 11587
all 11588
spec 67 402 1505
spec 11589 1 11590
spec 11585 17 11591
subst 11565 11566 11533 11582 11592
= 11529 501
refl 11503
law 11595
subst 11594 25 42 10467 11596
subst 11562 11563 11533 11593 11597
refl 11504
law 11599
subst 11561 11503 11533 11598 11600
subst 11532 11534 11528 11560 11601
subst 11531 11504 11528 11602 11600
+ 7219 125
+ 11604 7362
+ 1555 281
+ 11606 11535
= 11607 1
+ 11606 1
= 11609 11550
* 17 566
+ 11611 5
+ 11612 1
+ 11611 8
= 11613 11614
all 11615
spec 23 7219 1505
spec 11616 125 11617
spec 11610 7362 11618
subst 11608 11540 11528 11548 11619
+ 11604 7392
+ 11606 11516
= 11622 11609
refl 11621
law 11624
subst 11623 7392 7362 11572 11625
= 11525 11576
= 520 1
+ 125 7219
spec 7352 7219 7353
= 520 7350
refl 7151
law 11632
subst 11631 405 7219 11578 11633
subst 11628 11629 11604 11630 11634
refl 11524
law 11636
subst 11627 7151 11604 11635 11637
subst 11526 11621 11605 11626 11638
subst 11526 11605 11528 11620 11639
subst 11526 11528 11504 11603 11640
= 11522 11576
refl 11520
law 11643
subst 11642 7150 7151 1505 11644
subst 11523 11524 11504 11641 11645
+ 7362 281
+ 7228 11647
= 1 11522
+ 7228 281
+ 11650 7362
* 17 497
+ 11652 383
+ 11653 11535
= 11654 1
+ 281 7362
+ 7228 11656
+ 383 11535
+ 11652 11658
+ 11652 1
= 11659 11660
+ 1 383
= 11553 11662
spec 15 281 1505
spec 11663 7362 11664
refl 11657
law 11666
subst 11661 11656 11647 11665 11667
+ 11653 1
+ 11652 11553
= 11669 11670
* 110 566
+ 11672 5
+ 11673 1
+ 11672 8
= 11674 11675
all 11676
spec 23 7228 1505
spec 11677 281 11678
spec 11671 7362 11679
subst 11655 11657 11648 11668 11680
+ 11650 7392
+ 11653 11516
= 11683 11669
refl 11682
law 11685
subst 11684 7392 7362 11572 11686
= 11521 1
+ 281 7228
spec 11663 7228 11664
= 11521 11553
spec 6690 5 6691
refl 7150
law 11693
subst 11691 403 7228 11692 11694
subst 11688 11689 11650 11690 11695
subst 11642 7150 11650 11696 11644
subst 11523 11682 11651 11687 11697
subst 11523 11651 11648 11681 11698
subst 11649 11520 11648 11699 11644
+ 11647 7228
+ 11535 383
+ 11702 11652
= 11703 1
+ 7362 11650
+ 11535 11660
+ 11535 1
+ 11652 11707
= 11706 11708
* 125 566
+ 11710 8
+ 11710 1
+ 5 11712
= 11711 11713
all 11714
spec 34 7362 1505
spec 11715 7228 11716
spec 11709 281 11717
+ 7362 11689
+ 383 11652
+ 11535 11720
= 11721 11707
refl 11719
law 11723
subst 11722 11689 11650 11690 11724
+ 11702 1
+ 11535 11553
= 11726 11727
+ 11710 5
+ 11729 1
= 11730 11711
all 11731
spec 23 7362 1505
spec 11732 281 11733
spec 11728 7228 11734
subst 11704 11719 11705 11725 11735
subst 11704 11705 11648 11718 11736
+ 11647 403
+ 11702 11511
= 11739 11726
refl 11738
law 11741
subst 11740 403 7228 11692 11742
+ 1 11511
= 11518 11744
= 11517 1
= 11517 11553
refl 11514
law 11748
subst 11747 7392 7362 11572 11749
subst 11746 11656 11647 11665 11750
refl 11515
law 11752
subst 11745 11514 11647 11751 11753
subst 11519 11738 11701 11743 11754
subst 11519 11701 11648 11737 11755
subst 11519 11648 11520 11700 11756
subst 11519 11520 11504 11646 11757
= 11512 11744
refl 11508
law 11760
subst 11759 10774 11514 1505 11761
subst 11513 11515 11504 11758 11762
+ 7274 383
+ 7228 11764
= 1 11512
+ 11764 7228
* 125 497
+ 11768 402
+ 11769 11652
= 11770 1
+ 7228 383
+ 7274 11772
+ 11768 11660
+ 11768 1
+ 11652 11775
= 11774 11776
* 281 566
+ 11778 8
+ 11778 1
+ 5 11780
= 11779 11781
all 11782
spec 34 7274 1505
spec 11783 7228 11784
spec 11777 383 11785
+ 383 7228
+ 7274 11787
+ 402 11652
+ 11768 11789
= 11790 11775
+ 1 402
= 8050 11792
spec 15 383 1505
spec 11793 7228 11794
refl 11788
law 11796
subst 11791 11787 11772 11795 11797
+ 11769 1
+ 11768 8050
= 11799 11800
+ 11778 5
+ 11802 1
= 11803 11779
all 11804
spec 23 7274 1505
spec 11805 383 11806
spec 11801 7228 11807
subst 11771 11788 11773 11798 11808
subst 11771 11773 11765 11786 11809
+ 11764 403
+ 11769 11511
= 11812 11799
refl 11811
law 11814
subst 11813 403 7228 11692 11815
= 11510 1
+ 383 7274
spec 11793 7274 11794
= 11510 8050
spec 6690 110 6691
refl 10774
law 11822
subst 11820 7185 7274 11821 11823
subst 11817 11818 11764 11819 11824
subst 11759 10774 11764 11825 11761
subst 11513 11811 11767 11816 11826
subst 11513 11767 11765 11810 11827
subst 11766 11508 11765 11828 11761
+ 7228 7274
+ 383 11830
+ 11652 11768
+ 402 11832
= 11833 1
+ 7228 11818
+ 402 11768
+ 11652 11836
= 11837 11660
refl 11835
law 11839
subst 11838 11818 11764 11819 11840
+ 402 11660
+ 11652 8050
= 11842 11843
+ 497 8
+ 5 8059
= 11845 11846
all 11847
spec 34 383 1505
spec 11848 7228 11849
spec 11844 7274 11850
subst 11834 11835 11765 11841 11851
= 11495 8050
= 11494 1
* 402 10458
* 497 465
= 11856 1
+ 403 7185
+ 11511 11509
= 11859 1
+ 7228 7185
+ 11652 11509
= 11862 11660
refl 11861
law 11864
subst 11863 7185 7274 11821 11865
+ 1 11509
= 11859 11867
refl 11858
law 11869
subst 11868 403 7228 11692 11870
subst 11860 11861 11830 11866 11871
* 497 25
+ 11511 501
= 11873 11874
spec 11589 5 11590
spec 11875 110 11876
subst 11857 11858 11830 11872 11877
= 11494 501
spec 7206 5 7207
refl 11501
law 11881
subst 11879 133 10458 11880 11882
subst 11854 11855 11830 11878 11883
refl 11502
law 11885
subst 11853 11501 11830 11884 11886
subst 11507 11831 11765 11852 11887
subst 11507 11765 11508 11829 11888
subst 11507 11508 11504 11763 11889
mp 11505 11506 11890
intro 11891
mp 11499 11500 11892
intro 11893
mp 11493 1505 11894
intro 11895
gen 11896
mp 7154 1505 11897
intro 11898
dne 11899
mp 11485 1505 11900
intro 11901
gen 11902
mp 7157 1505 11903
intro 11904
dne 11905
mp 11478 1505 11906
intro 11907
gen 11908
mp 288 1505 11909
intro 11910
dne 11911
mp 11345 1505 11912
intro 11913
gen 11914
mp 291 1505 11915
intro 11916
dne 11917
intro 11918
intro 11919
gen 11920
gen 11921
gen 11922
gen 11923
mp 314 11471 11924
intro 11925
+ 110 144
= 317 11927
imp 11928 82
all 11929
imp 11930 82
= 317 144
imp 11932 82
all 11933
imp 11934 82
= 284 5
imp 11936 82
all 11937
imp 11938 82
= 284 10241
imp 11940 82
all 11941
imp 11942 82
imp 11943 398
imp 11939 11944
= 386 18
imp 11946 82
all 11947
imp 11948 82
= 386 17
imp 11950 82
all 11951
imp 11952 82
imp 11949 11953
imp 10992 11954
all 11955
spec 263 110 1505
spec 11956 17 11957
spec 11945 146 11958
= 146 146
spec 11933 5 1505
refl 146
law 11962
mp 11960 11961 11963
intro 11964
mp 11935 11959 11965
= 242 265
spec 11929 1 1505
= 315 1
= 1 11927
refl 265
law 11971
subst 11970 265 266 1505 11972
+ 0 315
= 1 11974
= 11974 1
+ 0 7237
spec 3 7237 1505
= 11974 2
* 1 125
= 317 11980
spec 59 110 1505
spec 11981 1 11982
refl 266
law 11984
subst 11979 242 7237 11983 11985
subst 11976 11977 7237 11978 11986
subst 11975 266 7237 11987 11985
subst 11969 7237 266 11988 11983
subst 11969 266 265 11973 11989
mp 11967 11968 11990
intro 11991
mp 11931 11966 11992
mp 1316 1505 11993
intro 11994
gen 11995
mp 269 1505 11996
intro 11997
dne 11998
mp 246 1505 11999
intro 12000
gen 12001
mp 272 1505 12002
intro 12003
dne 12004
intro 12005
gen 12006
gen 12007
mp 280 11926 12008
intro 12009
+ 5 17
= 242 12011
imp 12012 82
all 12013
imp 12014 82
= 317 17
imp 12016 82
all 12017
imp 12018 82
= 317 18
imp 12020 82
all 12021
imp 12022 82
imp 12023 11268
imp 12019 12024
= 284 17
imp 12026 82
all 12027
imp 12028 82
= 284 18
imp 12030 82
all 12031
imp 12032 82
imp 12033 11939
imp 12029 12034
all 12035
spec 258 17 1505
spec 12036 1 12037
spec 12025 5 12038
mp 254 12039 1505
= 25 42
spec 15 5 1505
spec 12041 1 12042
subst 11268 8 13 12043 1505
mp 12015 12040 12044
intro 12045
intro 12046
gen 12047
gen 12048
gen 12049
mp 264 12010 12050
intro 12051
= 317 482
imp 12053 82
all 12054
+ 10541 1
= 12056 125
imp 12057 82
all 12058
imp 12059 82
refl 17
law 12061
subst 1514 17 0 1505 12062
spec 85 125 1505
subst 10992 0 17 12063 12064
intro 12065
= 111 0
imp 12067 82
all 12068
imp 12069 82
spec 240 17 1505
+ 0 125
= 10598 12072
imp 12073 82
all 12074
imp 12075 82
+ 0 5
= 10276 12077
imp 12078 82
all 12079
imp 12080 82
= 126 0
imp 12082 82
all 12083
imp 12084 82
imp 12081 12085
+ 10441 1
= 12087 18
imp 12088 82
all 12089
imp 12090 82
= 7350 17
imp 12092 82
all 12093
imp 12094 82
imp 12091 12095
all 12096
spec 164 17 1505
spec 12097 0 12098
spec 12086 110 12099
= 12056 12072
imp 12101 82
all 12102
imp 12103 82
= 10598 10541
imp 12105 82
all 12106
imp 12107 82
+ 125 281
+ 12109 1
= 12110 10551
imp 12111 82
all 12112
imp 12113 82
+ 10551 1
= 12115 5
imp 12116 82
all 12117
imp 12118 82
= 12110 5
imp 12120 82
all 12121
imp 12122 82
imp 12119 12123
imp 12114 12124
+ 0 110
+ 500 1
= 12127 17
imp 12128 82
all 12129
imp 12130 82
= 12127 5
imp 12132 82
all 12133
imp 12134 82
imp 106 12135
imp 12131 12136
all 12137
spec 123 467 1505
spec 12138 482 12139
spec 12125 12126 12140
= 467 482
= 10420 1
imp 12143 12123
spec 108 467 1505
spec 12144 482 12145
= 1 10541
refl 482
law 12148
subst 12147 482 467 10615 12149
mp 12142 12146 12150
mp 12108 12141 12151
= 126 12072
imp 12153 82
all 12154
imp 12155 82
= 12115 281
imp 12157 82
all 12158
imp 12159 82
= 7350 5
imp 12161 82
all 12162
imp 12163 82
imp 12164 12119
imp 12160 12165
+ 383 281
+ 12167 1
= 12168 17
imp 12169 82
all 12170
imp 12171 82
= 12168 5
imp 12173 82
all 12174
imp 12175 82
imp 106 12176
imp 12172 12177
all 12178
spec 123 482 1505
spec 12179 110 12180
spec 12166 12126 12181
mp 12060 12182 1505
= 110 12126
imp 9561 12164
spec 108 110 1505
spec 12185 12126 12186
= 1 12072
spec 3 110 1505
refl 12126
law 12190
subst 12188 12126 110 12189 12191
mp 12184 12187 12192
mp 12156 12183 12193
mp 12104 12152 12194
mp 12076 12100 12195
mp 12070 12071 12196
mp 583 12066 12197
intro 12198
+ 282 1
= 12200 125
imp 12201 82
all 12202
imp 12203 82
= 12056 282
imp 12205 82
all 12206
imp 12207 82
= 12115 7182
imp 12209 82
all 12210
imp 12211 82
+ 7182 1
= 12213 5
imp 12214 82
all 12215
imp 12216 82
imp 12217 12119
imp 12212 12218
spec 12179 317 12180
spec 12219 110 12220
= 482 317
= 10541 1
imp 12223 12119
spec 108 482 1505
spec 12224 317 12225
= 1 282
refl 317
law 12228
subst 12227 317 482 1505 12229
mp 12222 12226 12230
mp 12208 12221 12231
+ 11444 1
= 12233 125
imp 12234 82
all 12235
imp 12236 82
= 12200 11444
imp 12238 82
all 12239
imp 12240 82
* 383 110
= 12213 12242
imp 12243 82
all 12244
imp 12245 82
+ 12242 1
= 12247 5
imp 12248 82
all 12249
imp 12250 82
imp 12251 12217
imp 12246 12252
+ 7185 1
= 12254 17
imp 12255 82
all 12256
imp 12257 82
= 12254 5
imp 12259 82
all 12260
imp 12261 82
imp 106 12262
imp 12258 12263
all 12264
spec 123 317 1505
spec 12265 315 12266
spec 12253 110 12267
= 7350 281
imp 12269 82
all 12270
imp 12271 82
= 11553 383
imp 12273 82
all 12274
imp 12275 82
= 12213 384
imp 12277 82
all 12278
imp 12279 82
imp 106 12280
imp 12276 12281
= 8050 402
imp 12283 82
all 12284
imp 12285 82
+ 7392 1
= 12287 403
imp 12288 82
all 12289
imp 12290 82
imp 106 12291
imp 12286 12292
all 12293
= 8059 110
imp 12295 82
all 12296
imp 12297 82
+ 11511 1
= 12299 146
imp 12300 82
all 12301
imp 12302 82
imp 106 12303
imp 12298 12304
all 12305
all 12306
spec 155 125 1505
spec 12307 125 12308
spec 12294 1 12309
spec 12282 5 12310
spec 90 125 1505
mp 12272 12311 12312
mp 202 12313 9427
mp 12241 12268 12314
= 315 110
= 11444 1
imp 12317 12251
spec 108 315 1505
spec 12318 110 12319
mp 12316 12320 1505
mp 12237 12315 12321
mp 12204 12232 12322
mp 12060 12199 12323
mp 432 1505 12324
intro 12325
= 386 125
imp 12327 82
all 12328
imp 12329 82
spec 12328 1 1505
= 353 10541
= 10613 7205
= 384 125
imp 12333 12334
+ 1 7392
= 12336 13
= 7392 5
imp 12337 12338
all 12339
spec 46 284 1505
spec 12340 110 12341
spec 12335 125 12342
= 385 1
+ 11444 284
+ 12242 384
= 12346 1
* 281 25
* 383 133
= 12349 1
= 12349 386
refl 12348
law 12352
subst 12351 25 5 1505 12353
subst 12350 282 10541 1505 12354
= 1 12349
* 383 111
+ 12242 386
= 12357 12358
* 402 8
+ 403 405
= 12360 12361
all 12362
spec 67 281 1505
spec 12363 17 12364
spec 12359 1 12365
subst 12356 12348 12345 12366 12353
subst 12347 12348 10541 12355 12367
= 385 10613
= 1 12242
refl 11444
law 12371
subst 12370 11444 125 1505 12372
refl 353
law 12374
subst 12369 125 11444 12373 12375
subst 12344 12345 10541 12368 12376
mp 12332 12343 12377
mp 429 12331 12378
intro 12379
mp 12330 1505 12380
intro 12381
gen 12382
mp 105 1505 12383
intro 12384
dne 12385
mp 432 1505 12386
intro 12387
mp 198 12326 12388
intro 12389
dne 12390
mp 432 1505 12391
intro 12392
gen 12393
mp 12055 1505 12394
intro 12395
dne 12396
mp 12019 1505 12397
intro 12398
gen 12399
mp 245 1505 12400
intro 12401
dne 12402
intro 12403
intro 12404
gen 12405
gen 12406
gen 12407
mp 259 12052 12408
intro 12409
spec 212 1 1505
spec 211 0 12411
mp 239 12412 1505
spec 95 1 1505
mp 95 12413 12414
intro 12415
gen 12416
mp 241 12410 12417
intro 12418
= 0 1
= 1533 5
imp 12421 82
all 12422
imp 12423 82
imp 12420 82
imp 12424 12425
spec 187 0 1505
spec 12426 1 12427
imp 220 12424
imp 1537 12429
= 1533 17
imp 12431 82
all 12432
imp 12433 82
imp 106 12424
imp 12434 12435
all 12436
spec 123 214 1505
spec 12437 215 12438
spec 12430 1 12439
spec 100 214 1505
mp 1537 12440 12441
mp 220 1505 1505
intro 12443
intro 12444
mp 232 1505 12445
intro 12446
dne 12447
mp 220 12442 12448
mp 12424 12428 12449
subst 227 1 0 1505 3443
mp 12420 12450 12451
intro 12452
intro 12453
gen 12454
mp 235 12419 12455
intro 12456
= 167 17
imp 12458 82
all 12459
imp 12460 82
spec 179 5 1505
spec 7541 1 7542
spec 8071 5 12463
imp 1856 82
imp 12465 7528
imp 119 12466
spec 208 5 1505
spec 12467 1 12468
mp 106 12469 1505
mp 185 12470 1505
mp 184 12464 12471
mp 202 12472 1505
mp 12461 12462 12473
intro 12474
dne 12475
intro 12476
intro 12477
gen 12478
gen 12479
mp 213 12457 12480
intro 12481
spec 196 1 1505
mp 190 12483 1505
= 673 110
imp 12485 82
all 12486
imp 12487 82
spec 12486 1 1505
+ 672 5
= 12490 1
= 1 131
refl 133
law 12493
subst 12492 133 17 1505 12494
subst 1514 17 133 12495 12062
= 12490 126
subst 8891 5 191 1505 9017
+ 214 8874
+ 110 191
+ 125 6
= 1 12501
= 12501 1
+ 110 1533
+ 214 5
+ 125 12505
= 12506 1
+ 214 111
+ 214 10241
= 12509 1533
spec 7206 1 7207
refl 12508
law 12512
subst 12510 111 8874 12511 12513
+ 125 1533
+ 214 126
= 12515 12516
+ 281 8
+ 5 7350
= 12518 12519
all 12520
spec 34 110 1505
spec 12521 214 12522
spec 12517 1 12523
subst 12507 12508 12499 12514 12524
= 12501 126
= 6 1
+ 1 214
spec 15 1 1505
spec 14 214 12529
+ 5 214
= 1 12531
= 12531 1
+ 1 0
s 12534
s 11408
= 12536 191
add0 1
law 12538
refl 12535
law 12540
subst 12537 12534 1 12539 12541
addS 1 0
law 12543
subst 12533 12535 191 12542 12544
refl 12528
law 12546
subst 12532 12528 191 12545 12547
subst 12527 12528 1533 12530 12548
refl 12500
law 12550
subst 12526 191 1533 12549 12551
subst 12503 12504 12499 12525 12552
subst 12502 12500 12499 12553 12551
+ 214 110
+ 12555 1
+ 214 125
+ 12557 5
= 12558 1
+ 12557 1
= 12560 12516
+ 12505 1
+ 214 8
= 12562 12563
all 12564
spec 23 214 1505
spec 12565 110 12566
spec 12561 1 12567
subst 12559 12508 12499 12514 12568
= 12490 13
= 672 1
+ 110 214
spec 7206 214 7207
+ 125 214
= 1 12574
= 12574 1
+ 110 0
s 12577
+ 125 0
s 12579
= 12580 191
add0 110
law 12582
refl 12578
law 12584
subst 12581 12577 110 12583 12585
addS 110 0
law 12587
subst 12576 12578 694 12586 12588
refl 12572
law 12590
subst 12575 12572 694 12589 12591
subst 12571 12572 12555 12573 12592
refl 804
law 12594
subst 12570 694 12555 12593 12595
subst 12491 12556 12499 12569 12596
subst 12491 12499 12500 12554 12597
subst 12497 191 5 12498 12598
subst 12491 133 17 12496 12599
mp 8066 12489 12600
intro 12601
mp 12488 1505 12602
intro 12603
gen 12604
mp 194 12484 12605
intro 12606
dne 12607
mp 8069 1505 12608
intro 12609
= 110 111
= 1 12577
+ 17 0
add0 17
law 12614
refl 12613
law 12616
subst 12612 12613 17 12615 12617
subst 12611 0 1 12451 12618
subst 8587 25 5 1505 12619
mp 37 1505 12620
intro 12621
dne 12622
mp 8069 1505 12623
intro 12624
mp 190 12610 12625
intro 12626
dne 12627
mp 8069 1505 12628
intro 12629
gen 12630
mp 105 1505 12631
intro 12632
dne 12633
intro 12634
intro 12635
gen 12636
gen 12637
mp 209 12482 12638
intro 12639
imp 184 82
= 8 166
imp 12642 82
all 12643
imp 12644 82
imp 12641 12645
all 12646
imp 204 12647
all 12648
imp 95 82
imp 12650 239
all 12651
ind 204
mp 95 1505 12414
intro 12654
dne 12655
intro 12656
gen 12657
mp 12652 12653 12658
= 25 694
imp 12660 82
all 12661
imp 12662 82
= 8 672
imp 12664 82
all 12665
imp 12666 82
spec 173 1 1505
spec 172 17 12668
imp 7524 82
= 8 125
imp 12671 82
all 12672
imp 12673 82
imp 12670 12674
spec 12675 1 1505
= 673 6
imp 12677 82
all 12678
imp 12679 82
imp 7524 12680
spec 173 17 1505
spec 12681 1 12682
mp 119 12683 1505
subst 7538 191 5 12498 12684
mp 8069 1505 12685
intro 12686
mp 9423 12676 12687
mp 8895 12669 12688
subst 12667 191 5 12498 12689
mp 12663 1505 12690
intro 12691
gen 12692
mp 194 12484 12693
intro 12694
dne 12695
mp 12645 1505 12696
intro 12697
= 8 694
imp 12699 82
all 12700
imp 12701 82
spec 95 6 1505
subst 12702 0 1 12451 12703
mp 12645 1505 12704
intro 12705
mp 190 12698 12706
intro 12707
dne 12708
intro 12709
gen 12710
intro 12711
gen 12712
mp 12649 12659 12713
mp 205 12640 12714
intro 12715
= 191 0
imp 12717 82
= 6 191
imp 12719 82
all 12720
imp 12721 82
imp 12718 12722
imp 196 12723
all 12724
= 0 0
imp 12726 82
= 0 191
imp 12728 82
all 12729
imp 12730 82
imp 12727 12731
ind 196
refl 0
law 12734
mp 12726 1505 12735
intro 12736
dne 12737
intro 12738
mp 12732 12733 12739
= 191 191
spec 12720 1 1505
refl 191
law 12743
mp 12741 12742 12744
intro 12745
intro 12746
intro 12747
gen 12748
mp 12725 12740 12749
mp 197 12716 12750
intro 12751
mp 184 12464 1505
spec 108 1 1505
spec 107 5 12754
subst 8891 5 1 1505 9017
mp 227 12755 12756
mp 202 12753 12757
mp 12461 12462 12758
intro 12759
intro 12760
gen 12761
gen 12762
mp 188 12752 12763
intro 12764
nz 1
law 12766
+ 5 191
= 12768 11408
+ 1 6
= 12770 12534
= 6 0
imp 12771 12772
+ 1 166
= 12774 13
= 166 5
imp 12775 12776
all 12777
spec 46 191 1505
spec 12778 0 12779
spec 12773 5 12780
+ 17 6
= 12782 1
+ 166 5
= 12784 1
= 1 12613
refl 11408
law 12787
subst 12786 11408 5 11410 12788
subst 12785 5 11408 12789 1505
+ 214 13
= 1 12784
+ 1651 5
= 12793 1
+ 214 18
= 12795 1533
refl 12563
law 12797
subst 12796 8 13 12043 12798
+ 1651 1
+ 214 25
= 12800 12801
spec 12565 5 12566
spec 12802 1 12803
subst 12794 12563 12791 12799 12804
= 12784 13
= 166 1
spec 12041 214 12042
+ 17 214
= 1 12809
= 12809 1
s 12613
= 12812 191
refl 12536
law 12814
subst 12813 11408 5 11410 12815
addS 5 0
law 12817
subst 12811 12536 6 12816 12818
refl 12531
law 12820
subst 12810 12531 6 12819 12821
subst 12807 12531 12505 12808 12822
refl 7
law 12824
subst 12806 6 12505 12823 12825
subst 12785 12562 12791 12805 12826
subst 12792 7 12791 12827 12825
+ 5 1533
+ 17 12505
= 12830 1
+ 17 1533
= 12832 12801
all 10437
spec 34 5 1505
spec 12834 214 12835
spec 12833 1 12836
subst 12831 12563 12791 12799 12837
= 12782 25
refl 12768
law 12840
subst 12839 191 1533 12549 12841
subst 12783 12829 12791 12838 12842
subst 12783 12791 7 12828 12843
subst 12783 7 11408 12790 12844
mp 12769 12781 12845
mp 12717 12767 12846
mp 82 1505 12847
intro 12848
gen 12849
mp 177 1505 12850
intro 12851
dne 12852
intro 12853
gen 12854
mp 180 12765 12855
intro 12856
= 804 166
imp 12858 82
all 12859
imp 12860 82
spec 12859 1 1505
+ 694 5
= 12863 191
= 1 133
refl 25
law 12866
subst 12865 25 5 1505 12867
subst 8891 5 25 12868 9017
= 12863 1
+ 214 42
s 25
s 133
= 1 12873
= 12873 1
+ 42 214
+ 10458 214
= 12877 1
+ 1 1651
= 12829 12563
spec 34 1 1505
spec 33 214 12881
spec 12880 17 12882
+ 1 12809
+ 5 12572
= 12885 8
spec 10465 214 10466
refl 12884
law 12888
subst 12886 12809 1651 12887 12889
spec 10460 214 10462
subst 12878 12884 12879 12890 12891
subst 12878 12879 12871 12883 12892
s 42
= 1 12877
+ 42 0
s 12896
+ 10458 0
s 12898
= 12899 191
add0 42
law 12901
refl 12897
law 12903
subst 12900 12896 42 12902 12904
addS 42 0
law 12906
subst 12878 12897 12894 12905 12907
refl 12876
law 12909
subst 12895 12876 12894 12908 12910
= 12873 191
refl 12872
law 12913
subst 12912 25 42 10467 12914
subst 12875 12894 12876 12911 12915
subst 12875 12876 12871 12893 12916
subst 12874 12872 12871 12917 12914
+ 12555 5
= 12919 1
+ 214 133
= 12921 1533
refl 12801
law 12923
subst 12922 25 42 10467 12924
= 12556 12508
spec 12565 17 12566
spec 12926 1 12927
subst 12920 12801 12871 12925 12928
= 12863 13
= 694 1
= 1 12572
= 12572 1
= 12578 191
refl 12812
law 12935
subst 12934 12613 17 12615 12936
addS 17 0
law 12938
subst 12933 12812 166 12937 12939
refl 12809
law 12941
subst 12932 12809 166 12940 12942
subst 12931 12809 1651 12887 12943
refl 167
law 12945
subst 12930 166 1651 12944 12946
subst 12870 12800 12871 12929 12947
subst 12870 12871 12872 12918 12948
subst 12864 25 5 12869 12949
mp 168 12862 12950
intro 12951
mp 12861 1505 12952
intro 12953
gen 12954
mp 105 1505 12955
intro 12956
dne 12957
intro 12958
gen 12959
gen 12960
mp 174 12857 12961
intro 12962
spec 128 1 1505
+ 111 5
= 12965 18
= 10276 111
= 10241 110
imp 12967 12968
+ 625 1
= 12970 8
= 625 5
imp 12971 12972
all 12973
spec 40 111 1505
spec 12974 17 12975
spec 12969 5 12976
= 10242 1
+ 1 10458
= 1 10206
= 10206 1
= 10250 1
+ 5 8874
spec 12834 1 12835
spec 32 110 12984
= 10266 25
refl 10436
law 12987
subst 12986 111 8874 12511 12988
= 10432 10440
spec 10305 110 10306
spec 12990 1 12991
subst 12982 10436 12983 12989 12992
subst 12982 12983 12979 12985 12993
= 10206 13
refl 157
law 12996
subst 12995 133 10458 11880 12997
subst 12981 10459 12979 12994 12998
subst 12980 157 12979 12999 12997
+ 8874 5
= 10291 1
+ 1 133
= 10294 8
refl 13003
law 13005
subst 13004 133 10458 11880 13006
+ 10254 1
= 13008 10260
spec 22 110 10461
spec 13009 5 13010
subst 13002 13003 12979 13007 13011
= 10242 42
refl 12965
law 13014
subst 13013 111 8874 12511 13015
subst 12978 13001 12979 13012 13016
subst 12978 12979 157 13000 13017
subst 12978 157 18 1505 13018
mp 12966 12977 13019
mp 112 12964 13020
intro 13021
mp 130 1505 13022
intro 13023
gen 13024
mp 160 1505 13025
intro 13026
dne 13027
intro 13028
gen 13029
gen 13030
gen 13031
mp 165 12963 13032
intro 13033
* 281 110
+ 13035 1
= 13036 144
imp 13037 82
all 13038
imp 13039 82
* 383 125
+ 13041 1
= 13042 13035
imp 13043 82
all 13044
imp 13045 82
+ 7213 317
+ 13035 13047
= 13048 144
spec 13044 13047 1505
* 17 125
+ 13051 57
+ 13041 13052
= 13053 7237
= 1 1827
refl 10441
law 13056
subst 13055 10441 125 1505 13057
subst 6389 125 10441 13058 6704
* 1827 5
+ 13051 13060
+ 13041 13061
* 1827 1
= 13062 13063
= 1 10241
refl 111
law 13066
subst 13065 111 17 1505 13067
subst 1514 17 111 13068 12062
= 13062 1
* 110 281
+ 7213 13071
+ 5413 13072
+ 57 13073
* 10441 111
* 1827 10241
= 1 13076
= 13076 1
+ 5 281
* 13079 8874
+ 17 383
* 13081 10254
= 13082 1
+ 57 7213
+ 5413 13071
+ 13084 13085
+ 7365 13051
* 125 383
+ 7360 13088
+ 13087 13089
= 13090 1
+ 7213 13085
+ 57 13092
+ 13051 13089
+ 7365 13094
+ 7365 1
= 13095 13096
+ 13051 10583
+ 13051 1
+ 7360 13099
= 13098 13100
+ 13071 8
+ 13071 1
+ 5 13103
= 13102 13104
all 13105
spec 34 7213 1505
spec 13106 5413 13107
spec 13101 13071 13108
refl 13093
law 13110
subst 13097 13092 13073 13109 13111
+ 13087 1
+ 7365 13099
= 13113 13114
+ 7367 5
+ 13116 1
+ 7367 8
= 13117 13118
all 13119
spec 23 57 1505
spec 13120 7213 13121
spec 13115 13085 13122
subst 13091 13093 13074 13112 13123
* 5 8874
* 281 8874
+ 13125 13126
* 17 10254
* 383 10254
+ 13128 13129
= 13130 1
+ 13084 13126
+ 13087 13129
= 13133 13113
= 13129 1
+ 284 13035
+ 384 13041
= 13137 1
+ 5413 13035
+ 7360 13041
= 13140 10583
spec 10607 110 10608
refl 13139
law 13143
subst 13141 13035 13071 13142 13144
+ 1 13041
= 13137 13146
refl 13136
law 13148
subst 13147 284 5413 10609 13149
subst 13138 13139 13085 13145 13150
* 383 8
+ 384 386
= 13152 13153
spec 12363 1 12364
spec 13154 110 13155
subst 13135 13136 13085 13151 13156
refl 13132
law 13158
subst 13134 13126 13085 13157 13159
+ 1 13129
= 13130 13161
= 13128 1
+ 52 7213
+ 62 13051
+ 1 13051
= 13165 13166
= 63 7211
spec 59 5 1505
spec 13168 1 13169
refl 13164
law 13171
subst 13167 52 57 13170 13172
* 110 8
+ 146 242
= 13174 13175
all 13176
spec 67 5 1505
spec 13177 1 13178
spec 65 110 13179
subst 13163 13164 13084 13173 13180
refl 13127
law 13182
subst 13162 13125 13084 13181 13183
subst 13131 13132 13086 13160 13184
* 13081 1
+ 63 386
= 13186 13187
* 133 1
+ 242 52
= 13189 13190
all 13191
spec 73 5 1505
spec 13192 281 13193
spec 13188 8874 13194
subst 13083 13127 13086 13185 13195
subst 13083 13086 13074 13124 13196
* 13079 111
* 13081 10241
= 13199 13186
refl 13198
law 13201
subst 13200 111 8874 12511 13202
* 1 10241
= 13076 13204
spec 11663 5 11664
refl 13075
law 13207
subst 13205 10441 13079 13206 13208
subst 13078 13198 13080 13203 13209
subst 13078 13080 13074 13197 13210
subst 13077 13075 13074 13211 13208
+ 5413 7213
+ 57 13213
+ 13071 13214
+ 7360 13051
+ 7365 13216
+ 13088 13217
= 13218 1
+ 13071 13213
+ 57 13220
+ 13088 13216
+ 7365 13222
= 13223 13096
= 13222 1
+ 13071 7213
+ 5413 13226
+ 13088 13051
+ 7360 13228
= 13229 10583
+ 13088 1
+ 1 13088
= 13231 13232
spec 15 13071 1505
spec 13233 7213 13234
refl 13227
law 13236
subst 13230 13226 13072 13235 13237
+ 13088 10583
+ 7360 13231
= 13239 13240
* 281 402
+ 13242 8
+ 13242 1
+ 5 13244
= 13243 13245
all 13246
spec 34 13071 1505
spec 13247 5413 13248
spec 13241 7213 13249
subst 13225 13227 13073 13238 13250
refl 13221
law 13252
subst 13224 13220 13073 13251 13253
+ 13088 13096
+ 7365 13231
= 13255 13256
spec 13247 57 13248
spec 13257 13213 13258
subst 13219 13221 13074 13254 13259
* 10441 1
+ 7213 13261
+ 13071 13262
+ 13088 13061
= 13264 13231
= 13061 1
+ 57 5413
+ 7213 13267
+ 7365 7360
+ 13051 13269
= 13270 1
+ 7213 5413
+ 57 13272
+ 13051 7360
+ 7365 13274
= 13275 13096
= 13099 13166
spec 15 7213 1505
spec 13277 5413 13278
refl 13273
law 13280
subst 13276 13272 13213 13279 13281
+ 13051 13096
= 13283 13114
spec 13106 57 13107
spec 13284 5413 13285
subst 13271 13273 13214 13282 13286
= 13061 13099
= 13060 1
* 13079 1
* 13081 5
= 13291 1
+ 52 284
+ 62 384
= 13294 1
+ 57 284
+ 7365 384
= 13297 13096
refl 13296
law 13299
subst 13298 284 5413 10609 13300
= 13294 10613
refl 13293
law 13303
subst 13302 52 57 13170 13304
subst 13295 13296 13267 13301 13305
spec 13188 1 13194
subst 13292 13293 13267 13306 13307
= 13060 57
refl 13261
law 13310
subst 13309 10441 13079 13206 13311
subst 13289 13290 13267 13308 13312
refl 13262
law 13314
subst 13288 13261 13267 13313 13315
subst 13266 13268 13214 13287 13316
refl 13263
law 13318
subst 13265 13262 13214 13317 13319
+ 1 13061
= 13062 13321
+ 13035 13262
refl 13323
law 13324
subst 13322 13035 13071 13142 13325
subst 13070 13263 13215 13320 13326
subst 13070 13215 13074 13260 13327
subst 13070 13074 13075 13212 13328
subst 13064 111 17 13069 13329
subst 13054 10441 125 13059 13330
mp 13049 13050 13331
intro 13332
mp 13046 1505 13333
intro 13334
gen 13335
mp 114 1505 13336
intro 13337
dne 13338
mp 13040 1505 13339
intro 13340
gen 13341
mp 129 1505 13342
intro 13343
dne 13344
intro 13345
intro 13346
gen 13347
gen 13348
gen 13349
gen 13350
mp 156 13034 13351
intro 13352
+ 10246 1
= 13354 131
imp 13355 82
all 13356
imp 13357 82
+ 10073 1
= 13359 10246
imp 13360 82
all 13361
imp 13362 82
+ 10246 8
= 13364 131
spec 13361 8 1505
+ 10073 18
= 13367 8874
+ 1827 1
= 13367 13369
= 13367 1
+ 5 10251
+ 1 13372
+ 10441 111
+ 1827 10241
= 1 13375
= 13375 1
+ 13079 8874
+ 13081 10254
= 13379 1
+ 1 10251
+ 5 13381
spec 32 10251 12984
+ 281 8874
+ 5 13384
+ 383 10254
+ 17 13386
= 13387 25
= 13386 1
+ 1 10246
+ 5 10073
= 13391 8
spec 11663 110 11664
refl 13390
law 13394
subst 13392 10246 10251 13393 13395
+ 402 8
+ 5 8050
= 13397 13398
all 13399
spec 34 281 1505
spec 13400 1 13401
spec 11555 110 13402
subst 13389 13390 13381 13396 13403
refl 13385
law 13405
subst 13388 13384 13381 13404 13406
+ 13081 1
+ 17 11553
= 13408 13409
spec 10305 281 10306
spec 13410 8874 13411
subst 13380 13385 13382 13407 13412
subst 13380 13382 13373 13383 13413
+ 13079 111
+ 13081 10241
= 13416 13408
refl 13415
law 13418
subst 13417 111 8874 12511 13419
+ 1 10241
= 13375 13421
refl 13374
law 13423
subst 13422 10441 13079 13206 13424
subst 13377 13415 13378 13420 13425
subst 13377 13378 13373 13414 13426
subst 13376 13374 13373 13427 13424
+ 10251 13
+ 125 383
+ 13430 12011
= 13431 1
+ 1 13079
+ 110 13433
+ 5 13081
+ 125 13435
= 13436 1
+ 110 13079
+ 1 13438
+ 125 13081
+ 5 13440
= 13441 8
+ 125 25
= 13443 10440
spec 12521 5 12522
spec 13444 281 13445
refl 13439
law 13447
subst 13442 13438 13372 13446 13448
spec 12521 1 12522
spec 10261 13079 13450
subst 13437 13439 13373 13449 13451
+ 281 13
+ 110 13453
+ 383 12011
+ 125 13455
= 13456 126
= 13455 1
+ 1 10441
+ 5 1827
= 13460 8
refl 13459
law 13462
subst 13461 10441 13079 13206 13463
spec 11555 5 13402
subst 13458 13459 13433 13464 13465
refl 13454
law 13467
subst 13457 13453 13433 13466 13468
+ 13430 1
+ 125 11553
= 13470 13471
= 12087 12518
all 13473
spec 23 110 1505
spec 13474 281 13475
spec 13472 13 13476
subst 13432 13454 13434 13469 13477
subst 13432 13434 13373 13452 13478
+ 10251 8
+ 13430 18
= 13481 13470
refl 13480
law 13483
subst 13482 8 13 12043 13484
+ 1 18
= 13367 13486
refl 13364
law 13488
subst 13487 10246 10251 13393 13489
subst 13371 13480 13429 13485 13490
subst 13371 13429 13373 13479 13491
subst 13371 13373 13374 13428 13492
subst 13370 111 17 13069 13493
subst 13368 10441 125 13059 13494
mp 13365 13366 13495
intro 13496
mp 13363 1505 13497
intro 13498
gen 13499
mp 114 1505 13500
intro 13501
dne 13502
mp 13358 1505 13503
intro 13504
gen 13505
mp 129 1505 13506
intro 13507
dne 13508
intro 13509
intro 13510
gen 13511
gen 13512
gen 13513
gen 13514
mp 143 13353 13515
intro 13516
= 126 17
imp 13518 82
all 13519
imp 13520 82
= 7350 110
imp 13522 82
all 13523
imp 13524 82
= 10259 17
spec 13523 8 1505
+ 281 18
= 13528 1
= 13528 13
= 1 625
refl 10241
law 13532
subst 13531 10241 110 1505 13533
refl 110
law 13535
subst 1630 110 10241 13534 13536
+ 1 10254
+ 625 5
= 1 13539
= 13539 1
+ 10104 5
= 13542 1
+ 5 7205
spec 32 125 12984
+ 17 10441
= 13546 25
refl 10260
law 13548
subst 13547 126 7205 10444 13549
spec 10302 1 10307
subst 13543 10260 13544 13550 13551
subst 13543 13544 13538 13545 13552
= 13539 13
refl 10276
law 13555
subst 13554 10241 10254 10269 13556
subst 13541 13008 13538 13553 13557
subst 13540 10276 13538 13558 13556
+ 125 13
+ 281 12011
= 13561 1
+ 5 625
= 13563 8
refl 13421
law 13565
subst 13564 10241 10254 10269 13566
spec 11556 1 11557
spec 12520 5 13568
subst 13562 13421 13538 13567 13569
= 13528 7350
refl 10259
law 13572
subst 13571 8 13 12043 13573
subst 13529 13560 13538 13570 13574
subst 13529 13538 10276 13559 13575
subst 13530 10241 110 13537 13576
subst 13529 111 17 13069 13577
mp 13526 13527 13578
intro 13579
mp 13525 1505 13580
intro 13581
gen 13582
mp 114 1505 13583
intro 13584
dne 13585
mp 13521 1505 13586
intro 13587
gen 13588
mp 114 1505 13589
intro 13590
dne 13591
intro 13592
intro 13593
gen 13594
gen 13595
gen 13596
mp 124 13517 13597
intro 13598
= 11408 1
spec 104 0 1505
= 12613 1
subst 13602 5 1 1505 11410
mp 13600 13601 13603
intro 13604
intro 13605
gen 13606
gen 13607
mp 109 13599 13608
intro 13609
= 12528 191
spec 98 214 1505
= 1 6
subst 13613 191 1533 12549 12744
subst 12533 1533 191 13614 12530
mp 13611 13612 13615
intro 13616
gen 13617
mp 101 13610 13618
intro 13619
spec 93 1 1505
spec 3 1 1505
mp 3 13621 13622
intro 13623
gen 13624
mp 96 13620 13625
intro 13626
= 12534 1
spec 88 0 1505
mp 13628 13629 12539
intro 13630
gen 13631
mp 91 13627 13632
intro 13633
* 1 0
= 13635 0
spec 83 0 1505
mul0 1
law 13638
mp 13636 13637 13639
intro 13640
gen 13641
mp 86 13634 13642
intro 13643
* 62 191
* 5 191
* 17 13646
= 13645 13647
imp 77 13648
all 13649
* 52 0
* 5 13635
= 13651 13652
ind 77
* 62 0
= 13655 1
* 5 0
= 11384 63
= 1 13657
refl 13635
law 13660
subst 13659 13635 0 13639 13661
refl 13657
law 13663
subst 13658 0 13635 13662 13664
= 1 11384
mul0 5
law 13667
subst 13666 13657 0 13668 13664
subst 12420 13657 13652 13665 13669
mul0 52
law 13671
subst 13656 0 13652 13670 13672
mp 13653 13654 13673
* 5409 6
= 13675 1
+ 75 62
* 5409 5
+ 13678 5409
= 13679 1
+ 76 62
* 110 62
+ 13682 5409
= 13683 1
+ 52 5
* 17 13685
+ 62 17
* 110 13687
= 13688 242
* 17 6
= 1 13690
mulS 5 1
law 13692
refl 13646
law 13694
subst 13691 13646 13685 13693 13695
refl 13686
law 13697
subst 13689 13685 13646 13696 13698
= 1 13688
+ 62 1
* 110 13701
+ 13682 242
= 13702 13703
* 125 8
+ 315 317
= 13705 13706
all 13707
spec 67 17 1505
spec 13708 52 13709
spec 13704 5 13710
subst 13700 13686 13681 13711 13698
subst 13684 13686 13647 13699 13712
+ 1 5409
= 13679 13714
refl 13677
law 13716
subst 13715 75 76 1505 13717
subst 13680 13681 13647 13713 13718
mulS 62 1
law 13720
subst 13676 13677 13647 13719 13721
intro 13722
gen 13723
mp 13650 13674 13724
gen 13725
gen 13726
mp 80 13644 13727
intro 13728
* 482 5
= 13730 1
* 1 18
* 5 482
= 13733 1
+ 7211 57
+ 7213 7365
= 13736 1
+ 63 57
+ 146 7365
+ 146 1
= 13739 13740
spec 59 1 1505
spec 58 5 13742
refl 13738
law 13744
subst 13741 57 52 13743 13745
+ 1 7365
= 13736 13747
spec 58 17 13742
refl 13735
law 13750
subst 13748 7211 63 13749 13751
subst 13737 13738 70 13746 13752
* 5 111
+ 7213 52
= 13754 13755
spec 67 1 1505
spec 66 17 13757
spec 13756 5 13758
subst 13734 13735 70 13753 13759
* 482 1
* 1 482
= 13761 13762
spec 59 18 1505
spec 13763 1 13764
subst 13731 13732 70 13760 13765
gen 13766
gen 13767
gen 13768
mp 74 13729 13769
intro 13770
* 17 12768
* 17 191
+ 62 13773
= 13772 13774
imp 65 13775
all 13776
* 5 12534
+ 52 13657
= 13778 13779
ind 65
* 17 11408
= 13782 1
= 62 1
+ 52 0
+ 62 0
= 13786 13701
refl 13785
law 13788
subst 13787 0 13657 13669 13789
= 1 13786
add0 52
law 13792
subst 13791 13785 52 13793 13789
subst 13784 13785 13779 13790 13794
= 13782 63
refl 13778
law 13797
subst 13796 12534 1 12539 13798
subst 13783 52 13779 13795 13799
mp 13780 13781 13800
* 110 12782
= 13802 1
* 17 9
s 18
* 110 13805
= 13806 1
+ 61 17
* 110 18
+ 13809 110
= 13810 1
+ 64 17
+ 5409 146
+ 13813 110
= 13814 1
+ 63 17
+ 62 13816
+ 146 110
+ 5409 13818
+ 5409 1
= 13819 13820
* 110 6
= 1 13822
mulS 17 1
law 13824
refl 13773
law 13826
subst 13823 13773 13816 13825 13827
refl 13817
law 13829
subst 13821 13816 13773 13828 13830
+ 13813 1
+ 5409 13740
= 13832 13833
+ 5414 5
+ 13835 1
+ 5414 8
= 13836 13837
all 13838
spec 23 62 1505
spec 13839 63 13840
spec 13834 17 13841
subst 13815 13817 13774 13831 13842
= 13810 8874
refl 13808
law 13845
subst 13844 61 64 1505 13846
subst 13811 13812 13774 13843 13847
mulS 17 8
law 13849
subst 13807 13808 13774 13848 13850
= 13802 242
addS 5 1
law 13853
refl 13772
law 13855
subst 13852 12768 9 13854 13856
subst 13803 13804 13774 13851 13857
intro 13858
gen 13859
mp 13777 13801 13860
gen 13861
gen 13862
mp 68 13771 13863
intro 13864
* 191 5
= 13646 13866
imp 58 13867
all 13868
= 13635 48
ind 58
= 13657 1
* 0 5
= 1 13873
spec 49 1 1505
refl 48
law 13876
subst 13874 48 0 13875 13877
subst 13872 0 48 13878 13639
mp 13870 13871 13879
= 13690 1
= 13687 1
+ 57 5
* 6 17
= 1 13884
spec 55 1 1505
spec 54 5 13886
refl 13866
law 13888
subst 13885 13866 13883 13887 13889
= 13687 42
refl 13685
law 13892
subst 13891 52 57 1505 13893
subst 13882 13883 13866 13890 13894
subst 13881 13685 13866 13895 13693
intro 13896
gen 13897
mp 13869 13880 13898
gen 13899
mp 60 13865 13900
intro 13901
* 6 191
+ 13646 191
= 13903 13904
imp 54 13905
all 13906
* 191 0
+ 13635 0
= 13908 13909
ind 54
* 6 0
= 13912 1
+ 13657 0
= 1 13914
add0 13635
law 13916
refl 13909
law 13918
subst 13915 13909 13635 13917 13919
subst 12420 13635 13909 13920 13662
mul0 191
law 13922
subst 13913 0 13909 13921 13923
mp 13910 13911 13924
* 166 6
= 13926 1
+ 51 6
* 166 5
+ 13929 166
= 13930 1
+ 53 6
+ 62 5
+ 13933 166
= 13934 1
+ 53 5
s 13936
+ 13933 17
s 13938
= 13939 1
+ 13685 1
s 13941
+ 13687 5
s 13943
= 13944 1
+ 13685 191
+ 13687 6
= 13947 12770
refl 13946
law 13949
subst 13948 13685 13646 13696 13950
= 1 13947
addS 13685 1
law 13953
subst 13952 13946 13942 13954 13950
subst 13945 13946 13904 13951 13955
= 13939 191
+ 13933 1
+ 13701 5
= 13958 13959
+ 5409 5
+ 13961 1
+ 13820 5
= 13962 13963
all 13964
spec 29 52 1505
spec 13965 1 13966
spec 13960 5 13967
refl 13937
law 13969
subst 13957 13936 13941 13968 13970
subst 13940 13942 13904 13956 13971
addS 53 5
law 13973
subst 13935 13937 13904 13972 13974
= 13930 12774
refl 13928
law 13977
subst 13976 51 53 1505 13978
subst 13931 13932 13904 13975 13979
mulS 6 1
law 13981
subst 13927 13928 13904 13980 13982
intro 13983
gen 13984
mp 13907 13925 13985
gen 13986
mp 56 13902 13987
intro 13988
* 0 191
= 13990 0
imp 49 13991
all 13992
* 0 0
= 13994 0
ind 49
mul0 0
law 13997
mp 13995 13996 13998
* 0 6
= 14000 1
+ 48 0
+ 13873 0
= 14003 1
add0 48
law 14005
subst 14004 48 0 1505 14006
mulS 0 1
law 14008
subst 14001 14002 0 14007 14009
intro 14010
gen 14011
mp 13993 13999 14012
mp 50 13989 14013
intro 14014
= 111 25
imp 14016 3983
= 126 8
= 125 5
imp 14018 14019
all 14020
spec 40 17 1505
spec 14021 5 14022
spec 14017 1 14023
= 133 1
= 10458 1
spec 14 5 12529
subst 14026 13 8 14027 1505
subst 14025 42 8 14028 10467
mp 36 14024 14029
intro 14030
gen 14031
gen 14032
gen 14033
mp 47 14015 14034
intro 14035
+ 17 191
= 14037 12768
imp 14038 37
imp 38 14039
all 14040
= 11408 12534
imp 14042 102
ind 38
subst 13602 12534 1 12539 1505
subst 1856 11408 1 14045 12789
intro 14046
mp 14043 14044 14047
= 12872 9
inj 25 8
law 14050
+ 110 6
= 14052 1
subst 14053 12768 9 13854 1505
= 1 14052
addS 17 1
law 14056
refl 14037
law 14058
subst 14055 14037 12872 14057 14059
subst 12875 14037 9 14054 14060
mp 14049 14051 14061
mp 36 1505 14062
intro 14063
intro 14064
gen 14065
mp 14041 14048 14066
gen 14067
gen 14068
mp 41 14036 14069
intro 14070
+ 110 18
= 14072 1
+ 482 5
= 14074 1
+ 12011 1
+ 467 1
= 14077 10257
spec 10305 17 10306
spec 14078 1 14079
= 14074 13
spec 10465 5 10466
refl 19
law 14083
subst 14081 18 12011 14082 14084
subst 14075 14076 31 14080 14085
= 1 14074
+ 482 1
= 14088 10256
spec 10278 5 10279
spec 14089 1 14090
subst 14087 19 20 14091 14084
subst 14073 19 31 14086 14092
gen 14093
gen 14094
gen 14095
mp 35 14071 14096
intro 14097
+ 17 13
+ 133 17
= 1 14100
spec 10278 1 10279
spec 10304 5 14102
refl 26
law 14104
subst 14101 26 14099 14103 14105
= 14072 111
refl 20
law 14108
subst 14107 8 13 12043 14109
subst 14073 14099 26 14106 14110
subst 14075 20 26 14111 14091
gen 14112
gen 14113
gen 14114
mp 30 14098 14115
intro 14116
+ 18 191
+ 17 12768
= 14118 14119
imp 21 14120
all 14121
+ 8 0
+ 5 12534
= 14123 14124
ind 21
+ 18 0
= 14127 1
= 18 25
= 1 11408
refl 12534
law 14131
subst 14130 12534 1 12539 14132
refl 8
law 14134
subst 14129 1 12534 14133 14135
add0 8
law 14137
subst 14128 8 14124 14136 14138
mp 14125 14126 14139
+ 482 6
= 14141 1
s 19
s 14074
= 14144 1
s 20
s 14072
= 14147 1
+ 17 9
+ 110 13805
= 14150 111
= 1 12782
subst 14152 12768 9 13854 12841
refl 14149
law 14154
subst 14151 9 12768 14153 14155
= 1 14150
addS 17 8
law 14158
subst 14157 14149 14146 14159 14155
subst 14148 14149 14119 14156 14160
= 14144 191
refl 14143
law 14163
subst 14162 19 20 1505 14164
subst 14145 14146 14119 14161 14165
addS 18 1
law 14167
subst 14142 14143 14119 14166 14168
intro 14169
gen 14170
mp 14122 14140 14171
gen 14172
gen 14173
mp 24 14117 14174
intro 14175
+ 191 5
= 12768 14177
imp 14 14178
all 14179
= 12534 2
ind 14
= 1 12077
refl 2
law 14184
subst 14183 2 1 13622 14185
subst 13600 1 2 14186 12539
mp 14181 14182 14187
= 13805 1
s 13
+ 6 17
= 1 14191
spec 11 1 1505
spec 10 5 14193
refl 14177
law 14195
subst 14192 14177 14190 14194 14196
= 13805 191
refl 9
law 14199
subst 14198 8 13 1505 14200
subst 14189 14190 14177 14197 14201
subst 12783 9 14177 14202 13854
intro 14203
gen 14204
mp 14180 14188 14205
gen 14206
mp 16 14176 14207
intro 14208
+ 6 191
s 12768
= 14210 14211
imp 10 14212
all 14213
+ 191 0
= 14215 12535
ind 10
+ 6 0
= 14218 1
subst 12719 1 12534 14133 12744
add0 191
law 14221
subst 14219 191 12535 14220 14222
mp 14216 14217 14223
+ 166 6
= 14225 1
s 7
s 12784
= 14228 1
s 9
s 13805
= 14231 191
refl 14230
law 14233
subst 14232 9 12768 14153 14234
= 14228 191
refl 14227
law 14237
subst 14236 7 9 1505 14238
subst 14229 14230 14211 14235 14239
addS 6 1
law 14241
subst 14226 14227 14211 14240 14242
intro 14243
gen 14244
mp 14214 14224 14245
gen 14246
mp 12 14209 14247
intro 14248
+ 0 191
= 14250 191
imp 3 14251
all 14252
+ 0 0
= 14254 0
ind 3
add0 0
law 14257
mp 14255 14256 14258
+ 0 6
= 14260 1
s 2
s 12077
= 14263 191
refl 14262
law 14265
subst 14264 2 1 1505 14266
addS 0 1
law 14268
subst 14261 14262 191 14267 14269
intro 14270
gen 14271
mp 14253 14259 14272
mp 4 14249 14273"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n1 + n4) + (n0 * n7)) = ((n3 + n2) + (n0 * n8))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → (((((n0 = 0) → (n5 = 0)) → ((((n0 = 0) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n1 + (n0 * n8)) = ((n2 + n7) + (n0 * n9))) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → (n5 = 0)) → (((((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → (n5 = (Nat.succ 0))) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False) → (n5 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = 0)) → ((((n0 = 0) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n3 + (n0 * n8)) = ((n4 + n7) + (n0 * n9))) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → (n6 = 0)) → (((((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → (n6 = (Nat.succ 0))) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False) → (n6 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n11) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n11)))) → False)) → False))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n7)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n0 + n3) + (n7 * n10)) = ((n2 + n1) + (n7 * n11))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → (((((n15 = 0) → (n14 = 0)) → ((((n15 = 0) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((n0 + (n15 * n17)) = ((n1 + n16) + (n15 * n18))) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → (n14 = 0)) → (((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n14 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → (((((n15 = 0) → (n14 = 0)) → ((((n15 = 0) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((n2 + (n15 * n17)) = ((n3 + n16) + (n15 * n18))) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → (n14 = 0)) → (((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n14 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n8 = n9)))))))))))))))) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n4) + (n0 * n7)) = ((n3 + n2) + (n0 * n8))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → ((((n0 = 0) → (n5 = 0)) ∧ (((n0 = 0) → False) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n1 + (n0 * n8)) = ((n2 + n7) + (n0 * n9))))) ∧ (((∃ n8 : Nat, ((n0 * n8) = n7)) → (n5 = 0)) ∧ (((∃ n8 : Nat, ((n0 * n8) = n7)) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10)))))) → (n5 = (Nat.succ 0))) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10)))))) → False) → (n5 = (Nat.succ (Nat.succ 0))))))))))) → ((((n0 = 0) → (n6 = 0)) ∧ (((n0 = 0) → False) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n3 + (n0 * n8)) = ((n4 + n7) + (n0 * n9))))) ∧ (((∃ n8 : Nat, ((n0 * n8) = n7)) → (n6 = 0)) ∧ (((∃ n8 : Nat, ((n0 * n8) = n7)) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10)))))) → (n6 = (Nat.succ 0))) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n7 + (n0 * n10)))))) → False) → (n6 = (Nat.succ (Nat.succ 0))))))))))) → (n5 = n6)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n11)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n11)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n11))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((n0 + n3) + (n7 * n10)) = ((n2 + n1) + (n7 * n11))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) ∧ (((n15 = 0) → (n14 = 0)) ∧ (((n15 = 0) → False) → (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, ((n0 + (n15 * n17)) = ((n1 + n16) + (n15 * n18))))) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → (n14 = 0)) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → (n14 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → False) → (n14 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) ∧ (((n15 = 0) → (n14 = 0)) ∧ (((n15 = 0) → False) → (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, ((n2 + (n15 * n17)) = ((n3 + n16) + (n15 * n18))))) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → (n14 = 0)) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → (n14 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → False) → (n14 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → (n8 = n9))))))))))))))))))) :=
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
