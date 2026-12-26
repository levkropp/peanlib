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
= 3 2
imp 26 7
* 12 12
v n3
* 29 5
+ 28 30
* 29 3
+ 2 32
= 31 33
imp 34 7
all 35
imp 36 7
imp 37 7
all 38
imp 39 7
imp 40 7
all 41
imp 42 7
s 2
s 44
s 45
s 46
s 47
s 48
= 49 0
= 1 3
imp 50 51
+ 1 3
= 53 49
imp 54 7
all 55
imp 56 7
= 4 49
imp 58 7
all 59
imp 60 7
* 49 3
+ 62 1
= 63 5
imp 64 7
all 65
imp 66 7
imp 67 7
imp 61 68
imp 69 7
imp 57 70
imp 71 7
imp 52 72
imp 73 7
imp 74 7
= 48 3
imp 50 76
+ 49 3
= 78 49
imp 79 7
all 80
imp 81 7
+ 62 48
= 83 5
imp 84 7
all 85
imp 86 7
imp 87 7
imp 82 88
imp 89 7
imp 57 90
imp 91 7
imp 77 92
imp 93 7
imp 75 94
imp 43 95
imp 95 43
imp 97 7
imp 96 98
imp 99 7
imp 27 100
imp 25 101
all 102
= 4 12
imp 104 7
all 105
imp 106 7
= 11 29
imp 108 7
all 109
imp 110 7
= 3 12
imp 18 112
imp 111 113
all 114
imp 115 7
imp 107 116
imp 117 7
= 5 2
imp 119 7
s 3
s 121
= 5 122
v n4
* 124 5
+ 28 125
* 124 3
+ 29 127
= 126 128
imp 129 7
all 130
imp 131 7
imp 132 7
all 133
imp 134 7
imp 135 7
all 136
imp 137 7
= 1 5
imp 50 139
= 63 12
imp 141 7
all 142
imp 143 7
imp 144 7
imp 61 145
imp 146 7
imp 57 147
imp 148 7
imp 140 149
imp 150 7
imp 151 7
= 44 5
imp 50 153
+ 45 3
= 155 49
imp 156 7
all 157
imp 158 7
+ 62 44
= 160 12
imp 161 7
all 162
imp 163 7
imp 164 7
imp 159 165
imp 166 7
imp 57 167
imp 168 7
imp 154 169
imp 170 7
imp 152 171
imp 138 172
imp 172 138
imp 174 7
imp 173 175
imp 176 7
imp 123 177
imp 120 178
imp 118 179
all 180
all 181
s 29
+ 183 3
s 124
* 185 5
s 186
= 184 187
imp 188 7
all 189
imp 190 7
* 3 187
+ 192 29
= 12 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 191 198
imp 199 7
s 12
+ 201 3
v n6
= 202 203
imp 204 7
all 205
imp 206 7
s 5
+ 208 3
v n7
* 201 210
s 211
= 209 212
imp 213 7
all 214
imp 215 7
v n8
* 3 212
+ 218 5
= 217 219
imp 220 7
all 221
imp 222 7
imp 223 7
imp 216 224
imp 225 7
* 201 29
s 227
= 209 228
imp 229 7
all 230
imp 231 7
* 3 228
+ 233 5
= 124 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 232 239
imp 240 7
imp 226 241
imp 207 242
all 243
all 244
imp 245 7
imp 200 246
imp 247 7
imp 248 7
all 249
imp 250 7
imp 251 7
all 252
imp 253 7
all 254
all 255
all 256
all 257
= 4 29
imp 259 7
all 260
imp 261 7
= 11 124
imp 263 7
all 264
imp 265 7
= 3 29
imp 18 267
imp 266 268
all 269
imp 270 7
imp 262 271
imp 272 7
v n5
+ 274 125
+ 0 127
= 275 276
imp 277 7
all 278
imp 279 7
imp 280 7
all 281
imp 282 7
imp 283 7
= 2 0
= 5 0
imp 285 286
= 53 2
imp 288 7
all 289
imp 290 7
= 209 2
imp 292 7
all 293
imp 294 7
* 2 12
+ 296 3
= 297 29
imp 298 7
imp 295 299
imp 300 7
imp 301 7
all 302
imp 303 7
imp 291 304
imp 305 7
imp 287 306
imp 307 7
* 1 5
s 309
= 4 310
imp 311 7
all 312
imp 313 7
* 3 310
+ 315 1
= 12 316
imp 317 7
all 318
imp 319 7
imp 320 7
imp 314 321
imp 322 7
* 5 217
s 324
+ 325 3
s 201
* 327 29
s 328
= 326 329
imp 330 7
all 331
imp 332 7
* 3 329
+ 334 324
= 124 335
imp 336 7
all 337
imp 338 7
imp 339 7
imp 333 340
imp 341 7
imp 241 342
imp 207 343
all 344
all 345
imp 200 7
imp 346 347
imp 348 7
imp 349 7
imp 323 350
imp 351 7
imp 352 7
all 353
imp 354 7
imp 355 7
all 356
imp 357 7
* 274 5
+ 28 359
* 274 3
+ 203 361
= 360 362
imp 363 7
all 364
imp 365 7
imp 366 7
all 367
imp 368 7
imp 369 7
all 370
imp 371 7
+ 12 125
+ 1 127
= 373 374
imp 375 7
all 376
imp 377 7
imp 378 7
all 379
imp 380 7
imp 372 381
imp 381 372
imp 383 7
imp 382 384
imp 385 7
imp 358 386
imp 308 387
imp 284 388
imp 273 389
all 390
all 391
all 392
all 393
= 4 124
imp 395 7
all 396
imp 397 7
= 11 274
imp 399 7
all 400
imp 401 7
= 3 124
imp 18 403
imp 402 404
all 405
imp 406 7
imp 398 407
imp 408 7
+ 203 359
+ 0 361
= 410 411
imp 412 7
all 413
imp 414 7
imp 415 7
all 416
imp 417 7
imp 418 7
= 53 124
imp 420 7
all 421
imp 422 7
+ 1 12
= 424 29
imp 423 425
+ 124 3
= 427 1
imp 428 7
all 429
imp 430 7
= 12 0
imp 431 432
imp 433 7
imp 426 434
imp 435 7
= 297 124
imp 437 7
imp 295 438
imp 439 7
imp 440 7
all 441
imp 442 7
imp 291 443
imp 444 7
imp 287 445
imp 446 7
v n9
* 5 448
s 449
+ 450 3
= 451 329
imp 452 7
all 453
imp 454 7
+ 334 449
= 124 456
imp 457 7
all 458
imp 459 7
imp 460 7
imp 455 461
imp 462 7
imp 241 463
imp 207 464
all 465
all 466
imp 467 347
imp 468 7
imp 469 7
imp 323 470
imp 471 7
imp 472 7
all 473
imp 474 7
imp 475 7
all 476
imp 477 7
+ 12 359
+ 124 361
= 479 480
imp 481 7
all 482
imp 483 7
imp 484 7
all 485
imp 486 7
imp 487 7
+ 1 361
= 479 489
imp 490 7
all 491
imp 492 7
imp 493 7
all 494
imp 495 7
imp 488 496
imp 478 497
imp 447 498
imp 436 499
imp 419 500
imp 409 501
all 502
all 503
all 504
all 505
all 506
imp 507 7
imp 394 508
imp 509 7
imp 510 7
imp 258 511
imp 512 7
= 3 0
imp 286 514
imp 286 7
+ 0 125
+ 424 127
= 517 518
imp 519 7
all 520
imp 521 7
imp 522 7
all 523
imp 524 7
= 32 5
imp 526 7
all 527
imp 528 7
imp 529 286
imp 529 7
+ 29 361
= 360 532
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 539 7
all 540
imp 541 7
= 5 1
imp 542 543
imp 542 7
imp 545 119
imp 546 7
imp 544 547
imp 548 7
imp 531 549
imp 550 7
imp 530 551
imp 552 7
imp 553 7
imp 525 554
imp 555 7
imp 556 7
all 557
imp 558 7
imp 516 559
imp 560 7
imp 515 561
imp 562 7
= 46 5
imp 50 564
+ 47 3
= 566 49
imp 567 7
all 568
imp 569 7
+ 62 46
= 571 12
imp 572 7
all 573
imp 574 7
imp 575 7
imp 570 576
imp 577 7
imp 57 578
imp 579 7
imp 565 580
imp 581 7
imp 152 582
imp 583 17
imp 583 7
imp 585 26
imp 586 7
imp 584 587
imp 588 7
imp 563 589
imp 120 590
imp 118 591
all 592
all 593
+ 2 125
+ 0 12
+ 596 127
= 595 597
imp 598 7
all 599
imp 600 7
imp 601 7
all 602
imp 603 7
imp 604 554
imp 605 7
imp 606 7
all 607
imp 608 7
imp 516 609
imp 610 7
imp 515 611
imp 612 7
= 48 5
imp 50 614
= 83 12
imp 616 7
all 617
imp 618 7
imp 619 7
imp 82 620
imp 621 7
imp 57 622
imp 623 7
imp 615 624
imp 625 7
imp 152 626
imp 627 17
imp 627 7
imp 629 26
imp 630 7
imp 628 631
imp 632 7
imp 613 633
imp 120 634
imp 118 635
all 636
all 637
+ 2 12
+ 639 127
= 517 640
imp 641 7
all 642
imp 643 7
imp 644 7
all 645
imp 646 7
imp 647 554
imp 648 7
imp 649 7
all 650
imp 651 7
imp 516 652
imp 653 7
imp 515 654
imp 655 7
imp 172 17
imp 172 7
imp 658 26
imp 659 7
imp 657 660
imp 661 7
imp 656 662
imp 120 663
imp 118 664
all 665
all 666
imp 27 7
imp 25 668
imp 669 7
imp 226 670
imp 207 671
all 672
all 673
s 274
+ 675 3
s 203
* 677 5
s 678
= 676 679
imp 680 7
all 681
imp 682 7
* 3 679
+ 684 274
= 12 685
imp 686 7
all 687
imp 688 7
imp 689 7
imp 683 690
imp 691 7
= 209 210
imp 693 7
all 694
imp 695 7
* 183 124
s 697
= 202 698
imp 699 7
all 700
imp 701 7
* 3 698
+ 703 12
= 274 704
imp 705 7
all 706
imp 707 7
imp 708 7
imp 702 709
imp 710 7
v n10
* 183 712
s 713
= 209 714
imp 715 7
all 716
imp 717 7
v n11
* 3 714
+ 720 5
= 719 721
imp 722 7
all 723
imp 724 7
imp 725 7
imp 718 726
imp 727 7
* 12 5
s 729
+ 730 3
s 183
* 732 124
s 733
= 731 734
imp 735 7
all 736
imp 737 7
* 3 734
+ 739 729
= 274 740
imp 741 7
all 742
imp 743 7
imp 744 7
imp 738 745
imp 746 7
imp 747 7
imp 728 748
imp 749 7
imp 750 7
imp 711 751
imp 752 7
imp 753 7
all 754
imp 755 7
imp 756 7
all 757
imp 758 7
imp 696 759
all 760
imp 761 7
imp 692 762
imp 763 7
imp 764 7
imp 323 765
imp 766 7
imp 767 7
all 768
imp 769 7
imp 770 7
all 771
imp 772 7
+ 185 3
= 774 679
imp 775 7
all 776
imp 777 7
+ 684 124
= 12 779
imp 780 7
all 781
imp 782 7
imp 783 7
imp 778 784
imp 785 7
* 185 719
s 787
= 209 788
imp 789 7
all 790
imp 791 7
v n12
* 3 788
+ 794 5
= 793 795
imp 796 7
all 797
imp 798 7
imp 799 7
imp 792 800
imp 801 7
imp 514 286
imp 514 7
+ 0 30
+ 424 32
= 805 806
imp 807 7
all 808
imp 809 7
imp 810 7
all 811
imp 812 7
* 12 3
= 814 5
imp 815 7
all 816
imp 817 7
imp 818 432
imp 818 7
= 12 1
imp 138 821
imp 138 7
= 12 2
imp 823 824
imp 825 7
imp 822 826
imp 827 7
imp 820 828
imp 829 7
imp 819 830
imp 831 7
imp 832 7
imp 813 833
imp 834 7
imp 835 7
all 836
imp 837 7
imp 804 838
imp 839 7
imp 803 840
imp 841 7
imp 842 7
imp 802 843
imp 844 7
imp 845 7
all 846
imp 847 7
imp 848 748
imp 849 7
imp 850 7
imp 711 851
imp 852 7
imp 853 7
all 854
imp 855 7
imp 856 7
all 857
imp 858 7
imp 696 859
all 860
imp 861 7
imp 786 862
imp 863 7
imp 864 7
imp 323 865
imp 866 7
imp 867 7
all 868
imp 869 7
imp 870 7
all 871
imp 872 7
= 1 12
imp 50 874
= 63 29
imp 876 7
all 877
imp 878 7
imp 879 7
imp 61 880
imp 881 7
imp 57 882
imp 883 7
imp 875 884
imp 885 7
imp 886 7
= 46 12
imp 50 888
= 571 29
imp 890 7
all 891
imp 892 7
imp 893 7
imp 570 894
imp 895 7
imp 57 896
imp 897 7
imp 889 898
imp 899 7
imp 887 900
imp 901 17
imp 901 7
imp 903 26
imp 904 7
imp 902 905
imp 906 7
* 44 5
+ 29 908
* 44 3
+ 12 910
= 909 911
imp 912 7
all 913
imp 914 7
imp 915 7
all 916
imp 917 7
imp 907 918
imp 873 919
imp 773 920
imp 674 921
all 922
all 923
all 924
all 925
all 926
all 927
+ 2 30
+ 596 32
= 929 930
imp 931 7
all 932
imp 933 7
imp 934 7
all 935
imp 936 7
imp 937 833
imp 938 7
imp 939 7
all 940
imp 941 7
imp 804 942
imp 943 7
imp 803 944
imp 945 7
imp 946 7
imp 802 947
imp 948 7
imp 949 7
all 950
imp 951 7
imp 952 748
imp 953 7
imp 954 7
imp 711 955
imp 956 7
imp 957 7
all 958
imp 959 7
imp 960 7
all 961
imp 962 7
imp 696 963
all 964
imp 965 7
imp 786 966
imp 967 7
imp 968 7
imp 323 969
imp 970 7
imp 971 7
all 972
imp 973 7
imp 974 7
all 975
imp 976 7
= 48 12
imp 50 978
= 83 29
imp 980 7
all 981
imp 982 7
imp 983 7
imp 82 984
imp 985 7
imp 57 986
imp 987 7
imp 979 988
imp 989 7
imp 887 990
imp 991 17
imp 991 7
imp 993 26
imp 994 7
imp 992 995
imp 996 7
imp 997 918
imp 977 998
imp 773 999
imp 674 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
+ 639 32
= 805 1008
imp 1009 7
all 1010
imp 1011 7
imp 1012 7
all 1013
imp 1014 7
imp 1015 833
imp 1016 7
imp 1017 7
all 1018
imp 1019 7
imp 804 1020
imp 1021 7
imp 803 1022
imp 1023 7
imp 1024 7
imp 802 1025
imp 1026 7
imp 1027 7
all 1028
imp 1029 7
imp 1030 748
imp 1031 7
imp 1032 7
imp 711 1033
imp 1034 7
imp 1035 7
all 1036
imp 1037 7
imp 1038 7
all 1039
imp 1040 7
imp 696 1041
all 1042
imp 1043 7
imp 786 1044
imp 1045 7
imp 1046 7
imp 323 1047
imp 1048 7
imp 1049 7
all 1050
imp 1051 7
imp 1052 7
all 1053
imp 1054 7
= 44 12
imp 50 1056
= 160 29
imp 1058 7
all 1059
imp 1060 7
imp 1061 7
imp 159 1062
imp 1063 7
imp 57 1064
imp 1065 7
imp 1057 1066
imp 1067 7
imp 887 1068
imp 1069 17
imp 1069 7
imp 1071 26
imp 1072 7
imp 1070 1073
imp 1074 7
imp 1075 918
imp 1055 1076
imp 773 1077
imp 674 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
imp 1085 7
imp 1007 1086
imp 1087 7
imp 1088 7
imp 928 1089
imp 1090 7
imp 1091 7
imp 667 1092
imp 1093 7
imp 1094 7
imp 638 1095
imp 1096 7
imp 1097 7
imp 594 1098
imp 1099 7
imp 1100 7
imp 258 1101
imp 1102 7
imp 513 1103
imp 182 1104
imp 103 1105"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
imp 245 207
all 246
s 51
+ 248 1
= 249 5
imp 250 89
all 251
imp 252 89
= 59 17
imp 254 89
all 255
imp 256 89
= 1 51
imp 258 89
= 1 5
imp 259 260
imp 257 261
all 262
imp 263 89
imp 253 264
imp 265 89
imp 266 245
all 267
= 241 6
imp 269 89
all 270
imp 271 89
all 272
s 122
= 7 274
imp 275 89
all 276
imp 277 89
* 274 1
+ 279 5
= 280 17
imp 281 89
all 282
imp 283 89
imp 284 89
imp 278 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
all 291
= 7 122
imp 293 89
all 294
imp 295 89
+ 69 1
= 297 122
imp 298 89
imp 296 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 245 307
all 308
all 309
= 17 0
= 5 0
imp 311 312
= 241 122
imp 314 89
all 315
imp 316 89
= 7 137
imp 318 89
all 319
imp 320 89
* 122 17
+ 322 1
= 323 137
imp 324 89
imp 321 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 317 330
imp 331 89
imp 313 332
imp 333 89
imp 301 334
all 335
all 336
all 337
all 338
imp 312 201
= 241 17
imp 341 89
all 342
imp 343 89
imp 344 304
imp 345 89
imp 340 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
* 51 5
s 354
= 249 355
imp 356 89
all 357
imp 358 89
* 1 355
+ 360 51
= 17 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
= 179 0
imp 369 89
all 370
imp 371 89
* 178 122
s 373
= 7 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 5
= 137 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
v n5
* 5 388
s 389
+ 390 1
s 178
* 392 122
s 393
= 391 394
imp 395 89
all 396
imp 397 89
* 1 394
+ 399 389
= 137 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 387 407
imp 372 408
all 409
all 410
imp 368 89
imp 411 412
imp 413 89
imp 414 89
imp 368 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
all 423
= 241 69
imp 425 89
all 426
imp 427 89
imp 245 428
imp 344 429
all 430
all 431
* 122 1
= 433 17
imp 434 89
all 435
imp 436 89
= 433 69
imp 438 89
all 439
imp 440 89
imp 437 441
all 442
all 443
all 444
imp 183 118
all 446
all 447
= 25 69
imp 449 89
all 450
imp 451 89
imp 245 452
all 453
all 454
= 8 122
imp 456 89
all 457
imp 458 89
imp 459 257
imp 245 460
all 461
imp 131 89
imp 462 463
imp 464 89
imp 465 89
imp 245 466
imp 467 89
imp 468 89
all 469
imp 470 89
all 471
all 472
* 374 1
+ 474 5
= 475 137
imp 476 89
all 477
imp 478 89
imp 479 89
imp 378 480
imp 481 89
imp 482 387
all 483
all 484
all 485
all 486
imp 387 89
all 488
imp 489 89
all 490
all 491
all 492
* 5 5
* 5 494
s 495
= 58 496
imp 497 89
all 498
imp 499 89
imp 245 500
all 501
* 322 59
* 158 70
= 503 504
all 505
all 506
all 507
all 508
= 241 137
imp 510 89
all 511
imp 512 89
= 8 137
imp 514 89
all 515
imp 516 89
= 59 388
imp 518 89
all 519
imp 520 89
imp 517 521
imp 245 522
all 523
= 25 122
imp 525 89
all 526
imp 527 89
= 7 17
imp 529 89
all 530
imp 531 89
* 178 388
s 533
* 534 5
* 274 388
s 536
* 537 1
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 532 546
imp 528 547
imp 524 548
imp 513 549
all 550
all 551
all 552
all 553
s 70
* 5 555
+ 556 1
* 17 557
s 558
s 69
* 560 555
= 559 561
all 562
all 563
all 564
= 59 122
imp 566 89
all 567
imp 568 89
imp 214 569
imp 245 570
all 571
* 6 137
s 573
* 574 1
* 274 137
s 576
* 577 17
s 578
= 575 579
imp 580 89
all 581
imp 582 89
imp 296 583
all 584
imp 585 89
all 586
imp 587 89
imp 572 588
imp 344 589
all 590
all 591
s 279
+ 322 5
* 593 594
+ 17 595
* 1 594
+ 597 17
* 598 274
+ 599 5
= 596 600
all 601
all 602
all 603
all 604
= 179 577
imp 606 89
all 607
imp 608 89
* 1 577
+ 610 17
= 388 611
imp 612 89
all 613
imp 614 89
imp 615 89
imp 609 616
imp 617 89
* 577 1
= 619 5
imp 620 89
all 621
imp 622 89
+ 388 5
= 624 611
imp 625 89
all 626
imp 627 89
imp 628 89
imp 609 629
imp 630 89
imp 623 631
imp 618 632
all 633
all 634
all 635
all 636
all 637
= 59 137
imp 639 89
all 640
imp 641 89
imp 459 642
imp 245 643
all 644
= 5 611
imp 646 89
all 647
imp 648 89
imp 649 89
imp 609 650
imp 651 89
= 179 388
imp 653 89
all 654
imp 655 89
v n6
* 178 657
s 658
= 7 659
imp 660 89
all 661
imp 662 89
v n7
* 1 659
+ 665 5
= 664 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 663 671
imp 672 89
= 122 666
imp 674 89
all 675
imp 676 89
imp 677 89
imp 663 678
imp 679 89
imp 673 680
imp 656 681
all 682
all 683
imp 684 89
imp 652 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 459 690
imp 645 691
imp 317 692
all 693
all 694
all 695
all 696
imp 387 517
all 698
all 699
all 700
all 701
imp 210 532
all 703
all 704
s 137
+ 706 1
s 388
= 707 708
imp 709 89
all 710
imp 711 89
* 706 5
+ 713 122
= 714 388
* 706 1
+ 716 17
= 717 388
imp 718 214
imp 715 719
imp 712 720
all 721
all 722
all 723
all 724
all 725
all 726
= 179 274
imp 728 89
all 729
imp 730 89
+ 279 17
= 732 137
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
= 280 137
imp 740 89
all 741
imp 742 89
imp 743 89
imp 278 744
imp 745 89
imp 746 114
imp 739 747
all 748
all 749
all 750
all 751
imp 387 482
all 753
all 754
all 755
all 756
= 7 577
imp 758 89
all 759
imp 760 89
+ 610 5
= 388 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 761 767
imp 768 89
imp 769 114
imp 618 770
all 771
all 772
all 773
all 774
all 775
= 138 5
imp 777 89
all 778
imp 779 89
* 178 137
s 781
= 7 782
imp 783 89
all 784
imp 785 89
* 1 782
+ 787 5
= 122 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 786 793
imp 794 89
imp 673 795
imp 656 796
all 797
all 798
imp 799 89
all 800
imp 801 89
imp 780 802
imp 462 803
imp 245 804
all 805
all 806
all 807
all 808
+ 274 1
s 713
= 810 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 122
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 179 657
imp 825 89
all 826
imp 827 89
* 178 664
s 829
= 7 830
imp 831 89
all 832
imp 833 89
v n8
* 1 830
+ 836 5
= 835 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 834 842
imp 843 89
imp 844 387
imp 828 845
all 846
all 847
imp 848 89
imp 824 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
all 857
all 858
all 859
all 860
* 178 835
s 862
= 7 863
imp 864 89
all 865
imp 866 89
v n9
* 1 863
+ 869 5
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 867 875
imp 876 89
imp 877 673
imp 656 878
all 879
all 880
= 179 122
imp 882 89
all 883
imp 884 89
= 388 788
imp 886 89
all 887
imp 888 89
imp 889 89
imp 786 890
imp 891 89
imp 892 673
imp 885 893
imp 881 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
* 5 664
s 903
+ 904 1
= 905 394
imp 906 89
all 907
imp 908 89
+ 399 903
= 137 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 387 917
imp 828 918
all 919
all 920
imp 824 89
imp 921 922
imp 923 89
imp 924 89
imp 368 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
s 657
= 179 934
imp 935 89
all 936
imp 937 89
imp 938 918
all 939
all 940
* 122 388
s 942
+ 943 1
s 706
* 945 5
s 946
= 944 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 942
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
imp 960 89
imp 941 961
imp 962 89
imp 963 89
imp 368 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 933 972
all 973
all 974
all 975
imp 933 89
all 977
imp 978 89
all 979
all 980
imp 266 202
all 982
imp 437 201
imp 437 89
* 17 17
* 388 5
+ 986 987
* 388 1
+ 137 989
= 988 990
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 258
imp 1000 89
= 1 248
imp 1002 1003
imp 1004 89
imp 1001 1005
imp 1006 89
imp 985 1007
imp 1008 89
imp 984 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
all 1014
all 1015
imp 226 89
all 1017
imp 1018 89
imp 1019 201
all 1020
= 433 18
imp 1022 89
all 1023
imp 1024 89
= 433 5
imp 1026 89
all 1027
imp 1028 89
imp 1025 1029
imp 437 1030
all 1031
all 1032
all 1033
imp 1025 437
imp 1029 1035
all 1036
all 1037
all 1038
+ 17 158
+ 0 433
= 1040 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
= 70 5
imp 1049 89
all 1050
imp 1051 89
imp 1048 1052
all 1053
all 1054
+ 137 987
+ 122 989
= 1056 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
+ 122 987
+ 17 989
= 1065 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
= 1056 1066
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1073 1080
imp 1064 1081
all 1082
all 1083
all 1084
all 1085
* 137 5
+ 122 1087
* 137 1
+ 17 1089
= 1088 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
+ 17 1087
+ 122 1089
= 1098 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1097 1106
all 1107
all 1108
all 1109
imp 1052 1048
all 1111
all 1112
imp 437 1029
imp 1029 437
imp 1115 89
imp 1114 1116
imp 1117 89
imp 1097 1118
all 1119
all 1120
all 1121
= 988 1057
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1000 1132
imp 1132 1000
imp 1134 89
imp 1133 1135
imp 1136 89
imp 1097 1137
all 1138
all 1139
all 1140
* 657 5
+ 388 1142
* 657 1
+ 137 1144
= 1143 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
= 989 137
imp 1153 89
all 1154
imp 1155 89
imp 1156 312
imp 1156 89
* 664 5
+ 986 1159
* 664 1
+ 657 1161
= 1160 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
= 5 51
imp 1172 1173
imp 1172 89
= 5 248
imp 1175 1176
imp 1177 89
imp 1174 1178
imp 1179 89
imp 1158 1180
imp 1181 89
imp 1157 1182
imp 1183 89
= 989 122
imp 1185 89
all 1186
imp 1187 89
imp 1188 201
imp 1188 89
+ 388 1161
= 1160 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 258
imp 1201 89
imp 1203 1003
imp 1204 89
imp 1202 1205
imp 1206 89
imp 1190 1207
imp 1208 89
imp 1189 1209
imp 1210 89
imp 1211 114
imp 1184 1212
imp 1152 1213
all 1214
all 1215
all 1216
all 1217
all 1218
+ 17 137
+ 1220 987
+ 17 122
+ 1222 989
= 1221 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 1064
all 1231
all 1232
all 1233
all 1234
+ 17 69
+ 0 70
= 1236 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
all 1244
imp 202 118
imp 1052 1246
all 1247
all 1248
imp 266 259
all 1250
= 1 122
imp 311 1252
+ 433 5
= 1254 137
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 296 1259
imp 1260 89
imp 317 1261
imp 1262 89
imp 1253 1263
imp 1264 89
imp 301 1265
all 1266
all 1267
all 1268
all 1269
= 1 17
imp 312 1271
+ 70 5
= 1273 122
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 532 1278
imp 1279 89
imp 344 1280
imp 1281 89
imp 1272 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
all 1287
all 1288
= 248 0
imp 1290 260
= 241 248
imp 1292 89
all 1293
imp 1294 89
= 7 248
imp 1296 89
all 1297
imp 1298 89
* 248 1
+ 1300 5
= 1301 17
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1295 1308
imp 1309 89
imp 1291 1310
imp 1311 89
imp 202 258
imp 1312 1313
all 1314
all 1315
+ 1 1
= 5 1317
imp 1318 89
all 1319
imp 1320 89
= 1300 5
imp 1322 89
all 1323
imp 1324 89
imp 1321 1325
imp 1325 1321
imp 1327 89
imp 1326 1328
imp 1329 89
all 1330
= 810 388
imp 1332 89
all 1333
imp 1334 89
* 137 122
+ 1336 17
= 1337 388
imp 1338 89
imp 1335 1339
imp 1340 89
= 7 388
imp 1342 89
all 1343
imp 1344 89
+ 1087 1
= 1346 388
imp 1347 89
imp 1345 1348
imp 1349 89
= 122 5
= 17 1
imp 1352 89
imp 1351 1353
imp 1354 89
imp 1350 1355
imp 1341 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
imp 1265 301
imp 334 1364
imp 317 1365
all 1366
all 1367
all 1368
all 1369
imp 1265 298
imp 334 1371
all 1372
all 1373
all 1374
all 1375
+ 137 433
= 1040 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1284 1384
all 1385
all 1386
all 1387
imp 1064 1230
all 1389
all 1390
all 1391
all 1392
+ 122 17
+ 1394 1089
= 1088 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 1029
imp 1029 1402
imp 1404 89
imp 1403 1405
imp 1406 89
all 1407
all 1408
all 1409
+ 1222 1
= 1411 5
imp 1412 89
all 1413
imp 1414 89
imp 196 1415
imp 1097 1416
all 1417
all 1418
all 1419
+ 5 122
= 179 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 118
imp 1097 1426
all 1427
all 1428
all 1429
imp 296 114
imp 885 1431
imp 1097 1432
all 1433
all 1434
all 1435
+ 17 433
= 1040 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
all 1444
all 1445
* 0 5
+ 122 1447
+ 17 48
= 1448 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 114
imp 114 1456
imp 1458 89
imp 1457 1459
imp 1460 89
all 1461
all 1462
= 137 0
= 5 122
imp 1464 1465
= 241 388
imp 1467 89
all 1468
imp 1469 89
+ 989 17
= 1471 137
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 656 1476
imp 1477 89
imp 1470 1478
imp 1479 89
imp 1466 1480
imp 1481 89
imp 1464 1271
+ 989 5
= 1484 122
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1345 1489
imp 1490 89
imp 1470 1491
imp 1492 89
imp 1483 1493
imp 1494 89
imp 1152 114
imp 114 1152
imp 1497 89
imp 1496 1498
imp 1499 89
imp 1495 1500
imp 1482 1501
all 1502
all 1503
all 1504
all 1505
all 1506
imp 311 1465
+ 433 17
= 1509 137
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 885 1514
imp 1515 89
imp 317 1516
imp 1517 89
imp 1508 1518
imp 1519 89
imp 1265 114
imp 1520 1521
all 1522
all 1523
all 1524
all 1525
= 1273 0
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 532 1531
imp 1532 89
imp 344 1533
imp 1534 89
imp 340 1535
imp 1536 89
imp 1537 201
all 1538
all 1539
= 70 122
imp 1541 89
all 1542
imp 1543 89
imp 201 1544
imp 1544 201
imp 1546 89
imp 1545 1547
imp 1548 89
imp 1284 1549
all 1550
all 1551
all 1552
+ 137 69
+ 122 70
= 1554 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 312 1252
= 1273 137
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 532 1568
imp 1569 89
imp 344 1570
imp 1571 89
imp 1563 1572
imp 1573 89
imp 1574 1271
all 1575
imp 196 1576
imp 1562 1577
all 1578
all 1579
all 1580
imp 1312 201
all 1582
imp 1321 1583
imp 1583 1321
imp 1585 89
imp 1584 1586
imp 1587 89
all 1588
imp 1321 89
imp 1312 258
all 1591
imp 1590 1592
imp 1592 1590
imp 1594 89
imp 1593 1595
imp 1596 89
all 1597
* 248 5
+ 1599 51
= 1300 1600
imp 1601 89
all 1602
all 1603
imp 1603 89
imp 1605 89
all 1606
= 1600 1317
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
+ 1300 51
= 5 1614
imp 1615 89
all 1616
imp 1617 89
imp 1590 1618
imp 1618 1590
imp 1620 89
imp 1619 1621
imp 1622 89
all 1623
imp 1325 89
imp 1618 1625
all 1626
imp 1176 89
imp 1052 1628
imp 1618 1629
all 1630
all 1631
* 0 0
+ 1633 1
= 1634 0
imp 1635 89
all 1636
imp 1637 89
* 51 51
= 241 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 196 89
imp 1647 214
all 1648
all 1649
s 494
+ 1651 1
* 6 6
= 1652 1653
imp 1654 89
all 1655
imp 1656 89
all 1657
+ 494 1
= 1659 494
imp 1660 89
all 1661
imp 1662 89
imp 1657 89
imp 1663 1664
imp 1665 89
all 1666
= 1659 17
imp 1668 89
all 1669
imp 1670 89
= 179 1653
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1671 1676
imp 1677 89
= 1659 274
imp 1679 89
all 1680
imp 1681 89
s 274
+ 1683 1
= 1684 1653
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1678 1694
all 1695
all 1696
imp 1678 89
all 1698
imp 1699 89
all 1700
imp 1173 89
imp 266 89
imp 197 1703
imp 1702 1704
imp 1052 1705
all 1706
all 1707
= 249 17
imp 1709 89
all 1710
imp 1711 89
imp 196 1703
imp 1712 1713
imp 1052 1714
all 1715
all 1716
= 707 122
imp 1718 89
all 1719
imp 1720 89
s 156
+ 1722 1
= 1723 158
imp 1724 89
all 1725
imp 1726 89
imp 118 1727
imp 344 1728
imp 1721 1729
all 1730
all 1731
all 1732
all 1733
= 7 494
imp 1735 89
all 1736
imp 1737 89
imp 253 1738
all 1739
imp 1678 532
imp 1712 1741
all 1742
all 1743
all 1741
imp 253 1745
all 1746
imp 260 89
imp 1748 89
imp 259 1749
imp 1750 89
imp 1751 89
imp 257 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1703 1757
imp 253 1758
all 1759
= 48 5
imp 1761 89
all 1762
imp 1763 89
imp 1764 201
all 1765
imp 312 89
imp 202 1767
imp 1052 1768
all 1769
all 1770
imp 532 89
imp 253 1772
imp 1773 89
imp 1774 89
imp 257 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1703 1780
imp 253 1781
all 1782
+ 986 1
= 1784 122
imp 1785 89
all 1786
imp 1787 89
= 1659 122
imp 1789 89
all 1790
imp 1791 89
= 810 1653
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1792 1797
imp 1798 89
imp 1799 118
imp 1788 1800
all 1801
all 1802
all 1803
all 1800
imp 257 89
imp 1805 1806
imp 253 1807
all 1808
imp 1809 89
imp 253 1810
imp 1811 89
imp 266 1812
imp 1812 266
imp 1814 89
imp 1813 1815
imp 1816 89
all 1817
imp 569 89
imp 214 1819
imp 253 1820
all 1821
imp 259 1271
imp 569 1823
all 1824
imp 1825 89
imp 1712 1826
imp 1827 89
imp 1822 1828
imp 1675 1829
imp 1712 1830
all 1831
all 1832
= 249 248
imp 1834 89
all 1835
imp 1836 89
= 59 248
imp 1838 89
all 1839
imp 1840 89
imp 259 1003
imp 1841 1842
all 1843
imp 1844 89
imp 1837 1845
imp 1846 89
imp 1003 89
imp 1592 1848
imp 1848 1592
imp 1850 89
imp 1849 1851
imp 1852 89
imp 266 1853
all 1854
= 1089 122
imp 1856 89
all 1857
imp 1858 89
imp 1097 1073
imp 1859 1860
all 1861
all 1862
all 1863
all 1864
s 248
s 1866
s 1867
s 1868
s 1869
s 1870
= 1871 0
= 51 1
imp 1872 1873
= 241 1871
imp 1875 89
all 1876
imp 1877 89
= 249 1871
imp 1879 89
all 1880
imp 1881 89
* 1871 1
+ 1883 51
= 1884 5
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
imp 1878 1891
imp 1892 89
imp 1874 1893
imp 1894 89
imp 1895 89
= 1866 1
imp 1872 1897
+ 1867 1
= 1899 1871
imp 1900 89
all 1901
imp 1902 89
+ 1883 1866
= 1904 5
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 1878 1911
imp 1912 89
imp 1898 1913
imp 1914 89
imp 1915 89
= 1868 1
imp 1872 1917
+ 1869 1
= 1919 1871
imp 1920 89
all 1921
imp 1922 89
+ 1883 1868
= 1924 5
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
imp 1878 1931
imp 1932 89
imp 1918 1933
imp 1934 89
imp 1935 89
= 1870 1
imp 1872 1937
+ 1871 1
= 1939 1871
imp 1940 89
all 1941
imp 1942 89
+ 1883 1870
= 1944 5
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1878 1951
imp 1952 89
imp 1938 1953
imp 1954 89
imp 1936 1955
imp 1916 1956
imp 1896 1957
imp 1592 1958
all 1959
imp 1290 201
+ 1599 1
= 1962 17
imp 1963 89
imp 1299 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1295 1969
imp 1970 89
imp 1961 1971
imp 1972 89
s 1317
= 5 1974
imp 1973 1975
imp 1628 1976
imp 1828 1977
all 1978
all 1979
= 1870 5
imp 1872 1981
= 1944 17
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1943 1987
imp 1988 89
imp 1878 1989
imp 1990 89
imp 1982 1991
imp 1992 89
= 51 5
imp 1872 1994
= 1884 17
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1882 2000
imp 2001 89
imp 1878 2002
imp 2003 89
imp 1995 2004
imp 2005 89
imp 2006 89
= 1868 5
imp 1872 2008
= 1924 17
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 1923 2014
imp 2015 89
imp 1878 2016
imp 2017 89
imp 2009 2018
imp 2019 89
imp 2007 2020
imp 1321 2021
imp 2021 1321
imp 2023 89
imp 2022 2024
imp 2025 89
imp 1993 2026
imp 1973 2027
imp 1628 2028
imp 1828 2029
all 2030
all 2031
imp 2020 2026
imp 1973 2033
imp 1628 2034
imp 1828 2035
all 2036
all 2037
= 1866 5
imp 1872 2039
= 1904 17
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 1903 2045
imp 2046 89
imp 1878 2047
imp 2048 89
imp 2040 2049
imp 2050 89
imp 2051 2026
imp 1973 2052
imp 1628 2053
imp 1828 2054
all 2055
all 2056
imp 2006 2026
imp 1973 2058
imp 1628 2059
imp 1828 2060
all 2061
all 2062
imp 1973 2026
imp 1628 2064
imp 1828 2065
all 2066
all 2067
* 5 657
s 2069
+ 2070 1
= 2071 394
imp 2072 89
all 2073
imp 2074 89
+ 399 2069
= 137 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 387 2083
imp 372 2084
all 2085
all 2086
= 810 355
imp 2088 89
all 2089
imp 2090 89
+ 360 122
= 17 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
imp 2087 2100
imp 2101 89
imp 2102 89
imp 368 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 258
all 2112
all 2113
= 810 947
imp 2115 89
all 2116
imp 2117 89
+ 952 122
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2118 2124
imp 2125 89
imp 2126 89
imp 941 2127
imp 2128 89
imp 2129 89
imp 368 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
= 179 664
imp 2139 89
all 2140
imp 2141 89
* 5 835
s 2143
+ 2144 1
= 2145 394
imp 2146 89
all 2147
imp 2148 89
+ 399 2143
= 137 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2149 2155
imp 2156 89
imp 387 2157
imp 2142 2158
all 2159
all 2160
* 708 5
s 2162
= 810 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 122
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
imp 2161 2177
imp 2178 89
imp 2179 89
imp 368 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
* 1 122
= 5 2189
imp 2190 89
imp 2188 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2138 2196
all 2197
all 2198
all 2199
+ 156 987
+ 322 989
= 2201 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 1064 2209
all 2210
all 2211
all 2212
all 2213
= 51 1317
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
+ 122 1599
+ 17 1300
= 2220 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 17 1317
imp 2229 89
all 2230
imp 2231 89
imp 2232 1321
imp 1321 2232
imp 2234 89
imp 2233 2235
imp 2236 89
imp 2228 2237
imp 2237 2228
imp 2239 89
imp 2238 2240
imp 2241 89
all 2242
all 2243
+ 143 987
+ 1394 989
= 2245 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 1064
all 2254
all 2255
all 2256
all 2257
imp 1064 2253
all 2259
all 2260
all 2261
all 2262
= 18 1317
imp 2264 89
all 2265
imp 2266 89
imp 2267 2237
imp 2237 2267
imp 2269 89
imp 2268 2270
imp 2271 89
all 2272
all 2273
+ 5 51
= 2275 1317
imp 2276 89
all 2277
imp 2278 89
imp 2279 1590
imp 1590 2279
imp 2281 89
imp 2280 2282
imp 2283 89
all 2284
+ 986 158
+ 51 433
= 2286 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 245 2294
imp 204 2295
all 2296
all 2297
+ 17 987
+ 51 989
= 2299 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2232 2307
imp 2232 89
= 2299 990
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2309 2316
imp 2317 89
imp 2308 2318
imp 2319 89
imp 933 2320
all 2321
all 2322
imp 245 2323
imp 204 2324
all 2325
all 2326
imp 266 253
all 2328
= 249 657
imp 2330 89
all 2331
imp 2332 89
= 59 664
imp 2334 89
all 2335
imp 2336 89
= 1 657
imp 259 2338
imp 2337 2339
all 2340
imp 2341 89
imp 2333 2342
imp 2343 89
= 388 248
imp 2345 89
= 388 274
+ 122 1159
+ 17 1161
= 2348 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
* 835 5
+ 986 2357
* 835 1
+ 664 2359
= 2358 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
+ 51 1161
= 2348 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2370 2378
imp 2378 2370
imp 2380 89
imp 2379 2381
imp 2382 89
= 122 1317
imp 2384 89
all 2385
imp 2386 89
imp 2370 2387
imp 2387 2370
imp 2389 89
imp 2388 2390
imp 2391 89
imp 2383 2392
imp 2356 2393
imp 2188 2394
imp 2347 2395
imp 2346 2396
imp 2344 2397
all 2398
all 2399
all 2400
all 2401
all 2402
all 2403
= 249 122
imp 2405 89
all 2406
imp 2407 89
imp 259 1252
imp 642 2409
all 2410
imp 2411 89
imp 2408 2412
imp 2413 89
+ 388 1087
+ 0 1089
= 2415 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 1290 312
* 248 17
+ 2426 1
= 2427 122
imp 2428 89
imp 1299 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 1295 2434
imp 2435 89
imp 2425 2436
imp 2437 89
imp 828 2158
all 2439
all 2440
imp 2441 922
imp 2442 89
imp 2443 89
imp 368 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
+ 657 989
= 988 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
+ 51 1089
= 1098 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2463 2471
imp 2471 2463
imp 2473 89
imp 2472 2474
imp 2475 89
imp 2452 2476
imp 2438 2477
imp 2424 2478
imp 2414 2479
all 2480
all 2481
all 2482
all 2483
= 249 137
imp 2485 89
all 2486
imp 2487 89
= 1 137
imp 259 2489
imp 521 2490
all 2491
imp 2492 89
imp 2488 2493
imp 2494 89
+ 657 987
+ 0 989
= 2496 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
+ 51 17
= 2506 122
imp 513 2507
= 138 51
imp 2509 89
all 2510
imp 2511 89
imp 2512 311
imp 2513 89
imp 2508 2514
imp 2515 89
= 2427 137
imp 2517 89
imp 1299 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 1295 2523
imp 2524 89
imp 2425 2525
imp 2526 89
* 5 868
s 2528
+ 2529 1
= 2530 394
imp 2531 89
all 2532
imp 2533 89
+ 399 2528
= 137 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 387 2542
imp 828 2543
all 2544
all 2545
imp 2546 922
imp 2547 89
imp 2548 89
imp 368 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2316 89
imp 2558 2307
imp 2557 2559
imp 2527 2560
imp 2516 2561
imp 2505 2562
imp 2495 2563
all 2564
all 2565
all 2566
all 2567
all 2568
imp 2569 89
imp 2484 2570
imp 2571 89
imp 2572 89
imp 861 2573
imp 2574 89
+ 0 1087
+ 2506 1089
= 2576 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 1029 312
imp 1029 89
imp 1132 1173
imp 1132 89
imp 2588 1176
imp 2589 89
imp 2587 2590
imp 2591 89
imp 2586 2592
imp 2593 89
imp 2585 2594
imp 2595 89
imp 2596 89
imp 2584 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 1767 2602
imp 2603 89
imp 340 2604
imp 2605 89
imp 2021 258
imp 2021 89
imp 2608 1003
imp 2609 89
imp 2607 2610
imp 2611 89
imp 2606 2612
imp 1628 2613
imp 1828 2614
imp 2575 2615
all 2616
all 2617
imp 1052 114
imp 114 1052
imp 2620 89
imp 2619 2621
imp 2622 89
imp 266 2623
imp 1828 2624
all 2625
all 2626
+ 248 433
= 2286 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 1896 1955
imp 2638 2639
imp 2639 2638
imp 2641 89
imp 2640 2642
imp 2643 89
imp 1848 2644
imp 266 2645
all 2646
+ 248 1087
+ 0 17
+ 2649 1089
= 2648 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 2597
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 1767 2662
imp 2663 89
imp 340 2664
imp 2665 89
imp 2007 1993
imp 2667 258
imp 2667 89
imp 2669 1003
imp 2670 89
imp 2668 2671
imp 2672 89
imp 2666 2673
imp 1628 2674
imp 1828 2675
imp 2647 2676
all 2677
all 2678
s 203
= 5 2680
+ 986 1087
= 2682 1099
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2007 2051
imp 2692 2693
imp 2693 2692
imp 2695 89
imp 2694 2696
imp 2697 89
imp 2681 2698
imp 1628 2699
imp 1828 2700
all 2701
all 2702
+ 248 17
+ 2704 1089
= 2576 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 2597
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 1767 2717
imp 2718 89
imp 340 2719
imp 2720 89
imp 2693 258
imp 2693 89
imp 2723 1003
imp 2724 89
imp 2722 2725
imp 2726 89
imp 2721 2727
imp 1628 2728
imp 1828 2729
imp 2703 2730
all 2731
all 2732
= 7 0
imp 2734 89
all 2735
imp 2736 89
* 274 664
s 2738
= 7 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 5
= 835 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
+ 560 1
* 1683 137
s 2754
= 2753 2755
imp 2756 89
all 2757
imp 2758 89
* 1 2755
+ 2760 69
= 388 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2759 2766
imp 2767 89
imp 2768 89
imp 2752 2769
imp 2770 89
imp 2771 89
imp 618 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2737 2780
all 2781
imp 2782 89
imp 2099 2783
imp 2784 89
imp 2785 89
imp 368 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 258
all 2795
all 2796
all 2797
* 706 835
s 2799
= 7 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 5
= 868 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
imp 201 312
v n13
+ 2815 158
v n12
+ 2817 17
+ 2818 433
= 2816 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 1052 311
imp 1052 89
= 17 51
imp 2692 2829
imp 2692 89
= 17 248
imp 2831 2832
imp 2833 89
imp 2830 2834
imp 2835 89
imp 2828 2836
imp 2837 89
imp 2827 2838
imp 2839 89
imp 2840 89
imp 2826 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 202 2846
imp 2847 89
imp 2814 2848
imp 2849 89
imp 2850 89
imp 2813 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 2769
imp 2857 89
imp 2858 89
imp 618 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2737 2867
all 2868
imp 2869 89
imp 2099 2870
imp 2871 89
imp 2872 89
imp 368 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 258
all 2882
all 2883
all 2884
all 2885
all 2886
= 7 708
imp 2888 89
all 2889
imp 2890 89
* 274 835
s 2892
= 7 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 5
= 868 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
imp 2906 2769
imp 2907 89
imp 2908 89
imp 618 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2891 2917
all 2918
imp 2919 89
imp 2126 2920
imp 2921 89
imp 2922 89
imp 368 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
* 934 5
s 2932
= 707 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 137
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
= 7 664
imp 2947 89
all 2948
imp 2949 89
v n10
* 274 2951
s 2952
= 7 2953
imp 2954 89
all 2955
imp 2956 89
v n11
* 1 2953
+ 2959 5
= 2958 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2957 2965
imp 2966 89
imp 2967 2769
imp 2968 89
imp 2969 89
imp 618 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2950 2978
all 2979
imp 2980 89
imp 2946 2981
imp 2982 89
imp 2983 89
imp 368 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
* 706 388
s 2993
= 7 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 5
= 657 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
= 17 59
imp 3008 89
imp 3007 3009
imp 3010 89
imp 3011 89
imp 2992 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 2931 3020
all 3021
all 3022
all 3023
all 3024
* 706 868
s 3026
= 7 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 5
= 2951 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
v n14
+ 3041 158
+ 2815 17
+ 3043 433
= 3042 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 2841
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 202 3056
imp 3057 89
imp 2814 3058
imp 3059 89
imp 3060 89
imp 3040 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 2769
imp 3067 89
imp 3068 89
imp 618 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 2891 3077
all 3078
imp 3079 89
imp 2126 3080
imp 3081 89
imp 3082 89
imp 368 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
* 706 2958
s 3092
= 7 3093
imp 3094 89
all 3095
imp 3096 89
* 1 3093
+ 3098 5
= 2817 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3097 3104
imp 3105 89
v n16
+ 3107 158
v n15
+ 3109 17
+ 3110 433
= 3108 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 2841
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 202 3123
imp 3124 89
imp 2814 3125
imp 3126 89
imp 3127 89
imp 3106 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 2769
imp 3134 89
imp 3135 89
imp 618 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 2950 3144
all 3145
imp 3146 89
imp 2946 3147
imp 3148 89
imp 3149 89
imp 368 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
* 708 657
s 3159
= 7 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 5
= 664 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
+ 2958 158
+ 2951 17
+ 3175 433
= 3174 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 2841
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 202 3188
imp 3189 89
imp 2814 3190
imp 3191 89
imp 3192 89
imp 3173 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 3009
imp 3199 89
imp 3200 89
imp 3158 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3091 3209
all 3210
all 3211
all 3212
all 3213
all 3214
all 3215
imp 2612 89
all 3217
imp 3218 89
all 3219
imp 1848 89
imp 266 3221
imp 3222 89
imp 892 3223
imp 731 3224
all 3225
all 3226
imp 885 3224
all 3228
all 3229
imp 3227 3230
all 3231
all 3232
all 3233
* 17 137
+ 3235 987
* 17 122
+ 3237 989
= 3236 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 1064 3245
all 3246
all 3247
all 3248
all 3249
+ 122 1142
+ 17 1144
= 3251 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
* 388 122
+ 3260 1142
+ 156 1144
= 3261 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3259 3269
imp 1152 3270
all 3271
all 3272
all 3273
all 3274
all 3275
= 1 388
imp 1290 3277
= 1301 657
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 1299 3283
imp 3284 89
imp 1295 3285
imp 3286 89
imp 3278 3287
imp 3288 89
imp 3289 258
all 3290
imp 1290 2489
= 1301 388
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 1299 3297
imp 3298 89
imp 1295 3299
imp 3300 89
imp 3292 3301
imp 3302 89
imp 3303 258
all 3304
= 51 137
imp 1872 3306
= 1884 388
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 1882 3312
imp 3313 89
imp 1878 3314
imp 3315 89
imp 3307 3316
imp 3317 89
imp 3318 89
= 1868 137
imp 1872 3320
= 1924 388
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 1923 3326
imp 3327 89
imp 1878 3328
imp 3329 89
imp 3321 3330
imp 3331 89
imp 3319 3332
imp 3333 2829
imp 3333 89
imp 3335 2832
imp 3336 89
imp 3334 3337
imp 3338 89
= 51 122
imp 1872 3340
= 1884 137
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 1882 3346
imp 3347 89
imp 1878 3348
imp 3349 89
imp 3341 3350
imp 3351 89
imp 3352 89
= 1868 122
imp 1872 3354
= 1924 137
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 1923 3360
imp 3361 89
imp 1878 3362
imp 3363 89
imp 3355 3364
imp 3365 89
imp 3353 3366
imp 3367 1173
imp 3367 89
imp 3369 1176
imp 3370 89
imp 3368 3371
imp 3372 89
= 51 1336
imp 1872 3374
* 388 137
= 1884 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 1882 3381
imp 3382 89
imp 1878 3383
imp 3384 89
imp 3375 3385
imp 3386 89
imp 3387 89
= 1868 1336
imp 1872 3389
= 1924 3376
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 1923 3395
imp 3396 89
imp 1878 3397
imp 3398 89
imp 3390 3399
imp 3400 89
imp 3388 3401
imp 3402 258
imp 3402 89
imp 3404 1003
imp 3405 89
imp 3403 3406
imp 3407 89
* 1866 5
+ 17 3409
* 1866 1
+ 1336 3411
= 3410 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3408 3419
imp 3373 3420
imp 3339 3421
imp 3305 3422
imp 3291 3423
all 3424
all 3425
all 3426
all 3427
all 3428
imp 1290 1271
= 1301 122
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 1299 3435
imp 3436 89
imp 1295 3437
imp 3438 89
imp 3430 3439
imp 3440 89
imp 3441 258
all 3442
= 1 69
imp 1290 3444
= 1301 322
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 1299 3450
imp 3451 89
imp 1295 3452
imp 3453 89
imp 3445 3454
imp 3455 89
imp 3456 258
all 3457
imp 1592 3458
imp 3443 3459
all 3460
all 3461
= 179 137
imp 3463 89
all 3464
imp 3465 89
= 7 534
imp 3467 89
all 3468
imp 3469 89
* 1 534
+ 3471 5
= 657 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
imp 3479 3223
imp 3466 3480
all 3481
all 3482
imp 1345 2917
all 3484
imp 3485 89
imp 824 3486
imp 3487 89
imp 3488 89
imp 368 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 1592
imp 3483 3498
all 3499
all 3500
all 3501
all 3502
imp 844 3223
imp 828 3504
all 3505
all 3506
+ 708 1
= 3508 2933
imp 3509 89
all 3510
imp 3511 89
+ 2938 388
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 2981
imp 3521 89
imp 3522 89
imp 368 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
+ 0 158
+ 2506 433
= 3532 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 2841
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 202 3545
imp 3546 89
imp 2814 3547
imp 3548 89
imp 3549 89
imp 3106 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 2769
imp 3556 89
imp 3557 89
imp 618 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 2950 3566
all 3567
imp 3568 89
imp 2946 3569
imp 3570 89
imp 3571 89
imp 368 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 51 17
imp 1872 3581
= 1884 122
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 1882 3587
imp 3588 89
imp 1878 3589
imp 3590 89
imp 3582 3591
imp 3592 89
imp 3593 89
= 1868 17
imp 1872 3595
= 1924 122
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 1923 3601
imp 3602 89
imp 1878 3603
imp 3604 89
imp 3596 3605
imp 3606 89
imp 3594 3607
imp 3608 258
imp 3608 89
imp 3610 1003
imp 3611 89
imp 3609 3612
imp 3613 89
+ 122 3409
+ 17 3411
= 3615 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3614 3623
imp 3580 3624
imp 3531 3625
imp 3507 3626
all 3627
all 3628
all 3629
all 3630
imp 2575 3631
all 3632
all 3633
imp 2673 89
all 3635
imp 3636 89
all 3637
= 1870 137
imp 1872 3639
= 1944 388
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 1943 3645
imp 3646 89
imp 1878 3647
imp 3648 89
imp 3640 3649
imp 3650 89
imp 3319 3651
imp 3652 2829
imp 3652 89
imp 3654 2832
imp 3655 89
imp 3653 3656
imp 3657 89
= 1870 122
imp 1872 3659
= 1944 137
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 1943 3665
imp 3666 89
imp 1878 3667
imp 3668 89
imp 3660 3669
imp 3670 89
imp 3353 3671
imp 3672 1173
imp 3672 89
imp 3674 1176
imp 3675 89
imp 3673 3676
imp 3677 89
= 1870 1336
imp 1872 3679
= 1944 3376
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 1943 3685
imp 3686 89
imp 1878 3687
imp 3688 89
imp 3680 3689
imp 3690 89
imp 3388 3691
imp 3692 258
imp 3692 89
imp 3694 1003
imp 3695 89
imp 3693 3696
imp 3697 89
imp 3698 3419
imp 3678 3699
imp 3658 3700
imp 3305 3701
imp 3291 3702
all 3703
all 3704
all 3705
all 3706
all 3707
+ 248 158
+ 2649 433
= 3709 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 2841
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 202 3722
imp 3723 89
imp 2814 3724
imp 3725 89
imp 3726 89
imp 3106 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 2769
imp 3733 89
imp 3734 89
imp 618 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 2950 3743
all 3744
imp 3745 89
imp 2946 3746
imp 3747 89
imp 3748 89
imp 368 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
= 1870 17
imp 1872 3758
= 1944 122
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 1943 3764
imp 3765 89
imp 1878 3766
imp 3767 89
imp 3759 3768
imp 3769 89
imp 3594 3770
imp 3771 258
imp 3771 89
imp 3773 1003
imp 3774 89
imp 3772 3775
imp 3776 89
imp 3777 3623
imp 3757 3778
imp 3531 3779
imp 3507 3780
all 3781
all 3782
all 3783
all 3784
imp 2647 3785
all 3786
all 3787
imp 2727 89
all 3789
imp 3790 89
all 3791
= 1866 137
imp 1872 3793
= 1904 388
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 1903 3799
imp 3800 89
imp 1878 3801
imp 3802 89
imp 3794 3803
imp 3804 89
imp 3319 3805
imp 3806 2829
imp 3806 89
imp 3808 2832
imp 3809 89
imp 3807 3810
imp 3811 89
= 1866 122
imp 1872 3813
= 1904 137
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 1903 3819
imp 3820 89
imp 1878 3821
imp 3822 89
imp 3814 3823
imp 3824 89
imp 3353 3825
imp 3826 1173
imp 3826 89
imp 3828 1176
imp 3829 89
imp 3827 3830
imp 3831 89
= 1866 1336
imp 1872 3833
= 1904 3376
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 1903 3839
imp 3840 89
imp 1878 3841
imp 3842 89
imp 3834 3843
imp 3844 89
imp 3388 3845
imp 3846 258
imp 3846 89
imp 3848 1003
imp 3849 89
imp 3847 3850
imp 3851 89
imp 3852 3419
imp 3832 3853
imp 3812 3854
imp 3305 3855
imp 3291 3856
all 3857
all 3858
all 3859
all 3860
all 3861
+ 2704 433
= 3532 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 2841
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 202 3875
imp 3876 89
imp 2814 3877
imp 3878 89
imp 3879 89
imp 3106 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 2769
imp 3886 89
imp 3887 89
imp 618 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 2950 3896
all 3897
imp 3898 89
imp 2946 3899
imp 3900 89
imp 3901 89
imp 368 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
= 1866 17
imp 1872 3911
= 1904 122
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 1903 3917
imp 3918 89
imp 1878 3919
imp 3920 89
imp 3912 3921
imp 3922 89
imp 3594 3923
imp 3924 258
imp 3924 89
imp 3926 1003
imp 3927 89
imp 3925 3928
imp 3929 89
imp 3930 3623
imp 3910 3931
imp 3531 3932
imp 3507 3933
all 3934
all 3935
all 3936
all 3937
imp 2703 3938
all 3939
all 3940
all 2615
all 3942
all 2676
all 3944
all 2730
all 3946
all 3631
all 3948
all 3785
all 3950
all 3938
all 3952
imp 3953 89
imp 3951 3954
imp 3955 89
imp 3956 89
imp 3949 3957
imp 3958 89
imp 3959 89
imp 3947 3960
imp 3961 89
imp 3962 89
imp 3945 3963
imp 3964 89
imp 3965 89
imp 3943 3966
imp 3967 89
hyp
mp 861 3969 3969
intro 3970
intro 3971
mp 2574 3969 3972
intro 3973
dne 3974
mp 861 3969 3975
imp 2832 89
imp 311 201
imp 311 89
+ 0 987
+ 2506 989
= 3980 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 1089 5
imp 3989 89
all 3990
imp 3991 89
imp 3992 312
imp 3992 89
+ 986 1142
+ 122 1144
= 3995 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 1173
imp 4006 89
imp 4008 1176
imp 4009 89
imp 4007 4010
imp 4011 89
imp 3994 4012
imp 4013 89
imp 3993 4014
imp 4015 89
imp 4016 89
imp 3988 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 3979 4022
imp 4023 89
imp 3978 4024
imp 4025 89
imp 4026 3614
imp 3977 4027
imp 2414 4028
imp 2575 4029
spec 2617 5 3969
spec 4030 1 4031
mp 2575 4032 3969
mp 1828 4033 3969
mp 1628 4034 3969
mp 2606 4035 3969
intro 4036
intro 4037
intro 4038
gen 4039
gen 4040
mp 3943 3969 4041
+ 248 987
+ 2649 989
= 4043 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 4017
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 3979 4056
imp 4057 89
imp 3978 4058
imp 4059 89
imp 4060 3777
imp 3977 4061
imp 2414 4062
imp 2647 4063
spec 2678 5 3969
spec 4064 1 4065
mp 2647 4066 3969
mp 1828 4067 3969
mp 1628 4068 3969
mp 2666 4069 3969
intro 4070
intro 4071
intro 4072
gen 4073
gen 4074
mp 3945 3969 4075
+ 2704 989
= 3980 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 4017
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 3979 4089
imp 4090 89
imp 3978 4091
imp 4092 89
imp 4093 3930
imp 3977 4094
imp 2414 4095
imp 2703 4096
spec 2732 5 3969
spec 4097 1 4098
mp 2703 4099 3969
mp 1828 4100 3969
mp 1628 4101 3969
mp 2721 4102 3969
intro 4103
intro 4104
intro 4105
gen 4106
gen 4107
mp 3947 3969 4108
= 868 837
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 834 4114
imp 4115 89
imp 4116 3223
imp 828 4117
all 4118
all 4119
= 2817 2960
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 2957 4125
imp 4126 89
imp 4127 2769
imp 4128 89
imp 4129 89
imp 618 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 2950 4138
all 4139
imp 4140 89
imp 3520 4141
imp 4142 89
imp 4143 89
imp 368 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
= 2815 3099
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 3097 4157
imp 4158 89
imp 4159 3550
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 2769
imp 4165 89
imp 4166 89
imp 618 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 2950 4175
all 4176
imp 4177 89
imp 2946 4178
imp 4179 89
imp 4180 89
imp 368 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 3624
imp 4152 4190
imp 4120 4191
all 4192
all 4193
all 4194
all 4195
imp 2575 4196
spec 3633 5 3969
spec 4197 1 4198
mp 2575 4199 3969
gen 4200
gen 4201
mp 3949 3969 4202
imp 4159 3727
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 2769
imp 4209 89
imp 4210 89
imp 618 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 2950 4219
all 4220
imp 4221 89
imp 2946 4222
imp 4223 89
imp 4224 89
imp 368 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 3778
imp 4152 4234
imp 4120 4235
all 4236
all 4237
all 4238
all 4239
imp 2647 4240
spec 3787 5 3969
spec 4241 1 4242
mp 2647 4243 3969
gen 4244
gen 4245
mp 3951 3969 4246
imp 4159 3880
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 2769
imp 4253 89
imp 4254 89
imp 618 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 2950 4263
all 4264
imp 4265 89
imp 2946 4266
imp 4267 89
imp 4268 89
imp 368 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 3931
imp 4152 4278
imp 4120 4279
all 4280
all 4281
all 4282
all 4283
imp 2703 4284
spec 3940 5 3969
spec 4285 1 4286
mp 2703 4287 3969
gen 4288
gen 4289
mp 3953 4247 4290
intro 4291
mp 3956 4203 4292
intro 4293
mp 3959 4109 4294
intro 4295
mp 3962 4076 4296
intro 4297
mp 3965 4042 4298
intro 4299
mp 3968 3976 4300
intro 4301
intro 4302
intro 4303
intro 4304
intro 4305
imp 938 3504
all 4307
all 4308
s 934
* 4310 5
s 4311
= 3508 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 388
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
s 664
= 7 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 2978
all 4331
imp 4332 89
imp 4325 4333
imp 4334 89
imp 4335 89
imp 368 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
= 707 4312
imp 4345 89
all 4346
imp 4347 89
+ 4317 137
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 4330 3896
all 4357
imp 4358 89
imp 4356 4359
imp 4360 89
imp 4361 89
imp 368 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 3931
imp 4344 4371
imp 4309 4372
all 4373
all 4374
all 4375
imp 3937 4376
all 4377
imp 673 3223
imp 372 4379
all 4380
all 4381
= 3508 355
imp 4383 89
all 4384
imp 4385 89
+ 360 388
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
* 274 868
s 4395
= 7 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 5
= 2951 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
imp 4409 2769
imp 4410 89
imp 4411 89
imp 618 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 2737 4420
all 4421
imp 4422 89
imp 4394 4423
imp 4424 89
imp 4425 89
imp 368 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
= 707 355
imp 4435 89
all 4436
imp 4437 89
+ 360 137
= 17 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4438 4444
imp 4445 89
* 706 2951
s 4447
= 7 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 5
= 2958 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 3880
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 2769
imp 4467 89
imp 4468 89
imp 618 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 2737 4477
all 4478
imp 4479 89
imp 4446 4480
imp 4481 89
imp 4482 89
imp 368 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 3931
imp 4434 4492
imp 4382 4493
all 4494
all 4495
all 4496
ind 3937
= 51 51
imp 1872 4499
= 1884 51
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 1882 4505
imp 4506 89
imp 1878 4507
imp 4508 89
imp 4500 4509
imp 4510 89
imp 4511 89
= 1866 51
imp 1872 4513
= 1904 51
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 1903 4519
imp 4520 89
imp 1878 4521
imp 4522 89
imp 4514 4523
imp 4524 89
imp 4512 4525
imp 4526 258
imp 4526 89
imp 4528 1003
imp 4529 89
imp 4527 4530
imp 4531 89
+ 122 3411
= 3410 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 2737 3896
all 4541
imp 4542 89
imp 2099 4543
imp 4544 89
imp 4545 89
imp 368 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 258
= 2815 2806
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 2804 4560
imp 4561 89
imp 4562 3880
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 2769
imp 4568 89
imp 4569 89
imp 618 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 2737 4578
all 4579
imp 4580 89
imp 2099 4581
imp 4582 89
imp 4583 89
imp 368 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 258
all 4593
imp 2813 3880
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 2769
imp 4600 89
imp 4601 89
imp 618 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 2737 4610
all 4611
imp 4612 89
imp 2099 4613
imp 4614 89
imp 4615 89
imp 368 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 258
all 4625
all 4626
= 3532 2819
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 2841
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 202 4639
imp 4640 89
imp 2814 4641
imp 4642 89
imp 4643 89
imp 2813 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 2769
imp 4650 89
imp 4651 89
imp 618 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 2737 4660
all 4661
imp 4662 89
imp 2099 4663
imp 4664 89
imp 4665 89
imp 368 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 258
all 4675
all 4676
all 4677
spec 2886 0 3969
spec 4678 248 4679
spec 4627 137 4680
spec 4594 122 4681
spec 4555 5 4682
mp 4491 4683 3969
refl 5
law 4685
subst 1271 5 51 4684 4686
+ 51 3409
= 4688 3616
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
mp 4527 3969 3969
intro 4696
intro 4697
mp 4531 3969 4698
intro 4699
dne 4700
mp 4511 3969 3969
intro 4702
dne 4703
intro 4704
mp 4526 4701 4705
refl 1
law 4707
subst 260 1 51 4706 4708
* 1866 0
+ 51 4710
+ 51 3411
= 4711 4712
imp 4713 89
all 4714
imp 4715 89
= 4688 4712
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
spec 4721 0 3969
= 4711 4711
spec 4714 0 3969
refl 4711
law 4725
mp 4723 4724 4726
intro 4727
mp 4716 4722 4728
intro 4729
subst 4695 51 1 4709 4730
subst 4540 51 5 4687 4731
intro 4732
* 1871 0
+ 4734 51
= 4735 51
imp 4736 89
imp 1882 4737
imp 4738 89
= 7 1871
imp 4740 89
all 4741
imp 4742 89
+ 4734 1
= 4744 51
imp 4745 89
imp 4743 4746
imp 4747 89
imp 1872 258
+ 1883 5
= 4750 51
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4743 4755
imp 4756 89
imp 1878 4757
imp 4758 89
imp 4749 4759
imp 4760 89
imp 4748 4761
* 1871 5
+ 4763 1
= 4764 51
imp 4765 89
imp 4743 4766
imp 4767 89
imp 4768 4761
all 4769
= 297 51
imp 4771 89
imp 296 4772
imp 4773 89
imp 311 258
= 1254 51
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 296 4780
imp 4781 89
imp 317 4782
imp 4783 89
imp 4775 4784
imp 4785 89
imp 4774 4786
all 4787
all 4788
spec 1269 51 3969
spec 4789 1871 4790
spec 4770 0 4791
spec 4762 51 4792
+ 248 1869
= 4794 1871
spec 1880 1869 3969
= 4794 1
+ 51 51
+ 51 4798
+ 51 4799
+ 51 4800
+ 51 4801
+ 51 4802
+ 51 4803
= 1 1871
= 1871 1
+ 4803 51
= 4807 1
+ 4802 51
+ 51 4809
= 4810 241
= 4809 1
+ 4801 51
+ 51 4813
= 4814 241
= 4813 1
+ 4800 51
+ 51 4817
= 4818 241
= 4817 1
+ 4799 51
+ 51 4821
= 4822 241
= 4821 1
+ 4798 51
+ 51 4825
= 4826 241
+ 4798 1
+ 51 241
= 4828 4829
+ 51 5
+ 4831 1
+ 51 8
= 4832 4833
all 4834
spec 23 51 3969
spec 4835 51 4836
spec 4830 51 4837
refl 4826
law 4839
subst 4827 4825 4799 4838 4840
+ 4799 1
+ 51 4828
= 4842 4843
spec 4835 4798 4836
spec 4844 51 4845
subst 4824 4826 4800 4841 4846
refl 4822
law 4848
subst 4823 4821 4800 4847 4849
+ 4800 1
+ 51 4842
= 4851 4852
spec 4835 4799 4836
spec 4853 51 4854
subst 4820 4822 4801 4850 4855
refl 4818
law 4857
subst 4819 4817 4801 4856 4858
+ 4801 1
+ 51 4851
= 4860 4861
spec 4835 4800 4836
spec 4862 51 4863
subst 4816 4818 4802 4859 4864
refl 4814
law 4866
subst 4815 4813 4802 4865 4867
+ 4802 1
+ 51 4860
= 4869 4870
spec 4835 4801 4836
spec 4871 51 4872
subst 4812 4814 4803 4868 4873
refl 4810
law 4875
subst 4811 4809 4803 4874 4876
+ 4803 1
+ 51 4869
= 4878 4879
spec 4835 4802 4836
spec 4880 51 4881
subst 4808 4810 4804 4877 4882
s 4803
= 1 4807
+ 4803 0
s 4886
= 4887 203
add0 4803
law 4889
refl 4887
law 4891
subst 4888 4886 4803 4890 4892
addS 4803 0
law 4894
subst 4808 4887 4884 4893 4895
refl 4807
law 4897
subst 4885 4807 4884 4896 4898
= 1871 203
s 4802
= 1 4809
+ 4802 0
s 4903
= 4904 203
add0 4802
law 4906
refl 4904
law 4908
subst 4905 4903 4802 4907 4909
addS 4802 0
law 4911
subst 4812 4904 4901 4910 4912
refl 4809
law 4914
subst 4902 4809 4901 4913 4915
= 1870 203
= 1869 1
s 4801
= 1 4813
+ 4801 0
s 4921
= 4922 203
add0 4801
law 4924
refl 4922
law 4926
subst 4923 4921 4801 4925 4927
addS 4801 0
law 4929
subst 4816 4922 4919 4928 4930
refl 4813
law 4932
subst 4920 4813 4919 4931 4933
= 1869 203
s 4800
= 1 4817
+ 4800 0
s 4938
= 4939 203
add0 4800
law 4941
refl 4939
law 4943
subst 4940 4938 4800 4942 4944
addS 4800 0
law 4946
subst 4820 4939 4936 4945 4947
refl 4817
law 4949
subst 4937 4817 4936 4948 4950
= 1868 203
= 1867 1
s 4799
= 1 4821
+ 4799 0
s 4956
= 4957 203
add0 4799
law 4959
refl 4957
law 4961
subst 4958 4956 4799 4960 4962
addS 4799 0
law 4964
subst 4824 4957 4954 4963 4965
refl 4821
law 4967
subst 4955 4821 4954 4966 4968
= 1867 203
s 4798
= 1 4825
= 4825 1
+ 4798 0
s 4974
= 4975 203
add0 4798
law 4977
refl 4975
law 4979
subst 4976 4974 4798 4978 4980
addS 4798 0
law 4982
subst 4973 4975 4971 4981 4983
refl 4825
law 4985
subst 4972 4825 4971 4984 4986
= 1866 203
= 1 4798
= 4798 1
+ 51 0
s 4991
= 4992 203
add0 51
law 4994
refl 4992
law 4996
subst 4993 4991 51 4995 4997
addS 51 0
law 4999
subst 4990 4992 248 4998 5000
refl 4798
law 5002
subst 4989 4798 248 5001 5003
refl 1866
law 5005
subst 4988 248 4798 5004 5006
subst 1897 4971 4825 4987 5007
subst 1897 4825 4799 4838 5008
refl 1867
law 5010
subst 4970 1866 4799 5009 5011
subst 4953 4954 4821 4969 5012
subst 4953 4821 4800 4847 5013
refl 1868
law 5015
subst 4952 1867 4800 5014 5016
subst 1917 4936 4817 4951 5017
subst 1917 4817 4801 4856 5018
refl 1869
law 5020
subst 4935 1868 4801 5019 5021
subst 4918 4919 4813 4934 5022
subst 4918 4813 4802 4865 5023
refl 1870
law 5025
subst 4917 1869 4802 5024 5026
subst 1937 4901 4809 4916 5027
subst 1937 4809 4803 4874 5028
refl 1871
law 5030
subst 4900 1870 4803 5029 5031
subst 4806 4884 4807 4899 5032
subst 4806 4807 4804 4883 5033
subst 4805 1871 4804 5034 5031
+ 4798 4802
spec 4830 4802 4837
+ 4798 1869
= 5038 4828
refl 5038
law 5040
subst 5039 1869 4802 5024 5041
+ 1 1869
= 4794 5043
refl 4794
law 5045
subst 5044 248 4798 5004 5046
subst 4797 5038 5036 5042 5047
subst 4797 5036 4804 5037 5048
subst 4797 4804 1871 5035 5049
mp 4795 4796 5050
intro 5051
mp 1882 3969 5052
= 4735 1
+ 0 51
spec 3 51 3969
+ 1 51
= 4735 5057
= 4734 1
* 4804 0
mul0 4804
law 5061
* 1 0
= 4734 5063
refl 4734
law 5065
subst 5064 1871 4804 5034 5066
subst 5059 5060 0 5062 5067
refl 4735
law 5069
subst 5058 4734 0 5068 5070
subst 5054 5055 51 5056 5071
mp 4736 5053 5072
intro 5073
mp 4739 4793 5074
mp 4511 4733 5075
intro 5076
imp 1896 1915
imp 5078 1173
imp 5078 89
imp 5080 1176
imp 5081 89
imp 5079 5082
imp 5083 89
subst 5084 17 51 3969 3969
mp 4532 5077 5085
intro 5086
imp 2737 2978
all 5088
imp 5089 89
imp 2099 5090
imp 5091 89
imp 5092 89
imp 368 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 258
= 2817 2745
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 2743 5107
imp 5108 89
imp 5109 2769
imp 5110 89
imp 5111 89
imp 618 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 2737 5120
all 5121
imp 5122 89
imp 2099 5123
imp 5124 89
imp 5125 89
imp 368 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 258
all 5135
spec 2797 137 3969
spec 5136 122 5137
spec 5102 17 5138
mp 4434 5139 3969
mp 2829 5087 5140
intro 5141
intro 5142
intro 5143
intro 5144
gen 5145
gen 5146
gen 5147
mp 4497 4498 5148
s 835
* 5150 5
s 5151
= 707 5152
imp 5153 89
all 5154
imp 5155 89
* 1 5152
+ 5157 137
= 17 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5156 5163
imp 5164 89
= 7 868
imp 5166 89
all 5167
imp 5168 89
* 274 2817
s 5170
= 7 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 5
= 2815 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
imp 5184 2769
imp 5185 89
imp 5186 89
imp 618 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5169 5195
all 5196
imp 5197 89
imp 5165 5198
imp 5199 89
imp 5200 89
imp 368 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
* 934 664
s 5210
= 7 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 5
= 835 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
= 137 59
imp 5225 89
imp 5224 5226
imp 5227 89
imp 5228 89
imp 5209 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
s 4326
* 5237 5
s 5238
= 810 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 122
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
= 7 5150
imp 5253 89
all 5254
imp 5255 89
* 274 2958
s 5257
= 7 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 5
= 2817 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
imp 5271 2769
imp 5272 89
imp 5273 89
imp 618 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5256 5282
all 5283
imp 5284 89
imp 5252 5285
imp 5286 89
imp 5287 89
imp 368 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
s 868
* 5297 5
s 5298
= 707 5299
imp 5300 89
all 5301
imp 5302 89
* 1 5299
+ 5304 137
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5303 5310
imp 5311 89
= 7 2951
imp 5313 89
all 5314
imp 5315 89
* 274 2815
s 5317
= 7 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 5
= 3041 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
imp 5331 2769
imp 5332 89
imp 5333 89
imp 618 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5316 5342
all 5343
imp 5344 89
imp 5312 5345
imp 5346 89
imp 5347 89
imp 368 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
* 4326 835
s 5357
= 7 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 5
= 868 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5371 3009
imp 5372 89
imp 5373 89
imp 5356 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5296 5382
imp 2891 5195
all 5384
imp 5385 89
imp 2126 5386
imp 5387 89
imp 5388 89
imp 368 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
* 274 3041
s 5398
= 7 5399
imp 5400 89
all 5401
imp 5402 89
* 1 5399
+ 5404 5
= 3109 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5403 5410
imp 5411 89
imp 5412 2769
imp 5413 89
imp 5414 89
imp 618 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 2950 5423
all 5424
imp 5425 89
imp 2946 5426
imp 5427 89
imp 5428 89
imp 368 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 3040 3009
imp 5438 89
imp 5439 89
imp 5437 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5397 5448
all 5449
= 3041 2899
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 2897 5455
imp 5456 89
imp 5457 2769
imp 5458 89
imp 5459 89
imp 618 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 2891 5468
all 5469
imp 5470 89
imp 2126 5471
imp 5472 89
imp 5473 89
imp 368 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
= 3107 2960
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 2957 5487
imp 5488 89
imp 5489 2769
imp 5490 89
imp 5491 89
imp 618 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 2950 5500
all 5501
imp 5502 89
imp 2946 5503
imp 5504 89
imp 5505 89
imp 368 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
= 2958 3000
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 2998 5519
imp 5520 89
imp 5521 3009
imp 5522 89
imp 5523 89
imp 5514 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5482 5532
all 5533
all 5534
spec 3024 388 3969
spec 5535 137 5536
spec 5450 122 5537
spec 5383 17 5538
mp 4344 5539 3969
+ 137 3409
= 5541 4533
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
+ 388 3409
+ 137 3411
= 5549 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
s 2951
* 5558 5
s 5559
= 707 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 137
= 17 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
= 7 2958
imp 5574 89
all 5575
imp 5576 89
* 706 3109
s 5578
= 7 5579
imp 5580 89
all 5581
imp 5582 89
* 1 5579
+ 5584 5
= 3107 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5583 5590
imp 5591 89
imp 5592 3880
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 2769
imp 5598 89
imp 5599 89
imp 618 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5577 5608
all 5609
imp 5610 89
imp 5573 5611
imp 5612 89
imp 5613 89
imp 368 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
* 5297 2951
s 5623
= 7 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 5
= 2958 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
imp 5637 3880
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 388 59
imp 5643 89
imp 5642 5644
imp 5645 89
imp 5646 89
imp 5622 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
+ 934 1
s 5150
* 5656 5
s 5657
= 5655 5658
imp 5659 89
all 5660
imp 5661 89
* 1 5658
+ 5663 657
= 17 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5662 5669
imp 5670 89
= 7 5297
imp 5672 89
all 5673
imp 5674 89
* 706 2815
s 5676
= 7 5677
imp 5678 89
all 5679
imp 5680 89
* 1 5677
+ 5682 5
= 3041 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 3880
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 2769
imp 5696 89
imp 5697 89
imp 618 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5675 5706
all 5707
imp 5708 89
imp 5671 5709
imp 5710 89
imp 5711 89
imp 368 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
s 5297
* 5721 5
s 5722
= 810 5723
imp 5724 89
all 5725
imp 5726 89
* 1 5723
+ 5728 122
= 17 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5727 5734
imp 5735 89
= 7 5558
imp 5737 89
all 5738
imp 5739 89
* 706 3041
s 5741
= 7 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 5
= 3109 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
imp 5755 3880
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 2769
imp 5761 89
imp 5762 89
imp 618 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5740 5771
all 5772
imp 5773 89
imp 5736 5774
imp 5775 89
imp 5776 89
imp 368 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
s 2958
* 5786 5
s 5787
= 707 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 137
= 17 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
= 7 2817
imp 5802 89
all 5803
imp 5804 89
* 706 3107
s 5806
= 7 5807
imp 5808 89
all 5809
imp 5810 89
v n17
* 1 5807
+ 5813 5
= 5812 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5811 5819
imp 5820 89
imp 5821 3880
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 2769
imp 5827 89
imp 5828 89
imp 618 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5805 5837
all 5838
imp 5839 89
imp 5801 5840
imp 5841 89
imp 5842 89
imp 368 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
* 5558 2958
s 5852
= 7 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 5
= 2817 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
imp 5866 3880
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 3009
imp 5872 89
imp 5873 89
imp 5851 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5785 5882
imp 2891 5608
all 5884
imp 5885 89
imp 2126 5886
imp 5887 89
imp 5888 89
imp 368 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
* 706 5812
s 5898
= 7 5899
imp 5900 89
all 5901
imp 5902 89
v n18
* 1 5899
+ 5905 5
= 5904 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5903 5911
imp 5912 89
imp 5913 3880
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 2769
imp 5919 89
imp 5920 89
imp 618 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 2950 5929
all 5930
imp 5931 89
imp 2946 5932
imp 5933 89
imp 5934 89
imp 368 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
* 708 2817
s 5944
= 7 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 5
= 2815 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
imp 5958 3880
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 3009
imp 5964 89
imp 5965 89
imp 5943 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5897 5974
all 5975
= 5812 3033
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 3031 5981
imp 5982 89
imp 5983 3880
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 2769
imp 5989 89
imp 5990 89
imp 618 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 2891 5999
all 6000
imp 6001 89
imp 2126 6002
imp 6003 89
imp 6004 89
imp 368 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
v n19
= 6014 3099
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 3097 6019
imp 6020 89
imp 6021 3880
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 2769
imp 6027 89
imp 6028 89
imp 618 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 2950 6037
all 6038
imp 6039 89
imp 2946 6040
imp 6041 89
imp 6042 89
imp 368 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
= 3041 3166
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 3164 6056
imp 6057 89
imp 6058 3880
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 3009
imp 6064 89
imp 6065 89
imp 6051 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6013 6074
all 6075
all 6076
imp 3040 3880
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 2769
imp 6083 89
imp 6084 89
imp 618 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 2891 6093
all 6094
imp 6095 89
imp 2126 6096
imp 6097 89
imp 6098 89
imp 368 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 3173 3880
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 3009
imp 6113 89
imp 6114 89
imp 3910 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6107 6123
all 6124
all 6125
all 6126
= 3532 3044
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 2841
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 202 6139
imp 6140 89
imp 2814 6141
imp 6142 89
imp 6143 89
imp 3040 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 2769
imp 6150 89
imp 6151 89
imp 618 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 2891 6160
all 6161
imp 6162 89
imp 2126 6163
imp 6164 89
imp 6165 89
imp 368 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
= 3532 3111
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 2841
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 202 6186
imp 6187 89
imp 2814 6188
imp 6189 89
imp 6190 89
imp 3106 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 2769
imp 6197 89
imp 6198 89
imp 618 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 2950 6207
all 6208
imp 6209 89
imp 2946 6210
imp 6211 89
imp 6212 89
imp 368 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
= 3532 3176
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 2841
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 202 6233
imp 6234 89
imp 2814 6235
imp 6236 89
imp 6237 89
imp 3173 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 3009
imp 6244 89
imp 6245 89
imp 6221 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6174 6254
all 6255
all 6256
all 6257
all 6258
spec 3215 0 3969
spec 6259 248 6260
spec 6127 664 6261
spec 6077 657 6262
spec 5976 388 6263
spec 5883 122 6264
mp 5720 6265 3969
+ 657 3409
+ 388 3411
= 6267 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
+ 664 3409
+ 657 3411
= 6276 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
+ 835 3409
+ 664 3411
= 6285 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
= 122 0
imp 6294 312
imp 6294 89
+ 0 1142
+ 2704 1144
= 6297 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
= 989 5
imp 6306 89
all 6307
imp 6308 89
imp 6309 311
imp 6309 89
+ 122 1161
= 1160 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 2829
imp 6322 89
imp 6324 2832
imp 6325 89
imp 6323 6326
imp 6327 89
imp 6311 6328
imp 6329 89
imp 6310 6330
imp 6331 89
imp 6332 89
imp 6305 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6296 6338
imp 6339 89
imp 6295 6340
imp 6341 89
= 51 388
imp 1872 6343
= 1884 657
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 1882 6349
imp 6350 89
imp 1878 6351
imp 6352 89
imp 6344 6353
imp 6354 89
imp 6355 89
= 1866 388
imp 1872 6357
= 1904 657
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 1903 6363
imp 6364 89
imp 1878 6365
imp 6366 89
imp 6358 6367
imp 6368 89
imp 6356 6369
imp 6370 258
imp 6370 89
imp 6372 1003
imp 6373 89
imp 6371 6374
imp 6375 89
imp 6376 89
all 6377
spec 3791 137 3969
+ 868 3409
+ 835 3411
= 6380 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
+ 2951 3409
= 6389 3616
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
refl 657
law 6397
+ 868 3411
= 3410 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
= 1 835
refl 664
law 6408
subst 6407 664 322 3969 6409
+ 3235 3409
= 6411 6381
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
+ 3376 3409
+ 3235 3411
= 6419 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
* 657 388
+ 6428 3409
+ 942 3411
= 6429 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
+ 942 3409
= 6438 3616
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
= 6429 3616
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6445 6452
imp 6437 6453
* 664 657
+ 6455 3409
= 6456 4533
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
= 6456 3616
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 3623 6470
imp 6463 6471
all 6472
* 1 17
= 5541 3616
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 3623 6481
imp 5548 6482
all 6483
all 6484
spec 1085 1866 3969
spec 6485 322 6486
spec 6473 6474 6487
spec 6454 657 6488
= 5549 3616
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
= 6267 4533
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
* 657 17
+ 6504 3409
+ 322 3411
= 6505 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6503 6513
= 6276 4533
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
* 664 17
+ 6522 3409
= 6523 6506
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6521 6530
all 6531
+ 156 3409
= 6533 6506
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 5548 6540
all 6541
all 6542
spec 2213 1866 3969
spec 6543 122 6544
spec 6532 1 6545
spec 6514 17 6546
s 2817
* 6548 5
s 6549
= 5655 6550
imp 6551 89
all 6552
imp 6553 89
* 1 6550
+ 6555 657
= 17 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6554 6561
imp 6562 89
= 7 2815
imp 6564 89
all 6565
imp 6566 89
imp 6567 5929
all 6568
imp 6569 89
imp 6563 6570
imp 6571 89
imp 6572 89
imp 368 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
+ 5150 1
= 6582 6550
imp 6583 89
all 6584
imp 6585 89
+ 6555 835
= 17 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
* 274 3107
s 6595
= 7 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 5
= 5812 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
imp 6609 2769
imp 6610 89
imp 6611 89
imp 618 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6567 6620
all 6621
imp 6622 89
imp 6594 6623
imp 6624 89
imp 6625 89
imp 368 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
= 179 2817
imp 6635 89
all 6636
imp 6637 89
* 178 2815
s 6639
= 7 6640
imp 6641 89
all 6642
imp 6643 89
* 1 6640
+ 6645 5
= 3041 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6644 6651
imp 6652 89
imp 6653 3223
imp 6638 6654
all 6655
all 6656
= 179 2815
imp 6658 89
all 6659
imp 6660 89
* 178 3041
s 6662
= 7 6663
imp 6664 89
all 6665
imp 6666 89
* 1 6663
+ 6668 5
= 3109 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6667 6674
imp 6675 89
imp 6676 3223
imp 6661 6677
all 6678
all 6679
+ 5297 1
s 2815
* 6682 5
s 6683
= 6681 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 868
= 17 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
= 7 3041
imp 6698 89
all 6699
imp 6700 89
* 274 5812
s 6702
= 7 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 5
= 5904 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
imp 6716 2769
imp 6717 89
imp 6718 89
imp 618 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6701 6727
all 6728
imp 6729 89
imp 6697 6730
imp 6731 89
imp 6732 89
imp 368 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
+ 4326 1
= 6742 6684
imp 6743 89
all 6744
imp 6745 89
+ 6689 664
= 17 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
* 706 5904
s 6755
= 7 6756
imp 6757 89
all 6758
imp 6759 89
* 1 6756
+ 6761 5
= 6014 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6760 6767
imp 6768 89
imp 6769 3880
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 2769
imp 6775 89
imp 6776 89
imp 618 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6701 6785
all 6786
imp 6787 89
imp 6754 6788
imp 6789 89
imp 6790 89
imp 368 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
= 51 657
imp 1872 6800
= 1884 664
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 1882 6806
imp 6807 89
imp 1878 6808
imp 6809 89
imp 6801 6810
imp 6811 89
imp 6812 89
= 1866 657
imp 1872 6814
= 1904 664
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 1903 6820
imp 6821 89
imp 1878 6822
imp 6823 89
imp 6815 6824
imp 6825 89
imp 6813 6826
imp 6827 258
imp 6827 89
imp 6829 1003
imp 6830 89
imp 6828 6831
imp 6832 89
= 6267 3616
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6833 6840
imp 6799 6841
imp 6741 6842
imp 6680 6843
= 179 3041
imp 6845 89
all 6846
imp 6847 89
* 178 3109
s 6849
= 7 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 5
= 3107 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
imp 6863 3223
imp 6848 6864
all 6865
all 6866
+ 5558 1
s 3041
* 6869 5
s 6870
= 6868 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 2951
= 17 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 7 3109
imp 6885 89
all 6886
imp 6887 89
* 274 5904
s 6889
= 7 6890
imp 6891 89
all 6892
imp 6893 89
* 1 6890
+ 6895 5
= 6014 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6894 6901
imp 6902 89
imp 6903 2769
imp 6904 89
imp 6905 89
imp 618 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6888 6914
all 6915
imp 6916 89
imp 6884 6917
imp 6918 89
imp 6919 89
imp 368 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
= 707 6871
imp 6929 89
all 6930
imp 6931 89
+ 6876 137
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
* 706 6014
s 6941
= 7 6942
imp 6943 89
all 6944
imp 6945 89
v n20
* 1 6942
+ 6948 5
= 6947 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6946 6954
imp 6955 89
imp 6956 3880
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 2769
imp 6962 89
imp 6963 89
imp 618 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6888 6972
all 6973
imp 6974 89
imp 6940 6975
imp 6976 89
imp 6977 89
imp 368 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
= 51 664
imp 1872 6987
= 1884 835
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 1882 6993
imp 6994 89
imp 1878 6995
imp 6996 89
imp 6988 6997
imp 6998 89
imp 6999 89
= 1866 664
imp 1872 7001
= 1904 835
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 1903 7007
imp 7008 89
imp 1878 7009
imp 7010 89
imp 7002 7011
imp 7012 89
imp 7000 7013
imp 7014 258
imp 7014 89
imp 7016 1003
imp 7017 89
imp 7015 7018
imp 7019 89
imp 7020 3623
imp 6986 7021
imp 6928 7022
imp 6867 7023
all 7024
= 179 3109
imp 7026 89
all 7027
imp 7028 89
* 178 3107
s 7030
= 7 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 5
= 5812 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
imp 7044 3223
imp 7029 7045
all 7046
all 7047
s 3109
* 7049 5
s 7050
= 3508 7051
imp 7052 89
all 7053
imp 7054 89
* 1 7051
+ 7056 388
= 17 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7055 7062
imp 7063 89
= 7 3107
imp 7065 89
all 7066
imp 7067 89
* 274 6014
s 7069
= 7 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 5
= 6947 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
imp 7083 2769
imp 7084 89
imp 7085 89
imp 618 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7068 7094
all 7095
imp 7096 89
imp 7064 7097
imp 7098 89
imp 7099 89
imp 368 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
= 707 7051
imp 7109 89
all 7110
imp 7111 89
+ 7056 137
= 17 7113
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 7112 7118
imp 7119 89
* 706 6947
s 7121
= 7 7122
imp 7123 89
all 7124
imp 7125 89
v n21
* 1 7122
+ 7128 5
= 7127 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7126 7134
imp 7135 89
imp 7136 3880
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 2769
imp 7142 89
imp 7143 89
imp 618 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7068 7152
all 7153
imp 7154 89
imp 7120 7155
imp 7156 89
imp 7157 89
imp 368 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 3931
imp 7108 7167
imp 7048 7168
all 7169
all 7170
spec 7171 388 3969
spec 7025 122 7172
spec 6844 1 7173
= 179 6548
imp 7175 89
all 7176
imp 7177 89
imp 7178 6654
all 7179
all 7180
imp 731 6677
all 7182
all 7183
imp 885 6677
all 7185
all 7186
imp 7184 7187
= 3107 788
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 786 7193
imp 7194 89
imp 7195 3223
imp 731 7196
all 7197
all 7198
imp 885 7196
all 7200
all 7201
imp 7199 7202
all 7203
spec 3233 2958 3969
spec 7204 2951 7205
spec 7188 868 7206
mp 7181 7207 3969
mp 6657 7174 7208
mp 6634 7209 3969
mp 6581 7210 3969
mp 6376 7211 3969
mp 6496 6547 7212
mp 6427 6489 7213
= 6285 6420
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
= 6380 3616
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 6406
imp 3623 4540
all 7230
spec 1109 1866 3969
spec 7231 657 7232
spec 7229 6474 7233
= 51 3376
imp 1872 7235
= 1884 6428
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 1882 7241
imp 7242 89
imp 1878 7243
imp 7244 89
imp 7236 7245
imp 7246 89
imp 7247 89
= 1866 3376
imp 1872 7249
= 1904 6428
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 1903 7255
imp 7256 89
imp 1878 7257
imp 7258 89
imp 7250 7259
imp 7260 89
imp 7248 7261
= 657 51
imp 7262 7263
imp 7262 89
= 657 248
imp 7265 7266
imp 7267 89
imp 7264 7268
imp 7269 89
imp 1290 2338
= 1301 664
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 1299 7276
imp 7277 89
imp 1295 7278
imp 7279 89
imp 7271 7280
imp 7281 89
imp 7282 258
all 7283
= 1 664
imp 1290 7285
= 1301 835
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 1299 7291
imp 7292 89
imp 1295 7293
imp 7294 89
imp 7286 7295
imp 7296 89
imp 7297 258
all 7298
imp 6827 1173
imp 6829 1176
imp 7301 89
imp 7300 7302
imp 7303 89
= 122 51
imp 6370 7305
= 122 248
imp 6372 7307
imp 7308 89
imp 7306 7309
imp 7310 89
= 51 6428
imp 1872 7312
= 1884 6455
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 1882 7318
imp 7319 89
imp 1878 7320
imp 7321 89
imp 7313 7322
imp 7323 89
imp 7324 89
= 1866 6428
imp 1872 7326
= 1904 6455
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 1903 7332
imp 7333 89
imp 1878 7334
imp 7335 89
imp 7327 7336
imp 7337 89
imp 7325 7338
imp 7339 258
imp 7339 89
imp 7341 1003
imp 7342 89
imp 7340 7343
imp 7344 89
= 3410 6430
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7345 7352
imp 7311 7353
imp 7304 7354
imp 7284 7355
imp 7299 7356
imp 1290 6407
= 1301 868
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 1299 7363
imp 7364 89
imp 1295 7365
imp 7366 89
imp 7358 7367
imp 7368 89
imp 7369 258
all 7370
imp 7014 2829
imp 7016 2832
imp 7373 89
imp 7372 7374
imp 7375 89
= 51 6455
imp 1872 7377
* 835 664
= 1884 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 1882 7384
imp 7385 89
imp 1878 7386
imp 7387 89
imp 7378 7388
imp 7389 89
imp 7390 89
= 1866 6455
imp 1872 7392
= 1904 7379
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 1903 7398
imp 7399 89
imp 1878 7400
imp 7401 89
imp 7393 7402
imp 7403 89
imp 7391 7404
imp 7405 258
imp 7405 89
imp 7407 1003
imp 7408 89
imp 7406 7409
imp 7410 89
imp 7411 3419
imp 7304 7412
imp 7376 7413
imp 7299 7414
imp 7371 7415
all 7416
= 1 868
imp 1290 7418
= 1301 2951
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 1299 7424
imp 7425 89
imp 1295 7426
imp 7427 89
imp 7419 7428
imp 7429 89
imp 7430 258
all 7431
= 51 835
imp 1872 7433
= 1884 868
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 1882 7439
imp 7440 89
imp 1878 7441
imp 7442 89
imp 7434 7443
imp 7444 89
imp 7445 89
= 1866 835
imp 1872 7447
= 1904 868
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 1903 7453
imp 7454 89
imp 1878 7455
imp 7456 89
imp 7448 7457
imp 7458 89
imp 7446 7459
imp 7460 2829
imp 7460 89
imp 7462 2832
imp 7463 89
imp 7461 7464
imp 7465 89
imp 7014 1173
imp 7016 1176
imp 7468 89
imp 7467 7469
imp 7470 89
= 51 7379
imp 1872 7472
* 868 835
= 1884 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 1882 7479
imp 7480 89
imp 1878 7481
imp 7482 89
imp 7473 7483
imp 7484 89
imp 7485 89
= 1866 7379
imp 1872 7487
= 1904 7474
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 1903 7493
imp 7494 89
imp 1878 7495
imp 7496 89
imp 7488 7497
imp 7498 89
imp 7486 7499
imp 7500 258
imp 7500 89
imp 7502 1003
imp 7503 89
imp 7501 7504
imp 7505 89
imp 7506 3419
imp 7471 7507
imp 7466 7508
imp 7371 7509
imp 7432 7510
all 7511
all 7512
= 1 2951
imp 1290 7514
= 1301 2958
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 1299 7520
imp 7521 89
imp 1295 7522
imp 7523 89
imp 7515 7524
imp 7525 89
imp 7526 258
all 7527
= 51 868
imp 1872 7529
= 1884 2951
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 1882 7535
imp 7536 89
imp 1878 7537
imp 7538 89
imp 7530 7539
imp 7540 89
imp 7541 89
= 1866 868
imp 1872 7543
= 1904 2951
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 1903 7549
imp 7550 89
imp 1878 7551
imp 7552 89
imp 7544 7553
imp 7554 89
imp 7542 7555
imp 7556 2829
imp 7556 89
imp 7558 2832
imp 7559 89
imp 7557 7560
imp 7561 89
* 868 122
= 51 7563
imp 1872 7564
* 2951 137
= 1884 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 1882 7571
imp 7572 89
imp 1878 7573
imp 7574 89
imp 7565 7575
imp 7576 89
imp 7577 89
= 1866 7563
imp 1872 7579
= 1904 7566
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 1903 7585
imp 7586 89
imp 1878 7587
imp 7588 89
imp 7580 7589
imp 7590 89
imp 7578 7591
imp 7592 258
imp 7592 89
imp 7594 1003
imp 7595 89
imp 7593 7596
imp 7597 89
imp 7598 3419
imp 3832 7599
imp 7562 7600
imp 3305 7601
imp 7528 7602
all 7603
all 7604
all 7605
spec 3861 388 3969
spec 7606 137 7607
spec 7513 1 7608
spec 7417 17 7609
spec 7357 657 7610
= 810 6684
imp 7612 89
all 7613
imp 7614 89
+ 6689 122
= 17 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7623 6730
imp 7624 89
imp 7625 89
imp 368 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 1592
imp 6680 7635
imp 3466 6864
all 7637
all 7638
imp 1345 6914
all 7640
imp 7641 89
imp 824 7642
imp 7643 89
imp 7644 89
imp 368 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 1592
imp 7639 7654
all 7655
= 5812 3472
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 3470 7661
imp 7662 89
imp 7663 3223
imp 3466 7664
all 7665
all 7666
= 6947 2899
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 2897 7672
imp 7673 89
imp 7674 2769
imp 7675 89
imp 7676 89
imp 618 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 1345 7685
all 7686
imp 7687 89
imp 824 7688
imp 7689 89
imp 7690 89
imp 368 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 1592
imp 7667 7700
all 7701
all 7702
spec 3502 2958 3969
spec 7703 2951 7704
spec 7656 868 7705
spec 7636 388 7706
mp 6657 7707 7208
mp 6634 7708 3969
mp 7284 7611 7709
= 137 248
imp 7711 89
imp 3291 7712
imp 7712 3291
imp 7714 89
imp 7713 7715
= 249 388
imp 7717 89
all 7718
imp 7719 89
= 59 657
imp 7721 89
all 7722
imp 7723 89
imp 259 3277
imp 7724 7725
all 7726
imp 7727 89
imp 7720 7728
imp 7729 89
spec 1854 137 3969
mp 7730 7731 3969
mp 7714 3969 3969
intro 7733
intro 7734
mp 7716 7732 7735
intro 7736
dne 7737
mp 7712 7738 3969
mp 3291 7710 7739
mp 6376 7740 3969
mp 3812 7741 3969
= 664 51
imp 5078 7743
= 664 248
imp 5080 7745
imp 7746 89
imp 7744 7747
imp 7748 89
subst 7749 835 3376 3969 3969
mp 7270 7742 7750
mp 7221 7234 7751
mp 6418 7214 7752
subst 6406 322 664 6410 7753
subst 6396 657 657 6398 7754
mp 6388 3969 7755
intro 7756
gen 7757
mp 6378 6379 7758
intro 7759
dne 7760
intro 7761
imp 7307 89
imp 1464 201
imp 1464 89
+ 0 1159
+ 2704 1161
= 7766 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
= 1144 5
imp 7775 89
all 7776
imp 7777 89
imp 7778 312
imp 7778 89
+ 122 2359
= 2358 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 1173
imp 7791 89
imp 7793 1176
imp 7794 89
imp 7792 7795
imp 7796 89
imp 7780 7797
imp 7798 89
imp 7779 7799
imp 7800 89
imp 7801 89
imp 7774 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7765 7807
imp 7808 89
imp 7764 7809
imp 7810 89
imp 3806 258
imp 3808 1003
imp 7813 89
imp 7812 7814
imp 7815 89
imp 7811 7816
imp 7712 7817
imp 7730 7818
imp 2703 7819
spec 2732 122 3969
spec 7820 5 7821
mp 2703 7822 3969
mp 2495 7823 3969
mp 7763 7824 3969
mp 6342 7825 3969
mp 3832 7762 7826
intro 7827
imp 201 311
imp 1052 6294
imp 2692 7305
imp 2831 7307
imp 7832 89
imp 7831 7833
imp 7834 89
imp 2828 7835
imp 7836 89
imp 7830 7837
imp 7838 89
imp 7839 89
imp 3870 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 202 7845
imp 7846 89
imp 7829 7847
imp 7848 89
= 707 5624
imp 7850 89
all 7851
imp 7852 89
+ 5629 137
= 2958 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
= 179 5853
imp 7862 89
all 7863
imp 7864 89
+ 5858 17
= 2817 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
imp 5866 114
imp 7873 7874
* 5786 2817
s 7876
= 179 7877
imp 7878 89
all 7879
imp 7880 89
* 1 7877
+ 7882 17
= 2815 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7881 7888
imp 7889 89
= 7 7877
imp 7891 89
all 7892
imp 7893 89
+ 7882 5
= 2815 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
imp 7902 114
imp 7890 7903
all 7904
= 179 5318
imp 7906 89
all 7907
imp 7908 89
+ 5323 17
= 3041 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
imp 5331 114
imp 7917 7918
all 7919
all 7920
= 3109 611
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 609 7926
imp 7927 89
= 3109 762
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 761 7933
imp 7934 89
imp 7935 114
imp 7928 7936
all 7937
all 7938
all 7939
spec 775 2951 3969
spec 7940 868 7941
spec 7921 835 7942
spec 7905 1 7943
spec 7875 122 7944
mp 5637 7945 3969
mp 7861 7946 3969
subst 7849 1 122 7947 3969
mp 6342 7828 7948
intro 7949
mp 3879 3969 3969
intro 7951
intro 7952
mp 5638 3969 7953
intro 7954
dne 7955
mp 3879 7950 7956
intro 7957
mp 5637 3969 3969
intro 7959
intro 7960
mp 5638 3969 7961
intro 7962
dne 7963
mp 5637 7958 7964
intro 7965
mp 5639 7966 3969
mp 6293 3969 7967
intro 7968
gen 7969
mp 5641 3969 7970
intro 7971
dne 7972
intro 7973
mp 5643 3969 3969
intro 7975
intro 7976
mp 5645 3969 7977
intro 7978
dne 7979
mp 5643 7974 7980
intro 7981
mp 5642 3969 3969
intro 7983
intro 7984
mp 5645 3969 7985
intro 7986
dne 7987
mp 5642 7982 7988
intro 7989
mp 5646 3969 3969
intro 7991
intro 7992
mp 5648 3969 7993
intro 7994
dne 7995
mp 5646 7990 7996
intro 7997
mp 5622 3969 3969
intro 7999
intro 8000
mp 5648 3969 8001
intro 8002
dne 8003
mp 5622 7998 8004
intro 8005
mp 5649 8006 3969
mp 6284 3969 8007
intro 8008
gen 8009
mp 5651 3969 8010
intro 8011
dne 8012
mp 6275 3969 8013
intro 8014
gen 8015
mp 5654 6266 8016
intro 8017
dne 8018
intro 8019
mp 1848 3969 3969
intro 8021
intro 8022
mp 3222 3969 8023
intro 8024
dne 8025
mp 1848 8020 8026
intro 8027
mp 266 3969 3969
intro 8029
intro 8030
mp 3222 3969 8031
intro 8032
dne 8033
mp 266 8028 8034
intro 8035
= 5655 934
imp 8037 89
all 8038
imp 8039 89
= 6742 4326
imp 8041 89
all 8042
imp 8043 89
imp 5371 3223
imp 8044 8045
= 179 5150
imp 8047 89
all 8048
imp 8049 89
* 178 868
s 8051
= 7 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 5
= 2951 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
imp 8065 3223
imp 8050 8066
all 8067
spec 8068 388 3969
spec 8046 1 8069
spec 102 708 3969
mp 8040 8070 8071
mp 5224 8072 3969
mp 3223 8036 8073
intro 8074
mp 5225 3969 3969
intro 8076
intro 8077
mp 5227 3969 8078
intro 8079
dne 8080
mp 5225 8075 8081
intro 8082
mp 5224 3969 3969
intro 8084
intro 8085
mp 5227 3969 8086
intro 8087
dne 8088
mp 5224 8083 8089
intro 8090
mp 5228 3969 3969
intro 8092
intro 8093
mp 5230 3969 8094
intro 8095
dne 8096
mp 5228 8091 8097
intro 8098
mp 5209 3969 3969
intro 8100
intro 8101
mp 5230 3969 8102
intro 8103
dne 8104
mp 5209 8099 8105
intro 8106
mp 5231 8107 3969
mp 5557 3969 8108
intro 8109
gen 8110
mp 5233 3969 8111
intro 8112
dne 8113
mp 5548 3969 8114
intro 8115
gen 8116
mp 5236 5540 8117
intro 8118
dne 8119
intro 8120
intro 8121
intro 8122
intro 8123
gen 8124
gen 8125
gen 8126
intro 8127
gen 8128
mp 4378 5149 8129
intro 8130
gen 8131
gen 8132
mp 3941 4306 8133
intro 8134
imp 3805 89
imp 3332 89
imp 3825 89
imp 3366 89
= 3615 6420
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
mp 3809 3969 3969
intro 8147
intro 8148
mp 3811 3969 8149
intro 8150
dne 8151
= 1866 1870
= 1899 1870
imp 8154 89
all 8155
imp 8156 89
= 1899 5
imp 8158 89
all 8159
imp 8160 89
imp 1897 89
imp 8161 8162
spec 199 1866 3969
spec 8163 1870 8164
+ 1867 1866
= 8166 1870
spec 8155 1866 3969
= 8166 1
= 1 1870
subst 8170 1870 4803 5029 5026
+ 4800 4799
= 8172 1
+ 4799 4799
+ 51 8174
= 8175 241
= 8174 1
+ 4798 4799
+ 51 8178
= 8179 241
spec 4830 4799 4837
refl 8179
law 8182
subst 8180 8178 4801 8181 8183
spec 4844 4799 4845
subst 8177 8179 4802 8184 8185
refl 8175
law 8187
subst 8176 8174 4802 8186 8188
spec 4853 4799 4854
subst 8173 8175 4803 8189 8190
+ 4800 1866
= 8192 4851
refl 8192
law 8194
subst 8193 1866 4799 5009 8195
+ 1 1866
= 8166 8197
refl 8166
law 8199
subst 8198 1867 4800 5014 8200
subst 8169 8192 8172 8196 8201
subst 8169 8172 4803 8191 8202
subst 8169 4803 1870 8171 8203
mp 8167 8168 8204
intro 8205
mp 8157 8165 8206
imp 1872 3277
= 4750 657
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 4743 8213
imp 8214 89
imp 1878 8215
imp 8216 89
imp 8208 8217
imp 8218 89
imp 8219 1897
imp 6369 8220
= 5 657
imp 1872 8222
= 179 1871
imp 8224 89
all 8225
imp 8226 89
+ 1883 17
= 8228 664
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8227 8233
imp 8234 89
imp 1878 8235
imp 8236 89
imp 8223 8237
imp 8238 89
imp 1872 2338
= 4750 664
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 4743 8245
imp 8246 89
imp 1878 8247
imp 8248 89
imp 8240 8249
imp 8250 89
imp 8251 114
imp 8239 8252
all 8253
= 5 664
imp 311 8255
= 1509 835
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 885 8261
imp 8262 89
imp 317 8263
imp 8264 89
imp 8256 8265
imp 8266 89
imp 311 7285
= 1254 835
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 296 8273
imp 8274 89
imp 317 8275
imp 8276 89
imp 8268 8277
imp 8278 89
imp 8279 114
imp 8267 8280
all 8281
all 8282
spec 1525 137 3969
spec 8283 1871 8284
spec 8254 1866 8285
spec 8221 1870 8286
mp 3805 8287 3969
mp 3651 8288 3969
mp 8153 8207 8289
intro 8290
= 51 1870
= 249 1870
imp 8293 89
all 8294
imp 8295 89
imp 1873 89
imp 253 8297
spec 199 51 3969
spec 8298 1870 8299
+ 248 1868
= 8301 1870
spec 8294 1868 3969
= 8301 1
+ 4798 4801
spec 4830 4801 4837
+ 4798 1868
= 8307 4828
refl 8307
law 8309
subst 8308 1868 4801 5019 8310
+ 1 1868
= 8301 8312
refl 8301
law 8314
subst 8313 248 4798 5004 8315
subst 8304 8307 8305 8311 8316
subst 8304 8305 4803 8306 8317
subst 8304 4803 1870 8171 8318
mp 8302 8303 8319
intro 8320
mp 8296 8300 8321
imp 8219 1873
imp 6355 8323
spec 8254 51 8285
spec 8324 1870 8325
mp 3318 8326 3969
mp 3651 8327 3969
mp 8292 8322 8328
intro 8329
mp 3319 3969 8330
mp 3805 8291 8331
intro 8332
mp 3808 8152 8333
refl 17
law 8335
subst 1252 17 248 8334 8336
+ 2426 3411
= 3615 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
mp 3829 3969 3969
intro 8346
intro 8347
mp 3831 3969 8348
intro 8349
dne 8350
imp 1872 2489
= 4750 388
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 4743 8357
imp 8358 89
imp 1878 8359
imp 8360 89
imp 8352 8361
imp 8362 89
imp 8363 1897
imp 3805 8364
= 5 388
imp 1872 8366
= 8228 657
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8227 8372
imp 8373 89
imp 1878 8374
imp 8375 89
imp 8367 8376
imp 8377 89
imp 8219 114
imp 8378 8379
all 8380
imp 311 8222
= 1509 664
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 885 8387
imp 8388 89
imp 317 8389
imp 8390 89
imp 8382 8391
imp 8392 89
imp 311 2338
= 1254 664
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 296 8399
imp 8400 89
imp 317 8401
imp 8402 89
imp 8394 8403
imp 8404 89
imp 8405 114
imp 8393 8406
all 8407
all 8408
spec 1525 122 3969
spec 8409 1871 8410
spec 8381 1866 8411
spec 8365 1870 8412
mp 3825 8413 3969
mp 3671 8414 3969
mp 8153 8207 8415
intro 8416
imp 8363 1873
imp 3318 8418
spec 8381 51 8411
spec 8419 1870 8420
mp 3352 8421 3969
mp 3671 8422 3969
mp 8292 8322 8423
intro 8424
mp 3353 3969 8425
mp 3825 8417 8426
intro 8427
mp 3828 8351 8428
subst 1271 5 248 8429 4686
* 248 248
+ 8431 3411
= 3410 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
mp 3847 3969 3969
intro 8440
intro 8441
mp 3851 3969 8442
intro 8443
dne 8444
mp 3387 3969 3969
intro 8446
dne 8447
intro 8448
mp 3846 8445 8449
subst 260 1 51 8450 4708
* 1866 51
+ 51 8452
= 8453 8432
imp 8454 89
all 8455
imp 8456 89
= 4688 8432
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
spec 8462 51 3969
+ 8431 4710
= 8453 8464
spec 8455 0 3969
= 8453 1
= 1 8464
= 8464 1
+ 4800 4710
= 8470 4851
= 4710 1
* 4799 0
mul0 4799
law 8474
= 4710 5063
refl 4710
law 8477
subst 8476 1866 4799 5009 8478
subst 8472 8473 0 8475 8479
refl 8470
law 8481
subst 8471 4710 0 8480 8482
+ 1 4710
= 8464 8484
= 8431 1
* 4798 4798
= 8487 1
+ 4798 4798
spec 4830 4798 4837
* 51 4798
+ 8491 8491
= 8492 1
+ 4798 8491
= 8494 4828
= 8491 1
+ 1639 1639
= 8497 1
+ 51 1639
= 8499 241
spec 56 51 3969
refl 8499
law 8502
subst 8500 1639 51 8501 8503
+ 1 1639
= 8497 8505
refl 8497
law 8507
subst 8506 1639 51 8501 8508
subst 8498 8499 4798 8504 8509
* 51 241
+ 1639 55
= 8511 8512
* 51 8
+ 354 55
= 8514 8515
all 8516
spec 74 51 3969
spec 8517 51 8518
spec 8513 51 8519
subst 8496 8497 4798 8510 8520
refl 8494
law 8522
subst 8495 8491 4798 8521 8523
+ 1 8491
= 8492 8525
refl 8492
law 8527
subst 8526 8491 4798 8521 8528
subst 8493 8494 8489 8524 8529
* 4798 1
+ 55 55
= 8531 8532
* 4831 1
+ 55 59
= 8534 8535
all 8536
spec 80 51 3969
spec 8537 51 8538
spec 8533 4798 8539
subst 8488 8492 8489 8530 8540
subst 8488 8489 4800 8490 8541
* 4798 248
= 8543 8531
refl 8543
law 8545
subst 8544 248 4798 5004 8546
* 1 248
= 8431 8548
refl 8431
law 8550
subst 8549 248 4798 5004 8551
subst 8486 8543 8487 8547 8552
subst 8486 8487 4800 8542 8553
refl 8464
law 8555
subst 8485 8431 4800 8554 8556
subst 8469 8470 4938 8483 8557
subst 8469 4938 4800 4942 8558
subst 8468 8464 4800 8559 8556
= 8453 241
= 8452 1
* 4799 51
= 8563 1
* 4798 51
+ 1639 8565
= 8566 1
+ 51 8565
= 8568 241
= 8565 1
spec 8533 51 8539
subst 8570 8497 4798 8510 8571
refl 8568
law 8573
subst 8569 8565 4798 8572 8574
+ 1 8565
= 8566 8576
refl 8566
law 8578
subst 8577 1639 51 8501 8579
subst 8567 8568 4799 8575 8580
* 4799 1
+ 55 8531
= 8582 8583
spec 8537 4798 8538
spec 8584 51 8585
subst 8564 8566 4799 8581 8586
= 8452 52
refl 8452
law 8589
subst 8588 1866 4799 5009 8590
subst 8562 8563 4799 8587 8591
refl 8453
law 8593
subst 8561 8452 4799 8592 8594
subst 8467 4800 8464 8560 8595
mp 8465 8466 8596
intro 8597
mp 8457 8463 8598
intro 8599
subst 8439 51 1 8451 8600
subst 8345 248 5 8430 8601
subst 8146 248 17 8337 8602
intro 8603
= 1 3376
imp 1872 8605
= 4750 6428
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 4743 8611
imp 8612 89
imp 1878 8613
imp 8614 89
imp 8606 8615
imp 8616 89
imp 8617 89
all 8618
= 1 6428
imp 312 8620
= 1273 6455
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 532 8626
imp 8627 89
imp 344 8628
imp 8629 89
imp 8621 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
spec 1288 1336 3969
spec 8635 1871 8636
imp 1872 8620
= 4750 6455
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 4743 8643
imp 8644 89
imp 1878 8645
imp 8646 89
imp 8638 8647
imp 8648 89
subst 8649 1 51 3969 3969
intro 8650
+ 17 4763
+ 51 1883
= 8652 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
+ 122 4763
+ 17 1883
= 8661 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 4743 114
imp 8227 8670
imp 8669 8671
all 8672
spec 1435 1871 3969
spec 8673 1 8674
spec 8672 51 8675
+ 6455 4763
= 8677 8653
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
+ 6455 1883
= 8652 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
+ 7379 1883
= 8661 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
+ 7379 4763
= 8701 8662
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 8669
imp 8700 8709
+ 137 4763
+ 122 1883
= 8711 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
= 8711 8662
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8669 8726
imp 8719 8727
all 8728
all 8729
spec 1085 1871 3969
spec 8730 1 8731
spec 8729 3376 8732
spec 8710 51 8733
= 8652 8693
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8649 8741
= 1 6455
imp 312 8743
= 1273 7379
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 532 8749
imp 8750 89
imp 344 8751
imp 8752 89
imp 8744 8753
imp 8754 89
+ 7474 433
= 1040 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8755 8763
all 8764
spec 1387 3376 3969
spec 8765 1871 8766
spec 8742 1 8767
mp 8617 8768 3969
mp 8692 8734 8769
s 1871
s 8771
s 8772
s 8773
s 8774
s 8775
s 8776
s 8777
s 8778
s 8779
s 8780
s 8781
s 8782
s 8783
s 8784
s 8785
s 8786
s 8787
s 8788
s 8789
s 8790
s 8791
s 8792
s 8793
s 8794
s 8795
s 8796
s 8797
s 8798
s 8799
s 8800
s 8801
s 8802
s 8803
s 8804
s 8805
s 8806
s 8807
s 8808
s 8809
s 8810
+ 8811 4763
= 8812 8653
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
+ 8811 1883
= 8677 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
= 8701 8820
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
= 8812 8662
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 8708
imp 8834 8842
+ 7474 4763
= 8844 8712
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
= 8844 8662
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8669 8858
imp 8851 8859
all 8860
spec 8730 3376 8731
spec 8861 8811 8862
spec 8843 51 8863
* 1870 1870
= 8865 1
+ 51 4804
+ 51 8867
+ 51 8868
+ 51 8869
+ 51 8870
+ 51 8871
+ 51 8872
+ 51 8873
+ 51 8874
+ 51 8875
+ 51 8876
+ 51 8877
+ 51 8878
+ 51 8879
+ 51 8880
+ 51 8881
+ 51 8882
+ 51 8883
+ 51 8884
+ 51 8885
+ 51 8886
+ 51 8887
+ 51 8888
+ 51 8889
+ 51 8890
+ 51 8891
+ 51 8892
+ 51 8893
+ 51 8894
+ 51 8895
+ 51 8896
+ 51 8897
+ 51 8898
+ 51 8899
+ 51 8900
+ 51 8901
+ 51 8902
+ 51 8903
+ 51 8904
+ 51 8905
+ 51 8906
= 1 8811
= 8811 1
+ 8906 51
= 8910 1
+ 8905 51
+ 51 8912
= 8913 241
= 8912 1
+ 8904 51
+ 51 8916
= 8917 241
= 8916 1
+ 8903 51
+ 51 8920
= 8921 241
= 8920 1
+ 8902 51
+ 51 8924
= 8925 241
= 8924 1
+ 8901 51
+ 51 8928
= 8929 241
= 8928 1
+ 8900 51
+ 51 8932
= 8933 241
= 8932 1
+ 8899 51
+ 51 8936
= 8937 241
= 8936 1
+ 8898 51
+ 51 8940
= 8941 241
= 8940 1
+ 8897 51
+ 51 8944
= 8945 241
= 8944 1
+ 8896 51
+ 51 8948
= 8949 241
= 8948 1
+ 8895 51
+ 51 8952
= 8953 241
= 8952 1
+ 8894 51
+ 51 8956
= 8957 241
= 8956 1
+ 8893 51
+ 51 8960
= 8961 241
= 8960 1
+ 8892 51
+ 51 8964
= 8965 241
= 8964 1
+ 8891 51
+ 51 8968
= 8969 241
= 8968 1
+ 8890 51
+ 51 8972
= 8973 241
= 8972 1
+ 8889 51
+ 51 8976
= 8977 241
= 8976 1
+ 8888 51
+ 51 8980
= 8981 241
= 8980 1
+ 8887 51
+ 51 8984
= 8985 241
= 8984 1
+ 8886 51
+ 51 8988
= 8989 241
= 8988 1
+ 8885 51
+ 51 8992
= 8993 241
= 8992 1
+ 8884 51
+ 51 8996
= 8997 241
= 8996 1
+ 8883 51
+ 51 9000
= 9001 241
= 9000 1
+ 8882 51
+ 51 9004
= 9005 241
= 9004 1
+ 8881 51
+ 51 9008
= 9009 241
= 9008 1
+ 8880 51
+ 51 9012
= 9013 241
= 9012 1
+ 8879 51
+ 51 9016
= 9017 241
= 9016 1
+ 8878 51
+ 51 9020
= 9021 241
= 9020 1
+ 8877 51
+ 51 9024
= 9025 241
= 9024 1
+ 8876 51
+ 51 9028
= 9029 241
= 9028 1
+ 8875 51
+ 51 9032
= 9033 241
= 9032 1
+ 8874 51
+ 51 9036
= 9037 241
= 9036 1
+ 8873 51
+ 51 9040
= 9041 241
= 9040 1
+ 8872 51
+ 51 9044
= 9045 241
= 9044 1
+ 8871 51
+ 51 9048
= 9049 241
= 9048 1
+ 8870 51
+ 51 9052
= 9053 241
= 9052 1
+ 8869 51
+ 51 9056
= 9057 241
= 9056 1
+ 8868 51
+ 51 9060
= 9061 241
= 9060 1
+ 8867 51
+ 51 9064
= 9065 241
= 9064 1
+ 4804 51
+ 51 9068
= 9069 241
= 9068 1
+ 51 4807
= 9072 241
refl 9072
law 9074
subst 9073 4807 4804 4883 9075
+ 4804 1
+ 51 4878
= 9077 9078
spec 4835 4803 4836
spec 9079 51 9080
subst 9071 9072 8867 9076 9081
refl 9069
law 9083
subst 9070 9068 8867 9082 9084
+ 8867 1
+ 51 9077
= 9086 9087
spec 4835 4804 4836
spec 9088 51 9089
subst 9067 9069 8868 9085 9090
refl 9065
law 9092
subst 9066 9064 8868 9091 9093
+ 8868 1
+ 51 9086
= 9095 9096
spec 4835 8867 4836
spec 9097 51 9098
subst 9063 9065 8869 9094 9099
refl 9061
law 9101
subst 9062 9060 8869 9100 9102
+ 8869 1
+ 51 9095
= 9104 9105
spec 4835 8868 4836
spec 9106 51 9107
subst 9059 9061 8870 9103 9108
refl 9057
law 9110
subst 9058 9056 8870 9109 9111
+ 8870 1
+ 51 9104
= 9113 9114
spec 4835 8869 4836
spec 9115 51 9116
subst 9055 9057 8871 9112 9117
refl 9053
law 9119
subst 9054 9052 8871 9118 9120
+ 8871 1
+ 51 9113
= 9122 9123
spec 4835 8870 4836
spec 9124 51 9125
subst 9051 9053 8872 9121 9126
refl 9049
law 9128
subst 9050 9048 8872 9127 9129
+ 8872 1
+ 51 9122
= 9131 9132
spec 4835 8871 4836
spec 9133 51 9134
subst 9047 9049 8873 9130 9135
refl 9045
law 9137
subst 9046 9044 8873 9136 9138
+ 8873 1
+ 51 9131
= 9140 9141
spec 4835 8872 4836
spec 9142 51 9143
subst 9043 9045 8874 9139 9144
refl 9041
law 9146
subst 9042 9040 8874 9145 9147
+ 8874 1
+ 51 9140
= 9149 9150
spec 4835 8873 4836
spec 9151 51 9152
subst 9039 9041 8875 9148 9153
refl 9037
law 9155
subst 9038 9036 8875 9154 9156
+ 8875 1
+ 51 9149
= 9158 9159
spec 4835 8874 4836
spec 9160 51 9161
subst 9035 9037 8876 9157 9162
refl 9033
law 9164
subst 9034 9032 8876 9163 9165
+ 8876 1
+ 51 9158
= 9167 9168
spec 4835 8875 4836
spec 9169 51 9170
subst 9031 9033 8877 9166 9171
refl 9029
law 9173
subst 9030 9028 8877 9172 9174
+ 8877 1
+ 51 9167
= 9176 9177
spec 4835 8876 4836
spec 9178 51 9179
subst 9027 9029 8878 9175 9180
refl 9025
law 9182
subst 9026 9024 8878 9181 9183
+ 8878 1
+ 51 9176
= 9185 9186
spec 4835 8877 4836
spec 9187 51 9188
subst 9023 9025 8879 9184 9189
refl 9021
law 9191
subst 9022 9020 8879 9190 9192
+ 8879 1
+ 51 9185
= 9194 9195
spec 4835 8878 4836
spec 9196 51 9197
subst 9019 9021 8880 9193 9198
refl 9017
law 9200
subst 9018 9016 8880 9199 9201
+ 8880 1
+ 51 9194
= 9203 9204
spec 4835 8879 4836
spec 9205 51 9206
subst 9015 9017 8881 9202 9207
refl 9013
law 9209
subst 9014 9012 8881 9208 9210
+ 8881 1
+ 51 9203
= 9212 9213
spec 4835 8880 4836
spec 9214 51 9215
subst 9011 9013 8882 9211 9216
refl 9009
law 9218
subst 9010 9008 8882 9217 9219
+ 8882 1
+ 51 9212
= 9221 9222
spec 4835 8881 4836
spec 9223 51 9224
subst 9007 9009 8883 9220 9225
refl 9005
law 9227
subst 9006 9004 8883 9226 9228
+ 8883 1
+ 51 9221
= 9230 9231
spec 4835 8882 4836
spec 9232 51 9233
subst 9003 9005 8884 9229 9234
refl 9001
law 9236
subst 9002 9000 8884 9235 9237
+ 8884 1
+ 51 9230
= 9239 9240
spec 4835 8883 4836
spec 9241 51 9242
subst 8999 9001 8885 9238 9243
refl 8997
law 9245
subst 8998 8996 8885 9244 9246
+ 8885 1
+ 51 9239
= 9248 9249
spec 4835 8884 4836
spec 9250 51 9251
subst 8995 8997 8886 9247 9252
refl 8993
law 9254
subst 8994 8992 8886 9253 9255
+ 8886 1
+ 51 9248
= 9257 9258
spec 4835 8885 4836
spec 9259 51 9260
subst 8991 8993 8887 9256 9261
refl 8989
law 9263
subst 8990 8988 8887 9262 9264
+ 8887 1
+ 51 9257
= 9266 9267
spec 4835 8886 4836
spec 9268 51 9269
subst 8987 8989 8888 9265 9270
refl 8985
law 9272
subst 8986 8984 8888 9271 9273
+ 8888 1
+ 51 9266
= 9275 9276
spec 4835 8887 4836
spec 9277 51 9278
subst 8983 8985 8889 9274 9279
refl 8981
law 9281
subst 8982 8980 8889 9280 9282
+ 8889 1
+ 51 9275
= 9284 9285
spec 4835 8888 4836
spec 9286 51 9287
subst 8979 8981 8890 9283 9288
refl 8977
law 9290
subst 8978 8976 8890 9289 9291
+ 8890 1
+ 51 9284
= 9293 9294
spec 4835 8889 4836
spec 9295 51 9296
subst 8975 8977 8891 9292 9297
refl 8973
law 9299
subst 8974 8972 8891 9298 9300
+ 8891 1
+ 51 9293
= 9302 9303
spec 4835 8890 4836
spec 9304 51 9305
subst 8971 8973 8892 9301 9306
refl 8969
law 9308
subst 8970 8968 8892 9307 9309
+ 8892 1
+ 51 9302
= 9311 9312
spec 4835 8891 4836
spec 9313 51 9314
subst 8967 8969 8893 9310 9315
refl 8965
law 9317
subst 8966 8964 8893 9316 9318
+ 8893 1
+ 51 9311
= 9320 9321
spec 4835 8892 4836
spec 9322 51 9323
subst 8963 8965 8894 9319 9324
refl 8961
law 9326
subst 8962 8960 8894 9325 9327
+ 8894 1
+ 51 9320
= 9329 9330
spec 4835 8893 4836
spec 9331 51 9332
subst 8959 8961 8895 9328 9333
refl 8957
law 9335
subst 8958 8956 8895 9334 9336
+ 8895 1
+ 51 9329
= 9338 9339
spec 4835 8894 4836
spec 9340 51 9341
subst 8955 8957 8896 9337 9342
refl 8953
law 9344
subst 8954 8952 8896 9343 9345
+ 8896 1
+ 51 9338
= 9347 9348
spec 4835 8895 4836
spec 9349 51 9350
subst 8951 8953 8897 9346 9351
refl 8949
law 9353
subst 8950 8948 8897 9352 9354
+ 8897 1
+ 51 9347
= 9356 9357
spec 4835 8896 4836
spec 9358 51 9359
subst 8947 8949 8898 9355 9360
refl 8945
law 9362
subst 8946 8944 8898 9361 9363
+ 8898 1
+ 51 9356
= 9365 9366
spec 4835 8897 4836
spec 9367 51 9368
subst 8943 8945 8899 9364 9369
refl 8941
law 9371
subst 8942 8940 8899 9370 9372
+ 8899 1
+ 51 9365
= 9374 9375
spec 4835 8898 4836
spec 9376 51 9377
subst 8939 8941 8900 9373 9378
refl 8937
law 9380
subst 8938 8936 8900 9379 9381
+ 8900 1
+ 51 9374
= 9383 9384
spec 4835 8899 4836
spec 9385 51 9386
subst 8935 8937 8901 9382 9387
refl 8933
law 9389
subst 8934 8932 8901 9388 9390
+ 8901 1
+ 51 9383
= 9392 9393
spec 4835 8900 4836
spec 9394 51 9395
subst 8931 8933 8902 9391 9396
refl 8929
law 9398
subst 8930 8928 8902 9397 9399
+ 8902 1
+ 51 9392
= 9401 9402
spec 4835 8901 4836
spec 9403 51 9404
subst 8927 8929 8903 9400 9405
refl 8925
law 9407
subst 8926 8924 8903 9406 9408
+ 8903 1
+ 51 9401
= 9410 9411
spec 4835 8902 4836
spec 9412 51 9413
subst 8923 8925 8904 9409 9414
refl 8921
law 9416
subst 8922 8920 8904 9415 9417
+ 8904 1
+ 51 9410
= 9419 9420
spec 4835 8903 4836
spec 9421 51 9422
subst 8919 8921 8905 9418 9423
refl 8917
law 9425
subst 8918 8916 8905 9424 9426
+ 8905 1
+ 51 9419
= 9428 9429
spec 4835 8904 4836
spec 9430 51 9431
subst 8915 8917 8906 9427 9432
refl 8913
law 9434
subst 8914 8912 8906 9433 9435
+ 8906 1
+ 51 9428
= 9437 9438
spec 4835 8905 4836
spec 9439 51 9440
subst 8911 8913 8907 9436 9441
s 8906
= 1 8910
+ 8906 0
s 9445
= 9446 203
add0 8906
law 9448
refl 9446
law 9450
subst 9447 9445 8906 9449 9451
addS 8906 0
law 9453
subst 8911 9446 9443 9452 9454
refl 8910
law 9456
subst 9444 8910 9443 9455 9457
= 8811 203
= 8810 1
s 8905
= 1 8912
+ 8905 0
s 9463
= 9464 203
add0 8905
law 9466
refl 9464
law 9468
subst 9465 9463 8905 9467 9469
addS 8905 0
law 9471
subst 8915 9464 9461 9470 9472
refl 8912
law 9474
subst 9462 8912 9461 9473 9475
= 8810 203
= 8809 1
s 8904
= 1 8916
+ 8904 0
s 9481
= 9482 203
add0 8904
law 9484
refl 9482
law 9486
subst 9483 9481 8904 9485 9487
addS 8904 0
law 9489
subst 8919 9482 9479 9488 9490
refl 8916
law 9492
subst 9480 8916 9479 9491 9493
= 8809 203
= 8808 1
s 8903
= 1 8920
+ 8903 0
s 9499
= 9500 203
add0 8903
law 9502
refl 9500
law 9504
subst 9501 9499 8903 9503 9505
addS 8903 0
law 9507
subst 8923 9500 9497 9506 9508
refl 8920
law 9510
subst 9498 8920 9497 9509 9511
= 8808 203
= 8807 1
s 8902
= 1 8924
+ 8902 0
s 9517
= 9518 203
add0 8902
law 9520
refl 9518
law 9522
subst 9519 9517 8902 9521 9523
addS 8902 0
law 9525
subst 8927 9518 9515 9524 9526
refl 8924
law 9528
subst 9516 8924 9515 9527 9529
= 8807 203
= 8806 1
s 8901
= 1 8928
+ 8901 0
s 9535
= 9536 203
add0 8901
law 9538
refl 9536
law 9540
subst 9537 9535 8901 9539 9541
addS 8901 0
law 9543
subst 8931 9536 9533 9542 9544
refl 8928
law 9546
subst 9534 8928 9533 9545 9547
= 8806 203
= 8805 1
s 8900
= 1 8932
+ 8900 0
s 9553
= 9554 203
add0 8900
law 9556
refl 9554
law 9558
subst 9555 9553 8900 9557 9559
addS 8900 0
law 9561
subst 8935 9554 9551 9560 9562
refl 8932
law 9564
subst 9552 8932 9551 9563 9565
= 8805 203
= 8804 1
s 8899
= 1 8936
+ 8899 0
s 9571
= 9572 203
add0 8899
law 9574
refl 9572
law 9576
subst 9573 9571 8899 9575 9577
addS 8899 0
law 9579
subst 8939 9572 9569 9578 9580
refl 8936
law 9582
subst 9570 8936 9569 9581 9583
= 8804 203
= 8803 1
s 8898
= 1 8940
+ 8898 0
s 9589
= 9590 203
add0 8898
law 9592
refl 9590
law 9594
subst 9591 9589 8898 9593 9595
addS 8898 0
law 9597
subst 8943 9590 9587 9596 9598
refl 8940
law 9600
subst 9588 8940 9587 9599 9601
= 8803 203
= 8802 1
s 8897
= 1 8944
+ 8897 0
s 9607
= 9608 203
add0 8897
law 9610
refl 9608
law 9612
subst 9609 9607 8897 9611 9613
addS 8897 0
law 9615
subst 8947 9608 9605 9614 9616
refl 8944
law 9618
subst 9606 8944 9605 9617 9619
= 8802 203
= 8801 1
s 8896
= 1 8948
+ 8896 0
s 9625
= 9626 203
add0 8896
law 9628
refl 9626
law 9630
subst 9627 9625 8896 9629 9631
addS 8896 0
law 9633
subst 8951 9626 9623 9632 9634
refl 8948
law 9636
subst 9624 8948 9623 9635 9637
= 8801 203
= 8800 1
s 8895
= 1 8952
+ 8895 0
s 9643
= 9644 203
add0 8895
law 9646
refl 9644
law 9648
subst 9645 9643 8895 9647 9649
addS 8895 0
law 9651
subst 8955 9644 9641 9650 9652
refl 8952
law 9654
subst 9642 8952 9641 9653 9655
= 8800 203
= 8799 1
s 8894
= 1 8956
+ 8894 0
s 9661
= 9662 203
add0 8894
law 9664
refl 9662
law 9666
subst 9663 9661 8894 9665 9667
addS 8894 0
law 9669
subst 8959 9662 9659 9668 9670
refl 8956
law 9672
subst 9660 8956 9659 9671 9673
= 8799 203
= 8798 1
s 8893
= 1 8960
+ 8893 0
s 9679
= 9680 203
add0 8893
law 9682
refl 9680
law 9684
subst 9681 9679 8893 9683 9685
addS 8893 0
law 9687
subst 8963 9680 9677 9686 9688
refl 8960
law 9690
subst 9678 8960 9677 9689 9691
= 8798 203
= 8797 1
s 8892
= 1 8964
+ 8892 0
s 9697
= 9698 203
add0 8892
law 9700
refl 9698
law 9702
subst 9699 9697 8892 9701 9703
addS 8892 0
law 9705
subst 8967 9698 9695 9704 9706
refl 8964
law 9708
subst 9696 8964 9695 9707 9709
= 8797 203
= 8796 1
s 8891
= 1 8968
+ 8891 0
s 9715
= 9716 203
add0 8891
law 9718
refl 9716
law 9720
subst 9717 9715 8891 9719 9721
addS 8891 0
law 9723
subst 8971 9716 9713 9722 9724
refl 8968
law 9726
subst 9714 8968 9713 9725 9727
= 8796 203
= 8795 1
s 8890
= 1 8972
+ 8890 0
s 9733
= 9734 203
add0 8890
law 9736
refl 9734
law 9738
subst 9735 9733 8890 9737 9739
addS 8890 0
law 9741
subst 8975 9734 9731 9740 9742
refl 8972
law 9744
subst 9732 8972 9731 9743 9745
= 8795 203
= 8794 1
s 8889
= 1 8976
+ 8889 0
s 9751
= 9752 203
add0 8889
law 9754
refl 9752
law 9756
subst 9753 9751 8889 9755 9757
addS 8889 0
law 9759
subst 8979 9752 9749 9758 9760
refl 8976
law 9762
subst 9750 8976 9749 9761 9763
= 8794 203
= 8793 1
s 8888
= 1 8980
+ 8888 0
s 9769
= 9770 203
add0 8888
law 9772
refl 9770
law 9774
subst 9771 9769 8888 9773 9775
addS 8888 0
law 9777
subst 8983 9770 9767 9776 9778
refl 8980
law 9780
subst 9768 8980 9767 9779 9781
= 8793 203
= 8792 1
s 8887
= 1 8984
+ 8887 0
s 9787
= 9788 203
add0 8887
law 9790
refl 9788
law 9792
subst 9789 9787 8887 9791 9793
addS 8887 0
law 9795
subst 8987 9788 9785 9794 9796
refl 8984
law 9798
subst 9786 8984 9785 9797 9799
= 8792 203
= 8791 1
s 8886
= 1 8988
+ 8886 0
s 9805
= 9806 203
add0 8886
law 9808
refl 9806
law 9810
subst 9807 9805 8886 9809 9811
addS 8886 0
law 9813
subst 8991 9806 9803 9812 9814
refl 8988
law 9816
subst 9804 8988 9803 9815 9817
= 8791 203
= 8790 1
s 8885
= 1 8992
+ 8885 0
s 9823
= 9824 203
add0 8885
law 9826
refl 9824
law 9828
subst 9825 9823 8885 9827 9829
addS 8885 0
law 9831
subst 8995 9824 9821 9830 9832
refl 8992
law 9834
subst 9822 8992 9821 9833 9835
= 8790 203
= 8789 1
s 8884
= 1 8996
+ 8884 0
s 9841
= 9842 203
add0 8884
law 9844
refl 9842
law 9846
subst 9843 9841 8884 9845 9847
addS 8884 0
law 9849
subst 8999 9842 9839 9848 9850
refl 8996
law 9852
subst 9840 8996 9839 9851 9853
= 8789 203
= 8788 1
s 8883
= 1 9000
+ 8883 0
s 9859
= 9860 203
add0 8883
law 9862
refl 9860
law 9864
subst 9861 9859 8883 9863 9865
addS 8883 0
law 9867
subst 9003 9860 9857 9866 9868
refl 9000
law 9870
subst 9858 9000 9857 9869 9871
= 8788 203
= 8787 1
s 8882
= 1 9004
+ 8882 0
s 9877
= 9878 203
add0 8882
law 9880
refl 9878
law 9882
subst 9879 9877 8882 9881 9883
addS 8882 0
law 9885
subst 9007 9878 9875 9884 9886
refl 9004
law 9888
subst 9876 9004 9875 9887 9889
= 8787 203
= 8786 1
s 8881
= 1 9008
+ 8881 0
s 9895
= 9896 203
add0 8881
law 9898
refl 9896
law 9900
subst 9897 9895 8881 9899 9901
addS 8881 0
law 9903
subst 9011 9896 9893 9902 9904
refl 9008
law 9906
subst 9894 9008 9893 9905 9907
= 8786 203
= 8785 1
s 8880
= 1 9012
+ 8880 0
s 9913
= 9914 203
add0 8880
law 9916
refl 9914
law 9918
subst 9915 9913 8880 9917 9919
addS 8880 0
law 9921
subst 9015 9914 9911 9920 9922
refl 9012
law 9924
subst 9912 9012 9911 9923 9925
= 8785 203
= 8784 1
s 8879
= 1 9016
+ 8879 0
s 9931
= 9932 203
add0 8879
law 9934
refl 9932
law 9936
subst 9933 9931 8879 9935 9937
addS 8879 0
law 9939
subst 9019 9932 9929 9938 9940
refl 9016
law 9942
subst 9930 9016 9929 9941 9943
= 8784 203
= 8783 1
s 8878
= 1 9020
+ 8878 0
s 9949
= 9950 203
add0 8878
law 9952
refl 9950
law 9954
subst 9951 9949 8878 9953 9955
addS 8878 0
law 9957
subst 9023 9950 9947 9956 9958
refl 9020
law 9960
subst 9948 9020 9947 9959 9961
= 8783 203
= 8782 1
s 8877
= 1 9024
+ 8877 0
s 9967
= 9968 203
add0 8877
law 9970
refl 9968
law 9972
subst 9969 9967 8877 9971 9973
addS 8877 0
law 9975
subst 9027 9968 9965 9974 9976
refl 9024
law 9978
subst 9966 9024 9965 9977 9979
= 8782 203
= 8781 1
s 8876
= 1 9028
+ 8876 0
s 9985
= 9986 203
add0 8876
law 9988
refl 9986
law 9990
subst 9987 9985 8876 9989 9991
addS 8876 0
law 9993
subst 9031 9986 9983 9992 9994
refl 9028
law 9996
subst 9984 9028 9983 9995 9997
= 8781 203
= 8780 1
s 8875
= 1 9032
+ 8875 0
s 10003
= 10004 203
add0 8875
law 10006
refl 10004
law 10008
subst 10005 10003 8875 10007 10009
addS 8875 0
law 10011
subst 9035 10004 10001 10010 10012
refl 9032
law 10014
subst 10002 9032 10001 10013 10015
= 8780 203
= 8779 1
s 8874
= 1 9036
+ 8874 0
s 10021
= 10022 203
add0 8874
law 10024
refl 10022
law 10026
subst 10023 10021 8874 10025 10027
addS 8874 0
law 10029
subst 9039 10022 10019 10028 10030
refl 9036
law 10032
subst 10020 9036 10019 10031 10033
= 8779 203
= 8778 1
s 8873
= 1 9040
+ 8873 0
s 10039
= 10040 203
add0 8873
law 10042
refl 10040
law 10044
subst 10041 10039 8873 10043 10045
addS 8873 0
law 10047
subst 9043 10040 10037 10046 10048
refl 9040
law 10050
subst 10038 9040 10037 10049 10051
= 8778 203
= 8777 1
s 8872
= 1 9044
+ 8872 0
s 10057
= 10058 203
add0 8872
law 10060
refl 10058
law 10062
subst 10059 10057 8872 10061 10063
addS 8872 0
law 10065
subst 9047 10058 10055 10064 10066
refl 9044
law 10068
subst 10056 9044 10055 10067 10069
= 8777 203
= 8776 1
s 8871
= 1 9048
+ 8871 0
s 10075
= 10076 203
add0 8871
law 10078
refl 10076
law 10080
subst 10077 10075 8871 10079 10081
addS 8871 0
law 10083
subst 9051 10076 10073 10082 10084
refl 9048
law 10086
subst 10074 9048 10073 10085 10087
= 8776 203
= 8775 1
s 8870
= 1 9052
+ 8870 0
s 10093
= 10094 203
add0 8870
law 10096
refl 10094
law 10098
subst 10095 10093 8870 10097 10099
addS 8870 0
law 10101
subst 9055 10094 10091 10100 10102
refl 9052
law 10104
subst 10092 9052 10091 10103 10105
= 8775 203
= 8774 1
s 8869
= 1 9056
+ 8869 0
s 10111
= 10112 203
add0 8869
law 10114
refl 10112
law 10116
subst 10113 10111 8869 10115 10117
addS 8869 0
law 10119
subst 9059 10112 10109 10118 10120
refl 9056
law 10122
subst 10110 9056 10109 10121 10123
= 8774 203
= 8773 1
s 8868
= 1 9060
+ 8868 0
s 10129
= 10130 203
add0 8868
law 10132
refl 10130
law 10134
subst 10131 10129 8868 10133 10135
addS 8868 0
law 10137
subst 9063 10130 10127 10136 10138
refl 9060
law 10140
subst 10128 9060 10127 10139 10141
= 8773 203
= 8772 1
s 8867
= 1 9064
+ 8867 0
s 10147
= 10148 203
add0 8867
law 10150
refl 10148
law 10152
subst 10149 10147 8867 10151 10153
addS 8867 0
law 10155
subst 9067 10148 10145 10154 10156
refl 9064
law 10158
subst 10146 9064 10145 10157 10159
= 8772 203
= 8771 1
s 4804
= 1 9068
+ 4804 0
s 10165
= 10166 203
add0 4804
law 10168
refl 10166
law 10170
subst 10167 10165 4804 10169 10171
addS 4804 0
law 10173
subst 9071 10166 10163 10172 10174
refl 9068
law 10176
subst 10164 9068 10163 10175 10177
= 8771 203
refl 8771
law 10180
subst 10179 1871 4804 5034 10181
subst 10162 10163 9068 10178 10182
subst 10162 9068 8867 9082 10183
refl 8772
law 10185
subst 10161 8771 8867 10184 10186
subst 10144 10145 9064 10160 10187
subst 10144 9064 8868 9091 10188
refl 8773
law 10190
subst 10143 8772 8868 10189 10191
subst 10126 10127 9060 10142 10192
subst 10126 9060 8869 9100 10193
refl 8774
law 10195
subst 10125 8773 8869 10194 10196
subst 10108 10109 9056 10124 10197
subst 10108 9056 8870 9109 10198
refl 8775
law 10200
subst 10107 8774 8870 10199 10201
subst 10090 10091 9052 10106 10202
subst 10090 9052 8871 9118 10203
refl 8776
law 10205
subst 10089 8775 8871 10204 10206
subst 10072 10073 9048 10088 10207
subst 10072 9048 8872 9127 10208
refl 8777
law 10210
subst 10071 8776 8872 10209 10211
subst 10054 10055 9044 10070 10212
subst 10054 9044 8873 9136 10213
refl 8778
law 10215
subst 10053 8777 8873 10214 10216
subst 10036 10037 9040 10052 10217
subst 10036 9040 8874 9145 10218
refl 8779
law 10220
subst 10035 8778 8874 10219 10221
subst 10018 10019 9036 10034 10222
subst 10018 9036 8875 9154 10223
refl 8780
law 10225
subst 10017 8779 8875 10224 10226
subst 10000 10001 9032 10016 10227
subst 10000 9032 8876 9163 10228
refl 8781
law 10230
subst 9999 8780 8876 10229 10231
subst 9982 9983 9028 9998 10232
subst 9982 9028 8877 9172 10233
refl 8782
law 10235
subst 9981 8781 8877 10234 10236
subst 9964 9965 9024 9980 10237
subst 9964 9024 8878 9181 10238
refl 8783
law 10240
subst 9963 8782 8878 10239 10241
subst 9946 9947 9020 9962 10242
subst 9946 9020 8879 9190 10243
refl 8784
law 10245
subst 9945 8783 8879 10244 10246
subst 9928 9929 9016 9944 10247
subst 9928 9016 8880 9199 10248
refl 8785
law 10250
subst 9927 8784 8880 10249 10251
subst 9910 9911 9012 9926 10252
subst 9910 9012 8881 9208 10253
refl 8786
law 10255
subst 9909 8785 8881 10254 10256
subst 9892 9893 9008 9908 10257
subst 9892 9008 8882 9217 10258
refl 8787
law 10260
subst 9891 8786 8882 10259 10261
subst 9874 9875 9004 9890 10262
subst 9874 9004 8883 9226 10263
refl 8788
law 10265
subst 9873 8787 8883 10264 10266
subst 9856 9857 9000 9872 10267
subst 9856 9000 8884 9235 10268
refl 8789
law 10270
subst 9855 8788 8884 10269 10271
subst 9838 9839 8996 9854 10272
subst 9838 8996 8885 9244 10273
refl 8790
law 10275
subst 9837 8789 8885 10274 10276
subst 9820 9821 8992 9836 10277
subst 9820 8992 8886 9253 10278
refl 8791
law 10280
subst 9819 8790 8886 10279 10281
subst 9802 9803 8988 9818 10282
subst 9802 8988 8887 9262 10283
refl 8792
law 10285
subst 9801 8791 8887 10284 10286
subst 9784 9785 8984 9800 10287
subst 9784 8984 8888 9271 10288
refl 8793
law 10290
subst 9783 8792 8888 10289 10291
subst 9766 9767 8980 9782 10292
subst 9766 8980 8889 9280 10293
refl 8794
law 10295
subst 9765 8793 8889 10294 10296
subst 9748 9749 8976 9764 10297
subst 9748 8976 8890 9289 10298
refl 8795
law 10300
subst 9747 8794 8890 10299 10301
subst 9730 9731 8972 9746 10302
subst 9730 8972 8891 9298 10303
refl 8796
law 10305
subst 9729 8795 8891 10304 10306
subst 9712 9713 8968 9728 10307
subst 9712 8968 8892 9307 10308
refl 8797
law 10310
subst 9711 8796 8892 10309 10311
subst 9694 9695 8964 9710 10312
subst 9694 8964 8893 9316 10313
refl 8798
law 10315
subst 9693 8797 8893 10314 10316
subst 9676 9677 8960 9692 10317
subst 9676 8960 8894 9325 10318
refl 8799
law 10320
subst 9675 8798 8894 10319 10321
subst 9658 9659 8956 9674 10322
subst 9658 8956 8895 9334 10323
refl 8800
law 10325
subst 9657 8799 8895 10324 10326
subst 9640 9641 8952 9656 10327
subst 9640 8952 8896 9343 10328
refl 8801
law 10330
subst 9639 8800 8896 10329 10331
subst 9622 9623 8948 9638 10332
subst 9622 8948 8897 9352 10333
refl 8802
law 10335
subst 9621 8801 8897 10334 10336
subst 9604 9605 8944 9620 10337
subst 9604 8944 8898 9361 10338
refl 8803
law 10340
subst 9603 8802 8898 10339 10341
subst 9586 9587 8940 9602 10342
subst 9586 8940 8899 9370 10343
refl 8804
law 10345
subst 9585 8803 8899 10344 10346
subst 9568 9569 8936 9584 10347
subst 9568 8936 8900 9379 10348
refl 8805
law 10350
subst 9567 8804 8900 10349 10351
subst 9550 9551 8932 9566 10352
subst 9550 8932 8901 9388 10353
refl 8806
law 10355
subst 9549 8805 8901 10354 10356
subst 9532 9533 8928 9548 10357
subst 9532 8928 8902 9397 10358
refl 8807
law 10360
subst 9531 8806 8902 10359 10361
subst 9514 9515 8924 9530 10362
subst 9514 8924 8903 9406 10363
refl 8808
law 10365
subst 9513 8807 8903 10364 10366
subst 9496 9497 8920 9512 10367
subst 9496 8920 8904 9415 10368
refl 8809
law 10370
subst 9495 8808 8904 10369 10371
subst 9478 9479 8916 9494 10372
subst 9478 8916 8905 9424 10373
refl 8810
law 10375
subst 9477 8809 8905 10374 10376
subst 9460 9461 8912 9476 10377
subst 9460 8912 8906 9433 10378
refl 8811
law 10380
subst 9459 8810 8906 10379 10381
subst 8909 9443 8910 9458 10382
subst 8909 8910 8907 9442 10383
subst 8908 8811 8907 10384 10381
* 4803 4803
= 10386 1
+ 4803 8900
= 10388 1
+ 4802 8900
+ 51 10390
= 10391 241
= 10390 1
+ 4801 8900
+ 51 10394
= 10395 241
= 10394 1
+ 4800 8900
+ 51 10398
= 10399 241
= 10398 1
+ 4799 8900
+ 51 10402
= 10403 241
= 10402 1
+ 4798 8900
+ 51 10406
= 10407 241
spec 4830 8900 4837
refl 10407
law 10410
subst 10408 10406 8902 10409 10411
spec 4844 8900 4845
subst 10405 10407 8903 10412 10413
refl 10403
law 10415
subst 10404 10402 8903 10414 10416
spec 4853 8900 4854
subst 10401 10403 8904 10417 10418
refl 10399
law 10420
subst 10400 10398 8904 10419 10421
spec 4862 8900 4863
subst 10397 10399 8905 10422 10423
refl 10395
law 10425
subst 10396 10394 8905 10424 10426
spec 4871 8900 4872
subst 10393 10395 8906 10427 10428
refl 10391
law 10430
subst 10392 10390 8906 10429 10431
spec 4880 8900 4881
subst 10389 10391 8907 10432 10433
* 51 4803
* 4802 4803
+ 10435 10436
= 10437 1
+ 4803 10436
= 10439 4878
= 10436 1
+ 4803 8893
= 10442 1
+ 4802 8893
+ 51 10444
= 10445 241
= 10444 1
+ 4801 8893
+ 51 10448
= 10449 241
= 10448 1
+ 4800 8893
+ 51 10452
= 10453 241
= 10452 1
+ 4799 8893
+ 51 10456
= 10457 241
= 10456 1
+ 4798 8893
+ 51 10460
= 10461 241
spec 4830 8893 4837
refl 10461
law 10464
subst 10462 10460 8895 10463 10465
spec 4844 8893 4845
subst 10459 10461 8896 10466 10467
refl 10457
law 10469
subst 10458 10456 8896 10468 10470
spec 4853 8893 4854
subst 10455 10457 8897 10471 10472
refl 10453
law 10474
subst 10454 10452 8897 10473 10475
spec 4862 8893 4863
subst 10451 10453 8898 10476 10477
refl 10449
law 10479
subst 10450 10448 8898 10478 10480
spec 4871 8893 4872
subst 10447 10449 8899 10481 10482
refl 10445
law 10484
subst 10446 10444 8899 10483 10485
spec 4880 8893 4881
subst 10443 10445 8900 10486 10487
* 4801 4803
+ 10435 10489
= 10490 1
+ 4803 10489
= 10492 4878
= 10489 1
+ 4803 8886
= 10495 1
+ 4802 8886
+ 51 10497
= 10498 241
= 10497 1
+ 4801 8886
+ 51 10501
= 10502 241
= 10501 1
+ 4800 8886
+ 51 10505
= 10506 241
= 10505 1
+ 4799 8886
+ 51 10509
= 10510 241
= 10509 1
+ 4798 8886
+ 51 10513
= 10514 241
spec 4830 8886 4837
refl 10514
law 10517
subst 10515 10513 8888 10516 10518
spec 4844 8886 4845
subst 10512 10514 8889 10519 10520
refl 10510
law 10522
subst 10511 10509 8889 10521 10523
spec 4853 8886 4854
subst 10508 10510 8890 10524 10525
refl 10506
law 10527
subst 10507 10505 8890 10526 10528
spec 4862 8886 4863
subst 10504 10506 8891 10529 10530
refl 10502
law 10532
subst 10503 10501 8891 10531 10533
spec 4871 8886 4872
subst 10500 10502 8892 10534 10535
refl 10498
law 10537
subst 10499 10497 8892 10536 10538
spec 4880 8886 4881
subst 10496 10498 8893 10539 10540
* 4800 4803
+ 10435 10542
= 10543 1
+ 4803 10542
= 10545 4878
= 10542 1
+ 4803 8879
= 10548 1
+ 4802 8879
+ 51 10550
= 10551 241
= 10550 1
+ 4801 8879
+ 51 10554
= 10555 241
= 10554 1
+ 4800 8879
+ 51 10558
= 10559 241
= 10558 1
+ 4799 8879
+ 51 10562
= 10563 241
= 10562 1
+ 4798 8879
+ 51 10566
= 10567 241
spec 4830 8879 4837
refl 10567
law 10570
subst 10568 10566 8881 10569 10571
spec 4844 8879 4845
subst 10565 10567 8882 10572 10573
refl 10563
law 10575
subst 10564 10562 8882 10574 10576
spec 4853 8879 4854
subst 10561 10563 8883 10577 10578
refl 10559
law 10580
subst 10560 10558 8883 10579 10581
spec 4862 8879 4863
subst 10557 10559 8884 10582 10583
refl 10555
law 10585
subst 10556 10554 8884 10584 10586
spec 4871 8879 4872
subst 10553 10555 8885 10587 10588
refl 10551
law 10590
subst 10552 10550 8885 10589 10591
spec 4880 8879 4881
subst 10549 10551 8886 10592 10593
* 4799 4803
+ 10435 10595
= 10596 1
+ 4803 10595
= 10598 4878
= 10595 1
+ 4803 8872
= 10601 1
+ 4802 8872
+ 51 10603
= 10604 241
= 10603 1
+ 4801 8872
+ 51 10607
= 10608 241
= 10607 1
+ 4800 8872
+ 51 10611
= 10612 241
= 10611 1
+ 4799 8872
+ 51 10615
= 10616 241
= 10615 1
+ 4798 8872
+ 51 10619
= 10620 241
spec 4830 8872 4837
refl 10620
law 10623
subst 10621 10619 8874 10622 10624
spec 4844 8872 4845
subst 10618 10620 8875 10625 10626
refl 10616
law 10628
subst 10617 10615 8875 10627 10629
spec 4853 8872 4854
subst 10614 10616 8876 10630 10631
refl 10612
law 10633
subst 10613 10611 8876 10632 10634
spec 4862 8872 4863
subst 10610 10612 8877 10635 10636
refl 10608
law 10638
subst 10609 10607 8877 10637 10639
spec 4871 8872 4872
subst 10606 10608 8878 10640 10641
refl 10604
law 10643
subst 10605 10603 8878 10642 10644
spec 4880 8872 4881
subst 10602 10604 8879 10645 10646
* 4798 4803
+ 10435 10648
= 10649 1
+ 4803 10648
= 10651 4878
= 10648 1
+ 4803 4803
= 10654 1
+ 4802 4803
+ 51 10656
= 10657 241
= 10656 1
+ 4801 4803
+ 51 10660
= 10661 241
= 10660 1
+ 4800 4803
+ 51 10664
= 10665 241
= 10664 1
+ 4799 4803
+ 51 10668
= 10669 241
= 10668 1
+ 4798 4803
+ 51 10672
= 10673 241
spec 4830 4803 4837
refl 10673
law 10676
subst 10674 10672 8867 10675 10677
spec 4844 4803 4845
subst 10671 10673 8868 10678 10679
refl 10669
law 10681
subst 10670 10668 8868 10680 10682
spec 4853 4803 4854
subst 10667 10669 8869 10683 10684
refl 10665
law 10686
subst 10666 10664 8869 10685 10687
spec 4862 4803 4863
subst 10663 10665 8870 10688 10689
refl 10661
law 10691
subst 10662 10660 8870 10690 10692
spec 4871 4803 4872
subst 10659 10661 8871 10693 10694
refl 10657
law 10696
subst 10658 10656 8871 10695 10697
spec 4880 4803 4881
subst 10655 10657 8872 10698 10699
+ 10435 10435
= 10701 1
+ 4803 10435
= 10703 4878
= 10435 1
* 51 4802
+ 1639 10706
= 10707 1
+ 51 10706
= 10709 241
= 10706 1
* 51 4801
+ 1639 10712
= 10713 1
+ 51 10712
= 10715 241
= 10712 1
* 51 4800
+ 1639 10718
= 10719 1
+ 51 10718
= 10721 241
= 10718 1
* 51 4799
+ 1639 10724
= 10725 1
+ 51 10724
= 10727 241
= 10724 1
+ 1639 8491
= 10730 1
+ 51 8491
= 10732 241
refl 10732
law 10734
subst 10733 8491 4798 8521 10735
= 10730 8525
refl 10730
law 10738
subst 10737 1639 51 8501 10739
subst 10731 10732 4799 10736 10740
spec 8513 4798 8519
subst 10729 10730 4799 10741 10742
refl 10727
law 10744
subst 10728 10724 4799 10743 10745
+ 1 10724
= 10725 10747
refl 10725
law 10749
subst 10748 1639 51 8501 10750
subst 10726 10727 4800 10746 10751
spec 8513 4799 8519
subst 10723 10725 4800 10752 10753
refl 10721
law 10755
subst 10722 10718 4800 10754 10756
+ 1 10718
= 10719 10758
refl 10719
law 10760
subst 10759 1639 51 8501 10761
subst 10720 10721 4801 10757 10762
spec 8513 4800 8519
subst 10717 10719 4801 10763 10764
refl 10715
law 10766
subst 10716 10712 4801 10765 10767
+ 1 10712
= 10713 10769
refl 10713
law 10771
subst 10770 1639 51 8501 10772
subst 10714 10715 4802 10768 10773
spec 8513 4801 8519
subst 10711 10713 4802 10774 10775
refl 10709
law 10777
subst 10710 10706 4802 10776 10778
+ 1 10706
= 10707 10780
refl 10707
law 10782
subst 10781 1639 51 8501 10783
subst 10708 10709 4803 10779 10784
spec 8513 4802 8519
subst 10705 10707 4803 10785 10786
refl 10703
law 10788
subst 10704 10435 4803 10787 10789
+ 1 10435
= 10701 10791
refl 10701
law 10793
subst 10792 10435 4803 10787 10794
subst 10702 10703 10654 10790 10795
spec 8533 4803 8539
subst 10653 10701 10654 10796 10797
subst 10653 10654 8872 10700 10798
refl 10651
law 10800
subst 10652 10648 8872 10799 10801
+ 1 10648
= 10649 10803
refl 10649
law 10805
subst 10804 10435 4803 10787 10806
subst 10650 10651 10601 10802 10807
spec 8584 4803 8585
subst 10600 10649 10601 10808 10809
subst 10600 10601 8879 10647 10810
refl 10598
law 10812
subst 10599 10595 8879 10811 10813
+ 1 10595
= 10596 10815
refl 10596
law 10817
subst 10816 10435 4803 10787 10818
subst 10597 10598 10548 10814 10819
* 4800 1
+ 55 8582
= 10821 10822
spec 8537 4799 8538
spec 10823 4803 10824
subst 10547 10596 10548 10820 10825
subst 10547 10548 8886 10594 10826
refl 10545
law 10828
subst 10546 10542 8886 10827 10829
+ 1 10542
= 10543 10831
refl 10543
law 10833
subst 10832 10435 4803 10787 10834
subst 10544 10545 10495 10830 10835
* 4801 1
+ 55 10821
= 10837 10838
spec 8537 4800 8538
spec 10839 4803 10840
subst 10494 10543 10495 10836 10841
subst 10494 10495 8893 10541 10842
refl 10492
law 10844
subst 10493 10489 8893 10843 10845
+ 1 10489
= 10490 10847
refl 10490
law 10849
subst 10848 10435 4803 10787 10850
subst 10491 10492 10442 10846 10851
* 4802 1
+ 55 10837
= 10853 10854
spec 8537 4801 8538
spec 10855 4803 10856
subst 10441 10490 10442 10852 10857
subst 10441 10442 8900 10488 10858
refl 10439
law 10860
subst 10440 10436 8900 10859 10861
+ 1 10436
= 10437 10863
refl 10437
law 10865
subst 10864 10435 4803 10787 10866
subst 10438 10439 10388 10862 10867
* 4803 1
+ 55 10853
= 10869 10870
spec 8537 4802 8538
spec 10871 4803 10872
subst 10387 10437 10388 10868 10873
subst 10387 10388 8907 10434 10874
* 4803 1870
= 10876 10869
refl 10876
law 10878
subst 10877 1870 4803 5029 10879
* 1 1870
= 8865 10881
refl 8865
law 10883
subst 10882 1870 4803 5029 10884
subst 8866 10876 10386 10880 10885
subst 8866 10386 8907 10875 10886
subst 8866 8907 8811 10385 10887
+ 8865 1883
= 8652 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
refl 3376
law 10897
+ 657 4763
+ 1870 1883
= 10899 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
+ 664 4763
= 10908 10900
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
+ 835 4763
= 10916 10900
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
= 10908 8662
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
* 1870 17
+ 10931 1883
= 8701 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10930 10939
imp 10923 10940
+ 868 4763
= 10942 10900
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
+ 7563 4763
= 10950 10932
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 8669 10957
imp 10949 10958
all 10959
+ 2951 4763
+ 137 1883
= 10961 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
* 2951 122
+ 10970 4763
+ 156 1883
= 10971 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 8669 10979
imp 10969 10980
all 10981
all 10982
+ 388 4763
= 10984 10962
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
+ 3260 4763
= 10992 10972
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 8669 10999
imp 10991 11000
all 11001
all 11002
all 11003
spec 3275 1871 3969
spec 11004 388 11005
spec 10983 1870 11006
spec 10960 137 11007
spec 10941 1870 11008
+ 1870 4763
+ 664 1883
= 11010 11011
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
= 11010 8662
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
= 8652 10900
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11025 11032
= 8652 8712
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 8669 11040
all 11041
spec 1109 1871 3969
spec 11042 1870 11043
spec 11033 388 11044
= 1870 388
imp 1872 11046
= 1944 657
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 1943 11052
imp 11053 89
imp 1878 11054
imp 11055 89
imp 11047 11056
imp 11057 89
+ 835 1883
= 8652 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 8251 11066
imp 312 7285
= 1273 835
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 532 11073
imp 11074 89
imp 344 11075
imp 11076 89
imp 11068 11077
imp 11078 89
+ 868 433
= 1040 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11079 11087
all 11088
spec 1387 388 3969
spec 11089 1871 11090
spec 11067 1870 11091
mp 11058 11092 3969
mp 11018 11045 11093
mp 10915 11009 11094
+ 657 1883
= 11010 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
spec 11033 137 11044
= 8652 11011
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 8219 11111
imp 312 2338
= 1273 664
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 532 11118
imp 11119 89
imp 344 11120
imp 11121 89
imp 11113 11122
imp 11123 89
+ 835 433
= 1040 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11124 11132
all 11133
spec 1387 137 3969
spec 11134 1871 11135
spec 11112 1870 11136
mp 3651 11137 3969
mp 11103 11104 11138
mp 10907 11095 11139
subst 10896 3376 3376 10898 11140
subst 8708 8865 8811 10888 11141
mp 8827 8864 11142
+ 8811 4734
= 11144 8653
imp 11145 89
all 11146
imp 11147 89
spec 8817 0 3969
* 1871 1869
+ 51 11150
= 11144 11151
spec 11146 1869 3969
= 11144 1
= 1 11151
= 11151 241
= 11150 1
* 4804 4802
= 11158 1
* 4803 4802
+ 10706 11160
= 11161 1
+ 4802 11160
= 11163 4869
= 11160 1
+ 4802 8894
= 11166 1
+ 4801 8894
+ 51 11168
= 11169 241
= 11168 1
+ 4800 8894
+ 51 11172
= 11173 241
= 11172 1
+ 4799 8894
+ 51 11176
= 11177 241
= 11176 1
+ 4798 8894
+ 51 11180
= 11181 241
spec 4830 8894 4837
refl 11181
law 11184
subst 11182 11180 8896 11183 11185
spec 4844 8894 4845
subst 11179 11181 8897 11186 11187
refl 11177
law 11189
subst 11178 11176 8897 11188 11190
spec 4853 8894 4854
subst 11175 11177 8898 11191 11192
refl 11173
law 11194
subst 11174 11172 8898 11193 11195
spec 4862 8894 4863
subst 11171 11173 8899 11196 11197
refl 11169
law 11199
subst 11170 11168 8899 11198 11200
spec 4871 8894 4872
subst 11167 11169 8900 11201 11202
* 4802 4802
+ 10706 11204
= 11205 1
+ 4802 11204
= 11207 4869
= 11204 1
+ 4802 8888
= 11210 1
+ 4801 8888
+ 51 11212
= 11213 241
= 11212 1
+ 4800 8888
+ 51 11216
= 11217 241
= 11216 1
+ 4799 8888
+ 51 11220
= 11221 241
= 11220 1
+ 4798 8888
+ 51 11224
= 11225 241
spec 4830 8888 4837
refl 11225
law 11228
subst 11226 11224 8890 11227 11229
spec 4844 8888 4845
subst 11223 11225 8891 11230 11231
refl 11221
law 11233
subst 11222 11220 8891 11232 11234
spec 4853 8888 4854
subst 11219 11221 8892 11235 11236
refl 11217
law 11238
subst 11218 11216 8892 11237 11239
spec 4862 8888 4863
subst 11215 11217 8893 11240 11241
refl 11213
law 11243
subst 11214 11212 8893 11242 11244
spec 4871 8888 4872
subst 11211 11213 8894 11245 11246
* 4801 4802
+ 10706 11248
= 11249 1
+ 4802 11248
= 11251 4869
= 11248 1
+ 4802 8882
= 11254 1
+ 4801 8882
+ 51 11256
= 11257 241
= 11256 1
+ 4800 8882
+ 51 11260
= 11261 241
= 11260 1
+ 4799 8882
+ 51 11264
= 11265 241
= 11264 1
+ 4798 8882
+ 51 11268
= 11269 241
spec 4830 8882 4837
refl 11269
law 11272
subst 11270 11268 8884 11271 11273
spec 4844 8882 4845
subst 11267 11269 8885 11274 11275
refl 11265
law 11277
subst 11266 11264 8885 11276 11278
spec 4853 8882 4854
subst 11263 11265 8886 11279 11280
refl 11261
law 11282
subst 11262 11260 8886 11281 11283
spec 4862 8882 4863
subst 11259 11261 8887 11284 11285
refl 11257
law 11287
subst 11258 11256 8887 11286 11288
spec 4871 8882 4872
subst 11255 11257 8888 11289 11290
* 4800 4802
+ 10706 11292
= 11293 1
+ 4802 11292
= 11295 4869
= 11292 1
+ 4802 8876
= 11298 1
+ 4801 8876
+ 51 11300
= 11301 241
= 11300 1
+ 4800 8876
+ 51 11304
= 11305 241
= 11304 1
+ 4799 8876
+ 51 11308
= 11309 241
= 11308 1
+ 4798 8876
+ 51 11312
= 11313 241
spec 4830 8876 4837
refl 11313
law 11316
subst 11314 11312 8878 11315 11317
spec 4844 8876 4845
subst 11311 11313 8879 11318 11319
refl 11309
law 11321
subst 11310 11308 8879 11320 11322
spec 4853 8876 4854
subst 11307 11309 8880 11323 11324
refl 11305
law 11326
subst 11306 11304 8880 11325 11327
spec 4862 8876 4863
subst 11303 11305 8881 11328 11329
refl 11301
law 11331
subst 11302 11300 8881 11330 11332
spec 4871 8876 4872
subst 11299 11301 8882 11333 11334
* 4799 4802
+ 10706 11336
= 11337 1
+ 4802 11336
= 11339 4869
= 11336 1
+ 4802 8870
= 11342 1
+ 4801 8870
+ 51 11344
= 11345 241
= 11344 1
+ 4800 8870
+ 51 11348
= 11349 241
= 11348 1
+ 4799 8870
+ 51 11352
= 11353 241
= 11352 1
+ 4798 8870
+ 51 11356
= 11357 241
spec 4830 8870 4837
refl 11357
law 11360
subst 11358 11356 8872 11359 11361
spec 4844 8870 4845
subst 11355 11357 8873 11362 11363
refl 11353
law 11365
subst 11354 11352 8873 11364 11366
spec 4853 8870 4854
subst 11351 11353 8874 11367 11368
refl 11349
law 11370
subst 11350 11348 8874 11369 11371
spec 4862 8870 4863
subst 11347 11349 8875 11372 11373
refl 11345
law 11375
subst 11346 11344 8875 11374 11376
spec 4871 8870 4872
subst 11343 11345 8876 11377 11378
* 4798 4802
+ 10706 11380
= 11381 1
+ 4802 11380
= 11383 4869
= 11380 1
+ 4802 4802
= 11386 1
+ 4801 4802
+ 51 11388
= 11389 241
= 11388 1
+ 4800 4802
+ 51 11392
= 11393 241
= 11392 1
+ 4799 4802
+ 51 11396
= 11397 241
= 11396 1
+ 51 5036
= 11400 241
refl 11400
law 11402
subst 11401 5036 4804 5037 11403
spec 4844 4802 4845
subst 11399 11400 8867 11404 11405
refl 11397
law 11407
subst 11398 11396 8867 11406 11408
spec 4853 4802 4854
subst 11395 11397 8868 11409 11410
refl 11393
law 11412
subst 11394 11392 8868 11411 11413
spec 4862 4802 4863
subst 11391 11393 8869 11414 11415
refl 11389
law 11417
subst 11390 11388 8869 11416 11418
spec 4871 4802 4872
subst 11387 11389 8870 11419 11420
+ 10706 10706
= 11422 1
+ 4802 10706
= 11424 4869
refl 11424
law 11426
subst 11425 10706 4802 10776 11427
= 11422 10780
refl 11422
law 11430
subst 11429 10706 4802 10776 11431
subst 11423 11424 11386 11428 11432
spec 8533 4802 8539
subst 11385 11422 11386 11433 11434
subst 11385 11386 8870 11421 11435
refl 11383
law 11437
subst 11384 11380 8870 11436 11438
+ 1 11380
= 11381 11440
refl 11381
law 11442
subst 11441 10706 4802 10776 11443
subst 11382 11383 11342 11439 11444
spec 8584 4802 8585
subst 11341 11381 11342 11445 11446
subst 11341 11342 8876 11379 11447
refl 11339
law 11449
subst 11340 11336 8876 11448 11450
+ 1 11336
= 11337 11452
refl 11337
law 11454
subst 11453 10706 4802 10776 11455
subst 11338 11339 11298 11451 11456
spec 10823 4802 10824
subst 11297 11337 11298 11457 11458
subst 11297 11298 8882 11335 11459
refl 11295
law 11461
subst 11296 11292 8882 11460 11462
+ 1 11292
= 11293 11464
refl 11293
law 11466
subst 11465 10706 4802 10776 11467
subst 11294 11295 11254 11463 11468
spec 10839 4802 10840
subst 11253 11293 11254 11469 11470
subst 11253 11254 8888 11291 11471
refl 11251
law 11473
subst 11252 11248 8888 11472 11474
+ 1 11248
= 11249 11476
refl 11249
law 11478
subst 11477 10706 4802 10776 11479
subst 11250 11251 11210 11475 11480
spec 10855 4802 10856
subst 11209 11249 11210 11481 11482
subst 11209 11210 8894 11247 11483
refl 11207
law 11485
subst 11208 11204 8894 11484 11486
+ 1 11204
= 11205 11488
refl 11205
law 11490
subst 11489 10706 4802 10776 11491
subst 11206 11207 11166 11487 11492
spec 10871 4802 10872
subst 11165 11205 11166 11493 11494
subst 11165 11166 8900 11203 11495
refl 11163
law 11497
subst 11164 11160 8900 11496 11498
+ 1 11160
= 11161 11500
refl 11161
law 11502
subst 11501 10706 4802 10776 11503
subst 11162 11163 10390 11499 11504
* 4804 1
+ 55 10869
= 11506 11507
spec 8537 4803 8538
spec 11508 4802 11509
subst 11159 11161 10390 11505 11510
subst 11159 10390 8906 10429 11511
* 4804 1869
= 11513 11506
refl 11513
law 11515
subst 11514 1869 4802 5024 11516
* 1 1869
= 11150 11518
refl 11150
law 11520
subst 11519 1871 4804 5034 11521
subst 11157 11513 11158 11517 11522
subst 11157 11158 8906 11512 11523
refl 11151
law 11525
subst 11156 11150 8906 11524 11526
subst 11155 11151 8907 11527 11526
+ 8907 0
add0 8907
law 11530
+ 8907 4734
+ 8907 1
= 11532 11533
refl 11532
law 11535
subst 11534 4734 0 5068 11536
+ 1 4734
= 11144 11538
refl 11144
law 11540
subst 11539 8811 8907 10384 11541
subst 11154 11532 11529 11537 11542
subst 11154 11529 8907 11531 11543
subst 11154 8907 11151 11528 11544
mp 11152 11153 11545
intro 11546
mp 11148 11149 11547
intro 11548
mp 8819 11143 11549
mp 8684 8770 11550
mp 8660 8676 11551
mp 8614 3969 3969
intro 11553
intro 11554
mp 8616 3969 11555
intro 11556
dne 11557
spec 272 1870 3969
mp 1878 11558 11559
mp 4743 3969 3969
intro 11561
intro 11562
mp 8612 11560 11563
intro 11564
dne 11565
mp 4743 11552 11566
mp 1882 11567 5052
mp 258 8651 11568
mp 7247 3969 11569
intro 11570
gen 11571
mp 8619 8637 11572
intro 11573
dne 11574
mp 3387 8604 11575
intro 11576
spec 1959 122 3969
mp 3305 11578 3969
mp 3353 11579 3969
mp 8138 11580 3969
mp 8139 11581 3969
mp 3671 11577 11582
mp 3419 3969 11583
intro 11584
= 1866 1868
= 1899 1868
imp 11587 89
all 11588
imp 11589 89
spec 8163 1868 8164
+ 1867 51
= 11592 1868
spec 11588 51 3969
= 11592 1
= 1 1868
subst 11596 1868 4801 5019 5016
= 11592 5057
refl 11592
law 11599
subst 11598 1867 4800 5014 11600
subst 11595 4817 4801 4856 11601
subst 11595 4801 1868 11597 11602
mp 11593 11594 11603
intro 11604
mp 11590 11591 11605
spec 8365 1868 8412
mp 3825 11607 3969
mp 3366 11608 3969
mp 11586 11606 11609
intro 11610
= 51 1868
= 249 1868
imp 11613 89
all 11614
imp 11615 89
spec 8298 1868 8299
+ 248 1866
= 11618 1868
spec 11614 1866 3969
= 11618 1
+ 4798 1866
= 11622 4828
refl 11622
law 11624
subst 11623 1866 4799 5009 11625
= 11618 8197
refl 11618
law 11628
subst 11627 248 4798 5004 11629
subst 11621 11622 8178 11626 11630
subst 11621 8178 4801 8181 11631
subst 11621 4801 1868 11597 11632
mp 11619 11620 11633
intro 11634
mp 11616 11617 11635
spec 8419 1868 8420
mp 3352 11637 3969
mp 3366 11638 3969
mp 11612 11636 11639
intro 11640
mp 3353 3969 11641
mp 3825 11611 11642
intro 11643
mp 3828 8351 11644
subst 1271 5 248 11645 4686
intro 3969
mp 3846 8445 11647
subst 260 1 51 11648 4708
subst 8439 51 1 11649 8600
subst 8345 248 5 11646 11650
subst 8146 248 17 8337 11651
intro 11652
= 1 1866
subst 8649 1 1866 3969 3969
intro 11655
+ 1866 1883
= 8652 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
spec 8672 1866 8675
= 8677 11657
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
spec 8710 1866 8733
mp 8692 11673 8769
+ 8797 4763
= 11675 11657
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
+ 8797 1883
= 8677 11683
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
= 8701 11683
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
= 11675 8662
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 8708
imp 11697 11705
spec 8861 8797 8862
spec 11706 1866 11707
* 1870 1868
= 11709 1
= 1 8797
subst 11711 8797 8893 10314 10311
* 4803 4801
= 11713 1
* 4802 4801
+ 10712 11715
= 11716 1
+ 4801 11715
= 11718 4860
= 11715 1
+ 4801 8883
= 11721 1
+ 4800 8883
+ 51 11723
= 11724 241
= 11723 1
+ 4799 8883
+ 51 11727
= 11728 241
= 11727 1
+ 4798 8883
+ 51 11731
= 11732 241
spec 4830 8883 4837
refl 11732
law 11735
subst 11733 11731 8885 11734 11736
spec 4844 8883 4845
subst 11730 11732 8886 11737 11738
refl 11728
law 11740
subst 11729 11727 8886 11739 11741
spec 4853 8883 4854
subst 11726 11728 8887 11742 11743
refl 11724
law 11745
subst 11725 11723 8887 11744 11746
spec 4862 8883 4863
subst 11722 11724 8888 11747 11748
* 4801 4801
+ 10712 11750
= 11751 1
+ 4801 11750
= 11753 4860
= 11750 1
+ 4801 8878
= 11756 1
+ 4800 8878
+ 51 11758
= 11759 241
= 11758 1
+ 4799 8878
+ 51 11762
= 11763 241
= 11762 1
+ 4798 8878
+ 51 11766
= 11767 241
spec 4830 8878 4837
refl 11767
law 11770
subst 11768 11766 8880 11769 11771
spec 4844 8878 4845
subst 11765 11767 8881 11772 11773
refl 11763
law 11775
subst 11764 11762 8881 11774 11776
spec 4853 8878 4854
subst 11761 11763 8882 11777 11778
refl 11759
law 11780
subst 11760 11758 8882 11779 11781
spec 4862 8878 4863
subst 11757 11759 8883 11782 11783
* 4800 4801
+ 10712 11785
= 11786 1
+ 4801 11785
= 11788 4860
= 11785 1
+ 4801 8873
= 11791 1
+ 4800 8873
+ 51 11793
= 11794 241
= 11793 1
+ 4799 8873
+ 51 11797
= 11798 241
= 11797 1
+ 4798 8873
+ 51 11801
= 11802 241
spec 4830 8873 4837
refl 11802
law 11805
subst 11803 11801 8875 11804 11806
spec 4844 8873 4845
subst 11800 11802 8876 11807 11808
refl 11798
law 11810
subst 11799 11797 8876 11809 11811
spec 4853 8873 4854
subst 11796 11798 8877 11812 11813
refl 11794
law 11815
subst 11795 11793 8877 11814 11816
spec 4862 8873 4863
subst 11792 11794 8878 11817 11818
* 4799 4801
+ 10712 11820
= 11821 1
+ 4801 11820
= 11823 4860
= 11820 1
+ 4801 8868
= 11826 1
+ 4800 8868
+ 51 11828
= 11829 241
= 11828 1
+ 4799 8868
+ 51 11832
= 11833 241
= 11832 1
+ 4798 8868
+ 51 11836
= 11837 241
spec 4830 8868 4837
refl 11837
law 11840
subst 11838 11836 8870 11839 11841
spec 4844 8868 4845
subst 11835 11837 8871 11842 11843
refl 11833
law 11845
subst 11834 11832 8871 11844 11846
spec 4853 8868 4854
subst 11831 11833 8872 11847 11848
refl 11829
law 11850
subst 11830 11828 8872 11849 11851
spec 4862 8868 4863
subst 11827 11829 8873 11852 11853
* 4798 4801
+ 10712 11855
= 11856 1
+ 4801 11855
= 11858 4860
= 11855 1
+ 4801 4801
= 11861 1
+ 4800 4801
+ 51 11863
= 11864 241
= 11863 1
+ 4799 4801
+ 51 11867
= 11868 241
= 11867 1
+ 51 8305
= 11871 241
refl 11871
law 11873
subst 11872 8305 4803 8306 11874
spec 4844 4801 4845
subst 11870 11871 4804 11875 11876
refl 11868
law 11878
subst 11869 11867 4804 11877 11879
spec 4853 4801 4854
subst 11866 11868 8867 11880 11881
refl 11864
law 11883
subst 11865 11863 8867 11882 11884
spec 4862 4801 4863
subst 11862 11864 8868 11885 11886
+ 10712 10712
= 11888 1
+ 4801 10712
= 11890 4860
refl 11890
law 11892
subst 11891 10712 4801 10765 11893
= 11888 10769
refl 11888
law 11896
subst 11895 10712 4801 10765 11897
subst 11889 11890 11861 11894 11898
spec 8533 4801 8539
subst 11860 11888 11861 11899 11900
subst 11860 11861 8868 11887 11901
refl 11858
law 11903
subst 11859 11855 8868 11902 11904
+ 1 11855
= 11856 11906
refl 11856
law 11908
subst 11907 10712 4801 10765 11909
subst 11857 11858 11826 11905 11910
spec 8584 4801 8585
subst 11825 11856 11826 11911 11912
subst 11825 11826 8873 11854 11913
refl 11823
law 11915
subst 11824 11820 8873 11914 11916
+ 1 11820
= 11821 11918
refl 11821
law 11920
subst 11919 10712 4801 10765 11921
subst 11822 11823 11791 11917 11922
spec 10823 4801 10824
subst 11790 11821 11791 11923 11924
subst 11790 11791 8878 11819 11925
refl 11788
law 11927
subst 11789 11785 8878 11926 11928
+ 1 11785
= 11786 11930
refl 11786
law 11932
subst 11931 10712 4801 10765 11933
subst 11787 11788 11756 11929 11934
spec 10839 4801 10840
subst 11755 11786 11756 11935 11936
subst 11755 11756 8883 11784 11937
refl 11753
law 11939
subst 11754 11750 8883 11938 11940
+ 1 11750
= 11751 11942
refl 11751
law 11944
subst 11943 10712 4801 10765 11945
subst 11752 11753 11721 11941 11946
spec 10855 4801 10856
subst 11720 11751 11721 11947 11948
subst 11720 11721 8888 11749 11949
refl 11718
law 11951
subst 11719 11715 8888 11950 11952
+ 1 11715
= 11716 11954
refl 11716
law 11956
subst 11955 10712 4801 10765 11957
subst 11717 11718 11212 11953 11958
spec 10871 4801 10872
subst 11714 11716 11212 11959 11960
subst 11714 11212 8893 11242 11961
* 4803 1868
= 11963 10869
refl 11963
law 11965
subst 11964 1868 4801 5019 11966
* 1 1868
= 11709 11968
refl 11709
law 11970
subst 11969 1870 4803 5029 11971
subst 11710 11963 11713 11967 11972
subst 11710 11713 8893 11962 11973
subst 11710 8893 8797 11712 11974
+ 11709 1883
= 8652 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
+ 1868 1883
= 10899 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
spec 10941 1868 11008
mp 10915 11992 11094
+ 1868 4763
= 11994 11096
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
= 11994 8662
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
= 8652 11984
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12008 12015
spec 11042 1868 11043
spec 12016 137 12017
spec 11112 1868 11136
mp 3332 12019 3969
mp 12001 12018 12020
mp 11991 11993 12021
subst 11983 3376 3376 10898 12022
subst 8708 11709 8797 11975 12023
mp 11690 11708 12024
+ 8797 4734
= 12026 11657
imp 12027 89
all 12028
imp 12029 89
spec 11680 0 3969
* 1871 1867
+ 1866 12032
= 12026 12033
spec 12028 1867 3969
= 12026 1
= 1 12033
= 12033 1
+ 4799 8890
= 12039 1
+ 4798 8890
+ 51 12041
= 12042 241
spec 4830 8890 4837
refl 12042
law 12045
subst 12043 12041 8892 12044 12046
spec 4844 8890 4845
subst 12040 12042 8893 12047 12048
+ 4799 12032
= 12050 4842
= 12032 1
* 4804 4800
= 12053 1
* 4803 4800
+ 10718 12055
= 12056 1
+ 4800 12055
= 12058 4851
= 12055 1
* 4802 4800
+ 10718 12061
= 12062 1
+ 4800 12061
= 12064 4851
= 12061 1
* 4801 4800
+ 10718 12067
= 12068 1
+ 4800 12067
= 12070 4851
= 12067 1
+ 4800 8874
= 12073 1
+ 4799 8874
+ 51 12075
= 12076 241
= 12075 1
+ 4798 8874
+ 51 12079
= 12080 241
spec 4830 8874 4837
refl 12080
law 12083
subst 12081 12079 8876 12082 12084
spec 4844 8874 4845
subst 12078 12080 8877 12085 12086
refl 12076
law 12088
subst 12077 12075 8877 12087 12089
spec 4853 8874 4854
subst 12074 12076 8878 12090 12091
* 4800 4800
+ 10718 12093
= 12094 1
+ 4800 12093
= 12096 4851
= 12093 1
* 4799 4800
+ 10718 12099
= 12100 1
+ 4800 12099
= 12102 4851
= 12099 1
+ 4800 4804
= 12105 1
+ 4799 4804
+ 51 12107
= 12108 241
= 12107 1
+ 4798 4804
+ 51 12111
= 12112 241
spec 4830 4804 4837
refl 12112
law 12115
subst 12113 12111 8868 12114 12116
spec 4844 4804 4845
subst 12110 12112 8869 12117 12118
refl 12108
law 12120
subst 12109 12107 8869 12119 12121
spec 4853 4804 4854
subst 12106 12108 8870 12122 12123
* 4798 4800
+ 10718 12125
= 12126 1
+ 4800 12125
= 12128 4851
= 12125 1
+ 4800 4800
= 12131 1
+ 4799 4800
+ 51 12133
= 12134 241
= 12133 1
+ 4798 4800
+ 51 12137
= 12138 241
spec 4830 4800 4837
refl 12138
law 12141
subst 12139 12137 4802 12140 12142
spec 4844 4800 4845
subst 12136 12138 4803 12143 12144
refl 12134
law 12146
subst 12135 12133 4803 12145 12147
spec 4853 4800 4854
subst 12132 12134 4804 12148 12149
+ 10718 10718
= 12151 1
+ 4800 10718
= 12153 4851
refl 12153
law 12155
subst 12154 10718 4800 10754 12156
= 12151 10758
refl 12151
law 12159
subst 12158 10718 4800 10754 12160
subst 12152 12153 12131 12157 12161
spec 8533 4800 8539
subst 12130 12151 12131 12162 12163
subst 12130 12131 4804 12150 12164
refl 12128
law 12166
subst 12129 12125 4804 12165 12167
+ 1 12125
= 12126 12169
refl 12126
law 12171
subst 12170 10718 4800 10754 12172
subst 12127 12128 12105 12168 12173
spec 8584 4800 8585
subst 12104 12126 12105 12174 12175
subst 12104 12105 8870 12124 12176
refl 12102
law 12178
subst 12103 12099 8870 12177 12179
+ 1 12099
= 12100 12181
refl 12100
law 12183
subst 12182 10718 4800 10754 12184
subst 12101 12102 11348 12180 12185
spec 10823 4800 10824
subst 12098 12100 11348 12186 12187
subst 12098 11348 8874 11369 12188
refl 12096
law 12190
subst 12097 12093 8874 12189 12191
+ 1 12093
= 12094 12193
refl 12094
law 12195
subst 12194 10718 4800 10754 12196
subst 12095 12096 12073 12192 12197
spec 10839 4800 10840
subst 12072 12094 12073 12198 12199
subst 12072 12073 8878 12092 12200
refl 12070
law 12202
subst 12071 12067 8878 12201 12203
+ 1 12067
= 12068 12205
refl 12068
law 12207
subst 12206 10718 4800 10754 12208
subst 12069 12070 11758 12204 12209
spec 10855 4800 10856
subst 12066 12068 11758 12210 12211
subst 12066 11758 8882 11779 12212
refl 12064
law 12214
subst 12065 12061 8882 12213 12215
+ 1 12061
= 12062 12217
refl 12062
law 12219
subst 12218 10718 4800 10754 12220
subst 12063 12064 11260 12216 12221
spec 10871 4800 10872
subst 12060 12062 11260 12222 12223
subst 12060 11260 8886 11281 12224
refl 12058
law 12226
subst 12059 12055 8886 12225 12227
+ 1 12055
= 12056 12229
refl 12056
law 12231
subst 12230 10718 4800 10754 12232
subst 12057 12058 10505 12228 12233
spec 11508 4800 11509
subst 12054 12056 10505 12234 12235
subst 12054 10505 8890 10526 12236
* 4804 1867
= 12238 11506
refl 12238
law 12240
subst 12239 1867 4800 5014 12241
* 1 1867
= 12032 12243
refl 12032
law 12245
subst 12244 1871 4804 5034 12246
subst 12052 12238 12053 12242 12247
subst 12052 12053 8890 12237 12248
refl 12050
law 12250
subst 12051 12032 8890 12249 12251
+ 1 12032
= 12033 12253
refl 12033
law 12255
subst 12254 1866 4799 5009 12256
subst 12038 12050 12039 12252 12257
subst 12038 12039 8893 12049 12258
subst 12037 12033 8893 12259 12256
+ 8893 4734
= 12261 9320
refl 12261
law 12263
subst 12262 4734 0 5068 12264
= 12026 11538
refl 12026
law 12267
subst 12266 8797 8893 10314 12268
subst 12036 12261 9679 12265 12269
subst 12036 9679 8893 9683 12270
subst 12036 8893 12033 12260 12271
mp 12034 12035 12272
intro 12273
mp 12030 12031 12274
intro 12275
mp 11682 12025 12276
mp 11672 11674 12277
mp 11664 11665 12278
mp 4743 12279 11566
+ 1867 1867
= 12281 1871
spec 1901 1867 3969
= 12281 1
+ 4800 1867
= 12285 4851
refl 12285
law 12287
subst 12286 1867 4800 5014 12288
+ 1 1867
= 12281 12290
refl 12281
law 12292
subst 12291 1867 4800 5014 12293
subst 12284 12285 12131 12289 12294
subst 12284 12131 4804 12150 12295
subst 12284 4804 1871 5035 12296
mp 12282 12283 12297
intro 12298
mp 1903 12280 12299
mp 11654 11656 12300
mp 7261 3969 12301
intro 12302
gen 12303
mp 8619 8637 12304
intro 12305
dne 12306
mp 3845 11653 12307
mp 3419 3969 12308
intro 12309
mp 8139 11585 12310
intro 12311
dne 12312
mp 3419 3969 12313
intro 12314
mp 3827 3969 3969
intro 12316
intro 12317
mp 3831 3969 12318
intro 12319
dne 12320
mp 3826 12321 11647
subst 1271 5 51 12322 4686
* 248 51
+ 12324 3411
= 3410 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
mp 3849 3969 3969
intro 12333
intro 12334
mp 3851 3969 12335
intro 12336
dne 12337
imp 8617 1897
imp 7261 12339
= 5 6428
imp 1872 12341
= 8228 6455
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 8227 12347
imp 12348 89
imp 1878 12349
imp 12350 89
imp 12342 12351
imp 12352 89
imp 8649 114
imp 12353 12354
all 12355
= 5 6455
imp 311 12357
= 1509 7379
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 885 12363
imp 12364 89
imp 317 12365
imp 12366 89
imp 12358 12367
imp 12368 89
imp 311 8743
= 1254 7379
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
imp 296 12375
imp 12376 89
imp 317 12377
imp 12378 89
imp 12370 12379
imp 12380 89
imp 12381 114
imp 12369 12382
all 12383
all 12384
spec 1525 1336 3969
spec 12385 1871 12386
spec 12356 1866 12387
spec 12340 1868 12388
mp 3845 12389 3969
mp 3401 12390 3969
mp 11586 11606 12391
intro 12392
imp 8617 1873
imp 7247 12394
spec 12356 51 12387
spec 12395 1868 12396
mp 3387 12397 3969
mp 3401 12398 3969
mp 11612 11636 12399
intro 12400
mp 3388 3969 12401
mp 3845 12393 12402
intro 12403
mp 3848 12338 12404
subst 260 1 248 12405 4708
+ 248 4710
= 12407 12325
imp 12408 89
all 12409
imp 12410 89
+ 248 3409
= 12412 12325
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
spec 12417 0 3969
+ 12324 4710
= 12407 12419
spec 12409 0 3969
= 12407 1
= 1 12419
= 12419 1
+ 4798 4710
= 12425 4828
refl 12425
law 12427
subst 12426 4710 0 8480 12428
= 12419 8484
= 12324 1
= 12324 52
refl 12324
law 12433
subst 12432 248 4798 5004 12434
subst 12431 8565 4798 8572 12435
refl 12419
law 12437
subst 12430 12324 4798 12436 12438
subst 12424 12425 4974 12429 12439
subst 12424 4974 4798 4978 12440
subst 12423 12419 4798 12441 12438
= 12407 8484
refl 12407
law 12444
subst 12443 248 4798 5004 12445
subst 12422 12425 4974 12429 12446
subst 12422 4974 4798 4978 12447
subst 12422 4798 12419 12442 12448
mp 12420 12421 12449
intro 12450
mp 12411 12418 12451
intro 12452
subst 12332 248 1 12406 12453
subst 8345 51 5 12323 12454
subst 8146 248 17 8337 12455
intro 12456
= 1868 3376
imp 1872 12458
= 1924 6428
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 1923 12464
imp 12465 89
imp 1878 12466
imp 12467 89
imp 12459 12468
imp 12469 89
subst 8649 1 1868 3969 3969
intro 12471
spec 8672 1868 8675
= 8677 11984
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
spec 8710 1868 8733
mp 8692 12481 8769
+ 8783 4763
= 12483 11984
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
+ 8783 1883
= 8677 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
= 8701 12491
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
= 12483 8662
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 8708
imp 12505 12513
spec 8861 8783 8862
spec 12514 1868 12515
* 1870 1866
= 12517 1
= 1 8783
subst 12519 8783 8879 10244 10241
* 4803 4799
= 12521 1
* 4802 4799
+ 10724 12523
= 12524 1
+ 4799 12523
= 12526 4842
= 12523 1
* 4801 4799
+ 10724 12529
= 12530 1
+ 4799 12529
= 12532 4842
= 12529 1
* 4800 4799
+ 10724 12535
= 12536 1
+ 4799 12535
= 12538 4842
= 12535 1
+ 4799 8867
= 12541 1
+ 4798 8867
+ 51 12543
= 12544 241
spec 4830 8867 4837
refl 12544
law 12547
subst 12545 12543 8869 12546 12548
spec 4844 8867 4845
subst 12542 12544 8870 12549 12550
* 4799 4799
+ 10724 12552
= 12553 1
+ 4799 12552
= 12555 4842
= 12552 1
* 4798 4799
+ 10724 12558
= 12559 1
+ 4799 12558
= 12561 4842
= 12558 1
+ 10724 10724
= 12564 1
+ 4799 10724
= 12566 4842
refl 12566
law 12568
subst 12567 10724 4799 10743 12569
= 12564 10747
refl 12564
law 12572
subst 12571 10724 4799 10743 12573
subst 12565 12566 8174 12570 12574
spec 8533 4799 8539
subst 12563 12564 8174 12575 12576
subst 12563 8174 4802 8186 12577
refl 12561
law 12579
subst 12562 12558 4802 12578 12580
+ 1 12558
= 12559 12582
refl 12559
law 12584
subst 12583 10724 4799 10743 12585
subst 12560 12561 11396 12581 12586
spec 8584 4799 8585
subst 12557 12559 11396 12587 12588
subst 12557 11396 8867 11406 12589
refl 12555
law 12591
subst 12556 12552 8867 12590 12592
+ 1 12552
= 12553 12594
refl 12553
law 12596
subst 12595 10724 4799 10743 12597
subst 12554 12555 12541 12593 12598
spec 10823 4799 10824
subst 12540 12553 12541 12599 12600
subst 12540 12541 8870 12551 12601
refl 12538
law 12603
subst 12539 12535 8870 12602 12604
+ 1 12535
= 12536 12606
refl 12536
law 12608
subst 12607 10724 4799 10743 12609
subst 12537 12538 11352 12605 12610
spec 10839 4799 10840
subst 12534 12536 11352 12611 12612
subst 12534 11352 8873 11364 12613
refl 12532
law 12615
subst 12533 12529 8873 12614 12616
+ 1 12529
= 12530 12618
refl 12530
law 12620
subst 12619 10724 4799 10743 12621
subst 12531 12532 11797 12617 12622
spec 10855 4799 10856
subst 12528 12530 11797 12623 12624
subst 12528 11797 8876 11809 12625
refl 12526
law 12627
subst 12527 12523 8876 12626 12628
+ 1 12523
= 12524 12630
refl 12524
law 12632
subst 12631 10724 4799 10743 12633
subst 12525 12526 11308 12629 12634
spec 10871 4799 10872
subst 12522 12524 11308 12635 12636
subst 12522 11308 8879 11320 12637
* 4803 1866
= 12639 10869
refl 12639
law 12641
subst 12640 1866 4799 5009 12642
* 1 1866
= 12517 12644
refl 12517
law 12646
subst 12645 1870 4803 5029 12647
subst 12518 12639 12521 12643 12648
subst 12518 12521 8879 12638 12649
subst 12518 8879 8783 12520 12650
+ 12517 1883
= 8652 12652
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
= 10899 11657
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
spec 10941 1866 11008
mp 10915 12667 11094
+ 1866 4763
= 12669 11096
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
= 12669 8662
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 11664
spec 11042 1866 11043
spec 12684 137 12685
spec 11112 1866 11136
mp 3805 12687 3969
mp 12676 12686 12688
mp 12666 12668 12689
subst 12659 3376 3376 10898 12690
subst 8708 12517 8783 12651 12691
mp 12498 12516 12692
+ 8783 4734
= 12694 11984
imp 12695 89
all 12696
imp 12697 89
spec 12488 0 3969
* 1871 248
+ 1868 12700
= 12694 12701
spec 12696 248 3969
= 12694 1
= 1 12701
= 12701 1
+ 4801 8874
= 12707 1
+ 51 12073
= 12709 241
refl 12709
law 12711
subst 12710 12073 8878 12092 12712
spec 4862 8874 4863
subst 12708 12709 8879 12713 12714
+ 4801 12700
= 12716 4860
= 12700 1
* 4804 4798
= 12719 1
* 4803 4798
+ 8491 12721
= 12722 1
+ 4798 12721
= 12724 4828
= 12721 1
* 4802 4798
+ 8491 12727
= 12728 1
+ 4798 12727
= 12730 4828
= 12727 1
* 4801 4798
+ 8491 12733
= 12734 1
+ 4798 12733
= 12736 4828
= 12733 1
* 4800 4798
+ 8491 12739
= 12740 1
+ 4798 12739
= 12742 4828
= 12739 1
* 4799 4798
+ 8491 12745
= 12746 1
+ 4798 12745
= 12748 4828
= 12745 1
+ 8491 8487
= 12751 1
+ 4798 8487
= 12753 4828
refl 12753
law 12755
subst 12754 8487 4800 8542 12756
+ 1 8487
= 12751 12758
refl 12751
law 12760
subst 12759 8491 4798 8521 12761
subst 12752 12753 12137 12757 12762
spec 8584 4798 8585
subst 12750 12751 12137 12763 12764
subst 12750 12137 4802 12140 12765
refl 12748
law 12767
subst 12749 12745 4802 12766 12768
+ 1 12745
= 12746 12770
refl 12746
law 12772
subst 12771 8491 4798 8521 12773
subst 12747 12748 5036 12769 12774
spec 10823 4798 10824
subst 12744 12746 5036 12775 12776
subst 12744 5036 4804 5037 12777
refl 12742
law 12779
subst 12743 12739 4804 12778 12780
+ 1 12739
= 12740 12782
refl 12740
law 12784
subst 12783 8491 4798 8521 12785
subst 12741 12742 12111 12781 12786
spec 10839 4798 10840
subst 12738 12740 12111 12787 12788
subst 12738 12111 8868 12114 12789
refl 12736
law 12791
subst 12737 12733 8868 12790 12792
+ 1 12733
= 12734 12794
refl 12734
law 12796
subst 12795 8491 4798 8521 12797
subst 12735 12736 11836 12793 12798
spec 10855 4798 10856
subst 12732 12734 11836 12799 12800
subst 12732 11836 8870 11839 12801
refl 12730
law 12803
subst 12731 12727 8870 12802 12804
+ 1 12727
= 12728 12806
refl 12728
law 12808
subst 12807 8491 4798 8521 12809
subst 12729 12730 11356 12805 12810
spec 10871 4798 10872
subst 12726 12728 11356 12811 12812
subst 12726 11356 8872 11359 12813
refl 12724
law 12815
subst 12725 12721 8872 12814 12816
+ 1 12721
= 12722 12818
refl 12722
law 12820
subst 12819 8491 4798 8521 12821
subst 12723 12724 10619 12817 12822
spec 11508 4798 11509
subst 12720 12722 10619 12823 12824
subst 12720 10619 8874 10622 12825
* 4804 248
= 12827 11506
refl 12827
law 12829
subst 12828 248 4798 5004 12830
= 12700 8548
refl 12700
law 12833
subst 12832 1871 4804 5034 12834
subst 12718 12827 12719 12831 12835
subst 12718 12719 8874 12826 12836
refl 12716
law 12838
subst 12717 12700 8874 12837 12839
+ 1 12700
= 12701 12841
refl 12701
law 12843
subst 12842 1868 4801 5019 12844
subst 12706 12716 12707 12840 12845
subst 12706 12707 8879 12715 12846
subst 12705 12701 8879 12847 12844
+ 8879 4734
= 12849 9194
refl 12849
law 12851
subst 12850 4734 0 5068 12852
= 12694 11538
refl 12694
law 12855
subst 12854 8783 8879 10244 12856
subst 12704 12849 9931 12853 12857
subst 12704 9931 8879 9935 12858
subst 12704 8879 12701 12848 12859
mp 12702 12703 12860
intro 12861
mp 12698 12699 12862
intro 12863
mp 12490 12693 12864
mp 12480 12482 12865
mp 12015 12473 12866
mp 4743 12867 11566
+ 1869 248
= 12869 1871
spec 1921 248 3969
= 12869 1
+ 4802 4798
= 12873 1
+ 4801 4798
+ 51 12875
= 12876 241
= 12875 1
+ 4800 4798
+ 51 12879
= 12880 241
= 12879 1
+ 4799 4798
+ 51 12883
= 12884 241
= 12883 1
+ 51 8489
= 12887 241
refl 12887
law 12889
subst 12888 8489 4800 8490 12890
spec 4844 4798 4845
subst 12886 12887 4801 12891 12892
refl 12884
law 12894
subst 12885 12883 4801 12893 12895
spec 4853 4798 4854
subst 12882 12884 4802 12896 12897
refl 12880
law 12899
subst 12881 12879 4802 12898 12900
spec 4862 4798 4863
subst 12878 12880 4803 12901 12902
refl 12876
law 12904
subst 12877 12875 4803 12903 12905
spec 4871 4798 4872
subst 12874 12876 4804 12906 12907
+ 4802 248
= 12909 4869
refl 12909
law 12911
subst 12910 248 4798 5004 12912
+ 1 248
= 12869 12914
refl 12869
law 12916
subst 12915 1869 4802 5024 12917
subst 12872 12909 12873 12913 12918
subst 12872 12873 4804 12908 12919
subst 12872 4804 1871 5035 12920
mp 12870 12871 12921
intro 12922
mp 1923 12868 12923
mp 11596 12472 12924
mp 12470 3969 12925
intro 12926
gen 12927
mp 8619 8637 12928
intro 12929
dne 12930
mp 3401 12457 12931
mp 3419 3969 12932
intro 12933
mp 8138 12315 12934
intro 12935
dne 12936
mp 3419 3969 12937
intro 12938
mp 3352 3969 3969
intro 12940
dne 12941
intro 12942
mp 3826 12321 12943
subst 1271 5 51 12944 4686
spec 12340 1870 12388
mp 3845 12946 3969
mp 3691 12947 3969
mp 8153 8207 12948
intro 12949
spec 12395 1870 12396
mp 3387 12951 3969
mp 3691 12952 3969
mp 8292 8322 12953
intro 12954
mp 3388 3969 12955
mp 3845 12950 12956
intro 12957
mp 3848 12338 12958
subst 260 1 248 12959 4708
subst 12332 248 1 12960 12453
subst 8345 51 5 12945 12961
subst 8146 248 17 8337 12962
intro 12963
= 1870 3376
imp 1872 12965
= 1944 6428
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 1943 12971
imp 12972 89
imp 1878 12973
imp 12974 89
imp 12966 12975
imp 12976 89
subst 8649 1 1870 3969 3969
intro 12978
spec 8672 1870 8675
= 8677 10900
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
spec 8710 1870 8733
mp 8692 12988 8769
= 11010 10900
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
= 8701 10900
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 11025 8708
imp 13003 13004
spec 8861 1870 8862
spec 13005 1870 13006
* 1870 51
= 13008 1
* 4803 51
= 13010 1
* 4802 51
+ 1639 13012
= 13013 1
+ 51 13012
= 13015 241
= 13012 1
* 4801 51
+ 1639 13018
= 13019 1
+ 51 13018
= 13021 241
= 13018 1
* 4800 51
+ 1639 13024
= 13025 1
+ 51 13024
= 13027 241
= 13024 1
+ 1639 8563
= 13030 1
+ 51 8563
= 13032 241
refl 13032
law 13034
subst 13033 8563 4799 8587 13035
+ 1 8563
= 13030 13037
refl 13030
law 13039
subst 13038 1639 51 8501 13040
subst 13031 13032 4800 13036 13041
spec 10823 51 10824
subst 13029 13030 4800 13042 13043
refl 13027
law 13045
subst 13028 13024 4800 13044 13046
+ 1 13024
= 13025 13048
refl 13025
law 13050
subst 13049 1639 51 8501 13051
subst 13026 13027 4801 13047 13052
spec 10839 51 10840
subst 13023 13025 4801 13053 13054
refl 13021
law 13056
subst 13022 13018 4801 13055 13057
+ 1 13018
= 13019 13059
refl 13019
law 13061
subst 13060 1639 51 8501 13062
subst 13020 13021 4802 13058 13063
spec 10855 51 10856
subst 13017 13019 4802 13064 13065
refl 13015
law 13067
subst 13016 13012 4802 13066 13068
+ 1 13012
= 13013 13070
refl 13013
law 13072
subst 13071 1639 51 8501 13073
subst 13014 13015 4803 13069 13074
spec 10871 51 10872
subst 13011 13013 4803 13075 13076
= 13008 52
refl 13008
law 13079
subst 13078 1870 4803 5029 13080
subst 13009 13010 4803 13077 13081
subst 13009 4803 1870 8171 13082
+ 13008 1883
= 8652 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
= 10899 8653
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
spec 10941 51 11008
mp 10915 13099 11094
+ 51 4763
= 13101 11096
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
= 13101 8662
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 8660
spec 11042 51 11043
spec 13116 137 13117
spec 11112 51 11136
mp 3318 13119 3969
mp 13108 13118 13120
mp 13098 13100 13121
subst 13091 3376 3376 10898 13122
subst 8708 13008 1870 13083 13123
mp 12987 13007 13124
+ 1870 4734
= 13126 10900
imp 13127 89
all 13128
imp 13129 89
spec 12994 0 3969
= 13126 13126
spec 13128 0 3969
refl 13126
law 13134
mp 13132 13133 13135
intro 13136
mp 13130 13131 13137
intro 13138
mp 12996 13125 13139
mp 12987 12989 13140
mp 11032 12980 13141
mp 4743 13142 11566
+ 1871 0
= 13144 1871
spec 1941 0 3969
= 13144 1
+ 1 0
= 13144 13148
refl 13144
law 13150
subst 13149 1871 4804 5034 13151
subst 13147 10165 4804 10169 13152
subst 13147 4804 1871 5035 13153
mp 13145 13146 13154
intro 13155
mp 1943 13143 13156
mp 8170 12979 13157
mp 12977 3969 13158
intro 13159
gen 13160
mp 8619 8637 13161
intro 13162
dne 13163
mp 3691 12964 13164
mp 3419 3969 13165
intro 13166
mp 3353 12939 13167
intro 13168
dne 13169
intro 13170
spec 1959 137 3969
mp 3291 13172 3969
mp 3319 13173 3969
mp 8136 13174 3969
mp 8137 13175 3969
mp 3651 13171 13176
mp 3419 3969 13177
intro 13178
spec 8221 1868 8286
mp 3805 13180 3969
mp 3332 13181 3969
mp 11586 11606 13182
intro 13183
spec 8324 1868 8325
mp 3318 13185 3969
mp 3332 13186 3969
mp 11612 11636 13187
intro 13188
mp 3319 3969 13189
mp 3805 13184 13190
intro 13191
mp 3808 8152 13192
subst 1252 17 248 13193 8336
subst 8345 248 5 8430 11650
subst 8146 248 17 13194 13195
intro 13196
* 1868 1870
= 13198 1
* 4801 1870
= 13200 10837
refl 13200
law 13202
subst 13201 1870 4803 5029 13203
= 13198 10881
refl 13198
law 13206
subst 13205 1868 4801 5019 13207
subst 13199 13200 10489 13204 13208
subst 13199 10489 8893 10843 13209
subst 13199 8893 8797 11712 13210
+ 13198 1883
= 8652 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
= 10908 11984
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
= 10916 11984
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
* 1868 17
+ 13234 1883
= 8701 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 10930 13242
imp 13233 13243
= 10942 11984
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
= 10950 13235
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 8669 13258
imp 13251 13259
all 13260
spec 10983 1868 11006
spec 13261 137 13262
spec 13244 1870 13263
= 11994 11011
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
spec 12016 388 12017
= 1868 388
imp 1872 13273
= 1924 657
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 1923 13279
imp 13280 89
imp 1878 13281
imp 13282 89
imp 13274 13283
imp 13284 89
spec 11067 1868 11091
mp 13285 13286 3969
mp 13271 13272 13287
mp 13226 13264 13288
mp 10907 13289 11139
subst 13219 3376 3376 10898 13290
subst 8708 13198 8797 13211 13291
mp 11690 11708 13292
mp 11682 13293 12276
mp 11672 11674 13294
mp 11664 11665 13295
mp 4743 13296 11566
mp 1903 13297 12299
mp 11654 11656 13298
mp 7261 3969 13299
intro 13300
gen 13301
mp 8619 8637 13302
intro 13303
dne 13304
mp 3845 13197 13305
intro 13306
mp 3671 13307 11582
mp 3419 3969 13308
intro 13309
subst 8345 248 5 11646 8601
subst 8146 248 17 13194 13311
intro 13312
+ 8787 4763
= 13314 8653
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
+ 8787 1883
= 8677 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
= 8701 13322
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
= 13314 8662
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 8708
imp 13336 13344
spec 8861 8787 8862
spec 13345 51 13346
* 1868 1868
= 13348 1
= 1 8787
subst 13350 8787 8883 10264 10261
* 4801 1868
= 13352 10837
refl 13352
law 13354
subst 13353 1868 4801 5019 13355
= 13348 11968
refl 13348
law 13358
subst 13357 1868 4801 5019 13359
subst 13349 13352 11750 13356 13360
subst 13349 11750 8883 11938 13361
subst 13349 8883 8787 13351 13362
+ 13348 1883
= 8652 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
spec 13244 1868 13263
mp 13226 13372 13288
mp 11991 13373 12021
subst 13371 3376 3376 10898 13374
subst 8708 13348 8787 13363 13375
mp 13329 13347 13376
+ 8787 4734
= 13378 8653
imp 13379 89
all 13380
imp 13381 89
spec 13319 0 3969
* 1871 1866
+ 51 13384
= 13378 13385
spec 13380 1866 3969
= 13378 1
= 1 13385
= 13385 241
= 13384 1
* 4804 4799
= 13392 1
+ 10724 12521
= 13394 1
+ 4799 12521
= 13396 4842
refl 13396
law 13398
subst 13397 12521 8879 12638 13399
+ 1 12521
= 13394 13401
refl 13394
law 13403
subst 13402 10724 4799 10743 13404
subst 13395 13396 10562 13400 13405
spec 11508 4799 11509
subst 13393 13394 10562 13406 13407
subst 13393 10562 8882 10574 13408
* 4804 1866
= 13410 11506
refl 13410
law 13412
subst 13411 1866 4799 5009 13413
= 13384 12644
refl 13384
law 13416
subst 13415 1871 4804 5034 13417
subst 13391 13410 13392 13414 13418
subst 13391 13392 8882 13409 13419
refl 13385
law 13421
subst 13390 13384 8882 13420 13422
subst 13389 13385 8883 13423 13422
+ 8883 4734
= 13425 9230
refl 13425
law 13427
subst 13426 4734 0 5068 13428
= 13378 11538
refl 13378
law 13431
subst 13430 8787 8883 10264 13432
subst 13388 13425 9859 13429 13433
subst 13388 9859 8883 9863 13434
subst 13388 8883 13385 13424 13435
mp 13386 13387 13436
intro 13437
mp 13382 13383 13438
intro 13439
mp 13321 13377 13440
mp 8684 8770 13441
mp 8660 8676 13442
mp 4743 13443 11566
mp 1882 13444 5052
mp 258 8651 13445
mp 7247 3969 13446
intro 13447
gen 13448
mp 8619 8637 13449
intro 13450
dne 13451
mp 3387 13313 13452
mp 3419 3969 13453
intro 13454
mp 8139 13310 13455
intro 13456
dne 13457
mp 3419 3969 13458
intro 13459
subst 8345 51 5 12323 12961
subst 8146 248 17 13194 13461
intro 13462
+ 8777 4763
= 13464 10900
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
+ 8777 1883
= 8677 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
= 8701 13472
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
= 13464 8662
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 8708
imp 13486 13494
spec 8861 8777 8862
spec 13495 1870 13496
* 1868 1866
= 13498 1
= 1 8777
subst 13500 8777 8873 10214 10211
* 4801 1866
= 13502 10837
refl 13502
law 13504
subst 13503 1866 4799 5009 13505
= 13498 12644
refl 13498
law 13508
subst 13507 1868 4801 5019 13509
subst 13499 13502 12529 13506 13510
subst 13499 12529 8873 12614 13511
subst 13499 8873 8777 13501 13512
+ 13498 1883
= 8652 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
spec 13244 1866 13263
mp 13226 13522 13288
mp 12666 13523 12689
subst 13521 3376 3376 10898 13524
subst 8708 13498 8777 13513 13525
mp 13479 13497 13526
+ 8777 4734
= 13528 10900
imp 13529 89
all 13530
imp 13531 89
spec 13469 0 3969
* 1871 51
+ 1870 13534
= 13528 13535
spec 13530 51 3969
= 13528 1
= 1 13535
= 13535 1
+ 4803 4804
= 13541 1
+ 4802 4804
+ 51 13543
= 13544 241
= 13543 1
+ 4801 4804
+ 51 13547
= 13548 241
= 13547 1
+ 51 12105
= 13551 241
refl 13551
law 13553
subst 13552 12105 8870 12124 13554
spec 4862 4804 4863
subst 13550 13551 8871 13555 13556
refl 13548
law 13558
subst 13549 13547 8871 13557 13559
spec 4871 4804 4872
subst 13546 13548 8872 13560 13561
refl 13544
law 13563
subst 13545 13543 8872 13562 13564
spec 4880 4804 4881
subst 13542 13544 8873 13565 13566
+ 4803 13534
= 13568 4878
= 13534 1
* 4804 51
= 13571 1
+ 1639 13010
= 13573 1
+ 51 13010
= 13575 241
refl 13575
law 13577
subst 13576 13010 4803 13077 13578
+ 1 13010
= 13573 13580
refl 13573
law 13582
subst 13581 1639 51 8501 13583
subst 13574 13575 4804 13579 13584
spec 11508 51 11509
subst 13572 13573 4804 13585 13586
= 13534 52
refl 13534
law 13589
subst 13588 1871 4804 5034 13590
subst 13570 13571 4804 13587 13591
refl 13568
law 13593
subst 13569 13534 4804 13592 13594
+ 1 13534
= 13535 13596
refl 13535
law 13598
subst 13597 1870 4803 5029 13599
subst 13540 13568 13541 13595 13600
subst 13540 13541 8873 13567 13601
subst 13539 13535 8873 13602 13599
+ 8873 4734
= 13604 9140
refl 13604
law 13606
subst 13605 4734 0 5068 13607
= 13528 11538
refl 13528
law 13610
subst 13609 8777 8873 10214 13611
subst 13538 13604 10039 13608 13612
subst 13538 10039 8873 10043 13613
subst 13538 8873 13535 13603 13614
mp 13536 13537 13615
intro 13616
mp 13532 13533 13617
intro 13618
mp 13471 13527 13619
mp 12987 12989 13620
mp 11032 12980 13621
mp 4743 13622 11566
mp 1943 13623 13156
mp 8170 12979 13624
mp 12977 3969 13625
intro 13626
gen 13627
mp 8619 8637 13628
intro 13629
dne 13630
mp 3691 13463 13631
mp 3419 3969 13632
intro 13633
mp 8138 13460 13634
intro 13635
dne 13636
mp 3419 3969 13637
intro 13638
subst 8345 51 5 12945 12454
subst 8146 248 17 13194 13640
intro 13641
= 11994 11984
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
= 8701 11984
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 12008 8708
imp 13656 13657
spec 8861 1868 8862
spec 13658 1868 13659
* 1868 51
= 13661 1
= 13661 52
refl 13661
law 13664
subst 13663 1868 4801 5019 13665
subst 13662 13018 4801 13055 13666
subst 13662 4801 1868 11597 13667
+ 13661 1883
= 8652 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
spec 13244 51 13263
mp 13226 13677 13288
mp 13098 13678 13121
subst 13676 3376 3376 10898 13679
subst 8708 13661 1868 13668 13680
mp 12480 13660 13681
+ 1868 4734
= 13683 11984
imp 13684 89
all 13685
imp 13686 89
spec 13647 0 3969
= 13683 13683
spec 13685 0 3969
refl 13683
law 13691
mp 13689 13690 13692
intro 13693
mp 13687 13688 13694
intro 13695
mp 13649 13682 13696
mp 12480 12482 13697
mp 12015 12473 13698
mp 4743 13699 11566
mp 1923 13700 12923
mp 11596 12472 13701
mp 12470 3969 13702
intro 13703
gen 13704
mp 8619 8637 13705
intro 13706
dne 13707
mp 3401 13642 13708
mp 3419 3969 13709
intro 13710
mp 3353 13639 13711
intro 13712
dne 13713
mp 3419 3969 13714
intro 13715
mp 8137 13179 13716
intro 13717
dne 13718
mp 3419 3969 13719
intro 13720
mp 3807 3969 3969
intro 13722
intro 13723
mp 3811 3969 13724
intro 13725
dne 13726
mp 3806 13727 11647
subst 1252 17 51 13728 8336
* 51 17
+ 13730 3411
= 3615 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
* 51 248
+ 13739 3411
= 3410 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
= 12407 13740
imp 13748 89
all 13749
imp 13750 89
= 12412 13740
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
spec 13756 0 3969
+ 13739 4710
= 12407 13758
spec 13749 0 3969
= 1 13758
= 13758 1
= 13758 8484
= 13739 1
= 13739 55
refl 13739
law 13766
subst 13765 248 4798 5004 13767
subst 13764 8491 4798 8521 13768
refl 13758
law 13770
subst 13763 13739 4798 13769 13771
subst 13762 12425 4974 12429 13772
subst 13762 4974 4798 4978 13773
subst 13761 13758 4798 13774 13771
subst 12422 4798 13758 13775 12448
mp 13759 13760 13776
intro 13777
mp 13751 13757 13778
intro 13779
subst 13747 248 1 12406 13780
subst 13738 248 5 8430 13781
subst 8146 51 17 13729 13782
intro 13783
* 1866 1870
= 13785 1
* 4799 1870
= 13787 8582
refl 13787
law 13789
subst 13788 1870 4803 5029 13790
= 13785 10881
refl 13785
law 13793
subst 13792 1866 4799 5009 13794
subst 13786 13787 10595 13791 13795
subst 13786 10595 8879 10811 13796
subst 13786 8879 8783 12520 13797
+ 13785 1883
= 8652 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
= 10908 11657
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
= 10916 11657
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
* 1866 17
+ 13821 1883
= 8701 13822
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 10930 13829
imp 13820 13830
= 10942 11657
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
= 10950 13822
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 8669 13845
imp 13838 13846
all 13847
spec 10983 1866 11006
spec 13848 137 13849
spec 13831 1870 13850
= 12669 11011
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
spec 12684 388 12685
spec 11067 1866 11091
mp 6369 13860 3969
mp 13858 13859 13861
mp 13813 13851 13862
mp 10907 13863 11139
subst 13806 3376 3376 10898 13864
subst 8708 13785 8783 13798 13865
mp 12498 12516 13866
mp 12490 13867 12864
mp 12480 12482 13868
mp 12015 12473 13869
mp 4743 13870 11566
mp 1923 13871 12923
mp 11596 12472 13872
mp 12470 3969 13873
intro 13874
gen 13875
mp 8619 8637 13876
intro 13877
dne 13878
mp 3401 13784 13879
intro 13880
mp 3671 13881 11582
mp 3419 3969 13882
intro 13883
subst 13747 248 1 12960 13780
subst 13738 248 5 11646 13885
subst 8146 51 17 13729 13886
intro 13887
* 1866 1868
= 13889 1
* 4799 1868
= 13891 8582
refl 13891
law 13893
subst 13892 1868 4801 5019 13894
= 13889 11968
refl 13889
law 13897
subst 13896 1866 4799 5009 13898
subst 13890 13891 11820 13895 13899
subst 13890 11820 8873 11914 13900
subst 13890 8873 8777 13501 13901
+ 13889 1883
= 8652 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
spec 13831 1868 13850
mp 13813 13911 13862
mp 11991 13912 12021
subst 13910 3376 3376 10898 13913
subst 8708 13889 8777 13902 13914
mp 13479 13497 13915
mp 13471 13916 13619
mp 12987 12989 13917
mp 11032 12980 13918
mp 4743 13919 11566
mp 1943 13920 13156
mp 8170 12979 13921
mp 12977 3969 13922
intro 13923
gen 13924
mp 8619 8637 13925
intro 13926
dne 13927
mp 3691 13888 13928
mp 3419 3969 13929
intro 13930
mp 8139 13884 13931
intro 13932
dne 13933
mp 3419 3969 13934
intro 13935
+ 1639 3411
= 3410 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
= 4711 13937
imp 13945 89
all 13946
imp 13947 89
= 4688 13937
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
spec 13953 0 3969
+ 1639 4710
= 4711 13955
spec 13946 0 3969
= 4711 1
= 1 13955
= 13955 1
= 4711 241
subst 13961 4710 0 8480 4726
= 13955 8484
refl 13955
law 13964
subst 13963 1639 51 8501 13965
subst 13960 4711 4991 13962 13966
subst 13960 4991 51 4995 13967
subst 13959 13955 51 13968 13965
subst 13958 4991 51 4995 13962
subst 13958 51 13955 13969 13970
mp 13956 13957 13971
intro 13972
mp 13948 13954 13973
intro 13974
subst 13944 51 1 8451 13975
subst 13738 51 5 12323 13976
subst 8146 51 17 13729 13977
intro 13978
+ 8771 4763
= 13980 8653
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
+ 8771 1883
= 8677 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
= 8701 13988
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
= 13980 8662
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 8708
imp 14002 14010
spec 8861 8771 8862
spec 14011 51 14012
* 1866 1866
= 14014 1
= 1 8771
subst 14016 8771 8867 10184 10181
* 4799 1866
= 14018 8582
refl 14018
law 14020
subst 14019 1866 4799 5009 14021
= 14014 12644
refl 14014
law 14024
subst 14023 1866 4799 5009 14025
subst 14015 14018 12552 14022 14026
subst 14015 12552 8867 12590 14027
subst 14015 8867 8771 14017 14028
+ 14014 1883
= 8652 14030
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
spec 13831 1866 13850
mp 13813 14038 13862
mp 12666 14039 12689
subst 14037 3376 3376 10898 14040
subst 8708 14014 8771 14029 14041
mp 13995 14013 14042
+ 8771 4734
= 14044 8653
imp 14045 89
all 14046
imp 14047 89
spec 13985 0 3969
+ 51 13534
= 14044 14050
spec 14046 51 3969
= 14044 1
= 1 14050
= 14050 241
refl 14050
law 14056
subst 14055 13534 4804 13592 14057
subst 14054 14050 8867 14058 14057
+ 8867 4734
= 14060 9086
refl 14060
law 14062
subst 14061 4734 0 5068 14063
= 14044 11538
refl 14044
law 14066
subst 14065 8771 8867 10184 14067
subst 14053 14060 10147 14064 14068
subst 14053 10147 8867 10151 14069
subst 14053 8867 14050 14059 14070
mp 14051 14052 14071
intro 14072
mp 14048 14049 14073
intro 14074
mp 13987 14043 14075
mp 8684 8770 14076
mp 8660 8676 14077
mp 4743 14078 11566
mp 1882 14079 5052
mp 258 8651 14080
mp 7247 3969 14081
intro 14082
gen 14083
mp 8619 8637 14084
intro 14085
dne 14086
mp 3387 13979 14087
mp 3419 3969 14088
intro 14089
mp 8138 13936 14090
intro 14091
dne 14092
mp 3419 3969 14093
intro 14094
subst 13944 51 1 11649 13975
subst 13738 51 5 12945 14096
subst 8146 51 17 13729 14097
intro 14098
= 12669 11657
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
= 8701 11657
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 12683 8708
imp 14113 14114
spec 8861 1866 8862
spec 14115 1866 14116
subst 11654 1866 4799 5009 5006
subst 8562 4799 1866 14118 8592
+ 8452 1883
= 8652 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
spec 13831 51 13850
mp 13813 14128 13862
mp 13098 14129 13121
subst 14127 3376 3376 10898 14130
subst 8708 8452 1866 14119 14131
mp 11672 14117 14132
+ 1866 4734
= 14134 11657
imp 14135 89
all 14136
imp 14137 89
spec 14104 0 3969
= 14134 14134
spec 14136 0 3969
refl 14134
law 14142
mp 14140 14141 14143
intro 14144
mp 14138 14139 14145
intro 14146
mp 14106 14133 14147
mp 11672 11674 14148
mp 11664 11665 14149
mp 4743 14150 11566
mp 1903 14151 12299
mp 11654 11656 14152
mp 7261 3969 14153
intro 14154
gen 14155
mp 8619 8637 14156
intro 14157
dne 14158
mp 3845 14099 14159
mp 3419 3969 14160
intro 14161
mp 3353 14095 14162
intro 14163
dne 14164
mp 3419 3969 14165
intro 14166
mp 8136 13721 14167
intro 14168
dne 14169
mp 3419 3969 14170
intro 14171
mp 3318 3969 3969
intro 14173
dne 14174
intro 14175
mp 3806 13727 14176
subst 1252 17 51 14177 8336
subst 13738 248 5 8430 13885
subst 8146 51 17 14178 14179
intro 14180
* 51 1870
= 14182 1
= 14182 55
refl 14182
law 14185
subst 14184 1870 4803 5029 14186
subst 14183 10435 4803 10787 14187
subst 14183 4803 1870 8171 14188
+ 14182 1883
= 8652 14190
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
= 10908 8653
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
= 10916 8653
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
+ 13730 1883
= 8701 14212
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
imp 10930 14219
imp 14211 14220
= 10942 8653
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
= 10950 14212
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 8669 14235
imp 14228 14236
all 14237
spec 10983 51 11006
spec 14238 137 14239
spec 14221 1870 14240
= 13101 11011
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
spec 13116 388 13117
spec 11067 51 11091
mp 6355 14250 3969
mp 14248 14249 14251
mp 14204 14241 14252
mp 10907 14253 11139
subst 14197 3376 3376 10898 14254
subst 8708 14182 1870 14189 14255
mp 12987 13007 14256
mp 12996 14257 13139
mp 12987 12989 14258
mp 11032 12980 14259
mp 4743 14260 11566
mp 1943 14261 13156
mp 8170 12979 14262
mp 12977 3969 14263
intro 14264
gen 14265
mp 8619 8637 14266
intro 14267
dne 14268
mp 3691 14181 14269
intro 14270
mp 3671 14271 11582
mp 3419 3969 14272
intro 14273
subst 13738 248 5 11646 13781
subst 8146 51 17 14178 14275
intro 14276
* 51 1868
= 14278 1
= 14278 55
refl 14278
law 14281
subst 14280 1868 4801 5019 14282
subst 14279 10712 4801 10765 14283
subst 14279 4801 1868 11597 14284
+ 14278 1883
= 8652 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
spec 14221 1868 14240
mp 14204 14294 14252
mp 11991 14295 12021
subst 14293 3376 3376 10898 14296
subst 8708 14278 1868 14285 14297
mp 12480 13660 14298
mp 13649 14299 13696
mp 12480 12482 14300
mp 12015 12473 14301
mp 4743 14302 11566
mp 1923 14303 12923
mp 11596 12472 14304
mp 12470 3969 14305
intro 14306
gen 14307
mp 8619 8637 14308
intro 14309
dne 14310
mp 3401 14277 14311
mp 3419 3969 14312
intro 14313
mp 8139 14274 14314
intro 14315
dne 14316
mp 3419 3969 14317
intro 14318
subst 13738 51 5 12323 14096
subst 8146 51 17 14178 14320
intro 14321
* 51 1866
= 14323 1
= 14323 55
refl 14323
law 14326
subst 14325 1866 4799 5009 14327
subst 14324 10724 4799 10743 14328
subst 14324 4799 1866 14118 14329
+ 14323 1883
= 8652 14331
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
spec 14221 1866 14240
mp 14204 14339 14252
mp 12666 14340 12689
subst 14338 3376 3376 10898 14341
subst 8708 14323 1866 14330 14342
mp 11672 14117 14343
mp 14106 14344 14147
mp 11672 11674 14345
mp 11664 11665 14346
mp 4743 14347 11566
mp 1903 14348 12299
mp 11654 11656 14349
mp 7261 3969 14350
intro 14351
gen 14352
mp 8619 8637 14353
intro 14354
dne 14355
mp 3845 14322 14356
mp 3419 3969 14357
intro 14358
mp 8138 14319 14359
intro 14360
dne 14361
mp 3419 3969 14362
intro 14363
subst 13738 51 5 12945 13976
subst 8146 51 17 14178 14365
intro 14366
= 13101 8653
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
= 8701 8653
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 13115 8708
imp 14381 14382
spec 8861 51 8862
spec 14383 51 14384
+ 1639 1883
= 8652 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
spec 14221 51 14240
mp 14204 14394 14252
mp 13098 14395 13121
subst 14393 3376 3376 10898 14396
subst 8708 1639 51 8501 14397
mp 8684 14385 14398
+ 51 4734
= 14400 8653
imp 14401 89
all 14402
imp 14403 89
spec 14372 0 3969
= 14400 14400
spec 14402 0 3969
refl 14400
law 14408
mp 14406 14407 14409
intro 14410
mp 14404 14405 14411
intro 14412
mp 14374 14399 14413
mp 8684 8770 14414
mp 8660 8676 14415
mp 4743 14416 11566
mp 1882 14417 5052
mp 258 8651 14418
mp 7247 3969 14419
intro 14420
gen 14421
mp 8619 8637 14422
intro 14423
dne 14424
mp 3387 14367 14425
mp 3419 3969 14426
intro 14427
mp 3353 14364 14428
intro 14429
dne 14430
mp 3419 3969 14431
intro 14432
mp 3319 14172 14433
intro 14434
dne 14435
intro 14436
intro 14437
intro 14438
intro 14439
intro 14440
gen 14441
gen 14442
gen 14443
gen 14444
gen 14445
mp 3862 8135 14446
intro 14447
= 248 51
imp 5078 14449
= 248 248
imp 5080 14451
imp 14452 89
imp 14450 14453
imp 14454 89
spec 3789 248 3969
mp 5078 3969 3969
intro 14457
dne 14458
intro 14459
mp 14450 3969 14460
refl 248
law 14462
intro 14463
mp 14452 14461 14464
intro 14465
mp 14455 14456 14466
intro 14467
mp 3791 3969 14468
intro 14469
imp 5078 4499
= 51 248
imp 5080 14472
imp 14473 89
imp 14471 14474
imp 14475 89
spec 3789 51 3969
refl 51
law 14478
intro 14479
mp 14471 3969 14480
mp 14473 14481 14460
intro 14482
mp 14476 14477 14483
intro 14484
mp 3791 3969 14485
intro 14486
mp 5080 14470 14487
intro 14488
dne 14489
gen 14490
mp 3792 14448 14491
intro 14492
imp 4330 3743
all 14494
imp 14495 89
imp 4356 14496
imp 14497 89
imp 14498 89
imp 368 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 3778
imp 4344 14508
imp 4309 14509
all 14510
all 14511
all 14512
imp 3784 14513
all 14514
imp 4461 3727
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14520 2769
imp 14521 89
imp 14522 89
imp 618 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 2737 14531
all 14532
imp 14533 89
imp 4446 14534
imp 14535 89
imp 14536 89
imp 368 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 14545 3778
imp 4434 14546
imp 4382 14547
all 14548
all 14549
all 14550
ind 3784
= 1870 51
imp 1872 14553
= 1944 51
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 1943 14559
imp 14560 89
imp 1878 14561
imp 14562 89
imp 14554 14563
imp 14564 89
imp 4512 14565
imp 14566 258
imp 14566 89
imp 14568 1003
imp 14569 89
imp 14567 14570
imp 14571 89
imp 2737 3743
all 14573
imp 14574 89
imp 2099 14575
imp 14576 89
imp 14577 89
imp 368 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 258
imp 4562 3727
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 2769
imp 14593 89
imp 14594 89
imp 618 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 2737 14603
all 14604
imp 14605 89
imp 2099 14606
imp 14607 89
imp 14608 89
imp 368 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 258
all 14618
imp 2813 3727
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 2769
imp 14625 89
imp 14626 89
imp 618 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 2737 14635
all 14636
imp 14637 89
imp 2099 14638
imp 14639 89
imp 14640 89
imp 368 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14649 258
all 14650
all 14651
= 3709 2819
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 14659 2841
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 202 14664
imp 14665 89
imp 2814 14666
imp 14667 89
imp 14668 89
imp 2813 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 2769
imp 14675 89
imp 14676 89
imp 618 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 2737 14685
all 14686
imp 14687 89
imp 2099 14688
imp 14689 89
imp 14690 89
imp 368 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 258
all 14700
all 14701
all 14702
spec 2886 248 3969
spec 14703 0 14704
spec 14652 137 14705
spec 14619 122 14706
spec 14587 5 14707
mp 14545 14708 3969
subst 1271 5 51 14709 4686
mp 14567 3969 3969
intro 14711
intro 14712
mp 14571 3969 14713
intro 14714
dne 14715
mp 14566 14716 4705
subst 260 1 51 14717 4708
subst 4695 51 1 14718 4730
subst 4540 51 5 14710 14719
intro 14720
mp 4511 14721 5075
intro 14722
imp 2639 1173
imp 2639 89
imp 14725 1176
imp 14726 89
imp 14724 14727
imp 14728 89
subst 14729 17 51 3969 3969
mp 14572 14723 14730
intro 14731
mp 2829 14732 5140
intro 14733
intro 14734
intro 14735
intro 14736
gen 14737
gen 14738
gen 14739
mp 14551 14552 14740
imp 5592 3727
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 2769
imp 14747 89
imp 14748 89
imp 618 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 5577 14757
all 14758
imp 14759 89
imp 5573 14760
imp 14761 89
imp 14762 89
imp 368 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 5637 3727
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 5644
imp 14777 89
imp 14778 89
imp 14771 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 5690 3727
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 2769
imp 14792 89
imp 14793 89
imp 618 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 5675 14802
all 14803
imp 14804 89
imp 5671 14805
imp 14806 89
imp 14807 89
imp 368 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 5755 3727
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 14821 2769
imp 14822 89
imp 14823 89
imp 618 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 5740 14832
all 14833
imp 14834 89
imp 5736 14835
imp 14836 89
imp 14837 89
imp 368 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 5821 3727
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 2769
imp 14852 89
imp 14853 89
imp 618 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 5805 14862
all 14863
imp 14864 89
imp 5801 14865
imp 14866 89
imp 14867 89
imp 368 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 5866 3727
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 3009
imp 14882 89
imp 14883 89
imp 14876 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 14846 14892
imp 2891 14757
all 14894
imp 14895 89
imp 2126 14896
imp 14897 89
imp 14898 89
imp 368 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 5913 3727
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 14912 2769
imp 14913 89
imp 14914 89
imp 618 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 2950 14923
all 14924
imp 14925 89
imp 2946 14926
imp 14927 89
imp 14928 89
imp 368 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 5958 3727
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14942 3009
imp 14943 89
imp 14944 89
imp 14937 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14907 14953
all 14954
imp 5983 3727
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 2769
imp 14961 89
imp 14962 89
imp 618 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 2891 14971
all 14972
imp 14973 89
imp 2126 14974
imp 14975 89
imp 14976 89
imp 368 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 6021 3727
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14990 2769
imp 14991 89
imp 14992 89
imp 618 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 2950 15001
all 15002
imp 15003 89
imp 2946 15004
imp 15005 89
imp 15006 89
imp 368 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 6058 3727
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 3009
imp 15021 89
imp 15022 89
imp 15015 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 14985 15031
all 15032
all 15033
imp 3040 3727
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 2769
imp 15040 89
imp 15041 89
imp 618 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 2891 15050
all 15051
imp 15052 89
imp 2126 15053
imp 15054 89
imp 15055 89
imp 368 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 3173 3727
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 3009
imp 15070 89
imp 15071 89
imp 3757 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15064 15080
all 15081
all 15082
all 15083
= 3709 3044
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 2841
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 202 15096
imp 15097 89
imp 2814 15098
imp 15099 89
imp 15100 89
imp 3040 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 2769
imp 15107 89
imp 15108 89
imp 618 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 2891 15117
all 15118
imp 15119 89
imp 2126 15120
imp 15121 89
imp 15122 89
imp 368 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
= 3709 3111
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 2841
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 202 15143
imp 15144 89
imp 2814 15145
imp 15146 89
imp 15147 89
imp 3106 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 2769
imp 15154 89
imp 15155 89
imp 618 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 2950 15164
all 15165
imp 15166 89
imp 2946 15167
imp 15168 89
imp 15169 89
imp 368 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
= 3709 3176
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 15185 2841
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 202 15190
imp 15191 89
imp 2814 15192
imp 15193 89
imp 15194 89
imp 3173 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 3009
imp 15201 89
imp 15202 89
imp 15178 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15131 15211
all 15212
all 15213
all 15214
all 15215
spec 3215 248 3969
spec 15216 0 15217
spec 15084 664 15218
spec 15034 657 15219
spec 14955 388 15220
spec 14893 122 15221
mp 14816 15222 3969
+ 248 1142
+ 2649 1144
= 15224 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 6333
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 6296 15237
imp 15238 89
imp 6295 15239
imp 15240 89
imp 6356 11058
imp 15242 258
imp 15242 89
imp 15244 1003
imp 15245 89
imp 15243 15246
imp 15247 89
imp 15248 89
all 15249
spec 3637 137 3969
imp 6567 14923
all 15252
imp 15253 89
imp 6563 15254
imp 15255 89
imp 15256 89
imp 368 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 6769 3727
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 2769
imp 15271 89
imp 15272 89
imp 618 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 6701 15281
all 15282
imp 15283 89
imp 6754 15284
imp 15285 89
imp 15286 89
imp 368 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
= 1870 657
imp 1872 15296
= 1944 664
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 1943 15302
imp 15303 89
imp 1878 15304
imp 15305 89
imp 15297 15306
imp 15307 89
imp 6813 15308
imp 15309 258
imp 15309 89
imp 15311 1003
imp 15312 89
imp 15310 15313
imp 15314 89
imp 15315 6840
imp 15295 15316
imp 6741 15317
imp 6680 15318
imp 6956 3727
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 15324 2769
imp 15325 89
imp 15326 89
imp 618 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 6888 15335
all 15336
imp 15337 89
imp 6940 15338
imp 15339 89
imp 15340 89
imp 368 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
= 1870 664
imp 1872 15350
= 1944 835
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 1943 15356
imp 15357 89
imp 1878 15358
imp 15359 89
imp 15351 15360
imp 15361 89
imp 7000 15362
imp 15363 258
imp 15363 89
imp 15365 1003
imp 15366 89
imp 15364 15367
imp 15368 89
imp 15369 3623
imp 15349 15370
imp 6928 15371
imp 6867 15372
all 15373
imp 7136 3727
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 2769
imp 15380 89
imp 15381 89
imp 618 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 7068 15390
all 15391
imp 15392 89
imp 7120 15393
imp 15394 89
imp 15395 89
imp 368 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 3778
imp 7108 15405
imp 7048 15406
all 15407
all 15408
spec 15409 388 3969
spec 15374 122 15410
spec 15319 1 15411
mp 6657 15412 7208
mp 6634 15413 3969
mp 15265 15414 3969
mp 15248 15415 3969
mp 6496 6547 15416
mp 6427 6489 15417
imp 7248 12977
imp 15419 7263
imp 15419 89
imp 15421 7266
imp 15422 89
imp 15420 15423
imp 15424 89
imp 15309 1173
imp 15311 1176
imp 15427 89
imp 15426 15428
imp 15429 89
imp 15242 7305
imp 15244 7307
imp 15432 89
imp 15431 15433
imp 15434 89
= 1870 6428
imp 1872 15436
= 1944 6455
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 1943 15442
imp 15443 89
imp 1878 15444
imp 15445 89
imp 15437 15446
imp 15447 89
imp 7325 15448
imp 15449 258
imp 15449 89
imp 15451 1003
imp 15452 89
imp 15450 15453
imp 15454 89
imp 15455 7352
imp 15435 15456
imp 15430 15457
imp 7284 15458
imp 7299 15459
imp 15363 2829
imp 15365 2832
imp 15462 89
imp 15461 15463
imp 15464 89
= 1870 6455
imp 1872 15466
= 1944 7379
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 1943 15472
imp 15473 89
imp 1878 15474
imp 15475 89
imp 15467 15476
imp 15477 89
imp 7391 15478
imp 15479 258
imp 15479 89
imp 15481 1003
imp 15482 89
imp 15480 15483
imp 15484 89
imp 15485 3419
imp 15430 15486
imp 15465 15487
imp 7299 15488
imp 7371 15489
all 15490
= 1870 835
imp 1872 15492
= 1944 868
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 1943 15498
imp 15499 89
imp 1878 15500
imp 15501 89
imp 15493 15502
imp 15503 89
imp 7446 15504
imp 15505 2829
imp 15505 89
imp 15507 2832
imp 15508 89
imp 15506 15509
imp 15510 89
imp 15363 1173
imp 15365 1176
imp 15513 89
imp 15512 15514
imp 15515 89
= 1870 7379
imp 1872 15517
= 1944 7474
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
imp 1943 15523
imp 15524 89
imp 1878 15525
imp 15526 89
imp 15518 15527
imp 15528 89
imp 7486 15529
imp 15530 258
imp 15530 89
imp 15532 1003
imp 15533 89
imp 15531 15534
imp 15535 89
imp 15536 3419
imp 15516 15537
imp 15511 15538
imp 7371 15539
imp 7432 15540
all 15541
all 15542
= 1870 868
imp 1872 15544
= 1944 2951
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 1943 15550
imp 15551 89
imp 1878 15552
imp 15553 89
imp 15545 15554
imp 15555 89
imp 7542 15556
imp 15557 2829
imp 15557 89
imp 15559 2832
imp 15560 89
imp 15558 15561
imp 15562 89
= 1870 7563
imp 1872 15564
= 1944 7566
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 1943 15570
imp 15571 89
imp 1878 15572
imp 15573 89
imp 15565 15574
imp 15575 89
imp 7578 15576
imp 15577 258
imp 15577 89
imp 15579 1003
imp 15580 89
imp 15578 15581
imp 15582 89
imp 15583 3419
imp 3678 15584
imp 15563 15585
imp 3305 15586
imp 7528 15587
all 15588
all 15589
all 15590
spec 3707 388 3969
spec 15591 137 15592
spec 15543 1 15593
spec 15491 17 15594
spec 15460 657 15595
mp 7284 15596 7709
mp 3291 15597 7739
mp 15248 15598 3969
mp 3658 15599 3969
imp 2639 7743
imp 14725 7745
imp 15602 89
imp 15601 15603
imp 15604 89
subst 15605 835 3376 3969 3969
mp 15425 15600 15606
mp 7221 7234 15607
mp 6418 15418 15608
subst 6406 322 664 6410 15609
subst 6396 657 657 6398 15610
mp 6388 3969 15611
intro 15612
gen 15613
mp 15250 15251 15614
intro 15615
dne 15616
intro 15617
+ 248 1159
+ 2649 1161
= 15619 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 15627 7802
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 7765 15632
imp 15633 89
imp 7764 15634
imp 15635 89
imp 3652 258
imp 3654 1003
imp 15638 89
imp 15637 15639
imp 15640 89
imp 15636 15641
imp 7712 15642
imp 7730 15643
imp 2647 15644
spec 2678 122 3969
spec 15645 5 15646
mp 2647 15647 3969
mp 2495 15648 3969
mp 7763 15649 3969
mp 15241 15650 3969
mp 3678 15618 15651
intro 15652
imp 3717 7840
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 202 15658
imp 15659 89
imp 7829 15660
imp 15661 89
subst 15662 1 122 7947 3969
mp 15241 15653 15663
intro 15664
mp 3726 3969 3969
intro 15666
intro 15667
mp 14772 3969 15668
intro 15669
dne 15670
mp 3726 15665 15671
intro 15672
mp 14772 3969 7961
intro 15674
dne 15675
mp 5637 15673 15676
intro 15677
mp 14773 15678 3969
mp 6293 3969 15679
intro 15680
gen 15681
mp 14775 3969 15682
intro 15683
dne 15684
intro 15685
mp 14777 3969 7977
intro 15687
dne 15688
mp 5643 15686 15689
intro 15690
mp 14776 3969 3969
intro 15692
intro 15693
mp 14777 3969 15694
intro 15695
dne 15696
mp 14776 15691 15697
intro 15698
mp 14778 3969 3969
intro 15700
intro 15701
mp 14780 3969 15702
intro 15703
dne 15704
mp 14778 15699 15705
intro 15706
mp 14771 3969 3969
intro 15708
intro 15709
mp 14780 3969 15710
intro 15711
dne 15712
mp 14771 15707 15713
intro 15714
mp 14781 15715 3969
mp 6284 3969 15716
intro 15717
gen 15718
mp 14783 3969 15719
intro 15720
dne 15721
mp 6275 3969 15722
intro 15723
gen 15724
mp 14786 15223 15725
intro 15726
dne 15727
intro 15728
mp 1848 15729 8026
intro 15730
mp 266 15731 8034
intro 15732
mp 3223 15733 8073
intro 15734
mp 5225 15735 8081
intro 15736
mp 5224 15737 8089
intro 15738
mp 5228 15739 8097
intro 15740
mp 5209 15741 8105
intro 15742
mp 5231 15743 3969
mp 5557 3969 15744
intro 15745
gen 15746
mp 5233 3969 15747
intro 15748
dne 15749
mp 5548 3969 15750
intro 15751
gen 15752
mp 5236 5540 15753
intro 15754
dne 15755
intro 15756
intro 15757
intro 15758
intro 15759
gen 15760
gen 15761
gen 15762
intro 15763
gen 15764
mp 14515 14741 15765
intro 15766
gen 15767
gen 15768
mp 3788 14493 15769
intro 15770
mp 3653 3969 3969
intro 15772
intro 15773
mp 3657 3969 15774
intro 15775
dne 15776
mp 3652 15777 11647
subst 1252 17 51 15778 8336
mp 3673 3969 3969
intro 15780
intro 15781
mp 3677 3969 15782
intro 15783
dne 15784
mp 3672 15785 11647
subst 1271 5 51 15786 4686
mp 3693 3969 3969
intro 15788
intro 15789
mp 3697 3969 15790
intro 15791
dne 15792
mp 3692 15793 8449
subst 260 1 51 15794 4708
subst 13944 51 1 15795 13975
subst 13738 51 5 15787 15796
subst 8146 51 17 15779 15797
intro 15798
mp 3387 15799 11575
intro 15800
mp 3671 15801 11582
mp 3419 3969 15802
intro 15803
mp 3675 3969 3969
intro 15805
intro 15806
mp 3677 3969 15807
intro 15808
dne 15809
= 1870 1868
= 1868 1870
= 1919 1870
imp 15813 89
all 15814
imp 15815 89
= 1919 5
imp 15817 89
all 15818
imp 15819 89
imp 1917 89
imp 15820 15821
spec 199 1868 3969
spec 15822 1870 15823
+ 1869 51
= 15825 1870
spec 15814 51 3969
= 15825 1
= 15825 5057
refl 15825
law 15830
subst 15829 1869 4802 5024 15831
subst 15828 4809 4803 4874 15832
subst 15828 4803 1870 8171 15833
mp 15826 15827 15834
intro 15835
mp 15816 15824 15836
subst 8170 1870 1868 3969 5026
mp 15812 15837 15838
intro 15839
imp 8363 1937
imp 3651 15841
spec 8381 1870 8411
spec 15842 1868 15843
mp 3671 15844 3969
mp 3366 15845 3969
mp 15811 15840 15846
intro 15847
mp 3671 15848 11642
intro 15849
mp 3674 15810 15850
subst 1271 5 248 15851 4686
mp 3695 3969 3969
intro 15853
intro 15854
mp 3697 3969 15855
intro 15856
dne 15857
= 1870 1866
subst 8170 1870 1866 3969 5026
mp 8153 8207 15860
intro 15861
imp 8617 1937
imp 12977 15863
spec 12356 1870 12387
spec 15864 1866 15865
mp 3691 15866 3969
mp 3845 15867 3969
mp 15859 15862 15868
intro 15869
= 51 1866
= 249 1866
imp 15872 89
all 15873
imp 15874 89
spec 8298 1866 8299
+ 248 51
= 15877 1866
spec 15873 51 3969
= 15877 1
= 15877 5057
refl 15877
law 15882
subst 15881 248 4798 5004 15883
subst 15880 4825 4799 4838 15884
subst 15880 4799 1866 14118 15885
mp 15878 15879 15886
intro 15887
mp 15875 15876 15888
spec 12395 1866 12396
mp 3387 15890 3969
mp 3845 15891 3969
mp 15871 15889 15892
intro 15893
mp 3388 3969 15894
mp 3691 15870 15895
intro 15896
mp 3694 15858 15897
subst 260 1 248 15898 4708
subst 13747 248 1 15899 13780
subst 13738 248 5 15852 15900
subst 8146 51 17 15779 15901
intro 15902
mp 3845 15903 12307
mp 3419 3969 15904
intro 15905
mp 8139 15804 15906
intro 15907
dne 15908
mp 3419 3969 15909
intro 15910
spec 15842 1866 15843
mp 3671 15912 3969
mp 3825 15913 3969
mp 15859 15862 15914
intro 15915
spec 8419 1866 8420
mp 3352 15917 3969
mp 3825 15918 3969
mp 15871 15889 15919
intro 15920
mp 3353 3969 15921
mp 3671 15916 15922
intro 15923
mp 3674 15810 15924
subst 1271 5 248 15925 4686
spec 15864 1868 15865
mp 3691 15927 3969
mp 3401 15928 3969
mp 15811 15840 15929
intro 15930
mp 3691 15931 12402
intro 15932
mp 3694 15858 15933
subst 260 1 248 15934 4708
subst 13747 248 1 15935 13780
subst 13738 248 5 15926 15936
subst 8146 51 17 15779 15937
intro 15938
mp 3401 15939 12931
mp 3419 3969 15940
intro 15941
mp 8138 15911 15942
intro 15943
dne 15944
mp 3419 3969 15945
intro 15946
mp 3672 15785 12943
subst 1271 5 51 15948 4686
mp 3692 15793 11647
subst 260 1 51 15950 4708
subst 13944 51 1 15951 13975
subst 13738 51 5 15949 15952
subst 8146 51 17 15779 15953
intro 15954
mp 3691 15955 13164
mp 3419 3969 15956
intro 15957
mp 3353 15947 15958
intro 15959
dne 15960
intro 15961
mp 3651 15962 13176
mp 3419 3969 15963
intro 15964
mp 3655 3969 3969
intro 15966
intro 15967
mp 3657 3969 15968
intro 15969
dne 15970
imp 8219 1937
imp 11058 15972
spec 8254 1870 8285
spec 15973 1868 15974
mp 3651 15975 3969
mp 3332 15976 3969
mp 15811 15840 15977
intro 15978
mp 3651 15979 13190
intro 15980
mp 3654 15971 15981
subst 1252 17 248 15982 8336
subst 12332 248 1 15899 12453
subst 8345 51 5 15787 15984
subst 8146 248 17 15983 15985
intro 15986
mp 3845 15987 13305
intro 15988
mp 3671 15989 11582
mp 3419 3969 15990
intro 15991
subst 8439 51 1 15795 8600
subst 8345 248 5 15852 15993
subst 8146 248 17 15983 15994
intro 15995
mp 3387 15996 13452
mp 3419 3969 15997
intro 15998
mp 8139 15992 15999
intro 16000
dne 16001
mp 3419 3969 16002
intro 16003
subst 8439 51 1 15951 8600
subst 8345 248 5 15926 16005
subst 8146 248 17 15983 16006
intro 16007
mp 3691 16008 13631
mp 3419 3969 16009
intro 16010
mp 8138 16004 16011
intro 16012
dne 16013
mp 3419 3969 16014
intro 16015
subst 12332 248 1 15935 12453
subst 8345 51 5 15949 16017
subst 8146 248 17 15983 16018
intro 16019
mp 3401 16020 13708
mp 3419 3969 16021
intro 16022
mp 3353 16016 16023
intro 16024
dne 16025
mp 3419 3969 16026
intro 16027
mp 8137 15965 16028
intro 16029
dne 16030
mp 3419 3969 16031
intro 16032
spec 15973 1866 15974
mp 3651 16034 3969
mp 3805 16035 3969
mp 15859 15862 16036
intro 16037
spec 8324 1866 8325
mp 3318 16039 3969
mp 3805 16040 3969
mp 15871 15889 16041
intro 16042
mp 3319 3969 16043
mp 3651 16038 16044
intro 16045
mp 3654 15971 16046
subst 1252 17 248 16047 8336
subst 8345 51 5 15787 16017
subst 8146 248 17 16048 16049
intro 16050
mp 3401 16051 13879
intro 16052
mp 3671 16053 11582
mp 3419 3969 16054
intro 16055
subst 8345 248 5 15852 16005
subst 8146 248 17 16048 16057
intro 16058
mp 3691 16059 13928
mp 3419 3969 16060
intro 16061
mp 8139 16056 16062
intro 16063
dne 16064
mp 3419 3969 16065
intro 16066
subst 8345 248 5 15926 15993
subst 8146 248 17 16048 16068
intro 16069
mp 3387 16070 14087
mp 3419 3969 16071
intro 16072
mp 8138 16067 16073
intro 16074
dne 16075
mp 3419 3969 16076
intro 16077
subst 8345 51 5 15949 15984
subst 8146 248 17 16048 16079
intro 16080
mp 3845 16081 14159
mp 3419 3969 16082
intro 16083
mp 3353 16078 16084
intro 16085
dne 16086
mp 3419 3969 16087
intro 16088
mp 8136 16033 16089
intro 16090
dne 16091
mp 3419 3969 16092
intro 16093
mp 3652 15777 14176
subst 1252 17 51 16095 8336
subst 13738 51 5 15787 15952
subst 8146 51 17 16096 16097
intro 16098
mp 3691 16099 14269
intro 16100
mp 3671 16101 11582
mp 3419 3969 16102
intro 16103
subst 13738 248 5 15852 15936
subst 8146 51 17 16096 16105
intro 16106
mp 3401 16107 14311
mp 3419 3969 16108
intro 16109
mp 8139 16104 16110
intro 16111
dne 16112
mp 3419 3969 16113
intro 16114
subst 13738 248 5 15926 15900
subst 8146 51 17 16096 16116
intro 16117
mp 3845 16118 14356
mp 3419 3969 16119
intro 16120
mp 8138 16115 16121
intro 16122
dne 16123
mp 3419 3969 16124
intro 16125
subst 13738 51 5 15949 15796
subst 8146 51 17 16096 16127
intro 16128
mp 3387 16129 14425
mp 3419 3969 16130
intro 16131
mp 3353 16126 16132
intro 16133
dne 16134
mp 3419 3969 16135
intro 16136
mp 3319 16094 16137
intro 16138
dne 16139
intro 16140
intro 16141
intro 16142
intro 16143
intro 16144
gen 16145
gen 16146
gen 16147
gen 16148
gen 16149
mp 3708 15771 16150
intro 16151
imp 2639 14449
imp 14725 14451
imp 16154 89
imp 16153 16155
imp 16156 89
spec 3635 248 3969
mp 2639 3969 3969
intro 16159
dne 16160
intro 16161
mp 16153 3969 16162
mp 16154 16163 14464
intro 16164
mp 16157 16158 16165
intro 16166
mp 3637 3969 16167
intro 16168
imp 2639 4499
imp 14725 14472
imp 16171 89
imp 16170 16172
imp 16173 89
spec 3635 51 3969
mp 16170 3969 14480
mp 16171 16176 16162
intro 16177
mp 16174 16175 16178
intro 16179
mp 3637 3969 16180
intro 16181
mp 14725 16169 16182
intro 16183
dne 16184
gen 16185
mp 3638 16152 16186
intro 16187
imp 4330 3566
all 16189
imp 16190 89
imp 4356 16191
imp 16192 89
imp 16193 89
imp 368 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16202 3624
imp 4344 16203
imp 4309 16204
all 16205
all 16206
all 16207
imp 3630 16208
all 16209
imp 4461 3550
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16215 2769
imp 16216 89
imp 16217 89
imp 618 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 2737 16226
all 16227
imp 16228 89
imp 4446 16229
imp 16230 89
imp 16231 89
imp 368 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16240 3624
imp 4434 16241
imp 4382 16242
all 16243
all 16244
all 16245
ind 3630
= 1868 51
imp 1872 16248
= 1924 51
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 1923 16254
imp 16255 89
imp 1878 16256
imp 16257 89
imp 16249 16258
imp 16259 89
imp 4512 16260
imp 16261 258
imp 16261 89
imp 16263 1003
imp 16264 89
imp 16262 16265
imp 16266 89
imp 2737 3566
all 16268
imp 16269 89
imp 2099 16270
imp 16271 89
imp 16272 89
imp 368 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16281 258
imp 4562 3550
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 2769
imp 16288 89
imp 16289 89
imp 618 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
all 16296
imp 16297 89
imp 2737 16298
all 16299
imp 16300 89
imp 2099 16301
imp 16302 89
imp 16303 89
imp 368 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 258
all 16313
imp 2813 3550
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 2769
imp 16320 89
imp 16321 89
imp 618 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 2737 16330
all 16331
imp 16332 89
imp 2099 16333
imp 16334 89
imp 16335 89
imp 368 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 258
all 16345
all 16346
spec 4678 51 4679
spec 16347 137 16348
spec 16314 122 16349
spec 16282 5 16350
mp 16240 16351 3969
subst 1271 5 51 16352 4686
mp 16262 3969 3969
intro 16354
intro 16355
mp 16266 3969 16356
intro 16357
dne 16358
mp 16261 16359 4705
subst 260 1 51 16360 4708
subst 4695 51 1 16361 4730
subst 4540 51 5 16353 16362
intro 16363
mp 4511 16364 5075
intro 16365
imp 1896 1935
imp 16367 1173
imp 16367 89
imp 16369 1176
imp 16370 89
imp 16368 16371
imp 16372 89
subst 16373 17 51 3969 3969
mp 16267 16366 16374
intro 16375
mp 2829 16376 5140
intro 16377
intro 16378
intro 16379
intro 16380
gen 16381
gen 16382
gen 16383
mp 16246 16247 16384
imp 5592 3550
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 2769
imp 16391 89
imp 16392 89
imp 618 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 5577 16401
all 16402
imp 16403 89
imp 5573 16404
imp 16405 89
imp 16406 89
imp 368 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 5637 3550
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 5644
imp 16421 89
imp 16422 89
imp 16415 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 5690 3550
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 16435 2769
imp 16436 89
imp 16437 89
imp 618 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 5675 16446
all 16447
imp 16448 89
imp 5671 16449
imp 16450 89
imp 16451 89
imp 368 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 5755 3550
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 2769
imp 16466 89
imp 16467 89
imp 618 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 5740 16476
all 16477
imp 16478 89
imp 5736 16479
imp 16480 89
imp 16481 89
imp 368 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 5821 3550
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16495 2769
imp 16496 89
imp 16497 89
imp 618 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
all 16504
imp 16505 89
imp 5805 16506
all 16507
imp 16508 89
imp 5801 16509
imp 16510 89
imp 16511 89
imp 368 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 5866 3550
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 3009
imp 16526 89
imp 16527 89
imp 16520 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16490 16536
imp 2891 16401
all 16538
imp 16539 89
imp 2126 16540
imp 16541 89
imp 16542 89
imp 368 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 5913 3550
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 2769
imp 16557 89
imp 16558 89
imp 618 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
all 16565
imp 16566 89
imp 2950 16567
all 16568
imp 16569 89
imp 2946 16570
imp 16571 89
imp 16572 89
imp 368 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 5958 3550
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 16586 3009
imp 16587 89
imp 16588 89
imp 16581 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16551 16597
all 16598
imp 5983 3550
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 2769
imp 16605 89
imp 16606 89
imp 618 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 2891 16615
all 16616
imp 16617 89
imp 2126 16618
imp 16619 89
imp 16620 89
imp 368 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 6021 3550
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
imp 16634 2769
imp 16635 89
imp 16636 89
imp 618 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 2950 16645
all 16646
imp 16647 89
imp 2946 16648
imp 16649 89
imp 16650 89
imp 368 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 6058 3550
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 16664 3009
imp 16665 89
imp 16666 89
imp 16659 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16629 16675
all 16676
all 16677
imp 3040 3550
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 2769
imp 16684 89
imp 16685 89
imp 618 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 2891 16694
all 16695
imp 16696 89
imp 2126 16697
imp 16698 89
imp 16699 89
imp 368 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 3173 3550
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 3009
imp 16714 89
imp 16715 89
imp 3580 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16708 16724
all 16725
all 16726
all 16727
spec 6259 51 6260
spec 16728 664 16729
spec 16678 657 16730
spec 16599 388 16731
spec 16537 122 16732
mp 16460 16733 3969
+ 2506 1144
= 6297 16735
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 16742 6333
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 6296 16747
imp 16748 89
imp 6295 16749
imp 16750 89
imp 6356 13285
imp 16752 258
imp 16752 89
imp 16754 1003
imp 16755 89
imp 16753 16756
imp 16757 89
imp 16758 89
all 16759
spec 3219 137 3969
imp 6567 16567
all 16762
imp 16763 89
imp 6563 16764
imp 16765 89
imp 16766 89
imp 368 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 6769 3550
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 2769
imp 16781 89
imp 16782 89
imp 618 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 6701 16791
all 16792
imp 16793 89
imp 6754 16794
imp 16795 89
imp 16796 89
imp 368 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
= 1868 657
imp 1872 16806
= 1924 664
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 1923 16812
imp 16813 89
imp 1878 16814
imp 16815 89
imp 16807 16816
imp 16817 89
imp 6813 16818
imp 16819 258
imp 16819 89
imp 16821 1003
imp 16822 89
imp 16820 16823
imp 16824 89
imp 16825 6840
imp 16805 16826
imp 6741 16827
imp 6680 16828
imp 6956 3550
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 16834 2769
imp 16835 89
imp 16836 89
imp 618 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 6888 16845
all 16846
imp 16847 89
imp 6940 16848
imp 16849 89
imp 16850 89
imp 368 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
= 1868 664
imp 1872 16860
= 1924 835
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 1923 16866
imp 16867 89
imp 1878 16868
imp 16869 89
imp 16861 16870
imp 16871 89
imp 7000 16872
imp 16873 258
imp 16873 89
imp 16875 1003
imp 16876 89
imp 16874 16877
imp 16878 89
imp 16879 3623
imp 16859 16880
imp 6928 16881
imp 6867 16882
all 16883
imp 7136 3550
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 16889 2769
imp 16890 89
imp 16891 89
imp 618 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 7068 16900
all 16901
imp 16902 89
imp 7120 16903
imp 16904 89
imp 16905 89
imp 368 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 3624
imp 7108 16915
imp 7048 16916
all 16917
all 16918
spec 16919 388 3969
spec 16884 122 16920
spec 16829 1 16921
mp 6657 16922 7208
mp 6634 16923 3969
mp 16775 16924 3969
mp 16758 16925 3969
mp 6496 6547 16926
mp 6427 6489 16927
imp 7248 12470
imp 16929 7263
imp 16929 89
imp 16931 7266
imp 16932 89
imp 16930 16933
imp 16934 89
imp 16819 1173
imp 16821 1176
imp 16937 89
imp 16936 16938
imp 16939 89
imp 16752 7305
imp 16754 7307
imp 16942 89
imp 16941 16943
imp 16944 89
= 1868 6428
imp 1872 16946
= 1924 6455
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 1923 16952
imp 16953 89
imp 1878 16954
imp 16955 89
imp 16947 16956
imp 16957 89
imp 7325 16958
imp 16959 258
imp 16959 89
imp 16961 1003
imp 16962 89
imp 16960 16963
imp 16964 89
imp 16965 7352
imp 16945 16966
imp 16940 16967
imp 7284 16968
imp 7299 16969
imp 16873 2829
imp 16875 2832
imp 16972 89
imp 16971 16973
imp 16974 89
= 1868 6455
imp 1872 16976
= 1924 7379
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
imp 1923 16982
imp 16983 89
imp 1878 16984
imp 16985 89
imp 16977 16986
imp 16987 89
imp 7391 16988
imp 16989 258
imp 16989 89
imp 16991 1003
imp 16992 89
imp 16990 16993
imp 16994 89
imp 16995 3419
imp 16940 16996
imp 16975 16997
imp 7299 16998
imp 7371 16999
all 17000
= 1868 835
imp 1872 17002
= 1924 868
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 1923 17008
imp 17009 89
imp 1878 17010
imp 17011 89
imp 17003 17012
imp 17013 89
imp 7446 17014
imp 17015 2829
imp 17015 89
imp 17017 2832
imp 17018 89
imp 17016 17019
imp 17020 89
imp 16873 1173
imp 16875 1176
imp 17023 89
imp 17022 17024
imp 17025 89
= 1868 7379
imp 1872 17027
= 1924 7474
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 1923 17033
imp 17034 89
imp 1878 17035
imp 17036 89
imp 17028 17037
imp 17038 89
imp 7486 17039
imp 17040 258
imp 17040 89
imp 17042 1003
imp 17043 89
imp 17041 17044
imp 17045 89
imp 17046 3419
imp 17026 17047
imp 17021 17048
imp 7371 17049
imp 7432 17050
all 17051
all 17052
= 1868 868
imp 1872 17054
= 1924 2951
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 1923 17060
imp 17061 89
imp 1878 17062
imp 17063 89
imp 17055 17064
imp 17065 89
imp 7542 17066
imp 17067 2829
imp 17067 89
imp 17069 2832
imp 17070 89
imp 17068 17071
imp 17072 89
= 1868 7563
imp 1872 17074
= 1924 7566
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 1923 17080
imp 17081 89
imp 1878 17082
imp 17083 89
imp 17075 17084
imp 17085 89
imp 7578 17086
imp 17087 258
imp 17087 89
imp 17089 1003
imp 17090 89
imp 17088 17091
imp 17092 89
imp 17093 3419
imp 3373 17094
imp 17073 17095
imp 3305 17096
imp 7528 17097
all 17098
all 17099
all 17100
spec 3428 388 3969
spec 17101 137 17102
spec 17053 1 17103
spec 17001 17 17104
spec 16970 657 17105
mp 7284 17106 7709
mp 3291 17107 7739
mp 16758 17108 3969
mp 3339 17109 3969
imp 16367 7743
imp 16369 7745
imp 17112 89
imp 17111 17113
imp 17114 89
subst 17115 835 3376 3969 3969
mp 16935 17110 17116
mp 7221 7234 17117
mp 6418 16928 17118
subst 6406 322 664 6410 17119
subst 6396 657 657 6398 17120
mp 6388 3969 17121
intro 17122
gen 17123
mp 16760 16761 17124
intro 17125
dne 17126
intro 17127
+ 2506 1161
= 7766 17129
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 7802
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 7765 17141
imp 17142 89
imp 7764 17143
imp 17144 89
imp 3333 258
imp 3335 1003
imp 17147 89
imp 17146 17148
imp 17149 89
imp 17145 17150
imp 7712 17151
imp 7730 17152
imp 2575 17153
spec 2617 122 3969
spec 17154 5 17155
mp 2575 17156 3969
mp 2495 17157 3969
mp 7763 17158 3969
mp 16751 17159 3969
mp 3373 17128 17160
intro 17161
imp 3540 7840
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 202 17167
imp 17168 89
imp 7829 17169
imp 17170 89
subst 17171 1 122 7947 3969
mp 16751 17162 17172
intro 17173
mp 3549 3969 3969
intro 17175
intro 17176
mp 16416 3969 17177
intro 17178
dne 17179
mp 3549 17174 17180
intro 17181
mp 16416 3969 7961
intro 17183
dne 17184
mp 5637 17182 17185
intro 17186
mp 16417 17187 3969
mp 6293 3969 17188
intro 17189
gen 17190
mp 16419 3969 17191
intro 17192
dne 17193
intro 17194
mp 16421 3969 7977
intro 17196
dne 17197
mp 5643 17195 17198
intro 17199
mp 16420 3969 3969
intro 17201
intro 17202
mp 16421 3969 17203
intro 17204
dne 17205
mp 16420 17200 17206
intro 17207
mp 16422 3969 3969
intro 17209
intro 17210
mp 16424 3969 17211
intro 17212
dne 17213
mp 16422 17208 17214
intro 17215
mp 16415 3969 3969
intro 17217
intro 17218
mp 16424 3969 17219
intro 17220
dne 17221
mp 16415 17216 17222
intro 17223
mp 16425 17224 3969
mp 6284 3969 17225
intro 17226
gen 17227
mp 16427 3969 17228
intro 17229
dne 17230
mp 6275 3969 17231
intro 17232
gen 17233
mp 16430 16734 17234
intro 17235
dne 17236
intro 17237
mp 1848 17238 8026
intro 17239
mp 266 17240 8034
intro 17241
mp 3223 17242 8073
intro 17243
mp 5225 17244 8081
intro 17245
mp 5224 17246 8089
intro 17247
mp 5228 17248 8097
intro 17249
mp 5209 17250 8105
intro 17251
mp 5231 17252 3969
mp 5557 3969 17253
intro 17254
gen 17255
mp 5233 3969 17256
intro 17257
dne 17258
mp 5548 3969 17259
intro 17260
gen 17261
mp 5236 5540 17262
intro 17263
dne 17264
intro 17265
intro 17266
intro 17267
intro 17268
gen 17269
gen 17270
gen 17271
intro 17272
gen 17273
mp 16210 16385 17274
intro 17275
gen 17276
gen 17277
mp 3634 16188 17278
intro 17279
= 179 706
imp 17281 89
all 17282
imp 17283 89
imp 17284 3480
all 17285
all 17286
imp 2931 1592
imp 17287 17288
all 17289
imp 3500 17290
all 17291
imp 372 3224
all 17293
all 17294
imp 2794 1592
imp 17295 17296
all 17297
ind 3500
imp 2737 2917
all 17300
imp 17301 89
imp 2099 17302
imp 17303 89
imp 17304 89
imp 368 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 258
= 2951 2745
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
imp 2743 17319
imp 17320 89
imp 17321 2769
imp 17322 89
imp 17323 89
imp 618 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 2737 17332
all 17333
imp 17334 89
imp 2099 17335
imp 17336 89
imp 17337 89
imp 368 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17346 258
all 17347
spec 2797 17 3969
spec 17348 5 17349
spec 17314 1 17350
mp 2794 17351 3969
subst 260 1 51 17352 4708
+ 51 1599
+ 51 1300
= 17354 17355
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
+ 51 69
+ 51 70
= 17363 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 312 258
= 1273 51
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
imp 532 17377
imp 17378 89
imp 344 17379
imp 17380 89
imp 17372 17381
imp 17382 89
imp 17383 258
all 17384
imp 253 17385
imp 17371 17386
= 17363 1555
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17383 1271
all 17395
imp 196 17396
imp 17394 17397
all 17398
spec 1580 51 3969
spec 17399 51 17400
spec 17387 248 17401
+ 17 1599
= 17403 2221
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
spec 1445 248 3969
spec 17410 51 17411
mp 17362 17402 17412
+ 248 0
= 17414 248
spec 1835 0 3969
= 17414 1
subst 1003 248 4798 5004 14463
= 17414 13148
refl 17414
law 17420
subst 17419 248 4798 5004 17421
subst 17417 4974 4798 4978 17422
subst 17417 4798 248 17418 17423
mp 17415 17416 17424
intro 17425
mp 1837 17413 17426
subst 1592 51 1 17353 17427
intro 17428
intro 17429
gen 17430
mp 17298 17299 17431
s 708
* 17433 5
s 17434
= 810 17435
imp 17436 89
all 17437
imp 17438 89
* 1 17435
+ 17440 122
= 17 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17439 17446
imp 17447 89
= 7 934
imp 17449 89
all 17450
imp 17451 89
imp 17452 4420
all 17453
imp 17454 89
imp 17448 17455
imp 17456 89
imp 17457 89
imp 368 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
* 4326 5
s 17467
= 707 17468
imp 17469 89
all 17470
imp 17471 89
* 1 17468
+ 17473 137
= 17 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17472 17479
imp 17480 89
= 7 835
imp 17482 89
all 17483
imp 17484 89
imp 17485 5282
all 17486
imp 17487 89
imp 17481 17488
imp 17489 89
imp 17490 89
imp 368 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 3173 3009
imp 17500 89
imp 17501 89
imp 17499 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17466 17510
imp 2891 2978
all 17512
imp 17513 89
imp 2126 17514
imp 17515 89
imp 17516 89
imp 368 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 2950 5195
all 17526
imp 17527 89
imp 2946 17528
imp 17529 89
imp 17530 89
imp 368 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
* 706 664
s 17540
= 7 17541
imp 17542 89
all 17543
imp 17544 89
* 1 17541
+ 17546 5
= 835 17547
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 17545 17552
imp 17553 89
imp 17554 3009
imp 17555 89
imp 17556 89
imp 17539 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17525 17565
all 17566
= 2817 2899
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
imp 2897 17572
imp 17573 89
imp 17574 2769
imp 17575 89
imp 17576 89
imp 618 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 2891 17585
all 17586
imp 17587 89
imp 2126 17588
imp 17589 89
imp 17590 89
imp 368 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
= 3041 2960
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 2957 17604
imp 17605 89
imp 17606 2769
imp 17607 89
imp 17608 89
imp 618 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 2950 17617
all 17618
imp 17619 89
imp 2946 17620
imp 17621 89
imp 17622 89
imp 368 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
= 868 3000
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
imp 2998 17636
imp 17637 89
imp 17638 3009
imp 17639 89
imp 17640 89
imp 17631 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 17599 17649
all 17650
all 17651
spec 3024 122 3969
spec 17652 17 17653
spec 17567 5 17654
spec 17511 1 17655
mp 2931 17656 3969
imp 1290 1252
= 1301 137
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 1299 17663
imp 17664 89
imp 1295 17665
imp 17666 89
imp 17658 17667
imp 17668 89
imp 17669 258
all 17670
subst 1252 17 59 3969 8336
= 1 158
imp 1290 17673
= 1301 156
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
imp 1299 17679
imp 17680 89
imp 1295 17681
imp 17682 89
imp 17674 17683
imp 17684 89
imp 17685 258
all 17686
imp 1592 17687
imp 17671 17688
spec 3461 5 3969
spec 17689 1 17690
imp 877 3223
imp 2142 17692
all 17693
all 17694
= 810 17468
imp 17696 89
all 17697
imp 17698 89
+ 17473 122
= 17 17700
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
imp 17699 17705
imp 17706 89
imp 17707 17488
imp 17708 89
imp 17709 89
imp 368 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17718 1592
imp 17695 17719
spec 17720 5 3969
imp 731 17692
all 17722
all 17723
imp 885 17692
all 17725
all 17726
imp 17724 17727
= 2951 788
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 786 17733
imp 17734 89
imp 17735 3223
imp 731 17736
all 17737
all 17738
imp 885 17736
all 17740
all 17741
imp 17739 17742
all 17743
spec 3233 388 3969
spec 17744 137 17745
spec 17728 122 17746
mp 4309 17747 3969
mp 3507 17721 17748
mp 2992 17749 3969
mp 3443 17691 17750
spec 1854 1 3969
mp 266 17752 3969
mp 1850 3969 3969
intro 17754
intro 17755
mp 1852 17753 17756
intro 17757
dne 17758
mp 1848 17759 3969
mp 1592 17751 17760
subst 1592 59 17 17672 17761
intro 17762
mp 1848 17763 8026
intro 17764
mp 266 17765 8034
intro 17766
= 707 706
imp 17768 89
all 17769
imp 17770 89
= 3508 708
imp 17772 89
all 17773
imp 17774 89
imp 3173 3223
imp 17775 17776
spec 4308 122 3969
spec 17777 1 17778
spec 102 274 3969
mp 17771 17779 17780
mp 3007 17781 3969
mp 3223 17767 17782
intro 17783
mp 3008 3969 3969
intro 17785
intro 17786
mp 3010 3969 17787
intro 17788
dne 17789
mp 3008 17784 17790
intro 17791
mp 3007 3969 3969
intro 17793
intro 17794
mp 3010 3969 17795
intro 17796
dne 17797
mp 3007 17792 17798
intro 17799
mp 3011 3969 3969
intro 17801
intro 17802
mp 3013 3969 17803
intro 17804
dne 17805
mp 3011 17800 17806
intro 17807
mp 2992 3969 3969
intro 17809
intro 17810
mp 3013 3969 17811
intro 17812
dne 17813
mp 2992 17808 17814
intro 17815
mp 3014 17816 3969
mp 17671 3969 17817
intro 17818
gen 17819
mp 3016 3969 17820
intro 17821
dne 17822
mp 3443 3969 17823
intro 17824
gen 17825
mp 3019 17657 17826
intro 17827
dne 17828
intro 17829
intro 17830
gen 17831
intro 17832
gen 17833
mp 17292 17432 17834
gen 17835
gen 17836
mp 3503 17280 17837
intro 17838
+ 322 1599
= 17840 17355
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
+ 1336 69
= 17848 17364
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
= 1 322
imp 312 17856
= 1273 1336
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
imp 532 17862
imp 17863 89
imp 344 17864
imp 17865 89
imp 17857 17866
imp 17867 89
imp 17868 258
all 17869
imp 253 17870
imp 17855 17871
+ 3376 69
= 17873 1555
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
= 1 1336
imp 312 17881
= 1273 3376
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 532 17887
imp 17888 89
imp 344 17889
imp 17890 89
imp 17882 17891
imp 17892 89
imp 17893 1271
all 17894
imp 196 17895
imp 17880 17896
all 17897
spec 1580 59 3969
spec 17898 51 17899
spec 17872 248 17900
+ 1336 1599
= 17902 2221
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
+ 1639 1300
= 17403 17910
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
refl 59
law 17918
= 17403 17355
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
= 2220 17355
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
+ 137 1599
= 17934 17355
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
+ 13730 1300
= 17902 17942
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 2228 17949
imp 17941 17950
+ 388 1599
= 17952 17355
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
+ 3260 1599
= 17960 17942
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 2228 17967
imp 17959 17968
all 17969
+ 657 1599
+ 137 1300
= 17971 17972
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
* 657 122
+ 17980 1599
+ 156 1300
= 17981 17982
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 2228 17989
imp 17979 17990
all 17991
all 17992
= 17952 17972
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
= 17960 17982
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 2228 18007
imp 18000 18008
all 18009
all 18010
all 18011
spec 3275 248 3969
spec 18012 5 18013
spec 17993 51 18014
spec 17970 1 18015
spec 17951 51 18016
imp 3441 89
all 18018
imp 1574 89
all 18020
imp 18021 89
spec 1288 5 3969
spec 18022 248 18023
= 17952 2221
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
spec 17670 1 3969
mp 3441 18032 3969
= 17403 17972
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
+ 122 1300
= 17403 18041
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 2228 18048
all 18049
spec 1109 248 3969
spec 18050 1 18051
spec 18049 17 18052
+ 388 1300
= 17403 18054
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 17669 18061
imp 312 2489
= 1273 388
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 532 18068
imp 18069 89
imp 344 18070
imp 18071 89
imp 18063 18072
imp 18073 89
+ 657 433
= 1040 18075
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 18074 18082
all 18083
spec 1387 17 3969
spec 18084 248 18085
spec 18062 1 18086
mp 3441 18087 3969
mp 18040 18053 18088
subst 18031 1 51 18033 18089
mp 17941 3969 18090
intro 18091
gen 18092
mp 18019 18024 18093
intro 18094
dne 18095
mp 17933 18017 18096
imp 1312 89
all 18098
spec 1288 1 3969
spec 1287 248 18100
= 17934 2221
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
spec 3442 1 3969
mp 1312 18109 3969
spec 18049 5 18052
imp 3441 18040
+ 388 433
= 1040 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 1574 18120
all 18121
spec 1387 5 3969
spec 18122 248 18123
spec 18112 1 18124
mp 1312 18125 3969
mp 18048 18111 18126
subst 18108 1 51 18110 18127
mp 17933 3969 18128
intro 18129
gen 18130
mp 18099 18101 18131
intro 18132
dne 18133
mp 17926 18097 18134
subst 17917 59 59 17919 18135
subst 17909 1639 51 8501 18136
mp 17847 17901 18137
mp 1837 18138 17426
intro 18139
intro 18140
gen 18141
gen 18142
mp 3462 17839 18143
intro 18144
mp 3336 3969 3969
intro 18146
intro 18147
mp 3338 3969 18148
intro 18149
dne 18150
imp 8219 1917
imp 13285 18152
spec 8254 1868 8285
spec 18153 1870 18154
mp 3332 18155 3969
mp 3651 18156 3969
mp 15812 15837 18157
intro 18158
mp 3332 18159 8331
intro 18160
mp 3335 18151 18161
subst 1252 17 248 18162 8336
mp 3370 3969 3969
intro 18164
intro 18165
mp 3372 3969 18166
intro 18167
dne 18168
imp 8363 1917
imp 3332 18170
spec 8381 1868 8411
spec 18171 1870 18172
mp 3366 18173 3969
mp 3671 18174 3969
mp 15812 15837 18175
intro 18176
mp 3366 18177 8426
intro 18178
mp 3369 18169 18179
subst 1271 5 248 18180 4686
mp 3403 3969 3969
intro 18182
intro 18183
mp 3407 3969 18184
intro 18185
dne 18186
mp 3402 18187 8449
subst 260 1 51 18188 4708
subst 8439 51 1 18189 8600
subst 8345 248 5 18181 18190
subst 8146 248 17 18163 18191
intro 18192
mp 3387 18193 11575
intro 18194
mp 3671 18195 11582
mp 3419 3969 18196
intro 18197
mp 3368 3969 3969
intro 18199
intro 18200
mp 3372 3969 18201
intro 18202
dne 18203
mp 3367 18204 11647
subst 1271 5 51 18205 4686
mp 3405 3969 3969
intro 18207
intro 18208
mp 3407 3969 18209
intro 18210
dne 18211
= 1868 1866
subst 11596 1868 1866 3969 5016
mp 11586 11606 18214
intro 18215
imp 8617 1917
imp 12470 18217
spec 12356 1868 12387
spec 18218 1866 18219
mp 3401 18220 3969
mp 3845 18221 3969
mp 18213 18216 18222
intro 18223
mp 3401 18224 15895
intro 18225
mp 3404 18212 18226
subst 260 1 248 18227 4708
subst 12332 248 1 18228 12453
subst 8345 51 5 18206 18229
subst 8146 248 17 18163 18230
intro 18231
mp 3845 18232 12307
mp 3419 3969 18233
intro 18234
mp 8139 18198 18235
intro 18236
dne 18237
mp 3419 3969 18238
intro 18239
spec 18171 1866 18172
mp 3366 18241 3969
mp 3825 18242 3969
mp 18213 18216 18243
intro 18244
mp 3366 18245 15922
intro 18246
mp 3369 18169 18247
subst 1271 5 248 18248 4686
mp 3402 18187 11647
subst 260 1 51 18250 4708
subst 8439 51 1 18251 8600
subst 8345 248 5 18249 18252
subst 8146 248 17 18163 18253
intro 18254
mp 3401 18255 12931
mp 3419 3969 18256
intro 18257
mp 8138 18240 18258
intro 18259
dne 18260
mp 3419 3969 18261
intro 18262
mp 3367 18204 12943
subst 1271 5 51 18264 4686
spec 18218 1870 18219
mp 3401 18266 3969
mp 3691 18267 3969
mp 15812 15837 18268
intro 18269
mp 3401 18270 12956
intro 18271
mp 3404 18212 18272
subst 260 1 248 18273 4708
subst 12332 248 1 18274 12453
subst 8345 51 5 18265 18275
subst 8146 248 17 18163 18276
intro 18277
mp 3691 18278 13164
mp 3419 3969 18279
intro 18280
mp 3353 18263 18281
intro 18282
dne 18283
intro 18284
mp 3651 18285 13176
mp 3419 3969 18286
intro 18287
mp 3334 3969 3969
intro 18289
intro 18290
mp 3338 3969 18291
intro 18292
dne 18293
mp 3333 18294 11647
subst 1252 17 51 18295 8336
subst 13747 248 1 18228 13780
subst 13738 248 5 18181 18297
subst 8146 51 17 18296 18298
intro 18299
mp 3845 18300 13305
intro 18301
mp 3671 18302 11582
mp 3419 3969 18303
intro 18304
subst 13944 51 1 18189 13975
subst 13738 51 5 18206 18306
subst 8146 51 17 18296 18307
intro 18308
mp 3387 18309 13452
mp 3419 3969 18310
intro 18311
mp 8139 18305 18312
intro 18313
dne 18314
mp 3419 3969 18315
intro 18316
subst 13747 248 1 18274 13780
subst 13738 248 5 18249 18318
subst 8146 51 17 18296 18319
intro 18320
mp 3691 18321 13631
mp 3419 3969 18322
intro 18323
mp 8138 18317 18324
intro 18325
dne 18326
mp 3419 3969 18327
intro 18328
subst 13944 51 1 18251 13975
subst 13738 51 5 18265 18330
subst 8146 51 17 18296 18331
intro 18332
mp 3401 18333 13708
mp 3419 3969 18334
intro 18335
mp 3353 18329 18336
intro 18337
dne 18338
mp 3419 3969 18339
intro 18340
mp 8137 18288 18341
intro 18342
dne 18343
mp 3419 3969 18344
intro 18345
spec 18153 1866 18154
mp 3332 18347 3969
mp 3805 18348 3969
mp 18213 18216 18349
intro 18350
mp 3332 18351 16044
intro 18352
mp 3335 18151 18353
subst 1252 17 248 18354 8336
subst 8345 248 5 18181 18252
subst 8146 248 17 18355 18356
intro 18357
mp 3401 18358 13879
intro 18359
mp 3671 18360 11582
mp 3419 3969 18361
intro 18362
subst 8345 51 5 18206 18275
subst 8146 248 17 18355 18364
intro 18365
mp 3691 18366 13928
mp 3419 3969 18367
intro 18368
mp 8139 18363 18369
intro 18370
dne 18371
mp 3419 3969 18372
intro 18373
subst 8345 248 5 18249 18190
subst 8146 248 17 18355 18375
intro 18376
mp 3387 18377 14087
mp 3419 3969 18378
intro 18379
mp 8138 18374 18380
intro 18381
dne 18382
mp 3419 3969 18383
intro 18384
subst 8345 51 5 18265 18229
subst 8146 248 17 18355 18386
intro 18387
mp 3845 18388 14159
mp 3419 3969 18389
intro 18390
mp 3353 18385 18391
intro 18392
dne 18393
mp 3419 3969 18394
intro 18395
mp 8136 18346 18396
intro 18397
dne 18398
mp 3419 3969 18399
intro 18400
mp 3333 18294 14176
subst 1252 17 51 18402 8336
subst 13738 248 5 18181 18318
subst 8146 51 17 18403 18404
intro 18405
mp 3691 18406 14269
intro 18407
mp 3671 18408 11582
mp 3419 3969 18409
intro 18410
subst 13738 51 5 18206 18330
subst 8146 51 17 18403 18412
intro 18413
mp 3401 18414 14311
mp 3419 3969 18415
intro 18416
mp 8139 18411 18417
intro 18418
dne 18419
mp 3419 3969 18420
intro 18421
subst 13738 248 5 18249 18297
subst 8146 51 17 18403 18423
intro 18424
mp 3845 18425 14356
mp 3419 3969 18426
intro 18427
mp 8138 18422 18428
intro 18429
dne 18430
mp 3419 3969 18431
intro 18432
subst 13738 51 5 18265 18306
subst 8146 51 17 18403 18434
intro 18435
mp 3387 18436 14425
mp 3419 3969 18437
intro 18438
mp 3353 18433 18439
intro 18440
dne 18441
mp 3419 3969 18442
intro 18443
mp 3319 18401 18444
intro 18445
dne 18446
intro 18447
intro 18448
intro 18449
intro 18450
intro 18451
gen 18452
gen 18453
gen 18454
gen 18455
gen 18456
mp 3429 18145 18457
intro 18458
+ 1336 1142
= 18460 3262
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
+ 1336 1144
= 3261 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
* 657 137
+ 18476 1159
+ 3376 1161
= 18477 18478
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
+ 3376 1159
= 18486 2349
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
= 18477 2349
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 18493 18500
imp 18485 18501
* 664 388
+ 18503 2357
= 18504 7781
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
+ 122 2357
+ 17 2359
= 18512 18513
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
= 18504 18513
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18520 18527
imp 18511 18528
all 18529
* 868 5
+ 137 18531
* 868 1
+ 122 18533
= 18532 18534
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
+ 122 18531
+ 17 18533
= 18542 18543
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
= 18532 18543
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18550 18557
imp 18541 18558
all 18559
all 18560
spec 1085 137 3969
spec 18561 158 18562
spec 18530 69 18563
spec 18502 70 18564
+ 657 1159
= 18566 1191
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
+ 6504 1159
* 388 17
+ 18575 1161
= 18574 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
imp 18573 18583
+ 664 2357
= 18585 7781
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
+ 6522 2357
+ 322 2359
= 18593 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18592 18601
all 18602
+ 156 18531
+ 322 18533
= 18604 18605
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18541 18612
all 18613
all 18614
spec 2213 137 3969
spec 18615 122 18616
spec 18603 17 18617
spec 18584 5 18618
mp 1152 18619 3969
mp 18475 18565 18620
+ 137 1159
= 18622 6312
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
+ 3235 1159
+ 3237 1161
= 18630 18631
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18629 18638
+ 388 2357
= 18640 7781
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
* 17 388
+ 18648 2357
+ 3237 2359
= 18649 18650
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18647 18657
all 18658
+ 3235 18531
+ 3237 18533
= 18660 18661
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 18541 18668
all 18669
all 18670
spec 3249 137 3969
spec 18671 5 18672
spec 18659 1 18673
spec 18639 17 18674
mp 3259 18675 3969
mp 18467 18621 18676
intro 18677
intro 18678
gen 18679
gen 18680
gen 18681
gen 18682
gen 18683
mp 3276 18459 18684
intro 18685
+ 942 1142
* 122 137
+ 18688 1144
= 18687 18689
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
* 137 657
+ 18697 1159
* 137 388
+ 18699 1161
= 18698 18700
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
all 18705
imp 18706 89
* 657 322
+ 942 18708
= 18709 18689
imp 18710 89
all 18711
imp 18712 89
spec 18705 69 3969
* 388 69
+ 3235 18715
* 388 70
+ 3237 18717
= 18716 18718
spec 18711 70 3969
= 18709 1
* 17 1056
+ 388 6504
* 122 18723
= 18724 1
* 17 1057
+ 137 1142
* 122 18727
= 18728 1
* 1 18648
+ 18730 3237
* 657 158
+ 18688 18732
= 1 18733
= 18733 1
+ 3237 18730
+ 18688 1
+ 1 18688
= 18737 18738
spec 15 3237 3969
spec 18739 18730 18740
= 18733 18737
= 18732 1
* 388 6474
* 5 122
* 657 18745
= 18746 1
* 1 18575
* 5 17980
= 18749 59
* 1 657
= 1144 18751
spec 66 388 3969
spec 18752 17 18753
refl 18748
law 18755
subst 18750 18575 18648 18754 18756
* 1 388
* 18758 17
* 2069 1
* 5 1144
= 18760 18761
spec 86 1 3969
spec 85 388 18763
spec 18762 17 18764
* 989 17
* 1142 122
= 18767 2189
spec 18752 1 18753
refl 18766
law 18770
subst 18768 989 18758 18769 18771
= 1 18767
* 1142 1
* 657 59
= 18774 18775
* 1159 1
* 664 59
= 18777 18778
all 18779
spec 86 388 3969
spec 18780 1 18781
spec 18776 17 18782
subst 18773 18766 18744 18783 18771
subst 18747 18766 18759 18772 18784
subst 18747 18759 18748 18765 18785
subst 18747 18748 18730 18757 18786
= 18732 1144
= 433 2189
spec 66 17 3969
spec 18789 1 18790
refl 18717
law 18792
subst 18788 70 6474 18791 18793
subst 18743 18744 18730 18787 18794
refl 18718
law 18796
subst 18742 18717 18730 18795 18797
subst 18735 18736 18731 18741 18798
subst 18734 18718 18731 18799 18797
+ 18758 122
* 17 18801
+ 2069 137
* 122 18803
= 18804 1
* 17 18758
+ 18806 3237
* 122 2069
+ 18808 18688
= 18809 18738
= 18808 1
* 6474 388
* 18745 1
* 5 433
= 18813 18814
spec 85 17 18763
spec 18815 388 18816
* 70 388
* 158 657
= 18819 18751
refl 18818
law 18821
subst 18820 70 6474 18791 18822
= 1 18819
* 158 1
* 122 59
= 18825 18826
* 1087 1
* 137 59
= 18828 18829
all 18830
spec 86 17 3969
spec 18831 1 18832
spec 18827 388 18833
subst 18824 18818 18806 18834 18822
subst 18811 18818 18812 18823 18835
subst 18811 18812 18730 18817 18836
refl 18807
law 18838
subst 18810 18806 18730 18837 18839
+ 2069 1
* 122 18841
+ 18808 433
= 18842 18843
* 137 8
+ 1087 1089
= 18845 18846
all 18847
spec 74 17 3969
spec 18848 18758 18849
spec 18844 122 18850
subst 18805 18807 18731 18840 18851
= 18728 433
= 18727 1
+ 122 18758
+ 1 137
= 138 18856
spec 15 122 3969
spec 18857 18758 18858
= 18727 138
refl 1057
law 18861
subst 18860 989 18758 18769 18862
subst 18854 18855 18801 18859 18863
refl 18726
law 18865
subst 18853 1057 18801 18864 18866
subst 18729 18802 18731 18852 18867
subst 18729 18731 18718 18800 18868
= 18724 433
refl 18722
law 18871
subst 18870 1056 1057 3969 18872
subst 18725 18726 18718 18869 18873
* 5 18648
+ 18875 3235
= 1 18724
+ 389 137
* 17 18878
* 17 657
+ 18880 388
* 122 18881
= 18882 1
* 17 389
+ 18884 3235
* 122 18880
+ 18886 942
+ 1 942
= 18887 18888
= 18886 1
* 5 17
* 18891 388
* 3237 1
* 17 433
= 18893 18894
all 18827
spec 86 5 3969
spec 18896 17 18897
spec 18895 388 18898
* 69 388
* 322 657
= 18901 18751
spec 18789 5 18790
refl 18900
law 18904
subst 18902 69 18891 18903 18905
= 1 18901
* 322 1
* 122 70
= 18908 18909
spec 18831 5 18832
spec 18910 388 18911
subst 18907 18900 18884 18912 18905
subst 18890 18900 18892 18906 18913
subst 18890 18892 18875 18899 18914
refl 18885
law 18916
subst 18889 18884 18875 18915 18917
+ 18880 1
* 122 18919
+ 18886 433
= 18920 18921
spec 18848 389 18849
spec 18922 137 18923
subst 18883 18885 18876 18918 18924
= 18723 1
+ 137 389
+ 388 1
+ 1 388
= 18928 18929
spec 15 137 3969
spec 18930 389 18931
= 18723 18928
spec 18752 5 18753
refl 1056
law 18935
subst 18933 987 389 18934 18936
subst 18926 18927 18878 18932 18937
subst 18870 1056 18878 18938 18872
subst 18725 18879 18876 18925 18939
subst 18877 18722 18876 18940 18872
+ 3235 18875
+ 942 1
= 18943 18888
spec 15 3235 3969
spec 18944 18875 18945
= 18709 18943
= 18708 1
* 388 18891
* 657 3237
= 18950 1
* 5 18575
* 17 17980
= 18953 70
refl 18952
law 18955
subst 18954 18575 18648 18754 18956
* 389 17
* 18880 1
* 17 1144
= 18959 18960
spec 18896 388 18897
spec 18961 17 18962
* 987 17
* 6504 122
= 18965 2189
refl 18964
law 18967
subst 18966 987 389 18934 18968
= 1 18965
* 6504 1
* 657 70
= 18971 18972
spec 18780 5 18781
spec 18973 17 18974
subst 18970 18964 18949 18975 18968
subst 18951 18964 18958 18969 18976
subst 18951 18958 18952 18963 18977
subst 18951 18952 18875 18957 18978
= 18708 1144
refl 18715
law 18981
subst 18980 69 18891 18903 18982
subst 18948 18949 18875 18979 18983
refl 18716
law 18985
subst 18947 18715 18875 18984 18986
subst 18721 18942 18876 18946 18987
subst 18721 18876 18722 18941 18988
subst 18721 18722 18718 18874 18989
mp 18719 18720 18990
intro 18991
mp 18713 18714 18992
intro 18993
mp 18707 3969 18994
intro 18995
gen 18996
mp 1060 3969 18997
intro 18998
dne 18999
mp 18696 3969 19000
intro 19001
gen 19002
mp 1063 3969 19003
intro 19004
dne 19005
intro 19006
gen 19007
gen 19008
gen 19009
gen 19010
mp 3250 18686 19011
intro 19012
= 810 706
imp 19014 89
all 19015
imp 19016 89
= 7 537
imp 19018 89
all 19019
imp 19020 89
* 1 537
+ 19022 5
= 657 19023
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
imp 19021 19028
imp 19029 89
imp 19030 3223
imp 19017 19031
= 179 708
imp 19033 89
all 19034
imp 19035 89
imp 19036 4379
all 19037
spec 19038 5 3969
spec 19032 1 19039
= 123 274
imp 19041 89
all 19042
imp 19043 89
= 810 137
imp 19045 89
all 19046
imp 19047 89
= 810 5
imp 19049 89
all 19050
imp 19051 89
imp 780 19052
imp 19048 19053
= 707 17
imp 19055 89
all 19056
imp 19057 89
= 707 5
imp 19059 89
all 19060
imp 19061 89
imp 118 19062
imp 19058 19063
all 19064
spec 135 6 3969
spec 19065 17 19066
spec 19054 178 19067
mp 885 19068 3969
spec 112 17 3969
mp 19044 19069 19070
mp 731 19040 19071
mp 892 19072 3969
intro 19073
intro 19074
gen 19075
gen 19076
intro 19077
gen 19078
gen 19079
gen 19080
mp 3234 19013 19081
intro 19082
imp 16367 14449
imp 16369 14451
imp 19085 89
imp 19084 19086
imp 19087 89
spec 3217 248 3969
mp 16367 3969 3969
intro 19090
dne 19091
intro 19092
mp 19084 3969 19093
mp 19085 19094 14464
intro 19095
mp 19088 19089 19096
intro 19097
mp 3219 3969 19098
intro 19099
imp 16367 4499
imp 16369 14472
imp 19102 89
imp 19101 19103
imp 19104 89
spec 3217 51 3969
mp 19101 3969 14480
mp 19102 19107 19093
intro 19108
mp 19105 19106 19109
intro 19110
mp 3219 3969 19111
intro 19112
mp 16369 19100 19113
intro 19114
dne 19115
gen 19116
mp 3220 19083 19117
intro 19118
* 706 2817
s 19120
= 7 19121
imp 19122 89
all 19123
imp 19124 89
* 1 19121
+ 19126 5
= 2815 19127
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
imp 19125 19132
imp 19133 89
+ 5812 158
+ 3107 17
+ 19136 433
= 19135 19137
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 2841
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 202 19149
imp 19150 89
imp 2814 19151
imp 19152 89
imp 19153 89
imp 19134 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 19159 2769
imp 19160 89
imp 19161 89
imp 618 19162
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 17485 19170
all 19171
imp 19172 89
imp 17481 19173
imp 19174 89
imp 19175 89
imp 368 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
+ 2817 158
+ 2958 17
+ 19186 433
= 19185 19187
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 19194 2841
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 202 19199
imp 19200 89
imp 2814 19201
imp 19202 89
imp 19203 89
imp 5224 19204
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
= 122 59
imp 19210 89
imp 19209 19211
imp 19212 89
imp 19213 89
imp 19184 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
+ 5904 158
+ 5812 17
+ 19224 433
= 19223 19225
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 2841
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
imp 202 19237
imp 19238 89
imp 2814 19239
imp 19240 89
imp 19241 89
imp 5690 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 19247 2769
imp 19248 89
imp 19249 89
imp 618 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 5169 19258
all 19259
imp 19260 89
imp 5165 19261
imp 19262 89
imp 19263 89
imp 368 19264
imp 19265 89
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 5371 2851
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 19277 5226
imp 19278 89
imp 19279 89
imp 19272 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
* 934 122
s 19289
= 179 19290
imp 19291 89
all 19292
imp 19293 89
* 1 19290
+ 19295 17
= 137 19296
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 19294 19301
imp 19302 89
* 4310 122
s 19304
= 2753 19305
imp 19306 89
all 19307
imp 19308 89
* 1 19305
+ 19310 69
= 137 19311
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
imp 19309 19316
imp 19317 89
imp 19318 89
imp 19277 19319
imp 19320 89
imp 19321 89
imp 19303 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
all 19328
spec 3078 122 3969
mp 17771 19330 17780
+ 6014 158
+ 5904 17
+ 19333 433
= 19332 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 19341 2841
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
imp 202 19346
imp 19347 89
imp 2814 19348
imp 19349 89
imp 19350 89
imp 5755 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 2769
imp 19357 89
imp 19358 89
imp 618 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
imp 5316 19367
all 19368
imp 19369 89
imp 5312 19370
imp 19371 89
imp 19372 89
imp 368 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
* 5150 868
s 19382
= 7 19383
imp 19384 89
all 19385
imp 19386 89
* 1 19383
+ 19388 5
= 2951 19389
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
imp 19387 19394
imp 19395 89
imp 19396 3061
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 19401 5644
imp 19402 89
imp 19403 89
imp 19381 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
+ 6947 158
+ 6014 17
+ 19414 433
= 19413 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19422 2841
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 202 19427
imp 19428 89
imp 2814 19429
imp 19430 89
imp 19431 89
imp 5592 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 19437 2769
imp 19438 89
imp 19439 89
imp 618 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 5577 19448
all 19449
imp 19450 89
imp 5573 19451
imp 19452 89
imp 19453 89
imp 368 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
+ 3109 158
+ 3041 17
+ 19464 433
= 19463 19465
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 19472 2841
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
imp 202 19477
imp 19478 89
imp 2814 19479
imp 19480 89
imp 19481 89
imp 5637 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
= 657 59
imp 19488 89
imp 19487 19489
imp 19490 89
imp 19491 89
imp 19462 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
= 3508 5299
imp 19501 89
all 19502
imp 19503 89
+ 5304 388
= 17 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19504 19510
imp 19511 89
imp 19512 19370
imp 19513 89
imp 19514 89
imp 368 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
= 388 70
imp 19524 89
imp 19401 19525
imp 19526 89
imp 19527 89
imp 19523 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
spec 19498 5 3969
spec 19531 1 3969
= 388 361
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 359 19540
imp 19541 89
= 388 17700
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
imp 17699 19547
imp 19548 89
= 835 611
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
imp 609 19554
imp 19555 89
= 835 2761
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
imp 2759 19561
imp 19562 89
imp 19563 89
imp 19159 19564
imp 19565 89
imp 19566 89
imp 19556 19567
imp 19568 89
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
all 19573
imp 19574 89
imp 17485 19575
all 19576
imp 19577 89
imp 19549 19578
imp 19579 89
imp 19580 89
imp 19542 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
spec 19270 122 3969
* 51 122
s 19588
= 249 19589
imp 19590 89
all 19591
imp 19592 89
* 1 19589
+ 19594 51
= 137 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19593 19600
imp 19601 89
* 274 657
s 19603
= 179 19604
imp 19605 89
all 19606
imp 19607 89
* 1 19604
+ 19609 17
= 664 19610
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
imp 19608 19615
imp 19616 89
* 1683 657
s 19618
= 2753 19619
imp 19620 89
all 19621
imp 19622 89
* 1 19619
+ 19624 69
= 664 19625
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
imp 19623 19630
imp 19631 89
imp 19632 89
imp 3133 19633
imp 19634 89
imp 19635 89
imp 19617 19636
imp 19637 89
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 2950 19644
all 19645
imp 19646 89
imp 19303 19647
imp 19648 89
imp 19649 89
imp 19602 19650
imp 19651 89
spec 19584 17 3969
mp 19602 3969 3969
mp 19303 3969 3969
= 179 2739
imp 19656 89
all 19657
imp 19658 89
+ 2744 17
= 835 19660
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 19659 19665
imp 19666 89
* 1683 664
s 19668
= 2753 19669
imp 19670 89
all 19671
imp 19672 89
* 1 19669
+ 19674 69
= 835 19675
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
imp 19673 19680
imp 19681 89
imp 19682 89
imp 19159 19683
imp 19684 89
imp 19685 89
imp 19667 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 5256 19694
spec 19695 1 3969
+ 664 1
= 19697 4326
imp 19698 89
all 19699
imp 19700 89
= 179 835
imp 19702 89
all 19703
imp 19704 89
+ 835 1
= 19706 5
imp 19707 89
all 19708
imp 19709 89
imp 19710 196
imp 19705 19711
= 810 17
imp 19713 89
all 19714
imp 19715 89
imp 118 19052
imp 19716 19717
all 19718
spec 135 203 3969
spec 19719 657 19720
spec 19712 934 19721
mp 2950 19722 3969
spec 112 657 3969
mp 19701 19723 19724
mp 4330 19696 19725
intro 19726
gen 19727
mp 19646 19655 19728
intro 19729
mp 19649 19654 19730
intro 19731
mp 19652 19653 19732
intro 19733
mp 19586 19587 19734
intro 19735
mp 19272 3969 19736
mp 19277 3969 3969
= 3508 19305
imp 19739 89
all 19740
imp 19741 89
+ 19310 388
= 137 19743
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
imp 19742 19748
imp 19749 89
* 5237 137
s 19751
= 5655 19752
imp 19753 89
all 19754
imp 19755 89
* 1 19752
+ 19757 657
= 388 19758
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 19756 19763
imp 19764 89
= 7 19752
imp 19766 89
all 19767
imp 19768 89
+ 19757 5
= 388 19770
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 19769 19775
imp 19776 89
= 388 1
imp 19777 19778
imp 19765 19779
* 5656 388
s 19781
= 179 19782
imp 19783 89
all 19784
imp 19785 89
* 1 19782
+ 19787 17
= 657 19788
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
imp 19786 19793
imp 19794 89
= 7 19782
imp 19796 89
all 19797
imp 19798 89
+ 19787 5
= 657 19800
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 19799 19805
imp 19806 89
imp 19807 114
imp 19795 19808
all 19809
= 7 19604
imp 19811 89
all 19812
imp 19813 89
+ 19609 5
= 664 19815
imp 19816 89
all 19817
imp 19818 89
imp 19819 89
imp 19814 19820
imp 19821 89
imp 19822 114
imp 19617 19823
all 19824
all 19825
= 835 762
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 761 19831
imp 19832 89
imp 19833 114
imp 19556 19834
all 19835
all 19836
all 19837
spec 775 122 3969
spec 19838 17 19839
spec 19826 708 19840
spec 19810 137 19841
spec 19780 59 19842
mp 19750 19843 3969
mp 19318 19844 3969
mp 5225 19738 19845
intro 19846
mp 19279 19737 19847
intro 19848
mp 19282 19535 19849
intro 19850
mp 19533 19534 19851
intro 19852
intro 19853
mp 19318 3969 3969
intro 19855
intro 19856
mp 19320 3969 19857
intro 19858
dne 19859
mp 19318 19854 19860
intro 19861
intro 19738
intro 19863
mp 19320 3969 19864
intro 19865
dne 19866
mp 19277 19862 19867
intro 19868
mp 19321 3969 3969
intro 19870
intro 19871
mp 19323 3969 19872
intro 19873
dne 19874
mp 19321 19869 19875
intro 19876
intro 19655
intro 19878
mp 19323 3969 19879
intro 19880
dne 19881
mp 19303 19877 19882
intro 19883
mp 19324 19884 3969
mp 19500 3969 19885
intro 19886
gen 19887
mp 19326 3969 19888
intro 19889
dne 19890
mp 19412 3969 19891
intro 19892
gen 19893
mp 19329 19331 19894
intro 19895
dne 19896
intro 19897
mp 3079 3969 3969
intro 19899
intro 19900
mp 3081 3969 19901
intro 19902
dne 19903
mp 3079 19898 19904
intro 19905
mp 2126 3969 3969
intro 19907
intro 19908
mp 3081 3969 19909
intro 19910
dne 19911
mp 2126 19906 19912
intro 19913
mp 3082 3969 3969
intro 19915
intro 19916
mp 3084 3969 19917
intro 19918
dne 19919
mp 3082 19914 19920
intro 19921
mp 368 3969 3969
intro 19923
intro 19924
mp 3084 3969 19925
intro 19926
dne 19927
mp 368 19922 19928
intro 19929
mp 3085 19930 3969
mp 19288 3969 19931
intro 19932
gen 19933
mp 3087 3969 19934
intro 19935
dne 19936
mp 19222 3969 19937
intro 19938
gen 19939
mp 3090 3969 19940
intro 19941
dne 19942
intro 19943
gen 19944
gen 19945
gen 19946
gen 19947
gen 19948
gen 19949
mp 3216 19119 19950
intro 19951
imp 3173 19211
imp 19953 89
imp 19954 89
imp 17499 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
imp 5236 89
imp 5224 19319
imp 19965 89
imp 19966 89
imp 19303 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
all 19973
spec 2918 122 3969
mp 17771 19975 17780
imp 5371 5644
imp 19977 89
imp 19978 89
imp 5356 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 5577 5423
all 19988
imp 19989 89
imp 5573 19990
imp 19991 89
imp 19992 89
imp 368 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 19396 19489
imp 20002 89
imp 20003 89
imp 20001 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 19512 5345
imp 20013 89
imp 20014 89
imp 368 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 5371 19525
imp 20024 89
imp 20025 89
imp 20023 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
spec 20010 5 3969
spec 20029 1 3969
imp 5271 19564
imp 20034 89
imp 20035 89
imp 19556 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
imp 17485 20044
all 20045
imp 20046 89
imp 19549 20047
imp 20048 89
imp 20049 89
imp 19542 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
spec 5207 122 3969
imp 2967 19633
imp 20057 89
imp 20058 89
imp 19617 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 2950 20067
all 20068
imp 20069 89
imp 19303 20070
imp 20071 89
imp 20072 89
imp 19602 20073
imp 20074 89
spec 20053 17 3969
imp 5271 19683
imp 20077 89
imp 20078 89
imp 19667 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 5256 20087
spec 20088 1 3969
mp 4330 20089 19725
intro 20090
gen 20091
mp 20069 19655 20092
intro 20093
mp 20072 19654 20094
intro 20095
mp 20075 20076 20096
intro 20097
mp 20055 20056 20098
intro 20099
mp 5209 3969 20100
mp 5225 8084 19845
intro 20102
mp 5228 20101 20103
intro 20104
mp 5231 20033 20105
intro 20106
mp 20031 20032 20107
intro 20108
intro 20109
mp 19965 3969 19857
intro 20111
dne 20112
mp 19318 20110 20113
intro 20114
mp 19965 3969 8086
intro 20116
dne 20117
mp 5224 20115 20118
intro 20119
mp 19966 3969 3969
intro 20121
intro 20122
mp 19968 3969 20123
intro 20124
dne 20125
mp 19966 20120 20126
intro 20127
mp 19968 3969 19879
intro 20129
dne 20130
mp 19303 20128 20131
intro 20132
mp 19969 20133 3969
mp 20012 3969 20134
intro 20135
gen 20136
mp 19971 3969 20137
intro 20138
dne 20139
mp 19987 3969 20140
intro 20141
gen 20142
mp 19974 19976 20143
intro 20144
dne 20145
intro 20146
mp 2919 3969 3969
intro 20148
intro 20149
mp 2921 3969 20150
intro 20151
dne 20152
mp 2919 20147 20153
intro 20154
mp 2921 3969 19909
intro 20156
dne 20157
mp 2126 20155 20158
intro 20159
mp 2922 3969 3969
intro 20161
intro 20162
mp 2924 3969 20163
intro 20164
dne 20165
mp 2922 20160 20166
intro 20167
mp 2924 3969 19925
intro 20169
dne 20170
mp 368 20168 20171
intro 20172
mp 2925 20173 3969
mp 19964 3969 20174
intro 20175
gen 20176
mp 2927 3969 20177
intro 20178
dne 20179
mp 19963 3969 20180
intro 20181
gen 20182
mp 2930 3969 20183
intro 20184
dne 20185
intro 20186
gen 20187
gen 20188
gen 20189
gen 20190
mp 3025 19952 20191
intro 20192
s 13730
= 707 20194
imp 20195 89
all 20196
imp 20197 89
* 1 20194
+ 20199 137
= 122 20200
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
imp 20198 20205
imp 20206 89
= 7 20194
imp 20208 89
all 20209
imp 20210 89
+ 20199 5
= 122 20212
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
imp 20211 20217
imp 20218 89
= 122 1
imp 20219 20220
imp 20207 20221
= 179 19589
imp 20223 89
all 20224
imp 20225 89
+ 19594 17
= 137 20227
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 20226 20232
imp 20233 89
= 7 19589
imp 20235 89
all 20236
imp 20237 89
+ 19594 5
= 137 20239
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
imp 20238 20244
imp 20245 89
imp 20246 114
imp 20234 20247
all 20248
= 657 611
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 609 20254
imp 20255 89
= 657 762
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 761 20261
imp 20262 89
imp 20263 114
imp 20256 20264
all 20265
all 20266
all 20267
spec 775 5 3969
spec 20268 1 20269
spec 773 0 20270
spec 20249 17 20271
spec 20222 51 20272
mp 2099 20273 3969
mp 368 20274 3969
intro 20275
mp 2869 3969 3969
intro 20277
intro 20278
mp 2871 3969 20279
intro 20280
dne 20281
mp 2869 20276 20282
intro 20283
mp 2099 3969 3969
intro 20285
intro 20286
mp 2871 3969 20287
intro 20288
dne 20289
mp 2099 20284 20290
intro 20291
mp 2872 3969 3969
intro 20293
intro 20294
mp 2874 3969 20295
intro 20296
dne 20297
mp 2872 20292 20298
intro 20299
mp 2874 3969 19925
intro 20301
dne 20302
mp 368 20300 20303
intro 20304
mp 2875 20305 3969
mp 2829 3969 20306
intro 20307
gen 20308
mp 2877 3969 20309
intro 20310
dne 20311
mp 1173 3969 20312
intro 20313
gen 20314
mp 2880 3969 20315
intro 20316
dne 20317
intro 20318
gen 20319
gen 20320
gen 20321
gen 20322
gen 20323
mp 2887 20193 20324
intro 20325
mp 2782 3969 3969
intro 20327
intro 20328
mp 2784 3969 20329
intro 20330
dne 20331
mp 2782 20276 20332
intro 20333
mp 2784 3969 20287
intro 20335
dne 20336
mp 2099 20334 20337
intro 20338
mp 2785 3969 3969
intro 20340
intro 20341
mp 2787 3969 20342
intro 20343
dne 20344
mp 2785 20339 20345
intro 20346
mp 2787 3969 19925
intro 20348
dne 20349
mp 368 20347 20350
intro 20351
mp 2788 20352 3969
mp 2829 3969 20353
intro 20354
gen 20355
mp 2790 3969 20356
intro 20357
dne 20358
mp 1173 3969 20359
intro 20360
gen 20361
mp 2793 3969 20362
intro 20363
dne 20364
intro 20365
gen 20366
gen 20367
gen 20368
mp 2798 20326 20369
intro 20370
= 17 203
imp 20372 89
all 20373
spec 246 5 3969
spec 267 5 3969
mp 1828 20376 3969
mp 344 20375 20377
imp 3924 1173
imp 3926 1176
imp 20380 89
imp 20379 20381
imp 20382 89
spec 246 1 3969
= 0 1
imp 20385 89
imp 20386 245
imp 107 20387
spec 220 0 3969
spec 20388 1 20389
spec 107 1 3969
mp 107 20390 20391
spec 1250 17 3969
mp 2414 20393 3969
= 203 51
subst 260 1 0 3969 4708
subst 20395 0 1 20396 14479
subst 20220 203 51 20397 3969
mp 2829 20394 20398
intro 20399
refl 0
law 20401
subst 201 0 1 3969 20402
mp 201 20400 20403
intro 20404
mp 20386 20392 20405
mp 245 20384 20406
imp 3826 2829
imp 3828 2832
imp 20409 89
imp 20408 20410
imp 20411 89
= 122 2680
imp 6309 6294
imp 6322 7305
imp 6324 7307
imp 20416 89
imp 20415 20417
imp 20418 89
imp 6311 20419
imp 20420 89
imp 20414 20421
imp 20422 89
imp 20423 89
imp 6305 20424
imp 20425 89
imp 20426 89
all 20427
imp 6294 311
imp 20428 89
imp 6296 20430
imp 20431 89
imp 20429 20432
mp 20431 3969 3969
intro 20434
intro 20435
mp 20433 3969 20436
intro 20437
dne 20438
spec 982 122 3969
mp 2495 20440 3969
mp 6296 20439 20441
imp 3806 7305
imp 3808 7307
imp 20444 89
imp 20443 20445
imp 20446 89
= 1144 122
imp 20448 89
all 20449
imp 20450 89
imp 20451 201
imp 20451 89
+ 388 2359
= 2358 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20464 258
imp 20464 89
imp 20466 1003
imp 20467 89
imp 20465 20468
imp 20469 89
imp 20453 20470
imp 20471 89
imp 20452 20472
imp 20473 89
imp 20474 89
all 20475
= 1161 17
imp 20477 89
all 20478
imp 20479 89
imp 20480 201
imp 20480 89
+ 986 18531
+ 137 18533
= 20483 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20494 258
imp 20494 89
imp 20496 1003
imp 20497 89
imp 20495 20498
imp 20499 89
imp 20482 20500
imp 20501 89
imp 20481 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
spec 1015 137 3969
spec 20507 5 20508
= 137 51
imp 6370 20510
imp 6372 7711
imp 20512 89
imp 20511 20513
imp 20514 89
= 137 1
imp 20451 1464
imp 20464 20510
imp 20466 7711
imp 20519 89
imp 20518 20520
imp 20521 89
imp 20453 20522
imp 20523 89
imp 20517 20524
imp 20525 89
mp 20523 3969 3969
intro 20527
intro 20528
mp 20525 3969 20529
intro 20530
dne 20531
= 810 122
imp 20533 89
all 20534
imp 20535 89
spec 191 17 3969
+ 657 1
= 20538 122
imp 20539 89
all 20540
imp 20541 89
= 810 657
imp 20543 89
all 20544
imp 20545 89
= 707 664
imp 20547 89
all 20548
imp 20549 89
= 19697 5
imp 20551 89
all 20552
imp 20553 89
imp 20554 19062
imp 20550 20555
= 3508 17
imp 20557 89
all 20558
imp 20559 89
= 3508 5
imp 20561 89
all 20562
imp 20563 89
imp 118 20564
imp 20560 20565
all 20566
spec 135 178 3969
spec 20567 388 20568
spec 20556 17 20569
= 810 274
imp 20571 89
all 20572
imp 20573 89
imp 19062 19062
imp 17771 20575
spec 20567 178 20568
spec 20576 388 20577
= 178 178
= 274 1
imp 20580 19062
spec 120 178 3969
spec 20581 178 20582
refl 178
law 20584
mp 20579 20583 20585
mp 20574 20578 20586
= 1684 657
imp 20588 89
all 20589
imp 20590 89
= 810 1683
imp 20592 89
all 20593
imp 20594 89
= 707 945
imp 20596 89
all 20597
imp 20598 89
+ 945 1
= 20600 5
imp 20601 89
all 20602
imp 20603 89
imp 20604 19062
imp 20599 20605
spec 20567 392 20568
spec 20606 388 20607
spec 112 178 3969
mp 20595 20608 20609
= 392 388
= 1683 1
imp 20612 20604
spec 120 392 3969
spec 20613 388 20614
refl 388
law 20616
subst 2338 388 392 3969 20617
mp 20611 20615 20618
mp 20591 20610 20619
mp 20546 20587 20620
mp 20546 20570 20621
= 1161 5
imp 20623 89
all 20624
imp 20625 89
imp 202 20554
imp 20626 20627
spec 1248 388 3969
spec 20628 17 20629
mp 20451 20630 3969
= 657 1
= 2680 248
subst 1252 17 0 3969 8336
subst 20633 0 17 20634 14463
subst 20632 392 248 20635 3969
mp 2345 3969 20636
intro 20637
mp 3979 20631 20638
mp 20542 20622 20639
mp 20536 20537 20640
intro 20641
mp 20453 20532 20642
mp 20518 3969 3969
intro 20644
intro 20645
mp 20521 20643 20646
intro 20647
dne 20648
imp 20464 6370
imp 6370 20464
imp 20651 89
imp 20650 20652
= 388 392
= 249 664
imp 20655 89
all 20656
imp 20657 89
= 59 835
imp 20659 89
all 20660
imp 20661 89
imp 259 7285
imp 20662 20663
all 20664
imp 20665 89
imp 20658 20666
imp 20667 89
imp 7266 89
= 657 2680
= 20483 18534
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
imp 20680 6827
imp 6827 20680
imp 20682 89
imp 20681 20683
imp 20684 89
imp 20670 20685
imp 20669 20686
imp 20668 20687
spec 2702 388 3969
spec 20688 17 20689
mp 2344 20690 3969
mp 2346 20691 3969
mp 20654 20692 3969
mp 20651 3969 3969
intro 20694
intro 20695
mp 20653 20693 20696
intro 20697
dne 20698
mp 6370 20699 3969
mp 20464 20649 20700
intro 20701
mp 20511 3969 20702
mp 20519 3969 3969
intro 20704
intro 20705
mp 20521 20643 20706
intro 20707
dne 20708
mp 20650 3969 3969
intro 20710
intro 20711
mp 20653 20693 20712
intro 20713
dne 20714
mp 20464 20715 3969
mp 6370 3969 20716
intro 20717
mp 20466 20709 20718
intro 20719
mp 20512 20703 20720
intro 20721
intro 20722
= 1161 137
imp 20724 89
all 20725
imp 20726 89
imp 20727 201
imp 20727 89
+ 657 18533
= 20483 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
all 20738
imp 20739 89
imp 20740 258
imp 20740 89
imp 20742 1003
imp 20743 89
imp 20741 20744
imp 20745 89
imp 20729 20746
imp 20747 89
imp 20728 20748
imp 20749 89
refl 137
law 20751
subst 3277 137 1 3969 20752
subst 20750 1 137 20753 3969
mp 20526 20723 20754
intro 20755
= 1144 17
imp 20757 89
all 20758
imp 20759 89
imp 20760 1464
imp 20760 89
+ 137 2359
= 2358 20763
imp 20764 89
all 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 20773 20510
imp 20773 89
imp 20775 7711
imp 20776 89
imp 20774 20777
imp 20778 89
imp 20762 20779
imp 20780 89
imp 20761 20781
imp 20782 89
+ 137 1161
= 2348 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
+ 137 2357
= 20792 20454
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
= 1161 122
imp 20800 89
all 20801
imp 20802 89
= 388 0
imp 20803 20804
imp 20803 89
+ 388 18533
= 20483 20807
imp 20808 89
all 20809
imp 20810 89
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
= 388 51
imp 20817 20818
imp 20817 89
imp 20820 2345
imp 20821 89
imp 20819 20822
imp 20823 89
imp 20806 20824
imp 20825 89
imp 20805 20826
imp 20827 89
imp 20750 19778
imp 20828 20829
imp 20799 20830
+ 388 18531
= 20832 20730
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
= 2359 137
imp 20840 89
all 20841
imp 20842 89
imp 20843 312
imp 20843 89
* 2951 5
+ 986 20846
* 2951 1
+ 657 20848
= 20847 20849
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 20859 1173
imp 20859 89
imp 20861 1176
imp 20862 89
imp 20860 20863
imp 20864 89
imp 20845 20865
imp 20866 89
imp 20844 20867
imp 20868 89
= 2359 388
imp 20870 89
all 20871
imp 20872 89
imp 20873 201
imp 20873 89
+ 664 20848
= 20847 20876
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
all 20884
imp 20885 89
imp 20886 258
imp 20886 89
imp 20888 1003
imp 20889 89
imp 20887 20890
imp 20891 89
imp 20875 20892
imp 20893 89
imp 20874 20894
imp 20895 89
imp 20896 114
imp 20869 20897
imp 20839 20898
all 20899
+ 657 20846
+ 137 20848
= 20901 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
= 18533 388
imp 20910 89
all 20911
imp 20912 89
imp 20913 312
imp 20913 89
* 2958 5
+ 986 20916
* 2958 1
+ 664 20918
= 20917 20919
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
all 20927
imp 20928 89
imp 20929 1173
imp 20929 89
imp 20931 1176
imp 20932 89
imp 20930 20933
imp 20934 89
imp 20915 20935
imp 20936 89
imp 20914 20937
imp 20938 89
= 18533 122
imp 20940 89
all 20941
imp 20942 89
imp 20943 201
imp 20943 89
+ 388 20918
= 20917 20946
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 258
imp 20956 89
imp 20958 1003
imp 20959 89
imp 20957 20960
imp 20961 89
imp 20945 20962
imp 20963 89
imp 20944 20964
imp 20965 89
imp 20966 114
imp 20939 20967
imp 20909 20968
all 20969
all 20970
+ 388 20916
+ 137 20918
= 20972 20973
imp 20974 89
all 20975
imp 20976 89
imp 20977 89
all 20978
imp 20979 89
= 20848 137
imp 20981 89
all 20982
imp 20983 89
imp 20984 312
imp 20984 89
* 2817 5
+ 986 20987
* 2817 1
+ 657 20989
= 20988 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
all 20998
imp 20999 89
imp 21000 1173
imp 21000 89
imp 21002 1176
imp 21003 89
imp 21001 21004
imp 21005 89
imp 20986 21006
imp 21007 89
imp 20985 21008
imp 21009 89
= 20848 122
imp 21011 89
all 21012
imp 21013 89
imp 21014 201
imp 21014 89
+ 388 20989
= 20988 21017
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 21027 258
imp 21027 89
imp 21029 1003
imp 21030 89
imp 21028 21031
imp 21032 89
imp 21016 21033
imp 21034 89
imp 21015 21035
imp 21036 89
imp 21037 114
imp 21010 21038
imp 20980 21039
all 21040
all 21041
all 21042
spec 1218 388 3969
spec 21043 5 21044
spec 20971 17 21045
spec 20900 137 21046
spec 20831 1 21047
+ 248 122
+ 21049 1159
+ 248 137
+ 21051 1161
= 21050 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
+ 1220 2357
+ 17 388
+ 21061 2359
= 21060 21062
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 21069 20799
+ 21061 18531
+ 1222 18533
= 21071 21072
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
= 20832 18534
imp 21080 89
all 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
imp 21079 21086
all 21087
+ 1220 20846
+ 1222 20848
= 21089 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
+ 137 20846
+ 122 20848
= 21098 21099
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
imp 21097 21106
all 21107
all 21108
spec 1234 388 3969
spec 21109 5 21110
spec 21088 17 21111
spec 21070 248 21112
= 7766 21052
imp 21114 89
all 21115
imp 21116 89
imp 21117 89
all 21118
imp 21119 89
+ 0 1161
= 21050 21121
imp 21122 89
all 21123
imp 21124 89
imp 21125 89
all 21126
imp 21127 89
+ 21051 2357
+ 0 2359
= 21129 21130
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
all 21135
imp 21136 89
+ 0 2357
= 21138 18513
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
= 21129 18513
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
imp 21145 21152
imp 21137 21153
+ 248 388
+ 21155 18531
= 21156 18534
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
= 21156 18543
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
imp 18550 21170
imp 21163 21171
all 21172
+ 122 20846
+ 17 20848
= 21174 21175
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
all 21180
imp 21181 89
= 21098 21175
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
imp 21182 21189
imp 21106 21190
all 21191
all 21192
+ 248 5
spec 1085 388 3969
spec 21193 21194 21195
spec 21173 0 21196
spec 21154 2704 21197
+ 21049 1161
= 7766 21199
imp 21200 89
all 21201
imp 21202 89
imp 21203 89
all 21204
imp 21205 89
+ 17 2357
= 21207 21130
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
all 21212
imp 21213 89
imp 21145 21214
+ 17 18531
= 21216 18534
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 18550 21223
all 21224
spec 1109 388 3969
spec 21225 0 21226
spec 21215 21194 21227
mp 21206 21228 3969
mp 21128 21198 21229
+ 21051 1159
= 21231 21121
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
+ 21155 2357
= 21239 18513
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
+ 21155 2359
= 21207 21247
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 21246 21254
spec 21225 2704 21226
spec 21255 0 21256
= 1 21049
+ 51 2506
= 21049 1
+ 4798 17
spec 4830 17 4837
+ 1 122
= 21049 21263
refl 2704
law 21265
subst 21264 248 4798 5004 21266
subst 21260 21261 21259 21262 21267
subst 21258 2704 21259 21268 21266
+ 2506 51
+ 51 122
+ 21271 51
= 21272 1
+ 17 51
+ 51 21274
+ 122 51
+ 51 21276
= 21277 241
= 123 21263
spec 15 17 3969
spec 21279 51 21280
refl 21275
law 21282
subst 21278 21274 2506 21281 21283
+ 21271 1
+ 51 123
= 21285 21286
spec 4835 17 4836
spec 21287 51 21288
subst 21273 21275 21259 21284 21289
s 2506
= 1 21272
+ 2506 0
s 21293
+ 21271 0
s 21295
= 21296 203
add0 2506
law 21298
refl 21294
law 21300
subst 21297 21293 2506 21299 21301
addS 2506 0
law 21303
subst 21273 21294 21291 21302 21304
refl 21270
law 21306
subst 21292 21270 21291 21305 21307
= 1683 203
= 1 21276
= 21276 1
+ 17 0
s 21312
+ 122 0
s 21314
= 21315 203
add0 17
law 21317
refl 21313
law 21319
subst 21316 21312 17 21318 21320
addS 17 0
law 21322
subst 21311 21313 178 21321 21323
refl 21274
law 21325
subst 21310 21274 178 21324 21326
subst 20580 21274 2506 21281 21327
refl 392
law 21329
subst 21309 178 2506 21328 21330
subst 20612 21291 21270 21308 21331
subst 20612 21270 21259 21290 21332
subst 20612 21259 2704 21269 21333
subst 21258 392 388 20618 21334
spec 1244 388 3969
subst 21214 388 2704 21335 21336
subst 21246 0 0 20402 21337
mp 21238 21257 21338
mp 21120 21230 21339
mp 21059 21113 21340
mp 20791 21048 21341
mp 20783 21342 3969
mp 20474 21343 3969
mp 20516 20756 21344
mp 20515 3969 21345
intro 21346
gen 21347
mp 20476 20509 21348
intro 21349
dne 21350
intro 21351
mp 20423 3969 3969
intro 21353
intro 21354
mp 20425 3969 21355
intro 21356
dne 21357
mp 20423 21352 21358
intro 21359
mp 6305 3969 3969
intro 21361
intro 21362
mp 20425 3969 21363
intro 21364
dne 21365
mp 6305 21360 21366
intro 21367
mp 20426 21368 3969
mp 20447 3969 21369
intro 21370
gen 21371
mp 20428 20442 21372
intro 21373
dne 21374
intro 21375
= 178 203
refl 6
law 21378
subst 21377 5 203 3969 21379
subst 20516 6 2680 21380 3969
mp 20413 21376 21381
mp 20412 3969 21382
intro 21383
gen 21384
mp 206 20407 21385
intro 21386
dne 21387
mp 20383 3969 21388
intro 21389
gen 21390
mp 20374 20378 21391
intro 21392
dne 21393
intro 21394
intro 21395
intro 21396
intro 21397
gen 21398
gen 21399
mp 2733 20371 21400
intro 21401
mp 2663 3969 3969
intro 21403
intro 21404
mp 2665 3969 21405
intro 21406
dne 21407
spec 982 5 3969
mp 1828 21409 3969
mp 1767 21408 21410
imp 3771 1173
imp 3773 1176
imp 21413 89
imp 21412 21414
imp 21415 89
= 1089 248
imp 21417 89
all 21418
imp 21419 89
imp 21420 201
imp 21420 89
+ 248 1144
= 3995 21423
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
all 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
imp 21433 258
imp 21433 89
imp 21435 1003
imp 21436 89
imp 21434 21437
imp 21438 89
imp 21422 21439
imp 21440 89
imp 21421 21441
imp 21442 89
imp 21443 89
all 21444
= 989 17
imp 21446 89
all 21447
imp 21448 89
imp 21449 201
imp 21449 89
= 1160 20784
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
imp 21461 258
imp 21461 89
imp 21463 1003
imp 21464 89
imp 21462 21465
imp 21466 89
imp 21451 21467
imp 21468 89
imp 21450 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
spec 1015 17 3969
spec 21474 248 21475
imp 3672 2829
imp 3674 2832
imp 21478 89
imp 21477 21479
imp 21480 89
imp 21420 311
imp 21433 2829
imp 21435 2832
imp 21484 89
imp 21483 21485
imp 21486 89
imp 21422 21487
imp 21488 89
imp 21482 21489
imp 21490 89
mp 21488 3969 3969
intro 21492
intro 21493
mp 21490 3969 21494
intro 21495
dne 21496
imp 21420 7307
imp 7307 21420
imp 21499 89
imp 21498 21500
imp 6309 20516
imp 20516 6309
imp 21503 89
imp 21502 21504
imp 21505 89
imp 266 21506
imp 7730 21507
spec 2626 122 3969
spec 21508 248 21509
mp 2495 21510 3969
mp 1847 21511 3969
mp 21498 3969 3969
intro 21513
intro 21514
mp 21501 21512 21515
intro 21516
dne 21517
mp 21420 21518 3969
mp 7307 3969 21519
intro 21520
mp 21422 21497 21521
mp 21483 3969 3969
intro 21523
intro 21524
mp 21486 21522 21525
intro 21526
dne 21527
imp 21433 3672
imp 3672 21433
imp 21530 89
imp 21529 21531
spec 2646 122 3969
mp 2495 21533 3969
mp 7763 21534 3969
mp 21530 3969 3969
intro 21536
intro 21537
mp 21532 21535 21538
intro 21539
dne 21540
mp 3672 21541 3969
mp 21433 21528 21542
intro 21543
mp 21477 3969 21544
mp 21484 3969 3969
intro 21546
intro 21547
mp 21486 21522 21548
intro 21549
dne 21550
mp 21529 3969 3969
intro 21552
intro 21553
mp 21532 21535 21554
intro 21555
dne 21556
mp 21433 21557 3969
mp 3672 3969 21558
intro 21559
mp 21435 21551 21560
intro 21561
mp 21478 21545 21562
intro 21563
intro 21564
= 989 248
imp 21566 89
all 21567
imp 21568 89
imp 21569 201
imp 21569 89
+ 248 1161
= 1160 21572
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
imp 21582 258
imp 21582 89
imp 21584 1003
imp 21585 89
imp 21583 21586
imp 21587 89
imp 21571 21588
imp 21589 89
imp 21570 21590
imp 21591 89
subst 1252 17 1 3969 8336
subst 21592 1 17 21593 3969
mp 21491 21565 21594
intro 21595
= 1089 17
imp 21597 89
all 21598
imp 21599 89
imp 21600 311
imp 21600 89
= 3995 1145
imp 21603 89
all 21604
imp 21605 89
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 2829
imp 21612 89
imp 21614 2832
imp 21615 89
imp 21613 21616
imp 21617 89
imp 21602 21618
imp 21619 89
imp 21601 21620
imp 21621 89
+ 248 989
= 1065 21623
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
= 18727 21423
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
all 21635
imp 21636 89
imp 1188 6294
imp 1201 7305
imp 1203 7307
imp 21640 89
imp 21639 21641
imp 21642 89
imp 1190 21643
imp 21644 89
imp 21638 21645
imp 21646 89
imp 21592 20220
imp 21647 21648
imp 21637 21649
+ 388 1159
= 21651 21572
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
= 1144 137
imp 21659 89
all 21660
imp 21661 89
imp 21662 312
imp 21662 89
+ 657 2359
= 2358 21665
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 1173
imp 21675 89
imp 21677 1176
imp 21678 89
imp 21676 21679
imp 21680 89
imp 21664 21681
imp 21682 89
imp 21663 21683
imp 21684 89
= 1144 248
imp 21686 89
all 21687
imp 21688 89
imp 21689 201
imp 21689 89
+ 248 2359
= 2358 21692
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21702 258
imp 21702 89
imp 21704 1003
imp 21705 89
imp 21703 21706
imp 21707 89
imp 21691 21708
imp 21709 89
imp 21690 21710
imp 21711 89
imp 21712 114
imp 21685 21713
imp 21658 21714
all 21715
+ 657 2357
= 21717 20763
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
= 1161 388
imp 21725 89
all 21726
imp 21727 89
imp 21728 312
imp 21728 89
+ 664 18533
= 20483 21731
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
all 21739
imp 21740 89
imp 21741 1173
imp 21741 89
imp 21743 1176
imp 21744 89
imp 21742 21745
imp 21746 89
imp 21730 21747
imp 21748 89
imp 21729 21749
imp 21750 89
imp 20803 201
imp 20817 258
imp 20820 1003
imp 21754 89
imp 21753 21755
imp 21756 89
imp 20806 21757
imp 21758 89
imp 21752 21759
imp 21760 89
imp 21761 114
imp 21751 21762
imp 21724 21763
all 21764
all 21765
= 20832 20484
imp 21767 89
all 21768
imp 21769 89
imp 21770 89
all 21771
imp 21772 89
= 2359 122
imp 21774 89
all 21775
imp 21776 89
imp 21777 201
imp 21777 89
+ 388 20848
= 20847 21780
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 21790 258
imp 21790 89
imp 21792 1003
imp 21793 89
imp 21791 21794
imp 21795 89
imp 21779 21796
imp 21797 89
imp 21778 21798
imp 21799 89
imp 21800 114
imp 20869 21801
imp 21773 21802
all 21803
all 21804
all 21805
spec 1218 122 3969
spec 21806 5 21807
spec 21766 248 21808
spec 21716 17 21809
spec 21650 1 21810
= 4043 1057
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
= 15224 3252
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
all 21823
imp 21824 89
+ 17 1142
= 21826 21423
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21825 21833
+ 17 1159
= 21835 6312
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 2356 21842
all 21843
spec 1109 122 3969
spec 21844 248 21845
spec 21834 5 21846
+ 0 5
spec 3 5 3969
+ 0 137
+ 21850 1144
= 21826 21851
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
subst 21858 248 248 14463 3969
subst 21825 21848 5 21849 21859
mp 21818 21847 21860
mp 21630 21811 21861
mp 21622 21862 3969
mp 21443 21863 3969
mp 1352 21596 21864
mp 21481 3969 21865
intro 21866
gen 21867
mp 21445 21476 21868
intro 21869
dne 21870
intro 21871
mp 2596 3969 3969
intro 21873
intro 21874
mp 2658 3969 21875
intro 21876
dne 21877
mp 2596 21872 21878
intro 21879
mp 2657 3969 3969
intro 21881
intro 21882
mp 2658 3969 21883
intro 21884
dne 21885
mp 2657 21880 21886
intro 21887
mp 2659 21888 3969
mp 21416 3969 21889
intro 21890
gen 21891
mp 2661 21411 21892
intro 21893
dne 21894
intro 21895
intro 21896
intro 21897
intro 21898
gen 21899
gen 21900
mp 2679 21402 21901
intro 21902
mp 263 3969 3969
intro 21904
intro 21905
mp 265 3969 21906
intro 21907
dne 21908
spec 262 5 21909
mp 1052 21910 3969
spec 8298 5 8299
mp 1712 3969 3969
intro 21913
intro 21914
mp 1827 3969 21915
intro 21916
dne 21917
mp 1712 21912 21918
subst 1271 5 51 3969 4686
mp 1994 21919 21920
intro 21921
mp 1702 21911 21922
intro 21923
mp 2619 3969 21924
spec 92 5 3969
subst 1029 5 1 3969 21926
intro 21927
mp 2620 21925 21928
intro 21929
intro 21930
intro 21931
gen 21932
gen 21933
mp 2627 21903 21934
intro 21935
imp 3608 1173
imp 3610 1176
imp 21938 89
imp 21937 21939
imp 21940 89
= 1962 137
imp 21942 89
imp 1299 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
imp 1295 21948
imp 21949 89
imp 1961 21950
imp 21951 89
imp 21952 89
all 21953
= 297 388
imp 21955 89
imp 296 21956
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
imp 344 21961
imp 21962 89
imp 340 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
spec 352 17 3969
spec 21968 248 21969
imp 3367 2829
imp 3369 2832
imp 21972 89
imp 21971 21973
imp 21974 89
imp 2452 89
all 21976
imp 21977 89
spec 980 5 3969
spec 21978 1 21979
imp 3333 7305
imp 3335 7307
imp 21982 89
imp 21981 21983
imp 21984 89
imp 7778 1464
imp 7791 20510
imp 7793 7711
imp 21988 89
imp 21987 21989
imp 21990 89
imp 7780 21991
imp 21992 89
imp 21986 21993
imp 21994 89
imp 21995 89
imp 17136 21996
imp 21997 89
imp 21998 89
all 21999
imp 1464 6294
imp 22000 89
imp 7765 22002
imp 22003 89
imp 22001 22004
mp 22003 3969 3969
intro 22006
intro 22007
mp 22005 3969 22008
intro 22009
dne 22010
spec 982 137 3969
mp 7730 22012 3969
mp 7765 22011 22013
imp 16752 20510
imp 16754 7711
imp 22016 89
imp 22015 22017
imp 22018 89
imp 21728 201
imp 21741 258
imp 21743 1003
imp 22022 89
imp 22021 22023
imp 22024 89
imp 21730 22025
imp 22026 89
imp 22020 22027
imp 22028 89
imp 22029 89
all 22030
= 2359 17
imp 22032 89
all 22033
imp 22034 89
imp 22035 201
imp 22035 89
= 20847 20902
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
imp 22047 258
imp 22047 89
imp 22049 1003
imp 22050 89
imp 22048 22051
imp 22052 89
imp 22037 22053
imp 22054 89
imp 22036 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
spec 1015 388 3969
spec 22060 122 22061
imp 16819 20818
imp 16821 2345
imp 22064 89
imp 22063 22065
imp 22066 89
imp 21728 20804
imp 21741 20818
imp 21743 2345
imp 22070 89
imp 22069 22071
imp 22072 89
imp 21730 22073
imp 22074 89
imp 22068 22075
imp 22076 89
mp 22074 3969 3969
intro 22078
intro 22079
mp 22076 3969 22080
intro 22081
dne 22082
= 3508 388
imp 22084 89
all 22085
imp 22086 89
spec 191 137 3969
= 19697 388
imp 22089 89
all 22090
imp 22091 89
= 3508 664
imp 22093 89
all 22094
imp 22095 89
= 5655 835
imp 22097 89
all 22098
imp 22099 89
= 5655 5
imp 22101 89
all 22102
imp 22103 89
imp 19710 22104
imp 22100 22105
= 6742 17
imp 22107 89
all 22108
imp 22109 89
= 6742 5
imp 22111 89
all 22112
imp 22113 89
imp 118 22114
imp 22110 22115
all 22116
spec 135 706 3969
spec 22117 657 22118
spec 22106 137 22119
subst 7285 657 706 3969 6398
spec 102 706 3969
subst 22104 706 657 22121 22122
mp 22096 22120 22123
= 2359 5
imp 22125 89
all 22126
imp 22127 89
imp 202 19710
imp 22128 22129
spec 1248 657 3969
spec 22130 137 22131
mp 21728 22132 3969
spec 1250 657 3969
mp 20668 22134 3969
= 664 1
subst 3277 137 0 3969 20752
subst 20395 0 137 22137 14479
subst 22136 706 51 22138 3969
mp 7263 22135 22139
intro 22140
mp 7765 22133 22141
mp 22092 22124 22142
mp 22087 22088 22143
intro 22144
mp 21730 22083 22145
mp 22069 3969 3969
intro 22147
intro 22148
mp 22072 22146 22149
intro 22150
dne 22151
imp 21741 16819
imp 16819 21741
imp 22154 89
imp 22153 22155
= 137 1317
imp 22157 89
all 22158
imp 22159 89
imp 22160 16819
imp 16819 22160
imp 22162 89
imp 22161 22163
imp 1290 6294
* 248 137
+ 22166 1
= 22167 664
imp 22168 89
imp 1299 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
imp 1295 22174
imp 22175 89
imp 22165 22176
imp 22177 89
= 249 835
imp 22179 89
all 22180
imp 22181 89
= 59 868
imp 22183 89
all 22184
imp 22185 89
imp 259 6407
imp 22186 22187
all 22188
imp 22189 89
imp 22182 22190
imp 22191 89
imp 7745 89
= 1962 835
imp 22194 89
imp 1299 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
imp 1295 22200
imp 22201 89
imp 1961 22202
imp 22203 89
imp 1321 16873
imp 16873 1321
imp 22206 89
imp 22205 22207
imp 22208 89
imp 22204 22209
imp 22193 22210
imp 22192 22211
spec 2067 657 3969
spec 22212 122 22213
mp 20668 22214 3969
mp 20669 22215 3969
mp 22178 22216 3969
mp 22161 3969 3969
intro 22218
intro 22219
mp 22164 22217 22220
intro 22221
dne 22222
imp 21741 22160
imp 22160 21741
imp 22225 89
imp 22224 22226
+ 51 2359
= 20792 22228
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 21741 22235
imp 22235 21741
imp 22237 89
imp 22236 22238
imp 22239 89
= 20792 20763
imp 22241 89
all 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
imp 19705 2543
all 22248
all 22249
imp 3520 89
imp 22250 22251
imp 22252 89
imp 22253 89
imp 368 22254
imp 22255 89
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
= 657 706
= 664 708
= 179 868
imp 22265 89
all 22266
imp 22267 89
* 5 2951
s 22269
+ 22270 1
= 22271 394
imp 22272 89
all 22273
imp 22274 89
+ 399 22269
= 137 22276
imp 22277 89
all 22278
imp 22279 89
imp 22280 89
imp 22275 22281
imp 22282 89
imp 387 22283
imp 22268 22284
all 22285
all 22286
imp 17707 89
imp 22287 22288
imp 22289 89
imp 22290 89
imp 368 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
all 22297
imp 22298 89
= 20832 18543
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
all 22304
imp 22305 89
+ 835 20848
= 20847 22307
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
all 22315
imp 22316 89
+ 51 18533
= 20832 22318
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
all 22323
imp 22324 89
imp 22317 22325
imp 22325 22317
imp 22327 89
imp 22326 22328
imp 22329 89
= 388 1317
imp 22331 89
all 22332
imp 22333 89
imp 22317 22334
imp 22334 22317
imp 22336 89
imp 22335 22337
imp 22338 89
imp 22330 22339
imp 22306 22340
imp 22299 22341
imp 22264 22342
imp 22193 22343
imp 22192 22344
= 249 868
imp 22346 89
all 22347
imp 22348 89
= 59 2951
imp 22350 89
all 22351
imp 22352 89
imp 259 7418
imp 22353 22354
all 22355
imp 22356 89
imp 22349 22357
imp 22358 89
= 835 248
imp 22360 89
= 835 934
= 179 2951
imp 22363 89
all 22364
imp 22365 89
* 5 2958
s 22367
+ 22368 1
= 22369 394
imp 22370 89
all 22371
imp 22372 89
+ 399 22367
= 137 22374
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
imp 22373 22379
imp 22380 89
imp 387 22381
imp 22366 22382
all 22383
all 22384
= 810 5152
imp 22386 89
all 22387
imp 22388 89
+ 5157 122
= 17 22390
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
imp 22389 22395
imp 22396 89
imp 22397 89
imp 22385 22398
imp 22399 89
imp 22400 89
imp 368 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
+ 868 20918
= 20917 22410
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
+ 51 20848
= 21174 22421
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
imp 22427 89
imp 22420 22428
imp 22428 22420
imp 22430 89
imp 22429 22431
imp 22432 89
= 657 1317
imp 22434 89
all 22435
imp 22436 89
imp 22420 22437
imp 22437 22420
imp 22439 89
imp 22438 22440
imp 22441 89
imp 22433 22442
imp 21182 22443
imp 22409 22444
imp 22362 22445
imp 22361 22446
imp 22359 22447
all 22448
= 249 2951
imp 22450 89
all 22451
imp 22452 89
= 59 2958
imp 22454 89
all 22455
imp 22456 89
imp 259 7514
imp 22457 22458
all 22459
imp 22460 89
imp 22453 22461
imp 22462 89
= 868 248
imp 22464 89
= 868 4326
* 5 2817
s 22467
+ 22468 1
= 22469 394
imp 22470 89
all 22471
imp 22472 89
+ 399 22467
= 137 22474
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
imp 22473 22479
imp 22480 89
imp 387 22481
imp 2142 22482
all 22483
all 22484
imp 22485 2177
imp 22486 89
imp 22487 89
imp 368 22488
imp 22489 89
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
+ 122 20916
+ 17 20918
= 22497 22498
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
all 22503
imp 22504 89
+ 2951 20989
= 20988 22506
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
+ 51 20918
= 22497 22517
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22516 22524
imp 22524 22516
imp 22526 89
imp 22525 22527
imp 22528 89
imp 22516 2387
imp 2387 22516
imp 22531 89
imp 22530 22532
imp 22533 89
imp 22529 22534
imp 22505 22535
imp 22496 22536
imp 22466 22537
imp 22465 22538
imp 22463 22539
all 22540
all 22541
= 249 2958
imp 22543 89
all 22544
imp 22545 89
= 59 2817
imp 22547 89
all 22548
imp 22549 89
= 1 2958
imp 259 22551
imp 22550 22552
all 22553
imp 22554 89
imp 22546 22555
imp 22556 89
= 2951 248
imp 22558 89
= 2951 274
+ 122 20987
+ 17 20989
= 22561 22562
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
all 22567
imp 22568 89
* 2815 5
+ 986 22570
* 2815 1
+ 2958 22572
= 22571 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
+ 51 20989
= 22561 22584
imp 22585 89
all 22586
imp 22587 89
imp 22588 89
all 22589
imp 22590 89
imp 22583 22591
imp 22591 22583
imp 22593 89
imp 22592 22594
imp 22595 89
imp 22583 2387
imp 2387 22583
imp 22598 89
imp 22597 22599
imp 22600 89
imp 22596 22601
imp 22569 22602
imp 2188 22603
imp 22560 22604
imp 22559 22605
imp 22557 22606
all 22607
all 22608
all 22609
= 249 2817
imp 22611 89
all 22612
imp 22613 89
= 59 2815
imp 22615 89
all 22616
imp 22617 89
= 1 2817
imp 259 22619
imp 22618 22620
all 22621
imp 22622 89
imp 22614 22623
imp 22624 89
= 2958 248
imp 22626 89
= 2958 274
+ 122 22570
+ 17 22572
= 22629 22630
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
* 3041 5
+ 986 22638
* 3041 1
+ 664 22640
= 22639 22641
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
+ 51 22572
= 22629 22652
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
imp 22651 22659
imp 22659 22651
imp 22661 89
imp 22660 22662
imp 22663 89
imp 22651 2387
imp 2387 22651
imp 22666 89
imp 22665 22667
imp 22668 89
imp 22664 22669
imp 22637 22670
imp 2188 22671
imp 22628 22672
imp 22627 22673
imp 22625 22674
all 22675
all 22676
all 22677
all 22678
spec 2403 657 3969
spec 22679 137 22680
spec 22610 137 22681
spec 22542 122 22682
spec 22449 17 22683
spec 22345 17 22684
mp 20668 22685 3969
mp 20669 22686 3969
mp 22263 22687 3969
mp 22262 22688 3969
= 21216 18543
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
spec 1445 657 3969
spec 22696 17 22697
mp 22247 22689 22698
= 21717 21130
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22706 89
+ 664 18531
+ 0 18533
= 22708 22709
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
imp 1290 1464
* 248 388
+ 22719 1
= 22720 835
imp 22721 89
imp 1299 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 1295 22727
imp 22728 89
imp 22718 22729
imp 22730 89
= 21216 22318
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 22317 22738
imp 22738 22317
imp 22740 89
imp 22739 22741
imp 22742 89
imp 22299 22743
imp 22731 22744
imp 22717 22745
imp 22192 22746
+ 835 20846
+ 0 20848
= 22748 22749
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
imp 22756 89
= 2427 868
imp 22758 89
imp 1299 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 1295 22764
imp 22765 89
imp 2425 22766
imp 22767 89
imp 828 22382
all 22769
all 22770
imp 22771 922
imp 22772 89
imp 22773 89
imp 368 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
+ 17 20846
= 22783 22421
imp 22784 89
all 22785
imp 22786 89
imp 22787 89
all 22788
imp 22789 89
imp 22420 22790
imp 22790 22420
imp 22792 89
imp 22791 22793
imp 22794 89
imp 22782 22795
imp 22768 22796
imp 22757 22797
imp 22359 22798
all 22799
+ 868 1087
= 22801 2416
imp 22802 89
all 22803
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
imp 828 22482
all 22810
all 22811
imp 22812 922
imp 22813 89
imp 22814 89
imp 368 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
+ 2951 989
= 988 22824
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 22834 2471
imp 2471 22834
imp 22836 89
imp 22835 22837
imp 22838 89
imp 22823 22839
imp 2438 22840
imp 22809 22841
imp 2414 22842
all 22843
all 22844
mp 2572 3969 3969
intro 22846
intro 22847
mp 2574 3969 22848
intro 22849
dne 22850
mp 2484 3969 3969
intro 22852
intro 22853
mp 2571 22851 22854
intro 22855
dne 22856
spec 2483 137 22857
spec 22845 657 22858
spec 22800 122 22859
spec 22747 17 22860
mp 20668 22861 3969
= 21216 22709
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
all 22867
imp 22868 89
imp 22869 22128
spec 1054 657 3969
spec 22870 137 22871
mp 22706 22872 3969
mp 21728 22145 22873
intro 22874
mp 22707 22862 22875
mp 22178 22876 3969
mp 22262 22877 3969
mp 22240 22699 22878
mp 22224 3969 3969
intro 22880
intro 22881
mp 22227 22879 22882
intro 22883
dne 22884
mp 21741 22885 3969
mp 22160 22223 22886
intro 22887
mp 22153 3969 22888
mp 22225 3969 3969
intro 22890
intro 22891
mp 22227 22879 22892
intro 22893
dne 22894
mp 22162 3969 3969
intro 22896
intro 22897
mp 22164 22217 22898
intro 22899
dne 22900
mp 16819 22901 3969
mp 22160 22895 22902
intro 22903
mp 22154 22889 22904
intro 22905
mp 22154 3969 3969
intro 22907
intro 22908
mp 22156 22906 22909
intro 22910
dne 22911
mp 16819 22912 3969
mp 21741 22152 22913
intro 22914
mp 22063 3969 22915
mp 22070 3969 3969
intro 22917
intro 22918
mp 22072 22146 22919
intro 22920
dne 22921
mp 22153 3969 3969
intro 22923
intro 22924
mp 22156 22906 22925
intro 22926
dne 22927
mp 21741 22928 3969
mp 16819 3969 22929
intro 22930
mp 21743 22922 22931
intro 22932
mp 22064 22916 22933
intro 22934
intro 22935
= 2359 657
imp 22937 89
all 22938
imp 22939 89
imp 22940 201
imp 22940 89
imp 22317 258
imp 22317 89
imp 22944 1003
imp 22945 89
imp 22943 22946
imp 22947 89
imp 22942 22948
imp 22949 89
imp 22941 22950
imp 22951 89
subst 2338 388 1 3969 20617
subst 22952 1 388 22953 3969
mp 22077 22936 22954
intro 22955
imp 20480 20804
imp 20494 20818
imp 20496 2345
imp 22959 89
imp 22958 22960
imp 22961 89
imp 20482 22962
imp 22963 89
imp 22957 22964
imp 22965 89
= 18512 21665
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
= 18532 21731
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
= 657 0
imp 21777 22981
imp 21790 7263
imp 21792 7266
imp 22984 89
imp 22983 22985
imp 22986 89
imp 21779 22987
imp 22988 89
imp 22982 22989
imp 22990 89
imp 22952 20632
imp 22991 22992
imp 22980 22993
+ 388 20846
= 22995 22307
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
= 18533 137
imp 23003 89
all 23004
imp 23005 89
imp 23006 312
imp 23006 89
+ 657 20918
= 20917 23009
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 1173
imp 23019 89
imp 23021 1176
imp 23022 89
imp 23020 23023
imp 23024 89
imp 23008 23025
imp 23026 89
imp 23007 23027
imp 23028 89
= 18533 664
imp 23030 89
all 23031
imp 23032 89
imp 23033 201
imp 23033 89
imp 22420 258
imp 22420 89
imp 23037 1003
imp 23038 89
imp 23036 23039
imp 23040 89
imp 23035 23041
imp 23042 89
imp 23034 23043
imp 23044 89
imp 23045 114
imp 23029 23046
imp 23002 23047
all 23048
+ 657 20916
= 23050 20973
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
all 23055
imp 23056 89
= 20848 388
imp 23058 89
all 23059
imp 23060 89
imp 23061 312
imp 23061 89
+ 664 20989
= 20988 23064
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 23074 1173
imp 23074 89
imp 23076 1176
imp 23077 89
imp 23075 23078
imp 23079 89
imp 23063 23080
imp 23081 89
imp 23062 23082
imp 23083 89
imp 23084 21038
imp 23057 23085
all 23086
all 23087
+ 388 20987
+ 137 20989
= 23089 23090
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
= 20918 137
imp 23098 89
all 23099
imp 23100 89
imp 23101 312
imp 23101 89
+ 657 22572
= 22571 23104
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
imp 23114 1173
imp 23114 89
imp 23116 1176
imp 23117 89
imp 23115 23118
imp 23119 89
imp 23103 23120
imp 23121 89
imp 23102 23122
imp 23123 89
= 20918 122
imp 23125 89
all 23126
imp 23127 89
imp 23128 201
imp 23128 89
+ 388 22572
= 22571 23131
imp 23132 89
all 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
all 23139
imp 23140 89
imp 23141 258
imp 23141 89
imp 23143 1003
imp 23144 89
imp 23142 23145
imp 23146 89
imp 23130 23147
imp 23148 89
imp 23129 23149
imp 23150 89
imp 23151 114
imp 23124 23152
imp 23097 23153
all 23154
all 23155
all 23156
spec 1218 657 3969
spec 23157 5 23158
spec 23088 137 23159
spec 23049 388 23160
spec 22994 1 23161
+ 21271 2357
+ 51 657
+ 23164 2359
= 23163 23165
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
+ 1220 18531
+ 17 664
+ 23174 18533
= 23173 23175
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
imp 23182 22980
+ 21061 20846
= 23184 21090
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
= 22995 21099
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
imp 23191 23198
all 23199
+ 1220 20916
+ 1222 20918
= 23201 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
+ 137 20916
+ 122 20918
= 23210 23211
imp 23212 89
all 23213
imp 23214 89
imp 23215 89
all 23216
imp 23217 89
imp 23209 23218
all 23219
all 23220
spec 1234 657 3969
spec 23221 5 23222
spec 23200 137 23223
spec 23183 51 23224
= 21138 23165
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
= 23163 21130
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
+ 51 137
+ 23240 18531
= 23241 22709
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
+ 0 18531
= 23249 18543
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
= 23241 18543
imp 23257 89
all 23258
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
imp 23256 23263
imp 23248 23264
+ 51 388
+ 23266 20846
= 23267 21099
imp 23268 89
all 23269
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
= 23267 21175
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 21182 23281
imp 23274 23282
all 23283
= 23210 22498
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 22505 23291
imp 23218 23292
all 23293
all 23294
spec 1085 657 3969
spec 23295 4831 23296
spec 23284 0 23297
spec 23265 23240 23298
+ 21271 2359
= 21138 23300
imp 23301 89
all 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
imp 23256 22869
= 22783 21099
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
imp 21182 23315
all 23316
spec 1109 657 3969
spec 23317 0 23318
spec 23308 4831 23319
mp 23307 23320 3969
mp 23239 23299 23321
+ 23164 2357
= 23323 21130
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
+ 51 664
+ 23331 18531
= 23332 18543
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
+ 23331 18533
= 21216 23340
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 23339 23347
spec 23317 23240 23318
spec 23348 0 23349
= 1 23266
= 708 1
+ 137 51
spec 18930 51 18931
+ 388 51
= 1 23355
= 23355 1
+ 137 0
s 23358
+ 388 0
s 23360
= 23361 203
add0 137
law 23363
refl 23359
law 23365
subst 23362 23358 137 23364 23366
addS 137 0
law 23368
subst 23357 23359 706 23367 23369
refl 23353
law 23371
subst 23356 23353 706 23370 23372
subst 23352 23353 23240 23354 23373
subst 23351 706 657 22121 23374
spec 1244 657 3969
subst 22869 657 23240 23375 23376
subst 23339 0 0 20402 23377
mp 23330 23350 23378
mp 23232 23322 23379
mp 23172 23225 23380
mp 22973 23162 23381
mp 22966 23382 3969
mp 22029 23383 3969
mp 19778 22956 23384
mp 22067 3969 23385
intro 23386
gen 23387
mp 22031 22062 23388
intro 23389
dne 23390
intro 23391
mp 21995 3969 3969
intro 23393
intro 23394
mp 21997 3969 23395
intro 23396
dne 23397
mp 21995 23392 23398
intro 23399
mp 17136 3969 3969
intro 23401
intro 23402
mp 21997 3969 23403
intro 23404
dne 23405
mp 17136 23400 23406
intro 23407
mp 21998 23408 3969
mp 22019 3969 23409
intro 23410
gen 23411
mp 22000 22014 23412
intro 23413
dne 23414
mp 21985 3969 23415
intro 23416
gen 23417
mp 978 21980 23418
intro 23419
dne 23420
mp 21975 3969 23421
intro 23422
gen 23423
mp 21954 21970 23424
intro 23425
dne 23426
mp 21941 3969 23427
intro 23428
gen 23429
mp 20374 20378 23430
intro 23431
dne 23432
intro 23433
intro 23434
intro 23435
intro 23436
gen 23437
gen 23438
mp 2618 21936 23439
intro 23440
= 203 248
refl 122
law 23443
subst 2489 122 51 3969 23444
subst 23442 51 122 23445 14463
subst 20632 274 248 23446 3969
mp 2345 3969 23447
intro 23448
= 707 657
imp 23450 89
all 23451
imp 23452 89
= 21651 2371
imp 23454 89
all 23455
imp 23456 89
imp 23457 89
all 23458
imp 23459 89
= 21717 18513
imp 23461 89
all 23462
imp 23463 89
imp 23464 89
all 23465
imp 23466 89
imp 2950 20516
imp 22096 23468
imp 23467 23469
imp 17485 114
imp 19705 23471
imp 18550 23472
all 23473
spec 1435 388 3969
spec 23474 122 23475
spec 23470 51 23476
= 21835 2371
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
= 21651 2349
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
all 23489
imp 23490 89
= 21717 7781
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 18520 23467
imp 23498 23499
= 22708 18534
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
= 22708 18543
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 18550 23514
imp 23507 23515
all 23516
spec 21193 122 21195
spec 23517 1 23518
spec 23500 51 23519
= 21835 1191
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
= 21207 7781
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
imp 18520 23534
spec 21225 1 21226
spec 23535 122 23536
imp 2387 89
imp 2387 23484
imp 23538 23527
imp 23540 89
imp 23539 23541
= 810 2933
imp 23543 89
all 23544
imp 23545 89
+ 2938 122
= 17 23547
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
imp 23546 23552
imp 23553 89
imp 23554 89
imp 22250 23555
imp 23556 89
imp 23557 89
imp 368 23558
imp 23559 89
imp 23560 89
all 23561
imp 23562 89
imp 23563 89
all 23564
imp 23565 89
= 21207 22228
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 22160 23573
imp 22160 89
= 21207 21665
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
imp 23575 23582
imp 23583 89
imp 23574 23584
imp 23585 89
imp 23566 23586
imp 828 22284
all 23588
all 23589
imp 23590 922
imp 23591 89
imp 23592 89
imp 368 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 2232 22738
= 21216 21731
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 2309 23609
imp 23610 89
imp 23602 23611
imp 23612 89
imp 23601 23613
all 23614
= 657 203
imp 2232 22790
= 22783 20902
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 2309 23624
imp 23625 89
imp 23617 23626
imp 23627 89
imp 933 23628
all 23629
all 23630
imp 245 23631
imp 23616 23632
spec 2326 388 3969
spec 23633 122 23634
mp 2347 23635 3969
= 0 122
imp 23637 89
= 2 137
imp 23639 89
all 23640
imp 23641 89
spec 20388 122 20389
spec 107 122 3969
mp 23642 23643 23644
spec 1250 388 3969
mp 2344 23646 3969
subst 2489 122 0 3969 23444
subst 20395 0 122 23648 14479
subst 20632 274 51 23649 3969
mp 20818 23647 23650
intro 23651
subst 201 0 122 3969 20402
mp 6294 23652 23653
intro 23654
mp 23638 23645 23655
mp 513 23636 23656
spec 23615 17 23657
spec 23587 1 23658
mp 2188 23659 3969
mp 23540 3969 3969
intro 23661
intro 23662
mp 23542 23660 23663
intro 23664
dne 23665
mp 23538 23666 3969
mp 23527 23537 23667
mp 23491 23520 23668
= 18512 20763
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
= 20792 18513
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 18520
imp 23676 23684
spec 21193 1 21195
spec 18560 5 23686
spec 23685 51 23687
= 21207 20763
imp 23689 89
all 23690
imp 23691 89
imp 23692 89
all 23693
imp 23694 89
imp 23683 23695
spec 21225 5 21226
spec 23696 1 23697
mp 2356 23698 3969
mp 21842 23688 23699
mp 2379 3969 3969
intro 23701
intro 23702
mp 2382 3969 23703
intro 23704
dne 23705
mp 2370 23706 3969
mp 2378 23700 23707
mp 23484 23669 23708
mp 23460 23477 23709
subst 2338 388 274 3969 20617
subst 20564 274 388 23711 17780
mp 23453 23710 23712
spec 2328 388 3969
mp 2344 23714 3969
mp 2333 23713 23715
mp 7305 23449 23716
intro 23717
dne 23718
intro 23719
mp 2388 3969 23720
mp 2380 3969 3969
intro 23722
intro 23723
mp 2382 3969 23724
intro 23725
dne 23726
= 20792 7781
imp 23728 89
all 23729
imp 23730 89
imp 23731 89
all 23732
imp 23733 89
imp 18520 23683
imp 23734 23735
imp 18550 22306
imp 21086 23737
all 23738
spec 21193 5 21195
spec 23739 1 23740
spec 23736 51 23741
mp 2356 23742 3969
mp 23539 3969 3969
intro 23744
intro 23745
mp 23542 23660 23746
intro 23747
dne 23748
mp 2387 23749 3969
mp 23484 23743 23750
mp 2378 23727 23751
intro 23752
mp 2389 23721 23753
intro 23754
intro 23755
intro 23756
intro 23757
intro 23758
intro 23759
intro 23760
gen 23761
gen 23762
gen 23763
gen 23764
gen 23765
gen 23766
mp 2404 23441 23767
intro 23768
mp 253 3969 3969
intro 23770
intro 23771
mp 265 3969 23772
intro 23773
dne 23774
intro 23775
gen 23776
mp 2329 23769 23777
intro 23778
= 178 1317
imp 23780 89
all 23781
imp 23782 89
imp 23783 2307
imp 23783 89
imp 23785 2316
imp 23786 89
imp 23784 23787
imp 23788 89
imp 2138 23789
all 23790
imp 2322 23791
all 23792
= 0 1317
imp 23794 89
all 23795
imp 23796 89
imp 23797 2471
imp 23797 89
imp 23799 1106
imp 23800 89
imp 23798 23801
imp 23802 89
imp 2111 23803
all 23804
ind 2322
imp 372 918
all 23807
all 23808
imp 23809 2100
imp 23810 89
imp 23811 89
imp 368 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23820 258
spec 2113 5 3969
spec 23821 1 23822
mp 2111 23823 3969
subst 260 1 51 23824 4708
= 2299 1066
imp 23826 89
all 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
spec 1445 17 3969
spec 23832 51 23833
subst 2307 51 1 23825 23834
intro 23835
mp 23798 3969 23836
+ 0 0
= 0 23838
spec 23795 0 3969
= 1 23838
add0 0
law 23842
refl 23838
law 23844
subst 23841 23838 0 23843 23845
mp 23839 23840 23846
intro 23847
mp 23797 3969 23848
intro 23849
dne 23850
intro 23851
mp 23800 23837 23852
intro 23853
intro 23854
gen 23855
mp 23805 23806 23856
= 179 4326
imp 23858 89
all 23859
imp 23860 89
imp 23861 2158
all 23862
all 23863
imp 17448 89
imp 23864 23865
imp 23866 89
imp 23867 89
imp 368 23868
imp 23869 89
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
all 23874
imp 23875 89
* 1 137
= 5 23877
imp 23878 89
imp 23566 23879
imp 23880 89
imp 23881 89
all 23882
imp 23883 89
imp 23876 23884
imp 938 2543
all 23886
all 23887
imp 23888 2127
imp 23889 89
imp 23890 89
imp 368 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
all 23897
imp 23898 89
imp 2142 22284
all 23900
all 23901
imp 23902 2177
imp 23903 89
imp 23904 89
imp 368 23905
imp 23906 89
imp 23907 89
all 23908
imp 23909 89
imp 23910 89
all 23911
imp 23912 89
= 5 18758
imp 23914 89
imp 23913 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23899 23920
all 23921
spec 2199 17 3969
spec 23922 5 23923
spec 23885 1 23924
mp 2138 23925 3969
= 274 1317
imp 23927 89
all 23928
imp 23929 89
+ 51 1144
= 3251 23931
imp 23932 89
all 23933
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
imp 23930 23938
imp 23930 89
+ 388 1144
= 3251 23941
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
all 23946
imp 23947 89
imp 23940 23948
imp 23949 89
imp 23939 23950
imp 23951 89
subst 1271 5 2189 3969 4686
* 388 388
+ 23954 1142
= 23955 23931
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
+ 18648 1142
+ 23954 1144
= 23963 23964
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
* 122 657
+ 23972 1159
* 657 657
+ 23974 1161
= 23973 23975
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
+ 23974 1159
= 23983 2349
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
= 23973 2349
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23990 23997
imp 23982 23998
* 137 664
+ 24000 2357
= 24001 7781
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
= 24001 18513
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
imp 18520 24015
imp 24008 24016
all 24017
* 122 122
spec 18561 2189 18562
spec 24018 24019 24020
spec 23999 51 24021
= 21826 23941
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
all 24027
imp 24028 89
= 2348 1162
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
+ 322 1159
+ 6504 1161
= 24037 24038
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
imp 24036 24045
+ 156 2357
= 24047 18594
imp 24048 89
all 24049
imp 24050 89
imp 24051 89
all 24052
imp 24053 89
imp 23734 24054
all 24055
spec 18615 1 18616
spec 24056 122 24057
spec 24046 122 24058
= 21826 23931
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
all 24064
imp 24065 89
imp 2387 24066
imp 23538 24029
imp 24068 89
imp 24067 24069
imp 22160 23484
= 21835 1162
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
imp 23575 24078
imp 24079 89
imp 24071 24080
imp 24081 89
imp 23566 24082
spec 24083 1 3969
mp 2188 24084 3969
mp 24068 3969 3969
intro 24086
intro 24087
mp 24070 24085 24088
intro 24089
dne 24090
= 21276 1317
imp 24092 89
all 24093
imp 24094 89
imp 24095 23538
imp 23538 24095
imp 24097 89
imp 24096 24098
spec 2284 17 3969
mp 24096 3969 3969
intro 24101
intro 24102
mp 24099 24100 24103
intro 24104
dne 24105
subst 21310 21274 2506 21281 21326
subst 20580 2506 21274 24107 21328
subst 1321 178 21274 24108 3969
mp 24095 24106 24109
mp 23538 24091 24110
mp 24029 24059 24111
mp 23971 24022 24112
= 137 274
= 388 203
= 1160 2371
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 245 24122
imp 24115 24123
spec 2297 137 3969
spec 24124 122 24125
mp 24114 24126 3969
mp 513 24127 3969
mp 23962 24113 24128
subst 23484 2189 5 23953 24129
intro 24130
mp 23939 3969 24131
spec 56 122 3969
* 51 657
+ 24134 1161
= 21835 24135
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
all 24140
imp 24141 89
refl 2189
law 24143
+ 13730 1161
= 24037 24145
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
imp 2378 24152
spec 24056 51 24057
spec 24153 122 24154
mp 24067 3969 3969
intro 24156
intro 24157
mp 24070 24085 24158
intro 24159
dne 24160
= 1 274
subst 24162 178 2506 21328 20585
subst 21311 2506 178 24163 21281
mp 24097 3969 3969
intro 24165
intro 24166
mp 24099 24100 24167
intro 24168
dne 24169
mp 23538 24170 3969
subst 1321 21274 178 24164 24171
mp 23930 3969 24172
intro 24173
dne 24174
mp 2387 24161 24175
mp 24066 24155 24176
subst 24142 2189 2189 24144 24177
subst 23997 19588 122 24133 24178
subst 24078 2189 5 23953 24179
intro 24180
mp 23949 24132 24181
intro 24182
intro 24183
mp 2190 3969 3969
intro 24185
intro 24186
mp 2192 3969 24187
intro 24188
dne 24189
mp 2190 24184 24190
intro 24191
mp 2188 3969 3969
intro 24193
intro 24194
mp 2192 3969 24195
intro 24196
dne 24197
mp 2188 24192 24198
intro 24199
mp 2193 24200 3969
mp 23952 3969 24201
intro 24202
gen 24203
mp 2195 23926 24204
intro 24205
dne 24206
intro 24207
gen 24208
intro 24209
gen 24210
mp 23793 23857 24211
intro 24212
intro 24213
gen 24214
gen 24215
mp 2327 23779 24216
intro 24217
mp 245 20384 3969
+ 24019 1087
= 24220 2464
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
all 24225
imp 24226 89
* 122 0
+ 986 24228
= 24229 2287
imp 24230 89
all 24231
imp 24232 89
spec 24225 0 3969
* 17 0
+ 494 24235
= 24236 17364
spec 24231 1 3969
+ 986 5063
+ 51 64
= 24239 24240
subst 1252 17 6 3969 8336
* 1 1
* 203 0
+ 24243 24244
* 203 5
+ 51 24246
= 24245 24247
subst 1271 5 203 3969 4686
s 6
* 24250 0
+ 1653 24251
= 24252 1
+ 1 24243
+ 1 24254
+ 51 24255
* 2680 1
+ 51 24257
* 24250 5
+ 51 24259
= 1 24260
= 24260 241
= 24259 1
* 4829 1
+ 51 4831
* 24265 5
= 24266 1
* 241 1
+ 55 24268
* 4831 5
+ 354 24270
= 24271 1
+ 1 24268
+ 5 24270
= 24274 8
= 24270 1
+ 55 24243
+ 354 494
+ 1 494
= 24278 24279
spec 56 1 3969
refl 24277
law 24282
subst 24280 55 1 24281 24283
spec 8537 1 8538
spec 8536 1 24285
subst 24276 24277 24254 24284 24286
refl 24273
law 24288
subst 24275 24268 24254 24287 24289
+ 1 24270
= 24271 24291
refl 24269
law 24293
subst 24292 55 1 24281 24294
subst 24272 24273 24255 24290 24295
* 24265 1
+ 55 8534
= 24297 24298
spec 8537 241 8538
spec 24299 1 24300
subst 24267 24269 24255 24296 24301
= 24259 64
= 24250 1
+ 241 51
+ 4831 51
= 24306 1
+ 51 5057
+ 51 2275
= 24309 241
spec 15 1 3969
spec 14 51 24311
refl 24308
law 24313
subst 24310 5057 241 24312 24314
spec 4835 1 4836
spec 4834 51 24316
subst 24307 24308 4829 24315 24317
s 241
= 1 24306
+ 241 0
s 24321
+ 4831 0
s 24323
= 24324 203
add0 241
law 24326
refl 24322
law 24328
subst 24325 24321 241 24327 24329
addS 241 0
law 24331
subst 24307 24322 24319 24330 24332
refl 24305
law 24334
subst 24320 24305 24319 24333 24335
= 24250 203
= 6 1
= 1 2275
= 2275 1
s 13148
+ 5 0
s 24342
= 24343 203
add0 1
law 24345
refl 24341
law 24347
subst 24344 13148 1 24346 24348
addS 1 0
law 24350
subst 24340 24341 203 24349 24351
refl 5057
law 24353
subst 24339 5057 203 24352 24354
subst 24338 5057 241 24312 24355
refl 2680
law 24357
subst 24337 203 241 24356 24358
subst 24304 24319 24305 24336 24359
subst 24304 24305 4829 24318 24360
refl 24257
law 24362
subst 24303 2680 4829 24361 24363
subst 24263 24264 24255 24302 24364
refl 24258
law 24366
subst 24262 24257 24255 24365 24367
subst 24261 24258 24256 24368 24367
+ 24256 0
add0 24256
law 24371
* 2680 0
+ 24256 24373
+ 5 494
+ 5 24375
+ 51 24376
+ 24377 24251
+ 24377 1
= 24378 24379
= 24251 1
* 4829 0
mul0 4829
law 24383
= 24251 5063
refl 24373
law 24386
subst 24385 2680 4829 24361 24387
subst 24381 24382 0 24384 24388
refl 24374
law 24390
subst 24380 24373 0 24389 24391
+ 1 24251
= 24252 24393
* 203 203
= 1653 1
* 241 241
* 4831 4831
= 24398 1
+ 241 24254
spec 4834 24254 24316
* 1 241
+ 8511 24402
* 51 4831
* 5 4831
+ 24404 24405
= 24406 1
+ 241 24402
+ 4831 24405
= 24409 4832
= 24405 1
+ 52 24243
* 5 51
+ 24413 494
= 24414 24279
spec 53 1 3969
refl 24412
law 24417
subst 24415 52 1 24416 24418
* 5 241
+ 24413 59
= 24420 24421
spec 74 1 3969
spec 73 51 24423
spec 24422 1 24424
subst 24411 24412 24254 24419 24425
refl 24408
law 24427
subst 24410 24402 24254 24426 24428
+ 1 24405
= 24406 24430
= 24404 1
+ 1639 354
= 24433 1
+ 51 55
+ 51 354
= 24436 241
refl 24435
law 24438
subst 24437 55 1 24281 24439
+ 1 354
= 24433 24441
refl 8512
law 24443
subst 24442 1639 51 8501 24444
subst 24434 24435 241 24440 24445
spec 8513 1 8519
subst 24432 8512 241 24446 24447
refl 24403
law 24449
subst 24431 8511 241 24448 24450
subst 24407 24408 24400 24429 24451
spec 8536 241 24285
subst 24399 24403 24400 24452 24453
subst 24399 24400 24256 24401 24454
* 241 203
* 4831 6
= 24457 8534
refl 24456
law 24459
subst 24458 203 241 24356 24460
* 1 6
= 1653 24462
refl 24395
law 24464
subst 24463 203 241 24356 24465
subst 24396 24456 24397 24461 24466
subst 24396 24397 24256 24455 24467
+ 24395 24373
refl 24469
law 24470
subst 24394 24395 24256 24468 24471
subst 24253 24374 24370 24392 24472
subst 24253 24370 24256 24372 24473
subst 24253 24256 24258 24369 24474
subst 24248 203 5 24249 24475
subst 24241 6 17 24242 24476
mp 24237 24238 24477
intro 24478
mp 24233 24234 24479
intro 24480
mp 24227 3969 24481
intro 24482
gen 24483
mp 206 24219 24484
intro 24485
dne 24486
intro 24487
intro 24488
gen 24489
gen 24490
mp 2298 24218 24491
intro 24492
imp 1321 2218
imp 2218 1321
imp 24495 89
imp 24494 24496
imp 24497 89
imp 2279 24498
imp 24498 2279
imp 24500 89
imp 24499 24501
spec 2273 1 3969
spec 2272 51 24503
mp 24499 3969 3969
intro 24505
intro 24506
mp 24502 24504 24507
intro 24508
dne 24509
mp 2279 24510 3969
mp 24494 3969 3969
intro 24512
intro 24513
mp 24497 24511 24514
intro 24515
dne 24516
mp 1321 24517 3969
mp 2218 3969 24518
intro 24519
intro 24520
mp 2280 3969 24521
mp 24500 3969 3969
intro 24523
intro 24524
mp 24502 24504 24525
intro 24526
dne 24527
mp 1321 3969 3969
intro 24529
dne 24530
intro 24531
mp 24494 3969 24532
mp 2218 3969 3969
intro 24534
dne 24535
intro 24536
mp 24495 24533 24537
intro 24538
mp 24498 24528 24539
intro 24540
mp 2281 24522 24541
intro 24542
gen 24543
mp 2285 24493 24544
intro 24545
imp 2387 1321
imp 1321 2387
imp 24548 89
imp 24547 24549
imp 24550 89
imp 18108 24551
imp 24551 18108
imp 24553 89
imp 24552 24554
imp 24555 89
spec 2243 5 3969
spec 24556 1 24557
mp 2238 3969 3969
intro 24559
intro 24560
mp 2241 24558 24561
intro 24562
dne 24563
+ 1394 1599
+ 17 17
+ 24566 1300
= 24565 24567
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
all 24572
imp 24573 89
+ 143 1599
+ 1394 1300
= 24575 24576
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
all 24581
imp 24582 89
= 17934 18041
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24583 24590
+ 388 17
+ 24592 1599
= 24593 24576
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
all 24598
imp 24599 89
= 17952 18041
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
all 24605
imp 24606 89
imp 24600 24607
all 24608
all 24591
all 24610
spec 2257 248 3969
spec 24611 5 24612
spec 24609 1 24613
spec 24591 1 24614
+ 0 1599
= 24616 24567
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
all 24621
imp 24622 89
+ 0 1300
= 24565 24624
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
+ 137 122
+ 24632 1599
= 24633 24624
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
= 24616 2221
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
= 24633 2221
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
all 24652
imp 24653 89
imp 24647 24654
imp 24640 24655
+ 388 137
+ 24657 1599
= 24658 18041
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
= 24658 2221
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 2228 24672
imp 24665 24673
all 24674
imp 2228 18108
imp 24590 24676
all 24677
all 24678
spec 1085 248 3969
spec 24679 8 24680
spec 24675 0 24681
spec 24656 1317 24682
= 1300 18
imp 24684 89
all 24685
imp 24686 89
= 17403 24624
imp 24688 89
all 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 1325 24694
spec 1112 248 3969
spec 24695 8 24696
imp 2267 24687
imp 24687 2267
imp 24699 89
imp 24698 24700
spec 1330 8 3969
mp 24698 3969 3969
intro 24703
intro 24704
mp 24701 24702 24705
intro 24706
dne 24707
mp 2267 24708 3969
mp 24687 24697 24709
mp 24631 24683 24710
+ 24566 1599
= 24712 24624
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
all 24717
imp 24718 89
+ 122 122
+ 24720 1599
= 24721 2221
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
+ 24720 1300
= 17403 24729
imp 24730 89
all 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24728 24736
spec 18050 1317 18051
spec 24737 0 24738
+ 5 5
= 1300 24740
imp 24741 89
all 24742
imp 24743 89
spec 24695 1317 24696
= 24740 1317
imp 24746 89
all 24747
imp 24748 89
imp 24749 24744
imp 24744 24749
imp 24751 89
imp 24750 24752
spec 1330 1317 3969
mp 24750 3969 3969
intro 24755
intro 24756
mp 24753 24754 24757
intro 24758
dne 24759
= 1317 1317
spec 24747 1 3969
refl 1317
law 24763
mp 24761 24762 24764
intro 24765
mp 24749 24760 24766
mp 24744 24745 24767
mp 24719 24739 24768
mp 24623 24711 24769
mp 24574 24615 24770
mp 2228 24564 24771
intro 24772
mp 2268 3969 24773
mp 24699 3969 3969
intro 24775
intro 24776
mp 24701 24702 24777
intro 24778
dne 24779
imp 24694 1325
spec 1054 248 3969
spec 24781 8 24782
= 24633 24729
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 24728 24654
imp 24790 24791
spec 24675 1317 24681
spec 24792 0 24793
imp 24590 24583
imp 24607 24600
all 24796
all 24795
all 24798
spec 2262 248 3969
spec 24799 5 24800
spec 24797 1 24801
spec 24795 1 24802
mp 2239 3969 3969
intro 24804
intro 24805
mp 2241 24558 24806
intro 24807
dne 24808
mp 2237 24809 3969
mp 2228 24803 24810
mp 24574 24794 24811
mp 24719 24812 24768
mp 24631 24783 24813
mp 24687 24780 24814
intro 24815
mp 2269 24774 24816
intro 24817
gen 24818
gen 24819
mp 2274 24546 24820
intro 24821
+ 388 122
+ 24823 1142
+ 24632 1144
= 24824 24825
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
+ 657 137
+ 24833 1159
+ 24657 1161
= 24834 24835
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
+ 24823 6504
= 24843 24825
imp 24844 89
all 24845
imp 24846 89
spec 24840 5 3969
spec 24845 1 3969
= 24843 1
+ 1056 17
+ 18723 122
= 24852 1
+ 1057 17
+ 18727 122
= 24855 1
+ 18758 1222
+ 24632 1142
= 1 24858
= 24858 1
+ 1222 18758
+ 122 137
+ 24862 2069
= 24863 1
+ 17 18801
+ 122 18841
+ 2069 123
= 24866 24867
+ 137 8
+ 5 138
= 24869 24870
all 24871
spec 34 17 3969
spec 24872 18758 24873
spec 24868 122 24874
+ 17 18855
+ 137 2069
+ 122 24877
= 24878 123
refl 24876
law 24880
subst 24879 18855 18801 18859 24881
+ 24862 1
+ 122 138
= 24883 24884
+ 137 5
+ 24886 1
= 24887 24869
all 24888
spec 23 17 3969
spec 24889 122 24890
spec 24885 18758 24891
subst 24864 24876 24865 24882 24892
subst 24864 24865 24857 24875 24893
+ 24862 1142
= 24895 24883
refl 1223
law 24897
subst 24896 989 18758 18769 24898
+ 1 1142
= 24858 24900
spec 18857 17 18858
refl 2246
law 24903
subst 24901 1394 1222 24902 24904
subst 24860 1223 24861 24899 24905
subst 24860 24861 24857 24894 24906
subst 24859 2246 24857 24907 24904
+ 18801 17
+ 18803 122
= 24910 1
+ 18758 1394
+ 2069 24632
= 24913 18841
refl 24912
law 24915
subst 24914 1394 1222 24902 24916
+ 18803 1
+ 2069 138
= 24918 24919
* 17 664
+ 24921 5
+ 24922 1
+ 24921 8
= 24923 24924
all 24925
spec 23 18758 3969
spec 24926 122 24927
spec 24920 17 24928
subst 24911 24912 24857 24917 24929
= 24855 21263
refl 24854
law 24932
subst 24931 1057 18801 18864 24933
subst 24856 24909 24857 24930 24934
subst 24856 24857 2246 24908 24935
= 24852 21263
refl 24851
law 24938
subst 24937 1056 1057 3969 24939
subst 24853 24854 2246 24936 24940
+ 389 1220
= 1 24852
+ 18878 17
+ 18881 122
= 24945 1
+ 389 143
+ 18880 24823
= 24948 18919
spec 18930 17 18931
refl 24947
law 24951
subst 24949 143 1220 24950 24952
+ 18881 1
+ 18880 18928
= 24954 24955
* 122 664
+ 24957 5
+ 24958 1
+ 24957 8
= 24959 24960
all 24961
spec 23 389 3969
spec 24962 137 24963
spec 24956 17 24964
subst 24946 24947 24942 24953 24965
subst 24937 1056 18878 18938 24939
subst 24853 24944 24942 24966 24967
subst 24943 24851 24942 24968 24939
+ 1220 389
+ 122 388
+ 24971 18880
= 24972 1
+ 17 18878
+ 122 18919
+ 18880 123
= 24975 24976
spec 24872 389 24873
spec 24977 137 24978
+ 17 18927
+ 388 18880
+ 122 24981
= 24982 123
refl 24980
law 24984
subst 24983 18927 18878 18932 24985
+ 24971 1
+ 122 18928
= 24987 24988
spec 24889 137 24890
spec 24989 389 24990
subst 24973 24980 24974 24986 24991
subst 24973 24974 24942 24979 24992
+ 24971 6504
= 24994 24987
refl 1221
law 24996
subst 24995 987 389 18934 24997
+ 1 6504
= 24843 24999
refl 2245
law 25001
subst 25000 143 1220 24950 25002
subst 24850 1221 24970 24998 25003
subst 24850 24970 24942 24993 25004
subst 24850 24942 24851 24969 25005
subst 24850 24851 2246 24941 25006
mp 2247 24849 25007
intro 25008
mp 24847 24848 25009
intro 25010
mp 24842 3969 25011
intro 25012
gen 25013
mp 1060 3969 25014
intro 25015
dne 25016
mp 24832 3969 25017
intro 25018
gen 25019
mp 1063 3969 25020
intro 25021
dne 25022
intro 25023
gen 25024
gen 25025
gen 25026
gen 25027
mp 2263 24822 25028
intro 25029
= 18723 1145
imp 25031 89
all 25032
imp 25033 89
spec 18571 5 3969
spec 25032 1 3969
+ 17 1056
+ 17 1057
= 25037 25038
+ 1 18723
+ 1 18727
= 25040 25041
= 18723 18727
imp 25042 25043
* 664 122
+ 657 25045
+ 1 25046
= 25047 13
= 25046 5
imp 25048 25049
all 25050
spec 46 1056 3969
spec 25051 1057 25052
spec 25044 17 25053
+ 122 18723
= 25055 1
+ 122 18727
= 1 25057
= 25057 1
= 25057 123
refl 25038
law 25061
subst 25060 1057 18801 18864 25062
subst 25059 24865 24857 24875 25063
subst 25058 25038 24857 25064 25062
subst 24860 24857 25038 25065 24907
subst 24850 2246 25038 25066 3969
= 1 24843
subst 25068 2245 24942 25005 25002
= 25055 123
refl 25037
law 25071
subst 25070 1056 18878 18938 25072
subst 25056 24974 24942 24979 25073
subst 25056 24942 2245 25069 25074
subst 25056 2245 25038 25067 25075
mp 25039 25054 25076
mp 1058 25036 25077
intro 25078
mp 25034 25035 25079
intro 25080
mp 18573 3969 25081
intro 25082
gen 25083
mp 2249 3969 25084
intro 25085
dne 25086
mp 1152 3969 25087
intro 25088
gen 25089
mp 2252 3969 25090
intro 25091
dne 25092
intro 25093
gen 25094
gen 25095
gen 25096
gen 25097
mp 2258 25030 25098
intro 25099
spec 1330 1 3969
mp 1327 3969 3969
intro 25102
intro 25103
mp 1329 25101 25104
intro 25105
dne 25106
spec 24781 1 24782
= 2220 24624
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
all 25113
imp 25114 89
= 2220 17972
imp 25116 89
all 25117
imp 25118 89
imp 25119 89
all 25120
imp 25121 89
imp 18108 2228
imp 25122 25123
spec 24679 1 24680
spec 24678 5 25125
spec 25124 0 25126
imp 18108 18040
spec 18050 5 18051
spec 25128 1 25129
mp 2228 25130 3969
mp 18048 25127 25131
= 1300 17
imp 25133 89
all 25134
imp 25135 89
spec 24695 5 24696
imp 2232 25136
imp 25136 2232
imp 25139 89
imp 25138 25140
spec 1330 5 3969
mp 25138 3969 3969
intro 25143
intro 25144
mp 25141 25142 25145
intro 25146
dne 25147
mp 2232 25148 3969
mp 25136 25137 25149
mp 25115 25132 25150
mp 24694 25108 25151
mp 1325 25107 25152
intro 25153
mp 2233 3969 25154
mp 25139 3969 3969
intro 25156
intro 25157
mp 25141 25142 25158
intro 25159
dne 25160
spec 24781 5 24782
imp 2228 18031
imp 24607 25163
all 25164
spec 24679 5 24680
spec 25165 1 25166
spec 24677 0 25167
mp 18048 18111 25131
mp 2228 25168 25169
spec 24695 1 24696
mp 1326 3969 3969
intro 25172
intro 25173
mp 1329 25101 25174
intro 25175
dne 25176
mp 1321 25177 3969
mp 1325 25171 25178
mp 24694 25170 25179
mp 25115 25162 25180
mp 25136 25161 25181
intro 25182
mp 2234 25155 25183
intro 25184
intro 25185
mp 2238 3969 25186
= 17354 2221
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
imp 25194 18108
imp 17941 25195
spec 25165 51 25166
spec 25196 1 25197
imp 23538 17671
imp 17671 23538
imp 25200 89
imp 25199 25201
spec 1597 17 3969
mp 25199 3969 3969
intro 25204
intro 25205
mp 25202 25203 25206
intro 25207
dne 25208
mp 23538 25209 3969
spec 17670 1 25210
mp 3441 25211 3969
subst 18031 1 51 25212 18089
mp 17941 3969 25213
intro 25214
gen 25215
mp 18019 18024 25216
intro 25217
dne 25218
mp 17933 25198 25219
spec 18049 51 18052
imp 2309 3443
imp 3443 2309
imp 25223 89
imp 25222 25224
spec 1597 5 3969
mp 25222 3969 3969
intro 25227
intro 25228
mp 25225 25226 25229
intro 25230
dne 25231
imp 2387 2232
imp 2232 2387
imp 25234 89
imp 25233 25235
mp 25234 3969 3969
intro 25237
intro 25238
mp 25236 3969 25239
intro 25240
dne 25241
mp 2232 25242 3969
mp 2387 3969 25243
intro 25244
mp 2309 25232 25245
spec 3442 1 25246
mp 1312 25247 3969
subst 18108 1 51 25248 18127
mp 17933 3969 25249
intro 25250
gen 25251
mp 18099 18101 25252
intro 25253
dne 25254
mp 17926 25221 25255
mp 25194 25220 25256
mp 2228 3969 25257
intro 25258
= 17934 24624
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
all 25264
imp 25265 89
imp 24647 18108
imp 25266 25267
spec 25165 0 25166
spec 25268 1 25269
mp 25115 25270 25150
spec 18049 0 18052
mp 2233 3969 3969
intro 25273
intro 25274
mp 2236 3969 25275
intro 25276
dne 25277
mp 2232 25278 3969
mp 1321 25177 25279
mp 1325 25171 25280
mp 24694 25272 25281
mp 24647 25271 25282
mp 2228 3969 25283
intro 25284
mp 2309 25259 25285
intro 25286
dne 25287
intro 25288
mp 2239 25187 25289
intro 25290
gen 25291
gen 25292
mp 2244 25100 25293
intro 25294
imp 1290 258
= 1301 51
imp 25297 89
all 25298
imp 25299 89
imp 25300 89
imp 1299 25301
imp 25302 89
imp 1295 25303
imp 25304 89
imp 25296 25305
imp 25306 89
imp 25307 258
all 25308
imp 2219 25309
imp 25309 2219
imp 25311 89
imp 25310 25312
spec 1597 51 3969
mp 25311 3969 3969
intro 25315
intro 25316
mp 25313 25314 25317
intro 25318
dne 25319
mp 25309 25320 17427
mp 2219 25295 25321
intro 25322
+ 3260 18708
= 25324 18468
imp 25325 89
all 25326
imp 25327 89
spec 18483 69 3969
+ 156 18715
+ 322 18717
= 25330 25331
spec 25326 70 3969
= 25324 1
* 1056 17
* 18723 122
= 25336 1
* 1057 17
* 18727 122
= 25339 1
+ 1336 18732
= 1 25341
= 25341 1
+ 1 18732
= 25341 25344
= 1089 23877
spec 66 122 3969
spec 25346 17 25347
refl 25331
law 25349
subst 25345 322 3237 25348 25350
subst 25343 18718 18736 18798 25351
subst 25343 18736 18731 18741 25352
subst 25342 25331 18731 25353 25350
* 18801 17
* 18803 122
= 25356 1
+ 18759 322
* 2069 122
+ 25359 1336
= 25360 1
+ 18730 322
* 5 23972
+ 25363 1336
+ 25363 1
= 25364 25365
refl 25362
law 25367
subst 25366 322 3237 25348 25368
+ 1 1336
= 25360 25370
= 25359 1
subst 25372 18748 18730 18757 18765
refl 25358
law 25374
subst 25371 18759 18730 25373 25375
subst 25361 25362 18731 25369 25376
* 18803 1
+ 18760 1089
= 25378 25379
* 24922 1
* 24921 1
+ 25382 59
= 25381 25383
all 25384
spec 80 18758 3969
spec 25385 122 25386
spec 25380 17 25387
subst 25357 25358 18731 25377 25388
= 25339 2189
refl 25338
law 25391
subst 25390 1057 18801 18864 25392
subst 25340 25355 18731 25389 25393
subst 25340 18731 25331 25354 25394
= 25336 2189
refl 25335
law 25397
subst 25396 1056 1057 3969 25398
subst 25337 25338 25331 25395 25399
= 1 25336
* 18878 17
* 18881 122
= 25403 1
+ 18958 156
* 18880 122
+ 25406 3260
= 25407 1
+ 18875 156
* 17 23972
+ 25410 3260
+ 25410 1
= 25411 25412
= 989 18758
spec 66 137 3969
spec 25414 17 25415
refl 25409
law 25417
subst 25413 156 3235 25416 25418
+ 1 3260
= 25407 25420
= 25406 1
subst 25422 18952 18875 18957 18963
refl 25405
law 25424
subst 25421 18958 18875 25423 25425
subst 25408 25409 18876 25419 25426
* 18881 1
+ 18959 989
= 25428 25429
* 24958 1
* 24957 1
+ 25432 59
= 25431 25433
all 25434
spec 80 389 3969
spec 25435 137 25436
spec 25430 17 25437
subst 25404 25405 18876 25427 25438
subst 25396 1056 18878 18938 25398
subst 25337 25402 18876 25439 25440
subst 25401 25335 18876 25441 25398
+ 1 18708
= 25324 25443
refl 25330
law 25445
subst 25444 156 3235 25416 25446
subst 25334 18716 18942 18987 25447
subst 25334 18942 18876 18946 25448
subst 25334 18876 25335 25442 25449
subst 25334 25335 25331 25400 25450
mp 25332 25333 25451
intro 25452
mp 25328 25329 25453
intro 25454
mp 18485 3969 25455
intro 25456
gen 25457
mp 1060 3969 25458
intro 25459
dne 25460
mp 18475 3969 25461
intro 25462
gen 25463
mp 1063 3969 25464
intro 25465
dne 25466
intro 25467
gen 25468
gen 25469
gen 25470
gen 25471
mp 2214 25323 25472
intro 25473
= 17 23877
imp 25475 89
imp 23566 25476
imp 25477 89
imp 25478 89
all 25479
imp 25480 89
= 122 18758
imp 25482 89
imp 22299 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
* 708 17
s 25489
= 7 25490
imp 25491 89
all 25492
imp 25493 89
* 1 25490
+ 25495 5
= 122 25496
imp 25497 89
all 25498
imp 25499 89
imp 25500 89
imp 25494 25501
imp 25502 89
imp 25503 89
all 25504
= 388 380
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
imp 378 25510
imp 25511 89
imp 25512 89
all 25513
imp 25514 89
all 25515
spec 492 5 3969
spec 25516 1 25517
spec 490 122 25518
= 137 18751
imp 25520 89
imp 22409 25521
imp 25522 89
imp 25523 89
all 25524
imp 25525 89
spec 25524 1 3969
= 137 361
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
imp 359 25532
imp 25533 89
= 657 380
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
imp 378 25539
imp 25540 89
= 657 2535
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 2534 25546
imp 25547 89
imp 25541 25548
imp 19705 25549
all 25550
all 25551
= 179 2933
imp 25553 89
all 25554
imp 25555 89
+ 2938 17
= 137 25557
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
imp 25556 25562
imp 25563 89
imp 25564 89
imp 25552 25565
imp 25566 89
imp 25567 89
imp 25534 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
spec 22297 17 3969
= 249 20194
imp 25575 89
all 25576
imp 25577 89
+ 20199 51
= 122 25579
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
imp 25578 25584
imp 25585 89
* 392 137
s 25587
= 2145 25588
imp 25589 89
all 25590
imp 25591 89
* 1 25588
+ 25593 2143
= 388 25594
imp 25595 89
all 25596
imp 25597 89
imp 25598 89
imp 25592 25599
imp 25600 89
imp 892 25601
imp 2142 25602
all 25603
all 25604
imp 25605 25504
imp 25606 89
imp 25607 89
imp 25586 25608
imp 25609 89
spec 25571 5 3969
mp 25586 3969 3969
= 810 5150
imp 25613 89
all 25614
imp 25615 89
* 1683 388
s 25617
= 2530 25618
imp 25619 89
all 25620
imp 25621 89
* 1 25618
+ 25623 2528
= 657 25624
imp 25625 89
all 25626
imp 25627 89
imp 25628 89
imp 25622 25629
imp 25630 89
imp 19030 25631
imp 25616 25632
= 179 5297
imp 25634 89
all 25635
imp 25636 89
* 392 657
s 25638
= 22271 25639
imp 25640 89
all 25641
imp 25642 89
* 1 25639
+ 25644 22269
= 664 25645
imp 25646 89
all 25647
imp 25648 89
imp 25649 89
imp 25643 25650
imp 25651 89
imp 673 25652
imp 25637 25653
all 25654
spec 25655 5 3969
spec 25633 1 25656
= 810 835
imp 25658 89
all 25659
imp 25660 89
imp 19710 19052
imp 25661 25662
spec 19065 657 19066
spec 25663 934 25664
mp 2142 25665 3969
mp 19701 25666 19724
mp 23861 25657 25667
mp 892 25668 3969
intro 25669
intro 25670
gen 25671
gen 25672
mp 25605 3969 25673
mp 25503 25674 3969
intro 25675
mp 25607 25612 25676
intro 25677
mp 25610 25611 25678
intro 25679
mp 25573 25574 25680
intro 25681
mp 22299 3969 25682
* 17433 17
s 25684
= 2071 25685
imp 25686 89
all 25687
imp 25688 89
* 1 25685
+ 25690 2069
= 122 25691
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
imp 25689 25696
imp 25697 89
= 707 25685
imp 25699 89
all 25700
imp 25701 89
+ 25690 137
= 122 25703
imp 25704 89
all 25705
imp 25706 89
imp 25707 89
imp 25702 25708
imp 25709 89
= 7 19305
imp 25711 89
all 25712
imp 25713 89
+ 19310 5
= 137 25715
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
imp 25714 25720
imp 25721 89
imp 25722 20516
imp 19750 25723
= 179 19752
imp 25725 89
all 25726
imp 25727 89
+ 19757 17
= 388 25729
imp 25730 89
all 25731
imp 25732 89
imp 25733 89
imp 25728 25734
imp 25735 89
imp 19777 114
imp 25736 25737
all 25738
= 179 537
imp 25740 89
all 25741
imp 25742 89
+ 19022 17
= 657 25744
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
imp 25743 25749
imp 25750 89
imp 19030 114
imp 25751 25752
all 25753
all 25754
= 664 611
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
imp 609 25760
imp 25761 89
= 664 762
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
imp 761 25767
imp 25768 89
imp 25769 114
imp 25762 25770
all 25771
all 25772
all 25773
spec 775 17 3969
spec 25774 5 25775
spec 25755 706 25776
spec 25739 122 25777
spec 25724 18758 25778
mp 25710 25779 3969
= 7 19290
imp 25781 89
all 25782
imp 25783 89
+ 19295 5
= 137 25785
imp 25786 89
all 25787
imp 25788 89
imp 25789 89
imp 25784 25790
imp 25791 89
= 905 19305
imp 25793 89
all 25794
imp 25795 89
+ 19310 903
= 137 25797
imp 25798 89
all 25799
imp 25800 89
imp 25801 89
imp 25796 25802
imp 25803 89
imp 25792 25804
imp 8040 25805
imp 23861 25602
all 25807
spec 25808 137 3969
spec 25806 1 25809
mp 17775 25810 22122
mp 25503 25811 3969
mp 25698 25780 25812
mp 25482 25683 25813
intro 25814
mp 25485 25527 25815
intro 25816
mp 25526 3969 25817
intro 25818
gen 25819
mp 25505 25519 25820
intro 25821
dne 25822
intro 25823
mp 2128 3969 19909
intro 25825
dne 25826
mp 2126 25824 25827
intro 25828
mp 941 3969 3969
intro 25830
intro 25831
mp 2128 3969 25832
intro 25833
dne 25834
mp 941 25829 25835
intro 25836
mp 2129 3969 3969
intro 25838
intro 25839
mp 2131 3969 25840
intro 25841
dne 25842
mp 2129 25837 25843
intro 25844
mp 2131 3969 19925
intro 25846
dne 25847
mp 368 25845 25848
intro 25849
mp 2132 25850 3969
mp 25488 3969 25851
intro 25852
gen 25853
mp 2134 3969 25854
intro 25855
dne 25856
mp 25481 3969 25857
intro 25858
gen 25859
mp 2137 3969 25860
intro 25861
dne 25862
intro 25863
gen 25864
gen 25865
gen 25866
mp 2200 25474 25867
intro 25868
mp 2101 3969 20287
intro 25870
dne 25871
mp 2099 20276 25872
intro 25873
mp 2087 3969 3969
intro 25875
intro 25876
mp 2101 3969 25877
intro 25878
dne 25879
mp 2087 25874 25880
intro 25881
mp 2102 3969 3969
intro 25883
intro 25884
mp 2104 3969 25885
intro 25886
dne 25887
mp 2102 25882 25888
intro 25889
mp 2104 3969 19925
intro 25891
dne 25892
mp 368 25890 25893
intro 25894
mp 2105 25895 3969
mp 2829 3969 25896
intro 25897
gen 25898
mp 2107 3969 25899
intro 25900
dne 25901
mp 1173 3969 25902
intro 25903
gen 25904
mp 2110 3969 25905
intro 25906
dne 25907
intro 25908
gen 25909
gen 25910
mp 2114 25869 25911
intro 25912
imp 2051 89
imp 2020 89
= 1962 122
imp 25916 89
imp 1299 25917
imp 25918 89
imp 25919 89
all 25920
imp 25921 89
imp 1295 25922
imp 25923 89
imp 1961 25924
imp 25925 89
imp 1321 3608
imp 3608 1321
imp 25928 89
imp 25927 25929
imp 25930 89
imp 3770 25931
imp 25926 25932
imp 3977 25933
imp 2414 25934
spec 2031 5 3969
spec 25935 1 25936
mp 1828 25937 3969
mp 1628 25938 3969
mp 1973 25939 3969
mp 1993 25940 3969
intro 25941
spec 1959 5 3969
mp 3443 25943 3969
mp 2007 25944 3969
mp 25914 25945 3969
mp 25915 25946 3969
mp 1993 25942 25947
mp 2026 3969 25948
intro 25949
imp 3607 25931
imp 25926 25951
imp 3977 25952
imp 2414 25953
spec 2037 5 3969
spec 25954 1 25955
mp 1828 25956 3969
mp 1628 25957 3969
mp 1973 25958 3969
mp 2020 25959 3969
mp 2026 3969 25960
intro 25961
mp 25915 25950 25962
intro 25963
dne 25964
mp 2026 3969 25965
intro 25966
imp 3923 25931
imp 25926 25968
imp 3977 25969
imp 2414 25970
spec 2056 5 3969
spec 25971 1 25972
mp 1828 25973 3969
mp 1628 25974 3969
mp 1973 25975 3969
mp 2051 25976 3969
mp 2026 3969 25977
intro 25978
mp 25914 25967 25979
intro 25980
dne 25981
mp 2026 3969 25982
intro 25983
imp 3593 25931
imp 25926 25985
imp 3977 25986
imp 2414 25987
spec 2062 5 3969
spec 25988 1 25989
mp 1828 25990 3969
mp 1628 25991 3969
mp 1973 25992 3969
mp 2006 25993 3969
mp 2026 3969 25994
intro 25995
mp 2007 25984 25996
intro 25997
dne 25998
intro 25999
imp 3443 1628
imp 1628 3443
imp 26002 89
imp 26001 26003
spec 1854 5 3969
mp 1828 26005 3969
mp 26002 3969 3969
intro 26007
intro 26008
mp 26004 26006 26009
intro 26010
dne 26011
mp 1628 26012 3969
mp 3443 26000 26013
intro 26014
intro 26015
intro 26016
gen 26017
gen 26018
mp 2068 25913 26019
intro 26020
imp 1872 201
= 4764 122
imp 26023 89
imp 4743 26024
imp 26025 89
imp 26026 89
all 26027
imp 26028 89
imp 1878 26029
imp 26030 89
imp 26022 26031
imp 26032 89
imp 26033 89
all 26034
= 297 137
imp 26036 89
imp 296 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 344 26042
imp 26043 89
imp 340 26044
imp 26045 89
imp 26046 89
all 26047
imp 26048 89
spec 352 5 3969
spec 26049 1871 26050
imp 2232 3608
imp 3608 2232
imp 26053 89
imp 26052 26054
imp 26055 89
mp 3593 3969 3969
intro 26057
dne 26058
intro 26059
intro 26060
mp 26052 3969 26061
* 1867 1
+ 26063 0
= 248 203
imp 26065 89
all 26066
imp 1290 89
spec 208 248 3969
= 0 248
imp 245 20386
spec 199 0 3969
spec 26071 248 26072
= 4798 248
spec 1293 51 3969
mp 26074 26075 17418
intro 26076
mp 1295 26073 26077
subst 1003 248 0 3969 14463
mp 26070 26078 26079
intro 26080
mp 26068 26069 26081
* 1867 5
+ 26083 0
= 17 26084
* 26084 203
= 230 26086
* 122 203
* 1867 17
+ 26089 0
* 26090 203
= 26088 26091
= 122 26090
imp 26092 26093
* 137 203
= 26095 231
= 137 5
imp 26096 26097
all 26098
spec 239 17 3969
spec 26099 26084 26100
spec 26094 1 26101
* 26090 1
= 433 26103
* 122 248
= 26105 1
* 26084 248
= 24720 1
+ 4763 0
* 1871 17
+ 26110 0
= 26111 1
+ 5 24740
+ 5 26113
+ 5 26114
+ 5 26115
+ 5 26116
+ 5 26117
* 26090 248
= 1 26119
= 26119 1
* 26114 4798
+ 17 24566
+ 17 26123
* 26124 4798
= 26125 1
+ 24740 26116
+ 24566 1
+ 17 25
= 26128 26129
+ 122 8
= 169 26131
all 26132
spec 23 5 3969
spec 26133 5 26134
spec 26130 26116 26135
* 5 4798
* 26113 4798
+ 26137 26138
* 17 4798
* 26123 4798
+ 26140 26141
= 26142 1
+ 24740 26138
+ 24566 26141
= 26145 26128
= 26141 1
+ 24740 26114
spec 26130 26114 26135
* 24740 4798
+ 26137 26150
* 24566 4798
+ 26140 26152
= 26153 1
+ 24740 26150
+ 24566 26152
= 26156 26128
= 26152 1
+ 24740 24740
spec 26130 24740 26135
+ 26137 26137
+ 26140 26140
= 26162 1
+ 24740 26137
+ 24566 26140
= 26165 26128
= 26140 1
+ 24413 24413
* 17 51
+ 26169 26169
= 26170 1
+ 5 24413
+ 17 26169
= 26173 25
spec 53 5 3969
refl 26172
law 26176
subst 26174 24413 5 26175 26177
+ 1 26169
= 26170 26179
refl 26168
law 26181
subst 26180 24413 5 26175 26182
subst 26171 26172 24740 26178 26183
* 17 241
+ 26169 70
= 26185 26186
* 122 8
+ 158 433
= 26188 26189
all 26190
spec 74 5 3969
spec 26191 51 26192
spec 26187 51 26193
subst 26167 26168 24740 26184 26194
refl 26164
law 26196
subst 26166 26137 24740 26195 26197
+ 1 26140
= 26162 26199
refl 26161
law 26201
subst 26200 26137 24740 26195 26202
subst 26163 26164 26159 26198 26203
* 24566 1
+ 70 70
= 26205 26206
* 145 1
+ 433 59
= 26208 26209
all 26210
spec 80 5 3969
spec 26211 5 26212
spec 26207 4798 26213
subst 26158 26161 26159 26204 26214
subst 26158 26159 26114 26160 26215
refl 26155
law 26217
subst 26157 26150 26114 26216 26218
+ 1 26152
= 26153 26220
refl 26151
law 26222
subst 26221 26137 24740 26195 26223
subst 26154 26155 26148 26219 26224
* 26123 1
+ 70 26205
= 26226 26227
spec 26211 24740 26212
spec 26228 4798 26229
subst 26147 26151 26148 26225 26230
subst 26147 26148 26116 26149 26231
refl 26144
law 26233
subst 26146 26138 26116 26232 26234
+ 1 26141
= 26142 26236
refl 26139
law 26238
subst 26237 26137 24740 26195 26239
subst 26143 26144 26127 26235 26240
* 26124 1
+ 70 26226
= 26242 26243
spec 26211 26113 26212
spec 26244 4798 26245
subst 26126 26139 26127 26241 26246
subst 26126 26127 26118 26136 26247
* 26114 248
* 26124 248
= 26250 26242
refl 26249
law 26252
subst 26251 248 4798 5004 26253
= 26119 8548
= 26090 1
+ 26114 0
add0 26114
law 26258
= 26090 13148
= 26089 1
* 4800 5
* 4800 17
= 26263 1
* 4799 5
+ 354 26265
* 4799 17
+ 13730 26267
= 26268 1
+ 5 26265
+ 17 26267
= 26271 25
= 26267 1
* 4798 5
+ 354 26274
* 4798 17
+ 13730 26276
= 26277 1
+ 5 26274
+ 17 26276
= 26280 25
= 26276 1
+ 354 354
+ 13730 13730
= 26284 1
+ 5 354
+ 17 13730
= 26287 25
spec 56 5 3969
refl 26286
law 26290
subst 26288 354 5 26289 26291
+ 1 13730
= 26284 26293
refl 26283
law 26295
subst 26294 354 5 26289 26296
subst 26285 26286 24740 26292 26297
spec 8533 5 8539
subst 26282 26283 24740 26298 26299
refl 26279
law 26301
subst 26281 26274 24740 26300 26302
+ 1 26276
= 26277 26304
refl 26275
law 26306
subst 26305 354 5 26289 26307
subst 26278 26279 26113 26303 26308
spec 8584 5 8585
subst 26273 26275 26113 26309 26310
refl 26270
law 26312
subst 26272 26265 26113 26311 26313
+ 1 26267
= 26268 26315
refl 26266
law 26317
subst 26316 354 5 26289 26318
subst 26269 26270 26114 26314 26319
spec 10823 5 10824
subst 26264 26266 26114 26320 26321
= 26089 6474
refl 26083
law 26324
subst 26323 1867 4800 5014 26325
subst 26261 26262 26114 26322 26326
refl 26084
law 26328
subst 26260 26083 26114 26327 26329
subst 26256 26257 26114 26259 26330
refl 26107
law 26332
subst 26255 26084 26114 26331 26333
subst 26121 26249 26122 26254 26334
subst 26121 26122 26118 26248 26335
subst 26120 26107 26118 26336 26333
+ 26118 0
add0 26118
law 26339
= 26111 13148
= 26110 1
* 4804 5
* 4804 17
= 26344 1
* 4803 5
+ 354 26346
* 4803 17
+ 13730 26348
= 26349 1
+ 5 26346
+ 17 26348
= 26352 25
= 26348 1
* 4802 5
+ 354 26355
* 4802 17
+ 13730 26357
= 26358 1
+ 5 26355
+ 17 26357
= 26361 25
= 26357 1
* 4801 5
+ 354 26364
* 4801 17
+ 13730 26366
= 26367 1
+ 5 26364
+ 17 26366
= 26370 25
= 26366 1
+ 354 26262
+ 13730 26263
= 26374 1
+ 5 26262
+ 17 26263
= 26377 25
refl 26376
law 26379
subst 26378 26262 26114 26322 26380
+ 1 26263
= 26374 26382
refl 26373
law 26384
subst 26383 354 5 26289 26385
subst 26375 26376 26115 26381 26386
spec 10839 5 10840
subst 26372 26373 26115 26387 26388
refl 26369
law 26390
subst 26371 26364 26115 26389 26391
+ 1 26366
= 26367 26393
refl 26365
law 26395
subst 26394 354 5 26289 26396
subst 26368 26369 26116 26392 26397
spec 10855 5 10856
subst 26363 26365 26116 26398 26399
refl 26360
law 26401
subst 26362 26355 26116 26400 26402
+ 1 26357
= 26358 26404
refl 26356
law 26406
subst 26405 354 5 26289 26407
subst 26359 26360 26117 26403 26408
spec 10871 5 10872
subst 26354 26356 26117 26409 26410
refl 26351
law 26412
subst 26353 26346 26117 26411 26413
+ 1 26348
= 26349 26415
refl 26347
law 26417
subst 26416 354 5 26289 26418
subst 26350 26351 26118 26414 26419
spec 11508 5 11509
subst 26345 26347 26118 26420 26421
= 26110 6474
refl 4763
law 26424
subst 26423 1871 4804 5034 26425
subst 26342 26343 26118 26422 26426
refl 26109
law 26428
subst 26341 4763 26118 26427 26429
subst 26112 26338 26118 26340 26430
subst 26112 26118 26107 26337 26431
+ 24566 51
+ 26109 51
= 26433 26434
+ 24720 1
+ 26111 1
= 26436 26437
= 24720 26111
imp 26438 26439
+ 137 137
+ 26441 1
= 26442 8
= 26441 5
imp 26443 26444
all 26445
spec 40 24566 3969
spec 26446 26109 26447
spec 26440 51 26448
+ 24720 51
= 26450 1
s 24566
s 24720
= 26453 1
+ 4763 51
+ 26110 51
= 26456 1
+ 51 26118
+ 26111 51
= 1 26459
= 26459 1
+ 26118 51
+ 17 26124
+ 17 26463
+ 17 26464
+ 17 26465
+ 26466 51
= 26467 1
+ 51 26117
+ 5 26469
+ 17 241
+ 51 25
= 26471 26472
+ 5 123
= 26131 26474
all 26475
spec 34 5 3969
spec 26476 51 26477
spec 26473 26117 26478
+ 26117 51
+ 5 26480
+ 26465 51
+ 17 26482
= 26483 25
= 26482 1
+ 51 26116
+ 5 26486
spec 26473 26116 26478
+ 26116 51
+ 5 26489
+ 26464 51
+ 17 26491
= 26492 25
= 26491 1
+ 51 26115
+ 5 26495
spec 26473 26115 26478
+ 26115 51
+ 5 26498
+ 26463 51
+ 17 26500
= 26501 25
= 26500 1
+ 51 26114
+ 5 26504
spec 26473 26114 26478
+ 26114 51
+ 5 26507
+ 26124 51
+ 17 26509
= 26510 25
= 26509 1
+ 51 26113
+ 5 26513
spec 26473 26113 26478
+ 26113 51
+ 5 26516
+ 26123 51
+ 17 26518
= 26519 25
= 26518 1
+ 51 24740
+ 5 26522
spec 26473 24740 26478
+ 24740 51
+ 5 26525
+ 17 26433
= 26527 25
= 26433 1
+ 5 4831
spec 26473 5 26478
+ 5 2275
+ 17 21274
= 26533 25
= 25 42
spec 15 5 3969
spec 26535 51 26536
refl 26532
law 26538
subst 26534 2275 4831 26537 26539
spec 26130 51 26135
subst 26529 26532 26530 26540 26541
subst 26529 26530 26522 26531 26542
refl 26526
law 26544
subst 26528 26525 26522 26543 26545
+ 26123 1
+ 17 26128
= 26547 26548
spec 26133 24740 26134
spec 26549 51 26550
subst 26521 26526 26523 26546 26551
subst 26521 26523 26513 26524 26552
refl 26517
law 26554
subst 26520 26516 26513 26553 26555
+ 26124 1
+ 17 26547
= 26557 26558
spec 26133 26113 26134
spec 26559 51 26560
subst 26512 26517 26514 26556 26561
subst 26512 26514 26504 26515 26562
refl 26508
law 26564
subst 26511 26507 26504 26563 26565
+ 26463 1
+ 17 26557
= 26567 26568
spec 26133 26114 26134
spec 26569 51 26570
subst 26503 26508 26505 26566 26571
subst 26503 26505 26495 26506 26572
refl 26499
law 26574
subst 26502 26498 26495 26573 26575
+ 26464 1
+ 17 26567
= 26577 26578
spec 26133 26115 26134
spec 26579 51 26580
subst 26494 26499 26496 26576 26581
subst 26494 26496 26486 26497 26582
refl 26490
law 26584
subst 26493 26489 26486 26583 26585
+ 26465 1
+ 17 26577
= 26587 26588
spec 26133 26116 26134
spec 26589 51 26590
subst 26485 26490 26487 26586 26591
subst 26485 26487 26469 26488 26592
refl 26481
law 26594
subst 26484 26480 26469 26593 26595
+ 26466 1
+ 17 26587
= 26597 26598
spec 26133 26117 26134
spec 26599 51 26600
subst 26468 26481 26470 26596 26601
subst 26468 26470 26458 26479 26602
= 26459 5057
refl 26434
law 26605
subst 26604 26109 26118 26431 26606
subst 26461 26462 26458 26603 26607
subst 26460 26434 26458 26608 26606
= 26456 5057
refl 26455
law 26611
subst 26610 4763 26118 26427 26612
subst 26457 26462 26458 26603 26613
subst 26457 26458 26434 26609 26614
= 1 26456
imp 1872 312
+ 26110 1
= 26618 137
imp 26619 89
imp 4743 26620
imp 26621 89
imp 26622 89
all 26623
imp 26624 89
imp 1878 26625
imp 26626 89
imp 26617 26627
imp 26628 89
imp 1872 311
* 1871 122
+ 26631 1
= 26632 388
imp 26633 89
imp 4743 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
imp 1878 26639
imp 26640 89
imp 26630 26641
imp 26642 89
imp 8363 26619
imp 26643 26644
= 26618 657
imp 26646 89
imp 4743 26647
imp 26648 89
imp 26649 89
all 26650
imp 26651 89
imp 1878 26652
imp 26653 89
imp 26617 26654
imp 26655 89
= 4764 388
imp 8219 26657
imp 26656 26658
all 26659
= 323 664
imp 26661 89
imp 321 26662
imp 26663 89
imp 26664 89
all 26665
imp 26666 89
imp 317 26667
imp 26668 89
imp 313 26669
imp 26670 89
= 297 657
imp 8405 26672
imp 26671 26673
all 26674
all 26675
spec 1375 122 3969
spec 26676 1871 26677
spec 26660 5 26678
spec 26645 51 26679
mp 26629 26680 3969
mp 3352 26681 3969
subst 26616 26455 122 26682 26612
subst 20516 26455 26434 26615 26683
imp 1290 311
* 248 122
+ 26686 1
= 26687 137
imp 26688 89
imp 1299 26689
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 1295 26694
imp 26695 89
imp 26685 26696
imp 26697 89
= 1962 388
imp 26699 89
imp 1299 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 1295 26705
imp 26706 89
imp 1961 26707
imp 26708 89
= 137 1974
imp 26709 26710
imp 7712 26711
imp 7730 26712
spec 1979 122 3969
spec 26713 17 26714
mp 2495 26715 3969
mp 7763 26716 3969
mp 26698 26717 3969
subst 2489 122 26452 26718 23444
subst 26454 122 26434 26684 26719
+ 51 24566
= 1 26453
+ 17 2506
+ 122 241
= 26724 21286
spec 24872 51 24873
spec 26725 17 26726
+ 122 21276
= 26728 123
refl 26533
law 26730
subst 26729 21274 2506 21281 26731
+ 122 123
= 26436 26733
spec 24889 17 24890
spec 26734 51 26735
subst 26451 26533 26723 26732 26736
subst 26451 26723 26721 26727 26737
= 1 26450
+ 24566 0
s 26740
+ 24720 0
s 26742
= 26743 203
add0 24566
law 26745
refl 26741
law 26747
subst 26744 26740 24566 26746 26748
addS 24566 0
law 26750
subst 26451 26741 26452 26749 26751
refl 26433
law 26753
subst 26739 26433 26452 26752 26754
subst 26454 26433 26721 26738 26755
refl 26452
law 26757
subst 26722 26452 26721 26756 26758
subst 26451 26721 26452 26759 26738
subst 26451 26452 26434 26720 26760
mp 26435 26449 26761
subst 26108 26109 26107 26432 26762
* 122 4798
= 26764 1
* 122 51
+ 26766 26766
= 26767 1
+ 122 26766
= 26769 123
spec 53 17 3969
refl 26173
law 26772
subst 26770 26169 17 26771 26773
+ 1 26766
= 26767 26775
refl 26170
law 26777
subst 26776 26169 17 26771 26778
subst 26768 26173 24566 26774 26779
* 122 241
+ 26766 433
= 26781 26782
spec 18848 51 18849
spec 26783 51 26784
subst 26765 26170 24566 26780 26785
= 26105 433
* 17 248
refl 26788
law 26789
subst 26787 248 4798 5004 26790
subst 26106 26140 24566 26786 26791
subst 26106 24566 26107 26763 26792
subst 26104 248 203 3969 26793
mp 26087 26102 26794
mp 26085 3969 26795
intro 26796
gen 26797
mp 26067 26082 26798
intro 26799
dne 26800
subst 1271 5 26064 26801 4686
+ 1300 0
+ 26803 26803
= 26064 26804
= 26084 1317
imp 26806 89
spec 26807 26803 3969
= 26084 1
+ 1 1317
+ 1 26810
+ 1599 0
+ 26812 26812
= 1 26813
= 26813 1
+ 1317 1317
+ 24740 1
+ 5 8
= 26817 26818
spec 23 1 3969
spec 22 1 26820
spec 26819 1317 26821
+ 1317 26803
+ 24740 26812
= 26824 26817
= 26812 1
+ 1317 0
add0 1317
law 26828
= 26812 13148
= 1599 1
= 26274 1
= 26283 1
+ 1 55
= 26286 8
refl 26834
law 26836
subst 26835 55 1 24281 26837
= 26283 24441
refl 8532
law 26840
subst 26839 55 1 24281 26841
subst 26833 26834 1317 26838 26842
spec 8533 1 8539
subst 26832 8532 1317 26843 26844
= 1599 64
refl 1300
law 26847
subst 26846 248 4798 5004 26848
subst 26831 8531 1317 26845 26849
refl 26803
law 26851
subst 26830 1300 1317 26850 26852
subst 26826 26827 1317 26829 26853
refl 26823
law 26855
subst 26825 26803 1317 26854 26856
+ 1 26812
= 26813 26858
refl 26804
law 26860
subst 26859 26803 1317 26854 26861
subst 26815 26823 26816 26857 26862
subst 26815 26816 26811 26822 26863
subst 26814 26804 26811 26864 26861
+ 26811 0
add0 26811
law 26867
= 26084 13148
= 26083 1
= 26262 1
= 26266 1
+ 1 8582
= 26270 8
= 26265 1
= 26275 1
+ 1 8531
= 26279 8
refl 26877
law 26879
subst 26878 8531 1317 26845 26880
+ 1 26274
= 26275 26882
refl 8583
law 26884
subst 26883 55 1 24281 26885
subst 26876 26877 26810 26881 26886
spec 8584 1 8585
subst 26875 8583 26810 26887 26888
refl 26873
law 26890
subst 26874 8582 26810 26889 26891
+ 1 26265
= 26266 26893
refl 10822
law 26895
subst 26894 55 1 24281 26896
subst 26872 26873 26811 26892 26897
spec 10823 1 10824
subst 26871 10822 26811 26898 26899
= 26083 64
refl 26063
law 26902
subst 26901 1867 4800 5014 26903
subst 26870 10821 26811 26900 26904
refl 26064
law 26906
subst 26869 26063 26811 26905 26907
subst 26809 26866 26811 26868 26908
subst 26809 26811 26804 26865 26909
mp 26805 26808 26910
intro 26911
subst 1321 26064 5 26802 26912
intro 26913
mp 26053 26062 26914
intro 26915
mp 26056 3969 26916
intro 26917
gen 26918
mp 26035 26051 26919
intro 26920
dne 26921
intro 26922
intro 26923
intro 26924
intro 26925
gen 26926
gen 26927
mp 2063 26021 26928
intro 26929
+ 26063 51
+ 26083 51
= 17 26932
* 26932 203
= 230 26934
+ 26089 51
* 26936 203
= 26088 26937
= 122 26936
imp 26938 26939
spec 26099 26932 26100
spec 26940 1 26941
* 26936 1
= 433 26943
* 26932 248
+ 4763 248
+ 26110 248
= 26947 1
+ 51 26458
* 26936 248
= 1 26950
= 26950 1
* 26504 4798
+ 51 26124
* 26954 4798
= 26955 1
+ 4798 26118
spec 4830 26118 4837
+ 8491 26122
+ 8491 26125
= 26960 1
+ 4798 26122
+ 4798 26125
= 26963 4828
refl 26962
law 26965
subst 26964 26122 26118 26248 26966
+ 1 26125
= 26960 26968
refl 26959
law 26970
subst 26969 8491 4798 8521 26971
subst 26961 26962 26957 26967 26972
* 26954 1
+ 55 26242
= 26974 26975
spec 8537 26114 8538
spec 26976 4798 26977
subst 26956 26959 26957 26973 26978
subst 26956 26957 26949 26958 26979
* 26504 248
* 26954 248
= 26982 26974
refl 26981
law 26984
subst 26983 248 4798 5004 26985
= 26950 8548
= 26936 1
= 26936 5057
refl 26932
law 26990
subst 26989 26083 26114 26327 26991
subst 26988 26507 26504 26563 26992
refl 26945
law 26994
subst 26987 26932 26504 26993 26995
subst 26952 26981 26953 26986 26996
subst 26952 26953 26949 26980 26997
subst 26951 26945 26949 26998 26995
+ 26118 4798
+ 26466 4798
= 27001 1
+ 51 26469
+ 5 27003
+ 51 26465
+ 51 27005
+ 17 27006
= 27007 1
+ 51 26470
+ 17 27005
+ 51 27010
= 27011 241
refl 27009
law 27013
subst 27012 26470 26458 26479 27014
spec 26473 26469 26478
subst 27008 27009 26949 27015 27016
+ 26117 4798
+ 5 27018
+ 26465 4798
+ 17 27020
= 27021 25
= 27020 1
+ 51 26486
+ 5 27024
+ 51 26464
+ 51 27026
+ 17 27027
= 27028 1
+ 51 26487
+ 17 27026
+ 51 27031
= 27032 241
refl 27030
law 27034
subst 27033 26487 26469 26488 27035
spec 26473 26486 26478
subst 27029 27030 27003 27036 27037
+ 26116 4798
+ 5 27039
+ 26464 4798
+ 17 27041
= 27042 25
= 27041 1
+ 51 26495
+ 5 27045
+ 51 26463
+ 51 27047
+ 17 27048
= 27049 1
+ 51 26496
+ 17 27047
+ 51 27052
= 27053 241
refl 27051
law 27055
subst 27054 26496 26486 26497 27056
spec 26473 26495 26478
subst 27050 27051 27024 27057 27058
+ 26115 4798
+ 5 27060
+ 26463 4798
+ 17 27062
= 27063 25
= 27062 1
+ 51 26504
+ 5 27066
+ 51 26954
+ 17 27068
= 27069 1
+ 51 26505
+ 17 26954
+ 51 27072
= 27073 241
refl 27071
law 27075
subst 27074 26505 26495 26506 27076
spec 26473 26504 26478
subst 27070 27071 27045 27077 27078
+ 26114 4798
+ 5 27080
+ 26124 4798
+ 17 27082
= 27083 25
= 27082 1
+ 51 26513
+ 5 27086
+ 51 26123
+ 51 27088
+ 17 27089
= 27090 1
+ 51 26514
+ 17 27088
+ 51 27093
= 27094 241
refl 27092
law 27096
subst 27095 26514 26504 26515 27097
spec 26473 26513 26478
subst 27091 27092 27066 27098 27099
+ 26113 4798
+ 5 27101
+ 26123 4798
+ 17 27103
= 27104 25
= 27103 1
+ 51 26522
+ 5 27107
+ 51 26721
+ 17 27109
= 27110 1
+ 51 26523
+ 17 26721
+ 51 27113
= 27114 241
refl 27112
law 27116
subst 27115 26523 26513 26524 27117
spec 26473 26522 26478
subst 27111 27112 27086 27118 27119
+ 24740 4798
+ 5 27121
+ 24566 4798
+ 17 27123
= 27124 25
= 27123 1
+ 5 24265
+ 17 21259
= 27128 1
+ 51 26530
+ 51 26723
= 27131 241
refl 27130
law 27133
subst 27132 26530 26522 26531 27134
spec 26473 4831 26478
subst 27129 27130 27107 27135 27136
+ 5 4798
+ 5 27138
+ 17 4798
+ 17 27140
= 27141 25
= 27140 1
= 21275 241
refl 24309
law 27145
subst 27144 2275 4831 26537 27146
spec 26473 51 26478
subst 27143 24309 24265 27147 27148
refl 27139
law 27150
subst 27142 27138 24265 27149 27151
spec 26130 4798 26135
subst 27126 27139 27127 27152 27153
subst 27126 27127 27107 27137 27154
refl 27122
law 27156
subst 27125 27121 27107 27155 27157
spec 26549 4798 26550
subst 27106 27122 27108 27158 27159
subst 27106 27108 27086 27120 27160
refl 27102
law 27162
subst 27105 27101 27086 27161 27163
spec 26559 4798 26560
subst 27085 27102 27087 27164 27165
subst 27085 27087 27066 27100 27166
refl 27081
law 27168
subst 27084 27080 27066 27167 27169
spec 26569 4798 26570
subst 27065 27081 27067 27170 27171
subst 27065 27067 27045 27079 27172
refl 27061
law 27174
subst 27064 27060 27045 27173 27175
spec 26579 4798 26580
subst 27044 27061 27046 27176 27177
subst 27044 27046 27024 27059 27178
refl 27040
law 27180
subst 27043 27039 27024 27179 27181
spec 26589 4798 26590
subst 27023 27040 27025 27182 27183
subst 27023 27025 27003 27038 27184
refl 27019
law 27186
subst 27022 27018 27003 27185 27187
spec 26599 4798 26600
subst 27002 27019 27004 27188 27189
subst 27002 27004 26949 27017 27190
+ 26118 248
+ 26466 248
= 27193 26597
refl 27192
law 27195
subst 27194 248 4798 5004 27196
= 26947 12914
refl 26946
law 27199
subst 27198 4763 26118 26427 27200
subst 26948 27192 27000 27197 27201
subst 26948 27000 26949 27191 27202
subst 26948 26949 26945 26999 27203
+ 26946 51
= 26433 27205
+ 26947 1
= 26436 27207
= 24720 26947
imp 27208 27209
spec 26446 26946 26447
spec 27210 51 27211
+ 4763 1866
+ 26110 1866
= 27214 1
+ 51 26949
+ 26947 51
= 1 27217
= 27217 1
+ 26949 51
+ 51 26466
+ 51 27221
+ 27222 51
= 27223 1
+ 26458 51
+ 51 27225
+ 27221 51
+ 51 27227
= 27228 241
= 27227 1
+ 51 26462
+ 51 26467
= 27232 241
refl 27231
law 27234
subst 27233 26462 26458 26603 27235
+ 27221 1
+ 51 26597
= 27237 27238
spec 4835 26118 4836
spec 27239 51 27240
subst 27230 27231 26949 27236 27241
refl 27226
law 27243
subst 27229 27225 26949 27242 27244
+ 27222 1
+ 51 27237
= 27246 27247
spec 4835 26458 4836
spec 27248 51 27249
subst 27224 27226 27216 27245 27250
= 27217 5057
refl 27205
law 27253
subst 27252 26946 26949 27203 27254
subst 27219 27220 27216 27251 27255
subst 27218 27205 27216 27256 27254
+ 26118 4799
+ 26466 4799
= 27259 1
+ 51 27003
+ 5 27261
+ 51 27006
+ 17 27263
= 27264 1
+ 51 27004
+ 51 27007
= 27267 241
refl 27266
law 27269
subst 27268 27004 26949 27017 27270
spec 26473 27003 26478
subst 27265 27266 27216 27271 27272
+ 26117 4799
+ 5 27274
+ 26465 4799
+ 17 27276
= 27277 25
= 27276 1
+ 51 27024
+ 5 27280
+ 51 27027
+ 17 27282
= 27283 1
+ 51 27025
+ 51 27028
= 27286 241
refl 27285
law 27288
subst 27287 27025 27003 27038 27289
spec 26473 27024 26478
subst 27284 27285 27261 27290 27291
+ 26116 4799
+ 5 27293
+ 26464 4799
+ 17 27295
= 27296 25
= 27295 1
+ 51 27045
+ 5 27299
+ 51 27048
+ 17 27301
= 27302 1
+ 51 27046
+ 51 27049
= 27305 241
refl 27304
law 27307
subst 27306 27046 27024 27059 27308
spec 26473 27045 26478
subst 27303 27304 27280 27309 27310
+ 26115 4799
+ 5 27312
+ 26463 4799
+ 17 27314
= 27315 25
= 27314 1
+ 51 27066
+ 5 27318
+ 51 27068
+ 17 27320
= 27321 1
+ 51 27067
+ 51 27069
= 27324 241
refl 27323
law 27326
subst 27325 27067 27045 27079 27327
spec 26473 27066 26478
subst 27322 27323 27299 27328 27329
+ 26114 4799
+ 5 27331
+ 26124 4799
+ 17 27333
= 27334 25
= 27333 1
+ 51 27086
+ 5 27337
+ 51 27089
+ 17 27339
= 27340 1
+ 51 27087
+ 51 27090
= 27343 241
refl 27342
law 27345
subst 27344 27087 27066 27100 27346
spec 26473 27086 26478
subst 27341 27342 27318 27347 27348
+ 26113 4799
+ 5 27350
+ 26123 4799
+ 17 27352
= 27353 25
= 27352 1
+ 51 27107
+ 5 27356
+ 51 27109
+ 17 27358
= 27359 1
+ 51 27108
+ 51 27110
= 27362 241
refl 27361
law 27364
subst 27363 27108 27086 27120 27365
spec 26473 27107 26478
subst 27360 27361 27337 27366 27367
+ 24740 4799
+ 5 27369
+ 24566 4799
+ 17 27371
= 27372 25
= 27371 1
+ 51 24265
+ 5 27375
+ 51 21259
+ 17 27377
= 27378 1
+ 51 27127
+ 51 27128
= 27381 241
refl 27380
law 27383
subst 27382 27127 27107 27137 27384
spec 26473 24265 26478
subst 27379 27380 27356 27385 27386
+ 5 4799
+ 5 27388
+ 17 4799
+ 17 27390
= 27391 25
= 27390 1
+ 51 27138
+ 51 27140
= 27395 241
refl 27394
law 27397
subst 27396 27138 24265 27149 27398
spec 26473 4798 26478
subst 27393 27394 27375 27399 27400
refl 27389
law 27402
subst 27392 27388 27375 27401 27403
spec 26130 4799 26135
subst 27374 27389 27376 27404 27405
subst 27374 27376 27356 27387 27406
refl 27370
law 27408
subst 27373 27369 27356 27407 27409
spec 26549 4799 26550
subst 27355 27370 27357 27410 27411
subst 27355 27357 27337 27368 27412
refl 27351
law 27414
subst 27354 27350 27337 27413 27415
spec 26559 4799 26560
subst 27336 27351 27338 27416 27417
subst 27336 27338 27318 27349 27418
refl 27332
law 27420
subst 27335 27331 27318 27419 27421
spec 26569 4799 26570
subst 27317 27332 27319 27422 27423
subst 27317 27319 27299 27330 27424
refl 27313
law 27426
subst 27316 27312 27299 27425 27427
spec 26579 4799 26580
subst 27298 27313 27300 27428 27429
subst 27298 27300 27280 27311 27430
refl 27294
law 27432
subst 27297 27293 27280 27431 27433
spec 26589 4799 26590
subst 27279 27294 27281 27434 27435
subst 27279 27281 27261 27292 27436
refl 27275
law 27438
subst 27278 27274 27261 27437 27439
spec 26599 4799 26600
subst 27260 27275 27262 27440 27441
subst 27260 27262 27216 27273 27442
+ 26118 1866
+ 26466 1866
= 27445 26597
refl 27444
law 27447
subst 27446 1866 4799 5009 27448
= 27214 8197
refl 27213
law 27451
subst 27450 4763 26118 26427 27452
subst 27215 27444 27258 27449 27453
subst 27215 27258 27216 27443 27454
subst 27215 27216 27205 27257 27455
= 1 27214
spec 26645 1866 26679
mp 26629 27458 3969
mp 3825 27459 3969
subst 27457 27213 122 27460 27452
subst 20516 27213 27205 27456 27461
subst 26454 122 27205 27462 26719
subst 26451 26452 27205 27463 26760
mp 27206 27212 27464
subst 26108 26946 26945 27204 27465
subst 26106 24566 26945 27466 26792
subst 26944 248 203 3969 27467
mp 26935 26942 27468
mp 26933 3969 27469
intro 27470
gen 27471
mp 26067 26082 27472
intro 27473
dne 27474
subst 1271 5 26931 27475 4686
= 1300 26932
imp 27477 89
all 27478
imp 27479 89
* 248 26803
+ 27481 51
* 248 26812
+ 27483 51
= 27484 1
+ 51 26811
= 1 26932
= 26932 1
+ 26811 51
= 26507 1
+ 51 26810
+ 1 27491
+ 5 241
= 27493 4833
spec 34 1 3969
spec 33 51 27495
spec 27494 26810 27496
+ 26810 51
+ 1 27498
= 26517 8
= 26516 1
+ 51 1317
+ 1 27502
spec 27494 1317 27496
+ 1317 51
+ 1 27505
= 26526 8
= 26525 1
+ 1 241
spec 27494 1 27496
+ 1 5057
= 26532 8
refl 27511
law 27513
subst 27512 5057 241 24312 27514
spec 26819 51 26821
subst 27508 27511 27509 27515 27516
subst 27508 27509 27502 27510 27517
refl 27506
law 27519
subst 27507 27505 27502 27518 27520
+ 26113 1
+ 5 26817
= 27522 27523
spec 22 1317 26820
spec 27524 51 27525
subst 27501 27506 27503 27521 27526
subst 27501 27503 27491 27504 27527
refl 27499
law 27529
subst 27500 27498 27491 27528 27530
+ 26114 1
+ 5 27522
= 27532 27533
spec 22 26810 26820
spec 27534 51 27535
subst 27490 27499 27492 27531 27536
subst 27490 27492 27486 27497 27537
= 26932 5057
refl 26931
law 27540
subst 27539 26063 26811 26905 27541
subst 27488 27489 27486 27538 27542
subst 27487 26931 27486 27543 27541
= 27484 5057
= 27483 1
* 4798 1317
* 4798 24740
= 27548 1
* 51 1317
+ 27550 27550
* 51 24740
+ 27552 27552
= 27553 1
+ 1317 27550
+ 24740 27552
= 27556 26817
= 27552 1
spec 8517 1 8518
spec 8516 1 27559
subst 27558 8532 1317 26843 27560
refl 27555
law 27562
subst 27557 27550 1317 27561 27563
+ 1 27552
= 27553 27565
refl 27551
law 27567
subst 27566 27550 1317 27561 27568
subst 27554 27555 26816 27564 27569
spec 8533 1317 8539
subst 27549 27551 26816 27570 27571
subst 27549 26816 26811 26822 27572
* 4798 26803
* 4798 26812
= 27575 8531
refl 27574
law 27577
subst 27576 26803 1317 26854 27578
* 1 26812
= 27483 27580
refl 27481
law 27582
subst 27581 248 4798 5004 27583
subst 27546 27574 27547 27579 27584
subst 27546 27547 26811 27573 27585
refl 27482
law 27587
subst 27545 27481 26811 27586 27588
subst 27485 27489 27486 27538 27589
subst 27485 27486 26931 27544 27590
spec 1606 26803 3969
subst 1625 27482 26931 27591 27592
= 26932 1317
imp 27594 89
all 27595
imp 27596 89
imp 27597 27480
imp 27480 27597
imp 27599 89
imp 27598 27600
spec 1330 26931 3969
mp 27598 3969 3969
intro 27603
intro 27604
mp 27601 27602 27605
intro 27606
dne 27607
mp 27597 27608 3969
mp 27480 27593 27609
intro 27610
subst 1590 26931 5 27476 27611
mp 2232 27612 3969
intro 27613
dne 27614
intro 27615
mp 26052 3969 27616
imp 1872 1252
= 4750 137
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
imp 4743 27623
imp 27624 89
imp 1878 27625
imp 27626 89
imp 27618 27627
imp 27628 89
imp 27629 1917
imp 3366 27630
= 5 137
imp 1872 27632
= 8228 388
imp 27634 89
all 27635
imp 27636 89
imp 27637 89
imp 8227 27638
imp 27639 89
imp 1878 27640
imp 27641 89
imp 27633 27642
imp 27643 89
imp 8363 114
imp 27644 27645
all 27646
imp 311 8366
= 1509 657
imp 27649 89
all 27650
imp 27651 89
imp 27652 89
imp 885 27653
imp 27654 89
imp 317 27655
imp 27656 89
imp 27648 27657
imp 27658 89
imp 311 3277
= 1254 657
imp 27661 89
all 27662
imp 27663 89
imp 27664 89
imp 296 27665
imp 27666 89
imp 317 27667
imp 27668 89
imp 27660 27669
imp 27670 89
imp 27671 114
imp 27659 27672
all 27673
all 27674
spec 1525 17 3969
spec 27675 1871 27676
spec 27647 1868 27677
spec 27631 1866 27678
mp 3607 27679 3969
mp 3923 27680 3969
mp 18213 18216 27681
intro 27682
imp 27629 1873
imp 3352 27684
spec 27647 51 27677
spec 27685 1866 27686
mp 3593 27687 3969
mp 3923 27688 3969
mp 15871 15889 27689
intro 27690
mp 3594 3969 27691
mp 3607 27683 27692
intro 27693
mp 3608 27694 3969
intro 27695
dne 27696
intro 27697
mp 26053 27617 27698
intro 27699
mp 26056 3969 27700
intro 27701
gen 27702
mp 26035 26051 27703
intro 27704
dne 27705
intro 27706
intro 27707
intro 27708
intro 27709
gen 27710
gen 27711
mp 2057 26930 27712
intro 27713
intro 11647
mp 26052 3969 27715
+ 26063 248
+ 26083 248
= 17 27718
* 27718 203
= 230 27720
+ 26089 248
* 27722 203
= 26088 27723
= 122 27722
imp 27724 27725
spec 26099 27718 26100
spec 27726 1 27727
* 27722 1
= 433 27729
* 27718 248
+ 4763 1867
+ 26110 1867
= 27733 1
+ 51 27216
* 27722 248
= 1 27736
= 27736 1
* 27066 4798
* 27068 4798
= 27740 1
+ 4798 26949
spec 4830 26949 4837
+ 8491 26953
+ 8491 26955
= 27745 1
+ 4798 26953
+ 4798 26955
= 27748 4828
refl 27747
law 27750
subst 27749 26953 26949 26980 27751
+ 1 26955
= 27745 27753
refl 27744
law 27755
subst 27754 8491 4798 8521 27756
subst 27746 27747 27742 27752 27757
* 27068 1
+ 55 26974
= 27759 27760
spec 8537 26504 8538
spec 27761 4798 27762
subst 27741 27744 27742 27758 27763
subst 27741 27742 27735 27743 27764
* 27066 248
* 27068 248
= 27767 27759
refl 27766
law 27769
subst 27768 248 4798 5004 27770
= 27736 8548
= 27722 1
+ 26114 248
+ 26124 248
= 27775 26557
refl 27774
law 27777
subst 27776 248 4798 5004 27778
= 27722 12914
refl 27718
law 27781
subst 27780 26083 26114 26327 27782
subst 27773 27774 27080 27779 27783
subst 27773 27080 27066 27167 27784
refl 27731
law 27786
subst 27772 27718 27066 27785 27787
subst 27738 27766 27739 27771 27788
subst 27738 27739 27735 27765 27789
subst 27737 27731 27735 27790 27787
+ 26118 4800
+ 26466 4800
= 27793 1
+ 51 27261
+ 5 27795
+ 51 27263
+ 17 27797
= 27798 1
+ 51 27262
+ 51 27264
= 27801 241
refl 27800
law 27803
subst 27802 27262 27216 27273 27804
spec 26473 27261 26478
subst 27799 27800 27735 27805 27806
+ 26117 4800
+ 5 27808
+ 26465 4800
+ 17 27810
= 27811 25
= 27810 1
+ 51 27280
+ 5 27814
+ 51 27282
+ 17 27816
= 27817 1
+ 51 27281
+ 51 27283
= 27820 241
refl 27819
law 27822
subst 27821 27281 27261 27292 27823
spec 26473 27280 26478
subst 27818 27819 27795 27824 27825
+ 26116 4800
+ 5 27827
+ 26464 4800
+ 17 27829
= 27830 25
= 27829 1
+ 51 27299
+ 5 27833
+ 51 27301
+ 17 27835
= 27836 1
+ 51 27300
+ 51 27302
= 27839 241
refl 27838
law 27841
subst 27840 27300 27280 27311 27842
spec 26473 27299 26478
subst 27837 27838 27814 27843 27844
+ 26115 4800
+ 5 27846
+ 26463 4800
+ 17 27848
= 27849 25
= 27848 1
+ 51 27318
+ 5 27852
+ 51 27320
+ 17 27854
= 27855 1
+ 51 27319
+ 51 27321
= 27858 241
refl 27857
law 27860
subst 27859 27319 27299 27330 27861
spec 26473 27318 26478
subst 27856 27857 27833 27862 27863
+ 26114 4800
+ 5 27865
+ 26124 4800
+ 17 27867
= 27868 25
= 27867 1
+ 51 27337
+ 5 27871
+ 51 27339
+ 17 27873
= 27874 1
+ 51 27338
+ 51 27340
= 27877 241
refl 27876
law 27879
subst 27878 27338 27318 27349 27880
spec 26473 27337 26478
subst 27875 27876 27852 27881 27882
+ 26113 4800
+ 5 27884
+ 26123 4800
+ 17 27886
= 27887 25
= 27886 1
+ 51 27356
+ 5 27890
+ 51 27358
+ 17 27892
= 27893 1
+ 51 27357
+ 51 27359
= 27896 241
refl 27895
law 27898
subst 27897 27357 27337 27368 27899
spec 26473 27356 26478
subst 27894 27895 27871 27900 27901
+ 24740 4800
+ 5 27903
+ 24566 4800
+ 17 27905
= 27906 25
= 27905 1
+ 51 27375
+ 5 27909
+ 51 27377
+ 17 27911
= 27912 1
+ 51 27376
+ 51 27378
= 27915 241
refl 27914
law 27917
subst 27916 27376 27356 27387 27918
spec 26473 27375 26478
subst 27913 27914 27890 27919 27920
+ 5 4800
+ 5 27922
+ 17 4800
+ 17 27924
= 27925 25
= 27924 1
+ 51 27388
+ 51 27390
= 27929 241
refl 27928
law 27931
subst 27930 27388 27375 27401 27932
spec 26473 4799 26478
subst 27927 27928 27909 27933 27934
refl 27923
law 27936
subst 27926 27922 27909 27935 27937
spec 26130 4800 26135
subst 27908 27923 27910 27938 27939
subst 27908 27910 27890 27921 27940
refl 27904
law 27942
subst 27907 27903 27890 27941 27943
spec 26549 4800 26550
subst 27889 27904 27891 27944 27945
subst 27889 27891 27871 27902 27946
refl 27885
law 27948
subst 27888 27884 27871 27947 27949
spec 26559 4800 26560
subst 27870 27885 27872 27950 27951
subst 27870 27872 27852 27883 27952
refl 27866
law 27954
subst 27869 27865 27852 27953 27955
spec 26569 4800 26570
subst 27851 27866 27853 27956 27957
subst 27851 27853 27833 27864 27958
refl 27847
law 27960
subst 27850 27846 27833 27959 27961
spec 26579 4800 26580
subst 27832 27847 27834 27962 27963
subst 27832 27834 27814 27845 27964
refl 27828
law 27966
subst 27831 27827 27814 27965 27967
spec 26589 4800 26590
subst 27813 27828 27815 27968 27969
subst 27813 27815 27795 27826 27970
refl 27809
law 27972
subst 27812 27808 27795 27971 27973
spec 26599 4800 26600
subst 27794 27809 27796 27974 27975
subst 27794 27796 27735 27807 27976
+ 26118 1867
+ 26466 1867
= 27979 26597
refl 27978
law 27981
subst 27980 1867 4800 5014 27982
= 27733 12290
refl 27732
law 27985
subst 27984 4763 26118 26427 27986
subst 27734 27978 27792 27983 27987
subst 27734 27792 27735 27977 27988
subst 27734 27735 27731 27791 27989
+ 27732 51
= 26433 27991
+ 27733 1
= 26436 27993
= 24720 27733
imp 27994 27995
spec 26446 27732 26447
spec 27996 51 27997
+ 4763 1868
+ 26110 1868
= 28000 1
+ 51 27735
+ 27733 51
= 1 28003
= 28003 1
+ 27735 51
+ 51 27222
+ 51 28007
+ 28008 51
= 28009 1
+ 27216 51
+ 51 28011
+ 28007 51
+ 51 28013
= 28014 241
= 28013 1
+ 51 27220
+ 51 27223
= 28018 241
refl 28017
law 28020
subst 28019 27220 27216 27251 28021
+ 28007 1
+ 51 27246
= 28023 28024
spec 4835 26949 4836
spec 28025 51 28026
subst 28016 28017 27735 28022 28027
refl 28012
law 28029
subst 28015 28011 27735 28028 28030
+ 28008 1
+ 51 28023
= 28032 28033
spec 4835 27216 4836
spec 28034 51 28035
subst 28010 28012 28002 28031 28036
= 28003 5057
refl 27991
law 28039
subst 28038 27732 27735 27989 28040
subst 28005 28006 28002 28037 28041
subst 28004 27991 28002 28042 28040
+ 26118 4801
+ 26466 4801
= 28045 1
+ 51 27795
+ 5 28047
+ 51 27797
+ 17 28049
= 28050 1
+ 51 27796
+ 51 27798
= 28053 241
refl 28052
law 28055
subst 28054 27796 27735 27807 28056
spec 26473 27795 26478
subst 28051 28052 28002 28057 28058
+ 26117 4801
+ 5 28060
+ 26465 4801
+ 17 28062
= 28063 25
= 28062 1
+ 51 27814
+ 5 28066
+ 51 27816
+ 17 28068
= 28069 1
+ 51 27815
+ 51 27817
= 28072 241
refl 28071
law 28074
subst 28073 27815 27795 27826 28075
spec 26473 27814 26478
subst 28070 28071 28047 28076 28077
+ 26116 4801
+ 5 28079
+ 26464 4801
+ 17 28081
= 28082 25
= 28081 1
+ 51 27833
+ 5 28085
+ 51 27835
+ 17 28087
= 28088 1
+ 51 27834
+ 51 27836
= 28091 241
refl 28090
law 28093
subst 28092 27834 27814 27845 28094
spec 26473 27833 26478
subst 28089 28090 28066 28095 28096
+ 26115 4801
+ 5 28098
+ 26463 4801
+ 17 28100
= 28101 25
= 28100 1
+ 51 27852
+ 5 28104
+ 51 27854
+ 17 28106
= 28107 1
+ 51 27853
+ 51 27855
= 28110 241
refl 28109
law 28112
subst 28111 27853 27833 27864 28113
spec 26473 27852 26478
subst 28108 28109 28085 28114 28115
+ 26114 4801
+ 5 28117
+ 26124 4801
+ 17 28119
= 28120 25
= 28119 1
+ 51 27871
+ 5 28123
+ 51 27873
+ 17 28125
= 28126 1
+ 51 27872
+ 51 27874
= 28129 241
refl 28128
law 28131
subst 28130 27872 27852 27883 28132
spec 26473 27871 26478
subst 28127 28128 28104 28133 28134
+ 26113 4801
+ 5 28136
+ 26123 4801
+ 17 28138
= 28139 25
= 28138 1
+ 51 27890
+ 5 28142
+ 51 27892
+ 17 28144
= 28145 1
+ 51 27891
+ 51 27893
= 28148 241
refl 28147
law 28150
subst 28149 27891 27871 27902 28151
spec 26473 27890 26478
subst 28146 28147 28123 28152 28153
+ 24740 4801
+ 5 28155
+ 24566 4801
+ 17 28157
= 28158 25
= 28157 1
+ 51 27909
+ 5 28161
+ 51 27911
+ 17 28163
= 28164 1
+ 51 27910
+ 51 27912
= 28167 241
refl 28166
law 28169
subst 28168 27910 27890 27921 28170
spec 26473 27909 26478
subst 28165 28166 28142 28171 28172
+ 5 4801
+ 5 28174
+ 17 4801
+ 17 28176
= 28177 25
= 28176 1
+ 51 27922
+ 51 27924
= 28181 241
refl 28180
law 28183
subst 28182 27922 27909 27935 28184
spec 26473 4800 26478
subst 28179 28180 28161 28185 28186
refl 28175
law 28188
subst 28178 28174 28161 28187 28189
spec 26130 4801 26135
subst 28160 28175 28162 28190 28191
subst 28160 28162 28142 28173 28192
refl 28156
law 28194
subst 28159 28155 28142 28193 28195
spec 26549 4801 26550
subst 28141 28156 28143 28196 28197
subst 28141 28143 28123 28154 28198
refl 28137
law 28200
subst 28140 28136 28123 28199 28201
spec 26559 4801 26560
subst 28122 28137 28124 28202 28203
subst 28122 28124 28104 28135 28204
refl 28118
law 28206
subst 28121 28117 28104 28205 28207
spec 26569 4801 26570
subst 28103 28118 28105 28208 28209
subst 28103 28105 28085 28116 28210
refl 28099
law 28212
subst 28102 28098 28085 28211 28213
spec 26579 4801 26580
subst 28084 28099 28086 28214 28215
subst 28084 28086 28066 28097 28216
refl 28080
law 28218
subst 28083 28079 28066 28217 28219
spec 26589 4801 26590
subst 28065 28080 28067 28220 28221
subst 28065 28067 28047 28078 28222
refl 28061
law 28224
subst 28064 28060 28047 28223 28225
spec 26599 4801 26600
subst 28046 28061 28048 28226 28227
subst 28046 28048 28002 28059 28228
+ 26118 1868
+ 26466 1868
= 28231 26597
refl 28230
law 28233
subst 28232 1868 4801 5019 28234
= 28000 8312
refl 27999
law 28237
subst 28236 4763 26118 26427 28238
subst 28001 28230 28044 28235 28239
subst 28001 28044 28002 28229 28240
subst 28001 28002 27991 28043 28241
= 1 28000
spec 26645 1868 26679
mp 26629 28244 3969
mp 3366 28245 3969
subst 28243 27999 122 28246 28238
subst 20516 27999 27991 28242 28247
subst 26454 122 27991 28248 26719
subst 26451 26452 27991 28249 26760
mp 27992 27998 28250
subst 26108 27732 27731 27990 28251
subst 26106 24566 27731 28252 26792
subst 27730 248 203 3969 28253
mp 27721 27728 28254
mp 27719 3969 28255
intro 28256
gen 28257
mp 26067 26082 28258
intro 28259
dne 28260
subst 1271 5 27717 28261 4686
+ 1614 1614
= 27717 28263
= 27718 1317
imp 28265 89
spec 28266 1614 3969
= 27718 1
+ 51 27486
+ 1600 1600
= 1 28270
= 28270 1
+ 27502 27502
+ 26522 26522
= 28274 1
+ 1317 27502
+ 51 28276
+ 24740 26522
+ 51 28278
= 28279 241
= 28278 1
+ 1 27503
+ 5 26523
= 28283 8
refl 28282
law 28285
subst 28284 27503 27491 27504 28286
spec 26819 27502 26821
subst 28281 28282 27492 28287 28288
subst 28281 27492 27486 27497 28289
refl 28277
law 28291
subst 28280 28276 27486 28290 28292
+ 26522 1
+ 51 26817
= 28294 28295
spec 4835 1317 4836
spec 28296 27502 28297
subst 28275 28277 28269 28293 28298
+ 27502 1614
+ 26522 1600
= 28301 28294
= 1600 1
= 1600 5057
refl 1614
law 28305
subst 28304 1300 1317 26850 28306
subst 28303 27505 27502 27518 28307
refl 28300
law 28309
subst 28302 1614 27502 28308 28310
+ 1 1600
= 28270 28312
refl 28263
law 28314
subst 28313 1614 27502 28308 28315
subst 28272 28300 28273 28311 28316
subst 28272 28273 28269 28299 28317
subst 28271 28263 28269 28318 28315
+ 26811 4798
= 27080 1
+ 51 27491
+ 1 28322
= 27087 1
+ 51 27492
= 27092 241
refl 28325
law 28327
subst 28326 27492 27486 27497 28328
spec 27494 27491 27496
subst 28324 28325 28269 28329 28330
+ 26810 4798
+ 1 28332
= 27102 8
= 27101 1
+ 51 27502
+ 1 28336
= 27108 1
+ 51 27503
= 27112 241
refl 28339
law 28341
subst 28340 27503 27491 27504 28342
spec 27494 27502 27496
subst 28338 28339 28322 28343 28344
+ 1317 4798
+ 1 28346
= 27122 8
= 27121 1
+ 1 4829
= 27127 1
+ 51 27509
= 27130 241
refl 28352
law 28354
subst 28353 27509 27502 27510 28355
spec 27494 241 27496
subst 28351 28352 28336 28356 28357
+ 1 4798
+ 1 28359
= 27139 8
= 27138 1
spec 27494 51 27496
subst 28362 24308 4829 24315 28363
refl 28360
law 28365
subst 28361 28359 4829 28364 28366
spec 26819 4798 26821
subst 28349 28360 28350 28367 28368
subst 28349 28350 28336 28358 28369
refl 28347
law 28371
subst 28348 28346 28336 28370 28372
spec 27524 4798 27525
subst 28335 28347 28337 28373 28374
subst 28335 28337 28322 28345 28375
refl 28333
law 28377
subst 28334 28332 28322 28376 28378
spec 27534 4798 27535
subst 28321 28333 28323 28379 28380
subst 28321 28323 28269 28331 28381
+ 26811 248
= 27774 27532
refl 28383
law 28385
subst 28384 248 4798 5004 28386
= 27718 12914
refl 27717
law 28389
subst 28388 26063 26811 26905 28390
subst 28268 28383 28320 28387 28391
subst 28268 28320 28269 28382 28392
subst 28268 28269 28263 28319 28393
mp 28264 28267 28394
intro 28395
subst 1321 27717 5 28262 28396
intro 28397
mp 26053 27716 28398
intro 28399
mp 26056 3969 28400
intro 28401
gen 28402
mp 26035 26051 28403
intro 28404
dne 28405
intro 28406
intro 28407
intro 28408
intro 28409
gen 28410
gen 28411
mp 2038 27714 28412
intro 28413
+ 26063 1866
+ 26083 1866
= 17 28416
* 28416 203
= 230 28418
+ 26089 1866
* 28420 203
= 26088 28421
= 122 28420
imp 28422 28423
spec 26099 28416 26100
spec 28424 1 28425
* 28420 1
= 433 28427
* 28416 248
+ 4763 1869
+ 26110 1869
= 28431 1
+ 51 28002
* 28420 248
= 1 28434
= 28434 1
* 27318 4798
* 27320 4798
= 28438 1
+ 4798 27735
spec 4830 27735 4837
+ 8491 27739
+ 8491 27740
= 28443 1
+ 4798 27739
+ 4798 27740
= 28446 4828
refl 28445
law 28448
subst 28447 27739 27735 27765 28449
+ 1 27740
= 28443 28451
refl 28442
law 28453
subst 28452 8491 4798 8521 28454
subst 28444 28445 28440 28450 28455
* 27320 1
+ 55 27759
= 28457 28458
spec 8537 27066 8538
spec 28459 4798 28460
subst 28439 28442 28440 28456 28461
subst 28439 28440 28433 28441 28462
* 27318 248
* 27320 248
= 28465 28457
refl 28464
law 28467
subst 28466 248 4798 5004 28468
= 28434 8548
= 28420 1
+ 26114 1866
+ 26124 1866
= 28473 26557
refl 28472
law 28475
subst 28474 1866 4799 5009 28476
= 28420 8197
refl 28416
law 28479
subst 28478 26083 26114 26327 28480
subst 28471 28472 27331 28477 28481
subst 28471 27331 27318 27419 28482
refl 28429
law 28484
subst 28470 28416 27318 28483 28485
subst 28436 28464 28437 28469 28486
subst 28436 28437 28433 28463 28487
subst 28435 28429 28433 28488 28485
+ 26118 4802
+ 26466 4802
= 28491 1
+ 51 28047
+ 5 28493
+ 51 28049
+ 17 28495
= 28496 1
+ 51 28048
+ 51 28050
= 28499 241
refl 28498
law 28501
subst 28500 28048 28002 28059 28502
spec 26473 28047 26478
subst 28497 28498 28433 28503 28504
+ 26117 4802
+ 5 28506
+ 26465 4802
+ 17 28508
= 28509 25
= 28508 1
+ 51 28066
+ 5 28512
+ 51 28068
+ 17 28514
= 28515 1
+ 51 28067
+ 51 28069
= 28518 241
refl 28517
law 28520
subst 28519 28067 28047 28078 28521
spec 26473 28066 26478
subst 28516 28517 28493 28522 28523
+ 26116 4802
+ 5 28525
+ 26464 4802
+ 17 28527
= 28528 25
= 28527 1
+ 51 28085
+ 5 28531
+ 51 28087
+ 17 28533
= 28534 1
+ 51 28086
+ 51 28088
= 28537 241
refl 28536
law 28539
subst 28538 28086 28066 28097 28540
spec 26473 28085 26478
subst 28535 28536 28512 28541 28542
+ 26115 4802
+ 5 28544
+ 26463 4802
+ 17 28546
= 28547 25
= 28546 1
+ 51 28104
+ 5 28550
+ 51 28106
+ 17 28552
= 28553 1
+ 51 28105
+ 51 28107
= 28556 241
refl 28555
law 28558
subst 28557 28105 28085 28116 28559
spec 26473 28104 26478
subst 28554 28555 28531 28560 28561
+ 26114 4802
+ 5 28563
+ 26124 4802
+ 17 28565
= 28566 25
= 28565 1
+ 51 28123
+ 5 28569
+ 51 28125
+ 17 28571
= 28572 1
+ 51 28124
+ 51 28126
= 28575 241
refl 28574
law 28577
subst 28576 28124 28104 28135 28578
spec 26473 28123 26478
subst 28573 28574 28550 28579 28580
+ 26113 4802
+ 5 28582
+ 26123 4802
+ 17 28584
= 28585 25
= 28584 1
+ 51 28142
+ 5 28588
+ 51 28144
+ 17 28590
= 28591 1
+ 51 28143
+ 51 28145
= 28594 241
refl 28593
law 28596
subst 28595 28143 28123 28154 28597
spec 26473 28142 26478
subst 28592 28593 28569 28598 28599
+ 24740 4802
+ 5 28601
+ 24566 4802
+ 17 28603
= 28604 25
= 28603 1
+ 51 28161
+ 5 28607
+ 51 28163
+ 17 28609
= 28610 1
+ 51 28162
+ 51 28164
= 28613 241
refl 28612
law 28615
subst 28614 28162 28142 28173 28616
spec 26473 28161 26478
subst 28611 28612 28588 28617 28618
+ 5 4802
+ 5 28620
+ 17 4802
+ 17 28622
= 28623 25
= 28622 1
+ 51 28174
+ 51 28176
= 28627 241
refl 28626
law 28629
subst 28628 28174 28161 28187 28630
spec 26473 4801 26478
subst 28625 28626 28607 28631 28632
refl 28621
law 28634
subst 28624 28620 28607 28633 28635
spec 26130 4802 26135
subst 28606 28621 28608 28636 28637
subst 28606 28608 28588 28619 28638
refl 28602
law 28640
subst 28605 28601 28588 28639 28641
spec 26549 4802 26550
subst 28587 28602 28589 28642 28643
subst 28587 28589 28569 28600 28644
refl 28583
law 28646
subst 28586 28582 28569 28645 28647
spec 26559 4802 26560
subst 28568 28583 28570 28648 28649
subst 28568 28570 28550 28581 28650
refl 28564
law 28652
subst 28567 28563 28550 28651 28653
spec 26569 4802 26570
subst 28549 28564 28551 28654 28655
subst 28549 28551 28531 28562 28656
refl 28545
law 28658
subst 28548 28544 28531 28657 28659
spec 26579 4802 26580
subst 28530 28545 28532 28660 28661
subst 28530 28532 28512 28543 28662
refl 28526
law 28664
subst 28529 28525 28512 28663 28665
spec 26589 4802 26590
subst 28511 28526 28513 28666 28667
subst 28511 28513 28493 28524 28668
refl 28507
law 28670
subst 28510 28506 28493 28669 28671
spec 26599 4802 26600
subst 28492 28507 28494 28672 28673
subst 28492 28494 28433 28505 28674
+ 26118 1869
+ 26466 1869
= 28677 26597
refl 28676
law 28679
subst 28678 1869 4802 5024 28680
= 28431 5043
refl 28430
law 28683
subst 28682 4763 26118 26427 28684
subst 28432 28676 28490 28681 28685
subst 28432 28490 28433 28675 28686
subst 28432 28433 28429 28489 28687
+ 28430 51
= 26433 28689
+ 28431 1
= 26436 28691
= 24720 28431
imp 28692 28693
spec 26446 28430 26447
spec 28694 51 28695
+ 4763 1870
+ 26110 1870
= 28698 1
+ 51 28433
+ 28431 51
= 1 28701
= 28701 1
+ 28433 51
+ 51 28008
+ 51 28705
+ 28706 51
= 28707 1
+ 28002 51
+ 51 28709
+ 28705 51
+ 51 28711
= 28712 241
= 28711 1
+ 51 28006
+ 51 28009
= 28716 241
refl 28715
law 28718
subst 28717 28006 28002 28037 28719
+ 28705 1
+ 51 28032
= 28721 28722
spec 4835 27735 4836
spec 28723 51 28724
subst 28714 28715 28433 28720 28725
refl 28710
law 28727
subst 28713 28709 28433 28726 28728
+ 28706 1
+ 51 28721
= 28730 28731
spec 4835 28002 4836
spec 28732 51 28733
subst 28708 28710 28700 28729 28734
= 28701 5057
refl 28689
law 28737
subst 28736 28430 28433 28687 28738
subst 28703 28704 28700 28735 28739
subst 28702 28689 28700 28740 28738
+ 26118 4803
+ 26466 4803
= 28743 1
+ 51 28493
+ 5 28745
+ 51 28495
+ 17 28747
= 28748 1
+ 51 28494
+ 51 28496
= 28751 241
refl 28750
law 28753
subst 28752 28494 28433 28505 28754
spec 26473 28493 26478
subst 28749 28750 28700 28755 28756
+ 26117 4803
+ 5 28758
+ 26465 4803
+ 17 28760
= 28761 25
= 28760 1
+ 51 28512
+ 5 28764
+ 51 28514
+ 17 28766
= 28767 1
+ 51 28513
+ 51 28515
= 28770 241
refl 28769
law 28772
subst 28771 28513 28493 28524 28773
spec 26473 28512 26478
subst 28768 28769 28745 28774 28775
+ 26116 4803
+ 5 28777
+ 26464 4803
+ 17 28779
= 28780 25
= 28779 1
+ 51 28531
+ 5 28783
+ 51 28533
+ 17 28785
= 28786 1
+ 51 28532
+ 51 28534
= 28789 241
refl 28788
law 28791
subst 28790 28532 28512 28543 28792
spec 26473 28531 26478
subst 28787 28788 28764 28793 28794
+ 26115 4803
+ 5 28796
+ 26463 4803
+ 17 28798
= 28799 25
= 28798 1
+ 51 28550
+ 5 28802
+ 51 28552
+ 17 28804
= 28805 1
+ 51 28551
+ 51 28553
= 28808 241
refl 28807
law 28810
subst 28809 28551 28531 28562 28811
spec 26473 28550 26478
subst 28806 28807 28783 28812 28813
+ 26114 4803
+ 5 28815
+ 26124 4803
+ 17 28817
= 28818 25
= 28817 1
+ 51 28569
+ 5 28821
+ 51 28571
+ 17 28823
= 28824 1
+ 51 28570
+ 51 28572
= 28827 241
refl 28826
law 28829
subst 28828 28570 28550 28581 28830
spec 26473 28569 26478
subst 28825 28826 28802 28831 28832
+ 26113 4803
+ 5 28834
+ 26123 4803
+ 17 28836
= 28837 25
= 28836 1
+ 51 28588
+ 5 28840
+ 51 28590
+ 17 28842
= 28843 1
+ 51 28589
+ 51 28591
= 28846 241
refl 28845
law 28848
subst 28847 28589 28569 28600 28849
spec 26473 28588 26478
subst 28844 28845 28821 28850 28851
+ 24740 4803
+ 5 28853
+ 24566 4803
+ 17 28855
= 28856 25
= 28855 1
+ 51 28607
+ 5 28859
+ 51 28609
+ 17 28861
= 28862 1
+ 51 28608
+ 51 28610
= 28865 241
refl 28864
law 28867
subst 28866 28608 28588 28619 28868
spec 26473 28607 26478
subst 28863 28864 28840 28869 28870
+ 5 4803
+ 5 28872
+ 17 4803
+ 17 28874
= 28875 25
= 28874 1
+ 51 28620
+ 51 28622
= 28879 241
refl 28878
law 28881
subst 28880 28620 28607 28633 28882
spec 26473 4802 26478
subst 28877 28878 28859 28883 28884
refl 28873
law 28886
subst 28876 28872 28859 28885 28887
spec 26130 4803 26135
subst 28858 28873 28860 28888 28889
subst 28858 28860 28840 28871 28890
refl 28854
law 28892
subst 28857 28853 28840 28891 28893
spec 26549 4803 26550
subst 28839 28854 28841 28894 28895
subst 28839 28841 28821 28852 28896
refl 28835
law 28898
subst 28838 28834 28821 28897 28899
spec 26559 4803 26560
subst 28820 28835 28822 28900 28901
subst 28820 28822 28802 28833 28902
refl 28816
law 28904
subst 28819 28815 28802 28903 28905
spec 26569 4803 26570
subst 28801 28816 28803 28906 28907
subst 28801 28803 28783 28814 28908
refl 28797
law 28910
subst 28800 28796 28783 28909 28911
spec 26579 4803 26580
subst 28782 28797 28784 28912 28913
subst 28782 28784 28764 28795 28914
refl 28778
law 28916
subst 28781 28777 28764 28915 28917
spec 26589 4803 26590
subst 28763 28778 28765 28918 28919
subst 28763 28765 28745 28776 28920
refl 28759
law 28922
subst 28762 28758 28745 28921 28923
spec 26599 4803 26600
subst 28744 28759 28746 28924 28925
subst 28744 28746 28700 28757 28926
+ 26118 1870
+ 26466 1870
= 28929 26597
refl 28928
law 28931
subst 28930 1870 4803 5029 28932
+ 1 1870
= 28698 28934
refl 28697
law 28936
subst 28935 4763 26118 26427 28937
subst 28699 28928 28742 28933 28938
subst 28699 28742 28700 28927 28939
subst 28699 28700 28689 28741 28940
= 1 28698
spec 26645 1870 26679
mp 26629 28943 3969
mp 3671 28944 3969
subst 28942 28697 122 28945 28937
subst 20516 28697 28689 28941 28946
subst 26454 122 28689 28947 26719
subst 26451 26452 28689 28948 26760
mp 28690 28696 28949
subst 26108 28430 28429 28688 28950
subst 26106 24566 28429 28951 26792
subst 28428 248 203 3969 28952
mp 28419 28426 28953
mp 28417 3969 28954
intro 28955
gen 28956
mp 26067 26082 28957
intro 28958
dne 28959
subst 1271 5 28415 28960 4686
= 1300 28416
imp 28962 89
all 28963
imp 28964 89
* 248 1614
+ 28966 51
* 248 1600
+ 28968 51
= 28969 1
+ 51 28269
= 1 28416
= 28416 1
+ 26811 4799
= 27331 1
+ 51 28322
+ 1 28976
= 27338 1
+ 51 28323
= 27342 241
refl 28979
law 28981
subst 28980 28323 28269 28331 28982
spec 27494 28322 27496
subst 28978 28979 28971 28983 28984
+ 26810 4799
+ 1 28986
= 27351 8
= 27350 1
+ 51 28336
+ 1 28990
= 27357 1
+ 51 28337
= 27361 241
refl 28993
law 28995
subst 28994 28337 28322 28345 28996
spec 27494 28336 27496
subst 28992 28993 28976 28997 28998
+ 1317 4799
+ 1 29000
= 27370 8
= 27369 1
+ 51 4829
+ 1 29004
= 27376 1
+ 51 28350
= 27380 241
refl 29007
law 29009
subst 29008 28350 28336 28358 29010
spec 27494 4829 27496
subst 29006 29007 28990 29011 29012
+ 1 4799
+ 1 29014
= 27389 8
= 27388 1
+ 51 28359
= 27394 241
refl 29018
law 29020
subst 29019 28359 4829 28364 29021
spec 27494 4798 27496
subst 29017 29018 29004 29022 29023
refl 29015
law 29025
subst 29016 29014 29004 29024 29026
spec 26819 4799 26821
subst 29003 29015 29005 29027 29028
subst 29003 29005 28990 29013 29029
refl 29001
law 29031
subst 29002 29000 28990 29030 29032
spec 27524 4799 27525
subst 28989 29001 28991 29033 29034
subst 28989 28991 28976 28999 29035
refl 28987
law 29037
subst 28988 28986 28976 29036 29038
spec 27534 4799 27535
subst 28975 28987 28977 29039 29040
subst 28975 28977 28971 28985 29041
+ 26811 1866
= 28472 27532
refl 29043
law 29045
subst 29044 1866 4799 5009 29046
= 28416 8197
refl 28415
law 29049
subst 29048 26063 26811 26905 29050
subst 28973 29043 28974 29047 29051
subst 28973 28974 28971 29042 29052
subst 28972 28415 28971 29053 29050
+ 28269 51
+ 27066 51
= 29056 1
+ 27486 51
+ 51 29058
+ 26504 51
+ 51 29060
= 29061 241
= 29060 1
+ 51 27489
+ 51 26507
= 29065 241
refl 29064
law 29067
subst 29066 27489 27486 27538 29068
+ 26504 1
+ 51 27532
= 29070 29071
spec 4835 26811 4836
spec 29072 51 29073
subst 29063 29064 28269 29069 29074
refl 29059
law 29076
subst 29062 29058 28269 29075 29077
+ 27066 1
+ 51 29070
= 29079 29080
spec 4835 27486 4836
spec 29081 51 29082
subst 29057 29059 28971 29078 29083
= 28969 5057
= 28968 1
* 4798 27502
* 4798 26522
= 29088 1
* 51 27502
+ 29090 29090
* 51 26522
+ 29092 29092
= 29093 1
+ 27502 29090
+ 26522 29092
= 29096 28294
= 29092 1
+ 1639 27550
+ 1639 27552
= 29100 1
+ 51 27550
+ 51 27552
= 29103 241
refl 29102
law 29105
subst 29104 27550 1317 27561 29106
= 29100 27565
refl 29099
law 29109
subst 29108 1639 51 8501 29110
subst 29101 29102 27502 29107 29111
spec 8513 1317 8519
subst 29098 29099 27502 29112 29113
refl 29095
law 29115
subst 29097 29090 27502 29114 29116
+ 1 29092
= 29093 29118
refl 29091
law 29120
subst 29119 29090 27502 29114 29121
subst 29094 29095 28273 29117 29122
spec 8533 27502 8539
subst 29089 29091 28273 29123 29124
subst 29089 28273 28269 28299 29125
* 4798 1614
* 4798 1600
= 29128 8531
refl 29127
law 29130
subst 29129 1614 27502 28308 29131
* 1 1600
= 28968 29133
refl 28966
law 29135
subst 29134 248 4798 5004 29136
subst 29086 29127 29087 29132 29137
subst 29086 29087 28269 29126 29138
refl 28967
law 29140
subst 29085 28966 28269 29139 29141
subst 28970 29055 28971 29084 29142
subst 28970 28971 28415 29054 29143
spec 1606 1614 3969
subst 1625 28967 28415 29144 29145
= 28416 1317
imp 29147 89
all 29148
imp 29149 89
imp 29150 28965
imp 28965 29150
imp 29152 89
imp 29151 29153
spec 1330 28415 3969
mp 29151 3969 3969
intro 29156
intro 29157
mp 29154 29155 29158
intro 29159
dne 29160
mp 29150 29161 3969
mp 28965 29146 29162
intro 29163
subst 1590 28415 5 28961 29164
mp 2232 29165 3969
intro 29166
dne 29167
intro 29168
mp 26052 3969 29169
spec 27631 1870 27678
mp 3607 29171 3969
mp 3770 29172 3969
mp 15812 15837 29173
intro 29174
spec 27685 1870 27686
mp 3593 29176 3969
mp 3770 29177 3969
mp 8292 8322 29178
intro 29179
mp 3594 3969 29180
mp 3607 29175 29181
intro 29182
mp 3608 29183 3969
intro 29184
dne 29185
intro 29186
mp 26053 29170 29187
intro 29188
mp 26056 3969 29189
intro 29190
gen 29191
mp 26035 26051 29192
intro 29193
dne 29194
intro 29195
intro 29196
intro 29197
intro 29198
gen 29199
gen 29200
mp 2032 28414 29201
intro 29202
spec 1606 1 3969
gen 29204
mp 1607 29203 29205
intro 29206
s 24740
= 17 29208
= 2427 26452
imp 17671 3977
imp 3977 17671
imp 29212 89
imp 29211 29213
spec 1854 17 3969
mp 2414 29215 3969
mp 29212 3969 3969
intro 29217
intro 29218
mp 29214 29216 29219
intro 29220
dne 29221
mp 3977 29222 3969
spec 17670 1 29223
mp 3441 29224 3969
subst 260 1 51 29225 4708
+ 2426 51
= 29227 1
= 1 26452
= 26452 1
= 1 26433
+ 24740 0
s 29232
= 26741 203
add0 24740
law 29235
refl 29233
law 29237
subst 29234 29232 24740 29236 29238
addS 24740 0
law 29240
subst 26529 29233 29208 29239 29241
refl 26525
law 29243
subst 29231 26525 29208 29242 29244
subst 29230 26525 26522 26543 29245
refl 29208
law 29247
subst 29229 29208 26522 29246 29248
= 29227 5057
= 2426 1
= 2426 6474
refl 1599
law 29253
subst 29252 248 4798 5004 29254
subst 29251 26274 24740 26300 29255
refl 1600
law 29257
subst 29250 1599 24740 29256 29258
subst 29228 26525 26522 26543 29259
subst 29228 26522 29208 29249 29260
subst 29210 51 1 29226 29261
+ 2426 5
= 1 29263
imp 17669 2428
imp 26698 29265
= 2427 388
imp 29267 89
imp 1299 29268
imp 29269 89
imp 29270 89
all 29271
imp 29272 89
imp 1295 29273
imp 29274 89
imp 2425 29275
imp 29276 89
imp 3303 21942
imp 29277 29278
all 29279
= 323 657
imp 29281 89
imp 321 29282
imp 29283 89
imp 29284 89
all 29285
imp 29286 89
imp 317 29287
imp 29288 89
imp 313 29289
imp 29290 89
imp 27671 21955
imp 29291 29292
all 29293
all 29294
spec 1375 17 3969
spec 29295 248 29296
spec 29280 5 29297
spec 29266 1 29298
mp 2438 29299 3969
mp 3441 29300 3969
refl 1962
law 29302
subst 29264 1962 17 29301 29303
subst 20220 1962 29208 29262 29304
mp 29209 3969 29305
intro 29306
gen 29307
mp 18019 18024 29308
intro 29309
dne 29310
intro 29311
intro 29312
intro 29313
gen 29314
gen 29315
mp 1980 29207 29316
intro 29317
imp 1872 260
= 4750 17
imp 29320 89
all 29321
imp 29322 89
imp 29323 89
imp 4743 29324
imp 29325 89
imp 1878 29326
imp 29327 89
imp 29319 29328
imp 29329 89
imp 29330 89
all 29331
spec 1287 1871 18100
imp 25915 1993
imp 25914 29334
imp 2007 29335
imp 11654 89
= 1 1867
imp 29338 89
imp 11596 89
= 1 1869
imp 29341 89
imp 1872 1271
= 4750 122
imp 29344 89
all 29345
imp 29346 89
imp 29347 89
imp 4743 29348
imp 29349 89
imp 1878 29350
imp 29351 89
imp 29343 29352
imp 29353 89
subst 29354 1 1870 3969 3969
intro 29355
intro 29356
intro 29357
intro 29358
+ 1870 1
= 29360 5
imp 29361 89
all 29362
imp 29363 89
= 8 1870
imp 29365 89
all 29366
imp 29367 89
spec 224 1 3969
spec 223 1870 29369
spec 447 1 3969
spec 446 1870 29371
mp 29327 3969 3969
intro 29373
intro 29374
mp 29329 3969 29375
intro 29376
dne 29377
mp 1878 29378 11559
mp 29325 29379 11563
intro 29380
dne 29381
mp 4743 29372 29382
mp 29368 29370 29383
= 7 1870
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
spec 1649 1 3969
spec 1648 1870 29390
= 8 1869
imp 29392 89
all 29393
imp 29394 89
spec 223 1869 29369
spec 446 1869 29371
mp 29388 29397 3969
mp 29395 29396 29398
= 7 1869
imp 29400 89
all 29401
imp 29402 89
imp 29403 89
spec 1648 1869 29390
+ 1868 1
= 29406 5
imp 29407 89
all 29408
imp 29409 89
= 8 1868
imp 29411 89
all 29412
imp 29413 89
spec 223 1868 29369
spec 446 1868 29371
mp 29403 29416 3969
mp 29414 29415 29417
= 7 1868
imp 29419 89
all 29420
imp 29421 89
imp 29422 89
spec 1648 1868 29390
= 8 1867
imp 29425 89
all 29426
imp 29427 89
spec 223 1867 29369
spec 446 1867 29371
mp 29422 29430 3969
mp 29428 29429 29431
= 7 1867
imp 29433 89
all 29434
imp 29435 89
imp 29436 89
spec 1648 1867 29390
+ 1866 1
= 29439 5
imp 29440 89
all 29441
imp 29442 89
= 8 1866
imp 29444 89
all 29445
imp 29446 89
spec 223 1866 29369
spec 446 1866 29371
mp 29436 29449 3969
mp 29447 29448 29450
= 7 1866
imp 29452 89
all 29453
imp 29454 89
imp 29455 89
spec 1648 1866 29390
= 8 248
imp 29458 89
all 29459
imp 29460 89
spec 223 248 29369
spec 446 248 29371
mp 29455 29463 3969
mp 29461 29462 29464
imp 1299 89
spec 1648 248 29390
= 8 51
imp 29468 89
all 29469
imp 29470 89
spec 223 51 29369
spec 446 51 29371
mp 1299 29473 3969
mp 29471 29472 29474
= 7 51
imp 29476 89
all 29477
imp 29478 89
imp 29479 89
spec 1648 51 29390
spec 223 0 29369
spec 446 0 29371
mp 29479 29483 3969
mp 1019 29482 29484
mp 107 29485 20391
mp 201 3969 29486
intro 29487
mp 29480 29481 29488
mp 245 29475 29489
mp 258 3969 29490
intro 29491
mp 29466 29467 29492
mp 253 29465 29493
mp 1003 3969 29494
intro 29495
mp 29456 29457 29496
mp 29443 29451 29497
mp 11654 3969 29498
intro 29499
mp 29437 29438 29500
mp 8161 29432 29501
mp 29338 3969 29502
intro 29503
mp 29423 29424 29504
mp 29410 29418 29505
mp 11596 3969 29506
intro 29507
mp 29404 29405 29508
mp 15820 29399 29509
mp 29341 3969 29510
intro 29511
mp 29389 29391 29512
mp 29364 29384 29513
mp 8170 29359 29514
mp 29336 3969 29515
intro 29516
= 0 51
= 241 51
imp 29519 89
all 29520
imp 29521 89
spec 26071 51 26072
= 4991 51
spec 29520 0 3969
mp 29524 29525 4995
intro 29526
mp 29522 29523 29527
= 24616 17355
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 1299 20385
imp 1295 29536
imp 24647 29537
= 179 248
imp 29539 89
all 29540
imp 29541 89
imp 1299 114
imp 29542 29543
imp 2228 29544
all 29545
spec 1435 248 3969
spec 29546 0 29547
spec 29538 51 29548
+ 1869 1599
= 29550 17355
imp 29551 89
all 29552
imp 29553 89
imp 29554 89
all 29555
imp 29556 89
+ 1869 1300
= 24616 29558
imp 29559 89
all 29560
imp 29561 89
imp 29562 89
all 29563
imp 29564 89
= 29550 2221
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
all 29570
imp 29571 89
imp 29572 24647
imp 29565 29573
= 24616 18041
imp 29575 89
all 29576
imp 29577 89
imp 29578 89
all 29579
imp 29580 89
imp 2228 24647
imp 29581 29582
all 29583
spec 24679 0 24680
spec 29584 1869 29585
spec 29574 51 29586
* 248 1866
+ 0 29588
= 29589 29558
imp 29590 89
all 29591
imp 29592 89
spec 29563 1866 3969
* 248 0
+ 1869 29595
= 29589 29596
spec 29591 0 3969
= 29589 1
= 1 29596
= 29596 1
+ 4802 29595
= 29602 4869
= 29595 1
* 4798 0
mul0 4798
law 29606
= 29595 5063
refl 29595
law 29609
subst 29608 248 4798 5004 29610
subst 29604 29605 0 29607 29611
refl 29602
law 29613
subst 29603 29595 0 29612 29614
+ 1 29595
= 29596 29616
refl 29596
law 29618
subst 29617 1869 4802 5024 29619
subst 29601 29602 4903 29615 29620
subst 29601 4903 4802 4907 29621
subst 29600 29596 4802 29622 29619
+ 0 4802
spec 3 4802 3969
= 29589 2
= 29588 1
* 4798 1866
= 29628 8531
refl 29628
law 29630
subst 29629 1866 4799 5009 29631
= 29588 12644
refl 29588
law 29634
subst 29633 248 4798 5004 29635
subst 29627 29628 12558 29632 29636
subst 29627 12558 4802 12578 29637
refl 29589
law 29639
subst 29626 29588 4802 29638 29640
subst 29599 29624 4802 29625 29641
subst 29599 4802 29596 29623 29642
mp 29597 29598 29643
intro 29644
mp 29593 29594 29645
intro 29646
mp 29565 29587 29647
= 29550 18041
imp 29649 89
all 29650
imp 29651 89
imp 29652 89
all 29653
imp 29654 89
= 29550 17972
imp 29656 89
all 29657
imp 29658 89
imp 29659 89
all 29660
imp 29661 89
imp 18108 29572
imp 29662 29663
imp 2228 29572
imp 29655 29665
all 29666
spec 24679 1869 24680
spec 29667 5 29668
spec 29664 51 29669
+ 1869 4763
= 29671 8712
imp 29672 89
all 29673
imp 29674 89
imp 29675 89
all 29676
imp 29677 89
= 1300 1871
imp 29679 89
all 29680
imp 29681 89
= 29671 8662
imp 29683 89
all 29684
imp 29685 89
imp 29686 89
all 29687
imp 29688 89
imp 29689 29572
imp 29682 29690
imp 8669 2228
imp 29682 29692
all 29693
= 1300 122
imp 29695 89
all 29696
imp 29697 89
imp 1097 2228
imp 29698 29699
all 29700
all 29701
spec 1864 248 3969
spec 29702 1871 29703
spec 29694 1869 29704
spec 29691 5 29705
* 248 1867
= 29707 1871
spec 29680 1867 3969
= 29707 1
* 4798 1867
= 29711 8531
refl 29711
law 29713
subst 29712 1867 4800 5014 29714
= 29707 12243
refl 29707
law 29717
subst 29716 248 4798 5004 29718
subst 29710 29711 12125 29715 29719
subst 29710 12125 4804 12165 29720
subst 29710 4804 1871 5035 29721
mp 29708 29709 29722
intro 29723
mp 29682 29706 29724
= 1869 5
imp 1872 29726
= 29360 1871
imp 29728 89
all 29729
imp 29730 89
+ 1883 1869
= 29732 17
imp 29733 89
all 29734
imp 29735 89
imp 29736 89
imp 29731 29737
imp 29738 89
imp 1878 29739
imp 29740 89
imp 29727 29741
imp 29742 89
= 8652 10962
imp 29744 89
all 29745
imp 29746 89
imp 29747 89
all 29748
imp 29749 89
imp 29354 29750
spec 18122 1871 18123
spec 29751 1869 29752
subst 29354 1 1869 3969 3969
mp 29743 29753 29754
mp 29678 29725 29755
mp 29655 29670 29756
mp 17933 29757 18096
mp 29557 29648 29758
mp 29535 29549 29759
mp 1295 29760 26077
mp 1837 29761 17426
mp 29518 29528 29762
intro 29763
dne 29764
mp 29336 3969 29765
intro 29766
mp 29342 29517 29767
intro 29768
dne 29769
mp 29336 3969 29770
intro 29771
subst 29354 1 1868 3969 3969
mp 2020 3969 29773
intro 29774
dne 29775
intro 29776
intro 29777
intro 29778
mp 29336 3969 29779
intro 29780
mp 29340 29772 29781
intro 29782
dne 29783
mp 29336 3969 29784
intro 29785
+ 1867 1599
= 29787 17355
imp 29788 89
all 29789
imp 29790 89
imp 29791 89
all 29792
imp 29793 89
+ 1867 1300
= 24616 29795
imp 29796 89
all 29797
imp 29798 89
imp 29799 89
all 29800
imp 29801 89
= 29787 2221
imp 29803 89
all 29804
imp 29805 89
imp 29806 89
all 29807
imp 29808 89
imp 29809 24647
imp 29802 29810
spec 29584 1867 29585
spec 29811 51 29812
+ 0 8431
= 29814 29795
imp 29815 89
all 29816
imp 29817 89
spec 29800 248 3969
+ 1867 29595
= 29814 29820
spec 29816 0 3969
= 29814 1
= 1 29820
= 29820 1
+ 4800 29595
= 29826 4851
refl 29826
law 29828
subst 29827 29595 0 29612 29829
= 29820 29616
refl 29820
law 29832
subst 29831 1867 4800 5014 29833
subst 29825 29826 4938 29830 29834
subst 29825 4938 4800 4942 29835
subst 29824 29820 4800 29836 29833
+ 0 4800
spec 3 4800 3969
= 29814 2
refl 29814
law 29841
subst 29840 8431 4800 8554 29842
subst 29823 29838 4800 29839 29843
subst 29823 4800 29820 29837 29844
mp 29821 29822 29845
intro 29846
mp 29818 29819 29847
intro 29848
mp 29802 29813 29849
= 29787 18041
imp 29851 89
all 29852
imp 29853 89
imp 29854 89
all 29855
imp 29856 89
= 29787 17972
imp 29858 89
all 29859
imp 29860 89
imp 29861 89
all 29862
imp 29863 89
imp 18108 29809
imp 29864 29865
imp 2228 29809
imp 29857 29867
all 29868
spec 24679 1867 24680
spec 29869 5 29870
spec 29866 51 29871
+ 1867 4763
= 29873 8712
imp 29874 89
all 29875
imp 29876 89
imp 29877 89
all 29878
imp 29879 89
= 29873 8662
imp 29881 89
all 29882
imp 29883 89
imp 29884 89
all 29885
imp 29886 89
imp 29887 29809
imp 29682 29888
spec 29694 1867 29704
spec 29889 5 29890
mp 29682 29891 29724
= 1867 5
imp 1872 29893
= 29406 1871
imp 29895 89
all 29896
imp 29897 89
+ 1883 1867
= 29899 17
imp 29900 89
all 29901
imp 29902 89
imp 29903 89
imp 29898 29904
imp 29905 89
imp 1878 29906
imp 29907 89
imp 29894 29908
imp 29909 89
spec 29751 1867 29752
subst 29354 1 1867 3969 3969
mp 29910 29911 29912
mp 29880 29892 29913
mp 29857 29872 29914
mp 17933 29915 18096
mp 29794 29850 29916
mp 29535 29549 29917
mp 1295 29918 26077
mp 1837 29919 17426
mp 29518 29528 29920
intro 29921
dne 29922
mp 29336 3969 29923
intro 29924
mp 29339 29786 29925
intro 29926
dne 29927
mp 29336 3969 29928
intro 29929
subst 29354 1 1866 3969 3969
mp 2051 3969 29931
intro 29932
dne 29933
intro 29934
intro 29935
mp 29336 3969 29936
intro 29937
mp 29337 29930 29938
intro 29939
dne 29940
mp 29336 3969 29941
intro 29942
+ 248 1599
= 29944 17355
imp 29945 89
all 29946
imp 29947 89
imp 29948 89
all 29949
imp 29950 89
+ 248 1300
= 24616 29952
imp 29953 89
all 29954
imp 29955 89
imp 29956 89
all 29957
imp 29958 89
= 29944 2221
imp 29960 89
all 29961
imp 29962 89
imp 29963 89
all 29964
imp 29965 89
imp 29966 24647
imp 29959 29967
spec 29584 248 29585
spec 29968 51 29969
+ 0 12324
= 29971 29952
imp 29972 89
all 29973
imp 29974 89
spec 29957 51 3969
+ 248 29595
= 29971 29977
spec 29973 0 3969
= 29971 1
= 1 29977
= 29977 1
+ 4798 29595
= 29983 4828
refl 29983
law 29985
subst 29984 29595 0 29612 29986
= 29977 29616
refl 29977
law 29989
subst 29988 248 4798 5004 29990
subst 29982 29983 4974 29987 29991
subst 29982 4974 4798 4978 29992
subst 29981 29977 4798 29993 29990
+ 0 4798
spec 3 4798 3969
= 29971 2
refl 29971
law 29998
subst 29997 12324 4798 12436 29999
subst 29980 29995 4798 29996 30000
subst 29980 4798 29977 29994 30001
mp 29978 29979 30002
intro 30003
mp 29975 29976 30004
intro 30005
mp 29959 29970 30006
= 29944 18041
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
all 30012
imp 30013 89
= 29944 17972
imp 30015 89
all 30016
imp 30017 89
imp 30018 89
all 30019
imp 30020 89
imp 18108 29966
imp 30021 30022
imp 2228 29966
imp 30014 30024
all 30025
spec 24679 248 24680
spec 30026 5 30027
spec 30023 51 30028
+ 248 4763
= 30030 8712
imp 30031 89
all 30032
imp 30033 89
imp 30034 89
all 30035
imp 30036 89
= 30030 8662
imp 30038 89
all 30039
imp 30040 89
imp 30041 89
all 30042
imp 30043 89
imp 30044 29966
imp 29682 30045
spec 29694 248 29704
spec 30046 5 30047
mp 29682 30048 29724
= 248 5
imp 1872 30050
= 29439 1871
imp 30052 89
all 30053
imp 30054 89
+ 1883 248
= 30056 17
imp 30057 89
all 30058
imp 30059 89
imp 30060 89
imp 30055 30061
imp 30062 89
imp 1878 30063
imp 30064 89
imp 30051 30065
imp 30066 89
spec 29751 248 29752
subst 29354 1 248 3969 3969
mp 30067 30068 30069
mp 30037 30049 30070
mp 30014 30029 30071
mp 17933 30072 18096
mp 29951 30007 30073
mp 29535 29549 30074
mp 1295 30075 26077
mp 1837 30076 17426
mp 29518 29528 30077
intro 30078
dne 30079
mp 29336 3969 30080
intro 30081
mp 1848 29943 30082
intro 30083
dne 30084
mp 29336 3969 30085
intro 30086
subst 29354 1 51 3969 3969
mp 2006 3969 30088
intro 30089
dne 30090
intro 30091
mp 29336 3969 30092
intro 30093
mp 259 30087 30094
intro 30095
dne 30096
mp 29336 3969 30097
intro 30098
= 24616 24624
imp 30100 89
all 30101
imp 30102 89
imp 30103 89
all 30104
imp 30105 89
imp 24647 24647
imp 30106 30107
spec 29584 0 29585
spec 30108 51 30109
+ 0 29595
= 30111 24624
imp 30112 89
all 30113
imp 30114 89
spec 30104 0 3969
= 30111 30111
spec 30113 0 3969
refl 30111
law 30119
mp 30117 30118 30120
intro 30121
mp 30115 30116 30122
intro 30123
mp 30106 30110 30124
= 24616 17972
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
all 30130
imp 30131 89
imp 18108 24647
imp 30132 30133
spec 29584 5 29585
spec 30134 51 30135
+ 0 4763
= 30137 8712
imp 30138 89
all 30139
imp 30140 89
imp 30141 89
all 30142
imp 30143 89
= 30137 8662
imp 30145 89
all 30146
imp 30147 89
imp 30148 89
all 30149
imp 30150 89
imp 30151 24647
imp 29682 30152
spec 29694 0 29704
spec 30153 5 30154
mp 29682 30155 29724
= 0 5
imp 1872 30157
+ 1883 0
= 30159 17
imp 30160 89
all 30161
imp 30162 89
imp 30163 89
imp 1878 30164
imp 30165 89
imp 1878 30166
imp 30167 89
imp 30158 30168
imp 30169 89
spec 29751 0 29752
subst 29354 1 0 3969 3969
mp 30170 30171 30172
mp 30144 30156 30173
mp 29581 30136 30174
mp 17933 30175 18096
mp 29535 30125 30176
mp 29535 29549 30177
mp 1295 30178 26077
mp 1837 30179 17426
mp 29518 29528 30180
intro 30181
dne 30182
mp 29336 3969 30183
intro 30184
mp 202 30099 30185
intro 30186
dne 30187
mp 29336 3969 30188
intro 30189
gen 30190
mp 29332 29333 30191
intro 30192
dne 30193
intro 30194
gen 30195
mp 1960 29318 30196
intro 30197
= 18727 3996
imp 30199 89
all 30200
imp 30201 89
imp 30202 89
all 30203
imp 30204 89
= 21651 20784
imp 30206 89
all 30207
imp 30208 89
imp 30209 89
all 30210
imp 30211 89
= 21717 20454
imp 30213 89
all 30214
imp 30215 89
imp 30216 89
all 30217
imp 30218 89
* 664 322
+ 388 30220
= 30221 20784
imp 30222 89
all 30223
imp 30224 89
spec 30217 69 3969
* 657 69
+ 137 30227
+ 122 18972
= 30228 30229
spec 30223 70 3969
= 30221 1
* 6504 5
+ 137 30233
* 25045 17
+ 388 30235
= 30236 1
+ 122 18971
* 25045 5
+ 137 30239
= 30240 1
* 1 18880
+ 30242 122
* 664 158
+ 137 30244
= 1 30245
= 30245 1
+ 122 30242
spec 18857 30242 18858
= 30245 138
= 30244 1
* 657 6474
* 664 18745
= 30253 1
* 1 6504
* 5 25045
= 30256 59
* 1 664
= 1161 30258
spec 66 657 3969
spec 30259 17 30260
refl 30255
law 30262
subst 30257 6504 18880 30261 30263
* 18751 17
* 903 1
* 5 1161
= 30266 30267
spec 85 657 18763
spec 30268 17 30269
* 1144 17
* 1159 122
= 30272 2189
spec 30259 1 30260
refl 30271
law 30275
subst 30273 1144 18751 30274 30276
= 1 30272
* 2357 1
* 835 59
= 30279 30280
all 30281
spec 86 657 3969
spec 30282 1 30283
spec 18779 17 30284
subst 30278 30271 30252 30285 30276
subst 30254 30271 30265 30277 30286
subst 30254 30265 30255 30270 30287
subst 30254 30255 30242 30264 30288
= 30244 1161
refl 18972
law 30291
subst 30290 70 6474 18791 30292
subst 30251 30252 30242 30289 30293
refl 30229
law 30295
subst 30250 18972 30242 30294 30296
subst 30247 30248 30243 30249 30297
subst 30246 30229 30243 30298 30296
= 30240 138
= 30239 1
* 24957 5
= 30302 1
* 17 18751
* 122 903
= 30305 1
* 6474 657
spec 18815 657 18816
* 70 657
* 158 664
= 30310 30258
refl 30309
law 30312
subst 30311 70 6474 18791 30313
= 1 30310
spec 18827 657 18833
subst 30315 30309 30304 30316 30313
subst 30306 30309 30307 30314 30317
subst 30306 30307 30242 30308 30318
* 122 1159
= 30320 433
refl 18960
law 30322
subst 30321 1144 18751 30274 30323
* 122 1161
= 25432 30325
spec 18831 657 18832
spec 30326 1 30327
subst 30303 18960 30304 30324 30328
subst 30303 30304 30242 30319 30329
= 30239 64
refl 18971
law 30332
subst 30331 6504 18880 30261 30333
subst 30301 18959 30242 30330 30334
refl 30238
law 30336
subst 30300 18971 30242 30335 30337
subst 30241 30248 30243 30249 30338
subst 30241 30243 30229 30299 30339
+ 137 64
= 18727 30341
= 1 25045
refl 6504
law 30344
subst 30343 6504 388 3969 30345
subst 30342 388 6504 30346 18862
subst 18854 30238 30229 30340 30347
subst 18926 1057 30229 30348 3969
+ 388 6474
= 30236 30350
refl 30234
law 30352
subst 30351 6504 388 3969 30353
subst 30237 1056 30229 30349 30354
* 5 18880
+ 30356 137
= 1 30236
+ 137 30356
spec 18930 30356 18931
= 30236 18928
= 30235 1
* 18880 5
* 24957 17
= 30364 1
* 17 2069
* 122 24921
= 30367 1
* 18891 657
spec 18895 657 18898
* 69 657
* 322 664
= 30372 30258
refl 30371
law 30374
subst 30373 69 18891 18903 30375
= 1 30372
spec 18910 657 18911
subst 30377 30371 30366 30378 30375
subst 30368 30371 30369 30376 30379
subst 30368 30369 30356 30370 30380
* 17 1142
* 122 6522
= 30383 433
spec 30259 5 30260
refl 30382
law 30386
subst 30384 1142 2069 30385 30387
spec 30326 5 30327
subst 30365 30382 30366 30388 30389
subst 30365 30366 30356 30381 30390
= 30235 6474
refl 30233
law 30393
subst 30392 6504 18880 30261 30394
subst 30362 30363 30356 30391 30395
subst 30361 30233 30356 30396 30353
subst 30237 30359 30357 30360 30397
subst 30358 30234 30357 30398 30353
= 30221 18928
= 30220 1
* 657 18891
* 664 3237
= 30403 1
* 5 6504
* 17 25045
= 30406 70
refl 30405
law 30408
subst 30407 6504 18880 30261 30409
* 2069 17
* 17 1161
= 25382 30412
spec 18896 657 18897
spec 30413 17 30414
* 1142 17
* 6522 122
= 30417 2189
refl 30416
law 30419
subst 30418 1142 2069 30385 30420
= 1 30417
* 6522 1
* 664 70
= 30423 30424
spec 30282 5 30283
spec 30425 17 30426
subst 30422 30416 30402 30427 30420
subst 30404 30416 30411 30421 30428
subst 30404 30411 30405 30415 30429
subst 30404 30405 30356 30410 30430
= 30220 1161
refl 30227
law 30433
subst 30432 69 18891 18903 30434
subst 30401 30402 30356 30431 30435
refl 30228
law 30437
subst 30400 30227 30356 30436 30438
subst 30232 30359 30357 30360 30439
subst 30232 30357 30234 30399 30440
subst 30232 30234 30229 30355 30441
mp 30230 30231 30442
intro 30443
mp 30225 30226 30444
intro 30445
mp 30219 3969 30446
intro 30447
gen 30448
mp 1060 3969 30449
intro 30450
dne 30451
mp 30212 3969 30452
intro 30453
gen 30454
mp 1063 3969 30455
intro 30456
dne 30457
mp 30205 3969 30458
intro 30459
gen 30460
mp 1858 3969 30461
intro 30462
dne 30463
intro 30464
intro 30465
gen 30466
gen 30467
gen 30468
gen 30469
mp 1865 30198 30470
intro 30471
spec 1631 1 3969
spec 1630 1 30473
mp 1618 30474 3969
spec 92 1 3969
mp 92 30475 30476
intro 30477
spec 1623 1 3969
mp 1619 3969 3969
intro 30480
intro 30481
mp 1622 30479 30482
intro 30483
dne 30484
spec 1597 1 3969
mp 1594 3969 3969
intro 30487
intro 30488
mp 1596 30486 30489
intro 30490
dne 30491
mp 1592 30492 3969
mp 1590 30485 30493
mp 1618 30478 30494
intro 30495
mp 1849 3969 30496
mp 1593 3969 3969
intro 30498
intro 30499
mp 1596 30486 30500
intro 30501
dne 30502
mp 1620 3969 3969
intro 30504
intro 30505
mp 1622 30479 30506
intro 30507
dne 30508
imp 14449 89
spec 262 248 21909
mp 1325 30511 25178
spec 8298 248 8299
mp 1837 3969 3969
intro 30514
intro 30515
mp 1846 3969 30516
intro 30517
dne 30518
mp 1837 30513 30519
subst 1003 248 51 3969 14463
mp 14472 30520 30521
intro 30522
mp 30510 30512 30523
subst 1003 248 1 30524 14463
mp 1003 3969 30525
intro 30526
mp 1590 30485 30527
mp 1618 30509 30528
mp 1590 30503 30529
intro 30530
mp 1850 30497 30531
intro 30532
intro 30533
gen 30534
mp 1855 30472 30535
intro 30536
imp 1841 89
imp 29471 30538
imp 253 30539
all 30540
= 29439 8431
imp 30542 89
all 30543
imp 30544 89
= 29439 1653
imp 30546 89
all 30547
imp 30548 89
imp 214 30538
imp 253 30550
all 30551
imp 30552 1847
imp 30549 30553
imp 1837 30554
spec 1832 248 3969
spec 30555 51 30556
mp 1837 30557 17426
+ 1866 51
= 30559 8431
spec 30543 51 3969
= 30559 1
= 1 8431
subst 30563 8431 4800 8554 8551
= 30559 5057
refl 30559
law 30566
subst 30565 1866 4799 5009 30567
subst 30562 4821 4800 4847 30568
subst 30562 4800 8431 30564 30569
mp 30560 30561 30570
intro 30571
mp 30545 30558 30572
= 249 51
imp 30574 89
all 30575
imp 30576 89
spec 191 51 3969
imp 118 253
imp 1712 30579
all 30580
spec 135 248 3969
spec 30581 1 30582
spec 30580 51 30583
mp 253 30584 3969
mp 29471 30585 3969
mp 30577 30578 30586
intro 30587
intro 30588
intro 30589
gen 30590
mp 30541 30573 30591
mp 1847 30537 30592
intro 30593
= 1659 137
imp 30595 89
all 30596
imp 30597 89
= 707 1653
imp 30599 89
all 30600
imp 30601 89
imp 30602 89
imp 30598 30603
imp 30604 89
imp 30605 118
all 30606
imp 30607 1819
imp 253 30608
all 30609
imp 30610 89
imp 1712 30611
imp 30612 89
imp 1828 30613
imp 30613 1828
imp 30615 89
imp 30614 30616
spec 1817 5 3969
mp 30615 3969 3969
intro 30619
intro 30620
mp 30617 30618 30621
intro 30622
dne 30623
imp 642 89
imp 459 30625
imp 253 30626
spec 30627 1 3969
mp 253 30628 3969
imp 19052 89
imp 30630 459
spec 1649 5 3969
spec 30631 1 30632
imp 30605 89
all 30634
spec 1700 17 3969
= 707 137
imp 30637 89
all 30638
imp 30639 89
spec 191 122 3969
* 274 274
+ 30642 1
= 30643 137
imp 30644 89
all 30645
imp 30646 89
= 707 30642
imp 30648 89
all 30649
imp 30650 89
* 706 706
= 3508 30652
imp 30653 89
all 30654
imp 30655 89
+ 30652 1
= 30657 5
imp 30658 89
all 30659
imp 30660 89
imp 30661 20564
imp 30656 30662
= 5655 17
imp 30664 89
all 30665
imp 30666 89
imp 118 22104
imp 30667 30668
all 30669
* 178 178
spec 135 274 3969
spec 30670 30671 30672
spec 30663 122 30673
mp 30651 30674 3969
= 30643 494
imp 30676 89
all 30677
imp 30678 89
= 30657 986
imp 30680 89
all 30681
imp 30682 89
= 1784 5
imp 30684 89
all 30685
imp 30686 89
imp 30687 30661
imp 30683 30688
* 708 708
+ 30690 1
= 30691 17
imp 30692 89
all 30693
imp 30694 89
= 30691 5
imp 30696 89
all 30697
imp 30698 89
imp 118 30699
imp 30695 30700
all 30701
spec 135 30671 3969
spec 30702 24243 30703
spec 30689 122 30704
= 30657 69
imp 30706 89
all 30707
imp 30708 89
imp 19062 30709
imp 19058 30710
= 3508 122
imp 30712 89
all 30713
imp 30714 89
+ 25489 1
= 30716 158
imp 30717 89
all 30718
imp 30719 89
imp 118 30720
imp 30715 30721
all 30722
= 5655 122
imp 30724 89
all 30725
imp 30726 89
* 934 17
+ 30728 1
= 30729 158
imp 30730 89
all 30731
imp 30732 89
imp 118 30733
imp 30727 30734
all 30735
all 30736
spec 167 178 3969
spec 30737 1 30738
spec 30723 178 30739
spec 30711 1 30740
imp 131 19062
imp 1721 30742
spec 20567 5 20568
spec 30743 1 30744
mp 19716 30745 3969
= 1659 388
imp 30747 89
all 30748
imp 30749 89
= 3508 1653
imp 30751 89
all 30752
imp 30753 89
imp 30754 89
imp 30750 30755
imp 30756 89
imp 30757 131
spec 30758 1 3969
mp 30605 30759 3969
mp 118 30746 30760
mp 19052 30741 30761
mp 19052 30762 30761
mp 30679 30705 30763
mp 30598 3969 3969
intro 30765
intro 30766
mp 30604 3969 30767
intro 30768
dne 30769
mp 30598 30764 30770
mp 30647 30675 30771
mp 30640 30641 30772
mp 89 3969 30773
intro 30774
gen 30775
mp 30635 30636 30776
intro 30777
dne 30778
intro 30779
mp 1647 30633 30780
mp 214 30629 30781
mp 569 30782 3969
intro 30783
intro 30784
intro 30785
gen 30786
mp 30610 21913 30787
intro 30788
mp 30613 30624 30789
intro 30790
intro 30791
intro 30792
gen 30793
gen 30794
mp 1833 30594 30795
intro 30796
mp 253 3969 23775
imp 1799 89
all 30799
spec 1700 5 3969
imp 19052 1703
imp 2408 30802
imp 1029 30803
spec 1716 5 3969
spec 30804 17 30805
mp 1544 30806 3969
mp 1712 30807 3969
= 810 178
imp 30809 89
all 30810
imp 30811 89
imp 196 19052
imp 30812 30813
spec 19065 203 19066
spec 30814 17 30815
= 810 6
imp 30817 89
all 30818
imp 30819 89
imp 131 30820
spec 185 5 3969
spec 30821 1 30822
imp 30605 131
spec 30824 1 3969
mp 1799 30825 3969
mp 118 30823 30826
mp 183 30816 30827
imp 30605 321
spec 1746 17 3969
mp 2408 3969 3969
intro 30831
intro 30832
mp 2413 3969 30833
intro 30834
dne 30835
mp 2408 30830 30836
spec 30829 1 30837
mp 1799 30838 3969
mp 296 30828 30839
mp 885 30808 30840
mp 2414 30841 3969
mp 89 3969 30842
intro 30843
gen 30844
mp 30800 30801 30845
intro 30846
dne 30847
intro 30848
intro 30849
intro 30850
gen 30851
mp 1809 30798 30852
intro 30853
intro 30854
mp 1813 3969 30855
spec 1782 1 3969
mp 253 30857 3969
mp 1703 30858 3969
imp 30757 118
all 30860
imp 30861 30625
imp 253 30862
spec 30863 1 3969
imp 8297 253
imp 245 30865
spec 220 51 3969
spec 30866 1 30867
spec 1770 1 3969
spec 1769 17 30869
= 64 17
spec 567 5 3969
= 18891 1
= 70 6474
spec 66 5 3969
spec 30874 1 30875
subst 3444 59 64 30876 17919
subst 30873 59 17 3969 30877
mp 30871 30872 30878
intro 30879
mp 569 30870 30880
= 0 17
spec 26071 17 26072
imp 253 245
imp 1295 30884
imp 118 245
imp 344 30886
all 30887
spec 135 51 3969
spec 30888 248 30889
spec 30885 17 30890
spec 112 51 3969
mp 1295 30891 30892
mp 2408 30893 3969
mp 317 30883 30894
mp 30882 30895 20634
intro 30896
mp 3979 30881 30897
mp 201 30898 20403
intro 30899
mp 20386 20392 30900
mp 245 30868 30901
= 5 17
imp 19052 1353
spec 199 5 3969
spec 30904 17 30905
mp 885 30906 3969
= 70 17
subst 260 1 51 3969 4708
subst 30908 51 1 30909 26175
subst 3444 59 5 30910 17919
subst 1352 59 17 3969 30911
mp 30903 30907 30912
intro 30913
subst 258 51 1 3969 14479
mp 258 30914 30915
intro 30916
mp 8297 30902 30917
mp 253 30864 30918
= 1784 137
imp 30920 89
all 30921
imp 30922 89
+ 24019 1
= 30924 388
imp 30925 89
all 30926
imp 30927 89
imp 30928 30758
= 1784 657
imp 30930 89
all 30931
imp 30932 89
= 1659 657
imp 30934 89
all 30935
imp 30936 89
= 5655 1653
imp 30938 89
all 30939
imp 30940 89
imp 30941 89
imp 30937 30942
imp 30943 89
imp 30944 118
imp 30933 30945
all 30946
spec 1803 122 3969
spec 30947 5 30948
spec 30929 1 30949
all 325
imp 30951 89
= 1784 322
imp 30953 89
all 30954
imp 30955 89
= 30924 1336
imp 30957 89
all 30958
imp 30959 89
+ 1336 1
= 30961 5
imp 30962 89
all 30963
imp 30964 89
= 30924 5
imp 30966 89
all 30967
imp 30968 89
imp 30965 30969
imp 30960 30970
* 137 137
+ 30972 1
= 30973 17
imp 30974 89
all 30975
imp 30976 89
= 30973 5
imp 30978 89
all 30979
imp 30980 89
imp 118 30981
imp 30977 30982
all 30983
spec 135 494 3969
spec 30984 69 30985
spec 30971 122 30986
= 25 17
imp 30988 89
all 30989
imp 30990 89
= 123 137
imp 30992 89
all 30993
imp 30994 89
= 30924 1087
imp 30996 89
all 30997
imp 30998 89
imp 131 30999
imp 30995 31000
= 138 388
imp 31002 89
all 31003
imp 31004 89
= 157 987
imp 31006 89
all 31007
imp 31008 89
imp 118 31009
imp 31005 31010
all 31011
= 18928 122
imp 31013 89
all 31014
imp 31015 89
+ 18575 1
= 31017 158
imp 31018 89
all 31019
imp 31020 89
imp 118 31021
imp 31016 31022
all 31023
all 31024
spec 167 5 3969
spec 31025 17 31026
spec 31012 5 31027
spec 31001 5 31028
imp 127 89
imp 780 89
imp 31031 517
spec 216 17 3969
spec 31032 5 31033
mp 31030 31034 3969
mp 528 31029 31035
spec 102 5 3969
mp 30991 31036 31037
mp 30956 30987 31038
= 69 122
= 322 1
imp 31041 30965
spec 120 69 3969
spec 31042 122 31043
mp 31040 31044 3969
mp 30952 31039 31045
mp 30923 30950 31046
mp 30605 31047 3969
intro 31048
gen 31049
mp 30607 30919 31050
mp 569 31051 30880
mp 89 3969 31052
intro 31053
all 30824
spec 30863 5 3969
mp 1712 31056 3969
= 30924 137
imp 31058 89
all 31059
imp 31060 89
= 30973 388
imp 31062 89
all 31063
imp 31064 89
imp 30757 780
imp 31065 31066
spec 30947 17 30948
spec 31067 1 31068
= 30924 322
imp 31070 89
all 31071
imp 31072 89
= 30973 1336
imp 31074 89
all 31075
imp 31076 89
imp 30965 30981
imp 31077 31078
+ 23954 1
= 31080 17
imp 31081 89
all 31082
imp 31083 89
= 31080 5
imp 31085 89
all 31086
imp 31087 89
imp 118 31088
imp 31084 31089
all 31090
spec 135 986 3969
spec 31091 69 31092
spec 31079 122 31093
= 123 122
imp 31095 89
all 31096
imp 31097 89
= 138 137
imp 31099 89
all 31100
imp 31101 89
= 30973 1087
imp 31103 89
all 31104
imp 31105 89
imp 780 31106
imp 31102 31107
= 18928 388
imp 31109 89
all 31110
imp 31111 89
= 31017 987
imp 31113 89
all 31114
imp 31115 89
imp 118 31116
imp 31112 31117
all 31118
+ 6504 1
= 31120 158
imp 31121 89
all 31122
imp 31123 89
imp 118 31124
imp 20542 31125
all 31126
all 31127
spec 167 17 3969
spec 31128 17 31129
spec 31119 17 31130
spec 31108 5 31131
spec 102 17 3969
mp 31098 31132 31133
mp 127 31134 3969
mp 31073 31094 31135
mp 30952 31136 31045
mp 31061 31069 31137
mp 30605 31138 3969
intro 31139
gen 31140
mp 31055 31057 31141
mp 1544 31142 3969
mp 89 3969 31143
intro 31144
mp 210 31054 31145
intro 31146
dne 31147
mp 89 3969 31148
intro 31149
gen 31150
mp 256 3969 31151
intro 31152
dne 31153
intro 31154
mp 532 3969 3969
intro 31156
intro 31157
mp 1773 3969 31158
intro 31159
dne 31160
mp 532 31155 31161
intro 31162
mp 1773 3969 23772
intro 31164
dne 31165
mp 253 31163 31166
intro 31167
mp 1774 3969 3969
intro 31169
intro 31170
mp 1776 3969 31171
intro 31172
dne 31173
mp 1774 31168 31174
intro 31175
mp 257 3969 3969
intro 31177
intro 31178
mp 1776 3969 31179
intro 31180
dne 31181
mp 257 31176 31182
intro 31183
mp 1777 31184 3969
mp 89 3969 31185
intro 31186
gen 31187
mp 1779 30859 31188
intro 31189
dne 31190
intro 31191
dne 31192
intro 31193
mp 1809 3969 3969
intro 31195
intro 31196
mp 1811 3969 31197
intro 31198
dne 31199
mp 1809 31194 31200
intro 31201
mp 1811 3969 23772
intro 31203
dne 31204
mp 253 31202 31205
intro 31206
mp 1812 31207 3969
intro 31208
mp 1814 30856 31209
intro 31210
gen 31211
mp 1818 30797 31212
intro 31213
spec 1648 5 29390
+ 1653 1
= 31216 122
imp 31217 89
all 31218
imp 31219 89
= 707 30671
imp 31221 89
all 31222
imp 31223 89
+ 30671 1
= 31225 5
imp 31226 89
all 31227
imp 31228 89
imp 31229 19062
imp 31224 31230
spec 20567 24395 20568
spec 31231 17 31232
mp 1796 3969 3969
intro 31234
intro 31235
mp 1798 3969 31236
intro 31237
dne 31238
mp 1796 31233 31239
= 31216 986
imp 31241 89
all 31242
imp 31243 89
= 31225 24019
imp 31245 89
all 31246
imp 31247 89
imp 30969 31229
imp 31248 31249
= 30643 17
imp 31251 89
all 31252
imp 31253 89
= 30643 5
imp 31255 89
all 31256
imp 31257 89
imp 118 31258
imp 31254 31259
all 31260
spec 135 24395 3969
spec 31261 494 31262
spec 31250 17 31263
= 31225 158
imp 31265 89
all 31266
imp 31267 89
imp 196 31268
imp 885 31269
* 274 17
+ 31271 1
= 31272 1087
imp 31273 89
all 31274
imp 31275 89
imp 118 31276
imp 19048 31277
all 31278
* 706 17
+ 31280 1
= 31281 158
imp 31282 89
all 31283
imp 31284 89
imp 118 31285
imp 1721 31286
all 31287
all 31288
spec 167 203 3969
spec 31289 5 31290
spec 31279 203 31291
spec 31270 5 31292
mp 532 31293 3969
mp 532 31294 3969
mp 31244 31264 31295
mp 1788 31296 3969
mp 31220 31240 31297
mp 20536 20537 31298
intro 31299
mp 1772 31215 31300
intro 31301
intro 31302
gen 31303
gen 31304
gen 31305
mp 1804 31214 31306
intro 31307
spec 1759 1 3969
mp 253 31309 3969
mp 1703 31310 3969
imp 296 89
imp 253 31312
imp 31313 89
imp 31314 89
imp 569 31315
imp 31316 89
imp 31317 89
all 31318
imp 31319 89
spec 31318 1 3969
spec 1769 5 30869
mp 257 31322 3969
spec 26071 5 26072
spec 30885 5 30890
mp 1295 31325 30892
mp 1712 31326 3969
mp 344 31324 31327
subst 1271 5 0 3969 4686
mp 30157 31328 31329
intro 31330
mp 1767 31323 31331
mp 201 31332 20403
intro 31333
mp 20386 20392 31334
mp 245 30868 31335
mp 258 3969 30915
intro 31337
mp 8297 31336 31338
mp 253 3969 31339
spec 220 1 3969
spec 219 5 31341
spec 1248 1 3969
spec 1247 5 31343
mp 257 31344 3969
mp 1767 31345 31331
mp 214 31342 31346
mp 1748 31347 3969
mp 532 31340 31348
intro 31349
mp 1774 31177 31350
intro 31351
mp 1777 31321 31352
intro 31353
intro 31354
mp 1748 3969 3969
intro 31356
intro 31357
mp 1750 3969 31358
intro 31359
dne 31360
mp 1748 31355 31361
intro 31362
mp 259 3969 3969
intro 31364
intro 31365
mp 1750 3969 31366
intro 31367
dne 31368
mp 259 31363 31369
intro 31370
mp 1751 3969 3969
intro 31372
intro 31373
mp 1753 3969 31374
intro 31375
dne 31376
mp 1751 31371 31377
intro 31378
mp 1753 3969 31179
intro 31380
dne 31381
mp 257 31379 31382
intro 31383
mp 1754 31384 3969
mp 31320 3969 31385
intro 31386
gen 31387
mp 1756 31311 31388
intro 31389
dne 31390
intro 31391
intro 31392
gen 31393
mp 1783 31308 31394
intro 31395
spec 1765 1 3969
subst 257 5 0 3969 3969
mp 1764 31397 31398
mp 201 3969 31399
intro 31400
intro 31401
intro 31402
gen 31403
gen 31404
mp 1771 31396 31405
intro 31406
spec 49 1 3969
= 1 1447
refl 48
law 31410
subst 31409 48 5 3969 31411
subst 1352 48 0 31408 31412
mp 312 3969 31413
intro 31414
gen 31415
mp 1763 3969 31416
intro 31417
dne 31418
intro 31419
gen 31420
mp 1766 31407 31421
intro 31422
imp 1271 89
imp 31424 89
imp 259 31425
imp 31426 89
imp 31427 89
imp 569 31428
imp 31429 89
imp 31430 89
all 31431
imp 31432 89
spec 31431 1 3969
mp 1748 31364 3969
intro 31435
mp 1751 31177 31436
intro 31437
mp 1754 31434 31438
intro 31439
mp 31433 3969 31440
intro 31441
dne 31442
intro 31443
intro 31444
gen 31445
mp 263 23770 31446
intro 31447
mp 266 3969 31448
intro 31449
dne 31450
intro 31451
intro 31452
gen 31453
mp 1760 31423 31454
intro 31455
imp 1799 296
imp 2408 31457
spec 1743 5 3969
spec 31458 1 31459
mp 1712 31460 3969
mp 1678 31461 3969
intro 31462
gen 31463
intro 31464
gen 31465
mp 1747 31456 31466
intro 31467
imp 463 296
spec 704 5 3969
spec 31469 1 31470
= 179 17
imp 31472 89
all 31473
imp 31474 89
spec 191 5 3969
= 1784 17
imp 31477 89
all 31478
imp 31479 89
= 179 986
imp 31481 89
all 31482
imp 31483 89
= 810 24019
imp 31485 89
all 31486
imp 31487 89
imp 30969 19052
imp 31488 31489
spec 19065 494 19066
spec 31490 5 31491
spec 1739 5 3969
mp 1712 31493 3969
mp 31484 31492 31494
= 1784 494
imp 31496 89
all 31497
imp 31498 89
= 30924 986
imp 31500 89
all 31501
imp 31502 89
imp 30687 30969
imp 31503 31504
spec 30984 24243 30985
spec 31505 5 31506
= 30924 69
imp 31508 89
all 31509
imp 31510 89
imp 131 31511
imp 127 31512
spec 31025 1 31026
spec 165 5 31514
spec 31513 1 31515
mp 118 31516 3969
mp 118 31517 3969
mp 31499 31507 31518
mp 1671 3969 3969
intro 31520
intro 31521
mp 1677 3969 31522
intro 31523
dne 31524
mp 1671 31519 31525
mp 31480 31495 31526
mp 31475 31476 31527
intro 31528
mp 210 31471 31529
intro 31530
intro 31531
gen 31532
gen 31533
mp 1744 31468 31534
intro 31535
+ 355 1
= 31537 494
imp 31538 89
all 31539
imp 31540 89
= 7 355
imp 31542 89
all 31543
imp 31544 89
= 179 20194
imp 31546 89
all 31547
imp 31548 89
+ 20194 1
= 31550 5
imp 31551 89
all 31552
imp 31553 89
imp 31554 196
imp 31549 31555
s 55
spec 19719 31557 19720
spec 31556 24243 31558
= 203 31557
imp 24338 196
spec 120 203 3969
spec 31561 31557 31562
= 1 355
= 355 1
= 355 203
refl 31557
law 31567
subst 31566 55 1 24281 31568
subst 31565 203 5057 24355 31569
subst 31565 5057 241 24312 31570
subst 31564 31557 241 31571 31568
subst 24338 241 31557 31572 24356
mp 31560 31563 31573
mp 31545 31559 31574
= 31550 986
imp 31576 89
all 31577
imp 31578 89
imp 30687 31554
imp 31579 31580
+ 19589 1
= 31582 17
imp 31583 89
all 31584
imp 31585 89
= 31582 5
imp 31587 89
all 31588
imp 31589 89
imp 118 31590
imp 31586 31591
all 31592
spec 135 31557 3969
spec 31593 24243 31594
spec 31581 24243 31595
= 31550 69
imp 31597 89
all 31598
imp 31599 89
imp 118 31600
imp 344 31601
imp 1712 31602
= 31550 158
imp 31604 89
all 31605
imp 31606 89
imp 118 31607
imp 344 31608
imp 2408 31609
all 31610
all 31611
spec 1733 51 3969
spec 31612 1 31613
spec 31611 1 31614
spec 31603 1 31615
mp 253 31616 3969
spec 30885 1 30890
mp 1295 31618 30892
mp 253 31619 3969
mp 245 31617 31620
spec 102 1 3969
mp 102 31621 31622
mp 31541 31596 31623
= 24243 24243
= 494 1
imp 31626 30687
spec 120 24243 3969
spec 31627 24243 31628
refl 24243
law 31630
mp 31625 31629 31631
mp 1663 31624 31632
mp 31541 31575 31633
intro 31634
gen 31635
mp 1740 31536 31636
intro 31637
= 1723 31280
imp 31639 89
all 31640
imp 31641 89
s 3260
+ 31643 1
* 708 122
= 31644 31645
imp 31646 89
all 31647
imp 31648 89
+ 31645 1
= 31650 5
imp 31651 89
all 31652
imp 31653 89
= 31644 5
imp 31655 89
all 31656
imp 31657 89
imp 31654 31658
imp 31649 31659
s 18476
+ 31661 1
= 31662 17
imp 31663 89
all 31664
imp 31665 89
= 31662 5
imp 31667 89
all 31668
imp 31669 89
imp 118 31670
imp 31666 31671
all 31672
* 274 5
s 158
spec 135 31675 3969
spec 31673 31674 31676
spec 31660 70 31677
+ 156 51
+ 31679 1
= 31680 31280
imp 31681 89
all 31682
imp 31683 89
= 1723 31679
imp 31685 89
all 31686
imp 31687 89
+ 3260 51
= 31644 31689
imp 31690 89
all 31691
imp 31692 89
+ 31689 1
= 31694 5
imp 31695 89
all 31696
imp 31697 89
imp 31698 31658
imp 31693 31699
+ 158 51
spec 31673 31701 31676
spec 31700 31674 31702
= 31675 31701
= 1722 1
imp 31705 31658
spec 120 31675 3969
spec 31706 31701 31707
+ 51 18745
= 1 31679
= 31679 1
+ 18745 51
+ 3235 1
+ 1 3235
= 31713 31714
spec 15 18745 3969
spec 31715 51 31716
= 31679 5057
spec 25346 5 25347
refl 31701
law 31720
subst 31718 158 18745 31719 31721
subst 31711 31712 31709 31717 31722
subst 31710 31701 31709 31723 31721
s 18745
+ 3235 51
= 1 31726
= 31726 1
+ 18745 0
s 31729
+ 3235 0
s 31731
= 31732 203
add0 18745
law 31734
refl 31730
law 31736
subst 31733 31729 18745 31735 31737
addS 18745 0
law 31739
subst 31728 31730 31725 31738 31740
refl 31712
law 31742
subst 31727 31712 31725 31741 31743
= 1722 203
refl 31675
law 31746
subst 31745 158 18745 31719 31747
subst 31705 31725 31712 31744 31748
subst 31705 31712 31709 31717 31749
subst 31705 31709 31701 31724 31750
mp 31704 31708 31751
mp 31688 31703 31752
+ 156 17
+ 31754 1
= 31755 31280
imp 31756 89
all 31757
imp 31758 89
= 31680 31754
imp 31760 89
all 31761
imp 31762 89
+ 3260 122
= 31694 31764
imp 31765 89
all 31766
imp 31767 89
+ 31764 1
= 31769 5
imp 31770 89
all 31771
imp 31772 89
imp 31773 31698
imp 31768 31774
+ 18476 51
+ 31776 1
= 31777 17
imp 31778 89
all 31779
imp 31780 89
= 31777 5
imp 31782 89
all 31783
imp 31784 89
imp 118 31785
imp 31781 31786
all 31787
+ 158 5
spec 135 31701 3969
spec 31788 31789 31790
spec 31775 31674 31791
= 157 156
imp 31793 89
all 31794
imp 31795 89
+ 3260 1
= 31797 3260
imp 31798 89
all 31799
imp 31800 89
+ 3260 5
= 31694 31802
imp 31803 89
all 31804
imp 31805 89
imp 245 31806
imp 31801 31807
+ 18476 1
= 31809 18476
imp 31810 89
all 31811
imp 31812 89
+ 18476 17
+ 31814 1
+ 18476 5
= 31815 31816
imp 31817 89
all 31818
imp 31819 89
imp 118 31820
imp 31813 31821
all 31822
+ 18503 1
= 31824 122
imp 31825 89
all 31826
imp 31827 89
+ 18503 17
+ 31829 1
= 31830 145
imp 31831 89
all 31832
imp 31833 89
imp 118 31834
imp 31828 31835
all 31836
all 31837
spec 154 158 3969
spec 31838 158 31839
spec 31823 51 31840
spec 31808 5 31841
spec 102 158 3969
mp 31796 31842 31843
mp 344 31844 3969
mp 31763 31792 31845
= 31789 31674
= 31754 1
imp 31848 31773
spec 120 31789 3969
spec 31849 31674 31850
+ 5 18745
= 1 31280
= 31280 1
* 21271 5
* 23240 17
= 31856 1
+ 354 158
+ 13730 156
= 31859 1
+ 5 158
+ 17 156
= 31862 25
refl 31861
law 31864
subst 31863 158 18745 31719 31865
+ 1 156
= 31859 31867
refl 31858
law 31869
subst 31868 354 5 26289 31870
subst 31860 31861 31852 31866 31871
* 23240 1
+ 55 1089
= 31873 31874
spec 8537 122 8538
spec 31875 5 31876
subst 31857 31858 31852 31872 31877
= 31280 6474
= 706 1
spec 18857 51 18858
= 1 23353
= 23353 1
= 23359 203
add0 122
law 31885
refl 21315
law 31887
subst 31884 21314 122 31886 31888
addS 122 0
law 31890
subst 31883 21315 274 31889 31891
refl 21276
law 31893
subst 31882 21276 274 31892 31894
subst 31880 21276 21271 31881 31895
refl 31674
law 31897
subst 31879 274 21271 31896 31898
subst 31854 31855 31852 31878 31899
subst 31853 31674 31852 31900 31898
+ 18745 5
spec 31715 5 31716
= 31754 42
refl 31789
law 31905
subst 31904 158 18745 31719 31906
subst 31848 31902 31852 31903 31907
subst 31848 31852 31674 31901 31908
mp 31847 31851 31909
mp 31759 31846 31910
mp 31684 31753 31911
mp 31642 31678 31912
= 3508 137
imp 31914 89
all 31915
imp 31916 89
= 31650 1087
imp 31918 89
all 31919
imp 31920 89
imp 131 31921
imp 31917 31922
= 5655 388
imp 31924 89
all 31925
imp 31926 89
= 30729 987
imp 31928 89
all 31929
imp 31930 89
imp 118 31931
imp 31927 31932
all 31933
= 6742 122
imp 31935 89
all 31936
imp 31937 89
* 4326 17
+ 31939 1
= 31940 158
imp 31941 89
all 31942
imp 31943 89
imp 118 31944
imp 31938 31945
all 31946
all 31947
spec 167 274 3969
spec 31948 17 31949
spec 31934 5 31950
spec 31923 1 31951
mp 1721 31952 3969
mp 118 31953 3969
mp 31285 31913 31954
intro 31955
intro 31956
intro 31957
gen 31958
gen 31959
gen 31960
gen 31961
mp 1734 31638 31962
intro 31963
imp 2829 89
imp 1353 1703
imp 31965 31966
imp 1029 31967
spec 1707 5 3969
spec 31968 1 31969
mp 1052 31970 3969
mp 1712 21912 3969
mp 1994 31972 21920
intro 31973
mp 1702 31971 31974
spec 30904 1 30905
mp 196 31976 3969
mp 197 31975 31977
intro 31978
intro 31979
intro 31980
gen 31981
gen 31982
mp 1717 31964 31983
intro 31984
mp 1702 21911 3969
mp 114 3969 31986
intro 31987
intro 31988
intro 31989
intro 31990
gen 31991
gen 31992
mp 1708 31985 31993
intro 31994
= 1659 178
imp 31996 89
all 31997
imp 31998 89
+ 392 1
= 32000 1653
imp 32001 89
all 32002
imp 32003 89
imp 32004 89
imp 31999 32005
imp 32006 89
imp 32007 89
all 32008
imp 32009 89
imp 1700 32010
all 32011
= 1659 0
imp 32013 89
all 32014
imp 32015 89
= 241 1653
imp 32017 89
all 32018
imp 32019 89
imp 32020 89
imp 32016 32021
imp 32022 89
imp 32023 89
all 32024
imp 32025 89
ind 1700
spec 32024 0 3969
mp 1646 32028 3969
intro 32029
mp 32026 32027 32030
= 1659 706
imp 32032 89
all 32033
imp 32034 89
= 20600 1653
imp 32036 89
all 32037
imp 32038 89
imp 32039 89
imp 32035 32040
imp 32041 89
imp 32042 89
all 32043
imp 32044 89
imp 1799 32045
spec 1696 5 3969
spec 32046 1 32047
mp 1678 32048 3969
mp 1694 3969 32049
intro 32050
gen 32051
mp 1699 3969 32052
intro 32053
dne 32054
intro 32055
gen 32056
mp 32012 32031 32057
mp 1701 31995 32058
intro 32059
= 31216 178
imp 32061 89
all 32062
imp 32063 89
* 24250 24250
= 32000 32065
imp 32066 89
all 32067
imp 32068 89
imp 32069 89
imp 32064 32070
imp 32071 89
spec 1692 203 3969
* 392 392
= 7 32074
imp 32075 89
all 32076
imp 32077 89
imp 32078 89
imp 31229 32079
imp 32080 89
= 8 30671
imp 32082 89
all 32083
imp 32084 89
imp 32085 24396
imp 31229 32086
spec 224 24395 3969
spec 32087 6 32088
= 1684 5
imp 32090 89
all 32091
imp 32092 89
imp 32093 89
= 8 274
imp 32095 89
all 32096
imp 32097 89
imp 32094 32098
spec 1649 6 3969
spec 32099 24395 32100
mp 32005 32101 3969
mp 32064 32089 32102
mp 1675 3969 3969
intro 32104
intro 32105
mp 1677 3969 32106
intro 32107
dne 32108
mp 1675 32103 32109
spec 1666 203 3969
subst 32081 24395 6 32110 32111
mp 32072 32073 32112
intro 32113
mp 1694 3969 32114
intro 32115
spec 1692 1 3969
= 25 178
imp 32118 89
all 32119
imp 32120 89
imp 131 30687
imp 1788 32122
= 30924 17
imp 32124 89
all 32125
imp 32126 89
imp 118 30969
imp 32127 32128
all 32129
spec 135 24243 3969
spec 32130 5 32131
spec 32123 6 32132
mp 1671 32133 31525
spec 112 5 3969
mp 32121 32134 32135
mp 31999 3969 32136
mp 32004 32137 3969
intro 32138
mp 32007 32117 32139
intro 32140
mp 1694 3969 32141
intro 32142
mp 32005 32116 32143
intro 32144
dne 32145
intro 32146
gen 32147
gen 32148
mp 1697 32060 32149
intro 32150
spec 102 24243 3969
mp 1663 3969 32152
spec 1657 1 3969
mp 1657 32153 32154
intro 32155
gen 32156
mp 1667 32151 32157
intro 32158
s 24243
+ 32160 1317
= 32161 24395
spec 1655 1317 3969
+ 1651 24740
= 32164 1
= 1 1653
subst 32166 24395 24256 24468 24465
+ 51 24243
+ 32168 1317
+ 51 494
+ 32170 24740
= 32171 1
+ 24243 1317
+ 51 32173
+ 494 24740
+ 51 32175
= 32176 241
= 32175 1
+ 24243 1
+ 1 32179
+ 494 5
+ 5 32181
= 32182 8
= 1659 24279
spec 15 24243 3969
spec 32184 1 32185
refl 32180
law 32187
subst 32183 32179 24254 32186 32188
+ 494 8
+ 5 1659
= 32190 32191
+ 986 8
+ 5 1784
= 32193 32194
all 32195
spec 34 24243 3969
spec 32196 1 32197
spec 32192 1 32198
subst 32178 32180 24255 32189 32199
refl 32174
law 32201
subst 32177 32173 24255 32200 32202
+ 32170 1
+ 51 1659
= 32204 32205
spec 4835 24243 4836
spec 32206 1317 32207
subst 32172 32174 24256 32203 32208
+ 1 24740
= 32164 32210
= 1651 1
+ 24243 51
spec 32184 51 32185
+ 494 51
= 1 32215
= 32215 1
+ 24243 0
s 32218
+ 494 0
s 32220
= 32221 203
add0 24243
law 32223
refl 32219
law 32225
subst 32222 32218 24243 32224 32226
addS 24243 0
law 32228
subst 32217 32219 32160 32227 32229
refl 32213
law 32231
subst 32216 32213 32160 32230 32232
subst 32212 32213 32168 32214 32233
refl 32161
law 32235
subst 32211 32160 32168 32234 32236
subst 32165 32169 24256 32209 32237
subst 32165 24256 24395 32167 32238
mp 32162 32163 32239
intro 32240
gen 32241
mp 1658 32159 32242
intro 32243
imp 214 89
spec 704 1 3969
spec 703 5 32246
mp 32245 32247 3969
mp 196 3969 32248
intro 32249
dne 32250
intro 32251
gen 32252
gen 32253
mp 1650 32244 32254
intro 32255
+ 1633 0
= 32257 0
spec 1636 0 3969
= 32257 1
= 32257 13148
mul0 0
law 32262
refl 32257
law 32264
subst 32261 1633 0 32263 32265
subst 32260 23838 0 23843 32266
mp 32258 32259 32267
intro 32268
mp 1638 3969 32269
= 4991 1639
spec 1641 0 3969
= 4991 1
= 1 1639
refl 1639
law 32275
subst 32274 1639 51 8501 32276
subst 32273 51 1639 32277 4995
mp 32271 32272 32278
intro 32279
mp 1643 32270 32280
intro 32281
mp 1646 32256 32282
intro 32283
spec 1626 1 3969
mp 1618 32285 3969
subst 257 5 248 3969 3969
mp 1325 32286 32287
intro 32288
intro 32289
intro 32290
gen 32291
gen 32292
mp 1632 32284 32293
intro 32294
mp 1618 30509 3969
mp 1325 25107 3969
mp 1321 32296 32297
intro 32298
intro 32299
gen 32300
mp 1627 32295 32301
intro 32302
imp 1973 89
all 32304
spec 352 1 3969
spec 351 248 32306
= 17 1614
imp 32308 89
all 32309
imp 32310 89
= 122 1614
imp 32312 89
all 32313
imp 32314 89
= 17 1600
spec 32313 5 3969
= 1 29227
= 29227 2427
subst 260 1 51 25212 4708
subst 32319 51 1 32320 29258
subst 29228 1962 17 29301 32321
subst 32318 1600 17 32322 29258
mp 32316 32317 32323
intro 32324
mp 32315 3969 32325
intro 32326
gen 32327
mp 18019 18024 32328
intro 32329
dne 32330
mp 32311 3969 32331
intro 32332
gen 32333
mp 32305 32307 32334
intro 32335
dne 32336
intro 32337
mp 1619 3969 32338
subst 1271 5 1614 3969 4686
spec 1612 1 3969
subst 1590 1614 5 32340 32341
mp 2309 3969 32342
intro 32343
gen 32344
mp 1617 3969 32345
intro 32346
dne 32347
intro 32348
mp 1620 32339 32349
intro 32350
gen 32351
mp 1624 32303 32352
intro 32353
imp 1611 1605
imp 1605 1611
imp 32356 89
imp 32355 32357
spec 1330 1614 3969
mp 32355 3969 3969
intro 32360
intro 32361
mp 32358 32359 32362
intro 32363
dne 32364
mp 1611 32365 3969
mp 1605 29204 32366
intro 32367
gen 32368
mp 1613 32354 32369
intro 32370
= 1300 29227
imp 32372 89
spec 1603 5 3969
spec 32373 1 32374
mp 1601 32375 3969
mp 89 3969 32376
intro 32377
gen 32378
mp 1603 3969 32379
intro 32380
dne 32381
intro 32382
gen 32383
mp 1607 32371 32384
intro 32385
s 29227
+ 32387 1
= 32388 29227
imp 32389 89
all 32390
imp 32391 89
spec 191 1600 3969
+ 29227 1
= 32394 29227
imp 32395 89
all 32396
imp 32397 89
+ 26686 51
s 32399
+ 32400 1
= 32401 32399
imp 32402 89
all 32403
imp 32404 89
+ 32399 1
= 32406 5
imp 32407 89
all 32408
imp 32409 89
= 32401 5
imp 32411 89
all 32412
imp 32413 89
imp 32410 32414
imp 32405 32415
+ 22166 51
s 32417
+ 32418 1
= 32419 17
imp 32420 89
all 32421
imp 32422 89
= 32419 5
imp 32424 89
all 32425
imp 32426 89
imp 118 32427
imp 32423 32428
all 32429
s 1600
spec 135 32431 3969
spec 32430 1600 32432
spec 32416 1600 32433
* 248 178
+ 32435 1
= 32436 29227
imp 32437 89
all 32438
imp 32439 89
= 32388 32435
imp 32441 89
all 32442
imp 32443 89
* 248 274
= 32401 32445
imp 32446 89
all 32447
imp 32448 89
+ 32445 1
= 32450 5
imp 32451 89
all 32452
imp 32453 89
imp 32454 32414
imp 32449 32455
* 248 6
spec 32430 32457 32432
spec 32456 1600 32458
= 32431 32457
= 32387 1
imp 32461 32414
spec 120 32431 3969
spec 32462 32457 32463
= 1 32435
= 32435 1
* 4798 4831
* 4798 2506
= 32468 1
+ 4831 4831
+ 2506 2506
= 32471 1
+ 2506 1
= 32473 26472
spec 4835 5 4836
spec 32474 4831 32475
subst 32472 27130 27107 27135 32476
+ 24404 24404
* 51 2506
+ 32479 32479
= 32480 1
+ 4831 24404
+ 2506 32479
= 32483 32473
= 32479 1
+ 1639 13730
= 32486 1
+ 51 13730
= 32488 241
refl 24436
law 32490
subst 32489 354 5 26289 32491
= 32486 26293
refl 24433
law 32494
subst 32493 1639 51 8501 32495
subst 32487 24436 4831 32492 32496
spec 8513 5 8519
subst 32485 24433 4831 32497 32498
refl 32482
law 32500
subst 32484 24404 4831 32499 32501
+ 1 32479
= 32480 32503
refl 32478
law 32505
subst 32504 24404 4831 32499 32506
subst 32481 32482 32470 32502 32507
spec 8533 4831 8539
subst 32469 32478 32470 32508 32509
subst 32469 32470 27107 32477 32510
* 4798 6
* 4798 178
= 32513 8531
= 178 1
= 1 21274
= 21274 1
= 21313 203
add0 5
law 32519
refl 24343
law 32521
subst 32518 24342 5 32520 32522
addS 5 0
law 32524
subst 32517 24343 6 32523 32525
refl 2275
law 32527
subst 32516 2275 6 32526 32528
subst 32515 2275 4831 26537 32529
refl 32512
law 32531
subst 32514 6 4831 32530 32532
* 1 178
= 32435 32534
refl 32457
law 32536
subst 32535 248 4798 5004 32537
subst 32466 32512 32467 32533 32538
subst 32466 32467 27107 32511 32539
subst 32465 32457 27107 32540 32537
+ 26522 51
+ 26721 51
= 32543 1
+ 51 26525
+ 51 26433
= 32546 241
refl 32545
law 32548
subst 32547 26525 26522 26543 32549
+ 26721 1
+ 51 26128
= 32551 32552
spec 4835 24740 4836
spec 32553 51 32554
subst 32544 32545 27107 32550 32555
s 26522
= 1 32543
+ 26522 0
s 32559
+ 26721 0
s 32561
= 32562 203
add0 26522
law 32564
refl 32560
law 32566
subst 32563 32559 26522 32565 32567
addS 26522 0
law 32569
subst 32544 32560 32557 32568 32570
refl 32542
law 32572
subst 32558 32542 32557 32571 32573
= 32387 203
refl 32431
law 32576
subst 32575 1600 26522 29260 32577
subst 32461 32557 32542 32574 32578
subst 32461 32542 27107 32556 32579
subst 32461 27107 32457 32541 32580
mp 32460 32464 32581
mp 32444 32459 32582
= 1962 29227
imp 32584 89
all 32585
imp 32586 89
= 32436 1599
imp 32588 89
all 32589
imp 32590 89
= 32450 2426
imp 32592 89
all 32593
imp 32594 89
= 2427 5
imp 32596 89
all 32597
imp 32598 89
imp 32599 32454
imp 32595 32600
* 248 706
+ 32602 1
= 32603 17
imp 32604 89
all 32605
imp 32606 89
= 32603 5
imp 32608 89
all 32609
imp 32610 89
imp 118 32611
imp 32607 32612
all 32613
spec 135 32457 3969
spec 32614 1300 32615
spec 32601 1600 32616
= 32450 1599
imp 32618 89
all 32619
imp 32620 89
imp 19052 32621
imp 1837 32622
= 2427 1599
imp 32624 89
all 32625
imp 32626 89
imp 118 32627
imp 1837 32628
all 32629
= 2427 158
imp 32631 89
all 32632
imp 32633 89
imp 118 32634
imp 2408 32635
all 32636
all 32637
spec 167 248 3969
spec 32638 248 32639
spec 32630 6 32640
spec 32623 1 32641
spec 102 248 3969
mp 1837 32642 32643
mp 196 32644 32248
mp 32591 32617 32645
imp 26831 32599
spec 120 1300 3969
spec 32647 1600 32648
mp 1601 32649 3969
mp 32587 32646 32650
mp 32440 32583 32651
mp 32392 32434 32652
spec 102 1600 3969
mp 32398 32653 32654
mp 32392 32393 32655
mp 89 3969 32656
intro 32657
s 2426
+ 32659 1
= 32660 2426
imp 32661 89
all 32662
imp 32663 89
spec 191 1599 3969
= 2427 2426
imp 32666 89
all 32667
imp 32668 89
s 26686
+ 32670 1
= 32671 26686
imp 32672 89
all 32673
imp 32674 89
= 26687 5
imp 32676 89
all 32677
imp 32678 89
= 32671 5
imp 32680 89
all 32681
imp 32682 89
imp 32679 32683
imp 32675 32684
s 22166
+ 32686 1
= 32687 17
imp 32688 89
all 32689
imp 32690 89
= 32687 5
imp 32692 89
all 32693
imp 32694 89
imp 118 32695
imp 32691 32696
all 32697
s 1599
spec 135 32699 3969
spec 32698 1599 32700
spec 32685 1599 32701
= 1962 2426
imp 32703 89
all 32704
imp 32705 89
= 32660 1599
imp 32707 89
all 32708
imp 32709 89
= 32671 2426
imp 32711 89
all 32712
imp 32713 89
imp 32599 32683
imp 32714 32715
spec 32698 1300 32700
spec 32716 1599 32717
= 32699 1300
= 32659 1
imp 32720 32683
spec 120 32699 3969
spec 32721 1300 32722
= 1 1599
subst 32724 1300 1600 3969 26848
subst 32318 1600 26522 29260 29258
= 32659 203
refl 32699
law 32728
subst 32727 1599 24740 29256 32729
subst 32720 29208 26525 29245 32730
subst 32720 26525 26522 26543 32731
subst 32720 26522 1600 32726 32732
subst 32720 1600 1300 32725 32733
mp 32719 32723 32734
mp 32710 32718 32735
spec 32630 1 32640
spec 32629 5 32737
mp 1837 32738 32643
mp 214 32739 3969
mp 32706 32736 32740
mp 32664 32702 32741
spec 102 1599 3969
mp 32669 32742 32743
mp 32664 32665 32744
mp 89 3969 32745
intro 32746
mp 32245 32658 32747
intro 32748
dne 32749
intro 32750
gen 32751
gen 32752
mp 1604 32386 32753
intro 32754
imp 3441 1313
spec 1315 5 3969
spec 32756 1 32757
mp 1312 32758 3969
imp 201 25136
imp 25136 201
imp 32761 89
imp 32760 32762
imp 201 29698
imp 29698 201
imp 32765 89
imp 32764 32766
imp 32767 89
imp 3441 32768
= 70 137
imp 32770 89
all 32771
imp 32772 89
imp 201 32773
imp 32773 201
imp 32775 89
imp 32774 32776
imp 32777 89
imp 1574 32778
all 32779
spec 1552 5 3969
spec 32780 248 32781
spec 32769 1 32782
mp 1312 32783 3969
mp 32760 3969 3969
intro 32785
intro 32786
mp 32763 32784 32787
intro 32788
dne 32789
mp 201 32790 3969
mp 25136 25161 32791
mp 2232 3969 32792
intro 32793
mp 202 32759 32794
intro 32795
gen 32796
intro 32797
mp 1593 3969 32798
spec 272 0 3969
mp 29522 29523 32800
imp 3441 201
all 32802
imp 2232 32803
imp 32803 2232
imp 32805 89
imp 32804 32806
spec 1588 5 3969
mp 32804 3969 3969
intro 32809
intro 32810
mp 32807 32808 32811
intro 32812
dne 32813
mp 2232 32814 3969
spec 32802 1 32815
mp 1312 32816 3969
subst 260 1 0 32817 4708
subst 20385 1 51 18110 32818
mp 29518 32801 32819
mp 89 3969 32820
intro 32821
gen 32822
mp 18099 18101 32823
intro 32824
dne 32825
intro 32826
intro 32827
mp 1594 32799 32828
intro 32829
gen 32830
mp 1598 32755 32831
intro 32832
+ 122 69
= 32834 1237
imp 32835 89
all 32836
imp 32837 89
imp 32838 89
all 32839
imp 32840 89
imp 1284 201
all 32842
imp 245 32843
imp 32841 32844
spec 1580 1 3969
spec 1579 0 32846
spec 32845 248 32847
mp 24694 32848 25179
mp 1295 32849 26077
intro 32850
mp 1584 3969 32851
spec 32802 1 3969
mp 1312 32853 3969
subst 18108 1 0 32854 18127
mp 25115 3969 32855
intro 32856
gen 32857
mp 18099 18101 32858
intro 32859
dne 32860
mp 24694 25108 32861
mp 1325 25107 32862
intro 32863
mp 1585 32852 32864
intro 32865
gen 32866
mp 1589 32833 32867
intro 32868
imp 321 114
imp 3466 32870
imp 1073 32871
all 32872
spec 1435 5 3969
spec 32873 1 32874
spec 1433 17 32875
+ 388 158
= 32877 1377
imp 32878 89
all 32879
imp 32880 89
imp 32881 89
all 32882
imp 32883 89
+ 657 1089
= 1088 32885
imp 32886 89
all 32887
imp 32888 89
imp 32889 89
all 32890
imp 32891 89
+ 657 1087
= 32893 1090
imp 32894 89
all 32895
imp 32896 89
imp 32897 89
all 32898
imp 32899 89
imp 32900 1097
imp 32892 32901
= 18727 3252
imp 32903 89
all 32904
imp 32905 89
imp 32906 89
all 32907
imp 32908 89
imp 3259 32909
imp 30205 32910
all 32911
all 32912
spec 1085 5 3969
spec 32913 1 32914
spec 1083 122 32915
spec 32902 17 32916
imp 311 2489
= 1254 388
imp 32919 89
all 32920
imp 32921 89
imp 32922 89
imp 296 32923
imp 32924 89
imp 317 32925
imp 32926 89
imp 32918 32927
imp 32928 89
= 1098 32885
imp 32930 89
all 32931
imp 32932 89
imp 32933 89
all 32934
imp 32935 89
imp 32929 32936
imp 312 3277
= 1273 657
imp 32939 89
all 32940
imp 32941 89
imp 32942 89
imp 532 32943
imp 32944 89
imp 344 32945
imp 32946 89
imp 32938 32947
imp 32948 89
+ 664 433
= 1040 32950
imp 32951 89
all 32952
imp 32953 89
imp 32954 89
all 32955
imp 32956 89
imp 32949 32957
all 32958
spec 1387 122 3969
spec 32959 5 32960
spec 32937 1 32961
mp 1574 32962 3969
mp 18120 32917 32963
mp 32884 32964 3969
mp 1384 32876 32965
mp 1571 3969 3969
intro 32967
intro 32968
mp 1573 3969 32969
intro 32970
dne 32971
= 241 274
imp 32973 89
all 32974
imp 32975 89
= 241 706
imp 32977 89
all 32978
imp 32979 89
imp 19062 245
imp 32980 32981
spec 30888 178 30889
spec 32982 5 32983
= 2 122
imp 32985 89
all 32986
imp 32987 89
imp 107 272
spec 185 0 3969
spec 32989 17 32990
spec 107 17 3969
mp 32988 32991 32992
mp 32976 32984 32993
mp 19716 32994 3969
mp 344 32972 32995
mp 1569 32996 31158
intro 32997
dne 32998
mp 532 32966 32999
mp 19716 33000 3969
intro 33001
gen 33002
intro 33003
intro 33004
gen 33005
gen 33006
gen 33007
mp 1581 32869 33008
intro 33009
+ 137 158
= 33011 1041
imp 33012 89
all 33013
imp 33014 89
imp 33015 89
all 33016
imp 33017 89
= 1098 2416
imp 33019 89
all 33020
imp 33021 89
imp 33022 89
all 33023
imp 33024 89
imp 33025 1029
spec 1054 5 3969
spec 33026 17 33027
= 2415 1090
imp 33029 89
all 33030
imp 33031 89
imp 33032 89
all 33033
imp 33034 89
= 2299 1057
imp 33036 89
all 33037
imp 33038 89
imp 33039 89
all 33040
imp 33041 89
imp 1073 33042
all 33043
spec 1109 5 3969
spec 33044 1 33045
spec 1107 17 33046
+ 388 1089
= 1098 33048
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
all 33053
imp 33054 89
imp 1265 33055
spec 18084 5 18085
spec 33056 1 33057
mp 1284 33058 3969
mp 1384 33047 33059
subst 33035 1 0 3969 33060
mp 33018 33028 33061
intro 33062
mp 1545 3969 33063
= 1254 0
imp 33065 89
all 33066
imp 33067 89
imp 33068 89
imp 296 33069
imp 33070 89
imp 317 33071
imp 33072 89
imp 3978 33073
imp 33074 89
imp 33075 89
all 33076
imp 1537 89
all 33078
imp 33079 89
spec 1288 0 3969
spec 33080 5 33081
imp 6294 201
+ 1089 5
= 33084 0
imp 33085 89
all 33086
imp 33087 89
imp 33088 89
imp 321 33089
imp 33090 89
imp 513 33091
imp 33092 89
imp 33083 33093
imp 33094 89
imp 33095 201
spec 1539 17 3969
spec 33096 1 33097
mp 33075 33098 3969
imp 2423 114
imp 114 2423
imp 33101 89
imp 33100 33102
= 17 137
imp 6294 33104
+ 1089 122
= 33106 388
imp 33107 89
all 33108
imp 33109 89
imp 33110 89
imp 19048 33111
imp 33112 89
imp 513 33113
imp 33114 89
imp 33105 33115
imp 33116 89
imp 2504 1352
imp 1352 2504
imp 33119 89
imp 33118 33120
imp 33121 89
imp 33095 33122
imp 33117 33123
imp 1464 8366
= 1471 657
imp 33126 89
all 33127
imp 33128 89
imp 33129 89
imp 656 33130
imp 33131 89
imp 1470 33132
imp 33133 89
imp 33125 33134
imp 33135 89
= 1484 0
imp 33137 89
all 33138
imp 33139 89
imp 33140 89
imp 1345 33141
imp 33142 89
imp 1470 33143
imp 33144 89
imp 7764 33145
imp 33146 89
+ 664 1142
+ 0 1144
= 33148 33149
imp 33150 89
all 33151
imp 33152 89
imp 33153 89
all 33154
imp 33155 89
imp 33156 114
imp 114 33156
imp 33158 89
imp 33157 33159
imp 33160 89
imp 33147 33161
imp 33136 33162
all 33163
imp 20804 8222
= 241 657
imp 33166 89
all 33167
imp 33168 89
+ 1144 17
= 33170 664
imp 33171 89
all 33172
imp 33173 89
imp 33174 89
imp 828 33175
imp 33176 89
imp 33169 33177
imp 33178 89
imp 33165 33179
imp 33180 89
imp 20804 1271
= 7 657
imp 33183 89
all 33184
imp 33185 89
+ 1144 5
= 33187 122
imp 33188 89
all 33189
imp 33190 89
imp 33191 89
imp 33186 33192
imp 33193 89
imp 33169 33194
imp 33195 89
imp 33182 33196
imp 33197 89
+ 835 1159
= 33199 20784
imp 33200 89
all 33201
imp 33202 89
imp 33203 89
all 33204
imp 33205 89
imp 33206 114
imp 114 33206
imp 33208 89
imp 33207 33209
imp 33210 89
imp 33198 33211
imp 33181 33212
all 33213
all 33214
imp 22981 1465
= 241 664
imp 33217 89
all 33218
imp 33219 89
+ 1161 17
= 33221 137
imp 33222 89
all 33223
imp 33224 89
imp 33225 89
imp 2142 33226
imp 33227 89
imp 33220 33228
imp 33229 89
imp 33216 33230
imp 33231 89
imp 22981 1271
+ 1161 5
= 33234 122
imp 33235 89
all 33236
imp 33237 89
imp 33238 89
imp 2950 33239
imp 33240 89
imp 33220 33241
imp 33242 89
imp 33233 33243
imp 33244 89
= 18640 20763
imp 33246 89
all 33247
imp 33248 89
imp 33249 89
all 33250
imp 33251 89
imp 33252 114
imp 114 33252
imp 33254 89
imp 33253 33255
imp 33256 89
imp 33245 33257
imp 33232 33258
all 33259
all 33260
all 33261
spec 1506 17 3969
spec 33262 122 33263
spec 33215 0 33264
spec 33164 5 33265
spec 33124 1 33266
mp 1520 33267 3969
mp 33075 33268 3969
mp 33100 3969 3969
intro 33270
intro 33271
mp 33103 33269 33272
intro 33273
dne 33274
= 433 137
imp 33276 89
all 33277
imp 33278 89
= 2299 2497
imp 33280 89
all 33281
imp 33282 89
imp 33283 89
all 33284
imp 33285 89
imp 3992 33286
spec 1112 17 3969
spec 33287 122 33288
mp 33279 33289 3969
mp 2423 33275 33290
subst 1352 1 0 33099 33291
mp 312 3969 33292
intro 33293
gen 33294
mp 33077 33082 33295
intro 33296
dne 33297
intro 33298
mp 1546 33064 33299
intro 33300
intro 33301
gen 33302
gen 33303
gen 33304
mp 1553 33010 33305
intro 33306
= 0 0
imp 312 33308
+ 70 0
= 33310 0
imp 33311 89
all 33312
imp 33313 89
imp 33314 89
imp 344 33315
imp 33316 89
imp 344 33317
imp 33318 89
imp 33309 33319
imp 33320 89
= 1509 0
imp 33322 89
all 33323
imp 33324 89
imp 33325 89
imp 885 33326
imp 33327 89
imp 317 33328
imp 33329 89
imp 313 33330
imp 33331 89
imp 33075 114
imp 33332 33333
+ 1089 17
= 33335 0
imp 33336 89
all 33337
imp 33338 89
imp 33339 89
imp 3466 33340
imp 33341 89
imp 513 33342
imp 33343 89
imp 6295 33344
imp 33345 89
imp 33095 114
imp 33346 33347
all 33348
all 33334
all 33350
spec 1525 0 3969
spec 33351 5 33352
spec 33349 1 33353
spec 33334 0 33354
mp 1537 33355 3969
intro 20402
mp 33309 3969 33357
mp 344 3969 3969
* 5 0
+ 33360 0
= 33361 0
spec 33312 0 3969
+ 24235 0
= 33364 1
= 33364 13148
mul0 5
law 33367
refl 33361
law 33369
subst 33366 33360 0 33368 33370
subst 33365 23838 0 23843 33371
mp 33362 33363 33372
intro 33373
mp 33314 33359 33374
intro 33375
intro 33376
mp 33318 33358 33377
intro 33378
mp 33321 33356 33379
intro 33380
gen 33381
gen 33382
mp 1540 33307 33383
intro 33384
imp 19048 1511
imp 33386 89
= 33335 388
imp 33388 89
all 33389
imp 33390 89
imp 33391 89
imp 3466 33392
imp 33393 89
= 122 17
imp 1335 33389
imp 33396 89
imp 33395 89
imp 114 33398
= 707 388
imp 33400 89
all 33401
imp 33402 89
+ 1087 122
= 33404 388
imp 33405 89
imp 33403 33406
imp 33407 89
= 3508 657
imp 33409 89
all 33410
imp 33411 89
+ 18575 137
= 33413 657
imp 33414 89
imp 33412 33415
imp 33416 89
+ 987 1
= 33418 657
imp 33419 89
imp 33186 33420
imp 33421 89
imp 20516 89
imp 37 33423
imp 33424 89
imp 33422 33425
imp 33417 33426
= 5655 664
imp 33428 89
all 33429
imp 33430 89
+ 17980 388
= 33432 664
imp 33433 89
imp 33431 33434
imp 33435 89
+ 1142 1
= 33437 664
imp 33438 89
imp 2950 33439
imp 33440 89
imp 19778 89
imp 1351 33442
imp 33443 89
imp 33441 33444
imp 33436 33445
all 33446
* 664 137
+ 33448 17
= 33449 835
imp 33450 89
imp 25661 33451
imp 33452 89
+ 1159 1
= 33454 835
imp 33455 89
imp 17485 33456
imp 33457 89
imp 26097 1353
imp 33459 89
imp 33458 33460
imp 33453 33461
all 33462
all 33463
= 810 868
imp 33465 89
all 33466
imp 33467 89
* 835 122
+ 33469 17
= 33470 868
imp 33471 89
imp 33468 33472
imp 33473 89
+ 2357 1
= 33475 868
imp 33476 89
imp 5169 33477
imp 33478 89
imp 33479 1355
imp 33474 33480
all 33481
all 33482
all 33483
= 1337 2951
imp 33485 89
imp 1335 33486
imp 33487 89
= 1346 2951
imp 33489 89
imp 1345 33490
imp 33491 89
imp 33492 1355
imp 33488 33493
all 33494
all 33495
all 33496
all 33497
spec 1362 388 3969
spec 33498 137 33499
spec 33484 5 33500
spec 33464 122 33501
spec 33447 1 33502
spec 33427 17 33503
mp 33408 33504 3969
mp 33397 33505 3969
mp 33395 3969 3969
intro 33507
intro 33508
mp 33399 33506 33509
intro 33510
dne 33511
intro 33512
mp 1335 3969 3969
mp 33388 33514 3969
intro 33515
mp 33397 33513 33516
mp 33395 3969 33517
intro 33518
gen 33519
mp 33390 3969 33520
intro 33521
dne 33522
intro 33523
mp 33391 3969 3969
intro 33525
intro 33526
mp 33393 3969 33527
intro 33528
dne 33529
mp 33391 33524 33530
intro 33531
mp 3466 3969 3969
intro 33533
intro 33534
mp 33393 3969 33535
intro 33536
dne 33537
mp 3466 33532 33538
intro 33539
imp 6294 27632
imp 513 33394
imp 33542 89
imp 33541 33543
mp 33542 3969 3969
intro 33545
intro 33546
mp 33544 3969 33547
intro 33548
dne 33549
mp 6294 3969 23653
intro 33551
mp 23638 23645 33552
mp 513 33550 33553
mp 33394 33540 33554
intro 33555
mp 19048 3969 3969
mp 1510 33557 3969
intro 33558
mp 33387 33556 33559
mp 37 3969 33560
intro 33561
gen 33562
mp 1512 3969 33563
intro 33564
dne 33565
intro 33566
mp 1513 3969 3969
intro 33568
intro 33569
mp 1515 3969 33570
intro 33571
dne 33572
mp 1513 33567 33573
intro 33574
mp 885 3969 3969
intro 33576
intro 33577
mp 1515 3969 33578
intro 33579
dne 33580
mp 885 33575 33581
intro 33582
mp 1517 3969 3969
intro 33584
intro 33585
mp 1519 3969 33586
intro 33587
dne 33588
imp 30882 89
spec 20388 17 20389
mp 32988 33591 32992
subst 201 0 17 3969 20402
mp 311 3969 33593
intro 33594
mp 33590 33592 33595
mp 317 33589 33596
mp 1516 33583 33597
mp 114 3969 33598
intro 33599
mp 1253 3969 3969
intro 33601
intro 33602
mp 1264 3969 33603
intro 33604
dne 33605
mp 311 33606 3969
subst 260 1 122 33607 4708
mp 1508 3969 3969
intro 33609
intro 33610
mp 1519 3969 33611
intro 33612
dne 33613
mp 311 33614 3969
subst 1352 122 1 33608 33615
mp 114 3969 33616
intro 33617
mp 3979 33600 33618
intro 33619
dne 33620
intro 33621
intro 33622
gen 33623
gen 33624
gen 33625
gen 33626
mp 1526 33385 33627
intro 33628
= 18622 2349
imp 33630 89
all 33631
imp 33632 89
imp 33633 89
all 33634
imp 33635 89
imp 33186 1352
imp 20546 33637
imp 33636 33638
imp 2950 114
imp 2142 33640
imp 18520 33641
all 33642
spec 1435 137 3969
spec 33643 5 33644
spec 33639 1 33645
= 1143 3252
imp 33647 89
all 33648
imp 33649 89
imp 33650 89
all 33651
imp 33652 89
= 18622 1162
imp 33654 89
all 33655
imp 33656 89
imp 33657 89
all 33658
imp 33659 89
= 18566 2349
imp 33661 89
all 33662
imp 33663 89
imp 33664 89
all 33665
imp 33666 89
imp 33667 33636
imp 33660 33668
= 18640 18513
imp 33670 89
all 33671
imp 33672 89
imp 33673 89
all 33674
imp 33675 89
imp 18520 33676
imp 18647 33677
all 33678
spec 18561 5 18562
spec 33679 122 33680
spec 33669 1 33681
imp 20804 2489
= 33187 388
imp 33684 89
all 33685
imp 33686 89
imp 33687 89
imp 33186 33688
imp 33689 89
imp 33169 33690
imp 33691 89
imp 33683 33692
imp 33693 89
imp 33694 24078
spec 32959 137 32960
spec 33695 5 33696
mp 1482 33697 3969
mp 23948 33682 33698
imp 23491 33667
imp 18573 33700
= 18585 18513
imp 33702 89
all 33703
imp 33704 89
imp 33705 89
all 33706
imp 33707 89
imp 18520 33708
imp 18592 33709
all 33710
spec 18561 122 18562
spec 33711 17 33712
spec 33701 1 33713
mp 1152 33714 3969
= 21826 1145
imp 33716 89
all 33717
imp 33718 89
imp 33719 89
all 33720
imp 33721 89
all 23535
spec 1109 137 3969
spec 33723 1 33724
spec 21843 17 33725
imp 20804 1252
= 33187 137
imp 33728 89
all 33729
imp 33730 89
imp 33731 89
imp 33186 33732
imp 33733 89
imp 33169 33734
imp 33735 89
imp 33727 33736
imp 33737 89
imp 33738 23527
spec 18084 137 18085
spec 33739 1 33740
mp 1495 33741 3969
mp 33722 33726 33742
mp 32909 33715 33743
mp 33653 33699 33744
mp 3259 33646 33745
mp 1479 3969 3969
intro 33747
intro 33748
mp 1481 3969 33749
intro 33750
dne 33751
= 0 137
imp 33753 89
= 2 388
imp 33755 89
all 33756
imp 33757 89
spec 20388 137 20389
spec 107 137 3969
mp 33758 33759 33760
subst 201 0 137 3969 20402
mp 1464 3969 33762
intro 33763
mp 33754 33761 33764
mp 1470 33752 33765
mp 656 3969 3969
intro 33767
intro 33768
mp 1477 33766 33769
intro 33770
dne 33771
mp 656 33746 33772
mp 1492 3969 3969
intro 33774
intro 33775
mp 1494 3969 33776
intro 33777
dne 33778
mp 1470 33779 33765
mp 1345 3969 3969
intro 33781
intro 33782
mp 1490 33780 33783
intro 33784
dne 33785
mp 1345 33773 33786
mp 114 3969 33787
intro 33788
mp 1483 3969 3969
intro 33790
intro 33791
mp 1494 3969 33792
intro 33793
dne 33794
mp 1464 33795 3969
subst 260 1 17 33796 4708
+ 388 1447
+ 137 48
= 33798 33799
imp 33800 89
all 33801
imp 33802 89
imp 33803 89
all 33804
imp 33805 89
imp 33806 33395
imp 33395 33806
imp 33808 89
imp 33807 33809
+ 657 1447
= 33811 1449
imp 33812 89
all 33813
imp 33814 89
imp 33815 89
all 33816
imp 33817 89
imp 33818 20516
imp 20516 33818
imp 33820 89
imp 33819 33821
imp 33822 89
spec 1462 122 3969
spec 33823 17 33824
mp 33807 3969 3969
intro 33826
intro 33827
mp 33810 33825 33828
intro 33829
dne 33830
+ 657 69
+ 388 70
= 33832 33833
imp 33834 89
all 33835
imp 33836 89
imp 33837 89
all 33838
imp 33839 89
subst 33840 137 0 3969 3969
mp 33806 33831 33841
subst 20516 17 1 33797 33842
mp 1466 3969 3969
intro 33844
intro 33845
mp 1481 3969 33846
intro 33847
dne 33848
mp 1464 33849 3969
subst 1352 122 1 33843 33850
mp 114 3969 33851
intro 33852
mp 7765 33789 33853
intro 33854
dne 33855
intro 33856
mp 1496 3969 33857
= 3251 1145
imp 33859 89
all 33860
imp 33861 89
imp 33862 89
all 33863
imp 33864 89
= 1143 3996
imp 33866 89
all 33867
imp 33868 89
imp 33869 89
all 33870
imp 33871 89
= 18566 20784
imp 33873 89
all 33874
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 33636 33667
imp 33879 33880
spec 33711 5 33712
spec 33881 17 33882
= 21835 20784
imp 33884 89
all 33885
imp 33886 89
imp 33887 89
all 33888
imp 33889 89
imp 33636 33890
spec 33723 5 33724
spec 33891 122 33892
mp 23948 33893 33698
mp 33872 33883 33894
subst 1271 5 1 3969 4686
subst 23527 1 5 33896 33742
mp 33865 33895 33897
intro 33898
mp 1497 33858 33899
intro 33900
intro 33901
intro 33902
gen 33903
gen 33904
gen 33905
gen 33906
gen 33907
mp 1507 33629 33908
intro 33909
* 0 17
+ 137 33911
= 33912 1
= 1448 1
= 1448 123
refl 1449
law 33916
subst 33915 48 0 31408 33917
subst 33914 21312 17 21318 33918
subst 33913 1449 17 33919 3969
= 1 33912
= 33912 138
spec 49 5 3969
refl 1448
law 33924
subst 33922 1447 0 33923 33925
subst 33913 21314 122 31886 33926
subst 33921 1448 122 33927 33925
subst 20516 1448 17 33920 33928
mp 33395 3969 33929
intro 33930
gen 33931
mp 1452 3969 33932
intro 33933
dne 33934
mp 37 3969 33935
intro 33936
gen 33937
mp 1455 3969 33938
intro 33939
dne 33940
intro 33941
mp 1457 3969 33942
+ 137 1447
= 33944 1449
imp 33945 89
all 33946
imp 33947 89
imp 33948 89
all 33949
imp 33950 89
+ 17 1447
= 33952 1449
imp 33953 89
all 33954
imp 33955 89
imp 33956 89
all 33957
imp 33958 89
spec 1445 0 3969
spec 33959 5 33960
subst 33951 5 1 3969 33961
intro 33962
mp 1458 33943 33963
intro 33964
gen 33965
gen 33966
mp 1463 33910 33967
intro 33968
+ 5 24235
+ 5 70
= 33970 33971
imp 33972 89
all 33973
imp 33974 89
spec 1442 0 3969
+ 1 33360
= 33977 33977
spec 33973 0 3969
refl 33977
law 33980
mp 33978 33979 33981
intro 33982
mp 33975 33976 33983
intro 33984
gen 33985
gen 33986
mp 1446 33969 33987
intro 33988
imp 459 1352
imp 131 33990
spec 224 5 3969
spec 33991 1 33992
+ 5 137
= 810 33994
imp 33995 89
all 33996
imp 33997 89
imp 33998 131
imp 1080 33999
+ 5 388
= 179 34001
imp 34002 89
all 34003
imp 34004 89
imp 34005 118
imp 3259 34006
all 34007
spec 1429 17 3969
spec 34008 5 34009
spec 34000 1 34010
mp 1097 34011 3969
= 123 1421
imp 34013 89
all 34014
imp 34015 89
spec 19054 42 19067
mp 885 34017 3969
spec 34014 1 3969
spec 21279 1 21280
mp 26535 34019 34020
intro 34021
mp 34016 34018 34022
mp 1425 34012 34023
mp 118 33993 34024
= 7 1222
imp 34026 89
all 34027
imp 34028 89
= 179 33994
imp 34030 89
all 34031
imp 34032 89
imp 34033 118
imp 1073 34034
spec 34008 1 34009
spec 34035 5 34036
imp 1080 2316
= 21826 3996
imp 34039 89
all 34040
imp 34041 89
imp 34042 89
all 34043
imp 34044 89
imp 3259 34045
all 34046
spec 1109 17 3969
spec 34047 5 34048
spec 34038 1 34049
mp 1097 34050 3969
mp 1106 34037 34051
= 123 1222
imp 34053 89
all 34054
imp 34055 89
imp 780 196
imp 3466 34057
+ 5 17
spec 19719 17 19720
spec 34058 34059 34060
mp 296 34061 3969
= 18 34059
spec 34054 5 3969
spec 21279 5 21280
mp 34063 34064 34065
intro 34066
mp 34056 34062 34067
mp 34029 34052 34068
mp 214 34025 34069
intro 34070
intro 34071
intro 34072
gen 34073
gen 34074
gen 34075
mp 1436 33989 34076
intro 34077
+ 1421 1
= 34079 17
imp 34080 89
all 34081
imp 34082 89
= 810 1220
imp 34084 89
all 34085
imp 34086 89
+ 1220 1
= 34088 5
imp 34089 89
all 34090
imp 34091 89
imp 34092 19052
imp 34087 34093
spec 19065 42 19066
spec 34094 5 34095
mp 1425 34096 3969
imp 196 34092
imp 1073 34098
+ 21061 1
= 34100 5
imp 34101 89
all 34102
imp 34103 89
imp 196 34104
imp 3259 34105
all 34106
spec 1419 17 3969
spec 34107 1 34108
spec 34099 5 34109
mp 1106 34110 34051
mp 210 31471 3969
mp 532 34111 34112
mp 34083 34097 34113
mp 31475 31476 34114
intro 34115
dne 34116
intro 34117
intro 34118
gen 34119
gen 34120
gen 34121
mp 1430 34078 34122
intro 34123
imp 19052 131
imp 19044 34125
= 138 17
imp 34127 89
all 34128
imp 34129 89
imp 118 780
imp 34130 34131
all 34132
spec 135 5 3969
spec 34133 6 34134
spec 34126 1 34135
mp 32121 34136 32135
mp 196 34137 3969
= 24883 17
imp 34139 89
all 34140
imp 34141 89
= 169 17
imp 34143 89
all 34144
imp 34145 89
= 24883 145
imp 34147 89
all 34148
imp 34149 89
+ 137 388
+ 34151 1
= 34152 143
imp 34153 89
all 34154
imp 34155 89
= 144 5
imp 34157 89
all 34158
imp 34159 89
= 34152 5
imp 34161 89
all 34162
imp 34163 89
imp 34160 34164
imp 34156 34165
+ 388 657
+ 34167 1
= 34168 17
imp 34169 89
all 34170
imp 34171 89
= 34168 5
imp 34173 89
all 34174
imp 34175 89
imp 118 34176
imp 34172 34177
all 34178
spec 135 1222 3969
spec 34179 25 34180
spec 34166 5 34181
= 18928 5
imp 34183 89
all 34184
imp 34185 89
= 34152 24886
imp 34187 89
all 34188
imp 34189 89
imp 34186 34190
imp 31102 34191
+ 24592 1
= 34193 624
imp 34194 89
all 34195
imp 34196 89
imp 118 34197
imp 31112 34198
all 34199
+ 657 17
+ 34201 1
= 34202 145
imp 34203 89
all 34204
imp 34205 89
imp 118 34206
imp 20542 34207
all 34208
all 34209
spec 154 17 3969
spec 34210 17 34211
spec 34200 122 34212
spec 34192 1 34213
mp 31098 34214 31133
imp 202 34186
imp 6309 34216
spec 1248 122 3969
spec 34217 1 34218
+ 143 989
= 1056 34220
imp 34221 89
all 34222
imp 34223 89
imp 34224 89
all 34225
imp 34226 89
imp 34227 3992
imp 3992 34227
imp 34229 89
imp 34228 34230
+ 24592 1144
= 1143 34232
imp 34233 89
all 34234
imp 34235 89
imp 34236 89
all 34237
imp 34238 89
imp 34239 6309
imp 6309 34239
imp 34241 89
imp 34240 34242
imp 34243 89
+ 1394 1161
= 2348 34245
imp 34246 89
all 34247
imp 34248 89
imp 34249 89
all 34250
imp 34251 89
imp 34252 7778
imp 7778 34252
imp 34254 89
imp 34253 34255
imp 34256 89
all 34257
spec 1409 122 3969
spec 34258 17 34259
spec 34244 1 34260
mp 34228 3969 3969
intro 34262
intro 34263
mp 34231 34261 34264
intro 34265
dne 34266
= 1 145
refl 25
law 34269
subst 34268 25 5 3969 34270
subst 33653 5 25 34271 3969
mp 34227 34267 34272
mp 3992 34219 34273
mp 202 34274 3969
mp 780 34215 34275
mp 34150 34182 34276
= 145 1
imp 34278 34160
spec 120 25 3969
spec 34279 5 34280
mp 115 34281 3969
mp 34146 34277 34282
intro 34283
imp 20220 89
imp 19062 34285
spec 199 17 3969
spec 34286 5 34287
mp 19716 34288 3969
= 21314 1
= 21314 123
refl 21312
law 34292
subst 34291 0 1 20396 34293
subst 34290 25 5 3969 34294
= 1 21314
subst 34296 21312 17 21318 34293
subst 20220 21312 5 34295 34297
mp 37 34289 34298
intro 34299
mp 202 34284 34300
mp 34142 3969 34301
intro 34302
gen 34303
mp 117 34138 34304
intro 34305
dne 34306
intro 34307
intro 34308
gen 34309
gen 34310
gen 34311
mp 1420 34124 34312
intro 34313
imp 33286 3992
spec 1054 17 3969
spec 34315 1 34316
+ 1394 1087
+ 21314 1089
= 34318 34319
imp 34320 89
all 34321
imp 34322 89
imp 34323 89
all 34324
imp 34325 89
+ 1222 987
+ 21312 989
= 34327 34328
imp 34329 89
all 34330
imp 34331 89
imp 34332 89
all 34333
imp 34334 89
= 1065 2497
imp 34336 89
all 34337
imp 34338 89
imp 34339 89
all 34340
imp 34341 89
imp 34335 34342
+ 1220 1142
+ 1222 1144
= 34344 34345
imp 34346 89
all 34347
imp 34348 89
imp 34349 89
all 34350
imp 34351 89
imp 34352 30205
all 34353
+ 1220 1159
+ 1222 1161
= 34355 34356
imp 34357 89
all 34358
imp 34359 89
imp 34360 89
all 34361
imp 34362 89
imp 34363 18629
all 34364
all 34365
spec 1234 17 3969
spec 34366 1 34367
spec 34354 0 34368
spec 34343 5 34369
+ 24632 987
= 34371 1066
imp 34372 89
all 34373
imp 34374 89
imp 34375 89
all 34376
imp 34377 89
= 1 21312
refl 24342
law 34380
subst 34379 24342 5 32520 34381
refl 8
law 34383
spec 34038 8 34049
mp 1402 34385 3969
subst 2316 8 8 34384 34386
subst 34378 5 24342 34382 34387
mp 34326 34370 34388
mp 33025 34317 34389
intro 34390
mp 1403 3969 34391
= 34318 1099
imp 34393 89
all 34394
imp 34395 89
imp 34396 89
all 34397
imp 34398 89
+ 24632 989
= 2299 34400
imp 34401 89
all 34402
imp 34403 89
imp 34404 89
all 34405
imp 34406 89
imp 34378 34407
spec 34047 8 34048
spec 34408 5 34409
+ 23358 989
= 2299 34411
imp 34412 89
all 34413
imp 34414 89
imp 34415 89
all 34416
imp 34417 89
imp 34342 34335
imp 30205 34352
all 34420
imp 18629 34363
all 34422
all 34423
spec 1392 17 3969
spec 34424 1 34425
spec 34421 0 34426
spec 34419 5 34427
spec 33287 1 33288
mp 1029 34429 3969
mp 33025 34428 34430
subst 34418 8 8 34384 34431
subst 34378 24342 5 32520 34432
mp 34399 34410 34433
intro 34434
mp 1404 34392 34435
intro 34436
gen 34437
gen 34438
gen 34439
mp 1410 34314 34440
intro 34441
+ 24971 1142
+ 24862 1144
= 34443 34444
imp 34445 89
all 34446
imp 34447 89
imp 34448 89
all 34449
imp 34450 89
+ 137 657
+ 34452 1159
+ 34151 1161
= 34453 34454
imp 34455 89
all 34456
imp 34457 89
imp 34458 89
all 34459
imp 34460 89
= 24994 34444
imp 34462 89
all 34463
imp 34464 89
spec 34459 5 3969
spec 34463 1 3969
= 24994 1
= 1 24895
= 24895 1
subst 34470 24861 24857 24894 24899
subst 34469 1223 24857 34471 24898
subst 25059 24857 1223 34472 25064
subst 25070 1056 1057 3969 25072
subst 25056 25038 1223 34473 34474
= 1 25055
subst 34476 25037 24942 25074 25072
subst 34468 24970 24942 24993 24998
subst 34468 24942 25037 34477 34478
subst 34468 25037 1223 34475 34479
mp 1224 34467 34480
intro 34481
mp 34465 34466 34482
intro 34483
mp 34461 3969 34484
intro 34485
gen 34486
mp 1060 3969 34487
intro 34488
dne 34489
mp 34451 3969 34490
intro 34491
gen 34492
mp 1063 3969 34493
intro 34494
dne 34495
intro 34496
gen 34497
gen 34498
gen 34499
gen 34500
mp 1393 34442 34501
intro 34502
+ 158 1
= 34504 137
imp 34505 89
imp 321 34506
imp 34507 89
imp 34508 89
all 34509
imp 34510 89
imp 317 34511
imp 34512 89
imp 3978 34513
imp 34514 89
imp 34515 89
all 34516
spec 21968 5 21969
= 1088 33048
imp 34519 89
all 34520
imp 34521 89
imp 34522 89
all 34523
imp 34524 89
spec 34523 1 3969
+ 122 24235
= 33971 34527
spec 1379 0 3969
= 1040 1
+ 158 17
= 34531 1
+ 137 24228
= 1 34533
= 34533 1
= 34533 138
mul0 17
law 34537
refl 34527
law 34539
subst 34536 24235 0 34538 34540
subst 34535 21314 122 31886 34541
subst 34534 34527 122 34542 34540
= 157 388
imp 34544 89
imp 1345 34545
imp 34546 89
imp 34547 89
all 34548
imp 34549 89
imp 513 34550
imp 34551 89
imp 6295 34552
imp 34553 89
imp 6294 2489
= 33084 388
imp 34556 89
all 34557
imp 34558 89
imp 34559 89
imp 321 34560
imp 34561 89
imp 513 34562
imp 34563 89
imp 34555 34564
imp 34565 89
imp 34566 34505
imp 34554 34567
imp 1464 312
= 31017 657
imp 34570 89
imp 33186 34571
imp 34572 89
imp 34573 89
all 34574
imp 34575 89
imp 1470 34576
imp 34577 89
imp 34569 34578
imp 34579 89
imp 1464 3277
= 1484 657
imp 34582 89
all 34583
imp 34584 89
imp 34585 89
imp 1345 34586
imp 34587 89
imp 1470 34588
imp 34589 89
imp 34581 34590
imp 34591 89
imp 34592 1347
imp 34580 34593
all 34594
spec 26676 17 26677
spec 34595 1 34596
spec 34568 5 34597
mp 34515 34598 3969
mp 1520 34599 3969
subst 34532 122 34527 34543 34600
+ 6474 5
= 1 34531
= 34531 42
refl 1273
law 34605
subst 34604 70 6474 18791 34606
subst 34603 1273 34602 34607 34606
+ 5 6474
spec 26535 6474 26536
= 1040 25
refl 33971
law 34612
subst 34611 70 6474 18791 34613
subst 34530 34609 34602 34610 34614
subst 34530 34602 1273 34608 34615
subst 34530 1273 34527 34601 34616
mp 34528 34529 34617
intro 34618
mp 1381 34526 34619
intro 34620
mp 34525 3969 34621
intro 34622
gen 34623
mp 34517 34518 34624
intro 34625
dne 34626
intro 34627
gen 34628
gen 34629
gen 34630
mp 1388 34503 34631
intro 34632
= 30961 388
imp 34634 89
imp 1345 34635
imp 34636 89
imp 34637 89
all 34638
imp 34639 89
imp 513 34640
imp 34641 89
imp 20429 34642
imp 34643 89
imp 34566 327
imp 34644 34645
imp 513 34646
imp 34592 1350
imp 34580 34648
imp 1470 34649
all 34650
imp 26672 89
imp 296 34652
imp 34653 89
imp 8405 34654
imp 26671 34655
imp 317 34656
all 34657
all 34658
spec 1369 122 3969
spec 34659 17 34660
spec 34651 5 34661
spec 34647 1 34662
mp 317 34663 33596
mp 334 34664 3969
mp 1265 34665 3969
mp 298 3969 3969
intro 34667
intro 34668
mp 300 34666 34669
intro 34670
dne 34671
mp 298 3969 34672
intro 34673
= 594 1
spec 3 1 3969
= 594 13
= 322 6474
refl 69
law 34679
subst 34678 17 0 3969 34680
subst 31041 1447 0 33923 34681
refl 297
law 34683
subst 34677 69 0 34682 34684
subst 34675 2 1 34676 34685
subst 34675 1 122 33607 34686
mp 298 3969 34687
intro 34688
mp 3979 34674 34689
intro 34690
dne 34691
intro 34692
intro 34693
gen 34694
gen 34695
gen 34696
gen 34697
mp 1376 34633 34698
intro 34699
mp 331 3969 3969
intro 34701
intro 34702
mp 333 3969 34703
intro 34704
dne 34705
mp 317 34706 3969
= 594 137
imp 34708 89
imp 3466 34709
imp 34710 89
+ 3376 1
= 34712 657
imp 34713 89
imp 33186 34714
imp 34715 89
imp 30903 89
imp 20220 34717
+ 1336 5
= 34719 388
imp 34720 89
imp 656 34721
imp 34722 89
+ 3376 17
= 34724 657
imp 34725 89
imp 20546 34726
imp 34727 89
imp 33422 33460
imp 34728 34729
+ 6428 122
= 34731 664
imp 34732 89
imp 20550 34733
imp 34734 89
= 388 5
imp 34736 34285
imp 34737 89
imp 33441 34738
imp 34735 34739
all 34740
+ 6455 17
= 34742 835
imp 34743 89
imp 25661 34744
imp 34745 89
= 657 5
imp 34747 1353
imp 34748 89
imp 33458 34749
imp 34746 34750
all 34751
all 34752
spec 33484 122 33500
spec 34753 5 34754
spec 34741 1 34755
spec 34730 17 34756
mp 34723 34757 3969
mp 33397 34758 3969
mp 30903 3969 3969
intro 34760
intro 34761
mp 34718 34759 34762
intro 34763
dne 34764
subst 34716 5 17 34765 3969
intro 34766
mp 33397 34767 33516
mp 1341 3969 34768
intro 34769
gen 34770
mp 33390 3969 34771
intro 34772
dne 34773
intro 34774
mp 33391 34775 33530
intro 34776
mp 3466 34777 33538
intro 34778
mp 513 33550 3969
mp 33394 34779 34780
intro 34781
mp 324 3969 3969
intro 34783
intro 34784
mp 326 3969 34785
intro 34786
dne 34787
mp 324 34782 34788
intro 34789
mp 321 3969 3969
intro 34791
intro 34792
mp 326 3969 34793
intro 34794
dne 34795
mp 321 34790 34796
intro 34797
mp 327 34798 3969
mp 34711 3969 34799
intro 34800
gen 34801
mp 329 34707 34802
intro 34803
dne 34804
intro 34805
intro 34806
intro 34807
gen 34808
gen 34809
gen 34810
gen 34811
mp 1370 34700 34812
intro 34813
imp 24115 89
all 34815
spec 246 137 3969
spec 32982 137 32983
mp 32976 34818 32993
intro 33514
intro 34820
mp 1340 3969 34821
intro 34822
dne 34823
mp 1335 34819 34824
mp 1470 34817 34825
= 137 17
imp 1351 89
imp 34827 34828
imp 34829 89
= 707 6
imp 34831 89
all 34832
imp 34833 89
* 203 137
+ 34835 122
= 34836 657
imp 34837 89
imp 34834 34838
imp 34839 89
* 203 17
+ 34841 5
= 34842 657
imp 34843 89
imp 183 34844
imp 34845 89
= 123 388
imp 34847 89
all 34848
imp 34849 89
= 20538 5
imp 34851 89
all 34852
imp 34853 89
= 8 657
imp 34855 89
all 34856
imp 34857 89
imp 34858 19778
imp 34854 34859
spec 224 137 3969
spec 34860 17 34861
* 6 122
+ 34863 17
= 34864 664
+ 58 137
= 34866 664
imp 34867 517
imp 34865 34868
imp 30812 34869
= 707 274
imp 34871 89
all 34872
imp 34873 89
* 178 5
+ 34875 122
= 34876 835
* 178 1
+ 34878 388
= 34879 835
imp 34880 214
imp 34877 34881
imp 34874 34882
all 34883
= 3508 706
imp 34885 89
all 34886
imp 34887 89
+ 31674 137
= 34889 868
= 732 868
imp 34891 214
imp 34890 34892
imp 34888 34893
all 34894
all 34895
= 714 2951
= 717 2951
imp 34898 214
imp 34897 34899
imp 712 34900
all 34901
all 34902
all 34903
= 714 2958
= 717 2958
imp 34906 214
imp 34905 34907
imp 712 34908
all 34909
all 34910
all 34911
all 34912
spec 726 657 3969
spec 34913 1 34914
spec 34904 5 34915
spec 34896 122 34916
spec 34884 17 34917
spec 34870 137 34918
mp 183 34919 3969
mp 34843 34920 3969
mp 34837 34921 3969
mp 31016 34862 34922
= 3508 178
imp 34924 89
all 34925
imp 34926 89
* 6 388
+ 34928 137
= 34929 664
+ 58 17
= 34931 664
imp 34932 34858
imp 34930 34933
imp 34927 34934
= 5655 274
imp 34936 89
all 34937
imp 34938 89
+ 34875 388
= 34940 835
+ 34878 122
= 34942 835
imp 34943 214
imp 34941 34944
imp 34939 34945
all 34946
= 6742 706
imp 34948 89
all 34949
imp 34950 89
+ 31674 657
= 34952 868
imp 34953 34892
imp 34951 34954
all 34955
all 34956
spec 34904 122 34915
spec 34957 5 34958
spec 34947 137 34959
spec 34935 17 34960
mp 34834 34961 3969
mp 34837 34962 3969
mp 34843 34963 3969
mp 34850 34923 34964
mp 34827 3969 34965
+ 34835 5
= 34836 34967
= 18856 42
imp 34969 34827
= 18929 13
imp 34971 34736
all 34972
spec 46 122 3969
spec 34973 5 34974
spec 34970 34835 34975
= 34929 1
= 34864 34931
subst 3277 137 17 34965 20752
refl 34842
law 34980
subst 34978 17 137 34979 34981
= 1 34864
subst 34983 34842 657 3969 34981
subst 22136 34842 34967 34982 34984
subst 34977 657 34967 34985 3969
mp 34968 34976 34986
mp 1351 34966 34987
intro 34988
intro 34989
mp 34843 3969 3969
intro 34991
intro 34992
mp 34845 3969 34993
intro 34994
dne 34995
mp 34843 34990 34996
intro 34997
mp 183 3969 3969
intro 34999
intro 35000
mp 34845 3969 35001
intro 35002
dne 35003
mp 183 34998 35004
intro 35005
+ 2189 17
= 35007 664
imp 35008 89
imp 19052 35009
imp 35010 89
subst 35011 388 203 3969 3969
mp 34846 35006 35012
intro 35013
mp 34837 3969 3969
intro 35015
intro 35016
mp 34839 3969 35017
intro 35018
dne 35019
mp 34837 35014 35020
intro 35021
mp 34834 3969 3969
intro 35023
intro 35024
mp 34839 3969 35025
intro 35026
dne 35027
mp 34834 35022 35028
intro 35029
+ 18758 137
= 35031 664
imp 35032 89
imp 20564 35033
imp 35034 89
subst 35035 388 203 3969 3969
mp 34840 35030 35036
mp 34830 3969 35037
intro 35038
gen 35039
mp 34816 34826 35040
intro 35041
dne 35042
intro 35043
intro 35044
gen 35045
gen 35046
gen 35047
gen 35048
gen 35049
gen 35050
mp 1363 34814 35051
intro 35052
spec 25134 1 3969
subst 1271 5 1317 3969 4686
subst 26831 1317 5 35055 26850
mp 1322 35054 35056
intro 35057
mp 25136 3969 35058
intro 35059
gen 35060
mp 1320 3969 35061
intro 35062
dne 35063
intro 35064
mp 1326 3969 35065
spec 2230 1 3969
subst 32724 1300 5 3969 26848
subst 1352 1300 1317 26850 35068
mp 1318 35067 35069
intro 35070
mp 2232 3969 35071
intro 35072
gen 35073
mp 1324 3969 35074
intro 35075
dne 35076
intro 35077
mp 1327 35066 35078
intro 35079
gen 35080
mp 1331 35053 35081
intro 35082
mp 1309 3969 3969
intro 35084
intro 35085
mp 1311 3969 35086
intro 35087
dne 35088
spec 272 51 3969
mp 1295 35089 35090
mp 1299 3969 3969
intro 35092
intro 35093
mp 1307 35091 35094
intro 35095
dne 35096
mp 1299 29473 35097
mp 29471 29472 35098
mp 201 3969 20403
intro 35100
mp 20386 20392 35101
mp 245 35099 35102
intro 35103
intro 35104
gen 35105
gen 35106
mp 1316 35083 35107
intro 35108
imp 26042 89
all 35110
imp 35111 89
imp 245 35112
spec 309 5 3969
spec 35113 1 35114
mp 245 35115 35102
imp 1265 89
all 35117
imp 35118 89
imp 34566 89
all 35120
imp 35121 89
spec 35120 1 3969
imp 327 34566
imp 1350 34592
all 35125
imp 34654 8405
all 35127
all 35128
spec 1269 122 3969
spec 35129 17 35130
spec 35126 5 35131
spec 35124 1 35132
mp 301 35133 3969
mp 1265 35123 35134
intro 35135
mp 35122 3969 35136
intro 35137
gen 35138
mp 303 3969 35139
intro 35140
dne 35141
mp 35119 3969 35142
intro 35143
gen 35144
mp 306 35116 35145
intro 35146
dne 35147
mp 1287 3969 35148
intro 35149
= 5 5
imp 201 35151
+ 59 17
= 35153 17
imp 35154 89
all 35155
imp 35156 89
imp 35157 89
imp 196 35158
imp 35159 89
imp 245 35160
imp 35161 89
imp 35152 35162
imp 35163 89
spec 1285 5 3969
intro 4686
mp 35152 3969 35166
spec 26071 1 26072
mp 245 35168 3969
mp 20385 35169 20396
intro 35170
dne 35171
intro 35172
mp 35161 35167 35173
intro 35174
mp 35164 35165 35175
intro 35176
mp 1287 3969 35177
intro 35178
mp 202 35150 35179
intro 35180
dne 35181
gen 35182
gen 35183
mp 1289 35109 35184
intro 35185
= 241 178
imp 35187 89
all 35188
imp 35189 89
imp 196 245
imp 35190 35191
spec 30888 203 30889
spec 35192 17 35193
spec 32989 1 32990
mp 107 35195 20391
mp 272 35194 35196
mp 296 3969 3969
intro 35198
intro 35199
mp 300 3969 35200
intro 35201
dne 35202
mp 296 35197 35203
mp 317 30883 35204
mp 30882 35205 20634
intro 35206
dne 35207
intro 35208
mp 1253 3969 35209
mp 296 3969 35203
spec 1256 5 3969
mp 300 3969 34669
intro 35213
dne 35214
mp 298 35212 35215
intro 35216
mp 1258 35211 35217
intro 35218
intro 35219
mp 1262 35210 35220
intro 35221
intro 35222
gen 35223
gen 35224
gen 35225
gen 35226
mp 1270 35186 35227
intro 35228
spec 8298 1 8299
mp 253 35230 23775
mp 1873 35231 30909
intro 35232
intro 35233
gen 35234
mp 1251 35229 35235
intro 35236
= 34504 17
imp 35238 89
all 35239
imp 35240 89
= 123 158
imp 35242 89
all 35243
imp 35244 89
= 138 156
imp 35246 89
all 35247
imp 35248 89
= 157 5
imp 35250 89
all 35251
imp 35252 89
imp 35253 780
imp 35249 35254
= 18928 17
imp 35256 89
all 35257
imp 35258 89
imp 118 34186
imp 35259 35260
all 35261
spec 135 17 3969
spec 35262 70 35263
spec 35255 5 35264
= 138 1087
imp 35266 89
all 35267
imp 35268 89
imp 245 35269
spec 454 17 3969
spec 35270 1 35271
mp 245 35272 35102
mp 35245 35265 35273
= 158 1
imp 35275 35253
spec 120 70 3969
spec 35276 5 35277
mp 1049 35278 3969
mp 35241 35274 35279
intro 35280
= 158 433
refl 70
law 35283
subst 35282 1 0 3969 35284
subst 35275 24235 0 34538 35285
subst 17673 70 5 3969 35284
subst 1352 70 0 35286 35287
mp 312 3969 35288
intro 35289
mp 202 35281 35290
mp 127 3969 35291
intro 35292
gen 35293
mp 1051 3969 35294
intro 35295
dne 35296
intro 35297
intro 35298
gen 35299
gen 35300
mp 1249 35237 35301
intro 35302
+ 5 33360
+ 0 59
= 35304 35305
imp 35306 89
all 35307
imp 35308 89
spec 1242 0 3969
+ 1 5063
+ 0 52
= 35311 35312
spec 35307 51 3969
= 35304 1
+ 0 24413
= 1 35316
= 35316 1
= 35316 2
refl 35312
law 35320
subst 35319 52 1 24416 35321
subst 35318 2 1 34676 35322
subst 35317 35312 1 35323 35321
= 35304 8
mul0 1
law 35326
refl 35311
law 35328
subst 35325 5063 0 35327 35329
subst 35315 13148 1 24346 35330
subst 35315 1 35312 35324 35331
mp 35313 35314 35332
intro 35333
mp 35309 35310 35334
intro 35335
gen 35336
mp 1245 35303 35337
intro 35338
subst 34470 24857 25038 25065 34471
subst 34468 1223 25038 35340 3969
= 1 24994
subst 35342 1221 24942 34478 24997
subst 25056 24942 1221 35343 25074
subst 25056 1221 25038 35341 35344
mp 25039 25054 35345
mp 1058 25036 35346
intro 35347
mp 25034 25035 35348
intro 35349
mp 18573 3969 35350
intro 35351
gen 35352
mp 1226 3969 35353
intro 35354
dne 35355
mp 1152 3969 35356
intro 35357
gen 35358
mp 1229 3969 35359
intro 35360
dne 35361
intro 35362
gen 35363
gen 35364
gen 35365
gen 35366
mp 1235 35339 35367
intro 35368
mp 1208 3969 3969
intro 35370
intro 35371
mp 1210 3969 35372
intro 35373
dne 35374
mp 1190 35375 3969
mp 1204 3969 3969
intro 35377
intro 35378
mp 1206 35376 35379
intro 35380
dne 35381
mp 1203 35382 3969
subst 260 1 248 35383 4708
mp 1181 3969 3969
intro 35385
intro 35386
mp 1183 3969 35387
intro 35388
dne 35389
mp 1158 35390 3969
mp 1177 3969 3969
intro 35392
intro 35393
mp 1179 35391 35394
intro 35395
dne 35396
mp 1175 35397 3969
subst 1352 248 1 35384 35398
intro 35399
imp 1172 1201
imp 1201 1172
imp 35402 89
imp 35401 35403
imp 2370 7791
imp 7791 2370
imp 35406 89
imp 35405 35407
imp 35408 89
imp 33667 35409
imp 20494 20680
imp 20680 20494
imp 35412 89
imp 35411 35413
imp 35414 89
imp 18520 35415
all 35416
spec 1140 137 3969
spec 35417 122 35418
spec 35410 17 35419
mp 1152 35420 3969
mp 35402 3969 3969
intro 35422
intro 35423
mp 35404 35421 35424
intro 35425
dne 35426
mp 1201 35427 3969
mp 1172 3969 35428
intro 35429
mp 1203 35400 35430
mp 114 3969 35431
intro 35432
mp 1202 3969 3969
intro 35434
intro 35435
mp 1206 35376 35436
intro 35437
dne 35438
mp 1201 35439 3969
subst 260 1 51 35440 4708
mp 1174 3969 3969
intro 35442
intro 35443
mp 1179 35391 35444
intro 35445
dne 35446
mp 1172 35447 3969
subst 1352 51 1 35441 35448
intro 35449
mp 35401 3969 3969
intro 35451
intro 35452
mp 35404 35421 35453
intro 35454
dne 35455
mp 1172 35456 3969
mp 1201 35450 35457
mp 114 3969 35458
intro 35459
mp 1175 35433 35460
intro 35461
dne 35462
intro 35463
imp 1156 1188
imp 1188 1156
imp 35466 89
imp 35465 35467
= 1144 388
imp 35469 89
all 35470
imp 35471 89
imp 35472 7778
imp 7778 35472
imp 35474 89
imp 35473 35475
imp 35476 89
imp 33667 35477
imp 20480 20626
imp 20626 20480
imp 35480 89
imp 35479 35481
imp 35482 89
imp 18520 35483
all 35484
spec 1121 137 3969
spec 35485 122 35486
spec 35478 17 35487
mp 1152 35488 3969
mp 35466 3969 3969
intro 35490
intro 35491
mp 35468 35489 35492
intro 35493
dne 35494
mp 1188 35495 3969
mp 1156 3969 35496
intro 35497
mp 1190 35464 35498
mp 114 3969 35499
intro 35500
mp 1189 3969 3969
intro 35502
intro 35503
mp 1210 3969 35504
intro 35505
dne 35506
mp 1188 35507 3969
subst 260 1 0 35508 4708
mp 1157 3969 3969
intro 35510
intro 35511
mp 1183 3969 35512
intro 35513
dne 35514
mp 1156 35515 3969
subst 1352 0 1 35509 35516
intro 35517
mp 35465 3969 3969
intro 35519
intro 35520
mp 35468 35489 35521
intro 35522
dne 35523
mp 1156 35524 3969
mp 1188 35518 35525
mp 114 3969 35526
intro 35527
mp 1158 35501 35528
intro 35529
dne 35530
intro 35531
intro 35532
intro 35533
gen 35534
gen 35535
gen 35536
gen 35537
gen 35538
mp 1219 35369 35539
intro 35540
spec 21610 1 3969
+ 24019 1142
= 35543 23941
imp 35544 89
all 35545
imp 35546 89
imp 35547 89
all 35548
imp 35549 89
= 35543 3252
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
all 35555
imp 35556 89
imp 33653 35557
imp 35550 35558
+ 30972 1159
= 35560 6312
imp 35561 89
all 35562
imp 35563 89
imp 35564 89
all 35565
imp 35566 89
= 35560 2349
imp 35568 89
all 35569
imp 35570 89
imp 35571 89
all 35572
imp 35573 89
imp 2356 35574
imp 35567 35575
all 35576
all 23736
all 35578
spec 1085 122 3969
spec 35579 24243 35580
spec 35577 17 35581
spec 35559 5 35582
mp 997 35583 3969
mp 1064 35584 3969
mp 1129 35542 35585
intro 35586
mp 21612 3969 35587
intro 35588
gen 35589
mp 999 3969 35590
intro 35591
dne 35592
intro 35593
mp 1133 3969 35594
= 3995 23941
imp 35596 89
all 35597
imp 35598 89
imp 35599 89
all 35600
imp 35601 89
imp 35602 89
all 35603
imp 35604 89
spec 35603 1 3969
= 1065 990
imp 35607 89
all 35608
imp 35609 89
imp 35610 89
all 35611
imp 35612 89
= 35543 1145
imp 35614 89
all 35615
imp 35616 89
imp 35617 89
all 35618
imp 35619 89
imp 32909 35557
imp 35620 35621
spec 35577 5 35581
spec 35622 17 35623
mp 1129 35624 3969
imp 33653 24029
spec 21844 17 21845
spec 35626 5 35627
mp 1064 35628 3969
mp 35613 35625 35629
mp 997 35606 35630
intro 35631
mp 35605 3969 35632
intro 35633
gen 35634
mp 1131 3969 35635
intro 35636
dne 35637
intro 35638
mp 1134 35595 35639
intro 35640
intro 35641
gen 35642
gen 35643
gen 35644
mp 1141 35541 35645
intro 35646
= 1088 2416
imp 35648 89
all 35649
imp 35650 89
imp 35651 89
all 35652
imp 35653 89
imp 1080 1073
imp 35613 35655
imp 2356 33636
imp 18629 35657
all 35658
all 35659
spec 1085 17 3969
spec 35660 1 35661
spec 32912 5 35662
spec 35656 0 35663
mp 1106 35664 34051
spec 33287 5 33288
mp 437 35666 3969
mp 35654 35665 35667
mp 33025 34317 35668
intro 35669
mp 1114 3969 35670
spec 34315 5 34316
imp 3259 33653
imp 33872 35673
all 35674
spec 35660 5 35661
spec 35675 1 35676
spec 1082 0 35677
spec 34047 1 34048
spec 33043 5 35679
mp 1106 35680 34051
mp 1097 35678 35681
mp 33025 35682 34430
mp 35654 35672 35683
intro 35684
mp 1115 35671 35685
intro 35686
intro 35687
gen 35688
gen 35689
gen 35690
mp 1122 35647 35691
intro 35692
+ 17 24228
= 35694 1041
imp 35695 89
all 35696
imp 35697 89
spec 35652 0 3969
= 33970 1237
spec 35696 1 3969
= 35694 1
= 1 3532
= 3532 1
+ 0 6474
spec 3 6474 3969
= 3532 2
refl 1237
law 35708
subst 35707 70 6474 18791 35709
subst 35704 35705 6474 35706 35710
subst 35703 1237 6474 35711 35709
subst 35275 6474 1237 35712 18791
subst 1352 70 1237 35713 35287
= 35694 25
refl 33970
law 35716
subst 35715 24235 0 34538 35717
subst 35702 24342 5 32520 35718
subst 35702 5 1237 35714 35719
mp 35700 35701 35720
intro 35721
mp 35698 35699 35722
intro 35723
mp 35654 3969 35724
intro 35725
gen 35726
mp 1051 3969 35727
intro 35728
dne 35729
intro 35730
gen 35731
gen 35732
mp 1113 35693 35733
intro 35734
= 18727 23941
imp 35736 89
all 35737
imp 35738 89
imp 35739 89
all 35740
imp 35741 89
spec 35740 1 3969
= 1090 1088
spec 35608 5 3969
+ 137 18575
= 1 35746
refl 1088
law 35748
subst 35747 1088 1090 3969 35749
mp 35744 35745 35750
intro 35751
mp 35610 35743 35752
intro 35753
mp 35742 3969 35754
intro 35755
gen 35756
mp 1093 3969 35757
intro 35758
dne 35759
mp 35613 3969 35760
intro 35761
gen 35762
mp 1096 3969 35763
intro 35764
dne 35765
intro 35766
gen 35767
gen 35768
gen 35769
mp 1110 35735 35770
intro 35771
= 18585 20454
imp 35773 89
all 35774
imp 35775 89
imp 35776 89
all 35777
imp 35778 89
+ 835 18531
= 35780 20730
imp 35781 89
all 35782
imp 35783 89
imp 35784 89
all 35785
imp 35786 89
* 835 143
+ 664 35788
= 35789 20454
imp 35790 89
all 35791
imp 35792 89
spec 35785 145 3969
* 664 145
+ 657 35795
* 664 25
+ 137 35797
= 35796 35798
spec 35791 25 3969
= 35789 1
+ 25046 1159
* 835 137
+ 664 35803
* 835 17
+ 35804 35805
= 35806 1
+ 388 6522
+ 35808 1159
+ 657 33469
+ 35810 35805
= 35811 1
+ 21651 6522
+ 657 35805
+ 35814 33469
= 35815 1
+ 20784 6522
+ 18640 33469
= 35818 1
+ 24921 137
+ 30258 35820
* 835 145
+ 388 35822
= 1 35823
= 35823 1
+ 30258 24921
+ 137 35826
* 122 835
+ 2143 35828
+ 388 35829
= 35830 1
+ 137 24921
+ 30258 35832
+ 388 35828
+ 2143 35834
+ 2143 1
= 35835 35836
spec 18930 24921 18931
refl 35833
law 35839
subst 35837 35832 35820 35838 35840
+ 388 35836
+ 2143 18928
= 35842 35843
+ 657 8
+ 5 20538
= 35845 35846
all 35847
spec 34 137 3969
spec 35848 30258 35849
spec 35844 24921 35850
subst 35831 35833 35821 35841 35851
= 35823 18928
= 35822 1
* 664 42
* 835 1421
= 35856 1
+ 1161 6522
+ 2357 33469
= 35859 1
+ 30258 6522
+ 2143 33469
= 35862 35836
* 1 835
= 2359 35864
spec 66 664 3969
spec 35865 17 35866
refl 35861
law 35868
subst 35863 6522 24921 35867 35869
+ 1 33469
= 35859 35871
spec 35865 1 35866
refl 35858
law 35874
subst 35872 1161 30258 35873 35875
subst 35860 35861 35826 35870 35876
* 835 8
+ 2357 2359
= 35878 35879
* 868 8
+ 18531 18533
= 35881 35882
all 35883
spec 74 664 3969
spec 35884 1 35885
spec 35880 17 35886
subst 35857 35858 35826 35877 35887
= 35822 2359
refl 35797
law 35890
subst 35889 25 42 34020 35891
subst 35854 35855 35826 35888 35892
refl 35798
law 35894
subst 35853 35797 35826 35893 35895
subst 35825 35827 35821 35852 35896
subst 35824 35798 35821 35897 35895
+ 30258 137
+ 35899 24921
+ 2143 388
+ 35901 35828
= 35902 1
+ 35901 1
= 35904 35843
* 17 868
+ 35906 5
+ 35907 1
+ 35906 8
= 35908 35909
all 35910
spec 23 30258 3969
spec 35911 137 35912
spec 35905 24921 35913
subst 35903 35833 35821 35841 35914
+ 35899 6522
+ 35901 33469
= 35917 35904
refl 35916
law 35919
subst 35918 6522 24921 35867 35920
= 35818 35871
= 18640 1
+ 137 30258
spec 18930 30258 18931
= 18640 18928
refl 20784
law 35927
subst 35926 1161 30258 35873 35928
subst 35923 35924 35899 35925 35929
refl 35817
law 35931
subst 35922 20784 35899 35930 35932
subst 35819 35916 35900 35921 35933
subst 35819 35900 35821 35915 35934
subst 35819 35821 35798 35898 35935
= 35815 35871
refl 35813
law 35938
subst 35937 21651 20784 3969 35939
subst 35816 35817 35798 35936 35940
+ 24921 388
+ 903 35942
= 1 35815
+ 903 388
+ 35945 24921
* 17 835
+ 35947 657
+ 35948 35828
= 35949 1
+ 388 24921
+ 903 35951
+ 657 35828
+ 35947 35953
+ 35947 1
= 35954 35955
+ 1 657
= 20538 35957
spec 15 388 3969
spec 35958 24921 35959
refl 35952
law 35961
subst 35956 35951 35942 35960 35962
+ 35948 1
+ 35947 20538
= 35964 35965
* 122 868
+ 35967 5
+ 35968 1
+ 35967 8
= 35969 35970
all 35971
spec 23 903 3969
spec 35972 388 35973
spec 35966 24921 35974
subst 35950 35952 35943 35963 35975
+ 35945 6522
+ 35948 33469
= 35978 35964
refl 35977
law 35980
subst 35979 6522 24921 35867 35981
= 35814 1
+ 388 903
spec 35958 903 35959
= 35814 20538
spec 35865 5 35866
refl 21651
law 35988
subst 35986 1159 903 35987 35989
subst 35983 35984 35945 35985 35990
subst 35937 21651 35945 35991 35939
subst 35816 35977 35946 35982 35992
subst 35816 35946 35943 35976 35993
subst 35944 35813 35943 35994 35939
+ 35942 903
+ 35828 657
+ 35997 35947
= 35998 1
+ 24921 35945
+ 35828 35955
+ 35828 1
+ 35947 36002
= 36001 36003
* 137 868
+ 36005 8
+ 36005 1
+ 5 36007
= 36006 36008
all 36009
spec 34 24921 3969
spec 36010 903 36011
spec 36004 388 36012
+ 24921 35984
+ 657 35947
+ 35828 36015
= 36016 36002
refl 36014
law 36018
subst 36017 35984 35945 35985 36019
+ 35997 1
+ 35828 20538
= 36021 36022
+ 36005 5
+ 36024 1
= 36025 36006
all 36026
spec 23 24921 3969
spec 36027 388 36028
spec 36023 903 36029
subst 35999 36014 36000 36020 36030
subst 35999 36000 35943 36013 36031
+ 35942 1159
+ 35997 35805
= 36034 36021
refl 36033
law 36036
subst 36035 1159 903 35987 36037
+ 1 35805
= 35811 36039
= 35810 1
= 35810 20538
refl 35808
law 36043
subst 36042 6522 24921 35867 36044
subst 36041 35951 35942 35960 36045
refl 35809
law 36047
subst 36040 35808 35942 36046 36048
subst 35812 36033 35996 36038 36049
subst 35812 35996 35943 36032 36050
subst 35812 35943 35813 35995 36051
subst 35812 35813 35798 35941 36052
= 35806 36039
refl 35802
law 36055
subst 36054 25046 35808 3969 36056
subst 35807 35809 35798 36053 36057
+ 24957 657
+ 903 36059
= 1 35806
+ 36059 903
* 137 835
+ 36063 664
+ 36064 35947
= 36065 1
+ 903 657
+ 24957 36067
+ 36063 35955
+ 36063 1
+ 35947 36070
= 36069 36071
* 388 868
+ 36073 8
+ 36073 1
+ 5 36075
= 36074 36076
all 36077
spec 34 24957 3969
spec 36078 903 36079
spec 36072 657 36080
+ 657 903
+ 24957 36082
+ 664 35947
+ 36063 36084
= 36085 36070
+ 1 664
= 19697 36087
spec 15 657 3969
spec 36088 903 36089
refl 36083
law 36091
subst 36086 36082 36067 36090 36092
+ 36064 1
+ 36063 19697
= 36094 36095
+ 36073 5
+ 36097 1
= 36098 36074
all 36099
spec 23 24957 3969
spec 36100 657 36101
spec 36096 903 36102
subst 36066 36083 36068 36093 36103
subst 36066 36068 36060 36081 36104
+ 36059 1159
+ 36064 35805
= 36107 36094
refl 36106
law 36109
subst 36108 1159 903 35987 36110
= 35804 1
+ 657 24957
spec 36088 24957 36089
= 35804 19697
spec 35865 122 35866
refl 25046
law 36117
subst 36115 25045 24957 36116 36118
subst 36112 36113 36059 36114 36119
subst 36054 25046 36059 36120 36056
subst 35807 36106 36062 36111 36121
subst 35807 36062 36060 36105 36122
subst 36061 35802 36060 36123 36056
+ 903 24957
+ 657 36125
+ 35947 36063
+ 664 36127
= 36128 1
+ 903 36113
+ 664 36063
+ 35947 36131
= 36132 35955
refl 36130
law 36134
subst 36133 36113 36059 36114 36135
+ 664 35955
+ 35947 19697
= 36137 36138
+ 835 8
+ 5 19706
= 36140 36141
all 36142
spec 34 657 3969
spec 36143 903 36144
spec 36139 24957 36145
subst 36129 36130 36060 36136 36146
= 35789 19697
= 35788 1
* 664 1421
* 835 1220
= 36151 1
+ 1159 25045
+ 35805 35803
= 36154 1
+ 903 25045
+ 35947 35803
= 36157 35955
refl 36156
law 36159
subst 36158 25045 24957 36116 36160
+ 1 35803
= 36154 36162
refl 36153
law 36164
subst 36163 1159 903 35987 36165
subst 36155 36156 36125 36161 36166
* 835 25
+ 35805 2359
= 36168 36169
spec 35884 5 35885
spec 36170 122 36171
subst 36152 36153 36125 36167 36172
= 35788 2359
spec 18857 5 18858
refl 35795
law 36176
subst 36174 145 1421 36175 36177
subst 36149 36150 36125 36173 36178
refl 35796
law 36180
subst 36148 35795 36125 36179 36181
subst 35801 36126 36060 36147 36182
subst 35801 36060 35802 36124 36183
subst 35801 35802 35798 36058 36184
mp 35799 35800 36185
intro 36186
mp 35793 35794 36187
intro 36188
mp 35787 3969 36189
intro 36190
gen 36191
mp 30208 3969 36192
intro 36193
dne 36194
mp 35779 3969 36195
intro 36196
gen 36197
mp 30211 3969 36198
intro 36199
dne 36200
mp 33879 3969 36201
intro 36202
gen 36203
mp 1060 3969 36204
intro 36205
dne 36206
mp 33872 3969 36207
intro 36208
gen 36209
mp 1063 3969 36210
intro 36211
dne 36212
intro 36213
intro 36214
gen 36215
gen 36216
gen 36217
gen 36218
mp 1086 35772 36219
intro 36220
+ 122 156
= 1089 36222
imp 36223 89
all 36224
imp 36225 89
= 1089 156
imp 36227 89
all 36228
imp 36229 89
= 989 24886
imp 36231 89
all 36232
imp 36233 89
imp 36234 1156
imp 6309 36235
= 1144 18
imp 36237 89
all 36238
imp 36239 89
imp 36240 20760
imp 7778 36241
all 36242
spec 1038 122 3969
spec 36243 17 36244
spec 36236 158 36245
= 158 158
spec 36228 5 3969
refl 158
law 36249
mp 36247 36248 36250
intro 36251
mp 36230 36246 36252
= 433 1040
spec 36224 1 3969
= 1087 1
= 1 36222
refl 1040
law 36258
subst 36257 1040 1041 3969 36259
= 1 2576
= 2576 1
+ 0 2189
spec 3 2189 3969
= 2576 2
spec 25346 1 25347
refl 1041
law 36267
subst 36265 433 2189 36266 36268
subst 36262 36263 2189 36264 36269
subst 36261 1041 2189 36270 36268
subst 36256 2189 1041 36271 36266
subst 36256 1041 1040 36260 36272
mp 36254 36255 36273
intro 36274
mp 36226 36253 36275
mp 1859 3969 36276
intro 36277
gen 36278
mp 1044 3969 36279
intro 36280
dne 36281
mp 437 3969 36282
intro 36283
gen 36284
mp 1047 3969 36285
intro 36286
dne 36287
intro 36288
gen 36289
gen 36290
mp 1055 36221 36291
intro 36292
= 433 34059
imp 36294 89
all 36295
imp 36296 89
= 1089 18
imp 36298 89
all 36299
imp 36300 89
imp 36301 3992
imp 21600 36302
= 989 18
imp 36304 89
all 36305
imp 36306 89
imp 36307 6309
imp 21449 36308
all 36309
spec 1033 17 3969
spec 36310 1 36311
spec 36303 5 36312
mp 1029 36313 3969
spec 26535 1 26536
subst 3992 8 13 36315 3969
mp 36297 36314 36316
intro 36317
intro 36318
gen 36319
gen 36320
gen 36321
mp 1039 36293 36322
intro 36323
= 1089 1394
imp 36325 89
all 36326
+ 24632 1
= 36328 137
imp 36329 89
all 36330
imp 36331 89
spec 97 137 3969
subst 7778 0 17 20634 36333
intro 36334
= 123 0
imp 36336 89
all 36337
imp 36338 89
spec 1020 17 3969
= 24883 21850
imp 36341 89
all 36342
imp 36343 89
= 24887 21848
imp 36345 89
all 36346
imp 36347 89
= 138 0
imp 36349 89
all 36350
imp 36351 89
imp 36348 36352
+ 624 1
= 36354 18
imp 36355 89
all 36356
imp 36357 89
imp 36358 35259
all 36359
spec 176 17 3969
spec 36360 0 36361
spec 36353 122 36362
= 36328 21850
imp 36364 89
all 36365
imp 36366 89
= 24883 24632
imp 36368 89
all 36369
imp 36370 89
= 34152 24657
imp 36372 89
all 36373
imp 36374 89
+ 24657 1
= 36376 5
imp 36377 89
all 36378
imp 36379 89
imp 36380 34164
imp 36375 36381
+ 0 122
spec 34179 1394 34180
spec 36382 36383 36384
= 1222 1394
= 24862 1
imp 36387 34164
spec 120 1222 3969
spec 36388 1394 36389
= 1 24632
refl 1394
law 36392
subst 36391 1394 1222 24902 36393
mp 36386 36390 36394
mp 36371 36385 36395
= 138 21850
imp 36397 89
all 36398
imp 36399 89
= 36376 388
imp 36401 89
all 36402
imp 36403 89
imp 34186 36380
imp 36404 36405
+ 657 388
+ 36407 1
= 36408 17
imp 36409 89
all 36410
imp 36411 89
= 36408 5
imp 36413 89
all 36414
imp 36415 89
imp 118 36416
imp 36412 36417
all 36418
spec 135 1394 3969
spec 36419 122 36420
spec 36406 36383 36421
mp 36332 36422 3969
= 122 36383
imp 20516 34186
spec 120 122 3969
spec 36425 36383 36426
= 1 21850
spec 3 122 3969
refl 36383
law 36430
subst 36428 36383 122 36429 36431
mp 36424 36427 36432
mp 36400 36423 36433
mp 36367 36396 36434
mp 36344 36363 36435
mp 36339 36340 36436
mp 311 36335 36437
intro 36438
= 33418 137
imp 36440 89
all 36441
imp 36442 89
= 36328 987
imp 36444 89
all 36445
imp 36446 89
= 36376 6504
imp 36448 89
all 36449
imp 36450 89
= 31120 5
imp 36452 89
all 36453
imp 36454 89
imp 36455 36380
imp 36451 36456
spec 36419 1089 36420
spec 36457 122 36458
= 1394 1089
= 24632 1
imp 36461 36380
spec 120 1394 3969
spec 36462 1089 36463
= 1 987
refl 1089
law 36466
subst 36465 1089 1394 3969 36467
mp 36460 36464 36468
mp 36447 36459 36469
= 31017 137
imp 36471 89
all 36472
imp 36473 89
= 33418 18575
imp 36475 89
all 36476
imp 36477 89
= 31120 17980
imp 36479 89
all 36480
imp 36481 89
+ 17980 1
= 36483 5
imp 36484 89
all 36485
imp 36486 89
imp 36487 36455
imp 36482 36488
+ 25045 1
= 36490 17
imp 36491 89
all 36492
imp 36493 89
= 36490 5
imp 36495 89
all 36496
imp 36497 89
imp 118 36498
imp 36494 36499
all 36500
spec 135 1089 3969
spec 36501 1087 36502
spec 36489 122 36503
= 20538 657
imp 36505 89
all 36506
imp 36507 89
= 31120 1142
imp 36509 89
all 36510
imp 36511 89
imp 118 36512
imp 36508 36513
= 19697 664
imp 36515 89
all 36516
imp 36517 89
+ 6522 1
= 36519 1159
imp 36520 89
all 36521
imp 36522 89
imp 118 36523
imp 36518 36524
all 36525
= 19706 122
imp 36527 89
all 36528
imp 36529 89
+ 35805 1
= 36531 158
imp 36532 89
all 36533
imp 36534 89
imp 118 36535
imp 36530 36536
all 36537
all 36538
spec 167 137 3969
spec 36539 137 36540
spec 36526 1 36541
spec 36514 5 36542
spec 102 137 3969
mp 31112 36543 36544
imp 463 459
spec 216 5 3969
spec 36546 1 36547
mp 210 36548 3969
mp 214 36545 36549
mp 36478 36504 36550
= 1087 122
= 18575 1
imp 36553 36487
spec 120 1087 3969
spec 36554 122 36555
mp 36552 36556 3969
mp 36474 36551 36557
mp 36443 36470 36558
mp 36332 36439 36559
mp 1188 3969 36560
intro 36561
spec 21660 1 3969
= 990 24632
= 24900 18856
= 1142 137
imp 36565 36566
+ 1 6522
= 36568 13
= 6522 5
imp 36569 36570
all 36571
spec 46 989 3969
spec 36572 122 36573
spec 36567 137 36574
= 1143 1
+ 18575 989
+ 17980 1142
= 36578 1
* 388 25
* 657 145
= 36581 1
= 36581 1144
refl 36580
law 36584
subst 36583 25 5 3969 36585
subst 36582 987 24632 3969 36586
= 1 36581
* 657 123
+ 17980 1144
= 36589 36590
* 664 8
+ 1159 1161
= 36592 36593
all 36594
spec 74 388 3969
spec 36595 17 36596
spec 36591 1 36597
subst 36588 36580 36577 36598 36585
subst 36579 36580 24632 36587 36599
= 1143 24900
= 1 17980
refl 18575
law 36603
subst 36602 18575 137 3969 36604
refl 990
law 36606
subst 36601 137 18575 36605 36607
subst 36576 36577 24632 36600 36608
mp 36564 36575 36609
mp 1185 36563 36610
intro 36611
mp 21662 3969 36612
intro 36613
gen 36614
mp 117 3969 36615
intro 36616
dne 36617
mp 1188 3969 36618
intro 36619
mp 210 36562 36620
intro 36621
dne 36622
mp 1188 3969 36623
intro 36624
gen 36625
mp 36327 3969 36626
intro 36627
dne 36628
mp 21600 3969 36629
intro 36630
gen 36631
mp 436 3969 36632
intro 36633
dne 36634
intro 36635
intro 36636
gen 36637
gen 36638
gen 36639
mp 1034 36324 36640
intro 36641
mp 1019 29482 3969
mp 107 36643 20391
intro 36644
gen 36645
mp 1021 36642 36646
intro 36647
imp 1052 1290
imp 2692 14449
imp 2831 14451
imp 36651 89
imp 36650 36652
imp 36653 89
imp 2828 36654
imp 36655 89
imp 36649 36656
imp 36657 89
spec 1012 248 3969
mp 1052 3969 3969
intro 36660
dne 36661
intro 36662
mp 36649 3969 36663
mp 2692 3969 3969
intro 36665
dne 36666
intro 36667
mp 36650 3969 36668
mp 36651 36669 14464
intro 36670
intro 36671
mp 36655 36664 36672
intro 36673
mp 36658 36659 36674
intro 36675
mp 1014 3969 36676
intro 36677
= 51 0
imp 1052 36679
imp 2692 4499
imp 2831 14472
imp 36682 89
imp 36681 36683
imp 36684 89
imp 2828 36685
imp 36686 89
imp 36680 36687
imp 36688 89
spec 1012 51 3969
mp 36680 3969 36663
mp 36681 3969 14480
mp 36682 36692 36668
intro 36693
intro 36694
mp 36686 36691 36695
intro 36696
mp 36689 36690 36697
intro 36698
mp 1014 3969 36699
intro 36700
mp 2831 36678 36701
intro 36702
dne 36703
mp 1014 3969 36704
intro 36705
imp 1052 33308
imp 2692 29518
imp 2831 26070
imp 36709 89
imp 36708 36710
imp 36711 89
imp 2828 36712
imp 36713 89
imp 36707 36714
imp 36715 89
spec 1012 0 3969
mp 36707 3969 33357
mp 36713 36718 36663
intro 36719
mp 36716 36717 36720
intro 36721
mp 1014 3969 36722
intro 36723
mp 2828 36706 36724
intro 36725
dne 36726
gen 36727
gen 36728
mp 1016 36648 36729
intro 36730
mp 253 31619 23775
mp 245 35168 36732
mp 20385 36733 20396
intro 36734
intro 36735
gen 36736
mp 983 36731 36737
intro 36738
imp 2138 89
all 36740
imp 36741 89
imp 979 36742
all 36743
imp 2111 89
all 36745
imp 36746 89
ind 979
spec 36745 51 3969
spec 423 1 3969
mp 423 36749 36750
intro 36751
mp 36747 36748 36752
imp 23876 89
all 36754
imp 36755 89
spec 36754 6474 3969
s 23972
+ 36758 1
= 36759 17435
imp 36760 89
all 36761
imp 36762 89
+ 17440 23972
= 17 36764
imp 36765 89
all 36766
imp 36767 89
imp 36768 89
imp 36763 36769
imp 36770 89
imp 36771 89
imp 23864 36772
imp 36773 89
imp 36774 89
imp 368 36775
imp 36776 89
imp 36777 89
all 36778
imp 36779 89
imp 36780 89
all 36781
imp 36782 89
imp 2188 36783
s 24957
+ 36785 1
= 36786 947
imp 36787 89
all 36788
imp 36789 89
+ 952 24957
= 17 36791
imp 36792 89
all 36793
imp 36794 89
imp 36795 89
imp 36790 36796
imp 36797 89
imp 36798 89
imp 23888 36799
imp 36800 89
imp 36801 89
imp 368 36802
imp 36803 89
imp 36804 89
all 36805
imp 36806 89
imp 36807 89
all 36808
imp 36809 89
imp 2557 36810
all 36811
spec 975 17 3969
spec 36812 5 36813
spec 36784 1 36814
mp 933 36815 3969
mp 972 36757 36816
intro 36817
mp 36756 3969 36818
intro 36819
gen 36820
mp 978 3969 36821
intro 36822
dne 36823
intro 36824
gen 36825
mp 36744 36753 36826
gen 36827
mp 981 36739 36828
intro 36829
s 18697
+ 36831 1
= 36832 17435
imp 36833 89
all 36834
imp 36835 89
+ 17440 18697
= 17 36837
imp 36838 89
all 36839
imp 36840 89
imp 36841 89
imp 36836 36842
imp 36843 89
imp 36844 89
imp 23864 36845
imp 36846 89
imp 36847 89
imp 368 36848
imp 36849 89
imp 36850 89
all 36851
imp 36852 89
imp 36853 89
all 36854
imp 36855 89
imp 8050 2543
all 36857
all 36858
* 388 664
s 36860
+ 36861 1
= 36862 4312
imp 36863 89
all 36864
imp 36865 89
+ 4317 36860
= 17 36867
imp 36868 89
all 36869
imp 36870 89
imp 36871 89
imp 36866 36872
imp 36873 89
imp 36874 89
imp 36859 36875
imp 36876 89
imp 36877 89
imp 368 36878
imp 36879 89
imp 36880 89
all 36881
imp 36882 89
imp 36883 89
all 36884
imp 36885 89
imp 3479 387
imp 8050 36887
all 36888
all 36889
imp 36890 89
imp 36874 36891
imp 36892 89
imp 36893 89
all 36894
imp 36895 89
imp 36896 89
all 36897
imp 673 387
imp 25637 36899
all 36900
all 36901
imp 36902 89
imp 5252 36903
imp 36904 89
imp 36905 89
all 36906
imp 36907 89
imp 36908 89
all 36909
imp 36910 89
imp 4116 387
imp 828 36912
all 36913
all 36914
imp 36915 89
imp 824 36916
imp 36917 89
imp 36918 89
all 36919
imp 36920 89
imp 36921 89
all 36922
imp 36923 89
all 36924
all 36925
spec 860 5 3969
spec 36926 1 36927
spec 858 274 36928
spec 36911 3235 36929
imp 25637 22284
all 36931
all 36932
* 657 835
s 36934
+ 36935 1
= 36936 5239
imp 36937 89
all 36938
imp 36939 89
+ 5244 36934
= 17 36941
imp 36942 89
all 36943
imp 36944 89
imp 36945 89
imp 36940 36946
imp 36947 89
imp 36948 89
imp 36933 36949
imp 36950 89
imp 36951 89
imp 368 36952
imp 36953 89
imp 36954 89
all 36955
imp 36956 89
imp 36957 89
all 36958
imp 36959 89
= 179 5558
imp 36961 89
all 36962
imp 36963 89
imp 36964 22382
all 36965
all 36966
* 664 868
s 36968
+ 36969 1
= 36970 5658
imp 36971 89
all 36972
imp 36973 89
+ 5663 36968
= 17 36975
imp 36976 89
all 36977
imp 36978 89
imp 36979 89
imp 36974 36980
imp 36981 89
imp 36982 89
imp 36967 36983
imp 36984 89
imp 36985 89
imp 368 36986
imp 36987 89
imp 36988 89
all 36989
imp 36990 89
imp 36991 89
all 36992
imp 36993 89
= 122 361
imp 36995 89
all 36996
imp 36997 89
imp 36998 89
imp 359 36999
imp 37000 89
= 388 22276
imp 37002 89
all 37003
imp 37004 89
imp 37005 89
imp 22275 37006
imp 37007 89
imp 25512 37008
imp 25637 37009
all 37010
all 37011
= 122 36941
imp 37013 89
all 37014
imp 37015 89
imp 37016 89
imp 36940 37017
imp 37018 89
imp 37019 89
imp 37012 37020
imp 37021 89
imp 37022 89
imp 37001 37023
imp 37024 89
imp 37025 89
all 37026
imp 37027 89
spec 36992 5 3969
spec 37026 1 3969
= 241 934
imp 37031 89
all 37032
imp 37033 89
= 241 4326
imp 37035 89
all 37036
imp 37037 89
* 51 137
s 37039
= 7 37040
imp 37041 89
all 37042
imp 37043 89
* 1 37040
+ 37045 5
= 388 37046
imp 37047 89
all 37048
imp 37049 89
imp 37050 89
imp 37044 37051
imp 37052 89
imp 37053 20219
imp 37038 37054
spec 36889 0 3969
spec 37055 51 37056
spec 272 388 3969
mp 37034 37057 37058
mp 19602 37059 3969
mp 368 3969 37060
imp 8255 89
* 392 388
s 37063
= 2530 37064
imp 37065 89
all 37066
imp 37067 89
* 1 37064
+ 37069 2528
= 657 37070
imp 37071 89
all 37072
imp 37073 89
imp 37074 89
imp 37068 37075
imp 37076 89
= 32000 5150
imp 37078 89
all 37079
imp 37080 89
= 1684 5297
imp 37082 89
all 37083
imp 37084 89
= 7 19619
imp 37086 89
all 37087
imp 37088 89
+ 19624 5
= 664 37090
imp 37091 89
all 37092
imp 37093 89
imp 37094 89
imp 37089 37095
imp 37096 89
= 7 2755
imp 37098 89
all 37099
imp 37100 89
+ 2760 5
= 388 37102
imp 37103 89
all 37104
imp 37105 89
imp 37106 89
imp 37101 37107
imp 37108 89
imp 37097 37109
imp 37085 37110
imp 844 3479
imp 36964 37112
all 37113
spec 37114 6 3969
spec 37111 35864 37115
= 1684 6
imp 37117 89
all 37118
imp 37119 89
imp 19052 37120
spec 185 6 3969
spec 37121 664 37122
mp 19705 37123 3969
mp 37081 37116 37124
= 22271 19619
imp 37126 89
all 37127
imp 37128 89
+ 19624 22269
= 664 37130
imp 37131 89
all 37132
imp 37133 89
imp 37134 89
imp 37129 37135
imp 37136 89
imp 19822 37137
imp 33468 37138
* 392 664
s 37140
= 22369 37141
imp 37142 89
all 37143
imp 37144 89
* 1 37141
+ 37146 22367
= 835 37147
imp 37148 89
all 37149
imp 37150 89
imp 37151 89
imp 37145 37152
imp 37153 89
imp 844 37154
imp 22366 37155
all 37156
spec 37157 5 3969
spec 37139 1 37158
mp 19705 37159 3969
all 37114
= 179 5786
imp 37162 89
all 37163
imp 37164 89
imp 37165 878
all 37166
all 37167
= 810 5297
imp 37169 89
all 37170
imp 37171 89
imp 769 19822
imp 37172 37173
imp 37168 37174
imp 8065 844
imp 7178 37176
all 37177
all 37178
imp 3479 844
imp 36964 37180
imp 37179 37181
all 37182
* 178 2951
s 37184
= 7 37185
imp 37186 89
all 37187
imp 37188 89
* 1 37185
+ 37190 5
= 2958 37191
imp 37192 89
all 37193
imp 37194 89
imp 37195 89
imp 37189 37196
imp 37197 89
imp 37198 877
imp 656 37199
all 37200
all 37201
imp 673 877
imp 885 37203
imp 37202 37204
all 37205
all 37206
* 178 2958
s 37208
= 7 37209
imp 37210 89
all 37211
imp 37212 89
* 1 37209
+ 37214 5
= 2817 37215
imp 37216 89
all 37217
imp 37218 89
imp 37219 89
imp 37213 37220
imp 37221 89
= 2951 666
imp 37223 89
all 37224
imp 37225 89
imp 37226 89
imp 663 37227
imp 37228 89
imp 37222 37229
imp 656 37230
all 37231
all 37232
= 835 788
imp 37234 89
all 37235
imp 37236 89
imp 37237 89
imp 786 37238
imp 37239 89
imp 37240 8065
imp 885 37241
imp 37233 37242
all 37243
all 37244
all 37245
* 178 2817
s 37247
= 7 37248
imp 37249 89
all 37250
imp 37251 89
* 1 37248
+ 37253 5
= 2815 37254
imp 37255 89
all 37256
imp 37257 89
imp 37258 89
imp 37252 37259
imp 37260 89
imp 37261 673
imp 656 37262
all 37263
all 37264
imp 892 37198
imp 885 37266
imp 37265 37267
all 37268
all 37269
all 37270
all 37271
= 3041 870
imp 37273 89
all 37274
imp 37275 89
imp 37276 89
imp 867 37277
imp 37278 89
imp 37279 673
imp 656 37280
all 37281
all 37282
= 2817 666
imp 37284 89
all 37285
imp 37286 89
imp 37287 89
imp 663 37288
imp 37289 89
imp 892 37290
imp 885 37291
imp 37283 37292
all 37293
all 37294
all 37295
all 37296
all 37297
spec 901 388 3969
spec 37298 137 37299
spec 37272 122 37300
spec 37246 17 37301
spec 37207 4326 37302
spec 37183 5 37303
spec 37175 1 37304
mp 37161 37305 3969
mp 8050 37306 3969
mp 387 37307 3969
mp 3479 37160 37308
mp 37077 37125 37309
intro 37310
= 25 835
imp 37312 89
all 37313
imp 37314 89
imp 1353 19052
imp 131 37316
spec 220 5 3969
spec 37317 664 37318
imp 30820 131
spec 447 5 3969
spec 37320 664 37321
mp 8050 37322 3969
mp 37315 37319 37323
mp 37062 37324 3969
mp 19705 37311 37325
mp 2542 3969 37326
intro 37327
* 17 2951
s 37329
+ 37330 1
* 24250 137
s 37332
= 37331 37333
imp 37334 89
all 37335
imp 37336 89
* 1 37333
+ 37338 37329
= 388 37339
imp 37340 89
all 37341
imp 37342 89
imp 37343 89
imp 37337 37344
imp 37345 89
subst 1271 5 664 3969 4686
* 5721 137
s 37348
= 22271 37349
imp 37350 89
all 37351
imp 37352 89
* 1 37349
+ 37354 22269
= 388 37355
imp 37356 89
all 37357
imp 37358 89
imp 37359 89
imp 37353 37360
imp 37361 89
* 5150 122
s 37363
= 7 37364
imp 37365 89
all 37366
imp 37367 89
* 1 37364
+ 37369 5
= 137 37370
imp 37371 89
all 37372
imp 37373 89
imp 37374 89
imp 37368 37375
imp 37376 89
= 6742 37364
imp 37378 89
all 37379
imp 37380 89
+ 37369 664
= 137 37382
imp 37383 89
all 37384
imp 37385 89
imp 37386 89
imp 37381 37387
imp 37388 89
* 5297 137
s 37390
= 6582 37391
imp 37392 89
all 37393
imp 37394 89
* 1 37391
+ 37396 835
= 388 37397
imp 37398 89
all 37399
imp 37400 89
imp 37401 89
imp 37395 37402
imp 37403 89
= 7 37391
imp 37405 89
all 37406
imp 37407 89
+ 37396 5
= 388 37409
imp 37410 89
all 37411
imp 37412 89
imp 37413 89
imp 37408 37414
imp 37415 89
imp 37416 22136
imp 37404 37417
* 5558 388
s 37419
= 179 37420
imp 37421 89
all 37422
imp 37423 89
* 1 37420
+ 37425 17
= 657 37426
imp 37427 89
all 37428
imp 37429 89
imp 37430 89
imp 37424 37431
imp 37432 89
= 7 37420
imp 37434 89
all 37435
imp 37436 89
+ 37425 5
= 657 37438
imp 37439 89
all 37440
imp 37441 89
imp 37442 89
imp 37437 37443
imp 37444 89
imp 37445 114
imp 37433 37446
all 37447
spec 19826 664 19840
spec 37448 657 37449
spec 37418 1 37450
* 5150 388
s 37452
= 6742 37453
imp 37454 89
all 37455
imp 37456 89
* 1 37453
+ 37458 664
= 657 37459
imp 37460 89
all 37461
imp 37462 89
imp 37463 89
imp 37457 37464
imp 37465 89
= 6582 5150
imp 37467 89
all 37468
imp 37469 89
= 6681 5297
imp 37471 89
all 37472
imp 37473 89
* 5297 657
s 37475
= 7 37476
imp 37477 89
all 37478
imp 37479 89
* 1 37476
+ 37481 5
= 664 37482
imp 37483 89
all 37484
imp 37485 89
imp 37486 89
imp 37480 37487
imp 37488 89
imp 37489 37416
imp 37474 37490
spec 37114 664 3969
spec 37491 657 37492
spec 102 4326 3969
mp 37470 37493 37494
mp 37466 37495 3969
mp 37389 37451 37496
= 179 574
imp 37498 89
all 37499
imp 37500 89
* 1 574
+ 37502 17
= 388 37503
imp 37504 89
all 37505
imp 37506 89
imp 37507 89
imp 37501 37508
imp 37509 89
subst 37510 5 664 3969 3969
mp 37377 37497 37511
subst 37362 657 1 37512 3969
subst 37346 664 5 37347 37513
mp 2542 3969 37514
intro 37515
mp 37062 37328 37516
intro 37517
dne 37518
intro 37519
intro 37520
gen 37521
gen 37522
mp 36859 3969 37523
mp 36874 37524 3969
intro 37525
mp 36877 37061 37526
intro 37527
mp 36880 37030 37528
intro 37529
mp 37028 37029 37530
intro 37531
intro 37532
mp 36890 3969 3969
intro 37534
intro 37535
mp 36892 3969 37536
intro 37537
dne 37538
mp 36890 37533 37539
intro 37540
mp 36874 3969 3969
intro 37542
intro 37543
mp 36892 3969 37544
intro 37545
dne 37546
mp 36874 37541 37547
intro 37548
mp 36893 37549 3969
mp 36994 3969 37550
intro 37551
gen 37552
mp 36895 3969 37553
intro 37554
dne 37555
mp 36960 3969 37556
intro 37557
gen 37558
mp 36898 36930 37559
intro 37560
dne 37561
intro 37562
mp 824 3969 3969
intro 37564
intro 37565
mp 923 3969 37566
intro 37567
dne 37568
mp 824 37563 37569
intro 37570
mp 921 3969 3969
intro 37572
intro 37573
mp 923 3969 37574
intro 37575
dne 37576
mp 921 37571 37577
intro 37578
mp 924 3969 3969
intro 37580
intro 37581
mp 926 3969 37582
intro 37583
dne 37584
mp 924 37579 37585
intro 37586
mp 926 3969 19925
intro 37588
dne 37589
mp 368 37587 37590
intro 37591
mp 927 37592 3969
mp 36886 3969 37593
intro 37594
gen 37595
mp 929 3969 37596
intro 37597
dne 37598
mp 36856 3969 37599
intro 37600
gen 37601
mp 932 3969 37602
intro 37603
dne 37604
intro 37605
gen 37606
gen 37607
gen 37608
mp 976 36830 37609
intro 37610
imp 2752 89
all 37612
imp 877 89
all 37614
imp 37615 89
= 2951 380
imp 37617 89
all 37618
imp 37619 89
imp 37620 89
imp 378 37621
imp 37622 89
imp 37623 89
all 37624
imp 37625 89
all 37626
spec 492 657 3969
spec 37627 388 37628
spec 37616 5 37629
* 706 657
s 37631
= 179 37632
imp 37633 89
all 37634
imp 37635 89
* 1 37632
+ 37637 17
= 664 37638
imp 37639 89
all 37640
imp 37641 89
imp 37642 89
imp 37636 37643
imp 37644 89
= 7 37632
imp 37646 89
all 37647
imp 37648 89
+ 37637 5
= 664 37650
imp 37651 89
all 37652
imp 37653 89
imp 37654 89
imp 37649 37655
imp 37656 89
imp 37657 114
imp 37645 37658
* 708 664
s 37660
= 179 37661
imp 37662 89
all 37663
imp 37664 89
* 1 37661
+ 37666 17
= 835 37667
imp 37668 89
all 37669
imp 37670 89
imp 37671 89
imp 37665 37672
imp 37673 89
= 7 37661
imp 37675 89
all 37676
imp 37677 89
+ 37666 5
= 835 37679
imp 37680 89
all 37681
imp 37682 89
imp 37683 89
imp 37678 37684
imp 37685 89
imp 37686 114
imp 37674 37687
all 37688
= 179 2893
imp 37690 89
all 37691
imp 37692 89
+ 2898 17
= 868 37694
imp 37695 89
all 37696
imp 37697 89
imp 37698 89
imp 37693 37699
imp 37700 89
imp 2906 114
imp 37701 37702
all 37703
all 37704
= 2951 611
imp 37706 89
all 37707
imp 37708 89
imp 37709 89
imp 609 37710
imp 37711 89
= 2951 762
imp 37713 89
all 37714
imp 37715 89
imp 37716 89
imp 761 37717
imp 37718 89
imp 37719 114
imp 37712 37720
all 37721
all 37722
all 37723
spec 775 388 3969
spec 37724 137 37725
spec 37705 17 37726
spec 37689 1 37727
spec 37659 5 37728
imp 2813 37657
imp 33403 37730
imp 828 37176
all 37732
spec 37733 17 3969
spec 37731 1 37734
mp 19048 37735 3969
mp 2752 37736 3969
mp 19030 37729 37737
mp 25751 37738 3969
subst 2813 1 5 37739 3969
mp 19667 3969 37740
intro 37741
gen 37742
mp 37613 37630 37743
intro 37744
dne 37745
intro 37746
intro 37747
intro 37748
gen 37749
gen 37750
gen 37751
gen 37752
gen 37753
gen 37754
gen 37755
mp 902 37611 37756
intro 37757
imp 517 257
imp 245 37759
all 37760
= 34193 5
imp 37762 89
all 37763
imp 37764 89
imp 37765 89
imp 37761 37766
imp 37767 89
imp 37768 89
imp 245 37769
imp 37770 89
imp 37771 89
all 37772
+ 657 122
+ 37774 1
= 37775 5
imp 37776 89
all 37777
imp 37778 89
imp 37779 89
imp 462 37780
imp 37781 89
imp 37782 89
imp 245 37783
imp 37784 89
imp 37785 89
all 37786
imp 37787 89
spec 472 123 3969
spec 37788 5 37789
= 707 2163
imp 37791 89
all 37792
imp 37793 89
+ 2168 137
= 17 37795
imp 37796 89
all 37797
imp 37798 89
imp 37799 89
imp 37794 37800
imp 37801 89
imp 877 387
imp 2142 37803
all 37804
all 37805
imp 37806 89
imp 37802 37807
imp 37808 89
imp 37809 89
all 37810
imp 37811 89
imp 37812 89
all 37813
imp 37814 89
imp 844 795
imp 828 37816
all 37817
all 37818
imp 37819 89
all 37820
= 8 388
imp 37822 89
all 37823
imp 37824 89
imp 37825 257
imp 245 37826
all 37827
imp 877 795
imp 2142 37829
all 37830
all 37831
imp 37832 89
all 37833
imp 37834 89
imp 34854 37835
imp 37828 37836
imp 245 37837
imp 8065 795
imp 656 37839
all 37840
all 37841
imp 37842 89
all 37843
imp 37844 89
imp 20554 37845
imp 462 37846
imp 245 37847
all 37848
= 2958 666
imp 37850 89
all 37851
imp 37852 89
imp 37853 89
imp 663 37854
imp 37855 89
imp 37856 795
imp 656 37857
all 37858
all 37859
imp 37860 89
all 37861
imp 37862 89
imp 19710 37863
imp 462 37864
imp 245 37865
all 37866
all 37867
spec 808 137 3969
spec 37868 122 37869
spec 37849 17 37870
spec 37838 1 37871
mp 245 37872 3969
mp 37761 37873 3969
= 18928 24592
imp 37875 89
all 37876
imp 37877 89
= 20538 37774
imp 37879 89
all 37880
imp 37881 89
imp 37779 34854
imp 37882 37883
= 19697 17
imp 37885 89
all 37886
imp 37887 89
imp 118 20554
imp 37888 37889
all 37890
spec 135 137 3969
spec 37891 24886 37892
spec 37884 1 37893
= 24886 24886
spec 37876 5 3969
refl 24886
law 37897
mp 37895 37896 37898
intro 37899
mp 37878 37894 37900
mp 37765 37901 3969
mp 34186 37874 37902
imp 8065 387
imp 19705 37904
all 37905
all 37906
imp 37907 89
imp 3520 37908
imp 37909 89
imp 37910 89
all 37911
imp 37912 89
imp 37913 89
all 37914
imp 37915 89
s 31645
= 707 37917
imp 37918 89
all 37919
imp 37920 89
* 1 37917
+ 37922 137
= 5 37923
imp 37924 89
all 37925
imp 37926 89
imp 37927 89
imp 37921 37928
imp 37929 89
= 137 3472
imp 37931 89
all 37932
imp 37933 89
imp 37934 89
imp 3470 37935
imp 37936 89
= 122 3472
imp 37938 89
all 37939
imp 37940 89
imp 37941 89
imp 3470 37942
imp 37943 89
imp 37937 37944
imp 2142 37945
all 37946
all 37947
imp 37948 89
imp 37930 37949
imp 37950 89
imp 37951 89
all 37952
imp 37825 569
imp 245 37954
all 37955
imp 34858 642
imp 245 37957
all 37958
* 934 137
s 37960
= 179 37961
imp 37962 89
all 37963
imp 37964 89
* 1 37961
+ 37966 17
= 5 37967
imp 37968 89
all 37969
imp 37970 89
imp 37971 89
imp 37965 37972
imp 37973 89
= 388 666
imp 37975 89
all 37976
imp 37977 89
imp 37978 89
imp 663 37979
imp 37980 89
imp 37981 680
imp 19705 37982
all 37983
all 37984
imp 37985 89
imp 37974 37986
imp 37987 89
imp 37988 89
all 37989
imp 37990 89
imp 459 37991
imp 37959 37992
imp 317 37993
imp 459 521
imp 245 37995
all 37996
= 5 25744
imp 37998 89
all 37999
imp 38000 89
imp 38001 89
imp 25743 38002
imp 38003 89
= 657 837
imp 38005 89
all 38006
imp 38007 89
imp 38008 89
imp 834 38009
imp 38010 89
= 122 837
imp 38012 89
all 38013
imp 38014 89
imp 38015 89
imp 834 38016
imp 38017 89
imp 38011 38018
imp 656 38019
all 38020
all 38021
imp 38022 89
imp 38004 38023
imp 38024 89
imp 38025 89
all 38026
imp 38027 89
imp 517 38028
imp 37997 38029
imp 513 38030
all 38031
spec 696 1 3969
spec 695 5 38033
spec 38032 122 38034
spec 37994 17 38035
mp 344 38036 3969
mp 37956 38037 3969
= 37775 17
imp 38039 89
all 38040
imp 38041 89
= 123 37774
imp 38043 89
all 38044
imp 38045 89
+ 664 137
= 138 38047
imp 38048 89
all 38049
imp 38050 89
+ 38047 1
= 38052 5
imp 38053 89
all 38054
imp 38055 89
imp 38056 780
imp 38051 38057
spec 35262 24592 35263
spec 38058 5 38059
= 21061 24592
spec 38044 388 3969
spec 21279 388 21280
mp 38061 38062 38063
intro 38064
mp 38046 38060 38065
mp 38042 38066 3969
mp 127 38038 38067
= 5655 17468
imp 38069 89
all 38070
imp 38071 89
+ 17473 657
= 17 38073
imp 38074 89
all 38075
imp 38076 89
imp 38077 89
imp 38072 38078
imp 38079 89
imp 37198 387
imp 22268 38081
all 38082
all 38083
imp 38084 89
imp 38080 38085
imp 38086 89
imp 38087 89
all 38088
imp 38089 89
imp 38090 89
all 38091
imp 38092 89
spec 38091 1 3969
imp 877 37944
imp 2142 38095
all 38096
all 38097
imp 38098 89
imp 37930 38099
imp 38100 89
spec 37911 17 3969
mp 37930 3969 3969
= 388 19815
imp 38104 89
all 38105
imp 38106 89
imp 38107 89
imp 19814 38108
imp 38109 89
= 137 19815
imp 38111 89
all 38112
imp 38113 89
imp 38114 89
imp 19814 38115
imp 38116 89
imp 38110 38117
imp 25661 38118
= 388 837
imp 38120 89
all 38121
imp 38122 89
imp 38123 89
imp 834 38124
imp 38125 89
imp 38011 38126
imp 22268 38127
all 38128
spec 38129 5 3969
spec 38119 1 38130
mp 2142 38131 3969
imp 4409 38110
imp 25661 38133
imp 37198 38011
imp 22268 38135
all 38136
spec 38137 5 3969
spec 38134 1 38138
mp 2142 38139 3969
mp 877 38140 3969
mp 37937 38132 38141
intro 38142
intro 38143
gen 38144
gen 38145
mp 38098 38103 38146
intro 38147
mp 38101 38102 38148
intro 38149
mp 37913 38094 38150
intro 38151
intro 38152
mp 37948 3969 3969
intro 38154
intro 38155
mp 37950 3969 38156
intro 38157
dne 38158
mp 37948 38153 38159
intro 38160
intro 38103
intro 38162
mp 37950 3969 38163
intro 38164
dne 38165
mp 37930 38161 38166
intro 38167
mp 37951 38168 3969
mp 38093 3969 38169
intro 38170
gen 38171
mp 37953 38068 38172
intro 38173
dne 38174
mp 37916 3969 38175
intro 38176
gen 38177
mp 37821 37903 38178
intro 38179
dne 38180
intro 38181
mp 37765 3969 3969
intro 38183
intro 38184
mp 37767 3969 38185
intro 38186
dne 38187
mp 37765 38182 38188
intro 38189
mp 37761 3969 3969
intro 38191
intro 38192
mp 37767 3969 38193
intro 38194
dne 38195
mp 37761 38190 38196
intro 38197
mp 37768 3969 3969
intro 38199
intro 38200
mp 37770 3969 38201
intro 38202
dne 38203
mp 37768 38198 38204
intro 38205
mp 245 3969 3969
intro 38207
intro 38208
mp 37770 3969 38209
intro 38210
dne 38211
mp 245 38206 38212
intro 38213
mp 37771 38214 3969
mp 37815 3969 38215
intro 38216
gen 38217
mp 37773 37790 38218
intro 38219
dne 38220
gen 38221
gen 38222
gen 38223
gen 38224
mp 861 37758 38225
intro 38226
imp 844 37944
imp 3466 38228
all 38229
all 38230
imp 38231 89
all 38232
imp 38233 89
imp 459 38234
all 38235
spec 38235 5 3969
mp 30991 38237 31037
intro 38238
imp 17284 38228
all 38240
all 38241
imp 38242 89
all 38243
imp 38244 89
imp 296 38245
imp 38235 38246
all 38247
= 2 17
imp 38249 89
all 38250
imp 38251 89
imp 372 796
all 38253
all 38254
imp 38255 89
all 38256
imp 38257 89
imp 38252 38258
ind 38235
= 0 380
imp 38261 89
all 38262
imp 38263 89
imp 38264 89
imp 378 38265
imp 38266 89
imp 3479 38267
imp 372 38268
all 38269
all 38270
spec 38256 0 3969
= 810 0
imp 38273 89
all 38274
imp 38275 89
imp 107 19052
imp 38276 38277
spec 19065 0 19066
spec 38278 5 38279
mp 372 38280 3969
spec 107 5 3969
mp 38252 38281 38282
mp 31475 31476 38283
intro 38284
dne 38285
intro 38286
intro 38287
gen 38288
gen 38289
mp 38271 38272 38290
intro 38291
intro 38292
mp 38259 38260 38293
mp 459 3969 3969
imp 877 680
imp 19036 38296
all 38297
all 38298
imp 38299 89
all 38300
imp 38301 89
imp 19822 89
all 38303
imp 844 89
all 38305
imp 38306 89
= 868 380
imp 38308 89
all 38309
imp 38310 89
imp 38311 89
imp 378 38312
imp 38313 89
imp 38314 89
all 38315
imp 38316 89
all 38317
spec 492 388 3969
spec 38318 137 38319
spec 38307 5 38320
imp 8065 38018
imp 938 38322
all 38323
all 38324
imp 38325 89
all 38326
imp 38327 89
= 179 2994
imp 38329 89
all 38330
imp 38331 89
+ 2999 17
= 5 38333
imp 38334 89
all 38335
imp 38336 89
imp 38337 89
imp 38332 38338
imp 38339 89
imp 38126 38018
imp 828 38341
all 38342
all 38343
imp 38344 89
imp 38340 38345
imp 38346 89
imp 38347 89
all 38348
imp 37825 7724
imp 245 38350
all 38351
= 179 3160
imp 38353 89
all 38354
imp 38355 89
+ 3165 17
= 5 38357
imp 38358 89
all 38359
imp 38360 89
imp 38361 89
imp 38356 38362
imp 38363 89
= 657 870
imp 38365 89
all 38366
imp 38367 89
imp 38368 89
imp 867 38369
imp 38370 89
= 122 870
imp 38372 89
all 38373
imp 38374 89
imp 38375 89
imp 867 38376
imp 38377 89
imp 38371 38378
imp 2142 38379
all 38380
all 38381
imp 38382 89
imp 38364 38383
imp 38384 89
imp 38385 89
all 38386
imp 38387 89
imp 37825 38388
imp 38352 38389
imp 1470 38390
imp 459 2337
imp 245 38392
all 38393
= 5 19660
imp 38395 89
all 38396
imp 38397 89
imp 38398 89
imp 19659 38399
imp 38400 89
= 664 8058
imp 38402 89
all 38403
imp 38404 89
imp 38405 89
imp 8056 38406
imp 38407 89
= 122 8058
imp 38409 89
all 38410
imp 38411 89
imp 38412 89
imp 8056 38413
imp 38414 89
imp 38408 38415
imp 656 38416
all 38417
all 38418
imp 38419 89
imp 38401 38420
imp 38421 89
imp 38422 89
all 38423
imp 38424 89
imp 34858 38425
imp 38394 38426
imp 33169 38427
all 38428
= 835 666
imp 38430 89
all 38431
imp 38432 89
imp 38433 89
imp 663 38434
imp 38435 89
imp 38436 680
imp 656 38437
all 38438
all 38439
imp 38440 89
imp 652 38441
imp 38442 89
imp 38443 89
all 38444
imp 38445 89
imp 459 38446
imp 645 38447
imp 317 38448
all 38449
all 38450
spec 696 5 3969
spec 38451 122 38452
spec 38429 17 38453
spec 38391 1 38454
mp 513 38455 3969
= 8 664
imp 38457 89
all 38458
imp 38459 89
imp 38460 7724
imp 245 38461
spec 38462 1 3969
mp 245 38463 3969
= 138 657
imp 38465 89
all 38466
imp 38467 89
= 25 388
imp 38469 89
all 38470
imp 38471 89
imp 34186 118
imp 38472 38473
spec 135 1 3969
spec 134 122 38475
spec 38474 388 38476
mp 517 38477 3969
mp 38468 38478 3969
mp 34858 38464 38479
intro 38480
intro 38481
gen 38482
mp 524 38456 38483
= 19697 137
imp 38485 89
all 38486
imp 38487 89
imp 19710 118
imp 37315 38489
spec 134 657 38475
spec 38490 122 38491
= 8 835
imp 38493 89
all 38494
imp 38495 89
imp 17554 38496
= 8 868
imp 38498 89
all 38499
imp 38500 89
imp 877 38501
all 38502
= 8 2951
imp 38504 89
all 38505
imp 38506 89
imp 37623 38507
all 38508
all 38509
spec 701 657 3969
spec 38510 388 38511
spec 38503 17 38512
spec 38497 1 38513
mp 19822 38514 3969
mp 38460 38492 38515
mp 38488 38516 3969
mp 517 38484 38517
imp 37198 38378
imp 23861 38519
all 38520
all 38521
imp 38522 89
all 38523
imp 38524 89
spec 38523 1 3969
imp 8366 89
= 810 664
imp 38528 89
all 38529
imp 38530 89
= 657 2899
imp 38532 89
all 38533
imp 38534 89
imp 38535 89
imp 2897 38536
imp 38537 89
= 137 2899
imp 38539 89
all 38540
imp 38541 89
imp 38542 89
imp 2897 38543
imp 38544 89
imp 38538 38545
imp 38531 38546
= 388 8058
imp 38548 89
all 38549
imp 38550 89
imp 38551 89
imp 8056 38552
imp 38553 89
imp 38408 38554
imp 19705 38555
all 38556
spec 38557 5 3969
spec 38547 1 38558
mp 828 38559 3969
imp 2967 38538
imp 38531 38561
imp 37222 38408
imp 19705 38563
all 38564
spec 38565 5 3969
spec 38562 1 38566
mp 828 38567 3969
mp 8065 38568 3969
mp 38126 38560 38569
intro 38570
= 25 657
imp 38572 89
all 38573
imp 38574 89
spec 37317 388 37318
spec 37320 388 37321
mp 938 38577 3969
mp 38575 38576 38578
mp 38527 38579 3969
mp 828 38571 38580
mp 38018 3969 38581
intro 38582
* 6 835
s 38584
= 179 38585
imp 38586 89
all 38587
imp 38588 89
* 1 38585
+ 38590 17
= 137 38591
imp 38592 89
all 38593
imp 38594 89
imp 38595 89
imp 38589 38596
imp 38597 89
subst 1271 5 388 3969 4686
* 934 868
s 38600
= 7 38601
imp 38602 89
all 38603
imp 38604 89
* 1 38601
+ 38606 5
= 2951 38607
imp 38608 89
all 38609
imp 38610 89
imp 38611 89
imp 38605 38612
imp 38613 89
= 137 5364
imp 38615 89
all 38616
imp 38617 89
imp 38618 89
imp 5362 38619
imp 38620 89
= 707 38601
imp 38622 89
all 38623
imp 38624 89
+ 38606 137
= 2951 38626
imp 38627 89
all 38628
imp 38629 89
imp 38630 89
imp 38625 38631
imp 38632 89
* 4326 2951
s 38634
= 3508 38635
imp 38636 89
all 38637
imp 38638 89
* 1 38635
+ 38640 388
= 2958 38641
imp 38642 89
all 38643
imp 38644 89
imp 38645 89
imp 38639 38646
imp 38647 89
= 7 38635
imp 38649 89
all 38650
imp 38651 89
+ 38640 5
= 2958 38653
imp 38654 89
all 38655
imp 38656 89
imp 38657 89
imp 38652 38658
imp 38659 89
imp 38660 20516
imp 38648 38661
* 5150 2958
s 38663
= 179 38664
imp 38665 89
all 38666
imp 38667 89
* 1 38664
+ 38669 17
= 2817 38670
imp 38671 89
all 38672
imp 38673 89
imp 38674 89
imp 38668 38675
imp 38676 89
= 7 38664
imp 38678 89
all 38679
imp 38680 89
+ 38669 5
= 2817 38682
imp 38683 89
all 38684
imp 38685 89
imp 38686 89
imp 38681 38687
imp 38688 89
imp 38689 114
imp 38677 38690
all 38691
= 179 5171
imp 38693 89
all 38694
imp 38695 89
+ 5176 17
= 2815 38697
imp 38698 89
all 38699
imp 38700 89
imp 38701 89
imp 38696 38702
imp 38703 89
imp 5184 114
imp 38704 38705
all 38706
all 38707
= 3041 611
imp 38709 89
all 38710
imp 38711 89
imp 38712 89
imp 609 38713
imp 38714 89
= 3041 762
imp 38716 89
all 38717
imp 38718 89
imp 38719 89
imp 761 38720
imp 38721 89
imp 38722 114
imp 38715 38723
all 38724
all 38725
all 38726
spec 775 868 3969
spec 38727 835 38728
spec 38708 388 38729
spec 38692 122 38730
spec 38662 1 38731
mp 38633 38732 3969
mp 38614 38733 3969
subst 38621 122 1 38734 3969
intro 38735
* 6 2951
s 38737
= 179 38738
imp 38739 89
all 38740
imp 38741 89
* 1 38738
+ 38743 17
= 2958 38744
imp 38745 89
all 38746
imp 38747 89
imp 38748 89
imp 38742 38749
imp 38750 89
subst 2338 388 5 38599 20617
subst 38751 5 388 38752 3969
mp 38614 38736 38753
subst 38598 388 5 38599 38754
mp 38018 3969 38755
intro 38756
mp 38527 38583 38757
intro 38758
dne 38759
intro 38760
intro 38761
gen 38762
gen 38763
mp 38325 38526 38764
intro 38765
intro 38766
mp 38344 3969 3969
intro 38768
intro 38769
mp 38346 3969 38770
intro 38771
dne 38772
mp 38344 38767 38773
intro 38774
mp 38340 3969 3969
intro 38776
intro 38777
mp 38346 3969 38778
intro 38779
dne 38780
mp 38340 38775 38781
intro 38782
mp 38347 38783 3969
mp 38525 3969 38784
intro 38785
gen 38786
mp 38349 38518 38787
intro 38788
dne 38789
mp 38328 3969 38790
intro 38791
gen 38792
mp 38304 38321 38793
intro 38794
dne 38795
mp 38302 3969 38796
intro 38797
gen 38798
mp 38233 38295 38799
intro 38800
dne 38801
intro 38802
imp 196 118
imp 32121 38804
spec 134 203 38475
spec 38805 17 38806
spec 112 1 3969
mp 112 38807 38808
mp 296 38809 3969
mp 459 38803 38810
intro 38811
intro 38812
gen 38813
mp 38248 38294 38814
mp 38236 38239 38815
intro 38816
intro 38817
intro 38818
gen 38819
gen 38820
gen 38821
gen 38822
mp 809 38227 38823
intro 38824
+ 619 5
= 38826 388
imp 38827 89
all 38828
imp 38829 89
imp 38830 89
imp 761 38831
imp 38832 89
+ 619 17
= 38834 388
imp 38835 89
all 38836
imp 38837 89
imp 38838 89
imp 609 38839
imp 38840 89
= 810 2994
imp 38842 89
all 38843
imp 38844 89
* 2994 1
+ 38846 122
= 38847 657
imp 38848 89
all 38849
imp 38850 89
imp 38851 89
imp 38845 38852
imp 38853 89
+ 38846 5
= 38855 657
imp 38856 89
all 38857
imp 38858 89
imp 38859 89
imp 2998 38860
imp 38861 89
imp 38862 1352
imp 38854 38863
* 3160 1
+ 38865 17
= 38866 664
imp 38867 89
all 38868
imp 38869 89
imp 38870 89
imp 38356 38871
imp 38872 89
+ 38865 5
= 38874 664
imp 38875 89
all 38876
imp 38877 89
imp 38878 89
imp 3164 38879
imp 38880 89
imp 38881 114
imp 38873 38882
all 38883
= 732 835
imp 38885 89
all 38886
imp 38887 89
imp 38888 89
imp 731 38889
imp 38890 89
= 280 835
imp 38892 89
all 38893
imp 38894 89
imp 38895 89
imp 278 38896
imp 38897 89
imp 38898 114
imp 38891 38899
all 38900
all 38901
spec 751 137 3969
spec 38902 373 38903
spec 38884 5 38904
spec 38864 1 38905
imp 3007 38862
* 659 1
+ 38908 5
= 38909 664
imp 38910 89
all 38911
imp 38912 89
imp 38913 89
imp 663 38914
imp 38915 89
imp 673 38916
all 38917
= 835 380
imp 38919 89
all 38920
imp 38921 89
imp 38922 89
imp 378 38923
imp 38924 89
= 475 835
imp 38926 89
all 38927
imp 38928 89
imp 38929 89
imp 378 38930
imp 38931 89
imp 38925 38932
all 38933
all 38934
spec 756 137 3969
spec 38935 122 38936
spec 38918 17 38937
spec 38907 5 38938
mp 618 38939 3969
mp 38841 38906 38940
spec 38907 1 38938
mp 769 38942 3969
mp 38833 38941 38943
intro 38944
intro 38945
gen 38946
gen 38947
gen 38948
gen 38949
gen 38950
mp 776 38825 38951
intro 38952
mp 378 3969 3969
intro 38954
intro 38955
mp 386 3969 38956
intro 38957
dne 38958
mp 378 3969 38959
mp 384 3969 3969
intro 38961
intro 38962
mp 386 3969 38963
intro 38964
dne 38965
spec 38836 1 3969
* 577 5
+ 38968 17
= 38969 1
subst 3277 137 380 3969 20752
= 38969 42
= 619 610
spec 66 374 3969
spec 38973 1 38974
refl 475
law 38976
subst 38972 474 379 38975 38977
subst 38970 380 137 38971 38978
mp 476 38967 38979
intro 38980
mp 38838 3969 38981
intro 38982
gen 38983
mp 383 38966 38984
intro 38985
dne 38986
mp 479 38960 38987
intro 38988
intro 38989
gen 38990
gen 38991
gen 38992
gen 38993
mp 757 38953 38994
intro 38995
imp 718 89
all 38997
+ 713 17
= 714 38999
= 18856 21263
= 137 122
imp 39001 39002
spec 34973 17 34974
spec 39003 713 39004
+ 25489 137
= 39006 1
* 708 1
+ 39008 122
+ 25489 122
= 39009 39010
= 810 708
imp 39012 89
all 39013
imp 39014 89
= 707 934
imp 39016 89
all 39017
imp 39018 89
+ 2162 122
= 39020 657
+ 39008 137
= 39022 657
imp 39023 214
imp 39021 39024
imp 39019 39025
= 3508 4326
imp 39027 89
all 39028
imp 39029 89
+ 2932 137
= 39031 664
* 934 1
+ 39033 388
= 39034 664
imp 39035 214
imp 39032 39036
imp 39030 39037
all 39038
= 5655 5150
imp 39040 89
all 39041
imp 39042 89
+ 17467 388
= 39044 835
* 4326 1
+ 39046 17
= 39047 835
imp 39048 214
imp 39045 39049
imp 39043 39050
all 39051
all 39052
= 707 5297
imp 39054 89
all 39055
imp 39056 89
+ 5151 122
= 39058 868
* 5150 1
+ 39060 17
= 39061 868
imp 39062 214
imp 39059 39063
imp 39057 39064
all 39065
all 39066
all 39067
all 34904
spec 726 388 3969
spec 39069 137 39070
spec 39068 17 39071
spec 39053 122 39072
spec 39039 1 39073
spec 39026 5 39074
mp 39015 39075 3969
mp 718 39076 3969
mp 715 39077 3969
mp 118 33993 39078
= 3508 934
imp 39080 89
all 39081
imp 39082 89
= 39006 657
= 39009 657
imp 39085 459
imp 39084 39086
imp 39083 39087
= 5655 4326
imp 39089 89
all 39090
imp 39091 89
+ 2932 388
= 39093 664
+ 39033 137
= 39095 664
imp 39096 214
imp 39094 39097
imp 39092 39098
all 39099
= 6742 5150
imp 39101 89
all 39102
imp 39103 89
+ 17467 657
= 39105 835
imp 39106 39049
imp 39104 39107
all 39108
all 39109
spec 39068 122 39071
spec 39110 17 39111
spec 39100 5 39112
spec 39088 1 39113
mp 712 39114 3969
mp 715 39115 3969
mp 718 39116 3969
mp 214 39079 39117
subst 1271 5 1 39118 4686
subst 260 1 5 39119 4708
refl 38999
law 39121
subst 39011 5 1 39120 39122
= 1 39020
refl 717
law 39125
subst 39124 717 388 3969 39126
subst 20632 717 38999 39123 39127
subst 39007 388 38999 39128 3969
mp 39000 39005 39129
mp 33395 3969 39130
intro 39131
gen 39132
mp 38998 3969 39133
intro 39134
dne 39135
mp 37 3969 39136
intro 39137
gen 39138
mp 735 3969 39139
intro 39140
dne 39141
intro 39142
mp 743 3969 3969
intro 39144
intro 39145
mp 745 3969 39146
intro 39147
dne 39148
mp 743 39143 39149
intro 39150
mp 278 3969 3969
intro 39152
intro 39153
mp 745 3969 39154
intro 39155
dne 39156
mp 278 39151 39157
intro 39158
mp 746 39159 3969
intro 39160
mp 736 3969 3969
intro 39162
intro 39163
mp 738 3969 39164
intro 39165
dne 39166
mp 736 39161 39167
intro 39168
mp 731 3969 3969
intro 39170
intro 39171
mp 738 3969 39172
intro 39173
dne 39174
mp 731 39169 39175
intro 39176
mp 739 39177 3969
intro 39178
intro 39179
gen 39180
gen 39181
gen 39182
gen 39183
mp 752 38996 39184
intro 39185
s 39006
+ 39187 1
= 39188 39006
imp 39189 89
all 39190
imp 39191 89
spec 191 714 3969
+ 39020 1
= 39194 39006
imp 39195 89
all 39196
imp 39197 89
= 39188 39020
imp 39199 89
all 39200
imp 39201 89
+ 19289 388
s 39203
+ 39204 1
+ 30728 137
= 39205 39206
imp 39207 89
all 39208
imp 39209 89
+ 39206 1
= 39211 5
imp 39212 89
all 39213
imp 39214 89
= 39205 5
imp 39216 89
all 39217
imp 39218 89
imp 39215 39219
imp 39210 39220
* 4326 137
+ 39222 657
s 39223
+ 39224 1
= 39225 17
imp 39226 89
all 39227
imp 39228 89
= 39225 5
imp 39230 89
all 39231
imp 39232 89
imp 118 39233
imp 39229 39234
all 39235
s 714
spec 135 39237 3969
spec 39236 717 39238
spec 39221 714 39239
+ 25489 708
+ 39241 1
= 39242 39020
imp 39243 89
all 39244
imp 39245 89
= 39188 39241
imp 39247 89
all 39248
imp 39249 89
+ 19289 934
= 39205 39251
imp 39252 89
all 39253
imp 39254 89
+ 39251 1
= 39256 5
imp 39257 89
all 39258
imp 39259 89
imp 39260 39219
imp 39255 39261
+ 713 706
spec 39236 39263 39238
spec 39262 717 39264
+ 25489 706
+ 39266 1
= 39267 39241
imp 39268 89
all 39269
imp 39270 89
= 39188 39266
imp 39272 89
all 39273
imp 39274 89
+ 19289 708
= 39205 39276
imp 39277 89
all 39278
imp 39279 89
+ 39276 1
= 39281 5
imp 39282 89
all 39283
imp 39284 89
imp 39285 39219
imp 39280 39286
+ 713 274
spec 39236 39288 39238
spec 39287 39263 39289
= 39237 39288
= 39187 1
imp 39292 39219
spec 120 39237 3969
spec 39293 39288 39294
= 1 39266
addS 713 122
law 39297
refl 39288
law 39299
subst 39296 39288 39237 39298 39300
mp 39291 39295 39301
mp 39275 39290 39302
= 30716 25489
imp 39304 89
all 39305
imp 39306 89
+ 19289 1
= 39308 19289
imp 39309 89
all 39310
imp 39311 89
+ 19289 5
= 39281 39313
imp 39314 89
all 39315
imp 39316 89
imp 20564 39317
imp 39312 39318
+ 39222 1
= 39320 39222
imp 39321 89
all 39322
imp 39323 89
+ 39222 17
+ 39325 1
+ 39222 5
= 39326 39327
imp 39328 89
all 39329
imp 39330 89
imp 118 39331
imp 39324 39332
all 39333
+ 37452 1
= 39335 122
imp 39336 89
all 39337
imp 39338 89
+ 37452 17
+ 39340 1
= 39341 145
imp 39342 89
all 39343
imp 39344 89
imp 118 39345
imp 39339 39346
all 39347
all 39348
spec 154 713 3969
spec 39349 713 39350
spec 39334 274 39351
spec 39319 706 39352
spec 102 713 3969
mp 39307 39353 39354
mp 712 39355 3969
mp 39271 39303 39356
mp 39250 39265 39357
+ 2162 1
= 39359 39020
imp 39360 89
all 39361
imp 39362 89
= 39242 2162
imp 39364 89
all 39365
imp 39366 89
= 39256 30728
imp 39368 89
all 39369
imp 39370 89
= 30729 5
imp 39372 89
all 39373
imp 39374 89
imp 39375 39260
imp 39371 39376
+ 39222 4326
+ 39378 1
= 39379 17
imp 39380 89
all 39381
imp 39382 89
= 39379 5
imp 39384 89
all 39385
imp 39386 89
imp 118 39387
imp 39383 39388
all 39389
spec 135 39263 3969
spec 39390 716 39391
spec 39377 717 39392
* 708 178
+ 39394 1
= 39395 2162
imp 39396 89
all 39397
imp 39398 89
= 39242 39394
imp 39400 89
all 39401
imp 39402 89
* 934 274
= 39256 39404
imp 39405 89
all 39406
imp 39407 89
+ 39404 1
= 39409 5
imp 39410 89
all 39411
imp 39412 89
imp 39413 39260
imp 39408 39414
* 706 6
spec 39390 39416 39391
spec 39415 716 39417
= 39263 39416
= 39241 1
imp 39420 39260
spec 120 39263 3969
spec 39421 39416 39422
= 1 39394
mulS 706 5
law 39425
refl 39416
law 39427
subst 39424 39416 39263 39426 39428
mp 39419 39423 39429
mp 39403 39418 39430
= 39409 2932
imp 39432 89
all 39433
imp 39434 89
imp 19052 39435
imp 8040 39436
= 31940 17467
imp 39438 89
all 39439
imp 39440 89
imp 118 39441
imp 8044 39442
all 39443
= 6582 122
imp 39445 89
all 39446
imp 39447 89
* 5150 17
+ 39449 1
= 39450 158
imp 39451 89
all 39452
imp 39453 89
imp 118 39454
imp 39448 39455
all 39456
all 39457
spec 167 706 3969
spec 39458 706 39459
spec 39444 6 39460
spec 39437 1 39461
mp 17775 39462 22122
mp 196 39463 3969
mp 39399 39431 39464
mp 39367 39393 39465
= 717 717
spec 39361 17 3969
mp 39467 39468 39126
intro 39469
mp 39363 39466 39470
mp 39246 39358 39471
mp 39202 39240 39472
= 717 714
= 39020 1
imp 39475 39215
spec 120 717 3969
spec 39476 714 39477
= 1 39006
refl 714
law 39480
subst 39479 714 388 3969 39481
subst 39475 388 714 39482 3969
mp 39474 39478 39483
mp 39198 39473 39484
mp 39192 39193 39485
intro 39486
mp 196 39487 32248
intro 39488
dne 39489
intro 39490
intro 39491
intro 39492
gen 39493
gen 39494
gen 39495
gen 39496
gen 39497
gen 39498
mp 727 39186 39499
intro 39500
mp 214 31342 36549
imp 1352 131
spec 120 5 3969
spec 39503 1 39504
subst 260 1 5 3969 4708
mp 114 39505 39506
mp 118 3969 39507
intro 39508
mp 1748 39502 39509
intro 39510
gen 39511
gen 39512
mp 705 39501 39513
intro 39514
+ 5 379
= 39516 137
spec 38470 379 3969
* 5 577
+ 17 39519
= 39520 1
spec 26535 379 26536
subst 39521 380 137 38971 39522
mp 39517 39518 39523
intro 39524
mp 38472 3969 39525
intro 39526
gen 39527
mp 383 38966 39528
intro 39529
dne 39530
intro 39531
gen 39532
gen 39533
gen 39534
gen 39535
mp 702 39515 39536
intro 39537
s 34928
* 39539 1
* 2994 17
s 39541
= 39540 39542
imp 39543 89
all 39544
imp 39545 89
imp 321 39546
all 39547
imp 39548 89
all 39549
imp 214 521
imp 245 39551
all 39552
* 6 657
s 39554
* 39555 1
* 19604 17
s 39557
= 39556 39558
imp 39559 89
all 39560
imp 39561 89
imp 296 39562
all 39563
imp 39564 89
all 39565
imp 39566 89
imp 39553 39567
imp 513 39568
spec 591 17 3969
spec 39569 5 39570
mp 317 39571 3969
mp 645 39572 3969
+ 2999 122
= 5 39574
imp 39575 89
all 39576
imp 39577 89
imp 39578 89
imp 38845 39579
imp 39580 89
imp 844 38018
imp 828 39582
all 39583
all 39584
imp 39585 89
imp 39581 39586
imp 39587 89
imp 39588 89
all 39589
imp 39590 89
s 38968
* 576 388
+ 39593 17
* 39592 39594
+ 388 39595
= 39596 611
imp 39597 89
all 39598
imp 39599 89
imp 39600 89
imp 609 39601
imp 39602 89
* 3160 122
s 39604
* 3159 664
+ 39606 137
* 39605 39607
+ 664 39608
= 39609 666
imp 39610 89
all 39611
imp 39612 89
imp 39613 89
imp 663 39614
imp 39615 89
imp 673 39616
imp 656 39617
all 39618
all 39619
imp 39620 89
imp 39603 39621
imp 39622 89
s 474
* 373 137
+ 39625 5
* 39624 39626
+ 137 39627
spec 39589 39628 3969
= 25 576
imp 39630 89
all 39631
imp 39632 89
spec 30821 373 30822
= 138 576
imp 39635 89
all 39636
imp 39637 89
= 25 137
imp 39639 89
all 39640
imp 39641 89
imp 34186 131
imp 34850 39643
spec 34133 122 34134
spec 39644 373 39645
mp 39642 39646 3969
+ 37039 1
= 39648 576
imp 39649 89
all 39650
imp 39651 89
= 138 37039
imp 39653 89
all 39654
imp 39655 89
* 51 388
= 18928 39657
imp 39658 89
all 39659
imp 39660 89
+ 39657 1
= 39662 5
imp 39663 89
all 39664
imp 39665 89
imp 39666 34186
imp 39661 39667
= 20538 17
imp 39669 89
all 39670
imp 39671 89
imp 118 34854
imp 39672 39673
all 39674
spec 135 122 3969
spec 39675 19588 39676
spec 39668 373 39677
= 122 19588
spec 36425 19588 36426
= 1 37039
refl 19588
law 39682
subst 39681 19588 122 24133 39683
mp 39679 39680 39684
mp 39656 39678 39685
= 39662 713
imp 39687 89
all 39688
imp 39689 89
imp 34186 39690
imp 32980 39691
= 241 708
imp 39693 89
all 39694
imp 39695 89
+ 13730 1
= 39697 2162
imp 39698 89
all 39699
imp 39700 89
imp 118 39701
imp 39696 39702
all 39703
= 39697 158
imp 39705 89
all 39706
imp 39707 89
imp 118 39708
imp 317 39709
all 39710
all 39711
spec 167 51 3969
spec 39712 178 39713
spec 39704 122 39714
spec 39692 122 39715
spec 272 17 3969
mp 32976 39716 39717
spec 102 122 3969
mp 31102 39718 39719
mp 39652 39686 39720
mp 39638 39647 39721
mp 39633 39634 39722
mp 609 3969 39723
* 1 39626
+ 39725 137
* 39726 374
+ 39727 5
= 39628 39728
spec 39598 39726 3969
s 619
* 39731 39594
+ 388 39732
* 1 39594
+ 39734 388
* 39735 577
+ 39736 17
= 39733 39737
s 38846
* 2993 657
+ 39740 5
* 39739 39741
+ 657 39742
* 1 39741
+ 39744 657
* 39745 2994
+ 39746 5
= 39743 39747
all 39748
s 38865
* 3159 17
+ 39751 5
* 39750 39752
+ 17 39753
* 1 39752
+ 39755 17
* 39756 3160
+ 39757 5
= 39754 39758
all 39759
all 39760
spec 604 373 3969
spec 39761 137 39762
spec 39749 5 39763
spec 39738 1 39764
mp 39729 39730 39765
intro 39766
mp 39600 39724 39767
intro 39768
mp 39603 3969 39769
= 38908 39608
imp 39771 89
all 39772
imp 39773 89
* 2739 1
= 39775 5
imp 39776 89
all 39777
imp 39778 89
+ 835 5
= 39780 19660
imp 39781 89
all 39782
imp 39783 89
imp 39784 89
imp 19659 39785
imp 39786 89
imp 39779 39787
imp 19667 39788
+ 39740 122
* 39542 39790
= 179 2800
imp 39792 89
all 39793
imp 39794 89
+ 2805 17
= 868 39796
imp 39797 89
all 39798
imp 39799 89
imp 39800 89
imp 39795 39801
imp 39802 89
* 2800 1
= 39804 5
imp 39805 89
all 39806
imp 39807 89
+ 868 5
= 39809 39796
imp 39810 89
all 39811
imp 39812 89
imp 39813 89
imp 39795 39814
imp 39815 89
imp 39808 39816
imp 39803 39817
all 39818
= 179 4396
imp 39820 89
all 39821
imp 39822 89
+ 4401 17
= 2951 39824
imp 39825 89
all 39826
imp 39827 89
imp 39828 89
imp 39823 39829
imp 39830 89
* 4396 1
= 39832 5
imp 39833 89
all 39834
imp 39835 89
+ 2951 5
= 39837 39824
imp 39838 89
all 39839
imp 39840 89
imp 39841 89
imp 39823 39842
imp 39843 89
imp 39836 39844
imp 39831 39845
all 39846
all 39847
= 2958 611
imp 39849 89
all 39850
imp 39851 89
imp 39852 89
imp 609 39853
imp 39854 89
+ 2958 5
= 39856 611
imp 39857 89
all 39858
imp 39859 89
imp 39860 89
imp 609 39861
imp 39862 89
imp 623 39863
imp 39855 39864
all 39865
all 39866
all 39867
spec 637 657 3969
spec 39868 388 39869
spec 39848 5 39870
spec 39819 1 39871
spec 39789 39791 39872
mp 673 39873 3969
= 38908 39605
imp 39875 89
all 39876
imp 39877 89
* 5211 137
s 39879
= 39775 39880
imp 39881 89
all 39882
imp 39883 89
* 39880 5
= 39775 39885
imp 39886 89
all 39887
imp 39888 89
imp 39884 39889
= 39804 17
imp 39891 89
all 39892
imp 39893 89
= 39804 69
imp 39895 89
all 39896
imp 39897 89
imp 39894 39898
all 39899
spec 444 39539 3969
spec 39900 39542 39901
spec 39890 39790 39902
* 6 664
s 39904
* 39905 1
= 39906 39880
imp 39907 89
all 39908
imp 39909 89
imp 33186 39910
spec 39911 5 3969
mp 656 39912 3969
mp 39878 39903 39913
mp 39774 39874 39914
intro 39915
intro 39916
gen 39917
gen 39918
mp 39620 39770 39919
intro 39920
mp 39623 39629 39921
intro 39922
mp 39591 3969 39923
intro 39924
gen 39925
mp 39550 39573 39926
intro 39927
dne 39928
intro 39929
intro 39930
intro 39931
gen 39932
gen 39933
gen 39934
gen 39935
mp 697 39538 39936
intro 39937
mp 609 3969 3969
intro 39939
intro 39940
mp 617 3969 39941
intro 39942
dne 39943
mp 609 3969 39944
mp 615 3969 3969
intro 39946
intro 39947
mp 617 3969 39948
intro 39949
dne 39950
= 34201 39574
imp 39952 89
all 39953
imp 39954 89
= 38846 17
imp 39956 89
all 39957
+ 664 122
+ 3165 137
= 39959 39960
imp 39961 89
all 39962
imp 39963 89
* 8 2994
+ 39965 122
= 34201 39966
spec 39962 8 3969
* 18 3160
+ 39969 137
= 21263 39970
* 5 2994
+ 39972 122
subst 7285 657 39973 3969 6398
* 17 3160
+ 39975 137
+ 39976 1
= 39977 39970
* 3160 5
= 1 39979
refl 38846
law 39981
subst 39980 38846 17 3969 39982
subst 1252 17 38846 39983 8336
+ 39976 39979
= 39985 1
* 1 18699
* 5 18699
+ 389 122
+ 39988 39989
+ 5 39990
+ 18758 39991
+ 39987 39992
+ 1 39993
= 1 39970
= 39970 1
+ 39988 389
+ 5 39997
+ 18758 39998
+ 39987 39999
+ 1 40000
+ 40001 122
* 388 657
* 5 40003
* 17 40003
+ 40005 18880
+ 17 40006
+ 2069 40007
+ 40004 40008
+ 5 40009
+ 40010 137
= 40011 1
+ 40000 122
+ 1 40013
+ 40009 137
+ 5 40015
= 40016 8
= 40015 1
+ 39999 122
+ 39987 40019
+ 40008 137
+ 40004 40021
+ 40004 1
= 40022 40023
= 40021 1
+ 39998 122
+ 18758 40026
+ 40007 137
+ 2069 40028
= 40029 18841
= 40028 1
+ 39997 122
+ 5 40032
+ 40006 137
+ 17 40034
= 40035 25
+ 40006 1
+ 40005 18919
= 40037 40038
* 657 664
* 122 40040
+ 40041 5
+ 40042 1
+ 40041 8
= 40043 40044
all 40045
spec 23 39988 3969
spec 40046 389 40047
spec 40039 122 40048
refl 40033
law 40050
subst 40036 40032 39990 40049 40051
+ 40007 1
+ 17 40037
= 40053 40054
spec 26133 39997 26134
spec 40055 122 40056
subst 40031 40033 39991 40052 40057
refl 40027
law 40059
subst 40030 40026 39991 40058 40060
+ 40008 1
+ 2069 40053
= 40062 40063
spec 24926 39998 24927
spec 40064 122 40065
subst 40025 40027 39992 40061 40066
refl 40020
law 40068
subst 40024 40019 39992 40067 40069
+ 40009 1
+ 40004 40062
= 40071 40072
* 17 40040
+ 40074 5
+ 40075 1
+ 40074 8
= 40076 40077
all 40078
spec 23 39987 3969
spec 40079 39999 40080
spec 40073 122 40081
subst 40018 40020 39993 40070 40082
refl 40014
law 40084
subst 40017 40013 39993 40083 40085
+ 40010 1
+ 5 40071
= 40087 40088
spec 22 40000 26820
spec 40089 122 40090
subst 40012 40014 39994 40086 40091
= 39970 18856
= 39969 1
+ 18699 388
+ 51 40095
* 13 40096
+ 40003 657
+ 51 40098
* 34059 40099
= 40100 1
+ 39987 18758
+ 1 40102
+ 40103 39998
+ 40004 2069
+ 5 40105
+ 40106 40007
= 40107 1
+ 40102 39998
+ 1 40109
+ 40105 40007
+ 5 40111
= 40112 8
+ 40105 1
+ 40004 18841
= 40114 40115
spec 40079 18758 40080
spec 40116 39998 40117
refl 40110
law 40119
subst 40113 40109 40000 40118 40120
+ 40106 1
+ 5 40114
= 40122 40123
spec 22 40102 26820
spec 40124 39998 40125
subst 40108 40110 40001 40121 40126
* 1 40096
* 5 40096
+ 40128 40129
* 5 40099
* 17 40099
+ 40131 40132
= 40133 1
+ 40103 40129
+ 40106 40132
= 40136 40122
= 40132 1
* 5 40095
+ 24413 40139
* 17 40098
+ 26169 40141
= 40142 1
+ 5 40139
+ 17 40141
= 40145 25
+ 40003 1
* 17 40147
+ 40005 70
= 40148 40149
spec 26191 18699 26192
spec 40150 388 40151
refl 40144
law 40153
subst 40146 40139 39997 40152 40154
+ 1 40141
= 40142 40156
refl 40140
law 40158
subst 40157 24413 5 26175 40159
subst 40143 40144 39998 40155 40160
spec 26187 40095 26193
subst 40138 40140 39998 40161 40162
refl 40135
law 40164
subst 40137 40129 39998 40163 40165
+ 1 40132
= 40133 40167
= 40131 1
* 1 40095
+ 52 40170
* 5 40098
+ 24413 40172
= 40173 1
+ 1 40170
+ 5 40172
= 40176 8
* 5 40147
+ 40004 59
= 40178 40179
spec 73 18699 24423
spec 40180 388 40181
refl 40175
law 40183
subst 40177 40170 40102 40182 40184
+ 1 40172
= 40173 40186
refl 40171
law 40188
subst 40187 52 1 24416 40189
subst 40174 40175 40103 40185 40190
spec 24422 40095 24424
subst 40169 40171 40103 40191 40192
refl 40130
law 40194
subst 40168 40128 40103 40193 40195
subst 40134 40135 40104 40166 40196
* 34059 1
+ 59 70
= 40198 40199
spec 80 1 3969
spec 79 5 40201
spec 40200 40096 40202
subst 40101 40130 40104 40197 40203
subst 40101 40104 40001 40127 40204
* 13 2994
* 34059 3160
= 40207 40198
= 3160 1
+ 40095 51
+ 40098 51
= 40211 1
+ 18699 23266
+ 40003 241
+ 51 40147
= 40214 40215
+ 40040 8
+ 40040 1
+ 5 40218
= 40217 40219
all 40220
spec 34 18699 3969
spec 40221 51 40222
spec 40216 388 40223
+ 18699 23355
+ 657 51
+ 40003 40226
= 40227 40147
spec 35958 51 35959
refl 40225
law 40230
subst 40228 23355 23266 40229 40231
+ 40098 1
+ 40003 20538
= 40233 40234
+ 40040 5
+ 40236 1
= 40237 40217
all 40238
spec 23 18699 3969
spec 40239 388 40240
spec 40235 51 40241
subst 40212 40225 40213 40232 40242
subst 40212 40213 40096 40224 40243
s 40095
= 1 40211
+ 40095 0
s 40247
+ 40098 0
s 40249
= 40250 203
add0 40095
law 40252
refl 40248
law 40254
subst 40251 40247 40095 40253 40255
addS 40095 0
law 40257
subst 40212 40248 40245 40256 40258
refl 40210
law 40260
subst 40246 40210 40245 40259 40261
= 3160 203
= 3159 1
* 23240 388
* 23266 657
= 40266 1
+ 388 18699
spec 35958 18699 35959
+ 39657 18699
+ 24134 40003
+ 1 40003
= 40271 40272
spec 56 388 3969
refl 40270
law 40275
subst 40273 39657 388 40274 40276
* 23266 1
+ 55 989
= 40278 40279
spec 8537 137 8538
spec 40280 388 40281
subst 40267 40270 40268 40277 40282
subst 40267 40268 40095 40269 40283
= 3159 18751
refl 2993
law 40286
subst 40285 706 23240 23374 40287
subst 40264 40265 40095 40284 40288
refl 2994
law 40290
subst 40263 2993 40095 40289 40291
subst 40209 40245 40210 40262 40292
subst 40209 40210 40096 40244 40293
refl 40206
law 40295
subst 40208 2994 40096 40294 40296
= 39969 3165
refl 39965
law 40299
subst 40298 8 13 36315 40300
subst 40094 40206 40097 40297 40301
subst 40094 40097 40001 40205 40302
refl 39966
law 40304
subst 40093 39965 40001 40303 40305
subst 39996 40002 39994 40092 40306
subst 39995 39966 39994 40307 40305
+ 39991 40103
+ 18880 137
+ 40005 40310
+ 17 40311
+ 40312 40106
= 40313 1
+ 18758 39990
+ 39987 40315
+ 1 40316
+ 5 40317
+ 2069 40311
+ 40004 40319
+ 5 40320
+ 17 40321
= 40322 1
+ 5 40316
+ 1 40324
+ 17 40320
+ 5 40326
= 40327 8
= 40326 1
+ 5 40315
+ 39987 40330
+ 17 40319
+ 40004 40332
= 40333 40023
+ 17 18841
+ 2069 25
= 40335 40336
spec 26476 18758 26477
spec 40337 39990 40338
refl 40331
law 40340
subst 40334 40330 39992 40339 40341
+ 17 40023
+ 40004 25
= 40343 40344
spec 26476 39987 26477
spec 40345 40315 40346
subst 40329 40331 39993 40342 40347
refl 40325
law 40349
subst 40328 40324 39993 40348 40350
spec 26476 1 26477
spec 32 40316 40352
subst 40323 40325 39994 40351 40353
+ 39990 40103
+ 5 40355
+ 40311 40106
+ 17 40357
= 40358 25
= 40357 1
+ 18758 39989
+ 39987 40361
+ 1 40362
+ 39988 40363
+ 2069 40310
+ 40004 40365
+ 5 40366
+ 40005 40367
= 40368 1
+ 39988 40362
+ 1 40370
+ 40005 40366
+ 5 40372
= 40373 8
= 40372 1
+ 39988 40361
+ 39987 40376
+ 40005 40365
+ 40004 40378
= 40379 40023
+ 40005 18841
+ 40005 1
+ 2069 40382
= 40381 40383
+ 40041 1
+ 5 40385
= 40044 40386
all 40387
spec 34 39988 3969
spec 40388 18758 40389
spec 40384 39989 40390
refl 40377
law 40392
subst 40380 40376 40315 40391 40393
+ 40005 40023
+ 40004 40382
= 40395 40396
spec 40388 39987 40389
spec 40397 40361 40398
subst 40375 40377 40316 40394 40399
refl 40371
law 40401
subst 40374 40370 40316 40400 40402
+ 40005 8
+ 5 40382
= 40404 40405
spec 40388 1 40389
spec 40406 40362 40407
subst 40369 40371 40317 40403 40408
+ 39989 40103
+ 39988 40410
+ 40310 40106
+ 40005 40412
= 40413 40382
= 40412 1
+ 39987 18801
+ 1 40416
+ 389 40417
+ 40004 18803
+ 5 40419
+ 18880 40420
= 40421 1
+ 389 40416
+ 1 40423
+ 18880 40419
+ 5 40425
= 40426 8
= 40425 1
+ 389 18801
+ 39987 40429
+ 18880 18803
+ 40004 40431
= 40432 40023
+ 18880 18841
+ 2069 18919
= 40434 40435
+ 24957 1
+ 5 40437
= 24960 40438
all 40439
spec 34 389 3969
spec 40440 18758 40441
spec 40436 122 40442
refl 40430
law 40444
subst 40433 40429 40361 40443 40445
+ 18880 40023
+ 40004 18919
= 40447 40448
spec 40440 39987 40441
spec 40449 18801 40450
subst 40428 40430 40362 40446 40451
refl 40424
law 40453
subst 40427 40423 40362 40452 40454
+ 18880 8
+ 5 18919
= 40456 40457
spec 40440 1 40441
spec 40458 40416 40459
subst 40422 40424 40363 40455 40460
+ 122 40103
+ 389 40462
+ 137 40106
+ 18880 40464
= 40465 18919
= 40464 1
+ 122 40102
+ 1 40468
+ 137 40105
+ 5 40470
= 40471 8
= 40470 1
+ 39987 18855
+ 40004 24877
= 40475 40023
refl 40474
law 40477
subst 40476 18855 18801 18859 40478
+ 137 40023
+ 40004 138
= 40480 40481
+ 388 8
+ 5 18928
= 40483 40484
all 40485
spec 34 122 3969
spec 40486 39987 40487
spec 40482 18758 40488
subst 40473 40474 40416 40479 40489
refl 40469
law 40491
subst 40472 40468 40416 40490 40492
spec 40486 1 40487
spec 24871 40102 40494
subst 40467 40469 40417 40493 40495
refl 40463
law 40497
subst 40466 40462 40417 40496 40498
+ 40310 1
+ 18880 138
= 40500 40501
spec 24962 122 24963
spec 40502 40103 40503
subst 40415 40463 40418 40499 40504
subst 40415 40418 40363 40461 40505
refl 40411
law 40507
subst 40414 40410 40363 40506 40508
+ 40311 1
+ 40005 40500
= 40510 40511
spec 40046 39989 40047
spec 40512 40103 40513
subst 40360 40411 40364 40509 40514
subst 40360 40364 40317 40409 40515
refl 40356
law 40517
subst 40359 40355 40317 40516 40518
+ 40312 1
+ 17 40510
= 40520 40521
spec 26133 39990 26134
spec 40522 40103 40523
subst 40314 40356 40318 40519 40524
subst 40314 40318 39994 40354 40525
+ 39991 38846
+ 40312 39979
= 40528 40520
= 39979 1
* 40096 1
* 40099 5
= 40532 1
* 40095 1
+ 55 40534
* 40098 5
+ 354 40536
= 40537 1
+ 1 40534
+ 5 40536
= 40540 8
= 40536 1
* 18699 1
+ 40543 989
* 40003 5
+ 40545 1142
= 40546 1
+ 39987 989
+ 40004 1142
= 40549 40023
refl 40548
law 40551
subst 40550 989 18758 18769 40552
= 40546 24900
= 40545 1
* 137 18758
* 388 2069
= 40557 1
* 23877 388
* 389 1
* 5 989
= 40560 40561
spec 85 137 18763
spec 40562 388 40563
* 1089 388
* 987 657
= 40566 18751
spec 25414 1 25415
refl 40565
law 40569
subst 40567 1089 23877 40568 40570
= 1 40566
* 987 1
* 388 59
= 40573 40574
all 18776
spec 86 137 3969
spec 40576 1 40577
spec 40575 388 40578
subst 40572 40565 40556 40579 40570
subst 40558 40565 40559 40571 40580
subst 40558 40559 39987 40564 40581
* 137 989
* 388 1142
= 40584 989
refl 40583
law 40586
subst 40585 989 18758 18769 40587
* 40003 1
* 388 1144
= 40589 40590
spec 40576 388 40577
spec 40591 1 40592
subst 40555 40583 40556 40588 40593
subst 40555 40556 39987 40582 40594
refl 40544
law 40596
subst 40554 40543 39987 40595 40597
subst 40547 40548 40102 40553 40598
* 40098 1
+ 40589 1144
= 40600 40601
* 40236 1
* 40040 1
+ 40604 59
= 40603 40605
all 40606
spec 80 18699 3969
spec 40607 388 40608
spec 40602 1 40609
subst 40542 40544 40102 40599 40610
refl 40539
law 40612
subst 40541 40534 40102 40611 40613
+ 1 40536
= 40537 40615
refl 40535
law 40617
subst 40616 55 1 24281 40618
subst 40538 40539 40103 40614 40619
* 40099 1
+ 55 40600
= 40621 40622
spec 8537 40095 8538
spec 40623 1 40624
subst 40533 40535 40103 40620 40625
= 39979 64
subst 40627 2994 40096 40294 39982
subst 40530 40531 40103 40626 40628
refl 40527
law 40630
subst 40529 38846 40103 40629 40631
+ 1 39979
= 39985 40633
= 39976 1
= 39976 18856
= 39975 1
= 39975 70
refl 39972
law 40639
subst 40638 2994 40096 40294 40640
subst 40637 40129 39998 40163 40641
refl 39973
law 40643
subst 40636 39972 39998 40642 40644
subst 40635 40026 39991 40058 40645
+ 39973 38846
refl 40647
law 40648
subst 40634 39973 39991 40646 40649
subst 39986 40527 40309 40632 40650
subst 39986 40309 39994 40526 40651
subst 39986 39994 39966 40308 40652
subst 39978 38846 17 39984 40653
subst 39971 39973 657 39974 40654
mp 39967 39968 40655
intro 40656
mp 39964 3969 40657
intro 40658
gen 40659
mp 39958 3969 40660
intro 40661
dne 40662
mp 39955 3969 40663
intro 40664
gen 40665
mp 614 39951 40666
intro 40667
dne 40668
mp 628 39945 40669
intro 40670
intro 40671
intro 40672
gen 40673
gen 40674
gen 40675
gen 40676
gen 40677
mp 638 39938 40678
intro 40679
* 811 1337
+ 122 40681
= 40682 1
* 1 18745
* 1 3237
* 17 24019
* 1 40686
+ 17 3237
+ 5 40688
+ 40687 40689
+ 40685 40690
+ 40684 40691
+ 64 40692
* 5 1337
+ 40694 122
* 40695 706
+ 40696 17
= 1 40697
= 40697 1
+ 40687 40688
+ 40685 40700
+ 40684 40701
+ 64 40702
+ 40703 5
* 5 3235
* 5 18688
* 122 30972
* 5 40707
+ 122 18688
+ 40708 40709
+ 40706 40710
+ 40705 40711
+ 18891 40712
+ 40713 17
= 40714 1
+ 40702 5
+ 64 40716
+ 40712 17
+ 18891 40718
+ 18891 1
= 40719 40720
= 40718 1
+ 40701 5
+ 40684 40723
+ 40711 17
+ 40705 40725
+ 40705 1
= 40726 40727
= 40725 1
+ 40700 5
+ 40685 40730
+ 40710 17
+ 40706 40732
+ 40706 1
= 40733 40734
= 40732 1
+ 40688 5
+ 40687 40737
+ 40709 17
+ 40708 40739
+ 40708 1
= 40740 40741
= 40739 1
+ 5 3237
+ 17 40744
+ 122 25
+ 17 123
= 40746 40747
spec 24872 5 24873
spec 40748 3237 40749
+ 3237 5
+ 17 40751
+ 18688 17
+ 122 40753
= 40754 123
spec 18739 5 18740
refl 40752
law 40757
subst 40755 40751 40744 40756 40758
+ 40709 1
+ 122 18737
= 40760 40761
spec 24889 3237 24890
spec 40762 5 40763
subst 40743 40752 40745 40759 40764
subst 40743 40745 40689 40750 40765
refl 40738
law 40767
subst 40742 40737 40689 40766 40768
+ 40710 1
+ 40708 40760
= 40770 40771
* 137 23954
* 17 40773
+ 40774 5
+ 40775 1
+ 40774 8
= 40776 40777
all 40778
spec 23 40687 3969
spec 40779 40688 40780
spec 40772 5 40781
subst 40736 40738 40690 40769 40782
refl 40731
law 40784
subst 40735 40730 40690 40783 40785
+ 40711 1
+ 40706 40770
= 40787 40788
* 17 18699
+ 40790 5
+ 40791 1
+ 40790 8
= 40792 40793
all 40794
spec 23 40685 3969
spec 40795 40700 40796
spec 40789 5 40797
subst 40729 40731 40691 40786 40798
refl 40724
law 40800
subst 40728 40723 40691 40799 40801
+ 40712 1
+ 40705 40787
= 40803 40804
* 17 942
+ 40806 5
+ 40807 1
+ 40806 8
= 40808 40809
all 40810
spec 23 40684 3969
spec 40811 40701 40812
spec 40805 5 40813
subst 40722 40724 40692 40802 40814
refl 40717
law 40816
subst 40721 40716 40692 40815 40817
+ 40713 1
+ 18891 40803
= 40819 40820
+ 40751 1
+ 3237 8
= 40822 40823
all 40824
spec 23 64 3969
spec 40825 40702 40826
spec 40821 5 40827
subst 40715 40717 40693 40818 40828
= 40697 42
= 40696 1
+ 40685 17
+ 64 40832
* 40833 21271
+ 40706 122
+ 18891 40835
* 40836 23240
= 40837 1
+ 64 40684
+ 40839 40701
+ 18891 40705
+ 40841 1
+ 18891 40727
= 40842 40843
spec 40825 40684 40826
spec 40844 40701 40845
* 64 21271
* 40832 21271
+ 40847 40848
* 18891 23240
* 40835 23240
+ 40850 40851
= 40852 1
+ 40839 40848
+ 40841 40851
= 40855 40842
= 40851 1
+ 40685 40687
+ 40858 40688
+ 40706 40708
+ 40860 1
+ 40706 40741
= 40861 40862
spec 40795 40687 40796
spec 40863 40688 40864
* 40685 21271
* 17 21271
+ 40866 40867
* 40706 23240
* 122 23240
+ 40869 40870
= 40871 1
+ 40858 40867
+ 40860 40870
= 40874 40861
= 40870 1
+ 26169 3237
+ 26766 18688
= 40878 18738
refl 40877
law 40880
subst 40879 26169 17 26771 40881
spec 26783 122 26784
subst 40876 40877 40688 40882 40883
refl 40873
law 40885
subst 40875 40867 40688 40884 40886
+ 1 40870
= 40871 40888
= 40869 1
* 40685 51
* 40685 122
+ 40891 40892
* 40706 51
* 40706 137
+ 40894 40895
= 40896 1
+ 40685 40892
+ 40706 40895
= 40899 40734
= 40895 1
* 3237 122
* 1 40902
* 18688 137
* 5 40904
= 40905 59
* 18688 1
* 122 1089
= 40907 40908
spec 18831 122 18832
spec 40909 122 40910
refl 40903
law 40912
subst 40906 40902 40686 40911 40913
* 40706 1
* 5 40907
= 40915 40916
spec 85 3237 18763
spec 40917 122 40918
subst 40901 40903 40687 40914 40919
refl 40898
law 40921
subst 40900 40892 40687 40920 40922
+ 1 40895
= 40896 40924
spec 53 40685 3969
refl 40893
law 40927
subst 40925 40891 40685 40926 40928
subst 40897 40898 40858 40923 40929
* 40706 241
+ 40894 40915
= 40931 40932
* 40790 8
* 40790 5
* 40790 1
+ 40935 40936
= 40934 40937
all 40938
spec 74 40685 3969
spec 40939 51 40940
spec 40933 122 40941
subst 40890 40893 40858 40930 40942
refl 40868
law 40944
subst 40889 40866 40858 40943 40945
subst 40872 40873 40859 40887 40946
* 40835 1
+ 40915 433
= 40948 40949
* 40791 1
+ 40936 59
= 40951 40952
all 40953
spec 80 40685 3969
spec 40954 17 40955
spec 40950 21271 40956
subst 40857 40868 40859 40947 40957
subst 40857 40859 40701 40865 40958
refl 40854
law 40960
subst 40856 40848 40701 40959 40961
+ 1 40851
= 40852 40963
= 40850 1
* 64 51
* 64 122
+ 40966 40967
* 18891 51
* 18891 137
+ 40969 40970
= 40971 1
+ 64 40967
+ 18891 40970
= 40974 40720
* 18891 1
* 5 70
= 40976 40977
spec 85 5 18763
spec 40978 122 40979
refl 40973
law 40981
subst 40975 40967 40684 40980 40982
+ 1 40970
= 40971 40984
spec 53 64 3969
refl 40968
law 40987
subst 40985 40966 64 40986 40988
subst 40972 40973 40839 40983 40989
* 18891 241
+ 40969 40976
= 40991 40992
* 3237 8
* 3237 5
+ 40995 18893
= 40994 40996
all 40997
spec 74 64 3969
spec 40998 51 40999
spec 40993 122 41000
subst 40965 40968 40839 40990 41001
refl 40849
law 41003
subst 40964 40847 40839 41002 41004
subst 40853 40854 40840 40962 41005
* 40836 1
+ 40976 40948
= 41007 41008
* 40751 1
+ 18893 59
= 41010 41011
all 41012
spec 80 64 3969
spec 41013 40832 41014
spec 41009 21271 41015
subst 40838 40849 40840 41006 41016
subst 40838 40840 40703 40846 41017
* 40833 274
* 40836 706
= 41020 41007
refl 41019
law 41022
subst 41021 274 21271 31896 41023
* 1 706
= 40696 41025
= 40695 1
+ 64 40685
+ 41028 17
+ 18891 40706
+ 41030 1
+ 18891 40734
= 41031 41032
spec 40825 40685 40826
spec 41033 17 41034
= 40695 21263
= 40694 1
* 1 40744
* 5 25
+ 18891 59
= 41039 41040
spec 73 5 24423
spec 41041 3237 41042
= 40694 59
= 1337 1
= 1337 42
refl 594
law 41047
subst 41046 322 3237 25348 41048
subst 41045 40751 40744 40756 41049
refl 597
law 41051
subst 41044 594 40744 41050 41052
subst 41037 41038 41028 41043 41053
refl 598
law 41055
subst 41036 597 41028 41054 41056
subst 41027 41029 40833 41035 41057
refl 599
law 41059
subst 41026 598 40833 41058 41060
subst 40831 41019 40834 41024 41061
subst 40831 40834 40703 41018 41062
refl 600
law 41064
subst 40830 599 40703 41063 41065
subst 40699 40704 40693 40829 41066
subst 40698 600 40693 41067 41065
+ 40687 40744
+ 40685 41069
+ 40684 41070
+ 64 41071
+ 17 41072
+ 17 18688
+ 40708 41074
+ 40706 41075
+ 40705 41076
+ 18891 41077
+ 122 41078
= 41079 1
+ 17 41071
+ 64 41081
+ 122 41077
+ 18891 41083
= 41084 40720
= 41083 1
+ 17 41070
+ 40684 41087
+ 122 41076
+ 40705 41089
= 41090 40727
= 41089 1
+ 17 41069
+ 40685 41093
+ 122 41075
+ 40706 41095
= 41096 40734
= 41095 1
+ 40687 40745
+ 122 41074
+ 40708 41100
= 41101 40741
refl 41099
law 41103
subst 41102 40745 40689 40750 41104
+ 122 40741
+ 40708 123
= 41106 41107
spec 24872 40687 24873
spec 41108 40744 41109
subst 41098 41099 40690 41105 41110
refl 41094
law 41112
subst 41097 41093 40690 41111 41113
+ 122 40734
+ 40706 123
= 41115 41116
spec 24872 40685 24873
spec 41117 41069 41118
subst 41092 41094 40691 41114 41119
refl 41088
law 41121
subst 41091 41087 40691 41120 41122
+ 122 40727
+ 40705 123
= 41124 41125
spec 24872 40684 24873
spec 41126 41070 41127
subst 41086 41088 40692 41123 41128
refl 41082
law 41130
subst 41085 41081 40692 41129 41131
+ 122 40720
+ 18891 123
= 41133 41134
spec 24872 64 24873
spec 41135 41071 41136
subst 41080 41082 40693 41132 41137
= 40682 123
= 40681 1
+ 1 2189
+ 51 41141
* 41142 40744
* 5 137
+ 5 41144
+ 51 41145
* 41146 41074
= 41147 1
+ 40684 40858
+ 64 41149
+ 40744 41150
+ 40705 40860
+ 18891 41152
+ 41074 41153
= 41154 1
+ 40687 3237
+ 40685 41156
+ 40684 41157
+ 64 41158
+ 5 41159
+ 40708 18688
+ 40706 41161
+ 40705 41162
+ 18891 41163
+ 17 41164
= 41165 1
+ 5 41158
+ 64 41167
+ 17 41163
+ 18891 41169
= 41170 40720
= 41169 1
+ 5 41157
+ 40684 41173
+ 17 41162
+ 40705 41175
= 41176 40727
= 41175 1
+ 5 41156
+ 40685 41179
+ 17 41161
+ 40706 41181
= 41182 40734
+ 17 40741
+ 40708 25
= 41184 41185
spec 26476 40687 26477
spec 41186 3237 41187
refl 41180
law 41189
subst 41183 41179 41069 41188 41190
+ 17 40734
+ 40706 25
= 41192 41193
spec 26476 40685 26477
spec 41194 41156 41195
subst 41178 41180 41070 41191 41196
refl 41174
law 41198
subst 41177 41173 41070 41197 41199
+ 17 40727
+ 40705 25
= 41201 41202
spec 26476 40684 26477
spec 41203 41157 41204
subst 41172 41174 41071 41200 41205
refl 41168
law 41207
subst 41171 41167 41071 41206 41208
+ 17 40720
+ 18891 25
= 41210 41211
spec 26476 64 26477
spec 41212 41158 41213
subst 41166 41168 41072 41209 41214
+ 3237 41150
+ 5 41216
+ 18688 41153
+ 17 41218
= 41219 25
= 41218 1
+ 3237 41149
+ 64 41222
+ 18688 41152
+ 18891 41224
= 41225 40720
= 41224 1
+ 3237 40858
+ 40684 41228
+ 18688 40860
+ 40705 41230
= 41231 40727
= 41230 1
+ 3237 40687
+ 40685 41234
+ 18688 40708
+ 40706 41236
= 41237 40734
spec 18739 40687 18740
refl 41235
law 41240
subst 41238 41234 41156 41239 41241
+ 18688 40734
+ 40706 18737
= 41243 41244
+ 18699 8
+ 18699 1
+ 5 41247
= 41246 41248
all 41249
spec 34 3237 3969
spec 41250 40685 41251
spec 41245 40687 41252
subst 41233 41235 41157 41242 41253
refl 41229
law 41255
subst 41232 41228 41157 41254 41256
+ 18688 40727
+ 40705 18737
= 41258 41259
spec 41250 40684 41251
spec 41260 40858 41261
subst 41227 41229 41158 41257 41262
refl 41223
law 41264
subst 41226 41222 41158 41263 41265
+ 18688 40720
+ 18891 18737
= 41267 41268
spec 41250 64 41251
spec 41269 41149 41270
subst 41221 41223 41159 41266 41271
refl 41217
law 41273
subst 41220 41216 41159 41272 41274
+ 41074 1
+ 17 18737
= 41276 41277
spec 26133 3237 26134
spec 41278 41150 41279
subst 41155 41217 41160 41275 41280
subst 41155 41160 41072 41215 41281
* 51 40744
* 41141 40744
+ 41283 41284
* 51 41074
* 41145 41074
+ 41286 41287
= 41288 1
+ 40744 41284
+ 41074 41287
= 41291 41276
= 41287 1
+ 40684 40687
+ 41028 41294
+ 40705 40708
+ 41030 41296
= 41297 1
+ 40685 41294
+ 64 41299
+ 40706 41296
+ 18891 41301
= 41302 40720
+ 40706 40727
+ 40705 40734
= 41304 41305
+ 40790 1
+ 5 41307
= 40793 41308
all 41309
spec 34 40685 3969
spec 41310 40684 41311
spec 41306 40687 41312
refl 41300
law 41314
subst 41303 41299 41149 41313 41315
spec 41033 41294 41034
subst 41298 41300 41150 41316 41317
* 2189 40744
+ 41038 41319
* 5 41074
* 41144 41074
+ 41321 41322
= 41323 1
+ 41028 41319
+ 41030 41322
= 41326 41031
= 41322 1
* 2189 5
* 2189 3237
+ 41329 41330
* 41144 17
* 41144 18688
+ 41332 41333
= 41334 1
+ 40684 41330
+ 40705 41333
= 41337 40727
= 41333 1
* 122 3237
* 1 41340
* 137 18688
* 5 41342
= 41343 59
= 41342 1
* 322 122
* 1336 137
= 41347 23877
refl 41346
law 41349
subst 41348 322 3237 25348 41350
= 1 41347
* 1336 1
* 137 433
= 41353 41354
all 40575
spec 86 122 3969
spec 41356 17 41357
spec 41355 122 41358
subst 41352 41346 41340 41359 41350
subst 41345 41346 40902 41351 41360
subst 41345 40902 40686 40911 41361
refl 41341
law 41363
subst 41344 41340 40686 41362 41364
* 41144 1
* 5 1089
= 41366 41367
spec 85 122 18763
spec 41368 3237 41369
subst 41339 41341 40687 41365 41370
refl 41336
law 41372
subst 41338 41330 40687 41371 41373
+ 1 41333
= 41334 41375
= 41332 1
* 1 158
* 5 156
= 41379 59
refl 41378
law 41381
subst 41380 158 18745 31719 41382
spec 41368 5 41369
subst 41377 41378 40684 41383 41384
refl 41331
law 41386
subst 41376 41329 40684 41385 41387
subst 41335 41336 41294 41374 41388
* 41144 25
+ 41332 41366
= 41390 41391
* 18648 8
* 18648 5
* 18648 1
+ 41394 41395
= 41393 41396
all 41397
spec 74 2189 3969
spec 41398 5 41399
spec 41392 3237 41400
subst 41328 41331 41294 41389 41401
refl 41325
law 41403
subst 41327 41319 41294 41402 41404
+ 1 41322
= 41323 41406
refl 41320
law 41408
subst 41407 41038 41028 41043 41409
subst 41324 41325 41295 41405 41410
* 41145 1
+ 59 41366
= 41412 41413
spec 79 2189 40201
spec 41414 40744 41415
subst 41293 41320 41295 41411 41416
subst 41293 41295 41150 41318 41417
refl 41290
law 41419
subst 41292 41284 41150 41418 41420
+ 1 41287
= 41288 41422
= 41286 1
* 51 3237
+ 354 41425
* 51 18688
+ 13730 41427
= 41428 1
+ 5 41425
+ 17 41427
= 41431 25
spec 56 3237 3969
refl 41430
law 41434
subst 41432 41425 3237 41433 41435
+ 1 41427
= 41428 41437
refl 41426
law 41439
subst 41438 354 5 26289 41440
subst 41429 41430 40744 41436 41441
* 51 25
+ 13730 55
= 41443 41444
spec 8517 5 8518
spec 41445 3237 41446
subst 41424 41426 40744 41442 41447
refl 41285
law 41449
subst 41423 41283 40744 41448 41450
subst 41289 41290 41151 41421 41451
* 41146 1
+ 55 41412
= 41453 41454
spec 8537 41141 8538
spec 41455 40744 41456
subst 41148 41285 41151 41452 41457
subst 41148 41151 41072 41282 41458
* 41142 594
* 41146 1337
= 41461 41453
refl 41460
law 41463
subst 41462 594 40744 41050 41464
* 1 1337
= 40681 41466
= 811 1
+ 41141 51
+ 41145 51
= 41470 1
+ 51 2189
+ 1 41472
spec 27494 2189 27496
+ 2189 51
+ 1 41475
+ 41144 51
+ 5 41477
= 41478 8
+ 41144 1
+ 1 41144
= 41480 41481
spec 15 2189 3969
spec 41482 51 41483
refl 41476
law 41485
subst 41479 41475 41472 41484 41486
+ 41145 1
+ 5 41480
= 41488 41489
spec 22 2189 26820
spec 41490 51 41491
subst 41471 41476 41473 41487 41492
subst 41471 41473 41142 41474 41493
s 41141
= 1 41470
+ 41141 0
s 41497
+ 41145 0
s 41499
= 41500 203
add0 41141
law 41502
refl 41498
law 41504
subst 41501 41497 41141 41503 41505
addS 41141 0
law 41507
subst 41471 41498 41495 41506 41508
refl 41469
law 41510
subst 41496 41469 41495 41509 41511
= 811 203
= 713 1
* 21271 1
* 23240 5
= 41516 1
+ 55 433
+ 354 1087
= 41519 1
+ 1 433
+ 5 1087
= 41522 8
refl 41521
law 41524
subst 41523 433 2189 36266 41525
+ 1 1087
= 41519 41527
refl 41518
law 41529
subst 41528 55 1 24281 41530
subst 41520 41521 41141 41526 41531
spec 31875 1 31876
subst 41517 41518 41141 41532 41533
= 713 64
refl 279
law 41536
subst 41535 274 21271 31896 41537
subst 41514 41515 41141 41534 41538
refl 593
law 41540
subst 41513 279 41141 41539 41541
subst 41468 41495 41469 41512 41542
subst 41468 41469 41142 41494 41543
refl 595
law 41545
subst 41467 593 41142 41544 41546
subst 41140 41460 41143 41465 41547
subst 41140 41143 41072 41459 41548
refl 596
law 41550
subst 41139 595 41072 41549 41551
subst 40683 41073 40693 41138 41552
subst 40683 40693 600 41068 41553
gen 41554
gen 41555
gen 41556
gen 41557
mp 605 40680 41558
intro 41559
imp 296 39546
all 41561
imp 41562 89
all 41563
imp 41564 89
imp 214 41565
all 41566
spec 41566 1 3969
mp 102 41568 31622
intro 41569
imp 278 39546
all 41571
imp 41572 89
all 41573
imp 41574 89
imp 532 41575
imp 41566 41576
all 41577
imp 2737 583
all 41579
imp 41580 89
all 41581
imp 41582 89
imp 107 41583
ind 41566
s 34863
* 41586 1
* 374 0
s 41588
= 41587 41589
imp 41590 89
all 41591
imp 41592 89
imp 2737 41593
all 41594
spec 41581 0 3969
spec 191 1 3969
imp 107 196
imp 372 41598
spec 19719 0 19720
spec 41599 1 41600
mp 2737 41601 3969
mp 107 41602 20391
mp 190 41597 41603
intro 41604
dne 41605
intro 41606
gen 41607
mp 41595 41596 41608
intro 41609
intro 41610
mp 41584 41585 41611
spec 38805 5 38806
mp 112 41613 38808
mp 532 41614 3969
mp 214 3969 41615
= 7 706
imp 41617 89
all 41618
imp 41619 89
* 3160 17
s 41621
= 39556 41622
imp 41623 89
all 41624
imp 41625 89
imp 41620 41626
all 41627
imp 41628 89
all 41629
imp 41630 89
* 537 5
= 41632 39739
imp 41633 89
all 41634
imp 41635 89
imp 41636 89
all 41637
* 659 5
= 41639 39750
imp 41640 89
all 41641
imp 41642 89
imp 41643 89
all 41644
imp 41645 89
imp 321 41646
imp 31102 41647
imp 38352 41648
imp 1470 41649
imp 34858 2337
imp 245 41651
all 41652
* 830 5
s 39775
= 41654 41655
imp 41656 89
all 41657
imp 41658 89
imp 41659 89
all 41660
imp 41661 89
imp 532 41662
imp 38472 41663
imp 41653 41664
imp 33169 41665
all 41666
imp 517 20662
imp 245 41668
all 41669
* 863 5
* 2893 1
s 41672
= 41671 41673
imp 41674 89
all 41675
imp 41676 89
imp 41677 89
all 41678
imp 41679 89
imp 532 41680
imp 528 41681
imp 41670 41682
imp 33220 41683
all 41684
all 41685
spec 553 122 3969
spec 41686 17 41687
spec 41667 17 41688
spec 41650 5 41689
mp 513 41690 3969
mp 524 41691 3969
mp 31098 41692 31133
mp 885 41693 3969
* 5211 17
s 41695
= 39906 41696
imp 41697 89
all 41698
imp 41699 89
imp 2891 41700
all 41701
imp 41702 89
all 41703
imp 41704 89
* 38585 1
* 5358 17
s 41707
= 41706 41708
imp 41709 89
all 41710
imp 41711 89
imp 17452 41712
all 41713
imp 41714 89
all 41715
imp 41716 89
* 137 41696
+ 41718 17
* 5211 41719
s 41720
= 39906 41721
imp 41722 89
all 41723
imp 41724 89
imp 2891 41725
all 41726
* 17 39739
+ 41728 1
spec 41715 41729 3969
* 863 1
= 41731 5
imp 41732 89
all 41733
imp 41734 89
s 39979
* 39605 41736
* 122 41736
+ 41738 5
* 3160 41739
s 41740
= 1 41721
* 5211 1
s 41743
* 137 41744
+ 41745 1
* 5211 41746
s 41747
* 39880 41744
= 41748 41749
* 5358 1
s 41751
* 5 41752
+ 41753 1
* 5358 41754
s 41755
* 5358 5
s 41757
* 41758 41752
= 41756 41759
all 41760
spec 564 3160 3969
spec 41761 122 41762
spec 41750 5 41763
refl 41741
law 41765
subst 41742 41741 41737 41764 41766
imp 2489 89
* 39880 41696
= 39906 41769
imp 41770 89
all 41771
imp 41772 89
* 5358 388
s 41774
= 41731 41775
imp 41776 89
all 41777
imp 41778 89
* 41775 5
= 41731 41780
imp 41781 89
all 41782
imp 41783 89
imp 41779 41784
= 39832 17
imp 41786 89
all 41787
imp 41788 89
= 39832 69
imp 41790 89
all 41791
imp 41792 89
imp 41789 41793
all 41794
* 203 657
s 41796
spec 444 41797 3969
spec 41795 39605 41798
spec 41785 41736 41799
= 41706 41775
imp 41801 89
all 41802
imp 41803 89
imp 33186 41804
spec 41805 1 3969
spec 219 137 31341
spec 446 137 29371
mp 2891 41808 3969
mp 37825 41807 41809
mp 41768 41810 3969
mp 1345 41806 41811
mp 39910 41800 41812
mp 41773 3969 41813
intro 41814
* 5358 122
s 41816
* 41775 41817
= 41706 41818
imp 41819 89
all 41820
imp 41821 89
subst 260 1 137 3969 4708
* 934 835
s 41824
* 41825 1
= 41826 5
imp 41827 89
all 41828
imp 41829 89
* 41736 39605
= 1 41769
* 39880 1
* 1 39880
= 41833 41834
spec 66 39605 3969
spec 41835 41736 41836
refl 41737
law 41838
subst 41832 41737 41831 41837 41839
* 37661 1
= 41841 41696
imp 41842 89
all 41843
imp 41844 89
= 41826 41817
imp 41846 89
all 41847
imp 41848 89
* 41817 5
= 41826 41850
imp 41851 89
all 41852
imp 41853 89
imp 41849 41854
* 4326 868
s 41856
* 41857 1
= 41858 17
imp 41859 89
all 41860
imp 41861 89
= 41858 69
imp 41863 89
all 41864
imp 41865 89
imp 41862 41866
all 41867
spec 444 37632 3969
spec 41868 41736 41869
spec 41855 39605 41870
* 37632 17
= 41872 41736
spec 41843 17 3969
mp 41873 41874 3969
intro 41875
mp 41845 41871 41876
subst 41830 41831 41737 41840 41877
subst 41822 137 1 41823 41878
mp 41773 3969 41879
intro 41880
mp 41768 41815 41881
intro 41882
dne 41883
subst 41735 41737 41741 41767 41884
intro 41885
gen 41886
mp 41727 41730 41887
intro 41888
mp 41717 3969 41889
intro 41890
gen 41891
mp 41635 3969 41892
intro 41893
dne 41894
mp 41705 3969 41895
intro 41896
gen 41897
mp 41638 41694 41898
intro 41899
dne 41900
mp 41631 3969 41901
intro 41902
gen 41903
mp 41564 41616 41904
intro 41905
dne 41906
intro 41907
intro 41908
gen 41909
mp 41578 41612 41910
mp 41567 41570 41911
intro 41912
intro 41913
gen 41914
gen 41915
mp 592 41560 41916
intro 41917
* 17 31675
+ 41919 5
* 122 41920
s 41921
= 41922 1
* 5 986
* 1 41924
+ 6474 18891
+ 41925 41926
+ 51 41927
s 322
* 41929 31675
= 1 41930
= 41930 1
+ 51 18891
+ 51 6474
* 41933 41934
+ 51 3237
* 41936 31709
= 41937 1
+ 41925 18891
+ 41934 41939
* 5 40686
+ 41941 3237
+ 31709 41942
= 41943 1
+ 6474 41939
+ 51 41945
+ 18745 41942
+ 51 41947
= 41948 241
+ 41941 1
+ 18745 41950
+ 18745 1
+ 41941 41952
= 41951 41953
+ 3235 8
+ 5 31713
= 41955 41956
all 41957
spec 34 6474 3969
spec 41958 41925 41959
spec 41954 18891 41960
refl 41946
law 41962
subst 41949 41945 41927 41961 41963
+ 31709 1
+ 51 41952
= 41965 41966
spec 4835 6474 4836
spec 41967 41939 41968
subst 41944 41946 41928 41964 41969
* 51 41934
* 18891 41934
+ 41971 41972
* 51 31709
* 3237 31709
+ 41974 41975
= 41976 1
+ 41934 41972
+ 31709 41975
= 41979 41965
= 41975 1
+ 18891 41925
+ 3237 1
+ 1 3237
= 41983 41984
spec 15 18891 3969
spec 41985 41925 41986
* 18891 6474
+ 40969 41988
* 3237 51
* 3237 18745
+ 41990 41991
= 41992 1
+ 18891 41988
+ 3237 41991
= 41995 41983
= 41991 1
* 1 986
* 5 41998
* 5 24019
* 17 42000
= 42001 1
* 64 986
spec 40978 986 40979
* 59 986
* 69 24019
* 1 24019
= 42006 42007
refl 42005
law 42009
subst 42008 59 64 30876 42010
= 1 42006
spec 18896 1 18897
spec 84 986 42013
subst 42012 42005 41999 42014 42010
subst 42002 42005 42003 42011 42015
subst 42002 42003 41925 42004 42016
* 17 6474
* 5 42018
* 122 18745
* 17 42020
= 42021 70
= 42020 1
* 6474 17
spec 18815 17 18816
* 70 17
* 158 122
= 42027 2189
refl 42026
law 42029
subst 42028 70 6474 18791 42030
= 1 42027
spec 18827 17 18833
subst 42032 42026 42018 42033 42030
subst 42023 42026 42024 42031 42034
subst 42023 42024 41998 42025 42035
refl 42019
law 42037
subst 42022 42018 41998 42036 42038
spec 18895 6474 18898
subst 41997 42019 41999 42039 42040
subst 41997 41999 41925 42017 42041
refl 41994
law 42043
subst 41996 41988 41925 42042 42044
+ 1 41991
= 41992 42046
spec 53 18891 3969
refl 41989
law 42049
subst 42047 40969 18891 42048 42050
subst 41993 41994 41982 42045 42051
* 3237 241
+ 41990 18893
= 42053 42054
* 18688 8
* 18688 5
+ 42057 40907
= 42056 42058
all 42059
spec 74 18891 3969
spec 42060 51 42061
spec 42055 6474 42062
subst 41981 41989 41982 42052 42063
subst 41981 41982 41939 41987 42064
refl 41978
law 42066
subst 41980 41972 41939 42065 42067
+ 1 41975
= 41976 42069
= 41974 1
* 51 6474
+ 1639 42072
* 51 18745
+ 1639 42074
= 42075 1
+ 51 42072
+ 51 42074
= 42078 241
spec 56 6474 3969
refl 42077
law 42081
subst 42079 42072 6474 42080 42082
+ 1 42074
= 42075 42084
refl 42073
law 42086
subst 42085 1639 51 8501 42087
subst 42076 42077 41934 42083 42088
spec 8513 6474 8519
subst 42071 42073 41934 42089 42090
refl 41973
law 42092
subst 42070 41971 41934 42091 42093
subst 41977 41978 41940 42068 42094
* 41936 1
+ 55 18893
= 42096 42097
spec 8537 18891 8538
spec 42098 41934 42099
subst 41938 41973 41940 42095 42100
subst 41938 41940 41928 41970 42101
* 41933 555
* 41936 31675
= 42104 42096
= 31675 1
+ 6474 51
+ 1 18745
= 41952 42108
spec 15 6474 3969
spec 42109 51 42110
s 6474
= 1 31712
= 31712 1
+ 6474 0
s 42115
= 31730 203
add0 6474
law 42118
refl 42116
law 42120
subst 42117 42115 6474 42119 42121
addS 6474 0
law 42123
subst 42114 42116 42112 42122 42124
refl 42107
law 42126
subst 42113 42107 42112 42125 42127
= 31675 203
refl 555
law 42130
subst 42129 70 6474 18791 42131
subst 42106 42112 42107 42128 42132
subst 42106 42107 41934 42111 42133
refl 42103
law 42135
subst 42105 555 41934 42134 42136
* 1 31675
= 41930 42138
= 41929 1
+ 18891 51
spec 41985 51 41986
s 18891
+ 3237 51
= 1 42144
= 42144 1
+ 18891 0
s 42147
+ 3237 0
s 42149
= 42150 203
add0 18891
law 42152
refl 42148
law 42154
subst 42151 42147 18891 42153 42155
addS 18891 0
law 42157
subst 42146 42148 42143 42156 42158
refl 42141
law 42160
subst 42145 42141 42143 42159 42161
= 41929 203
refl 560
law 42164
subst 42163 69 18891 18903 42165
subst 42140 42143 42141 42162 42166
subst 42140 42141 41933 42142 42167
refl 561
law 42169
subst 42139 560 41933 42168 42170
subst 41932 42103 41935 42137 42171
subst 41932 41935 41928 42102 42172
subst 41931 561 41928 42173 42170
+ 41927 51
+ 18745 3237
+ 41941 42176
+ 42177 51
= 42178 1
+ 51 41926
+ 41925 42180
+ 41941 241
+ 51 41950
= 42182 42183
* 17 40707
+ 42185 8
+ 42185 1
+ 5 42187
= 42186 42188
all 42189
spec 34 41925 3969
spec 42190 51 42191
spec 42184 41926 42192
+ 41926 51
+ 41925 42194
+ 42176 51
+ 41941 42196
= 42197 41950
= 42196 1
+ 6474 41933
+ 18745 241
= 42201 41966
spec 41958 51 41959
spec 42202 18891 42203
+ 6474 42141
+ 18745 42144
= 42206 41952
refl 42205
law 42208
subst 42207 42141 41933 42142 42209
+ 42176 1
+ 18745 41983
= 42211 42212
+ 3235 5
+ 42214 1
= 42215 41955
all 42216
spec 23 6474 3969
spec 42217 18891 42218
spec 42213 51 42219
subst 42199 42205 42200 42210 42220
subst 42199 42200 42180 42204 42221
refl 42195
law 42223
subst 42198 42194 42180 42222 42224
+ 42177 1
+ 41941 42211
= 42226 42227
+ 42185 5
+ 42229 1
= 42230 42186
all 42231
spec 23 41925 3969
spec 42232 41926 42233
spec 42228 51 42234
subst 42179 42195 42181 42225 42235
subst 42179 42181 41928 42193 42236
s 41927
= 1 42178
+ 41927 0
s 42240
+ 42177 0
s 42242
= 42243 203
add0 41927
law 42245
refl 42241
law 42247
subst 42244 42240 41927 42246 42248
addS 41927 0
law 42250
subst 42179 42241 42238 42249 42251
refl 42175
law 42253
subst 42239 42175 42238 42252 42254
= 41922 203
= 41921 1
* 1 18891
+ 42258 5
+ 1 42259
* 17 42260
* 5 3237
+ 42262 17
+ 5 42263
* 122 42264
= 42265 1
* 17 42259
+ 70 42267
* 122 42263
+ 158 42269
= 42270 1
+ 6474 42267
+ 18745 42269
= 42273 41952
= 42269 1
* 17 42258
+ 42276 69
* 122 42262
+ 42278 322
= 42279 1
+ 41925 69
+ 41941 322
= 42282 41950
refl 42281
law 42284
subst 42283 69 18891 18903 42285
+ 1 322
= 42279 42287
= 42278 1
* 17 18891
* 1 42290
* 5 41340
= 42292 59
= 41340 1
* 18891 17
spec 18895 17 18898
* 69 17
= 41346 2189
refl 42297
law 42299
subst 42298 69 18891 18903 42300
= 1 41346
spec 18910 17 18911
subst 42302 42297 42290 42303 42300
subst 42294 42297 42295 42301 42304
subst 42294 42295 41924 42296 42305
refl 42291
law 42307
subst 42293 42290 41924 42306 42308
* 6474 18891
spec 18815 18891 18816
* 70 18891
* 158 3237
= 42313 40685
refl 42312
law 42315
subst 42314 70 6474 18791 42316
= 1 42313
spec 18827 18891 18833
subst 42318 42312 42276 42319 42316
subst 42289 42312 42310 42317 42320
subst 42289 42310 42291 42311 42321
subst 42289 42291 41925 42309 42322
refl 42277
law 42324
subst 42288 42276 41925 42323 42325
subst 42280 42281 41939 42286 42326
+ 42262 1
* 122 42328
+ 42278 433
= 42329 42330
spec 18848 42258 18849
spec 42331 5 42332
subst 42275 42277 41939 42327 42333
refl 42272
law 42335
subst 42274 42267 41939 42334 42336
+ 1 42269
= 42270 42338
refl 42268
law 42340
subst 42339 70 6474 18791 42341
subst 42271 42272 41945 42337 42342
spec 18848 1 18849
spec 26190 42259 42344
subst 42266 42268 41945 42343 42345
subst 42266 41945 41927 41961 42346
= 41921 433
= 41920 1
+ 42259 1
+ 42263 5
= 42351 1
+ 42258 13
+ 42262 8
+ 5 42328
= 42354 42355
* 17 18688
+ 42357 8
+ 42357 1
+ 5 42359
= 42358 42360
all 42361
spec 34 42258 3969
spec 42362 1 42363
spec 42356 5 42364
+ 42258 8
+ 42262 18
= 42367 42328
refl 42366
law 42369
subst 42368 8 13 36315 42370
+ 42263 1
+ 42262 25
= 42372 42373
+ 42357 5
+ 42375 1
= 42376 42358
all 42377
spec 23 42258 3969
spec 42378 5 42379
spec 42374 1 42380
subst 42352 42366 42353 42371 42381
subst 42352 42353 42260 42365 42382
= 41920 13
= 41919 1
* 5 41934
* 17 31709
= 42387 1
+ 5 42258
spec 26535 42258 26536
* 5 6474
+ 24413 42391
* 17 18745
+ 26169 42393
= 42394 1
+ 5 42391
+ 17 42393
= 42397 25
= 42393 1
* 64 17
spec 40978 17 40979
* 59 17
* 69 122
= 42403 2189
refl 42402
law 42405
subst 42404 59 64 30876 42406
= 1 42403
spec 84 17 42013
subst 42408 42402 42391 42409 42406
subst 42399 42402 42400 42407 42410
subst 42399 42400 42258 42401 42411
refl 42396
law 42413
subst 42398 42391 42258 42412 42414
+ 1 42393
= 42394 42416
refl 42392
law 42418
subst 42417 24413 5 26175 42419
subst 42395 42396 42389 42415 42420
spec 26187 6474 26193
subst 42388 42392 42389 42421 42422
subst 42388 42389 42259 42390 42423
= 41919 70
refl 556
law 42426
subst 42425 555 41934 42134 42427
subst 42385 42386 42259 42424 42428
refl 557
law 42430
subst 42384 556 42259 42429 42431
subst 42349 42350 42260 42383 42432
refl 558
law 42434
subst 42348 557 42260 42433 42435
subst 42257 42261 41927 42347 42436
refl 559
law 42438
subst 42256 558 41927 42437 42439
subst 41923 42238 42175 42255 42440
subst 41923 42175 41928 42237 42441
subst 41923 41928 561 42174 42442
gen 42443
gen 42444
gen 42445
mp 565 41918 42446
intro 42447
* 19604 5
* 37632 1
s 42450
= 42449 42451
imp 42452 89
all 42453
imp 42454 89
imp 42455 89
all 42456
imp 42457 89
= 58 388
imp 42459 89
all 42460
spec 38351 203 3969
spec 272 1 3969
mp 272 42462 42463
spec 34058 122 34060
+ 203 5
= 42466 17
spec 294 5 3969
+ 6 17
= 42469 1
+ 51 13
+ 178 5
= 1 42472
= 42472 1
+ 2506 5
= 42475 1
+ 51 18
= 42477 241
refl 4833
law 42479
subst 42478 8 13 36315 42480
spec 32474 1 32475
subst 42476 4833 42471 42481 42482
= 42472 13
refl 7
law 42485
subst 42484 6 4831 32530 42486
subst 42474 4832 42471 42483 42487
subst 42473 7 42471 42488 42486
+ 241 5
spec 4834 5 24316
= 42469 42
refl 42466
law 42493
subst 42492 203 241 24356 42494
subst 42470 42490 42471 42491 42495
subst 42470 42471 7 42489 42496
subst 42470 7 17 3969 42497
mp 42467 42468 42498
intro 42499
mp 296 42465 42500
mp 30995 42501 3969
mp 321 42464 42502
* 17541 5
s 41841
= 42504 42505
imp 42506 89
all 42507
imp 42508 89
imp 42509 89
all 42510
imp 42511 89
* 19604 1
* 19603 19603
* 19603 42514
s 42515
= 42513 42516
imp 42517 89
all 42518
= 241 19603
imp 42520 89
all 42521
imp 42522 89
spec 501 533 3969
= 241 713
imp 42525 89
all 42526
imp 42527 89
imp 245 42528
imp 32980 42529
spec 431 178 3969
spec 42530 388 42531
mp 32976 42532 39717
mp 33169 42533 3969
mp 42523 42524 42534
* 708 835
s 42536
* 42537 5
s 41826
= 42538 42539
imp 42540 89
all 42541
imp 42542 89
imp 42543 89
all 42544
imp 42545 89
* 706 17540
* 31280 42547
+ 42548 5
* 17541 42549
= 42550 42505
imp 42551 89
all 42552
imp 42553 89
* 274 19603
* 31674 42555
+ 42556 1
spec 42544 42557 3969
* 19604 42557
* 37632 42556
s 42560
= 42559 42561
spec 42552 42556 3969
= 42550 1
* 19604 42556
+ 42565 42513
* 17541 42548
+ 42567 42504
= 42568 1
+ 42565 42516
* 17540 17540
* 17540 42571
s 42572
+ 42567 42573
= 42574 1
* 658 42556
s 42576
+ 42565 42577
* 2738 42548
s 42579
+ 42567 42580
= 42581 1
+ 19604 658
* 42583 42556
s 42584
+ 17541 2738
* 42586 42548
s 42587
* 1 42548
s 42589
= 42588 42590
= 1 37661
= 37661 1
+ 274 178
* 42594 657
s 42595
+ 706 274
* 42597 664
s 42598
= 42599 1
+ 19603 658
s 42601
= 1 42586
+ 17541 1
+ 17540 1
s 42605
= 42604 42606
spec 11 19603 3969
spec 42607 658 42608
refl 42583
law 42610
subst 42603 42583 42602 42609 42611
= 42599 203
* 42597 1
+ 716 279
= 42614 42615
+ 708 5
* 42617 1
+ 39008 59
= 42618 42619
all 42620
spec 80 274 3969
spec 42621 178 42622
spec 42616 657 42623
refl 42596
law 42625
subst 42613 42595 42601 42624 42626
subst 42600 42602 42583 42612 42627
s 30258
= 37661 42629
+ 274 17
s 42631
= 1 42597
addS 274 17
law 42634
refl 42594
law 42636
subst 42633 42594 42632 42635 42637
= 708 203
+ 706 122
= 1 42640
refl 42631
law 42642
subst 42641 42631 137 3969 42643
refl 706
law 42645
subst 42639 137 42631 42644 42646
subst 23352 42632 42594 42638 42647
refl 37632
law 42649
subst 42630 706 42594 42648 42650
subst 42593 42596 42583 42628 42651
subst 42592 37632 42583 42652 42650
refl 42585
law 42654
subst 42591 42583 37632 42653 42655
+ 42565 42576
s 42657
+ 42567 42579
s 42659
= 42660 203
= 1 42587
* 42586 1
* 17541 1
* 2738 1
+ 42664 42665
= 42663 42666
+ 42537 5
* 42668 1
* 42537 1
+ 42670 59
= 42669 42671
all 42672
spec 80 19604 3969
spec 42673 658 42674
spec 42667 42556 42675
refl 42584
law 42677
subst 42662 42584 42657 42676 42678
refl 42658
law 42680
subst 42661 42657 42584 42679 42681
addS 42565 42576
law 42683
subst 42582 42658 42585 42682 42684
subst 42582 42585 42561 42656 42685
+ 42567 203
= 42574 42687
= 1 42579
= 42579 1
* 178 31674
* 657 42555
* 42691 42692
* 664 42547
* 1 42694
= 42695 42572
* 274 31280
= 1 42697
= 42697 1
* 274 34875
* 706 31271
= 42701 716
refl 42700
law 42703
subst 42702 34875 657 3969 42704
+ 42262 18745
+ 18891 42706
+ 5 42707
= 1 42701
= 42701 1
+ 5 18891
* 21271 42711
* 23240 40688
= 42713 1
+ 42711 42706
+ 40688 1
+ 17 41983
= 42716 42717
spec 26133 18891 26134
spec 42718 42706 42719
* 51 42711
* 122 42711
+ 42721 42722
* 51 40688
* 137 40688
+ 42724 42725
= 42726 1
+ 42711 42722
+ 40688 42725
= 42729 42716
= 42725 1
+ 18745 42262
spec 31715 42262 31716
* 122 18891
+ 158 42734
* 137 3237
+ 156 42736
= 42737 1
+ 18745 42734
+ 3235 42736
= 42740 31713
= 42736 1
* 5 322
* 17 1336
= 42744 70
refl 42743
law 42746
subst 42745 322 3237 25348 42747
* 18745 17
* 3235 1
* 17 1089
= 42750 42751
spec 18896 122 18897
spec 42752 17 42753
* 158 17
* 156 122
= 42756 2189
refl 42755
law 42758
subst 42757 158 18745 31719 42759
= 1 42756
* 156 1
* 137 70
= 42762 42763
spec 41356 5 41357
spec 42764 17 42765
subst 42761 42755 42734 42766 42759
subst 42742 42755 42749 42760 42767
subst 42742 42749 42743 42754 42768
subst 42742 42743 42262 42748 42769
refl 42739
law 42771
subst 42741 42734 42262 42770 42772
+ 1 42736
= 42737 42774
refl 42735
law 42776
subst 42775 158 18745 31719 42777
subst 42738 42739 42732 42773 42778
* 137 25
+ 156 1089
= 42780 42781
* 388 8
+ 987 989
= 42783 42784
all 42785
spec 74 122 3969
spec 42786 5 42787
spec 42782 18891 42788
subst 42731 42735 42732 42779 42789
subst 42731 42732 42706 42733 42790
refl 42728
law 42792
subst 42730 42722 42706 42791 42793
+ 1 42725
= 42726 42795
= 42724 1
* 51 18891
+ 354 42798
+ 13730 41425
= 42800 1
+ 5 42798
+ 17 41425
= 42803 25
spec 56 18891 3969
refl 42802
law 42806
subst 42804 42798 18891 42805 42807
+ 1 41425
= 42800 42809
refl 42799
law 42811
subst 42810 354 5 26289 42812
subst 42801 42802 42711 42808 42813
spec 41445 18891 41446
subst 42797 42799 42711 42814 42815
refl 42723
law 42817
subst 42796 42721 42711 42816 42818
subst 42727 42728 42715 42794 42819
spec 31875 42711 31876
subst 42714 42723 42715 42820 42821
subst 42714 42715 42708 42720 42822
* 21271 34875
* 23240 31271
= 42825 31873
= 31271 1
* 2506 5
* 21271 17
= 42829 1
+ 354 69
+ 13730 322
= 42832 1
+ 5 69
+ 17 322
= 42835 25
refl 42834
law 42837
subst 42836 69 18891 18903 42838
= 42832 42287
refl 42831
law 42841
subst 42840 354 5 26289 42842
subst 42833 42834 42711 42839 42843
= 41515 41518
spec 8537 17 8538
spec 42845 5 42846
subst 42830 42831 42711 42844 42847
= 31271 6474
refl 34875
law 42850
subst 42849 178 2506 21328 42851
subst 42827 42828 42711 42848 42852
refl 42824
law 42854
subst 42826 34875 42711 42853 42855
* 1 31271
= 42701 42857
subst 42858 274 21271 31896 42704
subst 42710 42824 42712 42856 42859
subst 42710 42712 42708 42823 42860
subst 42709 42700 42708 42861 42704
* 2506 31852
+ 17 3235
* 21271 42864
= 42865 1
+ 18891 42262
+ 31852 42867
+ 3237 42357
+ 42864 42869
= 42870 1
+ 18745 42867
+ 5 42872
+ 3235 42869
+ 17 42874
= 42875 25
= 42874 1
+ 18891 42732
+ 3235 42357
+ 3237 42879
= 42880 41983
refl 42878
law 42882
subst 42881 42732 42706 42733 42883
+ 3235 41983
+ 3237 31713
= 42885 42886
+ 942 8
+ 5 18943
= 42888 42889
all 42890
spec 34 18745 3969
spec 42891 18891 42892
spec 42887 42262 42893
subst 42877 42878 42707 42884 42894
refl 42873
law 42896
subst 42876 42872 42707 42895 42897
+ 42864 1
+ 17 31713
= 42899 42900
spec 26133 18745 26134
spec 42901 42867 42902
subst 42871 42873 42708 42898 42903
* 51 31852
* 17 31852
+ 42905 42906
* 51 42864
* 122 42864
+ 42908 42909
= 42910 1
+ 31852 42906
+ 42864 42909
= 42913 42899
= 42909 1
+ 69 42393
* 122 3235
+ 322 42917
= 42918 1
+ 18891 42393
+ 3237 42917
= 42921 41983
= 42917 1
* 18891 122
spec 18895 122 18898
* 322 137
= 42926 23877
refl 42403
law 42928
subst 42927 69 18891 18903 42929
= 1 42926
spec 18910 122 18911
subst 42931 42403 42393 42932 42929
subst 42923 42403 42924 42930 42933
subst 42923 42924 42262 42925 42934
refl 42920
law 42936
subst 42922 42393 42262 42935 42937
+ 1 42917
= 42918 42939
refl 42916
law 42941
subst 42940 69 18891 18903 42942
subst 42919 42920 42867 42938 42943
* 122 25
+ 322 433
= 42945 42946
spec 18848 5 18849
spec 42947 18745 42948
subst 42915 42916 42867 42944 42949
refl 42912
law 42951
subst 42914 42906 42867 42950 42952
+ 1 42909
= 42910 42954
= 42908 1
+ 354 42074
* 51 3235
+ 13730 42958
= 42959 1
+ 5 42074
+ 17 42958
= 42962 25
spec 56 18745 3969
refl 42961
law 42965
subst 42963 42074 18745 42964 42966
+ 1 42958
= 42959 42968
refl 42957
law 42970
subst 42969 354 5 26289 42971
subst 42960 42961 31852 42967 42972
spec 41445 18745 41446
subst 42956 42957 31852 42973 42974
refl 42907
law 42976
subst 42955 42905 31852 42975 42977
subst 42911 42912 42868 42953 42978
spec 42845 31852 42846
subst 42866 42907 42868 42979 42980
subst 42866 42868 42708 42904 42981
* 2506 31674
* 21271 31280
= 42984 41515
refl 42983
law 42986
subst 42985 31674 31852 31900 42987
* 1 31280
= 42697 42989
refl 42691
law 42991
subst 42990 178 2506 21328 42992
subst 42699 42983 42863 42988 42993
subst 42699 42863 42708 42982 42994
subst 42699 42708 42700 42862 42995
subst 42699 42700 19603 42705 42996
subst 42698 42691 19603 42997 42992
* 17540 1
= 42999 42572
= 1 42694
= 42694 1
* 657 274
* 43003 19603
* 664 706
* 43005 17540
* 1 17540
= 43006 43007
spec 30259 274 30260
refl 43004
law 43010
subst 43008 43003 19603 43009 43011
= 1 43006
* 43005 1
* 664 716
= 43014 43015
spec 30282 274 30283
spec 43016 19603 43017
subst 43013 43004 42692 43018 43011
subst 43002 43004 42514 43012 43019
refl 42692
law 43021
subst 43001 42692 42514 43020 43022
refl 42515
law 43024
subst 43000 42514 42692 43023 43025
subst 42696 19603 42691 42998 43026
* 31280 1
* 2738 43028
* 42697 1161
= 43029 43030
* 2799 59
* 713 2359
= 43032 43033
all 43034
* 25489 59
* 2162 70
= 43036 43037
all 43038
all 43039
spec 508 178 3969
spec 43040 657 43041
spec 43035 31674 43042
spec 43031 42555 43043
subst 42690 42693 42515 43027 43044
refl 42576
law 43046
subst 42689 42576 42515 43045 43047
refl 42570
law 43049
subst 42688 42515 42576 43048 43050
subst 42575 42578 42561 42686 43051
+ 42567 1
= 42568 43053
refl 42566
law 43055
subst 43054 42513 42516 3969 43056
subst 42569 42570 42561 43052 43057
+ 42548 1
* 17541 43059
+ 42567 42664
= 43060 43061
* 42537 8
+ 42538 42670
= 43063 43064
all 43065
spec 74 19604 3969
spec 43066 42556 43067
spec 43062 1 43068
subst 42564 42566 42561 43058 43069
mp 42562 42563 43070
intro 43071
mp 42554 42558 43072
intro 43073
mp 42546 3969 43074
intro 43075
gen 43076
mp 42519 42535 43077
intro 43078
dne 43079
mp 42512 3969 43080
intro 43081
gen 43082
mp 42461 42503 43083
intro 43084
dne 43085
mp 42458 3969 43086
intro 43087
gen 43088
mp 531 3969 43089
intro 43090
dne 43091
intro 43092
intro 43093
intro 43094
intro 43095
gen 43096
gen 43097
gen 43098
gen 43099
mp 554 42448 43100
intro 43101
* 1336 69
= 43103 1
* 122 83
* 122 69
* 137 43106
= 43107 1
* 122 40977
* 156 158
= 1 43110
spec 42764 70 42765
refl 504
law 43113
subst 43111 504 43109 43112 43114
= 43107 1089
= 43106 1
* 17 158
= 1 43118
= 43118 1
= 43118 70
refl 40977
law 43122
subst 43121 70 6474 18791 43123
subst 43120 42391 42258 42412 43124
subst 43119 40977 42258 43125 43123
* 17 64
= 42734 1
* 1 69
= 42743 59
refl 43129
law 43131
subst 43130 69 18891 18903 43132
* 6474 5
spec 18815 5 18816
* 70 5
= 42755 6474
refl 43136
law 43138
subst 43137 70 6474 18791 43139
= 1 42755
spec 18827 5 18833
subst 43141 43136 43127 43142 43139
subst 43128 43136 43134 43140 43143
subst 43128 43134 43129 43135 43144
subst 43128 43129 42258 43133 43145
= 43106 433
refl 83
law 43148
subst 43147 59 64 30876 43149
subst 43117 43127 42258 43146 43150
subst 43117 42258 40977 43126 43151
refl 43105
law 43153
subst 43116 83 40977 43152 43154
subst 43108 43109 504 43115 43155
spec 41355 59 41358
subst 43104 43105 504 43156 43157
gen 43158
gen 43159
gen 43160
gen 43161
mp 509 43102 43162
intro 43163
* 17 986
s 43165
= 34878 43166
imp 43167 89
all 43168
imp 43169 89
s 59
* 6 43171
= 43172 496
spec 43168 43171 3969
s 64
* 203 43175
* 1 24243
s 43177
= 43176 43178
* 6 5
s 43180
* 24250 43181
= 43182 1
+ 24243 43177
+ 24243 43184
+ 24243 43185
+ 1 43186
+ 1 43187
+ 1 43188
+ 51 43189
+ 51 43190
* 203 24395
s 43192
* 6 1653
s 43194
= 1 43195
= 43195 1
+ 43190 51
+ 494 495
+ 494 43199
+ 494 43200
+ 5 43201
+ 5 43202
+ 5 43203
+ 51 43204
+ 43205 51
= 43206 1
+ 43189 51
+ 51 43208
+ 43204 51
+ 51 43210
= 43211 241
= 43210 1
+ 51 43188
+ 1 43214
spec 27494 43188 27496
+ 43188 51
+ 1 43217
+ 43203 51
+ 5 43219
= 43220 8
= 43219 1
+ 51 43187
+ 1 43223
spec 27494 43187 27496
+ 43187 51
+ 1 43226
+ 43202 51
+ 5 43228
= 43229 8
= 43228 1
+ 51 43186
+ 1 43232
spec 27494 43186 27496
+ 43186 51
+ 1 43235
+ 43201 51
+ 5 43237
= 43238 8
= 43237 1
+ 51 43185
+ 24243 43241
+ 494 241
= 43243 32205
spec 32196 51 32197
spec 43244 43185 43245
+ 43185 51
+ 24243 43247
+ 43200 51
+ 494 43249
= 43250 1659
= 43249 1
+ 51 43184
+ 24243 43253
spec 43244 43184 43245
+ 43184 51
+ 24243 43256
+ 43199 51
+ 494 43258
= 43259 1659
= 43258 1
+ 51 43177
+ 24243 43262
spec 43244 43177 43245
+ 43177 51
+ 24243 43265
+ 495 51
+ 494 43267
= 43268 1659
+ 495 1
+ 1 495
= 43270 43271
spec 15 43177 3969
spec 43272 51 43273
refl 43266
law 43275
subst 43269 43265 43262 43274 43276
+ 43199 1
+ 494 43270
= 43278 43279
+ 986 5
+ 43281 1
= 43282 32193
all 43283
spec 23 24243 3969
spec 43284 43177 43285
spec 43280 51 43286
subst 43261 43266 43263 43277 43287
subst 43261 43263 43253 43264 43288
refl 43257
law 43290
subst 43260 43256 43253 43289 43291
+ 43200 1
+ 494 43278
= 43293 43294
spec 43284 43184 43285
spec 43295 51 43296
subst 43252 43257 43254 43292 43297
subst 43252 43254 43241 43255 43298
refl 43248
law 43300
subst 43251 43247 43241 43299 43301
+ 43201 1
+ 494 43293
= 43303 43304
spec 43284 43185 43285
spec 43305 51 43306
subst 43240 43248 43242 43302 43307
subst 43240 43242 43232 43246 43308
refl 43236
law 43310
subst 43239 43235 43232 43309 43311
+ 43202 1
+ 5 43303
= 43313 43314
spec 22 43186 26820
spec 43315 51 43316
subst 43231 43236 43233 43312 43317
subst 43231 43233 43223 43234 43318
refl 43227
law 43320
subst 43230 43226 43223 43319 43321
+ 43203 1
+ 5 43313
= 43323 43324
spec 22 43187 26820
spec 43325 51 43326
subst 43222 43227 43224 43322 43327
subst 43222 43224 43214 43225 43328
refl 43218
law 43330
subst 43221 43217 43214 43329 43331
+ 43204 1
+ 5 43323
= 43333 43334
spec 22 43188 26820
spec 43335 51 43336
subst 43213 43218 43215 43332 43337
subst 43213 43215 43190 43216 43338
refl 43209
law 43340
subst 43212 43208 43190 43339 43341
+ 43205 1
+ 51 43333
= 43343 43344
spec 4835 43189 4836
spec 43345 51 43346
subst 43207 43209 43191 43342 43347
s 43190
= 1 43206
+ 43190 0
s 43351
+ 43205 0
s 43353
= 43354 203
add0 43190
law 43356
refl 43352
law 43358
subst 43355 43351 43190 43357 43359
addS 43190 0
law 43361
subst 43207 43352 43349 43360 43362
refl 43198
law 43364
subst 43350 43198 43349 43363 43365
= 43195 203
= 43194 1
* 241 24256
* 4831 24377
= 43370 1
+ 1 43185
+ 24256 43372
+ 5 43200
+ 24377 43374
= 43375 1
+ 24255 43372
+ 51 43377
+ 24376 43374
+ 51 43379
= 43380 241
= 43379 1
+ 24254 43372
+ 1 43383
+ 24375 43374
+ 5 43385
= 43386 8
= 43385 1
+ 24243 43372
+ 1 43389
+ 494 43374
+ 5 43391
= 43392 8
spec 32192 43185 32198
refl 43390
law 43395
subst 43393 43389 43187 43394 43396
+ 24375 1
= 43398 32191
spec 22 24243 26820
spec 43399 43372 43400
subst 43388 43390 43188 43397 43401
refl 43384
law 43403
subst 43387 43383 43188 43402 43404
+ 24376 1
+ 5 43398
= 43406 43407
spec 22 24254 26820
spec 43408 43372 43409
subst 43382 43384 43189 43405 43410
refl 43378
law 43412
subst 43381 43377 43189 43411 43413
+ 51 43406
= 24379 43415
spec 4835 24255 4836
spec 43416 43372 43417
subst 43376 43378 43190 43414 43418
* 51 24256
* 1 24256
+ 43420 43421
* 51 24377
* 5 24377
+ 43423 43424
= 43425 1
+ 24256 43421
+ 24377 43424
= 43428 24379
= 43424 1
* 1 24255
+ 52 43431
* 5 24376
+ 24413 43433
= 43434 1
+ 1 43431
+ 5 43433
= 43437 8
= 43433 1
* 1 24254
+ 24243 43440
* 5 24375
+ 494 43442
= 43443 1659
* 5 8
+ 494 59
= 43445 43446
spec 73 1 24423
spec 43447 24243 43448
refl 43441
law 43450
subst 43444 43440 43184 43449 43451
spec 43447 24254 43448
subst 43439 43441 43185 43452 43453
refl 43436
law 43455
subst 43438 43431 43185 43454 43456
+ 1 43433
= 43434 43458
refl 43432
law 43460
subst 43459 52 1 24416 43461
subst 43435 43436 43372 43457 43462
spec 24422 24255 24424
subst 43430 43432 43372 43463 43464
refl 43427
law 43466
subst 43429 43421 43372 43465 43467
+ 1 43424
= 43425 43469
= 43423 1
* 51 24255
+ 1639 43472
* 51 24376
+ 1639 43474
= 43475 1
+ 51 43472
+ 51 43474
= 43478 241
= 43474 1
* 51 24254
+ 55 43481
* 51 24375
+ 354 43483
= 43484 1
+ 1 43481
+ 5 43483
= 43487 8
= 43483 1
* 51 24243
+ 55 43490
* 51 494
+ 354 43492
= 43493 1
+ 1 43490
+ 5 43492
= 43496 8
spec 56 24243 3969
refl 43495
law 43499
subst 43497 43490 24243 43498 43500
+ 1 43492
= 43493 43502
refl 43491
law 43504
subst 43503 55 1 24281 43505
subst 43494 43495 24254 43501 43506
spec 8516 24243 27559
subst 43489 43491 24254 43507 43508
refl 43486
law 43510
subst 43488 43481 24254 43509 43511
+ 1 43483
= 43484 43513
refl 43482
law 43515
subst 43514 55 1 24281 43516
subst 43485 43486 24255 43512 43517
spec 8516 24254 27559
subst 43480 43482 24255 43518 43519
refl 43477
law 43521
subst 43479 43472 24255 43520 43522
+ 1 43474
= 43475 43524
refl 43473
law 43526
subst 43525 1639 51 8501 43527
subst 43476 43477 24256 43523 43528
spec 8513 24255 8519
subst 43471 43473 24256 43529 43530
refl 43422
law 43532
subst 43470 43420 24256 43531 43533
subst 43426 43427 43373 43468 43534
spec 8536 24256 24285
subst 43371 43422 43373 43535 43536
subst 43371 43373 43190 43419 43537
* 241 24395
* 4831 1653
= 43540 8534
refl 43539
law 43542
subst 43541 24395 24256 24468 43543
* 1 1653
= 43194 43545
refl 43192
law 43547
subst 43546 203 241 24356 43548
subst 43368 43539 43369 43544 43549
subst 43368 43369 43190 43538 43550
refl 43193
law 43552
subst 43367 43192 43190 43551 43553
subst 43197 43349 43198 43366 43554
subst 43197 43198 43191 43348 43555
subst 43196 43193 43191 43556 43553
+ 51 24254
* 4829 43558
+ 51 24375
* 24265 43560
= 43561 1
+ 1 43372
+ 51 43563
+ 43558 43564
+ 5 43374
+ 51 43566
+ 43560 43567
= 43568 1
+ 24254 43564
+ 51 43570
+ 24375 43567
+ 51 43572
= 43573 241
= 43572 1
+ 24243 43564
+ 1 43576
+ 494 43567
+ 5 43578
= 43579 8
= 43578 1
+ 24243 43563
+ 51 43582
+ 494 43566
+ 51 43584
= 43585 241
= 43584 1
spec 32192 43372 32198
subst 43587 43390 43188 43397 43588
refl 43583
law 43590
subst 43586 43582 43188 43589 43591
spec 43244 43563 43245
subst 43581 43583 43214 43592 43593
refl 43577
law 43595
subst 43580 43576 43214 43594 43596
spec 43399 43564 43400
subst 43575 43577 43215 43597 43598
subst 43575 43215 43190 43216 43599
refl 43571
law 43601
subst 43574 43570 43190 43600 43602
+ 43560 1
+ 51 43398
= 43604 43605
spec 4835 24254 4836
spec 43606 43564 43607
subst 43569 43571 43191 43603 43608
* 51 43558
* 241 43558
+ 43610 43611
* 51 43560
* 4831 43560
+ 43613 43614
= 43615 1
+ 43558 43611
+ 43560 43614
= 43618 43604
= 43614 1
+ 1 43184
+ 43558 43621
+ 5 43199
+ 43560 43623
= 43624 1
+ 24254 43621
+ 51 43626
+ 24375 43623
+ 51 43628
= 43629 241
= 43628 1
+ 24243 43621
+ 1 43632
+ 494 43623
+ 5 43634
= 43635 8
spec 32192 43184 32198
refl 43633
law 43638
subst 43636 43632 43372 43637 43639
spec 43399 43621 43400
subst 43631 43633 43563 43640 43641
refl 43627
law 43643
subst 43630 43626 43563 43642 43644
spec 43606 43621 43607
subst 43625 43627 43564 43645 43646
* 1 43558
+ 43610 43648
* 5 43560
+ 43613 43650
= 43651 1
+ 43558 43648
+ 43560 43650
= 43654 43604
= 43650 1
+ 52 43440
+ 24413 43442
= 43658 1
+ 1 43440
+ 5 43442
= 43661 8
refl 43660
law 43663
subst 43662 43440 43184 43449 43664
+ 1 43442
= 43658 43666
refl 43657
law 43668
subst 43667 52 1 24416 43669
subst 43659 43660 43621 43665 43670
spec 24422 24254 24424
subst 43656 43657 43621 43671 43672
refl 43653
law 43674
subst 43655 43648 43621 43673 43675
+ 1 43650
= 43651 43677
= 43613 1
+ 1639 43481
+ 1639 43483
= 43681 1
+ 51 43481
+ 51 43483
= 43684 241
refl 43683
law 43686
subst 43685 43481 24254 43509 43687
= 43681 43513
refl 43680
law 43690
subst 43689 1639 51 8501 43691
subst 43682 43683 43558 43688 43692
spec 8513 24254 8519
subst 43679 43680 43558 43693 43694
refl 43649
law 43696
subst 43678 43610 43558 43695 43697
subst 43652 43653 43622 43676 43698
spec 8536 43558 24285
subst 43620 43649 43622 43699 43700
subst 43620 43622 43564 43647 43701
refl 43617
law 43703
subst 43619 43611 43564 43702 43704
+ 1 43614
= 43615 43706
refl 43612
law 43708
subst 43707 43610 43558 43695 43709
subst 43616 43617 43565 43705 43710
spec 24299 43558 24300
subst 43562 43612 43565 43711 43712
subst 43562 43565 43191 43609 43713
* 203 1
s 43715
* 4829 43716
* 24265 43181
= 43718 24297
= 43181 1
+ 24254 51
+ 24375 51
= 43722 1
+ 1 32168
spec 27494 24243 27496
+ 1 32213
+ 5 32215
= 43727 8
refl 43726
law 43729
subst 43728 32213 32168 32214 43730
spec 43399 51 43400
subst 43723 43726 43724 43731 43732
subst 43723 43724 43558 43725 43733
s 24254
= 1 43722
+ 24254 0
s 43737
+ 24375 0
s 43739
= 43740 203
add0 24254
law 43742
refl 43738
law 43744
subst 43741 43737 24254 43743 43745
addS 24254 0
law 43747
subst 43723 43738 43735 43746 43748
refl 43721
law 43750
subst 43736 43721 43735 43749 43751
= 43181 203
= 43180 1
= 43180 64
refl 43715
law 43756
subst 43755 203 241 24356 43757
subst 43754 24268 24254 24287 43758
refl 43716
law 43760
subst 43753 43715 24254 43759 43761
subst 43720 43735 43721 43752 43762
subst 43720 43721 43558 43734 43763
refl 43717
law 43765
subst 43719 43716 43558 43764 43766
* 1 43181
= 43182 43768
* 2680 43716
refl 43770
law 43771
subst 43769 2680 4829 24361 43772
subst 43183 43717 43559 43767 43773
subst 43183 43559 43191 43714 43774
subst 43183 43191 43193 43557 43775
subst 43179 203 5 24249 43776
mp 43173 43174 43777
intro 43778
mp 43170 3969 43779
intro 43780
gen 43781
mp 206 24219 43782
intro 43783
dne 43784
intro 43785
gen 43786
mp 502 43164 43787
intro 43788
imp 482 89
all 43790
= 38826 17
imp 43792 89
all 43793
imp 43794 89
imp 43795 89
imp 761 43796
imp 43797 89
imp 43798 89
all 43799
imp 43800 89
spec 291 24246 3969
spec 43801 17 43802
imp 769 89
all 43804
imp 43805 89
spec 43804 1 3969
imp 38833 769
* 534 1
+ 43809 5
= 43810 657
imp 43811 89
all 43812
imp 43813 89
imp 43814 89
imp 3470 43815
imp 43816 89
imp 43817 3479
all 43818
= 475 664
imp 43820 89
all 43821
imp 43822 89
imp 43823 89
imp 378 43824
imp 43825 89
= 664 380
imp 43827 89
all 43828
imp 43829 89
imp 43830 89
imp 378 43831
imp 43832 89
imp 43826 43833
all 43834
all 43835
spec 486 122 3969
spec 43836 17 43837
spec 43819 5 43838
spec 43808 1 43839
mp 482 43840 3969
mp 387 43807 43841
intro 43842
mp 43806 3969 43843
intro 43844
gen 43845
mp 43791 43803 43846
intro 43847
dne 43848
gen 43849
gen 43850
gen 43851
mp 493 43789 43852
intro 43853
mp 481 3969 38956
intro 43855
dne 43856
mp 378 3969 43857
mp 479 3969 3969
intro 43859
intro 43860
mp 481 3969 43861
intro 43862
dne 43863
spec 613 1 3969
= 1 38969
subst 43866 475 137 3969 38977
subst 19778 475 380 38978 43867
mp 381 43865 43868
intro 43869
mp 615 3969 43870
intro 43871
gen 43872
mp 478 43864 43873
intro 43874
dne 43875
mp 384 43858 43876
intro 43877
intro 43878
gen 43879
gen 43880
gen 43881
gen 43882
mp 487 43854 43883
intro 43884
imp 32098 257
imp 245 43886
all 43887
imp 43888 463
imp 43889 89
imp 43890 89
imp 245 43891
imp 43892 89
imp 43893 89
all 43894
imp 43895 89
imp 471 43896
all 43897
imp 1019 257
imp 245 43899
all 43900
imp 43901 210
imp 43902 89
imp 43903 89
imp 245 43904
imp 43905 89
imp 43906 89
all 43907
imp 43908 89
ind 471
= 59 178
imp 43911 89
all 43912
imp 43913 89
imp 1019 43914
imp 245 43915
all 43916
imp 112 89
imp 43917 43918
imp 43919 89
imp 43920 89
imp 272 43921
imp 43922 89
spec 43907 203 3969
mp 272 3969 42463
= 241 0
imp 43926 89
all 43927
imp 43928 89
spec 191 0 3969
spec 30888 1 30889
spec 30887 0 43931
mp 245 43932 3969
mp 1019 43933 3969
mp 43929 43930 43934
intro 43935
dne 43936
intro 43937
intro 43938
gen 43939
mp 43917 3969 43940
mp 112 43941 38808
intro 43942
mp 43920 43925 43943
intro 43944
mp 43923 43924 43945
intro 43946
mp 43909 43910 43947
= 8 706
imp 43949 89
all 43950
imp 43951 89
imp 43952 257
imp 245 43953
all 43954
imp 43955 31031
imp 43956 89
imp 43957 89
imp 245 43958
imp 43959 89
imp 43960 89
all 43961
imp 43962 89
* 5 178
= 241 43964
imp 43965 89
all 43966
imp 43967 89
* 17 274
= 59 43969
imp 43970 89
all 43971
imp 43972 89
imp 32098 43973
imp 245 43974
all 43975
= 123 43964
imp 43977 89
all 43978
imp 43979 89
imp 43980 89
imp 43976 43981
imp 43982 89
imp 43983 89
imp 43968 43984
imp 43985 89
spec 43961 24462 3969
spec 431 1 3969
spec 430 6 43988
mp 245 43989 3969
spec 272 5 3969
mp 35190 43990 43991
mp 43968 3969 43992
= 1 178
imp 43994 89
= 70 158
imp 43996 89
all 43997
imp 43998 89
imp 1544 43999
spec 444 1 3969
spec 443 5 44001
spec 44000 178 44002
imp 517 569
imp 245 44004
spec 44005 1 3969
mp 245 44006 3969
spec 446 17 29371
spec 219 178 31341
mp 32098 44009 3969
mp 43995 44010 3969
mp 278 44008 44011
mp 459 44007 44012
mp 257 44003 44013
mp 43973 3969 44014
intro 44015
= 64 43964
spec 43971 5 3969
= 6474 43969
subst 260 1 178 3969 4708
* 1 274
= 279 44021
spec 66 178 3969
spec 44022 5 44023
subst 44019 178 1 44020 44024
mp 44017 44018 44025
intro 44026
mp 43973 3969 44027
intro 44028
mp 43995 44016 44029
intro 44030
dne 44031
intro 44032
intro 44033
gen 44034
mp 43976 3969 44035
= 8 43964
imp 44037 89
all 44038
imp 44039 89
spec 35262 1 35263
spec 34132 24462 44041
mp 131 44042 3969
spec 454 1 3969
spec 453 6 44044
mp 35190 44045 43991
mp 44040 44043 44046
mp 43980 44036 44047
intro 44048
mp 43983 43993 44049
intro 44050
mp 43986 43987 44051
intro 44052
intro 44053
mp 131 3969 3969
intro 44055
intro 44056
mp 464 3969 44057
intro 44058
dne 44059
mp 131 44054 44060
intro 44061
mp 462 3969 3969
intro 44063
intro 44064
mp 464 3969 44065
intro 44066
dne 44067
mp 462 44062 44068
intro 44069
mp 465 3969 3969
intro 44071
intro 44072
mp 467 3969 44073
intro 44074
dne 44075
mp 465 44070 44076
intro 44077
mp 467 3969 38209
intro 44079
dne 44080
mp 245 44078 44081
intro 44082
mp 468 44083 3969
mp 43963 3969 44084
intro 44085
gen 44086
mp 470 3969 44087
intro 44088
dne 44089
intro 44090
gen 44091
mp 43898 43948 44092
gen 44093
mp 473 43885 44094
intro 44095
+ 26169 1
= 44097 69
imp 44098 89
all 44099
imp 44100 89
= 25 26169
imp 44102 89
all 44103
imp 44104 89
= 123 26766
imp 44106 89
all 44107
imp 44108 89
+ 26766 1
= 44110 5
imp 44111 89
all 44112
imp 44113 89
imp 44114 131
imp 44109 44115
spec 34133 24413 34134
spec 44116 59 44117
= 5 24413
spec 39503 24413 39504
= 1 26169
refl 24413
law 44122
subst 44121 24413 5 26175 44123
mp 44119 44120 44124
mp 44105 44118 44125
= 44110 158
imp 44127 89
all 44128
imp 44129 89
imp 245 44130
imp 31098 44131
= 157 1087
imp 44133 89
all 44134
imp 44135 89
imp 118 44136
imp 31102 44137
all 44138
spec 31025 5 31026
spec 44139 51 44140
spec 44132 1 44141
mp 30991 44142 31037
mp 245 44143 3969
mp 44101 44126 44144
intro 44145
gen 44146
gen 44147
mp 455 44096 44148
intro 44149
+ 21274 1
= 44151 2275
imp 44152 89
all 44153
imp 44154 89
= 24887 18
imp 44156 89
all 44157
imp 44158 89
imp 44159 34130
all 44160
spec 176 5 3969
spec 44161 1 44162
spec 174 51 44163
= 179 2275
imp 44165 89
all 44166
imp 44167 89
= 44151 178
imp 44169 89
all 44170
imp 44171 89
+ 21276 1
= 44173 274
imp 44174 89
all 44175
imp 44176 89
= 44173 5
imp 44178 89
all 44179
imp 44180 89
imp 19052 44181
imp 44177 44182
+ 23353 1
= 44184 17
imp 44185 89
all 44186
imp 44187 89
= 44184 5
imp 44189 89
all 44190
imp 44191 89
imp 118 44192
imp 44188 44193
all 44194
spec 135 2275 3969
spec 44195 6 44196
spec 44183 5057 44197
= 2275 6
imp 32517 44181
spec 120 2275 3969
spec 44200 6 44201
subst 43994 6 4831 32530 21379
subst 32517 4831 6 44203 26537
mp 44199 44202 44204
mp 44172 44198 44205
= 7 2275
imp 44207 89
all 44208
imp 44209 89
spec 30814 5057 30815
mp 183 44211 3969
= 203 5057
spec 31561 5057 31562
subst 24339 5057 241 24312 24354
subst 24338 241 5057 44215 24356
mp 44213 44214 44216
mp 44210 44212 44217
mp 44168 44206 44218
mp 44155 44164 44219
intro 44220
gen 44221
gen 44222
mp 448 44150 44223
intro 44224
= 1089 322
imp 44226 89
all 44227
imp 44228 89
* 122 64
= 44230 69
spec 44227 64 3969
* 137 18891
= 44233 1
* 433 5
* 1087 17
= 44236 6474
refl 44235
law 44238
subst 44237 433 17 3969 44239
= 1 44236
spec 41356 1 41357
spec 18830 5 44242
subst 44241 44235 44230 44243 44239
subst 44234 44235 69 44240 44244
mp 44231 44232 44245
intro 44246
mp 44229 3969 44247
intro 44248
gen 44249
mp 436 3969 44250
intro 44251
dne 44252
intro 44253
gen 44254
gen 44255
gen 44256
mp 445 44225 44257
intro 44258
+ 1639 1
= 44260 69
imp 44261 89
all 44262
imp 44263 89
= 44260 5
imp 44265 89
all 44266
imp 44267 89
imp 44268 245
imp 1643 44269
spec 30888 1639 30889
spec 44270 59 44271
= 51 1639
imp 1873 245
spec 120 51 3969
spec 44274 1639 44275
mp 44273 44276 32277
mp 1643 44272 44277
= 44260 158
imp 44279 89
all 44280
imp 44281 89
imp 245 44282
imp 317 44283
= 39697 1087
imp 44285 89
all 44286
imp 44287 89
imp 118 44288
imp 513 44289
all 44290
spec 39712 5 39713
spec 44291 51 44292
spec 44284 1 44293
mp 344 44294 3969
mp 245 44295 3969
mp 44264 44278 44296
intro 44297
intro 44298
gen 44299
gen 44300
mp 432 44259 44301
intro 44302
= 51 361
imp 44304 89
all 44305
imp 44306 89
imp 44307 89
imp 359 44308
imp 44309 89
= 51 380
imp 44311 89
all 44312
imp 44313 89
imp 44314 89
imp 378 44315
imp 44316 89
s 41144
+ 44318 1
= 44319 394
imp 44320 89
all 44321
imp 44322 89
+ 399 41144
= 51 44324
imp 44325 89
all 44326
imp 44327 89
imp 44328 89
imp 44323 44329
imp 44330 89
imp 44317 44331
imp 372 44332
all 44333
all 44334
imp 44310 89
imp 44335 44336
imp 44337 89
imp 44338 89
imp 44310 44339
imp 44340 89
imp 44341 89
all 44342
imp 44343 89
spec 421 51 3969
s 1639
= 249 44346
imp 44347 89
all 44348
imp 44349 89
* 1 44346
+ 44351 51
= 51 44352
imp 44353 89
all 44354
imp 44355 89
imp 44356 89
imp 44350 44357
imp 44358 89
* 178 51
s 44360
= 7 44361
imp 44362 89
all 44363
imp 44364 89
* 1 44361
+ 44366 5
= 51 44367
imp 44368 89
all 44369
imp 44370 89
imp 44371 89
imp 44365 44372
imp 44373 89
+ 31725 1
* 392 51
s 44376
= 44375 44377
imp 44378 89
all 44379
imp 44380 89
* 1 44377
+ 44382 18745
= 51 44383
imp 44384 89
all 44385
imp 44386 89
imp 44387 89
imp 44381 44388
imp 44389 89
imp 44374 44390
imp 372 44391
all 44392
all 44393
imp 44359 89
imp 44394 44395
imp 44396 89
imp 44397 89
imp 44359 44398
imp 44399 89
spec 44342 51 3969
= 17414 44346
spec 44348 0 3969
= 1 44346
= 44346 1
= 44346 203
refl 44346
law 44407
subst 44406 1639 51 8501 44408
subst 44405 248 4798 5004 44409
subst 44404 44346 4798 44410 44408
subst 17417 4798 44346 44411 17423
mp 44402 44403 44412
intro 44413
mp 44350 3969 44414
* 0 44346
+ 44416 51
= 51 44417
spec 44354 0 3969
= 1 44417
= 44417 1
= 44417 5057
= 44416 1
* 0 4798
spec 49 4798 3969
= 44416 48
refl 44416
law 44427
subst 44426 44346 4798 44410 44428
subst 44423 44424 0 44425 44429
refl 44417
law 44431
subst 44422 44416 0 44430 44432
subst 44421 5055 51 5056 44433
subst 44420 44417 51 44434 44432
mp 44418 44419 44435
intro 44436
mp 44356 44415 44437
intro 44438
mp 44359 3969 44439
mp 44394 3969 38290
mp 44359 44441 44439
intro 44442
mp 44397 44440 44443
intro 44444
mp 44400 44401 44445
intro 44446
mp 44344 44345 44447
intro 44448
gen 44449
mp 424 44303 44450
intro 44451
imp 34517 89
imp 1350 89
all 44454
imp 44455 89
imp 513 44456
imp 44457 89
imp 33083 44458
imp 44459 89
imp 44460 89
all 44461
imp 44462 89
spec 44461 5 3969
imp 327 34644
imp 1350 34580
all 44466
imp 34654 26671
all 44468
all 44469
spec 338 122 3969
spec 44470 17 44471
spec 44467 5 44472
spec 44465 1 44473
mp 301 44474 3969
mp 334 44464 44475
intro 44476
mp 44463 3969 44477
intro 44478
gen 44479
mp 303 3969 44480
intro 44481
dne 44482
mp 44453 3969 44483
intro 44484
gen 44485
mp 306 35116 44486
intro 44487
dne 44488
mp 351 3969 44489
intro 44490
imp 201 33308
+ 33360 1
= 44493 17
imp 44494 89
imp 532 44495
imp 44496 89
imp 44497 89
all 44498
imp 44499 89
imp 245 44500
imp 44501 89
imp 44492 44502
imp 44503 89
spec 349 0 3969
mp 44492 3969 33357
mp 44501 44506 35173
intro 44507
mp 44504 44505 44508
intro 44509
mp 351 3969 44510
intro 44511
mp 202 44491 44512
intro 44513
dne 44514
gen 44515
gen 44516
mp 353 44452 44517
intro 44518
mp 313 3969 35209
spec 328 1 3969
mp 301 44521 3969
intro 44522
intro 44523
mp 331 44520 44524
intro 44525
intro 44526
gen 44527
gen 44528
gen 44529
gen 44530
mp 339 44519 44531
intro 44532
imp 34511 89
all 44534
imp 44535 89
imp 21961 89
all 44537
imp 44538 89
= 7 178
imp 44540 89
all 44541
imp 44542 89
+ 34878 5
= 44544 137
imp 44545 89
all 44546
imp 44547 89
imp 44548 89
imp 44543 44549
imp 44550 89
imp 44551 89
all 44552
spec 291 1 3969
spec 290 17 44554
+ 31674 1
= 44556 388
imp 44557 89
imp 41620 44558
imp 44559 89
imp 44560 89
all 44561
imp 44562 89
imp 44563 89
all 44564
imp 44565 89
+ 713 1
= 44567 657
imp 44568 89
imp 2891 44569
imp 44570 89
imp 44571 89
all 44572
imp 44573 89
imp 44574 89
all 44575
imp 44576 89
spec 44575 1 3969
imp 731 44546
imp 44579 89
spec 44561 5 3969
mp 44545 39170 3969
intro 44582
mp 44580 44581 44583
intro 44584
mp 44563 44578 44585
intro 44586
mp 44577 3969 44587
intro 44588
gen 44589
mp 44547 3969 44590
intro 44591
dne 44592
intro 44593
mp 44548 3969 3969
intro 44595
intro 44596
mp 44550 3969 44597
intro 44598
dne 44599
mp 44548 44594 44600
intro 44601
mp 44543 3969 3969
intro 44603
intro 44604
mp 44550 3969 44605
intro 44606
dne 44607
mp 44543 44602 44608
intro 44609
mp 44551 44610 3969
mp 44566 3969 44611
intro 44612
gen 44613
mp 44553 44555 44614
intro 44615
dne 44616
subst 44539 203 5 24249 44617
mp 44536 3969 44618
intro 44619
gen 44620
mp 206 24219 44621
intro 44622
dne 44623
intro 44624
gen 44625
gen 44626
mp 310 44533 44627
intro 44628
= 280 178
imp 44630 89
all 44631
imp 44632 89
imp 44633 89
imp 278 44634
imp 44635 89
imp 44636 89
all 44637
imp 44638 89
imp 290 44639
all 44640
= 44544 0
imp 44642 89
all 44643
imp 44644 89
imp 44645 89
imp 44543 44646
imp 44647 89
imp 44648 89
all 44649
imp 44650 89
ind 290
+ 58 0
= 44653 0
imp 44654 89
all 44655
imp 44656 89
imp 44657 89
imp 272 44658
imp 44659 89
spec 44649 0 3969
+ 24244 0
= 44662 0
spec 44655 0 3969
* 6 0
+ 44665 0
= 44666 1
mul0 203
law 44668
add0 24244
law 44670
subst 44667 24244 0 44669 44671
mp 44663 44664 44672
intro 44673
mp 44657 43925 44674
intro 44675
mp 44660 44661 44676
intro 44677
mp 44651 44652 44678
+ 716 5
= 44680 274
imp 44681 89
all 44682
imp 44683 89
imp 44684 89
imp 41620 44685
imp 44686 89
imp 44687 89
all 44688
imp 44689 89
mp 284 3969 3969
intro 44691
intro 44692
mp 286 3969 44693
intro 44694
dne 44695
+ 39008 5
= 44697 706
imp 44698 89
all 44699
imp 44700 89
imp 44701 89
imp 2891 44702
imp 44703 89
imp 44704 89
all 44705
imp 44706 89
= 6 274
imp 44708 89
= 32000 706
imp 44710 89
all 44711
imp 44712 89
+ 716 178
= 44714 274
imp 44715 89
all 44716
imp 44717 89
imp 44718 89
imp 44713 44719
imp 44720 89
spec 44705 6 3969
imp 32515 89
imp 44723 32093
imp 19052 44724
spec 220 6 3969
spec 44725 274 44726
mp 17284 44727 3969
mp 44709 44728 3969
mp 44713 3969 44729
+ 279 6
= 44731 178
spec 44716 1 3969
+ 713 178
= 44734 1
s 280
s 38999
= 44737 203
refl 44736
law 44739
subst 44738 280 17 3969 44740
addS 279 5
law 44742
subst 44735 44736 178 44741 44743
mp 44732 44733 44744
intro 44745
mp 44718 44730 44746
intro 44747
mp 44721 44722 44748
intro 44749
mp 44707 3969 44750
intro 44751
+ 716 0
= 44753 274
imp 44754 89
all 44755
imp 44756 89
imp 44757 89
imp 32980 44758
imp 44759 89
spec 44705 0 3969
spec 272 122 3969
mp 32980 3969 44762
* 274 203
+ 44764 0
= 44765 178
spec 44755 203 3969
+ 39416 0
= 44768 1
+ 279 274
= 39263 1
+ 64 1
+ 64 178
= 44772 44773
= 1 706
subst 43994 6 274 3969 21379
refl 274
law 44777
subst 44775 274 6 44776 44778
+ 58 6
refl 44780
law 44781
subst 44774 6 274 44779 44782
subst 44771 44731 178 44744 44783
mulS 274 1
law 44785
add0 44764
law 44787
subst 44769 44764 44770 44786 44788
subst 44769 44770 178 44784 44789
mp 44766 44767 44790
intro 44791
mp 44757 44763 44792
intro 44793
mp 44760 44761 44794
intro 44795
mp 44707 3969 44796
intro 44797
mp 44709 44752 44798
intro 44799
dne 44800
mp 44707 3969 44801
intro 44802
gen 44803
mp 283 44696 44804
intro 44805
dne 44806
intro 44807
mp 286 3969 39154
intro 44809
dne 44810
mp 278 44808 44811
mp 44690 3969 44812
intro 44813
gen 44814
mp 289 3969 44815
intro 44816
dne 44817
intro 44818
gen 44819
mp 44641 44679 44820
gen 44821
mp 292 44629 44822
intro 44823
gen 35196
mp 273 44824 44825
intro 44826
intro 36732
gen 44828
mp 268 44827 44829
intro 44830
spec 208 1 3969
mp 202 44832 35171
intro 44833
gen 44834
mp 247 44831 44835
intro 44836
= 231 230
= 230 26088
= 17 122
imp 44839 44840
imp 30995 44841
= 26088 231
imp 44843 1351
imp 34130 44844
all 44845
spec 236 5 3969
spec 44846 17 44847
spec 44842 1 44848
mp 528 44849 31035
* 122 6
= 1 44851
refl 230
law 44853
subst 44852 230 231 3969 44854
mp 44838 44850 44855
subst 1271 5 17 44856 4686
mp 37 3969 44857
intro 44858
= 26088 230
imp 44860 33395
imp 142 44861
imp 35259 26098
all 44863
spec 236 17 3969
spec 44864 5 44865
spec 44862 1 44866
mp 127 44867 3969
mp 232 44868 3969
mp 37 3969 44869
intro 44870
mp 31030 44859 44871
intro 44872
dne 44873
intro 44874
gen 44875
gen 44876
gen 44877
mp 240 44837 44878
intro 44879
= 24462 0
= 137 138
= 1 23358
refl 21314
law 44884
subst 44883 21314 122 31886 44885
subst 44882 0 1 20396 44886
subst 20516 123 17 3969 44887
intro 44888
= 44772 0
= 40720 0
imp 44891 201
spec 228 64 3969
spec 44892 1 44893
+ 18891 5
= 44895 1
= 1 43964
mulS 1 5
law 44898
refl 24462
law 44900
subst 44897 24462 44772 44899 44901
subst 44896 24462 0 3969 44902
mp 44890 44894 44903
mp 201 44889 44904
intro 44905
+ 44851 24462
+ 44851 0
= 44907 44908
+ 1 43964
= 44910 13148
= 43964 0
imp 44911 44912
+ 1 43969
= 44914 13
= 43969 5
imp 44915 44916
all 44917
spec 46 24462 3969
spec 44918 0 44919
spec 44913 44851 44920
* 137 178
+ 44922 43964
= 44923 1
* 123 6
* 24886 178
= 44926 1
* 17 6
* 122 178
= 44929 1
+ 44922 0
= 1 44931
add0 44851
law 44933
refl 44908
law 44935
subst 44932 44908 44851 44934 44936
= 1 44922
refl 44851
law 44939
subst 44938 44851 44928 3969 44940
subst 44930 44851 44908 44937 44941
= 44926 32534
refl 44925
law 44944
subst 44943 123 17 3969 44945
subst 44927 44928 44908 44942 44946
+ 18745 122
+ 64 44948
+ 1 44949
= 1 44926
* 21263 4831
* 33994 2506
= 44953 1
+ 1 64
+ 44955 44948
+ 42711 1
+ 5 40720
= 44957 44958
spec 22 64 26820
spec 44959 44948 44960
* 1 4831
* 122 4831
+ 44962 44963
* 5 2506
* 137 2506
+ 44965 44966
= 44967 1
+ 44955 44963
+ 42711 44966
= 44970 44957
= 44966 1
+ 122 18745
spec 18857 18745 18858
+ 26766 158
* 137 51
+ 44976 156
= 44977 1
+ 122 158
+ 137 156
= 44980 138
refl 44979
law 44982
subst 44981 158 18745 31719 44983
= 44977 31867
spec 53 122 3969
refl 44975
law 44987
subst 44985 26766 122 44986 44988
subst 44978 44979 44973 44984 44989
* 137 241
+ 44976 1089
= 44991 44992
spec 42786 51 42787
spec 44993 5 44994
subst 44972 44975 44973 44990 44995
subst 44972 44973 44948 44974 44996
refl 44969
law 44998
subst 44971 44963 44948 44997 44999
+ 1 44966
= 44967 45001
= 44965 1
+ 52 64
+ 24413 18891
+ 1 18891
= 45005 45006
refl 45004
law 45008
subst 45007 52 1 24416 45009
spec 24422 5 24424
subst 45003 45004 44955 45010 45011
refl 44964
law 45013
subst 45002 44962 44955 45012 45014
subst 44968 44969 44956 45000 45015
* 33994 1
+ 59 1089
= 45017 45018
spec 79 122 40201
spec 45019 4831 45020
subst 44954 44964 44956 45016 45021
subst 44954 44956 44950 44961 45022
* 21263 6
* 33994 178
= 45025 45017
refl 45024
law 45027
subst 45026 6 4831 32530 45028
spec 18857 1 18858
subst 44943 123 21263 45030 44945
subst 44927 45024 44952 45029 45031
subst 44927 44952 44950 45023 45032
subst 44951 44925 44950 45033 44945
+ 44948 44955
+ 3235 137
+ 45036 42711
= 45037 1
+ 64 122
+ 1 45039
+ 18745 45040
+ 18891 137
+ 5 45042
+ 3235 45043
= 45044 1
+ 18745 45039
+ 1 45046
+ 3235 45042
+ 5 45048
= 45049 8
+ 3235 40720
+ 18891 31713
= 45051 45052
spec 42891 64 42892
spec 45053 122 45054
refl 45047
law 45056
subst 45050 45046 44949 45055 45057
spec 42891 1 42892
spec 41957 45039 45059
subst 45045 45047 44950 45058 45060
+ 122 44955
+ 18745 45062
+ 137 42711
+ 3235 45064
= 45065 31713
= 45064 1
+ 122 64
+ 1 45068
+ 137 18891
+ 5 45070
= 45071 8
spec 18857 64 18858
refl 45069
law 45074
subst 45072 45068 45039 45073 45075
spec 24871 64 40494
subst 45067 45069 45040 45076 45077
refl 45063
law 45079
subst 45066 45062 45040 45078 45080
+ 45036 1
+ 3235 138
= 45082 45083
+ 942 5
+ 45085 1
= 45086 42888
all 45087
spec 23 18745 3969
spec 45088 122 45089
spec 45084 44955 45090
subst 45038 45063 45041 45081 45091
subst 45038 45041 44950 45061 45092
+ 44948 24462
+ 45036 43964
= 45095 45082
= 43964 1
= 43964 59
subst 45098 6 4831 32530 44901
subst 45097 44962 44955 45012 45099
refl 45094
law 45101
subst 45096 24462 44955 45100 45102
= 44923 44910
= 44922 1
= 44922 1089
subst 45106 6 4831 32530 44940
subst 45105 44963 44948 44997 45107
refl 44907
law 45109
subst 45104 44851 44948 45108 45110
subst 44924 45094 45035 45103 45111
subst 44924 45035 44950 45093 45112
subst 44924 44950 44925 45034 45113
subst 44924 44925 44908 44947 45114
mp 44909 44921 45115
mp 44881 44906 45116
mp 33395 3969 45117
intro 45118
gen 45119
mp 126 3969 45120
intro 45121
dne 45122
intro 45123
intro 45124
gen 45125
gen 45126
gen 45127
mp 237 44880 45128
intro 45129
+ 5 203
= 45131 0
= 203 0
imp 45132 45133
imp 227 45134
all 45135
= 13148 0
imp 45137 33308
ind 227
mp 45138 45139 33357
= 9 0
nz 8
law 45142
s 18
= 45144 1
+ 17 6
= 1 45146
addS 5 1
law 45148
refl 45131
law 45150
subst 45147 45131 9 45149 45151
subst 45145 45131 0 3969 45152
mp 45141 45143 45153
intro 45154
dne 45155
intro 45156
intro 45157
gen 45158
mp 45136 45140 45159
gen 45160
mp 229 45130 45161
intro 45162
spec 19065 1 19066
spec 19718 5 45164
spec 37317 1 37318
mp 118 45166 3969
mp 197 45167 3969
mp 196 45165 45168
mp 214 45169 3969
mp 31475 31476 45170
intro 45171
dne 45172
intro 45173
intro 45174
gen 45175
gen 45176
mp 225 45163 45177
intro 45178
mp 202 44832 3969
spec 1719 1 3969
+ 706 5
= 45182 1
= 1 143
refl 145
law 45185
subst 45184 145 17 3969 45186
subst 1252 17 145 45187 8336
= 45182 138
+ 51 21263
+ 122 203
+ 137 6
= 1 45192
= 45192 1
+ 137 4831
= 45195 1
+ 51 24886
= 45197 241
refl 21286
law 45199
subst 45198 123 21263 45030 45200
+ 137 241
+ 51 138
= 45202 45203
spec 40486 51 40487
spec 45204 1 45205
subst 45196 21286 45190 45201 45206
= 45192 138
refl 45191
law 45209
subst 45208 203 241 24356 45210
subst 45194 26724 45190 45207 45211
subst 45193 45191 45190 45212 45210
+ 23240 5
= 45214 1
+ 23240 1
= 45216 45203
spec 4835 122 4836
spec 45217 1 45218
subst 45215 21286 45190 45201 45219
= 45182 13
refl 810
law 45222
subst 45221 274 21271 31896 45223
subst 45183 21285 45190 45220 45224
subst 45183 45190 45191 45213 45225
subst 45189 203 5 24249 45226
subst 45183 145 17 45188 45227
mp 19713 45181 45228
intro 45229
mp 1721 3969 45230
intro 45231
gen 45232
mp 206 45180 45233
intro 45234
dne 45235
mp 19716 3969 45236
intro 45237
= 122 123
subst 45239 0 1 20396 34297
subst 20220 25 5 3969 45240
mp 37 3969 45241
intro 45242
dne 45243
mp 19716 3969 45244
intro 45245
mp 202 45238 45246
intro 45247
dne 45248
mp 19716 3969 45249
intro 45250
gen 45251
mp 117 3969 45252
intro 45253
dne 45254
intro 45255
intro 45256
gen 45257
gen 45258
mp 221 45179 45259
intro 45260
= 8 178
imp 45262 89
all 45263
imp 45264 89
imp 1647 45265
all 45266
imp 216 45267
all 45268
imp 107 89
imp 45270 1019
all 45271
ind 216
mp 107 3969 20391
intro 45274
dne 45275
intro 45276
gen 45277
mp 45272 45273 45278
= 25 274
imp 45280 89
all 45281
imp 45282 89
spec 185 1 3969
spec 184 17 45284
spec 31032 1 3969
imp 780 34834
spec 185 17 3969
spec 45287 1 45288
mp 131 45289 3969
subst 19062 203 5 24249 45290
mp 19716 3969 45291
intro 45292
mp 463 45286 45293
mp 459 45285 45294
subst 43952 203 5 24249 45295
mp 45283 3969 45296
intro 45297
gen 45298
mp 206 45180 45299
intro 45300
dne 45301
mp 45265 3969 45302
intro 45303
spec 107 6 3969
subst 32098 0 1 20396 45305
mp 45265 3969 45306
intro 45307
mp 202 45304 45308
intro 45309
dne 45310
intro 45311
gen 45312
intro 45313
gen 45314
mp 45269 45279 45315
mp 217 45261 45316
intro 45317
imp 45133 89
= 6 203
imp 45320 89
all 45321
imp 45322 89
imp 45319 45323
imp 208 45324
all 45325
imp 33308 89
= 0 203
imp 45328 89
all 45329
imp 45330 89
imp 45327 45331
ind 208
mp 33308 3969 20402
intro 45334
dne 45335
intro 45336
mp 45332 45333 45337
= 203 203
spec 45321 1 3969
refl 203
law 45341
mp 45339 45340 45342
intro 45343
intro 45344
intro 45345
gen 45346
mp 45326 45338 45347
mp 209 45318 45348
intro 45349
mp 196 45165 3969
spec 120 1 3969
spec 119 5 45352
mp 260 45353 33896
mp 214 45351 45354
mp 31475 31476 45355
intro 45356
intro 45357
gen 45358
gen 45359
mp 200 45350 45360
intro 45361
nz 1
law 45363
= 45131 24342
+ 1 6
= 45366 13148
= 6 0
imp 45367 45368
+ 1 178
= 45370 13
= 178 5
imp 45371 45372
all 45373
spec 46 203 3969
spec 45374 0 45375
spec 45369 5 45376
= 45146 1
subst 42474 5 24342 34382 3969
+ 17 4831
= 45380 1
spec 26473 1 26478
subst 45381 4833 42471 42481 45382
= 45146 25
subst 45384 203 241 24356 45151
subst 45378 27493 42471 45383 45385
subst 45378 42471 7 42489 45386
subst 45378 7 24342 45379 45387
mp 45365 45377 45388
mp 45133 45364 45389
mp 89 3969 45390
intro 45391
gen 45392
mp 189 3969 45393
intro 45394
dne 45395
intro 45396
gen 45397
mp 192 45362 45398
intro 45399
spec 30810 1 3969
+ 274 5
= 45402 203
subst 1271 5 25 34271 4686
= 45402 1
+ 51 42
s 25
s 145
= 1 45408
= 45408 1
+ 42 51
+ 1421 51
= 45412 1
+ 1 2506
spec 27494 17 27496
+ 1 21274
+ 5 21276
= 45417 8
refl 45416
law 45419
subst 45418 21274 2506 21281 45420
= 34079 26474
spec 22 17 26820
spec 45422 51 45423
subst 45413 45416 45414 45421 45424
subst 45413 45414 45406 45415 45425
s 42
= 1 45412
+ 42 0
s 45429
+ 1421 0
s 45431
= 45432 203
add0 42
law 45434
refl 45430
law 45436
subst 45433 45429 42 45435 45437
addS 42 0
law 45439
subst 45413 45430 45427 45438 45440
refl 45411
law 45442
subst 45428 45411 45427 45441 45443
= 45408 203
refl 45407
law 45446
subst 45445 25 42 34020 45447
subst 45410 45427 45411 45444 45448
subst 45410 45411 45406 45426 45449
subst 45409 45407 45406 45450 45447
+ 21271 5
= 45452 1
+ 51 145
= 45454 241
refl 26472
law 45456
subst 45455 25 42 34020 45457
spec 21287 1 21288
subst 45453 26472 45406 45458 45459
= 45402 13
refl 179
law 45462
subst 45461 178 2506 21328 45463
subst 45405 32473 45406 45460 45464
subst 45405 45406 45407 45451 45465
subst 45403 25 5 45404 45466
mp 180 45401 45467
intro 45468
mp 30812 3969 45469
intro 45470
gen 45471
mp 117 3969 45472
intro 45473
dne 45474
intro 45475
gen 45476
gen 45477
mp 186 45400 45478
intro 45479
spec 140 1 3969
+ 123 5
= 45482 18
= 24887 123
= 24886 122
imp 45484 45485
= 34193 8
= 24592 5
imp 45487 45488
all 45489
spec 40 123 3969
spec 45490 17 45491
spec 45486 5 45492
+ 24886 17
= 45494 1
+ 1 1421
+ 143 5
= 1 45497
= 45497 1
+ 1220 5
= 45500 1
+ 5 21263
spec 32 122 40352
+ 17 24886
= 45504 25
refl 26474
law 45506
subst 45505 123 21263 45030 45507
+ 17 138
= 34088 45509
spec 26133 122 26134
spec 45510 1 45511
subst 45501 26474 45502 45508 45512
subst 45501 45502 45496 45503 45513
= 45497 13
refl 169
law 45516
subst 45515 145 1421 36175 45517
subst 45499 34079 45496 45514 45518
subst 45498 169 45496 45519 45517
+ 21263 5
+ 33994 17
= 45522 1
+ 1 145
+ 5 143
= 45525 8
refl 45524
law 45527
subst 45526 145 1421 36175 45528
+ 33994 1
= 45530 24870
spec 22 122 26820
spec 45531 5 45532
subst 45523 45524 45496 45529 45533
= 45494 42
refl 45482
law 45536
subst 45535 123 21263 45030 45537
subst 45495 45521 45496 45534 45538
subst 45495 45496 169 45520 45539
subst 45495 169 18 3969 45540
mp 45483 45493 45541
mp 124 45481 45542
intro 45543
mp 142 3969 45544
intro 45545
gen 45546
mp 172 3969 45547
intro 45548
dne 45549
intro 45550
gen 45551
gen 45552
gen 45553
mp 177 45480 45554
intro 45555
= 31797 156
imp 45557 89
all 45558
imp 45559 89
= 31809 3260
imp 45561 89
all 45562
imp 45563 89
+ 18745 1089
+ 3260 45565
= 45566 156
spec 45562 45565 3969
+ 3235 64
+ 18476 45569
= 45570 2189
= 1 34201
refl 624
law 45573
subst 45572 624 137 3969 45574
subst 3277 137 624 45575 20752
* 34201 5
+ 3235 45577
+ 18476 45578
* 34201 1
= 45579 45580
= 1 24886
refl 123
law 45583
subst 45582 123 17 3969 45584
subst 1252 17 123 45585 8336
= 45579 1
+ 18745 942
+ 18758 45588
+ 64 45589
* 624 123
* 34201 24886
= 1 45592
= 45592 1
* 34001 21263
+ 17 657
* 45596 33994
= 45597 1
+ 64 18745
+ 18758 942
+ 45599 45600
+ 18891 3235
+ 2069 18697
+ 45602 45603
= 45604 1
+ 18745 45600
+ 64 45606
+ 3235 45603
+ 18891 45608
= 45609 40720
+ 3235 18841
+ 2069 31713
= 45611 45612
spec 42891 18758 42892
spec 45613 942 45614
refl 45607
law 45616
subst 45610 45606 45589 45615 45617
+ 45602 1
= 45619 45052
spec 40825 18745 40826
spec 45620 45600 45621
subst 45605 45607 45590 45618 45622
* 5 21263
* 388 21263
+ 45624 45625
* 17 33994
* 657 33994
+ 45627 45628
= 45629 1
+ 45599 45625
+ 45602 45628
= 45632 45619
= 45628 1
+ 989 3260
+ 1142 18476
= 45636 1
+ 18758 3260
+ 2069 18476
= 45639 18841
spec 18752 122 18753
refl 45638
law 45642
subst 45640 3260 942 45641 45643
+ 1 18476
= 45636 45645
refl 45635
law 45647
subst 45646 989 18758 18769 45648
subst 45637 45638 45600 45644 45649
* 657 8
+ 1142 1144
= 45651 45652
spec 36595 1 36596
spec 45653 122 45654
subst 45634 45635 45600 45650 45655
refl 45631
law 45657
subst 45633 45625 45600 45656 45658
+ 1 45628
= 45629 45660
= 45627 1
+ 59 18745
+ 69 3235
= 45664 31714
refl 45663
law 45666
subst 45665 59 64 30876 45667
spec 26191 1 26192
spec 72 122 45669
subst 45662 45663 45599 45668 45670
refl 45626
law 45672
subst 45661 45624 45599 45671 45673
subst 45630 45631 45601 45659 45674
* 45596 1
+ 70 1144
= 45676 45677
spec 26211 388 26212
spec 45678 21263 45679
subst 45598 45626 45601 45675 45680
subst 45598 45601 45590 45623 45681
* 34001 123
* 45596 24886
= 45684 45676
refl 45683
law 45686
subst 45685 123 21263 45030 45687
* 1 24886
= 45592 45689
spec 35958 5 35959
refl 45591
law 45692
subst 45690 624 34001 45691 45693
subst 45594 45683 45595 45688 45694
subst 45594 45595 45590 45682 45695
subst 45593 45591 45590 45696 45693
+ 18758 18745
+ 64 45698
+ 942 45699
+ 2069 3235
+ 18891 45701
+ 18697 45702
= 45703 1
+ 942 45698
+ 64 45705
+ 18697 45701
+ 18891 45707
= 45708 40720
= 45707 1
+ 942 18745
+ 18758 45711
+ 18697 3235
+ 2069 45713
= 45714 18841
+ 18697 1
+ 1 18697
= 45716 45717
spec 15 942 3969
spec 45718 18745 45719
refl 45712
law 45721
subst 45715 45711 45588 45720 45722
+ 18697 18841
+ 2069 45716
= 45724 45725
+ 36860 8
+ 36860 1
+ 5 45728
= 45727 45729
all 45730
spec 34 942 3969
spec 45731 18758 45732
spec 45726 18745 45733
subst 45710 45712 45589 45723 45734
refl 45706
law 45736
subst 45709 45705 45589 45735 45737
+ 18697 40720
+ 18891 45716
= 45739 45740
spec 45731 64 45732
spec 45741 45698 45742
subst 45704 45706 45590 45738 45743
* 624 1
+ 18745 45745
+ 942 45746
+ 18697 45578
= 45748 45716
= 45578 1
+ 64 18758
+ 18745 45751
+ 18891 2069
+ 3235 45753
= 45754 1
+ 18745 18758
+ 64 45756
+ 3235 2069
+ 18891 45758
= 45759 40720
spec 31715 18758 31716
refl 45757
law 45762
subst 45760 45756 45698 45761 45763
spec 45053 18758 45054
subst 45755 45757 45699 45764 45765
= 45578 31713
= 45577 1
* 34001 1
* 45596 5
= 45770 1
+ 59 989
+ 69 1142
= 45773 1
+ 64 989
+ 18891 1142
= 45776 40720
refl 45775
law 45778
subst 45777 989 18758 18769 45779
= 45773 24900
refl 45772
law 45782
subst 45781 59 64 30876 45783
subst 45774 45775 45751 45780 45784
spec 45678 1 45679
subst 45771 45772 45751 45785 45786
= 45577 64
refl 45745
law 45789
subst 45788 624 34001 45691 45790
subst 45768 45769 45751 45787 45791
refl 45746
law 45793
subst 45767 45745 45751 45792 45794
subst 45750 45752 45699 45766 45795
refl 45747
law 45797
subst 45749 45746 45699 45796 45798
+ 1 45578
= 45579 45800
+ 3260 45746
refl 45802
law 45803
subst 45801 3260 942 45641 45804
subst 45587 45747 45700 45799 45805
subst 45587 45700 45590 45744 45806
subst 45587 45590 45591 45697 45807
subst 45581 123 17 45586 45808
subst 45571 624 137 45576 45809
mp 45567 45568 45810
intro 45811
mp 45564 3969 45812
intro 45813
gen 45814
mp 126 3969 45815
intro 45816
dne 45817
mp 45560 3969 45818
intro 45819
gen 45820
mp 141 3969 45821
intro 45822
dne 45823
intro 45824
intro 45825
gen 45826
gen 45827
gen 45828
gen 45829
mp 168 45556 45830
intro 45831
+ 24823 1
= 45833 143
imp 45834 89
all 45835
imp 45836 89
+ 24833 1
= 45838 24823
imp 45839 89
all 45840
imp 45841 89
+ 24823 8
= 45843 143
spec 45840 8 3969
+ 24833 18
= 45846 21263
= 45846 34202
= 45846 1
+ 5 24971
+ 1 45850
+ 624 123
+ 34201 24886
= 1 45853
= 45853 1
+ 34001 21263
+ 45596 33994
= 45857 1
+ 1 24971
+ 5 45859
spec 32 24971 40352
+ 388 21263
+ 5 45862
+ 657 33994
+ 17 45864
= 45865 25
= 45864 1
+ 1 24823
+ 5 24833
= 45869 8
spec 35958 122 35959
refl 45868
law 45872
subst 45870 24823 24971 45871 45873
+ 664 8
+ 5 19697
= 45875 45876
all 45877
spec 34 388 3969
spec 45878 1 45879
spec 35847 122 45880
subst 45867 45868 45859 45874 45881
refl 45863
law 45883
subst 45866 45862 45859 45882 45884
+ 45596 1
+ 17 20538
= 45886 45887
spec 26133 388 26134
spec 45888 21263 45889
subst 45858 45863 45860 45885 45890
subst 45858 45860 45851 45861 45891
+ 34001 123
+ 45596 24886
= 45894 45886
refl 45893
law 45896
subst 45895 123 21263 45030 45897
+ 1 24886
= 45853 45899
refl 45852
law 45901
subst 45900 624 34001 45691 45902
subst 45855 45893 45856 45898 45903
subst 45855 45856 45851 45892 45904
subst 45854 45852 45851 45905 45902
+ 24971 13
+ 34452 34059
= 45908 1
+ 1 34001
+ 122 45910
+ 5 45596
+ 137 45912
= 45913 1
+ 122 34001
+ 1 45915
+ 137 45596
+ 5 45917
= 45918 8
+ 137 25
= 45920 45509
spec 40486 5 40487
spec 45921 388 45922
refl 45916
law 45924
subst 45919 45915 45850 45923 45925
spec 24871 34001 40494
subst 45914 45916 45851 45926 45927
+ 388 13
+ 122 45929
+ 657 34059
+ 137 45931
= 45932 138
= 45931 1
+ 1 624
+ 5 34201
= 45936 8
refl 45935
law 45938
subst 45937 624 34001 45691 45939
spec 35847 5 45880
subst 45934 45935 45910 45940 45941
refl 45930
law 45943
subst 45933 45929 45910 45942 45944
+ 34452 1
+ 137 20538
= 45946 45947
= 36354 40483
all 45949
spec 23 122 3969
spec 45950 388 45951
spec 45948 13 45952
subst 45909 45930 45911 45945 45953
subst 45909 45911 45851 45928 45954
+ 24971 8
+ 34452 18
= 45957 45946
refl 45956
law 45959
subst 45958 8 13 36315 45960
+ 1 18
= 45846 45962
refl 45843
law 45964
subst 45963 24823 24971 45871 45965
subst 45849 45956 45907 45961 45966
subst 45849 45907 45851 45955 45967
subst 45849 45851 45852 45906 45968
subst 45848 123 17 45586 45969
subst 45847 624 137 45576 45970
mp 45844 45845 45971
intro 45972
mp 45842 3969 45973
intro 45974
gen 45975
mp 126 3969 45976
intro 45977
dne 45978
mp 45837 3969 45979
intro 45980
gen 45981
mp 141 3969 45982
intro 45983
dne 45984
intro 45985
intro 45986
gen 45987
gen 45988
gen 45989
gen 45990
mp 155 45832 45991
intro 45992
= 24869 17
spec 31014 8 3969
+ 388 18
= 45996 1
= 45996 13
= 1 24592
subst 45999 24886 122 3969 37898
subst 2489 122 24886 46000 23444
+ 1 33994
+ 24592 5
= 1 46003
= 46003 1
+ 21061 5
= 46006 1
+ 5 18856
spec 32 137 40352
+ 17 624
= 46010 25
spec 18930 1 18931
refl 24870
law 46013
subst 46011 138 18856 46012 46014
+ 17 18928
= 34100 46016
spec 26133 137 26134
spec 46017 1 46018
subst 46007 24870 46008 46015 46019
subst 46007 46008 46002 46009 46020
= 46003 13
spec 18930 5 18931
refl 24887
law 46024
subst 46022 24886 33994 46023 46025
subst 46005 45530 46002 46021 46026
subst 46004 24887 46002 46027 46025
+ 137 13
+ 388 34059
= 46030 1
+ 5 24592
= 46032 8
refl 45899
law 46034
subst 46033 24886 33994 46023 46035
spec 35848 1 35849
spec 40485 5 46037
subst 46031 45899 46002 46036 46038
= 45996 18928
refl 24869
law 46041
subst 46040 8 13 36315 46042
subst 45997 46029 46002 46039 46043
subst 45997 46002 24887 46028 46044
subst 45998 24886 122 46001 46045
subst 45997 123 17 45586 46046
mp 45994 45995 46047
intro 46048
mp 31016 3969 46049
intro 46050
gen 46051
mp 126 3969 46052
intro 46053
dne 46054
mp 34130 3969 46055
intro 46056
gen 46057
mp 126 3969 46058
intro 46059
dne 46060
intro 46061
intro 46062
gen 46063
gen 46064
gen 46065
mp 136 45993 46066
intro 46067
= 24342 1
spec 116 0 3969
= 21312 1
subst 46071 5 1 3969 32520
mp 46069 46070 46072
intro 46073
intro 46074
gen 46075
gen 46076
mp 121 46068 46077
intro 46078
= 5057 203
spec 110 51 3969
= 1 6
subst 46082 203 241 24356 45342
subst 24340 241 203 46083 24312
mp 46080 46081 46084
intro 46085
gen 46086
mp 113 46079 46087
intro 46088
spec 105 1 3969
mp 3 46090 34676
intro 46091
gen 46092
mp 108 46089 46093
intro 46094
= 13148 1
spec 100 0 3969
mp 46096 46097 24346
intro 46098
gen 46099
mp 103 46095 46100
intro 46101
= 5063 0
spec 95 0 3969
mp 46103 46104 35327
intro 46105
gen 46106
mp 98 46102 46107
intro 46108
spec 90 51 3969
mp 53 46110 24416
intro 46111
gen 46112
mp 93 46109 46113
intro 46114
* 69 203
* 17 231
= 46116 46117
imp 84 46118
all 46119
* 59 0
* 5 5063
= 46121 46122
ind 84
* 69 0
= 46125 1
= 24235 70
= 1 33360
refl 5063
law 46129
subst 46128 5063 0 35327 46130
refl 33360
law 46132
subst 46127 0 5063 46131 46133
= 1 24235
subst 46135 33360 0 33368 46133
subst 20385 33360 46122 46134 46136
mul0 59
law 46138
subst 46126 0 46122 46137 46139
mp 46123 46124 46140
* 322 6
= 46142 1
+ 82 69
* 322 5
+ 46145 322
= 46146 1
+ 83 69
+ 43106 322
= 46149 1
+ 59 5
* 17 46151
+ 69 17
* 122 46153
= 46154 433
= 1 44928
mulS 5 1
law 46157
refl 231
law 46159
subst 46156 231 46151 46158 46160
refl 46152
law 46162
subst 46155 46151 231 46161 46163
= 1 46154
* 122 297
+ 43106 433
= 46166 46167
spec 18848 59 18849
spec 46168 5 46169
subst 46165 46152 46148 46170 46163
subst 46150 46152 46117 46164 46171
= 46146 42287
refl 46144
law 46174
subst 46173 82 83 3969 46175
subst 46147 46148 46117 46172 46176
mulS 69 1
law 46178
subst 46143 46144 46117 46177 46179
intro 46180
gen 46181
mp 46120 46141 46182
gen 46183
gen 46184
mp 87 46115 46185
intro 46186
* 1394 5
= 46188 1
* 1 18
* 5 1394
= 46191 1
+ 6474 64
+ 18745 18891
= 46194 1
+ 70 64
+ 158 18891
= 46197 34504
spec 66 1 3969
spec 65 5 46199
refl 46196
law 46201
subst 46198 64 59 46200 46202
= 46194 45006
spec 65 17 46199
refl 46193
law 46206
subst 46204 6474 70 46205 46207
subst 46195 46196 77 46203 46208
* 5 123
+ 18745 59
= 46210 46211
spec 73 17 24423
spec 46212 5 46213
subst 46192 46193 77 46209 46214
* 1394 1
* 1 1394
= 46216 46217
spec 66 18 3969
spec 46218 1 46219
subst 46189 46190 77 46215 46220
gen 46221
gen 46222
gen 46223
mp 81 46187 46224
intro 46225
* 17 45131
+ 69 230
= 46227 46228
imp 72 46229
all 46230
* 5 13148
+ 59 33360
= 46232 46233
ind 72
* 17 24342
= 46236 1
= 69 1
+ 59 0
+ 69 0
= 46240 297
refl 46239
law 46242
subst 46241 0 33360 46136 46243
= 1 46240
add0 59
law 46246
subst 46245 46239 59 46247 46243
subst 46238 46239 46233 46244 46248
= 46236 70
refl 46232
law 46251
subst 46250 13148 1 24346 46252
subst 46237 59 46233 46249 46253
mp 46234 46235 46254
* 122 45146
= 46256 1
* 17 9
* 122 45144
= 46259 1
+ 68 17
* 122 18
+ 46262 122
= 46263 1
+ 71 17
+ 322 158
+ 46266 122
= 46267 1
+ 70 17
+ 69 46269
+ 158 122
+ 322 46271
= 46272 323
mulS 17 1
law 46274
subst 44852 230 46269 46275 44854
refl 46270
law 46277
subst 46273 46269 230 46276 46278
+ 46266 1
+ 322 34504
= 46280 46281
+ 34719 1
+ 1336 8
= 46283 46284
all 46285
spec 23 69 3969
spec 46286 70 46287
spec 46282 17 46288
subst 46268 46270 46228 46279 46289
= 46263 21263
refl 46261
law 46292
subst 46291 68 71 3969 46293
subst 46264 46265 46228 46290 46294
mulS 17 8
law 46296
subst 46260 46261 46228 46295 46297
= 46256 433
refl 46227
law 46300
subst 46299 45131 9 45149 46301
subst 46257 46258 46228 46298 46302
intro 46303
gen 46304
mp 46231 46255 46305
gen 46306
gen 46307
mp 75 46226 46308
intro 46309
= 231 24246
imp 65 46311
all 46312
= 5063 48
ind 65
= 33360 1
subst 31409 48 0 31408 31411
subst 46316 0 48 46317 35327
mp 46314 46315 46318
= 44928 1
= 46153 1
+ 64 5
* 6 17
= 1 46323
spec 62 1 3969
spec 61 5 46325
refl 24246
law 46327
subst 46324 24246 46322 46326 46328
= 46153 42
refl 46151
law 46331
subst 46330 59 64 3969 46332
subst 46321 46322 24246 46329 46333
subst 46320 46151 24246 46334 46158
intro 46335
gen 46336
mp 46313 46319 46337
gen 46338
mp 67 46310 46339
intro 46340
* 6 203
+ 231 203
= 46342 46343
imp 61 46344
all 46345
+ 5063 0
= 24244 46347
ind 61
= 44665 1
= 1 33361
add0 5063
law 46352
refl 46347
law 46354
subst 46351 46347 5063 46353 46355
subst 20385 5063 46347 46356 46131
subst 46350 0 46347 46357 44669
mp 46348 46349 46358
* 178 6
= 46360 1
+ 34875 178
= 46362 1
+ 60 6
+ 69 5
+ 46365 178
= 46366 1
+ 60 5
s 46368
+ 46365 17
s 46370
= 46371 1
+ 46151 1
s 46373
+ 46153 5
s 46375
= 46376 1
+ 46151 203
+ 46153 6
= 46379 45366
refl 46378
law 46381
subst 46380 46151 231 46161 46382
= 1 46379
addS 46151 1
law 46385
subst 46384 46378 46374 46386 46382
subst 46377 46378 46343 46383 46387
= 46371 203
+ 46365 1
+ 297 5
= 46390 46391
+ 594 1
+ 323 5
= 46393 46394
all 46395
spec 29 59 3969
spec 46396 1 46397
spec 46392 5 46398
refl 46369
law 46400
subst 46389 46368 46373 46399 46401
subst 46372 46374 46343 46388 46402
addS 60 5
law 46404
subst 46367 46369 46343 46403 46405
= 46362 45370
subst 46407 58 60 3969 44782
subst 46363 46364 46343 46406 46408
mulS 6 1
law 46410
subst 46361 44780 46343 46409 46411
intro 46412
gen 46413
mp 46346 46359 46414
gen 46415
mp 63 46341 46416
intro 46417
* 51 203
= 46419 203
imp 56 46420
all 46421
* 51 0
= 46423 0
ind 56
mul0 51
law 46426
mp 46424 46425 46427
* 51 6
= 46429 1
+ 55 51
+ 354 51
= 46432 1
+ 55 0
s 46434
+ 354 0
s 46436
= 46437 1
subst 31566 55 1 3969 31568
= 46437 203
add0 55
law 46441
refl 46435
law 46443
subst 46440 46434 55 46442 46444
subst 46438 31557 203 46439 46445
addS 55 0
law 46447
subst 46433 46435 203 46446 46448
mulS 51 1
law 46450
subst 46430 46431 203 46449 46451
intro 46452
gen 46453
mp 46422 46428 46454
mp 57 46418 46455
intro 46456
= 24413 1
+ 5063 1
+ 33360 5
= 46460 1
= 46460 13
refl 46459
law 46463
subst 46462 5063 0 35327 46464
subst 46461 2 1 34676 46465
mulS 1 0
law 46467
subst 46458 46459 1 46466 46468
gen 46469
mp 54 46457 46470
intro 46471
* 0 203
= 46473 0
imp 49 46474
all 46475
= 1633 0
ind 49
mp 46477 46478 32263
* 0 6
= 46480 1
+ 48 0
+ 1447 0
= 46483 1
add0 48
law 46485
subst 46484 48 0 3969 46486
mulS 0 1
law 46488
subst 46481 46482 0 46487 46489
intro 46490
gen 46491
mp 46476 46479 46492
mp 50 46472 46493
intro 46494
= 123 25
imp 46496 33395
= 138 8
imp 46498 26097
all 46499
spec 40 17 3969
spec 46500 5 46501
spec 46497 1 46502
= 1421 1
spec 14 5 24311
subst 46504 13 8 46505 3969
subst 34278 42 8 46506 34020
mp 36 46503 46507
intro 46508
gen 46509
gen 46510
gen 46511
mp 47 46495 46512
intro 46513
+ 17 203
= 46515 45131
imp 46516 37
imp 38 46517
all 46518
= 24342 13148
imp 46520 114
ind 38
subst 46071 13148 1 24346 3969
subst 1352 24342 1 46523 34382
intro 46524
mp 46521 46522 46525
= 45407 9
inj 25 8
law 46528
+ 122 6
= 46530 1
subst 46531 45131 9 45149 3969
= 1 46530
addS 17 1
law 46534
refl 46515
law 46536
subst 46533 46515 45407 46535 46537
subst 45410 46515 9 46532 46538
mp 46527 46529 46539
mp 36 3969 46540
intro 46541
intro 46542
gen 46543
mp 46519 46526 46544
gen 46545
gen 46546
mp 41 46514 46547
intro 46548
+ 122 18
= 46550 1
+ 1394 5
= 46552 1
+ 34059 1
= 1411 40747
spec 26133 17 26134
spec 46555 1 46556
= 46552 13
refl 19
law 46559
subst 46558 18 34059 34065 46560
subst 46553 46554 31 46557 46561
= 1 46552
+ 1394 1
= 46564 40746
spec 24889 5 24890
spec 46565 1 46566
subst 46563 19 20 46567 46560
subst 46551 19 31 46562 46568
gen 46569
gen 46570
gen 46571
mp 35 46549 46572
intro 46573
+ 17 13
+ 145 17
= 1 46576
spec 24889 1 24890
spec 26132 5 46578
refl 26
law 46580
subst 46577 26 46575 46579 46581
= 46550 123
refl 20
law 46584
subst 46583 8 13 36315 46585
subst 46551 46575 26 46582 46586
subst 46553 20 26 46587 46567
gen 46588
gen 46589
gen 46590
mp 30 46574 46591
intro 46592
+ 18 203
+ 17 45131
= 46594 46595
imp 21 46596
all 46597
+ 8 0
+ 5 13148
= 46599 46600
ind 21
+ 18 0
= 46603 1
= 18 25
= 1 24342
refl 13148
law 46607
subst 46606 13148 1 24346 46608
subst 46605 1 13148 46609 34384
add0 8
law 46611
subst 46604 8 46600 46610 46612
mp 46601 46602 46613
+ 1394 6
= 46615 1
s 19
s 46552
= 46618 1
s 20
s 46550
= 46621 1
+ 17 9
+ 122 45144
= 46624 123
refl 46623
law 46626
subst 46625 9 45131 45152 46627
= 1 46624
addS 17 8
law 46630
subst 46629 46623 46620 46631 46627
subst 46622 46623 46595 46628 46632
= 46618 203
refl 46617
law 46635
subst 46634 19 20 3969 46636
subst 46619 46620 46595 46633 46637
addS 18 1
law 46639
subst 46616 46617 46595 46638 46640
intro 46641
gen 46642
mp 46598 46614 46643
gen 46644
gen 46645
mp 24 46593 46646
intro 46647
= 45131 42466
imp 14 46649
all 46650
= 13148 2
ind 14
= 1 21848
refl 2
law 46655
subst 46654 2 1 34676 46656
subst 46069 1 2 46657 24346
mp 46652 46653 46658
s 13
= 1 42469
spec 11 1 3969
spec 10 5 46662
subst 46661 42466 46660 46663 42494
= 45144 203
refl 9
law 46666
subst 46665 8 13 3969 46667
subst 45145 46660 42466 46664 46668
subst 45378 9 42466 46669 45149
intro 46670
gen 46671
mp 46651 46659 46672
gen 46673
mp 16 46648 46674
intro 46675
+ 6 203
s 45131
= 46677 46678
imp 10 46679
all 46680
+ 203 0
= 46682 24341
ind 10
+ 6 0
= 46685 1
subst 45320 1 13148 46609 45342
add0 203
law 46688
subst 46686 203 24341 46687 46689
mp 46683 46684 46690
+ 178 6
= 46692 1
s 7
s 42472
= 46695 1
s 9
s 45144
= 46698 203
refl 46697
law 46700
subst 46699 9 45131 45152 46701
= 46695 203
refl 46694
law 46704
subst 46703 7 9 3969 46705
subst 46696 46697 46678 46702 46706
addS 6 1
law 46708
subst 46693 46694 46678 46707 46709
intro 46710
gen 46711
mp 46681 46691 46712
gen 46713
mp 12 46676 46714
intro 46715
+ 0 203
= 46717 203
imp 3 46718
all 46719
= 23838 0
ind 3
mp 46721 46722 23843
+ 0 6
= 46724 1
s 2
s 21848
= 46727 203
refl 46726
law 46729
subst 46728 2 1 3969 46730
addS 0 1
law 46732
subst 46725 46726 203 46731 46733
intro 46734
gen 46735
mp 46720 46723 46736
mp 4 46716 46737"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((n0 = (Nat.succ (Nat.succ n1))) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → False)) → False) → False)) → False)) → False)) → False))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((0 + (n0 * n3)) = (((Nat.succ 0) + n2) + (n0 * n4))) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (n1 = 0)) → (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False) → (n1 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → (n1 = (Nat.succ 0))) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ 0)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + (n0 * n3)) = ((0 + n2) + (n0 * n4))) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (n1 = 0)) → (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False) → (n1 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → (n1 = (Nat.succ 0))) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ 0)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((0 + (n0 * n3)) = (((Nat.succ (Nat.succ 0)) + n2) + (n0 * n4))) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (n1 = 0)) → (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False) → (n1 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → (n1 = (Nat.succ 0))) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ 0)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((n7 = (Nat.succ (Nat.succ 0))) → False) → False)) → False))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n11 = 0) → (n10 = 0)) → ((((n11 = 0) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((0 + (n11 * n13)) = (((Nat.succ 0) + n12) + (n11 * n14))) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, (((n11 * n13) = n12) → False)) → False) → (n10 = 0)) → (((((∀ n13 : Nat, (((n11 * n13) = n12) → False)) → False) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15))) → False)) → False) → False)) → False) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15))) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n3) → False)) → False) → False)) → False)) → False)) → False)) → (n5 = (Nat.succ 0))) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n3) → False)) → False) → False)) → False)) → False)) → False)) → False) → (n5 = (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = (n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((n7 = (Nat.succ (Nat.succ 0))) → False) → False)) → False))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n11 = 0) → (n10 = 0)) → ((((n11 = 0) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + (n11 * n13)) = ((0 + n12) + (n11 * n14))) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, (((n11 * n13) = n12) → False)) → False) → (n10 = 0)) → (((((∀ n13 : Nat, (((n11 * n13) = n12) → False)) → False) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15))) → False)) → False) → False)) → False) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15))) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n3) → False)) → False) → False)) → False)) → False)) → False)) → (n5 = (Nat.succ 0))) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n3) → False)) → False) → False)) → False)) → False)) → False)) → False) → (n5 = (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = (n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((n7 = (Nat.succ (Nat.succ 0))) → False) → False)) → False))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n11 = 0) → (n10 = 0)) → ((((n11 = 0) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((0 + (n11 * n13)) = (((Nat.succ (Nat.succ 0)) + n12) + (n11 * n14))) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, (((n11 * n13) = n12) → False)) → False) → (n10 = 0)) → (((((∀ n13 : Nat, (((n11 * n13) = n12) → False)) → False) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15))) → False)) → False) → False)) → False) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15))) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n3) → False)) → False) → False)) → False)) → False)) → False)) → (n5 = (Nat.succ 0))) → ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n3) → False)) → False) → False)) → False)) → False)) → False)) → False) → (n5 = (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = (n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3)))))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0))))))) ∧ (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0)))))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((n0 = (Nat.succ (Nat.succ n1))) → (((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4)))))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0))))))) ∧ (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((0 + (n0 * n3)) = (((Nat.succ 0) + n2) + (n0 * n4))))) ∧ (((∃ n3 : Nat, ((n0 * n3) = n2)) → (n1 = 0)) ∧ (((∃ n3 : Nat, ((n0 * n3) = n2)) → False) → (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5)))))) → (n1 = (Nat.succ 0))) ∧ (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5)))))) → False) → (n1 = (Nat.succ (Nat.succ 0))))))))))) → ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n0)))))) → (n1 = (Nat.succ 0))) ∧ ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n0)))))) → False) → (n1 = (Nat.succ (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + (n0 * n3)) = ((0 + n2) + (n0 * n4))))) ∧ (((∃ n3 : Nat, ((n0 * n3) = n2)) → (n1 = 0)) ∧ (((∃ n3 : Nat, ((n0 * n3) = n2)) → False) → (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5)))))) → (n1 = (Nat.succ 0))) ∧ (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5)))))) → False) → (n1 = (Nat.succ (Nat.succ 0))))))))))) → ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0)))))) → (n1 = (Nat.succ 0))) ∧ ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0)))))) → False) → (n1 = (Nat.succ (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((0 + (n0 * n3)) = (((Nat.succ (Nat.succ 0)) + n2) + (n0 * n4))))) ∧ (((∃ n3 : Nat, ((n0 * n3) = n2)) → (n1 = 0)) ∧ (((∃ n3 : Nat, ((n0 * n3) = n2)) → False) → (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5)))))) → (n1 = (Nat.succ 0))) ∧ (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n2 + (n0 * n5)))))) → False) → (n1 = (Nat.succ (Nat.succ 0))))))))))) → ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0)))))) → (n1 = (Nat.succ 0))) ∧ ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0)))))) → False) → (n1 = (Nat.succ (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) ∧ ((n7 = (Nat.succ (Nat.succ 0))) → False)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((n11 = 0) → (n10 = 0)) ∧ (((n11 = 0) → False) → (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, ((0 + (n11 * n13)) = (((Nat.succ 0) + n12) + (n11 * n14))))) ∧ (((∃ n13 : Nat, ((n11 * n13) = n12)) → (n10 = 0)) ∧ (((∃ n13 : Nat, ((n11 * n13) = n12)) → False) → (((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15)))))) → (n10 = (Nat.succ 0))) ∧ (((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15)))))) → False) → (n10 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n3)))))) → (n5 = (Nat.succ 0))) ∧ ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) = n3)))))) → False) → (n5 = (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = (n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) ∧ ((n7 = (Nat.succ (Nat.succ 0))) → False)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((n11 = 0) → (n10 = 0)) ∧ (((n11 = 0) → False) → (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + (n11 * n13)) = ((0 + n12) + (n11 * n14))))) ∧ (((∃ n13 : Nat, ((n11 * n13) = n12)) → (n10 = 0)) ∧ (((∃ n13 : Nat, ((n11 * n13) = n12)) → False) → (((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15)))))) → (n10 = (Nat.succ 0))) ∧ (((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15)))))) → False) → (n10 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n3)))))) → (n5 = (Nat.succ 0))) ∧ ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n3)))))) → False) → (n5 = (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = (n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) ∧ ((n7 = (Nat.succ (Nat.succ 0))) → False)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((n11 = 0) → (n10 = 0)) ∧ (((n11 = 0) → False) → (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, ((0 + (n11 * n13)) = (((Nat.succ (Nat.succ 0)) + n12) + (n11 * n14))))) ∧ (((∃ n13 : Nat, ((n11 * n13) = n12)) → (n10 = 0)) ∧ (((∃ n13 : Nat, ((n11 * n13) = n12)) → False) → (((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15)))))) → (n10 = (Nat.succ 0))) ∧ (((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n13 * n13) + (n11 * n14)) = (n12 + (n11 * n15)))))) → False) → (n10 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n3)))))) → (n5 = (Nat.succ 0))) ∧ ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ 0)) = n3))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n3)))))) → False) → (n5 = (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = (n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))))))))))))))))))))))) :=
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
